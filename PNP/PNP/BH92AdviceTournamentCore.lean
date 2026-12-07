/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92ExpOracleAndAdviceCore

/-!
# Buhrman–Homer (1992): Self-Verifying Advice Tournament and Prefix-Witness Extraction

This module formalizes the core algorithmic engine of Harry Buhrman and Steven Homer,
*"Superpolynomial circuits, almost sparse oracles and the exponential hierarchy"*
(FSTTCS '92, LNCS Vol. 652, pp. 116–127, December 1992, `doi:10.1007/3-540-56287-7_99`):

1. **Abstract Self-Verifying Advice Tournament (Section 1):**
   Models an adaptive deterministic oracle computation `AdaptiveOracleRun` making `T` sequential
   queries to a verifiable existential oracle `O(φ) ↔ ∃ w, verif φ w = true`. Defines
   `verifyCandidate`, `firstDisagree`, `duelCandidates`, and `adviceTournament`, and proves:
   - `verifyCandidate_true_of_truthful`: every truthful candidate with valid witnesses passes
     self-verification;
   - `duelCandidates_preserves_truth`: among self-verified candidates, whenever two disagree at a
     first step `t*`, both asked the exact same query `φ_{t*}`, so the `true`-answering candidate
     holds a verified witness proving `O(φ_{t*}) = true` and proving the `false`-answering
     candidate lied;
   - `adviceTournament_exact` and `adviceTournament_order_independent`: folding `duelCandidates`
     over any candidate list containing a truthful verified candidate recovers a champion whose
     trace agrees bit-for-bit with the true oracle `O`, regardless of candidate ordering.
2. **Fixed-Length Auxiliary Query/Witness Encoding & Prefix Search (Section 2):**
   Defines the fixed-length tuple encoding `encodeAux` (whose length `auxLen` depends solely on
   `|x|`, ensuring one polynomial advice string covers all `(t, j)` pairs for input `x`),
   computable lexicographically-first witness extraction `lexFirstWitness` via `prefixOracle`,
   and proves `auxLang_in_inEXPSigmaP`: the combined query-answer and witness-bit language
   `auxLang` belongs to `EXP^{Σ_k^P}`.
3. **Concrete `ExpOracleProg` Self-Verifying Advice Tournament (Section 3):**
   Compiles `verifyCandidate`, `duelCandidates`, and the full `2^{p_adv(m)}`-candidate tournament
   into a concrete clocked `ExpOracleProg` (`tournamentProg`) running in `2^{poly(n)}` steps with
   oracle `O_{k-1} ∈ Σ_{k-1}^P`, proving `adviceTournament_in_EXPOracle`.
-/

set_option autoImplicit false

namespace PNP.BH92

/-! ## Section 1: Abstract Self-Verifying Advice Tournament -/

/-- Abstract adaptive deterministic oracle computation making `numQueries` sequential queries
to a verifiable existential oracle `O(φ) ↔ ∃ w, verif φ w = true`. -/
structure AdaptiveOracleRun (State Query Wit Out : Type) where
  -- Initial machine state.
  init : State
  -- Query posed from the current state.
  queryOf : State → Query
  -- Deterministic state transition upon receiving the oracle reply bit.
  step : State → Bool → State
  -- Final output extracted after all `numQueries` steps.
  finish : State → Out
  -- Total number of sequential queries.
  numQueries : Nat
  -- Witness verifier `verif φ w = true` certifying `O(φ) = true`.
  verif : Query → Wit → Bool

/-- State of `R` before query index `t` under reply stream `reply : Nat → Bool`. -/
def AdaptiveOracleRun.stateAt {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (reply : Nat → Bool) : Nat → S
  | 0 => R.init
  | t + 1 => R.step (R.stateAt reply t) (reply t)

/-- The `t`-th query posed by `R` under reply stream `reply`. -/
def AdaptiveOracleRun.queryAt {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (reply : Nat → Bool) (t : Nat) : Q :=
  R.queryOf (R.stateAt reply t)

/-- Final output of `R` under reply stream `reply`. -/
def AdaptiveOracleRun.outputWith {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (reply : Nat → Bool) : O :=
  R.finish (R.stateAt reply R.numQueries)

/-- True state trajectory of `R` when every query is answered by the true oracle `oracle`. -/
def AdaptiveOracleRun.trueStateAt {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool) : Nat → S
  | 0 => R.init
  | t + 1 =>
    let st := R.trueStateAt oracle t
    R.step st (oracle (R.queryOf st))

/-- True oracle reply at step `t` along `R`'s true trajectory. -/
def AdaptiveOracleRun.trueReply {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool) (t : Nat) : Bool :=
  oracle (R.queryOf (R.trueStateAt oracle t))

/-- True output of `R` against oracle `oracle`. -/
def AdaptiveOracleRun.trueOutput {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool) : O :=
  R.finish (R.trueStateAt oracle R.numQueries)

/-- Prefix-agreement invariance: if two reply streams agree on all steps `< t`, they reach the
exact same state and pose the exact same query at step `t`. -/
theorem AdaptiveOracleRun.stateAt_eq_of_prefix_eq {S Q W O : Type}
    (R : AdaptiveOracleRun S Q W O) (r₁ r₂ : Nat → Bool) :
    ∀ t : Nat, (∀ j < t, r₁ j = r₂ j) → R.stateAt r₁ t = R.stateAt r₂ t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [AdaptiveOracleRun.stateAt]
    rw [R.stateAt_eq_of_prefix_eq r₁ r₂ t (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h t (Nat.lt_succ_self t)]

/-- Prefix agreement implies identical queries at step `t`. -/
theorem AdaptiveOracleRun.queryAt_eq_of_prefix_eq {S Q W O : Type}
    (R : AdaptiveOracleRun S Q W O) (r₁ r₂ : Nat → Bool) {t : Nat}
    (h : ∀ j < t, r₁ j = r₂ j) :
    R.queryAt r₁ t = R.queryAt r₂ t :=
  congrArg R.queryOf (R.stateAt_eq_of_prefix_eq r₁ r₂ t h)

/-- `stateAt` under `trueReply` coincides with `trueStateAt`. -/
theorem AdaptiveOracleRun.stateAt_trueReply {S Q W O : Type}
    (R : AdaptiveOracleRun S Q W O) (oracle : Q → Bool) :
    ∀ t : Nat, R.stateAt (R.trueReply oracle) t = R.trueStateAt oracle t
  | 0 => rfl
  | t + 1 => by
    simp only [AdaptiveOracleRun.stateAt, AdaptiveOracleRun.trueStateAt,
      AdaptiveOracleRun.trueReply, R.stateAt_trueReply oracle t]

/-- Computable self-verification check: candidate `a` passes iff every `true` answer along `a`'s
simulated trace is backed by a verified witness `R.verif φ_t (wit a t) = true`. -/
def verifyCandidate {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) (a : Cand) : Bool :=
  (List.range R.numQueries).all (fun t => !ans a t || R.verif (R.queryAt (ans a) t) (wit a t))

/-- Characterization of `verifyCandidate = true`. -/
theorem verifyCandidate_eq_true_iff {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) (a : Cand) :
    verifyCandidate R ans wit a = true ↔
      ∀ t < R.numQueries, ans a t = true → R.verif (R.queryAt (ans a) t) (wit a t) = true := by
  simp only [verifyCandidate, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h t ht ha
    rcases h t ht with hf | hv
    · rw [ha] at hf; cases hf
    · exact hv
  · intro h t ht
    cases ha : ans a t
    · exact Or.inl rfl
    · exact Or.inr (h t ht ha)

/-- Least index `t < T` at which `f t ≠ g t`, or `none` if `f` and `g` agree on all `t < T`. -/
def firstDisagree (T : Nat) (f g : Nat → Bool) : Option Nat :=
  (List.range T).find? (fun t => f t != g t)

/-- `firstDisagree T f g = none` iff `f` and `g` agree on all `t < T`. -/
theorem firstDisagree_none_iff (T : Nat) (f g : Nat → Bool) :
    firstDisagree T f g = none ↔ ∀ t < T, f t = g t := by
  simp only [firstDisagree, List.find?_eq_none, List.mem_range, bne_iff_ne, not_not]

/-- Helper: `find?` on `List.range T` returns the strictly least matching index. -/
private theorem find?_range_some_spec (p : Nat → Bool) :
    ∀ (T t : Nat), (List.range T).find? p = some t →
      t < T ∧ p t = true ∧ ∀ j < t, p j = false := by
  intro T
  induction T with
  | zero => intro t h; simp at h
  | succ T ih =>
    intro t h
    rw [List.range_succ, List.find?_append] at h
    cases hf : (List.range T).find? p with
    | some t₀ =>
      rw [hf] at h
      simp only [Option.some_or] at h
      injection h with heq
      subst heq
      rcases ih t₀ hf with ⟨hlt, hp, hmin⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hp, hmin⟩
    | none =>
      rw [hf] at h
      simp only [Option.none_or, List.find?_cons] at h
      cases hpT : p T with
      | false =>
        rw [hpT] at h
        simp at h
      | true =>
        rw [hpT] at h
        injection h with heq
        subst heq
        have hnone : ∀ j < T, p j = false := by
          intro j hj
          have := (List.find?_eq_none.mp hf) j (List.mem_range.mpr hj)
          cases hpj : p j
          · rfl
          · exact absurd hpj this
        exact ⟨Nat.lt_succ_self T, hpT, hnone⟩

/-- Specification of `firstDisagree T f g = some t*`: `t* < T`, `f t* ≠ g t*`, and `f j = g j`
for every `j < t*`. -/
theorem firstDisagree_some_spec {T t : Nat} {f g : Nat → Bool}
    (h : firstDisagree T f g = some t) :
    t < T ∧ f t ≠ g t ∧ ∀ j < t, f j = g j := by
  rcases find?_range_some_spec (fun i => f i != g i) T t h with ⟨hlt, hne, hmin⟩
  refine ⟨hlt, bne_iff_ne.mp hne, fun j hj => ?_⟩
  have := hmin j hj
  simpa using this

/-- Buhrman–Homer pairwise disagreement duel between two candidates `a` and `b`:
if they agree on all `R.numQueries` replies, keep `a`; otherwise pick whichever answered `true`
at their first disagreement `t*`. -/
def duelCandidates {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (ans : Cand → Nat → Bool) (a b : Cand) : Cand :=
  match firstDisagree R.numQueries (ans a) (ans b) with
  | none => a
  | some t => if ans a t then a else b

/-- Full Buhrman–Homer self-verifying advice tournament over candidate list `cands`:
filter to self-verified candidates, then fold `duelCandidates` across all survivors. -/
def adviceTournament {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) (cands : List Cand) : Option Cand :=
  match cands.filter (verifyCandidate R ans wit) with
  | [] => none
  | c :: cs => some (cs.foldl (duelCandidates R ans) c)

/-- A reply stream `reply` is truthful on `R` relative to `oracle` iff every step `t < R.numQueries`
matches `oracle` on the query posed at step `t`. -/
def IsTruthfulOnRun {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool) (reply : Nat → Bool) : Prop :=
  ∀ t < R.numQueries, reply t = oracle (R.queryAt reply t)

/-- Any truthful reply stream matches `trueReply` bit-for-bit on all steps `< R.numQueries` and
produces the exact true oracle output `R.trueOutput oracle`. -/
theorem isTruthfulOnRun_agrees_with_oracle {S Q W O : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool) {reply : Nat → Bool} (ht : IsTruthfulOnRun R oracle reply) :
    (∀ t ≤ R.numQueries, R.stateAt reply t = R.trueStateAt oracle t) ∧
    (∀ t < R.numQueries, reply t = R.trueReply oracle t) ∧
    R.outputWith reply = R.trueOutput oracle := by
  have hst : ∀ t ≤ R.numQueries, R.stateAt reply t = R.trueStateAt oracle t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro hle
      have hlt : t < R.numQueries := Nat.lt_of_succ_le hle
      have hprev := ih (Nat.le_of_lt hlt)
      simp only [AdaptiveOracleRun.stateAt, AdaptiveOracleRun.trueStateAt]
      rw [ht t hlt, AdaptiveOracleRun.queryAt, hprev]
  refine ⟨hst, ?_, ?_⟩
  · intro t hlt
    rw [ht t hlt, AdaptiveOracleRun.queryAt, AdaptiveOracleRun.trueReply, hst t (Nat.le_of_lt hlt)]
  · unfold AdaptiveOracleRun.outputWith AdaptiveOracleRun.trueOutput
    rw [hst R.numQueries (le_refl _)]

/-- A candidate that is truthful and supplies valid witnesses always passes `verifyCandidate`. -/
theorem verifyCandidate_true_of_truthful {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) (a : Cand)
    (hwit : ∀ t < R.numQueries, ans a t = true → R.verif (R.queryAt (ans a) t) (wit a t) = true) :
    verifyCandidate R ans wit a = true :=
  (verifyCandidate_eq_true_iff R ans wit a).mpr hwit

/-- **Buhrman–Homer Pairwise Duel Soundness Lemma (`duelCandidates_preserves_truth`):**
Given two self-verified candidates `a` and `b`, if at least one is truthful relative to the
existential oracle `oracle` (`oracle q = true ↔ ∃ w, R.verif q w = true`), then
`duelCandidates R ans a b` is both self-verified and truthful. -/
theorem duelCandidates_preserves_truth {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool)
    (hSound : ∀ q w, R.verif q w = true → oracle q = true)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) (a b : Cand)
    (hva : verifyCandidate R ans wit a = true)
    (hvb : verifyCandidate R ans wit b = true)
    (htruth : IsTruthfulOnRun R oracle (ans a) ∨ IsTruthfulOnRun R oracle (ans b)) :
    verifyCandidate R ans wit (duelCandidates R ans a b) = true ∧
    IsTruthfulOnRun R oracle (ans (duelCandidates R ans a b)) := by
  unfold duelCandidates
  cases hfd : firstDisagree R.numQueries (ans a) (ans b) with
  | none =>
    have hagree : ∀ t < R.numQueries, ans a t = ans b t :=
      (firstDisagree_none_iff R.numQueries (ans a) (ans b)).mp hfd
    refine ⟨hva, ?_⟩
    rcases htruth with hta | htb
    · exact hta
    · intro t ht
      rw [hagree t ht, htb t ht,
        R.queryAt_eq_of_prefix_eq (ans a) (ans b) (fun j hj => hagree j (lt_trans hj ht))]
  | some t =>
    rcases firstDisagree_some_spec hfd with ⟨hlt, hne, hpre⟩
    have hqeq : R.queryAt (ans a) t = R.queryAt (ans b) t :=
      R.queryAt_eq_of_prefix_eq (ans a) (ans b) hpre
    cases ha : ans a t with
    | true =>
      simp only [ha, ite_true]
      refine ⟨hva, ?_⟩
      rcases htruth with hta | htb
      · exact hta
      · exfalso
        have hb : ans b t = false := by cases hb' : ans b t <;> simp_all
        have hwa : R.verif (R.queryAt (ans a) t) (wit a t) = true :=
          (verifyCandidate_eq_true_iff R ans wit a).mp hva t hlt ha
        have horacle : oracle (R.queryAt (ans b) t) = true := by
          rw [← hqeq]; exact hSound _ _ hwa
        have hbt := htb t hlt
        rw [hb, horacle] at hbt
        cases hbt
    | false =>
      simp only [ha, Bool.false_eq_true, ite_false]
      refine ⟨hvb, ?_⟩
      rcases htruth with hta | htb
      · exfalso
        have hb : ans b t = true := by cases hb' : ans b t <;> simp_all
        have hwb : R.verif (R.queryAt (ans b) t) (wit b t) = true :=
          (verifyCandidate_eq_true_iff R ans wit b).mp hvb t hlt hb
        have horacle : oracle (R.queryAt (ans a) t) = true := by
          rw [hqeq]; exact hSound _ _ hwb
        have hat := hta t hlt
        rw [ha, horacle] at hat
        cases hat
      · exact htb

/-- Fold invariant for `duelCandidates` over any list of self-verified candidates. -/
private theorem foldl_duelCandidates_preserves_truth {S Q W O Cand : Type}
    (R : AdaptiveOracleRun S Q W O) (oracle : Q → Bool)
    (hSound : ∀ q w, R.verif q w = true → oracle q = true)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W) :
    ∀ (cs : List Cand) (acc : Cand),
      verifyCandidate R ans wit acc = true →
      (∀ c ∈ cs, verifyCandidate R ans wit c = true) →
      (IsTruthfulOnRun R oracle (ans acc) ∨ ∃ c ∈ cs, IsTruthfulOnRun R oracle (ans c)) →
      verifyCandidate R ans wit (cs.foldl (duelCandidates R ans) acc) = true ∧
      IsTruthfulOnRun R oracle (ans (cs.foldl (duelCandidates R ans) acc))
  | [], acc, hacc, _, htr => by
    rcases htr with ht | ⟨c, hc, _⟩
    · exact ⟨hacc, ht⟩
    · simp at hc
  | c :: cs, acc, hacc, hall, htr => by
    have hvc : verifyCandidate R ans wit c = true := hall c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ cs, verifyCandidate R ans wit x = true :=
      fun x hx => hall x (List.mem_cons_of_mem c hx)
    simp only [List.foldl_cons]
    rcases htr with hta | ⟨w, hw, htw⟩
    · have hd := duelCandidates_preserves_truth R oracle hSound ans wit acc c hacc hvc (Or.inl hta)
      exact foldl_duelCandidates_preserves_truth R oracle hSound ans wit cs _ hd.1 hrest (Or.inl hd.2)
    · rcases List.mem_cons.mp hw with rfl | hmem
      · have hd := duelCandidates_preserves_truth R oracle hSound ans wit acc w hacc hvc (Or.inr htw)
        exact foldl_duelCandidates_preserves_truth R oracle hSound ans wit cs _ hd.1 hrest (Or.inl hd.2)
      · have hvd : verifyCandidate R ans wit (duelCandidates R ans acc c) = true := by
          unfold duelCandidates
          cases firstDisagree R.numQueries (ans acc) (ans c) with
          | none => exact hacc
          | some t => by_cases h : ans acc t = true <;> simp [h, hacc, hvc]
        exact foldl_duelCandidates_preserves_truth R oracle hSound ans wit cs _ hvd hrest
          (Or.inr ⟨w, hmem, htw⟩)

/-- **Buhrman–Homer Exact Tournament Theorem (`adviceTournament_exact`):**
If `cands` contains any truthful candidate `a_true` with valid witnesses, then `adviceTournament`
returns `some champ` whose entire simulated trace agrees bit-for-bit with the true oracle `oracle`
and yields the exact true output `R.trueOutput oracle`. -/
theorem adviceTournament_exact {S Q W O Cand : Type} (R : AdaptiveOracleRun S Q W O)
    (oracle : Q → Bool)
    (hSound : ∀ q w, R.verif q w = true → oracle q = true)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W)
    (cands : List Cand) (a_true : Cand)
    (hmem : a_true ∈ cands)
    (hver : verifyCandidate R ans wit a_true = true)
    (htruth : IsTruthfulOnRun R oracle (ans a_true)) :
    ∃ champ : Cand,
      adviceTournament R ans wit cands = some champ ∧
      verifyCandidate R ans wit champ = true ∧
      IsTruthfulOnRun R oracle (ans champ) ∧
      (∀ t < R.numQueries, ans champ t = R.trueReply oracle t) ∧
      R.outputWith (ans champ) = R.trueOutput oracle := by
  unfold adviceTournament
  have hmemF : a_true ∈ cands.filter (verifyCandidate R ans wit) :=
    List.mem_filter.mpr ⟨hmem, hver⟩
  cases hf : cands.filter (verifyCandidate R ans wit) with
  | nil => rw [hf] at hmemF; simp at hmemF
  | cons c cs =>
    rw [hf] at hmemF
    have hall : ∀ x ∈ c :: cs, verifyCandidate R ans wit x = true := fun x hx => by
      rw [← hf] at hx; exact (List.mem_filter.mp hx).2
    have hvc : verifyCandidate R ans wit c = true := hall c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, verifyCandidate R ans wit x = true :=
      fun x hx => hall x (List.mem_cons_of_mem c hx)
    have htr : IsTruthfulOnRun R oracle (ans c) ∨ ∃ x ∈ cs, IsTruthfulOnRun R oracle (ans x) := by
      rcases List.mem_cons.mp hmemF with rfl | hm
      · exact Or.inl htruth
      · exact Or.inr ⟨a_true, hm, htruth⟩
    have hfold := foldl_duelCandidates_preserves_truth R oracle hSound ans wit cs c hvc hcs htr
    have hag := isTruthfulOnRun_agrees_with_oracle R oracle hfold.2
    exact ⟨cs.foldl (duelCandidates R ans) c, rfl, hfold.1, hfold.2, hag.2.1, hag.2.2⟩

/-- **Order Independence of `adviceTournament`:**
Any two candidate lists that both contain a truthful verified candidate yield the exact same
output `R.trueOutput oracle`. -/
theorem adviceTournament_order_independent {S Q W O Cand : Type}
    (R : AdaptiveOracleRun S Q W O) (oracle : Q → Bool)
    (hSound : ∀ q w, R.verif q w = true → oracle q = true)
    (ans : Cand → Nat → Bool) (wit : Cand → Nat → W)
    (cands₁ cands₂ : List Cand) (a_true : Cand)
    (hmem₁ : a_true ∈ cands₁) (hmem₂ : a_true ∈ cands₂)
    (hver : verifyCandidate R ans wit a_true = true)
    (htruth : IsTruthfulOnRun R oracle (ans a_true)) :
    (adviceTournament R ans wit cands₁).map (fun c => R.outputWith (ans c)) =
      (adviceTournament R ans wit cands₂).map (fun c => R.outputWith (ans c)) := by
  rcases adviceTournament_exact R oracle hSound ans wit cands₁ a_true hmem₁ hver htruth with
    ⟨c₁, hc₁, _, _, _, ho₁⟩
  rcases adviceTournament_exact R oracle hSound ans wit cands₂ a_true hmem₂ hver htruth with
    ⟨c₂, hc₂, _, _, _, ho₂⟩
  rw [hc₁, hc₂]
  simp [ho₁, ho₂]

/-! ## Section 2: Fixed-Length Auxiliary Encoding and Prefix-Witness Extraction -/

/-- Fixed-length auxiliary encoding of `(tag, x, t, j)` for Buhrman–Homer's query/witness-bit
advice language. Its length depends strictly on `x.length`. -/
def encodeAux (tW jW : PolyBound) (tag : Bool) (x : Word) (t j : Nat) : Word :=
  pairWord x (tag :: (natToBitsFixed (tW.eval x.length) t ++ natToBitsFixed (jW.eval x.length) j))

/-- Exact length of `encodeAux tW jW tag x t j`: strictly a function of `n = x.length`. -/
def auxLen (tW jW : PolyBound) (n : Nat) : Nat :=
  2 * n + 3 + tW.eval n + jW.eval n

/-- Polynomial bound dominating `auxLen tW jW n`. -/
def auxLenPoly (tW jW : PolyBound) : PolyBound :=
  ((PolyBound.id.scale 2).add (PolyBound.const 3)).add (tW.add jW)

/-- `encodeAux` has exact length `auxLen tW jW x.length` independent of `tag`, `t`, and `j`. -/
theorem encodeAux_length (tW jW : PolyBound) (tag : Bool) (x : Word) (t j : Nat) :
    (encodeAux tW jW tag x t j).length = auxLen tW jW x.length := by
  simp only [encodeAux, auxLen, pairWord_length, List.length_cons, List.length_append,
    natToBitsFixed_length]
  omega

/-- `auxLen` is dominated by `auxLenPoly`. -/
theorem auxLen_le_poly (tW jW : PolyBound) (n : Nat) :
    auxLen tW jW n ≤ (auxLenPoly tW jW).eval n := by
  unfold auxLen auxLenPoly
  have hid := PolyBound.le_id_eval n
  have hsc := PolyBound.scale_eval 2 PolyBound.id n
  have hc3 := PolyBound.le_const_eval 3 n
  have ha1 := PolyBound.add_le_eval (PolyBound.id.scale 2) (PolyBound.const 3) n
  have ha2 := PolyBound.add_le_eval tW jW n
  have ha3 := PolyBound.add_le_eval ((PolyBound.id.scale 2).add (PolyBound.const 3)) (tW.add jW) n
  omega

/-- Decodes `(x, tag, t, j)` from a binary word produced by `encodeAux tW jW`. -/
def decodeAux (tW : PolyBound) (u : Word) : Word × Bool × Nat × Nat :=
  let p := unpairWord u
  let x := p.1
  let rest := p.2
  let tag := wordToBool rest
  let payload := rest.tail
  let tBits := payload.take (tW.eval x.length)
  let jBits := payload.drop (tW.eval x.length)
  (x, tag, bitsToNat tBits, bitsToNat jBits)

/-- Exact round-trip decoding of `encodeAux` whenever `t < 2 ^ tW(|x|)` and `j < 2 ^ jW(|x|)`. -/
theorem decodeAux_encodeAux (tW jW : PolyBound) (tag : Bool) (x : Word) {t j : Nat}
    (ht : t < 2 ^ tW.eval x.length) (hj : j < 2 ^ jW.eval x.length) :
    decodeAux tW (encodeAux tW jW tag x t j) = (x, tag, t, j) := by
  unfold decodeAux encodeAux
  simp only [unpairWord_pairWord, wordToBool, List.headD_cons, List.tail_cons]
  have htake :
      (natToBitsFixed (tW.eval x.length) t ++ natToBitsFixed (jW.eval x.length) j).take
        (tW.eval x.length) = natToBitsFixed (tW.eval x.length) t := by
    rw [List.take_append_of_le_length (by rw [natToBitsFixed_length]),
      List.take_of_length_le (by rw [natToBitsFixed_length])]
  have hdrop :
      (natToBitsFixed (tW.eval x.length) t ++ natToBitsFixed (jW.eval x.length) j).drop
        (tW.eval x.length) = natToBitsFixed (jW.eval x.length) j := by
    rw [List.drop_append_of_le_length (by rw [natToBitsFixed_length]),
      List.drop_of_length_le (by rw [natToBitsFixed_length]), List.nil_append]
  rw [htake, hdrop, bitsToNat_natToBitsFixed_of_lt ht, bitsToNat_natToBitsFixed_of_lt hj]

/-- One step of lexicographic prefix-witness search using `prefixOracle wBound B`. -/
def lexPrefixStep (wBound : PolyBound) (B : Word → Bool) (φ u : Word) : Word :=
  if prefixOracle wBound B (pairWord φ (u ++ [false])) then u ++ [false] else u ++ [true]

/-- Iterates `lexPrefixStep` for `k` steps starting from prefix `u`. -/
def lexPrefixIter (wBound : PolyBound) (B : Word → Bool) (φ : Word) : Nat → Word → Word
  | 0, u => u
  | k + 1, u => lexPrefixIter wBound B φ k (lexPrefixStep wBound B φ u)

/-- Lexicographically first witness of length `wBound.eval φ.length` extracted by bit-by-bit
prefix search against `prefixOracle wBound B`. -/
def lexFirstWitness (wBound : PolyBound) (B : Word → Bool) (φ : Word) : Word :=
  lexPrefixIter wBound B φ (wBound.eval φ.length) []

/-- Length of `lexPrefixIter` grows by exactly `k`. -/
theorem lexPrefixIter_length (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    ∀ k u, (lexPrefixIter wBound B φ k u).length = u.length + k
  | 0, u => by simp [lexPrefixIter]
  | k + 1, u => by
    simp only [lexPrefixIter, lexPrefixIter_length wBound B φ k]
    unfold lexPrefixStep
    split <;> simp <;> omega

/-- Length of `lexFirstWitness` equals `wBound.eval φ.length`. -/
theorem lexFirstWitness_length (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    (lexFirstWitness wBound B φ).length = wBound.eval φ.length := by
  simpa [lexFirstWitness] using lexPrefixIter_length wBound B φ (wBound.eval φ.length) []

/-- Loop invariant for `lexPrefixIter`: if `u` extends to a valid witness of total length
`wBound.eval φ.length`, then iterating `wBound.eval φ.length - u.length` steps yields a full
valid witness `w` with `B (pairWord φ w) = true`. -/
private theorem lexPrefixIter_sound (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    ∀ k u, u.length + k = wBound.eval φ.length →
      (∃ v : Word, v.length = k ∧ B (pairWord φ (u ++ v)) = true) →
      B (pairWord φ (lexPrefixIter wBound B φ k u)) = true
  | 0, u, _, ⟨v, hvlen, hBv⟩ => by
    have hnil : v = [] := List.eq_nil_of_length_eq_zero hvlen
    subst hnil
    simpa [lexPrefixIter] using hBv
  | k + 1, u, hlen, ⟨v, hvlen, hBv⟩ => by
    simp only [lexPrefixIter]
    unfold lexPrefixStep
    by_cases h0 : prefixOracle wBound B (pairWord φ (u ++ [false])) = true
    · simp only [h0, ite_true]
      rw [prefixOracle_pairWord_iff] at h0
      rcases h0 with ⟨_, v', hv'len, hBv'⟩
      apply lexPrefixIter_sound wBound B φ k (u ++ [false]) (by simp; omega)
      exact ⟨v', by simp at hv'len; omega, hBv'⟩
    · simp only [h0, Bool.false_eq_true, ite_false]
      cases v with
      | nil => simp at hvlen
      | cons b bs =>
        have hbs : bs.length = k := by simp at hvlen; omega
        cases b with
        | false =>
          exfalso
          apply h0
          rw [prefixOracle_pairWord_iff]
          refine ⟨by simp; omega, bs, by simp; omega, ?_⟩
          simpa [List.append_assoc] using hBv
        | true =>
          apply lexPrefixIter_sound wBound B φ k (u ++ [true]) (by simp; omega)
          exact ⟨bs, hbs, by simpa [List.append_assoc] using hBv⟩

/-- **Soundness of Prefix-Witness Extraction:**
Whenever `φ` has any valid witness of length `wBound.eval φ.length`, `lexFirstWitness` returns a
valid witness `w` of exact length `wBound.eval φ.length` satisfying `B (pairWord φ w) = true`. -/
theorem lexFirstWitness_sound (wBound : PolyBound) (B : Word → Bool) (φ : Word)
    (hex : ∃ w : Word, w.length = wBound.eval φ.length ∧ B (pairWord φ w) = true) :
    B (pairWord φ (lexFirstWitness wBound B φ)) = true := by
  apply lexPrefixIter_sound wBound B φ (wBound.eval φ.length) [] (by simp)
  simpa using hex

/-- Extracts the `target`-th oracle query asked during `execLoop`, updating `captured` once
the query index reaches `target`. -/
def captureLoop (stepQ : Regs → Nat → Option Word → Option Word)
    (stepF : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Option Word → Option Word
  | 0, _, _, cap => cap
  | k + 1, regs, qi, cap =>
    let cap1 := stepQ regs qi cap
    let r1 := stepF regs qi
    captureLoop stepQ stepF k r1.1 r1.2.2 cap1

/-- Extracts the `target`-th oracle query posed during `execProgStep R p regs qIdx`, returning
`some φ` if query index `target` is reached (and `cap` was `none`), or preserving `cap`. -/
def captureQueryStep (R : Nat → Word → Bool) (target : Nat) (p : ExpOracleProg)
    (regs : Regs) (qIdx : Nat) (cap : Option Word) : Option Word :=
  match p with
  | .skip => cap
  | .assign _ _ => cap
  | .query _ src => if qIdx = target then some (regs src) else cap
  | .seq p1 p2 =>
    let cap1 := captureQueryStep R target p1 regs qIdx cap
    let r1 := execProgStep R p1 regs qIdx
    captureQueryStep R target p2 r1.1 r1.2.2 cap1
  | .ite c t f =>
    if wordToBool (regs c) then captureQueryStep R target t regs qIdx cap
    else captureQueryStep R target f regs qIdx cap
  | .loop b body =>
    captureLoop (captureQueryStep R target body) (execProgStep R body)
      (bitsToNat (regs b)) regs qIdx cap

/-- The `t`-th query posed by `p` on input `x` under reply stream `R` (defaulting to `[]` if
fewer than `t + 1` queries are made). -/
def nthQueryWord (R : Nat → Word → Bool) (p : ExpOracleProg) (x : Word) (t : Nat) : Word :=
  (captureQueryStep R t p (initRegs x) 0 none).getD []

/-- Any captured query from an execution of total cost `≤ B` has length strictly `< B`. -/
theorem captureQueryStep_length_lt (R : Nat → Word → Bool) (target B : Nat)
    (p : ExpOracleProg) (regs : Regs) (qIdx : Nat) (cap : Option Word)
    (hcap : ∀ w, cap = some w → w.length < B)
    (hB : execCostStep R p regs qIdx ≤ B) :
    ∀ w, captureQueryStep R target p regs qIdx cap = some w → w.length < B := by
  induction p generalizing regs qIdx cap with
  | skip => exact hcap
  | assign _ _ => exact hcap
  | query dst src =>
    simp only [execCostStep, execProgStep] at hB
    simp only [captureQueryStep]
    by_cases h : qIdx = target
    · simp only [h, ite_true]
      intro w hw; injection hw with heq; subst heq; omega
    · simp only [h, ite_false]; exact hcap
  | seq p1 p2 ih1 ih2 =>
    simp only [execCostStep, execProgStep] at hB
    simp only [captureQueryStep]
    exact ih2 _ _ _ (ih1 regs qIdx cap hcap (by simp [execCostStep]; omega))
      (by simp [execCostStep]; omega)
  | ite c t f iht ihf =>
    simp only [execCostStep, execProgStep] at hB
    simp only [captureQueryStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at hB ⊢
      exact iht regs qIdx cap hcap (by simp [execCostStep]; omega)
    · simp only [hc, Bool.false_eq_true, ite_false] at hB ⊢
      exact ihf regs qIdx cap hcap (by simp [execCostStep]; omega)
  | loop b body ih =>
    simp only [execCostStep, execProgStep] at hB
    simp only [captureQueryStep]
    suffices hloop : ∀ k reg qi c0,
        (∀ w, c0 = some w → w.length < B) →
        (execLoop (execProgStep R body) k reg qi).2.1 ≤ B →
        ∀ w, captureLoop (captureQueryStep R target body) (execProgStep R body) k reg qi c0 =
          some w → w.length < B by
      exact hloop (bitsToNat (regs b)) regs qIdx cap hcap (by omega)
    intro k
    induction k with
    | zero => intro reg qi c0 hc0 _ w hw; exact hc0 w hw
    | succ k ihk =>
      intro reg qi c0 hc0 hlk w hw
      simp only [execLoop] at hlk
      simp only [captureLoop] at hw
      exact ihk _ _ _ (ih reg qi c0 hc0 (by simp [execCostStep]; omega)) (by omega) w hw

/-- Every `nthQueryWord` of a `B`-clocked execution has length `≤ B`. -/
theorem nthQueryWord_length_le (R : Nat → Word → Bool) (p : ExpOracleProg) (x : Word)
    (t B : Nat) (hB : execCostStep R p (initRegs x) 0 ≤ B) :
    (nthQueryWord R p x t).length ≤ B := by
  unfold nthQueryWord
  cases hc : captureQueryStep R t p (initRegs x) 0 none with
  | none => simp
  | some w =>
    simp only [Option.getD_some]
    exact Nat.le_of_lt (captureQueryStep_length_lt R t B p (initRegs x) 0 none
      (fun _ h => by cases h) hB w hc)

/-- Combined Buhrman–Homer auxiliary language `auxLang`:
- on `encodeAux tW jW false x t j`, returns `A (nthQueryWord A P_M x t)`;
- on `encodeAux tW jW true x t j`, returns bit `j` of `lexFirstWitness wBound B (nthQueryWord A P_M x t)`. -/
def auxLang (P_M : ExpOracleProg) (tW wBound : PolyBound) (B : Word → Bool) (u : Word) : Bool :=
  let dec := decodeAux tW u
  let x := dec.1
  let tag := dec.2.1
  let t := dec.2.2.1
  let j := dec.2.2.2
  let A : Word → Bool := fun φ => prefixOracle wBound B (pairWord φ [])
  let φ := nthQueryWord (fun _ q => A q) P_M x t
  if tag then (lexFirstWitness wBound B φ).getD j false else A φ

/-- Query-capture handler replacing each `.query dst src` in `P_M` with:
check `rQCount == rTargetT`, capture `regs src` into `rCaptured`, query `O(pairWord (regs src) [])`,
and increment `rQCount`. -/
def captureHandler (off : Nat) (dst src : Nat) : ExpOracleProg :=
  let rTargetT := off + 5
  let rQCount := off + 7
  let rCaptured := off + 8
  let rTmpEq := off + 9
  let rTmpPair := off + 10
  let rZero := off + 11
  seqList [
    .assign rTmpEq (.eqWord rQCount rTargetT),
    .ite rTmpEq (.assign rCaptured (.copy src)) .skip,
    .assign rTmpPair (.pair src rZero),
    .query dst rTmpPair,
    .assign rQCount (.succBin rQCount)
  ]

/-- One iteration of the lexicographic prefix-witness search loop inside `auxProg`. -/
def prefixSearchBody (off : Nat) : ExpOracleProg :=
  let rCaptured := off + 8
  let rU := off + 13
  let rCand := off + 14
  let rTmpPair := off + 10
  let rAns := off + 15
  let rBitF := off + 16
  let rBitT := off + 17
  seqList [
    .assign rCand (.append rU rBitF),
    .assign rTmpPair (.pair rCaptured rCand),
    .query rAns rTmpPair,
    .ite rAns (.assign rU (.copy rCand)) (.assign rU (.append rU rBitT))
  ]

/-- Stage 1 of `auxProg`: decodes `(x, tag, t, j)` from register `0`, clears registers `< off`,
and loads `x` into register `0`. -/
def auxDecodeProg (off : Nat) (tW : PolyBound) : ExpOracleProg :=
  .seq
    (seqList [
      .assign off (.unpairFst 0),
      .assign (off + 1) (.unpairSnd 0),
      .assign (off + 2) (.headBit (off + 1)),
      .assign (off + 3) (.tail (off + 1)),
      .assign (off + 4) (.polyEval tW off),
      .assign (off + 18) (.takeBits (off + 3) (off + 4)),
      .assign (off + 11) (.const []),
      .assign (off + 5) (.addBin (off + 18) (off + 11)),
      .assign (off + 6) (.dropBits (off + 3) (off + 4)),
      .assign (off + 7) (.const []),
      .assign (off + 8) (.const [])
    ])
    (.seq (clearRegs 0 off) (.assign 0 (.copy off)))

/-- Stage 3 of `auxProg`: if `tag = true`, extracts bit `j` of `lexFirstWitness` via prefix
search; if `tag = false`, queries `O(pairWord rCaptured [])`. -/
def auxPostProg (off : Nat) (wBound : PolyBound) : ExpOracleProg :=
  .ite (off + 2)
    (seqList [
      .assign (off + 12) (.polyEval wBound (off + 8)),
      .assign (off + 13) (.const []),
      .assign (off + 16) (.const [false]),
      .assign (off + 17) (.const [true]),
      .loop (off + 12) (prefixSearchBody off),
      .assign 0 (.getBit (off + 13) (off + 6))
    ])
    (seqList [
      .assign (off + 10) (.pair (off + 8) (off + 11)),
      .query 0 (off + 10)
    ])

/-- Concrete `ExpOracleProg` deciding `auxLang P_M tW wBound B` with oracle
`prefixOracle wBound B` in `2^{poly(|u|)}` steps. -/
def auxProg (P_M : ExpOracleProg) (tW wBound : PolyBound) : ExpOracleProg :=
  let off := max P_M.maxReg 1
  .seq (auxDecodeProg off tW)
    (.seq (P_M.replaceOracle (captureHandler off)) (auxPostProg off wBound))

/-- Every query increments `qIdx` by `1` and costs at least `1` step, so
`execNextQStep R p regs q₀ ≤ q₀ + execCostStep R p regs q₀`. -/
theorem execNextQStep_le_add_cost (R : Nat → Word → Bool) (p : ExpOracleProg) (regs : Regs)
    (q₀ : Nat) :
    execNextQStep R p regs q₀ ≤ q₀ + execCostStep R p regs q₀ := by
  induction p generalizing regs q₀ with
  | skip => simp [execNextQStep, execCostStep, execProgStep]
  | assign _ _ => simp [execNextQStep, execCostStep, execProgStep]
  | query _ _ => simp [execNextQStep, execCostStep, execProgStep]
  | seq p1 p2 ih1 ih2 =>
    simp only [execNextQStep, execCostStep, execProgStep]
    have h1 := ih1 regs q₀
    have h2 := ih2 (execProgStep R p1 regs q₀).1 (execProgStep R p1 regs q₀).2.2
    simp only [execNextQStep, execCostStep] at h1 h2
    omega
  | ite c t f iht ihf =>
    simp only [execNextQStep, execCostStep, execProgStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true]
      have ht := iht regs q₀; simp only [execNextQStep, execCostStep] at ht; omega
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hf := ihf regs q₀; simp only [execNextQStep, execCostStep] at hf; omega
  | loop b body ih =>
    simp only [execNextQStep, execCostStep, execProgStep]
    suffices hloop : ∀ k r q,
        (execLoop (execProgStep R body) k r q).2.2 ≤
          q + (execLoop (execProgStep R body) k r q).2.1 by
      have hl := hloop (bitsToNat (regs b)) regs q₀
      omega
    intro k
    induction k with
    | zero => intro r q; simp [execLoop]
    | succ k ihk =>
      intro r q
      simp only [execLoop]
      have h1 := ih r q; simp only [execNextQStep, execCostStep] at h1
      have h2 := ihk (execProgStep R body r q).1 (execProgStep R body r q).2.2
      omega

/-- Reusable exponential-domination helper `m + 270 ≤ 2 ^ (m + 40)`. -/
private theorem add_270_le_pow2_add_40 (m : Nat) : m + 270 ≤ 2 ^ (m + 40) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 1 + 40) = 2 ^ (k + 40) * 2 := by
      rw [show k + 1 + 40 = (k + 40) + 1 by omega, Nat.pow_succ]
    omega

/-- Pointwise lookup at the updated register. -/
theorem regUpdate_self (regs : Regs) (r : Nat) (w : Word) :
    regUpdate regs r w r = w := by
  simp [regUpdate]

/-- Pointwise lookup at an untouched register. -/
theorem regUpdate_other (regs : Regs) {r₁ r₂ : Nat} (h : r₂ ≠ r₁) (w : Word) :
    regUpdate regs r₁ w r₂ = regs r₂ := by
  simp [regUpdate, h]

/-- Step-equation for sequential composition `.seq` using separated parts (avoids unfolding inner
subprograms or nested `regUpdate` terms). -/
theorem execProgStep_seq_parts (R : Nat → Word → Bool) (p1 p2 : ExpOracleProg)
    (regs r1 : Regs) (q q1 : Nat)
    (h1r : (execProgStep R p1 regs q).1 = r1)
    (h1q : (execProgStep R p1 regs q).2.2 = q1) :
    execProgStep R (.seq p1 p2) regs q =
      let r2 := execProgStep R p2 r1 q1
      (r2.1, (execProgStep R p1 regs q).2.1 + r2.2.1, r2.2.2) := by
  simp [execProgStep, h1r, h1q]

/-- Single-step semantics and cost bound for `captureHandler off dst src`. -/
private theorem execProgStep_captureHandler (R : Nat → Word → Bool) (off B t dst src q₀ : Nat)
    (regs' : Regs) (cap : Option Word)
    (hdst : dst < off) (hsrc : src < off)
    (hZero : regs' (off + 11) = [])
    (hTarget : regs' (off + 5) = natToBits t)
    (hQCount : regs' (off + 7) = natToBits q₀)
    (hCap : regs' (off + 8) = cap.getD [])
    (hCapLen : (regs' (off + 8)).length ≤ B)
    (hqlen : (regs' src).length < B)
    (hnbq : (natToBits q₀).length ≤ B)
    (hnbq1 : (natToBits (q₀ + 1)).length ≤ B)
    (htLen : (natToBits t).length ≤ B) :
    let res := execProgStep R (captureHandler off dst src) regs' q₀
    let cap' := if q₀ = t then some (regs' src) else cap
    (∀ r < off, res.1 r = regUpdate regs' dst [R q₀ (pairWord (regs' src) [])] r) ∧
    res.1 (off + 11) = [] ∧
    res.1 (off + 5) = natToBits t ∧
    res.1 (off + 7) = natToBits (q₀ + 1) ∧
    res.1 (off + 8) = cap'.getD [] ∧
    (res.1 (off + 8)).length ≤ B ∧
    res.1 (off + 2) = regs' (off + 2) ∧
    res.1 (off + 6) = regs' (off + 6) ∧
    res.2.2 = q₀ + 1 ∧
    res.2.1 ≤ 12 * B + 20 := by
  have hbeq : (natToBits q₀ == natToBits t) = decide (q₀ = t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; have := congrArg bitsToNat h; simpa [bitsToNat_natToBits] using this
    · intro h; subst h; rfl
  have hpl : (pairWord (regs' src) []).length = 2 * (regs' src).length + 2 := by
    simp [pairWord_length]
  set r1 : Regs := regUpdate regs' (off + 9) [decide (q₀ = t)]
  set r2 : Regs := if q₀ = t then regUpdate r1 (off + 8) (regs' src) else r1
  set r3 : Regs := regUpdate r2 (off + 10) (pairWord (regs' src) [])
  set r4 : Regs := regUpdate r3 dst [R q₀ (pairWord (regs' src) [])]
  set r5 : Regs := regUpdate r4 (off + 7) (natToBits (q₀ + 1))
  have hs1 : execProgStep R (.assign (off + 9) (.eqWord (off + 7) (off + 5))) regs' q₀ =
      (r1, 1 + ((natToBits q₀).length + (natToBits t).length) + 1, q₀) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hQCount, hTarget, hbeq, r1]
  have hs2 :
      (execProgStep R (.ite (off + 9) (.assign (off + 8) (.copy src)) .skip) r1 q₀).1 = r2 ∧
      (execProgStep R (.ite (off + 9) (.assign (off + 8) (.copy src)) .skip) r1 q₀).2.1 ≤
        2 * (regs' src).length + 3 ∧
      (execProgStep R (.ite (off + 9) (.assign (off + 8) (.copy src)) .skip) r1 q₀).2.2 = q₀ := by
    have h9 : r1 (off + 9) = [decide (q₀ = t)] := regUpdate_self ..
    have hsr : r1 src = regs' src := regUpdate_other _ (by omega) _
    by_cases hqt : q₀ = t
    · simp only [execProgStep, h9, hqt, decide_true, wordToBool, List.headD_cons, ite_true,
        evalWordOp, wordOpCost, wordOpInputLen, hsr, r2]
      exact ⟨trivial, by omega, trivial⟩
    · simp only [execProgStep, h9, hqt, decide_false, wordToBool, List.headD_cons,
        Bool.false_eq_true, ite_false, r2]
      exact ⟨trivial, by omega, trivial⟩
  have hr2_get : ∀ r, r ≠ off + 8 → r ≠ off + 9 → r2 r = regs' r := by
    intro r h8 h9
    by_cases hqt : q₀ = t
    · simp only [r2, hqt, ite_true, regUpdate_other _ h8, r1, regUpdate_other _ h9]
    · simp only [r2, hqt, ite_false, r1, regUpdate_other _ h9]
  have hr2_src : r2 src = regs' src := hr2_get src (by omega) (by omega)
  have hr2_zero : r2 (off + 11) = [] := by rw [hr2_get (off + 11) (by omega) (by omega), hZero]
  have hs3 : execProgStep R (.assign (off + 10) (.pair src (off + 11))) r2 q₀ =
      (r3, (pairWord (regs' src) []).length + (regs' src).length + 1, q₀) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr2_src, hr2_zero, r3]
  have hr3_10 : r3 (off + 10) = pairWord (regs' src) [] := regUpdate_self ..
  have hs4 : execProgStep R (.query dst (off + 10)) r3 q₀ =
      (r4, (pairWord (regs' src) []).length + 1, q₀ + 1) := by
    simp [execProgStep, hr3_10, r4]
  have hr4_7 : r4 (off + 7) = natToBits q₀ := by
    rw [show r4 (off + 7) = r3 (off + 7) from regUpdate_other _ (by omega) _,
      show r3 (off + 7) = r2 (off + 7) from regUpdate_other _ (by omega) _,
      hr2_get (off + 7) (by omega) (by omega), hQCount]
  have hs5 : execProgStep R (.assign (off + 7) (.succBin (off + 7))) r4 (q₀ + 1) =
      (r5, (natToBits (q₀ + 1)).length + (natToBits q₀).length + 1, q₀ + 1) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr4_7, bitsToNat_natToBits, r5]
  have hrun :
      execProgStep R (captureHandler off dst src) regs' q₀ =
        (r5,
          (1 + ((natToBits q₀).length + (natToBits t).length) + 1) +
            ((execProgStep R (.ite (off + 9) (.assign (off + 8) (.copy src)) .skip) r1 q₀).2.1 +
              (((pairWord (regs' src) []).length + (regs' src).length + 1) +
                (((pairWord (regs' src) []).length + 1) +
                  ((natToBits (q₀ + 1)).length + (natToBits q₀).length + 1)))),
          q₀ + 1) := by
    unfold captureHandler
    simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ r1 _ q₀ (by rw [hs1]) (by rw [hs1]), hs1]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r2 _ q₀ hs2.1 hs2.2.2]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r3 _ q₀ (by rw [hs3]) (by rw [hs3]), hs3]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r4 _ (q₀ + 1) (by rw [hs4]) (by rw [hs4]), hs4]
    dsimp only
    rw [hs5]
  rw [hrun]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro r hr
    rw [show r5 r = r4 r from regUpdate_other _ (by omega) _]
    by_cases heq : r = dst
    · subst heq; simp [r4, regUpdate_self]
    · rw [show r4 r = r3 r from regUpdate_other _ heq _,
        show r3 r = r2 r from regUpdate_other _ (by omega) _,
        hr2_get r (by omega) (by omega), regUpdate_other _ heq]
  · rw [show r5 (off + 11) = r4 (off + 11) from regUpdate_other _ (by omega) _,
      show r4 (off + 11) = r3 (off + 11) from regUpdate_other _ (by omega) _,
      show r3 (off + 11) = r2 (off + 11) from regUpdate_other _ (by omega) _, hr2_zero]
  · rw [show r5 (off + 5) = r4 (off + 5) from regUpdate_other _ (by omega) _,
      show r4 (off + 5) = r3 (off + 5) from regUpdate_other _ (by omega) _,
      show r3 (off + 5) = r2 (off + 5) from regUpdate_other _ (by omega) _,
      hr2_get (off + 5) (by omega) (by omega), hTarget]
  · exact regUpdate_self ..
  · rw [show r5 (off + 8) = r4 (off + 8) from regUpdate_other _ (by omega) _,
      show r4 (off + 8) = r3 (off + 8) from regUpdate_other _ (by omega) _,
      show r3 (off + 8) = r2 (off + 8) from regUpdate_other _ (by omega) _]
    by_cases hqt : q₀ = t
    · simp [r2, hqt, regUpdate_self]
    · simp [r2, hqt, r1, regUpdate_other _ (by omega : off + 8 ≠ off + 9), hCap]
  · rw [show r5 (off + 8) = r4 (off + 8) from regUpdate_other _ (by omega) _,
      show r4 (off + 8) = r3 (off + 8) from regUpdate_other _ (by omega) _,
      show r3 (off + 8) = r2 (off + 8) from regUpdate_other _ (by omega) _]
    by_cases hqt : q₀ = t
    · simp only [r2, hqt, ite_true, regUpdate_self]; omega
    · simp only [r2, hqt, ite_false, r1, regUpdate_other _ (by omega : off + 8 ≠ off + 9)]; exact hCapLen
  · rw [show r5 (off + 2) = r4 (off + 2) from regUpdate_other _ (by omega) _,
      show r4 (off + 2) = r3 (off + 2) from regUpdate_other _ (by omega) _,
      show r3 (off + 2) = r2 (off + 2) from regUpdate_other _ (by omega) _,
      hr2_get (off + 2) (by omega) (by omega)]
  · rw [show r5 (off + 6) = r4 (off + 6) from regUpdate_other _ (by omega) _,
      show r4 (off + 6) = r3 (off + 6) from regUpdate_other _ (by omega) _,
      show r3 (off + 6) = r2 (off + 6) from regUpdate_other _ (by omega) _,
      hr2_get (off + 6) (by omega) (by omega)]
  · have := hs2.2.1
    omega

/-- Structural simulation & capture lemma for `P_M.replaceOracle (captureHandler off)`.
Tracks both exact register simulation on `< off`, exact query capture into `off + 8`, and
step-cost bound for ANY reply stream `R : Nat → Word → Bool`. -/
private theorem execProgStep_captureSim
    (R : Nat → Word → Bool) (off B t : Nat)
    (p : ExpOracleProg) (hp : p.maxReg ≤ off)
    (regs regs' : Regs) (q₀ : Nat) (cap : Option Word)
    (hZero : regs' (off + 11) = [])
    (hTarget : regs' (off + 5) = natToBits t)
    (hQCount : regs' (off + 7) = natToBits q₀)
    (hCap : regs' (off + 8) = cap.getD [])
    (hCapLen : (regs' (off + 8)).length ≤ B)
    (hAgree : ∀ r < off, regs' r = regs r)
    (hCost : execCostStep (fun qi φ => R qi (pairWord φ [])) p regs q₀ ≤ B)
    (htLen : (natToBits t).length ≤ B)
    (hQBound : q₀ + execCostStep (fun qi φ => R qi (pairWord φ [])) p regs q₀ ≤ B) :
    let simR : Nat → Word → Bool := fun qi φ => R qi (pairWord φ [])
    let resSim := execProgStep simR p regs q₀
    let resRep := execProgStep R (p.replaceOracle (captureHandler off)) regs' q₀
    let capFin := captureQueryStep simR t p regs q₀ cap
    (∀ r < off, resRep.1 r = resSim.1 r) ∧
    resRep.1 (off + 11) = [] ∧
    resRep.1 (off + 5) = natToBits t ∧
    resRep.1 (off + 7) = natToBits resSim.2.2 ∧
    resRep.1 (off + 8) = capFin.getD [] ∧
    (resRep.1 (off + 8)).length ≤ B ∧
    resRep.1 (off + 2) = regs' (off + 2) ∧
    resRep.1 (off + 6) = regs' (off + 6) ∧
    resRep.2.2 = resSim.2.2 ∧
    resRep.2.1 ≤ resSim.2.1 * (12 * B + 20) := by
  induction p generalizing regs regs' q₀ cap with
  | skip =>
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep]
    exact ⟨hAgree, hZero, hTarget, hQCount, hCap, hCapLen, trivial, trivial, trivial, by omega⟩
  | assign dst op =>
    simp only [ExpOracleProg.maxReg] at hp
    have hdst : dst < off := by omega
    have hop : op.maxReg ≤ off := by omega
    have hev : evalWordOp op regs' = evalWordOp op regs :=
      evalWordOp_congr op (fun r hr => hAgree r (lt_of_lt_of_le hr hop))
    have hwc : wordOpCost op regs' = wordOpCost op regs :=
      wordOpCost_congr op (fun r hr => hAgree r (lt_of_lt_of_le hr hop))
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep, hev, hwc]
    have hne : ∀ k, off + k ≠ dst := fun k => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, Nat.le_mul_of_pos_right _ (by omega)⟩
    · intro r hr
      by_cases heq : r = dst
      · subst heq; simp [regUpdate]
      · simp [regUpdate, heq, hAgree r hr]
    · simp [regUpdate, hne 11, hZero]
    · simp [regUpdate, hne 5, hTarget]
    · simp [regUpdate, hne 7, hQCount]
    · simp [regUpdate, hne 8, hCap]
    · simp [regUpdate, hne 8, hCapLen]
    · simp [regUpdate, hne 2]
    · simp [regUpdate, hne 6]
  | query dst src =>
    simp only [ExpOracleProg.maxReg] at hp
    have hdst : dst < off := by omega
    have hsrc : src < off := by omega
    have hsrceq : regs' src = regs src := hAgree src hsrc
    simp only [execCostStep, execProgStep] at hCost hQBound
    have hqlen : (regs' src).length < B := by rw [hsrceq]; omega
    have hnbq : (natToBits q₀).length ≤ B := le_trans (natToBits_length_le q₀) (by omega)
    have hnbq1 : (natToBits (q₀ + 1)).length ≤ B := le_trans (natToBits_length_le (q₀ + 1)) (by omega)
    have hh := execProgStep_captureHandler R off B t dst src q₀ regs' cap hdst hsrc
      hZero hTarget hQCount hCap hCapLen hqlen hnbq hnbq1 htLen
    rcases hh with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep]
    rw [hsrceq] at h1 h5
    refine ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    · intro r hr
      rw [h1 r hr]
      by_cases heq : r = dst
      · subst heq; simp [regUpdate]
      · simp [regUpdate, heq, hAgree r hr]
    · have hm : 1 * (12 * B + 20) ≤ ((regs src).length + 1) * (12 * B + 20) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.maxReg] at hp
    simp only [execCostStep, execProgStep] at hCost hQBound
    have hq1_le := execNextQStep_le_add_cost (fun qi φ => R qi (pairWord φ [])) p1 regs q₀
    simp only [execNextQStep, execCostStep] at hq1_le
    have h1 := ih1 (by omega) regs regs' q₀ cap hZero hTarget hQCount hCap hCapLen hAgree
      (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
    rcases h1 with ⟨h1ag, h1z, h1t, h1qc, h1cap, h1clen, h1tag, h1j, h1q, h1c⟩
    have h2 := ih2 (by omega)
      (execProgStep (fun qi φ => R qi (pairWord φ [])) p1 regs q₀).1
      (execProgStep R (p1.replaceOracle (captureHandler off)) regs' q₀).1
      (execProgStep (fun qi φ => R qi (pairWord φ [])) p1 regs q₀).2.2
      (captureQueryStep (fun qi φ => R qi (pairWord φ [])) t p1 regs q₀ cap)
      h1z h1t h1qc h1cap h1clen h1ag
      (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
    rcases h2 with ⟨h2ag, h2z, h2t, h2qc, h2cap, h2clen, h2tag, h2j, h2q, h2c⟩
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep, h1q]
    refine ⟨h2ag, h2z, h2t, h2qc, h2cap, h2clen, by rw [h2tag, h1tag], by rw [h2j, h1j], h2q, ?_⟩
    rw [Nat.add_mul]
    omega
  | ite c tBranch fBranch iht ihf =>
    simp only [ExpOracleProg.maxReg] at hp
    have hc : regs' c = regs c := hAgree c (by omega)
    simp only [execCostStep, execProgStep] at hCost hQBound
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep, hc]
    by_cases hcond : wordToBool (regs c) = true
    · simp only [hcond, ite_true] at hCost hQBound ⊢
      have ht := iht (by omega) regs regs' q₀ cap hZero hTarget hQCount hCap hCapLen hAgree
        (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      rcases ht with ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', hc'⟩
      refine ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', ?_⟩
      rw [Nat.add_mul]
      omega
    · simp only [hcond, Bool.false_eq_true, ite_false] at hCost hQBound ⊢
      have hf := ihf (by omega) regs regs' q₀ cap hZero hTarget hQCount hCap hCapLen hAgree
        (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      rcases hf with ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', hc'⟩
      refine ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', ?_⟩
      rw [Nat.add_mul]
      omega
  | loop b body ih =>
    simp only [ExpOracleProg.maxReg] at hp
    have hb : regs' b = regs b := hAgree b (by omega)
    simp only [execCostStep, execProgStep] at hCost hQBound
    simp only [ExpOracleProg.replaceOracle, execProgStep, captureQueryStep, hb]
    suffices hloop : ∀ k r r' q c0,
        r' (off + 11) = [] →
        r' (off + 5) = natToBits t →
        r' (off + 7) = natToBits q →
        r' (off + 8) = c0.getD [] →
        (r' (off + 8)).length ≤ B →
        (∀ i < off, r' i = r i) →
        (execLoop (execProgStep (fun qi φ => R qi (pairWord φ [])) body) k r q).2.1 ≤ B →
        q + (execLoop (execProgStep (fun qi φ => R qi (pairWord φ [])) body) k r q).2.1 ≤ B →
        let simR : Nat → Word → Bool := fun qi φ => R qi (pairWord φ [])
        let resL := execLoop (execProgStep simR body) k r q
        let resR := execLoop (execProgStep R (body.replaceOracle (captureHandler off))) k r' q
        let capL := captureLoop (captureQueryStep simR t body) (execProgStep simR body) k r q c0
        (∀ i < off, resR.1 i = resL.1 i) ∧
        resR.1 (off + 11) = [] ∧
        resR.1 (off + 5) = natToBits t ∧
        resR.1 (off + 7) = natToBits resL.2.2 ∧
        resR.1 (off + 8) = capL.getD [] ∧
        (resR.1 (off + 8)).length ≤ B ∧
        resR.1 (off + 2) = r' (off + 2) ∧
        resR.1 (off + 6) = r' (off + 6) ∧
        resR.2.2 = resL.2.2 ∧
        resR.2.1 ≤ resL.2.1 * (12 * B + 20) by
      have hl := hloop (bitsToNat (regs b)) regs regs' q₀ cap hZero hTarget hQCount hCap hCapLen
        hAgree (by omega) (by omega)
      rcases hl with ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', hc'⟩
      refine ⟨hag, hz, ht', hqc, hcap', hclen, htag, hj, hq', ?_⟩
      have hblen : (regs b).length + 1 ≤ ((regs b).length + 1) * (12 * B + 20) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul :
          ((execLoop (execProgStep (fun qi φ => R qi (pairWord φ [])) body)
              (bitsToNat (regs b)) regs q₀).2.1 + (regs b).length + 1) * (12 * B + 20) =
            (execLoop (execProgStep (fun qi φ => R qi (pairWord φ [])) body)
              (bitsToNat (regs b)) regs q₀).2.1 * (12 * B + 20) +
              ((regs b).length + 1) * (12 * B + 20) := by ring
      omega
    intro k
    induction k with
    | zero =>
      intro r r' q c0 hz ht' hqc hcap' hclen hag _ _
      exact ⟨hag, hz, ht', hqc, hcap', hclen, rfl, rfl, rfl, by simp [execLoop]⟩
    | succ k ihk =>
      intro r r' q c0 hz ht' hqc hcap' hclen hag hB hQB
      simp only [execLoop] at hB hQB ⊢
      have hq1_le := execNextQStep_le_add_cost (fun qi φ => R qi (pairWord φ [])) body r q
      simp only [execNextQStep, execCostStep] at hq1_le
      have h1 := ih (by omega) r r' q c0 hz ht' hqc hcap' hclen hag
        (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      rcases h1 with ⟨h1ag, h1z, h1t, h1qc, h1cap, h1clen, h1tag, h1j, h1q, h1c⟩
      have h2 := ihk
        (execProgStep (fun qi φ => R qi (pairWord φ [])) body r q).1
        (execProgStep R (body.replaceOracle (captureHandler off)) r' q).1
        (execProgStep (fun qi φ => R qi (pairWord φ [])) body r q).2.2
        (captureQueryStep (fun qi φ => R qi (pairWord φ [])) t body r q c0)
        h1z h1t h1qc h1cap h1clen h1ag (by omega) (by omega)
      rcases h2 with ⟨h2ag, h2z, h2t, h2qc, h2cap, h2clen, h2tag, h2j, h2q, h2c⟩
      simp only [captureLoop, h1q]
      refine ⟨h2ag, h2z, h2t, h2qc, h2cap, h2clen, by rw [h2tag, h1tag], by rw [h2j, h1j], h2q, ?_⟩
      rw [Nat.add_mul]
      omega

/-- Exact state and cost specification of `auxDecodeProg off tW`. -/
private theorem execProgStep_auxDecodeProg (R : Nat → Word → Bool) (off : Nat) (hoff : 1 ≤ off)
    (tW : PolyBound) (u : Word) :
    let dec := decodeAux tW u
    let res := execProgStep R (auxDecodeProg off tW) (initRegs u) 0
    (∀ r < off, res.1 r = initRegs dec.1 r) ∧
    res.1 (off + 2) = [dec.2.1] ∧
    res.1 (off + 5) = natToBits dec.2.2.1 ∧
    bitsToNat (res.1 (off + 6)) = dec.2.2.2 ∧
    (res.1 (off + 6)).length ≤ u.length ∧
    res.1 (off + 7) = [] ∧
    res.1 (off + 8) = [] ∧
    res.1 (off + 11) = [] ∧
    res.2.2 = 0 ∧
    res.2.1 ≤ off + 22 * u.length + 10 * tW.eval u.length + 45 := by
  let x := (unpairWord u).1
  let rest := (unpairWord u).2
  let tag := wordToBool rest
  let payload := rest.tail
  let tBits := payload.take (tW.eval x.length)
  let tVal := bitsToNat tBits
  let jBits := payload.drop (tW.eval x.length)
  have hu := unpairWord_length_le u
  have hpx : x.length ≤ u.length := hu.1
  have hprest : rest.length ≤ u.length := hu.2
  have hpay : payload.length ≤ u.length := by
    have htl : rest.tail.length ≤ rest.length := by cases rest <;> simp
    exact le_trans htl hprest
  have htb_len : tBits.length ≤ u.length :=
    le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) hpay
  have hjb_len : jBits.length ≤ u.length :=
    le_trans (by rw [List.length_drop]; omega) hpay
  have ht_nb : (natToBits tVal).length ≤ tBits.length :=
    natToBits_length_le_of_lt (bitsToNat_lt_two_pow tBits)
  have hnb_tW : (natToBits (tW.eval x.length)).length ≤ tW.eval u.length :=
    le_trans (natToBits_length_le _) (tW.eval_mono hpx)
  set r0 : Regs := initRegs u
  set r1 : Regs := regUpdate r0 off x
  set r2 : Regs := regUpdate r1 (off + 1) rest
  set r3 : Regs := regUpdate r2 (off + 2) [tag]
  set r4 : Regs := regUpdate r3 (off + 3) payload
  set r5 : Regs := regUpdate r4 (off + 4) (natToBits (tW.eval x.length))
  set r6 : Regs := regUpdate r5 (off + 18) tBits
  set r7 : Regs := regUpdate r6 (off + 11) []
  set r8 : Regs := regUpdate r7 (off + 5) (natToBits tVal)
  set r9 : Regs := regUpdate r8 (off + 6) jBits
  set r10 : Regs := regUpdate r9 (off + 7) []
  set r11 : Regs := regUpdate r10 (off + 8) []
  have h11 :
      let p11 : ExpOracleProg := seqList [
        .assign off (.unpairFst 0),
        .assign (off + 1) (.unpairSnd 0),
        .assign (off + 2) (.headBit (off + 1)),
        .assign (off + 3) (.tail (off + 1)),
        .assign (off + 4) (.polyEval tW off),
        .assign (off + 18) (.takeBits (off + 3) (off + 4)),
        .assign (off + 11) (.const []),
        .assign (off + 5) (.addBin (off + 18) (off + 11)),
        .assign (off + 6) (.dropBits (off + 3) (off + 4)),
        .assign (off + 7) (.const []),
        .assign (off + 8) (.const [])
      ]
      (execProgStep R p11 r0 0).1 = r11 ∧
      (execProgStep R p11 r0 0).2.2 = 0 ∧
      (execProgStep R p11 r0 0).2.1 ≤ 18 * u.length + 10 * tW.eval u.length + 35 := by
    have hs1 : execProgStep R (.assign off (.unpairFst 0)) r0 0 = (r1, x.length + u.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r0, initRegs, r1, x]
    have hr1_0 : r1 0 = u := by
      dsimp only [r1]; rw [regUpdate_other _ (by omega)]; simp [r0, initRegs]
    have hs2 : execProgStep R (.assign (off + 1) (.unpairSnd 0)) r1 0 =
        (r2, rest.length + u.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr1_0, r2, rest]
    have hr2_1 : r2 (off + 1) = rest := regUpdate_self ..
    have hs3 : execProgStep R (.assign (off + 2) (.headBit (off + 1))) r2 0 =
        (r3, 1 + rest.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr2_1, r3, tag]
    have hr3_1 : r3 (off + 1) = rest := by dsimp only [r3]; rw [regUpdate_other _ (by omega), hr2_1]
    have hs4 : execProgStep R (.assign (off + 3) (.tail (off + 1))) r3 0 =
        (r4, payload.length + rest.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr3_1, r4, payload]
    have hr4_off : r4 off = x := by
      dsimp only [r4, r3, r2, r1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_self]
    have hs5 : execProgStep R (.assign (off + 4) (.polyEval tW off)) r4 0 =
        (r5, (natToBits (tW.eval x.length)).length + x.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr4_off, r5]
    have hr5_3 : r5 (off + 3) = payload := by
      dsimp only [r5, r4]; rw [regUpdate_other _ (by omega), regUpdate_self]
    have hr5_4 : r5 (off + 4) = natToBits (tW.eval x.length) := regUpdate_self ..
    have hs6 : execProgStep R (.assign (off + 18) (.takeBits (off + 3) (off + 4))) r5 0 =
        (r6, tBits.length + (payload.length + (natToBits (tW.eval x.length)).length) + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr5_3, hr5_4,
        bitsToNat_natToBits, r6, tBits]
    have hs7 : execProgStep R (.assign (off + 11) (.const [])) r6 0 = (r7, 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r7]
    have hr7_18 : r7 (off + 18) = tBits := by
      dsimp only [r7, r6]; rw [regUpdate_other _ (by omega), regUpdate_self]
    have hr7_11 : r7 (off + 11) = [] := regUpdate_self ..
    have hs8 : execProgStep R (.assign (off + 5) (.addBin (off + 18) (off + 11))) r7 0 =
        (r8, (natToBits tVal).length + tBits.length + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr7_18, hr7_11,
        bitsToNat, r8, tVal]
    have hr8_3 : r8 (off + 3) = payload := by
      dsimp only [r8, r7, r6]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), hr5_3]
    have hr8_4 : r8 (off + 4) = natToBits (tW.eval x.length) := by
      dsimp only [r8, r7, r6]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), hr5_4]
    have hs9 : execProgStep R (.assign (off + 6) (.dropBits (off + 3) (off + 4))) r8 0 =
        (r9, jBits.length + (payload.length + (natToBits (tW.eval x.length)).length) + 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr8_3, hr8_4,
        bitsToNat_natToBits, r9, jBits]
    have hs10 : execProgStep R (.assign (off + 7) (.const [])) r9 0 = (r10, 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r10]
    have hs11 : execProgStep R (.assign (off + 8) (.const [])) r10 0 = (r11, 1, 0) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r11]
    simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ r1 _ 0 (by rw [hs1]) (by rw [hs1]), hs1]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r2 _ 0 (by rw [hs2]) (by rw [hs2]), hs2]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r3 _ 0 (by rw [hs3]) (by rw [hs3]), hs3]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r4 _ 0 (by rw [hs4]) (by rw [hs4]), hs4]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r5 _ 0 (by rw [hs5]) (by rw [hs5]), hs5]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r6 _ 0 (by rw [hs6]) (by rw [hs6]), hs6]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r7 _ 0 (by rw [hs7]) (by rw [hs7]), hs7]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r8 _ 0 (by rw [hs8]) (by rw [hs8]), hs8]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r9 _ 0 (by rw [hs9]) (by rw [hs9]), hs9]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ r10 _ 0 (by rw [hs10]) (by rw [hs10]), hs10]
    dsimp only
    rw [hs11]
    dsimp only
    exact ⟨rfl, rfl, by omega⟩
  have hclr := execProgStep_clearRegs R 0 off r11 0
  rcases hclr with ⟨_, hcmid, hchi, hccost, hcq⟩
  have hr11_off : r11 off = x := by
    dsimp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_self]
  have hr11_2 : r11 (off + 2) = [tag] := by
    dsimp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
  have hr11_5 : r11 (off + 5) = natToBits tVal := by
    dsimp only [r11, r10, r9, r8]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_self]
  have hr11_6 : r11 (off + 6) = jBits := by
    dsimp only [r11, r10, r9]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
  have hr11_7 : r11 (off + 7) = [] := by
    dsimp only [r11, r10]; rw [regUpdate_other _ (by omega), regUpdate_self]
  have hr11_8 : r11 (off + 8) = [] := regUpdate_self ..
  have hr11_11 : r11 (off + 11) = [] := by
    dsimp only [r11, r10, r9, r8, r7]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_self]
  have hclr_off : (execProgStep R (clearRegs 0 off) r11 0).1 off = x := by
    rw [hchi off (by omega), hr11_off]
  dsimp only [auxDecodeProg]
  rw [execProgStep_seq_parts _ _ _ _ r11 _ 0 h11.1 h11.2.1]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ (execProgStep R (clearRegs 0 off) r11 0).1 _ 0 rfl hcq]
  dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]
  rw [hclr_off]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; simp [regUpdate, initRegs, decodeAux, x]
    · rw [regUpdate_other _ h0]; simp only [initRegs, h0, ite_false]; simpa using hcmid r hr
  · rw [regUpdate_other _ (by omega), hchi (off + 2) (by omega), hr11_2]; rfl
  · rw [regUpdate_other _ (by omega), hchi (off + 5) (by omega), hr11_5]; rfl
  · rw [regUpdate_other _ (by omega), hchi (off + 6) (by omega), hr11_6]; rfl
  · rw [regUpdate_other _ (by omega), hchi (off + 6) (by omega), hr11_6]; exact hjb_len
  · rw [regUpdate_other _ (by omega), hchi (off + 7) (by omega), hr11_7]
  · rw [regUpdate_other _ (by omega), hchi (off + 8) (by omega), hr11_8]
  · rw [regUpdate_other _ (by omega), hchi (off + 11) (by omega), hr11_11]
  · have := h11.2.2; omega

/-- Loop invariant for `prefixSearchBody off`: grows `rU` by 1 bit per iteration, bounds cost
linearly in `|φ| + |u| + k`, and under `prefixOracle wBound B` computes `lexPrefixIter`. -/
private theorem execLoop_prefixSearch (R : Nat → Word → Bool) (off : Nat) (φ : Word) :
    ∀ (k : Nat) (regs : Regs) (qi : Nat),
      regs (off + 8) = φ →
      regs (off + 16) = [false] →
      regs (off + 17) = [true] →
      let res := execLoop (execProgStep R (prefixSearchBody off)) k regs qi
      res.1 (off + 8) = φ ∧
      res.1 (off + 6) = regs (off + 6) ∧
      (res.1 (off + 13)).length = (regs (off + 13)).length + k ∧
      res.2.1 ≤ k * (12 * φ.length + 12 * ((regs (off + 13)).length + k) + 40) ∧
      (∀ (wBound : PolyBound) (B : Word → Bool),
        (∀ q' z, R q' z = prefixOracle wBound B z) →
        res.1 (off + 13) = lexPrefixIter wBound B φ k (regs (off + 13))) := by
  intro k
  induction k with
  | zero =>
    intro regs qi hφ _ _
    exact ⟨hφ, rfl, by simp [execLoop], by simp [execLoop], fun _ _ _ => rfl⟩
  | succ k ih =>
    intro regs qi hφ hF hT
    set u := regs (off + 13)
    have hstep_regs :
        let r1 := execProgStep R (prefixSearchBody off) regs qi
        r1.1 (off + 8) = φ ∧
        r1.1 (off + 6) = regs (off + 6) ∧
        r1.1 (off + 16) = [false] ∧
        r1.1 (off + 17) = [true] ∧
        r1.1 (off + 13) =
          (if R qi (pairWord φ (u ++ [false])) then u ++ [false] else u ++ [true]) ∧
        r1.2.1 ≤ 12 * φ.length + 12 * (u.length + 1) + 40 := by
      have hpl : (pairWord φ (u ++ [false])).length = 2 * φ.length + 2 + (u.length + 1) := by
        rw [pairWord_length, List.length_append, List.length_singleton]
      set s1 : Regs := regUpdate regs (off + 14) (u ++ [false])
      set s2 : Regs := regUpdate s1 (off + 10) (pairWord φ (u ++ [false]))
      set s3 : Regs := regUpdate s2 (off + 15) [R qi (pairWord φ (u ++ [false]))]
      have hs1 : execProgStep R (.assign (off + 14) (.append (off + 13) (off + 16))) regs qi =
          (s1, (u.length + 1) + (u.length + 1) + 1, qi) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hF, s1, u]
      have hs1_8 : s1 (off + 8) = φ := by dsimp only [s1]; rw [regUpdate_other _ (by omega), hφ]
      have hs1_14 : s1 (off + 14) = u ++ [false] := regUpdate_self ..
      have hs2 : execProgStep R (.assign (off + 10) (.pair (off + 8) (off + 14))) s1 qi =
          (s2, (pairWord φ (u ++ [false])).length + (φ.length + (u.length + 1)) + 1, qi) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_8, hs1_14, s2]
      have hs2_10 : s2 (off + 10) = pairWord φ (u ++ [false]) := regUpdate_self ..
      have hs3 : execProgStep R (.query (off + 15) (off + 10)) s2 qi =
          (s3, (pairWord φ (u ++ [false])).length + 1, qi + 1) := by
        simp [execProgStep, hs2_10, s3]
      have hs3_get : ∀ r, r ≠ off + 15 → r ≠ off + 10 → r ≠ off + 14 → s3 r = regs r := by
        intro r h15 h10 h14
        dsimp only [s3, s2, s1]
        rw [regUpdate_other _ h15, regUpdate_other _ h10, regUpdate_other _ h14]
      have hs3_15 : s3 (off + 15) = [R qi (pairWord φ (u ++ [false]))] := regUpdate_self ..
      have hs3_14 : s3 (off + 14) = u ++ [false] := by
        dsimp only [s3, s2]; rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), hs1_14]
      have hs3_13 : s3 (off + 13) = u := hs3_get (off + 13) (by omega) (by omega) (by omega)
      have hs3_17 : s3 (off + 17) = [true] := by
        rw [hs3_get (off + 17) (by omega) (by omega) (by omega), hT]
      unfold prefixSearchBody
      simp only [seqList]
      rw [execProgStep_seq_parts _ _ _ _ s1 _ qi (by rw [hs1]) (by rw [hs1]), hs1]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ s2 _ qi (by rw [hs2]) (by rw [hs2]), hs2]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ s3 _ (qi + 1) (by rw [hs3]) (by rw [hs3]), hs3]
      dsimp only
      cases hR : R qi (pairWord φ (u ++ [false])) with
      | true =>
        have hstep4 : execProgStep R (.ite (off + 15) (.assign (off + 13) (.copy (off + 14)))
            (.assign (off + 13) (.append (off + 13) (off + 17)))) s3 (qi + 1) =
            (regUpdate s3 (off + 13) (u ++ [false]), (u.length + 1) + (u.length + 1) + 1 + 1, qi + 1) := by
          simp [execProgStep, hs3_15, hR, wordToBool, evalWordOp, wordOpCost, wordOpInputLen, hs3_14]
        rw [hstep4]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, regUpdate_self .., by omega⟩
        · rw [regUpdate_other _ (by omega), hs3_get (off + 8) (by omega) (by omega) (by omega), hφ]
        · rw [regUpdate_other _ (by omega), hs3_get (off + 6) (by omega) (by omega) (by omega)]
        · rw [regUpdate_other _ (by omega), hs3_get (off + 16) (by omega) (by omega) (by omega), hF]
        · rw [regUpdate_other _ (by omega), hs3_17]
      | false =>
        have hstep4 : execProgStep R (.ite (off + 15) (.assign (off + 13) (.copy (off + 14)))
            (.assign (off + 13) (.append (off + 13) (off + 17)))) s3 (qi + 1) =
            (regUpdate s3 (off + 13) (u ++ [true]), (u.length + 1) + (u.length + 1) + 1 + 1, qi + 1) := by
          simp [execProgStep, hs3_15, hR, wordToBool, evalWordOp, wordOpCost, wordOpInputLen,
            hs3_13, hs3_17]
        rw [hstep4]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, regUpdate_self .., by omega⟩
        · rw [regUpdate_other _ (by omega), hs3_get (off + 8) (by omega) (by omega) (by omega), hφ]
        · rw [regUpdate_other _ (by omega), hs3_get (off + 6) (by omega) (by omega) (by omega)]
        · rw [regUpdate_other _ (by omega), hs3_get (off + 16) (by omega) (by omega) (by omega), hF]
        · rw [regUpdate_other _ (by omega), hs3_17]
    rcases hstep_regs with ⟨h1φ, h16, h1F, h1T, h1U, h1C⟩
    have h1Ulen : ((execProgStep R (prefixSearchBody off) regs qi).1 (off + 13)).length =
        u.length + 1 := by
      rw [h1U]; split <;> simp
    have hrest := ih (execProgStep R (prefixSearchBody off) regs qi).1
      (execProgStep R (prefixSearchBody off) regs qi).2.2 h1φ h1F h1T
    rcases hrest with ⟨h2φ, h26, h2len, h2C, h2lex⟩
    simp only [execLoop]
    refine ⟨h2φ, by rw [h26, h16], by rw [h2len, h1Ulen]; omega, ?_, ?_⟩
    · rw [h1Ulen] at h2C
      have hmono : 12 * φ.length + 12 * (u.length + 1) + 40 ≤
          12 * φ.length + 12 * (u.length + (k + 1)) + 40 := by omega
      have hmul : (k + 1) * (12 * φ.length + 12 * (u.length + (k + 1)) + 40) =
          k * (12 * φ.length + 12 * (u.length + (k + 1)) + 40) +
            (12 * φ.length + 12 * (u.length + (k + 1)) + 40) := by ring
      have heq : u.length + 1 + k = u.length + (k + 1) := by omega
      rw [heq] at h2C
      omega
    · intro wBound B hR
      rw [h2lex wBound B hR, h1U, hR qi]
      rfl

/-- Exact cost and output specification of `auxPostProg off wBound`. -/
private theorem execProgStep_auxPostProg (R : Nat → Word → Bool) (off : Nat) (wBound : PolyBound)
    (regs : Regs) (qi : Nat) (tag : Bool) (φ : Word)
    (hTag : regs (off + 2) = [tag]) (hCap : regs (off + 8) = φ) (hZero : regs (off + 11) = []) :
    let res := execProgStep R (auxPostProg off wBound) regs qi
    let W := wBound.eval φ.length
    res.2.1 ≤ (W + 1) * (12 * φ.length + 12 * W + 45) + (regs (off + 6)).length + 20 ∧
    (∀ (B : Word → Bool), (∀ q' z, R q' z = prefixOracle wBound B z) →
      wordToBool (res.1 0) =
        if tag then (lexFirstWitness wBound B φ).getD (bitsToNat (regs (off + 6))) false
        else prefixOracle wBound B (pairWord φ [])) := by
  set W := wBound.eval φ.length
  cases tag with
  | false =>
    simp only [auxPostProg, seqList, execProgStep, hTag, wordToBool, List.headD_cons,
      Bool.false_eq_true, ite_false, evalWordOp, wordOpCost, wordOpInputLen, regUpdate,
      ite_true, hCap, hZero, List.length_nil]
    have hpl : (pairWord φ []).length = 2 * φ.length + 2 := by simp [pairWord_length]
    refine ⟨?_, fun B hR => by rw [hR qi]⟩
    have h1 : 12 * φ.length + 12 * W + 45 ≤ (W + 1) * (12 * φ.length + 12 * W + 45) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  | true =>
    set r1 : Regs := regUpdate regs (off + 12) (natToBits W)
    set r2 : Regs := regUpdate r1 (off + 13) []
    set r3 : Regs := regUpdate r2 (off + 16) [false]
    set r4 : Regs := regUpdate r3 (off + 17) [true]
    have hs1 : execProgStep R (.assign (off + 12) (.polyEval wBound (off + 8))) regs qi =
        (r1, (natToBits W).length + φ.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hCap, r1, W]
    have hs2 : execProgStep R (.assign (off + 13) (.const [])) r1 qi = (r2, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r2]
    have hs3 : execProgStep R (.assign (off + 16) (.const [false])) r2 qi = (r3, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r3]
    have hs4 : execProgStep R (.assign (off + 17) (.const [true])) r3 qi = (r4, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r4]
    have hr4_8 : r4 (off + 8) = φ := by
      dsimp only [r4, r3, r2, r1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_other _ (by omega), hCap]
    have hr4_16 : r4 (off + 16) = [false] := by
      dsimp only [r4, r3]; rw [regUpdate_other _ (by omega), regUpdate_self]
    have hr4_17 : r4 (off + 17) = [true] := regUpdate_self ..
    have hr4_13 : r4 (off + 13) = [] := by
      dsimp only [r4, r3, r2]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
    have hr4_6 : r4 (off + 6) = regs (off + 6) := by
      dsimp only [r4, r3, r2, r1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_other _ (by omega)]
    have hr4_12 : r4 (off + 12) = natToBits W := by
      dsimp only [r4, r3, r2, r1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_self]
    have hloop := execLoop_prefixSearch R off φ W r4 qi hr4_8 hr4_16 hr4_17
    rcases hloop with ⟨_, hl6, hllen, hlcost, hllex⟩
    rw [hr4_13, List.length_nil, Nat.zero_add] at hllen hlcost
    rw [hr4_6] at hl6
    have hnbW : (natToBits W).length ≤ W := natToBits_length_le W
    have hrun_ite :
        execProgStep R (auxPostProg off wBound) regs qi =
          let lres := execLoop (execProgStep R (prefixSearchBody off)) W r4 qi
          (regUpdate lres.1 0 [(lres.1 (off + 13)).getD (bitsToNat (lres.1 (off + 6))) false],
            ((natToBits W).length + φ.length + 1) +
              (1 + (2 + (2 + ((lres.2.1 + (natToBits W).length + 1) +
                (1 + ((lres.1 (off + 13)).length + (lres.1 (off + 6)).length) + 1))))) + 1,
            lres.2.2) := by
      unfold auxPostProg
      simp only [execProgStep, hTag, wordToBool, List.headD_cons, ite_true]
      simp only [seqList]
      rw [execProgStep_seq_parts _ _ _ _ r1 _ qi (by rw [hs1]) (by rw [hs1]), hs1]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ r2 _ qi (by rw [hs2]) (by rw [hs2]), hs2]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ r3 _ qi (by rw [hs3]) (by rw [hs3]), hs3]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ r4 _ qi (by rw [hs4]) (by rw [hs4]), hs4]
      dsimp only
      have hsl : execProgStep R (.loop (off + 12) (prefixSearchBody off)) r4 qi =
          let lres := execLoop (execProgStep R (prefixSearchBody off)) W r4 qi
          (lres.1, lres.2.1 + (natToBits W).length + 1, lres.2.2) := by
        simp [execProgStep, hr4_12, bitsToNat_natToBits]
      rw [execProgStep_seq_parts _ _ _ _ _ _ _ (by rw [hsl]) (by rw [hsl]), hsl]
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]
    rw [hrun_ite]
    dsimp only
    rw [hllen, hl6]
    refine ⟨?_, fun B hR => ?_⟩
    · have hexp : (W + 1) * (12 * φ.length + 12 * W + 45) =
          W * (12 * φ.length + 12 * W + 45) + (12 * φ.length + 12 * W + 45) := by ring
      have hmul : W * (12 * φ.length + 12 * W + 40) ≤ W * (12 * φ.length + 12 * W + 45) :=
        Nat.mul_le_mul_left W (by omega)
      omega
    · simp only [regUpdate_self, wordToBool, List.headD_cons, hllex wBound B hR, hr4_13]
      rfl

/-- Decoded `t` binary encoding length is at most `u.length`. -/
private theorem decodeAux_t_nb_le (tW : PolyBound) (u : Word) :
    (natToBits (decodeAux tW u).2.2.1).length ≤ u.length := by
  unfold decodeAux
  have h1 : (natToBits (bitsToNat (((unpairWord u).2.tail).take (tW.eval (unpairWord u).1.length)))).length ≤
      (((unpairWord u).2.tail).take (tW.eval (unpairWord u).1.length)).length :=
    natToBits_length_le_of_lt (bitsToNat_lt_two_pow _)
  have h2 : (((unpairWord u).2.tail).take (tW.eval (unpairWord u).1.length)).length ≤
      ((unpairWord u).2.tail).length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have h3 : ((unpairWord u).2.tail).length ≤ (unpairWord u).2.length := by
    cases (unpairWord u).2 <;> simp
  exact le_trans h1 (le_trans h2 (le_trans h3 (unpairWord_length_le u).2))

/-- **Buhrman–Homer Auxiliary Language Membership (`auxLang_in_inEXPSigmaP`):**
Given any `EXP^{Σ_{k+1}^P}` machine `(P_M, t_M)` with existential oracle
`A φ ↔ ∃ w, |w| = wBound(|φ|) ∧ B (pairWord φ w) = true` (`!B ∈ Σ_k^P`), the combined
query-answer and lexicographically-first witness-bit language `auxLang P_M t_M wBound B` belongs
to `EXP^{Σ_{k+1}^P}`. -/
theorem auxLang_in_inEXPSigmaP {k : Nat} (P_M : ExpOracleProg) (t_M wBound : PolyBound)
    {B : Word → Bool} (hB : InSigmaP k (fun u => !B u))
    (hMcost : ∀ (R : Nat → Word → Bool) (x : Word),
      execCostStep R P_M (initRegs x) 0 ≤ expBound t_M x.length) :
    InEXPSigmaP (k + 1) (auxLang P_M t_M wBound B) := by
  let off := max P_M.maxReg 1
  let pW : PolyBound := wBound.expOfPoly t_M
  let pE : PolyBound := (t_M.add pW).add PolyBound.id
  let tTotal : PolyBound := (pE.scale 3).add (PolyBound.const (off + 40))
  refine ⟨prefixOracle wBound B, inSigmaP_prefixOracle wBound hB,
    auxProg P_M t_M wBound, tTotal, ?_, ?_⟩
  · intro R u
    have hdec := execProgStep_auxDecodeProg R off (Nat.le_max_right _ _) t_M u
    rcases hdec with ⟨hdAg, hdTag, hdT, _, hdJlen, hdQ, hdCap, hdZero, hdQ0, hdCost⟩
    set rPre := (execProgStep R (auxDecodeProg off t_M) (initRegs u) 0).1
    let dec := decodeAux t_M u
    let x := dec.1
    have hxlen : x.length ≤ u.length := (unpairWord_length_le u).1
    let B0 := max (expBound t_M u.length) u.length
    have hB0_M : expBound t_M x.length ≤ B0 :=
      le_trans (Nat.pow_le_pow_right (by omega) (t_M.eval_mono hxlen)) (Nat.le_max_left _ _)
    have hB0_u : u.length ≤ B0 := Nat.le_max_right _ _
    have htLen : (natToBits dec.2.2.1).length ≤ B0 :=
      le_trans (decodeAux_t_nb_le t_M u) hB0_u
    have hM := hMcost (fun qi φ => R qi (pairWord φ [])) x
    have hdQ' : rPre (off + 7) = natToBits 0 := by rw [hdQ]; simp [natToBits]
    have hsim := execProgStep_captureSim R off B0 dec.2.2.1 P_M (Nat.le_max_left _ _)
      (initRegs x) rPre 0 none hdZero hdT hdQ' hdCap (by rw [hdCap]; simp) hdAg
      (le_trans hM hB0_M) htLen (by simp only [Nat.zero_add]; exact le_trans hM hB0_M)
    rcases hsim with ⟨_, hsZero, _, _, hsCapEq, hsCapLen, hsTag, hsJ, _, hsCost⟩
    set rMid := (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).1
    set φ := rMid (off + 8)
    have hpost := execProgStep_auxPostProg R off wBound rMid
      (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.2
      dec.2.1 φ (by rw [hsTag, hdTag]) rfl hsZero
    have hpostC := hpost.1
    rw [hsJ] at hpostC
    simp only [auxProg, execCostStep, execProgStep]
    rw [hdQ0]
    let E := expBound pE u.length
    have hE_pos : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
    have hE_tM : expBound t_M u.length ≤ E := by
      unfold E expBound pE
      exact Nat.pow_le_pow_right (by omega)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (PolyBound.add_le_eval t_M pW u.length)
            (le_trans (Nat.le_add_right _ _) (PolyBound.add_le_eval (t_M.add pW) PolyBound.id u.length))))
    have hE_pW : expBound pW u.length ≤ E := by
      unfold E expBound pE
      exact Nat.pow_le_pow_right (by omega)
        (le_trans (Nat.le_add_left _ _)
          (le_trans (PolyBound.add_le_eval t_M pW u.length)
            (le_trans (Nat.le_add_right _ _) (PolyBound.add_le_eval (t_M.add pW) PolyBound.id u.length))))
    have hE_u : u.length ≤ E := by
      have hu1 : u.length ≤ PolyBound.id.eval u.length := PolyBound.le_id_eval u.length
      have hu2 : PolyBound.id.eval u.length ≤ pE.eval u.length :=
        le_trans (Nat.le_add_left _ _) (PolyBound.add_le_eval (t_M.add pW) PolyBound.id u.length)
      exact le_trans (le_trans hu1 hu2) (nat_le_two_pow _)
    have hE_tMval : t_M.eval u.length ≤ E := le_trans (poly_le_exp t_M u.length) hE_tM
    have hB0_E : B0 ≤ E := max_le hE_tM hE_u
    have hW_E : wBound.eval φ.length ≤ E := by
      have hφM : φ.length ≤ expBound t_M u.length := by
        have hcapEq : φ = (captureQueryStep (fun qi q => R qi (pairWord q [])) dec.2.2.1
            P_M (initRegs x) 0 none).getD [] := hsCapEq
        rw [hcapEq]
        cases hcq : captureQueryStep (fun qi q => R qi (pairWord q [])) dec.2.2.1
            P_M (initRegs x) 0 none with
        | none => simp
        | some w =>
          simp only [Option.getD_some]
          have hlt := captureQueryStep_length_lt (fun qi q => R qi (pairWord q [])) dec.2.2.1
            (expBound t_M x.length) P_M (initRegs x) 0 none (fun _ h => by cases h) hM w hcq
          exact le_trans (Nat.le_of_lt hlt)
            (Nat.pow_le_pow_right (by omega) (t_M.eval_mono hxlen))
      exact le_trans (le_trans (wBound.eval_mono hφM) (PolyBound.expOfPoly_bound wBound t_M u.length)) hE_pW
    have hsimC_E : (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.1 ≤
        32 * (E * E) := by
      have h1 : (execProgStep (fun qi φ => R qi (pairWord φ [])) P_M (initRegs x) 0).2.1 ≤ E :=
        le_trans hM (le_trans hB0_M hB0_E)
      have h2 : 12 * B0 + 20 ≤ 32 * E := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hr : E * (32 * E) = 32 * (E * E) := by ring
      omega
    have hE_le_EE : E ≤ E * E := Nat.le_mul_of_pos_right E hE_pos
    have hEE_pos : 1 ≤ E * E := Nat.mul_pos hE_pos hE_pos
    have hpostC_E : (execProgStep R (auxPostProg off wBound) rMid
        (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.2).2.1 ≤
        160 * (E * E) := by
      have h1 : wBound.eval φ.length + 1 ≤ 2 * E := by omega
      have h2 : 12 * φ.length + 12 * wBound.eval φ.length + 45 ≤ 69 * E := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hr : 2 * E * (69 * E) = 138 * (E * E) := by ring
      have h4 : u.length + 20 ≤ 21 * (E * E) := by omega
      omega
    have hpreC_E : (execProgStep R (auxDecodeProg off t_M) (initRegs u) 0).2.1 ≤
        off + 77 * (E * E) := by
      have h1 : 22 * u.length + 10 * t_M.eval u.length + 45 ≤ 77 * (E * E) := by omega
      omega
    have hsum_E :
        (execProgStep R (auxDecodeProg off t_M) (initRegs u) 0).2.1 +
          ((execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.1 +
            (execProgStep R (auxPostProg off wBound) rMid
              (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.2).2.1) ≤
          (off + 270) * (E * E) := by
      have h1 : off ≤ off * (E * E) := Nat.le_mul_of_pos_right off hEE_pos
      have h2 : (off + 270) * (E * E) = off * (E * E) + 270 * (E * E) := by ring
      omega
    have hpow_const : off + 270 ≤ 2 ^ (off + 40) := add_270_le_pow2_add_40 off
    have hEE : (off + 270) * (E * E) ≤ 2 ^ (off + 40 + 2 * pE.eval u.length) := by
      have hmul := Nat.mul_le_mul_right (E * E) hpow_const
      have hrew : 2 ^ (off + 40) * (E * E) = 2 ^ (off + 40 + 2 * pE.eval u.length) := by
        unfold E expBound
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      rw [← hrew]; exact hmul
    have hexp_le : off + 40 + 2 * pE.eval u.length ≤ tTotal.eval u.length := by
      dsimp only [tTotal]
      have hs := PolyBound.scale_eval 3 pE u.length
      have hc := PolyBound.le_const_eval (off + 40) u.length
      have ha := PolyBound.add_le_eval (pE.scale 3) (PolyBound.const (off + 40)) u.length
      omega
    dsimp only [rPre, rMid] at hsum_E
    exact le_trans hsum_E (le_trans hEE (Nat.pow_le_pow_right (by omega) hexp_le))
  · intro u
    set R : Nat → Word → Bool := fun _ z => prefixOracle wBound B z
    have hdec := execProgStep_auxDecodeProg R off (Nat.le_max_right _ _) t_M u
    rcases hdec with ⟨hdAg, hdTag, hdT, hdJ, _, hdQ, hdCap, hdZero, hdQ0, _⟩
    set rPre := (execProgStep R (auxDecodeProg off t_M) (initRegs u) 0).1
    let dec := decodeAux t_M u
    let x := dec.1
    have hxlen : x.length ≤ u.length := (unpairWord_length_le u).1
    let B0 := max (expBound t_M u.length) u.length
    have hB0_M : expBound t_M x.length ≤ B0 :=
      le_trans (Nat.pow_le_pow_right (by omega) (t_M.eval_mono hxlen)) (Nat.le_max_left _ _)
    have htLen : (natToBits dec.2.2.1).length ≤ B0 :=
      le_trans (decodeAux_t_nb_le t_M u) (Nat.le_max_right _ _)
    have hM := hMcost (fun qi φ => R qi (pairWord φ [])) x
    have hdQ' : rPre (off + 7) = natToBits 0 := by rw [hdQ]; simp [natToBits]
    have hsim := execProgStep_captureSim R off B0 dec.2.2.1 P_M (Nat.le_max_left _ _)
      (initRegs x) rPre 0 none hdZero hdT hdQ' hdCap (by rw [hdCap]; simp) hdAg
      (le_trans hM hB0_M) htLen (by simp only [Nat.zero_add]; exact le_trans hM hB0_M)
    rcases hsim with ⟨_, hsZero, _, _, hsCap, _, hsTag, hsJ, _, _⟩
    set rMid := (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).1
    have hpost := execProgStep_auxPostProg R off wBound rMid
      (execProgStep R (P_M.replaceOracle (captureHandler off)) rPre 0).2.2
      dec.2.1 (rMid (off + 8)) (by rw [hsTag, hdTag]) rfl hsZero
    unfold auxProg execRegsStep
    rw [execProgStep_seq_parts _ _ _ _ rPre _ 0 rfl hdQ0]
    dsimp only
    rw [execProgStep_seq_parts _ _ _ _ rMid _ _ rfl rfl]
    dsimp only
    rw [hpost.2 B (fun _ _ => rfl), hsJ, hdJ, hsCap]
    rfl

/-! ## Section 3: Concrete `ExpOracleProg` Self-Verifying Advice Tournament -/

/-- Pure 1-bit advice answer queried from an oracle-free advice program `P_adv` on
`(encodeAux tW jW tag x t j, a)`. -/
def advBit (P_adv : ExpOracleProg) (tW jW : PolyBound) (a : Word)
    (tag : Bool) (x : Word) (t j : Nat) : Bool :=
  wordToBool (execRegsStep (fun _ _ => false) P_adv
    (initRegsAdv (encodeAux tW jW tag x t j) a) 0 0)

/-- Concrete oracle-free subroutine evaluating `P_adv` on `(encodeAux tW jW tag x t j, a)`,
reading `(rX, rTag, rT, rJ, rAdv)` (`< ws`) and writing `[advBit ...]` to `rOut` (`< ws`). -/
def evalAdvBitProg (P_adv : ExpOracleProg) (tW jW : PolyBound)
    (ws rX rTag rT rJ rAdv rOut : Nat) : ExpOracleProg :=
  seqList [
    .assign ws (.polyEval tW rX),
    .assign (ws + 1) (.polyEval jW rX),
    .assign (ws + 2) (.padTo rT ws),
    .assign (ws + 3) (.padTo rJ (ws + 1)),
    .assign (ws + 4) (.append (ws + 2) (ws + 3)),
    .assign (ws + 5) (.pushHead rTag (ws + 4)),
    .assign (ws + 6) (.pair rX (ws + 5)),
    callSub2 (ws + 10) P_adv (ws + 6) rAdv rOut,
    .assign rOut (.headBit rOut)
  ]

/-- `evalAdvBitProg` is oracle-free whenever `P_adv` is oracle-free. -/
theorem evalAdvBitProg_oracleFree (P_adv : ExpOracleProg) (tW jW : PolyBound)
    (ws rX rTag rT rJ rAdv rOut : Nat) (hf : P_adv.oracleFree = true) :
    (evalAdvBitProg P_adv tW jW ws rX rTag rT rJ rAdv rOut).oracleFree = true := by
  simp [evalAdvBitProg, seqList, ExpOracleProg.oracleFree, callSub2_oracleFree, hf]

/-- Exact semantics and step-cost bound of `evalAdvBitProg`. -/
theorem execProgStep_evalAdvBit (R : Nat → Word → Bool)
    (P_adv : ExpOracleProg) (hf : P_adv.oracleFree = true)
    (tW jW pAdv pTime : PolyBound)
    (hAdvCost : ∀ u a, a.length ≤ pAdv.eval u.length →
      execCostStep (fun _ _ => false) P_adv (initRegsAdv u a) 0 ≤ expBound pTime u.length)
    (ws rX rTag rT rJ rAdv rOut : Nat)
    (hrX : rX < ws) (hrTag : rTag < ws) (hrT : rT < ws) (hrJ : rJ < ws)
    (hrAdv : rAdv < ws) (hrOut : rOut < ws)
    (regs : Regs) (qi : Nat) (tag : Bool) (t j : Nat)
    (hTag : regs rTag = [tag])
    (hT : regs rT = natToBits t)
    (hJ : regs rJ = natToBits j)
    (ht : t < 2 ^ tW.eval (regs rX).length)
    (hj : j < 2 ^ jW.eval (regs rX).length)
    (ha : (regs rAdv).length ≤ pAdv.eval (auxLen tW jW (regs rX).length)) :
    let x := regs rX
    let a := regs rAdv
    let m := auxLen tW jW x.length
    let res := execProgStep R (evalAdvBitProg P_adv tW jW ws rX rTag rT rJ rAdv rOut) regs qi
    (∀ r < ws, res.1 r = regUpdate regs rOut [advBit P_adv tW jW a tag x t j] r) ∧
    res.2.2 = qi ∧
    res.2.1 ≤ P_adv.maxReg + 25 * m + 5 * a.length + 5 * expBound pTime m + 50 := by
  set x := regs rX
  set a := regs rAdv
  set m := auxLen tW jW x.length
  set tLen := tW.eval x.length
  set jLen := jW.eval x.length
  set u := encodeAux tW jW tag x t j
  have hu_len : u.length = m := encodeAux_length tW jW tag x t j
  have hpadT : padWord (natToBits t) tLen = natToBitsFixed tLen t := padWord_natToBits_eq_fixed ht
  have hpadJ : padWord (natToBits j) jLen = natToBitsFixed jLen j := padWord_natToBits_eq_fixed hj
  have hnbT : (natToBits t).length ≤ tLen := natToBits_length_le_of_lt ht
  have hnbJ : (natToBits j).length ≤ jLen := natToBits_length_le_of_lt hj
  have hnb_tLen : (natToBits tLen).length ≤ tLen := natToBits_length_le tLen
  have hnb_jLen : (natToBits jLen).length ≤ jLen := natToBits_length_le jLen
  set s1 : Regs := regUpdate regs ws (natToBits tLen)
  set s2 : Regs := regUpdate s1 (ws + 1) (natToBits jLen)
  set s3 : Regs := regUpdate s2 (ws + 2) (natToBitsFixed tLen t)
  set s4 : Regs := regUpdate s3 (ws + 3) (natToBitsFixed jLen j)
  set s5 : Regs := regUpdate s4 (ws + 4) (natToBitsFixed tLen t ++ natToBitsFixed jLen j)
  set s6 : Regs := regUpdate s5 (ws + 5) (tag :: (natToBitsFixed tLen t ++ natToBitsFixed jLen j))
  set s7 : Regs := regUpdate s6 (ws + 6) u
  have hs1 : execProgStep R (.assign ws (.polyEval tW rX)) regs qi =
      (s1, (natToBits tLen).length + x.length + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, s1, tLen, x]
  have hs1_x : s1 rX = x := by dsimp only [s1]; rw [regUpdate_other _ (by omega)]
  have hs2 : execProgStep R (.assign (ws + 1) (.polyEval jW rX)) s1 qi =
      (s2, (natToBits jLen).length + x.length + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_x, s2, jLen]
  have hs2_T : s2 rT = natToBits t := by
    dsimp only [s2, s1]; rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), hT]
  have hs2_ws : s2 ws = natToBits tLen := by
    dsimp only [s2, s1]; rw [regUpdate_other _ (by omega), regUpdate_self]
  have hs3 : execProgStep R (.assign (ws + 2) (.padTo rT ws)) s2 qi =
      (s3, tLen + ((natToBits t).length + (natToBits tLen).length) + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs2_T, hs2_ws,
      bitsToNat_natToBits, hpadT, natToBitsFixed_length, s3]
  have hs3_J : s3 rJ = natToBits j := by
    dsimp only [s3, s2, s1]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), hJ]
  have hs3_1 : s3 (ws + 1) = natToBits jLen := by
    dsimp only [s3, s2]; rw [regUpdate_other _ (by omega), regUpdate_self]
  have hs4 : execProgStep R (.assign (ws + 3) (.padTo rJ (ws + 1))) s3 qi =
      (s4, jLen + ((natToBits j).length + (natToBits jLen).length) + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs3_J, hs3_1,
      bitsToNat_natToBits, hpadJ, natToBitsFixed_length, s4]
  have hs4_2 : s4 (ws + 2) = natToBitsFixed tLen t := by
    dsimp only [s4, s3]; rw [regUpdate_other _ (by omega), regUpdate_self]
  have hs4_3 : s4 (ws + 3) = natToBitsFixed jLen j := regUpdate_self ..
  have hs5 : execProgStep R (.assign (ws + 4) (.append (ws + 2) (ws + 3))) s4 qi =
      (s5, (tLen + jLen) + (tLen + jLen) + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs4_2, hs4_3,
      natToBitsFixed_length, s5]
  have hs5_tag : s5 rTag = [tag] := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), hTag]
  have hs5_4 : s5 (ws + 4) = natToBitsFixed tLen t ++ natToBitsFixed jLen j := regUpdate_self ..
  have hs6 : execProgStep R (.assign (ws + 5) (.pushHead rTag (ws + 4))) s5 qi =
      (s6, (tLen + jLen + 1) + (1 + (tLen + jLen)) + 1, qi) := by
    simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs5_tag, hs5_4, wordToBool,
      natToBitsFixed_length, s6]
  have hs6_x : s6 rX = x := by
    dsimp only [s6, s5, s4, s3, s2, s1]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega)]
  have hs6_5 : s6 (ws + 5) = tag :: (natToBitsFixed tLen t ++ natToBitsFixed jLen j) := regUpdate_self ..
  have hs7 : execProgStep R (.assign (ws + 6) (.pair rX (ws + 5))) s6 qi =
      (s7, m + (x.length + (tLen + jLen + 1)) + 1, qi) := by
    simp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs6_x, hs6_5,
      List.length_cons, List.length_append, natToBitsFixed_length]
    have hpair_eq : pairWord x (tag :: (natToBitsFixed tLen t ++ natToBitsFixed jLen j)) = u := rfl
    rw [hpair_eq, hu_len]
  have hs7_lo : ∀ r < ws, s7 r = regs r := by
    intro r hr
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
      regUpdate_other _ (by omega)]
  have hs7_6 : s7 (ws + 6) = u := regUpdate_self ..
  have hs7_adv : s7 rAdv = a := hs7_lo rAdv hrAdv
  have hcall := execProgStep_callSub2 R (ws + 10) P_adv (ws + 6) rAdv rOut
    (by omega) (by omega) (by omega) s7 qi
  rw [hs7_6, hs7_adv] at hcall
  rcases hcall with ⟨hcr, hcc, hcq⟩
  have hfree := execProgStep_oracleFree R (fun _ _ => false) P_adv hf (initRegsAdv u a) qi
  have hq0 := execProgStep_oracleFree_q (fun _ _ => false) P_adv hf (initRegsAdv u a) qi 0
  have hsub_r : (execProgStep R P_adv (initRegsAdv u a) qi).1 =
      (execProgStep (fun _ _ => false) P_adv (initRegsAdv u a) 0).1 := by
    rw [hfree]; exact hq0.1
  have hsub_c : (execProgStep R P_adv (initRegsAdv u a) qi).2.1 ≤ expBound pTime m := by
    rw [hfree, hq0.2.1, ← hu_len]
    exact hAdvCost u a (by rw [hu_len]; exact ha)
  have hsub_q : (execProgStep R P_adv (initRegsAdv u a) qi).2.2 = qi := by
    rw [hfree]; exact hq0.2.2
  rw [hsub_q] at hcq
  have houtlen : ((execProgStep R P_adv (initRegsAdv u a) qi).1 0).length ≤
      max m (expBound pTime m) := by
    have := execRegsStep_length_le R P_adv (initRegsAdv u a) qi 0
    simp only [initRegsAdv, ite_true, hu_len] at this
    omega
  set s8 := (execProgStep R (callSub2 (ws + 10) P_adv (ws + 6) rAdv rOut) s7 qi).1
  have hs8_out : s8 rOut = (execProgStep (fun _ _ => false) P_adv (initRegsAdv u a) 0).1 0 := by
    rw [hcr rOut (by omega), regUpdate_self, hsub_r]
  unfold evalAdvBitProg
  simp only [seqList]
  rw [execProgStep_seq_parts _ _ _ _ s1 _ qi (by rw [hs1]) (by rw [hs1]), hs1]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s2 _ qi (by rw [hs2]) (by rw [hs2]), hs2]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s3 _ qi (by rw [hs3]) (by rw [hs3]), hs3]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s4 _ qi (by rw [hs4]) (by rw [hs4]), hs4]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s5 _ qi (by rw [hs5]) (by rw [hs5]), hs5]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s6 _ qi (by rw [hs6]) (by rw [hs6]), hs6]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s7 _ qi (by rw [hs7]) (by rw [hs7]), hs7]
  dsimp only
  rw [execProgStep_seq_parts _ _ _ _ s8 _ qi rfl hcq]
  dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, List.length_singleton]
  rw [hs8_out]
  refine ⟨?_, rfl, ?_⟩
  · intro r hr
    by_cases heq : r = rOut
    · subst heq
      rw [regUpdate_self, regUpdate_self]
      rfl
    · rw [regUpdate_other _ heq, regUpdate_other _ heq, hcr r (by omega),
        regUpdate_other _ heq, hs7_lo r hr]
  · have hm_def : m = 2 * x.length + 3 + tLen + jLen := rfl
    rw [← hsub_r]
    dsimp only [m] at hsub_c houtlen hm_def ⊢
    omega

/-- Candidate witness reconstructed bit-by-bit from `P_adv` on `(x, q, 0..len-1)`. -/
def candWit (P_adv : ExpOracleProg) (tW jW : PolyBound) (a x : Word) (q len : Nat) : Word :=
  (List.range len).map (fun j => advBit P_adv tW jW a true x q j)

/-- Pure self-verification predicate along `p`'s execution using candidate `a` against base
oracle `O_base` (`!B`): true iff every `true` answer `(q, φ)` along `a`'s trace has
`!O_base (pairWord φ (candWit ...)) = true`. -/
def candVerifiedLoop (stepV : Regs → Nat → Bool) (stepF : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Bool
  | 0, _, _ => true
  | k + 1, regs, qi =>
    stepV regs qi &&
    let r1 := stepF regs qi
    candVerifiedLoop stepV stepF k r1.1 r1.2.2

/-- Structural self-verification predicate for candidate `a` on program `p` relative to base
oracle `O_base` (where `B u = !O_base u`). -/
def candVerifiedStep (P_adv : ExpOracleProg) (tW jW wBound : PolyBound)
    (O_base : Word → Bool) (a x : Word) (p : ExpOracleProg) (regs : Regs) (q₀ : Nat) : Bool :=
  let ansA : Nat → Word → Bool := fun q _ => advBit P_adv tW jW a false x q 0
  match p with
  | .skip => true
  | .assign _ _ => true
  | .query _ src =>
    if ansA q₀ (regs src) then
      let φ := regs src
      let w := candWit P_adv tW jW a x q₀ (wBound.eval φ.length)
      !O_base (pairWord φ w)
    else true
  | .seq p1 p2 =>
    candVerifiedStep P_adv tW jW wBound O_base a x p1 regs q₀ &&
    let r1 := execProgStep ansA p1 regs q₀
    candVerifiedStep P_adv tW jW wBound O_base a x p2 r1.1 r1.2.2
  | .ite c t f =>
    if wordToBool (regs c) then candVerifiedStep P_adv tW jW wBound O_base a x t regs q₀
    else candVerifiedStep P_adv tW jW wBound O_base a x f regs q₀
  | .loop b body =>
    candVerifiedLoop (candVerifiedStep P_adv tW jW wBound O_base a x body)
      (execProgStep ansA body) (bitsToNat (regs b)) regs q₀

/-- Pure truthfulness predicate: along `p`'s execution using `ans`, every query `(q, φ)` asked
satisfies `ans q = A φ`. -/
def candTruthLoop (stepT : Regs → Nat → Bool) (stepF : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Bool
  | 0, _, _ => true
  | k + 1, regs, qi =>
    stepT regs qi &&
    let r1 := stepF regs qi
    candTruthLoop stepT stepF k r1.1 r1.2.2

/-- Structural truthfulness predicate along `p` relative to target oracle `A`. -/
def candTruthStep (A : Word → Bool) (ans : Nat → Bool) (p : ExpOracleProg) (regs : Regs)
    (q₀ : Nat) : Bool :=
  let simR : Nat → Word → Bool := fun q _ => ans q
  match p with
  | .skip => true
  | .assign _ _ => true
  | .query _ src => ans q₀ == A (regs src)
  | .seq p1 p2 =>
    candTruthStep A ans p1 regs q₀ &&
    let r1 := execProgStep simR p1 regs q₀
    candTruthStep A ans p2 r1.1 r1.2.2
  | .ite c t f =>
    if wordToBool (regs c) then candTruthStep A ans t regs q₀
    else candTruthStep A ans f regs q₀
  | .loop b body =>
    candTruthLoop (candTruthStep A ans body) (execProgStep simR body)
      (bitsToNat (regs b)) regs q₀

/-- If `candTruthStep A ans p regs q₀ = true`, then `execProgStep (fun q _ => ans q)` produces
the exact same execution as `execProgStep (fun _ q => A q)`. -/
theorem execProgStep_eq_of_candTruthStep (A : Word → Bool) (ans : Nat → Bool)
    (p : ExpOracleProg) (regs : Regs) (q₀ : Nat)
    (ht : candTruthStep A ans p regs q₀ = true) :
    execProgStep (fun q _ => ans q) p regs q₀ = execProgStep (fun _ q => A q) p regs q₀ := by
  induction p generalizing regs q₀ with
  | skip => rfl
  | assign _ _ => rfl
  | query dst src =>
    simp only [candTruthStep, beq_iff_eq] at ht
    simp only [execProgStep, ht]
  | seq p1 p2 ih1 ih2 =>
    simp only [candTruthStep, Bool.and_eq_true] at ht
    have h1 := ih1 regs q₀ ht.1
    have h2 := ih2 _ _ ht.2
    simp only [execProgStep]
    rw [h1] at h2 ⊢
    rw [h2]
  | ite c t f iht ihf =>
    simp only [candTruthStep] at ht
    simp only [execProgStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at ht ⊢; rw [iht regs q₀ ht]
    · simp only [hc, Bool.false_eq_true, ite_false] at ht ⊢; rw [ihf regs q₀ ht]
  | loop b body ih =>
    simp only [candTruthStep] at ht
    simp only [execProgStep]
    suffices hloop : ∀ k r q,
        candTruthLoop (candTruthStep A ans body) (execProgStep (fun q _ => ans q) body) k r q = true →
        execLoop (execProgStep (fun q _ => ans q) body) k r q =
          execLoop (execProgStep (fun _ q => A q) body) k r q by
      rw [hloop (bitsToNat (regs b)) regs q₀ ht]
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ihk =>
      intro r q hlk
      simp only [candTruthLoop, Bool.and_eq_true] at hlk
      simp only [execLoop]
      have h1 := ih r q hlk.1
      have h2 := ihk _ _ hlk.2
      rw [h1] at h2 ⊢
      rw [h2]

/-- Pure lockstep duel outcome along `p`: `none` if `ansA` and `ansB` agree on every query
reached along the shared execution; `some (ansA q*)` at the first query `q*` where they disagree. -/
def duelOutcomeLoop (stepD : Regs → Nat → Option Bool) (stepF : Regs → Nat → Regs × Nat × Nat) :
    Nat → Regs → Nat → Option Bool
  | 0, _, _ => none
  | k + 1, regs, qi =>
    match stepD regs qi with
    | some b => some b
    | none =>
      let r1 := stepF regs qi
      duelOutcomeLoop stepD stepF k r1.1 r1.2.2

/-- Structural lockstep duel outcome between reply streams `ansA` and `ansB` on program `p`. -/
def duelOutcomeStep (ansA ansB : Nat → Bool) (p : ExpOracleProg) (regs : Regs)
    (q₀ : Nat) : Option Bool :=
  let simA : Nat → Word → Bool := fun q _ => ansA q
  match p with
  | .skip => none
  | .assign _ _ => none
  | .query _ _ => if ansA q₀ == ansB q₀ then none else some (ansA q₀)
  | .seq p1 p2 =>
    match duelOutcomeStep ansA ansB p1 regs q₀ with
    | some b => some b
    | none =>
      let r1 := execProgStep simA p1 regs q₀
      duelOutcomeStep ansA ansB p2 r1.1 r1.2.2
  | .ite c t f =>
    if wordToBool (regs c) then duelOutcomeStep ansA ansB t regs q₀
    else duelOutcomeStep ansA ansB f regs q₀
  | .loop b body =>
    duelOutcomeLoop (duelOutcomeStep ansA ansB body) (execProgStep simA body)
      (bitsToNat (regs b)) regs q₀

/-- If `duelOutcomeStep ansA ansB p regs q₀ = none`, then `ansA` and `ansB` induce identical
executions and identical truthfulness on `p`. -/
private theorem duelOutcomeStep_none_eq (A : Word → Bool) (ansA ansB : Nat → Bool)
    (p : ExpOracleProg) (regs : Regs) (q₀ : Nat)
    (hnone : duelOutcomeStep ansA ansB p regs q₀ = none) :
    execProgStep (fun q _ => ansA q) p regs q₀ = execProgStep (fun q _ => ansB q) p regs q₀ ∧
    candTruthStep A ansA p regs q₀ = candTruthStep A ansB p regs q₀ := by
  induction p generalizing regs q₀ with
  | skip => exact ⟨rfl, rfl⟩
  | assign _ _ => exact ⟨rfl, rfl⟩
  | query dst src =>
    simp only [duelOutcomeStep] at hnone
    have heq : ansA q₀ = ansB q₀ := by
      cases h : (ansA q₀ == ansB q₀)
      · rw [h] at hnone; simp at hnone
      · exact beq_iff_eq.mp h
    simp [execProgStep, candTruthStep, heq]
  | seq p1 p2 ih1 ih2 =>
    simp only [duelOutcomeStep] at hnone
    cases hd1 : duelOutcomeStep ansA ansB p1 regs q₀ with
    | some b => rw [hd1] at hnone; cases hnone
    | none =>
      rw [hd1] at hnone
      have h1 := ih1 regs q₀ hd1
      have h2 := ih2 _ _ hnone
      simp only [execProgStep, candTruthStep, h1.1, h1.2]
      rw [h1.1] at h2
      exact ⟨by rw [h2.1], by rw [h2.2]⟩
  | ite c t f iht ihf =>
    simp only [duelOutcomeStep] at hnone
    simp only [execProgStep, candTruthStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at hnone ⊢
      have ht := iht regs q₀ hnone; exact ⟨by rw [ht.1], ht.2⟩
    · simp only [hc, Bool.false_eq_true, ite_false] at hnone ⊢
      have hf := ihf regs q₀ hnone; exact ⟨by rw [hf.1], hf.2⟩
  | loop b body ih =>
    simp only [duelOutcomeStep] at hnone
    simp only [execProgStep, candTruthStep]
    suffices hloop : ∀ k r q,
        duelOutcomeLoop (duelOutcomeStep ansA ansB body) (execProgStep (fun q _ => ansA q) body) k r q = none →
        execLoop (execProgStep (fun q _ => ansA q) body) k r q =
          execLoop (execProgStep (fun q _ => ansB q) body) k r q ∧
        candTruthLoop (candTruthStep A ansA body) (execProgStep (fun q _ => ansA q) body) k r q =
          candTruthLoop (candTruthStep A ansB body) (execProgStep (fun q _ => ansB q) body) k r q by
      have hl := hloop (bitsToNat (regs b)) regs q₀ hnone
      exact ⟨by rw [hl.1], hl.2⟩
    intro k
    induction k with
    | zero => intros; exact ⟨rfl, rfl⟩
    | succ k ihk =>
      intro r q hlk
      simp only [duelOutcomeLoop] at hlk
      cases hd1 : duelOutcomeStep ansA ansB body r q with
      | some b => rw [hd1] at hlk; cases hlk
      | none =>
        rw [hd1] at hlk
        have h1 := ih r q hd1
        have h2 := ihk _ _ hlk
        simp only [execLoop, candTruthLoop, h1.1, h1.2]
        rw [h1.1] at h2
        exact ⟨by rw [h2.1], by rw [h2.2]⟩

/-- **Concrete `ExpOracleProg` Pairwise Duel Soundness (`duelOutcomeStep_preserves_truth`):**
Given two self-verified candidates `a, b` against `O_base = !B`, if at least one is truthful
relative to `A` (`A φ = true ↔ ∃ w, |w| = wBound(|φ|) ∧ !O_base (pairWord φ w) = true`), then
picking `a` on `none | some true` and `b` on `some false` ALWAYS yields a truthful, self-verified
candidate. -/
theorem duelOutcomeStep_preserves_truth
    (P_adv : ExpOracleProg) (tW jW wBound : PolyBound)
    (A O_base : Word → Bool)
    (hSound : ∀ φ w, w.length = wBound.eval φ.length → O_base (pairWord φ w) = false → A φ = true)
    (a b x : Word) (p : ExpOracleProg) (regs : Regs) (q₀ : Nat)
    (hva : candVerifiedStep P_adv tW jW wBound O_base a x p regs q₀ = true)
    (hvb : candVerifiedStep P_adv tW jW wBound O_base b x p regs q₀ = true) :
    let ansA := fun q => advBit P_adv tW jW a false x q 0
    let ansB := fun q => advBit P_adv tW jW b false x q 0
    let win := match duelOutcomeStep ansA ansB p regs q₀ with | some false => b | _ => a
    (candTruthStep A ansA p regs q₀ = true ∨ candTruthStep A ansB p regs q₀ = true) →
    candTruthStep A (fun q => advBit P_adv tW jW win false x q 0) p regs q₀ = true := by
  intro ansA ansB win
  -- Prove the two directional invariants simultaneously by induction on `p`:
  -- (1) if `a` is truthful, `duelOutcomeStep ≠ some false`
  -- (2) if `b` is truthful, `duelOutcomeStep ≠ some true`
  suffices hdir :
      (candTruthStep A ansA p regs q₀ = true → duelOutcomeStep ansA ansB p regs q₀ ≠ some false) ∧
      (candTruthStep A ansB p regs q₀ = true → duelOutcomeStep ansA ansB p regs q₀ ≠ some true) by
    intro htr
    dsimp only [win]
    cases hd : duelOutcomeStep ansA ansB p regs q₀ with
    | none =>
      rcases htr with hta | htb
      · exact hta
      · rw [(duelOutcomeStep_none_eq A ansA ansB p regs q₀ hd).2]; exact htb
    | some bit =>
      cases bit with
      | true =>
        rcases htr with hta | htb
        · exact hta
        · exact absurd hd (hdir.2 htb)
      | false =>
        rcases htr with hta | htb
        · exact absurd hd (hdir.1 hta)
        · exact htb
  induction p generalizing regs q₀ with
  | skip => exact ⟨by simp [duelOutcomeStep], by simp [duelOutcomeStep]⟩
  | assign _ _ => exact ⟨by simp [duelOutcomeStep], by simp [duelOutcomeStep]⟩
  | query dst src =>
    simp only [candVerifiedStep, candTruthStep, duelOutcomeStep, beq_iff_eq] at hva hvb ⊢
    constructor
    · intro hta hcontra
      by_cases heq : ansA q₀ = ansB q₀
      · simp [heq] at hcontra
      · simp only [heq, ite_false, Option.some.injEq] at hcontra
        have hb : ansB q₀ = true := by cases hb' : ansB q₀ <;> simp_all
        change (if ansB q₀ = true then !O_base (pairWord (regs src)
          (candWit P_adv tW jW b x q₀ (wBound.eval (regs src).length))) else true) = true at hvb
        simp only [hb, ite_true, Bool.not_eq_true'] at hvb
        have hA : A (regs src) = true := hSound (regs src) _ (by simp [candWit]) hvb
        rw [hcontra, hA] at hta; cases hta
    · intro htb hcontra
      by_cases heq : ansA q₀ = ansB q₀
      · simp [heq] at hcontra
      · simp only [heq, ite_false, Option.some.injEq] at hcontra
        have hb : ansB q₀ = false := by cases hb' : ansB q₀ <;> simp_all
        change (if ansA q₀ = true then !O_base (pairWord (regs src)
          (candWit P_adv tW jW a x q₀ (wBound.eval (regs src).length))) else true) = true at hva
        simp only [hcontra, ite_true, Bool.not_eq_true'] at hva
        have hA : A (regs src) = true := hSound (regs src) _ (by simp [candWit]) hva
        rw [hb, hA] at htb; cases htb
  | seq p1 p2 ih1 ih2 =>
    simp only [candVerifiedStep, Bool.and_eq_true] at hva hvb
    simp only [candTruthStep, Bool.and_eq_true, duelOutcomeStep]
    have h1 := ih1 regs q₀ hva.1 hvb.1
    constructor
    · rintro ⟨hta1, hta2⟩
      cases hd1 : duelOutcomeStep ansA ansB p1 regs q₀ with
      | some bit =>
        intro hcontra
        injection hcontra with hb; subst hb
        exact h1.1 hta1 hd1
      | none =>
        have heq1 := (duelOutcomeStep_none_eq A ansA ansB p1 regs q₀ hd1).1
        have hvb2 : candVerifiedStep P_adv tW jW wBound O_base b x p2
            (execProgStep (fun q _ => ansA q) p1 regs q₀).1
            (execProgStep (fun q _ => ansA q) p1 regs q₀).2.2 = true := by
          rw [heq1]; exact hvb.2
        exact (ih2 _ _ hva.2 hvb2).1 hta2
    · rintro ⟨htb1, htb2⟩
      cases hd1 : duelOutcomeStep ansA ansB p1 regs q₀ with
      | some bit =>
        intro hcontra
        injection hcontra with hb; subst hb
        exact h1.2 htb1 hd1
      | none =>
        have heq1 := (duelOutcomeStep_none_eq A ansA ansB p1 regs q₀ hd1).1
        have hvb2 : candVerifiedStep P_adv tW jW wBound O_base b x p2
            (execProgStep (fun q _ => ansA q) p1 regs q₀).1
            (execProgStep (fun q _ => ansA q) p1 regs q₀).2.2 = true := by
          rw [heq1]; exact hvb.2
        have htb2' : candTruthStep A ansB p2
            (execProgStep (fun q _ => ansA q) p1 regs q₀).1
            (execProgStep (fun q _ => ansA q) p1 regs q₀).2.2 = true := by
          rw [heq1]; exact htb2
        exact (ih2 _ _ hva.2 hvb2).2 htb2'
  | ite c t f iht ihf =>
    simp only [candVerifiedStep] at hva hvb
    simp only [candTruthStep, duelOutcomeStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at hva hvb ⊢; exact iht regs q₀ hva hvb
    · simp only [hc, Bool.false_eq_true, ite_false] at hva hvb ⊢; exact ihf regs q₀ hva hvb
  | loop bReg body ih =>
    simp only [candVerifiedStep] at hva hvb
    simp only [candTruthStep, duelOutcomeStep]
    suffices hloop : ∀ k r q,
        candVerifiedLoop (candVerifiedStep P_adv tW jW wBound O_base a x body)
          (execProgStep (fun q _ => ansA q) body) k r q = true →
        candVerifiedLoop (candVerifiedStep P_adv tW jW wBound O_base b x body)
          (execProgStep (fun q _ => ansB q) body) k r q = true →
        (candTruthLoop (candTruthStep A ansA body) (execProgStep (fun q _ => ansA q) body) k r q = true →
          duelOutcomeLoop (duelOutcomeStep ansA ansB body) (execProgStep (fun q _ => ansA q) body) k r q ≠ some false) ∧
        (candTruthLoop (candTruthStep A ansB body) (execProgStep (fun q _ => ansB q) body) k r q = true →
          duelOutcomeLoop (duelOutcomeStep ansA ansB body) (execProgStep (fun q _ => ansA q) body) k r q ≠ some true) by
      exact hloop (bitsToNat (regs bReg)) regs q₀ hva hvb
    intro k
    induction k with
    | zero => intro r q _ _; exact ⟨by simp [duelOutcomeLoop], by simp [duelOutcomeLoop]⟩
    | succ k ihk =>
      intro r q hka hkb
      simp only [candVerifiedLoop, Bool.and_eq_true] at hka hkb
      simp only [candTruthLoop, Bool.and_eq_true, duelOutcomeLoop]
      have h1 := ih r q hka.1 hkb.1
      constructor
      · rintro ⟨hta1, hta2⟩
        cases hd1 : duelOutcomeStep ansA ansB body r q with
        | some bit =>
          intro hcontra; injection hcontra with hb; subst hb; exact h1.1 hta1 hd1
        | none =>
          have heq1 := (duelOutcomeStep_none_eq A ansA ansB body r q hd1).1
          rw [← heq1] at hkb
          exact (ihk _ _ hka.2 hkb.2).1 hta2
      · rintro ⟨htb1, htb2⟩
        cases hd1 : duelOutcomeStep ansA ansB body r q with
        | some bit =>
          intro hcontra; injection hcontra with hb; subst hb; exact h1.2 htb1 hd1
        | none =>
          have heq1 := (duelOutcomeStep_none_eq A ansA ansB body r q hd1).1
          rw [← heq1] at hkb htb2
          exact (ihk _ _ hka.2 hkb.2).2 htb2

/-- `captureQueryStep` leaves `cap` unchanged whenever `target` lies outside `[q₀, nextQ)`. -/
private theorem captureQueryStep_outside (R : Nat → Word → Bool) (target : Nat)
    (p : ExpOracleProg) (regs : Regs) (q₀ : Nat) (cap : Option Word)
    (h : target < q₀ ∨ execNextQStep R p regs q₀ ≤ target) :
    captureQueryStep R target p regs q₀ cap = cap := by
  induction p generalizing regs q₀ cap with
  | skip => rfl
  | assign _ _ => rfl
  | query _ _ =>
    simp only [execNextQStep, execProgStep] at h
    simp only [captureQueryStep]
    have hne : q₀ ≠ target := by omega
    simp [hne]
  | seq p1 p2 ih1 ih2 =>
    simp only [execNextQStep, execProgStep] at h
    have hq1 := execNextQStep_ge R p1 regs q₀
    have hq2 := execNextQStep_ge R p2 (execProgStep R p1 regs q₀).1 (execProgStep R p1 regs q₀).2.2
    simp only [execNextQStep] at hq1 hq2
    simp only [captureQueryStep]
    rw [ih1 regs q₀ cap (by simp [execNextQStep]; omega)]
    exact ih2 _ _ cap (by simp [execNextQStep]; omega)
  | ite c t f iht ihf =>
    simp only [execNextQStep, execProgStep] at h
    simp only [captureQueryStep]
    by_cases hc : wordToBool (regs c) = true
    · simp only [hc, ite_true] at h ⊢; exact iht regs q₀ cap h
    · simp only [hc, Bool.false_eq_true, ite_false] at h ⊢; exact ihf regs q₀ cap h
  | loop b body ih =>
    simp only [execNextQStep, execProgStep] at h
    simp only [captureQueryStep]
    suffices hl : ∀ k r q c0,
        (target < q ∨ (execLoop (execProgStep R body) k r q).2.2 ≤ target) →
        captureLoop (captureQueryStep R target body) (execProgStep R body) k r q c0 = c0 from
      hl (bitsToNat (regs b)) regs q₀ cap h
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ihk =>
      intro r q c0 hk
      simp only [execLoop] at hk
      have hq1 := execNextQStep_ge R body r q
      have hq2 := execLoop_nextQ_ge (execProgStep R body) (execNextQStep_ge R body) k
        (execProgStep R body r q).1 (execProgStep R body r q).2.2
      simp only [execNextQStep] at hq1
      simp only [captureLoop]
      rw [ih r q c0 (by simp [execNextQStep]; omega)]
      exact ihk _ _ c0 (by omega)

/-- **True-Advice Soundness Lemma:**
If `a*` is the true advice string for `auxLang P_M t_M wBound B` at length `auxLen t_M jW x.length`,
then along `P_M`'s run on `x`, `a*` is BOTH truthful relative to `A` AND self-verified against
`O_base = !B`. -/
theorem trueAdvice_verified_and_truthful
    (P_M P_adv : ExpOracleProg) (t_M wBound : PolyBound) (B : Word → Bool)
    (hMcost : ∀ (R : Nat → Word → Bool) (x : Word),
      execCostStep R P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (x aStar : Word)
    (hAdvDec : ∀ tag t j, t < expBound t_M x.length →
      j < expBound (wBound.expOfPoly t_M) x.length →
      advBit P_adv t_M (wBound.expOfPoly t_M) aStar tag x t j =
        auxLang P_M t_M wBound B (encodeAux t_M (wBound.expOfPoly t_M) tag x t j)) :
    let jW := wBound.expOfPoly t_M
    let A : Word → Bool := fun φ => prefixOracle wBound B (pairWord φ [])
    candTruthStep A (fun q => advBit P_adv t_M jW aStar false x q 0) P_M (initRegs x) 0 = true ∧
    candVerifiedStep P_adv t_M jW wBound (fun u => !B u) aStar x P_M (initRegs x) 0 = true := by
  intro jW A
  let ans := fun q => advBit P_adv t_M jW aStar false x q 0
  have hM := hMcost (fun _ q => A q) x
  have hgen : ∀ (p : ExpOracleProg) (regs : Regs) (q₀ : Nat),
      (∀ t, q₀ ≤ t → t < execNextQStep (fun _ q => A q) p regs q₀ →
        captureQueryStep (fun _ q => A q) t p regs q₀ none =
          captureQueryStep (fun _ q => A q) t P_M (initRegs x) 0 none) →
      q₀ + execCostStep (fun _ q => A q) p regs q₀ ≤ expBound t_M x.length →
      execCostStep (fun _ q => A q) p regs q₀ ≤ expBound t_M x.length →
      candTruthStep A ans p regs q₀ = true ∧
      candVerifiedStep P_adv t_M jW wBound (fun u => !B u) aStar x p regs q₀ = true := by
    intro p
    induction p with
    | skip => intros; exact ⟨rfl, rfl⟩
    | assign _ _ => intros; exact ⟨rfl, rfl⟩
    | query dst src =>
      intro regs q₀ hcap hQB hCost
      simp only [execCostStep, execProgStep] at hQB hCost
      have hqlt : q₀ < expBound t_M x.length := by omega
      have h0lt : 0 < expBound jW x.length := Nat.one_le_pow _ _ (by omega)
      have hcq := hcap q₀ (le_refl q₀) (by simp [execNextQStep, execProgStep])
      simp only [captureQueryStep, ite_true] at hcq
      have hnth : nthQueryWord (fun _ q => A q) P_M x q₀ = regs src := by
        unfold nthQueryWord; rw [← hcq]; rfl
      have hans_eq : ans q₀ = A (regs src) := by
        dsimp only [ans]
        rw [hAdvDec false q₀ 0 hqlt h0lt]
        unfold auxLang
        rw [decodeAux_encodeAux t_M jW false x hqlt h0lt]
        simp only [Bool.false_eq_true, ite_false]
        exact congrArg A hnth
      have hW_lt : wBound.eval (regs src).length ≤ expBound jW x.length :=
        le_trans (wBound.eval_mono (by omega : (regs src).length ≤ expBound t_M x.length))
          (PolyBound.expOfPoly_bound wBound t_M x.length)
      simp only [candTruthStep, candVerifiedStep, beq_iff_eq]
      refine ⟨hans_eq, ?_⟩
      change (if ans q₀ = true then !!B (pairWord (regs src)
        (candWit P_adv t_M jW aStar x q₀ (wBound.eval (regs src).length))) else true) = true
      cases hA : A (regs src) with
      | false =>
        rw [hans_eq, hA]; rfl
      | true =>
        simp only [hans_eq, hA, ite_true, Bool.not_not]
        have hwit_eq : candWit P_adv t_M jW aStar x q₀ (wBound.eval (regs src).length) =
            lexFirstWitness wBound B (regs src) := by
          apply List.ext_getElem
          · simp [candWit, lexFirstWitness_length]
          · intro j hj1 hj2
            simp only [candWit, List.getElem_map, List.getElem_range]
            simp only [candWit, List.length_map, List.length_range] at hj1
            have hjlt : j < expBound jW x.length := lt_of_lt_of_le hj1 hW_lt
            rw [hAdvDec true q₀ j hqlt hjlt]
            unfold auxLang
            rw [decodeAux_encodeAux t_M jW true x hqlt hjlt]
            simp only [ite_true]
            rw [hnth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
            rfl
        rw [hwit_eq]
        exact lexFirstWitness_sound wBound B (regs src)
          ((prefixOracle_nil_iff wBound B (regs src)).mp hA)
    | seq p1 p2 ih1 ih2 =>
      intro regs q₀ hcap hQB hCost
      simp only [execCostStep, execProgStep] at hQB hCost
      have hq1_ge := execNextQStep_ge (fun _ q => A q) p1 regs q₀
      have hq1_le := execNextQStep_le_add_cost (fun _ q => A q) p1 regs q₀
      have hq2_ge := execNextQStep_ge (fun _ q => A q) p2
        (execProgStep (fun _ q => A q) p1 regs q₀).1 (execProgStep (fun _ q => A q) p1 regs q₀).2.2
      simp only [execNextQStep, execCostStep] at hq1_ge hq1_le hq2_ge
      have h1 := ih1 regs q₀
        (fun t ht1 ht2 => by
          simp only [execNextQStep] at ht2
          have htall := hcap t ht1 (by simp only [execNextQStep, execProgStep]; omega)
          simp only [captureQueryStep] at htall
          rw [captureQueryStep_outside (fun _ q => A q) t p2 _ _ _ (Or.inl ht2)] at htall
          exact htall)
        (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      have heq1 := execProgStep_eq_of_candTruthStep A ans p1 regs q₀ h1.1
      have h2 := ih2 (execProgStep (fun _ q => A q) p1 regs q₀).1
        (execProgStep (fun _ q => A q) p1 regs q₀).2.2
        (fun t ht1 ht2 => by
          have htall := hcap t (le_trans hq1_ge ht1) (by simp only [execNextQStep, execProgStep]; exact ht2)
          simp only [captureQueryStep] at htall
          rw [captureQueryStep_outside (fun _ q => A q) t p1 regs q₀ none (Or.inr ht1)] at htall
          exact htall)
        (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      simp only [candTruthStep, candVerifiedStep, Bool.and_eq_true]
      refine ⟨⟨h1.1, ?_⟩, ⟨h1.2, ?_⟩⟩
      · rw [heq1]; exact h2.1
      · change candVerifiedStep P_adv t_M jW wBound (fun u => !B u) aStar x p2
          (execProgStep (fun q _ => ans q) p1 regs q₀).1
          (execProgStep (fun q _ => ans q) p1 regs q₀).2.2 = true
        rw [heq1]; exact h2.2
    | ite c t f iht ihf =>
      intro regs q₀ hcap hQB hCost
      simp only [execCostStep, execProgStep] at hQB hCost
      simp only [candTruthStep, candVerifiedStep]
      by_cases hc : wordToBool (regs c) = true
      · simp only [hc, ite_true] at hQB hCost ⊢
        exact iht regs q₀ (fun q hq1 hq2 => by
          have := hcap q hq1 (by simp [execNextQStep, execProgStep, hc]; exact hq2)
          simpa [captureQueryStep, hc] using this) (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
      · simp only [hc, Bool.false_eq_true, ite_false] at hQB hCost ⊢
        exact ihf regs q₀ (fun q hq1 hq2 => by
          have := hcap q hq1 (by simp [execNextQStep, execProgStep, hc]; exact hq2)
          simpa [captureQueryStep, hc] using this) (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
    | loop bReg body ih =>
      intro regs q₀ hcap hQB hCost
      simp only [execCostStep, execProgStep] at hQB hCost
      simp only [candTruthStep, candVerifiedStep]
      suffices hloop : ∀ k r q,
          (∀ t, q ≤ t → t < (execLoop (execProgStep (fun _ q => A q) body) k r q).2.2 →
            captureLoop (captureQueryStep (fun _ q => A q) t body)
              (execProgStep (fun _ q => A q) body) k r q none =
            captureQueryStep (fun _ q => A q) t P_M (initRegs x) 0 none) →
          q + (execLoop (execProgStep (fun _ q => A q) body) k r q).2.1 ≤ expBound t_M x.length →
          candTruthLoop (candTruthStep A ans body) (execProgStep (fun q _ => ans q) body) k r q = true ∧
          candVerifiedLoop (candVerifiedStep P_adv t_M jW wBound (fun u => !B u) aStar x body)
            (execProgStep (fun q _ => ans q) body) k r q = true by
        exact hloop (bitsToNat (regs bReg)) regs q₀
          (fun t ht1 ht2 => hcap t ht1 (by simpa [execNextQStep, execProgStep] using ht2))
          (by omega)
      intro k
      induction k with
      | zero => intros; exact ⟨rfl, rfl⟩
      | succ k ihk =>
        intro r q hlc hqB
        simp only [execLoop] at hqB
        have hq1_ge := execNextQStep_ge (fun _ q => A q) body r q
        have hq1_le := execNextQStep_le_add_cost (fun _ q => A q) body r q
        have hq2_ge := execLoop_nextQ_ge (execProgStep (fun _ q => A q) body)
          (execNextQStep_ge (fun _ q => A q) body) k
          (execProgStep (fun _ q => A q) body r q).1 (execProgStep (fun _ q => A q) body r q).2.2
        simp only [execNextQStep, execCostStep] at hq1_ge hq1_le
        have h1 := ih r q
          (fun t ht1 ht2 => by
            simp only [execNextQStep] at ht2
            have htall := hlc t ht1 (by simp only [execLoop]; omega)
            simp only [captureLoop] at htall
            have hout : ∀ m reg qi c0, t < qi →
                captureLoop (captureQueryStep (fun _ q => A q) t body)
                  (execProgStep (fun _ q => A q) body) m reg qi c0 = c0 := by
              intro m; induction m with
              | zero => intros; rfl
              | succ m ihm =>
                intro reg qi c0 hlt
                simp only [captureLoop]
                rw [captureQueryStep_outside _ t body reg qi c0 (Or.inl hlt)]
                have := execNextQStep_ge (fun _ q => A q) body reg qi
                simp only [execNextQStep] at this
                exact ihm _ _ c0 (by omega)
            rw [hout k _ _ _ ht2] at htall
            exact htall)
          (by simp [execCostStep]; omega) (by simp [execCostStep]; omega)
        have heq1 := execProgStep_eq_of_candTruthStep A ans body r q h1.1
        have h2 := ihk (execProgStep (fun _ q => A q) body r q).1
          (execProgStep (fun _ q => A q) body r q).2.2
          (fun t ht1 ht2 => by
            have htall := hlc t (le_trans hq1_ge ht1) (by simp only [execLoop]; exact ht2)
            simp only [captureLoop] at htall
            rw [captureQueryStep_outside _ t body r q none (Or.inr ht1)] at htall
            exact htall)
          (by omega)
        simp only [candTruthLoop, candVerifiedLoop, Bool.and_eq_true]
        rw [heq1]
        exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  exact hgen P_M (initRegs x) 0 (fun _ _ _ => rfl) (by simpa using hM) hM

/-- One step of bit-by-bit witness reconstruction inside `verifyHandler`. -/
def witExtractBody (P_adv : ExpOracleProg) (tW jW : PolyBound) (off : Nat) : ExpOracleProg :=
  seqList [
    evalAdvBitProg P_adv tW jW (off + 15) off (off + 5) (off + 2) (off + 9) (off + 1) (off + 10),
    .assign (off + 8) (.append (off + 8) (off + 10)),
    .assign (off + 9) (.succBin (off + 9))
  ]

/-- Self-verification query handler replacing each `.query dst src` in `P_M`:
saves `regs src` into `off + 14`, computes `ans(a, x, q)` into `dst`; when `true`, extracts
witness `w` bit-by-bit via `P_adv`, queries the base oracle `O_base` on `pairWord φ w`,
and updates `rValid := rValid && !O_base(...)`. -/
def verifyHandler (P_adv : ExpOracleProg) (tW jW wBound : PolyBound) (off dst src : Nat) :
    ExpOracleProg :=
  seqList [
    .assign (off + 14) (.copy src),
    evalAdvBitProg P_adv tW jW (off + 15) off (off + 4) (off + 2) (off + 6) (off + 1) dst,
    .ite dst
      (seqList [
        .assign (off + 7) (.polyEval wBound (off + 14)),
        .assign (off + 8) (.const []),
        .assign (off + 9) (.const []),
        .loop (off + 7) (witExtractBody P_adv tW jW off),
        .assign (off + 11) (.pair (off + 14) (off + 8)),
        .query (off + 12) (off + 11),
        .assign (off + 13) (.notBit (off + 12)),
        .assign (off + 3) (.andBit (off + 3) (off + 13))
      ])
      .skip,
    .assign (off + 2) (.succBin (off + 2))
  ]

/-- Concrete `ExpOracleProg` self-verifier taking `(x, a)` via `initRegsAdv x a` and returning
`[candVerifiedStep ...]` in register `0` using base oracle `O_base`. -/
def verifyCandidateProg (P_M P_adv : ExpOracleProg) (tW jW wBound : PolyBound) : ExpOracleProg :=
  let off := max P_M.maxReg 2
  .seq
    (seqList [
      .assign off (.copy 0),
      .assign (off + 1) (.copy 1),
      .assign (off + 2) (.const []),
      .assign (off + 3) (.const [true]),
      .assign (off + 4) (.const [false]),
      .assign (off + 5) (.const [true]),
      .assign (off + 6) (.const []),
      clearRegs 0 off,
      .assign 0 (.copy off)
    ])
    (.seq (P_M.replaceOracle (verifyHandler P_adv tW jW wBound off))
      (.assign 0 (.copy (off + 3))))

/-- Pairwise lockstep duel query handler (oracle-free!) comparing candidates `rA` (`off + 1`)
and `rB` (`off + 2`). -/
def duelHandler (P_adv : ExpOracleProg) (tW jW : PolyBound) (off dst _src : Nat) : ExpOracleProg :=
  seqList [
    .assign (off + 11) (.notBit (off + 4)),
    .ite (off + 11)
      (seqList [
        evalAdvBitProg P_adv tW jW (off + 12) off (off + 6) (off + 3) (off + 7) (off + 1) (off + 8),
        evalAdvBitProg P_adv tW jW (off + 12) off (off + 6) (off + 3) (off + 7) (off + 2) (off + 9),
        .assign (off + 10) (.eqWord (off + 8) (off + 9)),
        .ite (off + 10)
          (.assign dst (.copy (off + 8)))
          (seqList [
            .assign (off + 4) (.const [true]),
            .ite (off + 8) (.assign (off + 5) (.copy (off + 1))) (.assign (off + 5) (.copy (off + 2))),
            .assign dst (.copy (off + 8))
          ])
      ])
      (.assign dst (.const [false])),
    .assign (off + 3) (.succBin (off + 3))
  ]

/-- Concrete oracle-free pairwise duel program taking `(x, pairWord a b)` via `initRegsAdv` and
returning the winning advice word in register `0`. -/
def duelCandidatesProg (P_M P_adv : ExpOracleProg) (tW jW : PolyBound) : ExpOracleProg :=
  let off := max P_M.maxReg 2
  .seq
    (seqList [
      .assign off (.copy 0),
      .assign (off + 1) (.unpairFst 1),
      .assign (off + 2) (.unpairSnd 1),
      .assign (off + 3) (.const []),
      .assign (off + 4) (.const [false]),
      .assign (off + 5) (.copy (off + 1)),
      .assign (off + 6) (.const [false]),
      .assign (off + 7) (.const []),
      clearRegs 0 off,
      .assign 0 (.copy off)
    ])
    (.seq (P_M.replaceOracle (duelHandler P_adv tW jW off))
      (.assign 0 (.copy (off + 5))))

/-- Concrete oracle-free replay handler simulating `P_M` under candidate advice `off + 1`. -/
def replayHandler (P_adv : ExpOracleProg) (tW jW : PolyBound) (off dst _src : Nat) :
    ExpOracleProg :=
  .seq
    (evalAdvBitProg P_adv tW jW (off + 6) off (off + 3) (off + 2) (off + 4) (off + 1) dst)
    (.assign (off + 2) (.succBin (off + 2)))

/-- Concrete oracle-free replay program running `P_M(x)` using champion advice `a` (`initRegsAdv x a`). -/
def replayWithAdvProg (P_M P_adv : ExpOracleProg) (tW jW : PolyBound) : ExpOracleProg :=
  let off := max P_M.maxReg 2
  .seq
    (seqList [
      .assign off (.copy 0),
      .assign (off + 1) (.copy 1),
      .assign (off + 2) (.const []),
      .assign (off + 3) (.const [false]),
      .assign (off + 4) (.const []),
      clearRegs 0 off,
      .assign 0 (.copy off)
    ])
    (P_M.replaceOracle (replayHandler P_adv tW jW off))

/-- `duelCandidatesProg` is oracle-free whenever `P_adv` is oracle-free. -/
theorem duelCandidatesProg_oracleFree (P_M P_adv : ExpOracleProg) (tW jW : PolyBound)
    (hf : P_adv.oracleFree = true) : (duelCandidatesProg P_M P_adv tW jW).oracleFree = true := by
  unfold duelCandidatesProg
  simp only [ExpOracleProg.oracleFree, seqList, clearRegs_oracleFree, Bool.and_self, Bool.true_and,
    Bool.and_true]
  exact replaceOracle_oracleFree _ (fun d s => by
    simp [duelHandler, seqList, ExpOracleProg.oracleFree, evalAdvBitProg_oracleFree, hf]) P_M

/-- `replayWithAdvProg` is oracle-free whenever `P_adv` is oracle-free. -/
theorem replayWithAdvProg_oracleFree (P_M P_adv : ExpOracleProg) (tW jW : PolyBound)
    (hf : P_adv.oracleFree = true) : (replayWithAdvProg P_M P_adv tW jW).oracleFree = true := by
  unfold replayWithAdvProg
  simp only [ExpOracleProg.oracleFree, seqList, clearRegs_oracleFree, Bool.and_self, Bool.true_and]
  exact replaceOracle_oracleFree _ (fun d s => by
    simp [replayHandler, ExpOracleProg.oracleFree, evalAdvBitProg_oracleFree, hf]) P_M

/-- Uniform per-query step bound for `evalAdvBitProg` on `(x, a)` with `|a| ≤ pAdv(m)`. -/
def advCallBound (P_adv : ExpOracleProg) (tW jW pAdv pTime : PolyBound) (n : Nat) : Nat :=
  let m := auxLen tW jW n
  P_adv.maxReg + 25 * m + 5 * pAdv.eval m + 5 * expBound pTime m + 50

/-- Witness-extraction loop invariant for `witExtractBody`: appends `k` witness bits from `P_adv`
starting at index `j₀`, preserving all control registers and `< off`. -/
private theorem execLoop_witExtract (R : Nat → Word → Bool)
    (P_adv : ExpOracleProg) (hf : P_adv.oracleFree = true)
    (tW jW pAdv pTime : PolyBound)
    (hAdvCost : ∀ u a, a.length ≤ pAdv.eval u.length →
      execCostStep (fun _ _ => false) P_adv (initRegsAdv u a) 0 ≤ expBound pTime u.length)
    (off : Nat) (x a : Word) (q : Nat)
    (hq : q < 2 ^ tW.eval x.length)
    (ha : a.length ≤ pAdv.eval (auxLen tW jW x.length)) :
    ∀ (k j₀ : Nat) (regs : Regs) (qi : Nat),
      j₀ + k ≤ 2 ^ jW.eval x.length →
      regs off = x → regs (off + 1) = a → regs (off + 2) = natToBits q →
      regs (off + 5) = [true] → regs (off + 9) = natToBits j₀ →
      let res := execLoop (execProgStep R (witExtractBody P_adv tW jW off)) k regs qi
      (∀ r < off + 8, res.1 r = regs r) ∧
      res.1 (off + 14) = regs (off + 14) ∧
      res.1 (off + 8) = regs (off + 8) ++
        (List.range k).map (fun i => advBit P_adv tW jW a true x q (j₀ + i)) ∧
      res.1 (off + 9) = natToBits (j₀ + k) ∧
      res.2.2 = qi ∧
      res.2.1 ≤ k * (advCallBound P_adv tW jW pAdv pTime x.length +
        2 * ((regs (off + 8)).length + k) + 2 * (j₀ + k) + 15) := by
  intro k
  induction k with
  | zero =>
    intro j₀ regs qi _ _ _ _ _ hj0
    exact ⟨fun _ _ => rfl, rfl, by simp [execLoop], by simpa [execLoop] using hj0, rfl, by simp [execLoop]⟩
  | succ k ih =>
    intro j₀ regs qi hjk hx ha' hq' h5 hj0
    have hj_lt : j₀ < 2 ^ jW.eval x.length := by omega
    have hnbj0 : (natToBits j₀).length ≤ j₀ := natToBits_length_le j₀
    have hnbj1 : (natToBits (j₀ + 1)).length ≤ j₀ + 1 := natToBits_length_le (j₀ + 1)
    have hev := execProgStep_evalAdvBit R P_adv hf tW jW pAdv pTime hAdvCost
      (off + 15) off (off + 5) (off + 2) (off + 9) (off + 1) (off + 10)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      regs qi true q j₀ h5 hq' hj0 (by rw [hx]; exact hq) (by rw [hx]; exact hj_lt)
      (by rw [hx, ha']; exact ha)
    rcases hev with ⟨her, heq, hec⟩
    rw [hx, ha'] at her hec
    set s1 := (execProgStep R (evalAdvBitProg P_adv tW jW (off + 15) off (off + 5) (off + 2)
      (off + 9) (off + 1) (off + 10)) regs qi).1
    have hs1_8 : s1 (off + 8) = regs (off + 8) := by
      rw [her (off + 8) (by omega), regUpdate_other _ (by omega)]
    have hs1_10 : s1 (off + 10) = [advBit P_adv tW jW a true x q j₀] := by
      rw [her (off + 10) (by omega), regUpdate_self]
    set s2 : Regs := regUpdate s1 (off + 8) (regs (off + 8) ++ [advBit P_adv tW jW a true x q j₀])
    have hs2_eq : execProgStep R (.assign (off + 8) (.append (off + 8) (off + 10))) s1 qi =
        (s2, ((regs (off + 8)).length + 1) + ((regs (off + 8)).length + 1) + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_8, hs1_10, s2]
    have hs2_9 : s2 (off + 9) = natToBits j₀ := by
      dsimp only [s2]; rw [regUpdate_other _ (by omega), her (off + 9) (by omega),
        regUpdate_other _ (by omega), hj0]
    set s3 : Regs := regUpdate s2 (off + 9) (natToBits (j₀ + 1))
    have hs3_eq : execProgStep R (.assign (off + 9) (.succBin (off + 9))) s2 qi =
        (s3, (natToBits (j₀ + 1)).length + (natToBits j₀).length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs2_9, bitsToNat_natToBits, s3]
    have hstep_run : execProgStep R (witExtractBody P_adv tW jW off) regs qi =
        (s3,
          (execProgStep R (evalAdvBitProg P_adv tW jW (off + 15) off (off + 5) (off + 2)
            (off + 9) (off + 1) (off + 10)) regs qi).2.1 +
            ((((regs (off + 8)).length + 1) + ((regs (off + 8)).length + 1) + 1) +
              ((natToBits (j₀ + 1)).length + (natToBits j₀).length + 1)),
          qi) := by
      unfold witExtractBody
      simp only [seqList]
      rw [execProgStep_seq_parts _ _ _ _ s1 _ qi rfl heq]
      dsimp only
      rw [execProgStep_seq_parts _ _ _ _ s2 _ qi (by rw [hs2_eq]) (by rw [hs2_eq]), hs2_eq]
      dsimp only
      rw [hs3_eq]
    have hs3_lo : ∀ r < off + 8, s3 r = regs r := by
      intro r hr
      dsimp only [s3, s2]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        her r (by omega), regUpdate_other _ (by omega)]
    have hs3_14 : s3 (off + 14) = regs (off + 14) := by
      dsimp only [s3, s2]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        her (off + 14) (by omega), regUpdate_other _ (by omega)]
    have hs3_8 : s3 (off + 8) = regs (off + 8) ++ [advBit P_adv tW jW a true x q j₀] := by
      dsimp only [s3, s2]; rw [regUpdate_other _ (by omega), regUpdate_self]
    have hs3_9 : s3 (off + 9) = natToBits (j₀ + 1) := regUpdate_self ..
    have hrest := ih (j₀ + 1) s3 qi (by omega)
      (by rw [hs3_lo off (by omega), hx]) (by rw [hs3_lo (off + 1) (by omega), ha'])
      (by rw [hs3_lo (off + 2) (by omega), hq']) (by rw [hs3_lo (off + 5) (by omega), h5]) hs3_9
    rcases hrest with ⟨hlo2, h142, h82, h92, hq2, hc2⟩
    simp only [execLoop, hstep_run]
    refine ⟨fun r hr => by rw [hlo2 r hr, hs3_lo r hr], by rw [h142, hs3_14], ?_, ?_, hq2, ?_⟩
    · rw [h82, hs3_8, List.append_assoc, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.singleton_append, Nat.add_zero]
      congr 2; apply List.map_congr_left
      intro i _; simp only [Function.comp_apply]; congr 1; omega
    · rw [h92]; congr 1; omega
    · rw [hs3_8, List.length_append, List.length_singleton] at hc2
      have hC_ge : P_adv.maxReg + 25 * auxLen tW jW x.length + 5 * a.length +
          5 * expBound pTime (auxLen tW jW x.length) + 50 ≤
          advCallBound P_adv tW jW pAdv pTime x.length := by
        unfold advCallBound; dsimp only; omega
      have hstep_le :
          (execProgStep R (evalAdvBitProg P_adv tW jW (off + 15) off (off + 5) (off + 2)
            (off + 9) (off + 1) (off + 10)) regs qi).2.1 +
            ((((regs (off + 8)).length + 1) + ((regs (off + 8)).length + 1) + 1) +
              ((natToBits (j₀ + 1)).length + (natToBits j₀).length + 1)) ≤
          advCallBound P_adv tW jW pAdv pTime x.length +
            2 * ((regs (off + 8)).length + (k + 1)) + 2 * (j₀ + (k + 1)) + 15 := by omega
      have heq1 : (regs (off + 8)).length + 1 + k = (regs (off + 8)).length + (k + 1) := by omega
      have heq2 : j₀ + 1 + k = j₀ + (k + 1) := by omega
      rw [heq1, heq2] at hc2
      have hmul : (k + 1) * (advCallBound P_adv tW jW pAdv pTime x.length +
            2 * ((regs (off + 8)).length + (k + 1)) + 2 * (j₀ + (k + 1)) + 15) =
          k * (advCallBound P_adv tW jW pAdv pTime x.length +
            2 * ((regs (off + 8)).length + (k + 1)) + 2 * (j₀ + (k + 1)) + 15) +
          (advCallBound P_adv tW jW pAdv pTime x.length +
            2 * ((regs (off + 8)).length + (k + 1)) + 2 * (j₀ + (k + 1)) + 15) := by ring
      omega

/-- Exact semantics and step-cost bound for `verifyCandidateProg` on `initRegsAdv x a` under
ANY reply stream `R`, specializing to `candVerifiedStep` when `R = fun _ u => O_base u`. -/
theorem execProgStep_verifyCandidateProg (R : Nat → Word → Bool)
    (P_M P_adv : ExpOracleProg) (hf : P_adv.oracleFree = true)
    (t_M wBound pAdv pTime : PolyBound)
    (hMcost : ∀ (R' : Nat → Word → Bool) (x : Word),
      execCostStep R' P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (hAdvCost : ∀ u a, a.length ≤ pAdv.eval u.length →
      execCostStep (fun _ _ => false) P_adv (initRegsAdv u a) 0 ≤ expBound pTime u.length)
    (x a : Word) (qi : Nat)
    (ha : a.length ≤ pAdv.eval (auxLen t_M (wBound.expOfPoly t_M) x.length)) :
    let jW := wBound.expOfPoly t_M
    let B := expBound t_M x.length
    let W := expBound jW x.length
    let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
    let res := execProgStep R (verifyCandidateProg P_M P_adv t_M jW wBound) (initRegsAdv x a) qi
    (∃ v : Bool, res.1 0 = [v]) ∧
    res.2.1 ≤ (max P_M.maxReg 2) + 4 * x.length + 2 * a.length + 30 +
      B * (W * (Cadv + 4 * W + 15) + Cadv + 12 * B + 10 * W + 65) ∧
    (∀ O_base : Word → Bool, (∀ q' u, R q' u = O_base u) →
      res.1 0 = [candVerifiedStep P_adv t_M jW wBound O_base a x P_M (initRegs x) 0]) := by
  let jW := wBound.expOfPoly t_M
  let B := expBound t_M x.length
  let W := expBound jW x.length
  let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
  let off := max P_M.maxReg 2
  let ansA : Nat → Word → Bool := fun q _ => advBit P_adv t_M jW a false x q 0
  let Cstep : Nat := W * (Cadv + 4 * W + 15) + Cadv + 12 * B + 10 * W + 64
  have h0lt : 0 < W := Nat.one_le_pow _ _ (by omega)
  have hCadv_ge : P_adv.maxReg + 25 * auxLen t_M jW x.length + 5 * a.length +
      5 * expBound pTime (auxLen t_M jW x.length) + 50 ≤ Cadv := by
    unfold Cadv advCallBound; dsimp only [jW] at ha ⊢; omega
  -- Single query-handler lemma
  have hVerHandler : ∀ (dst src : Nat) (regs : Regs) (q rIdx : Nat) (v : Bool),
      dst < off → src < off → q < B → (regs src).length < B →
      regs off = x → regs (off + 1) = a → regs (off + 2) = natToBits q →
      regs (off + 3) = [v] → regs (off + 4) = [false] → regs (off + 5) = [true] →
      regs (off + 6) = [] →
      let res := execProgStep R (verifyHandler P_adv t_M jW wBound off dst src) regs rIdx
      (∀ r < off, res.1 r = regUpdate regs dst [ansA q (regs src)] r) ∧
      res.1 off = x ∧ res.1 (off + 1) = a ∧ res.1 (off + 2) = natToBits (q + 1) ∧
      (∃ v' : Bool, res.1 (off + 3) = [v']) ∧
      res.1 (off + 4) = [false] ∧ res.1 (off + 5) = [true] ∧ res.1 (off + 6) = [] ∧
      res.2.1 ≤ Cstep ∧
      (∀ O_base : Word → Bool, (∀ q' u, R q' u = O_base u) →
        res.1 (off + 3) = [v && (if ansA q (regs src) then
          !O_base (pairWord (regs src) (candWit P_adv t_M jW a x q (wBound.eval (regs src).length)))
          else true)]) := by
    intro dst src regs q rIdx v hdst hsrc hqlt hsrclen hx ha' hq' hv h4 h5 h6
    set φ := regs src
    have hnbq : (natToBits q).length ≤ B := le_trans (natToBits_length_le q) (Nat.le_of_lt hqlt)
    have hnbq1 : (natToBits (q + 1)).length ≤ B := le_trans (natToBits_length_le (q + 1)) (by omega)
    set s0 : Regs := regUpdate regs (off + 14) φ
    have hs0 : execProgStep R (.assign (off + 14) (.copy src)) regs rIdx =
        (s0, φ.length + φ.length + 1, rIdx) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, s0, φ]
    have hs0_lt : ∀ r < off + 14, s0 r = regs r := fun r hr => by
      dsimp only [s0]; rw [regUpdate_other _ (by omega)]
    have hev := execProgStep_evalAdvBit R P_adv hf t_M jW pAdv pTime hAdvCost
      (off + 15) off (off + 4) (off + 2) (off + 6) (off + 1) dst
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      s0 rIdx false q 0
      (by rw [hs0_lt _ (by omega), h4]) (by rw [hs0_lt _ (by omega), hq'])
      (by rw [hs0_lt _ (by omega), h6]; simp [natToBits])
      (by rw [hs0_lt _ (by omega), hx]; exact hqlt) (by rw [hs0_lt _ (by omega), hx]; exact h0lt)
      (by rw [hs0_lt (off + 1) (by omega), ha', hs0_lt off (by omega), hx]; exact ha)
    rcases hev with ⟨her, heq, hec⟩
    rw [hs0_lt off (by omega), hx, hs0_lt (off + 1) (by omega), ha'] at her hec
    set s1 := (execProgStep R (evalAdvBitProg P_adv t_M jW (off + 15) off (off + 4) (off + 2)
      (off + 6) (off + 1) dst) s0 rIdx).1
    have hs1_dst : s1 dst = [ansA q φ] := by rw [her dst (by omega), regUpdate_self]
    have hs1_14 : s1 (off + 14) = φ := by
      rw [her (off + 14) (by omega), regUpdate_other _ (by omega)]; exact regUpdate_self ..
    have hs1_ge : ∀ k < 14, s1 (off + k) = regs (off + k) := fun k hk => by
      rw [her (off + k) (by omega), regUpdate_other _ (by omega), hs0_lt _ (by omega)]
    have hs1_0 : s1 off = x := by simpa [hx] using hs1_ge 0 (by omega)
    have hs1_lo : ∀ r < off, s1 r = regUpdate regs dst [ansA q φ] r := fun r hr => by
      rw [her r (by omega)]
      by_cases h : r = dst
      · subst h; rw [regUpdate_self, regUpdate_self]
      · rw [regUpdate_other _ h, regUpdate_other _ h, hs0_lt r (by omega)]
    -- Handle the `.ite dst` branch
    let iteProg : ExpOracleProg := .ite dst
      (seqList [
        .assign (off + 7) (.polyEval wBound (off + 14)),
        .assign (off + 8) (.const []),
        .assign (off + 9) (.const []),
        .loop (off + 7) (witExtractBody P_adv t_M jW off),
        .assign (off + 11) (.pair (off + 14) (off + 8)),
        .query (off + 12) (off + 11),
        .assign (off + 13) (.notBit (off + 12)),
        .assign (off + 3) (.andBit (off + 3) (off + 13))
      ]) .skip
    have hite :
        let ri := execProgStep R iteProg s1 rIdx
        (∀ r < off, ri.1 r = s1 r) ∧
        ri.1 off = x ∧ ri.1 (off + 1) = a ∧ ri.1 (off + 2) = natToBits q ∧
        (∃ v' : Bool, ri.1 (off + 3) = [v']) ∧
        ri.1 (off + 4) = [false] ∧ ri.1 (off + 5) = [true] ∧ ri.1 (off + 6) = [] ∧
        ri.2.1 ≤ W * (Cadv + 4 * W + 15) + 8 * B + 10 * W + 45 ∧
        (∀ O_base : Word → Bool, (∀ q' u, R q' u = O_base u) →
          ri.1 (off + 3) = [v && (if ansA q φ then
            !O_base (pairWord φ (candWit P_adv t_M jW a x q (wBound.eval φ.length))) else true)]) := by
      cases hans : ansA q φ with
      | false =>
        simp only [iteProg, execProgStep, hs1_dst, hans, wordToBool, List.headD_cons,
          Bool.false_eq_true, ite_false]
        refine ⟨fun _ _ => trivial, hs1_0, by rw [hs1_ge 1 (by omega), ha'],
          by rw [hs1_ge 2 (by omega), hq'], ⟨v, by rw [hs1_ge 3 (by omega), hv]⟩,
          by rw [hs1_ge 4 (by omega), h4], by rw [hs1_ge 5 (by omega), h5],
          by rw [hs1_ge 6 (by omega), h6], by omega,
          fun _ _ => by rw [hs1_ge 3 (by omega), hv]; simp⟩
      | true =>
        set wL := wBound.eval φ.length
        have hwL_le : wL ≤ W :=
          le_trans (wBound.eval_mono (Nat.le_of_lt hsrclen)) (PolyBound.expOfPoly_bound wBound t_M x.length)
        have hnbwL : (natToBits wL).length ≤ W := le_trans (natToBits_length_le wL) hwL_le
        set t1 : Regs := regUpdate s1 (off + 7) (natToBits wL)
        set t2 : Regs := regUpdate t1 (off + 8) []
        set t3 : Regs := regUpdate t2 (off + 9) []
        have ht1 : execProgStep R (.assign (off + 7) (.polyEval wBound (off + 14))) s1 rIdx =
            (t1, (natToBits wL).length + φ.length + 1, rIdx) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_14, t1, wL]
        have ht2 : execProgStep R (.assign (off + 8) (.const [])) t1 rIdx = (t2, 1, rIdx) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, t2]
        have ht3 : execProgStep R (.assign (off + 9) (.const [])) t2 rIdx = (t3, 1, rIdx) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, t3]
        have ht3_lt : ∀ r < off + 7, t3 r = s1 r := fun r hr => by
          dsimp only [t3, t2, t1]
          rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega)]
        have ht3_7 : t3 (off + 7) = natToBits wL := by
          dsimp only [t3, t2, t1]; rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
        have ht3_8 : t3 (off + 8) = [] := by
          dsimp only [t3, t2]; rw [regUpdate_other _ (by omega), regUpdate_self]
        have ht3_9 : t3 (off + 9) = natToBits 0 := by
          dsimp only [t3]; rw [regUpdate_self]; simp [natToBits]
        have ht3_14 : t3 (off + 14) = φ := by
          dsimp only [t3, t2, t1]
          rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), hs1_14]
        have hloop := execLoop_witExtract R P_adv hf t_M jW pAdv pTime hAdvCost off x a q hqlt ha
          wL 0 t3 rIdx (by simpa [W, expBound] using hwL_le) (by rw [ht3_lt off (by omega), hs1_0])
          (by rw [ht3_lt (off + 1) (by omega), hs1_ge 1 (by omega), ha'])
          (by rw [ht3_lt (off + 2) (by omega), hs1_ge 2 (by omega), hq'])
          (by rw [ht3_lt (off + 5) (by omega), hs1_ge 5 (by omega), h5]) ht3_9
        rcases hloop with ⟨hllo, hl14, hl8, _, hlq, hlcost⟩
        rw [ht3_8, List.nil_append] at hl8
        rw [ht3_8, List.length_nil, Nat.zero_add] at hlcost
        rw [ht3_14] at hl14
        have hwit_eq : (List.range wL).map (fun i => advBit P_adv t_M jW a true x q (0 + i)) =
            candWit P_adv t_M jW a x q wL := by
          unfold candWit; apply List.map_congr_left; intro i _; simp
        rw [hwit_eq] at hl8
        set lres := execLoop (execProgStep R (witExtractBody P_adv t_M jW off)) wL t3 rIdx
        set witW := candWit P_adv t_M jW a x q wL
        have hwit_len : witW.length = wL := by simp [witW, candWit]
        have hpl : (pairWord φ witW).length = 2 * φ.length + 2 + wL := by
          rw [pairWord_length, hwit_len]
        set t4 : Regs := regUpdate lres.1 (off + 11) (pairWord φ witW)
        set t5 : Regs := regUpdate t4 (off + 12) [R rIdx (pairWord φ witW)]
        set t6 : Regs := regUpdate t5 (off + 13) [!R rIdx (pairWord φ witW)]
        set t7 : Regs := regUpdate t6 (off + 3) [v && !R rIdx (pairWord φ witW)]
        have ht4 : execProgStep R (.assign (off + 11) (.pair (off + 14) (off + 8))) lres.1 rIdx =
            (t4, (pairWord φ witW).length + (φ.length + wL) + 1, rIdx) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hl14, hl8, hwit_len, t4, witW]
        have ht4_11 : t4 (off + 11) = pairWord φ witW := regUpdate_self ..
        have ht5 : execProgStep R (.query (off + 12) (off + 11)) t4 rIdx =
            (t5, (pairWord φ witW).length + 1, rIdx + 1) := by
          simp [execProgStep, ht4_11, t5]
        have ht5_12 : t5 (off + 12) = [R rIdx (pairWord φ witW)] := regUpdate_self ..
        have ht6 : execProgStep R (.assign (off + 13) (.notBit (off + 12))) t5 (rIdx + 1) =
            (t6, 3, rIdx + 1) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, ht5_12, wordToBool, t6]
        have ht6_3 : t6 (off + 3) = [v] := by
          dsimp only [t6, t5, t4]
          rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
            hllo (off + 3) (by omega), ht3_lt (off + 3) (by omega), hs1_ge 3 (by omega), hv]
        have ht6_13 : t6 (off + 13) = [!R rIdx (pairWord φ witW)] := regUpdate_self ..
        have ht7 : execProgStep R (.assign (off + 3) (.andBit (off + 3) (off + 13))) t6 (rIdx + 1) =
            (t7, 4, rIdx + 1) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, ht6_3, ht6_13, wordToBool, t7]
        have hsloop : execProgStep R (.loop (off + 7) (witExtractBody P_adv t_M jW off)) t3 rIdx =
            (lres.1, lres.2.1 + (natToBits wL).length + 1, rIdx) := by
          simp [execProgStep, ht3_7, bitsToNat_natToBits, lres, hlq]
        have hrun_ite : execProgStep R iteProg s1 rIdx =
            (t7, ((natToBits wL).length + φ.length + 1) +
              (1 + (1 + ((lres.2.1 + (natToBits wL).length + 1) +
                (((pairWord φ witW).length + (φ.length + wL) + 1) +
                  (((pairWord φ witW).length + 1) + (3 + 4)))))) + 1, rIdx + 1) := by
          conv_lhs => unfold iteProg; rw [execProgStep]; simp only [hs1_dst, hans, wordToBool,
            List.headD_cons, ite_true, seqList]
          rw [execProgStep_seq_parts _ _ _ _ t1 _ rIdx (by rw [ht1]) (by rw [ht1]), ht1]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ t2 _ rIdx (by rw [ht2]) (by rw [ht2]), ht2]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ t3 _ rIdx (by rw [ht3]) (by rw [ht3]), ht3]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ lres.1 _ rIdx (by rw [hsloop]) (by rw [hsloop]), hsloop]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ t4 _ rIdx (by rw [ht4]) (by rw [ht4]), ht4]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ t5 _ (rIdx + 1) (by rw [ht5]) (by rw [ht5]), ht5]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ t6 _ (rIdx + 1) (by rw [ht6]) (by rw [ht6]), ht6]; dsimp only
          rw [ht7]
        rw [hrun_ite]; dsimp only
        have ht7_lo : ∀ r < off + 7, r ≠ off + 3 → t7 r = s1 r := fun r hr h3 => by
          dsimp only [t7, t6, t5, t4]
          rw [regUpdate_other _ h3, regUpdate_other _ (by omega), regUpdate_other _ (by omega),
            regUpdate_other _ (by omega), hllo r (by omega), ht3_lt r hr]
        refine ⟨fun r hr => ht7_lo r (by omega) (by omega),
          by rw [ht7_lo off (by omega) (by omega), hs1_0],
          by rw [ht7_lo (off + 1) (by omega) (by omega), hs1_ge 1 (by omega), ha'],
          by rw [ht7_lo (off + 2) (by omega) (by omega), hs1_ge 2 (by omega), hq'],
          ⟨v && !R rIdx (pairWord φ witW), regUpdate_self ..⟩,
          by rw [ht7_lo (off + 4) (by omega) (by omega), hs1_ge 4 (by omega), h4],
          by rw [ht7_lo (off + 5) (by omega) (by omega), hs1_ge 5 (by omega), h5],
          by rw [ht7_lo (off + 6) (by omega) (by omega), hs1_ge 6 (by omega), h6], ?_, ?_⟩
        · have hmul : wL * (Cadv + 2 * wL + 2 * wL + 15) ≤ W * (Cadv + 4 * W + 15) :=
            Nat.mul_le_mul hwL_le (by omega)
          dsimp only [lres, Cadv] at hlcost hmul ⊢; omega
        · intro O_base hR; dsimp only [t7]; rw [regUpdate_self, hR rIdx]; rfl
    set ri := execProgStep R iteProg s1 rIdx
    rcases hite with ⟨hir_lo, hir0, hir1, hir2, ⟨v', hir3⟩, hir4, hir5, hir6, hic, hiO⟩
    have hs_last : execProgStep R (.assign (off + 2) (.succBin (off + 2))) ri.1 ri.2.2 =
        (regUpdate ri.1 (off + 2) (natToBits (q + 1)),
          (natToBits (q + 1)).length + (natToBits q).length + 1, ri.2.2) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hir2, bitsToNat_natToBits]
    have hvh : verifyHandler P_adv t_M jW wBound off dst src =
        .seq (.assign (off + 14) (.copy src))
          (.seq (evalAdvBitProg P_adv t_M jW (off + 15) off (off + 4) (off + 2)
              (off + 6) (off + 1) dst)
            (.seq iteProg (.assign (off + 2) (.succBin (off + 2))))) := rfl
    rw [hvh]
    rw [execProgStep_seq_parts _ _ _ _ s0 _ rIdx (by rw [hs0]) (by rw [hs0]), hs0]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ s1 _ rIdx rfl heq]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ ri.1 _ ri.2.2 rfl rfl]; dsimp only
    rw [hs_last]; dsimp only
    refine ⟨fun r hr => by rw [regUpdate_other _ (by omega), hir_lo r hr, hs1_lo r hr],
      by rw [regUpdate_other _ (by omega), hir0], by rw [regUpdate_other _ (by omega), hir1],
      regUpdate_self .., ⟨v', by rw [regUpdate_other _ (by omega), hir3]⟩,
      by rw [regUpdate_other _ (by omega), hir4], by rw [regUpdate_other _ (by omega), hir5],
      by rw [regUpdate_other _ (by omega), hir6], by dsimp only [Cstep, ri] at hic ⊢; omega,
      fun O_base hR => by rw [regUpdate_other _ (by omega), hiO O_base hR]⟩
  have hSim : ∀ (p : ExpOracleProg) (_ : p.maxReg ≤ off) (regs regs' : Regs) (q₀ rIdx : Nat) (v : Bool),
      (∀ r < off, regs' r = regs r) →
      regs' off = x → regs' (off + 1) = a → regs' (off + 2) = natToBits q₀ →
      regs' (off + 3) = [v] → regs' (off + 4) = [false] → regs' (off + 5) = [true] →
      regs' (off + 6) = [] → q₀ + execCostStep ansA p regs q₀ ≤ B →
      let rSim := execProgStep ansA p regs q₀
      let rRep := execProgStep R (p.replaceOracle (verifyHandler P_adv t_M jW wBound off)) regs' rIdx
      (∀ r < off, rRep.1 r = rSim.1 r) ∧
      rRep.1 off = x ∧ rRep.1 (off + 1) = a ∧ rRep.1 (off + 2) = natToBits rSim.2.2 ∧
      (∃ v' : Bool, rRep.1 (off + 3) = [v']) ∧
      rRep.1 (off + 4) = [false] ∧ rRep.1 (off + 5) = [true] ∧ rRep.1 (off + 6) = [] ∧
      rRep.2.1 ≤ rSim.2.1 * (Cstep + 1) ∧
      (∀ O_base : Word → Bool, (∀ q' u, R q' u = O_base u) →
        rRep.1 (off + 3) = [v && candVerifiedStep P_adv t_M jW wBound O_base a x p regs q₀]) := by
    intro p; induction p with
    | skip =>
      intro _ regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 _
      exact ⟨hag, hx, ha', hq', ⟨v, hv⟩, h4, h5, h6,
        by simp [ExpOracleProg.replaceOracle, execProgStep],
        fun _ _ => by simp [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep, hv]⟩
    | assign dst op =>
      intro hp regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 _
      simp only [ExpOracleProg.maxReg] at hp
      have hev := evalWordOp_congr op (fun r hr => hag r (by omega))
      have hwc := wordOpCost_congr op (fun r hr => hag r (by omega))
      simp only [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep, Bool.and_true, hev, hwc]
      refine ⟨fun r hr => by by_cases h : r = dst <;> simp [regUpdate, h, hag r hr],
        by rw [regUpdate_other _ (by omega), hx], by rw [regUpdate_other _ (by omega), ha'],
        by rw [regUpdate_other _ (by omega), hq'], ⟨v, by rw [regUpdate_other _ (by omega), hv]⟩,
        by rw [regUpdate_other _ (by omega), h4], by rw [regUpdate_other _ (by omega), h5],
        by rw [regUpdate_other _ (by omega), h6], Nat.le_mul_of_pos_right _ (by omega),
        fun _ _ => by rw [regUpdate_other _ (by omega), hv]⟩
    | query dst src =>
      intro hp regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 hQB
      simp only [ExpOracleProg.maxReg] at hp; simp only [execCostStep, execProgStep] at hQB
      have hsrc := hag src (by omega)
      have hh := hVerHandler dst src regs' q₀ rIdx v (by omega) (by omega) (by omega)
        (by rw [hsrc]; omega) hx ha' hq' hv h4 h5 h6
      rcases hh with ⟨hlo, h0, h1, h2, hv', h4', h5', h6', hc, hO⟩
      simp only [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep]; rw [hsrc] at hlo hO
      refine ⟨fun r hr => by rw [hlo r hr]; by_cases h : r = dst <;> simp [regUpdate, h, hag r hr],
        h0, h1, h2, hv', h4', h5', h6', ?_, hO⟩
      have hm : 1 * (Cstep + 1) ≤ ((regs src).length + 1) * (Cstep + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    | seq p1 p2 ih1 ih2 =>
      intro hp regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 hQB
      simp only [ExpOracleProg.maxReg] at hp; simp only [execCostStep, execProgStep] at hQB
      have hq1_le := execNextQStep_le_add_cost ansA p1 regs q₀
      simp only [execNextQStep, execCostStep] at hq1_le
      have h1 := ih1 (by omega) regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 (by simp [execCostStep]; omega)
      rcases h1 with ⟨h1lo, h10, h11, h12, ⟨v1, h13⟩, h14, h15, h16, h1c, h1O⟩
      have h2 := ih2 (by omega) (execProgStep ansA p1 regs q₀).1
        (execProgStep R (p1.replaceOracle (verifyHandler P_adv t_M jW wBound off)) regs' rIdx).1
        (execProgStep ansA p1 regs q₀).2.2
        (execProgStep R (p1.replaceOracle (verifyHandler P_adv t_M jW wBound off)) regs' rIdx).2.2
        v1 h1lo h10 h11 h12 h13 h14 h15 h16 (by simp [execCostStep]; omega)
      rcases h2 with ⟨h2lo, h20, h21, h22, hv2, h24, h25, h26, h2c, h2O⟩
      simp only [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep]
      refine ⟨h2lo, h20, h21, h22, hv2, h24, h25, h26, by rw [Nat.add_mul]; omega, fun O_base hR => ?_⟩
      have hv1_eq : v1 = (v && candVerifiedStep P_adv t_M jW wBound O_base a x p1 regs q₀) := by
        have := h1O O_base hR; rw [h13] at this; exact (List.cons.inj this).1
      rw [h2O O_base hR, hv1_eq, Bool.and_assoc]
    | ite c t f iht ihf =>
      intro hp regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 hQB
      simp only [ExpOracleProg.maxReg] at hp; have hc : regs' c = regs c := hag c (by omega)
      simp only [execCostStep, execProgStep] at hQB
      simp only [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep, hc]
      by_cases hb : wordToBool (regs c) = true
      · simp only [hb, ite_true] at hQB ⊢
        rcases iht (by omega) regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 (by simp [execCostStep]; omega)
          with ⟨hlo, h0, h1, h2, hv', h4', h5', h6', hc', hO⟩
        exact ⟨hlo, h0, h1, h2, hv', h4', h5', h6', by rw [Nat.add_mul]; omega, hO⟩
      · simp only [hb, Bool.false_eq_true, ite_false] at hQB ⊢
        rcases ihf (by omega) regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 (by simp [execCostStep]; omega)
          with ⟨hlo, h0, h1, h2, hv', h4', h5', h6', hc', hO⟩
        exact ⟨hlo, h0, h1, h2, hv', h4', h5', h6', by rw [Nat.add_mul]; omega, hO⟩
    | loop bReg body ih =>
      intro hp regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 hQB
      simp only [ExpOracleProg.maxReg] at hp; have hb : regs' bReg = regs bReg := hag bReg (by omega)
      simp only [execCostStep, execProgStep] at hQB
      simp only [ExpOracleProg.replaceOracle, execProgStep, candVerifiedStep, hb]
      suffices hl : ∀ k r r' q ri vb, (∀ i < off, r' i = r i) →
          r' off = x → r' (off + 1) = a → r' (off + 2) = natToBits q →
          r' (off + 3) = [vb] → r' (off + 4) = [false] → r' (off + 5) = [true] → r' (off + 6) = [] →
          q + (execLoop (execProgStep ansA body) k r q).2.1 ≤ B →
          let lSim := execLoop (execProgStep ansA body) k r q
          let lRep := execLoop (execProgStep R (body.replaceOracle (verifyHandler P_adv t_M jW wBound off))) k r' ri
          (∀ i < off, lRep.1 i = lSim.1 i) ∧
          lRep.1 off = x ∧ lRep.1 (off + 1) = a ∧ lRep.1 (off + 2) = natToBits lSim.2.2 ∧
          (∃ v' : Bool, lRep.1 (off + 3) = [v']) ∧
          lRep.1 (off + 4) = [false] ∧ lRep.1 (off + 5) = [true] ∧ lRep.1 (off + 6) = [] ∧
          lRep.2.1 ≤ lSim.2.1 * (Cstep + 1) ∧
          (∀ O_base : Word → Bool, (∀ q' u, R q' u = O_base u) →
            lRep.1 (off + 3) = [vb && candVerifiedLoop (candVerifiedStep P_adv t_M jW wBound O_base a x body)
              (execProgStep ansA body) k r q]) by
        rcases hl (bitsToNat (regs bReg)) regs regs' q₀ rIdx v hag hx ha' hq' hv h4 h5 h6 (by omega)
          with ⟨hlo, h0, h1, h2, hv', h4', h5', h6', hc', hO⟩
        refine ⟨hlo, h0, h1, h2, hv', h4', h5', h6', ?_, hO⟩
        have hbl : (regs bReg).length + 1 ≤ ((regs bReg).length + 1) * (Cstep + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hmul : ((execLoop (execProgStep ansA body) (bitsToNat (regs bReg)) regs q₀).2.1 +
            (regs bReg).length + 1) * (Cstep + 1) =
            (execLoop (execProgStep ansA body) (bitsToNat (regs bReg)) regs q₀).2.1 * (Cstep + 1) +
            ((regs bReg).length + 1) * (Cstep + 1) := by ring
        omega
      intro k; induction k with
      | zero =>
        intro r r' q ri vb hAg h0 h1 h2 h3 h4' h5' h6' _
        exact ⟨hAg, h0, h1, h2, ⟨vb, h3⟩, h4', h5', h6', by simp [execLoop],
          fun _ _ => by simp [execLoop, candVerifiedLoop, h3]⟩
      | succ k ihk =>
        intro r r' q ri vb hAg h0 h1 h2 h3 h4' h5' h6' hB'
        simp only [execLoop] at hB' ⊢
        have hq1_le := execNextQStep_le_add_cost ansA body r q
        simp only [execNextQStep, execCostStep] at hq1_le
        rcases ih (by omega) r r' q ri vb hAg h0 h1 h2 h3 h4' h5' h6' (by simp [execCostStep]; omega)
          with ⟨h1lo, h10, h11, h12, ⟨v1, h13⟩, h14, h15, h16, h1c, h1O⟩
        rcases ihk (execProgStep ansA body r q).1
          (execProgStep R (body.replaceOracle (verifyHandler P_adv t_M jW wBound off)) r' ri).1
          (execProgStep ansA body r q).2.2
          (execProgStep R (body.replaceOracle (verifyHandler P_adv t_M jW wBound off)) r' ri).2.2
          v1 h1lo h10 h11 h12 h13 h14 h15 h16 (by omega)
          with ⟨h2lo, h20, h21, h22, hv2, h24, h25, h26, h2c, h2O⟩
        refine ⟨h2lo, h20, h21, h22, hv2, h24, h25, h26, by rw [Nat.add_mul]; omega, fun O_base hR => ?_⟩
        have hv1_eq : v1 = (vb && candVerifiedStep P_adv t_M jW wBound O_base a x body r q) := by
          have := h1O O_base hR; rw [h13] at this; exact (List.cons.inj this).1
        simp only [candVerifiedLoop, h2O O_base hR, hv1_eq, Bool.and_assoc]
  set r0 : Regs := initRegsAdv x a
  set pInit : ExpOracleProg := seqList [
    .assign off (.copy 0), .assign (off + 1) (.copy 1), .assign (off + 2) (.const []),
    .assign (off + 3) (.const [true]), .assign (off + 4) (.const [false]),
    .assign (off + 5) (.const [true]), .assign (off + 6) (.const []),
    clearRegs 0 off, .assign 0 (.copy off)
  ]
  have hpInit :
      let rI := execProgStep R pInit r0 qi
      (∀ r < off, rI.1 r = initRegs x r) ∧
      rI.1 off = x ∧ rI.1 (off + 1) = a ∧ rI.1 (off + 2) = natToBits 0 ∧
      rI.1 (off + 3) = [true] ∧ rI.1 (off + 4) = [false] ∧ rI.1 (off + 5) = [true] ∧
      rI.1 (off + 6) = [] ∧ rI.2.2 = qi ∧ rI.2.1 ≤ off + 4 * x.length + 2 * a.length + 20 := by
    set u1 := regUpdate r0 off x; set u2 := regUpdate u1 (off + 1) a
    set u3 := regUpdate u2 (off + 2) []; set u4 := regUpdate u3 (off + 3) [true]
    set u5 := regUpdate u4 (off + 4) [false]; set u6 := regUpdate u5 (off + 5) [true]
    set u7 := regUpdate u6 (off + 6) []
    have hu1 : execProgStep R (.assign off (.copy 0)) r0 qi = (u1, 2 * x.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r0, initRegsAdv, u1]; omega
    have hu1_1 : u1 1 = a := by dsimp only [u1]; rw [regUpdate_other _ (by omega)]; simp [r0, initRegsAdv]
    have hu2 : execProgStep R (.assign (off + 1) (.copy 1)) u1 qi = (u2, 2 * a.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu1_1, u2]; omega
    have hu3 : execProgStep R (.assign (off + 2) (.const [])) u2 qi = (u3, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u3]
    have hu4 : execProgStep R (.assign (off + 3) (.const [true])) u3 qi = (u4, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u4]
    have hu5 : execProgStep R (.assign (off + 4) (.const [false])) u4 qi = (u5, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u5]
    have hu6 : execProgStep R (.assign (off + 5) (.const [true])) u5 qi = (u6, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u6]
    have hu7 : execProgStep R (.assign (off + 6) (.const [])) u6 qi = (u7, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u7]
    rcases execProgStep_clearRegs R 0 off u7 qi with ⟨_, hcmid, hchi, hccost, hcq⟩
    have hu7_off : u7 off = x := by
      dsimp only [u7, u6, u5, u4, u3, u2, u1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
    have hclr_off : (execProgStep R (clearRegs 0 off) u7 qi).1 off = x := by rw [hchi off (by omega), hu7_off]
    dsimp only [pInit]; simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ u1 _ qi (by rw [hu1]) (by rw [hu1]), hu1]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u2 _ qi (by rw [hu2]) (by rw [hu2]), hu2]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u3 _ qi (by rw [hu3]) (by rw [hu3]), hu3]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u4 _ qi (by rw [hu4]) (by rw [hu4]), hu4]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u5 _ qi (by rw [hu5]) (by rw [hu5]), hu5]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u6 _ qi (by rw [hu6]) (by rw [hu6]), hu6]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u7 _ qi (by rw [hu7]) (by rw [hu7]), hu7]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ (execProgStep R (clearRegs 0 off) u7 qi).1 _ qi rfl hcq]
    dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]; rw [hclr_off]
    refine ⟨fun r hr => by
        by_cases h0 : r = 0
        · subst h0; simp [regUpdate, initRegs]
        · rw [regUpdate_other _ h0]; simp only [initRegs, h0, ite_false]; simpa using hcmid r hr,
      by rw [regUpdate_other _ (by omega), hclr_off],
      by rw [regUpdate_other _ (by omega), hchi (off + 1) (by omega)]; dsimp only [u7, u6, u5, u4, u3, u2];
         rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
           regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
      by rw [regUpdate_other _ (by omega), hchi (off + 2) (by omega)]; dsimp only [u7, u6, u5, u4, u3];
         rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
           regUpdate_other _ (by omega), regUpdate_self]; simp [natToBits],
      by rw [regUpdate_other _ (by omega), hchi (off + 3) (by omega)]; dsimp only [u7, u6, u5, u4];
         rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
      by rw [regUpdate_other _ (by omega), hchi (off + 4) (by omega)]; dsimp only [u7, u6, u5];
         rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
      by rw [regUpdate_other _ (by omega), hchi (off + 5) (by omega)]; dsimp only [u7, u6];
         rw [regUpdate_other _ (by omega), regUpdate_self],
      by rw [regUpdate_other _ (by omega), hchi (off + 6) (by omega)]; exact regUpdate_self ..,
      rfl, by omega⟩
  rcases hpInit with ⟨hiLo, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hiQ, hiC⟩
  have hM := hMcost ansA x
  rcases hSim P_M (Nat.le_max_left _ _) (initRegs x) (execProgStep R pInit r0 qi).1 0 qi true
    hiLo hi0 hi1 hi2 hi3 hi4 hi5 hi6 (by simpa using hM)
    with ⟨_, _, _, _, ⟨vFin, hS3⟩, _, _, _, hSC, hSO⟩
  dsimp only
  unfold verifyCandidateProg
  rw [execProgStep_seq_parts _ _ _ _ (execProgStep R pInit r0 qi).1 _ qi rfl hiQ]; dsimp only
  rw [execProgStep_seq_parts _ _ _ _ _ _ _ rfl rfl]
  dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]
  rw [hS3]; dsimp only [List.length_singleton]
  refine ⟨⟨vFin, regUpdate_self ..⟩, ?_, fun O_base hR => ?_⟩
  · simp only [execCostStep] at hM
    have hmul : (execProgStep ansA P_M (initRegs x) 0).2.1 * (Cstep + 1) ≤ B * (Cstep + 1) :=
      Nat.mul_le_mul_right _ hM
    have hSC' : (execProgStep R (P_M.replaceOracle (verifyHandler P_adv t_M jW wBound off))
        (execProgStep R pInit r0 qi).1 qi).2.1 ≤ B * (Cstep + 1) := le_trans hSC hmul
    have hCstep1 : Cstep + 1 = W * (Cadv + 4 * W + 15) + Cadv + 12 * B + 10 * W + 65 := rfl
    rw [hCstep1] at hSC'
    dsimp only [off, B, W, Cadv, jW, pInit, r0] at hiC hSC' ⊢; omega
  · rw [regUpdate_self]; have := hSO O_base hR; rw [hS3] at this; simpa using this

end PNP.BH92
