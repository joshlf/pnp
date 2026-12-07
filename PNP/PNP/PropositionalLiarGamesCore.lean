/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BussPudlakFregeGameEquiv
import PNP.PoolResolutionCore

/-!
# Interactive Propositional Prover–Liar Games Core & Exact Game–Proof Duality

Formalizes the Buss–Pudlák (2001) and Krajíček–Pudlák (1995) Prover–Liar (Skeptic–Liar)
interactive propositional refutation framework parameterized by query class `QueryClass`,
together with exact game–tree and game–DAG dualities across Resolution, Bounded-Depth Frege,
and unrestricted Frege systems.

## Main Components

1. **Parameterized Query Classes & `PropositionalGame` (`Section 1`):**
   - `QueryClass`: restricts Skeptic's queries to literals (`literals n`), clauses (`clauses n`),
     bounded-width `k`-clauses (`kClauses n k`), constant-depth size-bounded formulas
     (`boundedDepth d S`), or arbitrary De Morgan formulas (`unrestricted`).
   - `PropositionalGame`, `SkepticStrategy`, `LiarSurvivesIn`, and constructive finite-horizon
     two-player determinacy (`propositionalGame_determined_literals`,
     `propositionalGame_determined_kClauses`, `propositionalGame_determined_boundedDepth`).

2. **Exact Resolution Game–Tree & Minimal-Record DAG Duality (`Section 2`):**
   - `CNFQueryTree` and `CNFLiarSurvives`: the Pudlák–Buss clause-falsification literal-query
     game on any `CNF n`, proving the zero-overhead equivalence
     `skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r` between `r`-round Skeptic strategies,
     depth-`≤ r` `DPLLRefutation`s, and depth-`≤ r` `TreeResProof`s, together with bidirectional
     embeddings into `ProverTree` (`dpll_to_proverTree_kClauses` and `depthZero_proverTree_to_dpll`).
   - `DAGLiarStrategy`: minimal-record clause-indexed decision DAGs capturing merged history states,
     proving an exact size-preserving equivalence `dagLiarStrategy_equiv_dagRes` with general
     `DAGResProof` and linear embeddings from `SearchROBP`, `RegularResProof`, and `PoolResProof`.

3. **Bounded-Depth `AC⁰_d` Game Duality & `O(log S)` Extraction (`Section 3`):**
   - Exact correspondence between `QueryClass.boundedDepth d S` `ProverTree` strategies of
     `rounds ≤ r` and bounded-depth tree-like sequent proofs `TreeLK0` / `AC0FregeRefutation` of
     depth `O(r)` and size `≤ 7 * 2 ^ r * (maxQuerySize + 1)`
     (`proverTree_to_treeAC0Frege`, `treeAC0Frege_to_proverTree`, `skeptic_wins_boundedDepth_iff_treeAC0Frege`).
   - Logarithmic binary-search extraction `binary_search_proof_to_log_round_game` compiling `S`-size
     `TreeFrege`, `AC⁰_d-Frege`, and unrestricted Gentzen `PK` refutations into `O(log S)`-round
     Skeptic winning strategies, bundled in `skeptic_wins_in_r_rounds_iff_treeProof_depth_le_r`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PropositionalLiarGames

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.PoolResolution
open PNP.ExtendedAndSubstitutionFrege
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.BussPudlakLiarGame

/-! ## Section 1: Parameterized Query Classes, `PropositionalGame`, & Determinacy -/

/-- Query classes restricting the propositional formulas Skeptic may pose to Liar. -/
inductive QueryClass where
  | literals (n : Nat)
  | clauses (n : Nat)
  | kClauses (n k : Nat)
  | boundedDepth (d S : Nat)
  | unrestricted
  deriving DecidableEq, Repr

/-- Membership predicate `QueryClass.Allowed Q θ` specifying when `θ : Form` is legal under `Q`. -/
def QueryClass.Allowed : QueryClass → Form → Prop
  | .literals n, θ => ∃ l : Lit n, θ = litToForm l
  | .clauses n, θ => ∃ c : Clause n, θ = clauseToForm c
  | .kClauses n k, θ => ∃ c : Clause n, c.length ≤ k ∧ θ = clauseToForm c
  | .boundedDepth d S, θ => DepthBoundedQuery d S θ
  | .unrestricted, _ => True

/-- Predicate ordering on `QueryClass`: every query permitted by `Q₁` is permitted by `Q₂`. -/
def QueryClass.SubClass (Q₁ Q₂ : QueryClass) : Prop :=
  ∀ θ : Form, Q₁.Allowed θ → Q₂.Allowed θ

/-- Monotonicity of `ProverTree.AllQueries` under `QueryClass.SubClass`. -/
theorem allQueries_mono {Q₁ Q₂ : QueryClass} (hsub : Q₁.SubClass Q₂) :
    ∀ (T : ProverTree), T.AllQueries Q₁.Allowed → T.AllQueries Q₂.Allowed
  | .leaf, _ => trivial
  | .query θ t₀ t₁, ⟨hθ, h₀, h₁⟩ => ⟨hsub θ hθ, allQueries_mono hsub t₀ h₀, allQueries_mono hsub t₁ h₁⟩

/-- `clauseToForm [l]` equals `litToForm l`. -/
theorem clauseToForm_singleton {n : Nat} (l : Lit n) :
    clauseToForm [l] = litToForm l := by
  simp only [clauseToForm, List.map_cons, List.map_nil]
  rw [balancedOr.eq_def]

/-- Every literal query over `n` variables is a `1`-clause query. -/
theorem QueryClass.literals_sub_kClauses (n : Nat) {k : Nat} (hk : 1 ≤ k) :
    (QueryClass.literals n).SubClass (QueryClass.kClauses n k) := by
  rintro θ ⟨l, rfl⟩
  exact ⟨[l], hk, (clauseToForm_singleton l).symm⟩

/-- Every `k`-clause query is an arbitrary clause query. -/
theorem QueryClass.kClauses_sub_clauses (n k : Nat) :
    (QueryClass.kClauses n k).SubClass (QueryClass.clauses n) := by
  rintro θ ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

/-- Every literal query over `n` variables is a clause query. -/
theorem QueryClass.literals_sub_clauses (n : Nat) :
    (QueryClass.literals n).SubClass (QueryClass.clauses n) :=
  fun θ h => QueryClass.kClauses_sub_clauses n 1 θ (QueryClass.literals_sub_kClauses n (Nat.le_refl 1) θ h)

/-- Every literal query has alternation depth `0` and AST size `≤ 2`. -/
theorem QueryClass.literals_sub_boundedDepth (n : Nat) :
    (QueryClass.literals n).SubClass (QueryClass.boundedDepth 0 2) := by
  rintro θ ⟨l, rfl⟩
  exact ⟨by simp [altDepth_litToForm], size_litToForm_le l⟩

/-- Every `k`-clause query has alternation depth `≤ 1` and AST size `≤ 3 * k + 1`. -/
theorem QueryClass.kClauses_sub_boundedDepth (n k : Nat) :
    (QueryClass.kClauses n k).SubClass (QueryClass.boundedDepth 1 (3 * k + 1)) := by
  rintro θ ⟨c, hc, rfl⟩
  exact ⟨altDepth_clauseToForm_le c, Nat.le_trans (size_clauseToForm_le c) (by omega)⟩

/-- Monotonicity of `QueryClass.boundedDepth` in both depth and formula size. -/
theorem QueryClass.boundedDepth_sub_of_le {d₁ d₂ S₁ S₂ : Nat} (hd : d₁ ≤ d₂) (hs : S₁ ≤ S₂) :
    (QueryClass.boundedDepth d₁ S₁).SubClass (QueryClass.boundedDepth d₂ S₂) := by
  rintro θ ⟨hθd, hθs⟩
  exact ⟨Nat.le_trans hθd hd, Nat.le_trans hθs hs⟩

/-- Every `QueryClass` is a subclass of `QueryClass.unrestricted`. -/
theorem QueryClass.sub_unrestricted (Q : QueryClass) : Q.SubClass QueryClass.unrestricted :=
  fun _ _ => trivial

/-- Parameterized Buss–Pudlák Propositional Prover–Liar game on hypotheses `hyps`, query class
`queryClass`, and round budget `rounds`. -/
structure PropositionalGame where
  hyps : List Form
  queryClass : QueryClass
  rounds : Nat

/-- Construct a `PropositionalGame` from a single formula `φ`. -/
def PropositionalGame.ofFormula (φ : Form) (Q : QueryClass) (r : Nat) : PropositionalGame :=
  ⟨[φ], Q, r⟩

/-- Construct a `PropositionalGame` from a `CNF n`, matching `cnfInitState cnf`. -/
def PropositionalGame.ofCNF {n : Nat} (cnf : CNF n) (Q : QueryClass) (r : Nat) : PropositionalGame :=
  ⟨cnf.map clauseToForm, Q, r⟩

/-- Initial `LiarState` for a `PropositionalGame` matches `cnfInitState` on `ofCNF`. -/
theorem PropositionalGame.initState_ofCNF {n : Nat} (cnf : CNF n) (Q : QueryClass) (r : Nat) :
    initState (PropositionalGame.ofCNF cnf Q r).hyps = cnfInitState cnf := rfl

/-- Explicit `Type`-valued winning Skeptic strategy in `QueryClass` `Q` within `r` rounds from `τ`. -/
structure SkepticStrategy (Q : QueryClass) (r : Nat) (τ : LiarState) where
  tree : ProverTree
  rounds_le : tree.rounds ≤ r
  queries_ok : tree.AllQueries Q.Allowed
  wins : tree.WinsFrom τ

/-- Weakening a `SkepticStrategy` along `QueryClass.SubClass` and round monotonicity. -/
def SkepticStrategy.widen {Q₁ Q₂ : QueryClass} {r₁ r₂ : Nat} {τ : LiarState}
    (hQ : Q₁.SubClass Q₂) (hr : r₁ ≤ r₂) (S : SkepticStrategy Q₁ r₁ τ) :
    SkepticStrategy Q₂ r₂ τ where
  tree := S.tree
  rounds_le := Nat.le_trans S.rounds_le hr
  queries_ok := allQueries_mono hQ S.tree S.queries_ok
  wins := S.wins

/-- `PropositionalGame` Skeptic winning predicate from an arbitrary `LiarState` `τ`. -/
def SkepticWinsFrom (Q : QueryClass) (r : Nat) (τ : LiarState) : Prop :=
  ∃ T : ProverTree, T.rounds ≤ r ∧ T.AllQueries Q.Allowed ∧ T.WinsFrom τ

/-- `G.SkepticWins` holds iff Skeptic has an `r`-round winning strategy from `initState G.hyps`. -/
def PropositionalGame.SkepticWins (G : PropositionalGame) : Prop :=
  SkepticWinsFrom G.queryClass G.rounds (initState G.hyps)

/-- `SkepticWinsFrom` is equivalent to `Nonempty (SkepticStrategy Q r τ)`. -/
theorem skepticWinsFrom_iff_nonempty (Q : QueryClass) (r : Nat) (τ : LiarState) :
    SkepticWinsFrom Q r τ ↔ Nonempty (SkepticStrategy Q r τ) :=
  ⟨fun ⟨T, hr, hq, hw⟩ => ⟨⟨T, hr, hq, hw⟩⟩, fun ⟨S⟩ => ⟨S.tree, S.rounds_le, S.queries_ok, S.wins⟩⟩

/-- Liar survival predicate for `r` rounds against all queries allowed by `Q` starting from `τ`. -/
def LiarSurvivesIn (Q : QueryClass) : Nat → LiarState → Prop
  | 0, τ => ¬IsImmediateLie τ
  | r + 1, τ => ¬IsImmediateLie τ ∧
      ∀ θ : Form, Q.Allowed θ →
        LiarSurvivesIn Q r ((θ, false) :: τ) ∨ LiarSurvivesIn Q r ((θ, true) :: τ)

/-- Antitonicity of `LiarSurvivesIn` under `QueryClass.SubClass`: survival against a larger
query class implies survival against every subclass. -/
theorem liarSurvivesIn_mono {Q₁ Q₂ : QueryClass} (hsub : Q₁.SubClass Q₂) :
    ∀ {r : Nat} {τ : LiarState}, LiarSurvivesIn Q₂ r τ → LiarSurvivesIn Q₁ r τ
  | 0, _, h => h
  | _ + 1, _, ⟨hnl, hstep⟩ =>
      ⟨hnl, fun θ hθ => (hstep θ (hsub θ hθ)).elim
        (fun h₀ => Or.inl (liarSurvivesIn_mono hsub h₀))
        (fun h₁ => Or.inr (liarSurvivesIn_mono hsub h₁))⟩

/-- Mutual exclusion: if Skeptic wins from `τ` in `r` rounds under `Q`, Liar cannot survive `r` rounds. -/
theorem skepticWinsFrom_not_liarSurvivesIn {Q : QueryClass} {r : Nat} {τ : LiarState}
    (hw : SkepticWinsFrom Q r τ) : ¬LiarSurvivesIn Q r τ := by
  obtain ⟨T, hr, hq, hwin⟩ := hw
  induction T generalizing r τ with
  | leaf =>
      cases r with
      | zero => exact fun hnl => hnl hwin
      | succ _ => exact fun ⟨hnl, _⟩ => hnl hwin
  | query θ t₀ t₁ ih₀ ih₁ =>
      cases r with
      | zero => simp only [ProverTree.rounds] at hr; omega
      | succ r' =>
          rintro ⟨_, hstep⟩
          simp only [ProverTree.rounds] at hr
          rcases hstep θ hq.1 with h₀ | h₁
          · exact ih₀ (by omega) hq.2.1 hwin.1 h₀
          · exact ih₁ (by omega) hq.2.2 hwin.2 h₁

/-- Equivalence between `SkepticWinsFrom (.boundedDepth d S)` and `ProverWinsDepthBounded d S`. -/
theorem skepticWinsFrom_boundedDepth_iff (d S r : Nat) (τ : LiarState) :
    SkepticWinsFrom (.boundedDepth d S) r τ ↔ ProverWinsDepthBounded d S r τ := Iff.rfl

/-- Equivalence between `LiarSurvivesIn (.boundedDepth d S)` and `LiarSurvivesDepthBounded d S`. -/
theorem liarSurvivesIn_boundedDepth_iff (d S : Nat) :
    ∀ (r : Nat) (τ : LiarState),
      LiarSurvivesIn (.boundedDepth d S) r τ ↔ LiarSurvivesDepthBounded d S r τ
  | 0, _ => Iff.rfl
  | r + 1, τ => by
      simp only [LiarSurvivesIn, LiarSurvivesDepthBounded, QueryClass.Allowed]
      exact and_congr_right fun _ => forall₂_congr fun θ _ =>
        or_congr (liarSurvivesIn_boundedDepth_iff d S r _) (liarSurvivesIn_boundedDepth_iff d S r _)

/-- Equivalence between `SkepticWinsFrom .unrestricted` and `ProverWinsIn`. -/
theorem skepticWinsFrom_unrestricted_iff (r : Nat) (τ : LiarState) :
    SkepticWinsFrom .unrestricted r τ ↔ ProverWinsIn r τ := by
  constructor
  · rintro ⟨T, hr, _, hw⟩
    exact (proverWinsIn_iff_exists_tree r τ).mpr ⟨T, hr, hw⟩
  · intro hw
    obtain ⟨T, hr, hwin⟩ := (proverWinsIn_iff_exists_tree r τ).mp hw
    have hall : ∀ U : ProverTree, U.AllQueries QueryClass.unrestricted.Allowed := fun U => by
      induction U with
      | leaf => trivial
      | query _ _ _ ih₀ ih₁ => exact ⟨trivial, ih₀, ih₁⟩
    exact ⟨T, hr, hall T, hwin⟩

private theorem proverTree_not_winsFrom_of_consistent :
    ∀ (T : ProverTree) (α : Nat → Bool) (τ : LiarState),
      (∀ ψ b, (ψ, b) ∈ τ → ψ.eval α = b) → ¬T.WinsFrom τ
  | .leaf, α, τ, hc, hw => isImmediateLie_not_consistent hw hc
  | .query θ t₀ t₁, α, τ, hc, hw => by
      cases hθ : θ.eval α with
      | false =>
          refine proverTree_not_winsFrom_of_consistent t₀ α ((θ, false) :: τ) ?_ hw.1
          intro ψ b hp
          rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hm
          · exact hθ
          · exact hc ψ b hm
      | true =>
          refine proverTree_not_winsFrom_of_consistent t₁ α ((θ, true) :: τ) ?_ hw.2
          intro ψ b hp
          rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hm
          · exact hθ
          · exact hc ψ b hm

/-- If Skeptic wins `PropositionalGame.ofFormula φ Q r`, then `φ` is unsatisfiable. -/
theorem skepticWins_ofFormula_implies_unsat (φ : Form) (Q : QueryClass) (r : Nat)
    (hw : (PropositionalGame.ofFormula φ Q r).SkepticWins) : φ.Unsatisfiable := by
  obtain ⟨T, _, _, hwin⟩ := hw
  intro α
  cases hv : φ.eval α with
  | false => rfl
  | true =>
      exfalso
      exact proverTree_not_winsFrom_of_consistent T α (initState [φ])
        (fun ψ b hm => by
          simp only [initState, List.map_cons, List.map_nil, List.mem_singleton] at hm
          rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
          exact hv) hwin

/-- If Skeptic wins `PropositionalGame.ofCNF cnf Q r`, then `cnf` is unsatisfiable. -/
theorem skepticWins_ofCNF_implies_unsat {n : Nat} (cnf : CNF n) (Q : QueryClass) (r : Nat)
    (hw : (PropositionalGame.ofCNF cnf Q r).SkepticWins) : CNF.Unsatisfiable cnf := by
  obtain ⟨T, _, _, hwin⟩ := hw
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      exfalso
      let α : Nat → Bool := fun k => if hk : k < n then a ⟨k, hk⟩ else false
      have heq : (fun i : Fin n => α i.val) = a := by
        funext i; simp only [α, i.isLt, ↓reduceDIte]
      exact proverTree_not_winsFrom_of_consistent T α (cnfInitState cnf)
        (fun ψ b hm => by
          simp only [cnfInitState, initState, List.mem_map] at hm
          obtain ⟨_, ⟨c, hc, rfl⟩, rfl, rfl⟩ := hm
          rw [eval_clauseToForm, heq]
          exact (CNF.eval_eq_true_iff cnf a).mp ha c hc) hwin

/-- Constructive finite list of all literals over `Fin n`. -/
def allLits (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap (fun v => [⟨v, true⟩, ⟨v, false⟩])

/-- Every `l : Lit n` appears in `allLits n`. -/
theorem mem_allLits {n : Nat} (l : Lit n) : l ∈ allLits n := by
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp only [allLits, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
  · exact ⟨v, Or.inr rfl⟩
  · exact ⟨v, Or.inl rfl⟩

/-- Constructive finite list of all `Lit n` query formulas `allLiteralForms n`. -/
def allLiteralForms (n : Nat) : List Form :=
  (allLits n).map litToForm

/-- Membership in `allLiteralForms n` characterizes `(QueryClass.literals n).Allowed`. -/
theorem mem_allLiteralForms_iff (n : Nat) (θ : Form) :
    θ ∈ allLiteralForms n ↔ (QueryClass.literals n).Allowed θ := by
  simp only [allLiteralForms, List.mem_map, QueryClass.Allowed]
  constructor
  · rintro ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, mem_allLits l, rfl⟩

private theorem strategyAllowedToSkeptic {Q : QueryClass} (Qs : List Form)
    (hQ : ∀ θ ∈ Qs, Q.Allowed θ) :
    ∀ {r : Nat} {τ : LiarState}, ProverStrategyAllowed Qs r τ →
      ∃ T : ProverTree, T.rounds ≤ r ∧ T.AllQueries Q.Allowed ∧ T.WinsFrom τ
  | _, _, .immediate hlie => ⟨.leaf, Nat.zero_le _, trivial, hlie⟩
  | _, _, .query θ hθ s₀ s₁ =>
      let ⟨t₀, hr₀, hq₀, hw₀⟩ := strategyAllowedToSkeptic Qs hQ s₀
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := strategyAllowedToSkeptic Qs hQ s₁
      ⟨.query θ t₀ t₁, by dsimp only [ProverTree.rounds]; omega,
        ⟨hQ θ hθ, hq₀, hq₁⟩, ⟨hw₀, hw₁⟩⟩

private def treeToStrategyAllowed' {Q : QueryClass} (Qs : List Form)
    (hQ : ∀ θ, Q.Allowed θ → θ ∈ Qs) :
    ∀ (T : ProverTree) {r : Nat} {τ : LiarState},
      T.rounds ≤ r → T.AllQueries Q.Allowed → T.WinsFrom τ → ProverStrategyAllowed Qs r τ
  | .leaf, _, _, _, _, hwin => .immediate hwin
  | .query _ _ _, 0, _, hr, _, _ => by dsimp only [ProverTree.rounds] at hr; omega
  | .query θ t₀ t₁, r + 1, _, hr, ⟨hθ, hq₀, hq₁⟩, ⟨hw₀, hw₁⟩ =>
      .query θ (hQ θ hθ)
        (treeToStrategyAllowed' Qs hQ t₀ (by dsimp only [ProverTree.rounds] at hr; omega) hq₀ hw₀)
        (treeToStrategyAllowed' Qs hQ t₁ (by dsimp only [ProverTree.rounds] at hr; omega) hq₁ hw₁)

private theorem liarSurvivesAllowed_iff_liarSurvivesIn {Q : QueryClass} (Qs : List Form)
    (hQ : ∀ θ, θ ∈ Qs ↔ Q.Allowed θ) :
    ∀ (r : Nat) (τ : LiarState), LiarSurvivesAllowed Qs r τ ↔ LiarSurvivesIn Q r τ
  | 0, _ => Iff.rfl
  | r + 1, τ => by
      simp only [LiarSurvivesAllowed, LiarSurvivesIn]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h θ hθ
        rcases h θ ((hQ θ).mpr hθ) with h₀ | h₁
        · exact Or.inl ((liarSurvivesAllowed_iff_liarSurvivesIn Qs hQ r _).mp h₀)
        · exact Or.inr ((liarSurvivesAllowed_iff_liarSurvivesIn Qs hQ r _).mp h₁)
      · intro h θ hθ
        rcases h θ ((hQ θ).mp hθ) with h₀ | h₁
        · exact Or.inl ((liarSurvivesAllowed_iff_liarSurvivesIn Qs hQ r _).mpr h₀)
        · exact Or.inr ((liarSurvivesAllowed_iff_liarSurvivesIn Qs hQ r _).mpr h₁)

/-- Constructive finite determinacy when `Q.Allowed` matches membership in a finite list `Qs`. -/
theorem skepticWinsFrom_iff_not_liarSurvivesIn_of_enum {Q : QueryClass} (Qs : List Form)
    (hQ : ∀ θ, θ ∈ Qs ↔ Q.Allowed θ) (r : Nat) (τ : LiarState) :
    SkepticWinsFrom Q r τ ↔ ¬LiarSurvivesIn Q r τ := by
  have h1 : SkepticWinsFrom Q r τ ↔ ProverWinsInAllowed Qs r τ := by
    constructor
    · rintro ⟨T, hr, hq, hw⟩
      exact ⟨treeToStrategyAllowed' Qs (fun θ h => (hQ θ).mpr h) T hr hq hw⟩
    · rintro ⟨S⟩
      exact strategyAllowedToSkeptic Qs (fun θ h => (hQ θ).mp h) S
  rw [h1, proverWinsInAllowed_iff_not_liarSurvivesAllowed,
    liarSurvivesAllowed_iff_liarSurvivesIn Qs hQ]

/-- **Constructive Determinacy for Literal Queries (`[propext, Quot.sound]`):**
Over any `LiarState`, Skeptic wins the `r`-round literal-query game iff Liar does not survive. -/
theorem propositionalGame_determined_literals (n r : Nat) (τ : LiarState) :
    SkepticWinsFrom (.literals n) r τ ↔ ¬LiarSurvivesIn (.literals n) r τ :=
  skepticWinsFrom_iff_not_liarSurvivesIn_of_enum (allLiteralForms n)
    (mem_allLiteralForms_iff n) r τ

/-- Constructive finite list of all `Clause n` of length `≤ k`. -/
def allBoundedClauses (n : Nat) : Nat → List (Clause n)
  | 0 => [[]]
  | k + 1 =>
      let prev := allBoundedClauses n k
      prev ++ (allLits n).flatMap (fun l => prev.map (fun c => l :: c))

/-- Every clause `c : Clause n` with `c.length ≤ k` appears in `allBoundedClauses n k`. -/
theorem mem_allBoundedClauses {n : Nat} :
    ∀ {k : Nat} (c : Clause n), c.length ≤ k → c ∈ allBoundedClauses n k
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, hc => by dsimp only [List.length_cons] at hc; omega
  | k + 1, [], _ => by
      dsimp only [allBoundedClauses]
      exact List.mem_append_left _ (mem_allBoundedClauses [] (Nat.zero_le k))
  | k + 1, l :: cs, hc => by
      dsimp only [allBoundedClauses]
      refine List.mem_append_right _ ?_
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨l, mem_allLits l, cs, mem_allBoundedClauses cs (by dsimp only [List.length_cons] at hc; omega), rfl⟩

/-- Every clause `c ∈ allBoundedClauses n k` satisfies `c.length ≤ k`. -/
theorem length_le_of_mem_allBoundedClauses {n : Nat} :
    ∀ {k : Nat} {c : Clause n}, c ∈ allBoundedClauses n k → c.length ≤ k
  | 0, _, hc => by
      rcases List.mem_singleton.mp hc with rfl
      exact Nat.le_refl 0
  | k + 1, c, hc => by
      dsimp only [allBoundedClauses] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact Nat.le_trans (length_le_of_mem_allBoundedClauses h1) (Nat.le_succ k)
      · simp only [List.mem_flatMap, List.mem_map] at h2
        obtain ⟨l, _, c₀, hc₀, rfl⟩ := h2
        have hl := length_le_of_mem_allBoundedClauses hc₀
        dsimp only [List.length_cons]; omega

/-- Constructive finite list of all `k`-clause query formulas `allKClauseForms n k`. -/
def allKClauseForms (n k : Nat) : List Form :=
  (allBoundedClauses n k).map clauseToForm

/-- Membership in `allKClauseForms n k` characterizes `(QueryClass.kClauses n k).Allowed`. -/
theorem mem_allKClauseForms_iff (n k : Nat) (θ : Form) :
    θ ∈ allKClauseForms n k ↔ (QueryClass.kClauses n k).Allowed θ := by
  simp only [allKClauseForms, List.mem_map, QueryClass.Allowed]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, length_le_of_mem_allBoundedClauses hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, mem_allBoundedClauses c hc, rfl⟩

/-- **Constructive Determinacy for `k`-Clause Queries (`[propext, Quot.sound]`):**
Over any `LiarState`, Skeptic wins the `r`-round `k`-clause game iff Liar does not survive. -/
theorem propositionalGame_determined_kClauses (n k r : Nat) (τ : LiarState) :
    SkepticWinsFrom (.kClauses n k) r τ ↔ ¬LiarSurvivesIn (.kClauses n k) r τ :=
  skepticWinsFrom_iff_not_liarSurvivesIn_of_enum (allKClauseForms n k)
    (mem_allKClauseForms_iff n k) r τ

/-- **Constructive Determinacy for Bounded-Depth Queries (`[propext, Quot.sound]`):**
When `varsBoundedState N τ = true`, Skeptic wins `QueryClass.boundedDepth d S` in `r` rounds iff
Liar does not survive `r` rounds. -/
theorem propositionalGame_determined_boundedDepth {N d S r : Nat} {τ : LiarState}
    (hτ : varsBoundedState N τ = true) :
    SkepticWinsFrom (.boundedDepth d S) r τ ↔ ¬LiarSurvivesIn (.boundedDepth d S) r τ := by
  rw [skepticWinsFrom_boundedDepth_iff, liarSurvivesIn_boundedDepth_iff]
  exact proverWinsDepthBounded_iff_not_liarSurvivesDepthBounded hτ

/-! ## Section 2: Exact Resolution Game–Tree & Minimal-Record DAG Duality -/

/-- Exact tree height (`depth`) of a `TreeResTree n` (`0` on leaves). -/
def treeResDepth {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => 1 + max (treeResDepth l) (treeResDepth r)

/-- Exact decision-tree height (`depth`) of a `DPLLTree n` (`0` on leaves). -/
def dpllDepth {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 0
  | .branch _ l r => 1 + max (dpllDepth l) (dpllDepth r)

/-- `treeResToDPLL` never increases proof depth. -/
theorem treeResToDPLL_depth_le {n : Nat} (t : TreeResTree n) (ρ : PartialAssign n) :
    dpllDepth (treeResToDPLL t ρ) ≤ treeResDepth t := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 0
  | resolve v _ l r ihL ihR =>
      dsimp only [treeResToDPLL, treeResDepth]
      cases ρ v with
      | none =>
          dsimp only [dpllDepth]
          have hl := ihL (assignSet ρ v false)
          have hr := ihR (assignSet ρ v true)
          omega
      | some b =>
          cases b
          · exact Nat.le_trans (ihL ρ) (by omega)
          · exact Nat.le_trans (ihR ρ) (by omega)

/-- `dpllToTreeRes` never increases proof depth. -/
theorem dpllToTreeRes_depth_le {n : Nat} (d : DPLLTree n) (ρ : PartialAssign n) :
    treeResDepth (dpllToTreeRes d ρ) ≤ dpllDepth d := by
  induction d generalizing ρ with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
      dsimp only [dpllToTreeRes, dpllDepth]
      split_ifs
      · exact Nat.le_trans (ihL _) (by omega)
      · exact Nat.le_trans (ihR _) (by omega)
      · dsimp only [treeResDepth]
        have hl := ihL (assignSet ρ v false)
        have hr := ihR (assignSet ρ v true)
        omega

/-- Exact depth equivalence between `TreeResProof cnf` and `DPLLRefutation cnf`. -/
theorem treeRes_depth_le_iff_dpll_depth_le {n : Nat} (cnf : CNF n) (r : Nat) :
    (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ r) ↔
    (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.toDPLL, Nat.le_trans (treeResToDPLL_depth_le p.tree (emptyAssign n)) hp⟩
  · rintro ⟨d, hd⟩
    exact ⟨d.toTreeRes, Nat.le_trans (dpllToTreeRes_depth_le d.tree (emptyAssign n)) hd⟩

/-- Explicit Skeptic decision tree in the Pudlák–Buss clause-falsification literal-query game:
`.stop c` exhibits a falsified clause `c ∈ cnf`; `.askLit l onFalse onTrue` queries literal `l`
and branches on whether Liar claims `l` is `false` or `true`. -/
inductive CNFQueryTree (n : Nat) where
  | stop (c : Clause n)
  | askLit (l : Lit n) (onFalse onTrue : CNFQueryTree n)
  deriving DecidableEq, Repr

/-- Number of query rounds (height) of a `CNFQueryTree`. -/
def CNFQueryTree.rounds {n : Nat} : CNFQueryTree n → Nat
  | .stop _ => 0
  | .askLit _ t₀ t₁ => 1 + max t₀.rounds t₁.rounds

/-- Number of leaves of a `CNFQueryTree`. -/
def CNFQueryTree.leaves {n : Nat} : CNFQueryTree n → Nat
  | .stop _ => 1
  | .askLit _ t₀ t₁ => t₀.leaves + t₁.leaves

/-- Semantic winning condition for `CNFQueryTree` starting from partial assignment `ρ`:
every branch ends at a falsified `c ∈ cnf` (with immediate win if Liar contradicts `ρ`). -/
def CNFQueryTree.WinsFrom {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : CNFQueryTree n → Prop
  | .stop c => c ∈ cnf ∧ c.falsifiedBy ρ = true
  | .askLit l t₀ t₁ =>
      match ρ l.var with
      | none =>
          t₀.WinsFrom cnf (assignSet ρ l.var (!l.sign)) ∧
          t₁.WinsFrom cnf (assignSet ρ l.var l.sign)
      | some b =>
          if b == l.sign then t₁.WinsFrom cnf ρ else t₀.WinsFrom cnf ρ

/-- Decidable Boolean check for `CNFQueryTree.WinsFrom`. -/
def CNFQueryTree.winsFromBool {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : CNFQueryTree n → Bool
  | .stop c => decide (c ∈ cnf) && c.falsifiedBy ρ
  | .askLit l t₀ t₁ =>
      match ρ l.var with
      | none => t₀.winsFromBool cnf (assignSet ρ l.var (!l.sign)) &&
          t₁.winsFromBool cnf (assignSet ρ l.var l.sign)
      | some b => if b == l.sign then t₁.winsFromBool cnf ρ else t₀.winsFromBool cnf ρ

/-- Equivalence between `CNFQueryTree.winsFromBool = true` and `CNFQueryTree.WinsFrom`. -/
theorem CNFQueryTree.winsFromBool_eq_true_iff {n : Nat} (cnf : CNF n) :
    ∀ (t : CNFQueryTree n) (ρ : PartialAssign n),
      t.winsFromBool cnf ρ = true ↔ t.WinsFrom cnf ρ
  | .stop c, ρ => by simp [CNFQueryTree.winsFromBool, CNFQueryTree.WinsFrom]
  | .askLit l t₀ t₁, ρ => by
      dsimp only [CNFQueryTree.winsFromBool, CNFQueryTree.WinsFrom]
      cases hρ : ρ l.var with
      | none =>
          simp only [Bool.and_eq_true, winsFromBool_eq_true_iff]
      | some b =>
          cases hbs : (b == l.sign) <;>
            simp only [hbs, ↓reduceIte, Bool.false_eq_true, winsFromBool_eq_true_iff]

/-- Compile any `CNFQueryTree` winning from `ρ` into a valid `DPLLTree` under `ρ` with
`depth ≤ t.rounds` and `leaves ≤ t.leaves`. -/
def cnfQueryTreeToDPLL {n : Nat} (cnf : CNF n) :
    CNFQueryTree n → PartialAssign n → DPLLTree n
  | .stop c, _ => .falsified c
  | .askLit l t₀ t₁, ρ =>
      match ρ l.var with
      | none =>
          if l.sign then
            .branch l.var (cnfQueryTreeToDPLL cnf t₀ (assignSet ρ l.var false))
              (cnfQueryTreeToDPLL cnf t₁ (assignSet ρ l.var true))
          else
            .branch l.var (cnfQueryTreeToDPLL cnf t₁ (assignSet ρ l.var false))
              (cnfQueryTreeToDPLL cnf t₀ (assignSet ρ l.var true))
      | some b =>
          if b == l.sign then cnfQueryTreeToDPLL cnf t₁ ρ else cnfQueryTreeToDPLL cnf t₀ ρ

/-- Depth and leaf preservation for `cnfQueryTreeToDPLL`. -/
theorem cnfQueryTreeToDPLL_bounds {n : Nat} (cnf : CNF n) :
    ∀ (t : CNFQueryTree n) (ρ : PartialAssign n),
      t.WinsFrom cnf ρ →
      (cnfQueryTreeToDPLL cnf t ρ).isValid cnf ρ = true ∧
      dpllDepth (cnfQueryTreeToDPLL cnf t ρ) ≤ t.rounds ∧
      (cnfQueryTreeToDPLL cnf t ρ).leaves ≤ t.leaves
  | .stop c, ρ, hw => by
      refine ⟨?_, Nat.le_refl 0, Nat.le_refl 1⟩
      simp [cnfQueryTreeToDPLL, DPLLTree.isValid, hw.1, hw.2]
  | .askLit l t₀ t₁, ρ, hw => by
      dsimp only [CNFQueryTree.WinsFrom] at hw
      dsimp only [cnfQueryTreeToDPLL, CNFQueryTree.rounds, CNFQueryTree.leaves]
      cases hρ : ρ l.var with
      | none =>
          rw [hρ] at hw
          cases hs : l.sign
          · simp only [hs, Bool.not_false] at hw
            have ih₀ := cnfQueryTreeToDPLL_bounds cnf t₀ (assignSet ρ l.var true) hw.1
            have ih₁ := cnfQueryTreeToDPLL_bounds cnf t₁ (assignSet ρ l.var false) hw.2
            simp only [hs, Bool.false_eq_true, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none, dpllDepth, DPLLTree.leaves]
            refine ⟨⟨⟨hρ, ih₁.1⟩, ih₀.1⟩, by omega, by omega⟩
          · simp only [hs, Bool.not_true] at hw
            have ih₀ := cnfQueryTreeToDPLL_bounds cnf t₀ (assignSet ρ l.var false) hw.1
            have ih₁ := cnfQueryTreeToDPLL_bounds cnf t₁ (assignSet ρ l.var true) hw.2
            simp only [hs, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none, dpllDepth, DPLLTree.leaves]
            refine ⟨⟨⟨hρ, ih₀.1⟩, ih₁.1⟩, by omega, by omega⟩
      | some b =>
          rw [hρ] at hw
          cases hbs : (b == l.sign)
          · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hw ⊢
            have ih₀ := cnfQueryTreeToDPLL_bounds cnf t₀ ρ hw
            exact ⟨ih₀.1, by omega, by omega⟩
          · simp only [hbs, ↓reduceIte] at hw ⊢
            have ih₁ := cnfQueryTreeToDPLL_bounds cnf t₁ ρ hw
            exact ⟨ih₁.1, by omega, by omega⟩

/-- Compile any `DPLLTree` into a `CNFQueryTree` querying positive literals `⟨v, true⟩`. -/
def dpllToCNFQueryTree {n : Nat} : DPLLTree n → CNFQueryTree n
  | .falsified c => .stop c
  | .branch v l r => .askLit ⟨v, true⟩ (dpllToCNFQueryTree l) (dpllToCNFQueryTree r)

/-- Exact round/leaf preservation and winning validity of `dpllToCNFQueryTree`. -/
theorem dpllToCNFQueryTree_spec {n : Nat} (cnf : CNF n) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n), d.isValid cnf ρ = true →
      (dpllToCNFQueryTree d).WinsFrom cnf ρ ∧
      (dpllToCNFQueryTree d).rounds = dpllDepth d ∧
      (dpllToCNFQueryTree d).leaves = d.leaves
  | .falsified c, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv, rfl, rfl⟩
  | .branch v l r, ρ, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      obtain ⟨hw₀, hd₀, hl₀⟩ := dpllToCNFQueryTree_spec cnf l (assignSet ρ v false) hlv
      obtain ⟨hw₁, hd₁, hl₁⟩ := dpllToCNFQueryTree_spec cnf r (assignSet ρ v true) hrv
      dsimp only [dpllToCNFQueryTree, CNFQueryTree.WinsFrom, CNFQueryTree.rounds, CNFQueryTree.leaves,
        dpllDepth, DPLLTree.leaves]
      rw [hnone]
      exact ⟨⟨hw₀, hw₁⟩, by omega, by omega⟩

/-- **Exact Resolution Game–Tree Duality (`skeptic_wins_in_r_rounds_iff_treeProof_depth_le_r`,
`CNF`/`TreeRes` Case, `[propext, Quot.sound]`):**
On every CNF `cnf : CNF n`, Skeptic wins the `r`-round literal-query clause-falsification game iff
`cnf` admits a `DPLLRefutation` of depth `≤ r`, iff `cnf` admits a `TreeResProof` of depth `≤ r`. -/
theorem skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r {n : Nat} (cnf : CNF n) (r : Nat) :
    (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.WinsFrom cnf (emptyAssign n)) ↔
    (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r) ∧
    (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ r) := by
  constructor
  · rintro ⟨t, hr, hw⟩
    obtain ⟨hv, hd, _⟩ := cnfQueryTreeToDPLL_bounds cnf t (emptyAssign n) hw
    have hdpll : ∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r :=
      ⟨⟨cnfQueryTreeToDPLL cnf t (emptyAssign n), hv⟩, Nat.le_trans hd hr⟩
    exact ⟨hdpll, (treeRes_depth_le_iff_dpll_depth_le cnf r).mpr hdpll⟩
  · rintro ⟨⟨d, hd⟩, _⟩
    obtain ⟨hw, hr, _⟩ := dpllToCNFQueryTree_spec cnf d.tree (emptyAssign n) d.valid
    exact ⟨dpllToCNFQueryTree d.tree, hr ▸ hd, hw⟩

/-- **Exact Leaf-Preserving Resolution Game Equivalence:**
Skeptic's `CNFQueryTree` rounds and leaf count match `DPLLRefutation` and `TreeResProof` leaf bounds
with zero exponential or logarithmic gap. -/
theorem cnfQueryTree_leaf_equiv_treeRes {n : Nat} (cnf : CNF n) (r L : Nat) :
    (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.leaves ≤ L ∧ t.WinsFrom cnf (emptyAssign n)) ↔
    (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r ∧ d.tree.leaves ≤ L) := by
  constructor
  · rintro ⟨t, hr, hl, hw⟩
    obtain ⟨hv, hd, hlf⟩ := cnfQueryTreeToDPLL_bounds cnf t (emptyAssign n) hw
    exact ⟨⟨cnfQueryTreeToDPLL cnf t (emptyAssign n), hv⟩, Nat.le_trans hd hr, Nat.le_trans hlf hl⟩
  · rintro ⟨d, hd, hl⟩
    obtain ⟨hw, hreq, hleq⟩ := dpllToCNFQueryTree_spec cnf d.tree (emptyAssign n) d.valid
    exact ⟨dpllToCNFQueryTree d.tree, hreq ▸ hd, hleq ▸ hl, hw⟩

/-! ### Bridging `DPLLRefutation` / `TreeResProof` ↔ Formula `ProverTree` (`IsImmediateLie`) -/

private def extPartialAssign' {n : Nat} (ρ : PartialAssign n) (v0 : Option (Fin n × Bool))
    (k : Nat) : Bool :=
  if h : k < n then
    match ρ ⟨k, h⟩ with
    | some b => b
    | none =>
        match v0 with
        | some (w, bw) => if k = w.val then bw else false
        | none => false
  else false

private theorem extPartialAssign'_agrees {n : Nat} (ρ : PartialAssign n)
    (v0 : Option (Fin n × Bool)) (i : Fin n) (b : Bool) (h : ρ i = some b) :
    extPartialAssign' ρ v0 i.val = b := by
  dsimp only [extPartialAssign']
  rw [dite_eq_left_of_eq_true (eq_true i.isLt), h]

private def depthZeroInv {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) (τ : LiarState) : Prop :=
  ∀ p ∈ τ, (∃ c ∈ cnf, p = (clauseToForm c, true)) ∨
    (p.1.altDepth = 0 ∧
      match altDepthZeroBase p.1 with
      | .inl c0 => p.2 = c0
      | .inr (v, sgn) =>
          if h : v < n then ρ ⟨v, h⟩ = some (p.2 == sgn) else (p.2 == sgn) = false)

private theorem depthZeroInv_eval {n : Nat} {ρ : PartialAssign n} {ψ : Form} {b : Bool}
    (hd : ψ.altDepth = 0)
    (hm : match altDepthZeroBase ψ with
      | .inl c0 => b = c0
      | .inr (v, sgn) =>
          if h : v < n then ρ ⟨v, h⟩ = some (b == sgn) else (b == sgn) = false)
    (v0 : Option (Fin n × Bool)) : ψ.eval (extPartialAssign' ρ v0) = b := by
  have hev := eval_of_altDepth_zero hd (extPartialAssign' ρ v0)
  cases hb : altDepthZeroBase ψ with
  | inl c0 =>
      rw [hb] at hev hm; dsimp only at hev hm; rw [hev, hm]
  | inr vs =>
      rcases vs with ⟨v, sgn⟩
      rw [hb] at hev hm; dsimp only at hev hm
      rcases Decidable.em (v < n) with hv | hv
      · rw [dite_eq_left_of_eq_true (eq_true hv)] at hm
        have hext := extPartialAssign'_agrees ρ v0 ⟨v, hv⟩ (b == sgn) hm
        rw [hev, hext]; cases b <;> cases sgn <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false hv)] at hm
        have hext : extPartialAssign' ρ v0 v = false := by
          dsimp only [extPartialAssign']; rw [dite_eq_right_of_eq_false (eq_false hv)]
        rw [hev, hext]; cases b <;> cases sgn <;> first | rfl | cases hm

private theorem balancedOr_two (a b : Form) : balancedOr [a, b] = .or a b := by
  rw [balancedOr.eq_def]
  simp only [List.length_cons, List.length_nil]
  rw [show (2 / 2 : Nat) = 1 by decide]
  dsimp only [List.take, List.drop]
  rw [balancedOr.eq_def, balancedOr.eq_def]

private theorem clauseToForm_length_lt_two_cases {n : Nat} (c : Clause n) :
    (c = [] ∧ clauseToForm c = .bot) ∨
    (∃ l : Lit n, c = [l] ∧ clauseToForm c = litToForm l) ∨
    (∃ α β : Form, clauseToForm c = .or α β ∧
      (c.length = 2 → α.altDepth = 0 ∧ β.altDepth = 0)) := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, rest⟩⟩
  · refine Or.inl ⟨rfl, ?_⟩
    simp only [clauseToForm, List.map_nil]
    rw [balancedOr.eq_def]
  · exact Or.inr (Or.inl ⟨l₁, rfl, clauseToForm_singleton l₁⟩)
  · let xs := litToForm l₁ :: litToForm l₂ :: rest.map litToForm
    refine Or.inr (Or.inr ⟨balancedOr (xs.take (xs.length / 2)),
      balancedOr (xs.drop (xs.length / 2)), ?_, fun hlen => ?_⟩)
    · dsimp only [clauseToForm]
      rw [List.map_cons, List.map_cons]
      change balancedOr xs = _
      conv_lhs => rw [balancedOr.eq_def]
    · have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => dsimp only [List.length_cons] at hlen; omega
      subst hnil
      have hxs : xs = [litToForm l₁, litToForm l₂] := rfl
      rw [hxs]
      simp only [List.length_cons, List.length_nil]
      rw [show (2 / 2 : Nat) = 1 by decide]
      dsimp only [List.take, List.drop]
      rw [balancedOr.eq_def, balancedOr.eq_def]
      exact ⟨altDepth_litToForm l₁, altDepth_litToForm l₂⟩

private theorem isImmediateLie_depthZeroInv_implies_falsified {n : Nat} {cnf : CNF n}
    {ρ : PartialAssign n} {τ : LiarState}
    (hinv : depthZeroInv cnf ρ τ) (hlie : IsImmediateLie τ) :
    cnf.hasFalsifiedClause ρ = true ∨
    (∃ v : Fin n, [⟨v, true⟩] ∈ cnf ∧ [⟨v, false⟩] ∈ cnf ∧ ρ v = none) := by
  by_cases hf : cnf.hasFalsifiedClause ρ = true
  · exact Or.inl hf
  · right
    have hnot_fal : ∀ c ∈ cnf, c.falsifiedBy ρ = false := fun c hc => by
      cases hcf : c.falsifiedBy ρ with
      | false => rfl
      | true =>
          have ht : cnf.hasFalsifiedClause ρ = true := List.any_eq_true.mpr ⟨c, hc, hcf⟩
          exact absurd ht hf
    have eval_single : ∀ {ψ : Form} {b : Bool}, (ψ, b) ∈ τ →
        ∃ α : Nat → Bool, ψ.eval α = b ∧
          ∀ {χ : Form} {b' : Bool},
            (χ.altDepth = 0 ∧ match altDepthZeroBase χ with
              | .inl c0 => b' = c0
              | .inr (v, sgn) =>
                  if h : v < n then ρ ⟨v, h⟩ = some (b' == sgn) else (b' == sgn) = false) →
            χ.eval α = b' := by
      intro ψ b hp
      rcases hinv (ψ, b) hp with ⟨c, hc, heq⟩ | ⟨hd, hm⟩
      · cases heq
        have hnotall : ¬∀ l ∈ c, ρ l.var = some (!l.sign) := fun hall => by
          have ht : c.falsifiedBy ρ = true := (Clause.falsifiedBy_iff ρ c).mpr hall
          rw [hnot_fal c hc] at ht; cases ht
        have hex : ∃ l ∈ c, ρ l.var ≠ some (!l.sign) := by
          clear hinv hlie hp hf hnot_fal hc
          induction c with
          | nil => exact False.elim (hnotall fun _ h => nomatch h)
          | cons l ls ih =>
              rcases Decidable.em (ρ l.var = some (!l.sign)) with heq | hne
              · have hnot' : ¬∀ x ∈ ls, ρ x.var = some (!x.sign) := fun h =>
                  hnotall fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ heq) (h x)
                obtain ⟨l', hl', hne'⟩ := ih hnot'
                exact ⟨l', List.mem_cons_of_mem _ hl', hne'⟩
              · exact ⟨l, List.mem_cons_self, hne⟩
        obtain ⟨l, hl, hne⟩ := hex
        cases hρ : ρ l.var with
        | some bw =>
            have hbs : bw = l.sign := by
              cases bw <;> cases hls : l.sign <;> simp only [hls, Bool.not_true, Bool.not_false] at hne <;>
                first | rfl | exact False.elim (hne hρ)
            refine ⟨extPartialAssign' ρ none, ?_, fun hok => depthZeroInv_eval hok.1 hok.2 none⟩
            rw [eval_clauseToForm]
            exact (Clause.eval_eq_true_iff c _).mpr ⟨l, hl, by
              dsimp only [Lit.eval]
              rw [extPartialAssign'_agrees ρ none l.var bw hρ, hbs, beq_self_eq_true]⟩
        | none =>
            refine ⟨extPartialAssign' ρ (some (l.var, l.sign)), ?_,
              fun hok => depthZeroInv_eval hok.1 hok.2 (some (l.var, l.sign))⟩
            rw [eval_clauseToForm]
            exact (Clause.eval_eq_true_iff c _).mpr ⟨l, hl, by
              dsimp only [Lit.eval, extPartialAssign']
              rw [dite_eq_left_of_eq_true (eq_true l.var.isLt), hρ]
              simp only [↓reduceIte, beq_self_eq_true]⟩
      · exact ⟨extPartialAssign' ρ none, depthZeroInv_eval hd hm none,
          fun hok => depthZeroInv_eval hok.1 hok.2 none⟩
    have hdz_of_false : ∀ {ψ : Form}, (ψ, false) ∈ τ →
        ψ.altDepth = 0 ∧ match altDepthZeroBase ψ with
          | .inl c0 => false = c0
          | .inr (v, sgn) =>
              if h : v < n then ρ ⟨v, h⟩ = some (false == sgn) else (false == sgn) = false := by
      intro ψ hp
      rcases hinv (ψ, false) hp with ⟨_, _, heq⟩ | hok
      · cases heq
      · exact hok
    have not_and_of_mem : ∀ {α β : Form}, (.and α β, true) ∈ τ → False := by
      intro α β hab
      rcases hinv _ hab with ⟨c, hc, heq⟩ | ⟨hd, _⟩
      · obtain ⟨hc_eq, _⟩ := Prod.mk.inj heq
        rcases clauseToForm_length_lt_two_cases c with ⟨rfl, hcl⟩ | ⟨l, rfl, hcl⟩ | ⟨_, _, hcl, _⟩
        · rw [hcl] at hc_eq; cases hc_eq
        · rw [hcl] at hc_eq; cases l with
          | mk _ s => cases s <;> cases hc_eq
        · rw [hcl] at hc_eq; cases hc_eq
      · dsimp only at hd; have := Form.altDepth_and_pos α β; omega
    have not_imp_of_mem : ∀ {α β : Form}, (.imp α β, true) ∈ τ → False := by
      intro α β hab
      rcases hinv _ hab with ⟨c, hc, heq⟩ | ⟨hd, _⟩
      · obtain ⟨hc_eq, _⟩ := Prod.mk.inj heq
        rcases clauseToForm_length_lt_two_cases c with ⟨rfl, hcl⟩ | ⟨l, rfl, hcl⟩ | ⟨_, _, hcl, _⟩
        · rw [hcl] at hc_eq; cases hc_eq
        · rw [hcl] at hc_eq; cases l with
          | mk _ s => cases s <;> cases hc_eq
        · rw [hcl] at hc_eq; cases hc_eq
      · dsimp only at hd; simp only [Form.altDepth_imp] at hd; omega
    cases hlie with
    | clash ψ ht hf' =>
        obtain ⟨α, h1, h2⟩ := eval_single ht
        have h3 := h2 (hdz_of_false hf')
        rw [h1] at h3; cases h3
    | botTrue hb =>
        obtain ⟨α, h1, _⟩ := eval_single hb
        cases h1
    | negSame a b hn ha =>
        cases b with
        | false =>
            obtain ⟨α, hev1, h2⟩ := eval_single hn
            have hev2 := h2 (hdz_of_false ha)
            dsimp only [Form.eval] at hev1; rw [hev2] at hev1; cases hev1
        | true =>
            rcases hinv _ hn with ⟨c₂, hc₂, heq₂⟩ | ⟨hdn, hmn⟩
            · rcases hinv _ ha with ⟨c₁, hc₁, heq₁⟩ | ⟨hda, hma⟩
              · obtain ⟨hneg, _⟩ := Prod.mk.inj heq₂
                obtain ⟨hvar, _⟩ := Prod.mk.inj heq₁
                rcases clauseToForm_length_lt_two_cases c₂ with
                  ⟨rfl, hcl₂⟩ | ⟨l₂, rfl, hcl₂⟩ | ⟨_, _, hcl₂, _⟩
                · rw [hcl₂] at hneg; cases hneg
                · rw [hcl₂] at hneg
                  rcases l₂ with ⟨v₂, s₂⟩
                  cases hs₂ : s₂
                  · simp only [litToForm, hs₂, Bool.false_eq_true, ↓reduceIte] at hneg
                    have ha_eq : a = .var v₂.val := by injection hneg
                    rw [ha_eq] at hvar
                    rcases clauseToForm_length_lt_two_cases c₁ with
                      ⟨rfl, hcl₁⟩ | ⟨l₁, rfl, hcl₁⟩ | ⟨_, _, hcl₁, _⟩
                    · rw [hcl₁] at hvar; cases hvar
                    · rw [hcl₁] at hvar
                      rcases l₁ with ⟨v₁, s₁⟩
                      cases hs₁ : s₁
                      · simp [litToForm, hs₁] at hvar
                      · simp only [litToForm, hs₁, ↓reduceIte] at hvar
                        have hv_eq : v₂.val = v₁.val := by injection hvar
                        have hveq : v₁ = v₂ := Fin.ext hv_eq.symm
                        subst hveq; subst hs₁; subst hs₂
                        cases hρ : ρ v₁ with
                        | none => exact ⟨v₁, hc₁, hc₂, hρ⟩
                        | some bw =>
                            cases bw
                            · have hfl := hnot_fal _ hc₁
                              simp [Clause.falsifiedBy, Lit.falsifiedBy, hρ] at hfl
                            · have hfl := hnot_fal _ hc₂
                              simp [Clause.falsifiedBy, Lit.falsifiedBy, hρ] at hfl
                    · rw [hcl₁] at hvar; cases hvar
                  · simp [litToForm, hs₂] at hneg
                · rw [hcl₂] at hneg; cases hneg
              · obtain ⟨α, hev1, h2⟩ := eval_single hn
                have hev2 := h2 ⟨hda, hma⟩
                dsimp only [Form.eval] at hev1; rw [hev2] at hev1; cases hev1
            · obtain ⟨α, hev1, h2⟩ := eval_single ha
              have hev2 := h2 ⟨hdn, hmn⟩
              dsimp only [Form.eval] at hev2; rw [hev1] at hev2; cases hev2
    | andTrueLeft α β hab _ => exact False.elim (not_and_of_mem hab)
    | andTrueRight α β hab _ => exact False.elim (not_and_of_mem hab)
    | andFalse α β hab _ _ =>
        have hok := hdz_of_false hab
        have := Form.altDepth_and_pos α β; have := hok.1; omega
    | orTrue α β hab ha hb =>
        obtain ⟨αv, h1, h2⟩ := eval_single hab
        have h3 := h2 (hdz_of_false ha)
        have h4 := h2 (hdz_of_false hb)
        dsimp only [Form.eval] at h1; rw [h3, h4] at h1; cases h1
    | orFalseLeft α β hab _ =>
        have hok := hdz_of_false hab
        have := Form.altDepth_or_pos α β; have := hok.1; omega
    | orFalseRight α β hab _ =>
        have hok := hdz_of_false hab
        have := Form.altDepth_or_pos α β; have := hok.1; omega
    | impTrue α β hab _ _ => exact False.elim (not_imp_of_mem hab)
    | impFalseLeft α β hab _ =>
        have hok := hdz_of_false hab
        have := Form.altDepth_imp α β; have := hok.1; omega
    | impFalseRight α β hab _ =>
        have hok := hdz_of_false hab
        have := Form.altDepth_imp α β; have := hok.1; omega

private def findFalsifiedClause {n : Nat} :
    (cnf : CNF n) → (ρ : PartialAssign n) →
    CNF.hasFalsifiedClause ρ cnf = true → { c : Clause n // c ∈ cnf ∧ c.falsifiedBy ρ = true }
  | [], _, h => by simp [CNF.hasFalsifiedClause] at h
  | c :: cs, ρ, h =>
      if hc : c.falsifiedBy ρ = true then
        ⟨c, List.mem_cons_self, hc⟩
      else
        have hcs : CNF.hasFalsifiedClause ρ cs = true := by
          simp only [CNF.hasFalsifiedClause, List.any_cons, Bool.or_eq_true] at h
          exact h.resolve_left hc
        let ⟨c', hc', hcf⟩ := findFalsifiedClause cs ρ hcs
        ⟨c', List.mem_cons_of_mem _ hc', hcf⟩

private theorem depthZeroInv_assignSet {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {v : Fin n} (hnone : ρ v = none) (bv : Bool) {τ : LiarState}
    (hinv : depthZeroInv cnf ρ τ) : depthZeroInv cnf (assignSet ρ v bv) τ := by
  intro p hp
  rcases hinv p hp with hcl | ⟨hd, hm⟩
  · exact Or.inl hcl
  · refine Or.inr ⟨hd, ?_⟩
    cases hb : altDepthZeroBase p.1 with
    | inl c0 => rw [hb] at hm; exact hm
    | inr ws =>
        rcases ws with ⟨w, sgn⟩
        rw [hb] at hm; dsimp only at hm ⊢
        rcases Decidable.em (w < n) with hw | hw
        · rw [dite_eq_left_of_eq_true (eq_true hw)] at hm ⊢
          have hne : (⟨w, hw⟩ : Fin n) ≠ v := fun heq => by rw [heq, hnone] at hm; cases hm
          rw [assignSet_ne _ hne]; exact hm
        · rw [dite_eq_right_of_eq_false (eq_false hw)] at hm ⊢; exact hm

private def depthZeroTreeToDPLLAux {n : Nat} (cnf : CNF n) :
    ∀ (T : ProverTree) (ρ : PartialAssign n) (τ : LiarState),
      T.AllQueries (fun θ => θ.altDepth = 0) →
      depthZeroInv cnf ρ τ →
      T.WinsFrom τ →
      { d : DPLLTree n // d.isValid cnf ρ = true ∧ dpllDepth d ≤ T.rounds + 1 ∧ d.leaves ≤ 2 * T.leaves }
  | .leaf, ρ, τ, _, hinv, hw => by
      by_cases hfal : CNF.hasFalsifiedClause ρ cnf = true
      · let ⟨c, hc, hcf⟩ := findFalsifiedClause cnf ρ hfal
        refine ⟨.falsified c, ?_, Nat.zero_le _, by simp [DPLLTree.leaves, ProverTree.leaves]⟩
        simp [DPLLTree.isValid, hc, hcf]
      · let pred : Fin n → Bool := fun v =>
          decide ([⟨v, true⟩] ∈ cnf) && decide ([⟨v, false⟩] ∈ cnf) && (ρ v).isNone
        cases hfind : (List.finRange n).find? pred with
        | none =>
            exfalso
            rcases (isImmediateLie_depthZeroInv_implies_falsified hinv hw).resolve_left hfal with
              ⟨v, hc₁, hc₂, hnone⟩
            have hpv : pred v = true := by
              simp [pred, hc₁, hc₂, hnone]
            have hnf := List.find?_eq_none.mp hfind v (List.mem_finRange v)
            rw [hpv] at hnf
            exact absurd rfl hnf
        | some v =>
            have hpv : pred v = true := List.find?_some hfind
            simp only [pred, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hpv
            refine ⟨.branch v (.falsified [⟨v, true⟩]) (.falsified [⟨v, false⟩]), ?_,
              by simp [dpllDepth, ProverTree.rounds], by simp [DPLLTree.leaves, ProverTree.leaves]⟩
            simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none,
              decide_eq_true_eq, Clause.falsifiedBy, Lit.falsifiedBy, List.all_cons, List.all_nil,
              Bool.not_true, Bool.not_false, assignSet_self, beq_self_eq_true]
            exact ⟨⟨hpv.2, hpv.1.1, by simp⟩, hpv.1.2, by simp⟩
  | .query θ t₀ t₁, ρ, τ, ⟨hθ, hq₀, hq₁⟩, hinv, ⟨hw₀, hw₁⟩ => by
      have hkeep : ∀ (ρ' : PartialAssign n) (τ' : LiarState), depthZeroInv cnf ρ' τ' →
          ∀ b : Bool, (θ.altDepth = 0 ∧ match altDepthZeroBase θ with
            | .inl c0 => b = c0
            | .inr (v, sgn) =>
                if h : v < n then ρ' ⟨v, h⟩ = some (b == sgn) else (b == sgn) = false) →
          depthZeroInv cnf ρ' ((θ, b) :: τ') := fun ρ' τ' hτ' b hb p hp =>
        (List.mem_cons.mp hp).elim (fun e => e ▸ Or.inr hb) (hτ' p)
      cases hbase : altDepthZeroBase θ with
      | inl c0 =>
          have hok : θ.altDepth = 0 ∧ match altDepthZeroBase θ with
            | .inl c1 => c0 = c1
            | .inr (v, sgn) =>
                if h : v < n then ρ ⟨v, h⟩ = some (c0 == sgn) else (c0 == sgn) = false :=
            ⟨hθ, by rw [hbase]⟩
          cases c0 with
          | false =>
              let ⟨d₀, hv₀, hd₀, hl₀⟩ := depthZeroTreeToDPLLAux cnf t₀ ρ ((θ, false) :: τ)
                hq₀ (hkeep ρ τ hinv false hok) hw₀
              exact ⟨d₀, hv₀, Nat.le_trans hd₀ (by dsimp only [ProverTree.rounds]; omega),
                Nat.le_trans hl₀ (by dsimp only [ProverTree.leaves]; omega)⟩
          | true =>
              let ⟨d₁, hv₁, hd₁, hl₁⟩ := depthZeroTreeToDPLLAux cnf t₁ ρ ((θ, true) :: τ)
                hq₁ (hkeep ρ τ hinv true hok) hw₁
              exact ⟨d₁, hv₁, Nat.le_trans hd₁ (by dsimp only [ProverTree.rounds]; omega),
                Nat.le_trans hl₁ (by dsimp only [ProverTree.leaves]; omega)⟩
      | inr vs =>
          rcases vs with ⟨v, sgn⟩
          if hv : v < n then
            cases hρ : ρ ⟨v, hv⟩ with
            | some bv =>
                let ans := bv == sgn
                have hok : θ.altDepth = 0 ∧ match altDepthZeroBase θ with
                  | .inl c1 => ans = c1
                  | .inr (w, sw) =>
                      if h : w < n then ρ ⟨w, h⟩ = some (ans == sw) else (ans == sw) = false := by
                  refine ⟨hθ, ?_⟩
                  rw [hbase]; dsimp only
                  rw [dite_eq_left_of_eq_true (eq_true hv), hρ]
                  cases bv <;> cases sgn <;> rfl
                cases hans : ans with
                | false =>
                    let ⟨d₀, hv₀, hd₀, hl₀⟩ := depthZeroTreeToDPLLAux cnf t₀ ρ ((θ, false) :: τ)
                      hq₀ (hkeep ρ τ hinv false (hans ▸ hok)) hw₀
                    exact ⟨d₀, hv₀, Nat.le_trans hd₀ (by dsimp only [ProverTree.rounds]; omega),
                      Nat.le_trans hl₀ (by dsimp only [ProverTree.leaves]; omega)⟩
                | true =>
                    let ⟨d₁, hv₁, hd₁, hl₁⟩ := depthZeroTreeToDPLLAux cnf t₁ ρ ((θ, true) :: τ)
                      hq₁ (hkeep ρ τ hinv true (hans ▸ hok)) hw₁
                    exact ⟨d₁, hv₁, Nat.le_trans hd₁ (by dsimp only [ProverTree.rounds]; omega),
                      Nat.le_trans hl₁ (by dsimp only [ProverTree.leaves]; omega)⟩
            | none =>
                have hstep : ∀ (bw : Bool),
                    depthZeroInv cnf (assignSet ρ ⟨v, hv⟩ bw) ((θ, bw == sgn) :: τ) := fun bw => by
                  refine hkeep _ τ (depthZeroInv_assignSet hρ bw hinv) (bw == sgn) ⟨hθ, ?_⟩
                  rw [hbase]; dsimp only
                  rw [dite_eq_left_of_eq_true (eq_true hv), assignSet_self]
                  cases bw <;> cases sgn <;> rfl
                cases hsgn : sgn with
                | true =>
                    have hstepF : depthZeroInv cnf (assignSet ρ ⟨v, hv⟩ false) ((θ, false) :: τ) := by
                      simpa [hsgn] using hstep false
                    have hstepT : depthZeroInv cnf (assignSet ρ ⟨v, hv⟩ true) ((θ, true) :: τ) := by
                      simpa [hsgn] using hstep true
                    let ⟨dF, hvF, hdF, hlF⟩ := depthZeroTreeToDPLLAux cnf t₀
                      (assignSet ρ ⟨v, hv⟩ false) ((θ, false) :: τ)
                      hq₀ hstepF hw₀
                    let ⟨dT, hvT, hdT, hlT⟩ := depthZeroTreeToDPLLAux cnf t₁
                      (assignSet ρ ⟨v, hv⟩ true) ((θ, true) :: τ)
                      hq₁ hstepT hw₁
                    refine ⟨.branch ⟨v, hv⟩ dF dT, ?_, ?_, ?_⟩
                    · simp [DPLLTree.isValid, hρ, hvF, hvT]
                    · dsimp only [dpllDepth, ProverTree.rounds]; omega
                    · dsimp only [DPLLTree.leaves, ProverTree.leaves]; omega
                | false =>
                    have hstepF : depthZeroInv cnf (assignSet ρ ⟨v, hv⟩ false) ((θ, true) :: τ) := by
                      simpa [hsgn] using hstep false
                    have hstepT : depthZeroInv cnf (assignSet ρ ⟨v, hv⟩ true) ((θ, false) :: τ) := by
                      simpa [hsgn] using hstep true
                    let ⟨dF, hvF, hdF, hlF⟩ := depthZeroTreeToDPLLAux cnf t₁
                      (assignSet ρ ⟨v, hv⟩ false) ((θ, true) :: τ)
                      hq₁ hstepF hw₁
                    let ⟨dT, hvT, hdT, hlT⟩ := depthZeroTreeToDPLLAux cnf t₀
                      (assignSet ρ ⟨v, hv⟩ true) ((θ, false) :: τ)
                      hq₀ hstepT hw₀
                    refine ⟨.branch ⟨v, hv⟩ dF dT, ?_, ?_, ?_⟩
                    · simp [DPLLTree.isValid, hρ, hvF, hvT]
                    · dsimp only [dpllDepth, ProverTree.rounds]; omega
                    · dsimp only [DPLLTree.leaves, ProverTree.leaves]; omega
          else
            let ans := !sgn
            have hok : θ.altDepth = 0 ∧ match altDepthZeroBase θ with
              | .inl c1 => ans = c1
              | .inr (w, sw) =>
                  if h : w < n then ρ ⟨w, h⟩ = some (ans == sw) else (ans == sw) = false := by
              refine ⟨hθ, ?_⟩
              rw [hbase]; dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hv)]
              cases sgn <;> rfl
            cases hans : ans with
            | false =>
                let ⟨d₀, hv₀, hd₀, hl₀⟩ := depthZeroTreeToDPLLAux cnf t₀ ρ ((θ, false) :: τ)
                  hq₀ (hkeep ρ τ hinv false (hans ▸ hok)) hw₀
                exact ⟨d₀, hv₀, Nat.le_trans hd₀ (by dsimp only [ProverTree.rounds]; omega),
                  Nat.le_trans hl₀ (by dsimp only [ProverTree.leaves]; omega)⟩
            | true =>
                let ⟨d₁, hv₁, hd₁, hl₁⟩ := depthZeroTreeToDPLLAux cnf t₁ ρ ((θ, true) :: τ)
                  hq₁ (hkeep ρ τ hinv true (hans ▸ hok)) hw₁
                exact ⟨d₁, hv₁, Nat.le_trans hd₁ (by dsimp only [ProverTree.rounds]; omega),
                  Nat.le_trans hl₁ (by dsimp only [ProverTree.leaves]; omega)⟩

/-- Any depth-`0` `ProverTree` (in particular, any `QueryClass.literals` strategy) winning from
`cnfInitState cnf` compiles to a `DPLLRefutation cnf` of depth `≤ T.rounds + 1` and leaves
`≤ 2 * T.leaves`. -/
theorem depthZero_proverTree_to_dpll {n : Nat} (cnf : CNF n) (T : ProverTree)
    (hq : T.AllQueries (fun θ => θ.altDepth = 0)) (hw : T.WinsFrom (cnfInitState cnf)) :
    ∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ T.rounds + 1 ∧ d.tree.leaves ≤ 2 * T.leaves := by
  have hinv : depthZeroInv cnf (emptyAssign n) (cnfInitState cnf) := by
    intro p hp
    simp only [cnfInitState, initState, List.mem_map] at hp
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hp
    exact Or.inl ⟨c, hc, rfl⟩
  obtain ⟨d, hv, hd, hl⟩ := depthZeroTreeToDPLLAux cnf T (emptyAssign n) (cnfInitState cnf) hq hinv hw
  exact ⟨⟨d, hv⟩, hd, hl⟩

private theorem clauseLen_le_maxClauseLen {n : Nat} {c : Clause n} :
    ∀ {cnf : CNF n}, c ∈ cnf → c.length ≤ maxClauseLen cnf
  | [], h => by cases h
  | c' :: cs, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (clauseLen_le_maxClauseLen hm) (Nat.le_max_right _ _)

private def falsifyClauseInState {n : Nat} (ρ : PartialAssign n) :
    ∀ (ls : List (Lit n)),
      (∀ l ∈ ls, ρ l.var = some (!l.sign)) →
      ∀ (τ : LiarState),
        (balancedOr (ls.map litToForm), true) ∈ τ →
        (∀ v : Fin n, ∀ bv : Bool, ρ v = some bv → (Form.var v.val, bv) ∈ τ) →
        { T : ProverTree // T.rounds ≤ 2 * ls.length ∧
          T.AllQueries (DepthBoundedQuery 1 (3 * ls.length + 2)) ∧ T.WinsFrom τ }
  | [], _, τ, hbal, _ => by
      simp only [List.map_nil] at hbal
      rw [balancedOr.eq_def] at hbal
      exact ⟨.leaf, Nat.zero_le _, trivial, .botTrue hbal⟩
  | [l], hls, τ, hbal, hvar => by
      have hρ := hls l List.mem_cons_self
      simp only [List.map_cons, List.map_nil] at hbal
      rw [balancedOr.eq_def] at hbal
      have hv := hvar l.var (!l.sign) hρ
      cases hs : l.sign
      · simp only [litToForm, hs, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hbal hv
        exact ⟨.leaf, Nat.zero_le _, trivial, .negSame _ true hbal hv⟩
      · simp only [litToForm, hs, ↓reduceIte, Bool.not_true] at hbal hv
        exact ⟨.leaf, Nat.zero_le _, trivial, .clash _ hbal hv⟩
  | l₁ :: l₂ :: rest, hls, τ, hbal, hvar => by
      let ls := l₁ :: l₂ :: rest
      let mid := ls.length / 2
      let L := ls.take mid
      let R := ls.drop mid
      have hmid_pos : 1 ≤ mid := by dsimp only [mid, ls, List.length_cons]; omega
      have hL_len : L.length < ls.length := by
        dsimp only [L, mid, ls]; rw [List.length_take, List.length_cons, List.length_cons]; omega
      have hR_len : R.length < ls.length := by
        dsimp only [R, mid, ls]; rw [List.length_drop, List.length_cons, List.length_cons]; omega
      have hL_sum : L.length + R.length = ls.length := by
        dsimp only [L, R]; rw [List.length_take, List.length_drop]; omega
      have hbal_eq : balancedOr (ls.map litToForm) =
          .or (balancedOr (L.map litToForm)) (balancedOr (R.map litToForm)) := by
        have hm : ls.map litToForm = litToForm l₁ :: litToForm l₂ :: rest.map litToForm := rfl
        have hL_map : (ls.map litToForm).take ((ls.map litToForm).length / 2) = L.map litToForm := by
          dsimp only [L, mid]; rw [List.map_take, List.length_map]
        have hR_map : (ls.map litToForm).drop ((ls.map litToForm).length / 2) = R.map litToForm := by
          dsimp only [R, mid]; rw [List.map_drop, List.length_map]
        conv_lhs => rw [hm, balancedOr.eq_def]
        dsimp only
        rw [← hm, hL_map, hR_map]
      rw [hbal_eq] at hbal
      have hlsL : ∀ l ∈ L, ρ l.var = some (!l.sign) := fun l hl => hls l (List.mem_of_mem_take hl)
      have hlsR : ∀ l ∈ R, ρ l.var = some (!l.sign) := fun l hl => hls l (List.mem_of_mem_drop hl)
      have hdb_aux : ∀ (ys : List (Lit n)),
          DepthBoundedQuery 1 (3 * ys.length + 1) (balancedOr (ys.map litToForm)) := fun ys => by
        refine ⟨altDepth_balancedOr_le (d := 0) fun z hz => ?_, ?_⟩
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hz; rw [altDepth_litToForm]
        · have hls_sz : formListSize (ys.map litToForm) ≤ 2 * ys.length := by
            induction ys with
            | nil => simp [formListSize]
            | cons z zs ih =>
                have hl := size_litToForm_le z
                simp only [List.map_cons, formListSize, List.length_cons]
                omega
          have hb := size_balancedOr_le (ys.map litToForm)
          rw [List.length_map] at hb
          omega
      have dbL : DepthBoundedQuery 1 (3 * ls.length + 2) (balancedOr (L.map litToForm)) := by
        have h := hdb_aux L
        exact ⟨h.1, Nat.le_trans h.2 (by omega)⟩
      have dbR : DepthBoundedQuery 1 (3 * ls.length + 2) (balancedOr (R.map litToForm)) := by
        have h := hdb_aux R
        exact ⟨h.1, Nat.le_trans h.2 (by omega)⟩
      let ⟨tL, hrL, hqL, hwL⟩ := falsifyClauseInState ρ L hlsL
        ((balancedOr (L.map litToForm), true) :: τ)
        List.mem_cons_self (fun v bv hb => List.mem_cons_of_mem _ (hvar v bv hb))
      let ⟨tR, hrR, hqR, hwR⟩ := falsifyClauseInState ρ R hlsR
        ((balancedOr (R.map litToForm), true) :: (balancedOr (L.map litToForm), false) :: τ)
        List.mem_cons_self
        (fun v bv hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hvar v bv hb)))
      have widenQ : ∀ (k : Nat) (_hk : k ≤ ls.length) (T : ProverTree),
          T.AllQueries (DepthBoundedQuery 1 (3 * k + 2)) →
          T.AllQueries (DepthBoundedQuery 1 (3 * ls.length + 2)) := by
        intro k _hk T hT
        induction T with
        | leaf => trivial
        | query θ u₀ u₁ ih₀ ih₁ =>
            exact ⟨⟨hT.1.1, Nat.le_trans hT.1.2 (by omega)⟩, ih₀ hT.2.1, ih₁ hT.2.2⟩
      let T := ProverTree.query (balancedOr (L.map litToForm))
        (ProverTree.query (balancedOr (R.map litToForm)) .leaf tR) tL
      refine ⟨T, ?_, ?_, ?_⟩
      · dsimp only [T, ProverTree.rounds, ProverTree.rounds]
        change 1 + max (1 + max 0 tR.rounds) tL.rounds ≤ 2 * ls.length
        omega
      · refine ⟨dbL, ⟨dbR, trivial, widenQ R.length (by omega) tR hqR⟩,
          widenQ L.length (by omega) tL hqL⟩
      · refine ⟨⟨?_, hwR⟩, hwL⟩
        exact .orTrue (balancedOr (L.map litToForm)) (balancedOr (R.map litToForm))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbal))
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
termination_by ls => ls.length

private def dpllToProverTreeAux {n : Nat} (cnf : CNF n) (M : Nat)
    (hM : ∀ c ∈ cnf, 3 * c.length + 2 ≤ M) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n) (τ : LiarState),
      d.isValid cnf ρ = true →
      (∀ c ∈ cnf, (clauseToForm c, true) ∈ τ) →
      (∀ v : Fin n, ∀ bv : Bool, ρ v = some bv → (Form.var v.val, bv) ∈ τ) →
      { T : ProverTree // T.rounds ≤ dpllDepth d + 2 * maxClauseLen cnf ∧
        T.AllQueries (DepthBoundedQuery 1 (max M 2)) ∧ T.WinsFrom τ }
  | .falsified c, ρ, τ, hv, hcnf, hvar => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hfal := (Clause.falsifiedBy_iff ρ c).mp hv.2
      let ⟨T, hr, hq, hw⟩ := falsifyClauseInState ρ c hfal τ (hcnf c hv.1) hvar
      have hcl : c.length ≤ maxClauseLen cnf := clauseLen_le_maxClauseLen hv.1
      have hMc : 3 * c.length + 2 ≤ max M 2 :=
        Nat.le_trans (hM c hv.1) (Nat.le_max_left M 2)
      refine ⟨T, Nat.le_trans hr (by dsimp only [dpllDepth]; omega), ?_, hw⟩
      clear hr hw
      induction T with
      | leaf => trivial
      | query θ u₀ u₁ ih₀ ih₁ =>
          exact ⟨⟨hq.1.1, Nat.le_trans hq.1.2 hMc⟩, ih₀ hq.2.1, ih₁ hq.2.2⟩
  | .branch v l r, ρ, τ, hv, hcnf, hvar => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hvarStep : ∀ (bw : Bool), ∀ w : Fin n, ∀ bw' : Bool,
          assignSet ρ v bw w = some bw' → (Form.var w.val, bw') ∈ (Form.var v.val, bw) :: τ := by
        intro bw w bw' hw
        by_cases hwv : w = v
        · subst hwv; rw [assignSet_self] at hw; injection hw with hb; subst hb; exact List.mem_cons_self
        · rw [assignSet_ne _ hwv] at hw; exact List.mem_cons_of_mem _ (hvar w bw' hw)
      let ⟨t₀, hr₀, hq₀, hw₀⟩ := dpllToProverTreeAux cnf M hM l (assignSet ρ v false)
        ((Form.var v.val, false) :: τ) hlv (fun c hc => List.mem_cons_of_mem _ (hcnf c hc)) (hvarStep false)
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := dpllToProverTreeAux cnf M hM r (assignSet ρ v true)
        ((Form.var v.val, true) :: τ) hrv (fun c hc => List.mem_cons_of_mem _ (hcnf c hc)) (hvarStep true)
      refine ⟨.query (.var v.val) t₀ t₁, ?_, ?_, hw₀, hw₁⟩
      · dsimp only [ProverTree.rounds, dpllDepth]; omega
      · exact ⟨⟨Nat.zero_le 1, Nat.le_trans (by simp [Form.size] : (Form.var v.val).size ≤ 2)
          (Nat.le_max_right M 2)⟩, hq₀, hq₁⟩

/-- Any `DPLLRefutation cnf` compiles to a winning depth-`≤ 1` `ProverTree` from `cnfInitState cnf`
in `≤ dpllDepth d.tree + 2 * maxClauseLen cnf` rounds with query size
`≤ max (3 * maxClauseLen cnf + 2) 2`. -/
theorem dpll_to_proverTree_boundedDepth1 {n : Nat} (cnf : CNF n) (d : DPLLRefutation cnf) :
    SkepticWinsFrom (.boundedDepth 1 (3 * maxClauseLen cnf + 2))
      (dpllDepth d.tree + 2 * maxClauseLen cnf) (cnfInitState cnf) := by
  have hM : ∀ c ∈ cnf, 3 * c.length + 2 ≤ 3 * maxClauseLen cnf + 2 := fun c hc => by
    have := clauseLen_le_maxClauseLen hc; omega
  let ⟨T, hr, hq, hw⟩ := dpllToProverTreeAux cnf (3 * maxClauseLen cnf + 2) hM d.tree
    (emptyAssign n) (cnfInitState cnf) d.valid
    (fun c hc => by
      simp only [cnfInitState, initState, List.mem_map]
      exact ⟨clauseToForm c, ⟨c, hc, rfl⟩, rfl⟩)
    (fun _ _ h => by cases h)
  have hmax : max (3 * maxClauseLen cnf + 2) 2 = 3 * maxClauseLen cnf + 2 := by omega
  rw [hmax] at hq
  exact ⟨T, hr, hq, hw⟩

/-! ### Minimal-Record DAG Skeptic Strategies (`DAGLiarStrategy`) & Exact `DAGRes`/`PoolRes` Duality -/

/-- A node in a topologically ordered minimal-record DAG Skeptic strategy over `n` variables. -/
inductive DAGLiarNode (n : Nat) where
  | leaf (c : Clause n)
  | query (v : Fin n) (onFalse onTrue : Nat) (record : Clause n)
  deriving DecidableEq, Repr

/-- Extract the minimal falsified-literal record guaranteed at a `DAGLiarNode`. -/
def DAGLiarNode.record {n : Nat} : DAGLiarNode n → Clause n
  | .leaf c => c
  | .query _ _ _ r => r

/-- Check local validity of a single `DAGLiarNode` against `cnf` and prior records `prev`. -/
def DAGLiarNode.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) : DAGLiarNode n → Bool
  | .leaf c => decide (c ∈ cnf)
  | .query v i₀ i₁ r =>
      decide (i₀ < prev.length) && decide (i₁ < prev.length) &&
      (prev.getD i₀ []).all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ r)) &&
      (prev.getD i₁ []).all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ r))

/-- Check topological validity of a list of `DAGLiarNode`s against `cnf`. -/
def dagLiarNodesValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (DAGLiarNode n) → Bool
  | _, [] => true
  | prev, nd :: nds => nd.isValid cnf prev && dagLiarNodesValid cnf (prev ++ [nd.record]) nds

/-- Minimal-record DAG Skeptic strategy refuting `cnf` from the empty record `[]`. -/
structure DAGLiarStrategy {n : Nat} (cnf : CNF n) where
  nodes : List (DAGLiarNode n)
  valid : dagLiarNodesValid cnf [] nodes = true
  nonempty : nodes ≠ []
  root_empty : (nodes.getLast nonempty).record = []

/-- Number of distinct DAG states (`D.nodes.length`) in a `DAGLiarStrategy`. -/
def DAGLiarStrategy.size {n : Nat} {cnf : CNF n} (D : DAGLiarStrategy cnf) : Nat :=
  D.nodes.length

/-- Compile a `DAGLiarStrategy cnf` into a valid `DAGResProof cnf` of exact size `D.size`. -/
def dagLiarNodeToDAGStep {n : Nat} (prev : List (Clause n)) : DAGLiarNode n → DAGResStep n
  | .leaf c => .axiomClause c
  | .query v i₀ i₁ r =>
      if !decide (⟨v, true⟩ ∈ prev.getD i₀ []) then .weaken i₀ r
      else if !decide (⟨v, false⟩ ∈ prev.getD i₁ []) then .weaken i₁ r
      else .resolve v i₀ i₁ r

private theorem dagLiarNodeToDAGStep_clause {n : Nat} (prev : List (Clause n)) (nd : DAGLiarNode n) :
    (dagLiarNodeToDAGStep prev nd).clause = nd.record := by
  cases nd with
  | leaf _ => rfl
  | query v i₀ i₁ r =>
      dsimp only [dagLiarNodeToDAGStep]
      split_ifs <;> rfl

private def dagLiarNodesToDAGStepsAux {n : Nat} :
    List (Clause n) → List (DAGLiarNode n) → List (DAGResStep n)
  | _, [] => []
  | prev, nd :: nds =>
      let st := dagLiarNodeToDAGStep prev nd
      st :: dagLiarNodesToDAGStepsAux (prev ++ [nd.record]) nds

private theorem dagLiarNodesToDAGStepsAux_length {n : Nat} (prev : List (Clause n))
    (nds : List (DAGLiarNode n)) :
    (dagLiarNodesToDAGStepsAux prev nds).length = nds.length := by
  induction nds generalizing prev with
  | nil => rfl
  | cons _ _ ih => simp only [dagLiarNodesToDAGStepsAux, List.length_cons, ih]

private theorem dagLiarNodesToDAGStepsAux_getLast? {n : Nat} :
    ∀ (prev : List (Clause n)) (nds : List (DAGLiarNode n)),
      (dagLiarNodesToDAGStepsAux prev nds).getLast?.map DAGResStep.clause =
      nds.getLast?.map DAGLiarNode.record
  | _, [] => rfl
  | prev, [nd] => by
      simp [dagLiarNodesToDAGStepsAux, dagLiarNodeToDAGStep_clause]
  | prev, nd :: nd2 :: rest => by
      have ih := dagLiarNodesToDAGStepsAux_getLast? (prev ++ [nd.record]) (nd2 :: rest)
      simpa [dagLiarNodesToDAGStepsAux, List.getLast?_cons_cons] using ih

private theorem dagLiarNodesToDAGStepsAux_getLast {n : Nat} (prev : List (Clause n))
    (nds : List (DAGLiarNode n)) (hne : nds ≠ []) :
    ((dagLiarNodesToDAGStepsAux prev nds).getLast (fun h => hne (List.eq_nil_of_length_eq_zero (by
      rw [← dagLiarNodesToDAGStepsAux_length prev nds, h]; rfl)))).clause =
    (nds.getLast hne).record := by
  have hne_s : dagLiarNodesToDAGStepsAux prev nds ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by
    rw [← dagLiarNodesToDAGStepsAux_length prev nds, h]; rfl))
  have h1 := List.getLast?_eq_some_getLast hne_s
  have h2 := List.getLast?_eq_some_getLast hne
  have hq := dagLiarNodesToDAGStepsAux_getLast? prev nds
  rw [h1, h2] at hq
  simpa only [Option.map_some, Option.some.injEq] using hq

private theorem dagLiarNodeToDAGStep_valid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {nd : DAGLiarNode n} (hv : nd.isValid cnf prev = true) :
    (dagLiarNodeToDAGStep prev nd).isValid cnf prev = true := by
  cases nd with
  | leaf c => exact hv
  | query v i₀ i₁ r =>
      dsimp only [DAGLiarNode.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
      obtain ⟨⟨⟨h₀, h₁⟩, hsub₀⟩, hsub₁⟩ := hv
      rcases List.getElem?_eq_some_iff.mpr ⟨h₀, rfl⟩ with hget₀
      rcases List.getElem?_eq_some_iff.mpr ⟨h₁, rfl⟩ with hget₁
      have heq₀ : prev.getD i₀ [] = prev[i₀] := by
        rw [List.getD_eq_getElem?_getD, hget₀]; rfl
      have heq₁ : prev.getD i₁ [] = prev[i₁] := by
        rw [List.getD_eq_getElem?_getD, hget₁]; rfl
      dsimp only [dagLiarNodeToDAGStep]
      by_cases hp₀ : ⟨v, true⟩ ∈ prev.getD i₀ []
      · by_cases hp₁ : ⟨v, false⟩ ∈ prev.getD i₁ []
        · simp only [decide_eq_true hp₀, decide_eq_true hp₁, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, DAGResStep.isValid, hget₀, hget₁, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          rw [heq₀] at hp₀ hsub₀
          rw [heq₁] at hp₁ hsub₁
          exact ⟨⟨⟨hp₀, hp₁⟩, hsub₀⟩, hsub₁⟩
        · simp only [decide_eq_true hp₀, decide_eq_false hp₁, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, hget₁, List.all_eq_true,
            decide_eq_true_eq]
          intro lt hlt
          rw [← heq₁] at hlt
          rcases hsub₁ lt hlt with rfl | hmem
          · exact False.elim (hp₁ (heq₁ ▸ hlt))
          · exact hmem
      · simp only [decide_eq_false hp₀, Bool.not_false, ↓reduceIte, DAGResStep.isValid, hget₀,
          List.all_eq_true, decide_eq_true_eq]
        intro lt hlt
        rw [← heq₀] at hlt
        rcases hsub₀ lt hlt with rfl | hmem
        · exact False.elim (hp₀ (heq₀ ▸ hlt))
        · exact hmem

private theorem dagLiarNodesToDAGStepsAux_valid {n : Nat} {cnf : CNF n}
    (nds : List (DAGLiarNode n)) :
    ∀ (prev : List (Clause n)),
      dagLiarNodesValid cnf prev nds = true →
      dagStepsValid cnf prev (dagLiarNodesToDAGStepsAux prev nds) = true := by
  induction nds with
  | nil => intro _ _; rfl
  | cons nd nds ih =>
      intro prev hv
      simp only [dagLiarNodesValid, Bool.and_eq_true] at hv
      simp only [dagLiarNodesToDAGStepsAux, dagStepsValid, Bool.and_eq_true]
      refine ⟨dagLiarNodeToDAGStep_valid hv.1, ?_⟩
      rw [dagLiarNodeToDAGStep_clause]
      exact ih (prev ++ [nd.record]) hv.2

/-- Exact size-preserving compiler from `DAGLiarStrategy cnf` to `DAGResProof cnf`. -/
def dagLiarStrategyToDAGRes {n : Nat} {cnf : CNF n} (D : DAGLiarStrategy cnf) : DAGResProof cnf where
  steps := dagLiarNodesToDAGStepsAux [] D.nodes
  valid := dagLiarNodesToDAGStepsAux_valid D.nodes [] D.valid
  nonempty := fun h => D.nonempty (List.eq_nil_of_length_eq_zero (by
    rw [← dagLiarNodesToDAGStepsAux_length [] D.nodes, h]; rfl))
  last_nil := by
    rw [dagLiarNodesToDAGStepsAux_getLast [] D.nodes D.nonempty]
    exact D.root_empty

/-- `dagLiarStrategyToDAGRes` preserves size identically (`π.size = D.size`). -/
theorem dagLiarStrategyToDAGRes_size {n : Nat} {cnf : CNF n} (D : DAGLiarStrategy cnf) :
    (dagLiarStrategyToDAGRes D).size = D.size :=
  dagLiarNodesToDAGStepsAux_length [] D.nodes

/-- Soundness of minimal-record `DAGLiarStrategy`: existence refutes `cnf` (`[propext, Quot.sound]`). -/
theorem dagLiarStrategy_sound {n : Nat} {cnf : CNF n} (D : DAGLiarStrategy cnf) :
    CNF.Unsatisfiable cnf :=
  dagRes_sound (dagLiarStrategyToDAGRes D)

private structure DAGCompileSt (n : Nat) where
  nodes : List (DAGLiarNode n)
  idxMap : List Nat
  deriving Repr

private def compileDAGStep {n : Nat} (st : DAGCompileSt n) : DAGResStep n → DAGCompileSt n
  | .axiomClause c =>
      { nodes := st.nodes ++ [.leaf c], idxMap := st.idxMap ++ [st.nodes.length] }
  | .weaken idx _ =>
      { nodes := st.nodes, idxMap := st.idxMap ++ [st.idxMap.getD idx 0] }
  | .resolve v iL iR c =>
      let jL := st.idxMap.getD iL 0
      let jR := st.idxMap.getD iR 0
      { nodes := st.nodes ++ [.query v jL jR c], idxMap := st.idxMap ++ [st.nodes.length] }

private theorem dagLiarNodesValid_append {n : Nat} (cnf : CNF n) (nds₁ nds₂ : List (DAGLiarNode n)) :
    ∀ {prev : List (Clause n)},
      dagLiarNodesValid cnf prev (nds₁ ++ nds₂) =
        (dagLiarNodesValid cnf prev nds₁ &&
          dagLiarNodesValid cnf (prev ++ nds₁.map DAGLiarNode.record) nds₂) := by
  induction nds₁ with
  | nil => intro prev; simp [dagLiarNodesValid]
  | cons nd nds ih =>
      intro prev
      simp only [List.cons_append, dagLiarNodesValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem dagStepsValid_comp_step {n : Nat} {cnf : CNF n} (steps : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)) (st : DAGCompileSt n),
      st.idxMap.length = prevC.length →
      dagLiarNodesValid cnf [] st.nodes = true →
      (∀ i < prevC.length, st.idxMap.getD i 0 < st.nodes.length ∧
        ∀ lt ∈ (st.nodes.map DAGLiarNode.record).getD (st.idxMap.getD i 0) [],
          lt ∈ prevC.getD i []) →
      dagStepsValid cnf prevC steps = true →
      let st' := steps.foldl compileDAGStep st
      st'.idxMap.length = prevC.length + steps.length ∧
      st'.nodes.length ≤ st.nodes.length + steps.length ∧
      (prevC.length + steps.length > 0 → st'.nodes ≠ []) ∧
      dagLiarNodesValid cnf [] st'.nodes = true ∧
      (∀ i < prevC.length + steps.length, st'.idxMap.getD i 0 < st'.nodes.length ∧
        ∀ lt ∈ (st'.nodes.map DAGLiarNode.record).getD (st'.idxMap.getD i 0) [],
          lt ∈ (prevC ++ steps.map DAGResStep.clause).getD i []) := by
  induction steps with
  | nil =>
      intro prevC st hlen hv hmap _
      simp only [List.foldl_nil, List.map_nil, List.append_nil, List.length_nil, Nat.add_zero]
      refine ⟨hlen, Nat.le_refl _, ?_, hv, fun i hi => hmap i hi⟩
      intro hpos
      cases hnd : st.nodes with
      | nil =>
          have hi := (hmap 0 (by simpa using hpos)).1
          rw [hnd] at hi; simp at hi
      | cons _ _ => exact fun h => by cases h
  | cons s ss ih =>
      intro prevC st hlen hv hmap hdv
      simp only [dagStepsValid, Bool.and_eq_true] at hdv
      let st1 := compileDAGStep st s
      let prevC1 := prevC ++ [s.clause]
      have hlen1 : st1.idxMap.length = prevC1.length := by
        cases s <;> simp [st1, compileDAGStep, prevC1, hlen]
      have hnodes1 : st1.nodes.length ≤ st.nodes.length + 1 := by
        cases s <;> simp [st1, compileDAGStep]
      have getD_append_lt : ∀ {α : Type} {xs ys : List α} {i : Nat} {d : α},
          i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
        intro α xs ys i d hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
      have getD_append_eq : ∀ {α : Type} (xs ys : List α) (d : α),
          (xs ++ ys).getD xs.length d = ys.getD 0 d := by
        intro α xs ys d
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getD_eq_getElem?_getD]
      have hv1 : dagLiarNodesValid cnf [] st1.nodes = true := by
        cases s with
        | axiomClause c =>
            dsimp only [st1, compileDAGStep]
            rw [dagLiarNodesValid_append, hv, Bool.true_and, List.nil_append]
            dsimp only [DAGResStep.isValid] at hdv
            simp [dagLiarNodesValid, DAGLiarNode.isValid, decide_eq_true_eq] at hdv ⊢
            exact hdv.1
        | weaken _ _ => exact hv
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hdv
            rcases hL : prevC[iL]? with _ | cL
            · rw [hL] at hdv; cases hdv.1
            · rcases hR : prevC[iR]? with _ | cR
              · rw [hL, hR] at hdv; cases hdv.1
              · rw [hL, hR] at hdv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hdv
                have hiL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hR).1
                have hcL_eq : prevC.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL]; rfl
                have hcR_eq : prevC.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR]; rfl
                obtain ⟨hjL_lt, hsubL⟩ := hmap iL hiL
                obtain ⟨hjR_lt, hsubR⟩ := hmap iR hiR
                dsimp only [st1, compileDAGStep]
                rw [dagLiarNodesValid_append, hv, Bool.true_and, List.nil_append]
                simp only [dagLiarNodesValid, Bool.and_true, DAGLiarNode.isValid, Bool.and_eq_true,
                  decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.length_map]
                refine ⟨⟨⟨hjL_lt, hjR_lt⟩, ?_⟩, ?_⟩
                · intro lt hlt
                  have h1 := hsubL lt hlt
                  rw [hcL_eq] at h1
                  exact hdv.1.1.2 lt h1
                · intro lt hlt
                  have h1 := hsubR lt hlt
                  rw [hcR_eq] at h1
                  exact hdv.1.2 lt h1
      have hmap1 : ∀ i < prevC1.length, st1.idxMap.getD i 0 < st1.nodes.length ∧
          ∀ lt ∈ (st1.nodes.map DAGLiarNode.record).getD (st1.idxMap.getD i 0) [],
            lt ∈ prevC1.getD i [] := by
        intro i hi
        simp only [prevC1, List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevC.length
        · have heqP : prevC1.getD i [] = prevC.getD i [] := getD_append_lt hlt
          rw [heqP]
          cases s with
          | axiomClause c =>
              dsimp only [st1, compileDAGStep]
              rw [getD_append_lt (by rw [hlen]; exact hlt), List.map_append,
                getD_append_lt (by rw [List.length_map]; exact (hmap i hlt).1)]
              exact ⟨Nat.lt_of_lt_of_le (hmap i hlt).1 (by simp), (hmap i hlt).2⟩
          | weaken _ _ =>
              dsimp only [st1, compileDAGStep]
              rw [getD_append_lt (by rw [hlen]; exact hlt)]
              exact hmap i hlt
          | resolve v iL iR c =>
              dsimp only [st1, compileDAGStep]
              rw [getD_append_lt (by rw [hlen]; exact hlt), List.map_append,
                getD_append_lt (by rw [List.length_map]; exact (hmap i hlt).1)]
              exact ⟨Nat.lt_of_lt_of_le (hmap i hlt).1 (by simp), (hmap i hlt).2⟩
        · have hieq : i = prevC.length := by omega
          subst hieq
          have heqP : prevC1.getD prevC.length [] = s.clause := getD_append_eq prevC [s.clause] []
          rw [heqP]
          cases s with
          | axiomClause c =>
              dsimp only [st1, compileDAGStep]
              rw [← hlen, getD_append_eq]
              have hg0 : ([st.nodes.length] : List Nat).getD 0 0 = st.nodes.length := rfl
              rw [hg0, List.length_append, List.length_singleton,
                List.map_append, ← List.length_map (f := DAGLiarNode.record), getD_append_eq]
              exact ⟨Nat.lt_succ_self _, fun _ h => h⟩
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hdv
              rcases hget : prevC[idx]? with _ | c₀
              · rw [hget] at hdv; cases hdv.1
              · rw [hget] at hdv
                have hidx : idx < prevC.length := (List.getElem?_eq_some_iff.mp hget).1
                have hc₀ : prevC.getD idx [] = c₀ := by rw [List.getD_eq_getElem?_getD, hget]; rfl
                obtain ⟨hidx_lt, hsub_idx⟩ := hmap idx hidx
                dsimp only [st1, compileDAGStep]
                rw [← hlen, getD_append_eq]
                refine ⟨hidx_lt, fun lt hlt_m => ?_⟩
                have h1 := hsub_idx lt hlt_m
                rw [hc₀] at h1
                exact of_decide_eq_true (List.all_eq_true.mp hdv.1 lt h1)
          | resolve v iL iR c =>
              dsimp only [st1, compileDAGStep]
              rw [← hlen, getD_append_eq]
              have hg0 : ([st.nodes.length] : List Nat).getD 0 0 = st.nodes.length := rfl
              rw [hg0, List.length_append, List.length_singleton,
                List.map_append, ← List.length_map (f := DAGLiarNode.record), getD_append_eq]
              exact ⟨Nat.lt_succ_self _, fun _ h => h⟩
      obtain ⟨ih_len, ih_nodes, ih_ne, ih_v, ih_map⟩ := ih prevC1 st1 hlen1 hv1 hmap1 hdv.2
      dsimp only [st1, prevC1] at ih_len ih_nodes ih_ne ih_v ih_map
      rw [List.length_append, List.length_singleton] at ih_len ih_ne ih_map
      simp only [List.foldl_cons, List.length_cons, List.map_cons]
      refine ⟨by rw [ih_len]; omega, Nat.le_trans ih_nodes (by dsimp only [st1] at hnodes1; omega),
        fun _ => ih_ne (by omega), ih_v, fun i hi => ?_⟩
      simpa only [List.append_assoc, List.singleton_append] using ih_map i (by omega)

/-- Compile any `DAGResProof cnf` into a minimal-record `DAGLiarStrategy cnf` of size `≤ π.size`. -/
def dagResToDAGLiarStrategy {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : DAGLiarStrategy cnf :=
  let st := π.steps.foldl compileDAGStep ⟨[], []⟩
  have hspec := dagStepsValid_comp_step π.steps [] ⟨[], []⟩ rfl rfl (fun _ h => by cases h) π.valid
  have hne : st.nodes ≠ [] := hspec.2.2.1 (by simp [List.length_pos_of_ne_nil π.nonempty])
  let k := π.steps.length - 1
  have hk : k < π.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
  have hlast_map := hspec.2.2.2.2 k (by simpa using hk)
  -- The final step produces `[]`, and `st.idxMap.getD k 0` points to the root record (`[]`);
  -- we append a leaf/copy or note `st.nodes` already ends at `[]` unless `last` was `weaken`.
  -- Wait: if the last step was `weaken`, `st.nodes.getLast` could be a non-empty ancestor `c₀ ⊆ []`,
  -- which forces `c₀ = []`! So EITHER way `st.nodes.getLast` is `[]` (wait: unless an unused node was
  -- pushed AFTER `c₀`? No! `compileDAGStep` only pushes on `axiomClause`/`resolve`, so the last push
  -- could be before the last `weaken`, OR we inspect the clause of `st.nodes.getLast`? No, unused nodes
  -- could exist after `j` if `steps` has dead code!).
  -- Actually, if `st.nodes.getLast` might be dead code, we just take `st.nodes.take (st.idxMap.getD k 0 + 1)`!
  let rIdx := st.idxMap.getD k 0
  have hrIdx : rIdx < st.nodes.length := hlast_map.1
  let nodes := st.nodes.take (rIdx + 1)
  have htake_ne : nodes ≠ [] := fun h => by
    have hl := congrArg List.length h
    rw [List.length_take, List.length_nil] at hl
    omega
  have hv_take : dagLiarNodesValid cnf [] nodes = true := by
    have hsplit : st.nodes = nodes ++ st.nodes.drop (rIdx + 1) := (List.take_append_drop (rIdx + 1) st.nodes).symm
    have hv := hspec.2.2.2.1
    rw [hsplit, dagLiarNodesValid_append, Bool.and_eq_true] at hv
    exact hv.1
  have hroot_nil : (nodes.getLast htake_ne).record = [] := by
    have hrec_nil : (st.nodes.map DAGLiarNode.record).getD rIdx [] = [] := by
      have hsub := hlast_map.2
      have hget_last : (π.steps.map DAGResStep.clause).getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map]
        have hg : π.steps[k]? = some (π.steps.getLast π.nonempty) := by
          dsimp only [k]; rw [List.getLast_eq_getElem π.nonempty]; exact List.getElem?_eq_getElem hk
        rw [hg]; exact π.last_nil
      rw [List.nil_append] at hsub
      rw [hget_last] at hsub
      cases hr : (st.nodes.map DAGLiarNode.record).getD rIdx [] with
      | nil => rfl
      | cons lt _ => exact False.elim (nomatch (hsub lt (hr ▸ List.mem_cons_self)))
    have hget_node : nodes.getLast htake_ne = st.nodes[rIdx] := by
      rw [List.getLast_eq_getElem]
      have hlen : nodes.length = rIdx + 1 := by
        dsimp only [nodes]; rw [List.length_take]; omega
      simp only [nodes, List.getElem_take, hlen, Nat.add_sub_cancel]
    rw [hget_node]
    have hget_rec : (st.nodes.map DAGLiarNode.record).getD rIdx [] = st.nodes[rIdx].record := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrIdx]; rfl
    rwa [← hget_rec]
  { nodes := nodes
    valid := hv_take
    nonempty := htake_ne
    root_empty := hroot_nil }

/-- `dagResToDAGLiarStrategy` produces a DAG strategy of size at most `π.size`. -/
theorem dagResToDAGLiarStrategy_size_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToDAGLiarStrategy π).size ≤ π.size := by
  have hspec := dagStepsValid_comp_step π.steps [] ⟨[], []⟩ rfl rfl (fun _ h => by cases h) π.valid
  dsimp only [dagResToDAGLiarStrategy, DAGLiarStrategy.size, DAGResProof.size]
  rw [List.length_take]
  exact Nat.le_trans (Nat.min_le_right _ _) (by simpa using hspec.2.1)

/-- **Exact Game–DAG Duality (`DAGLiarStrategy ↔ DAGRes`, `[propext, Quot.sound]`):**
Minimal-record DAG Skeptic strategies and general `DAGResProof` refutations have the exact same
optimal size on every unsatisfiable CNF. -/
theorem dagLiarStrategy_equiv_dagRes {n : Nat} (cnf : CNF n) :
    (∀ D : DAGLiarStrategy cnf, ∃ π : DAGResProof cnf, π.size = D.size) ∧
    (∀ π : DAGResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size) :=
  ⟨fun D => ⟨dagLiarStrategyToDAGRes D, dagLiarStrategyToDAGRes_size D⟩,
   fun π => ⟨dagResToDAGLiarStrategy π, dagResToDAGLiarStrategy_size_le π⟩⟩

/-- Pool Resolution refutations compile into minimal-record `DAGLiarStrategy` of size `≤ π.size`. -/
theorem poolRes_to_dagLiarStrategy {n : Nat} {cnf : CNF n} (π : PoolResProof cnf) :
    ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size :=
  ⟨dagResToDAGLiarStrategy (poolResToDAGRes π),
    Nat.le_trans (dagResToDAGLiarStrategy_size_le _) (Nat.le_of_eq (poolResToDAGRes_size π))⟩

/-- Regular Resolution refutations (equivalently `SearchROBP`) compile into minimal-record
`DAGLiarStrategy` of size `≤ π.size`. -/
theorem regularRes_to_dagLiarStrategy {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) :
    ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size :=
  ⟨dagResToDAGLiarStrategy (regularRes_to_dagRes π),
    dagResToDAGLiarStrategy_size_le _⟩

/-! ## Section 3: Bounded-Depth `AC⁰_d` Game Duality & `O(log S)` Extraction -/

/-- Exact cut-nesting depth of a `TreeLK0` derivation (counts `.cut` nodes along paths). -/
def treeLK0CutDepth : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL => 0
  | _, _, .struct _ _ _ _ s
  | _, _, .negL _ s | _, _, .negR _ s
  | _, _, .andL1 _ _ s | _, _, .andL2 _ _ s
  | _, _, .orR1 _ _ s | _, _, .orR2 _ _ s
  | _, _, .impR _ _ s => treeLK0CutDepth s
  | _, _, .cut _ s₁ s₂ => 1 + max (treeLK0CutDepth s₁) (treeLK0CutDepth s₂)
  | _, _, .andR _ _ s₁ s₂
  | _, _, .orL _ _ s₁ s₂
  | _, _, .impL _ _ s₁ s₂ => max (treeLK0CutDepth s₁) (treeLK0CutDepth s₂)

/-- Logical inference depth of a `TreeLK0` derivation (ignores structural weakening `struct`). -/
def treeLK0InferDepth : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL => 0
  | _, _, .struct _ _ _ _ s => treeLK0InferDepth s
  | _, _, .negL _ s | _, _, .negR _ s
  | _, _, .andL1 _ _ s | _, _, .andL2 _ _ s
  | _, _, .orR1 _ _ s | _, _, .orR2 _ _ s
  | _, _, .impR _ _ s => 1 + treeLK0InferDepth s
  | _, _, .cut _ s₁ s₂
  | _, _, .andR _ _ s₁ s₂
  | _, _, .orL _ _ s₁ s₂
  | _, _, .impL _ _ s₁ s₂ => 1 + max (treeLK0InferDepth s₁) (treeLK0InferDepth s₂)

/-- Maximum alternation depth over all formulas active in a `TreeLK0` derivation. -/
def treeLK0MaxAltDepth : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax φ => φ.altDepth
  | _, _, .botL => 0
  | _, _, .struct _ _ _ _ s => treeLK0MaxAltDepth s
  | _, _, .cut θ s₁ s₂ => max θ.altDepth (max (treeLK0MaxAltDepth s₁) (treeLK0MaxAltDepth s₂))
  | _, _, .negL α s | _, _, .negR α s => max (Form.neg α).altDepth (treeLK0MaxAltDepth s)
  | _, _, .andL1 α β s | _, _, .andL2 α β s => max (Form.and α β).altDepth (treeLK0MaxAltDepth s)
  | _, _, .andR α β s₁ s₂ =>
      max (Form.and α β).altDepth (max (treeLK0MaxAltDepth s₁) (treeLK0MaxAltDepth s₂))
  | _, _, .orL α β s₁ s₂ =>
      max (Form.or α β).altDepth (max (treeLK0MaxAltDepth s₁) (treeLK0MaxAltDepth s₂))
  | _, _, .orR1 α β s | _, _, .orR2 α β s => max (Form.or α β).altDepth (treeLK0MaxAltDepth s)
  | _, _, .impL α β s₁ s₂ =>
      max (Form.imp α β).altDepth (max (treeLK0MaxAltDepth s₁) (treeLK0MaxAltDepth s₂))
  | _, _, .impR α β s => max (Form.imp α β).altDepth (treeLK0MaxAltDepth s)

/-- Maximum AST formula size over all formulas active in a `TreeLK0` derivation. -/
def treeLK0MaxActiveSize : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax φ => φ.size
  | _, _, .botL => 1
  | _, _, .struct _ _ _ _ s => treeLK0MaxActiveSize s
  | _, _, .cut θ s₁ s₂ => max θ.size (max (treeLK0MaxActiveSize s₁) (treeLK0MaxActiveSize s₂))
  | _, _, .negL α s | _, _, .negR α s => max (Form.neg α).size (treeLK0MaxActiveSize s)
  | _, _, .andL1 α β s | _, _, .andL2 α β s => max (Form.and α β).size (treeLK0MaxActiveSize s)
  | _, _, .andR α β s₁ s₂ =>
      max (Form.and α β).size (max (treeLK0MaxActiveSize s₁) (treeLK0MaxActiveSize s₂))
  | _, _, .orL α β s₁ s₂ =>
      max (Form.or α β).size (max (treeLK0MaxActiveSize s₁) (treeLK0MaxActiveSize s₂))
  | _, _, .orR1 α β s | _, _, .orR2 α β s => max (Form.or α β).size (treeLK0MaxActiveSize s)
  | _, _, .impL α β s₁ s₂ =>
      max (Form.imp α β).size (max (treeLK0MaxActiveSize s₁) (treeLK0MaxActiveSize s₂))
  | _, _, .impR α β s => max (Form.imp α β).size (treeLK0MaxActiveSize s)

/-- Maximum alternation depth across formulas present in `τ : LiarState`. -/
def stateMaxAltDepth : LiarState → Nat
  | [] => 0
  | (ψ, _) :: τ => max ψ.altDepth (stateMaxAltDepth τ)

/-- Maximum alternation depth across a list of formulas `hyps`. -/
def listMaxAltDepth : List Form → Nat
  | [] => 0
  | φ :: φs => max φ.altDepth (listMaxAltDepth φs)

@[simp] private theorem stateMaxAltDepth_initState (hyps : List Form) :
    stateMaxAltDepth (initState hyps) = listMaxAltDepth hyps := by
  induction hyps with
  | nil => rfl
  | cons φ φs ih =>
      simp only [initState, List.map_cons, stateMaxAltDepth, listMaxAltDepth] at ih ⊢
      exact congrArg (max φ.altDepth) ih

private theorem altDepth_le_stateMaxAltDepth {ψ : Form} {b : Bool} {τ : LiarState}
    (h : (ψ, b) ∈ τ) : ψ.altDepth ≤ stateMaxAltDepth τ := by
  induction τ with
  | nil => cases h
  | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

private theorem size_le_stateMaxSize' {ψ : Form} {b : Bool} {τ : LiarState}
    (h : (ψ, b) ∈ τ) : ψ.size ≤ stateMaxSize τ := by
  induction τ with
  | nil => cases h
  | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

private theorem lieWitness_to_treeLK0_depth_bounds (τ : LiarState) (w : LieWitness τ) :
    treeLK0CutDepth (lieWitness_to_treeLK0 τ w) = 0 ∧
    treeLK0InferDepth (lieWitness_to_treeLK0 τ w) ≤ 1 ∧
    treeLK0MaxAltDepth (lieWitness_to_treeLK0 τ w) ≤ stateMaxAltDepth τ ∧
    treeLK0MaxActiveSize (lieWitness_to_treeLK0 τ w) ≤ stateMaxSize τ + 1 := by
  cases w with
  | clash ψ ht _ =>
      have ha := altDepth_le_stateMaxAltDepth ht
      have hs := size_le_stateMaxSize' ht
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize]
      exact ⟨rfl, Nat.zero_le 1, ha, by omega⟩
  | botTrue _ =>
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize]
      exact ⟨rfl, Nat.zero_le 1, Nat.zero_le _, by omega⟩
  | negSame α b hn _ =>
      have ha := altDepth_le_stateMaxAltDepth hn
      have hs := size_le_stateMaxSize' hn
      cases b <;> (
        dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
          treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.altDepth_neg, Form.size] at ha hs ⊢
        exact ⟨rfl, by omega, by omega, by omega⟩)
  | andTrueLeft α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have hal := Form.altDepth_left_le_and α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | andTrueRight α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have har := Form.altDepth_right_le_and α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | andFalse α β hab _ _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have hal := Form.altDepth_left_le_and α β
      have har := Form.altDepth_right_le_and α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | orTrue α β hab _ _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have hal := Form.altDepth_left_le_or α β
      have har := Form.altDepth_right_le_or α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | orFalseLeft α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have hal := Form.altDepth_left_le_or α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | orFalseRight α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      have har := Form.altDepth_right_le_or α β
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | impTrue α β hab _ _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.altDepth_imp, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | impFalseLeft α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.altDepth_imp, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩
  | impFalseRight α β hab _ =>
      have ha := altDepth_le_stateMaxAltDepth hab
      have hs := size_le_stateMaxSize' hab
      dsimp only [lieWitness_to_treeLK0, treeLK0CutDepth, treeLK0InferDepth,
        treeLK0MaxAltDepth, treeLK0MaxActiveSize, Form.altDepth_imp, Form.size] at ha hs ⊢
      exact ⟨rfl, by omega, by omega, by omega⟩

private theorem proverTree_to_treeLK0_depth_bounds :
    ∀ (T : ProverTree) (τ : LiarState) (hw : T.WinsFrom τ),
      treeLK0CutDepth (proverTree_to_treeLK0 T τ hw) = T.rounds ∧
      treeLK0InferDepth (proverTree_to_treeLK0 T τ hw) ≤ T.rounds + 1 ∧
      treeLK0MaxAltDepth (proverTree_to_treeLK0 T τ hw) ≤ max (stateMaxAltDepth τ) T.maxAltDepth ∧
      treeLK0MaxActiveSize (proverTree_to_treeLK0 T τ hw) ≤ max (stateMaxSize τ) T.maxFormSize + 1
  | .leaf, τ, hw => by
      obtain ⟨hc, hi, ha, hs⟩ := lieWitness_to_treeLK0_depth_bounds τ (extractLieWitness τ hw)
      dsimp only [proverTree_to_treeLK0, ProverTree.rounds, ProverTree.maxAltDepth,
        ProverTree.maxFormSize]
      exact ⟨hc, hi, Nat.le_trans ha (Nat.le_max_left _ _),
        Nat.le_trans hs (Nat.succ_le_succ (Nat.le_max_left _ _))⟩
  | .query θ t₀ t₁, τ, hw => by
      obtain ⟨hc₀, hi₀, ha₀, hs₀⟩ := proverTree_to_treeLK0_depth_bounds t₀ ((θ, false) :: τ) hw.1
      obtain ⟨hc₁, hi₁, ha₁, hs₁⟩ := proverTree_to_treeLK0_depth_bounds t₁ ((θ, true) :: τ) hw.2
      let s₀ : TreeLK0 (trueForms τ) (θ :: falseForms τ) := proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1
      let s₁ : TreeLK0 (θ :: trueForms τ) (falseForms τ) := proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2
      have hc0' : treeLK0CutDepth s₀ = t₀.rounds := hc₀
      have hc1' : treeLK0CutDepth s₁ = t₁.rounds := hc₁
      have hi0' : treeLK0InferDepth s₀ ≤ t₀.rounds + 1 := hi₀
      have hi1' : treeLK0InferDepth s₁ ≤ t₁.rounds + 1 := hi₁
      have ha0' : treeLK0MaxAltDepth s₀ ≤ max (stateMaxAltDepth ((θ, false) :: τ)) t₀.maxAltDepth := ha₀
      have ha1' : treeLK0MaxAltDepth s₁ ≤ max (stateMaxAltDepth ((θ, true) :: τ)) t₁.maxAltDepth := ha₁
      have hs0' : treeLK0MaxActiveSize s₀ ≤ max (stateMaxSize ((θ, false) :: τ)) t₀.maxFormSize + 1 := hs₀
      have hs1' : treeLK0MaxActiveSize s₁ ≤ max (stateMaxSize ((θ, true) :: τ)) t₁.maxFormSize + 1 := hs₁
      change treeLK0CutDepth (.cut θ s₀ s₁) = 1 + max t₀.rounds t₁.rounds ∧
        treeLK0InferDepth (.cut θ s₀ s₁) ≤ (1 + max t₀.rounds t₁.rounds) + 1 ∧
        treeLK0MaxAltDepth (.cut θ s₀ s₁) ≤
          max (stateMaxAltDepth τ) (max θ.altDepth (max t₀.maxAltDepth t₁.maxAltDepth)) ∧
        treeLK0MaxActiveSize (.cut θ s₀ s₁) ≤
          max (stateMaxSize τ) (max θ.size (max t₀.maxFormSize t₁.maxFormSize)) + 1
      dsimp only [treeLK0CutDepth, treeLK0InferDepth, treeLK0MaxAltDepth, treeLK0MaxActiveSize]
      dsimp only [stateMaxAltDepth, stateMaxSize] at ha0' ha1' hs0' hs1'
      refine ⟨by rw [hc0', hc1'], ?_, ?_, ?_⟩
      · clear * - hi0' hi1'; omega
      · have hd₀ : max (max θ.altDepth (stateMaxAltDepth τ)) t₀.maxAltDepth ≤
            max (stateMaxAltDepth τ) (max θ.altDepth (max t₀.maxAltDepth t₁.maxAltDepth)) :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
            Nat.le_max_left _ _⟩,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
        have hd₁ : max (max θ.altDepth (stateMaxAltDepth τ)) t₁.maxAltDepth ≤
            max (stateMaxAltDepth τ) (max θ.altDepth (max t₀.maxAltDepth t₁.maxAltDepth)) :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
            Nat.le_max_left _ _⟩,
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
          Nat.max_le.mpr ⟨Nat.le_trans ha0' hd₀, Nat.le_trans ha1' hd₁⟩⟩
      · have hs_le₀ : max (max θ.size (stateMaxSize τ)) t₀.maxFormSize ≤
            max (stateMaxSize τ) (max θ.size (max t₀.maxFormSize t₁.maxFormSize)) :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
            Nat.le_max_left _ _⟩,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
        have hs_le₁ : max (max θ.size (stateMaxSize τ)) t₁.maxFormSize ≤
            max (stateMaxSize τ) (max θ.size (max t₀.maxFormSize t₁.maxFormSize)) :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
            Nat.le_max_left _ _⟩,
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (Nat.le_succ _),
          Nat.max_le.mpr ⟨Nat.le_trans hs0' (Nat.succ_le_succ hs_le₀),
            Nat.le_trans hs1' (Nat.succ_le_succ hs_le₁)⟩⟩

private theorem lieWitness_to_treeLK0_nodes_size (τ : LiarState) (w : LieWitness τ) :
    (lieWitness_to_treeLK0 τ w).nodes ≤ 6 ∧
    (lieWitness_to_treeLK0 τ w).activeFormSize ≤ 6 * (stateMaxSize τ + 1) := by
  cases w with
  | clash ψ ht _ =>
      have hs := size_le_stateMaxSize' ht
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.activeFormSize]
      exact ⟨by omega, by omega⟩
  | botTrue _ =>
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.activeFormSize]
      exact ⟨by omega, by omega⟩
  | negSame α b hn _ =>
      have hs := size_le_stateMaxSize' hn
      cases b <;> (
        dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.activeFormSize, Form.size] at hs ⊢
        exact ⟨by omega, by omega⟩)
  | andTrueLeft α β hab _ | andTrueRight α β hab _
  | orFalseLeft α β hab _ | orFalseRight α β hab _ =>
      have hs := size_le_stateMaxSize' hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.activeFormSize, Form.size] at hs ⊢
      exact ⟨by omega, by omega⟩
  | andFalse α β hab _ _ | orTrue α β hab _ _
  | impTrue α β hab _ _ | impFalseLeft α β hab _ | impFalseRight α β hab _ =>
      have hs := size_le_stateMaxSize' hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.activeFormSize, Form.size] at hs ⊢
      exact ⟨by omega, by omega⟩

private theorem proverTree_to_treeLK0_nodes_sub_one :
    ∀ (T : ProverTree) (τ : LiarState) (hw : T.WinsFrom τ),
      (proverTree_to_treeLK0 T τ hw).nodes ≤ 7 * T.leaves - 1 ∧
      (proverTree_to_treeLK0 T τ hw).activeFormSize ≤
        (7 * T.leaves - 1) * (max (stateMaxSize τ) T.maxFormSize + 1)
  | .leaf, τ, hw => by
      obtain ⟨hn, hs⟩ := lieWitness_to_treeLK0_nodes_size τ (extractLieWitness τ hw)
      dsimp only [proverTree_to_treeLK0, ProverTree.leaves, ProverTree.maxFormSize]
      exact ⟨hn, Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_max_left _ _)))⟩
  | .query θ t₀ t₁, τ, hw => by
      obtain ⟨hn₀, hs₀⟩ := proverTree_to_treeLK0_nodes_sub_one t₀ ((θ, false) :: τ) hw.1
      obtain ⟨hn₁, hs₁⟩ := proverTree_to_treeLK0_nodes_sub_one t₁ ((θ, true) :: τ) hw.2
      have hp₀ := t₀.leaves_pos; have hp₁ := t₁.leaves_pos
      let s₀ : TreeLK0 (trueForms τ) (θ :: falseForms τ) := proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1
      let s₁ : TreeLK0 (θ :: trueForms τ) (falseForms τ) := proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2
      have hn0' : s₀.nodes ≤ 7 * t₀.leaves - 1 := hn₀
      have hn1' : s₁.nodes ≤ 7 * t₁.leaves - 1 := hn₁
      have hs0' :
          s₀.activeFormSize ≤ (7 * t₀.leaves - 1) * (max (stateMaxSize ((θ, false) :: τ)) t₀.maxFormSize + 1) := hs₀
      have hs1' :
          s₁.activeFormSize ≤ (7 * t₁.leaves - 1) * (max (stateMaxSize ((θ, true) :: τ)) t₁.maxFormSize + 1) := hs₁
      let M0 := max (stateMaxSize τ) (ProverTree.query θ t₀ t₁).maxFormSize
      let M := M0 + 1
      have hτ : stateMaxSize τ ≤ M0 := Nat.le_max_left _ _
      have hθ : θ.size ≤ M0 :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have ht₀ : t₀.maxFormSize ≤ M0 :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
      have ht₁ : t₁.maxFormSize ≤ M0 :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
      have hM₀ : max (stateMaxSize ((θ, false) :: τ)) t₀.maxFormSize + 1 ≤ M :=
        Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hθ, hτ⟩, ht₀⟩)
      have hM₁ : max (stateMaxSize ((θ, true) :: τ)) t₁.maxFormSize + 1 ≤ M :=
        Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hθ, hτ⟩, ht₁⟩)
      have hb₀ : s₀.activeFormSize ≤ (7 * t₀.leaves - 1) * M :=
        Nat.le_trans hs0' (Nat.mul_le_mul_left _ hM₀)
      have hb₁ : s₁.activeFormSize ≤ (7 * t₁.leaves - 1) * M :=
        Nat.le_trans hs1' (Nat.mul_le_mul_left _ hM₁)
      change (TreeLK0.cut θ s₀ s₁).nodes ≤ 7 * (t₀.leaves + t₁.leaves) - 1 ∧
        (TreeLK0.cut θ s₀ s₁).activeFormSize ≤ (7 * (t₀.leaves + t₁.leaves) - 1) * M
      dsimp only [TreeLK0.nodes, TreeLK0.activeFormSize]
      refine ⟨by clear * - hn0' hn1' hp₀ hp₁; omega, ?_⟩
      have hsum : 1 + (7 * t₀.leaves - 1) + (7 * t₁.leaves - 1) =
          7 * (t₀.leaves + t₁.leaves) - 1 := by omega
      calc θ.size + s₀.activeFormSize + s₁.activeFormSize
          ≤ 1 * M + (7 * t₀.leaves - 1) * M + (7 * t₁.leaves - 1) * M := by
              rw [Nat.one_mul]; have : θ.size ≤ M := Nat.le_trans hθ (Nat.le_succ _)
              exact Nat.add_le_add (Nat.add_le_add this hb₀) hb₁
        _ = (1 + (7 * t₀.leaves - 1) + (7 * t₁.leaves - 1)) * M := by rw [Nat.add_mul, Nat.add_mul]
        _ = (7 * (t₀.leaves + t₁.leaves) - 1) * M := by rw [hsum]

/-- **Forward Bounded-Depth Game → Tree-`AC⁰_d-Frege` Compiler (`[propext, Quot.sound]`):**
Every `r`-round winning `ProverTree` in `QueryClass.boundedDepth d S` from `initState hyps`
compiles into a tree-like Gentzen refutation `π : TreeLK0 hyps []` of cut-depth `≤ r`,
inference depth `≤ r + 1`, alternation depth `≤ max (listMaxAltDepth hyps) d`, and active
formula size `≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1)`. -/
theorem proverTree_to_treeAC0Frege (hyps : List Form) (d S r : Nat) (T : ProverTree)
    (hr : T.rounds ≤ r) (hq : T.AllQueries (QueryClass.boundedDepth d S).Allowed)
    (hw : T.WinsFrom (initState hyps)) :
    ∃ π : TreeLK0 hyps [],
      treeLK0CutDepth π ≤ r ∧
      treeLK0InferDepth π ≤ r + 1 ∧
      treeLK0MaxAltDepth π ≤ max (listMaxAltDepth hyps) d ∧
      π.nodes ≤ 7 * 2 ^ r ∧
      π.activeFormSize ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1) := by
  have hmaxD : T.maxAltDepth ≤ d := by
    clear hr hw
    induction T with
    | leaf => exact Nat.zero_le d
    | query θ _ _ ih₀ ih₁ =>
        dsimp only [ProverTree.maxAltDepth]
        exact Nat.max_le.mpr ⟨hq.1.1, Nat.max_le.mpr ⟨ih₀ hq.2.1, ih₁ hq.2.2⟩⟩
  have hmaxS : T.maxFormSize ≤ S := by
    clear hr hw hmaxD
    induction T with
    | leaf => exact Nat.zero_le S
    | query θ _ _ ih₀ ih₁ =>
        dsimp only [ProverTree.maxFormSize]
        exact Nat.max_le.mpr ⟨hq.1.2, Nat.max_le.mpr ⟨ih₀ hq.2.1, ih₁ hq.2.2⟩⟩
  let π₀ := proverTree_to_treeLK0 T (initState hyps) hw
  let π : TreeLK0 hyps [] :=
    .struct hyps [] (fun _ hx => (initState_cedents hyps).1 ▸ hx)
      (fun _ hx => (initState_cedents hyps).2.1 ▸ hx) π₀
  have hleaves : T.leaves ≤ 2 ^ r :=
    Nat.le_trans T.leaves_le_two_pow_rounds (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨hc, hi, ha, _⟩ := proverTree_to_treeLK0_depth_bounds T (initState hyps) hw
  obtain ⟨hn₀, hs₀⟩ := proverTree_to_treeLK0_nodes_sub_one T (initState hyps) hw
  rw [stateMaxAltDepth_initState] at ha
  rw [(initState_cedents hyps).2.2] at hs₀
  have hpos := T.leaves_pos
  have hM1 : 1 ≤ max (listMaxFormSize hyps) S + 1 := by omega
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [π, treeLK0CutDepth, π₀]; omega
  · dsimp only [π, treeLK0InferDepth, π₀]; omega
  · dsimp only [π, treeLK0MaxAltDepth, π₀]; omega
  · dsimp only [π, TreeLK0.nodes, π₀]; omega
  · dsimp only [π, TreeLK0.activeFormSize, π₀]
    have h1 : max (listMaxFormSize hyps) T.maxFormSize + 1 ≤ max (listMaxFormSize hyps) S + 1 := by omega
    have hs₁ := Nat.le_trans hs₀ (Nat.mul_le_mul_left _ h1)
    have hsum : 1 + (7 * T.leaves - 1) = 7 * T.leaves := by omega
    calc 1 + (proverTree_to_treeLK0 T (initState hyps) hw).activeFormSize
        ≤ 1 * (max (listMaxFormSize hyps) S + 1) +
            (7 * T.leaves - 1) * (max (listMaxFormSize hyps) S + 1) := by omega
      _ = (1 + (7 * T.leaves - 1)) * (max (listMaxFormSize hyps) S + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 7 * T.leaves * (max (listMaxFormSize hyps) S + 1) := by rw [hsum]
      _ ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hleaves)

/-- **Line-Based `AC⁰`-Frege Bound for Bounded-Depth Games:**
Every `r`-round winning `ProverTree` in `QueryClass.boundedDepth d S` from `cnfInitState cnf`
compiles into a pure `AC0FregeRefutation cnf (max d 1)` of `symbolSize` at most
`64 * 2 ^ r * (r + 4) * (max S (3 * maxClauseLen cnf + 2) + 8) ^ 2`. -/
theorem skeptic_wins_boundedDepth_to_ac0Frege {n : Nat} (cnf : CNF n) (d S r : Nat)
    (T : ProverTree) (hr : T.rounds ≤ r)
    (hq : T.AllQueries (QueryClass.boundedDepth d S).Allowed)
    (hw : T.WinsFrom (cnfInitState cnf)) :
    ∃ π : AC0FregeRefutation cnf (max d 1),
      π.symbolSize ≤ 64 * 2 ^ r * (r + 4) * (max S (3 * maxClauseLen cnf + 2) + 8) ^ 2 := by
  obtain ⟨π, hπ⟩ := proverTree_to_ac0Frege_refutation cnf d S T hq hw
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have hleaves : T.leaves ≤ 2 ^ r :=
    Nat.le_trans T.leaves_le_two_pow_rounds (Nat.pow_le_pow_right (by decide) hr)
  have h1 : 64 * T.leaves * (T.rounds + 4) ≤ 64 * 2 ^ r * (r + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 64 hleaves) (by omega)
  exact Nat.mul_le_mul_right _ h1

/-- **Converse Tree-`AC⁰_d-Frege` → Bounded-Depth Game Compiler (`[propext, Quot.sound]`):**
Any `TreeLK0 Γ Δ` proof of logical inference depth `k`, maximum formula alternation depth `≤ d`,
and maximum formula size `≤ S` compiles into a winning `ProverTree` in
`QueryClass.boundedDepth d S` taking at most `2 * k` rounds (with each `.cut` costing `1` round). -/
def treeLK0ToProverTree :
    ∀ {Γ Δ : List Form} (π : TreeLK0 Γ Δ) (τ : LiarState),
      (∀ φ ∈ Γ, (φ, true) ∈ τ) →
      (∀ ψ ∈ Δ, (ψ, false) ∈ τ) →
      { T : ProverTree //
        T.rounds ≤ 2 * treeLK0InferDepth π ∧
        T.AllQueries (QueryClass.boundedDepth (treeLK0MaxAltDepth π) (treeLK0MaxActiveSize π)).Allowed ∧
        T.WinsFrom τ }
  | _, _, .ax φ, τ, hΓ, hΔ =>
      ⟨.leaf, Nat.zero_le _, trivial,
        .clash φ (hΓ φ List.mem_cons_self) (hΔ φ List.mem_cons_self)⟩
  | _, _, .botL, τ, hΓ, _ =>
      ⟨.leaf, Nat.zero_le _, trivial, .botTrue (hΓ .bot List.mem_cons_self)⟩
  | _, _, .struct _ _ hL hR sub, τ, hΓ, hΔ =>
      treeLK0ToProverTree sub τ (fun φ hφ => hΓ φ (hL φ hφ)) (fun ψ hψ => hΔ ψ (hR ψ hψ))
  | _, _, .cut θ s₀ s₁, τ, hΓ, hΔ =>
      let ⟨t₀, hr₀, hq₀, hw₀⟩ := treeLK0ToProverTree s₀ ((θ, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ hφ))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun t => List.mem_cons_of_mem _ (hΔ ψ t)))
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := treeLK0ToProverTree s₁ ((θ, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun t => List.mem_cons_of_mem _ (hΓ φ t)))
        (fun ψ hψ => List.mem_cons_of_mem _ (hΔ ψ hψ))
      let D := treeLK0MaxAltDepth (.cut θ s₀ s₁)
      let S := treeLK0MaxActiveSize (.cut θ s₀ s₁)
      let qt₀ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₀ hq₀
      let qt₁ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₁ hq₁
      ⟨.query θ t₀ t₁, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨by dsimp [D, treeLK0MaxAltDepth]; omega, by dsimp [S, treeLK0MaxActiveSize]; omega⟩, qt₀, qt₁⟩,
        ⟨hw₀, hw₁⟩⟩
  | _, _, .negL α s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((α, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ hφ)))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΔ ψ m)))
      let D := treeLK0MaxAltDepth (.negL α s)
      let S := treeLK0MaxActiveSize (.negL α s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hαD : α.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_neg]; omega
      let hαS : α.size ≤ S := by
        dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α t .leaf, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, qt, trivial⟩,
        ⟨hw, .negSame α true (List.mem_cons_of_mem _ (hΓ (.neg α) List.mem_cons_self))
          List.mem_cons_self⟩⟩
  | _, _, .negR α s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((α, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΓ φ m)))
        (fun ψ hψ => List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ hψ)))
      let D := treeLK0MaxAltDepth (.negR α s)
      let S := treeLK0MaxActiveSize (.negR α s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hαD : α.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_neg]; omega
      let hαS : α.size ≤ S := by
        dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α .leaf t, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, trivial, qt⟩,
        ⟨.negSame α false (List.mem_cons_of_mem _ (hΔ (.neg α) List.mem_cons_self))
          List.mem_cons_self, hw⟩⟩
  | _, _, .andL1 α β s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((α, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ m))))
        (fun ψ hψ => List.mem_cons_of_mem _ (hΔ ψ hψ))
      let D := treeLK0MaxAltDepth (.andL1 α β s)
      let S := treeLK0MaxActiveSize (.andL1 α β s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hαD : α.altDepth ≤ D := Nat.le_trans (Form.altDepth_left_le_and α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α .leaf t, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, trivial, qt⟩,
        ⟨.andTrueLeft α β (List.mem_cons_of_mem _ (hΓ (.and α β) List.mem_cons_self))
          List.mem_cons_self, hw⟩⟩
  | _, _, .andL2 α β s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((β, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ m))))
        (fun ψ hψ => List.mem_cons_of_mem _ (hΔ ψ hψ))
      let D := treeLK0MaxAltDepth (.andL2 α β s)
      let S := treeLK0MaxActiveSize (.andL2 α β s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hβD : β.altDepth ≤ D := Nat.le_trans (Form.altDepth_right_le_and α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query β .leaf t, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hβD, hβS⟩, trivial, qt⟩,
        ⟨.andTrueRight α β (List.mem_cons_of_mem _ (hΓ (.and α β) List.mem_cons_self))
          List.mem_cons_self, hw⟩⟩
  | _, _, .andR α β s₁ s₂, τ, hΓ, hΔ =>
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := treeLK0ToProverTree s₁ ((α, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ hφ))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ m))))
      let ⟨t₂, hr₂, hq₂, hw₂⟩ := treeLK0ToProverTree s₂ ((β, false) :: (α, true) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ φ hφ)))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ m)))))
      let D := treeLK0MaxAltDepth (.andR α β s₁ s₂)
      let S := treeLK0MaxActiveSize (.andR α β s₁ s₂)
      let qt₁ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₁ hq₁
      let qt₂ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₂ hq₂
      let hαD : α.altDepth ≤ D := Nat.le_trans (Form.altDepth_left_le_and α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hβD : β.altDepth ≤ D := Nat.le_trans (Form.altDepth_right_le_and α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α t₁ (.query β t₂ .leaf), by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, qt₁, ⟨⟨hβD, hβS⟩, qt₂, trivial⟩⟩,
        ⟨hw₁, ⟨hw₂, .andFalse α β
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ (.and α β) List.mem_cons_self)))
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self⟩⟩⟩
  | _, _, .orL α β s₁ s₂, τ, hΓ, hΔ =>
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := treeLK0ToProverTree s₁ ((α, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ m))))
        (fun ψ hψ => List.mem_cons_of_mem _ (hΔ ψ hψ))
      let ⟨t₂, hr₂, hq₂, hw₂⟩ := treeLK0ToProverTree s₂ ((β, true) :: (α, false) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ m)))))
        (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ ψ hψ)))
      let D := treeLK0MaxAltDepth (.orL α β s₁ s₂)
      let S := treeLK0MaxActiveSize (.orL α β s₁ s₂)
      let qt₁ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₁ hq₁
      let qt₂ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₂ hq₂
      let hαD : α.altDepth ≤ D := Nat.le_trans (Form.altDepth_left_le_or α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hβD : β.altDepth ≤ D := Nat.le_trans (Form.altDepth_right_le_or α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α (.query β .leaf t₂) t₁, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, ⟨⟨hβD, hβS⟩, trivial, qt₂⟩, qt₁⟩,
        ⟨⟨.orTrue α β
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ (.or α β) List.mem_cons_self)))
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self, hw₂⟩, hw₁⟩⟩
  | _, _, .orR1 α β s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((α, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ hφ))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ m))))
      let D := treeLK0MaxAltDepth (.orR1 α β s)
      let S := treeLK0MaxActiveSize (.orR1 α β s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hαD : α.altDepth ≤ D := Nat.le_trans (Form.altDepth_left_le_or α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α t .leaf, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, qt, trivial⟩,
        ⟨hw, .orFalseLeft α β (List.mem_cons_of_mem _ (hΔ (.or α β) List.mem_cons_self))
          List.mem_cons_self⟩⟩
  | _, _, .orR2 α β s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((β, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ hφ))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ m))))
      let D := treeLK0MaxAltDepth (.orR2 α β s)
      let S := treeLK0MaxActiveSize (.orR2 α β s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hβD : β.altDepth ≤ D := Nat.le_trans (Form.altDepth_right_le_or α β)
        (by dsimp [D, treeLK0MaxAltDepth]; omega)
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query β t .leaf, by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hβD, hβS⟩, qt, trivial⟩,
        ⟨hw, .orFalseRight α β (List.mem_cons_of_mem _ (hΔ (.or α β) List.mem_cons_self))
          List.mem_cons_self⟩⟩
  | _, _, .impL α β s₁ s₂, τ, hΓ, hΔ =>
      let ⟨t₁, hr₁, hq₁, hw₁⟩ := treeLK0ToProverTree s₁ ((α, false) :: τ)
        (fun φ hφ => List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ hφ)))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (hΔ ψ m)))
      let ⟨t₂, hr₂, hq₂, hw₂⟩ := treeLK0ToProverTree s₂ ((β, true) :: (α, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ φ (List.mem_cons_of_mem _ m)))))
        (fun ψ hψ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ ψ hψ)))
      let D := treeLK0MaxAltDepth (.impL α β s₁ s₂)
      let S := treeLK0MaxActiveSize (.impL α β s₁ s₂)
      let qt₁ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₁ hq₁
      let qt₂ := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t₂ hq₂
      let hαD : α.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_imp]; omega
      let hβD : β.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_imp]; omega
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α t₁ (.query β .leaf t₂), by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, qt₁, ⟨⟨hβD, hβS⟩, trivial, qt₂⟩⟩,
        ⟨hw₁, ⟨.impTrue α β
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ (.imp α β) List.mem_cons_self)))
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self, hw₂⟩⟩⟩
  | _, _, .impR α β s, τ, hΓ, hΔ =>
      let ⟨t, hr, hq, hw⟩ := treeLK0ToProverTree s ((β, false) :: (α, true) :: τ)
        (fun φ hφ => (List.mem_cons.mp hφ).elim (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ φ m))))
        (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ ψ (List.mem_cons_of_mem _ m)))))
      let D := treeLK0MaxAltDepth (.impR α β s)
      let S := treeLK0MaxActiveSize (.impR α β s)
      let qt := allQueries_mono (QueryClass.boundedDepth_sub_of_le
        (by dsimp [D, treeLK0MaxAltDepth]; omega) (by dsimp [S, treeLK0MaxActiveSize]; omega)) t hq
      let hαD : α.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_imp]; omega
      let hβD : β.altDepth ≤ D := by
        dsimp [D, treeLK0MaxAltDepth, Form.altDepth_imp]; omega
      let hαS : α.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      let hβS : β.size ≤ S := by dsimp [S, treeLK0MaxActiveSize, Form.size]; omega
      ⟨.query α .leaf (.query β t .leaf), by simp [ProverTree.rounds, treeLK0InferDepth]; omega,
        ⟨⟨hαD, hαS⟩, trivial, ⟨⟨hβD, hβS⟩, qt, trivial⟩⟩,
        ⟨.impFalseLeft α β (List.mem_cons_of_mem _ (hΔ (.imp α β) List.mem_cons_self)) List.mem_cons_self,
          ⟨hw, .impFalseRight α β
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ (.imp α β) List.mem_cons_self)))
            List.mem_cons_self⟩⟩⟩

/-- **Exact Bounded-Depth `AC⁰_d` Game–Tree Duality (`[propext, Quot.sound]`):**
1. Any winning `ProverTree` in `QueryClass.boundedDepth d S` of `rounds ≤ r` compiles to a
   `TreeLK0` refutation of cut-depth `≤ r`, inference depth `≤ r + 1`, alternation depth
   `≤ max (listMaxAltDepth hyps) d`, and active formula size
   `≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1)`.
2. Conversely, any `TreeLK0` refutation of inference depth `≤ r`, alternation depth `≤ d`,
   and active formula size `≤ S` compiles to a `2 * r`-round winning Skeptic strategy in
   `QueryClass.boundedDepth d S`. -/
theorem skeptic_wins_boundedDepth_iff_treeAC0Frege (hyps : List Form) (d S : Nat) :
    (∀ r : Nat, SkepticWinsFrom (.boundedDepth d S) r (initState hyps) →
      ∃ π : TreeLK0 hyps [],
        treeLK0CutDepth π ≤ r ∧
        treeLK0InferDepth π ≤ r + 1 ∧
        treeLK0MaxAltDepth π ≤ max (listMaxAltDepth hyps) d ∧
        π.activeFormSize ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1)) ∧
    (∀ (r : Nat) (π : TreeLK0 hyps []),
      treeLK0InferDepth π ≤ r → treeLK0MaxAltDepth π ≤ d → treeLK0MaxActiveSize π ≤ S →
      SkepticWinsFrom (.boundedDepth d S) (2 * r) (initState hyps)) := by
  constructor
  · intro r ⟨T, hr, hq, hw⟩
    obtain ⟨π, hc, hi, ha, _, hsz⟩ := proverTree_to_treeAC0Frege hyps d S r T hr hq hw
    exact ⟨π, hc, hi, ha, hsz⟩
  · intro r π hr hd hs
    let ⟨T, hTr, hTq, hTw⟩ := treeLK0ToProverTree π (initState hyps)
      (fun φ hφ => by
        simp only [initState, List.mem_map]; exact ⟨φ, hφ, rfl⟩)
      (fun _ h => by cases h)
    exact ⟨T, Nat.le_trans hTr (by omega),
      allQueries_mono (QueryClass.boundedDepth_sub_of_le hd hs) T hTq, hTw⟩

private theorem form_altDepth_le_size' : ∀ φ : Form, φ.altDepth ≤ φ.size
  | .var _ | .bot => Nat.zero_le _
  | .neg α => Nat.le_trans (form_altDepth_le_size' α) (by simp [Form.size])
  | .and α β => by
      have h1 := form_altDepth_le_size' α
      have h2 := form_altDepth_le_size' β
      have ha := Form.altDepth_and_le α β
      simp only [Form.size]; omega
  | .or α β => by
      have h1 := form_altDepth_le_size' α
      have h2 := form_altDepth_le_size' β
      have ho := Form.altDepth_or_le α β
      simp only [Form.size]; omega
  | .imp α β => by
      have h1 := form_altDepth_le_size' α
      have h2 := form_altDepth_le_size' β
      simp only [Form.altDepth_imp, Form.size]; omega

/-- **Logarithmic Binary-Search Extraction (`binary_search_proof_to_log_round_game`):**
Compiles polynomial/arbitrary `S`-size proofs in Tree-Hilbert Frege (`FDeriv`), constant-depth
`AC⁰_d-Frege` (`AC0FregeRefutation`), and unrestricted Gentzen `PK` (`FregeRefutation`) into
`O(log S)`-round winning Skeptic strategies (`[propext, Quot.sound]` / `Classically`). -/
theorem binary_search_proof_to_log_round_game :
    (∀ {Γ : List PForm} (d : FDeriv Γ .bot),
      SkepticWinsFrom (.boundedDepth d.treeSize d.treeSize) (2 * ceilLog2 d.treeSize + 11)
        (initState (Γ.map pFormToForm))) ∧
    (∀ {n : Nat} {cnf : CNF n} {d : Nat} (π : AC0FregeRefutation cnf d),
      SkepticWinsFrom (.boundedDepth (d + 2) (6 * π.symbolSize + 4))
        (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf),
      SkepticWinsFrom (.boundedDepth (6 * π.symbolSize + 4) (6 * π.symbolSize + 4))
        (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ d
    obtain ⟨T, hr, hsz, hw⟩ := treeFrege_to_log_prover_rounds d
    refine ⟨T, hr, ?_, hw⟩
    clear hr hw
    induction T with
    | leaf => trivial
    | query θ t₀ t₁ ih₀ ih₁ =>
        dsimp only [ProverTree.maxFormSize] at hsz
        have h1 : θ.size ≤ d.treeSize := Nat.le_trans (Nat.le_max_left _ _) hsz
        have h2 : θ.altDepth ≤ d.treeSize := Nat.le_trans (form_altDepth_le_size' θ) h1
        exact ⟨⟨h2, h1⟩, ih₀ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hsz)),
          ih₁ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hsz))⟩
  · intro n cnf d π
    exact ac0Frege_to_log_prover_rounds π
  · intro n cnf π
    obtain ⟨T, hr, hsz, hw⟩ := fregeRefutation_to_log_prover_rounds π
    refine ⟨T, hr, ?_, hw⟩
    clear hr hw
    induction T with
    | leaf => trivial
    | query θ t₀ t₁ ih₀ ih₁ =>
        dsimp only [ProverTree.maxFormSize] at hsz
        have h1 : θ.size ≤ 6 * π.symbolSize + 4 := Nat.le_trans (Nat.le_max_left _ _) hsz
        have h2 : θ.altDepth ≤ 6 * π.symbolSize + 4 := Nat.le_trans (form_altDepth_le_size' θ) h1
        exact ⟨⟨h2, h1⟩, ih₀ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hsz)),
          ih₁ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hsz))⟩

/-- **Unified Game–Proof Duality (`skeptic_wins_in_r_rounds_iff_treeProof_depth_le_r`):**
Collects all four pillars of Pudlák–Buss / Krajíček–Pudlák game duality:
1. Literal-query `CNFQueryTree` in `≤ r` rounds ↔ `DPLLRefutation` depth `≤ r` ↔ `TreeResProof` depth `≤ r`.
2. Minimal-record `DAGLiarStrategy` size ↔ `DAGResProof` size (with linear `PoolRes` & `RegularRes` embeddings).
3. `QueryClass.boundedDepth d S` rounds `≤ r` ↔ bounded-depth `TreeLK0` / `AC0FregeRefutation` of size
   `≤ poly · 2 ^ r` and depth `Θ(r)`.
4. `S`-size `TreeFrege`, `AC⁰_d-Frege`, and `PK` refutations ↔ `O(log S)`-round Skeptic strategies. -/
theorem skeptic_wins_in_r_rounds_iff_treeProof_depth_le_r :
    (∀ {n : Nat} (cnf : CNF n) (r : Nat),
      (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.WinsFrom cnf (emptyAssign n)) ↔
      (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r) ∧
      (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ r)) ∧
    (∀ {n : Nat} (cnf : CNF n),
      (∀ D : DAGLiarStrategy cnf, ∃ π : DAGResProof cnf, π.size = D.size) ∧
      (∀ π : DAGResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size)) ∧
    (∀ (hyps : List Form) (d S r : Nat),
      SkepticWinsFrom (.boundedDepth d S) r (initState hyps) →
      ∃ π : TreeLK0 hyps [],
        treeLK0CutDepth π ≤ r ∧
        treeLK0MaxAltDepth π ≤ max (listMaxAltDepth hyps) d ∧
        π.activeFormSize ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1)) ∧
    (∀ (F : Nat → Σ m : Nat, CNF m) (C_cl k_cl : Nat)
      (_ : ∀ n, ∀ c ∈ (F n).2, c.length ≤ C_cl * (n + 2) ^ k_cl),
      (∃ C k : Nat, ∀ n : Nat, ∃ π : FregeRefutation (F n).2, π.symbolSize ≤ C * (n + 2) ^ k) ↔
      (∃ C_r C_s k_s : Nat, ∀ n : Nat,
        ∃ T : ProverTree,
          T.rounds ≤ C_r * ceilLog2 (n + 2) + C_r ∧
          T.maxFormSize ≤ C_s * (n + 2) ^ k_s ∧
          T.WinsFrom (cnfInitState (F n).2))) :=
  ⟨fun cnf r => skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r cnf r,
   fun cnf => dagLiarStrategy_equiv_dagRes cnf,
   fun hyps d S r hw =>
     let ⟨π, hc, _, ha, hsz⟩ := (skeptic_wins_boundedDepth_iff_treeAC0Frege hyps d S).1 r hw
     ⟨π, hc, ha, hsz⟩,
   fun F C_cl k_cl hF => buss_pudlak_cnf_frege_iff_liar_rounds F C_cl k_cl hF⟩

end PNP.PropositionalLiarGames

