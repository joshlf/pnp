/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HenkinDQBFAndDependencyCalc
import PNP.IRMCalcCore
import PNP.IRMStrategySoundness
import PNP.QuantifiedRATProofSystemCore
import PNP.QBFFregeStrategyCore

/-!
# Implication-Free Dependency Schemes (`BBP '20/'24`) and `IndExtFrege + ∀-red` (`Chew–Peitl '25`)

Formalizes computable QBF/DQBF dependency schemes and **indicator-extension Extended Frege with
universal reduction (`IndExtFrege + ∀-red`)**, integrating:

1. **Beyersdorff–Blinkhorn–Peitl ('20 / '24)** (*SAT '20*, `doi:10.1007/978-3-030-51825-7_28`;
   *ACM TOCT '24*, Vol. 16, Issue 4, `doi:10.1145/3689345`):
   - Computable dependency schemes (`depStd` $D^{\mathrm{std}}$, reflexive resolution-path
     `depRRS` $D^{\mathrm{rrs}}$, and tautology-free & implication-free `depImp` $D^{\mathrm{imp}}$).
   - Constructive Henkin–Skolem soundness (`SoundDepScheme depStd`, `SoundDepScheme depRRS`,
     `SoundDepScheme depImp`) proving `evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ D)`.
   - Monotone dependency hierarchy `depImp Φ y ⊆ depRRS Φ y ⊆ depStd Φ y`, dependency-parameterized
     calculi `QDResProof D Φ` and `QDUResProof D Φ` with unconditional soundness and monotonic
     `p`-simulations, and a concrete `decide`-verified witness separating
     `D^{imp} ⊂ D^{rrs} ⊂ D^{std}`.
2. **Chew–Peitl ('25)** (*SAT '25*, `doi:10.4230/LIPIcs.SAT.2025.11`):
   - **Indicator-extension Frege + universal reduction (`IndExtFregeProof`):** extension definitions
     `(conds, body)` carrying the mandatory universal conditioning guard
     `⋀_{(u,b) ∈ conds} (u = b) → (z ↔ body)`, isolating `indExtDeps` by removing conditioned
     universal variables `u ∈ condVars conds`.
   - Unconditional constructive Henkin–Skolem soundness (`indExtFrege_sound`, `indExtFrege_pcnf_sound`).
   - Explicit negative control (`UnguardedIndExtFregeProof`): dropping the mandatory `u = b` guard on
     extension axioms makes the calculus unsound on the `decide`-verified true DQBF `∀ u ∃ x. (u ↔ x)`.
   - Constructive polynomial-size (`1×`) simulation `qef_p_simulated_by_indExtFrege` from `QEF`
     (`EF + ∀-red`), together with the `0`-Kalmar clause/universal-reduction compilation toolkit
     (`emitWrappedSteps`, `emitOneUnivRed`, `emitUnivRedChain`, `fDeriv_qClause_*`) completing the
     remaining `8` simulations (`DQ-Res`, `DQU-Res`, `Q-Res`, `QU-Res`, `DQ-∀Exp+Res`, `∀Exp+Res`,
     `IR-calc`, and `ExtQRAT`/`QRAT`) in `PNP.IndExtFregeUniversalRedSimulationAtlas`.

### Provenance Credit
Built directly on our `pnp` QBF/DQBF/Extended-Frege infrastructure and explicitly crediting the
preceding open-source Lean 4 Extended Frege QBF formalization in
`https://github.com/google-deepmind/formal-papers` (commit `91adefe6`, specifically
`ExtendedFrege/{Basic,Imps,ImpsPolyTime,Simulation,Pigeonhole}.lean` alongside
`ExtendedFregeQBF.lean`).
-/


namespace PNP.ImplicationFreeDependencySchemesCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QuantifiedRATProofSystemCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.HenkinDQBFAndDependencyCalc

/-! ## Section 1: Computable Dependency Schemes & Soundness (`D^{std}`, `D^{rrs}`, `D^{imp}`) -/

/-- A computable dependency scheme assigns each variable `y` a finite list of universal variables
that `y` is permitted to depend on in a closed `PCNF`. -/
abbrev DepScheme := PCNF → Nat → List Nat

/-- Embed `Φ : PCNF` as a `DQBF` using dependency scheme `D` filtered to universal prefix
variables of `Φ`. -/
def pcnfWithDeps (Φ : PCNF) (D : DepScheme) : DQBF where
  univVars := (pcnfToDQBF Φ).univVars
  existVars := (pcnfToDQBF Φ).existVars
  depSet y := (pcnfToDQBF Φ).univVars.filter fun u => decide (u ∈ D Φ y)
  matrix := Φ.matrix
  wf_univ := (pcnfToDQBF Φ).wf_univ
  wf_exist := (pcnfToDQBF Φ).wf_exist
  wf_disjoint := (pcnfToDQBF Φ).wf_disjoint
  wf_deps _ _ :=
    ⟨(pcnfToDQBF Φ).wf_univ.filter _, fun _ hu => (List.mem_filter.mp hu).1⟩
  wf_matrix := (pcnfToDQBF Φ).wf_matrix

/-- Predicate characterizing when `D : DepScheme` preserves `PCNF` truth under Henkin semantics:
`evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ D)`. -/
def SoundDepScheme (D : DepScheme) : Prop :=
  ∀ Φ : PCNF, evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ D)

/-- Membership in `(pcnfWithDeps Φ D).depSet y`. -/
theorem mem_pcnfWithDeps_depSet_iff (Φ : PCNF) (D : DepScheme) (y u : Nat) :
    u ∈ (pcnfWithDeps Φ D).depSet y ↔ u ∈ (pcnfToDQBF Φ).univVars ∧ u ∈ D Φ y := by
  simp only [pcnfWithDeps, List.mem_filter, decide_eq_true_eq]

/-- **Standard Prefix Dependency Scheme (`D^{std}`):** `y` may depend on all universal variables
strictly preceding `y` in `Φ.qprefix`. -/
def depStd (Φ : PCNF) (y : Nat) : List Nat :=
  (pcnfToDQBF Φ).depSet y

/-- Soundness of `D^{std}`: `evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ depStd)`. -/
theorem depStd_sound : SoundDepScheme depStd := by
  intro Φ
  rw [← prenexQBF_to_dqbf_iff Φ]
  constructor
  · rintro ⟨f, hf, hsat⟩
    refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun u hu => ?_, hsat⟩
    exact hag u (mem_pcnfWithDeps_depSet_iff Φ depStd y u |>.mpr
      ⟨((pcnfToDQBF Φ).wf_deps y hy).2 u hu, hu⟩)
  · rintro ⟨f, hf, hsat⟩
    refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun u hu => ?_, hsat⟩
    exact hag u (mem_pcnfWithDeps_depSet_iff Φ depStd y u |>.mp hu).2

/-- Soundness transfer from any sub-scheme `D ⊆ D^{std}`: a Henkin witness under `D` always
certifies `evalPCNF Φ = true`. -/
theorem evalPCNF_of_dqbfTrue_subStd {Φ : PCNF} {D : DepScheme}
    (hsub : ∀ y u, u ∈ D Φ y → u ∈ depStd Φ y) :
    DQBFTrue (pcnfWithDeps Φ D) → evalPCNF Φ = true := by
  intro ⟨f, hf, hsat⟩
  rw [← prenexQBF_to_dqbf_iff Φ]
  refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun u hu => ?_, hsat⟩
  exact hag u (hsub y u ((mem_pcnfWithDeps_depSet_iff Φ D y u).mp hu).2)

private theorem quantOf_eq_of_mem_nodup_imp {P : Prefix} (hnd : (prefixVars P).Nodup)
    {q : Quant} {v : Nat} (hm : (q, v) ∈ P) : quantOf P v = some q := by
  induction P with
  | nil => cases hm
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩; obtain ⟨hw, hrest⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with h | h
      · cases h; simp [quantOf]
      · have hvw : v ≠ w := fun he => hw (he ▸ List.mem_map.mpr ⟨(q, v), h, rfl⟩)
        simp only [quantOf, hvw, ↓reduceIte]; exact ih hrest h

private theorem mem_of_quantOf_eq_some_imp : ∀ {P : Prefix} {q : Quant} {v : Nat},
    quantOf P v = some q → (q, v) ∈ P
  | [], _, _, h => by cases h
  | (q', w) :: rest, q, v, h => by
      simp only [quantOf] at h
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (mem_of_quantOf_eq_some_imp h)

private theorem mem_pcnfToDQBF_existVars_imp {Φ : PCNF} {y : Nat}
    (hy : y ∈ (pcnfToDQBF Φ).existVars) : quantOf Φ.qprefix y = some .exist := by
  simp only [pcnfToDQBF, List.mem_map, List.mem_filter, Prod.exists] at hy
  obtain ⟨q, w, ⟨hm, hq⟩, hwy⟩ := hy
  have hqe : q = .exist := by simpa using hq
  subst hqe; subst hwy; exact quantOf_eq_of_mem_nodup_imp Φ.wf_prefix hm

private theorem mem_depStd_spec_imp {Φ : PCNF} {y u : Nat} (hu : u ∈ depStd Φ y) :
    quantOf Φ.qprefix u = some .univ ∧ levelOf Φ.qprefix u < levelOf Φ.qprefix y := by
  simp only [depStd, pcnfToDQBF, List.mem_map, List.mem_filter, Prod.exists,
    Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨q, w, ⟨hm, hq, hlt⟩, hwu⟩ := hu
  have hqu : q = .univ := by simpa using hq
  subst hqu; subst hwu; exact ⟨quantOf_eq_of_mem_nodup_imp Φ.wf_prefix hm, hlt⟩

private theorem mem_depStd_of_spec_imp {Φ : PCNF} {y u : Nat}
    (hu : quantOf Φ.qprefix u = some .univ) (hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix y) :
    u ∈ depStd Φ y := by
  simp only [depStd, pcnfToDQBF, List.mem_map, List.mem_filter, Prod.exists,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨.univ, u, ⟨mem_of_quantOf_eq_some_imp hu, rfl, hlt⟩, rfl⟩

/-- Non-tautological matrix clauses of `Φ`. -/
def nonTautMatrix (Φ : PCNF) : List QClause := Φ.matrix.filter isNonTaut

/-- Inner existential variables relative to universal variable `u` in `Φ`. -/
def innerExistVars (Φ : PCNF) (u : Nat) : List Nat :=
  (prefixVars Φ.qprefix).filter fun x =>
    (quantOf Φ.qprefix x == some .exist) && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix x)

private theorem mem_innerExistVars_iff_imp (Φ : PCNF) (u x : Nat) :
    x ∈ innerExistVars Φ u ↔
      quantOf Φ.qprefix x = some .exist ∧ levelOf Φ.qprefix u < levelOf Φ.qprefix x := by
  simp only [innerExistVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨hq, hlt⟩ => ⟨mem_vars_of_quantOf_eq_some hq, hq, hlt⟩⟩

/-- Direct resolution-path adjacency between clauses `c₁` and `c₂` at inner existential
variables relative to `u`. -/
def rrsClauseEdge (Φ : PCNF) (u : Nat) (c₁ c₂ : QClause) : Bool :=
  c₁.any fun l => decide (l.var ∈ innerExistVars Φ u) && decide (qlitNeg l ∈ c₂)

/-- Predicate-level BFS expansion step over clause universe `M₀`. -/
def rrsPredStep (Φ : PCNF) (u : Nat) (M₀ : List QClause) (p : QClause → Bool) : QClause → Bool :=
  fun c' => p c' || M₀.any fun c => p c && rrsClauseEdge Φ u c c'

/-- Iterate `rrsPredStep` `k` times from seed predicate `p`. -/
def rrsPredIter (Φ : PCNF) (u : Nat) (M₀ : List QClause) : Nat → (QClause → Bool) → (QClause → Bool)
  | 0, p => p
  | n + 1, p => rrsPredIter Φ u M₀ n (rrsPredStep Φ u M₀ p)

/-- Decidable predicate identifying clauses in `M₀` reachable from universal `u` along reflexive
resolution paths over `M₀`. -/
def rrsReachPred (Φ : PCNF) (u : Nat) (M₀ : List QClause) : QClause → Bool :=
  rrsPredIter Φ u M₀ M₀.length fun c => c.any fun l => decide (l.var = u)

/-- Clauses in `M₀` reachable from universal `u` via reflexive resolution paths. -/
def rrsReachClausesOf (Φ : PCNF) (u : Nat) (M₀ : List QClause) : List QClause :=
  M₀.filter (rrsReachPred Φ u M₀)

/-- **Reflexive Resolution-Path Dependency Scheme (`D^{rrs}`):** `u ∈ depRRS Φ y` iff
`u ∈ depStd Φ y` and `y` occurs in some non-tautological clause reachable from `u` via resolution
paths over inner existential variables of level strictly greater than `levelOf Φ.qprefix u`. -/
def depRRS (Φ : PCNF) (y : Nat) : List Nat :=
  (depStd Φ y).filter fun u =>
    (rrsReachClausesOf Φ u (nonTautMatrix Φ)).any fun c => c.any fun l => decide (l.var = y)

/-- `D^{rrs} ⊆ D^{std}` pointwise for every formula and variable. -/
theorem depRRS_subset_depStd (Φ : PCNF) (y u : Nat) :
    u ∈ depRRS Φ y → u ∈ depStd Φ y := fun h => (List.mem_filter.mp h).1

private theorem list_filter_length_le_imp {α : Type} (xs : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ xs, p x = true → q x = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have ih' := ih fun z hz hpz => hpq z (List.mem_cons_of_mem _ hz) hpz
      cases hpa : p a <;> cases hqa : q a <;>
        simp [hpa, hqa, List.length_cons] at * <;> omega

private theorem list_filter_sub_length_lt_imp {α : Type} (M₀ : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ M₀, p x = true → q x = true) {x₀ : α} (hx₀ : x₀ ∈ M₀)
    (hp0 : p x₀ = false) (hq0 : q x₀ = true) : (M₀.filter p).length < (M₀.filter q).length := by
  induction M₀ with
  | nil => cases hx₀
  | cons a rest ih =>
      rcases List.mem_cons.mp hx₀ with rfl | hmem
      · have hle := list_filter_length_le_imp rest fun z hz => hpq z (List.mem_cons_of_mem _ hz)
        simp only [List.filter_cons, hp0, Bool.false_eq_true, ↓reduceIte, hq0, List.length_cons]; omega
      · have ih' := ih (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) hmem
        cases hpa : p a <;> cases hqa : q a <;>
          simp [hpa, hqa] at * <;> try omega

private theorem rrsPredStep_mono_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) (p : QClause → Bool)
    {c : QClause} (hc : p c = true) : rrsPredStep Φ u M₀ p c = true := by simp [rrsPredStep, hc]

private theorem list_any_congr_mem_imp {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = q x) → xs.any p = xs.any q
  | [], _ => rfl
  | x :: xs, h => by simp only [List.any_cons, h x List.mem_cons_self,
      list_any_congr_mem_imp p q xs (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem rrsPredStep_congr_mem_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause)
    {p q : QClause → Bool} (hpq : ∀ c ∈ M₀, p c = q c) :
    ∀ c' ∈ M₀, rrsPredStep Φ u M₀ p c' = rrsPredStep Φ u M₀ q c' := by
  intro c' hc'; dsimp only [rrsPredStep]; rw [hpq c' hc']
  congr 1; exact list_any_congr_mem_imp _ _ M₀ fun c hc => by rw [hpq c hc]

private theorem rrsPredIter_mono_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) :
    ∀ (k : Nat) (p : QClause → Bool) {c : QClause}, p c = true → rrsPredIter Φ u M₀ k p c = true
  | 0, _, _, hc => hc
  | k + 1, p, _, hc => rrsPredIter_mono_imp Φ u M₀ k _ (rrsPredStep_mono_imp Φ u M₀ p hc)

private theorem rrsPredIter_stable_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) :
    ∀ (k : Nat) (p : QClause → Bool), (∀ c' ∈ M₀, rrsPredStep Φ u M₀ p c' = p c') →
      ∀ c' ∈ M₀, rrsPredIter Φ u M₀ k p c' = p c'
  | 0, _, _, c', _ => rfl
  | k + 1, p, hfix, c', hc' => by
      have hstep : ∀ d ∈ M₀, rrsPredIter Φ u M₀ k (rrsPredStep Φ u M₀ p) d =
          rrsPredIter Φ u M₀ k p d := by
        have hcongr : ∀ n (q₁ q₂ : QClause → Bool), (∀ d ∈ M₀, q₁ d = q₂ d) →
            ∀ d ∈ M₀, rrsPredIter Φ u M₀ n q₁ d = rrsPredIter Φ u M₀ n q₂ d := by
          intro n; induction n with
          | zero => intro q₁ q₂ hq d hd; exact hq d hd
          | succ n ihn => intro q₁ q₂ hq d hd; exact ihn _ _ (rrsPredStep_congr_mem_imp Φ u M₀ hq) d hd
        exact hcongr k _ _ hfix
      rw [rrsPredIter, hstep c' hc']; exact rrsPredIter_stable_imp Φ u M₀ k p hfix c' hc'

private theorem rrsPredIter_closed_of_le_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) :
    ∀ (k : Nat) (p : QClause → Bool), M₀.length ≤ (M₀.filter p).length + k →
      ∀ c ∈ M₀, ∀ c' ∈ M₀, rrsPredIter Φ u M₀ k p c = true → rrsClauseEdge Φ u c c' = true →
        rrsPredIter Φ u M₀ k p c' = true
  | 0, p, hlen, _, _, c', hc', _, _ => by
      cases hp : p c' with
      | true => exact hp
      | false =>
          exfalso
          have hlt := list_filter_sub_length_lt_imp M₀ (p := p) (q := fun _ => true)
            (fun _ _ _ => rfl) hc' hp rfl
          rw [List.filter_true] at hlt; omega
  | k + 1, p, hlen, c, hc, c', hc', hc_prev, hedge => by
      by_cases hgrow : ∃ d ∈ M₀, p d = false ∧ rrsPredStep Φ u M₀ p d = true
      · obtain ⟨d, hd, hpd, hqd⟩ := hgrow
        have hlt := list_filter_sub_length_lt_imp M₀ (p := p) (q := rrsPredStep Φ u M₀ p)
          (fun x _ hx => rrsPredStep_mono_imp Φ u M₀ p hx) hd hpd hqd
        exact rrsPredIter_closed_of_le_imp Φ u M₀ k (rrsPredStep Φ u M₀ p) (by omega)
          c hc c' hc' hc_prev hedge
      · have hfix : ∀ d ∈ M₀, rrsPredStep Φ u M₀ p d = p d := by
          intro d hd; cases hpd : p d with
          | true => exact rrsPredStep_mono_imp Φ u M₀ p hpd
          | false =>
              cases hqd : rrsPredStep Φ u M₀ p d with
              | false => rfl
              | true => exact absurd ⟨d, hd, hpd, hqd⟩ hgrow
        have h1 := rrsPredIter_stable_imp Φ u M₀ (k + 1) p hfix c hc
        have h2 := rrsPredIter_stable_imp Φ u M₀ (k + 1) p hfix c' hc'
        rw [h1] at hc_prev; rw [h2, ← hfix c' hc']
        exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨c, hc, Bool.and_eq_true_iff.mpr ⟨hc_prev, hedge⟩⟩))

private theorem rrsReachPred_seed_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause)
    {c : QClause} {l : QLit} (hl : l ∈ c) (hlu : l.var = u) : rrsReachPred Φ u M₀ c = true :=
  rrsPredIter_mono_imp Φ u M₀ M₀.length _ (List.any_eq_true.mpr ⟨l, hl, decide_eq_true hlu⟩)

private theorem rrsReachPred_closed_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause)
    {c c' : QClause} (hc : c ∈ M₀) (hc' : c' ∈ M₀)
    (hrc : rrsReachPred Φ u M₀ c = true) (hedge : rrsClauseEdge Φ u c c' = true) :
    rrsReachPred Φ u M₀ c' = true :=
  rrsPredIter_closed_of_le_imp Φ u M₀ M₀.length _ (Nat.le_add_left _ _) c hc c' hc' hrc hedge

private theorem mem_depRRS_of_reach_imp {Φ : PCNF} {u y : Nat} {c : QClause}
    (hu : u ∈ depStd Φ y) (hc : c ∈ nonTautMatrix Φ)
    (hrc : rrsReachPred Φ u (nonTautMatrix Φ) c = true) {l : QLit} (hl : l ∈ c) (hly : l.var = y) :
    u ∈ depRRS Φ y :=
  List.mem_filter.mpr ⟨hu, List.any_eq_true.mpr
    ⟨c, List.mem_filter.mpr ⟨hc, hrc⟩, List.any_eq_true.mpr ⟨l, hl, decide_eq_true hly⟩⟩⟩

/-- Pure-literal check in clause list `M`: returns `true` iff no clause in `M` contains
the opposite literal `⟨y, !b⟩`. -/
def isPureSign (M : List QClause) (y : Nat) (b : Bool) : Bool :=
  M.all fun c => !c.any fun l => decide (l = ⟨y, !b⟩)

private theorem not_mem_of_isPureSign_imp {M : List QClause} {y : Nat} {b : Bool}
    (hpure : isPureSign M y b = true) {c : QClause} (hc : c ∈ M) : (⟨y, !b⟩ : QLit) ∉ c := by
  intro hm; have h := List.all_eq_true.mp hpure c hc
  have ha : (c.any fun l => decide (l = ⟨y, !b⟩)) = true :=
    List.any_eq_true.mpr ⟨⟨y, !b⟩, hm, decide_eq_true rfl⟩
  rw [ha] at h; cases h

private theorem pure_of_reach_and_nonReach_imp {Φ : PCNF} {u y : Nat}
    (hy_inner : y ∈ innerExistVars Φ u)
    {c₁ D : QClause} (hc₁ : c₁ ∈ nonTautMatrix Φ) (hrc₁ : rrsReachPred Φ u (nonTautMatrix Φ) c₁ = true)
    {l₁ : QLit} (hl₁ : l₁ ∈ c₁) (hly₁ : l₁.var = y)
    (hD : D ∈ nonTautMatrix Φ) (hrD : rrsReachPred Φ u (nonTautMatrix Φ) D = false)
    {l₂ : QLit} (hl₂ : l₂ ∈ D) (hly₂ : l₂.var = y) :
    isPureSign (nonTautMatrix Φ) y l₂.sign = true := by
  refine List.all_eq_true.mpr fun C hC => ?_
  cases ha : C.any fun l => decide (l = ⟨y, !l₂.sign⟩) with
  | false => rfl
  | true =>
      exfalso; obtain ⟨k, hk, hkeq⟩ := List.any_eq_true.mp ha
      have hkq : k = ⟨y, !l₂.sign⟩ := of_decide_eq_true hkeq
      have hl₂_eq : l₂ = ⟨y, l₂.sign⟩ := by rcases l₂ with ⟨_, s⟩; cases hly₂; rfl
      have hqlit_neg : qlitNeg k = l₂ := by
        rw [hkq]; dsimp only [qlitNeg]; rw [Bool.not_not, ← hl₂_eq]
      by_cases hrC : rrsReachPred Φ u (nonTautMatrix Φ) C = true
      · have hedge : rrsClauseEdge Φ u C D = true := List.any_eq_true.mpr ⟨k, hk,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by rw [hkq]; exact hy_inner),
            decide_eq_true (hqlit_neg.symm ▸ hl₂)⟩⟩
        exact absurd (rrsReachPred_closed_imp Φ u (nonTautMatrix Φ) hC hD hrC hedge)
          (by rw [hrD]; exact Bool.false_ne_true)
      · have hrCf : rrsReachPred Φ u (nonTautMatrix Φ) C = false := Bool.eq_false_iff.mpr hrC
        have hreach_C : rrsReachPred Φ u (nonTautMatrix Φ) C = true := by
          have hl₁_eq : l₁ = ⟨y, l₁.sign⟩ := by rcases l₁ with ⟨_, s⟩; cases hly₁; rfl
          by_cases hs : l₁.sign = l₂.sign
          · have hq : qlitNeg l₁ = k := by rw [hl₁_eq, hkq]; dsimp only [qlitNeg]; rw [hs]
            have hedge : rrsClauseEdge Φ u c₁ C = true := List.any_eq_true.mpr ⟨l₁, hl₁,
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hly₁.symm ▸ hy_inner), decide_eq_true (hq ▸ hk)⟩⟩
            exact rrsReachPred_closed_imp Φ u (nonTautMatrix Φ) hc₁ hC hrc₁ hedge
          · have hs_neg : (!l₁.sign) = l₂.sign := by revert hs; cases l₁.sign <;> cases l₂.sign <;> simp
            have hq : qlitNeg l₁ = l₂ := by rw [hl₁_eq, hl₂_eq]; dsimp only [qlitNeg]; rw [hs_neg]
            have hedge : rrsClauseEdge Φ u c₁ D = true := List.any_eq_true.mpr ⟨l₁, hl₁,
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hly₁.symm ▸ hy_inner), decide_eq_true (hq ▸ hl₂)⟩⟩
            exact absurd (rrsReachPred_closed_imp Φ u (nonTautMatrix Φ) hc₁ hD hrc₁ hedge)
              (by rw [hrD]; exact Bool.false_ne_true)
        rw [hrCf] at hreach_C; cases hreach_C

private def dropUnivDQBF (Φ : PCNF) (rem : List Nat) : DQBF where
  univVars := (pcnfToDQBF Φ).univVars
  existVars := (pcnfToDQBF Φ).existVars
  depSet y := (depStd Φ y).filter fun u => decide (u ∈ depRRS Φ y ∨ u ∈ rem)
  matrix := Φ.matrix
  wf_univ := (pcnfToDQBF Φ).wf_univ
  wf_exist := (pcnfToDQBF Φ).wf_exist
  wf_disjoint := (pcnfToDQBF Φ).wf_disjoint
  wf_deps y hy :=
    ⟨((pcnfToDQBF Φ).wf_deps y hy).1.filter _,
      fun u hu => ((pcnfToDQBF Φ).wf_deps y hy).2 u (List.mem_filter.mp hu).1⟩
  wf_matrix := (pcnfToDQBF Φ).wf_matrix

private theorem dropUnivDQBF_step_imp (Φ : PCNF) (u : Nat) (rem : List Nat) :
    DQBFTrue (dropUnivDQBF Φ (u :: rem)) → DQBFTrue (dropUnivDQBF Φ rem) := by
  by_cases hu_univ : quantOf Φ.qprefix u = some .univ
  · rintro ⟨f, hf, hsat⟩
    let M := nonTautMatrix Φ
    let R := rrsReachPred Φ u M
    let f' : Nat → QAssign → Bool := fun y α =>
      if isPureSign M y true then true
      else if isPureSign M y false then false
      else if decide (y ∈ innerExistVars Φ u) && !decide (u ∈ depRRS Φ y) then
        f y (updateAssign α u false)
      else f y α
    have hsub_deps : ∀ y, ∀ w ∈ (dropUnivDQBF Φ (u :: rem)).depSet y,
        w ≠ u → w ∈ (dropUnivDQBF Φ rem).depSet y := by
      intro y w hw hwu
      simp only [dropUnivDQBF, List.mem_filter, decide_eq_true_eq, List.mem_cons] at hw ⊢
      rcases hw with ⟨hw_std, hw_rrs | hwu' | hw_rem⟩
      · exact ⟨hw_std, Or.inl hw_rrs⟩
      · exact absurd hwu' hwu
      · exact ⟨hw_std, Or.inr hw_rem⟩
    refine ⟨f', ?_, fun α => (evalMatrix_eq_true_iff Φ.matrix _).mpr fun C hC => ?_⟩
    · intro y hy α₁ α₂ hag
      dsimp only [f']
      by_cases hpT : isPureSign M y true = true
      · simp [hpT]
      · by_cases hpF : isPureSign M y false = true
        · simp [hpT, hpF]
        · simp only [hpT, hpF, Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (decide (y ∈ innerExistVars Φ u) && !decide (u ∈ depRRS Φ y)) = true
          · simp only [hcond, ↓reduceIte]
            refine hf y hy _ _ fun w hw => ?_
            by_cases hwu : w = u
            · subst hwu; simp only [updateAssign_self]
            · rw [updateAssign_ne _ hwu, updateAssign_ne _ hwu]
              exact hag w (hsub_deps y w hw hwu)
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine hf y hy α₁ α₂ fun w hw => ?_
            by_cases hwu : w = u
            · subst hwu
              have hw_std : w ∈ depStd Φ y := (List.mem_filter.mp hw).1
              have hy_inner : y ∈ innerExistVars Φ w := (mem_innerExistVars_iff_imp Φ w y).mpr
                ⟨mem_pcnfToDQBF_existVars_imp hy, (mem_depStd_spec_imp hw_std).2⟩
              have hw_rrs : w ∈ depRRS Φ y := by
                by_contra hnin
                have htr : (decide (y ∈ innerExistVars Φ w) && !decide (w ∈ depRRS Φ y)) = true :=
                  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hy_inner, decide_eq_false hnin ▸ rfl⟩
                exact absurd htr hcond
              exact hag w (List.mem_filter.mpr ⟨hw_std, decide_eq_true (Or.inl hw_rrs)⟩)
            · exact hag w (hsub_deps y w hw hwu)
    · by_cases hC_nt : isNonTaut C = true
      · have hCM : C ∈ M := List.mem_filter.mpr ⟨hC, hC_nt⟩
        have hlit_sat : ∀ (l : QLit) (α₀ : QAssign),
            (∀ b, isPureSign M l.var b = true → l.sign = b) →
            (l.var ∈ (pcnfToDQBF Φ).existVars →
              (isPureSign M l.var true = false → isPureSign M l.var false = false →
                f' l.var α = f l.var α₀)) →
            (l.var ∉ (pcnfToDQBF Φ).existVars → α l.var = α₀ l.var) →
            l.eval ((dropUnivDQBF Φ (u :: rem)).skolemPlay f α₀) = true →
            l.eval ((dropUnivDQBF Φ rem).skolemPlay f' α) = true := by
          intro l α₀ hp_sign hf_eq hα_eq hev
          by_cases hle : l.var ∈ (pcnfToDQBF Φ).existVars
          · dsimp only [QLit.eval]
            rw [DQBF.skolemPlay_exist _ _ (show l.var ∈ (dropUnivDQBF Φ rem).existVars from hle)]
            dsimp only [QLit.eval] at hev
            rw [DQBF.skolemPlay_exist _ _
              (show l.var ∈ (dropUnivDQBF Φ (u :: rem)).existVars from hle)] at hev
            by_cases hpT : isPureSign M l.var true = true
            · dsimp only [f']
              simp only [hpT, ↓reduceIte, hp_sign true hpT, beq_self_eq_true]
            · by_cases hpF : isPureSign M l.var false = true
              · dsimp only [f']
                simp only [hpT, Bool.false_eq_true, ↓reduceIte, hpF, hp_sign false hpF,
                  beq_self_eq_true]
              · have hpTf := Bool.eq_false_iff.mpr hpT
                have hpFf := Bool.eq_false_iff.mpr hpF
                rw [hf_eq hle hpTf hpFf]
                exact hev
          · dsimp only [QLit.eval]
            rw [DQBF.skolemPlay_non_exist _ _
              (show l.var ∉ (dropUnivDQBF Φ rem).existVars from hle)]
            dsimp only [QLit.eval] at hev
            rw [DQBF.skolemPlay_non_exist _ _
              (show l.var ∉ (dropUnivDQBF Φ (u :: rem)).existVars from hle)] at hev
            rw [hα_eq hle]
            exact hev
        have hp_C_lit : ∀ {l : QLit}, l ∈ C → ∀ b, isPureSign M l.var b = true → l.sign = b := by
          intro l hl b hpure
          have hnin := not_mem_of_isPureSign_imp hpure hCM
          cases hbs : b <;> cases hls : l.sign
          · rfl
          · exfalso; exact hnin (by rcases l with ⟨v, s⟩; cases hbs; cases hls; exact hl)
          · exfalso; exact hnin (by rcases l with ⟨v, s⟩; cases hbs; cases hls; exact hl)
          · rfl
        cases hRC : R C with
        | true =>
            obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff C _).mp
              ((evalMatrix_eq_true_iff Φ.matrix _).mp (hsat α) C hC)
            refine (QClause.eval_eq_true_iff C _).mpr ⟨l, hl, ?_⟩
            refine hlit_sat l α (hp_C_lit hl) (fun hle hpT hpF => ?_) (fun _ => rfl) hev
            dsimp only [f']
            simp only [hpT, hpF, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : (decide (l.var ∈ innerExistVars Φ u) &&
                !decide (u ∈ depRRS Φ l.var)) = true
            · exfalso
              obtain ⟨hinner, hnot_rrs⟩ := Bool.and_eq_true_iff.mp hcond
              have hlt := ((mem_innerExistVars_iff_imp Φ u l.var).mp
                (of_decide_eq_true hinner)).2
              have hu_std : u ∈ depStd Φ l.var := mem_depStd_of_spec_imp hu_univ hlt
              have hu_rrs := mem_depRRS_of_reach_imp hu_std hCM hRC hl rfl
              rw [decide_eq_true hu_rrs] at hnot_rrs
              cases hnot_rrs
            · simp [hcond]
        | false =>
            let α₀ := updateAssign α u false
            obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff C _).mp
              ((evalMatrix_eq_true_iff Φ.matrix _).mp (hsat α₀) C hC)
            have hlu_ne : l.var ≠ u := by
              intro hlu
              have hseed := rrsReachPred_seed_imp Φ u M hl hlu
              change R C = true at hseed
              rw [hRC] at hseed
              cases hseed
            refine (QClause.eval_eq_true_iff C _).mpr ⟨l, hl, ?_⟩
            refine hlit_sat l α₀ (hp_C_lit hl) (fun hle hpT hpF => ?_)
              (fun _ => (updateAssign_ne α hlu_ne false).symm) hev
            dsimp only [f']
            simp only [hpT, hpF, Bool.false_eq_true, ↓reduceIte]
            by_cases hinner : l.var ∈ innerExistVars Φ u
            · have hnin_rrs : u ∉ depRRS Φ l.var := by
                intro hu_rrs
                simp only [depRRS, List.mem_filter, rrsReachClausesOf, List.any_eq_true,
                  decide_eq_true_eq] at hu_rrs
                obtain ⟨_, C₁, ⟨hC₁M, hRC₁⟩, l₁, hl₁, hly₁⟩ := hu_rrs
                have hpure := pure_of_reach_and_nonReach_imp hinner hC₁M hRC₁ hl₁ hly₁
                  hCM hRC hl rfl
                cases hsl : l.sign
                · rw [hsl] at hpure; rw [hpF] at hpure; cases hpure
                · rw [hsl] at hpure; rw [hpT] at hpure; cases hpure
              simp only [decide_eq_true hinner, decide_eq_false hnin_rrs, Bool.not_false,
                Bool.and_self, ↓reduceIte]
              rfl
            · simp only [decide_eq_false hinner, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              refine hf l.var hle α α₀ fun w hw => ?_
              have hwu : w ≠ u := by
                intro hwe; subst hwe
                have hw_std : w ∈ depStd Φ l.var := (List.mem_filter.mp hw).1
                exact hinner ((mem_innerExistVars_iff_imp Φ w l.var).mpr
                  ⟨mem_pcnfToDQBF_existVars_imp hle, (mem_depStd_spec_imp hw_std).2⟩)
              exact (updateAssign_ne α hwu false).symm
      · have htaut : isTautology C = true := by
          dsimp only [isNonTaut] at hC_nt
          cases ht : isTautology C <;> simp_all
        exact eval_of_isTautology htaut _
  · rintro ⟨f, hf, hsat⟩
    refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun w hw => hag w ?_, hsat⟩
    simp only [dropUnivDQBF, List.mem_filter, decide_eq_true_eq, List.mem_cons] at hw ⊢
    rcases hw with ⟨hw_std, hw_rrs | rfl | hw_rem⟩
    · exact ⟨hw_std, Or.inl hw_rrs⟩
    · exfalso; exact hu_univ (mem_depStd_spec_imp hw_std).1
    · exact ⟨hw_std, Or.inr hw_rem⟩

private theorem dropUnivDQBF_many_imp (Φ : PCNF) :
    ∀ rem : List Nat, DQBFTrue (dropUnivDQBF Φ rem) → DQBFTrue (dropUnivDQBF Φ [])
  | [], h => h
  | u :: rem, h => dropUnivDQBF_many_imp Φ rem (dropUnivDQBF_step_imp Φ u rem h)

/-- **Constructive Henkin–Skolem Soundness of `D^{rrs}` (`BBP '20/'24`):**
for every closed `PCNF`, `evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ depRRS)`. -/
theorem depRRS_sound : SoundDepScheme depRRS := by
  intro Φ
  constructor
  · intro hev
    obtain ⟨f, hf, hsat⟩ := (depStd_sound Φ).mp hev
    have hinit : DQBFTrue (dropUnivDQBF Φ (pcnfToDQBF Φ).univVars) := by
      refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun w hw => hag w ?_, hsat⟩
      have hw' := (mem_pcnfWithDeps_depSet_iff Φ depStd y w).mp hw
      exact List.mem_filter.mpr ⟨hw'.2, decide_eq_true (Or.inr hw'.1)⟩
    obtain ⟨f', hf', hsat'⟩ := dropUnivDQBF_many_imp Φ (pcnfToDQBF Φ).univVars hinit
    refine ⟨f', fun y hy α₁ α₂ hag => hf' y hy α₁ α₂ fun w hw => hag w ?_, hsat'⟩
    simp only [dropUnivDQBF, List.mem_filter, decide_eq_true_eq, List.not_mem_nil, or_false] at hw
    exact (mem_pcnfWithDeps_depSet_iff Φ depRRS y w).mpr
      ⟨((pcnfToDQBF Φ).wf_deps y hy).2 w (depRRS_subset_depStd Φ y w hw.2), hw.2⟩
  · exact evalPCNF_of_dqbfTrue_subStd (fun y u => depRRS_subset_depStd Φ y u)

/-- One round of unit propagation over clause list `F` from literal trail `A`. Returns `none` iff
some clause of `F` is completely falsified by `A`. -/
def unitPropRound (F : List QClause) (A : List QLit) : Option (List QLit) :=
  match F with
  | [] => some A
  | D :: rest =>
      match D.filter (fun k => !litFalsified A k) with
      | [] => none
      | k :: ks =>
          if ks.all (fun k' => decide (k' = k)) then
            unitPropRound rest (if k ∈ A then A else k :: A)
          else
            unitPropRound rest A

/-- Multi-round bounded unit propagation checking whether `F ∧ ¬C ⊢₁ ⊥` within `rounds` sweeps. -/
def unitPropConflictLoop (F : List QClause) : Nat → List QLit → Bool
  | 0, _ => false
  | n + 1, A =>
      match unitPropRound F A with
      | none => true
      | some A' => unitPropConflictLoop F n A'

/-- Computable asymmetric-tautology (unit-propagation implication) test `F ⊨₁ C`. -/
def unitPropImplies (F : List QClause) (C : QClause) : Bool :=
  unitPropConflictLoop F (F.length + 1) (C.map qlitNeg)

private theorem unitPropRound_sound_imp : ∀ {F : List QClause} {a : QAssign},
    evalMatrix F a = true → ∀ {A A' : List QLit},
    (∀ k ∈ A, k.eval a = true) → unitPropRound F A = some A' → ∀ k ∈ A', k.eval a = true
  | [], _, _, A, A', hA, hres => by
      simp only [unitPropRound, Option.some.injEq] at hres
      exact hres ▸ hA
  | D :: rest, a, hF, A, A', hA, hres => by
      have hD : QClause.eval D a = true := (evalMatrix_eq_true_iff _ a).mp hF D List.mem_cons_self
      have hrest : evalMatrix rest a = true :=
        (evalMatrix_eq_true_iff _ a).mpr fun c hc =>
          (evalMatrix_eq_true_iff _ a).mp hF c (List.mem_cons_of_mem _ hc)
      obtain ⟨k₀, hk₀D, hk₀⟩ := (QClause.eval_eq_true_iff D a).mp hD
      have hk₀nf : litFalsified A k₀ = false := by
        unfold litFalsified
        refine decide_eq_false fun hm => ?_
        have h := hA _ hm
        rw [eval_qlitNeg, hk₀] at h
        cases h
      have hk₀f : k₀ ∈ D.filter (fun k => !litFalsified A k) :=
        List.mem_filter.mpr ⟨hk₀D, by rw [hk₀nf]; rfl⟩
      dsimp only [unitPropRound] at hres
      generalize D.filter (fun k => !litFalsified A k) = fl at hk₀f hres
      cases fl with
      | nil => cases hk₀f
      | cons k ks =>
          dsimp only at hres
          split at hres
          · rename_i hall
            have hkk : k₀ = k := (List.mem_cons.mp hk₀f).elim id fun hm =>
              of_decide_eq_true (List.all_eq_true.mp hall _ hm)
            subst hkk
            refine unitPropRound_sound_imp hrest (fun z hz => ?_) hres
            split at hz
            · exact hA z hz
            · exact (List.mem_cons.mp hz).elim (fun h => h ▸ hk₀) (hA z)
          · exact unitPropRound_sound_imp hrest hA hres

private theorem unitPropConflictLoop_sound_imp {F : List QClause} {a : QAssign}
    (hF : evalMatrix F a = true) :
    ∀ (n : Nat) (A : List QLit), (∀ k ∈ A, k.eval a = true) →
      unitPropConflictLoop F n A = false
  | 0, _, _ => rfl
  | n + 1, A, hA => by
      dsimp only [unitPropConflictLoop]
      cases hr : unitPropRound F A with
      | none =>
          exfalso
          have hfalse : ∀ (G : List QClause) (B : List QLit),
              evalMatrix G a = true → (∀ k ∈ B, k.eval a = true) →
              unitPropRound G B ≠ none := by
            intro G
            induction G with
            | nil => intro B _ _; simp [unitPropRound]
            | cons D rest ih =>
                intro B hG hB hnone
                have hD := (evalMatrix_eq_true_iff _ a).mp hG D List.mem_cons_self
                have hrest := (evalMatrix_eq_true_iff _ a).mpr fun c hc =>
                  (evalMatrix_eq_true_iff _ a).mp hG c (List.mem_cons_of_mem _ hc)
                obtain ⟨k₀, hk₀D, hk₀⟩ := (QClause.eval_eq_true_iff D a).mp hD
                have hk₀nf : litFalsified B k₀ = false := by
                  unfold litFalsified
                  refine decide_eq_false fun hm => by
                    have h := hB _ hm; rw [eval_qlitNeg, hk₀] at h; cases h
                have hk₀f : k₀ ∈ D.filter (fun k => !litFalsified B k) :=
                  List.mem_filter.mpr ⟨hk₀D, by rw [hk₀nf]; rfl⟩
                dsimp only [unitPropRound] at hnone
                generalize D.filter (fun k => !litFalsified B k) = fl at hk₀f hnone
                cases fl with
                | nil => cases hk₀f
                | cons k ks =>
                    dsimp only at hnone
                    split at hnone
                    · rename_i hall
                      have hkk : k₀ = k := (List.mem_cons.mp hk₀f).elim id fun hm =>
                        of_decide_eq_true (List.all_eq_true.mp hall _ hm)
                      subst hkk
                      refine ih _ hrest (fun z hz => ?_) hnone
                      split at hz
                      · exact hB z hz
                      · exact (List.mem_cons.mp hz).elim (fun h => h ▸ hk₀) (hB z)
                    · exact ih B hrest hB hnone
          exact hfalse F A hF hA hr
      | some A' =>
          exact unitPropConflictLoop_sound_imp hF n A' (unitPropRound_sound_imp hF hA hr)

/-- Soundness of `unitPropImplies`: if `unitPropImplies F C = true`, then every model of `F`
satisfies `C`. -/
theorem unitPropImplies_sound {F : List QClause} {C : QClause}
    (h : unitPropImplies F C = true) {a : QAssign} (hF : evalMatrix F a = true) :
    QClause.eval C a = true := by
  cases hc : QClause.eval C a with
  | true => rfl
  | false =>
      have hall := (QClause.eval_eq_false_iff C a).mp hc
      have hA : ∀ k ∈ C.map qlitNeg, k.eval a = true := by
        intro k hk; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk; rw [eval_qlitNeg, hall l hl]; rfl
      have hff := unitPropConflictLoop_sound_imp hF (F.length + 1) (C.map qlitNeg) hA
      unfold unitPropImplies at h; rw [hff] at h; cases h

/-- Single greedy implication-pruning pass retaining an irredundant core of non-tautological
clauses. -/
def impPruneLoop : List QClause → List QClause → List QClause
  | kept, [] => kept
  | kept, C :: rest =>
      if unitPropImplies (kept ++ rest) C then impPruneLoop kept rest
      else impPruneLoop (kept ++ [C]) rest

/-- Tautology-free and unit-implication-free core matrix of `Φ` (`BBP '20/'24`). -/
def impCoreMatrix (Φ : PCNF) : List QClause := impPruneLoop [] (nonTautMatrix Φ)

private theorem impPruneLoop_subset_imp : ∀ (kept rest : List QClause) {D : QClause},
    D ∈ impPruneLoop kept rest → D ∈ kept ∨ D ∈ rest
  | kept, [], _, h => Or.inl h
  | kept, C :: rest, _, h => by
      dsimp only [impPruneLoop] at h; split at h
      · exact (impPruneLoop_subset_imp kept rest h).imp_right (List.mem_cons_of_mem _)
      · refine (impPruneLoop_subset_imp (kept ++ [C]) rest h).elim (fun h1 => ?_)
          (fun h2 => Or.inr (List.mem_cons_of_mem _ h2))
        rcases List.mem_append.mp h1 with ha | hb
        · exact Or.inl ha
        · exact Or.inr (List.mem_singleton.mp hb ▸ List.mem_cons_self)

/-- Every clause remaining in `impCoreMatrix Φ` belongs to `nonTautMatrix Φ`. -/
theorem mem_nonTautMatrix_of_mem_impCoreMatrix {Φ : PCNF} {C : QClause}
    (hC : C ∈ impCoreMatrix Φ) : C ∈ nonTautMatrix Φ :=
  (impPruneLoop_subset_imp [] (nonTautMatrix Φ) hC).elim (fun h => by cases h) id

private theorem evalMatrix_impPruneLoop_imp (a : QAssign) :
    ∀ (rest kept : List QClause),
      evalMatrix (impPruneLoop kept rest) a = true ↔ evalMatrix (kept ++ rest) a = true
  | [], kept => by simp [impPruneLoop]
  | C :: rest, kept => by
      dsimp only [impPruneLoop]; split
      · rename_i himp
        rw [evalMatrix_impPruneLoop_imp a rest kept]
        simp only [evalMatrix_eq_true_iff, List.mem_append, List.mem_cons]
        constructor
        · intro h D hD
          rcases hD with hDk | rfl | hDr
          · exact h D (Or.inl hDk)
          · exact unitPropImplies_sound himp ((evalMatrix_eq_true_iff _ a).mpr fun X hX =>
              h X (List.mem_append.mp hX))
          · exact h D (Or.inr hDr)
        · intro h D hD; rcases hD with hDk | hDr
          · exact h D (Or.inl hDk)
          · exact h D (Or.inr (Or.inr hDr))
      · rw [evalMatrix_impPruneLoop_imp a rest (kept ++ [C])]
        simp only [evalMatrix_eq_true_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro h D hD; rcases hD with hDk | rfl | hDr
          · exact h D (Or.inl (Or.inl hDk))
          · exact h D (Or.inl (Or.inr rfl))
          · exact h D (Or.inr hDr)
        · intro h D hD; rcases hD with (hDk | rfl) | hDr
          · exact h D (Or.inl hDk)
          · exact h D (Or.inr (Or.inl rfl))
          · exact h D (Or.inr (Or.inr hDr))

/-- Removing tautological and unit-implied clauses preserves matrix satisfaction on EVERY
assignment `a`. -/
theorem evalMatrix_impCoreMatrix_iff (Φ : PCNF) (a : QAssign) :
    evalMatrix (impCoreMatrix Φ) a = true ↔ evalMatrix Φ.matrix a = true := by
  unfold impCoreMatrix; rw [evalMatrix_impPruneLoop_imp a (nonTautMatrix Φ) []]
  simp only [List.nil_append, evalMatrix_eq_true_iff, nonTautMatrix, List.mem_filter]
  constructor
  · intro h C hC
    by_cases hnt : isNonTaut C = true
    · exact h C ⟨hC, hnt⟩
    · have htaut : isTautology C = true := by dsimp only [isNonTaut] at hnt; cases ht : isTautology C <;> simp_all
      exact eval_of_isTautology htaut a
  · intro h C hC; exact h C hC.1

/-- Construct the semantically equivalent pruned `PCNF` over `impCoreMatrix Φ`. -/
def impPrunedPCNF (Φ : PCNF) : PCNF where
  qprefix := Φ.qprefix
  matrix := impCoreMatrix Φ
  wf_prefix := Φ.wf_prefix
  wf_matrix C hC l hl := Φ.wf_matrix C (List.mem_filter.mp (mem_nonTautMatrix_of_mem_impCoreMatrix hC)).1 l hl

private theorem evalPCNF_impPrunedPCNF_imp (Φ : PCNF) : evalPCNF (impPrunedPCNF Φ) = evalPCNF Φ := by
  have hmat : ∀ a : QAssign, evalMatrix (impPrunedPCNF Φ).matrix a = evalMatrix Φ.matrix a :=
    fun a => Bool.eq_iff_iff.mpr (evalMatrix_impCoreMatrix_iff Φ a)
  apply Bool.eq_iff_iff.mpr
  rw [evalPCNF_eq_true_iff_exists_existStrategy, evalPCNF_eq_true_iff_exists_existStrategy]
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨⟨E.resp, fun x hx α₁ α₂ hag => E.respects_prefix x hx α₁ α₂ hag⟩, fun α => ?_⟩
    have h1 := hE α; change evalMatrix (impPrunedPCNF Φ).matrix (E.playAssign α) = true at h1; rwa [hmat] at h1
  · rintro ⟨E, hE⟩
    refine ⟨⟨E.resp, fun x hx α₁ α₂ hag => E.respects_prefix x hx α₁ α₂ hag⟩, fun α => ?_⟩
    change evalMatrix (impPrunedPCNF Φ).matrix (E.playAssign α) = true; rw [hmat]; exact hE α

/-- **Implication-Free Dependency Scheme (`D^{imp}`, `BBP '20/'24`):** restricts reflexive
resolution paths to the tautology-free and unit-implication-free core matrix `impCoreMatrix Φ`. -/
def depImp (Φ : PCNF) (y : Nat) : List Nat :=
  (depStd Φ y).filter fun u =>
    (rrsReachClausesOf Φ u (impCoreMatrix Φ)).any fun c => c.any fun l => decide (l.var = y)

private theorem rrsPredIter_mono_universe_imp (Φ : PCNF) (u : Nat) {M₁ M₂ : List QClause}
    (hsub : ∀ c ∈ M₁, c ∈ M₂) :
    ∀ (k : Nat) {p₁ p₂ : QClause → Bool}, (∀ c ∈ M₁, p₁ c = true → p₂ c = true) →
      ∀ c ∈ M₁, rrsPredIter Φ u M₁ k p₁ c = true → rrsPredIter Φ u M₂ k p₂ c = true
  | 0, _, _, hp, c, hc, h1 => hp c hc h1
  | k + 1, p₁, p₂, hp, c, hc, h1 => by
      refine rrsPredIter_mono_universe_imp Φ u hsub k (fun d hd hstep => ?_) c hc h1
      simp only [rrsPredStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hstep ⊢
      rcases hstep with hp1 | ⟨e, he1, he2, hedge⟩
      · exact Or.inl (hp d hd hp1)
      · exact Or.inr ⟨e, hsub e he1, hp e he1 he2, hedge⟩

private theorem rrsPredIter_succ_mono_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) :
    ∀ (k : Nat) (p : QClause → Bool) {c : QClause},
      rrsPredIter Φ u M₀ k p c = true → rrsPredIter Φ u M₀ (k + 1) p c = true
  | 0, p, _, hc => rrsPredStep_mono_imp Φ u M₀ p hc
  | k + 1, p, _, hc => rrsPredIter_succ_mono_imp Φ u M₀ k (rrsPredStep Φ u M₀ p) hc

private theorem rrsPredIter_mono_steps_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause)
    {p : QClause → Bool} {c : QClause} {a b : Nat} (hab : a ≤ b)
    (h : rrsPredIter Φ u M₀ a p c = true) : rrsPredIter Φ u M₀ b p c = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simpa using h
  | succ d ih => rw [← Nat.add_assoc]; exact rrsPredIter_succ_mono_imp Φ u M₀ _ _ ih

/-- `D^{imp} ⊆ D^{rrs}` pointwise for every formula and variable. -/
theorem depImp_subset_depRRS (Φ : PCNF) (y u : Nat) :
    u ∈ depImp Φ y → u ∈ depRRS Φ y := by
  intro hu
  simp only [depImp, depRRS, List.mem_filter, rrsReachClausesOf, List.any_eq_true,
    decide_eq_true_eq] at hu ⊢
  obtain ⟨hstd, C, ⟨hC_core, hRC⟩, l, hl, hly⟩ := hu
  have hCM := mem_nonTautMatrix_of_mem_impCoreMatrix hC_core
  refine ⟨hstd, C, ⟨hCM, ?_⟩, l, hl, hly⟩
  dsimp only [rrsReachPred] at hRC ⊢
  have hsub : ∀ d ∈ impCoreMatrix Φ, d ∈ nonTautMatrix Φ :=
    fun d hd => mem_nonTautMatrix_of_mem_impCoreMatrix hd
  by_cases hlen : (impCoreMatrix Φ).length ≤ (nonTautMatrix Φ).length
  · exact rrsPredIter_mono_steps_imp Φ u (nonTautMatrix Φ) hlen
      (rrsPredIter_mono_universe_imp Φ u hsub _ (fun _ _ h => h) C hC_core hRC)
  · have hstep_fix : ∀ d ∈ nonTautMatrix Φ, ∀ d' ∈ nonTautMatrix Φ,
        rrsReachPred Φ u (nonTautMatrix Φ) d = true → rrsClauseEdge Φ u d d' = true →
        rrsReachPred Φ u (nonTautMatrix Φ) d' = true :=
      fun d hd d' hd' h1 hedge => rrsReachPred_closed_imp Φ u (nonTautMatrix Φ) hd hd' h1 hedge
    have hreach_sub : ∀ (m : Nat) (p : QClause → Bool),
        (∀ d ∈ impCoreMatrix Φ, p d = true →
          rrsReachPred Φ u (nonTautMatrix Φ) d = true) →
        ∀ c ∈ impCoreMatrix Φ, rrsPredIter Φ u (impCoreMatrix Φ) m p c = true →
          rrsReachPred Φ u (nonTautMatrix Φ) c = true := by
      intro m
      induction m with
      | zero => intro p hp c hc hpc; exact hp c hc hpc
      | succ m ihn =>
          intro p hp c hc hpc
          refine ihn (rrsPredStep Φ u (impCoreMatrix Φ) p) (fun d hd hstep => ?_) c hc hpc
          simp only [rrsPredStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hstep
          rcases hstep with hpd | ⟨e, he_core, hpe, hedge⟩
          · exact hp d hd hpd
          · exact hstep_fix e (hsub e he_core) d (hsub d hd) (hp e he_core hpe) hedge
    exact hreach_sub (impCoreMatrix Φ).length _
      (fun d _ hseed => rrsPredIter_mono_imp Φ u (nonTautMatrix Φ) _ _ hseed) C hC_core hRC

/-- `D^{imp} ⊆ D^{std}` pointwise for every formula and variable. -/
theorem depImp_subset_depStd (Φ : PCNF) (y u : Nat) :
    u ∈ depImp Φ y → u ∈ depStd Φ y := fun h => depRRS_subset_depStd Φ y u (depImp_subset_depRRS Φ y u h)

private theorem rrsPredIter_impPruned_imp (Φ : PCNF) (u : Nat) (M₀ : List QClause) :
    ∀ (k : Nat) (p : QClause → Bool) (c : QClause),
      rrsPredIter (impPrunedPCNF Φ) u M₀ k p c = rrsPredIter Φ u M₀ k p c
  | 0, _, _ => rfl
  | k + 1, p, c => rrsPredIter_impPruned_imp Φ u M₀ k (rrsPredStep Φ u M₀ p) c

/-- **Constructive Henkin–Skolem Soundness of `D^{imp}` (`BBP '20/'24`):**
for every closed `PCNF`, `evalPCNF Φ = true ↔ DQBFTrue (pcnfWithDeps Φ depImp)`. -/
theorem depImp_sound : SoundDepScheme depImp := by
  intro Φ
  constructor
  · intro hev
    have hev_core : evalPCNF (impPrunedPCNF Φ) = true := by rwa [evalPCNF_impPrunedPCNF_imp Φ]
    obtain ⟨f, hf, hsat⟩ := (depRRS_sound (impPrunedPCNF Φ)).mp hev_core
    have hstd_eq : ∀ y, depStd (impPrunedPCNF Φ) y = depStd Φ y := fun _ => rfl
    have hnonTaut_core : nonTautMatrix (impPrunedPCNF Φ) = impCoreMatrix Φ := by
      unfold nonTautMatrix impPrunedPCNF
      rw [List.filter_eq_self]
      intro C hC
      exact (List.mem_filter.mp (mem_nonTautMatrix_of_mem_impCoreMatrix hC)).2
    have hrrs_eq : ∀ y, depRRS (impPrunedPCNF Φ) y = depImp Φ y := by
      intro y
      simp only [depRRS, depImp, rrsReachClausesOf, rrsReachPred, hstd_eq, hnonTaut_core]
      refine List.filter_congr fun u _ => ?_
      have hfilt :
          (impCoreMatrix Φ).filter
              (rrsPredIter (impPrunedPCNF Φ) u (impCoreMatrix Φ) (impCoreMatrix Φ).length
                fun c => c.any fun l => decide (l.var = u)) =
            (impCoreMatrix Φ).filter
              (rrsPredIter Φ u (impCoreMatrix Φ) (impCoreMatrix Φ).length
                fun c => c.any fun l => decide (l.var = u)) :=
        List.filter_congr fun c _ => rrsPredIter_impPruned_imp Φ u (impCoreMatrix Φ) _ _ c
      rw [hfilt]
    refine ⟨f, fun y hy α₁ α₂ hag => hf y hy α₁ α₂ fun u hu => hag u ?_, fun α => ?_⟩
    · rw [mem_pcnfWithDeps_depSet_iff] at hu ⊢
      exact ⟨hu.1, (hrrs_eq y).symm ▸ hu.2⟩
    · have hs := hsat α
      change evalMatrix (impCoreMatrix Φ) ((pcnfWithDeps Φ depImp).skolemPlay f α) = true at hs
      exact (evalMatrix_impCoreMatrix_iff Φ ((pcnfWithDeps Φ depImp).skolemPlay f α)).mp hs
  · exact evalPCNF_of_dqbfTrue_subStd (fun y u => depImp_subset_depStd Φ y u)

/-- **Concrete `decide`-verified `D^{imp} ⊂ D^{rrs} ⊂ D^{std}` Separation Witness (`BBP '20/'24`):**
`∀ v(0) ∀ u(1) ∃ a(2), y(3) : (u ∨ a) ∧ (¬a ∨ y) ∧ ¬y ∧ a`.
- `0 ∈ D^{std}(3)` while `0 ∉ D^{rrs}(3)` (`D^{rrs} ⊂ D^{std}`);
- `1 ∈ D^{rrs}(3)` via the resolution path `u → a → y` while `1 ∉ D^{imp}(3)` because `(u ∨ a)` is
  unit-implied by `a` (`D^{imp} ⊂ D^{rrs}`). -/
def bbpDiffPCNF : PCNF where
  qprefix := [(.univ, 0), (.univ, 1), (.exist, 2), (.exist, 3)]
  matrix := [[⟨1, true⟩, ⟨2, true⟩], [⟨2, false⟩, ⟨3, true⟩], [⟨3, false⟩], [⟨2, true⟩]]
  wf_prefix := by decide
  wf_matrix := by decide

/-- `decide`-verified strict hierarchy `D^{imp} ⊂ D^{rrs} ⊂ D^{std}` on `bbpDiffPCNF`. -/
theorem bbp_scheme_strict_hierarchy :
    (0 ∈ depStd bbpDiffPCNF 3 ∧ 0 ∉ depRRS bbpDiffPCNF 3) ∧
    (1 ∈ depRRS bbpDiffPCNF 3 ∧ 1 ∉ depImp bbpDiffPCNF 3) ∧
    (∀ (Φ : PCNF) (y u : Nat), u ∈ depImp Φ y → u ∈ depRRS Φ y) ∧
    (∀ (Φ : PCNF) (y u : Nat), u ∈ depRRS Φ y → u ∈ depStd Φ y) ∧
    evalPCNF bbpDiffPCNF = false := by
  refine ⟨by decide, by decide, fun Φ y u => depImp_subset_depRRS Φ y u,
    fun Φ y u => depRRS_subset_depStd Φ y u, by decide⟩

/-! ## Section 2: Dependency-Parameterized `QD-Res` & `DQU-Res` Calculi -/

/-- Dependency-parameterized `Q(D)-Resolution` refutation of closed `PCNF` `Φ`. -/
abbrev QDResProof (D : DepScheme) (Φ : PCNF) := DQResProof (pcnfWithDeps Φ D)

/-- Dependency-parameterized `Q(D)U-Resolution` refutation of closed `PCNF` `Φ`. -/
abbrev QDUResProof (D : DepScheme) (Φ : PCNF) := DQUResProof (pcnfWithDeps Φ D)

/-- Unconditional soundness of `QDResProof D Φ` for any sound dependency scheme `D`. -/
theorem qdres_sound_of_soundDepScheme {D : DepScheme} (hD : SoundDepScheme D) {Φ : PCNF}
    (π : QDResProof D Φ) : evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true => exact absurd ((hD Φ).mp hev) (dqres_sound π)

/-- Unconditional soundness of `QDUResProof D Φ` for any sound dependency scheme `D`. -/
theorem qdures_sound_of_soundDepScheme {D : DepScheme} (hD : SoundDepScheme D) {Φ : PCNF}
    (π : QDUResProof D Φ) : evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true => exact absurd ((hD Φ).mp hev) (dqures_sound π)

/-- Unconditional soundness of `Q(D^{rrs})-Res` and `Q(D^{imp})-Res` (`Q-Res` and `QU-Res`). -/
theorem qdres_schemes_sound {Φ : PCNF} :
    (QDResProof depStd Φ → evalPCNF Φ = false) ∧
    (QDResProof depRRS Φ → evalPCNF Φ = false) ∧
    (QDResProof depImp Φ → evalPCNF Φ = false) ∧
    (QDUResProof depStd Φ → evalPCNF Φ = false) ∧
    (QDUResProof depRRS Φ → evalPCNF Φ = false) ∧
    (QDUResProof depImp Φ → evalPCNF Φ = false) :=
  ⟨qdres_sound_of_soundDepScheme depStd_sound,
   qdres_sound_of_soundDepScheme depRRS_sound,
   qdres_sound_of_soundDepScheme depImp_sound,
   qdures_sound_of_soundDepScheme depStd_sound,
   qdures_sound_of_soundDepScheme depRRS_sound,
   qdures_sound_of_soundDepScheme depImp_sound⟩

private theorem dqStepsValid_mono_deps_imp {allow : Bool} {Φ₁ Φ₂ : DQBF}
    (hU : Φ₁.univVars = Φ₂.univVars) (hE : Φ₁.existVars = Φ₂.existVars)
    (hM : Φ₁.matrix = Φ₂.matrix) (hsub : ∀ y u, u ∈ Φ₂.depSet y → u ∈ Φ₁.depSet y) :
    ∀ (prev : List QClause) (steps : List DQResStep),
      dqStepsValid allow Φ₁ prev steps = true → dqStepsValid allow Φ₂ prev steps = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [dqStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, dqStepsValid_mono_deps_imp hU hE hM hsub (prev ++ [s.clause]) ss hv.2⟩
      have hs := hv.1
      cases s with
      | axiomClause c =>
          simpa only [DQResStep.isValid, hM] using hs
      | univRed u idx c =>
          dsimp only [DQResStep.isValid] at hs ⊢
          cases hget : prev[idx]? with
          | none => rw [hget] at hs; cases hs
          | some c₀ =>
              rw [hget] at hs
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not, ← hU, ← hE] at hs ⊢
              refine ⟨⟨⟨⟨hs.1.1.1.1, fun l hl => ?_⟩, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
              rcases hs.1.1.1.2 l hl with h1 | h2
              · exact Or.inl h1
              · exact Or.inr fun hm => h2 (hsub l.var u hm)
      | resolve p iL iR c =>
          simpa only [DQResStep.isValid, ← hU, ← hE] using hs

/-- Monotone dependency-scheme `p`-simulation (`1×` identity translation): shrinking `D` (`D₂ ⊆ D₁`)
strictly enlarges both `Q(D)-Res` and `Q(D)U-Res` proof sets with zero step overhead. -/
theorem qdres_mono_deps_sim {D₁ D₂ : DepScheme} {Φ : PCNF}
    (hsub : ∀ y u, u ∈ D₂ Φ y → u ∈ D₁ Φ y) :
    (∀ π : QDResProof D₁ Φ, ∃ π' : QDResProof D₂ Φ, π'.size = π.size) ∧
    (∀ π : QDUResProof D₁ Φ, ∃ π' : QDUResProof D₂ Φ, π'.size = π.size) := by
  have hsub_dq : ∀ y u, u ∈ (pcnfWithDeps Φ D₂).depSet y → u ∈ (pcnfWithDeps Φ D₁).depSet y := by
    intro y u hu
    obtain ⟨h1, h2⟩ := (mem_pcnfWithDeps_depSet_iff Φ D₂ y u).mp hu
    exact (mem_pcnfWithDeps_depSet_iff Φ D₁ y u).mpr ⟨h1, hsub y u h2⟩
  refine ⟨fun π => ⟨⟨π.steps,
    dqStepsValid_mono_deps_imp (Φ₁ := pcnfWithDeps Φ D₁) (Φ₂ := pcnfWithDeps Φ D₂)
      rfl rfl rfl hsub_dq [] π.steps π.valid,
    π.nonempty, π.last_nil⟩, rfl⟩,
   fun π => ⟨⟨π.steps,
    dqStepsValid_mono_deps_imp (Φ₁ := pcnfWithDeps Φ D₁) (Φ₂ := pcnfWithDeps Φ D₂)
      rfl rfl rfl hsub_dq [] π.steps π.valid,
    π.nonempty, π.last_nil⟩, rfl⟩⟩

/-- Direct explicit `QDResProof depImp bbpDiffPCNF` separation refutation on `bbpDiffPCNF`. -/
def bbpDiffQDResImp : QDResProof depImp bbpDiffPCNF where
  steps :=
    [ .axiomClause [⟨2, true⟩]
    , .axiomClause [⟨2, false⟩, ⟨3, true⟩]
    , .resolve 2 0 1 [⟨3, true⟩]
    , .axiomClause [⟨3, false⟩]
    , .resolve 3 2 3 []
    ]
  valid := by decide
  nonempty := by decide
  last_nil := by decide

/-! ## Section 3: `IndExtFrege + ∀-red` (`Chew–Peitl '25`), Soundness, & Unguarded Negative Control -/

/-- An **indicator-extension definition** `(conds, body)` introducing fresh variable `z` via the
universally guarded biconditional `⋀_{(u, b) ∈ conds} (u = b) → (z ↔ body)`. -/
structure IndExtDef where
  conds : List (Nat × Bool)
  body : PForm
  deriving DecidableEq, Repr

/-- Encode a single universal conditioning equality `u = b` as a `PForm` literal. -/
def condLitToPForm (ub : Nat × Bool) : PForm :=
  if ub.2 then PForm.var ub.1 else (PForm.var ub.1).neg

/-- Wrap `φ` under all conditioning literals `(u = b) ∈ conds`. -/
def condsImp (conds : List (Nat × Bool)) (φ : PForm) : PForm :=
  PForm.wrapImp (conds.map condLitToPForm) φ

/-- Guarded extension axiom `(⋀_{(u,b) ∈ conds} u = b) → (z ↔ body)`. -/
def indExtAxiom (z : Nat) (d : IndExtDef) : PForm :=
  condsImp d.conds ((PForm.var z).iff d.body)

/-- Ordered list of guarded extension axioms starting at variable `base`. -/
def indExtHyps : Nat → List IndExtDef → List PForm
  | _, [] => []
  | base, d :: rest => indExtAxiom base d :: indExtHyps (base + 1) rest

/-- Strict variable upper bound over all universal, existential, and matrix variables of `Φ`. -/
def dqbfVarBound (Φ : DQBF) : Nat :=
  (Φ.univVars ++ Φ.existVars ++ Φ.matrix.flatMap (List.map QLit.var)).foldr
    (fun v acc => max (v + 1) acc) 0

/-- Encode all matrix clauses of `Φ : DQBF` as propositional `PForm` hypotheses. -/
def dqbfMatrixPForms (Φ : DQBF) : List PForm :=
  Φ.matrix.map qClauseToPForm

/-- Computable duplicate-free check for lists of natural numbers. -/
def nodupNatsBool : List Nat → Bool
  | [] => true
  | x :: xs => !decide (x ∈ xs) && nodupNatsBool xs

private theorem nodupNatsBool_eq_true_iff_imp : ∀ xs : List Nat,
    nodupNatsBool xs = true ↔ xs.Nodup
  | [] => by simp [nodupNatsBool]
  | x :: xs => by
      simp only [nodupNatsBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.nodup_cons, nodupNatsBool_eq_true_iff_imp xs]

/-- Computable validity check for an acyclic indicator-extension block starting at `base`:
each `defs[j]` uses only variables `< base + j`, conditions solely on duplicate-free universal
variables of `Φ`. -/
def indExtExtValid (Φ : DQBF) : Nat → List IndExtDef → Bool
  | _, [] => true
  | base, d :: rest =>
      decide (d.body.maxVarSucc ≤ base) &&
      d.conds.all (fun ub => decide (ub.1 ∈ Φ.univVars)) &&
      nodupNatsBool (d.conds.map Prod.fst) &&
      indExtExtValid Φ (base + 1) rest

/-- Lookup dependency set of variable `v` in base `Φ` + computed extension table `tbl`. -/
def lookupIndExtDeps (Φ : DQBF) (base : Nat) (tbl : List (List Nat)) (v : Nat) : List Nat :=
  if v < base then
    if v ∈ Φ.existVars then Φ.depSet v else [v]
  else if v - base < tbl.length then
    tbl.getD (v - base) []
  else [v]

/-- Sequentially build the Henkin dependency table for indicator extensions: each `z = base + j`
collects dependencies of variables occurring in `d.body` and **removes** conditioned universal
variables `u ∈ d.conds.map Prod.fst`. -/
def buildIndExtDeps (Φ : DQBF) (base : Nat) :
    List IndExtDef → List (List Nat) → List (List Nat)
  | [], acc => acc
  | d :: rest, acc =>
      let rawDeps := d.body.varsList.flatMap (lookupIndExtDeps Φ base acc)
      let condUs := d.conds.map Prod.fst
      let filtered := rawDeps.filter fun u => !decide (u ∈ condUs)
      buildIndExtDeps Φ base rest (acc ++ [dedupNats filtered])

/-- Effective Henkin dependency set `indExtDeps Φ base defs v` of variable `v` (original or
indicator extension). -/
def indExtDeps (Φ : DQBF) (base : Nat) (defs : List IndExtDef) (v : Nat) : List Nat :=
  lookupIndExtDeps Φ base (buildIndExtDeps Φ base defs []) v

/-- Computable universal-reduction admissibility check under Henkin dependencies: every variable `v`
occurring in `φ` is either `u` itself or satisfies `u ∉ indExtDeps Φ base defs v`. -/
def pformIndVarsAllowed (Φ : DQBF) (base : Nat) (defs : List IndExtDef) (u : Nat) : PForm → Bool
  | .var v => decide (v = u) || !decide (u ∈ indExtDeps Φ base defs v)
  | .bot => true
  | .imp α β => pformIndVarsAllowed Φ base defs u α && pformIndVarsAllowed Φ base defs u β

/-- Specification of `pformIndVarsAllowed`. -/
theorem pformIndVarsAllowed_iff (Φ : DQBF) (base : Nat) (defs : List IndExtDef) (u : Nat) :
    ∀ φ : PForm, pformIndVarsAllowed Φ base defs u φ = true ↔
      ∀ v : Nat, φ.occursIn v = true → v = u ∨ u ∉ indExtDeps Φ base defs v
  | .var w => by
      simp only [pformIndVarsAllowed, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, PForm.occursIn]
      exact ⟨fun h v hv => hv ▸ h, fun h => h w rfl⟩
  | .bot => by
      simp only [pformIndVarsAllowed, PForm.occursIn, Bool.false_eq_true, false_implies, implies_true]
  | .imp α β => by
      simp only [pformIndVarsAllowed, Bool.and_eq_true, PForm.occursIn, Bool.or_eq_true,
        pformIndVarsAllowed_iff Φ base defs u α, pformIndVarsAllowed_iff Φ base defs u β]
      exact ⟨fun ⟨h1, h2⟩ v hv => hv.elim (h1 v) (h2 v),
        fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩⟩

/-- Single inference step in `IndExtFrege + ∀-red` (`Chew–Peitl '25`): propositional Frege step
from `indExtHyps ++ dqbfMatrixPForms` or dependency-respecting universal reduction `∀-red`. -/
inductive IndExtStep where
  | prop (s : GenFregeStep pformLang)
  | univRed (u : Nat) (b : Bool) (idx : Nat) (concl : PForm)

/-- Formula produced by an `IndExtStep`. -/
def IndExtStep.formula : IndExtStep → PForm
  | .prop s => s.formula stdPFormRules
  | .univRed _ _ _ concl => concl

/-- Unified decidable local validity checker parameterized by extension+matrix hypothesis list `hyps`. -/
def indExtStepCheck (hyps : List PForm) (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) : IndExtStep → Bool
  | .prop s =>
      s.isValid hyps stdPFormRules prev &&
      decide ((s.formula stdPFormRules).maxVarSucc ≤ base + defs.length)
  | .univRed u b idx concl =>
      match prev[idx]? with
      | none => false
      | some φ₀ =>
          decide (u ∈ Φ.univVars) &&
          pformIndVarsAllowed Φ base defs u φ₀ &&
          decide (concl = pformSubstBool u b φ₀)

/-- Decidable local validity checker for an `IndExtStep`. -/
def IndExtStep.isValid (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) : IndExtStep → Bool :=
  indExtStepCheck (indExtHyps base defs ++ dqbfMatrixPForms Φ) Φ base defs prev

/-- Accumulate derived formulas along a list of `IndExtStep`s. -/
def indExtRun (prev : List PForm) : List IndExtStep → List PForm
  | [] => prev
  | s :: ss => indExtRun (prev ++ [s.formula]) ss

/-- Sequential validity checker parameterized by hypothesis list `hyps`. -/
def indExtStepsCheck (hyps : List PForm) (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) : List IndExtStep → Bool
  | [] => true
  | s :: ss => indExtStepCheck hyps Φ base defs prev s &&
      indExtStepsCheck hyps Φ base defs (prev ++ [s.formula]) ss

/-- Sequential validity checker for a list of `IndExtStep`s. -/
def indExtStepsValid (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) (ss : List IndExtStep) : Bool :=
  indExtStepsCheck (indExtHyps base defs ++ dqbfMatrixPForms Φ) Φ base defs prev ss

/-- **`IndExtFrege + ∀-red` Refutation of `Φ : DQBF` (`Chew–Peitl '25`):**
Extended Frege over `{var, bot, imp}` with guarded indicator-extension definitions
`(⋀_{(u,b) ∈ conds} u = b) → (z ↔ body)` and dependency-isolated universal reduction deriving
`PForm.bot`. -/
structure IndExtFregeProof (Φ : DQBF) where
  base : Nat
  base_ge : dqbfVarBound Φ ≤ base
  defs : List IndExtDef
  extValid : indExtExtValid Φ base defs = true
  steps : List IndExtStep
  valid : indExtStepsValid Φ base defs [] steps = true
  nonempty : steps ≠ []
  last_bot : (steps.getLast nonempty).formula = PForm.bot

/-- Total formula symbol size of an `IndExtFregeProof`. -/
def IndExtFregeProof.proofSize {Φ : DQBF} (π : IndExtFregeProof Φ) : Nat :=
  PForm.listFormSize (indExtHyps π.base π.defs) +
    (π.steps.map IndExtStep.formula).foldl (fun acc φ => acc + φ.formSize) 0 + 1

/-- Total line count of an `IndExtFregeProof` (number of indicator extensions plus steps). -/
def IndExtFregeProof.proofLines {Φ : DQBF} (π : IndExtFregeProof Φ) : Nat :=
  π.defs.length + π.steps.length

private theorem mem_foldr_max_succ_imp (v : Nat) : ∀ xs : List Nat,
    v ∈ xs → v + 1 ≤ xs.foldr (fun x acc => max (x + 1) acc) 0
  | [], h => by cases h
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_foldr_max_succ_imp v xs h') (Nat.le_max_right _ _)

/-- Every universal variable of `Φ` is strictly below `dqbfVarBound Φ`. -/
theorem lt_dqbfVarBound_of_mem_univ {Φ : DQBF} {u : Nat} (hu : u ∈ Φ.univVars) :
    u < dqbfVarBound Φ :=
  mem_foldr_max_succ_imp u _ (List.mem_append_left _ (List.mem_append_left _ hu))

/-- Every existential variable of `Φ` is strictly below `dqbfVarBound Φ`. -/
theorem lt_dqbfVarBound_of_mem_exist {Φ : DQBF} {y : Nat} (hy : y ∈ Φ.existVars) :
    y < dqbfVarBound Φ :=
  mem_foldr_max_succ_imp y _ (List.mem_append_left _ (List.mem_append_right _ hy))

/-- Every literal variable in `Φ.matrix` is strictly below `dqbfVarBound Φ`. -/
theorem lt_dqbfVarBound_of_mem_matrix {Φ : DQBF} {c : QClause} (hc : c ∈ Φ.matrix)
    {l : QLit} (hl : l ∈ c) : l.var < dqbfVarBound Φ :=
  mem_foldr_max_succ_imp l.var _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩))

/-- Every hypothesis in `dqbfMatrixPForms Φ` has `maxVarSucc ≤ dqbfVarBound Φ`. -/
theorem dqbfMatrixPForms_maxVarSucc_le (Φ : DQBF) :
    ∀ h ∈ dqbfMatrixPForms Φ, h.maxVarSucc ≤ dqbfVarBound Φ := by
  intro h hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  exact maxVarSucc_qClauseToPForm_le c (fun _ hl => lt_dqbfVarBound_of_mem_matrix hc hl)

/-- All hypotheses `dqbfMatrixPForms Φ` hold under `a` iff `evalMatrix Φ.matrix a = true`. -/
theorem dqbfMatrixPForms_eval_iff (Φ : DQBF) (a : QAssign) :
    (∀ h ∈ dqbfMatrixPForms Φ, h.eval a = true) ↔ evalMatrix Φ.matrix a = true := by
  rw [evalMatrix_eq_true_iff]
  constructor
  · intro hall c hc
    have h := hall (qClauseToPForm c) (List.mem_map_of_mem hc)
    rwa [eval_qClauseToPForm] at h
  · intro hall h hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    rw [eval_qClauseToPForm]
    exact hall c hc

private theorem eval_condLitToPForm_iff_imp (ub : Nat × Bool) (ρ : Nat → Bool) :
    (condLitToPForm ub).eval ρ = true ↔ ρ ub.1 = ub.2 := by
  rcases ub with ⟨u, b⟩
  cases b <;> simp [condLitToPForm, PForm.eval]

private theorem eval_condsImp_iff_imp (φ : PForm) (ρ : Nat → Bool) :
    ∀ conds : List (Nat × Bool),
      (condsImp conds φ).eval ρ = true ↔
        ((∀ ub ∈ conds, ρ ub.1 = ub.2) → φ.eval ρ = true)
  | [] => by simp [condsImp]
  | ub :: conds => by
      have ih := eval_condsImp_iff_imp φ ρ conds
      change ((condLitToPForm ub).imp (condsImp conds φ)).eval ρ = true ↔ _
      simp only [PForm.eval, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons]
      rw [ih, Bool.eq_false_iff]
      constructor
      · intro h hall
        rcases h with hne | hrest
        · exact False.elim (hne ((eval_condLitToPForm_iff_imp ub ρ).mpr (hall ub (Or.inl rfl))))
        · exact hrest fun x hx => hall x (Or.inr hx)
      · intro h
        by_cases h1 : (condLitToPForm ub).eval ρ = true
        · right
          intro hall
          exact h fun x hx => hx.elim (fun he => he ▸ (eval_condLitToPForm_iff_imp ub ρ).mp h1)
            (hall x)
        · exact Or.inl h1

/-- Clamp universal conditioning pairs `conds` onto assignment `α`. -/
def clampConds (α : QAssign) (conds : List (Nat × Bool)) : QAssign :=
  conds.foldr (fun ub a => updateAssign a ub.1 ub.2) α

private theorem clampConds_mem_imp (α : QAssign) :
    ∀ (conds : List (Nat × Bool)), (conds.map Prod.fst).Nodup →
      ∀ ub ∈ conds, clampConds α conds ub.1 = ub.2
  | [], _, _, h => by cases h
  | ⟨u, b⟩ :: cs, hnd, ⟨w, c⟩, hmem => by
      obtain ⟨hunin, hcs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [clampConds, List.foldr_cons]
      rcases List.mem_cons.mp hmem with heq | hrest
      · injection heq with hwu hbc
        subst hwu; subst hbc
        exact updateAssign_self _ _ _
      · have hwu : w ≠ u := fun he => hunin (he ▸ List.mem_map.mpr ⟨(w, c), hrest, rfl⟩)
        rw [updateAssign_ne _ hwu]
        exact clampConds_mem_imp α cs hcs_nd ⟨w, c⟩ hrest

private theorem clampConds_not_mem_imp (α : QAssign) :
    ∀ (conds : List (Nat × Bool)) {w : Nat},
      w ∉ conds.map Prod.fst → clampConds α conds w = α w
  | [], _, _ => rfl
  | ⟨u, b⟩ :: cs, w, hw => by
      have hne : w ≠ u := fun h => hw (h ▸ List.mem_cons_self)
      have hwcs : w ∉ cs.map Prod.fst := fun h => hw (List.mem_cons_of_mem _ h)
      dsimp only [clampConds, List.foldr_cons]
      rw [updateAssign_ne _ hne]
      exact clampConds_not_mem_imp α cs hwcs

private theorem clampConds_eq_self_of_match_imp (α : QAssign) (conds : List (Nat × Bool))
    (hmatch : ∀ ub ∈ conds, α ub.1 = ub.2) :
    clampConds α conds = α := by
  funext w
  induction conds with
  | nil => rfl
  | cons ub cs ih =>
      dsimp only [clampConds, List.foldr_cons]
      by_cases hwu : w = ub.1
      · subst hwu
        rw [updateAssign_self]
        exact (hmatch ub List.mem_cons_self).symm
      · rw [updateAssign_ne _ hwu]
        exact ih fun x hx => hmatch x (List.mem_cons_of_mem _ hx)

/-- Auxiliary accumulator implementing sequential indicator-extension evaluation. -/
def indExtPlayAux (g : QAssign → Nat → Bool) (base : Nat) :
    List IndExtDef → QAssign → Nat → Bool
  | [], α, v => g α v
  | d :: rest, α, v =>
      let g' : QAssign → Nat → Bool := fun β w =>
        if w = base then d.body.eval (g (clampConds β d.conds)) else g β w
      indExtPlayAux g' (base + 1) rest α v

/-- Top-level semantic valuation for `Φ` extended with `IndExtDef`s starting at `base`:
each `base + j` evaluates `d.body` on all prior variables under `clampConds α d.conds`. -/
def indExtPlay (Φ : DQBF) (f : Nat → QAssign → Bool) (base : Nat)
    (defs : List IndExtDef) (α : QAssign) (v : Nat) : Bool :=
  indExtPlayAux (fun β => Φ.skolemPlay f β) base defs α v

private theorem indExtPlayAux_lt_imp (g : QAssign → Nat → Bool) (base : Nat) :
    ∀ (defs : List IndExtDef) (α : QAssign) {v : Nat},
      v < base → indExtPlayAux g base defs α v = g α v
  | [], _, _, _ => rfl
  | _ :: rest, α, v, hv => by
      have hne : v ≠ base := by omega
      dsimp only [indExtPlayAux]
      rw [indExtPlayAux_lt_imp _ (base + 1) rest α (by omega)]
      simp [hne]

/-- `indExtPlay` preserves `Φ.skolemPlay f` on every variable strictly below `base`. -/
theorem indExtPlay_lt (Φ : DQBF) (f : Nat → QAssign → Bool) (base : Nat)
    (defs : List IndExtDef) (α : QAssign) {v : Nat} (hv : v < base) :
    indExtPlay Φ f base defs α v = Φ.skolemPlay f α v :=
  indExtPlayAux_lt_imp _ base defs α hv

private theorem indExtPlayAux_satisfies_imp (Φ : DQBF) :
    ∀ (defs : List IndExtDef) (base : Nat) (g : QAssign → Nat → Bool),
      (∀ u ∈ Φ.univVars, u < base) →
      (∀ u ∈ Φ.univVars, ∀ β, g β u = β u) →
      indExtExtValid Φ base defs = true →
      ∀ α, ∀ h ∈ indExtHyps base defs, h.eval (indExtPlayAux g base defs α) = true
  | [], _, _, _, _, _, _, _, hm => by cases hm
  | d :: rest, base, g, hbu, hgu, hval, α, h, hm => by
      simp only [indExtExtValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨hbody_le, hcond_u⟩, hcond_nd⟩, hrest_val⟩ := hval
      let g' : QAssign → Nat → Bool := fun β w =>
        if w = base then d.body.eval (g (clampConds β d.conds)) else g β w
      have hbu' : ∀ u ∈ Φ.univVars, u < base + 1 := fun u hu => Nat.lt_succ_of_lt (hbu u hu)
      have hgu' : ∀ u ∈ Φ.univVars, ∀ β, g' β u = β u := by
        intro u hu β
        have hne : u ≠ base := Nat.ne_of_lt (hbu u hu)
        dsimp only [g']
        simp only [hne, ↓reduceIte]
        exact hgu u hu β
      simp only [indExtHyps, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · dsimp only [indExtPlayAux, indExtAxiom]
        rw [eval_condsImp_iff_imp]
        intro hmatch
        have hall_u : ∀ ub ∈ d.conds, α ub.1 = ub.2 := by
          intro ub hub
          have hu_mem : ub.1 ∈ Φ.univVars := of_decide_eq_true (List.all_eq_true.mp hcond_u ub hub)
          have hlhs := hmatch ub hub
          rw [indExtPlayAux_lt_imp g' (base + 1) rest α (Nat.lt_succ_of_lt (hbu ub.1 hu_mem)),
            hgu' ub.1 hu_mem α] at hlhs
          exact hlhs
        simp only [PForm.eval_iff, PForm.eval]
        have hself : indExtPlayAux g' (base + 1) rest α base =
            d.body.eval (g (clampConds α d.conds)) := by
          rw [indExtPlayAux_lt_imp g' (base + 1) rest α (Nat.lt_succ_self base)]
          simp [g']
        have hbody_eq : d.body.eval (indExtPlayAux g' (base + 1) rest α) =
            d.body.eval (g (clampConds α d.conds)) := by
          rw [clampConds_eq_self_of_match_imp α d.conds hall_u]
          apply PForm.eval_congr_occurs d.body
          intro w hw
          have hwlt : w < base := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hw) hbody_le
          rw [indExtPlayAux_lt_imp g' (base + 1) rest α (Nat.lt_succ_of_lt hwlt)]
          simp [g', Nat.ne_of_lt hwlt]
        rw [hself, hbody_eq, beq_self_eq_true]
      · exact indExtPlayAux_satisfies_imp Φ rest (base + 1) g' hbu' hgu' hrest_val α h hrest

/-- **`indExtPlay` satisfies every guarded indicator-extension axiom in `indExtHyps`.** -/
theorem indExtPlay_satisfies (Φ : DQBF) (f : Nat → QAssign → Bool) {base : Nat}
    (hge : dqbfVarBound Φ ≤ base) {defs : List IndExtDef}
    (hval : indExtExtValid Φ base defs = true) (α : QAssign) :
    ∀ h ∈ indExtHyps base defs, h.eval (indExtPlay Φ f base defs α) = true :=
  indExtPlayAux_satisfies_imp Φ defs base (fun β => Φ.skolemPlay f β)
    (fun _ hu => Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_univ hu) hge)
    (fun u hu β => DQBF.skolemPlay_non_exist f β (Φ.wf_disjoint u hu))
    hval α

private theorem mem_dedupNats_imp (v : Nat) : ∀ xs : List Nat, v ∈ dedupNats xs ↔ v ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [dedupNats]
      split
      · rename_i hx
        rw [mem_dedupNats_imp v xs, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hx) id⟩
      · simp [mem_dedupNats_imp v xs]

private theorem indExtPlayAux_respects_deps_imp (Φ : DQBF) (origBase : Nat) :
    ∀ (defs : List IndExtDef) (acc : List (List Nat)) (g : QAssign → Nat → Bool),
      indExtExtValid Φ (origBase + acc.length) defs = true →
      (∀ (v : Nat) (α₁ α₂ : QAssign),
        (∀ u ∈ lookupIndExtDeps Φ origBase acc v, α₁ u = α₂ u) →
        g α₁ v = g α₂ v) →
      ∀ (v : Nat) (α₁ α₂ : QAssign),
        (∀ u ∈ lookupIndExtDeps Φ origBase (buildIndExtDeps Φ origBase defs acc) v,
          α₁ u = α₂ u) →
        indExtPlayAux g (origBase + acc.length) defs α₁ v =
          indExtPlayAux g (origBase + acc.length) defs α₂ v
  | [], _, g, _, hg, v, α₁, α₂, hag => hg v α₁ α₂ hag
  | d :: rest, acc, g, hval, hg, v, α₁, α₂, hag => by
      simp only [indExtExtValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨_, _⟩, hcond_nd⟩, hrest_val⟩ := hval
      have hnd : (d.conds.map Prod.fst).Nodup := (nodupNatsBool_eq_true_iff_imp _).mp hcond_nd
      let rawDeps := d.body.varsList.flatMap (lookupIndExtDeps Φ origBase acc)
      let condUs := d.conds.map Prod.fst
      let depEntry := dedupNats (rawDeps.filter fun u => !decide (u ∈ condUs))
      let acc' := acc ++ [depEntry]
      let g' : QAssign → Nat → Bool := fun β w =>
        if w = origBase + acc.length then d.body.eval (g (clampConds β d.conds)) else g β w
      have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
      have hg' : ∀ (w : Nat) (β₁ β₂ : QAssign),
          (∀ u ∈ lookupIndExtDeps Φ origBase acc' w, β₁ u = β₂ u) →
          g' β₁ w = g' β₂ w := by
        intro w β₁ β₂ hβ
        dsimp only [g']
        by_cases hwb : w = origBase + acc.length
        · simp only [hwb, ↓reduceIte]
          have hdep_w : lookupIndExtDeps Φ origBase acc' w = depEntry := by
            subst hwb
            simp only [lookupIndExtDeps, show ¬(origBase + acc.length < origBase) from by omega,
              ↓reduceIte, Nat.add_sub_cancel_left, hacc'_len, Nat.lt_succ_self]
            simp [acc']
          rw [hdep_w] at hβ
          apply PForm.eval_congr_occurs d.body
          intro x hx
          refine hg x (clampConds β₁ d.conds) (clampConds β₂ d.conds) fun u hu => ?_
          by_cases huc : u ∈ condUs
          · obtain ⟨p, hp, hpu⟩ := List.mem_map.mp huc
            subst hpu
            rw [clampConds_mem_imp β₁ d.conds hnd p hp, clampConds_mem_imp β₂ d.conds hnd p hp]
          · have hu_entry : u ∈ depEntry := by
              rw [mem_dedupNats_imp]
              refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, ?_, hu⟩,
                decide_eq_false huc ▸ rfl⟩
              exact (PForm.mem_varsList_iff d.body x).mpr hx
            rw [clampConds_not_mem_imp β₁ d.conds huc, clampConds_not_mem_imp β₂ d.conds huc]
            exact hβ u hu_entry
        · simp only [hwb, ↓reduceIte]
          refine hg w β₁ β₂ fun u hu => hβ u ?_
          dsimp only [lookupIndExtDeps] at hu ⊢
          by_cases hw0 : w < origBase
          · simpa only [hw0, ↓reduceIte] using hu
          · simp only [hw0, ↓reduceIte] at hu ⊢
            by_cases hwa : w - origBase < acc.length
            · have hwa' : w - origBase < acc'.length := by rw [hacc'_len]; omega
              simp only [hwa, ↓reduceIte] at hu
              simp only [hwa', ↓reduceIte, acc', List.getD_eq_getElem?_getD,
                List.getElem?_append_left hwa]
              exact hu
            · have hgt : ¬ (w - origBase < acc'.length) := by rw [hacc'_len]; omega
              simp only [hwa, hgt, ↓reduceIte] at hu ⊢
              exact hu
      have hrest' : indExtExtValid Φ (origBase + acc'.length) rest = true := by
        simpa only [hacc'_len, Nat.add_assoc] using hrest_val
      have ih := indExtPlayAux_respects_deps_imp Φ origBase rest acc' g' hrest' hg' v α₁ α₂
      simpa only [indExtPlayAux, buildIndExtDeps, hacc'_len, Nat.add_assoc] using ih hag

/-- **Dependency Isolation for `indExtPlay` (`Chew–Peitl '25`):**
if two universal assignments `α₁, α₂` agree on `indExtDeps Φ base defs v`, then
`indExtPlay Φ f base defs α₁ v = indExtPlay Φ f base defs α₂ v`. -/
theorem indExtPlay_congr_deps (Φ : DQBF) (f : Nat → QAssign → Bool)
    (hf : RespectsHenkinDeps Φ f) {base : Nat} (hge : dqbfVarBound Φ ≤ base)
    (defs : List IndExtDef) (hval : indExtExtValid Φ base defs = true) (v : Nat)
    {α₁ α₂ : QAssign} (hag : ∀ u ∈ indExtDeps Φ base defs v, α₁ u = α₂ u) :
    indExtPlay Φ f base defs α₁ v = indExtPlay Φ f base defs α₂ v := by
  have hg0 : ∀ (w : Nat) (β₁ β₂ : QAssign),
      (∀ u ∈ lookupIndExtDeps Φ base [] w, β₁ u = β₂ u) →
      Φ.skolemPlay f β₁ w = Φ.skolemPlay f β₂ w := by
    intro w β₁ β₂ hβ
    by_cases hwe : w ∈ Φ.existVars
    · have hwb : w < base := Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_exist hwe) hge
      rw [DQBF.skolemPlay_exist _ _ hwe, DQBF.skolemPlay_exist _ _ hwe]
      refine hf w hwe β₁ β₂ fun u hu => hβ u ?_
      simpa [lookupIndExtDeps, hwb, hwe] using hu
    · rw [DQBF.skolemPlay_non_exist _ _ hwe, DQBF.skolemPlay_non_exist _ _ hwe]
      refine hβ w ?_
      dsimp only [lookupIndExtDeps]
      split
      · simp
      · simp
  exact indExtPlayAux_respects_deps_imp Φ base defs [] (fun β => Φ.skolemPlay f β)
    (by simpa using hval) hg0 v α₁ α₂ (by simpa [indExtDeps] using hag)

private theorem indExtStep_sound_skolem_imp {Φ : DQBF} (f : Nat → QAssign → Bool)
    (hf : RespectsHenkinDeps Φ f) (hsat : ∀ α, evalMatrix Φ.matrix (Φ.skolemPlay f α) = true)
    {base : Nat} (hge : dqbfVarBound Φ ≤ base) {defs : List IndExtDef}
    (hval : indExtExtValid Φ base defs = true) {prev : List PForm} {s : IndExtStep}
    (hprev : ∀ φ ∈ prev, ∀ α : QAssign, φ.eval (indExtPlay Φ f base defs α) = true)
    (hv : s.isValid Φ base defs prev = true) :
    ∀ α : QAssign, s.formula.eval (indExtPlay Φ f base defs α) = true := by
  intro α
  cases s with
  | prop gs =>
      simp only [IndExtStep.isValid, indExtStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hv
      let ρ := indExtPlay Φ f base defs α
      have hhyps : ∀ h ∈ indExtHyps base defs ++ dqbfMatrixPForms Φ, pformLang.eval ρ h = true := by
        intro h hm
        rcases List.mem_append.mp hm with hext | hmat
        · exact indExtPlay_satisfies Φ f hge hval α h hext
        · have hmv := Nat.le_trans (dqbfMatrixPForms_maxVarSucc_le Φ h hmat) hge
          have hcongr : h.eval ρ = h.eval (Φ.skolemPlay f α) :=
            PForm.eval_congr_occurs h fun v hv_occ =>
              indExtPlay_lt Φ f base defs α
                (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hmv)
          rw [show pformLang.eval ρ h = h.eval ρ from rfl, hcongr]
          exact (dqbfMatrixPForms_eval_iff Φ (Φ.skolemPlay f α)).mpr (hsat α) h hmat
      exact genFregeStep_sound stdPFormRules_sound hv.1 hhyps fun i hi => by
        have hi' : i < prev.length := hi
        change (prev.getD i PForm.bot).eval ρ = true
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hprev _ (List.getElem_mem hi') α
  | univRed u b idx concl =>
      dsimp only [IndExtStep.isValid, indExtStepCheck, IndExtStep.formula] at hv ⊢
      rcases hget : prev[idx]? with _ | φ₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨⟨hu_univ, hall⟩, rfl⟩ := hv
        let α' := updateAssign α u b
        have hφ₀ := hprev φ₀ (List.mem_of_getElem? hget) α'
        rw [eval_pformSubstBool, ← hφ₀]
        apply PForm.eval_congr_occurs φ₀
        intro v hv_occ
        rcases (pformIndVarsAllowed_iff Φ base defs u φ₀).mp hall v hv_occ with heq | hnin
        · subst heq
          have hv_lt : v < base :=
            Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_univ hu_univ) hge
          dsimp only [α']
          rw [updateAssign_self, indExtPlay_lt Φ f base defs (updateAssign α v b) hv_lt,
            DQBF.skolemPlay_non_exist _ _ (Φ.wf_disjoint v hu_univ), updateAssign_self]
        · have hvu : v ≠ u := by
            intro he; subst he
            have hvb : v < base :=
              Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_univ hu_univ) hge
            have hvd : v ∈ indExtDeps Φ base defs v := by
              simp only [indExtDeps, lookupIndExtDeps, hvb, ↓reduceIte,
                Φ.wf_disjoint v hu_univ]
              exact List.mem_cons_self
            exact hnin hvd
          rw [updateAssign_ne _ hvu]
          refine indExtPlay_congr_deps Φ f hf hge defs hval v fun w hw => ?_
          have hwu : w ≠ u := fun he => hnin (he ▸ hw)
          exact (updateAssign_ne α hwu b).symm

private theorem indExtSteps_sound_skolem_imp {Φ : DQBF} (f : Nat → QAssign → Bool)
    (hf : RespectsHenkinDeps Φ f) (hsat : ∀ α, evalMatrix Φ.matrix (Φ.skolemPlay f α) = true)
    {base : Nat} (hge : dqbfVarBound Φ ≤ base) {defs : List IndExtDef}
    (hval : indExtExtValid Φ base defs = true) :
    ∀ (steps : List IndExtStep) (prev : List PForm),
      indExtStepsValid Φ base defs prev steps = true →
      (∀ φ ∈ prev, ∀ α : QAssign, φ.eval (indExtPlay Φ f base defs α) = true) →
      ∀ φ ∈ indExtRun prev steps, ∀ α : QAssign, φ.eval (indExtPlay Φ f base defs α) = true
  | [], _, _, hprev, φ, hφ, α => hprev φ hφ α
  | s :: ss, prev, hv, hprev, φ, hφ, α => by
      simp only [indExtStepsValid, indExtStepsCheck, Bool.and_eq_true] at hv
      have hs := indExtStep_sound_skolem_imp f hf hsat hge hval hprev hv.1
      refine indExtSteps_sound_skolem_imp f hf hsat hge hval ss (prev ++ [s.formula]) hv.2
        (fun ψ hψ => ?_) φ hφ α
      rcases List.mem_append.mp hψ with h1 | h2
      · exact hprev ψ h1
      · rw [List.mem_singleton.mp h2]; exact hs

private theorem indExtRun_nil_eq_map_imp (ss : List IndExtStep) :
    indExtRun [] ss = ss.map IndExtStep.formula := by
  suffices h : ∀ prev : List PForm, indExtRun prev ss = prev ++ ss.map IndExtStep.formula from by
    simpa using h []
  induction ss with
  | nil => intro prev; exact (List.append_nil _).symm
  | cons s ss ih =>
      intro prev
      rw [indExtRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- **Unconditional Henkin–Skolem Soundness of `IndExtFrege + ∀-red` (`Chew–Peitl '25`):**
every `IndExtFregeProof Φ` refutation certifies `DQBFFalse Φ` (`[propext, Quot.sound]`). -/
theorem indExtFrege_sound {Φ : DQBF} (π : IndExtFregeProof Φ) : DQBFFalse Φ := by
  rintro ⟨f, hf, hsat⟩
  have hall := indExtSteps_sound_skolem_imp f hf hsat π.base_ge π.extValid π.steps [] π.valid
    (fun _ h => by cases h)
  have hlast_mem : (π.steps.getLast π.nonempty).formula ∈ indExtRun [] π.steps := by
    rw [indExtRun_nil_eq_map_imp]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hbot := hall _ hlast_mem (fun _ => false)
  rw [π.last_bot] at hbot
  cases hbot

/-- Corollary for closed prenex `PCNF`: every `IndExtFregeProof (pcnfToDQBF Φ)` certifies
`evalPCNF Φ = false`. -/
theorem indExtFrege_pcnf_sound {Φ : PCNF} (π : IndExtFregeProof (pcnfToDQBF Φ)) :
    evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true => exact absurd ((prenexQBF_to_dqbf_iff Φ).mpr hev) (indExtFrege_sound π)

/-! ### Negative Control: Omitting the Mandatory `u = b` Guard Makes `IndExtFrege + ∀-red` Unsound -/

/-- Unguarded extension axiom `(var z) ↔ body` omitting the mandatory `⋀_{(u,b) ∈ conds} u = b`
conditioning guard of Chew–Peitl '25. -/
def unguardedIndExtAxiom (z : Nat) (d : IndExtDef) : PForm :=
  (PForm.var z).iff d.body

/-- Unguarded extension hypotheses starting at variable `base`. -/
def unguardedIndExtHyps : Nat → List IndExtDef → List PForm
  | _, [] => []
  | base, d :: rest => unguardedIndExtAxiom base d :: unguardedIndExtHyps (base + 1) rest

/-- Local validity checker identical to `IndExtStep.isValid` EXCEPT reading unguarded extension
hypotheses while still removing `condVars` from `indExtDeps`. -/
def unguardedStepIsValid (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) (s : IndExtStep) : Bool :=
  indExtStepCheck (unguardedIndExtHyps base defs ++ dqbfMatrixPForms Φ) Φ base defs prev s

/-- Sequential validity checker for `UnguardedIndExtFregeProof`. -/
def unguardedStepsValid (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (prev : List PForm) (ss : List IndExtStep) : Bool :=
  indExtStepsCheck (unguardedIndExtHyps base defs ++ dqbfMatrixPForms Φ) Φ base defs prev ss

/-- Negative-control variant of `IndExtFregeProof` omitting ONLY the mandatory `u = b` guard on
extension axioms. -/
structure UnguardedIndExtFregeProof (Φ : DQBF) where
  base : Nat
  base_ge : dqbfVarBound Φ ≤ base
  defs : List IndExtDef
  extValid : indExtExtValid Φ base defs = true
  steps : List IndExtStep
  valid : unguardedStepsValid Φ base defs [] steps = true
  nonempty : steps ≠ []
  last_bot : (steps.getLast nonempty).formula = PForm.bot

/-- Explicit true `DQBF` `∀ u(0) ∃ x(1,{0}). (u ↔ x)` serving as the negative-control witness
demonstrating that dropping the `u = b` conditioning guard breaks soundness. -/
def guardWitnessDQBF : DQBF where
  univVars := [0]
  existVars := [1]
  depSet y := if y = 1 then [0] else []
  matrix := [[⟨0, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨1, true⟩]]
  wf_univ := by decide
  wf_exist := by decide
  wf_disjoint := by decide
  wf_deps := by decide
  wf_matrix := by decide

/-- `guardWitnessDQBF` is genuinely true under Henkin semantics (`decide`). -/
theorem guardWitnessDQBF_true : DQBFTrue guardWitnessDQBF := by decide

/-! ## Section 4: Validated `IndExtBuilder`, Size Accounting, & Guarded Necessity Proof -/

private def shiftGenFregeStepImp (off : Nat) : GenFregeStep pformLang → GenFregeStep pformLang
  | .hyp φ => .hyp φ
  | .rule idx prems σ => .rule idx (prems.map (off + ·)) σ

private theorem shiftGFStep_formula_imp (off : Nat) (s : GenFregeStep pformLang) :
    (shiftGenFregeStepImp off s).formula stdPFormRules = s.formula stdPFormRules := by
  cases s <;> rfl

private theorem genFregeRun_shift_imp (off : Nat) (prev : List pformLang.Form)
    (ss : List (GenFregeStep pformLang)) :
    ∀ pref : List pformLang.Form,
      genFregeRun stdPFormRules (prev ++ pref) (ss.map (shiftGenFregeStepImp off)) =
        prev ++ genFregeRun stdPFormRules pref ss := by
  induction ss with
  | nil => intro _; rfl
  | cons s rest ih =>
      intro pref
      simp only [List.map_cons, genFregeRun, shiftGFStep_formula_imp, List.append_assoc]
      exact ih (pref ++ [s.formula stdPFormRules])

private theorem mem_zip_map_add_imp (off a : Nat) (b : pformLang.Form) :
    ∀ (xs : List Nat) (ys : List pformLang.Form),
      (a, b) ∈ (xs.map (off + ·)).zip ys →
      ∃ a', (a', b) ∈ xs.zip ys ∧ off + a' = a
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h0 | htail
      · injection h0 with h01 h02
        subst h02
        exact ⟨x, List.mem_cons_self, h01.symm⟩
      · obtain ⟨a', ha', he⟩ := mem_zip_map_add_imp off a b xs ys htail
        exact ⟨a', List.mem_cons_of_mem _ ha', he⟩

private theorem genFregeStepsValid_shift_imp (hyps : List pformLang.Form) (off : Nat)
    (prev : List pformLang.Form) (hpre : prev.length = off) (ss : List (GenFregeStep pformLang)) :
    ∀ pref : List pformLang.Form,
      genFregeStepsValid hyps stdPFormRules pref ss = true →
      genFregeStepsValid hyps stdPFormRules (prev ++ pref) (ss.map (shiftGenFregeStepImp off)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro pref hv
      simp only [List.map_cons, genFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ?_⟩
      · cases s with
        | hyp _ => simpa [shiftGenFregeStepImp, GenFregeStep.isValid] using hv.1
        | rule idx prems σ =>
            have h1 := hv.1
            simp only [shiftGenFregeStepImp, GenFregeStep.isValid] at h1 ⊢
            split at h1 <;> [skip; cases h1]
            rename_i hidx
            simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
              List.all_eq_true, Prod.forall] at h1 ⊢
            refine ⟨h1.1, fun a b hm => ?_⟩
            obtain ⟨a', ha', rfl⟩ := mem_zip_map_add_imp off a b prems
              (stdPFormRules[idx]'hidx).premises hm
            have hmem := h1.2 a' b ha'
            refine ⟨by rw [List.length_append, hpre]; omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre,
              Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
            exact hmem.2
      · rw [shiftGFStep_formula_imp, List.append_assoc]
        exact ih (pref ++ [s.formula stdPFormRules]) hv.2

private def clampGFStepImp (N : Nat) : GenFregeStep pformLang → GenFregeStep pformLang
  | .hyp φ => .hyp (φ.subst (clampVars N))
  | .rule idx prems σ => .rule idx prems (fun v => (σ v).subst (clampVars N))

private def clampVarsLang (N : Nat) : Nat → pformLang.Form := clampVars N

private theorem clampGFStep_formula_imp (N : Nat) (s : GenFregeStep pformLang) :
    (clampGFStepImp N s).formula stdPFormRules =
      pformLang.subst (clampVarsLang N) (s.formula stdPFormRules) := by
  cases s with
  | hyp _ => rfl
  | rule idx prems σ =>
      dsimp only [clampGFStepImp, GenFregeStep.formula]
      by_cases hidx : idx < stdPFormRules.length
      · simp only [hidx, ↓reduceDIte]
        exact (PForm.subst_comp σ (clampVars N) _).symm
      · simp only [hidx, ↓reduceDIte]; rfl

private theorem map_append_singleton_imp {α β : Type} (f : α → β) (xs : List α) (x : α) :
    (xs ++ [x]).map f = xs.map f ++ [f x] := by simp

private theorem genFregeRun_clamp_imp (N : Nat) (ss : List (GenFregeStep pformLang)) :
    ∀ pref : List pformLang.Form,
      genFregeRun stdPFormRules (pref.map (pformLang.subst (clampVarsLang N)))
          (ss.map (clampGFStepImp N)) =
        (genFregeRun stdPFormRules pref ss).map (pformLang.subst (clampVarsLang N)) := by
  induction ss with
  | nil => intro _; rfl
  | cons s rest ih =>
      intro pref
      simp only [List.map_cons, genFregeRun, clampGFStep_formula_imp]
      rw [← map_append_singleton_imp]
      exact ih (pref ++ [s.formula stdPFormRules])

private theorem genFregeStepsValid_clamp_imp (hyps : List PForm) (N : Nat)
    (hhyps : ∀ h ∈ hyps, h.maxVarSucc ≤ N) (ss : List (GenFregeStep pformLang)) :
    ∀ pref : List pformLang.Form,
      genFregeStepsValid hyps stdPFormRules pref ss = true →
      genFregeStepsValid hyps stdPFormRules (pref.map (pformLang.subst (clampVarsLang N)))
        (ss.map (clampGFStepImp N)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro pref hv
      simp only [List.map_cons, genFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ?_⟩
      · cases s with
        | hyp φ =>
            simp only [clampGFStepImp, GenFregeStep.isValid, decide_eq_true_eq] at hv ⊢
            dsimp only [pformLang] at hv ⊢
            rw [PForm.subst_clampVars_of_le N (hhyps φ hv.1)]
            exact hv.1
        | rule idx prems σ =>
            have h1 := hv.1
            simp only [clampGFStepImp, GenFregeStep.isValid] at h1 ⊢
            split at h1 <;> [skip; cases h1]
            rename_i hidx
            simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
              List.all_eq_true, Prod.forall] at h1 ⊢
            refine ⟨h1.1, fun a b hm => ?_⟩
            have hmem := h1.2 a b hm
            refine ⟨hmem.1, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hmem.1, Option.map_some, Option.getD_some]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmem.1, Option.getD_some] at hmem
            rw [hmem.2]
            exact PForm.subst_comp σ (clampVars N) b
      · rw [clampGFStep_formula_imp N s, ← map_append_singleton_imp]
        exact ih (pref ++ [s.formula stdPFormRules]) hv.2

private theorem indExtStepsCheck_append_imp (hyps : List PForm) (Φ : DQBF) (base : Nat)
    (defs : List IndExtDef) (prev : List PForm) (s₁ s₂ : List IndExtStep) :
    indExtStepsCheck hyps Φ base defs prev (s₁ ++ s₂) =
      (indExtStepsCheck hyps Φ base defs prev s₁ &&
        indExtStepsCheck hyps Φ base defs (indExtRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [indExtStepsCheck, indExtRun]
  | cons _ _ ih => simp [List.cons_append, indExtStepsCheck, indExtRun, ih, Bool.and_assoc]

private theorem indExtRun_append_imp (prev : List PForm) (s₁ s₂ : List IndExtStep) :
    indExtRun prev (s₁ ++ s₂) = indExtRun (indExtRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons _ _ ih => simp [List.cons_append, indExtRun, ih]

private theorem indExtRun_prop_map_imp (prev : List pformLang.Form) (ss : List (GenFregeStep pformLang)) :
    indExtRun prev (ss.map IndExtStep.prop) = genFregeRun stdPFormRules prev ss := by
  induction ss generalizing prev with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem indExtRun_length_imp (prev : List PForm) (ss : List IndExtStep) :
    (indExtRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons _ rest ih =>
      rw [indExtRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem indExtStepsCheck_prop_map_imp (hyps : List PForm) (Φ : DQBF) (base : Nat)
    (defs : List IndExtDef) (prev : List pformLang.Form) (ss : List (GenFregeStep pformLang))
    (hval : genFregeStepsValid hyps stdPFormRules prev ss = true)
    (hmax : ∀ s ∈ ss, (s.formula stdPFormRules).maxVarSucc ≤ base + defs.length) :
    indExtStepsCheck hyps Φ base defs prev (ss.map IndExtStep.prop) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s rest ih =>
      simp only [genFregeStepsValid, Bool.and_eq_true] at hval
      simp only [List.map_cons, indExtStepsCheck, indExtStepCheck, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hval.1, hmax s List.mem_cons_self⟩, ?_⟩
      exact ih (prev ++ [s.formula stdPFormRules]) hval.2 fun x hx =>
        hmax x (List.mem_cons_of_mem _ hx)

private theorem maxVarSucc_pformSubstBool_imp {u N : Nat} (b : Bool) :
    ∀ {φ : PForm}, φ.maxVarSucc ≤ N → (pformSubstBool u b φ).maxVarSucc ≤ N
  | .var w, h => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.top, PForm.maxVarSucc]
      · simpa [hwu] using h
  | .bot, _ => Nat.zero_le N
  | .imp α β, h => by
      have h' := Nat.max_le.mp h
      dsimp only [pformSubstBool, PForm.subst, PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨maxVarSucc_pformSubstBool_imp b h'.1, maxVarSucc_pformSubstBool_imp b h'.2⟩

private theorem indExtAxiom_maxVarSucc_imp {base j : Nat} {d : IndExtDef} {defs : List IndExtDef}
    (hd : d.body.maxVarSucc ≤ base + j) (hc : ∀ ub ∈ d.conds, ub.1 < base + j)
    (hj : j < defs.length) :
    (indExtAxiom (base + j) d).maxVarSucc ≤ base + defs.length := by
  dsimp only [indExtAxiom, condsImp]
  have hwrap : ∀ (Γ : List PForm) (goal : PForm),
      (∀ g ∈ Γ, g.maxVarSucc ≤ base + defs.length) → goal.maxVarSucc ≤ base + defs.length →
      (PForm.wrapImp Γ goal).maxVarSucc ≤ base + defs.length := by
    intro Γ goal hΓ hg
    induction Γ with
    | nil => exact hg
    | cons a _ iha =>
        simp only [PForm.wrapImp_cons, PForm.maxVarSucc, Nat.max_le]
        exact ⟨hΓ a List.mem_cons_self, iha fun x hx => hΓ x (List.mem_cons_of_mem _ hx)⟩
  refine hwrap _ _ (fun g hg => ?_) ?_
  · obtain ⟨ub, hub, rfl⟩ := List.mem_map.mp hg
    have hub_lt := hc ub hub
    cases h2 : ub.2 <;> simp only [condLitToPForm, h2, Bool.false_eq_true, ↓reduceIte, PForm.neg,
      PForm.maxVarSucc] <;> omega
  · simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
    omega

/-- Bound `maxVarSucc` of all `indExtHyps base defs ++ dqbfMatrixPForms Φ` by `base + defs.length`. -/
theorem indExtHyps_and_matrix_maxVarSucc_le (Φ : DQBF) {base : Nat} (hge : dqbfVarBound Φ ≤ base)
    (defs : List IndExtDef) (hval : indExtExtValid Φ base defs = true) :
    ∀ h ∈ indExtHyps base defs ++ dqbfMatrixPForms Φ, h.maxVarSucc ≤ base + defs.length := by
  intro h hm
  rcases List.mem_append.mp hm with hext | hmat
  · suffices hgen : ∀ (ds : List IndExtDef) (b : Nat), base ≤ b → indExtExtValid Φ b ds = true →
        ∀ x ∈ indExtHyps b ds, x.maxVarSucc ≤ b + ds.length from hgen defs base (Nat.le_refl _) hval h hext
    intro ds
    induction ds with
    | nil => intro _ _ _ _ hx; cases hx
    | cons d rest ih =>
        intro b hbb hbv x hx
        simp only [indExtExtValid, Bool.and_eq_true, decide_eq_true_eq] at hbv
        obtain ⟨⟨⟨hb, hcu⟩, _⟩, hrest⟩ := hbv
        rcases List.mem_cons.mp hx with rfl | hrest_m
        · have hc' : ∀ ub ∈ d.conds, ub.1 < b + 0 := fun ub hub =>
            Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_univ (of_decide_eq_true
              (List.all_eq_true.mp hcu ub hub))) (by omega)
          have := indExtAxiom_maxVarSucc_imp (defs := d :: rest) hb hc' (Nat.zero_lt_succ _)
          simpa using this
        · have ih' := ih (b + 1) (by omega) hrest x hrest_m
          simp only [List.length_cons] at ih' ⊢
          omega
  · exact Nat.le_trans (Nat.le_trans (dqbfMatrixPForms_maxVarSucc_le Φ h hmat) hge) (Nat.le_add_right _ _)

private def pushFDerivRaw (N off : Nat) (g : List (GenFregeStep pformLang)) : List IndExtStep :=
  ((g.map (clampGFStepImp N)).map (shiftGenFregeStepImp off)).map IndExtStep.prop

private theorem pushFDerivRaw_length_imp (N off : Nat) (g : List (GenFregeStep pformLang)) :
    (pushFDerivRaw N off g).length = g.length := by
  simp [pushFDerivRaw]

private def pformGenRun (g : List (GenFregeStep pformLang)) : List PForm :=
  genFregeRun stdPFormRules ([] : List pformLang.Form) g

private theorem genFregeRun_shift_nil_imp (off : Nat) (prev : List pformLang.Form)
    (ss : List (GenFregeStep pformLang)) :
    genFregeRun stdPFormRules prev (ss.map (shiftGenFregeStepImp off)) =
      prev ++ genFregeRun stdPFormRules ([] : List pformLang.Form) ss := by
  have h := genFregeRun_shift_imp off prev ss []; rwa [List.append_nil] at h

private theorem genFregeStepsValid_shift_nil_imp (hyps : List PForm) (off : Nat)
    (prev : List pformLang.Form) (hpre : prev.length = off) (ss : List (GenFregeStep pformLang)) :
    genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form) ss = true →
    genFregeStepsValid hyps stdPFormRules prev (ss.map (shiftGenFregeStepImp off)) = true := by
  intro hv; have h := genFregeStepsValid_shift_imp hyps off prev hpre ss [] hv
  rwa [List.append_nil] at h

private theorem indExtRun_pushFDerivRaw_imp (prev : List PForm) (N : Nat)
    (g : List (GenFregeStep pformLang)) :
    indExtRun prev (pushFDerivRaw N prev.length g) =
      prev ++ (pformGenRun g).map (PForm.subst (clampVars N)) := by
  dsimp only [pushFDerivRaw, pformGenRun]
  let prevL : List pformLang.Form := prev
  have h0 := indExtRun_prop_map_imp prevL ((g.map (clampGFStepImp N)).map (shiftGenFregeStepImp prev.length))
  have h1 := genFregeRun_shift_nil_imp prev.length prevL (g.map (clampGFStepImp N))
  have h2 : genFregeRun stdPFormRules ([] : List pformLang.Form) (g.map (clampGFStepImp N)) =
      (genFregeRun stdPFormRules ([] : List pformLang.Form) g).map (pformLang.subst (clampVarsLang N)) :=
    genFregeRun_clamp_imp N g []
  exact (h0.trans h1).trans (congrArg (prevL ++ ·) h2)

private theorem indExtStepsCheck_pushFDerivRaw_imp (hyps : List PForm) (Φ : DQBF) (base : Nat)
    (defs : List IndExtDef) (prev : List PForm) (hhyps : ∀ h ∈ hyps, h.maxVarSucc ≤ base + defs.length)
    {Γ : List PForm} {φ : PForm} (hΓ : ∀ g ∈ Γ, g ∈ hyps) (d : FDeriv Γ φ) :
    indExtStepsCheck hyps Φ base defs prev
      (pushFDerivRaw (base + defs.length) prev.length (fDerivToGenFrege (d.weaken hΓ)).steps) = true := by
  let g := (fDerivToGenFrege (d.weaken hΓ)).steps
  have hc0 : genFregeStepsValid hyps stdPFormRules ([] : List pformLang.Form)
      (g.map (clampGFStepImp (base + defs.length))) = true :=
    genFregeStepsValid_clamp_imp hyps (base + defs.length) hhyps g [] (fDerivToGenFrege (d.weaken hΓ)).valid
  have hs := genFregeStepsValid_shift_nil_imp hyps prev.length prev rfl
    (g.map (clampGFStepImp (base + defs.length))) hc0
  refine indExtStepsCheck_prop_map_imp hyps Φ base defs prev _ hs fun s hs_mem => ?_
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hs_mem
  obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hc_mem
  rw [shiftGFStep_formula_imp, clampGFStep_formula_imp]; exact PForm.maxVarSucc_subst_clampVars _ _

private theorem indExtRun_pushFDerivRaw_last_imp (prev : List PForm) (N : Nat)
    {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) (hφ : φ.maxVarSucc ≤ N) :
    let g := (fDerivToGenFrege d).steps
    (indExtRun prev (pushFDerivRaw N prev.length g)).getD (prev.length + g.length - 1) PForm.bot = φ := by
  intro g; let pg := pformGenRun g
  have hg_pos : 0 < g.length := List.length_pos_of_ne_nil (fDerivToGenFrege d).nonempty
  have hg_lt : g.length - 1 < pg.length := by
    have hlen : pg.length = g.length := (genFregeRun_length stdPFormRules [] g).trans (Nat.zero_add g.length)
    rw [hlen]; exact Nat.sub_lt hg_pos (Nat.zero_lt_succ 0)
  have hg_eq : pg[g.length - 1]? = some φ := by
    have hlast : pg.getD (g.length - 1) PForm.bot = φ := (fDerivToGenFrege d).last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_lt, Option.getD_some] at hlast
    rw [List.getElem?_eq_getElem hg_lt, hlast]
  rw [indExtRun_pushFDerivRaw_imp, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show prev.length + g.length - 1 - prev.length = g.length - 1 by omega,
    List.getElem?_map, hg_eq, Option.map_some, Option.getD_some]
  exact PForm.subst_clampVars_of_le N hφ

private theorem indExtRun_pushFDerivRaw_getD_old_imp (prev : List PForm) (N : Nat)
    (g : List (GenFregeStep pformLang)) {k : Nat} (hk : k < prev.length) :
    (indExtRun prev (pushFDerivRaw N prev.length g)).getD k PForm.bot = prev.getD k PForm.bot := by
  rw [indExtRun_pushFDerivRaw_imp, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

private theorem indExtStepCheck_mp_imp (hyps : List PForm) (Φ : DQBF) (base : Nat)
    (defs : List IndExtDef) (prev : List PForm) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < prev.length) (h2 : iAnt < prev.length)
    (hg1 : prev.getD iImp PForm.bot = A.imp B) (hg2 : prev.getD iAnt PForm.bot = A)
    (hBmax : B.maxVarSucc ≤ base + defs.length) :
    indExtStepCheck hyps Φ base defs prev
      (.prop (.rule 3 [iImp, iAnt] (fun v => if v = 0 then A else B))) = true := by
  have hr3 : stdPFormRules[3]'(by decide) =
      { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0], concl := PForm.var 1 } := rfl
  have hval : (GenFregeStep.rule 3 [iImp, iAnt] (fun v => if v = 0 then A else B) :
      GenFregeStep pformLang).isValid hyps stdPFormRules prev = true := by
    dsimp only [GenFregeStep.isValid]
    rw [dite_eq_left_of_eq_true (eq_true (by decide : 3 < stdPFormRules.length)), hr3]
    simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and, List.zip, List.zipWith,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, pformLang, PForm.subst]
    exact ⟨⟨decide_eq_true h1, decide_eq_true hg1⟩, ⟨decide_eq_true h2, decide_eq_true hg2⟩⟩
  have hf : GenFregeStep.formula stdPFormRules
      (.rule 3 [iImp, iAnt] (fun v => if v = 0 then A else B) : GenFregeStep pformLang) = B := by
    dsimp only [GenFregeStep.formula]
    rw [dite_eq_left_of_eq_true (eq_true (by decide : 3 < stdPFormRules.length)), hr3]; rfl
  simp only [indExtStepCheck, hval, hf, Bool.true_and, decide_eq_true_eq]; exact hBmax

private theorem foldl_add_formSize_imp : ∀ (xs : List PForm) (acc : Nat),
    xs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize xs
  | [], acc => by simp [PForm.listFormSize]
  | x :: xs, acc => by
      simp only [List.foldl_cons, foldl_add_formSize_imp xs (acc + x.formSize),
        PForm.listFormSize, List.map_cons, List.sum_cons]; omega

private def fDeriv_rcomp_fast {Γ : List PForm} {P Q : PForm} (R : PForm)
    (dPQ : FDeriv Γ (P.imp Q)) : FDeriv Γ ((Q.imp R).imp (P.imp R)) :=
  let dS := fDeriv_liftImp (Q.imp R) (.axS Γ P Q R)
  let d2 : FDeriv Γ ((Q.imp R).imp (P.imp (Q.imp R))) := .axK Γ (Q.imp R) P
  let d3 := FDeriv.mp (.mp (.axS Γ (Q.imp R) (P.imp (Q.imp R)) ((P.imp Q).imp (P.imp R))) dS) d2
  let d1 : FDeriv Γ ((Q.imp R).imp (P.imp Q)) := .mp (.axK Γ (P.imp Q) (Q.imp R)) dPQ
  .mp (.mp (.axS Γ (Q.imp R) (P.imp Q) (P.imp R)) d3) d1

private def fDeriv_and_fst_fast {Γ : List PForm} {X Y : PForm} (d : FDeriv Γ (X.and Y)) : FDeriv Γ X :=
  let dX_to_imp : FDeriv Γ (X.neg.imp (X.imp Y.neg)) :=
    .mp (.axS Γ X PForm.bot Y.neg) (fDeriv_liftImp X (.axK Γ PForm.bot Y))
  .mp (.axDN Γ X) (fDeriv_comp d dX_to_imp)

private def fDeriv_and_snd_fast {Γ : List PForm} {X Y : PForm} (d : FDeriv Γ (X.and Y)) : FDeriv Γ Y :=
  .mp (.axDN Γ Y) (fDeriv_comp d (.axK Γ Y.neg X))

/-! ## Section 4b: Shared `0`-Kalmar Clause & Indicator-Extension Compilation Toolkit -/

private theorem getD_append_left_ie (xs ys : List PForm) {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k PForm.bot = xs.getD k PForm.bot := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

private theorem getD_append_singleton_self_ie (xs : List PForm) (φ : PForm) :
    (xs ++ [φ]).getD xs.length PForm.bot = φ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getElem?_eq_some_of_getD_ie (xs : List PForm) {k : Nat} {φ : PForm}
    (hk : k < xs.length) (h : xs.getD k PForm.bot = φ) : xs[k]? = some φ := by
  rw [List.getElem?_eq_getElem hk,
    ← Option.getD_some (a := xs[k]'hk) (b := PForm.bot),
    ← List.getElem?_eq_getElem hk, ← List.getD_eq_getElem?_getD, h]

private theorem maxVarSucc_wrapImp_le_ie {N : Nat} (goal : PForm) (hg : goal.maxVarSucc ≤ N) :
    ∀ xs : List PForm, (∀ x ∈ xs, x.maxVarSucc ≤ N) →
      (PForm.wrapImp xs goal).maxVarSucc ≤ N
  | [], _ => hg
  | x :: xs, hxs => by
      simp only [PForm.wrapImp_cons, PForm.maxVarSucc, Nat.max_le]
      exact ⟨hxs x List.mem_cons_self,
        maxVarSucc_wrapImp_le_ie goal hg xs fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩

private theorem indExtRun_eq_append_map_ie (prev : List PForm) (out : List IndExtStep) :
    indExtRun prev out = prev ++ out.map IndExtStep.formula := by
  induction out generalizing prev with
  | nil => exact (List.append_nil prev).symm
  | cons s ss ih => rw [indExtRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

private theorem getLast_formula_of_indExtRun_ie (prev : List PForm) (out : List IndExtStep)
    (hne : out ≠ []) {goal : PForm}
    (hlast : (indExtRun prev out).getD (prev.length + out.length - 1) PForm.bot = goal) :
    (out.getLast hne).formula = goal := by
  have hpos : 0 < out.length := List.length_pos_of_ne_nil hne
  rw [indExtRun_eq_append_map_ie, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show prev.length + out.length - 1 - prev.length = out.length - 1 by omega,
    List.getElem?_map, List.getElem?_eq_getElem (Nat.sub_lt hpos (Nat.zero_lt_succ 0)),
    Option.map_some, Option.getD_some, ← List.getLast_eq_getElem hne] at hlast
  exact hlast

/-- Implicational negations `[(qLitToPForm l).neg | l ∈ c]`, matching `qClauseToPForm c`. -/
abbrev negLits (c : QClause) : List PForm :=
  c.map fun l => (qLitToPForm l).neg

/-- `qClauseToPForm c` equals `PForm.wrapImp (negLits c) PForm.bot`. -/
theorem qClauseToPForm_eq_wrapImp (c : QClause) :
    qClauseToPForm c = PForm.wrapImp (negLits c) PForm.bot := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [qClauseToPForm, negLits, List.map_cons, PForm.wrapImp_cons, PForm.or, ih]

private theorem formSize_qLitToPForm_le_ie (l : QLit) : (qLitToPForm l).formSize ≤ 3 := by
  cases hs : l.sign <;> simp [qLitToPForm, hs, PForm.neg, PForm.formSize]

/-- Bound `PForm.listFormSize (negLits c) ≤ 5 * c.length`. -/
theorem listFormSize_negLits_le (c : QClause) : PForm.listFormSize (negLits c) ≤ 5 * c.length := by
  induction c with
  | nil => simp [negLits, PForm.listFormSize]
  | cons l ls ih =>
      have hl : ((qLitToPForm l).neg).formSize ≤ 5 := by
        simp only [PForm.formSize_neg]
        exact Nat.add_le_add_right (formSize_qLitToPForm_le_ie l) 2
      simp only [negLits, List.map_cons, PForm.listFormSize, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Bound `(qClauseToPForm c).formSize ≤ 6 * c.length + 1`. -/
theorem formSize_qClauseToPForm_le (c : QClause) :
    (qClauseToPForm c).formSize ≤ 6 * c.length + 1 := by
  rw [qClauseToPForm_eq_wrapImp, PForm.formSize_wrapImp]
  have h1 := listFormSize_negLits_le c
  simp only [List.length_map, PForm.listFormSize, PForm.formSize] at h1 ⊢
  omega

/-- Bound `maxVarSucc` of `condsImp conds body`. -/
theorem maxVarSucc_condsImp_le {N : Nat} (conds : List (Nat × Bool)) (body : PForm)
    (hc : ∀ ub ∈ conds, ub.1 < N) (hb : body.maxVarSucc ≤ N) :
    (condsImp conds body).maxVarSucc ≤ N := by
  refine maxVarSucc_wrapImp_le_ie body hb _ fun g hg => ?_
  obtain ⟨ub, hub, rfl⟩ := List.mem_map.mp hg
  have hlt := hc ub hub
  cases h2 : ub.2 <;> simp only [condLitToPForm, h2, ↓reduceIte, Bool.false_eq_true,
    PForm.neg, PForm.maxVarSucc] <;> omega

/-- Explicit non-dependent cast wrapper on `FDeriv` formulas. -/
def fDerivCast {Ξ : List PForm} {φ₁ φ₂ : PForm} (h : φ₁ = φ₂) (d : FDeriv Ξ φ₁) :
    FDeriv Ξ φ₂ :=
  h ▸ d

/-- Casting formula identity preserves `FDeriv.treeSize` identically. -/
@[simp] theorem fDerivCast_treeSize {Ξ : List PForm} {φ₁ φ₂ : PForm} (h : φ₁ = φ₂)
    (d : FDeriv Ξ φ₁) : (fDerivCast h d).treeSize = d.treeSize := by
  cases h; rfl

/-- Closed Hilbert `PForm.top` derivation (`⊥ → ⊥`). -/
def fDeriv_top (Γ : List PForm) : FDeriv Γ PForm.top :=
  fDeriv_id Γ PForm.bot

/-- Closed Hilbert `PForm.top.neg.neg` derivation. -/
def fDeriv_top_nn (Γ : List PForm) : FDeriv Γ PForm.top.neg.neg :=
  fDeriv_deduction_app PForm.top.neg
    (.mp (.hyp _ PForm.top.neg (by simp)) (fDeriv_top (Γ ++ [PForm.top.neg])))

private theorem fDeriv_top_nn_treeSize_le_ie (Γ : List PForm) :
    (fDeriv_top_nn Γ).treeSize ≤ 30000 := by
  dsimp only [fDeriv_top_nn]
  have h0 := fDeriv_id_treeSize_le (Γ ++ [PForm.top.neg]) PForm.bot
  simp only [PForm.formSize, Nat.mul_one] at h0
  have h2 : (fDeriv_top (Γ ++ [PForm.top.neg])).treeSize ≤ 44 := h0
  refine le_trans (fDeriv_deduction_app_treeSize_le _ _) ?_
  simp only [FDeriv.treeSize, PForm.formSize_neg, PForm.formSize_top, PForm.formSize]
  omega

/-- Conjunction introduction in `FDeriv` (`Γ ⊢ X → Γ ⊢ Y → Γ ⊢ X.and Y`, `0`-Kalmar). -/
def fDeriv_and_intro (Γ : List PForm) {X Y : PForm}
    (dX : FDeriv Γ X) (dY : FDeriv Γ Y) : FDeriv Γ (X.and Y) :=
  fDeriv_deduction_cons (X.imp Y.neg)
    (.mp (.mp (.hyp _ (X.imp Y.neg) List.mem_cons_self)
        (dX.weaken fun _ h => List.mem_cons_of_mem _ h))
      (dY.weaken fun _ h => List.mem_cons_of_mem _ h))

private theorem fDeriv_and_intro_treeSize_le_ie (Γ : List PForm) {X Y : PForm}
    (dX : FDeriv Γ X) (dY : FDeriv Γ Y) :
    (fDeriv_and_intro Γ dX dY).treeSize ≤ 64 * (X.formSize + Y.formSize + 4) *
      (dX.treeSize + dY.treeSize + X.formSize + 2 * Y.formSize + 9) := by
  have h := fDeriv_deduction_cons_treeSize_le (X.imp Y.neg) (.mp (.mp (.hyp _ (X.imp Y.neg)
    List.mem_cons_self) (dX.weaken fun _ h => List.mem_cons_of_mem _ h))
      (dY.weaken fun _ h => List.mem_cons_of_mem _ h))
  simp only [FDeriv.treeSize, FDeriv.treeSize_weaken, PForm.formSize_neg, PForm.formSize] at h
  exact le_trans h (Nat.mul_le_mul (by omega) (by omega))

/-- Biconditional introduction (`Γ ⊢ (X → Y) → Γ ⊢ (Y → X) → Γ ⊢ X.iff Y`). -/
def fDeriv_iff_intro (Γ : List PForm) {X Y : PForm}
    (d1 : FDeriv Γ (X.imp Y)) (d2 : FDeriv Γ (Y.imp X)) : FDeriv Γ (X.iff Y) :=
  fDeriv_and_intro Γ d1 d2

private theorem fDeriv_rcomp_fast_treeSize_le_ie {Γ : List PForm} {P Q : PForm} (R : PForm)
    (dPQ : FDeriv Γ (P.imp Q)) :
    (fDeriv_rcomp_fast R dPQ).treeSize ≤ dPQ.treeSize + 40 * (P.formSize + Q.formSize + R.formSize + 6) := by
  dsimp only [fDeriv_rcomp_fast]; simp only [FDeriv.treeSize, fDeriv_liftImp_treeSize, PForm.formSize]; omega

private theorem fDeriv_and_fst_fast_treeSize_le_ie {Γ : List PForm} {X Y : PForm}
    (d : FDeriv Γ (X.and Y)) :
    (fDeriv_and_fst_fast d).treeSize ≤ d.treeSize + 40 * (X.formSize + Y.formSize + 6) := by
  suffices h : ∀ (d0 : FDeriv Γ ((X.imp (Y.imp PForm.bot)).imp PForm.bot)),
      (FDeriv.mp (.axDN Γ X) (fDeriv_comp d0
        (.mp (.axS Γ X PForm.bot (Y.imp PForm.bot))
          (fDeriv_liftImp X (.axK Γ PForm.bot Y))))).treeSize ≤
        d0.treeSize + 40 * (X.formSize + Y.formSize + 6) from h d
  intro d0
  rw [FDeriv.treeSize]
  refine le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (fDeriv_comp_treeSize_le d0 _) _) X.formSize) ?_
  simp only [FDeriv.treeSize, fDeriv_liftImp_treeSize, PForm.formSize]
  omega

private theorem fDeriv_and_snd_fast_treeSize_le_ie {Γ : List PForm} {X Y : PForm}
    (d : FDeriv Γ (X.and Y)) :
    (fDeriv_and_snd_fast d).treeSize ≤ d.treeSize + 30 * (X.formSize + Y.formSize + 6) := by
  suffices h : ∀ (d0 : FDeriv Γ ((X.imp (Y.imp PForm.bot)).imp PForm.bot)),
      (FDeriv.mp (.axDN Γ Y) (fDeriv_comp d0 (.axK Γ (Y.imp PForm.bot) X))).treeSize ≤
        d0.treeSize + 30 * (X.formSize + Y.formSize + 6) from h d
  intro d0
  rw [FDeriv.treeSize]
  refine le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (fDeriv_comp_treeSize_le d0 _) _) Y.formSize) ?_
  simp only [FDeriv.treeSize, PForm.formSize]
  omega

/-- Constructive `0`-Kalmar case split `A :: Γ ⊢ C` and `A.neg :: Γ ⊢ C` to `Γ ⊢ C`. -/
def fDeriv_caseSplit {Γ : List PForm} (A : PForm) {C : PForm}
    (dPos : FDeriv (A :: Γ) C) (dNeg : FDeriv (A.neg :: Γ) C) : FDeriv Γ C :=
  let dNC : FDeriv Γ (A.neg.imp C) := fDeriv_deduction_cons A.neg dNeg
  let dA_in : FDeriv (A :: C.neg :: Γ) C :=
    dPos.weaken fun _ hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
      fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  let dANeg : FDeriv (C.neg :: Γ) A.neg :=
    fDeriv_deduction_cons A (.mp (.hyp _ C.neg (List.mem_cons_of_mem _ List.mem_cons_self)) dA_in)
  let dBot : FDeriv (C.neg :: Γ) PForm.bot :=
    .mp (.hyp _ C.neg List.mem_cons_self)
      (.mp (dNC.weaken fun _ h => List.mem_cons_of_mem _ h) dANeg)
  .mp (.axDN Γ C) (fDeriv_deduction_cons C.neg dBot)

private theorem fDeriv_caseSplit_treeSize_le_ie {Γ : List PForm} (A : PForm) {C : PForm}
    (dPos : FDeriv (A :: Γ) C) (dNeg : FDeriv (A.neg :: Γ) C) :
    (fDeriv_caseSplit A dPos dNeg).treeSize ≤
      10000 * (A.formSize + C.formSize + 10) ^ 3 * (dPos.treeSize + dNeg.treeSize + 1) := by
  set M := A.formSize + C.formSize + 10
  set S := dPos.treeSize + dNeg.treeSize + 1
  have hM1 : 1 ≤ M := by omega
  have hS1 : 1 ≤ S := by omega
  have hM2S : ∀ t, t ≤ M → t ≤ M ^ 2 * S := fun t ht => le_trans ht (Nat.le_mul_of_pos_right _ hS1
    |> le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hM1))
  have hM3S : ∀ t, t ≤ M → t ≤ M ^ 3 * S := fun t ht => le_trans (hM2S t ht) (Nat.mul_le_mul_right S
    (by rw [show M ^ 3 = M * M ^ 2 from by rw [← Nat.pow_succ']]; exact Nat.le_mul_of_pos_left _ hM1))
  let dA_in := dPos.weaken (Γ' := A :: C.neg :: Γ) fun _ hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
      fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  let dANeg := fDeriv_deduction_cons A
    (.mp (.hyp _ C.neg (List.mem_cons_of_mem _ List.mem_cons_self)) dA_in)
  let dNC := fDeriv_deduction_cons A.neg dNeg
  have h1 : dNC.treeSize ≤ 64 * M ^ 2 * S := by
    have h := fDeriv_deduction_cons_treeSize_le A.neg dNeg; simp only [PForm.formSize_neg] at h
    have hneg : dNeg.treeSize ≤ M * S := le_trans (by omega) (Nat.le_mul_of_pos_left _ hM1)
    calc dNC.treeSize ≤ (64 * M) * (M * S) :=
          le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) hneg)
      _ = 64 * M ^ 2 * S := by rw [Nat.pow_two]; ring
  have h2 : dANeg.treeSize ≤ 64 * M ^ 2 * S := by
    have h := fDeriv_deduction_cons_treeSize_le A
      (.mp (.hyp (A :: C.neg :: Γ) C.neg (List.mem_cons_of_mem _ List.mem_cons_self)) dA_in)
    simp only [FDeriv.treeSize, FDeriv.treeSize_weaken, PForm.formSize, dA_in] at h
    have hdp : 1 + C.formSize + 1 + dPos.treeSize + 1 ≤ M * S := by
      calc 1 + C.formSize + 1 + dPos.treeSize + 1 = dPos.treeSize + (C.formSize + 3) := by omega
        _ ≤ M * dPos.treeSize + M := Nat.add_le_add (Nat.le_mul_of_pos_left _ hM1) (by omega)
        _ = M * (dPos.treeSize + 1) := by ring
        _ ≤ M * S := Nat.mul_le_mul_left M (by omega)
    calc dANeg.treeSize ≤ (64 * M) * (M * S) :=
          le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) hdp)
      _ = 64 * M ^ 2 * S := by rw [Nat.pow_two]; ring
  have hbot : (FDeriv.mp (.hyp (C.neg :: Γ) C.neg List.mem_cons_self)
      (.mp (dNC.weaken fun _ h => List.mem_cons_of_mem _ h) dANeg)).treeSize ≤ 130 * M ^ 2 * S := by
    have hhyp_eq : (FDeriv.hyp (C.neg :: Γ) C.neg List.mem_cons_self).treeSize = C.formSize + 2 := by
      simp [FDeriv.treeSize, PForm.formSize_neg]
    have hm1 : (FDeriv.mp (.hyp (C.neg :: Γ) C.neg List.mem_cons_self)
        (.mp (dNC.weaken fun _ h => List.mem_cons_of_mem _ h) dANeg)).treeSize =
        (FDeriv.hyp (C.neg :: Γ) C.neg List.mem_cons_self).treeSize +
          ((dNC.weaken fun _ h => List.mem_cons_of_mem _ h).treeSize + dANeg.treeSize + C.formSize) +
          PForm.bot.formSize := rfl
    rw [hm1, hhyp_eq, FDeriv.treeSize_weaken]
    have hbot1 : PForm.bot.formSize = 1 := rfl
    have hc : 2 * C.formSize + 3 ≤ 2 * (M ^ 2 * S) :=
      le_trans (by omega) (Nat.mul_le_mul_left 2 (hM2S M (le_refl M)))
    calc C.formSize + 2 + (dNC.treeSize + dANeg.treeSize + C.formSize) + PForm.bot.formSize
        ≤ 2 * (M ^ 2 * S) + (64 * M ^ 2 * S + 64 * M ^ 2 * S) := by omega
      _ = 130 * M ^ 2 * S := by ring
  dsimp only [fDeriv_caseSplit]
  let d3 := fDeriv_deduction_cons C.neg (.mp (.hyp (C.neg :: Γ) C.neg List.mem_cons_self)
    (.mp (dNC.weaken fun _ h => List.mem_cons_of_mem _ h) dANeg))
  have h3 := fDeriv_deduction_cons_treeSize_le C.neg (.mp (.hyp (C.neg :: Γ) C.neg List.mem_cons_self)
    (.mp (dNC.weaken fun _ h => List.mem_cons_of_mem _ h) dANeg))
  simp only [PForm.formSize_neg] at h3
  have hded : d3.treeSize ≤ 8320 * M ^ 3 * S := by
    calc d3.treeSize ≤ (64 * M) * (130 * M ^ 2 * S) :=
          le_trans h3 (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) hbot)
      _ = 8320 * M ^ 3 * S := by rw [show M ^ 3 = M * M ^ 2 from by rw [← Nat.pow_succ']]; ring
  have haxdn : (FDeriv.axDN Γ C).treeSize = 2 * C.formSize + 5 := by simp [FDeriv.treeSize, PForm.formSize]; omega
  have hmtop : ((FDeriv.axDN Γ C).mp d3).treeSize = (FDeriv.axDN Γ C).treeSize + d3.treeSize + C.formSize := rfl
  change ((FDeriv.axDN Γ C).mp d3).treeSize ≤ 10000 * M ^ 3 * S; rw [hmtop, haxdn]
  have hax : 3 * C.formSize + 5 ≤ 3 * (M ^ 3 * S) :=
    le_trans (by omega) (Nat.mul_le_mul_left 3 (hM3S M (le_refl M)))
  calc 2 * C.formSize + 5 + d3.treeSize + C.formSize
      ≤ 3 * (M ^ 3 * S) + 8320 * M ^ 3 * S := by omega
    _ = 8323 * (M ^ 3 * S) := by ring
    _ ≤ 10000 * (M ^ 3 * S) := Nat.mul_le_mul_right _ (by omega)
    _ = 10000 * M ^ 3 * S := by ring

private theorem wrapImp_map_formSize_le_ie {α : Type} (f : α → PForm) (M : Nat)
    (hM : ∀ x, (f x).formSize ≤ M) (goal : PForm) : ∀ xs : List α,
    (PForm.wrapImp (xs.map f) goal).formSize ≤ xs.length * (M + 1) + goal.formSize
  | [] => by simp [PForm.wrapImp]
  | x :: xs => by
      have hfx := hM x; have ih := wrapImp_map_formSize_le_ie f M hM goal xs
      simp only [List.map_cons, PForm.wrapImp_cons, PForm.formSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Unwrap `PForm.wrapImp (xs.map f) goal` given constructive derivations for every `x ∈ xs`. -/
def fDeriv_elimMapWrap {α : Type} (Ξ : List PForm) (f : α → PForm) :
    (xs : List α) → (∀ x, x ∈ xs → FDeriv Ξ (f x)) → {goal : PForm} →
    FDeriv Ξ (PForm.wrapImp (xs.map f) goal) → FDeriv Ξ goal
  | [], _, _, d => d
  | x :: xs, hxs, _, d => fDeriv_elimMapWrap Ξ f xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      (.mp d (hxs x List.mem_cons_self))

private theorem fDeriv_mp_treeSize_ie {Γ : List PForm} {A B : PForm}
    (d₁ : FDeriv Γ (A.imp B)) (d₂ : FDeriv Γ A) :
    (FDeriv.mp d₁ d₂).treeSize = d₁.treeSize + d₂.treeSize + B.formSize := rfl

/-- Polynomial tree-size bound on `fDeriv_elimMapWrap`. -/
theorem fDeriv_elimMapWrap_treeSize_le {α : Type} (Ξ : List PForm) (f : α → PForm)
    (M : Nat) (hM : ∀ x, (f x).formSize ≤ M) :
    ∀ (xs : List α) (hxs : ∀ x, x ∈ xs → FDeriv Ξ (f x)) (B : Nat),
      (∀ x (hx : x ∈ xs), (hxs x hx).treeSize ≤ B) → {goal : PForm} →
      (d : FDeriv Ξ (PForm.wrapImp (xs.map f) goal)) →
      (fDeriv_elimMapWrap Ξ f xs hxs d).treeSize ≤
        d.treeSize + xs.length * (B + xs.length * (M + 1) + goal.formSize)
  | [], _, _, _, _, d => by simp only [fDeriv_elimMapWrap, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact le_rfl
  | x :: xs, hxs, B, hB, goal, d => by
      have hx := hB x List.mem_cons_self
      have ih : (fDeriv_elimMapWrap Ξ f (x :: xs) hxs d).treeSize ≤
          d.treeSize + (hxs x List.mem_cons_self).treeSize +
            (PForm.wrapImp (xs.map f) goal).formSize + xs.length * (B + xs.length * (M + 1) + goal.formSize) :=
        fDeriv_elimMapWrap_treeSize_le Ξ f M hM xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) B
          (fun y hy => hB y (List.mem_cons_of_mem _ hy)) (.mp d (hxs x List.mem_cons_self))
      have hwrap := wrapImp_map_formSize_le_ie f M hM goal xs
      have hgp := PForm.formSize_pos goal
      have hmul : xs.length * (B + xs.length * (M + 1) + goal.formSize) ≤
          xs.length * (B + (xs.length + 1) * (M + 1) + goal.formSize) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) _)
      have hmul1 : xs.length * (M + 1) + (M + 1) = (xs.length + 1) * (M + 1) := by ring
      simp only [List.length_cons] at ih ⊢
      calc _ ≤ d.treeSize + (hxs x List.mem_cons_self).treeSize + (xs.length * (M + 1) + goal.formSize) +
            xs.length * (B + (xs.length + 1) * (M + 1) + goal.formSize) := by omega
        _ ≤ d.treeSize + (B + (xs.length + 1) * (M + 1) + goal.formSize) +
            xs.length * (B + (xs.length + 1) * (M + 1) + goal.formSize) := by omega
        _ = d.treeSize + (xs.length + 1) * (B + (xs.length + 1) * (M + 1) + goal.formSize) := by ring

/-- Contradiction between `(qLitToPForm l).neg` and `(qLitToPForm ⟨l.var, !l.sign⟩).neg`. -/
def fDeriv_qLit_contra {Ξ : List PForm} (l : QLit)
    (d1 : FDeriv Ξ (qLitToPForm l).neg) (d2 : FDeriv Ξ (qLitToPForm ⟨l.var, !l.sign⟩).neg) :
    FDeriv Ξ PForm.bot :=
  match l with | ⟨_, true⟩ => .mp d2 d1 | ⟨_, false⟩ => .mp d1 d2

private theorem negLits_multi_factor_ie (c : QClause) :
    400 * (PForm.listFormSize (negLits c) + (negLits c).length + 2) ^ 2 ≤ 15000 * (c.length + 1) ^ 2 := by
  have hl := listFormSize_negLits_le c; have hlen : (negLits c).length = c.length := List.length_map _; rw [hlen]
  have hK : PForm.listFormSize (negLits c) + c.length + 2 ≤ 6 * (c.length + 1) := by omega
  calc 400 * (PForm.listFormSize (negLits c) + c.length + 2) ^ 2
      ≤ 400 * (6 * (c.length + 1)) ^ 2 := Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left hK 2)
    _ = 14400 * (c.length + 1) ^ 2 := by ring
    _ ≤ 15000 * (c.length + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)

private def qClauseBuild {Ξ : List PForm} (c : QClause) (d : FDeriv (negLits c ++ Ξ) PForm.bot) :
    FDeriv Ξ (qClauseToPForm c) :=
  fDerivCast (qClauseToPForm_eq_wrapImp c).symm (fDeriv_multi_deduction (negLits c) Ξ d)

private theorem qClauseBuild_treeSize_le {Ξ : List PForm} (c : QClause)
    (d : FDeriv (negLits c ++ Ξ) PForm.bot) :
    (qClauseBuild c d).treeSize ≤ 15000 * (c.length + 1) ^ 2 * d.treeSize := by
  dsimp only [qClauseBuild]; rw [fDerivCast_treeSize]
  exact le_trans (fDeriv_multi_deduction_treeSize_le (negLits c) Ξ d)
    (Nat.mul_le_mul_right _ (negLits_multi_factor_ie c))

private def weakenBotLit_ie (Ξ : List PForm) {c₁ c₂ : QClause} (hsub : ∀ l ∈ c₁, l ∈ c₂) (l : QLit) (hl : l ∈ c₁) :
    FDeriv (negLits c₂ ++ Ξ) (qLitToPForm l).neg :=
  .hyp (negLits c₂ ++ Ξ) (qLitToPForm l).neg (List.mem_append_left _ (List.mem_map_of_mem (hsub l hl)))

private def weakenBot_ie (Ξ : List PForm) {c₁ c₂ : QClause}
    (d : FDeriv Ξ (qClauseToPForm c₁)) (hsub : ∀ l ∈ c₁, l ∈ c₂) : FDeriv (negLits c₂ ++ Ξ) PForm.bot :=
  let Δ := negLits c₂ ++ Ξ
  let d' : FDeriv Δ (PForm.wrapImp (negLits c₁) PForm.bot) :=
    (fDerivCast (qClauseToPForm_eq_wrapImp c₁) d).weaken fun _ h => List.mem_append_right _ h
  fDeriv_elimMapWrap Δ (fun l => (qLitToPForm l).neg) c₁ (weakenBotLit_ie Ξ hsub) d'

/-- Weakening a `QClause` to any superset clause (`0`-Kalmar polynomial `FDeriv`). -/
def fDeriv_qClause_weaken (Ξ : List PForm) {c₁ c₂ : QClause} (d : FDeriv Ξ (qClauseToPForm c₁))
    (hsub : ∀ l ∈ c₁, l ∈ c₂) : FDeriv Ξ (qClauseToPForm c₂) :=
  qClauseBuild c₂ (weakenBot_ie Ξ d hsub)

/-- Polynomial tree-size bound on `fDeriv_qClause_weaken`. -/
theorem fDeriv_qClause_weaken_treeSize_le (Ξ : List PForm) {c₁ c₂ : QClause}
    (d : FDeriv Ξ (qClauseToPForm c₁)) (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    (fDeriv_qClause_weaken Ξ d hsub).treeSize ≤
      15000 * (c₂.length + 1) ^ 2 * (d.treeSize + 7 * (c₁.length + 1) ^ 2) := by
  dsimp only [fDeriv_qClause_weaken]
  have hel := fDeriv_elimMapWrap_treeSize_le (negLits c₂ ++ Ξ) (fun l => (qLitToPForm l).neg) 5
    (fun l => by simp only [PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie l; omega)
    c₁ (weakenBotLit_ie Ξ hsub) 5
    (fun l _ => by
      simp only [weakenBotLit_ie, FDeriv.treeSize, PForm.formSize_neg]
      have := formSize_qLitToPForm_le_ie l; omega)
    (goal := PForm.bot) ((fDerivCast (qClauseToPForm_eq_wrapImp c₁) d).weaken fun _ h => List.mem_append_right _ h)
  rw [FDeriv.treeSize_weaken, fDerivCast_treeSize] at hel; simp only [PForm.formSize] at hel
  have hel' : (weakenBot_ie Ξ d hsub).treeSize ≤ d.treeSize + 7 * (c₁.length + 1) ^ 2 := by
    have hmul : c₁.length * (5 + c₁.length * (5 + 1) + 1) ≤ 7 * (c₁.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
    exact le_trans hel (by omega)
  exact le_trans (qClauseBuild_treeSize_le c₂ _) (Nat.mul_le_mul_left _ hel')

private def fDeriv_qClause_tautBot_ie (Ξ : List PForm) {c : QClause} (ht : isTautology c = true) :
    FDeriv (negLits c ++ Ξ) PForm.bot :=
  match hfind : c.find? (fun l => decide ({ var := l.var, sign := !l.sign } ∈ c)) with
  | some l => fDeriv_qLit_contra l
      (.hyp _ _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfind))))
      (.hyp _ _ (List.mem_append_left _ (List.mem_map_of_mem (by have hs := List.find?_some hfind; simpa using hs))))
  | none => False.elim (by
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
      exact absurd hcomp (List.find?_eq_none.mp hfind l hl))

private theorem fDeriv_qClause_tautBot_treeSize_ie (Ξ : List PForm) {c : QClause} (ht : isTautology c = true) :
    (fDeriv_qClause_tautBot_ie Ξ ht).treeSize ≤ 11 := by
  unfold fDeriv_qClause_tautBot_ie; split
  · rename_i l _
    rcases l with ⟨v, (_ | _)⟩ <;> simp [fDeriv_qLit_contra, FDeriv.treeSize, qLitToPForm, PForm.neg, PForm.formSize]
  · rename_i hfind; exfalso
    obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht; exact absurd hcomp (List.find?_eq_none.mp hfind l hl)

/-- Derive any tautological `QClause` in `FDeriv` (`0`-Kalmar polynomial size). -/
def fDeriv_qClause_taut (Ξ : List PForm) {c : QClause} (ht : isTautology c = true) : FDeriv Ξ (qClauseToPForm c) :=
  qClauseBuild c (fDeriv_qClause_tautBot_ie Ξ ht)

/-- Polynomial tree-size bound on `fDeriv_qClause_taut`. -/
theorem fDeriv_qClause_taut_treeSize_le (Ξ : List PForm) {c : QClause} (ht : isTautology c = true) :
    (fDeriv_qClause_taut Ξ ht).treeSize ≤ 165000 * (c.length + 1) ^ 2 := by
  dsimp only [fDeriv_qClause_taut]
  calc (qClauseBuild c (fDeriv_qClause_tautBot_ie Ξ ht)).treeSize
      ≤ 15000 * (c.length + 1) ^ 2 * (fDeriv_qClause_tautBot_ie Ξ ht).treeSize := qClauseBuild_treeSize_le c _
    _ ≤ 15000 * (c.length + 1) ^ 2 * 11 := Nat.mul_le_mul_left _ (fDeriv_qClause_tautBot_treeSize_ie Ξ ht)
    _ = 165000 * (c.length + 1) ^ 2 := by ring

private def resLWrap_ie (Ξ : List PForm) (p : Nat) {cL c : QClause} (dL : FDeriv Ξ (qClauseToPForm cL)) :
    FDeriv ((PForm.var p).neg :: (negLits c ++ Ξ)) (PForm.wrapImp (negLits cL) PForm.bot) :=
  (fDerivCast (qClauseToPForm_eq_wrapImp cL) dL).weaken fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)

private def resRWrap_ie (Ξ : List PForm) (p : Nat) {cR c : QClause} (dR : FDeriv Ξ (qClauseToPForm cR)) :
    FDeriv ((PForm.var p).neg.neg :: (negLits c ++ Ξ)) (PForm.wrapImp (negLits cR) PForm.bot) :=
  (fDerivCast (qClauseToPForm_eq_wrapImp cR) dR).weaken fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)

private def resLElem_ie (Ξ : List PForm) (p : Nat) {cL c : QClause}
    (hL : ∀ l ∈ cL, l = ⟨p, true⟩ ∨ l ∈ c) (l : QLit) (hl : l ∈ cL) :
    FDeriv ((PForm.var p).neg :: (negLits c ++ Ξ)) (qLitToPForm l).neg :=
  .hyp _ _ ((hL l hl).elim (fun e => e ▸ List.mem_cons_self)
    fun hc => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hc)))

private def resRElem_ie (Ξ : List PForm) (p : Nat) {cR c : QClause}
    (hR : ∀ l ∈ cR, l = ⟨p, false⟩ ∨ l ∈ c) (l : QLit) (hl : l ∈ cR) :
    FDeriv ((PForm.var p).neg.neg :: (negLits c ++ Ξ)) (qLitToPForm l).neg :=
  .hyp _ _ ((hR l hl).elim (fun e => e ▸ List.mem_cons_self)
    fun hc => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hc)))

private def resL_ie (Ξ : List PForm) (p : Nat) {cL c : QClause}
    (dL : FDeriv Ξ (qClauseToPForm cL)) (hL : ∀ l ∈ cL, l = ⟨p, true⟩ ∨ l ∈ c) :
    FDeriv (negLits c ++ Ξ) (PForm.var p).neg.neg :=
  fDeriv_deduction_cons (PForm.var p).neg
    (fDeriv_elimMapWrap _ (fun l => (qLitToPForm l).neg) cL (resLElem_ie Ξ p hL) (resLWrap_ie Ξ p dL))

private def resR_ie (Ξ : List PForm) (p : Nat) {cR c : QClause}
    (dR : FDeriv Ξ (qClauseToPForm cR)) (hR : ∀ l ∈ cR, l = ⟨p, false⟩ ∨ l ∈ c) :
    FDeriv (negLits c ++ Ξ) ((PForm.var p).neg.neg.imp PForm.bot) :=
  fDeriv_deduction_cons (PForm.var p).neg.neg
    (fDeriv_elimMapWrap _ (fun l => (qLitToPForm l).neg) cR (resRElem_ie Ξ p hR) (resRWrap_ie Ξ p dR))

/-- Resolve two `QClause` derivations on pivot `p` into a superset resolvent `c`. -/
def fDeriv_qClause_resolve (Ξ : List PForm) (p : Nat) {cL cR c : QClause}
    (dL : FDeriv Ξ (qClauseToPForm cL)) (dR : FDeriv Ξ (qClauseToPForm cR))
    (hL : ∀ l ∈ cL, l = ⟨p, true⟩ ∨ l ∈ c) (hR : ∀ l ∈ cR, l = ⟨p, false⟩ ∨ l ∈ c) : FDeriv Ξ (qClauseToPForm c) :=
  qClauseBuild c (.mp (resR_ie Ξ p dR hR) (resL_ie Ξ p dL hL))

/-- Polynomial tree-size bound on `fDeriv_qClause_resolve`. -/
theorem fDeriv_qClause_resolve_treeSize_le (Ξ : List PForm) (p : Nat) {cL cR c : QClause}
    (dL : FDeriv Ξ (qClauseToPForm cL)) (dR : FDeriv Ξ (qClauseToPForm cR))
    (hL : ∀ l ∈ cL, l = ⟨p, true⟩ ∨ l ∈ c) (hR : ∀ l ∈ cR, l = ⟨p, false⟩ ∨ l ∈ c) :
    (fDeriv_qClause_resolve Ξ p dL dR hL hR).treeSize ≤
      100000000 * (c.length + 1) ^ 2 * (dL.treeSize + dR.treeSize + (cL.length + cR.length + 2) ^ 2) := by
  dsimp only [fDeriv_qClause_resolve]
  have hel1 := fDeriv_elimMapWrap_treeSize_le ((PForm.var p).neg :: (negLits c ++ Ξ)) (fun l => (qLitToPForm l).neg) 5
    (fun l => by simp only [PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie l; omega)
    cL (resLElem_ie Ξ p hL) 5 (fun l _ => by
      simp only [resLElem_ie, FDeriv.treeSize, PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie l; omega)
    (goal := PForm.bot) (resLWrap_ie Ξ p (c := c) dL)
  have hel2 := fDeriv_elimMapWrap_treeSize_le ((PForm.var p).neg.neg :: (negLits c ++ Ξ))
    (fun l => (qLitToPForm l).neg) 5
    (fun l => by simp only [PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie l; omega)
    cR (resRElem_ie Ξ p hR) 5 (fun l _ => by
      simp only [resRElem_ie, FDeriv.treeSize, PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie l; omega)
    (goal := PForm.bot) (resRWrap_ie Ξ p (c := c) dR)
  have hwL : (resLWrap_ie Ξ p (c := c) dL).treeSize = dL.treeSize := by
    dsimp only [resLWrap_ie]; rw [FDeriv.treeSize_weaken, fDerivCast_treeSize]
  have hwR : (resRWrap_ie Ξ p (c := c) dR).treeSize = dR.treeSize := by
    dsimp only [resRWrap_ie]; rw [FDeriv.treeSize_weaken, fDerivCast_treeSize]
  rw [hwL] at hel1; rw [hwR] at hel2
  have hc1 := fDeriv_deduction_cons_treeSize_le (PForm.var p).neg
    (fDeriv_elimMapWrap ((PForm.var p).neg :: (negLits c ++ Ξ))
      (fun l => (qLitToPForm l).neg) cL (resLElem_ie Ξ p hL) (resLWrap_ie Ξ p (c := c) dL))
  have hc2 := fDeriv_deduction_cons_treeSize_le (PForm.var p).neg.neg
    (fDeriv_elimMapWrap ((PForm.var p).neg.neg :: (negLits c ++ Ξ))
      (fun l => (qLitToPForm l).neg) cR (resRElem_ie Ξ p hR) (resRWrap_ie Ξ p (c := c) dR))
  simp only [PForm.formSize_neg, PForm.formSize] at hc1 hc2 hel1 hel2
  have hbL : cL.length * (5 + cL.length * (5 + 1) + 1) ≤ 7 * (cL.length + cR.length + 2) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  have hbR : cR.length * (5 + cR.length * (5 + 1) + 1) ≤ 7 * (cL.length + cR.length + 2) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  have hL_le : (resL_ie Ξ p dL hL).treeSize ≤ 256 * (dL.treeSize + 7 * (cL.length + cR.length + 2) ^ 2) := by
    change (fDeriv_deduction_cons (PForm.var p).neg _).treeSize ≤ _; nlinarith
  have hR_le : (resR_ie Ξ p dR hR).treeSize ≤ 384 * (dR.treeSize + 7 * (cL.length + cR.length + 2) ^ 2) := by
    change (fDeriv_deduction_cons (PForm.var p).neg.neg _).treeSize ≤ _; nlinarith
  have hbot : (FDeriv.mp (resR_ie Ξ p dR hR) (resL_ie Ξ p dL hL)).treeSize ≤
      5000 * (dL.treeSize + dR.treeSize + (cL.length + cR.length + 2) ^ 2) := by
    simp only [FDeriv.treeSize, PForm.formSize]
    have hsq : 1 ≤ (cL.length + cR.length + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega); nlinarith
  calc (qClauseBuild c (.mp (resR_ie Ξ p dR hR) (resL_ie Ξ p dL hL))).treeSize
      ≤ 15000 * (c.length + 1) ^ 2 * (FDeriv.mp (resR_ie Ξ p dR hR) (resL_ie Ξ p dL hL)).treeSize :=
        qClauseBuild_treeSize_le c _
    _ ≤ 15000 * (c.length + 1) ^ 2 * (5000 * (dL.treeSize + dR.treeSize + (cL.length + cR.length + 2) ^ 2)) :=
        Nat.mul_le_mul_left _ hbot
    _ = 75000000 * (c.length + 1) ^ 2 * (dL.treeSize + dR.treeSize + (cL.length + cR.length + 2) ^ 2) := by ring
    _ ≤ 100000000 * (c.length + 1) ^ 2 * (dL.treeSize + dR.treeSize + (cL.length + cR.length + 2) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private theorem pformSubstBool_qLitNeg_of_ne_ie {u : Nat} (b : Bool) {l : QLit} (hne : l.var ≠ u) :
    pformSubstBool u b (qLitToPForm l).neg = (qLitToPForm l).neg :=
  PForm.subst_single_unused _ (by
    rcases l with ⟨v, (_ | _)⟩ <;> simp [qLitToPForm, PForm.neg, PForm.occursIn, hne, Ne.symm])

private def substBoolLit_ie (Δ : List PForm) (u : Nat) (b : Bool) :
    (l : QLit) → (if b then ⟨u, true⟩ ∉ [l] else ⟨u, false⟩ ∉ [l]) →
    (l.var = u ∨ (qLitToPForm l).neg ∈ Δ) →
    FDeriv Δ (pformSubstBool u b (qLitToPForm l).neg)
  | ⟨v, s⟩, hmiss, hc =>
      if hvu : v = u then
        match b, s with
        | false, true => fDerivCast
            (by subst hvu; simp [qLitToPForm, pformSubstBool, PForm.subst, PForm.neg, PForm.top])
            (fDeriv_top Δ)
        | true, false => fDerivCast
            (by subst hvu; simp [qLitToPForm, pformSubstBool, PForm.subst, PForm.neg, PForm.top])
            (fDeriv_top_nn Δ)
        | false, false => False.elim (by subst hvu; simp at hmiss)
        | true, true => False.elim (by subst hvu; simp at hmiss)
      else
        fDerivCast (pformSubstBool_qLitNeg_of_ne_ie b hvu).symm (.hyp Δ _ (hc.resolve_left hvu))

private theorem substBoolLit_treeSize_le_ie (Δ : List PForm) (u : Nat) (b : Bool) :
    ∀ (l : QLit) (hmiss : if b then ⟨u, true⟩ ∉ [l] else ⟨u, false⟩ ∉ [l])
      (hc : l.var = u ∨ (qLitToPForm l).neg ∈ Δ),
      (substBoolLit_ie Δ u b l hmiss hc).treeSize ≤ 30000
  | ⟨v, s⟩, hmiss, hc => by
      dsimp only [substBoolLit_ie]
      split
      · cases b <;> cases s <;> simp only [fDerivCast_treeSize]
        · exact absurd (List.mem_singleton.mpr (by subst ‹v = u›; rfl)) hmiss
        · change (fDeriv_id Δ PForm.bot).treeSize ≤ 30000
          exact le_trans (fDeriv_id_treeSize_le Δ PForm.bot) (by simp [PForm.formSize])
        · exact fDeriv_top_nn_treeSize_le_ie Δ
        · exact absurd (List.mem_singleton.mpr (by subst ‹v = u›; rfl)) hmiss
      · rw [fDerivCast_treeSize]; simp only [FDeriv.treeSize, PForm.formSize_neg]
        have := formSize_qLitToPForm_le_ie ⟨v, s⟩; omega

private def substBoolWrap_ie (Ξ : List PForm) (u : Nat) (b : Bool) {c₀ c : QClause}
    (d : FDeriv Ξ (pformSubstBool u b (qClauseToPForm c₀))) :
    FDeriv (negLits c ++ Ξ)
      (PForm.wrapImp (c₀.map fun l => pformSubstBool u b (qLitToPForm l).neg) PForm.bot) :=
  have heq : pformSubstBool u b (qClauseToPForm c₀) =
      PForm.wrapImp (c₀.map fun l => pformSubstBool u b (qLitToPForm l).neg) PForm.bot := by
    rw [qClauseToPForm_eq_wrapImp, pformSubstBool, PForm.subst_wrapImp, List.map_map]; rfl
  (fDerivCast heq d).weaken fun _ h => List.mem_append_right _ h

private def substBoolElem_ie (Ξ : List PForm) (u : Nat) (b : Bool) {c₀ c : QClause}
    (hmiss : if b then ⟨u, true⟩ ∉ c₀ else ⟨u, false⟩ ∉ c₀)
    (hsub : ∀ l ∈ c₀, l.var = u ∨ l ∈ c) (l : QLit) (hl : l ∈ c₀) :
    FDeriv (negLits c ++ Ξ) (pformSubstBool u b (qLitToPForm l).neg) :=
  substBoolLit_ie (negLits c ++ Ξ) u b l
    (by cases b <;> intro hm <;> exact hmiss (List.mem_singleton.mp hm ▸ hl))
    ((hsub l hl).imp_right fun hm => List.mem_append_left _ (List.mem_map_of_mem hm))

private def substBoolBot_ie (Ξ : List PForm) (u : Nat) (b : Bool) {c₀ c : QClause}
    (d : FDeriv Ξ (pformSubstBool u b (qClauseToPForm c₀)))
    (hmiss : if b then ⟨u, true⟩ ∉ c₀ else ⟨u, false⟩ ∉ c₀)
    (hsub : ∀ l ∈ c₀, l.var = u ∨ l ∈ c) : FDeriv (negLits c ++ Ξ) PForm.bot :=
  fDeriv_elimMapWrap (negLits c ++ Ξ) (fun l => pformSubstBool u b (qLitToPForm l).neg) c₀
    (substBoolElem_ie Ξ u b hmiss hsub) (substBoolWrap_ie Ξ u b d)

/-- Recover `qClauseToPForm c` from `pformSubstBool u b (qClauseToPForm c₀)` (`0`-Kalmar poly). -/
def fDeriv_qClause_of_substBool (Ξ : List PForm) (u : Nat) (b : Bool) {c₀ c : QClause}
    (d : FDeriv Ξ (pformSubstBool u b (qClauseToPForm c₀)))
    (hmiss : if b then ⟨u, true⟩ ∉ c₀ else ⟨u, false⟩ ∉ c₀)
    (hsub : ∀ l ∈ c₀, l.var = u ∨ l ∈ c) : FDeriv Ξ (qClauseToPForm c) :=
  qClauseBuild c (substBoolBot_ie Ξ u b d hmiss hsub)

/-- Polynomial tree-size bound on `fDeriv_qClause_of_substBool`. -/
theorem fDeriv_qClause_of_substBool_treeSize_le (Ξ : List PForm) (u : Nat) (b : Bool)
    {c₀ c : QClause} (d : FDeriv Ξ (pformSubstBool u b (qClauseToPForm c₀)))
    (hmiss : if b then ⟨u, true⟩ ∉ c₀ else ⟨u, false⟩ ∉ c₀)
    (hsub : ∀ l ∈ c₀, l.var = u ∨ l ∈ c) :
    (fDeriv_qClause_of_substBool Ξ u b d hmiss hsub).treeSize ≤
      15000 * (c.length + 1) ^ 2 * (d.treeSize + 30030 * (c₀.length + 1) ^ 2) := by
  dsimp only [fDeriv_qClause_of_substBool, substBoolBot_ie]
  have hel := fDeriv_elimMapWrap_treeSize_le (negLits c ++ Ξ)
    (fun l => pformSubstBool u b (qLitToPForm l).neg) 15
    (fun l => by
      dsimp only [pformSubstBool]
      have hsb := PForm.formSize_subst_le
        (fun v => if v = u then (if b then PForm.top else PForm.bot) else PForm.var v)
        (qLitToPForm l).neg 3 (by omega)
        (fun v _ => by split <;> [cases b <;> simp [PForm.top, PForm.formSize]; simp [PForm.formSize]])
      simp only [PForm.formSize_neg] at hsb
      have hl3 := formSize_qLitToPForm_le_ie l
      omega)
    c₀ (substBoolElem_ie Ξ u b hmiss hsub) 30000
    (fun l hl => by dsimp only [substBoolElem_ie]; exact substBoolLit_treeSize_le_ie _ u b l _ _)
    (goal := PForm.bot) (substBoolWrap_ie Ξ u b (c := c) d)
  have hwrap_sz : (substBoolWrap_ie Ξ u b (c := c) d).treeSize = d.treeSize := by
    dsimp only [substBoolWrap_ie]; rw [FDeriv.treeSize_weaken, fDerivCast_treeSize]
  rw [hwrap_sz] at hel
  simp only [PForm.formSize] at hel
  have hel' : (fDeriv_elimMapWrap (negLits c ++ Ξ)
      (fun l => pformSubstBool u b (qLitToPForm l).neg) c₀
      (substBoolElem_ie Ξ u b hmiss hsub) (substBoolWrap_ie Ξ u b (c := c) d)).treeSize ≤
      d.treeSize + 30030 * (c₀.length + 1) ^ 2 := by
    have hmul : c₀.length * (30000 + c₀.length * (15 + 1) + 1) ≤ 30030 * (c₀.length + 1) ^ 2 := by
      rw [Nat.pow_two]; nlinarith
    exact le_trans hel (by omega)
  exact le_trans (qClauseBuild_treeSize_le c _) (Nat.mul_le_mul_left _ hel')

/-- Map the variable index of a `QLit`. -/
def qLitMapVar (vm : Nat → Nat) (l : QLit) : QLit :=
  ⟨vm l.var, l.sign⟩

private def substIffLit_ie (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (hiff : ∀ l ∈ c, FDeriv Ξ ((PForm.var (vm₁ l.var)).iff (PForm.var (vm₂ l.var))))
    (l : QLit) (hl : l ∈ c) :
    FDeriv (negLits (c.map (qLitMapVar vm₂)) ++ Ξ) (qLitToPForm (qLitMapVar vm₁ l)).neg :=
  let Δ := negLits (c.map (qLitMapVar vm₂)) ++ Ξ
  let dIff := (hiff l hl).weaken fun _ h => List.mem_append_right _ h
  let hMem : (qLitToPForm (qLitMapVar vm₂ l)).neg ∈ Δ :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hl))
  match hs : l.sign with
  | true => fDerivCast (by simp [qLitMapVar, qLitToPForm, PForm.neg, hs]) <|
      .mp (fDeriv_rcomp_fast PForm.bot (fDeriv_and_fst_fast dIff))
        (fDerivCast (by simp [qLitMapVar, qLitToPForm, PForm.neg, hs]) (.hyp Δ _ hMem))
  | false => fDerivCast (by simp [qLitMapVar, qLitToPForm, PForm.neg, hs]) <|
      .mp (fDeriv_rcomp_fast PForm.bot (fDeriv_rcomp_fast PForm.bot (fDeriv_and_snd_fast dIff)))
        (fDerivCast (by simp [qLitMapVar, qLitToPForm, PForm.neg, hs]) (.hyp Δ _ hMem))

private def substIffWrap_ie (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (d : FDeriv Ξ (qClauseToPForm (c.map (qLitMapVar vm₁)))) :
    FDeriv (negLits (c.map (qLitMapVar vm₂)) ++ Ξ)
      (PForm.wrapImp (c.map fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) PForm.bot) :=
  let heq1 : qClauseToPForm (c.map (qLitMapVar vm₁)) =
      PForm.wrapImp (c.map fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) PForm.bot := by
    rw [qClauseToPForm_eq_wrapImp, negLits, List.map_map]; rfl
  (fDerivCast heq1 d).weaken fun _ h => List.mem_append_right _ h

private def substIffBot_ie (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (d : FDeriv Ξ (qClauseToPForm (c.map (qLitMapVar vm₁))))
    (hiff : ∀ l ∈ c, FDeriv Ξ ((PForm.var (vm₁ l.var)).iff (PForm.var (vm₂ l.var)))) :
    FDeriv (negLits (c.map (qLitMapVar vm₂)) ++ Ξ) PForm.bot :=
  fDeriv_elimMapWrap (negLits (c.map (qLitMapVar vm₂)) ++ Ξ)
    (fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) c
    (substIffLit_ie Ξ vm₁ vm₂ c hiff) (substIffWrap_ie Ξ vm₁ vm₂ c d)

/-- Rewrite a `QClause` through variable-level biconditionals `vm₁ ↔ vm₂` (`0`-Kalmar poly). -/
def fDeriv_qClause_substIff (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (d : FDeriv Ξ (qClauseToPForm (c.map (qLitMapVar vm₁))))
    (hiff : ∀ l ∈ c, FDeriv Ξ ((PForm.var (vm₁ l.var)).iff (PForm.var (vm₂ l.var)))) :
    FDeriv Ξ (qClauseToPForm (c.map (qLitMapVar vm₂))) :=
  qClauseBuild (c.map (qLitMapVar vm₂)) (substIffBot_ie Ξ vm₁ vm₂ c d hiff)

private theorem substIffLit_treeSize_le_ie (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (hiff : ∀ l ∈ c, FDeriv Ξ ((PForm.var (vm₁ l.var)).iff (PForm.var (vm₂ l.var))))
    (B : Nat) (hB : ∀ l (hl : l ∈ c), (hiff l hl).treeSize ≤ B) :
    ∀ l (hl : l ∈ c), (substIffLit_ie Ξ vm₁ vm₂ c hiff l hl).treeSize ≤ B + 1300
  | ⟨v, false⟩, hl => by
      dsimp only [substIffLit_ie]
      rw [fDerivCast_treeSize, fDeriv_mp_treeSize_ie, fDerivCast_treeSize]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (fDeriv_rcomp_fast_treeSize_le_ie PForm.bot _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (fDeriv_rcomp_fast_treeSize_le_ie PForm.bot _) _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (fDeriv_and_snd_fast_treeSize_le_ie _) _) _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.le_trans (Nat.le_of_eq (FDeriv.treeSize_weaken _ _))
            (hB ⟨v, false⟩ hl)) _) _) _) _) _) ?_
      have hq := formSize_qLitToPForm_le_ie (qLitMapVar vm₂ ⟨v, false⟩)
      simp only [FDeriv.treeSize, PForm.formSize_neg, PForm.formSize]
      omega
  | ⟨v, true⟩, hl => by
      dsimp only [substIffLit_ie]
      rw [fDerivCast_treeSize, fDeriv_mp_treeSize_ie, fDerivCast_treeSize]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (fDeriv_rcomp_fast_treeSize_le_ie PForm.bot _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (fDeriv_and_fst_fast_treeSize_le_ie _) _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.le_trans (Nat.le_of_eq (FDeriv.treeSize_weaken _ _))
            (hB ⟨v, true⟩ hl)) _) _) _) _) ?_
      have hq := formSize_qLitToPForm_le_ie (qLitMapVar vm₂ ⟨v, true⟩)
      simp only [FDeriv.treeSize, PForm.formSize_neg, PForm.formSize]
      omega

/-- Polynomial tree-size bound on `fDeriv_qClause_substIff`. -/
theorem fDeriv_qClause_substIff_treeSize_le (Ξ : List PForm) (vm₁ vm₂ : Nat → Nat) (c : QClause)
    (d : FDeriv Ξ (qClauseToPForm (c.map (qLitMapVar vm₁))))
    (hiff : ∀ l ∈ c, FDeriv Ξ ((PForm.var (vm₁ l.var)).iff (PForm.var (vm₂ l.var))))
    (B : Nat) (hB : ∀ l (hl : l ∈ c), (hiff l hl).treeSize ≤ B) :
    (fDeriv_qClause_substIff Ξ vm₁ vm₂ c d hiff).treeSize ≤
      15000 * (c.length + 1) ^ 2 * (d.treeSize + (c.length + 1) * (B + 1407 + 6 * c.length)) := by
  dsimp only [fDeriv_qClause_substIff, substIffBot_ie]
  have hel := fDeriv_elimMapWrap_treeSize_le (negLits (c.map (qLitMapVar vm₂)) ++ Ξ)
    (fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) 5
    (fun l => by simp only [PForm.formSize_neg]; have := formSize_qLitToPForm_le_ie (qLitMapVar vm₁ l); omega)
    c (substIffLit_ie Ξ vm₁ vm₂ c hiff) (B + 1300) (substIffLit_treeSize_le_ie Ξ vm₁ vm₂ c hiff B hB)
    (goal := PForm.bot) (substIffWrap_ie Ξ vm₁ vm₂ c d)
  have hwrap_sz : (substIffWrap_ie Ξ vm₁ vm₂ c d).treeSize = d.treeSize := by
    dsimp only [substIffWrap_ie]; rw [FDeriv.treeSize_weaken, fDerivCast_treeSize]
  rw [hwrap_sz] at hel
  simp only [PForm.formSize] at hel
  have hel' : (fDeriv_elimMapWrap (negLits (c.map (qLitMapVar vm₂)) ++ Ξ)
      (fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) c
      (substIffLit_ie Ξ vm₁ vm₂ c hiff) (substIffWrap_ie Ξ vm₁ vm₂ c d)).treeSize ≤
      d.treeSize + (c.length + 1) * (B + 1407 + 6 * c.length) := by
    have hmul : c.length * (B + 1300 + c.length * (5 + 1) + 1) ≤
        (c.length + 1) * (B + 1407 + 6 * c.length) := by
      rw [show (5 : Nat) + 1 = 6 from rfl]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact le_trans hel (Nat.add_le_add_left hmul _)
  have hb := qClauseBuild_treeSize_le (c.map (qLitMapVar vm₂))
    (fDeriv_elimMapWrap (negLits (c.map (qLitMapVar vm₂)) ++ Ξ)
      (fun l => (qLitToPForm (qLitMapVar vm₁ l)).neg) c
      (substIffLit_ie Ξ vm₁ vm₂ c hiff) (substIffWrap_ie Ξ vm₁ vm₂ c d))
  simp only [List.length_map] at hb
  exact le_trans hb (Nat.mul_le_mul_left _ hel')

/-- Total formula symbol size accumulated across an `IndExtStep` list. -/
def indExtStepsSize (ss : List IndExtStep) : Nat :=
  (ss.map IndExtStep.formula).foldl (fun acc φ => acc + φ.formSize) 0

/-- `indExtStepsSize` equals `PForm.listFormSize (ss.map IndExtStep.formula)`. -/
theorem indExtStepsSize_eq (ss : List IndExtStep) :
    indExtStepsSize ss = PForm.listFormSize (ss.map IndExtStep.formula) := by
  dsimp only [indExtStepsSize]; rw [foldl_add_formSize_imp, Nat.zero_add]

/-- `indExtStepsSize` is additive over list append. -/
theorem indExtStepsSize_append (s₁ s₂ : List IndExtStep) :
    indExtStepsSize (s₁ ++ s₂) = indExtStepsSize s₁ + indExtStepsSize s₂ := by
  simp only [indExtStepsSize_eq, List.map_append, PForm.listFormSize_append]

private theorem indExtStepsSize_pushFDerivRaw_ie (N off : Nat) {Γ : List PForm} {φ : PForm}
    (d : FDeriv Γ φ) :
    indExtStepsSize (pushFDerivRaw N off (fDerivToGenFrege d).steps) = d.treeSize := by
  let g := (fDerivToGenFrege d).steps
  have h1 : ∀ ss : List (GenFregeStep pformLang),
      (pushFDerivRaw N off ss).map IndExtStep.formula =
        (ss.map (fun s : GenFregeStep pformLang => (s.formula stdPFormRules : PForm))).map
          (PForm.subst (clampVars N)) := by
    intro ss; induction ss with
    | nil => rfl
    | cons s ss ih =>
        dsimp only [pushFDerivRaw] at ih ⊢
        simp only [List.map_cons, IndExtStep.formula, ih]
        refine congrArg (· :: _) ?_
        rw [shiftGFStep_formula_imp, clampGFStep_formula_imp]; rfl
  have h2 : (pformGenRun g : List PForm) =
      g.map (fun s : GenFregeStep pformLang => (s.formula stdPFormRules : PForm)) := by
    dsimp only [pformGenRun]
    suffices ∀ (prev : List pformLang.Form) (ss : List (GenFregeStep pformLang)),
        genFregeRun stdPFormRules prev ss = prev ++ ss.map (GenFregeStep.formula stdPFormRules) from
      this [] g
    intro prev ss; induction ss generalizing prev with
    | nil => exact (List.append_nil prev).symm
    | cons s ss ih => rw [genFregeRun, ih, List.map_cons, List.append_assoc, List.singleton_append]
  have hmap : (pushFDerivRaw N off g).map IndExtStep.formula =
      (pformGenRun g).map (PForm.subst (clampVars N)) := by
    rw [h1 g, ← h2]
  rw [indExtStepsSize_eq, hmap]
  have hcmap : PForm.listFormSize ((pformGenRun g).map (PForm.subst (clampVars N))) =
      PForm.listFormSize (pformGenRun g) := by
    dsimp only [PForm.listFormSize]; rw [List.map_map]; congr 1
    exact List.map_congr_left fun x _ => PForm.formSize_subst_clampVars N x
  rw [hcmap]
  simpa [pformGenRun, GenFregeDeriv.proofSize, langListFormSize, pformLang, PForm.listFormSize, g]
    using (fDerivToGenFrege_bounds d).1

/-- Emit a chain of Modus Ponens steps (`rule 3`) detaching `prems = [(P, idx), ...]`. -/
def emitMPChain (nextOff curIdx : Nat) (goal : PForm) : List (PForm × Nat) → List IndExtStep
  | [] => []
  | (P, idx) :: rest =>
      .prop (.rule 3 [curIdx, idx]
        (fun v => if v = 0 then (P : pformLang.Form) else PForm.wrapImp (rest.map Prod.fst) goal)) ::
        emitMPChain (nextOff + 1) nextOff goal rest

/-- Joint specification for `emitMPChain` (`hne` keeps result index `prev.length + prems.length - 1`). -/
theorem emitMPChain_spec (hyps : List PForm) (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (goal : PForm) (hgoal : goal.maxVarSucc ≤ base + defs.length) :
    ∀ (prems : List (PForm × Nat)) (prev : List PForm) (curIdx : Nat),
      curIdx < prev.length → (prems ≠ [] ∨ curIdx = prev.length - 1) →
      prev.getD curIdx PForm.bot = PForm.wrapImp (prems.map Prod.fst) goal →
      (∀ p ∈ prems, p.2 < prev.length ∧ prev.getD p.2 PForm.bot = p.1 ∧
        p.1.maxVarSucc ≤ base + defs.length) →
      let out := emitMPChain prev.length curIdx goal prems
      out.length = prems.length ∧
      indExtStepsCheck hyps Φ base defs prev out = true ∧
      (indExtRun prev out).getD (prev.length + prems.length - 1) PForm.bot = goal ∧
      (∀ k < prev.length, (indExtRun prev out).getD k PForm.bot = prev.getD k PForm.bot) ∧
      indExtStepsSize out ≤ prems.length * (PForm.wrapImp (prems.map Prod.fst) goal).formSize
  | [], prev, curIdx, _, hne, hcur, _ => by
      have hce : curIdx = prev.length - 1 := hne.resolve_left (fun h => h rfl)
      refine ⟨rfl, rfl, hce ▸ hcur, fun _ _ => rfl, Nat.zero_le _⟩
  | (P, idx) :: rest, prev, curIdx, hcur_lt, _, hcur_eq, hprems => by
      have hp := hprems (P, idx) List.mem_cons_self
      let B := PForm.wrapImp (rest.map Prod.fst) goal
      let s : IndExtStep := .prop (.rule 3 [curIdx, idx] (fun v => if v = 0 then (P : pformLang.Form) else B))
      have hBmax : B.maxVarSucc ≤ base + defs.length := maxVarSucc_wrapImp_le_ie goal hgoal _
        fun g hg => let ⟨p, hpm, hpe⟩ := List.mem_map.mp hg
          hpe ▸ (hprems p (List.mem_cons_of_mem _ hpm)).2.2
      have hstep : indExtStepCheck hyps Φ base defs prev s = true :=
        indExtStepCheck_mp_imp hyps Φ base defs prev curIdx idx hcur_lt hp.1 hcur_eq hp.2.1 hBmax
      have hf : s.formula = B := by
        have hc3 : (stdPFormRules[3]'(by decide)).concl = PForm.var 1 := rfl
        dsimp only [s, IndExtStep.formula, GenFregeStep.formula]
        rw [dite_eq_left_of_eq_true (eq_true (by decide : 3 < stdPFormRules.length)), hc3]; rfl
      let prev' := prev ++ [s.formula]
      have hprev'_len : prev'.length = prev.length + 1 := by simp [prev']
      have hprev'_new : prev'.getD prev.length PForm.bot = B := by
        rw [← hf]; exact getD_append_singleton_self_ie prev s.formula
      have hprev'_old : ∀ {k}, k < prev.length → prev'.getD k PForm.bot = prev.getD k PForm.bot :=
        fun hk => getD_append_left_ie prev [s.formula] hk
      have hrest := emitMPChain_spec hyps Φ base defs goal hgoal rest prev' prev.length
        (by rw [hprev'_len]; omega) (Or.inr (by rw [hprev'_len]; omega)) hprev'_new
        (fun p hr => let hp' := hprems p (List.mem_cons_of_mem _ hr)
          ⟨by rw [hprev'_len]; omega, by rw [hprev'_old hp'.1]; exact hp'.2.1, hp'.2.2⟩)
      rw [hprev'_len] at hrest
      have hwrap_le : B.formSize ≤ (PForm.wrapImp (((P, idx) :: rest).map Prod.fst) goal).formSize := by
        simp only [B, List.map_cons, PForm.wrapImp_cons, PForm.formSize]; omega
      have hsz1 : indExtStepsSize [s] = B.formSize := by
        simp only [indExtStepsSize, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          Nat.zero_add, hf]
      have hmp_step : emitMPChain prev.length curIdx goal ((P, idx) :: rest) =
          s :: emitMPChain (prev.length + 1) prev.length goal rest := rfl
      have hprev_eq : prev ++ [s.formula] = prev' := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hmp_step, List.length_cons, hrest.1]; simp
      · rw [hmp_step]; dsimp only [indExtStepsCheck]; rw [hstep, Bool.true_and, hprev_eq]; exact hrest.2.1
      · rw [hmp_step]; dsimp only [indExtRun]; rw [hprev_eq]
        simpa [show prev.length + 1 + rest.length - 1 =
          prev.length + ((P, idx) :: rest).length - 1 by simp] using hrest.2.2.1
      · intro k hk; rw [hmp_step]; dsimp only [indExtRun]; rw [hprev_eq]
        rw [hrest.2.2.2.1 k (by omega), hprev'_old hk]
      · rw [hmp_step, show s :: emitMPChain (prev.length + 1) prev.length goal rest =
            [s] ++ emitMPChain (prev.length + 1) prev.length goal rest from rfl,
          indExtStepsSize_append, hsz1]
        let W := (PForm.wrapImp (((P, idx) :: rest).map Prod.fst) goal).formSize
        calc B.formSize + indExtStepsSize (emitMPChain (prev.length + 1) prev.length goal rest)
            ≤ W + rest.length * B.formSize := Nat.add_le_add hwrap_le hrest.2.2.2.2
          _ ≤ W + rest.length * W := Nat.add_le_add_left (Nat.mul_le_mul_left rest.length hwrap_le) W
          _ = ((P, idx) :: rest).length * W := by simp only [List.length_cons]; ring

/-- Emit a verified `FDeriv` block parameterized by previous line premises `(P, idx)`. -/
def emitWrappedSteps {hyps : List PForm} (N off : Nat) (prems : List (PForm × Nat))
    (goal : PForm) (d : FDeriv (prems.map Prod.fst ++ hyps) goal) : List IndExtStep :=
  let d' := (fDeriv_multi_deduction (prems.map Prod.fst) hyps d).weaken (fun _ h => h)
  let head := pushFDerivRaw N off (fDerivToGenFrege d').steps
  head ++ emitMPChain (off + head.length) (off + head.length - 1) goal prems

/-- Complete specification of `emitWrappedSteps` (`length > 0`, valid, last=goal, old, poly size). -/
theorem emitWrappedSteps_spec (hyps : List PForm) (Φ : DQBF) (base : Nat) (defs : List IndExtDef)
    (hhyps : ∀ h ∈ hyps, h.maxVarSucc ≤ base + defs.length)
    (prev : List PForm) (prems : List (PForm × Nat)) (goal : PForm)
    (hgoal : goal.maxVarSucc ≤ base + defs.length)
    (hprems : ∀ p ∈ prems, p.2 < prev.length ∧ prev.getD p.2 PForm.bot = p.1 ∧
      p.1.maxVarSucc ≤ base + defs.length)
    (d : FDeriv (prems.map Prod.fst ++ hyps) goal) :
    let out := emitWrappedSteps (base + defs.length) prev.length prems goal d
    0 < out.length ∧
    indExtStepsCheck hyps Φ base defs prev out = true ∧
    (indExtRun prev out).getD (prev.length + out.length - 1) PForm.bot = goal ∧
    (∀ k < prev.length, (indExtRun prev out).getD k PForm.bot = prev.getD k PForm.bot) ∧
    indExtStepsSize out ≤
      400 * (PForm.listFormSize (prems.map Prod.fst) + prems.length + 2) ^ 2 * d.treeSize +
        prems.length * (PForm.wrapImp (prems.map Prod.fst) goal).formSize := by
  let N := base + defs.length
  let d0 := fDeriv_multi_deduction (prems.map Prod.fst) hyps d
  let d' := d0.weaken (fun _ h => h)
  let head := pushFDerivRaw N prev.length (fDerivToGenFrege d').steps
  have hhead_len : head.length = (fDerivToGenFrege d').steps.length :=
    pushFDerivRaw_length_imp N prev.length _
  have hhead_pos : 0 < head.length := by
    rw [hhead_len]; exact List.length_pos_of_ne_nil (fDerivToGenFrege d').nonempty
  have hwrapMax := maxVarSucc_wrapImp_le_ie goal hgoal (prems.map Prod.fst)
    fun g hg => let ⟨p, hp, hpe⟩ := List.mem_map.mp hg; hpe ▸ (hprems p hp).2.2
  have hv_head : indExtStepsCheck hyps Φ base defs prev head = true :=
    indExtStepsCheck_pushFDerivRaw_imp hyps Φ base defs prev hhyps (fun _ h => h) d0
  let mid := indExtRun prev head
  have hmid_len : mid.length = prev.length + head.length := indExtRun_length_imp _ _
  have hmid_last : mid.getD (prev.length + head.length - 1) PForm.bot =
      PForm.wrapImp (prems.map Prod.fst) goal := by
    dsimp only [mid, head]; rw [hhead_len]
    exact indExtRun_pushFDerivRaw_last_imp prev N d' hwrapMax
  have hmid_old : ∀ {k}, k < prev.length → mid.getD k PForm.bot = prev.getD k PForm.bot :=
    fun hk => indExtRun_pushFDerivRaw_getD_old_imp prev N _ hk
  have hmp := emitMPChain_spec hyps Φ base defs goal hgoal prems mid
    (prev.length + head.length - 1) (by rw [hmid_len]; omega)
    (Or.inr (by rw [hmid_len])) hmid_last (fun p hp => let h := hprems p hp
      ⟨by rw [hmid_len]; omega, by rw [hmid_old h.1]; exact h.2.1, h.2.2⟩)
  rw [hmid_len] at hmp
  have hout_def : emitWrappedSteps (base + defs.length) prev.length prems goal d =
      head ++ emitMPChain (prev.length + head.length) (prev.length + head.length - 1) goal prems := rfl
  rw [hout_def]
  refine ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le hhead_pos (Nat.le_add_right _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [indExtStepsCheck_append_imp, hv_head, Bool.true_and]; exact hmp.2.1
  · rw [indExtRun_append_imp, List.length_append, hmp.1, ← Nat.add_assoc]; exact hmp.2.2.1
  · intro k hk; rw [indExtRun_append_imp, hmp.2.2.2.1 k (by omega), hmid_old hk]
  · rw [indExtStepsSize_append, indExtStepsSize_pushFDerivRaw_ie, FDeriv.treeSize_weaken]
    have hmd := fDeriv_multi_deduction_treeSize_le (prems.map Prod.fst) hyps d
    rw [List.length_map] at hmd
    exact Nat.add_le_add hmd hmp.2.2.2.2

/-- Emit a single dependency-admissible `∀-red` step producing `pformSubstBool u b φ₀`. -/
def emitOneUnivRed (u : Nat) (b : Bool) (curIdx : Nat) (φ₀ : PForm) : IndExtStep :=
  .univRed u b curIdx (pformSubstBool u b φ₀)

/-- Complete specification of `emitOneUnivRed`. -/
theorem emitOneUnivRed_spec (hyps : List PForm) (Φ : DQBF) (base : Nat)
    (defs : List IndExtDef) (prev : List PForm) (u : Nat) (b : Bool) (curIdx : Nat)
    (φ₀ : PForm) (hcur : curIdx < prev.length) (hget : prev.getD curIdx PForm.bot = φ₀)
    (hu : u ∈ Φ.univVars) (hall : pformIndVarsAllowed Φ base defs u φ₀ = true) :
    let s := emitOneUnivRed u b curIdx φ₀
    indExtStepsCheck hyps Φ base defs prev [s] = true ∧
    (indExtRun prev [s]).getD prev.length PForm.bot = pformSubstBool u b φ₀ ∧
    (∀ k < prev.length, (indExtRun prev [s]).getD k PForm.bot = prev.getD k PForm.bot) ∧
    indExtStepsSize [s] ≤ 3 * φ₀.formSize := by
  dsimp only [emitOneUnivRed, indExtStepsCheck, indExtStepCheck, indExtRun]
  rw [getElem?_eq_some_of_getD_ie prev hcur hget]
  have hv : (decide (u ∈ Φ.univVars) && pformIndVarsAllowed Φ base defs u φ₀ &&
      decide (pformSubstBool u b φ₀ = pformSubstBool u b φ₀)) = true := by
    simp [hu, hall]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hv, rfl⟩, getD_append_singleton_self_ie prev _,
    fun _ hk => getD_append_left_ie prev _ hk, ?_⟩
  have hsb := PForm.formSize_subst_le
    (fun v => if v = u then (if b then PForm.top else PForm.bot) else PForm.var v)
    φ₀ 3 (by omega)
    (fun v _ => by split <;> [cases b <;> simp [PForm.top, PForm.formSize]; simp [PForm.formSize]])
  rw [Nat.mul_comm] at hsb
  simpa [indExtStepsSize, IndExtStep.formula, pformSubstBool] using hsb

private theorem indExtDeps_of_mem_univ_ie {Φ : DQBF} {base : Nat} (hge : dqbfVarBound Φ ≤ base)
    (defs : List IndExtDef) {u : Nat} (hu : u ∈ Φ.univVars) :
    indExtDeps Φ base defs u = [u] := by
  have hlt : u < base := Nat.lt_of_lt_of_le (lt_dqbfVarBound_of_mem_univ hu) hge
  simp [indExtDeps, lookupIndExtDeps, hlt, Φ.wf_disjoint u hu]

private theorem condsImp_not_occurs_ie : ∀ (xs : List (Nat × Bool)) (u : Nat) (body : PForm),
    (∀ x ∈ xs, x.1 ≠ u) → body.occursIn u = false → (condsImp xs body).occursIn u = false
  | [], _, _, _, hb => hb
  | p :: ps, u, body, hxs, hb => by
      have hp : p.1 ≠ u := hxs p List.mem_cons_self
      have hcl : (condLitToPForm p).occursIn u = false := by
        cases h2 : p.2 <;> simp [condLitToPForm, h2, PForm.neg, PForm.occursIn, Ne.symm hp]
      change ((condLitToPForm p).occursIn u || (condsImp ps body).occursIn u) = false
      rw [hcl, condsImp_not_occurs_ie ps u body (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hb]; rfl

private theorem pformIndVarsAllowed_condsImp_ie (Φ : DQBF) {base : Nat} (hge : dqbfVarBound Φ ≤ base)
    (defs : List IndExtDef) (u : Nat) (body : PForm)
    (hb : ∀ v, body.occursIn v = true → v = u ∨ u ∉ indExtDeps Φ base defs v) :
    ∀ xs : List (Nat × Bool), (∀ x ∈ xs, x.1 ∈ Φ.univVars) →
      pformIndVarsAllowed Φ base defs u (condsImp xs body) = true
  | [], _ => (pformIndVarsAllowed_iff Φ base defs u body).mpr hb
  | p :: ps, hxs => by
      have hp_u := hxs p List.mem_cons_self
      have hlit : pformIndVarsAllowed Φ base defs u (condLitToPForm p) = true := by
        refine (pformIndVarsAllowed_iff Φ base defs u _).mpr fun v hv => ?_
        have hvp : v = p.1 := by
          cases h2 : p.2 <;> simp [condLitToPForm, h2, PForm.neg, PForm.occursIn] at hv <;> exact hv
        subst hvp
        by_cases hvu : p.1 = u
        · exact Or.inl hvu
        · right; rw [indExtDeps_of_mem_univ_ie hge defs hp_u]; simp [Ne.symm hvu]
      have hrest := pformIndVarsAllowed_condsImp_ie Φ hge defs u body hb ps
        fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      change pformIndVarsAllowed Φ base defs u ((condLitToPForm p).imp (condsImp ps body)) = true
      simp only [pformIndVarsAllowed, hlit, hrest, Bool.and_self]

private def mkTopMP_ie (nextOff topIdx : Nat) (rem : PForm) : IndExtStep :=
  .prop (.rule 3 [nextOff, topIdx] (fun v => if v = 0 then (PForm.top : pformLang.Form) else rem))

/-- Emit a chain of universal reductions followed by detaching `PForm.top` via Modus Ponens. -/
def emitUnivRedChain (nextOff curIdx topIdx : Nat) (body : PForm) :
    List (Nat × Bool) → List IndExtStep
  | [] => []
  | (u, b) :: rest =>
      IndExtStep.univRed u b curIdx (PForm.imp PForm.top (condsImp rest body)) ::
        mkTopMP_ie nextOff topIdx (condsImp rest body) ::
        emitUnivRedChain (nextOff + 2) (nextOff + 1) topIdx body rest

/-- Complete specification of `emitUnivRedChain`. -/
theorem emitUnivRedChain_spec (hyps : List PForm) (Φ : DQBF) {base : Nat}
    (hge : dqbfVarBound Φ ≤ base) (defs : List IndExtDef)
    (topIdx : Nat) (body : PForm) (hbody_max : body.maxVarSucc ≤ base + defs.length) :
    ∀ (conds : List (Nat × Bool)) (prev : List PForm) (curIdx : Nat),
      topIdx < prev.length → prev.getD topIdx PForm.bot = PForm.top →
      curIdx < prev.length → (conds ≠ [] ∨ curIdx = prev.length - 1) →
      prev.getD curIdx PForm.bot = condsImp conds body →
      (conds.map Prod.fst).Nodup →
      (∀ ub ∈ conds, ub.1 ∈ Φ.univVars ∧ body.occursIn ub.1 = false ∧
        ∀ v, body.occursIn v = true → ub.1 ∉ indExtDeps Φ base defs v) →
      let out := emitUnivRedChain prev.length curIdx topIdx body conds
      out.length = 2 * conds.length ∧
      indExtStepsCheck hyps Φ base defs prev out = true ∧
      (indExtRun prev out).getD (prev.length + 2 * conds.length - 1) PForm.bot = body ∧
      (∀ k < prev.length, (indExtRun prev out).getD k PForm.bot = prev.getD k PForm.bot) ∧
      indExtStepsSize out ≤ conds.length * (2 * (condsImp conds body).formSize + 4)
  | [], prev, curIdx, _, _, _, hne, hcur, _, _ => by
      have hce : curIdx = prev.length - 1 := hne.resolve_left (fun h => h rfl)
      refine ⟨rfl, rfl, hce ▸ hcur, fun _ _ => rfl, Nat.zero_le _⟩
  | (u, b) :: rest, prev, curIdx, htop_lt, htop_eq, hcur_lt, _, hcur_eq, hnd, hconds => by
      obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hu_spec := hconds (u, b) List.mem_cons_self
      let rem := condsImp rest body
      have hrem_nu : rem.occursIn u = false := condsImp_not_occurs_ie rest u body
        (fun p hp hpe => hu_nin (hpe ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)) hu_spec.2.1
      have hsub : pformSubstBool u b (condsImp ((u, b) :: rest) body) = PForm.imp PForm.top rem := by
        have hcl : pformSubstBool u b (condLitToPForm (u, b)) = PForm.top := by
          cases b <;> simp [condLitToPForm, pformSubstBool, PForm.subst, PForm.neg, PForm.top]
        have hrem_fix : pformSubstBool u b rem = rem := PForm.subst_single_unused _ hrem_nu
        change PForm.imp (pformSubstBool u b (condLitToPForm (u, b))) (pformSubstBool u b rem) = _
        rw [hcl, hrem_fix]
      have hall := pformIndVarsAllowed_condsImp_ie Φ hge defs u body (fun v hv => Or.inr (hu_spec.2.2 v hv))
        ((u, b) :: rest) fun x hx => (hconds x hx).1
      let concl := PForm.imp PForm.top rem
      let sU := IndExtStep.univRed u b curIdx concl
      have hvU : indExtStepCheck hyps Φ base defs prev sU = true := by
        dsimp only [sU, indExtStepCheck]; rw [getElem?_eq_some_of_getD_ie prev hcur_lt hcur_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hu_spec.1, hall⟩, hsub.symm⟩
      let prev1 := prev ++ [concl]
      have hp1_len : prev1.length = prev.length + 1 := by simp [prev1]
      have hrem_max := maxVarSucc_condsImp_le rest body (fun ub hub => Nat.lt_of_lt_of_le
        (lt_dqbfVarBound_of_mem_univ (hconds ub (List.mem_cons_of_mem _ hub)).1)
        (Nat.le_trans hge (Nat.le_add_right _ _))) hbody_max
      let sMP := mkTopMP_ie prev.length topIdx rem
      have hvMP : indExtStepCheck hyps Φ base defs prev1 sMP = true :=
        indExtStepCheck_mp_imp hyps Φ base defs prev1 prev.length topIdx (by rw [hp1_len]; omega)
          (by rw [hp1_len]; omega) (getD_append_singleton_self_ie prev concl)
          (by rw [getD_append_left_ie prev [concl] htop_lt]; exact htop_eq) hrem_max
      have hfMP : sMP.formula = rem := by
        have hc3 : (stdPFormRules[3]'(by decide)).concl = PForm.var 1 := rfl
        dsimp only [sMP, mkTopMP_ie, IndExtStep.formula, GenFregeStep.formula]
        rw [dite_eq_left_of_eq_true (eq_true (by decide : 3 < stdPFormRules.length)), hc3]; rfl
      let prev2 := prev1 ++ [rem]
      have hp2_len : prev2.length = prev.length + 2 := by simp [prev2, hp1_len]
      have hp2_top : prev2.getD topIdx PForm.bot = PForm.top := by
        dsimp only [prev2, prev1]; rw [List.append_assoc, getD_append_left_ie _ _ htop_lt]; exact htop_eq
      have hp2_rem : prev2.getD (prev.length + 1) PForm.bot = rem := by
        simp [prev2, hp1_len]
      have hrest := emitUnivRedChain_spec hyps Φ hge defs topIdx body hbody_max rest prev2
        (prev.length + 1) (by rw [hp2_len]; omega) hp2_top (by rw [hp2_len]; omega)
        (Or.inr (by rw [hp2_len]; omega)) hp2_rem hrest_nd
        (fun ub hub => hconds ub (List.mem_cons_of_mem _ hub))
      rw [hp2_len] at hrest
      have hrem_sz : rem.formSize ≤ (condsImp ((u, b) :: rest) body).formSize := by
        simp only [rem, condsImp, List.map_cons, PForm.wrapImp_cons, PForm.formSize]; omega
      have hsz2 : indExtStepsSize [sU, sMP] = concl.formSize + rem.formSize := by
        simp only [indExtStepsSize, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          Nat.zero_add, hfMP]; rfl
      have hchain : emitUnivRedChain prev.length curIdx topIdx body ((u, b) :: rest) =
          sU :: sMP :: emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest := rfl
      have hp1_eq : prev ++ [sU.formula] = prev1 := rfl
      have hp2_eq : prev1 ++ [sMP.formula] = prev2 := by simp [prev2, hfMP]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hchain, List.length_cons, List.length_cons, hrest.1, List.length_cons, Nat.mul_add, Nat.mul_one]
      · rw [hchain, indExtStepsCheck, indExtStepsCheck, hvU, Bool.true_and, hp1_eq, hvMP,
          Bool.true_and, hp2_eq]; exact hrest.2.1
      · rw [hchain]
        show (indExtRun ((prev ++ [sU.formula]) ++ [sMP.formula])
          (emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest)).getD
          (prev.length + 2 * ((u, b) :: rest).length - 1) PForm.bot = body
        rw [hp1_eq, hp2_eq]; simpa [show prev.length + 2 + 2 * rest.length - 1 =
          prev.length + 2 * ((u, b) :: rest).length - 1 by simp; omega] using hrest.2.2.1
      · intro k hk; rw [hchain]
        show (indExtRun ((prev ++ [sU.formula]) ++ [sMP.formula])
          (emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest)).getD k PForm.bot =
          prev.getD k PForm.bot
        rw [hp1_eq, hp2_eq, hrest.2.2.2.1 k (by omega)]
        dsimp only [prev2, prev1]; rw [List.append_assoc, getD_append_left_ie _ _ hk]
      · rw [hchain, show sU :: sMP :: emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest =
            [sU, sMP] ++ emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest from rfl,
          indExtStepsSize_append, hsz2]
        have hconcl_sz : concl.formSize = 4 + rem.formSize := by
          simp only [concl, PForm.formSize, PForm.formSize_top]
        let W := 2 * (condsImp ((u, b) :: rest) body).formSize + 4
        have hstep_le : concl.formSize + rem.formSize ≤ W := by rw [hconcl_sz]; omega
        have hrem_W : 2 * rem.formSize + 4 ≤ W := by omega
        calc concl.formSize + rem.formSize +
              indExtStepsSize (emitUnivRedChain (prev.length + 2) (prev.length + 1) topIdx body rest)
            ≤ W + rest.length * (2 * rem.formSize + 4) := Nat.add_le_add hstep_le hrest.2.2.2.2
          _ ≤ W + rest.length * W := Nat.add_le_add_left (Nat.mul_le_mul_left rest.length hrem_W) W
          _ = ((u, b) :: rest).length * W := by simp only [List.length_cons]; ring

private def guardWitnessPhiPos : PForm :=
  ((PForm.var 0).neg).imp (((PForm.var 2).neg).neg.imp PForm.bot)

private def guardWitnessPhiNeg : PForm :=
  (((PForm.var 0).neg).neg).imp (((PForm.var 2).neg).imp PForm.bot)

private def guardWitnessDefs : List IndExtDef := [{ conds := [(0, true)], body := PForm.var 1 }]
private def guardWitnessHyps : List PForm :=
  unguardedIndExtHyps 2 guardWitnessDefs ++ dqbfMatrixPForms guardWitnessDQBF

private theorem guardWitnessHyps_max : ∀ h ∈ guardWitnessHyps, h.maxVarSucc ≤ 3 := by
  intro h hm
  simp only [guardWitnessHyps, guardWitnessDefs, unguardedIndExtHyps, unguardedIndExtAxiom,
    dqbfMatrixPForms, guardWitnessDQBF, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hm
  rcases hm with rfl | ⟨c, rfl | rfl, rfl⟩ <;> decide

private def guardWitnessDerivPos : FDeriv ([] ++ guardWitnessHyps) guardWitnessPhiPos :=
  let dAx : FDeriv guardWitnessHyps ((PForm.var 2).iff (PForm.var 1)) :=
    .hyp _ _ (by simp [guardWitnessHyps, guardWitnessDefs, unguardedIndExtHyps, unguardedIndExtAxiom])
  let d21nn := fDeriv_rcomp_fast PForm.bot (fDeriv_rcomp_fast PForm.bot (fDeriv_and_fst_fast dAx))
  let dC0 : FDeriv guardWitnessHyps (((PForm.var 0).neg).imp (((PForm.var 1).neg.neg).imp PForm.bot)) :=
    .hyp _ (qClauseToPForm [⟨0, true⟩, ⟨1, false⟩])
      (by simp [guardWitnessHyps, dqbfMatrixPForms, guardWitnessDQBF])
  fDeriv_comp (fDeriv_rcomp_fast PForm.bot d21nn) dC0

private def guardWitnessDerivNeg : FDeriv ([] ++ guardWitnessHyps) guardWitnessPhiNeg :=
  let dAx : FDeriv guardWitnessHyps ((PForm.var 2).iff (PForm.var 1)) :=
    .hyp _ _ (by simp [guardWitnessHyps, guardWitnessDefs, unguardedIndExtHyps, unguardedIndExtAxiom])
  let d21n := fDeriv_rcomp_fast PForm.bot (fDeriv_and_snd_fast dAx)
  let dC1 : FDeriv guardWitnessHyps (((PForm.var 0).neg.neg).imp (((PForm.var 1).neg).imp PForm.bot)) :=
    .hyp _ (qClauseToPForm [⟨0, false⟩, ⟨1, true⟩])
      (by simp [guardWitnessHyps, dqbfMatrixPForms, guardWitnessDQBF])
  fDeriv_comp (fDeriv_rcomp_fast PForm.bot d21n) dC1

private def gwPsi0 : PForm := pformSubstBool 0 false guardWitnessPhiPos
private def gwPsi1 : PForm := pformSubstBool 0 true guardWitnessPhiNeg

private def guardWitnessDerivEnd : FDeriv ([gwPsi0, gwPsi1] ++ guardWitnessHyps) PForm.bot :=
  .mp (.mp (.hyp _ gwPsi0 (by simp)) (fDeriv_top _))
    (.mp (.hyp _ gwPsi1 (by simp)) (fDeriv_top_nn _))

private def gwB1 : List IndExtStep :=
  emitWrappedSteps (2 + guardWitnessDefs.length) ([] : List PForm).length []
    guardWitnessPhiPos guardWitnessDerivPos

private def gwB2 : List IndExtStep :=
  emitWrappedSteps (2 + guardWitnessDefs.length) gwB1.length [] guardWitnessPhiNeg guardWitnessDerivNeg

private def gwU1 : IndExtStep := emitOneUnivRed 0 false (gwB1.length - 1) guardWitnessPhiPos
private def gwU2 : IndExtStep := emitOneUnivRed 0 true (gwB1.length + gwB2.length - 1) guardWitnessPhiNeg

private def gwB3 : List IndExtStep :=
  emitWrappedSteps (2 + guardWitnessDefs.length) (gwB1.length + gwB2.length + 2)
    [(gwPsi0, gwB1.length + gwB2.length), (gwPsi1, gwB1.length + gwB2.length + 1)]
    PForm.bot (by dsimp only [List.map, Prod.fst]; exact guardWitnessDerivEnd)

private def gwSteps : List IndExtStep := gwB1 ++ (gwB2 ++ ([gwU1] ++ ([gwU2] ++ gwB3)))

private theorem gwB1_def : gwB1 = emitWrappedSteps (2 + guardWitnessDefs.length)
    ([] : List PForm).length [] guardWitnessPhiPos guardWitnessDerivPos := rfl
private theorem gwB2_def : gwB2 = emitWrappedSteps (2 + guardWitnessDefs.length)
    gwB1.length [] guardWitnessPhiNeg guardWitnessDerivNeg := rfl
private theorem gwU1_def : gwU1 = emitOneUnivRed 0 false (gwB1.length - 1) guardWitnessPhiPos := rfl
private theorem gwU2_def :
    gwU2 = emitOneUnivRed 0 true (gwB1.length + gwB2.length - 1) guardWitnessPhiNeg := rfl
private theorem gwB3_def :
    gwB3 = emitWrappedSteps (2 + guardWitnessDefs.length) (gwB1.length + gwB2.length + 2)
      [(gwPsi0, gwB1.length + gwB2.length), (gwPsi1, gwB1.length + gwB2.length + 1)]
      PForm.bot (by dsimp only [List.map, Prod.fst]; exact guardWitnessDerivEnd) := rfl

private theorem gwSteps_spec :
    unguardedStepsValid guardWitnessDQBF 2 guardWitnessDefs [] gwSteps = true ∧
    ∃ hne : gwSteps ≠ [], (gwSteps.getLast hne).formula = PForm.bot := by
  have hmax : ∀ h ∈ guardWitnessHyps, h.maxVarSucc ≤ 2 + guardWitnessDefs.length := guardWitnessHyps_max
  have hb1 := emitWrappedSteps_spec guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs hmax
    [] [] guardWitnessPhiPos (by decide) (fun _ h => by cases h) guardWitnessDerivPos
  dsimp only at hb1
  rw [← gwB1_def, List.length_nil, Nat.zero_add] at hb1
  let p1 := indExtRun [] gwB1
  have hp1 : p1.length = gwB1.length := by simpa [p1] using indExtRun_length_imp [] gwB1
  have hb2 := emitWrappedSteps_spec guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs hmax
    p1 [] guardWitnessPhiNeg (by decide) (fun _ h => by cases h) guardWitnessDerivNeg
  dsimp only at hb2
  rw [hp1, ← gwB2_def] at hb2
  let p2 := indExtRun p1 gwB2
  have hp2 : p2.length = gwB1.length + gwB2.length :=
    (indExtRun_length_imp p1 gwB2).trans (congrArg (· + gwB2.length) hp1)
  have hg1 : p2.getD (gwB1.length - 1) PForm.bot = guardWitnessPhiPos := by
    rw [hb2.2.2.2.1 _ (by omega)]; exact hb1.2.2.1
  have hu1 := emitOneUnivRed_spec guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs p2
    0 false (gwB1.length - 1) guardWitnessPhiPos (by omega) hg1 (by decide) (by decide)
  dsimp only at hu1
  rw [← gwU1_def] at hu1
  let p3 := indExtRun p2 [gwU1]
  have hp3 : p3.length = gwB1.length + gwB2.length + 1 :=
    (indExtRun_length_imp p2 [gwU1]).trans (by simp [hp2])
  have hg2 : p3.getD (gwB1.length + gwB2.length - 1) PForm.bot = guardWitnessPhiNeg := by
    rw [hu1.2.2.1 _ (by omega)]; exact hb2.2.2.1
  have hu2 := emitOneUnivRed_spec guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs p3
    0 true (gwB1.length + gwB2.length - 1) guardWitnessPhiNeg (by omega) hg2 (by decide) (by decide)
  dsimp only at hu2
  rw [← gwU2_def] at hu2
  let p4 := indExtRun p3 [gwU2]
  have hp4 : p4.length = gwB1.length + gwB2.length + 2 :=
    (indExtRun_length_imp p3 [gwU2]).trans (by simp [hp3])
  have hpsi0 : p4.getD (gwB1.length + gwB2.length) PForm.bot = gwPsi0 := by
    rw [hu2.2.2.1 _ (by omega)]; dsimp only [gwPsi0]; simpa [hp2] using hu1.2.1
  have hpsi1 : p4.getD (gwB1.length + gwB2.length + 1) PForm.bot = gwPsi1 := by
    dsimp only [gwPsi1]; simpa [hp3] using hu2.2.1
  have hb3 := emitWrappedSteps_spec guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs hmax
    p4 [(gwPsi0, gwB1.length + gwB2.length), (gwPsi1, gwB1.length + gwB2.length + 1)]
    PForm.bot (by decide)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by omega, hpsi0, maxVarSucc_pformSubstBool_imp false (by decide)⟩
      · rw [List.mem_singleton.mp hp']
        exact ⟨by omega, hpsi1, maxVarSucc_pformSubstBool_imp true (by decide)⟩)
    (by dsimp only [List.map, Prod.fst]; exact guardWitnessDerivEnd)
  dsimp only at hb3
  rw [hp4, ← gwB3_def] at hb3
  have hne : gwSteps ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _
      (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _
        (List.ne_nil_of_length_pos hb3.1))))
  have hval : unguardedStepsValid guardWitnessDQBF 2 guardWitnessDefs [] gwSteps = true := by
    change indExtStepsCheck guardWitnessHyps guardWitnessDQBF 2 guardWitnessDefs [] gwSteps = true
    dsimp only [gwSteps]
    rw [indExtStepsCheck_append_imp, hb1.2.1, Bool.true_and,
      indExtStepsCheck_append_imp, show indExtRun [] gwB1 = p1 from rfl, hb2.2.1, Bool.true_and,
      indExtStepsCheck_append_imp, show indExtRun p1 gwB2 = p2 from rfl, hu1.1, Bool.true_and,
      indExtStepsCheck_append_imp, show indExtRun p2 [gwU1] = p3 from rfl, hu2.1, Bool.true_and]
    exact hb3.2.1
  have hbot : (gwSteps.getLast hne).formula = PForm.bot := by
    have hrun : indExtRun [] gwSteps = indExtRun p4 gwB3 := by
      dsimp only [gwSteps]; simp only [indExtRun_append_imp]; rfl
    have hlen : gwSteps.length = gwB1.length + gwB2.length + 2 + gwB3.length := by
      dsimp only [gwSteps]; simp only [List.length_append, List.length_singleton]; omega
    exact getLast_formula_of_indExtRun_ie [] gwSteps hne
      (by simpa [hrun, hlen, Nat.zero_add] using hb3.2.2.1)
  exact ⟨hval, hne, hbot⟩

/-- **Negative-Control Witness (`Chew–Peitl '25`):**
Without the mandatory `u = b` guard on indicator extensions, `UnguardedIndExtFregeProof` refutes
the `decide`-verified true `DQBF` `guardWitnessDQBF` (`∀ u ∃ x. u ↔ x`), establishing necessity
of the guard (`¬ (∀ π : UnguardedIndExtFregeProof guardWitnessDQBF, DQBFFalse guardWitnessDQBF)`). -/
def guardWitnessUnguardedRefutation : UnguardedIndExtFregeProof guardWitnessDQBF where
  base := 2
  base_ge := by decide
  defs := guardWitnessDefs
  extValid := by decide
  steps := gwSteps
  valid := gwSteps_spec.1
  nonempty := gwSteps_spec.2.choose
  last_bot := gwSteps_spec.2.choose_spec

/-- **Mandatory Guard Theorem (`Chew–Peitl '25`):** `IndExtFregeProof` is sound on
`guardWitnessDQBF`, while omitting the `u = b` guard (`UnguardedIndExtFregeProof`) falsely
refutes the `decide`-verified true formula `guardWitnessDQBF`. -/
theorem chewPeitl_guard_necessity :
    DQBFTrue guardWitnessDQBF ∧
    (IndExtFregeProof guardWitnessDQBF → False) ∧
    Nonempty (UnguardedIndExtFregeProof guardWitnessDQBF) :=
  ⟨guardWitnessDQBF_true, fun π => indExtFrege_sound π guardWitnessDQBF_true,
    ⟨guardWitnessUnguardedRefutation⟩⟩

/-! ## Section 5: Exact `1×` Embedding (`QEF ≤_p IndExtFrege + ∀-red`) -/

/-- Lift unconditional `EF + ∀-red` extension definitions `defs : List PForm` into guarded-format
(`conds = []`) `IndExtDef`s. -/
def pefDefsToIndExt (defs : List PForm) : List IndExtDef :=
  defs.map fun body => { conds := [], body := body }

/-- Embed a `QEFStep` into an `IndExtStep`. -/
def qefStepToIndExt : QEFStep → IndExtStep
  | .prop s => .prop s
  | .univRed u b idx concl => .univRed u b idx concl

private theorem foldr_max_succ_le_of_all_imp (B : Nat) : ∀ xs : List Nat,
    (∀ v ∈ xs, v < B) → xs.foldr (fun v acc => max (v + 1) acc) 0 ≤ B
  | [], _ => Nat.zero_le B
  | v :: vs, h => Nat.max_le.mpr ⟨h v List.mem_cons_self,
      foldr_max_succ_le_of_all_imp B vs fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- Variable bound of `pcnfToDQBF Φ` never exceeds `pcnfVarBound Φ`. -/
theorem dqbfVarBound_pcnfToDQBF_le (Φ : PCNF) : dqbfVarBound (pcnfToDQBF Φ) ≤ pcnfVarBound Φ := by
  refine foldr_max_succ_le_of_all_imp _ _ fun v hv => lt_pcnfVarBound_of_mem_prefixVars ?_
  simp only [pcnfToDQBF, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hv
  rcases hv with (⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) | ⟨c, hc, l, hl, rfl⟩
  · exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · exact Φ.wf_matrix c hc l hl

private theorem indExtHyps_pefDefsToIndExt_imp (base : Nat) (defs : List PForm) :
    indExtHyps base (pefDefsToIndExt defs) = pefExtHyps base defs := by
  induction defs generalizing base with
  | nil => rfl
  | cons d rest ih =>
      simp only [pefDefsToIndExt, List.map_cons, indExtHyps, pefExtHyps, indExtAxiom, condsImp]
      exact congrArg (_ :: ·) (ih (base + 1))

private theorem indExtExtValid_pefDefsToIndExt_imp (Φ : PCNF) (base : Nat) (defs : List PForm)
    (hv : pefExtValid base defs) :
    indExtExtValid (pcnfToDQBF Φ) base (pefDefsToIndExt defs) = true := by
  induction defs generalizing base with
  | nil => rfl
  | cons d rest ih =>
      simp only [pefExtValid] at hv
      have hnn : nodupNatsBool [] = true := rfl
      simp only [pefDefsToIndExt, List.map_cons, indExtExtValid, decide_eq_true hv.1,
        List.all_nil, List.map_nil, hnn, Bool.true_and]
      exact ih (base + 1) hv.2

private theorem buildIndExtDeps_len_imp (Φ : DQBF) (base : Nat) :
    ∀ (ds : List IndExtDef) (acc : List (List Nat)),
      (buildIndExtDeps Φ base ds acc).length = acc.length + ds.length
  | [], _ => (Nat.add_zero _).symm
  | _ :: rest, acc => by
      simp only [buildIndExtDeps, buildIndExtDeps_len_imp Φ base rest, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem buildIndExtDeps_getD_prefix_imp (Φ : DQBF) (base : Nat) :
    ∀ (ds : List IndExtDef) (acc : List (List Nat)) (i : Nat),
      i < acc.length → (buildIndExtDeps Φ base ds acc).getD i [] = acc.getD i []
  | [], _, _, _ => rfl
  | _ :: rest, acc, i, hi => by
      dsimp only [buildIndExtDeps]
      rw [buildIndExtDeps_getD_prefix_imp Φ base rest _ i
        (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem pefExtValid_maxVarSucc_imp : ∀ (base : Nat) (defs : List PForm),
    pefExtValid base defs → ∀ (j : Nat) (hj : j < defs.length), (defs[j]'hj).maxVarSucc ≤ base + j
  | _, [], _, _, hj => by cases hj
  | _, _ :: _, ⟨hD, _⟩, 0, _ => by simpa using hD
  | base, _ :: rest, ⟨_, hrest⟩, j' + 1, hj => by
      have h := pefExtValid_maxVarSucc_imp (base + 1) rest hrest j' (Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, show base + 1 + j' = base + (j' + 1) by omega] using h

private theorem indExtDeps_pefDefs_step_mem_imp (Φ : PCNF) (base : Nat) (defs : List PForm)
    (hval : pefExtValid base defs) : ∀ (j : Nat) (hj : j < defs.length) (w : Nat),
      w ∈ indExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt defs) (base + j) →
      ∃ x, (defs[j]'hj).occursIn x = true ∧
        w ∈ indExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt defs) x := by
  suffices hgen : ∀ (ds : List PForm) (acc : List (List Nat)), pefExtValid (base + acc.length) ds →
      ∀ (k : Nat) (hk : k < ds.length) (w : Nat),
      w ∈ (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt ds) acc).getD (acc.length + k) [] →
        ∃ x, (ds[k]'hk).occursIn x = true ∧ w ∈ lookupIndExtDeps (pcnfToDQBF Φ) base
          (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt ds) acc) x by
    intro j hj w hw
    have hlt : ¬ (base + j < base) := by omega
    have hlen : (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt defs) []).length = defs.length := by
      simp [buildIndExtDeps_len_imp, pefDefsToIndExt]
    simp only [indExtDeps, lookupIndExtDeps, hlt, ↓reduceIte, Nat.add_sub_cancel_left, hlen, hj] at hw
    exact hgen defs [] (by simpa using hval) j hj w (by simpa using hw)
  intro ds; induction ds with
  | nil => intro _ _ _ hk; cases hk
  | cons D rest ih =>
      intro acc hv k hk w hw; obtain ⟨hD_max, hrest_v⟩ := hv
      let rawDeps := D.varsList.flatMap (lookupIndExtDeps (pcnfToDQBF Φ) base acc)
      let acc' := acc ++ [dedupNats (rawDeps.filter fun u =>
        !decide (u ∈ (([] : List (Nat × Bool)).map Prod.fst)))]
      have hacc' : acc'.length = acc.length + 1 := by simp [acc']
      have hstep_eq : buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt (D :: rest)) acc =
          buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt rest) acc' := rfl
      cases k with
      | zero =>
          change w ∈ (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt rest) acc').getD
            (acc.length + 0) [] at hw
          rw [Nat.add_zero, buildIndExtDeps_getD_prefix_imp (pcnfToDQBF Φ) base _ acc' acc.length
            (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hw
          rw [mem_dedupNats_imp, List.mem_filter] at hw
          obtain ⟨x, hx, hwx⟩ := List.mem_flatMap.mp hw.1
          have hx_occ := (PForm.mem_varsList_iff D x).mp hx
          have hx_lt := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hx_occ) hD_max
          refine ⟨x, hx_occ, ?_⟩; rw [hstep_eq]; dsimp only [lookupIndExtDeps] at hwx ⊢
          by_cases hxb : x < base
          · simpa only [hxb, ↓reduceIte] using hwx
          · have hxa : x - base < acc.length := by omega
            have hxa' : x - base <
                (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt rest) acc').length := by
              rw [buildIndExtDeps_len_imp, hacc']; omega
            simp only [hxb, ↓reduceIte, hxa, hxa'] at hwx ⊢
            rw [buildIndExtDeps_getD_prefix_imp (pcnfToDQBF Φ) base _ acc' (x - base) (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_append_left hxa, ← List.getD_eq_getElem?_getD]
            exact hwx
      | succ k' =>
          have hw' : w ∈ (buildIndExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt rest) acc').getD
              (acc'.length + k') [] := by
            rw [← hstep_eq, show acc'.length + k' = acc.length + (k' + 1) by omega]; exact hw
          rw [hstep_eq]
          exact ih acc' (by rw [hacc', ← Nat.add_assoc]; exact hrest_v) k' (Nat.lt_of_succ_lt_succ hk) w hw'

private theorem levelOf_mem_indExtDeps_pefDefs_imp (Φ : PCNF) {base : Nat} (defs : List PForm)
    (hval : pefExtValid base defs) : ∀ (v : Nat), v < base + defs.length →
    ∀ w ∈ indExtDeps (pcnfToDQBF Φ) base (pefDefsToIndExt defs) v,
      levelOf Φ.qprefix w + 1 ≤ extDepLevel Φ base defs v := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv_lt w hw
      by_cases hvb : v < base
      · rw [extDepLevel_lt_base Φ base defs hvb]
        by_cases hve : v ∈ (pcnfToDQBF Φ).existVars
        · have hw' : w ∈ (pcnfToDQBF Φ).depSet v := by
            simpa [indExtDeps, lookupIndExtDeps, hvb, hve] using hw
          simp only [pcnfToDQBF, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw'
          obtain ⟨⟨_, _⟩, ⟨_, _, hlt⟩, rfl⟩ := hw'; omega
        · have hw' : w ∈ ([v] : List Nat) := by simpa [indExtDeps, lookupIndExtDeps, hvb, hve] using hw
          exact (List.mem_singleton.mp hw') ▸ Nat.le_refl _
      · let j := v - base
        have hj : j < defs.length := by omega
        have hv_eq : v = base + j := by omega
        rw [hv_eq] at hw
        obtain ⟨x, hx_occ, hwx⟩ := indExtDeps_pefDefs_step_mem_imp Φ base defs hval j hj w hw
        have hx_lt : x < v := by
          have := PForm.lt_maxVarSucc_of_occursIn hx_occ
          have hdm := pefExtValid_maxVarSucc_imp base defs hval j hj; omega
        have hdep_le : extDepLevel Φ base defs x ≤ extDepLevel Φ base defs v := by
          rw [hv_eq, extDepLevel_ext_eq Φ base defs hval j hj]
          exact (pformDepLevel_le_iff (extDepLevel Φ base defs) _ (defs[j]'hj)).mp (Nat.le_refl _) x hx_occ
        exact Nat.le_trans (ih x hx_lt (by omega) w hwx) hdep_le

/-- Constructive `1×` translation `QEFProof Φ → IndExtFregeProof (pcnfToDQBF Φ)`. -/
def qefToIndExt {Φ : PCNF} (π : QEFProof Φ) : IndExtFregeProof (pcnfToDQBF Φ) where
  base := π.base
  base_ge := Nat.le_trans (dqbfVarBound_pcnfToDQBF_le Φ) π.base_ge
  defs := pefDefsToIndExt π.defs
  extValid := indExtExtValid_pefDefsToIndExt_imp Φ π.base π.defs π.extValid
  steps := π.steps.map qefStepToIndExt
  valid := by
    suffices h : ∀ (ss : List QEFStep) (prev : List PForm),
        (∀ φ ∈ prev, φ.maxVarSucc ≤ π.base + π.defs.length) → qefStepsValid Φ π.base π.defs prev ss = true →
        indExtStepsValid (pcnfToDQBF Φ) π.base (pefDefsToIndExt π.defs) prev
          (ss.map qefStepToIndExt) = true from h π.steps [] (fun _ hm => by cases hm) π.valid
    intro ss; induction ss with
    | nil => intro _ _ _; rfl
    | cons s rest ih =>
        intro prev hprev hv; simp only [qefStepsValid, Bool.and_eq_true] at hv
        have hsf : (qefStepToIndExt s).formula = s.formula := by cases s <;> rfl
        have hvs : (qefStepToIndExt s).isValid (pcnfToDQBF Φ) π.base (pefDefsToIndExt π.defs) prev =
            true ∧ s.formula.maxVarSucc ≤ π.base + π.defs.length := by
          cases s with
          | prop g =>
              have hsg := hv.1; simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsg
              refine ⟨?_, hsg.2⟩
              dsimp only [qefStepToIndExt, IndExtStep.isValid, indExtStepCheck]
              rw [indExtHyps_pefDefsToIndExt_imp]; simp only [pefDefsToIndExt, List.length_map]
              exact Bool.and_eq_true_iff.mpr ⟨hsg.1, decide_eq_true hsg.2⟩
          | univRed u b idx concl =>
              have hsu := hv.1; dsimp only [QEFStep.isValid] at hsu
              cases hget : prev[idx]? with
              | none => rw [hget] at hsu; cases hsu
              | some φ₀ =>
                  rw [hget] at hsu; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsu
                  obtain ⟨⟨hu, hall⟩, rfl⟩ := hsu
                  have hφ₀ : φ₀.maxVarSucc ≤ π.base + π.defs.length := hprev φ₀ (List.mem_of_getElem? hget)
                  have hu_mem : u ∈ (pcnfToDQBF Φ).univVars :=
                    List.mem_map.mpr ⟨(.univ, u), List.mem_filter.mpr ⟨mem_of_quantOf_eq_some_imp hu, rfl⟩, rfl⟩
                  have hall_ie : pformIndVarsAllowed (pcnfToDQBF Φ) π.base (pefDefsToIndExt π.defs) u φ₀ = true := by
                    refine (pformIndVarsAllowed_iff _ _ _ _ _).mpr fun v hv_occ => ?_
                    rcases (pformVarsAllowed_iff u (extDepLevel Φ π.base π.defs)
                      (levelOf Φ.qprefix u) φ₀).mp hall v hv_occ with rfl | hlt
                    · exact Or.inl rfl
                    · refine Or.inr fun hm => ?_
                      have hlev := levelOf_mem_indExtDeps_pefDefs_imp Φ π.defs π.extValid v
                        (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hφ₀) u hm
                      omega
                  refine ⟨?_, maxVarSucc_pformSubstBool_imp b hφ₀⟩
                  simp [qefStepToIndExt, IndExtStep.isValid, indExtStepCheck, hget, hu_mem, hall_ie]
        have hih := ih (prev ++ [s.formula]) (fun φ hφ => (List.mem_append.mp hφ).elim (hprev φ)
          (fun h2 => (List.mem_singleton.mp h2) ▸ hvs.2)) hv.2
        dsimp only [indExtStepsValid] at ih hih ⊢
        simp only [List.map_cons, indExtStepsCheck, Bool.and_eq_true, hsf]; exact ⟨hvs.1, hih⟩
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_bot := by
    have hl : (π.steps.map qefStepToIndExt).getLast (fun h => π.nonempty (List.map_eq_nil_iff.mp h)) =
        qefStepToIndExt (π.steps.getLast π.nonempty) := by simp
    rw [hl]
    have hs : (qefStepToIndExt (π.steps.getLast π.nonempty)).formula =
        (π.steps.getLast π.nonempty).formula := by cases π.steps.getLast π.nonempty <;> rfl
    exact hs.trans π.last_bot

/-- **Exact `1×` `p`-Simulation (`QEF ≤_p IndExtFrege + ∀-red`, `Chew–Peitl '25`):**
Every `EF + ∀-red` refutation `π : QEFProof Φ` embeds into `IndExtFrege + ∀-red` on
`pcnfToDQBF Φ` with identical symbol size (`π'.proofSize = π.proofSize`). -/
theorem qef_p_simulated_by_indExtFrege {Φ : PCNF} (π : QEFProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize = π.proofSize := by
  refine ⟨qefToIndExt π, ?_⟩
  simp only [IndExtFregeProof.proofSize, QEFProof.proofSize, qefToIndExt,
    indExtHyps_pefDefsToIndExt_imp, List.map_map]
  have hf : ((IndExtStep.formula ∘ qefStepToIndExt) : QEFStep → PForm) = QEFStep.formula := by
    funext s; cases s <;> rfl
  rw [hf]

end PNP.ImplicationFreeDependencySchemesCore

