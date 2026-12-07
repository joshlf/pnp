/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Structured Operational Semantics: Signatures, Transition System Specifications, and Bisimulation

This module establishes the syntactic and semantic foundation for a formalization of
Jan Friso Groote and Frits Vaandrager, *"Structured operational semantics and bisimulation as a
congruence"*, *Information and Computation* **100**(2):202–260 (October 1992),
`doi:10.1016/0890-5401(92)90013-6` (preliminary version ICALP 1989).

## Context and Prior Art

Structured Operational Semantics (SOS), introduced by Plotkin (1981), defines the operational
behavior of algebraic process calculi via inductive inference rules over term syntax. A central
meta-theoretic question is which syntactic rule formats guarantee that strong bisimilarity
(Park 1981; Milner 1980, 1989) is a congruence for every operator of the signature. Key rule
formats include De Simone (1985), GSOS (Bloom, Istrail, and Meyer 1988, 1995), Groote and
Vaandrager's `tyft`/`tyxt` format (1992), Groote's `ntyft`/`ntyxt` extension with negative
premises (1993), Fokkink's reduction of `tyft`/`tyxt` to tree rules (1994/1996), and the
comprehensive survey by Aceto, Fokkink, and Verhoef (2001). Related mechanizations of SOS
meta-theory and rule formats appear in prior Coq, Isabelle/HOL, and Lean developments.

## Contents

1. **Algebraic signatures (`Sig`), open terms (`Term`), and closed terms (`CTerm`).**
   First-order single-sorted signatures assigning each operator a finite arity, open terms
   `Term S V` with exact arity enforcement via `Fin (S.arity f) → Term S V`, closed terms
   `CTerm S := Term S Empty`, variable occurrences (`HasVar`, `vars`), and full parallel
   substitution algebra (`subst`, `eval`, `toTerm`).
2. **Transition System Specifications (`TSS`) and inductive proof trees (`TSSStep`).**
   Positive transition formulas `src —act→ dst`, finitary-premise inference rules (`Rule`),
   transition system specifications (`TSS`) with arbitrary rule predicates, the inductive
   least-fixpoint transition relation `TSSStep`, and its explicit derivation-height stratification
   `TSSStepN`.
3. **Strong bisimilarity (`Bisim`) and operator congruence (`IsCongruence`).**
   Coinductive strong bisimilarity defined as the union of all strong bisimulations
   (`IsBisimulation`), proved to be an equivalence relation and greatest fixpoint of the
   Park–Milner functional, together with the operator congruence property (`IsCongruence`) and
   its lifting to arbitrary open-term contexts.
-/

namespace PNP.GV92SOSSignatureRuleCore

/-! ## Section 1: Algebraic Signatures, Open Terms, and Closed Terms -/

/-- A single-sorted first-order algebraic signature assigning a finite arity to each operator. -/
structure Sig : Type 1 where
  -- Type of operator symbols in the signature.
  Op : Type
  -- Finite arity of each operator symbol.
  arity : Op → Nat

/-- Open terms over signature `S` with variables drawn from `V`. Arities are enforced intrinsically
via `Fin (S.arity f) → Term S V`. -/
inductive Term (S : Sig) (V : Type) : Type where
  -- A term variable.
  | var : V → Term S V
  -- Application of an operator `f` to `S.arity f` subterms.
  | app : (f : S.Op) → (Fin (S.arity f) → Term S V) → Term S V

/-- Closed (ground) terms over signature `S`, represented as terms with empty variable set. -/
abbrev CTerm (S : Sig) : Type := Term S Empty

namespace Term

/-- Custom induction principle for `Term S V` exposing the pointwise induction hypothesis over
operator arguments. -/
theorem ind {S : Sig} {V : Type} {P : Term S V → Prop}
    (hvar : ∀ v, P (.var v))
    (happ : ∀ (f : S.Op) (args : Fin (S.arity f) → Term S V),
      (∀ i, P (args i)) → P (.app f args)) :
    ∀ t, P t
  | .var v => hvar v
  | .app f args => happ f args (fun i => ind hvar happ (args i))

/-- Structural induction principle for closed terms `CTerm S` (no variable case). -/
theorem closed_ind {S : Sig} {P : CTerm S → Prop}
    (happ : ∀ (f : S.Op) (args : Fin (S.arity f) → CTerm S),
      (∀ i, P (args i)) → P (.app f args)) :
    ∀ p : CTerm S, P p
  | .var e => Empty.elim e
  | .app f args => happ f args (fun i => closed_ind happ (args i))

/-- Predicate stating that variable `v` occurs syntactically inside term `t`. -/
def HasVar {S : Sig} {V : Type} : Term S V → V → Prop
  | .var w, v => w = v
  | .app _ args, v => ∃ i, HasVar (args i) v

/-- Computable list of all variable occurrences in a term `t` (with possible duplicates). -/
def vars {S : Sig} {V : Type} : Term S V → List V
  | .var v => [v]
  | .app f args => (List.finRange (S.arity f)).flatMap (fun i => vars (args i))

/-- `v` appears in the executable variable list `t.vars` iff `t.HasVar v`. -/
theorem mem_vars_iff {S : Sig} {V : Type} (t : Term S V) (v : V) :
    v ∈ t.vars ↔ t.HasVar v := by
  induction t using Term.ind with
  | hvar w =>
    simp [vars, HasVar, eq_comm]
  | happ f args ih =>
    simp only [vars, HasVar, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, (ih i).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, List.mem_finRange i, (ih i).mpr hi⟩

/-- Variable occurrence is decidable whenever variable equality is decidable. -/
instance instDecidableHasVar {S : Sig} {V : Type} [DecidableEq V] (t : Term S V) (v : V) :
    Decidable (t.HasVar v) :=
  decidable_of_iff (v ∈ t.vars) (mem_vars_iff t v)

/-- Parallel substitution of terms `σ : V → Term S W` into an open term `t : Term S V`. -/
def subst {S : Sig} {V W : Type} (σ : V → Term S W) : Term S V → Term S W
  | .var v => σ v
  | .app f args => .app f (fun i => subst σ (args i))

/-- Closed evaluation (ground instantiation) of an open term `t : Term S V` under a closed
substitution `σ : V → CTerm S`. -/
abbrev eval {S : Sig} {V : Type} (σ : V → CTerm S) (t : Term S V) : CTerm S :=
  t.subst σ

/-- Renaming variables of a term along `ρ : V → W`. -/
def rename {S : Sig} {V W : Type} (ρ : V → W) (t : Term S V) : Term S W :=
  t.subst (fun v => .var (ρ v))

/-- Canonical embedding of a closed term `p : CTerm S` into open terms `Term S V`. -/
def ofClosed {S : Sig} {V : Type} (p : CTerm S) : Term S V :=
  p.subst Empty.elim

/-- Evaluating a variable returns its image under `σ`. -/
@[simp] theorem subst_var {S : Sig} {V W : Type} (σ : V → Term S W) (v : V) :
    (Term.var v : Term S V).subst σ = σ v := rfl

/-- Substitution distributes over operator application. -/
@[simp] theorem subst_app {S : Sig} {V W : Type} (σ : V → Term S W)
    (f : S.Op) (args : Fin (S.arity f) → Term S V) :
    (Term.app f args).subst σ = .app f (fun i => (args i).subst σ) := rfl

/-- Substituting the identity variable map leaves every term unchanged. -/
@[simp] theorem subst_id {S : Sig} {V : Type} (t : Term S V) :
    t.subst Term.var = t := by
  induction t using Term.ind with
  | hvar _ => rfl
  | happ f args ih =>
    simp only [subst_app]
    exact congrArg (Term.app f) (funext ih)

/-- Composition law for parallel term substitutions. -/
theorem subst_comp {S : Sig} {U V W : Type}
    (τ : V → Term S W) (σ : U → Term S V) (t : Term S U) :
    (t.subst σ).subst τ = t.subst (fun u => (σ u).subst τ) := by
  induction t using Term.ind with
  | hvar _ => rfl
  | happ f args ih =>
    simp only [subst_app]
    exact congrArg (Term.app f) (funext ih)

/-- Specialization of `subst_comp` to ground evaluation `eval`. -/
theorem eval_subst {S : Sig} {U V : Type}
    (τ : V → CTerm S) (σ : U → Term S V) (t : Term S U) :
    (t.subst σ).eval τ = t.eval (fun u => (σ u).eval τ) :=
  subst_comp τ σ t

/-- Ground evaluation depends only on the values of `σ` at variables occurring in `t`. -/
theorem subst_congr {S : Sig} {V W : Type} {σ₁ σ₂ : V → Term S W} {t : Term S V}
    (h : ∀ v, t.HasVar v → σ₁ v = σ₂ v) :
    t.subst σ₁ = t.subst σ₂ := by
  induction t using Term.ind with
  | hvar v => exact h v rfl
  | happ f args ih =>
    simp only [subst_app]
    exact congrArg (Term.app f) (funext fun i => ih i (fun v hv => h v ⟨i, hv⟩))

/-- Evaluating an embedded closed term `ofClosed p` under any substitution recovers `p`. -/
@[simp] theorem subst_ofClosed {S : Sig} {V W : Type} (σ : V → Term S W) (p : CTerm S) :
    (ofClosed p : Term S V).subst σ = ofClosed p := by
  rw [ofClosed, subst_comp]
  apply subst_congr
  intro e
  exact Empty.elim e

/-- Ground evaluation of `ofClosed p` under any closed substitution returns `p`. -/
@[simp] theorem eval_ofClosed {S : Sig} {V : Type} (σ : V → CTerm S) (p : CTerm S) :
    (ofClosed p : Term S V).eval σ = p := by
  induction p using Term.closed_ind with
  | happ f args ih =>
    simp only [ofClosed, subst_app]
    exact congrArg (Term.app f) (funext ih)

/-- Exact characterization of variable occurrence after substitution. -/
theorem hasVar_subst {S : Sig} {V W : Type} (σ : V → Term S W) (t : Term S V) (w : W) :
    (t.subst σ).HasVar w ↔ ∃ v, t.HasVar v ∧ (σ v).HasVar w := by
  induction t using Term.ind with
  | hvar v =>
    simp only [subst_var, HasVar]
    exact ⟨fun hw => ⟨v, rfl, hw⟩, fun ⟨_, hveq, hw⟩ => hveq ▸ hw⟩
  | happ f args ih =>
    simp only [subst_app, HasVar]
    constructor
    · rintro ⟨i, hi⟩
      rcases (ih i).mp hi with ⟨v, hv, hw⟩
      exact ⟨v, ⟨i, hv⟩, hw⟩
    · rintro ⟨v, ⟨i, hv⟩, hw⟩
      exact ⟨i, (ih i).mpr ⟨v, hv, hw⟩⟩

/-- Exact characterization of variable occurrence after renaming. -/
theorem hasVar_rename {S : Sig} {V W : Type} (ρ : V → W) (t : Term S V) (w : W) :
    (t.rename ρ).HasVar w ↔ ∃ v, t.HasVar v ∧ ρ v = w := by
  simp only [rename, hasVar_subst, HasVar]

/-- Nullary operator helper constructing a constant term from an operator of arity `0`. -/
def const {S : Sig} {V : Type} (c : S.Op) (hc : S.arity c = 0) : Term S V :=
  .app c (fun i => Fin.elim0 (hc ▸ i))

/-- Unary operator helper constructing `f(t)` from an operator of arity `1`. -/
def unary {S : Sig} {V : Type} (f : S.Op) (_hf : S.arity f = 1) (t : Term S V) : Term S V :=
  .app f (fun _ => t)

/-- Binary operator helper constructing `f(t₁, t₂)` from an operator of arity `2`. -/
def binary {S : Sig} {V : Type} (f : S.Op) (_hf : S.arity f = 2)
    (t₁ t₂ : Term S V) : Term S V :=
  .app f (fun i => if i.val = 0 then t₁ else t₂)

/-- Structural size (number of term nodes) of a term, useful for structural termination arguments. -/
def size {S : Sig} {V : Type} : Term S V → Nat
  | .var _ => 1
  | .app f args => 1 + ((List.finRange (S.arity f)).map (fun i => size (args i))).sum

end Term

/-! ## Section 2: Transition System Specifications (`TSS`) and Proof-Tree Semantics -/

/-- A positive transition formula `src —act→ dst` over open terms `Term S V` and actions `Act`. -/
structure TransFormula (S : Sig) (Act V : Type) : Type where
  -- Source term of the transition.
  src : Term S V
  -- Action label of the transition.
  act : Act
  -- Target term of the transition.
  dst : Term S V

/-- A positive SOS inference rule with a finite list of premises and one conclusion. -/
structure Rule (S : Sig) (Act V : Type) : Type where
  -- List of positive transition premises required to fire the rule.
  premises : List (TransFormula S Act V)
  -- Transition formula deduced by the rule.
  conclusion : TransFormula S Act V

/-- A Transition System Specification (TSS) over signature `S`, action labels `Act`, and rule
variables `V`, given by a predicate identifying its inference rules. Using a predicate `Rule → Prop`
permits infinitely many rules (such as action-indexed schemas) without finiteness restrictions on
`S.Op` or `Act`. -/
structure TSS (S : Sig) (Act V : Type) : Type 1 where
  -- Membership predicate for the inference rules of the specification.
  rules : Rule S Act V → Prop

/-- Inductive proof-tree / least-fixpoint transition relation `TSSStep T p a q` (`p —a→ q`)
provable from the rules of `T` on closed terms `CTerm S`. -/
inductive TSSStep {S : Sig} {Act V : Type} (T : TSS S Act V) :
    CTerm S → Act → CTerm S → Prop where
  -- Rule application: instantiate a rule `r` of `T` by a closed substitution `σ` whose premises
  -- are all derivable in `T`.
  | rule (r : Rule S Act V) (hr : T.rules r) (σ : V → CTerm S)
      (hprem : ∀ f ∈ r.premises, TSSStep T (f.src.eval σ) f.act (f.dst.eval σ)) :
      TSSStep T (r.conclusion.src.eval σ) r.conclusion.act (r.conclusion.dst.eval σ)

/-- Explicit derivation-height stratification of `TSSStep`: `TSSStepN T n p a q` holds iff
`p —a→ q` has a proof tree of height at most `n` (with axioms at height `≥ 1`). -/
inductive TSSStepN {S : Sig} {Act V : Type} (T : TSS S Act V) :
    Nat → CTerm S → Act → CTerm S → Prop where
  -- Height-bounded rule application from premises of strictly smaller height `n`.
  | step {n : Nat} (r : Rule S Act V) (hr : T.rules r) (σ : V → CTerm S)
      (hprem : ∀ f ∈ r.premises, TSSStepN T n (f.src.eval σ) f.act (f.dst.eval σ)) :
      TSSStepN T (n + 1) (r.conclusion.src.eval σ) r.conclusion.act (r.conclusion.dst.eval σ)

/-- Monotonicity of height-bounded derivations in the height bound `n`. -/
theorem TSSStepN.mono {S : Sig} {Act V : Type} {T : TSS S Act V}
    {m n : Nat} (hmn : m ≤ n) {p : CTerm S} {a : Act} {q : CTerm S}
    (h : TSSStepN T m p a q) : TSSStepN T n p a q := by
  induction h generalizing n with
  | @step k r hr σ hprem ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero k hmn)
    | succ n' =>
      exact TSSStepN.step r hr σ (fun f hf => ih f hf (Nat.le_of_succ_le_succ hmn))

/-- Every height-bounded derivation yields a `TSSStep` derivation. -/
theorem TSSStepN.toStep {S : Sig} {Act V : Type} {T : TSS S Act V}
    {n : Nat} {p : CTerm S} {a : Act} {q : CTerm S}
    (h : TSSStepN T n p a q) : TSSStep T p a q := by
  induction h with
  | step r hr σ _ ih =>
    exact TSSStep.rule r hr σ ih

/-- Finite-list maximum helper used to extract a uniform height bound for all premises of a rule. -/
private theorem exists_uniform_height {α : Type} {P : Nat → α → Prop}
    (hmono : ∀ {m n x}, m ≤ n → P m x → P n x) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ n, P n x) → ∃ N, ∀ x ∈ xs, P N x
  | [], _ => ⟨0, fun _ hx => nomatch hx⟩
  | x :: xs, hall => by
    rcases hall x (List.mem_cons_self ..) with ⟨n₁, hn₁⟩
    rcases exists_uniform_height (P := P) hmono xs (fun y hy => hall y (List.mem_cons_of_mem _ hy)) with
      ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hmono (Nat.le_max_left n₁ n₂) hn₁
    · exact hmono (Nat.le_max_right n₁ n₂) (hn₂ y hmem)

/-- Every `TSSStep` derivation admits a finite derivation height `n`. -/
theorem TSSStep.exists_height {S : Sig} {Act V : Type} {T : TSS S Act V}
    {p : CTerm S} {a : Act} {q : CTerm S} (h : TSSStep T p a q) :
    ∃ n, TSSStepN T n p a q := by
  induction h with
  | rule r hr σ _ ih =>
    rcases exists_uniform_height (fun hle hd => hd.mono hle) r.premises ih with ⟨N, hN⟩
    exact ⟨N + 1, TSSStepN.step r hr σ hN⟩

/-- Least-fixpoint equivalence: `TSSStep T` is the union over all finite proof-tree heights of
`TSSStepN T n`. -/
theorem tssStep_iff_exists_height {S : Sig} {Act V : Type} (T : TSS S Act V)
    (p : CTerm S) (a : Act) (q : CTerm S) :
    TSSStep T p a q ↔ ∃ n, TSSStepN T n p a q :=
  ⟨TSSStep.exists_height, fun ⟨_, h⟩ => h.toStep⟩

/-- Monotonicity of `TSSStep` under rule inclusion. -/
theorem TSSStep.mono_rules {S : Sig} {Act V : Type} {T₁ T₂ : TSS S Act V}
    (hsub : ∀ r, T₁.rules r → T₂.rules r) {p : CTerm S} {a : Act} {q : CTerm S}
    (h : TSSStep T₁ p a q) : TSSStep T₂ p a q := by
  induction h with
  | rule r hr σ _ ih =>
    exact TSSStep.rule r (hsub r hr) σ ih

/-- Two TSSs with the same rule set induce the exact same transition relation. -/
theorem tssStep_iff_of_rules_iff {S : Sig} {Act V : Type} {T₁ T₂ : TSS S Act V}
    (hiff : ∀ r, T₁.rules r ↔ T₂.rules r) (p : CTerm S) (a : Act) (q : CTerm S) :
    TSSStep T₁ p a q ↔ TSSStep T₂ p a q :=
  ⟨TSSStep.mono_rules (fun r hr => (hiff r).mp hr),
    TSSStep.mono_rules (fun r hr => (hiff r).mpr hr)⟩

/-- Semantic equivalence of two TSSs (possibly over different rule variable types `V₁`, `V₂`):
they derive the exact same labeled transitions on closed terms `CTerm S`. -/
def TSSEquiv {S : Sig} {Act V₁ V₂ : Type} (T₁ : TSS S Act V₁) (T₂ : TSS S Act V₂) : Prop :=
  ∀ (p : CTerm S) (a : Act) (q : CTerm S), TSSStep T₁ p a q ↔ TSSStep T₂ p a q

/-! ## Section 3: Strong Bisimilarity and the Congruence Property -/

/-- A binary relation `R` on closed terms `CTerm S` is a strong bisimulation for `T` iff every
transition from `p` can be matched by `q` and vice versa, preserving `R`. -/
structure IsBisimulation {S : Sig} {Act V : Type} (T : TSS S Act V)
    (R : CTerm S → CTerm S → Prop) : Prop where
  -- Forward transfer property (`p —a→ p'` matched by `q —a→ q'` with `R p' q'`).
  forth : ∀ {p q a p'}, R p q → TSSStep T p a p' → ∃ q', TSSStep T q a q' ∧ R p' q'
  -- Backward transfer property (`q —a→ q'` matched by `p —a→ p'` with `R p' q'`).
  back : ∀ {p q a q'}, R p q → TSSStep T q a q' → ∃ p', TSSStep T p a p' ∧ R p' q'

/-- Strong bisimilarity on closed terms of a TSS `T`: the largest strong bisimulation, defined
coinductively as the union of all strong bisimulations. -/
def Bisim {S : Sig} {Act V : Type} (T : TSS S Act V) (p q : CTerm S) : Prop :=
  ∃ R : CTerm S → CTerm S → Prop, IsBisimulation T R ∧ R p q

/-- Any symmetric relation satisfying the forward transfer property is a strong bisimulation. -/
theorem isBisimulation_of_symm {S : Sig} {Act V : Type} {T : TSS S Act V}
    {R : CTerm S → CTerm S → Prop}
    (hsymm : ∀ {p q}, R p q → R q p)
    (hforth : ∀ {p q a p'}, R p q → TSSStep T p a p' → ∃ q', TSSStep T q a q' ∧ R p' q') :
    IsBisimulation T R where
  forth := hforth
  back := fun hpq hstep => by
    rcases hforth (hsymm hpq) hstep with ⟨p', hstep', hqp'⟩
    exact ⟨p', hstep', hsymm hqp'⟩

/-- Coinduction principle: every strong bisimulation is contained in `Bisim T`. -/
theorem bisim_of_isBisimulation {S : Sig} {Act V : Type} {T : TSS S Act V}
    {R : CTerm S → CTerm S → Prop} (hR : IsBisimulation T R) {p q : CTerm S}
    (hpq : R p q) : Bisim T p q :=
  ⟨R, hR, hpq⟩

/-- Strong bisimilarity is reflexive. -/
theorem Bisim.refl {S : Sig} {Act V : Type} {T : TSS S Act V} (p : CTerm S) :
    Bisim T p p :=
  ⟨Eq, ⟨fun h hstep => h ▸ ⟨_, hstep, rfl⟩, fun h hstep => h ▸ ⟨_, hstep, rfl⟩⟩, rfl⟩

/-- Strong bisimilarity is symmetric. -/
theorem Bisim.symm {S : Sig} {Act V : Type} {T : TSS S Act V} {p q : CTerm S}
    (h : Bisim T p q) : Bisim T q p := by
  rcases h with ⟨R, hR, hpq⟩
  refine ⟨fun x y => R y x, ⟨fun hxy hstep => ?_, fun hxy hstep => ?_⟩, hpq⟩
  · exact hR.back hxy hstep
  · exact hR.forth hxy hstep

/-- Strong bisimilarity is transitive. -/
theorem Bisim.trans {S : Sig} {Act V : Type} {T : TSS S Act V} {p q r : CTerm S}
    (hpq : Bisim T p q) (hqr : Bisim T q r) : Bisim T p r := by
  rcases hpq with ⟨R₁, hR₁, h1⟩
  rcases hqr with ⟨R₂, hR₂, h2⟩
  refine ⟨fun x z => ∃ y, R₁ x y ∧ R₂ y z, ⟨?_, ?_⟩, ⟨q, h1, h2⟩⟩
  · rintro x z a x' ⟨y, hxy, hyz⟩ hstep
    rcases hR₁.forth hxy hstep with ⟨y', hy', h1'⟩
    rcases hR₂.forth hyz hy' with ⟨z', hz', h2'⟩
    exact ⟨z', hz', ⟨y', h1', h2'⟩⟩
  · rintro x z a z' ⟨y, hxy, hyz⟩ hstep
    rcases hR₂.back hyz hstep with ⟨y', hy', h2'⟩
    rcases hR₁.back hxy hy' with ⟨x', hx', h1'⟩
    exact ⟨x', hx', ⟨y', h1', h2'⟩⟩

/-- Strong bisimilarity `Bisim T` is an equivalence relation on closed terms `CTerm S`. -/
theorem bisim_equivalence {S : Sig} {Act V : Type} (T : TSS S Act V) :
    Equivalence (Bisim T) where
  refl := Bisim.refl
  symm := Bisim.symm
  trans := Bisim.trans

/-- `Bisim T` is itself a strong bisimulation (hence the greatest strong bisimulation). -/
theorem isBisimulation_bisim {S : Sig} {Act V : Type} (T : TSS S Act V) :
    IsBisimulation T (Bisim T) where
  forth := by
    rintro p q a p' ⟨R, hR, hpq⟩ hstep
    rcases hR.forth hpq hstep with ⟨q', hq', hpq'⟩
    exact ⟨q', hq', ⟨R, hR, hpq'⟩⟩
  back := by
    rintro p q a q' ⟨R, hR, hpq⟩ hstep
    rcases hR.back hpq hstep with ⟨p', hp', hpq'⟩
    exact ⟨p', hp', ⟨R, hR, hpq'⟩⟩

/-- Fixed-point unfolding of strong bisimilarity (Park–Milner characterization). -/
theorem bisim_iff_transfer {S : Sig} {Act V : Type} (T : TSS S Act V) (p q : CTerm S) :
    Bisim T p q ↔
      (∀ a p', TSSStep T p a p' → ∃ q', TSSStep T q a q' ∧ Bisim T p' q') ∧
      (∀ a q', TSSStep T q a q' → ∃ p', TSSStep T p a p' ∧ Bisim T p' q') := by
  constructor
  · intro hpq
    exact ⟨fun _ _ h => (isBisimulation_bisim T).forth hpq h,
      fun _ _ h => (isBisimulation_bisim T).back hpq h⟩
  · rintro ⟨hforth, hback⟩
    refine ⟨fun x y => Bisim T x y ∨ (x = p ∧ y = q), ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro x y a x' (hxy | ⟨rfl, rfl⟩) hstep
      · rcases (isBisimulation_bisim T).forth hxy hstep with ⟨y', hy', h'⟩
        exact ⟨y', hy', Or.inl h'⟩
      · rcases hforth a x' hstep with ⟨y', hy', h'⟩
        exact ⟨y', hy', Or.inl h'⟩
    · rintro x y a y' (hxy | ⟨rfl, rfl⟩) hstep
      · rcases (isBisimulation_bisim T).back hxy hstep with ⟨x', hx', h'⟩
        exact ⟨x', hx', Or.inl h'⟩
      · rcases hback a y' hstep with ⟨x', hx', h'⟩
        exact ⟨x', hx', Or.inl h'⟩

/-- Semantically equivalent TSSs (even over different rule variable types) induce the exact same
strong bisimilarity relation. -/
theorem bisim_iff_of_tssEquiv {S : Sig} {Act V₁ V₂ : Type}
    {T₁ : TSS S Act V₁} {T₂ : TSS S Act V₂} (heq : TSSEquiv T₁ T₂)
    (p q : CTerm S) : Bisim T₁ p q ↔ Bisim T₂ p q := by
  constructor
  · rintro ⟨R, hR, hpq⟩
    refine ⟨R, ⟨?_, ?_⟩, hpq⟩
    · intro x y a x' hxy hstep
      rcases hR.forth hxy ((heq x a x').mpr hstep) with ⟨y', hy', h'⟩
      exact ⟨y', (heq y a y').mp hy', h'⟩
    · intro x y a y' hxy hstep
      rcases hR.back hxy ((heq y a y').mpr hstep) with ⟨x', hx', h'⟩
      exact ⟨x', (heq x a x').mp hx', h'⟩
  · rintro ⟨R, hR, hpq⟩
    refine ⟨R, ⟨?_, ?_⟩, hpq⟩
    · intro x y a x' hxy hstep
      rcases hR.forth hxy ((heq x a x').mp hstep) with ⟨y', hy', h'⟩
      exact ⟨y', (heq y a y').mpr hy', h'⟩
    · intro x y a y' hxy hstep
      rcases hR.back hxy ((heq y a y').mp hstep) with ⟨x', hx', h'⟩
      exact ⟨x', (heq x a x').mpr hx', h'⟩

/-- The Congruence Property for a Transition System Specification `T`: strong bisimilarity is
preserved by every operator `f` of the signature `S`. -/
def IsCongruence {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  ∀ (f : S.Op) (ps qs : Fin (S.arity f) → CTerm S),
    (∀ i, Bisim T (ps i) (qs i)) → Bisim T (.app f ps) (.app f qs)

/-- Semantically equivalent TSSs satisfy `IsCongruence` iff one another does. -/
theorem isCongruence_iff_of_tssEquiv {S : Sig} {Act V₁ V₂ : Type}
    {T₁ : TSS S Act V₁} {T₂ : TSS S Act V₂} (heq : TSSEquiv T₁ T₂) :
    IsCongruence T₁ ↔ IsCongruence T₂ := by
  constructor
  · intro hc f ps qs hargs
    exact (bisim_iff_of_tssEquiv heq _ _).mp
      (hc f ps qs (fun i => (bisim_iff_of_tssEquiv heq _ _).mpr (hargs i)))
  · intro hc f ps qs hargs
    exact (bisim_iff_of_tssEquiv heq _ _).mpr
      (hc f ps qs (fun i => (bisim_iff_of_tssEquiv heq _ _).mp (hargs i)))

/-- Open-term context congruence: if `IsCongruence T`, then substituting pointwise bisimilar
closed terms into any open term context `t` yields bisimilar closed terms. -/
theorem IsCongruence.eval_bisim {S : Sig} {Act V W : Type} {T : TSS S Act V}
    (hc : IsCongruence T) (t : Term S W) {σ₁ σ₂ : W → CTerm S}
    (hσ : ∀ w, t.HasVar w → Bisim T (σ₁ w) (σ₂ w)) :
    Bisim T (t.eval σ₁) (t.eval σ₂) := by
  induction t using Term.ind with
  | hvar w => exact hσ w rfl
  | happ f args ih =>
    exact hc f _ _ (fun i => ih i (fun w hw => hσ w ⟨i, hw⟩))

end PNP.GV92SOSSignatureRuleCore
