/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Reingold–Trevisan–Vadhan (2004) Black-Box Reduction Taxonomy and Impagliazzo's Five Worlds

This module formalizes the black-box reduction hierarchy of Omer Reingold, Luca Trevisan, and
Salil Vadhan (*"Notions of Reducibility between Cryptographic Primitives"*, TCC 2004,
`doi:10.1007/978-3-540-24638-1_1`) together with its structural contrast against Russell
Impagliazzo's Five Worlds (*"A personal view of average-case complexity"*, SCT 1995,
`doi:10.1109/SCT.1995.514853`):

1. **Adaptive Oracle Query Trees (`OracleQueryTree`, `BoundedTree`):**
   Exact finite-depth decision trees modeling oracle-aided implementations and adversaries, with
   query traces (`trace`), query-budgeted composition (`compose`, `trace_compose_length_le`),
   and extensional trace congruence (`eval_congr_on_trace`).
2. **RTV04 Reduction Hierarchy (`IsFBB`, `IsSBB`, `IsWBB`, `IsBaseSBB`, `IsRelativizing`):**
   - Fully black-box (`IsFBB`), relativizing semi-black-box (`IsSBB`), base-world
     non-relativizing semi-black-box (`IsBaseSBB`), weakly black-box (`IsWBB`), and
     relativizing (`IsRelativizing`) reductions.
   - Proves the exact implication chain `IsFBB → IsSBB → IsWBB`, `IsFBB → IsRelativizing`,
     `IsSBB → IsRelativizing`, and `IsSBB → IsBaseSBB`.
   - Proves the oracle-separation equivalence:
     `¬ IsRelativizing P Q ↔ ∃ O, ExistsSecure P O ∧ ¬ ExistsSecure Q O`,
     so any oracle separation refutes `IsFBB`, `IsSBB`, and `IsWBB`.
3. **Strictness & Non-Relativizing `SBB` Contrast:**
   Explicit constructive witnesses over polynomial-query schedules (`IsPolySchedule`) proving
   `IsSBB ⊈ IsFBB`, `IsWBB ⊈ IsSBB`, and `IsBaseSBB ⊈ IsRelativizing`.
4. **Impagliazzo (1995) Five Worlds Contrast:**
   Abstract Five Worlds partition (`Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`,
   `Cryptomania`) and its relativized `Minicrypt` instantiation under black-box separations.
-/

set_option autoImplicit false

namespace PNP.RTV04

/-! ## Section 1: Adaptive Oracle Query Trees and Bounded Composition -/

/-- An adaptive oracle query tree over query type `Q`, answer type `A`, and output `Out`. -/
inductive OracleQueryTree (Q A Out : Type) : Type where
  -- Leaf returning a final output without further queries.
  | ret (out : Out) : OracleQueryTree Q A Out
  -- Branch querying `q : Q` and continuing via `next (O q)`.
  | query (q : Q) (next : A → OracleQueryTree Q A Out) : OracleQueryTree Q A Out

namespace OracleQueryTree

/-- Evaluate an `OracleQueryTree` against an oracle `O : Q → A`. -/
def eval {Q A Out : Type} (O : Q → A) : OracleQueryTree Q A Out → Out
  | .ret out => out
  | .query q next => (next (O q)).eval O

/-- List of oracle queries issued along the execution path on oracle `O`. -/
def trace {Q A Out : Type} (O : Q → A) : OracleQueryTree Q A Out → List Q
  | .ret _ => []
  | .query q next => q :: (next (O q)).trace O

/-- Map a post-processing function over leaf outputs of an `OracleQueryTree`. -/
def mapOut {Q A Out₁ Out₂ : Type} (f : Out₁ → Out₂) :
    OracleQueryTree Q A Out₁ → OracleQueryTree Q A Out₂
  | .ret out => .ret (f out)
  | .query q next => .query q fun a => (next a).mapOut f

/-- Mapping the leaf output commutes with `eval`. -/
theorem eval_mapOut {Q A Out₁ Out₂ : Type} (f : Out₁ → Out₂) (O : Q → A)
    (t : OracleQueryTree Q A Out₁) : (t.mapOut f).eval O = f (t.eval O) := by
  induction t with
  | ret out => rfl
  | query q next ih => simp [mapOut, eval, ih]

/-- Mapping the leaf output preserves the query trace. -/
theorem trace_mapOut {Q A Out₁ Out₂ : Type} (f : Out₁ → Out₂) (O : Q → A)
    (t : OracleQueryTree Q A Out₁) : (t.mapOut f).trace O = t.trace O := by
  induction t with
  | ret out => rfl
  | query q next ih => simp [mapOut, trace, ih]

/-- Two oracles agreeing on every query in `t.trace O₁` produce identical outputs and traces. -/
theorem eval_congr_on_trace {Q A Out : Type} (t : OracleQueryTree Q A Out)
    (O₁ O₂ : Q → A) (h : ∀ q ∈ t.trace O₁, O₁ q = O₂ q) :
    t.eval O₁ = t.eval O₂ ∧ t.trace O₁ = t.trace O₂ := by
  induction t with
  | ret out => exact ⟨rfl, rfl⟩
  | query q next ih =>
      have hq : O₁ q = O₂ q := h q (by simp [trace])
      have hrest : ∀ q' ∈ (next (O₁ q)).trace O₁, O₁ q' = O₂ q' :=
        fun q' hmem => h q' (by simp [trace, hmem])
      obtain ⟨hev, htr⟩ := ih (O₁ q) hrest
      exact ⟨by simp only [eval, ← hq, hev], by simp only [trace, ← hq, htr]⟩

/-- Helper splicing an inner oracle-answer tree `t₁` into continuation `next`. -/
def bindInner {Q₁ A₁ A₂ Out : Type}
    (next : A₂ → OracleQueryTree Q₁ A₁ Out) :
    OracleQueryTree Q₁ A₁ A₂ → OracleQueryTree Q₁ A₁ Out
  | .ret a₂ => next a₂
  | .query q₁ k => .query q₁ fun a₁ => bindInner next (k a₁)

/-- Compose an outer tree querying `Q₂ → A₂` with an inner oracle implementation
`inner : Q₂ → OracleQueryTree Q₁ A₁ A₂` over base oracle `Q₁ → A₁`. -/
def compose {Q₁ A₁ Q₂ A₂ Out : Type}
    (outer : OracleQueryTree Q₂ A₂ Out)
    (inner : Q₂ → OracleQueryTree Q₁ A₁ A₂) :
    OracleQueryTree Q₁ A₁ Out :=
  match outer with
  | .ret out => .ret out
  | .query q₂ next => bindInner (fun a₂ => (next a₂).compose inner) (inner q₂)

/-- Evaluating `bindInner next t₁` equals evaluating `next` at `t₁.eval O₁`. -/
theorem eval_bindInner {Q₁ A₁ A₂ Out : Type}
    (next : A₂ → OracleQueryTree Q₁ A₁ Out)
    (t₁ : OracleQueryTree Q₁ A₁ A₂) (O₁ : Q₁ → A₁) :
    (bindInner next t₁).eval O₁ = (next (t₁.eval O₁)).eval O₁ := by
  induction t₁ with
  | ret a₂ => rfl
  | query q₁ k ih => exact ih (O₁ q₁)

/-- Trace of `bindInner next t₁` is the concatenation of `t₁`'s trace and `next`'s trace. -/
theorem trace_bindInner {Q₁ A₁ A₂ Out : Type}
    (next : A₂ → OracleQueryTree Q₁ A₁ Out)
    (t₁ : OracleQueryTree Q₁ A₁ A₂) (O₁ : Q₁ → A₁) :
    (bindInner next t₁).trace O₁ = t₁.trace O₁ ++ (next (t₁.eval O₁)).trace O₁ := by
  induction t₁ with
  | ret a₂ => rfl
  | query q₁ k ih =>
      simp only [bindInner, trace, eval, List.cons_append]
      rw [ih (O₁ q₁)]

/-- `eval` of `compose outer inner` equals evaluating `outer` against `(fun q => (inner q).eval O₁)`. -/
theorem eval_compose {Q₁ A₁ Q₂ A₂ Out : Type}
    (outer : OracleQueryTree Q₂ A₂ Out)
    (inner : Q₂ → OracleQueryTree Q₁ A₁ A₂) (O₁ : Q₁ → A₁) :
    (outer.compose inner).eval O₁ = outer.eval (fun q => (inner q).eval O₁) := by
  induction outer with
  | ret out => rfl
  | query q₂ next ih =>
      simp only [compose, eval_bindInner, eval]
      exact ih ((inner q₂).eval O₁)

/-- Query count of `compose outer inner` is bounded by `(outer.trace _).length * b₁`
when every `inner q` issues at most `b₁` queries on `O₁`. -/
theorem trace_compose_length_le {Q₁ A₁ Q₂ A₂ Out : Type}
    (outer : OracleQueryTree Q₂ A₂ Out)
    (inner : Q₂ → OracleQueryTree Q₁ A₁ A₂) (O₁ : Q₁ → A₁)
    (b₁ : Nat) (hinner : ∀ q₂ : Q₂, ((inner q₂).trace O₁).length ≤ b₁) :
    ((outer.compose inner).trace O₁).length ≤
      (outer.trace (fun q => (inner q).eval O₁)).length * b₁ := by
  induction outer with
  | ret out => simp [compose, trace]
  | query q₂ next ih =>
      simp only [compose, trace_bindInner, List.length_append, trace, List.length_cons]
      have h1 : ((inner q₂).trace O₁).length ≤ b₁ := hinner q₂
      have h2 := ih ((inner q₂).eval O₁)
      have hmul : (((next ((inner q₂).eval O₁)).trace (fun q => (inner q).eval O₁)).length + 1) * b₁ =
          ((next ((inner q₂).eval O₁)).trace (fun q => (inner q).eval O₁)).length * b₁ + b₁ :=
        Nat.succ_mul _ b₁
      omega

end OracleQueryTree

/-- An oracle query tree together with an explicit worst-case query budget `bound`. -/
structure BoundedTree (Q A Out : Type) (bound : Nat) where
  -- Underlying adaptive query tree.
  tree : OracleQueryTree Q A Out
  -- Every execution trace issues at most `bound` queries.
  trace_le : ∀ O : Q → A, (tree.trace O).length ≤ bound

namespace BoundedTree

/-- Evaluate a `BoundedTree` on oracle `O`. -/
def eval {Q A Out : Type} {b : Nat} (t : BoundedTree Q A Out b) (O : Q → A) : Out :=
  t.tree.eval O

/-- Compose two `BoundedTree` layers, multiplying query budgets cleanly (`b₂ * b₁`). -/
def compose {Q₁ A₁ Q₂ A₂ Out : Type} {b₁ b₂ : Nat}
    (outer : BoundedTree Q₂ A₂ Out b₂)
    (inner : Q₂ → BoundedTree Q₁ A₁ A₂ b₁) :
    BoundedTree Q₁ A₁ Out (b₂ * b₁) where
  tree := outer.tree.compose (fun q₂ => (inner q₂).tree)
  trace_le := fun O₁ => by
    have htr := OracleQueryTree.trace_compose_length_le
      outer.tree (fun q₂ => (inner q₂).tree) O₁ b₁ (fun q₂ => (inner q₂).trace_le O₁)
    have houter := outer.trace_le (fun q₂ => (inner q₂).eval O₁)
    exact Nat.le_trans htr (Nat.mul_le_mul_right b₁ houter)

/-- Composition preserves `eval`. -/
theorem eval_compose {Q₁ A₁ Q₂ A₂ Out : Type} {b₁ b₂ : Nat}
    (outer : BoundedTree Q₂ A₂ Out b₂)
    (inner : Q₂ → BoundedTree Q₁ A₁ A₂ b₁) (O₁ : Q₁ → A₁) :
    (outer.compose inner).eval O₁ = outer.eval (fun q₂ => (inner q₂).eval O₁) :=
  OracleQueryTree.eval_compose outer.tree (fun q₂ => (inner q₂).tree) O₁

end BoundedTree

/-! ## Section 2: RTV04 Primitive Model and Five Reduction Notions -/

/-- A cryptographic primitive specification over oracle universe `Oracle`, implementation space
`Impl`, and adversary space `Adv`. -/
structure PrimitiveSpec (Oracle Impl Adv : Type) where
  -- Functional correctness / syntactic validity of implementation `f` relative to oracle `O`.
  correct : Oracle → Impl → Prop
  -- Security break predicate: adversary `A` breaks implementation `f` relative to oracle `O`.
  breaks : Oracle → Impl → Adv → Prop

/-- Resource/efficiency model assigning efficient implementations and adversaries per oracle `O`. -/
structure EfficiencyModel (Oracle Impl Adv : Type) where
  -- Efficient implementation predicate relative to `O`.
  effImpl : Oracle → Impl → Prop
  -- Efficient adversary predicate relative to `O`.
  effAdv : Oracle → Adv → Prop

/-- Security of `f` for primitive `P` relative to `O`: no efficient adversary breaks `f`. -/
def IsSecure {Oracle Impl Adv : Type} (E : EfficiencyModel Oracle Impl Adv)
    (P : PrimitiveSpec Oracle Impl Adv) (O : Oracle) (f : Impl) : Prop :=
  ∀ A : Adv, E.effAdv O A → ¬ P.breaks O f A

/-- Existence of an efficient, correct, secure implementation of `P` relative to oracle `O`. -/
def ExistsSecure {Oracle Impl Adv : Type} (E : EfficiencyModel Oracle Impl Adv)
    (P : PrimitiveSpec Oracle Impl Adv) (O : Oracle) : Prop :=
  ∃ f : Impl, E.effImpl O f ∧ P.correct O f ∧ IsSecure E P O f

/-- Context bundling two primitives' efficiency models together with black-box constructions `G`
and oracle-aided security reductions `S`. -/
structure ReductionContext (Oracle ImplP AdvP ImplQ AdvQ : Type) where
  -- Efficiency model for source primitive `P`.
  effP : EfficiencyModel Oracle ImplP AdvP
  -- Efficiency model for target primitive `Q`.
  effQ : EfficiencyModel Oracle ImplQ AdvQ
  -- Predicate certifying that construction `G : ImplP → ImplQ` is black-box efficient.
  isEffConstruction : (ImplP → ImplQ) → Prop
  -- Predicate certifying that `S : ImplP → AdvQ → AdvP` is an efficient oracle-aided
  -- reduction (given oracle access to `f` and `A`).
  isEffReduction : (ImplP → AdvQ → AdvP) → Prop
  -- Black-box constructions preserve efficient implementations across every oracle `O`.
  construction_preserves_eff :
    ∀ G, isEffConstruction G → ∀ O f, effP.effImpl O f → effQ.effImpl O (G f)
  -- Efficient oracle-aided reductions preserve efficient adversaries across every oracle `O`.
  reduction_preserves_eff :
    ∀ S, isEffReduction S → ∀ O f A, effP.effImpl O f → effQ.effAdv O A → effP.effAdv O (S f A)

namespace ReductionContext

variable {Oracle ImplP AdvP ImplQ AdvQ : Type}

/-- **Fully Black-Box Reduction (`IsFBB`):**
A single efficient black-box construction `G` and a single universal efficient black-box security
reduction `S` work across **all** oracles `O`, **all** correct `P`-implementations `f`, and
**all** adversaries `A` (efficient or computationally unbounded). -/
def IsFBB (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∃ (G : ImplP → ImplQ) (S : ImplP → AdvQ → AdvP),
    C.isEffConstruction G ∧
    C.isEffReduction S ∧
    (∀ O f, P.correct O f → Q.correct O (G f)) ∧
    (∀ O f A, P.correct O f → Q.breaks O (G f) A → P.breaks O f (S f A))

/-- **Relativizing Semi-Black-Box Reduction (`IsSBB`):**
A single efficient black-box construction `G` works for all `(O, f)`, and for every `(O, f, A)`
where `A` breaks `G f`, **there exists** an efficient oracle-aided reduction `S` (allowed to
depend non-uniformly on `O`, `f`, and `A`) whose `S f A` breaks `f`. -/
def IsSBB (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∃ G : ImplP → ImplQ,
    C.isEffConstruction G ∧
    (∀ O f, P.correct O f → Q.correct O (G f)) ∧
    (∀ O f A, P.correct O f → Q.breaks O (G f) A →
      ∃ S : ImplP → AdvQ → AdvP, C.isEffReduction S ∧ P.breaks O f (S f A))

/-- **Base-World (Non-Relativizing) Semi-Black-Box Reduction (`IsBaseSBB`):**
Same as `IsSBB` except the construction and security reduction need only hold at a single
designated base oracle `O₀` (modeling a non-relativizing proof over the unrelativized world). -/
def IsBaseSBB (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ) (O₀ : Oracle)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∃ G : ImplP → ImplQ,
    C.isEffConstruction G ∧
    (∀ f, P.correct O₀ f → Q.correct O₀ (G f)) ∧
    (∀ f A, P.correct O₀ f → Q.breaks O₀ (G f) A →
      ∃ S : ImplP → AdvQ → AdvP, C.isEffReduction S ∧ P.breaks O₀ f (S f A))

/-- **Weakly Black-Box Reduction (`IsWBB`):**
A single efficient black-box construction `G` transforms every **efficient** secure
implementation `f` of `P` into a secure implementation `G f` of `Q` (equivalently: any
**efficient** `A` breaking `G f` implies existence of some **efficient** `S` breaking `f`). -/
def IsWBB (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∃ G : ImplP → ImplQ,
    C.isEffConstruction G ∧
    (∀ O f, P.correct O f → Q.correct O (G f)) ∧
    (∀ O f, P.correct O f → C.effP.effImpl O f →
      (∃ A, C.effQ.effAdv O A ∧ Q.breaks O (G f) A) →
      (∃ S, C.effP.effAdv O S ∧ P.breaks O f S))

/-- **Relativizing Reduction (`IsRelativizing`):**
For every oracle `O`, existence of a secure implementation of `P` relative to `O` implies
existence of a secure implementation of `Q` relative to `O`. -/
def IsRelativizing (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∀ O : Oracle, ExistsSecure C.effP P O → ExistsSecure C.effQ Q O

/-- **Oracle Separation (`HasOracleSeparation`):**
There exists an oracle `O` relative to which `P` has a secure implementation while `Q` does not. -/
def HasOracleSeparation (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) : Prop :=
  ∃ O : Oracle, ExistsSecure C.effP P O ∧ ¬ ExistsSecure C.effQ Q O

/-- `IsFBB → IsSBB`: every fully black-box reduction is semi-black-box. -/
theorem fbb_implies_sbb (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsFBB P Q) : C.IsSBB P Q := by
  rcases h with ⟨G, S, hG, hS, hCorr, hSec⟩
  exact ⟨G, hG, hCorr, fun O f A hf hbrk => ⟨S, hS, hSec O f A hf hbrk⟩⟩

/-- `IsSBB → IsWBB`: every semi-black-box reduction is weakly black-box. -/
theorem sbb_implies_wbb (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsSBB P Q) : C.IsWBB P Q := by
  rcases h with ⟨G, hG, hCorr, hSec⟩
  refine ⟨G, hG, hCorr, fun O f hf hfeff ⟨A, hAeff, hAbrk⟩ => ?_⟩
  rcases hSec O f A hf hAbrk with ⟨S, hSeff, hSbrk⟩
  exact ⟨S f A, C.reduction_preserves_eff S hSeff O f A hfeff hAeff, hSbrk⟩

/-- `IsFBB → IsWBB`: transitivity of the `FBB → SBB → WBB` hierarchy. -/
theorem fbb_implies_wbb (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsFBB P Q) : C.IsWBB P Q :=
  C.sbb_implies_wbb (C.fbb_implies_sbb h)

/-- `IsSBB → IsBaseSBB O₀`: relativizing semi-black-box implies base-world semi-black-box. -/
theorem sbb_implies_baseSBB (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ) (O₀ : Oracle)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsSBB P Q) : C.IsBaseSBB O₀ P Q := by
  rcases h with ⟨G, hG, hCorr, hSec⟩
  exact ⟨G, hG, fun f => hCorr O₀ f, fun f A => hSec O₀ f A⟩

/-- `IsWBB → IsRelativizing`: every black-box construction preserving security against efficient
adversaries across all oracles `O` is relativizing. -/
theorem wbb_implies_relativizing (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsWBB P Q) : C.IsRelativizing P Q := by
  rcases h with ⟨G, hG, hCorr, hSec⟩
  intro O ⟨f, hfEff, hfCorr, hfSec⟩
  refine ⟨G f, C.construction_preserves_eff G hG O f hfEff, hCorr O f hfCorr, ?_⟩
  intro A hAeff hAbrk
  obtain ⟨S, hSeff, hSbrk⟩ := hSec O f hfCorr hfEff ⟨A, hAeff, hAbrk⟩
  exact hfSec S hSeff hSbrk

/-- `IsSBB → IsRelativizing`. -/
theorem sbb_implies_relativizing (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsSBB P Q) : C.IsRelativizing P Q :=
  C.wbb_implies_relativizing (C.sbb_implies_wbb h)

/-- `IsFBB → IsRelativizing`. -/
theorem fbb_implies_relativizing (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (h : C.IsFBB P Q) : C.IsRelativizing P Q :=
  C.wbb_implies_relativizing (C.fbb_implies_wbb h)

/-- **Oracle-Separation Equivalence (`oracle_separation_iff_not_relativizing`):**
`¬ IsRelativizing P Q` holds if and only if there is an oracle `O` where `P` exists securely
and `Q` does not. -/
theorem oracle_separation_iff_not_relativizing
    (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    (P : PrimitiveSpec Oracle ImplP AdvP)
    (Q : PrimitiveSpec Oracle ImplQ AdvQ) :
    C.HasOracleSeparation P Q ↔ ¬ C.IsRelativizing P Q := by
  constructor
  · rintro ⟨O, hP, hNotQ⟩ hRel
    exact hNotQ (hRel O hP)
  · intro hNotRel
    by_cases hSep : ∃ O, ExistsSecure C.effP P O ∧ ¬ ExistsSecure C.effQ Q O
    · exact hSep
    · exfalso
      apply hNotRel
      intro O hP
      by_cases hQ : ExistsSecure C.effQ Q O
      · exact hQ
      · exact False.elim (hSep ⟨O, hP, hQ⟩)

/-- Any oracle separation `∃ O, P^O ∧ ¬ Q^O` refutes `IsRelativizing`, `IsWBB`, `IsSBB`, and `IsFBB`. -/
theorem oracle_separation_refutes_bb
    (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
    {P : PrimitiveSpec Oracle ImplP AdvP} {Q : PrimitiveSpec Oracle ImplQ AdvQ}
    (hSep : C.HasOracleSeparation P Q) :
    ¬ C.IsRelativizing P Q ∧ ¬ C.IsWBB P Q ∧ ¬ C.IsSBB P Q ∧ ¬ C.IsFBB P Q := by
  have hNotRel : ¬ C.IsRelativizing P Q :=
    (C.oracle_separation_iff_not_relativizing P Q).mp hSep
  exact ⟨hNotRel,
    fun hW => hNotRel (C.wbb_implies_relativizing hW),
    fun hS => hNotRel (C.sbb_implies_relativizing hS),
    fun hF => hNotRel (C.fbb_implies_relativizing hF)⟩

end ReductionContext

/-! ## Section 3: Polynomial Query Schedules and Strictness Separations -/

/-- A query-complexity schedule `q : Nat → Nat` is polynomial if `∀ n, q n ≤ c * (n + 1) ^ d`. -/
def IsPolySchedule (q : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, q n ≤ c * (n + 1) ^ d

/-- Constant query schedule `1` is polynomial. -/
theorem isPolySchedule_const_one : IsPolySchedule (fun _ => 1) :=
  ⟨1, 0, fun n => by simp⟩

/-- Power query schedule `fun n => (n + 1) ^ k` is polynomial. -/
theorem isPolySchedule_pow (k : Nat) : IsPolySchedule (fun n => (n + 1) ^ k) :=
  ⟨1, k, fun n => by simp⟩

/-- Quadratic-square bound `(u + 4) ^ 2 ≤ 2 ^ (u + 4)` used to diagonalize polynomial schedules. -/
private theorem sq_add4_le_pow2 (u : Nat) : (u + 4) * (u + 4) ≤ 2 ^ (u + 4) := by
  induction u with
  | zero => decide
  | succ u ih =>
      let s := u * u
      have hmul : (u + 5) * (u + 5) ≤ 2 * ((u + 4) * (u + 4)) := by
        have h1 : (u + 4) * (u + 4) = s + 8 * u + 16 := by
          dsimp [s]; rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        have h2 : (u + 5) * (u + 5) = s + 10 * u + 25 := by
          dsimp [s]; rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        omega
      calc
        (u + 1 + 4) * (u + 1 + 4) = (u + 5) * (u + 5) := by rfl
        _ ≤ 2 * ((u + 4) * (u + 4)) := hmul
        _ ≤ 2 * 2 ^ (u + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (u + 4) * 2 := Nat.mul_comm 2 (2 ^ (u + 4))
        _ = 2 ^ (u + 4 + 1) := (Nat.pow_succ 2 (u + 4)).symm
        _ = 2 ^ (u + 1 + 4) := by rw [Nat.add_right_comm u 1 4]

/-- For all `x : Nat`, `x < 2 ^ x`. -/
private theorem lt_pow2_self (x : Nat) : x < 2 ^ x := by
  induction x with
  | zero => decide
  | succ x ih =>
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
      rw [Nat.pow_succ]
      omega

/-- Every polynomial `c * (n + 1) ^ d` is strictly beaten by `2 ^ n` at `n = 2 ^ (c + d + 4) - 1`. -/
theorem exists_exp2_gt_poly (c d : Nat) : ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  let t := c + d + 4
  have ht_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  refine ⟨2 ^ t - 1, ?_⟩
  have hn1 : 2 ^ t - 1 + 1 = 2 ^ t := Nat.sub_add_cancel ht_pos
  rw [hn1]
  have hc : c < 2 ^ c := lt_pow2_self c
  have hp_pos : 0 < (2 ^ t) ^ d := Nat.pow_pos (Nat.pow_pos (by decide))
  have h1 : c * (2 ^ t) ^ d < 2 ^ c * (2 ^ t) ^ d :=
    Nat.mul_lt_mul_of_pos_right hc hp_pos
  have hpow : 2 ^ c * (2 ^ t) ^ d = 2 ^ (c + d * t) := by
    rw [← Nat.pow_mul, Nat.mul_comm t d, ← Nat.pow_add]
  have hsq : t * t ≤ 2 ^ t := sq_add4_le_pow2 (c + d)
  have hle_exp : c + d * t ≤ 2 ^ t - 1 := by
    have hd1 : d + 1 ≤ t := by dsimp [t]; omega
    have hmul2 : (d + 1) * t ≤ t * t := Nat.mul_le_mul_right t hd1
    have hsum : c + d * t + 1 ≤ d * t + t := by
      have hc1 : c + 1 ≤ t := by dsimp [t]; omega
      omega
    have hmul3 : d * t + t ≤ t * t := by
      simpa [Nat.succ_mul] using hmul2
    have hle : c + d * t + 1 ≤ 2 ^ t := Nat.le_trans (Nat.le_trans hsum hmul3) hsq
    omega
  have hmon : 2 ^ (c + d * t) ≤ 2 ^ (2 ^ t - 1) :=
    Nat.pow_le_pow_right (by decide) hle_exp
  exact Nat.lt_of_lt_of_le (hpow ▸ h1) hmon

/-- Exponential query schedule `fun n => 2 ^ n` is not polynomial. -/
theorem not_isPolySchedule_exp2 : ¬ IsPolySchedule (fun n => 2 ^ n) := by
  rintro ⟨c, d, hbd⟩
  obtain ⟨n, hgt⟩ := exists_exp2_gt_poly c d
  exact absurd (hbd n) (Nat.not_le_of_lt hgt)

/-- Polynomial-query implementation carrying a hardness-parameter tag `level : Nat` and query
schedule `queries : Nat → Nat`. -/
structure LeveledImpl where
  -- Hardness threshold exponent required by this implementation.
  level : Nat
  -- Query complexity schedule indexed by security parameter `n`.
  queries : Nat → Nat

/-- `ReductionContext` over `Oracle = Bool`, implementations `LeveledImpl`, and adversary query
schedules `Nat → Nat`, where efficiency requires polynomial query schedules. -/
def polyScheduleContext :
    ReductionContext Bool LeveledImpl (Nat → Nat) LeveledImpl (Nat → Nat) where
  effP := ⟨fun _ f => IsPolySchedule f.queries, fun _ a => IsPolySchedule a⟩
  effQ := ⟨fun _ g => IsPolySchedule g.queries, fun _ a => IsPolySchedule a⟩
  isEffConstruction := fun G =>
    ∃ c d : Nat, ∀ f n, (G f).queries n ≤ c * (n + 1) ^ d * (f.queries n + 1)
  isEffReduction := fun S =>
    ∃ c d : Nat, ∀ f a n, (S f a) n ≤ c * (n + 1) ^ d * (a n + 1) * (f.queries n + 1)
  construction_preserves_eff := by
    rintro G ⟨cG, dG, hG⟩ O f ⟨cF, dF, hF⟩
    refine ⟨cG * (cF + 1), dG + dF, fun n => ?_⟩
    have h1 : f.queries n + 1 ≤ (cF + 1) * (n + 1) ^ dF := by
      have hfn := hF n
      have hp : 1 ≤ (n + 1) ^ dF := Nat.one_le_pow dF (n + 1) (Nat.succ_pos n)
      rw [Nat.succ_mul]
      omega
    calc
      (G f).queries n ≤ cG * (n + 1) ^ dG * (f.queries n + 1) := hG f n
      _ ≤ cG * (n + 1) ^ dG * ((cF + 1) * (n + 1) ^ dF) :=
          Nat.mul_le_mul_left _ h1
      _ = (cG * (cF + 1)) * ((n + 1) ^ dG * (n + 1) ^ dF) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ dG) (cF + 1)]
      _ = (cG * (cF + 1)) * (n + 1) ^ (dG + dF) := by rw [← Nat.pow_add]
  reduction_preserves_eff := by
    rintro S ⟨cS, dS, hS⟩ O f a ⟨cF, dF, hF⟩ ⟨cA, dA, hA⟩
    refine ⟨cS * (cA + 1) * (cF + 1), dS + dA + dF, fun n => ?_⟩
    have ha1 : a n + 1 ≤ (cA + 1) * (n + 1) ^ dA := by
      have han := hA n
      have hp : 1 ≤ (n + 1) ^ dA := Nat.one_le_pow dA (n + 1) (Nat.succ_pos n)
      rw [Nat.succ_mul]
      omega
    have hf1 : f.queries n + 1 ≤ (cF + 1) * (n + 1) ^ dF := by
      have hfn := hF n
      have hp : 1 ≤ (n + 1) ^ dF := Nat.one_le_pow dF (n + 1) (Nat.succ_pos n)
      rw [Nat.succ_mul]
      omega
    calc
      S f a n ≤ cS * (n + 1) ^ dS * (a n + 1) * (f.queries n + 1) := hS f a n
      _ ≤ cS * (n + 1) ^ dS * ((cA + 1) * (n + 1) ^ dA) * ((cF + 1) * (n + 1) ^ dF) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ ha1
          · exact hf1
      _ = (cS * (cA + 1) * (cF + 1)) * (n + 1) ^ (dS + dA + dF) := by
          rw [Nat.pow_add, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Helper diagonalizing polynomial query bounds `c * (n + 1) ^ d` with `(n + 1) ^ (d + 2)`. -/
private theorem exists_pow_gt_poly (M d : Nat) : ∃ n : Nat, M * (n + 1) ^ d < (n + 1) ^ (d + 2) := by
  refine ⟨M + 1, ?_⟩
  have h1 : M < (M + 2) ^ 2 := by
    have h2 : (M + 2) ^ 2 = (M + 2) * (M + 2) := Nat.pow_two (M + 2)
    have h3 : (M + 2) * (M + 2) = M * M + 4 * M + 4 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    omega
  have hp : 0 < (M + 2) ^ d := Nat.pow_pos (by omega)
  have hmul : M * (M + 2) ^ d < (M + 2) ^ 2 * (M + 2) ^ d :=
    Nat.mul_lt_mul_of_pos_right h1 hp
  calc
    M * (M + 1 + 1) ^ d = M * (M + 2) ^ d := rfl
    _ < (M + 2) ^ 2 * (M + 2) ^ d := hmul
    _ = (M + 2) ^ (d + 2) := by rw [← Nat.pow_add, Nat.add_comm 2 d]

/-- **Strictness `IsSBB ⊈ IsFBB` (`sbb_strictly_weaker_than_fbb`):**
Source primitive `P` requires `(n + 1) ^ f.level` queries to break, whereas target `Q` is broken
by any `≥ 1`-query adversary. Thus `IsSBB` holds (allowing the reduction exponent `f.level` to
depend on `f`), whereas no single universal polynomial reduction `S` can satisfy `IsFBB`. -/
theorem sbb_strictly_weaker_than_fbb :
    let P : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ f s => ∀ n, (n + 1) ^ f.level ≤ s n }
    let Q : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ _ a => ∀ n, 1 ≤ a n }
    polyScheduleContext.IsSBB P Q ∧ ¬ polyScheduleContext.IsFBB P Q := by
  intro P Q
  constructor
  · refine ⟨id, ⟨1, 0, fun f n => by simp⟩, fun _ _ _ => trivial, ?_⟩
    intro O f a _ _
    refine ⟨fun _ a' n => (n + 1) ^ f.level * (a' n + 1), ?_, ?_⟩
    · refine ⟨1, f.level, fun f' a' n => ?_⟩
      calc
        (n + 1) ^ f.level * (a' n + 1)
            ≤ (n + 1) ^ f.level * (a' n + 1) * (f'.queries n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ = 1 * (n + 1) ^ f.level * (a' n + 1) * (f'.queries n + 1) := by rw [Nat.one_mul]
    · intro n
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rintro ⟨G, S, _, ⟨cS, dS, hSbd⟩, _, hSec⟩
    let fImpl : LeveledImpl := ⟨dS + 2, fun _ => 1⟩
    let aAdv : Nat → Nat := fun _ => 1
    have hQbrk : Q.breaks false (G fImpl) aAdv := fun _ => Nat.le_refl 1
    have hPbrk : P.breaks false fImpl (S fImpl aAdv) :=
      hSec false fImpl aAdv trivial hQbrk
    obtain ⟨n, hgt⟩ := exists_pow_gt_poly (4 * cS) dS
    have h1 := hPbrk n
    have h2 := hSbd fImpl aAdv n
    have h3 : cS * (n + 1) ^ dS * (aAdv n + 1) * (fImpl.queries n + 1) =
        4 * cS * (n + 1) ^ dS := by
      dsimp [aAdv, fImpl]
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm ((n + 1) ^ dS) 4]
      rw [← Nat.mul_assoc, Nat.mul_comm cS 4]
    have h4 : (n + 1) ^ (dS + 2) ≤ 4 * cS * (n + 1) ^ dS :=
      Nat.le_trans h1 (h3 ▸ h2)
    exact absurd h4 (Nat.not_le_of_lt hgt)

/-- **Strictness `IsWBB ⊈ IsSBB` (`wbb_strictly_weaker_than_sbb`):**
Source primitive `P` is unconditionally unbreakable, while target `Q` is secure against every
polynomial-query adversary yet broken by an exponential-query adversary `fun n => 2 ^ n`.
Thus `IsWBB` holds (vacuously over efficient adversaries), whereas `IsSBB` fails on the
unbounded adversary `fun n => 2 ^ n`. -/
theorem wbb_strictly_weaker_than_sbb :
    let P : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ _ _ => False }
    let Q : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ _ a => ¬ IsPolySchedule a }
    polyScheduleContext.IsWBB P Q ∧ ¬ polyScheduleContext.IsSBB P Q := by
  intro P Q
  constructor
  · refine ⟨id, ⟨1, 0, fun f n => by simp⟩, fun _ _ _ => trivial, ?_⟩
    rintro O f _ _ ⟨A, hAeff, hAbrk⟩
    exact False.elim (hAbrk hAeff)
  · rintro ⟨G, _, _, hSec⟩
    let fImpl : LeveledImpl := ⟨0, fun _ => 1⟩
    let aExp : Nat → Nat := fun n => 2 ^ n
    have hQbrk : Q.breaks false (G fImpl) aExp := not_isPolySchedule_exp2
    obtain ⟨S, _, hPbrk⟩ := hSec false fImpl aExp trivial hQbrk
    exact hPbrk

/-- **Non-Relativizing `SBB` vs. Relativizing `SBB` (`base_sbb_not_relativizing`):**
In base world `O₀ = false`, both `P` and `Q` are unconditionally secure so `IsBaseSBB false P Q`
holds; at separating oracle `O₁ = true`, `P` remains secure while `Q` is trivially broken by the
constant-1 adversary, refuting `IsRelativizing P Q`, `IsWBB P Q`, `IsSBB P Q`, and `IsFBB P Q`. -/
theorem base_sbb_not_relativizing :
    let P : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ _ _ => False }
    let Q : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun O _ _ => O = true }
    polyScheduleContext.IsBaseSBB false P Q ∧
      polyScheduleContext.HasOracleSeparation P Q ∧
      ¬ polyScheduleContext.IsRelativizing P Q ∧
      ¬ polyScheduleContext.IsSBB P Q ∧
      ¬ polyScheduleContext.IsFBB P Q := by
  intro P Q
  have hBase : polyScheduleContext.IsBaseSBB false P Q := by
    refine ⟨id, ⟨1, 0, fun f n => by simp⟩, fun _ _ => trivial, ?_⟩
    intro f a _ ha
    exact False.elim (Bool.false_ne_true ha)
  have hSep : polyScheduleContext.HasOracleSeparation P Q := by
    refine ⟨true, ⟨⟨0, fun _ => 1⟩, isPolySchedule_const_one, trivial, fun _ _ h => h⟩, ?_⟩
    rintro ⟨g, _, _, hgSec⟩
    exact hgSec (fun _ => 1) isPolySchedule_const_one rfl
  obtain ⟨hNotRel, _, hNotSBB, hNotFBB⟩ := polyScheduleContext.oracle_separation_refutes_bb hSep
  exact ⟨hBase, hSep, hNotRel, hNotSBB, hNotFBB⟩

/-- **Strictness `IsRelativizing ⊈ IsWBB` (`relativizing_strictly_weaker_than_wbb`):**
Target `Q` always possesses an oracle-dependent implementation (`g.level = if O then 1 else 0`),
so `IsRelativizing P Q` holds, whereas no single oracle-oblivious black-box construction `G`
can satisfy `Q.correct O (G f)` simultaneously at `O = false` and `O = true`, refuting `IsWBB`,
`IsSBB`, and `IsFBB`. -/
theorem relativizing_strictly_weaker_than_wbb :
    let P : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun _ _ => True
        breaks := fun _ _ _ => False }
    let Q : PrimitiveSpec Bool LeveledImpl (Nat → Nat) :=
      { correct := fun O g => g.level = if O then 1 else 0
        breaks := fun _ _ _ => False }
    polyScheduleContext.IsRelativizing P Q ∧
      ¬ polyScheduleContext.IsWBB P Q ∧
      ¬ polyScheduleContext.IsSBB P Q ∧
      ¬ polyScheduleContext.IsFBB P Q := by
  intro P Q
  have hRel : polyScheduleContext.IsRelativizing P Q := by
    intro O _
    refine ⟨⟨if O then 1 else 0, fun _ => 1⟩, isPolySchedule_const_one, rfl, ?_⟩
    intro _ _ h
    exact h
  have hNotWBB : ¬ polyScheduleContext.IsWBB P Q := by
    rintro ⟨G, _, hCorr, _⟩
    let f₀ : LeveledImpl := ⟨0, fun _ => 1⟩
    have hF : (G f₀).level = 0 := hCorr false f₀ trivial
    have hT : (G f₀).level = 1 := hCorr true f₀ trivial
    omega
  exact ⟨hRel, hNotWBB,
    fun hS => hNotWBB (polyScheduleContext.sbb_implies_wbb hS),
    fun hF => hNotWBB (polyScheduleContext.fbb_implies_wbb hF)⟩

/-! ## Section 4: Impagliazzo (1995) Five Worlds Contrast -/

/-- Abstract structural parameters of an Impagliazzo (1995) complexity universe. -/
structure FiveWorldsUniverse where
  -- Worst-case `NP ⊆ P`.
  pEqNP : Prop
  -- Existence of an average-case hard distributional `NP` problem (`DistNP ⊈ HeurBPP`).
  distNPHard : Prop
  -- Existence of one-way functions (`OWF`).
  existsOWF : Prop
  -- Existence of public-key encryption / key agreement (`PKC`).
  existsPKC : Prop
  -- `P = NP` collapses distributional `NP` to easy average-case (`¬ distNPHard`).
  alg_collapses_distNP : pEqNP → ¬ distNPHard
  -- One-way functions imply average-case hard `DistNP` (Impagliazzo–Levin).
  owf_implies_distNPHard : existsOWF → distNPHard
  -- Public-key cryptography implies one-way functions.
  pkc_implies_owf : existsPKC → existsOWF

namespace FiveWorldsUniverse

/-- World 1 (`Algorithmica`): `P = NP`. -/
def Algorithmica (U : FiveWorldsUniverse) : Prop := U.pEqNP
/-- World 2 (`Heuristica`): `NP ⊈ P` yet `DistNP ⊆ HeurBPP`. -/
def Heuristica (U : FiveWorldsUniverse) : Prop := ¬ U.pEqNP ∧ ¬ U.distNPHard
/-- World 3 (`Pessiland`): `DistNP ⊈ HeurBPP` without one-way functions. -/
def Pessiland (U : FiveWorldsUniverse) : Prop := U.distNPHard ∧ ¬ U.existsOWF
/-- World 4 (`Minicrypt`): one-way functions exist without public-key cryptography. -/
def Minicrypt (U : FiveWorldsUniverse) : Prop := U.existsOWF ∧ ¬ U.existsPKC
/-- World 5 (`Cryptomania`): public-key cryptography exists. -/
def Cryptomania (U : FiveWorldsUniverse) : Prop := U.existsPKC

/-- **Impagliazzo (1995) Five Worlds Partition (`five_worlds_partition`):**
Every `FiveWorldsUniverse` lies in **at least one** and **at most one** of the five worlds. -/
theorem five_worlds_partition (U : FiveWorldsUniverse) :
    (U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania) ∧
    (U.Algorithmica → ¬ U.Heuristica ∧ ¬ U.Pessiland ∧ ¬ U.Minicrypt ∧ ¬ U.Cryptomania) ∧
    (U.Heuristica → ¬ U.Pessiland ∧ ¬ U.Minicrypt ∧ ¬ U.Cryptomania) ∧
    (U.Pessiland → ¬ U.Minicrypt ∧ ¬ U.Cryptomania) ∧
    (U.Minicrypt → ¬ U.Cryptomania) := by
  have hexh : U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania := by
    by_cases hA : U.pEqNP
    · exact Or.inl hA
    · by_cases hD : U.distNPHard
      · by_cases hO : U.existsOWF
        · by_cases hP : U.existsPKC
          · exact Or.inr (Or.inr (Or.inr (Or.inr hP)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hO, hP⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hD, hO⟩))
      · exact Or.inr (Or.inl ⟨hA, hD⟩)
  refine ⟨hexh, ?_, ?_, ?_, ?_⟩
  · intro hA
    have hND := U.alg_collapses_distNP hA
    exact ⟨fun hH => hH.1 hA, fun hP => hND hP.1,
      fun hM => hND (U.owf_implies_distNPHard hM.1),
      fun hC => hND (U.owf_implies_distNPHard (U.pkc_implies_owf hC))⟩
  · intro hH
    exact ⟨fun hP => hH.2 hP.1,
      fun hM => hH.2 (U.owf_implies_distNPHard hM.1),
      fun hC => hH.2 (U.owf_implies_distNPHard (U.pkc_implies_owf hC))⟩
  · intro hP
    exact ⟨fun hM => hP.2 hM.1, fun hC => hP.2 (U.pkc_implies_owf hC)⟩
  · exact fun hM hC => hM.2 hC

end FiveWorldsUniverse

/-- Any oracle `O` separating `OWF` from `PKC` inside a `FiveWorldsUniverse` places the
relativized world at `O` strictly inside Impagliazzo's `Minicrypt`, refuting `Algorithmica`,
`Heuristica`, `Pessiland`, and `Cryptomania` simultaneously. -/
theorem oracle_separation_realizes_minicrypt (U : FiveWorldsUniverse)
    (hOWF : U.existsOWF) (hNoPKC : ¬ U.existsPKC) :
    U.Minicrypt ∧ ¬ U.Algorithmica ∧ ¬ U.Heuristica ∧ ¬ U.Pessiland ∧ ¬ U.Cryptomania := by
  have hM : U.Minicrypt := ⟨hOWF, hNoPKC⟩
  have hpart := U.five_worlds_partition
  have hD : U.distNPHard := U.owf_implies_distNPHard hOWF
  refine ⟨hM, fun hA => U.alg_collapses_distNP hA hD, fun hH => hH.2 hD,
    fun hP => hP.2 hOWF, hpart.2.2.2.2 hM⟩

/-- Explicit model-theoretic realization of all five Impagliazzo worlds (`Fin 5 → FiveWorldsUniverse`),
certifying logical consistency and pairwise independence of the Five Worlds axioms. -/
def fiveWorldsRealization (i : Fin 5) : FiveWorldsUniverse where
  pEqNP := i.val = 0
  distNPHard := 2 ≤ i.val
  existsOWF := 3 ≤ i.val
  existsPKC := i.val = 4
  alg_collapses_distNP := by intro h0 h2; omega
  owf_implies_distNPHard := by intro h3; omega
  pkc_implies_owf := by intro h4; omega

/-- The five models `fiveWorldsRealization 0..4` realize `Algorithmica`, `Heuristica`, `Pessiland`,
`Minicrypt`, and `Cryptomania` respectively. -/
theorem fiveWorldsRealization_witnesses :
    (fiveWorldsRealization 0).Algorithmica ∧
    (fiveWorldsRealization 1).Heuristica ∧
    (fiveWorldsRealization 2).Pessiland ∧
    (fiveWorldsRealization 3).Minicrypt ∧
    (fiveWorldsRealization 4).Cryptomania := by
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;>
    · dsimp [fiveWorldsRealization]
      omega

/-- **RTV04 Complete Taxonomy & Five Worlds Summary Theorem (`rtv04_taxonomy_and_five_worlds_summary`):**
Unites the implication chain `FBB → SBB → WBB → Relativizing` and `SBB → BaseSBB`, the
oracle-separation equivalence, all four strict separations (`SBB ⊈ FBB`, `WBB ⊈ SBB`,
`Relativizing ⊈ WBB`, `BaseSBB ⊈ Relativizing`), and Impagliazzo's Five Worlds partition. -/
theorem rtv04_taxonomy_and_five_worlds_summary :
    -- (1) Universal implication chain across every `ReductionContext`:
    (∀ {Oracle ImplP AdvP ImplQ AdvQ : Type}
        (C : ReductionContext Oracle ImplP AdvP ImplQ AdvQ)
        (P : PrimitiveSpec Oracle ImplP AdvP)
        (Q : PrimitiveSpec Oracle ImplQ AdvQ),
        (C.IsFBB P Q → C.IsSBB P Q) ∧
        (C.IsSBB P Q → C.IsWBB P Q) ∧
        (C.IsWBB P Q → C.IsRelativizing P Q) ∧
        (∀ O₀, C.IsSBB P Q → C.IsBaseSBB O₀ P Q) ∧
        (C.HasOracleSeparation P Q ↔ ¬ C.IsRelativizing P Q)) ∧
    -- (2) Strict hierarchy separations (`SBB ⊈ FBB`, `WBB ⊈ SBB`, `Rel ⊈ WBB`, `BaseSBB ⊈ Rel`):
    ((∃ P Q, polyScheduleContext.IsSBB P Q ∧ ¬ polyScheduleContext.IsFBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsWBB P Q ∧ ¬ polyScheduleContext.IsSBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsRelativizing P Q ∧ ¬ polyScheduleContext.IsWBB P Q) ∧
     (∃ P Q, polyScheduleContext.IsBaseSBB false P Q ∧ ¬ polyScheduleContext.IsRelativizing P Q)) ∧
    -- (3) Five Worlds partition and explicit 5-world witnesses:
    ((∀ U : FiveWorldsUniverse,
        U.Algorithmica ∨ U.Heuristica ∨ U.Pessiland ∨ U.Minicrypt ∨ U.Cryptomania) ∧
     (fiveWorldsRealization 0).Algorithmica ∧
     (fiveWorldsRealization 1).Heuristica ∧
     (fiveWorldsRealization 2).Pessiland ∧
     (fiveWorldsRealization 3).Minicrypt ∧
     (fiveWorldsRealization 4).Cryptomania) := by
  refine ⟨fun C P Q => ⟨C.fbb_implies_sbb, C.sbb_implies_wbb, C.wbb_implies_relativizing,
      fun O₀ => C.sbb_implies_baseSBB O₀, C.oracle_separation_iff_not_relativizing P Q⟩,
    ⟨⟨_, _, sbb_strictly_weaker_than_fbb⟩,
     ⟨_, _, wbb_strictly_weaker_than_sbb⟩,
     ⟨_, _, relativizing_strictly_weaker_than_wbb.1, relativizing_strictly_weaker_than_wbb.2.1⟩,
     ⟨_, _, base_sbb_not_relativizing.1, base_sbb_not_relativizing.2.2.1⟩⟩,
    ⟨fun U => (U.five_worlds_partition).1, fiveWorldsRealization_witnesses⟩⟩

end PNP.RTV04
