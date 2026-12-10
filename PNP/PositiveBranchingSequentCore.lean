/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20ExtendedBPCore

/-!
# Das–Delkos (2025): Positive Branching Programs & the `eLNDT+` Sequent Calculus

This module formalizes Sections 2 and 3 of Anupam Das and Avgerinos Delkos, *Proof complexity of
positive branching programs*, *Logical Methods in Computer Science* **21(1):23** (2025, pp. 23:1–
23:35, `https://doi.org/10.46298/lmcs-21(1:23)2025`), together with a topological-sort compiler
bridging unordered extension DAGs into live `BDK20ExtendedBPCore.ENDTExtEnv`:

1. **Section 1 — Positive Branching Programs, Positive Closure, & Monotonicity (`§§3.1–3.2`):**
   - Pointwise assignment ordering `Assignment.le`, monotone Boolean functions (`Definition 3.1`),
     explicit acyclic DAG nondeterministic branching programs `GraphNBP n`, positive NBPs
     (`Definition 3.2`), positive closure `GraphNBP.posClosure` (`Definition 3.6`), monotone
     closure `monotoneClosure` (`Definition 3.8`), monotonicity of positive NBPs (`Proposition 3.4`),
     and the Grigni–Sipser read-once positive-closure theorem (`Proposition 3.9`).
2. **Section 2 — Positive `eNDT` Formulas, `PosENDTExtEnv`, & Topological Compiler (`§3.3`):**
   - Syntactic positivity predicate `ENDTForm.isPositive` (`Definition 3.12`) and positive-with-
     negative-literals predicate `ENDTForm.isPosWithNegLit` directly on live
     `BDK20ExtendedBPCore.ENDTForm n`, acyclic positive extension environments `PosENDTExtEnv n`,
     and semantic monotonicity (`Proposition 3.14`).
   - Kahn-style topological compiler `topoCompileNamedExtEnv` compiling arbitrary finite acyclic
     named extension DAGs onto flat `Nat` indices for `ENDTExtEnv n` with fail-closed cycle
     rejection, positivity preservation, and an explicit stage-inversion witness demonstrating why
     outer-syntax stage ordering fails without topological sorting.
3. **Section 3 — `PosLNDT` / `PosELNDT` (`eLNDT+`), Live `ELNDT` Bridge, & Completeness (`§3.4`):**
   - DAG-like positive branching-program sequent calculus `PosELNDTStep` / `PosELNDTProof`
     (`Definition 3.16`) enforcing strictly positive atomic `axId` and positive cut/sequent
     invariants, linear embedding `PosELNDTProof.toELNDT` (`Example 3.15`) into live
     `BDK20ExtendedBPCore.ELNDTProof`, soundness via live `BDK20ExtendedBPCore.elndt_sound`,
     append-only validated proof buffers `PosELNDTBuf`, DNF equi-validity (`Proposition 3.17`),
     and cut-free completeness (`Proposition 3.18`).
4. **Section 4 — Basic Polynomial-Size `eLNDT+` Theorems (`§3.5`):**
   - General identity `A ⊢ A` (`Proposition 3.20`) with `O(env.size)` shared extension-identity
     prepass, truth conditions (`Proposition 3.21` (1)–(4)), direct constructive positive medial
     (`Example 3.22`, avoiding completeness search), and deep inference (`Corollary 3.23`).

## References

- Anupam Das and Avgerinos Delkos (2025), *Proof complexity of positive branching programs*,
  *Logical Methods in Computer Science* **21(1):23**, pp. 23:1–23:35,
  `https://doi.org/10.46298/lmcs-21(1:23)2025`.
- Sam Buss, Anupam Das, and Alexander Knop (2020), *Proof complexity of systems of
  (non-deterministic) decision trees and branching programs*, *CSL 2020*, LIPIcs Vol. 152,
  pp. 12:1–12:17, `https://doi.org/10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PositiveBranchingSequentCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore

/-! ## Section 1: Positive Branching Programs, Positive Closure, & Monotonicity (`§§3.1–3.2`) -/

/-- Pointwise order `α ≤ β` on Boolean assignments (`Definition 3.1`). -/
def Assignment.le {n : Nat} (α β : Assignment n) : Prop :=
  ∀ v : Fin n, α v = true → β v = true

/-- Reflexivity of `Assignment.le`. -/
theorem Assignment.le_refl {n : Nat} (α : Assignment n) : Assignment.le α α :=
  fun _ h => h

/-- Transitivity of `Assignment.le`. -/
theorem Assignment.le_trans {n : Nat} {α β γ : Assignment n}
    (h1 : Assignment.le α β) (h2 : Assignment.le β γ) : Assignment.le α γ :=
  fun v hv => h2 v (h1 v hv)

/-- Monotone Boolean function on `n` variables (`Definition 3.1`). -/
def IsMonotoneFn {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ α β : Assignment n, Assignment.le α β → f α = true → f β = true

/-- Monotone closure `m(f)` of a Boolean function `f` (`Definition 3.8`): `m(f)(α)` holds iff
there exists `β ≤ α` with `f(β) = true`. -/
def monotoneClosureProp {n : Nat} (f : Assignment n → Bool) (α : Assignment n) : Prop :=
  ∃ β : Assignment n, Assignment.le β α ∧ f β = true

/-- `monotoneClosureProp f` is always monotone in `α` and dominates `f`. -/
theorem monotoneClosureProp_spec {n : Nat} (f : Assignment n → Bool) :
    (∀ α, f α = true → monotoneClosureProp f α) ∧
    (∀ α β, Assignment.le α β → monotoneClosureProp f α → monotoneClosureProp f β) :=
  ⟨fun α h => ⟨α, Assignment.le_refl α, h⟩,
   fun _ _ hle ⟨γ, hγ, hf⟩ => ⟨γ, Assignment.le_trans hγ hle, hf⟩⟩

/-- Acyclic DAG nondeterministic branching program (`§2.2`): node `0` is the `0`-sink, node `1` is
the `1`-sink, and nodes `u ≥ 2` query `varOf u` with `0`-edges `edges0 u` and `1`-edges `edges1 u`
strictly descending (`v < u`). -/
structure GraphNBP (n : Nat) where
  numNodes : Nat
  two_le : 2 ≤ numNodes
  root : Nat
  root_lt : root < numNodes
  varOf : Nat → Fin n
  edges0 : Nat → List Nat
  edges1 : Nat → List Nat
  acyclic0 : ∀ u v, 2 ≤ u → v ∈ edges0 u → v < u
  acyclic1 : ∀ u v, 2 ≤ u → v ∈ edges1 u → v < u

/-- Well-founded acceptance evaluation of `GraphNBP` starting at node `u`. -/
def GraphNBP.acceptsAt {n : Nat} (G : GraphNBP n) (α : Assignment n) (u : Nat) : Bool :=
  if u = 0 then false
  else if u = 1 then true
  else
    let nexts := if α (G.varOf u) then G.edges1 u else G.edges0 u
    nexts.attach.any fun ⟨v, _⟩ =>
      if v < u then G.acceptsAt α v else false
termination_by u

/-- Boolean function computed by a `GraphNBP`. -/
def GraphNBP.eval {n : Nat} (G : GraphNBP n) (α : Assignment n) : Bool :=
  G.acceptsAt α G.root

/-- Positivity predicate for a `GraphNBP` (`Definition 3.2`): every `0`-edge `(u, v)` is also a
`1`-edge. -/
def GraphNBP.IsPositive {n : Nat} (G : GraphNBP n) : Prop :=
  ∀ u v, 2 ≤ u → v ∈ G.edges0 u → v ∈ G.edges1 u

/-- Positive closure `G⁺` of a `GraphNBP` (`Definition 3.6`): keeps `edges0` and sets
`edges1'(u) = edges0(u) ++ edges1(u)`. -/
def GraphNBP.posClosure {n : Nat} (G : GraphNBP n) : GraphNBP n where
  numNodes := G.numNodes
  two_le := G.two_le
  root := G.root
  root_lt := G.root_lt
  varOf := G.varOf
  edges0 := G.edges0
  edges1 := fun u => G.edges0 u ++ G.edges1 u
  acyclic0 := G.acyclic0
  acyclic1 := fun u v hu hv =>
    (List.mem_append.mp hv).elim (G.acyclic0 u v hu) (G.acyclic1 u v hu)

/-- `G.posClosure` is always a positive NBP. -/
theorem GraphNBP.posClosure_isPositive {n : Nat} (G : GraphNBP n) : G.posClosure.IsPositive :=
  fun _ _ _ hv => List.mem_append_left _ hv

/-- Explicit accepting run in `G` from node `u` to sink `1` under assignment `α`, recording the
traversed `(node, edgeBit)` pairs. -/
inductive GraphNBP.Run {n : Nat} (G : GraphNBP n) (α : Assignment n) :
    Nat → List (Nat × Bool) → Prop where
  | sink1 : G.Run α 1 []
  | step0 {u v : Nat} {tr : List (Nat × Bool)} (hu : 2 ≤ u) (hα : α (G.varOf u) = false)
      (he : v ∈ G.edges0 u) (hrun : G.Run α v tr) : G.Run α u ((u, false) :: tr)
  | step1 {u v : Nat} {tr : List (Nat × Bool)} (hu : 2 ≤ u) (hα : α (G.varOf u) = true)
      (he : v ∈ G.edges1 u) (hrun : G.Run α v tr) : G.Run α u ((u, true) :: tr)

/-- `GraphNBP.acceptsAt` holds iff there is an accepting `GraphNBP.Run` to sink `1`. -/
theorem GraphNBP.acceptsAt_iff_exists_run {n : Nat} (G : GraphNBP n) (α : Assignment n) :
    ∀ u, G.acceptsAt α u = true ↔ ∃ tr, G.Run α u tr := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      rw [GraphNBP.acceptsAt.eq_def]
      by_cases h0 : u = 0
      · subst h0; simp only [↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨tr, hr⟩; cases hr with | step0 hu _ _ _ => omega | step1 hu _ _ _ => omega
      · by_cases h1 : u = 1
        · subst h1; simp only [Nat.one_ne_zero, ↓reduceIte, true_iff]
          exact ⟨[], .sink1⟩
        · have hu2 : 2 ≤ u := by omega
          simp only [h0, h1, ↓reduceIte, List.any_eq_true, List.mem_attach, true_and,
            Subtype.exists]
          cases hα : α (G.varOf u)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro ⟨v, hv, hacc⟩
              have hlt := G.acyclic0 u v hu2 hv
              simp only [hlt, ↓reduceIte] at hacc
              obtain ⟨tr, htr⟩ := (ih v hlt).mp hacc
              exact ⟨(u, false) :: tr, .step0 hu2 hα hv htr⟩
            · rintro ⟨tr, hr⟩
              cases hr with
              | sink1 => omega
              | step0 _ _ hv htr =>
                  have hlt := G.acyclic0 u _ hu2 hv
                  exact ⟨_, hv, by simp only [hlt, ↓reduceIte]; exact (ih _ hlt).mpr ⟨_, htr⟩⟩
              | step1 _ hα' _ _ => rw [hα] at hα'; cases hα'
          · simp only [↓reduceIte]
            constructor
            · rintro ⟨v, hv, hacc⟩
              have hlt := G.acyclic1 u v hu2 hv
              simp only [hlt, ↓reduceIte] at hacc
              obtain ⟨tr, htr⟩ := (ih v hlt).mp hacc
              exact ⟨(u, true) :: tr, .step1 hu2 hα hv htr⟩
            · rintro ⟨tr, hr⟩
              cases hr with
              | sink1 => omega
              | step0 _ hα' _ _ => rw [hα] at hα'; cases hα'
              | step1 _ _ hv htr =>
                  have hlt := G.acyclic1 u _ hu2 hv
                  exact ⟨_, hv, by simp only [hlt, ↓reduceIte]; exact (ih _ hlt).mpr ⟨_, htr⟩⟩

/-- **Proposition 3.4 (Das–Delkos 2025):** Every positive NBP computes a monotone Boolean
function. -/
theorem GraphNBP.eval_mono_of_isPositive {n : Nat} (G : GraphNBP n) (hpos : G.IsPositive) :
    IsMonotoneFn G.eval := by
  intro α β hle hα
  obtain ⟨tr, htr⟩ := (G.acceptsAt_iff_exists_run α G.root).mp hα
  suffices ∀ u tr, G.Run α u tr → ∃ tr', G.Run β u tr' by
    exact (G.acceptsAt_iff_exists_run β G.root).mpr (this G.root tr htr)
  intro u tr hr
  induction hr with
  | sink1 => exact ⟨[], .sink1⟩
  | step0 hu _ he _ ih =>
      obtain ⟨tr', htr'⟩ := ih
      cases hβ : β (G.varOf _)
      · exact ⟨_, .step0 hu hβ he htr'⟩
      · exact ⟨_, .step1 hu hβ (hpos _ _ hu he) htr'⟩
  | step1 hu hαv he _ ih =>
      obtain ⟨tr', htr'⟩ := ih
      exact ⟨_, .step1 hu (hle _ hαv) he htr'⟩

/-- Read-once predicate for a `GraphNBP`: along every accepting run of `G.posClosure`, no
propositional variable is queried twice. -/
def GraphNBP.IsReadOnce {n : Nat} (G : GraphNBP n) : Prop :=
  ∀ α tr, G.posClosure.Run α G.root tr → (tr.map (fun p => G.varOf p.1)).Nodup

/-- Helper converting a `GraphNBP.Run` in `G` to a run in `G.posClosure` under any `α ≥ β`. -/
private theorem GraphNBP.run_to_posClosure {n : Nat} (G : GraphNBP n) {α β : Assignment n}
    (hle : Assignment.le β α) {u : Nat} {tr : List (Nat × Bool)} (hr : G.Run β u tr) :
    ∃ tr', G.posClosure.Run α u tr' := by
  induction hr with
  | sink1 => exact ⟨[], .sink1⟩
  | step0 hu _ he _ ih =>
      obtain ⟨tr', htr'⟩ := ih
      cases hα : α (G.varOf _)
      · exact ⟨_, .step0 hu hα he htr'⟩
      · exact ⟨_, .step1 hu hα (List.mem_append_left _ he) htr'⟩
  | step1 hu hβv he _ ih =>
      obtain ⟨tr', htr'⟩ := ih
      exact ⟨_, .step1 hu (hle _ hβv) (List.mem_append_right _ he) htr'⟩

/-- Helper extracting a witnessing assignment `β ≤ α` from a read-once accepting run of
`G.posClosure`. -/
private theorem GraphNBP.run_posClosure_to_sub {n : Nat} (G : GraphNBP n) (α : Assignment n) :
    ∀ {u : Nat} {tr : List (Nat × Bool)},
      G.posClosure.Run α u tr →
      (tr.map (fun p => G.varOf p.1)).Nodup →
      ∃ β : Assignment n, Assignment.le β α ∧
        (∀ v : Fin n, v ∉ tr.map (fun p => G.varOf p.1) → β v = false) ∧
        ∃ tr', tr'.map Prod.fst = tr.map Prod.fst ∧ G.Run β u tr' := by
  intro u tr hr hnd
  induction hr with
  | sink1 =>
      exact ⟨fun _ => false, (fun _ h => by cases h), (fun _ _ => rfl), [], rfl, GraphNBP.Run.sink1⟩
  | @step0 u v tr hu _ he _ ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨β, hβle, hβout, tr', htr'eq, htr'⟩ := ih hnd.2
      exact ⟨β, hβle, fun w hw => hβout w (fun hm => hw (List.mem_cons_of_mem _ hm)),
        (u, false) :: tr', by simp [htr'eq],
        GraphNBP.Run.step0 hu (hβout (G.varOf u) hnd.1) he htr'⟩
  | @step1 u v tr hu hα he _ ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨β, hβle, hβout, tr', htr'eq, htr'⟩ := ih hnd.2
      by_cases he0 : v ∈ G.edges0 u
      · exact ⟨β, hβle, fun w hw => hβout w (fun hm => hw (List.mem_cons_of_mem _ hm)),
          (u, false) :: tr', by simp [htr'eq],
          GraphNBP.Run.step0 hu (hβout (G.varOf u) hnd.1) he0 htr'⟩
      · have he1 : v ∈ G.edges1 u := (List.mem_append.mp he).resolve_left he0
        let β' : Assignment n := fun w => if w = G.varOf u then true else β w
        have hβ'le : Assignment.le β' α := by
          intro w hw; dsimp only [β'] at hw
          by_cases hwu : w = G.varOf u
          · subst hwu; exact hα
          · simp only [hwu, ↓reduceIte] at hw; exact hβle w hw
        have hβ'out : ∀ w, w ∉ G.varOf u :: tr.map (fun p => G.varOf p.1) → β' w = false := by
          intro w hw; dsimp only [β']
          have hne : w ≠ G.varOf u := fun h => hw (by subst h; exact List.mem_cons_self)
          simp only [hne, ↓reduceIte]
          exact hβout w (fun hm => hw (List.mem_cons_of_mem _ hm))
        have hdisj : ∀ p ∈ tr', G.varOf p.1 ≠ G.varOf u := by
          intro p hp heq
          have hmem : p.1 ∈ tr.map Prod.fst := by rw [← htr'eq]; exact List.mem_map_of_mem hp
          obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
          exact hnd.1 (List.mem_map.mpr ⟨q, hq, by rw [hqeq, heq]⟩)
        have hcongr : ∀ {a : Nat} {s : List (Nat × Bool)},
            G.Run β a s → (∀ p ∈ s, G.varOf p.1 ≠ G.varOf u) → G.Run β' a s := by
          intro a s has hd
          induction has with
          | sink1 => exact GraphNBP.Run.sink1
          | @step0 a' b' s' ha' hβa hea _ iha =>
              have hne : G.varOf a' ≠ G.varOf u := hd (a', false) List.mem_cons_self
              exact GraphNBP.Run.step0 ha' (by simp [β', hne, hβa]) hea
                (iha (fun p hp => hd p (List.mem_cons_of_mem _ hp)))
          | @step1 a' b' s' ha' hβa hea _ iha =>
              have hne : G.varOf a' ≠ G.varOf u := hd (a', true) List.mem_cons_self
              exact GraphNBP.Run.step1 ha' (by simp [β', hne, hβa]) hea
                (iha (fun p hp => hd p (List.mem_cons_of_mem _ hp)))
        exact ⟨β', hβ'le, hβ'out, (u, true) :: tr', by simp [htr'eq],
          GraphNBP.Run.step1 hu (by simp [β']) he1 (hcongr htr' hdisj)⟩

/-- **Proposition 3.9 (Das–Delkos 2025 / Grigni–Sipser 1990):** For any read-once NBP `G`, its
positive closure `G.posClosure` computes precisely the monotone closure of `G.eval`. -/
theorem GraphNBP.posClosure_eq_monotoneClosure {n : Nat} (G : GraphNBP n) (hro : G.IsReadOnce)
    (α : Assignment n) : G.posClosure.eval α = true ↔ monotoneClosureProp G.eval α := by
  constructor
  · intro hacc
    obtain ⟨tr, htr⟩ := (G.posClosure.acceptsAt_iff_exists_run α G.root).mp hacc
    obtain ⟨β, hle, _, tr', _, htr'⟩ := G.run_posClosure_to_sub α htr (hro α tr htr)
    exact ⟨β, hle, (G.acceptsAt_iff_exists_run β G.root).mpr ⟨tr', htr'⟩⟩
  · rintro ⟨β, hle, hβ⟩
    obtain ⟨tr, htr⟩ := (G.acceptsAt_iff_exists_run β G.root).mp hβ
    obtain ⟨tr', htr'⟩ := G.run_to_posClosure hle htr
    exact (G.posClosure.acceptsAt_iff_exists_run α G.root).mpr ⟨tr', htr'⟩

/-! ## Section 2: Positive `eNDT` Formulas, `PosENDTExtEnv`, & Topological Compiler (`§3.3`) -/

/-- Positive literal `p_v` over `Fin n`. -/
def posLit {n : Nat} (v : Fin n) : Lit n := ⟨v, true⟩

/-- Negative literal `p̄_v` over `Fin n`. -/
def negVarLit {n : Nat} (v : Fin n) : Lit n := ⟨v, false⟩

/-- Evaluating `posLit v` returns `α v`. -/
@[simp] theorem eval_posLit {n : Nat} (α : Assignment n) (v : Fin n) :
    (posLit v).eval α = α v := by
  simp [posLit, Lit.eval]

/-- Evaluating `negVarLit v` returns `!(α v)`. -/
@[simp] theorem eval_negVarLit {n : Nat} (α : Assignment n) (v : Fin n) :
    (negVarLit v).eval α = !(α v) := by
  simp [negVarLit, Lit.eval]

/-- Positive decision formula `A p (A ∨ B)` in `ENDTForm n` (`Definition 3.12`). -/
def pdecForm {n : Nat} (A : ENDTForm n) (v : Fin n) (B : ENDTForm n) : ENDTForm n :=
  .ite A (posLit v) (.or A B)

/-- Positive-shape decision formula `A l (A ∨ B)` over an arbitrary literal `l : Lit n` (used for
`eLNDT+_-` in Section 6.2). -/
def pdecLitForm {n : Nat} (A : ENDTForm n) (l : Lit n) (B : ENDTForm n) : ENDTForm n :=
  .ite A l (.or A B)

/-- Positive conjunction encoding `0 p (0 ∨ B)` (`p ∧ B`) in `ENDTForm n` (`Proposition 3.17`). -/
def posConjForm {n : Nat} (v : Fin n) (B : ENDTForm n) : ENDTForm n :=
  pdecForm (.const false) v B

/-- Syntactic size of `pdecForm A v B`. -/
theorem size_pdecForm {n : Nat} (A : ENDTForm n) (v : Fin n) (B : ENDTForm n) :
    (pdecForm A v B).size = A.size + (A.size + B.size + 1) + 1 := rfl

/-- Syntactic size of `posConjForm v B`. -/
theorem size_posConjForm {n : Nat} (v : Fin n) (B : ENDTForm n) :
    (posConjForm v B).size = B.size + 4 := by
  simp only [posConjForm, pdecForm, ENDTForm.size]; omega

/-- Syntactic positivity predicate on `ENDTForm n` (`Definition 3.12`): only constants, positive
propositional variables, extension variables, disjunctions, and positive decisions `A p (A ∨ B)`. -/
def isPosENDT {n : Nat} : ENDTForm n → Bool
  | .const _ => true
  | .atom p => p.sign
  | .ext _ => true
  | .or A B => isPosENDT A && isPosENDT B
  | .ite A p (.or A' B) => p.sign && decide (A = A') && isPosENDT A && isPosENDT B
  | .ite _ _ _ => false

/-- Syntactic positive-shape predicate allowing negative literals (`eLNDT+_-`, `§6.2`): identical to
`isPosENDT`, except atoms and decision variables may carry either sign. -/
def isPosNegENDT {n : Nat} : ENDTForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .ext _ => true
  | .or A B => isPosNegENDT A && isPosNegENDT B
  | .ite A _ (.or A' B) => decide (A = A') && isPosNegENDT A && isPosNegENDT B
  | .ite _ _ _ => false

/-- Every positive `ENDTForm` satisfies `isPosNegENDT`. -/
theorem isPosNegENDT_of_isPosENDT {n : Nat} :
    ∀ A : ENDTForm n, isPosENDT A = true → isPosNegENDT A = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext _, _ => rfl
  | .or A B, h => by
      simp only [isPosENDT, isPosNegENDT, Bool.and_eq_true] at h ⊢
      exact ⟨isPosNegENDT_of_isPosENDT A h.1, isPosNegENDT_of_isPosENDT B h.2⟩
  | .ite A p (.or A' B), h => by
      simp only [isPosENDT, isPosNegENDT, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1.2, isPosNegENDT_of_isPosENDT A h.1.2⟩, isPosNegENDT_of_isPosENDT B h.2⟩
  | .ite _ _ (.const _), h => by cases h
  | .ite _ _ (.atom _), h => by cases h
  | .ite _ _ (.ext _), h => by cases h
  | .ite _ _ (.ite _ _ _), h => by cases h

/-- `pdecForm A v B` is positive whenever `A` and `B` are positive. -/
theorem isPosENDT_pdecForm {n : Nat} {A B : ENDTForm n} (v : Fin n)
    (hA : isPosENDT A = true) (hB : isPosENDT B = true) :
    isPosENDT (pdecForm A v B) = true := by
  simp [pdecForm, isPosENDT, posLit, hA, hB]

/-- `pdecLitForm A l B` satisfies `isPosNegENDT` whenever `A` and `B` do. -/
theorem isPosNegENDT_pdecLitForm {n : Nat} {A B : ENDTForm n} (l : Lit n)
    (hA : isPosNegENDT A = true) (hB : isPosNegENDT B = true) :
    isPosNegENDT (pdecLitForm A l B) = true := by
  simp [pdecLitForm, isPosNegENDT, hA, hB]

/-- `posConjForm v B` is positive whenever `B` is positive. -/
theorem isPosENDT_posConjForm {n : Nat} (v : Fin n) {B : ENDTForm n}
    (hB : isPosENDT B = true) : isPosENDT (posConjForm v B) = true :=
  isPosENDT_pdecForm v rfl hB

/-- `extVarsLt` characterization for `pdecForm`. -/
theorem extVarsLt_pdecForm {n : Nat} {bound : Nat} {A B : ENDTForm n} (v : Fin n)
    (hA : A.extVarsLt bound = true) (hB : B.extVarsLt bound = true) :
    (pdecForm A v B).extVarsLt bound = true := by
  simp [pdecForm, ENDTForm.extVarsLt, hA, hB]

/-- `extVarsLt` characterization for `posConjForm`. -/
theorem extVarsLt_posConjForm {n : Nat} {bound : Nat} (v : Fin n) {B : ENDTForm n}
    (hB : B.extVarsLt bound = true) : (posConjForm v B).extVarsLt bound = true :=
  extVarsLt_pdecForm v rfl hB

/-- Semantics of `pdecForm A v B`: equivalent to `A ∨ (p_v ∧ B)`. -/
theorem evalWith_pdecForm {n : Nat} (α : Assignment n) (ρe : Nat → Bool)
    (A : ENDTForm n) (v : Fin n) (B : ENDTForm n) :
    (pdecForm A v B).evalWith α ρe = (A.evalWith α ρe || (α v && B.evalWith α ρe)) := by
  dsimp only [pdecForm, ENDTForm.evalWith]
  rw [eval_posLit]
  cases α v <;> simp

/-- Semantics of `posConjForm v B`: equivalent to `p_v ∧ B`. -/
theorem evalWith_posConjForm {n : Nat} (α : Assignment n) (ρe : Nat → Bool)
    (v : Fin n) (B : ENDTForm n) :
    (posConjForm v B).evalWith α ρe = (α v && B.evalWith α ρe) := by
  simp [posConjForm, evalWith_pdecForm, ENDTForm.evalWith]

/-- Monotonicity of `ENDTForm.evalWith` for positive formulas under monotone extension valuations. -/
theorem evalWith_mono_of_isPosENDT {n : Nat} {α β : Assignment n}
    {ρ₁ ρ₂ : Nat → Bool} (hαβ : Assignment.le α β)
    (hρ : ∀ i, ρ₁ i = true → ρ₂ i = true) :
    ∀ A : ENDTForm n, isPosENDT A = true → A.evalWith α ρ₁ = true → A.evalWith β ρ₂ = true
  | .const true, _, _ => rfl
  | .const false, _, h => by cases h
  | .atom ⟨v, true⟩, _, h => by
      simp only [ENDTForm.evalWith, Lit.eval, beq_true] at h ⊢; exact hαβ v h
  | .atom ⟨_, false⟩, hp, _ => by cases hp
  | .ext i, _, h => hρ i h
  | .or A B, hp, h => by
      simp only [isPosENDT, Bool.and_eq_true] at hp
      simp only [ENDTForm.evalWith, Bool.or_eq_true] at h ⊢
      exact h.elim (fun h1 => Or.inl (evalWith_mono_of_isPosENDT hαβ hρ A hp.1 h1))
        (fun h2 => Or.inr (evalWith_mono_of_isPosENDT hαβ hρ B hp.2 h2))
  | .ite A ⟨v, true⟩ (.or A' B), hp, h => by
      simp only [isPosENDT, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨⟨_, rfl⟩, hAp⟩, hBp⟩ := hp
      change (pdecForm A v B).evalWith α ρ₁ = true at h
      change (pdecForm A v B).evalWith β ρ₂ = true
      rw [evalWith_pdecForm] at h ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with hA | ⟨hv, hB⟩
      · exact Or.inl (evalWith_mono_of_isPosENDT hαβ hρ A hAp hA)
      · exact Or.inr ⟨hαβ v hv, evalWith_mono_of_isPosENDT hαβ hρ B hBp hB⟩
  | .ite _ ⟨_, false⟩ (.or _ _), hp, _ => by simp [isPosENDT] at hp
  | .ite _ _ (.const _), hp, _ => by cases hp
  | .ite _ _ (.atom _), hp, _ => by cases hp
  | .ite _ _ (.ext _), hp, _ => by cases hp
  | .ite _ _ (.ite _ _ _), hp, _ => by cases hp

/-- Positive acyclic extension environment `{e_i ↔ A_i}_{i < m}` (`Definition 3.12`). -/
structure PosENDTExtEnv (n : Nat) where
  env : ENDTExtEnv n
  pos : env.defs.all isPosENDT = true
  deriving DecidableEq, Repr

/-- Empty positive extension environment. -/
def PosENDTExtEnv.empty (n : Nat) : PosENDTExtEnv n :=
  ⟨⟨[], rfl⟩, rfl⟩

/-- Syntactic size of a `PosENDTExtEnv n`. -/
def PosENDTExtEnv.size {n : Nat} (env : PosENDTExtEnv n) : Nat :=
  env.env.size

/-- Every definition in a `PosENDTExtEnv` is positive. -/
theorem PosENDTExtEnv.def_isPosENDT {n : Nat} (env : PosENDTExtEnv n) {i : Nat}
    {A : ENDTForm n} (hdef : env.env.defs[i]? = some A) : isPosENDT A = true :=
  (List.all_eq_true.mp env.pos) A (List.mem_of_getElem? hdef)

/-- Appending one positive acyclic definition to a `PosENDTExtEnv n`. -/
def PosENDTExtEnv.push {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hpos : isPosENDT A = true) (hlt : A.extVarsLt env.env.defs.length = true) :
    PosENDTExtEnv n where
  env :=
    { defs := env.env.defs ++ [A]
      acyclic := by
        rw [acyclicENDTDefs_iff]
        intro i X hX
        by_cases hi : i < env.env.defs.length
        · rw [List.getElem?_append_left hi] at hX
          exact (acyclicENDTDefs_iff env.env.defs).mp env.env.acyclic i X hX
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hX
          cases hk : i - env.env.defs.length with
          | zero =>
              simp [hk] at hX; subst hX
              rwa [show i = env.env.defs.length by omega]
          | succ _ => simp [hk] at hX }
  pos := by
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨env.pos, hpos⟩

/-- Size update for `PosENDTExtEnv.push`. -/
theorem PosENDTExtEnv.push_size {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hpos : isPosENDT A = true) (hlt : A.extVarsLt env.env.defs.length = true) :
    (env.push A hpos hlt).size = env.size + A.size + 1 := by
  simp only [PosENDTExtEnv.size, ENDTExtEnv.size, PosENDTExtEnv.push, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Length update for `PosENDTExtEnv.push`. -/
theorem PosENDTExtEnv.push_length {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hpos : isPosENDT A = true) (hlt : A.extVarsLt env.env.defs.length = true) :
    (env.push A hpos hlt).env.defs.length = env.env.defs.length + 1 := by
  simp [PosENDTExtEnv.push]

/-- Prefix extension relation between `PosENDTExtEnv`s. -/
def PosENDTExtEnv.Extends {n : Nat} (env₁ env₂ : PosENDTExtEnv n) : Prop :=
  ∃ extra, env₂.env.defs = env₁.env.defs ++ extra

/-- Reflexivity of `PosENDTExtEnv.Extends`. -/
theorem PosENDTExtEnv.Extends.refl {n : Nat} (env : PosENDTExtEnv n) : env.Extends env :=
  ⟨[], by simp⟩

/-- Transitivity of `PosENDTExtEnv.Extends`. -/
theorem PosENDTExtEnv.Extends.trans {n : Nat} {e₁ e₂ e₃ : PosENDTExtEnv n}
    (h1 : e₁.Extends e₂) (h2 : e₂.Extends e₃) : e₁.Extends e₃ := by
  obtain ⟨x1, hx1⟩ := h1; obtain ⟨x2, hx2⟩ := h2
  exact ⟨x1 ++ x2, by rw [hx2, hx1, List.append_assoc]⟩

/-- `PosENDTExtEnv.push` extends the original environment. -/
theorem PosENDTExtEnv.push_extends {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hpos : isPosENDT A = true) (hlt : A.extVarsLt env.env.defs.length = true) :
    env.Extends (env.push A hpos hlt) := ⟨[A], rfl⟩

/-- Length monotonicity under `PosENDTExtEnv.Extends`. -/
theorem PosENDTExtEnv.Extends.length_le {n : Nat} {e₁ e₂ : PosENDTExtEnv n}
    (h : e₁.Extends e₂) : e₁.env.defs.length ≤ e₂.env.defs.length := by
  obtain ⟨ex, hex⟩ := h; rw [hex, List.length_append]; omega

/-- Definition lookup preservation under `PosENDTExtEnv.Extends`. -/
theorem PosENDTExtEnv.Extends.getElem?_eq {n : Nat} {e₁ e₂ : PosENDTExtEnv n}
    (h : e₁.Extends e₂) {i : Nat} {A : ENDTForm n} (hdef : e₁.env.defs[i]? = some A) :
    e₂.env.defs[i]? = some A := by
  obtain ⟨ex, hex⟩ := h; rw [hex]
  exact getElem?_append_left_some hdef

/-- Appending new definitions on the right preserves `evalENDTExtVal` on all earlier indices. -/
theorem evalENDTExtVal_append {n : Nat} (α : Assignment n) (d₁ d₂ : List (ENDTForm n)) :
    ∀ i < d₁.length, evalENDTExtVal α (d₁ ++ d₂) i = evalENDTExtVal α d₁ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rw [evalENDTExtVal.eq_def, evalENDTExtVal.eq_def, List.getElem?_append_left hi]
      cases hdef : d₁[i]? with
      | none => rfl
      | some A =>
          have hcongr : ∀ X : ENDTForm n,
              X.evalWith α (fun j => if j < i then evalENDTExtVal α (d₁ ++ d₂) j else false) =
              X.evalWith α (fun j => if j < i then evalENDTExtVal α d₁ j else false) := by
            intro X
            induction X with
            | const _ => rfl
            | atom _ => rfl
            | ext j =>
                dsimp only [ENDTForm.evalWith]
                split
                · rename_i hj; exact ih j hj (Nat.lt_trans hj hi)
                · rfl
            | ite lo _ hi' ihl ihr => dsimp only [ENDTForm.evalWith]; rw [ihl, ihr]
            | or A B ihl ihr => dsimp only [ENDTForm.evalWith]; rw [ihl, ihr]
          exact hcongr A

/-- **Proposition 3.14 (Das–Delkos 2025):** Under any positive extension environment `env`, every
positive `ENDTForm` computes a monotone Boolean function. -/
theorem eval_mono_of_isPosENDT {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hpos : isPosENDT A = true) : IsMonotoneFn (fun α => A.eval env.env α) := by
  intro α β hle hα
  have hExt : ∀ i, evalENDTExtVal α env.env.defs i = true → evalENDTExtVal β env.env.defs i = true := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        rw [evalENDTExtVal.eq_def] at hi ⊢
        cases hdef : env.env.defs[i]? with
        | none => rw [hdef] at hi; cases hi
        | some D =>
            rw [hdef] at hi
            refine evalWith_mono_of_isPosENDT hle ?_ D (env.def_isPosENDT hdef) hi
            intro j hj
            split at hj
            · rename_i hlt; simp only [hlt, ↓reduceIte]; exact ih j hlt hj
            · cases hj
  exact evalWith_mono_of_isPosENDT hle hExt A hpos hα

/-! ### Topological-Sort Flat-`Nat` Compiler for Named Extension DAGs -/

/-- Extended `eNDT` formula parameterized by arbitrary extension variable keys `Key`. -/
inductive NamedENDTForm (Key : Type) (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | ext (k : Key)
  | ite (lo : NamedENDTForm Key n) (p : Lit n) (hi : NamedENDTForm Key n)
  | or (A B : NamedENDTForm Key n)
  deriving DecidableEq, Repr

/-- Collect all extension keys occurring in a `NamedENDTForm`. -/
def NamedENDTForm.extKeys {Key : Type} {n : Nat} : NamedENDTForm Key n → List Key
  | .const _ => []
  | .atom _ => []
  | .ext k => [k]
  | .ite lo _ hi => lo.extKeys ++ hi.extKeys
  | .or A B => A.extKeys ++ B.extKeys

/-- Positivity predicate on `NamedENDTForm`. -/
def NamedENDTForm.isPositive {Key : Type} {n : Nat} [DecidableEq Key] :
    NamedENDTForm Key n → Bool
  | .const _ => true
  | .atom p => p.sign
  | .ext _ => true
  | .or A B => A.isPositive && B.isPositive
  | .ite A p (.or A' B) => p.sign && decide (A = A') && A.isPositive && B.isPositive
  | .ite _ _ _ => false

/-- Compile a `NamedENDTForm` into a flat-`Nat` `ENDTForm` via an index lookup map `idxOf`. -/
def NamedENDTForm.compile {Key : Type} {n : Nat} (idxOf : Key → Nat) :
    NamedENDTForm Key n → ENDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ext k => .ext (idxOf k)
  | .ite lo p hi => .ite (lo.compile idxOf) p (hi.compile idxOf)
  | .or A B => .or (A.compile idxOf) (B.compile idxOf)

/-- Evaluation of a `NamedENDTForm` given assignment `α` and key valuation `ρk`. -/
def NamedENDTForm.evalWith {Key : Type} {n : Nat} (α : Assignment n) (ρk : Key → Bool) :
    NamedENDTForm Key n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .ext k => ρk k
  | .ite lo p hi => if p.eval α then hi.evalWith α ρk else lo.evalWith α ρk
  | .or A B => A.evalWith α ρk || B.evalWith α ρk

/-- `NamedENDTForm.compile` preserves positivity. -/
theorem NamedENDTForm.isPositive_compile {Key : Type} {n : Nat} [DecidableEq Key]
    (idxOf : Key → Nat) :
    ∀ A : NamedENDTForm Key n, A.isPositive = true → isPosENDT (A.compile idxOf) = true
  | .const _, _ => rfl
  | .atom _, h => h
  | .ext _, _ => rfl
  | .or A B, h => by
      simp only [NamedENDTForm.isPositive, NamedENDTForm.compile, isPosENDT,
        Bool.and_eq_true] at h ⊢
      exact ⟨NamedENDTForm.isPositive_compile idxOf A h.1,
        NamedENDTForm.isPositive_compile idxOf B h.2⟩
  | .ite A p (.or A' B), h => by
      simp only [NamedENDTForm.isPositive, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hp, rfl⟩, hA⟩, hB⟩ := h
      simp only [NamedENDTForm.compile, isPosENDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hp, trivial⟩, NamedENDTForm.isPositive_compile idxOf A hA⟩,
        NamedENDTForm.isPositive_compile idxOf B hB⟩
  | .ite _ _ (.const _), h => by cases h
  | .ite _ _ (.atom _), h => by cases h
  | .ite _ _ (.ext _), h => by cases h
  | .ite _ _ (.ite _ _ _), h => by cases h

/-- If every key in `A.extKeys` maps below `bound`, then `(A.compile idxOf).extVarsLt bound = true`. -/
theorem NamedENDTForm.extVarsLt_compile {Key : Type} {n : Nat} (idxOf : Key → Nat) (bound : Nat) :
    ∀ A : NamedENDTForm Key n, (∀ k ∈ A.extKeys, idxOf k < bound) →
      (A.compile idxOf).extVarsLt bound = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext k, h => decide_eq_true (h k List.mem_cons_self)
  | .ite lo _ hi, h => by
      simp only [NamedENDTForm.compile, ENDTForm.extVarsLt, Bool.and_eq_true]
      exact ⟨lo.extVarsLt_compile idxOf bound (fun k hk => h k (List.mem_append_left _ hk)),
        hi.extVarsLt_compile idxOf bound (fun k hk => h k (List.mem_append_right _ hk))⟩
  | .or A B, h => by
      simp only [NamedENDTForm.compile, ENDTForm.extVarsLt, Bool.and_eq_true]
      exact ⟨A.extVarsLt_compile idxOf bound (fun k hk => h k (List.mem_append_left _ hk)),
        B.extVarsLt_compile idxOf bound (fun k hk => h k (List.mem_append_right _ hk))⟩

/-- `NamedENDTForm.compile` preserves evaluation under `ρk k = ρe (idxOf k)`. -/
theorem NamedENDTForm.evalWith_compile {Key : Type} {n : Nat} (α : Assignment n)
    (idxOf : Key → Nat) (ρe : Nat → Bool) :
    ∀ A : NamedENDTForm Key n,
      (A.compile idxOf).evalWith α ρe = A.evalWith α (fun k => ρe (idxOf k))
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo p hi => by
      dsimp only [NamedENDTForm.compile, ENDTForm.evalWith, NamedENDTForm.evalWith]
      rw [lo.evalWith_compile α idxOf ρe, hi.evalWith_compile α idxOf ρe]
  | .or A B => by
      dsimp only [NamedENDTForm.compile, ENDTForm.evalWith, NamedENDTForm.evalWith]
      rw [A.evalWith_compile α idxOf ρe, B.evalWith_compile α idxOf ρe]

/-- Named extension axiom `key ↔ rhs`. -/
structure NamedExtDef (Key : Type) (n : Nat) where
  key : Key
  rhs : NamedENDTForm Key n
  deriving DecidableEq, Repr

/-- Position lookup in a key list (`0`-indexed, returning `xs.length` if absent). -/
def keyPos {Key : Type} [DecidableEq Key] (xs : List Key) (k : Key) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => if x = k then 0 else keyPos rest k + 1

/-- If `k ∈ xs`, then `keyPos xs k < xs.length` and `xs[keyPos xs k]? = some k`. -/
theorem keyPos_spec {Key : Type} [DecidableEq Key] :
    ∀ (xs : List Key) (k : Key), k ∈ xs →
      keyPos xs k < xs.length ∧ xs[keyPos xs k]? = some k
  | [], _, h => by cases h
  | x :: rest, k, h => by
      dsimp only [keyPos]
      by_cases hxk : x = k
      · subst hxk; simp [List.getElem?_cons_zero]
      · simp only [hxk, ↓reduceIte, List.length_cons, List.getElem?_cons_succ]
        have hmem : k ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hxk)
        obtain ⟨hlt, hget⟩ := keyPos_spec rest k hmem
        exact ⟨by omega, hget⟩

/-- Appending on the right preserves `keyPos` for all keys already in `xs`. -/
theorem keyPos_append_left {Key : Type} [DecidableEq Key] :
    ∀ (xs ys : List Key) (k : Key), k ∈ xs → keyPos (xs ++ ys) k = keyPos xs k
  | [], _, _, h => by cases h
  | x :: rest, ys, k, h => by
      dsimp only [List.cons_append, keyPos]
      by_cases hxk : x = k
      · simp [hxk]
      · simp only [hxk, ↓reduceIte]
        have hmem : k ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hxk)
        rw [keyPos_append_left rest ys k hmem]

/-- Extract the first element matching predicate `p`, returning `(elem, remaining)`. -/
def extractFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
      if p x then some (x, xs)
      else match extractFirst p xs with
        | none => none
        | some (y, rest) => some (y, x :: rest)

/-- Specification of `extractFirst`: matched element satisfies `p`, shrinks length by `1`, and
preserves membership. -/
theorem extractFirst_spec {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {y : α} {rest : List α}, extractFirst p xs = some (y, rest) →
      p y = true ∧ y ∈ xs ∧ rest.length + 1 = xs.length ∧ ∀ z ∈ rest, z ∈ xs := by
  intro xs
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
      intro y rest h
      dsimp only [extractFirst] at h
      split at h
      · rename_i hpx; cases h
        exact ⟨hpx, List.mem_cons_self, rfl, fun z hz => List.mem_cons_of_mem _ hz⟩
      · cases he : extractFirst p xs with
        | none => rw [he] at h; cases h
        | some yr =>
            rw [he] at h; cases h
            obtain ⟨hpy, hym, hlen, hsub⟩ := ih he
            refine ⟨hpy, List.mem_cons_of_mem _ hym, by simp [hlen], fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub z hz')

/-- Kahn topological-sort loop compiling unordered `NamedExtDef`s into a flat ordered list of
`(Key × ENDTForm n)` pairs. Fails closed (`none`) on cycles or unresolved dependencies. -/
def topoPeelAux {Key : Type} {n : Nat} [DecidableEq Key] :
    List Key → List (NamedExtDef Key n) → Option (List (Key × ENDTForm n))
  | _, [] => some []
  | placed, rem =>
      let ready (d : NamedExtDef Key n) : Bool :=
        d.rhs.extKeys.all (fun k => decide (k ∈ placed))
      match h : extractFirst ready rem with
      | none => none
      | some (d, rest) =>
          have _hlt : rest.length < rem.length := by
            have := (extractFirst_spec ready h).2.2.1; omega
          match topoPeelAux (placed ++ [d.key]) rest with
          | none => none
          | some tail => some ((d.key, d.rhs.compile (keyPos placed)) :: tail)
termination_by _ rem => rem.length

/-- Invariant for `topoPeelAux`: every compiled definition `i` uses only ext indices `< placed.length + i`,
preserves positivity when all input `rhs` are positive, and records key-to-source alignment. -/
private theorem topoPeelAux_spec {Key : Type} {n : Nat} [DecidableEq Key] :
    ∀ (rem : List (NamedExtDef Key n)) (placed : List Key) (out : List (Key × ENDTForm n)),
      topoPeelAux placed rem = some out →
      acyclicENDTDefsAux placed.length (out.map Prod.snd) = true ∧
      ((∀ d ∈ rem, d.rhs.isPositive = true) → (out.map Prod.snd).all isPosENDT = true) ∧
      out.length = rem.length := by
  intro rem
  induction hlen : rem.length using Nat.strongRecOn generalizing rem with
  | ind m ih =>
      intro placed out hout
      cases rem with
      | nil =>
          rw [topoPeelAux.eq_def] at hout; cases hout
          exact ⟨(acyclicENDTDefsAux_iff placed.length []).mpr (fun _ _ h => by cases h),
            fun _ => rfl, by simp at hlen; omega⟩
      | cons d0 ds =>
          rw [topoPeelAux.eq_def] at hout
          dsimp only at hout
          cases hex : extractFirst
              (fun d : NamedExtDef Key n => d.rhs.extKeys.all (fun k => decide (k ∈ placed)))
              (d0 :: ds) with
          | none => rw [hex] at hout; cases hout
          | some dr =>
              rw [hex] at hout
              rcases dr with ⟨d, rest⟩
              dsimp only at hout
              obtain ⟨hready, hdmem, hrlen, hsub⟩ := extractFirst_spec
                (fun d : NamedExtDef Key n => d.rhs.extKeys.all (fun k => decide (k ∈ placed)))
                hex
              cases htail : topoPeelAux (placed ++ [d.key]) rest with
              | none => rw [htail] at hout; cases hout
              | some tail =>
                  rw [htail] at hout; cases hout
                  have hlt : rest.length < m := by omega
                  obtain ⟨hacyc_t, hpos_t, hlen_t⟩ := ih rest.length hlt rest rfl
                    (placed ++ [d.key]) tail htail
                  have hd_lt : (d.rhs.compile (keyPos placed)).extVarsLt placed.length = true := by
                    apply d.rhs.extVarsLt_compile
                    intro k hk
                    have hkm : k ∈ placed := of_decide_eq_true (List.all_eq_true.mp hready k hk)
                    exact (keyPos_spec placed k hkm).1
                  have hacyc_all : acyclicENDTDefsAux placed.length
                      ((d.rhs.compile (keyPos placed)) :: tail.map Prod.snd) = true := by
                    change ((d.rhs.compile (keyPos placed)).extVarsLt placed.length &&
                      acyclicENDTDefsAux (placed.length + 1) (tail.map Prod.snd)) = true
                    rw [List.length_append, List.length_singleton] at hacyc_t
                    rw [hd_lt, hacyc_t]; rfl
                  refine ⟨by simpa using hacyc_all, ?_, by simp [hlen_t]; omega⟩
                  intro hallpos
                  simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
                  exact ⟨NamedENDTForm.isPositive_compile _ d.rhs (hallpos d hdmem),
                    hpos_t (fun z hz => hallpos z (hsub z hz))⟩

/-- Fail-closed Kahn topological compiler from an unordered finite DAG of `NamedExtDef`s to a flat
`ENDTExtEnv n` and topological key ordering. Returns `none` iff a cycle or dangling key exists. -/
def topoCompileNamedExtEnv {Key : Type} {n : Nat} [DecidableEq Key]
    (defs : List (NamedExtDef Key n)) : Option (ENDTExtEnv n × List Key) :=
  match h : topoPeelAux [] defs with
  | none => none
  | some out =>
      some (⟨out.map Prod.snd, (topoPeelAux_spec defs [] out h).1⟩, out.map Prod.fst)

/-- If all named definitions are positive and `topoCompileNamedExtEnv` succeeds, the compiled
environment is a valid `PosENDTExtEnv n`. -/
theorem topoCompileNamedExtEnv_pos {Key : Type} {n : Nat} [DecidableEq Key]
    (defs : List (NamedExtDef Key n)) (hpos : ∀ d ∈ defs, d.rhs.isPositive = true)
    {env : ENDTExtEnv n} {order : List Key}
    (hcomp : topoCompileNamedExtEnv defs = some (env, order)) :
    env.defs.all isPosENDT = true := by
  unfold topoCompileNamedExtEnv at hcomp
  split at hcomp
  · cases hcomp
  · rename_i out hout
    simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
    rcases hcomp with ⟨rfl, _⟩
    exact (topoPeelAux_spec defs [] out hout).2.1 hpos

/-- Explicit witness of the extension-ordering stage-inversion hazard (Das–Delkos Remark 6.10):
when `e_0` has a threshold-decision body depending on `t` (`stage 1`) and `e_1 := e_0 ∨ p_1` has
outer positive syntax (`naive stage 0`), placing `e_1` before `e_0` violates `acyclicENDTDefs`,
whereas `topoCompileNamedExtEnv` compiles the same unordered DAG cleanly into a valid positive
flat-`Nat` `ENDTExtEnv`. -/
theorem dd25_e1_stage_inversion_witness :
    let e0Naive : ENDTForm 2 := pdecForm (.const false) ⟨0, by omega⟩ (.atom (posLit ⟨0, by omega⟩))
    let e1Naive : ENDTForm 2 := .or (.ext 1) (.atom (posLit ⟨1, by omega⟩))
    acyclicENDTDefs [e1Naive, e0Naive] = false ∧
    let namedDefs : List (NamedExtDef Nat 2) :=
      [ ⟨1, .or (.ext 0) (.atom (posLit ⟨1, by omega⟩))⟩,
        ⟨0, .ite (.const false) (posLit ⟨0, by omega⟩)
              (.or (.const false) (.atom (posLit ⟨0, by omega⟩)))⟩ ]
    ∃ env order, topoCompileNamedExtEnv namedDefs = some (env, order) ∧
      order = [0, 1] ∧ env.defs.all isPosENDT = true := by
  refine ⟨by decide, ?_⟩
  let d1 : NamedExtDef Nat 2 := ⟨1, .or (.ext 0) (.atom (posLit ⟨1, by omega⟩))⟩
  let d0 : NamedExtDef Nat 2 :=
    ⟨0, .ite (.const false) (posLit ⟨0, by omega⟩)
          (.or (.const false) (.atom (posLit ⟨0, by omega⟩)))⟩
  let namedDefs : List (NamedExtDef Nat 2) := [d1, d0]
  have hex1 : extractFirst
      (fun d : NamedExtDef Nat 2 => d.rhs.extKeys.all (fun k => decide (k ∈ ([] : List Nat))))
      [d1, d0] = some (d0, [d1]) := by decide
  have hex2 : extractFirst
      (fun d : NamedExtDef Nat 2 => d.rhs.extKeys.all (fun k => decide (k ∈ [0])))
      [d1] = some (d1, []) := by decide
  have hpeel : topoPeelAux [] namedDefs =
      some [(0, pdecForm (.const false) ⟨0, by omega⟩ (.atom (posLit ⟨0, by omega⟩))),
            (1, .or (.ext 0) (.atom (posLit ⟨1, by omega⟩)))] := by
    change topoPeelAux [] [d1, d0] = _
    rw [topoPeelAux.eq_def]; dsimp only; rw [hex1]; dsimp only
    rw [topoPeelAux.eq_def]; simp only [List.nil_append]; rw [show d0.key = 0 from rfl]; rw [hex2]
    dsimp only; rw [topoPeelAux.eq_def]; rfl
  have hcomp : ∃ env order, topoCompileNamedExtEnv namedDefs = some (env, order) ∧
      order = [0, 1] ∧ env.defs.all isPosENDT = true := by
    unfold topoCompileNamedExtEnv
    split
    · rename_i hnone; rw [hpeel] at hnone; cases hnone
    · rename_i out hout
      rw [hpeel, Option.some.injEq] at hout; subst hout
      exact ⟨_, _, rfl, rfl, by simp [isPosENDT, pdecForm, posLit]⟩
  exact hcomp

/-! ## Section 3: `PosLNDT` / `PosELNDT` (`eLNDT+`), Live `ELNDT` Bridge, & Completeness (`§3.4`) -/

/-- Single inference step in DAG-like `eLNDT+` (`Definition 3.16`): strictly positive atomic `axId`,
`axFalse`, `axTrue`, `struct`, positive `cut`, positive decision rules `pdecL`/`pdecR` (Eq. 3.1),
disjunction rules `orL`/`orR`, and extension unfolding rules `extL`/`extR`. -/
inductive PosELNDTStep (n : Nat) where
  | axId (p : Fin n) (S : BDKSeq (ENDTForm n))
  | axFalse (S : BDKSeq (ENDTForm n))
  | axTrue (S : BDKSeq (ENDTForm n))
  | struct (i : Nat) (S : BDKSeq (ENDTForm n))
  | cut (i₁ i₂ : Nat) (A : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | pdecL (i₁ i₂ : Nat) (A B : ENDTForm n) (p : Fin n) (S : BDKSeq (ENDTForm n))
  | pdecR (i₁ i₂ : Nat) (A B : ENDTForm n) (p : Fin n) (S : BDKSeq (ENDTForm n))
  | orL (i₁ i₂ : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | orR (i : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | extL (k i : Nat) (S : BDKSeq (ENDTForm n))
  | extR (k i : Nat) (S : BDKSeq (ENDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of a `PosELNDTStep`. -/
def PosELNDTStep.sequent {n : Nat} : PosELNDTStep n → BDKSeq (ENDTForm n)
  | .axId _ S | .axFalse S | .axTrue S | .struct _ S | .cut _ _ _ S
  | .pdecL _ _ _ _ _ S | .pdecR _ _ _ _ _ S | .orL _ _ _ _ S | .orR _ _ _ S
  | .extL _ _ S | .extR _ _ S => S

/-- Cut-freeness predicate for a `PosELNDTStep`. -/
def PosELNDTStep.isCutFree {n : Nat} : PosELNDTStep n → Bool
  | .cut _ _ _ _ => false
  | _ => true

/-- Positivity and extension-scope well-formedness check for a sequent under `env`. -/
def posSeqWF {n : Nat} (env : PosENDTExtEnv n) (S : BDKSeq (ENDTForm n)) : Bool :=
  S.allForm isPosENDT && S.allForm (ENDTForm.extVarsLt env.env.defs.length)

/-- Decidable local validity check for a `PosELNDTStep` under `env`. Every step enforces full
positivity and extension-scope well-formedness on its conclusion (and cut formula). -/
def PosELNDTStep.isValid {n : Nat} (env : PosENDTExtEnv n) (prev : List (BDKSeq (ENDTForm n)))
    (s : PosELNDTStep n) : Bool :=
  posSeqWF env s.sequent &&
  match s with
  | .axId p S => decide (.atom (posLit p) ∈ S.ant) && decide (.atom (posLit p) ∈ S.suc)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      isPosENDT A && A.extVarsLt env.env.defs.length &&
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .pdecL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (pdecForm A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (.atom (posLit p) :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .pdecR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (pdecForm A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom (posLit p) :: S.suc) &&
          listSubBool S₂.ant S.ant && listSubBool S₂.suc (A :: B :: S.suc)
      | _, _ => false
  | .orL i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.or A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .orR i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.or A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: B :: S.suc)
      | none => false
  | .extL k i S =>
      match prev[k]?, env.env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc
      | _, _ => false
  | .extR k i S =>
      match prev[k]?, env.env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc)
      | _, _ => false

/-- Sequential validity checker for a list of `PosELNDTStep`s under `env`. -/
def posELNDTStepsValid {n : Nat} (env : PosENDTExtEnv n) :
    List (BDKSeq (ENDTForm n)) → List (PosELNDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid env prev && posELNDTStepsValid env (prev ++ [s.sequent]) ss

/-- Appending two step lists distributes `posELNDTStepsValid`. -/
theorem posELNDTStepsValid_append {n : Nat} (env : PosENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (s₁ s₂ : List (PosELNDTStep n)) :
    posELNDTStepsValid env prev (s₁ ++ s₂) =
      (posELNDTStepsValid env prev s₁ &&
        posELNDTStepsValid env (prev ++ s₁.map PosELNDTStep.sequent) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [posELNDTStepsValid]
  | cons hd tl ih =>
      simp only [List.cons_append, posELNDTStepsValid, List.map_cons, ih, Bool.and_assoc]
      rw [List.append_assoc, List.singleton_append]

/-- Atomic identity restriction witness: `PosELNDTStep.axId` rejects any extension-variable
identity sequent `e_i ⊢ e_i` (which must instead be derived via `Proposition 3.20`). -/
theorem dd25_e2_nonAtomic_axId_rejected {n : Nat} (env : PosENDTExtEnv n) (p : Fin n) (i : Nat) :
    (PosELNDTStep.axId p ⟨[.ext i], [.ext i]⟩).isValid env [] = false := by
  simp [PosELNDTStep.isValid, PosELNDTStep.sequent]

/-- Valid DAG-like `eLNDT+` proof of a positive target sequent `goal` (`Definition 3.16`). -/
structure PosELNDTProof {n : Nat} (goal : BDKSeq (ENDTForm n)) where
  env : PosENDTExtEnv n
  steps : List (PosELNDTStep n)
  valid : posELNDTStepsValid env [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of a `PosELNDTProof`. -/
def PosELNDTProof.size {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : PosELNDTProof goal) : Nat :=
  π.env.size + (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Cut-freeness predicate for a `PosELNDTProof`. -/
def PosELNDTProof.cutFree {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : PosELNDTProof goal) : Bool :=
  π.steps.all PosELNDTStep.isCutFree

/-- Extension-free `LNDT+` (`PosLNDT`) proof: a `PosELNDTProof` over the empty extension
environment. -/
structure PosLNDTProof {n : Nat} (goal : BDKSeq (ENDTForm n)) where
  steps : List (PosELNDTStep n)
  valid : posELNDTStepsValid (PosENDTExtEnv.empty n) [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Every `PosLNDTProof` is immediately a `PosELNDTProof` over `PosENDTExtEnv.empty`. -/
def PosLNDTProof.toPosELNDT {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : PosLNDTProof goal) :
    PosELNDTProof goal where
  env := PosENDTExtEnv.empty n
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq

/-- Widening `posSeqWF` under `PosENDTExtEnv.Extends`. -/
theorem posSeqWF_of_extends {n : Nat} {e₁ e₂ : PosENDTExtEnv n} (he : e₁.Extends e₂)
    {S : BDKSeq (ENDTForm n)} (hwf : posSeqWF e₁ S = true) : posSeqWF e₂ S = true := by
  simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  refine ⟨hwf.1, ⟨fun A hA => A.extVarsLt_mono he.length_le (hwf.2.1 A hA),
    fun B hB => B.extVarsLt_mono he.length_le (hwf.2.2 B hB)⟩⟩

/-- Widening a single `PosELNDTStep.isValid` under `PosENDTExtEnv.Extends`. -/
theorem PosELNDTStep.isValid_of_extends {n : Nat} {e₁ e₂ : PosENDTExtEnv n} (he : e₁.Extends e₂)
    {prev : List (BDKSeq (ENDTForm n))} {s : PosELNDTStep n}
    (hv : s.isValid e₁ prev = true) : s.isValid e₂ prev = true := by
  simp only [PosELNDTStep.isValid, Bool.and_eq_true] at hv ⊢
  refine ⟨posSeqWF_of_extends he hv.1, ?_⟩
  cases s with
  | axId _ _ | axFalse _ | axTrue _ | struct _ _ | pdecL _ _ _ _ _ _
  | pdecR _ _ _ _ _ _ | orL _ _ _ _ _ | orR _ _ _ _ => exact hv.2
  | cut i₁ i₂ A S =>
      have h2 := hv.2
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨⟨h2.1.1, A.extVarsLt_mono he.length_le h2.1.2⟩, h2.2⟩
  | extL k i S =>
      have h2 := hv.2
      cases hk : prev[k]? with
      | none => simp [hk] at h2
      | some S₁ =>
          cases hdef : e₁.env.defs[i]? with
          | none => simp [hk, hdef] at h2
          | some A =>
              simp only [hk, hdef] at h2
              simp only [hk, he.getElem?_eq hdef]
              exact h2
  | extR k i S =>
      have h2 := hv.2
      cases hk : prev[k]? with
      | none => simp [hk] at h2
      | some S₁ =>
          cases hdef : e₁.env.defs[i]? with
          | none => simp [hk, hdef] at h2
          | some A =>
              simp only [hk, hdef] at h2
              simp only [hk, he.getElem?_eq hdef]
              exact h2

/-! ### Example 3.15: Linear Embedding `PosELNDTProof → BDK20ExtendedBPCore.ELNDTProof` & Soundness -/

/-- Helper proving `elndtStepsValid` distributes over list append. -/
theorem elndtStepsValid_append {n : Nat} (env : ENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (s₁ s₂ : List (ELNDTStep n)) :
    elndtStepsValid env prev (s₁ ++ s₂) =
      (elndtStepsValid env prev s₁ &&
        elndtStepsValid env (prev ++ s₁.map ELNDTStep.sequent) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [elndtStepsValid]
  | cons hd tl ih =>
      simp only [List.cons_append, elndtStepsValid, List.map_cons, ih, Bool.and_assoc]
      rw [List.append_assoc, List.singleton_append]

/-- Translate one `PosELNDTStep` into 1 or 2 `ELNDTStep`s via Example 3.15, indexing predecessor
lines via `idxMap : Nat → Nat` and using `curLen` for the intermediate line index. -/
def PosELNDTStep.expandToELNDT {n : Nat} (idxMap : Nat → Nat) (curLen : Nat) :
    PosELNDTStep n → List (ELNDTStep n)
  | .axId p S => [.axId (posLit p) S]
  | .axFalse S => [.axFalse S]
  | .axTrue S => [.axTrue S]
  | .struct i S => [.struct (idxMap i) S]
  | .cut i₁ i₂ A S => [.cut (idxMap i₁) (idxMap i₂) A S]
  | .pdecL i₁ i₂ A B p S =>
      let auxS : BDKSeq (ENDTForm n) := ⟨.atom (posLit p) :: .or A B :: S.ant, S.suc⟩
      [ .orL (idxMap i₁) (idxMap i₂) A B auxS,
        .decL (idxMap i₁) curLen A (.or A B) (posLit p) S ]
  | .pdecR i₁ i₂ A B p S =>
      let auxS : BDKSeq (ENDTForm n) := ⟨S.ant, .or A B :: S.suc⟩
      [ .orR (idxMap i₂) A B auxS,
        .decR (idxMap i₁) curLen A (.or A B) (posLit p) S ]
  | .orL i₁ i₂ A B S => [.orL (idxMap i₁) (idxMap i₂) A B S]
  | .orR i A B S => [.orR (idxMap i) A B S]
  | .extL k i S => [.extL (idxMap k) i S]
  | .extR k i S => [.extR (idxMap k) i S]

/-- Every expanded `PosELNDTStep` is non-empty and its last sequent equals `s.sequent`. -/
theorem PosELNDTStep.expandToELNDT_last {n : Nat} (idxMap : Nat → Nat) (curLen : Nat)
    (s : PosELNDTStep n) :
    ∃ hne : s.expandToELNDT idxMap curLen ≠ [],
      ((s.expandToELNDT idxMap curLen).getLast hne).sequent = s.sequent := by
  cases s <;> exact ⟨by simp [expandToELNDT], rfl⟩

/-- Helper size bound for one formula belonging to a list. -/
private theorem size_le_sum_of_mem {α : Type} (sz : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    sz x ≤ (xs.map sz).sum := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'; omega

/-- Size bound for `PosELNDTStep.expandToELNDT`: at most `3 * s.sequent.size ENDTForm.size`. -/
private theorem PosELNDTStep.expandToELNDT_size_le {n : Nat} (env : PosENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (idxMap : Nat → Nat) (curLen : Nat)
    (s : PosELNDTStep n) (hv : s.isValid env prev = true) :
    ((s.expandToELNDT idxMap curLen).map (fun t => t.sequent.size ENDTForm.size)).sum ≤
      3 * s.sequent.size ENDTForm.size := by
  cases s with
  | axId _ S | axFalse S | axTrue S | struct _ S | cut _ _ _ S
  | orL _ _ _ _ S | orR _ _ _ S | extL _ _ S | extR _ _ S =>
      simp only [expandToELNDT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ELNDTStep.sequent, PosELNDTStep.sequent]; omega
  | pdecL i₁ i₂ A B p S =>
      simp only [PosELNDTStep.isValid, Bool.and_eq_true] at hv
      have hmem : pdecForm A p B ∈ S.ant := by
        cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
        cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
        simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1.1.1.1
      have hsz := size_le_sum_of_mem ENDTForm.size hmem
      have hle : (ENDTForm.or A B).size ≤ (pdecForm A p B).size := by
        simp only [pdecForm, ENDTForm.size]; omega
      simp only [expandToELNDT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ELNDTStep.sequent, PosELNDTStep.sequent, BDKSeq.size, ENDTForm.size] at hsz hle ⊢
      omega
  | pdecR i₁ i₂ A B p S =>
      simp only [PosELNDTStep.isValid, Bool.and_eq_true] at hv
      have hmem : pdecForm A p B ∈ S.suc := by
        cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
        cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
        simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2.1.1.1.1
      have hsz := size_le_sum_of_mem ENDTForm.size hmem
      have hle : (ENDTForm.or A B).size ≤ (pdecForm A p B).size := by
        simp only [pdecForm, ENDTForm.size]; omega
      simp only [expandToELNDT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ELNDTStep.sequent, PosELNDTStep.sequent, BDKSeq.size, ENDTForm.size] at hsz hle ⊢
      omega

/-- Helper: `listSubBool` is transitive under list inclusion. -/
private theorem listSubBool_of_sub {α : Type} [DecidableEq α] {xs ys zs : List α}
    (h1 : listSubBool xs ys = true) (h2 : ∀ x ∈ ys, x ∈ zs) : listSubBool xs zs = true := by
  rw [listSubBool_eq_true_iff] at h1 ⊢; exact fun x hx => h2 x (h1 x hx)

/-- Validity of `PosELNDTStep.expandToELNDT` in live `BDK20ExtendedBPCore.ELNDTStep`. -/
private theorem PosELNDTStep.expandToELNDT_valid {n : Nat} (env : PosENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (eprev : List (BDKSeq (ENDTForm n)))
    (idxMap : Nat → Nat)
    (hmap : ∀ j S, prev[j]? = some S → eprev[idxMap j]? = some S)
    (s : PosELNDTStep n) (hv : s.isValid env prev = true) :
    elndtStepsValid env.env eprev (s.expandToELNDT idxMap eprev.length) = true := by
  simp only [PosELNDTStep.isValid, Bool.and_eq_true] at hv
  have hv2 := hv.2
  cases s with
  | axId p S =>
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, Bool.and_true]; exact hv2
  | axFalse S =>
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, Bool.and_true]; exact hv2
  | axTrue S =>
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, Bool.and_true]; exact hv2
  | struct i S =>
      cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
      simp only [h1] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap i S₁ h1, Bool.and_true]
      exact hv2
  | cut i₁ i₂ A S =>
      simp only [Bool.and_eq_true] at hv2
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap i₁ S₁ h1, hmap i₂ S₂ h2,
        Bool.and_true]
      exact hv2.2
  | orL i₁ i₂ A B S =>
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap i₁ S₁ h1, hmap i₂ S₂ h2,
        Bool.and_true]
      exact hv2
  | orR i A B S =>
      cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
      simp only [h1] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap i S₁ h1, Bool.and_true]
      exact hv2
  | extL k i S =>
      cases h1 : prev[k]? with | none => simp [h1] at hv2 | some S₁ =>
      cases hd : env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some A =>
      simp only [h1, hd] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap k S₁ h1, hd, Bool.and_true]
      exact hv2
  | extR k i S =>
      cases h1 : prev[k]? with | none => simp [h1] at hv2 | some S₁ =>
      cases hd : env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some A =>
      simp only [h1, hd] at hv2
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.isValid, hmap k S₁ h1, hd, Bool.and_true]
      exact hv2
  | pdecL i₁ i₂ A B p S =>
      cases h1 : prev[i₁]? with
      | none => simp only [h1] at hv2; cases hv2
      | some S₁ =>
      cases h2 : prev[i₂]? with
      | none => simp only [h1, h2] at hv2; cases hv2
      | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true] at hv2
      have h1e := hmap i₁ S₁ h1
      have h2e := hmap i₂ S₂ h2
      let auxS : BDKSeq (ENDTForm n) := ⟨.atom (posLit p) :: .or A B :: S.ant, S.suc⟩
      have hstep1 : (ELNDTStep.orL (idxMap i₁) (idxMap i₂) A B auxS).isValid env.env eprev = true := by
        simp only [ELNDTStep.isValid, h1e, h2e, auxS, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨List.mem_cons_of_mem _ List.mem_cons_self,
          listSubBool_of_sub hv2.1.1.1.2 (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))⟩,
          hv2.1.1.2⟩,
          listSubBool_of_sub hv2.1.2 (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')))⟩,
          hv2.2⟩
      have h1e' : getElem? (eprev ++ [auxS]) (idxMap i₁) = some S₁ := getElem?_append_left_some h1e
      have haux : getElem? (eprev ++ [auxS]) eprev.length = some auxS := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hstep2 : (ELNDTStep.decL (idxMap i₁) eprev.length A (.or A B) (posLit p) S).isValid
          env.env (eprev ++ [auxS]) = true := by
        simp only [ELNDTStep.isValid, h1e', haux, auxS, Bool.and_eq_true]
        refine ⟨⟨⟨⟨hv2.1.1.1.1, hv2.1.1.1.2⟩,
          listSubBool_of_sub hv2.1.1.2 (fun x hx => List.mem_cons_of_mem _ hx)⟩,
          listSubBool_eq_true_iff.mpr (fun _ h => h)⟩,
          listSubBool_eq_true_iff.mpr (fun _ h => h)⟩
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.sequent, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨hstep1, hstep2⟩
  | pdecR i₁ i₂ A B p S =>
      cases h1 : prev[i₁]? with
      | none => simp only [h1] at hv2; cases hv2
      | some S₁ =>
      cases h2 : prev[i₂]? with
      | none => simp only [h1, h2] at hv2; cases hv2
      | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true] at hv2
      have h1e := hmap i₁ S₁ h1
      have h2e := hmap i₂ S₂ h2
      let auxS : BDKSeq (ENDTForm n) := ⟨S.ant, .or A B :: S.suc⟩
      have hstep1 : (ELNDTStep.orR (idxMap i₂) A B auxS).isValid env.env eprev = true := by
        simp only [ELNDTStep.isValid, h2e, auxS, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨List.mem_cons_self, hv2.1.2⟩,
          listSubBool_of_sub hv2.2 (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')))⟩
      have h1e' : getElem? (eprev ++ [auxS]) (idxMap i₁) = some S₁ := getElem?_append_left_some h1e
      have haux : getElem? (eprev ++ [auxS]) eprev.length = some auxS := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hstep2 : (ELNDTStep.decR (idxMap i₁) eprev.length A (.or A B) (posLit p) S).isValid
          env.env (eprev ++ [auxS]) = true := by
        simp only [ELNDTStep.isValid, h1e', haux, auxS, Bool.and_eq_true]
        refine ⟨⟨⟨⟨hv2.1.1.1.1, hv2.1.1.1.2⟩, hv2.1.1.2⟩,
          listSubBool_eq_true_iff.mpr (fun _ h => List.mem_cons_of_mem _ h)⟩,
          listSubBool_eq_true_iff.mpr (fun _ h => h)⟩
      simp only [expandToELNDT, elndtStepsValid, ELNDTStep.sequent, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨hstep1, hstep2⟩

/-- Recursive loop expanding a list of `PosELNDTStep`s into `ELNDTStep`s. -/
private def expandStepsToELNDT {n : Nat} (idxMap : Nat → Nat) (pLen eLen : Nat) :
    List (PosELNDTStep n) → List (ELNDTStep n)
  | [] => []
  | s :: ss =>
      let block := s.expandToELNDT idxMap eLen
      let newIdx := eLen + block.length - 1
      let idxMap' := fun j => if j = pLen then newIdx else idxMap j
      block ++ expandStepsToELNDT idxMap' (pLen + 1) (eLen + block.length) ss

/-- Joint invariant for `expandStepsToELNDT`. -/
private theorem expandStepsToELNDT_spec {n : Nat} (env : PosENDTExtEnv n) :
    ∀ (ss : List (PosELNDTStep n)) (prev eprev : List (BDKSeq (ENDTForm n)))
      (idxMap : Nat → Nat),
      (∀ j S, prev[j]? = some S → eprev[idxMap j]? = some S) →
      posELNDTStepsValid env prev ss = true →
      elndtStepsValid env.env eprev (expandStepsToELNDT idxMap prev.length eprev.length ss) = true ∧
      ((expandStepsToELNDT idxMap prev.length eprev.length ss).map
          (fun t => t.sequent.size ENDTForm.size)).sum ≤
        3 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum ∧
      (∀ hne : ss ≠ [],
        ∃ hne' : expandStepsToELNDT idxMap prev.length eprev.length ss ≠ [],
          ((expandStepsToELNDT idxMap prev.length eprev.length ss).getLast hne').sequent =
            (ss.getLast hne).sequent) := by
  intro ss
  induction ss with
  | nil =>
      intro _ _ _ _ _
      exact ⟨rfl, Nat.le_refl 0, fun h => absurd rfl h⟩
  | cons s ss ih =>
      intro prev eprev idxMap hmap hv
      simp only [posELNDTStepsValid, Bool.and_eq_true] at hv
      let block := s.expandToELNDT idxMap eprev.length
      have hbl_val := s.expandToELNDT_valid env prev eprev idxMap hmap hv.1
      have hbl_sz := s.expandToELNDT_size_le env prev idxMap eprev.length hv.1
      obtain ⟨hbl_ne, hbl_last⟩ := s.expandToELNDT_last idxMap eprev.length
      have hbl_pos : 1 ≤ block.length := List.length_pos_of_ne_nil hbl_ne
      let newIdx := eprev.length + block.length - 1
      let idxMap' := fun j => if j = prev.length then newIdx else idxMap j
      let eprev' := eprev ++ block.map ELNDTStep.sequent
      have heprev'_len : eprev'.length = eprev.length + block.length := by
        simp [eprev']
      have hmap' : ∀ j S, getElem? (prev ++ [s.sequent]) j = some S → eprev'[idxMap' j]? = some S := by
        intro j S hj
        by_cases hjeq : j = prev.length
        · subst hjeq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
          simp only [idxMap', ↓reduceIte, eprev']
          rw [List.getElem?_append_right (by omega)]
          have hsub : newIdx - eprev.length = block.length - 1 := by dsimp only [newIdx]; omega
          rw [hsub, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            ← List.getLast_eq_getElem hbl_ne, hbl_last]
        · have hlt : j < prev.length := by
            by_contra hge
            have hgt : (prev ++ [s.sequent]).length ≤ j := by simp; omega
            rw [List.getElem?_eq_none hgt] at hj; cases hj
          rw [List.getElem?_append_left hlt] at hj
          simp only [idxMap', hjeq, ↓reduceIte, eprev']
          exact getElem?_append_left_some (hmap j S hj)
      have hprev'_len : (prev ++ [s.sequent]).length = prev.length + 1 := by simp
      obtain ⟨htl_val, htl_sz, htl_last⟩ := ih (prev ++ [s.sequent]) eprev' idxMap' hmap' hv.2
      rw [hprev'_len, heprev'_len] at htl_val htl_sz htl_last
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [expandStepsToELNDT]
        rw [elndtStepsValid_append]
        simp only [Bool.and_eq_true]
        exact ⟨hbl_val, htl_val⟩
      · dsimp only [expandStepsToELNDT]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        dsimp only [block, newIdx, idxMap'] at hbl_sz htl_sz
        omega
      · intro _
        dsimp only [expandStepsToELNDT]
        by_cases hss : ss = []
        · subst hss
          simp only [expandStepsToELNDT, List.append_nil, List.getLast_singleton]
          exact ⟨hbl_ne, hbl_last⟩
        · obtain ⟨hne_e, hlast_e⟩ := htl_last hss
          refine ⟨List.append_ne_nil_of_right_ne_nil _ hne_e, ?_⟩
          rw [List.getLast_append_of_ne_nil _ hne_e, hlast_e, List.getLast_cons hss]

/-- **Example 3.15 (Das–Delkos 2025):** Direct linear embedding of any `PosELNDTProof goal` into
live `BDK20ExtendedBPCore.ELNDTProof goal`. -/
def PosELNDTProof.toELNDT {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : PosELNDTProof goal) :
    ELNDTProof goal :=
  have hspec := expandStepsToELNDT_spec π.env π.steps [] [] id (fun _ _ h => by cases h) π.valid
  { env := π.env.env
    steps := expandStepsToELNDT id 0 0 π.steps
    valid := by simpa only [List.length_nil] using hspec.1
    nonempty := by simpa only [List.length_nil] using (hspec.2.2 π.nonempty).1
    last_eq := by
      have hl := (hspec.2.2 π.nonempty).2
      simp only [List.length_nil] at hl
      rw [hl, π.last_eq] }

/-- Linear size bound for `PosELNDTProof.toELNDT`: `π.toELNDT.size ≤ 3 * π.size`. -/
theorem PosELNDTProof.size_toELNDT_le {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (π : PosELNDTProof goal) : π.toELNDT.size ≤ 3 * π.size := by
  have hsz := (expandStepsToELNDT_spec π.env π.steps [] [] id
    (fun _ _ h => by cases h) π.valid).2.1
  simp only [List.length_nil] at hsz
  dsimp only [PosELNDTProof.toELNDT, ELNDTProof.size, PosELNDTProof.size, PosENDTExtEnv.size]
  omega

/-- **Unconditional Soundness of `eLNDT+` (`Proposition 3.18` soundness direction):** proved
directly via `PosELNDTProof.toELNDT` and live `BDK20ExtendedBPCore.elndt_sound`. -/
theorem posELNDT_sound {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : PosELNDTProof goal) :
    goal.Valid (ENDTForm.eval π.env.env) :=
  elndt_sound π.toELNDT

/-! ### Append-Only Validated `PosELNDTBuf` Proof Buffers -/

/-- Append-only valid DAG `eLNDT+` proof buffer over a fixed `PosENDTExtEnv n`. -/
structure PosELNDTBuf (n : Nat) (env : PosENDTExtEnv n) where
  steps : List (PosELNDTStep n)
  valid : posELNDTStepsValid env [] steps = true

/-- Empty `PosELNDTBuf`. -/
def PosELNDTBuf.empty {n : Nat} (env : PosENDTExtEnv n) : PosELNDTBuf n env := ⟨[], rfl⟩

/-- Sequent derived at line `i` of a `PosELNDTBuf`. -/
def PosELNDTBuf.seqAt {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env) (i : Nat) :
    Option (BDKSeq (ENDTForm n)) :=
  getElem? (b.steps.map PosELNDTStep.sequent) i

/-- Total symbol size of the steps accumulated in a `PosELNDTBuf`. -/
def PosELNDTBuf.size {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env) : Nat :=
  (b.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Monotonicity relation: `b₂` preserves every line already derived in `b₁`. -/
def PosELNDTBuf.Extends {n : Nat} {env : PosENDTExtEnv n} (b₁ b₂ : PosELNDTBuf n env) : Prop :=
  ∀ i S, b₁.seqAt i = some S → b₂.seqAt i = some S

/-- Reflexivity of `PosELNDTBuf.Extends`. -/
theorem PosELNDTBuf.Extends.refl {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env) :
    b.Extends b := fun _ _ h => h

/-- Transitivity of `PosELNDTBuf.Extends`. -/
theorem PosELNDTBuf.Extends.trans {n : Nat} {env : PosENDTExtEnv n}
    {b₁ b₂ b₃ : PosELNDTBuf n env} (h1 : b₁.Extends b₂) (h2 : b₂.Extends b₃) : b₁.Extends b₃ :=
  fun i S h => h2 i S (h1 i S h)

/-- Append one valid `PosELNDTStep` to a `PosELNDTBuf`. -/
def PosELNDTBuf.push {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (s : PosELNDTStep n) (hs : s.isValid env (b.steps.map PosELNDTStep.sequent) = true) :
    PosELNDTBuf n env where
  steps := b.steps ++ [s]
  valid := by rw [posELNDTStepsValid_append]; simp [b.valid, posELNDTStepsValid, hs]

/-- `PosELNDTBuf.push` extends `b`. -/
theorem PosELNDTBuf.push_extends {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (s : PosELNDTStep n) (hs) : b.Extends (b.push s hs) := by
  intro i S hi; dsimp only [PosELNDTBuf.seqAt, PosELNDTBuf.push] at hi ⊢
  rw [List.map_append]; exact getElem?_append_left_some hi

/-- Newly pushed line sits at index `b.steps.length`. -/
theorem PosELNDTBuf.push_new {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (s : PosELNDTStep n) (hs) : (b.push s hs).seqAt b.steps.length = some s.sequent := by
  dsimp only [PosELNDTBuf.seqAt, PosELNDTBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map PosELNDTStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `PosELNDTBuf.push`. -/
theorem PosELNDTBuf.push_size {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (s : PosELNDTStep n) (hs) : (b.push s hs).size = b.size + s.sequent.size ENDTForm.size := by
  simp [PosELNDTBuf.size, PosELNDTBuf.push]

/-- Extract a `PosELNDTProof goal` from a buffer line deriving `goal` (when `posSeqWF env goal`). -/
def PosELNDTBuf.toProof {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {idx : Nat} {goal : BDKSeq (ENDTForm n)} (hidx : b.seqAt idx = some goal)
    (hwf : posSeqWF env goal = true) : PosELNDTProof goal :=
  have hv : (PosELNDTStep.struct idx goal).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at hidx
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, hidx, Bool.true_and,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b' := b.push (.struct idx goal) hv
  { env := env
    steps := b'.steps
    valid := b'.valid
    nonempty := by simp [b', PosELNDTBuf.push]
    last_eq := by simp [b', PosELNDTBuf.push, PosELNDTStep.sequent] }

/-- Exact symbol size of `PosELNDTBuf.toProof`. -/
theorem PosELNDTBuf.toProof_size {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {idx : Nat} {goal : BDKSeq (ENDTForm n)} (hidx : b.seqAt idx = some goal)
    (hwf : posSeqWF env goal = true) :
    (b.toProof hidx hwf).size = env.size + b.size + goal.size ENDTForm.size := by
  simp [PosELNDTBuf.toProof, PosELNDTProof.size, PosELNDTBuf.push, PosELNDTBuf.size,
    PosELNDTStep.sequent]; omega

/-- Lift a `PosELNDTBuf` across an environment extension `e₁.Extends e₂` with identical size. -/
def PosELNDTBuf.liftEnv {n : Nat} {e₁ e₂ : PosENDTExtEnv n} (he : e₁.Extends e₂)
    (b : PosELNDTBuf n e₁) : PosELNDTBuf n e₂ where
  steps := b.steps
  valid := by
    have hgen : ∀ prev ss, posELNDTStepsValid e₁ prev ss = true →
        posELNDTStepsValid e₂ prev ss = true := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hv; simp only [posELNDTStepsValid, Bool.and_eq_true] at hv ⊢
          exact ⟨hd.isValid_of_extends he hv.1, ih _ hv.2⟩
    exact hgen [] b.steps b.valid

/-- Helper to construct `posSeqWF env S = true` from pointwise formula invariants. -/
theorem posSeqWF_mk {n : Nat} {env : PosENDTExtEnv n} {S : BDKSeq (ENDTForm n)}
    (haP : ∀ A ∈ S.ant, isPosENDT A = true) (hsP : ∀ B ∈ S.suc, isPosENDT B = true)
    (haE : ∀ A ∈ S.ant, A.extVarsLt env.env.defs.length = true)
    (hsE : ∀ B ∈ S.suc, B.extVarsLt env.env.defs.length = true) : posSeqWF env S = true := by
  simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨haP, hsP⟩, ⟨haE, hsE⟩⟩

/-- Ergonomic single-step buffer push for `axId`. -/
theorem posBuf_push_axId {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (p : Fin n) (S : BDKSeq (ENDTForm n)) (hwf : posSeqWF env S = true)
    (ha : ENDTForm.atom (posLit p) ∈ S.ant) (hs : ENDTForm.atom (posLit p) ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.axId p S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    simp [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, ha, hs]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `axFalse`. -/
theorem posBuf_push_axFalse {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (S : BDKSeq (ENDTForm n)) (hwf : posSeqWF env S = true)
    (ha : ENDTForm.const false ∈ S.ant) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.axFalse S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    simp [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, ha]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `axTrue`. -/
theorem posBuf_push_axTrue {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (S : BDKSeq (ENDTForm n)) (hwf : posSeqWF env S = true)
    (hs : ENDTForm.const true ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.axTrue S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    simp [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, hs]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `struct`. -/
theorem posBuf_push_struct {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i : Nat} {S₁ : BDKSeq (ENDTForm n)} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i = some S₁) (hwf : posSeqWF env S = true)
    (ha : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.struct i S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, Bool.true_and,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨ha, hs⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `cut`. -/
theorem posBuf_push_cut {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hAp : isPosENDT A = true) (hAe : A.extVarsLt env.env.defs.length = true)
    (hwf : posSeqWF env S = true)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ A :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.cut i₁ i₂ A S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1 h2
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, hAp, hAe, h1, h2, Bool.true_and,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨⟨⟨h1a, h1s⟩, h2a⟩, h2s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `pdecL`. -/
theorem posBuf_push_pdecL {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (p : Fin n)
    (S : BDKSeq (ENDTForm n)) (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posSeqWF env S = true) (hmem : pdecForm A p B ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ ENDTForm.atom (posLit p) :: B :: S.ant)
    (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.pdecL i₁ i₂ A B p S).isValid env
      (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1 h2
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, h2, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `pdecR`. -/
theorem posBuf_push_pdecR {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (p : Fin n)
    (S : BDKSeq (ENDTForm n)) (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posSeqWF env S = true) (hmem : pdecForm A p B ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant)
    (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: ENDTForm.atom (posLit p) :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ A :: B :: S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.pdecR i₁ i₂ A B p S).isValid env
      (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1 h2
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, h2, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `orL`. -/
theorem posBuf_push_orL {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posSeqWF env S = true) (hmem : ENDTForm.or A B ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ B :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.orL i₁ i₂ A B S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1 h2
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, h2, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `orR`. -/
theorem posBuf_push_orR {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i : Nat} {S₁ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i = some S₁) (hwf : posSeqWF env S = true)
    (hmem : ENDTForm.or A B ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: B :: S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.orR i A B S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨hmem, h1a⟩, h1s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `extL`. -/
theorem posBuf_push_extL {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {k i : Nat} {S₁ : BDKSeq (ENDTForm n)} {A : ENDTForm n} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt k = some S₁) (hdef : env.env.defs[i]? = some A)
    (hwf : posSeqWF env S = true) (hmem : ENDTForm.ext i ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.extL k i S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, hdef, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨hmem, h1a⟩, h1s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Ergonomic single-step buffer push for `extR`. -/
theorem posBuf_push_extR {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {k i : Nat} {S₁ : BDKSeq (ENDTForm n)} {A : ENDTForm n} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt k = some S₁) (hdef : env.env.defs[i]? = some A)
    (hwf : posSeqWF env S = true) (hmem : ENDTForm.ext i ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: S.suc) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosELNDTStep.extR k i S).isValid env (b.steps.map PosELNDTStep.sequent) = true := by
    dsimp only [PosELNDTBuf.seqAt] at h1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, h1, hdef, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨⟨hmem, h1a⟩, h1s⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-! ### Expressiveness (Proposition 3.17) & Cut-Free Completeness (Proposition 3.18) -/

/-- Positive conjunction of a list of variables (`Eq. 3.2`): `Conj(p₁, ..., p_m)`. -/
def posConjList {n : Nat} : List (Fin n) → ENDTForm n
  | [] => .const true
  | [p] => .atom (posLit p)
  | p :: ps => posConjForm p (posConjList ps)

/-- `posConjList` is always positive and extension-free. -/
theorem posConjList_wf {n : Nat} :
    ∀ ps : List (Fin n), isPosENDT (posConjList ps) = true ∧ (posConjList ps).extVarsLt 0 = true
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | p :: q :: ps =>
      let ⟨hp, he⟩ := posConjList_wf (q :: ps)
      ⟨isPosENDT_posConjForm p hp, extVarsLt_posConjForm p he⟩

/-- Semantics of `posConjList`: evaluates to `ps.all α` under any extension environment. -/
theorem eval_posConjList {n : Nat} (env : ENDTExtEnv n) (α : Assignment n) :
    ∀ ps : List (Fin n), (posConjList ps).eval env α = ps.all α
  | [] => rfl
  | [_] => by simp [posConjList, ENDTForm.eval, ENDTForm.evalWith]
  | p :: q :: ps => by
      dsimp only [posConjList, ENDTForm.eval]
      rw [evalWith_posConjForm]
      have ih := eval_posConjList env α (q :: ps)
      dsimp only [ENDTForm.eval] at ih
      rw [ih]; simp [List.all_cons]

/-- Linear size bound for `posConjList`: `(posConjList ps).size ≤ 4 * ps.length + 1`. -/
theorem size_posConjList_le {n : Nat} :
    ∀ ps : List (Fin n), (posConjList ps).size ≤ 4 * ps.length + 1
  | [] => by simp [posConjList, ENDTForm.size]
  | [_] => by simp [posConjList, ENDTForm.size]
  | p :: q :: ps => by
      have ih := size_posConjList_le (q :: ps)
      simp only [posConjList, size_posConjForm, List.length_cons] at ih ⊢; omega

/-- A DNF formula over `k` variables represented as a list of terms (each a list of `Lit k`). -/
abbrev DNFForm (k : Nat) := List (List (Lit k))

/-- Boolean evaluation of a `DNFForm k`. -/
def DNFForm.eval {k : Nat} (α : Assignment k) (D : DNFForm k) : Bool :=
  D.any (fun t => t.all (fun l => l.eval α))

/-- Positive-variable index encoding of a literal `l : Lit k` in `Fin (2 * k)`: positive literals
map to `v` and negative literals map to `k + v`. -/
def litToDualVar {k : Nat} (l : Lit k) : Fin (2 * k) :=
  if l.sign then ⟨l.var.val, by omega⟩ else ⟨k + l.var.val, by omega⟩

/-- Positive extension-free sequent encoding a DNF `D` (`Proposition 3.17`):
`p_0 ∨ p'_0, ..., p_{k-1} ∨ p'_{k-1} ⊢ Conj(t_1), ..., Conj(t_m)`. -/
def dnfToPosSeq {k : Nat} (D : DNFForm k) : BDKSeq (ENDTForm (2 * k)) where
  ant := (List.finRange k).map fun i =>
    .or (.atom (posLit ⟨i.val, by omega⟩)) (.atom (posLit ⟨k + i.val, by omega⟩))
  suc := D.map fun t => posConjList (t.map litToDualVar)

/-- `dnfToPosSeq D` is always positive and extension-free. -/
theorem dnfToPosSeq_wf {k : Nat} (D : DNFForm k) :
    posSeqWF (PosENDTExtEnv.empty (2 * k)) (dnfToPosSeq D) = true := by
  apply posSeqWF_mk
  · intro A hA; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA; rfl
  · intro B hB; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB; exact (posConjList_wf _).1
  · intro A hA; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA; rfl
  · intro B hB; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hB; exact (posConjList_wf _).2

/-- **Proposition 3.17 (Das–Delkos 2025):** A DNF `D` is tautologically valid iff its positive
extension-free sequent `dnfToPosSeq D` is valid (establishing coNP-completeness of positive
`eLNDT+` sequent validity). -/
theorem dnf_valid_iff_posSeq_valid {k : Nat} (D : DNFForm k) :
    (∀ α : Assignment k, D.eval α = true) ↔
      (dnfToPosSeq D).Valid (ENDTForm.eval (PosENDTExtEnv.empty (2 * k)).env) := by
  constructor
  · intro hD β
    simp only [BDKSeq.eval, dnfToPosSeq, Bool.or_eq_true, List.any_eq_true]
    by_cases hcov : ∀ i : Fin k, β ⟨i.val, by omega⟩ = true ∨ β ⟨k + i.val, by omega⟩ = true
    · right
      let α : Assignment k := fun i => β ⟨i.val, by omega⟩
      have hα := hD α
      simp only [DNFForm.eval, List.any_eq_true, List.all_eq_true] at hα
      obtain ⟨t, htD, htAll⟩ := hα
      refine ⟨posConjList (t.map litToDualVar), List.mem_map_of_mem htD, ?_⟩
      rw [eval_posConjList, List.all_eq_true]
      intro v hv
      obtain ⟨l, hlt, rfl⟩ := List.mem_map.mp hv
      have hl := htAll l hlt
      rcases l with ⟨i, (_ | _)⟩
      · simp only [Lit.eval, Bool.not_eq_true'] at hl
        simp only [litToDualVar, Bool.false_eq_true, ↓reduceIte]
        exact (hcov i).resolve_left (by simp [α] at hl; simp [hl])
      · simp only [Lit.eval] at hl
        simpa [litToDualVar, α] using hl
    · left
      have hex : ∃ i : Fin k, β ⟨i.val, by omega⟩ = false ∧ β ⟨k + i.val, by omega⟩ = false := by
        have h1 : ∃ i : Fin k, ¬(β ⟨i.val, by omega⟩ = true ∨ β ⟨k + i.val, by omega⟩ = true) := by
          by_cases h : ∀ i : Fin k, β ⟨i.val, by omega⟩ = true ∨ β ⟨k + i.val, by omega⟩ = true
          · exact absurd h hcov
          · -- Constructive finite search over `List.finRange k`
            have hfind : ∃ i ∈ List.finRange k,
                (!(β ⟨i.val, by omega⟩ || β ⟨k + i.val, by omega⟩)) = true := by
              cases hf : (List.finRange k).find?
                  (fun i => !(β ⟨i.val, by omega⟩ || β ⟨k + i.val, by omega⟩)) with
              | some i =>
                  have hiP := List.find?_some hf
                  exact ⟨i, List.mem_of_find?_eq_some hf, hiP⟩
              | none =>
                  exfalso; apply h; intro i
                  have hfi := List.find?_eq_none.mp hf i (List.mem_finRange i)
                  cases hbi : β ⟨i.val, by omega⟩ <;> cases hbi' : β ⟨k + i.val, by omega⟩ <;>
                    simp_all
            obtain ⟨i, _, hi⟩ := hfind
            refine ⟨i, fun ho => ?_⟩
            rcases ho with h1' | h2'
            · simp [h1'] at hi
            · simp [h2'] at hi
        obtain ⟨i, hi⟩ := h1
        exact ⟨i, by cases hb : β ⟨i.val, by omega⟩ <;> simp_all,
          by cases hb : β ⟨k + i.val, by omega⟩ <;> simp_all⟩
      obtain ⟨i, h1, h2⟩ := hex
      exact ⟨_, List.mem_map_of_mem (List.mem_finRange i), by
        simp [ENDTForm.eval, ENDTForm.evalWith, posLit, Lit.eval, h1, h2]⟩
  · intro hS α
    let β : Assignment (2 * k) := fun j =>
      if hj : j.val < k then α ⟨j.val, hj⟩ else !(α ⟨j.val - k, by omega⟩)
    have hβ := hS β
    simp only [BDKSeq.eval, dnfToPosSeq, Bool.or_eq_true, List.any_eq_true] at hβ
    rcases hβ with ⟨A, hA, hAf⟩ | ⟨B, hB, hBt⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      have hlt : i.val < k := i.isLt
      have hge : ¬(k + i.val < k) := by omega
      have hsub : k + i.val - k = i.val := by omega
      simp only [ENDTForm.eval, ENDTForm.evalWith, posLit, Lit.eval, β, hlt, hge, ↓reduceDIte,
        hsub, Fin.eta] at hAf
      cases α i <;> simp at hAf
    · obtain ⟨t, htD, rfl⟩ := List.mem_map.mp hB
      rw [eval_posConjList, List.all_eq_true] at hBt
      simp only [DNFForm.eval, List.any_eq_true, List.all_eq_true]
      refine ⟨t, htD, fun l hlt => ?_⟩
      have hv := hBt (litToDualVar l) (List.mem_map_of_mem hlt)
      rcases l with ⟨i, (_ | _)⟩
      · have hge : ¬(k + i.val < k) := by omega
        have hsub : k + i.val - k = i.val := by omega
        simp only [litToDualVar, Bool.false_eq_true, ↓reduceIte, β, hge, ↓reduceDIte, hsub,
          Fin.eta] at hv
        simpa [Lit.eval] using hv
      · simp only [litToDualVar, ↓reduceIte, β, i.isLt, ↓reduceDIte, Fin.eta] at hv
        simpa [Lit.eval] using hv

/-- Connective-count measure of a formula for cut-free completeness (`Proposition 3.18`). -/
private def connWeight {n : Nat} : ENDTForm n → Nat
  | .const _ => 0
  | .atom _ => 0
  | .ext _ => 0
  | .or A B => connWeight A + connWeight B + 1
  | .ite lo _ hi => connWeight lo + connWeight hi + 1

/-- Total connective count of a sequent. -/
private def seqConnWeight {n : Nat} (S : BDKSeq (ENDTForm n)) : Nat :=
  (S.ant.map connWeight).sum + (S.suc.map connWeight).sum

/-- Helper: splitting a list at a compound formula strictly reduces total `connWeight`. -/
private theorem list_sum_erase_split {α : Type} (w : α → Nat) :
    ∀ (xs : List α), (∃ x ∈ xs, 0 < w x) ∨ (∀ x ∈ xs, w x = 0)
  | [] => Or.inr (fun _ h => by cases h)
  | x :: xs =>
      if h : 0 < w x then Or.inl ⟨x, List.mem_cons_self, h⟩
      else match list_sum_erase_split w xs with
        | Or.inl ⟨y, hy, hwy⟩ => Or.inl ⟨y, List.mem_cons_of_mem _ hy, hwy⟩
        | Or.inr hall => Or.inr (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · omega
            · exact hall z hz')

/-- Helper splitting `xs` around the first element satisfying `p`. -/
private theorem split_first_of_exists {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, (∃ x ∈ xs, p x = true) →
      ∃ pre x suf, xs = pre ++ x :: suf ∧ p x = true
  | [], ⟨_, h, _⟩ => by cases h
  | y :: ys, h => by
      by_cases hpy : p y = true
      · exact ⟨[], y, ys, rfl, hpy⟩
      · have hys : ∃ x ∈ ys, p x = true := by
          obtain ⟨x, hx, hpx⟩ := h
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hpx hpy
          · exact ⟨x, hx', hpx⟩
        obtain ⟨pre, x, suf, heq, hpx⟩ := split_first_of_exists p hys
        exact ⟨y :: pre, x, suf, by simp [heq], hpx⟩

/-- Cut-free completeness into `PosELNDTBuf` over `PosENDTExtEnv.empty` (`Proposition 3.18`). -/
private theorem posLNDT_complete_buf {n : Nat} :
    ∀ (W : Nat) (S : BDKSeq (ENDTForm n)) (b : PosELNDTBuf n (PosENDTExtEnv.empty n)),
      seqConnWeight S = W →
      posSeqWF (PosENDTExtEnv.empty n) S = true →
      S.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) →
      ∃ (b' : PosELNDTBuf n (PosENDTExtEnv.empty n)) (idx : Nat),
        b.Extends b' ∧ b'.seqAt idx = some S := by
  intro W
  induction W using Nat.strongRecOn with
  | ind W ih =>
      intro S b hW hwf hval
      have hwf' := hwf
      simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hwf'
      rcases list_sum_erase_split connWeight S.ant with ⟨F, hFa, hFw⟩ | hallA
      · obtain ⟨pre, F, suf, hS, hFw'⟩ :=
          split_first_of_exists (fun X => decide (0 < connWeight X))
            ⟨F, hFa, decide_eq_true hFw⟩
        have hFp := hwf'.1.1 F (by rw [hS]; simp)
        have hFe := hwf'.2.1 F (by rw [hS]; simp)
        have hFmem : F ∈ S.ant := by rw [hS]; simp
        cases F with
        | const _ | atom _ | ext _ => simp [connWeight] at hFw'
        | or A B =>
            simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hFp hFe
            let S1 : BDKSeq (ENDTForm n) := ⟨A :: (pre ++ suf), S.suc⟩
            let S2 : BDKSeq (ENDTForm n) := ⟨B :: (pre ++ suf), S.suc⟩
            have hW1 : seqConnWeight S1 < W := by
              dsimp only [seqConnWeight, S1] at hW ⊢
              rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, connWeight] at hW ⊢; omega
            have hW2 : seqConnWeight S2 < W := by
              dsimp only [seqConnWeight, S2] at hW ⊢
              rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, connWeight] at hW ⊢; omega
            have hwf1 : posSeqWF (PosENDTExtEnv.empty n) S1 = true := by
              apply posSeqWF_mk
              · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                · exact hFp.1
                · exact hwf'.1.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
              · exact hwf'.1.2
              · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                · exact hFe.1
                · exact hwf'.2.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
              · exact hwf'.2.2
            have hwf2 : posSeqWF (PosENDTExtEnv.empty n) S2 = true := by
              apply posSeqWF_mk
              · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                · exact hFp.2
                · exact hwf'.1.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
              · exact hwf'.1.2
              · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                · exact hFe.2
                · exact hwf'.2.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
              · exact hwf'.2.2
            have hval1 : S1.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
              intro α; have hα := hval α
              simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S1] at hα ⊢
              rcases hα with ⟨X, hX, hXf⟩ | hR
              · rw [hS] at hX
                rcases List.mem_append.mp hX with hp | hxs
                · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hXf⟩
                · rcases List.mem_cons.mp hxs with rfl | hsuf
                  · simp only [ENDTForm.eval, ENDTForm.evalWith, Bool.not_eq_true',
                      Bool.or_eq_false_iff] at hXf
                    exact Or.inl ⟨A, List.mem_cons_self, by simp [ENDTForm.eval, hXf.1]⟩
                  · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_right _ hsuf), hXf⟩
              · exact Or.inr hR
            have hval2 : S2.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
              intro α; have hα := hval α
              simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S2] at hα ⊢
              rcases hα with ⟨X, hX, hXf⟩ | hR
              · rw [hS] at hX
                rcases List.mem_append.mp hX with hp | hxs
                · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hXf⟩
                · rcases List.mem_cons.mp hxs with rfl | hsuf
                  · simp only [ENDTForm.eval, ENDTForm.evalWith, Bool.not_eq_true',
                      Bool.or_eq_false_iff] at hXf
                    exact Or.inl ⟨B, List.mem_cons_self, by simp [ENDTForm.eval, hXf.2]⟩
                  · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_right _ hsuf), hXf⟩
              · exact Or.inr hR
            obtain ⟨b1, i1, h1e, h1s⟩ := ih _ hW1 S1 b rfl hwf1 hval1
            obtain ⟨b2, i2, h2e, h2s⟩ := ih _ hW2 S2 b1 rfl hwf2 hval2
            obtain ⟨b3, i3, h3e, h3s, _⟩ := posBuf_push_orL b2 A B S (h2e _ _ h1s) h2s hwf hFmem
              (fun X hX => by
                rcases List.mem_cons.mp hX with rfl | hX'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (by
                    rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h]))
              (fun _ h => h)
              (fun X hX => by
                rcases List.mem_cons.mp hX with rfl | hX'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (by
                    rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h]))
              (fun _ h => h)
            exact ⟨b3, i3, h1e.trans (h2e.trans h3e), h3s⟩
        | ite A l hi =>
            cases hi with
            | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosENDT] at hFp
            | or A' B =>
                rcases l with ⟨v, (_ | _)⟩
                · simp [isPosENDT] at hFp
                · simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true,
                    decide_eq_true_eq] at hFp hFe
                  obtain ⟨⟨⟨_, rfl⟩, hAp⟩, hBp⟩ := hFp
                  have hAe := hFe.1; have hBe := hFe.2.2
                  let S1 : BDKSeq (ENDTForm n) := ⟨A :: (pre ++ suf), S.suc⟩
                  let S2 : BDKSeq (ENDTForm n) := ⟨.atom (posLit v) :: B :: (pre ++ suf), S.suc⟩
                  have hW1 : seqConnWeight S1 < W := by
                    dsimp only [seqConnWeight, S1] at hW ⊢
                    rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                      List.sum_cons, connWeight] at hW ⊢; omega
                  have hW2 : seqConnWeight S2 < W := by
                    dsimp only [seqConnWeight, S2] at hW ⊢
                    rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                      List.sum_cons, connWeight] at hW ⊢; omega
                  have hwf1 : posSeqWF (PosENDTExtEnv.empty n) S1 = true := by
                    apply posSeqWF_mk
                    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                      · exact hAp
                      · exact hwf'.1.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
                    · exact hwf'.1.2
                    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                      · exact hAe
                      · exact hwf'.2.1 X (by rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h])
                    · exact hwf'.2.2
                  have hwf2 : posSeqWF (PosENDTExtEnv.empty n) S2 = true := by
                    apply posSeqWF_mk
                    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                      · rfl
                      · rcases List.mem_cons.mp hX' with rfl | hX''
                        · exact hBp
                        · exact hwf'.1.1 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                    · exact hwf'.1.2
                    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                      · rfl
                      · rcases List.mem_cons.mp hX' with rfl | hX''
                        · exact hBe
                        · exact hwf'.2.1 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                    · exact hwf'.2.2
                  have hval1 : S1.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
                    intro α; have hα := hval α
                    simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S1] at hα ⊢
                    rcases hα with ⟨X, hX, hXf⟩ | hR
                    · rw [hS] at hX
                      rcases List.mem_append.mp hX with hp | hxs
                      · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hXf⟩
                      · rcases List.mem_cons.mp hxs with rfl | hsuf
                        · dsimp only [ENDTForm.eval] at hXf
                          change (!(pdecForm A v B).evalWith α
                            (evalENDTExtVal α (PosENDTExtEnv.empty n).env.defs)) = true at hXf
                          rw [evalWith_pdecForm] at hXf
                          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hXf
                          exact Or.inl ⟨A, List.mem_cons_self, by simp [ENDTForm.eval, hXf.1]⟩
                        · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_append_right _ hsuf), hXf⟩
                    · exact Or.inr hR
                  have hval2 : S2.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
                    intro α; have hα := hval α
                    simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S2] at hα ⊢
                    rcases hα with ⟨X, hX, hXf⟩ | hR
                    · rw [hS] at hX
                      rcases List.mem_append.mp hX with hp | hxs
                      · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_append_left _ hp)), hXf⟩
                      · rcases List.mem_cons.mp hxs with rfl | hsuf
                        · dsimp only [ENDTForm.eval] at hXf
                          change (!(pdecForm A v B).evalWith α
                            (evalENDTExtVal α (PosENDTExtEnv.empty n).env.defs)) = true at hXf
                          rw [evalWith_pdecForm] at hXf
                          simp only [Bool.not_eq_true', Bool.or_eq_false_iff,
                            Bool.and_eq_false_iff] at hXf
                          rcases hXf.2 with hv0 | hB0
                          · exact Or.inl ⟨.atom (posLit v), List.mem_cons_self,
                              by simp [ENDTForm.eval, ENDTForm.evalWith, hv0]⟩
                          · exact Or.inl ⟨B, List.mem_cons_of_mem _ List.mem_cons_self,
                              by simp [ENDTForm.eval, hB0]⟩
                        · exact Or.inl ⟨X, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_right _ hsuf)), hXf⟩
                    · exact Or.inr hR
                  obtain ⟨b1, i1, h1e, h1s⟩ := ih _ hW1 S1 b rfl hwf1 hval1
                  obtain ⟨b2, i2, h2e, h2s⟩ := ih _ hW2 S2 b1 rfl hwf2 hval2
                  obtain ⟨b3, i3, h3e, h3s, _⟩ := posBuf_push_pdecL b2 A B v S (h2e _ _ h1s) h2s
                    hwf hFmem
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (by
                          rw [hS]; rcases List.mem_append.mp hX' with h | h <;> simp [h]))
                    (fun _ h => h)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · rcases List.mem_cons.mp hX' with rfl | hX''
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
                            rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])))
                    (fun _ h => h)
                  exact ⟨b3, i3, h1e.trans (h2e.trans h3e), h3s⟩
      · rcases list_sum_erase_split connWeight S.suc with ⟨F, hFs, hFw⟩ | hallS
        · obtain ⟨pre, F, suf, hS, hFw'⟩ :=
            split_first_of_exists (fun X => decide (0 < connWeight X))
              ⟨F, hFs, decide_eq_true hFw⟩
          have hFp := hwf'.1.2 F (by rw [hS]; simp)
          have hFe := hwf'.2.2 F (by rw [hS]; simp)
          have hFmem : F ∈ S.suc := by rw [hS]; simp
          cases F with
          | const _ | atom _ | ext _ => simp [connWeight] at hFw'
          | or A B =>
              simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hFp hFe
              let S1 : BDKSeq (ENDTForm n) := ⟨S.ant, A :: B :: (pre ++ suf)⟩
              have hW1 : seqConnWeight S1 < W := by
                dsimp only [seqConnWeight, S1] at hW ⊢
                rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, connWeight] at hW ⊢; omega
              have hwf1 : posSeqWF (PosENDTExtEnv.empty n) S1 = true := by
                apply posSeqWF_mk
                · exact hwf'.1.1
                · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                  · exact hFp.1
                  · rcases List.mem_cons.mp hX' with rfl | hX''
                    · exact hFp.2
                    · exact hwf'.1.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                · exact hwf'.2.1
                · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                  · exact hFe.1
                  · rcases List.mem_cons.mp hX' with rfl | hX''
                    · exact hFe.2
                    · exact hwf'.2.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
              have hval1 : S1.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
                intro α; have hα := hval α
                simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S1] at hα ⊢
                rcases hα with hL | ⟨Y, hY, hYt⟩
                · exact Or.inl hL
                · rw [hS] at hY
                  rcases List.mem_append.mp hY with hp | hys
                  · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ hp)), hYt⟩
                  · rcases List.mem_cons.mp hys with rfl | hsuf
                    · simp only [ENDTForm.eval, ENDTForm.evalWith, Bool.or_eq_true] at hYt
                      rcases hYt with hAt | hBt
                      · exact Or.inr ⟨A, List.mem_cons_self, hAt⟩
                      · exact Or.inr ⟨B, List.mem_cons_of_mem _ List.mem_cons_self, hBt⟩
                    · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hsuf)), hYt⟩
              obtain ⟨b1, i1, h1e, h1s⟩ := ih _ hW1 S1 b rfl hwf1 hval1
              obtain ⟨b2, i2, h2e, h2s, _⟩ := posBuf_push_orR b1 A B S h1s hwf hFmem
                (fun _ h => h)
                (fun Y hY => by
                  rcases List.mem_cons.mp hY with rfl | hY'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hY' with rfl | hY''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
                        rw [hS]; rcases List.mem_append.mp hY'' with h | h <;> simp [h])))
              exact ⟨b2, i2, h1e.trans h2e, h2s⟩
          | ite A l hi =>
              cases hi with
              | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosENDT] at hFp
              | or A' B =>
                  rcases l with ⟨v, (_ | _)⟩
                  · simp [isPosENDT] at hFp
                  · simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true,
                      decide_eq_true_eq] at hFp hFe
                    obtain ⟨⟨⟨_, rfl⟩, hAp⟩, hBp⟩ := hFp
                    have hAe := hFe.1; have hBe := hFe.2.2
                    let S1 : BDKSeq (ENDTForm n) :=
                      ⟨S.ant, A :: .atom (posLit v) :: (pre ++ suf)⟩
                    let S2 : BDKSeq (ENDTForm n) := ⟨S.ant, A :: B :: (pre ++ suf)⟩
                    have hW1 : seqConnWeight S1 < W := by
                      dsimp only [seqConnWeight, S1] at hW ⊢
                      rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                        List.sum_cons, connWeight] at hW ⊢; omega
                    have hW2 : seqConnWeight S2 < W := by
                      dsimp only [seqConnWeight, S2] at hW ⊢
                      rw [hS] at hW; simp only [List.map_append, List.sum_append, List.map_cons,
                        List.sum_cons, connWeight] at hW ⊢; omega
                    have hwf1 : posSeqWF (PosENDTExtEnv.empty n) S1 = true := by
                      apply posSeqWF_mk
                      · exact hwf'.1.1
                      · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                        · exact hAp
                        · rcases List.mem_cons.mp hX' with rfl | hX''
                          · rfl
                          · exact hwf'.1.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                      · exact hwf'.2.1
                      · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                        · exact hAe
                        · rcases List.mem_cons.mp hX' with rfl | hX''
                          · rfl
                          · exact hwf'.2.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                    have hwf2 : posSeqWF (PosENDTExtEnv.empty n) S2 = true := by
                      apply posSeqWF_mk
                      · exact hwf'.1.1
                      · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                        · exact hAp
                        · rcases List.mem_cons.mp hX' with rfl | hX''
                          · exact hBp
                          · exact hwf'.1.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                      · exact hwf'.2.1
                      · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
                        · exact hAe
                        · rcases List.mem_cons.mp hX' with rfl | hX''
                          · exact hBe
                          · exact hwf'.2.2 X (by rw [hS]; rcases List.mem_append.mp hX'' with h | h <;> simp [h])
                    have hval1 : S1.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
                      intro α; have hα := hval α
                      simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S1] at hα ⊢
                      rcases hα with hL | ⟨Y, hY, hYt⟩
                      · exact Or.inl hL
                      · rw [hS] at hY
                        rcases List.mem_append.mp hY with hp | hys
                        · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_left _ hp)), hYt⟩
                        · rcases List.mem_cons.mp hys with rfl | hsuf
                          · change (pdecForm A v B).evalWith α _ = true at hYt
                            rw [evalWith_pdecForm] at hYt
                            simp only [Bool.or_eq_true, Bool.and_eq_true] at hYt
                            rcases hYt with hAt | ⟨hv1, _⟩
                            · exact Or.inr ⟨A, List.mem_cons_self, hAt⟩
                            · exact Or.inr ⟨.atom (posLit v),
                                List.mem_cons_of_mem _ List.mem_cons_self,
                                by simp [ENDTForm.eval, ENDTForm.evalWith, hv1]⟩
                          · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_append_right _ hsuf)), hYt⟩
                    have hval2 : S2.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) := by
                      intro α; have hα := hval α
                      simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true, S2] at hα ⊢
                      rcases hα with hL | ⟨Y, hY, hYt⟩
                      · exact Or.inl hL
                      · rw [hS] at hY
                        rcases List.mem_append.mp hY with hp | hys
                        · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_append_left _ hp)), hYt⟩
                        · rcases List.mem_cons.mp hys with rfl | hsuf
                          · change (pdecForm A v B).evalWith α _ = true at hYt
                            rw [evalWith_pdecForm] at hYt
                            simp only [Bool.or_eq_true, Bool.and_eq_true] at hYt
                            rcases hYt with hAt | ⟨_, hBt⟩
                            · exact Or.inr ⟨A, List.mem_cons_self, hAt⟩
                            · exact Or.inr ⟨B, List.mem_cons_of_mem _ List.mem_cons_self, hBt⟩
                          · exact Or.inr ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_append_right _ hsuf)), hYt⟩
                    obtain ⟨b1, i1, h1e, h1s⟩ := ih _ hW1 S1 b rfl hwf1 hval1
                    obtain ⟨b2, i2, h2e, h2s⟩ := ih _ hW2 S2 b1 rfl hwf2 hval2
                    obtain ⟨b3, i3, h3e, h3s, _⟩ := posBuf_push_pdecR b2 A B v S (h2e _ _ h1s) h2s
                      hwf hFmem (fun _ h => h)
                      (fun Y hY => by
                        rcases List.mem_cons.mp hY with rfl | hY'
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hY' with rfl | hY''
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
                              rw [hS]; rcases List.mem_append.mp hY'' with h | h <;> simp [h])))
                      (fun _ h => h)
                      (fun Y hY => by
                        rcases List.mem_cons.mp hY with rfl | hY'
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hY' with rfl | hY''
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
                              rw [hS]; rcases List.mem_append.mp hY'' with h | h <;> simp [h])))
                    exact ⟨b3, i3, h1e.trans (h2e.trans h3e), h3s⟩
        · -- Atomic case: evaluate on the canonical counterexample assignment `α v := (atom v ∈ S.ant)`
          let α : Assignment n := fun v => decide (ENDTForm.atom (posLit v) ∈ S.ant)
          have hα := hval α
          simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hα
          rcases hα with ⟨A, hA, hAf⟩ | ⟨B, hB, hBt⟩
          · have hAp := hwf'.1.1 A hA; have hAe := hwf'.2.1 A hA; have hAw := hallA A hA
            cases A with
            | const b' =>
                cases b' with
                | false =>
                    obtain ⟨b1, idx, he, hs, _⟩ := posBuf_push_axFalse b S hwf hA
                    exact ⟨b1, idx, he, hs⟩
                | true => simp [ENDTForm.eval, ENDTForm.evalWith] at hAf
            | atom l =>
                rcases l with ⟨v, (_ | _)⟩
                · cases hAp
                · simp [ENDTForm.eval, ENDTForm.evalWith, posLit, Lit.eval, α, hA] at hAf
            | ext i => simp [ENDTForm.extVarsLt, PosENDTExtEnv.empty] at hAe
            | or _ _ => simp [connWeight] at hAw
            | ite _ _ _ => simp [connWeight] at hAw
          · have hBp := hwf'.1.2 B hB; have hBe := hwf'.2.2 B hB; have hBw := hallS B hB
            cases B with
            | const b' =>
                cases b' with
                | true =>
                    obtain ⟨b1, idx, he, hs, _⟩ := posBuf_push_axTrue b S hwf hB
                    exact ⟨b1, idx, he, hs⟩
                | false => simp [ENDTForm.eval, ENDTForm.evalWith] at hBt
            | atom l =>
                rcases l with ⟨v, (_ | _)⟩
                · cases hBp
                · simp only [ENDTForm.eval, ENDTForm.evalWith, posLit, Lit.eval, α,
                    beq_true, decide_eq_true_eq] at hBt
                  obtain ⟨b1, idx, he, hs, _⟩ :=
                    posBuf_push_axId b v S hwf (of_decide_eq_true hBt) hB
                  exact ⟨b1, idx, he, hs⟩
            | ext i => simp [ENDTForm.extVarsLt, PosENDTExtEnv.empty] at hBe
            | or _ _ => simp [connWeight] at hBw
            | ite _ _ _ => simp [connWeight] at hBw

/-- **Proposition 3.18 (Das–Delkos 2025 — Soundness and Completeness of `LNDT+` / `eLNDT+`):**
A positive extension-free sequent `S` is semantically valid iff it has a `PosLNDTProof` (and hence
a `PosELNDTProof`). -/
theorem posLNDT_sound_and_complete {n : Nat} (S : BDKSeq (ENDTForm n))
    (hwf : posSeqWF (PosENDTExtEnv.empty n) S = true) :
    S.Valid (ENDTForm.eval (PosENDTExtEnv.empty n).env) ↔ Nonempty (PosLNDTProof S) := by
  constructor
  · intro hval
    obtain ⟨b, idx, _, hidx⟩ := posLNDT_complete_buf (seqConnWeight S) S (PosELNDTBuf.empty _)
      rfl hwf hval
    let π := b.toProof hidx hwf
    exact ⟨⟨π.steps, π.valid, π.nonempty, π.last_eq⟩⟩
  · rintro ⟨π⟩
    exact posELNDT_sound π.toPosELNDT

/-! ## Section 4: Basic Polynomial-Size `eLNDT+` Theorems (`§3.5`) -/

/-- Convenience helper: `posSeqWF` for a singleton sequent `A ⊢ B`. -/
theorem posSeqWF_pair {n : Nat} {env : PosENDTExtEnv n} {A B : ENDTForm n}
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true) :
    posSeqWF env ⟨[A], [B]⟩ = true := by
  simp [posSeqWF, BDKSeq.allForm, hAp, hBp, hAe, hBe]

/-- Deriving `A ⊢ A` inside `b` given precomputed extension identities `e_i ⊢ e_i` for all
`i < bound` (`Proposition 3.20` inner recursion), adding at most `14 * A.size ^ 2` symbols. -/
theorem posBuf_genId_of_extIds {n : Nat} {env : PosENDTExtEnv n} (bound : Nat)
    (hble : bound ≤ env.env.defs.length) :
    ∀ (sz : Nat) (A : ENDTForm n) (b : PosELNDTBuf n env),
      A.size ≤ sz →
      (∀ i < bound, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) →
      isPosENDT A = true → A.extVarsLt bound = true →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧ b'.seqAt idx = some ⟨[A], [A]⟩ ∧
        b'.size ≤ b.size + 14 * A.size ^ 2 := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro A b hsz hExt hp hlt
      cases A with
      | const c =>
          cases c with
          | false =>
              have hwf : posSeqWF env ⟨[.const false], [.const false]⟩ = true := by
                simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, idx, h1e, h1s, h1z⟩ :=
                posBuf_push_axFalse b ⟨[.const false], [.const false]⟩ hwf List.mem_cons_self
              exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
          | true =>
              have hwf : posSeqWF env ⟨[.const true], [.const true]⟩ = true := by
                simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, idx, h1e, h1s, h1z⟩ :=
                posBuf_push_axTrue b ⟨[.const true], [.const true]⟩ hwf List.mem_cons_self
              exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
      | atom l =>
          rcases l with ⟨v, (_ | _)⟩
          · cases hp
          · have hwf : posSeqWF env ⟨[.atom (posLit v)], [.atom (posLit v)]⟩ = true := by
              simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
            obtain ⟨b1, idx, h1e, h1s, h1z⟩ := posBuf_push_axId b v _ hwf List.mem_cons_self
              List.mem_cons_self
            exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
      | ext i =>
          have hi : i < bound := of_decide_eq_true hlt
          obtain ⟨idx, hidx⟩ := hExt i hi
          exact ⟨b, idx, PosELNDTBuf.Extends.refl b, hidx, by omega⟩
      | or A B =>
          simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hp hlt
          have hAp_sz := A.size_pos; have hBp_sz := B.size_pos
          have hAlt : A.size < sz := by simp only [ENDTForm.size] at hsz; omega
          have hBlt : B.size < sz := by simp only [ENDTForm.size] at hsz; omega
          have hAe := A.extVarsLt_mono hble hlt.1
          have hBe := B.extVarsLt_mono hble hlt.2
          obtain ⟨b1, iA, h1e, h1s, h1z⟩ := ih A.size hAlt A b (Nat.le_refl _) hExt hp.1 hlt.1
          obtain ⟨b2, iB, h2e, h2s, h2z⟩ := ih B.size hBlt B b1 (Nat.le_refl _)
            (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hp.2 hlt.2
          have hwf1 : posSeqWF env ⟨[.or A B], [A, B]⟩ = true := by
            simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
              hp.1, hp.2, hAe, hBe]
          obtain ⟨b3, i3, h3e, h3s, h3z⟩ := posBuf_push_orL b2 A B ⟨[.or A B], [A, B]⟩
            (h2e _ _ h1s) h2s hwf1 List.mem_cons_self
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by
              obtain rfl := List.mem_singleton.mp hY
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf2 : posSeqWF env ⟨[.or A B], [.or A B]⟩ = true := by
            simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt,
              hp.1, hp.2, hAe, hBe]
          obtain ⟨b4, i4, h4e, h4s, h4z⟩ := posBuf_push_orR b3 A B ⟨[.or A B], [.or A B]⟩
            h3s hwf2 List.mem_cons_self (fun _ h => h)
            (fun Y hY => by
              rcases List.mem_cons.mp hY with rfl | hY'
              · exact List.mem_cons_self
              · obtain rfl := List.mem_singleton.mp hY'
                exact List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨b4, i4, h1e.trans (h2e.trans (h3e.trans h4e)), h4s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ENDTForm.size] at h3z h4z ⊢
          nlinarith only [h1z, h2z, h3z, h4z, hAp_sz, hBp_sz]
      | ite A l hi =>
          cases hi with
          | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosENDT] at hp
          | or A' B =>
              rcases l with ⟨v, (_ | _)⟩
              · simp [isPosENDT] at hp
              · simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true,
                  decide_eq_true_eq] at hp hlt
                obtain ⟨⟨⟨_, rfl⟩, hAp⟩, hBp⟩ := hp
                have hAb := hlt.1; have hBb := hlt.2.2
                have hAe := A.extVarsLt_mono hble hAb
                have hBe := B.extVarsLt_mono hble hBb
                have hAsz := A.size_pos; have hBsz := B.size_pos
                have hAlt : A.size < sz := by simp only [ENDTForm.size] at hsz; omega
                have hBlt : B.size < sz := by simp only [ENDTForm.size] at hsz; omega
                let P := pdecForm A v B
                have hPp : isPosENDT P = true := isPosENDT_pdecForm v hAp hBp
                have hPe : P.extVarsLt env.env.defs.length = true :=
                  extVarsLt_pdecForm v hAe hBe
                obtain ⟨b1, iA, h1e, h1s, h1z⟩ := ih A.size hAlt A b (Nat.le_refl _) hExt hAp hAb
                obtain ⟨b2, iB, h2e, h2s, h2z⟩ := ih B.size hBlt B b1 (Nat.le_refl _)
                  (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hBp hBb
                have hwfV : posSeqWF env ⟨[.atom (posLit v)], [.atom (posLit v)]⟩ = true := by
                  simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
                obtain ⟨b3, iV, h3e, h3s, h3z⟩ := posBuf_push_axId b2 v _ hwfV List.mem_cons_self
                  List.mem_cons_self
                have hwfL : posSeqWF env ⟨[A], [P]⟩ = true := posSeqWF_pair hAp hPp hAe hPe
                obtain ⟨b4, iL, h4e, h4s, h4z⟩ := posBuf_push_pdecR b3 A B v ⟨[A], [P]⟩
                  ((h2e.trans h3e) _ _ h1s) ((h2e.trans h3e) _ _ h1s) hwfL List.mem_cons_self
                  (fun _ h => h)
                  (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                  (fun _ h => h)
                  (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                have hwfR : posSeqWF env ⟨[.atom (posLit v), B], [P]⟩ = true := by
                  simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit,
                    hBp, hPp, hBe, hPe]
                obtain ⟨b5, iR, h5e, h5s, h5z⟩ := posBuf_push_pdecR b4 A B v
                  ⟨[.atom (posLit v), B], [P]⟩ (h4e _ _ h3s) ((h3e.trans h4e) _ _ h2s) hwfR
                  List.mem_cons_self
                  (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                  (fun Y hY => by
                    obtain rfl := List.mem_singleton.mp hY
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun X hX => by
                    obtain rfl := List.mem_singleton.mp hX
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun Y hY => by
                    obtain rfl := List.mem_singleton.mp hY
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                have hwfF : posSeqWF env ⟨[P], [P]⟩ = true := posSeqWF_pair hPp hPp hPe hPe
                obtain ⟨b6, iF, h6e, h6s, h6z⟩ := posBuf_push_pdecL b5 A B v ⟨[P], [P]⟩
                  (h5e _ _ h4s) h5s hwfF List.mem_cons_self
                  (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                  (fun _ h => h)
                  (fun X hX => by
                    rcases List.mem_cons.mp hX with rfl | hX'
                    · exact List.mem_cons_self
                    · obtain rfl := List.mem_singleton.mp hX'
                      exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun _ h => h)
                refine ⟨b6, iF, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))),
                  h6s, ?_⟩
                simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Nat.add_zero, P, pdecForm, ENDTForm.size] at h3z h4z h5z h6z ⊢
                nlinarith only [h1z, h2z, h3z, h4z, h5z, h6z, hAsz, hBsz]

/-- Prepass deriving `e_i ⊢ e_i` for every extension variable `i < bound` in `env` in one bottom-up
pass (`O(env.size ^ 2)` symbols). -/
theorem posBuf_allExtId_upto {n : Nat} (env : PosENDTExtEnv n) :
    ∀ (bound : Nat), bound ≤ env.env.defs.length →
      ∃ b : PosELNDTBuf n env,
        (∀ i < bound, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) ∧
        b.size ≤ 20 * ((env.env.defs.take bound).map (fun A => A.size + 1)).sum ^ 2 := by
  intro bound
  induction bound with
  | zero =>
      intro _
      exact ⟨PosELNDTBuf.empty env, fun _ hi => absurd hi (Nat.not_lt_zero _), Nat.le_refl 0⟩
  | succ k ih =>
      intro hk
      obtain ⟨b0, hExt0, hsz0⟩ := ih (Nat.le_of_succ_le hk)
      have hdef : env.env.defs[k]? = some env.env.defs[k] := List.getElem?_eq_getElem hk
      set A := env.env.defs[k]
      have hAp : isPosENDT A = true := env.def_isPosENDT hdef
      have hAk : A.extVarsLt k = true :=
        (acyclicENDTDefs_iff env.env.defs).mp env.env.acyclic k A hdef
      have hAe : A.extVarsLt env.env.defs.length = true :=
        A.extVarsLt_mono (Nat.le_of_lt hk) hAk
      obtain ⟨b1, iA, h1e, h1s, h1z⟩ :=
        posBuf_genId_of_extIds k (Nat.le_of_succ_le hk) A.size A b0 (Nat.le_refl _) hExt0 hAp hAk
      have hklt : k < env.env.defs.length := Nat.lt_of_succ_le hk
      have hwf1 : posSeqWF env ⟨[.ext k], [A]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hAp, hAe, hklt]
      obtain ⟨b2, i2, h2e, h2s, h2z⟩ := posBuf_push_extL b1 ⟨[.ext k], [A]⟩ h1s hdef hwf1
        List.mem_cons_self
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      have hwf2 : posSeqWF env ⟨[.ext k], [.ext k]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hklt]
      obtain ⟨b3, i3, h3e, h3s, h3z⟩ := posBuf_push_extR b2 ⟨[.ext k], [.ext k]⟩ h2s hdef hwf2
        List.mem_cons_self (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      refine ⟨b3, ?_, ?_⟩
      · intro i hi
        by_cases hik : i = k
        · subst hik; exact ⟨i3, h3s⟩
        · obtain ⟨idx, hidx⟩ := hExt0 i (by omega)
          exact ⟨idx, (h1e.trans (h2e.trans h3e)) _ _ hidx⟩
      · have htake : env.env.defs.take (k + 1) = env.env.defs.take k ++ [A] := by
          rw [List.take_add_one, hdef]; simp [A]
        rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        have hAsz := A.size_pos
        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, ENDTForm.size] at h2z h3z
        set S := ((env.env.defs.take k).map (fun D => D.size + 1)).sum
        have hexp : 20 * (S + (A.size + 1)) ^ 2 =
            20 * S ^ 2 + 40 * S * (A.size + 1) + 20 * (A.size + 1) ^ 2 := by ring
        have hquad : 20 * S ^ 2 + 14 * A.size ^ 2 + A.size + 5 ≤ 20 * (S + (A.size + 1)) ^ 2 := by
          rw [hexp]; nlinarith only [hAsz]
        omega

/-- Full environment extension-identity prepass deriving `e_i ⊢ e_i` for every
`i < env.env.defs.length`, with symbol size `≤ 20 * env.size ^ 2`. -/
theorem posBuf_allExtId {n : Nat} (env : PosENDTExtEnv n) :
    ∃ b : PosELNDTBuf n env,
      (∀ i < env.env.defs.length, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) ∧
      b.size ≤ 20 * env.size ^ 2 := by
  obtain ⟨b, hExt, hsz⟩ := posBuf_allExtId_upto env env.env.defs.length (Nat.le_refl _)
  refine ⟨b, hExt, ?_⟩
  rw [List.take_length] at hsz
  exact hsz

/-- **Proposition 3.20 (Das–Delkos 2025 — General Identity):** Over any positive extension
environment `env`, every positive formula `A` has a polynomial-size `eLNDT+` proof of `A ⊢ A`. -/
theorem posELNDT_prop320_genId {n : Nat} (env : PosENDTExtEnv n) (A : ENDTForm n)
    (hAp : isPosENDT A = true) (hAe : A.extVarsLt env.env.defs.length = true) :
    ∃ π : PosELNDTProof ⟨[A], [A]⟩, π.env = env ∧
      π.size ≤ env.size + 20 * env.size ^ 2 + 14 * A.size ^ 2 + 2 * A.size + 1 := by
  obtain ⟨b0, hExt, hsz0⟩ := posBuf_allExtId env
  obtain ⟨b1, idx, _, hidx, hsz1⟩ :=
    posBuf_genId_of_extIds env.env.defs.length (Nat.le_refl _) A.size A b0 (Nat.le_refl _)
      hExt hAp hAe
  have hwf : posSeqWF env ⟨[A], [A]⟩ = true := posSeqWF_pair hAp hAp hAe hAe
  refine ⟨b1.toProof hidx hwf, rfl, ?_⟩
  rw [b1.toProof_size hidx hwf]
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- **Proposition 3.21(1):** Given `A ⊢ A` in `b`, derives `A p (A ∨ B) ⊢ A, p` in 2 steps. -/
theorem posBuf_prop321_1 {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iA : Nat} (A B : ENDTForm n) (p : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[pdecForm A p B], [A, .atom (posLit p)]⟩ ∧
      b'.size ≤ b.size + 3 * A.size + B.size + 7 := by
  have hwfV : posSeqWF env ⟨[.atom (posLit p)], [.atom (posLit p)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b1, iV, h1e, h1s, h1z⟩ := posBuf_push_axId b p _ hwfV List.mem_cons_self List.mem_cons_self
  have hwf : posSeqWF env ⟨[pdecForm A p B], [A, .atom (posLit p)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT_pdecForm p hAp hBp,
      extVarsLt_pdecForm p hAe hBe, hAp, hAe, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b2, i2, h2e, h2s, h2z⟩ := posBuf_push_pdecL b1 A B p
    ⟨[pdecForm A p B], [A, .atom (posLit p)]⟩ (h1e _ _ hA) h1s hwf List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨b2, i2, h1e.trans h2e, h2s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    pdecForm, ENDTForm.size] at h1z h2z
  omega

/-- **Proposition 3.21(2):** Given `A ⊢ A` and `B ⊢ B` in `b`, derives `A p (A ∨ B) ⊢ A, B` in
1 step. -/
theorem posBuf_prop321_2 {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iA iB : Nat} (A B : ENDTForm n) (p : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[pdecForm A p B], [A, B]⟩ ∧
      b'.size = b.size + 3 * A.size + 2 * B.size + 3 := by
  have hwf : posSeqWF env ⟨[pdecForm A p B], [A, B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT_pdecForm p hAp hBp,
      extVarsLt_pdecForm p hAe hBe, hAp, hBp, hAe, hBe]
  obtain ⟨b1, i1, h1e, h1s, h1z⟩ := posBuf_push_pdecL b A B p
    ⟨[pdecForm A p B], [A, B]⟩ hA hB hwf List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨b1, i1, h1e, h1s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    pdecForm, ENDTForm.size] at h1z
  omega

/-- **Proposition 3.21(3):** Given `A ⊢ A` in `b`, derives `A ⊢ A p (A ∨ B)` in 1 step. -/
theorem posBuf_prop321_3 {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iA : Nat} (A B : ENDTForm n) (p : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[A], [pdecForm A p B]⟩ ∧
      b'.size = b.size + 3 * A.size + B.size + 3 := by
  have hwf : posSeqWF env ⟨[A], [pdecForm A p B]⟩ = true :=
    posSeqWF_pair hAp (isPosENDT_pdecForm p hAp hBp) hAe (extVarsLt_pdecForm p hAe hBe)
  obtain ⟨b1, i1, h1e, h1s, h1z⟩ := posBuf_push_pdecR b A B p
    ⟨[A], [pdecForm A p B]⟩ hA hA hwf List.mem_cons_self
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  refine ⟨b1, i1, h1e, h1s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    pdecForm, ENDTForm.size] at h1z
  omega

/-- **Proposition 3.21(4):** Given `B ⊢ B` in `b`, derives `p, B ⊢ A p (A ∨ B)` in 2 steps. -/
theorem posBuf_prop321_4 {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iB : Nat} (A B : ENDTForm n) (p : Fin n)
    (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.atom (posLit p), B], [pdecForm A p B]⟩ ∧
      b'.size ≤ b.size + 2 * A.size + 2 * B.size + 7 := by
  have hwfV : posSeqWF env ⟨[.atom (posLit p)], [.atom (posLit p)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b1, iV, h1e, h1s, h1z⟩ := posBuf_push_axId b p _ hwfV List.mem_cons_self List.mem_cons_self
  have hwf : posSeqWF env ⟨[.atom (posLit p), B], [pdecForm A p B]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT_pdecForm p hAp hBp,
      extVarsLt_pdecForm p hAe hBe, hBp, hBe, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b2, i2, h2e, h2s, h2z⟩ := posBuf_push_pdecR b1 A B p
    ⟨[.atom (posLit p), B], [pdecForm A p B]⟩ h1s (h1e _ _ hB) hwf List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨b2, i2, h1e.trans h2e, h2s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    pdecForm, ENDTForm.size] at h1z h2z
  omega

/-- **Example 3.22 (Direct Constructive Positive Medial — Forward Direction):**
Derives `P(P(A, q, B), p, P(C, q, D)) ⊢ P(P(A, p, C), q, P(B, p, D))` directly from `A ⊢ A`,
`B ⊢ B`, `C ⊢ C`, `D ⊢ D` in 13 constant-count steps without completeness search. -/
theorem posBuf_ex322_medial_fwd {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iA iB iC iD : Nat} (A B C D : ENDTForm n) (p q : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hC : b.seqAt iC = some ⟨[C], [C]⟩) (hD : b.seqAt iD = some ⟨[D], [D]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hCp : isPosENDT C = true) (hDp : isPosENDT D = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true)
    (hCe : C.extVarsLt env.env.defs.length = true) (hDe : D.extVarsLt env.env.defs.length = true) :
    let L1 := pdecForm A q B
    let L2 := pdecForm C q D
    let LHS := pdecForm L1 p L2
    let R1 := pdecForm A p C
    let R2 := pdecForm B p D
    let RHS := pdecForm R1 q R2
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[LHS], [RHS]⟩ ∧
      b'.size ≤ b.size + 45 * (A.size + B.size + C.size + D.size + 3) := by
  let L1 := pdecForm A q B
  let L2 := pdecForm C q D
  let LHS := pdecForm L1 p L2
  let R1 := pdecForm A p C
  let R2 := pdecForm B p D
  let RHS := pdecForm R1 q R2
  have hL1p : isPosENDT L1 = true := isPosENDT_pdecForm q hAp hBp
  have hL2p : isPosENDT L2 = true := isPosENDT_pdecForm q hCp hDp
  have hLHSp : isPosENDT LHS = true := isPosENDT_pdecForm p hL1p hL2p
  have hR1p : isPosENDT R1 = true := isPosENDT_pdecForm p hAp hCp
  have hR2p : isPosENDT R2 = true := isPosENDT_pdecForm p hBp hDp
  have hRHSp : isPosENDT RHS = true := isPosENDT_pdecForm q hR1p hR2p
  have hL1e : L1.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm q hAe hBe
  have hL2e : L2.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm q hCe hDe
  have hLHSe : LHS.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm p hL1e hL2e
  have hR1e : R1.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm p hAe hCe
  have hR2e : R2.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm p hBe hDe
  have hRHSe : RHS.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm q hR1e hR2e
  -- 1. `A ⊢ R1`, `p, C ⊢ R1`, `B ⊢ R2`, `p, D ⊢ R2`
  obtain ⟨b1, jAR1, h1e, h1s, h1z⟩ := posBuf_prop321_3 b A C p hA hAp hCp hAe hCe
  obtain ⟨b2, jpCR1, h2e, h2s, h2z⟩ := posBuf_prop321_4 b1 A C p (h1e _ _ hC) hAp hCp hAe hCe
  obtain ⟨b3, jBR2, h3e, h3s, h3z⟩ :=
    posBuf_prop321_3 b2 B D p ((h1e.trans h2e) _ _ hB) hBp hDp hBe hDe
  obtain ⟨b4, jpDR2, h4e, h4s, h4z⟩ :=
    posBuf_prop321_4 b3 B D p ((h1e.trans (h2e.trans h3e)) _ _ hD) hBp hDp hBe hDe
  -- 2. `q ⊢ q`
  have hwfq : posSeqWF env ⟨[.atom (posLit q)], [.atom (posLit q)]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit]
  obtain ⟨b5, jq, h5e, h5s, h5z⟩ := posBuf_push_axId b4 q _ hwfq List.mem_cons_self List.mem_cons_self
  -- 3. Four leaves into `RHS`:
  --    (a) `A ⊢ RHS` (pdecR on `A ⊢ R1` twice)
  have hwf_a : posSeqWF env ⟨[A], [RHS]⟩ = true := posSeqWF_pair hAp hRHSp hAe hRHSe
  obtain ⟨b6, jA_R, h6e, h6s, h6z⟩ := posBuf_push_pdecR b5 R1 R2 q ⟨[A], [RHS]⟩
    ((h2e.trans (h3e.trans (h4e.trans h5e))) _ _ h1s)
    ((h2e.trans (h3e.trans (h4e.trans h5e))) _ _ h1s)
    hwf_a List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  --    (b) `q, B ⊢ RHS` (pdecR on `q ⊢ q` and `B ⊢ R2`)
  have hwf_b : posSeqWF env ⟨[.atom (posLit q), B], [RHS]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit,
      hBp, hBe, hRHSp, hRHSe]
  obtain ⟨b7, jqB_R, h7e, h7s, h7z⟩ := posBuf_push_pdecR b6 R1 R2 q ⟨[.atom (posLit q), B], [RHS]⟩
    (h6e _ _ h5s) ((h4e.trans (h5e.trans h6e)) _ _ h3s) hwf_b List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  --    (c) `L1 ⊢ RHS` (pdecL on (a) and (b))
  have hwf_c : posSeqWF env ⟨[L1], [RHS]⟩ = true := posSeqWF_pair hL1p hRHSp hL1e hRHSe
  obtain ⟨b8, jL1_R, h8e, h8s, h8z⟩ := posBuf_push_pdecL b7 A B q ⟨[L1], [RHS]⟩
    (h7e _ _ h6s) h7s hwf_c List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  --    (d) `p, C ⊢ RHS` (pdecR on `p, C ⊢ R1` twice)
  have hwf_d : posSeqWF env ⟨[.atom (posLit p), C], [RHS]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit,
      hCp, hCe, hRHSp, hRHSe]
  obtain ⟨b9, jpC_R, h9e, h9s, h9z⟩ := posBuf_push_pdecR b8 R1 R2 q ⟨[.atom (posLit p), C], [RHS]⟩
    ((h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e))))) _ _ h2s)
    ((h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e))))) _ _ h2s)
    hwf_d List.mem_cons_self (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  --    (e) `p, q, D ⊢ RHS` (pdecR on `q ⊢ q` and `p, D ⊢ R2`)
  have hwf_e : posSeqWF env ⟨[.atom (posLit p), .atom (posLit q), D], [RHS]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit,
      hDp, hDe, hRHSp, hRHSe]
  obtain ⟨b10, jpqD_R, h10e, h10s, h10z⟩ := posBuf_push_pdecR b9 R1 R2 q
    ⟨[.atom (posLit p), .atom (posLit q), D], [RHS]⟩
    ((h6e.trans (h7e.trans (h8e.trans h9e))) _ _ h5s)
    ((h5e.trans (h6e.trans (h7e.trans (h8e.trans h9e)))) _ _ h4s)
    hwf_e List.mem_cons_self
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
  --    (f) `p, L2 ⊢ RHS` (pdecL on (d) and (e))
  have hwf_f : posSeqWF env ⟨[.atom (posLit p), L2], [RHS]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit,
      hL2p, hL2e, hRHSp, hRHSe]
  obtain ⟨b11, jpL2_R, h11e, h11s, h11z⟩ := posBuf_push_pdecL b10 C D q
    ⟨[.atom (posLit p), L2], [RHS]⟩ (h10e _ _ h9s) h10s hwf_f
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hX' with rfl | hX''
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hX''
          exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  --    (g) `LHS ⊢ RHS` (pdecL on (c) and (f))
  have hwf_g : posSeqWF env ⟨[LHS], [RHS]⟩ = true := posSeqWF_pair hLHSp hRHSp hLHSe hRHSe
  obtain ⟨b12, jFin, h12e, h12s, h12z⟩ := posBuf_push_pdecL b11 L1 L2 p ⟨[LHS], [RHS]⟩
    ((h9e.trans (h10e.trans h11e)) _ _ h8s) h11s hwf_g List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  refine ⟨b12, jFin,
    h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans
      (h7e.trans (h8e.trans (h9e.trans (h10e.trans (h11e.trans h12e)))))))))),
    h12s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    LHS, RHS, L1, L2, R1, R2, pdecForm, ENDTForm.size] at h5z h6z h7z h8z h9z h10z h11z h12z
  omega

/-- **Example 3.22 (Direct Constructive Positive Medial — Backward Direction):**
Immediate by swapping `(p ↔ q, B ↔ C)` in `posBuf_ex322_medial_fwd`. -/
theorem posBuf_ex322_medial_bwd {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {iA iB iC iD : Nat} (A B C D : ENDTForm n) (p q : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hC : b.seqAt iC = some ⟨[C], [C]⟩) (hD : b.seqAt iD = some ⟨[D], [D]⟩)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hCp : isPosENDT C = true) (hDp : isPosENDT D = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true)
    (hCe : C.extVarsLt env.env.defs.length = true) (hDe : D.extVarsLt env.env.defs.length = true) :
    let L1 := pdecForm A q B
    let L2 := pdecForm C q D
    let LHS := pdecForm L1 p L2
    let R1 := pdecForm A p C
    let R2 := pdecForm B p D
    let RHS := pdecForm R1 q R2
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[RHS], [LHS]⟩ ∧
      b'.size ≤ b.size + 45 * (A.size + B.size + C.size + D.size + 3) := by
  obtain ⟨b', idx, he, hs, hz⟩ :=
    posBuf_ex322_medial_fwd b A C B D q p hA hC hB hD hAp hCp hBp hDp hAe hCe hBe hDe
  exact ⟨b', idx, he, hs, by omega⟩

/-- **Corollary 3.23 (Das–Delkos 2025 — Deep Inference):** From `Γ, A ⊢ Δ, A'` and `Γ, B ⊢ Δ, B'`
(together with `A' ⊢ A'` and `B' ⊢ B'`), derives `Γ, A p (A ∨ B) ⊢ Δ, A' p (A' ∨ B')` in 6 steps. -/
theorem posBuf_cor323_deepInf {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    {i1 i2 iA' iB' : Nat} (Γ Δ : List (ENDTForm n)) (A B A' B' : ENDTForm n) (p : Fin n)
    (h1 : b.seqAt i1 = some ⟨A :: Γ, A' :: Δ⟩)
    (h2 : b.seqAt i2 = some ⟨B :: Γ, B' :: Δ⟩)
    (hA'id : b.seqAt iA' = some ⟨[A'], [A']⟩)
    (hB'id : b.seqAt iB' = some ⟨[B'], [B']⟩)
    (hΓp : ∀ X ∈ Γ, isPosENDT X = true) (hΔp : ∀ Y ∈ Δ, isPosENDT Y = true)
    (hΓe : ∀ X ∈ Γ, X.extVarsLt env.env.defs.length = true)
    (hΔe : ∀ Y ∈ Δ, Y.extVarsLt env.env.defs.length = true)
    (hAp : isPosENDT A = true) (hBp : isPosENDT B = true)
    (hA'p : isPosENDT A' = true) (hB'p : isPosENDT B' = true)
    (hAe : A.extVarsLt env.env.defs.length = true) (hBe : B.extVarsLt env.env.defs.length = true)
    (hA'e : A'.extVarsLt env.env.defs.length = true)
    (hB'e : B'.extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧
      b'.seqAt idx = some ⟨pdecForm A p B :: Γ, pdecForm A' p B' :: Δ⟩ ∧
      b'.size ≤ b.size + 3 * ((Γ.map ENDTForm.size).sum + (Δ.map ENDTForm.size).sum) +
        3 * A.size + 2 * B.size + 11 * A'.size + 6 * B'.size + 22 := by
  let P := pdecForm A p B
  let P' := pdecForm A' p B'
  have hPp : isPosENDT P = true := isPosENDT_pdecForm p hAp hBp
  have hP'p : isPosENDT P' = true := isPosENDT_pdecForm p hA'p hB'p
  have hPe : P.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm p hAe hBe
  have hP'e : P'.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm p hA'e hB'e
  -- 1. `A' ⊢ P'` (`Prop 3.21(3)`) and `p, B' ⊢ P'` (`Prop 3.21(4)`)
  obtain ⟨b1, j3, h1e, h1s, h1z⟩ := posBuf_prop321_3 b A' B' p hA'id hA'p hB'p hA'e hB'e
  obtain ⟨b2, j4, h2e, h2s, h2z⟩ :=
    posBuf_prop321_4 b1 A' B' p (h1e _ _ hB'id) hA'p hB'p hA'e hB'e
  -- 2. Cut `A :: Γ ⊢ A' :: Δ` with `A' ⊢ P'` -> `A :: Γ ⊢ P' :: Δ`
  have hwf_c1 : posSeqWF env ⟨A :: Γ, P' :: Δ⟩ = true := by
    apply posSeqWF_mk
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; exact hAp; exact hΓp X hX'
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'p; exact hΔp Y hY'
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; exact hAe; exact hΓe X hX'
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'e; exact hΔe Y hY'
  obtain ⟨b3, jc1, h3e, h3s, h3z⟩ := posBuf_push_cut b2 A' ⟨A :: Γ, P' :: Δ⟩
    ((h1e.trans h2e) _ _ h1) (h2e _ _ h1s) hA'p hA'e hwf_c1
    (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hY'))
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  -- 3. Cut `B :: Γ ⊢ B' :: Δ` with `p, B' ⊢ P'` -> `p :: B :: Γ ⊢ P' :: Δ`
  have hwf_c2 : posSeqWF env ⟨.atom (posLit p) :: B :: Γ, P' :: Δ⟩ = true := by
    apply posSeqWF_mk
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'; rfl
      rcases List.mem_cons.mp hX' with rfl | hX''; exact hBp; exact hΓp X hX''
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'p; exact hΔp Y hY'
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'; rfl
      rcases List.mem_cons.mp hX' with rfl | hX''; exact hBe; exact hΓe X hX''
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'e; exact hΔe Y hY'
  obtain ⟨b4, jc2, h4e, h4s, h4z⟩ := posBuf_push_cut b3 B'
    ⟨.atom (posLit p) :: B :: Γ, P' :: Δ⟩
    ((h1e.trans (h2e.trans h3e)) _ _ h2) (h3e _ _ h2s) hB'p hB'e hwf_c2
    (fun X hX => List.mem_cons_of_mem _ hX)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hY'))
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  -- 4. `pdecL` on `jc1` and `jc2` -> `P :: Γ ⊢ P' :: Δ`
  have hwf_f : posSeqWF env ⟨P :: Γ, P' :: Δ⟩ = true := by
    apply posSeqWF_mk
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; exact hPp; exact hΓp X hX'
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'p; exact hΔp Y hY'
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; exact hPe; exact hΓe X hX'
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; exact hP'e; exact hΔe Y hY'
  obtain ⟨b5, jFin, h5e, h5s, h5z⟩ := posBuf_push_pdecL b4 A B p ⟨P :: Γ, P' :: Δ⟩
    (h4e _ _ h3s) h4s hwf_f List.mem_cons_self
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX'))
    (fun _ h => h)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hX' with rfl | hX''
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX'')))
    (fun _ h => h)
  refine ⟨b5, jFin, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), h5s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.sum_cons, P, P', pdecForm, ENDTForm.size] at h3z h4z h5z
  omega

end PNP.PositiveBranchingSequentCore

