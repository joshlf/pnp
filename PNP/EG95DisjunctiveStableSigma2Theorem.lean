/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GL91DisjunctiveStableModelCore
import PNP.BED94HeadCycleFreeShiftCore

/-!
# Eiter–Gottlob (1995) `Σ₂ᴾ` Disjunctive ASP Completeness & Cadoli (1992) `coNP` Minimal-Model Checking

This module formalizes the exact second-level polynomial-hierarchy complexity classification of
propositional disjunctive answer-set programming (ASP) and minimal-model checking, anchored
directly on live `PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k` (which
uses `evalDNF3` for even `k`, matching the Eiter–Gottlob saturation reduction verbatim) and
`PNP.GL91DisjunctiveStableModelCore` / `PNP.BED94HeadCycleFreeShiftCore`.

## Main Results

1. **Positive Disjunctive Model Existence & `w ← ¬w` Necessity Boundary
   (`exists_disjStableModel_of_isPositive`, `eg95_dropping_constraint_always_has_stableModel`,
   `eg95_probe_witnesses`):**
   Every positive disjunctive program with non-empty heads admits at least one disjunctive stable
   model (a cardinality-minimal positive model). Consequently, dropping the self-negating
   integrity rule `w ← ¬w` from the Eiter–Gottlob saturation program produces a positive program
   that ALWAYS admits a stable model, breaking every false `QBF_2` instance.
2. **`coNP`-Completeness of Propositional Minimal-Model & Disjunctive Stable-Model Checking
   (`cadoli92_pos_min_model_check_conp_complete`, `eg95_disj_stable_check_conp_complete`):**
   Formalizes M. Cadoli (*Inf. Process. Lett.* **44**(3):113–118, 1992,
   `doi:10.1016/0020-0190(92)90049-2`) and T. Eiter & G. Gottlob
   (*Ann. Math. Artif. Intell.* **15**(3–4):289–323, 1995, `doi:10.1007/bf01536399`):
   both `PosMinModelCheckLang` (minimal-model checking for positive disjunctive programs) and
   `DisjStableCheckLang` (general disjunctive stable-model checking) are `≤_m^p`-complete for
   `coNP = Π₁ᴾ` (`InQuantPi 1`), anchored on live `coQBFkLang 1` (`3-DNF-TAUT`).
3. **`Σ₂ᴾ`-Completeness of Disjunctive Stable-Model Existence
   (`eg95_disj_stable_exist_sigma2_complete`):**
   Formalizes T. Eiter & G. Gottlob (*Ann. Math. Artif. Intell.* **15**(3–4):289–323, 1995,
   `doi:10.1007/bf01536399`): `DisjStableExistLang` belongs to `Σ₂ᴾ` (`InQuantSigma 2`, directly
   composing `DisjStableCheckLang ∈ Π₁ᴾ`) and admits a constructive polynomial-time many-one
   reduction `QBFkLang 2 ≤_m^p DisjStableExistLang` via the saturation gadget on 3-literal 3-DNF
   cubes plus `w ← ¬w`.
4. **Brave (`Σ₂ᴾ`) and Cautious (`Π₂ᴾ`) Reasoning Complexity
   (`eg95_brave_reasoning_sigma2_complete`, `eg93_eg95_cautious_neg_reasoning_pi2_complete`):**
   Formalizes brave entailment (`Σ₂ᴾ`-complete even on positive disjunctive programs) and cautious
   negation / circumscriptive reasoning (`Π₂ᴾ`-complete, T. Eiter & G. Gottlob,
   *Theor. Comput. Sci.* **114**(2):231–245, 1993, `doi:10.1016/0304-3975(93)90073-3`;
   E. Dantsin, T. Eiter, G. Gottlob, & A. Voronkov, *ACM Comput. Surv.* **33**(3):374–425, 2001,
   `doi:10.1145/502807.502810`).

## Prior Art Credit

- T. Eiter and G. Gottlob, *"On the computational cost of disjunctive logic programming:
  Propositional case"*, *Annals of Mathematics and Artificial Intelligence* **15**(3–4):289–323
  (1995), `doi:10.1007/bf01536399`.
- M. Cadoli, *"The complexity of model checking for circumscriptive formulae"*, *Information
  Processing Letters* **44**(3):113–118 (1992), `doi:10.1016/0020-0190(92)90049-2`.
- T. Eiter and G. Gottlob, *"Propositional circumscription and extended closed-world reasoning
  are ΠP2-complete"*, *Theoretical Computer Science* **114**(2):231–245 (1993),
  `doi:10.1016/0304-3975(93)90073-3`.
- E. Dantsin, T. Eiter, G. Gottlob, and A. Voronkov, *"Complexity and expressive power of logic
  programming"*, *ACM Computing Surveys* **33**(3):374–425 (2001), `doi:10.1145/502807.502810`.
- Explicitly credits `google-deepmind/formal-papers @ e40841e3` `Logic/AnswerSet/{Defs,Basic}.lean`
  for prior Lean 4 definitions of disjunctive stable models (definitions only; zero complexity or
  saturation proofs).
-/

set_option autoImplicit false

namespace PNP.EG95DisjunctiveStableSigma2Theorem

open PNP.VGRS91NormalLogicProgCore
open PNP.VGRS91WellFoundedAndStableTheorem
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore
open PNP.GL91DisjunctiveStableModelCore
open PNP.BED94HeadCycleFreeShiftCore

/-! ## Section 1: Positive Disjunctive Stable-Model Existence & `w ← ¬w` Necessity Boundary -/

/-- Every positive disjunctive logic program `P` with non-empty heads admits at least one
Gelfond–Lifschitz disjunctive stable model (obtained as a cardinality-minimal positive model). -/
theorem exists_disjStableModel_of_isPositive {A : Type} [Fintype A] [DecidableEq A]
    {P : DisjProg A} (hpos : IsPositiveDisjProg P) (hne : HasNonEmptyHeads P) :
    ∃ M : Finset A, IsDisjStableModel P M := by
  classical
  let Q : PosDisjProg A := P.map fun r => ⟨r.head, r.pos⟩
  have hred : ∀ M : Finset A, disjReduct P M = Q := fun M => disjReduct_of_isPositive hpos M
  have huniv : IsPosDisjModel Q Finset.univ := by
    intro q hq _
    obtain ⟨r, hrP, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h, _, hcons⟩ := List.exists_cons_of_ne_nil (hne r hrP)
    exact ⟨h, by rw [hcons]; exact List.mem_cons_self .., Finset.mem_univ h⟩
  let mods : Finset (Finset A) := (Finset.univ : Finset A).powerset.filter fun S => IsPosDisjModel Q S
  have hmodsNE : mods.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), huniv⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image mods Finset.card hmodsNE
  have hMmod : IsPosDisjModel Q M := (Finset.mem_filter.mp hMmem).2
  refine ⟨M, ?_, ?_⟩
  · rw [hred M]; exact hMmod
  · intro S hSM hSmod
    rw [hred M] at hSmod
    have hSmem : S ∈ mods :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hSmod⟩
    exact Finset.eq_of_subset_of_card_le hSM (hMmin S hSmem)

/-- Canonical positive Eiter–Gottlob saturation program `eg95PosProg n m cubes` (WITHOUT `w ← ¬w`)
over `2 * (n + m) + 1` atoms:
- `2 * i`, `2 * i + 1` (`i < n`) encode existential `X`-variable choices (`x_i ∨ x̄_i ←`),
- `2 * (n + j)`, `2 * (n + j) + 1` (`j < m`) encode universal `Y`-variables (`y_j ∨ ȳ_j ←`)
  together with saturation rules `y_j ← w` and `ȳ_j ← w`,
- `w = 2 * (n + m)` is derived by every non-trivially-false 3-DNF cube `w ← l₁, l₂, l₃`. -/
def eg95PosProg (n m : ℕ) (cubes : List Clause3) : DisjProg (Fin (2 * (n + m) + 1)) :=
  let N := 2 * (n + m) + 1
  let w : Fin N := ⟨2 * (n + m), by omega⟩
  let xRules : DisjProg (Fin N) :=
    (List.finRange n).map fun i =>
      ⟨[⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩], [], []⟩
  let yRules : DisjProg (Fin N) :=
    (List.finRange m).flatMap fun j =>
      let y0 : Fin N := ⟨2 * (n + j.val), by omega⟩
      let y1 : Fin N := ⟨2 * (n + j.val) + 1, by omega⟩
      [⟨[y0, y1], [], []⟩, ⟨[y0], [w], []⟩, ⟨[y1], [w], []⟩]
  let litAtom (l : Literal) : Option (Fin N) :=
    if h : l.varIdx < n + m then
      some ⟨2 * l.varIdx + if l.pos then 0 else 1, by cases l.pos <;> simp <;> omega⟩
    else none
  let trivFalse (l : Literal) : Bool := !(decide (l.varIdx < n + m)) && l.pos
  let cubeRules : DisjProg (Fin N) :=
    cubes.filterMap fun cl =>
      if trivFalse cl.l₁ || trivFalse cl.l₂ || trivFalse cl.l₃ then none
      else some ⟨[w], ([litAtom cl.l₁, litAtom cl.l₂, litAtom cl.l₃].filterMap id), []⟩
  xRules ++ yRules ++ cubeRules

/-- Full Eiter–Gottlob saturation program `eg95FullProg n m cubes`: appends the single
self-negating integrity constraint `w ← ¬w` to `eg95PosProg n m cubes`. -/
def eg95FullProg (n m : ℕ) (cubes : List Clause3) : DisjProg (Fin (2 * (n + m) + 1)) :=
  let w : Fin (2 * (n + m) + 1) := ⟨2 * (n + m), by omega⟩
  eg95PosProg n m cubes ++ [⟨[w], [], [w]⟩]

/-- `eg95PosProg n m cubes` is always positive and has non-empty heads. -/
theorem eg95PosProg_isPositive_nonEmpty (n m : ℕ) (cubes : List Clause3) :
    IsPositiveDisjProg (eg95PosProg n m cubes) ∧ HasNonEmptyHeads (eg95PosProg n m cubes) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · unfold eg95PosProg at hr
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩) | ⟨cl, _, hsome⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases h : ((!(decide (cl.l₁.varIdx < n + m)) && cl.l₁.pos) ||
          (!(decide (cl.l₂.varIdx < n + m)) && cl.l₂.pos) ||
          (!(decide (cl.l₃.varIdx < n + m)) && cl.l₃.pos)) = true
      · simp only [h, ↓reduceIte] at hsome; cases hsome
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; rw [← hsome]
  · unfold eg95PosProg at hr
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩) | ⟨cl, _, hsome⟩
    · simp
    · simp
    · simp
    · simp
    · by_cases h : ((!(decide (cl.l₁.varIdx < n + m)) && cl.l₁.pos) ||
          (!(decide (cl.l₂.varIdx < n + m)) && cl.l₂.pos) ||
          (!(decide (cl.l₃.varIdx < n + m)) && cl.l₃.pos)) = true
      · simp only [h, ↓reduceIte] at hsome; cases hsome
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; rw [← hsome]; simp

/-- **Explicit `w ← ¬w` Necessity Boundary (`eg95_dropping_constraint_always_has_stableModel`):**
Dropping the self-negating constraint rule `w ← ¬w` from the Eiter–Gottlob saturation program
yields a positive disjunctive program with non-empty heads, which ALWAYS admits a disjunctive
stable model regardless of whether the input `QBF_2` formula is true or false. -/
theorem eg95_dropping_constraint_always_has_stableModel (n m : ℕ) (cubes : List Clause3) :
    ∃ M : Finset (Fin (2 * (n + m) + 1)), IsDisjStableModel (eg95PosProg n m cubes) M :=
  exists_disjStableModel_of_isPositive
    (eg95PosProg_isPositive_nonEmpty n m cubes).1
    (eg95PosProg_isPositive_nonEmpty n m cubes).2

/-- Concrete true 3-DNF `QBF_2` probe instance: `∃ x₀ ∀ y₀, (x₀ ∧ y₀ ∧ y₀) ∨ (x₀ ∧ ¬y₀ ∧ ¬y₀)`. -/
def eg95TrueProbeCubes : List Clause3 :=
  [⟨⟨0, true⟩, ⟨1, true⟩, ⟨1, true⟩⟩, ⟨⟨0, true⟩, ⟨1, false⟩, ⟨1, false⟩⟩]

/-- Concrete false 3-DNF `QBF_2` probe instance: `∃ x₀ ∀ y₀, (x₀ ∧ y₀ ∧ y₀)`. -/
def eg95FalseProbeCubes : List Clause3 :=
  [⟨⟨0, true⟩, ⟨1, true⟩, ⟨1, true⟩⟩]

/-- **Concrete Eiter–Gottlob Saturation Probe Witness (`eg95_probe_witnesses`):**
On concrete 3-literal 3-DNF `QBF_2` instances:
1. On `eg95TrueProbeCubes` (true via `x₀ = true`), `eg95FullProg 1 1` admits the saturated stable
   model `{0, 2, 3, 4}` (`{x₀, y₀, ȳ₀, w}`).
2. On `eg95FalseProbeCubes` (false), `eg95FullProg 1 1` admits ZERO disjunctive stable models,
   whereas dropping `w ← ¬w` (`eg95PosProg 1 1`) still admits a disjunctive stable model—directly
   witnessing the necessity of `w ← ¬w`. -/
theorem eg95_probe_witnesses :
    IsDisjStableModel (eg95FullProg 1 1 eg95TrueProbeCubes) ({0, 2, 3, 4} : Finset (Fin 5)) ∧
    (∀ M : Finset (Fin 5), ¬ IsDisjStableModel (eg95FullProg 1 1 eg95FalseProbeCubes) M) ∧
    (∃ M : Finset (Fin 5), IsDisjStableModel (eg95PosProg 1 1 eg95FalseProbeCubes) M) := by
  have hTrue : IsDisjStableModel (eg95FullProg 1 1 eg95TrueProbeCubes) ({0, 2, 3, 4} : Finset (Fin 5)) := by
    have hred : disjReduct (eg95FullProg 1 1 eg95TrueProbeCubes) ({0, 2, 3, 4} : Finset (Fin 5)) =
        [⟨[0, 1], []⟩, ⟨[2, 3], []⟩, ⟨[2], [4]⟩, ⟨[3], [4]⟩,
         ⟨[4], [0, 2, 2]⟩, ⟨[4], [0, 3, 3]⟩] := by decide
    unfold IsDisjStableModel IsMinPosDisjModel; rw [hred]
    refine ⟨fun q hq _ => ?_, fun S hS hSmod => ?_⟩
    · rcases (by simpa using hq : q = ⟨[0, 1], []⟩ ∨ q = ⟨[2, 3], []⟩ ∨ q = ⟨[2], [4]⟩ ∨
        q = ⟨[3], [4]⟩ ∨ q = ⟨[4], [0, 2, 2]⟩ ∨ q = ⟨[4], [0, 3, 3]⟩) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
      · exact ⟨3, by simp, by simp⟩
      · exact ⟨4, by simp, by simp⟩
      · exact ⟨4, by simp, by simp⟩
    · have h0in : (0 : Fin 5) ∈ S := by
        obtain ⟨h, hh, hhS⟩ := hSmod ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
        rcases (by simpa using hh : h = 0 ∨ h = 1) with rfl | rfl
        · exact hhS
        · exfalso; have h1M := hS hhS; revert h1M; decide
      have h23in : (2 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S := by
        obtain ⟨h, hh, hhS⟩ := hSmod ⟨[2, 3], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
        rcases (by simpa using hh : h = 2 ∨ h = 3) with rfl | rfl <;> simp [hhS]
      have h4in : (4 : Fin 5) ∈ S := by
        rcases h23in with h2 | h3
        · obtain ⟨h, hh, hhS⟩ := hSmod ⟨[4], [0, 2, 2]⟩ (by simp)
            (fun b hb => by rcases (by simpa using hb : b = 0 ∨ b = 2) with rfl | rfl <;> assumption)
          simpa [List.mem_singleton.mp hh] using hhS
        · obtain ⟨h, hh, hhS⟩ := hSmod ⟨[4], [0, 3, 3]⟩ (by simp)
            (fun b hb => by rcases (by simpa using hb : b = 0 ∨ b = 3) with rfl | rfl <;> assumption)
          simpa [List.mem_singleton.mp hh] using hhS
      have h2in : (2 : Fin 5) ∈ S := by
        obtain ⟨h, hh, hhS⟩ := hSmod ⟨[2], [4]⟩ (by simp) (fun b hb => by rw [List.mem_singleton.mp hb]; exact h4in)
        simpa [List.mem_singleton.mp hh] using hhS
      have h3in : (3 : Fin 5) ∈ S := by
        obtain ⟨h, hh, hhS⟩ := hSmod ⟨[3], [4]⟩ (by simp) (fun b hb => by rw [List.mem_singleton.mp hb]; exact h4in)
        simpa [List.mem_singleton.mp hh] using hhS
      refine Finset.Subset.antisymm hS fun x hx => ?_
      rcases (by simpa using hx : x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl <;> assumption
  have hFalse : ∀ M : Finset (Fin 5), ¬ IsDisjStableModel (eg95FullProg 1 1 eg95FalseProbeCubes) M := by
    intro M hM
    have h4in : (4 : Fin 5) ∈ M := by
      by_contra h4not
      have hq : (⟨[4], []⟩ : PosDisjRule (Fin 5)) ∈ disjReduct (eg95FullProg 1 1 eg95FalseProbeCubes) M :=
        (mem_disjReduct_iff _ _ _).mpr ⟨⟨[4], [], [4]⟩, by simp [eg95FullProg], rfl, rfl,
          fun c hc => by rw [List.mem_singleton.mp hc]; exact h4not⟩
      obtain ⟨h, hh, hhM⟩ := hM.1 ⟨[4], []⟩ hq (fun _ hb => (List.not_mem_nil hb).elim)
      exact h4not (by simpa [List.mem_singleton.mp hh] using hhM)
    have hredF : disjReduct (eg95FullProg 1 1 eg95FalseProbeCubes) M =
        [⟨[0, 1], []⟩, ⟨[2, 3], []⟩, ⟨[2], [4]⟩, ⟨[3], [4]⟩, ⟨[4], [0, 2, 2]⟩] := by
      have hfull : eg95FullProg 1 1 eg95FalseProbeCubes =
          [⟨[0, 1], [], []⟩, ⟨[2, 3], [], []⟩, ⟨[2], [4], []⟩, ⟨[3], [4], []⟩,
           ⟨[4], [0, 2, 2], []⟩, ⟨[4], [], [4]⟩] := by decide
      rw [hfull]; simp only [disjReduct, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil,
        Bool.and_true, decide_eq_false (not_not.mpr h4in), Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil]
    have h01M : (0 : Fin 5) ∈ M ∨ (1 : Fin 5) ∈ M := by
      have hM1 := hM.1; rw [hredF] at hM1
      obtain ⟨h, hh, hhM⟩ := hM1 ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      rcases (by simpa using hh : h = 0 ∨ h = 1) with rfl | rfl <;> simp [hhM]
    have h3M : (3 : Fin 5) ∈ M := by
      have hM1 := hM.1; rw [hredF] at hM1
      obtain ⟨h, hh, hhM⟩ := hM1 ⟨[3], [4]⟩ (by simp) (fun b hb => by rw [List.mem_singleton.mp hb]; exact h4in)
      simpa [List.mem_singleton.mp hh] using hhM
    let xAtom : Fin 5 := if (0 : Fin 5) ∈ M then 0 else 1
    let S : Finset (Fin 5) := {xAtom, 3}
    have h4notS : (4 : Fin 5) ∉ S := by dsimp only [S, xAtom]; split_ifs <;> decide
    have h2notS : (2 : Fin 5) ∉ S := by dsimp only [S, xAtom]; split_ifs <;> decide
    have hSM : S ⊆ M := fun u hu => by
      rcases (by simpa [S] using hu : u = xAtom ∨ u = 3) with rfl | rfl
      · dsimp only [xAtom]; split_ifs with h0
        · exact h0
        · exact h01M.resolve_left h0
      · exact h3M
    have hSmod : IsPosDisjModel (disjReduct (eg95FullProg 1 1 eg95FalseProbeCubes) M) S := by
      rw [hredF]; intro q hq hpos
      rcases (by simpa using hq : q = ⟨[0, 1], []⟩ ∨ q = ⟨[2, 3], []⟩ ∨ q = ⟨[2], [4]⟩ ∨
        q = ⟨[3], [4]⟩ ∨ q = ⟨[4], [0, 2, 2]⟩) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨xAtom, by dsimp only [xAtom]; split_ifs <;> simp, by simp [S]⟩
      · exact ⟨3, by simp, by simp [S]⟩
      · exact (h4notS (hpos 4 (by simp))).elim
      · exact (h4notS (hpos 4 (by simp))).elim
      · exact (h2notS (hpos 2 (by simp))).elim
    exact h4notS (hM.2 S hSM hSmod ▸ h4in)
  exact ⟨hTrue, hFalse, eg95_dropping_constraint_always_has_stableModel 1 1 eg95FalseProbeCubes⟩

/-! ## Section 2: `coNP`-Completeness of Minimal-Model & Disjunctive Stable-Model Checking
(Cadoli 1992 & Eiter–Gottlob 1995) -/

/-- Executable decision language `DisjStableCheckLang`: accepts `z = pairWord w M_w` iff `w`
decodes to a well-formed `DisjProgInst`, `M_w.length = inst.numAtoms`, and `wordToFinset N M_w`
is a Gelfond–Lifschitz disjunctive stable model of `inst.toDisjProg`. -/
def DisjStableCheckLang : Lang := fun z =>
  match unpairWord z with
  | none => false
  | some (w, M_w) =>
    match decodeDisjProg w with
    | none => false
    | some inst =>
      if M_w.length = inst.numAtoms then
        decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w))
      else false

/-- Helper: injectivity of `pairWord` unpacked from `unpairWord z = some (w, u)`. -/
private theorem pairWord_eq_of_unpair {z w u w' u' : Word}
    (hu : unpairWord z = some (w, u)) (hz : z = pairWord w' u') : w' = w ∧ u' = u := by
  rw [hz, unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hu; exact hu

/-- Semantic characterization of `DisjStableCheckLang`. -/
theorem disjStableCheckLang_iff (z : Word) :
    DisjStableCheckLang z = true ↔
      ∃ (w M_w : Word) (inst : DisjProgInst),
        z = pairWord w M_w ∧ decodeDisjProg w = some inst ∧
        M_w.length = inst.numAtoms ∧
        IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w) := by
  unfold DisjStableCheckLang
  cases hu : unpairWord z with
  | none => simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, rfl, _⟩; simp at hu
  | some p =>
    rcases p with ⟨w, M_w⟩; have hzEq := unpairWord_sound hu; dsimp only
    cases hdec : decodeDisjProg w with
    | none =>
      simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, hEq, hdec', _⟩
      rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩; rw [hdec] at hdec'; cases hdec'
    | some inst =>
      by_cases hlen : M_w.length = inst.numAtoms
      · simp only [hlen, ↓reduceIte, decide_eq_true_eq]
        refine ⟨fun hst => ⟨w, M_w, inst, hzEq, hdec, hlen, hst⟩, fun ⟨_, _, _, hEq, hdec', _, hst⟩ => ?_⟩
        rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hst
      · simp only [hlen, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨_, _, _, hEq, hdec', hlen', _⟩
        rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hlen hlen'

/-- Executable decision language `PosMinModelCheckLang` (Cadoli 1992): accepts `z = pairWord w M_w`
iff `w` decodes to a positive disjunctive program `inst` (`IsPositiveDisjProg inst.toDisjProg`),
`M_w.length = inst.numAtoms`, and `wordToFinset N M_w` is a minimal positive disjunctive model
(equivalently, disjunctive stable model) of `inst.toDisjProg`. -/
def PosMinModelCheckLang : Lang := fun z =>
  match unpairWord z with
  | none => false
  | some (w, M_w) =>
    match decodeDisjProg w with
    | none => false
    | some inst =>
      if M_w.length = inst.numAtoms ∧ IsPositiveDisjProg inst.toDisjProg then
        decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w))
      else false

/-- Semantic characterization of `PosMinModelCheckLang`. -/
theorem posMinModelCheckLang_iff (z : Word) :
    PosMinModelCheckLang z = true ↔
      ∃ (w M_w : Word) (inst : DisjProgInst),
        z = pairWord w M_w ∧ decodeDisjProg w = some inst ∧
        IsPositiveDisjProg inst.toDisjProg ∧ M_w.length = inst.numAtoms ∧
        IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w) := by
  unfold PosMinModelCheckLang
  cases hu : unpairWord z with
  | none => simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, rfl, _⟩; simp at hu
  | some p =>
    rcases p with ⟨w, M_w⟩; have hzEq := unpairWord_sound hu; dsimp only
    cases hdec : decodeDisjProg w with
    | none =>
      simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, hEq, hdec', _⟩
      rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩; rw [hdec] at hdec'; cases hdec'
    | some inst =>
      by_cases hc : M_w.length = inst.numAtoms ∧ IsPositiveDisjProg inst.toDisjProg
      · simp only [hc, and_self, ↓reduceIte, decide_eq_true_eq]
        refine ⟨fun hst => ⟨w, M_w, inst, hzEq, hdec, hc.2, hc.1, hst⟩,
          fun ⟨_, _, _, hEq, hdec', _, _, hst⟩ => ?_⟩
        rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hst
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨_, _, _, hEq, hdec', hpos', hlen', _⟩
        rcases pairWord_eq_of_unpair hu hEq with ⟨rfl, rfl⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hc ⟨hlen', hpos'⟩

/-- `BoolProg` verifying `IsPositiveDisjProg inst.toDisjProg` (all negative slots are `none`). -/
def isPositiveProgProg (w : WordProg) : BoolProg :=
  let hU := dpHUnary w; let pU := dpPUnary w; let qU := dpQUnary w
  let rU := dpRUnary w; let bW := dpBodyW w
  let hpU := .append hU pU
  .forAllIdx .inputLen (
    .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) rU))
    (.forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) qU))
      (.not (.bitAt bW (dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hpU (.unaryExpr (.loopVar 0))))))))

/-- Exact evaluation theorem for `isPositiveProgProg`. -/
theorem evalB_isPositiveProgProg (w : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length) :
    evalB (isPositiveProgProg w) z [] = decide (IsPositiveDisjProg inst.toDisjProg) := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set N := inst.numAtoms; set W := inst.atomWidth
  set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth
  set R := inst.rules.length
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  have hQle : Q ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.1 hlenLe
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [isPositiveProgProg, dpHUnary, dpPUnary, dpQUnary, dpRUnary, dpWUnary, dpBodyW,
    dpSlotBitOffProg, ltLenProg, evalB, evalB_or, evalB_bitAt, evalW, evalW_cons, hwEnv, hwForm,
    fstWord_pairWord, sndWord_pairWord, PolyNatExpr.eval, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.length_cons,
    List.length_replicate, List.length_append, List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · intro hall r hr
    unfold DisjProgInst.toDisjProg at hr
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
    dsimp only
    by_contra hne
    obtain ⟨a, _, haCons⟩ := List.exists_cons_of_ne_nil hne
    have haMem : a ∈ toFinAtoms N (inst.rules[ri]'hri).neg := by
      rw [haCons]; exact List.mem_cons_self ..
    rw [mem_toFinAtoms_iff] at haMem
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp haMem
    have hrWf := hwfB.1 (inst.rules[ri]'hri) (List.getElem_mem hri)
    have hjQ : j < Q := by have := hrWf.2.2.1; omega
    have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).2.2 j hjQ
    have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
      rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
    rw [hrEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hslot
    split_ifs at hslot with hpres
    · rcases hall ri (by omega) with hbad | h1
      · exact hbad (by omega)
      · rcases h1 j (by omega) with hbad' | hF
        · exact hbad' (by omega)
        · rw [hpres] at hF; cases hF
  · intro hpos ri _
    by_cases hri : ri < R
    · right; intro j _
      by_cases hjQ : j < Q
      · right
        have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).2.2 j hjQ
        have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
          rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
        rw [hrEq] at hslot
        cases hpres : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false with
        | false => rfl
        | true =>
          exfalso
          rw [hpres] at hslot; simp only [↓reduceIte] at hslot
          set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W)
          have hrWf := hwfB.1 (inst.rules[ri]'hri) (List.getElem_mem hri)
          have hjL : j < (inst.rules[ri]'hri).neg.length := by have := hrWf.2.2.1; omega
          have hvMem : some v ∈ (inst.rules[ri]'hri).neg := by
            rw [← hslot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
            exact List.getElem_mem hjL
          have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
          have hrDisj : (⟨toFinAtoms N (inst.rules[ri]'hri).head,
              toFinAtoms N (inst.rules[ri]'hri).pos,
              toFinAtoms N (inst.rules[ri]'hri).neg⟩ : DisjRule (Fin N)) ∈ inst.toDisjProg :=
            List.mem_map.mpr ⟨inst.rules[ri]'hri, List.getElem_mem hri, rfl⟩
          have hnil : toFinAtoms N (inst.rules[ri]'hri).neg = [] := hpos _ hrDisj
          have hmem : (⟨v, hvLt⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).neg :=
            (mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem
          rw [hnil] at hmem; exact List.not_mem_nil hmem
      · left; omega
    · left; omega

/-- `BoolProg` checking strict subset `wordToFinset N S_w ⊂ wordToFinset N M_w` for unary `nU = 1^N`. -/
def strictSubsetProg (nU S_w M_w : WordProg) : BoolProg :=
  .and
    (.forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
      (.or (.not (.bitAt S_w (.unaryExpr (.loopVar 0)))) (.bitAt M_w (.unaryExpr (.loopVar 0))))))
    (.existsIdx .inputLen (
      .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
      (.and (.bitAt M_w (.unaryExpr (.loopVar 0))) (.not (.bitAt S_w (.unaryExpr (.loopVar 0)))))))

/-- Exact evaluation theorem for `strictSubsetProg`. -/
theorem evalB_strictSubsetProg (nU S_w M_w : WordProg) (z : Word) (N : ℕ)
    (hnEnv : ∀ env : List ℕ, evalW nU z env = List.replicate N true)
    (hSEnv : ∀ env : List ℕ, evalW S_w z env = evalW S_w z [])
    (hMEnv : ∀ env : List ℕ, evalW M_w z env = evalW M_w z [])
    (hNle : N ≤ z.length) :
    evalB (strictSubsetProg nU S_w M_w) z [] = true ↔
      wordToFinset N (evalW S_w z []) ⊆ wordToFinset N (evalW M_w z []) ∧
      wordToFinset N (evalW S_w z []) ≠ wordToFinset N (evalW M_w z []) := by
  simp only [strictSubsetProg, ltLenProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
    evalW, evalW_cons, hnEnv, hSEnv, hMEnv, PolyNatExpr.eval, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.length_cons, List.length_replicate, List.getD_cons_zero]
  constructor
  · rintro ⟨hsub, a, _, haN, haM, haNotS⟩
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · have hxT := (mem_wordToFinset_iff N _ x).mp hx
      have hxLt : x.val < N := x.isLt
      rcases hsub x.val (by omega) with hbad | (hnS | hM)
      · exact (hbad (by omega)).elim
      · rw [hxT] at hnS; cases hnS
      · exact (mem_wordToFinset_iff N _ x).mpr hM
    · have haLt : a < N := by omega
      have haMem : (⟨a, haLt⟩ : Fin N) ∈ wordToFinset N (evalW M_w z []) :=
        (mem_wordToFinset_iff N _ ⟨a, haLt⟩).mpr haM
      rw [← heq, mem_wordToFinset_iff] at haMem
      rw [haMem] at haNotS; cases haNotS
  · rintro ⟨hsub, hne⟩
    refine ⟨fun a _ => ?_, ?_⟩
    · by_cases ha : a < N
      · right; by_cases haS : (evalW S_w z []).getD a false = true
        · right
          exact (mem_wordToFinset_iff N _ ⟨a, ha⟩).mp
            (hsub ((mem_wordToFinset_iff N _ ⟨a, ha⟩).mpr haS))
        · left; cases h : (evalW S_w z []).getD a false <;> simp_all
      · left; omega
    · have hex : ∃ x : Fin N, x ∈ wordToFinset N (evalW M_w z []) ∧
          x ∉ wordToFinset N (evalW S_w z []) := by
        by_contra hall
        push Not at hall
        exact hne (Finset.Subset.antisymm hsub hall)
      obtain ⟨x, hxM, hxNotS⟩ := hex
      have hxLt : x.val < N := x.isLt
      refine ⟨x.val, by omega, by omega, (mem_wordToFinset_iff N _ x).mp hxM, ?_⟩
      rw [mem_wordToFinset_iff] at hxNotS
      cases h : (evalW S_w z []).getD x.val false <;> simp_all

/-- Inner `InP` `BoolProg` for `DisjStableCheckLang ∈ Π₁ᴾ = coNP`: given `pairWord z S_w` where
`z = pairWord w M_w`, checks that `z` is well-formed, `M` is a model of `disjReduct P M`, and
`S_w` is NOT a strict submodel of `M` on `disjReduct P M`. -/
def disjStableCheckInnerProg (requirePos : Bool) : BoolProg :=
  let z := .fst .id; let S_w := .snd .id
  let w := .fst z; let M_w := .snd z
  let nU := dpNUnary w
  let hdrBase := .and (.and (.isPair z) (validDisjProgProg w)) (eqLenProg M_w nU)
  let hdrOk := if requirePos then .and hdrBase (isPositiveProgProg w) else hdrBase
  let modOk := isPosDisjReductModelProg w M_w M_w
  let noSmaller :=
    .or (.not (.and (eqLenProg S_w nU) (strictSubsetProg nU S_w M_w)))
        (.not (isPosDisjReductModelProg w M_w S_w))
  .and (.and hdrOk modOk) noSmaller

/-- Shared `InQuantPi 1` (`coNP`) membership proof for `DisjStableCheckLang` (`requirePos = false`)
and `PosMinModelCheckLang` (`requirePos = true`). -/
private theorem disjCheck_in_pi1_aux (requirePos : Bool) :
    InQuantPi 1 (if requirePos then PosMinModelCheckLang else DisjStableCheckLang) := by
  let pBound : PolyBound := ⟨1, 1⟩
  refine ⟨pBound, (⟨disjStableCheckInnerProg requirePos⟩ : PolyTimeMachine).run,
    ⟨⟨disjStableCheckInnerProg requirePos⟩, fun _ => rfl⟩, fun z => ?_⟩
  change (if requirePos then PosMinModelCheckLang else DisjStableCheckLang) z = true ↔
    ∀ S_w : Word, S_w.length ≤ pBound.eval z.length →
      evalB (disjStableCheckInnerProg requirePos) (pairWord z S_w) [] = true
  have hzLe : ∀ S_w : Word, z.length ≤ (pairWord z S_w).length := fun S_w => by
    rw [pairWord_length]; omega
  have hinner : ∀ S_w : Word,
      evalB (disjStableCheckInnerProg requirePos) (pairWord z S_w) [] = true ↔
        ∃ (w M_w : Word) (inst : DisjProgInst),
          z = pairWord w M_w ∧ decodeDisjProg w = some inst ∧
          (requirePos = true → IsPositiveDisjProg inst.toDisjProg) ∧
          M_w.length = inst.numAtoms ∧
          IsPosDisjModel (disjReduct inst.toDisjProg (wordToFinset inst.numAtoms M_w))
            (wordToFinset inst.numAtoms M_w) ∧
          (S_w.length = inst.numAtoms →
            wordToFinset inst.numAtoms S_w ⊆ wordToFinset inst.numAtoms M_w →
            wordToFinset inst.numAtoms S_w ≠ wordToFinset inst.numAtoms M_w →
            ¬ IsPosDisjModel (disjReduct inst.toDisjProg (wordToFinset inst.numAtoms M_w))
                (wordToFinset inst.numAtoms S_w)) := by
    intro S_w
    set x := pairWord z S_w
    have hzEnv : ∀ env : List ℕ, evalW (.fst .id) x env = z := fun _ => by simp [evalW, x]
    constructor
    · intro htrue
      unfold disjStableCheckInnerProg at htrue
      simp only [evalB, Bool.and_eq_true] at htrue
      obtain ⟨⟨hhdr, hmodB⟩, hnoSmB⟩ := htrue
      have hhdrBase :
          evalB (.and (.and (.isPair (.fst .id)) (validDisjProgProg (.fst (.fst .id))))
            (eqLenProg (.snd (.fst .id)) (dpNUnary (.fst (.fst .id))))) x [] = true ∧
          (requirePos = true → evalB (isPositiveProgProg (.fst (.fst .id))) x [] = true) := by
        cases requirePos
        · simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, and_true] at hhdr ⊢
          exact hhdr
        · simp only [↓reduceIte, evalB, Bool.and_eq_true, forall_const] at hhdr ⊢
          exact hhdr
      simp only [evalB, Bool.and_eq_true] at hhdrBase
      obtain ⟨⟨⟨hzP, hvB⟩, hMLenB⟩, hposB⟩ := hhdrBase
      obtain ⟨⟨w, M_w⟩, huZ⟩ := Option.isSome_iff_exists.mp (by simpa [evalW, x] using hzP)
      have hzEq : z = pairWord w M_w := unpairWord_sound huZ
      have hwLe : w.length ≤ x.length := by
        have h1 : w.length ≤ z.length := by rw [hzEq, pairWord_length]; omega
        exact Nat.le_trans h1 (hzLe S_w)
      have hwEnv : ∀ env : List ℕ, evalW (.fst (.fst .id)) x env = w := fun _ => by
        simp [evalW, x, hzEq]
      rw [evalB_validDisjProgProg (.fst (.fst .id)) x (fun env => by rw [hwEnv env, hwEnv []])
        (by rw [hwEnv []]; exact hwLe), hwEnv []] at hvB
      obtain ⟨inst, hdec⟩ := Option.isSome_iff_exists.mp hvB
      have hwfB := decodeDisjProg_wf_and_bounds hdec
      obtain ⟨bodyW, hwForm, _, _, _⟩ := (decodeDisjProg_eq_some_iff w inst).mp hdec
      have hMlen : M_w.length = inst.numAtoms := by
        simp only [eqLenProg, dpNUnary, evalB, evalW, x, hzEq, fstWord_pairWord, sndWord_pairWord,
          hwForm, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hMLenB
        omega
      have hpos : requirePos = true → IsPositiveDisjProg inst.toDisjProg := fun hreq => by
        have hp := hposB hreq
        rw [evalB_isPositiveProgProg (.fst (.fst .id)) x (fun env => by rw [hwEnv env, hwEnv []])
          (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)] at hp
        exact of_decide_eq_true hp
      have hmod : IsPosDisjModel (disjReduct inst.toDisjProg (wordToFinset inst.numAtoms M_w))
          (wordToFinset inst.numAtoms M_w) := by
        rw [evalB_isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id)) (.snd (.fst .id)) x
          (fun env => by rw [hwEnv env, hwEnv []]) (fun _ => rfl) (fun _ => rfl)
          (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)] at hmodB
        have h1 := of_decide_eq_true hmodB
        simpa [evalW, x, hzEq] using h1
      refine ⟨w, M_w, inst, hzEq, hdec, hpos, hMlen, hmod, fun hSlen hSsub hSne hSmod => ?_⟩
      simp only [evalB_or, Bool.or_eq_true, evalB, Bool.not_eq_true'] at hnoSmB
      have hNle : inst.numAtoms ≤ x.length := Nat.le_trans hwfB.2.1 hwLe
      have hnUEnv : ∀ env : List ℕ, evalW (dpNUnary (.fst (.fst .id))) x env =
          List.replicate inst.numAtoms true := fun _ => by simp [dpNUnary, evalW, x, hzEq, hwForm]
      rcases hnoSmB with hnotSub | hnotMod
      · have hlenT : evalB (eqLenProg (.snd .id) (dpNUnary (.fst (.fst .id)))) x [] = true := by
          simp [eqLenProg, dpNUnary, evalB, evalW, x, hzEq, hwForm, hSlen]
        have hsubT : evalB (strictSubsetProg (dpNUnary (.fst (.fst .id))) (.snd .id)
            (.snd (.fst .id))) x [] = true :=
          (evalB_strictSubsetProg _ _ _ x inst.numAtoms hnUEnv (fun _ => rfl) (fun _ => rfl) hNle).mpr
            (by simpa [evalW, x, hzEq] using And.intro hSsub hSne)
        rw [hlenT, hsubT] at hnotSub; cases hnotSub
      · rw [evalB_isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id) x
            (fun env => by rw [hwEnv env, hwEnv []]) (fun _ => rfl) (fun _ => rfl)
            (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)] at hnotMod
        simp only [evalW, x, hzEq, fstWord_pairWord, sndWord_pairWord,
          decide_eq_true hSmod] at hnotMod
        cases hnotMod
    · rintro ⟨w, M_w, inst, hzEq, hdec, hpos, hMlen, hmod, hnoSm⟩
      have hwfB := decodeDisjProg_wf_and_bounds hdec
      obtain ⟨bodyW, hwForm, _, _, _⟩ := (decodeDisjProg_eq_some_iff w inst).mp hdec
      have hwLe : w.length ≤ x.length := by
        have h1 : w.length ≤ z.length := by rw [hzEq, pairWord_length]; omega
        exact Nat.le_trans h1 (hzLe S_w)
      have hwEnv : ∀ env : List ℕ, evalW (.fst (.fst .id)) x env = w := fun _ => by
        simp [evalW, x, hzEq]
      have hNle : inst.numAtoms ≤ x.length := Nat.le_trans hwfB.2.1 hwLe
      have hnUEnv : ∀ env : List ℕ, evalW (dpNUnary (.fst (.fst .id))) x env =
          List.replicate inst.numAtoms true := fun _ => by simp [dpNUnary, evalW, x, hzEq, hwForm]
      have hvalT : evalB (validDisjProgProg (.fst (.fst .id))) x [] = true := by
        rw [evalB_validDisjProgProg (.fst (.fst .id)) x (fun env => by rw [hwEnv env, hwEnv []])
          (by rw [hwEnv []]; exact hwLe), hwEnv [], hdec]; rfl
      have hhdrT : evalB (if requirePos then
            .and (.and (.and (.isPair (.fst .id)) (validDisjProgProg (.fst (.fst .id))))
              (eqLenProg (.snd (.fst .id)) (dpNUnary (.fst (.fst .id)))))
              (isPositiveProgProg (.fst (.fst .id)))
          else .and (.and (.isPair (.fst .id)) (validDisjProgProg (.fst (.fst .id))))
            (eqLenProg (.snd (.fst .id)) (dpNUnary (.fst (.fst .id))))) x [] = true := by
        have hbase : evalB (.and (.and (.isPair (.fst .id)) (validDisjProgProg (.fst (.fst .id))))
            (eqLenProg (.snd (.fst .id)) (dpNUnary (.fst (.fst .id))))) x [] = true := by
          simp only [evalB, Bool.and_eq_true]
          exact ⟨⟨by simp [evalW, x, hzEq], hvalT⟩,
            by simp [eqLenProg, dpNUnary, evalB, evalW, x, hzEq, hwForm, hMlen]⟩
        cases requirePos
        · exact hbase
        · simp only [↓reduceIte]
          rw [evalB, Bool.and_eq_true]
          refine ⟨hbase, ?_⟩
          rw [evalB_isPositiveProgProg (.fst (.fst .id)) x (fun env => by rw [hwEnv env, hwEnv []])
            (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)]
          exact decide_eq_true (hpos rfl)
      have hmodT : evalB (isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id))
          (.snd (.fst .id))) x [] = true := by
        rw [evalB_isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id)) (.snd (.fst .id)) x
          (fun env => by rw [hwEnv env, hwEnv []]) (fun _ => rfl) (fun _ => rfl)
          (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)]
        simpa [evalW, x, hzEq] using hmod
      have hnoSmT : evalB (.or (.not (.and (eqLenProg (.snd .id) (dpNUnary (.fst (.fst .id))))
            (strictSubsetProg (dpNUnary (.fst (.fst .id))) (.snd .id) (.snd (.fst .id)))))
          (.not (isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id))))
          x [] = true := by
        simp only [evalB_or, evalB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        by_cases hcond : S_w.length = inst.numAtoms ∧
            wordToFinset inst.numAtoms S_w ⊆ wordToFinset inst.numAtoms M_w ∧
            wordToFinset inst.numAtoms S_w ≠ wordToFinset inst.numAtoms M_w
        · right
          rw [evalB_isPosDisjReductModelProg (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id) x
            (fun env => by rw [hwEnv env, hwEnv []]) (fun _ => rfl) (fun _ => rfl)
            (by rw [hwEnv []]; exact hdec) (by rw [hwEnv []]; exact hwLe)]
          simp only [evalW, x, hzEq, fstWord_pairWord, sndWord_pairWord]
          exact decide_eq_false (hnoSm hcond.1 hcond.2.1 hcond.2.2)
        · left
          by_cases hlen : S_w.length = inst.numAtoms
          · right
            rw [Bool.eq_false_iff]; intro hsubT
            have hs := (evalB_strictSubsetProg _ _ _ x inst.numAtoms hnUEnv
              (fun _ => rfl) (fun _ => rfl) hNle).mp hsubT
            simp only [evalW, x, hzEq, fstWord_pairWord, sndWord_pairWord] at hs
            exact hcond ⟨hlen, hs.1, hs.2⟩
          · left
            rw [Bool.eq_false_iff]; intro hlenT
            simp only [eqLenProg, dpNUnary, evalB, evalW, x, hzEq, hwForm, fstWord_pairWord,
              sndWord_pairWord, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hlenT
            exact hlen (by omega)
      unfold disjStableCheckInnerProg
      simp only [evalB, Bool.and_eq_true]
      exact ⟨⟨hhdrT, hmodT⟩, hnoSmT⟩
  constructor
  · intro hlang S_w _
    have hspec : ∃ (w M_w : Word) (inst : DisjProgInst),
        z = pairWord w M_w ∧ decodeDisjProg w = some inst ∧
        (requirePos = true → IsPositiveDisjProg inst.toDisjProg) ∧
        M_w.length = inst.numAtoms ∧
        IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w) := by
      cases requirePos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlang
        obtain ⟨w, M_w, inst, hzEq, hdec, hlen, hst⟩ := (disjStableCheckLang_iff z).mp hlang
        exact ⟨w, M_w, inst, hzEq, hdec, (fun h => by cases h), hlen, hst⟩
      · simp only [↓reduceIte] at hlang
        obtain ⟨w, M_w, inst, hzEq, hdec, hpos, hlen, hst⟩ := (posMinModelCheckLang_iff z).mp hlang
        exact ⟨w, M_w, inst, hzEq, hdec, fun _ => hpos, hlen, hst⟩
    obtain ⟨w, M_w, inst, hzEq, hdec, hpos, hlen, hst⟩ := hspec
    exact (hinner S_w).mpr ⟨w, M_w, inst, hzEq, hdec, hpos, hlen, hst.1,
      fun _ hsub hne hSmod => hne (hst.2 _ hsub hSmod)⟩
  · intro hall
    have h0 := (hinner []).mp (hall [] (by simp [pBound, PolyBound.eval]))
    obtain ⟨w, M_w, inst, hzEq, hdec, hpos, hlen, hmod, _⟩ := h0
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    have hNle : inst.numAtoms ≤ pBound.eval z.length := by
      have hwLe : w.length ≤ z.length := by rw [hzEq, pairWord_length]; omega
      have hNw : inst.numAtoms ≤ w.length := hwfB.2.1
      simp only [pBound, PolyBound.eval, pow_one]; omega
    have hst : IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms M_w) := by
      refine ⟨hmod, fun S hSM hSmod => ?_⟩
      by_contra hSne
      set Sw := finsetToWord inst.numAtoms S
      have hSwLen : Sw.length = inst.numAtoms := finsetToWord_length inst.numAtoms S
      obtain ⟨w', M', inst', hzEq', hdec', _, _, _, hnoSm⟩ :=
        (hinner Sw).mp (hall Sw (by omega))
      rw [hzEq] at hzEq'
      have hpair := congrArg unpairWord hzEq'
      simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      rw [hdec, Option.some.injEq] at hdec'; subst hdec'
      exact hnoSm hSwLen (by simpa [Sw] using hSM) (by simpa [Sw] using hSne)
        (by simpa [Sw] using hSmod)
    cases requirePos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (disjStableCheckLang_iff z).mpr ⟨w, M_w, inst, hzEq, hdec, hlen, hst⟩
    · simp only [↓reduceIte]
      exact (posMinModelCheckLang_iff z).mpr ⟨w, M_w, inst, hzEq, hdec, hpos rfl, hlen, hst⟩

/-- **Eiter–Gottlob (1995) `coNP` Membership (`disjStableCheck_in_pi1`):**
Disjunctive stable-model checking `DisjStableCheckLang` belongs to `coNP = Π₁ᴾ` (`InQuantPi 1`). -/
theorem disjStableCheck_in_pi1 : InQuantPi 1 DisjStableCheckLang :=
  disjCheck_in_pi1_aux false

/-- **Cadoli (1992) `coNP` Membership (`posMinModelCheck_in_pi1`):**
Positive disjunctive minimal-model checking `PosMinModelCheckLang` belongs to `coNP = Π₁ᴾ`. -/
theorem posMinModelCheck_in_pi1 : InQuantPi 1 PosMinModelCheckLang :=
  disjCheck_in_pi1_aux true

/-! ### Constructive Reduction `co-QBF_1 (3-DNF-TAUT) ≤_m^p PosMinModelCheckLang / DisjStableCheckLang` -/

/-- Canonical 1-atom positive program `{ 0 ← 0 }` for which `{0}` is NOT a minimal model
(since `∅ ⊂ {0}` is also a model). -/
def nonMinPosInst : DisjProgInst where
  numAtoms := 1
  atomWidth := 1
  headWidth := 1
  posWidth := 1
  negWidth := 0
  rules := [⟨[some 0], [some 0], []⟩]

/-- `nonMinPosInst` is well-formed, positive, and fails both `PosMinModelCheckLang` and
`DisjStableCheckLang` on candidate model `[true]` (`{0}`). -/
theorem nonMinPosInst_spec :
    nonMinPosInst.WellFormed ∧
    IsPositiveDisjProg nonMinPosInst.toDisjProg ∧
    PosMinModelCheckLang (pairWord (encodeDisjProg nonMinPosInst) [true]) = false ∧
    DisjStableCheckLang (pairWord (encodeDisjProg nonMinPosInst) [true]) = false := by
  have hwf : nonMinPosInst.WellFormed := by
    intro r hr
    simp only [nonMinPosInst, List.mem_singleton] at hr; subst hr
    refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> cases hv <;> decide
  have hpos : IsPositiveDisjProg nonMinPosInst.toDisjProg := by
    intro r hr
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_singleton.mp hrRaw with rfl
    rfl
  have hnotSt : ¬ IsDisjStableModel nonMinPosInst.toDisjProg (wordToFinset 1 [true]) := by
    intro hst
    have hempMod : IsPosDisjModel (disjReduct nonMinPosInst.toDisjProg (wordToFinset 1 [true])) ∅ := by
      intro q hq hposB
      have hred : disjReduct nonMinPosInst.toDisjProg (wordToFinset 1 [true]) =
          [⟨[(0 : Fin 1)], [(0 : Fin 1)]⟩] := by decide
      rw [hred, List.mem_singleton] at hq; subst hq
      exact (Finset.notMem_empty (0 : Fin 1) (hposB (0 : Fin 1) (List.mem_singleton.mpr rfl))).elim
    have heq := hst.2 ∅ (Finset.empty_subset _) hempMod
    have h0in : (0 : Fin 1) ∈ wordToFinset 1 [true] := by decide
    rw [← heq] at h0in; exact Finset.notMem_empty 0 h0in
  have hdisjF : DisjStableCheckLang (pairWord (encodeDisjProg nonMinPosInst) [true]) = false := by
    rw [Bool.eq_false_iff]; intro ht
    obtain ⟨w, M_w, inst, hEq, hdec, _, hst⟩ := (disjStableCheckLang_iff _).mp ht
    have hpair := congrArg unpairWord hEq
    simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    rw [decodeDisjProg_encodeDisjProg hwf, Option.some.injEq] at hdec; subst hdec
    exact hnotSt hst
  have hposF : PosMinModelCheckLang (pairWord (encodeDisjProg nonMinPosInst) [true]) = false := by
    rw [Bool.eq_false_iff]; intro ht
    obtain ⟨w, M_w, inst, hEq, hdec, _, _, hst⟩ := (posMinModelCheckLang_iff _).mp ht
    have hpair := congrArg unpairWord hEq
    simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    rw [decodeDisjProg_encodeDisjProg hwf, Option.some.injEq] at hdec; subst hdec
    exact hnotSt hst
  exact ⟨hwf, hpos, hposF, hdisjF⟩

/-- Semantic positive disjunctive program `coQbf1ToPosMinInst xLen φ` for Cadoli (1992)
`co-QBF_1 (3-DNF-TAUT) ≤_m^p PosMinModelCheckLang`. -/
def coQbf1ToPosMinInst (xLen : ℕ) (φ : QBFkInst 1) : DisjProgInst :=
  let n := φ.blockLens 0
  let wAtom := 2 * xLen
  let inert : RawDisjRule := ⟨[some wAtom, none], [some wAtom, none, none], []⟩
  let varRules : List RawDisjRule :=
    (List.range xLen).flatMap fun i =>
      if i < n then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], []⟩,
         ⟨[some (2 * i), none], [some wAtom, none, none], []⟩,
         ⟨[some (2 * i + 1), none], [some wAtom, none, none], []⟩]
      else [inert, inert, inert]
  let posSlot (l : Literal) : Option ℕ :=
    if l.varIdx < n then some (2 * l.varIdx + if l.pos then 0 else 1) else none
  let trivFalse (l : Literal) : Bool := !(decide (l.varIdx < n)) && l.pos
  let cubeRules : List RawDisjRule :=
    (List.range xLen).map fun c =>
      match φ.matrix[c]? with
      | none => inert
      | some cl =>
        if trivFalse cl.l₁ || trivFalse cl.l₂ || trivFalse cl.l₃ then inert
        else ⟨[some wAtom, none], [posSlot cl.l₁, posSlot cl.l₂, posSlot cl.l₃], []⟩
  ⟨2 * xLen + 1, xLen + 2, 2, 3, 0, varRules ++ cubeRules⟩

/-- Target candidate model word for `coQbf1ToPosMinInst`: sets `2*i, 2*i+1` true for `i < n`,
unused indices `n ≤ i < xLen` false, and `w = 2 * xLen` true. -/
def coQbf1TargetWord (xLen n : ℕ) : Word :=
  ((List.range xLen).flatMap fun i => if i < n then [true, true] else [false, false]) ++ [true]

/-- Length of `coQbf1TargetWord xLen n` is `2 * xLen + 1`. -/
theorem coQbf1TargetWord_length (xLen n : ℕ) :
    (coQbf1TargetWord xLen n).length = 2 * xLen + 1 := by
  unfold coQbf1TargetWord
  rw [List.length_append, List.length_flatMap, List.length_singleton]
  have hmap : ((List.range xLen).map fun i => (if i < n then [true, true] else [false, false]).length) =
      List.replicate xLen 2 := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      split_ifs <;> rfl
  rw [hmap]
  have hsum : ∀ k : ℕ, (List.replicate k 2).sum = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]; omega
  rw [hsum]

/-- Bit lookup in `coQbf1TargetWord xLen n`. -/
theorem coQbf1TargetWord_getD {xLen n : ℕ} (a : Fin (2 * xLen + 1)) :
    (coQbf1TargetWord xLen n).getD a.val false = decide (a.val < 2 * n ∨ a.val = 2 * xLen) := by
  unfold coQbf1TargetWord
  set pref := (List.range xLen).flatMap fun i => if i < n then [true, true] else [false, false]
  have hprefLen : pref.length = 2 * xLen := by
    have h := coQbf1TargetWord_length xLen n
    unfold coQbf1TargetWord at h
    change (pref ++ [true]).length = 2 * xLen + 1 at h
    simp only [List.length_append, List.length_singleton] at h
    omega
  by_cases haw : a.val = 2 * xLen
  · rw [haw, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprefLen,
      Nat.sub_self]
    simp
  · have hal : a.val < 2 * xLen := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    have hflat : ∀ (k idx : ℕ), idx < 2 * k →
        ((List.range k).flatMap fun i => if i < n then [true, true] else [false, false]).getD
          idx false = decide (idx < 2 * n) := by
      intro k; induction k with
      | zero => intro idx h; omega
      | succ k ih =>
        intro idx hidx
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hprevLen : ((List.range k).flatMap fun i =>
            if i < n then [true, true] else [false, false]).length = 2 * k := by
          have h := coQbf1TargetWord_length k n
          unfold coQbf1TargetWord at h; simp only [List.length_append, List.length_singleton] at h
          omega
        by_cases hlt : idx < 2 * k
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact ih idx hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hprevLen,
            ← List.getD_eq_getElem?_getD]
          have hd : idx - 2 * k = 0 ∨ idx - 2 * k = 1 := by omega
          by_cases hkn : k < n
          · simp only [hkn, ↓reduceIte]
            rcases hd with h0 | h1
            · rw [h0]; simp [show idx < 2 * n by omega]
            · rw [h1]; simp [show idx < 2 * n by omega]
          · simp only [hkn, ↓reduceIte]
            rcases hd with h0 | h1
            · rw [h0]; simp [show ¬(idx < 2 * n) by omega]
            · rw [h1]; simp [show ¬(idx < 2 * n) by omega]
    rw [hflat xLen a.val hal]
    simp [haw]

/-- `coQbf1ToPosMinInst xLen φ` is well-formed and positive whenever `φ.blockLens 0 ≤ xLen`. -/
theorem coQbf1ToPosMinInst_wf_pos {xLen : ℕ} {φ : QBFkInst 1} (hn : φ.blockLens 0 ≤ xLen) :
    (coQbf1ToPosMinInst xLen φ).WellFormed ∧
    IsPositiveDisjProg (coQbf1ToPosMinInst xLen φ).toDisjProg := by
  have hpow : 2 * xLen + 1 < 2 ^ (xLen + 2) := two_mul_add_one_lt_pow_add_two xLen
  have hinert : ∀ o ∈ [some (2 * xLen), none] ++ [some (2 * xLen), none, none] ++ [],
      ∀ v, o = some v → v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
    intro o ho v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with (rfl | rfl) | (rfl | rfl | rfl) <;> cases hv
    all_goals exact ⟨by omega, by omega⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · dsimp only [coQbf1ToPosMinInst] at hr ⊢
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    rcases hr with ⟨i, hi, hrV⟩ | ⟨c, _, rfl⟩
    · split_ifs at hrV with hin
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with (rfl | rfl) | (rfl | rfl | rfl) <;> cases hv <;> exact ⟨by omega, by omega⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with (rfl | rfl) | (rfl | rfl | rfl) <;> cases hv <;> exact ⟨by omega, by omega⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with (rfl | rfl) | (rfl | rfl | rfl) <;> cases hv <;> exact ⟨by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, hinert⟩
    · cases hcl : φ.matrix[c]? with
      | none => exact ⟨rfl, rfl, rfl, hinert⟩
      | some cl =>
        dsimp only
        by_cases htf :
            ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && cl.l₁.pos) ||
             (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && cl.l₂.pos) ||
             (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && cl.l₃.pos)) = true
        · simp only [htf, ↓reduceIte]; exact ⟨rfl, rfl, rfl, hinert⟩
        · simp only [htf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          have hps : ∀ l : Literal,
              (if l.varIdx < φ.blockLens 0 then some (2 * l.varIdx + if l.pos then 0 else 1) else none) =
                some v → v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
            intro l hl
            by_cases hlt : l.varIdx < φ.blockLens 0
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hl; subst hl
              cases l.pos <;> simp <;> exact ⟨by omega, by omega⟩
            · simp only [hlt, ↓reduceIte] at hl; cases hl
          rcases ho with (rfl | rfl) | (rfl | rfl | rfl)
          · cases hv; exact ⟨by omega, by omega⟩
          · cases hv
          · exact hps cl.l₁ hv
          · exact hps cl.l₂ hv
          · exact hps cl.l₃ hv
  · unfold DisjProgInst.toDisjProg at hr
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    dsimp only [coQbf1ToPosMinInst] at hrRaw
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
    rcases hrRaw with ⟨_, _, hrV⟩ | ⟨c, _, rfl⟩
    · split_ifs at hrV <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hrV <;>
        rcases hrV with rfl | rfl | rfl <;> rfl
    · cases hcl : φ.matrix[c]? with
      | none => rfl
      | some cl => dsimp only; split_ifs <;> rfl

/-- **Exact Semantic Equivalence for Cadoli (1992) Reduction (`evalCoQBFk1_iff_isMinModel`):**
A 3-DNF formula `φ : QBFkInst 1` is a tautology (`evalCoQBFk 1 φ = true`) iff
`wordToFinset (2 * xLen + 1) (coQbf1TargetWord xLen (φ.blockLens 0))` is a minimal positive
disjunctive model (disjunctive stable model) of `(coQbf1ToPosMinInst xLen φ).toDisjProg`. -/
theorem evalCoQBFk1_iff_isMinModel {xLen : ℕ} {φ : QBFkInst 1}
    (hn : φ.blockLens 0 ≤ xLen) (hc : φ.matrix.length ≤ xLen) :
    evalCoQBFk 1 φ = true ↔
      IsDisjStableModel (coQbf1ToPosMinInst xLen φ).toDisjProg
        (wordToFinset (2 * xLen + 1) (coQbf1TargetWord xLen (φ.blockLens 0))) := by
  set n := φ.blockLens 0
  set N := 2 * xLen + 1
  let inst := coQbf1ToPosMinInst xLen φ
  let P : DisjProg (Fin N) := inst.toDisjProg
  set M : Finset (Fin N) := wordToFinset N (coQbf1TargetWord xLen n)
  set w : Fin N := ⟨2 * xLen, by omega⟩
  have hMmem : ∀ a : Fin N, a ∈ M ↔ a.val < 2 * n ∨ a.val = 2 * xLen := by
    intro a; simp only [M, mem_wordToFinset_iff, coQbf1TargetWord_getD a, decide_eq_true_eq]
  have hwM : w ∈ M := (hMmem w).mpr (Or.inr rfl)
  have hpos : IsPositiveDisjProg P := (coQbf1ToPosMinInst_wf_pos hn).2
  have hred : disjReduct P M = P.map fun r => ⟨r.head, r.pos⟩ := disjReduct_of_isPositive hpos M
  have hMmod : IsPosDisjModel (disjReduct P M) M := by
    rw [hred]
    intro q hq _
    obtain ⟨rDisj, hrDisj, rfl⟩ := List.mem_map.mp hq
    dsimp only [P, DisjProgInst.toDisjProg, inst, coQbf1ToPosMinInst] at hrDisj
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
    rcases hrRaw with ⟨i, hi, hrV⟩ | ⟨c, _, rfl⟩
    · by_cases hin : i < φ.blockLens 0
      · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl
        · exact ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
            (hMmem _).mpr (Or.inl (by dsimp only; omega))⟩
        · exact ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
            (hMmem _).mpr (Or.inl (by dsimp only; omega))⟩
        · exact ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
            (hMmem _).mpr (Or.inl (by dsimp only; omega))⟩
      · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl <;>
          exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
    · cases hcl : φ.matrix[c]? with
      | none => exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
      | some cl =>
        dsimp only; split_ifs <;> exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
  have hcoQBF : evalCoQBFk 1 φ = true ↔ ∀ a : Word, a.length = n → evalDNF3 a φ.matrix = true := by
    unfold evalCoQBFk
    rw [evalQBFBlocksBool_eq_true_iff]
    simp only [evalQBFBlocksProp, coQBFkMatrixEval, Nat.one_mod, ↓reduceIte, List.nil_append, n]
  rw [hcoQBF]
  constructor
  · intro htaut
    refine ⟨hMmod, fun (S : Finset (Fin N)) hSM hSmod => ?_⟩
    change IsPosDisjModel (disjReduct P M) S at hSmod
    rw [hred] at hSmod
    have hchoiceS : ∀ i : ℕ, (hi : i < n) →
        (⟨2 * i, by omega⟩ : Fin N) ∈ S ∨ (⟨2 * i + 1, by omega⟩ : Fin N) ∈ S := by
      intro i hi
      have hrRaw : (⟨[some (2 * i), some (2 * i + 1)], [none, none, none], []⟩ : RawDisjRule) ∈
          inst.rules := by
        dsimp only [inst, coQbf1ToPosMinInst]
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by simp [show i < φ.blockLens 0 from hi]⟩
      have hqMem : (⟨toFinAtoms N [some (2 * i), some (2 * i + 1)],
          toFinAtoms N [none, none, none]⟩ : PosDisjRule (Fin N)) ∈
          P.map fun r => ⟨r.head, r.pos⟩ :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrRaw, rfl⟩, rfl⟩
      obtain ⟨h, hh, hhS⟩ := hSmod _ hqMem (fun b hb => by
        rw [mem_toFinAtoms_iff] at hb; simp at hb)
      rw [mem_toFinAtoms_iff] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hh
      rcases hh with h0 | h1
      · exact Or.inl ((Fin.ext h0 : h = ⟨2 * i, by omega⟩) ▸ hhS)
      · exact Or.inr ((Fin.ext h1 : h = ⟨2 * i + 1, by omega⟩) ▸ hhS)
    have hwS : w ∈ S := by
      by_contra hwNotS
      let a : Word := (List.range n).map fun i =>
        if h : i < n then decide ((⟨2 * i, by omega⟩ : Fin N) ∈ S) else false
      have haLen : a.length = n := by simp [a]
      have haGet : ∀ i : ℕ, (hi : i < n) → a.getD i false = decide ((⟨2 * i, by omega⟩ : Fin N) ∈ S) := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp [a, hi]
      have hdnf := htaut a haLen
      unfold evalDNF3 at hdnf
      obtain ⟨cl, hclMem, hclT⟩ := List.any_eq_true.mp hdnf
      obtain ⟨c, hcLt, rfl⟩ := List.mem_iff_getElem.mp hclMem
      have hlitOk : ∀ l : Literal, evalLit a l = true →
          ¬ (!(decide (l.varIdx < n)) && l.pos) = true ∧
          (∀ v : ℕ, (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 0 else 1) else none) = some v →
            ∀ hv : v < N, (⟨v, hv⟩ : Fin N) ∈ S) := by
        intro l hl
        unfold evalLit at hl
        by_cases hlt : l.varIdx < n
        · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            not_false_eq_true, ↓reduceIte, Option.some.injEq, true_and]
          intro v hv hvN; subst hv
          rw [haGet l.varIdx hlt] at hl
          revert hvN
          cases hpol : l.pos
          · intro hvN
            rw [hpol] at hl
            simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_false_iff_not] at hl ⊢
            exact (hchoiceS l.varIdx hlt).resolve_left hl
          · intro hvN
            rw [hpol] at hl
            simp only [↓reduceIte, Nat.add_zero, beq_iff_eq, decide_eq_true_eq] at hl ⊢
            exact hl
        · have hgetF : a.getD l.varIdx false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hgetF] at hl
          cases hpol : l.pos
          · simp [hlt]
          · rw [hpol] at hl; simp at hl
      simp only [evalCube3, Bool.and_eq_true] at hclT
      have hl1 := hlitOk (φ.matrix[c]'hcLt).l₁ hclT.1.1
      have hl2 := hlitOk (φ.matrix[c]'hcLt).l₂ hclT.1.2
      have hl3 := hlitOk (φ.matrix[c]'hcLt).l₃ hclT.2
      have hnotTf :
          ((!(decide ((φ.matrix[c]'hcLt).l₁.varIdx < n)) && (φ.matrix[c]'hcLt).l₁.pos) ||
           (!(decide ((φ.matrix[c]'hcLt).l₂.varIdx < n)) && (φ.matrix[c]'hcLt).l₂.pos) ||
           (!(decide ((φ.matrix[c]'hcLt).l₃.varIdx < n)) && (φ.matrix[c]'hcLt).l₃.pos)) = false := by
        simp only [Bool.or_eq_false_iff]
        exact ⟨⟨Bool.eq_false_iff.mpr hl1.1, Bool.eq_false_iff.mpr hl2.1⟩, Bool.eq_false_iff.mpr hl3.1⟩
      set rCube : RawDisjRule :=
        ⟨[some (2 * xLen), none],
         [if (φ.matrix[c]'hcLt).l₁.varIdx < n then
            some (2 * (φ.matrix[c]'hcLt).l₁.varIdx + if (φ.matrix[c]'hcLt).l₁.pos then 0 else 1) else none,
          if (φ.matrix[c]'hcLt).l₂.varIdx < n then
            some (2 * (φ.matrix[c]'hcLt).l₂.varIdx + if (φ.matrix[c]'hcLt).l₂.pos then 0 else 1) else none,
          if (φ.matrix[c]'hcLt).l₃.varIdx < n then
            some (2 * (φ.matrix[c]'hcLt).l₃.varIdx + if (φ.matrix[c]'hcLt).l₃.pos then 0 else 1) else none],
         []⟩
      have hrCubeMem : rCube ∈ inst.rules := by
        dsimp only [inst, coQbf1ToPosMinInst]
        apply List.mem_append_right
        refine List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
        simp only [List.getElem?_eq_getElem hcLt, n, hnotTf, Bool.false_eq_true, ↓reduceIte, rCube]
      have hqMem : (⟨toFinAtoms N rCube.head, toFinAtoms N rCube.pos⟩ : PosDisjRule (Fin N)) ∈
          P.map fun r => ⟨r.head, r.pos⟩ :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rCube, hrCubeMem, rfl⟩, rfl⟩
      obtain ⟨h, hh, hhS⟩ := hSmod _ hqMem (fun b hb => by
        rw [mem_toFinAtoms_iff] at hb
        simp only [rCube, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h1 | h2 | h3
        · exact hl1.2 b.val h1.symm b.isLt
        · exact hl2.2 b.val h2.symm b.isLt
        · exact hl3.2 b.val h3.symm b.isLt)
      rw [mem_toFinAtoms_iff] at hh
      simp only [rCube, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        reduceCtorEq] at hh
      exact hwNotS ((Fin.ext hh : h = w) ▸ hhS)
    refine Finset.Subset.antisymm hSM fun a haM => ?_
    rcases (hMmem a).mp haM with haLt | haw
    · set i := a.val / 2
      have hi : i < n := by omega
      have hsat : ∀ k : ℕ, (hk : k = 2 * i ∨ k = 2 * i + 1) →
          (⟨k, by omega⟩ : Fin N) ∈ S := by
        intro k hk
        have hrSat : (⟨[some k, none], [some (2 * xLen), none, none], []⟩ : RawDisjRule) ∈ inst.rules := by
          dsimp only [inst, coQbf1ToPosMinInst]
          apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
          simp only [show i < φ.blockLens 0 from hi, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false]
          rcases hk with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        have hqSat : (⟨toFinAtoms N [some k, none],
            toFinAtoms N [some (2 * xLen), none, none]⟩ : PosDisjRule (Fin N)) ∈
            P.map fun r => ⟨r.head, r.pos⟩ :=
          List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrSat, rfl⟩, rfl⟩
        obtain ⟨h, hh, hhS⟩ := hSmod _ hqSat (fun b hb => by
          rw [mem_toFinAtoms_iff] at hb
          simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
            reduceCtorEq] at hb
          exact (Fin.ext hb : b = w) ▸ hwS)
        rw [mem_toFinAtoms_iff] at hh
        simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
          reduceCtorEq] at hh
        exact (Fin.ext hh : h = ⟨k, by omega⟩) ▸ hhS
      have hpar : a.val = 2 * i ∨ a.val = 2 * i + 1 := by omega
      have haEq : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [haEq]; exact hsat a.val hpar
    · have haEq : a = w := Fin.ext haw
      rw [haEq]; exact hwS
  · intro hst a haLen
    by_contra hdnfF
    have hdnfFalse : evalDNF3 a φ.matrix = false := by
      cases h : evalDNF3 a φ.matrix <;> simp_all
    let S : Finset (Fin N) := Finset.univ.filter fun u =>
      u.val < 2 * n ∧ ((u.val % 2 = 0 ∧ a.getD (u.val / 2) false = true) ∨
        (u.val % 2 = 1 ∧ a.getD (u.val / 2) false = false))
    have hSM : S ⊆ M := fun u hu => (hMmem u).mpr (Or.inl (Finset.mem_filter.mp hu).2.1)
    have hwNotS : w ∉ S := fun hwS => by
      have := (Finset.mem_filter.mp hwS).2.1; dsimp only [w] at this; omega
    have hSmod : IsPosDisjModel (disjReduct P M) S := by
      rw [hred]
      intro q hq hposS
      obtain ⟨rDisj, hrDisj, rfl⟩ := List.mem_map.mp hq
      dsimp only [P, DisjProgInst.toDisjProg, inst, coQbf1ToPosMinInst] at hrDisj
      obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hrRaw
      rcases hrRaw with ⟨i, _, hrV⟩ | ⟨c, _, rfl⟩
      · by_cases hin : i < φ.blockLens 0
        · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl
          · cases hbit : a.getD i false
            · refine ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                  Or.inr ⟨by dsimp only; omega, ?_⟩⟩⟩
              simpa [show (2 * i + 1) / 2 = i by omega] using hbit
            · refine ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                  Or.inl ⟨by dsimp only; omega, ?_⟩⟩⟩
              simpa [show (2 * i) / 2 = i by omega] using hbit
          · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
          · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
        · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl <;>
            exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
      · cases hcl : φ.matrix[c]? with
        | none =>
          simp only [hcl] at hposS
          exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
        | some cl =>
          simp only [hcl] at hposS ⊢
          by_cases htf :
              ((!(decide (cl.l₁.varIdx < φ.blockLens 0)) && cl.l₁.pos) ||
               (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && cl.l₂.pos) ||
               (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && cl.l₃.pos)) = true
          · simp only [htf, ↓reduceIte] at hposS ⊢
            exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
          · simp only [htf, Bool.false_eq_true, ↓reduceIte] at hposS ⊢
            exfalso
            have hclMem : cl ∈ φ.matrix := List.mem_of_getElem? hcl
            have hclF : evalCube3 a cl = false := by
              unfold evalDNF3 at hdnfFalse
              exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hdnfFalse cl hclMem)
            have hlitSat : ∀ l : Literal,
                (∀ v : ℕ, (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 0 else 1) else none) = some v →
                  ∀ hv : v < N, (⟨v, hv⟩ : Fin N) ∈ S) →
                (!(decide (l.varIdx < n)) && l.pos) = false →
                evalLit a l = true := by
              intro l hlS hntf
              unfold evalLit
              by_cases hlt : l.varIdx < n
              · have hmem := hlS (2 * l.varIdx + if l.pos then 0 else 1) (by simp [hlt])
                  (by cases l.pos <;> simp <;> omega)
                have hfilt := (Finset.mem_filter.mp hmem).2.2
                cases hpol : l.pos
                · rw [hpol] at hfilt
                  simp only [Bool.false_eq_true, ↓reduceIte,
                    show (2 * l.varIdx + 1) % 2 = 1 by omega,
                    show (2 * l.varIdx + 1) / 2 = l.varIdx by omega] at hfilt
                  rcases hfilt with ⟨hbad, _⟩ | ⟨_, hF⟩
                  · omega
                  · rw [hF]; rfl
                · rw [hpol] at hfilt
                  simp only [↓reduceIte, Nat.add_zero,
                    show (2 * l.varIdx) % 2 = 0 by omega,
                    show (2 * l.varIdx) / 2 = l.varIdx by omega] at hfilt
                  rcases hfilt with ⟨_, hT⟩ | ⟨hbad, _⟩
                  · rw [hT]; rfl
                  · omega
              · have hgetF : a.getD l.varIdx false = false := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                rw [hgetF]
                cases hpol : l.pos
                · rfl
                · rw [hpol] at hntf; simp [hlt] at hntf
            have htfF :
                ((!(decide (cl.l₁.varIdx < n)) && cl.l₁.pos) ||
                 (!(decide (cl.l₂.varIdx < n)) && cl.l₂.pos) ||
                 (!(decide (cl.l₃.varIdx < n)) && cl.l₃.pos)) = false :=
              Bool.eq_false_iff.mpr htf
            simp only [Bool.or_eq_false_iff] at htfF
            have h1T : evalLit a cl.l₁ = true :=
              hlitSat cl.l₁ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr (List.mem_cons.mpr (Or.inl hv.symm)))) htfF.1.1
            have h2T : evalLit a cl.l₂ = true :=
              hlitSat cl.l₂ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr
                  (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hv.symm)))))) htfF.1.2
            have h3T : evalLit a cl.l₃ = true :=
              hlitSat cl.l₃ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr
                  (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hv.symm)))))))
                htfF.2
            simp [evalCube3, h1T, h2T, h3T] at hclF
    have hSeqM := hst.2 S hSM hSmod
    rw [hSeqM] at hwNotS
    exact hwNotS hwM

/-- Helper `WordProg` emitting the inert positive disjunctive rule
`⟨[some (2*|x|), none], [some (2*|x|), none, none], []⟩` (`negWidth = 0`). -/
def inertPosDisjRuleProg : WordProg :=
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  .append (.append (.append (.append wSlot noneSlotProg) wSlot) noneSlotProg) noneSlotProg

/-- Helper `WordProg` emitting the positive-literal atom slot for literal `litOff ∈ {0, 1, 2}`
of cube `loopVar 0` in `QBFkInst 1` (for `coQBFkLang 1`). -/
def coQbf1PosSlotProg (litOff : ℕ) : WordProg :=
  let nU := .fst (.fst (.fst .id)); let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let varBits := .slice bW (.cons true litStart) wU
  let inRange := .bitAtBin nU varBits
  let litStartS := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff))) (.cons true wU)
  let polS := .bitAt bW litStartS
  let varBitsS := .slice bW (.cons true litStartS) wU
  let padded := .flatMapFixed (.const 1) (.add .inputLen (.const 2))
    (.ite polS (.cons false varBitsS) (.cons true varBitsS))
  .ite inRange (.cons true padded) noneSlotProg

/-- Helper `BoolProg` testing whether literal `litOff ∈ {0, 1, 2}` of cube `loopVar 0` is
trivially false (`varIdx ≥ n ∧ pos = true`). -/
def coQbf1TrivFalseLitProg (litOff : ℕ) : BoolProg :=
  let nU := .fst (.fst (.fst .id)); let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let pol := .bitAt bW litStart
  let varBits := .slice bW (.cons true litStart) wU
  .and (.not (.bitAtBin nU varBits)) pol

/-- Concrete `WordProg` implementing Cadoli (1992) `co-QBF_1 → PosMinModelCheckLang` (and
`DisjStableCheckLang`) polynomial-time many-one reduction. -/
def coQbf1ToPosMinProg : WordProg :=
  let nU := .fst (.fst (.fst .id)); let cU := .fst (.snd .id)
  let nOut := .unaryExpr (.add (.mul (.const 2) .inputLen) (.const 1))
  let wOut := .unaryExpr (.add .inputLen (.const 2))
  let rOut := .unaryExpr (.mul (.const 4) .inputLen)
  let hdr1 := WordProg.pair nOut wOut
  let hdr2 := WordProg.pair (.const [true, true]) (WordProg.pair (.const [true, true, true]) (.const []))
  let hdr := WordProg.pair hdr1 hdr2
  let ruleWid : PolyNatExpr := .mul (.const 5) (.add .inputLen (.const 3))
  let varTripWid : PolyNatExpr := .mul (.const 15) (.add .inputLen (.const 3))
  let xSlot := someSlotProg (.mul (.const 2) (.loopVar 0))
  let nxSlot := someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1))
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  let rChoice := .append (.append (.append (.append xSlot nxSlot) noneSlotProg) noneSlotProg) noneSlotProg
  let rSat1 := .append (.append (.append (.append xSlot noneSlotProg) wSlot) noneSlotProg) noneSlotProg
  let rSat2 := .append (.append (.append (.append nxSlot noneSlotProg) wSlot) noneSlotProg) noneSlotProg
  let varBody := .flatMapFixed .inputLen varTripWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) nU)
      (.append (.append rChoice rSat1) rSat2)
      (.append (.append inertPosDisjRuleProg inertPosDisjRuleProg) inertPosDisjRuleProg))
  let tfAny := .or (.or (coQbf1TrivFalseLitProg 0) (coQbf1TrivFalseLitProg 1)) (coQbf1TrivFalseLitProg 2)
  let cubeRule := .append (.append (.append (.append wSlot noneSlotProg) (coQbf1PosSlotProg 0))
    (coQbf1PosSlotProg 1)) (coQbf1PosSlotProg 2)
  let cubeBody := .flatMapFixed .inputLen ruleWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) cU)
      (.ite tfAny inertPosDisjRuleProg cubeRule) inertPosDisjRuleProg)
  let progWord := WordProg.pair hdr (WordProg.pair rOut (.append varBody cubeBody))
  let targetM := .append
    (.flatMapFixed .inputLen (.const 2)
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) nU) (.const [true, true]) (.const [false, false])))
    (.const [true])
  .ite (validQBFkHeaderProg 1 .id)
    (WordProg.pair progWord targetM)
    (.const (pairWord (encodeDisjProg nonMinPosInst) [true]))

/-- Helper: `noneSlotProg` evaluates to `encodeSlot (x.length + 2) none`. -/
private theorem evalW_noneSlotProg_eg (x : Word) (env : List ℕ) :
    evalW noneSlotProg x env = encodeSlot (x.length + 2) none := by
  have h0 : natToBits (x.length + 2) 0 = List.replicate (x.length + 2) false := by
    apply List.ext_getElem <;> simp [natToBits]
  simp [noneSlotProg, encodeSlot, evalW, evalW_cons, PolyNatExpr.eval, h0]

/-- Helper: `someSlotProg e` evaluates to `encodeSlot (x.length + 2) (some (e.eval x.length env))`. -/
private theorem evalW_someSlotProg_eg (x : Word) (e : PolyNatExpr) (env : List ℕ) :
    evalW (someSlotProg e) x env = encodeSlot (x.length + 2) (some (e.eval x.length env)) := by
  simp [someSlotProg, encodeSlot, evalW, evalW_cons, PolyNatExpr.eval]

/-- Helper: `inertPosDisjRuleProg` evaluates to the encoded inert positive disjunctive rule. -/
private theorem evalW_inertPosDisjRuleProg_eg (x : Word) (env : List ℕ) :
    evalW inertPosDisjRuleProg x env =
      encodeRawRule (x.length + 2) ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩ := by
  simp only [inertPosDisjRuleProg, encodeRawRule, evalW, evalW_someSlotProg_eg, evalW_noneSlotProg_eg,
    PolyNatExpr.eval, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_assoc]

/-- Helper aligning the variable-choice and saturation block of `coQbf1ToPosMinProg`. -/
private theorem evalW_coQbf1_varBody {x bW : Word} {φ : QBFkInst 1}
    (hxForm : x = pairWord
      (pairWord (pairWord (List.replicate (φ.blockLens 0) true) []) (List.replicate φ.litWidth true))
      (pairWord (List.replicate φ.matrix.length true) bW)) :
    evalW (.flatMapFixed .inputLen (.mul (.const 15) (.add .inputLen (.const 3)))
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
        (.append (.append
          (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
            (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
            noneSlotProg) noneSlotProg)
          (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
            noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg) noneSlotProg))
          (.append (.append (.append (.append (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
            noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg) noneSlotProg))
        (.append (.append inertPosDisjRuleProg inertPosDisjRuleProg) inertPosDisjRuleProg))) x [] =
    ((List.range x.length).flatMap fun i =>
      if i < φ.blockLens 0 then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], []⟩,
         ⟨[some (2 * i), none], [some (2 * x.length), none, none], []⟩,
         ⟨[some (2 * i + 1), none], [some (2 * x.length), none, none], []⟩]
      else
        [⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩]).flatMap
      (encodeRawRule (x.length + 2)) := by
  set n := φ.blockLens 0
  have hnoneEq := evalW_noneSlotProg_eg x
  have hsomeEq := evalW_someSlotProg_eg x
  have hinertEq := evalW_inertPosDisjRuleProg_eg x
  rw [List.flatMap_assoc]
  simp only [evalW, PolyNatExpr.eval]
  refine List.flatMap_congr fun i _ => ?_
  have hcondC : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id)))) x [i] =
      decide (i + 1 ≤ n) := by
    simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
      hxForm, fstWord_pairWord, List.length_cons, List.length_replicate, n]
  rw [hcondC]
  by_cases hin : i < n
  · have hdecT : decide (i + 1 ≤ n) = true := decide_eq_true (by omega)
    simp only [hdecT, hin, ↓reduceIte, hsomeEq, hnoneEq, PolyNatExpr.eval, List.getD_cons_zero]
    rw [fixWidth_eq_of_length (by simp only [List.length_append, encodeSlot_length]; ring)]
    simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  · have hdecF : decide (i + 1 ≤ n) = false := decide_eq_false (by omega)
    simp only [hdecF, hin, Bool.false_eq_true, ↓reduceIte, hinertEq,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [fixWidth_eq_of_length (by
      simp only [List.length_append, encodeRawRule_length, List.length_cons, List.length_nil]
      ring), List.append_assoc]

/-- Helper aligning the 3-DNF cube block of `coQbf1ToPosMinProg`. -/
private theorem evalW_coQbf1_cubeBody {x bW : Word} {φ : QBFkInst 1}
    (hxForm : x = pairWord
      (pairWord (pairWord (List.replicate (φ.blockLens 0) true) []) (List.replicate φ.litWidth true))
      (pairWord (List.replicate φ.matrix.length true) bW))
    (hbodyEq : bW.length = φ.matrix.length * (3 * (φ.litWidth + 1)))
    (hmatEq : φ.matrix = decodeMatrix φ.litWidth φ.matrix.length bW)
    (hWle : φ.litWidth + 1 ≤ x.length + 2) :
    evalW (.flatMapFixed .inputLen (.mul (.const 5) (.add .inputLen (.const 3)))
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
        (.ite (.or (.or (coQbf1TrivFalseLitProg 0) (coQbf1TrivFalseLitProg 1)) (coQbf1TrivFalseLitProg 2))
          inertPosDisjRuleProg
          (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen)) noneSlotProg)
            (coQbf1PosSlotProg 0)) (coQbf1PosSlotProg 1)) (coQbf1PosSlotProg 2)))
        inertPosDisjRuleProg)) x [] =
    ((List.range x.length).map fun c =>
      match φ.matrix[c]? with
      | none => ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩
      | some cl =>
        if (!(decide (cl.l₁.varIdx < φ.blockLens 0)) && cl.l₁.pos) ||
           (!(decide (cl.l₂.varIdx < φ.blockLens 0)) && cl.l₂.pos) ||
           (!(decide (cl.l₃.varIdx < φ.blockLens 0)) && cl.l₃.pos) then
          ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩
        else
          ⟨[some (2 * x.length), none],
           [if cl.l₁.varIdx < φ.blockLens 0 then some (2 * cl.l₁.varIdx + if cl.l₁.pos then 0 else 1) else none,
            if cl.l₂.varIdx < φ.blockLens 0 then some (2 * cl.l₂.varIdx + if cl.l₂.pos then 0 else 1) else none,
            if cl.l₃.varIdx < φ.blockLens 0 then some (2 * cl.l₃.varIdx + if cl.l₃.pos then 0 else 1) else none],
           []⟩).flatMap (encodeRawRule (x.length + 2)) := by
  set n := φ.blockLens 0; set W := φ.litWidth; set C := φ.matrix.length
  have hnoneEq := evalW_noneSlotProg_eg x
  have hsomeEq := evalW_someSlotProg_eg x
  have hinertEq := evalW_inertPosDisjRuleProg_eg x
  rw [List.flatMap_map]
  simp only [evalW, PolyNatExpr.eval]
  refine List.flatMap_congr fun c _ => ?_
  have hcondC : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id))) x [c] =
      decide (c + 1 ≤ C) := by
    simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
      hxForm, fstWord_pairWord, sndWord_pairWord, List.length_cons, List.length_replicate]
  rw [hcondC]
  by_cases hcLt : c < C
  · have hdecT : decide (c + 1 ≤ C) = true := decide_eq_true (by omega)
    have hget : φ.matrix[c]? = some (φ.matrix[c]'hcLt) := List.getElem?_eq_getElem hcLt
    have hclDec := decodeMatrix_clause_getElem W C bW c hbodyEq hcLt
    have hclEq : (decodeMatrix W C bW).getD c (mkUnit3 ⟨0, false⟩) = φ.matrix[c]'hcLt := by
      rw [← hmatEq, List.getD_eq_getElem?_getD, hget, Option.getD_some]
    rw [hclEq] at hclDec
    have hlitHelper : ∀ (litOff : ℕ) (l : Literal),
        l.pos = bW.getD ((3 * c + litOff) * (W + 1)) false →
        l.varIdx = bitsToNat ((bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W) →
        ((bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W).length = W →
        evalB (coQbf1TrivFalseLitProg litOff) x [c] = (!(decide (l.varIdx < n)) && l.pos) ∧
        evalW (coQbf1PosSlotProg litOff) x [c] =
          encodeSlot (x.length + 2)
            (if l.varIdx < n then some (2 * l.varIdx + if l.pos then 0 else 1) else none) := by
      intro litOff l hposE hvarE hlenE
      constructor
      · simp only [coQbf1TrivFalseLitProg, evalB, evalB_bitAt, evalW, evalW_cons,
          PolyNatExpr.eval, List.getD_cons_zero, hxForm, fstWord_pairWord, sndWord_pairWord,
          List.length_cons, List.length_replicate, getD_replicate_true, ← hposE, ← hvarE]
      · have hcondIn :
            evalB (.bitAtBin (.fst (.fst (.fst .id)))
              (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id)))) x [c] = decide (l.varIdx < n) := by
          simp only [evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero, hxForm,
            fstWord_pairWord, sndWord_pairWord, List.length_replicate, List.length_cons,
            getD_replicate_true, ← hvarE]
        have hbodyS :
            evalW (.ite (.bitAt (.snd (.snd .id))
                (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                  (.cons true (.snd (.fst .id)))))
              (.cons false (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id))))
              (.cons true (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id))))) x [0, c] =
            (!l.pos) :: (bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W := by
          simp only [evalB_bitAt, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
            List.getD_cons_succ, hxForm, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, List.length_cons, ← hposE]
          cases l.pos <;> rfl
        have hstep : evalW (coQbf1PosSlotProg litOff) x [c] =
            if evalB (.bitAtBin (.fst (.fst (.fst .id)))
                (.slice (.snd (.snd .id))
                  (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff)))
                    (.cons true (.snd (.fst .id)))))
                  (.snd (.fst .id)))) x [c] = true then
              true :: fixWidth (x.length + 2)
                (evalW (.ite (.bitAt (.snd (.snd .id))
                    (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                      (.cons true (.snd (.fst .id)))))
                  (.cons false (.slice (.snd (.snd .id))
                    (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                      (.cons true (.snd (.fst .id)))))
                    (.snd (.fst .id))))
                  (.cons true (.slice (.snd (.snd .id))
                    (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
                      (.cons true (.snd (.fst .id)))))
                    (.snd (.fst .id))))) x [0, c])
            else evalW noneSlotProg x [c] := by
          unfold coQbf1PosSlotProg
          simp only [evalW_cons, evalW, PolyNatExpr.eval, List.range_one, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
        rw [hstep, hcondIn]
        by_cases hlt : l.varIdx < n
        · simp only [hlt, decide_true, ↓reduceIte, encodeSlot]
          rw [hbodyS, ← natToBits_two_mul_add_eq_fixWidth hlenE hWle, ← hvarE]
          cases l.pos <;> rfl
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnoneEq]
    have h0eq : (3 * c + 0) * (W + 1) = c * (3 * (W + 1)) := by ring
    have h1eq : (3 * c + 1) * (W + 1) = c * (3 * (W + 1)) + (W + 1) := by ring
    have h2eq : (3 * c + 2) * (W + 1) = c * (3 * (W + 1)) + 2 * (W + 1) := by ring
    have h0 := hlitHelper 0 (φ.matrix[c]'hcLt).l₁ (by rw [h0eq]; exact hclDec.1.1)
      (by rw [h0eq]; exact hclDec.1.2.1) (by rw [h0eq]; exact hclDec.1.2.2)
    have h1 := hlitHelper 1 (φ.matrix[c]'hcLt).l₂ (by rw [h1eq]; exact hclDec.2.1.1)
      (by rw [h1eq]; exact hclDec.2.1.2.1) (by rw [h1eq]; exact hclDec.2.1.2.2)
    have h2 := hlitHelper 2 (φ.matrix[c]'hcLt).l₃ (by rw [h2eq]; exact hclDec.2.2.1)
      (by rw [h2eq]; exact hclDec.2.2.2.1) (by rw [h2eq]; exact hclDec.2.2.2.2)
    rw [hdecT, hget]; simp only [↓reduceIte, evalB_or, h0.1, h1.1, h2.1]
    by_cases htf :
        ((!(decide ((φ.matrix[c]'hcLt).l₁.varIdx < n)) && (φ.matrix[c]'hcLt).l₁.pos) ||
         (!(decide ((φ.matrix[c]'hcLt).l₂.varIdx < n)) && (φ.matrix[c]'hcLt).l₂.pos) ||
         (!(decide ((φ.matrix[c]'hcLt).l₃.varIdx < n)) && (φ.matrix[c]'hcLt).l₃.pos)) = true
    · simp only [htf, ↓reduceIte, hinertEq]
      exact fixWidth_eq_of_length (by
        simp only [encodeRawRule_length, List.length_cons, List.length_nil])
    · simp only [htf, Bool.false_eq_true, ↓reduceIte, hsomeEq, hnoneEq, h0.2, h1.2, h2.2,
        PolyNatExpr.eval]
      rw [fixWidth_eq_of_length (by simp only [List.length_append, encodeSlot_length]; ring)]
      simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
  · have hdecF : decide (c + 1 ≤ C) = false := decide_eq_false (by omega)
    have hnone : φ.matrix[c]? = none := List.getElem?_eq_none (by omega)
    rw [hdecF, hnone]; simp only [Bool.false_eq_true, ↓reduceIte, hinertEq]
    exact fixWidth_eq_of_length (by
      simp only [encodeRawRule_length, List.length_cons, List.length_nil])

/-- Syntactic codec alignment for `coQbf1ToPosMinProg`: on any valid `QBFkInst 1` word `x`, emits
verbatim `pairWord (encodeDisjProg (coQbf1ToPosMinInst x.length φ)) (coQbf1TargetWord x.length (φ.blockLens 0))`. -/
theorem evalW_coQbf1ToPosMinProg_of_some {x : Word} {φ : QBFkInst 1}
    (hdec : decodeQBFk 1 x = some φ) :
    evalW coQbf1ToPosMinProg x [] =
      pairWord (encodeDisjProg (coQbf1ToPosMinInst x.length φ))
        (coQbf1TargetWord x.length (φ.blockLens 0)) := by
  obtain ⟨bW, hxForm, hbodyEq, hmatEq⟩ := (decodeQBFk1_eq_some_iff x φ).mp hdec
  set n := φ.blockLens 0; set W := φ.litWidth; set C := φ.matrix.length
  have hxLen : x.length ≥ n + W + C := by
    rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
  have hWle : W + 1 ≤ x.length + 2 := by omega
  have hvalid : evalB (validQBFkHeaderProg 1 .id) x [] = true := by
    have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
    unfold validQBFkHeaderProg validBlocksProg
    simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, evalW_cons, hxForm,
      fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hrep,
      List.length_replicate, List.length_cons, List.length_nil, hbodyEq, Nat.le_refl,
      decide_true, Bool.and_self]
  have hvarEq := evalW_coQbf1_varBody hxForm
  have hcubeEq := evalW_coQbf1_cubeBody hxForm hbodyEq hmatEq hWle
  have htargEq :
      evalW (.flatMapFixed .inputLen (.const 2)
        (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
          (.const [true, true]) (.const [false, false]))) x [] =
      ((List.range x.length).flatMap fun i => if i < n then [true, true] else [false, false]) := by
    simp only [evalW, PolyNatExpr.eval]
    refine List.flatMap_congr fun i _ => ?_
    have hcondC : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id)))) x [i] =
        decide (i + 1 ≤ n) := by
      simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
        hxForm, fstWord_pairWord, List.length_cons, List.length_replicate]
    rw [hcondC]
    by_cases hin : i < n
    · have hdecT : decide (i + 1 ≤ n) = true := decide_eq_true (by omega)
      simp only [hdecT, hin, ↓reduceIte]
      exact fixWidth_eq_of_length rfl
    · have hdecF : decide (i + 1 ≤ n) = false := decide_eq_false (by omega)
      simp only [hdecF, hin, Bool.false_eq_true, ↓reduceIte]
      exact fixWidth_eq_of_length rfl
  have hrulesLen : (coQbf1ToPosMinInst x.length φ).rules.length = 4 * x.length := by
    dsimp only [coQbf1ToPosMinInst]
    rw [List.length_append, List.length_flatMap, List.length_map, List.length_range]
    have hmap : ((List.range x.length).map fun i =>
        (if i < n then
          ([⟨[some (2 * i), some (2 * i + 1)], [none, none, none], []⟩,
            ⟨[some (2 * i), none], [some (2 * x.length), none, none], []⟩,
            ⟨[some (2 * i + 1), none], [some (2 * x.length), none, none], []⟩] : List RawDisjRule)
        else
          [⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩,
           ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩,
           ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], []⟩]).length) =
        List.replicate x.length 3 := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        split_ifs <;> rfl
    rw [hmap]
    have hsum : ∀ k : ℕ, (List.replicate k 3).sum = 3 * k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]; omega
    rw [hsum]; omega
  have hite : ∀ c a b, evalW (.ite c a b) x [] =
      if evalB c x [] = true then evalW a x [] else evalW b x [] := fun _ _ _ => rfl
  have happ : ∀ a b, evalW (.append a b) x [] = evalW a x [] ++ evalW b x [] := fun _ _ => rfl
  have hun : ∀ e, evalW (.unaryExpr e) x [] = List.replicate (e.eval x.length []) true := fun _ => rfl
  have hcon : ∀ w, evalW (.const w) x [] = w := fun _ => rfl
  have houter : evalW coQbf1ToPosMinProg x [] =
      pairWord
        (pairWord
          (pairWord (pairWord (List.replicate (2 * x.length + 1) true) (List.replicate (x.length + 2) true))
            (pairWord [true, true] (pairWord [true, true, true] [])))
          (pairWord (List.replicate (4 * x.length) true)
            (evalW (.flatMapFixed .inputLen (.mul (.const 15) (.add .inputLen (.const 3)))
              (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
                (.append (.append
                  (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                    (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
                    noneSlotProg) noneSlotProg)
                  (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                    noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg) noneSlotProg))
                  (.append (.append (.append (.append (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
                    noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg) noneSlotProg))
                (.append (.append inertPosDisjRuleProg inertPosDisjRuleProg) inertPosDisjRuleProg))) x [] ++
             evalW (.flatMapFixed .inputLen (.mul (.const 5) (.add .inputLen (.const 3)))
              (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
                (.ite (.or (.or (coQbf1TrivFalseLitProg 0) (coQbf1TrivFalseLitProg 1))
                  (coQbf1TrivFalseLitProg 2))
                  inertPosDisjRuleProg
                  (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen)) noneSlotProg)
                    (coQbf1PosSlotProg 0)) (coQbf1PosSlotProg 1)) (coQbf1PosSlotProg 2)))
                inertPosDisjRuleProg)) x [])))
        (evalW (.flatMapFixed .inputLen (.const 2)
          (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
            (.const [true, true]) (.const [false, false]))) x [] ++ [true]) := by
    unfold coQbf1ToPosMinProg
    rw [hite, hvalid]
    simp only [↓reduceIte, evalW_pair, happ, hun, hcon, PolyNatExpr.eval]
  rw [houter, hvarEq, hcubeEq, htargEq]
  refine congr (congrArg pairWord ?_) rfl
  unfold encodeDisjProg
  rw [hrulesLen]
  simp only [coQbf1ToPosMinInst, List.flatMap_append]
  rfl

/-- Shared constructive reduction `co-QBF_1 (3-DNF-TAUT) ≤_m^p PosMinModelCheckLang` and
`co-QBF_1 ≤_m^p DisjStableCheckLang`. -/
theorem coQBF1_reduces_to_posMin_and_disjStableCheck :
    PolyTimeReducible (coQBFkLang 1) PosMinModelCheckLang ∧
    PolyTimeReducible (coQBFkLang 1) DisjStableCheckLang := by
  have hvalidF_of_none : ∀ x : Word, decodeQBFk 1 x = none →
      evalB (validQBFkHeaderProg 1 .id) x [] = false := by
    intro x hdec
    rw [Bool.eq_false_iff]; intro htrue
    unfold validQBFkHeaderProg at htrue
    simp only [evalB, evalB_allTrueProg_eq, evalW, evalW_cons, Bool.and_eq_true,
      List.length_replicate, List.length_cons, List.length_nil, decide_eq_true_eq] at htrue
    obtain ⟨⟨⟨⟨⟨⟨huP, hu1P⟩, hu2P⟩, hwAll⟩, hcAll⟩, hle1, hle2⟩, hblk⟩ := htrue
    obtain ⟨⟨hdr, bp⟩, hu⟩ := Option.isSome_iff_exists.mp huP
    simp only [fstWord, sndWord, hu] at hu1P hu2P hwAll hcAll hle1 hle2 hblk
    obtain ⟨⟨bW0, wU⟩, hu1⟩ := Option.isSome_iff_exists.mp hu1P
    obtain ⟨⟨cU, bW⟩, hu2⟩ := Option.isSome_iff_exists.mp hu2P
    simp only [hu1, hu2] at hwAll hcAll hle1 hle2 hblk
    simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, fstWord, sndWord, hu, hu1,
      Bool.and_eq_true, decide_eq_true_eq] at hblk
    obtain ⟨⟨hu3P, hnAll⟩, hrestNil⟩ := hblk
    obtain ⟨⟨nU, rest0⟩, hu3⟩ := Option.isSome_iff_exists.mp hu3P
    simp only [hu3] at hnAll hrestNil; subst hrestNil
    have hlenEq : bW.length = cU.length * (3 * (wU.length + 1)) := by
      have h3 : (0 + 1 + 1 + 1) = 3 := rfl
      rw [h3] at hle1 hle2; exact Nat.le_antisymm hle1 hle2
    unfold decodeQBFk at hdec
    simp only [hu, hu1, hu2, hwAll, hcAll, decide_eq_true hlenEq, Bool.and_self, ↓reduceIte,
      decodeBlockLens, hu3, hnAll] at hdec
    cases hdec
  refine ⟨⟨⟨coQbf1ToPosMinProg⟩, fun x => ?_⟩, ⟨⟨coQbf1ToPosMinProg⟩, fun x => ?_⟩⟩
  · simp only [PolyTimeTransducer.run]
    cases hdec : decodeQBFk 1 x with
    | none =>
      have hev : evalW coQbf1ToPosMinProg x [] =
          pairWord (encodeDisjProg nonMinPosInst) [true] := by
        unfold coQbf1ToPosMinProg; simp [evalW, hvalidF_of_none x hdec]
      rw [hev, nonMinPosInst_spec.2.2.1]; simp [coQBFkLang, hdec]
    | some φ =>
      rw [evalW_coQbf1ToPosMinProg_of_some hdec]
      obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk1_eq_some_iff x φ).mp hdec
      have hbounds : φ.blockLens 0 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
        rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
      have hwfP := coQbf1ToPosMinInst_wf_pos hbounds.1
      rw [Bool.eq_iff_iff, posMinModelCheckLang_iff]
      simp only [coQBFkLang, hdec]
      constructor
      · intro htaut
        exact ⟨_, _, coQbf1ToPosMinInst x.length φ, rfl, decodeDisjProg_encodeDisjProg hwfP.1,
          hwfP.2, coQbf1TargetWord_length _ _,
          (evalCoQBFk1_iff_isMinModel hbounds.1 hbounds.2).mp htaut⟩
      · rintro ⟨w', M', inst', hEq, hdec', _, _, hst⟩
        have hpair := congrArg unpairWord hEq
        simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rw [decodeDisjProg_encodeDisjProg hwfP.1, Option.some.injEq] at hdec'; subst hdec'
        exact (evalCoQBFk1_iff_isMinModel hbounds.1 hbounds.2).mpr hst
  · simp only [PolyTimeTransducer.run]
    cases hdec : decodeQBFk 1 x with
    | none =>
      have hev : evalW coQbf1ToPosMinProg x [] =
          pairWord (encodeDisjProg nonMinPosInst) [true] := by
        unfold coQbf1ToPosMinProg; simp [evalW, hvalidF_of_none x hdec]
      rw [hev, nonMinPosInst_spec.2.2.2]; simp [coQBFkLang, hdec]
    | some φ =>
      rw [evalW_coQbf1ToPosMinProg_of_some hdec]
      obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk1_eq_some_iff x φ).mp hdec
      have hbounds : φ.blockLens 0 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
        rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
      have hwfP := coQbf1ToPosMinInst_wf_pos hbounds.1
      rw [Bool.eq_iff_iff, disjStableCheckLang_iff]
      simp only [coQBFkLang, hdec]
      constructor
      · intro htaut
        exact ⟨_, _, coQbf1ToPosMinInst x.length φ, rfl, decodeDisjProg_encodeDisjProg hwfP.1,
          coQbf1TargetWord_length _ _,
          (evalCoQBFk1_iff_isMinModel hbounds.1 hbounds.2).mp htaut⟩
      · rintro ⟨w', M', inst', hEq, hdec', _, hst⟩
        have hpair := congrArg unpairWord hEq
        simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rw [decodeDisjProg_encodeDisjProg hwfP.1, Option.some.injEq] at hdec'; subst hdec'
        exact (evalCoQBFk1_iff_isMinModel hbounds.1 hbounds.2).mpr hst

/-- **Flagship Theorem 3 (Cadoli 1992, *Inf. Process. Lett.* **44**(3):113–118):**
Propositional positive disjunctive minimal-model checking `PosMinModelCheckLang` is
`≤_m^p`-complete for `coNP = Π₁ᴾ` (`InQuantPi 1`). -/
theorem cadoli92_pos_min_model_check_conp_complete :
    InQuantPi 1 PosMinModelCheckLang ∧
    ∀ L : Lang, InQuantPi 1 L → PolyTimeReducible L PosMinModelCheckLang :=
  ⟨posMinModelCheck_in_pi1, fun _ hL =>
    polyTimeReducible_trans (wrathall76_level1_3sat_and_3dnf_taut_complete.2.2 _ hL)
      coQBF1_reduces_to_posMin_and_disjStableCheck.1⟩

/-- **Flagship Theorem 4 (Eiter–Gottlob 1995, *Ann. Math. Artif. Intell.* **15**(3–4):289–323):**
Disjunctive stable-model checking `DisjStableCheckLang` is `≤_m^p`-complete for `coNP = Π₁ᴾ`
(`InQuantPi 1`). -/
theorem eg95_disj_stable_check_conp_complete :
    InQuantPi 1 DisjStableCheckLang ∧
    ∀ L : Lang, InQuantPi 1 L → PolyTimeReducible L DisjStableCheckLang :=
  ⟨disjStableCheck_in_pi1, fun _ hL =>
    polyTimeReducible_trans (wrathall76_level1_3sat_and_3dnf_taut_complete.2.2 _ hL)
      coQBF1_reduces_to_posMin_and_disjStableCheck.2⟩

/-! ## Section 3: `Σ₂ᴾ`-Completeness of Disjunctive Stable-Model Existence (Eiter–Gottlob 1995) -/

/-- Executable decision language `DisjStableExistLang`: accepts `w` iff `w` decodes to a well-formed
ground disjunctive logic program admitting at least one Gelfond–Lifschitz disjunctive stable model. -/
def DisjStableExistLang : Lang := fun w =>
  match decodeDisjProg w with
  | none => false
  | some inst =>
    (wordsOfLen inst.numAtoms).any fun mw =>
      decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms mw))

/-- Semantic characterization of `DisjStableExistLang`. -/
theorem disjStableExistLang_iff (w : Word) :
    DisjStableExistLang w = true ↔
      ∃ inst : DisjProgInst, decodeDisjProg w = some inst ∧
        ∃ M : Finset (Fin inst.numAtoms), IsDisjStableModel inst.toDisjProg M := by
  unfold DisjStableExistLang
  cases hdec : decodeDisjProg w with
  | none => simp
  | some inst =>
    simp only [Option.some.injEq, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨mw, _, hst⟩; exact ⟨inst, rfl, wordToFinset inst.numAtoms mw, hst⟩
    · rintro ⟨_, rfl, M, hst⟩
      exact ⟨finsetToWord inst.numAtoms M, finsetToWord_length inst.numAtoms M, by simpa using hst⟩

/-- **Eiter–Gottlob (1995) `Σ₂ᴾ` Membership (`disjStableExist_in_sigma2`):**
Disjunctive stable-model existence `DisjStableExistLang` belongs to `Σ₂ᴾ` (`InQuantSigma 2`),
obtained directly by existential quantification over `DisjStableCheckLang ∈ Π₁ᴾ`. -/
theorem disjStableExist_in_sigma2 : InQuantSigma 2 DisjStableExistLang := by
  rw [inQuantSigma_succ_iff]
  refine ⟨⟨1, 1⟩, DisjStableCheckLang, disjStableCheck_in_pi1, fun w => ?_⟩
  rw [disjStableExistLang_iff]
  constructor
  · rintro ⟨inst, hdec, M, hst⟩
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    refine ⟨finsetToWord inst.numAtoms M, ?_, (disjStableCheckLang_iff _).mpr ?_⟩
    · rw [finsetToWord_length]; simp only [PolyBound.eval, pow_one]; have := hwfB.2.1; omega
    · exact ⟨w, finsetToWord inst.numAtoms M, inst, rfl, hdec, finsetToWord_length _ _,
        by simpa using hst⟩
  · rintro ⟨M_w, _, hchk⟩
    obtain ⟨w', M', inst, hEq, hdec, _, hst⟩ := (disjStableCheckLang_iff _).mp hchk
    have hpair := congrArg unpairWord hEq
    simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    exact ⟨inst, hdec, wordToFinset inst.numAtoms M_w, hst⟩

/-- Structural unpacking law for `decodeQBFk 2 x = some φ`. -/
theorem decodeQBFk2_eq_some_iff (x : Word) (φ : QBFkInst 2) :
    decodeQBFk 2 x = some φ ↔
      ∃ bodyW : Word,
        x = pairWord (pairWord (pairWord (List.replicate (φ.blockLens 0) true)
              (pairWord (List.replicate (φ.blockLens 1) true) [])) (List.replicate φ.litWidth true))
              (pairWord (List.replicate φ.matrix.length true) bodyW) ∧
        bodyW.length = φ.matrix.length * (3 * (φ.litWidth + 1)) ∧
        φ.matrix = decodeMatrix φ.litWidth φ.matrix.length bodyW := by
  have hmatLen : ∀ W C bw, (decodeMatrix W C bw).length = C := fun W C => by
    induction C with | zero => intro _; rfl | succ C ih => intro bw; simp [decodeMatrix, ih]
  constructor
  · intro hdec; unfold decodeQBFk at hdec
    cases hu : unpairWord x with
    | none => simp [hu] at hdec
    | some p =>
      rcases p with ⟨hdr, bp⟩; simp only [hu] at hdec
      cases hu1 : unpairWord hdr with
      | none => simp [hu1] at hdec
      | some p1 =>
        rcases p1 with ⟨bW0, wU⟩
        cases hu2 : unpairWord bp with
        | none => simp [hu1, hu2] at hdec
        | some p2 =>
          rcases p2 with ⟨cU, bW⟩; simp only [hu1, hu2] at hdec; split_ifs at hdec with hcond
          cases hdb : decodeBlockLens 2 bW0 with
          | none => simp [hdb] at hdec
          | some lens =>
            simp only [hdb, Option.some.injEq] at hdec; subst hdec; simp only [decodeBlockLens] at hdb
            cases hu3 : unpairWord bW0 with
            | none => simp [hu3] at hdb
            | some p3 =>
              rcases p3 with ⟨nU, rest1⟩; simp only [hu3] at hdb; split_ifs at hdb with hnAll
              cases hu4 : unpairWord rest1 with
              | none => simp [hu4] at hdb
              | some p4 =>
                rcases p4 with ⟨mU, rest2⟩; simp only [hu4] at hdb; split_ifs at hdb with hmAll
                cases rest2 with
                | cons _ _ => simp [decodeBlockLens] at hdb
                | nil =>
                  simp only [decodeBlockLens, Option.some.injEq] at hdb; subst hdb
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have hxEq := unpairWord_sound hu
                  rw [unpairWord_sound hu1, unpairWord_sound hu2, unpairWord_sound hu3,
                    unpairWord_sound hu4, eq_replicate_true_of_all hnAll,
                    eq_replicate_true_of_all hmAll, eq_replicate_true_of_all hcond.1.1,
                    eq_replicate_true_of_all hcond.1.2] at hxEq
                  exact ⟨bW, by simpa [hmatLen,
                      show Fin.cases nU.length (fun i => Fin.cases mU.length Fin.elim0 i) 0 = nU.length from rfl,
                      show Fin.cases nU.length (fun i => Fin.cases mU.length Fin.elim0 i) 1 = mU.length from rfl]
                    using hxEq, by simpa [hmatLen] using hcond.2, by simp [hmatLen]⟩
  · rintro ⟨bodyW, rfl, hlen, hmat⟩
    have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun _ => by simp
    unfold decodeQBFk
    simp only [unpairWord_pairWord, hrep, List.length_replicate, hlen, decide_true, Bool.and_self,
      ↓reduceIte, decodeBlockLens, ← hmat, Option.some.injEq]
    cases φ with | mk lens W mat =>
      simp only [QBFkInst.mk.injEq, and_true]
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Unified Eiter–Gottlob (1995) saturation `DisjProgInst` for `QBFkInst 2`:
- `withConstraint = true` appends `w ← ¬w` (for `Σ₂ᴾ`-hardness of `DisjStableExistLang`),
- `withConstraint = false` appends inert `w ← w` (positive program for brave `Σ₂ᴾ` and cautious `Π₂ᴾ`). -/
def qbf2ToDisjInst (xLen : ℕ) (φ : QBFkInst 2) (withConstraint : Bool) : DisjProgInst :=
  let n := φ.blockLens 0
  let nm := n + φ.blockLens 1
  let wAtom := 2 * xLen
  let inert : RawDisjRule := ⟨[some wAtom, none], [some wAtom, none, none], [none]⟩
  let varRules : List RawDisjRule :=
    (List.range xLen).flatMap fun i =>
      if i < n then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩, inert, inert]
      else if i < nm then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
         ⟨[some (2 * i), none], [some wAtom, none, none], [none]⟩,
         ⟨[some (2 * i + 1), none], [some wAtom, none, none], [none]⟩]
      else [inert, inert, inert]
  let posSlot (l : Literal) : Option ℕ :=
    if l.varIdx < nm then some (2 * l.varIdx + if l.pos then 0 else 1) else none
  let trivFalse (l : Literal) : Bool := !(decide (l.varIdx < nm)) && l.pos
  let cubeRules : List RawDisjRule :=
    (List.range xLen).map fun c =>
      match φ.matrix[c]? with
      | none => inert
      | some cl =>
        if trivFalse cl.l₁ || trivFalse cl.l₂ || trivFalse cl.l₃ then inert
        else ⟨[some wAtom, none], [posSlot cl.l₁, posSlot cl.l₂, posSlot cl.l₃], [none]⟩
  let tailRule : RawDisjRule :=
    if withConstraint then ⟨[some wAtom, none], [none, none, none], [some wAtom]⟩ else inert
  ⟨2 * xLen + 1, xLen + 2, 2, 3, 1, varRules ++ cubeRules ++ [tailRule]⟩

/-- Well-formedness, non-empty heads, and positivity (when `withConstraint = false`) of
`qbf2ToDisjInst xLen φ withConstraint`. -/
theorem qbf2ToDisjInst_wf_props {xLen : ℕ} {φ : QBFkInst 2} (withConstraint : Bool)
    (hnm : φ.blockLens 0 + φ.blockLens 1 ≤ xLen) :
    (qbf2ToDisjInst xLen φ withConstraint).WellFormed ∧
    HasNonEmptyHeads (qbf2ToDisjInst xLen φ withConstraint).toDisjProg ∧
    (withConstraint = false → IsPositiveDisjProg (qbf2ToDisjInst xLen φ withConstraint).toDisjProg) := by
  have hpow : 2 * xLen + 1 < 2 ^ (xLen + 2) := two_mul_add_one_lt_pow_add_two xLen
  have hinert : ∀ o ∈ [some (2 * xLen), none] ++ [some (2 * xLen), none, none] ++ [none],
      ∀ v, o = some v → v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
    intro o ho v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv
    all_goals exact ⟨by omega, by omega⟩
  have hwf : (qbf2ToDisjInst xLen φ withConstraint).WellFormed := by
    intro r hr
    dsimp only [qbf2ToDisjInst] at hr ⊢
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at hr
    rcases hr with (⟨i, hi, hrV⟩ | ⟨c, _, rfl⟩) | rfl
    · by_cases hin : i < φ.blockLens 0
      · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl
        · refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv <;> exact ⟨by omega, by omega⟩
        · exact ⟨rfl, rfl, rfl, hinert⟩
        · exact ⟨rfl, rfl, rfl, hinert⟩
      · simp only [hin, ↓reduceIte] at hrV
        by_cases him : i < φ.blockLens 0 + φ.blockLens 1
        · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv <;> exact ⟨by omega, by omega⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv <;> exact ⟨by omega, by omega⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv <;> exact ⟨by omega, by omega⟩
        · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, hinert⟩
    · cases hcl : φ.matrix[c]? with
      | none => exact ⟨rfl, rfl, rfl, hinert⟩
      | some cl =>
        dsimp only
        by_cases htf :
            ((!(decide (cl.l₁.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₁.pos) ||
             (!(decide (cl.l₂.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₂.pos) ||
             (!(decide (cl.l₃.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₃.pos)) = true
        · simp only [htf, ↓reduceIte]; exact ⟨rfl, rfl, rfl, hinert⟩
        · simp only [htf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
          have hps : ∀ l : Literal,
              (if l.varIdx < φ.blockLens 0 + φ.blockLens 1 then
                some (2 * l.varIdx + if l.pos then 0 else 1) else none) = some v →
                v < 2 * xLen + 1 ∧ v < 2 ^ (xLen + 2) := by
            intro l hl
            by_cases hlt : l.varIdx < φ.blockLens 0 + φ.blockLens 1
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hl; subst hl
              cases l.pos <;> simp <;> exact ⟨by omega, by omega⟩
            · simp only [hlt, ↓reduceIte] at hl; cases hl
          rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl
          · cases hv; exact ⟨by omega, by omega⟩
          · cases hv
          · exact hps cl.l₁ hv
          · exact hps cl.l₂ hv
          · exact hps cl.l₃ hv
          · cases hv
    · cases withConstraint
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, hinert⟩
      · simp only [↓reduceIte]; refine ⟨rfl, rfl, rfl, fun o ho v hv => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((rfl | rfl) | (rfl | rfl | rfl)) | rfl <;> cases hv <;> exact ⟨by omega, by omega⟩
  have hne : HasNonEmptyHeads (qbf2ToDisjInst xLen φ withConstraint).toDisjProg := by
    intro r hr
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    have hfirst : ∃ v < 2 * xLen + 1, some v ∈ rRaw.head := by
      dsimp only [qbf2ToDisjInst] at hrRaw
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_singleton] at hrRaw
      rcases hrRaw with (⟨i, hi, hrV⟩ | ⟨c, _, rfl⟩) | rfl
      · by_cases hin : i < φ.blockLens 0
        · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl
          · exact ⟨2 * i, by omega, by simp⟩
          · exact ⟨2 * xLen, by omega, by simp⟩
          · exact ⟨2 * xLen, by omega, by simp⟩
        · simp only [hin, ↓reduceIte] at hrV
          by_cases him : i < φ.blockLens 0 + φ.blockLens 1
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl
            · exact ⟨2 * i, by omega, by simp⟩
            · exact ⟨2 * i, by omega, by simp⟩
            · exact ⟨2 * i + 1, by omega, by simp⟩
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl <;> exact ⟨2 * xLen, by omega, by simp⟩
      · cases hcl : φ.matrix[c]? with
        | none => exact ⟨2 * xLen, by omega, by simp⟩
        | some cl => dsimp only; split_ifs <;> exact ⟨2 * xLen, by omega, by simp⟩
      · cases withConstraint <;> exact ⟨2 * xLen, by omega, by simp⟩
    obtain ⟨v, hvLt, hvMem⟩ := hfirst
    intro hnil
    dsimp only [qbf2ToDisjInst] at hnil
    have hm : (⟨v, hvLt⟩ : Fin (2 * xLen + 1)) ∈ toFinAtoms (2 * xLen + 1) rRaw.head :=
      (mem_toFinAtoms_iff _ _ _).mpr hvMem
    rw [hnil] at hm; exact List.not_mem_nil hm
  have hpos : withConstraint = false →
      IsPositiveDisjProg (qbf2ToDisjInst xLen φ withConstraint).toDisjProg := by
    intro hwc r hr
    subst hwc
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    dsimp only [qbf2ToDisjInst] at hrRaw
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at hrRaw
    rcases hrRaw with (⟨i, _, hrV⟩ | ⟨c, _, rfl⟩) | rfl
    · by_cases hin : i < φ.blockLens 0
      · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
        rcases hrV with rfl | rfl | rfl <;> rfl
      · simp only [hin, ↓reduceIte] at hrV
        by_cases him : i < φ.blockLens 0 + φ.blockLens 1
        · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl <;> rfl
        · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl <;> rfl
    · cases hcl : φ.matrix[c]? with
      | none => rfl
      | some cl => dsimp only; split_ifs <;> rfl
    · rfl
  exact ⟨hwf, hne, hpos⟩

/-- Exact link between full (`withConstraint = true`) and positive (`withConstraint = false`)
Eiter–Gottlob saturation programs: `M` is a disjunctive stable model of the full program iff `M`
is a disjunctive stable model of the positive program AND contains the saturation atom `w`. -/
theorem qbf2ToDisjInst_full_iff_pos_with_w {xLen : ℕ} {φ : QBFkInst 2}
    (M : Finset (Fin (2 * xLen + 1))) :
    IsDisjStableModel (qbf2ToDisjInst xLen φ true).toDisjProg M ↔
      IsDisjStableModel (qbf2ToDisjInst xLen φ false).toDisjProg M ∧
        (⟨2 * xLen, by omega⟩ : Fin (2 * xLen + 1)) ∈ M := by
  let w : Fin (2 * xLen + 1) := ⟨2 * xLen, by omega⟩
  let P_full : DisjProg (Fin (2 * xLen + 1)) := (qbf2ToDisjInst xLen φ true).toDisjProg
  let P_pos : DisjProg (Fin (2 * xLen + 1)) := (qbf2ToDisjInst xLen φ false).toDisjProg
  have hsplit : ∃ B : DisjProg (Fin (2 * xLen + 1)),
      P_full = B ++ [⟨[w], [], [w]⟩] ∧ P_pos = B ++ [⟨[w], [w], []⟩] := by
    let rawBase : List RawDisjRule :=
      ((List.range xLen).flatMap fun i =>
        if i < φ.blockLens 0 then
          [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
           ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩,
           ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩]
        else if i < φ.blockLens 0 + φ.blockLens 1 then
          [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
           ⟨[some (2 * i), none], [some (2 * xLen), none, none], [none]⟩,
           ⟨[some (2 * i + 1), none], [some (2 * xLen), none, none], [none]⟩]
        else
          [⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩,
           ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩,
           ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩]) ++
      ((List.range xLen).map fun c =>
        match φ.matrix[c]? with
        | none => ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩
        | some cl =>
          if (!(decide (cl.l₁.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₁.pos) ||
             (!(decide (cl.l₂.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₂.pos) ||
             (!(decide (cl.l₃.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₃.pos) then
            ⟨[some (2 * xLen), none], [some (2 * xLen), none, none], [none]⟩
          else
            ⟨[some (2 * xLen), none],
             [if cl.l₁.varIdx < φ.blockLens 0 + φ.blockLens 1 then
                some (2 * cl.l₁.varIdx + if cl.l₁.pos then 0 else 1) else none,
              if cl.l₂.varIdx < φ.blockLens 0 + φ.blockLens 1 then
                some (2 * cl.l₂.varIdx + if cl.l₂.pos then 0 else 1) else none,
              if cl.l₃.varIdx < φ.blockLens 0 + φ.blockLens 1 then
                some (2 * cl.l₃.varIdx + if cl.l₃.pos then 0 else 1) else none],
             [none]⟩)
    refine ⟨rawBase.map fun r =>
      ⟨toFinAtoms (2 * xLen + 1) r.head, toFinAtoms (2 * xLen + 1) r.pos,
        toFinAtoms (2 * xLen + 1) r.neg⟩, ?_, ?_⟩
    · dsimp only [P_full, DisjProgInst.toDisjProg, qbf2ToDisjInst]
      rw [List.map_append]; congr 1
      simp only [↓reduceIte, List.map_cons, List.map_nil, toFinAtoms, List.filterMap_cons,
        List.filterMap_nil, show 2 * xLen < 2 * xLen + 1 by omega, ↓reduceDIte, w]
    · dsimp only [P_pos, DisjProgInst.toDisjProg, qbf2ToDisjInst]
      rw [List.map_append]; congr 1
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, toFinAtoms,
        List.filterMap_cons, List.filterMap_nil, show 2 * xLen < 2 * xLen + 1 by omega,
        ↓reduceDIte, w]
  obtain ⟨B, hPf, hPp⟩ := hsplit
  have hmodEq : ∀ hw : w ∈ M, ∀ S : Finset (Fin (2 * xLen + 1)),
      IsPosDisjModel (disjReduct P_full M) S ↔ IsPosDisjModel (disjReduct P_pos M) S := by
    intro hw S
    have hredF : disjReduct P_full M = disjReduct B M := by
      rw [hPf]; unfold disjReduct
      simp only [List.filter_append, List.filter_cons, List.filter_nil,
        List.all_cons, List.all_nil, Bool.and_true, decide_eq_false (not_not.mpr hw),
        Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hredP : disjReduct P_pos M = disjReduct B M ++ [⟨[w], [w]⟩] := by
      rw [hPp]; unfold disjReduct
      simp only [List.filter_append, List.map_append, List.filter_cons, List.filter_nil,
        List.all_nil, ↓reduceIte, List.map_cons, List.map_nil]
    rw [hredF, hredP, isPosDisjModel_append]
    constructor
    · intro hB; refine ⟨hB, fun q hq hpos => ?_⟩
      rw [List.mem_singleton] at hq; subst hq
      exact ⟨w, by simp, hpos w (by simp)⟩
    · exact And.left
  constructor
  · intro hst
    have hwM : w ∈ M := by
      by_contra hwnot
      have hq : (⟨[w], []⟩ : PosDisjRule (Fin (2 * xLen + 1))) ∈ disjReduct P_full M :=
        (mem_disjReduct_iff _ _ _).mpr ⟨⟨[w], [], [w]⟩, by rw [hPf]; simp, rfl, rfl,
          fun c hc => by rw [List.mem_singleton.mp hc]; exact hwnot⟩
      obtain ⟨h, hh, hhM⟩ := hst.1 ⟨[w], []⟩ hq (fun _ hb => (List.not_mem_nil hb).elim)
      rw [List.mem_singleton.mp hh] at hhM; exact hwnot hhM
    refine ⟨⟨(hmodEq hwM M).mp hst.1, fun S hSM hSmod => hst.2 S hSM ((hmodEq hwM S).mpr hSmod)⟩, hwM⟩
  · rintro ⟨hst, hwM⟩
    exact ⟨(hmodEq hwM M).mpr hst.1, fun S hSM hSmod => hst.2 S hSM ((hmodEq hwM S).mp hSmod)⟩

/-- **Master Semantic Theorem for Eiter–Gottlob (1995) Saturation (`evalQBFk2_iff_exists_posDisjStableModel_with_w`):**
A `QBF_2` formula `φ` (`∃ X ∀ Y, evalDNF3 (X ++ Y) φ.matrix`) is true iff the positive saturation
program `(qbf2ToDisjInst xLen φ false).toDisjProg` admits a disjunctive stable model containing `w`. -/
theorem evalQBFk2_iff_exists_posDisjStableModel_with_w {xLen : ℕ} {φ : QBFkInst 2}
    (hnm : φ.blockLens 0 + φ.blockLens 1 ≤ xLen) (hc : φ.matrix.length ≤ xLen) :
    evalQBFk 2 φ = true ↔
      ∃ M : Finset (Fin (2 * xLen + 1)),
        IsDisjStableModel (qbf2ToDisjInst xLen φ false).toDisjProg M ∧
        (⟨2 * xLen, by omega⟩ : Fin (2 * xLen + 1)) ∈ M := by
  set n := φ.blockLens 0
  set m := φ.blockLens 1
  set nm := n + m
  set N := 2 * xLen + 1
  let inst := qbf2ToDisjInst xLen φ false
  let P : DisjProg (Fin N) := inst.toDisjProg
  set w : Fin N := ⟨2 * xLen, by omega⟩
  have hposP : IsPositiveDisjProg P := (qbf2ToDisjInst_wf_props false hnm).2.2 rfl
  have hredAll : ∀ M : Finset (Fin N), disjReduct P M = P.map fun r => ⟨r.head, r.pos⟩ :=
    fun M => disjReduct_of_isPositive hposP M
  have hqbf : evalQBFk 2 φ = true ↔
      ∃ X : Word, X.length = n ∧ ∀ Y : Word, Y.length = m → evalDNF3 (X ++ Y) φ.matrix = true := by
    unfold evalQBFk
    rw [evalQBFBlocksBool_eq_true_iff]
    simp only [evalQBFBlocksProp, qbfkMatrixEval, show 2 % 2 ≠ 1 by decide, ↓reduceIte,
      List.nil_append, n, m]
    rfl
  rw [hqbf]
  constructor
  · rintro ⟨X, hXlen, hallY⟩
    let M : Finset (Fin N) := Finset.univ.filter fun u =>
      (u.val < 2 * n ∧
        ((u.val % 2 = 0 ∧ X.getD (u.val / 2) false = true) ∨
         (u.val % 2 = 1 ∧ X.getD (u.val / 2) false = false))) ∨
      (2 * n ≤ u.val ∧ u.val < 2 * nm) ∨
      u.val = 2 * xLen
    have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr (Or.inr rfl)⟩
    have hMmod : IsPosDisjModel (disjReduct P M) M := by
      rw [hredAll M]
      intro q hq _
      obtain ⟨rDisj, hrDisj, rfl⟩ := List.mem_map.mp hq
      dsimp only [P, DisjProgInst.toDisjProg, inst, qbf2ToDisjInst] at hrDisj
      obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_singleton] at hrRaw
      rcases hrRaw with (⟨i, _, hrV⟩ | ⟨c, _, rfl⟩) | rfl
      · by_cases hin : i < φ.blockLens 0
        · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl
          · cases hbit : X.getD i false
            · refine ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by dsimp only; omega,
                  Or.inr ⟨by dsimp only; omega, by simpa [show (2 * i + 1) / 2 = i by omega] using hbit⟩⟩⟩⟩
            · refine ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by dsimp only; omega,
                  Or.inl ⟨by dsimp only; omega, by simpa [show (2 * i) / 2 = i by omega] using hbit⟩⟩⟩⟩
          · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
          · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
        · simp only [hin, ↓reduceIte] at hrV
          by_cases him : i < φ.blockLens 0 + φ.blockLens 1
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl
            · exact ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩⟩
            · exact ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩⟩
            · exact ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩⟩
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl <;>
              exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
      · cases hcl : φ.matrix[c]? with
        | none => exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
        | some cl => dsimp only; split_ifs <;> exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
      · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwM⟩
    refine ⟨M, ⟨hMmod, fun (S : Finset (Fin N)) hSM hSmod => ?_⟩, hwM⟩
    change IsPosDisjModel (disjReduct P M) S at hSmod
    rw [hredAll M] at hSmod
    have hchoiceS : ∀ i : ℕ, (hi : i < nm) →
        (⟨2 * i, by omega⟩ : Fin N) ∈ S ∨ (⟨2 * i + 1, by omega⟩ : Fin N) ∈ S := by
      intro i hi
      have hrRaw : (⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩ : RawDisjRule) ∈
          inst.rules := by
        dsimp only [inst, qbf2ToDisjInst]
        apply List.mem_append_left; apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
        by_cases hin : i < φ.blockLens 0
        · simp [hin]
        · simp [hin, show i < φ.blockLens 0 + φ.blockLens 1 from hi]
      have hqMem : (⟨toFinAtoms N [some (2 * i), some (2 * i + 1)],
          toFinAtoms N [none, none, none]⟩ : PosDisjRule (Fin N)) ∈
          P.map fun r => ⟨r.head, r.pos⟩ :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrRaw, rfl⟩, rfl⟩
      obtain ⟨h, hh, hhS⟩ := hSmod _ hqMem (fun b hb => by rw [mem_toFinAtoms_iff] at hb; simp at hb)
      rw [mem_toFinAtoms_iff] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hh
      rcases hh with h0 | h1
      · exact Or.inl ((Fin.ext h0 : h = ⟨2 * i, by omega⟩) ▸ hhS)
      · exact Or.inr ((Fin.ext h1 : h = ⟨2 * i + 1, by omega⟩) ▸ hhS)
    have hxInS : ∀ i : ℕ, (hi : i < n) →
        ((X.getD i false = true → (⟨2 * i, by omega⟩ : Fin N) ∈ S) ∧
         (X.getD i false = false → (⟨2 * i + 1, by omega⟩ : Fin N) ∈ S)) := by
      intro i hi
      have hch := hchoiceS i (by omega)
      constructor
      · intro hT
        refine hch.resolve_right fun h1S => ?_
        have h1M := (Finset.mem_filter.mp (hSM h1S)).2
        rcases h1M with ⟨_, ⟨hbad, _⟩ | ⟨_, hF⟩⟩ | (⟨hbad, _⟩ | hbad)
        · dsimp only at hbad; omega
        · simp only [show (2 * i + 1) / 2 = i by omega] at hF; rw [hT] at hF; cases hF
        · dsimp only at hbad; omega
        · dsimp only at hbad; omega
      · intro hF
        refine hch.resolve_left fun h0S => ?_
        have h0M := (Finset.mem_filter.mp (hSM h0S)).2
        rcases h0M with ⟨_, ⟨_, hT⟩ | ⟨hbad, _⟩⟩ | (⟨hbad, _⟩ | hbad)
        · simp only [show (2 * i) / 2 = i by omega] at hT; rw [hF] at hT; cases hT
        · dsimp only at hbad; omega
        · dsimp only at hbad; omega
        · dsimp only at hbad; omega
    have hwS : w ∈ S := by
      by_contra hwNotS
      let Y : Word := (List.range m).map fun j =>
        if h : j < m then decide ((⟨2 * (n + j), by omega⟩ : Fin N) ∈ S) else false
      have hYlen : Y.length = m := by simp [Y]
      have hYget : ∀ j : ℕ, (hj : j < m) →
          Y.getD j false = decide ((⟨2 * (n + j), by omega⟩ : Fin N) ∈ S) := by
        intro j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp [Y, hj]
      have hdnf := hallY Y hYlen
      unfold evalDNF3 at hdnf
      obtain ⟨cl, hclMem, hclT⟩ := List.any_eq_true.mp hdnf
      obtain ⟨c, hcLt, rfl⟩ := List.mem_iff_getElem.mp hclMem
      have hlitOk : ∀ l : Literal, evalLit (X ++ Y) l = true →
          ¬ (!(decide (l.varIdx < nm)) && l.pos) = true ∧
          (∀ v : ℕ, (if l.varIdx < nm then some (2 * l.varIdx + if l.pos then 0 else 1) else none) = some v →
            ∀ hv : v < N, (⟨v, hv⟩ : Fin N) ∈ S) := by
        intro l hl
        unfold evalLit at hl
        by_cases hlt : l.varIdx < nm
        · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            not_false_eq_true, ↓reduceIte, Option.some.injEq, true_and]
          intro v hv hvN; subst hv
          by_cases hxn : l.varIdx < n
          · have hgetXY : (X ++ Y).getD l.varIdx false = X.getD l.varIdx false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            rw [hgetXY] at hl
            revert hvN
            cases hpol : l.pos
            · intro hvN; rw [hpol] at hl
              simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hl ⊢
              exact (hxInS l.varIdx hxn).2 hl
            · intro hvN; rw [hpol] at hl
              simp only [↓reduceIte, Nat.add_zero, beq_iff_eq] at hl ⊢
              exact (hxInS l.varIdx hxn).1 hl
          · have hjm : l.varIdx - n < m := by omega
            have hgetXY : (X ++ Y).getD l.varIdx false = Y.getD (l.varIdx - n) false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hXlen,
                ← List.getD_eq_getElem?_getD]
            rw [hgetXY, hYget (l.varIdx - n) hjm] at hl
            have hidxEq : n + (l.varIdx - n) = l.varIdx := by omega
            revert hvN
            cases hpol : l.pos
            · intro hvN; rw [hpol] at hl
              simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_false_iff_not] at hl ⊢
              have hnot0 : (⟨2 * l.varIdx, by omega⟩ : Fin N) ∉ S := by
                convert hl using 2; exact Fin.ext (by dsimp only; omega)
              exact (hchoiceS l.varIdx hlt).resolve_left hnot0
            · intro hvN; rw [hpol] at hl
              simp only [↓reduceIte, Nat.add_zero, beq_iff_eq, decide_eq_true_eq] at hl ⊢
              convert hl using 1; exact Fin.ext (by dsimp only; omega)
        · have hgetF : (X ++ Y).getD l.varIdx false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hXlen, hYlen]; omega)]; rfl
          rw [hgetF] at hl
          cases hpol : l.pos
          · simp [hlt]
          · rw [hpol] at hl; simp at hl
      simp only [evalCube3, Bool.and_eq_true] at hclT
      have hl1 := hlitOk (φ.matrix[c]'hcLt).l₁ hclT.1.1
      have hl2 := hlitOk (φ.matrix[c]'hcLt).l₂ hclT.1.2
      have hl3 := hlitOk (φ.matrix[c]'hcLt).l₃ hclT.2
      have hnotTf :
          ((!(decide ((φ.matrix[c]'hcLt).l₁.varIdx < nm)) && (φ.matrix[c]'hcLt).l₁.pos) ||
           (!(decide ((φ.matrix[c]'hcLt).l₂.varIdx < nm)) && (φ.matrix[c]'hcLt).l₂.pos) ||
           (!(decide ((φ.matrix[c]'hcLt).l₃.varIdx < nm)) && (φ.matrix[c]'hcLt).l₃.pos)) = false := by
        simp only [Bool.or_eq_false_iff]
        exact ⟨⟨Bool.eq_false_iff.mpr hl1.1, Bool.eq_false_iff.mpr hl2.1⟩, Bool.eq_false_iff.mpr hl3.1⟩
      set rCube : RawDisjRule :=
        ⟨[some (2 * xLen), none],
         [if (φ.matrix[c]'hcLt).l₁.varIdx < nm then
            some (2 * (φ.matrix[c]'hcLt).l₁.varIdx + if (φ.matrix[c]'hcLt).l₁.pos then 0 else 1) else none,
          if (φ.matrix[c]'hcLt).l₂.varIdx < nm then
            some (2 * (φ.matrix[c]'hcLt).l₂.varIdx + if (φ.matrix[c]'hcLt).l₂.pos then 0 else 1) else none,
          if (φ.matrix[c]'hcLt).l₃.varIdx < nm then
            some (2 * (φ.matrix[c]'hcLt).l₃.varIdx + if (φ.matrix[c]'hcLt).l₃.pos then 0 else 1) else none],
         [none]⟩
      have hrCubeMem : rCube ∈ inst.rules := by
        dsimp only [inst, qbf2ToDisjInst]
        apply List.mem_append_left; apply List.mem_append_right
        refine List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
        simp only [List.getElem?_eq_getElem hcLt, nm, n, m, hnotTf, Bool.false_eq_true, ↓reduceIte, rCube]
      have hqMem : (⟨toFinAtoms N rCube.head, toFinAtoms N rCube.pos⟩ : PosDisjRule (Fin N)) ∈
          P.map fun r => ⟨r.head, r.pos⟩ :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rCube, hrCubeMem, rfl⟩, rfl⟩
      obtain ⟨h, hh, hhS⟩ := hSmod _ hqMem (fun b hb => by
        rw [mem_toFinAtoms_iff] at hb
        simp only [rCube, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h1 | h2 | h3
        · exact hl1.2 b.val h1.symm b.isLt
        · exact hl2.2 b.val h2.symm b.isLt
        · exact hl3.2 b.val h3.symm b.isLt)
      rw [mem_toFinAtoms_iff] at hh
      simp only [rCube, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        reduceCtorEq] at hh
      exact hwNotS ((Fin.ext hh : h = w) ▸ hhS)
    refine Finset.Subset.antisymm hSM fun a haM => ?_
    rcases (Finset.mem_filter.mp haM).2 with ⟨haLt, ⟨hpar, hT⟩ | ⟨hpar, hF⟩⟩ | (⟨haGe, haLt⟩ | haw)
    · have hi : a.val / 2 < n := by omega
      have haEq : a = ⟨2 * (a.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [haEq]; exact (hxInS (a.val / 2) hi).1 hT
    · have hi : a.val / 2 < n := by omega
      have haEq : a = ⟨2 * (a.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [haEq]; exact (hxInS (a.val / 2) hi).2 hF
    · set i := a.val / 2
      have hinNot : ¬ (i < φ.blockLens 0) := by omega
      have him : i < φ.blockLens 0 + φ.blockLens 1 := by omega
      have hsat : ∀ k : ℕ, (hk : k = 2 * i ∨ k = 2 * i + 1) → (⟨k, by omega⟩ : Fin N) ∈ S := by
        intro k hk
        have hrSat : (⟨[some k, none], [some (2 * xLen), none, none], [none]⟩ : RawDisjRule) ∈
            inst.rules := by
          dsimp only [inst, qbf2ToDisjInst]
          apply List.mem_append_left; apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
          simp only [hinNot, him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          rcases hk with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        have hqSat : (⟨toFinAtoms N [some k, none],
            toFinAtoms N [some (2 * xLen), none, none]⟩ : PosDisjRule (Fin N)) ∈
            P.map fun r => ⟨r.head, r.pos⟩ :=
          List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrSat, rfl⟩, rfl⟩
        obtain ⟨h, hh, hhS⟩ := hSmod _ hqSat (fun b hb => by
          rw [mem_toFinAtoms_iff] at hb
          simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
            reduceCtorEq] at hb
          exact (Fin.ext hb : b = w) ▸ hwS)
        rw [mem_toFinAtoms_iff] at hh
        simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
          reduceCtorEq] at hh
        exact (Fin.ext hh : h = ⟨k, by omega⟩) ▸ hhS
      have hpar : a.val = 2 * i ∨ a.val = 2 * i + 1 := by omega
      have haEq : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [haEq]; exact hsat a.val hpar
    · exact (Fin.ext haw : a = w) ▸ hwS
  · rintro ⟨M, hst, hwM⟩
    have hMmod : IsPosDisjModel (P.map fun r => ⟨r.head, r.pos⟩) M := by
      have h1 := hst.1; change IsPosDisjModel (disjReduct P M) M at h1; rw [hredAll M] at h1; exact h1
    have hchoiceM : ∀ i : ℕ, (hi : i < nm) →
        (⟨2 * i, by omega⟩ : Fin N) ∈ M ∨ (⟨2 * i + 1, by omega⟩ : Fin N) ∈ M := by
      intro i hi
      have hrRaw : (⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩ : RawDisjRule) ∈
          inst.rules := by
        dsimp only [inst, qbf2ToDisjInst]
        apply List.mem_append_left; apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
        by_cases hin : i < φ.blockLens 0
        · simp [hin]
        · simp [hin, show i < φ.blockLens 0 + φ.blockLens 1 from hi]
      have hqMem : (⟨toFinAtoms N [some (2 * i), some (2 * i + 1)],
          toFinAtoms N [none, none, none]⟩ : PosDisjRule (Fin N)) ∈
          P.map fun r => ⟨r.head, r.pos⟩ :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrRaw, rfl⟩, rfl⟩
      obtain ⟨h, hh, hhM⟩ := hMmod _ hqMem (fun b hb => by rw [mem_toFinAtoms_iff] at hb; simp at hb)
      rw [mem_toFinAtoms_iff] at hh
      simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at hh
      rcases hh with h0 | h1
      · exact Or.inl ((Fin.ext h0 : h = ⟨2 * i, by omega⟩) ▸ hhM)
      · exact Or.inr ((Fin.ext h1 : h = ⟨2 * i + 1, by omega⟩) ▸ hhM)
    have hySatM : ∀ i : ℕ, (hi1 : n ≤ i) → (hi2 : i < nm) →
        (⟨2 * i, by omega⟩ : Fin N) ∈ M ∧ (⟨2 * i + 1, by omega⟩ : Fin N) ∈ M := by
      intro i hi1 hi2
      have hsat1 : ∀ k : ℕ, (hk : k = 2 * i ∨ k = 2 * i + 1) → (⟨k, by omega⟩ : Fin N) ∈ M := by
        intro k hk
        have hrSat : (⟨[some k, none], [some (2 * xLen), none, none], [none]⟩ : RawDisjRule) ∈
            inst.rules := by
          dsimp only [inst, qbf2ToDisjInst]
          apply List.mem_append_left; apply List.mem_append_left
          refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
          simp only [show ¬(i < φ.blockLens 0) by omega, show i < φ.blockLens 0 + φ.blockLens 1 by omega,
            ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          rcases hk with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        have hqSat : (⟨toFinAtoms N [some k, none],
            toFinAtoms N [some (2 * xLen), none, none]⟩ : PosDisjRule (Fin N)) ∈
            P.map fun r => ⟨r.head, r.pos⟩ :=
          List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrSat, rfl⟩, rfl⟩
        obtain ⟨h, hh, hhM⟩ := hMmod _ hqSat (fun b hb => by
          rw [mem_toFinAtoms_iff] at hb
          simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
            reduceCtorEq] at hb
          exact (Fin.ext hb : b = w) ▸ hwM)
        rw [mem_toFinAtoms_iff] at hh
        simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
          reduceCtorEq] at hh
        exact (Fin.ext hh : h = ⟨k, by omega⟩) ▸ hhM
      exact ⟨hsat1 (2 * i) (Or.inl rfl), hsat1 (2 * i + 1) (Or.inr rfl)⟩
    have hxExcl : ∀ i : ℕ, (hi : i < n) →
        ¬ ((⟨2 * i, by omega⟩ : Fin N) ∈ M ∧ (⟨2 * i + 1, by omega⟩ : Fin N) ∈ M) := by
      rintro i hi ⟨h0M, h1M⟩
      let S : Finset (Fin N) := M.erase ⟨2 * i + 1, by omega⟩
      have hSM : S ⊆ M := Finset.erase_subset _ M
      have hSmod : IsPosDisjModel (disjReduct P M) S := by
        rw [hredAll M]
        intro q hq _
        obtain ⟨rDisj, hrDisj, rfl⟩ := List.mem_map.mp hq
        dsimp only [P, DisjProgInst.toDisjProg, inst, qbf2ToDisjInst] at hrDisj
        obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
        simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_singleton] at hrRaw
        have hwS : w ∈ S := Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only [w]; omega), hwM⟩
        rcases hrRaw with (⟨j, _, hrV⟩ | ⟨c, _, rfl⟩) | rfl
        · by_cases hjn : j < φ.blockLens 0
          · simp only [hjn, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl
            · by_cases hji : j = i
              · subst hji
                exact ⟨⟨2 * j, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), h0M⟩⟩
              · rcases hchoiceM j (by omega) with hj0 | hj1
                · exact ⟨⟨2 * j, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), hj0⟩⟩
                · exact ⟨⟨2 * j + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), hj1⟩⟩
            · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
            · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
          · simp only [hjn, ↓reduceIte] at hrV
            by_cases hjm : j < φ.blockLens 0 + φ.blockLens 1
            · simp only [hjm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
              have hjSat := hySatM j (by omega) (by omega)
              rcases hrV with rfl | rfl | rfl
              · exact ⟨⟨2 * j, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), hjSat.1⟩⟩
              · exact ⟨⟨2 * j, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), hjSat.1⟩⟩
              · exact ⟨⟨2 * j + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), hjSat.2⟩⟩
            · simp only [hjm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
              rcases hrV with rfl | rfl | rfl <;>
                exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
        · cases hcl : φ.matrix[c]? with
          | none => exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
          | some cl => dsimp only; split_ifs <;> exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
        · exact ⟨w, (mem_toFinAtoms_iff N _ w).mpr (by simp [w]), hwS⟩
      have hSeq := hst.2 S hSM hSmod
      rw [← hSeq] at h1M
      exact (Finset.mem_erase.mp h1M).1 rfl
    let X : Word := (List.range n).map fun i =>
      if h : i < n then decide ((⟨2 * i, by omega⟩ : Fin N) ∈ M) else false
    have hXlen : X.length = n := by simp [X]
    have hXget : ∀ i : ℕ, (hi : i < n) →
        X.getD i false = decide ((⟨2 * i, by omega⟩ : Fin N) ∈ M) := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp [X, hi]
    refine ⟨X, hXlen, fun Y hYlen => ?_⟩
    by_contra hdnfF
    have hdnfFalse : evalDNF3 (X ++ Y) φ.matrix = false := by
      cases h : evalDNF3 (X ++ Y) φ.matrix <;> simp_all
    let S : Finset (Fin N) := Finset.univ.filter fun u =>
      u.val < 2 * nm ∧
        ((u.val % 2 = 0 ∧ (X ++ Y).getD (u.val / 2) false = true) ∨
         (u.val % 2 = 1 ∧ (X ++ Y).getD (u.val / 2) false = false))
    have hSM : S ⊆ M := by
      intro u hu
      obtain ⟨huLt, hcase⟩ := (Finset.mem_filter.mp hu).2
      set i := u.val / 2
      by_cases hin : i < n
      · have hgetXY : (X ++ Y).getD i false = decide ((⟨2 * i, by omega⟩ : Fin N) ∈ M) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD, hXget i hin]
        rcases hcase with ⟨hpar, hT⟩ | ⟨hpar, hF⟩
        · rw [hgetXY, decide_eq_true_eq] at hT
          exact (Fin.ext (by dsimp only; omega) : (⟨2 * i, by omega⟩ : Fin N) = u) ▸ hT
        · rw [hgetXY, decide_eq_false_iff_not] at hF
          have h1M := (hchoiceM i (by omega)).resolve_left hF
          exact (Fin.ext (by dsimp only; omega) : (⟨2 * i + 1, by omega⟩ : Fin N) = u) ▸ h1M
      · have hyS := hySatM i (by omega) (by omega)
        rcases hcase with ⟨hpar, _⟩ | ⟨hpar, _⟩
        · exact (Fin.ext (by dsimp only; omega) : (⟨2 * i, by omega⟩ : Fin N) = u) ▸ hyS.1
        · exact (Fin.ext (by dsimp only; omega) : (⟨2 * i + 1, by omega⟩ : Fin N) = u) ▸ hyS.2
    have hwNotS : w ∉ S := fun hwS => by
      have := (Finset.mem_filter.mp hwS).2.1; dsimp only [w] at this; omega
    have hSmod : IsPosDisjModel (disjReduct P M) S := by
      rw [hredAll M]
      intro q hq hposS
      obtain ⟨rDisj, hrDisj, rfl⟩ := List.mem_map.mp hq
      dsimp only [P, DisjProgInst.toDisjProg, inst, qbf2ToDisjInst] at hrDisj
      obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_singleton] at hrRaw
      rcases hrRaw with (⟨i, _, hrV⟩ | ⟨c, _, rfl⟩) | rfl
      · by_cases hin : i < φ.blockLens 0
        · simp only [hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
          rcases hrV with rfl | rfl | rfl
          · cases hbit : (X ++ Y).getD i false
            · refine ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                  Or.inr ⟨by dsimp only; omega, by simpa [show (2 * i + 1) / 2 = i by omega] using hbit⟩⟩⟩
            · refine ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                  Or.inl ⟨by dsimp only; omega, by simpa [show (2 * i) / 2 = i by omega] using hbit⟩⟩⟩
          · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
          · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
        · simp only [hin, ↓reduceIte] at hrV
          by_cases him : i < φ.blockLens 0 + φ.blockLens 1
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl
            · cases hbit : (X ++ Y).getD i false
              · refine ⟨⟨2 * i + 1, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                    Or.inr ⟨by dsimp only; omega, by simpa [show (2 * i + 1) / 2 = i by omega] using hbit⟩⟩⟩
              · refine ⟨⟨2 * i, by omega⟩, (mem_toFinAtoms_iff N _ _).mpr (by simp),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                    Or.inl ⟨by dsimp only; omega, by simpa [show (2 * i) / 2 = i by omega] using hbit⟩⟩⟩
            · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
            · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
          · simp only [him, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hrV
            rcases hrV with rfl | rfl | rfl <;>
              exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
      · cases hcl : φ.matrix[c]? with
        | none =>
          simp only [hcl] at hposS
          exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
        | some cl =>
          simp only [hcl] at hposS ⊢
          by_cases htf :
              ((!(decide (cl.l₁.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₁.pos) ||
               (!(decide (cl.l₂.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₂.pos) ||
               (!(decide (cl.l₃.varIdx < φ.blockLens 0 + φ.blockLens 1)) && cl.l₃.pos)) = true
          · simp only [htf, ↓reduceIte] at hposS ⊢
            exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
          · simp only [htf, Bool.false_eq_true, ↓reduceIte] at hposS ⊢
            exfalso
            have hclMem : cl ∈ φ.matrix := List.mem_of_getElem? hcl
            have hclF : evalCube3 (X ++ Y) cl = false :=
              Bool.eq_false_iff.mpr (List.any_eq_false.mp hdnfFalse cl hclMem)
            have hlitSat : ∀ l : Literal,
                (∀ v : ℕ, (if l.varIdx < nm then some (2 * l.varIdx + if l.pos then 0 else 1) else none) = some v →
                  ∀ hv : v < N, (⟨v, hv⟩ : Fin N) ∈ S) →
                (!(decide (l.varIdx < nm)) && l.pos) = false →
                evalLit (X ++ Y) l = true := by
              intro l hlS hntf
              unfold evalLit
              by_cases hlt : l.varIdx < nm
              · have hmem := hlS (2 * l.varIdx + if l.pos then 0 else 1) (by simp [hlt])
                  (by cases l.pos <;> simp <;> omega)
                have hfilt := (Finset.mem_filter.mp hmem).2.2
                cases hpol : l.pos
                · rw [hpol] at hfilt
                  simp only [Bool.false_eq_true, ↓reduceIte,
                    show (2 * l.varIdx + 1) % 2 = 1 by omega,
                    show (2 * l.varIdx + 1) / 2 = l.varIdx by omega] at hfilt
                  rcases hfilt with ⟨hbad, _⟩ | ⟨_, hF⟩
                  · omega
                  · rw [hF]; rfl
                · rw [hpol] at hfilt
                  simp only [↓reduceIte, Nat.add_zero,
                    show (2 * l.varIdx) % 2 = 0 by omega,
                    show (2 * l.varIdx) / 2 = l.varIdx by omega] at hfilt
                  rcases hfilt with ⟨_, hT⟩ | ⟨hbad, _⟩
                  · rw [hT]; rfl
                  · omega
              · have hgetF : (X ++ Y).getD l.varIdx false = false := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hXlen, hYlen]; omega)]; rfl
                rw [hgetF]
                cases hpol : l.pos
                · rfl
                · rw [hpol] at hntf; simp [hlt] at hntf
            have htfF :
                ((!(decide (cl.l₁.varIdx < nm)) && cl.l₁.pos) ||
                 (!(decide (cl.l₂.varIdx < nm)) && cl.l₂.pos) ||
                 (!(decide (cl.l₃.varIdx < nm)) && cl.l₃.pos)) = false :=
              Bool.eq_false_iff.mpr htf
            simp only [Bool.or_eq_false_iff] at htfF
            have h1T : evalLit (X ++ Y) cl.l₁ = true :=
              hlitSat cl.l₁ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr (List.mem_cons.mpr (Or.inl hv.symm)))) htfF.1.1
            have h2T : evalLit (X ++ Y) cl.l₂ = true :=
              hlitSat cl.l₂ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr
                  (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hv.symm)))))) htfF.1.2
            have h3T : evalLit (X ++ Y) cl.l₃ = true :=
              hlitSat cl.l₃ (fun v hv hvN => hposS ⟨v, hvN⟩
                ((mem_toFinAtoms_iff N _ _).mpr
                  (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hv.symm)))))))
                htfF.2
            simp [evalCube3, h1T, h2T, h3T] at hclF
      · exact (hwNotS (hposS w ((mem_toFinAtoms_iff N _ w).mpr (by simp [w])))).elim
    have hSeq := hst.2 S hSM hSmod
    rw [hSeq] at hwNotS
    exact hwNotS hwM

/-- **Corollary (Full Eiter–Gottlob 1995 Semantic Equivalence):**
`evalQBFk 2 φ = true` iff the full Eiter–Gottlob saturation program
`(qbf2ToDisjInst xLen φ true).toDisjProg` admits at least one disjunctive stable model. -/
theorem evalQBFk2_iff_exists_disjStableModel {xLen : ℕ} {φ : QBFkInst 2}
    (hnm : φ.blockLens 0 + φ.blockLens 1 ≤ xLen) (hc : φ.matrix.length ≤ xLen) :
    evalQBFk 2 φ = true ↔
      ∃ M : Finset (Fin (2 * xLen + 1)),
        IsDisjStableModel (qbf2ToDisjInst xLen φ true).toDisjProg M := by
  rw [evalQBFk2_iff_exists_posDisjStableModel_with_w hnm hc]
  exact exists_congr fun M => (qbf2ToDisjInst_full_iff_pos_with_w M).symm

/-- Helper `WordProg` emitting the inert rule `⟨[some w, none], [some w, none, none], [none]⟩`
(`negWidth = 1`). -/
def inertDisjNeg1RuleProg : WordProg :=
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  .append (.append (.append (.append (.append wSlot noneSlotProg) wSlot) noneSlotProg) noneSlotProg)
    noneSlotProg

/-- Helper `WordProg` emitting the positive-literal atom slot for literal `litOff ∈ {0, 1, 2}`
of cube `loopVar 0` in `QBFkInst 2` (with optional polarity flip for `φ.dual`). -/
def qbf2PosSlotProg (flipPol : Bool) (litOff : ℕ) : WordProg :=
  let nU := .fst (.fst (.fst .id)); let mU := .fst (.snd (.fst (.fst .id)))
  let nmU := .append nU mU; let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let varBits := .slice bW (.cons true litStart) wU
  let inRange := .bitAtBin nmU varBits
  let litStartS := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff))) (.cons true wU)
  let rawPolS := .bitAt bW litStartS
  let polS := if flipPol then .not rawPolS else rawPolS
  let varBitsS := .slice bW (.cons true litStartS) wU
  let padded := .flatMapFixed (.const 1) (.add .inputLen (.const 2))
    (.ite polS (.cons false varBitsS) (.cons true varBitsS))
  .ite inRange (.cons true padded) noneSlotProg

/-- Helper `BoolProg` testing whether literal `litOff ∈ {0, 1, 2}` of cube `loopVar 0` in
`QBFkInst 2` is trivially false (`varIdx ≥ n + m ∧ effPos = true`). -/
def qbf2TrivFalseLitProg (flipPol : Bool) (litOff : ℕ) : BoolProg :=
  let nU := .fst (.fst (.fst .id)); let mU := .fst (.snd (.fst (.fst .id)))
  let nmU := .append nU mU; let wU := .snd (.fst .id); let bW := .snd (.snd .id)
  let litStart := .mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))) (.cons true wU)
  let rawPol := .bitAt bW litStart
  let pol := if flipPol then .not rawPol else rawPol
  let varBits := .slice bW (.cons true litStart) wU
  .and (.not (.bitAtBin nmU varBits)) pol

/-- Concrete `WordProg` implementing the Eiter–Gottlob (1995) saturation reduction on `QBFkInst 2`:
parameterized by `withConstraint` (append `w ← ¬w` vs `w ← w`) and `flipPol` (identity vs `φ.dual`). -/
def qbf2ToDisjProg (withConstraint flipPol : Bool) : WordProg :=
  let nU := .fst (.fst (.fst .id)); let mU := .fst (.snd (.fst (.fst .id)))
  let nmU := .append nU mU; let cU := .fst (.snd .id)
  let nOut := .unaryExpr (.add (.mul (.const 2) .inputLen) (.const 1))
  let wOut := .unaryExpr (.add .inputLen (.const 2))
  let rOut := .unaryExpr (.add (.mul (.const 4) .inputLen) (.const 1))
  let hdr1 := WordProg.pair nOut wOut
  let hdr2 := WordProg.pair (.const [true, true])
    (WordProg.pair (.const [true, true, true]) (.const [true]))
  let hdr := WordProg.pair hdr1 hdr2
  let ruleWid : PolyNatExpr := .mul (.const 6) (.add .inputLen (.const 3))
  let varTripWid : PolyNatExpr := .mul (.const 18) (.add .inputLen (.const 3))
  let xSlot := someSlotProg (.mul (.const 2) (.loopVar 0))
  let nxSlot := someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1))
  let wSlot := someSlotProg (.mul (.const 2) .inputLen)
  let rChoice := .append (.append (.append (.append (.append xSlot nxSlot) noneSlotProg)
    noneSlotProg) noneSlotProg) noneSlotProg
  let rSat1 := .append (.append (.append (.append (.append xSlot noneSlotProg) wSlot)
    noneSlotProg) noneSlotProg) noneSlotProg
  let rSat2 := .append (.append (.append (.append (.append nxSlot noneSlotProg) wSlot)
    noneSlotProg) noneSlotProg) noneSlotProg
  let varBody := .flatMapFixed .inputLen varTripWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) nU)
      (.append (.append rChoice inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) nmU)
        (.append (.append rChoice rSat1) rSat2)
        (.append (.append inertDisjNeg1RuleProg inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)))
  let tfAny := .or (.or (qbf2TrivFalseLitProg flipPol 0) (qbf2TrivFalseLitProg flipPol 1))
    (qbf2TrivFalseLitProg flipPol 2)
  let cubeRule := .append (.append (.append (.append (.append wSlot noneSlotProg)
    (qbf2PosSlotProg flipPol 0)) (qbf2PosSlotProg flipPol 1)) (qbf2PosSlotProg flipPol 2))
    noneSlotProg
  let cubeBody := .flatMapFixed .inputLen ruleWid
    (.ite (ltLenProg (.unaryExpr (.loopVar 0)) cU)
      (.ite tfAny inertDisjNeg1RuleProg cubeRule) inertDisjNeg1RuleProg)
  let tailW :=
    if withConstraint then
      .append (.append (.append (.append (.append wSlot noneSlotProg) noneSlotProg)
        noneSlotProg) noneSlotProg) wSlot
    else inertDisjNeg1RuleProg
  let bodyPair := WordProg.pair rOut (.append (.append varBody cubeBody) tailW)
  .ite (validQBFkHeaderProg 2 .id) (WordProg.pair hdr bodyPair) (.const (encodeDisjProg unsatNormInst))

/-- Helper: `inertDisjNeg1RuleProg` evaluates to the encoded inert `negWidth = 1` rule. -/
private theorem evalW_inertDisjNeg1RuleProg_eg (x : Word) (env : List ℕ) :
    evalW inertDisjNeg1RuleProg x env =
      encodeRawRule (x.length + 2) ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩ := by
  simp only [inertDisjNeg1RuleProg, encodeRawRule, evalW, evalW_someSlotProg_eg, evalW_noneSlotProg_eg,
    PolyNatExpr.eval, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_assoc]

/-- Helper aligning the variable-choice and saturation block of `qbf2ToDisjProg`. -/
private theorem evalW_qbf2_varBody {x bW : Word} {φ : QBFkInst 2}
    (hxForm : x = pairWord
      (pairWord (pairWord (List.replicate (φ.blockLens 0) true)
        (pairWord (List.replicate (φ.blockLens 1) true) [])) (List.replicate φ.litWidth true))
      (pairWord (List.replicate φ.matrix.length true) bW)) :
    evalW (.flatMapFixed .inputLen (.mul (.const 18) (.add .inputLen (.const 3)))
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
        (.append (.append
          (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
            (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
            noneSlotProg) noneSlotProg) noneSlotProg)
          inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)
        (.ite (ltLenProg (.unaryExpr (.loopVar 0))
            (.append (.fst (.fst (.fst .id))) (.fst (.snd (.fst (.fst .id))))))
          (.append (.append
            (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
              (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
              noneSlotProg) noneSlotProg) noneSlotProg)
            (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
              noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg)
              noneSlotProg) noneSlotProg))
            (.append (.append (.append (.append (.append (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
              noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg)
              noneSlotProg) noneSlotProg))
          (.append (.append inertDisjNeg1RuleProg inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)))) x [] =
    ((List.range x.length).flatMap fun i =>
      if i < φ.blockLens 0 then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩]
      else if i < φ.blockLens 0 + φ.blockLens 1 then
        [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
         ⟨[some (2 * i), none], [some (2 * x.length), none, none], [none]⟩,
         ⟨[some (2 * i + 1), none], [some (2 * x.length), none, none], [none]⟩]
      else
        [⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
         ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩]).flatMap
      (encodeRawRule (x.length + 2)) := by
  set n := φ.blockLens 0; set nm := φ.blockLens 0 + φ.blockLens 1
  have hnoneEq := evalW_noneSlotProg_eg x
  have hsomeEq := evalW_someSlotProg_eg x
  have hinertEq := evalW_inertDisjNeg1RuleProg_eg x
  rw [List.flatMap_assoc]
  simp only [evalW, PolyNatExpr.eval]
  refine List.flatMap_congr fun i _ => ?_
  have hcond1 : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id)))) x [i] =
      decide (i + 1 ≤ n) := by
    simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
      hxForm, fstWord_pairWord, List.length_cons, List.length_replicate, n]
  have hcond2 : evalB (ltLenProg (.unaryExpr (.loopVar 0))
      (.append (.fst (.fst (.fst .id))) (.fst (.snd (.fst (.fst .id)))))) x [i] =
      decide (i + 1 ≤ nm) := by
    simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
      hxForm, fstWord_pairWord, sndWord_pairWord, List.length_cons, List.length_append,
      List.length_replicate, nm, n]
  rw [hcond1]
  by_cases hin : i < n
  · have hdecT : decide (i + 1 ≤ n) = true := decide_eq_true (by omega)
    simp only [hdecT, hin, ↓reduceIte, hsomeEq, hnoneEq, hinertEq, PolyNatExpr.eval,
      List.getD_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [fixWidth_eq_of_length (by
      simp only [List.length_append, encodeSlot_length, encodeRawRule_length,
        List.length_cons, List.length_nil]; ring)]
    simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  · have hdecF : decide (i + 1 ≤ n) = false := decide_eq_false (by omega)
    simp only [hdecF, hin, Bool.false_eq_true, ↓reduceIte]
    rw [hcond2]
    by_cases him : i < nm
    · have hdec2T : decide (i + 1 ≤ nm) = true := decide_eq_true (by omega)
      simp only [hdec2T, him, ↓reduceIte, hsomeEq, hnoneEq, PolyNatExpr.eval, List.getD_cons_zero]
      rw [fixWidth_eq_of_length (by simp only [List.length_append, encodeSlot_length]; ring)]
      simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
    · have hdec2F : decide (i + 1 ≤ nm) = false := decide_eq_false (by omega)
      simp only [hdec2F, him, Bool.false_eq_true, ↓reduceIte, hinertEq,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [fixWidth_eq_of_length (by
        simp only [List.length_append, encodeRawRule_length, List.length_cons, List.length_nil]
        ring), List.append_assoc]

/-- Helper aligning the 3-DNF cube block of `qbf2ToDisjProg` (with optional polarity flip `flipPol`). -/
private theorem evalW_qbf2_cubeBody (flipPol : Bool) {x bW : Word} {φ : QBFkInst 2}
    (hxForm : x = pairWord
      (pairWord (pairWord (List.replicate (φ.blockLens 0) true)
        (pairWord (List.replicate (φ.blockLens 1) true) [])) (List.replicate φ.litWidth true))
      (pairWord (List.replicate φ.matrix.length true) bW))
    (hbodyEq : bW.length = φ.matrix.length * (3 * (φ.litWidth + 1)))
    (hmatEq : φ.matrix = decodeMatrix φ.litWidth φ.matrix.length bW)
    (hWle : φ.litWidth + 1 ≤ x.length + 2) :
    let ψ := if flipPol then φ.dual else φ
    evalW (.flatMapFixed .inputLen (.mul (.const 6) (.add .inputLen (.const 3)))
      (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
        (.ite (.or (.or (qbf2TrivFalseLitProg flipPol 0) (qbf2TrivFalseLitProg flipPol 1))
          (qbf2TrivFalseLitProg flipPol 2))
          inertDisjNeg1RuleProg
          (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
            noneSlotProg) (qbf2PosSlotProg flipPol 0)) (qbf2PosSlotProg flipPol 1))
            (qbf2PosSlotProg flipPol 2)) noneSlotProg))
        inertDisjNeg1RuleProg)) x [] =
    ((List.range x.length).map fun c =>
      match ψ.matrix[c]? with
      | none => ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩
      | some cl =>
        if (!(decide (cl.l₁.varIdx < ψ.blockLens 0 + ψ.blockLens 1)) && cl.l₁.pos) ||
           (!(decide (cl.l₂.varIdx < ψ.blockLens 0 + ψ.blockLens 1)) && cl.l₂.pos) ||
           (!(decide (cl.l₃.varIdx < ψ.blockLens 0 + ψ.blockLens 1)) && cl.l₃.pos) then
          ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩
        else
          ⟨[some (2 * x.length), none],
           [if cl.l₁.varIdx < ψ.blockLens 0 + ψ.blockLens 1 then
              some (2 * cl.l₁.varIdx + if cl.l₁.pos then 0 else 1) else none,
            if cl.l₂.varIdx < ψ.blockLens 0 + ψ.blockLens 1 then
              some (2 * cl.l₂.varIdx + if cl.l₂.pos then 0 else 1) else none,
            if cl.l₃.varIdx < ψ.blockLens 0 + ψ.blockLens 1 then
              some (2 * cl.l₃.varIdx + if cl.l₃.pos then 0 else 1) else none],
           [none]⟩).flatMap (encodeRawRule (x.length + 2)) := by
  dsimp only
  set ψ := if flipPol then φ.dual else φ
  set nm := φ.blockLens 0 + φ.blockLens 1
  set W := φ.litWidth; set C := φ.matrix.length
  have hψBlk : ψ.blockLens 0 + ψ.blockLens 1 = nm := by cases flipPol <;> rfl
  have hψLen : ψ.matrix.length = C := by cases flipPol <;> simp [ψ, QBFkInst.dual, C]
  have hnoneEq := evalW_noneSlotProg_eg x
  have hsomeEq := evalW_someSlotProg_eg x
  have hinertEq := evalW_inertDisjNeg1RuleProg_eg x
  have hrepApp : List.replicate (φ.blockLens 0) true ++ List.replicate (φ.blockLens 1) true =
      List.replicate nm true := by rw [← List.replicate_add]
  rw [List.flatMap_map]
  simp only [evalW, PolyNatExpr.eval]
  refine List.flatMap_congr fun c _ => ?_
  have hcondC : evalB (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id))) x [c] =
      decide (c + 1 ≤ C) := by
    simp only [ltLenProg, evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero,
      hxForm, fstWord_pairWord, sndWord_pairWord, List.length_cons, List.length_replicate, C]
  rw [hcondC]
  by_cases hcLt : c < C
  · have hdecT : decide (c + 1 ≤ C) = true := decide_eq_true (by omega)
    have hcLtψ : c < ψ.matrix.length := by omega
    have hget : ψ.matrix[c]? = some (ψ.matrix[c]'hcLtψ) := List.getElem?_eq_getElem hcLtψ
    have hclDec := decodeMatrix_clause_getElem W C bW c hbodyEq hcLt
    have hclEq : (decodeMatrix W C bW).getD c (mkUnit3 ⟨0, false⟩) = φ.matrix[c]'hcLt := by
      rw [← hmatEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcLt, Option.getD_some]
    rw [hclEq] at hclDec
    have hlitHelper : ∀ (litOff : ℕ) (l : Literal),
        l.pos = bW.getD ((3 * c + litOff) * (W + 1)) false →
        l.varIdx = bitsToNat ((bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W) →
        ((bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W).length = W →
        let l' : Literal := if flipPol then l.neg else l
        evalB (qbf2TrivFalseLitProg flipPol litOff) x [c] = (!(decide (l'.varIdx < nm)) && l'.pos) ∧
        evalW (qbf2PosSlotProg flipPol litOff) x [c] =
          encodeSlot (x.length + 2)
            (if l'.varIdx < nm then some (2 * l'.varIdx + if l'.pos then 0 else 1) else none) := by
      intro litOff l hposE hvarE hlenE
      dsimp only
      set l' : Literal := if flipPol then l.neg else l
      have hl'Var : l'.varIdx = l.varIdx := by cases flipPol <;> rfl
      have hl'Pos : l'.pos = if flipPol then !l.pos else l.pos := by cases flipPol <;> rfl
      constructor
      · unfold qbf2TrivFalseLitProg
        cases flipPol
        · simp only [Bool.false_eq_true, ↓reduceIte, evalB, evalB_bitAt, evalW, evalW_cons,
            PolyNatExpr.eval, List.getD_cons_zero, hxForm, fstWord_pairWord, sndWord_pairWord,
            List.length_cons, List.length_replicate, hrepApp, getD_replicate_true, ← hposE,
            ← hvarE, hl'Var, hl'Pos]
        · simp only [↓reduceIte, evalB, evalB_bitAt, evalW, evalW_cons,
            PolyNatExpr.eval, List.getD_cons_zero, hxForm, fstWord_pairWord, sndWord_pairWord,
            List.length_cons, List.length_replicate, hrepApp, getD_replicate_true, ← hposE,
            ← hvarE, hl'Var, hl'Pos]
      · have hcondIn :
            evalB (.bitAtBin (.append (.fst (.fst (.fst .id))) (.fst (.snd (.fst (.fst .id)))))
              (.slice (.snd (.snd .id))
                (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff)))
                  (.cons true (.snd (.fst .id)))))
                (.snd (.fst .id)))) x [c] = decide (l'.varIdx < nm) := by
          simp only [evalB, evalW, evalW_cons, PolyNatExpr.eval, List.getD_cons_zero, hxForm,
            fstWord_pairWord, sndWord_pairWord, List.length_replicate, List.length_cons,
            hrepApp, getD_replicate_true, ← hvarE, hl'Var]
        let rawPolW : BoolProg := .bitAt (.snd (.snd .id))
          (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
            (.cons true (.snd (.fst .id))))
        let polW : BoolProg := if flipPol then .not rawPolW else rawPolW
        let vbW : WordProg := .slice (.snd (.snd .id))
          (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 1)) (.const litOff)))
            (.cons true (.snd (.fst .id))))) (.snd (.fst .id))
        have hbodyS : evalW (.ite polW (.cons false vbW) (.cons true vbW)) x [0, c] =
            (!l'.pos) :: (bW.drop ((3 * c + litOff) * (W + 1) + 1)).take W := by
          have hpolEval : evalB polW x [0, c] = l'.pos := by
            dsimp only [polW, rawPolW]
            cases flipPol
            · simp only [Bool.false_eq_true, ↓reduceIte, evalB_bitAt, evalW, evalW_cons,
                PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, hxForm,
                fstWord_pairWord, sndWord_pairWord, List.length_replicate, List.length_cons,
                ← hposE, hl'Pos]
            · simp only [↓reduceIte, evalB, evalB_bitAt, evalW, evalW_cons, PolyNatExpr.eval,
                List.getD_cons_zero, List.getD_cons_succ, hxForm, fstWord_pairWord,
                sndWord_pairWord, List.length_replicate, List.length_cons, ← hposE, hl'Pos]
          have hiteS : evalW (.ite polW (.cons false vbW) (.cons true vbW)) x [0, c] =
              if evalB polW x [0, c] = true then evalW (.cons false vbW) x [0, c]
              else evalW (.cons true vbW) x [0, c] := rfl
          rw [hiteS, hpolEval]
          simp only [evalW, evalW_cons, vbW, PolyNatExpr.eval, List.getD_cons_zero,
            List.getD_cons_succ, hxForm, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, List.length_cons]
          cases l'.pos <;> rfl
        have hstep : evalW (qbf2PosSlotProg flipPol litOff) x [c] =
            if evalB (.bitAtBin (.append (.fst (.fst (.fst .id))) (.fst (.snd (.fst (.fst .id)))))
                (.slice (.snd (.snd .id))
                  (.cons true (.mulUnary (.unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff)))
                    (.cons true (.snd (.fst .id)))))
                  (.snd (.fst .id)))) x [c] = true then
              true :: fixWidth (x.length + 2) (evalW (.ite polW (.cons false vbW) (.cons true vbW)) x [0, c])
            else evalW noneSlotProg x [c] := by
          unfold qbf2PosSlotProg
          simp only [evalW_cons, evalW, PolyNatExpr.eval, List.range_one, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, polW, rawPolW, vbW]
        rw [hstep, hcondIn]
        by_cases hlt : l'.varIdx < nm
        · simp only [hlt, decide_true, ↓reduceIte, encodeSlot]
          rw [hbodyS, ← natToBits_two_mul_add_eq_fixWidth hlenE hWle, ← hvarE, ← hl'Var]
          cases l'.pos <;> rfl
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnoneEq]
    have h0eq : (3 * c + 0) * (W + 1) = c * (3 * (W + 1)) := by ring
    have h1eq : (3 * c + 1) * (W + 1) = c * (3 * (W + 1)) + (W + 1) := by ring
    have h2eq : (3 * c + 2) * (W + 1) = c * (3 * (W + 1)) + 2 * (W + 1) := by ring
    have h0 := hlitHelper 0 (φ.matrix[c]'hcLt).l₁ (by rw [h0eq]; exact hclDec.1.1)
      (by rw [h0eq]; exact hclDec.1.2.1) (by rw [h0eq]; exact hclDec.1.2.2)
    have h1 := hlitHelper 1 (φ.matrix[c]'hcLt).l₂ (by rw [h1eq]; exact hclDec.2.1.1)
      (by rw [h1eq]; exact hclDec.2.1.2.1) (by rw [h1eq]; exact hclDec.2.1.2.2)
    have h2 := hlitHelper 2 (φ.matrix[c]'hcLt).l₃ (by rw [h2eq]; exact hclDec.2.2.1)
      (by rw [h2eq]; exact hclDec.2.2.2.1) (by rw [h2eq]; exact hclDec.2.2.2.2)
    have hψLits : (ψ.matrix[c]'hcLtψ).l₁ = (if flipPol then (φ.matrix[c]'hcLt).l₁.neg else (φ.matrix[c]'hcLt).l₁) ∧
        (ψ.matrix[c]'hcLtψ).l₂ = (if flipPol then (φ.matrix[c]'hcLt).l₂.neg else (φ.matrix[c]'hcLt).l₂) ∧
        (ψ.matrix[c]'hcLtψ).l₃ = (if flipPol then (φ.matrix[c]'hcLt).l₃.neg else (φ.matrix[c]'hcLt).l₃) := by
      cases flipPol <;> simp [ψ, QBFkInst.dual, Clause3.neg]
    rw [hdecT, hget]; simp only [↓reduceIte, evalB_or, h0.1, h1.1, h2.1, hψBlk,
      hψLits.1, hψLits.2.1, hψLits.2.2]
    by_cases htf :
        ((!(decide ((if flipPol then (φ.matrix[c]'hcLt).l₁.neg else (φ.matrix[c]'hcLt).l₁).varIdx < nm)) &&
            (if flipPol then (φ.matrix[c]'hcLt).l₁.neg else (φ.matrix[c]'hcLt).l₁).pos) ||
         (!(decide ((if flipPol then (φ.matrix[c]'hcLt).l₂.neg else (φ.matrix[c]'hcLt).l₂).varIdx < nm)) &&
            (if flipPol then (φ.matrix[c]'hcLt).l₂.neg else (φ.matrix[c]'hcLt).l₂).pos) ||
         (!(decide ((if flipPol then (φ.matrix[c]'hcLt).l₃.neg else (φ.matrix[c]'hcLt).l₃).varIdx < nm)) &&
            (if flipPol then (φ.matrix[c]'hcLt).l₃.neg else (φ.matrix[c]'hcLt).l₃).pos)) = true
    · simp only [htf, ↓reduceIte, hinertEq]
      exact fixWidth_eq_of_length (by
        simp only [encodeRawRule_length, List.length_cons, List.length_nil])
    · simp only [htf, Bool.false_eq_true, ↓reduceIte, hsomeEq, hnoneEq, h0.2, h1.2, h2.2,
        PolyNatExpr.eval]
      rw [fixWidth_eq_of_length (by simp only [List.length_append, encodeSlot_length]; ring)]
      simp only [encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
  · have hdecF : decide (c + 1 ≤ C) = false := decide_eq_false (by omega)
    have hnone : ψ.matrix[c]? = none := List.getElem?_eq_none (by omega)
    rw [hdecF, hnone]; simp only [Bool.false_eq_true, ↓reduceIte, hinertEq]
    exact fixWidth_eq_of_length (by
      simp only [encodeRawRule_length, List.length_cons, List.length_nil])

/-- Helper: `validQBFkHeaderProg 2 .id` evaluates to `true` whenever `decodeQBFk 2 x = some φ`. -/
private theorem validQBFk2Header_true_of_some {x : Word} {φ : QBFkInst 2}
    (hdec : decodeQBFk 2 x = some φ) :
    evalB (validQBFkHeaderProg 2 .id) x [] = true := by
  obtain ⟨_, hxForm, hbodyEq, _⟩ := (decodeQBFk2_eq_some_iff x φ).mp hdec
  have hrep : ∀ k : ℕ, (List.replicate k true).all (· == true) = true := fun k => by simp
  unfold validQBFkHeaderProg validBlocksProg
  simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, evalW_cons, hxForm,
    fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, hrep,
    List.length_replicate, List.length_cons, List.length_nil, hbodyEq, Nat.le_refl,
    decide_true, Bool.and_self]

/-- Syntactic codec alignment for `qbf2ToDisjProg`: on any valid `QBFkInst 2` word `x`, emits
verbatim `encodeDisjProg (qbf2ToDisjInst x.length (if flipPol then φ.dual else φ) withConstraint)`. -/
theorem evalW_qbf2ToDisjProg_of_some (withConstraint flipPol : Bool) {x : Word} {φ : QBFkInst 2}
    (hdec : decodeQBFk 2 x = some φ) :
    evalW (qbf2ToDisjProg withConstraint flipPol) x [] =
      encodeDisjProg (qbf2ToDisjInst x.length (if flipPol then φ.dual else φ) withConstraint) := by
  obtain ⟨bW, hxForm, hbodyEq, hmatEq⟩ := (decodeQBFk2_eq_some_iff x φ).mp hdec
  set ψ := if flipPol then φ.dual else φ
  have hxLen : x.length ≥ φ.blockLens 0 + φ.blockLens 1 + φ.litWidth + φ.matrix.length := by
    rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
  have hWle : φ.litWidth + 1 ≤ x.length + 2 := by omega
  have hvalid : evalB (validQBFkHeaderProg 2 .id) x [] = true := validQBFk2Header_true_of_some hdec
  have hvarEq := evalW_qbf2_varBody hxForm
  have hcubeEq := evalW_qbf2_cubeBody flipPol hxForm hbodyEq hmatEq hWle
  have hψBlk0 : (if flipPol then φ.dual else φ).blockLens 0 = φ.blockLens 0 := by cases flipPol <;> rfl
  have hψBlk1 : (if flipPol then φ.dual else φ).blockLens 1 = φ.blockLens 1 := by cases flipPol <;> rfl
  have htailEq :
      evalW (if withConstraint then
          .append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
            noneSlotProg) noneSlotProg) noneSlotProg) noneSlotProg)
            (someSlotProg (.mul (.const 2) .inputLen))
        else inertDisjNeg1RuleProg) x [] =
      ([if withConstraint then
          (⟨[some (2 * x.length), none], [none, none, none], [some (2 * x.length)]⟩ : RawDisjRule)
        else ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩]).flatMap
        (encodeRawRule (x.length + 2)) := by
    cases withConstraint
    · simp only [Bool.false_eq_true, ↓reduceIte, evalW_inertDisjNeg1RuleProg_eg,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · simp only [↓reduceIte, evalW, evalW_someSlotProg_eg, evalW_noneSlotProg_eg, PolyNatExpr.eval,
        encodeRawRule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.append_assoc]
  have hrulesLen : (qbf2ToDisjInst x.length ψ withConstraint).rules.length = 4 * x.length + 1 := by
    dsimp only [qbf2ToDisjInst]
    rw [List.length_append, List.length_append, List.length_flatMap, List.length_map,
      List.length_range, List.length_singleton]
    have hmap : ((List.range x.length).map fun i =>
        (if i < ψ.blockLens 0 then
          ([⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
            ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
            ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩] : List RawDisjRule)
        else if i < ψ.blockLens 0 + ψ.blockLens 1 then
          [⟨[some (2 * i), some (2 * i + 1)], [none, none, none], [none]⟩,
           ⟨[some (2 * i), none], [some (2 * x.length), none, none], [none]⟩,
           ⟨[some (2 * i + 1), none], [some (2 * x.length), none, none], [none]⟩]
        else
          [⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
           ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩,
           ⟨[some (2 * x.length), none], [some (2 * x.length), none, none], [none]⟩]).length) =
        List.replicate x.length 3 := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        split_ifs <;> rfl
    rw [hmap]
    have hsum : ∀ k : ℕ, (List.replicate k 3).sum = 3 * k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]; omega
    rw [hsum]; omega
  have hite : ∀ c a b, evalW (.ite c a b) x [] =
      if evalB c x [] = true then evalW a x [] else evalW b x [] := fun _ _ _ => rfl
  have happ : ∀ a b, evalW (.append a b) x [] = evalW a x [] ++ evalW b x [] := fun _ _ => rfl
  have hun : ∀ e, evalW (.unaryExpr e) x [] = List.replicate (e.eval x.length []) true := fun _ => rfl
  have hcon : ∀ w, evalW (.const w) x [] = w := fun _ => rfl
  have houter : evalW (qbf2ToDisjProg withConstraint flipPol) x [] =
      pairWord
        (pairWord (pairWord (List.replicate (2 * x.length + 1) true) (List.replicate (x.length + 2) true))
          (pairWord [true, true] (pairWord [true, true, true] [true])))
        (pairWord (List.replicate (4 * x.length + 1) true)
          ((evalW (.flatMapFixed .inputLen (.mul (.const 18) (.add .inputLen (.const 3)))
            (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.fst (.fst .id))))
              (.append (.append
                (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                  (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
                  noneSlotProg) noneSlotProg) noneSlotProg)
                inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)
              (.ite (ltLenProg (.unaryExpr (.loopVar 0))
                  (.append (.fst (.fst (.fst .id))) (.fst (.snd (.fst (.fst .id))))))
                (.append (.append
                  (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                    (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))) noneSlotProg)
                    noneSlotProg) noneSlotProg) noneSlotProg)
                  (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) (.loopVar 0)))
                    noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg)
                    noneSlotProg) noneSlotProg))
                  (.append (.append (.append (.append (.append
                    (someSlotProg (.add (.mul (.const 2) (.loopVar 0)) (.const 1)))
                    noneSlotProg) (someSlotProg (.mul (.const 2) .inputLen))) noneSlotProg)
                    noneSlotProg) noneSlotProg))
                (.append (.append inertDisjNeg1RuleProg inertDisjNeg1RuleProg) inertDisjNeg1RuleProg)))) x [] ++
            evalW (.flatMapFixed .inputLen (.mul (.const 6) (.add .inputLen (.const 3)))
              (.ite (ltLenProg (.unaryExpr (.loopVar 0)) (.fst (.snd .id)))
                (.ite (.or (.or (qbf2TrivFalseLitProg flipPol 0) (qbf2TrivFalseLitProg flipPol 1))
                  (qbf2TrivFalseLitProg flipPol 2))
                  inertDisjNeg1RuleProg
                  (.append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
                    noneSlotProg) (qbf2PosSlotProg flipPol 0)) (qbf2PosSlotProg flipPol 1))
                    (qbf2PosSlotProg flipPol 2)) noneSlotProg))
                inertDisjNeg1RuleProg)) x []) ++
            evalW (if withConstraint then
                .append (.append (.append (.append (.append (someSlotProg (.mul (.const 2) .inputLen))
                  noneSlotProg) noneSlotProg) noneSlotProg) noneSlotProg)
                  (someSlotProg (.mul (.const 2) .inputLen))
              else inertDisjNeg1RuleProg) x [])) := by
    unfold qbf2ToDisjProg
    rw [hite, hvalid]
    simp only [↓reduceIte, evalW_pair, happ, hun, hcon, PolyNatExpr.eval]
  rw [houter, hvarEq, hcubeEq, htailEq]
  unfold encodeDisjProg
  rw [hrulesLen]
  dsimp only [qbf2ToDisjInst, ψ]
  simp only [List.flatMap_append, hψBlk0, hψBlk1]
  rfl

/-- Helper: `validQBFkHeaderProg 2 .id` evaluates to `false` whenever `decodeQBFk 2 x = none`. -/
private theorem validQBFk2Header_false_of_none {x : Word} (hdec : decodeQBFk 2 x = none) :
    evalB (validQBFkHeaderProg 2 .id) x [] = false := by
  rw [Bool.eq_false_iff]; intro htrue
  unfold validQBFkHeaderProg at htrue
  simp only [evalB, evalB_allTrueProg_eq, evalW, evalW_cons, Bool.and_eq_true,
    List.length_replicate, List.length_cons, List.length_nil, decide_eq_true_eq] at htrue
  obtain ⟨⟨⟨⟨⟨⟨huP, hu1P⟩, hu2P⟩, hwAll⟩, hcAll⟩, hle1, hle2⟩, hblk⟩ := htrue
  obtain ⟨⟨hdr, bp⟩, hu⟩ := Option.isSome_iff_exists.mp huP
  simp only [fstWord, sndWord, hu] at hu1P hu2P hwAll hcAll hle1 hle2 hblk
  obtain ⟨⟨bW0, wU⟩, hu1⟩ := Option.isSome_iff_exists.mp hu1P
  obtain ⟨⟨cU, bW⟩, hu2⟩ := Option.isSome_iff_exists.mp hu2P
  simp only [hu1, hu2] at hwAll hcAll hle1 hle2 hblk
  simp only [validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, fstWord, sndWord, hu, hu1,
    Bool.and_eq_true, decide_eq_true_eq] at hblk
  obtain ⟨⟨hu3P, hnAll⟩, ⟨hu4P, hmAll⟩, hrestNil⟩ := hblk
  obtain ⟨⟨nU, rest1⟩, hu3⟩ := Option.isSome_iff_exists.mp hu3P
  simp only [hu3] at hnAll hu4P hmAll hrestNil
  obtain ⟨⟨mU, rest2⟩, hu4⟩ := Option.isSome_iff_exists.mp hu4P
  simp only [hu4] at hmAll hrestNil; subst hrestNil
  have hlenEq : bW.length = cU.length * (3 * (wU.length + 1)) := by
    have h3 : (0 + 1 + 1 + 1) = 3 := rfl
    rw [h3] at hle1 hle2; exact Nat.le_antisymm hle1 hle2
  unfold decodeQBFk at hdec
  simp only [hu, hu1, hu2, hwAll, hcAll, decide_eq_true hlenEq, Bool.and_self, ↓reduceIte,
    decodeBlockLens, hu3, hnAll, hu4, hmAll] at hdec
  cases hdec

/-- **Eiter–Gottlob (1995) `Σ₂ᴾ`-Hardness (`qbf2_reduces_to_disjStableExist`):**
`QBF_2` (`∃ X ∀ Y, 3-DNF(X, Y)`) polynomial-time many-one reduces to `DisjStableExistLang`. -/
theorem qbf2_reduces_to_disjStableExist :
    PolyTimeReducible (QBFkLang 2) DisjStableExistLang := by
  refine ⟨⟨qbf2ToDisjProg true false⟩, fun x => ?_⟩
  simp only [PolyTimeTransducer.run]
  have hunsatDisj : DisjStableExistLang (encodeDisjProg unsatNormInst) = false := by
    rw [Bool.eq_false_iff]; intro htr
    obtain ⟨inst, hdec, M, hst⟩ := (disjStableExistLang_iff _).mp htr
    rw [decodeDisjProg_encodeDisjProg unsatNormInst_spec.1, Option.some.injEq] at hdec
    subst hdec
    have hnormSt := (DisjProgInst.normal_to_hcf_stable unsatNormInst_spec.1
      unsatNormInst_spec.2.1).2.2 M |>.mp hst
    have htrue : NormalStableExistLang (encodeDisjProg unsatNormInst) = true :=
      (normalStableExistLang_iff _).mpr
        ⟨unsatNormInst, decodeDisjProg_encodeDisjProg unsatNormInst_spec.1,
          unsatNormInst_spec.2.1, M, hnormSt⟩
    rw [unsatNormInst_spec.2.2] at htrue; cases htrue
  cases hdec : decodeQBFk 2 x with
  | none =>
    have hev : evalW (qbf2ToDisjProg true false) x [] = encodeDisjProg unsatNormInst := by
      unfold qbf2ToDisjProg; simp [evalW, validQBFk2Header_false_of_none hdec]
    rw [hev, hunsatDisj]; simp [QBFkLang, hdec]
  | some φ =>
    rw [evalW_qbf2ToDisjProg_of_some true false hdec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk2_eq_some_iff x φ).mp hdec
    have hbounds : φ.blockLens 0 + φ.blockLens 1 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
      rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
    have hwf := (qbf2ToDisjInst_wf_props true hbounds.1).1
    rw [Bool.eq_iff_iff, disjStableExistLang_iff]
    simp only [QBFkLang, hdec, decodeDisjProg_encodeDisjProg hwf, Option.some.injEq]
    constructor
    · intro hsat
      exact ⟨qbf2ToDisjInst x.length φ true, rfl,
        (evalQBFk2_iff_exists_disjStableModel hbounds.1 hbounds.2).mp hsat⟩
    · rintro ⟨_, rfl, hexM⟩
      exact (evalQBFk2_iff_exists_disjStableModel hbounds.1 hbounds.2).mpr hexM

/-- **Flagship Theorem 5 (Eiter–Gottlob 1995, *Ann. Math. Artif. Intell.* **15**(3–4):289–323):**
Propositional disjunctive stable-model existence `DisjStableExistLang` is `≤_m^p`-complete for
`Σ₂ᴾ` (`InQuantSigma 2`), anchored on live
`PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k 2`. -/
theorem eg95_disj_stable_exist_sigma2_complete :
    InQuantSigma 2 DisjStableExistLang ∧
    ∀ L : Lang, InQuantSigma 2 L → PolyTimeReducible L DisjStableExistLang :=
  ⟨disjStableExist_in_sigma2, fun _ hL =>
    polyTimeReducible_trans ((wrathall76_qbfk_complete_for_all_k 2 (by decide)).1.2 _ hL)
      qbf2_reduces_to_disjStableExist⟩

/-! ## Section 4: Brave (`Σ₂ᴾ`) and Cautious Negation (`Π₂ᴾ`) Reasoning (EG '93 / EG '95) -/

/-- Executable decision language `DisjBraveReasonLang` (brave/credulous reasoning `P ⊨_b q`):
accepts `pairWord w (1^q)` iff `w` decodes to a well-formed disjunctive program `inst`,
`q < inst.numAtoms`, and `inst.toDisjProg` admits a disjunctive stable model containing `q`. -/
def DisjBraveReasonLang : Lang := fun x =>
  match unpairWord x with
  | none => false
  | some (w, qU) =>
    if qU.all (· == true) then
      match decodeDisjProg w with
      | none => false
      | some inst => if hq : qU.length < inst.numAtoms then
          (wordsOfLen inst.numAtoms).any fun mw =>
            decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms mw) ∧
              (⟨qU.length, hq⟩ : Fin inst.numAtoms) ∈ wordToFinset inst.numAtoms mw) else false
    else false

/-- Semantic characterization of `DisjBraveReasonLang`. -/
theorem disjBraveReasonLang_iff (x : Word) :
    DisjBraveReasonLang x = true ↔
      ∃ (w qU : Word) (inst : DisjProgInst) (hq : qU.length < inst.numAtoms),
        x = pairWord w qU ∧ qU.all (· == true) = true ∧ decodeDisjProg w = some inst ∧
        ∃ M : Finset (Fin inst.numAtoms),
          IsDisjStableModel inst.toDisjProg M ∧ (⟨qU.length, hq⟩ : Fin inst.numAtoms) ∈ M := by
  unfold DisjBraveReasonLang
  cases hu : unpairWord x with
  | none => simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, _, rfl, _⟩; simp at hu
  | some p =>
    rcases p with ⟨w, qU⟩; have hxEq := unpairWord_sound hu
    cases hqAll : qU.all (· == true) with
    | false =>
      simp only [hqAll, Bool.false_eq_true, ↓reduceIte, false_iff]; rintro ⟨_, _, _, _, hx', hqAll', _⟩
      rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩; rw [hqAll] at hqAll'; cases hqAll'
    | true =>
      simp only [hqAll, ↓reduceIte]
      cases hdec : decodeDisjProg w with
      | none =>
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, _, hx', _, hdec', _⟩
        rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩; rw [hdec] at hdec'; cases hdec'
      | some inst =>
        by_cases hq : qU.length < inst.numAtoms
        · simp only [hq, ↓reduceDIte, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
          refine ⟨fun ⟨mw, _, hst, hmem⟩ =>
              ⟨w, qU, inst, hq, hxEq, hqAll, hdec, wordToFinset inst.numAtoms mw, hst, hmem⟩, ?_⟩
          rintro ⟨_, _, _, _, hx', _, hdec', M, hst, hmem⟩
          rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩
          rw [hdec, Option.some.injEq] at hdec'; subst hdec'
          exact ⟨finsetToWord inst.numAtoms M, finsetToWord_length _ _, by simpa using hst, by simpa using hmem⟩
        · simp only [hq, ↓reduceDIte, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, hq', hx', _, hdec', _⟩
          rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩
          rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hq hq'

/-- **Eiter–Gottlob (1995) `Σ₂ᴾ` Membership for Brave Reasoning (`disjBraveReason_in_sigma2`):**
`DisjBraveReasonLang ∈ Σ₂ᴾ` (`InQuantSigma 2`), intersecting `DisjStableCheckLang ∈ Π₁ᴾ`
with the polynomial-time query-membership predicate `M_w[q] = true`. -/
theorem disjBraveReason_in_sigma2 : InQuantSigma 2 DisjBraveReasonLang := by
  let R_chk : Lang := fun z => DisjStableCheckLang (pairWord (fstWord (fstWord z)) (sndWord z))
  let R_bit : Lang := fun z =>
    (unpairWord (fstWord z)).isSome && (sndWord (fstWord z)).all (· == true) &&
      (sndWord z).getD (sndWord (fstWord z)).length false
  have hchkPi : InQuantPi 1 R_chk :=
    inQuantPi_of_reducible
      ⟨⟨.pair (.fst (.fst .id)) (.snd .id)⟩, fun z => by simp [R_chk, PolyTimeTransducer.run, evalW]⟩
      disjStableCheck_in_pi1
  have hbitP : InP R_bit :=
    ⟨⟨.and (.and (.isPair (.fst .id)) (allTrueProg (.snd (.fst .id))))
        (.bitAt (.snd .id) (.snd (.fst .id)))⟩,
     fun z => by simp [R_bit, PolyTimeMachine.run, evalB, evalB_allTrueProg_eq, evalB_bitAt, evalW]⟩
  rw [inQuantSigma_succ_iff]
  refine ⟨⟨1, 1⟩, andLang R_chk R_bit,
    inQuantPi_and hchkPi (inP_subset_inQuantLevel 1 false hbitP), fun x => ?_⟩
  rw [disjBraveReasonLang_iff]
  constructor
  · rintro ⟨w, qU, inst, hq, rfl, hqAll, hdec, M, hst, hmem⟩
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    set mw := finsetToWord inst.numAtoms M
    refine ⟨mw, ?_, ?_⟩
    · rw [finsetToWord_length]; simp only [PolyBound.eval, pow_one, pairWord_length]; have := hwfB.2.1; omega
    · simp only [andLang, R_chk, R_bit, fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord,
        Option.isSome_some, hqAll, Bool.and_eq_true, Bool.true_and]
      refine ⟨(disjStableCheckLang_iff _).mpr ⟨w, mw, inst, rfl, hdec, finsetToWord_length _ _,
          by simpa [mw] using hst⟩, by simpa [mw, finsetToWord, hq] using hmem⟩
  · rintro ⟨mw, _, hand⟩
    simp only [andLang, R_chk, R_bit, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hand
    obtain ⟨hchk, ⟨huSome, hqAll⟩, hbit⟩ := hand
    obtain ⟨⟨w, qU⟩, hu⟩ := Option.isSome_iff_exists.mp huSome
    have hxEq := unpairWord_sound hu
    simp only [fstWord, sndWord, hu] at hchk hqAll hbit
    obtain ⟨w', mw', inst, hpairEq, hdec, hmwLen, hst⟩ := (disjStableCheckLang_iff _).mp hchk
    rcases pairWord_eq_of_unpair (unpairWord_pairWord w mw) hpairEq with ⟨rfl, rfl⟩
    have hqLt : qU.length < inst.numAtoms := by
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hbit; cases hbit
    exact ⟨w', qU, inst, hqLt, hxEq, hqAll, hdec, wordToFinset inst.numAtoms mw', hst,
      by simpa [wordToFinset, List.getD_eq_getElem?_getD] using hbit⟩

/-- Executable decision language `DisjCautiousNegReasonLang` (cautious reasoning for negated atom
`P ⊨_c ¬q`, Eiter–Gottlob 1993/1995): accepts `pairWord w (1^q)` iff `w` decodes to a well-formed
disjunctive program `inst`, `q < inst.numAtoms`, and `q ∉ M` in every disjunctive stable model `M`
of `inst.toDisjProg`. -/
def DisjCautiousNegReasonLang : Lang := fun x =>
  match unpairWord x with
  | none => false
  | some (w, qU) =>
    if qU.all (· == true) then
      match decodeDisjProg w with
      | none => false
      | some inst => if hq : qU.length < inst.numAtoms then
          (wordsOfLen inst.numAtoms).all fun mw =>
            !(decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms mw) ∧
              (⟨qU.length, hq⟩ : Fin inst.numAtoms) ∈ wordToFinset inst.numAtoms mw)) else false
    else false

/-- Semantic characterization of `DisjCautiousNegReasonLang`. -/
theorem disjCautiousNegReasonLang_iff (x : Word) :
    DisjCautiousNegReasonLang x = true ↔
      ∃ (w qU : Word) (inst : DisjProgInst) (hq : qU.length < inst.numAtoms),
        x = pairWord w qU ∧ qU.all (· == true) = true ∧ decodeDisjProg w = some inst ∧
        ∀ M : Finset (Fin inst.numAtoms),
          IsDisjStableModel inst.toDisjProg M → (⟨qU.length, hq⟩ : Fin inst.numAtoms) ∉ M := by
  unfold DisjCautiousNegReasonLang
  cases hu : unpairWord x with
  | none => simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, _, rfl, _⟩; simp at hu
  | some p =>
    rcases p with ⟨w, qU⟩; have hxEq := unpairWord_sound hu
    cases hqAll : qU.all (· == true) with
    | false =>
      simp only [hqAll, Bool.false_eq_true, ↓reduceIte, false_iff]; rintro ⟨_, _, _, _, hx', hqAll', _⟩
      rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩; rw [hqAll] at hqAll'; cases hqAll'
    | true =>
      simp only [hqAll, ↓reduceIte]
      cases hdec : decodeDisjProg w with
      | none =>
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, _, hx', _, hdec', _⟩
        rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩; rw [hdec] at hdec'; cases hdec'
      | some inst =>
        by_cases hq : qU.length < inst.numAtoms
        · simp only [hq, ↓reduceDIte, List.all_eq_true, mem_wordsOfLen_iff,
            Bool.not_eq_true', decide_eq_false_iff_not, not_and]
          refine ⟨fun hall => ⟨w, qU, inst, hq, hxEq, List.all_eq_true.mp hqAll, hdec, fun M hst => by
              simpa using hall (finsetToWord inst.numAtoms M) (finsetToWord_length _ _) (by simpa using hst)⟩, ?_⟩
          rintro ⟨_, _, _, _, hx', _, hdec', hall⟩ mw _ hst
          rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩
          rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hall _ hst
        · simp only [hq, ↓reduceDIte, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, hq', hx', _, hdec', _⟩
          rcases pairWord_eq_of_unpair hu hx' with ⟨rfl, rfl⟩
          rw [hdec, Option.some.injEq] at hdec'; subst hdec'; exact hq hq'

/-- **Eiter–Gottlob (1993/1995) `Π₂ᴾ` Membership for Cautious Negation (`disjCautiousNegReason_in_pi2`):**
`DisjCautiousNegReasonLang ∈ Π₂ᴾ` (`InQuantPi 2`), proved by intersecting valid-pair recognition in
`P` with the complement of `DisjBraveReasonLang ∈ Σ₂ᴾ`. -/
theorem disjCautiousNegReason_in_pi2 : InQuantPi 2 DisjCautiousNegReasonLang := by
  let V : Lang := fun x =>
    match unpairWord x with
    | none => false
    | some (w, qU) =>
      if qU.all (· == true) then
        match decodeDisjProg w with
        | none => false
        | some inst => decide (qU.length < inst.numAtoms)
      else false
  have hVP : InP V := by
    refine ⟨⟨.and (.and (.and (.isPair .id) (allTrueProg (.snd .id)))
        (validDisjProgProg (.fst .id))) (ltLenProg (.snd .id) (dpNUnary (.fst .id)))⟩, fun x => ?_⟩
    simp only [PolyTimeMachine.run, V, evalB, evalB_allTrueProg_eq]
    cases hu : unpairWord x with
    | none => simp [evalW, hu]
    | some p =>
      rcases p with ⟨w, qU⟩; have hxEq := unpairWord_sound hu
      have hwLe : w.length ≤ x.length := by rw [hxEq, pairWord_length]; omega
      simp only [evalW, sndWord, hu, Option.isSome_some, Bool.true_and]
      cases hqAll : qU.all (· == true) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        have hval := evalB_validDisjProgProg (.fst .id) x (fun _ => rfl)
          (by simpa [evalW, fstWord, hu] using hwLe)
        simp only [evalW, fstWord, hu] at hval; rw [hval]
        cases hdec : decodeDisjProg w with
        | none => simp
        | some inst =>
          obtain ⟨_, hwForm, _, _, _⟩ := (decodeDisjProg_eq_some_iff w inst).mp hdec
          simp [ltLenProg, dpNUnary, evalB, evalW, evalW_cons, fstWord, sndWord, hu, hwForm,
            Nat.succ_le_iff]
  have heq : ∀ x, andLang V (complLang DisjBraveReasonLang) x = DisjCautiousNegReasonLang x := by
    intro x; unfold andLang complLang V DisjBraveReasonLang DisjCautiousNegReasonLang
    cases unpairWord x with
    | none => rfl
    | some p =>
      rcases p with ⟨w, qU⟩
      cases hqAll : qU.all (· == true) with
      | false => simp only [hqAll, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      | true =>
        simp only [hqAll, ↓reduceIte]
        cases decodeDisjProg w with
        | none => rfl
        | some inst => by_cases hq : qU.length < inst.numAtoms <;> simp [hq, List.all_eq_not_any_not]
  exact inQuantLevel_congr heq
    (inQuantPi_and (inP_subset_inQuantLevel 2 false hVP)
      ((inQuantSigma_iff_compl_inQuantPi 2 DisjBraveReasonLang).mp disjBraveReason_in_sigma2))

/-- **Eiter–Gottlob (1995) `Σ₂ᴾ`-Hardness for Brave Reasoning (`qbf2_reduces_to_disjBraveReason`):**
`QBF_2 ≤_m^p DisjBraveReasonLang` via the positive saturation program `qbf2ToDisjProg false false`
and target saturation atom `w = 2 · |x|` (requiring **no** `w ← ¬w` constraint). -/
theorem qbf2_reduces_to_disjBraveReason :
    PolyTimeReducible (QBFkLang 2) DisjBraveReasonLang := by
  let prog : WordProg := .ite (validQBFkHeaderProg 2 .id)
    (WordProg.pair (qbf2ToDisjProg false false) (.unaryExpr (.mul (.const 2) .inputLen))) (.const [])
  refine ⟨⟨prog⟩, fun x => ?_⟩
  simp only [PolyTimeTransducer.run, prog]
  cases hdec : decodeQBFk 2 x with
  | none =>
    have hnil : unpairWord [] = none := rfl
    simp [evalW, validQBFk2Header_false_of_none hdec, QBFkLang, hdec, DisjBraveReasonLang, hnil]
  | some φ =>
    have hv := validQBFk2Header_true_of_some hdec
    have hev : evalW prog x [] = pairWord (encodeDisjProg (qbf2ToDisjInst x.length φ false))
        (List.replicate (2 * x.length) true) := by
      dsimp only [prog]; simp only [evalW, hv, ↓reduceIte, evalW_pair, PolyNatExpr.eval]
      rw [evalW_qbf2ToDisjProg_of_some false false hdec]; simp
    dsimp only [prog] at hev; rw [hev]
    obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk2_eq_some_iff x φ).mp hdec
    have hbounds : φ.blockLens 0 + φ.blockLens 1 ≤ x.length ∧ φ.matrix.length ≤ x.length := by
      rw [hxForm]; simp only [pairWord_length, List.length_replicate, List.length_nil]; omega
    have hwf := (qbf2ToDisjInst_wf_props false hbounds.1).1
    have hwEq : (⟨(List.replicate (2 * x.length) true).length, by simp⟩ :
        Fin (2 * x.length + 1)) = ⟨2 * x.length, by omega⟩ := Fin.ext (List.length_replicate ..)
    rw [Bool.eq_iff_iff, disjBraveReasonLang_iff]; simp only [QBFkLang, hdec]
    constructor
    · intro hsat
      refine ⟨_, List.replicate (2 * x.length) true, qbf2ToDisjInst x.length φ false,
        by simp [qbf2ToDisjInst], rfl, by simp, decodeDisjProg_encodeDisjProg hwf, ?_⟩
      obtain ⟨M, hst, hwM⟩ := (evalQBFk2_iff_exists_posDisjStableModel_with_w hbounds.1 hbounds.2).mp hsat
      exact ⟨M, hst, hwEq.symm ▸ hwM⟩
    · rintro ⟨w', qU', inst', hq', hpair, _, hdec', M, hst, hmem⟩
      rcases pairWord_eq_of_unpair (unpairWord_pairWord _ _) hpair with ⟨rfl, rfl⟩
      rw [decodeDisjProg_encodeDisjProg hwf, Option.some.injEq] at hdec'; subst hdec'
      exact (evalQBFk2_iff_exists_posDisjStableModel_with_w hbounds.1 hbounds.2).mpr ⟨M, hst, hwEq ▸ hmem⟩

/-- **Flagship Theorem 6 (Eiter–Gottlob 1995, *Ann. Math. Artif. Intell.* **15**(3–4):289–323):**
Brave/credulous reasoning `DisjBraveReasonLang` (`P ⊨_b q`) for propositional disjunctive logic
programs is `≤_m^p`-complete for `Σ₂ᴾ` (`InQuantSigma 2`), even restricted to positive programs. -/
theorem eg95_brave_reasoning_sigma2_complete :
    InQuantSigma 2 DisjBraveReasonLang ∧
    ∀ L : Lang, InQuantSigma 2 L → PolyTimeReducible L DisjBraveReasonLang :=
  ⟨disjBraveReason_in_sigma2, fun _ hL =>
    polyTimeReducible_trans ((wrathall76_qbfk_complete_for_all_k 2 (by decide)).1.2 _ hL)
      qbf2_reduces_to_disjBraveReason⟩

/-- **Eiter–Gottlob (1993/1995) `Π₂ᴾ`-Hardness for Cautious Negation (`coQBF2_reduces_to_disjCautiousNegReason`):**
`co-QBF_2 ≤_m^p DisjCautiousNegReasonLang` via `qbf2ToDisjProg false true` (De Morgan dual `φ.dual`
into the positive saturation program) and target saturation atom `w = 2 · |x|`. -/
theorem coQBF2_reduces_to_disjCautiousNegReason :
    PolyTimeReducible (coQBFkLang 2) DisjCautiousNegReasonLang := by
  let prog : WordProg := .ite (validQBFkHeaderProg 2 .id)
    (WordProg.pair (qbf2ToDisjProg false true) (.unaryExpr (.mul (.const 2) .inputLen))) (.const [])
  refine ⟨⟨prog⟩, fun x => ?_⟩
  simp only [PolyTimeTransducer.run, prog]
  cases hdec : decodeQBFk 2 x with
  | none =>
    have hnil : unpairWord [] = none := rfl
    simp [evalW, validQBFk2Header_false_of_none hdec, coQBFkLang, hdec, DisjCautiousNegReasonLang, hnil]
  | some φ =>
    have hv := validQBFk2Header_true_of_some hdec
    have hev : evalW prog x [] = pairWord (encodeDisjProg (qbf2ToDisjInst x.length φ.dual false))
        (List.replicate (2 * x.length) true) := by
      dsimp only [prog]; simp only [evalW, hv, ↓reduceIte, evalW_pair, PolyNatExpr.eval]
      rw [evalW_qbf2ToDisjProg_of_some false true hdec]; simp
    dsimp only [prog] at hev; rw [hev]
    obtain ⟨_, hxForm, _, _⟩ := (decodeQBFk2_eq_some_iff x φ).mp hdec
    have hbounds : φ.dual.blockLens 0 + φ.dual.blockLens 1 ≤ x.length ∧ φ.dual.matrix.length ≤ x.length := by
      rw [hxForm]; simp only [QBFkInst.dual, List.length_map, pairWord_length, List.length_replicate,
        List.length_nil]; omega
    have hwf := (qbf2ToDisjInst_wf_props false hbounds.1).1
    have hwEq : (⟨(List.replicate (2 * x.length) true).length, by simp⟩ :
        Fin (2 * x.length + 1)) = ⟨2 * x.length, by omega⟩ := Fin.ext (List.length_replicate ..)
    have hdualDual : φ.dual.dual = φ := by
      cases φ with
      | mk lens W mat =>
        simp only [QBFkInst.dual, List.map_map, QBFkInst.mk.injEq, true_and]
        have hcc : Clause3.neg ∘ Clause3.neg = id := by
          funext c; rcases c with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; simp [Clause3.neg, Literal.neg]
        rw [hcc, List.map_id]
    have hcoIff : evalCoQBFk 2 φ = true ↔ evalQBFk 2 φ.dual = false := by
      have h1 := evalCoQBFk_dual 2 φ.dual; rw [hdualDual] at h1; rw [h1]; simp
    rw [Bool.eq_iff_iff, disjCautiousNegReasonLang_iff]; simp only [coQBFkLang, hdec, hcoIff]
    have hsatIff := evalQBFk2_iff_exists_posDisjStableModel_with_w hbounds.1 hbounds.2
    constructor
    · intro hfalse
      refine ⟨_, List.replicate (2 * x.length) true, qbf2ToDisjInst x.length φ.dual false,
        by simp [qbf2ToDisjInst], rfl, by simp, decodeDisjProg_encodeDisjProg hwf, fun M hst hwM => ?_⟩
      have htr := hsatIff.mpr ⟨M, hst, hwEq ▸ hwM⟩
      rw [hfalse] at htr; cases htr
    · rintro ⟨w', qU', inst', hq', hpair, _, hdec', hall⟩
      rcases pairWord_eq_of_unpair (unpairWord_pairWord _ _) hpair with ⟨rfl, rfl⟩
      rw [decodeDisjProg_encodeDisjProg hwf, Option.some.injEq] at hdec'; subst hdec'
      rw [Bool.eq_false_iff]; intro htr
      obtain ⟨M, hst, hwM⟩ := hsatIff.mp htr
      exact hall M hst (hwEq.symm ▸ hwM)

/-- **Flagship Theorem 7 (Eiter–Gottlob 1993, *Theor. Comput. Sci.* **114**(2):231–245;
Eiter–Gottlob 1995, *Ann. Math. Artif. Intell.* **15**(3–4):289–323):**
Cautious reasoning for negated atoms `DisjCautiousNegReasonLang` (`P ⊨_c ¬q`) over propositional
disjunctive logic programs is `≤_m^p`-complete for `Π₂ᴾ` (`InQuantPi 2`). -/
theorem eg93_eg95_cautious_neg_reasoning_pi2_complete :
    InQuantPi 2 DisjCautiousNegReasonLang ∧
    ∀ L : Lang, InQuantPi 2 L → PolyTimeReducible L DisjCautiousNegReasonLang :=
  ⟨disjCautiousNegReason_in_pi2, fun _ hL =>
    polyTimeReducible_trans ((wrathall76_qbfk_complete_for_all_k 2 (by decide)).2.2 _ hL)
      coQBF2_reduces_to_disjCautiousNegReason⟩

end PNP.EG95DisjunctiveStableSigma2Theorem
