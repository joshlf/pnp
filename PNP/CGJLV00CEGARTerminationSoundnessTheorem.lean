/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGJLV00SpuriousTraceAndSplitCore

/-!
# CEGAR Guaranteed Termination, Bidirectional Safety Exactness, and Sharpness (CGJLV 2000)

This module formalizes the complete Counterexample-Guided Abstraction Refinement (`CEGAR`)
algorithm and its three flagship theorems following Edmund Clarke, Orna Grumberg, Somesh Jha,
Yuan Lu, and Helmut Veith, *"Counterexample-Guided Abstraction Refinement"*,
*Computer Aided Verification (CAV 2000)*, LNCS 1855, pp. 154–169, 2000,
`doi:10.1007/10722167_15` (journal version *J. ACM* 50(5):752–794, 2003).

## Contents

1. **Executable Layered BFS Abstract Safety Model Checker (`abstractBFSModelCheck`):**
   - Performs breadth-first search over the finite abstract quotient `M_h`, returning either
     `none` (certifying `Safe M_h Bad_h`) or `some π` (a simple `Nodup` abstract counterexample
     `IsAbstractCounterexample M Bad h π`).
   - Proved sound and complete (`abstractBFSModelCheck_none_iff_safe`,
     `abstractBFSModelCheck_some_spec`).
2. **Executable CEGAR Loop (`cegarLoop`, `cegarTrace`) & Flagship Theorem 1 (Guaranteed
   Termination):**
   - Alternates abstract BFS model checking, concrete forward-image feasibility checking
     (`checkCounterexampleFeasible`), and failure-state partition splitting (`refinePartition`).
   - **Flagship Theorem 1 (`cgjlv00_cegar_termination_and_soundness`):** For every finite Kripke
     structure `M`, safety predicate `Bad`, and arbitrary initial abstraction `h₀ : S → ℕ`, the
     CEGAR loop terminates cleanly in at most `|S| - |A₀|` (`M.states.length - numBlocks M h₀`)
     refinement rounds, with every refinement strictly increasing `numBlocks` by `+1`, and any
     additional fuel `fuel ≥ |S| - |A₀|` produces the exact same outcome (`cegarTraceFuel_indep`).
3. **Flagship Theorem 2 (Exact Bidirectional Safety Decision):**
   - `cgjlv00_cegar_exact_decision`:
     `cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)`,
     paired with exact concrete counterexample validity
     (`cegarLoop M Bad h₀ = .counterexample τ → IsTrace M.toKripke τ ∧ ∃ s, τ.getLast? = some s ∧
     `Bad s = true`) and the dual non-safe characterization.
4. **Flagship Theorem 3 (Sharpness & Kernel-Checked `rfl`/`decide` Execution Witnesses):**
   - **(a) Existential Abstraction Incompleteness (`existential_abstraction_incomplete_witness`):**
     A safe 4-state mutual-exclusion / traffic-light system (`trafficMutexSys`) whose coarse
     label-respecting existential quotient emits a false-positive spurious counterexample
     `[0, 1, 2]`, while one CEGAR refinement proves it `.verified`.
   - **(b) Naive Non-Splitting Refinement Inadequacy (`naive_refinement_preserves_spurious`,
     `naive_refinement_failure_witness`):** Proves generally that any refinement leaving the
     blocks of a spurious path unsplit preserves the spurious counterexample (and leaving a
     dead-end state merged with a bad-transition state preserves the spurious abstract edge),
     witnessed concretely on a 5-state system where splitting an irrelevant block increases
     partition cardinality yet fails to eliminate `[0, 1, 2]`.
   - **(c) Multi-Round `rfl`/`decide` CEGAR Convergence Witnesses
     (`cegar_two_round_verified_witness`, `cegar_spurious_then_real_bug_witness`):**
     Kernel-evaluated execution traces converging to `.verified` after exactly `2` refinements
     on a safe 6-state system (`eliminatedPaths = [[0, 1, 3], [0, 1, 2, 3]]`) and converging to
     `.counterexample [0, 1, 3, 4]` on a safety-violating 5-state system after eliminating the
     shorter spurious path `[0, 1, 3]`.

## Prior Art & Scope

CEGAR was introduced by Clarke, Grumberg, Jha, Lu, and Veith (CAV 2000; JACM 2003), building on
Clarke–Grumberg–Long (1994) existential abstraction and Graf–Saïdi (1997) predicate abstraction.
Prior interactive-theorem-prover formalizations of finite-state model checking and abstraction
refinement exist in Isabelle/HOL, Coq, and Lean. Here all algorithms (`abstractBFSModelCheck`,
`checkCounterexampleFeasible`, `refinePartition`, `cegarLoop`, `cegarTrace`) are fully
kernel-computable over `List`-enumerated finite Kripke structures via pure kernel reduction
(`rfl`/`decide`) without external SAT/BDD oracles.
-/

namespace PNP.CGJLV00CEGARTerminationSoundnessTheorem

open PNP.CGJLV00AbstractionRefinementCore
open PNP.CGJLV00SpuriousTraceAndSplitCore

/-! ## Section 1: Executable Layered BFS Abstract Safety Model Checker -/

/-- Auxiliary list lemma: a duplicate-free list `l₁` contained in a list `l₂` has
`l₁.length ≤ l₂.length`, and if `l₂.length ≤ l₁.length` then every element of `l₂` lies in `l₁`. -/
theorem nodup_subset_exhaustive {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) (hlen : l₂.length ≤ l₁.length)
    (x : α) (hx : x ∈ l₂) : x ∈ l₁ := by
  by_contra hnot
  have hnd_cons : (x :: l₁).Nodup := List.nodup_cons.mpr ⟨hnot, hnd₁⟩
  have hsub_cons : x :: l₁ ⊆ l₂ := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy₁
    · exact hx
    · exact hsub y hy₁
  have hle : (x :: l₁).length ≤ l₂.length := List.Nodup.length_le_of_subset hnd_cons hsub_cons
  simp only [List.length_cons] at hle
  omega

/-- One layered BFS expansion step over `blocks`: collects every unvisited block `b ∈ blocks`
having an abstract edge from some `(a, π) ∈ frontier`, extending `π` to `π ++ [b]`. -/
def bfsNextFrontier {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (blocks visited : List ℕ) (frontier : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  blocks.filterMap fun b =>
    if b ∈ visited then none
    else
      match frontier.find? (fun p => absStep M h p.1 b) with
      | some (_, π) => some (b, π ++ [b])
      | none => none

/-- Fuel-bounded layered BFS search over `M_h` for a shortest abstract counterexample. -/
def bfsSearchFuel {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ)
    (blocks : List ℕ) : ℕ → List ℕ → List (ℕ × List ℕ) → Option (List ℕ)
  | 0, _, frontier =>
      match frontier.find? (fun p => absBad M Bad h p.1) with
      | some (_, π) => some π
      | none => none
  | fuel + 1, visited, frontier =>
      match frontier.find? (fun p => absBad M Bad h p.1) with
      | some (_, π) => some π
      | none =>
          let nxt := bfsNextFrontier M h blocks visited frontier
          if nxt.isEmpty then none
          else bfsSearchFuel M Bad h blocks fuel (visited ++ nxt.map Prod.fst) nxt

/-- **Executable Abstract BFS Safety Model Checker (`abstractBFSModelCheck M Bad h`):**
Returns `none` iff `M_h` is safe (`Safe M_h Bad_h`), and `some π` with a simple (`π.Nodup`)
abstract counterexample otherwise. -/
def abstractBFSModelCheck {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) : Option (List ℕ) :=
  let blocks := activeBlocks M h
  let initFrontier : List (ℕ × List ℕ) :=
    blocks.filterMap fun a => if absInit M h a then some (a, [a]) else none
  let initVisited := initFrontier.map Prod.fst
  bfsSearchFuel M Bad h blocks blocks.length initVisited initFrontier

/-- Loop invariant for layered BFS correctness and completeness. -/
structure BFSInv {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ)
    (visited : List ℕ) (frontier : List (ℕ × List ℕ)) : Prop where
  -- Every visited block belongs to `activeBlocks M h`.
  visited_sub : ∀ a, a ∈ visited → a ∈ activeBlocks M h
  -- Visited block list has no duplicates.
  visited_nodup : visited.Nodup
  -- Every initial abstract block has already been placed in `visited`.
  init_sub : ∀ a, absInit M h a = true → a ∈ visited
  -- Every frontier pair `(a, π)` carries a valid simple trace in `M_h` ending at `a`, with
  -- all visited vertices contained in `visited`.
  frontier_valid : ∀ p ∈ frontier,
    IsTrace (existentialQuotient M.toKripke h) p.2 ∧
    p.2.getLast? = some p.1 ∧
    p.2.Nodup ∧
    p.1 ∈ visited ∧
    ∀ x ∈ p.2, x ∈ visited
  -- Every already-expanded block (`a ∈ visited` not in `frontier`) has all abstract
  -- successors already in `visited` and is not abstractly bad.
  expanded_closed : ∀ a, a ∈ visited → (∀ p ∈ frontier, p.1 ≠ a) →
    absBad M Bad h a = false ∧
    ∀ b, absStep M h a b = true → b ∈ visited

/-- Helper: characterizing membership in `bfsNextFrontier`. -/
theorem mem_bfsNextFrontier_iff {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (blocks visited : List ℕ) (frontier : List (ℕ × List ℕ)) (b : ℕ) (π' : List ℕ) :
    (b, π') ∈ bfsNextFrontier M h blocks visited frontier ↔
      b ∈ blocks ∧ b ∉ visited ∧
      ∃ p, frontier.find? (fun p => absStep M h p.1 b) = some p ∧ π' = p.2 ++ [b] := by
  simp only [bfsNextFrontier, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hval⟩
    by_cases hvis : x ∈ visited
    · simp [hvis] at hval
    · simp only [hvis, ↓reduceIte] at hval
      cases hfind : frontier.find? (fun p => absStep M h p.1 x) with
      | none => rw [hfind] at hval; simp at hval
      | some p =>
          rw [hfind] at hval
          simp only [Option.some.injEq, Prod.mk.injEq] at hval
          rcases hval with ⟨rfl, rfl⟩
          exact ⟨hx, hvis, p, hfind, rfl⟩
  · rintro ⟨hb, hnotvis, p, hfind, rfl⟩
    refine ⟨b, hb, ?_⟩
    simp [hnotvis, hfind]

/-- First projections of `bfsNextFrontier` are duplicate-free whenever `blocks` is duplicate-free. -/
theorem bfsNextFrontier_fst_nodup {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    {blocks : List ℕ} (hnd : blocks.Nodup) (visited : List ℕ) (frontier : List (ℕ × List ℕ)) :
    ((bfsNextFrontier M h blocks visited frontier).map Prod.fst).Nodup := by
  have hsub : List.Sublist ((bfsNextFrontier M h blocks visited frontier).map Prod.fst) blocks := by
    unfold bfsNextFrontier
    clear hnd
    induction blocks with
    | nil => simp
    | cons b rest ih =>
        simp only [List.filterMap_cons]
        split_ifs with hvis
        · exact List.Sublist.cons b ih
        · cases frontier.find? (fun p => absStep M h p.1 b) with
          | none => exact List.Sublist.cons b ih
          | some _ => exact List.Sublist.cons_cons b ih
  exact List.Nodup.sublist hsub hnd

/-- Every element in `(bfsNextFrontier ...).map Prod.fst` is in `blocks` and not in `visited`. -/
theorem mem_bfsNextFrontier_fst {S AP : Type} (M : FinKripke S AP) (h : S → ℕ)
    (blocks visited : List ℕ) (frontier : List (ℕ × List ℕ)) {b : ℕ}
    (hb : b ∈ (bfsNextFrontier M h blocks visited frontier).map Prod.fst) :
    b ∈ blocks ∧ b ∉ visited := by
  rcases List.mem_map.mp hb with ⟨⟨b', π'⟩, hmem, rfl⟩
  rcases (mem_bfsNextFrontier_iff M h blocks visited frontier b' π').mp hmem with
    ⟨hbl, hnv, _⟩
  exact ⟨hbl, hnv⟩

/-- If `visited` is inductively closed under `absInit` and `absStep` and avoids `absBad`, then
the existential quotient `M_h` is safe. -/
theorem safe_quotient_of_closed_visited {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) (visited : List ℕ)
    (hinit : ∀ a, absInit M h a = true → a ∈ visited)
    (hstep : ∀ a b, a ∈ visited → absStep M h a b = true → b ∈ visited)
    (hnobad : ∀ a, a ∈ visited → absBad M Bad h a = false) :
    Safe (existentialQuotient M.toKripke h) (abstractBad h (fun s => Bad s = true)) := by
  intro a hreach hbad
  rcases (reachable_iff_reflTransGen (existentialQuotient M.toKripke h) a).mp hreach with
    ⟨a₀, ha₀_init, hrtc⟩
  have ha₀_vis : a₀ ∈ visited := hinit a₀ ((absInit_eq_true_iff M h a₀).mpr ha₀_init)
  have ha_vis : a ∈ visited := by
    clear hreach hbad
    induction hrtc with
    | refl => exact ha₀_vis
    | tail _ hst ih =>
        exact hstep _ _ ih ((absStep_eq_true_iff M h _ _).mpr hst)
  have hf := hnobad a ha_vis
  have ht := (absBad_eq_true_iff M Bad h a).mpr hbad
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- Core soundness & completeness theorem for `bfsSearchFuel` under `BFSInv` and sufficient fuel
`visited.length + fuel ≥ (activeBlocks M h).length`. -/
theorem bfsSearchFuel_spec {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool) (h : S → ℕ) :
    ∀ (fuel : ℕ) (visited : List ℕ) (frontier : List (ℕ × List ℕ)),
      BFSInv M Bad h visited frontier →
      (activeBlocks M h).length ≤ visited.length + fuel →
      match bfsSearchFuel M Bad h (activeBlocks M h) fuel visited frontier with
      | some π => IsAbstractCounterexample M Bad h π ∧ π.Nodup
      | none => Safe (existentialQuotient M.toKripke h) (abstractBad h (fun s => Bad s = true)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro visited frontier hinv hfuel
      dsimp only [bfsSearchFuel]
      cases hfind : frontier.find? (fun p => absBad M Bad h p.1) with
      | some p =>
          have hp_mem : p ∈ frontier := List.mem_of_find?_eq_some hfind
          have hp_bad : absBad M Bad h p.1 = true :=
            List.find?_some (p := fun q : ℕ × List ℕ => absBad M Bad h q.1) hfind
          rcases hinv.frontier_valid p hp_mem with ⟨htrace, hlast, hnd, _, _⟩
          exact ⟨⟨htrace, p.1, hlast, hp_bad⟩, hnd⟩
      | none =>
          have hall_vis : ∀ b ∈ activeBlocks M h, b ∈ visited :=
            nodup_subset_exhaustive hinv.visited_nodup hinv.visited_sub (by omega)
          have hnobad : ∀ a, a ∈ visited → absBad M Bad h a = false := by
            intro a ha
            by_cases hin : ∃ p ∈ frontier, p.1 = a
            · rcases hin with ⟨p, hp_mem, rfl⟩
              have hnb := List.find?_eq_none.mp hfind p hp_mem
              cases hb : absBad M Bad h p.1 with
              | false => rfl
              | true => exact False.elim (hnb hb)
            · exact (hinv.expanded_closed a ha (fun p hp heq => hin ⟨p, hp, heq⟩)).1
          exact safe_quotient_of_closed_visited M Bad h visited hinv.init_sub
            (fun _ b _ hab => hall_vis b (mem_activeBlocks_of_absStep hab).2) hnobad
  | succ fuel' ih =>
      intro visited frontier hinv hfuel
      dsimp only [bfsSearchFuel]
      cases hfind : frontier.find? (fun p => absBad M Bad h p.1) with
      | some p =>
          have hp_mem : p ∈ frontier := List.mem_of_find?_eq_some hfind
          have hp_bad : absBad M Bad h p.1 = true :=
            List.find?_some (p := fun q : ℕ × List ℕ => absBad M Bad h q.1) hfind
          rcases hinv.frontier_valid p hp_mem with ⟨htrace, hlast, hnd, _, _⟩
          exact ⟨⟨htrace, p.1, hlast, hp_bad⟩, hnd⟩
      | none =>
          have hnobad_vis : ∀ a, a ∈ visited → absBad M Bad h a = false := by
            intro a ha
            by_cases hin : ∃ p ∈ frontier, p.1 = a
            · rcases hin with ⟨p, hp_mem, rfl⟩
              have hnb := List.find?_eq_none.mp hfind p hp_mem
              cases hb : absBad M Bad h p.1 with
              | false => rfl
              | true => exact False.elim (hnb hb)
            · exact (hinv.expanded_closed a ha (fun p hp heq => hin ⟨p, hp, heq⟩)).1
          set nxt := bfsNextFrontier M h (activeBlocks M h) visited frontier with hnxt_def
          split_ifs with hempty
          · have hnil : nxt = [] := List.isEmpty_iff.mp hempty
            refine safe_quotient_of_closed_visited M Bad h visited hinv.init_sub ?_ hnobad_vis
            intro a b ha hab
            by_cases hin : ∃ p ∈ frontier, p.1 = a
            · rcases hin with ⟨p, hp_mem, rfl⟩
              by_contra hb_not
              have hfb : b ∈ activeBlocks M h := (mem_activeBlocks_of_absStep hab).2
              have hfsome : (frontier.find? (fun q => absStep M h q.1 b)).isSome := by
                rw [List.find?_isSome]
                exact ⟨p, hp_mem, hab⟩
              rcases Option.isSome_iff_exists.mp hfsome with ⟨q, hq⟩
              have hmem_nxt : (b, q.2 ++ [b]) ∈ nxt :=
                (mem_bfsNextFrontier_iff M h (activeBlocks M h) visited frontier b (q.2 ++ [b])).mpr
                  ⟨hfb, hb_not, q, hq, rfl⟩
              rw [hnil] at hmem_nxt
              simp at hmem_nxt
            · exact (hinv.expanded_closed a ha (fun p hp heq => hin ⟨p, hp, heq⟩)).2 b hab
          · have hnxt_ne : nxt ≠ [] := by
              intro h0; exact hempty (List.isEmpty_iff.mpr h0)
            have hnxt_len_pos : 0 < (nxt.map Prod.fst).length := by
              rw [List.length_map]
              exact List.length_pos_of_ne_nil hnxt_ne
            have hinv' : BFSInv M Bad h (visited ++ nxt.map Prod.fst) nxt := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro a ha
                rcases List.mem_append.mp ha with hav | han
                · exact hinv.visited_sub a hav
                · exact (mem_bfsNextFrontier_fst M h (activeBlocks M h) visited frontier han).1
              · refine List.nodup_append.mpr ⟨hinv.visited_nodup,
                  bfsNextFrontier_fst_nodup M h (activeBlocks_nodup M h) visited frontier, ?_⟩
                intro x hx y hy hxy
                subst hxy
                exact (mem_bfsNextFrontier_fst M h (activeBlocks M h) visited frontier hy).2 hx
              · intro a ha
                exact List.mem_append_left _ (hinv.init_sub a ha)
              · intro p hp
                rcases p with ⟨b, π'⟩
                rcases (mem_bfsNextFrontier_iff M h (activeBlocks M h) visited frontier b π').mp hp
                  with ⟨_, hb_notvis, q, hq_find, rfl⟩
                have hq_mem : q ∈ frontier := List.mem_of_find?_eq_some hq_find
                have hq_step : absStep M h q.1 b = true :=
                  List.find?_some (p := fun r : ℕ × List ℕ => absStep M h r.1 b) hq_find
                rcases hinv.frontier_valid q hq_mem with
                  ⟨hq_trace, hq_last, hq_nd, _, hq_sub⟩
                have htrace' : IsTrace (existentialQuotient M.toKripke h) (q.2 ++ [b]) :=
                  hq_trace.append_step hq_last ((absStep_eq_true_iff M h q.1 b).mp hq_step)
                have hnd' : (q.2 ++ [b]).Nodup := by
                  refine List.nodup_append.mpr ⟨hq_nd, List.nodup_singleton b, ?_⟩
                  intro x hx y hy hxy
                  have hyb : y = b := List.mem_singleton.mp hy
                  subst hyb
                  subst hxy
                  exact hb_notvis (hq_sub x hx)
                have hb_in : b ∈ visited ++ nxt.map Prod.fst :=
                  List.mem_append_right _ (List.mem_map.mpr ⟨(b, q.2 ++ [b]), hp, rfl⟩)
                refine ⟨htrace', by simp, hnd', hb_in, ?_⟩
                intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · exact List.mem_append_left _ (hq_sub x hx1)
                · have hxb : x = b := List.mem_singleton.mp hx2
                  subst hxb
                  exact hb_in
              · intro a ha hnot_nxt
                have ha_vis : a ∈ visited := by
                  rcases List.mem_append.mp ha with hav | han
                  · exact hav
                  · rcases List.mem_map.mp han with ⟨p, hp_mem, rfl⟩
                    exact False.elim (hnot_nxt p hp_mem rfl)
                refine ⟨hnobad_vis a ha_vis, ?_⟩
                intro b hab
                by_cases hb_vis : b ∈ visited
                · exact List.mem_append_left _ hb_vis
                · by_cases hin : ∃ p ∈ frontier, p.1 = a
                  · rcases hin with ⟨p, hp_mem, rfl⟩
                    have hfb : b ∈ activeBlocks M h := (mem_activeBlocks_of_absStep hab).2
                    have hfsome : (frontier.find? (fun q => absStep M h q.1 b)).isSome := by
                      rw [List.find?_isSome]
                      exact ⟨p, hp_mem, hab⟩
                    rcases Option.isSome_iff_exists.mp hfsome with ⟨q, hq⟩
                    have hmem_nxt : (b, q.2 ++ [b]) ∈ nxt :=
                      (mem_bfsNextFrontier_iff M h (activeBlocks M h) visited frontier b
                        (q.2 ++ [b])).mpr ⟨hfb, hb_vis, q, hq, rfl⟩
                    exact List.mem_append_right _ (List.mem_map.mpr ⟨(b, q.2 ++ [b]), hmem_nxt, rfl⟩)
                  · exact List.mem_append_left _
                      ((hinv.expanded_closed a ha_vis (fun p hp heq => hin ⟨p, hp, heq⟩)).2 b hab)
            exact ih (visited ++ nxt.map Prod.fst) nxt hinv'
              (by rw [List.length_append]; omega)

/-- **Soundness & Completeness of `abstractBFSModelCheck`:**
- Returning `some π` yields a verified simple (`Nodup`) abstract counterexample in `M_h`.
- Returning `none` certifies `Safe M_h Bad_h`. -/
theorem abstractBFSModelCheck_spec {S AP : Type} (M : FinKripke S AP) (Bad : S → Bool)
    (h : S → ℕ) :
    match abstractBFSModelCheck M Bad h with
    | some π => IsAbstractCounterexample M Bad h π ∧ π.Nodup
    | none => Safe (existentialQuotient M.toKripke h) (abstractBad h (fun s => Bad s = true)) := by
  unfold abstractBFSModelCheck
  set blocks := activeBlocks M h
  set initFrontier : List (ℕ × List ℕ) :=
    blocks.filterMap fun a => if absInit M h a then some (a, [a]) else none
  set initVisited := initFrontier.map Prod.fst
  have hmem_initF : ∀ p : ℕ × List ℕ, p ∈ initFrontier ↔
      p.1 ∈ blocks ∧ absInit M h p.1 = true ∧ p.2 = [p.1] := by
    intro ⟨a, π⟩
    simp only [initFrontier, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hval⟩
      by_cases hi : absInit M h x = true
      · simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hval
        rcases hval with ⟨rfl, rfl⟩
        exact ⟨hx, hi, rfl⟩
      · simp [hi] at hval
    · rintro ⟨ha, hi, rfl⟩
      exact ⟨a, ha, by simp [hi]⟩
  have hinit_sublist : List.Sublist initVisited blocks := by
    change List.Sublist (initFrontier.map Prod.fst) blocks
    unfold initFrontier
    clear hmem_initF
    induction blocks with
    | nil => simp
    | cons a rest ih =>
        simp only [List.filterMap_cons]
        split_ifs
        · exact List.Sublist.cons_cons a ih
        · exact List.Sublist.cons a ih
  have hinv₀ : BFSInv M Bad h initVisited initFrontier := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      exact hinit_sublist.subset ha
    · exact List.Nodup.sublist hinit_sublist (activeBlocks_nodup M h)
    · intro a ha
      have hbl : a ∈ blocks := mem_activeBlocks_of_absInit ha
      have hmem : (a, [a]) ∈ initFrontier := (hmem_initF (a, [a])).mpr ⟨hbl, ha, rfl⟩
      exact List.mem_map.mpr ⟨(a, [a]), hmem, rfl⟩
    · intro p hp
      rcases (hmem_initF p).mp hp with ⟨_, hinit, hp2⟩
      have htr : IsTrace (existentialQuotient M.toKripke h) p.2 := by
        rw [hp2]
        exact ⟨(absInit_eq_true_iff M h p.1).mp hinit, trivial⟩
      have hvis : p.1 ∈ initVisited := List.mem_map.mpr ⟨p, hp, rfl⟩
      refine ⟨htr, by simp [hp2], by simp [hp2], hvis, ?_⟩
      intro x hx
      rw [hp2, List.mem_singleton] at hx
      subst hx
      exact hvis
    · intro a ha hnot
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      exact False.elim (hnot p hp rfl)
  exact bfsSearchFuel_spec M Bad h blocks.length initVisited initFrontier hinv₀
    (by simp [blocks])

/-- Exact bidirectional characterization of `abstractBFSModelCheck`:
`abstractBFSModelCheck M Bad h = none ↔ Safe M_h Bad_h`. -/
theorem abstractBFSModelCheck_none_iff_safe {S AP : Type} (M : FinKripke S AP)
    (Bad : S → Bool) (h : S → ℕ) :
    abstractBFSModelCheck M Bad h = none ↔
      Safe (existentialQuotient M.toKripke h) (abstractBad h (fun s => Bad s = true)) := by
  have hspec := abstractBFSModelCheck_spec M Bad h
  cases hres : abstractBFSModelCheck M Bad h with
  | none =>
      rw [hres] at hspec
      exact ⟨fun _ => hspec, fun _ => rfl⟩
  | some π =>
      rw [hres] at hspec
      constructor
      · intro h0; cases h0
      · intro hsafe
        exfalso
        rcases hspec.1 with ⟨htrace, a, hlast, habad⟩
        exact hsafe a ⟨π, htrace, hlast⟩ ((absBad_eq_true_iff M Bad h a).mp habad)

/-! ## Section 2: Executable CEGAR Loop, Flagship Theorem 1 (Termination), and Theorem 2 (Exactness) -/

/-- Final decision outcome of the CEGAR verification loop. -/
inductive CEGARResult (S : Type) : Type
  -- The concrete system `M` is certified safe (`Safe M Bad`) via a sound refined abstraction.
  | verified : CEGARResult S
  -- A real concrete counterexample trace `trace` reaching a `Bad` state was found.
  | counterexample (trace : List S) : CEGARResult S
  deriving Repr, DecidableEq

/-- Structured execution log of a CEGAR run: final decision, number of refinement rounds,
final partition cardinality, and the chronological list of eliminated spurious abstract traces. -/
structure CEGARTrace (S : Type) where
  -- Final verification verdict (`.verified` or `.counterexample τ`).
  result : CEGARResult S
  -- Number of partition refinement splits performed.
  refinements : ℕ
  -- Number of abstract partition blocks upon termination.
  finalBlocks : ℕ
  -- Spurious abstract counterexamples eliminated during the run (oldest first).
  eliminatedPaths : List (List ℕ)
  deriving Repr, DecidableEq

/-- Fuel-bounded instrumented CEGAR execution loop. When `fuel ≥ M.states.length - numBlocks M h`,
the loop is guaranteed to terminate before exhausting fuel, with every refinement strictly
increasing `numBlocks` by `+1`. -/
def cegarTraceFuel {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) : ℕ → (S → ℕ) → CEGARTrace S
  | 0, h =>
      match abstractBFSModelCheck M Bad h with
      | none =>
          { result := .verified, refinements := 0,
            finalBlocks := numBlocks M h, eliminatedPaths := [] }
      | some π =>
          match checkCounterexampleFeasible M Bad h π with
          | .real τ =>
              { result := .counterexample τ, refinements := 0,
                finalBlocks := numBlocks M h, eliminatedPaths := [] }
          | _ =>
              -- Provably unreachable when `M.states.length - numBlocks M h = 0`.
              { result := .verified, refinements := 0,
                finalBlocks := numBlocks M h, eliminatedPaths := [] }
  | fuel + 1, h =>
      match abstractBFSModelCheck M Bad h with
      | none =>
          { result := .verified, refinements := 0,
            finalBlocks := numBlocks M h, eliminatedPaths := [] }
      | some π =>
          match checkCounterexampleFeasible M Bad h π with
          | .real τ =>
              { result := .counterexample τ, refinements := 0,
                finalBlocks := numBlocks M h, eliminatedPaths := [] }
          | .spuriousTransition _ a _ S_D _ =>
              let h' := refinePartition M h a S_D
              let sub := cegarTraceFuel M Bad fuel h'
              { result := sub.result
                refinements := sub.refinements + 1
                finalBlocks := sub.finalBlocks
                eliminatedPaths := π :: sub.eliminatedPaths }
          | .spuriousBadSplit _ a S_D _ =>
              let h' := refinePartition M h a S_D
              let sub := cegarTraceFuel M Bad fuel h'
              { result := sub.result
                refinements := sub.refinements + 1
                finalBlocks := sub.finalBlocks
                eliminatedPaths := π :: sub.eliminatedPaths }
          | .invalidTrace =>
              -- Provably unreachable for any abstract counterexample from `abstractBFSModelCheck`.
              { result := .verified, refinements := 0,
                finalBlocks := numBlocks M h, eliminatedPaths := [] }

/-- **Executable Instrumented CEGAR Runner (`cegarTrace M Bad h₀`):**
Runs CEGAR with exact theoretical termination budget `|S| - |A₀| = M.states.length - numBlocks M h₀`. -/
def cegarTrace {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ) : CEGARTrace S :=
  cegarTraceFuel M Bad (M.states.length - numBlocks M h₀) h₀

/-- **Executable CEGAR Decision Procedure (`cegarLoop M Bad h₀`):**
Projects the final decision (`.verified` or `.counterexample τ`) from `cegarTrace M Bad h₀`. -/
def cegarLoop {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ) : CEGARResult S :=
  (cegarTrace M Bad h₀).result

/-- Fuel-parametrized decision projection. -/
def cegarLoopFuel {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (fuel : ℕ) (h₀ : S → ℕ) : CEGARResult S :=
  (cegarTraceFuel M Bad fuel h₀).result

/-- Core induction invariant for `cegarTraceFuel`: for any fuel `fuel ≥ |S| - |A|`,
the run terminates soundly with exact block-count conservation
`finalBlocks = numBlocks M h + refinements ≤ M.states.length`, witnesses either a sound refined
abstraction `h_final` (`Refines h_final h`) or a verified concrete bad trace `τ`, and eliminates
every recorded spurious counterexample. -/
theorem cegarTraceFuel_spec {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) :
    ∀ (fuel : ℕ) (h : S → ℕ),
      M.states.length - numBlocks M h ≤ fuel →
      let tr := cegarTraceFuel M Bad fuel h
      tr.refinements ≤ M.states.length - numBlocks M h ∧
      tr.finalBlocks = numBlocks M h + tr.refinements ∧
      tr.finalBlocks ≤ M.states.length ∧
      tr.eliminatedPaths.length = tr.refinements ∧
      (match tr.result with
       | .verified =>
           ∃ h_final : S → ℕ,
             Refines h_final h ∧
             numBlocks M h_final = tr.finalBlocks ∧
             Safe (existentialQuotient M.toKripke h_final)
               (abstractBad h_final (fun s => Bad s = true)) ∧
             Safe M.toKripke (fun s => Bad s = true)
       | .counterexample τ =>
           IsTrace M.toKripke τ ∧
           (∃ s, τ.getLast? = some s ∧ Bad s = true) ∧
           ¬ Safe M.toKripke (fun s => Bad s = true)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro h hfuel
      have hnb_le := numBlocks_le_states_length M h
      have hnb_eq : numBlocks M h = M.states.length := by omega
      dsimp only [cegarTraceFuel]
      have hbfs := abstractBFSModelCheck_spec M Bad h
      cases hres : abstractBFSModelCheck M Bad h with
      | none =>
          rw [hres] at hbfs
          refine ⟨Nat.zero_le _, by simp, hnb_le, rfl,
            ⟨h, Refines.refl h, rfl, hbfs, safe_of_abstract_safe M.toKripke h _ hbfs⟩⟩
      | some π =>
          rw [hres] at hbfs
          dsimp only
          have hcex := hbfs.1
          have hchk := spurious_counterexample_eliminated M Bad h hcex
          cases hfe : checkCounterexampleFeasible M Bad h π with
          | real τ =>
              rw [hfe] at hchk
              rcases hchk with ⟨⟨htrace, _⟩, s, hlast, hsbad⟩
              have hnsafe : ¬ Safe M.toKripke (fun s => Bad s = true) := by
                intro hsafe
                exact hsafe s ⟨τ, htrace, hlast⟩ hsbad
              dsimp only
              exact ⟨Nat.zero_le _, by simp, hnb_le, rfl, ⟨htrace, ⟨s, hlast, hsbad⟩, hnsafe⟩⟩
          | spuriousTransition i a b S_D S_B =>
              rw [hfe] at hchk
              have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
              have hsucc := hchk.2.1
              omega
          | spuriousBadSplit k a S_D S_B =>
              rw [hfe] at hchk
              have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
              have hsucc := hchk.2.1
              omega
          | invalidTrace =>
              rw [hfe] at hchk
              exact False.elim hchk
  | succ fuel' ih =>
      intro h hfuel
      have hnb_le := numBlocks_le_states_length M h
      dsimp only [cegarTraceFuel]
      have hbfs := abstractBFSModelCheck_spec M Bad h
      cases hres : abstractBFSModelCheck M Bad h with
      | none =>
          rw [hres] at hbfs
          refine ⟨Nat.zero_le _, by simp, hnb_le, rfl,
            ⟨h, Refines.refl h, rfl, hbfs, safe_of_abstract_safe M.toKripke h _ hbfs⟩⟩
      | some π =>
          rw [hres] at hbfs
          dsimp only
          have hcex := hbfs.1
          have hchk := spurious_counterexample_eliminated M Bad h hcex
          cases hfe : checkCounterexampleFeasible M Bad h π with
          | real τ =>
              rw [hfe] at hchk
              rcases hchk with ⟨⟨htrace, _⟩, s, hlast, hsbad⟩
              have hnsafe : ¬ Safe M.toKripke (fun s => Bad s = true) := by
                intro hsafe
                exact hsafe s ⟨τ, htrace, hlast⟩ hsbad
              dsimp only
              exact ⟨Nat.zero_le _, by simp, hnb_le, rfl, ⟨htrace, ⟨s, hlast, hsbad⟩, hnsafe⟩⟩
          | spuriousTransition i a b S_D S_B =>
              rw [hfe] at hchk
              rcases hchk with ⟨href, hsucc, _⟩
              have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
              have hfuel' : M.states.length - numBlocks M (refinePartition M h a S_D) ≤ fuel' := by
                omega
              rcases ih (refinePartition M h a S_D) hfuel' with
                ⟨hr_le, hfb_eq, hfb_le, hlen_eq, hres_spec⟩
              dsimp only
              refine ⟨by omega, by omega, hfb_le, by simp [hlen_eq], ?_⟩
              cases hsub : (cegarTraceFuel M Bad fuel' (refinePartition M h a S_D)).result with
              | verified =>
                  rw [hsub] at hres_spec
                  rcases hres_spec with ⟨h_fin, href_fin, hnb_fin, hsafe_abs, hsafe_conc⟩
                  exact ⟨h_fin, href_fin.trans href, hnb_fin, hsafe_abs, hsafe_conc⟩
              | counterexample τ =>
                  rw [hsub] at hres_spec
                  exact hres_spec
          | spuriousBadSplit k a S_D S_B =>
              rw [hfe] at hchk
              rcases hchk with ⟨href, hsucc, _⟩
              have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
              have hfuel' : M.states.length - numBlocks M (refinePartition M h a S_D) ≤ fuel' := by
                omega
              rcases ih (refinePartition M h a S_D) hfuel' with
                ⟨hr_le, hfb_eq, hfb_le, hlen_eq, hres_spec⟩
              dsimp only
              refine ⟨by omega, by omega, hfb_le, by simp [hlen_eq], ?_⟩
              cases hsub : (cegarTraceFuel M Bad fuel' (refinePartition M h a S_D)).result with
              | verified =>
                  rw [hsub] at hres_spec
                  rcases hres_spec with ⟨h_fin, href_fin, hnb_fin, hsafe_abs, hsafe_conc⟩
                  exact ⟨h_fin, href_fin.trans href, hnb_fin, hsafe_abs, hsafe_conc⟩
              | counterexample τ =>
                  rw [hsub] at hres_spec
                  exact hres_spec
          | invalidTrace =>
              rw [hfe] at hchk
              exact False.elim hchk

/-- **Fuel-Independence Theorem (True Natural Termination):**
Any fuel budget `fuel ≥ |S| - |A₀|` produces the exact same `CEGARTrace` as `cegarTrace M Bad h₀`,
proving that termination is driven genuinely by the algorithm's stopping condition rather than
truncation at fuel exhaustion. -/
theorem cegarTraceFuel_indep {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) :
    ∀ (fuel₁ fuel₂ : ℕ) (h : S → ℕ),
      M.states.length - numBlocks M h ≤ fuel₁ →
      M.states.length - numBlocks M h ≤ fuel₂ →
      cegarTraceFuel M Bad fuel₁ h = cegarTraceFuel M Bad fuel₂ h := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
      intro fuel₂ h hf1 hf2
      have hnb_le := numBlocks_le_states_length M h
      have hnb_eq : numBlocks M h = M.states.length := by omega
      cases fuel₂ with
      | zero => rfl
      | succ fuel₂' =>
          dsimp only [cegarTraceFuel]
          have hbfs := abstractBFSModelCheck_spec M Bad h
          cases hres : abstractBFSModelCheck M Bad h with
          | none => rfl
          | some π =>
              rw [hres] at hbfs
              dsimp only
              have hchk := spurious_counterexample_eliminated M Bad h hbfs.1
              cases hfe : checkCounterexampleFeasible M Bad h π with
              | real τ => rfl
              | spuriousTransition i a b S_D S_B =>
                  rw [hfe] at hchk
                  have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
                  have hsucc := hchk.2.1
                  omega
              | spuriousBadSplit k a S_D S_B =>
                  rw [hfe] at hchk
                  have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
                  have hsucc := hchk.2.1
                  omega
              | invalidTrace => rfl
  | succ fuel₁' ih =>
      intro fuel₂ h hf1 hf2
      cases fuel₂ with
      | zero =>
          have hnb_le := numBlocks_le_states_length M h
          have hnb_eq : numBlocks M h = M.states.length := by omega
          dsimp only [cegarTraceFuel]
          have hbfs := abstractBFSModelCheck_spec M Bad h
          cases hres : abstractBFSModelCheck M Bad h with
          | none => rfl
          | some π =>
              rw [hres] at hbfs
              dsimp only
              have hchk := spurious_counterexample_eliminated M Bad h hbfs.1
              cases hfe : checkCounterexampleFeasible M Bad h π with
              | real τ => rfl
              | spuriousTransition i a b S_D S_B =>
                  rw [hfe] at hchk
                  have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
                  have hsucc := hchk.2.1
                  omega
              | spuriousBadSplit k a S_D S_B =>
                  rw [hfe] at hchk
                  have hle' := numBlocks_le_states_length M (refinePartition M h a S_D)
                  have hsucc := hchk.2.1
                  omega
              | invalidTrace => rfl
      | succ fuel₂' =>
          dsimp only [cegarTraceFuel]
          have hbfs := abstractBFSModelCheck_spec M Bad h
          cases hres : abstractBFSModelCheck M Bad h with
          | none => rfl
          | some π =>
              rw [hres] at hbfs
              dsimp only
              have hchk := spurious_counterexample_eliminated M Bad h hbfs.1
              cases hfe : checkCounterexampleFeasible M Bad h π with
              | real τ => rfl
              | spuriousTransition i a b S_D S_B =>
                  rw [hfe] at hchk
                  set h' := refinePartition M h a S_D
                  have hsucc' : numBlocks M h' = numBlocks M h + 1 := hchk.2.1
                  have hle' := numBlocks_le_states_length M h'
                  have hnb_le := numBlocks_le_states_length M h
                  have hsub := ih fuel₂' h' (by omega) (by omega)
                  dsimp only
                  rw [hsub]
              | spuriousBadSplit k a S_D S_B =>
                  rw [hfe] at hchk
                  set h' := refinePartition M h a S_D
                  have hsucc' : numBlocks M h' = numBlocks M h + 1 := hchk.2.1
                  have hle' := numBlocks_le_states_length M h'
                  have hnb_le := numBlocks_le_states_length M h
                  have hsub := ih fuel₂' h' (by omega) (by omega)
                  dsimp only
                  rw [hsub]
              | invalidTrace => rfl

/-- **Flagship Theorem 1 — Exact CEGAR Loop Guaranteed Termination & Soundness
(CGJLV 2000, Theorem 2):**
For every finite Kripke structure `M`, safety predicate `Bad`, and arbitrary initial
abstraction `h₀ : S → ℕ`:
1. `cegarTrace M Bad h₀` terminates in at most `|S| - |A₀|` (`M.states.length - numBlocks M h₀`)
   refinement rounds, with `finalBlocks = numBlocks M h₀ + refinements ≤ M.states.length`.
2. Any larger fuel `fuel ≥ M.states.length - numBlocks M h₀` produces the identical trace.
3. On `.verified`, there exists a refined partition `h_final` (`Refines h_final h₀`) whose
   existential quotient is safe, certifying `Safe M.toKripke (Bad · = true)`.
4. On `.counterexample τ`, `τ` is a valid concrete trace of `M` ending at a `Bad` state. -/
theorem cgjlv00_cegar_termination_and_soundness {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ) :
    let tr := cegarTrace M Bad h₀
    tr.refinements ≤ M.states.length - numBlocks M h₀ ∧
    tr.finalBlocks = numBlocks M h₀ + tr.refinements ∧
    tr.finalBlocks ≤ M.states.length ∧
    tr.eliminatedPaths.length = tr.refinements ∧
    (∀ fuel, M.states.length - numBlocks M h₀ ≤ fuel →
      cegarTraceFuel M Bad fuel h₀ = tr) ∧
    (match tr.result with
     | .verified =>
         ∃ h_final : S → ℕ,
           Refines h_final h₀ ∧
           numBlocks M h_final = tr.finalBlocks ∧
           Safe (existentialQuotient M.toKripke h_final)
             (abstractBad h_final (fun s => Bad s = true)) ∧
           Safe M.toKripke (fun s => Bad s = true)
     | .counterexample τ =>
         IsTrace M.toKripke τ ∧
         (∃ s, τ.getLast? = some s ∧ Bad s = true) ∧
         ¬ Safe M.toKripke (fun s => Bad s = true)) := by
  have hspec := cegarTraceFuel_spec M Bad (M.states.length - numBlocks M h₀) h₀ (Nat.le_refl _)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_, hspec.2.2.2.2⟩
  intro fuel hfuel
  exact cegarTraceFuel_indep M Bad fuel (M.states.length - numBlocks M h₀) h₀ hfuel (Nat.le_refl _)

/-- **Flagship Theorem 2 — Exact Bidirectional CEGAR Safety Decision
(`cegarLoop M Bad h₀ = .verified ↔ Safe M Bad`):**
Unconditionally for every finite Kripke structure `M`, safety predicate `Bad`, and arbitrary
initial abstraction `h₀ : S → ℕ`:
1. `cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)`.
2. `(∃ τ, cegarLoop M Bad h₀ = .counterexample τ) ↔ ¬ Safe M.toKripke (fun s => Bad s = true)`.
3. Every returned `.counterexample τ` is a genuine concrete trace of `M` ending in a `Bad` state. -/
theorem cgjlv00_cegar_exact_decision {S AP : Type} [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ) :
    (cegarLoop M Bad h₀ = .verified ↔ Safe M.toKripke (fun s => Bad s = true)) ∧
    ((∃ τ, cegarLoop M Bad h₀ = .counterexample τ) ↔
      ¬ Safe M.toKripke (fun s => Bad s = true)) ∧
    (∀ τ, cegarLoop M Bad h₀ = .counterexample τ →
      IsTrace M.toKripke τ ∧ ∃ s, τ.getLast? = some s ∧ Bad s = true) := by
  have hmain := (cgjlv00_cegar_termination_and_soundness M Bad h₀).2.2.2.2.2
  cases hres : cegarLoop M Bad h₀ with
  | verified =>
      have hres' : (cegarTrace M Bad h₀).result = .verified := hres
      rw [hres'] at hmain
      rcases hmain with ⟨_, _, _, _, hsafe⟩
      refine ⟨⟨fun _ => hsafe, fun _ => rfl⟩, ?_, ?_⟩
      · constructor
        · rintro ⟨τ, h0⟩; cases h0
        · intro hns; exact False.elim (hns hsafe)
      · intro τ h0; cases h0
  | counterexample τ =>
      have hres' : (cegarTrace M Bad h₀).result = .counterexample τ := hres
      rw [hres'] at hmain
      rcases hmain with ⟨htrace, hbad, hnsafe⟩
      refine ⟨⟨(fun h0 => nomatch h0), fun hs => False.elim (hnsafe hs)⟩, ?_, ?_⟩
      · exact ⟨fun _ => hnsafe, fun _ => ⟨τ, rfl⟩⟩
      · intro τ' hEq
        injection hEq with hτ
        subst hτ
        exact ⟨htrace, hbad⟩

/-- Corollary in `[Fintype S]` cardinality notation: CEGAR terminates in at most
`Fintype.card S - (Finset.univ.image h₀).card` refinement rounds. -/
theorem cgjlv00_cegar_fintype_round_bound {S AP : Type} [Fintype S] [DecidableEq S]
    (M : FinKripke S AP) (Bad : S → Bool) (h₀ : S → ℕ) :
    (cegarTrace M Bad h₀).refinements ≤ Fintype.card S - (Finset.univ.image h₀).card := by
  have h1 := (cgjlv00_cegar_termination_and_soundness M Bad h₀).1
  rw [states_length_eq_card M, numBlocks_eq_card_image M h₀] at h1
  exact h1

/-! ## Section 3: Flagship Theorem 3 — Sharpness & Concrete `rfl`/`decide` Execution Witnesses -/

/-! ### Part (a): Existential Abstraction Alone Is Incomplete (Safe 4-State Traffic-Light/Mutex) -/

/-- Safe 4-state traffic-light / mutual-exclusion system (`Fin 4`):
- `0 = (Red, Red)` (initial)
- `1 = (Green, Red)` (safe active state reachable from `0`, cycles back to `0`)
- `2 = (Fault, Green)` (unreachable fault-precondition state transitioning to collision `3`)
- `3 = (Green, Green)` (`Bad` collision state). -/
def trafficMutexSys : FinKripke (Fin 4) Unit :=
  FinKripke.ofFin
    (init := fun s => s == ⟨0, by decide⟩)
    (step := fun s t =>
      (s == ⟨0, by decide⟩ && t == ⟨1, by decide⟩) ||
      (s == ⟨1, by decide⟩ && t == ⟨0, by decide⟩) ||
      (s == ⟨2, by decide⟩ && t == ⟨3, by decide⟩))
    (label := fun s _ => s == ⟨3, by decide⟩)

/-- Safety violation predicate for `trafficMutexSys`: state `3` is a collision. -/
def trafficMutexBad (s : Fin 4) : Bool := s == ⟨3, by decide⟩

/-- Coarse label-respecting abstraction merging safe state `1` with unreachable state `2`:
`0 ↦ 0`, `1, 2 ↦ 1`, `3 ↦ 2`. -/
def trafficMutexCoarse : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

/-- `trafficMutexCoarse` respects the `Bad` predicate. -/
theorem trafficMutexCoarse_respectsBad :
    RespectsBad trafficMutexCoarse (fun s => trafficMutexBad s = true) := by
  unfold RespectsBad
  decide

/-- **Sharpness Part (a) — Existential Abstraction Incompleteness Witness:**
On the safe 4-state `trafficMutexSys`, the coarse `RespectsBad` existential quotient
`M_{trafficMutexCoarse}` fails safety (returning spurious counterexample `[0, 1, 2]`), yet CEGAR
splits block `1` into `{1}` vs. `{2}` in `1` refinement and certifies `.verified` (proving
concrete `Safe trafficMutexSys trafficMutexBad`) — all verified by `rfl`/`decide`! -/
theorem existential_abstraction_incomplete_witness :
    RespectsBad trafficMutexCoarse (fun s => trafficMutexBad s = true) ∧
    abstractBFSModelCheck trafficMutexSys trafficMutexBad trafficMutexCoarse = some [0, 1, 2] ∧
    ¬ Safe (existentialQuotient trafficMutexSys.toKripke trafficMutexCoarse)
        (abstractBad trafficMutexCoarse (fun s => trafficMutexBad s = true)) ∧
    IsSpuriousCounterexample trafficMutexSys trafficMutexBad trafficMutexCoarse [0, 1, 2] ∧
    cegarTrace trafficMutexSys trafficMutexBad trafficMutexCoarse =
      { result := .verified, refinements := 1, finalBlocks := 4, eliminatedPaths := [[0, 1, 2]] } ∧
    Safe trafficMutexSys.toKripke (fun s => trafficMutexBad s = true) := by
  have hbfs :
      abstractBFSModelCheck trafficMutexSys trafficMutexBad trafficMutexCoarse = some [0, 1, 2] :=
    by decide
  have htrace :
      cegarTrace trafficMutexSys trafficMutexBad trafficMutexCoarse =
        { result := .verified, refinements := 1, finalBlocks := 4,
          eliminatedPaths := [[0, 1, 2]] } := by
    decide
  have hloop : cegarLoop trafficMutexSys trafficMutexBad trafficMutexCoarse = .verified := by
    simp [cegarLoop, htrace]
  have hsafe : Safe trafficMutexSys.toKripke (fun s => trafficMutexBad s = true) :=
    (cgjlv00_cegar_exact_decision trafficMutexSys trafficMutexBad trafficMutexCoarse).1.mp hloop
  have hnot_abs_safe :
      ¬ Safe (existentialQuotient trafficMutexSys.toKripke trafficMutexCoarse)
          (abstractBad trafficMutexCoarse (fun s => trafficMutexBad s = true)) := by
    intro h0
    have hnone := (abstractBFSModelCheck_none_iff_safe trafficMutexSys trafficMutexBad
      trafficMutexCoarse).mpr h0
    rw [hbfs] at hnone
    cases hnone
  have hcex : IsAbstractCounterexample trafficMutexSys trafficMutexBad trafficMutexCoarse
      [0, 1, 2] := by
    have hs := abstractBFSModelCheck_spec trafficMutexSys trafficMutexBad trafficMutexCoarse
    rw [hbfs] at hs
    exact hs.1
  have hspur : IsSpuriousCounterexample trafficMutexSys trafficMutexBad trafficMutexCoarse
      [0, 1, 2] := by
    refine ⟨hcex, ?_⟩
    rintro ⟨τ, ⟨htr, _⟩, s, hlast, hsbad⟩
    exact hsafe s ⟨τ, htr, hlast⟩ hsbad
  exact ⟨trafficMutexCoarse_respectsBad, hbfs, hnot_abs_safe, hspur, htrace, hsafe⟩

/-! ### Part (b): Naive Non-Splitting Refinement Fails to Eliminate Spurious Counterexamples -/

/-- **General Non-Progress Theorem (Unseparated Dead-End/Bad States Preserve Spurious Edges):**
If an abstraction `h'` fails to separate a dead-end state `s_D` from a bad-transition state
`s_B` (`h' s_D = h' s_B`, where `M.step s_B t = true`), then `M_{h'}` still contains the
abstract transition from `h' s_D` to `h' t`. -/
theorem naive_unseparated_preserves_edge {S AP : Type}
    (M : FinKripke S AP) (h' : S → ℕ) {s_D s_B t : S}
    (hmerge : h' s_D = h' s_B) (hstep : M.step s_B t = true) :
    (existentialQuotient M.toKripke h').step (h' s_D) (h' t) :=
  ⟨s_B, t, hmerge.symm, rfl, hstep⟩

/-- **General Non-Progress Theorem (Refinement Leaving Path Blocks Unsplit Preserves Spurious
Counterexamples):**
If `h'` refines `h` without altering block assignments on states belonging to any block in `π`
(`∀ s, h s ∈ π → h' s = h s`), then any spurious counterexample `π` in `M_h` remains a spurious
counterexample in `M_{h'}`. -/
theorem naive_refinement_preserves_spurious {S AP : Type}
    (M : FinKripke S AP) (Bad : S → Bool) (h h' : S → ℕ) {π : List ℕ}
    (href : Refines h' h)
    (hfix : ∀ s, h s ∈ π → h' s = h s)
    (hspur : IsSpuriousCounterexample M Bad h π) :
    IsSpuriousCounterexample M Bad h' π := by
  have hpath' : ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ π) →
      IsPath (existentialQuotient M.toKripke h) l →
      IsPath (existentialQuotient M.toKripke h') l := by
    intro l
    induction l with
    | nil => intro _ hp; exact False.elim hp
    | cons a rest ih =>
        intro hsub hp
        cases rest with
        | nil => trivial
        | cons b rest' =>
            rcases hp.1 with ⟨s, t, hs, ht, hst⟩
            have hsa : h' s = a := by rw [hfix s (by rw [hs]; exact hsub a List.mem_cons_self), hs]
            have htb : h' t = b := by
              rw [hfix t (by rw [ht]; exact hsub b (List.mem_cons_of_mem _ List.mem_cons_self)), ht]
            exact ⟨⟨s, t, hsa, htb, hst⟩, ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hp.2⟩
  have htrace' : IsTrace (existentialQuotient M.toKripke h') π := by
    cases π with
    | nil => exact False.elim hspur.1.1
    | cons a₀ rest =>
        rcases hspur.1.1.1 with ⟨s₀, hs₀, hinit₀⟩
        have hs₀' : h' s₀ = a₀ := by
          rw [hfix s₀ (by rw [hs₀]; exact List.mem_cons_self), hs₀]
        exact ⟨⟨s₀, hs₀', hinit₀⟩, hpath' (fun _ hx => hx) hspur.1.1.2⟩
  have hbad' : ∃ a, π.getLast? = some a ∧ absBad M Bad h' a = true := by
    rcases hspur.1.2 with ⟨a, hlast, habad⟩
    rcases (absBad_eq_true_iff M Bad h a).mp habad with ⟨s, hs, hsbad⟩
    have ha_mem : a ∈ π := List.mem_of_getLast? hlast
    have hs' : h' s = a := by rw [hfix s (by rw [hs]; exact ha_mem), hs]
    exact ⟨a, hlast, (absBad_eq_true_iff M Bad h' a).mpr ⟨s, hs', hsbad⟩⟩
  refine ⟨⟨htrace', hbad'⟩, ?_⟩
  rintro ⟨τ, ⟨hτ_tr, hτ_map⟩, s, hlast, hsbad⟩
  apply hspur.2
  rcases href with ⟨proj, hproj⟩
  have hτ_map_h : τ.map h = π := by
    have hmap_len : τ.length = π.length := by
      have := congrArg List.length hτ_map
      simpa using this
    apply List.ext_getElem (by simp [hmap_len])
    intro j hj1 hj2
    rw [List.getElem_map]
    have hget' : h' (τ[j]'(by omega)) = π[j]'hj2 := by
      have hg : (τ.map h')[j]'(by simp [hmap_len]; exact hj2) = π[j]'hj2 := by simp [hτ_map]
      simpa [List.getElem_map] using hg
    have hmem_pi : π[j]'hj2 ∈ π := List.getElem_mem hj2
    -- Since `h'` refines `h`, check `h (τ[j])`: wait: could `h (τ[j]) ≠ π[j]`?
    -- If `h (τ[j]) ∈ π`, then `h' (τ[j]) = h (τ[j])`, so `h (τ[j]) = π[j]`.
    -- What if `h (τ[j]) ∉ π`? Then `proj (h' (τ[j])) = h (τ[j])`!
    -- Wait: we ALSO know `∃ u, h u = π[j]` (from `hspur.1.1`) and `h u ∈ π`, so `h' u = π[j]`,
    -- hence `proj (π[j]) = proj (h' u) = h u = π[j]`!
    -- Therefore `h (τ[j]) = proj (h' (τ[j])) = proj (π[j]) = π[j]`!
    have hex_u : ∃ u : S, h u = π[j]'hj2 := by
      cases j with
      | zero =>
          cases π with
          | nil => simp at hj2
          | cons a₀ rest =>
              rcases hspur.1.1.1 with ⟨u, hu, _⟩
              exact ⟨u, hu⟩
      | succ j' =>
          have hpath_h : IsPath (existentialQuotient M.toKripke h) π := by
            cases π with
            | nil => exact False.elim hspur.1.1
            | cons _ _ => exact hspur.1.1.2
          rcases hpath_h.step_at j' hj2 with ⟨_, u, _, hu, _⟩
          exact ⟨u, hu⟩
    rcases hex_u with ⟨u, hu⟩
    have hu' : h' u = π[j]'hj2 := by rw [hfix u (by rw [hu]; exact hmem_pi), hu]
    calc h (τ[j]'(by omega))
        = proj (h' (τ[j]'(by omega))) := (hproj _).symm
      _ = proj (π[j]'hj2) := by rw [hget']
      _ = proj (h' u) := by rw [hu']
      _ = h u := hproj u
      _ = π[j]'hj2 := hu
  exact ⟨τ, ⟨hτ_tr, hτ_map_h⟩, s, hlast, hsbad⟩

/-- Safe 5-state Kripke system (`Fin 5`) extending `trafficMutexSys` with two unreachable
irrelevant states `3, 4` in a separate block, demonstrating naive non-splitting refinement. -/
def naiveSplitSys : FinKripke (Fin 5) Unit :=
  FinKripke.ofFin
    (init := fun s => s == ⟨0, by decide⟩)
    (step := fun s t =>
      (s == ⟨0, by decide⟩ && t == ⟨1, by decide⟩) ||
      (s == ⟨2, by decide⟩ && t == ⟨3, by decide⟩))
    (label := fun s _ => s == ⟨3, by decide⟩)

/-- Bad-state predicate for `naiveSplitSys`: state `3` is bad. -/
def naiveSplitBad (s : Fin 5) : Bool := s == ⟨3, by decide⟩

/-- Initial coarse abstraction on `naiveSplitSys` (`0 ↦ 0`; `1, 2 ↦ 1`; `3 ↦ 2`; `4 ↦ 3`). -/
def naiveSplitH0 : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3

/-- Naive non-splitting refinement that leaves the failure block `1 = {1, 2}` intact and only
relabels/splits outside the spurious trace `[0, 1, 2]` (moving `4` to block `4`, or splitting
an unrelated 2-state block). Here we use a 6-state variant `naiveSplit6Sys` so the naive
refinement strictly increases `numBlocks` from `4` to `5` while keeping `[0, 1, 2]` spurious! -/
def naiveSplit6Sys : FinKripke (Fin 6) Unit :=
  FinKripke.ofFin
    (init := fun s => s == ⟨0, by decide⟩)
    (step := fun s t =>
      (s == ⟨0, by decide⟩ && t == ⟨1, by decide⟩) ||
      (s == ⟨2, by decide⟩ && t == ⟨3, by decide⟩))
    (label := fun s _ => s == ⟨3, by decide⟩)

/-- Bad-state predicate for `naiveSplit6Sys`: state `3` is bad. -/
def naiveSplit6Bad (s : Fin 6) : Bool := s == ⟨3, by decide⟩

/-- Coarse 4-block abstraction on `naiveSplit6Sys`: `{0}`, `{1, 2}`, `{3}`, `{4, 5}`. -/
def naiveSplit6Coarse : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3

/-- Naive refinement splitting the irrelevant block `{4, 5}` into `{4}` and `{5}` while leaving
the failure block `{1, 2}` unsplit (`numBlocks` increases `4 → 5`, yet `[0, 1, 2]` remains
a valid spurious counterexample!). -/
def naiveSplit6Wrong : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4

/-- **Sharpness Part (b) — Naive Non-Splitting Refinement Concrete Witness:**
Splitting the irrelevant block `{4, 5}` strictly refines `naiveSplit6Coarse` and increases
`numBlocks` from `4` to `5`, yet fails to eliminate the spurious counterexample `[0, 1, 2]`! -/
theorem naive_refinement_failure_witness :
    Refines naiveSplit6Wrong naiveSplit6Coarse ∧
    numBlocks naiveSplit6Sys naiveSplit6Coarse = 4 ∧
    numBlocks naiveSplit6Sys naiveSplit6Wrong = 5 ∧
    abstractBFSModelCheck naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse = some [0, 1, 2] ∧
    abstractBFSModelCheck naiveSplit6Sys naiveSplit6Bad naiveSplit6Wrong = some [0, 1, 2] ∧
    IsSpuriousCounterexample naiveSplit6Sys naiveSplit6Bad naiveSplit6Wrong [0, 1, 2] := by
  have href : Refines naiveSplit6Wrong naiveSplit6Coarse := by
    refine ⟨fun a => if a = 4 then 3 else a, ?_⟩
    decide
  have hnb0 : numBlocks naiveSplit6Sys naiveSplit6Coarse = 4 := by decide
  have hnb1 : numBlocks naiveSplit6Sys naiveSplit6Wrong = 5 := by decide
  have hbfs0 : abstractBFSModelCheck naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse =
      some [0, 1, 2] := by decide
  have hbfs1 : abstractBFSModelCheck naiveSplit6Sys naiveSplit6Bad naiveSplit6Wrong =
      some [0, 1, 2] := by decide
  have hsafe : Safe naiveSplit6Sys.toKripke (fun s => naiveSplit6Bad s = true) :=
    (cgjlv00_cegar_exact_decision naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse).1.mp (by decide)
  have hcex0 : IsAbstractCounterexample naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse
      [0, 1, 2] := by
    have hs := abstractBFSModelCheck_spec naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse
    rw [hbfs0] at hs
    exact hs.1
  have hspur0 : IsSpuriousCounterexample naiveSplit6Sys naiveSplit6Bad naiveSplit6Coarse
      [0, 1, 2] := by
    refine ⟨hcex0, ?_⟩
    rintro ⟨τ, ⟨htr, _⟩, s, hlast, hsbad⟩
    exact hsafe s ⟨τ, htr, hlast⟩ hsbad
  have hfix : ∀ s : Fin 6, naiveSplit6Coarse s ∈ ([0, 1, 2] : List ℕ) →
      naiveSplit6Wrong s = naiveSplit6Coarse s := by
    decide
  have hspur1 := naive_refinement_preserves_spurious naiveSplit6Sys naiveSplit6Bad
    naiveSplit6Coarse naiveSplit6Wrong href hfix hspur0
  exact ⟨href, hnb0, hnb1, hbfs0, hbfs1, hspur1⟩

/-! ### Part (c): Multi-Round `rfl`/`decide` CEGAR Convergence Witnesses -/

/-- Safe 6-state system (`Fin 6`) requiring **exactly 2 CEGAR refinements** to certify safety:
- Concrete edges: `0 → 1`, `1 → 3`, `2 → 5`, `4 → 5`.
- Reachable concrete states from `0`: `{0, 1, 3}` (none is `Bad = {5}`). -/
def twoRoundSafeSys : FinKripke (Fin 6) Unit :=
  FinKripke.ofFin
    (init := fun s => s == ⟨0, by decide⟩)
    (step := fun s t =>
      (s == ⟨0, by decide⟩ && t == ⟨1, by decide⟩) ||
      (s == ⟨1, by decide⟩ && t == ⟨3, by decide⟩) ||
      (s == ⟨2, by decide⟩ && t == ⟨5, by decide⟩) ||
      (s == ⟨4, by decide⟩ && t == ⟨5, by decide⟩))
    (label := fun s _ => s == ⟨5, by decide⟩)

/-- Bad-state predicate for `twoRoundSafeSys`: state `5`. -/
def twoRoundSafeBad (s : Fin 6) : Bool := s == ⟨5, by decide⟩

/-- Initial 4-block `RespectsBad` abstraction on `twoRoundSafeSys`:
`0 ↦ 0`, `{1, 2} ↦ 1`, `{3, 4} ↦ 2`, `5 ↦ 3`. -/
def twoRoundSafeH0 : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3

/-- **Sharpness Part (c1) — 2-Refinement `Verified` CEGAR Execution Witness (`rfl`/`decide`):**
On `twoRoundSafeSys` starting from `twoRoundSafeH0` (`4` blocks):
- Round 0 eliminates spurious counterexample `[0, 1, 3]` by splitting block `1` into `{1}` vs `{2}`.
- Round 1 eliminates spurious counterexample `[0, 1, 2, 3]` by splitting block `2` into `{3}` vs `{4}`.
- Round 2 proves abstract safety on the 6-block refined quotient and returns `.verified`,
  certifying concrete `Safe twoRoundSafeSys twoRoundSafeBad`! -/
theorem cegar_two_round_verified_witness :
    numBlocks twoRoundSafeSys twoRoundSafeH0 = 4 ∧
    cegarTrace twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 =
      { result := .verified
        refinements := 2
        finalBlocks := 6
        eliminatedPaths := [[0, 1, 3], [0, 1, 2, 3]] } ∧
    cegarLoop twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 = .verified ∧
    Safe twoRoundSafeSys.toKripke (fun s => twoRoundSafeBad s = true) := by
  have hnb : numBlocks twoRoundSafeSys twoRoundSafeH0 = 4 := by decide
  have htr : cegarTrace twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 =
      { result := .verified
        refinements := 2
        finalBlocks := 6
        eliminatedPaths := [[0, 1, 3], [0, 1, 2, 3]] } := by
    decide
  have hloop : cegarLoop twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 = .verified := by
    simp [cegarLoop, htr]
  have hsafe := (cgjlv00_cegar_exact_decision twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0).1.mp
    hloop
  exact ⟨hnb, htr, hloop, hsafe⟩

/-- Safety-violating 5-state system (`Fin 5`) with a shorter spurious shortcut and a longer real bug:
- Concrete edges: `0 → 1`, `2 → 4` (spurious shortcut when `{1, 2}` merged), `1 → 3`, `3 → 4`
  (real 3-step bug `[0, 1, 3, 4]`). -/
def spuriousThenBugSys : FinKripke (Fin 5) Unit :=
  FinKripke.ofFin
    (init := fun s => s == ⟨0, by decide⟩)
    (step := fun s t =>
      (s == ⟨0, by decide⟩ && t == ⟨1, by decide⟩) ||
      (s == ⟨2, by decide⟩ && t == ⟨4, by decide⟩) ||
      (s == ⟨1, by decide⟩ && t == ⟨3, by decide⟩) ||
      (s == ⟨3, by decide⟩ && t == ⟨4, by decide⟩))
    (label := fun s _ => s == ⟨4, by decide⟩)

/-- Bad-state predicate for `spuriousThenBugSys`: state `4`. -/
def spuriousThenBugBad (s : Fin 5) : Bool := s == ⟨4, by decide⟩

/-- Initial 4-block `RespectsBad` abstraction on `spuriousThenBugSys`:
`0 ↦ 0`, `{1, 2} ↦ 1`, `3 ↦ 2`, `4 ↦ 3`. -/
def spuriousThenBugH0 : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3

/-- Canonical expected concrete counterexample trace `[0, 1, 3, 4]` for `spuriousThenBugSys`. -/
def spuriousThenBugWitnessTrace : List (Fin 5) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]

/-- **Sharpness Part (c2) — Spurious-Then-Real-Bug CEGAR Witness (`rfl`/`decide`):**
On `spuriousThenBugSys` starting from `spuriousThenBugH0` (`4` blocks):
- Round 0 discovers and eliminates the shorter spurious abstract counterexample `[0, 1, 3]`,
  splitting block `1` into `{1}` vs. `{2}`.
- Round 1 discovers the real bug `[0, 1, 2, 3]` and reconstructs the exact concrete trace
  `[0, 1, 3, 4]`, proving `¬ Safe spuriousThenBugSys spuriousThenBugBad`! -/
theorem cegar_spurious_then_real_bug_witness :
    numBlocks spuriousThenBugSys spuriousThenBugH0 = 4 ∧
    cegarTrace spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
      { result := .counterexample spuriousThenBugWitnessTrace
        refinements := 1
        finalBlocks := 5
        eliminatedPaths := [[0, 1, 3]] } ∧
    cegarLoop spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
      .counterexample spuriousThenBugWitnessTrace ∧
    IsTrace spuriousThenBugSys.toKripke spuriousThenBugWitnessTrace ∧
    ¬ Safe spuriousThenBugSys.toKripke (fun s => spuriousThenBugBad s = true) := by
  have hnb : numBlocks spuriousThenBugSys spuriousThenBugH0 = 4 := by decide
  have htr : cegarTrace spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
      { result := .counterexample spuriousThenBugWitnessTrace
        refinements := 1
        finalBlocks := 5
        eliminatedPaths := [[0, 1, 3]] } := by
    decide
  have hloop : cegarLoop spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
      .counterexample spuriousThenBugWitnessTrace := by
    simp [cegarLoop, htr]
  have hdec := cgjlv00_cegar_exact_decision spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0
  have hvalid := hdec.2.2 spuriousThenBugWitnessTrace hloop
  have hnsafe := hdec.2.1.mp ⟨spuriousThenBugWitnessTrace, hloop⟩
  exact ⟨hnb, htr, hloop, hvalid.1, hnsafe⟩

/-- **Flagship Theorem 3 — Combined Sharpness & Multi-Round Convergence Synthesis:**
Packages (a) existential-abstraction incompleteness on `trafficMutexSys`, (b) naive non-splitting
refinement failure on `naiveSplit6Sys`, and (c) multi-round kernel-evaluated CEGAR execution
witnesses converging both to `.verified` (2 refinements) and to `.counterexample` (after
eliminating a spurious path). -/
theorem cgjlv00_sharpness_and_concrete_witnesses :
    (¬ Safe (existentialQuotient trafficMutexSys.toKripke trafficMutexCoarse)
        (abstractBad trafficMutexCoarse (fun s => trafficMutexBad s = true)) ∧
     Safe trafficMutexSys.toKripke (fun s => trafficMutexBad s = true)) ∧
    (Refines naiveSplit6Wrong naiveSplit6Coarse ∧
     numBlocks naiveSplit6Sys naiveSplit6Wrong = 5 ∧
     IsSpuriousCounterexample naiveSplit6Sys naiveSplit6Bad naiveSplit6Wrong [0, 1, 2]) ∧
    ((cegarTrace twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0).refinements = 2 ∧
     cegarLoop twoRoundSafeSys twoRoundSafeBad twoRoundSafeH0 = .verified ∧
     Safe twoRoundSafeSys.toKripke (fun s => twoRoundSafeBad s = true)) ∧
    ((cegarTrace spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0).refinements = 1 ∧
     cegarLoop spuriousThenBugSys spuriousThenBugBad spuriousThenBugH0 =
       .counterexample spuriousThenBugWitnessTrace ∧
     ¬ Safe spuriousThenBugSys.toKripke (fun s => spuriousThenBugBad s = true)) :=
  ⟨⟨existential_abstraction_incomplete_witness.2.2.1,
    existential_abstraction_incomplete_witness.2.2.2.2.2⟩,
   ⟨naive_refinement_failure_witness.1,
    naive_refinement_failure_witness.2.2.1,
    naive_refinement_failure_witness.2.2.2.2.2⟩,
   ⟨by rw [cegar_two_round_verified_witness.2.1],
    cegar_two_round_verified_witness.2.2.1,
    cegar_two_round_verified_witness.2.2.2⟩,
   ⟨by rw [cegar_spurious_then_real_bug_witness.2.1],
    cegar_spurious_then_real_bug_witness.2.2.1,
    cegar_spurious_then_real_bug_witness.2.2.2.2⟩⟩

end PNP.CGJLV00CEGARTerminationSoundnessTheorem
