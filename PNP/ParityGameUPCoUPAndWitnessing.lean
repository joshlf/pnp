/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteSearch

/-!
# Finite Parity Games, Zielonka Positional Determinacy, & Jurdziński `UP ∩ coUP` Progress Measures

This module formalizes finite two-player parity games, Włodzimierz Zielonka's (*Theoret. Comput.
Sci.* 200(1–2):135–183, 1998) finite attractor induction for memoryless (positional) determinacy,
and Marcin Jurdziński's (*Inform. Process. Lett.* 68(3):119–124, 1998; *STACS* 2000) small progress
measures characterizing parity-game winners in `NP ∩ coNP` and `UP ∩ coUP`:

1. **Section 1 — Finite Parity Games (`ParityGame V P`), Positional Strategies, & First-Repetition
   Semantics:**
   - Defines sinkless finite arenas `ParityGame V P` over vertices `Fin V` (`owner = false` for
     Even $V_0$, `owner = true` for Odd $V_1$) and priorities `prio : Fin V → Fin (P + 1)`.
   - Defines positional strategies `EvenPosStrat V` / `OddPosStrat V`, decidable first-repetition
     lasso winner `evenWinsFirstRep`, and full reachable-cycle winning predicates `EvenWinsFrom`
     and `OddWinsFrom` (winning against all arbitrary counter-plays), proving mutual exclusion
     (`evenWinsFrom_not_oddWinsFrom`), agreement with first-repetition play
     (`evenWinningStrat_wins_firstRep`), and priority-shifted duality (`ParityGame.dual`).
2. **Section 2 — Finite Attractors & Zielonka Positional Determinacy:**
   - Defines monotone finite attractor iteration `attractor`, subarena preservation
     `subarena_diff_attractor`, and strict attractor-rank descent `attrStrat_rank_lt`.
   - Implements Zielonka's computable recursive partition solver `zielonkaSolve` by induction on
     active vertex count and proves **`parityGame_positional_determinacy`**.
3. **Section 3 — Jurdziński Small Progress Measures (`NP ∩ coNP` & Canonical `UP ∩ coUP`):**
   - Defines bounded Jurdziński progress tuples, truncated priority comparisons `pmEdgeOk`,
     and computable local progress-measure checkers `isEvenProgressMeasure` and
     `isOddProgressMeasure`.
   - Proves **`parityGame_evenWins_iff_progressMeasure`** and
     **`parityGame_oddWins_iff_progressMeasure`**, together with monotone Kleene–Tarski value
     iteration (`jurdzinskiLift`) to the **unique canonical least progress measure**
     (`leastEvenProgressMeasure_unique`, `parityGame_up_inter_coup_canonical_witness`).

## References

- W. Zielonka, *Infinite games on finitely coloured graphs with applications to automata on
  infinite trees*, Theoretical Computer Science 200(1–2), 135–183 (1998).
- M. Jurdziński, *Deciding the winner in parity games is in `UP ∩ co-UP`*, Information Processing
  Letters 68(3), 119–124 (1998).
- M. Jurdziński, *Small progress measures for solving parity games*, STACS 2000, LNCS 1770,
  290–301 (2000).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ParityGameUPCoUPAndWitnessing

private theorem pg_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem pg_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ## Section 1: Finite Parity Games, Positional Strategies, & First-Repetition Winner -/

/-- Finite sinkless two-player parity game over `V` vertices (`Fin V`) and priorities in
`0, 1, ..., P` (`Fin (P + 1)`):
- `owner v = false` means vertex `v` belongs to Player 0 (Even, $V_0$),
- `owner v = true` means vertex `v` belongs to Player 1 (Odd, $V_1$),
- `prio v` assigns priority $\Omega(v) \in \{0, \dots, P\}$,
- `adj v u = true` encodes a directed move $v \to u$, with at least one outgoing edge per vertex. -/
structure ParityGame (V P : Nat) where
  -- Vertex partition (`false` = Even $V_0$, `true` = Odd $V_1$).
  owner : Fin V → Bool
  -- Priority map $\Omega : \text{Fin } V \to \text{Fin } (P + 1)$.
  prio : Fin V → Fin (P + 1)
  -- Directed transition matrix.
  adj : Fin V → Fin V → Bool
  -- Sinkless arena condition: every vertex has at least one legal successor.
  has_succ : ∀ v : Fin V, ∃ u : Fin V, adj v u = true

/-- Positional (memoryless) strategy for Even ($V_0$). -/
abbrev EvenPosStrat (V : Nat) := Fin V → Fin V

/-- Positional (memoryless) strategy for Odd ($V_1$). -/
abbrev OddPosStrat (V : Nat) := Fin V → Fin V

/-- Validity of an Even positional strategy: every Even vertex chooses a legal outgoing edge. -/
def ValidEvenStrat {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V) : Prop :=
  ∀ v : Fin V, G.owner v = false → G.adj v (σ₀ v) = true

/-- Validity of an Odd positional strategy: every Odd vertex chooses a legal outgoing edge. -/
def ValidOddStrat {V P : Nat} (G : ParityGame V P) (σ₁ : OddPosStrat V) : Prop :=
  ∀ v : Fin V, G.owner v = true → G.adj v (σ₁ v) = true

/-- Computable Boolean checker for `ValidEvenStrat`. -/
def isValidEvenStrat {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V) : Bool :=
  (List.finRange V).all fun v => G.owner v || G.adj v (σ₀ v)

/-- Computable Boolean checker for `ValidOddStrat`. -/
def isValidOddStrat {V P : Nat} (G : ParityGame V P) (σ₁ : OddPosStrat V) : Bool :=
  (List.finRange V).all fun v => !(G.owner v) || G.adj v (σ₁ v)

/-- Single-step transition determined jointly by positional strategies `(σ₀, σ₁)`. -/
def stepBoth {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V) (σ₁ : OddPosStrat V)
    (v : Fin V) : Fin V :=
  if G.owner v == false then σ₀ v else σ₁ v

/-- Drop prefix of a list strictly before the first occurrence of `target`. -/
def dropUntilVertex {V : Nat} (target : Fin V) : List (Fin V) → List (Fin V)
  | [] => []
  | x :: xs => if x = target then x :: xs else dropUntilVertex target xs

/-- Maximum priority appearing in a vertex list (`0` on `[]`). -/
def maxPrioList {V P : Nat} (G : ParityGame V P) : List (Fin V) → Nat
  | [] => 0
  | v :: vs => max (G.prio v).val (maxPrioList G vs)

/-- Trace `stepBoth G σ₀ σ₁` until the first repeated vertex (bounded by `fuel` steps), returning
the detected cycle segment `[v_rep, ..., v_last]`. -/
def firstRepCycleAux {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V)
    (σ₁ : OddPosStrat V) : Nat → List (Fin V) → Fin V → List (Fin V)
  | 0, hist, cur => dropUntilVertex cur hist
  | fuel + 1, hist, cur =>
      if cur ∈ hist then dropUntilVertex cur hist
      else firstRepCycleAux G σ₀ σ₁ fuel (hist ++ [cur]) (stepBoth G σ₀ σ₁ cur)

/-- Decidable finite first-repetition winner predicate (`true` iff the cycle formed at the first
vertex repetition from `v₀` under `(σ₀, σ₁)` has even maximum priority). -/
def evenWinsFirstRep {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V)
    (σ₁ : OddPosStrat V) (v₀ : Fin V) : Bool :=
  let cyc := firstRepCycleAux G σ₀ σ₁ (V + 1) [] v₀
  maxPrioList G cyc % 2 == 0

/-- Subgraph edges allowed when Even commits to positional strategy `σ₀`. -/
def evenSubgraphEdge {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V)
    (v u : Fin V) : Bool :=
  if G.owner v == false then decide (u = σ₀ v) else G.adj v u

/-- Subgraph edges allowed when Odd commits to positional strategy `σ₁`. -/
def oddSubgraphEdge {V P : Nat} (G : ParityGame V P) (σ₁ : OddPosStrat V)
    (v u : Fin V) : Bool :=
  if G.owner v == true then decide (u = σ₁ v) else G.adj v u

/-- Directed walk `u = x_0 → x_1 → ... → x_k = v` along edge relation `E`, recording the sequence
`[x_1, ..., x_k]` of stepped-into vertices. -/
def IsWalk {V : Nat} (E : Fin V → Fin V → Bool) : List (Fin V) → Fin V → Fin V → Prop
  | [], u, v => u = v
  | w :: ws, u, v => E u w = true ∧ IsWalk E ws w v

/-- Concatenation of two directed walks in `E`. -/
theorem IsWalk.append {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a b c : Fin V},
      IsWalk E l₁ a b → IsWalk E l₂ b c → IsWalk E (l₁ ++ l₂) a c
  | [], _, _, _, _, rfl, h2 => h2
  | _ :: _, _, _, _, _, ⟨he, h1⟩, h2 => ⟨he, IsWalk.append h1 h2⟩

/-- Monotonicity of `IsWalk` with respect to edge inclusion. -/
theorem IsWalk.mono {V : Nat} {E₁ E₂ : Fin V → Fin V → Bool}
    (hsub : ∀ u v, E₁ u v = true → E₂ u v = true) :
    ∀ {l : List (Fin V)} {a b : Fin V}, IsWalk E₁ l a b → IsWalk E₂ l a b
  | [], _, _, h => h
  | _ :: _, _, _, ⟨he, hr⟩ => ⟨hsub _ _ he, IsWalk.mono hsub hr⟩

private theorem pg_isWalk_split {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a c : Fin V},
      IsWalk E (l₁ ++ l₂) a c → ∃ b : Fin V, IsWalk E l₁ a b ∧ IsWalk E l₂ b c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | w :: ws, _, _, _, ⟨he, hr⟩ => by
      obtain ⟨b, h1, h2⟩ := pg_isWalk_split hr
      exact ⟨b, ⟨he, h1⟩, h2⟩

private theorem pg_isWalk_snoc_end {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {ys : List (Fin V)} {w a b : Fin V},
      IsWalk E (ys ++ [w]) a b → w = b
  | [], _, _, _, ⟨_, h⟩ => h
  | _ :: _, _, _, _, ⟨_, hr⟩ => pg_isWalk_snoc_end hr

private theorem pg_isWalk_end_mem {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V}, l ≠ [] → IsWalk E l a b → b ∈ l
  | [], _, _, hne, _ => False.elim (hne rfl)
  | [w], _, _, _, ⟨_, rfl⟩ => List.mem_cons_self
  | w :: u :: us, _, _, _, ⟨_, hr⟩ =>
      List.mem_cons_of_mem w (pg_isWalk_end_mem (List.cons_ne_nil u us) hr)

/-- Even positional strategy `σ₀` is winning from `v₀` if `σ₀` is valid and every non-empty closed
walk `w → ... → w` reachable from `v₀` in `evenSubgraphEdge G σ₀` has even maximum priority. -/
def IsEvenWinningStratFrom {V P : Nat} (G : ParityGame V P) (σ₀ : EvenPosStrat V)
    (v₀ : Fin V) : Prop :=
  ValidEvenStrat G σ₀ ∧
  ∀ (stem cyc : List (Fin V)) (w : Fin V),
    IsWalk (evenSubgraphEdge G σ₀) stem v₀ w →
    cyc ≠ [] →
    IsWalk (evenSubgraphEdge G σ₀) cyc w w →
    maxPrioList G cyc % 2 = 0

/-- Odd positional strategy `σ₁` is winning from `v₀` if `σ₁` is valid and every non-empty closed
walk `w → ... → w` reachable from `v₀` in `oddSubgraphEdge G σ₁` has odd maximum priority. -/
def IsOddWinningStratFrom {V P : Nat} (G : ParityGame V P) (σ₁ : OddPosStrat V)
    (v₀ : Fin V) : Prop :=
  ValidOddStrat G σ₁ ∧
  ∀ (stem cyc : List (Fin V)) (w : Fin V),
    IsWalk (oddSubgraphEdge G σ₁) stem v₀ w →
    cyc ≠ [] →
    IsWalk (oddSubgraphEdge G σ₁) cyc w w →
    maxPrioList G cyc % 2 = 1

/-- Even has a memoryless winning strategy from `v₀`. -/
def EvenWinsFrom {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) : Prop :=
  ∃ σ₀ : EvenPosStrat V, IsEvenWinningStratFrom G σ₀ v₀

/-- Odd has a memoryless winning strategy from `v₀`. -/
def OddWinsFrom {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) : Prop :=
  ∃ σ₁ : OddPosStrat V, IsOddWinningStratFrom G σ₁ v₀

private theorem pg_nodup_nat_lt_len_le :
    ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, l, _, hlt => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact False.elim (Nat.not_lt_zero a (hlt a List.mem_cons_self))
  | N + 1, l, hnd, hlt => by
      refine if hmem : N ∈ l then ?_ else ?_
      · let l' := l.filter (fun x => decide (x ≠ N))
        have hnd' : l'.Nodup := by
          dsimp only [l']
          clear hmem hlt
          induction l with
          | nil => exact List.nodup_nil
          | cons a ls ih =>
              obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
              refine if haN : a = N then ?_ else ?_
              · subst haN
                simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons,
                  Bool.false_eq_true, ↓reduceIte]
                exact ih hls
              · rw [List.filter_cons, pg_ite_pos (decide_eq_true haN)]
                exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih hls⟩
        have hlt' : ∀ x ∈ l', x < N := by
          intro x hx
          obtain ⟨hxin, hxne⟩ := List.mem_filter.mp hx
          have h1 := hlt x hxin
          have h2 : x ≠ N := of_decide_eq_true hxne
          omega
        have hlenEq : l'.length + 1 = l.length := by
          dsimp only [l']
          clear hlt hnd' hlt'
          induction l with
          | nil => cases hmem
          | cons a ls ih =>
              obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
              refine if haN : a = N then ?_ else ?_
              · subst haN
                have hsame : ls.filter (fun x => decide (x ≠ a)) = ls := by
                  clear hmem ih hls hnd
                  induction ls with
                  | nil => rfl
                  | cons b bs ihb =>
                      have hb : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
                      rw [List.filter_cons, pg_ite_pos (decide_eq_true hb)]
                      exact congrArg (b :: ·) (ihb (fun hm => ha (List.mem_cons_of_mem _ hm)))
                simp only [ne_eq, not_true_eq_false, decide_false, List.filter_cons,
                  Bool.false_eq_true, ↓reduceIte, hsame, List.length_cons]
              · have hm' : N ∈ ls := (List.mem_cons.mp hmem).resolve_left (Ne.symm haN)
                rw [List.filter_cons, pg_ite_pos (decide_eq_true haN), List.length_cons,
                  List.length_cons]
                have := ih hls hm'; omega
        have := pg_nodup_nat_lt_len_le N l' hnd' hlt'
        omega
      · exact Nat.le_trans (pg_nodup_nat_lt_len_le N l hnd (fun x hx => by
          have h1 := hlt x hx
          have h2 : x ≠ N := fun he => hmem (he ▸ hx)
          omega)) (Nat.le_succ N)

private theorem pg_nodup_fin_len_le {V : Nat} {l : List (Fin V)} (hnd : l.Nodup) :
    l.length ≤ V := by
  have hmap : (l.map (fun v : Fin V => v.val)).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a ls ih =>
        obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hls⟩
        obtain ⟨b, hb, hval⟩ := List.mem_map.mp hm
        exact ha (Fin.ext hval.symm ▸ hb)
  have h := pg_nodup_nat_lt_len_le V (l.map (fun v : Fin V => v.val)) hmap (by
    intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact v.isLt)
  rwa [List.length_map] at h

private theorem pg_stepBoth_in_even_and_odd {V P : Nat} {G : ParityGame V P}
    {σ₀ : EvenPosStrat V} {σ₁ : OddPosStrat V}
    (h0 : ValidEvenStrat G σ₀) (h1 : ValidOddStrat G σ₁) (v : Fin V) :
    evenSubgraphEdge G σ₀ v (stepBoth G σ₀ σ₁ v) = true ∧
    oddSubgraphEdge G σ₁ v (stepBoth G σ₀ σ₁ v) = true := by
  dsimp only [evenSubgraphEdge, oddSubgraphEdge, stepBoth]
  cases ho : G.owner v with
  | false =>
      have hv := h0 v ho
      simp [hv]
  | true =>
      have hv := h1 v ho
      simp [hv]

private theorem pg_dropUntilVertex_split {V : Nat} (target : Fin V) :
    ∀ {hist : List (Fin V)}, target ∈ hist →
      ∃ pre suf, hist = pre ++ target :: suf ∧ dropUntilVertex target hist = target :: suf
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [dropUntilVertex]
      refine if hxt : x = target then ?_ else ?_
      · subst hxt
        rw [pg_ite_pos rfl]
        exact ⟨[], xs, rfl, rfl⟩
      · rw [pg_ite_neg hxt]
        have hm : target ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxt)
        obtain ⟨pre, suf, hEq, hDrop⟩ := pg_dropUntilVertex_split target hm
        exact ⟨x :: pre, suf, congrArg (x :: ·) hEq, hDrop⟩

private theorem pg_maxPrioList_perm_rot {V P : Nat} (G : ParityGame V P) (w : Fin V)
    (suf : List (Fin V)) :
    maxPrioList G (w :: suf) = maxPrioList G (suf ++ [w]) := by
  induction suf with
  | nil => rfl
  | cons a as ih =>
      dsimp only [maxPrioList, List.cons_append]
      rw [← ih]
      dsimp only [maxPrioList]
      omega

private theorem pg_nodup_snoc {V : Nat} :
    ∀ {l : List (Fin V)} {x : Fin V}, l.Nodup → x ∉ l → (l ++ [x]).Nodup
  | [], _, _, _ => List.Pairwise.cons (fun _ hm => nomatch hm) List.Pairwise.nil
  | a :: ls, x, hnd, hx => by
      obtain ⟨ha, hls⟩ := List.nodup_cons.mp hnd
      have hne_ax : a ≠ x := fun he => hx (he ▸ List.mem_cons_self)
      have hx_ls : x ∉ ls := fun hm => hx (List.mem_cons_of_mem a hm)
      refine List.nodup_cons.mpr ⟨fun hm => ?_, pg_nodup_snoc hls hx_ls⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact ha h1
      · exact hne_ax (List.mem_singleton.mp h2)

private theorem pg_firstRepCycleAux_spec {V P : Nat} (G : ParityGame V P)
    (σ₀ : EvenPosStrat V) (σ₁ : OddPosStrat V)
    (h0 : ValidEvenStrat G σ₀) (h1 : ValidOddStrat G σ₁) (v₀ : Fin V) :
    ∀ (fuel : Nat) (hist : List (Fin V)) (cur : Fin V),
      hist.Nodup →
      hist.length + fuel ≥ V + 1 →
      (hist = [] ∧ cur = v₀ ∨
        ∃ stem, hist = v₀ :: stem ∧
          IsWalk (evenSubgraphEdge G σ₀) (stem ++ [cur]) v₀ cur ∧
          IsWalk (oddSubgraphEdge G σ₁) (stem ++ [cur]) v₀ cur) →
      ∃ (stem cyc : List (Fin V)) (w : Fin V),
        cyc ≠ [] ∧
        IsWalk (evenSubgraphEdge G σ₀) stem v₀ w ∧
        IsWalk (oddSubgraphEdge G σ₁) stem v₀ w ∧
        IsWalk (evenSubgraphEdge G σ₀) cyc w w ∧
        IsWalk (oddSubgraphEdge G σ₁) cyc w w ∧
        maxPrioList G (firstRepCycleAux G σ₀ σ₁ fuel hist cur) = maxPrioList G cyc := by
  intro fuel
  induction fuel with
  | zero =>
      intro hist cur hnd hlen _
      have hle := pg_nodup_fin_len_le hnd
      omega
  | succ fuel ih =>
      intro hist cur hnd hlen hinv
      dsimp only [firstRepCycleAux]
      refine if hmem : cur ∈ hist then ?_ else ?_
      · rw [pg_ite_pos hmem]
        rcases hinv with ⟨rfl, _⟩ | ⟨stem, hhistEq, hwE, hwO⟩
        · cases hmem
        · obtain ⟨pre, suf, hsplit, hdrop⟩ := pg_dropUntilVertex_split cur hmem
          rw [hdrop]
          cases pre with
          | nil =>
              dsimp only [List.nil_append] at hsplit
              rw [hhistEq] at hsplit
              injection hsplit with hv0 hstem
              cases hv0
              rw [hstem] at hwE hwO
              exact ⟨[], suf ++ [v₀], v₀,
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil v₀ []),
                rfl, rfl, hwE, hwO, pg_maxPrioList_perm_rot G v₀ suf⟩
          | cons p0 ps =>
              dsimp only [List.cons_append] at hsplit
              rw [hhistEq] at hsplit
              injection hsplit with hv0 hstem
              cases hv0
              have heqPath : stem ++ [cur] = (ps ++ [cur]) ++ (suf ++ [cur]) := by
                rw [hstem]; simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [heqPath] at hwE hwO
              obtain ⟨midE, hstE, hcycE⟩ := pg_isWalk_split hwE
              have hmidE : cur = midE := pg_isWalk_snoc_end hstE
              cases hmidE
              obtain ⟨midO, hstO, hcycO⟩ := pg_isWalk_split hwO
              have hmidO : cur = midO := pg_isWalk_snoc_end hstO
              cases hmidO
              exact ⟨ps ++ [cur], suf ++ [cur], cur,
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil cur []),
                hstE, hstO, hcycE, hcycO, pg_maxPrioList_perm_rot G cur suf⟩
      · rw [pg_ite_neg hmem]
        let nxt := stepBoth G σ₀ σ₁ cur
        have hstep := pg_stepBoth_in_even_and_odd h0 h1 cur
        have hnd' : (hist ++ [cur]).Nodup := pg_nodup_snoc hnd hmem
        have hlen' : (hist ++ [cur]).length + fuel ≥ V + 1 := by
          rw [List.length_append, List.length_singleton]; omega
        apply ih (hist ++ [cur]) nxt hnd' hlen'
        rcases hinv with ⟨rfl, rfl⟩ | ⟨stem, hhistEq, hwE, hwO⟩
        · exact Or.inr ⟨[], rfl, ⟨hstep.1, rfl⟩, ⟨hstep.2, rfl⟩⟩
        · refine Or.inr ⟨stem ++ [cur], by rw [hhistEq]; rfl, ?_, ?_⟩
          · exact IsWalk.append hwE ⟨hstep.1, rfl⟩
          · exact IsWalk.append hwO ⟨hstep.2, rfl⟩

/-- Every Even memoryless winning strategy `σ₀` from `v₀` wins the first-repetition play against
every valid Odd positional strategy `σ₁`. -/
theorem evenWinningStrat_wins_firstRep {V P : Nat} {G : ParityGame V P}
    {σ₀ : EvenPosStrat V} {σ₁ : OddPosStrat V} {v₀ : Fin V}
    (h0 : IsEvenWinningStratFrom G σ₀ v₀) (h1 : ValidOddStrat G σ₁) :
    evenWinsFirstRep G σ₀ σ₁ v₀ = true := by
  obtain ⟨stem, cyc, w, hne, hstE, _, hcycE, _, hmaxEq⟩ :=
    pg_firstRepCycleAux_spec G σ₀ σ₁ h0.1 h1 v₀ (V + 1) [] v₀ List.nodup_nil (by omega)
      (Or.inl ⟨rfl, rfl⟩)
  have hev := h0.2 stem cyc w hstE hne hcycE
  dsimp only [evenWinsFirstRep]
  rw [hmaxEq, hev]
  rfl

/-- **Mutual Exclusion (`evenWinsFrom_not_oddWinsFrom`):**
Even and Odd cannot both possess memoryless winning strategies from the same vertex `v₀`. -/
theorem evenWinsFrom_not_oddWinsFrom {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀) := by
  rintro ⟨⟨σ₀, h0⟩, ⟨σ₁, h1⟩⟩
  obtain ⟨stem, cyc, w, hne, hstE, hstO, hcycE, hcycO, _⟩ :=
    pg_firstRepCycleAux_spec G σ₀ σ₁ h0.1 h1.1 v₀ (V + 1) [] v₀ List.nodup_nil (by omega)
      (Or.inl ⟨rfl, rfl⟩)
  have hev := h0.2 stem cyc w hstE hne hcycE
  have hod := h1.2 stem cyc w hstO hne hcycO
  omega

/-- Priority-shifted dual parity game `G.dual`: swaps vertex ownership (`Even ↔ Odd`) and shifts
every priority by `+ 1` (`Fin (P + 2)`), exchanging Even and Odd winning conditions. -/
def ParityGame.dual {V P : Nat} (G : ParityGame V P) : ParityGame V (P + 1) where
  owner v := !(G.owner v)
  prio v := ⟨(G.prio v).val + 1, Nat.succ_lt_succ (G.prio v).isLt⟩
  adj := G.adj
  has_succ := G.has_succ

private theorem pg_maxPrioList_dual {V P : Nat} (G : ParityGame V P) :
    ∀ {cyc : List (Fin V)}, cyc ≠ [] → maxPrioList G.dual cyc = maxPrioList G cyc + 1
  | [], h => False.elim (h rfl)
  | [v], _ => by dsimp only [maxPrioList, ParityGame.dual]; omega
  | v :: u :: us, _ => by
      have ih := pg_maxPrioList_dual G (List.cons_ne_nil u us)
      dsimp only [maxPrioList, ParityGame.dual] at ih ⊢
      omega

/-- Exact Winning-Region Duality: Even wins from `v₀` in `G.dual` iff Odd wins from `v₀` in `G`. -/
theorem evenWinsFrom_dual_iff_oddWinsFrom {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    EvenWinsFrom G.dual v₀ ↔ OddWinsFrom G v₀ := by
  have hedge : ∀ (σ : Fin V → Fin V) (v u : Fin V),
      evenSubgraphEdge G.dual σ v u = oddSubgraphEdge G σ v u := by
    intro σ v u
    cases ho : G.owner v <;> simp [evenSubgraphEdge, oddSubgraphEdge, ParityGame.dual, ho]
  have hval : ∀ σ : Fin V → Fin V, ValidEvenStrat G.dual σ ↔ ValidOddStrat G σ := by
    intro σ
    unfold ValidEvenStrat ValidOddStrat ParityGame.dual
    constructor
    · intro h v hv
      exact h v (by dsimp only []; rw [hv]; rfl)
    · intro h v hv
      dsimp only [] at hv
      exact h v (by cases ho : G.owner v <;> simp [ho] at hv ⊢)
  constructor
  · rintro ⟨σ, hv, hcyc⟩
    refine ⟨σ, (hval σ).mp hv, fun stem cyc w hst hne hc => ?_⟩
    have hst' : IsWalk (evenSubgraphEdge G.dual σ) stem v₀ w :=
      IsWalk.mono (fun a b h => by rwa [hedge]) hst
    have hc' : IsWalk (evenSubgraphEdge G.dual σ) cyc w w :=
      IsWalk.mono (fun a b h => by rwa [hedge]) hc
    have hd := hcyc stem cyc w hst' hne hc'
    rw [pg_maxPrioList_dual G hne] at hd
    omega
  · rintro ⟨σ, hv, hcyc⟩
    refine ⟨σ, (hval σ).mpr hv, fun stem cyc w hst hne hc => ?_⟩
    have hst' : IsWalk (oddSubgraphEdge G σ) stem v₀ w :=
      IsWalk.mono (fun a b h => by rwa [← hedge]) hst
    have hc' : IsWalk (oddSubgraphEdge G σ) cyc w w :=
      IsWalk.mono (fun a b h => by rwa [← hedge]) hc
    have hd := hcyc stem cyc w hst' hne hc'
    rw [pg_maxPrioList_dual G hne]
    omega

/-! ## Section 2: Finite Attractors & Zielonka Positional Determinacy -/

/-- Decidable vertex subset over `Fin V`. -/
abbrev VSet (V : Nat) := Fin V → Bool

/-- Cardinality of a vertex subset `U : VSet V`. -/
def vsetCard {V : Nat} (U : VSet V) : Nat :=
  ((List.finRange V).filter U).length

/-- Subset inclusion on `VSet V`. -/
def vsetSub {V : Nat} (U₁ U₂ : VSet V) : Prop :=
  ∀ v : Fin V, U₁ v = true → U₂ v = true

/-- Set difference `U \ A` on `VSet V`. -/
def vsetDiff {V : Nat} (U A : VSet V) : VSet V :=
  fun v => U v && !(A v)

/-- Set union `U₁ ∪ U₂` on `VSet V`. -/
def vsetUnion {V : Nat} (U₁ U₂ : VSet V) : VSet V :=
  fun v => U₁ v || U₂ v

private theorem pg_filter_len_le_of_imp {α : Type} (p₁ p₂ : α → Bool)
    (himp : ∀ x, p₁ x = true → p₂ x = true) :
    ∀ l : List α, (l.filter p₁).length ≤ (l.filter p₂).length
  | [] => Nat.le_refl 0
  | a :: ls => by
      have ih := pg_filter_len_le_of_imp p₁ p₂ himp ls
      cases h1 : p₁ a
      · rw [List.filter_cons, pg_ite_neg (by rw [h1]; exact Bool.false_ne_true)]
        cases h2 : p₂ a
        · rw [List.filter_cons, pg_ite_neg (by rw [h2]; exact Bool.false_ne_true)]; exact ih
        · rw [List.filter_cons, pg_ite_pos h2, List.length_cons]; omega
      · have h2 := himp a h1
        rw [List.filter_cons, pg_ite_pos h1, List.filter_cons, pg_ite_pos h2,
          List.length_cons, List.length_cons]
        omega

private theorem pg_filter_len_lt_of_witness {α : Type} (p₁ p₂ : α → Bool)
    (himp : ∀ x, p₁ x = true → p₂ x = true) {w : α} [DecidableEq α]
    (hw1 : p₁ w = false) (hw2 : p₂ w = true) :
    ∀ {l : List α}, w ∈ l → (l.filter p₁).length < (l.filter p₂).length
  | [], hm => by cases hm
  | a :: ls, hm => by
      refine if haw : a = w then ?_ else ?_
      · subst haw
        have hle := pg_filter_len_le_of_imp p₁ p₂ himp ls
        rw [List.filter_cons, pg_ite_neg (by rw [hw1]; exact Bool.false_ne_true),
          List.filter_cons, pg_ite_pos hw2, List.length_cons]
        omega
      · have hm' : w ∈ ls := (List.mem_cons.mp hm).resolve_left (Ne.symm haw)
        have ih := pg_filter_len_lt_of_witness p₁ p₂ himp hw1 hw2 hm'
        cases h1 : p₁ a
        · rw [List.filter_cons, pg_ite_neg (by rw [h1]; exact Bool.false_ne_true)]
          cases h2 : p₂ a
          · rw [List.filter_cons, pg_ite_neg (by rw [h2]; exact Bool.false_ne_true)]; exact ih
          · rw [List.filter_cons, pg_ite_pos h2, List.length_cons]; omega
        · have h2 := himp a h1
          rw [List.filter_cons, pg_ite_pos h1, List.filter_cons, pg_ite_pos h2,
            List.length_cons, List.length_cons]
          omega

/-- Every vertex subset of `Fin V` has cardinality `≤ V`. -/
theorem vsetCard_le {V : Nat} (U : VSet V) : vsetCard U ≤ V := by
  dsimp only [vsetCard]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl V)

private theorem pg_vsetCard_lt_of_sub_witness {V : Nat} {U₁ U₂ : VSet V}
    (hsub : vsetSub U₁ U₂) {w : Fin V} (hw1 : U₁ w = false) (hw2 : U₂ w = true) :
    vsetCard U₁ < vsetCard U₂ :=
  pg_filter_len_lt_of_witness U₁ U₂ hsub hw1 hw2 (List.mem_finRange w)

/-- Sinkless subarena invariant: every active vertex `v ∈ U` has at least one edge staying in `U`. -/
def IsSubarena {V P : Nat} (G : ParityGame V P) (U : VSet V) : Prop :=
  ∀ v : Fin V, U v = true → ∃ u : Fin V, U u = true ∧ G.adj v u = true

/-- One-step attractor operator inside `U` for `player` (`false` = Even, `true` = Odd). -/
def attrStep {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool) (A : VSet V) :
    VSet V :=
  fun v =>
    U v &&
      (A v ||
        if G.owner v == player then
          (List.finRange V).any (fun u => U u && A u && G.adj v u)
        else
          (List.finRange V).all (fun u => !(U u && G.adj v u) || A u))

/-- Iterated attractor stages inside `U` starting from `U ∩ Z`. -/
def attrIter {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool) (Z : VSet V) :
    Nat → VSet V
  | 0 => fun v => U v && Z v
  | k + 1 => attrStep G U player (attrIter G U player Z k)

/-- Full stabilized finite attractor `Attr_G^U(player, Z)` after `V + 1` monotone stages. -/
def attractor {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool) (Z : VSet V) :
    VSet V :=
  attrIter G U player Z (V + 1)

private theorem pg_attrStep_mono {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    {A₁ A₂ : VSet V} (h : vsetSub A₁ A₂) :
    vsetSub (attrStep G U player A₁) (attrStep G U player A₂) := by
  intro v hv
  dsimp only [attrStep] at hv ⊢
  obtain ⟨hvU, hdisj⟩ := (Bool.and_eq_true _ _).mp hv
  rw [hvU, Bool.true_and, Bool.or_eq_true]
  rcases (Bool.or_eq_true _ _).mp hdisj with ha1 | hbr
  · exact Or.inl (h v ha1)
  · right
    refine if ho : (G.owner v == player) = true then ?_ else ?_
    · rw [pg_ite_pos ho] at hbr ⊢
      obtain ⟨u, huMem, huCond⟩ := List.any_eq_true.mp hbr
      obtain ⟨⟨huU, huA1⟩, hadj⟩ := (Bool.and_eq_true _ _).mp huCond |>.imp_left
        (Bool.and_eq_true _ _).mp
      exact List.any_eq_true.mpr ⟨u, huMem, by rw [huU, h u huA1, hadj]; rfl⟩
    · rw [pg_ite_neg ho] at hbr ⊢
      rw [List.all_eq_true] at hbr ⊢
      intro u huMem
      have hu := hbr u huMem
      cases h1 : (U u && G.adj v u)
      · rfl
      · rw [h1] at hu
        exact Bool.or_eq_true _ _ |>.mpr (Or.inr (h u hu))

private theorem pg_attrIter_sub_U {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (Z : VSet V) : ∀ k : Nat, vsetSub (attrIter G U player Z k) U
  | 0, _, hv => (Bool.and_eq_true _ _).mp hv |>.1
  | _ + 1, _, hv => (Bool.and_eq_true _ _).mp hv |>.1

private theorem pg_attrIter_step_sub {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (Z : VSet V) : ∀ k : Nat, vsetSub (attrIter G U player Z k) (attrIter G U player Z (k + 1))
  | 0, v, hv => by
      dsimp only [attrIter] at hv
      obtain ⟨hvU, hvZ⟩ := (Bool.and_eq_true _ _).mp hv
      dsimp only [attrIter, attrStep]
      rw [hvU, hvZ]; rfl
  | k + 1, v, hv => pg_attrStep_mono G U player (pg_attrIter_step_sub G U player Z k) v hv

private theorem pg_attrIter_mono {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (Z : VSet V) : ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ →
      vsetSub (attrIter G U player Z k₁) (attrIter G U player Z k₂) := by
  intro k₁ k₂ hle
  induction k₂ with
  | zero =>
      have hk0 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hk0; exact fun _ h => h
  | succ k₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact fun _ h => h
      · exact fun v hv =>
          pg_attrIter_step_sub G U player Z k₂ v (ih (Nat.le_of_lt_succ hlt) v hv)

private theorem pg_exists_false_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by cases h
  | a :: ls, h => by
      dsimp only [List.all_cons] at h
      cases hp : p a with
      | false => exact ⟨a, List.mem_cons_self, hp⟩
      | true =>
          rw [hp, Bool.true_and] at h
          obtain ⟨x, hx, hpx⟩ := pg_exists_false_of_all_false h
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem pg_vset_eq_or_diff {V : Nat} (A B : VSet V) (hsub : vsetSub A B) :
    A = B ∨ ∃ w : Fin V, A w = false ∧ B w = true := by
  cases hf : (List.finRange V).find? (fun w => !(A w) && B w) with
  | some w =>
      have hw : (!(A w) && B w) = true := by
        have hspec : ∀ {l : List (Fin V)},
            l.find? (fun u => !(A u) && B u) = some w → (!(A w) && B w) = true := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons x xs ih =>
              intro h; dsimp only [List.find?] at h
              cases hc : (!(A x) && B x) with
              | true => rw [hc] at h; injection h with he; subst he; exact hc
              | false => rw [hc] at h; exact ih h
        exact hspec hf
      obtain ⟨hna, hb⟩ := (Bool.and_eq_true _ _).mp hw
      exact Or.inr ⟨w, Bool.not_eq_true' _ |>.mp hna, hb⟩
  | none =>
      left; funext w
      have hall := List.find?_eq_none.mp hf w (List.mem_finRange w)
      cases ha : A w
      · cases hb : B w
        · rfl
        · rw [ha, hb] at hall; exact False.elim (hall rfl)
      · rw [hsub w ha]

private theorem pg_attractor_fixed {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (Z : VSet V) : attrStep G U player (attractor G U player Z) = attractor G U player Z := by
  have hex : ∃ k ≤ V, attrIter G U player Z (k + 1) = attrIter G U player Z k := by
    suffices ∀ m : Nat, m ≤ V + 1 →
        (∃ k < m, attrIter G U player Z (k + 1) = attrIter G U player Z k) ∨
        m ≤ vsetCard (attrIter G U player Z m) by
      rcases this (V + 1) (Nat.le_refl _) with ⟨k, hk, hfix⟩ | hge
      · exact ⟨k, Nat.le_of_lt_succ hk, hfix⟩
      · have hleV := vsetCard_le (attrIter G U player Z (V + 1))
        omega
    intro m hm
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ihm =>
        rcases ihm (Nat.le_of_succ_le hm) with ⟨k, hk, hfix⟩ | hge
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hfix⟩
        · rcases pg_vset_eq_or_diff (attrIter G U player Z m) (attrIter G U player Z (m + 1))
            (pg_attrIter_step_sub G U player Z m) with heq | ⟨w, hw1, hw2⟩
          · exact Or.inl ⟨m, Nat.lt_succ_self m, heq.symm⟩
          · have hlt := pg_vsetCard_lt_of_sub_witness
              (pg_attrIter_step_sub G U player Z m) hw1 hw2
            exact Or.inr (by omega)
  obtain ⟨k₀, hk₀, hfix⟩ := hex
  have hstab : ∀ m : Nat, attrIter G U player Z (k₀ + m) = attrIter G U player Z k₀ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [← Nat.add_assoc, attrIter, ihm]
        exact hfix
  have heq : attractor G U player Z = attrIter G U player Z k₀ := by
    dsimp only [attractor]
    have hadd : V + 1 = k₀ + (V + 1 - k₀) := by omega
    rw [hadd, hstab]
  rw [heq]
  exact hfix

/-- Complement `U \ Attr_G^U(player, Z)` of an attractor inside a subarena `U` remains a sinkless
subarena and is a trap for `player` inside `U`. -/
theorem subarena_diff_attractor {V P : Nat} (G : ParityGame V P) {U : VSet V}
    (hU : IsSubarena G U) (player : Bool) (Z : VSet V) :
    let A := attractor G U player Z
    IsSubarena G (vsetDiff U A) ∧
    (∀ v u : Fin V, vsetDiff U A v = true → U u = true → G.owner v == player →
      G.adj v u = true → vsetDiff U A u = true) := by
  intro A
  have hfix := pg_attractor_fixed G U player Z
  dsimp only [A] at *
  have htrap : ∀ v u : Fin V, vsetDiff U (attractor G U player Z) v = true →
      U u = true → (G.owner v == player) = true → G.adj v u = true →
      vsetDiff U (attractor G U player Z) u = true := by
    intro v u hv huU hown hadj
    obtain ⟨hvU, hvNotA⟩ := (Bool.and_eq_true _ _).mp hv
    have hvA : attractor G U player Z v = false := Bool.not_eq_true' _ |>.mp hvNotA
    dsimp only [vsetDiff]
    rw [huU, Bool.true_and]
    cases huA : attractor G U player Z u with
    | false => rfl
    | true =>
        have hstepV : attrStep G U player (attractor G U player Z) v = true := by
          dsimp only [attrStep]
          rw [hvU, Bool.true_and, pg_ite_pos hown, Bool.or_eq_true]
          refine Or.inr (List.any_eq_true.mpr ⟨u, List.mem_finRange u, ?_⟩)
          rw [huU, huA, hadj]; rfl
        rw [hfix, hvA] at hstepV
        cases hstepV
  refine ⟨fun v hv => ?_, htrap⟩
  obtain ⟨hvU, hvNotA⟩ := (Bool.and_eq_true _ _).mp hv
  have hvA : attractor G U player Z v = false := Bool.not_eq_true' _ |>.mp hvNotA
  refine if hown : (G.owner v == player) = true then ?_ else ?_
  · obtain ⟨u, huU, hadj⟩ := hU v hvU
    exact ⟨u, htrap v u hv huU hown hadj, hadj⟩
  · have hstepF : attrStep G U player (attractor G U player Z) v = false := by
      rw [hfix]; exact hvA
    dsimp only [attrStep] at hstepF
    rw [hvU, Bool.true_and, hvA, Bool.false_or, pg_ite_neg hown] at hstepF
    obtain ⟨u, _, huF⟩ := pg_exists_false_of_all_false hstepF
    rcases Bool.or_eq_false_iff.mp huF with ⟨hnot, huAF⟩
    have huAnd : (U u && G.adj v u) = true := by
      cases hb : (U u && G.adj v u) with
      | true => rfl
      | false => rw [hb] at hnot; cases hnot
    obtain ⟨huU, hadj⟩ := (Bool.and_eq_true _ _).mp huAnd
    exact ⟨u, by dsimp only [vsetDiff]; rw [huU, huAF]; rfl, hadj⟩

/-- First stage index `k ≤ V + 1` at which `v` enters `attrIter G U player Z k` (`V + 2` if never). -/
def attrRank {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool) (Z : VSet V)
    (v : Fin V) : Nat :=
  match (List.range (V + 2)).find? (fun k => attrIter G U player Z k v) with
  | some k => k
  | none => V + 2

private theorem pg_find_nat_spec {p : Nat → Bool} :
    ∀ {l : List Nat} {k : Nat}, l.find? p = some k → k ∈ l ∧ p k = true
  | [], _, h => by cases h
  | a :: ls, k, h => by
      dsimp only [List.find?] at h
      cases hp : p a with
      | true => rw [hp] at h; injection h with he; subst he; exact ⟨List.mem_cons_self, hp⟩
      | false =>
          rw [hp] at h
          obtain ⟨hm, hpk⟩ := pg_find_nat_spec h
          exact ⟨List.mem_cons_of_mem _ hm, hpk⟩

private theorem pg_find_nat_min {p : Nat → Bool} :
    ∀ {n k j : Nat}, (List.range n).find? p = some k → j < k → p j = false := by
  intro n k j hf hj
  obtain ⟨_, pref, suf, hEq, hbefore⟩ := List.find?_eq_some_iff_append.mp hf
  have hkMem := List.mem_range.mp (pg_find_nat_spec hf).1
  have htake : (List.range n).take pref.length = pref := by
    have := congrArg (List.take pref.length) hEq
    rwa [List.take_left] at this
  have hlenLt : pref.length < (List.range n).length := by
    have := congrArg List.length hEq
    rw [List.length_append, List.length_cons] at this
    omega
  have hkIdx : (List.range n)[pref.length]'hlenLt = k := by
    have hget : (pref ++ (k :: suf))[pref.length]'(by
        rw [List.length_append, List.length_cons]; omega) = k := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    simp [hEq, hget]
  rw [List.getElem_range] at hkIdx
  have hjIn : j ∈ pref := by
    rw [← htake, List.mem_take_iff_getElem]
    refine ⟨j, ?_, List.getElem_range _⟩
    rw [List.length_range] at hlenLt ⊢
    omega
  exact Bool.not_eq_true' _ |>.mp (hbefore j hjIn)

private theorem pg_attrRank_spec {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (Z : VSet V) {v : Fin V} (hv : attractor G U player Z v = true) :
    attrRank G U player Z v ≤ V + 1 ∧
    attrIter G U player Z (attrRank G U player Z v) v = true ∧
    (∀ j < attrRank G U player Z v, attrIter G U player Z j v = false) := by
  dsimp only [attrRank]
  cases hf : (List.range (V + 2)).find? (fun k => attrIter G U player Z k v) with
  | none =>
      have hall := List.find?_eq_none.mp hf (V + 1) (List.mem_range.mpr (by omega))
      dsimp only [attractor] at hv
      rw [hv] at hall; exact False.elim (hall rfl)
  | some k =>
      dsimp only []
      obtain ⟨hmem, hpk⟩ := pg_find_nat_spec hf
      exact ⟨by have := List.mem_range.mp hmem; omega, hpk, fun j hj => pg_find_nat_min hf hj⟩

private def pg_defaultSucc {V P : Nat} (G : ParityGame V P) (U : VSet V) (v : Fin V) : Fin V :=
  match (List.finRange V).find? (fun u => U u && G.adj v u) with
  | some u => u
  | none => v

private theorem pg_find_fin_spec {V : Nat} {p : Fin V → Bool} :
    ∀ {l : List (Fin V)} {u : Fin V}, l.find? p = some u → p u = true
  | [], _, h => by cases h
  | a :: ls, u, h => by
      dsimp only [List.find?] at h
      cases hp : p a with
      | true => rw [hp] at h; injection h with he; subst he; exact hp
      | false => rw [hp] at h; exact pg_find_fin_spec h

private theorem pg_defaultSucc_spec {V P : Nat} (G : ParityGame V P) {U : VSet V}
    (hU : IsSubarena G U) {v : Fin V} (hv : U v = true) :
    U (pg_defaultSucc G U v) = true ∧ G.adj v (pg_defaultSucc G U v) = true := by
  dsimp only [pg_defaultSucc]
  cases hf : (List.finRange V).find? (fun u => U u && G.adj v u) with
  | some u =>
      dsimp only []
      exact (Bool.and_eq_true _ _).mp (pg_find_fin_spec hf)
  | none =>
      obtain ⟨u, huU, hadj⟩ := hU v hv
      have hall := List.find?_eq_none.mp hf u (List.mem_finRange u)
      rw [huU, hadj] at hall; exact False.elim (hall rfl)

/-- Positional attractor strategy for `player` stepping from rank `k + 1` into rank `k`. -/
def attrStrat {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool) (Z : VSet V)
    (v : Fin V) : Fin V :=
  let r := attrRank G U player Z v
  if r = 0 then pg_defaultSucc G U v
  else
    match (List.finRange V).find? (fun u => U u && attrIter G U player Z (r - 1) u && G.adj v u) with
    | some u => u
    | none => pg_defaultSucc G U v

/-- Strict attractor-rank descent (`attrStrat_rank_lt`): from any `v ∈ Attr_G^U(player, Z) \ Z`,
every allowed transition (via `attrStrat` at `player` vertices or any `U`-edge at opponent
vertices) lands in `Attr_G^U(player, Z)` with strictly smaller `attrRank`. -/
theorem attrStrat_rank_lt {V P : Nat} (G : ParityGame V P) {U : VSet V} (hU : IsSubarena G U)
    (player : Bool) (Z : VSet V) {v : Fin V}
    (hvA : attractor G U player Z v = true) (hvZ : Z v = false) :
    (G.owner v == player →
      let u := attrStrat G U player Z v
      attractor G U player Z u = true ∧ G.adj v u = true ∧
      attrRank G U player Z u < attrRank G U player Z v) ∧
    (G.owner v != player →
      ∀ u : Fin V, U u = true → G.adj v u = true →
        attractor G U player Z u = true ∧
        attrRank G U player Z u < attrRank G U player Z v) := by
  obtain ⟨hrLe, hrIn, hrMin⟩ := pg_attrRank_spec G U player Z hvA
  let r := attrRank G U player Z v
  have hrPos : 0 < r := by
    cases hr0 : r with
    | zero =>
        have h0 : attrIter G U player Z 0 v = true := by dsimp only [r] at hr0; rwa [← hr0]
        dsimp only [attrIter] at h0
        rw [hvZ, Bool.and_false] at h0; cases h0
    | succ k => omega
  have hrSucc : r = (r - 1) + 1 := by omega
  have hstepR : attrStep G U player (attrIter G U player Z (r - 1)) v = true := by
    have : attrIter G U player Z r v = true := hrIn
    rwa [hrSucc, attrIter] at this
  have hprevF : attrIter G U player Z (r - 1) v = false := hrMin (r - 1) (by omega)
  dsimp only [attrStep] at hstepR
  obtain ⟨_, hbr⟩ := (Bool.and_eq_true _ _).mp hstepR
  rw [hprevF, Bool.false_or] at hbr
  refine ⟨fun hown => ?_, fun hopp u huU hadj => ?_⟩
  · rw [pg_ite_pos hown] at hbr
    obtain ⟨w, _, hwCond⟩ := List.any_eq_true.mp hbr
    dsimp only [attrStrat]
    have hrNe0 : r ≠ 0 := by omega
    rw [pg_ite_neg hrNe0]
    cases hf : (List.finRange V).find?
        (fun u => U u && attrIter G U player Z (r - 1) u && G.adj v u) with
    | none =>
        have hall := List.find?_eq_none.mp hf w (List.mem_finRange w)
        rw [hwCond] at hall; exact False.elim (hall rfl)
    | some u =>
        dsimp only []
        have hp := pg_find_fin_spec hf
        obtain ⟨⟨_, hpIt⟩, hpAdj⟩ := (Bool.and_eq_true _ _).mp hp |>.imp_left
          (Bool.and_eq_true _ _).mp
        have huA : attractor G U player Z u = true :=
          pg_attrIter_mono G U player Z (by omega : r - 1 ≤ V + 1) u hpIt
        obtain ⟨_, _, huMin⟩ := pg_attrRank_spec G U player Z huA
        have hlt : attrRank G U player Z u < r := by
          refine if hlt' : attrRank G U player Z u < r then hlt' else ?_
          have := huMin (r - 1) (by omega)
          rw [hpIt] at this; cases this
        exact ⟨huA, hpAdj, hlt⟩
  · have hownF : ¬ ((G.owner v == player) = true) := by
      cases ho : G.owner v <;> cases hp : player <;> simp [ho, hp] at hopp ⊢
    rw [pg_ite_neg hownF] at hbr
    have hu := List.all_eq_true.mp hbr u (List.mem_finRange u)
    simp only [huU, hadj, Bool.and_self, Bool.not_true, Bool.false_or] at hu
    have huA : attractor G U player Z u = true :=
      pg_attrIter_mono G U player Z (by omega : r - 1 ≤ V + 1) u hu
    obtain ⟨_, _, huMin⟩ := pg_attrRank_spec G U player Z huA
    have hlt : attrRank G U player Z u < r := by
      refine if hlt' : attrRank G U player Z u < r then hlt' else ?_
      have := huMin (r - 1) (by omega)
      rw [hu] at this; cases this
    exact ⟨huA, hlt⟩

private def pg_regionEdge {V P : Nat} (G : ParityGame V P) (player : Bool) (W : VSet V)
    (σ : Fin V → Fin V) (v u : Fin V) : Bool :=
  W v && W u && if G.owner v == player then decide (u = σ v) else G.adj v u

private def pg_InArenaWinning {V P : Nat} (G : ParityGame V P) (U : VSet V) (player : Bool)
    (W : VSet V) (σ : Fin V → Fin V) : Prop :=
  vsetSub W U ∧
  (∀ v : Fin V, W v = true → (G.owner v == player) = true →
    W (σ v) = true ∧ G.adj v (σ v) = true) ∧
  (∀ v u : Fin V, W v = true → U u = true → (G.owner v == player) = false →
    G.adj v u = true → W u = true) ∧
  (∀ (cyc : List (Fin V)) (w : Fin V), W w = true → cyc ≠ [] →
    IsWalk (pg_regionEdge G player W σ) cyc w w →
    (maxPrioList G cyc % 2 == 1) = player)

private def pg_maxPrioInSet {V P : Nat} (G : ParityGame V P) (U : VSet V) : Nat :=
  ((List.finRange V).filter U).foldl (fun acc v => max acc (G.prio v).val) 0

private theorem pg_foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ l.foldl (fun a x => max a (f x)) acc
  | [], acc => Nat.le_refl acc
  | x :: xs, acc =>
      Nat.le_trans (Nat.le_max_left acc (f x)) (pg_foldl_max_ge_init f xs (max acc (f x)))

private theorem pg_maxPrioInSet_ge {V P : Nat} (G : ParityGame V P) (U : VSet V)
    {v : Fin V} (hv : U v = true) : (G.prio v).val ≤ pg_maxPrioInSet G U := by
  dsimp only [pg_maxPrioInSet]
  have hmem : v ∈ (List.finRange V).filter U :=
    List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
  have haux : ∀ (l : List (Fin V)) (acc : Nat), v ∈ l →
      (G.prio v).val ≤ l.foldl (fun a x => max a (G.prio x).val) acc := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
        intro acc hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact Nat.le_trans (Nat.le_max_right acc (G.prio v).val)
            (pg_foldl_max_ge_init (fun y => (G.prio y).val) xs _)
        · exact ih _ hrest
  exact haux _ 0 hmem

private theorem pg_maxPrioInSet_attained {V P : Nat} (G : ParityGame V P) {U : VSet V}
    {v₀ : Fin V} (hv₀ : U v₀ = true) :
    ∃ z : Fin V, U z = true ∧ (G.prio z).val = pg_maxPrioInSet G U := by
  dsimp only [pg_maxPrioInSet]
  have hne : (List.finRange V).filter U ≠ [] := by
    intro he
    have hm : v₀ ∈ (List.finRange V).filter U :=
      List.mem_filter.mpr ⟨List.mem_finRange v₀, hv₀⟩
    rw [he] at hm; cases hm
  suffices ∀ (l : List (Fin V)) (acc : Nat),
      (∀ x ∈ l, U x = true) →
      ((∃ u, U u = true ∧ (G.prio u).val = acc) ∨ (acc = 0 ∧ l ≠ [])) →
      ∃ z : Fin V, U z = true ∧
        (G.prio z).val = l.foldl (fun a x => max a (G.prio x).val) acc by
    exact this ((List.finRange V).filter U) 0
      (fun x hx => (List.mem_filter.mp hx).2) (Or.inr ⟨rfl, hne⟩)
  intro l
  induction l with
  | nil =>
      intro acc _ hor
      rcases hor with ⟨u, hu, heq⟩ | ⟨_, hnil⟩
      · exact ⟨u, hu, heq⟩
      · exact False.elim (hnil rfl)
  | cons x xs ih =>
      intro acc hsub hor
      dsimp only [List.foldl_cons]
      have hxU := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, U y = true := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      rcases hor with ⟨u, hu, rfl⟩ | ⟨rfl, _⟩
      · refine if hle : (G.prio u).val ≤ (G.prio x).val then ?_ else ?_
        · exact ih (max (G.prio u).val (G.prio x).val) hsub'
            (Or.inl ⟨x, hxU, (Nat.max_eq_right hle).symm⟩)
        · exact ih (max (G.prio u).val (G.prio x).val) hsub'
            (Or.inl ⟨u, hu, (Nat.max_eq_left (by omega)).symm⟩)
      · exact ih (max 0 (G.prio x).val) hsub'
          (Or.inl ⟨x, hxU, (Nat.zero_max _).symm⟩)

private theorem pg_walk_stays_in_closed {V : Nat} {E : Fin V → Fin V → Bool} {S : VSet V}
    (hcl : ∀ u v, S u = true → E u v = true → S v = true) :
    ∀ {l : List (Fin V)} {a b : Fin V}, S a = true → IsWalk E l a b →
      S b = true ∧ (∀ x ∈ l, S x = true)
  | [], _, _, ha, rfl => ⟨ha, fun _ hm => by cases hm⟩
  | w :: ws, _, _, ha, ⟨he, hr⟩ => by
      have hw := hcl _ _ ha he
      obtain ⟨hb, hall⟩ := pg_walk_stays_in_closed hcl hw hr
      exact ⟨hb, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hw) (hall x)⟩

private theorem pg_cycle_all_in_closed {V : Nat} {E : Fin V → Fin V → Bool} {S : VSet V}
    (hcl : ∀ u v, S u = true → E u v = true → S v = true)
    {cyc : List (Fin V)} {w z : Fin V} (hw : IsWalk E cyc w w) (hzMem : z ∈ cyc)
    (hzS : S z = true) :
    S w = true ∧ ∀ x ∈ cyc, S x = true := by
  have hreachW : ∀ {ls : List (Fin V)} {cur : Fin V},
      IsWalk E ls cur w → z ∈ ls → S w = true := by
    intro ls
    induction ls with
    | nil => intro _ _ hm; cases hm
    | cons a as ih =>
        intro cur ⟨he, hr⟩ hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact (pg_walk_stays_in_closed hcl hzS hr).1
        · exact ih hr hrest
  have hwS := hreachW hw hzMem
  exact ⟨hwS, (pg_walk_stays_in_closed hcl hwS hw).2⟩

private theorem pg_maxPrioList_le_of_all {V P : Nat} (G : ParityGame V P) {M : Nat} :
    ∀ {l : List (Fin V)}, l ≠ [] → (∀ x ∈ l, (G.prio x).val ≤ M) → maxPrioList G l ≤ M
  | [], h, _ => False.elim (h rfl)
  | [v], _, hall => by
      dsimp only [maxPrioList]
      have hv := hall v List.mem_cons_self
      omega
  | v :: u :: us, _, hall => by
      have ih := pg_maxPrioList_le_of_all G (List.cons_ne_nil u us)
        (fun x hx => hall x (List.mem_cons_of_mem v hx))
      dsimp only [maxPrioList]
      exact Nat.max_le.mpr ⟨hall v List.mem_cons_self, ih⟩

private theorem pg_maxPrioList_ge_mem {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)} {x : Fin V}, x ∈ l → (G.prio x).val ≤ maxPrioList G l
  | [], _, hm => by cases hm
  | v :: vs, x, hm => by
      dsimp only [maxPrioList]
      rcases List.mem_cons.mp hm with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (pg_maxPrioList_ge_mem G hr) (Nat.le_max_right _ _)

private theorem pg_maxPrioList_attained {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)}, l ≠ [] → ∃ z ∈ l, (G.prio z).val = maxPrioList G l
  | [], h => False.elim (h rfl)
  | [v], _ => ⟨v, List.mem_cons_self, by dsimp only [maxPrioList]; omega⟩
  | v :: u :: us, _ => by
      obtain ⟨z, hzMem, hzEq⟩ := pg_maxPrioList_attained G (List.cons_ne_nil u us)
      change ∃ z ∈ v :: u :: us, (G.prio z).val = max (G.prio v).val (maxPrioList G (u :: us))
      refine if hle : (G.prio v).val ≤ maxPrioList G (u :: us) then ?_ else ?_
      · exact ⟨z, List.mem_cons_of_mem v hzMem, by omega⟩
      · exact ⟨v, List.mem_cons_self, by omega⟩

private theorem pg_cycle_has_succ {V : Nat} {E : Fin V → Fin V → Bool}
    {cyc : List (Fin V)} {w x : Fin V} (hne : cyc ≠ []) (hw : IsWalk E cyc w w)
    (hx : x ∈ cyc) : ∃ y ∈ cyc, E x y = true := by
  cases cyc with
  | nil => exact False.elim (hne rfl)
  | cons c0 cs =>
      obtain ⟨he0, hrest⟩ := hw
      have haux : ∀ (cur : Fin V) (ls : List (Fin V)),
          IsWalk E ls cur w → (x = cur ∨ x ∈ ls) →
          ∃ y, (y = c0 ∨ y ∈ ls) ∧ E x y = true := by
        intro cur ls
        induction ls generalizing cur with
        | nil =>
            intro hcw hxin
            rcases hxin with rfl | hnil
            · subst hcw; exact ⟨c0, Or.inl rfl, he0⟩
            · cases hnil
        | cons z zs ih =>
            intro ⟨hez, hwz⟩ hxin
            refine if hxc : x = cur then ?_ else ?_
            · subst hxc; exact ⟨z, Or.inr List.mem_cons_self, hez⟩
            · have hm : x = z ∨ x ∈ zs := List.mem_cons.mp (hxin.resolve_left hxc)
              obtain ⟨y, hy, hey⟩ := ih z hwz hm
              exact ⟨y, hy.imp_right (List.mem_cons_of_mem z), hey⟩
      obtain ⟨y, hy, hey⟩ := haux c0 cs hrest (List.mem_cons.mp hx)
      exact ⟨y, List.mem_cons.mpr hy, hey⟩

private theorem pg_cycle_avoids_rank_drop {V : Nat} {E : Fin V → Fin V → Bool}
    {A Z : VSet V} (rk : Fin V → Nat)
    (hstep : ∀ u v, A u = true → Z u = false → E u v = true → A v = true ∧ rk v < rk u)
    {cyc : List (Fin V)} {w : Fin V} (hne : cyc ≠ []) (hw : IsWalk E cyc w w)
    (hnoZ : ∀ x ∈ cyc, Z x = false) :
    ∀ x ∈ cyc, A x = false := by
  have hmin : ∀ m : Nat, ∀ x ∈ cyc, A x = true → rk x = m → False := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro x hxMem hxA hxr
        obtain ⟨y, hyMem, hxy⟩ := pg_cycle_has_succ hne hw hxMem
        obtain ⟨hyA, hlt⟩ := hstep x y hxA (hnoZ x hxMem) hxy
        exact ih (rk y) (hxr ▸ hlt) y hyMem hyA rfl
  intro x hx
  cases ha : A x with
  | false => rfl
  | true => exact False.elim (hmin (rk x) x hx ha rfl)

/-- Winning-region partition `(winEven, winOdd, stratEven, stratOdd)` of an active subarena. -/
structure ArenaPartition (V : Nat) where
  -- Computed Even winning region inside `U`.
  winEven : VSet V
  -- Computed Odd winning region inside `U`.
  winOdd : VSet V
  -- Synthesized Even positional strategy.
  stratEven : EvenPosStrat V
  -- Synthesized Odd positional strategy.
  stratOdd : OddPosStrat V

/-- Select winning region for `pl` (`false` = Even, `true` = Odd). -/
def ArenaPartition.winFor {V : Nat} (P : ArenaPartition V) (pl : Bool) : VSet V :=
  if pl then P.winOdd else P.winEven

/-- Select positional strategy for `pl` (`false` = Even, `true` = Odd). -/
def ArenaPartition.stratFor {V : Nat} (P : ArenaPartition V) (pl : Bool) : Fin V → Fin V :=
  if pl then P.stratOdd else P.stratEven

/-- Assemble an `ArenaPartition V` from player `pl` and opponent `!pl` components. -/
def ArenaPartition.ofPlayer {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) : ArenaPartition V :=
  if pl then ⟨W_opp, W_pl, σ_opp, σ_pl⟩ else ⟨W_pl, W_opp, σ_pl, σ_opp⟩

private theorem pg_ofPlayer_win_self {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).winFor pl = W_pl := by
  cases pl <;> rfl

private theorem pg_ofPlayer_win_opp {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).winFor (!pl) = W_opp := by
  cases pl <;> rfl

private theorem pg_ofPlayer_strat_self {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).stratFor pl = σ_pl := by
  cases pl <;> rfl

private theorem pg_ofPlayer_strat_opp {V : Nat} (pl : Bool) (W_pl W_opp : VSet V)
    (σ_pl σ_opp : Fin V → Fin V) :
    (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp).stratFor (!pl) = σ_opp := by
  cases pl <;> rfl

private def pg_zPatchStrat {V : Nat} (Z A : VSet V) (sZ sA sDef : Fin V → Fin V)
    (v : Fin V) : Fin V :=
  if Z v then sZ v else if A v then sA v else sDef v

private theorem pg_zPatchStrat_first {V : Nat} {Z : VSet V} (A : VSet V)
    (sZ sA sDef : Fin V → Fin V) {v : Fin V} (hZ : Z v = true) :
    pg_zPatchStrat Z A sZ sA sDef v = sZ v := by
  dsimp only [pg_zPatchStrat]; rw [hZ]; rfl

private theorem pg_zPatchStrat_second {V : Nat} {Z A : VSet V}
    (sZ sA sDef : Fin V → Fin V) {v : Fin V} (hZ : Z v = false) (hA : A v = true) :
    pg_zPatchStrat Z A sZ sA sDef v = sA v := by
  dsimp only [pg_zPatchStrat]; rw [hZ, hA]; rfl

private theorem pg_zPatchStrat_third {V : Nat} {Z A : VSet V}
    (sZ sA sDef : Fin V → Fin V) {v : Fin V} (hZ : Z v = false) (hA : A v = false) :
    pg_zPatchStrat Z A sZ sA sDef v = sDef v := by
  dsimp only [pg_zPatchStrat]; rw [hZ, hA]; rfl

/-- Zielonka's recursive subarena solver bounded by vertex-cardinality budget `n`. -/
def zielonkaAux {V P : Nat} (G : ParityGame V P) : (n : Nat) → VSet V → ArenaPartition V
  | 0, _ => ⟨fun _ => false, fun _ => false, id, id⟩
  | n + 1, U =>
      match (List.finRange V).find? U with
      | none => ⟨fun _ => false, fun _ => false, id, id⟩
      | some _ =>
          let p := pg_maxPrioInSet G U
          let pl : Bool := p % 2 == 1
          let Z : VSet V := fun v => U v && decide ((G.prio v).val = p)
          let A₁ := attractor G U pl Z
          let U₁ := vsetDiff U A₁
          let P₁ := zielonkaAux G n U₁
          let W_opp1 := P₁.winFor (!pl)
          let σ_pl1 := P₁.stratFor pl
          let σ_opp1 := P₁.stratFor (!pl)
          match (List.finRange V).find? W_opp1 with
          | none =>
              let σ_pl := pg_zPatchStrat Z A₁ (pg_defaultSucc G U) (attrStrat G U pl Z) σ_pl1
              ArenaPartition.ofPlayer pl U (fun _ => false) σ_pl id
          | some _ =>
              let B := attractor G U (!pl) W_opp1
              let U₂ := vsetDiff U B
              let P₂ := zielonkaAux G n U₂
              let W_pl2 := P₂.winFor pl
              let W_opp2 := P₂.winFor (!pl)
              let σ_pl2 := P₂.stratFor pl
              let σ_opp2 := P₂.stratFor (!pl)
              let W_opp := vsetUnion W_opp2 B
              let σ_opp := pg_zPatchStrat W_opp1 B σ_opp1 (attrStrat G U (!pl) W_opp1) σ_opp2
              ArenaPartition.ofPlayer pl W_pl2 W_opp σ_pl2 σ_opp

/-- Full Zielonka winning-region partition and memoryless strategies on `G : ParityGame V P`. -/
def zielonkaSolve {V P : Nat} (G : ParityGame V P) : ArenaPartition V :=
  zielonkaAux G V (fun _ => true)

private def pg_ZielonkaValid {V P : Nat} (G : ParityGame V P) (U : VSet V)
    (R : ArenaPartition V) : Prop :=
  (∀ v : Fin V, U v = (R.winEven v || R.winOdd v)) ∧
  (∀ v : Fin V, ¬ (R.winEven v = true ∧ R.winOdd v = true)) ∧
  pg_InArenaWinning G U false R.winEven R.stratEven ∧
  pg_InArenaWinning G U true R.winOdd R.stratOdd

private theorem pg_zielonkaValid_winFor {V P : Nat} {G : ParityGame V P} {U : VSet V}
    {R : ArenaPartition V} (h : pg_ZielonkaValid G U R) (pl : Bool) :
    pg_InArenaWinning G U pl (R.winFor pl) (R.stratFor pl) ∧
    (∀ v : Fin V, U v = (R.winFor pl v || R.winFor (!pl) v)) ∧
    (∀ v : Fin V, ¬ (R.winFor pl v = true ∧ R.winFor (!pl) v = true)) := by
  obtain ⟨hcov, hdisj, hev, hod⟩ := h
  cases pl with
  | false =>
      exact ⟨hev, hcov, hdisj⟩
  | true =>
      refine ⟨hod, fun v => ?_, fun v ⟨h1, h2⟩ => hdisj v ⟨h2, h1⟩⟩
      dsimp only [ArenaPartition.winFor]
      rw [Bool.or_comm]
      exact hcov v

private theorem pg_zielonkaValid_ofPlayer {V P : Nat} {G : ParityGame V P} {U : VSet V}
    (pl : Bool) {W_pl W_opp : VSet V} {σ_pl σ_opp : Fin V → Fin V}
    (hcov : ∀ v : Fin V, U v = (W_pl v || W_opp v))
    (hdisj : ∀ v : Fin V, ¬ (W_pl v = true ∧ W_opp v = true))
    (hpl : pg_InArenaWinning G U pl W_pl σ_pl)
    (hopp : pg_InArenaWinning G U (!pl) W_opp σ_opp) :
    pg_ZielonkaValid G U (ArenaPartition.ofPlayer pl W_pl W_opp σ_pl σ_opp) := by
  cases pl with
  | false =>
      exact ⟨hcov, hdisj, hpl, hopp⟩
  | true =>
      refine ⟨fun v => ?_, fun v ⟨h1, h2⟩ => hdisj v ⟨h2, h1⟩, hopp, hpl⟩
      dsimp only [ArenaPartition.ofPlayer]
      rw [Bool.or_comm]
      exact hcov v

private theorem pg_empty_arenaWinning {V P : Nat} (G : ParityGame V P) (U : VSet V)
    (pl : Bool) (σ : Fin V → Fin V) :
    pg_InArenaWinning G U pl (fun _ => false) σ :=
  ⟨fun _ h => Bool.noConfusion h, fun _ h _ => Bool.noConfusion h,
    fun _ _ h _ _ _ => Bool.noConfusion h, fun _ _ h _ _ => Bool.noConfusion h⟩

private theorem pg_zielonkaAux_spec {V P : Nat} (G : ParityGame V P) :
    ∀ (n : Nat) (U : VSet V), IsSubarena G U → vsetCard U ≤ n →
      pg_ZielonkaValid G U (zielonkaAux G n U)
  | 0, U, _, hcard => by
      have hemp : ∀ v : Fin V, U v = false := by
        intro v
        cases hv : U v with
        | false => rfl
        | true =>
            have hc0 : vsetCard (fun _ : Fin V => false) = 0 := by simp [vsetCard]
            have hlt : vsetCard (fun _ : Fin V => false) < vsetCard U :=
              pg_vsetCard_lt_of_sub_witness (fun _ h => Bool.noConfusion h) rfl hv
            omega
      dsimp only [zielonkaAux]
      exact ⟨fun v => by rw [hemp v]; rfl, fun _ ⟨h, _⟩ => Bool.noConfusion h,
        pg_empty_arenaWinning G U false id, pg_empty_arenaWinning G U true id⟩
  | n + 1, U, hU, hcard => by
      dsimp only [zielonkaAux]
      cases hfU : (List.finRange V).find? U with
      | none =>
          dsimp only []
          have hemp : ∀ v : Fin V, U v = false := fun v =>
            Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfU v (List.mem_finRange v))
          exact ⟨fun v => by rw [hemp v]; rfl, fun _ ⟨h, _⟩ => Bool.noConfusion h,
            pg_empty_arenaWinning G U false id, pg_empty_arenaWinning G U true id⟩
      | some v₀ =>
          dsimp only []
          have hv₀U : U v₀ = true := pg_find_fin_spec hfU
          let p := pg_maxPrioInSet G U
          let pl : Bool := p % 2 == 1
          let Z : VSet V := fun v => U v && decide ((G.prio v).val = p)
          let A₁ := attractor G U pl Z
          let U₁ := vsetDiff U A₁
          obtain ⟨z₀, hz₀U, hz₀P⟩ := pg_maxPrioInSet_attained G hv₀U
          have hz₀Z : Z z₀ = true := by
            dsimp only [Z]; rw [hz₀U, decide_eq_true hz₀P]; rfl
          have hz₀A : A₁ z₀ = true :=
            pg_attrIter_mono G U pl Z (Nat.zero_le (V + 1)) z₀ (by
              dsimp only [attrIter]; rw [hz₀U, hz₀Z]; rfl)
          have hsubU1 : vsetSub U₁ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
          have hz₀U1 : U₁ z₀ = false := by dsimp only [U₁, vsetDiff]; rw [hz₀A]; simp
          have hcard1 : vsetCard U₁ ≤ n := by
            have := pg_vsetCard_lt_of_sub_witness hsubU1 hz₀U1 hz₀U; omega
          obtain ⟨hSub1, hTrap1⟩ := subarena_diff_attractor G hU pl Z
          have ih1 := pg_zielonkaAux_spec G n U₁ hSub1 hcard1
          obtain ⟨hWinPl1, hCov1, hDisj1⟩ := pg_zielonkaValid_winFor ih1 pl
          obtain ⟨hWinOpp1, _, _⟩ := pg_zielonkaValid_winFor ih1 (!pl)
          let W_pl1 := (zielonkaAux G n U₁).winFor pl
          let W_opp1 := (zielonkaAux G n U₁).winFor (!pl)
          let σ_pl1 := (zielonkaAux G n U₁).stratFor pl
          let σ_opp1 := (zielonkaAux G n U₁).stratFor (!pl)
          cases hfOpp : (List.finRange V).find? W_opp1 with
          | none =>
              dsimp only []
              have hOppEmpty : ∀ v : Fin V, W_opp1 v = false := fun v =>
                Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfOpp v (List.mem_finRange v))
              have hPlEqU1 : ∀ v : Fin V, W_pl1 v = U₁ v := by
                intro v; have hc := hCov1 v; change U₁ v = (W_pl1 v || W_opp1 v) at hc
                rw [hOppEmpty v, Bool.or_false] at hc; exact hc.symm
              let σ_pl := pg_zPatchStrat Z A₁ (pg_defaultSucc G U) (attrStrat G U pl Z) σ_pl1
              apply pg_zielonkaValid_ofPlayer pl
              · intro v; rw [Bool.or_false]
              · intro v ⟨_, hf⟩; cases hf
              · refine ⟨fun _ h => h, ?_, ?_, ?_⟩
                · intro v hvU hown
                  cases hZv : Z v with
                  | true =>
                      rw [pg_zPatchStrat_first _ _ _ _ hZv]
                      exact pg_defaultSucc_spec G hU hvU
                  | false =>
                      cases hAv : A₁ v with
                      | true =>
                          rw [pg_zPatchStrat_second _ _ _ hZv hAv]
                          obtain ⟨huA, hadj, _⟩ := (attrStrat_rank_lt G hU pl Z hAv hZv).1 hown
                          exact ⟨pg_attrIter_sub_U G U pl Z (V + 1) _ huA, hadj⟩
                      | false =>
                          rw [pg_zPatchStrat_third _ _ _ hZv hAv]
                          have hvU1 : U₁ v = true := by
                            show (U v && !A₁ v) = true; rw [hvU, hAv]; rfl
                          have hvW1 : W_pl1 v = true := by rw [hPlEqU1]; exact hvU1
                          obtain ⟨huW1, hadj⟩ := hWinPl1.2.1 v hvW1 hown
                          exact ⟨hsubU1 _ (hWinPl1.1 _ huW1), hadj⟩
                · intro v u _ huU _ _; exact huU
                · intro cyc w hwU hne hwalk
                  have hallU : ∀ x ∈ cyc, U x = true := by
                    have hcl : ∀ a b, U a = true → pg_regionEdge G pl U σ_pl a b = true →
                        U b = true := fun _ _ _ he =>
                      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1 |>.2
                    exact (pg_walk_stays_in_closed hcl hwU hwalk).2
                  cases hAnyZ : cyc.any Z with
                  | true =>
                      obtain ⟨z, hzMem, hzZ⟩ := List.any_eq_true.mp hAnyZ
                      have hzP : (G.prio z).val = p :=
                        of_decide_eq_true ((Bool.and_eq_true _ _).mp hzZ).2
                      have hge : p ≤ maxPrioList G cyc := hzP ▸ pg_maxPrioList_ge_mem G hzMem
                      have hle : maxPrioList G cyc ≤ p :=
                        pg_maxPrioList_le_of_all G hne (fun x hx => pg_maxPrioInSet_ge G U (hallU x hx))
                      have heqP : maxPrioList G cyc = p := by omega
                      rw [heqP]
                  | false =>
                      have hnoZ : ∀ x ∈ cyc, Z x = false := fun x hx => by
                        cases hzx : Z x with
                        | false => rfl
                        | true =>
                            have : cyc.any Z = true := List.any_eq_true.mpr ⟨x, hx, hzx⟩
                            rw [hAnyZ] at this; cases this
                      have hstepA : ∀ a b, A₁ a = true → Z a = false →
                          pg_regionEdge G pl U σ_pl a b = true →
                          A₁ b = true ∧ attrRank G U pl Z b < attrRank G U pl Z a := by
                        intro a b haA haZ he
                        obtain ⟨⟨_, hbU⟩, hmv⟩ := (Bool.and_eq_true _ _).mp he |>.imp_left
                          (Bool.and_eq_true _ _).mp
                        have hrl := attrStrat_rank_lt G hU pl Z haA haZ
                        refine if ho : (G.owner a == pl) = true then ?_ else ?_
                        · rw [pg_ite_pos ho] at hmv
                          have hbEq : b = σ_pl a := of_decide_eq_true hmv
                          have hσEq : σ_pl a = attrStrat G U pl Z a := by
                            dsimp -zeta only [σ_pl, pg_zPatchStrat]; rw [haZ, haA]; rfl
                          rw [hbEq, hσEq]
                          obtain ⟨hbA, _, hlt⟩ := hrl.1 ho
                          exact ⟨hbA, hlt⟩
                        · rw [pg_ite_neg ho] at hmv
                          have hopp : (G.owner a != pl) = true :=
                            bne_iff_ne.mpr (fun he => ho (beq_iff_eq.mpr he))
                          exact hrl.2 hopp b hbU hmv
                      have hnoA := pg_cycle_avoids_rank_drop (attrRank G U pl Z) hstepA hne hwalk hnoZ
                      have hallW1 : ∀ x ∈ cyc, W_pl1 x = true := fun x hx => by
                        rw [hPlEqU1]; show (U x && !A₁ x) = true
                        rw [hallU x hx, hnoA x hx]; rfl
                      have hwMem : w ∈ cyc := pg_isWalk_end_mem hne hwalk
                      have hwW1 : W_pl1 w = true := hallW1 w hwMem
                      have hwalk1 : IsWalk (pg_regionEdge G pl W_pl1 σ_pl1) cyc w w := by
                        have hconv : ∀ {ls : List (Fin V)} {cur : Fin V},
                            W_pl1 cur = true → (∀ x ∈ ls, W_pl1 x = true) →
                            IsWalk (pg_regionEdge G pl U σ_pl) ls cur w →
                            IsWalk (pg_regionEdge G pl W_pl1 σ_pl1) ls cur w := by
                          intro ls
                          induction ls with
                          | nil => intro _ _ _ h; exact h
                          | cons y ys ihy =>
                              intro cur hcur hallL ⟨he, hr⟩
                              have hyW1 := hallL y List.mem_cons_self
                              have hcurU1 : U₁ cur = true := hWinPl1.1 cur hcur
                              have hcurA : A₁ cur = false :=
                                Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hcurU1).2
                              have hcurZ : Z cur = false := by
                                cases hzc : Z cur with
                                | false => rfl
                                | true =>
                                    have h0 : A₁ cur = true :=
                                      pg_attrIter_mono G U pl Z (Nat.zero_le _) cur (by
                                        dsimp only [attrIter]
                                        rw [hsubU1 cur hcurU1, hzc]; rfl)
                                    rw [hcurA] at h0; cases h0
                              have hσEq : σ_pl cur = σ_pl1 cur := by
                                dsimp -zeta only [σ_pl, pg_zPatchStrat]; rw [hcurZ, hcurA]; rfl
                              obtain ⟨_, hmv⟩ := (Bool.and_eq_true _ _).mp he
                              have he1 : pg_regionEdge G pl W_pl1 σ_pl1 cur y = true := by
                                dsimp only [pg_regionEdge]
                                rw [hcur, hyW1, Bool.and_self, Bool.true_and, ← hσEq]
                                exact hmv
                              exact ⟨he1, ihy hyW1 (fun x hx => hallL x (List.mem_cons_of_mem y hx)) hr⟩
                        exact hconv hwW1 hallW1 hwalk
                      exact hWinPl1.2.2.2 cyc w hwW1 hne hwalk1
              · exact pg_empty_arenaWinning G U (!pl) id
          | some w₀ =>
              dsimp only []
              have hw₀W1 : W_opp1 w₀ = true := pg_find_fin_spec hfOpp
              have hw₀U1 : U₁ w₀ = true := hWinOpp1.1 w₀ hw₀W1
              have hw₀U : U w₀ = true := hsubU1 w₀ hw₀U1
              let B := attractor G U (!pl) W_opp1
              let U₂ := vsetDiff U B
              have hB_sub_U : vsetSub B U := pg_attrIter_sub_U G U (!pl) W_opp1 (V + 1)
              have hW1SubB : vsetSub W_opp1 B := fun v hv =>
                pg_attrIter_mono G U (!pl) W_opp1 (Nat.zero_le (V + 1)) v (by
                  dsimp only [attrIter]; rw [hsubU1 v (hWinOpp1.1 v hv), hv]; rfl)
              have hw₀B : B w₀ = true := hW1SubB w₀ hw₀W1
              have hsubU2 : vsetSub U₂ U := fun v hv => (Bool.and_eq_true _ _).mp hv |>.1
              have hw₀U2 : U₂ w₀ = false := by show (U w₀ && !B w₀) = false; rw [hw₀B]; simp
              have hcard2 : vsetCard U₂ ≤ n := by
                have := pg_vsetCard_lt_of_sub_witness hsubU2 hw₀U2 hw₀U; omega
              obtain ⟨hSub2, hTrap2⟩ := subarena_diff_attractor G hU (!pl) W_opp1
              have ih2 := pg_zielonkaAux_spec G n U₂ hSub2 hcard2
              obtain ⟨hWinPl2, hCov2, hDisj2⟩ := pg_zielonkaValid_winFor ih2 pl
              obtain ⟨hWinOpp2, _, _⟩ := pg_zielonkaValid_winFor ih2 (!pl)
              let W_pl2 := (zielonkaAux G n U₂).winFor pl
              let W_opp2 := (zielonkaAux G n U₂).winFor (!pl)
              let σ_pl2 := (zielonkaAux G n U₂).stratFor pl
              let σ_opp2 := (zielonkaAux G n U₂).stratFor (!pl)
              let W_opp := vsetUnion W_opp2 B
              let σ_opp := pg_zPatchStrat W_opp1 B σ_opp1 (attrStrat G U (!pl) W_opp1) σ_opp2
              apply pg_zielonkaValid_ofPlayer pl
              · intro v
                have hc2 : (U v && !B v) = (W_pl2 v || W_opp2 v) := hCov2 v
                have h1Sub : W_pl2 v = true → (U v && !B v) = true := hWinPl2.1 v
                have h2Sub : W_opp2 v = true → (U v && !B v) = true := hWinOpp2.1 v
                have hBS : B v = true → U v = true := hB_sub_U v
                show U v = (W_pl2 v || (W_opp2 v || B v))
                cases hvU : U v <;> cases hvB : B v <;>
                  cases hw1 : W_pl2 v <;> cases hw2 : W_opp2 v <;>
                  simp [hvU, hvB, hw1, hw2] at hc2 h1Sub h2Sub hBS ⊢
              · intro v ⟨h1, h2⟩
                rcases (Bool.or_eq_true _ _).mp h2 with hw2 | hvB
                · exact hDisj2 v ⟨h1, hw2⟩
                · have hsub : (U v && !(B v)) = true := hWinPl2.1 v h1
                  have hvBt : B v = true := hvB
                  simp [hvBt] at hsub
              · refine ⟨fun v hv => hsubU2 v (hWinPl2.1 v hv), hWinPl2.2.1, ?_, hWinPl2.2.2.2⟩
                intro v u hvW huU hownF hadj
                have hvU2 : U₂ v = true := hWinPl2.1 v hvW
                have hownOpp : (G.owner v == !pl) = true := by
                  cases ho : G.owner v <;> cases hp : (pl : Bool) <;> simp [ho, hp] at hownF ⊢
                have huU2 : U₂ u = true := hTrap2 v u hvU2 huU hownOpp hadj
                exact hWinPl2.2.2.1 v u hvW huU2 hownF hadj
              · have hWopp_sub_U : vsetSub W_opp U := fun v hv =>
                  (Bool.or_eq_true _ _).mp hv |>.elim
                    (fun h => hsubU2 v (hWinOpp2.1 v h)) (hB_sub_U v)
                have hW1_trap_pl : ∀ v u, W_opp1 v = true → U u = true →
                    (G.owner v == !pl) = false → G.adj v u = true → W_opp1 u = true := by
                  intro v u hvW1 huU hownF hadj
                  have hvU1 : U₁ v = true := hWinOpp1.1 v hvW1
                  have hownPl : (G.owner v == pl) = true := by
                    cases ho : G.owner v <;> cases hp : (pl : Bool) <;> simp [ho, hp] at hownF ⊢
                  have huU1 : U₁ u = true := hTrap1 v u hvU1 huU hownPl hadj
                  exact hWinOpp1.2.2.1 v u hvW1 huU1 hownF hadj
                refine ⟨hWopp_sub_U, ?_, ?_, ?_⟩
                · intro v hvW hown
                  cases hw1 : W_opp1 v with
                  | true =>
                      rw [pg_zPatchStrat_first _ _ _ _ hw1]
                      obtain ⟨huW1, hadj⟩ := hWinOpp1.2.1 v hw1 hown
                      exact ⟨(Bool.or_eq_true _ _).mpr (Or.inr (hW1SubB _ huW1)), hadj⟩
                  | false =>
                      cases hvB : B v with
                      | true =>
                          rw [pg_zPatchStrat_second _ _ _ hw1 hvB]
                          obtain ⟨huB, hadj, _⟩ := (attrStrat_rank_lt G hU (!pl) W_opp1 hvB hw1).1 hown
                          exact ⟨(Bool.or_eq_true _ _).mpr (Or.inr huB), hadj⟩
                      | false =>
                          rw [pg_zPatchStrat_third _ _ _ hw1 hvB]
                          have hvW2 : W_opp2 v = true := by
                            have h' : (W_opp2 v || B v) = true := hvW
                            rw [hvB, Bool.or_false] at h'; exact h'
                          obtain ⟨huW2, hadj⟩ := hWinOpp2.2.1 v hvW2 hown
                          exact ⟨(Bool.or_eq_true _ _).mpr (Or.inl huW2), hadj⟩
                · intro v u hvW huU hownF hadj
                  cases hvB : B v with
                  | true =>
                      cases hw1 : W_opp1 v with
                      | true =>
                          have huW1 := hW1_trap_pl v u hw1 huU hownF hadj
                          exact (Bool.or_eq_true _ _).mpr (Or.inr (hW1SubB u huW1))
                      | false =>
                          have hopp : (G.owner v != !pl) = true := by
                            cases ho : G.owner v <;> cases hp : (pl : Bool) <;> simp [ho, hp] at hownF ⊢
                          obtain ⟨huB, _⟩ := (attrStrat_rank_lt G hU (!pl) W_opp1 hvB hw1).2
                            hopp u huU hadj
                          exact (Bool.or_eq_true _ _).mpr (Or.inr huB)
                  | false =>
                      have hvW2 : W_opp2 v = true := by
                        have h' : (W_opp2 v || B v) = true := hvW
                        rw [hvB, Bool.or_false] at h'; exact h'
                      cases huB : B u with
                      | true => exact (Bool.or_eq_true _ _).mpr (Or.inr huB)
                      | false =>
                          have huU2 : U₂ u = true := by
                            show (U u && !B u) = true; rw [huU, huB]; rfl
                          have huW2 := hWinOpp2.2.2.1 v u hvW2 huU2 hownF hadj
                          exact (Bool.or_eq_true _ _).mpr (Or.inl huW2)
                · intro cyc w hwW hne hwalk
                  have hW1_closed : ∀ a b, W_opp1 a = true →
                      pg_regionEdge G (!pl) W_opp σ_opp a b = true → W_opp1 b = true := by
                    intro a b haW1 he
                    obtain ⟨⟨_, hbW⟩, hmv⟩ := (Bool.and_eq_true _ _).mp he |>.imp_left
                      (Bool.and_eq_true _ _).mp
                    refine if ho : (G.owner a == !pl) = true then ?_ else ?_
                    · rw [pg_ite_pos ho] at hmv
                      have hbEq : b = σ_opp a := of_decide_eq_true hmv
                      have hσEq : σ_opp a = σ_opp1 a := by
                        dsimp -zeta only [σ_opp, pg_zPatchStrat]; rw [haW1]; rfl
                      rw [hbEq, hσEq]
                      exact (hWinOpp1.2.1 a haW1 ho).1
                    · rw [pg_ite_neg ho] at hmv
                      have hoF : (G.owner a == !pl) = false :=
                        Bool.eq_false_iff.mpr ho
                      exact hW1_trap_pl a b haW1 (hWopp_sub_U b hbW) hoF hmv
                  cases hAnyW1 : cyc.any W_opp1 with
                  | true =>
                      obtain ⟨z, hzMem, hzW1⟩ := List.any_eq_true.mp hAnyW1
                      obtain ⟨hwW1, hallW1⟩ := pg_cycle_all_in_closed hW1_closed hwalk hzMem hzW1
                      have hwalk1 : IsWalk (pg_regionEdge G (!pl) W_opp1 σ_opp1) cyc w w := by
                        have hconv : ∀ {ls : List (Fin V)} {cur : Fin V},
                            W_opp1 cur = true → (∀ x ∈ ls, W_opp1 x = true) →
                            IsWalk (pg_regionEdge G (!pl) W_opp σ_opp) ls cur w →
                            IsWalk (pg_regionEdge G (!pl) W_opp1 σ_opp1) ls cur w := by
                          intro ls; induction ls with
                          | nil => intro _ _ _ h; exact h
                          | cons y ys ihy =>
                              intro cur hcur hallL ⟨he, hr⟩
                              have hyW1 := hallL y List.mem_cons_self
                              have hσEq : σ_opp cur = σ_opp1 cur := by
                                dsimp -zeta only [σ_opp, pg_zPatchStrat]; rw [hcur]; rfl
                              obtain ⟨_, hmv⟩ := (Bool.and_eq_true _ _).mp he
                              have he1 : pg_regionEdge G (!pl) W_opp1 σ_opp1 cur y = true := by
                                dsimp only [pg_regionEdge]
                                rw [hcur, hyW1, Bool.and_self, Bool.true_and, ← hσEq]
                                exact hmv
                              exact ⟨he1, ihy hyW1
                                (fun x hx => hallL x (List.mem_cons_of_mem y hx)) hr⟩
                        exact hconv hwW1 hallW1 hwalk
                      exact hWinOpp1.2.2.2 cyc w hwW1 hne hwalk1
                  | false =>
                      have hnoW1 : ∀ x ∈ cyc, W_opp1 x = false := fun x hx => by
                        cases hwx : W_opp1 x with
                        | false => rfl
                        | true =>
                            have : cyc.any W_opp1 = true := List.any_eq_true.mpr ⟨x, hx, hwx⟩
                            rw [hAnyW1] at this; cases this
                      have hstepB : ∀ a b, B a = true → W_opp1 a = false →
                          pg_regionEdge G (!pl) W_opp σ_opp a b = true →
                          B b = true ∧ attrRank G U (!pl) W_opp1 b < attrRank G U (!pl) W_opp1 a := by
                        intro a b haB haW1 he
                        obtain ⟨⟨_, hbW⟩, hmv⟩ := (Bool.and_eq_true _ _).mp he |>.imp_left
                          (Bool.and_eq_true _ _).mp
                        have hrl := attrStrat_rank_lt G hU (!pl) W_opp1 haB haW1
                        refine if ho : (G.owner a == !pl) = true then ?_ else ?_
                        · rw [pg_ite_pos ho] at hmv
                          have hbEq : b = σ_opp a := of_decide_eq_true hmv
                          have hσEq : σ_opp a = attrStrat G U (!pl) W_opp1 a := by
                            dsimp -zeta only [σ_opp, pg_zPatchStrat]; rw [haW1, haB]; rfl
                          rw [hbEq, hσEq]
                          obtain ⟨hbB, _, hlt⟩ := hrl.1 ho
                          exact ⟨hbB, hlt⟩
                        · rw [pg_ite_neg ho] at hmv
                          have hopp : (G.owner a != !pl) = true :=
                            bne_iff_ne.mpr (fun he => ho (beq_iff_eq.mpr he))
                          exact hrl.2 hopp b (hWopp_sub_U b hbW) hmv
                      have hnoB := pg_cycle_avoids_rank_drop (attrRank G U (!pl) W_opp1)
                        hstepB hne hwalk hnoW1
                      have hallW : ∀ x ∈ cyc, W_opp x = true := by
                        have hcl : ∀ a b, W_opp a = true →
                            pg_regionEdge G (!pl) W_opp σ_opp a b = true → W_opp b = true :=
                          fun _ _ _ he =>
                            (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1 |>.2
                        exact (pg_walk_stays_in_closed hcl hwW hwalk).2
                      have hallW2 : ∀ x ∈ cyc, W_opp2 x = true := fun x hx => by
                        have hxW : (W_opp2 x || B x) = true := hallW x hx
                        rw [hnoB x hx, Bool.or_false] at hxW; exact hxW
                      have hwMem : w ∈ cyc := pg_isWalk_end_mem hne hwalk
                      have hwW2 : W_opp2 w = true := hallW2 w hwMem
                      have hwalk2 : IsWalk (pg_regionEdge G (!pl) W_opp2 σ_opp2) cyc w w := by
                        have hconv : ∀ {ls : List (Fin V)} {cur : Fin V},
                            W_opp2 cur = true → (∀ x ∈ ls, W_opp2 x = true) →
                            IsWalk (pg_regionEdge G (!pl) W_opp σ_opp) ls cur w →
                            IsWalk (pg_regionEdge G (!pl) W_opp2 σ_opp2) ls cur w := by
                          intro ls; induction ls with
                          | nil => intro _ _ _ h; exact h
                          | cons y ys ihy =>
                              intro cur hcur hallL ⟨he, hr⟩
                              have hyW2 := hallL y List.mem_cons_self
                              have hcurU2 : U₂ cur = true := hWinOpp2.1 cur hcur
                              have hcurB : B cur = false :=
                                Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hcurU2).2
                              have hcurW1 : W_opp1 cur = false := by
                                cases hw1 : W_opp1 cur with
                                | false => rfl
                                | true =>
                                    have hb := hW1SubB cur hw1
                                    rw [hcurB] at hb; cases hb
                              have hσEq : σ_opp cur = σ_opp2 cur := by
                                dsimp -zeta only [σ_opp, pg_zPatchStrat]; rw [hcurW1, hcurB]; rfl
                              obtain ⟨_, hmv⟩ := (Bool.and_eq_true _ _).mp he
                              have he2 : pg_regionEdge G (!pl) W_opp2 σ_opp2 cur y = true := by
                                dsimp only [pg_regionEdge]
                                rw [hcur, hyW2, Bool.and_self, Bool.true_and, ← hσEq]
                                exact hmv
                              exact ⟨he2, ihy hyW2
                                (fun x hx => hallL x (List.mem_cons_of_mem y hx)) hr⟩
                        exact hconv hwW2 hallW2 hwalk
                      exact hWinOpp2.2.2.2 cyc w hwW2 hne hwalk2

private def pg_globalizeStrat {V P : Nat} (G : ParityGame V P) (W : VSet V)
    (σ : Fin V → Fin V) (v : Fin V) : Fin V :=
  if W v then σ v else pg_defaultSucc G (fun _ => true) v

private theorem pg_inArena_to_evenWinning {V P : Nat} {G : ParityGame V P}
    {W : VSet V} {σ : Fin V → Fin V}
    (hW : pg_InArenaWinning G (fun _ => true) false W σ)
    {v₀ : Fin V} (hv₀ : W v₀ = true) :
    IsEvenWinningStratFrom G (pg_globalizeStrat G W σ) v₀ := by
  have hAll : IsSubarena G (fun _ => true) := fun v _ =>
    let ⟨u, hadj⟩ := G.has_succ v; ⟨u, rfl, hadj⟩
  let σg := pg_globalizeStrat G W σ
  have hval : ValidEvenStrat G σg := by
    intro v hown
    cases hw : W v with
    | true =>
        have hσv : σg v = σ v := by dsimp only [σg, pg_globalizeStrat]; rw [hw]; rfl
        rw [hσv]; exact (hW.2.1 v hw (by rw [hown]; rfl)).2
    | false =>
        have hσv : σg v = pg_defaultSucc G (fun _ => true) v := by
          dsimp only [σg, pg_globalizeStrat]; rw [hw]; rfl
        rw [hσv]; exact (pg_defaultSucc_spec G hAll rfl).2
  have hclosed : ∀ a b, W a = true → evenSubgraphEdge G σg a b = true →
      W b = true ∧ pg_regionEdge G false W σ a b = true := by
    intro a b haW he
    dsimp only [evenSubgraphEdge] at he
    cases hoa : G.owner a with
    | false =>
        simp [hoa] at he
        have hσEq : σg a = σ a := by dsimp only [σg, pg_globalizeStrat]; rw [haW]; rfl
        rw [he, hσEq]
        obtain ⟨hbW', _⟩ := hW.2.1 a haW (by rw [hoa]; rfl)
        exact ⟨hbW', by simp [pg_regionEdge, haW, hbW', hoa]⟩
    | true =>
        simp [hoa] at he
        have hbW := hW.2.2.1 a b haW rfl (by rw [hoa]; rfl) he
        exact ⟨hbW, by simp [pg_regionEdge, haW, hbW, hoa, he]⟩
  refine ⟨hval, fun stem cyc w hst hne hcyc => ?_⟩
  have hwW : W w = true :=
    (pg_walk_stays_in_closed (fun a b ha he => (hclosed a b ha he).1) hv₀ hst).1
  have hcycReg : IsWalk (pg_regionEdge G false W σ) cyc w w := by
    have hconv : ∀ {ls : List (Fin V)} {cur : Fin V},
        W cur = true → IsWalk (evenSubgraphEdge G σg) ls cur w →
        IsWalk (pg_regionEdge G false W σ) ls cur w := by
      intro ls; induction ls with
      | nil => intro _ _ h; exact h
      | cons y ys ihy =>
          intro cur hcur ⟨he, hr⟩
          obtain ⟨hyW, heR⟩ := hclosed cur y hcur he
          exact ⟨heR, ihy hyW hr⟩
    exact hconv hwW hcyc
  have hpar := hW.2.2.2 cyc w hwW hne hcycReg
  rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with h0 | h1
  · exact h0
  · rw [h1] at hpar; cases hpar

private theorem pg_inArena_to_oddWinning {V P : Nat} {G : ParityGame V P}
    {W : VSet V} {σ : Fin V → Fin V}
    (hW : pg_InArenaWinning G (fun _ => true) true W σ)
    {v₀ : Fin V} (hv₀ : W v₀ = true) :
    IsOddWinningStratFrom G (pg_globalizeStrat G W σ) v₀ := by
  have hAll : IsSubarena G (fun _ => true) := fun v _ =>
    let ⟨u, hadj⟩ := G.has_succ v; ⟨u, rfl, hadj⟩
  let σg := pg_globalizeStrat G W σ
  have hval : ValidOddStrat G σg := by
    intro v hown
    cases hw : W v with
    | true =>
        have hσv : σg v = σ v := by dsimp only [σg, pg_globalizeStrat]; rw [hw]; rfl
        rw [hσv]; exact (hW.2.1 v hw (by rw [hown]; rfl)).2
    | false =>
        have hσv : σg v = pg_defaultSucc G (fun _ => true) v := by
          dsimp only [σg, pg_globalizeStrat]; rw [hw]; rfl
        rw [hσv]; exact (pg_defaultSucc_spec G hAll rfl).2
  have hclosed : ∀ a b, W a = true → oddSubgraphEdge G σg a b = true →
      W b = true ∧ pg_regionEdge G true W σ a b = true := by
    intro a b haW he
    dsimp only [oddSubgraphEdge] at he
    cases hoa : G.owner a with
    | true =>
        simp [hoa] at he
        have hσEq : σg a = σ a := by dsimp only [σg, pg_globalizeStrat]; rw [haW]; rfl
        rw [he, hσEq]
        obtain ⟨hbW, _⟩ := hW.2.1 a haW (by rw [hoa]; rfl)
        exact ⟨hbW, by simp [pg_regionEdge, haW, hbW, hoa]⟩
    | false =>
        simp [hoa] at he
        have hbW := hW.2.2.1 a b haW rfl (by rw [hoa]; rfl) he
        exact ⟨hbW, by simp [pg_regionEdge, haW, hbW, hoa, he]⟩
  refine ⟨hval, fun stem cyc w hst hne hcyc => ?_⟩
  have hwW : W w = true :=
    (pg_walk_stays_in_closed (fun a b ha he => (hclosed a b ha he).1) hv₀ hst).1
  have hcycReg : IsWalk (pg_regionEdge G true W σ) cyc w w := by
    have hconv : ∀ {ls : List (Fin V)} {cur : Fin V},
        W cur = true → IsWalk (oddSubgraphEdge G σg) ls cur w →
        IsWalk (pg_regionEdge G true W σ) ls cur w := by
      intro ls; induction ls with
      | nil => intro _ _ h; exact h
      | cons y ys ihy =>
          intro cur hcur ⟨he, hr⟩
          obtain ⟨hyW, heR⟩ := hclosed cur y hcur he
          exact ⟨heR, ihy hyW hr⟩
    exact hconv hwW hcyc
  have hpar := hW.2.2.2 cyc w hwW hne hcycReg
  exact beq_iff_eq.mp hpar

/-- Exact soundness & partition specification of `zielonkaSolve`: `(zielonkaSolve G).winEven` and
`(zielonkaSolve G).winOdd` partition `Fin V` and match `EvenWinsFrom` and `OddWinsFrom`. -/
theorem zielonkaSolve_spec {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    ((zielonkaSolve G).winEven v₀ = true ↔ EvenWinsFrom G v₀) ∧
    ((zielonkaSolve G).winOdd v₀ = true ↔ OddWinsFrom G v₀) ∧
    (zielonkaSolve G).winOdd v₀ = Bool.not ((zielonkaSolve G).winEven v₀) := by
  have hAll : IsSubarena G (fun _ => true) := fun v _ =>
    let ⟨u, hadj⟩ := G.has_succ v; ⟨u, rfl, hadj⟩
  obtain ⟨hcov, hdisj, hev, hod⟩ :=
    pg_zielonkaAux_spec G V (fun _ => true) hAll (vsetCard_le _)
  let R := zielonkaSolve G
  have hpart : R.winOdd v₀ = Bool.not (R.winEven v₀) := by
    have hc := hcov v₀; have hd := hdisj v₀
    change true = (R.winEven v₀ || R.winOdd v₀) at hc
    change ¬ (R.winEven v₀ = true ∧ R.winOdd v₀ = true) at hd
    cases h0 : R.winEven v₀ <;> cases h1 : R.winOdd v₀
    · rw [h0, h1] at hc; cases hc
    · rfl
    · rfl
    · exact False.elim (hd ⟨h0, h1⟩)
  have hevImp : R.winEven v₀ = true → EvenWinsFrom G v₀ := fun h =>
    ⟨pg_globalizeStrat G R.winEven R.stratEven, pg_inArena_to_evenWinning hev h⟩
  have hodImp : R.winOdd v₀ = true → OddWinsFrom G v₀ := fun h =>
    ⟨pg_globalizeStrat G R.winOdd R.stratOdd, pg_inArena_to_oddWinning hod h⟩
  refine ⟨⟨hevImp, fun hEW => ?_⟩, ⟨hodImp, fun hOW => ?_⟩, hpart⟩
  · cases h0 : R.winEven v₀ with
    | true => rfl
    | false =>
        have h1 : R.winOdd v₀ = true := by rw [hpart, h0]; rfl
        exact False.elim (evenWinsFrom_not_oddWinsFrom G v₀ ⟨hEW, hodImp h1⟩)
  · cases h1 : R.winOdd v₀ with
    | true => rfl
    | false =>
        have h0 : R.winEven v₀ = true := by
          cases h0' : R.winEven v₀ with
          | true => rfl
          | false => rw [h0', h1] at hpart; cases hpart
        exact False.elim (evenWinsFrom_not_oddWinsFrom G v₀ ⟨hevImp h0, hOW⟩)

/-- **Positional Determinacy of Finite Parity Games (`parityGame_positional_determinacy`):**
Every vertex `v₀` of a finite `ParityGame V P` admits either a memoryless Even winning strategy or
a memoryless Odd winning strategy, and never both, synthesized by computable `zielonkaSolve`. -/
theorem parityGame_positional_determinacy {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    (EvenWinsFrom G v₀ ∨ OddWinsFrom G v₀) ∧ ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀) := by
  obtain ⟨hE, hO, hpart⟩ := zielonkaSolve_spec G v₀
  refine ⟨?_, evenWinsFrom_not_oddWinsFrom G v₀⟩
  cases h0 : (zielonkaSolve G).winEven v₀ with
  | true => exact Or.inl (hE.mp h0)
  | false =>
      have h1 : (zielonkaSolve G).winOdd v₀ = true := by rw [hpart, h0]; rfl
      exact Or.inr (hO.mp h1)

/-! ## Section 3: Jurdziński Small Progress Measures (`NP ∩ coNP` & Canonical `UP ∩ coUP`) -/

/-- Jurdziński progress tuple assigning a natural-number counter to each priority `0 .. P`. -/
abbrev ProgTuple (P : Nat) := Fin (P + 1) → Nat

/-- Boundedness predicate for a Jurdziński `ProgTuple`: `0` on even coordinates, `≤ V` on odd
coordinates (polynomial bit-length $O(P \log(V + 1))$). -/
def isValidProgTuple (V P : Nat) (t : ProgTuple P) : Bool :=
  (List.finRange (P + 1)).all fun q =>
    if q.val % 2 == 1 then decide (t q ≤ V) else decide (t q = 0)

/-- Extended Jurdziński progress value (`some t` = finite progress tuple, `none` = $\top$). -/
abbrev ProgVal (P : Nat) := Option (ProgTuple P)

/-- Validity check on `ProgVal P`. -/
def isValidProgVal (V P : Nat) : ProgVal P → Bool
  | none => true
  | some t => isValidProgTuple V P t

/-- Candidate Even Jurdziński progress measure $\mu : \text{Fin } V \to M_G \cup \{\top\}$. -/
abbrev EvenProgressMeasure (V P : Nat) := Fin V → ProgVal P

/-- Truncated lexicographic comparison on coordinates `[lo, hi)` from highest priority down to `lo`. -/
def lexCmpRange {P : Nat} (a b : ProgTuple P) (lo : Nat) : (hi : Nat) → hi ≤ P + 1 → Ordering
  | 0, _ => .eq
  | m + 1, hm =>
      if m < lo then .eq
      else
        match compare (a ⟨m, hm⟩) (b ⟨m, hm⟩) with
        | .lt => .lt
        | .gt => .gt
        | .eq => lexCmpRange a b lo m (Nat.le_of_succ_le hm)

/-- Priority-`p` progress relation between two finite tuples (`>` if `p` is odd, `≥` if `p` is even). -/
def pmDomTuple {P : Nat} (p : Nat) (tv tu : ProgTuple P) : Bool :=
  let c := lexCmpRange tv tu p (P + 1) (Nat.le_refl _)
  if p % 2 == 1 then c == .gt else c != .lt

/-- Priority-`p` progress relation $\mu(v) \succeq_p \mu(u)$ on `ProgVal P` ($\top \succeq_p x$ always;
finite `some tv` never dominates $\top = \text{none}$). -/
def pmDomAt {P : Nat} (p : Nat) : ProgVal P → ProgVal P → Bool
  | none, _ => true
  | some _, none => false
  | some tv, some tu => pmDomTuple p tv tu

/-- Single-edge Jurdziński progress check along $v \to u$ at priority $\Omega(v)$. -/
def pmEdgeOk {V P : Nat} (G : ParityGame V P) (μ : EvenProgressMeasure V P) (v u : Fin V) : Bool :=
  pmDomAt (G.prio v).val (μ v) (μ u)

/-- Polynomial-time computable verifier `isEvenProgressMeasure G μ` for Even Jurdziński progress
measures: every tuple is `≤ V` on odd coordinates (`0` on even), Even vertices have SOME outgoing
progress edge, and Odd vertices satisfy progress on ALL outgoing edges. -/
def isEvenProgressMeasure {V P : Nat} (G : ParityGame V P) (μ : EvenProgressMeasure V P) : Bool :=
  (List.finRange V).all fun v =>
    isValidProgVal V P (μ v) &&
      if G.owner v == false then
        (List.finRange V).any (fun u => G.adj v u && pmEdgeOk G μ v u)
      else
        (List.finRange V).all (fun u => Bool.not (G.adj v u) || pmEdgeOk G μ v u)

/-- Candidate Odd Jurdziński progress measure (defined via priority-shifted dual `G.dual`). -/
abbrev OddProgressMeasure (V P : Nat) := EvenProgressMeasure V (P + 1)

/-- Polynomial-time computable verifier `isOddProgressMeasure G μ` for Odd Jurdziński progress
measures. -/
def isOddProgressMeasure {V P : Nat} (G : ParityGame V P) (μ : OddProgressMeasure V P) : Bool :=
  isEvenProgressMeasure G.dual μ

private def pg_tupleKeyRange {P : Nat} (V : Nat) (a : ProgTuple P) (lo : Nat) :
    (hi : Nat) → hi ≤ P + 1 → Nat
  | 0, _ => 0
  | m + 1, hm =>
      if m < lo then 0
      else a ⟨m, hm⟩ * (V + 1) ^ m + pg_tupleKeyRange V a lo m (Nat.le_of_succ_le hm)

private theorem pg_validTuple_coord {V P : Nat} {a : ProgTuple P}
    (ha : isValidProgTuple V P a = true) (q : Fin (P + 1)) :
    a q ≤ V ∧ (q.val % 2 = 0 → a q = 0) := by
  have hq := List.all_eq_true.mp ha q (List.mem_finRange q)
  rcases Nat.mod_two_eq_zero_or_one q.val with h0 | h1
  · have hb : (q.val % 2 == 1) = false := by rw [h0]; rfl
    rw [hb] at hq
    have hz : a q = 0 := of_decide_eq_true hq
    exact ⟨hz ▸ Nat.zero_le V, fun _ => hz⟩
  · have hb : (q.val % 2 == 1) = true := by rw [h1]; rfl
    rw [hb] at hq
    exact ⟨of_decide_eq_true hq, fun h0 => by omega⟩

private theorem pg_tupleKeyRange_lt_pow {V P : Nat} {a : ProgTuple P}
    (ha : isValidProgTuple V P a = true) (lo : Nat) :
    ∀ (hi : Nat) (hhi : hi ≤ P + 1), pg_tupleKeyRange V a lo hi hhi < (V + 1) ^ hi
  | 0, _ => by simp [pg_tupleKeyRange]
  | m + 1, hm => by
      dsimp only [pg_tupleKeyRange]
      have hpos : 0 < (V + 1) ^ (m + 1) := Nat.pow_pos (Nat.succ_pos V)
      refine if hlt : m < lo then ?_ else ?_
      · rw [pg_ite_pos hlt]; exact hpos
      · rw [pg_ite_neg hlt]
        have ih := pg_tupleKeyRange_lt_pow ha lo m (Nat.le_of_succ_le hm)
        have haLe : a ⟨m, hm⟩ ≤ V := (pg_validTuple_coord ha ⟨m, hm⟩).1
        have hmul : a ⟨m, hm⟩ * (V + 1) ^ m ≤ V * (V + 1) ^ m :=
          Nat.mul_le_mul_right ((V + 1) ^ m) haLe
        have hpow : (V + 1) ^ (m + 1) = V * (V + 1) ^ m + (V + 1) ^ m := by
          rw [Nat.pow_succ', Nat.succ_mul]
        omega

private theorem pg_nat_compare_iff (x y : Nat) :
    (compare x y = .lt ↔ x < y) ∧
    (compare x y = .eq ↔ x = y) ∧
    (compare x y = .gt ↔ y < x) := by
  dsimp only [compare, compareOfLessAndEq]
  refine if hlt : x < y then ?_ else ?_
  · rw [pg_ite_pos hlt]; refine ⟨⟨fun _ => hlt, fun _ => rfl⟩, ?_, ?_⟩ <;> simp <;> omega
  · rw [pg_ite_neg hlt]
    refine if heq : x = y then ?_ else ?_
    · rw [pg_ite_pos heq]; refine ⟨?_, ⟨fun _ => heq, fun _ => rfl⟩, ?_⟩ <;> simp <;> omega
    · rw [pg_ite_neg heq]; refine ⟨?_, ?_, ⟨fun _ => by omega, fun _ => rfl⟩⟩ <;> simp <;> omega

private theorem pg_lexCmpRange_eq_compare_key {V P : Nat} {a b : ProgTuple P}
    (ha : isValidProgTuple V P a = true) (hb : isValidProgTuple V P b = true) (lo : Nat) :
    ∀ (hi : Nat) (hhi : hi ≤ P + 1),
      lexCmpRange a b lo hi hhi =
        compare (pg_tupleKeyRange V a lo hi hhi) (pg_tupleKeyRange V b lo hi hhi)
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [lexCmpRange, pg_tupleKeyRange]
      refine if hlt : m < lo then ?_ else ?_
      · rw [pg_ite_pos hlt, pg_ite_pos hlt, pg_ite_pos hlt]; rfl
      · rw [pg_ite_neg hlt, pg_ite_neg hlt, pg_ite_neg hlt]
        let ra := pg_tupleKeyRange V a lo m (Nat.le_of_succ_le hm)
        let rb := pg_tupleKeyRange V b lo m (Nat.le_of_succ_le hm)
        have hra : ra < (V + 1) ^ m := pg_tupleKeyRange_lt_pow ha lo m _
        have hrb : rb < (V + 1) ^ m := pg_tupleKeyRange_lt_pow hb lo m _
        let Q := (V + 1) ^ m
        cases hcmp : compare (a ⟨m, hm⟩) (b ⟨m, hm⟩) with
        | lt =>
            have hab : a ⟨m, hm⟩ + 1 ≤ b ⟨m, hm⟩ := (pg_nat_compare_iff _ _).1.mp hcmp
            have hmul : (a ⟨m, hm⟩ + 1) * Q ≤ b ⟨m, hm⟩ * Q := Nat.mul_le_mul_right Q hab
            have hsumLt : a ⟨m, hm⟩ * Q + ra < b ⟨m, hm⟩ * Q + rb := by
              rw [Nat.succ_mul] at hmul; omega
            exact ((pg_nat_compare_iff _ _).1.mpr hsumLt).symm
        | gt =>
            have hba : b ⟨m, hm⟩ + 1 ≤ a ⟨m, hm⟩ := (pg_nat_compare_iff _ _).2.2.mp hcmp
            have hmul : (b ⟨m, hm⟩ + 1) * Q ≤ a ⟨m, hm⟩ * Q := Nat.mul_le_mul_right Q hba
            have hsumGt : b ⟨m, hm⟩ * Q + rb < a ⟨m, hm⟩ * Q + ra := by
              rw [Nat.succ_mul] at hmul; omega
            exact ((pg_nat_compare_iff _ _).2.2.mpr hsumGt).symm
        | eq =>
            have heq : a ⟨m, hm⟩ = b ⟨m, hm⟩ := (pg_nat_compare_iff _ _).2.1.mp hcmp
            rw [pg_lexCmpRange_eq_compare_key ha hb lo m (Nat.le_of_succ_le hm), heq]
            dsimp only [compare, compareOfLessAndEq]
            refine if hrlt : ra < rb then ?_ else ?_
            · have hslt : b ⟨m, hm⟩ * Q + ra < b ⟨m, hm⟩ * Q + rb := by omega
              rw [pg_ite_pos hrlt, pg_ite_pos hslt]
            · rw [pg_ite_neg hrlt]
              have hsNlt : ¬ (b ⟨m, hm⟩ * Q + ra < b ⟨m, hm⟩ * Q + rb) := by omega
              rw [pg_ite_neg hsNlt]
              refine if hreq : ra = rb then ?_ else ?_
              · rw [pg_ite_pos hreq, pg_ite_pos (congrArg (b ⟨m, hm⟩ * Q + ·) hreq)]
              · have hsNeq : b ⟨m, hm⟩ * Q + ra ≠ b ⟨m, hm⟩ * Q + rb := by omega
                rw [pg_ite_neg hreq, pg_ite_neg hsNeq]

private theorem pg_lexCmpRange_mono_lo {P : Nat} (a b : ProgTuple P) {p q : Nat}
    (hpq : p ≤ q) :
    ∀ (hi : Nat) (hhi : hi ≤ P + 1),
      lexCmpRange a b p hi hhi ≠ .lt → lexCmpRange a b q hi hhi ≠ .lt
  | 0, _, _ => fun h => by cases h
  | m + 1, hm, hge => by
      dsimp only [lexCmpRange] at hge ⊢
      refine if hmq : m < q then ?_ else ?_
      · rw [pg_ite_pos hmq]; intro h; cases h
      · have hmp : ¬ (m < p) := by omega
        rw [pg_ite_neg hmp] at hge
        rw [pg_ite_neg hmq]
        cases hcmp : compare (a ⟨m, hm⟩) (b ⟨m, hm⟩) with
        | lt => rw [hcmp] at hge; exact False.elim (hge rfl)
        | gt => intro h; cases h
        | eq =>
            rw [hcmp] at hge
            exact pg_lexCmpRange_mono_lo a b hpq m (Nat.le_of_succ_le hm) hge

private def pg_tupleKeyGe {P : Nat} (V : Nat) (a : ProgTuple P) (lo : Nat) : Nat :=
  pg_tupleKeyRange V a lo (P + 1) (Nat.le_refl _)

private theorem pg_pmDomTuple_keys {V P : Nat} {tv tu : ProgTuple P}
    (htv : isValidProgTuple V P tv = true) (htu : isValidProgTuple V P tu = true)
    {p q : Nat} (hpq : p ≤ q) (hdom : pmDomTuple p tv tu = true) :
    pg_tupleKeyGe V tu q ≤ pg_tupleKeyGe V tv q ∧
    (q = p → p % 2 = 1 → pg_tupleKeyGe V tu p < pg_tupleKeyGe V tv p) := by
  dsimp only [pmDomTuple] at hdom
  have hnlt : lexCmpRange tv tu p (P + 1) (Nat.le_refl _) ≠ .lt := by
    cases hb : (p % 2 == 1) with
    | true =>
        simp only [hb, ↓reduceIte] at hdom
        rw [beq_iff_eq.mp hdom]; intro h; cases h
    | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdom
        intro he; rw [he] at hdom; cases hdom
  have hnltQ := pg_lexCmpRange_mono_lo tv tu hpq (P + 1) (Nat.le_refl _) hnlt
  rw [pg_lexCmpRange_eq_compare_key htv htu q (P + 1) (Nat.le_refl _)] at hnltQ
  have hle : pg_tupleKeyGe V tu q ≤ pg_tupleKeyGe V tv q := by
    refine if hlt : pg_tupleKeyGe V tv q < pg_tupleKeyGe V tu q then ?_ else by omega
    exact False.elim (hnltQ ((pg_nat_compare_iff _ _).1.mpr hlt))
  refine ⟨hle, fun hqp hpOdd => ?_⟩
  subst hqp
  have hb : (q % 2 == 1) = true := by rw [hpOdd]; rfl
  simp only [hb, ↓reduceIte] at hdom
  have hgt := beq_iff_eq.mp hdom
  rw [pg_lexCmpRange_eq_compare_key htv htu q (P + 1) (Nat.le_refl _)] at hgt
  exact (pg_nat_compare_iff _ _).2.2.mp hgt

/-- Positional Even strategy extracted from an `EvenProgressMeasure μ`. -/
def pmToEvenStrat {V P : Nat} (G : ParityGame V P) (μ : EvenProgressMeasure V P)
    (v : Fin V) : Fin V :=
  match (List.finRange V).find? (fun u => G.adj v u && pmEdgeOk G μ v u) with
  | some u => u
  | none => pg_defaultSucc G (fun _ => true) v

private theorem pg_pm_even_sound {V P : Nat} {G : ParityGame V P}
    {μ : EvenProgressMeasure V P} (hpm : isEvenProgressMeasure G μ = true)
    {v₀ : Fin V} (hfin : μ v₀ ≠ none) :
    EvenWinsFrom G v₀ := by
  have hAll : IsSubarena G (fun _ => true) := fun v _ =>
    let ⟨u, hadj⟩ := G.has_succ v; ⟨u, rfl, hadj⟩
  let σ₀ := pmToEvenStrat G μ
  have hvOk : ∀ v : Fin V, isValidProgVal V P (μ v) = true ∧
      (if G.owner v == false then
        (List.finRange V).any (fun u => G.adj v u && pmEdgeOk G μ v u)
      else
        (List.finRange V).all (fun u => Bool.not (G.adj v u) || pmEdgeOk G μ v u)) = true :=
    fun v => (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hpm v (List.mem_finRange v))
  have hval : ValidEvenStrat G σ₀ := by
    intro v hown
    dsimp only [σ₀, pmToEvenStrat]
    cases hf : (List.finRange V).find? (fun u => G.adj v u && pmEdgeOk G μ v u) with
    | some u =>
        dsimp only []
        exact (Bool.and_eq_true _ _).mp (pg_find_fin_spec hf) |>.1
    | none =>
        exact (pg_defaultSucc_spec G hAll rfl).2
  have hedgeProg : ∀ a b : Fin V, μ a ≠ none → evenSubgraphEdge G σ₀ a b = true →
      μ b ≠ none ∧ pmEdgeOk G μ a b = true := by
    intro a b haFin he
    have hbr := (hvOk a).2
    dsimp only [evenSubgraphEdge] at he
    cases hoa : G.owner a with
    | false =>
        simp [hoa] at he hbr
        obtain ⟨u, huAdj, huOk⟩ := hbr
        have hσ : G.adj a (σ₀ a) = true ∧ pmEdgeOk G μ a (σ₀ a) = true := by
          dsimp only [σ₀, pmToEvenStrat]
          cases hf : (List.finRange V).find? (fun w => G.adj a w && pmEdgeOk G μ a w) with
          | some w => exact (Bool.and_eq_true _ _).mp (pg_find_fin_spec hf)
          | none =>
              have hall := List.find?_eq_none.mp hf u (List.mem_finRange u)
              rw [huAdj, huOk] at hall; exact False.elim (hall rfl)
        rw [he]
        refine ⟨?_, hσ.2⟩
        cases hma : μ a with
        | none => exact False.elim (haFin hma)
        | some ta =>
            cases hmb : μ (σ₀ a) with
            | none =>
                have hp := hσ.2
                dsimp only [pmEdgeOk, pmDomAt] at hp
                rw [hma, hmb] at hp; cases hp
            | some _ => intro h; cases h
    | true =>
        simp [hoa] at he hbr
        have hbOk := (hbr b).resolve_left (by rw [he]; decide)
        refine ⟨?_, hbOk⟩
        cases hma : μ a with
        | none => exact False.elim (haFin hma)
        | some ta =>
            cases hmb : μ b with
            | none =>
                have hp := hbOk
                dsimp only [pmEdgeOk, pmDomAt] at hp
                rw [hma, hmb] at hp; cases hp
            | some _ => intro h; cases h
  refine ⟨σ₀, hval, fun stem cyc w hst hne hcyc => ?_⟩
  let S : VSet V := fun x => decide (μ x ≠ none)
  have hScl : ∀ a b, S a = true → evenSubgraphEdge G σ₀ a b = true → S b = true :=
    fun a b ha he => decide_eq_true (hedgeProg a b (of_decide_eq_true ha) he).1
  have hwS : S w = true := (pg_walk_stays_in_closed hScl (decide_eq_true hfin) hst).1
  have hallS : ∀ x ∈ cyc, S x = true := (pg_walk_stays_in_closed hScl hwS hcyc).2
  let p := maxPrioList G cyc
  rcases Nat.mod_two_eq_zero_or_one p with hpEven | hpOdd
  · exact hpEven
  · exfalso
    obtain ⟨z, hzMem, hzP⟩ := pg_maxPrioList_attained G hne
    let keyAt : Fin V → Nat := fun x =>
      match μ x with
      | some tx => pg_tupleKeyGe V tx p
      | none => 0
    have hwalkMono : ∀ {ls : List (Fin V)} {a b : Fin V},
        S a = true → (∀ x ∈ ls, S x = true ∧ (G.prio x).val ≤ p) →
        (G.prio a).val ≤ p →
        IsWalk (evenSubgraphEdge G σ₀) ls a b →
        keyAt b ≤ keyAt a ∧
          ((a = z ∨ z ∈ ls ∧ b ≠ z) → False → True) := by
      intro ls; induction ls with
      | nil => intro a b _ _ _ h; subst h; exact ⟨Nat.le_refl _, fun _ _ => trivial⟩
      | cons y ys ihy =>
          intro a b haS hallL haP ⟨he, hr⟩
          obtain ⟨hyS, hyP⟩ := hallL y List.mem_cons_self
          have hed := (hedgeProg a y (of_decide_eq_true haS) he).2
          have hstepLe : keyAt y ≤ keyAt a := by
            cases hma : μ a with
            | none => exact False.elim ((of_decide_eq_true haS) hma)
            | some ta =>
                cases hmy : μ y with
                | none => exact False.elim ((of_decide_eq_true hyS) hmy)
                | some ty =>
                    have hta : isValidProgTuple V P ta = true := by
                      have hv := (hvOk a).1; rw [hma] at hv; exact hv
                    have hty : isValidProgTuple V P ty = true := by
                      have hv := (hvOk y).1; rw [hmy] at hv; exact hv
                    dsimp only [pmEdgeOk, pmDomAt] at hed
                    rw [hma, hmy] at hed
                    have hk := (pg_pmDomTuple_keys hta hty haP hed).1
                    dsimp only [keyAt]; rw [hma, hmy]; exact hk
          have hrest := (ihy hyS (fun x hx => hallL x (List.mem_cons_of_mem y hx)) hyP hr).1
          exact ⟨Nat.le_trans hrest hstepLe, fun _ _ => trivial⟩
    -- Split closed walk `w → ... → z → ... → w` or check outgoing step from `z`!
    have hsplitZ : ∀ {ls : List (Fin V)} {cur : Fin V},
        IsWalk (evenSubgraphEdge G σ₀) ls cur w → z ∈ ls →
        ∃ l₁ l₂, ls = l₁ ++ l₂ ∧
          IsWalk (evenSubgraphEdge G σ₀) l₁ cur z ∧
          IsWalk (evenSubgraphEdge G σ₀) l₂ z w := by
      intro ls; induction ls with
      | nil => intro _ _ hm; cases hm
      | cons y ys ihy =>
          intro cur ⟨he, hr⟩ hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨[z], ys, rfl, ⟨he, rfl⟩, hr⟩
          · obtain ⟨l₁, l₂, hEq, h1, h2⟩ := ihy hr hrest
            exact ⟨y :: l₁, l₂, congrArg (y :: ·) hEq, ⟨he, h1⟩, h2⟩
    obtain ⟨l₁, l₂, hcycEq, hw1, hw2⟩ := hsplitZ hcyc hzMem
    have hwMem : w ∈ cyc := pg_isWalk_end_mem hne hcyc
    have hwP : (G.prio w).val ≤ p := pg_maxPrioList_ge_mem G hwMem
    have hallCyc : ∀ x ∈ cyc, S x = true ∧ (G.prio x).val ≤ p :=
      fun x hx => ⟨hallS x hx, pg_maxPrioList_ge_mem G hx⟩
    have hle1 : keyAt z ≤ keyAt w :=
      (hwalkMono hwS (fun x hx => hallCyc x (by rw [hcycEq]; exact List.mem_append_left l₂ hx))
        hwP hw1).1
    -- Outgoing step from `z` along `l₂ ++ l₁` (non-empty since `cyc ≠ []`):
    have hrot : IsWalk (evenSubgraphEdge G σ₀) (l₂ ++ l₁) z z := IsWalk.append hw2 hw1
    cases hrotList : l₂ ++ l₁ with
    | nil =>
        have : l₂ = [] ∧ l₁ = [] := List.append_eq_nil_iff.mp hrotList
        rw [this.1, this.2] at hcycEq; exact hne hcycEq
    | cons y ys =>
        rw [hrotList] at hrot
        obtain ⟨heZY, hrYW⟩ := hrot
        have hzS : S z = true := hallS z hzMem
        have hyInRot : y ∈ l₂ ++ l₁ := by rw [hrotList]; exact List.mem_cons_self
        have hyMemCyc : y ∈ cyc := by
          rw [hcycEq]
          rcases List.mem_append.mp hyInRot with h2 | h1
          · exact List.mem_append_right l₁ h2
          · exact List.mem_append_left l₂ h1
        have hyS : S y = true := hallS y hyMemCyc
        have hyP : (G.prio y).val ≤ p := pg_maxPrioList_ge_mem G hyMemCyc
        have hed := (hedgeProg z y (of_decide_eq_true hzS) heZY).2
        have hstrict : keyAt y < keyAt z := by
          cases hmz : μ z with
          | none => exact False.elim ((of_decide_eq_true hzS) hmz)
          | some tz =>
              cases hmy : μ y with
              | none => exact False.elim ((of_decide_eq_true hyS) hmy)
              | some ty =>
                  have htz : isValidProgTuple V P tz = true := by
                    have hv := (hvOk z).1; rw [hmz] at hv; exact hv
                  have hty : isValidProgTuple V P ty = true := by
                    have hv := (hvOk y).1; rw [hmy] at hv; exact hv
                  dsimp only [pmEdgeOk, pmDomAt] at hed
                  rw [hmz, hmy] at hed
                  have hk := (pg_pmDomTuple_keys htz hty (Nat.le_refl _) hed).2
                    rfl (hzP.symm ▸ hpOdd)
                  rw [hzP] at hk
                  dsimp only [keyAt]; rw [hmz, hmy]; exact hk
        have hallYs : ∀ x ∈ ys, S x = true ∧ (G.prio x).val ≤ p := by
          intro x hx
          have hxRot : x ∈ l₂ ++ l₁ := by rw [hrotList]; exact List.mem_cons_of_mem y hx
          apply hallCyc x; rw [hcycEq]
          rcases List.mem_append.mp hxRot with h2 | h1
          · exact List.mem_append_right l₁ h2
          · exact List.mem_append_left l₂ h1
        have hleRest : keyAt z ≤ keyAt y := (hwalkMono hyS hallYs hyP hrYW).1
        omega

private def pg_reachToStep {V P : Nat} (H : Fin V → Fin V → Bool) (G : ParityGame V P)
    (q : Nat) (A : VSet V) : VSet V :=
  fun v => A v || (decide ((G.prio v).val ≤ q) && (List.finRange V).any (fun u => H v u && A u))

private def pg_reachToIter {V P : Nat} (H : Fin V → Fin V → Bool) (G : ParityGame V P)
    (q : Nat) (target : Fin V) : Nat → VSet V
  | 0 => fun v => decide (v = target) && decide ((G.prio v).val ≤ q)
  | k + 1 => pg_reachToStep H G q (pg_reachToIter H G q target k)

private theorem pg_reachToStep_mono {V P : Nat} (H : Fin V → Fin V → Bool) (G : ParityGame V P)
    (q : Nat) {A₁ A₂ : VSet V} (h : vsetSub A₁ A₂) :
    vsetSub (pg_reachToStep H G q A₁) (pg_reachToStep H G q A₂) := by
  intro v hv
  dsimp only [pg_reachToStep] at hv ⊢
  rcases (Bool.or_eq_true _ _).mp hv with h1 | h2
  · rw [h v h1]; rfl
  · obtain ⟨hp, hany⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨u, huMem, huCond⟩ := List.any_eq_true.mp hany
    obtain ⟨hH, huA1⟩ := (Bool.and_eq_true _ _).mp huCond
    apply (Bool.or_eq_true _ _).mpr; right
    rw [hp, Bool.true_and]
    exact List.any_eq_true.mpr ⟨u, huMem, by rw [hH, h u huA1]; rfl⟩

private theorem pg_reachToIter_step_sub {V P : Nat} (H : Fin V → Fin V → Bool)
    (G : ParityGame V P) (q : Nat) (target : Fin V) :
    ∀ k : Nat, vsetSub (pg_reachToIter H G q target k) (pg_reachToIter H G q target (k + 1))
  | 0, v, hv => by dsimp only [pg_reachToIter, pg_reachToStep] at hv ⊢; rw [hv]; rfl
  | k + 1, v, hv =>
      pg_reachToStep_mono H G q (pg_reachToIter_step_sub H G q target k) v hv

private theorem pg_reachToIter_fixed {V P : Nat} (H : Fin V → Fin V → Bool)
    (G : ParityGame V P) (q : Nat) (target : Fin V) :
    pg_reachToStep H G q (pg_reachToIter H G q target (V + 1)) =
      pg_reachToIter H G q target (V + 1) := by
  have hex : ∃ k ≤ V, pg_reachToIter H G q target (k + 1) = pg_reachToIter H G q target k := by
    suffices ∀ m : Nat, m ≤ V + 1 →
        (∃ k < m, pg_reachToIter H G q target (k + 1) = pg_reachToIter H G q target k) ∨
        m ≤ vsetCard (pg_reachToIter H G q target m) by
      rcases this (V + 1) (Nat.le_refl _) with ⟨k, hk, hfix⟩ | hge
      · exact ⟨k, Nat.le_of_lt_succ hk, hfix⟩
      · have hleV := vsetCard_le (pg_reachToIter H G q target (V + 1))
        omega
    intro m hm
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ihm =>
        rcases ihm (Nat.le_of_succ_le hm) with ⟨k, hk, hfix⟩ | hge
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hfix⟩
        · rcases pg_vset_eq_or_diff (pg_reachToIter H G q target m)
            (pg_reachToIter H G q target (m + 1))
            (pg_reachToIter_step_sub H G q target m) with heq | ⟨w, hw1, hw2⟩
          · exact Or.inl ⟨m, Nat.lt_succ_self m, heq.symm⟩
          · have hlt := pg_vsetCard_lt_of_sub_witness
              (pg_reachToIter_step_sub H G q target m) hw1 hw2
            exact Or.inr (by omega)
  obtain ⟨k₀, hk₀, hfix⟩ := hex
  have hstab : ∀ m : Nat, pg_reachToIter H G q target (k₀ + m) = pg_reachToIter H G q target k₀ := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => rw [← Nat.add_assoc, pg_reachToIter, ihm]; exact hfix
  have heq : pg_reachToIter H G q target (V + 1) = pg_reachToIter H G q target k₀ := by
    have hadd : V + 1 = k₀ + (V + 1 - k₀) := by omega
    rw [hadd, hstab]
  rw [heq]; exact hfix

private theorem pg_reachToIter_walk {V P : Nat} (H : Fin V → Fin V → Bool)
    (G : ParityGame V P) (q : Nat) (target : Fin V) :
    ∀ (k : Nat) (v : Fin V), pg_reachToIter H G q target k v = true →
      (G.prio v).val ≤ q ∧
      ∃ path : List (Fin V), IsWalk H path v target ∧ ∀ x ∈ path, (G.prio x).val ≤ q
  | 0, v, hv => by
      dsimp only [pg_reachToIter] at hv
      obtain ⟨hvt, hpv⟩ := (Bool.and_eq_true _ _).mp hv
      have hEq : v = target := of_decide_eq_true hvt
      subst hEq
      exact ⟨of_decide_eq_true hpv, [], rfl, fun _ hm => by cases hm⟩
  | k + 1, v, hv => by
      dsimp only [pg_reachToIter, pg_reachToStep] at hv
      rcases (Bool.or_eq_true _ _).mp hv with hprev | hstep
      · exact pg_reachToIter_walk H G q target k v hprev
      · obtain ⟨hpv, hany⟩ := (Bool.and_eq_true _ _).mp hstep
        obtain ⟨u, _, huCond⟩ := List.any_eq_true.mp hany
        obtain ⟨hvu, huR⟩ := (Bool.and_eq_true _ _).mp huCond
        obtain ⟨hpu, path, hw, hall⟩ := pg_reachToIter_walk H G q target k u huR
        exact ⟨of_decide_eq_true hpv, u :: path, ⟨hvu, hw⟩,
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hpu) (hall x)⟩

private def pg_constructWitnessPM {V P : Nat} (G : ParityGame V P) (W₀ : VSet V)
    (σ₀ : EvenPosStrat V) : EvenProgressMeasure V P :=
  let H := pg_regionEdge G false W₀ σ₀
  fun v =>
    if W₀ v then
      some fun q =>
        if q.val % 2 == 1 then
          vsetCard (fun target =>
            decide ((G.prio target).val = q.val) && pg_reachToIter H G q.val target (V + 1) v)
        else 0
    else none

private theorem pg_inArena_gives_pm {V P : Nat} {G : ParityGame V P}
    {W₀ : VSet V} {σ₀ : EvenPosStrat V}
    (hW : pg_InArenaWinning G (fun _ => true) false W₀ σ₀) :
    isEvenProgressMeasure G (pg_constructWitnessPM G W₀ σ₀) = true := by
  let H := pg_regionEdge G false W₀ σ₀
  let μ := pg_constructWitnessPM G W₀ σ₀
  let S (q : Nat) (v : Fin V) : VSet V := fun target =>
    decide ((G.prio target).val = q) && pg_reachToIter H G q target (V + 1) v
  have hvalidTuple : ∀ v : Fin V, W₀ v = true →
      isValidProgTuple V P
        (fun q => if q.val % 2 == 1 then vsetCard (S q.val v) else 0) = true := by
    intro v _
    dsimp only [isValidProgTuple]
    rw [List.all_eq_true]
    intro q _
    rcases Nat.mod_two_eq_zero_or_one q.val with h0 | h1
    · simp [h0]
    · simp [h1, vsetCard_le]
  have hH_dom : ∀ v u : Fin V, W₀ v = true → W₀ u = true → H v u = true →
      pmEdgeOk G μ v u = true := by
    intro v u hvW huW hH
    let p := (G.prio v).val
    let tv : ProgTuple P := fun q => if q.val % 2 == 1 then vsetCard (S q.val v) else 0
    let tu : ProgTuple P := fun q => if q.val % 2 == 1 then vsetCard (S q.val u) else 0
    have hsubGe : ∀ q : Fin (P + 1), p ≤ q.val → vsetSub (S q.val u) (S q.val v) := by
      intro q hpq target ht
      obtain ⟨htP, htR⟩ := (Bool.and_eq_true _ _).mp ht
      have hstep : pg_reachToStep H G q.val (pg_reachToIter H G q.val target (V + 1)) v = true := by
        dsimp only [pg_reachToStep]
        apply (Bool.or_eq_true _ _).mpr; right
        rw [decide_eq_true hpq, Bool.true_and]
        exact List.any_eq_true.mpr ⟨u, List.mem_finRange u, by rw [hH, htR]; rfl⟩
      rw [pg_reachToIter_fixed] at hstep
      dsimp only [S]; rw [htP, hstep]; rfl
    have hcardGe : ∀ q : Fin (P + 1), p ≤ q.val → tu q ≤ tv q := by
      intro q hpq
      dsimp only [tv, tu]
      cases hb : (q.val % 2 == 1) with
      | false => exact Nat.le_refl 0
      | true =>
          simp only [↓reduceIte]
          exact pg_filter_len_le_of_imp _ _ (hsubGe q hpq) _
    have hnlt : ∀ (hi : Nat) (hhi : hi ≤ P + 1), lexCmpRange tv tu p hi hhi ≠ .lt := by
      intro hi; induction hi with
      | zero => intro _ h; cases h
      | succ m ihm =>
          intro hm
          dsimp only [lexCmpRange]
          refine if hmp : m < p then ?_ else ?_
          · rw [pg_ite_pos hmp]; intro h; cases h
          · rw [pg_ite_neg hmp]
            have hle := hcardGe ⟨m, hm⟩ (Nat.le_of_not_lt hmp)
            cases hcmp : compare (tv ⟨m, hm⟩) (tu ⟨m, hm⟩) with
            | lt => have := (pg_nat_compare_iff _ _).1.mp hcmp; omega
            | gt => intro h; cases h
            | eq => exact ihm (Nat.le_of_succ_le hm)
    dsimp only [pmEdgeOk, μ, pg_constructWitnessPM]
    rw [hvW, huW]; simp only [↓reduceIte, pmDomAt, pmDomTuple]
    cases hpOdd : ((G.prio v).val % 2 == 1) with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hc : lexCmpRange tv tu p (P + 1) (Nat.le_refl _) with
        | lt => exact False.elim (hnlt (P + 1) (Nat.le_refl _) hc)
        | eq => rfl
        | gt => rfl
    | true =>
        simp only [↓reduceIte]
        have hvInSv : S p v v = true := by
          dsimp only [S]
          have h0 : pg_reachToIter H G p v 0 v = true := by
            dsimp only [pg_reachToIter]; rw [decide_eq_true rfl, decide_eq_true (Nat.le_refl p)]; rfl
          have hsub0 : ∀ k, vsetSub (pg_reachToIter H G p v 0) (pg_reachToIter H G p v k) := by
            intro k; induction k with
            | zero => exact fun _ h => h
            | succ k ihk =>
                exact fun x hx => pg_reachToIter_step_sub H G p v k x (ihk x hx)
          rw [decide_eq_true rfl, hsub0 (V + 1) v h0]; rfl
        have hvNotInSu : S p u v = false := by
          cases hsu : S p u v with
          | false => rfl
          | true =>
              obtain ⟨_, huR⟩ := (Bool.and_eq_true _ _).mp hsu
              obtain ⟨hpu, path, hw, hallP⟩ := pg_reachToIter_walk H G p v (V + 1) u huR
              have hcyc : IsWalk H (u :: path) v v := ⟨hH, hw⟩
              have hne : (u :: path) ≠ [] := List.cons_ne_nil u path
              have hvMem : v ∈ u :: path := pg_isWalk_end_mem hne hcyc
              have hgeP : p ≤ maxPrioList G (u :: path) := pg_maxPrioList_ge_mem G hvMem
              have hleP : maxPrioList G (u :: path) ≤ p :=
                pg_maxPrioList_le_of_all G hne (fun x hx =>
                  (List.mem_cons.mp hx).elim (fun h => h ▸ hpu) (hallP x))
              have heqP : maxPrioList G (u :: path) = p := by omega
              have hpar := hW.2.2.2 (u :: path) v hvW hne hcyc
              rw [heqP, hpOdd] at hpar; cases hpar
        have hstrictP : tu (G.prio v) < tv (G.prio v) := by
          dsimp only [tv, tu]
          change (if ((G.prio v).val % 2 == 1) = true then vsetCard (S p u) else 0) <
            (if ((G.prio v).val % 2 == 1) = true then vsetCard (S p v) else 0)
          rw [pg_ite_pos hpOdd, pg_ite_pos hpOdd]
          exact pg_vsetCard_lt_of_sub_witness (hsubGe (G.prio v) (Nat.le_refl p)) hvNotInSu hvInSv
        have hgtRange : ∀ (hi : Nat) (hhi : hi ≤ P + 1), p < hi →
            lexCmpRange tv tu p hi hhi = .gt := by
          intro hi; induction hi with
          | zero => intro _ hlt; omega
          | succ m ihm =>
              intro hm hpm
              dsimp only [lexCmpRange]
              have hnotLt : ¬ (m < p) := by omega
              rw [pg_ite_neg hnotLt]
              have hle := hcardGe ⟨m, hm⟩ (Nat.le_of_not_lt hnotLt)
              refine if hmeq : m = p then ?_ else ?_
              · have hfinEq : (⟨m, hm⟩ : Fin (P + 1)) = G.prio v := Fin.ext hmeq
                rw [hfinEq, (pg_nat_compare_iff _ _).2.2.mpr hstrictP]
              · cases hcmp : compare (tv ⟨m, hm⟩) (tu ⟨m, hm⟩) with
                | lt => have := (pg_nat_compare_iff _ _).1.mp hcmp; omega
                | gt => rfl
                | eq => exact ihm (Nat.le_of_succ_le hm) (by omega)
        rw [hgtRange (P + 1) (Nat.le_refl _) (G.prio v).isLt]; rfl
  dsimp only [isEvenProgressMeasure]
  rw [List.all_eq_true]
  intro v _
  cases hvW : W₀ v with
  | false =>
      have hmv : pg_constructWitnessPM G W₀ σ₀ v = none := by
        dsimp only [pg_constructWitnessPM]; rw [hvW]; rfl
      rw [hmv]; simp only [isValidProgVal, Bool.true_and]
      cases hoa : G.owner v with
      | false =>
          simp only [beq_self_eq_true, ↓reduceIte]
          obtain ⟨u, hadj⟩ := G.has_succ v
          exact List.any_eq_true.mpr ⟨u, List.mem_finRange u, by
            dsimp only [pmEdgeOk]; rw [hmv, hadj]; rfl⟩
      | true =>
          simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [List.all_eq_true]
          intro u _
          dsimp only [pmEdgeOk]; rw [hmv]; dsimp only [pmDomAt]; rw [Bool.or_true]
  | true =>
      have hvalV : isValidProgVal V P (pg_constructWitnessPM G W₀ σ₀ v) = true := by
        dsimp only [pg_constructWitnessPM]; rw [hvW]; exact hvalidTuple v hvW
      simp only [hvalV, Bool.true_and]
      cases hoa : G.owner v with
      | false =>
          simp only [beq_self_eq_true, ↓reduceIte]
          obtain ⟨huW, hadj⟩ := hW.2.1 v hvW (by rw [hoa]; rfl)
          have hH : H v (σ₀ v) = true := by
            simp [H, pg_regionEdge, hvW, huW, hoa]
          exact List.any_eq_true.mpr ⟨σ₀ v, List.mem_finRange _, by
            rw [hadj]; exact hH_dom v (σ₀ v) hvW huW hH⟩
      | true =>
          simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [List.all_eq_true]
          intro u _
          cases hadj : G.adj v u with
          | false => rfl
          | true =>
              simp only [Bool.not_true, Bool.false_or]
              have huW := hW.2.2.1 v u hvW rfl (by rw [hoa]; rfl) hadj
              have hH : H v u = true := by
                simp [H, pg_regionEdge, hvW, huW, hoa, hadj]
              exact hH_dom v u hvW huW hH

/-- **Jurdziński Progress-Measure Characterization for Even (`parityGame_evenWins_iff_progressMeasure`):**
In any finite `ParityGame V P`, Even has a memoryless winning strategy from `v₀` iff there exists a
valid polynomial-space Jurdziński progress measure `μ` with `μ v₀ ≠ none` (`NP` witness). -/
theorem parityGame_evenWins_iff_progressMeasure {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    EvenWinsFrom G v₀ ↔
      ∃ μ : EvenProgressMeasure V P, isEvenProgressMeasure G μ = true ∧ μ v₀ ≠ none := by
  constructor
  · intro hEW
    have hAll : IsSubarena G (fun _ => true) := fun v _ =>
      let ⟨u, hadj⟩ := G.has_succ v; ⟨u, rfl, hadj⟩
    obtain ⟨_, _, hev, _⟩ := pg_zielonkaAux_spec G V (fun _ => true) hAll (vsetCard_le _)
    have hv₀W : (zielonkaSolve G).winEven v₀ = true := (zielonkaSolve_spec G v₀).1.mpr hEW
    refine ⟨pg_constructWitnessPM G (zielonkaSolve G).winEven (zielonkaSolve G).stratEven,
      pg_inArena_gives_pm hev, ?_⟩
    dsimp only [pg_constructWitnessPM]; rw [hv₀W]; intro h; cases h
  · rintro ⟨μ, hpm, hfin⟩
    exact pg_pm_even_sound hpm hfin

/-- **Jurdziński Progress-Measure Characterization for Odd (`parityGame_oddWins_iff_progressMeasure`):**
In any finite `ParityGame V P`, Odd has a memoryless winning strategy from `v₀` iff there exists a
valid Odd Jurdziński progress measure `μ` (`isOddProgressMeasure G μ = true`) with `μ v₀ ≠ none`
(`coNP` witness for Even). -/
theorem parityGame_oddWins_iff_progressMeasure {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    OddWinsFrom G v₀ ↔
      ∃ μ : OddProgressMeasure V P, isOddProgressMeasure G μ = true ∧ μ v₀ ≠ none := by
  rw [← evenWinsFrom_dual_iff_oddWinsFrom]
  exact parityGame_evenWins_iff_progressMeasure G.dual v₀

/-! ### Jurdziński Value Iteration & Canonical Unique Least Progress Measure (`UP ∩ coUP`) -/

/-- Total lexicographic order `≤` on `ProgVal P` (`none = ⊤` is the greatest element). -/
def progValLe {P : Nat} : ProgVal P → ProgVal P → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => lexCmpRange b a 0 (P + 1) (Nat.le_refl _) != .lt

/-- Pointwise partial order `μ₁ ≤ μ₂` on `EvenProgressMeasure V P`. -/
def pmLe {V P : Nat} (μ₁ μ₂ : EvenProgressMeasure V P) : Prop :=
  ∀ v : Fin V, progValLe (μ₁ v) (μ₂ v) = true

/-- Truncate a `ProgTuple P` to `0` strictly below priority `p`. -/
def truncTuple {P : Nat} (p : Nat) (tu : ProgTuple P) : ProgTuple P :=
  fun q => if p ≤ q.val then tu q else 0

/-- Increment coordinate `qStar` by `1` and zero all coordinates strictly below `qStar`. -/
def incOddTuple {P : Nat} (qStar : Fin (P + 1)) (tu : ProgTuple P) : ProgTuple P :=
  fun q => if qStar.val < q.val then tu q else if q.val = qStar.val then tu q + 1 else 0

/-- Optimal single-edge Jurdziński lift $\text{Lift}(G, v, \mu(u))$: the `progValLe`-least valid
`ProgVal P` dominating `mu` at priority $\Omega(v)$. -/
def liftEdge {V P : Nat} (G : ParityGame V P) (v : Fin V) : ProgVal P → ProgVal P
  | none => none
  | some tu =>
      let p := (G.prio v).val
      if p % 2 == 0 then
        some (truncTuple p tu)
      else
        match (List.finRange (P + 1)).find?
          (fun q => decide (p ≤ q.val) && (q.val % 2 == 1) && decide (tu q < V)) with
        | some qStar => some (incOddTuple qStar tu)
        | none => none

private def pg_progValMin {P : Nat} (x y : ProgVal P) : ProgVal P :=
  if progValLe x y then x else y

private def pg_progValMax {P : Nat} (x y : ProgVal P) : ProgVal P :=
  if progValLe x y then y else x

/-- Jurdziński's Simultaneous Lift Operator `jurdzinskiLift G μ` on `EvenProgressMeasure V P`. -/
def jurdzinskiLift {V P : Nat} (G : ParityGame V P) (μ : EvenProgressMeasure V P) :
    EvenProgressMeasure V P :=
  fun v =>
    let nbrs := (List.finRange V).filter (fun u => G.adj v u)
    if G.owner v == false then
      nbrs.foldl (fun acc u => pg_progValMin acc (liftEdge G v (μ u))) none
    else
      nbrs.foldl (fun acc u => pg_progValMax acc (liftEdge G v (μ u))) (some (fun _ => 0))

/-- Iterated Jurdziński value iteration starting from the bottom measure `fun _ => some 0`. -/
def jurdzinskiIter {V P : Nat} (G : ParityGame V P) : Nat → EvenProgressMeasure V P
  | 0 => fun _ => some (fun _ => 0)
  | k + 1 => jurdzinskiLift G (jurdzinskiIter G k)

/-- **Canonical Least Even Progress Measure (`leastEvenProgressMeasure`):**
Stabilized Jurdziński value iteration after `V * (V + 1) ^ (P + 1) + 1` monotone steps. -/
def leastEvenProgressMeasure {V P : Nat} (G : ParityGame V P) : EvenProgressMeasure V P :=
  jurdzinskiIter G (V * (V + 1) ^ (P + 1) + 1)

private def pg_progValRank (V P : Nat) : ProgVal P → Nat
  | none => (V + 1) ^ (P + 1)
  | some t => pg_tupleKeyGe V t 0

private theorem pg_tuple_ext_of_key_eq {V P : Nat} {a b : ProgTuple P}
    (ha : isValidProgTuple V P a = true) (hb : isValidProgTuple V P b = true)
    (heq : pg_tupleKeyGe V a 0 = pg_tupleKeyGe V b 0) : a = b := by
  have hcmp : lexCmpRange a b 0 (P + 1) (Nat.le_refl _) = .eq := by
    rw [pg_lexCmpRange_eq_compare_key ha hb 0 (P + 1) (Nat.le_refl _)]
    exact (pg_nat_compare_iff _ _).2.1.mpr heq
  have haux : ∀ (hi : Nat) (hhi : hi ≤ P + 1),
      lexCmpRange a b 0 hi hhi = .eq → ∀ m (hm : m < hi), a ⟨m, Nat.lt_of_lt_of_le hm hhi⟩ =
        b ⟨m, Nat.lt_of_lt_of_le hm hhi⟩ := by
    intro hi; induction hi with
    | zero => intro _ _ _ hm; omega
    | succ k ihk =>
        intro hk hce m hm
        dsimp only [lexCmpRange] at hce
        rw [pg_ite_neg (Nat.not_lt_zero k)] at hce
        cases hc : compare (a ⟨k, hk⟩) (b ⟨k, hk⟩) with
        | lt => rw [hc] at hce; cases hce
        | gt => rw [hc] at hce; cases hce
        | eq =>
            rw [hc] at hce
            refine if hmk : m = k then ?_ else ?_
            · subst hmk; exact (pg_nat_compare_iff _ _).2.1.mp hc
            · exact ihk (Nat.le_of_succ_le hk) hce m (by omega)
  funext q
  exact haux (P + 1) (Nat.le_refl _) hcmp q.val q.isLt

private theorem pg_progValLe_iff_rank {V P : Nat} {x y : ProgVal P}
    (hx : isValidProgVal V P x = true) (hy : isValidProgVal V P y = true) :
    (progValLe x y = true ↔ pg_progValRank V P x ≤ pg_progValRank V P y) ∧
    (pg_progValRank V P x = pg_progValRank V P y → x = y) := by
  cases x with
  | none =>
      cases y with
      | none => exact ⟨⟨fun _ => Nat.le_refl _, fun _ => rfl⟩, fun _ => rfl⟩
      | some ty =>
          have hlt : pg_tupleKeyGe V ty 0 < (V + 1) ^ (P + 1) :=
            pg_tupleKeyRange_lt_pow hy 0 (P + 1) (Nat.le_refl _)
          dsimp only [progValLe, pg_progValRank]
          exact ⟨⟨fun h => Bool.noConfusion h, fun h => by omega⟩, fun h => by omega⟩
  | some tx =>
      have hltX : pg_tupleKeyGe V tx 0 < (V + 1) ^ (P + 1) :=
        pg_tupleKeyRange_lt_pow hx 0 (P + 1) (Nat.le_refl _)
      cases y with
      | none =>
          dsimp only [progValLe, pg_progValRank]
          exact ⟨⟨fun _ => Nat.le_of_lt hltX, fun _ => rfl⟩, fun h => by omega⟩
      | some ty =>
          dsimp only [progValLe, pg_progValRank]
          refine ⟨?_, fun heq => congrArg some (pg_tuple_ext_of_key_eq hx hy heq)⟩
          rw [pg_lexCmpRange_eq_compare_key hy hx 0 (P + 1) (Nat.le_refl _)]
          change (compare (pg_tupleKeyGe V ty 0) (pg_tupleKeyGe V tx 0) != .lt) = true ↔
            pg_tupleKeyGe V tx 0 ≤ pg_tupleKeyGe V ty 0
          constructor
          · intro hne
            refine if hgt : pg_tupleKeyGe V ty 0 < pg_tupleKeyGe V tx 0 then ?_ else by omega
            rw [(pg_nat_compare_iff _ _).1.mpr hgt] at hne; cases hne
          · intro hle
            cases hc : compare (pg_tupleKeyGe V ty 0) (pg_tupleKeyGe V tx 0) with
            | lt => have := (pg_nat_compare_iff _ _).1.mp hc; omega
            | eq => rfl
            | gt => rfl

private theorem pg_liftEdge_valid_and_galois {V P : Nat} (G : ParityGame V P) (v : Fin V)
    {mv mu : ProgVal P} (hmv : isValidProgVal V P mv = true) (hmu : isValidProgVal V P mu = true) :
    isValidProgVal V P (liftEdge G v mu) = true ∧
    (pmDomAt (G.prio v).val mv mu = progValLe (liftEdge G v mu) mv) := by
  cases mu with
  | none =>
      dsimp only [liftEdge, isValidProgVal]
      refine ⟨rfl, ?_⟩
      cases mv <;> rfl
  | some tu =>
      dsimp only [isValidProgVal] at hmu
      let p := (G.prio v).val
      dsimp only [liftEdge]
      cases hpEven : ((G.prio v).val % 2 == 0) with
      | true =>
          simp only [↓reduceIte]
          have htValid : isValidProgTuple V P (truncTuple p tu) = true := by
            dsimp only [isValidProgTuple]
            rw [List.all_eq_true]; intro q _
            obtain ⟨hle, hev0⟩ := pg_validTuple_coord hmu q
            cases hb : (q.val % 2 == 1) with
            | true =>
                simp only [↓reduceIte]
                apply decide_eq_true
                dsimp only [truncTuple]
                refine if hpq : p ≤ q.val then ?_ else ?_
                · rw [pg_ite_pos hpq]; exact hle
                · rw [pg_ite_neg hpq]; exact Nat.zero_le V
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply decide_eq_true
                dsimp only [truncTuple]
                have hq0 : q.val % 2 = 0 := by
                  rcases Nat.mod_two_eq_zero_or_one q.val with h0 | h1
                  · exact h0
                  · rw [h1] at hb; cases hb
                rw [hev0 hq0]
                refine if hpq : p ≤ q.val then ?_ else ?_
                · exact pg_ite_pos hpq _ _
                · exact pg_ite_neg hpq _ _
          refine ⟨htValid, ?_⟩
          cases mv with
          | none => rfl
          | some tv =>
              dsimp only [pmDomAt, pmDomTuple, progValLe]
              have hpOddF : ((G.prio v).val % 2 == 1) = false := by
                rw [beq_iff_eq.mp hpEven]; rfl
              simp only [hpOddF, Bool.false_eq_true, ↓reduceIte]
              -- Compare `lexCmpRange tv tu p` vs `lexCmpRange tv (truncTuple p tu) 0`:
              have hsame : (lexCmpRange tv tu p (P + 1) (Nat.le_refl _) != .lt) =
                  (lexCmpRange tv (truncTuple p tu) 0 (P + 1) (Nat.le_refl _) != .lt) := by
                suffices ∀ (hi : Nat) (hhi : hi ≤ P + 1),
                    (lexCmpRange tv tu p hi hhi != .lt) =
                      (lexCmpRange tv (truncTuple p tu) 0 hi hhi != .lt) by
                  exact this (P + 1) (Nat.le_refl _)
                intro hi; induction hi with
                | zero => intro _; rfl
                | succ m ihm =>
                    intro hm
                    dsimp only [lexCmpRange]
                    rw [pg_ite_neg (Nat.not_lt_zero m)]
                    refine if hmp : m < p then ?_ else ?_
                    · rw [pg_ite_pos hmp]
                      have htr0 : truncTuple p tu ⟨m, hm⟩ = 0 := by
                        dsimp only [truncTuple]; exact pg_ite_neg (by omega) _ _
                      rw [htr0]
                      cases hc : compare (tv ⟨m, hm⟩) 0 with
                      | lt => have := (pg_nat_compare_iff _ _).1.mp hc; omega
                      | gt => rfl
                      | eq =>
                          have ih := ihm (Nat.le_of_succ_le hm)
                          have hm1 : lexCmpRange tv tu p m (Nat.le_of_succ_le hm) = .eq := by
                            cases m with
                            | zero => rfl
                            | succ m' =>
                                dsimp only [lexCmpRange]
                                exact pg_ite_pos (by omega : m' < p) _ _
                          rw [hm1] at ih; exact ih
                    · rw [pg_ite_neg hmp]
                      have htrEq : truncTuple p tu ⟨m, hm⟩ = tu ⟨m, hm⟩ := by
                        dsimp only [truncTuple]; exact pg_ite_pos (by omega) _ _
                      rw [htrEq]
                      cases compare (tv ⟨m, hm⟩) (tu ⟨m, hm⟩) with
                      | lt => rfl
                      | gt => rfl
                      | eq => exact ihm (Nat.le_of_succ_le hm)
              exact hsame
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpOdd : ((G.prio v).val % 2 == 1) = true := by
            rcases Nat.mod_two_eq_zero_or_one (G.prio v).val with h0 | h1
            · rw [h0] at hpEven; cases hpEven
            · rw [h1]; rfl
          let pred : Fin (P + 1) → Bool := fun q =>
            decide (p ≤ q.val) && (q.val % 2 == 1) && decide (tu q < V)
          cases hf : (List.finRange (P + 1)).find? pred with
          | none =>
              dsimp only [isValidProgVal]
              refine ⟨rfl, ?_⟩
              cases mv with
              | none => rfl
              | some tv =>
                  dsimp only [pmDomAt, pmDomTuple, progValLe]
                  simp only [hpOdd, ↓reduceIte]
                  have hnoGt : ∀ (hi : Nat) (hhi : hi ≤ P + 1),
                      lexCmpRange tv tu p hi hhi ≠ .gt := by
                    intro hi; induction hi with
                    | zero => intro _ h; cases h
                    | succ m ihm =>
                        intro hm
                        dsimp only [lexCmpRange]
                        refine if hmp : m < p then ?_ else ?_
                        · rw [pg_ite_pos hmp]; intro h; cases h
                        · rw [pg_ite_neg hmp]
                          let qm : Fin (P + 1) := ⟨m, hm⟩
                          obtain ⟨htvLe, htvEv⟩ := pg_validTuple_coord hmv qm
                          obtain ⟨htuLe, htuEv⟩ := pg_validTuple_coord hmu qm
                          have htvLeTu : tv qm ≤ tu qm := by
                            rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
                            · rw [htvEv hm0, htuEv hm0]; exact Nat.le_refl 0
                            · have hall := List.find?_eq_none.mp hf qm (List.mem_finRange qm)
                              dsimp only [pred] at hall
                              have h1 : decide (p ≤ m) = true := decide_eq_true (by omega)
                              have h2 : (m % 2 == 1) = true := by rw [hm1]; rfl
                              rw [h1, h2, Bool.and_self, Bool.true_and] at hall
                              have hnotLt : ¬ (tu qm < V) :=
                                of_decide_eq_false (Bool.eq_false_iff.mpr hall)
                              omega
                          cases hc : compare (tv qm) (tu qm) with
                          | lt => intro h; cases h
                          | gt => have := (pg_nat_compare_iff _ _).2.2.mp hc; omega
                          | eq => exact ihm (Nat.le_of_succ_le hm)
                  cases hc : lexCmpRange tv tu p (P + 1) (Nat.le_refl _) with
                  | lt => rfl
                  | eq => rfl
                  | gt => exact False.elim (hnoGt (P + 1) (Nat.le_refl _) hc)
          | some qStar =>
              dsimp only []
              have hqSpec := pg_find_fin_spec hf
              dsimp only [pred] at hqSpec
              obtain ⟨⟨hpqS, hqSOdd⟩, htuLtV⟩ := (Bool.and_eq_true _ _).mp hqSpec |>.imp_left
                (Bool.and_eq_true _ _).mp
              have hpLeQs : p ≤ qStar.val := of_decide_eq_true hpqS
              have htuQsLt : tu qStar < V := of_decide_eq_true htuLtV
              have hbeforeQs : ∀ q : Fin (P + 1), q.val < qStar.val → pred q = false := by
                intro q hqlt
                obtain ⟨_, pref, suf, hEq, hbef⟩ := List.find?_eq_some_iff_append.mp hf
                have htake : (List.finRange (P + 1)).take pref.length = pref := by
                  have := congrArg (List.take pref.length) hEq
                  rwa [List.take_left] at this
                have hlenLt : pref.length < (List.finRange (P + 1)).length := by
                  have := congrArg List.length hEq
                  rw [List.length_append, List.length_cons] at this; omega
                have hqsIdx : (List.finRange (P + 1))[pref.length]'hlenLt = qStar := by
                  have hget : (pref ++ (qStar :: suf))[pref.length]'(by
                      rw [List.length_append, List.length_cons]; omega) = qStar := by
                    rw [List.getElem_append_right (Nat.le_refl _)]
                    simp only [Nat.sub_self, List.getElem_cons_zero]
                  simp [hEq, hget]
                rw [List.getElem_finRange] at hqsIdx
                have hprefEq : pref.length = qStar.val := congrArg Fin.val hqsIdx
                have hqIn : q ∈ pref := by
                  rw [← htake, List.mem_take_iff_getElem]
                  refine ⟨q.val, ?_, ?_⟩
                  · rw [List.length_finRange] at hlenLt ⊢; omega
                  · simp
                exact Bool.not_eq_true' _ |>.mp (hbef q hqIn)
              have hincValid : isValidProgTuple V P (incOddTuple qStar tu) = true := by
                dsimp only [isValidProgTuple]
                rw [List.all_eq_true]; intro q _
                obtain ⟨hle, hev0⟩ := pg_validTuple_coord hmu q
                cases hb : (q.val % 2 == 1) with
                | true =>
                    simp only [↓reduceIte]
                    apply decide_eq_true
                    dsimp only [incOddTuple]
                    refine if hgt : qStar.val < q.val then ?_ else ?_
                    · rw [pg_ite_pos hgt]; exact hle
                    · rw [pg_ite_neg hgt]
                      refine if heq : q.val = qStar.val then ?_ else ?_
                      · rw [pg_ite_pos heq]
                        have hqEq : q = qStar := Fin.ext heq
                        rw [hqEq]; omega
                      · rw [pg_ite_neg heq]; exact Nat.zero_le V
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    apply decide_eq_true
                    dsimp only [incOddTuple]
                    have hq0 : q.val % 2 = 0 := by
                      rcases Nat.mod_two_eq_zero_or_one q.val with h0 | h1
                      · exact h0
                      · rw [h1] at hb; cases hb
                    refine if hgt : qStar.val < q.val then ?_ else ?_
                    · rw [pg_ite_pos hgt]; exact hev0 hq0
                    · rw [pg_ite_neg hgt]
                      have hne : q.val ≠ qStar.val := by
                        intro he; rw [← he, hq0] at hqSOdd; cases hqSOdd
                      exact pg_ite_neg hne _ _
              refine ⟨hincValid, ?_⟩
              cases mv with
              | none => rfl
              | some tv =>
                  dsimp only [pmDomAt, pmDomTuple, progValLe]
                  simp only [hpOdd, ↓reduceIte]
                  let t1 := incOddTuple qStar tu
                  -- 1) Show `t1 >_{≥ p} tu`:
                  have ht1GtTu : lexCmpRange t1 tu p (P + 1) (Nat.le_refl _) = .gt := by
                    have haux : ∀ (hi : Nat) (hhi : hi ≤ P + 1), qStar.val < hi →
                        lexCmpRange t1 tu p hi hhi = .gt := by
                      intro hi; induction hi with
                      | zero => intro _ h; omega
                      | succ m ihm =>
                          intro hm hlt
                          dsimp only [lexCmpRange]
                          rw [pg_ite_neg (by omega : ¬ (m < p))]
                          refine if hmq : m = qStar.val then ?_ else ?_
                          · have hfEq : (⟨m, hm⟩ : Fin (P + 1)) = qStar := Fin.ext hmq
                            rw [hfEq]
                            have ht1At : t1 qStar = tu qStar + 1 := by
                              dsimp only [t1, incOddTuple]
                              rw [pg_ite_neg (Nat.lt_irrefl _)]; simp only [↓reduceIte]
                            rw [ht1At, (pg_nat_compare_iff _ _).2.2.mpr (Nat.lt_succ_self _)]
                          · have hgt : qStar.val < m := by omega
                            have ht1At : t1 ⟨m, hm⟩ = tu ⟨m, hm⟩ := by
                              dsimp only [t1, incOddTuple]; exact pg_ite_pos hgt _ _
                            rw [ht1At, (pg_nat_compare_iff _ _).2.1.mpr rfl]
                            exact ihm (Nat.le_of_succ_le hm) hgt
                    exact haux (P + 1) (Nat.le_refl _) qStar.isLt
                  -- Equivalence by cases on both Booleans:
                  apply Bool.eq_iff_iff.mpr
                  constructor
                  · intro hdom
                    have htvGtTu : lexCmpRange tv tu p (P + 1) (Nat.le_refl _) = .gt :=
                      beq_iff_eq.mp hdom
                    -- Prove `lexCmpRange tv t1 0 hi _ != .lt` on `[0, hi)` when `tv >_{≥ p, < hi} tu`!
                    have hmin : ∀ (hi : Nat) (hhi : hi ≤ P + 1),
                        lexCmpRange tv tu p hi hhi = .gt →
                        lexCmpRange tv t1 0 hi hhi ≠ .lt := by
                      intro hi; induction hi with
                      | zero => intro _ h; cases h
                      | succ m ihm =>
                          intro hm hgt
                          dsimp only [lexCmpRange] at hgt ⊢
                          rw [pg_ite_neg (Nat.not_lt_zero m)]
                          refine if hmp : m < p then ?_ else ?_
                          · rw [pg_ite_pos hmp] at hgt; cases hgt
                          · rw [pg_ite_neg hmp] at hgt
                            cases hc : compare (tv ⟨m, hm⟩) (tu ⟨m, hm⟩) with
                            | lt => rw [hc] at hgt; cases hgt
                            | eq =>
                                rw [hc] at hgt
                                have htvEq : tv ⟨m, hm⟩ = tu ⟨m, hm⟩ := (pg_nat_compare_iff _ _).2.1.mp hc
                                have hnoGtBelow : ∀ (k : Nat) (hk : k ≤ P + 1),
                                    k ≤ qStar.val → lexCmpRange tv tu p k hk ≠ .gt := by
                                  intro k; induction k with
                                  | zero => intro _ _ h; cases h
                                  | succ j ihj =>
                                      intro hj hjk
                                      dsimp only [lexCmpRange]
                                      refine if hjp : j < p then ?_ else ?_
                                      · rw [pg_ite_pos hjp]; intro h; cases h
                                      · rw [pg_ite_neg hjp]
                                        obtain ⟨htvJ, htvEvJ⟩ := pg_validTuple_coord hmv ⟨j, hj⟩
                                        obtain ⟨_, htuEvJ⟩ := pg_validTuple_coord hmu ⟨j, hj⟩
                                        have hleJ : tv ⟨j, hj⟩ ≤ tu ⟨j, hj⟩ := by
                                          rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
                                          · rw [htvEvJ hj0, htuEvJ hj0]; exact Nat.le_refl 0
                                          · have hprF := hbeforeQs ⟨j, hj⟩ (show j < qStar.val by omega)
                                            dsimp only [pred] at hprF
                                            have h1 : decide (p ≤ j) = true := decide_eq_true (Nat.le_of_not_lt hjp)
                                            have h2 : (j % 2 == 1) = true := by rw [hj1]; rfl
                                            rw [h1, h2, Bool.and_self, Bool.true_and] at hprF
                                            have := of_decide_eq_false hprF; omega
                                        cases hcj : compare (tv ⟨j, hj⟩) (tu ⟨j, hj⟩) with
                                        | lt => intro h; cases h
                                        | gt => have := (pg_nat_compare_iff _ _).2.2.mp hcj; omega
                                        | eq => exact ihj (Nat.le_of_succ_le hj) (by omega)
                                have hqsLtM : qStar.val < m := by
                                  refine if hlt' : qStar.val < m then hlt' else ?_
                                  exact False.elim (hnoGtBelow m (Nat.le_of_succ_le hm) (by omega) hgt)
                                have ht1M : t1 ⟨m, hm⟩ = tu ⟨m, hm⟩ := by
                                  dsimp only [t1, incOddTuple]; exact pg_ite_pos hqsLtM _ _
                                rw [ht1M, htvEq, (pg_nat_compare_iff _ _).2.1.mpr rfl]
                                exact ihm (Nat.le_of_succ_le hm) hgt
                            | gt =>
                                have htvGt : tu ⟨m, hm⟩ < tv ⟨m, hm⟩ := (pg_nat_compare_iff _ _).2.2.mp hc
                                have hqsLeM : qStar.val ≤ m := by
                                  refine if hle' : qStar.val ≤ m then hle' else ?_
                                  obtain ⟨htvM, htvEvM⟩ := pg_validTuple_coord hmv ⟨m, hm⟩
                                  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
                                  · rw [htvEvM hm0] at htvGt; omega
                                  · have hprF := hbeforeQs ⟨m, hm⟩ (Nat.lt_of_not_ge hle')
                                    dsimp only [pred] at hprF
                                    have h1 : decide (p ≤ m) = true := decide_eq_true (Nat.le_of_not_lt hmp)
                                    have h2 : (m % 2 == 1) = true := by rw [hm1]; rfl
                                    rw [h1, h2, Bool.and_self, Bool.true_and] at hprF
                                    have := of_decide_eq_false hprF; omega
                                refine if hqsLt : qStar.val < m then ?_ else ?_
                                · have ht1M : t1 ⟨m, hm⟩ = tu ⟨m, hm⟩ := by
                                    dsimp only [t1, incOddTuple]; exact pg_ite_pos hqsLt _ _
                                  rw [ht1M, (pg_nat_compare_iff _ _).2.2.mpr htvGt]; intro h; cases h
                                · have hmqEq : m = qStar.val := by omega
                                  have hfEq : (⟨m, hm⟩ : Fin (P + 1)) = qStar := Fin.ext hmqEq
                                  rw [hfEq] at htvGt ⊢
                                  have ht1Qs : t1 qStar = tu qStar + 1 := by
                                    dsimp only [t1, incOddTuple]
                                    rw [pg_ite_neg (Nat.lt_irrefl _)]; simp only [↓reduceIte]
                                  rw [ht1Qs]
                                  cases hcmp2 : compare (tv qStar) (tu qStar + 1) with
                                  | lt => have := (pg_nat_compare_iff _ _).1.mp hcmp2; omega
                                  | gt => intro h; cases h
                                  | eq =>
                                      have hzeroBelow : ∀ (k : Nat) (hk : k ≤ P + 1),
                                          k ≤ qStar.val → lexCmpRange tv t1 0 k hk ≠ .lt := by
                                        intro k; induction k with
                                        | zero => intro _ _ h; cases h
                                        | succ j ihj =>
                                            intro hj hjk
                                            dsimp only [lexCmpRange]
                                            rw [pg_ite_neg (Nat.not_lt_zero j)]
                                            have ht1J : t1 ⟨j, hj⟩ = 0 := by
                                              dsimp only [t1, incOddTuple]
                                              rw [pg_ite_neg (by omega), pg_ite_neg (by omega)]
                                            rw [ht1J]
                                            cases hcj : compare (tv ⟨j, hj⟩) 0 with
                                            | lt => have := (pg_nat_compare_iff _ _).1.mp hcj; omega
                                            | gt => intro h; cases h
                                            | eq => exact ihj (Nat.le_of_succ_le hj) (by omega)
                                      exact hzeroBelow m (Nat.le_of_succ_le hm) (by omega)
                    have hne := hmin (P + 1) (Nat.le_refl _) htvGtTu
                    cases hres : lexCmpRange tv t1 0 (P + 1) (Nat.le_refl _) with
                    | lt => exact False.elim (hne hres)
                    | eq => rfl
                    | gt => rfl
                  · intro hle0
                    have hnlt0 : lexCmpRange tv t1 0 (P + 1) (Nat.le_refl _) ≠ .lt := by
                      intro he; rw [he] at hle0; cases hle0
                    have hnltP := pg_lexCmpRange_mono_lo tv t1 (Nat.zero_le p)
                      (P + 1) (Nat.le_refl _) hnlt0
                    rw [pg_lexCmpRange_eq_compare_key hmv hincValid p (P + 1) (Nat.le_refl _)] at hnltP
                    rw [pg_lexCmpRange_eq_compare_key hincValid hmu p (P + 1) (Nat.le_refl _)] at ht1GtTu
                    have h1 : pg_tupleKeyGe V t1 p ≤ pg_tupleKeyGe V tv p := by
                      refine if hlt' : pg_tupleKeyGe V tv p < pg_tupleKeyGe V t1 p then ?_ else by omega
                      exact False.elim (hnltP ((pg_nat_compare_iff _ _).1.mpr hlt'))
                    have h2 : pg_tupleKeyGe V tu p < pg_tupleKeyGe V t1 p :=
                      (pg_nat_compare_iff _ _).2.2.mp ht1GtTu
                    rw [pg_lexCmpRange_eq_compare_key hmv hmu p (P + 1) (Nat.le_refl _)]
                    change (compare (pg_tupleKeyGe V tv p) (pg_tupleKeyGe V tu p) == .gt) = true
                    exact beq_iff_eq.mpr ((pg_nat_compare_iff _ _).2.2.mpr (by omega))

private theorem pg_progValLe_trans {V P : Nat} {x y z : ProgVal P}
    (hx : isValidProgVal V P x = true) (hy : isValidProgVal V P y = true)
    (hz : isValidProgVal V P z = true)
    (h1 : progValLe x y = true) (h2 : progValLe y z = true) :
    progValLe x z = true := by
  have hr1 := (pg_progValLe_iff_rank hx hy).1.mp h1
  have hr2 := (pg_progValLe_iff_rank hy hz).1.mp h2
  exact (pg_progValLe_iff_rank hx hz).1.mpr (Nat.le_trans hr1 hr2)

private theorem pg_progValLe_refl {V P : Nat} {x : ProgVal P}
    (hx : isValidProgVal V P x = true) : progValLe x x = true :=
  (pg_progValLe_iff_rank hx hx).1.mpr (Nat.le_refl _)

private theorem pg_progValLe_total {V P : Nat} {x y : ProgVal P}
    (hx : isValidProgVal V P x = true) (hy : isValidProgVal V P y = true)
    (hnot : progValLe x y = false) : progValLe y x = true := by
  refine (pg_progValLe_iff_rank hy hx).1.mpr ?_
  refine if hle : pg_progValRank V P x ≤ pg_progValRank V P y then ?_ else by omega
  have ht := (pg_progValLe_iff_rank hx hy).1.mpr hle
  rw [hnot] at ht; cases ht

private theorem pg_foldl_ext_spec (isMax : Bool) {V P : Nat} (f : Fin V → ProgVal P)
    (hf : ∀ u, isValidProgVal V P (f u) = true) :
    ∀ (l : List (Fin V)) (acc : ProgVal P), isValidProgVal V P acc = true →
      let step := fun a u => if isMax then pg_progValMax a (f u) else pg_progValMin a (f u)
      let res := l.foldl step acc
      isValidProgVal V P res = true ∧
      ∀ z : ProgVal P, isValidProgVal V P z = true →
        (progValLe res z = true ↔
          if isMax then progValLe acc z = true ∧ ∀ u ∈ l, progValLe (f u) z = true
          else progValLe acc z = true ∨ ∃ u ∈ l, progValLe (f u) z = true)
  | [], acc, hacc =>
      ⟨hacc, fun z _ => by
        cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hm, _⟩ => nomatch hm)⟩
        · exact ⟨fun h => ⟨h, fun _ hm => nomatch hm⟩, fun h => h.1⟩⟩
  | u :: us, acc, hacc => by
      let m := if isMax then pg_progValMax acc (f u) else pg_progValMin acc (f u)
      have hmVal : isValidProgVal V P m = true := by
        cases isMax <;> simp only [m, Bool.false_eq_true, ↓reduceIte, pg_progValMin, pg_progValMax] <;>
          cases progValLe acc (f u) <;> first | exact hacc | exact hf u
      obtain ⟨hresVal, ih⟩ := pg_foldl_ext_spec isMax f hf us m hmVal
      refine ⟨hresVal, fun z hz => ?_⟩
      dsimp only [List.foldl_cons]
      rw [ih z hz]
      cases isMax <;> simp only [m, Bool.false_eq_true, ↓reduceIte]
      · have hmIff : progValLe (pg_progValMin acc (f u)) z = true ↔
            progValLe acc z = true ∨ progValLe (f u) z = true := by
          dsimp only [pg_progValMin]
          cases hle : progValLe acc (f u) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hfuLe := pg_progValLe_total hacc (hf u) hle
            exact ⟨Or.inr, fun h => h.elim (fun ha => pg_progValLe_trans (hf u) hacc hz hfuLe ha) id⟩
          · exact ⟨Or.inl, fun h => h.elim id (fun hfu => pg_progValLe_trans hacc (hf u) hz hle hfu)⟩
        rw [hmIff]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun hfu => Or.inr ⟨u, List.mem_cons_self, hfu⟩))
          (fun ⟨w, hw, hfw⟩ => Or.inr ⟨w, List.mem_cons_of_mem u hw, hfw⟩),
          fun h => h.elim (Or.inl ∘ Or.inl) (fun ⟨w, hw, hfw⟩ =>
            (List.mem_cons.mp hw).elim (fun he => Or.inl (Or.inr (he ▸ hfw))) (fun hr => Or.inr ⟨w, hr, hfw⟩))⟩
      · have hmIff : progValLe (pg_progValMax acc (f u)) z = true ↔
            progValLe acc z = true ∧ progValLe (f u) z = true := by
          dsimp only [pg_progValMax]
          cases hle : progValLe acc (f u) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hfuLe := pg_progValLe_total hacc (hf u) hle
            exact ⟨fun h => ⟨h, pg_progValLe_trans (hf u) hacc hz hfuLe h⟩, fun h => h.1⟩
          · exact ⟨fun h => ⟨pg_progValLe_trans hacc (hf u) hz hle h, h⟩, fun h => h.2⟩
        rw [hmIff]
        exact ⟨fun ⟨⟨ha, hfu⟩, hall⟩ =>
          ⟨ha, fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hfu) (hall w)⟩,
          fun ⟨ha, hall⟩ => ⟨⟨ha, hall u List.mem_cons_self⟩, fun w hw => hall w (List.mem_cons_of_mem u hw)⟩⟩

private theorem pg_botTuple_valid (V P : Nat) :
    isValidProgTuple V P (fun _ => 0) = true := by
  dsimp only [isValidProgTuple]
  rw [List.all_eq_true]; intro q _
  cases (q.val % 2 == 1) <;> simp

private theorem pg_jurdzinskiLift_galois {V P : Nat} (G : ParityGame V P)
    {μ : EvenProgressMeasure V P} (hμ : ∀ v, isValidProgVal V P (μ v) = true) :
    (∀ v, isValidProgVal V P (jurdzinskiLift G μ v) = true) ∧
    (∀ ν : EvenProgressMeasure V P, (∀ v, isValidProgVal V P (ν v) = true) →
      (pmLe (jurdzinskiLift G μ) ν ↔
        ∀ v : Fin V,
          (if G.owner v == false then
            (List.finRange V).any (fun u => G.adj v u && pmDomAt (G.prio v).val (ν v) (μ u))
          else
            (List.finRange V).all (fun u => Bool.not (G.adj v u) ||
              pmDomAt (G.prio v).val (ν v) (μ u))) = true)) := by
  have hfVal : ∀ v u, isValidProgVal V P (liftEdge G v (μ u)) = true :=
    fun v u => (pg_liftEdge_valid_and_galois G v (by exact rfl : isValidProgVal V P none = true) (hμ u)).1
  have hvVal : ∀ v, isValidProgVal V P (jurdzinskiLift G μ v) = true := by
    intro v
    dsimp only [jurdzinskiLift]
    cases G.owner v with
    | false => exact (pg_foldl_ext_spec false (fun u => liftEdge G v (μ u)) (hfVal v) _ none rfl).1
    | true =>
        exact (pg_foldl_ext_spec true (fun u => liftEdge G v (μ u)) (hfVal v) _
          (some fun _ => 0) (pg_botTuple_valid V P)).1
  refine ⟨hvVal, fun ν hν => ⟨fun hle v => ?_, fun hcond v => ?_⟩⟩
  · have hlv := hle v
    dsimp only [jurdzinskiLift] at hlv
    cases hoa : G.owner v with
    | false =>
        simp only [hoa, beq_self_eq_true, ↓reduceIte] at hlv ⊢
        have hiff := (pg_foldl_ext_spec false (fun u => liftEdge G v (μ u)) (hfVal v)
          ((List.finRange V).filter (fun u => G.adj v u)) none rfl).2 (ν v) (hν v)
        rcases hiff.mp hlv with hnone | ⟨u, huMem, hfu⟩
        · cases hnv : ν v with
          | none =>
              obtain ⟨u₀, hadj₀⟩ := G.has_succ v
              exact List.any_eq_true.mpr ⟨u₀, List.mem_finRange u₀, by rw [hadj₀]; rfl⟩
          | some _ => rw [hnv] at hnone; cases hnone
        · have hadj := (List.mem_filter.mp huMem).2
          have hdom := (pg_liftEdge_valid_and_galois G v (hν v) (hμ u)).2
          rw [← hdom] at hfu
          exact List.any_eq_true.mpr ⟨u, List.mem_finRange u, by rw [hadj, hfu]; rfl⟩
    | true =>
        simp only [hoa, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlv ⊢
        have hiff := (pg_foldl_ext_spec true (fun u => liftEdge G v (μ u)) (hfVal v)
          ((List.finRange V).filter (fun u => G.adj v u))
          (some fun _ => 0) (pg_botTuple_valid V P)).2 (ν v) (hν v)
        obtain ⟨_, hall⟩ := hiff.mp hlv
        rw [List.all_eq_true]; intro u _
        cases hadj : G.adj v u with
        | false => rfl
        | true =>
            simp only [Bool.not_true, Bool.false_or]
            have hfu := hall u (List.mem_filter.mpr ⟨List.mem_finRange u, hadj⟩)
            rwa [(pg_liftEdge_valid_and_galois G v (hν v) (hμ u)).2]
  · have hcv := hcond v
    dsimp only [jurdzinskiLift]
    cases hoa : G.owner v with
    | false =>
        simp only [hoa, beq_self_eq_true, ↓reduceIte] at hcv ⊢
        obtain ⟨u, _, huCond⟩ := List.any_eq_true.mp hcv
        obtain ⟨hadj, hdom⟩ := (Bool.and_eq_true _ _).mp huCond
        rw [(pg_liftEdge_valid_and_galois G v (hν v) (hμ u)).2] at hdom
        exact ((pg_foldl_ext_spec false (fun u => liftEdge G v (μ u)) (hfVal v)
          ((List.finRange V).filter (fun u => G.adj v u)) none rfl).2 (ν v) (hν v)).mpr
          (Or.inr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, hadj⟩, hdom⟩)
    | true =>
        simp only [hoa, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hcv ⊢
        have hbotLe : progValLe (some fun _ => 0) (ν v) = true := by
          apply (pg_progValLe_iff_rank (x := some fun _ => 0) (pg_botTuple_valid V P) (hν v)).1.mpr
          have hz0 : pg_progValRank V P (some fun _ => 0) = 0 := by
            dsimp only [pg_progValRank, pg_tupleKeyGe]
            suffices ∀ (hi : Nat) (hhi : hi ≤ P + 1),
                pg_tupleKeyRange V (fun _ => 0) 0 hi hhi = 0 by exact this (P + 1) (Nat.le_refl _)
            intro hi; induction hi with
            | zero => intro _; rfl
            | succ m ihm =>
                intro hm; dsimp only [pg_tupleKeyRange]
                rw [pg_ite_neg (Nat.not_lt_zero m), Nat.zero_mul, Nat.zero_add]
                exact ihm (Nat.le_of_succ_le hm)
          rw [hz0]; exact Nat.zero_le _
        refine ((pg_foldl_ext_spec true (fun u => liftEdge G v (μ u)) (hfVal v)
          ((List.finRange V).filter (fun u => G.adj v u))
          (some fun _ => 0) (pg_botTuple_valid V P)).2 (ν v) (hν v)).mpr ⟨hbotLe, ?_⟩
        intro u huMem
        have hadj := (List.mem_filter.mp huMem).2
        have huOk := List.all_eq_true.mp hcv u (List.mem_finRange u)
        rw [hadj] at huOk; simp only [Bool.not_true, Bool.false_or] at huOk
        rwa [← (pg_liftEdge_valid_and_galois G v (hν v) (hμ u)).2]

private theorem pg_isEvenPM_iff_preFixed {V P : Nat} (G : ParityGame V P)
    (μ : EvenProgressMeasure V P) :
    isEvenProgressMeasure G μ = true ↔
      (∀ v, isValidProgVal V P (μ v) = true) ∧ pmLe (jurdzinskiLift G μ) μ := by
  constructor
  · intro hpm
    have hall := List.all_eq_true.mp hpm
    have hv : ∀ v, isValidProgVal V P (μ v) = true :=
      fun v => (Bool.and_eq_true _ _).mp (hall v (List.mem_finRange v)) |>.1
    refine ⟨hv, ((pg_jurdzinskiLift_galois G hv).2 μ hv).mpr fun v => ?_⟩
    exact (Bool.and_eq_true _ _).mp (hall v (List.mem_finRange v)) |>.2
  · rintro ⟨hv, hpre⟩
    dsimp only [isEvenProgressMeasure]
    rw [List.all_eq_true]; intro v _
    rw [hv v, Bool.true_and]
    exact ((pg_jurdzinskiLift_galois G hv).2 μ hv).mp hpre v

private theorem pg_jurdzinskiLift_mono {V P : Nat} (G : ParityGame V P)
    {μ₁ μ₂ : EvenProgressMeasure V P}
    (h1 : ∀ v, isValidProgVal V P (μ₁ v) = true)
    (h2 : ∀ v, isValidProgVal V P (μ₂ v) = true)
    (hle : pmLe μ₁ μ₂) :
    pmLe (jurdzinskiLift G μ₁) (jurdzinskiLift G μ₂) := by
  have hl2Val := (pg_jurdzinskiLift_galois G h2).1
  have hself : pmLe (jurdzinskiLift G μ₂) (jurdzinskiLift G μ₂) :=
    fun v => pg_progValLe_refl (hl2Val v)
  have hcond2 := ((pg_jurdzinskiLift_galois G h2).2 (jurdzinskiLift G μ₂) hl2Val).mp hself
  apply ((pg_jurdzinskiLift_galois G h1).2 (jurdzinskiLift G μ₂) hl2Val).mpr
  intro v
  have hedgeMono : ∀ u : Fin V,
      pmDomAt (G.prio v).val (jurdzinskiLift G μ₂ v) (μ₂ u) = true →
      pmDomAt (G.prio v).val (jurdzinskiLift G μ₂ v) (μ₁ u) = true := by
    intro u hdom2
    -- Via Galois + monotonicity? Wait: `liftEdge` is monotone directly!
    -- Show `progValLe (liftEdge G v (μ₁ u)) (liftEdge G v (μ₂ u)) = true`:
    -- Equivalently `pmDomAt p (liftEdge G v (μ₂ u)) (μ₁ u) = true`!
    cases hm2 : μ₂ u with
    | none =>
        cases hm1 : μ₁ u with
        | none => rwa [hm2] at hdom2
        | some t1 =>
            have hl := hle u; rw [hm1, hm2] at hl
            cases hlv2 : jurdzinskiLift G μ₂ v with
            | none => rfl
            | some _ => rw [hlv2, hm2] at hdom2; cases hdom2
    | some t2 =>
        cases hm1 : μ₁ u with
        | none =>
            have hl := hle u; rw [hm1, hm2] at hl; cases hl
        | some t1 =>
            cases hlv2 : jurdzinskiLift G μ₂ v with
            | none => rfl
            | some tv =>
                have ht1 : isValidProgTuple V P t1 = true := by
                  have h := h1 u; rw [hm1] at h; exact h
                have ht2 : isValidProgTuple V P t2 = true := by
                  have h := h2 u; rw [hm2] at h; exact h
                have htv : isValidProgTuple V P tv = true := by
                  have h := hl2Val v; rw [hlv2] at h; exact h
                have hl := hle u; rw [hm1, hm2] at hl
                dsimp only [progValLe] at hl
                have hnlt0 : lexCmpRange t2 t1 0 (P + 1) (Nat.le_refl _) ≠ .lt := by
                  intro he; rw [he] at hl; cases hl
                let p := (G.prio v).val
                have hnltP := pg_lexCmpRange_mono_lo t2 t1 (Nat.zero_le p)
                  (P + 1) (Nat.le_refl _) hnlt0
                rw [pg_lexCmpRange_eq_compare_key ht2 ht1 p (P + 1) (Nat.le_refl _)] at hnltP
                have hk12 : pg_tupleKeyGe V t1 p ≤ pg_tupleKeyGe V t2 p := by
                  refine if hlt' : pg_tupleKeyGe V t2 p < pg_tupleKeyGe V t1 p then ?_ else by omega
                  exact False.elim (hnltP ((pg_nat_compare_iff _ _).1.mpr hlt'))
                rw [hlv2, hm2] at hdom2
                dsimp only [pmDomAt] at hdom2
                dsimp only [pmDomAt, pmDomTuple]
                obtain ⟨hk2v, hodd2v⟩ := pg_pmDomTuple_keys htv ht2 (Nat.le_refl p) hdom2
                cases hpOdd : ((G.prio v).val % 2 == 1) with
                | true =>
                    simp only [↓reduceIte]
                    have hlt2v := hodd2v rfl (beq_iff_eq.mp hpOdd)
                    rw [pg_lexCmpRange_eq_compare_key htv ht1 p (P + 1) (Nat.le_refl _)]
                    change (compare (pg_tupleKeyGe V tv p) (pg_tupleKeyGe V t1 p) == .gt) = true
                    exact beq_iff_eq.mpr ((pg_nat_compare_iff _ _).2.2.mpr (by omega))
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [pg_lexCmpRange_eq_compare_key htv ht1 p (P + 1) (Nat.le_refl _)]
                    change (compare (pg_tupleKeyGe V tv p) (pg_tupleKeyGe V t1 p) != .lt) = true
                    cases hc : compare (pg_tupleKeyGe V tv p) (pg_tupleKeyGe V t1 p) with
                    | lt => have := (pg_nat_compare_iff _ _).1.mp hc; omega
                    | eq => rfl
                    | gt => rfl
  have hcv := hcond2 v
  cases hoa : G.owner v with
  | false =>
      simp [hoa] at hcv ⊢
      obtain ⟨u, hadj, hd2⟩ := hcv
      exact ⟨u, hadj, hedgeMono u hd2⟩
  | true =>
      simp [hoa] at hcv ⊢
      intro u
      exact (hcv u).imp_right (hedgeMono u)

private theorem pg_jurdzinskiIter_valid {V P : Nat} (G : ParityGame V P) :
    ∀ k : Nat, ∀ v : Fin V, isValidProgVal V P (jurdzinskiIter G k v) = true
  | 0, _ => pg_botTuple_valid V P
  | k + 1, v => (pg_jurdzinskiLift_galois G (pg_jurdzinskiIter_valid G k)).1 v

private theorem pg_bot_pmLe {V P : Nat} (G : ParityGame V P) {μ : EvenProgressMeasure V P}
    (hμ : ∀ v, isValidProgVal V P (μ v) = true) :
    pmLe (jurdzinskiIter G 0) μ := by
  intro v
  dsimp only [jurdzinskiIter]
  apply (pg_progValLe_iff_rank (x := some fun _ => 0) (pg_botTuple_valid V P) (hμ v)).1.mpr
  have hz0 : pg_progValRank V P (some fun _ => 0) = 0 := by
    dsimp only [pg_progValRank, pg_tupleKeyGe]
    suffices ∀ (hi : Nat) (hhi : hi ≤ P + 1),
        pg_tupleKeyRange V (fun _ => 0) 0 hi hhi = 0 by exact this (P + 1) (Nat.le_refl _)
    intro hi; induction hi with
    | zero => intro _; rfl
    | succ m ihm =>
        intro hm; dsimp only [pg_tupleKeyRange]
        rw [pg_ite_neg (Nat.not_lt_zero m), Nat.zero_mul, Nat.zero_add]
        exact ihm (Nat.le_of_succ_le hm)
  rw [hz0]; exact Nat.zero_le _

private theorem pg_jurdzinskiIter_step_le {V P : Nat} (G : ParityGame V P) :
    ∀ k : Nat, pmLe (jurdzinskiIter G k) (jurdzinskiIter G (k + 1))
  | 0 => pg_bot_pmLe G (pg_jurdzinskiIter_valid G 1)
  | k + 1 =>
      pg_jurdzinskiLift_mono G (pg_jurdzinskiIter_valid G k) (pg_jurdzinskiIter_valid G (k + 1))
        (pg_jurdzinskiIter_step_le G k)

private def pg_pmRankSum {V P : Nat} (μ : EvenProgressMeasure V P) : Nat :=
  (List.finRange V).foldl (fun acc v => acc + pg_progValRank V P (μ v)) 0

private theorem pg_foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (l : List α) (acc : Nat),
      l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0
  | [], acc => (Nat.add_zero acc).symm
  | x :: xs, acc => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [pg_foldl_add_shift f xs (acc + f x), pg_foldl_add_shift f xs (f x), Nat.add_assoc]

private theorem pg_pmRankSum_le_max {V P : Nat} (μ : EvenProgressMeasure V P)
    (hμ : ∀ v, isValidProgVal V P (μ v) = true) :
    pg_pmRankSum μ ≤ V * (V + 1) ^ (P + 1) := by
  dsimp only [pg_pmRankSum]
  have hpt : ∀ v : Fin V, pg_progValRank V P (μ v) ≤ (V + 1) ^ (P + 1) := by
    intro v
    cases hmv : μ v with
    | none => exact Nat.le_refl _
    | some tv =>
        have htv : isValidProgTuple V P tv = true := by have h := hμ v; rw [hmv] at h; exact h
        exact Nat.le_of_lt (pg_tupleKeyRange_lt_pow htv 0 (P + 1) (Nat.le_refl _))
  have haux : ∀ l : List (Fin V),
      l.foldl (fun acc v => acc + pg_progValRank V P (μ v)) 0 ≤ l.length * (V + 1) ^ (P + 1) := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [pg_foldl_add_shift _ xs, Nat.succ_mul]
        have hx := hpt x
        omega
  simpa [List.length_finRange] using haux (List.finRange V)

private theorem pg_pm_eq_or_strict_rank {V P : Nat} {μ₁ μ₂ : EvenProgressMeasure V P}
    (h1 : ∀ v, isValidProgVal V P (μ₁ v) = true)
    (h2 : ∀ v, isValidProgVal V P (μ₂ v) = true)
    (hle : pmLe μ₁ μ₂) :
    μ₁ = μ₂ ∨ pg_pmRankSum μ₁ < pg_pmRankSum μ₂ := by
  cases hf : (List.finRange V).find?
      (fun v => decide (pg_progValRank V P (μ₁ v) < pg_progValRank V P (μ₂ v))) with
  | none =>
      left; funext v
      have hall := List.find?_eq_none.mp hf v (List.mem_finRange v)
      have hnlt : ¬ (pg_progValRank V P (μ₁ v) < pg_progValRank V P (μ₂ v)) :=
        of_decide_eq_false (Bool.eq_false_iff.mpr hall)
      have hrle := (pg_progValLe_iff_rank (h1 v) (h2 v)).1.mp (hle v)
      exact (pg_progValLe_iff_rank (h1 v) (h2 v)).2 (by omega)
  | some w =>
      right
      have hwLt : pg_progValRank V P (μ₁ w) < pg_progValRank V P (μ₂ w) :=
        of_decide_eq_true (pg_find_fin_spec hf)
      have hpt : ∀ v : Fin V, pg_progValRank V P (μ₁ v) ≤ pg_progValRank V P (μ₂ v) :=
        fun v => (pg_progValLe_iff_rank (h1 v) (h2 v)).1.mp (hle v)
      dsimp only [pg_pmRankSum]
      have haux : ∀ l : List (Fin V),
          (l.foldl (fun a v => a + pg_progValRank V P (μ₁ v)) 0 ≤
            l.foldl (fun a v => a + pg_progValRank V P (μ₂ v)) 0) ∧
          (w ∈ l →
            l.foldl (fun a v => a + pg_progValRank V P (μ₁ v)) 0 <
              l.foldl (fun a v => a + pg_progValRank V P (μ₂ v)) 0) := by
        intro l; induction l with
        | nil => exact ⟨Nat.le_refl 0, fun hm => nomatch hm⟩
        | cons x xs ih =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [pg_foldl_add_shift _ xs (pg_progValRank V P (μ₁ x)),
              pg_foldl_add_shift _ xs (pg_progValRank V P (μ₂ x))]
            have hx := hpt x
            refine ⟨by have := ih.1; omega, fun hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hrest
            · have := ih.1; omega
            · have := ih.2 hrest; omega
      exact (haux (List.finRange V)).2 (List.mem_finRange w)

/-- **Least Fixed-Point &Minimality Theorem (`leastEvenProgressMeasure_spec`):**
`leastEvenProgressMeasure G` is a valid Even progress measure, is a fixed point of `jurdzinskiLift`,
and lies pointwise below (`pmLe`) EVERY valid `EvenProgressMeasure` on `G`. -/
theorem leastEvenProgressMeasure_spec {V P : Nat} (G : ParityGame V P) :
    isEvenProgressMeasure G (leastEvenProgressMeasure G) = true ∧
    jurdzinskiLift G (leastEvenProgressMeasure G) = leastEvenProgressMeasure G ∧
    (∀ μ : EvenProgressMeasure V P, isEvenProgressMeasure G μ = true →
      pmLe (leastEvenProgressMeasure G) μ) := by
  let M := V * (V + 1) ^ (P + 1)
  have hex : ∃ k ≤ M, jurdzinskiIter G (k + 1) = jurdzinskiIter G k := by
    suffices ∀ m : Nat, m ≤ M + 1 →
        (∃ k < m, jurdzinskiIter G (k + 1) = jurdzinskiIter G k) ∨
        m ≤ pg_pmRankSum (jurdzinskiIter G m) by
      rcases this (M + 1) (Nat.le_refl _) with ⟨k, hk, hfix⟩ | hge
      · exact ⟨k, Nat.le_of_lt_succ hk, hfix⟩
      · have hmax := pg_pmRankSum_le_max (jurdzinskiIter G (M + 1))
          (pg_jurdzinskiIter_valid G (M + 1))
        omega
    intro m hm; induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ihm =>
        rcases ihm (Nat.le_of_succ_le hm) with ⟨k, hk, hfix⟩ | hge
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hfix⟩
        · rcases pg_pm_eq_or_strict_rank (pg_jurdzinskiIter_valid G m)
            (pg_jurdzinskiIter_valid G (m + 1)) (pg_jurdzinskiIter_step_le G m) with heq | hlt
          · exact Or.inl ⟨m, Nat.lt_succ_self m, heq.symm⟩
          · exact Or.inr (by omega)
  obtain ⟨k₀, hk₀, hfix⟩ := hex
  have hstab : ∀ d : Nat, jurdzinskiIter G (k₀ + d) = jurdzinskiIter G k₀ := by
    intro d; induction d with
    | zero => rfl
    | succ d ihd => rw [← Nat.add_assoc, jurdzinskiIter, ihd]; exact hfix
  have heqLeast : leastEvenProgressMeasure G = jurdzinskiIter G k₀ := by
    dsimp only [leastEvenProgressMeasure]
    have hadd : M + 1 = k₀ + (M + 1 - k₀) := by omega
    rw [hadd, hstab]
  have hfixLeast : jurdzinskiLift G (leastEvenProgressMeasure G) = leastEvenProgressMeasure G := by
    rw [heqLeast]; exact hfix
  have hvalLeast : ∀ v, isValidProgVal V P (leastEvenProgressMeasure G v) = true := by
    rw [heqLeast]; exact pg_jurdzinskiIter_valid G k₀
  have hpmLeast : isEvenProgressMeasure G (leastEvenProgressMeasure G) = true :=
    (pg_isEvenPM_iff_preFixed G _).mpr ⟨hvalLeast,
      fun v => by rw [hfixLeast]; exact pg_progValLe_refl (hvalLeast v)⟩
  refine ⟨hpmLeast, hfixLeast, fun μ hμ => ?_⟩
  obtain ⟨hμVal, hμPre⟩ := (pg_isEvenPM_iff_preFixed G μ).mp hμ
  have hiterLe : ∀ k : Nat, pmLe (jurdzinskiIter G k) μ := by
    intro k; induction k with
    | zero => exact pg_bot_pmLe G hμVal
    | succ k ihk =>
        intro v
        have h1 := pg_jurdzinskiLift_mono G (pg_jurdzinskiIter_valid G k) hμVal ihk v
        exact pg_progValLe_trans ((pg_jurdzinskiLift_galois G (pg_jurdzinskiIter_valid G k)).1 v)
          ((pg_jurdzinskiLift_galois G hμVal).1 v) (hμVal v) h1 (hμPre v)
  exact hiterLe (M + 1)

/-- **Uniqueness of the Least Even Progress Measure (`leastEvenProgressMeasure_unique`):**
`leastEvenProgressMeasure G` is the UNIQUE valid Even progress measure pointwise `≤` every valid
Even progress measure. -/
theorem leastEvenProgressMeasure_unique {V P : Nat} (G : ParityGame V P)
    (μ : EvenProgressMeasure V P) :
    (isEvenProgressMeasure G μ = true ∧
      ∀ ν : EvenProgressMeasure V P, isEvenProgressMeasure G ν = true → pmLe μ ν) ↔
    μ = leastEvenProgressMeasure G := by
  obtain ⟨hpmStar, _, hminStar⟩ := leastEvenProgressMeasure_spec G
  constructor
  · rintro ⟨hpm, hmin⟩
    have h1 := hmin (leastEvenProgressMeasure G) hpmStar
    have h2 := hminStar μ hpm
    have hvμ := ((pg_isEvenPM_iff_preFixed G μ).mp hpm).1
    have hvStar := ((pg_isEvenPM_iff_preFixed G _).mp hpmStar).1
    funext v
    have hr1 := (pg_progValLe_iff_rank (hvμ v) (hvStar v)).1.mp (h1 v)
    have hr2 := (pg_progValLe_iff_rank (hvStar v) (hvμ v)).1.mp (h2 v)
    exact (pg_progValLe_iff_rank (hvμ v) (hvStar v)).2 (by omega)
  · rintro rfl
    exact ⟨hpmStar, hminStar⟩

/-- **Jurdziński Canonical `UP ∩ coUP` Witness Theorem (`parityGame_up_inter_coup_canonical_witness`):**
For every finite `ParityGame V P` and vertex `v₀`:
1. Even wins from `v₀` iff `(leastEvenProgressMeasure G) v₀ ≠ none` (unique canonical Even witness),
2. Odd wins from `v₀` iff `(leastEvenProgressMeasure G.dual) v₀ ≠ none` (unique canonical Odd
   witness), and
3. Exactly one of `(leastEvenProgressMeasure G) v₀ ≠ none` and
   `(leastEvenProgressMeasure G.dual) v₀ ≠ none` holds! -/
theorem parityGame_up_inter_coup_canonical_witness {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) :
    (EvenWinsFrom G v₀ ↔ leastEvenProgressMeasure G v₀ ≠ none) ∧
    (OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none) ∧
    ((leastEvenProgressMeasure G v₀ ≠ none ↔ leastEvenProgressMeasure G.dual v₀ = none)) := by
  have hevIff : ∀ {P' : Nat} (H : ParityGame V P'),
      EvenWinsFrom H v₀ ↔ leastEvenProgressMeasure H v₀ ≠ none := by
    intro P' H
    obtain ⟨hpmStar, _, hminStar⟩ := leastEvenProgressMeasure_spec H
    constructor
    · intro hEW
      obtain ⟨μ, hpm, hfin⟩ := (parityGame_evenWins_iff_progressMeasure H v₀).mp hEW
      have hle := hminStar μ hpm v₀
      intro hnone
      rw [hnone] at hle
      cases hm : μ v₀ with
      | none => exact hfin hm
      | some _ => rw [hm] at hle; cases hle
    · intro hfin
      exact (parityGame_evenWins_iff_progressMeasure H v₀).mpr
        ⟨leastEvenProgressMeasure H, hpmStar, hfin⟩
  have hE := hevIff G
  have hO : OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none := by
    rw [← evenWinsFrom_dual_iff_oddWinsFrom]; exact hevIff G.dual
  obtain ⟨hdet, hdisj⟩ := parityGame_positional_determinacy G v₀
  refine ⟨hE, hO, ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · cases hd : leastEvenProgressMeasure G.dual v₀ with
    | none => rfl
    | some _ =>
        exact False.elim (hdisj ⟨hE.mpr h1, hO.mpr (by rw [hd]; intro h; cases h)⟩)
  · rcases hdet with hEW | hOW
    · exact hE.mp hEW
    · exact False.elim ((hO.mp hOW) h2)

end PNP.ParityGameUPCoUPAndWitnessing
