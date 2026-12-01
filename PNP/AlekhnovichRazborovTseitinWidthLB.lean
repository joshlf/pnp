/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedBranchWidthFPTResolution
import PNP.GraphOrderingPrincipleCore

/-!
# Alekhnovich–Razborov Tseitin Width Lower Bound & Branch-Width Equivalence

This module formalizes the lower-bound half of **Michael Alekhnovich & Alexander A. Razborov
(*FOCS* 2002 / *Comput. Complex.* 20(4):649–678, 2011, `doi:10.1007/s00037-011-0033-1`)**,
*"Satisfiability, Branch-Width and Tseitin Tautologies"*, together with the tight grid and
bounded-degree expander phase transitions:

1. **Weighted Charge Measure & Separator Oracle (`Section 1`):**
   - Proves that on any connected `TseitinGraph G` with odd total charge, every `DAGResProof` of
     `tseitinCNF G charge` must invoke an axiom clause for every vertex `v`, forcing
     `(incEdges G v).length ≤ π.width` (`tseitin_maxDeg_le_width`).
   - Generalizes the Ben-Sasson–Wigderson charge complexity to arbitrary nonnegative vertex weights
     `wt : Fin G.numV → Nat` (`muWt`), proving subadditivity under weakening and resolution,
     boundary-touch (`(cutEdges G S).length ≤ clauseWidth C`), and the balanced weighted separator
     theorem (`tseitin_weighted_separator`).

2. **Constructive Carving Decomposition & Width Equivalence (`Section 2`):**
   - Uses `tseitin_weighted_separator` recursively with boundary-incidence weights (peeling heavy
     boundary vertices when `wt(v₀) > |C_X|/3` and splitting balanced regions otherwise) to
     construct a `CarvingDecomp G` of width `≤ 3 * π.width` from any `DAGResProof` `π`
     (`tseitin_dagRes_gives_carvingDecomp`).
   - Combines with `bw_cw_sandwich`, `tw_le_three_halves_bw`, `bounded_carvingWidth_tseitin_dagRes_ub`,
     and `bounded_treewidth_tseitin_dagRes_ub` to establish the Alekhnovich–Razborov equivalence
     `Ω(bw(G)) ≤ w(Tseitin(G, χ) ⊢ ⊥) ≤ O(Δ · bw(G))` and `Ω(tw(G)) ≤ w ≤ O(Δ · tw(G))`
     (`alekhnovich_razborov_tseitin_width_eq_theta_bw`,
     `alekhnovich_razborov_tseitin_width_eq_theta_tw`).

3. **2D & 3D Grid Phase Transitions (`Section 3`):**
   - **2D `m × m` Grid (`grid2Graph m`, `N = m^2`):** tight `Θ(m) = Θ(√N)` `DAGRes` width,
     exponential `2 ^ Ω(m)` `TreeRes` size lower bound via `bsw_tree_width_to_size`, and
     `O(m^2 · 2 ^ (6m + 10))` `DAGRes` size upper bound (`grid2_tseitin_phase_transition`).
   - **3D `m × m × m` Grid (`grid3Graph m`, `N = m^3`):** `Ω(m^2) = Ω(N^{2/3})` width lower bound
     and `2 ^ Ω(m) = 2 ^ Ω(N^{1/3})` `DAGRes` size lower bound via `bsw_dag_width_to_size` and
     `grid3_expansion` (`grid3_tseitin_dagRes_exp_lb`).

4. **Explicit Bounded-Degree Expander (`Section 4`):**
   - Converts `SimpleGraphSpec n` into `TseitinGraph` (`simpleGraphToTseitin`) and proves that
     `explicitMGTGraph n` (`n ≥ 64`, degree `≤ 22`, `(n/2, 31)`-vertex expander) yields edge-cut
     expansion `≥ n / 93`, `cw ≥ n / 93`, `bw ≥ n / 2046`, and an unconditional `2 ^ Ω(n)` `DAGRes`
     size lower bound (`explicit_mgt_tseitin_dagRes_exp_lb`).

## References

- Michael Alekhnovich & Alexander A. Razborov (2002 / 2011), *Satisfiability, branch-width and
  Tseitin tautologies*, FOCS 2002 / Comput. Complex. 20(4):649–678,
  `doi:10.1007/s00037-011-0033-1`.
- Neil Robertson & Paul D. Seymour (1991), *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B 52(2):153–190.
- Eli Ben-Sasson & Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2):149–169.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlekhnovichRazborovTseitinWidthLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BoundedBranchWidthFPTResolution
open PNP.GraphOrderingPrincipleCore

/-! ## Section 1: Vertex Weights, Forced Degree Bound, & Weighted Charge `muWt` -/

/-- Total weight of a vertex list `S` under weight function `wt : Fin G.numV → Nat`. -/
def vertexWtSum (G : TseitinGraph) (wt : Fin G.numV → Nat) (S : List (Fin G.numV)) : Nat :=
  (S.map wt).sum

private theorem ar_memBool_true {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem ar_memBool_false {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases h : memBool x xs
  · exact ⟨fun _ hx => (by have h1 := ar_memBool_true.mpr hx; rw [h] at h1; cases h1), fun _ => rfl⟩
  · exact ⟨fun h' => (by cases h'), fun hnot => False.elim (hnot (ar_memBool_true.mp h))⟩

private theorem ar_assignToWord_len {n : Nat} (a : Assignment n) :
    (assignToWord a).length = n := by
  simp only [assignToWord, List.length_map, List.length_finRange]

private theorem ar_wordAssign_assignToWord {n : Nat} (a : Assignment n) (i : Fin n) :
    wordAssign (assignToWord a) i = a i := by
  dsimp only [wordAssign, assignToWord]
  have hi : i.val < ((List.finRange n).map a).length := by
    rw [List.length_map, List.length_finRange]; exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

private theorem ar_mem_allWords {k : Nat} (w : List Bool) :
    w ∈ allWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
      cases w with
      | nil => exact ⟨fun _ => rfl, fun _ => List.mem_cons_self⟩
      | cons _ _ =>
          exact ⟨fun h => (by cases List.mem_singleton.mp h), fun h => (by cases h)⟩
  | succ k ih =>
      cases w with
      | nil =>
          dsimp only [allWords]
          constructor
          · intro h
            rcases List.mem_append.mp h with h1 | h2
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
          · intro h; cases h
      | cons b bs =>
          simp only [allWords, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons]
          constructor
          · rintro (⟨xs, hx, rfl, rfl⟩ | ⟨xs, hx, rfl, rfl⟩) <;>
              exact congrArg Nat.succ ((ih xs).mp hx)
          · intro h
            have hbs : bs ∈ allWords k := (ih bs).mpr (Nat.succ.inj h)
            cases b
            · exact Or.inl ⟨bs, hbs, rfl, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl, rfl⟩

private theorem ar_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      have hnd_cons := List.nodup_cons.mp hnd
      have hx : x ∈ l₂ := hsub x List.mem_cons_self
      let l₂' := l₂.erase x
      have hsub' : ∀ y ∈ xs, y ∈ l₂' := fun y hy => by
        have hy2 : y ∈ l₂ := hsub y (List.mem_cons_of_mem _ hy)
        have hne : y ≠ x := fun heq => hnd_cons.1 (heq ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr hy2
      have ih := ar_nodup_len_le xs l₂' hnd_cons.2 hsub'
      have hlen : l₂'.length + 1 = l₂.length := by
        have h1 := List.length_erase_of_mem hx
        have h2 := List.length_pos_of_mem hx
        dsimp only [l₂']
        omega
      rw [List.length_cons, ← hlen]
      exact Nat.succ_le_succ ih

private theorem ar_list_eq_nil_iff {α : Type} (xs : List α) :
    xs = [] ↔ ∀ x, x ∉ xs := by
  cases xs with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons x _ => exact ⟨fun h => (by cases h), fun h => False.elim (h x List.mem_cons_self)⟩

private theorem ar_length_filter_ne_lt {α : Type} [DecidableEq α] (xs : List α) {u : α}
    (hu : u ∈ xs) : (xs.filter fun v => decide (v ≠ u)).length + 1 ≤ xs.length := by
  induction xs with
  | nil => cases hu
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hxu : x = u
      · subst hxu
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (List.length_filter_le _ _)
      · have hu_xs : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hxu rfl)
          · exact h
        simp only [ne_eq, hxu, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (ih hu_xs)

private theorem vertexWtSum_cons (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (v : Fin G.numV) (S : List (Fin G.numV)) :
    vertexWtSum G wt (v :: S) = wt v + vertexWtSum G wt S := rfl

private theorem vertexWtSum_append (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (S₁ S₂ : List (Fin G.numV)) :
    vertexWtSum G wt (S₁ ++ S₂) = vertexWtSum G wt S₁ + vertexWtSum G wt S₂ := by
  simp only [vertexWtSum, List.map_append, List.sum_append]

private theorem vertexWtSum_filter_add_not (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (p : Fin G.numV → Bool) (S : List (Fin G.numV)) :
    vertexWtSum G wt (S.filter p) + vertexWtSum G wt (S.filter fun v => !p v) =
      vertexWtSum G wt S := by
  induction S with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.filter_cons]
      cases hp : p v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, vertexWtSum_cons]
        omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, vertexWtSum_cons]
        omega

private theorem vertexWtSum_le_of_subset (G : TseitinGraph) (wt : Fin G.numV → Nat) :
    ∀ (S₁ S₂ : List (Fin G.numV)), S₁.Nodup → (∀ v ∈ S₁, v ∈ S₂) →
      vertexWtSum G wt S₁ ≤ vertexWtSum G wt S₂
  | [], _, _, _ => Nat.zero_le _
  | v :: vs, S₂, hnd, hsub => by
      have hnd_c := List.nodup_cons.mp hnd
      have hv : v ∈ S₂ := hsub v List.mem_cons_self
      let S₂' := S₂.erase v
      have hsub' : ∀ u ∈ vs, u ∈ S₂' := fun u hu => by
        have hne : u ≠ v := fun heq => hnd_c.1 (heq ▸ hu)
        exact (List.mem_erase_of_ne hne).mpr (hsub u (List.mem_cons_of_mem _ hu))
      have ih := vertexWtSum_le_of_subset G wt vs S₂' hnd_c.2 hsub'
      have hsum : vertexWtSum G wt S₂ = wt v + vertexWtSum G wt S₂' := by
        clear ih hsub' hsub hnd_c hnd vs
        induction S₂ with
        | nil => cases hv
        | cons y ys ihy =>
            by_cases hyv : y = v
            · subst hyv
              simp only [S₂', List.erase_cons_head, vertexWtSum_cons]
            · have hv_ys : v ∈ ys := by
                rcases List.mem_cons.mp hv with rfl | h
                · exact False.elim (hyv rfl)
                · exact h
              have hy_ne : (y == v) = false := beq_false_of_ne hyv
              simp only [S₂', List.erase_cons, hy_ne]
              change wt y + vertexWtSum G wt ys = wt v + (wt y + vertexWtSum G wt (ys.erase v))
              rw [ihy hv_ys]
              omega
      rw [vertexWtSum_cons, hsum]
      exact Nat.add_le_add_left ih (wt v)

private theorem vertexWtSum_filter_le (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (p : Fin G.numV → Bool) (S : List (Fin G.numV)) :
    vertexWtSum G wt (S.filter p) ≤ vertexWtSum G wt S := by
  have h := vertexWtSum_filter_add_not G wt p S
  omega

private theorem vertexWtSum_dedup_le_append (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (S₁ S₂ : List (Fin G.numV)) :
    vertexWtSum G wt (dedupLits (S₁ ++ S₂)) ≤
      vertexWtSum G wt S₁ + vertexWtSum G wt S₂ := by
  rw [← vertexWtSum_append]
  exact vertexWtSum_le_of_subset G wt (dedupLits (S₁ ++ S₂)) (S₁ ++ S₂)
    (nodup_dedupLits _) (fun _ hv => mem_dedupLits.mp hv)

private theorem parityClausesAux_nodup_vars {n : Nat} (vs : List (Fin n)) (target : Bool)
    (hnd : vs.Nodup) :
    ∀ c ∈ parityClausesAux vs target, c.Nodup ∧ (c.map Lit.var) = vs := by
  induction vs generalizing target with
  | nil =>
      intro c hc
      cases target with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux, ite_true] at hc
          rcases List.mem_singleton.mp hc with rfl
          exact ⟨List.nodup_nil, rfl⟩
  | cons v vs ih =>
      intro c hc
      have hnd_c := List.nodup_cons.mp hnd
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · obtain ⟨hnd0, hmap0⟩ := ih (!target) hnd_c.2 c₀ hc₀
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd0⟩, by simp [hmap0]⟩
        have hv_in : v ∈ c₀.map Lit.var := List.mem_map.mpr ⟨⟨v, false⟩, hmem, rfl⟩
        rw [hmap0] at hv_in
        exact hnd_c.1 hv_in
      · obtain ⟨hnd0, hmap0⟩ := ih target hnd_c.2 c₀ hc₀
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd0⟩, by simp [hmap0]⟩
        have hv_in : v ∈ c₀.map Lit.var := List.mem_map.mpr ⟨⟨v, true⟩, hmem, rfl⟩
        rw [hmap0] at hv_in
        exact hnd_c.1 hv_in

private theorem dedupLits_length_eq_of_nodup {α : Type} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) : (dedupLits l).length = l.length := by
  have h1 : (dedupLits l).length ≤ l.length :=
    ar_nodup_len_le (dedupLits l) l (nodup_dedupLits l) (fun _ h => mem_dedupLits.mp h)
  have h2 : l.length ≤ (dedupLits l).length :=
    ar_nodup_len_le l (dedupLits l) hnd (fun _ h => mem_dedupLits.mpr h)
  omega

private theorem parityClausesAux_clauseWidth {n : Nat} (vs : List (Fin n)) (target : Bool)
    (hnd : vs.Nodup) {c : Clause n} (hc : c ∈ parityClausesAux vs target) :
    clauseWidth c = vs.length := by
  obtain ⟨hc_nd, hmap⟩ := parityClausesAux_nodup_vars vs target hnd c hc
  dsimp only [clauseWidth]
  rw [dedupLits_length_eq_of_nodup c hc_nd, ← hmap, List.length_map]

private theorem dagStepsValid_of_axioms_subset {n : Nat} {F₁ F₂ : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F₁ prev steps = true →
      (∀ s ∈ steps, ∀ c, s = .axiomClause c → c ∈ F₂) →
      dagStepsValid F₂ prev steps = true
  | [], _, _, _ => rfl
  | s :: ss, prev, hv, hax => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
      have hs2 : s.isValid F₂ prev = true := by
        cases s with
        | axiomClause c =>
            exact decide_eq_true (hax (.axiomClause c) List.mem_cons_self c rfl)
        | weaken idx c => exact hv.1
        | resolve v iL iR c => exact hv.1
      exact ⟨hs2, dagStepsValid_of_axioms_subset ss (prev ++ [s.clause]) hv.2
        (fun s' hs' => hax s' (List.mem_cons_of_mem _ hs'))⟩

/-- On any connected `TseitinGraph G` with odd total charge, every `DAGResProof` of
`tseitinCNF G charge` uses at least one parity axiom clause of every vertex `v`. -/
theorem dagResProof_uses_vertex_axiom (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (_hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) (v : Fin G.numV) :
    ∃ c ∈ parityClausesAux (incEdges G v) (charge v), .axiomClause c ∈ π.steps := by
  by_contra hnone
  let S : List (Fin G.numV) := (List.finRange G.numV).filter fun u => decide (u ≠ v)
  let F_minus : CNF G.numE := S.flatMap fun u => parityClausesAux (incEdges G u) (charge u)
  have hv_nin : v ∉ S := by simp [S]
  have hax : ∀ s ∈ π.steps, ∀ c, s = .axiomClause c → c ∈ F_minus := by
    intro s hs c hsc
    subst hsc
    have hc_in : c ∈ tseitinCNF G charge := by
      clear hnone S F_minus hv_nin
      suffices h : ∀ (ss : List (DAGResStep G.numE)) (prev : List (Clause G.numE)),
          dagStepsValid (tseitinCNF G charge) prev ss = true →
          .axiomClause c ∈ ss → c ∈ tseitinCNF G charge from
        h π.steps [] π.valid hs
      intro ss
      induction ss with
      | nil => intro _ _ hm; cases hm
      | cons st sts ih =>
          intro prev hv hm
          simp only [dagStepsValid, Bool.and_eq_true] at hv
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact of_decide_eq_true hv.1
          · exact ih (prev ++ [st.clause]) hv.2 hrest
    rw [tseitinCNF, List.mem_flatMap] at hc_in
    obtain ⟨u, _, hcu⟩ := hc_in
    have huv : u ≠ v := by
      intro heq
      subst heq
      exact hnone ⟨c, hcu, hs⟩
    exact List.mem_flatMap.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true huv⟩, hcu⟩
  have hval_minus : dagStepsValid F_minus [] π.steps = true :=
    dagStepsValid_of_axioms_subset π.steps [] π.valid hax
  obtain ⟨a, ha_sat⟩ := connected_subcharge_sat G charge hconn S ⟨v, hv_nin⟩
  have hF_sat : F_minus.eval a = true := by
    simp only [F_minus, CNF.eval, List.all_eq_true, List.mem_flatMap]
    intro c ⟨u, hu, hcu⟩
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at ha_sat
    have hev : (parityClausesAux (incEdges G u) (charge u)).eval a = true := by
      rw [parityClausesAux_eval]
      have hpa : parityAt G u a = charge u := ha_sat u hu
      change (parityAt G u a == charge u) = true
      rw [hpa]; simp
    exact (List.all_eq_true.mp hev) c hcu
  have hlast := dagStepsValid_sound_eval a hF_sat (fun _ h => by cases h) hval_minus
    (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
  rw [π.last_nil] at hlast
  cases hlast

/-- On any connected `TseitinGraph G` with odd total charge, every vertex degree is bounded by
`π.width` (`(incEdges G v).length ≤ π.width` and `(cutEdges G [v]).length ≤ π.width`). -/
theorem tseitin_maxDeg_le_width (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) :
    TseitinHasMaxDeg G π.width ∧ ∀ v : Fin G.numV, (cutEdges G [v]).length ≤ π.width := by
  have hdeg : TseitinHasMaxDeg G π.width := fun v => by
    obtain ⟨c, hcv, hstep⟩ := dagResProof_uses_vertex_axiom G charge hconn hodd π v
    have hcw : clauseWidth c = (incEdges G v).length :=
      parityClausesAux_clauseWidth (incEdges G v) (charge v) (incEdges_nodup G v) hcv
    rw [← hcw]
    exact clauseWidth_le_dagStepsWidth hstep
  exact ⟨hdeg, fun v => by rw [cutEdges_singleton_length]; exact hdeg v⟩

private def impliesSubBoolWt (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (wm : List Bool) : Bool :=
  (allWords G.numE).all fun wa =>
    !(satSubset G charge (maskVerts G.numV wm) (wordAssign wa)) || C.eval (wordAssign wa)

private theorem impliesSubBoolWt_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (wm : List Bool) :
    impliesSubBoolWt G charge C wm = true ↔ ImpliesSub G charge C (maskVerts G.numV wm) := by
  simp only [impliesSubBoolWt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h a hsat
    have hwa : assignToWord a ∈ allWords G.numE :=
      (ar_mem_allWords _).mpr (ar_assignToWord_len a)
    have hspec := h (assignToWord a) hwa
    have hweq : wordAssign (assignToWord a) = a := funext (ar_wordAssign_assignToWord a)
    rw [hweq] at hspec
    rcases hspec with hfalse | htrue
    · rw [hsat] at hfalse; cases hfalse
    · exact htrue
  · intro h wa _
    cases hs : satSubset G charge (maskVerts G.numV wm) (wordAssign wa)
    · exact Or.inl rfl
    · exact Or.inr (h (wordAssign wa) hs)

private def impliesSubOfWtBool (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (C : Clause G.numE) (wBound : Nat) : Bool :=
  (allWords G.numV).any fun wm =>
    decide (vertexWtSum G wt (maskVerts G.numV wm) ≤ wBound) && impliesSubBoolWt G charge C wm

private theorem maskVerts_nodup_wt (m : Nat) (w : List Bool) : (maskVerts m w).Nodup :=
  (List.nodup_finRange m).filter _

private theorem impliesSubOfWtBool_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (C : Clause G.numE) (wBound : Nat) :
    impliesSubOfWtBool G charge wt C wBound = true ↔
      ∃ S : List (Fin G.numV), S.Nodup ∧ vertexWtSum G wt S ≤ wBound ∧ ImpliesSub G charge C S := by
  simp only [impliesSubOfWtBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨wm, _, hlen, himp⟩
    rw [impliesSubBoolWt_iff] at himp
    exact ⟨maskVerts G.numV wm, maskVerts_nodup_wt G.numV wm, hlen, himp⟩
  · rintro ⟨S, hnd, hwt, himp⟩
    let wm : List Bool := (List.finRange G.numV).map fun v => memBool v S
    have hwm_len : wm.length = G.numV := by
      dsimp only [wm]; rw [List.length_map, List.length_finRange]
    have hmem_iff : ∀ v : Fin G.numV, v ∈ maskVerts G.numV wm ↔ v ∈ S := fun v => by
      dsimp only [maskVerts, wm]
      rw [List.mem_filter]
      have hv : v.val < ((List.finRange G.numV).map fun x => memBool x S).length := by
        rw [List.length_map, List.length_finRange]; exact v.isLt
      rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
      exact ⟨fun h => ar_memBool_true.mp h.2, fun h => ⟨List.mem_finRange v, ar_memBool_true.mpr h⟩⟩
    have hmv_wt : vertexWtSum G wt (maskVerts G.numV wm) ≤ vertexWtSum G wt S :=
      vertexWtSum_le_of_subset G wt _ _ (maskVerts_nodup_wt G.numV wm) fun v hv => (hmem_iff v).mp hv
    refine ⟨wm, (ar_mem_allWords wm).mpr hwm_len, Nat.le_trans hmv_wt hwt, ?_⟩
    rw [impliesSubBoolWt_iff]
    intro a hsat
    apply himp a
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat ⊢
    intro v hv
    exact hsat v ((hmem_iff v).mpr hv)

private def impliesSubWtLenBool (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (C : Clause G.numE) (wBound lenBound : Nat) : Bool :=
  (allWords G.numV).any fun wm =>
    decide (vertexWtSum G wt (maskVerts G.numV wm) ≤ wBound) &&
    decide ((maskVerts G.numV wm).length ≤ lenBound) &&
    impliesSubBoolWt G charge C wm

private theorem impliesSubWtLenBool_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (C : Clause G.numE) (wBound lenBound : Nat) :
    impliesSubWtLenBool G charge wt C wBound lenBound = true ↔
      ∃ S : List (Fin G.numV),
        S.Nodup ∧ vertexWtSum G wt S ≤ wBound ∧ S.length ≤ lenBound ∧ ImpliesSub G charge C S := by
  simp only [impliesSubWtLenBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨wm, _, ⟨hwt, hlen⟩, himp⟩
    rw [impliesSubBoolWt_iff] at himp
    exact ⟨maskVerts G.numV wm, maskVerts_nodup_wt G.numV wm, hwt, hlen, himp⟩
  · rintro ⟨S, hnd, hwt, hlen, himp⟩
    let wm : List Bool := (List.finRange G.numV).map fun v => memBool v S
    have hwm_len : wm.length = G.numV := by
      dsimp only [wm]; rw [List.length_map, List.length_finRange]
    have hmem_iff : ∀ v : Fin G.numV, v ∈ maskVerts G.numV wm ↔ v ∈ S := fun v => by
      dsimp only [maskVerts, wm]
      rw [List.mem_filter]
      have hv : v.val < ((List.finRange G.numV).map fun x => memBool x S).length := by
        rw [List.length_map, List.length_finRange]; exact v.isLt
      rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
      exact ⟨fun h => ar_memBool_true.mp h.2, fun h => ⟨List.mem_finRange v, ar_memBool_true.mpr h⟩⟩
    have hmv_wt : vertexWtSum G wt (maskVerts G.numV wm) ≤ vertexWtSum G wt S :=
      vertexWtSum_le_of_subset G wt _ _ (maskVerts_nodup_wt G.numV wm) fun v hv => (hmem_iff v).mp hv
    have hmv_len : (maskVerts G.numV wm).length ≤ S.length :=
      ar_nodup_len_le _ _ (maskVerts_nodup_wt G.numV wm) fun v hv => (hmem_iff v).mp hv
    refine ⟨wm, (ar_mem_allWords wm).mpr hwm_len,
      ⟨Nat.le_trans hmv_wt hwt, Nat.le_trans hmv_len hlen⟩, ?_⟩
    rw [impliesSubBoolWt_iff]
    intro a hsat
    apply himp a
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat ⊢
    intro v hv
    exact hsat v ((hmem_iff v).mpr hv)

/-- Constructive weighted BSW charge complexity `muWt G charge wt C`: minimum total vertex weight
`vertexWtSum G wt S` among duplicate-free vertex subsets `S` satisfying `ImpliesSub G charge C S`. -/
def muWt (G : TseitinGraph) (charge : Fin G.numV → Bool) (wt : Fin G.numV → Nat)
    (C : Clause G.numE) : Nat :=
  let totalWt := vertexWtSum G wt (List.finRange G.numV)
  ((List.range (totalWt + 1)).find? (impliesSubOfWtBool G charge wt C)).getD totalWt

private theorem impliesSub_all_wt (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    ImpliesSub G charge C (List.finRange G.numV) := by
  intro a hsat
  exfalso
  simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat
  have hall : ∀ v : Fin G.numV, parityAt G v a = charge v := fun v => hsat v (List.mem_finRange v)
  have hxor : totalCharge G charge =
      xorList (fun v => parityAt G v a) (List.finRange G.numV) := by
    dsimp only [totalCharge]; congr 1; funext v; exact (hall v).symm
  rw [xor_parityAt_all_false, hodd] at hxor
  cases hxor

private theorem ar_list_find?_concat {α : Type} (xs : List α) (y : α) (p : α → Bool) :
    (xs ++ [y]).find? p =
      match xs.find? p with
      | some a => some a
      | none => if p y then some y else none := by
  induction xs with
  | nil => simp only [List.nil_append, List.find?]; cases p y <;> rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.find?]
      cases p x
      · exact ih
      · rfl

private theorem ar_list_find?_range_min (n : Nat) (p : Nat → Bool) {k : Nat}
    (hf : (List.range n).find? p = some k) :
    k < n ∧ p k = true ∧ ∀ j < k, p j = false := by
  induction n with
  | zero => cases hf
  | succ n ih =>
      rw [List.range_succ, ar_list_find?_concat] at hf
      cases hprev : (List.range n).find? p with
      | some k₀ =>
          rw [hprev] at hf; cases hf
          obtain ⟨hlt, hpk, hmin⟩ := ih hprev
          exact ⟨Nat.lt_succ_of_lt hlt, hpk, hmin⟩
      | none =>
          rw [hprev] at hf
          cases hpn : p n
          · rw [hpn] at hf; cases hf
          · simp only [hpn, ↓reduceIte, Option.some.injEq] at hf
            subst hf
            refine ⟨Nat.lt_succ_self _, hpn, fun j hjn => ?_⟩
            exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hprev j (List.mem_range.mpr hjn))

private theorem muWt_spec (G : TseitinGraph) (charge : Fin G.numV → Bool) (wt : Fin G.numV → Nat)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    (∃ S : List (Fin G.numV), S.Nodup ∧ vertexWtSum G wt S = muWt G charge wt C ∧
      ImpliesSub G charge C S) ∧
    (∀ S : List (Fin G.numV), S.Nodup → ImpliesSub G charge C S →
      muWt G charge wt C ≤ vertexWtSum G wt S) := by
  let totalWt := vertexWtSum G wt (List.finRange G.numV)
  have hex : ∃ k ∈ List.range (totalWt + 1), impliesSubOfWtBool G charge wt C k = true := by
    refine ⟨totalWt, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [impliesSubOfWtBool_iff]
    exact ⟨List.finRange G.numV, List.nodup_finRange _, Nat.le_refl _, impliesSub_all_wt G charge hodd C⟩
  have hfind : ∃ k, (List.range (totalWt + 1)).find? (impliesSubOfWtBool G charge wt C) = some k := by
    cases hf : (List.range (totalWt + 1)).find? (impliesSubOfWtBool G charge wt C) with
    | none =>
        obtain ⟨k, hk_mem, hk_t⟩ := hex
        exact False.elim (List.find?_eq_none.mp hf k hk_mem hk_t)
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hfind
  obtain ⟨_, hk_true, hk_min⟩ := ar_list_find?_range_min (totalWt + 1) (impliesSubOfWtBool G charge wt C) hk
  have hk_eq : muWt G charge wt C = k := by dsimp only [muWt]; rw [hk]; rfl
  rw [hk_eq]
  obtain ⟨S, hS_nd, hS_wt, hS_imp⟩ := (impliesSubOfWtBool_iff G charge wt C k).mp hk_true
  have hmin : ∀ S' : List (Fin G.numV), S'.Nodup → ImpliesSub G charge C S' →
      k ≤ vertexWtSum G wt S' := by
    intro S' hS'_nd hS'_imp
    rcases Nat.lt_or_ge (vertexWtSum G wt S') k with hlt' | hle
    · exfalso
      have hf := hk_min (vertexWtSum G wt S') hlt'
      have ht := (impliesSubOfWtBool_iff G charge wt C (vertexWtSum G wt S')).mpr
        ⟨S', hS'_nd, Nat.le_refl _, hS'_imp⟩
      rw [hf] at ht; cases ht
    · exact hle
  refine ⟨⟨S, hS_nd, ?_, hS_imp⟩, hmin⟩
  have hle := hmin S hS_nd hS_imp
  omega

private theorem muWt_le_of_impliesSub (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hodd : totalCharge G charge = true) (C : Clause G.numE)
    (S : List (Fin G.numV)) (hnd : S.Nodup) (himp : ImpliesSub G charge C S) :
    muWt G charge wt C ≤ vertexWtSum G wt S :=
  (muWt_spec G charge wt hodd C).2 S hnd himp

private theorem muWt_axiom_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hodd : totalCharge G charge = true) (T : Nat)
    (hwt_le : ∀ v : Fin G.numV, wt v ≤ T) {c : Clause G.numE} (hc : c ∈ tseitinCNF G charge) :
    muWt G charge wt c ≤ T := by
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  have himp : ImpliesSub G charge c [v] := by
    intro a hsat
    simp only [satSubset, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hsat
    have hev : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      rw [parityClausesAux_eval]
      change (parityAt G v a == charge v) = true
      rw [hsat]; simp
    exact (List.all_eq_true.mp hev) c hcv
  have hle := muWt_le_of_impliesSub G charge wt hodd c [v] (List.nodup_singleton v) himp
  exact Nat.le_trans hle (hwt_le v)

private theorem muWt_nil (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hconn : IsConnected G) (hodd : totalCharge G charge = true) :
    muWt G charge wt [] = vertexWtSum G wt (List.finRange G.numV) := by
  obtain ⟨S, hnd, hwt, himp⟩ := (muWt_spec G charge wt hodd []).1
  have hsub : ∀ v ∈ List.finRange G.numV, v ∈ S := fun v _ => by
    by_contra hnin
    obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn S ⟨v, hnin⟩
    have hf := himp a ha
    cases hf
  have hge : vertexWtSum G wt (List.finRange G.numV) ≤ vertexWtSum G wt S :=
    vertexWtSum_le_of_subset G wt (List.finRange G.numV) S (List.nodup_finRange G.numV) hsub
  have hle : vertexWtSum G wt S ≤ vertexWtSum G wt (List.finRange G.numV) :=
    vertexWtSum_le_of_subset G wt S (List.finRange G.numV) hnd (fun v _ => List.mem_finRange v)
  omega

private theorem muWt_weaken (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hodd : totalCharge G charge = true) {c₁ c₂ : Clause G.numE}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂) :
    muWt G charge wt c₂ ≤ muWt G charge wt c₁ := by
  obtain ⟨S, hnd, hwt, himp⟩ := (muWt_spec G charge wt hodd c₁).1
  have himp2 : ImpliesSub G charge c₂ S := fun a hsat => by
    obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₁ a).mp (himp a hsat)
    exact (Clause.eval_eq_true_iff c₂ a).mpr ⟨lt, hsub lt hlt, hev⟩
  rw [← hwt]
  exact muWt_le_of_impliesSub G charge wt hodd c₂ S hnd himp2

private theorem muWt_resolve (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hodd : totalCharge G charge = true) {cL cR c' : Clause G.numE}
    (hsem : ∀ a : Assignment G.numE, cL.eval a = true → cR.eval a = true → c'.eval a = true) :
    muWt G charge wt c' ≤ muWt G charge wt cL + muWt G charge wt cR := by
  obtain ⟨S₁, hnd₁, hwt₁, himp₁⟩ := (muWt_spec G charge wt hodd cL).1
  obtain ⟨S₂, hnd₂, hwt₂, himp₂⟩ := (muWt_spec G charge wt hodd cR).1
  let S := dedupLits (S₁ ++ S₂)
  have hnd : S.Nodup := nodup_dedupLits (S₁ ++ S₂)
  have himp : ImpliesSub G charge c' S := by
    intro a hsat
    simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat
    have hsat1 : satSubset G charge S₁ a = true :=
      List.all_eq_true.mpr fun v hv => decide_eq_true (hsat v (mem_dedupLits.mpr (List.mem_append_left _ hv)))
    have hsat2 : satSubset G charge S₂ a = true :=
      List.all_eq_true.mpr fun v hv => decide_eq_true (hsat v (mem_dedupLits.mpr (List.mem_append_right _ hv)))
    exact hsem a (himp₁ a hsat1) (himp₂ a hsat2)
  rw [← hwt₁, ← hwt₂]
  exact Nat.le_trans (muWt_le_of_impliesSub G charge wt hodd c' S hnd himp)
    (vertexWtSum_dedup_le_append G wt S₁ S₂)

private theorem ar_neg_all_eq_false {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = false ↔ ∃ x ∈ xs, p x = false := by
  induction xs with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => (by cases hx)⟩
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_false_iff, List.mem_cons]
      constructor
      · intro h
        rcases h with hx | hxs
        · exact ⟨x, Or.inl rfl, hx⟩
        · obtain ⟨y, hy, hpy⟩ := ih.mp hxs
          exact ⟨y, Or.inr hy, hpy⟩
      · rintro ⟨y, rfl | hy, hpy⟩
        · exact Or.inl hpy
        · exact Or.inr (ih.mpr ⟨y, hy, hpy⟩)

private theorem ar_clause_eval_flipEdge_diff {n : Nat} (C : Clause n) (a : Assignment n) (e : Fin n)
    (h0 : C.eval a = false) (h1 : C.eval (flipEdge a e) = true) :
    ∃ lt ∈ C, lt.var = e := by
  induction C with
  | nil => cases h1
  | cons lt lts ih =>
      simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at h0
      simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at h1
      rcases h1 with hlt | hlts
      · refine ⟨lt, List.mem_cons_self, ?_⟩
        by_cases heq : lt.var = e
        · exact heq
        · exfalso
          have hev : Lit.eval lt (flipEdge a e) = Lit.eval lt a := by
            dsimp only [Lit.eval, flipEdge]
            simp [heq]
          rw [hev, h0.1] at hlt
          cases hlt
      · obtain ⟨x, hx, hvar⟩ := ih h0.2 hlts
        exact ⟨x, List.mem_cons_of_mem _ hx, hvar⟩

private theorem inclusion_minimal_boundary_width (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (S : List (Fin G.numV)) (_hnd : S.Nodup)
    (himp : ImpliesSub G charge C S)
    (hmin : ∀ u ∈ S, ¬ ImpliesSub G charge C (S.filter fun v => decide (v ≠ u))) :
    (cutEdges G S).length ≤ clauseWidth C := by
  have htouch : ∀ e ∈ cutEdges G S, e ∈ (dedupLits C).map Lit.var := by
    intro e he
    have he_cut := (cutEdges_mem_iff G S e).mp he
    obtain ⟨u, w, hu_S, hw_nS, hep⟩ :
        ∃ u w : Fin G.numV, u ∈ S ∧ w ∉ S ∧
          (G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) := by
      rcases he_cut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(G.endpoints e).1, (G.endpoints e).2, h1, h2, Or.inl (Prod.eta _).symm⟩
      · exact ⟨(G.endpoints e).2, (G.endpoints e).1, h2, h1, Or.inr (Prod.eta _).symm⟩
    let S' := S.filter fun v => decide (v ≠ u)
    have hnot : ¬ ImpliesSub G charge C S' := hmin u hu_S
    have hex_a : ∃ a : Assignment G.numE, satSubset G charge S' a = true ∧ C.eval a = false := by
      let wm' : List Bool := (List.finRange G.numV).map fun v => memBool v S'
      have hmem_wm' : ∀ v : Fin G.numV, v ∈ maskVerts G.numV wm' ↔ v ∈ S' := fun v => by
        dsimp only [maskVerts, wm']
        rw [List.mem_filter]
        have hv : v.val < ((List.finRange G.numV).map fun x => memBool x S').length := by
          rw [List.length_map, List.length_finRange]; exact v.isLt
        rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
        exact ⟨fun h => ar_memBool_true.mp h.2, fun h => ⟨List.mem_finRange v, ar_memBool_true.mpr h⟩⟩
      have himpb_f : impliesSubBoolWt G charge C wm' = false := by
        cases hb : impliesSubBoolWt G charge C wm' with
        | false => rfl
        | true =>
            exfalso
            apply hnot
            have h1 := (impliesSubBoolWt_iff G charge C wm').mp hb
            intro a hsat
            apply h1 a
            simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsat ⊢
            intro v hv; exact hsat v ((hmem_wm' v).mp hv)
      dsimp only [impliesSubBoolWt] at himpb_f
      obtain ⟨wa, _, hbad⟩ := (ar_neg_all_eq_false _ _).mp himpb_f
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
      refine ⟨wordAssign wa, ?_, hbad.2⟩
      simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hbad ⊢
      intro v hv; exact hbad.1 v ((hmem_wm' v).mpr hv)
    obtain ⟨a, hsatS', hCa0⟩ := hex_a
    have hu_bad : parityAt G u a ≠ charge u := by
      intro heq
      have hsatS : satSubset G charge S a = true := by
        simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsatS' ⊢
        intro v hv
        by_cases hvu : v = u
        · subst hvu; exact heq
        · exact hsatS' v (List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩)
      have := himp a hsatS
      rw [hCa0] at this; cases this
    let a' := flipEdge a e
    have hsatS_a' : satSubset G charge S a' = true := by
      simp only [satSubset, List.all_eq_true, decide_eq_true_eq] at hsatS' ⊢
      intro v hv
      rw [parityAt_flipEdge]
      have hpar : xor (decide ((G.endpoints e).1 = v)) (decide ((G.endpoints e).2 = v)) =
          decide (v = u) := by
        have hvw : v ≠ w := fun h => hw_nS (h ▸ hv)
        have hwu : w ≠ u := fun h => hw_nS (h ▸ hu_S)
        rcases hep with h | h <;> rw [h] <;> dsimp only <;> by_cases hvu : v = u
        · subst hvu
          simp only [decide_true, decide_eq_false hwu, decide_eq_false (Ne.symm hwu), Bool.xor_false]
        · simp only [decide_eq_false hvu, decide_eq_false (Ne.symm hvu),
            decide_eq_false hvw, decide_eq_false (Ne.symm hvw), Bool.xor_false]
        · subst hvu
          simp only [decide_true, decide_eq_false hwu, decide_eq_false (Ne.symm hwu), Bool.false_xor]
        · simp only [decide_eq_false hvu, decide_eq_false (Ne.symm hvu),
            decide_eq_false hvw, decide_eq_false (Ne.symm hvw), Bool.xor_false]
      rw [hpar]
      by_cases hvu : v = u
      · subst hvu
        rw [decide_eq_true rfl, Bool.true_xor]
        cases hp : parityAt G v a <;> cases hc : charge v
        · exact False.elim (hu_bad (hp.trans hc.symm))
        · rfl
        · rfl
        · exact False.elim (hu_bad (hp.trans hc.symm))
      · rw [decide_eq_false hvu, Bool.false_xor]
        exact hsatS' v (List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩)
    have hCa'1 : C.eval a' = true := himp a' hsatS_a'
    obtain ⟨lt, hlt_C, hlt_var⟩ := ar_clause_eval_flipEdge_diff C a e hCa0 hCa'1
    exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt_C, hlt_var⟩
  exact Nat.le_trans (ar_nodup_len_le _ _ (cutEdges_nodup G S) htouch)
    (Nat.le_of_eq (List.length_map _))

private theorem muWt_optimal_subset (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (wt : Fin G.numV → Nat) (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    ∃ S : List (Fin G.numV),
      S.Nodup ∧
      vertexWtSum G wt S = muWt G charge wt C ∧
      ImpliesSub G charge C S ∧
      (cutEdges G S).length ≤ clauseWidth C := by
  let wBound := muWt G charge wt C
  obtain ⟨S₀, hS₀_nd, hS₀_wt, hS₀_imp⟩ := (muWt_spec G charge wt hodd C).1
  have hS₀_len : S₀.length ≤ G.numV := by
    have := ar_nodup_len_le S₀ (List.finRange G.numV) hS₀_nd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at this
  have hex : ∃ k ∈ List.range (G.numV + 1), impliesSubWtLenBool G charge wt C wBound k = true := by
    refine ⟨G.numV, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [impliesSubWtLenBool_iff]
    exact ⟨S₀, hS₀_nd, Nat.le_of_eq hS₀_wt, hS₀_len, hS₀_imp⟩
  have hfind : ∃ k, (List.range (G.numV + 1)).find?
      (impliesSubWtLenBool G charge wt C wBound) = some k := by
    cases hf : (List.range (G.numV + 1)).find? (impliesSubWtLenBool G charge wt C wBound) with
    | none =>
        obtain ⟨k, hk_m, hk_t⟩ := hex
        exact False.elim (List.find?_eq_none.mp hf k hk_m hk_t)
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hfind
  obtain ⟨_, hk_true, hk_min⟩ :=
    ar_list_find?_range_min (G.numV + 1) (impliesSubWtLenBool G charge wt C wBound) hk
  obtain ⟨S, hS_nd, hS_wt, hS_len, hS_imp⟩ :=
    (impliesSubWtLenBool_iff G charge wt C wBound k).mp hk_true
  have hwt_ge : wBound ≤ vertexWtSum G wt S := muWt_le_of_impliesSub G charge wt hodd C S hS_nd hS_imp
  have hS_eq_wt : vertexWtSum G wt S = wBound := by omega
  have hS_eq_len : S.length = k := by
    rcases Nat.lt_or_ge S.length k with hlt | hge
    · exfalso
      have hf := hk_min S.length hlt
      have ht := (impliesSubWtLenBool_iff G charge wt C wBound S.length).mpr
        ⟨S, hS_nd, hS_wt, Nat.le_refl _, hS_imp⟩
      rw [hf] at ht; cases ht
    · omega
  have hmin : ∀ u ∈ S, ¬ ImpliesSub G charge C (S.filter fun v => decide (v ≠ u)) := by
    intro u hu himp'
    let S' := S.filter fun v => decide (v ≠ u)
    have hS'_nd : S'.Nodup := hS_nd.filter _
    have hS'_wt : vertexWtSum G wt S' ≤ wBound :=
      Nat.le_trans (vertexWtSum_filter_le G wt _ S) hS_wt
    have hS'_len : S'.length < k := by
      have hlt1 := ar_length_filter_ne_lt S hu
      change S'.length + 1 ≤ S.length at hlt1
      omega
    have hf := hk_min S'.length hS'_len
    have ht := (impliesSubWtLenBool_iff G charge wt C wBound S'.length).mpr
      ⟨S', hS'_nd, hS'_wt, Nat.le_refl _, himp'⟩
    rw [hf] at ht; cases ht
  exact ⟨S, hS_nd, hS_eq_wt, hS_imp,
    inclusion_minimal_boundary_width G charge C S hS_nd hS_imp hmin⟩

/-- **Weighted Tseitin Separator Oracle:**
Given any connected `G` with odd `totalCharge`, any `DAGResProof π` of `tseitinCNF G charge`, and
any nonnegative vertex-weight assignment `wt` whose total weight `Wt ≥ 3` satisfies
`∀ v, wt v ≤ Wt / 3`, there exists a duplicate-free vertex subset `S` of weight in
`(Wt / 3, 2 * (Wt / 3)]` and boundary edge cut `(cutEdges G S).length ≤ π.width`. -/
theorem tseitin_weighted_separator (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) (wt : Fin G.numV → Nat)
    (hWt3 : 3 ≤ vertexWtSum G wt (List.finRange G.numV))
    (hwt_le : ∀ v : Fin G.numV, wt v ≤ vertexWtSum G wt (List.finRange G.numV) / 3) :
    ∃ S : List (Fin G.numV),
      S.Nodup ∧
      vertexWtSum G wt (List.finRange G.numV) / 3 < vertexWtSum G wt S ∧
      vertexWtSum G wt S ≤ 2 * (vertexWtSum G wt (List.finRange G.numV) / 3) ∧
      (cutEdges G S).length ≤ π.width := by
  let Wt := vertexWtSum G wt (List.finRange G.numV)
  let T := Wt / 3
  have hT_pos : 1 ≤ T := by dsimp only [T]; omega
  have h2T_lt : 2 * T < Wt := by dsimp only [T]; omega
  have hex_mid : ∀ (ss : List (DAGResStep G.numE)) (prev : List (Clause G.numE)),
      dagStepsValid (tseitinCNF G charge) prev ss = true →
      (∀ c ∈ prev, muWt G charge wt c ≤ T) →
      ∀ (hne : ss ≠ []),
      (ss.getLast hne).clause = [] →
      ∃ s ∈ ss, T < muWt G charge wt s.clause ∧ muWt G charge wt s.clause ≤ 2 * T := by
    intro ss
    induction ss with
    | nil => intro _ _ _ hne _; exact False.elim (hne rfl)
    | cons s ss ih =>
        intro prev hval hprev hne hlast
        by_cases hgt : T < muWt G charge wt s.clause
        · cases s with
          | axiomClause c =>
              exfalso
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid, decide_eq_true_eq] at hval
              have hmu := muWt_axiom_le G charge wt hodd T hwt_le hval.1
              dsimp only [DAGResStep.clause] at hgt
              omega
          | weaken idx c' =>
              exfalso
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid] at hval
              rcases hget : prev[idx]? with _ | c₀
              · have hv := hval.1; rw [hget] at hv; cases hv
              · have hc₀ : c₀ ∈ prev := List.mem_of_getElem? hget
                have hv := hval.1; rw [hget] at hv
                have hsub : ∀ lt ∈ c₀, lt ∈ c' := by
                  simp only [List.all_eq_true, decide_eq_true_eq] at hv; exact hv
                have hmu := Nat.le_trans (muWt_weaken G charge wt hodd hsub) (hprev c₀ hc₀)
                dsimp only [DAGResStep.clause] at hgt
                omega
          | resolve v iL iR c' =>
              simp only [dagStepsValid, Bool.and_eq_true, DAGResStep.isValid] at hval
              rcases hL : prev[iL]? with _ | cL
              · have hv := hval.1; rw [hL] at hv; cases hv
              · rcases hR : prev[iR]? with _ | cR
                · have hv := hval.1; rw [hL, hR] at hv; cases hv
                · have hcL : cL ∈ prev := List.mem_of_getElem? hL
                  have hcR : cR ∈ prev := List.mem_of_getElem? hR
                  have hv := hval.1; rw [hL, hR] at hv
                  have hsem : ∀ a : Assignment G.numE,
                      cL.eval a = true → cR.eval a = true → c'.eval a = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv
                    intro a haL haR
                    cases hav : a v with
                    | false =>
                        obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cL a).mp haL
                        rcases hv.1.2 lt hmem with heq | hinc
                        · simp only [heq, Lit.eval, hav] at hev; cases hev
                        · exact (Clause.eval_eq_true_iff c' a).mpr ⟨lt, hinc, hev⟩
                    | true =>
                        obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cR a).mp haR
                        rcases hv.2 lt hmem with heq | hinc
                        · simp only [heq, Lit.eval, hav] at hev; cases hev
                        · exact (Clause.eval_eq_true_iff c' a).mpr ⟨lt, hinc, hev⟩
                  have hmu := Nat.le_trans (muWt_resolve G charge wt hodd hsem)
                    (Nat.add_le_add (hprev cL hcL) (hprev cR hcR))
                  exact ⟨.resolve v iL iR c', List.mem_cons_self, hgt, by
                    dsimp only [DAGResStep.clause] at hmu ⊢; omega⟩
        · have hle : muWt G charge wt s.clause ≤ T := Nat.le_of_not_lt hgt
          cases ss with
          | nil =>
              exfalso
              have hs_nil : s.clause = [] := hlast
              rw [hs_nil, muWt_nil G charge wt hconn hodd] at hle
              change Wt ≤ T at hle
              omega
          | cons s2 ss2 =>
              dsimp only [dagStepsValid] at hval
              rw [Bool.and_eq_true] at hval
              have hprev' : ∀ c ∈ prev ++ [s.clause], muWt G charge wt c ≤ T := fun c hc => by
                rcases List.mem_append.mp hc with h | h
                · exact hprev c h
                · rw [List.mem_singleton.mp h]; exact hle
              have hlast' : ((s2 :: ss2).getLast (List.cons_ne_nil _ _)).clause = [] :=
                List.getLast_cons (List.cons_ne_nil s2 ss2) ▸ hlast
              obtain ⟨s_star, hs_star, h1, h2⟩ := ih (prev ++ [s.clause]) hval.2 hprev'
                (List.cons_ne_nil _ _) hlast'
              exact ⟨s_star, List.mem_cons_of_mem _ hs_star, h1, h2⟩
  obtain ⟨s, hs_mem, h1, h2⟩ := hex_mid π.steps [] π.valid (fun _ h => by cases h)
    π.nonempty π.last_nil
  obtain ⟨S, hnd, hwt, _, hcut_w⟩ := muWt_optimal_subset G charge wt hodd s.clause
  exact ⟨S, hnd, by omega, by omega, Nat.le_trans hcut_w (clauseWidth_le_dagStepsWidth hs_mem)⟩

/-! ## Section 2: Constructive Carving Decomposition & Width Equivalence -/

private def bdyWt (G : TseitinGraph) (X : List (Fin G.numV)) : Fin G.numV → Nat :=
  let C_X := cutEdges G X
  fun v => if memBool v X then ((incEdges G v).filter (fun e => memBool e C_X)).length else 0

private theorem bdyWt_zero_of_not_mem (G : TseitinGraph) (X : List (Fin G.numV)) {v : Fin G.numV}
    (hv : v ∉ X) : bdyWt G X v = 0 := by
  dsimp only [bdyWt]
  rw [ar_memBool_false.mpr hv]
  rfl

private theorem bdyWt_le_deg (G : TseitinGraph) (X : List (Fin G.numV)) (v : Fin G.numV) :
    bdyWt G X v ≤ (incEdges G v).length := by
  dsimp only [bdyWt]
  split_ifs
  · exact List.length_filter_le _ _
  · exact Nat.zero_le _

private theorem vertexWtSum_zero_outside (G : TseitinGraph) (wt : Fin G.numV → Nat)
    (X : List (Fin G.numV)) (hzero : ∀ v, v ∉ X → wt v = 0) :
    ∀ (S : List (Fin G.numV)), S.Nodup →
      vertexWtSum G wt S = vertexWtSum G wt (S.filter fun v => memBool v X) := by
  intro S hnd
  induction S with
  | nil => rfl
  | cons v vs ih =>
      have hnd_vs := (List.nodup_cons.mp hnd).2
      rw [List.filter_cons]
      cases hm : memBool v X
      · have hnin := ar_memBool_false.mp hm
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [vertexWtSum_cons, hzero v hnin, Nat.zero_add, ih hnd_vs]
      · simp only [↓reduceIte]
        rw [vertexWtSum_cons, vertexWtSum_cons, ih hnd_vs]

private theorem vertexWtSum_perm_eq (G : TseitinGraph) (wt : Fin G.numV → Nat)
    {S₁ S₂ : List (Fin G.numV)} (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup)
    (heqv : ∀ v, v ∈ S₁ ↔ v ∈ S₂) :
    vertexWtSum G wt S₁ = vertexWtSum G wt S₂ := by
  have h1 : vertexWtSum G wt S₁ ≤ vertexWtSum G wt S₂ :=
    vertexWtSum_le_of_subset G wt S₁ S₂ hnd₁ fun v hv => (heqv v).mp hv
  have h2 : vertexWtSum G wt S₂ ≤ vertexWtSum G wt S₁ :=
    vertexWtSum_le_of_subset G wt S₂ S₁ hnd₂ fun v hv => (heqv v).mpr hv
  omega

private theorem map_length_sum_eq_flatMap_length {α β : Type} (xs : List α) (f : α → List β) :
    (xs.map (fun x => (f x).length)).sum = (xs.flatMap f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

private theorem bdyWt_sum_eq_cutEdges_length (G : TseitinGraph) (X : List (Fin G.numV))
    (hX_nd : X.Nodup) :
    vertexWtSum G (bdyWt G X) (List.finRange G.numV) = (cutEdges G X).length := by
  let C_X := cutEdges G X
  have hfin_eq : vertexWtSum G (bdyWt G X) (List.finRange G.numV) = vertexWtSum G (bdyWt G X) X := by
    rw [vertexWtSum_zero_outside G (bdyWt G X) X (fun v hv => bdyWt_zero_of_not_mem G X hv)
      _ (List.nodup_finRange G.numV)]
    apply vertexWtSum_perm_eq G (bdyWt G X) ((List.nodup_finRange G.numV).filter _) hX_nd
    intro v
    simp only [List.mem_filter, List.mem_finRange, true_and, ar_memBool_true]
  rw [hfin_eq]
  let f : Fin G.numV → List (Fin G.numV × Fin G.numE) := fun v =>
    ((incEdges G v).filter (fun e => memBool e C_X)).map (fun e => (v, e))
  let pairs : List (Fin G.numV × Fin G.numE) := X.flatMap f
  have hsum_len : vertexWtSum G (bdyWt G X) X = pairs.length := by
    rw [← map_length_sum_eq_flatMap_length X f]
    dsimp only [vertexWtSum]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [f, bdyWt, List.length_map, ar_memBool_true.mpr hv, ↓reduceIte]; rfl
  rw [hsum_len]
  have hpairs_nd : pairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · exact ((incEdges_nodup G v).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
    · refine hX_nd.pairwise_of_forall_ne fun u _ v _ huv => ?_
      intro p hp1 hp2
      obtain ⟨e1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨e2, _, h2⟩ := List.mem_map.mp hp2
      exact huv (Prod.mk.inj h2).1.symm
  have hle1 : pairs.length ≤ C_X.length := by
    have hmap_nd : (pairs.map Prod.snd).Nodup := by
      rw [List.nodup_map_iff_inj_on hpairs_nd]
      intro ⟨u1, e1⟩ hp1 ⟨u2, e2⟩ hp2 heq
      dsimp only at heq
      subst heq
      simp only [pairs, f, List.mem_flatMap, List.mem_map, List.mem_filter, ar_memBool_true] at hp1 hp2
      obtain ⟨u1', hu1X, e1', ⟨hinc1, heC1⟩, hpe1⟩ := hp1
      obtain ⟨u2', hu2X, e2', ⟨hinc2, heC2⟩, hpe2⟩ := hp2
      cases hpe1; cases hpe2
      have hu1_eq : u1 = u2 := by
        have h1 := (incEdges_mem_iff G u1 e1).mp hinc1
        have h2 := (incEdges_mem_iff G u2 e1).mp hinc2
        have hcut := (cutEdges_mem_iff G X e1).mp heC1
        rcases hcut with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hu1a : u1 = (G.endpoints e1).1 := by
            rcases h1 with h | h
            · exact h.symm
            · exact False.elim (hb (h ▸ hu1X))
          have hu2a : u2 = (G.endpoints e1).1 := by
            rcases h2 with h | h
            · exact h.symm
            · exact False.elim (hb (h ▸ hu2X))
          exact hu1a.trans hu2a.symm
        · have hu1b : u1 = (G.endpoints e1).2 := by
            rcases h1 with h | h
            · exact False.elim (ha (h ▸ hu1X))
            · exact h.symm
          have hu2b : u2 = (G.endpoints e1).2 := by
            rcases h2 with h | h
            · exact False.elim (ha (h ▸ hu2X))
            · exact h.symm
          exact hu1b.trans hu2b.symm
      subst hu1_eq; rfl
    have hsub : ∀ e ∈ pairs.map Prod.snd, e ∈ C_X := by
      intro e he
      obtain ⟨⟨u, e'⟩, hp, rfl⟩ := List.mem_map.mp he
      simp only [pairs, f, List.mem_flatMap, List.mem_map, List.mem_filter, ar_memBool_true] at hp
      obtain ⟨_, _, _, ⟨_, heC⟩, hpe⟩ := hp
      cases hpe; exact heC
    simpa [List.length_map] using ar_nodup_len_le (pairs.map Prod.snd) C_X hmap_nd hsub
  have hle2 : C_X.length ≤ pairs.length := by
    have hsub : ∀ e ∈ C_X, e ∈ pairs.map Prod.snd := by
      intro e he
      have hcut := (cutEdges_mem_iff G X e).mp he
      rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
      · refine List.mem_map.mpr ⟨((G.endpoints e).1, e), ?_, rfl⟩
        simp only [pairs, f, List.mem_flatMap, List.mem_map, List.mem_filter, ar_memBool_true]
        exact ⟨(G.endpoints e).1, h1, e, ⟨(incEdges_mem_iff G _ e).mpr (Or.inl rfl), he⟩, rfl⟩
      · refine List.mem_map.mpr ⟨((G.endpoints e).2, e), ?_, rfl⟩
        simp only [pairs, f, List.mem_flatMap, List.mem_map, List.mem_filter, ar_memBool_true]
        exact ⟨(G.endpoints e).2, h2, e, ⟨(incEdges_mem_iff G _ e).mpr (Or.inr rfl), he⟩, rfl⟩
    simpa [List.length_map] using ar_nodup_len_le C_X (pairs.map Prod.snd) (cutEdges_nodup G X) hsub
  exact Nat.le_antisymm hle1 hle2

private theorem list_filter_add_not_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;> simp [hp, List.length_cons] <;> omega

private theorem filter_cutEdges_le_bdyWt_add (G : TseitinGraph)
    (X S : List (Fin G.numV)) (_hX_nd : X.Nodup) (keep : Bool) :
    let X' := X.filter fun v => if keep then memBool v S else !memBool v S
    (cutEdges G X').length ≤ vertexWtSum G (bdyWt G X) X' + (cutEdges G S).length := by
  intro X'
  let C_X := cutEdges G X
  let C_S := cutEdges G S
  let f : Fin G.numV → List (Fin G.numE) := fun v => (incEdges G v).filter (fun e => memBool e C_X)
  let bdyPairs : List (Fin G.numE) := X'.flatMap f
  have hlen_bdy : bdyPairs.length = vertexWtSum G (bdyWt G X) X' := by
    rw [← map_length_sum_eq_flatMap_length X' f]
    dsimp only [vertexWtSum]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hvX : v ∈ X := (List.mem_filter.mp hv).1
    simp only [f, bdyWt, ar_memBool_true.mpr hvX, ↓reduceIte]; rfl
  have hsub_all : ∀ e ∈ cutEdges G X', e ∈ bdyPairs ++ C_S := by
    intro e he
    rw [List.mem_append]
    have hmem_X' : ∀ v, v ∈ X' ↔ v ∈ X ∧ (if keep then v ∈ S else v ∉ S) := fun v => by
      dsimp only [X']
      rw [List.mem_filter]
      cases keep
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', ar_memBool_false]
      · simp only [↓reduceIte, ar_memBool_true]
    have hcut := (cutEdges_mem_iff G X' e).mp he
    obtain ⟨u, w, huX', hw_nX', hep⟩ :
        ∃ u w : Fin G.numV, u ∈ X' ∧ w ∉ X' ∧
          (G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) := by
      rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(G.endpoints e).1, (G.endpoints e).2, h1, h2, Or.inl (Prod.eta _).symm⟩
      · exact ⟨(G.endpoints e).2, (G.endpoints e).1, h2, h1, Or.inr (Prod.eta _).symm⟩
    have hu_prop := (hmem_X' u).mp huX'
    by_cases hwX : w ∈ X
    · right
      have hw_cond : ¬ (if keep then w ∈ S else w ∉ S) := fun hc => hw_nX' ((hmem_X' w).mpr ⟨hwX, hc⟩)
      apply (cutEdges_mem_iff G S e).mpr
      cases keep
      · simp only [Bool.false_eq_true, ↓reduceIte] at hu_prop hw_cond
        have hwS : w ∈ S := Classical.byContradiction hw_cond
        rcases hep with h | h <;> rw [h] <;> dsimp only
        · exact Or.inr ⟨hu_prop.2, hwS⟩
        · exact Or.inl ⟨hwS, hu_prop.2⟩
      · simp only [↓reduceIte] at hu_prop hw_cond
        rcases hep with h | h <;> rw [h] <;> dsimp only
        · exact Or.inl ⟨hu_prop.2, hw_cond⟩
        · exact Or.inr ⟨hw_cond, hu_prop.2⟩
    · left
      have heCX : e ∈ C_X := (cutEdges_mem_iff G X e).mpr (by
        rcases hep with h | h <;> rw [h] <;> dsimp only
        · exact Or.inl ⟨hu_prop.1, hwX⟩
        · exact Or.inr ⟨hwX, hu_prop.1⟩)
      have he_inc : e ∈ incEdges G u := (incEdges_mem_iff G u e).mpr (by
        rcases hep with h | h <;> rw [h] <;> simp)
      exact List.mem_flatMap.mpr ⟨u, huX', List.mem_filter.mpr ⟨he_inc, ar_memBool_true.mpr heCX⟩⟩
  have hle := ar_nodup_len_le (cutEdges G X') (bdyPairs ++ C_S) (cutEdges_nodup G X') hsub_all
  rw [List.length_append, hlen_bdy] at hle
  exact hle

private theorem filter_cutEdges_le_add (G : TseitinGraph)
    (X S : List (Fin G.numV)) (hX_nd : X.Nodup) (keep : Bool) :
    let X' := X.filter fun v => if keep then memBool v S else !memBool v S
    (cutEdges G X').length ≤ (cutEdges G X).length + (cutEdges G S).length := by
  intro X'
  have h1 := filter_cutEdges_le_bdyWt_add G X S hX_nd keep
  dsimp only at h1
  have h2 : vertexWtSum G (bdyWt G X) X' ≤ (cutEdges G X).length := by
    rw [← bdyWt_sum_eq_cutEdges_length G X hX_nd]
    exact vertexWtSum_le_of_subset G (bdyWt G X) X' (List.finRange G.numV)
      (hX_nd.filter _) (fun v _ => List.mem_finRange v)
  change (cutEdges G X').length ≤ vertexWtSum G (bdyWt G X) X' + (cutEdges G S).length at h1
  omega

private theorem cutEdges_erase_vertex_le (G : TseitinGraph) (X : List (Fin G.numV))
    (_hX_nd : X.Nodup) {v₀ : Fin G.numV} (hv₀ : v₀ ∈ X) :
    let X' := X.filter fun v => decide (v ≠ v₀)
    (cutEdges G X').length + 2 * bdyWt G X v₀ ≤
      (cutEdges G X).length + (incEdges G v₀).length := by
  intro X'
  let C_X := cutEdges G X
  let C_keep := C_X.filter fun e => !decide ((G.endpoints e).1 = v₀ || (G.endpoints e).2 = v₀)
  let C_drop := C_X.filter fun e => decide ((G.endpoints e).1 = v₀ || (G.endpoints e).2 = v₀)
  let I_in := (incEdges G v₀).filter fun e => !memBool e C_X
  let I_out := (incEdges G v₀).filter fun e => memBool e C_X
  have hC_sum : C_drop.length + C_keep.length = C_X.length :=
    list_filter_add_not_length C_X (fun e => decide ((G.endpoints e).1 = v₀ || (G.endpoints e).2 = v₀))
  have hI_sum : I_out.length + I_in.length = (incEdges G v₀).length :=
    list_filter_add_not_length (incEdges G v₀) (fun e => memBool e C_X)
  have hdrop_eq_bdy : C_drop.length = bdyWt G X v₀ := by
    have hbv : bdyWt G X v₀ = I_out.length := by
      dsimp only [bdyWt]; rw [ar_memBool_true.mpr hv₀]; rfl
    rw [hbv]
    have h1 : C_drop.length ≤ I_out.length :=
      ar_nodup_len_le C_drop I_out ((cutEdges_nodup G X).filter _) fun e he => by
        simp only [C_drop, I_out, List.mem_filter, decide_eq_true_eq, Bool.or_eq_true,
          ar_memBool_true] at he ⊢
        exact ⟨(incEdges_mem_iff G v₀ e).mpr he.2, he.1⟩
    have h2 : I_out.length ≤ C_drop.length :=
      ar_nodup_len_le I_out C_drop ((incEdges_nodup G v₀).filter _) fun e he => by
        simp only [C_drop, I_out, List.mem_filter, decide_eq_true_eq, Bool.or_eq_true,
          ar_memBool_true] at he ⊢
        exact ⟨he.2, (incEdges_mem_iff G v₀ e).mp he.1⟩
    omega
  have hsub : ∀ e ∈ cutEdges G X', e ∈ C_keep ++ I_in := by
    intro e he
    rw [List.mem_append]
    have hcut := (cutEdges_mem_iff G X' e).mp he
    have hmX' : ∀ v, v ∈ X' ↔ v ∈ X ∧ v ≠ v₀ := fun v => by
      simp only [X', List.mem_filter, decide_eq_true_eq]
    obtain ⟨u, w, huX', hw_nX', hep⟩ :
        ∃ u w : Fin G.numV, u ∈ X' ∧ w ∉ X' ∧
          (G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) := by
      rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(G.endpoints e).1, (G.endpoints e).2, h1, h2, Or.inl (Prod.eta _).symm⟩
      · exact ⟨(G.endpoints e).2, (G.endpoints e).1, h2, h1, Or.inr (Prod.eta _).symm⟩
    have hu_p := (hmX' u).mp huX'
    by_cases hwv₀ : w = v₀
    · subst hwv₀
      right
      have he_inc : e ∈ incEdges G w := (incEdges_mem_iff G w e).mpr (by
        rcases hep with h | h <;> rw [h] <;> simp)
      have he_nin : e ∉ C_X := fun hC => by
        rcases (cutEdges_mem_iff G X e).mp hC with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          rcases hep with h | h <;> rw [h] at ha hb <;> dsimp only at ha hb
        · exact hb hv₀
        · exact hb hu_p.1
        · exact ha hu_p.1
        · exact ha hv₀
      exact List.mem_filter.mpr ⟨he_inc, by simp [ar_memBool_false.mpr he_nin]⟩
    · left
      have hw_nX : w ∉ X := fun hwX => hw_nX' ((hmX' w).mpr ⟨hwX, hwv₀⟩)
      have he_CX : e ∈ C_X := (cutEdges_mem_iff G X e).mpr (by
        rcases hep with h | h <;> rw [h] <;> dsimp only
        · exact Or.inl ⟨hu_p.1, hw_nX⟩
        · exact Or.inr ⟨hw_nX, hu_p.1⟩)
      exact List.mem_filter.mpr ⟨he_CX, by rcases hep with h | h <;> rw [h] <;> simp [hu_p.2, hwv₀]⟩
  have hle := ar_nodup_len_le (cutEdges G X') (C_keep ++ I_in) (cutEdges_nodup G X') hsub
  rw [List.length_append] at hle
  have hbi : bdyWt G X v₀ = I_out.length := by
    dsimp only [bdyWt]; rw [ar_memBool_true.mpr hv₀]; rfl
  dsimp only [X', C_X] at *
  clear hsub; omega

private theorem cutEdges_length_perm (G : TseitinGraph) {A B : List (Fin G.numV)}
    (heqv : ∀ v, v ∈ A ↔ v ∈ B) :
    (cutEdges G A).length = (cutEdges G B).length := by
  have hsub1 : ∀ e ∈ cutEdges G A, e ∈ cutEdges G B := fun e he => by
    rcases (cutEdges_mem_iff G A e).mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (cutEdges_mem_iff G B e).mpr (Or.inl ⟨(heqv _).mp ha, fun h => hb ((heqv _).mpr h)⟩)
    · exact (cutEdges_mem_iff G B e).mpr (Or.inr ⟨fun h => ha ((heqv _).mpr h), (heqv _).mp hb⟩)
  have hsub2 : ∀ e ∈ cutEdges G B, e ∈ cutEdges G A := fun e he => by
    rcases (cutEdges_mem_iff G B e).mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (cutEdges_mem_iff G A e).mpr (Or.inl ⟨(heqv _).mpr ha, fun h => hb ((heqv _).mp h)⟩)
    · exact (cutEdges_mem_iff G A e).mpr (Or.inr ⟨fun h => ha ((heqv _).mp h), (heqv _).mpr hb⟩)
  exact Nat.le_antisymm
    (ar_nodup_len_le _ _ (cutEdges_nodup G A) hsub1)
    (ar_nodup_len_le _ _ (cutEdges_nodup G B) hsub2)

private theorem btreeJoinSubtrees (G : TseitinGraph) (W : Nat) (X X₁ X₂ : List (Fin G.numV))
    (hpart : (∀ v, (v ∈ X₁ ∨ v ∈ X₂) ↔ v ∈ X) ∧ ∀ v, ¬ (v ∈ X₁ ∧ v ∈ X₂))
    (hX1_cut : (cutEdges G X₁).length ≤ 3 * W)
    (hX2_cut : (cutEdges G X₂).length ≤ 3 * W)
    (ht1 : ∃ t : BTree (Fin G.numV), t.leaves.Nodup ∧ (∀ v, v ∈ t.leaves ↔ v ∈ X₁) ∧ t.carvingOrder G ≤ 3 * W)
    (ht2 : ∃ t : BTree (Fin G.numV), t.leaves.Nodup ∧ (∀ v, v ∈ t.leaves ↔ v ∈ X₂) ∧ t.carvingOrder G ≤ 3 * W) :
    ∃ t : BTree (Fin G.numV), t.leaves.Nodup ∧ (∀ v, v ∈ t.leaves ↔ v ∈ X) ∧ t.carvingOrder G ≤ 3 * W := by
  obtain ⟨t1, ht1_nd, ht1_cov, ht1_ord⟩ := ht1
  obtain ⟨t2, ht2_nd, ht2_cov, ht2_ord⟩ := ht2
  have hnd_join : (.node t1 t2 : BTree (Fin G.numV)).leaves.Nodup := by
    dsimp only [BTree.leaves]
    refine List.nodup_append.mpr ⟨ht1_nd, ht2_nd, fun x h1 y h2 heq => ?_⟩
    subst heq
    exact hpart.2 x ⟨(ht1_cov x).mp h1, (ht2_cov x).mp h2⟩
  refine ⟨.node t1 t2, hnd_join, fun v => ?_, ?_⟩
  · dsimp only [BTree.leaves]
    rw [List.mem_append, ht1_cov, ht2_cov]
    exact hpart.1 v
  · rw [BTree.carvingOrder_le_iff]
    exact ⟨(cutEdges_length_perm G ht1_cov).symm ▸ hX1_cut,
      (cutEdges_length_perm G ht2_cov).symm ▸ hX2_cut, ht1_ord, ht2_ord⟩

private theorem list_map_const_one_sum {α : Type} (xs : List α) :
    (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]; omega

private theorem btreeContract (G : TseitinGraph) (W : Nat)
    (hdeg : ∀ v : Fin G.numV, (cutEdges G [v]).length ≤ W)
    (hsep : ∀ wt : Fin G.numV → Nat,
      3 ≤ vertexWtSum G wt (List.finRange G.numV) →
      (∀ v : Fin G.numV, wt v ≤ vertexWtSum G wt (List.finRange G.numV) / 3) →
      ∃ S : List (Fin G.numV), S.Nodup ∧
        vertexWtSum G wt (List.finRange G.numV) / 3 < vertexWtSum G wt S ∧
        vertexWtSum G wt S ≤ 2 * (vertexWtSum G wt (List.finRange G.numV) / 3) ∧
        (cutEdges G S).length ≤ W) :
    ∀ (k : Nat) (X : List (Fin G.numV)),
      X.length ≤ k →
      X.Nodup →
      X ≠ [] →
      (cutEdges G X).length ≤ 3 * W →
      ∃ t : BTree (Fin G.numV),
        t.leaves.Nodup ∧ (∀ v, v ∈ t.leaves ↔ v ∈ X) ∧ t.carvingOrder G ≤ 3 * W
  | 0, X, hk, _, hne, _ =>
      False.elim (hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)))
  | k + 1, X, hk, hX_nd, hne, hX_cut => by
      classical
      rcases hx_eq : X with _ | ⟨v₀, _ | ⟨v₁, vs'⟩⟩
      · exact False.elim (hne hx_eq)
      · subst hx_eq
        exact ⟨.leaf v₀, List.nodup_singleton v₀, fun _ => Iff.rfl, Nat.le_trans (hdeg v₀) (by omega)⟩
      · have hX_len_ge2 : 2 ≤ X.length := by rw [hx_eq]; simp
        by_cases hsmall : (cutEdges G X).length ≤ 2 * W
        · by_cases hlen2 : X.length = 2
          · subst hx_eq
            have hvs' : vs' = [] := by
              have hl : vs'.length + 2 = 2 := hlen2
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hvs'
            have hv_ne : v₀ ≠ v₁ := (List.nodup_cons.mp hX_nd).1 ∘ List.mem_singleton.mpr
            have hnd01 : [v₀, v₁].Nodup :=
              List.nodup_cons.mpr ⟨fun h => hv_ne (List.mem_singleton.mp h), List.nodup_singleton v₁⟩
            have hcut0 : (cutEdges G [v₀]).length ≤ 3 * W := Nat.le_trans (hdeg v₀) (by omega)
            have hcut1 : (cutEdges G [v₁]).length ≤ 3 * W := Nat.le_trans (hdeg v₁) (by omega)
            refine ⟨.node (.leaf v₀) (.leaf v₁), hnd01, fun v => by simp [BTree.leaves], ?_⟩
            rw [BTree.carvingOrder_le_iff]
            exact ⟨hcut0, hcut1, hcut0, hcut1⟩
          · have hX_len3 : 3 ≤ X.length := by omega
            let wt : Fin G.numV → Nat := fun v => if memBool v X then 1 else 0
            have hWt_eq : vertexWtSum G wt (List.finRange G.numV) = X.length := by
              rw [vertexWtSum_zero_outside G wt X
                (fun v hv => by dsimp only [wt]; rw [ar_memBool_false.mpr hv]; rfl)
                _ (List.nodup_finRange G.numV)]
              have hperm : vertexWtSum G wt ((List.finRange G.numV).filter fun v => memBool v X) =
                  vertexWtSum G wt X := by
                apply vertexWtSum_perm_eq G wt ((List.nodup_finRange G.numV).filter _) hX_nd
                intro v; simp [ar_memBool_true]
              rw [hperm]
              have hones : X.map wt = X.map (fun _ => 1) := by
                apply List.map_congr_left
                intro b hb; dsimp only [wt]; rw [ar_memBool_true.mpr hb]; rfl
              change (X.map wt).sum = X.length
              rw [hones, list_map_const_one_sum]
            have hWt3 : 3 ≤ vertexWtSum G wt (List.finRange G.numV) := by rw [hWt_eq]; omega
            have hwt_le : ∀ v : Fin G.numV,
                wt v ≤ vertexWtSum G wt (List.finRange G.numV) / 3 := fun v => by
              have h1 : wt v ≤ 1 := by dsimp only [wt]; split_ifs <;> omega
              omega
            obtain ⟨S, hS_nd, hS_lo, hS_hi, hS_cut⟩ := hsep wt hWt3 hwt_le
            let X₁ := X.filter fun v => memBool v S
            let X₂ := X.filter fun v => !memBool v S
            have hsum_X12 : X₁.length + X₂.length = X.length :=
              list_filter_add_not_length X (fun v => memBool v S)
            have hwt_X1 : vertexWtSum G wt S = X₁.length := by
              rw [vertexWtSum_zero_outside G wt X
                (fun v hv => by dsimp only [wt]; rw [ar_memBool_false.mpr hv]; rfl)
                S hS_nd]
              have hperm : vertexWtSum G wt (S.filter fun v => memBool v X) =
                  vertexWtSum G wt X₁ := by
                apply vertexWtSum_perm_eq G wt (hS_nd.filter _) (hX_nd.filter _)
                intro v; simp [X₁, ar_memBool_true, and_comm]
              rw [hperm]
              have hones : X₁.map wt = X₁.map (fun _ => 1) := by
                apply List.map_congr_left
                intro b hb
                have hbX : b ∈ X := (List.mem_filter.mp hb).1
                dsimp only [wt]; rw [ar_memBool_true.mpr hbX]; rfl
              change (X₁.map wt).sum = X₁.length
              rw [hones, list_map_const_one_sum]
            have hX1_pos : 1 ≤ X₁.length := by rw [hwt_X1, hWt_eq] at hS_lo; omega
            have hX2_pos : 1 ≤ X₂.length := by rw [hwt_X1, hWt_eq] at hS_hi; omega
            have hX1_ne : X₁ ≠ [] := List.ne_nil_of_length_pos hX1_pos
            have hX2_ne : X₂ ≠ [] := List.ne_nil_of_length_pos hX2_pos
            have hX1_cut : (cutEdges G X₁).length ≤ 3 * W := by
              have hfc := filter_cutEdges_le_add G X S hX_nd true
              dsimp only at hfc
              change (cutEdges G X₁).length ≤ (cutEdges G X).length + (cutEdges G S).length at hfc
              omega
            have hX2_cut : (cutEdges G X₂).length ≤ 3 * W := by
              have hfc := filter_cutEdges_le_add G X S hX_nd false
              dsimp only at hfc
              change (cutEdges G X₂).length ≤ (cutEdges G X).length + (cutEdges G S).length at hfc
              omega
            have hpart : (∀ v, (v ∈ X₁ ∨ v ∈ X₂) ↔ v ∈ X) ∧ ∀ v, ¬ (v ∈ X₁ ∧ v ∈ X₂) := by
              refine ⟨fun v => ?_, fun v ⟨h1, h2⟩ => ?_⟩
              · simp only [X₁, X₂, List.mem_filter, Bool.not_eq_true', ar_memBool_true, ar_memBool_false]
                by_cases hvS : v ∈ S
                · exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, hf⟩; exact h; exact False.elim (hf hvS),
                    fun hvX => Or.inl ⟨hvX, hvS⟩⟩
                · exact ⟨fun h => by rcases h with ⟨_, ht⟩ | ⟨h, _⟩; exact False.elim (hvS ht); exact h,
                    fun hvX => Or.inr ⟨hvX, hvS⟩⟩
              · simp only [X₁, X₂, List.mem_filter, Bool.not_eq_true', ar_memBool_true, ar_memBool_false] at h1 h2
                exact h2.2 h1.2
            rw [← hx_eq]
            exact btreeJoinSubtrees G W X X₁ X₂ hpart hX1_cut hX2_cut
              (btreeContract G W hdeg hsep k X₁ (by omega) (hX_nd.filter _) hX1_ne hX1_cut)
              (btreeContract G W hdeg hsep k X₂ (by omega) (hX_nd.filter _) hX2_ne hX2_cut)
        · have hW_pos : 1 ≤ W := by omega
          have hCX_ge3 : 3 ≤ (cutEdges G X).length := by omega
          let wt := bdyWt G X
          have hWt_eq : vertexWtSum G wt (List.finRange G.numV) = (cutEdges G X).length :=
            bdyWt_sum_eq_cutEdges_length G X hX_nd
          let T := (cutEdges G X).length / 3
          by_cases hheavy : ∃ u ∈ X, T < wt u
          · obtain ⟨u, huX, hu_gt⟩ := hheavy
            let X₁ := [u]
            let X₂ := X.filter fun v => decide (v ≠ u)
            have hX2_len : X₂.length + 1 ≤ X.length := ar_length_filter_ne_lt X huX
            have hX2_pos : 1 ≤ X₂.length := by
              by_contra h0
              have hzero : X₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hall_u : ∀ w ∈ X, w = u := fun w hw => by
                by_contra hwu
                have hm : w ∈ X₂ := List.mem_filter.mpr ⟨hw, decide_eq_true hwu⟩
                rw [hzero] at hm; cases hm
              have hv0 : v₀ = u := hall_u v₀ (hx_eq ▸ List.mem_cons_self)
              have hv1 : v₁ = u := hall_u v₁ (hx_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              have hnd_v : (v₀ :: v₁ :: vs').Nodup := hx_eq ▸ hX_nd
              exact (List.nodup_cons.mp hnd_v).1 (hv0.trans hv1.symm ▸ List.mem_cons_self)
            have hX2_ne : X₂ ≠ [] := List.ne_nil_of_length_pos hX2_pos
            have hX1_cut : (cutEdges G X₁).length ≤ 3 * W := Nat.le_trans (hdeg u) (by omega)
            have hX2_cut : (cutEdges G X₂).length ≤ 3 * W := by
              have hdec := cutEdges_erase_vertex_le G X hX_nd huX
              dsimp only at hdec
              have hdu : (incEdges G u).length ≤ W := by rw [← cutEdges_singleton_length]; exact hdeg u
              have hcut_u : T + 1 ≤ bdyWt G X u := hu_gt
              have h3T : (cutEdges G X).length ≤ 3 * T + 2 := by dsimp only [T]; omega
              change (cutEdges G X₂).length + 2 * bdyWt G X u ≤
                (cutEdges G X).length + (incEdges G u).length at hdec
              omega
            have hpart : (∀ v, (v ∈ X₁ ∨ v ∈ X₂) ↔ v ∈ X) ∧ ∀ v, ¬ (v ∈ X₁ ∧ v ∈ X₂) := by
              refine ⟨fun v => ?_, fun v ⟨h1, h2⟩ => ?_⟩
              · simp only [X₁, X₂, List.mem_singleton, List.mem_filter, decide_eq_true_eq]
                by_cases hvu : v = u
                · subst hvu; exact ⟨fun _ => huX, fun _ => Or.inl rfl⟩
                · exact ⟨fun h => by rcases h with rfl | ⟨h, _⟩; exact False.elim (hvu rfl); exact h,
                    fun hvX => Or.inr ⟨hvX, hvu⟩⟩
              · simp only [X₁, X₂, List.mem_singleton, List.mem_filter, decide_eq_true_eq] at h1 h2
                exact h2.2 h1
            rw [← hx_eq]
            exact btreeJoinSubtrees G W X X₁ X₂ hpart hX1_cut hX2_cut
              (btreeContract G W hdeg hsep k X₁ (by simp [X₁]; omega)
                (List.nodup_singleton u) (List.cons_ne_nil _ _) hX1_cut)
              (btreeContract G W hdeg hsep k X₂ (by omega) (hX_nd.filter _) hX2_ne hX2_cut)
          · have hwt_le : ∀ v : Fin G.numV,
                wt v ≤ vertexWtSum G wt (List.finRange G.numV) / 3 := fun v => by
              rw [hWt_eq]
              by_cases hvX : v ∈ X
              · exact Nat.le_of_not_lt fun hlt => hheavy ⟨v, hvX, hlt⟩
              · change bdyWt G X v ≤ (cutEdges G X).length / 3
                rw [bdyWt_zero_of_not_mem G X hvX]; exact Nat.zero_le _
            obtain ⟨S, hS_nd, hS_lo, hS_hi, hS_cut⟩ := hsep wt (hWt_eq ▸ hCX_ge3) hwt_le
            let X₁ := X.filter fun v => memBool v S
            let X₂ := X.filter fun v => !memBool v S
            have hwt_X1 : vertexWtSum G wt X₁ = vertexWtSum G wt S := by
              have hz := vertexWtSum_zero_outside G wt X
                (fun v hv => bdyWt_zero_of_not_mem G X hv) S hS_nd
              rw [hz]
              apply vertexWtSum_perm_eq G wt (hX_nd.filter _) (hS_nd.filter _)
              intro v; simp [X₁, ar_memBool_true, and_comm]
            have hwt_X12 : vertexWtSum G wt X₁ + vertexWtSum G wt X₂ =
                vertexWtSum G wt (List.finRange G.numV) := by
              rw [vertexWtSum_filter_add_not G wt (fun v => memBool v S) X]
              have hz := vertexWtSum_zero_outside G wt X
                (fun v hv => bdyWt_zero_of_not_mem G X hv) _ (List.nodup_finRange G.numV)
              rw [hz]
              apply vertexWtSum_perm_eq G wt hX_nd ((List.nodup_finRange G.numV).filter _)
              intro v; simp [ar_memBool_true]
            have hX1_wt_pos : 1 ≤ vertexWtSum G wt X₁ := by rw [hwt_X1]; omega
            have hX2_wt_pos : 1 ≤ vertexWtSum G wt X₂ := by omega
            have hX1_ne : X₁ ≠ [] := by intro h; rw [h] at hX1_wt_pos; cases hX1_wt_pos
            have hX2_ne : X₂ ≠ [] := by intro h; rw [h] at hX2_wt_pos; cases hX2_wt_pos
            have hsum_X12 : X₁.length + X₂.length = X.length :=
              list_filter_add_not_length X (fun v => memBool v S)
            have hX1_pos : 1 ≤ X₁.length := List.length_pos_of_ne_nil hX1_ne
            have hX2_pos : 1 ≤ X₂.length := List.length_pos_of_ne_nil hX2_ne
            have hhi_S : vertexWtSum G wt S ≤ 2 * ((cutEdges G X).length / 3) := by
              have htmp : vertexWtSum G wt S ≤ 2 * (vertexWtSum G wt (List.finRange G.numV) / 3) := hS_hi
              rw [hWt_eq] at htmp; exact htmp
            have hlo_S : (cutEdges G X).length / 3 < vertexWtSum G wt S := by
              have htmp : vertexWtSum G wt (List.finRange G.numV) / 3 < vertexWtSum G wt S := hS_lo
              rw [hWt_eq] at htmp; exact htmp
            have hX1_cut : (cutEdges G X₁).length ≤ 3 * W := by
              have hfc := filter_cutEdges_le_bdyWt_add G X S hX_nd true
              dsimp only at hfc
              change (cutEdges G X₁).length ≤ vertexWtSum G wt X₁ + (cutEdges G S).length at hfc
              omega
            have hX2_cut : (cutEdges G X₂).length ≤ 3 * W := by
              have hfc := filter_cutEdges_le_bdyWt_add G X S hX_nd false
              dsimp only at hfc
              change (cutEdges G X₂).length ≤ vertexWtSum G wt X₂ + (cutEdges G S).length at hfc
              rw [hWt_eq] at hwt_X12
              omega
            have hpart : (∀ v, (v ∈ X₁ ∨ v ∈ X₂) ↔ v ∈ X) ∧ ∀ v, ¬ (v ∈ X₁ ∧ v ∈ X₂) := by
              refine ⟨fun v => ?_, fun v ⟨h1, h2⟩ => ?_⟩
              · simp only [X₁, X₂, List.mem_filter, Bool.not_eq_true', ar_memBool_true, ar_memBool_false]
                by_cases hvS : v ∈ S
                · exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, hf⟩; exact h; exact False.elim (hf hvS),
                    fun hvX => Or.inl ⟨hvX, hvS⟩⟩
                · exact ⟨fun h => by rcases h with ⟨_, ht⟩ | ⟨h, _⟩; exact False.elim (hvS ht); exact h,
                    fun hvX => Or.inr ⟨hvX, hvS⟩⟩
              · simp only [X₁, X₂, List.mem_filter, Bool.not_eq_true', ar_memBool_true, ar_memBool_false] at h1 h2
                exact h2.2 h1.2
            rw [← hx_eq]
            exact btreeJoinSubtrees G W X X₁ X₂ hpart hX1_cut hX2_cut
              (btreeContract G W hdeg hsep k X₁ (by omega) (hX_nd.filter _) hX1_ne hX1_cut)
              (btreeContract G W hdeg hsep k X₂ (by omega) (hX_nd.filter _) hX2_ne hX2_cut)

/-- **Alekhnovich–Razborov Constructive Carving Decomposition (`tseitin_dagRes_gives_carvingDecomp`):**
Every `DAGResProof` `π` of `tseitinCNF G charge` on a connected graph `G` with odd total charge
constructively yields a `CarvingDecomp G` of width at most `3 * π.width`. -/
theorem tseitin_dagRes_gives_carvingDecomp (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) :
    HasCarvingWidth G (3 * π.width) := by
  by_cases hV0 : G.numV = 0
  · refine ⟨{
      tree := none
      empty_iff := Iff.intro (fun _ => hV0) (fun _ => rfl)
      leaves_nodup := trivial
      leaves_cover := trivial
    }, Nat.zero_le _⟩
  · have hdeg := (tseitin_maxDeg_le_width G charge hconn hodd π).2
    have hsep : ∀ wt : Fin G.numV → Nat,
        3 ≤ vertexWtSum G wt (List.finRange G.numV) →
        (∀ v : Fin G.numV, wt v ≤ vertexWtSum G wt (List.finRange G.numV) / 3) →
        ∃ S : List (Fin G.numV), S.Nodup ∧
          vertexWtSum G wt (List.finRange G.numV) / 3 < vertexWtSum G wt S ∧
          vertexWtSum G wt S ≤ 2 * (vertexWtSum G wt (List.finRange G.numV) / 3) ∧
          (cutEdges G S).length ≤ π.width :=
      fun wt h3 hle => tseitin_weighted_separator G charge hconn hodd π wt h3 hle
    have hfin_ne : List.finRange G.numV ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_finRange, List.length_nil] at hl
      exact hV0 hl
    have hfin_cut : (cutEdges G (List.finRange G.numV)).length ≤ 3 * π.width := by
      have hnil : cutEdges G (List.finRange G.numV) = [] := by
        apply (ar_list_eq_nil_iff _).mpr
        intro e he
        rcases (cutEdges_mem_iff G (List.finRange G.numV) e).mp he with ⟨_, h⟩ | ⟨h, _⟩ <;>
          exact h (List.mem_finRange _)
      rw [hnil, List.length_nil]
      exact Nat.zero_le _
    obtain ⟨t, ht_nd, ht_cov, ht_ord⟩ := btreeContract G π.width hdeg hsep G.numV (List.finRange G.numV)
      (by rw [List.length_finRange]) (List.nodup_finRange G.numV) hfin_ne hfin_cut
    exact ⟨{
      tree := some t
      empty_iff := Iff.intro (fun h => False.elim (Option.some_ne_none _ h)) (fun h => False.elim (hV0 h))
      leaves_nodup := ht_nd
      leaves_cover := fun v => (ht_cov v).mpr (List.mem_finRange v)
    }, ht_ord⟩

/-- **Carving-Width Lower Bound (`tseitin_dagRes_width_ge_carvingWidth`):**
On any connected `G` with odd `totalCharge`, every `DAGResProof` of `tseitinCNF G charge` has
width at least `carvingWidth G / 3` (equivalently `carvingWidth G ≤ 3 * π.width`). -/
theorem tseitin_dagRes_width_ge_carvingWidth (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) :
    carvingWidth G ≤ 3 * π.width ∧ carvingWidth G / 3 ≤ π.width := by
  have hle : carvingWidth G ≤ 3 * π.width :=
    carvingWidth_le_of_hasCarvingWidth (tseitin_dagRes_gives_carvingDecomp G charge hconn hodd π)
  exact ⟨hle, by omega⟩

/-- **Branch-Width Lower Bound (`tseitin_dagRes_width_ge_branchWidth`):**
On any connected `G` with odd `totalCharge`, every `DAGResProof` of `tseitinCNF G charge` has
width at least `branchWidth (tseitinToHypergraph G) / 3`. -/
theorem tseitin_dagRes_width_ge_branchWidth (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) :
    branchWidth (tseitinToHypergraph G) ≤ 3 * π.width ∧
    branchWidth (tseitinToHypergraph G) / 3 ≤ π.width := by
  have hdeg := (tseitin_maxDeg_le_width G charge hconn hodd π).1
  have hbw_cw := (bw_cw_sandwich G hdeg).1
  have hcw := (tseitin_dagRes_width_ge_carvingWidth G charge hconn hodd π).1
  have hle : branchWidth (tseitinToHypergraph G) ≤ 3 * π.width := Nat.le_trans hbw_cw hcw
  exact ⟨hle, by omega⟩

/-- **Treewidth Lower Bound (`tseitin_dagRes_width_ge_treeWidth`):**
On any connected `G` with odd `totalCharge`, every `DAGResProof` of `tseitinCNF G charge`
bounds `treeWidth (tseitinToHypergraph G) ≤ max 1 (9 * π.width / 2)`. -/
theorem tseitin_dagRes_width_ge_treeWidth (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    (π : DAGResProof (tseitinCNF G charge)) :
    treeWidth (tseitinToHypergraph G) ≤ max 1 (9 * π.width / 2) := by
  classical
  have hbw_ex : HasBranchWidth (tseitinToHypergraph G) (branchWidth (tseitinToHypergraph G)) :=
    Nat.find_spec (⟨(tseitinToHypergraph G).numV, trivialBranchDecomp _,
      (trivialBranchDecomp _).width_le_numV⟩ :
      ∃ w : Nat, HasBranchWidth (tseitinToHypergraph G) w)
  have htw_le : treeWidth (tseitinToHypergraph G) ≤
      max 1 (3 * branchWidth (tseitinToHypergraph G) / 2 - 1) :=
    treeWidth_le_of_hasTreeWidth
      (by simpa using tw_le_three_halves_bw (tseitinToHypergraph_maxRank_two G) hbw_ex)
  have hbw := (tseitin_dagRes_width_ge_branchWidth G charge hconn hodd π).1
  omega

/-- **Alekhnovich–Razborov Equivalence (`alekhnovich_razborov_tseitin_width_eq_theta_bw`):**
For every connected bounded-degree graph `G` (`maxDeg ≤ Δ`) with odd `totalCharge`:
1. **Width Lower Bound:** every `DAGResProof` `π` has `bw(G) ≤ 3 * π.width` (`cw(G) ≤ 3 * π.width`).
2. **FPT Width & Size Upper Bound:** there exists a `DAGResProof` `π₀` of width
   `≤ max (3 * (Δ * max 1 (bw(G))) / 2) Δ` and size
   `≤ 5 * G.numV * 2 ^ (Δ + 3 * (Δ * max 1 (bw(G))) / 2)`. -/
theorem alekhnovich_razborov_tseitin_width_eq_theta_bw (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    (∀ π : DAGResProof (tseitinCNF G charge),
      branchWidth (tseitinToHypergraph G) ≤ 3 * π.width ∧
      carvingWidth G ≤ 3 * π.width) ∧
    (∃ π₀ : DAGResProof (tseitinCNF G charge),
      π₀.width ≤ max (3 * (Δ * max 1 (branchWidth (tseitinToHypergraph G))) / 2) Δ ∧
      π₀.size ≤ 5 * G.numV *
        2 ^ (Δ + 3 * (Δ * max 1 (branchWidth (tseitinToHypergraph G))) / 2)) := by
  classical
  refine ⟨fun π => ⟨(tseitin_dagRes_width_ge_branchWidth G charge hconn hodd π).1,
    (tseitin_dagRes_width_ge_carvingWidth G charge hconn hodd π).1⟩, ?_⟩
  have hbw : HasBranchWidth (tseitinToHypergraph G) (branchWidth (tseitinToHypergraph G)) :=
    Nat.find_spec (⟨(tseitinToHypergraph G).numV, trivialBranchDecomp _,
      (trivialBranchDecomp _).width_le_numV⟩ :
      ∃ w : Nat, HasBranchWidth (tseitinToHypergraph G) w)
  have hcw : HasCarvingWidth G (Δ * max 1 (branchWidth (tseitinToHypergraph G))) :=
    cw_le_deg_mul_bw hdeg hbw
  obtain ⟨π₀, _, hwidth, hsize⟩ :=
    bounded_carvingWidth_tseitin_dagRes_ub G charge hodd hdeg hcw
  exact ⟨π₀, hwidth, hsize⟩

/-- **Alekhnovich–Razborov Treewidth Equivalence (`alekhnovich_razborov_tseitin_width_eq_theta_tw`):**
For every connected bounded-degree graph `G` (`maxDeg ≤ Δ`) with odd `totalCharge`:
1. **Lower Bound:** every `DAGResProof` `π` bounds `treeWidth (tseitinToHypergraph G) ≤ max 1 (9 * π.width / 2)`.
2. **Upper Bound:** there exists a `DAGResProof` `π₀` of width
   `≤ max (3 * (Δ * max 1 (treeWidth + 1)) / 2) Δ` and size
   `≤ 5 * G.numV * 2 ^ (Δ + 3 * (Δ * max 1 (treeWidth + 1)) / 2)`. -/
theorem alekhnovich_razborov_tseitin_width_eq_theta_tw (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G) (hodd : totalCharge G charge = true)
    {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    (∀ π : DAGResProof (tseitinCNF G charge),
      treeWidth (tseitinToHypergraph G) ≤ max 1 (9 * π.width / 2)) ∧
    (∃ π₀ : DAGResProof (tseitinCNF G charge),
      π₀.width ≤ max (3 * (Δ * max 1 (treeWidth (tseitinToHypergraph G) + 1)) / 2) Δ ∧
      π₀.size ≤ 5 * G.numV *
        2 ^ (Δ + 3 * (Δ * max 1 (treeWidth (tseitinToHypergraph G) + 1)) / 2)) := by
  classical
  refine ⟨fun π => tseitin_dagRes_width_ge_treeWidth G charge hconn hodd π, ?_⟩
  have htw : HasTreeWidth (tseitinToHypergraph G) (treeWidth (tseitinToHypergraph G)) :=
    hasTreeWidth_treeWidth (tseitinToHypergraph G)
  obtain ⟨π₀, _, hwidth, hsize⟩ :=
    bounded_treewidth_tseitin_dagRes_ub G charge hodd hdeg htw
  exact ⟨π₀, hwidth, hsize⟩

/-! ## Section 3: Exact 2D & 3D Grid Phase Transitions (`grid2Graph`, `grid3Graph`) -/

private theorem walk_symm {G : TseitinGraph} {u v : Fin G.numV} (hw : Walk G u v) : Walk G v u := by
  induction hw with
  | nil x => exact .nil x
  | step e he _ ih =>
      rcases he with h | h
      · exact walk_trans ih (.step e (Or.inr h) (.nil _))
      · exact walk_trans ih (.step e (Or.inl h) (.nil _))

private theorem ar_div_mul_add_lt {a b m k : Nat} (ha : a < m) (hb : b < k) :
    a * k + b < m * k := by
  have h1 : (a + 1) * k ≤ m * k := Nat.mul_le_mul_right k ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem ar_mul_add_eq_inj {k a b c d : Nat} (hb : b < k) (hd : d < k)
    (h : a * k + b = c * k + d) : a = c ∧ b = d := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have h1 : (a * k + b) / k = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (c * k + d) / k = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hd, Nat.add_zero]
  have ha : a = c := by rw [← h1, h, h2]
  exact ⟨ha, by subst ha; omega⟩

private theorem ar_div_lt_of_lt_mul {a b c : Nat} (hb : 0 < b) (h : a < c * b) : a / b < c :=
  (Nat.div_lt_iff_lt_mul hb).mpr h

private theorem ar_fin_list_len_le_cands {n : Nat} (l : List (Fin n)) (cands : List Nat)
    (hnd : l.Nodup) (hsub : ∀ e ∈ l, e.val ∈ cands) : l.length ≤ cands.length := by
  have hnd_map : (l.map Fin.val).Nodup :=
    (List.nodup_map_iff_inj_on hnd).mpr (fun _ _ _ _ h => Fin.val_injective h)
  have hle := ar_nodup_len_le (l.map Fin.val) cands hnd_map fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hsub e he
  simpa only [List.length_map] using hle

private theorem grid2_horiz_edge (m r c : Nat) (hr : r < m) (hc1 : c + 1 < m) :
    ∃ e : Fin (grid2Graph m).numE,
      (grid2Graph m).endpoints e =
        (rectGridVert m m r c hr (by omega), rectGridVert m m r (c + 1) hr hc1) := by
  have hm1 : 0 < m - 1 := by omega
  have hcm1 : c < m - 1 := by omega
  have he_lt : r * (m - 1) + c < m * (m - 1) := ar_div_mul_add_lt hr hcm1
  let e : Fin (grid2Graph m).numE := ⟨r * (m - 1) + c, by
    change r * (m - 1) + c < m * (m - 1) + (m - 1) * m; omega⟩
  refine ⟨e, ?_⟩
  change rectGridEndpoints m m e = _
  dsimp only [rectGridEndpoints]
  rw [dite_eq_left he_lt]
  have hdiv : (r * (m - 1) + c) / (m - 1) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hm1, Nat.div_eq_of_lt hcm1, Nat.add_zero]
  have hmod : (r * (m - 1) + c) % (m - 1) = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcm1]
  dsimp only [e]
  ext <;> simp [rectGridVert, hdiv, hmod]

private theorem grid2_vert_edge (m r c : Nat) (hr1 : r + 1 < m) (hc : c < m) :
    ∃ e : Fin (grid2Graph m).numE,
      (grid2Graph m).endpoints e =
        (rectGridVert m m r c (by omega) hc, rectGridVert m m (r + 1) c hr1 hc) := by
  have hm : 0 < m := by omega
  have hrm1 : r < m - 1 := by omega
  have hoff_lt : r * m + c < (m - 1) * m := ar_div_mul_add_lt hrm1 hc
  let idx := m * (m - 1) + (r * m + c)
  let e : Fin (grid2Graph m).numE := ⟨idx, by
    change m * (m - 1) + (r * m + c) < m * (m - 1) + (m - 1) * m; omega⟩
  refine ⟨e, ?_⟩
  change rectGridEndpoints m m e = _
  dsimp only [rectGridEndpoints]
  have hnot : ¬ (e.val < m * (m - 1)) := by dsimp only [e, idx]; omega
  rw [dite_eq_right hnot]
  have hsub : e.val - m * (m - 1) = r * m + c := by dsimp only [e, idx]; omega
  have hdiv : (e.val - m * (m - 1)) / m = r := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (e.val - m * (m - 1)) % m = c := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  ext <;> simp [rectGridVert, hdiv, hmod]

/-- The 2D `m × m` grid graph `grid2Graph m` is connected for all `m ≥ 1`. -/
theorem grid2Graph_connected (m : Nat) (hm : 1 ≤ m) : IsConnected (grid2Graph m) := by
  have hm_pos : 0 < m := hm
  have horigin : ∀ (r c : Nat) (hr : r < m) (hc : c < m),
      Walk (grid2Graph m) (rectGridVert m m 0 0 hm_pos hm_pos) (rectGridVert m m r c hr hc) := by
    intro r
    induction r with
    | zero =>
        intro c _ hc
        induction c with
        | zero => exact .nil _
        | succ c ihc =>
            have hc' : c < m := by omega
            obtain ⟨e, he⟩ := grid2_horiz_edge m 0 c hm_pos hc
            exact walk_trans (ihc hc') (.step e (Or.inl he) (.nil _))
    | succ r ihr =>
        intro c hr hc
        have hr' : r < m := by omega
        have hcol : Walk (grid2Graph m) (rectGridVert m m 0 0 hm_pos hm_pos)
            (rectGridVert m m (r + 1) 0 hr hm_pos) := by
          obtain ⟨e, he⟩ := grid2_vert_edge m r 0 hr hm_pos
          exact walk_trans (ihr 0 hr' hm_pos) (.step e (Or.inl he) (.nil _))
        clear ihr
        induction c with
        | zero => exact hcol
        | succ c ihc =>
            have hc' : c < m := by omega
            obtain ⟨e, he⟩ := grid2_horiz_edge m (r + 1) c hr hc
            exact walk_trans (ihc hc') (.step e (Or.inl he) (.nil _))
  intro u v
  have hu : u.val < m * m := u.isLt
  have hv : v.val < m * m := v.isLt
  have hur : u.val / m < m := ar_div_lt_of_lt_mul hm_pos hu
  have huc : u.val % m < m := Nat.mod_lt _ hm_pos
  have hvr : v.val / m < m := ar_div_lt_of_lt_mul hm_pos hv
  have hvc : v.val % m < m := Nat.mod_lt _ hm_pos
  have hu_eq : rectGridVert m m (u.val / m) (u.val % m) hur huc = u := by
    apply Fin.ext; dsimp only [rectGridVert]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hv_eq : rectGridVert m m (v.val / m) (v.val % m) hvr hvc = v := by
    apply Fin.ext; dsimp only [rectGridVert]; rw [Nat.mul_comm, Nat.div_add_mod]
  have w1 := horigin (u.val / m) (u.val % m) hur huc
  have w2 := horigin (v.val / m) (v.val % m) hvr hvc
  rw [hu_eq] at w1
  rw [hv_eq] at w2
  exact walk_trans (walk_symm w1) w2

private theorem grid3_axis0_edge (m x y z : Nat) (hx1 : x + 1 < m) (hy : y < m) (hz : z < m) :
    ∃ e : Fin (grid3Graph m).numE,
      (grid3Graph m).endpoints e =
        (grid3Vert m x y z (by omega) hy hz, grid3Vert m (x + 1) y z hx1 hy hz) := by
  have hm : 0 < m := by omega
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hxm1 : x < m - 1 := by omega
  have hyz : y * m + z < m * m := ar_div_mul_add_lt hy hz
  have h1 : x * (m * m) + (y * m + z) < (m - 1) * (m * m) := ar_div_mul_add_lt hxm1 hyz
  let e : Fin (grid3Graph m).numE := ⟨x * (m * m) + (y * m + z), by
    change x * (m * m) + (y * m + z) < 3 * ((m - 1) * (m * m)); omega⟩
  refine ⟨e, ?_⟩
  change grid3Endpoints m e = _
  dsimp only [grid3Endpoints]
  rw [dite_eq_left h1]
  have hx_eq : e.val / (m * m) = x := by
    change (x * (m * m) + (y * m + z)) / (m * m) = x
    rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hyz, Nat.add_zero]
  have hrem_eq : e.val % (m * m) = y * m + z := by
    change (x * (m * m) + (y * m + z)) % (m * m) = y * m + z
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hyz]
  have hy_eq : (e.val % (m * m)) / m = y := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz, Nat.add_zero]
  have hz_eq : (e.val % (m * m)) % m = z := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  ext <;> dsimp only [grid3Vert, rectGridVert] <;> simp [hx_eq, hy_eq, hz_eq]

private theorem grid3_axis1_edge (m x y z : Nat) (hx : x < m) (hy1 : y + 1 < m) (hz : z < m) :
    ∃ e : Fin (grid3Graph m).numE,
      (grid3Graph m).endpoints e =
        (grid3Vert m x y z hx (by omega) hz, grid3Vert m x (y + 1) z hx hy1 hz) := by
  have hm : 0 < m := by omega
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hym1 : y < m - 1 := by omega
  have hxz : x * m + z < m * m := ar_div_mul_add_lt hx hz
  let block := (m - 1) * (m * m)
  have hoff_lt : y * (m * m) + (x * m + z) < block := ar_div_mul_add_lt hym1 hxz
  let e : Fin (3 * ((m - 1) * (m * m))) := ⟨block + (y * (m * m) + (x * m + z)), by
    change block + (y * (m * m) + (x * m + z)) < 3 * block; omega⟩
  refine ⟨e, ?_⟩
  change grid3Endpoints m e = _
  dsimp only [grid3Endpoints]
  have hnot1 : ¬ (e.val < block) := by dsimp only [e]; omega
  have h2 : e.val < 2 * block := by dsimp only [e]; omega
  rw [dite_eq_right hnot1, dite_eq_left h2]
  have hsub : e.val - block = y * (m * m) + (x * m + z) := by dsimp only [e]; omega
  have hy_eq : (e.val - block) / (m * m) = y := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hxz, Nat.add_zero]
  have hrem_eq : (e.val - block) % (m * m) = x * m + z := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxz]
  have hx_eq : ((e.val - block) % (m * m)) / m = x := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz, Nat.add_zero]
  have hz_eq : ((e.val - block) % (m * m)) % m = z := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  ext <;> dsimp only [grid3Vert, rectGridVert] <;>
    simp only [block] at hy_eq hx_eq hz_eq ⊢ <;> rw [hy_eq, hx_eq, hz_eq]

private theorem grid3_axis2_edge (m x y z : Nat) (hx : x < m) (hy : y < m) (hz1 : z + 1 < m) :
    ∃ e : Fin (grid3Graph m).numE,
      (grid3Graph m).endpoints e =
        (grid3Vert m x y z hx hy (by omega), grid3Vert m x y (z + 1) hx hy hz1) := by
  have hm : 0 < m := by omega
  have hm2 : 0 < m * m := Nat.mul_pos hm hm
  have hzm1 : z < m - 1 := by omega
  have hxy : x * m + y < m * m := ar_div_mul_add_lt hx hy
  let block := (m - 1) * (m * m)
  have hoff_lt : z * (m * m) + (x * m + y) < block := ar_div_mul_add_lt hzm1 hxy
  let e : Fin (3 * ((m - 1) * (m * m))) := ⟨2 * block + (z * (m * m) + (x * m + y)), by
    change 2 * block + (z * (m * m) + (x * m + y)) < 3 * block; omega⟩
  refine ⟨e, ?_⟩
  change grid3Endpoints m e = _
  dsimp only [grid3Endpoints]
  have hnot1 : ¬ (e.val < block) := by dsimp only [e]; omega
  have hnot2 : ¬ (e.val < 2 * block) := by dsimp only [e]; omega
  rw [dite_eq_right hnot1, dite_eq_right hnot2]
  have hsub : e.val - 2 * block = z * (m * m) + (x * m + y) := by dsimp only [e]; omega
  have hz_eq : (e.val - 2 * block) / (m * m) = z := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hxy, Nat.add_zero]
  have hrem_eq : (e.val - 2 * block) % (m * m) = x * m + y := by
    rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
  have hx_eq : ((e.val - 2 * block) % (m * m)) / m = x := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hy_eq : ((e.val - 2 * block) % (m * m)) % m = y := by
    rw [hrem_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  ext <;> dsimp only [grid3Vert, rectGridVert] <;>
    simp only [block] at hz_eq hx_eq hy_eq ⊢ <;> rw [hz_eq, hx_eq, hy_eq]

/-- The 3D `m × m × m` grid graph `grid3Graph m` is connected for all `m ≥ 1`. -/
theorem grid3Graph_connected (m : Nat) (hm : 1 ≤ m) : IsConnected (grid3Graph m) := by
  have hm_pos : 0 < m := hm
  have horigin : ∀ (x y z : Nat) (hx : x < m) (hy : y < m) (hz : z < m),
      Walk (grid3Graph m) (grid3Vert m 0 0 0 hm_pos hm_pos hm_pos) (grid3Vert m x y z hx hy hz) := by
    intro x
    have hx_walk : ∀ (x : Nat) (hx : x < m),
        Walk (grid3Graph m) (grid3Vert m 0 0 0 hm_pos hm_pos hm_pos)
          (grid3Vert m x 0 0 hx hm_pos hm_pos) := by
      intro x
      induction x with
      | zero => intro _; exact .nil _
      | succ x ihx =>
          intro hx
          obtain ⟨e, he⟩ := grid3_axis0_edge m x 0 0 hx hm_pos hm_pos
          exact walk_trans (ihx (by omega)) (.step e (Or.inl he) (.nil _))
    intro y z hx hy hz
    have hxy : Walk (grid3Graph m) (grid3Vert m 0 0 0 hm_pos hm_pos hm_pos)
        (grid3Vert m x y 0 hx hy hm_pos) := by
      induction y with
      | zero => exact hx_walk x hx
      | succ y ihy =>
          obtain ⟨e, he⟩ := grid3_axis1_edge m x y 0 hx hy hm_pos
          exact walk_trans (ihy (by omega)) (.step e (Or.inl he) (.nil _))
    clear hx_walk
    induction z with
    | zero => exact hxy
    | succ z ihz =>
        obtain ⟨e, he⟩ := grid3_axis2_edge m x y z hx hy hz
        exact walk_trans (ihz (by omega)) (.step e (Or.inl he) (.nil _))
  intro u v
  have hdec : ∀ w : Fin (m * m * m),
      w.val % m < m ∧ (w.val / m) / m < m ∧ (w.val / m) % m < m ∧
      grid3Vert m (w.val % m) ((w.val / m) / m) ((w.val / m) % m)
        (Nat.mod_lt _ hm_pos)
        (ar_div_lt_of_lt_mul hm_pos (ar_div_lt_of_lt_mul hm_pos w.isLt))
        (Nat.mod_lt _ hm_pos) = w := fun w => by
    have h1 := Nat.mod_lt w.val hm_pos
    have h2 : w.val / m < m * m := ar_div_lt_of_lt_mul hm_pos w.isLt
    have h3 : (w.val / m) / m < m := ar_div_lt_of_lt_mul hm_pos h2
    have h4 : (w.val / m) % m < m := Nat.mod_lt _ hm_pos
    refine ⟨h1, h3, h4, Fin.ext ?_⟩
    dsimp only [grid3Vert, rectGridVert]
    have ha : ((w.val / m) / m) * m + (w.val / m) % m = w.val / m := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hb : (w.val / m) * m + w.val % m = w.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [ha, hb]
  obtain ⟨hux, huy, huz, hu_eq⟩ := hdec u
  obtain ⟨hvx, hvy, hvz, hv_eq⟩ := hdec v
  have w1 := horigin _ _ _ hux huy huz
  have w2 := horigin _ _ _ hvx hvy hvz
  rw [hu_eq] at w1
  rw [hv_eq] at w2
  exact walk_trans (walk_symm w1) w2

/-- Every vertex of `grid3Graph m` has degree at most `6`. -/
theorem grid3Graph_maxDeg_six (m : Nat) : TseitinHasMaxDeg (grid3Graph m) 6 := by
  intro v
  by_cases hm0 : m = 0
  · subst hm0; exact Fin.elim0 (Fin.cast (by simp [grid3Graph]) v)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm2_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
    let x := v.val % m
    let y := (v.val / m) / m
    let z := (v.val / m) % m
    have hx_lt : x < m := Nat.mod_lt _ hm_pos
    have hdiv_lt : v.val / m < m * m := ar_div_lt_of_lt_mul hm_pos v.isLt
    have hy_lt : y < m := ar_div_lt_of_lt_mul hm_pos hdiv_lt
    have hz_lt : z < m := Nat.mod_lt _ hm_pos
    have hv_eq : (y * m + z) * m + x = v.val := by
      have ha : y * m + z = v.val / m := by dsimp only [y, z]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hb : (v.val / m) * m + x = v.val := by dsimp only [x]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [ha, hb]
    let block := (m - 1) * (m * m)
    let cands : List Nat :=
      [ x * (m * m) + (y * m + z),
        (x - 1) * (m * m) + (y * m + z),
        block + (y * (m * m) + (x * m + z)),
        block + ((y - 1) * (m * m) + (x * m + z)),
        2 * block + (z * (m * m) + (x * m + y)),
        2 * block + ((z - 1) * (m * m) + (x * m + y)) ]
    refine Nat.le_trans (ar_fin_list_len_le_cands (incEdges (grid3Graph m) v) cands
      (incEdges_nodup _ v) fun e he => ?_) (by simp [cands])
    rw [incEdges_mem_iff] at he
    change (grid3Endpoints m e).1 = v ∨ (grid3Endpoints m e).2 = v at he
    dsimp only [grid3Endpoints] at he
    by_cases h1 : e.val < block
    · rw [dite_eq_left h1] at he
      have hm1 : 0 < m - 1 := by
        by_contra h0; have hz : m - 1 = 0 := by omega
        dsimp only [block] at h1; rw [hz, Nat.zero_mul] at h1; omega
      let xe := e.val / (m * m)
      let rem := e.val % (m * m)
      let ye := rem / m
      let ze := rem % m
      have hdiv_e : xe * (m * m) + (ye * m + ze) = e.val := by
        have hrem : ye * m + ze = rem := by
          dsimp only [ye, ze]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        dsimp only [xe, rem]; rw [hrem, Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hrem_lt : rem < m * m := Nat.mod_lt _ hm2_pos
      have hze_lt : ze < m := Nat.mod_lt _ hm_pos
      have hye_lt : ye < m := ar_div_lt_of_lt_mul hm_pos hrem_lt
      have hxe1_lt : xe + 1 < m := by
        have : xe < m - 1 := ar_div_lt_of_lt_mul hm2_pos h1
        omega
      have hxe_lt : xe < m := by omega
      rcases he with ha | hb
      · have heq : (ye * m + ze) * m + xe = (y * m + z) * m + x := by
          have hv1 := congrArg Fin.val ha
          dsimp only [grid3Vert, rectGridVert] at hv1
          exact hv1.trans hv_eq.symm
        obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe_lt hx_lt heq
        obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj hze_lt hz_lt hyze
        simp only [cands, List.mem_cons]; left; rw [← hdiv_e, hxe_x, hye_y, hze_z]
      · have heq : (ye * m + ze) * m + (xe + 1) = (y * m + z) * m + x := by
          have hv1 := congrArg Fin.val hb
          dsimp only [grid3Vert, rectGridVert] at hv1
          exact hv1.trans hv_eq.symm
        obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe1_lt hx_lt heq
        obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj hze_lt hz_lt hyze
        have hxe' : xe = x - 1 := Nat.eq_sub_of_add_eq hxe_x
        simp only [cands, List.mem_cons]; right; left; rw [← hdiv_e, hxe', hye_y, hze_z]
    · by_cases h2 : e.val < 2 * block
      · rw [dite_eq_right h1, dite_eq_left h2] at he
        let off := e.val - block
        have hoff_lt : off < block := by dsimp only [off]; omega
        let ye := off / (m * m)
        let rem := off % (m * m)
        let xe := rem / m
        let ze := rem % m
        have hdiv_e : block + (ye * (m * m) + (xe * m + ze)) = e.val := by
          have hrem : xe * m + ze = rem := by
            dsimp only [xe, ze]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have h1' : ye * (m * m) + rem = off := by
            dsimp only [ye, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          dsimp only [off] at *; rw [hrem, h1']; omega
        have hrem_lt : rem < m * m := Nat.mod_lt _ hm2_pos
        have hze_lt : ze < m := Nat.mod_lt _ hm_pos
        have hxe_lt : xe < m := ar_div_lt_of_lt_mul hm_pos hrem_lt
        have hye1_lt : ye + 1 < m := by
          have : ye < m - 1 := ar_div_lt_of_lt_mul hm2_pos hoff_lt
          omega
        rcases he with ha | hb
        · have heq : (ye * m + ze) * m + xe = (y * m + z) * m + x := by
            have hv1 := congrArg Fin.val ha
            dsimp only [grid3Vert, rectGridVert] at hv1
            exact hv1.trans hv_eq.symm
          obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe_lt hx_lt heq
          obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj hze_lt hz_lt hyze
          simp only [cands, List.mem_cons]; right; right; left
          rw [← hdiv_e, hxe_x, hye_y, hze_z]
        · have heq : ((ye + 1) * m + ze) * m + xe = (y * m + z) * m + x := by
            have hv1 := congrArg Fin.val hb
            dsimp only [grid3Vert, rectGridVert] at hv1
            exact hv1.trans hv_eq.symm
          obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe_lt hx_lt heq
          obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj hze_lt hz_lt hyze
          have hye' : ye = y - 1 := Nat.eq_sub_of_add_eq hye_y
          simp only [cands, List.mem_cons]; right; right; right; left
          rw [← hdiv_e, hxe_x, hye', hze_z]
      · rw [dite_eq_right h1, dite_eq_right h2] at he
        let off := e.val - 2 * block
        have he_lt : e.val < 3 * block := e.isLt
        have hoff_lt : off < block := by dsimp only [off]; omega
        let ze := off / (m * m)
        let rem := off % (m * m)
        let xe := rem / m
        let ye := rem % m
        have hdiv_e : 2 * block + (ze * (m * m) + (xe * m + ye)) = e.val := by
          have hrem : xe * m + ye = rem := by
            dsimp only [xe, ye]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have h1' : ze * (m * m) + rem = off := by
            dsimp only [ze, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          dsimp only [off] at *; rw [hrem, h1']; omega
        have hrem_lt : rem < m * m := Nat.mod_lt _ hm2_pos
        have hye_lt : ye < m := Nat.mod_lt _ hm_pos
        have hxe_lt : xe < m := ar_div_lt_of_lt_mul hm_pos hrem_lt
        have hze1_lt : ze + 1 < m := by
          have : ze < m - 1 := ar_div_lt_of_lt_mul hm2_pos hoff_lt
          omega
        rcases he with ha | hb
        · have heq : (ye * m + ze) * m + xe = (y * m + z) * m + x := by
            have hv1 := congrArg Fin.val ha
            dsimp only [grid3Vert, rectGridVert] at hv1
            exact hv1.trans hv_eq.symm
          obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe_lt hx_lt heq
          obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj (by omega : ze < m) hz_lt hyze
          simp only [cands, List.mem_cons]; right; right; right; right; left
          rw [← hdiv_e, hxe_x, hye_y, hze_z]
        · have heq : (ye * m + (ze + 1)) * m + xe = (y * m + z) * m + x := by
            have hv1 := congrArg Fin.val hb
            dsimp only [grid3Vert, rectGridVert] at hv1
            exact hv1.trans hv_eq.symm
          obtain ⟨hyze, hxe_x⟩ := ar_mul_add_eq_inj hxe_lt hx_lt heq
          obtain ⟨hye_y, hze_z⟩ := ar_mul_add_eq_inj hze1_lt hz_lt hyze
          have hze' : ze = z - 1 := Nat.eq_sub_of_add_eq hze_z
          simp only [cands, List.mem_cons]; right; right; right; right; right; left
          rw [← hdiv_e, hxe_x, hye_y, hze']

/-- **Tight 2D Grid Phase Transition (`grid2_tseitin_phase_transition`):**
On the 2D `m × m` grid (`N = m^2` vertices, `m ≥ 2`) with odd total charge:
1. Every `DAGResProof` has width `Ω(m) = Ω(√N)` (`2 * (m + 1) ≤ 9 * π.width`),
2. There exists a `DAGResProof` of width `≤ 6 * (m + 1)` and size `≤ 5 * (m * m) * 2 ^ (6 * m + 10)`,
3. Every `TreeResProof` has exponential size `≥ 2 ^ (2 * (m + 1) / 9 - 4)`. -/
theorem grid2_tseitin_phase_transition (m : Nat) (hm : 2 ≤ m)
    (charge : Fin (grid2Graph m).numV → Bool)
    (hodd : totalCharge (grid2Graph m) charge = true) :
    (∀ π : DAGResProof (tseitinCNF (grid2Graph m) charge), 2 * (m + 1) ≤ 9 * π.width) ∧
    (∃ π₀ : DAGResProof (tseitinCNF (grid2Graph m) charge),
      π₀.width ≤ 6 * (m + 1) ∧ π₀.size ≤ 5 * (m * m) * 2 ^ (6 * m + 10)) ∧
    (∀ t : TreeResProof (tseitinCNF (grid2Graph m) charge),
      2 ^ (2 * (m + 1) / 9 - 4) ≤ t.tree.leaves ∧
      2 ^ (2 * (m + 1) / 9 - 4) ≤ t.tree.size) := by
  have hconn : IsConnected (grid2Graph m) := grid2Graph_connected m (by omega)
  have hlb : ∀ π : DAGResProof (tseitinCNF (grid2Graph m) charge), 2 * (m + 1) ≤ 9 * π.width := by
    intro π
    have h1 := (grid2Graph_bw_bounds m hm).1
    have h2 := (tseitin_dagRes_width_ge_branchWidth (grid2Graph m) charge hconn hodd π).1
    omega
  have hub : ∃ π₀ : DAGResProof (tseitinCNF (grid2Graph m) charge),
      π₀.width ≤ 6 * (m + 1) ∧ π₀.size ≤ 5 * (m * m) * 2 ^ (6 * m + 10) :=
    stripGraph_tseitin_dagRes_linear m m charge hodd
  have htree : ∀ t : TreeResProof (tseitinCNF (grid2Graph m) charge),
      2 ^ (2 * (m + 1) / 9 - 4) ≤ t.tree.leaves ∧
      2 ^ (2 * (m + 1) / 9 - 4) ≤ t.tree.size := by
    intro t
    have hcw : cnfWidth (tseitinCNF (grid2Graph m) charge) ≤ 4 :=
      tseitinCNF_width_le (grid2Graph m) charge 4 (rectGridGraph_maxDeg_four m m)
    have hmin : ∀ t' : TreeResProof (tseitinCNF (grid2Graph m) charge),
        2 * (m + 1) / 9 ≤ treeResWidth t'.tree := fun t' => by
      obtain ⟨π', _, hπ_w⟩ := treeRes_embeds_in_dagRes t'
      have h9 := hlb π'
      omega
    have hbsw := bsw_tree_width_to_size hmin t
    have hexp : 2 * (m + 1) / 9 - 4 ≤
        2 * (m + 1) / 9 - cnfWidth (tseitinCNF (grid2Graph m) charge) :=
      Nat.sub_le_sub_left hcw _
    have hpow := Nat.pow_le_pow_right Nat.two_pos hexp
    exact ⟨Nat.le_trans hpow hbsw.1, Nat.le_trans hpow hbsw.2.1⟩
  exact ⟨hlb, hub, htree⟩

/-- **3D Grid Exponential `DAGRes` Lower Bound (`grid3_tseitin_dagRes_exp_lb`):**
On the 3D `m × m × m` grid (`N = m^3` vertices, `m ≥ 2`) with odd total charge:
1. Every `DAGResProof` has width `≥ m * m / 9 = Ω(N^{2/3})` and exponential size
   `≥ 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) = 2 ^ Ω(m) = 2 ^ Ω(N^{1/3})`.
2. Matching `tw(grid3Graph m) ≤ m^2` yields an explicit `O(N · 2 ^ (O(m^2)))` upper bound. -/
theorem grid3_tseitin_dagRes_exp_lb (m : Nat) (hm : 2 ≤ m)
    (charge : Fin (grid3Graph m).numV → Bool)
    (hodd : totalCharge (grid3Graph m) charge = true) :
    (∀ π : DAGResProof (tseitinCNF (grid3Graph m) charge),
      m * m / 9 ≤ π.width ∧
      2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ π.size) ∧
    (∃ π₀ : DAGResProof (tseitinCNF (grid3Graph m) charge),
      π₀.width ≤ 9 * (m * m + 1) ∧
      π₀.size ≤ 5 * (m * m * m) * 2 ^ (9 * m * m + 15)) := by
  have hconn : IsConnected (grid3Graph m) := grid3Graph_connected m (by omega)
  have hdeg := grid3Graph_maxDeg_six m
  have hV : 3 ≤ (grid3Graph m).numV := by
    change 3 ≤ m * m * m
    have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have h2 : 8 ≤ m * m * m := Nat.mul_le_mul h1 hm
    omega
  have hexp : ∀ S : List (Fin (grid3Graph m).numV),
      S.Nodup → (grid3Graph m).numV / 3 < S.length →
      S.length ≤ 2 * (grid3Graph m).numV / 3 → m * m / 9 ≤ (cutEdges (grid3Graph m) S).length :=
    fun S hnd hlo hhi => grid3_expansion m S hnd (Nat.le_of_lt hlo) hhi
  have hlb : ∀ π : DAGResProof (tseitinCNF (grid3Graph m) charge),
      m * m / 9 ≤ π.width ∧ 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ π.size := by
    intro π
    have hw := tseitin_width_ge_expansion (grid3Graph m) charge hconn hodd hV (m * m / 9) hexp π
    have hs := tseitin_dag_resolution_exp_lower_bound (grid3Graph m) charge hconn hodd hV
      6 (m * m / 9) hdeg hexp π
    have hnumE : 8 * (grid3Graph m).numE ≤ 24 * (m * m * m) := by
      change 8 * (3 * ((m - 1) * (m * m))) ≤ 24 * (m * m * m)
      have hle : (m - 1) * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
      have hcomm : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
      omega
    have hdiv : (m * m / 9 - 6) ^ 2 / (24 * (m * m * m)) ≤
        (m * m / 9 - 6) ^ 2 / (8 * (grid3Graph m).numE) := by
      by_cases he0 : (grid3Graph m).numE = 0
      · change 3 * ((m - 1) * (m * m)) = 0 at he0
        have hm2_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
        have hlt1 : 0 < (m - 1) * (m * m) := Nat.mul_pos (by omega) hm2_pos
        omega
      · exact Nat.div_le_div_left hnumE (by omega)
    exact ⟨hw, Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos hdiv) hs⟩
  have hub : ∃ π₀ : DAGResProof (tseitinCNF (grid3Graph m) charge),
      π₀.width ≤ 9 * (m * m + 1) ∧
      π₀.size ≤ 5 * (m * m * m) * 2 ^ (9 * m * m + 15) := by
    obtain ⟨π₀, _, hwidth, hsize⟩ :=
      bounded_treewidth_tseitin_dagRes_ub (grid3Graph m) charge hodd hdeg (grid3Graph_tw_le m)
    have hm1 : 1 ≤ m * m + 1 := by omega
    have hmax1 : max 1 (m * m + 1) = m * m + 1 := Nat.max_eq_right hm1
    rw [hmax1] at hwidth hsize
    have hw_bnd : max (3 * (6 * (m * m + 1)) / 2) 6 ≤ 9 * (m * m + 1) := by omega
    have hs_bnd : 6 + 3 * (6 * (m * m + 1)) / 2 ≤ 9 * m * m + 15 := by
      rw [Nat.mul_assoc 9 m m]; omega
    exact ⟨π₀, Nat.le_trans hwidth hw_bnd,
      Nat.le_trans hsize (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos hs_bnd))⟩
  exact ⟨hlb, hub⟩

/-! ## Section 4: Explicit Bounded-Degree Expander & `2 ^ Ω(N)` `DAGRes` Lower Bound -/

/-- Canonical list of undirected edges `(u, v)` (`u.val < v.val`, `G.adj u v = true`) of a
`SimpleGraphSpec n`. -/
def simpleGraphEdges {n : Nat} (G : SimpleGraphSpec n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).filter
    fun p => decide (p.1.val < p.2.val) && G.adj p.1 p.2

private theorem simpleGraphEdges_nodup {n : Nat} (G : SimpleGraphSpec n) :
    (simpleGraphEdges G).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩)
  · exact (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
    intro p h1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, hp⟩ := List.mem_map.mp h2
    exact hne (Prod.mk.inj hp).1.symm

private theorem mem_simpleGraphEdges {n : Nat} (G : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩

/-- Convert any `SimpleGraphSpec n` into a `TseitinGraph` on `n` vertices and
`(simpleGraphEdges G).length` undirected edges. -/
def simpleGraphToTseitin {n : Nat} (G : SimpleGraphSpec n) : TseitinGraph where
  numV := n
  numE := (simpleGraphEdges G).length
  endpoints := fun e => let es := simpleGraphEdges G; es[e.val]
  no_self_loop e := by
    let es := simpleGraphEdges G
    have hmem : es[e.val] ∈ es := List.getElem_mem e.isLt
    have hlt := ((mem_simpleGraphEdges G _).mp hmem).1
    intro heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

private theorem simpleGraphToTseitin_maxDeg {n Δ : Nat} (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) : TseitinHasMaxDeg (simpleGraphToTseitin G) Δ := by
  intro (v : Fin n)
  let es := simpleGraphEdges G
  let other : Fin (simpleGraphToTseitin G).numE → Fin n := fun e =>
    let p := es[e.val]'e.isLt
    if p.1 = v then p.2 else p.1
  have hinj : ∀ e₁ ∈ incEdges (simpleGraphToTseitin G) v,
      ∀ e₂ ∈ incEdges (simpleGraphToTseitin G) v, other e₁ = other e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hi₁ : (es[e₁.val]'e₁.isLt).1 = v ∨ (es[e₁.val]'e₁.isLt).2 = v :=
      (incEdges_mem_iff (simpleGraphToTseitin G) v e₁).mp he₁
    have hi₂ : (es[e₂.val]'e₂.isLt).1 = v ∨ (es[e₂.val]'e₂.isLt).2 = v :=
      (incEdges_mem_iff (simpleGraphToTseitin G) v e₂).mp he₂
    have hmem₁ : es[e₁.val]'e₁.isLt ∈ es := List.getElem_mem e₁.isLt
    have hmem₂ : es[e₂.val]'e₂.isLt ∈ es := List.getElem_mem e₂.isLt
    have hp₁ : (es[e₁.val]'e₁.isLt).1.val < (es[e₁.val]'e₁.isLt).2.val :=
      ((mem_simpleGraphEdges G _).mp hmem₁).1
    have hp₂ : (es[e₂.val]'e₂.isLt).1.val < (es[e₂.val]'e₂.isLt).2.val :=
      ((mem_simpleGraphEdges G _).mp hmem₂).1
    have hp_eq : es[e₁.val]'e₁.isLt = es[e₂.val]'e₂.isLt := by
      by_cases ha : (es[e₁.val]'e₁.isLt).1 = v <;> by_cases hb : (es[e₂.val]'e₂.isLt).1 = v
      · simp only [other, ha, hb, ↓reduceIte] at heq
        exact Prod.ext (ha.trans hb.symm) heq
      · simp only [other, ha, hb, ↓reduceIte] at heq
        exfalso
        have h2b : (es[e₂.val]'e₂.isLt).2 = v := by
          rcases hi₂ with h | h; exact False.elim (hb h); exact h
        have hl1 : v.val < (es[e₁.val]'e₁.isLt).2.val := by rw [← ha]; exact hp₁
        have hl2 : (es[e₂.val]'e₂.isLt).1.val < v.val := by rw [← h2b]; exact hp₂
        rw [heq] at hl1
        exact Nat.lt_asymm hl1 hl2
      · simp only [other, ha, hb, ↓reduceIte] at heq
        exfalso
        have h1b : (es[e₁.val]'e₁.isLt).2 = v := by
          rcases hi₁ with h | h; exact False.elim (ha h); exact h
        have hl1 : (es[e₁.val]'e₁.isLt).1.val < v.val := by rw [← h1b]; exact hp₁
        have hl2 : v.val < (es[e₂.val]'e₂.isLt).2.val := by rw [← hb]; exact hp₂
        rw [heq] at hl1
        exact Nat.lt_asymm hl1 hl2
      · simp only [other, ha, hb, ↓reduceIte] at heq
        have h1b : (es[e₁.val]'e₁.isLt).2 = v := by
          rcases hi₁ with h | h; exact False.elim (ha h); exact h
        have h2b : (es[e₂.val]'e₂.isLt).2 = v := by
          rcases hi₂ with h | h; exact False.elim (hb h); exact h
        exact Prod.ext heq (h1b.trans h2b.symm)
    have hidx : e₁.val = e₂.val := by
      have hgen : ∀ (xs : List (Fin n × Fin n)) {i j : Nat}
          (hi : i < xs.length) (hj : j < xs.length),
          xs.Nodup → xs[i]'hi = xs[j]'hj → i = j := by
        intro xs
        induction xs with
        | nil => intro i _ hi; cases hi
        | cons x xs ih =>
            intro i j hi hj hnd hget
            have hnd_c := List.nodup_cons.mp hnd
            cases i with
            | zero =>
                cases j with
                | zero => rfl
                | succ j' =>
                    exfalso
                    have hmem : xs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ xs :=
                      List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
                    change x = xs[j']'(Nat.lt_of_succ_lt_succ hj) at hget
                    exact hnd_c.1 (hget ▸ hmem)
            | succ i' =>
                cases j with
                | zero =>
                    exfalso
                    have hmem : xs[i']'(Nat.lt_of_succ_lt_succ hi) ∈ xs :=
                      List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
                    change xs[i']'(Nat.lt_of_succ_lt_succ hi) = x at hget
                    exact hnd_c.1 (hget ▸ hmem)
                | succ j' =>
                    exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ hi)
                      (Nat.lt_of_succ_lt_succ hj) hnd_c.2 hget)
      exact hgen es e₁.isLt e₂.isLt (simpleGraphEdges_nodup G) hp_eq
    exact Fin.ext hidx
  have hmap_nd : ((incEdges (simpleGraphToTseitin G) v).map other).Nodup := by
    rw [List.nodup_map_iff_inj_on (incEdges_nodup (simpleGraphToTseitin G) v)]
    exact hinj
  have hsub : ∀ w ∈ (incEdges (simpleGraphToTseitin G) v).map other, w ∈ nbrs G v := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    have hi : (es[e.val]'e.isLt).1 = v ∨ (es[e.val]'e.isLt).2 = v :=
      (incEdges_mem_iff (simpleGraphToTseitin G) v e).mp he
    have hadj := ((mem_simpleGraphEdges G (es[e.val]'e.isLt)).mp (List.getElem_mem e.isLt)).2
    rw [mem_nbrs_iff]
    dsimp only [other]
    split_ifs with h
    · rw [← h]; exact hadj
    · have h2 : (es[e.val]'e.isLt).2 = v := by
        rcases hi with h1 | h2; exact False.elim (h h1); exact h2
      rw [← h2, G.symm]; exact hadj
  have hle := ar_nodup_len_le _ _ hmap_nd hsub
  rw [List.length_map] at hle
  exact Nat.le_trans hle (hdeg v)

private theorem simpleGraphToTseitin_numE_le {n Δ : Nat} (G : SimpleGraphSpec n)
    (hdeg : HasMaxDeg G Δ) : (simpleGraphToTseitin G).numE ≤ Δ * n := by
  let superset : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u => (nbrs G u).map fun v => (u, v)
  have hsub : ∀ p ∈ simpleGraphEdges G, p ∈ superset := fun p hp => by
    have hadj := ((mem_simpleGraphEdges G p).mp hp).2
    exact List.mem_flatMap.mpr
      ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, (mem_nbrs_iff G p.1 p.2).mpr hadj, Prod.eta p⟩⟩
  have hle1 : (simpleGraphToTseitin G).numE ≤ superset.length :=
    ar_nodup_len_le (simpleGraphEdges G) superset (simpleGraphEdges_nodup G) hsub
  have hlen_sup : superset.length = ((List.finRange n).map fun u => (nbrs G u).length).sum := by
    dsimp only [superset]
    rw [← map_length_sum_eq_flatMap_length]
    congr 1; apply List.map_congr_left; intro u _; exact List.length_map _
  have hsum_le : ((List.finRange n).map fun u => (nbrs G u).length).sum ≤ Δ * n := by
    have h1 : ∀ u ∈ List.finRange n, (nbrs G u).length ≤ Δ := fun u _ => hdeg u
    have hgen : ∀ (us : List (Fin n)), (∀ u ∈ us, (nbrs G u).length ≤ Δ) →
        (us.map fun u => (nbrs G u).length).sum ≤ Δ * us.length := by
      intro us hus
      induction us with
      | nil => simp
      | cons u us ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have hu := hus u List.mem_cons_self
          have hrest := ih (fun w hw => hus w (List.mem_cons_of_mem _ hw))
          omega
    have hres := hgen (List.finRange n) h1
    rwa [List.length_finRange] at hres
  exact Nat.le_trans hle1 (hlen_sup ▸ hsum_le)

private theorem simpleGraphToTseitin_connected {n : Nat} (G : SimpleGraphSpec n)
    (hconn : GraphConnected G) : IsConnected (simpleGraphToTseitin G) := by
  intro (u : Fin n) (v : Fin n)
  have hreach := hconn u v
  induction hreach with
  | refl _ => exact .nil _
  | @step a b c _ hadj _ ih =>
      have hne : a ≠ b := fun heq => by
        subst heq; have hir := G.irrefl a; rw [hir] at hadj; cases hadj
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hmem : (a, b) ∈ simpleGraphEdges G :=
          (mem_simpleGraphEdges G (a, b)).mpr ⟨hlt, hadj⟩
        obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
        exact .step ⟨idx, hlt_len⟩ (Or.inl hidx) ih
      · have hadj' : G.adj b a = true := by rw [G.symm]; exact hadj
        have hmem : (b, a) ∈ simpleGraphEdges G :=
          (mem_simpleGraphEdges G (b, a)).mpr ⟨hgt, hadj'⟩
        obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
        exact .step ⟨idx, hlt_len⟩ (Or.inr hidx) ih

private theorem ar_length_filterMap_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [List.filterMap]
      cases f x <;> simp [List.length_cons] <;> omega

private theorem simpleGraphToTseitin_cutEdges_ge_extNbrs {n : Nat} (G : SimpleGraphSpec n)
    (U : List (Fin n)) :
    (extNbrs G U).length ≤ (cutEdges (simpleGraphToTseitin G) U).length := by
  let ext := extNbrs G U
  let cut := cutEdges (simpleGraphToTseitin G) U
  have hnd_ext : ext.Nodup := (List.nodup_finRange n).filter _
  let outerVert : Fin (simpleGraphToTseitin G).numE → Option (Fin n) := fun e =>
    let p1 : Fin n := ((simpleGraphToTseitin G).endpoints e).1
    let p2 : Fin n := ((simpleGraphToTseitin G).endpoints e).2
    if !memBool p1 U then some p1 else if !memBool p2 U then some p2 else none
  have hsub : ∀ w ∈ ext, w ∈ cut.filterMap outerVert := by
    intro w hw
    obtain ⟨hw_nU, u, huU, hadj⟩ := (mem_extNbrs_iff G U w).mp hw
    have hne : u ≠ w := fun heq => hw_nU (heq ▸ huU)
    have hex_e : ∃ e : Fin (simpleGraphToTseitin G).numE,
        ((simpleGraphToTseitin G).endpoints e = (u, w) ∨
         (simpleGraphToTseitin G).endpoints e = (w, u)) := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
          ((mem_simpleGraphEdges G (u, w)).mpr ⟨hlt, hadj⟩)
        exact ⟨⟨idx, hlt_len⟩, Or.inl hidx⟩
      · have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
        obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp
          ((mem_simpleGraphEdges G (w, u)).mpr ⟨hgt, hadj'⟩)
        exact ⟨⟨idx, hlt_len⟩, Or.inr hidx⟩
    obtain ⟨e, hep⟩ := hex_e
    have he_cut : e ∈ cut := (cutEdges_mem_iff (simpleGraphToTseitin G) U e).mpr (by
      rcases hep with h | h <;> rw [h] <;> dsimp only
      · exact Or.inl ⟨huU, hw_nU⟩
      · exact Or.inr ⟨hw_nU, huU⟩)
    have hout : outerVert e = some w := by
      simp only [outerVert]
      rcases hep with h | h <;> rw [h]
      · have h1 : memBool u U = true := ar_memBool_true.mpr huU
        have h2 : memBool w U = false := ar_memBool_false.mpr hw_nU
        simp [h1, h2]
      · have h2 : memBool w U = false := ar_memBool_false.mpr hw_nU
        simp [h2]
    exact List.mem_filterMap.mpr ⟨e, he_cut, hout⟩
  exact Nat.le_trans (ar_nodup_len_le ext (cut.filterMap outerVert) hnd_ext hsub)
    (ar_length_filterMap_le outerVert cut)

private theorem btree_balanced_cut (G : TseitinGraph) (hV : 3 ≤ G.numV) :
    ∀ (bt : BTree (Fin G.numV)),
      bt.leaves.Nodup →
      2 * (G.numV / 3) < bt.leaves.length →
      ∃ S : List (Fin G.numV),
        S.Nodup ∧ G.numV / 3 < S.length ∧ S.length ≤ 2 * G.numV / 3 ∧
        (cutEdges G S).length ≤ bt.carvingOrder G
  | .leaf _, _, hgt => by
      exfalso
      dsimp only [BTree.leaves, List.length_cons, List.length_nil] at hgt
      omega
  | .node l r, hnd, hgt => by
      have hnd_app : l.leaves.Nodup ∧ r.leaves.Nodup :=
        ⟨(List.nodup_append.mp hnd).1, (List.nodup_append.mp hnd).2.1⟩
      have hord_node : (cutEdges G l.leaves).length ≤ (BTree.node l r).carvingOrder G ∧
          (cutEdges G r.leaves).length ≤ (BTree.node l r).carvingOrder G ∧
          l.carvingOrder G ≤ (BTree.node l r).carvingOrder G ∧
          r.carvingOrder G ≤ (BTree.node l r).carvingOrder G :=
        (BTree.carvingOrder_le_iff G ((BTree.node l r).carvingOrder G) (.node l r)).mp (Nat.le_refl _)
      by_cases hl_le : l.leaves.length ≤ 2 * G.numV / 3
      · by_cases hl_gt : G.numV / 3 < l.leaves.length
        · exact ⟨l.leaves, hnd_app.1, hl_gt, hl_le, hord_node.1⟩
        · have hr_gt : G.numV / 3 < r.leaves.length := by
            dsimp only [BTree.leaves] at hgt; rw [List.length_append] at hgt; omega
          by_cases hr_le : r.leaves.length ≤ 2 * G.numV / 3
          · exact ⟨r.leaves, hnd_app.2, hr_gt, hr_le, hord_node.2.1⟩
          · have hr_gt2 : 2 * (G.numV / 3) < r.leaves.length := by omega
            obtain ⟨S, hS_nd, hlo, hhi, hord⟩ := btree_balanced_cut G hV r hnd_app.2 hr_gt2
            exact ⟨S, hS_nd, hlo, hhi, Nat.le_trans hord hord_node.2.2.2⟩
      · have hl_gt2 : 2 * (G.numV / 3) < l.leaves.length := by omega
        obtain ⟨S, hS_nd, hlo, hhi, hord⟩ := btree_balanced_cut G hV l hnd_app.1 hl_gt2
        exact ⟨S, hS_nd, hlo, hhi, Nat.le_trans hord hord_node.2.2.1⟩

/-- **Explicit Expander `2 ^ Ω(N)` `DAGRes` Lower Bound (`explicit_mgt_tseitin_dagRes_exp_lb`):**
For every `n ≥ 64`, `G := simpleGraphToTseitin (explicitMGTGraph n)` is connected of degree `≤ 22`
with at most `22 * n` edges, has edge-cut expansion `≥ n / 93`, `cw(G) ≥ n / 93`, and
`bw(G) ≥ n / 2046`, and every `DAGResProof` of `tseitinCNF G charge` (for odd total charge)
has width `≥ n / 93` and exponential size `≥ 2 ^ ((n / 93 - 22) ^ 2 / (176 * n))`. -/
theorem explicit_mgt_tseitin_dagRes_exp_lb (n : Nat) (hn : 64 ≤ n)
    (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true) :
    let G := simpleGraphToTseitin (explicitMGTGraph n)
    TseitinHasMaxDeg G 22 ∧
    G.numE ≤ 22 * n ∧
    n / 93 ≤ carvingWidth G ∧
    n / 2046 ≤ branchWidth (tseitinToHypergraph G) ∧
    (∀ π : DAGResProof (tseitinCNF G charge),
      n / 93 ≤ π.width ∧
      2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ π.size) := by
  intro G
  have hdeg : TseitinHasMaxDeg G 22 :=
    simpleGraphToTseitin_maxDeg (explicitMGTGraph n) (explicitMGTGraph_deg_le_22 n hn)
  have hnumE : G.numE ≤ 22 * n :=
    simpleGraphToTseitin_numE_le (explicitMGTGraph n) (explicitMGTGraph_deg_le_22 n hn)
  have hconn : IsConnected G :=
    simpleGraphToTseitin_connected (explicitMGTGraph n) (explicitMGTGraph_connected n (by omega))
  have hV : 3 ≤ G.numV := by change 3 ≤ n; omega
  have hexp_vtx := explicitMGTGraph_vertexExpander n hn
  have hexp : ∀ S : List (Fin G.numV),
      S.Nodup → G.numV / 3 < S.length → S.length ≤ 2 * G.numV / 3 →
      n / 93 ≤ (cutEdges G S).length := by
    intro S hS_nd hlo hhi
    let S' : List (Fin n) := S
    have hS'_nd : S'.Nodup := hS_nd
    have hlo' : n / 3 < S'.length := hlo
    have hhi' : S'.length ≤ 2 * n / 3 := hhi
    by_cases hhalf : S'.length ≤ n / 2
    · have hS1 : 1 ≤ S'.length := by omega
      have hex : S'.length ≤ 31 * (extNbrs (explicitMGTGraph n) S').length :=
        hexp_vtx S' hS'_nd hS1 hhalf
      have hcut : (extNbrs (explicitMGTGraph n) S').length ≤ (cutEdges G S').length :=
        simpleGraphToTseitin_cutEdges_ge_extNbrs (explicitMGTGraph n) S'
      have h93 : n / 3 ≤ 31 * (cutEdges G S').length := by
        have hle1 : n / 3 ≤ S'.length := Nat.le_of_lt hlo'
        have hle2 : 31 * (extNbrs (explicitMGTGraph n) S').length ≤ 31 * (cutEdges G S').length :=
          Nat.mul_le_mul_left 31 hcut
        exact Nat.le_trans hle1 (Nat.le_trans hex hle2)
      have hdiv : (n / 3) / 31 ≤ (cutEdges G S').length := by
        have := Nat.div_le_div_right (c := 31) h93
        rwa [Nat.mul_div_right _ (by decide)] at this
      rwa [Nat.div_div_eq_div_mul] at hdiv
    · let S_c : List (Fin n) := (List.finRange n).filter fun v => !memBool v S'
      have hSc_nd : S_c.Nodup := (List.nodup_finRange n).filter _
      have hsum_len : S'.length + S_c.length = n := by
        have h1 : ((List.finRange n).filter fun v => memBool v S').length + S_c.length = n := by
          simpa [S_c, List.length_finRange] using
            list_filter_add_not_length (List.finRange n) (fun v => memBool v S')
        have hperm : ((List.finRange n).filter fun v => memBool v S').length = S'.length := by
          let S_pos : List (Fin n) := (List.finRange n).filter fun v => memBool v S'
          have a1 : S_pos.length ≤ S'.length :=
            ar_nodup_len_le S_pos S' ((List.nodup_finRange n).filter _) fun v hv => by
              simp only [S_pos, List.mem_filter] at hv
              exact ar_memBool_true.mp hv.2
          have a2 : S'.length ≤ S_pos.length :=
            ar_nodup_len_le S' S_pos hS'_nd fun v hv => by
              simp only [S_pos, List.mem_filter, List.mem_finRange, true_and]
              exact ar_memBool_true.mpr hv
          exact Nat.le_antisymm a1 a2
        omega
      have hSc1 : 1 ≤ S_c.length := by omega
      have hSchalf : S_c.length ≤ n / 2 := by omega
      have hex : S_c.length ≤ 31 * (extNbrs (explicitMGTGraph n) S_c).length :=
        hexp_vtx S_c hSc_nd hSc1 hSchalf
      have hcut : (extNbrs (explicitMGTGraph n) S_c).length ≤ (cutEdges G S_c).length :=
        simpleGraphToTseitin_cutEdges_ge_extNbrs (explicitMGTGraph n) S_c
      have heq_cut : (cutEdges G S_c).length = (cutEdges G S').length := by
        have heqv : ∀ v : Fin n, v ∈ S_c ↔ v ∉ S' := fun v => by
          simp only [S_c, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
            ar_memBool_false]
        have h1 : (cutEdges G S_c).length ≤ (cutEdges G S').length := by
          refine ar_nodup_len_le _ _ (cutEdges_nodup G S_c) fun e he => ?_
          rcases (cutEdges_mem_iff G S_c e).mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (cutEdges_mem_iff G S' e).mpr
              (Or.inr ⟨(heqv _).mp ha, Classical.byContradiction fun h => hb ((heqv _).mpr h)⟩)
          · exact (cutEdges_mem_iff G S' e).mpr
              (Or.inl ⟨Classical.byContradiction fun h => ha ((heqv _).mpr h), (heqv _).mp hb⟩)
        have h2 : (cutEdges G S').length ≤ (cutEdges G S_c).length := by
          refine ar_nodup_len_le _ _ (cutEdges_nodup G S') fun e he => ?_
          rcases (cutEdges_mem_iff G S' e).mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (cutEdges_mem_iff G S_c e).mpr
              (Or.inr ⟨fun h => (heqv _).mp h ha, (heqv _).mpr hb⟩)
          · exact (cutEdges_mem_iff G S_c e).mpr
              (Or.inl ⟨(heqv _).mpr ha, fun h => (heqv _).mp h hb⟩)
        omega
      have h93 : n / 3 ≤ 31 * (cutEdges G S').length := by
        have hle1 : n / 3 ≤ S_c.length := by omega
        have hle2 : 31 * (extNbrs (explicitMGTGraph n) S_c).length ≤ 31 * (cutEdges G S').length := by
          rw [← heq_cut]
          exact Nat.mul_le_mul_left 31 hcut
        exact Nat.le_trans hle1 (Nat.le_trans hex hle2)
      have hdiv : (n / 3) / 31 ≤ (cutEdges G S').length := by
        have := Nat.div_le_div_right (c := 31) h93
        rwa [Nat.mul_div_right _ (by decide)] at this
      rwa [Nat.div_div_eq_div_mul] at hdiv
  have hcw_ge : n / 93 ≤ carvingWidth G := by
    classical
    have hcw_ex : HasCarvingWidth G (carvingWidth G) :=
      Nat.find_spec (⟨G.numE, trivialCarvingDecomp G, trivialCarvingDecomp_width_le G⟩ :
        ∃ w : Nat, HasCarvingWidth G w)
    obtain ⟨cd, hcd_w⟩ := hcw_ex
    cases htree : cd.tree with
    | none =>
        have h0 : G.numV = 0 := cd.empty_iff.mp htree
        change n = 0 at h0
        omega
    | some t =>
        have hnd : t.leaves.Nodup := by
          obtain ⟨t_opt, _, hnd_m, _⟩ := cd
          dsimp only at htree hnd_m; subst htree; exact hnd_m
        have hcov : ∀ v : Fin G.numV, v ∈ t.leaves := by
          intro v
          obtain ⟨t_opt, _, _, hcov_m⟩ := cd
          dsimp only at htree hcov_m; subst htree; exact hcov_m v
        have hlen_t : t.leaves.length = G.numV := by
          have a1 := ar_nodup_len_le t.leaves (List.finRange G.numV) hnd (fun v _ => List.mem_finRange v)
          have a2 := ar_nodup_len_le (List.finRange G.numV) t.leaves (List.nodup_finRange G.numV)
            (fun v _ => hcov v)
          rw [List.length_finRange] at a1 a2; omega
        obtain ⟨S, hS_nd, hlo, hhi, hord⟩ := btree_balanced_cut G hV t hnd (by rw [hlen_t]; omega)
        have hcut := hexp S hS_nd hlo hhi
        have hcd_eq : cd.width = t.carvingOrder G := by dsimp only [CarvingDecomp.width]; rw [htree]
        omega
  have hbw_ge : n / 2046 ≤ branchWidth (tseitinToHypergraph G) := by
    have hbw_pos : 1 ≤ branchWidth (tseitinToHypergraph G) := by
      have hbw_ex := hasBranchWidth_branchWidth (tseitinToHypergraph G)
      obtain ⟨bd, hbd_w⟩ := hbw_ex
      have he_ge2 : 2 ≤ G.numE := by
        have w01 := hconn ⟨0, by change 0 < n; omega⟩ ⟨1, by change 1 < n; omega⟩
        cases w01 with
        | step e₁ _ _ =>
            let a₁ := (G.endpoints e₁).1.val
            let b₁ := (G.endpoints e₁).2.val
            let k : Nat := if a₁ ≠ 0 ∧ b₁ ≠ 0 then 0 else if a₁ ≠ 1 ∧ b₁ ≠ 1 then 1 else 2
            have hk_lt : k < G.numV := by
              change k < n
              dsimp only [k]; split_ifs <;> omega
            have hk_ne1 : a₁ ≠ k ∧ b₁ ≠ k := by
              dsimp only [k]; split_ifs <;> omega
            let vk : Fin G.numV := ⟨k, hk_lt⟩
            have hnot_eq : ¬((G.endpoints e₁).1 = vk ∨ (G.endpoints e₁).2 = vk) := by
              rintro (h | h)
              · exact hk_ne1.1 (congrArg Fin.val h)
              · exact hk_ne1.2 (congrArg Fin.val h)
            have hstep_ex : ∀ {u v : Fin G.numV}, u ≠ v → Walk G u v →
                ∃ e₂ : Fin G.numE, (G.endpoints e₂).1 = v ∨ (G.endpoints e₂).2 = v := by
              intro u v huv hwlk
              induction hwlk with
              | nil _ => exact False.elim (huv rfl)
              | @step a m b e_s he_s _ ih =>
                  by_cases hm : m = b
                  · refine ⟨e_s, ?_⟩
                    rcases he_s with h | h <;> rw [h, hm] <;> simp
                  · exact ih hm
            have hex2 : ∃ e₂ : Fin G.numE, (G.endpoints e₂).1 = vk ∨ (G.endpoints e₂).2 = vk := by
              by_cases h0k : (⟨0, by change 0 < n; omega⟩ : Fin G.numV) = vk
              · exact hstep_ex (fun h => by have := congrArg Fin.val (h.trans h0k.symm); simp at this)
                  (hconn ⟨1, by change 1 < n; omega⟩ vk)
              · exact hstep_ex h0k (hconn ⟨0, by change 0 < n; omega⟩ vk)
            obtain ⟨e₂, he₂⟩ := hex2
            have hne : e₁ ≠ e₂ := fun heq => hnot_eq (heq ▸ he₂)
            have he_nd : [e₁, e₂].Nodup :=
              List.nodup_cons.mpr ⟨fun h => hne (List.mem_singleton.mp h), List.nodup_singleton e₂⟩
            have := ar_nodup_len_le [e₁, e₂] (List.finRange G.numE) he_nd (fun x _ => List.mem_finRange x)
            rwa [List.length_finRange] at this
      have hbw1 : 1 ≤ bd.width := by
        cases hbt : bd.tree with
        | none =>
            have h0 := bd.empty_iff.mp hbt
            change G.numE = 0 at h0
            omega
        | some bt =>
            cases bt with
            | leaf e₀ =>
                have hcov : ∀ e : Fin (tseitinToHypergraph G).numE, e ∈ [e₀] := by
                  obtain ⟨to', _, _, hcv⟩ := bd; dsimp only at hbt hcv; subst hbt; exact hcv
                have hle := ar_nodup_len_le (List.finRange (tseitinToHypergraph G).numE) [e₀]
                  (List.nodup_finRange _) (fun e _ => hcov e)
                rw [List.length_finRange, List.length_singleton] at hle
                change G.numE ≤ 1 at hle
                omega
            | node l r =>
                have hnd_lr : (l.leaves ++ r.leaves).Nodup := by
                  obtain ⟨to', _, hnd', _⟩ := bd; dsimp only at hbt hnd'; subst hbt; exact hnd'
                have hcov_lr : ∀ e : Fin G.numE, e ∈ l.leaves ++ r.leaves := by
                  obtain ⟨to', _, _, hcv⟩ := bd; dsimp only at hbt hcv; subst hbt; exact hcv
                obtain ⟨eL, heL⟩ := List.exists_mem_of_ne_nil l.leaves l.leaves_ne_nil
                obtain ⟨eR, heR⟩ := List.exists_mem_of_ne_nil r.leaves r.leaves_ne_nil
                have hwalk : ∀ {u v : Fin G.numV}, Walk G u v →
                    (∃ e ∈ l.leaves, (G.endpoints e).1 = u ∨ (G.endpoints e).2 = u) →
                    (∃ e ∈ r.leaves, (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) →
                    ∃ w : Fin G.numV,
                      (∃ e ∈ l.leaves, (G.endpoints e).1 = w ∨ (G.endpoints e).2 = w) ∧
                      (∃ e ∈ r.leaves, (G.endpoints e).1 = w ∨ (G.endpoints e).2 = w) := by
                  intro u v hwlk huL hvR
                  induction hwlk with
                  | nil _ => exact ⟨_, huL, hvR⟩
                  | @step a m b e_s he_s _ ih =>
                      by_cases hmL : e_s ∈ l.leaves
                      · exact ih ⟨e_s, hmL, by rcases he_s with h | h <;> rw [h] <;> simp⟩ hvR
                      · have hmR : e_s ∈ r.leaves := by
                          rcases List.mem_append.mp (hcov_lr e_s) with h | h
                          · exact False.elim (hmL h)
                          · exact h
                        exact ⟨a, huL, e_s, hmR, by rcases he_s with h | h <;> rw [h] <;> simp⟩
                obtain ⟨w, ⟨e1, he1L, hinc1⟩, ⟨e2, he2R, hinc2⟩⟩ :=
                  hwalk (hconn (G.endpoints eL).1 (G.endpoints eR).1)
                    ⟨eL, heL, Or.inl rfl⟩ ⟨eR, heR, Or.inl rfl⟩
                let wH : Fin (tseitinToHypergraph G).numV := w
                have hw_bdy : wH ∈ cutBoundary (tseitinToHypergraph G) l.leaves := by
                  rw [mem_cutBoundary_iff]
                  refine ⟨⟨e1, he1L, ?_⟩, ⟨e2, ?_, ?_⟩⟩
                  · simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq]
                    exact hinc1
                  · intro h2L
                    exact (List.nodup_append.mp hnd_lr).2.2 e2 h2L e2 he2R rfl
                  · simp only [tseitinToHypergraph, Bool.or_eq_true, decide_eq_true_eq]
                    exact hinc2
                have hpos_cut : 1 ≤ cutOrder (tseitinToHypergraph G) l.leaves :=
                  List.length_pos_of_mem hw_bdy
                have hbd_le : cutOrder (tseitinToHypergraph G) l.leaves ≤ bd.width := by
                  dsimp only [BranchDecomp.width]
                  rw [hbt]
                  exact ((BTree.internalOrder_le_iff _ _ (.node l r)).mp (Nat.le_refl _)).1
                exact Nat.le_trans hpos_cut hbd_le
      omega
    have hsand := (bw_cw_sandwich G hdeg).2
    have hmax : max 1 (branchWidth (tseitinToHypergraph G)) = branchWidth (tseitinToHypergraph G) :=
      Nat.max_eq_right hbw_pos
    rw [hmax] at hsand
    have hmul : n / 93 ≤ 22 * branchWidth (tseitinToHypergraph G) :=
      Nat.le_trans hcw_ge hsand
    have hdiv : (n / 93) / 22 ≤ branchWidth (tseitinToHypergraph G) := by
      have := Nat.div_le_div_right (c := 22) hmul
      rwa [Nat.mul_div_right _ (by decide)] at this
    rwa [Nat.div_div_eq_div_mul] at hdiv
  refine ⟨hdeg, hnumE, hcw_ge, hbw_ge, fun π => ?_⟩
  have hw := tseitin_width_ge_expansion G charge hconn hodd hV (n / 93) hexp π
  have hs := tseitin_dag_resolution_exp_lower_bound G charge hconn hodd hV 22 (n / 93) hdeg hexp π
  have he_pos : 0 < G.numE := by
    have hwlk := hconn ⟨0, by change 0 < n; omega⟩ ⟨1, by change 1 < n; omega⟩
    cases hwlk with
    | step e _ _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt
  have h8 : 8 * G.numE ≤ 176 * n := by omega
  have hdiv : (n / 93 - 22) ^ 2 / (176 * n) ≤ (n / 93 - 22) ^ 2 / (8 * G.numE) :=
    Nat.div_le_div_left h8 (by omega)
  exact ⟨hw, Nat.le_trans (Nat.pow_le_pow_right Nat.two_pos hdiv) hs⟩

end PNP.AlekhnovichRazborovTseitinWidthLB
