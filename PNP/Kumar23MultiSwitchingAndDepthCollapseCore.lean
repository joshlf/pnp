/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14CircuitCollapseCore
import PNP.Kumar23GC0AndLTFBalanceCore
import PNP.Kumar23SingleSwitchingBase

/-!
# Kumar (2023) `GC⁰(k)` Multi-Switching Lemma & Iterative Depth-`d` Collapse

This module proves the bounded-repetition `GC⁰(k)` Multi-Switching Lemma and iterative depth-`d`
collapse theorem from Vinayak M. Kumar (*"Tight Correlation Bounds for Circuits Between AC⁰ and
TC⁰"*, CCC 2023, `https://doi.org/10.4230/LIPIcs.CCC.2023.18`, `ECCC TR23-045`) and Xin Lyu
(*CCC 2022*, `https://doi.org/10.4230/LIPIcs.CCC.2022.34`), building on `Kumar23SingleSwitchingBase`:

1. **`Lyu '22` Multi-Switching & `[KUM23-E5]` `Thm 28` / `Thm 56` (`Section 1`):**
   - `HasGC0PartialDT`, `GlobalWitnessTrail`, `repairedGlobalSearcher`, `lem17_global_witness`,
     and `MultiCode` (`[m]^R ≤ m^R`, `∑_{R=1}^{⌈t/r⌉} (2^k m)^R ≤ 2 (2^k m)^{⌈t/r⌉}`) yielding
     `kumar23_multi_switching_subset` / `_rp` (`4 (2^k m)^{⌈t/r⌉} (64pw)^t ≤ 4 (2^k m)^{⌈t/r⌉} (128pw)^t`)
     and the `[P2-KUM23-E8]` round wrapper `hybrid_round_multi_switching_rp` (`p = 1/(256w)`).
2. **Iterative Depth-`d` Collapse (`[KUM23-E2]` `Thm 31` & `Cor 32`, `Section 2`):**
   - `collapseLayeredNodeToHybrid` via `hybridBaseOfDTTrees` (`Lemma 30`), `collapseStepHybrid`,
     `kumar23_thm31_depth_collapse` (`(2^u - 1)t`, `4u · 2^{-t}`), `kumar23_cor32_hybrid_collapse`,
     and `kumar23_cor32_layered_collapse` (`(4d + 1) · 2^{-⌊T/(2^d-1)⌋} 2^k`, `1 ≤ k`, `2 ≤ d`).
-/

namespace PNP.Kumar23MultiSwitchingAndDepthCollapseCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Kumar23GC0AndLTFBalanceCore
open PNP.Kumar23SingleSwitchingBase

/-! ## Section 4: `Lyu '22` Multi-Switching & `[KUM23-E5]` `Thm 28` / `Thm 56` -/

/-- `Cs : List (CleanOrlikeGK n k)` has an `r`-partial `GC⁰` decision tree of depth `≤ t` under
`ρ` if a live-querying tree `T : DT n Unit` of depth `≤ t` leaves every `C ∈ Cs` with
`gc0CDT C (setVars ρ q.1)` depth `< r` (`HasDTDepth ≤ r - 1`) at every leaf `q`. -/
def HasGC0PartialDT {n k : Nat} (Cs : List (CleanOrlikeGK n k)) (ρ : Restr n)
    (r t : Nat) : Prop :=
  ∃ T : DT n Unit, T.depth ≤ t ∧ DT.AllLive ρ T ∧
    ∀ q ∈ T.leafPaths, ∀ C ∈ Cs, (gc0CDT C (setVars ρ q.1)).depth < r

/-- Global multi-switching partial witness trail (`Kumar '23` Def 57/59, `[KUM23-E5]`): sequence of
nonempty rounds `(i, steps, β)` across `Cs` (at least `1` round, arbitrary indices `[m]^R`). -/
inductive GlobalWitnessTrail {n k w : Nat} (Cs : List (CleanOrlikeGK n k)) :
    Restr n → List (Fin Cs.length × List (PartialStep w) × List Bool) →
    List (Fin n × Bool) → Prop where
  | single (ρ : Restr n) (i : Fin Cs.length) (steps : List (PartialStep w))
      (pairs : List (Fin n × Bool)) (β : List Bool) :
      PartialWitnessTrail (Cs[i.val]'i.isLt) ρ 0 steps pairs →
      1 ≤ (steps.map (fun st => st.pos.length)).sum →
      β.length = (pairs.map Prod.fst).length →
      GlobalWitnessTrail Cs ρ [(i, steps, β)] pairs
  | cons (ρ : Restr n) (i : Fin Cs.length) (steps : List (PartialStep w))
      (pairs : List (Fin n × Bool)) (β : List Bool)
      (rest : List (Fin Cs.length × List (PartialStep w) × List Bool))
      (pairsRest : List (Fin n × Bool)) :
      PartialWitnessTrail (Cs[i.val]'i.isLt) ρ 0 steps pairs →
      1 ≤ (steps.map (fun st => st.pos.length)).sum →
      β.length = (pairs.map Prod.fst).length →
      GlobalWitnessTrail Cs (setVars ρ ((pairs.map Prod.fst).zip β)) rest pairsRest →
      GlobalWitnessTrail Cs ρ ((i, steps, β) :: rest) (pairs ++ pairsRest)

/-- Repaired Algorithm 4 (`repairedGlobalSearcher`): runs `repairedWitnessSearcherAux` across each
round in sequence, overwriting `curZ` on the discovered variables with `β`. -/
def repairedGlobalSearcherAux {n k w : Nat} (Cs : List (CleanOrlikeGK n k)) :
    List (Fin Cs.length × List (PartialStep w) × List Bool) →
    (Fin n → Bool) → Finset (Fin n) → Option (Finset (Fin n))
  | [], _, acc => some acc
  | (i, steps, β) :: rest, curZ, acc =>
      match repairedWitnessSearcherAux (Cs[i.val]'i.isLt) steps 0 curZ acc with
      | none => none
      | some (vs, acc') =>
          repairedGlobalSearcherAux Cs rest (setBoolVars curZ (vs.zip β)) acc'

/-- Top-level global witness searcher starting with `acc = ∅`. -/
def repairedGlobalSearcher {n k w : Nat} (Cs : List (CleanOrlikeGK n k))
    (rounds : List (Fin Cs.length × List (PartialStep w) × List Bool)) (z : Fin n → Bool) :
    Option (Finset (Fin n)) :=
  repairedGlobalSearcherAux Cs rounds z ∅

private theorem repairedGlobalSearcherAux_card {n k w : Nat} (Cs : List (CleanOrlikeGK n k)) :
    ∀ (rounds : List (Fin Cs.length × List (PartialStep w) × List Bool))
      (curZ : Fin n → Bool) (acc finVars : Finset (Fin n)),
      repairedGlobalSearcherAux Cs rounds curZ acc = some finVars →
      finVars.card = acc.card +
        (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum
  | [], _, acc, finVars, h => by
      simp only [repairedGlobalSearcherAux, Option.some.injEq] at h
      subst h; simp
  | (i, steps, β) :: rest, curZ, acc, finVars, h => by
      simp only [repairedGlobalSearcherAux] at h
      cases hsub : repairedWitnessSearcherAux (Cs[i.val]'i.isLt) steps 0 curZ acc with
      | none => rw [hsub] at h; cases h
      | some p =>
          rw [hsub] at h
          have hsp := repairedWitnessSearcherAux_spec (Cs[i.val]'i.isLt) steps 0 curZ acc
            p.1 p.2 hsub
          have ih := repairedGlobalSearcherAux_card Cs rest (setBoolVars curZ (p.1.zip β))
            p.2 finVars h
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem repairedGlobalSearcher_card {n k w : Nat} (Cs : List (CleanOrlikeGK n k))
    (rounds : List (Fin Cs.length × List (PartialStep w) × List Bool))
    (z : Fin n → Bool) (I' : Finset (Fin n)) :
    repairedGlobalSearcher Cs rounds z = some I' →
    I'.card = (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum := by
  intro h
  have hc := repairedGlobalSearcherAux_card Cs rounds z ∅ I' h
  simpa using hc

private theorem globalWitnessTrail_spec {n k w : Nat} (Cs : List (CleanOrlikeGK n k))
    (hclean : ∀ C ∈ Cs, C.IsClean) :
    ∀ (ρ : Restr n) (rounds : List (Fin Cs.length × List (PartialStep w) × List Bool))
      (pairs : List (Fin n × Bool)),
      GlobalWitnessTrail Cs ρ rounds pairs →
      (∀ q ∈ pairs, ρ q.1 = none) ∧
      (pairs.map Prod.fst).Nodup ∧
      (pairs.map Prod.fst).length =
        (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum ∧
      (∀ r ∈ rounds,
        1 ≤ (r.2.1.map (fun st => st.pos.length)).sum ∧
        r.2.2.length = (r.2.1.map (fun st => st.pos.length)).sum) ∧
      (∀ (accVars : Finset (Fin n)),
        (∀ v ∈ accVars, ρ v ≠ none) →
        ∀ (y : Fin n → Bool), (∀ q ∈ pairs, y q.1 = q.2) →
          repairedGlobalSearcherAux Cs rounds (applyRestr ρ y) accVars =
            some (accVars ∪ (pairs.map Prod.fst).toFinset)) := by
  intro ρ rounds pairs htr
  induction htr with
  | single ρ i steps pairs β hpw h1 hblen =>
      have hsp := partialWitnessTrail_spec (Cs[i.val]'i.isLt)
        (hclean _ (List.getElem_mem i.isLt)) steps ρ 0 pairs hpw
      refine ⟨hsp.1, hsp.2.1, ?_, ?_, fun accVars hacc y hy => ?_⟩
      · simpa using hsp.2.2.1
      · intro r hr; rw [List.mem_singleton.mp hr]; exact ⟨h1, by rw [hblen, hsp.2.2.1]⟩
      · have hrun := hsp.2.2.2 accVars hacc y hy
        simp [repairedGlobalSearcherAux, hrun]
  | cons ρ i steps pairs β rest pairsRest hpw h1 hblen hrest ih =>
      rcases ih with ⟨hnone_r, hnd_r, hlen_r, hmem_r, hrun_r⟩
      have hsp := partialWitnessTrail_spec (Cs[i.val]'i.isLt)
        (hclean _ (List.getElem_mem i.isLt)) steps ρ 0 pairs hpw
      let vars := pairs.map Prod.fst
      have hlen_zip : vars.length = β.length := hblen.symm
      have hdisj : ∀ v ∈ pairsRest.map Prod.fst, v ∉ vars := by
        intro v hv hvin
        rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
        have hnr := hnone_r p hp
        have hm : p.1 ∈ (vars.zip β).map Prod.fst := by
          rw [List.map_fst_zip hlen_zip.le]; exact hvin
        exact setVars_mem_ne_none ρ (vars.zip β) p.1 (Or.inl hm) hnr
      have hnone_rec_ρ : ∀ q ∈ pairsRest, ρ q.1 = none := by
        intro q hq
        have hnr := hnone_r q hq
        have hni : ∀ p ∈ vars.zip β, p.1 ≠ q.1 := by
          intro p hp hpq
          have hpm : p.1 ∈ vars := by
            have := List.mem_map_of_mem (f := Prod.fst) hp
            rwa [List.map_fst_zip hlen_zip.le] at this
          rw [hpq] at hpm
          exact hdisj q.1 (List.mem_map_of_mem hq) hpm
        rwa [setVars_eq_of_not_mem ρ (vars.zip β) q.1 hni] at hnr
      refine ⟨fun q hq => ?_, ?_, ?_, fun r hr => ?_, fun accVars hacc y hy => ?_⟩
      · rcases List.mem_append.mp hq with hq1 | hq2
        · exact hsp.1 q hq1
        · exact hnone_rec_ρ q hq2
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨hsp.2.1, hnd_r, fun a ha b hb heq => ?_⟩
        subst heq; exact hdisj a hb ha
      · simp only [List.map_append, List.length_append, List.map_cons, List.sum_cons]
        rw [hsp.2.2.1, hlen_r]
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨h1, by rw [hblen, hsp.2.2.1]⟩
        · exact hmem_r r hr'
      · have hrun1 := hsp.2.2.2 accVars hacc y (fun q hq => hy q (List.mem_append_left _ hq))
        have hacc_next : ∀ v ∈ accVars ∪ vars.toFinset, setVars ρ (vars.zip β) v ≠ none := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact setVars_mem_ne_none ρ (vars.zip β) v (Or.inr (hacc v hv1))
          · have hm : v ∈ (vars.zip β).map Prod.fst := by
              rw [List.map_fst_zip hlen_zip.le]; exact List.mem_toFinset.mp hv2
            exact setVars_mem_ne_none ρ (vars.zip β) v (Or.inl hm)
        have hrun2 := hrun_r (accVars ∪ vars.toFinset) hacc_next y
          (fun q hq => hy q (List.mem_append_right _ hq))
        rw [← setBoolVars_applyRestr ρ y (vars.zip β)] at hrun2
        change repairedGlobalSearcherAux Cs rest
            (setBoolVars (applyRestr ρ y) ((pairs.map Prod.fst).zip β))
            (accVars ∪ (pairs.map Prod.fst).toFinset) =
          some (accVars ∪ (pairs.map Prod.fst).toFinset ∪ (pairsRest.map Prod.fst).toFinset)
          at hrun2
        simp only [repairedGlobalSearcherAux, hrun1]
        rw [hrun2]
        simp [Finset.union_assoc]

private theorem zip_snd_of_fst_eq {α β : Type} :
    ∀ (l : List (α × β)) (xs : List α),
      l.map Prod.fst = xs → xs.zip (l.map Prod.snd) = l
  | [], [], _ => rfl
  | (_, _) :: ls, _ :: xs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      simp [zip_snd_of_fst_eq ls xs h2]

private theorem branchAll_leafPaths_mem {n : Nat} {α : Type} :
    ∀ (vars : List (Fin n)) (cont : Restr n → DT n α) (ρ : Restr n) (p : List (Fin n × Bool) × α),
      p ∈ (branchAll vars cont ρ).leafPaths →
      ∃ vals q, vals.map Prod.fst = vars ∧ q ∈ (cont (setVars ρ vals)).leafPaths ∧
        p = (vals ++ q.1, q.2)
  | [], _, _, p, hp => ⟨[], p, rfl, hp, rfl⟩
  | v :: vs, cont, ρ, p, hp => by
      simp only [branchAll, DT.leafPaths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · obtain ⟨vals, q, hfst, hq, heq⟩ :=
          branchAll_leafPaths_mem vs cont (Function.update ρ v (some false)) p' hp'
        refine ⟨(v, false) :: vals, q, by simp [hfst], ?_, by simp [heq]⟩
        simpa only [setVars_cons] using hq
      · obtain ⟨vals, q, hfst, hq, heq⟩ :=
          branchAll_leafPaths_mem vs cont (Function.update ρ v (some true)) p' hp'
        refine ⟨(v, true) :: vals, q, by simp [hfst], ?_, by simp [heq]⟩
        simpa only [setVars_cons] using hq

private theorem lem17_global_witness {n k w r : Nat} (Cs : List (CleanOrlikeGK n k))
    (hclean : ∀ C ∈ Cs, C.IsClean) (hw : ∀ C ∈ Cs, C.HasWidth w) (hr : 1 ≤ r) :
    ∀ (t : Nat) (ρ : Restr n),
      1 ≤ t →
      ¬ HasGC0PartialDT Cs ρ r t →
      ∃ (rounds : List (Fin Cs.length × List (PartialStep w) × List Bool))
        (pairs : List (Fin n × Bool)),
        GlobalWitnessTrail Cs ρ rounds pairs ∧
        1 ≤ rounds.length ∧
        rounds.length ≤ (t + r - 1) / r ∧
        t ≤ (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum ∧
        (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum ≤ t + w - 1 ∧
        ∀ round ∈ rounds, round.2.1.length ≤ (round.2.1.map (fun st => st.pos.length)).sum + k := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro ρ ht hbad
      have hdeep : ∃ i : Fin Cs.length, r ≤ (gc0CDT (Cs[i.val]'i.isLt) ρ).depth := by
        by_contra hall
        push Not at hall
        apply hbad
        refine ⟨DT.leaf (), by simp [DT.depth], trivial, fun q hq C hC => ?_⟩
        rcases List.mem_iff_getElem.mp hC with ⟨j, hj, rfl⟩
        have hq1 : q.1 = [] := congrArg Prod.fst (List.mem_singleton.mp hq)
        simpa [hq1] using hall ⟨j, hj⟩
      rcases hdeep with ⟨i, hdep⟩
      let Ci := Cs[i.val]'i.isLt
      have hCi_c : Ci.IsClean := hclean Ci (List.getElem_mem i.isLt)
      have hCi_w : Ci.HasWidth w := hw Ci (List.getElem_mem i.isLt)
      let thresh := min r t
      have hth1 : 1 ≤ thresh := le_min hr ht
      have hdep_th : thresh ≤ (gc0CDT Ci ρ).depth := le_trans (min_le_left r t) hdep
      obtain ⟨steps, pairs, htr, hlo, hhi, hzr⟩ :=
        gc0CDTAux_witness_exists Ci hCi_c hCi_w Ci.terms 0 (fun _ => false) 0 ρ thresh
          hth1 (by simp) rfl hdep_th
      let s := (steps.map (fun st => st.pos.length)).sum
      have hsp := partialWitnessTrail_spec Ci hCi_c steps ρ 0 pairs htr
      have hk_len : steps.length ≤ s + k :=
        partialStep_length_le_sum_add_k steps k (by simpa using hzr)
      have hdiv_ge1 : 1 ≤ (t + r - 1) / r := by
        rw [Nat.le_div_iff_mul_le hr, Nat.one_mul]; omega
      by_cases hdone : t ≤ s
      · let β := List.replicate (pairs.map Prod.fst).length false
        refine ⟨[(i, steps, β)], pairs,
          GlobalWitnessTrail.single ρ i steps pairs β htr (by omega) (by simp [β]),
          by simp, by simpa using hdiv_ge1, ?_, ?_, ?_⟩
        · simpa [s] using hdone
        · have hs_ub : s ≤ t + w - 1 := by
            have hth_t : thresh ≤ t := min_le_right r t
            dsimp only [s] at hhi ⊢; omega
          simpa using hs_ub
        · intro rd hrd; rw [List.mem_singleton.mp hrd]; exact hk_len
      · have hs_lt : s < t := lt_of_not_ge hdone
        have hs_ge_r : r ≤ s := by
          have : thresh = r := min_eq_left (by omega : r ≤ t)
          dsimp only [s]; omega
        let vars := pairs.map Prod.fst
        have hvars_len : vars.length = s := hsp.2.2.1
        have hbad_next : ∃ β : List Bool, β.length = s ∧
            ¬ HasGC0PartialDT Cs (setVars ρ (vars.zip β)) r (t - s) := by
          by_contra hall_good
          push Not at hall_good
          apply hbad
          have hpick_spec : ∀ vals : List (Fin n × Bool), vals.map Prod.fst = vars →
              HasGC0PartialDT Cs (setVars ρ vals) r (t - s) := by
            intro vals hv
            have hbl : (vals.map Prod.snd).length = s := by
              rw [List.length_map, ← hvars_len, ← hv, List.length_map]
            rw [← zip_snd_of_fst_eq vals vars hv]
            exact hall_good (vals.map Prod.snd) hbl
          let pick : Restr n → DT n Unit := fun ρ' =>
            if h : HasGC0PartialDT Cs ρ' r (t - s) then Classical.choose h else DT.leaf ()
          let T_comb := branchAll vars pick ρ
          refine ⟨T_comb, ?_, ?_, ?_⟩
          · have hd := branchAll_depth_le vars pick ρ (t - s) (fun vals hv => by
              have hg := hpick_spec vals hv
              dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hg)]
              exact (Classical.choose_spec hg).1)
            dsimp only [T_comb] at hd ⊢; omega
          · apply branchAll_allLive vars pick ρ hsp.2.1 (fun v hv => by
              rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩; exact hsp.1 q hq)
            intro vals hv
            have hg := hpick_spec vals hv
            dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hg)]
            exact (Classical.choose_spec hg).2.1
          · intro q hq C hC
            rcases branchAll_leafPaths_mem vars pick ρ q hq with ⟨vals, q₂, hv, hq₂, rfl⟩
            have hg := hpick_spec vals hv
            dsimp only [pick] at hq₂; rw [dite_eq_left_of_eq_true (eq_true hg)] at hq₂
            have hleaf := (Classical.choose_spec hg).2.2 q₂ hq₂ C hC
            simpa only [setVars_append] using hleaf
        rcases hbad_next with ⟨β, hβ_len, hbad'⟩
        have ht_sub : t - s < t := by omega
        obtain ⟨rest, pairsRest, htr_r, hrl1, hrl_div, hsum_lo, hsum_hi, hmem_k⟩ :=
          ih (t - s) ht_sub (setVars ρ (vars.zip β)) (by omega) hbad'
        refine ⟨(i, steps, β) :: rest, pairs ++ pairsRest,
          GlobalWitnessTrail.cons ρ i steps pairs β rest pairsRest htr (by omega)
            (hβ_len.trans hsp.2.2.1.symm) htr_r,
          by simp, ?_, ?_, ?_, ?_⟩
        · have hstep_div : (t - s + r - 1) / r + 1 ≤ (t + r - 1) / r := by
            rw [← Nat.add_div_right _ hr]
            exact Nat.div_le_div_right (by omega)
          simp only [List.length_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; dsimp only [s] at *; omega
        · simp only [List.map_cons, List.sum_cons]; dsimp only [s] at *; omega
        · intro rd hrd
          rcases List.mem_cons.mp hrd with rfl | hrd'
          · exact hk_len
          · exact hmem_k rd hrd'

private theorem list_map_eq_of_flatten_eq {α β : Type} (g : α → List β) :
    ∀ (l₁ l₂ : List α),
      l₁.map (fun x => (g x).length) = l₂.map (fun x => (g x).length) →
      (l₁.map g).flatten = (l₂.map g).flatten →
      l₁.map g = l₂.map g
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hflat => by
      simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at hlen hflat ⊢
      have happ := List.append_inj hflat hlen.1
      exact ⟨happ.1, list_map_eq_of_flatten_eq g xs ys hlen.2 happ.2⟩

/-- Exact cardinality-`(2^k * m)^R * (32 * w)^S` code space for `Kumar '23` Theorem 28/56 /
`Lyu '22` (`[KUM23-E5]` ordered tuples `[m]^R`, non-overlapping unary chunks, `2 * S + R * k` unary
bits, `w^S` positions, `2^S` assignments, `2^S` `β`-bits, `2^S` round-end markers). -/
abbrev MultiCode (S R m k w : Nat) :=
  (Fin R → Fin m) × (Fin S → Bool) × (Fin (2 * S + R * k) → Bool) ×
    (Fin S → Fin w) × (Fin S → Bool) × (Fin S → Bool)

private theorem card_multiCode (S R m k w : Nat) :
    (Fintype.card (MultiCode S R m k w) : ℚ) =
      ((2 : ℚ) ^ k * (m : ℚ)) ^ R * (32 * (w : ℚ)) ^ S := by
  simp only [MultiCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  calc
    (m : ℚ) ^ R * ((2 : ℚ) ^ S * ((2 : ℚ) ^ (2 * S + R * k) * ((w : ℚ) ^ S *
        ((2 : ℚ) ^ S * (2 : ℚ) ^ S))))
        = ((2 : ℚ) ^ (R * k) * (m : ℚ) ^ R) *
            ((2 : ℚ) ^ (2 * S) * (2 : ℚ) ^ S * (2 : ℚ) ^ S * (2 : ℚ) ^ S * (w : ℚ) ^ S) := by
          rw [pow_add]; ring
    _ = ((2 : ℚ) ^ k * (m : ℚ)) ^ R * ((32 : ℚ) ^ S * (w : ℚ) ^ S) := by
          congr 1
          · rw [Nat.mul_comm R k, pow_mul, ← mul_pow]
          · congr 1
            rw [← pow_add, ← pow_add, ← pow_add,
              show 2 * S + S + S + S = 5 * S by omega, pow_mul]
            norm_num
    _ = ((2 : ℚ) ^ k * (m : ℚ)) ^ R * (32 * (w : ℚ)) ^ S := by rw [← mul_pow]

private def padUnaryRound {w : Nat} (steps : List (PartialStep w)) (k : Nat) : List Bool :=
  let s := (steps.map (fun st => st.pos.length)).sum
  let u := encodeUnaryRunsList (steps.map (fun st => st.pos.length))
  u ++ List.replicate ((2 * s + k) - u.length) false

private theorem padUnaryRound_length {w : Nat} (steps : List (PartialStep w)) (k : Nat)
    (hk : steps.length ≤ (steps.map (fun st => st.pos.length)).sum + k) :
    (padUnaryRound steps k).length = 2 * (steps.map (fun st => st.pos.length)).sum + k := by
  simp only [padUnaryRound, List.length_append, List.length_replicate,
    encodeUnaryRunsList_length, List.length_map]
  omega

private theorem sum_sub_one_add_length (ls : List Nat) (h1 : ∀ x ∈ ls, 1 ≤ x) :
    (ls.map (· - 1)).sum + ls.length = ls.sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
      have hx := h1 x List.mem_cons_self
      have hxs := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hxs ⊢; omega

private theorem map_sub_one_add_one (ls : List Nat) (h1 : ∀ x ∈ ls, 1 ≤ x) :
    (ls.map (· - 1)).map (· + 1) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      have hx := h1 x List.mem_cons_self
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by omega, ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))⟩

private def encodeMultiRounds {S R m k w : Nat}
    (rounds : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rounds.length = R)
    (hS : (rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rounds, 1 ≤ (r.2.1.map (fun st => st.pos.length)).sum)
    (hk : ∀ r ∈ rounds, r.2.1.length ≤ (r.2.1.map (fun st => st.pos.length)).sum + k)
    (hb : ∀ r ∈ rounds, r.2.2.length = (r.2.1.map (fun st => st.pos.length)).sum) :
    MultiCode S R m k w :=
  let rSums := rounds.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)
  let endBits := encodeUnaryRunsList (rSums.map (· - 1))
  have hend_len : endBits.length = S := by
    have hs1 : (rSums.map (· - 1)).sum + rSums.length = rSums.sum :=
      sum_sub_one_add_length rSums (fun x hx => by
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact h1 r hr)
    simp only [endBits, encodeUnaryRunsList_length, List.length_map]
    change (rSums.map (· - 1)).sum + rSums.length = S
    rw [hs1]; exact hS
  let unaryBits := (rounds.map (fun r => padUnaryRound r.2.1 k)).flatten
  have hunary_len : unaryBits.length = 2 * S + R * k := by
    have hl : (rounds.map (fun r => padUnaryRound r.2.1 k)).map List.length =
        rounds.map (fun r => 2 * (r.2.1.map (fun st => st.pos.length)).sum + k) := by
      rw [List.map_map]; apply List.map_congr_left; intro r hr
      exact padUnaryRound_length r.2.1 k (hk r hr)
    have hsum2 :
        (rounds.map (fun r => 2 * (r.2.1.map (fun st => st.pos.length)).sum + k)).sum =
          2 * S + R * k := by
      have hg : ∀ (ls : List (Fin m × List (PartialStep w) × List Bool)),
          (ls.map (fun r => 2 * (r.2.1.map (fun st => st.pos.length)).sum + k)).sum =
          2 * (ls.map (fun r => (r.2.1.map (fun st => st.pos.length)).sum)).sum +
            ls.length * k := by
        intro ls; induction ls with
        | nil => simp
        | cons r rs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [hg, hS, hR]
    simp only [unaryBits, List.length_flatten, hl, hsum2]
  let flatPos := (rounds.map (fun r => (r.2.1.map PartialStep.pos).flatten)).flatten
  have hpos_len : flatPos.length = S := by
    have h1l : (rounds.map (fun r => (r.2.1.map PartialStep.pos).flatten)).map List.length =
        rSums := by
      simp [rSums, List.length_flatten, List.map_map, Function.comp_def]
    simp only [flatPos, List.length_flatten, h1l, rSums, hS]
  let flatAssign := (rounds.map (fun r => (r.2.1.map PartialStep.assign).flatten)).flatten
  have hass_len : flatAssign.length = S := by
    have h1l : (rounds.map (fun r => (r.2.1.map PartialStep.assign).flatten)).map List.length =
        rSums := by
      rw [List.map_map]; apply List.map_congr_left; intro r _
      have he : r.2.1.map (fun st => st.assign.length) =
          r.2.1.map (fun st => st.pos.length) :=
        List.map_congr_left (fun st _ => st.len_eq)
      simp [List.length_flatten, List.map_map, Function.comp_def, he]
    simp only [flatAssign, List.length_flatten, h1l, rSums, hS]
  let flatBeta := (rounds.map (fun r => r.2.2)).flatten
  have hbeta_len : flatBeta.length = S := by
    have h1l : (rounds.map (fun r => r.2.2)).map List.length = rSums := by
      rw [List.map_map]; exact List.map_congr_left (fun r hr => hb r hr)
    simp only [flatBeta, List.length_flatten, h1l, rSums, hS]
  let fsts := rounds.map Prod.fst
  ( fun j => fsts[j.val]'(by simp [fsts, hR]),
    fun i => endBits[i.val]'(by omega),
    fun i => unaryBits[i.val]'(by omega),
    fun i => flatPos[i.val]'(by omega),
    fun i => flatAssign[i.val]'(by omega),
    fun i => flatBeta[i.val]'(by omega) )

private theorem steps_eq_of_maps {w : Nat} :
    ∀ (s₁ s₂ : List (PartialStep w)),
      s₁.map PartialStep.pos = s₂.map PartialStep.pos →
      s₁.map PartialStep.assign = s₂.map PartialStep.assign →
      s₁ = s₂
  | [], [], _, _ => rfl
  | st₁ :: t₁, st₂ :: t₂, hp, ha => by
      simp only [List.map_cons, List.cons.injEq] at hp ha
      rcases hp with ⟨hp1, hp2⟩; rcases ha with ⟨ha1, ha2⟩
      cases st₁; cases st₂
      simp only at hp1 ha1
      subst hp1; subst ha1
      exact congrArg (_ :: ·) (steps_eq_of_maps t₁ t₂ hp2 ha2)
  | [], _ :: _, hp, _ => by simp at hp
  | _ :: _, [], hp, _ => by simp at hp

private theorem rounds_eq_of_components {m w : Nat} :
    ∀ (r₁ r₂ : List (Fin m × List (PartialStep w) × List Bool)),
      r₁.map Prod.fst = r₂.map Prod.fst →
      r₁.map (fun r => r.2.1.map (fun st => st.pos.length)) =
        r₂.map (fun r => r.2.1.map (fun st => st.pos.length)) →
      r₁.map (fun r => (r.2.1.map PartialStep.pos).flatten) =
        r₂.map (fun r => (r.2.1.map PartialStep.pos).flatten) →
      r₁.map (fun r => (r.2.1.map PartialStep.assign).flatten) =
        r₂.map (fun r => (r.2.1.map PartialStep.assign).flatten) →
      r₁.map (fun r => r.2.2) = r₂.map (fun r => r.2.2) →
      r₁ = r₂
  | [], [], _, _, _, _, _ => rfl
  | x :: xs, y :: ys, hfst, hlen, hpos, hass, hbeta => by
      simp only [List.map_cons, List.cons.injEq] at hfst hlen hpos hass hbeta
      rcases hfst with ⟨hfst1, hfst2⟩
      rcases hlen with ⟨hlen1, hlen2⟩
      rcases hpos with ⟨hpos1, hpos2⟩
      rcases hass with ⟨hass1, hass2⟩
      rcases hbeta with ⟨hbeta1, hbeta2⟩
      have hpos_m : x.2.1.map PartialStep.pos = y.2.1.map PartialStep.pos :=
        list_map_eq_of_flatten_eq PartialStep.pos x.2.1 y.2.1 hlen1 hpos1
      have hass_m : x.2.1.map PartialStep.assign = y.2.1.map PartialStep.assign := by
        apply list_map_eq_of_flatten_eq PartialStep.assign
        · have hx : x.2.1.map (fun st => st.assign.length) =
              x.2.1.map (fun st => st.pos.length) := List.map_congr_left (fun st _ => st.len_eq)
          have hy : y.2.1.map (fun st => st.assign.length) =
              y.2.1.map (fun st => st.pos.length) := List.map_congr_left (fun st _ => st.len_eq)
          rw [hx, hy, hlen1]
        · exact hass1
      have hsteps : x.2.1 = y.2.1 := steps_eq_of_maps x.2.1 y.2.1 hpos_m hass_m
      have hxy : x = y := by
        cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
        cases x2 with | mk x21 x22 => cases y2 with | mk y21 y22 =>
        simp only at hfst1 hsteps hbeta1
        subst hfst1; subst hsteps; subst hbeta1; rfl
      subst hxy
      exact congrArg (x :: ·) (rounds_eq_of_components xs ys hfst2 hlen2 hpos2 hass2 hbeta2)
  | [], _ :: _, hfst, _, _, _, _ => by simp at hfst
  | _ :: _, [], hfst, _, _, _, _ => by simp at hfst

private theorem encodeMultiRounds_ofFn_fst {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).1 = rd.map Prod.fst := by
  apply List.ext_getElem <;> simp [encodeMultiRounds, hR]

private theorem encodeMultiRounds_ofFn_sums {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    (decodeUnaryRunsList (List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.1)).map (· + 1) =
      rd.map (fun r => (r.2.1.map (·.pos.length)).sum) := by
  let rSums := rd.map (fun r => (r.2.1.map (·.pos.length)).sum)
  have hs1 : (rSums.map (· - 1)).sum + rSums.length = rSums.sum :=
    sum_sub_one_add_length rSums (fun x hx => by
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact h1 r hr)
  have hl : List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.1 =
      encodeUnaryRunsList (rSums.map (· - 1)) ++ List.replicate 0 false := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_append, List.length_replicate, Nat.add_zero,
        encodeUnaryRunsList_length, List.length_map]
      change S = (rSums.map (· - 1)).sum + rSums.length
      rw [hs1]; exact hS.symm
    · intro _ _ _; simp [encodeMultiRounds, rSums]
  rw [hl, decodeUnaryRunsList_encode_pad]
  exact map_sub_one_add_one rSums (fun x hx => by
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact h1 r hr)

private theorem encodeMultiRounds_ofFn_unary {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.2.1 =
      (rd.map (fun r => padUnaryRound r.2.1 k)).flatten := by
  apply List.ext_getElem
  · have hml : (rd.map (fun r => padUnaryRound r.2.1 k)).map List.length =
        rd.map (fun r => 2 * (r.2.1.map (·.pos.length)).sum + k) := by
      rw [List.map_map]; exact List.map_congr_left (fun r hr => padUnaryRound_length r.2.1 k (hk r hr))
    have hg : ∀ (ls : List (Fin m × List (PartialStep w) × List Bool)),
        (ls.map (fun r => 2 * (r.2.1.map (·.pos.length)).sum + k)).sum =
        2 * (ls.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum + ls.length * k := by
      intro ls; induction ls with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    simp only [List.length_ofFn, List.length_flatten, hml, hg, hS, hR]
  · intro _ _ _; simp [encodeMultiRounds]

private theorem encodeMultiRounds_ofFn_pos {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.2.2.1 =
      (rd.map (fun r => (r.2.1.map PartialStep.pos).flatten)).flatten := by
  apply List.ext_getElem
  · simp [List.length_flatten, List.map_map, Function.comp_def, hS]
  · intro _ _ _; simp [encodeMultiRounds]

private theorem encodeMultiRounds_ofFn_assign {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.2.2.2.1 =
      (rd.map (fun r => (r.2.1.map PartialStep.assign).flatten)).flatten := by
  apply List.ext_getElem
  · have hml : (rd.map (fun r => (r.2.1.map PartialStep.assign).flatten)).map List.length =
        rd.map (fun r => (r.2.1.map (·.pos.length)).sum) := by
      rw [List.map_map]; apply List.map_congr_left; intro r _
      have he : r.2.1.map (fun (st : PartialStep w) => st.assign.length) =
          r.2.1.map (fun st => st.pos.length) :=
        List.map_congr_left (fun st _ => st.len_eq)
      simp [List.length_flatten, List.map_map, Function.comp_def, he]
    simp only [List.length_ofFn, List.length_flatten, hml, hS]
  · intro _ _ _; simp [encodeMultiRounds]

private theorem encodeMultiRounds_ofFn_beta {S R m k w : Nat}
    (rd : List (Fin m × List (PartialStep w) × List Bool))
    (hR : rd.length = R) (hS : (rd.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1 : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum) :
    List.ofFn (encodeMultiRounds rd hR hS h1 hk hb).2.2.2.2.2 =
      (rd.map (fun r => r.2.2)).flatten := by
  apply List.ext_getElem
  · have hml : (rd.map (fun r => r.2.2)).map List.length =
        rd.map (fun r => (r.2.1.map (·.pos.length)).sum) := by
      rw [List.map_map]; exact List.map_congr_left (fun r hr => hb r hr)
    simp only [List.length_ofFn, List.length_flatten, hml, hS]
  · intro _ _ _; simp [encodeMultiRounds]

private theorem encodeMultiRounds_inj {S R m k w : Nat}
    (rd₁ rd₂ : List (Fin m × List (PartialStep w) × List Bool))
    (hR₁ : rd₁.length = R) (hS₁ : (rd₁.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1₁ : ∀ r ∈ rd₁, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk₁ : ∀ r ∈ rd₁, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb₁ : ∀ r ∈ rd₁, r.2.2.length = (r.2.1.map (·.pos.length)).sum)
    (hR₂ : rd₂.length = R) (hS₂ : (rd₂.map (fun r => (r.2.1.map (·.pos.length)).sum)).sum = S)
    (h1₂ : ∀ r ∈ rd₂, 1 ≤ (r.2.1.map (·.pos.length)).sum)
    (hk₂ : ∀ r ∈ rd₂, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
    (hb₂ : ∀ r ∈ rd₂, r.2.2.length = (r.2.1.map (·.pos.length)).sum)
    (heq : encodeMultiRounds rd₁ hR₁ hS₁ h1₁ hk₁ hb₁ =
      encodeMultiRounds rd₂ hR₂ hS₂ h1₂ hk₂ hb₂) :
    rd₁ = rd₂ := by
  have hfst : rd₁.map Prod.fst = rd₂.map Prod.fst := by
    have h := congrArg (fun c : MultiCode S R m k w => List.ofFn c.1) heq
    rwa [encodeMultiRounds_ofFn_fst, encodeMultiRounds_ofFn_fst] at h
  have hrSums :
      rd₁.map (fun r => (r.2.1.map (·.pos.length)).sum) =
      rd₂.map (fun r => (r.2.1.map (·.pos.length)).sum) := by
    have h := congrArg (fun c : MultiCode S R m k w => (decodeUnaryRunsList (List.ofFn c.2.1)).map (· + 1)) heq
    rwa [encodeMultiRounds_ofFn_sums, encodeMultiRounds_ofFn_sums] at h
  have hunary_flat :
      (rd₁.map (fun r => padUnaryRound r.2.1 k)).flatten =
      (rd₂.map (fun r => padUnaryRound r.2.1 k)).flatten := by
    have h := congrArg (fun c : MultiCode S R m k w => List.ofFn c.2.2.1) heq
    rwa [encodeMultiRounds_ofFn_unary, encodeMultiRounds_ofFn_unary] at h
  have hpad_map : rd₁.map (fun r => padUnaryRound r.2.1 k) =
      rd₂.map (fun r => padUnaryRound r.2.1 k) := by
    apply list_map_eq_of_flatten_eq
      (fun r : Fin m × List (PartialStep w) × List Bool => padUnaryRound r.2.1 k) rd₁ rd₂ _
      hunary_flat
    have h1l : rd₁.map (fun r => (padUnaryRound r.2.1 k).length) =
        (rd₁.map (fun r => (r.2.1.map (·.pos.length)).sum)).map (fun s => 2 * s + k) := by
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun r hr => padUnaryRound_length r.2.1 k (hk₁ r hr))
    have h2l : rd₂.map (fun r => (padUnaryRound r.2.1 k).length) =
        (rd₂.map (fun r => (r.2.1.map (·.pos.length)).sum)).map (fun s => 2 * s + k) := by
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun r hr => padUnaryRound_length r.2.1 k (hk₂ r hr))
    rw [h1l, h2l, hrSums]
  have hstep_lens :
      rd₁.map (fun r => r.2.1.map (fun st => st.pos.length)) =
      rd₂.map (fun r => r.2.1.map (fun st => st.pos.length)) := by
    have hm := congrArg (List.map decodeUnaryRunsList) hpad_map
    have hd : ∀ (rd : List (Fin m × List (PartialStep w) × List Bool)),
        (rd.map (fun r => padUnaryRound r.2.1 k)).map decodeUnaryRunsList =
          rd.map (fun r => r.2.1.map (fun st => st.pos.length)) := by
      intro rd; simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left; intro r _
      simpa [padUnaryRound] using decodeUnaryRunsList_encode_pad
        (r.2.1.map (fun st => st.pos.length)) _
    rwa [hd rd₁, hd rd₂] at hm
  have hpos_map :
      rd₁.map (fun r => (r.2.1.map PartialStep.pos).flatten) =
      rd₂.map (fun r => (r.2.1.map PartialStep.pos).flatten) := by
    apply list_map_eq_of_flatten_eq
      (fun r : Fin m × List (PartialStep w) × List Bool => (r.2.1.map PartialStep.pos).flatten)
    · simp only [List.length_flatten, List.map_map, Function.comp_def]; exact hrSums
    · have h := congrArg (fun c : MultiCode S R m k w => List.ofFn c.2.2.2.1) heq
      rwa [encodeMultiRounds_ofFn_pos, encodeMultiRounds_ofFn_pos] at h
  have hass_map :
      rd₁.map (fun r => (r.2.1.map PartialStep.assign).flatten) =
      rd₂.map (fun r => (r.2.1.map PartialStep.assign).flatten) := by
    apply list_map_eq_of_flatten_eq
      (fun r : Fin m × List (PartialStep w) × List Bool => (r.2.1.map PartialStep.assign).flatten)
    · simp only [List.length_flatten, List.map_map, Function.comp_def]
      have h1l : rd₁.map (fun x => (x.2.1.map (fun st => st.assign.length)).sum) =
          rd₁.map (fun x => (x.2.1.map (fun st => st.pos.length)).sum) :=
        List.map_congr_left (fun r _ => by rw [List.map_congr_left (fun st _ => st.len_eq)])
      have h2l : rd₂.map (fun x => (x.2.1.map (fun st => st.assign.length)).sum) =
          rd₂.map (fun x => (x.2.1.map (fun st => st.pos.length)).sum) :=
        List.map_congr_left (fun r _ => by rw [List.map_congr_left (fun st _ => st.len_eq)])
      rw [h1l, h2l, hrSums]
    · have h := congrArg (fun c : MultiCode S R m k w => List.ofFn c.2.2.2.2.1) heq
      rwa [encodeMultiRounds_ofFn_assign, encodeMultiRounds_ofFn_assign] at h
  have hbeta_map : rd₁.map (fun r => r.2.2) = rd₂.map (fun r => r.2.2) := by
    apply list_map_eq_of_flatten_eq
      (fun r : Fin m × List (PartialStep w) × List Bool => r.2.2)
    · have h1l : rd₁.map (fun r => r.2.2.length) =
          rd₁.map (fun r => (r.2.1.map (·.pos.length)).sum) :=
        List.map_congr_left (fun r hr => hb₁ r hr)
      have h2l : rd₂.map (fun r => r.2.2.length) =
          rd₂.map (fun r => (r.2.1.map (·.pos.length)).sum) :=
        List.map_congr_left (fun r hr => hb₂ r hr)
      rw [h1l, h2l, hrSums]
    · have h := congrArg (fun c : MultiCode S R m k w => List.ofFn c.2.2.2.2.2) heq
      rwa [encodeMultiRounds_ofFn_beta, encodeMultiRounds_ofFn_beta] at h
  exact rounds_eq_of_components rd₁ rd₂ hfst hstep_lens hpos_map hass_map hbeta_map

private theorem sum_Ico_one_pow_le {a : ℚ} (ha : 2 ≤ a) :
    ∀ M : Nat, ∑ R ∈ Finset.Ico 1 (M + 1), a ^ R ≤ 2 * a ^ M
  | 0 => by simp
  | M + 1 => by
      have ih := sum_Ico_one_pow_le ha M
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h2 : 2 * a ^ M ≤ a * a ^ M :=
        mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith) M)
      rw [pow_succ'] at *
      linarith

private theorem list_map_sum_le_length_mul {α : Type} (f : α → ℚ) (B : ℚ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ (l.length : ℚ) * B
  | [], _ => by simp
  | a :: ls, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := h a List.mem_cons_self
      have hls := list_map_sum_le_length_mul f B ls (fun z hz => h z (List.mem_cons_of_mem _ hz))
      linarith

/-- **`Kumar '23` Theorem 56 / Theorem 28 (`[KUM23-E5]` `64pw` prefactor under `128pw < 1`):**
For any clean width-`w` family `Cs` of `m = Cs.length ≥ 1` `CleanOrlikeGK n k` circuits (`1 ≤ k`),
any `1 ≤ r`, `1 ≤ t`, `t + w - 1 ≤ K`, and `128 * p * w < 1`:
`Pr_{(Λ, x) ~ D}[¬ HasGC0PartialDT Cs ρ r t] ≤ 4 * (2^k * m) ^ ⌈t/r⌉ * (64 * p * w) ^ t`. -/
theorem kumar23_multi_switching_subset_64 {n k w r t K : Nat} {p : ℚ} (hp0 : 0 ≤ p)
    (hpw : 128 * p * (w : ℚ) < 1) (D : SubsetBoundedDist n K p)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) (hK : t + w - 1 ≤ K)
    (Cs : List (CleanOrlikeGK n k)) (hm : 1 ≤ Cs.length)
    (hclean : ∀ C ∈ Cs, C.IsClean) (hw : ∀ C ∈ Cs, C.HasWidth w) :
    @subsetRestrProb n K p D (fun ρ => ¬ HasGC0PartialDT Cs ρ r t)
        (fun _ => Classical.propDecidable _) ≤
      4 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) * (64 * p * (w : ℚ)) ^ t := by
  classical
  have h64_half : 64 * p * (w : ℚ) ≤ 1 / 2 := by linarith
  by_cases hw0 : w = 0
  · subst hw0
    have hgood : ∀ ρ : Restr n, HasGC0PartialDT Cs ρ r t := by
      intro ρ; refine ⟨DT.leaf (), Nat.zero_le t, trivial, fun q hq C hC => ?_⟩
      have hnot : (gc0CDT C (setVars ρ q.1)).depth = 0 := by
        by_contra hne0
        obtain ⟨steps, _, _, hlo, hhi, _⟩ :=
          gc0CDTAux_witness_exists C (hclean C hC) (hw C hC) C.terms 0 _ 0 (setVars ρ q.1) 1
            (le_refl 1) (by simp) rfl (Nat.pos_of_ne_zero hne0)
        omega
      omega
    have hz : subsetRestrProb D (fun ρ => ¬ HasGC0PartialDT Cs ρ r t) = 0 := by
      unfold subsetRestrProb; apply Finset.sum_eq_zero; intro Λ _
      have hs0 : ∑ x : Fin n → Bool,
          (if ¬ HasGC0PartialDT Cs (restrictOfSubset Λ x) r t then (1 : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [hgood]
      rw [hs0, zero_div, mul_zero]
    rw [subsetRestrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _]
    rw [hz]; positivity
  · have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero hw0
    let Rmax := (t + r - 1) / r
    have hRmax : 1 ≤ Rmax := by rw [Nat.le_div_iff_mul_le hr, Nat.one_mul]; omega
    have hprob_at : ∀ (S R : Nat), t ≤ S → S ≤ t + w - 1 →
        ∀ rd : List (Fin Cs.length × List (PartialStep w) × List Bool),
          (rd.map (fun x => (x.2.1.map (·.pos.length)).sum)).sum = S →
          subsetRestrProb D (fun ρ => ∃ pairs, GlobalWitnessTrail Cs ρ rd pairs) ≤
            (2 * p) ^ S := by
      intro S _ _ hs_hi rd hsum
      apply decoupled_subset_prob_le hp0 D (by omega : S ≤ K) _ (repairedGlobalSearcher Cs rd)
      · intro z I' hSz
        rw [repairedGlobalSearcher_card Cs rd z I' hSz, hsum]
      · intro ρ ⟨pairs, htr⟩
        have hsp := globalWitnessTrail_spec Cs hclean ρ rd pairs htr
        let σ : Fin n → Bool := fun i =>
          match pairs.find? (fun q => decide (q.1 = i)) with
          | none => false | some q => q.2
        have hσ : ∀ q ∈ pairs, σ q.1 = q.2 := by
          intro q hq
          have hfind : pairs.find? (fun p => decide (p.1 = q.1)) = some q := by
            have hnd := hsp.2.1
            clear hsp htr hs_hi
            induction pairs with
            | nil => cases hq
            | cons a as iha =>
                simp only [List.map_cons, List.nodup_cons] at hnd
                simp only [List.find?_cons]
                rcases List.mem_cons.mp hq with rfl | hmem
                · simp
                · have hne : a.1 ≠ q.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
                  simp only [decide_eq_false hne]
                  exact iha hmem hnd.2
          simp [σ, hfind]
        refine ⟨(pairs.map Prod.fst).toFinset, σ, fun i hi => ?_, ?_, fun y hy => ?_⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
          simp [liveVars, hsp.1 q hq]
        · rw [List.toFinset_card_of_nodup hsp.2.1, hsp.2.2.1, hsum]
        · have hy' : ∀ q ∈ pairs, y q.1 = q.2 := by
            intro q hq; rw [hy q.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hq)), hσ q hq]
          have hrun := hsp.2.2.2.2 ∅ (fun _ hv => by cases hv) y hy'
          unfold repairedGlobalSearcher; rw [hrun]; simp
    let HasSR (S R : Nat) (ρ : Restr n) : Prop :=
      ∃ rd : List (Fin Cs.length × List (PartialStep w) × List Bool),
        ∃ (_ : rd.length = R) (_ : (rd.map (fun x => (x.2.1.map (·.pos.length)).sum)).sum = S)
          (_ : ∀ r ∈ rd, 1 ≤ (r.2.1.map (·.pos.length)).sum)
          (_ : ∀ r ∈ rd, r.2.1.length ≤ (r.2.1.map (·.pos.length)).sum + k)
          (_ : ∀ r ∈ rd, r.2.2.length = (r.2.1.map (·.pos.length)).sum),
          ∃ pairs, GlobalWitnessTrail Cs ρ rd pairs
    have hSR_le : ∀ S ∈ Finset.Ico t (t + w), ∀ R ∈ Finset.Ico 1 (Rmax + 1),
        subsetRestrProb D (HasSR S R) ≤
          ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (64 * p * (w : ℚ)) ^ S := by
      intro S hS_m R _
      have hs_b := Finset.mem_Ico.mp hS_m
      let Wit (c : MultiCode S R Cs.length k w) (ρ : Restr n) : Prop :=
        ∃ rd hR hS h1 hk_r hb,
          encodeMultiRounds rd hR hS h1 hk_r hb = c ∧
            ∃ pairs, GlobalWitnessTrail Cs ρ rd pairs
      have himp : ∀ ρ, HasSR S R ρ →
          ∃ c ∈ (Finset.univ : Finset (MultiCode S R Cs.length k w)).toList, Wit c ρ := by
        intro ρ ⟨rd, hR, hS, h1, hk_r, hb, htr⟩
        exact ⟨encodeMultiRounds rd hR hS h1 hk_r hb, Finset.mem_toList.mpr (Finset.mem_univ _),
          rd, hR, hS, h1, hk_r, hb, rfl, htr⟩
      have h1 := subsetRestrProb_mono D himp
      have h2 := subsetRestrProb_exists_mem_sum_le D
        (Finset.univ : Finset (MultiCode S R Cs.length k w)).toList Wit
      have hbd_c : ∀ c ∈ (Finset.univ : Finset (MultiCode S R Cs.length k w)).toList,
          subsetRestrProb D (Wit c) ≤ (2 * p) ^ S := by
        intro c _
        by_cases hex : ∃ rd hR hS h1 hk_r hb, encodeMultiRounds rd hR hS h1 hk_r hb = c
        · rcases hex with ⟨rd, hR, hS, h1, hk_r, hb, henc⟩
          have heqv : ∀ ρ, Wit c ρ → ∃ pairs, GlobalWitnessTrail Cs ρ rd pairs := by
            intro ρ ⟨rd', hR', hS', h1', hk_r', hb', henc', htr⟩
            have heq := encodeMultiRounds_inj rd' rd hR' hS' h1' hk_r' hb' hR hS h1 hk_r hb
              (henc'.trans henc.symm)
            subst heq; exact htr
          exact le_trans (subsetRestrProb_mono D heqv) (hprob_at S R hs_b.1 (by omega) rd hS)
        · have hz : subsetRestrProb D (Wit c) = 0 := by
            unfold subsetRestrProb; apply Finset.sum_eq_zero; intro Λ _
            have hs0 : ∑ x : Fin n → Bool,
                (if Wit c (restrictOfSubset Λ x) then (1 : ℚ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro x _
              have hnot : ¬ Wit c (restrictOfSubset Λ x) := fun ⟨a,b,c1,d,e,f,g,_⟩ =>
                hex ⟨a,b,c1,d,e,f,g⟩
              simp [hnot]
            rw [hs0, zero_div, mul_zero]
          rw [hz]; exact pow_nonneg (by positivity) S
      have hsum_bd :
          ((Finset.univ : Finset (MultiCode S R Cs.length k w)).toList.map
            (fun c => subsetRestrProb D (Wit c))).sum ≤
          ((Finset.univ : Finset (MultiCode S R Cs.length k w)).toList.length : ℚ) * (2 * p) ^ S :=
        list_map_sum_le_length_mul (fun c => subsetRestrProb D (Wit c)) ((2 * p) ^ S) _ hbd_c
      have hcard_c : ((Finset.univ : Finset (MultiCode S R Cs.length k w)).toList.length : ℚ) =
          ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (32 * (w : ℚ)) ^ S := by
        rw [Finset.length_toList, Finset.card_univ]; exact card_multiCode S R Cs.length k w
      have hcalc : ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (32 * (w : ℚ)) ^ S * (2 * p) ^ S =
          ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (64 * p * (w : ℚ)) ^ S := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
      exact le_trans (le_trans h1 h2) (by rw [hcard_c, hcalc] at hsum_bd; exact hsum_bd)
    let HasS (S : Nat) (ρ : Restr n) : Prop :=
      ∃ R ∈ (Finset.Ico 1 (Rmax + 1)).toList, HasSR S R ρ
    have hS_le : ∀ S ∈ Finset.Ico t (t + w),
        subsetRestrProb D (HasS S) ≤
          2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (64 * p * (w : ℚ)) ^ S := by
      intro S hS_m
      have h1 := subsetRestrProb_exists_mem_sum_le D (Finset.Ico 1 (Rmax + 1)).toList (HasSR S)
      have hsum_eq := finset_toList_map_sum_eq (Finset.Ico 1 (Rmax + 1))
        (fun R => subsetRestrProb D (HasSR S R))
      have hle_sum : ∑ R ∈ Finset.Ico 1 (Rmax + 1), subsetRestrProb D (HasSR S R) ≤
          ∑ R ∈ Finset.Ico 1 (Rmax + 1),
            ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (64 * p * (w : ℚ)) ^ S :=
        Finset.sum_le_sum (fun R hR => hSR_le S hS_m R hR)
      have ha2 : (2 : ℚ) ≤ (2 : ℚ) ^ k * (Cs.length : ℚ) := by
        have h2k : (2 : ℚ) ≤ (2 : ℚ) ^ k := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk : 2 ^ 1 ≤ 2 ^ k)
        have hm1 : (1 : ℚ) ≤ (Cs.length : ℚ) := by exact_mod_cast hm
        nlinarith
      have hgeo := sum_Ico_one_pow_le ha2 Rmax
      calc
        subsetRestrProb D (HasS S)
            ≤ ∑ R ∈ Finset.Ico 1 (Rmax + 1), subsetRestrProb D (HasSR S R) := hsum_eq ▸ h1
        _ ≤ ∑ R ∈ Finset.Ico 1 (Rmax + 1),
              ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R * (64 * p * (w : ℚ)) ^ S := hle_sum
        _ = (∑ R ∈ Finset.Ico 1 (Rmax + 1), ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ R) *
              (64 * p * (w : ℚ)) ^ S := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax) * (64 * p * (w : ℚ)) ^ S :=
              mul_le_mul_of_nonneg_right hgeo (by positivity)
        _ = 2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (64 * p * (w : ℚ)) ^ S := by ring
    have hcov : ∀ ρ, ¬ HasGC0PartialDT Cs ρ r t →
        ∃ S ∈ (Finset.Ico t (t + w)).toList, HasS S ρ := by
      intro ρ hbad
      obtain ⟨rd, pairs, htr, hR1, hR_ub, hsum_lo, hsum_hi, hk_bd⟩ :=
        lem17_global_witness Cs hclean hw hr t ρ ht hbad
      have hsp := globalWitnessTrail_spec Cs hclean ρ rd pairs htr
      let S := (rd.map (fun x => (x.2.1.map (·.pos.length)).sum)).sum
      exact ⟨S, Finset.mem_toList.mpr (Finset.mem_Ico.mpr ⟨hsum_lo, by omega⟩),
        rd.length, Finset.mem_toList.mpr (Finset.mem_Ico.mpr ⟨hR1, by omega⟩),
        rd, rfl, rfl, (fun x hx => (hsp.2.2.2.1 x hx).1), hk_bd,
        (fun x hx => (hsp.2.2.2.1 x hx).2), pairs, htr⟩
    have h1 := subsetRestrProb_mono D hcov
    have h2 := subsetRestrProb_exists_mem_sum_le D (Finset.Ico t (t + w)).toList HasS
    have hsum_eq := finset_toList_map_sum_eq (Finset.Ico t (t + w))
      (fun S => subsetRestrProb D (HasS S))
    have hsum_le : ∑ S ∈ Finset.Ico t (t + w), subsetRestrProb D (HasS S) ≤
        ∑ S ∈ Finset.Ico t (t + w),
          2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (64 * p * (w : ℚ)) ^ S :=
      Finset.sum_le_sum (fun S hS => hS_le S hS)
    have hgeo := sum_geom_Ico_le_two_mul (by positivity : 0 ≤ 64 * p * (w : ℚ)) h64_half t w
    rw [subsetRestrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _]
    calc
      subsetRestrProb D (fun ρ => ¬ HasGC0PartialDT Cs ρ r t)
          ≤ ∑ S ∈ Finset.Ico t (t + w), subsetRestrProb D (HasS S) := hsum_eq ▸ le_trans h1 h2
      _ ≤ ∑ S ∈ Finset.Ico t (t + w),
            2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (64 * p * (w : ℚ)) ^ S := hsum_le
      _ = 2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax *
            (∑ S ∈ Finset.Ico t (t + w), (64 * p * (w : ℚ)) ^ S) := by rw [Finset.mul_sum]
      _ ≤ 2 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (2 * (64 * p * (w : ℚ)) ^ t) :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 4 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ Rmax * (64 * p * (w : ℚ)) ^ t := by ring

/-- **`Kumar '23` Theorem 56 / Theorem 28 (`[KUM23-E5]` unconditional `128pw` form):**
For all `p ≥ 0`, `1 ≤ k`, `1 ≤ r`, `1 ≤ t`, `t + w - 1 ≤ K`, `1 ≤ Cs.length`,
`Pr[¬ HasGC0PartialDT Cs ρ r t] ≤ 4 * (2^k * m) ^ ⌈t/r⌉ * (128 * p * w) ^ t`. -/
theorem kumar23_multi_switching_subset {n k w r t K : Nat} {p : ℚ} (hp0 : 0 ≤ p)
    (D : SubsetBoundedDist n K p) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) (hK : t + w - 1 ≤ K)
    (Cs : List (CleanOrlikeGK n k)) (hm : 1 ≤ Cs.length)
    (hclean : ∀ C ∈ Cs, C.IsClean) (hw : ∀ C ∈ Cs, C.HasWidth w) :
    @subsetRestrProb n K p D (fun ρ => ¬ HasGC0PartialDT Cs ρ r t)
        (fun _ => Classical.propDecidable _) ≤
      4 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) * (128 * p * (w : ℚ)) ^ t := by
  classical
  rw [subsetRestrProb_congr_decidable D _ (fun _ => Classical.propDecidable _) _]
  by_cases hpw : 1 ≤ 128 * p * (w : ℚ)
  · have h1 : (1 : ℚ) ≤ (128 * p * (w : ℚ)) ^ t := one_le_pow₀ hpw
    have h2 : (1 : ℚ) ≤ ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) := by
      apply one_le_pow₀
      have : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
      have : (1 : ℚ) ≤ (Cs.length : ℚ) := by exact_mod_cast hm
      nlinarith
    exact le_trans (subsetRestrProb_le_one D _) (by nlinarith)
  · have h64 := kumar23_multi_switching_subset_64 hp0 (lt_of_not_ge hpw) D hk hr ht hK
      Cs hm hclean hw
    rw [subsetRestrProb_congr_decidable D _ (fun _ => Classical.propDecidable _) _] at h64
    refine le_trans h64 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpw_nn : 0 ≤ p * (w : ℚ) := mul_nonneg hp0 (Nat.cast_nonneg w)
    exact pow_le_pow_left₀ (by positivity) (by linarith) t

/-- Specialization of `kumar23_multi_switching_subset` to `restrProb p` (`R_p`). -/
theorem kumar23_multi_switching_rp {n k w r t : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (Cs : List (CleanOrlikeGK n k)) (hm : 1 ≤ Cs.length)
    (hclean : ∀ C ∈ Cs, C.IsClean) (hw : ∀ C ∈ Cs, C.HasWidth w) :
    @restrProb n p (fun ρ => ¬ HasGC0PartialDT Cs ρ r t) (fun _ => Classical.propDecidable _) ≤
      4 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) * (128 * p * (w : ℚ)) ^ t := by
  classical
  rw [restrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _,
    ← subsetRestrProb_rp_eq hp0 hp1 (K := t + w)]
  have hsub := kumar23_multi_switching_subset hp0 (rpSubsetBoundedDist n (t + w) hp0 hp1)
    hk hr ht (by omega) Cs hm hclean hw
  rwa [subsetRestrProb_congr_decidable _ _ (fun _ => Classical.propDecidable _) _] at hsub

private theorem restrProb_eq_zero_of_forall_not {n : Nat} (p : ℚ) (P : Restr n → Prop)
    (dP : DecidablePred P) (hnot : ∀ ρ, ¬ P ρ) : @restrProb n p P dP = 0 := by
  unfold restrProb; apply Finset.sum_eq_zero; intro ρ _
  exact ite_eq_right (hnot ρ)

private theorem restrProb_le_cast {n : Nat} {p p' B : ℚ} {P P' : Restr n → Prop}
    (dP : DecidablePred P) (dP' : DecidablePred P')
    (hp : p = p') (hiff : ∀ ρ, P ρ ↔ P' ρ)
    (hB : @restrProb n p' P' dP' ≤ B) : @restrProb n p P dP ≤ B := by
  subst hp
  have heq : @restrProb n p P dP = @restrProb n p P' dP' := by
    unfold restrProb; apply Finset.sum_congr rfl; intro ρ _
    cases dP ρ with
    | isFalse hnp =>
        cases dP' ρ with
        | isFalse _ => rfl
        | isTrue hp' => exact absurd ((hiff ρ).mpr hp') hnp
    | isTrue hp =>
        cases dP' ρ with
        | isFalse hnp' => exact absurd ((hiff ρ).mp hp) hnp'
        | isTrue _ => rfl
  exact heq ▸ hB

/-- Universal `[P2-KUM23-E8]` multi-switching round bound at `p = 1 / (256 * w)`,
`r = 2 * (k + Nat.log 2 m + 1)`: handles ANY `hs.length ≤ m` (including `hs = []`) and ANY `t ≥ 1`
(including `t < r` via `Thm 20` union bound), giving failure probability `≤ 4 * (1 / 2) ^ t`. -/
theorem hybrid_round_multi_switching_rp {n k m w t : Nat}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hw1 : 1 ≤ w) (ht : 1 ≤ t)
    (hs : List (HybridBaseNode n k)) (hsl : hs.length ≤ m) (hsw : ∀ h ∈ hs, h.HasWidth w) :
    let r := 2 * (k + Nat.log 2 m + 1)
    let p : ℚ := 1 / (256 * (w : ℚ))
    @restrProb n p (fun ρ => ¬ HasGC0PartialDT (hs.map toCleanOrlike) ρ r t)
        (fun _ => Classical.propDecidable _) ≤
      4 * (1 / 2 : ℚ) ^ t := by
  classical
  intro r p
  let _hm := hm
  have hw_pos : (0 : ℚ) < (w : ℚ) := Nat.cast_pos.mpr hw1
  have hwq : (1 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw1
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one (by positivity)]; linarith
  have hp128 : 128 * p * (w : ℚ) < 1 := by
    rw [show 128 * p * (w : ℚ) = 1 / 2 by dsimp only [p]; field_simp; ring]; norm_num
  have hp64 : 64 * p * (w : ℚ) = 1 / 4 := by dsimp only [p]; field_simp; ring
  by_cases hne : hs = []
  · subst hne
    have hgood : ∀ ρ : Restr n,
        ¬ ¬ HasGC0PartialDT (([] : List (HybridBaseNode n k)).map toCleanOrlike) ρ r t :=
      fun _ h => h ⟨DT.leaf (), Nat.zero_le t, trivial, fun _ _ _ hC => by simp at hC⟩
    exact le_trans (le_of_eq (restrProb_eq_zero_of_forall_not p _ _ hgood)) (by positivity)
  · have hlen1 : 1 ≤ hs.length := Nat.pos_of_ne_zero (by simpa [List.length_eq_zero_iff] using hne)
    let Cs := hs.map toCleanOrlike
    have hCs_len : 1 ≤ Cs.length := by simp [Cs, hlen1]
    have hCs_m : Cs.length ≤ m := by simp [Cs, hsl]
    have hCs_c : ∀ C ∈ Cs, C.IsClean := by
      intro C hC; rcases List.mem_map.mp hC with ⟨h, hh, rfl⟩
      exact (toCleanOrlike_spec h (hsw h hh)).2.1
    have hCs_w : ∀ C ∈ Cs, C.HasWidth w := by
      intro C hC; rcases List.mem_map.mp hC with ⟨h, hh, rfl⟩
      exact (toCleanOrlike_spec h (hsw h hh)).2.2.1
    let r₀ := k + Nat.log 2 m + 1
    have hr_eq : r = 2 * r₀ := rfl
    have hm_lt_q : (m : ℚ) * (2 : ℚ) ^ k ≤ (2 : ℚ) ^ r₀ := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hle_n : m * 2 ^ k ≤ 2 ^ r₀ := by
        calc
          m * 2 ^ k ≤ 2 ^ (Nat.log 2 m + 1) * 2 ^ k := Nat.mul_le_mul_right _ (le_of_lt hm_lt)
          _ = 2 ^ r₀ := by rw [← pow_add]; congr 1; dsimp only [r₀]; omega
      exact_mod_cast hle_n
    have hcs_q : (Cs.length : ℚ) ≤ (m : ℚ) := by exact_mod_cast hCs_m
    have hm_pow : (2 : ℚ) ^ k * (Cs.length : ℚ) ≤ (2 : ℚ) ^ r₀ := by
      calc
        (2 : ℚ) ^ k * (Cs.length : ℚ) ≤ (2 : ℚ) ^ k * (m : ℚ) :=
          mul_le_mul_of_nonneg_left hcs_q (by positivity)
        _ = (m : ℚ) * (2 : ℚ) ^ k := mul_comm _ _
        _ ≤ (2 : ℚ) ^ r₀ := hm_lt_q
    have hr1 : 1 ≤ r := by dsimp only [r, r₀]; omega
    by_cases htr : r ≤ t
    · change @restrProb n p (fun ρ => ¬ HasGC0PartialDT Cs ρ r t)
        (fun _ => Classical.propDecidable _) ≤ 4 * (1 / 2 : ℚ) ^ t
      rw [← @subsetRestrProb_rp_eq n (t + w) p hp0 hp1
        (fun ρ => ¬ HasGC0PartialDT Cs ρ r t) (fun _ => Classical.propDecidable _)]
      have h64 := kumar23_multi_switching_subset_64 hp0 hp128 (rpSubsetBoundedDist n (t + w) hp0 hp1)
        hk hr1 ht (by omega) Cs hCs_len hCs_c hCs_w
      have hdiv_le : r₀ * ((t + r - 1) / r) ≤ t := by
        have hrem := Nat.mul_div_le (t + r - 1) r
        have hmul : 2 * (r₀ * ((t + r - 1) / r)) ≤ t + r - 1 := by
          calc
            2 * (r₀ * ((t + r - 1) / r)) = r * ((t + r - 1) / r) := by dsimp only [r, r₀]; ring
            _ ≤ t + r - 1 := hrem
        have hr_d : r = 2 * r₀ := hr_eq
        omega
      have hpow_m : ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) ≤ (2 : ℚ) ^ t := by
        calc
          ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r)
              ≤ ((2 : ℚ) ^ r₀) ^ ((t + r - 1) / r) := pow_le_pow_left₀ (by positivity) hm_pow _
          _ = (2 : ℚ) ^ (r₀ * ((t + r - 1) / r)) := (pow_mul 2 r₀ _).symm
          _ ≤ (2 : ℚ) ^ t := pow_le_pow_right₀ (by norm_num) hdiv_le
      have h4_eq : (2 : ℚ) ^ t * (64 * p * (w : ℚ)) ^ t = (1 / 2 : ℚ) ^ t := by
        rw [hp64, ← mul_pow]; norm_num
      calc
        @subsetRestrProb n (t + w) p (rpSubsetBoundedDist n (t + w) hp0 hp1)
            (fun ρ => ¬ HasGC0PartialDT Cs ρ r t) (fun _ => Classical.propDecidable _)
            ≤ 4 * ((2 : ℚ) ^ k * (Cs.length : ℚ)) ^ ((t + r - 1) / r) *
                (64 * p * (w : ℚ)) ^ t := h64
        _ ≤ 4 * (2 : ℚ) ^ t * (64 * p * (w : ℚ)) ^ t := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hpow_m (by positivity)
        _ = 4 * ((2 : ℚ) ^ t * (64 * p * (w : ℚ)) ^ t) := by ring
        _ = 4 * (1 / 2 : ℚ) ^ t := by rw [h4_eq]
    · have ht_lt : t < r := lt_of_not_ge htr
      have himp : ∀ ρ, ¬ HasGC0PartialDT Cs ρ r t →
          ∃ C ∈ Cs, r₀ ≤ (gc0CDT C ρ).depth := by
        intro ρ hbad; by_contra hall; push Not at hall; apply hbad
        refine ⟨DT.leaf (), by simp [DT.depth], trivial, fun q hq C hC => ?_⟩
        have hq1 : q.1 = [] := congrArg Prod.fst (List.mem_singleton.mp hq)
        simpa [hq1] using lt_of_lt_of_le (hall C hC) (by dsimp only [r, r₀]; omega)
      have h1 : restrProb p (fun ρ => ¬ HasGC0PartialDT Cs ρ r t) ≤
          restrProb p (fun ρ => ∃ C ∈ Cs, r₀ ≤ (gc0CDT C ρ).depth) :=
        restrProb_mono hp0 hp1 himp
      have h2 := restrProb_exists_mem_le hp0 hp1 Cs
        (fun C ρ => r₀ ≤ (gc0CDT C ρ).depth) ((32 * p * (w : ℚ)) ^ r₀ * (2 : ℚ) ^ k)
        (fun C hC => kumar23_single_switching_rp hp0 hp1 (by dsimp only [r₀]; omega)
          C (hCs_c C hC) (hCs_w C hC))
      have h32 : 32 * p * (w : ℚ) = 1 / 8 := by dsimp only [p]; field_simp; ring
      have hr0_1 : (1 / 2 : ℚ) ^ r ≤ 4 * (1 / 2 : ℚ) ^ t := by
        have hle : (1 / 2 : ℚ) ^ r ≤ (1 / 2 : ℚ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt ht_lt)
        have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ t := by positivity
        linarith
      have hbound : (Cs.length : ℚ) * ((32 * p * (w : ℚ)) ^ r₀ * (2 : ℚ) ^ k) ≤
          4 * (1 / 2 : ℚ) ^ t := by
        calc
          (Cs.length : ℚ) * ((32 * p * (w : ℚ)) ^ r₀ * (2 : ℚ) ^ k)
              ≤ ((m : ℚ) * (2 : ℚ) ^ k) * (1 / 8 : ℚ) ^ r₀ := by
                rw [h32]
                have : (Cs.length : ℚ) * ((1 / 8 : ℚ) ^ r₀ * (2 : ℚ) ^ k) ≤
                    (m : ℚ) * ((1 / 8 : ℚ) ^ r₀ * (2 : ℚ) ^ k) :=
                  mul_le_mul_of_nonneg_right hcs_q (by positivity)
                linarith
          _ ≤ (2 : ℚ) ^ r₀ * (1 / 8 : ℚ) ^ r₀ :=
                mul_le_mul_of_nonneg_right hm_lt_q (by positivity)
          _ = (1 / 4 : ℚ) ^ r₀ := by rw [← mul_pow]; norm_num
          _ = (1 / 2 : ℚ) ^ r := by
                rw [show (1 / 4 : ℚ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← hr_eq]
          _ ≤ 4 * (1 / 2 : ℚ) ^ t := hr0_1
      exact restrProb_le_cast _ _ rfl (fun _ => Iff.rfl) (le_trans (le_trans h1 h2) hbound)




/-! ## Section 5: Lemma 30 Block Collapsing, `Thm 31` (`(2^d - 1)t`), and `Cor 32` (`4d + 1`) -/

/-- Restricts all input wires of a `LayeredGNode` under `ρ : Restr n`, preserving `gate` polarity
and `valid` wire invariants. -/
def restrictLayeredGNode {n k : Nat} (ρ : Restr n) (g : LayeredGNode n k) : LayeredGNode n k where
  inputs := g.inputs.map (LayerWire.restrict ρ)
  gate := g.gate.castLen (List.length_map (f := LayerWire.restrict ρ)).symm

/-- Evaluation preservation of `restrictLayeredGNode` under `applyRestr ρ x`. -/
theorem restrictLayeredGNode_eval {n k : Nat} (ρ : Restr n) (x : Fin n → Bool)
    (prevVals : List Bool) (g : LayeredGNode n k) :
    (restrictLayeredGNode ρ g).eval x prevVals = g.eval (applyRestr ρ x) prevVals := by
  unfold restrictLayeredGNode LayeredGNode.eval
  dsimp only
  rw [GKGate.castLen_eval]
  congr 1; ext j
  simp only [List.getElem_map]
  exact LayerWire.eval_restrict ρ x prevVals (g.inputs[j.val]'j.isLt)

/-- Validity preservation of `restrictLayeredGNode`. -/
theorem restrictLayeredGNode_valid {n k : Nat} (ρ : Restr n) (w : Nat) (g : LayeredGNode n k)
    (hg : g.valid w = true) : (restrictLayeredGNode ρ g).valid w = true := by
  unfold LayeredGNode.valid at hg ⊢
  dsimp only [restrictLayeredGNode]
  rw [List.all_eq_true] at hg ⊢
  intro wire hmem
  rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
  have hgu := hg u hu
  cases u
  · rfl
  · rename_i l; cases hlr : l.restrict ρ <;> simp [LayerWire.restrict, hlr]
  · exact hgu

private def wireToDT {n : Nat} (ρ : Restr n) (baseTs : List (DT n Bool)) :
    LayerWire n → DT n Bool
  | .const b => .leaf b
  | .lit l => match l.restrict ρ with
      | some b => .leaf b
      | none => .branch l.var (.leaf l.neg) (.leaf (!l.neg))
  | .prev idx => baseTs.getD idx (.leaf false)

private theorem list_getD_map_eval {n : Nat} (x : Fin n → Bool)
    (baseTs : List (DT n Bool)) (idx : Nat) :
    (baseTs.getD idx (.leaf false)).eval x = (baseTs.map (·.eval x)).getD idx false := by
  by_cases hlt : idx < baseTs.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (by simpa using hlt)]
    simp [List.getElem_map]
  · have hle : baseTs.length ≤ idx := Nat.le_of_not_lt hlt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hle, List.getElem?_eq_none (by simpa using hle)]
    rfl

private theorem wireToDT_spec {n : Nat} (ρ : Restr n) (baseTs : List (DT n Bool))
    (w : LayerWire n) (dMax : Nat) (hd1 : 1 ≤ dMax)
    (hbd : ∀ T ∈ baseTs, T.depth ≤ dMax) :
    (wireToDT ρ baseTs w).depth ≤ dMax ∧
    ∀ x : Fin n → Bool,
      (wireToDT ρ baseTs w).eval x = w.eval (applyRestr ρ x) (baseTs.map (·.eval x)) := by
  cases w
  · exact ⟨Nat.zero_le dMax, fun _ => rfl⟩
  · rename_i l
    refine ⟨?_, fun x => ?_⟩
    · dsimp only [wireToDT]
      cases l.restrict ρ with
      | some b => simp [DT.depth]
      | none => simpa [DT.depth] using hd1
    · rw [← LayerWire.eval_restrict ρ x (baseTs.map (·.eval x)) (.lit l)]
      dsimp only [wireToDT, LayerWire.restrict]
      cases l.restrict ρ with
      | some b => rfl
      | none =>
          simp only [DT.eval, LayerWire.eval, Lit.eval]
          cases x l.var <;> cases l.neg <;> rfl
  · rename_i idx
    dsimp only [wireToDT, LayerWire.eval]
    refine ⟨?_, fun x => ?_⟩
    · by_cases hlt : idx < baseTs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hbd baseTs[idx] (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        simp [DT.depth]
    · exact list_getD_map_eval x baseTs idx

/-- **`Kumar '23` Lemma 30 (Single-Node Layer Collapse):** Collapses a single `LayeredGNode` fed by
depth-bounded decision trees `baseTs` (at leaf restriction `ρ`) into one `HybridBaseNode n k` via
`hybridBaseOfDTTrees`. -/
def collapseLayeredNodeToHybrid {n k : Nat} (ρ : Restr n) (baseTs : List (DT n Bool))
    (g : LayeredGNode n k) : HybridBaseNode n k :=
  let trees := g.inputs.map (wireToDT ρ baseTs)
  hybridBaseOfDTTrees trees (g.gate.castLen (List.length_map (f := wireToDT ρ baseTs)).symm)

/-- Width and semantic preservation for `collapseLayeredNodeToHybrid`. -/
theorem collapseLayeredNodeToHybrid_spec {n k : Nat} (ρ : Restr n) (baseTs : List (DT n Bool))
    (g : LayeredGNode n k) (dMax : Nat) (hd1 : 1 ≤ dMax)
    (hbd : ∀ T ∈ baseTs, T.depth ≤ dMax) :
    (collapseLayeredNodeToHybrid ρ baseTs g).HasWidth dMax ∧
    ∀ x : Fin n → Bool,
      (collapseLayeredNodeToHybrid ρ baseTs g).eval x =
        g.eval (applyRestr ρ x) (baseTs.map (·.eval x)) := by
  let trees := g.inputs.map (wireToDT ρ baseTs)
  have htrees : ∀ T ∈ trees, T.depth ≤ dMax := by
    intro T hT; rcases List.mem_map.mp hT with ⟨w, _, rfl⟩
    exact (wireToDT_spec ρ baseTs w dMax hd1 hbd).1
  have hsp := hybrid_gk_of_dt_to_and_or trees
    (g.gate.castLen (List.length_map (f := wireToDT ρ baseTs)).symm) htrees
  refine ⟨hsp.2.1, fun x => ?_⟩
  unfold collapseLayeredNodeToHybrid
  rw [hsp.1 x, GKGate.castLen_eval]
  unfold LayeredGNode.eval
  congr 1; ext j
  simp only [trees, List.getElem_map]
  exact (wireToDT_spec ρ baseTs (g.inputs[j.val]'j.isLt) dMax hd1 hbd).2 x

/-- One-layer bottom collapse of `C : HybridGC0 n k` (`C.upperLayers = u1 :: rest`) at a good leaf
restriction `ρ`: replaces `u1` with width-`≤ r-1` `HybridBaseNode`s and restricts `rest` and `output`
under `ρ`. -/
def collapseStepHybrid {n k : Nat} (C : HybridGC0 n k) (ρ : Restr n) : HybridGC0 n k :=
  match C.upperLayers with
  | [] => C
  | u1 :: rest =>
      let baseTs := C.baseLayer.map (fun h => gc0CDT (toCleanOrlike h) ρ)
      { baseLayer := u1.map (collapseLayeredNodeToHybrid ρ baseTs)
        upperLayers := rest.map (List.map (restrictLayeredGNode ρ))
        output := C.output.restrict ρ }

private theorem layersValid_restrict {n k : Nat} (ρ : Restr n) :
    ∀ (layers : List (List (LayeredGNode n k))) (w : Nat),
      LayeredGC0.layersValid layers w →
      LayeredGC0.layersValid (layers.map (List.map (restrictLayeredGNode ρ))) w
  | [], _, _ => trivial
  | layer :: rest, w, ⟨hl, hr⟩ => by
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
        exact restrictLayeredGNode_valid ρ w g₀ (hl g₀ hg₀)
      · simpa only [List.length_map] using layersValid_restrict ρ rest layer.length hr

private theorem evalLayers_restrict {n k : Nat} (ρ : Restr n) (x : Fin n → Bool) :
    ∀ (layers : List (List (LayeredGNode n k))) (prev : List Bool),
      LayeredGC0.evalLayers x (layers.map (List.map (restrictLayeredGNode ρ))) prev =
        LayeredGC0.evalLayers (applyRestr ρ x) layers prev
  | [], _ => rfl
  | layer :: rest, prev => by
      simp only [List.map_cons, LayeredGC0.evalLayers, List.map_map]
      have hlayer : layer.map (fun g => (restrictLayeredGNode ρ g).eval x prev) =
          layer.map (fun g => g.eval (applyRestr ρ x) prev) :=
        List.map_congr_left (fun g _ => restrictLayeredGNode_eval ρ x prev g)
      rw [Function.comp_def, hlayer]
      exact evalLayers_restrict ρ x rest _

/-- Soundness of `collapseStepHybrid`: shrinks `upperLayers.length` by 1, preserves `WellFormed`
and `effectiveSize ≤ C.effectiveSize`, yields `HasWidth (r - 1)`, and preserves semantics under
`applyRestr ρ x`. -/
theorem collapseStepHybrid_spec {n k w r : Nat} (hr : 2 ≤ r) (C : HybridGC0 n k)
    (hwf : C.WellFormed) (hw : C.HasWidth w) (u1 : List (LayeredGNode n k))
    (rest : List (List (LayeredGNode n k))) (hup : C.upperLayers = u1 :: rest)
    (ρ : Restr n) (hdt : ∀ h ∈ C.baseLayer, (gc0CDT (toCleanOrlike h) ρ).depth < r) :
    let C' := collapseStepHybrid C ρ
    C'.upperLayers.length = rest.length ∧
    C'.effectiveSize ≤ C.effectiveSize ∧
    C'.HasWidth (r - 1) ∧
    C'.WellFormed ∧
    ∀ x : Fin n → Bool, C'.eval x = C.eval (applyRestr ρ x) := by
  have hdt' : ∀ T ∈ C.baseLayer.map (fun h => gc0CDT (toCleanOrlike h) ρ), T.depth ≤ r - 1 := by
    intro T hT; rcases List.mem_map.mp hT with ⟨h, hh, rfl⟩
    have := hdt h hh; omega
  have hwf1 : LayeredGC0.layersValid (u1 :: rest) C.baseLayer.length := by
    have := hwf.1; rwa [hup] at this
  have hwf2 : match C.output with
      | .prev idx => idx < ((u1 :: rest).getLastD []).length
      | _ => True := by
    have := hwf.2; rwa [hup] at this
  unfold collapseStepHybrid
  rw [hup]
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_, fun x => ?_⟩
  · simp only [HybridGC0.effectiveSize, List.length_map, List.map_map]
    have hsum : (rest.map (List.length ∘ List.map (restrictLayeredGNode ρ))).sum =
        (rest.map List.length).sum := by
      congr 1; exact List.map_congr_left (fun l _ => by simp)
    rw [hup, List.map_cons, List.sum_cons, hsum]
    omega
  · intro h hh
    rcases List.mem_map.mp hh with ⟨g, _, rfl⟩
    exact (collapseLayeredNodeToHybrid_spec ρ _ g (r - 1) (by omega) hdt').1
  · refine ⟨?_, ?_⟩
    · simpa [HybridGC0.WellFormed, List.length_map] using layersValid_restrict ρ rest u1.length hwf1.2
    · cases hout : C.output
      · dsimp only; trivial
      · rename_i l; dsimp only; simp only [LayerWire.restrict]; cases l.restrict ρ <;> exact trivial
      · rename_i idx
        have hlast : idx < ((u1 :: rest).getLastD []).length := by simpa [hout] using hwf2
        dsimp only
        cases rest with
        | nil => simpa [LayerWire.restrict, List.length_map] using hlast
        | cons l2 rs =>
            simp only [LayerWire.restrict]
            have hgl : ((l2 :: rs).map (List.map (restrictLayeredGNode ρ))).getLastD [] =
                ((l2 :: rs).getLastD []).map (restrictLayeredGNode ρ) := by
              clear hout hlast
              induction (l2 :: rs) with
              | nil => rfl
              | cons a as ih =>
                  cases as with
                  | nil => simp [List.getLastD]
                  | cons b bs => simpa [List.getLastD] using ih
            change idx < (((l2 :: rs).map (List.map (restrictLayeredGNode ρ))).getLastD []).length
            rw [hgl, List.length_map]
            simpa [List.getLastD] using hlast
  · unfold HybridGC0.eval
    rw [hup]
    dsimp only [LayeredGC0.evalLayers]
    rw [LayerWire.eval_restrict, evalLayers_restrict]
    congr 2
    rw [List.map_map]
    apply List.map_congr_left
    intro g _
    have hev_g := (collapseLayeredNodeToHybrid_spec ρ _ g (r - 1) (by omega) hdt').2 x
    have hb_eq : (C.baseLayer.map (fun h => gc0CDT (toCleanOrlike h) ρ)).map (·.eval x) =
        C.baseLayer.map (fun h => h.eval (applyRestr ρ x)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro h hh
      have hsp := toCleanOrlike_spec h (hw h hh)
      rw [Function.comp_apply, gc0CDT_eval, hsp.1]
    change (collapseLayeredNodeToHybrid ρ _ g).eval x = _
    rwa [hb_eq] at hev_g

/-- Leaf-collapsed hybrid predicate: under `ρ`, a `DT.AllLive` tree `T` of depth `≤ d_dt` produces
a depth-1 `HybridGC0` (`upperLayers = []`, `HasWidth w_leaf`, `WellFormed`) at every leaf `q`. -/
def HasCollapsedLeafHybrid {n k : Nat} (C : HybridGC0 n k) (ρ : Restr n)
    (w_leaf d_dt : Nat) : Prop :=
  ∃ T : DT n Unit, T.depth ≤ d_dt ∧ DT.AllLive ρ T ∧
    ∀ q ∈ T.leafPaths, ∃ Cq : HybridGC0 n k,
      Cq.upperLayers = [] ∧ Cq.HasWidth w_leaf ∧ Cq.WellFormed ∧
      ∀ x : Fin n → Bool, Cq.eval x = C.eval (applyRestr (setVars ρ q.1) x)

private def pruneDT {n : Nat} {α : Type} (τ : Restr n) : DT n α → DT n α
  | .leaf v => .leaf v
  | .branch v lo hi =>
      match τ v with
      | some false => pruneDT τ lo
      | some true => pruneDT τ hi
      | none => .branch v (pruneDT τ lo) (pruneDT τ hi)

private theorem pruneDT_depth_le {n : Nat} {α : Type} (τ : Restr n) :
    ∀ T : DT n α, (pruneDT τ T).depth ≤ T.depth
  | .leaf _ => le_rfl
  | .branch v lo hi => by
      have h0 := pruneDT_depth_le τ lo
      have h1 := pruneDT_depth_le τ hi
      simp only [pruneDT, DT.depth]
      cases τ v with
      | some b => cases b <;> dsimp only <;> omega
      | none => simp only [DT.depth]; omega

private theorem pruneDT_allLive {n : Nat} {α : Type} :
    ∀ (T : DT n α) (τ ρ₂ : Restr n), DT.AllLive ρ₂ T →
      DT.AllLive (compRestr τ ρ₂) (pruneDT τ T)
  | .leaf _, _, _, _ => trivial
  | .branch v lo hi, τ, ρ₂, ⟨hv, hlo, hhi⟩ => by
      simp only [pruneDT]
      cases hτv : τ v with
      | some b =>
          have heq_f : ∀ ρ' : Restr n, compRestr τ (Function.update ρ' v (some b)) =
              compRestr τ ρ' := by
            intro ρ'; funext i; by_cases h : i = v
            · subst h; simp [compRestr, hτv]
            · simp [compRestr, Function.update_of_ne h]
          cases b
          · dsimp only; rw [← heq_f]; exact pruneDT_allLive lo τ _ hlo
          · dsimp only; rw [← heq_f]; exact pruneDT_allLive hi τ _ hhi
      | none =>
          refine ⟨by simp [compRestr, hτv, hv], ?_, ?_⟩
          · have hupd : Function.update (compRestr τ ρ₂) v (some false) =
                compRestr τ (Function.update ρ₂ v (some false)) := by
              funext i; by_cases h : i = v
              · subst h; simp [compRestr, hτv]
              · simp [compRestr, Function.update_of_ne h]
            rw [hupd]; exact pruneDT_allLive lo τ _ hlo
          · have hupd : Function.update (compRestr τ ρ₂) v (some true) =
                compRestr τ (Function.update ρ₂ v (some true)) := by
              funext i; by_cases h : i = v
              · subst h; simp [compRestr, hτv]
              · simp [compRestr, Function.update_of_ne h]
            rw [hupd]; exact pruneDT_allLive hi τ _ hhi

private theorem pruneDT_leaf_eq {n : Nat} {α : Type} :
    ∀ (T : DT n α) (τ ρ₂ : Restr n) (q₂ : List (Fin n × Bool) × α),
      q₂ ∈ (pruneDT τ T).leafPaths →
      ∃ q₂f ∈ T.leafPaths, setVars (compRestr τ ρ₂) q₂.1 = compRestr τ (setVars ρ₂ q₂f.1)
  | .leaf v, τ, ρ₂, q₂, hq => by
      simp only [pruneDT, DT.leafPaths, List.mem_singleton] at hq
      subst hq; exact ⟨([], v), List.mem_cons_self, rfl⟩
  | .branch v lo hi, τ, ρ₂, q₂, hq => by
      simp only [pruneDT] at hq
      cases hτv : τ v with
      | some b =>
          have hupd : compRestr τ (Function.update ρ₂ v (some b)) = compRestr τ ρ₂ := by
            funext i; by_cases h : i = v
            · subst h; simp [compRestr, hτv]
            · simp [compRestr, Function.update_of_ne h]
          cases b
          · rw [hτv] at hq; dsimp only at hq
            obtain ⟨q₂f, hmem, heq⟩ := pruneDT_leaf_eq lo τ (Function.update ρ₂ v (some false)) q₂ hq
            refine ⟨((v, false) :: q₂f.1, q₂f.2),
              by rw [DT.leafPaths, List.mem_append]; left; exact List.mem_map.mpr ⟨q₂f, hmem, rfl⟩, ?_⟩
            rw [hupd] at heq
            simp only [setVars_cons]
            exact heq
          · rw [hτv] at hq; dsimp only at hq
            obtain ⟨q₂f, hmem, heq⟩ := pruneDT_leaf_eq hi τ (Function.update ρ₂ v (some true)) q₂ hq
            refine ⟨((v, true) :: q₂f.1, q₂f.2),
              by rw [DT.leafPaths, List.mem_append]; right; exact List.mem_map.mpr ⟨q₂f, hmem, rfl⟩, ?_⟩
            rw [hupd] at heq
            simp only [setVars_cons]
            exact heq
      | none =>
          rw [hτv] at hq; dsimp only at hq
          simp only [DT.leafPaths, List.mem_append, List.mem_map] at hq
          rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
          · obtain ⟨q₂f, hmem, heq⟩ := pruneDT_leaf_eq lo τ (Function.update ρ₂ v (some false)) q' hq'
            refine ⟨((v, false) :: q₂f.1, q₂f.2),
              by rw [DT.leafPaths, List.mem_append]; left; exact List.mem_map.mpr ⟨q₂f, hmem, rfl⟩, ?_⟩
            simp only [setVars_cons]
            have hupd : Function.update (compRestr τ ρ₂) v (some false) =
                compRestr τ (Function.update ρ₂ v (some false)) := by
              funext i; by_cases h : i = v
              · subst h; simp [compRestr, hτv]
              · simp [compRestr, Function.update_of_ne h]
            rw [hupd]; exact heq
          · obtain ⟨q₂f, hmem, heq⟩ := pruneDT_leaf_eq hi τ (Function.update ρ₂ v (some true)) q' hq'
            refine ⟨((v, true) :: q₂f.1, q₂f.2),
              by rw [DT.leafPaths, List.mem_append]; right; exact List.mem_map.mpr ⟨q₂f, hmem, rfl⟩, ?_⟩
            simp only [setVars_cons]
            have hupd : Function.update (compRestr τ ρ₂) v (some true) =
                compRestr τ (Function.update ρ₂ v (some true)) := by
              funext i; by_cases h : i = v
              · subst h; simp [compRestr, hτv]
              · simp [compRestr, Function.update_of_ne h]
            rw [hupd]; exact heq

private theorem bindRestrict_allLive_gen {n : Nat} {α : Type}
    (ρ₁ ρ₂ : Restr n) :
    ∀ (T₁ : DT n Unit) (acc : List (Fin n × Bool))
      (f : List (Fin n × Bool) → Unit → DT n α),
      DT.AllLive (setVars ρ₁ acc) T₁ →
      (∀ q₁ ∈ T₁.leafPaths,
        DT.AllLive (compRestr (setVars ρ₁ (acc ++ q₁.1)) ρ₂) (f (acc ++ q₁.1) q₁.2)) →
      ∀ acc₂ : List (Fin n × Bool),
        setVars (compRestr ρ₁ ρ₂) acc₂ = compRestr (setVars ρ₁ acc) ρ₂ →
        DT.AllLive (setVars (compRestr ρ₁ ρ₂) acc₂) (DT.bindRestrict ρ₂ T₁ acc f) ∧
        ∀ q ∈ (DT.bindRestrict ρ₂ T₁ acc f).leafPaths,
          ∃ q₁ ∈ T₁.leafPaths, ∃ q₂ ∈ (f (acc ++ q₁.1) q₁.2).leafPaths,
            setVars (compRestr ρ₁ ρ₂) (acc₂ ++ q.1) =
              setVars (compRestr (setVars ρ₁ (acc ++ q₁.1)) ρ₂) q₂.1 ∧
            q.2 = q₂.2
  | .leaf u, acc, f, _, hf, acc₂, hinv => by
      have hsp := hf ([], u) List.mem_cons_self
      simp only [List.append_nil] at hsp
      simp only [DT.bindRestrict]
      refine ⟨hinv.symm ▸ hsp, fun q hq => ?_⟩
      refine ⟨([], u), List.mem_cons_self, q, ?_, ?_, rfl⟩
      · simpa [List.append_nil] using hq
      · simp only [List.append_nil, setVars_append, hinv]
  | .branch v lo hi, acc, f, ⟨hv, hlo, hhi⟩, hf, acc₂, hinv => by
      have hlo_f : ∀ q₁ ∈ lo.leafPaths,
          DT.AllLive (compRestr (setVars ρ₁ ((acc ++ [(v, false)]) ++ q₁.1)) ρ₂)
            (f ((acc ++ [(v, false)]) ++ q₁.1) q₁.2) := by
        intro q₁ hq₁
        simpa [List.append_assoc] using hf ((v, false) :: q₁.1, q₁.2)
          (by rw [DT.leafPaths, List.mem_append]; left; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩)
      have hhi_f : ∀ q₁ ∈ hi.leafPaths,
          DT.AllLive (compRestr (setVars ρ₁ ((acc ++ [(v, true)]) ++ q₁.1)) ρ₂)
            (f ((acc ++ [(v, true)]) ++ q₁.1) q₁.2) := by
        intro q₁ hq₁
        simpa [List.append_assoc] using hf ((v, true) :: q₁.1, q₁.2)
          (by rw [DT.leafPaths, List.mem_append]; right; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩)
      have hset : ∀ b : Bool, setVars ρ₁ (acc ++ [(v, b)]) =
          Function.update (setVars ρ₁ acc) v (some b) := fun b => by simp [setVars_append]
      simp only [DT.bindRestrict]
      cases hρ₂v : ρ₂ v with
      | some b =>
          have hinv_b : setVars (compRestr ρ₁ ρ₂) acc₂ =
              compRestr (setVars ρ₁ (acc ++ [(v, b)])) ρ₂ := by
            rw [hinv, hset b]
            funext i; by_cases h : i = v
            · subst h; simp [compRestr, hv, hρ₂v]
            · simp [compRestr, Function.update_of_ne h]
          cases b
          · obtain ⟨ha, hl⟩ := bindRestrict_allLive_gen ρ₁ ρ₂ lo (acc ++ [(v, false)]) f
              (hset false ▸ hlo) hlo_f acc₂ hinv_b
            refine ⟨ha, fun q hq => ?_⟩
            obtain ⟨q₁, hq₁, q₂, hq₂, heq, hq2⟩ := hl q hq
            exact ⟨((v, false) :: q₁.1, q₁.2),
              by rw [DT.leafPaths, List.mem_append]; left; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩,
              q₂, by simpa [List.append_assoc] using hq₂, by simpa [List.append_assoc] using heq, hq2⟩
          · obtain ⟨ha, hl⟩ := bindRestrict_allLive_gen ρ₁ ρ₂ hi (acc ++ [(v, true)]) f
              (hset true ▸ hhi) hhi_f acc₂ hinv_b
            refine ⟨ha, fun q hq => ?_⟩
            obtain ⟨q₁, hq₁, q₂, hq₂, heq, hq2⟩ := hl q hq
            exact ⟨((v, true) :: q₁.1, q₁.2),
              by rw [DT.leafPaths, List.mem_append]; right; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩,
              q₂, by simpa [List.append_assoc] using hq₂, by simpa [List.append_assoc] using heq, hq2⟩
      | none =>
          have hlive_v : setVars (compRestr ρ₁ ρ₂) acc₂ v = none := by
            rw [hinv]; simp [compRestr, hv, hρ₂v]
          have hinv_b : ∀ c : Bool, setVars (compRestr ρ₁ ρ₂) (acc₂ ++ [(v, c)]) =
              compRestr (setVars ρ₁ (acc ++ [(v, c)])) ρ₂ := by
            intro c; simp only [setVars_append, hinv, hset c]
            funext i; by_cases h : i = v
            · subst h; simp [compRestr]
            · simp [compRestr, Function.update_of_ne h]
          obtain ⟨ha0, hl0⟩ := bindRestrict_allLive_gen ρ₁ ρ₂ lo (acc ++ [(v, false)]) f
            (hset false ▸ hlo) hlo_f (acc₂ ++ [(v, false)]) (hinv_b false)
          obtain ⟨ha1, hl1⟩ := bindRestrict_allLive_gen ρ₁ ρ₂ hi (acc ++ [(v, true)]) f
            (hset true ▸ hhi) hhi_f (acc₂ ++ [(v, true)]) (hinv_b true)
          refine ⟨⟨hlive_v, by simpa [setVars_append] using ha0, by simpa [setVars_append] using ha1⟩,
            fun q hq => ?_⟩
          simp only [DT.leafPaths, List.mem_append, List.mem_map] at hq
          rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
          · obtain ⟨q₁, hq₁, q₂, hq₂, heq, hq2⟩ := hl0 q' hq'
            exact ⟨((v, false) :: q₁.1, q₁.2),
              by rw [DT.leafPaths, List.mem_append]; left; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩,
              q₂, by simpa [List.append_assoc] using hq₂, by simpa [List.append_assoc] using heq, hq2⟩
          · obtain ⟨q₁, hq₁, q₂, hq₂, heq, hq2⟩ := hl1 q' hq'
            exact ⟨((v, true) :: q₁.1, q₁.2),
              by rw [DT.leafPaths, List.mem_append]; right; exact List.mem_map.mpr ⟨q₁, hq₁, rfl⟩,
              q₂, by simpa [List.append_assoc] using hq₂, by simpa [List.append_assoc] using heq, hq2⟩

private theorem restrProb_congr_iff {n : Nat} (p : ℚ) {P Q : Restr n → Prop}
    [DecidablePred P] [DecidablePred Q] (hiff : ∀ ρ, P ρ ↔ Q ρ) :
    restrProb p P = restrProb p Q := by
  unfold restrProb; apply Finset.sum_congr rfl; intro ρ _
  split_ifs with hp hq hq
  · rfl
  · exact absurd ((hiff ρ).mp hp) hq
  · exact absurd ((hiff ρ).mpr hq) hp
  · rfl

private theorem restrProb_two_stage_bound {n : Nat} {p₁ p₂ B₁ B₂ : ℚ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (Bad₁ : Restr n → Prop) [DecidablePred Bad₁]
    (Bad : Restr n → Prop) [DecidablePred Bad]
    (hBad₁ : restrProb p₁ Bad₁ ≤ B₁)
    (hGood : ∀ ρ₁, ¬ Bad₁ ρ₁ → restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂)) ≤ B₂)
    (hB₂ : 0 ≤ B₂) :
    restrProb (p₁ * p₂) Bad ≤ B₁ + B₂ := by
  classical
  have hrew : restrProb (p₁ * p₂) Bad =
      ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ * restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂)) := by
    unfold restrProb
    have h1 : (∑ ρ : Restr n, if Bad ρ then restrWeight (p₁ * p₂) ρ else 0) =
        ∑ ρ : Restr n, restrWeight (p₁ * p₂) ρ * (if Bad ρ then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl; intro ρ _; split_ifs <;> ring
    rw [h1, ← compRestr_weight_eq p₁ p₂]
    apply Finset.sum_congr rfl; intro ρ₁ _
    congr 1; apply Finset.sum_congr rfl; intro ρ₂ _
    by_cases h : Bad (compRestr ρ₁ ρ₂) <;> simp [h]
  have houter : (∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ * restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂))) ≤
      restrProb p₁ Bad₁ + B₂ := by
    have hterm : ∀ ρ₁ : Restr n,
        restrWeight p₁ ρ₁ * restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂)) ≤
          (if Bad₁ ρ₁ then restrWeight p₁ ρ₁ else 0) + restrWeight p₁ ρ₁ * B₂ := by
      intro ρ₁
      have hw := restrWeight_nonneg hp₁0 hp₁1 ρ₁
      by_cases hb : Bad₁ ρ₁
      · simp only [hb, ↓reduceIte]
        have hle1 : restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂)) ≤ 1 := by
          unfold restrProb
          calc
            ∑ ρ₂ : Restr n, (if Bad (compRestr ρ₁ ρ₂) then restrWeight p₂ ρ₂ else 0)
                ≤ ∑ ρ₂ : Restr n, restrWeight p₂ ρ₂ :=
                  Finset.sum_le_sum (fun ρ₂ _ => by
                    split_ifs <;> simp [restrWeight_nonneg hp₂0 hp₂1 ρ₂])
            _ = 1 := sum_restrWeight p₂
        have : restrWeight p₁ ρ₁ * restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂)) ≤
            restrWeight p₁ ρ₁ := by
          calc
            _ ≤ restrWeight p₁ ρ₁ * 1 := mul_le_mul_of_nonneg_left hle1 hw
            _ = restrWeight p₁ ρ₁ := mul_one _
        linarith [mul_nonneg hw hB₂]
      · simp only [hb, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left (hGood ρ₁ hb) hw
    calc
      ∑ ρ₁ : Restr n, restrWeight p₁ ρ₁ * restrProb p₂ (fun ρ₂ => Bad (compRestr ρ₁ ρ₂))
          ≤ ∑ ρ₁ : Restr n, ((if Bad₁ ρ₁ then restrWeight p₁ ρ₁ else 0) +
              restrWeight p₁ ρ₁ * B₂) := Finset.sum_le_sum (fun ρ₁ _ => hterm ρ₁)
      _ = restrProb p₁ Bad₁ + (∑ ρ₁ : Restr n, restrWeight p₁ ρ₁) * B₂ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ = restrProb p₁ Bad₁ + B₂ := by rw [sum_restrWeight p₁, one_mul]
  rw [hrew]; linarith

/-- **`Kumar '23` Theorem 31 (`[KUM23-E2]` `(2^u - 1)t` Depth Collapse for `HybridGC0`):**
For any `u ≥ 1`, `1 ≤ k`, `1 ≤ m`, `1 ≤ w`, `1 ≤ t`, and well-formed `C : HybridGC0 n k` with
`C.upperLayers.length = u`, `C.HasWidth w`, and `C.effectiveSize ≤ m`: under
`p = (1 / (256 * w)) * (1 / (512 * (k + Nat.log 2 m + 1))) ^ (u - 1)`,
`Pr_{ρ ~ R_p}[¬ HasCollapsedLeafHybrid C ρ (2 * (k + Nat.log 2 m + 1)) ((2^u - 1) * t)] ≤ 4 * u * 2^{-t}`. -/
theorem kumar23_thm31_depth_collapse {n : Nat} :
    ∀ (u : Nat), 1 ≤ u →
      ∀ (k m w t : Nat) (C : HybridGC0 n k),
        1 ≤ k → 1 ≤ m → 1 ≤ w → 1 ≤ t →
        C.upperLayers.length = u → C.HasWidth w → C.WellFormed → C.effectiveSize ≤ m →
        let r₀ := k + Nat.log 2 m + 1
        let p : ℚ := (1 / (256 * (w : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ (u - 1)
        @restrProb n p (fun ρ => ¬ HasCollapsedLeafHybrid C ρ (2 * r₀) ((2 ^ u - 1) * t))
            (fun _ => Classical.propDecidable _) ≤
          4 * (u : ℚ) * (1 / 2 : ℚ) ^ t
  | 0, hu, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hu (by omega)
  | 1, _, k, m, w, t, C, hk, hm, hw1, ht, hup, hCw, hwf, hsz => by
      classical
      intro r₀ p
      obtain ⟨u1, hu1⟩ : ∃ u1, C.upperLayers = [u1] := by
        cases huc : C.upperLayers with
        | nil => rw [huc] at hup; cases hup
        | cons a rest =>
            have hr0 : rest = [] := List.length_eq_zero_iff.mp (by rw [huc, List.length_cons] at hup; omega)
            subst hr0; exact ⟨a, rfl⟩
      have hbase_m : C.baseLayer.length ≤ m := by
        have := hsz; unfold HybridGC0.effectiveSize at this; omega
      have hmsl := hybrid_round_multi_switching_rp hk hm hw1 ht C.baseLayer hbase_m hCw
      dsimp only at hmsl
      have hp_eq : p = 1 / (256 * (w : ℚ)) := by dsimp only [p]; simp
      have hp0 : 0 ≤ p := by rw [hp_eq]; positivity
      have hp1 : p ≤ 1 := by
        rw [hp_eq, div_le_one (by positivity)]
        have : (1 : ℚ) ≤ w := by exact_mod_cast hw1
        linarith
      have himp : ∀ ρ, ¬ HasCollapsedLeafHybrid C ρ (2 * r₀) ((2 ^ 1 - 1) * t) →
          ¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ (2 * r₀) t := by
        intro ρ hbad hpart
        apply hbad
        rcases hpart with ⟨T, hTd, hTlive, hTleaves⟩
        refine ⟨T, by simpa using hTd, hTlive, fun q hq => ?_⟩
        have hdt : ∀ h ∈ C.baseLayer, (gc0CDT (toCleanOrlike h) (setVars ρ q.1)).depth < 2 * r₀ :=
          fun h hh => hTleaves q hq (toCleanOrlike h) (List.mem_map_of_mem hh)
        have hcol := collapseStepHybrid_spec (by dsimp only [r₀]; omega) C hwf hCw u1 [] hu1
          (setVars ρ q.1) hdt
        refine ⟨collapseStepHybrid C (setVars ρ q.1), List.length_eq_zero_iff.mp hcol.1,
          fun h hh b hb => le_trans (hcol.2.2.1 h hh b hb) (by omega), hcol.2.2.2.1, hcol.2.2.2.2⟩
      have hmono : restrProb (1 / (256 * (w : ℚ)))
          (fun ρ => ¬ HasCollapsedLeafHybrid C ρ (2 * r₀) ((2 ^ 1 - 1) * t)) ≤
          restrProb (1 / (256 * (w : ℚ)))
            (fun ρ => ¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ (2 * r₀) t) :=
        restrProb_mono (hp_eq ▸ hp0) (hp_eq ▸ hp1) himp
      have hmsl' : restrProb (1 / (256 * (w : ℚ)))
          (fun ρ => ¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ (2 * r₀) t) ≤
          4 * (1 / 2 : ℚ) ^ t := by
        dsimp only [r₀]; exact restrProb_le_cast _ _ rfl (fun _ => Iff.rfl) hmsl
      exact restrProb_le_cast _ _ hp_eq (fun _ => Iff.rfl)
        (le_trans (le_trans hmono hmsl') (by norm_num))
  | u + 2, _, k, m, w, t, C, hk, hm, hw1, ht, hup, hCw, hwf, hsz => by
      classical
      intro r₀ p
      obtain ⟨u1, rest, hu1⟩ : ∃ u1 rest, C.upperLayers = u1 :: rest :=
        List.exists_cons_of_ne_nil (by intro h; rw [h] at hup; cases hup)
      have hrest_len : rest.length = u + 1 := by rw [hu1, List.length_cons] at hup; omega
      let w' := 2 * r₀
      have hw'1 : 1 ≤ w' := by dsimp only [w', r₀]; omega
      let p₁ : ℚ := 1 / (256 * (w : ℚ))
      let p₂ : ℚ := (1 / (256 * (w' : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ u
      have hr0_1 : 1 ≤ r₀ := by dsimp only [r₀]; omega
      have hr0_q : (1 : ℚ) ≤ (r₀ : ℚ) := by exact_mod_cast hr0_1
      have hp₁0 : 0 ≤ p₁ := by positivity
      have hp₁1 : p₁ ≤ 1 := by
        dsimp only [p₁]; rw [div_le_one (by positivity)]
        have : (1 : ℚ) ≤ w := by exact_mod_cast hw1
        linarith
      have hp₂0 : 0 ≤ p₂ := by positivity
      have hp₂1 : p₂ ≤ 1 := by
        dsimp only [p₂]
        have hw'q : (1 : ℚ) ≤ (w' : ℚ) := by exact_mod_cast hw'1
        have ha1 : 1 / (256 * (w' : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hb1 : (1 / (512 * (r₀ : ℚ))) ^ u ≤ 1 := by
          apply pow_le_one₀ (by positivity); rw [div_le_one (by positivity)]; linarith
        nlinarith [show (0 : ℚ) ≤ 1 / (256 * (w' : ℚ)) from by positivity,
          show (0 : ℚ) ≤ (1 / (512 * (r₀ : ℚ))) ^ u from by positivity]
      have hp_eq : p = p₁ * p₂ := by
        dsimp only [p, p₁, p₂, w']
        rw [show u + 2 - 1 = u + 1 by omega, pow_succ',
          show (512 : ℚ) * (r₀ : ℚ) = 256 * ((2 * r₀ : Nat) : ℚ) by push_cast; ring]
      have hbase_m : C.baseLayer.length ≤ m := by
        have := hsz; unfold HybridGC0.effectiveSize at this; omega
      have hBad₁ := hybrid_round_multi_switching_rp hk hm hw1 ht C.baseLayer hbase_m hCw
      dsimp only at hBad₁
      have hBad₁' : restrProb p₁
          (fun ρ₁ => ¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ₁ w' t) ≤
          4 * (1 / 2 : ℚ) ^ t := by
        dsimp only [p₁, w', r₀]; exact restrProb_le_cast _ _ rfl (fun _ => Iff.rfl) hBad₁
      have hGood : ∀ ρ₁, ¬ (¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ₁ w' t) →
          restrProb p₂ (fun ρ₂ => ¬ HasCollapsedLeafHybrid C (compRestr ρ₁ ρ₂) w'
            ((2 ^ (u + 2) - 1) * t)) ≤ 4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ t := by
        intro ρ₁ hgood1
        push Not at hgood1
        rcases hgood1 with ⟨T₁, hT₁d, hT₁live, hT₁leaves⟩
        let leaves := T₁.leafPaths
        have hleaf_len : leaves.length ≤ 2 ^ t :=
          le_trans (DT.leafPaths_length_le_pow T₁) (Nat.pow_le_pow_right (by omega) hT₁d)
        let P_leaf : (List (Fin n × Bool) × Unit) → Restr n → Prop := fun q₁ ρ₂ =>
          ¬ HasCollapsedLeafHybrid (collapseStepHybrid C (setVars ρ₁ q₁.1)) ρ₂ w'
            ((2 ^ (u + 1) - 1) * (2 * t))
        have himp : ∀ ρ₂ : Restr n,
            ¬ HasCollapsedLeafHybrid C (compRestr ρ₁ ρ₂) w' ((2 ^ (u + 2) - 1) * t) →
            ∃ q₁ ∈ leaves, P_leaf q₁ ρ₂ := by
          intro ρ₂ hbad2
          by_contra hall; push Not at hall; apply hbad2
          have hpick : ∀ q₁ : List (Fin n × Bool) × Unit, ∃ T₂ : DT n Unit, q₁ ∈ leaves →
              T₂.depth ≤ (2 ^ (u + 1) - 1) * (2 * t) ∧ DT.AllLive ρ₂ T₂ ∧
              ∀ q₂ ∈ T₂.leafPaths, ∃ Cq : HybridGC0 n k,
                Cq.upperLayers = [] ∧ Cq.HasWidth w' ∧ Cq.WellFormed ∧
                ∀ x, Cq.eval x = (collapseStepHybrid C (setVars ρ₁ q₁.1)).eval
                  (applyRestr (setVars ρ₂ q₂.1) x) := by
            intro q₁
            by_cases hq₁ : q₁ ∈ leaves
            · have := hall q₁ hq₁; dsimp only [P_leaf] at this; push Not at this
              rcases this with ⟨T₂, h2d, h2l, h2c⟩; exact ⟨T₂, fun _ => ⟨h2d, h2l, h2c⟩⟩
            · exact ⟨DT.leaf (), fun h => absurd h hq₁⟩
          let fDT : List (Fin n × Bool) → Unit → DT n Unit := fun acc _ =>
            pruneDT (setVars ρ₁ acc) (Classical.choose (hpick (acc, ())))
          let T_all := DT.bindRestrict ρ₂ T₁ [] fDT
          have hT₁_l_live : ∀ q₁ ∈ T₁.leafPaths,
              DT.AllLive (compRestr (setVars ρ₁ ([] ++ q₁.1)) ρ₂) (fDT ([] ++ q₁.1) q₁.2) := by
            intro q₁ hq₁
            simp only [List.nil_append, fDT]
            exact pruneDT_allLive _ (setVars ρ₁ q₁.1) ρ₂ (Classical.choose_spec (hpick q₁) hq₁).2.1
          have hbr := bindRestrict_allLive_gen ρ₁ ρ₂ T₁ [] fDT (by simpa using hT₁live)
            hT₁_l_live [] rfl
          refine ⟨T_all, ?_, by simpa using hbr.1, fun q hq => ?_⟩
          · have hd_le := DT.depth_bindRestrict_le ρ₂ ((2 ^ (u + 1) - 1) * (2 * t)) T₁ [] fDT
              (fun q₁ hq₁ => by
                simp only [List.nil_append, fDT]
                exact le_trans (pruneDT_depth_le _ _) (Classical.choose_spec (hpick q₁) hq₁).1)
            have h1u : 1 ≤ 2 ^ (u + 1) := Nat.one_le_pow (u + 1) 2 (by omega)
            have hpow_succ : 2 ^ (u + 2) = 2 ^ (u + 1) * 2 := Nat.pow_succ 2 (u + 1)
            have hpow : (2 ^ (u + 1) - 1) * 2 + 1 = 2 ^ (u + 2) - 1 := by
              rw [Nat.sub_mul, Nat.one_mul, hpow_succ]; omega
            have hexp_pow : (2 ^ (u + 1) - 1) * (2 * t) + t = (2 ^ (u + 2) - 1) * t := by
              calc
                (2 ^ (u + 1) - 1) * (2 * t) + t = ((2 ^ (u + 1) - 1) * 2 + 1) * t := by ring
                _ = (2 ^ (u + 2) - 1) * t := by rw [hpow]
            dsimp only [T_all]
            have hsum_dt : T₁.depth + (2 ^ (u + 1) - 1) * (2 * t) ≤
                (2 ^ (u + 1) - 1) * (2 * t) + t := by omega
            exact le_trans hd_le (by rw [← hexp_pow]; exact hsum_dt)
          · obtain ⟨q₁, hq₁, q₂, hq₂, heq_r, _⟩ := hbr.2 q hq
            simp only [List.nil_append] at heq_r hq₂
            have hsp1 := Classical.choose_spec (hpick q₁) hq₁
            obtain ⟨q₂f, hq₂f, heq_p⟩ :=
              pruneDT_leaf_eq (Classical.choose (hpick q₁)) (setVars ρ₁ q₁.1) ρ₂ q₂ hq₂
            obtain ⟨Cq, hCq⟩ := hsp1.2.2 q₂f hq₂f
            refine ⟨Cq, hCq.1, hCq.2.1, hCq.2.2.1, fun x => ?_⟩
            have hcol := collapseStepHybrid_spec (by dsimp only [w', r₀]; omega) C hwf hCw u1 rest
              hu1 (setVars ρ₁ q₁.1)
              (fun h hh => hT₁leaves q₁ hq₁ (toCleanOrlike h) (List.mem_map_of_mem hh))
            rw [hCq.2.2.2 x, hcol.2.2.2.2, heq_r, heq_p, applyRestr_compRestr]
        have hmono := restrProb_mono hp₂0 hp₂1 himp
        have hih_bd : ∀ q₁ ∈ leaves, restrProb p₂ (P_leaf q₁) ≤
            4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (2 * t) := by
          intro q₁ hq₁
          have hcol := collapseStepHybrid_spec (by dsimp only [w', r₀]; omega) C hwf hCw u1 rest
            hu1 (setVars ρ₁ q₁.1)
            (fun h hh => hT₁leaves q₁ hq₁ (toCleanOrlike h) (List.mem_map_of_mem hh))
          have hih := kumar23_thm31_depth_collapse (u + 1) (Nat.succ_pos u) k m w' (2 * t)
            (collapseStepHybrid C (setVars ρ₁ q₁.1)) hk hm hw'1 (by omega)
            (hcol.1.trans hrest_len) (fun h hh b hb => le_trans (hcol.2.2.1 h hh b hb) (by omega))
            hcol.2.2.2.1 (le_trans hcol.2.1 hsz)
          dsimp only at hih
          have hp₂_eq : p₂ = (1 / (256 * (w' : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ (u + 1 - 1) := by
            dsimp only [p₂]; simp
          dsimp only [P_leaf, w', r₀] at hih ⊢
          exact restrProb_le_cast _ _ hp₂_eq (fun _ => Iff.rfl) hih
        have hunion := restrProb_exists_mem_le hp₂0 hp₂1 leaves P_leaf
          (4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (2 * t)) hih_bd
        have hll_q : (leaves.length : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast hleaf_len
        have hcancel : (2 : ℚ) ^ t * (4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (2 * t)) =
            4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ t := by
          rw [show 2 * t = t + t by omega, pow_add]
          have h2 : (2 : ℚ) ^ t * (1 / 2 : ℚ) ^ t = 1 := by rw [← mul_pow]; norm_num
          calc
            _ = (4 * ((u + 1 : Nat) : ℚ)) * ((2 : ℚ) ^ t * (1 / 2 : ℚ) ^ t) * (1 / 2 : ℚ) ^ t := by
                ring
            _ = 4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ t := by rw [h2]; ring
        have hfin : (leaves.length : ℚ) * (4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ (2 * t)) ≤
            4 * ((u + 1 : Nat) : ℚ) * (1 / 2 : ℚ) ^ t := by
          rw [← hcancel]; exact mul_le_mul_of_nonneg_right hll_q (by positivity)
        exact le_trans hmono (le_trans hunion hfin)
      have hts := restrProb_two_stage_bound hp₁0 hp₁1 hp₂0 hp₂1
        (fun ρ₁ => ¬ HasGC0PartialDT (C.baseLayer.map toCleanOrlike) ρ₁ w' t)
        (fun ρ => ¬ HasCollapsedLeafHybrid C ρ w' ((2 ^ (u + 2) - 1) * t))
        hBad₁' hGood (by positivity)
      exact restrProb_le_cast _ _ hp_eq (fun _ => Iff.rfl)
        (le_trans hts (by push_cast; linarith))

/-- **`Kumar '23` Corollary 32 (Final Single-Switching Collapse for `HybridGC0`, `[P2-KUM23-E8]`):**
For any `2 ≤ C.depth`, `1 ≤ k`, `1 ≤ m`, `1 ≤ w`, `C.HasWidth w`, `C.WellFormed`,
`C.effectiveSize ≤ m`, and any `t ≥ 1`, under
`p = (1 / (256 * w)) * (1 / (512 * (k + Nat.log 2 m + 1))) ^ (C.depth - 1)`:
`Pr_{ρ ~ R_p}[¬ HasDTDepth C.eval ρ ((2^d - 1) * t)] ≤ (4 * d + 1) * 2^{-t} * 2^k`. -/
theorem kumar23_cor32_hybrid_collapse {n k m w t : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hw1 : 1 ≤ w) (ht : 1 ≤ t) (C : HybridGC0 n k) (hd : 2 ≤ C.depth)
    (hCw : C.HasWidth w) (hwf : C.WellFormed) (hsz : C.effectiveSize ≤ m) :
    let d := C.depth
    let r₀ := k + Nat.log 2 m + 1
    let p : ℚ := (1 / (256 * (w : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ (d - 1)
    @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ ((2 ^ d - 1) * t))
        (fun _ => Classical.propDecidable _) ≤
      (4 * (d : ℚ) + 1) * (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k := by
  classical
  intro d r₀ p
  let u := C.upperLayers.length
  have hu : 1 ≤ u := by dsimp only [u, d, HybridGC0.depth] at *; omega
  have hd_eq : d = u + 1 := rfl
  have hw'1 : 1 ≤ 2 * r₀ := by dsimp only [r₀]; omega
  let p₁ : ℚ := (1 / (256 * (w : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ (u - 1)
  let p₂ : ℚ := 1 / (512 * (r₀ : ℚ))
  have hr0_1 : 1 ≤ r₀ := by dsimp only [r₀]; omega
  have hr0_q : (1 : ℚ) ≤ (r₀ : ℚ) := by exact_mod_cast hr0_1
  have hp₁0 : 0 ≤ p₁ := by positivity
  have hp₁1 : p₁ ≤ 1 := by
    dsimp only [p₁]
    have hw_q : (1 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw1
    have ha1 : 1 / (256 * (w : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hb1 : (1 / (512 * (r₀ : ℚ))) ^ (u - 1) ≤ 1 := by
      apply pow_le_one₀ (by positivity); rw [div_le_one (by positivity)]; linarith
    nlinarith [show (0 : ℚ) ≤ 1 / (256 * (w : ℚ)) from by positivity,
      show (0 : ℚ) ≤ (1 / (512 * (r₀ : ℚ))) ^ (u - 1) from by positivity]
  have hp₂0 : 0 ≤ p₂ := by positivity
  have hp₂1 : p₂ ≤ 1 := by
    dsimp only [p₂]; rw [div_le_one (by positivity)]; linarith
  have hp_eq : p = p₁ * p₂ := by
    dsimp only [p, p₁, p₂]; rw [hd_eq, Nat.add_sub_cancel]
    have : u = (u - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hBad₁ := kumar23_thm31_depth_collapse u hu k m w t C hk hm hw1 ht rfl hCw hwf hsz
  dsimp only at hBad₁
  have hBad₁' : restrProb p₁
      (fun ρ₁ => ¬ HasCollapsedLeafHybrid C ρ₁ (2 * r₀) ((2 ^ u - 1) * t)) ≤
      4 * (u : ℚ) * (1 / 2 : ℚ) ^ t :=
    restrProb_le_cast _ _ rfl (fun _ => Iff.rfl) hBad₁
  let t₂ := 2 ^ u * t
  have hGood : ∀ ρ₁, ¬ (¬ HasCollapsedLeafHybrid C ρ₁ (2 * r₀) ((2 ^ u - 1) * t)) →
      restrProb p₂ (fun ρ₂ => ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) ((2 ^ d - 1) * t)) ≤
        (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k := by
    intro ρ₁ hgood1
    push Not at hgood1
    rcases hgood1 with ⟨T₁, hT₁d, hT₁live, hT₁leaves⟩
    let leaves := T₁.leafPaths
    have hleaf_len : leaves.length ≤ 2 ^ ((2 ^ u - 1) * t) :=
      le_trans (DT.leafPaths_length_le_pow T₁) (Nat.pow_le_pow_right (by omega) hT₁d)
    let P_leaf : (List (Fin n × Bool) × Unit) → Restr n → Prop := fun q ρ₂ =>
      ¬ HasDTDepth C.eval (compRestr (setVars ρ₁ q.1) ρ₂) t₂
    have himp : ∀ ρ₂ : Restr n, ¬ HasDTDepth C.eval (compRestr ρ₁ ρ₂) ((2 ^ d - 1) * t) →
        ∃ q ∈ leaves, P_leaf q ρ₂ := by
      intro ρ₂ hbad2; by_contra hall; push Not at hall; apply hbad2
      have hpick : ∀ q : List (Fin n × Bool) × Unit, ∃ T₂ : DT n Bool, q ∈ leaves →
          T₂.depth ≤ t₂ ∧ ∀ x, T₂.eval x = C.eval (applyRestr (compRestr (setVars ρ₁ q.1) ρ₂) x) := by
        intro q; by_cases hq : q ∈ leaves
        · have := hall q hq; dsimp only [P_leaf] at this; push Not at this
          rcases this with ⟨T₂, h2d, h2e⟩; exact ⟨T₂, fun _ => ⟨h2d, h2e⟩⟩
        · exact ⟨DT.leaf false, fun h => absurd h hq⟩
      let fDT : List (Fin n × Bool) → Unit → DT n Bool := fun acc u0 =>
        Classical.choose (hpick (acc, u0))
      refine ⟨DT.bindRestrict ρ₂ T₁ [] fDT, ?_, fun x => ?_⟩
      · have hle := DT.depth_bindRestrict_le ρ₂ t₂ T₁ [] fDT (fun q hq => by
          simpa using (Classical.choose_spec (hpick q) hq).1)
        have hpow_u : (2 ^ u - 1) + 2 ^ u = 2 ^ d - 1 := by
          have h1 : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by omega)
          rw [hd_eq, Nat.pow_succ 2 u]; omega
        have hpow_d : (2 ^ u - 1) * t + t₂ = (2 ^ d - 1) * t := by
          calc
            (2 ^ u - 1) * t + t₂ = ((2 ^ u - 1) + 2 ^ u) * t := by dsimp only [t₂]; ring
            _ = (2 ^ d - 1) * t := by rw [hpow_u]
        omega
      · apply DT.eval_bindRestrict C.eval ρ₁ ρ₂ fDT T₁ [] x (by simpa using hT₁live)
          (fun _ hp => by cases hp) List.nodup_nil
        intro q hq
        simpa using (Classical.choose_spec (hpick q) hq).2 x
    have hleaf_bd : ∀ q ∈ leaves, restrProb p₂ (P_leaf q) ≤ (1 / 2 : ℚ) ^ t₂ * (2 : ℚ) ^ k := by
      intro q hq
      obtain ⟨Cq, hCq_up, hCq_w, hCq_wf, hCq_ev⟩ := hT₁leaves q hq
      have hrew_ev : ∀ ρ₂ : Restr n, P_leaf q ρ₂ ↔ ¬ HasDTDepth Cq.eval ρ₂ t₂ := by
        intro ρ₂; simp only [P_leaf, HasDTDepth]; constructor
        · intro h ⟨T₂, h2d, h2e⟩; apply h
          refine ⟨T₂, h2d, fun x => by rw [h2e x, applyRestr_compRestr, ← hCq_ev]⟩
        · intro h ⟨T₂, h2d, h2e⟩; apply h
          refine ⟨T₂, h2d, fun x => by rw [h2e x, hCq_ev, ← applyRestr_compRestr]⟩
      apply restrProb_le_cast _ (fun _ => Classical.propDecidable _) rfl hrew_ev
      have hp2_w : p₂ = 1 / (256 * ((2 * r₀ : Nat) : ℚ)) := by
        dsimp only [p₂]; push_cast; ring
      cases hout : Cq.output
      · rename_i b
        have hhas : ∀ ρ₂ : Restr n, HasDTDepth Cq.eval ρ₂ t₂ := fun _ =>
          ⟨DT.leaf b, Nat.zero_le t₂, fun x => by
            simp [HybridGC0.eval, hout, LayerWire.eval, DT.eval]⟩
        exact le_trans
          (le_of_eq (restrProb_eq_zero_of_forall_not p₂ _ (fun _ => Classical.propDecidable _)
            (fun ρ₂ hbad => hbad (hhas ρ₂))))
          (by positivity)
      · rename_i l
        have ht2_1 : 1 ≤ t₂ := Nat.mul_pos (Nat.one_le_pow u 2 (by omega)) ht
        have hhas : ∀ ρ₂ : Restr n, HasDTDepth Cq.eval ρ₂ t₂ := fun ρ₂ =>
          ⟨litDT l ρ₂, le_trans (litDT_spec l ρ₂).1 ht2_1, fun x => by
            simp only [HybridGC0.eval, hout, LayerWire.eval]
            exact (litDT_spec l ρ₂).2 x⟩
        exact le_trans
          (le_of_eq (restrProb_eq_zero_of_forall_not p₂ _ (fun _ => Classical.propDecidable _)
            (fun ρ₂ hbad => hbad (hhas ρ₂))))
          (by positivity)
      · rename_i idx
        have hidx : idx < Cq.baseLayer.length := by
          have := hCq_wf.2; simpa [hCq_up, hout] using this
        have hnode_ev : ∀ x, Cq.eval x = Cq.baseLayer[idx].eval x := by
          intro x
          simp [HybridGC0.eval, hCq_up, hout, LayeredGC0.evalLayers, LayerWire.eval,
            List.getD_eq_getElem?_getD, hidx]
        have hsingle := kumar23_single_switching_hybrid_rp hp₂0 hp₂1 Cq.baseLayer[idx]
          (hCq_w _ (List.getElem_mem hidx)) (t := t₂)
        have hiff_s : ∀ ρ₂ : Restr n,
            ¬ HasDTDepth Cq.eval ρ₂ t₂ ↔ ¬ HasDTDepth Cq.baseLayer[idx].eval ρ₂ t₂ := fun ρ₂ =>
          not_congr
            ⟨fun ⟨T, hT1, hT2⟩ => ⟨T, hT1, fun x => by rw [hT2 x, hnode_ev (applyRestr ρ₂ x)]⟩,
             fun ⟨T, hT1, hT2⟩ => ⟨T, hT1, fun x => by
                rw [hT2 x]; exact (hnode_ev (applyRestr ρ₂ x)).symm⟩⟩
        have h32 : 32 * p₂ * ((2 * r₀ : Nat) : ℚ) = 1 / 8 := by rw [hp2_w]; field_simp; ring
        have hpow : (1 / 8 : ℚ) ^ (t₂ + 1) ≤ (1 / 2 : ℚ) ^ t₂ := by
          have hle1 : (1 / 8 : ℚ) ^ (t₂ + 1) ≤ (1 / 2 : ℚ) ^ (t₂ + 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hle2 : (1 / 2 : ℚ) ^ (t₂ + 1) ≤ (1 / 2 : ℚ) ^ t₂ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t₂)
          exact le_trans hle1 hle2
        exact restrProb_le_cast (fun _ => Classical.propDecidable _)
          (fun _ => Classical.propDecidable _) rfl hiff_s
          (le_trans hsingle (by rw [h32]; exact mul_le_mul_of_nonneg_right hpow (by positivity)))
    have hmono := restrProb_mono hp₂0 hp₂1 himp
    have hunion := restrProb_exists_mem_le hp₂0 hp₂1 leaves P_leaf
      ((1 / 2 : ℚ) ^ t₂ * (2 : ℚ) ^ k) hleaf_bd
    have hll_q : (leaves.length : ℚ) ≤ (2 : ℚ) ^ ((2 ^ u - 1) * t) := by exact_mod_cast hleaf_len
    have hcancel : (2 : ℚ) ^ ((2 ^ u - 1) * t) * ((1 / 2 : ℚ) ^ t₂ * (2 : ℚ) ^ k) =
        (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k := by
      have h2u : (2 ^ u - 1) + 1 = 2 ^ u := by
        have := Nat.one_le_pow u 2 (by omega); omega
      have ht2_eq : t₂ = (2 ^ u - 1) * t + t := by
        calc
          t₂ = 2 ^ u * t := rfl
          _ = ((2 ^ u - 1) + 1) * t := by rw [h2u]
          _ = (2 ^ u - 1) * t + t := by ring
      rw [ht2_eq, pow_add]
      have h2 : (2 : ℚ) ^ ((2 ^ u - 1) * t) * (1 / 2 : ℚ) ^ ((2 ^ u - 1) * t) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        _ = ((2 : ℚ) ^ ((2 ^ u - 1) * t) * (1 / 2 : ℚ) ^ ((2 ^ u - 1) * t)) *
              ((1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k) := by ring
        _ = (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k := by rw [h2]; ring
    exact le_trans hmono (le_trans hunion (by rw [← hcancel]; exact mul_le_mul_of_nonneg_right hll_q (by positivity)))
  have hts := restrProb_two_stage_bound hp₁0 hp₁1 hp₂0 hp₂1
    (fun ρ₁ => ¬ HasCollapsedLeafHybrid C ρ₁ (2 * r₀) ((2 ^ u - 1) * t))
    (fun ρ => ¬ HasDTDepth C.eval ρ ((2 ^ d - 1) * t))
    hBad₁' hGood (by positivity)
  have h1_2k : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
  have hd_ge : (u : ℚ) ≤ (d : ℚ) := by rw [hd_eq]; push_cast; linarith
  have h1t : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ t := by positivity
  have h4u : 4 * (u : ℚ) * (1 / 2 : ℚ) ^ t ≤ 4 * (d : ℚ) * ((1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k) := by
    have hmul_k : (1 / 2 : ℚ) ^ t ≤ (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k :=
      le_mul_of_one_le_right h1t h1_2k
    have hmu : (u : ℚ) * (1 / 2 : ℚ) ^ t ≤ (d : ℚ) * ((1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k) :=
      mul_le_mul hd_ge hmul_k h1t (by positivity)
    linarith
  have hring : 4 * (d : ℚ) * ((1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k) + (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k =
      (4 * (d : ℚ) + 1) * (1 / 2 : ℚ) ^ t * (2 : ℚ) ^ k := by ring
  exact restrProb_le_cast _ _ hp_eq (fun _ => Iff.rfl)
    (le_trans hts (by rw [← hring]; exact add_le_add h4u le_rfl))

/-- **`Kumar '23` Corollary 32 (`LayeredGC0` Depth Collapse, `[KUM23-E2]` & `[P2-KUM23-E8]`):**
For any well-formed `C : LayeredGC0 n k` with `1 ≤ k`, `2 ≤ C.depth`, `C.gateCount ≤ m` (`1 ≤ m`),
and ANY `T : Nat`, under `p = (1 / 256) * (1 / (512 * (k + Nat.log 2 m + 1))) ^ (C.depth - 1)`:
`Pr_{ρ ~ R_p}[¬ HasDTDepth C.eval ρ T] ≤ (4 * d + 1) * 2^{-⌊T / (2^d - 1)⌋} * 2^k`. -/
theorem kumar23_cor32_layered_collapse {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (C : LayeredGC0 n k) (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m)
    (T : Nat) :
    let d := C.depth
    let r₀ := k + Nat.log 2 m + 1
    let p : ℚ := (1 / 256 : ℚ) * (1 / (512 * (r₀ : ℚ))) ^ (d - 1)
    @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ T) (fun _ => Classical.propDecidable _) ≤
      (4 * (d : ℚ) + 1) * (1 / 2 : ℚ) ^ (T / (2 ^ d - 1)) * (2 : ℚ) ^ k := by
  classical
  intro d r₀ p
  have hne : C.layers ≠ [] := by intro h; rw [LayeredGC0.depth, h] at hd; simp at hd
  obtain ⟨Ch, hCd, hCs, hCw, hCwf, hCev⟩ : ∃ Ch : HybridGC0 n k,
      Ch.depth = C.depth ∧ Ch.effectiveSize = C.gateCount ∧ Ch.HasWidth 1 ∧
      Ch.WellFormed ∧ ∀ x : Fin n → Bool, Ch.eval x = C.eval x :=
    ⟨C.toHybrid, C.toHybrid_spec hwf hne⟩
  have hr0_1 : 1 ≤ r₀ := by dsimp only [r₀]; omega
  have hr0_q : (1 : ℚ) ≤ (r₀ : ℚ) := by exact_mod_cast hr0_1
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    have hb1 : (1 / (512 * (r₀ : ℚ))) ^ (d - 1) ≤ 1 := by
      apply pow_le_one₀ (by positivity); rw [div_le_one (by positivity)]; linarith
    nlinarith [show (0 : ℚ) ≤ (1 / (512 * (r₀ : ℚ))) ^ (d - 1) from by positivity]
  let t := T / (2 ^ d - 1)
  by_cases ht0 : t = 0
  · have ht0' : T / (2 ^ d - 1) = 0 := ht0
    rw [ht0', pow_zero, mul_one]
    have hle1 : @restrProb n p (fun ρ => ¬ HasDTDepth C.eval ρ T)
        (fun _ => Classical.propDecidable _) ≤ 1 := by
      unfold restrProb
      calc
        _ ≤ ∑ ρ : Restr n, restrWeight p ρ :=
          Finset.sum_le_sum (fun ρ _ => by split_ifs <;> simp [restrWeight_nonneg hp0 hp1 ρ])
        _ = 1 := sum_restrWeight p
    have h2k : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have hd1 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hmul_le : (2 ^ d - 1) * t ≤ T := Nat.mul_div_le T (2 ^ d - 1)
    have himp : ∀ ρ : Restr n, ¬ HasDTDepth C.eval ρ T →
        ¬ HasDTDepth Ch.eval ρ ((2 ^ Ch.depth - 1) * t) := by
      intro ρ hbad ⟨T0, hTd, hTe⟩; apply hbad
      refine ⟨T0, le_trans hTd (hCd ▸ hmul_le), fun x => ?_⟩
      rw [hTe x, hCev]
    have hcor := kumar23_cor32_hybrid_collapse hk hm (le_refl 1) ht1 Ch (hCd ▸ hd)
      hCw hCwf (hCs ▸ hsz)
    dsimp only at hcor
    rw [hCd] at hcor
    have hp_eq : p = (1 / (256 * ((1 : Nat) : ℚ))) * (1 / (512 * (r₀ : ℚ))) ^ (d - 1) := by
      dsimp only [p]; norm_num
    have hmono : restrProb p (fun ρ => ¬ HasDTDepth C.eval ρ T) ≤
        restrProb p (fun ρ => ¬ HasDTDepth Ch.eval ρ ((2 ^ Ch.depth - 1) * t)) :=
      restrProb_mono hp0 hp1 himp
    rw [hCd] at hmono
    exact restrProb_le_cast _ _ rfl (fun _ => Iff.rfl)
      (le_trans hmono (restrProb_le_cast _ _ hp_eq (fun _ => Iff.rfl) hcor))

end PNP.Kumar23MultiSwitchingAndDepthCollapseCore
