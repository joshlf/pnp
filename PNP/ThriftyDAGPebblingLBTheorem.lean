/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticIncrementalBPCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Thrifty DAG-Evaluation Lower Bounds via Zero-Loss Pebbling and Replay Advice

This module proves Theorems 1 and 2 of Dustin Wehr (*Lower bound for deterministic
semantic-incremental branching programs solving GEN*, `https://arxiv.org/abs/1101.2705`,
Section 4.1–4.2):

1. **Query Ordering on Hard Inputs (`Section 1`):**
   - `de_sink_queried_on_hard`: every `I ∈ HardInputSet G k` queries `G.sink` before halting.
   - `de_children_queried_before_parent_on_hard` (Wehr Lemma 1 / Lemma 3): on any hard input,
     every query to an internal node `u` is preceded along the path by queries to both children
     of `u`.
2. **Bottleneck Critical State (`Section 2`):**
   - `wehrRootStep`, `wehrCritStep`, `wehrCritState`: compiles each hard input's computation
     into a zero-loss `BlackPebTrace G (wehrMaxPeb B I (wehrRootStep ...))` (`s = p`), proves
     `pebCost G ≤ wehrMaxPeb ...`, and proves `wehrCritStep < B.haltTime I` via
     `2 ≤ (wehrPebCfg ... t_root).length`.
3. **Constructive Two-Player Replay Injection and Thrifty Lower Bounds (`Section 3`):**
   - `replayEncode` / `replayDecode`: deterministic advice encoder/decoder mapping each hard
     input `I` with critical state `r` injectively into `Fin (G.numVerts - p) → Fin k`, proving
     `|D_r| ≤ k ^ (G.numVerts - p)` (Wehr Lemma 2).
   - `thrifty_bp_easyinputs_lower_bound` (Wehr Theorem 2): any `k`-way BP (`k ≥ 2`) that is
     thrifty on `HardInputSet G k` and agrees with `DEProblem G k` on `HardInputSet G k` has at
     least `k ^ p` states (for any `p` with `∀ s, BlackPebblable G s → p ≤ s`, and in particular
     `p = pebCost G`).
   - `thrifty_bp_lower_bound` (Wehr Theorem 1): full-domain specialization.
-/

namespace PNP

namespace ThriftyDAGPebblingLBTheorem

open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.SemanticIncrementalBPCore

/-! ## Section 1: Query Ordering on Hard Inputs (Wehr Lemma 1 / Lemma 3) -/

/-- Underlying DAG vertex of a `DEVar G k`. -/
def DEVar.node {G : PebDAG} {k : Nat} : DEVar G k → Fin G.numVerts
  | .leaf u => u.node
  | .internal u _ _ => u.node

/-- Every hard input `I ∈ D_{G, k}` visits a step strictly before halting that queries `G.sink`,
assuming `G` is connected, `2 ≤ G.numVerts`, `2 ≤ k`, and `B` is correct on `IsHardInput`. -/
theorem de_sink_queried_on_hard {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) :
    ∃ t < B.haltTime I, queriedNode B I t = G.sink := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨v₁, v₂, hpsink⟩ := hc.sink_nonleaf h2
  let var0 : DEVar G k :=
    .internal ⟨G.sink, by simp [hpsink]⟩ (deNodeVal I v₁) (deNodeVal I v₂)
  let newVal : Fin k := if (deNodeVal I G.sink).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let J : DEInput G k := fun x => if x = var0 then newVal else I x
  have hval_ne_sink : ∀ v : Fin G.numVerts, v ≠ G.sink → deNodeVal J v = deNodeVal I v := by
    intro v hvne
    obtain ⟨m, hm⟩ := v
    induction m using Nat.strong_induction_on with
    | h m ih =>
        let w : Fin G.numVerts := ⟨m, hm⟩
        have hwne : w ≠ G.sink := hvne
        have hw_lt : w.val < G.sink.val := by
          have hle := (hc w).val_le
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact absurd (Fin.ext heq) hwne
          · exact hlt
        cases hp : G.parents w with
        | none =>
            rw [deNodeVal_leaf J w hp, deNodeVal_leaf I w hp]
            have hnevar : DEVar.leaf ⟨w, hp⟩ ≠ var0 := by
              intro heq
              exact hwne (congrArg DEVar.node heq)
            change (if DEVar.leaf ⟨w, hp⟩ = var0 then newVal else I (.leaf ⟨w, hp⟩)) = _
            simp [hnevar]
        | some ab =>
            rcases ab with ⟨a, b⟩
            have hac := G.acyclic w a b hp
            have hane : a ≠ G.sink := by
              intro h; rw [h] at hac; exact absurd hac.1 (by omega)
            have hbne : b ≠ G.sink := by
              intro h; rw [h] at hac; exact absurd hac.2 (by omega)
            have iha := ih a.val hac.1 a.isLt hane
            have ihb := ih b.val hac.2 b.isLt hbne
            rw [deNodeVal_internal J w a b hp, deNodeVal_internal I w a b hp, iha, ihb]
            have hnevar : DEVar.internal ⟨w, by simp [hp]⟩ (deNodeVal I a) (deNodeVal I b) ≠
                var0 := by
              intro heq
              exact hwne (congrArg DEVar.node heq)
            change (if DEVar.internal ⟨w, by simp [hp]⟩ (deNodeVal I a) (deNodeVal I b) = var0
              then newVal else _) = _
            simp [hnevar]
  have hv₁_ne : v₁ ≠ G.sink := by
    have hac := (G.acyclic G.sink v₁ v₂ hpsink).1
    intro h; rw [h] at hac; omega
  have hv₂_ne : v₂ ≠ G.sink := by
    have hac := (G.acyclic G.sink v₁ v₂ hpsink).2
    intro h; rw [h] at hac; omega
  have hJsink : deNodeVal J G.sink = newVal := by
    rw [deNodeVal_internal J G.sink v₁ v₂ hpsink, hval_ne_sink v₁ hv₁_ne, hval_ne_sink v₂ hv₂_ne]
    change (if DEVar.internal ⟨G.sink, by simp [hpsink]⟩ (deNodeVal I v₁) (deNodeVal I v₂) = var0
      then newVal else _) = newVal
    simp [var0]
  have hJhard : IsHardInput J := by
    intro u a₁ a₂ c₁ c₂ hp hne
    by_cases hus : u.node = G.sink
    · have hpsink' : G.parents G.sink = some (c₁, c₂) := by simpa [hus] using hp
      rw [hpsink] at hpsink'
      have hpair := Prod.mk.inj (Option.some.inj hpsink')
      rcases hpair with ⟨rfl, rfl⟩
      rw [hval_ne_sink v₁ hv₁_ne, hval_ne_sink v₂ hv₂_ne] at hne
      have hnevar : DEVar.internal u a₁ a₂ ≠ var0 := by
        intro heq
        dsimp only [var0] at heq
        injection heq with _ ha₁ ha₂
        exact hne (Prod.ext ha₁ ha₂)
      change (if DEVar.internal u a₁ a₂ = var0 then newVal else I (.internal u a₁ a₂)).val = 0
      simp only [hnevar, ↓reduceIte]
      exact hI u a₁ a₂ v₁ v₂ hp hne
    · have hule : u.node.val < G.sink.val := by
        have hle := (hc u.node).val_le
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact absurd (Fin.ext heq) hus
        · exact hlt
      have hac := G.acyclic u.node c₁ c₂ hp
      have hc1ne : c₁ ≠ G.sink := by intro h; rw [h] at hac; omega
      have hc2ne : c₂ ≠ G.sink := by intro h; rw [h] at hac; omega
      rw [hval_ne_sink c₁ hc1ne, hval_ne_sink c₂ hc2ne] at hne
      have hnevar : DEVar.internal u a₁ a₂ ≠ var0 := by
        intro heq
        exact hus (congrArg DEVar.node heq)
      change (if DEVar.internal u a₁ a₂ = var0 then newVal else I (.internal u a₁ a₂)).val = 0
      simp only [hnevar, ↓reduceIte]
      exact hI u a₁ a₂ c₁ c₂ hp hne
  have hagree : ∀ t' < B.haltTime I,
      I (B.var (B.stateAt I t')) = J (B.var (B.stateAt I t')) := by
    intro t' ht'
    have hqne := hnone t' ht'
    have hnevar : B.var (B.stateAt I t') ≠ var0 := by
      intro heq
      apply hqne
      unfold queriedNode
      rw [heq]
    change I (B.var (B.stateAt I t')) =
      if B.var (B.stateAt I t') = var0 then newVal else I (B.var (B.stateAt I t'))
    simp [hnevar]
  have hpath := B.stateAt_eq_of_agree_prefix I J (B.haltTime I) hagree
  have hleJI : B.haltTime J ≤ B.haltTime I := by
    apply Nat.find_min' (B.halts J)
    change B.isSink (B.stateAt J (B.haltTime I)) = true
    rw [hpath _ le_rfl]
    exact B.isSink_stateAt_haltTime I
  have hhaltJ : B.haltTime J = B.haltTime I := by
    apply le_antisymm hleJI
    apply Nat.find_min' (B.halts I)
    change B.isSink (B.stateAt I (B.haltTime J)) = true
    rw [← hpath _ hleJI]
    exact B.isSink_stateAt_haltTime J
  have heval_eq : B.eval J = B.eval I := by
    unfold KWayBP.eval
    rw [hhaltJ, hpath _ le_rfl]
  rw [hcorr J hJhard, hcorr I hI] at heval_eq
  unfold DEProblem at heval_eq
  rw [hJsink] at heval_eq
  dsimp only [newVal] at heval_eq
  split_ifs at heval_eq with hz
  · simp [hz] at heval_eq
  · simp [hz] at heval_eq

/-- **Wehr Lemma 1 / Lemma 3 on `HardInputSet`:** on any hard input `I ∈ D_{G, k}`, every
step `t < B.haltTime I` querying an internal node `u` is preceded by queries to both children
of `u` at steps `< t`. -/
theorem de_children_queried_before_parent_on_hard {G : PebDAG} {k : Nat}
    (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k) (hthrifty : IsThriftyOn B IsHardInput)
    {I : DEInput G k} (hI : IsHardInput I) :
    ∀ t < B.haltTime I, ∀ v₁ v₂ : Fin G.numVerts,
      G.parents (queriedNode B I t) = some (v₁, v₂) →
      (∃ s₁ < t, queriedNode B I s₁ = v₁) ∧ (∃ s₂ < t, queriedNode B I s₂ = v₂) := by
  classical
  by_contra hfail
  push Not at hfail
  have hex : ∃ t, t < B.haltTime I ∧ ∃ v₁ v₂,
      G.parents (queriedNode B I t) = some (v₁, v₂) ∧
      ¬ ((∃ s₁ < t, queriedNode B I s₁ = v₁) ∧ (∃ s₂ < t, queriedNode B I s₂ = v₂)) := by
    obtain ⟨t, ht, v₁, v₂, hp, hmiss⟩ := hfail
    exact ⟨t, ht, v₁, v₂, hp, fun h =>
      let ⟨s₂, hs₂, hq₂⟩ := h.2
      hmiss h.1 s₂ hs₂ hq₂⟩
  let t_min := Nat.find hex
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨ht_min, v₁, v₂, hp_min, hmiss_min⟩
  have hbad_child : ∀ v : Fin G.numVerts, PebIsChild G v (queriedNode B I t_min) →
      (¬ ∃ s < t_min, queriedNode B I s = v) → False := by
    intro v hvch hnov
    let a : Fin k := if (deNodeVal I v).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha_ne : a ≠ deNodeVal I v := by
      intro heq
      dsimp only [a] at heq
      split_ifs at heq with hz
      · have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
    let Ia : DEInput G k := fun var =>
      match var with
      | .leaf x => if x.node = v then a else I (.leaf x)
      | .internal x c₁ c₂ =>
          if x.node = v then
            match G.parents v with
            | none => (⟨0, by omega⟩ : Fin k)
            | some (p₁, p₂) =>
                if (c₁, c₂) = (deNodeVal I p₁, deNodeVal I p₂) then a else (⟨0, by omega⟩ : Fin k)
          else if PebReach G v x.node then (⟨0, by omega⟩ : Fin k)
          else I (.internal x c₁ c₂)
    have hval_not_reach : ∀ w : Fin G.numVerts, ¬ PebReach G v w →
        deNodeVal Ia w = deNodeVal I w := by
      intro w hnot
      obtain ⟨m, hm⟩ := w
      induction m using Nat.strong_induction_on with
      | h m ih =>
          let u : Fin G.numVerts := ⟨m, hm⟩
          have hune : u ≠ v := fun h => hnot (h ▸ PebReach.refl v)
          cases hp : G.parents u with
          | none =>
              rw [deNodeVal_leaf Ia u hp, deNodeVal_leaf I u hp]
              change (if u = v then a else I (.leaf ⟨u, hp⟩)) = _
              simp [hune]
          | some ab =>
              rcases ab with ⟨p₁, p₂⟩
              have hac := G.acyclic u p₁ p₂ hp
              have hnot1 : ¬ PebReach G v p₁ := fun hr =>
                hnot (PebReach.step hr ⟨p₁, p₂, hp, Or.inl rfl⟩)
              have hnot2 : ¬ PebReach G v p₂ := fun hr =>
                hnot (PebReach.step hr ⟨p₁, p₂, hp, Or.inr rfl⟩)
              have ih1 := ih p₁.val hac.1 p₁.isLt hnot1
              have ih2 := ih p₂.val hac.2 p₂.isLt hnot2
              have hnotu : ¬ PebReach G v u := hnot
              rw [deNodeVal_internal Ia u p₁ p₂ hp, deNodeVal_internal I u p₁ p₂ hp, ih1, ih2]
              change (if u = v then _ else if PebReach G v u then (⟨0, by omega⟩ : Fin k)
                else _) = _
              simp only [hune, hnotu, ↓reduceIte]
    have hval_v : deNodeVal Ia v = a := by
      cases hpv : G.parents v with
      | none =>
          rw [deNodeVal_leaf Ia v hpv]
          simp [Ia]
      | some pq =>
          rcases pq with ⟨p₁, p₂⟩
          have hac := G.acyclic v p₁ p₂ hpv
          have hnot1 : ¬ PebReach G v p₁ := fun hr => by
            have := hr.val_le; omega
          have hnot2 : ¬ PebReach G v p₂ := fun hr => by
            have := hr.val_le; omega
          rw [deNodeVal_internal Ia v p₁ p₂ hpv, hval_not_reach p₁ hnot1, hval_not_reach p₂ hnot2]
          change (if v = v then match G.parents v with | none => _ | some (q₁, q₂) => _ else _) = a
          simp [hpv]
    have hIa_hard : IsHardInput Ia := by
      intro x c₁ c₂ p₁ p₂ hp hne
      by_cases hxv : x.node = v
      · have hpv : G.parents v = some (p₁, p₂) := by simpa [hxv] using hp
        have hac := G.acyclic v p₁ p₂ hpv
        have hnot1 : ¬ PebReach G v p₁ := fun hr => by have := hr.val_le; omega
        have hnot2 : ¬ PebReach G v p₂ := fun hr => by have := hr.val_le; omega
        rw [hval_not_reach p₁ hnot1, hval_not_reach p₂ hnot2] at hne
        have heq_val : (Ia (.internal x c₁ c₂)).val = 0 := by
          dsimp only [Ia]
          simp [hxv, hpv, hne]
        exact heq_val
      · by_cases hreach : PebReach G v x.node
        · have heq_val : (Ia (.internal x c₁ c₂)).val = 0 := by
            dsimp only [Ia]
            simp [hxv, hreach]
          exact heq_val
        · have hnot1 : ¬ PebReach G v p₁ := fun hr =>
            hreach (PebReach.step hr ⟨p₁, p₂, hp, Or.inl rfl⟩)
          have hnot2 : ¬ PebReach G v p₂ := fun hr =>
            hreach (PebReach.step hr ⟨p₁, p₂, hp, Or.inr rfl⟩)
          rw [hval_not_reach p₁ hnot1, hval_not_reach p₂ hnot2] at hne
          have heq_val : Ia (.internal x c₁ c₂) = I (.internal x c₁ c₂) := by
            dsimp only [Ia]
            simp [hxv, hreach]
          rw [heq_val]
          exact hI x c₁ c₂ p₁ p₂ hp hne
    have hno_reach_prefix : ∀ {w : Fin G.numVerts}, PebReach G v w →
        ∀ s < t_min, queriedNode B I s = w → False := by
      intro w hreach
      induction hreach with
      | refl =>
          intro s hs hqs
          exact hnov ⟨s, hs, hqs⟩
      | @step b c hvb hbc ih =>
          intro s hs hqs
          have hs_halt : s < B.haltTime I := lt_trans hs ht_min
          have hmin := Nat.find_min hex hs
          push Not at hmin
          rcases hbc with ⟨a₁, a₂, hpc, hb⟩
          rw [← hqs] at hpc
          obtain ⟨⟨s₁, hs₁, hq₁⟩, ⟨s₂, hs₂, hq₂⟩⟩ := hmin hs_halt a₁ a₂ hpc
          rcases hb with rfl | rfl
          · exact ih s₁ (lt_trans hs₁ hs) hq₁
          · exact ih s₂ (lt_trans hs₂ hs) hq₂
    have hagree : ∀ s < t_min,
        I (B.var (B.stateAt I s)) = Ia (B.var (B.stateAt I s)) := by
      intro s hs
      have hnot : ¬ PebReach G v (queriedNode B I s) := fun hr =>
        hno_reach_prefix hr s hs rfl
      cases hvar : B.var (B.stateAt I s) with
      | leaf x =>
          have hq : queriedNode B I s = x.node := by unfold queriedNode; rw [hvar]
          rw [hq] at hnot
          have hxne : x.node ≠ v := fun h => hnot (h ▸ PebReach.refl v)
          change I (.leaf x) = if x.node = v then a else I (.leaf x)
          simp [hxne]
      | internal x c₁ c₂ =>
          have hq : queriedNode B I s = x.node := by unfold queriedNode; rw [hvar]
          rw [hq] at hnot
          have hxne : x.node ≠ v := fun h => hnot (h ▸ PebReach.refl v)
          change I (.internal x c₁ c₂) =
            if x.node = v then _ else if PebReach G v x.node then _ else I (.internal x c₁ c₂)
          simp [hxne, hnot]
    have hpath := B.stateAt_eq_of_agree_prefix I Ia t_min hagree
    have ht_min_Ia : t_min < B.haltTime Ia := by
      by_contra hge
      have hle : B.haltTime Ia ≤ t_min := Nat.le_of_not_lt hge
      have hfalse := B.isSink_stateAt_lt_haltTime I (lt_of_le_of_lt hle ht_min)
      have htrue := B.isSink_stateAt_haltTime Ia
      rw [hpath (B.haltTime Ia) hle, hfalse] at htrue
      cases htrue
    obtain ⟨u, a₁, a₂, hu_node, hvar⟩ := queriedNode_internal rfl hp_min
    have hvar_Ia : B.var (B.stateAt Ia t_min) = .internal u a₁ a₂ := by
      rw [hpath t_min le_rfl, hvar]
    have hp_u : G.parents u.node = some (v₁, v₂) := hu_node ▸ hp_min
    have hthI := hthrifty I hI t_min ht_min u a₁ a₂ v₁ v₂ hvar hp_u
    have hthIa := hthrifty Ia hIa_hard t_min ht_min_Ia u a₁ a₂ v₁ v₂ hvar_Ia hp_u
    rcases hvch with ⟨a, b, hpu, hEq⟩
    rw [hp_min] at hpu
    have hpair := Prod.mk.inj (Option.some.inj hpu)
    rcases hpair with ⟨rfl, rfl⟩
    rcases hEq with rfl | rfl
    · exact ha_ne (hval_v.symm.trans (hthIa.1.trans hthI.1.symm))
    · exact ha_ne (hval_v.symm.trans (hthIa.2.trans hthI.2.symm))
  by_cases h1 : ∃ s₁ < t_min, queriedNode B I s₁ = v₁
  · have h2 : ¬ ∃ s₂ < t_min, queriedNode B I s₂ = v₂ := fun h2 => hmiss_min ⟨h1, h2⟩
    exact hbad_child v₂ ⟨v₁, v₂, hp_min, Or.inr rfl⟩ h2
  · exact hbad_child v₁ ⟨v₁, v₂, hp_min, Or.inl rfl⟩ h1

/-! ## Section 2: Bottleneck Critical Step and Critical State on Hard Inputs -/

open Classical in
/-- Earliest step `< B.haltTime I` on `I ∈ D_{G, k}` that queries `G.sink`. -/
noncomputable def wehrRootStep {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) : Nat :=
  Nat.find (de_sink_queried_on_hard hc h2 hk B hcorr hI)

open Classical in
/-- `wehrRootStep < B.haltTime I` and queries `G.sink`. -/
theorem wehrRootStep_spec {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) :
    wehrRootStep hc h2 hk B hcorr hI < B.haltTime I ∧
      queriedNode B I (wehrRootStep hc h2 hk B hcorr hI) = G.sink := by
  unfold wehrRootStep
  exact Nat.find_spec (de_sink_queried_on_hard hc h2 hk B hcorr hI)

/-- Peak pebble count along `I`'s compiled trace is at least `pebCost G`. -/
theorem pebCost_le_wehrMaxPeb {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) :
    pebCost G ≤ wehrMaxPeb B I (wehrRootStep hc h2 hk B hcorr hI) := by
  have hspec := wehrRootStep_spec hc h2 hk B hcorr hI
  have hchild : ∀ t ≤ wehrRootStep hc h2 hk B hcorr hI, ∀ v₁ v₂,
      G.parents (queriedNode B I t) = some (v₁, v₂) →
      (∃ s₁ < t, queriedNode B I s₁ = v₁) ∧ (∃ s₂ < t, queriedNode B I s₂ = v₂) :=
    fun t ht => de_children_queried_before_parent_on_hard hk B hthrifty hI t
      (lt_of_le_of_lt ht hspec.1)
  have htr := wehrPebTrace_to_blackPebTrace hc B I _ hspec.2 hchild
  exact pebCost_le ⟨htr⟩

/-- At `t_root`, both children of `G.sink` hold pebbles in `wehrPebCfg`, so at least `2`
pebbles are present at `t_root`. -/
theorem two_le_length_wehrPebCfg_root {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) :
    2 ≤ (wehrPebCfg B I (wehrRootStep hc h2 hk B hcorr hI)
      (wehrRootStep hc h2 hk B hcorr hI)).length := by
  classical
  set t_root := wehrRootStep hc h2 hk B hcorr hI
  have hspec := wehrRootStep_spec hc h2 hk B hcorr hI
  obtain ⟨v₁, v₂, hpsink⟩ := hc.sink_nonleaf h2
  have hne : v₁ ≠ v₂ := G.distinct_parents G.sink v₁ v₂ hpsink
  have hpsink' : G.parents (queriedNode B I t_root) = some (v₁, v₂) := by
    rw [hspec.2]; exact hpsink
  obtain ⟨⟨s₁, hs₁, hq₁⟩, ⟨s₂, hs₂, hq₂⟩⟩ :=
    de_children_queried_before_parent_on_hard hk B hthrifty hI t_root hspec.1 v₁ v₂ hpsink'
  have hmem_child : ∀ c : Fin G.numVerts, (∃ s < t_root, queriedNode B I s = c) →
      PebIsChild G c (queriedNode B I t_root) →
      c ∈ wehrPebCfg B I t_root t_root := by
    intro c hex hch
    rw [mem_wehrPebCfg_le B I le_rfl]
    let S_prev := (Finset.range t_root).filter (fun s => queriedNode B I s = c)
    have hSne : S_prev.Nonempty := by
      obtain ⟨s, hs, hqs⟩ := hex
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hqs⟩⟩
    let s_max := S_prev.max' hSne
    have hmem := Finset.max'_mem S_prev hSne
    obtain ⟨hs_rng, hqs⟩ := Finset.mem_filter.mp hmem
    have hs_lt : s_max < t_root := Finset.mem_range.mp hs_rng
    have hc_ne : c ≠ G.sink := by
      intro heq; subst heq; exact hc.not_isChild_sink _ hch
    refine ⟨hc_ne, s_max, hs_lt, hqs, t_root, le_rfl, le_rfl, hch, ?_⟩
    intro t'' ht''1 ht''2 hq''
    have hmem'' : t'' ∈ S_prev := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht''2, hq''⟩
    have hle'' : t'' ≤ s_max := Finset.le_max' S_prev t'' hmem''
    omega
  have hm1 : v₁ ∈ wehrPebCfg B I t_root t_root :=
    hmem_child v₁ ⟨s₁, hs₁, hq₁⟩ ⟨v₁, v₂, hpsink', Or.inl rfl⟩
  have hm2 : v₂ ∈ wehrPebCfg B I t_root t_root :=
    hmem_child v₂ ⟨s₂, hs₂, hq₂⟩ ⟨v₁, v₂, hpsink', Or.inr rfl⟩
  have hsubF : ({v₁, v₂} : Finset (Fin G.numVerts)) ⊆ (wehrPebCfg B I t_root t_root).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard12 : ({v₁, v₂} : Finset (Fin G.numVerts)).card = 2 :=
    Finset.card_pair hne
  have hleF := Finset.card_le_card hsubF
  have hleL := List.toFinset_card_le (wehrPebCfg B I t_root t_root)
  omega

private theorem exists_eq_foldr_max {xs : List Nat} (hne : xs ≠ []) :
    ∃ x ∈ xs, x = xs.foldr max 0 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      cases rest with
      | nil =>
          refine ⟨a, List.mem_cons_self, ?_⟩
          simp
      | cons b rest2 =>
          obtain ⟨y, hy_mem, hy_eq⟩ := ih (List.cons_ne_nil b rest2)
          set m := (b :: rest2).foldr max 0
          have hfold : (a :: b :: rest2).foldr max 0 = max a m := rfl
          rw [hfold]
          by_cases hle : a ≤ m
          · refine ⟨y, List.mem_cons_of_mem a hy_mem, ?_⟩
            rw [hy_eq, Nat.max_eq_right hle]
          · refine ⟨a, List.mem_cons_self, ?_⟩
            rw [Nat.max_eq_left (Nat.le_of_not_le hle)]

/-- Peak pebble count `wehrMaxPeb B I t_root` is attained at some step `t ≤ t_root + 1`. -/
theorem exists_wehrMaxPeb_step {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (I : DEInput G k) (t_root : Nat) :
    ∃ t ≤ t_root + 1, (wehrPebCfg B I t_root t).length = wehrMaxPeb B I t_root := by
  let L := (List.range (t_root + 2)).map (fun t => (wehrPebCfg B I t_root t).length)
  have hne : L ≠ [] := by simp [L]
  obtain ⟨x, hx_mem, hx_eq⟩ := exists_eq_foldr_max hne
  rw [List.mem_map] at hx_mem
  obtain ⟨t, ht_rng, rfl⟩ := hx_mem
  rw [List.mem_range] at ht_rng
  exact ⟨t, by omega, hx_eq⟩

open Classical in
/-- Earliest step `t ≤ t_root + 1` achieving peak pebble count `wehrMaxPeb B I t_root`. -/
noncomputable def wehrCritStep {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) : Nat :=
  Nat.find (exists_wehrMaxPeb_step B I (wehrRootStep hc h2 hk B hcorr hI))

open Classical in
/-- `wehrCritStep` achieves `wehrMaxPeb` and satisfies `wehrCritStep ≤ wehrRootStep < B.haltTime I`. -/
theorem wehrCritStep_spec {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) :
    wehrCritStep hc h2 hk B hcorr hI ≤ wehrRootStep hc h2 hk B hcorr hI ∧
      wehrCritStep hc h2 hk B hcorr hI < B.haltTime I ∧
      (wehrPebCfg B I (wehrRootStep hc h2 hk B hcorr hI)
        (wehrCritStep hc h2 hk B hcorr hI)).length =
        wehrMaxPeb B I (wehrRootStep hc h2 hk B hcorr hI) := by
  set t_root := wehrRootStep hc h2 hk B hcorr hI
  have hspec := Nat.find_spec (exists_wehrMaxPeb_step B I (wehrRootStep hc h2 hk B hcorr hI))
  have hcrit_le : wehrCritStep hc h2 hk B hcorr hI ≤ t_root + 1 := hspec.1
  have hcrit_len :
      (wehrPebCfg B I t_root (wehrCritStep hc h2 hk B hcorr hI)).length =
        wehrMaxPeb B I t_root := hspec.2
  have h2root := two_le_length_wehrPebCfg_root hc h2 hk B hthrifty hcorr hI
  have hle_max := length_wehrPebCfg_le_max B I (t_root := t_root) (t := t_root) (Nat.le_succ t_root)
  have h2m : 2 ≤ wehrMaxPeb B I t_root := le_trans h2root hle_max
  have hlast_len : (wehrPebCfg B I t_root (t_root + 1)).length = 1 := by
    unfold wehrPebCfg
    simp [show ¬ (t_root + 1 ≤ t_root) by omega]
  have hne_last : wehrCritStep hc h2 hk B hcorr hI ≠ t_root + 1 := by
    intro heq
    rw [heq, hlast_len] at hcrit_len
    omega
  have hle_root : wehrCritStep hc h2 hk B hcorr hI ≤ t_root :=
    Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hcrit_le hne_last)
  have hroot_spec := wehrRootStep_spec hc h2 hk B hcorr hI
  exact ⟨hle_root, lt_of_le_of_lt hle_root hroot_spec.1, hcrit_len⟩

/-- Critical non-output state `r^I = B.stateAt I (wehrCritStep ...)` for `I ∈ D_{G, k}`. -/
noncomputable def wehrCritState {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) : Fin B.size :=
  B.stateAt I (wehrCritStep hc h2 hk B hcorr hI)

/-! ## Section 3: Replay Advice Injection (Wehr Lemma 2) and Thrifty Lower Bounds (Theorems 1–2) -/

/-- Deduce values of both children of the node queried at state `q`, if `q` queries an internal
variable `f_u(a₁, a₂)` and those children are not yet recorded in `known`. -/
def deduceKnown {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (q : Fin B.size)
    (known : Fin G.numVerts → Option (Fin k)) : Fin G.numVerts → Option (Fin k) :=
  match B.var q with
  | .leaf _ => known
  | .internal u a₁ a₂ =>
      match G.parents u.node with
      | none => known
      | some (v₁, v₂) =>
          let k1 := fun x => if x = v₁ ∧ (known v₁).isNone then some a₁ else known x
          fun x => if x = v₂ ∧ (k1 v₂).isNone then some a₂ else k1 x

/-- Vertex queried at branching program state `q`. -/
def queryVert {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (q : Fin B.size) :
    Fin G.numVerts :=
  match B.var q with
  | .leaf u => u.node
  | .internal u _ _ => u.node

/-- `queryVert B (B.stateAt I t)` equals `queriedNode B I t`. -/
@[simp] theorem queryVert_stateAt {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (I : DEInput G k) (t : Nat) : queryVert B (B.stateAt I t) = queriedNode B I t := rfl

/-- Monotonicity of `deduceKnown`: previously known entries are preserved. -/
theorem deduceKnown_of_some {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (q : Fin B.size)
    {known : Fin G.numVerts → Option (Fin k)} {x : Fin G.numVerts} {a : Fin k}
    (hx : known x = some a) : deduceKnown B q known x = some a := by
  unfold deduceKnown
  cases hvar : B.var q with
  | leaf _ => exact hx
  | internal u a₁ a₂ =>
      dsimp only
      cases hp : G.parents u.node with
      | none => exact hx
      | some p =>
          rcases p with ⟨v₁, v₂⟩
          have hupd_some : ∀ (p : Fin G.numVerts) (val : Fin k)
              (f : Fin G.numVerts → Option (Fin k)),
              f x = some a →
              (if x = p ∧ (f p).isNone = true then some val else f x) = some a := by
            intro p val f hfx
            by_cases hcond : x = p ∧ (f p).isNone = true
            · rcases hcond with ⟨rfl, hn⟩
              rw [hfx] at hn
              cases hn
            · simp only [hcond, ↓reduceIte]
              exact hfx
          dsimp only
          exact hupd_some v₂ a₂
            (fun z => if z = v₁ ∧ (known v₁).isNone = true then some a₁ else known z)
            (hupd_some v₁ a₁ known hx)

/-- `deduceKnown` does not modify the entry at `queryVert B q`. -/
theorem deduceKnown_queryVert {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (q : Fin B.size)
    (known : Fin G.numVerts → Option (Fin k)) :
    deduceKnown B q known (queryVert B q) = known (queryVert B q) := by
  unfold deduceKnown queryVert
  cases hvar : B.var q with
  | leaf _ => rfl
  | internal u a₁ a₂ =>
      dsimp only
      cases hp : G.parents u.node with
      | none => rfl
      | some p =>
          rcases p with ⟨v₁, v₂⟩
          have hac := G.acyclic u.node v₁ v₂ hp
          have hne1 : u.node ≠ v₁ := fun h => by rw [h] at hac; exact absurd hac.1 (by omega)
          have hne2 : u.node ≠ v₂ := fun h => by rw [h] at hac; exact absurd hac.2 (by omega)
          dsimp only
          simp only [eq_false hne1, eq_false hne2, false_and, ↓reduceIte]

/-- After `deduceKnown` at an internal state querying `u` with child `c`, `c` is `isSome`. -/
theorem deduceKnown_child_isSome {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (q : Fin B.size) (known : Fin G.numVerts → Option (Fin k)) {c : Fin G.numVerts}
    (hch : PebIsChild G c (queryVert B q)) : (deduceKnown B q known c).isSome = true := by
  rcases hch with ⟨a, b, hpar, hEq⟩
  unfold deduceKnown
  obtain ⟨y, hy⟩ : ∃ y, B.var q = y := ⟨_, rfl⟩
  rw [hy]
  unfold queryVert at hpar
  rw [hy] at hpar
  cases y with
  | leaf x =>
      dsimp only at hpar
      have hl := x.isLeaf
      rw [hpar] at hl
      cases hl
  | internal u a₁ a₂ =>
      dsimp only at hpar ⊢
      rw [hpar]
      dsimp only
      have hupd : ∀ (p : Fin G.numVerts) (val : Fin k)
          (f : Fin G.numVerts → Option (Fin k)) (x : Fin G.numVerts),
          (f x).isSome = true ∨ x = p →
          ((if x = p ∧ (f p).isNone = true then some val else f x)).isSome = true := by
        intro p val f x hx
        by_cases hcond : x = p ∧ (f p).isNone = true
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          rcases hx with hx | rfl
          · exact hx
          · cases hfx : f x with
            | none => simp [hfx] at hcond
            | some _ => simp
      rcases hEq with rfl | rfl
      · exact hupd b a₂ (fun z => if z = c ∧ (known c).isNone = true then some a₁ else known z)
          c (Or.inl (hupd c a₁ known c (Or.inr rfl)))
      · exact hupd c a₂ (fun z => if z = a ∧ (known a).isNone = true then some a₁ else known z)
          c (Or.inr rfl)

/-- If `known` is sound wrt `deNodeVal I` and `B` is thrifty on `I` at `q = B.stateAt I t`,
`deduceKnown` remains sound wrt `deNodeVal I`. -/
theorem deduceKnown_sound {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput) {I : DEInput G k} (hI : IsHardInput I)
    {t : Nat} (ht : t < B.haltTime I) {known : Fin G.numVerts → Option (Fin k)}
    (hsound : ∀ v b, known v = some b → b = deNodeVal I v) :
    ∀ v b, deduceKnown B (B.stateAt I t) known v = some b → b = deNodeVal I v := by
  intro v b hvb
  unfold deduceKnown at hvb
  obtain ⟨y, hy⟩ : ∃ y, B.var (B.stateAt I t) = y := ⟨_, rfl⟩
  rw [hy] at hvb
  cases y with
  | leaf _ => exact hsound v b hvb
  | internal u a₁ a₂ =>
      dsimp only at hvb
      cases hp : G.parents u.node with
      | none =>
          rw [hp] at hvb
          exact hsound v b hvb
      | some p =>
          rcases p with ⟨v₁, v₂⟩
          rw [hp] at hvb
          dsimp only at hvb
          have hth := hthrifty I hI t ht u a₁ a₂ v₁ v₂ hy hp
          let k1 : Fin G.numVerts → Option (Fin k) :=
            fun x => if x = v₁ ∧ (known v₁).isNone then some a₁ else known x
          have hk1_sound : ∀ x c, k1 x = some c → c = deNodeVal I x := by
            intro x c hxc
            dsimp only [k1] at hxc
            split_ifs at hxc with h1
            · obtain rfl := Option.some.inj hxc
              exact h1.1 ▸ hth.1.symm
            · exact hsound x c hxc
          change (if v = v₂ ∧ (k1 v₂).isNone = true then some a₂ else k1 v) = some b at hvb
          split_ifs at hvb with h2
          · obtain rfl := Option.some.inj hvb
            exact h2.1 ▸ hth.2.symm
          · exact hk1_sound v b hvb

/-- State of Player 1's replay encoder. -/
structure ReplayEncodeState (G : PebDAG) (k : Nat) (B : KWayBP (DEVar G k) k) where
  -- Current state of the branching program.
  q : Fin B.size
  -- Node values deduced or received so far.
  known : Fin G.numVerts → Option (Fin k)
  -- Advice words emitted so far.
  adv : List (Fin k)
  -- Vertices whose values were emitted into `adv` (in emission order).
  recVerts : List (Fin G.numVerts)

/-- Single step of Player 1's replay encoder. -/
def replayEncodeStep {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (st : ReplayEncodeState G k B) : ReplayEncodeState G k B :=
  if B.isSink st.q then st
  else
    let k1 := deduceKnown B st.q st.known
    let u := queryVert B st.q
    match k1 u with
    | some a => ⟨B.next st.q a, k1, st.adv, st.recVerts⟩
    | none =>
        let val := deNodeVal I u
        ⟨B.next st.q val, fun x => if x = u then some val else k1 x,
          st.adv ++ [val], st.recVerts ++ [u]⟩

/-- Iterate `replayEncodeStep` for `steps` steps from initial state `st`. -/
def replayEncodeFrom {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (st : ReplayEncodeState G k B) : Nat → ReplayEncodeState G k B
  | 0 => st
  | s + 1 => replayEncodeFrom B I (replayEncodeStep B I st) s

/-- State of Player 2's replay decoder (independent of `I`). -/
structure ReplayDecodeState (G : PebDAG) (k : Nat) (B : KWayBP (DEVar G k) k) where
  -- Current state of the branching program.
  q : Fin B.size
  -- Node values learned so far.
  known : Fin G.numVerts → Option (Fin k)
  -- Remaining advice words.
  rem : List (Fin k)

/-- Single step of Player 2's replay decoder. -/
def replayDecodeStep {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (st : ReplayDecodeState G k B) : ReplayDecodeState G k B :=
  if B.isSink st.q then st
  else
    let k1 := deduceKnown B st.q st.known
    let u := queryVert B st.q
    match k1 u with
    | some a => ⟨B.next st.q a, k1, st.rem⟩
    | none =>
        match st.rem with
        | [] => st
        | a :: rest =>
            ⟨B.next st.q a, fun x => if x = u then some a else k1 x, rest⟩

/-- Iterate `replayDecodeStep` for `steps` steps from initial state `st`. -/
def replayDecodeFrom {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (st : ReplayDecodeState G k B) : Nat → ReplayDecodeState G k B
  | 0 => st
  | s + 1 => replayDecodeFrom B (replayDecodeStep B st) s

/-- Suffix of advice words emitted during `s` steps starting from `st`. -/
def replayEncodeTail {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (st : ReplayEncodeState G k B) : Nat → List (Fin k)
  | 0 => []
  | s + 1 =>
      let st1 := replayEncodeStep B I st
      let w :=
        if B.isSink st.q then []
        else match deduceKnown B st.q st.known (queryVert B st.q) with
        | some _ => []
        | none => [deNodeVal I (queryVert B st.q)]
      w ++ replayEncodeTail B I st1 s

/-- `replayEncodeFrom` appends `replayEncodeTail` to `st.adv`. -/
theorem replayEncodeFrom_adv {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (I : DEInput G k) (st : ReplayEncodeState G k B) (s : Nat) :
    (replayEncodeFrom B I st s).adv = st.adv ++ replayEncodeTail B I st s := by
  induction s generalizing st with
  | zero => simp [replayEncodeFrom, replayEncodeTail]
  | succ s ih =>
      simp only [replayEncodeFrom, replayEncodeTail]
      rw [ih (replayEncodeStep B I st)]
      unfold replayEncodeStep
      by_cases hs : B.isSink st.q = true
      · simp [hs]
      · have hsf : B.isSink st.q = false := by
          cases h : B.isSink st.q <;> simp_all
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        cases hm : deduceKnown B st.q st.known (queryVert B st.q) with
        | some a => simp
        | none => simp [List.append_assoc]

/-- **Encoder–decoder synchronization:** running `replayDecodeFrom` on `tail ++ suffix`
recovers the exact final `(q, known)` of `replayEncodeFrom` and leaves `suffix` intact. -/
theorem replayDecodeFrom_sync {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (I : DEInput G k) (st : ReplayEncodeState G k B) (s : Nat) (suffix : List (Fin k)) :
    replayDecodeFrom B ⟨st.q, st.known, replayEncodeTail B I st s ++ suffix⟩ s =
      ⟨(replayEncodeFrom B I st s).q, (replayEncodeFrom B I st s).known, suffix⟩ := by
  induction s generalizing st with
  | zero => rfl
  | succ s ih =>
      by_cases hs : B.isSink st.q = true
      · have htail : replayEncodeTail B I st (s + 1) =
            replayEncodeTail B I (replayEncodeStep B I st) s := by
          simp [replayEncodeTail, hs]
        have hstep_enc : replayEncodeStep B I st = st := by simp [replayEncodeStep, hs]
        have hstep_dec :
            replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩ =
              ⟨st.q, st.known, replayEncodeTail B I (replayEncodeStep B I st) s ++ suffix⟩ := by
          simp [replayDecodeStep, hs, htail]
        change replayDecodeFrom B
            (replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩) s =
          ⟨(replayEncodeFrom B I (replayEncodeStep B I st) s).q,
           (replayEncodeFrom B I (replayEncodeStep B I st) s).known, suffix⟩
        rw [hstep_dec]
        simpa [hstep_enc] using ih (replayEncodeStep B I st)
      · have hsf : B.isSink st.q = false := by cases h : B.isSink st.q <;> simp_all
        cases hm : deduceKnown B st.q st.known (queryVert B st.q) with
        | some a =>
            have htail : replayEncodeTail B I st (s + 1) =
                replayEncodeTail B I (replayEncodeStep B I st) s := by
              simp [replayEncodeTail, hsf, hm]
            have hstep_enc : replayEncodeStep B I st =
                ⟨B.next st.q a, deduceKnown B st.q st.known, st.adv, st.recVerts⟩ := by
              simp [replayEncodeStep, hsf, hm]
            have hstep_dec :
                replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩ =
                  ⟨(replayEncodeStep B I st).q, (replayEncodeStep B I st).known,
                    replayEncodeTail B I (replayEncodeStep B I st) s ++ suffix⟩ := by
              simp [replayDecodeStep, hsf, hm, htail, hstep_enc]
            change replayDecodeFrom B
                (replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩) s =
              ⟨(replayEncodeFrom B I (replayEncodeStep B I st) s).q,
               (replayEncodeFrom B I (replayEncodeStep B I st) s).known, suffix⟩
            rw [hstep_dec]
            exact ih (replayEncodeStep B I st)
        | none =>
            have htail : replayEncodeTail B I st (s + 1) =
                deNodeVal I (queryVert B st.q) ::
                  replayEncodeTail B I (replayEncodeStep B I st) s := by
              simp [replayEncodeTail, hsf, hm]
            have hstep_enc : replayEncodeStep B I st =
                ⟨B.next st.q (deNodeVal I (queryVert B st.q)),
                  fun x => if x = queryVert B st.q then some (deNodeVal I (queryVert B st.q))
                    else deduceKnown B st.q st.known x,
                  st.adv ++ [deNodeVal I (queryVert B st.q)],
                  st.recVerts ++ [queryVert B st.q]⟩ := by
              simp [replayEncodeStep, hsf, hm]
            have hstep_dec :
                replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩ =
                  ⟨(replayEncodeStep B I st).q, (replayEncodeStep B I st).known,
                    replayEncodeTail B I (replayEncodeStep B I st) s ++ suffix⟩ := by
              simp [replayDecodeStep, hsf, hm, htail, hstep_enc]
            change replayDecodeFrom B
                (replayDecodeStep B ⟨st.q, st.known, replayEncodeTail B I st (s + 1) ++ suffix⟩) s =
              ⟨(replayEncodeFrom B I (replayEncodeStep B I st) s).q,
               (replayEncodeFrom B I (replayEncodeStep B I st) s).known, suffix⟩
            rw [hstep_dec]
            exact ih (replayEncodeStep B I st)

/-- Fill any unlearned entries of `known` along a duplicate-free list `xs` using `rem`. -/
def fillKnownList {n k : Nat} (hk : 1 ≤ k) (known : Fin n → Option (Fin k))
    (rem : List (Fin k)) : List (Fin n) → (Fin n → Fin k)
  | [] => fun v => (known v).getD ⟨0, hk⟩
  | u :: us =>
      match known u with
      | some _ => fillKnownList hk known rem us
      | none =>
          match rem with
          | [] => fun v => (known v).getD ⟨0, hk⟩
          | a :: rest =>
              fillKnownList hk (fun v => if v = u then some a else known v) rest us

private theorem fillKnownList_of_not_mem {n k : Nat} (hk : 1 ≤ k)
    (known : Fin n → Option (Fin k)) (rem : List (Fin k)) (us : List (Fin n))
    {v : Fin n} (hv : v ∉ us) {a : Fin k} (hka : known v = some a) :
    fillKnownList hk known rem us v = a := by
  induction us generalizing known rem with
  | nil => simp [fillKnownList, hka]
  | cons u us ih =>
      have hne : v ≠ u := fun h => hv (h ▸ List.mem_cons_self)
      have hv' : v ∉ us := fun h => hv (List.mem_cons_of_mem u h)
      simp only [fillKnownList]
      cases hku : known u with
      | some _ => exact ih known rem hv' hka
      | none =>
          cases rem with
          | nil => simp [hka]
          | cons b rest =>
              exact ih (fun x => if x = u then some b else known x) rest hv' (by simp [hne, hka])

/-- Soundness and completeness of `fillKnownList` on any duplicate-free list `xs`. -/
theorem fillKnownList_eq {n k : Nat} (hk : 1 ≤ k) (known : Fin n → Option (Fin k))
    (vals : Fin n → Fin k) (xs : List (Fin n)) (hnd : xs.Nodup) (pad : List (Fin k))
    (hsound : ∀ v a, known v = some a → a = vals v) :
    ∀ v ∈ xs, fillKnownList hk known
      ((xs.filter (fun u => (known u).isNone)).map vals ++ pad) xs v = vals v := by
  induction xs generalizing known with
  | nil => intro v hv; cases hv
  | cons u us ih =>
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      intro v hv
      simp only [fillKnownList]
      cases hku : known u with
      | some a =>
          have ha : a = vals u := hsound u a hku
          have hfilt : ((u :: us).filter (fun x => (known x).isNone)) =
              us.filter (fun x => (known x).isNone) := by
            simp [hku]
          rw [hfilt]
          rcases List.mem_cons.mp hv with rfl | hv_us
          · exact fillKnownList_of_not_mem hk known _ us hu_not (ha ▸ hku)
          · exact ih known hus_nd hsound v hv_us
      | none =>
          have hfilt : ((u :: us).filter (fun x => (known x).isNone)) =
              u :: us.filter (fun x => (known x).isNone) := by
            simp [hku]
          rw [hfilt, List.map_cons, List.cons_append]
          let known' : Fin n → Option (Fin k) := fun x => if x = u then some (vals u) else known x
          have hsound' : ∀ x b, known' x = some b → b = vals x := by
            intro x b hxb
            dsimp only [known'] at hxb
            split_ifs at hxb with hxu
            · subst hxu; exact (Option.some.inj hxb).symm
            · exact hsound x b hxb
          have hfilt' : us.filter (fun x => (known' x).isNone) =
              us.filter (fun x => (known x).isNone) := by
            apply List.filter_congr
            intro x hx
            have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
            simp [known', hxu]
          rcases List.mem_cons.mp hv with rfl | hv_us
          · exact fillKnownList_of_not_mem hk known' _ us hu_not (by simp [known'])
          · rw [← hfilt']
            exact ih known' hus_nd hsound' v hv_us

-- Helper lemma: one step of replayEncodeFrom at `m + 1` equals step after `m` steps.
private theorem replayEncodeFrom_succ_right {G : PebDAG} {k : Nat}
    (B : KWayBP (DEVar G k) k) (I : DEInput G k) (st : ReplayEncodeState G k B) (m : Nat) :
    replayEncodeFrom B I st (m + 1) = replayEncodeStep B I (replayEncodeFrom B I st m) := by
  induction m generalizing st with
  | zero => rfl
  | succ m ih => exact ih (replayEncodeStep B I st)

-- Step-by-step invariants for `replayEncodeFrom` starting at `t₀ = wehrCritStep`.
private theorem replayEncode_invariants {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I) (d : Nat) :
    (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).q =
      B.stateAt I (wehrCritStep hc h2 hk B hcorr hI + d) ∧
    (∀ v a, (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).known v =
          some a → a = deNodeVal I v) ∧
    ((replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).recVerts.Nodup ∧
     (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).recVerts.length =
      (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).adv.length) ∧
    (∀ v ∈ (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).recVerts,
      ((replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).known v).isSome =
        true) ∧
    (∀ v ∈ (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).recVerts,
      ∃ s < d, queriedNode B I (wehrCritStep hc h2 hk B hcorr hI + s) = v) ∧
    (∀ v a, (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d).known v =
          some a →
      ∀ d' ≥ d, (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ d').known v =
          some a) := by
  classical
  set t₀ := wehrCritStep hc h2 hk B hcorr hI
  have hstep_pres : ∀ (t : Nat) (st : ReplayEncodeState G k B),
      st.q = B.stateAt I (t₀ + t) →
      (∀ v a, st.known v = some a → a = deNodeVal I v) →
      (st.recVerts.Nodup ∧ st.recVerts.length = st.adv.length) →
      (∀ v ∈ st.recVerts, (st.known v).isSome = true) →
      (∀ v ∈ st.recVerts, ∃ s < t, queriedNode B I (t₀ + s) = v) →
      (replayEncodeStep B I st).q = B.stateAt I (t₀ + (t + 1)) ∧
      (∀ v a, (replayEncodeStep B I st).known v = some a → a = deNodeVal I v) ∧
      ((replayEncodeStep B I st).recVerts.Nodup ∧
        (replayEncodeStep B I st).recVerts.length = (replayEncodeStep B I st).adv.length) ∧
      (∀ v ∈ (replayEncodeStep B I st).recVerts, ((replayEncodeStep B I st).known v).isSome = true) ∧
      (∀ v ∈ (replayEncodeStep B I st).recVerts, ∃ s < t + 1, queriedNode B I (t₀ + s) = v) ∧
      (∀ v a, st.known v = some a → (replayEncodeStep B I st).known v = some a) := by
    intro t st hq hsound ⟨hnd, hlen⟩ hsome hrec
    by_cases hs : B.isSink st.q = true
    · have hst_eq : replayEncodeStep B I st = st := by
        unfold replayEncodeStep
        simp [hs]
      rw [hst_eq]
      have hq' : B.stateAt I (t₀ + (t + 1)) = B.stateAt I (t₀ + t) := by
        rw [← Nat.add_assoc, KWayBP.stateAt_succ]
        unfold KWayBP.step
        rw [← hq, hs]
        simp only [↓reduceIte]
      refine ⟨hq.trans hq'.symm, hsound, ⟨hnd, hlen⟩, hsome, ?_, fun _ _ h => h⟩
      intro v hv
      obtain ⟨s, hs_lt, hqs⟩ := hrec v hv
      exact ⟨s, Nat.lt_succ_of_lt hs_lt, hqs⟩
    · have hsf : B.isSink st.q = false := by cases h : B.isSink st.q <;> simp_all
      have hlt_halt : t₀ + t < B.haltTime I := by
        by_contra hge
        have hle : B.haltTime I ≤ t₀ + t := Nat.le_of_not_lt hge
        obtain ⟨delta, hd⟩ := Nat.exists_eq_add_of_le hle
        have htrue := B.isSink_stateAt_haltTime I
        have hs_eq := B.stateAt_add_of_isSink I htrue delta
        rw [hd, hs_eq] at hq
        rw [hq, htrue] at hsf
        cases hsf
      let k1 := deduceKnown B st.q st.known
      let u := queryVert B st.q
      have hk1_sound : ∀ v a, k1 v = some a → a = deNodeVal I v := by
        intro v a hva
        have h := deduceKnown_sound B hthrifty hI hlt_halt hsound v a
        dsimp only [k1] at hva
        rw [hq] at hva
        exact h hva
      have hstep_eq : ∀ val : Fin k, val = deNodeVal I u →
          B.next st.q val = B.stateAt I (t₀ + (t + 1)) := by
        intro val hval
        rw [← Nat.add_assoc, KWayBP.stateAt_succ]
        unfold KWayBP.step
        rw [← hq, hsf]
        congr 1
        dsimp only [u] at hval
        rw [hval, hq]
        unfold queryVert
        cases hvar : B.var (B.stateAt I (t₀ + t)) with
        | leaf x => exact deNodeVal_leaf I x.node x.isLeaf
        | internal x a₁ a₂ =>
            cases hp : G.parents x.node with
            | none =>
                have hi := x.isInternal
                rw [hp] at hi
                cases hi
            | some pq =>
                rcases pq with ⟨v₁, v₂⟩
                have hth := hthrifty I hI (t₀ + t) hlt_halt x a₁ a₂ v₁ v₂ hvar hp
                rw [deNodeVal_internal I x.node v₁ v₂ hp, hth.1, hth.2]
      cases hm : k1 u with
      | some a =>
          have hst_eq : replayEncodeStep B I st =
              ⟨B.next st.q a, k1, st.adv, st.recVerts⟩ := by
            unfold replayEncodeStep
            simp [hsf, hm, k1, u]
          rw [hst_eq]
          refine ⟨hstep_eq a (hk1_sound u a hm), hk1_sound, ⟨hnd, hlen⟩, ?_, ?_, ?_⟩
          · intro v hv
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome v hv)
            change (deduceKnown B st.q st.known v).isSome = true
            rw [deduceKnown_of_some B st.q hb]
            rfl
          · intro v hv
            obtain ⟨s, hs_lt, hqs⟩ := hrec v hv
            exact ⟨s, Nat.lt_succ_of_lt hs_lt, hqs⟩
          · intro v b hvb
            exact deduceKnown_of_some B st.q hvb
      | none =>
          have hu_not_known : st.known u = none := by
            rw [← deduceKnown_queryVert B st.q st.known]
            exact hm
          have hu_not_rec : u ∉ st.recVerts := by
            intro hmem
            have hs_is := hsome u hmem
            rw [hu_not_known] at hs_is
            cases hs_is
          have hst_eq : replayEncodeStep B I st =
              ⟨B.next st.q (deNodeVal I u), fun x => if x = u then some (deNodeVal I u) else k1 x,
                st.adv ++ [deNodeVal I u], st.recVerts ++ [u]⟩ := by
            unfold replayEncodeStep
            simp [hsf, hm, k1, u]
          rw [hst_eq]
          refine ⟨hstep_eq _ rfl, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · intro v b hvb
            dsimp only at hvb
            split_ifs at hvb with hvu
            · subst hvu; exact (Option.some.inj hvb).symm
            · exact hk1_sound v b hvb
          · exact hnd.append (List.nodup_singleton u) (by simp [hu_not_rec])
          · simp [hlen]
          · intro v hv
            simp only [List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome v hv)
              have hkb : k1 v = some b := deduceKnown_of_some B st.q hb
              by_cases hvu : v = u
              · subst hvu; rw [hu_not_known] at hb; cases hb
              · simp [hvu, hkb]
            · simp
          · intro v hv
            simp only [List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · obtain ⟨s, hs_lt, hqs⟩ := hrec v hv
              exact ⟨s, Nat.lt_succ_of_lt hs_lt, hqs⟩
            · refine ⟨t, Nat.lt_succ_self t, ?_⟩
              dsimp only [u]; rw [hq]; rfl
          · intro v b hvb
            have hkb : k1 v = some b := deduceKnown_of_some B st.q hvb
            by_cases hvu : v = u
            · subst hvu; rw [hu_not_known] at hvb; cases hvb
            · simp [hvu, hkb]
  have hgen : ∀ (s t : Nat) (st : ReplayEncodeState G k B),
      st.q = B.stateAt I (t₀ + t) →
      (∀ v a, st.known v = some a → a = deNodeVal I v) →
      (st.recVerts.Nodup ∧ st.recVerts.length = st.adv.length) →
      (∀ v ∈ st.recVerts, (st.known v).isSome = true) →
      (∀ v ∈ st.recVerts, ∃ j < t, queriedNode B I (t₀ + j) = v) →
      (replayEncodeFrom B I st s).q = B.stateAt I (t₀ + (t + s)) ∧
      (∀ v a, (replayEncodeFrom B I st s).known v = some a → a = deNodeVal I v) ∧
      ((replayEncodeFrom B I st s).recVerts.Nodup ∧
        (replayEncodeFrom B I st s).recVerts.length = (replayEncodeFrom B I st s).adv.length) ∧
      (∀ v ∈ (replayEncodeFrom B I st s).recVerts,
        ((replayEncodeFrom B I st s).known v).isSome = true) ∧
      (∀ v ∈ (replayEncodeFrom B I st s).recVerts,
        ∃ j < t + s, queriedNode B I (t₀ + j) = v) := by
    intro s
    induction s with
    | zero =>
        intro t st hq hsound hnd hsome hrec
        exact ⟨hq, hsound, hnd, hsome, hrec⟩
    | succ s ih =>
        intro t st hq hsound hnd hsome hrec
        obtain ⟨hq1, hsound1, hnd1, hsome1, hrec1, _⟩ :=
          hstep_pres t st hq hsound hnd hsome hrec
        obtain ⟨hq2, hsound2, hnd2, hsome2, hrec2⟩ :=
          ih (t + 1) (replayEncodeStep B I st) hq1 hsound1 hnd1 hsome1 hrec1
        change (replayEncodeFrom B I (replayEncodeStep B I st) s).q =
            B.stateAt I (t₀ + (t + (s + 1))) ∧ _
        rw [show t + (s + 1) = (t + 1) + s by omega]
        exact ⟨hq2, hsound2, hnd2, hsome2, hrec2⟩
  have hbase := hgen d 0 ⟨B.stateAt I t₀, fun _ => none, [], []⟩ rfl (fun _ _ h => by cases h)
    ⟨List.nodup_nil, rfl⟩ (fun _ h => by cases h) (fun _ h => by cases h)
  rw [Nat.zero_add] at hbase
  have hmono_gen : ∀ (d1 d2 : Nat), d1 ≤ d2 →
      ∀ v a, (replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ d1).known v = some a →
        (replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ d2).known v = some a := by
    intro d1 d2 hdd v a hva
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hdd
    clear hdd
    induction s generalizing v a with
    | zero => exact hva
    | succ s ih =>
        rw [← Nat.add_assoc, replayEncodeFrom_succ_right]
        obtain ⟨hq', hsound', hnd', hsome', hrec'⟩ := hgen (d1 + s) 0
          ⟨B.stateAt I t₀, fun _ => none, [], []⟩ rfl (fun _ _ h => by cases h)
          ⟨List.nodup_nil, rfl⟩ (fun _ h => by cases h) (fun _ h => by cases h)
        rw [Nat.zero_add] at hq' hrec'
        exact (hstep_pres (d1 + s) _ hq' hsound' hnd' hsome' hrec').2.2.2.2.2 v a (ih v a hva)
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2,
    fun v a hva d' hdd' => hmono_gen d d' hdd' v a hva⟩

/-- Bottleneck nodes are deduced before ever being queried, so they are learned in `finalKnown`
and never emitted into `recVerts`, giving `adv.length + unlearned.length ≤ G.numVerts - p`. -/
theorem replayEncode_bottleneck_and_advice_bound {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    {I : DEInput G k} (hI : IsHardInput I)
    {p : Nat} (hp : p ≤ wehrMaxPeb B I (wehrRootStep hc h2 hk B hcorr hI)) :
    (replayEncodeFrom B I
        ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩ B.size).adv.length +
      ((List.finRange G.numVerts).filter (fun v =>
        ((replayEncodeFrom B I
          ⟨B.stateAt I (wehrCritStep hc h2 hk B hcorr hI), fun _ => none, [], []⟩
          B.size).known v).isNone)).length ≤ G.numVerts - p := by
  classical
  set t_root := wehrRootStep hc h2 hk B hcorr hI
  set t₀ := wehrCritStep hc h2 hk B hcorr hI
  set stEnd := replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ B.size
  set unlearned := (List.finRange G.numVerts).filter (fun v => (stEnd.known v).isNone)
  have hcrit := wehrCritStep_spec hc h2 hk B hthrifty hcorr hI
  have hroot := wehrRootStep_spec hc h2 hk B hcorr hI
  have hInvEnd := replayEncode_invariants hc h2 hk B hthrifty hcorr hI B.size
  let BN : Finset (Fin G.numVerts) := (wehrPebCfg B I t_root t₀).toFinset
  have hBN_card : p ≤ BN.card := by
    have hnd := wehrPebCfg_nodup B I t_root t₀
    have heq := List.toFinset_card_of_nodup hnd
    change (wehrPebCfg B I t_root t₀).toFinset.card = (wehrPebCfg B I t_root t₀).length at heq
    rw [heq, hcrit.2.2]
    exact hp
  have hBN_prop : ∀ v ∈ BN, (stEnd.known v).isSome = true ∧ v ∉ stEnd.recVerts := by
    intro v hv
    rw [List.mem_toFinset, mem_wehrPebCfg_le B I hcrit.1] at hv
    obtain ⟨_, t', ht₀t', ht'r, hch, hno⟩ := wehrHasPebble_fact1 B I hv
    let d' := t' - t₀
    have hd'_lt : d' < B.size := by
      have := lt_of_le_of_lt ht'r hroot.1
      have := B.haltTime_lt_size I
      omega
    have ht'_eq : t₀ + d' = t' := by omega
    have hInv_d' := replayEncode_invariants hc h2 hk B hthrifty hcorr hI d'
    set st_d' := replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ d'
    have hnot_rec_d' : v ∉ st_d'.recVerts := by
      intro hmem
      obtain ⟨s, hs_lt, hqs⟩ := hInv_d'.2.2.2.2.1 v hmem
      exact hno (t₀ + s) (by omega) (by omega) hqs
    set st_next := replayEncodeStep B I st_d'
    have hst_next_eq :
        st_next = replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ (d' + 1) :=
      (replayEncodeFrom_succ_right B I _ d').symm
    have hnot_sink : B.isSink st_d'.q = false := by
      rw [hInv_d'.1, ht'_eq]
      exact B.isSink_stateAt_lt_haltTime I (lt_of_le_of_lt ht'r hroot.1)
    have hch' : PebIsChild G v (queryVert B st_d'.q) := by
      rw [hInv_d'.1, ht'_eq]
      exact hch
    have hknown_next : (st_next.known v).isSome = true := by
      dsimp only [st_next]
      unfold replayEncodeStep
      simp only [hnot_sink, Bool.false_eq_true, ↓reduceIte]
      have hk1 : (deduceKnown B st_d'.q st_d'.known v).isSome = true :=
        deduceKnown_child_isSome B st_d'.q st_d'.known hch'
      cases hm : deduceKnown B st_d'.q st_d'.known (queryVert B st_d'.q) with
      | some a => exact hk1
      | none =>
          dsimp only
          by_cases hvq : v = queryVert B st_d'.q
          · simp [hvq]
          · simp [hvq, hk1]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hknown_next
    have hInv_d'1 := replayEncode_invariants hc h2 hk B hthrifty hcorr hI (d' + 1)
    have hb' : (replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ (d' + 1)).known v =
        some b := by
      simpa [← hst_next_eq] using hb
    have hEnd_b := hInv_d'1.2.2.2.2.2 v b hb' B.size (by omega)
    have hEnd_some : (stEnd.known v).isSome = true := by rw [hEnd_b]; rfl
    have hnot_rec_end : v ∉ stEnd.recVerts := by
      have hstep_sub : ∀ (st' : ReplayEncodeState G k B) x,
          x ∈ (replayEncodeStep B I st').recVerts →
          x ∈ st'.recVerts ∨
            (B.isSink st'.q = false ∧
              deduceKnown B st'.q st'.known (queryVert B st'.q) = none ∧
              x = queryVert B st'.q) := by
        intro st' x hx
        unfold replayEncodeStep at hx
        dsimp only at hx
        by_cases hsk : B.isSink st'.q = true
        · simp only [hsk, ↓reduceIte] at hx
          exact Or.inl hx
        · have hskf : B.isSink st'.q = false := by cases h : B.isSink st'.q <;> simp_all
          simp only [hskf, Bool.false_eq_true, ↓reduceIte] at hx
          obtain ⟨dk, hdk⟩ : ∃ dk, deduceKnown B st'.q st'.known (queryVert B st'.q) = dk :=
            ⟨_, rfl⟩
          rw [hdk] at hx
          cases dk with
          | some _ => exact Or.inl hx
          | none =>
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact Or.inl hx
              · exact Or.inr ⟨hskf, hdk, rfl⟩
      have hnever : ∀ m, v ∉ (replayEncodeFrom B I
          ⟨B.stateAt I t₀, fun _ => none, [], []⟩ (d' + m)).recVerts := by
        intro m
        induction m with
        | zero => exact hnot_rec_d'
        | succ m ih =>
            rw [← Nat.add_assoc, replayEncodeFrom_succ_right]
            intro hx
            rcases hstep_sub _ v hx with hprev | ⟨_, hnone, hveq⟩
            · exact ih hprev
            · by_cases hm0 : m = 0
              · subst hm0
                rcases hch' with ⟨a₁, a₂, hpar, hEq⟩
                have hac := G.acyclic (queryVert B st_d'.q) a₁ a₂ hpar
                have hst_eq :
                    replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ (d' + 0) =
                      st_d' := rfl
                rw [hst_eq] at hveq
                rcases hEq with rfl | rfl <;> rw [hveq] at hac <;> omega
              · have hm1 : d' + 1 ≤ d' + m := by omega
                have hknown_m := hInv_d'1.2.2.2.2.2 v b hb' (d' + m) hm1
                set st_m := replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ (d' + m)
                have hkv : deduceKnown B st_m.q st_m.known v = some b :=
                  deduceKnown_of_some B st_m.q hknown_m
                rw [← hveq, hkv] at hnone
                cases hnone
      have hB : B.size = d' + (B.size - d') := by omega
      have hmem : v ∉ (replayEncodeFrom B I
          ⟨B.stateAt I t₀, fun _ => none, [], []⟩ B.size).recVerts := by
        rw [hB]
        exact hnever (B.size - d')
      exact hmem
    exact ⟨hEnd_some, hnot_rec_end⟩
  let recSet : Finset (Fin G.numVerts) := stEnd.recVerts.toFinset
  let learnedSet : Finset (Fin G.numVerts) :=
    Finset.univ.filter (fun v => (stEnd.known v).isSome)
  have hrec_card : recSet.card = stEnd.adv.length := by
    rw [List.toFinset_card_of_nodup hInvEnd.2.2.1.1, hInvEnd.2.2.1.2]
  have hBN_sub : BN ⊆ learnedSet := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hBN_prop v hv).1⟩
  have hrec_sub : recSet ⊆ learnedSet := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hInvEnd.2.2.2.1 v (List.mem_toFinset.mp hv)⟩
  have hdisj : Disjoint BN recSet := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (hBN_prop v hv1).2 (List.mem_toFinset.mp hv2)
  have hsum_le : BN.card + recSet.card ≤ learnedSet.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hBN_sub hrec_sub)
  have hunl_card : unlearned.length + learnedSet.card = G.numVerts := by
    have hnd : unlearned.Nodup := (List.nodup_finRange G.numVerts).filter _
    have htoF : unlearned.toFinset.card = unlearned.length :=
      List.toFinset_card_of_nodup hnd
    have hcomp : unlearned.toFinset = Finset.univ \ learnedSet := by
      ext v
      simp only [unlearned, learnedSet, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, Finset.mem_sdiff, Finset.mem_univ]
      cases hkv : stEnd.known v <;> simp [hkv]
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin G.numVerts)) learnedSet
    have hinter : Finset.univ ∩ learnedSet = learnedSet := Finset.univ_inter learnedSet
    rw [hinter, ← hcomp, htoF] at hsplit
    simpa using hsplit
  change stEnd.adv.length + unlearned.length ≤ G.numVerts - p
  omega

/-- Complete advice vector in `Fin (G.numVerts - p) → Fin k` produced by Player 1 for `I ∈ D_r`. -/
noncomputable def replayEncodeVec {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    (p : Nat) {I : DEInput G k} (hI : IsHardInput I) :
    Fin (G.numVerts - p) → Fin k :=
  let t₀ := wehrCritStep hc h2 hk B hcorr hI
  let stEnd := replayEncodeFrom B I ⟨B.stateAt I t₀, fun _ => none, [], []⟩ B.size
  let unlearned := (List.finRange G.numVerts).filter (fun v => (stEnd.known v).isNone)
  let raw := stEnd.adv ++ unlearned.map (deNodeVal I)
  fun j =>
    if hj : j.val < raw.length then raw[j.val] else ⟨0, by omega⟩

/-- Player 2's full decoder mapping any `r : Fin B.size` and advice vector `Fin (G.numVerts - p) → Fin k`
to a node-value assignment `Fin G.numVerts → Fin k`. -/
def replayDecodeVals {G : PebDAG} (k : Nat) (hk : 1 ≤ k) (B : KWayBP (DEVar G k) k)
    (p : Nat) (r : Fin B.size) (vec : Fin (G.numVerts - p) → Fin k) :
    Fin G.numVerts → Fin k :=
  let advList := (List.finRange (G.numVerts - p)).map vec
  let stEnd := replayDecodeFrom B ⟨r, fun _ => none, advList⟩ B.size
  fillKnownList hk stEnd.known stEnd.rem (List.finRange G.numVerts)

/-- **Replay round-trip:** for every `I ∈ D_{G, k}` with `p ≤ wehrMaxPeb` and `wehrCritState = r`,
`replayDecodeVals` applied to `replayEncodeVec` recovers `deNodeVal I` identically. -/
theorem replayDecodeVals_encodeVec {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    (p : Nat) {I : DEInput G k} (hI : IsHardInput I)
    (hp : p ≤ wehrMaxPeb B I (wehrRootStep hc h2 hk B hcorr hI)) :
    replayDecodeVals k (by omega) B p (wehrCritState hc h2 hk B hcorr hI)
      (replayEncodeVec hc h2 hk B hcorr p hI) = deNodeVal I := by
  classical
  have hk1 : 1 ≤ k := by omega
  set t₀ := wehrCritStep hc h2 hk B hcorr hI
  set r := wehrCritState hc h2 hk B hcorr hI
  set st0 : ReplayEncodeState G k B := ⟨B.stateAt I t₀, fun _ => none, [], []⟩
  set stEnd := replayEncodeFrom B I st0 B.size
  set unlearned := (List.finRange G.numVerts).filter (fun v => (stEnd.known v).isNone)
  set raw := stEnd.adv ++ unlearned.map (deNodeVal I)
  have hbound := replayEncode_bottleneck_and_advice_bound hc h2 hk B hthrifty hcorr hI hp
  have hraw_len : raw.length ≤ G.numVerts - p := by
    simpa [raw, stEnd, st0, t₀, unlearned] using hbound
  let pad := List.replicate ((G.numVerts - p) - raw.length) (⟨0, by omega⟩ : Fin k)
  have hadvList : (List.finRange (G.numVerts - p)).map
      (replayEncodeVec hc h2 hk B hcorr p hI) = raw ++ pad := by
    apply List.ext_getElem
    · simp [pad]; omega
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_finRange]
      unfold replayEncodeVec
      let full := raw ++ pad
      change (if hj : i < raw.length then raw[i] else (⟨0, by omega⟩ : Fin k)) = full[i]
      by_cases hi : i < raw.length
      · simp only [hi, ↓reduceDIte]
        dsimp only [full]
        symm
        rw [List.getElem_append_left hi]
      · have hge : raw.length ≤ i := Nat.le_of_not_lt hi
        simp only [hi, ↓reduceDIte]
        dsimp only [full]
        symm
        rw [List.getElem_append_right hge, List.getElem_replicate]
  have htail : replayEncodeTail B I st0 B.size = stEnd.adv := by
    have h := replayEncodeFrom_adv B I st0 B.size
    change stEnd.adv = ([] : List (Fin k)) ++ replayEncodeTail B I st0 B.size at h
    simpa using h.symm
  let suffix := unlearned.map (deNodeVal I) ++ pad
  have hraw_pad : raw ++ pad = replayEncodeTail B I st0 B.size ++ suffix := by
    rw [htail]
    simp [raw, suffix, List.append_assoc]
  have hsync := replayDecodeFrom_sync B I st0 B.size suffix
  have hInv := replayEncode_invariants hc h2 hk B hthrifty hcorr hI B.size
  unfold replayDecodeVals
  dsimp only
  rw [hadvList, hraw_pad]
  change fillKnownList hk1
      (replayDecodeFrom B ⟨st0.q, st0.known, replayEncodeTail B I st0 B.size ++ suffix⟩ B.size).known
      (replayDecodeFrom B ⟨st0.q, st0.known, replayEncodeTail B I st0 B.size ++ suffix⟩ B.size).rem
      (List.finRange G.numVerts) = deNodeVal I
  rw [hsync]
  funext v
  exact fillKnownList_eq hk1 stEnd.known (deNodeVal I) (List.finRange G.numVerts)
    (List.nodup_finRange G.numVerts) pad hInv.2.1 v (List.mem_finRange v)

open Classical in
/-- **Wehr Lemma 2:** for every critical state `r : Fin B.size` and every `p ≤ pebCost G`,
the number of hard inputs in `HardInputSet G k` with critical state `r` is at most
`k ^ (G.numVerts - p)`. -/
theorem card_hardInput_fiber_le {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    (p : Nat) (hp : p ≤ pebCost G) (r : Fin B.size) :
    ((HardInputSet G k).filter (fun I =>
      if hI : IsHardInput I then wehrCritState hc h2 hk B hcorr hI = r else False)).card ≤
      k ^ (G.numVerts - p) := by
  let Dr := (HardInputSet G k).filter (fun I =>
    if hI : IsHardInput I then wehrCritState hc h2 hk B hcorr hI = r else False)
  let f : { I : DEInput G k // I ∈ Dr } → (Fin (G.numVerts - p) → Fin k) := fun x =>
    let hx := (Finset.mem_filter.mp x.2).1
    let hI := mem_HardInputSet_iff.mp hx
    replayEncodeVec hc h2 hk B hcorr p hI
  have hinj : Function.Injective f := by
    intro x₁ x₂ heq
    have hx₁ := Finset.mem_filter.mp x₁.2
    have hx₂ := Finset.mem_filter.mp x₂.2
    have hI₁ : IsHardInput x₁.1 := mem_HardInputSet_iff.mp hx₁.1
    have hI₂ : IsHardInput x₂.1 := mem_HardInputSet_iff.mp hx₂.1
    have hr₁ : wehrCritState hc h2 hk B hcorr hI₁ = r := by simpa [hI₁] using hx₁.2
    have hr₂ : wehrCritState hc h2 hk B hcorr hI₂ = r := by simpa [hI₂] using hx₂.2
    have hp₁ := le_trans hp (pebCost_le_wehrMaxPeb hc h2 hk B hthrifty hcorr hI₁)
    have hp₂ := le_trans hp (pebCost_le_wehrMaxPeb hc h2 hk B hthrifty hcorr hI₂)
    have hdec₁ := replayDecodeVals_encodeVec hc h2 hk B hthrifty hcorr p hI₁ hp₁
    have hdec₂ := replayDecodeVals_encodeVec hc h2 hk B hthrifty hcorr p hI₂ hp₂
    have hf : f x₁ = f x₂ := heq
    have hval : deNodeVal x₁.1 = deNodeVal x₂.1 := by
      rw [← hdec₁, ← hdec₂, hr₁, hr₂]
      change replayDecodeVals k (by omega) B p r (f x₁) =
        replayDecodeVals k (by omega) B p r (f x₂)
      rw [hf]
    exact Subtype.ext (hardInput_eq_of_deNodeVal_eq hI₁ hI₂ hval)
  have hcard_le := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard_le
  convert hcard_le

open Classical in
/-- **Wehr Theorem 2 (`thrifty_bp_easyinputs_lower_bound`):**
Let `G` be a connected `PebDAG` with `2 ≤ G.numVerts` and `p : Nat` satisfy
`∀ s, BlackPebblable G s → p ≤ s` (in particular `p = pebCost G`). For any `k ≥ 2`, every
deterministic `k`-way branching program `B` that is thrifty on `HardInputSet G k` and computes
`DEProblem G k` on `HardInputSet G k` has at least `k ^ p` states. -/
theorem thrifty_bp_easyinputs_lower_bound {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s) :
    k ^ p ≤ B.size := by
  have hp_cost : p ≤ pebCost G := hp (pebCost G) (blackPebblable_pebCost G)
  have hp_le_n : p ≤ G.numVerts := hp G.numVerts (blackPebblable_numVerts G)
  let critFn : DEInput G k → Fin B.size := fun I =>
    if hI : IsHardInput I then wehrCritState hc h2 hk B hcorr hI else B.start
  have hsum : (HardInputSet G k).card =
      ∑ r ∈ (Finset.univ : Finset (Fin B.size)),
        ((HardInputSet G k).filter (fun I => critFn I = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := critFn) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin B.size)),
      ((HardInputSet G k).filter (fun I => critFn I = r)).card ≤ k ^ (G.numVerts - p) := by
    intro r _
    have hfib := card_hardInput_fiber_le hc h2 hk B hthrifty hcorr p hp_cost r
    convert hfib using 2
    ext I
    simp only [Finset.mem_filter, mem_HardInputSet_iff]
    constructor
    · rintro ⟨hI, hcr⟩
      refine ⟨hI, ?_⟩
      dsimp only [critFn] at hcr
      simpa [hI] using hcr
    · rintro ⟨hI, hcr⟩
      refine ⟨hI, ?_⟩
      dsimp only [critFn]
      simpa [hI] using hcr
  have hbound : (HardInputSet G k).card ≤ B.size * k ^ (G.numVerts - p) := by
    rw [hsum]
    calc ∑ r ∈ (Finset.univ : Finset (Fin B.size)),
          ((HardInputSet G k).filter (fun I => critFn I = r)).card
        ≤ ∑ _r ∈ (Finset.univ : Finset (Fin B.size)), k ^ (G.numVerts - p) :=
          Finset.sum_le_sum hterm
      _ = B.size * k ^ (G.numVerts - p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_HardInputSet G (by omega)] at hbound
  have hpow : k ^ G.numVerts = k ^ p * k ^ (G.numVerts - p) := by
    rw [← pow_add, Nat.add_sub_of_le hp_le_n]
  rw [hpow] at hbound
  have hpos : 0 < k ^ (G.numVerts - p) := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hbound hpos

/-- **Wehr Theorem 1 (`thrifty_bp_lower_bound`):**
For any connected `PebDAG` `G` with `2 ≤ G.numVerts`, `k ≥ 2`, and `p` satisfying
`∀ s, BlackPebblable G s → p ≤ s`, every full-domain thrifty `k`-way BP solving `DEProblem G k`
has at least `k ^ p` states. -/
theorem thrifty_bp_lower_bound {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThrifty B) (hcorr : B.Computes (DEProblem G k))
    (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s) :
    k ^ p ≤ B.size :=
  thrifty_bp_easyinputs_lower_bound hc h2 hk B
    (fun I _ => hthrifty I trivial) (fun I _ => hcorr I) p hp

end ThriftyDAGPebblingLBTheorem

end PNP
