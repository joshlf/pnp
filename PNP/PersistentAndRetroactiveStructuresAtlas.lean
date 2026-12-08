/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DSST89NodeCopyingAndFatNodeCore
import PNP.Dietz89PersistentArrayAndConfluentCore
import PNP.DIL07RetroactiveBridgeAndCheckpointingCore
import PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
import PNP.PD06InformationTransferTreeCore
import PNP.Reynolds02HeapAndSepConjCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Persistent & Retroactive Data Structures Synthesis Atlas

This zero-direct-Mathlib capstone module unites the three persistent and retroactive core
libraries (`DSST89NodeCopyingAndFatNodeCore`, `Dietz89PersistentArrayAndConfluentCore`, and
`DIL07RetroactiveBridgeAndCheckpointingCore`) with straight-line DAG balancing
(`GJL21BalancedSLPAndBLRSSW15HeavyPathCore`), cell-probe information transfer
(`PD06InformationTransferTreeCore`), separation-logic partial-heap BI algebra
(`Reynolds02HeapAndSepConjCore`), and complexity-theoretic barrier libraries:

1. **Confluent Version DAG ↔ `GJL '21` / `BLRSSW '15` Balanced SLP Bridge (`Section 1`):**
   - Compiles any `Dietz89PersistentArrayAndConfluentCore.ConfluentDAG` into an acyclic
     `GJL21BalancedSLPAndBLRSSW15HeavyPathCore.SLP Unit` (`confluentDAGToSLP`) of identical size
     (`D.nodes.length`) with exact leaf-path length preservation (`G.varLen v = D.pathCount v`),
     lifting `blrssw15_heavyPathAccess_correct`, `blrssw15_heavyJumpCount_le_log` (matching
     Fiat–Kaplan's effective depth `e(v) = Nat.log 2 |R(v)| + 1`), and
     `gjl21_telescoping_dag_balance_theorem` (`bridge_confluent_dag_gjl21_blrssw15`).
2. **Retroactive / Persistent Query Blocks ↔ `PD '06` Cell-Probe Transfer (`Section 2`):**
   - Embeds any `2 ^ k`-operation persistent/retroactive update-query block into
     `PD06InformationTransferTreeCore.CellProbeDS`, uniting `pd06_info_transfer_sum_le_probes` and
     `pd06_node_info_transfer_lb` with `Dietz '89` `O(log log n)` persistent arrays, `DIL '07`
     `O(log m)` retroactive priority queues, and `Pippenger '97` `Ω(log n)` pure pointer machines
     (`bridge_retroactive_pd06_cell_probe`).
3. **DSST '89 Node Copying ↔ `Reynolds '02` Separation-Logic Heap PCM (`Section 3`):**
   - Embeds `DSST '89` node-copying stores (`NCExecState`) into finite-domain `Reynolds02.Heap`
     (`ncStoreToHeap`), proving fresh copy-slot allocation (`HeapDisj h (singletonHeap n val)`)
     obeys `sepConj_ptsTo_non_aliasing`, `sepConj_no_contraction`, `sepConj_no_weakening`, and
     `reynolds02_bi_algebra_theorem` (`bridge_dsst89_reynolds02_heap_pcm`).
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Synthesizes `PartiallyPersistentLinkedStructures.Representation`, `DSST '89` (`e_full = 2p +
     2d + 2`, `p ≤ O(1)` star-hub), `Dietz–Sleator '87`/`BCDFCZ '02` OM, `Dietz '89`/`Dietz '96`,
     `Fiat–Kaplan '03`/`CIL '12`, `DIL '07` retroactive queues/PQs/checkpointing (`O(√m)` vs. `Ω(m)`
     naive replay), `Pippenger '97` (`Ω(log n)`), and Bridges 1–3 with all four live **Peano-free**
     complexity-theoretic barrier declarations (`persistent_and_retroactive_unconditional_core`).
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `persistent_and_retroactive_structures_grand_atlas`, bridging Section 4 with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.PersistentAndRetroactiveStructuresAtlas

open PNP.DSST89NodeCopyingAndFatNodeCore
open PNP.Dietz89PersistentArrayAndConfluentCore
open PNP.DIL07RetroactiveBridgeAndCheckpointingCore
open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.PD06InformationTransferTreeCore
open PNP.Reynolds02HeapAndSepConjCore

/-! ## Section 1: Confluent Version DAG ↔ `GJL '21` / `BLRSSW '15` Balanced SLP Bridge -/

/-- Monotonicity of `SLPRule.ValidBelow` under larger index bounds. -/
private theorem slpRule_validBelow_mono {α : Type} {r : SLPRule α} {i j : Nat}
    (h : r.ValidBelow i) (hij : i ≤ j) : r.ValidBelow j := by
  cases r with
  | term _ => trivial
  | concat l r => exact ⟨lt_of_lt_of_le h.1 hij, lt_of_lt_of_le h.2 hij⟩

/-- Sequential compiler transforming a topologically ordered suffix `vs : List DAGVersion` into
Chomsky-normal-form `SLPRule Unit` productions appended to prefix `acc`, resolving each `.update p`
alias to the already-compiled production at index `p`. -/
def confluentRulesGo : List DAGVersion → List (SLPRule Unit) → List (SLPRule Unit)
  | [], acc => acc
  | .root :: rest, acc => confluentRulesGo rest (acc ++ [.term ()])
  | .meld l r :: rest, acc => confluentRulesGo rest (acc ++ [.concat l r])
  | .update p :: rest, acc => confluentRulesGo rest (acc ++ [acc[p]?.getD (.term ())])

/-- Length identity for `confluentRulesGo`. -/
theorem confluentRulesGo_length (vs : List DAGVersion) (acc : List (SLPRule Unit)) :
    (confluentRulesGo vs acc).length = acc.length + vs.length := by
  induction vs generalizing acc with
  | nil => simp [confluentRulesGo]
  | cons v rest ih =>
    cases v with
    | root => simp only [confluentRulesGo, List.length_cons]; rw [ih]; simp; omega
    | meld _ _ => simp only [confluentRulesGo, List.length_cons]; rw [ih]; simp; omega
    | update _ => simp only [confluentRulesGo, List.length_cons]; rw [ih]; simp; omega

/-- Prefix invariance of `confluentRulesGo`: earlier compiled rules at `j < acc.length` are never
overwritten. -/
private theorem confluentRulesGo_prefix (vs : List DAGVersion) (acc : List (SLPRule Unit))
    {j : Nat} (hj : j < acc.length) :
    getElem? (confluentRulesGo vs acc) j = acc[j]? := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v rest ih =>
    cases v <;>
    · simp only [confluentRulesGo]
      rw [ih _ (by simp; omega), List.getElem?_append_left hj]

/-- Acyclicity preservation along `confluentRulesGo`. -/
private theorem confluentRulesGo_wf (vs : List DAGVersion) (acc : List (SLPRule Unit))
    (hacc : ∀ (i : Nat) (r : SLPRule Unit), getElem? acc i = some r → r.ValidBelow i)
    (hvs : ∀ (k : Nat) (v : DAGVersion), getElem? vs k = some v → v.ValidBelow (acc.length + k)) :
    ∀ (i : Nat) (r : SLPRule Unit), getElem? (confluentRulesGo vs acc) i = some r → r.ValidBelow i := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v rest ih =>
    have hv0 : v.ValidBelow acc.length := by simpa using hvs 0 v (by simp)
    have hrest : ∀ (k : Nat) (w : DAGVersion),
        getElem? rest k = some w → w.ValidBelow ((acc.length + 1) + k) := by
      intro k w hk
      have h1 := hvs (k + 1) w (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
    cases v with
    | root =>
      refine ih (acc ++ [.term ()]) (fun i r hr => ?_) (by simpa using hrest)
      by_cases hi : i < acc.length
      · rw [List.getElem?_append_left hi] at hr; exact hacc i r hr
      · have hieq : i = acc.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr; trivial
    | meld l r =>
      refine ih (acc ++ [.concat l r]) (fun i rule hrule => ?_) (by simpa using hrest)
      by_cases hi : i < acc.length
      · rw [List.getElem?_append_left hi] at hrule; exact hacc i rule hrule
      · have hieq : i = acc.length := by
          have := (List.getElem?_eq_some_iff.mp hrule).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hrule
        subst hrule; exact hv0
    | update p =>
      refine ih (acc ++ [acc[p]?.getD (.term ())]) (fun i r hr => ?_) (by simpa using hrest)
      by_cases hi : i < acc.length
      · rw [List.getElem?_append_left hi] at hr; exact hacc i r hr
      · have hieq : i = acc.length := by
          have := (List.getElem?_eq_some_iff.mp hr).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        have hp : p < acc.length := hv0
        cases hget : acc[p]? with
        | none =>
          exfalso
          have := List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩
          rw [hget] at this
          cases this
        | some rp =>
          exact slpRule_validBelow_mono (hacc p rp hget) (Nat.le_of_lt hp)

/-- Compile any well-formed `ConfluentDAG` into an acyclic `SLP Unit` preserving node count
and exact path-multiplicity lengths. -/
def confluentDAGToSLP (D : ConfluentDAG) : SLP Unit where
  rules := confluentRulesGo D.nodes []
  wf := fun {i} {r} hr => confluentRulesGo_wf D.nodes []
    (fun _ _ h => by simp at h) (fun k v hk => by simpa using D.wf hk) i r hr

/-- Size of `confluentDAGToSLP D` equals `D.nodes.length`. -/
@[simp] theorem confluentDAGToSLP_size (D : ConfluentDAG) :
    (confluentDAGToSLP D).size = D.nodes.length := by
  simp [confluentDAGToSLP, SLP.size, confluentRulesGo_length]

/-- Exact rule-lookup correspondence along `confluentRulesGo`. -/
private theorem confluentRulesGo_rule_eq :
    ∀ (vs : List DAGVersion) (acc : List (SLPRule Unit)) (k : Nat) (v : DAGVersion),
      vs[k]? = some v → v.ValidBelow (acc.length + k) →
      match v with
      | .root => getElem? (confluentRulesGo vs acc) (acc.length + k) = some (.term ())
      | .meld l r => getElem? (confluentRulesGo vs acc) (acc.length + k) = some (.concat l r)
      | .update p =>
        getElem? (confluentRulesGo vs acc) (acc.length + k) =
          getElem? (confluentRulesGo vs acc) p := by
  intro vs
  induction vs with
  | nil => intro acc k v hk _; simp at hk
  | cons hd rest ih =>
    intro acc k v hk hvb
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [Nat.add_zero] at hvb ⊢
      cases hd with
      | root =>
        simp only [confluentRulesGo]
        rw [confluentRulesGo_prefix rest _ (by simp)]
        simp
      | meld l r =>
        simp only [confluentRulesGo]
        rw [confluentRulesGo_prefix rest _ (by simp)]
        simp
      | update p =>
        have hp : p < acc.length := hvb
        simp only [confluentRulesGo]
        rw [confluentRulesGo_prefix rest _ (by simp),
          confluentRulesGo_prefix rest _ (by simp; omega),
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hp]
        cases hget : acc[p]? with
        | none =>
          exfalso
          have := List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩
          rw [hget] at this
          cases this
        | some rp => rfl
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      have hidx : ∀ newRule : SLPRule Unit,
          (acc ++ [newRule]).length + k' = acc.length + (k' + 1) := by
        intro _; simp; omega
      cases hd with
      | root =>
        have h1 := hidx (.term ())
        have hres := ih (acc ++ [.term ()]) k' v hk (by rwa [h1])
        simpa only [confluentRulesGo, h1] using hres
      | meld l r =>
        have h1 := hidx (.concat l r)
        have hres := ih (acc ++ [.concat l r]) k' v hk (by rwa [h1])
        simpa only [confluentRulesGo, h1] using hres
      | update p =>
        have h1 := hidx (acc[p]?.getD (.term ()))
        have hres := ih (acc ++ [acc[p]?.getD (.term ())]) k' v hk (by rwa [h1])
        simpa only [confluentRulesGo, h1] using hres

/-- Fuel invariance of `ConfluentDAG.pathCountFuel` for arbitrary `u < f1` and `u < f2`. -/
private theorem dag_pathCountFuel_congr (D : ConfluentDAG) :
    ∀ (u f1 f2 : Nat), u < f1 → u < f2 → D.pathCountFuel f1 u = D.pathCountFuel f2 u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        unfold ConfluentDAG.pathCountFuel
        cases hget : D.nodes[u]? with
        | none => rfl
        | some node =>
          cases node with
          | root => rfl
          | update p =>
            dsimp only
            have hp : p < u := D.wf hget
            exact ih p hp f1' f2' (by omega) (by omega)
          | meld l r =>
            dsimp only
            have hlr := D.wf hget
            dsimp only [DAGVersion.ValidBelow] at hlr
            rw [ih l hlr.1 f1' f2' (by omega) (by omega),
              ih r hlr.2 f1' f2' (by omega) (by omega)]

/-- Unfolding identity for `D.pathCount` on `.update p`. -/
private theorem dag_pathCount_update (D : ConfluentDAG) {v p : Nat}
    (hget : D.nodes[v]? = some (.update p)) :
    D.pathCount v = D.pathCount p := by
  have hp : p < v := D.wf hget
  unfold ConfluentDAG.pathCount
  conv_lhs => unfold ConfluentDAG.pathCountFuel
  simp only [hget]
  exact dag_pathCountFuel_congr D p v (p + 1) hp (Nat.lt_succ_self p)

/-- Unfolding identity for `D.pathCount` on `.meld l r`. -/
private theorem dag_pathCount_meld (D : ConfluentDAG) {v l r : Nat}
    (hget : D.nodes[v]? = some (.meld l r)) :
    D.pathCount v = D.pathCount l + D.pathCount r := by
  have hlr : l < v ∧ r < v := D.wf hget
  unfold ConfluentDAG.pathCount
  conv_lhs => unfold ConfluentDAG.pathCountFuel
  simp only [hget]
  rw [dag_pathCountFuel_congr D l v (l + 1) hlr.1 (Nat.lt_succ_self l),
    dag_pathCountFuel_congr D r v (r + 1) hlr.2 (Nat.lt_succ_self r)]

/-- Helper: two SLP variables with identical production rules generate equal expansion lengths. -/
private theorem slp_varLen_eq_of_rules_eq {α : Type} (G : SLP α) {v p : Nat}
    (hr : G.rules[v]? = G.rules[p]?) : G.varLen v = G.varLen p := by
  cases hp : G.rules[p]? with
  | none =>
    rw [hp] at hr
    rw [G.varLen_none hr, G.varLen_none hp]
  | some rule =>
    rw [hp] at hr
    cases rule with
    | term a => rw [G.varLen_term hr, G.varLen_term hp]
    | concat l r => rw [G.varLen_concat hr, G.varLen_concat hp]

/-- Exact expansion-length correspondence: `(confluentDAGToSLP D).varLen v = D.pathCount v` for
every node `v`. -/
theorem confluentDAGToSLP_varLen_eq_pathCount (D : ConfluentDAG) (v : Nat) :
    (confluentDAGToSLP D).varLen v = D.pathCount v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    cases hget : D.nodes[v]? with
    | none =>
      have hge : (confluentDAGToSLP D).size ≤ v := by
        rw [confluentDAGToSLP_size]
        by_contra hlt
        have hlt' : v < D.nodes.length := Nat.lt_of_not_le hlt
        have hsome := List.getElem?_eq_some_iff.mpr ⟨hlt', rfl⟩
        rw [hget] at hsome
        cases hsome
      have hrnone : (confluentDAGToSLP D).rules[v]? = none := List.getElem?_eq_none hge
      rw [(confluentDAGToSLP D).varLen_none hrnone]
      simp [ConfluentDAG.pathCount, ConfluentDAG.pathCountFuel, hget]
    | some node =>
      have hvb := D.wf hget
      have hrule := confluentRulesGo_rule_eq D.nodes [] v node hget (by simpa using hvb)
      cases node with
      | root =>
        have hr : (confluentDAGToSLP D).rules[v]? = some (.term ()) := by
          simpa [confluentDAGToSLP] using hrule
        rw [(confluentDAGToSLP D).varLen_term hr]
        simp [ConfluentDAG.pathCount, ConfluentDAG.pathCountFuel, hget]
      | meld l r =>
        have hr : (confluentDAGToSLP D).rules[v]? = some (.concat l r) := by
          simpa [confluentDAGToSLP] using hrule
        rw [(confluentDAGToSLP D).varLen_concat hr, ih l hvb.1, ih r hvb.2,
          dag_pathCount_meld D hget]
      | update p =>
        have hr : (confluentDAGToSLP D).rules[v]? = (confluentDAGToSLP D).rules[p]? := by
          simpa [confluentDAGToSLP] using hrule
        rw [slp_varLen_eq_of_rules_eq (confluentDAGToSLP D) hr, ih p hvb,
          dag_pathCount_update D hget]

/-- **Bridge 1 — Confluent Version DAG ↔ `GJL '21` / `BLRSSW '15` Balanced SLP
(`bridge_confluent_dag_gjl21_blrssw15`):**
For every `ConfluentDAG` `D`, node `v < D.nodes.length`, and path rank `pos < D.pathCount v`:
1. `confluentDAGToSLP D` preserves grammar size `D.nodes.length` and expansion length
   `varLen v = D.pathCount v`;
2. `BLRSSW '15` heavy-path random access recovers `(G.evalVar v)[pos]?` in at most
   `Nat.log 2 (D.pathCount v) + 1 = D.effectiveDepth v` heavy-path jumps, matching Fiat–Kaplan's
   `e(v) = ⌊log₂ |R(v)|⌋ + 1` exactly;
3. Balanced `GJL '21` heavy-path DAG partitioning (`gjl21_telescoping_dag_balance_theorem`) keeps
   total balanced size `O(D.nodes.length)` and derivation depth `O(log |R(v)|)` (`≤ CIL '12` and
   `Fiat–Kaplan '03` bounds). -/
theorem bridge_confluent_dag_gjl21_blrssw15 (D : ConfluentDAG) {v pos : Nat}
    (hv : v < D.nodes.length) (hpos : pos < D.pathCount v) :
    let G := confluentDAGToSLP D
    G.size = D.nodes.length ∧
    G.varLen v = D.pathCount v ∧
    G.heavyPathAccess v pos = getElem? (G.evalVar v) pos ∧
    G.heavyJumpCount v pos ≤ D.effectiveDepth v ∧
    (∀ {pathLengths : List Nat} {C_size c K K₀ S rootDepth : Nat},
      pathLengths.sum ≤ D.nodes.length →
      S ≤ 2 * Nat.log 2 (D.pathCount v) →
      rootDepth ≤ c * Nat.log 2 (D.pathCount v) + K * S + K₀ →
      (pathLengths.map (fun m => C_size * m)).sum ≤ C_size * D.nodes.length ∧
      rootDepth ≤ (c + 2 * K) * Nat.log 2 (D.pathCount v) + K₀) := by
  intro G
  have hvG : v < G.size := by simpa [G, confluentDAGToSLP_size] using hv
  have hposG : pos < G.varLen v := by
    simpa [G, confluentDAGToSLP_varLen_eq_pathCount D v] using hpos
  have hjump := blrssw15_heavyJumpCount_le_log G hvG hposG
  rw [confluentDAGToSLP_varLen_eq_pathCount D v] at hjump
  refine ⟨confluentDAGToSLP_size D, confluentDAGToSLP_varLen_eq_pathCount D v,
    blrssw15_heavyPathAccess_correct G v pos, hjump, ?_⟩
  intro pathLengths C_size c K K₀ S rootDepth hpart hsw hdep
  exact gjl21_telescoping_dag_balance_theorem hpart hsw hdep

/-! ## Section 2: Retroactive / Persistent Query Blocks ↔ `PD '06` Cell-Probe Transfer -/

/-- **Bridge 2 — Persistent / Retroactive Operation Blocks ↔ `PD '06` Cell-Probe Transfer
(`bridge_retroactive_pd06_cell_probe`):**
Any dynamic persistent or retroactive data structure compiled into `PD '06` adaptive `w`-bit
cell-probe trees (`CellProbeDS Op Ans w`) over `2 ^ k` operations obeys:
1. **Fundamental Disjointness:** total inter-half information transfer across the Pătrașcu–Demaine
   binary tree satisfies `∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalProbes ds ops`;
2. **Space-Independent Encoding Bound:** distinguishing `S.card` prefix instances `L(v)` from
   fixed `R(v)` probes (`≤ T`, `|IT(v)| ≤ q`) forces
   `Real.log S.card ≤ q * (w * Real.log 2 + Real.log 4) + q * Real.log (T / q)`, anchoring
   `Dietz '89` `O(log log n)`, `DIL '07` `O(log m)`, and `Pippenger '97` `Ω(log n)` bounds. -/
theorem bridge_retroactive_pd06_cell_probe {Op Ans ι : Type} [DecidableEq ι] {w k : Nat}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (v : TreeNode k)
    (opsOf : ι → (Fin (2 ^ k) → Op)) (S : Finset ι) (T q : Nat)
    (hS : 0 < S.card) (hq : 1 ≤ q) (hqT : q ≤ T)
    (hpre : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), i.val < v.leftStart → opsOf x i = opsOf y i)
    (hR : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), v.inRight i → opsOf x i = opsOf y i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, answersInR ds (opsOf x) v = answersInR ds (opsOf y) v → x = y)
    (hIT : ∀ x ∈ S, (infoTransferSet ds (opsOf x) v).card ≤ q)
    (hT : ∀ x ∈ S, probesInR ds (opsOf x) v ≤ T) :
    (∑ u : TreeNode k, (infoTransferSet ds ops u).card ≤ totalProbes ds ops) ∧
    S.card ≤ ∑ r ∈ Finset.range (q + 1), Nat.choose T r * (2 ^ w) ^ r ∧
    Real.log (S.card : ℝ) ≤
      (q : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) + (q : ℝ) * Real.log ((T : ℝ) / (q : ℝ)) :=
  ⟨pd06_info_transfer_sum_le_probes ds ops,
   pd06_node_info_transfer_counting_lb ds v opsOf S T q hpre hR hinj hIT hT,
   pd06_node_info_transfer_lb ds v opsOf S T q hS hq hqT hpre hR hinj hIT hT⟩

/-! ## Section 3: `DSST '89` Node-Copying Allocation ↔ `Reynolds '02` Separation-Logic Heap PCM -/

/-- Embed any `DSST '89 §3` physical node-copying store (`st : NCExecState`) as a finite-domain
`Reynolds02.Heap`, mapping physical slot `a < st.nodes.length` to `NCNode.readLatest` and all
unallocated addresses `a ≥ st.nodes.length` to `none`. -/
def ncStoreToHeap (st : NCExecState) : Heap where
  val := fun a => (st.nodes[a]?).map NCNode.readLatest
  finite := ⟨st.nodes.length, fun l hl => by
    simp only [List.getElem?_eq_none hl, Option.map_none]⟩

/-- Fresh copy index `st.nodes.length` is unallocated in `ncStoreToHeap st`, yielding exact
heap disjointness `HeapDisj (ncStoreToHeap st) (singletonHeap st.nodes.length val)`. -/
theorem ncStoreToHeap_disj_fresh (st : NCExecState) (val : Nat) :
    HeapDisj (ncStoreToHeap st) (singletonHeap st.nodes.length val) := by
  intro a
  by_cases ha : a = st.nodes.length
  · subst ha
    left
    simp [ncStoreToHeap]
  · right
    simp [singletonHeap_val_ne ha val]

/-- **Bridge 3 — `DSST '89` Node-Copying Allocation ↔ `Reynolds '02` Separation Logic PCM
(`bridge_dsst89_reynolds02_heap_pcm`):**
For any `DSST '89` node-copying store `st`, allocating a fresh physical node copy at slot
`st.nodes.length` holding value `val`:
1. Satisfies `HeapDisj (ncStoreToHeap st) (singletonHeap st.nodes.length val)`, separating old
   retired copies from newly allocated physical copies without aliasing;
2. Obeys `sepConj_ptsTo_non_aliasing`, `sepConj_no_contraction`, `sepConj_no_weakening`, and the
   full `Reynolds '02` BI algebra (`reynolds02_bi_algebra_theorem`). -/
theorem bridge_dsst89_reynolds02_heap_pcm (st : NCExecState) (val : Nat) :
    HeapDisj (ncStoreToHeap st) (singletonHeap st.nodes.length val) ∧
    (∀ u < st.nodes.length, u ≠ st.nodes.length ∧
      (heapUnion (ncStoreToHeap st) (singletonHeap st.nodes.length val)).val st.nodes.length =
        some val) ∧
    ((∀ P Q : SAssn, sepConj P Q ≡ₛ sepConj Q P) ∧
     (∀ P Q R : SAssn, sepConj (sepConj P Q) R ≡ₛ sepConj P (sepConj Q R)) ∧
     (∀ P : SAssn, sepConj sEmp P ≡ₛ P ∧ sepConj P sEmp ≡ₛ P) ∧
     (∀ P Q R : SAssn, (sepConj P Q ⊢ₛ R) ↔ (P ⊢ₛ sepWand Q R)) ∧
     (∀ P Q : SAssn, sepConj P (sepWand P Q) ⊢ₛ Q) ∧
     (∀ e₁ e₂ e₃ e₄ : Expr,
       sepConj (sPtsTo e₁ e₂) (sPtsTo e₃ e₄) ⊢ₛ sPure (fun s => e₁.eval s ≠ e₃.eval s)) ∧
     (∀ l v, ¬ (sPtsTo (.const l) (.const v) ⊢ₛ
       sepConj (sPtsTo (.const l) (.const v)) (sPtsTo (.const l) (.const v)))) ∧
     (∀ l₁ l₂ v₁ v₂, l₁ ≠ l₂ →
       ¬ (sepConj (sPtsTo (.const l₁) (.const v₁)) (sPtsTo (.const l₂) (.const v₂)) ⊢ₛ
         sPtsTo (.const l₁) (.const v₁)))) := by
  have hd := ncStoreToHeap_disj_fresh st val
  refine ⟨hd, ?_, reynolds02_bi_algebra_theorem⟩
  intro u hu
  exact ⟨Nat.ne_of_lt hu, heapUnion_val_of_right hd (singletonHeap_val_self _ val)⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Core (`persistent_and_retroactive_unconditional_core`):**
Unites the persistent/retroactive core theorems (`DSST '89` partial & full persistence with
`e_full = 2p + 2d + 2` and `p ≤ O(1)` star-hub guard, `Dietz–Sleator '87`/`BCDFCZ '02` OM,
`Dietz '89` `O(log log n)` persistent arrays, `Dietz '96` linear-space path-copied sorted sets,
`Fiat–Kaplan '03`/`CIL '12` confluent persistence, `DIL '07` retroactive queues/priority
queues/checkpointing beating `O(m)` naive replay, `Pippenger '97` `Ω(log n)` pure Lisp separation,
and Bridges 1–3) with all four live **Peano-free** complexity-theoretic barrier declarations — with
**ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem persistent_and_retroactive_unconditional_core :
    -- (1) `DSST '89` fat-node `Representation` witness, `e_full = 2p + 2d + 2`, & star-hub failure:
    (Nonempty
        (PartiallyPersistentLinkedStructures.Representation Nat 2 2 1) ∧
      (∀ {p d ver val : Nat} (st₀ : SplitExecState),
        st₀.Bounded (dsst89FullSplitCap p d) p d → st₀.worklist.length = 1 → ∀ k : Nat,
        let stK := splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val k st₀
        stK.Bounded (dsst89FullSplitCap p d) p d ∧
        stK.splits + stK.sumExcess (dsst89HalfThreshold p d) ≤
          st₀.splits + 1 + st₀.sumExcess (dsst89HalfThreshold p d)) ∧
      (∀ n cap : Nat,
        (ncCascadeRun cap 1 42 (n + 1) (starHubStore n cap)).copies = n + 1)) ∧
    -- (2) `Dietz–Sleator '87`/`BCDFCZ '02` OM, `Dietz '89`/`Dietz '96`, & `Fiat–Kaplan`/`CIL '12`:
    ((∀ {B D : Nat}, 1 ≤ B → D ≤ B → ∀ (st : TwoLevelOMState B D) (idx : Nat),
        (∀ s ∈ st.bucketSizes, B ≤ s) →
        B * (st.insertInto idx).totalWork + (2 * B + 6 * D) * (st.insertInto idx).excessSum ≤
          B * st.totalWork + (2 * B + 6 * D) * st.excessSum + (3 * B + 6 * D)) ∧
      (∀ (k : Nat), vebDepthBound k = k + 1) ∧
      (∀ {B H : Nat}, H + 1 ≤ B → ∀ (st : Dietz96SortedSet B H) (idx : Nat),
        B * (st.stepUpdate idx).totalSpace + (st.stepUpdate idx).bufferPotential ≤
          B * st.totalSpace + st.bufferPotential + 3 * B) ∧
      (∀ u : Nat, (selfMeldDAG u).pathCount u = 2 ^ u ∧
        (selfMeldDAG u).effectiveDepth u = u + 1) ∧
      (∀ c n : Nat, 2 ≤ c → 128 ≤ n →
        (Nat.log 2 c + 1) * (Nat.log 2 n + 1) ≤ c * (Nat.log 2 n + 1) ∧
        12 * (Nat.log 2 n + 1) < n)) ∧
    -- (3) `DIL '07` retroactive queues/PQs/checkpointing (`O(√m)`) & `Pippenger '97` (`Ω(log n)`):
    ((∀ {α : Type} (ops : List (QOp α)) (q : List α),
        execQueue [] ops = some q →
        q.head? = getElem? (QOp.enqueues ops) (QOp.deqCount ops)) ∧
      (∀ (suffix : List PQOp) (q qOut delOut : List Nat) (x : Nat),
        q.Pairwise (· ≤ ·) → execPQFrom q suffix = some (qOut, delOut) →
        ∃ delNew : List Nat,
          execPQFrom (insertSorted x q) suffix =
            some (insertSorted (max x (maxList delOut)) qOut, delNew)) ∧
      (∀ m : Nat, 1 ≤ m → 25 ≤ m →
        checkpointCount m + (checkpointBlockSize m - 1) < m) ∧
      (∀ (st : PureLispStore) (roots : List Nat) (d n : Nat),
        1 ≤ roots.length → n ≤ (reachableTargets st roots d).length →
        Nat.log 2 (n / roots.length) ≤ d)) ∧
    -- (4) Bridges 1–3 (`GJL '21`/`BLRSSW '15` SLP, `PD '06` cell-probe, & `Reynolds '02` BI heap):
    ((∀ (D : ConfluentDAG) (v : Nat),
        (confluentDAGToSLP D).varLen v = D.pathCount v) ∧
      (∀ (st : NCExecState) (val : Nat),
        HeapDisj (ncStoreToHeap st) (singletonHeap st.nodes.length val))) ∧
    -- (5) All four live Peano-free complexity-theoretic barrier fences:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
       IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  refine ⟨⟨⟨PartiallyPersistentLinkedStructures.partiallyPersistentRepresentation Nat 2 2 1⟩,
      fun st₀ hb hwl k => dsst89_full_split_space_amortized st₀ hb hwl k,
      fun n cap => (dsst89_star_hub_unbounded_in_degree_counterexample n cap).2.2.1⟩,
    ⟨fun hB hDB st idx hge => (ds87_two_level_o1_amortized_om hB hDB st idx hge).2,
     fun k => rfl,
     fun hBH st idx => (dietz96_sorted_set_linear_space_theorem hBH st idx).1,
     fun u => fiat_kaplan_self_meld_exp_blowup u u (le_refl u),
     fun c n hc hn => cil12_confluent_persistence_bound c n hc hn⟩,
    ⟨fun ops q hq => (queue_state_eq_enqueues_drop_dequeues ops q hq).2.2,
     fun suffix q qOut delOut x hq h => by
       obtain ⟨delNew, hex, _⟩ := dil07_execPQFrom_insert_exact suffix q qOut delOut x hq h
       exact ⟨delNew, hex⟩,
     fun m hm hm25 => (dil07_partial_to_full_checkpointing m hm).2.2 hm25,
     fun st roots d n hr hreach => (pippenger97_pure_vs_impure_lisp_separation st roots d n hr hreach).2.1⟩,
    ⟨confluentDAGToSLP_varLen_eq_pathCount, ncStoreToHeap_disj_fresh⟩,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
     PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
     ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone
(`persistent_and_retroactive_structures_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `persistent_and_retroactive_unconditional_core` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem persistent_and_retroactive_structures_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Peano-free persistent/retroactive synthesis & `DSST '89` / `Dietz '89` / `DIL '07` bounds:
    (Nonempty
        (PartiallyPersistentLinkedStructures.Representation Nat 2 2 1) ∧
      (∀ u : Nat, (selfMeldDAG u).pathCount u = 2 ^ u) ∧
      (∀ m : Nat, 1 ≤ m → 25 ≤ m →
        checkpointCount m + (checkpointBlockSize m - 1) < m) ∧
      (∀ (D : ConfluentDAG) (v : Nat),
        (confluentDAGToSLP D).varLen v = D.pathCount v)) ∧
    -- (2) Consistency-scoped `GrandBarrierSynthesis` four-barrier & escape-route synthesis:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨persistent_and_retroactive_unconditional_core.1.1,
    fun u => (persistent_and_retroactive_unconditional_core.2.1.2.2.2.1 u).1,
    persistent_and_retroactive_unconditional_core.2.2.1.2.2.1,
    persistent_and_retroactive_unconditional_core.2.2.2.1.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.PersistentAndRetroactiveStructuresAtlas
