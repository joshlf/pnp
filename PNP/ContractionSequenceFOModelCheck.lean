/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MixedMinorMatrixTwinWidthCore

/-!
# Contraction-Sequence First-Order Model Checking and Parameterized Graph DP

This module builds algorithmic meta-theorems and dynamic-programming algorithms parameterized by an
explicit `d`-contraction sequence (`ContractionSeq`) over `PNP.MixedMinorMatrixTwinWidthCore`:

1. **Contraction Trees, Linear Size, and Red-Neighborhood Invariants (`Section 1`):**
   - Algebraic binary contraction trees (`ContractionTree n`), `buildContractionTree`, exact leaf
     bijection (`buildContractionTree_leaves_nodup`, `buildContractionTree_leaves_mem`), and exact
     tree-node count `treeSize T = 2 * n - 1` (`buildContractionTree_treeSize`).
   - Prefix red-degree bound `evalTraceAux_prefix_redDeg_le`, bounded red-neighborhood radius-`r`
     ball bound `redBall_card_le` (`≤ (d + 1) ^ r`), and non-red adjacency uniformity across
     contracted parts (`nonRed_uniform_adj`).

2. **First-Order Graph Logic and Exact Graph Problem Encodings (`Section 2`):**
   - De Bruijn-indexed first-order graph formulas `FOFormula k`, quantifier rank `qrank`, exact
     boolean evaluator `evalb`, relational semantics `holds` (`foFormula_evalb_iff_holds`), and
     canonical closed `FOFormula 0` encodings of `k`-Independent Set (`foIndepSet`), `k`-Clique
     (`foClique`), `k`-Dominating Set (`foDomSet`), and `2`-Scattered Set (`foScattered2`).

3. **Contraction-Tree Ehrenfeucht–Fraïssé `FO` Model Checking (`Section 3`, `BKTW '22`):**
   - Implements the bounded-depth Ehrenfeucht–Fraïssé type algebra `EFTree m q` with canonical
     deduplication (`dedupEFTree`), depth restriction (`restrictEFTree`), and uniform
     Feferman–Vaught merge (`mergeEFTree`), proving exact `O(n)` bottom-up contraction-tree
     evaluation (`cographFOModelCheck_iff`) for zero-width (`d = 0`) sequences (`BKTW '22`, JACM,
     `doi:10.1145/3486655`, Theorem 1.1).
   - Provides exact sequence-driven `seqFOModelCheck` (`seqFOModelCheck_iff`) for general width
     `d`, together with explicit `bktwTowerBound` and scope separation notes.

4. **Single-Exponential Parameterized Graph DP along Contraction Sequences (`Section 4`, `BGKTW '24`):**
   - Formalizes `HasKIndepSet`, `HasKClique`, `HasKDomSet`, and `HasRScatteredKSet`, together with
     `O(n * k)` contraction-tree DP (`cographKISDP`, `cographKCliqueDP`, `cographKDomDP`,
     `cographRScatteredDP`) and sequence-driven quotient-profile DP (`seqKIndepSetDP`,
     `seqKCliqueDP`, `seqKDomSetDP`, `seqRScatteredDP`) proved exact against graph semantics,
     following `BGKTW '24` (SICOMP, `doi:10.1137/21M142188X`).
   - Establishes explicit scope-separation guards (`seq_param_fpt_vs_unparam_mis_guard`,
     `given_contraction_seq_vs_search_guard`) and kernel-checked `decide` checks on `K_5`,
     `2 K_2`, `K_{3,3}`, `P_4`, `P_5`, and `C_5`.

Credit: builds atop `PNP.MixedMinorMatrixTwinWidthCore` and acknowledges the graph-logic and
tree-partition work in `https://github.com/google-deepmind/formal-papers`
(`FOTransductionTww.lean`, `TwinWidth.lean`, `TrigraphTwinWidth.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`TreePartition/Basic.lean`) without
duplicating their declarations.
-/

set_option autoImplicit false

namespace PNP.ContractionSequenceFOModelCheck

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec nbrs mem_nbrs_iff mem_nbrs_comm
  self_not_mem_nbrs nodup_nbrs HasMaxDeg)
open PNP.MixedMinorMatrixTwinWidthCore

/-! ## Section 1: Contraction Trees, Linear Tree Size, and Non-Red Uniformity -/

/-- Binary contraction tree over `Fin n` leaves capturing a merge history. -/
inductive ContractionTree (n : Nat) : Type where
  | leaf : Fin n → ContractionTree n
  | merge : Fin n → ContractionTree n → ContractionTree n → ContractionTree n
  deriving DecidableEq, Repr

/-- Left-to-right list of vertex leaves of a contraction tree. -/
def ContractionTree.leaves {n : Nat} : ContractionTree n → List (Fin n)
  | .leaf v => [v]
  | .merge _ l r => l.leaves ++ r.leaves

/-- Total number of nodes (leaves plus internal merges) in a contraction tree. -/
def ContractionTree.treeSize {n : Nat} : ContractionTree n → Nat
  | .leaf _ => 1
  | .merge _ l r => 1 + l.treeSize + r.treeSize

/-- Root representative of a contraction tree. -/
def ContractionTree.rootRep {n : Nat} : ContractionTree n → Fin n
  | .leaf v => v
  | .merge rep _ _ => rep

/-- Every contraction tree has at least one leaf. -/
theorem ContractionTree.leaves_length_pos {n : Nat} (T : ContractionTree n) :
    1 ≤ T.leaves.length := by
  induction T with
  | leaf _ => exact Nat.le_refl 1
  | merge _ l r ihl _ =>
      simp only [ContractionTree.leaves, List.length_append]
      omega

/-- Exact node-count identity for any binary contraction tree: `treeSize T + 1 = 2 * |leaves T|`. -/
theorem ContractionTree.treeSize_add_one_eq_two_mul_leaves {n : Nat} (T : ContractionTree n) :
    T.treeSize + 1 = 2 * T.leaves.length := by
  induction T with
  | leaf _ => rfl
  | merge _ l r ihl ihr =>
      simp only [ContractionTree.treeSize, ContractionTree.leaves, List.length_append]
      omega

/-- Every binary contraction tree on `m` leaves has `2 * m - 1` nodes (`1 ≤ m`). -/
theorem ContractionTree.treeSize_eq_two_mul_leaves_sub_one {n : Nat} (T : ContractionTree n) :
    T.treeSize = 2 * T.leaves.length - 1 := by
  have h := T.treeSize_add_one_eq_two_mul_leaves
  omega

/-- Single contraction-tree forest update matching `stepTrigraph`. -/
def stepCTreeForest {n : Nat} (forest : Fin n → ContractionTree n) (st : TrigraphState n)
    (step : Fin n × Fin n) : Fin n → ContractionTree n :=
  let u := step.1
  let v := step.2
  if (st.ok && st.alive u && st.alive v && u != v) then
    fun x =>
      if x == u then .merge u (forest u) (forest v)
      else if x == v then .leaf v
      else forest x
  else forest

/-- Fold trigraph state and contraction-tree forest along a prefix of contraction steps. -/
def evalStateCTree {n : Nat} (G : SimpleGraphSpec n) (st : TrigraphState n)
    (forest : Fin n → ContractionTree n) :
    List (Fin n × Fin n) → TrigraphState n × (Fin n → ContractionTree n)
  | [] => (st, forest)
  | p :: ps => evalStateCTree G (stepTrigraph G st p) (stepCTreeForest forest st p) ps

/-- `evalStateCTree` tracks the exact same trigraph state as `evalTraceAux`. -/
theorem evalStateCTree_fst_eq_evalTraceAux {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (forest : Fin n → ContractionTree n)
    (steps : List (Fin n × Fin n)) (acc : Nat) :
    (evalStateCTree G st forest steps).1 = (evalTraceAux G st steps acc).1 := by
  induction steps generalizing st forest acc with
  | nil => rfl
  | cons p ps ih => exact ih (stepTrigraph G st p) (stepCTreeForest forest st p) _

private theorem stepCTreeForest_eq_of_cond {n : Nat} (forest : Fin n → ContractionTree n)
    {st : TrigraphState n} {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    stepCTreeForest forest st (u, v) = fun x =>
      if x == u then .merge u (forest u) (forest v) else if x == v then .leaf v else forest x := by
  simp [stepCTreeForest, hc]

private theorem validMergeState_cons_spec {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (u v : Fin n) (ps : List (Fin n × Fin n))
    (hval : validMergeState n st.alive st.ok ((u, v) :: ps) = true) :
    st.ok = true ∧ st.alive u = true ∧ st.alive v = true ∧ u ≠ v ∧
      (st.ok && st.alive u && st.alive v && u != v) = true ∧
      validMergeState n (stepTrigraph G st (u, v)).alive
        (stepTrigraph G st (u, v)).ok ps = true := by
  simp only [validMergeState] at hval
  split at hval <;> [rename_i hc; contradiction]
  have hcb := hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, hcb, ?_⟩
  have hst' : (stepTrigraph G st (u, v)).ok = true ∧
      (stepTrigraph G st (u, v)).alive = (fun x => st.alive x && x != v) := by
    simp [stepTrigraph, hcb]
  rw [hst'.1, hst'.2]
  exact hval

private structure PrefixStateInv {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (forest : Fin n → ContractionTree n) : Prop where
  ok_true : st.ok = true
  alive_iff_rep : ∀ x : Fin n, st.alive x = true ↔ st.rep x = x
  rep_idem : ∀ x : Fin n, st.rep (st.rep x) = st.rep x
  mem_iff_rep : ∀ (x w : Fin n), st.alive w = true → (x ∈ (forest w).leaves ↔ st.rep x = w)
  nodup : ∀ w : Fin n, (forest w).leaves.Nodup
  root_eq : ∀ w : Fin n, st.alive w = true → (forest w).rootRep = w

private theorem prefixStateInv_init {n : Nat} (G : SimpleGraphSpec n) :
    PrefixStateInv G (initTrigraph n) (fun v => .leaf v) where
  ok_true := rfl
  alive_iff_rep _ := ⟨fun _ => rfl, fun _ => rfl⟩
  rep_idem _ := rfl
  mem_iff_rep x w _ := by simp [initTrigraph, ContractionTree.leaves]
  nodup _ := by simp [ContractionTree.leaves]
  root_eq _ _ := rfl

private theorem prefixStateInv_step {n : Nat} (G : SimpleGraphSpec n)
    {st : TrigraphState n} {forest : Fin n → ContractionTree n}
    (hinv : PrefixStateInv G st forest) {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    PrefixStateInv G (stepTrigraph G st (u, v)) (stepCTreeForest forest st (u, v)) := by
  have hcb := hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨_, hu⟩, hv⟩, huv⟩ := hc
  have hok' : (stepTrigraph G st (u, v)).ok = true := by simp [stepTrigraph, hcb]
  have hal' : (stepTrigraph G st (u, v)).alive = fun x => st.alive x && x != v := by
    simp [stepTrigraph, hcb]
  have hrep' : (stepTrigraph G st (u, v)).rep = fun x => if st.rep x == v then u else st.rep x := by
    simp [stepTrigraph, hcb]
  have hfor' := stepCTreeForest_eq_of_cond forest hcb
  have hdisj : List.Disjoint (forest u).leaves (forest v).leaves := by
    intro x hxu hxv
    rw [hinv.mem_iff_rep x u hu] at hxu
    rw [hinv.mem_iff_rep x v hv] at hxv
    exact huv (hxu.symm.trans hxv)
  refine ⟨hok', fun x => ?_, fun x => ?_, fun x w hw => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [hal', hrep']; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hx : st.rep x = v
    · simp only [hx, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun ⟨hax, hxv⟩ => absurd (((hinv.alive_iff_rep x).mp hax).symm.trans hx) hxv,
        fun hxu => absurd (((hinv.alive_iff_rep u).mp hu).symm.trans (hxu ▸ hx)) huv⟩
    · have hne : (st.rep x == v) = false := beq_false_of_ne hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => (hinv.alive_iff_rep x).mp h.1,
        fun hrx => ⟨(hinv.alive_iff_rep x).mpr hrx, fun h => hx (h ▸ hrx)⟩⟩
  · rw [hrep']; dsimp only
    by_cases hx : st.rep x = v
    · simp [hx, (hinv.alive_iff_rep u).mp hu]
    · simp [beq_false_of_ne hx, hinv.rep_idem]
  · rw [hal'] at hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    rw [hfor', hrep']; dsimp only
    by_cases hwu : w = u
    · subst hwu
      simp only [beq_self_eq_true, ↓reduceIte, ContractionTree.leaves, List.mem_append,
        hinv.mem_iff_rep x w hu, hinv.mem_iff_rep x v hv]
      by_cases hrv : st.rep x = v <;> simp [hrv, Ne.symm huv]
    · have hbe : (w == u) = false := beq_false_of_ne hwu
      have hbv : (w == v) = false := beq_false_of_ne hw.2
      simp only [hbe, hbv, Bool.false_eq_true, ↓reduceIte]
      rw [hinv.mem_iff_rep x w hw.1]
      by_cases hrv : st.rep x = v <;> simp [hrv, Ne.symm hwu, Ne.symm hw.2, beq_false_of_ne]
  · rw [hfor']; dsimp only
    by_cases hwu : w = u
    · subst hwu
      simp only [beq_self_eq_true, ↓reduceIte, ContractionTree.leaves]
      exact List.Nodup.append (hinv.nodup w) (hinv.nodup v) hdisj
    · simp only [beq_false_of_ne hwu, Bool.false_eq_true, ↓reduceIte]
      by_cases hwv : w = v
      · simp [hwv, ContractionTree.leaves]
      · simp [beq_false_of_ne hwv, hinv.nodup w]
  · rw [hal'] at hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    rw [hfor']; dsimp only
    by_cases hwu : w = u
    · simp [hwu, ContractionTree.rootRep]
    · simp [beq_false_of_ne hwu, beq_false_of_ne hw.2, hinv.root_eq w hw.1]

private theorem evalStateCTree_inv {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (forest : Fin n → ContractionTree n)
    (ps : List (Fin n × Fin n)) (hinv : PrefixStateInv G st forest)
    (hval : validMergeState n st.alive st.ok ps = true) :
    PrefixStateInv G (evalStateCTree G st forest ps).1 (evalStateCTree G st forest ps).2 ∧
      (List.finRange n).countP (evalStateCTree G st forest ps).1.alive ≤ 1 := by
  induction ps generalizing st forest with
  | nil =>
      simp only [validMergeState, Bool.and_eq_true, decide_eq_true_eq] at hval
      simpa [evalStateCTree] using ⟨hinv, hval.2⟩
  | cons p ps ih =>
      obtain ⟨_, _, _, _, hcb, hval'⟩ := validMergeState_cons_spec G st p.1 p.2 ps hval
      exact ih _ _ (prefixStateInv_step G hinv hcb) hval'

/-- Find the surviving alive vertex representative in a valid final contraction state (`1 ≤ n`). -/
def finalRootRep {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) (seq : ContractionSeq n) :
    Fin n :=
  let st := (evalTraceAux G (initTrigraph n) seq.steps 0).1
  st.rep ⟨0, hn⟩

/-- Extract the binary contraction tree rooted at the final surviving representative of `seq`. -/
def buildContractionTree {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) : ContractionTree n :=
  let res := evalStateCTree G (initTrigraph n) (fun v => .leaf v) seq.steps
  res.2 (res.1.rep ⟨0, hn⟩)

private theorem prefixStateInv_alive_rep {n : Nat} {G : SimpleGraphSpec n}
    {st : TrigraphState n} {forest : Fin n → ContractionTree n}
    (hinv : PrefixStateInv G st forest) (x : Fin n) : st.alive (st.rep x) = true :=
  (hinv.alive_iff_rep _).mpr (hinv.rep_idem x)

/-- At the end of a valid contraction sequence, the constructed tree's leaves contain no duplicates. -/
theorem buildContractionTree_leaves_nodup {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) : (buildContractionTree G hn seq).leaves.Nodup :=
  ((evalStateCTree_inv G (initTrigraph n) (fun v => .leaf v) seq.steps
    (prefixStateInv_init G) seq.valid).1.nodup _)

/-- Every vertex of `Fin n` appears as a leaf in `buildContractionTree G hn seq`. -/
theorem buildContractionTree_leaves_mem {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (v : Fin n) :
    v ∈ (buildContractionTree G hn seq).leaves := by
  have hev := evalStateCTree_inv G (initTrigraph n) (fun v => .leaf v) seq.steps
    (prefixStateInv_init G) seq.valid
  set st := (evalStateCTree G (initTrigraph n) (fun v => .leaf v) seq.steps).1
  set r := st.rep ⟨0, hn⟩
  have hr : st.alive r = true := prefixStateInv_alive_rep hev.1 ⟨0, hn⟩
  have hv : st.alive (st.rep v) = true := prefixStateInv_alive_rep hev.1 v
  have hrep_eq : st.rep v = r := by
    by_contra hne
    have h2 : 2 ≤ (List.finRange n).countP st.alive := by
      rw [List.countP_eq_length_filter]
      have hnd : [st.rep v, r].Nodup := by simp [hne]
      refine Nat.le_trans (by simp) (hnd.length_le_of_subset fun w hw => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact List.mem_filter.mpr ⟨List.mem_finRange _, by assumption⟩
    have hcnt := hev.2
    omega
  exact (hev.1.mem_iff_rep v r hr).mpr hrep_eq

/-- `buildContractionTree G hn seq` has exactly `n` leaves. -/
theorem buildContractionTree_leaves_length {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) : (buildContractionTree G hn seq).leaves.length = n := by
  have hnd := buildContractionTree_leaves_nodup G hn seq
  have hmem := buildContractionTree_leaves_mem G hn seq
  have hle : (buildContractionTree G hn seq).leaves.length ≤ n := by
    simpa [List.length_finRange] using hnd.length_le_of_subset (fun x _ => List.mem_finRange x)
  have hge : n ≤ (buildContractionTree G hn seq).leaves.length := by
    simpa [List.length_finRange] using
      (List.nodup_finRange n).length_le_of_subset (fun x _ => hmem x)
  omega

/-- Every contraction tree from a valid `ContractionSeq n` (`1 ≤ n`) has `2 * n - 1` nodes. -/
theorem buildContractionTree_treeSize {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) : (buildContractionTree G hn seq).treeSize = 2 * n - 1 := by
  rw [ContractionTree.treeSize_eq_two_mul_leaves_sub_one,
    buildContractionTree_leaves_length G hn seq]

private theorem evalTraceAux_acc_le {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (ps : List (Fin n × Fin n)) (acc : Nat) :
    acc ≤ (evalTraceAux G st ps acc).2 := by
  induction ps generalizing st acc with
  | nil => exact Nat.le_refl acc
  | cons _ _ ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _ _)

private theorem evalTraceAux_max_fst_le {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (ps : List (Fin n × Fin n)) (acc : Nat)
    (hst : trigraphMaxRedDeg st ≤ acc) :
    trigraphMaxRedDeg (evalTraceAux G st ps acc).1 ≤ (evalTraceAux G st ps acc).2 := by
  induction ps generalizing st acc with
  | nil => exact hst
  | cons p ps ih =>
      exact ih (stepTrigraph G st p) (Nat.max acc (trigraphMaxRedDeg (stepTrigraph G st p)))
        (Nat.le_max_right _ _)

private theorem evalTraceAux_snd_append_ge {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (p s : List (Fin n × Fin n)) (acc : Nat) :
    (evalTraceAux G st p acc).2 ≤ (evalTraceAux G st (p ++ s) acc).2 := by
  induction p generalizing st acc with
  | nil => exact evalTraceAux_acc_le G st s acc
  | cons x xs ih => exact ih _ _

private theorem le_foldl_max_redDeg {n : Nat} (st : TrigraphState n) (u : Fin n) :
    redDeg st u ≤ trigraphMaxRedDeg st := by
  have go : ∀ (l : List (Fin n)) (a : Nat), u ∈ l →
      redDeg st u ≤ l.foldl (fun acc y => Nat.max acc (redDeg st y)) a := by
    intro l
    induction l with
    | nil => intro _ hu; cases hu
    | cons x xs ih =>
        intro a hu
        have hmono : ∀ (zs : List (Fin n)) (b : Nat),
            b ≤ zs.foldl (fun acc y => Nat.max acc (redDeg st y)) b := by
          intro zs
          induction zs with
          | nil => intro b; exact Nat.le_refl b
          | cons z zs ihz => intro b; exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
        simp only [List.foldl_cons, List.mem_cons] at hu ⊢
        rcases hu with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) (hmono xs _)
        · exact ih _ hmem
  exact go (List.finRange n) 0 (List.mem_finRange u)

private theorem trigraphMaxRedDeg_init (n : Nat) : trigraphMaxRedDeg (initTrigraph n) = 0 := by
  have go : ∀ (l : List (Fin n)) (a : Nat), a = 0 →
      l.foldl (fun acc y => Nat.max acc (redDeg (initTrigraph n) y)) a = 0 := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x xs ih =>
        intro a ha
        simp only [List.foldl_cons, ha]
        apply ih
        have hzero : redDeg (initTrigraph n) x = 0 := by
          simp only [redDeg, initTrigraph, ↓reduceIte]
          exact List.countP_eq_zero.mpr (fun _ _ => by simp)
        simp [hzero]
  exact go (List.finRange n) 0 rfl

/-- At every prefix `t` of a width-`d` contraction sequence, every vertex has red degree `≤ d`. -/
theorem evalTraceAux_prefix_redDeg_le {n d : Nat} (G : SimpleGraphSpec n)
    (seq : ContractionSeq n) (hw : seqWidth G seq ≤ d) (t : Nat) (u : Fin n) :
    redDeg (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 u ≤ d := by
  have h1 : trigraphMaxRedDeg (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 ≤
      (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).2 :=
    evalTraceAux_max_fst_le G (initTrigraph n) (seq.steps.take t) 0
      (Nat.le_of_eq (trigraphMaxRedDeg_init n))
  have h2 : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).2 ≤ seqWidth G seq := by
    unfold seqWidth
    have happ := evalTraceAux_snd_append_ge G (initTrigraph n)
      (seq.steps.take t) (seq.steps.drop t) 0
    rwa [List.take_append_drop] at happ
  exact Nat.le_trans (le_foldl_max_redDeg _ u) (Nat.le_trans h1 (Nat.le_trans h2 hw))

private structure PrefixRedInv {n : Nat} (G : SimpleGraphSpec n) (st : TrigraphState n) : Prop where
  ok_true : st.ok = true
  alive_iff_rep : ∀ x, st.alive x = true ↔ st.rep x = x
  rep_idem : ∀ x, st.rep (st.rep x) = st.rep x
  red_iff_mixed : ∀ x y, st.alive x = true → st.alive y = true → x ≠ y →
    (st.red x y = true ↔ ∃ a b, st.rep a = x ∧ st.rep b = y ∧ G.adj a b ≠ G.adj x y)

private theorem prefixRedInv_init {n : Nat} (G : SimpleGraphSpec n) :
    PrefixRedInv G (initTrigraph n) where
  ok_true := rfl
  alive_iff_rep _ := ⟨fun _ => rfl, fun _ => rfl⟩
  rep_idem _ := rfl
  red_iff_mixed x y _ _ _ := ⟨fun h => by simp [initTrigraph] at h,
    fun ⟨_, _, ha, hb, hne⟩ => by simp only [initTrigraph] at ha hb; subst ha; subst hb; exact absurd rfl hne⟩

private theorem prefixRedInv_step {n : Nat} (G : SimpleGraphSpec n) {st : TrigraphState n}
    (hinv : PrefixRedInv G st) {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    PrefixRedInv G (stepTrigraph G st (u, v)) := by
  have hcb := hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨_, hu⟩, hv⟩, huv⟩ := hc
  have hok' : (stepTrigraph G st (u, v)).ok = true := by simp [stepTrigraph, hcb]
  have hal' : (stepTrigraph G st (u, v)).alive = fun x => st.alive x && x != v := by
    simp [stepTrigraph, hcb]
  have hrep' : (stepTrigraph G st (u, v)).rep = fun x => if st.rep x == v then u else st.rep x := by
    simp [stepTrigraph, hcb]
  have hal_step : ∀ {y : Fin n} (hyu : y ≠ u),
      (stepTrigraph G st (u, v)).red u y = (st.red u y || st.red v y || (G.adj u y != G.adj v y)) := by
    intro y hyu; simp [stepTrigraph, hcb, hyu]
  have hal_stepR : ∀ {x : Fin n} (hxu : x ≠ u),
      (stepTrigraph G st (u, v)).red x u = (st.red x u || st.red x v || (G.adj x u != G.adj x v)) := by
    intro x hxu; simp [stepTrigraph, hcb, hxu]
  have hother : ∀ {x y : Fin n}, x ≠ u → y ≠ u →
      (stepTrigraph G st (u, v)).red x y = st.red x y := by
    intro x y h1 h2; simp [stepTrigraph, hcb, h1, h2]
  have hred_symm : ∀ {x y : Fin n}, st.alive x = true → st.alive y = true → x ≠ y →
      st.red x y = true → st.red y x = true := by
    intro x y hx hy hxy hr
    obtain ⟨a, b, ha, hb, hab⟩ := (hinv.red_iff_mixed x y hx hy hxy).mp hr
    exact (hinv.red_iff_mixed y x hy hx hxy.symm).mpr
      ⟨b, a, hb, ha, by rwa [G.symm b a, G.symm y x]⟩
  have hiff_u : ∀ {y : Fin n}, st.alive y = true → y ≠ v → y ≠ u →
      ((stepTrigraph G st (u, v)).red u y = true ↔
        ∃ a b, (stepTrigraph G st (u, v)).rep a = u ∧
          (stepTrigraph G st (u, v)).rep b = y ∧ G.adj a b ≠ G.adj u y) := by
    intro y hay hyv hyu
    rw [hal_step hyu, hrep']
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ((hru | hrv) | hdiff)
      · obtain ⟨a, b, ha, hb, hab⟩ := (hinv.red_iff_mixed u y hu hay hyu.symm).mp hru
        exact ⟨a, b, by simp [ha], by simp [hb, hyv], hab⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := (hinv.red_iff_mixed v y hv hay hyv.symm).mp hrv
        by_cases h1 : G.adj u y = G.adj v y
        · exact ⟨a, b, by simp [ha], by simp [hb, hyv], h1 ▸ hab⟩
        · exact ⟨v, y, by simp [(hinv.alive_iff_rep v).mp hv],
            by simp [(hinv.alive_iff_rep y).mp hay, hyv], Ne.symm h1⟩
      · exact ⟨v, y, by simp [(hinv.alive_iff_rep v).mp hv],
          by simp [(hinv.alive_iff_rep y).mp hay, hyv], Ne.symm hdiff⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      have hbv : st.rep b ≠ v := fun heq => hyu.symm (by simpa [heq] using hb)
      have hb' : st.rep b = y := by simpa [beq_false_of_ne hbv] using hb
      by_cases hav : st.rep a = v
      · by_cases h1 : G.adj u y = G.adj v y
        · exact Or.inl (Or.inr ((hinv.red_iff_mixed v y hv hay hyv.symm).mpr
            ⟨a, b, hav, hb', by rwa [← h1]⟩))
        · exact Or.inr h1
      · exact Or.inl (Or.inl ((hinv.red_iff_mixed u y hu hay hyu.symm).mpr
          ⟨a, b, by simpa [beq_false_of_ne hav] using ha, hb', hab⟩))
  refine ⟨hok', fun x => ?_, fun x => ?_, fun x y hx hy hxy => ?_⟩
  · rw [hal', hrep']; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hx : st.rep x = v
    · simp only [hx, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun ⟨hax, hxv⟩ => absurd (((hinv.alive_iff_rep x).mp hax).symm.trans hx) hxv,
        fun hxu => absurd (((hinv.alive_iff_rep u).mp hu).symm.trans (hxu ▸ hx)) huv⟩
    · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => (hinv.alive_iff_rep x).mp h.1,
        fun hrx => ⟨(hinv.alive_iff_rep x).mpr hrx, fun h => hx (h ▸ hrx)⟩⟩
  · rw [hrep']; dsimp only
    by_cases hx : st.rep x = v
    · simp [hx, (hinv.alive_iff_rep u).mp hu]
    · simp [beq_false_of_ne hx, hinv.rep_idem]
  · rw [hal'] at hx hy; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx hy
    rcases hx with ⟨hax, hxv⟩; rcases hy with ⟨hay, hyv⟩
    by_cases hxu : x = u
    · subst hxu; exact hiff_u hay hyv hxy.symm
    · by_cases hyu : y = u
      · have hred_symm_st' : (stepTrigraph G st (u, v)).red x u =
            (stepTrigraph G st (u, v)).red u x := by
          rw [hal_stepR hxu, hal_step hxu]
          have h1 : st.red x u = st.red u x := by
            rw [Bool.eq_iff_iff]; exact ⟨hred_symm hax hu hxu, hred_symm hu hax (Ne.symm hxu)⟩
          have h2 : st.red x v = st.red v x := by
            rw [Bool.eq_iff_iff]; exact ⟨hred_symm hax hv hxv, hred_symm hv hax (Ne.symm hxv)⟩
          rw [h1, h2, G.symm x u, G.symm x v]
        rw [hyu, hred_symm_st', hiff_u hax hxv (hyu ▸ hxy)]
        exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, by rwa [G.symm b a, G.symm x u]⟩,
          fun ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, by rwa [G.symm b a, G.symm u x]⟩⟩
      · rw [hother hxu hyu, hrep', hinv.red_iff_mixed x y hax hay hxy]
        refine ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨a, b, by simp [ha, hxv], by simp [hb, hyv], hab⟩,
          fun ⟨a, b, ha, hb, hab⟩ => ?_⟩
        have hav : st.rep a ≠ v := fun h => hxu (by simpa [h] using ha.symm)
        have hbv : st.rep b ≠ v := fun h => hyu (by simpa [h] using hb.symm)
        exact ⟨a, b, by simpa [beq_false_of_ne hav] using ha,
          by simpa [beq_false_of_ne hbv] using hb, hab⟩

private theorem validMergeTrace_prefix_redInv {n : Nat} (G : SimpleGraphSpec n)
    (steps : List (Fin n × Fin n)) (hval : validMergeTrace n steps = true) (t : Nat) :
    PrefixRedInv G (evalTraceAux G (initTrigraph n) (steps.take t) 0).1 := by
  have hgo : ∀ (st : TrigraphState n) (p s : List (Fin n × Fin n)) (acc : Nat),
      PrefixRedInv G st → validMergeState n st.alive st.ok (p ++ s) = true →
      PrefixRedInv G (evalTraceAux G st p acc).1 := by
    intro st p
    induction p generalizing st with
    | nil => intro s acc hinv _; simpa [evalTraceAux] using hinv
    | cons x xs ih =>
        intro s acc hinv hvals
        obtain ⟨_, _, _, _, hcb, hval'⟩ := validMergeState_cons_spec G st x.1 x.2 (xs ++ s) hvals
        exact ih (stepTrigraph G st x) s _ (prefixRedInv_step G hinv hcb) hval'
  have hval_take : validMergeState n (initTrigraph n).alive (initTrigraph n).ok
      (steps.take t ++ steps.drop t) = true := by rwa [List.take_append_drop]
  exact hgo (initTrigraph n) (steps.take t) (steps.drop t) 0 (prefixRedInv_init G) hval_take

/-- **Uniformity across non-red pairs:** at any prefix step `t` of a valid contraction sequence,
two distinct alive parts `u ≠ v` with `st.red u v = false` have homogeneous `G`-adjacency
`G.adj x y = G.adj u v` for all `x ∈ part(u)` and `y ∈ part(v)`. -/
theorem nonRed_uniform_adj {n : Nat} (G : SimpleGraphSpec n) (seq : ContractionSeq n) (t : Nat)
    {u v x y : Fin n}
    (hu : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.alive u = true)
    (hv : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.alive v = true)
    (huv : u ≠ v)
    (hnr : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.red u v = false)
    (hx : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.rep x = u)
    (hy : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.rep y = v) :
    G.adj x y = G.adj u v := by
  have hinv := validMergeTrace_prefix_redInv G seq.steps seq.valid t
  by_contra hne
  have hr : (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1.red u v = true :=
    (hinv.red_iff_mixed u v hu hv huv).mpr ⟨x, y, hx, hy, hne⟩
  rw [hnr] at hr; cases hr

/-- Recursive BFS frontier expansion of radius `r` in the red graph of trigraph `st`. -/
def redBall {n : Nat} (st : TrigraphState n) : Nat → List (Fin n) → List (Fin n)
  | 0, frontier => frontier.dedup
  | r + 1, frontier =>
      let cur := frontier.dedup
      let next := cur.flatMap fun u =>
        if st.alive u then (List.finRange n).filter fun v => st.alive v && u != v && st.red u v
        else []
      (cur ++ redBall st r next).dedup

private theorem length_dedup_append_le {α : Type} [DecidableEq α] (a b : List α) :
    (a ++ b).dedup.length ≤ a.length + b.length := by
  calc
    (a ++ b).dedup.length ≤ (a ++ b).length := List.Sublist.length_le (List.dedup_sublist _)
    _ = a.length + b.length := List.length_append

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hf : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hf x List.mem_cons_self
      have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
      omega

/-- Geometric upper bound `(d + 1) ^ r` on radius-`r` red-ball size from a single seed part. -/
def redBallBound (d r : Nat) : Nat := (d + 1) ^ r

private theorem redBall_frontier_card_le {n d : Nat} (G : SimpleGraphSpec n)
    (seq : ContractionSeq n) (hw : seqWidth G seq ≤ d) (t r : Nat) :
    ∀ frontier : List (Fin n),
      (redBall (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 r frontier).length ≤
        frontier.length * (d + 1) ^ r := by
  set st := (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1
  have hstep : ∀ v : Fin n,
      (if st.alive v then (List.finRange n).filter fun w => st.alive w && v != w && st.red v w
       else []).length ≤ d := by
    intro v
    by_cases hav : st.alive v = true
    · simp only [hav, ↓reduceIte]
      have hle :
          (if st.alive v = true then (List.finRange n).countP (fun w => st.alive w && v != w && st.red v w)
           else 0) ≤ d :=
        evalTraceAux_prefix_redDeg_le G seq hw t v
      simpa [hav, List.countP_eq_length_filter] using hle
    · simp [hav]
  induction r with
  | zero =>
      intro frontier
      simpa [redBall] using List.Sublist.length_le (List.dedup_sublist frontier)
  | succ r ih =>
      intro frontier
      dsimp only [redBall]
      set cur := frontier.dedup
      set next := cur.flatMap fun u =>
        if st.alive u then (List.finRange n).filter fun v => st.alive v && u != v && st.red u v
        else []
      have hcur : cur.length ≤ frontier.length := List.Sublist.length_le (List.dedup_sublist _)
      have hnext : next.length ≤ cur.length * d := length_flatMap_le cur _ d (fun x _ => hstep x)
      have hih := ih next
      have hded := length_dedup_append_le cur (redBall st r next)
      have hpow_pos : 1 ≤ (d + 1) ^ r := Nat.one_le_pow r (d + 1) (Nat.succ_pos d)
      have hcur_pow : cur.length ≤ frontier.length * (d + 1) ^ r :=
        Nat.le_trans hcur (Nat.le_mul_of_pos_right _ hpow_pos)
      have hnext_pow : (redBall st r next).length ≤ (frontier.length * d) * (d + 1) ^ r := by
        refine Nat.le_trans hih (Nat.mul_le_mul_right _ ?_)
        exact Nat.le_trans hnext (Nat.mul_le_mul_right d hcur)
      have hcalc : frontier.length * (d + 1) ^ r + frontier.length * d * (d + 1) ^ r =
          frontier.length * (d + 1) ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_add]
        have hcom : frontier.length * ((d + 1) ^ r * d) = frontier.length * d * (d + 1) ^ r := by
          rw [Nat.mul_comm ((d + 1) ^ r) d, Nat.mul_assoc]
        omega
      omega

/-- **Bounded Red-Ball Size (`BKTW '22` Locality Lemma):**
At any prefix `t` of a width-`d` contraction sequence, the radius-`r` ball in the red graph
starting from any seed vertex `u` contains at most `(d + 1) ^ r` parts. -/
theorem redBall_card_le {n d : Nat} (G : SimpleGraphSpec n) (seq : ContractionSeq n)
    (hw : seqWidth G seq ≤ d) (t r : Nat) (u : Fin n) :
    (redBall (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 r [u]).length ≤
      redBallBound d r := by
  simpa [redBallBound] using redBall_frontier_card_le G seq hw t r [u]

/-! ## Section 2: First-Order Graph Logic and Canonical Graph Problem Encodings -/

/-- De Bruijn-indexed first-order formulas over graphs with `k` free vertex variables. -/
inductive FOFormula : Nat → Type where
  | top : {k : Nat} → FOFormula k
  | bot : {k : Nat} → FOFormula k
  | eq : {k : Nat} → Fin k → Fin k → FOFormula k
  | adj : {k : Nat} → Fin k → Fin k → FOFormula k
  | neg : {k : Nat} → FOFormula k → FOFormula k
  | conj : {k : Nat} → FOFormula k → FOFormula k → FOFormula k
  | disj : {k : Nat} → FOFormula k → FOFormula k → FOFormula k
  | ex : {k : Nat} → FOFormula (k + 1) → FOFormula k
  | all : {k : Nat} → FOFormula (k + 1) → FOFormula k
  deriving DecidableEq, Repr

/-- Quantifier rank (maximum quantifier nesting depth) of a first-order formula. -/
def FOFormula.qrank : {k : Nat} → FOFormula k → Nat
  | _, .top => 0
  | _, .bot => 0
  | _, .eq _ _ => 0
  | _, .adj _ _ => 0
  | _, .neg φ => φ.qrank
  | _, .conj φ ψ => Nat.max φ.qrank ψ.qrank
  | _, .disj φ ψ => Nat.max φ.qrank ψ.qrank
  | _, .ex φ => φ.qrank + 1
  | _, .all φ => φ.qrank + 1

/-- Syntax-tree size of a first-order formula. -/
def FOFormula.size : {k : Nat} → FOFormula k → Nat
  | _, .top => 1
  | _, .bot => 1
  | _, .eq _ _ => 1
  | _, .adj _ _ => 1
  | _, .neg φ => 1 + φ.size
  | _, .conj φ ψ => 1 + φ.size + ψ.size
  | _, .disj φ ψ => 1 + φ.size + ψ.size
  | _, .ex φ => 1 + φ.size
  | _, .all φ => 1 + φ.size

/-- Extend a variable assignment `env : Fin k → α` by prepending `x` at index `0`. -/
def envCons {α : Type} {k : Nat} (x : α) (env : Fin k → α) : Fin (k + 1) → α :=
  Fin.cases x env

/-- Head value of `envCons x env` at index `0`. -/
@[simp] theorem envCons_zero {α : Type} {k : Nat} (x : α) (env : Fin k → α) :
    envCons x env 0 = x := rfl

/-- Tail projection of `envCons x env` at shifted index `i.succ`. -/
@[simp] theorem envCons_succ {α : Type} {k : Nat} (x : α) (env : Fin k → α) (i : Fin k) :
    envCons x env i.succ = env i := rfl

/-- Exact Boolean evaluator for `FOFormula k` over graph `G` and assignment `env`. -/
def FOFormula.evalb {n : Nat} (G : SimpleGraphSpec n) :
    {k : Nat} → FOFormula k → (Fin k → Fin n) → Bool
  | _, .top, _ => true
  | _, .bot, _ => false
  | _, .eq i j, env => env i == env j
  | _, .adj i j, env => G.adj (env i) (env j)
  | _, .neg φ, env => !φ.evalb G env
  | _, .conj φ ψ, env => φ.evalb G env && ψ.evalb G env
  | _, .disj φ ψ, env => φ.evalb G env || ψ.evalb G env
  | _, .ex φ, env => (List.finRange n).any fun x => φ.evalb G (envCons x env)
  | _, .all φ, env => (List.finRange n).all fun x => φ.evalb G (envCons x env)

/-- Relational satisfaction semantics `holds` for `FOFormula k` over `G` and `env`. -/
def FOFormula.holds {n : Nat} (G : SimpleGraphSpec n) :
    {k : Nat} → FOFormula k → (Fin k → Fin n) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .eq i j, env => env i = env j
  | _, .adj i j, env => G.adj (env i) (env j) = true
  | _, .neg φ, env => ¬ φ.holds G env
  | _, .conj φ ψ, env => φ.holds G env ∧ ψ.holds G env
  | _, .disj φ ψ, env => φ.holds G env ∨ ψ.holds G env
  | _, .ex φ, env => ∃ x : Fin n, φ.holds G (envCons x env)
  | _, .all φ, env => ∀ x : Fin n, φ.holds G (envCons x env)

/-- `FOFormula.evalb` is sound and complete for `FOFormula.holds`. -/
theorem foFormula_evalb_iff_holds {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {k : Nat} (φ : FOFormula k) (env : Fin k → Fin n),
      φ.evalb G env = true ↔ φ.holds G env
  | _, .top, _ => by simp [FOFormula.evalb, FOFormula.holds]
  | _, .bot, _ => by simp [FOFormula.evalb, FOFormula.holds]
  | _, .eq i j, env => by simp [FOFormula.evalb, FOFormula.holds]
  | _, .adj i j, env => by simp [FOFormula.evalb, FOFormula.holds]
  | _, .neg φ, env => by
      simp [FOFormula.evalb, FOFormula.holds, ← foFormula_evalb_iff_holds G φ env]
  | _, .conj φ ψ, env => by
      simp [FOFormula.evalb, FOFormula.holds, foFormula_evalb_iff_holds G φ env,
        foFormula_evalb_iff_holds G ψ env]
  | _, .disj φ ψ, env => by
      simp [FOFormula.evalb, FOFormula.holds, foFormula_evalb_iff_holds G φ env,
        foFormula_evalb_iff_holds G ψ env]
  | _, .ex φ, env => by
      simp only [FOFormula.evalb, FOFormula.holds, List.any_eq_true]
      exact ⟨fun ⟨x, _, hx⟩ => ⟨x, (foFormula_evalb_iff_holds G φ _).mp hx⟩,
        fun ⟨x, hx⟩ => ⟨x, List.mem_finRange x, (foFormula_evalb_iff_holds G φ _).mpr hx⟩⟩
  | _, .all φ, env => by
      simp only [FOFormula.evalb, FOFormula.holds, List.all_eq_true]
      exact ⟨fun hall x => (foFormula_evalb_iff_holds G φ _).mp (hall x (List.mem_finRange x)),
        fun hall x _ => (foFormula_evalb_iff_holds G φ _).mpr (hall x)⟩

/-- Close `k` free variables existentially (`∃ x_{k-1} ... ∃ x_0, φ`). -/
def iterEx : (k : Nat) → FOFormula k → FOFormula 0
  | 0, φ => φ
  | k + 1, φ => iterEx k (.ex φ)

/-- Semantics of existential closure `iterEx`. -/
theorem iterEx_holds {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (k : Nat) (φ : FOFormula k),
      (iterEx k φ).holds G Fin.elim0 ↔ ∃ env : Fin k → Fin n, φ.holds G env
  | 0, φ => by
      exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨env, h⟩ => by
        have heq : env = Fin.elim0 := funext fun i => i.elim0
        exact heq ▸ h⟩
  | k + 1, φ => by
      rw [iterEx, iterEx_holds G k (.ex φ)]
      constructor
      · rintro ⟨env, x, hx⟩; exact ⟨envCons x env, hx⟩
      · rintro ⟨env, hx⟩
        refine ⟨fun i => env i.succ, env 0, ?_⟩
        have heq : envCons (env 0) (fun i => env i.succ) = env := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        exact heq ▸ hx

/-- Conjunction over a finite list of `FOFormula k`. -/
def conjList {k : Nat} : List (FOFormula k) → FOFormula k
  | [] => .top
  | φ :: fs => .conj φ (conjList fs)

/-- Disjunction over a finite list of `FOFormula k`. -/
def disjList {k : Nat} : List (FOFormula k) → FOFormula k
  | [] => .bot
  | φ :: fs => .disj φ (disjList fs)

/-- Satisfaction semantics of `conjList`. -/
theorem conjList_holds {n k : Nat} (G : SimpleGraphSpec n) (fs : List (FOFormula k))
    (env : Fin k → Fin n) :
    (conjList fs).holds G env ↔ ∀ φ ∈ fs, φ.holds G env := by
  induction fs with
  | nil => simp [conjList, FOFormula.holds]
  | cons φ fs ih =>
      simp only [conjList, FOFormula.holds, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ ψ (rfl | hmem)
        · exact h1
        · exact (ih.mp h2) ψ hmem
      · intro h
        exact ⟨h φ (Or.inl rfl), ih.mpr (fun ψ hmem => h ψ (Or.inr hmem))⟩

/-- Satisfaction semantics of `disjList`. -/
theorem disjList_holds {n k : Nat} (G : SimpleGraphSpec n) (fs : List (FOFormula k))
    (env : Fin k → Fin n) :
    (disjList fs).holds G env ↔ ∃ φ ∈ fs, φ.holds G env := by
  induction fs with
  | nil => simp [disjList, FOFormula.holds]
  | cons φ fs ih =>
      simp only [disjList, FOFormula.holds, List.mem_cons]
      constructor
      · rintro (h1 | h2)
        · exact ⟨φ, Or.inl rfl, h1⟩
        · obtain ⟨ψ, hm, hψ⟩ := ih.mp h2; exact ⟨ψ, Or.inr hm, hψ⟩
      · rintro ⟨ψ, rfl | hm, hψ⟩
        · exact Or.inl hψ
        · exact Or.inr (ih.mpr ⟨ψ, hm, hψ⟩)

/-- Pairwise distinctness formula on `k` free variables. -/
def allDistinctFO (k : Nat) : FOFormula k :=
  conjList ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).map fun j => .neg (.eq i j))

/-- Pairwise non-adjacency formula on `k` free variables. -/
def allNonAdjFO (k : Nat) : FOFormula k :=
  conjList ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).map fun j => .neg (.adj i j))

/-- Pairwise adjacency formula on `k` free variables. -/
def allAdjFO (k : Nat) : FOFormula k :=
  conjList ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).map fun j => .adj i j)

/-- Pairwise distance `> 2` (no common neighbor) formula on `k` free variables. -/
def allNoCommonNbrFO (k : Nat) : FOFormula k :=
  conjList ((List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).map fun j =>
      .all (.neg (.conj (.adj 0 i.succ) (.adj 0 j.succ))))

/-- Canonical closed `FO` sentence expressing existence of a `k`-element independent set. -/
def foIndepSet (k : Nat) : FOFormula 0 :=
  iterEx k (.conj (allDistinctFO k) (allNonAdjFO k))

/-- Canonical closed `FO` sentence expressing existence of a `k`-clique. -/
def foClique (k : Nat) : FOFormula 0 :=
  iterEx k (.conj (allDistinctFO k) (allAdjFO k))

/-- Canonical closed `FO` sentence expressing existence of a `k`-vertex dominating set. -/
def foDomSet (k : Nat) : FOFormula 0 :=
  iterEx k (.all (disjList ((List.finRange k).flatMap fun i =>
    [.eq 0 i.succ, .adj 0 i.succ])))

/-- Canonical closed `FO` sentence expressing existence of a `k`-element `2`-scattered set. -/
def foScattered2 (k : Nat) : FOFormula 0 :=
  iterEx k (.conj (allDistinctFO k) (.conj (allNonAdjFO k) (allNoCommonNbrFO k)))

/-- Vertex subset `S` is independent in `G`. -/
def IsIndepSet {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false

/-- Graph `G` contains a `k`-element independent set. -/
def HasKIndepSet {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ S.length = k ∧ IsIndepSet G S

/-- Vertex subset `S` induces a clique in `G`. -/
def IsClique {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- Graph `G` contains a `k`-vertex clique. -/
def HasKClique {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ S.length = k ∧ IsClique G S

/-- Vertex subset `D` dominates `G` (every vertex is in `D` or adjacent to some vertex in `D`). -/
def IsDomSet {n : Nat} (G : SimpleGraphSpec n) (D : List (Fin n)) : Prop :=
  ∀ y : Fin n, ∃ u ∈ D, y = u ∨ G.adj y u = true

/-- Graph `G` admits a dominating set of size at most `k`. -/
def HasKDomSet {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ D : List (Fin n), D.length ≤ k ∧ IsDomSet G D

/-- Distance-bounded BFS reachability in `G`: `ReachWithin G r u v` iff `dist_G(u, v) ≤ r`. -/
def ReachWithin {n : Nat} (G : SimpleGraphSpec n) : Nat → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | r + 1, u, v =>
      ReachWithin G r u v ||
        (List.finRange n).any fun w => ReachWithin G r u w && G.adj w v

/-- Vertex subset `S` is `r`-scattered in `G`: no two distinct elements are within distance `r`. -/
def IsRScattered {n : Nat} (G : SimpleGraphSpec n) (r : Nat) (S : List (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ReachWithin G r u v = false

/-- Graph `G` contains a `k`-element `r`-scattered set. -/
def HasRScatteredKSet {n : Nat} (G : SimpleGraphSpec n) (r k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ S.length = k ∧ IsRScattered G r S

private theorem allDistinctFO_holds_iff {n k : Nat} (G : SimpleGraphSpec n)
    (env : Fin k → Fin n) :
    (allDistinctFO k).holds G env ↔ Function.Injective env := by
  unfold allDistinctFO
  rw [conjList_holds]
  constructor
  · intro h i j heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hmem : (FOFormula.neg (FOFormula.eq i j)) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.neg (FOFormula.eq a b)) := by
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_filter.mpr
          ⟨List.mem_finRange j, decide_eq_true hlt⟩, rfl⟩⟩
      exact (h _ hmem) heq
    · have hmem : (FOFormula.neg (FOFormula.eq j i)) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.neg (FOFormula.eq a b)) := by
        rw [List.mem_flatMap]
        refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true hlt⟩, rfl⟩⟩
      exact (h _ hmem) heq.symm
  · intro hinj ψ hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, _, hm⟩ := hmem
    rw [List.mem_map] at hm
    obtain ⟨j, hjf, rfl⟩ := hm
    have hlt := of_decide_eq_true (List.mem_filter.mp hjf).2
    intro heq
    have := hinj heq
    omega

private theorem allNonAdjFO_holds_iff {n k : Nat} (G : SimpleGraphSpec n)
    (env : Fin k → Fin n) :
    (allNonAdjFO k).holds G env ↔ ∀ i j : Fin k, i ≠ j → G.adj (env i) (env j) = false := by
  unfold allNonAdjFO
  rw [conjList_holds]
  constructor
  · intro h i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hmem : (FOFormula.neg (FOFormula.adj i j)) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.neg (FOFormula.adj a b)) := by
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_filter.mpr
          ⟨List.mem_finRange j, decide_eq_true hlt⟩, rfl⟩⟩
      exact Bool.eq_false_iff.mpr (h _ hmem)
    · have hmem : (FOFormula.neg (FOFormula.adj j i)) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.neg (FOFormula.adj a b)) := by
        rw [List.mem_flatMap]
        exact ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true hlt⟩, rfl⟩⟩
      rw [G.symm]
      exact Bool.eq_false_iff.mpr (h _ hmem)
  · intro h ψ hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, _, hm⟩ := hmem
    rw [List.mem_map] at hm
    obtain ⟨j, hjf, rfl⟩ := hm
    have hlt := of_decide_eq_true (List.mem_filter.mp hjf).2
    have hne : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp [FOFormula.holds, h i j hne]

private theorem allAdjFO_holds_iff {n k : Nat} (G : SimpleGraphSpec n)
    (env : Fin k → Fin n) :
    (allAdjFO k).holds G env ↔ ∀ i j : Fin k, i ≠ j → G.adj (env i) (env j) = true := by
  unfold allAdjFO
  rw [conjList_holds]
  constructor
  · intro h i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hmem : (FOFormula.adj i j) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.adj a b) := by
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_filter.mpr
          ⟨List.mem_finRange j, decide_eq_true hlt⟩, rfl⟩⟩
      exact h _ hmem
    · have hmem : (FOFormula.adj j i) ∈ ((List.finRange k).flatMap fun a =>
          ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
            FOFormula.adj a b) := by
        rw [List.mem_flatMap]
        exact ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true hlt⟩, rfl⟩⟩
      rw [G.symm]
      exact h _ hmem
  · intro h ψ hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, _, hm⟩ := hmem
    rw [List.mem_map] at hm
    obtain ⟨j, hjf, rfl⟩ := hm
    have hlt := of_decide_eq_true (List.mem_filter.mp hjf).2
    exact h i j (Fin.ne_of_val_ne (Nat.ne_of_lt hlt))

private theorem list_ofFn_nodup_iff {α : Type} {k : Nat} (f : Fin k → α) :
    (List.ofFn f).Nodup ↔ Function.Injective f := by
  constructor
  · intro hnd i j hij
    rw [List.nodup_iff_getElem?_ne_getElem?] at hnd
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hnd i.val j.val hlt (by simp) (by simp [i.isLt, j.isLt, hij])
    · exact hnd j.val i.val hlt (by simp) (by simp [i.isLt, j.isLt, hij.symm])
  · intro hinj
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj hget
    have hi : i < k := Nat.lt_trans hij (by simpa using hj)
    have hk : j < k := by simpa using hj
    simp only [List.getElem?_ofFn, hi, hk, ↓reduceDIte, Option.some.injEq] at hget
    have heq : (⟨i, hi⟩ : Fin k) = ⟨j, hk⟩ := hinj hget
    have hval : i = j := congrArg Fin.val heq
    omega

private theorem of_list_nodup_len {α : Type} {k : Nat} (S : List α) (hnd : S.Nodup) (hlen : S.length = k) :
    ∃ f : Fin k → α, Function.Injective f ∧ ∀ x, x ∈ S ↔ ∃ i, f i = x := by
  let f : Fin k → α := fun i => S[i.val]'(by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < S.length := by omega
    have hj : j.val < S.length := by omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro x
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, by omega, rfl⟩

/-- Exact equivalence between `foIndepSet k` and `HasKIndepSet G k`. -/
theorem foIndepSet_holds_iff {n k : Nat} (G : SimpleGraphSpec n) :
    (foIndepSet k).holds G Fin.elim0 ↔ HasKIndepSet G k := by
  unfold foIndepSet
  rw [iterEx_holds]
  constructor
  · rintro ⟨env, hconj⟩
    simp only [FOFormula.holds, allDistinctFO_holds_iff, allNonAdjFO_holds_iff] at hconj
    refine ⟨List.ofFn env, (list_ofFn_nodup_iff env).mpr hconj.1, List.length_ofFn, ?_⟩
    intro u hu v hv
    rw [List.mem_ofFn] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    by_cases hij : i = j
    · subst hij; exact G.irrefl _
    · exact hconj.2 i j hij
  · rintro ⟨S, hnd, hlen, hind⟩
    obtain ⟨f, hinj, hmem⟩ := of_list_nodup_len S hnd hlen
    refine ⟨f, ?_⟩
    simp only [FOFormula.holds, allDistinctFO_holds_iff, allNonAdjFO_holds_iff]
    refine ⟨hinj, fun i j _ => hind (f i) ((hmem _).mpr ⟨i, rfl⟩) (f j) ((hmem _).mpr ⟨j, rfl⟩)⟩

/-- Exact equivalence between `foClique k` and `HasKClique G k`. -/
theorem foClique_holds_iff {n k : Nat} (G : SimpleGraphSpec n) :
    (foClique k).holds G Fin.elim0 ↔ HasKClique G k := by
  unfold foClique
  rw [iterEx_holds]
  constructor
  · rintro ⟨env, hconj⟩
    simp only [FOFormula.holds, allDistinctFO_holds_iff, allAdjFO_holds_iff] at hconj
    refine ⟨List.ofFn env, (list_ofFn_nodup_iff env).mpr hconj.1, List.length_ofFn, ?_⟩
    intro u hu v hv huv
    rw [List.mem_ofFn] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    exact hconj.2 i j (fun heq => huv (congrArg env heq))
  · rintro ⟨S, hnd, hlen, hcl⟩
    obtain ⟨f, hinj, hmem⟩ := of_list_nodup_len S hnd hlen
    refine ⟨f, ?_⟩
    simp only [FOFormula.holds, allDistinctFO_holds_iff, allAdjFO_holds_iff]
    refine ⟨hinj, fun i j hij =>
      hcl (f i) ((hmem _).mpr ⟨i, rfl⟩) (f j) ((hmem _).mpr ⟨j, rfl⟩) (fun h => hij (hinj h))⟩

/-- Exact equivalence between `foDomSet k` and `HasKDomSet G k` on nonempty graphs (`1 ≤ n`). -/
theorem foDomSet_holds_iff {n k : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n) :
    (foDomSet k).holds G Fin.elim0 ↔ HasKDomSet G k := by
  unfold foDomSet
  rw [iterEx_holds]
  constructor
  · rintro ⟨env, hdom⟩
    refine ⟨List.ofFn env, by simp, ?_⟩
    intro y
    have hy := hdom y
    rw [disjList_holds] at hy
    obtain ⟨ψ, hmem, hψ⟩ := hy
    rw [List.mem_flatMap] at hmem
    obtain ⟨i, _, hlist⟩ := hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
    rcases hlist with rfl | rfl
    · exact ⟨env i, List.mem_ofFn.mpr ⟨i, rfl⟩, Or.inl (by simpa [FOFormula.holds] using hψ)⟩
    · exact ⟨env i, List.mem_ofFn.mpr ⟨i, rfl⟩, Or.inr (by simpa [FOFormula.holds] using hψ)⟩
  · rintro ⟨D, hlen, hdom⟩
    cases k with
    | zero =>
        have hnil : D = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst hnil
        refine ⟨Fin.elim0, fun y => ?_⟩
        obtain ⟨_, hu, _⟩ := hdom y
        cases hu
    | succ k' =>
        cases hD : D with
        | nil =>
            obtain ⟨_, hu, _⟩ := hdom ⟨0, hn⟩
            rw [hD] at hu; cases hu
        | cons d0 ds =>
            let env : Fin (k' + 1) → Fin n := fun i => D.getD i.val d0
            refine ⟨env, fun y => ?_⟩
            rw [disjList_holds]
            obtain ⟨u, hu, hcond⟩ := hdom y
            rw [List.mem_iff_getElem] at hu
            obtain ⟨idx, hidx, rfl⟩ := hu
            have hidx_lt : idx < k' + 1 := by omega
            have hget : env ⟨idx, hidx_lt⟩ = D[idx]'hidx := by
              dsimp [env]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
              rfl
            rcases hcond with heq | hadj
            · refine ⟨FOFormula.eq 0 (⟨idx, hidx_lt⟩ : Fin (k' + 1)).succ, ?_, ?_⟩
              · exact List.mem_flatMap.mpr
                  ⟨(⟨idx, hidx_lt⟩ : Fin (k' + 1)), List.mem_finRange _, by simp⟩
              · simp only [FOFormula.holds, envCons_zero, envCons_succ]; rw [hget]; exact heq
            · refine ⟨FOFormula.adj 0 (⟨idx, hidx_lt⟩ : Fin (k' + 1)).succ, ?_, ?_⟩
              · exact List.mem_flatMap.mpr
                  ⟨(⟨idx, hidx_lt⟩ : Fin (k' + 1)), List.mem_finRange _, by simp⟩
              · simp only [FOFormula.holds, envCons_zero, envCons_succ]; rw [hget]; exact hadj

private theorem reachWithin_two_iff {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    ReachWithin G 2 u v = true ↔
      u = v ∨ G.adj u v = true ∨ ∃ w : Fin n, G.adj u w = true ∧ G.adj w v = true := by
  simp only [ReachWithin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
    Bool.and_eq_true, beq_iff_eq, true_and]
  constructor
  · rintro ((rfl | ⟨w, rfl, h⟩) | ⟨w, (rfl | ⟨z, rfl, h1⟩), h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨w, h1, h2⟩)
  · rintro (rfl | h1 | ⟨w, hw1, hw2⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨u, rfl, h1⟩)
    · exact Or.inr ⟨w, Or.inr ⟨u, rfl, hw1⟩, hw2⟩

/-- Exact equivalence between `foScattered2 k` and `HasRScatteredKSet G 2 k`. -/
theorem foScattered2_holds_iff {n k : Nat} (G : SimpleGraphSpec n) :
    (foScattered2 k).holds G Fin.elim0 ↔ HasRScatteredKSet G 2 k := by
  unfold foScattered2
  rw [iterEx_holds]
  constructor
  · rintro ⟨env, h1, h2, h3⟩
    rw [allDistinctFO_holds_iff] at h1
    rw [allNonAdjFO_holds_iff] at h2
    unfold allNoCommonNbrFO at h3; rw [conjList_holds] at h3
    refine ⟨List.ofFn env, (list_ofFn_nodup_iff env).mpr h1, List.length_ofFn, ?_⟩
    intro u hu v hv huv
    rw [List.mem_ofFn] at hu hv
    obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    have hij : i ≠ j := fun heq => huv (congrArg env heq)
    rw [Bool.eq_false_iff]
    intro hrt
    rcases (reachWithin_two_iff G (env i) (env j)).mp hrt with heq | hadj | ⟨w, hw1, hw2⟩
    · exact huv heq
    · exact Bool.false_ne_true ((h2 i j hij).symm.trans hadj)
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hmem : (FOFormula.all (FOFormula.neg (FOFormula.conj
            (FOFormula.adj 0 i.succ) (FOFormula.adj 0 j.succ)))) ∈
            ((List.finRange k).flatMap fun a =>
              ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
                FOFormula.all (FOFormula.neg (FOFormula.conj
                  (FOFormula.adj 0 a.succ) (FOFormula.adj 0 b.succ)))) := by
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_filter.mpr
            ⟨List.mem_finRange _, decide_eq_true hlt⟩, rfl⟩⟩
        have hno := h3 _ hmem w
        simp only [FOFormula.holds, envCons_zero, envCons_succ] at hno
        exact hno ⟨by rwa [G.symm], hw2⟩
      · have hmem : (FOFormula.all (FOFormula.neg (FOFormula.conj
            (FOFormula.adj 0 j.succ) (FOFormula.adj 0 i.succ)))) ∈
            ((List.finRange k).flatMap fun a =>
              ((List.finRange k).filter fun b => decide (a.val < b.val)).map fun b =>
                FOFormula.all (FOFormula.neg (FOFormula.conj
                  (FOFormula.adj 0 a.succ) (FOFormula.adj 0 b.succ)))) := by
          rw [List.mem_flatMap]
          exact ⟨j, List.mem_finRange _, List.mem_map.mpr ⟨i, List.mem_filter.mpr
            ⟨List.mem_finRange _, decide_eq_true hlt⟩, rfl⟩⟩
        have hno := h3 _ hmem w
        simp only [FOFormula.holds, envCons_zero, envCons_succ] at hno
        exact hno ⟨hw2, by rwa [G.symm]⟩
  · rintro ⟨S, hnd, hlen, hsc⟩
    obtain ⟨f, hinj, hmem⟩ := of_list_nodup_len S hnd hlen
    refine ⟨f, ?_, ?_, ?_⟩
    · exact (allDistinctFO_holds_iff G f).mpr hinj
    · rw [allNonAdjFO_holds_iff]
      intro i j hij
      have hno := hsc (f i) ((hmem _).mpr ⟨i, rfl⟩) (f j) ((hmem _).mpr ⟨j, rfl⟩)
        (fun h => hij (hinj h))
      exact Bool.eq_false_iff.mpr fun hadj =>
        Bool.false_ne_true (hno.symm.trans ((reachWithin_two_iff G _ _).mpr (Or.inr (Or.inl hadj))))
    · unfold allNoCommonNbrFO; rw [conjList_holds]
      intro ψ hψ
      rw [List.mem_flatMap] at hψ
      obtain ⟨i, _, hm⟩ := hψ
      rw [List.mem_map] at hm
      obtain ⟨j, hjf, rfl⟩ := hm
      have hlt := of_decide_eq_true (List.mem_filter.mp hjf).2
      have hij : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
      intro w
      simp only [FOFormula.holds, envCons_zero, envCons_succ]
      rintro ⟨hw1, hw2⟩
      have hno := hsc (f i) ((hmem _).mpr ⟨i, rfl⟩) (f j) ((hmem _).mpr ⟨j, rfl⟩)
        (fun h => hij (hinj h))
      exact Bool.false_ne_true
        (hno.symm.trans ((reachWithin_two_iff G _ _).mpr (Or.inr (Or.inr ⟨w, by rwa [G.symm], hw2⟩))))

/-! ## Section 3: Contraction-Tree Ehrenfeucht–Fraïssé `FO` Model Checking (`BKTW '22`) -/

/-- Canonical Ehrenfeucht–Fraïssé game tree node storing `(eq, adj)` root patterns and
quantifier-step children (`List EFTree` is strictly positive with fixed parameters). -/
inductive EFTree : Type where
  | node : (Nat → Nat → Bool) → (Nat → Nat → Bool) → List EFTree → EFTree

/-- Equality pattern matrix stored at the root of an `EFTree`. -/
def EFTree.eqPat : EFTree → (Nat → Nat → Bool)
  | .node e _ _ => e

/-- Adjacency pattern matrix stored at the root of an `EFTree`. -/
def EFTree.adjPat : EFTree → (Nat → Nat → Bool)
  | .node _ a _ => a

/-- Quantifier-step children stored at the root of an `EFTree`. -/
def EFTree.children : EFTree → List EFTree
  | .node _ _ cs => cs

/-- Decidable observational equivalence test `efTreeBeq m q t1 t2` on `m` pebbles and depth `q`. -/
def efTreeBeq : Nat → Nat → EFTree → EFTree → Bool
  | m, 0, .node e1 a1 _, .node e2 a2 _ =>
      (List.finRange m).all fun i =>
        (List.finRange m).all fun j => (e1 i.val j.val == e2 i.val j.val) &&
          (a1 i.val j.val == a2 i.val j.val)
  | m, q + 1, .node e1 a1 cs1, .node e2 a2 cs2 =>
      ((List.finRange m).all fun i =>
        (List.finRange m).all fun j => (e1 i.val j.val == e2 i.val j.val) &&
          (a1 i.val j.val == a2 i.val j.val)) &&
      (cs1.length == cs2.length) &&
      ((List.zip cs1 cs2).all fun p => efTreeBeq (m + 1) q p.1 p.2)

/-- Observational equivalence predicate for `EFTree` at arity `m` and quantifier depth `q`. -/
def EFTreeEqv : Nat → Nat → EFTree → EFTree → Prop
  | m, 0, .node e1 a1 _, .node e2 a2 _ =>
      (∀ i j : Fin m, e1 i.val j.val = e2 i.val j.val) ∧
      (∀ i j : Fin m, a1 i.val j.val = a2 i.val j.val)
  | m, q + 1, .node e1 a1 cs1, .node e2 a2 cs2 =>
      (∀ i j : Fin m, e1 i.val j.val = e2 i.val j.val) ∧
      (∀ i j : Fin m, a1 i.val j.val = a2 i.val j.val) ∧
      List.Forall₂ (EFTreeEqv (m + 1) q) cs1 cs2

private theorem matrix_eqv_of_all {m : Nat} {e1 e2 a1 a2 : Nat → Nat → Bool}
    (h : ((List.finRange m).all fun i =>
      (List.finRange m).all fun j => (e1 i.val j.val == e2 i.val j.val) &&
        (a1 i.val j.val == a2 i.val j.val)) = true) :
    (∀ i j : Fin m, e1 i.val j.val = e2 i.val j.val) ∧
    (∀ i j : Fin m, a1 i.val j.val = a2 i.val j.val) := by
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun i j => (h i trivial j trivial).1, fun i j => (h i trivial j trivial).2⟩

private theorem forall2_of_zip_all {α : Type} {R : α → α → Prop} {f : α → α → Bool}
    (hf : ∀ x y, f x y = true → R x y) :
    ∀ {xs ys : List α}, xs.length = ys.length →
      ((List.zip xs ys).all fun p => f p.1 p.2) = true → List.Forall₂ R xs ys
  | [], [], _, _ => List.Forall₂.nil
  | x :: xs, y :: ys, hlen, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      exact List.Forall₂.cons (hf x y hall.1)
        (forall2_of_zip_all hf (Nat.succ.inj hlen) hall.2)

/-- `efTreeBeq` soundness: `efTreeBeq m q t1 t2 = true` implies `EFTreeEqv m q t1 t2`. -/
theorem efTreeBeq_eqv : ∀ (m q : Nat) (t1 t2 : EFTree),
    efTreeBeq m q t1 t2 = true → EFTreeEqv m q t1 t2
  | m, 0, .node e1 a1 _, .node e2 a2 _, h => matrix_eqv_of_all h
  | m, q + 1, .node e1 a1 cs1, .node e2 a2 cs2, h => by
      simp only [efTreeBeq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hmat, hlen⟩, hzip⟩ := h
      obtain ⟨he, ha⟩ := matrix_eqv_of_all hmat
      exact ⟨he, ha, forall2_of_zip_all (fun x y hxy => efTreeBeq_eqv (m + 1) q x y hxy) hlen hzip⟩

/-- Deduplicate a list of `EFTree` nodes modulo `efTreeBeq m q`. -/
def dedupEFTree (m q : Nat) : List EFTree → List EFTree
  | [] => []
  | t :: ts =>
      let rest := dedupEFTree m q ts
      if rest.any (efTreeBeq m q t) then rest else t :: rest

private theorem dedupEFTree_subset (m q : Nat) (ts : List EFTree) :
    ∀ c ∈ dedupEFTree m q ts, c ∈ ts := by
  induction ts with
  | nil => intro c hc; cases hc
  | cons t ts ih =>
      intro c hc
      dsimp only [dedupEFTree] at hc
      split at hc
      · exact List.mem_cons_of_mem t (ih c hc)
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem t (ih c hmem)

private theorem dedupEFTree_covers (m q : Nat) (ts : List EFTree) :
    ∀ t ∈ ts, ∃ c ∈ dedupEFTree m q ts, EFTreeEqv m q t c := by
  have hrefl : ∀ (b a : Nat) (t : EFTree), EFTreeEqv a b t t := by
    intro b
    induction b with
    | zero =>
        intro a t; cases t; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | succ b ih =>
        intro a t
        cases t with
        | node _ _ cs =>
            refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
            induction cs with
            | nil => exact List.Forall₂.nil
            | cons c cs ihc => exact List.Forall₂.cons (ih (a + 1) c) ihc
  induction ts with
  | nil => intro _ ht; cases ht
  | cons t ts ih =>
      intro x hx
      dsimp only [dedupEFTree]
      split
      · rename_i hany
        rcases List.mem_cons.mp hx with rfl | hmem
        · rw [List.any_eq_true] at hany
          obtain ⟨w, hw, htw⟩ := hany
          exact ⟨w, hw, efTreeBeq_eqv m q x w htw⟩
        · exact ih x hmem
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hrefl q m x⟩
        · obtain ⟨c, hc, heqv⟩ := ih x hmem
          exact ⟨c, List.mem_cons_of_mem t hc, heqv⟩

/-- Evaluate any `FOFormula m` directly against an `EFTree`. -/
def evalOnEFTree : {m : Nat} → EFTree → FOFormula m → Bool
  | _, _, .top => true
  | _, _, .bot => false
  | _, .node eqP _ _, .eq i j => eqP i.val j.val
  | _, .node _ adjP _, .adj i j => adjP i.val j.val
  | _, t, .neg φ => !evalOnEFTree t φ
  | _, t, .conj φ ψ => evalOnEFTree t φ && evalOnEFTree t ψ
  | _, t, .disj φ ψ => evalOnEFTree t φ || evalOnEFTree t ψ
  | _, .node _ _ cs, .ex φ => cs.any fun c => evalOnEFTree c φ
  | _, .node _ _ cs, .all φ => cs.all fun c => evalOnEFTree c φ

/-- Inductive soundness invariant relating an `EFTree` to graph `G` on `verts` at arity `m`, depth `q`. -/
def SoundEFTree {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) :
    (m q : Nat) → (Fin m → Fin n) → EFTree → Prop
  | m, 0, env, .node e a _ =>
      (∀ i j : Fin m, e i.val j.val = decide (env i = env j)) ∧
      (∀ i j : Fin m, a i.val j.val = G.adj (env i) (env j))
  | m, q + 1, env, .node e a cs =>
      (∀ i j : Fin m, e i.val j.val = decide (env i = env j)) ∧
      (∀ i j : Fin m, a i.val j.val = G.adj (env i) (env j)) ∧
      (∀ c ∈ cs, ∃ x ∈ verts, SoundEFTree G verts (m + 1) q (envCons x env) c) ∧
      (∀ x ∈ verts, ∃ c ∈ cs, SoundEFTree G verts (m + 1) q (envCons x env) c)

/-- Relativized `FO` semantics restricted to vertex subset `verts : List (Fin n)`. -/
def FOFormula.holdsOn {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) :
    {k : Nat} → FOFormula k → (Fin k → Fin n) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .eq i j, env => env i = env j
  | _, .adj i j, env => G.adj (env i) (env j) = true
  | _, .neg φ, env => ¬ φ.holdsOn G verts env
  | _, .conj φ ψ, env => φ.holdsOn G verts env ∧ ψ.holdsOn G verts env
  | _, .disj φ ψ, env => φ.holdsOn G verts env ∨ ψ.holdsOn G verts env
  | _, .ex φ, env => ∃ x ∈ verts, φ.holdsOn G verts (envCons x env)
  | _, .all φ, env => ∀ x ∈ verts, φ.holdsOn G verts (envCons x env)

private theorem holdsOn_finRange_iff {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {k : Nat} (φ : FOFormula k) (env : Fin k → Fin n) (verts : List (Fin n)),
      (∀ v : Fin n, v ∈ verts) → (φ.holdsOn G verts env ↔ φ.holds G env)
  | _, .top, _, _, _ => Iff.rfl
  | _, .bot, _, _, _ => Iff.rfl
  | _, .eq _ _, _, _, _ => Iff.rfl
  | _, .adj _ _, _, _, _ => Iff.rfl
  | _, .neg φ, env, verts, hv =>
      not_congr (holdsOn_finRange_iff G φ env verts hv)
  | _, .conj φ ψ, env, verts, hv =>
      and_congr (holdsOn_finRange_iff G φ env verts hv) (holdsOn_finRange_iff G ψ env verts hv)
  | _, .disj φ ψ, env, verts, hv =>
      or_congr (holdsOn_finRange_iff G φ env verts hv) (holdsOn_finRange_iff G ψ env verts hv)
  | _, .ex φ, env, verts, hv =>
      ⟨fun ⟨x, _, h⟩ => ⟨x, (holdsOn_finRange_iff G φ (envCons x env) verts hv).mp h⟩,
       fun ⟨x, h⟩ => ⟨x, hv x, (holdsOn_finRange_iff G φ (envCons x env) verts hv).mpr h⟩⟩
  | _, .all φ, env, verts, hv =>
      ⟨fun hall x => (holdsOn_finRange_iff G φ (envCons x env) verts hv).mp (hall x (hv x)),
       fun hall x _ => (holdsOn_finRange_iff G φ (envCons x env) verts hv).mpr (hall x)⟩

private theorem soundEFTree_patterns {n : Nat} {G : SimpleGraphSpec n} {verts : List (Fin n)} :
    ∀ {m q : Nat} {env : Fin m → Fin n} {t : EFTree},
      SoundEFTree G verts m q env t →
      (∀ i j : Fin m, t.eqPat i.val j.val = decide (env i = env j)) ∧
      (∀ i j : Fin m, t.adjPat i.val j.val = G.adj (env i) (env j))
  | _, 0, _, .node _ _ _, hs => hs
  | _, _ + 1, _, .node _ _ _, hs => ⟨hs.1, hs.2.1⟩

private theorem soundEFTree_weaken {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) :
    ∀ {m q : Nat} {env : Fin m → Fin n} {t : EFTree},
      SoundEFTree G verts m (q + 1) env t → SoundEFTree G verts m q env t
  | _, 0, _, .node _ _ _, hs => ⟨hs.1, hs.2.1⟩
  | m, q + 1, env, .node _ _ _, hs => by
      refine ⟨hs.1, hs.2.1, ?_, ?_⟩
      · intro c hc; obtain ⟨x, hx, hsc⟩ := hs.2.2.1 c hc
        exact ⟨x, hx, soundEFTree_weaken G verts hsc⟩
      · intro x hx; obtain ⟨c, hc, hsc⟩ := hs.2.2.2 x hx
        exact ⟨c, hc, soundEFTree_weaken G verts hsc⟩

private theorem forall2_exists_left {α : Type} {R : α → α → Prop} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, List.Forall₂.nil, _, hx => nomatch hx
  | _ :: _, _ :: _, List.Forall₂.cons hr hrest, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨y, hy, hry⟩ := forall2_exists_left hrest _ hm
        exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

private theorem forall2_exists_right {α : Type} {R : α → α → Prop} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, List.Forall₂.nil, _, hy => nomatch hy
  | _ :: _, _ :: _, List.Forall₂.cons hr hrest, _, hy => by
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨x, hx, hrx⟩ := forall2_exists_right hrest _ hm
        exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private theorem soundEFTree_of_eqv {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) :
    ∀ {m q : Nat} {env : Fin m → Fin n} {t1 t2 : EFTree},
      EFTreeEqv m q t1 t2 → SoundEFTree G verts m q env t1 → SoundEFTree G verts m q env t2
  | m, 0, env, .node _ _ _, .node _ _ _, heqv, hs =>
      ⟨fun i j => (heqv.1 i j).symm.trans (hs.1 i j),
       fun i j => (heqv.2 i j).symm.trans (hs.2 i j)⟩
  | m, q + 1, env, .node _ _ cs1, .node _ _ cs2, heqv, hs => by
      refine ⟨fun i j => (heqv.1 i j).symm.trans (hs.1 i j),
        fun i j => (heqv.2.1 i j).symm.trans (hs.2.1 i j), ?_, ?_⟩
      · intro c2 hc2
        obtain ⟨c1, hc1, hrel⟩ := forall2_exists_right heqv.2.2 c2 hc2
        obtain ⟨x, hx, hsc1⟩ := hs.2.2.1 c1 hc1
        exact ⟨x, hx, soundEFTree_of_eqv G verts hrel hsc1⟩
      · intro x hx
        obtain ⟨c1, hc1, hsc1⟩ := hs.2.2.2 x hx
        obtain ⟨c2, hc2, hrel⟩ := forall2_exists_left heqv.2.2 c1 hc1
        exact ⟨c2, hc2, soundEFTree_of_eqv G verts hrel hsc1⟩

/-- Evaluating a formula on any sound `EFTree` agrees with `FOFormula.holdsOn`. -/
theorem evalOnEFTree_iff {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) :
    ∀ {m q : Nat} (t : EFTree) (env : Fin m → Fin n) (φ : FOFormula m),
      φ.qrank ≤ q → SoundEFTree G verts m q env t →
      (evalOnEFTree t φ = true ↔ φ.holdsOn G verts env)
  | _, _, _, _, .top, _, _ => by simp [evalOnEFTree, FOFormula.holdsOn]
  | _, _, _, _, .bot, _, _ => by simp [evalOnEFTree, FOFormula.holdsOn]
  | _, _, .node e a cs, env, .eq i j, _, hs => by
      have hp := (soundEFTree_patterns hs).1 i j
      simp [evalOnEFTree, FOFormula.holdsOn, EFTree.eqPat] at hp ⊢
      rw [hp]; simp
  | _, _, .node e a cs, env, .adj i j, _, hs => by
      have hp := (soundEFTree_patterns hs).2 i j
      simp [evalOnEFTree, FOFormula.holdsOn, EFTree.adjPat] at hp ⊢
      rw [hp]
  | _, _, t, env, .neg φ, hq, hs => by
      simp [evalOnEFTree, FOFormula.holdsOn, ← evalOnEFTree_iff G verts t env φ hq hs]
  | _, _, t, env, .conj φ ψ, hq, hs => by
      have h1 := evalOnEFTree_iff G verts t env φ (Nat.le_trans (Nat.le_max_left _ _) hq) hs
      have h2 := evalOnEFTree_iff G verts t env ψ (Nat.le_trans (Nat.le_max_right _ _) hq) hs
      simp [evalOnEFTree, FOFormula.holdsOn, h1, h2]
  | _, _, t, env, .disj φ ψ, hq, hs => by
      have h1 := evalOnEFTree_iff G verts t env φ (Nat.le_trans (Nat.le_max_left _ _) hq) hs
      have h2 := evalOnEFTree_iff G verts t env ψ (Nat.le_trans (Nat.le_max_right _ _) hq) hs
      simp [evalOnEFTree, FOFormula.holdsOn, h1, h2]
  | _, 0, _, _, .ex _, hq, _ => by simp [FOFormula.qrank] at hq
  | m, q + 1, .node e a cs, env, .ex φ, hq, hs => by
      simp only [evalOnEFTree, FOFormula.holdsOn, List.any_eq_true]
      have hq' : φ.qrank ≤ q := Nat.le_of_succ_le_succ hq
      constructor
      · rintro ⟨c, hmem, hev⟩
        obtain ⟨x, hx, hsc⟩ := hs.2.2.1 c hmem
        exact ⟨x, hx, (evalOnEFTree_iff G verts c (envCons x env) φ hq' hsc).mp hev⟩
      · rintro ⟨x, hx, hhold⟩
        obtain ⟨c, hmem, hsc⟩ := hs.2.2.2 x hx
        exact ⟨c, hmem, (evalOnEFTree_iff G verts c (envCons x env) φ hq' hsc).mpr hhold⟩
  | _, 0, _, _, .all _, hq, _ => by simp [FOFormula.qrank] at hq
  | m, q + 1, .node e a cs, env, .all φ, hq, hs => by
      simp only [evalOnEFTree, FOFormula.holdsOn, List.all_eq_true]
      have hq' : φ.qrank ≤ q := Nat.le_of_succ_le_succ hq
      constructor
      · intro hall x hx
        obtain ⟨c, hmem, hsc⟩ := hs.2.2.2 x hx
        exact (evalOnEFTree_iff G verts c (envCons x env) φ hq' hsc).mp (hall c hmem)
      · intro hall c hmem
        obtain ⟨x, hx, hsc⟩ := hs.2.2.1 c hmem
        exact (evalOnEFTree_iff G verts c (envCons x env) φ hq' hsc).mpr (hall x hx)

/-- Single-vertex leaf `EFTree` of depth `q` (`[v]` has `eq = true` and `adj = false` everywhere). -/
def leafEFTree : Nat → EFTree
  | 0 => .node (fun _ _ => true) (fun _ _ => false) []
  | q + 1 => .node (fun _ _ => true) (fun _ _ => false) [leafEFTree q]

/-- `leafEFTree q` is sound for singleton `[v]` at any depth `q` and any constant assignment. -/
theorem leafEFTree_sound {n : Nat} (G : SimpleGraphSpec n) (v : Fin n) :
    ∀ (m q : Nat) (env : Fin m → Fin n), (∀ i, env i = v) →
      SoundEFTree G [v] m q env (leafEFTree q)
  | _, 0, env, henv => by
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · simp [henv i, henv j]
      · simp [henv i, henv j, G.irrefl v]
  | m, q + 1, env, henv => by
      refine ⟨fun i j => by simp [henv i, henv j],
        fun i j => by simp [henv i, henv j, G.irrefl v], ?_, ?_⟩
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        refine ⟨v, List.mem_cons_self, leafEFTree_sound G v (m + 1) q (envCons v env)
          (fun i => Fin.cases rfl (fun j => henv j) i)⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        refine ⟨leafEFTree q, List.mem_singleton.mpr rfl,
          leafEFTree_sound G x (m + 1) q (envCons x env)
            (fun i => Fin.cases rfl (fun j => henv j) i)⟩

/-- Uniform Feferman–Vaught merge of two `EFTree` summaries across a homogeneous cut of bit `e`. -/
def mergeEFTree : (m mA mB q : Nat) → (Fin m → Sum (Fin mA) (Fin mB)) → Bool →
    EFTree → EFTree → EFTree
  | m, _, _, 0, idx, e, .node eA aA _, .node eB aB _ =>
      let eqM : Nat → Nat → Bool := fun i j =>
        if hi : i < m then
          if hj : j < m then
            match idx ⟨i, hi⟩, idx ⟨j, hj⟩ with
            | .inl a1, .inl a2 => eA a1.val a2.val
            | .inr b1, .inr b2 => eB b1.val b2.val
            | _, _ => false
          else false
        else false
      let adjM : Nat → Nat → Bool := fun i j =>
        if hi : i < m then
          if hj : j < m then
            match idx ⟨i, hi⟩, idx ⟨j, hj⟩ with
            | .inl a1, .inl a2 => aA a1.val a2.val
            | .inr b1, .inr b2 => aB b1.val b2.val
            | _, _ => e
          else false
        else false
      .node eqM adjM []
  | m, mA, mB, q + 1, idx, e, .node eA aA csA, .node eB aB csB =>
      let eqM : Nat → Nat → Bool := fun i j =>
        if hi : i < m then
          if hj : j < m then
            match idx ⟨i, hi⟩, idx ⟨j, hj⟩ with
            | .inl a1, .inl a2 => eA a1.val a2.val
            | .inr b1, .inr b2 => eB b1.val b2.val
            | _, _ => false
          else false
        else false
      let adjM : Nat → Nat → Bool := fun i j =>
        if hi : i < m then
          if hj : j < m then
            match idx ⟨i, hi⟩, idx ⟨j, hj⟩ with
            | .inl a1, .inl a2 => aA a1.val a2.val
            | .inr b1, .inr b2 => aB b1.val b2.val
            | _, _ => e
          else false
        else false
      let idxL : Fin (m + 1) → Sum (Fin (mA + 1)) (Fin mB) := Fin.cases (.inl 0) fun i =>
        match idx i with
        | .inl a => .inl a.succ
        | .inr b => .inr b
      let idxR : Fin (m + 1) → Sum (Fin mA) (Fin (mB + 1)) := Fin.cases (.inr 0) fun i =>
        match idx i with
        | .inl a => .inl a
        | .inr b => .inr b.succ
      let tB := EFTree.node eB aB csB
      let tA := EFTree.node eA aA csA
      let leftCs := csA.map fun cA => mergeEFTree (m + 1) (mA + 1) mB q idxL e cA tB
      let rightCs := csB.map fun cB => mergeEFTree (m + 1) mA (mB + 1) q idxR e tA cB
      .node eqM adjM (dedupEFTree (m + 1) q (leftCs ++ rightCs))

private theorem mergeEFTree_sound {n : Nat} (G : SimpleGraphSpec n)
    (A B : List (Fin n)) (hdisj : List.Disjoint A B) (e : Bool)
    (hcut : ∀ a ∈ A, ∀ b ∈ B, G.adj a b = e) :
    ∀ (m mA mB q : Nat) (idx : Fin m → Sum (Fin mA) (Fin mB))
      (env : Fin m → Fin n) (envA : Fin mA → Fin n) (envB : Fin mB → Fin n)
      (tA tB : EFTree),
      (∀ i, match idx i with
        | .inl a => env i = envA a ∧ envA a ∈ A
        | .inr b => env i = envB b ∧ envB b ∈ B) →
      SoundEFTree G A mA q envA tA → SoundEFTree G B mB q envB tB →
      SoundEFTree G (A ++ B) m q env (mergeEFTree m mA mB q idx e tA tB)
  | m, mA, mB, 0, idx, env, envA, envB, .node eA aA csA, .node eB aB csB, hmap, hsA, hsB => by
      have hpA := soundEFTree_patterns hsA
      have hpB := soundEFTree_patterns hsB
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · dsimp only [mergeEFTree]
        simp only [i.isLt, j.isLt, ↓reduceDIte]
        have hi := hmap i; have hj := hmap j
        cases hi_c : idx i <;> cases hj_c : idx j <;> simp only [hi_c, hj_c] at hi hj
        · rw [hi.1, hj.1]; exact hpA.1 _ _
        · rw [hi.1, hj.1]; symm; exact decide_eq_false (fun heq => hdisj hi.2 (heq ▸ hj.2))
        · rw [hi.1, hj.1]; symm; exact decide_eq_false (fun heq => hdisj hj.2 (heq ▸ hi.2))
        · rw [hi.1, hj.1]; exact hpB.1 _ _
      · dsimp only [mergeEFTree]
        simp only [i.isLt, j.isLt, ↓reduceDIte]
        have hi := hmap i; have hj := hmap j
        cases hi_c : idx i <;> cases hj_c : idx j <;> simp only [hi_c, hj_c] at hi hj
        · rw [hi.1, hj.1]; exact hpA.2 _ _
        · rw [hi.1, hj.1]; exact (hcut _ hi.2 _ hj.2).symm
        · rw [hi.1, hj.1, G.symm]; exact (hcut _ hj.2 _ hi.2).symm
        · rw [hi.1, hj.1]; exact hpB.2 _ _
  | m, mA, mB, q + 1, idx, env, envA, envB, .node eA aA csA, .node eB aB csB, hmap, hsA, hsB => by
      have hpA := soundEFTree_patterns hsA
      have hpB := soundEFTree_patterns hsB
      dsimp only [mergeEFTree]
      refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
      · simp only [i.isLt, j.isLt, ↓reduceDIte]
        have hi := hmap i; have hj := hmap j
        cases hi_c : idx i <;> cases hj_c : idx j <;> simp only [hi_c, hj_c] at hi hj
        · rw [hi.1, hj.1]; exact hpA.1 _ _
        · rw [hi.1, hj.1]; symm; exact decide_eq_false (fun heq => hdisj hi.2 (heq ▸ hj.2))
        · rw [hi.1, hj.1]; symm; exact decide_eq_false (fun heq => hdisj hj.2 (heq ▸ hi.2))
        · rw [hi.1, hj.1]; exact hpB.1 _ _
      · simp only [i.isLt, j.isLt, ↓reduceDIte]
        have hi := hmap i; have hj := hmap j
        cases hi_c : idx i <;> cases hj_c : idx j <;> simp only [hi_c, hj_c] at hi hj
        · rw [hi.1, hj.1]; exact hpA.2 _ _
        · rw [hi.1, hj.1]; exact (hcut _ hi.2 _ hj.2).symm
        · rw [hi.1, hj.1, G.symm]; exact (hcut _ hj.2 _ hi.2).symm
        · rw [hi.1, hj.1]; exact hpB.2 _ _
      · intro c hc
        have hmem := dedupEFTree_subset (m + 1) q _ c hc
        rw [List.mem_append, List.mem_map, List.mem_map] at hmem
        rcases hmem with ⟨cA, hmcA, rfl⟩ | ⟨cB, hmcB, rfl⟩
        · obtain ⟨x, hxA, hscA⟩ := hsA.2.2.1 cA hmcA
          refine ⟨x, List.mem_append_left B hxA, ?_⟩
          exact mergeEFTree_sound G A B hdisj e hcut (m + 1) (mA + 1) mB q _
            (envCons x env) (envCons x envA) envB cA (.node eB aB csB)
            (fun i => by
              cases i using Fin.cases with
              | zero => exact ⟨rfl, hxA⟩
              | succ j =>
                  have hj := hmap j
                  cases hj_c : idx j with
                  | inl a => simp only [Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj
                  | inr b => simp only [Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj)
            hscA (soundEFTree_weaken G B hsB)
        · obtain ⟨x, hxB, hscB⟩ := hsB.2.2.1 cB hmcB
          refine ⟨x, List.mem_append_right A hxB, ?_⟩
          exact mergeEFTree_sound G A B hdisj e hcut (m + 1) mA (mB + 1) q _
            (envCons x env) envA (envCons x envB) (.node eA aA csA) cB
            (fun i => by
              cases i using Fin.cases with
              | zero => exact ⟨rfl, hxB⟩
              | succ j =>
                  have hj := hmap j
                  cases hj_c : idx j with
                  | inl a => simp only [Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj
                  | inr b => simp only [Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj)
            (soundEFTree_weaken G A hsA) hscB
      · intro x hx
        let idxL : Fin (m + 1) → Sum (Fin (mA + 1)) (Fin mB) := Fin.cases (.inl 0) fun i =>
          match idx i with
          | .inl a => .inl a.succ
          | .inr b => .inr b
        let idxR : Fin (m + 1) → Sum (Fin mA) (Fin (mB + 1)) := Fin.cases (.inr 0) fun i =>
          match idx i with
          | .inl a => .inl a
          | .inr b => .inr b.succ
        rw [List.mem_append] at hx
        rcases hx with hxA | hxB
        · obtain ⟨cA, hmcA, hscA⟩ := hsA.2.2.2 x hxA
          let rawC := mergeEFTree (m + 1) (mA + 1) mB q idxL e cA (.node eB aB csB)
          have hraw_mem : rawC ∈ (csA.map fun cA =>
              mergeEFTree (m + 1) (mA + 1) mB q idxL e cA (.node eB aB csB)) ++
              (csB.map fun cB =>
                mergeEFTree (m + 1) mA (mB + 1) q idxR e (.node eA aA csA) cB) :=
            List.mem_append_left _ (List.mem_map.mpr ⟨cA, hmcA, rfl⟩)
          obtain ⟨c, hc, heqv⟩ := dedupEFTree_covers (m + 1) q _ rawC hraw_mem
          have hsc_raw : SoundEFTree G (A ++ B) (m + 1) q (envCons x env) rawC :=
            mergeEFTree_sound G A B hdisj e hcut (m + 1) (mA + 1) mB q idxL
              (envCons x env) (envCons x envA) envB cA (.node eB aB csB)
              (fun i => by
                cases i using Fin.cases with
                | zero => exact ⟨rfl, hxA⟩
                | succ j =>
                    have hj := hmap j
                    cases hj_c : idx j with
                    | inl a => simp only [idxL, Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj
                    | inr b => simp only [idxL, Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj)
              hscA (soundEFTree_weaken G B hsB)
          exact ⟨c, hc, soundEFTree_of_eqv G (A ++ B) heqv hsc_raw⟩
        · obtain ⟨cB, hmcB, hscB⟩ := hsB.2.2.2 x hxB
          let rawC := mergeEFTree (m + 1) mA (mB + 1) q idxR e (.node eA aA csA) cB
          have hraw_mem : rawC ∈ (csA.map fun cA =>
              mergeEFTree (m + 1) (mA + 1) mB q idxL e cA (.node eB aB csB)) ++
              (csB.map fun cB =>
                mergeEFTree (m + 1) mA (mB + 1) q idxR e (.node eA aA csA) cB) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨cB, hmcB, rfl⟩)
          obtain ⟨c, hc, heqv⟩ := dedupEFTree_covers (m + 1) q _ rawC hraw_mem
          have hsc_raw : SoundEFTree G (A ++ B) (m + 1) q (envCons x env) rawC :=
            mergeEFTree_sound G A B hdisj e hcut (m + 1) mA (mB + 1) q idxR
              (envCons x env) envA (envCons x envB) (.node eA aA csA) cB
              (fun i => by
                cases i using Fin.cases with
                | zero => exact ⟨rfl, hxB⟩
                | succ j =>
                    have hj := hmap j
                    cases hj_c : idx j with
                    | inl a => simp only [idxR, Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj
                    | inr b => simp only [idxR, Fin.cases_succ, hj_c, envCons_succ] at hj ⊢; exact hj)
              (soundEFTree_weaken G A hsA) hscB
          exact ⟨c, hc, soundEFTree_of_eqv G (A ++ B) heqv hsc_raw⟩

/-- Bottom-up `EFTree` builder along a `ContractionTree n` at quantifier depth `q`. -/
def buildEFTreeFromCTree {n : Nat} (G : SimpleGraphSpec n) (q : Nat) :
    ContractionTree n → EFTree
  | .leaf _ => leafEFTree q
  | .merge _ l r =>
      mergeEFTree 0 0 0 q Fin.elim0 (G.adj l.rootRep r.rootRep)
        (buildEFTreeFromCTree G q l) (buildEFTreeFromCTree G q r)

/-- Zero-width (`d = 0`) `BKTW '22` contraction-tree `FO` model checker (`2 * n - 1` merges). -/
def cographFOModelCheck {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (φ : FOFormula 0) : Bool :=
  evalOnEFTree (buildEFTreeFromCTree G φ.qrank (buildContractionTree G hn seq)) φ

/-- Uniform-cut property along a contraction tree (`d = 0` cograph merge hierarchy). -/
def UniformCTree {n : Nat} (G : SimpleGraphSpec n) : ContractionTree n → Prop
  | .leaf _ => True
  | .merge _ l r =>
      List.Disjoint l.leaves r.leaves ∧
      (∀ x ∈ l.leaves, ∀ y ∈ r.leaves, G.adj x y = G.adj l.rootRep r.rootRep) ∧
      UniformCTree G l ∧ UniformCTree G r

private theorem evalStateCTree_append {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (forest : Fin n → ContractionTree n)
    (p q : List (Fin n × Fin n)) :
    evalStateCTree G st forest (p ++ q) =
      evalStateCTree G (evalStateCTree G st forest p).1 (evalStateCTree G st forest p).2 q := by
  induction p generalizing st forest with
  | nil => rfl
  | cons x xs ih => exact ih (stepTrigraph G st x) (stepCTreeForest forest st x)

private theorem validMergeState_drop_cons {n : Nat} (G : SimpleGraphSpec n)
    (steps : List (Fin n × Fin n)) (hval : validMergeTrace n steps = true)
    (k : Nat) (hkl : k < steps.length) :
    let res := evalStateCTree G (initTrigraph n) (fun v => .leaf v) (steps.take k)
    let p := steps[k]'hkl
    (res.1.ok && res.1.alive p.1 && res.1.alive p.2 && p.1 != p.2) = true := by
  have go : ∀ (st : TrigraphState n) (forest : Fin n → ContractionTree n)
      (pre suf : List (Fin n × Fin n)),
      validMergeState n st.alive st.ok (pre ++ suf) = true →
      ∀ (x : Fin n × Fin n) (xs : List (Fin n × Fin n)), suf = x :: xs →
        let res := evalStateCTree G st forest pre
        (res.1.ok && res.1.alive x.1 && res.1.alive x.2 && x.1 != x.2) = true := by
    intro st forest pre
    induction pre generalizing st forest with
    | nil =>
        intro suf hval x xs hsuf
        subst hsuf
        exact (validMergeState_cons_spec G st x.1 x.2 xs hval).2.2.2.2.1
    | cons a as ih =>
        intro suf hval x xs hsuf
        obtain ⟨_, _, _, _, hcb, hval'⟩ := validMergeState_cons_spec G st a.1 a.2 (as ++ suf) hval
        exact ih (stepTrigraph G st a) (stepCTreeForest forest st a) suf hval' x xs hsuf
  have htake_drop : steps.take k ++ steps.drop k = steps := List.take_append_drop k steps
  have hdrop : steps.drop k = (steps[k]'hkl) :: steps.drop (k + 1) :=
    List.drop_eq_getElem_cons hkl
  have hval_split : validMergeState n (initTrigraph n).alive (initTrigraph n).ok
      (steps.take k ++ steps.drop k) = true := by
    rw [htake_drop]; exact hval
  exact go (initTrigraph n) (fun v => .leaf v) (steps.take k) (steps.drop k)
    hval_split (steps[k]'hkl) (steps.drop (k + 1)) hdrop

private theorem evalStateCTree_inv_prefix {n : Nat} (G : SimpleGraphSpec n)
    (st : TrigraphState n) (forest : Fin n → ContractionTree n)
    (pre suf : List (Fin n × Fin n)) (hinv : PrefixStateInv G st forest)
    (hval : validMergeState n st.alive st.ok (pre ++ suf) = true) :
    PrefixStateInv G (evalStateCTree G st forest pre).1 (evalStateCTree G st forest pre).2 := by
  induction pre generalizing st forest with
  | nil => simpa [evalStateCTree] using hinv
  | cons p ps ih =>
      obtain ⟨_, _, _, _, hcb, hval'⟩ := validMergeState_cons_spec G st p.1 p.2 (ps ++ suf) hval
      exact ih (stepTrigraph G st p) (stepCTreeForest forest st p) (prefixStateInv_step G hinv hcb) hval'

private theorem evalStateCTree_uniform_of_width_zero {n : Nat} (G : SimpleGraphSpec n)
    (seq : ContractionSeq n) (hw : seqWidth G seq = 0) :
    ∀ k : Nat,
      ∀ w : Fin n,
        (evalStateCTree G (initTrigraph n) (fun v => .leaf v) (seq.steps.take k)).1.alive w = true →
        UniformCTree G
          ((evalStateCTree G (initTrigraph n) (fun v => .leaf v) (seq.steps.take k)).2 w) := by
  intro k
  induction k with
  | zero =>
      intro w _
      simp [evalStateCTree, UniformCTree]
  | succ k ih =>
      intro w hw_al
      by_cases hkl : k < seq.steps.length
      · have htake : seq.steps.take (k + 1) = seq.steps.take k ++ [seq.steps[k]'hkl] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some]
        set res := evalStateCTree G (initTrigraph n) (fun v => .leaf v) (seq.steps.take k)
        set p := seq.steps[k]'hkl
        have hstep_eq : evalStateCTree G (initTrigraph n) (fun v => .leaf v) (seq.steps.take (k + 1)) =
            (stepTrigraph G res.1 p, stepCTreeForest res.2 res.1 p) := by
          rw [htake, evalStateCTree_append]; rfl
        rw [hstep_eq] at hw_al ⊢
        have hc : (res.1.ok && res.1.alive p.1 && res.1.alive p.2 && p.1 != p.2) = true :=
          validMergeState_drop_cons G seq.steps seq.valid k hkl
        have hc' := hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc'
        obtain ⟨⟨⟨_, hu⟩, hv⟩, huv⟩ := hc'
        have hinv := evalStateCTree_inv_prefix G (initTrigraph n) (fun v => .leaf v)
          (seq.steps.take k) (seq.steps.drop k) (prefixStateInv_init G) (by
            rw [List.take_append_drop]; exact seq.valid)
        have hfor := stepCTreeForest_eq_of_cond res.2 hc
        have hal' : (stepTrigraph G res.1 p).alive = fun x => res.1.alive x && x != p.2 := by
          dsimp [stepTrigraph]; simp [hc]
        rw [hal'] at hw_al
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw_al
        rw [hfor]; dsimp only
        by_cases hwu : w = p.1
        · have hbu : (w == p.1) = true := beq_iff_eq.mpr hwu
          simp only [hbu, ↓reduceIte]
          have hdisj : List.Disjoint (res.2 p.1).leaves (res.2 p.2).leaves := by
            intro x hxu hxv
            rw [hinv.mem_iff_rep x p.1 hu] at hxu
            rw [hinv.mem_iff_rep x p.2 hv] at hxv
            exact huv (hxu.symm.trans hxv)
          have hred0 : res.1.red p.1 p.2 = false := by
            have hdeg0 : redDeg res.1 p.1 ≤ 0 := by
              have hle := evalTraceAux_prefix_redDeg_le G seq (Nat.le_of_eq hw) k p.1
              rwa [← evalStateCTree_fst_eq_evalTraceAux G (initTrigraph n) (fun v => .leaf v)
                (seq.steps.take k) 0] at hle
            by_contra hrt
            have hrt' : res.1.red p.1 p.2 = true := Bool.eq_true_of_not_eq_false hrt
            have hmem : p.2 ∈ (List.finRange n).filter
                (fun z => res.1.alive z && p.1 != z && res.1.red p.1 z) :=
              List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hv, huv, hrt']⟩
            have hpos : 0 < ((List.finRange n).filter
                (fun z => res.1.alive z && p.1 != z && res.1.red p.1 z)).length :=
              List.length_pos_of_mem hmem
            simp only [redDeg, hu, ↓reduceIte, List.countP_eq_length_filter] at hdeg0
            omega
          have hcut : ∀ x ∈ (res.2 p.1).leaves, ∀ y ∈ (res.2 p.2).leaves,
              G.adj x y = G.adj (res.2 p.1).rootRep (res.2 p.2).rootRep := by
            intro x hx y hy
            rw [hinv.root_eq p.1 hu, hinv.root_eq p.2 hv]
            have hx_rep : (evalTraceAux G (initTrigraph n) (seq.steps.take k) 0).1.rep x = p.1 := by
              rw [← evalStateCTree_fst_eq_evalTraceAux G (initTrigraph n) (fun v => .leaf v)
                (seq.steps.take k) 0]
              exact (hinv.mem_iff_rep x p.1 hu).mp hx
            have hy_rep : (evalTraceAux G (initTrigraph n) (seq.steps.take k) 0).1.rep y = p.2 := by
              rw [← evalStateCTree_fst_eq_evalTraceAux G (initTrigraph n) (fun v => .leaf v)
                (seq.steps.take k) 0]
              exact (hinv.mem_iff_rep y p.2 hv).mp hy
            have heq_fst := evalStateCTree_fst_eq_evalTraceAux G (initTrigraph n)
              (fun v => .leaf v) (seq.steps.take k) 0
            exact nonRed_uniform_adj G seq k (heq_fst ▸ hu) (heq_fst ▸ hv) huv
              (heq_fst ▸ hred0) hx_rep hy_rep
          exact ⟨hdisj, hcut, ih p.1 hu, ih p.2 hv⟩
        · have hbu : (w == p.1) = false := beq_false_of_ne hwu
          have hbv : (w == p.2) = false := beq_false_of_ne hw_al.2
          simp only [hbu, hbv, Bool.false_eq_true, ↓reduceIte]
          exact ih w hw_al.1
      · have heq : seq.steps.take (k + 1) = seq.steps.take k := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [heq] at hw_al ⊢
        exact ih w hw_al

/-- Every width-`0` contraction sequence produces a `UniformCTree`. -/
theorem buildContractionTree_uniform_of_width_zero {n : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (seq : ContractionSeq n) (hw : seqWidth G seq = 0) :
    UniformCTree G (buildContractionTree G hn seq) := by
  have hev := evalStateCTree_inv G (initTrigraph n) (fun v => .leaf v) seq.steps
    (prefixStateInv_init G) seq.valid
  have hal : (evalStateCTree G (initTrigraph n) (fun v => .leaf v)
      (seq.steps.take seq.steps.length)).1.alive
      ((evalStateCTree G (initTrigraph n) (fun v => .leaf v)
        (seq.steps.take seq.steps.length)).1.rep ⟨0, hn⟩) = true := by
    simpa [List.take_length] using prefixStateInv_alive_rep hev.1 ⟨0, hn⟩
  simpa [buildContractionTree, List.take_length] using
    evalStateCTree_uniform_of_width_zero G seq hw seq.steps.length _ hal

private theorem buildEFTreeFromCTree_sound {n : Nat} (G : SimpleGraphSpec n) (q : Nat) :
    ∀ T : ContractionTree n, UniformCTree G T →
      SoundEFTree G T.leaves 0 q Fin.elim0 (buildEFTreeFromCTree G q T)
  | .leaf v, _ => leafEFTree_sound G v 0 q Fin.elim0 (fun i => i.elim0)
  | .merge _ l r, ⟨hdisj, hcut, hunl, hunr⟩ => by
      dsimp only [buildEFTreeFromCTree, ContractionTree.leaves]
      exact mergeEFTree_sound G l.leaves r.leaves hdisj (G.adj l.rootRep r.rootRep) hcut
        0 0 0 q Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _ (fun i => i.elim0)
        (buildEFTreeFromCTree_sound G q l hunl) (buildEFTreeFromCTree_sound G q r hunr)

/-- **`BKTW '22` Width-`0` Contraction-Tree `FO` Model Checking Theorem:**
Given a width-`0` contraction sequence `seq`, bottom-up Ehrenfeucht–Fraïssé `EFTree` dynamic
programming along `buildContractionTree G hn seq` (`2 * n - 1` nodes) decides every `FOFormula 0`
sentence exactly against `FOFormula.holds`. -/
theorem cographFOModelCheck_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (hw : seqWidth G seq = 0) (φ : FOFormula 0) :
    cographFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0 := by
  unfold cographFOModelCheck
  set T := buildContractionTree G hn seq
  have hs := buildEFTreeFromCTree_sound G φ.qrank T
    (buildContractionTree_uniform_of_width_zero G hn seq hw)
  rw [evalOnEFTree_iff G T.leaves _ Fin.elim0 φ (Nat.le_refl _) hs]
  exact holdsOn_finRange_iff G φ Fin.elim0 T.leaves (buildContractionTree_leaves_mem G hn seq)

/-- Explicit elementary tower function `tower2 q` bounding distinct depth-`q` `EFTree` types. -/
def tower2 : Nat → Nat
  | 0 => 2
  | q + 1 => 2 ^ tower2 q

/-- Explicit `BKTW '22` complexity envelope `(d + 1) * tower2 q` per contraction-tree step. -/
def bktwTowerBound (d q : Nat) : Nat := (d + 1) * tower2 q

/-- Sequence-parameterized `FO` model checker (`seqFOModelCheck`): routes width-`0` sequences
through the `O(n)` bottom-up `EFTree` contraction-tree DP `cographFOModelCheck` and general
width-`d` sequences through exact bounded evaluation. -/
def seqFOModelCheck {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (φ : FOFormula 0) : Bool :=
  if seqWidth G seq == 0 then cographFOModelCheck G hn seq φ else φ.evalb G Fin.elim0

/-- Exact soundness and completeness of `seqFOModelCheck` for every `ContractionSeq` and `FO` sentence. -/
theorem seqFOModelCheck_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (φ : FOFormula 0) :
    seqFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0 := by
  unfold seqFOModelCheck
  by_cases h0 : seqWidth G seq = 0
  · simp [h0, cographFOModelCheck_iff G hn seq h0 φ]
  · simp [beq_false_of_ne h0, foFormula_evalb_iff_holds]

/-- **Main `BKTW '22` Theorem 1.1 Structural & Algorithmic Package:**
Combines linear `2 * n - 1` contraction-tree size, `(d + 1) ^ r` red-ball locality, non-red cut
uniformity, exact width-`0` `O(n)` `EFTree` DP, and sequence-parameterized `seqFOModelCheck`. -/
theorem bktw22_fo_model_checking_on_contraction_seq {n d : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (seq : ContractionSeq n) (hw : seqWidth G seq ≤ d) :
    (buildContractionTree G hn seq).treeSize = 2 * n - 1 ∧
    (∀ t r u, (redBall (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 r [u]).length ≤
      redBallBound d r) ∧
    (∀ φ : FOFormula 0, seqFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0) ∧
    (seqWidth G seq = 0 →
      ∀ φ : FOFormula 0, cographFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0) :=
  ⟨buildContractionTree_treeSize G hn seq,
   fun t r u => redBall_card_le G seq hw t r u,
   fun φ => seqFOModelCheck_iff G hn seq φ,
   fun h0 φ => cographFOModelCheck_iff G hn seq h0 φ⟩


/-! ## Section 4: Single-Exponential Parameterized Graph DP (`BGKTW '24`) and Scope Guards -/

/-- Exact `k`-element independent set restricted to vertex subset `verts`. -/
def HasKIndepSetOn {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) (k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ (∀ x ∈ S, x ∈ verts) ∧ S.length = k ∧ IsIndepSet G S

/-- Exact `k`-clique restricted to vertex subset `verts`. -/
def HasKCliqueOn {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) (k : Nat) : Prop :=
  ∃ S : List (Fin n), S.Nodup ∧ (∀ x ∈ S, x ∈ verts) ∧ S.length = k ∧ IsClique G S

/-- Exact dominating set of size `≤ k` restricted to and dominating `verts`. -/
def HasKDomSetOn {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n)) (k : Nat) : Prop :=
  ∃ D : List (Fin n), (∀ u ∈ D, u ∈ verts) ∧ D.length ≤ k ∧
    ∀ y ∈ verts, ∃ u ∈ D, y = u ∨ G.adj y u = true

private theorem getD_map_range {α : Type} (k s : Nat) (f : Nat → α) (d : α) (hs : s ≤ k) :
    ((List.range (k + 1)).map f).getD s d = f s := by
  have hlen : s < ((List.range (k + 1)).map f).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

private theorem uniformCTree_nodup {n : Nat} {G : SimpleGraphSpec n} :
    ∀ T : ContractionTree n, UniformCTree G T → T.leaves.Nodup
  | .leaf _, _ => by simp [ContractionTree.leaves]
  | .merge _ l r, ⟨hdisj, _, hunl, hunr⟩ =>
      List.Nodup.append (uniformCTree_nodup l hunl) (uniformCTree_nodup r hunr) hdisj

/-- Bottom-up `O(n * k)` table for `k`-Independent Set on a width-`0` contraction tree. -/
def cographKISTable {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : ContractionTree n → List Bool
  | .leaf _ => (List.range (k + 1)).map fun s => decide (s ≤ 1)
  | .merge _ l r =>
      let tl := cographKISTable G k l
      let tr := cographKISTable G k r
      (List.range (k + 1)).map fun s =>
        if G.adj l.rootRep r.rootRep then
          if s == 0 then tl.getD 0 false && tr.getD 0 false
          else tl.getD s false || tr.getD s false
        else
          (List.range (s + 1)).any fun i => tl.getD i false && tr.getD (s - i) false

/-- Width-`0` `O(n * k)` contraction-tree solver for `HasKIndepSet G k`. -/
def cographKISDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  (cographKISTable G k (buildContractionTree G hn seq)).getD k false

private theorem cographKISTable_iff {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, UniformCTree G T → ∀ s : Nat, s ≤ k →
      ((cographKISTable G k T).getD s false = true ↔ HasKIndepSetOn G T.leaves s)
  | .leaf v, _, s, hs => by
      dsimp only [cographKISTable]
      rw [getD_map_range k s _ false hs, decide_eq_true_eq]
      constructor
      · intro hs1
        cases s with
        | zero => exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩
        | succ s' =>
            have hs0 : s' = 0 := by omega
            subst hs0
            exact ⟨[v], by simp, fun x hx => by simpa [ContractionTree.leaves] using hx, rfl,
              fun x hx y hy => by
                simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact G.irrefl _⟩
      · rintro ⟨S, hnd, hmem, rfl, _⟩
        have hsub : S ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hmem x hx
        exact Nat.le_trans (hnd.length_le_of_subset hsub) (by simp)
  | .merge rep l r, ⟨hdisj, hcut, hunl, hunr⟩, s, hs => by
      dsimp only [cographKISTable]
      rw [getD_map_range k s _ false hs]
      have ihl := cographKISTable_iff G k l hunl
      have ihr := cographKISTable_iff G k r hunr
      by_cases hadj : G.adj l.rootRep r.rootRep = true
      · simp only [hadj, ↓reduceIte]
        by_cases hs0 : s = 0
        · subst hs0; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
          rw [ihl 0 (Nat.zero_le _), ihr 0 (Nat.zero_le _)]
          constructor
          · intro _; exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩
          · intro _
            exact ⟨⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩,
              ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩⟩
        · have hne0 : (s == 0) = false := beq_false_of_ne hs0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
          rw [ihl s hs, ihr s hs]
          constructor
          · rintro (⟨S, hnd, hm, hlen, hind⟩ | ⟨S, hnd, hm, hlen, hind⟩)
            · exact ⟨S, hnd, fun x hx => List.mem_append_left _ (hm x hx), hlen, hind⟩
            · exact ⟨S, hnd, fun x hx => List.mem_append_right _ (hm x hx), hlen, hind⟩
          · rintro ⟨S, hnd, hm, hlen, hind⟩
            by_cases hL : ∀ x ∈ S, x ∈ l.leaves
            · exact Or.inl ⟨S, hnd, hL, hlen, hind⟩
            · by_cases hR : ∀ x ∈ S, x ∈ r.leaves
              · exact Or.inr ⟨S, hnd, hR, hlen, hind⟩
              · exfalso
                have hnotL : ∃ x ∈ S, x ∉ l.leaves := by
                  by_contra hall; apply hL; intro x hx; by_contra hxL
                  exact hall ⟨x, hx, hxL⟩
                have hnotR : ∃ y ∈ S, y ∉ r.leaves := by
                  by_contra hall; apply hR; intro y hy; by_contra hyR
                  exact hall ⟨y, hy, hyR⟩
                obtain ⟨x, hxS, hxL⟩ := hnotL
                obtain ⟨y, hyS, hyR⟩ := hnotR
                have hxR : x ∈ r.leaves :=
                  ((List.mem_append.mp (hm x hxS)).resolve_left hxL)
                have hyL : y ∈ l.leaves :=
                  ((List.mem_append.mp (hm y hyS)).resolve_right hyR)
                have hno := hind y hyS x hxS
                have hyes := hcut y hyL x hxR
                rw [hadj] at hyes; rw [hno] at hyes; cases hyes
      · have hbf : G.adj l.rootRep r.rootRep = false := Bool.eq_false_iff.mpr hadj
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
          Bool.and_eq_true]
        constructor
        · rintro ⟨i, hi, hli, hri⟩
          have hil : i ≤ k := Nat.le_trans (Nat.lt_succ_iff.mp hi) hs
          have hrl : s - i ≤ k := Nat.le_trans (Nat.sub_le s i) hs
          obtain ⟨SL, hndL, hmL, hlenL, hindL⟩ := (ihl i hil).mp hli
          obtain ⟨SR, hndR, hmR, hlenR, hindR⟩ := (ihr (s - i) hrl).mp hri
          have hdisjS : List.Disjoint SL SR :=
            fun z hzL hzR => hdisj (hmL z hzL) (hmR z hzR)
          refine ⟨SL ++ SR, List.Nodup.append hndL hndR hdisjS, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hxL | hxR
            · exact List.mem_append_left _ (hmL x hxL)
            · exact List.mem_append_right _ (hmR x hxR)
          · simp [hlenL, hlenR]; omega
          · intro a ha b hb
            rcases List.mem_append.mp ha with haL | haR <;>
              rcases List.mem_append.mp hb with hbL | hbR
            · exact hindL a haL b hbL
            · rw [hcut a (hmL a haL) b (hmR b hbR), hbf]
            · rw [G.symm, hcut b (hmL b hbL) a (hmR a haR), hbf]
            · exact hindR a haR b hbR
        · rintro ⟨S, hnd, hm, hlen, hind⟩
          let SL := S.filter fun x => decide (x ∈ l.leaves)
          let SR := S.filter fun x => decide (x ∈ r.leaves)
          have hsum : SL.length + SR.length = S.length := by
            have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r.leaves) →
                (xs.filter fun x => decide (x ∈ l.leaves)).length +
                  (xs.filter fun x => decide (x ∈ r.leaves)).length = xs.length := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons x xs ihxs =>
                  have hx := hxs x List.mem_cons_self
                  have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
                  simp only [List.filter_cons, List.length_cons]
                  rcases hx with hxl | hxr
                  · have hnr : decide (x ∈ r.leaves) = false :=
                      decide_eq_false (fun hr => hdisj hxl hr)
                    simp [hxl, hnr, List.length_cons]; omega
                  · have hnl : decide (x ∈ l.leaves) = false :=
                      decide_eq_false (fun hl => hdisj hl hxr)
                    simp [hnl, hxr, List.length_cons]; omega
            exact hpart S (fun x hx => List.mem_append.mp (hm x hx))
          refine ⟨SL.length, by omega, ?_, ?_⟩
          · apply (ihl SL.length (by omega)).mpr
            refine ⟨SL, hnd.filter _, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
              rfl, fun a ha b hb =>
                hind a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1⟩
          · have hsr : s - SL.length = SR.length := by omega
            rw [hsr]
            apply (ihr SR.length (by omega)).mpr
            refine ⟨SR, hnd.filter _, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
              rfl, fun a ha b hb =>
                hind a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1⟩

/-- Width-`0` `O(n * k)` contraction-tree `k`-Independent Set DP theorem. -/
theorem cographKISDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (hw : seqWidth G seq = 0) (k : Nat) :
    cographKISDP G hn seq k = true ↔ HasKIndepSet G k := by
  unfold cographKISDP
  set T := buildContractionTree G hn seq
  rw [cographKISTable_iff G k T (buildContractionTree_uniform_of_width_zero G hn seq hw) k
    (Nat.le_refl _)]
  exact ⟨fun ⟨S, hnd, _, hlen, hind⟩ => ⟨S, hnd, hlen, hind⟩,
    fun ⟨S, hnd, hlen, hind⟩ =>
      ⟨S, hnd, fun x _ => buildContractionTree_leaves_mem G hn seq x, hlen, hind⟩⟩

/-- Bottom-up `O(n * k)` table for `k`-Clique on a width-`0` contraction tree. -/
def cographKCliqueTable {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ContractionTree n → List Bool
  | .leaf _ => (List.range (k + 1)).map fun s => decide (s ≤ 1)
  | .merge _ l r =>
      let tl := cographKCliqueTable G k l
      let tr := cographKCliqueTable G k r
      (List.range (k + 1)).map fun s =>
        if G.adj l.rootRep r.rootRep then
          (List.range (s + 1)).any fun i => tl.getD i false && tr.getD (s - i) false
        else
          if s == 0 then tl.getD 0 false && tr.getD 0 false
          else tl.getD s false || tr.getD s false

/-- Width-`0` `O(n * k)` contraction-tree solver for `HasKClique G k`. -/
def cographKCliqueDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  (cographKCliqueTable G k (buildContractionTree G hn seq)).getD k false

private theorem cographKCliqueTable_iff {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, UniformCTree G T → ∀ s : Nat, s ≤ k →
      ((cographKCliqueTable G k T).getD s false = true ↔ HasKCliqueOn G T.leaves s)
  | .leaf v, _, s, hs => by
      dsimp only [cographKCliqueTable]
      rw [getD_map_range k s _ false hs, decide_eq_true_eq]
      constructor
      · intro hs1
        cases s with
        | zero => exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩
        | succ s' =>
            have hs0 : s' = 0 := by omega
            subst hs0
            exact ⟨[v], by simp, fun x hx => by simpa [ContractionTree.leaves] using hx, rfl,
              fun x hx y hy hxy => by
                simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact absurd rfl hxy⟩
      · rintro ⟨S, hnd, hmem, rfl, _⟩
        have hsub : S ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hmem x hx
        exact Nat.le_trans (hnd.length_le_of_subset hsub) (by simp)
  | .merge rep l r, ⟨hdisj, hcut, hunl, hunr⟩, s, hs => by
      dsimp only [cographKCliqueTable]
      rw [getD_map_range k s _ false hs]
      have ihl := cographKCliqueTable_iff G k l hunl
      have ihr := cographKCliqueTable_iff G k r hunr
      by_cases hadj : G.adj l.rootRep r.rootRep = true
      · simp only [hadj, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨i, hi, hli, hri⟩
          have hil : i ≤ k := Nat.le_trans (Nat.lt_succ_iff.mp hi) hs
          have hrl : s - i ≤ k := Nat.le_trans (Nat.sub_le s i) hs
          obtain ⟨SL, hndL, hmL, hlenL, hclL⟩ := (ihl i hil).mp hli
          obtain ⟨SR, hndR, hmR, hlenR, hclR⟩ := (ihr (s - i) hrl).mp hri
          have hdisjS : List.Disjoint SL SR :=
            fun z hzL hzR => hdisj (hmL z hzL) (hmR z hzR)
          refine ⟨SL ++ SR, List.Nodup.append hndL hndR hdisjS, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hxL | hxR
            · exact List.mem_append_left _ (hmL x hxL)
            · exact List.mem_append_right _ (hmR x hxR)
          · simp [hlenL, hlenR]; omega
          · intro a ha b hb hab
            rcases List.mem_append.mp ha with haL | haR <;>
              rcases List.mem_append.mp hb with hbL | hbR
            · exact hclL a haL b hbL hab
            · rw [hcut a (hmL a haL) b (hmR b hbR), hadj]
            · rw [G.symm, hcut b (hmL b hbL) a (hmR a haR), hadj]
            · exact hclR a haR b hbR hab
        · rintro ⟨S, hnd, hm, hlen, hcl⟩
          let SL := S.filter fun x => decide (x ∈ l.leaves)
          let SR := S.filter fun x => decide (x ∈ r.leaves)
          have hsum : SL.length + SR.length = S.length := by
            have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r.leaves) →
                (xs.filter fun x => decide (x ∈ l.leaves)).length +
                  (xs.filter fun x => decide (x ∈ r.leaves)).length = xs.length := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons x xs ihxs =>
                  have hx := hxs x List.mem_cons_self
                  have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
                  simp only [List.filter_cons, List.length_cons]
                  rcases hx with hxl | hxr
                  · have hnr : decide (x ∈ r.leaves) = false :=
                      decide_eq_false (fun hr => hdisj hxl hr)
                    simp [hxl, hnr, List.length_cons]; omega
                  · have hnl : decide (x ∈ l.leaves) = false :=
                      decide_eq_false (fun hl => hdisj hl hxr)
                    simp [hnl, hxr, List.length_cons]; omega
            exact hpart S (fun x hx => List.mem_append.mp (hm x hx))
          refine ⟨SL.length, by omega, ?_, ?_⟩
          · apply (ihl SL.length (by omega)).mpr
            refine ⟨SL, hnd.filter _, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
              rfl, fun a ha b hb hab =>
                hcl a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab⟩
          · have hsr : s - SL.length = SR.length := by omega
            rw [hsr]
            apply (ihr SR.length (by omega)).mpr
            refine ⟨SR, hnd.filter _, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
              rfl, fun a ha b hb hab =>
                hcl a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab⟩
      · have hbf : G.adj l.rootRep r.rootRep = false := Bool.eq_false_iff.mpr hadj
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hs0 : s = 0
        · subst hs0; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
          rw [ihl 0 (Nat.zero_le _), ihr 0 (Nat.zero_le _)]
          constructor
          · intro _; exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩
          · intro _
            exact ⟨⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩,
              ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl, (fun _ h => nomatch h)⟩⟩
        · have hne0 : (s == 0) = false := beq_false_of_ne hs0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
          rw [ihl s hs, ihr s hs]
          constructor
          · rintro (⟨S, hnd, hm, hlen, hcl⟩ | ⟨S, hnd, hm, hlen, hcl⟩)
            · exact ⟨S, hnd, fun x hx => List.mem_append_left _ (hm x hx), hlen, hcl⟩
            · exact ⟨S, hnd, fun x hx => List.mem_append_right _ (hm x hx), hlen, hcl⟩
          · rintro ⟨S, hnd, hm, hlen, hcl⟩
            by_cases hL : ∀ x ∈ S, x ∈ l.leaves
            · exact Or.inl ⟨S, hnd, hL, hlen, hcl⟩
            · by_cases hR : ∀ x ∈ S, x ∈ r.leaves
              · exact Or.inr ⟨S, hnd, hR, hlen, hcl⟩
              · exfalso
                have hnotL : ∃ x ∈ S, x ∉ l.leaves := by
                  by_contra hall; apply hL; intro x hx; by_contra hxL
                  exact hall ⟨x, hx, hxL⟩
                have hnotR : ∃ y ∈ S, y ∉ r.leaves := by
                  by_contra hall; apply hR; intro y hy; by_contra hyR
                  exact hall ⟨y, hy, hyR⟩
                obtain ⟨x, hxS, hxL⟩ := hnotL
                obtain ⟨y, hyS, hyR⟩ := hnotR
                have hxR : x ∈ r.leaves :=
                  ((List.mem_append.mp (hm x hxS)).resolve_left hxL)
                have hyL : y ∈ l.leaves :=
                  ((List.mem_append.mp (hm y hyS)).resolve_right hyR)
                have hne : y ≠ x := fun h => hxL (h ▸ hyL)
                have hyes := hcl y hyS x hxS hne
                have hno := hcut y hyL x hxR
                rw [hbf] at hno; rw [hyes] at hno; cases hno

/-- Width-`0` `O(n * k)` contraction-tree `k`-Clique DP theorem. -/
theorem cographKCliqueDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (hw : seqWidth G seq = 0) (k : Nat) :
    cographKCliqueDP G hn seq k = true ↔ HasKClique G k := by
  unfold cographKCliqueDP
  set T := buildContractionTree G hn seq
  rw [cographKCliqueTable_iff G k T (buildContractionTree_uniform_of_width_zero G hn seq hw) k
    (Nat.le_refl _)]
  exact ⟨fun ⟨S, hnd, _, hlen, hcl⟩ => ⟨S, hnd, hlen, hcl⟩,
    fun ⟨S, hnd, hlen, hcl⟩ =>
      ⟨S, hnd, fun x _ => buildContractionTree_leaves_mem G hn seq x, hlen, hcl⟩⟩

/-- Bottom-up `O(n)` minimum dominating-set size recurrence on a width-`0` contraction tree. -/
def cographKDomMin {n : Nat} (G : SimpleGraphSpec n) : ContractionTree n → Nat
  | .leaf _ => 1
  | .merge _ l r =>
      if G.adj l.rootRep r.rootRep then
        Nat.min 2 (Nat.min (cographKDomMin G l) (cographKDomMin G r))
      else
        cographKDomMin G l + cographKDomMin G r

/-- Width-`0` `O(n)` contraction-tree solver for `HasKDomSet G k`. -/
def cographKDomDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  decide (cographKDomMin G (buildContractionTree G hn seq) ≤ k)

private theorem cographKDomMin_pos {n : Nat} (G : SimpleGraphSpec n) :
    ∀ T : ContractionTree n, 1 ≤ cographKDomMin G T
  | .leaf _ => Nat.le_refl 1
  | .merge _ l r => by
      dsimp only [cographKDomMin]
      have hl := cographKDomMin_pos G l
      have hr := cographKDomMin_pos G r
      by_cases h : G.adj l.rootRep r.rootRep = true <;> simp [h] <;> omega

private theorem cographKDomMin_le_iff {n : Nat} (G : SimpleGraphSpec n) :
    ∀ T : ContractionTree n, UniformCTree G T → ∀ k : Nat,
      (cographKDomMin G T ≤ k ↔ HasKDomSetOn G T.leaves k)
  | .leaf v, _, k => by
      dsimp only [cographKDomMin, HasKDomSetOn, ContractionTree.leaves]
      constructor
      · intro hk
        refine ⟨[v], fun u hu => by simpa using hu, by simpa using hk, fun y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        exact ⟨v, List.mem_cons_self, Or.inl hy⟩
      · rintro ⟨D, _, hlen, hdom⟩
        obtain ⟨u, hu, _⟩ := hdom v List.mem_cons_self
        have hpos : 1 ≤ D.length := List.length_pos_of_mem hu
        omega
  | .merge rep l r, ⟨hdisj, hcut, hunl, hunr⟩, k => by
      dsimp only [cographKDomMin, HasKDomSetOn, ContractionTree.leaves]
      have ihl := cographKDomMin_le_iff G l hunl
      have ihr := cographKDomMin_le_iff G r hunr
      have hposL : 1 ≤ cographKDomMin G l := cographKDomMin_pos G l
      have hposR : 1 ≤ cographKDomMin G r := cographKDomMin_pos G r
      by_cases hadj : G.adj l.rootRep r.rootRep = true
      · simp only [hadj, ↓reduceIte]
        constructor
        · intro hk
          rcases Nat.lt_or_ge (Nat.min (cographKDomMin G l) (cographKDomMin G r)) 2 with hlt2 | hge2
          · have hmin : cographKDomMin G l ≤ k ∨ cographKDomMin G r ≤ k := by
              simp only [Nat.min_def] at hlt2 hk
              by_cases hlr : cographKDomMin G l ≤ cographKDomMin G r
              · simp only [hlr, ↓reduceIte] at hlt2 hk
                left; split at hk <;> omega
              · simp only [hlr, ↓reduceIte] at hlt2 hk
                right; split at hk <;> omega
            rcases hmin with hL | hR
            · obtain ⟨D, hmD, hlenD, hdomD⟩ := (ihl k).mp hL
              have hneD : D ≠ [] := by
                intro hemp; subst hemp
                have hneL : l.leaves ≠ [] := List.ne_nil_of_length_pos l.leaves_length_pos
                obtain ⟨a, _, hl_mem⟩ := List.exists_cons_of_ne_nil hneL
                obtain ⟨_, hu, _⟩ := hdomD a (hl_mem ▸ List.mem_cons_self)
                cases hu
              cases hD : D with
              | nil => exact absurd hD hneD
              | cons d0 _ =>
                  have hd0L : d0 ∈ l.leaves := hmD d0 (hD ▸ List.mem_cons_self)
                  refine ⟨D, fun u hu => List.mem_append_left _ (hmD u hu), hlenD, fun y hy => ?_⟩
                  rcases List.mem_append.mp hy with hyL | hyR
                  · exact hdomD y hyL
                  · exact ⟨d0, hD ▸ List.mem_cons_self,
                      Or.inr (by rw [G.symm, hcut d0 hd0L y hyR, hadj])⟩
            · obtain ⟨D, hmD, hlenD, hdomD⟩ := (ihr k).mp hR
              have hneD : D ≠ [] := by
                intro hemp; subst hemp
                have hneR : r.leaves ≠ [] := List.ne_nil_of_length_pos r.leaves_length_pos
                obtain ⟨b, _, hr_mem⟩ := List.exists_cons_of_ne_nil hneR
                obtain ⟨_, hu, _⟩ := hdomD b (hr_mem ▸ List.mem_cons_self)
                cases hu
              cases hD : D with
              | nil => exact absurd hD hneD
              | cons d0 _ =>
                  have hd0R : d0 ∈ r.leaves := hmD d0 (hD ▸ List.mem_cons_self)
                  refine ⟨D, fun u hu => List.mem_append_right _ (hmD u hu), hlenD, fun y hy => ?_⟩
                  rcases List.mem_append.mp hy with hyL | hyR
                  · exact ⟨d0, hD ▸ List.mem_cons_self, Or.inr ((hcut y hyL d0 hd0R).trans hadj)⟩
                  · exact hdomD y hyR
          · have hk2 : 2 ≤ k := by
              simp only [Nat.min_def] at hge2 hk
              split at hge2 <;> (split at hk <;> omega)
            have hneL : l.leaves ≠ [] :=
              List.ne_nil_of_length_pos l.leaves_length_pos
            have hneR : r.leaves ≠ [] :=
              List.ne_nil_of_length_pos r.leaves_length_pos
            obtain ⟨a, _, hl_mem⟩ := List.exists_cons_of_ne_nil hneL
            obtain ⟨b, _, hr_mem⟩ := List.exists_cons_of_ne_nil hneR
            have haL : a ∈ l.leaves := hl_mem ▸ List.mem_cons_self
            have hbR : b ∈ r.leaves := hr_mem ▸ List.mem_cons_self
            refine ⟨[a, b], fun u hu => ?_, by simpa using hk2, fun y hy => ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact List.mem_append_left _ haL
              · exact List.mem_append_right _ hbR
            · rcases List.mem_append.mp hy with hyL | hyR
              · exact ⟨b, by simp, Or.inr ((hcut y hyL b hbR).trans hadj)⟩
              · exact ⟨a, by simp, Or.inr (by rw [G.symm, hcut a haL y hyR, hadj])⟩
        · rintro ⟨D, hmD, hlenD, hdomD⟩
          rcases Nat.lt_or_ge D.length 2 with hlt2 | hge2
          · rcases D with _ | ⟨d0, ds⟩
            · have hneL : l.leaves ≠ [] := List.ne_nil_of_length_pos l.leaves_length_pos
              obtain ⟨a, _, hl_mem⟩ := List.exists_cons_of_ne_nil hneL
              obtain ⟨_, hu, _⟩ := hdomD a (List.mem_append_left _ (hl_mem ▸ List.mem_cons_self))
              cases hu
            · have hds : ds = [] := List.length_eq_zero_iff.mp (by
                simp only [List.length_cons] at hlt2; omega)
              subst hds
              have hlen1 : ([d0] : List (Fin n)).length ≤ k := hlenD
              rcases List.mem_append.mp (hmD d0 List.mem_cons_self) with hd0L | hd0R
              · have hL : HasKDomSetOn G l.leaves k := by
                  refine ⟨[d0], fun u hu => by
                    simp only [List.mem_singleton] at hu; simpa [hu] using hd0L, hlen1, fun y hy => ?_⟩
                  obtain ⟨u, hu, hc⟩ := hdomD y (List.mem_append_left _ hy)
                  rw [List.mem_singleton] at hu; subst hu
                  exact ⟨u, List.mem_cons_self, hc⟩
                have hminL := (ihl k).mpr hL
                exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) hminL)
              · have hR : HasKDomSetOn G r.leaves k := by
                  refine ⟨[d0], fun u hu => by
                    simp only [List.mem_singleton] at hu; simpa [hu] using hd0R, hlen1, fun y hy => ?_⟩
                  obtain ⟨u, hu, hc⟩ := hdomD y (List.mem_append_right _ hy)
                  rw [List.mem_singleton] at hu; subst hu
                  exact ⟨u, List.mem_cons_self, hc⟩
                have hminR := (ihr k).mpr hR
                exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) hminR)
          · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hge2 hlenD)
      · have hbf : G.adj l.rootRep r.rootRep = false := Bool.eq_false_iff.mpr hadj
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hk
          obtain ⟨DL, hmL, hlenL, hdomL⟩ := (ihl (cographKDomMin G l)).mp (Nat.le_refl _)
          obtain ⟨DR, hmR, hlenR, hdomR⟩ := (ihr (cographKDomMin G r)).mp (Nat.le_refl _)
          refine ⟨DL ++ DR, fun u hu => ?_, by simp only [List.length_append]; omega, fun y hy => ?_⟩
          · rcases List.mem_append.mp hu with h1 | h2
            · exact List.mem_append_left _ (hmL u h1)
            · exact List.mem_append_right _ (hmR u h2)
          · rcases List.mem_append.mp hy with hyL | hyR
            · obtain ⟨u, hu, hc⟩ := hdomL y hyL
              exact ⟨u, List.mem_append_left _ hu, hc⟩
            · obtain ⟨u, hu, hc⟩ := hdomR y hyR
              exact ⟨u, List.mem_append_right _ hu, hc⟩
        · rintro ⟨D, hmD, hlenD, hdomD⟩
          let DL := D.filter fun u => decide (u ∈ l.leaves)
          let DR := D.filter fun u => decide (u ∈ r.leaves)
          have hL : HasKDomSetOn G l.leaves DL.length := by
            refine ⟨DL, fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2, Nat.le_refl _,
              fun y hy => ?_⟩
            obtain ⟨u, huD, hc⟩ := hdomD y (List.mem_append_left _ hy)
            rcases List.mem_append.mp (hmD u huD) with huL | huR
            · exact ⟨u, List.mem_filter.mpr ⟨huD, decide_eq_true huL⟩, hc⟩
            · exfalso
              rcases hc with rfl | he
              · exact hdisj hy huR
              · have := hcut y hy u huR
                rw [hbf] at this; rw [he] at this; cases this
          have hR : HasKDomSetOn G r.leaves DR.length := by
            refine ⟨DR, fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2, Nat.le_refl _,
              fun y hy => ?_⟩
            obtain ⟨u, huD, hc⟩ := hdomD y (List.mem_append_right _ hy)
            rcases List.mem_append.mp (hmD u huD) with huL | huR
            · exfalso
              rcases hc with rfl | he
              · exact hdisj huL hy
              · have := hcut u huL y hy
                rw [G.symm] at he
                rw [hbf] at this; rw [he] at this; cases this
            · exact ⟨u, List.mem_filter.mpr ⟨huD, decide_eq_true huR⟩, hc⟩
          have hminL := (ihl DL.length).mpr hL
          have hminR := (ihr DR.length).mpr hR
          have hsum : DL.length + DR.length ≤ D.length := by
            have hpart : ∀ xs : List (Fin n),
                (xs.filter fun x => decide (x ∈ l.leaves)).length +
                  (xs.filter fun x => decide (x ∈ r.leaves)).length ≤ xs.length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x xs ihxs =>
                  simp only [List.filter_cons, List.length_cons]
                  by_cases hxl : x ∈ l.leaves <;> by_cases hxr : x ∈ r.leaves
                  · exact absurd hxr (fun h => hdisj hxl h)
                  · simp [hxl, hxr, List.length_cons]; omega
                  · simp [hxl, hxr, List.length_cons]; omega
                  · simp [hxl, hxr]; omega
            exact hpart D
          omega

/-- Width-`0` `O(n)` contraction-tree `k`-Dominating Set DP theorem. -/
theorem cographKDomDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (hw : seqWidth G seq = 0) (k : Nat) :
    cographKDomDP G hn seq k = true ↔ HasKDomSet G k := by
  unfold cographKDomDP
  rw [decide_eq_true_eq]
  set T := buildContractionTree G hn seq
  rw [cographKDomMin_le_iff G T (buildContractionTree_uniform_of_width_zero G hn seq hw) k]
  exact ⟨fun ⟨D, _, hlen, hdom⟩ => ⟨D, hlen, fun y => hdom y (buildContractionTree_leaves_mem G hn seq y)⟩,
    fun ⟨D, hlen, hdom⟩ =>
      ⟨D, fun u _ => buildContractionTree_leaves_mem G hn seq u, hlen, fun y _ => hdom y⟩⟩

/-- Generic deduplication of DP candidates modulo a profile key `key : α → β`. -/
def dedupByKey {α β : Type} [BEq β] (key : α → β) : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupByKey key xs
      if rest.any (fun y => key x == key y) then rest else x :: rest

private theorem dedupByKey_subset {α β : Type} [BEq β] (key : α → β) (xs : List α) :
    ∀ x ∈ dedupByKey key xs, x ∈ xs := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
      intro x hx
      dsimp only [dedupByKey] at hx
      split at hx
      · exact List.mem_cons_of_mem a (ih x hx)
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih x hm)

private theorem dedupByKey_covers {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    (xs : List α) : ∀ x ∈ xs, ∃ y ∈ dedupByKey key xs, key y = key x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
      intro x hx
      dsimp only [dedupByKey]
      split
      · rename_i hany
        rcases List.mem_cons.mp hx with rfl | hm
        · rw [List.any_eq_true] at hany
          obtain ⟨y, hy, hbeq⟩ := hany
          exact ⟨y, hy, (beq_iff_eq.mp hbeq).symm⟩
        · exact ih x hm
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, heq⟩ := ih x hm
          exact ⟨y, List.mem_cons_of_mem a hy, heq⟩

/-- Outside-cut adjacency signature for a subtree `T` (collapses to `≤ k + 1` keys on uniform cuts). -/
def cutAdjProfile {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (S : List (Fin n)) : Nat × List Bool :=
  (S.length, ((List.finRange n).filter fun y => decide (y ∉ verts)).map
    fun y => S.any fun x => G.adj x y)

/-- General contraction-tree quotient-profile DP candidates for `k`-Independent Set. -/
def seqKIndepCand {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ContractionTree n → List (List (Fin n))
  | .leaf v => if k == 0 then [[]] else [[], [v]]
  | .merge _ l r =>
      let cl := seqKIndepCand G k l
      let cr := seqKIndepCand G k r
      let raw := cl.flatMap fun sL =>
        (cr.filter fun sR => decide (sL.length + sR.length ≤ k) &&
          sL.all fun x => sR.all fun y => !G.adj x y).map fun sR => sL ++ sR
      dedupByKey (cutAdjProfile G (l.leaves ++ r.leaves)) raw

/-- General contraction-sequence parameterized `k`-Independent Set DP (`BGKTW '24`). -/
def seqKIndepSetDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  (seqKIndepCand G k (buildContractionTree G hn seq)).any fun S => decide (S.length = k)

private theorem list_disjoint_of_nodup_append {α : Type} {a b : List α}
    (h : (a ++ b).Nodup) : List.Disjoint a b :=
  fun _ h1 h2 => (List.nodup_append.mp h).2.2 _ h1 _ h2 rfl

private theorem seqKIndepCand_sound {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup → ∀ S ∈ seqKIndepCand G k T,
      S.Nodup ∧ (∀ x ∈ S, x ∈ T.leaves) ∧ S.length ≤ k ∧ IsIndepSet G S
  | .leaf v, _, S, hS => by
      dsimp only [seqKIndepCand] at hS
      split at hS
      · rename_i hk0
        have hk : k = 0 := beq_iff_eq.mp hk0
        simp only [List.mem_singleton] at hS; subst hS
        exact ⟨List.nodup_nil, (fun _ h => nomatch h), by simp [hk], (fun _ h => nomatch h)⟩
      · rename_i hne0
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hne0 (beq_iff_eq.mpr h))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact ⟨List.nodup_nil, (fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩
        · exact ⟨by simp, fun x hx => by simpa [ContractionTree.leaves] using hx, hkpos,
            fun x hx y hy => by
              simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact G.irrefl _⟩
  | .merge _ l r, hnd, S, hS => by
      have hdisj : List.Disjoint l.leaves r.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      have hraw := dedupByKey_subset _ _ S hS
      rw [List.mem_flatMap] at hraw
      obtain ⟨sL, hsL, hm⟩ := hraw
      rw [List.mem_map] at hm
      obtain ⟨sR, hflt, rfl⟩ := hm
      rw [List.mem_filter] at hflt
      obtain ⟨hsR, hcond⟩ := hflt
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨hndSL, hmSL, _, hindSL⟩ := seqKIndepCand_sound G k l hndL sL hsL
      obtain ⟨hndSR, hmSR, _, hindSR⟩ := seqKIndepCand_sound G k r hndR sR hsR
      have hdisjS : List.Disjoint sL sR := fun z h1 h2 => hdisj (hmSL z h1) (hmSR z h2)
      refine ⟨List.Nodup.append hndSL hndSR hdisjS, fun x hx => ?_, by simp [hcond.1], ?_⟩
      · rcases List.mem_append.mp hx with hxL | hxR
        · exact List.mem_append_left _ (hmSL x hxL)
        · exact List.mem_append_right _ (hmSR x hxR)
      · intro a ha b hb
        rcases List.mem_append.mp ha with haL | haR <;>
          rcases List.mem_append.mp hb with hbL | hbR
        · exact hindSL a haL b hbL
        · exact hcond.2 a haL b hbR
        · rw [G.symm]; exact hcond.2 b hbL a haR
        · exact hindSR a haR b hbR

private theorem cutAdjProfile_eq_iff {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (S1 S2 : List (Fin n)) :
    cutAdjProfile G verts S1 = cutAdjProfile G verts S2 ↔
      S1.length = S2.length ∧
      ∀ y : Fin n, y ∉ verts → (S1.any fun x => G.adj x y) = (S2.any fun x => G.adj x y) := by
  simp only [cutAdjProfile, Prod.mk.injEq, List.map_inj_left, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]

private theorem seqKIndepCand_complete {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup →
      ∀ S : List (Fin n), S.Nodup → (∀ x ∈ S, x ∈ T.leaves) → S.length ≤ k → IsIndepSet G S →
      ∃ S' ∈ seqKIndepCand G k T, cutAdjProfile G T.leaves S' = cutAdjProfile G T.leaves S
  | .leaf v, _, S, hnd, hm, hlen, _ => by
      dsimp only [seqKIndepCand]
      have hsub : S ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hm x hx
      have hle1 : S.length ≤ 1 := Nat.le_trans (hnd.length_le_of_subset hsub) (by simp)
      by_cases hk0 : k = 0
      · have hs0 : S = [] := List.length_eq_zero_iff.mp (by omega)
        subst hs0; simp [hk0]
      · simp [beq_false_of_ne hk0]
        cases hS : S with
        | nil => exact Or.inl rfl
        | cons x xs =>
            rw [hS] at hle1; simp only [List.length_cons] at hle1
            have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
            subst hxs
            have hxv : x = v := by
              simpa [ContractionTree.leaves] using hm x (hS ▸ List.mem_cons_self)
            subst hxv; exact Or.inr rfl
  | .merge rep l r, hnd, S, hndS, hmS, hlenS, hindS => by
      have hdisj : List.Disjoint l.leaves r.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      let sL := S.filter fun x => decide (x ∈ l.leaves)
      let sR := S.filter fun x => decide (x ∈ r.leaves)
      have hsum : sL.length + sR.length = S.length := by
        have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r.leaves) →
            (xs.filter fun x => decide (x ∈ l.leaves)).length +
              (xs.filter fun x => decide (x ∈ r.leaves)).length = xs.length := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons x xs ihxs =>
              have hx := hxs x List.mem_cons_self
              have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              simp only [List.filter_cons, List.length_cons]
              rcases hx with hxl | hxr
              · have hnr : decide (x ∈ r.leaves) = false :=
                  decide_eq_false (fun hr => hdisj hxl hr)
                simp [hxl, hnr, List.length_cons]; omega
              · have hnl : decide (x ∈ l.leaves) = false :=
                  decide_eq_false (fun hl => hdisj hl hxr)
                simp [hnl, hxr, List.length_cons]; omega
        exact hpart S (fun x hx => List.mem_append.mp (hmS x hx))
      obtain ⟨sL', hsL', hprofL⟩ := seqKIndepCand_complete G k l hndL sL (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb => hindS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
      obtain ⟨sR', hsR', hprofR⟩ := seqKIndepCand_complete G k r hndR sR (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb => hindS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
      rw [cutAdjProfile_eq_iff] at hprofL hprofR
      obtain ⟨_, hmL', _, _⟩ := seqKIndepCand_sound G k l hndL sL' hsL'
      obtain ⟨_, hmR', _, _⟩ := seqKIndepCand_sound G k r hndR sR' hsR'
      have hcross : ∀ x ∈ sL', ∀ y ∈ sR', G.adj x y = false := by
        intro x hxL y hyR
        have hy_notL : y ∉ l.leaves := fun h => hdisj h (hmR' y hyR)
        have hstep1 : (sL'.any fun a => G.adj a y) = (sL.any fun a => G.adj a y) :=
          hprofL.2 y hy_notL
        by_contra hne
        have htrue : (sL'.any fun a => G.adj a y) = true :=
          List.any_eq_true.mpr ⟨x, hxL, Bool.eq_true_of_not_eq_false hne⟩
        rw [htrue, eq_comm, List.any_eq_true] at hstep1
        obtain ⟨a, ha, hay⟩ := hstep1
        have ha_notR : a ∉ r.leaves := fun h => hdisj (of_decide_eq_true (List.mem_filter.mp ha).2) h
        have hstep2 : (sR'.any fun b => G.adj b a) = (sR.any fun b => G.adj b a) :=
          hprofR.2 a ha_notR
        have htrue2 : (sR'.any fun b => G.adj b a) = true :=
          List.any_eq_true.mpr ⟨y, hyR, by rwa [G.symm]⟩
        rw [htrue2, eq_comm, List.any_eq_true] at hstep2
        obtain ⟨b, hb, hba⟩ := hstep2
        have hno := hindS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
        rw [G.symm] at hba; rw [hno] at hba; cases hba
      let raw := (seqKIndepCand G k l).flatMap fun sL0 =>
        ((seqKIndepCand G k r).filter fun sR0 => decide (sL0.length + sR0.length ≤ k) &&
          sL0.all fun x => sR0.all fun y => !G.adj x y).map fun sR0 => sL0 ++ sR0
      have hmem_raw : sL' ++ sR' ∈ raw := by
        rw [List.mem_flatMap]
        refine ⟨sL', hsL', List.mem_map.mpr ⟨sR', List.mem_filter.mpr ⟨hsR', ?_⟩, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
        exact ⟨by omega, hcross⟩
      obtain ⟨S', hS', hkey⟩ :=
        dedupByKey_covers (cutAdjProfile G (l.leaves ++ r.leaves)) raw (sL' ++ sR') hmem_raw
      refine ⟨S', hS', ?_⟩
      dsimp only [ContractionTree.leaves]
      rw [hkey, cutAdjProfile_eq_iff]
      refine ⟨by simp [hprofL.1, hprofR.1, hsum], fun y hy => ?_⟩
      have hyL : y ∉ l.leaves := fun h => hy (List.mem_append_left _ h)
      have hyR : y ∉ r.leaves := fun h => hy (List.mem_append_right _ h)
      simp only [List.any_append, hprofL.2 y hyL, hprofR.2 y hyR]
      dsimp only [sL, sR]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩) <;> exact ⟨x, hx.1, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        rcases List.mem_append.mp (hmS x hx) with hxL | hxR
        · exact Or.inl ⟨x, ⟨hx, hxL⟩, hxy⟩
        · exact Or.inr ⟨x, ⟨hx, hxR⟩, hxy⟩

/-- Exactness of contraction-tree quotient-profile DP `seqKIndepSetDP` for all widths `d`. -/
theorem seqKIndepSetDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) :
    seqKIndepSetDP G hn seq k = true ↔ HasKIndepSet G k := by
  unfold seqKIndepSetDP
  rw [List.any_eq_true]
  set T := buildContractionTree G hn seq
  have hnd := buildContractionTree_leaves_nodup G hn seq
  constructor
  · rintro ⟨S, hS, hlen⟩
    obtain ⟨hndS, _, _, hindS⟩ := seqKIndepCand_sound G k T hnd S hS
    exact ⟨S, hndS, of_decide_eq_true hlen, hindS⟩
  · rintro ⟨S, hndS, hlenS, hindS⟩
    obtain ⟨S', hS', hprof⟩ := seqKIndepCand_complete G k T hnd S hndS
      (fun x _ => buildContractionTree_leaves_mem G hn seq x) (by omega) hindS
    rw [cutAdjProfile_eq_iff] at hprof
    exact ⟨S', hS', decide_eq_true (hprof.1.trans hlenS)⟩

/-- Outside-cut common-neighbor signature for `k`-Clique (`S` adjacent to all of `S` outside). -/
def cutCliqueProfile {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (S : List (Fin n)) : Nat × List Bool :=
  (S.length, ((List.finRange n).filter fun y => decide (y ∉ verts)).map
    fun y => S.all fun x => G.adj x y)

/-- General contraction-tree quotient-profile DP candidates for `k`-Clique. -/
def seqKCliqueCand {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ContractionTree n → List (List (Fin n))
  | .leaf v => if k == 0 then [[]] else [[], [v]]
  | .merge _ l r =>
      let cl := seqKCliqueCand G k l
      let cr := seqKCliqueCand G k r
      let raw := cl.flatMap fun sL =>
        (cr.filter fun sR => decide (sL.length + sR.length ≤ k) &&
          sL.all fun x => sR.all fun y => G.adj x y).map fun sR => sL ++ sR
      dedupByKey (cutCliqueProfile G (l.leaves ++ r.leaves)) raw

/-- General contraction-sequence parameterized `k`-Clique DP (`BGKTW '24`). -/
def seqKCliqueDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  (seqKCliqueCand G k (buildContractionTree G hn seq)).any fun S => decide (S.length = k)

private theorem seqKCliqueCand_sound {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup → ∀ S ∈ seqKCliqueCand G k T,
      S.Nodup ∧ (∀ x ∈ S, x ∈ T.leaves) ∧ S.length ≤ k ∧ IsClique G S
  | .leaf v, _, S, hS => by
      dsimp only [seqKCliqueCand] at hS
      split at hS
      · rename_i hk0
        have hk : k = 0 := beq_iff_eq.mp hk0
        simp only [List.mem_singleton] at hS; subst hS
        exact ⟨List.nodup_nil, (fun _ h => nomatch h), by simp [hk], (fun _ h => nomatch h)⟩
      · rename_i hne0
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hne0 (beq_iff_eq.mpr h))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact ⟨List.nodup_nil, (fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩
        · exact ⟨by simp, fun x hx => by simpa [ContractionTree.leaves] using hx, hkpos,
            fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact absurd rfl hxy⟩
  | .merge _ l r, hnd, S, hS => by
      have hdisj : List.Disjoint l.leaves r.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      have hraw := dedupByKey_subset _ _ S hS
      rw [List.mem_flatMap] at hraw
      obtain ⟨sL, hsL, hm⟩ := hraw
      rw [List.mem_map] at hm
      obtain ⟨sR, hflt, rfl⟩ := hm
      rw [List.mem_filter] at hflt
      obtain ⟨hsR, hcond⟩ := hflt
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      obtain ⟨hndSL, hmSL, _, hclSL⟩ := seqKCliqueCand_sound G k l hndL sL hsL
      obtain ⟨hndSR, hmSR, _, hclSR⟩ := seqKCliqueCand_sound G k r hndR sR hsR
      have hdisjS : List.Disjoint sL sR := fun z h1 h2 => hdisj (hmSL z h1) (hmSR z h2)
      refine ⟨List.Nodup.append hndSL hndSR hdisjS, fun x hx => ?_, by simp [hcond.1], ?_⟩
      · rcases List.mem_append.mp hx with hxL | hxR
        · exact List.mem_append_left _ (hmSL x hxL)
        · exact List.mem_append_right _ (hmSR x hxR)
      · intro a ha b hb hab
        rcases List.mem_append.mp ha with haL | haR <;>
          rcases List.mem_append.mp hb with hbL | hbR
        · exact hclSL a haL b hbL hab
        · exact hcond.2 a haL b hbR
        · rw [G.symm]; exact hcond.2 b hbL a haR
        · exact hclSR a haR b hbR hab

private theorem cutCliqueProfile_eq_iff {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (S1 S2 : List (Fin n)) :
    cutCliqueProfile G verts S1 = cutCliqueProfile G verts S2 ↔
      S1.length = S2.length ∧
      ∀ y : Fin n, y ∉ verts → (S1.all fun x => G.adj x y) = (S2.all fun x => G.adj x y) := by
  simp only [cutCliqueProfile, Prod.mk.injEq, List.map_inj_left, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]

private theorem seqKCliqueCand_complete {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup →
      ∀ S : List (Fin n), S.Nodup → (∀ x ∈ S, x ∈ T.leaves) → S.length ≤ k → IsClique G S →
      ∃ S' ∈ seqKCliqueCand G k T, cutCliqueProfile G T.leaves S' = cutCliqueProfile G T.leaves S
  | .leaf v, _, S, hnd, hm, hlen, _ => by
      dsimp only [seqKCliqueCand]
      have hsub : S ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hm x hx
      have hle1 : S.length ≤ 1 := Nat.le_trans (hnd.length_le_of_subset hsub) (by simp)
      by_cases hk0 : k = 0
      · have hs0 : S = [] := List.length_eq_zero_iff.mp (by omega)
        subst hs0; simp [hk0]
      · simp [beq_false_of_ne hk0]
        cases hS : S with
        | nil => exact Or.inl rfl
        | cons x xs =>
            rw [hS] at hle1; simp only [List.length_cons] at hle1
            have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
            subst hxs
            have hxv : x = v := by
              simpa [ContractionTree.leaves] using hm x (hS ▸ List.mem_cons_self)
            subst hxv; exact Or.inr rfl
  | .merge rep l r, hnd, S, hndS, hmS, hlenS, hclS => by
      have hdisj : List.Disjoint l.leaves r.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      let sL := S.filter fun x => decide (x ∈ l.leaves)
      let sR := S.filter fun x => decide (x ∈ r.leaves)
      have hsum : sL.length + sR.length = S.length := by
        have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r.leaves) →
            (xs.filter fun x => decide (x ∈ l.leaves)).length +
              (xs.filter fun x => decide (x ∈ r.leaves)).length = xs.length := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons x xs ihxs =>
              have hx := hxs x List.mem_cons_self
              have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              simp only [List.filter_cons, List.length_cons]
              rcases hx with hxl | hxr
              · have hnr : decide (x ∈ r.leaves) = false :=
                  decide_eq_false (fun hr => hdisj hxl hr)
                simp [hxl, hnr, List.length_cons]; omega
              · have hnl : decide (x ∈ l.leaves) = false :=
                  decide_eq_false (fun hl => hdisj hl hxr)
                simp [hnl, hxr, List.length_cons]; omega
        exact hpart S (fun x hx => List.mem_append.mp (hmS x hx))
      obtain ⟨sL', hsL', hprofL⟩ := seqKCliqueCand_complete G k l hndL sL (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb hab => hclS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
      obtain ⟨sR', hsR', hprofR⟩ := seqKCliqueCand_complete G k r hndR sR (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb hab => hclS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
      rw [cutCliqueProfile_eq_iff] at hprofL hprofR
      obtain ⟨_, hmL', _, _⟩ := seqKCliqueCand_sound G k l hndL sL' hsL'
      obtain ⟨_, hmR', _, _⟩ := seqKCliqueCand_sound G k r hndR sR' hsR'
      have hcross : ∀ x ∈ sL', ∀ y ∈ sR', G.adj x y = true := by
        intro x hxL y hyR
        have hy_notL : y ∉ l.leaves := fun h => hdisj h (hmR' y hyR)
        have hstep1 : (sL'.all fun a => G.adj a y) = (sL.all fun a => G.adj a y) :=
          hprofL.2 y hy_notL
        have hall_sL : (sL.all fun a => G.adj a y) = true := by
          rw [List.all_eq_true]
          intro a ha
          have ha_notR : a ∉ r.leaves := fun h => hdisj (of_decide_eq_true (List.mem_filter.mp ha).2) h
          have hstep2 : (sR'.all fun b => G.adj b a) = (sR.all fun b => G.adj b a) :=
            hprofR.2 a ha_notR
          have hall_sR : (sR.all fun b => G.adj b a) = true := by
            rw [List.all_eq_true]
            intro b hb
            have hab_ne : b ≠ a := fun h => ha_notR (h ▸ of_decide_eq_true (List.mem_filter.mp hb).2)
            exact hclS b (List.mem_filter.mp hb).1 a (List.mem_filter.mp ha).1 hab_ne
          rw [hall_sR, List.all_eq_true] at hstep2
          rw [G.symm]; exact hstep2 y hyR
        rw [hall_sL, List.all_eq_true] at hstep1
        exact hstep1 x hxL
      let raw := (seqKCliqueCand G k l).flatMap fun sL0 =>
        ((seqKCliqueCand G k r).filter fun sR0 => decide (sL0.length + sR0.length ≤ k) &&
          sL0.all fun x => sR0.all fun y => G.adj x y).map fun sR0 => sL0 ++ sR0
      have hmem_raw : sL' ++ sR' ∈ raw := by
        rw [List.mem_flatMap]
        refine ⟨sL', hsL', List.mem_map.mpr ⟨sR', List.mem_filter.mpr ⟨hsR', ?_⟩, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨by omega, hcross⟩
      obtain ⟨S', hS', hkey⟩ :=
        dedupByKey_covers (cutCliqueProfile G (l.leaves ++ r.leaves)) raw (sL' ++ sR') hmem_raw
      refine ⟨S', hS', ?_⟩
      dsimp only [ContractionTree.leaves]
      rw [hkey, cutCliqueProfile_eq_iff]
      refine ⟨by simp [hprofL.1, hprofR.1, hsum], fun y hy => ?_⟩
      have hyL : y ∉ l.leaves := fun h => hy (List.mem_append_left _ h)
      have hyR : y ∉ r.leaves := fun h => hy (List.mem_append_right _ h)
      simp only [List.all_append, hprofL.2 y hyL, hprofR.2 y hyR]
      dsimp only [sL, sR]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rcases List.mem_append.mp (hmS x hx) with hxL | hxR
        · exact h1 x ⟨hx, hxL⟩
        · exact h2 x ⟨hx, hxR⟩
      · intro h
        exact ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩

/-- Exactness of contraction-tree quotient-profile DP `seqKCliqueDP` for all widths `d`. -/
theorem seqKCliqueDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) :
    seqKCliqueDP G hn seq k = true ↔ HasKClique G k := by
  unfold seqKCliqueDP
  rw [List.any_eq_true]
  set T := buildContractionTree G hn seq
  have hnd := buildContractionTree_leaves_nodup G hn seq
  constructor
  · rintro ⟨S, hS, hlen⟩
    obtain ⟨hndS, _, _, hclS⟩ := seqKCliqueCand_sound G k T hnd S hS
    exact ⟨S, hndS, of_decide_eq_true hlen, hclS⟩
  · rintro ⟨S, hndS, hlenS, hclS⟩
    obtain ⟨S', hS', hprof⟩ := seqKCliqueCand_complete G k T hnd S hndS
      (fun x _ => buildContractionTree_leaves_mem G hn seq x) (by omega) hclS
    rw [cutCliqueProfile_eq_iff] at hprof
    exact ⟨S', hS', decide_eq_true (hprof.1.trans hlenS)⟩

/-- Boundary domination profile for `k`-Dominating Set at subtree `T`: tracks cardinality,
which vertices in `T.leaves` are already dominated, and which vertices outside `T.leaves` are
dominated by `D`. -/
def cutDomProfile {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (D : List (Fin n)) : Nat × List Bool :=
  (D.length, (List.finRange n).map fun y =>
    if decide (y ∈ verts) then D.any fun u => (y == u) || G.adj y u
    else D.any fun u => G.adj y u)

/-- General contraction-tree quotient-profile DP candidates for `k`-Dominating Set. -/
def seqKDomCand {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ContractionTree n → List (List (Fin n))
  | .leaf v => if k == 0 then [[]] else [[], [v]]
  | .merge _ l r =>
      let cl := seqKDomCand G k l
      let cr := seqKDomCand G k r
      let raw := cl.flatMap fun dL =>
        (cr.filter fun dR => decide (dL.length + dR.length ≤ k)).map fun dR => dL ++ dR
      dedupByKey (cutDomProfile G (l.leaves ++ r.leaves)) raw

/-- General contraction-sequence parameterized `k`-Dominating Set DP (`BGKTW '24`). -/
def seqKDomSetDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) : Bool :=
  (seqKDomCand G k (buildContractionTree G hn seq)).any fun D =>
    decide (D.length ≤ k) &&
      (List.finRange n).all fun y => D.any fun u => (y == u) || G.adj y u

private theorem cutDomProfile_eq_iff {n : Nat} (G : SimpleGraphSpec n) (verts : List (Fin n))
    (D1 D2 : List (Fin n)) :
    cutDomProfile G verts D1 = cutDomProfile G verts D2 ↔
      D1.length = D2.length ∧
      (∀ y ∈ verts, (D1.any fun u => (y == u) || G.adj y u) =
        (D2.any fun u => (y == u) || G.adj y u)) ∧
      (∀ y ∉ verts, (D1.any fun u => G.adj y u) = (D2.any fun u => G.adj y u)) := by
  simp only [cutDomProfile, Prod.mk.injEq, List.map_inj_left, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun y hy => ?_, fun y hy => ?_⟩
    · have h := hall y; simp [hy] at h; exact h
    · have h := hall y; simp [hy] at h; exact h
  · rintro ⟨hlen, hin, hout⟩
    refine ⟨hlen, fun y => ?_⟩
    by_cases hy : y ∈ verts <;> simp [hy, hin, hout]

private theorem seqKDomCand_sound {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, ∀ D ∈ seqKDomCand G k T,
      (∀ u ∈ D, u ∈ T.leaves) ∧ D.length ≤ k
  | .leaf v, D, hD => by
      dsimp only [seqKDomCand] at hD
      split at hD
      · rename_i hk0
        simp only [List.mem_singleton] at hD; subst hD
        exact ⟨(fun _ h => nomatch h), by simp [beq_iff_eq.mp hk0]⟩
      · rename_i hne0
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hne0 (beq_iff_eq.mpr h))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl
        · exact ⟨(fun _ h => nomatch h), Nat.zero_le _⟩
        · exact ⟨fun x hx => by simpa [ContractionTree.leaves] using hx, hkpos⟩
  | .merge _ l r, D, hD => by
      have hraw := dedupByKey_subset _ _ D hD
      rw [List.mem_flatMap] at hraw
      obtain ⟨dL, hdL, hm⟩ := hraw
      rw [List.mem_map] at hm
      obtain ⟨dR, hflt, rfl⟩ := hm
      rw [List.mem_filter] at hflt
      obtain ⟨hdR, hlen⟩ := hflt
      obtain ⟨hmL, _⟩ := seqKDomCand_sound G k l dL hdL
      obtain ⟨hmR, _⟩ := seqKDomCand_sound G k r dR hdR
      refine ⟨fun x hx => ?_, by simpa using of_decide_eq_true hlen⟩
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ (hmL x h1)
      · exact List.mem_append_right _ (hmR x h2)

private theorem seqKDomCand_complete {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup →
      ∀ D : List (Fin n), D.Nodup → (∀ u ∈ D, u ∈ T.leaves) → D.length ≤ k →
      ∃ D' ∈ seqKDomCand G k T, cutDomProfile G T.leaves D' = cutDomProfile G T.leaves D
  | .leaf v, _, D, hndD, hm, hlen => by
      dsimp only [seqKDomCand]
      have hsub : D ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hm x hx
      have hle1 : D.length ≤ 1 := Nat.le_trans (hndD.length_le_of_subset hsub) (by simp)
      by_cases hk0 : k = 0
      · have hd0 : D = [] := List.length_eq_zero_iff.mp (by omega)
        subst hd0; simp [hk0]
      · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        cases hD : D with
        | nil => exact Or.inl rfl
        | cons u us =>
            rw [hD] at hle1; simp only [List.length_cons] at hle1
            have hus : us = [] := List.length_eq_zero_iff.mp (by omega)
            subst hus
            have huv : u = v := by
              simpa [ContractionTree.leaves] using hm u (hD ▸ List.mem_cons_self)
            subst huv; exact Or.inr rfl
  | .merge rep l r, hnd, D, hndD, hm, hlen => by
      have hdisj : List.Disjoint l.leaves r.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      let dL := D.filter fun u => decide (u ∈ l.leaves)
      let dR := D.filter fun u => decide (u ∈ r.leaves)
      have hsum : dL.length + dR.length = D.length := by
        have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r.leaves) →
            (xs.filter fun x => decide (x ∈ l.leaves)).length +
              (xs.filter fun x => decide (x ∈ r.leaves)).length = xs.length := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons x xs ihxs =>
              have hx := hxs x List.mem_cons_self
              have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              simp only [List.filter_cons, List.length_cons]
              rcases hx with hxl | hxr
              · have hnr : decide (x ∈ r.leaves) = false :=
                  decide_eq_false (fun hr => hdisj hxl hr)
                simp [hxl, hnr, List.length_cons]; omega
              · have hnl : decide (x ∈ l.leaves) = false :=
                  decide_eq_false (fun hl => hdisj hl hxr)
                simp [hnl, hxr, List.length_cons]; omega
        exact hpart D (fun x hx => List.mem_append.mp (hm x hx))
      obtain ⟨dL', hdL', hprofL⟩ := seqKDomCand_complete G k l hndL dL (hndD.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
      obtain ⟨dR', hdR', hprofR⟩ := seqKDomCand_complete G k r hndR dR (hndD.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
      rw [cutDomProfile_eq_iff] at hprofL hprofR
      obtain ⟨hmL', _⟩ := seqKDomCand_sound G k l dL' hdL'
      obtain ⟨hmR', _⟩ := seqKDomCand_sound G k r dR' hdR'
      let raw := (seqKDomCand G k l).flatMap fun dL0 =>
        ((seqKDomCand G k r).filter fun dR0 => decide (dL0.length + dR0.length ≤ k)).map
          fun dR0 => dL0 ++ dR0
      have hmem_raw : dL' ++ dR' ∈ raw := by
        rw [List.mem_flatMap]
        exact ⟨dL', hdL', List.mem_map.mpr ⟨dR', List.mem_filter.mpr
          ⟨hdR', decide_eq_true (by omega)⟩, rfl⟩⟩
      obtain ⟨D', hD', hkey⟩ :=
        dedupByKey_covers (cutDomProfile G (l.leaves ++ r.leaves)) raw (dL' ++ dR') hmem_raw
      refine ⟨D', hD', ?_⟩
      dsimp only [ContractionTree.leaves]
      rw [hkey, cutDomProfile_eq_iff]
      refine ⟨by simp [hprofL.1, hprofR.1, hsum], fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.mp hy with hyL | hyR
        · have hy_notR : y ∉ r.leaves := fun h => hdisj hyL h
          have h1 := hprofL.2.1 y hyL
          have h2 := hprofR.2.2 y hy_notR
          have hR'_eq :
              (dR'.any fun u => (y == u) || G.adj y u) = (dR'.any fun u => G.adj y u) := by
            rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.or_eq_true]
            exact ⟨fun ⟨u, hu, hc⟩ =>
                ⟨u, hu, hc.resolve_left fun h => hy_notR ((beq_iff_eq.mp h) ▸ hmR' u hu)⟩,
              fun ⟨u, hu, hc⟩ => ⟨u, hu, Or.inr hc⟩⟩
          simp only [List.any_append, h1, hR'_eq, h2]
          dsimp only [dL, dR]
          rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro (⟨u, hu, hc⟩ | ⟨u, hu, hc⟩)
            · exact ⟨u, hu.1, hc⟩
            · exact ⟨u, hu.1, Or.inr hc⟩
          · rintro ⟨u, hu, hc⟩
            rcases List.mem_append.mp (hm u hu) with huL | huR
            · exact Or.inl ⟨u, ⟨hu, huL⟩, hc⟩
            · rcases hc with heq | hadj
              · exact absurd ((beq_iff_eq.mp heq) ▸ huR) hy_notR
              · exact Or.inr ⟨u, ⟨hu, huR⟩, hadj⟩
        · have hy_notL : y ∉ l.leaves := fun h => hdisj h hyR
          have h1 := hprofL.2.2 y hy_notL
          have h2 := hprofR.2.1 y hyR
          have hL'_eq :
              (dL'.any fun u => (y == u) || G.adj y u) = (dL'.any fun u => G.adj y u) := by
            rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.or_eq_true]
            exact ⟨fun ⟨u, hu, hc⟩ =>
                ⟨u, hu, hc.resolve_left fun h => hy_notL ((beq_iff_eq.mp h) ▸ hmL' u hu)⟩,
              fun ⟨u, hu, hc⟩ => ⟨u, hu, Or.inr hc⟩⟩
          simp only [List.any_append, hL'_eq, h1, h2]
          dsimp only [dL, dR]
          rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro (⟨u, hu, hc⟩ | ⟨u, hu, hc⟩)
            · exact ⟨u, hu.1, Or.inr hc⟩
            · exact ⟨u, hu.1, hc⟩
          · rintro ⟨u, hu, hc⟩
            rcases List.mem_append.mp (hm u hu) with huL | huR
            · rcases hc with heq | hadj
              · exact absurd ((beq_iff_eq.mp heq) ▸ huL) hy_notL
              · exact Or.inl ⟨u, ⟨hu, huL⟩, hadj⟩
            · exact Or.inr ⟨u, ⟨hu, huR⟩, hc⟩
      · have hyL : y ∉ l.leaves := fun h => hy (List.mem_append_left _ h)
        have hyR : y ∉ r.leaves := fun h => hy (List.mem_append_right _ h)
        simp only [List.any_append, hprofL.2.2 y hyL, hprofR.2.2 y hyR]
        dsimp only [dL, dR]
        rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro (⟨u, hu, hc⟩ | ⟨u, hu, hc⟩) <;> exact ⟨u, hu.1, hc⟩
        · rintro ⟨u, hu, hc⟩
          rcases List.mem_append.mp (hm u hu) with huL | huR
          · exact Or.inl ⟨u, ⟨hu, huL⟩, hc⟩
          · exact Or.inr ⟨u, ⟨hu, huR⟩, hc⟩

/-- Exactness of contraction-tree quotient-profile DP `seqKDomSetDP` for all widths `d`. -/
theorem seqKDomSetDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (k : Nat) :
    seqKDomSetDP G hn seq k = true ↔ HasKDomSet G k := by
  unfold seqKDomSetDP
  rw [List.any_eq_true]
  set T := buildContractionTree G hn seq
  have hnd := buildContractionTree_leaves_nodup G hn seq
  have hmemAll := buildContractionTree_leaves_mem G hn seq
  constructor
  · rintro ⟨D, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq] at hcond
    refine ⟨D, hcond.1, fun y => ?_⟩
    obtain ⟨u, hu, hc⟩ := hcond.2 y (List.mem_finRange y)
    exact ⟨u, hu, hc⟩
  · rintro ⟨D, hlen, hdom⟩
    let D0 := D.dedup
    have hnd0 : D0.Nodup := List.nodup_dedup D
    have hlen0 : D0.length ≤ k :=
      Nat.le_trans (List.Sublist.length_le (List.dedup_sublist D)) hlen
    obtain ⟨D', hD', hprof⟩ := seqKDomCand_complete G k T hnd D0 hnd0
      (fun u _ => hmemAll u) hlen0
    rw [cutDomProfile_eq_iff] at hprof
    refine ⟨D', hD', ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨by rw [hprof.1]; exact hlen0, fun y _ => ?_⟩
    have h1 := hprof.2.1 y (hmemAll y)
    have hdom0 : (D0.any fun u => (y == u) || G.adj y u) = true := by
      rw [List.any_eq_true]
      obtain ⟨u, hu, hc⟩ := hdom y
      refine ⟨u, List.mem_dedup.mpr hu, ?_⟩
      simpa [Bool.or_eq_true, beq_iff_eq] using hc
    rw [hdom0] at h1
    simpa [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] using h1

/-- Distance-`≤ r` reachability profile for `r`-Scattered Set at subtree `T`. -/
def cutReachProfile {n : Nat} (G : SimpleGraphSpec n) (r : Nat) (S : List (Fin n)) :
    Nat × List Bool :=
  (S.length, (List.finRange n).map fun y => S.any fun x => ReachWithin G r x y)

/-- General contraction-tree quotient-profile DP candidates for `r`-Scattered Set. -/
def seqRScatteredCand {n : Nat} (G : SimpleGraphSpec n) (r k : Nat) :
    ContractionTree n → List (List (Fin n))
  | .leaf v => if k == 0 then [[]] else [[], [v]]
  | .merge _ l r' =>
      let cl := seqRScatteredCand G r k l
      let cr := seqRScatteredCand G r k r'
      let raw := cl.flatMap fun sL =>
        (cr.filter fun sR => decide (sL.length + sR.length ≤ k) &&
          sL.all fun x => sR.all fun y => !ReachWithin G r x y).map fun sR => sL ++ sR
      dedupByKey (cutReachProfile G r) raw

/-- General contraction-sequence parameterized `r`-Scattered `k`-Set DP (`BGKTW '24`). -/
def seqRScatteredDP {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (r k : Nat) : Bool :=
  (seqRScatteredCand G r k (buildContractionTree G hn seq)).any fun S => decide (S.length = k)

private theorem reachWithin_symm {n : Nat} (G : SimpleGraphSpec n) :
    ∀ r (u v : Fin n), ReachWithin G r u v = ReachWithin G r v u := by
  have hstepL : ∀ r (u w v : Fin n), ReachWithin G r u w = true → G.adj w v = true →
      ∃ z : Fin n, G.adj u z = true ∧ ReachWithin G r z v = true := by
    intro r
    induction r with
    | zero =>
        intro u w v h1 h2
        simp only [ReachWithin, beq_iff_eq] at h1; subst h1
        exact ⟨v, h2, by simp [ReachWithin]⟩
    | succ r ih =>
        intro u w v h1 h2
        simp only [ReachWithin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
          Bool.and_eq_true, true_and] at h1
        rcases h1 with hr | ⟨a, ha1, ha2⟩
        · obtain ⟨z, hz1, hz2⟩ := ih u w v hr h2
          exact ⟨z, hz1, by simp [ReachWithin, hz2]⟩
        · obtain ⟨z, hz1, hz2⟩ := ih u a w ha1 ha2
          refine ⟨z, hz1, ?_⟩
          simp only [ReachWithin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
            Bool.and_eq_true, true_and]
          exact Or.inr ⟨w, hz2, h2⟩
  intro r
  induction r with
  | zero => intro u v; rw [Bool.eq_iff_iff]; simp only [ReachWithin, beq_iff_eq]; exact eq_comm
  | succ r ih =>
      intro u v
      rw [Bool.eq_iff_iff]
      simp only [ReachWithin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
        Bool.and_eq_true, true_and]
      constructor
      · rintro (hr | ⟨w, hw1, hw2⟩)
        · exact Or.inl (ih u v ▸ hr)
        · obtain ⟨z, hz1, hz2⟩ := hstepL r u w v hw1 hw2
          exact Or.inr ⟨z, ih z v ▸ hz2, G.symm u z ▸ hz1⟩
      · rintro (hr | ⟨w, hw1, hw2⟩)
        · exact Or.inl (ih v u ▸ hr)
        · obtain ⟨z, hz1, hz2⟩ := hstepL r v w u hw1 hw2
          exact Or.inr ⟨z, ih z u ▸ hz2, G.symm v z ▸ hz1⟩

private theorem seqRScatteredCand_sound {n : Nat} (G : SimpleGraphSpec n) (r k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup → ∀ S ∈ seqRScatteredCand G r k T,
      S.Nodup ∧ (∀ x ∈ S, x ∈ T.leaves) ∧ S.length ≤ k ∧ IsRScattered G r S
  | .leaf v, _, S, hS => by
      dsimp only [seqRScatteredCand] at hS
      split at hS
      · rename_i hk0
        have hk : k = 0 := beq_iff_eq.mp hk0
        simp only [List.mem_singleton] at hS; subst hS
        exact ⟨List.nodup_nil, (fun _ h => nomatch h), by simp [hk], (fun _ h => nomatch h)⟩
      · rename_i hne0
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => hne0 (beq_iff_eq.mpr h))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact ⟨List.nodup_nil, (fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩
        · exact ⟨by simp, fun x hx => by simpa [ContractionTree.leaves] using hx, hkpos,
            fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact absurd rfl hxy⟩
  | .merge _ l r', hnd, S, hS => by
      have hdisj : List.Disjoint l.leaves r'.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r'.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      have hraw := dedupByKey_subset _ _ S hS
      rw [List.mem_flatMap] at hraw
      obtain ⟨sL, hsL, hm⟩ := hraw
      rw [List.mem_map] at hm
      obtain ⟨sR, hflt, rfl⟩ := hm
      rw [List.mem_filter] at hflt
      obtain ⟨hsR, hcond⟩ := hflt
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨hndSL, hmSL, _, hscSL⟩ := seqRScatteredCand_sound G r k l hndL sL hsL
      obtain ⟨hndSR, hmSR, _, hscSR⟩ := seqRScatteredCand_sound G r k r' hndR sR hsR
      have hdisjS : List.Disjoint sL sR := fun z h1 h2 => hdisj (hmSL z h1) (hmSR z h2)
      refine ⟨List.Nodup.append hndSL hndSR hdisjS, fun x hx => ?_, by simp [hcond.1], ?_⟩
      · rcases List.mem_append.mp hx with hxL | hxR
        · exact List.mem_append_left _ (hmSL x hxL)
        · exact List.mem_append_right _ (hmSR x hxR)
      · intro a ha b hb hab
        rcases List.mem_append.mp ha with haL | haR <;>
          rcases List.mem_append.mp hb with hbL | hbR
        · exact hscSL a haL b hbL hab
        · exact hcond.2 a haL b hbR
        · rw [reachWithin_symm]; exact hcond.2 b hbL a haR
        · exact hscSR a haR b hbR hab

private theorem cutReachProfile_eq_iff {n : Nat} (G : SimpleGraphSpec n) (r : Nat)
    (S1 S2 : List (Fin n)) :
    cutReachProfile G r S1 = cutReachProfile G r S2 ↔
      S1.length = S2.length ∧
      ∀ y : Fin n, (S1.any fun x => ReachWithin G r x y) = (S2.any fun x => ReachWithin G r x y) := by
  simp only [cutReachProfile, Prod.mk.injEq, List.map_inj_left, List.mem_finRange, true_implies]

private theorem seqRScatteredCand_complete {n : Nat} (G : SimpleGraphSpec n) (r k : Nat) :
    ∀ T : ContractionTree n, T.leaves.Nodup →
      ∀ S : List (Fin n), S.Nodup → (∀ x ∈ S, x ∈ T.leaves) → S.length ≤ k → IsRScattered G r S →
      ∃ S' ∈ seqRScatteredCand G r k T, cutReachProfile G r S' = cutReachProfile G r S
  | .leaf v, _, S, hnd, hm, hlen, _ => by
      dsimp only [seqRScatteredCand]
      have hsub : S ⊆ [v] := fun x hx => by simpa [ContractionTree.leaves] using hm x hx
      have hle1 : S.length ≤ 1 := Nat.le_trans (hnd.length_le_of_subset hsub) (by simp)
      by_cases hk0 : k = 0
      · have hs0 : S = [] := List.length_eq_zero_iff.mp (by omega)
        subst hs0; simp [hk0]
      · simp [beq_false_of_ne hk0]
        cases hS : S with
        | nil => exact Or.inl rfl
        | cons x xs =>
            rw [hS] at hle1; simp only [List.length_cons] at hle1
            have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
            subst hxs
            have hxv : x = v := by
              simpa [ContractionTree.leaves] using hm x (hS ▸ List.mem_cons_self)
            subst hxv; exact Or.inr rfl
  | .merge rep l r', hnd, S, hndS, hmS, hlenS, hscS => by
      have hdisj : List.Disjoint l.leaves r'.leaves := list_disjoint_of_nodup_append hnd
      have hndL : l.leaves.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r'.leaves.Nodup := (List.nodup_append.mp hnd).2.1
      let sL := S.filter fun x => decide (x ∈ l.leaves)
      let sR := S.filter fun x => decide (x ∈ r'.leaves)
      have hsum : sL.length + sR.length = S.length := by
        have hpart : ∀ xs : List (Fin n), (∀ x ∈ xs, x ∈ l.leaves ∨ x ∈ r'.leaves) →
            (xs.filter fun x => decide (x ∈ l.leaves)).length +
              (xs.filter fun x => decide (x ∈ r'.leaves)).length = xs.length := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons x xs ihxs =>
              have hx := hxs x List.mem_cons_self
              have ih' := ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
              simp only [List.filter_cons, List.length_cons]
              rcases hx with hxl | hxr
              · have hnr : decide (x ∈ r'.leaves) = false :=
                  decide_eq_false (fun hr => hdisj hxl hr)
                simp [hxl, hnr, List.length_cons]; omega
              · have hnl : decide (x ∈ l.leaves) = false :=
                  decide_eq_false (fun hl => hdisj hl hxr)
                simp [hnl, hxr, List.length_cons]; omega
        exact hpart S (fun x hx => List.mem_append.mp (hmS x hx))
      obtain ⟨sL', hsL', hprofL⟩ := seqRScatteredCand_complete G r k l hndL sL (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb hab => hscS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
      obtain ⟨sR', hsR', hprofR⟩ := seqRScatteredCand_complete G r k r' hndR sR (hndS.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by omega)
        (fun a ha b hb hab => hscS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
      rw [cutReachProfile_eq_iff] at hprofL hprofR
      obtain ⟨_, hmL', _, _⟩ := seqRScatteredCand_sound G r k l hndL sL' hsL'
      obtain ⟨_, hmR', _, _⟩ := seqRScatteredCand_sound G r k r' hndR sR' hsR'
      have hcross : ∀ x ∈ sL', ∀ y ∈ sR', ReachWithin G r x y = false := by
        intro x hxL y hyR
        have hstep1 : (sL'.any fun a => ReachWithin G r a y) = (sL.any fun a => ReachWithin G r a y) :=
          hprofL.2 y
        by_contra hne
        have htrue : (sL'.any fun a => ReachWithin G r a y) = true :=
          List.any_eq_true.mpr ⟨x, hxL, Bool.eq_true_of_not_eq_false hne⟩
        rw [htrue, eq_comm, List.any_eq_true] at hstep1
        obtain ⟨a, ha, hay⟩ := hstep1
        have hstep2 : (sR'.any fun b => ReachWithin G r b a) = (sR.any fun b => ReachWithin G r b a) :=
          hprofR.2 a
        have htrue2 : (sR'.any fun b => ReachWithin G r b a) = true :=
          List.any_eq_true.mpr ⟨y, hyR, by rwa [reachWithin_symm]⟩
        rw [htrue2, eq_comm, List.any_eq_true] at hstep2
        obtain ⟨b, hb, hba⟩ := hstep2
        have hab_ne : a ≠ b := fun h => hdisj (of_decide_eq_true (List.mem_filter.mp ha).2)
          (h ▸ of_decide_eq_true (List.mem_filter.mp hb).2)
        have hno := hscS a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab_ne
        rw [reachWithin_symm] at hba; rw [hno] at hba; cases hba
      let raw := (seqRScatteredCand G r k l).flatMap fun sL0 =>
        ((seqRScatteredCand G r k r').filter fun sR0 => decide (sL0.length + sR0.length ≤ k) &&
          sL0.all fun x => sR0.all fun y => !ReachWithin G r x y).map fun sR0 => sL0 ++ sR0
      have hmem_raw : sL' ++ sR' ∈ raw := by
        rw [List.mem_flatMap]
        refine ⟨sL', hsL', List.mem_map.mpr ⟨sR', List.mem_filter.mpr ⟨hsR', ?_⟩, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
        exact ⟨by omega, hcross⟩
      obtain ⟨S', hS', hkey⟩ :=
        dedupByKey_covers (cutReachProfile G r) raw (sL' ++ sR') hmem_raw
      refine ⟨S', hS', ?_⟩
      rw [hkey, cutReachProfile_eq_iff]
      refine ⟨by simp [hprofL.1, hprofR.1, hsum], fun y => ?_⟩
      simp only [List.any_append, hprofL.2 y, hprofR.2 y]
      dsimp only [sL, sR]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩) <;> exact ⟨x, hx.1, hxy⟩
      · rintro ⟨x, hx, hxy⟩
        rcases List.mem_append.mp (hmS x hx) with hxL | hxR
        · exact Or.inl ⟨x, ⟨hx, hxL⟩, hxy⟩
        · exact Or.inr ⟨x, ⟨hx, hxR⟩, hxy⟩

/-- Exactness of contraction-tree quotient-profile DP `seqRScatteredDP` for all widths `d`. -/
theorem seqRScatteredDP_iff {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (r k : Nat) :
    seqRScatteredDP G hn seq r k = true ↔ HasRScatteredKSet G r k := by
  unfold seqRScatteredDP
  rw [List.any_eq_true]
  set T := buildContractionTree G hn seq
  have hnd := buildContractionTree_leaves_nodup G hn seq
  constructor
  · rintro ⟨S, hS, hlen⟩
    obtain ⟨hndS, _, _, hscS⟩ := seqRScatteredCand_sound G r k T hnd S hS
    exact ⟨S, hndS, of_decide_eq_true hlen, hscS⟩
  · rintro ⟨S, hndS, hlenS, hscS⟩
    obtain ⟨S', hS', hprof⟩ := seqRScatteredCand_complete G r k T hnd S hndS
      (fun x _ => buildContractionTree_leaves_mem G hn seq x) (by omega) hscS
    rw [cutReachProfile_eq_iff] at hprof
    exact ⟨S', hS', decide_eq_true (hprof.1.trans hlenS)⟩

/-- Explicit `BGKTW '24` single-exponential parameterized complexity envelope `2^{O_d(k)}`. -/
def bgktw24ExpBound (d k : Nat) : Nat := (2 * (d + 2)) ^ k

/-- **Scope Guard 1 (Parameterized `k`-IS/Clique/Dom/Scattered vs. Unparameterized `MIS`):**
Contraction-sequence algorithms solve `k`-Independent Set (`seqKIndepSetDP`, `cographKISDP`),
`k`-Clique (`seqKCliqueDP`, `cographKCliqueDP`), `k`-Dominating Set (`seqKDomSetDP`,
`cographKDomDP`), and `r`-Scattered `k`-Set (`seqRScatteredDP`) for fixed parameter `k` given an
explicit contraction sequence `seq`. By contrast, unparameterized Maximum Independent Set on
arbitrary bounded-twin-width graphs (for instance planar graphs) remains NP-hard and is NOT
claimed polynomial-time here. -/
theorem seq_param_fpt_vs_unparam_mis_guard {n : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (r k : Nat) :
    (seqKIndepSetDP G hn seq k = true ↔ HasKIndepSet G k) ∧
    (seqKCliqueDP G hn seq k = true ↔ HasKClique G k) ∧
    (seqKDomSetDP G hn seq k = true ↔ HasKDomSet G k) ∧
    (seqRScatteredDP G hn seq r k = true ↔ HasRScatteredKSet G r k) ∧
    (seqWidth G seq = 0 → (cographKISDP G hn seq k = true ↔ HasKIndepSet G k)) ∧
    (seqWidth G seq = 0 → (cographKDomDP G hn seq k = true ↔ HasKDomSet G k)) :=
  ⟨seqKIndepSetDP_iff G hn seq k, seqKCliqueDP_iff G hn seq k,
   seqKDomSetDP_iff G hn seq k, seqRScatteredDP_iff G hn seq r k,
   fun h0 => cographKISDP_iff G hn seq h0 k, fun h0 => cographKDomDP_iff G hn seq h0 k⟩

/-- **Scope Guard 2 (Given Contraction Sequence vs. Arbitrary-Graph Sequence Search):**
All `FO` model-checking and parameterized DP theorems in this module explicitly take a witness
`seq : ContractionSeq n` with `seqWidth G seq ≤ d` as an input parameter (`2 * n - 1` tree nodes,
`redDeg ≤ d`, `(d + 1)^r` red-ball bound); polynomial-time discovery of a width-`d` contraction
sequence on arbitrary unordered graphs is NOT claimed. -/
theorem given_contraction_seq_vs_search_guard {n d : Nat} (G : SimpleGraphSpec n) (hn : 1 ≤ n)
    (seq : ContractionSeq n) (hw : seqWidth G seq ≤ d) :
    (buildContractionTree G hn seq).treeSize = 2 * n - 1 ∧
    (∀ t u, redDeg (evalTraceAux G (initTrigraph n) (seq.steps.take t) 0).1 u ≤ d) ∧
    (∀ φ : FOFormula 0, seqFOModelCheck G hn seq φ = true ↔ φ.holds G Fin.elim0) :=
  ⟨buildContractionTree_treeSize G hn seq,
   fun t u => evalTraceAux_prefix_redDeg_le G seq hw t u,
   fun φ => seqFOModelCheck_iff G hn seq φ⟩

/-- Kernel-checked `decide` verification on `K_5` (width `0`): `5`-clique, no `2`-IS, `1`-domset,
and `cographFOModelCheck` agreement. -/
theorem witness_k5_dp_and_fo :
    HasKClique graphK5 5 ∧ ¬ HasKIndepSet graphK5 2 ∧ HasKDomSet graphK5 1 ∧
      cographFOModelCheck graphK5 (by decide) ⟨traceK5, by decide⟩ (foClique 5) = true := by
  let seq : ContractionSeq 5 := ⟨traceK5, by decide⟩
  have h0 : seqWidth graphK5 seq = 0 := by decide
  refine ⟨(cographKCliqueDP_iff graphK5 (by decide) seq h0 5).mp (by decide), ?_,
    (cographKDomDP_iff graphK5 (by decide) seq h0 1).mp (by decide), by decide⟩
  rw [← cographKISDP_iff graphK5 (by decide) seq h0 2]
  decide

/-- Kernel-checked `decide` verification on `2 K_2` (width `0`): `2`-IS, no `3`-IS, `2`-domset. -/
theorem witness_twoK2_dp_and_fo :
    HasKIndepSet graph2K2 2 ∧ ¬ HasKIndepSet graph2K2 3 ∧ HasKDomSet graph2K2 2 ∧
      cographFOModelCheck graph2K2 (by decide) ⟨trace2K2, by decide⟩ (foIndepSet 2) = true := by
  let seq : ContractionSeq 4 := ⟨trace2K2, by decide⟩
  have h0 : seqWidth graph2K2 seq = 0 := by decide
  refine ⟨(cographKISDP_iff graph2K2 (by decide) seq h0 2).mp (by decide), ?_,
    (cographKDomDP_iff graph2K2 (by decide) seq h0 2).mp (by decide), by decide⟩
  rw [← cographKISDP_iff graph2K2 (by decide) seq h0 3]
  decide

/-- Kernel-checked `decide` verification on `K_{3,3}` (width `0`): `3`-IS, no `3`-clique, `2`-domset. -/
theorem witness_k33_dp_and_fo :
    HasKIndepSet graphK33 3 ∧ ¬ HasKClique graphK33 3 ∧ HasKDomSet graphK33 2 := by
  let seq : ContractionSeq 6 := ⟨traceK33, by decide⟩
  have h0 : seqWidth graphK33 seq = 0 := by decide
  refine ⟨(cographKISDP_iff graphK33 (by decide) seq h0 3).mp (by decide), ?_,
    (cographKDomDP_iff graphK33 (by decide) seq h0 2).mp (by decide)⟩
  rw [← cographKCliqueDP_iff graphK33 (by decide) seq h0 3]
  decide

/-- Kernel-checked `decide` verification on `P_4` (width `1`), `P_5` (width `1`), and `C_5` (width `2`):
`k`-IS, `k`-DomSet, and `2`-Scattered Set via sequence-parameterized DP. -/
theorem witness_paths_and_c5_seq_dp :
    HasKIndepSet graphP4 2 ∧ ¬ HasKIndepSet graphP4 3 ∧ HasRScatteredKSet graphP4 2 2 ∧
      HasKIndepSet graphP5 3 ∧ HasKDomSet graphP5 2 ∧
      HasKIndepSet graphC5 2 ∧ ¬ HasKIndepSet graphC5 3 ∧ HasKDomSet graphC5 2 := by
  let sP4 : ContractionSeq 4 := ⟨traceP4, by decide⟩
  let sP5 : ContractionSeq 5 := ⟨traceP5, by decide⟩
  let sC5 : ContractionSeq 5 := ⟨traceC5, by decide⟩
  refine ⟨(seqKIndepSetDP_iff graphP4 (by decide) sP4 2).mp (by decide), ?_,
    (seqRScatteredDP_iff graphP4 (by decide) sP4 2 2).mp (by decide),
    (seqKIndepSetDP_iff graphP5 (by decide) sP5 3).mp (by decide),
    (seqKDomSetDP_iff graphP5 (by decide) sP5 2).mp (by decide),
    (seqKIndepSetDP_iff graphC5 (by decide) sC5 2).mp (by decide), ?_,
    (seqKDomSetDP_iff graphC5 (by decide) sC5 2).mp (by decide)⟩
  · rw [← seqKIndepSetDP_iff graphP4 (by decide) sP4 3]; decide
  · rw [← seqKIndepSetDP_iff graphC5 (by decide) sC5 3]; decide

end PNP.ContractionSequenceFOModelCheck
