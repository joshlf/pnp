/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.TreeCPDensityCore

/-!
# Unconditional Exponential Separations `TreeCP ⊊_p DAG-CP` and `TreeCP ⋈_p DAGRes`

This module completes the query-to-real-communication lifting proof and derives the unconditional
exponential separations of tree-like Cutting Planes (`TreeCP`) from DAG Cutting Planes (`DAG-CP`)
and DAG Resolution (`DAGRes`):

1. **Isolated-Factor Vanishing & Exponential Collision Generating Bound:**
   - Defines `HasIsolated ts`, proves `iSum_prodW_eq_zero_of_hasIsolated`, and shows via an
     elementary constructive `hitCount` + `freshList` decomposition that every non-isolated
     `r`-tuple satisfies `ts.length ≤ 2 * totColl [] ts` (`two_totColl_ge_of_not_isolated`).
   - Proves the pure-integer sublist overlap bound (`pow_overlap_le_sublists`), single-step
     `M`-density overlap expectation bound (`oneStep_exp_overlap`), and `r`-step collision
     generating bound `natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) ≤ 2 * U.length ^ r`
     (`sum_pow_coll_le`).
2. **Pure-Integer `r`-th Central Moment Projection Lemma & Real-Protocol Depth Lower Bound:**
   - Establishes `realProtocol_projection_lemma` using only exact integer `r`-th moments
     (no real numbers, no entropy, no logarithms, no Fourier analysis).
   - Combines `realProtocol_rectangle_split`, `densityCarveAux_spec`, `advBatch_spec`, and
     `pebPyrCNF_no_short_dt` to prove `h - 1 ≤ P.depth` for every `RealProtocol` solving the
     falsified-clause search problem of `pebIndCNF h (128 * tri h) ^ 5` (`pebIndCNF_realProtocol_depth_lb`).
3. **Unconditional Separations `TreeCP ⊊_p DAG-CP` and `TreeCP ⋈_p DAGRes`:**
   - Compiles any `TreeCPProof (pebIndCNF h m)` through `treeCP_to_thresholdDT` and
     `thresholdDT_to_realProtocol` to obtain the exponential lower bound
     `2 ^ ((h - 8) / 2) ≤ π.size` (`pebIndCNF_treeCP_exp_lower_bound`).
   - Contrasts this with the polynomial refutations `pebIndCNF_dagRes_poly` and
     `pebIndCNF_cp_poly` to prove `treeCP_cannot_p_simulate_dagRes`,
     `treeCP_cannot_p_simulate_dagCP`, `treeCP_strictly_p_dominated_by_dagCP` (`TreeCP ⊊_p DAG-CP`),
     and `treeCP_incomparable_dagRes` (`TreeCP ⋈_p DAGRes`).

Prior-art attribution: builds on the Cutting Planes and resolution modules in `pnp` while
acknowledging prior Cutting Planes formalizations in `cslib-frontier`
(`Logics/Propositional/CuttingPlanes/*`, `Logics/Propositional/ParitySystem/*`),
`bernborgess/lean-cutting-planes`, and `open-goat/pequalnp-proofs` (`L107`).
-/

namespace PNP.TreeCPVsDAGCP

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.PudlakRealMonotoneCore
open PNP.TreeCPCommunicationCore
open PNP.TreeCPDensityCore

/-! ## Section 1: Isolated Factors & Exponential Collision Generating Bound -/

/-- A tuple `ts` of tagged Alice inputs has an *isolated* coordinate if some entry `u₀` has its
queried `(vertex, pointer)` pairs completely disjoint from every other entry of `ts`. -/
def HasIsolated {N m : Nat} (ts : List (TaggedX N m)) : Prop :=
  ∃ (pre post : List (TaggedX N m)) (u₀ : TaggedX N m),
    ts = pre ++ u₀ :: post ∧ ∀ u ∈ pre ++ post, ∀ p ∈ u₀.pairs, p ∉ u.pairs

private theorem iProd_append (a b : List Int) :
    iProd (a ++ b) = iProd a * iProd b := by
  induction a with
  | nil => simp [iProd]
  | cons x xs ih =>
      simp only [List.cons_append, iProd, List.foldr_cons] at ih ⊢
      rw [ih, Int.mul_assoc]

private theorem iProd_extract (pre post : List Int) (x : Int) :
    iProd (pre ++ x :: post) = x * iProd (pre ++ post) := by
  rw [iProd_append, iProd_append]
  simp only [iProd, List.foldr_cons]
  ac_rfl

/-- Every tuple with an isolated factor has exact zero expectation over `yFiber I α ρ`. -/
theorem iSum_prodW_eq_zero_of_hasIsolated {N m : Nat} (I : List (Fin N)) (α : XDom N m)
    (ρ : Fin N → Bool) (ts : List (TaggedX N m))
    (hiso : HasIsolated ts) (hall : ∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I) :
    iSum (yFiber I α ρ) (fun y => iProd (ts.map fun u => u.W y)) = 0 := by
  obtain ⟨pre, post, u₀, rfl, hdisj⟩ := hiso
  have hu₀_mem : u₀ ∈ pre ++ u₀ :: post := List.mem_append_right pre List.mem_cons_self
  obtain ⟨hu₀_nd, hu₀_fr⟩ := hall u₀ hu₀_mem
  have hrest_all : ∀ u ∈ pre ++ post,
      u.K.Nodup ∧ (∀ v ∈ u.K, v ∉ I) ∧ ∀ p ∈ u₀.pairs, p ∉ u.pairs := by
    intro u hu
    have hmem : u ∈ pre ++ u₀ :: post := by
      rcases List.mem_append.mp hu with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem u₀ h2)
    obtain ⟨h1, h2⟩ := hall u hmem
    exact ⟨h1, h2, hdisj u hu⟩
  have hzero := iSum_isolated_eq_zero I α ρ u₀ hu₀_nd hu₀_fr (pre ++ post) []
    List.nodup_nil (fun _ h => by cases h) (fun _ _ h => by cases h) hrest_all
  refine (iSum_congr fun y _ => ?_).trans hzero
  have hbase : yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y = true := rfl
  simp only [hbase, ↓reduceIte, Int.one_mul, List.map_append, List.map_cons]
  exact iProd_extract (pre.map fun u => u.W y) (post.map fun u => u.W y) (u₀.W y)

/-- List of all overlapping `(vertex, pointer)` keys encountered sequentially along `ts`. -/
private def collKeys {N m : Nat} (seen : List (Fin N × Fin m)) :
    List (TaggedX N m) → List (Fin N × Fin m)
  | [] => []
  | u :: us => (u.pairs.filter fun p => decide (p ∈ seen)) ++ collKeys (mergeKeys seen u.pairs) us

private theorem overlapCount_eq_filter_len {N m : Nat} (seen ps : List (Fin N × Fin m)) :
    overlapCount seen ps = (ps.filter fun p => decide (p ∈ seen)).length := by
  dsimp only [overlapCount]
  congr 1
  refine List.filter_congr fun p _ => ?_
  by_cases h : p ∈ seen <;> simp [h]

private theorem collKeys_length {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      (collKeys seen ts).length = totColl seen ts
  | [], _ => rfl
  | u :: us, seen => by
      simp only [collKeys, totColl, List.length_append, collKeys_length us,
        overlapCount_eq_filter_len]

private theorem mem_collKeys_of_seen_and_mem {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)) (p : Fin N × Fin m),
      p ∈ seen → (∃ u ∈ ts, p ∈ u.pairs) → p ∈ collKeys seen ts
  | [], _, _, _, ⟨_, h, _⟩ => by cases h
  | u :: us, seen, p, hseen, ⟨w, hw, hpw⟩ => by
      dsimp only [collKeys]
      by_cases hpu : p ∈ u.pairs
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hpu, decide_eq_true hseen⟩)
      · rcases List.mem_cons.mp hw with rfl | hws
        · exact False.elim (hpu hpw)
        · exact List.mem_append_right _
            (mem_collKeys_of_seen_and_mem us (mergeKeys seen u.pairs) p
              (mem_mergeKeys_iff.mpr (Or.inl hseen)) ⟨w, hws, hpw⟩)

/-- Number of steps in `ts` that collide with an already-seen key. -/
private def hitCount {N m : Nat} (seen : List (Fin N × Fin m)) : List (TaggedX N m) → Nat
  | [] => 0
  | u :: us =>
      (if overlapCount seen u.pairs > 0 then 1 else 0) + hitCount (mergeKeys seen u.pairs) us

private theorem hitCount_le_totColl {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      hitCount seen ts ≤ totColl seen ts
  | [], _ => Nat.le_refl 0
  | u :: us, seen => by
      dsimp only [hitCount, totColl]
      have ih := hitCount_le_totColl us (mergeKeys seen u.pairs)
      by_cases h : overlapCount seen u.pairs > 0
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte, Nat.zero_add]; omega

/-- Constructive list of distinct fresh keys, one from each non-hitting step `u` that shares a key
with a later entry in `us`. -/
private def freshList {N m : Nat} (seen : List (Fin N × Fin m)) :
    List (TaggedX N m) → List (Fin N × Fin m)
  | [] => []
  | u :: us =>
      if overlapCount seen u.pairs = 0 then
        match u.pairs.filter fun p => decide (us.any fun w => decide (p ∈ w.pairs)) with
        | [] => freshList (mergeKeys seen u.pairs) us
        | p :: _ => p :: freshList (mergeKeys seen u.pairs) us
      else freshList (mergeKeys seen u.pairs) us

private theorem freshList_spec {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      (freshList seen ts).Nodup ∧
      (∀ q ∈ freshList seen ts, q ∉ seen) ∧
      (∀ q ∈ freshList seen ts, q ∈ collKeys seen ts)
  | [], _ => ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | u :: us, seen => by
      obtain ⟨hnd, hnot, hcoll⟩ := freshList_spec us (mergeKeys seen u.pairs)
      dsimp only [freshList]
      by_cases h0 : overlapCount seen u.pairs = 0
      · simp only [h0, ↓reduceIte]
        have hdisj : ∀ p ∈ u.pairs, p ∉ seen := by
          intro p hpu hps
          have hmem : p ∈ u.pairs.filter fun q => decide (q ∈ seen) :=
            List.mem_filter.mpr ⟨hpu, decide_eq_true hps⟩
          have hpos : 0 < overlapCount seen u.pairs := by
            rw [overlapCount_eq_filter_len]; exact List.length_pos_of_mem hmem
          omega
        cases hf : u.pairs.filter fun p => decide (us.any fun w => decide (p ∈ w.pairs)) with
        | nil =>
            refine ⟨hnd, fun q hq hs => hnot q hq (mem_mergeKeys_iff.mpr (Or.inl hs)),
              fun q hq => List.mem_append_right _ (hcoll q hq)⟩
        | cons p ps =>
            have hpm : p ∈ u.pairs.filter fun p => decide (us.any fun w => decide (p ∈ w.pairs)) := by
              rw [hf]; exact List.mem_cons_self
            obtain ⟨hpu, hlater⟩ := List.mem_filter.mp hpm
            obtain ⟨w, hw, hpw⟩ := List.any_eq_true.mp (of_decide_eq_true hlater)
            have hpw' : p ∈ w.pairs := of_decide_eq_true hpw
            have hp_not_rest : p ∉ freshList (mergeKeys seen u.pairs) us := fun hm =>
              hnot p hm (mem_mergeKeys_iff.mpr (Or.inr hpu))
            refine ⟨List.nodup_cons.mpr ⟨hp_not_rest, hnd⟩, fun q hq => ?_, fun q hq => ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hqr
              · exact hdisj q hpu
              · exact fun hs => hnot q hqr (mem_mergeKeys_iff.mpr (Or.inl hs))
            · rcases List.mem_cons.mp hq with rfl | hqr
              · exact List.mem_append_right _
                  (mem_collKeys_of_seen_and_mem us (mergeKeys seen u.pairs) q
                    (mem_mergeKeys_iff.mpr (Or.inr hpu)) ⟨w, hw, hpw'⟩)
              · exact List.mem_append_right _ (hcoll q hqr)
      · simp only [h0, ↓reduceIte]
        refine ⟨hnd, fun q hq hs => hnot q hq (mem_mergeKeys_iff.mpr (Or.inl hs)),
          fun q hq => List.mem_append_right _ (hcoll q hq)⟩

private theorem hitCount_add_freshList_eq {N m : Nat} :
    ∀ (ts : List (TaggedX N m)) (seen : List (Fin N × Fin m)),
      (∀ (pre post : List (TaggedX N m)) (u : TaggedX N m),
        ts = pre ++ u :: post →
        ∃ p ∈ u.pairs, p ∈ seen ∨ ∃ w ∈ pre ++ post, p ∈ w.pairs) →
      hitCount seen ts + (freshList seen ts).length = ts.length
  | [], _, _ => rfl
  | u :: us, seen, hno => by
      have hrec : hitCount (mergeKeys seen u.pairs) us +
          (freshList (mergeKeys seen u.pairs) us).length = us.length := by
        refine hitCount_add_freshList_eq us (mergeKeys seen u.pairs) fun pre post w heq => ?_
        have hfull : u :: us = (u :: pre) ++ w :: post := by rw [List.cons_append, heq]
        obtain ⟨p, hpw, hp_or⟩ := hno (u :: pre) post w hfull
        refine ⟨p, hpw, ?_⟩
        rcases hp_or with hps | ⟨z, hz, hpz⟩
        · exact Or.inl (mem_mergeKeys_iff.mpr (Or.inl hps))
        · rcases List.mem_cons.mp (List.cons_append ▸ hz) with rfl | hz'
          · exact Or.inl (mem_mergeKeys_iff.mpr (Or.inr hpz))
          · exact Or.inr ⟨z, hz', hpz⟩
      dsimp only [hitCount, freshList, List.length_cons]
      by_cases h0 : overlapCount seen u.pairs = 0
      · simp only [h0, ↓reduceIte]
        have hif0 : (if 0 > 0 then 1 else 0) = 0 := rfl
        rw [hif0, Nat.zero_add]
        obtain ⟨p, hpu, hp_or⟩ := hno [] us u rfl
        have hlater : ∃ w ∈ us, p ∈ w.pairs := by
          rcases hp_or with hps | ⟨w, hw, hpw⟩
          · have hmem : p ∈ u.pairs.filter fun q => decide (q ∈ seen) :=
              List.mem_filter.mpr ⟨hpu, decide_eq_true hps⟩
            have hpos : 0 < overlapCount seen u.pairs := by
              rw [overlapCount_eq_filter_len]; exact List.length_pos_of_mem hmem
            omega
          · exact ⟨w, hw, hpw⟩
        obtain ⟨w, hw, hpw⟩ := hlater
        have hpm : p ∈ u.pairs.filter fun q => decide (us.any fun z => decide (q ∈ z.pairs)) :=
          List.mem_filter.mpr ⟨hpu, decide_eq_true (List.any_eq_true.mpr ⟨w, hw, decide_eq_true hpw⟩)⟩
        cases hf : u.pairs.filter fun q => decide (us.any fun z => decide (q ∈ z.pairs)) with
        | nil => rw [hf] at hpm; cases hpm
        | cons q qs => simp only [List.length_cons]; omega
      · have hgt : overlapCount seen u.pairs > 0 := by omega
        simp only [h0, hgt, ↓reduceIte]; omega

/-- **Non-Isolated Collision Lower Bound (`[propext, Quot.sound]`):**
If a tuple `ts` has no isolated factor, then `ts.length ≤ 2 * totColl [] ts`. -/
theorem two_totColl_ge_of_not_isolated {N m : Nat} (ts : List (TaggedX N m))
    (hni : ¬ HasIsolated ts) :
    ts.length ≤ 2 * totColl [] ts := by
  have hno : ∀ (pre post : List (TaggedX N m)) (u : TaggedX N m),
      ts = pre ++ u :: post →
      ∃ p ∈ u.pairs, p ∈ ([] : List (Fin N × Fin m)) ∨ ∃ w ∈ pre ++ post, p ∈ w.pairs := by
    intro pre post u heq
    by_contra hall
    apply hni
    refine ⟨pre, post, u, heq, fun w hw p hpu hpw => ?_⟩
    exact hall ⟨p, hpu, Or.inr ⟨w, hw, hpw⟩⟩
  have hsum := hitCount_add_freshList_eq ts [] hno
  have hhit := hitCount_le_totColl ts []
  obtain ⟨hf_nd, _, hf_sub⟩ := freshList_spec ts []
  have hfresh : (freshList [] ts).length ≤ totColl [] ts := by
    rw [← collKeys_length ts []]
    exact list_nodup_len_le_of_sub (freshList [] ts) (collKeys [] ts) hf_nd hf_sub
  omega

private theorem filter_mem_listSublists {α : Type} (p : α → Bool) :
    ∀ L : List α, L.filter p ∈ listSublists L
  | [] => List.mem_cons_self
  | x :: xs => by
      dsimp only [listSublists]
      cases hp : p x with
      | false =>
          rw [List.filter_cons, hp]
          exact List.mem_append_left _ (filter_mem_listSublists p xs)
      | true =>
          rw [List.filter_cons, hp]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨xs.filter p, filter_mem_listSublists p xs, rfl⟩)

private theorem natSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      change f y + natSum ys f = g y + natSum ys g
      rw [h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem y hz))]

private theorem natSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      change f (g y) + natSum (ys.map g) f = f (g y) + natSum ys (fun x => f (g x))
      rw [ih]

private theorem le_natSum_of_mem {α : Type} {f : α → Nat} :
    ∀ {L : List α} {x : α}, x ∈ L → f x ≤ natSum L f
  | [], _, h => by cases h
  | y :: ys, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hys
      · change f x ≤ f x + natSum ys f; omega
      · have ih := le_natSum_of_mem hys (f := f)
        change f x ≤ f y + natSum ys f; omega

/-- Pure-integer sublist bound on `C ^ overlapCount seen ps` for duplicate-free key lists. -/
theorem pow_overlap_le_sublists {α : Type} [DecidableEq α] (seen ps : List α)
    (hsnd : seen.Nodup) (hpnd : ps.Nodup) (C : Nat) :
    C ^ overlapCount seen ps ≤
      natSum (listSublists seen)
        (fun S => if S.all (fun p => decide (p ∈ ps)) then C ^ S.length else 0) := by
  let S₀ := seen.filter fun p => decide (p ∈ ps)
  have hS₀_mem : S₀ ∈ listSublists seen := filter_mem_listSublists _ seen
  have hS₀_all : S₀.all (fun p => decide (p ∈ ps)) = true :=
    List.all_eq_true.mpr fun p hp => (List.mem_filter.mp hp).2
  have hS₀_len : S₀.length = overlapCount seen ps := by
    dsimp only [S₀, overlapCount]
    have hperm : (seen.filter fun p => decide (p ∈ ps)).Perm (ps.filter fun p => decide (p ∈ seen)) := by
      refine (List.perm_ext_iff_of_nodup (hsnd.filter _) (hpnd.filter _)).mpr fun p => ?_
      simp only [List.mem_filter, decide_eq_true_eq, And.comm]
    exact hperm.length_eq
  have hle := le_natSum_of_mem hS₀_mem
    (f := fun S => if S.all (fun p => decide (p ∈ ps)) then C ^ S.length else 0)
  rw [hS₀_all, hS₀_len] at hle
  simpa using hle

private theorem listSublists_len_le {α : Type} :
    ∀ (L S : List α), S ∈ listSublists L → S.length ≤ L.length
  | [], S, hS => by
      rcases List.mem_singleton.mp hS with rfl; exact Nat.le_refl 0
  | x :: xs, S, hS => by
      dsimp only [listSublists] at hS
      rcases List.mem_append.mp hS with h1 | h2
      · have := listSublists_len_le xs S h1
        simp only [List.length_cons]; omega
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h2
        have := listSublists_len_le xs T hT
        simp only [List.length_cons]; omega

private theorem listSublists_head_nil {α : Type} :
    ∀ L : List α, ∃ rest : List (List α), listSublists L = [] :: rest
  | [] => ⟨[], rfl⟩
  | x :: xs => by
      obtain ⟨rest, hrest⟩ := listSublists_head_nil xs
      exact ⟨rest ++ (listSublists xs).map (x :: ·), by
        dsimp only [listSublists]; rw [hrest, List.cons_append]⟩

private theorem listSublists_binom {α : Type} (a b : Nat) :
    ∀ L : List α,
      natSum (listSublists L) (fun S => a ^ S.length * b ^ (L.length - S.length)) =
        (b + a) ^ L.length
  | [] => by simp [listSublists, natSum]
  | x :: xs => by
      dsimp only [listSublists]
      rw [natSum_append]
      have h1 : natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          b * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left]
        refine natSum_congr fun S hS => ?_
        have hle := listSublists_len_le xs S hS
        have hsub : (x :: xs).length - S.length = (xs.length - S.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hsub, Nat.pow_succ]; ac_rfl
      have h2 : natSum ((listSublists xs).map (x :: ·))
            (fun S => a ^ S.length * b ^ ((x :: xs).length - S.length)) =
          a * natSum (listSublists xs)
            (fun S => a ^ S.length * b ^ (xs.length - S.length)) := by
        rw [← natSum_mul_left, natSum_map]
        refine natSum_congr fun S _ => ?_
        simp only [List.length_cons, Nat.add_sub_add_right, Nat.pow_succ]
        rw [Nat.mul_comm _ a, Nat.mul_assoc]
      rw [h1, h2, listSublists_binom a b xs, ← Nat.add_mul, List.length_cons, Nat.pow_succ,
        Nat.mul_comm]

private theorem natSum_filter_const {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    natSum l (fun x => if p x then c else 0) = (l.filter p).length * c := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons, List.filter_cons] at ih ⊢
      cases p x with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
          omega

/-- **Single-Step `M`-Density Overlap Expectation Bound (`[propext, Quot.sound]`):**
For an `M`-dense Alice set `A` on `J` and a tagged subset `U` with `8 * U.length ≥ A.length`,
every key set `seen` with `2 * r * 16 * seen.length * 2048 ≤ M ^ 4` satisfies
`(2 * r) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs) ≤ (2 * r + 1) * U.length`. -/
theorem oneStep_exp_overlap {N m : Nat} (A : List (XDom N m)) (J : List (Fin N)) (M r : Nat)
    (U : List (TaggedX N m)) (seen : List (Fin N × Fin m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hseen_nd : seen.Nodup)
    (hMbound : 2 * r * 16 * seen.length * 2048 ≤ M ^ 4) :
    (2 * r) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs) ≤
      (2 * r + 1) * U.length := by
  have hstep1 : natSum U (fun u => 2048 ^ overlapCount seen u.pairs) ≤
      natSum (listSublists seen) (fun S =>
        (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 2048 ^ S.length) := by
    calc natSum U (fun u => 2048 ^ overlapCount seen u.pairs)
        ≤ natSum U (fun u => natSum (listSublists seen) fun S =>
            if S.all (fun p => decide (p ∈ u.pairs)) then 2048 ^ S.length else 0) :=
          natSum_le_natSum fun u hu => by
            have hpow := pow_overlap_le_sublists seen u.pairs hseen_nd
              ((hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1) 2048
            refine Nat.le_trans hpow (Nat.le_of_eq (natSum_congr fun S _ => ?_))
            have hall_eq : ∀ L : List (Fin N × Fin m),
                (L.all fun p => @decide (p ∈ u.pairs)
                  (@List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ p u.pairs)) =
                (L.all fun p => decide (p ∈ u.pairs)) := by
              intro L
              induction L with
              | nil => rfl
              | cons q qs ih =>
                  simp only [List.all_cons, ih]
                  by_cases hq : q ∈ u.pairs <;> simp [hq]
            rw [hall_eq S]
      _ = natSum (listSublists seen) (fun S =>
            natSum U fun u => if S.all (fun p => decide (p ∈ u.pairs)) then 2048 ^ S.length else 0) :=
          natSum_swap U (listSublists seen) _
      _ ≤ natSum (listSublists seen) (fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 2048 ^ S.length) :=
          natSum_le_natSum fun S _ => by rw [natSum_filter_const]
  obtain ⟨rest, hrest⟩ := listSublists_head_nil seen
  have hrest_sub : ∀ S ∈ rest, S ∈ listSublists seen := fun S hS => by
    rw [hrest]; exact List.mem_cons_of_mem [] hS
  have hS_bound : ∀ S ∈ listSublists seen, S ≠ [] →
      (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * M ^ (4 * S.length) ≤
        8 * U.length := by
    intro S hS hSne
    let US := U.filter fun u => S.all fun p => decide (p ∈ u.pairs)
    by_cases hUS0 : US.length = 0
    · change US.length * M ^ (4 * S.length) ≤ 8 * U.length
      rw [hUS0, Nat.zero_mul]; exact Nat.zero_le _
    · have hpos : 0 < US.length := Nat.pos_of_ne_zero hUS0
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hu₀U, hu₀all⟩ := List.mem_filter.mp hu₀
      have hSnd : S.Nodup := (listSublists_nodup_sub seen hseen_nd S hS).1
      let KS := S.map Prod.fst
      have hKS_ne : KS ≠ [] := fun h => by
        have := congrArg List.length h; simp [KS] at this; exact hSne this
      have hKS_len : KS.length = S.length := List.length_map _
      have hKS_sub : ∀ v ∈ KS, v ∈ J := by
        intro v hv
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, hwK, hweq⟩ := List.mem_map.mp hp_u₀
        have hwv : w = p.1 := congrArg Prod.fst hweq
        rw [← hwv]; exact (hUK u₀ hu₀U).2 w hwK
      have hS_val : ∀ p ∈ S, p.2 = u₀.x p.1 := by
        intro p hpS
        have hp_u₀ : p ∈ u₀.pairs := of_decide_eq_true (List.all_eq_true.mp hu₀all p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hp_u₀
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        rw [← h1, ← h2]
      have hKS_nd : KS.Nodup := by
        have haux : ∀ (L : List (Fin N × Fin m)), L.Nodup →
            (∀ p ∈ L, p.2 = u₀.x p.1) → (L.map Prod.fst).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons p ps ih =>
              intro hnd hval
              obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_,
                ih hps_nd (fun q hq => hval q (List.mem_cons_of_mem p hq))⟩
              obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
              have hq2 := hval q (List.mem_cons_of_mem p hq)
              have hp2 := hval p List.mem_cons_self
              have hpq : p = q := Prod.ext hqp.symm (by rw [hp2, hq2, hqp])
              exact hp_not (hpq ▸ hq)
        exact haux S hSnd hS_val
      have hUS_nd : (US.map TaggedX.x).Nodup := hUx_nd.sublist ((List.filter_sublist).map TaggedX.x)
      have hUS_sub : ∀ x ∈ US.map TaggedX.x, x ∈ A.filter (xAgree KS u₀.x) := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨huU, huall⟩ := List.mem_filter.mp hu
        refine List.mem_filter.mpr ⟨hUx_sub u huU, List.all_eq_true.mpr fun v hv => ?_⟩
        obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hv
        have hpu : p ∈ u.pairs := of_decide_eq_true (List.all_eq_true.mp huall p hpS)
        obtain ⟨w, _, hweq⟩ := List.mem_map.mp hpu
        obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
        have hux : u.x p.1 = p.2 := by rw [← h1, h2]
        rw [hux, hS_val p hpS]; exact beq_self_eq_true _
      have hlen_le : US.length ≤ (A.filter (xAgree KS u₀.x)).length := by
        have h := list_nodup_len_le_of_sub (US.map TaggedX.x) (A.filter (xAgree KS u₀.x))
          hUS_nd hUS_sub
        rw [List.length_map] at h; exact h
      have hdens := hMd KS hKS_ne hKS_nd hKS_sub u₀.x
      rw [hKS_len] at hdens
      exact Nat.le_trans (Nat.mul_le_mul_right _ hlen_le) (Nat.le_trans hdens hU_big)
  have hMpos : 0 < M ^ (4 * seen.length) := Nat.pow_pos (by omega)
  have hscaled : M ^ (4 * seen.length) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs) ≤
      M ^ (4 * seen.length) * U.length +
      8 * U.length * natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) := by
    have hmul1 := Nat.mul_le_mul_left (M ^ (4 * seen.length)) hstep1
    rw [hrest] at hmul1
    change M ^ (4 * seen.length) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs) ≤
      M ^ (4 * seen.length) *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
            2048 ^ ([] : List (Fin N × Fin m)).length +
          natSum rest fun S =>
            (U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 2048 ^ S.length) at hmul1
    rw [Nat.mul_add] at hmul1
    have hhead : M ^ (4 * seen.length) *
        ((U.filter fun u => ([] : List (Fin N × Fin m)).all fun p => decide (p ∈ u.pairs)).length *
          2048 ^ ([] : List (Fin N × Fin m)).length) = M ^ (4 * seen.length) * U.length := by
      simp
    rw [hhead] at hmul1
    refine Nat.le_trans hmul1 (Nat.add_le_add_left ?_ _)
    rw [← natSum_mul_left, ← natSum_mul_left]
    refine natSum_le_natSum fun S hS => ?_
    have hS_in : S ∈ listSublists seen := hrest_sub S hS
    have hS_le : S.length ≤ seen.length := listSublists_len_le seen S hS_in
    have hM_split : M ^ (4 * seen.length) = M ^ (4 * S.length) * (M ^ 4) ^ (seen.length - S.length) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    by_cases hSnil : S = []
    · subst hSnil
      simp only [List.all_nil, List.filter_true, List.length_nil, Nat.pow_zero, Nat.mul_one,
        Nat.sub_zero, Nat.one_mul, ← Nat.pow_mul]
      have : 1 ≤ 8 := by decide
      calc M ^ (4 * seen.length) * U.length
          = 1 * (U.length * M ^ (4 * seen.length)) := by ac_rfl
        _ ≤ 8 * (U.length * M ^ (4 * seen.length)) := Nat.mul_le_mul_right _ this
        _ = 8 * U.length * M ^ (4 * seen.length) := by ac_rfl
    · have hSb := hS_bound S hS_in hSnil
      rw [hM_split]
      calc M ^ (4 * S.length) * (M ^ 4) ^ (seen.length - S.length) *
            ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * 2048 ^ S.length)
          = ((U.filter fun u => S.all fun p => decide (p ∈ u.pairs)).length * M ^ (4 * S.length)) *
            (2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) := by ac_rfl
        _ ≤ (8 * U.length) * (2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) :=
            Nat.mul_le_mul_right _ hSb
  have hbinom := listSublists_binom 2048 (M ^ 4) seen
  rw [hrest] at hbinom
  have hbinom' : (M ^ 4) ^ seen.length +
      natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) =
      (M ^ 4 + 2048) ^ seen.length := by
    change 2048 ^ ([] : List (Fin N × Fin m)).length *
        (M ^ 4) ^ (seen.length - ([] : List (Fin N × Fin m)).length) +
      natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) =
      (M ^ 4 + 2048) ^ seen.length at hbinom
    simpa using hbinom
  have hbern : (M ^ 4 + 2048) ^ seen.length ≤
      (M ^ 4) ^ seen.length + 2 * seen.length * 2048 * (M ^ 4) ^ (seen.length - 1) := by
    refine bernoulli_upper seen.length 2048 (M ^ 4) ?_
    have h1 : 2 * seen.length * 2048 ≤ 2 * r * 16 * seen.length * 2048 := by
      have : 1 ≤ r * 16 := by omega
      calc 2 * seen.length * 2048 = 1 * (2 * seen.length * 2048) := (Nat.one_mul _).symm
        _ ≤ (r * 16) * (2 * seen.length * 2048) := Nat.mul_le_mul_right _ this
        _ = 2 * r * 16 * seen.length * 2048 := by ac_rfl
    exact Nat.le_trans h1 hMbound
  have hrest_le : natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) ≤
      2 * seen.length * 2048 * (M ^ 4) ^ (seen.length - 1) := by omega
  have hMpow_eq : (M ^ 4) ^ seen.length = M ^ (4 * seen.length) := (Nat.pow_mul M 4 seen.length).symm
  have htail : (2 * r) * (8 * U.length *
      natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length))) ≤
      M ^ (4 * seen.length) * U.length := by
    by_cases hlen0 : seen.length = 0
    · have h0 : natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)) = 0 := by
        rw [hlen0] at hrest_le ⊢
        simp only [Nat.mul_zero, Nat.zero_mul] at hrest_le
        exact Nat.eq_zero_of_le_zero hrest_le
      rw [h0, Nat.mul_zero, Nat.mul_zero]; exact Nat.zero_le _
    · have hpos : 1 ≤ seen.length := Nat.pos_of_ne_zero hlen0
      have hpow_succ : M ^ (4 * seen.length) = M ^ 4 * (M ^ 4) ^ (seen.length - 1) := by
        have h1 : seen.length = (seen.length - 1) + 1 := by omega
        rw [← hMpow_eq]
        conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
      have h16 : 8 * 2 = 16 := rfl
      calc (2 * r) * (8 * U.length *
            natSum rest (fun S => 2048 ^ S.length * (M ^ 4) ^ (seen.length - S.length)))
          ≤ (2 * r) * (8 * U.length * (2 * seen.length * 2048 * (M ^ 4) ^ (seen.length - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest_le)
        _ = (2 * r * (8 * 2) * seen.length * 2048) * ((M ^ 4) ^ (seen.length - 1) * U.length) := by
            ac_rfl
        _ = (2 * r * 16 * seen.length * 2048) * ((M ^ 4) ^ (seen.length - 1) * U.length) := by
            rw [h16]
        _ ≤ M ^ 4 * ((M ^ 4) ^ (seen.length - 1) * U.length) := Nat.mul_le_mul_right _ hMbound
        _ = (M ^ 4 * (M ^ 4) ^ (seen.length - 1)) * U.length := by ac_rfl
        _ = M ^ (4 * seen.length) * U.length := by rw [← hpow_succ]
  have hcomb : M ^ (4 * seen.length) * ((2 * r) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs)) ≤
      M ^ (4 * seen.length) * ((2 * r + 1) * U.length) := by
    have h1 := Nat.mul_le_mul_left (2 * r) hscaled
    rw [Nat.mul_add] at h1
    have h2 : M ^ (4 * seen.length) * ((2 * r) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs)) =
        (2 * r) * (M ^ (4 * seen.length) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs)) := by
      ac_rfl
    have h3 : (2 * r) * (M ^ (4 * seen.length) * U.length) + M ^ (4 * seen.length) * U.length =
        M ^ (4 * seen.length) * ((2 * r + 1) * U.length) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; ac_rfl
    rw [h2, ← h3]
    exact Nat.le_trans h1 (Nat.add_le_add_left htail _)
  exact Nat.le_of_mul_le_mul_left hcomb hMpos

private theorem natSum_flatMap_cons_tuples {α : Type} (U : List α) (ls : List (List α))
    (f : List α → Nat) :
    natSum (U.flatMap fun u => ls.map (u :: ·)) f =
      natSum U (fun u => natSum ls (fun ts => f (u :: ts))) := by
  induction U with
  | nil => rfl
  | cons u us ih =>
      rw [List.flatMap_cons, natSum_append, natSum_map, ih]; rfl

private theorem sum_pow_coll_aux {N m : Nat} (A : List (XDom N m)) (J : List (Fin N)) (M r : Nat)
    (U : List (TaggedX N m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : 2 * r * 16 * (r * N) * 2048 ≤ M ^ 4) :
    ∀ (k : Nat) (seen : List (Fin N × Fin m)),
      seen.Nodup → seen.length + k * N ≤ r * N →
      (2 * r) ^ k * natSum (allTuples k U) (fun ts => 2048 ^ totColl seen ts) ≤
        (2 * r + 1) ^ k * U.length ^ k
  | 0, _, _, _ => by simp [allTuples, natSum, totColl]
  | k + 1, seen, hseen_nd, hseen_len => by
      dsimp only [allTuples]
      rw [natSum_flatMap_cons_tuples]
      have hinner : ∀ u ∈ U,
          (2 * r) ^ k * natSum (allTuples k U) (fun ts => 2048 ^ totColl seen (u :: ts)) ≤
            2048 ^ overlapCount seen u.pairs * ((2 * r + 1) ^ k * U.length ^ k) := by
        intro u hu
        have hu_pnd : u.pairs.Nodup := (hUK u hu).1.map fun _ _ h => (Prod.mk.inj h).1
        have hlen_u : u.pairs.length ≤ N := by
          dsimp only [TaggedX.pairs]; rw [List.length_map]
          have := list_nodup_len_le_of_sub u.K (List.finRange N) (hUK u hu).1
            (fun v _ => List.mem_finRange v)
          rwa [List.length_finRange] at this
        have hseen'_len : (mergeKeys seen u.pairs).length + k * N ≤ r * N := by
          have hm := mergeKeys_length_add_overlap seen u.pairs
          have hk : (k + 1) * N = k * N + N := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hrec := sum_pow_coll_aux A J M r U hM1 hr1 hMd hUx_nd hUx_sub hU_big hUK hMbound
          k (mergeKeys seen u.pairs) (mergeKeys_nodup hseen_nd hu_pnd) hseen'_len
        have hfac : natSum (allTuples k U) (fun ts => 2048 ^ totColl seen (u :: ts)) =
            2048 ^ overlapCount seen u.pairs *
              natSum (allTuples k U) (fun ts => 2048 ^ totColl (mergeKeys seen u.pairs) ts) := by
          rw [← natSum_mul_left]
          exact natSum_congr fun ts _ => by dsimp only [totColl]; rw [Nat.pow_add]
        rw [hfac]
        calc (2 * r) ^ k * (2048 ^ overlapCount seen u.pairs *
                natSum (allTuples k U) (fun ts => 2048 ^ totColl (mergeKeys seen u.pairs) ts))
            = 2048 ^ overlapCount seen u.pairs *
                ((2 * r) ^ k * natSum (allTuples k U) (fun ts =>
                  2048 ^ totColl (mergeKeys seen u.pairs) ts)) := by ac_rfl
          _ ≤ 2048 ^ overlapCount seen u.pairs * ((2 * r + 1) ^ k * U.length ^ k) :=
              Nat.mul_le_mul_left _ hrec
      have hM_step : 2 * r * 16 * seen.length * 2048 ≤ M ^ 4 := by
        have hle : seen.length ≤ r * N := by omega
        have hmul : 2 * r * 16 * seen.length * 2048 ≤ 2 * r * 16 * (r * N) * 2048 := by
          calc 2 * r * 16 * seen.length * 2048
              = (2 * r * 16 * 2048) * seen.length := by ac_rfl
            _ ≤ (2 * r * 16 * 2048) * (r * N) := Nat.mul_le_mul_left _ hle
            _ = 2 * r * 16 * (r * N) * 2048 := by ac_rfl
        exact Nat.le_trans hmul hMbound
      have hstep := oneStep_exp_overlap A J M r U seen hM1 hr1 hMd hUx_nd hUx_sub hU_big hUK
        hseen_nd hM_step
      have hsum_inner : (2 * r) ^ k *
            natSum U (fun u => natSum (allTuples k U) (fun ts => 2048 ^ totColl seen (u :: ts))) ≤
          natSum U (fun u => 2048 ^ overlapCount seen u.pairs) * ((2 * r + 1) ^ k * U.length ^ k) := by
        rw [← natSum_mul_left]
        have hpull : natSum U (fun u => 2048 ^ overlapCount seen u.pairs *
              ((2 * r + 1) ^ k * U.length ^ k)) =
            natSum U (fun u => 2048 ^ overlapCount seen u.pairs) * ((2 * r + 1) ^ k * U.length ^ k) := by
          symm; rw [Nat.mul_comm, ← natSum_mul_left]
          exact natSum_congr fun u _ => Nat.mul_comm _ _
        rw [← hpull]
        exact natSum_le_natSum hinner
      calc (2 * r) ^ (k + 1) *
            natSum U (fun u => natSum (allTuples k U) (fun ts => 2048 ^ totColl seen (u :: ts)))
          = (2 * r) * ((2 * r) ^ k *
            natSum U (fun u => natSum (allTuples k U) (fun ts => 2048 ^ totColl seen (u :: ts)))) := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ (2 * r) * (natSum U (fun u => 2048 ^ overlapCount seen u.pairs) *
              ((2 * r + 1) ^ k * U.length ^ k)) := Nat.mul_le_mul_left _ hsum_inner
        _ = ((2 * r) * natSum U (fun u => 2048 ^ overlapCount seen u.pairs)) *
              ((2 * r + 1) ^ k * U.length ^ k) := by ac_rfl
        _ ≤ ((2 * r + 1) * U.length) * ((2 * r + 1) ^ k * U.length ^ k) :=
            Nat.mul_le_mul_right _ hstep
        _ = (2 * r + 1) ^ (k + 1) * U.length ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl

/-- **`r`-Step Exponential Collision Generating Bound (`[propext, Quot.sound]`):**
Under `MDense A J M`, `A.length ≤ 8 * U.length`, and `2 * r * 16 * (r * N) * 2048 ≤ M ^ 4`,
`natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) ≤ 2 * U.length ^ r`. -/
theorem sum_pow_coll_le {N m : Nat} (A : List (XDom N m)) (J : List (Fin N)) (M r : Nat)
    (U : List (TaggedX N m))
    (hM1 : 1 ≤ M) (hr1 : 1 ≤ r)
    (hMd : MDense A J M)
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : 2 * r * 16 * (r * N) * 2048 ≤ M ^ 4) :
    natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) ≤ 2 * U.length ^ r := by
  have hmain := sum_pow_coll_aux A J M r U hM1 hr1 hMd hUx_nd hUx_sub hU_big hUK hMbound
    r [] List.nodup_nil (by simp)
  have hbern := bernoulli_upper r 1 (2 * r) (by omega)
  have h2r_pow : (2 * r + 1) ^ r ≤ 2 * (2 * r) ^ r := by
    cases hr : r with
    | zero => omega
    | succ r' =>
        rw [hr, Nat.succ_sub_one] at hbern
        have h1 : 2 * (r' + 1) * 1 * (2 * (r' + 1)) ^ r' = (2 * (r' + 1)) ^ (r' + 1) := by
          rw [Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
        rw [h1] at hbern
        omega
  have hcomb : (2 * r) ^ r * natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) ≤
      (2 * r) ^ r * (2 * U.length ^ r) := by
    calc (2 * r) ^ r * natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts)
        ≤ (2 * r + 1) ^ r * U.length ^ r := hmain
      _ ≤ (2 * (2 * r) ^ r) * U.length ^ r := Nat.mul_le_mul_right _ h2r_pow
      _ = (2 * r) ^ r * (2 * U.length ^ r) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))

/-! ## Section 2: Pure-Integer `r`-th Central Moment Projection Lemma & Depth Lower Bound -/

private theorem allTuples_mem_spec {α : Type} (U : List α) :
    ∀ (k : Nat) (ts : List α), ts ∈ allTuples k U → ts.length = k ∧ ∀ u ∈ ts, u ∈ U
  | 0, ts, h => by
      rcases List.mem_singleton.mp h with rfl
      exact ⟨rfl, fun _ h' => by cases h'⟩
  | k + 1, ts, h => by
      dsimp only [allTuples] at h
      obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hlen, hall⟩ := allTuples_mem_spec U k us hus
      refine ⟨by simp [hlen], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hu
      · exact hall w hws

private theorem iSum_sub_nonneg_le {α : Type} [DecidableEq α] (L S : List α) (f : α → Int)
    (hSnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ L) (hnn : ∀ x ∈ L, 0 ≤ f x) :
    iSum S f ≤ iSum L f := by
  have haux : ∀ (S L : List α), S.Nodup → (∀ x ∈ S, x ∈ L) → (∀ x ∈ L, 0 ≤ f x) →
      iSum S f ≤ iSum L f := by
    intro S
    induction S with
    | nil =>
        intro L _ _ hnnL
        have h0 : ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ iSum l f := by
          intro l hl
          induction l with
          | nil => exact Int.le_refl 0
          | cons y ys ih =>
              have h1 := hl y List.mem_cons_self
              have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem y hz))
              simp only [iSum, List.foldr_cons] at h2 ⊢; omega
        exact h0 L hnnL
    | cons a as ih =>
        intro L hnd hsubL hnnL
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        have haL : a ∈ L := hsubL a List.mem_cons_self
        have herase : iSum L f = f a + iSum (L.erase a) f := by
          clear ih ha_not has_nd hsubL hnnL hnd
          induction L with
          | nil => cases haL
          | cons y ys ihl =>
              rw [List.erase_cons]
              by_cases hay : y == a
              · have heq : y = a := eq_of_beq hay
                subst heq
                simp only [hay, ↓reduceIte]; rfl
              · simp only [hay, Bool.false_eq_true, ↓reduceIte]
                have hne : a ≠ y := fun h => hay (by rw [h]; exact beq_self_eq_true _)
                have ha_ys : a ∈ ys := by
                  rcases List.mem_cons.mp haL with rfl | h
                  · exact False.elim (hne rfl)
                  · exact h
                have hrec := ihl ha_ys
                simp only [iSum, List.foldr_cons] at hrec ⊢; omega
        have hsub' : ∀ x ∈ as, x ∈ L.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
            (hsubL x (List.mem_cons_of_mem a hx))
        have hnn' : ∀ x ∈ L.erase a, 0 ≤ f x := fun x hx => hnnL x (List.mem_of_mem_erase hx)
        have hrec := ih (L.erase a) has_nd hsub' hnn'
        rw [herase]
        change f a + iSum as f ≤ f a + iSum (L.erase a) f
        omega
  exact haux S L hSnd hsub hnn

private theorem iSum_filter_split {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    iSum L f = iSum (L.filter p) f + iSum (L.filter fun x => !p x) f := by
  induction L with
  | nil => simp [iSum]
  | cons x xs ih =>
      simp only [List.filter_cons, iSum, List.foldr_cons] at ih ⊢
      cases p x with
      | false =>
          simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.foldr_cons]; omega
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]; omega

private theorem int_pow_two_eq (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ]

private theorem int_pow_even_nonneg (x : Int) (k : Nat) : 0 ≤ x ^ (2 * k) := by
  have h : x ^ (2 * k) = (x * x) ^ k := by
    rw [Int.pow_mul, int_pow_two_eq]
  rw [h]
  have hsq : 0 ≤ x * x := by
    rcases Int.le_total 0 x with h0 | h0
    · exact Int.mul_nonneg h0 h0
    · have h1 : 0 ≤ -x := by omega
      have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      rw [← h2]; exact Int.mul_nonneg h1 h1
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Int.pow_succ]; exact Int.mul_nonneg ih hsq

private theorem int_pow_even_neg (x : Int) (k : Nat) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [Int.pow_mul, Int.pow_mul, int_pow_two_eq, int_pow_two_eq, Int.neg_mul_neg]

private theorem int_pow_lt_pow_of_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, h => by omega
  | 1, _ => by simpa using hab
  | k + 2, _ => by
      have ih := int_pow_lt_pow_of_lt ha hab (k + 1) (by omega)
      have hb : 0 < b := by omega
      have ha_pow : 0 ≤ a ^ (k + 1) := by
        have hnn : ∀ n : Nat, 0 ≤ a ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn => rw [Int.pow_succ]; exact Int.mul_nonneg ihn ha
        exact hnn (k + 1)
      rw [Int.pow_succ a (k + 1), Int.pow_succ b (k + 1)]
      have h1 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha_pow
      have h2 : a ^ (k + 1) * b < b ^ (k + 1) * b :=
        Int.mul_lt_mul_of_pos_right ih hb
      omega

private theorem iSum_strict_lt_of_all_lt {α : Type} (L : List α) (hL : L ≠ []) (f g : α → Int)
    (h : ∀ x ∈ L, f x < g x) : iSum L f < iSum L g := by
  revert hL h
  induction L with
  | nil => intro hL _; exact False.elim (hL rfl)
  | cons x xs ih =>
      intro _ h
      have h1 := h x List.mem_cons_self
      cases xs with
      | nil => simp only [iSum, List.foldr_cons, List.foldr_nil, Int.add_zero]; exact h1
      | cons y ys =>
          have h2 := ih (by simp) (fun z hz => h z (List.mem_cons_of_mem x hz))
          change f x + iSum (y :: ys) f < g x + iSum (y :: ys) g; omega

/-- **Pure-Integer `r`-th Central Moment Projection Lemma (`[propext, Quot.sound]`):**
Given an `M`-dense Alice set `A` on `J` (`J ∩ I = ∅`), a dense Bob subset `B1 ⊆ yFiber I α ρ`
with `B1.length * 2 ^ (2 * t + 1) ≥ (yFiber I α ρ).length`, and a tagged subset `U` of `A` with
`A.length ≤ 8 * U.length` and `2 * r * 16 * (r * N) * 2048 ≤ M ^ 4` for `r = 2 * (2 * t + 4)`,
there exists `u ∈ U` whose Bob fiber inside `B1` retains at least half its expected density:
`B1.length ≤ 2 * 2 ^ u.K.length * (B1.filter (fun y => u.K.all fun v => y v (u.x v) == u.ρK v)).length`. -/
theorem realProtocol_projection_lemma {N m : Nat} (I J : List (Fin N)) (M t : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B1 : List (YDom N m)) (U : List (TaggedX N m))
    (hInd : I.Nodup) (hdisj : ∀ v ∈ J, v ∉ I)
    (hM1 : 1 ≤ M)
    (hMd : MDense A J M) (hAne : A ≠ [])
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (hUx_nd : (U.map TaggedX.x).Nodup) (hUx_sub : ∀ u ∈ U, u.x ∈ A)
    (hU_big : A.length ≤ 8 * U.length)
    (hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J)
    (hMbound : let r := 2 * (2 * t + 4); 2 * r * 16 * (r * N) * 2048 ≤ M ^ 4) :
    ∃ u ∈ U, B1.length ≤
      2 * 2 ^ u.K.length * (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length := by
  by_contra hbad
  have hall_bad : ∀ u ∈ U,
      2 * 2 ^ u.K.length * (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length <
        B1.length := by
    intro u hu
    by_contra hge
    exact hbad ⟨u, hu, by omega⟩
  let YI := yFiber I α ρ
  let k := 2 * t + 4
  let r := 2 * k
  have hYI_pos : 0 < YI.length := yFiber_length_pos I hInd α ρ
  have hB1_pos : 0 < B1.length := by
    by_contra h0
    have heq0 : B1.length = 0 := by omega
    rw [heq0, Nat.zero_mul] at hB1_big
    dsimp only [YI] at hYI_pos; omega
  have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hU_pos : 0 < U.length := by omega
  have hU_ne : U ≠ [] := List.ne_nil_of_length_pos hU_pos
  let S : YDom N m → Int := fun y => iSum U fun u => u.W y
  -- Step 1: Lower bound `-iSum B1 S` using the bad-fiber hypothesis for every `u ∈ U`.
  have hW_sum_lt : ∀ u ∈ U, 2 * iSum B1 (fun y => u.W y) < -(B1.length : Int) := by
    intro u hu
    have hrew : iSum B1 (fun y => u.W y) =
        ((2 ^ u.K.length : Nat) : Int) *
          ((B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length : Int) -
          (B1.length : Int) := by
      dsimp only [TaggedX.W]
      rw [iSum_sub, iSum_mul_left, iSum_filter_indicator, iSum_const, Int.mul_one]
    have hlt := hall_bad u hu
    have hcast : (((2 * (2 ^ u.K.length *
        (B1.filter fun y => u.K.all fun v => y v (u.x v) == u.ρK v).length) : Nat) : Int)) <
        (B1.length : Int) := Int.ofNat_lt.mpr (by rw [← Nat.mul_assoc]; exact hlt)
    simp only [Int.natCast_mul] at hcast
    rw [hrew]
    have h2cast : ((2 : Nat) : Int) = 2 := rfl
    rw [h2cast] at hcast
    omega
  have hB1S_lt : 2 * iSum B1 S < -((U.length : Int) * (B1.length : Int)) := by
    have hsw : 2 * iSum B1 S = iSum U (fun u => 2 * iSum B1 (fun y => u.W y)) := by
      dsimp only [S]; rw [iSum_swap, ← iSum_mul_left]
    rw [hsw]
    have hlt := iSum_strict_lt_of_all_lt U hU_ne
      (fun u => 2 * iSum B1 (fun y => u.W y)) (fun _ => -(B1.length : Int)) hW_sum_lt
    rw [iSum_const, Int.mul_neg] at hlt
    exact hlt
  -- Step 2: Threshold split of `B1` into `Bhi` where `4 * (-S y) > U.length`.
  let pred : YDom N m → Bool := fun y => decide ((U.length : Int) < 4 * (-S y))
  let Bhi := B1.filter pred
  let Blo := B1.filter fun y => !pred y
  have hS_lo : ∀ y : YDom N m, -S y ≤ (U.length : Int) := by
    intro y
    have h1 : iSum U (fun _ => (-1 : Int)) ≤ S y := by
      refine iSum_le_iSum fun u _ => ?_
      dsimp only [TaggedX.W]
      cases u.K.all fun v => y v (u.x v) == u.ρK v with
      | false => simp
      | true =>
          have : (0 : Int) ≤ ((2 ^ u.K.length : Nat) : Int) := Int.natCast_nonneg _
          simp
    rw [iSum_const, Int.mul_neg, Int.mul_one] at h1
    omega
  have hBhi_big : B1.length < 4 * Bhi.length := by
    have hsplit : iSum B1 (fun y => 4 * (-S y)) =
        iSum Bhi (fun y => 4 * (-S y)) + iSum Blo (fun y => 4 * (-S y)) :=
      iSum_filter_split B1 pred _
    have hhi_le : iSum Bhi (fun y => 4 * (-S y)) ≤
        (Bhi.length : Int) * (4 * (U.length : Int)) := by
      rw [← iSum_const]
      refine iSum_le_iSum fun y _ => ?_
      have := hS_lo y; omega
    have hlo_le : iSum Blo (fun y => 4 * (-S y)) ≤ (Blo.length : Int) * (U.length : Int) := by
      rw [← iSum_const]
      refine iSum_le_iSum fun y hy => ?_
      have hnp := (List.mem_filter.mp hy).2
      have hpf : pred y = false := by
        cases h : pred y with
        | false => rfl
        | true => rw [h] at hnp; cases hnp
      have hnot : ¬((U.length : Int) < 4 * (-S y)) := of_decide_eq_false hpf
      omega
    have hBlo_le : Blo.length ≤ B1.length := List.length_filter_le _ _
    have htot_gt : 2 * ((U.length : Int) * (B1.length : Int)) < iSum B1 (fun y => 4 * (-S y)) := by
      have hrew : iSum B1 (fun y => 4 * (-S y)) = (-4 : Int) * iSum B1 S := by
        rw [← iSum_mul_left]
        exact iSum_congr fun y _ => by omega
      rw [hrew]; omega
    have hcomb : (2 * (B1.length : Int)) * (U.length : Int) <
        ((4 * (Bhi.length : Int) + (B1.length : Int)) * (U.length : Int)) := by
      have hBlo_int : (Blo.length : Int) * (U.length : Int) ≤ (B1.length : Int) * (U.length : Int) :=
        Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hBlo_le) (Int.natCast_nonneg _)
      have h1 : (Bhi.length : Int) * (4 * (U.length : Int)) + (B1.length : Int) * (U.length : Int) =
          (4 * (Bhi.length : Int) + (B1.length : Int)) * (U.length : Int) := by
        rw [Int.add_mul]; congr 1; ac_rfl
      have h2 : (2 * (B1.length : Int)) * (U.length : Int) =
          2 * ((U.length : Int) * (B1.length : Int)) := by ac_rfl
      omega
    have hU_int_pos : (0 : Int) < (U.length : Int) := Int.ofNat_lt.mpr hU_pos
    have hlt_int : 2 * (B1.length : Int) < 4 * (Bhi.length : Int) + (B1.length : Int) := by
      by_contra hle
      have hge : 4 * (Bhi.length : Int) + (B1.length : Int) ≤ 2 * (B1.length : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hU_int_pos)
      omega
    omega
  have hBhi_ne : Bhi ≠ [] := by
    intro h; rw [h, List.length_nil, Nat.mul_zero] at hBhi_big; omega
  -- Step 3: Even-power `r`-th moment lower bound over `YI`.
  have hmoment_lo : (((U.length ^ r * YI.length : Nat) : Int)) <
      ((8 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) := by
    have hBhi_pow : ((Bhi.length : Int) * ((U.length : Int) ^ r)) <
        ((4 ^ r : Nat) : Int) * iSum Bhi (fun y => (S y) ^ r) := by
      rw [← iSum_mul_left, ← iSum_const]
      refine iSum_strict_lt_of_all_lt Bhi hBhi_ne _ _ fun y hy => ?_
      have hpy : (U.length : Int) < 4 * (-S y) := of_decide_eq_true (List.mem_filter.mp hy).2
      have hpow_lt := int_pow_lt_pow_of_lt (Int.natCast_nonneg U.length) hpy r (by omega)
      have hmul : (4 * (-S y)) ^ r = ((4 ^ r : Nat) : Int) * (S y) ^ r := by
        rw [Int.mul_pow, int_pow_even_neg]; rfl
      rw [← hmul]; exact hpow_lt
    have hsub_le : iSum Bhi (fun y => (S y) ^ r) ≤ iSum YI (fun y => (S y) ^ r) :=
      iSum_sub_nonneg_le YI Bhi (fun y => (S y) ^ r) (hB1nd.filter _)
        (fun y hy => hB1sub y (List.mem_filter.mp hy).1)
        (fun y _ => int_pow_even_nonneg (S y) k)
    have h4_le : ((4 ^ r : Nat) : Int) * iSum Bhi (fun y => (S y) ^ r) ≤
        ((4 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) :=
      Int.mul_le_mul_of_nonneg_left hsub_le (Int.natCast_nonneg _)
    have hBhi_YI : YI.length ≤ Bhi.length * 2 ^ (2 * t + 3) := by
      have hpow2 : 2 ^ (2 * t + 3) = 4 * 2 ^ (2 * t + 1) := by
        have h1 : 2 * t + 3 = (2 * t + 1) + 2 := by omega
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h1, Nat.pow_add, h4, Nat.mul_comm]
      rw [hpow2]
      calc YI.length ≤ B1.length * 2 ^ (2 * t + 1) := hB1_big
        _ ≤ (4 * Bhi.length) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hBhi_big)
        _ = Bhi.length * (4 * 2 ^ (2 * t + 1)) := by ac_rfl
    have hscale_pos : (0 : Int) < ((2 ^ (2 * t + 3) : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    have h1 := Int.mul_lt_mul_of_pos_left (Int.lt_of_lt_of_le hBhi_pow h4_le) hscale_pos
    have h2_le_8 : ((2 ^ (2 * t + 3) : Nat) : Int) * ((4 ^ r : Nat) : Int) ≤ ((8 ^ r : Nat) : Int) := by
      rw [← Int.natCast_mul]
      refine Int.ofNat_le.mpr ?_
      have h2r : 2 ^ (2 * t + 3) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ (2 * t + 3) * 4 ^ r ≤ 2 ^ r * 4 ^ r := Nat.mul_le_mul_right _ h2r
        _ = (2 * 4) ^ r := (Nat.mul_pow 2 4 r).symm
        _ = 8 ^ r := rfl
    have hYI_nn : 0 ≤ iSum YI (fun y => (S y) ^ r) := by
      have h := iSum_sub_nonneg_le YI [] (fun y => (S y) ^ r) List.nodup_nil
        (fun _ h' => by cases h') (fun y _ => int_pow_even_nonneg (S y) k)
      exact h
    have hmid : ((2 ^ (2 * t + 3) : Nat) : Int) * (((4 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r)) ≤
        ((8 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) := by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right h2_le_8 hYI_nn
    have hlhs : (((U.length ^ r * YI.length : Nat) : Int)) ≤
        ((2 ^ (2 * t + 3) : Nat) : Int) * ((Bhi.length : Int) * ((U.length : Int) ^ r)) := by
      have hcast : ((2 ^ (2 * t + 3) : Nat) : Int) * ((Bhi.length : Int) * ((U.length : Int) ^ r)) =
          (((U.length ^ r * (Bhi.length * 2 ^ (2 * t + 3)) : Nat) : Int)) := by
        simp only [Int.natCast_mul, Int.natCast_pow]; ac_rfl
      rw [hcast]
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hBhi_YI)
    omega
  -- Step 4: Upper bound via `allTuples_sum_prod` + isolated vanishing + collision bound.
  have hmoment_hi : ((16 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r) ≤
      (((2 * U.length ^ r * YI.length : Nat) : Int)) := by
    have hexpand : iSum YI (fun y => (S y) ^ r) =
        iSum (allTuples r U) (fun ts => iSum YI (fun y => iProd (ts.map fun u => u.W y))) := by
      rw [iSum_congr (fun y _ => (allTuples_sum_prod U (fun u => u.W y) r).symm), iSum_swap]
    rw [hexpand, ← iSum_mul_left]
    have hterm : ∀ ts ∈ allTuples r U,
        ((16 ^ r : Nat) : Int) * iSum YI (fun y => iProd (ts.map fun u => u.W y)) ≤
          (((2048 ^ totColl [] ts * YI.length : Nat) : Int)) := by
      intro ts hts
      obtain ⟨hts_len, hts_mem⟩ := allTuples_mem_spec U r ts hts
      have hall_ts : ∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I := fun u hu =>
        ⟨(hUK u (hts_mem u hu)).2.1, fun v hv => hdisj v ((hUK u (hts_mem u hu)).2.2 v hv)⟩
      by_cases hiso : HasIsolated ts
      · rw [iSum_prodW_eq_zero_of_hasIsolated I α ρ ts hiso hall_ts, Int.mul_zero]
        exact Int.natCast_nonneg _
      · have h2c : r ≤ 2 * totColl [] ts := by
          rw [← hts_len]; exact two_totColl_ge_of_not_isolated ts hiso
        have habs := (iSum_prodW_abs_le I α ρ ts [] List.nodup_nil
          (fun _ h => by cases h) hall_ts).2
        simp only [List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul, List.map_nil] at habs
        have hrew : iSum YI (fun y => (if yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y then (1 : Int) else 0) *
              iProd (ts.map fun u => u.W y)) =
            iSum YI (fun y => iProd (ts.map fun u => u.W y)) :=
          iSum_congr fun y _ => by
            have : yAgreeTriples ([] : List (Fin N × Fin m × Bool)) y = true := rfl
            simp [this]
        rw [hrew, hts_len] at habs
        have hmul := Int.mul_le_mul_of_nonneg_left habs (Int.natCast_nonneg (16 ^ r))
        refine Int.le_trans hmul ?_
        rw [← Int.natCast_mul]
        refine Int.ofNat_le.mpr ?_
        calc 16 ^ r * (2 ^ r * 2 ^ totColl [] ts * YI.length)
            = ((16 ^ r * 2 ^ r) * 2 ^ totColl [] ts) * YI.length := by ac_rfl
          _ = ((16 * 2) ^ r * 2 ^ totColl [] ts) * YI.length := by rw [← Nat.mul_pow]
          _ = (32 ^ r * 2 ^ totColl [] ts) * YI.length := rfl
          _ ≤ (32 ^ (2 * totColl [] ts) * 2 ^ totColl [] ts) * YI.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2c))
          _ = ((32 ^ 2 * 2) ^ totColl [] ts) * YI.length := by
              rw [Nat.pow_mul, ← Nat.mul_pow]
          _ = 2048 ^ totColl [] ts * YI.length := rfl
    have hsum_le := iSum_le_iSum hterm
    rw [iSum_ofNat] at hsum_le
    refine Int.le_trans hsum_le (Int.ofNat_le.mpr ?_)
    have hpull : natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts * YI.length) =
        natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) * YI.length := by
      symm; rw [Nat.mul_comm, ← natSum_mul_left]
      exact natSum_congr fun ts _ => Nat.mul_comm _ _
    rw [hpull]
    have hcoll := sum_pow_coll_le A J M r U hM1 (by omega) hMd hUx_nd hUx_sub hU_big
      (fun u hu => ⟨(hUK u hu).2.1, (hUK u hu).2.2⟩) hMbound
    exact Nat.mul_le_mul_right _ hcoll
  -- Step 5: `2 ^ r ≥ 2` and `16 ^ r = 2 ^ r * 8 ^ r` yield immediate contradiction.
  have h16_eq : ((16 ^ r : Nat) : Int) = ((2 ^ r : Nat) : Int) * ((8 ^ r : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.mul_pow]
  have h2r_ge2 : (2 : Int) ≤ ((2 ^ r : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
  have h2r_pos : (0 : Int) < ((2 ^ r : Nat) : Int) := by omega
  have hlo_scaled := Int.mul_lt_mul_of_pos_left hmoment_lo h2r_pos
  rw [← Int.mul_assoc, ← h16_eq] at hlo_scaled
  have hhi_scaled : (((2 * U.length ^ r * YI.length : Nat) : Int)) ≤
      ((2 ^ r : Nat) : Int) * (((U.length ^ r * YI.length : Nat) : Int)) := by
    have hrew : (((2 * U.length ^ r * YI.length : Nat) : Int)) =
        (2 : Int) * (((U.length ^ r * YI.length : Nat) : Int)) := by
      rw [Nat.mul_assoc]; simp only [Int.natCast_mul]; rfl
    rw [hrew]
    exact Int.mul_le_mul_of_nonneg_right h2r_ge2 (Int.natCast_nonneg _)
  omega

/-- Alice one-hot encoder for `pebIndCNF`: sets `x_{v, a} = (x v == a)` on Alice variables. -/
def indEncA (N m : Nat) (hm : 1 ≤ m) (x : XDom N m) : Fin (2 * N * m) → Bool :=
  fun u =>
    if hu : u.val < N * m then
      let v : Fin N := ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hu⟩
      let a : Fin m := ⟨u.val % m, Nat.mod_lt _ (by omega)⟩
      decide (x v = a)
    else false

/-- Bob value encoder for `pebIndCNF`: sets `y_{v, a} = y v a` on Bob variables. -/
def indEncB (N m : Nat) (hm : 1 ≤ m) (y : YDom N m) : Fin (2 * N * m) → Bool :=
  fun u =>
    if hu : N * m ≤ u.val then
      let off := u.val - N * m
      have hoff : off < N * m := by
        have h2 : 2 * N * m = N * m + N * m := by
          calc 2 * N * m = (N + N) * m := by congr 1; omega
            _ = N * m + N * m := Nat.add_mul N N m
        have := u.isLt; omega
      let v : Fin N := ⟨off / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff⟩
      let a : Fin m := ⟨off % m, Nat.mod_lt _ (by omega)⟩
      y v a
    else false

/-- Combined two-party assignment for `(x, y) ∈ XDom N m × YDom N m`. -/
def indCombXY (N m : Nat) (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m) : Fin (2 * N * m) → Bool :=
  fun u => if indIsAlice N m u then indEncA N m hm x u else indEncB N m hm y u

private theorem indCombXY_xVar {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

private theorem indCombXY_yVar {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) / m, hlt'⟩ : Fin N) = v :=
    fun _ => Fin.ext hdiv
  have haEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) % m, hlt'⟩ : Fin m) = a :=
    fun _ => Fin.ext hmod
  rw [hvEq, haEq]

/-- Every lifted clause `C ∈ pebIndCNF h m` is satisfied by some `(x, y) ∈ A × B` whenever `A` is
`M`-dense (`M ≥ 2`) on `J = Fin N \ I`, `A` is fixed to `α` on `I`, `B` is a nonempty subset of
`yFiber I α ρ`, and no base clause of `pebPyrCNF h` is falsified by `ρOpt`. -/
private theorem leaf_contradiction_pebInd {h m M : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m) (hM2 : 2 ≤ M)
    (I : List (Fin (tri h))) (α : XDom (tri h) m) (ρ : Fin (tri h) → Bool)
    (A : List (XDom (tri h) m)) (B : List (YDom (tri h) m))
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A ((List.finRange (tri h)).filter fun v => decide (v ∉ I)) M)
    (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hnoBase : ∀ D ∈ pebPyrCNF h hh,
      ¬ clauseFalsifiedBy D (fun v => if v ∈ I then some (ρ v) else none))
    (C : Clause (2 * tri h * m)) (hC : C ∈ pebIndCNF h m hh) :
    ∃ x ∈ A, ∃ y ∈ B, C.eval (indCombXY (tri h) m hm x y) = true := by
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B hBne
  have hY0_ag : ∀ v ∈ I, y₀ v (α v) = ρ v := fun v hv =>
    eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp (hBsub y₀ hy₀)).2 v hv)
  -- Helper: given a single base-literal `(v, s)` with `ρOpt v ≠ some (!s)` and a clause containing
  -- both `⟨indXVar N m v a, false⟩` and `⟨indYVar N m v a, s⟩`, find `x ∈ A` making one true.
  have hlit_sat : ∀ (v : Fin (tri h)) (a : Fin m) (s : Bool),
      (if v ∈ I then some (ρ v) else none) ≠ some (!s) →
      ∃ x ∈ A,
        (⟨indXVar (tri h) m v a, false⟩ : Lit (2 * tri h * m)).eval (indCombXY (tri h) m hm x y₀) = true ∨
        (⟨indYVar (tri h) m v a, s⟩ : Lit (2 * tri h * m)).eval (indCombXY (tri h) m hm x y₀) = true := by
    intro v a s hns
    by_cases hvI : v ∈ I
    · simp only [hvI, ↓reduceIte] at hns
      have hρs : ρ v = s := by cases hr : ρ v <;> cases s <;> simp_all
      refine ⟨x₀, hx₀, ?_⟩
      by_cases hxa : x₀ v = a
      · right
        dsimp only [Lit.eval]; rw [indCombXY_yVar, ← hxa, hAfix x₀ hx₀ v hvI, hY0_ag v hvI, hρs]
        exact beq_self_eq_true _
      · left
        dsimp only [Lit.eval]; rw [indCombXY_xVar]; simp [hxa]
    · have hvJ : v ∈ (List.finRange (tri h)).filter fun u => decide (u ∉ I) :=
        List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvI⟩
      let β : XDom (tri h) m := fun _ => a
      have hdens := hAdense [v] (by simp) (List.nodup_singleton v)
        (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hvJ) β
      have hApos : 0 < A.length := List.length_pos_of_ne_nil hAne
      have hM4 : 2 ≤ M ^ (4 * ([v] : List (Fin (tri h))).length) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ M ^ 1 := Nat.pow_le_pow_left hM2 1
          _ ≤ M ^ (4 * 1) := Nat.pow_le_pow_right (by omega) (by decide)
      have hlt : (A.filter (xAgree [v] β)).length < A.length := by
        have h1 : (A.filter (xAgree [v] β)).length * 2 ≤ A.length :=
          Nat.le_trans (Nat.mul_le_mul_left _ hM4) hdens
        omega
      have hex : ∃ x ∈ A, x v ≠ a := by
        by_contra hall
        have hfilt : A.filter (xAgree [v] β) = A := by
          refine List.filter_eq_self.mpr fun x hx => ?_
          have hxv : x v = a := by by_contra hne; exact hall ⟨x, hx, hne⟩
          simp [xAgree, β, hxv]
        rw [hfilt] at hlt; omega
      obtain ⟨x, hxA, hxne⟩ := hex
      refine ⟨x, hxA, Or.inl ?_⟩
      dsimp only [Lit.eval]; rw [indCombXY_xVar]; simp [hxne]
  have hmem_eval : ∀ {cl : Clause (2 * tri h * m)} {l : Lit (2 * tri h * m)}
      {asgn : Fin (2 * tri h * m) → Bool},
      l ∈ cl → l.eval asgn = true → cl.eval asgn = true := fun hl hev =>
    List.any_eq_true.mpr ⟨_, hl, hev⟩
  -- Helper: from `¬ clauseFalsifiedBy D ρOpt`, extract an unfalsified literal `l ∈ D`.
  have hfind_lit : ∀ D : Clause (tri h),
      ¬ clauseFalsifiedBy D (fun v => if v ∈ I then some (ρ v) else none) →
      ∃ l ∈ D, (if l.var ∈ I then some (ρ l.var) else none) ≠ some (!l.sign) := by
    intro D hnf
    by_contra hall
    apply hnf
    intro l hl
    by_contra hne
    exact hall ⟨l, hl, hne⟩
  dsimp only [pebIndCNF] at hC
  rcases List.mem_append.mp hC with hC123 | hC4
  · rcases List.mem_append.mp hC123 with hC12 | hC3
    · rcases List.mem_append.mp hC12 with hC1 | hC2
      · -- Pointer clause `indPtrClause`: satisfied by `(x₀, y₀)` via `a = x₀ v`.
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC1
        refine ⟨x₀, hx₀, y₀, hy₀, hmem_eval (l := ⟨indXVar (tri h) m v (x₀ v), true⟩) ?_ ?_⟩
        · exact List.mem_map.mpr ⟨x₀ v, List.mem_finRange _, rfl⟩
        · dsimp only [Lit.eval]; rw [indCombXY_xVar]; simp
      · -- Lifted sink clause `indSinkClause`.
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hC2
        have hns := hfind_lit (pebSinkClause h hh) (hnoBase _ (pebSinkClause_mem h hh))
        obtain ⟨l, hl, hln⟩ := hns
        rcases List.mem_singleton.mp hl with rfl
        obtain ⟨x, hxA, hdisj⟩ := hlit_sat (pyrIdx h 0 0 hh (Nat.le_refl 0)) a false hln
        refine ⟨x, hxA, y₀, hy₀, ?_⟩
        rcases hdisj with h1 | h2
        · exact hmem_eval List.mem_cons_self h1
        · exact hmem_eval (List.mem_cons_of_mem _ List.mem_cons_self) h2
    · -- Lifted source clause `indSourceClause`.
      obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp hC3
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc2
      have hns := hfind_lit (pebSourceClause h hh c) (hnoBase _ (pebSourceClause_mem h hh c))
      obtain ⟨l, hl, hln⟩ := hns
      rcases List.mem_singleton.mp hl with rfl
      obtain ⟨x, hxA, hdisj⟩ :=
        hlit_sat (pyrIdx h (h - 1) c.val (by omega) (by omega)) a true hln
      refine ⟨x, hxA, y₀, hy₀, ?_⟩
      rcases hdisj with h1 | h2
      · exact hmem_eval List.mem_cons_self h1
      · exact hmem_eval (List.mem_cons_of_mem _ List.mem_cons_self) h2
  · -- Lifted propagation clause `indPropClause`.
    obtain ⟨r, _, hr2⟩ := List.mem_flatMap.mp hC4
    obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp hr2
    obtain ⟨a, _, ha2⟩ := List.mem_flatMap.mp hc2
    obtain ⟨b, _, hb2⟩ := List.mem_flatMap.mp ha2
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb2
    have hrlt : r.val + 1 < h := by omega
    have hcle : c.val ≤ r.val := by omega
    have hns := hfind_lit (pebPropClause h r.val c.val hrlt hcle)
      (hnoBase _ (pebPropClause_mem h r.val c.val hh hrlt hcle))
    obtain ⟨l, hl, hln⟩ := hns
    dsimp only [pebPropClause] at hl
    rcases List.mem_cons.mp hl with rfl | hl1
    · obtain ⟨x, hxA, hdisj⟩ := hlit_sat _ a false hln
      refine ⟨x, hxA, y₀, hy₀, ?_⟩
      rcases hdisj with h1 | h2
      · exact hmem_eval (by simp [indPropClause]) h1
      · exact hmem_eval (by simp [indPropClause]) h2
    · rcases List.mem_cons.mp hl1 with rfl | hl2
      · obtain ⟨x, hxA, hdisj⟩ := hlit_sat _ b false hln
        refine ⟨x, hxA, y₀, hy₀, ?_⟩
        rcases hdisj with h1 | h2
        · exact hmem_eval (by simp [indPropClause]) h1
        · exact hmem_eval (by simp [indPropClause]) h2
      · rcases List.mem_singleton.mp hl2 with rfl
        obtain ⟨x, hxA, hdisj⟩ := hlit_sat _ e true hln
        refine ⟨x, hxA, y₀, hy₀, ?_⟩
        rcases hdisj with h1 | h2
        · exact hmem_eval (by simp [indPropClause]) h1
        · exact hmem_eval (by simp [indPropClause]) h2

/-- Helper arithmetic bound: for `h ≥ 4` and `t ≤ h - 2`, the `r`-th moment parameter
`r = 2 * (2 * t + 4)` satisfies `2 * r * 16 * (r * tri h) * 2048 ≤ (128 * tri h) ^ 4`. -/
private theorem moment_param_ok (h t : Nat) (hh : 4 ≤ h) (ht : t ≤ h - 2) :
    let N := tri h
    let M := 128 * N
    let r := 2 * (2 * t + 4)
    2 * r * 16 * (r * N) * 2048 ≤ M ^ 4 := by
  intro N M r
  have h2h : 2 * h ≤ N := by
    dsimp only [N, tri]
    have h4 : 4 * h ≤ h * (h + 1) := by
      have : 4 ≤ h + 1 := by omega
      calc 4 * h = h * 4 := Nat.mul_comm 4 h
        _ ≤ h * (h + 1) := Nat.mul_le_mul_left h this
    omega
  have hr_le : r ≤ 2 * N := by dsimp only [r]; omega
  have hN1 : 1 ≤ N := tri_pos (by omega)
  have hN3_le_N4 : N * N * N ≤ N * N * N * N := by
    calc N * N * N = N * N * N * 1 := (Nat.mul_one _).symm
      _ ≤ N * N * N * N := Nat.mul_le_mul_left _ hN1
  have hM4 : M ^ 4 = 268435456 * (N * N * N * N) := by
    dsimp only [M]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h128 : 128 * 128 * 128 * 128 = 268435456 := by decide
    calc 128 * N * (128 * N) * (128 * N) * (128 * N)
        = (128 * 128 * 128 * 128) * (N * N * N * N) := by ac_rfl
      _ = 268435456 * (N * N * N * N) := by rw [h128]
  rw [hM4]
  calc 2 * r * 16 * (r * N) * 2048
      = 65536 * (r * r * N) := by ac_rfl
    _ ≤ 65536 * ((2 * N) * (2 * N) * N) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr_le hr_le))
    _ = 262144 * (N * N * N) := by ac_rfl
    _ ≤ 268435456 * (N * N * N) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 268435456 * (N * N * N * N) := Nat.mul_le_mul_left _ hN3_le_N4

/-- Inductive rectangle-walk adversary proving that no `RealProtocol` of depth `≤ h - 2` solves
the falsified-clause search problem of `pebIndCNF h ((128 * tri h) ^ 5)`. -/
private theorem realProtocol_walk_contra (h : Nat) (hh : 4 ≤ h) :
    let N := tri h
    let M := 128 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    ∀ (P : RealProtocol (XDom N m) (YDom N m) (Clause (2 * N * m))) (t : Nat)
      (I : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool)
      (A : List (XDom N m)) (B : List (YDom N m)),
      P.depth + t ≤ h - 2 →
      I.Nodup →
      A.Nodup →
      B.Nodup →
      (∀ x ∈ A, ∀ v ∈ I, x v = α v) →
      MDense A ((List.finRange N).filter fun v => decide (v ∉ I)) M →
      M ^ (5 * N - 4 * I.length) ≤ A.length * 2 ^ (2 * t) →
      (∀ y ∈ B, y ∈ yFiber I α ρ) →
      (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t) →
      hasDTBool (pebPyrCNF h (by omega)) (fun v => if v ∈ I then some (ρ v) else none)
        ((h - 2) - I.length) = false →
      (∀ x ∈ A, ∀ y ∈ B,
        P.eval x y ∈ pebIndCNF h m (by omega) ∧
        (P.eval x y).eval (indCombXY N m hm x y) = false) →
      False := by
  intro N M m hm P
  have hN1 : 1 ≤ N := tri_pos (by omega)
  have hM5 : 5 ≤ M := by dsimp only [M]; omega
  induction P with
  | leaf C =>
      intro t I α ρ A B _ hInd _ _ hAfix hAdense hAlen hBsub hBlen hDT hsolv
      have hAne : A ≠ [] := by
        intro h; rw [h, List.length_nil, Nat.zero_mul] at hAlen
        have : 0 < M ^ (5 * N - 4 * I.length) := Nat.pow_pos (by omega)
        omega
      have hBne : B ≠ [] := by
        intro h; rw [h, List.length_nil, Nat.zero_mul] at hBlen
        have := yFiber_length_pos I hInd α ρ; omega
      obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil A hAne
      obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B hBne
      have hCmem : C ∈ pebIndCNF h m (by omega) := (hsolv x₀ hx₀ y₀ hy₀).1
      have hnoBase : ∀ D ∈ pebPyrCNF h (by omega),
          ¬ clauseFalsifiedBy D (fun v => if v ∈ I then some (ρ v) else none) :=
        fun D hD => not_clauseFalsified_of_hasDTBool_false hDT D hD
      obtain ⟨x, hx, y, hy, hsat⟩ :=
        leaf_contradiction_pebInd (by omega) hm (by omega) I α ρ A B
          hAne hBne hAfix hAdense hBsub hnoBase C hCmem
      have hfal := (hsolv x hx y hy).2
      dsimp only [RealProtocol.eval] at hfal
      rw [hsat] at hfal; cases hfal
  | query f g θ tF tT ihF ihT =>
      intro t I α ρ A B hdep hInd hAnd hBnd hAfix hAdense hAlen hBsub hBlen hDT hsolv
      have hAne : A ≠ [] := by
        intro h; rw [h, List.length_nil, Nat.zero_mul] at hAlen
        have : 0 < M ^ (5 * N - 4 * I.length) := Nat.pow_pos (by omega)
        omega
      obtain ⟨A1, B1, bit, hA1nd, hB1nd, hA1sub, hB1sub, hA1len, hB1len, hmono⟩ :=
        realProtocol_rectangle_split A B hAnd hBnd hAne f g θ
      have hA1_big : M ^ (5 * N - 4 * I.length) ≤ A1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.mul_assoc]
        exact Nat.le_trans hAlen (Nat.mul_le_mul_right _ (by omega))
      have hB1_big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
        have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.mul_assoc]
        exact Nat.le_trans hBlen (Nat.mul_le_mul_right _ (by omega))
      -- Helper dispatching to `tF` or `tT` according to `bit`.
      have hdispatch : ∀ (I' : List (Fin N)) (α' : XDom N m) (ρ' : Fin N → Bool)
          (A' : List (XDom N m)) (B' : List (YDom N m)),
          (∀ x ∈ A', x ∈ A1) → (∀ y ∈ B', y ∈ B1) →
          I'.Nodup → A'.Nodup → B'.Nodup →
          (∀ x ∈ A', ∀ v ∈ I', x v = α' v) →
          MDense A' ((List.finRange N).filter fun v => decide (v ∉ I')) M →
          M ^ (5 * N - 4 * I'.length) ≤ A'.length * 2 ^ (2 * (t + 1)) →
          (∀ y ∈ B', y ∈ yFiber I' α' ρ') →
          (yFiber I' α' ρ').length ≤ B'.length * 2 ^ (2 * (t + 1)) →
          hasDTBool (pebPyrCNF h (by omega)) (fun v => if v ∈ I' then some (ρ' v) else none)
            ((h - 2) - I'.length) = false → False := by
        intro I' α' ρ' A' B' hAs hBs hI' hA' hB' hfix' hMd' hAl' hBs' hBl' hDT'
        dsimp only [RealProtocol.depth] at hdep
        cases hbit : bit with
        | false =>
            refine ihF (t + 1) I' α' ρ' A' B'
              (by have := Nat.le_max_left tF.depth tT.depth; omega)
              hI' hA' hB' hfix' hMd' hAl' hBs' hBl' hDT' fun x hx y hy => ?_
            have hs := hsolv x (hA1sub x (hAs x hx)) y (hB1sub y (hBs y hy))
            have hm1 := hmono x (hAs x hx) y (hBs y hy)
            rw [hbit] at hm1
            have hnge : ¬(f x + g y ≥ θ) := of_decide_eq_false hm1
            dsimp only [RealProtocol.eval] at hs
            simp only [hnge, ↓reduceIte] at hs
            exact hs
        | true =>
            refine ihT (t + 1) I' α' ρ' A' B'
              (by have := Nat.le_max_right tF.depth tT.depth; omega)
              hI' hA' hB' hfix' hMd' hAl' hBs' hBl' hDT' fun x hx y hy => ?_
            have hs := hsolv x (hA1sub x (hAs x hx)) y (hB1sub y (hBs y hy))
            have hm1 := hmono x (hAs x hx) y (hBs y hy)
            rw [hbit] at hm1
            have hge : f x + g y ≥ θ := of_decide_eq_true hm1
            dsimp only [RealProtocol.eval] at hs
            simp only [hge, ↓reduceIte] at hs
            exact hs
      let J := (List.finRange N).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange N).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
      have hcarve := densityCarveAux_spec A1.length J M hJnd A1.length A1 (Nat.le_refl _) hA1nd
      generalize hres : densityCarveAux A1.length J M A1.length A1 = res at hcarve
      obtain ⟨Rfin, pieces⟩ := res
      obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, _, hlen_sum, hterm⟩ := hcarve
      rcases hterm with ⟨hRf_big, hRf_dense⟩ | hRf_small
      · -- Case 1: Remainder `Rfin` is large and already `M`-dense on `J`.
        refine hdispatch I α ρ Rfin B1 hRfsub (fun _ hy => hy) hInd hRfnd hB1nd
          (fun x hx v hv => hAfix x (hA1sub x (hRfsub x hx)) v hv)
          hRf_dense ?_ (fun y hy => hBsub y (hB1sub y hy)) ?_ hDT
        · have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
            have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          rw [hpow, ← Nat.mul_assoc]
          exact Nat.le_trans hA1_big (Nat.mul_le_mul_right _ (by omega))
        · have hpow : 2 ^ (2 * t + 1) ≤ 2 ^ (2 * (t + 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.le_trans hB1_big (Nat.mul_le_mul_left _ hpow)
      · -- Case 2: Carved pieces cover at least half of `A1` (`≥ |A|/4`); invoke Projection Lemma.
        let ρOpt : TreeCPDensityCore.PartialAssign N := fun v => if v ∈ I then some (ρ v) else none
        have hIK_le_t : ∀ p ∈ pieces, I.length + p.K.length ≤ t := by
          intro p hp
          obtain ⟨hpKne, hpKnd, hpKsub, hpEnd, hpEsub, hpEfix, _, hpEbig⟩ := hpall p hp
          have hIK_nd : (I ++ p.K).Nodup := List.nodup_append.mpr
            ⟨hInd, hpKnd, fun a ha b hb hab => by subst hab; exact hJdisj a (hpKsub a hb) ha⟩
          have hIK_leN : I.length + p.K.length ≤ N := by
            have h := list_nodup_len_le_of_sub (I ++ p.K) (List.finRange N) hIK_nd
              (fun v _ => List.mem_finRange v)
            rw [List.length_append, List.length_finRange] at h; exact h
          let αp : XDom N m := fun v => if v ∈ I then α v else p.β v
          have hfix_IK : ∀ x ∈ p.elems, ∀ v ∈ I ++ p.K, x v = αp v := by
            intro x hx v hv
            dsimp only [αp]
            rcases List.mem_append.mp hv with hvI | hvK
            · simp only [hvI, ↓reduceIte]; exact hAfix x (hA1sub x (hpEsub x hx)) v hvI
            · have hvNI : v ∉ I := hJdisj v (hpKsub v hvK)
              simp only [hvNI, ↓reduceIte]; exact hpEfix x hx v hvK
          have hcard := card_xFixed_le p.elems (I ++ p.K) αp hpEnd hIK_nd hfix_IK
          rw [List.length_append] at hcard
          have hcardM : p.elems.length ≤ M ^ (5 * N - 5 * (I.length + p.K.length)) := by
            have hm_pow : m ^ (N - (I.length + p.K.length)) =
                M ^ (5 * N - 5 * (I.length + p.K.length)) := by
              dsimp only [m]; rw [← Nat.pow_mul]; congr 1; omega
            rwa [hm_pow] at hcard
          have hlow : M ^ (5 * N - 4 * I.length) ≤
              2 ^ (2 * t + 2) * p.elems.length * M ^ (4 * p.K.length) := by
            have hpow : 2 ^ (2 * t + 2) = 2 * 2 ^ (2 * t + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            calc M ^ (5 * N - 4 * I.length)
                ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
              _ ≤ (2 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t + 1) :=
                  Nat.mul_le_mul_right _ hpEbig
              _ = (2 * 2 ^ (2 * t + 1)) * p.elems.length * M ^ (4 * p.K.length) := by ac_rfl
              _ = 2 ^ (2 * t + 2) * p.elems.length * M ^ (4 * p.K.length) := by rw [← hpow]
          have hcomb : M ^ (5 * N - 4 * I.length) ≤
              2 ^ (2 * t + 2) * M ^ (5 * N - 5 * I.length - p.K.length) := by
            have hexp : M ^ (5 * N - 5 * (I.length + p.K.length)) * M ^ (4 * p.K.length) =
                M ^ (5 * N - 5 * I.length - p.K.length) := by
              rw [← Nat.pow_add]; congr 1; omega
            calc M ^ (5 * N - 4 * I.length)
                ≤ 2 ^ (2 * t + 2) * p.elems.length * M ^ (4 * p.K.length) := hlow
              _ ≤ 2 ^ (2 * t + 2) * M ^ (5 * N - 5 * (I.length + p.K.length)) *
                    M ^ (4 * p.K.length) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardM)
              _ = 2 ^ (2 * t + 2) * (M ^ (5 * N - 5 * (I.length + p.K.length)) *
                    M ^ (4 * p.K.length)) := by ac_rfl
              _ = 2 ^ (2 * t + 2) * M ^ (5 * N - 5 * I.length - p.K.length) := by rw [hexp]
          have hsplit : M ^ (5 * N - 4 * I.length) =
              M ^ (I.length + p.K.length) * M ^ (5 * N - 5 * I.length - p.K.length) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hsplit] at hcomb
          have hMle4 : M ^ (I.length + p.K.length) ≤ 4 ^ (t + 1) := by
            have hcancel := Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))
            have h4eq : 2 ^ (2 * t + 2) = 4 ^ (t + 1) := by
              have : 2 * t + 2 = 2 * (t + 1) := by omega
              rw [this, Nat.pow_mul]
            rwa [h4eq] at hcancel
          by_contra hgt
          have hge : t + 1 ≤ I.length + p.K.length := by omega
          have h1 : 4 ^ (t + 1) < M ^ (t + 1) := by
            have h4ltM : 4 < M := by omega
            have hpow_lt : ∀ k : Nat, 1 ≤ k → 4 ^ k < M ^ k := by
              intro k hk
              induction k with
              | zero => omega
              | succ k' ih =>
                  cases k' with
                  | zero => simpa using h4ltM
                  | succ k'' =>
                      have ih' := ih (by omega)
                      rw [Nat.pow_succ, Nat.pow_succ]
                      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih' (by decide))
                        (Nat.mul_le_mul_left _ (by omega))
            exact hpow_lt (t + 1) (by omega)
          have h2 : M ^ (t + 1) ≤ M ^ (I.length + p.K.length) :=
            Nat.pow_le_pow_right (by omega) hge
          omega
        -- Build tagged Alice list `U` by assigning each carved piece its choice-free `advBatch` bits.
        let pieceRho (p : CarvedPiece N m) : Fin N → Bool :=
          fun v => (advBatch (pebPyrCNF h (by omega)) ρOpt ((h - 2) - I.length) p.K v).getD false
        let U : List (TaggedX N m) :=
          pieces.flatMap fun p => p.elems.map fun x => ⟨x, p.K, pieceRho p⟩
        have hUx_eq : U.map TaggedX.x = pieces.flatMap CarvedPiece.elems := by
          have haux : ∀ ps : List (CarvedPiece N m),
              (ps.flatMap fun p => p.elems.map fun x =>
                (⟨x, p.K, pieceRho p⟩ : TaggedX N m)).map TaggedX.x =
              ps.flatMap CarvedPiece.elems := by
            intro ps
            induction ps with
            | nil => rfl
            | cons p ps ih =>
                rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
                congr 1
                exact List.map_id _
          exact haux pieces
        have hUx_nd : (U.map TaggedX.x).Nodup := hUx_eq ▸ hflat_nd
        have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
          intro u hu
          obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
          exact hA1sub x ((hpall p hp).2.2.2.2.1 x hx)
        have hU_big : A.length ≤ 8 * U.length := by
          have hUlen : U.length = (pieces.flatMap CarvedPiece.elems).length := by
            rw [← List.length_map (f := TaggedX.x), hUx_eq]
          omega
        have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
          intro u hu
          obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hup
          exact ⟨(hpall p hp).1, (hpall p hp).2.1, (hpall p hp).2.2.1⟩
        have hdep_t : t ≤ h - 2 := by dsimp only [RealProtocol.depth] at hdep; omega
        have hMbound := moment_param_ok h t hh hdep_t
        obtain ⟨u, huU, hu_good⟩ := realProtocol_projection_lemma I J M t α ρ A B1 U
          hInd hJdisj (by omega) hAdense hAne hB1nd (fun y hy => hBsub y (hB1sub y hy))
          hB1_big hUx_nd hUx_sub hU_big hUK hMbound
        obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp huU
        obtain ⟨x_u, hxu_mem, rfl⟩ := List.mem_map.mp hup
        obtain ⟨_, hpKnd, hpKsub, hpEnd, hpEsub, hpEfix, hpMd, hpEbig⟩ := hpall p hp
        let I' := I ++ p.K
        let α' : XDom N m := fun v => if v ∈ I then α v else p.β v
        let ρ' : Fin N → Bool := fun v => if v ∈ I then ρ v else pieceRho p v
        let B' := B1.filter fun y => p.K.all fun v => y v (p.β v) == pieceRho p v
        have hI'nd : I'.Nodup := List.nodup_append.mpr
          ⟨hInd, hpKnd, fun a ha b hb hab => by subst hab; exact hJdisj a (hpKsub a hb) ha⟩
        have hI'leN : I'.length ≤ N := by
          have h := list_nodup_len_le_of_sub I' (List.finRange N) hI'nd (fun v _ => List.mem_finRange v)
          rwa [List.length_finRange] at h
        have hB'eq : B' = B1.filter fun y => p.K.all fun v => y v (x_u v) == pieceRho p v := by
          dsimp only [B']
          congr 1; funext y
          have hcongr : ∀ {l : List (Fin N)} {f g : Fin N → Bool},
              (∀ v ∈ l, f v = g v) → l.all f = l.all g := by
            intro l f g h
            induction l with
            | nil => rfl
            | cons v vs ih =>
                simp only [List.all_cons, h v List.mem_cons_self,
                  ih (fun w hw => h w (List.mem_cons_of_mem v hw))]
          exact hcongr fun v hv => by rw [hpEfix x_u hxu_mem v hv]
        have hJ'eq : (List.finRange N).filter (fun v => decide (v ∉ I')) =
            J.filter (fun v => decide (v ∉ p.K)) := by
          dsimp only [J, I']
          rw [List.filter_filter]
          congr 1; funext v
          by_cases hvI : v ∈ I <;> by_cases hvK : v ∈ p.K <;>
            simp [List.mem_append, hvI, hvK]
        have hA'big : M ^ (5 * N - 4 * I'.length) ≤ p.elems.length * 2 ^ (2 * (t + 1)) := by
          have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
            have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          have hsplit : M ^ (5 * N - 4 * I.length) =
              M ^ (5 * N - 4 * I'.length) * M ^ (4 * p.K.length) := by
            rw [← Nat.pow_add]; congr 1
            have hI'len : I'.length = I.length + p.K.length := List.length_append
            omega
          have h1 : M ^ (5 * N - 4 * I'.length) * M ^ (4 * p.K.length) ≤
              (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
            rw [← hsplit, hpow]
            calc M ^ (5 * N - 4 * I.length)
                ≤ A1.length * 2 ^ (2 * t + 1) := hA1_big
              _ ≤ (2 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t + 1) :=
                  Nat.mul_le_mul_right _ hpEbig
              _ = p.elems.length * (2 * 2 ^ (2 * t + 1)) * M ^ (4 * p.K.length) := by ac_rfl
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
        have hB'big : (yFiber I' α' ρ').length ≤ B'.length * 2 ^ (2 * (t + 1)) := by
          have hfib_eq : 2 ^ p.K.length * (yFiber I' α' ρ').length = (yFiber I α ρ).length := by
            have h1 := yFiber_length_mul_pow I' hI'nd α' ρ'
            have h2 := yFiber_length_mul_pow I hInd α ρ
            have hI'len : I'.length = I.length + p.K.length := List.length_append
            rw [hI'len, Nat.pow_add, Nat.mul_assoc] at h1
            exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (h1.trans h2.symm)
          have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
            have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          have h1 : 2 ^ p.K.length * (yFiber I' α' ρ').length ≤
              2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
            rw [hfib_eq, hpow, hB'eq]
            calc (yFiber I α ρ).length
                ≤ B1.length * 2 ^ (2 * t + 1) := hB1_big
              _ ≤ (2 * 2 ^ p.K.length *
                    (B1.filter fun y => p.K.all fun v => y v (x_u v) == pieceRho p v).length) *
                    2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ hu_good
              _ = 2 ^ p.K.length *
                    ((B1.filter fun y => p.K.all fun v => y v (x_u v) == pieceRho p v).length *
                      (2 * 2 ^ (2 * t + 1))) := by ac_rfl
          exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
        have hB'sub : ∀ y ∈ B', y ∈ yFiber I' α' ρ' := by
          intro y hy
          obtain ⟨hyB1, hyK⟩ := List.mem_filter.mp hy
          have hyI := (List.mem_filter.mp (hBsub y (hB1sub y hyB1))).2
          refine List.mem_filter.mpr ⟨mem_allYDom y, List.all_eq_true.mpr fun v hv => ?_⟩
          dsimp only [α', ρ']
          rcases List.mem_append.mp hv with hvI | hvK
          · simp only [hvI, ↓reduceIte]; exact List.all_eq_true.mp hyI v hvI
          · have hvNI : v ∉ I := hJdisj v (hpKsub v hvK)
            simp only [hvNI, ↓reduceIte]; exact List.all_eq_true.mp hyK v hvK
        have hDT' : hasDTBool (pebPyrCNF h (by omega))
            (fun v => if v ∈ I' then some (ρ' v) else none) ((h - 2) - I'.length) = false := by
          have hK_le : p.K.length ≤ (h - 2) - I.length := by
            have := hIK_le_t p hp; omega
          have hadv := advBatch_spec (pebPyrCNF h (by omega)) p.K ρOpt ((h - 2) - I.length) hK_le hDT
          have hsub_eq : (h - 2) - I.length - p.K.length = (h - 2) - I'.length := by
            dsimp only [I']; rw [List.length_append]; omega
          have hfun_eq : (fun v => if v ∈ I' then some (ρ' v) else none) =
              advBatch (pebPyrCNF h (by omega)) ρOpt ((h - 2) - I.length) p.K := by
            funext v
            dsimp only [I', ρ']
            by_cases hvI : v ∈ I
            · have hvNK : v ∉ p.K := fun hvK => hJdisj v (hpKsub v hvK) hvI
              rw [advBatch_outside _ p.K ρOpt _ v hvNK]
              simp [hvI, ρOpt]
            · by_cases hvK : v ∈ p.K
              · obtain ⟨b, hb⟩ := advBatch_defined_mem (pebPyrCNF h (by omega)) p.K ρOpt
                  ((h - 2) - I.length) v hvK
                have hpr : pieceRho p v = b := by dsimp only [pieceRho]; rw [hb]; rfl
                simp [hvI, hvK, hpr, hb]
              · rw [advBatch_outside _ p.K ρOpt _ v hvK]
                simp [hvI, hvK, ρOpt]
          rw [hfun_eq, ← hsub_eq]; exact hadv
        refine hdispatch I' α' ρ' p.elems B' hpEsub (fun y hy => (List.mem_filter.mp hy).1)
          hI'nd hpEnd (hB1nd.filter _) (fun x hx v hv => by
            dsimp only [α']
            rcases List.mem_append.mp hv with hvI | hvK
            · simp only [hvI, ↓reduceIte]; exact hAfix x (hA1sub x (hpEsub x hx)) v hvI
            · have hvNI : v ∉ I := hJdisj v (hpKsub v hvK)
              simp only [hvNI, ↓reduceIte]; exact hpEfix x hx v hvK)
          (hJ'eq ▸ hpMd) hA'big hB'sub hB'big hDT'

/-- **Real-Protocol Depth Lower Bound for `pebIndCNF` (`[propext, Quot.sound]`):**
For every `h ≥ 4` with `N := tri h` and `m := (128 * N) ^ 5`, every two-party `RealProtocol`
solving the falsified-clause search problem of `pebIndCNF h m` has depth `P.depth ≥ h - 1`. -/
theorem pebIndCNF_realProtocol_depth_lb (h : Nat) (hh : 4 ≤ h) :
    let N := tri h
    let m := (128 * N) ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    ∀ P : RealProtocol (XDom N m) (YDom N m) (Clause (2 * N * m)),
      (∀ x : XDom N m, ∀ y : YDom N m,
        P.eval x y ∈ pebIndCNF h m (by omega) ∧
        (P.eval x y).eval (indCombXY N m hm x y) = false) →
      h - 1 ≤ P.depth := by
  intro N m hm P hsolv
  by_contra hlt
  have hle : P.depth + 0 ≤ h - 2 := by omega
  let M := 128 * N
  have hN1 : 1 ≤ N := tri_pos (by omega)
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let α₀ : XDom N m := fun _ => ⟨0, hm⟩
  let ρ₀ : Fin N → Bool := fun _ => false
  have hA0_dense : MDense (allXDom N m) ((List.finRange N).filter fun v => decide (v ∉ ([] : List (Fin N)))) M := by
    intro K _ hKnd _ β
    have hK_leN : K.length ≤ N := by
      have h := list_nodup_len_le_of_sub K (List.finRange N) hKnd (fun v _ => List.mem_finRange v)
      rwa [List.length_finRange] at h
    have hcard := card_xFixed_le ((allXDom N m).filter (xAgree K β)) K β
      ((allXDom_nodup N m).filter _) hKnd
      (fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv))
    rw [allXDom_length]
    calc ((allXDom N m).filter (xAgree K β)).length * M ^ (4 * K.length)
        ≤ m ^ (N - K.length) * M ^ (4 * K.length) := Nat.mul_le_mul_right _ hcard
      _ ≤ m ^ (N - K.length) * m ^ K.length := by
          refine Nat.mul_le_mul_left _ ?_
          dsimp only [m]
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right hM1 (by omega)
      _ = m ^ (N - K.length + K.length) := (Nat.pow_add _ _ _).symm
      _ = m ^ N := by congr 1; omega
  have hA0_len : M ^ (5 * N - 4 * ([] : List (Fin N)).length) ≤ (allXDom N m).length * 2 ^ (2 * 0) := by
    rw [allXDom_length]
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
    dsimp only [m]; rw [← Nat.pow_mul]
  have hY0_eq : yFiber ([] : List (Fin N)) α₀ ρ₀ = allYDom N m := by simp [yFiber]
  have hDT0 : hasDTBool (pebPyrCNF h (by omega))
      (fun v => if v ∈ ([] : List (Fin N)) then some (ρ₀ v) else none)
      ((h - 2) - ([] : List (Fin N)).length) = false := by
    have hno := pebPyrCNF_no_short_dt h (by omega)
    have hrew : (fun v => if v ∈ ([] : List (Fin N)) then some (ρ₀ v) else none) =
        (fun _ => (none : Option Bool)) := funext fun _ => by simp
    rw [hrew]; simp only [List.length_nil, Nat.sub_zero]; exact hno
  exact realProtocol_walk_contra h hh P 0 [] α₀ ρ₀ (allXDom N m) (allYDom N m) hle
    List.nodup_nil (allXDom_nodup N m) (allYDom_nodup N m)
    (fun _ _ _ hv => by cases hv) hA0_dense hA0_len
    (fun y hy => by rw [hY0_eq]; exact hy)
    (by rw [hY0_eq]; simp) hDT0 (fun x _ y _ => hsolv x y)

/-! ## Section 3: Unconditional Separations `TreeCP ⊊_p DAG-CP` and `TreeCP ⋈_p DAGRes` -/

/-- **Exponential `TreeCP` Lower Bound on `pebIndCNF` (`[propext, Quot.sound]`):**
For every `h ≥ 10` with `m := (128 * tri h) ^ 5`, every tree-like Cutting Planes refutation `π`
of `pebIndCNF h m` has at least `2 ^ ((h - 8) / 2)` leaves (and size `≥ 2 ^ ((h - 8) / 2)`). -/
theorem pebIndCNF_treeCP_exp_lower_bound (h : Nat) (hh : 10 ≤ h)
    (π : TreeCPProof (pebIndCNF h ((128 * tri h) ^ 5) (by omega))) :
    2 ^ ((h - 8) / 2) ≤ π.leaves ∧ 2 ^ ((h - 8) / 2) ≤ π.size := by
  let N := tri h
  let m := (128 * N) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨T, hTsolv, hTdep, _⟩ := treeCP_to_thresholdDT π
  let P := thresholdDT_to_realProtocol (indIsAlice N m) (indEncA N m hm) (indEncB N m hm) T
  have hPsolv : ∀ x : XDom N m, ∀ y : YDom N m,
      P.eval x y ∈ pebIndCNF h m (by omega) ∧
      (P.eval x y).eval (indCombXY N m hm x y) = false := by
    intro x y
    rw [thresholdDT_to_realProtocol_eval]
    exact hTsolv (indCombXY N m hm x y)
  have hlb := pebIndCNF_realProtocol_depth_lb h (by omega) P hPsolv
  rw [thresholdDT_to_realProtocol_depth] at hlb
  have hlog : (h - 8) / 2 ≤ Nat.log 2 π.leaves := by omega
  have hpow : 2 ^ ((h - 8) / 2) ≤ π.leaves := by
    have h1 : 2 ^ ((h - 8) / 2) ≤ 2 ^ Nat.log 2 π.leaves :=
      Nat.pow_le_pow_right (by decide) hlog
    have h2 : 2 ^ Nat.log 2 π.leaves ≤ π.leaves :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt π.tree.leaves_pos)
    exact Nat.le_trans h1 h2
  exact ⟨hpow, Nat.le_trans hpow π.tree.leaves_le_size⟩

/-- Polynomial upper bound on `cnfSize (pebIndCNF h m hh)`. -/
private theorem cnfSize_pebIndCNF_le (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    cnfSize (pebIndCNF h m hh) ≤ 4 * (tri h + 1) * m ^ 3 * (m + 7) := by
  have hcl_len : ∀ C ∈ pebIndCNF h m hh, C.length + 1 ≤ m + 7 := by
    intro C hC
    dsimp only [pebIndCNF] at hC
    rcases List.mem_append.mp hC with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          simp [indPtrClause]
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
          simp [indSinkClause]
      · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h3
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        simp [indSourceClause, indTargetClause]
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h4
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
      simp [indPropClause]
  have hlen : (pebIndCNF h m hh).length ≤ 4 * (tri h + 1) * m ^ 3 := by
    have hfl_le : ∀ {α β : Type} (l : List α) (g : α → List β) (B : Nat),
        (∀ x ∈ l, (g x).length ≤ B) → (l.flatMap g).length ≤ l.length * B := by
      intro α β l g B hB
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hB x List.mem_cons_self
          have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
          omega
    have hprop_v : ∀ r c hr hc, (indPropVertexClauses h m r c hr hc).length ≤ m ^ 3 := by
      intro r c hr hc
      dsimp only [indPropVertexClauses]
      have h3 : m ^ 3 = m * (m * m) := by simp [Nat.pow_succ]; ac_rfl
      rw [h3]
      refine Nat.le_trans (hfl_le _ _ (m * m) fun a _ => ?_) (by rw [List.length_finRange])
      refine Nat.le_trans (hfl_le _ _ m fun b _ => ?_) (by rw [List.length_finRange])
      rw [List.length_map, List.length_finRange]
    have hprop_all : ((List.finRange (h - 1)).flatMap fun r =>
        (List.finRange (r.val + 1)).flatMap fun c =>
          indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤ tri h * m ^ 3 := by
      have hle_row : ∀ (k : Nat) (hk : k ≤ h - 1),
          ((List.finRange k).flatMap fun r =>
            (List.finRange (r.val + 1)).flatMap fun c =>
              indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤ tri k * m ^ 3 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            rw [List.finRange_succ_last, List.flatMap_append, List.length_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, tri_succ, Nat.add_mul]
            have hmap : ((List.finRange k).map Fin.castSucc).flatMap
                (fun r => (List.finRange (r.val + 1)).flatMap fun c =>
                  indPropVertexClauses h m r.val c.val (by omega) (by omega)) =
                (List.finRange k).flatMap (fun r =>
                  (List.finRange (r.val + 1)).flatMap fun c =>
                    indPropVertexClauses h m r.val c.val (by omega) (by omega)) := by
              rw [List.flatMap_map]; rfl
            rw [hmap]
            have h1 := ih (by omega)
            have h2 := hfl_le (List.finRange ((Fin.last k).val + 1))
              (fun c => indPropVertexClauses h m (Fin.last k).val c.val (by omega) (by omega)) (m ^ 3)
              (fun c _ => hprop_v _ _ _ _)
            rw [List.length_finRange] at h2
            change _ + _ ≤ _
            have hlast : ((Fin.last k).val + 1) * m ^ 3 = (k + 1) * m ^ 3 := rfl
            omega
      exact Nat.le_trans (hle_row (h - 1) (Nat.le_refl _))
        (Nat.mul_le_mul_right _ (tri_mono (by omega)))
    dsimp only [pebIndCNF]
    rw [List.length_append, List.length_append, List.length_append,
      List.length_map, List.length_finRange, List.length_map, List.length_finRange]
    have hsrc := hfl_le (List.finRange h)
      (fun c => (List.finRange m).map fun a => indSourceClause h m hh c a) m
      (fun c _ => by rw [List.length_map, List.length_finRange])
    rw [List.length_finRange] at hsrc
    have hm3 : m ≤ m ^ 3 := by
      calc m = m ^ 1 := (Nat.pow_one m).symm
        _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
    have hm3_1 : 1 ≤ m ^ 3 := by omega
    have hhtri : h ≤ tri h := by
      have : h = (h - 1) + 1 := by omega
      conv_rhs => rw [this, tri_succ]
      omega
    have hhm : h * m ≤ tri h * m ^ 3 := Nat.mul_le_mul hhtri hm3
    have htri1 : tri h ≤ tri h * m ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 4 * (tri h + 1) * m ^ 3 = tri h * m ^ 3 + tri h * m ^ 3 + tri h * m ^ 3 +
        tri h * m ^ 3 + 4 * m ^ 3 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]; omega
    omega
  exact Nat.le_trans (cnfSize_le (m + 7) (pebIndCNF h m hh) hcl_len)
    (Nat.mul_le_mul_right _ hlen)

/-- Helper asymptotic lemma: `2 ^ ((h - 8) / 2)` eventually exceeds `c * (B + 1) ^ k` where `B`
dominates `πCP.size + cnfSize (pebIndCNF h m) + 2 * tri h * m + 2`. -/
private theorem exp_beats_poly_pebInd (c k : Nat) :
    ∃ h : Nat, 10 ≤ h ∧
      let m := (128 * tri h) ^ 5
      c * (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
        4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k <
      2 ^ ((h - 8) / 2) := by
  have hbase : ∀ (K : Nat), ∃ h : Nat, 10 ≤ h ∧ 2 ^ K * h ^ (44 * k) < 2 ^ ((h - 8) / 2) := by
    intro K
    let s := K + 44 * k + 10
    refine ⟨2 ^ s, ?_, ?_⟩
    · calc 10 ≤ 2 ^ 4 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    · have hpow_h : (2 ^ s) ^ (44 * k) = 2 ^ (s * (44 * k)) := (Nat.pow_mul 2 s (44 * k)).symm
      rw [hpow_h, ← Nat.pow_add]
      refine Nat.pow_lt_pow_right (by decide) ?_
      have hquad : ∀ n : Nat, 10 ≤ n → 2 * (n * n) + 10 ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
            by_cases h10 : n < 10
            · have : n = 9 := by omega
              subst this; decide
            · have ih' := ih (by omega)
              have hstep : 2 * ((n + 1) * (n + 1)) + 10 ≤ 2 * (2 * (n * n) + 10) := by
                have h1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                have h2 : 4 * n ≤ n * n := by
                  have : 4 ≤ n := by omega
                  calc 4 * n = n * 4 := Nat.mul_comm 4 n
                    _ ≤ n * n := Nat.mul_le_mul_left n this
                rw [h1]; omega
              rw [Nat.pow_succ, Nat.mul_two]
              omega
      have hs10 : 10 ≤ s := by omega
      have hq := hquad s hs10
      have hK_le : K + s * (44 * k) < s * s := by
        have h1 : 44 * k + 1 ≤ s := by omega
        have h2 : K < s := by omega
        calc K + s * (44 * k) < s + s * (44 * k) := Nat.add_lt_add_right h2 _
          _ = s * (44 * k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ s * s := Nat.mul_le_mul_left s h1
      omega
  obtain ⟨h, hh10, hbig⟩ := hbase (c + 153 * k + 1)
  refine ⟨h, hh10, ?_⟩
  dsimp only
  let m := (128 * tri h) ^ 5
  have htri_le : tri h ≤ h * h := by
    dsimp only [tri]
    have h1 : h * (h + 1) ≤ 2 * (h * h) := by
      have : h ≤ h * h := Nat.le_mul_of_pos_right h (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  have htri1_le : tri h + 1 ≤ 2 * (h * h) := by
    have : 1 ≤ h * h := by
      have h1 : 1 ≤ h := by omega
      exact Nat.mul_le_mul h1 h1
    omega
  have hhh : 1 ≤ h := by omega
  have hm_le : m ≤ 2 ^ 35 * h ^ 10 := by
    dsimp only [m]
    calc (128 * tri h) ^ 5
        ≤ (128 * (h * h)) ^ 5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ htri_le) 5
      _ = 128 ^ 5 * (h * h) ^ 5 := Nat.mul_pow _ _ 5
      _ = 2 ^ 35 * h ^ 10 := by
          have h1 : 128 ^ 5 = 2 ^ 35 := by decide
          have h2 : (h * h) ^ 5 = h ^ 10 := by
            rw [← Nat.pow_two, ← Nat.pow_mul]
          rw [h1, h2]
  have hf1 : 12 * tri h * m + 2 ≤ 2 ^ 40 * h ^ 12 := by
    have h1 : 12 * tri h * m ≤ 12 * (h * h) * (2 ^ 35 * h ^ 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 htri_le) hm_le
    have h2 : 12 * (h * h) * (2 ^ 35 * h ^ 10) = (12 * 2 ^ 35) * h ^ 12 := by
      have : h * h * h ^ 10 = h ^ 12 := by
        rw [← Nat.pow_two, ← Nat.pow_add]
      calc 12 * (h * h) * (2 ^ 35 * h ^ 10) = (12 * 2 ^ 35) * (h * h * h ^ 10) := by ac_rfl
        _ = (12 * 2 ^ 35) * h ^ 12 := by rw [this]
    have h3 : 2 ≤ 2 ^ 35 * h ^ 12 := by
      have : 1 ≤ h ^ 12 := Nat.pow_pos hhh
      calc 2 ≤ 2 ^ 35 * 1 := by decide
        _ ≤ 2 ^ 35 * h ^ 12 := Nat.mul_le_mul_left _ this
    have h4 : 12 * 2 ^ 35 + 2 ^ 35 ≤ 2 ^ 40 := by decide
    calc 12 * tri h * m + 2
        ≤ (12 * 2 ^ 35) * h ^ 12 + 2 ^ 35 * h ^ 12 := Nat.add_le_add (h2 ▸ h1) h3
      _ = (12 * 2 ^ 35 + 2 ^ 35) * h ^ 12 := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ 40 * h ^ 12 := Nat.mul_le_mul_right _ h4
  have hf2 : 10 * (tri h + 1) * m ^ 3 ≤ 2 ^ 110 * h ^ 32 := by
    have hm3 : m ^ 3 ≤ 2 ^ 105 * h ^ 30 := by
      calc m ^ 3
          ≤ (2 ^ 35 * h ^ 10) ^ 3 := Nat.pow_le_pow_left hm_le 3
        _ = (2 ^ 35) ^ 3 * (h ^ 10) ^ 3 := Nat.mul_pow _ _ 3
        _ = 2 ^ 105 * h ^ 30 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : 10 * (tri h + 1) * m ^ 3 ≤ 10 * (2 * (h * h)) * (2 ^ 105 * h ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 10 htri1_le) hm3
    have h2 : 10 * (2 * (h * h)) * (2 ^ 105 * h ^ 30) = (20 * 2 ^ 105) * h ^ 32 := by
      have hpow32 : h * h * h ^ 30 = h ^ 32 := by rw [← Nat.pow_two, ← Nat.pow_add]
      have h20 : 10 * 2 = 20 := rfl
      calc 10 * (2 * (h * h)) * (2 ^ 105 * h ^ 30)
          = (10 * 2 * 2 ^ 105) * (h * h * h ^ 30) := by ac_rfl
        _ = (20 * 2 ^ 105) * h ^ 32 := by rw [h20, hpow32]
    have h3 : 20 * 2 ^ 105 ≤ 2 ^ 110 := by
      have : 20 ≤ 2 ^ 5 := by decide
      calc 20 * 2 ^ 105 ≤ 2 ^ 5 * 2 ^ 105 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 110 := (Nat.pow_add 2 5 105).symm
    exact Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_right _ h3)
  have hprod : (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) ≤ 2 ^ 150 * h ^ 44 := by
    calc (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3)
        ≤ (2 ^ 40 * h ^ 12) * (2 ^ 110 * h ^ 32) := Nat.mul_le_mul hf1 hf2
      _ = (2 ^ 40 * 2 ^ 110) * (h ^ 12 * h ^ 32) := by ac_rfl
      _ = 2 ^ 150 * h ^ 44 := by rw [← Nat.pow_add, ← Nat.pow_add]
  have hcnf_le : 4 * (tri h + 1) * m ^ 3 * (m + 7) ≤ 2 ^ 150 * h ^ 44 := by
    have h1 : 4 * (tri h + 1) * m ^ 3 ≤ 10 * (tri h + 1) * m ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have h2 : m + 7 ≤ 12 * tri h * m + 2 := by
      have htri1 : 1 ≤ tri h := tri_pos (by omega)
      have hm1 : 1 ≤ m := Nat.pow_pos (by omega)
      have h12 : 12 * m ≤ 12 * tri h * m := by
        calc 12 * m = 12 * 1 * m := by rw [Nat.mul_one]
          _ ≤ 12 * tri h * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 12 htri1)
      omega
    exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by rw [Nat.mul_comm]; exact hprod)
  have hsmall : 3 + (2 * tri h * m + 2) ≤ 2 ^ 150 * h ^ 44 := by
    have h1 : 2 * tri h * m + 2 ≤ 12 * tri h * m + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ (by decide))) 2
    have h2 : 1 ≤ 10 * (tri h + 1) * m ^ 3 := by
      have : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
      have : 1 ≤ m ^ 3 := Nat.pow_pos this
      have : 1 ≤ 10 * (tri h + 1) := by omega
      exact Nat.mul_le_mul this ‹1 ≤ m ^ 3›
    have h3 : 12 * tri h * m + 2 ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) :=
      Nat.le_mul_of_pos_right _ h2
    have h4 : 3 ≤ 2 ^ 150 * h ^ 44 := by
      have : 1 ≤ h ^ 44 := Nat.pow_pos hhh
      have : 3 ≤ 2 ^ 150 := Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      calc 3 ≤ 2 ^ 150 * 1 := by omega
        _ ≤ 2 ^ 150 * h ^ 44 := Nat.mul_le_mul_left _ ‹1 ≤ h ^ 44›
    have h5 : 2 * tri h * m + 2 + 3 ≤ 2 ^ 150 * h ^ 44 + 2 ^ 150 * h ^ 44 := by omega
    -- Even simpler: `3 + (2 * tri h * m + 2) ≤ 2 ^ 151 * h ^ 44` below.
    have h6 : 2 * tri h * m + 5 ≤ 12 * tri h * m + 2 := by
      have htri1 : 1 ≤ tri h := tri_pos (by omega)
      have hm1 : 1 ≤ m := Nat.pow_pos (by omega)
      have : 10 ≤ 10 * (tri h * m) := Nat.le_mul_of_pos_right 10 (Nat.mul_pos htri1 hm1)
      have : 12 * tri h * m = 2 * tri h * m + 10 * (tri h * m) := by
        rw [Nat.mul_assoc 2, Nat.mul_assoc 12, ← Nat.add_mul]
      omega
    omega
  have htot : ((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
      4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 ≤ 2 ^ 153 * h ^ 44 := by
    have h8 : 4 * 2 ^ 150 ≤ 2 ^ 153 := by
      have : 4 ≤ 2 ^ 3 := by decide
      calc 4 * 2 ^ 150 ≤ 2 ^ 3 * 2 ^ 150 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 153 := (Nat.pow_add 2 3 150).symm
    have h4 : 4 * (2 ^ 150 * h ^ 44) ≤ 2 ^ 153 * h ^ 44 := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h8
    omega
  have hc_le : c ≤ 2 ^ (c + 1) := by
    clear htot hbig
    induction c with
    | zero => decide
    | succ c ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        have : 1 ≤ 2 ^ (c + 1) := Nat.pow_pos (by decide)
        omega
  have hpow_tot : (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
      4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k ≤
      2 ^ (153 * k) * h ^ (44 * k) := by
    calc (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
          4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k
        ≤ (2 ^ 153 * h ^ 44) ^ k := Nat.pow_le_pow_left htot k
      _ = (2 ^ 153) ^ k * (h ^ 44) ^ k := Nat.mul_pow _ _ k
      _ = 2 ^ (153 * k) * h ^ (44 * k) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hmul : c * (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
      4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k ≤
      2 ^ (c + 153 * k + 1) * h ^ (44 * k) := by
    calc c * (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
          4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2) ^ k
        ≤ 2 ^ (c + 1) * (2 ^ (153 * k) * h ^ (44 * k)) := Nat.mul_le_mul hc_le hpow_tot
      _ = (2 ^ (c + 1) * 2 ^ (153 * k)) * h ^ (44 * k) := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (c + 1 + 153 * k) * h ^ (44 * k) := by rw [← Nat.pow_add]
      _ = 2 ^ (c + 153 * k + 1) * h ^ (44 * k) := by congr 2; omega
  exact Nat.lt_of_le_of_lt hmul hbig

/-- **Unconditional Separation `TreeCP ≰_p DAGRes` (`[propext, Quot.sound]`):**
Tree-like Cutting Planes does not polynomially simulate DAG Resolution, witnessed by the
`IND_m`-lifted pyramid pebbling contradictions `pebIndCNF h ((128 * tri h) ^ 5)`. -/
theorem treeCP_cannot_p_simulate_dagRes : ¬ PSimulates treeCPSystem dagResSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨h, hh10, hbig⟩ := exp_beats_poly_pebInd c k
  dsimp only at hbig
  let m := (128 * tri h) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨πDag, hπDag⟩ := pebIndCNF_dagRes_poly h m (by omega) hm
  obtain ⟨πTree, hπTree⟩ := hsim πDag
  have hlb := (pebIndCNF_treeCP_exp_lower_bound h hh10 πTree).2
  have hcnf := cnfSize_pebIndCNF_le h m (by omega) hm
  have hle_B : πDag.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2 ≤
      ((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
        4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 := by
    have h1 : 1 ≤ 12 * tri h * m + 2 := by omega
    have h2 : 10 * (tri h + 1) * m ^ 3 ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) := by
      calc 10 * (tri h + 1) * m ^ 3 = 1 * (10 * (tri h + 1) * m ^ 3) := (Nat.one_mul _).symm
        _ ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) := Nat.mul_le_mul_right _ h1
    omega
  have hup : c * (πDag.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2) ^ k <
      2 ^ ((h - 8) / 2) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle_B k)) hbig
  change πTree.size ≤ c * (πDag.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2) ^ k
    at hπTree
  omega

/-- **Unconditional Separation `TreeCP ≰_p DAG-CP` (`[propext, Quot.sound]`):**
Tree-like Cutting Planes does not polynomially simulate DAG Cutting Planes, witnessed by
`pebIndCNF h ((128 * tri h) ^ 5)`. -/
theorem treeCP_cannot_p_simulate_dagCP : ¬ PSimulates treeCPSystem cuttingPlanesSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨h, hh10, hbig⟩ := exp_beats_poly_pebInd c k
  dsimp only at hbig
  let m := (128 * tri h) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨πCP, hπCP⟩ := pebIndCNF_cp_poly h m (by omega) hm
  obtain ⟨πTree, hπTree⟩ := hsim πCP
  have hlb := (pebIndCNF_treeCP_exp_lower_bound h hh10 πTree).2
  have hcnf := cnfSize_pebIndCNF_le h m (by omega) hm
  have hle_B : πCP.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2 ≤
      ((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
        4 * (tri h + 1) * m ^ 3 * (m + 7) + 2 * tri h * m + 2 := by omega
  have hup : c * (πCP.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2) ^ k <
      2 ^ ((h - 8) / 2) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle_B k)) hbig
  change πTree.size ≤ c * (πCP.size + cnfSize (pebIndCNF h m (by omega)) + 2 * tri h * m + 2) ^ k
    at hπTree
  omega

/-- **Strict Tree-vs-DAG Separation for Cutting Planes (`TreeCP ⊊_p DAG-CP`, `[propext, Quot.sound]`):**
DAG Cutting Planes polynomially simulates Tree-like Cutting Planes (`dagCP_p_simulates_treeCP`),
whereas Tree-like Cutting Planes does not polynomially simulate DAG Cutting Planes
(`treeCP_cannot_p_simulate_dagCP`). -/
theorem treeCP_strictly_p_dominated_by_dagCP :
    PSimulates cuttingPlanesSystem treeCPSystem ∧ ¬ PSimulates treeCPSystem cuttingPlanesSystem :=
  ⟨dagCP_p_simulates_treeCP, treeCP_cannot_p_simulate_dagCP⟩

/-- **Strict Incomparability of Tree-like Cutting Planes and DAG Resolution (`TreeCP ⋈_p DAGRes`,
`[propext, Quot.sound]`):**
Neither system polynomially simulates the other: `PHP_n` separates `TreeCP` over `DAGRes`
(`dagRes_cannot_p_simulate_treeCP`), while `pebIndCNF` separates `DAGRes` over `TreeCP`
(`treeCP_cannot_p_simulate_dagRes`). -/
theorem treeCP_incomparable_dagRes :
    ¬ PSimulates treeCPSystem dagResSystem ∧ ¬ PSimulates dagResSystem treeCPSystem :=
  ⟨treeCP_cannot_p_simulate_dagRes, dagRes_cannot_p_simulate_treeCP⟩

end PNP.TreeCPVsDAGCP

