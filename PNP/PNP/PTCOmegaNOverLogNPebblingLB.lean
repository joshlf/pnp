/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PTCPebblingExpansionSubgraphCore
import PNP.BSIWExpTreeVsLinearDAGSeparation
import PNP.TreeVsDAGNearOptimalResolutionAtlas

/-!
# Paul–Tarjan–Celoni `Ω(n / log n)` Black Pebbling Lower Bound and BSIW Separation Discharge

This module proves the Paul–Tarjan–Celoni (1976/1977) / Gilbert–Tarjan (1978) `Ω(n / log n)`
black-pebbling lower bound on linear-size fan-in-2 DAGs, establishes matching upper bounds
(including exact `Θ(m / log m)` tightness on the constructed family and the general fan-in-2
Valiant-cut pebbling upper bound), bridges black pebbling to the Ben-Sasson–Impagliazzo–Wigderson
(BSIW, 2004) vertex-decision game, and instantiates both `HardBlackPebblingFamily` and
`HardVertexGameFamily` without extra hypotheses.

## Main results

1. **Paul–Tarjan–Celoni `Ω(m / log m)` Lower Bound (`Section 1`):**
   - `ptcGraph_blackPebblable_lb`: every black pebbling of `iodagToPebDAG (ptcGraph i) _ pad`
     with budget `s` satisfies `2 ^ i ≤ s + 1`.
   - `ptcPebDAG m`: linear-size fan-in-2 pebbling DAG at scale
     `ptcScale m := Nat.log 2 (m / (Nat.log 2 m + 1))`, satisfying
     `m ≤ (ptcPebDAG m).numVerts ≤ 205002 * (m + 1)`.
   - `ptc_black_pebbling_omega_n_over_log_n`: every `s`-pebble black pebbling of `ptcPebDAG m`
     satisfies `m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)`.
   - `ptcHardBlackPebblingFamily`: concrete inhabitant of
     `BSIWGraphPebblingHardDAGCore.HardBlackPebblingFamily` (`sizeConst = 205002`, `pebConst = 2`).
2. **Matching Pebbling Upper Bounds (`Section 2`):**
   - `pebDAG_cut_height_blackPebblable`: any `IsCutHeight (pebToIdxDAG G) K D ht` compiles to a
     black pebbling of `G` with `K.card + D` pebbles.
   - `pebDAG_valiant_black_pebbling_ub`: every fan-in-2 `PebDAG` with `numVerts ≤ 2 ^ r` and
     every `s ≤ r` admits a black pebbling with `k + 2 ^ (r - s)` pebbles where
     `k * (r - s + 1) ≤ 2 * s * numVerts` (yielding `O(N log log N / log N)` for general DAGs via
     Valiant depth reduction; note that the sharper general-DAG `O(N / log N)` Hopcroft–Paul–Valiant
     bound is not formalized here).
   - `ptcPebDAG_black_pebbling_ub`: recursive pebbling of `ptcGraph i` using `≤ 206000 * 2 ^ i + 3`
     pebbles, giving exact `Θ(m / log m)` black pebbling price on `ptcPebDAG m`
     (`ptcPebDAG_theta_n_over_log_n`).
3. **Black Pebbling to Vertex-Decision Game & BSIW Separation (`Section 3`):**
   - `blackPebblable_of_not_surv`: `¬ Surv G (emptyLab G) k → BlackPebblable G k` (proved by
     induction on `k`, maintaining all `true`-labeled vertices as permanent pebbles).
   - `ptcHardVertexGameFamily`: concrete inhabitant of
     `BSIWExpTreeVsLinearDAGSeparation.HardVertexGameFamily` (`sizeConst = 205002`, `gameConst = 5`).
   - `bsiw_ptc_near_optimal_separation`: explicit `O(m)`-clause `6`-CNF family
     `pebXorCNF (ptcPebDAG m)` with linear `O(m)` DAG-like resolution refutations and
     `2 ^ (m / (5 * (Nat.log 2 m + 1)))` tree-like resolution lower bound.

## References

- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1), 239–251 (`doi:10.1007/bf01683275`; STOC 1976, pp. 149–163).
- John R. Gilbert and Robert Endre Tarjan (1978), *Variations of a pebble game on graphs*,
  Technical Report STAN-CS-78-661, Stanford University.
- Leslie G. Valiant (1977), *Graph-theoretic arguments in low-level complexity*, MFCS 1977,
  LNCS 53, 162–176.
- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603 (`doi:10.1007/s00493-004-0036-5`).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP

namespace PTCOmegaNOverLogNPebblingLB

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.BSIWExpTreeVsLinearDAGSeparation
open PNP.SuperconcentratorGraphCore
open PNP.PTCPebblingExpansionSubgraphCore

/-! ## Section 1: Paul–Tarjan–Celoni `Ω(m / log m)` Lower Bound and `HardBlackPebblingFamily` -/

/-- **Level-`i` black pebbling lower bound for `ptcGraph i`.**
Any black pebbling of `iodagToPebDAG (ptcGraph i) (ptcN_pos i) pad` with budget `s` satisfies
`2 ^ i ≤ s + 1`. -/
theorem ptcGraph_blackPebblable_lb (i pad s : Nat)
    (h : BlackPebblable (iodagToPebDAG (ptcGraph i) (ptcN_pos i) pad) s) :
    2 ^ i ≤ s + 1 := by
  obtain ⟨tr⟩ := h
  let P := blackPebTrace_toPebSeq tr
  let φ := iodagToPebDAG_subDAG (ptcGraph i) (ptcN_pos i) pad
  by_contra hlt
  push Not at hlt
  have hpeb0 : (P.cfg 0 ∩ φ.verts).card ≤ 3 * ptcM i := by
    rw [blackPebTrace_toPebSeq_init tr, Finset.empty_inter, Finset.card_empty]
    exact Nat.zero_le _
  have hpebEnd : (P.cfg P.len ∩ φ.verts).card ≤ 3 * ptcM i := by
    have hle1 : (P.cfg P.len ∩ φ.verts).card ≤ (P.cfg P.len).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle2 : (P.cfg P.len).card ≤ s + 1 := blackPebTrace_toPebSeq_card_le tr P.len
    change _ ≤ 3 * 2 ^ i
    omega
  have hBcard : 80 * ptcM i ≤ (Finset.univ : Finset (Fin (ptcN i))).card := by
    rw [Finset.card_univ, Fintype.card_fin, ptcN_eq i]
    change 80 * 2 ^ i ≤ 200 * 2 ^ i
    omega
  have hB : ∀ j ∈ (Finset.univ : Finset (Fin (ptcN i))),
      PebbledIn P 0 P.len (φ.map ((ptcGraph i).out j)) :=
    fun j _ => iodagToPebDAG_all_outputs_pebbled (ptcGraph i) (ptcN_pos i) pad tr j
  obtain ⟨σ₀, τ₀, _, _, hσ₀τ₀, hτ₀len, hge, _, _⟩ :=
    ptc_interval_lemma i φ P (Nat.zero_le P.len) le_rfl Finset.univ hpeb0 hpebEnd hBcard hB
  have hAt := hge σ₀ le_rfl hσ₀τ₀
  have hle1 : (P.cfg σ₀ ∩ φ.verts).card ≤ (P.cfg σ₀).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hle2 : (P.cfg σ₀).card ≤ s + 1 := blackPebTrace_toPebSeq_card_le tr σ₀
  change 2 ^ i ≤ (P.cfg σ₀ ∩ φ.verts).card at hAt
  omega

/-- Recursion level `ptcScale m := Nat.log 2 (m / (Nat.log 2 m + 1))` selected for size parameter `m`. -/
def ptcScale (m : Nat) : Nat :=
  Nat.log 2 (m / (Nat.log 2 m + 1))

/-- **Paul–Tarjan–Celoni linear-size fan-in-2 pebbling DAG family `ptcPebDAG m`.**
Embeds `ptcGraph (ptcScale m)` into a single-sink fan-in-2 `PebDAG` with `m` isolated padding
sources so that `m ≤ numVerts ≤ 205002 * (m + 1)`. -/
noncomputable def ptcPebDAG (m : Nat) : PebDAG :=
  iodagToPebDAG (ptcGraph (ptcScale m)) (ptcN_pos (ptcScale m)) m

/-- Scale-size arithmetic bound: `(ptcScale m + 1) * 2 ^ ptcScale m ≤ m + 1` for all `m`. -/
theorem ptcScale_mul_pow_le (m : Nat) : (ptcScale m + 1) * 2 ^ ptcScale m ≤ m + 1 := by
  unfold ptcScale
  set L := Nat.log 2 m + 1
  set q := m / L
  set i := Nat.log 2 q
  by_cases hq : q = 0
  · have hi : i = 0 := by simp [i, hq]
    rw [hi]
    omega
  · have hpow : 2 ^ i ≤ q := Nat.pow_log_le_self 2 hq
    have hq_le : q ≤ m := Nat.div_le_self m L
    have hi_le : i ≤ Nat.log 2 m := Nat.log_mono_right hq_le
    have hi1 : i + 1 ≤ L := by omega
    have hmul : (i + 1) * 2 ^ i ≤ L * q := Nat.mul_le_mul hi1 hpow
    have hdiv : L * q ≤ m := Nat.mul_div_le m L
    omega

/-- Vertex-count lower bound: `m ≤ (ptcPebDAG m).numVerts`. -/
theorem ptcPebDAG_numVerts_ge (m : Nat) : m ≤ (ptcPebDAG m).numVerts := by
  change m ≤ 1 + (ptcGraph (ptcScale m)).size + ptcN (ptcScale m) + m
  omega

/-- Vertex-count linear upper bound: `(ptcPebDAG m).numVerts ≤ 205002 * (m + 1)`. -/
theorem ptcPebDAG_numVerts_le (m : Nat) : (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) := by
  set i := ptcScale m
  change 1 + (ptcGraph i).size + ptcN i + m ≤ 205002 * (m + 1)
  have hsz := ptcGraph_size_le i
  have hN : ptcN i = 200 * 2 ^ i := ptcN_eq i
  have hpow_le : 2 ^ i ≤ (i + 1) * 2 ^ i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
  have hsc : (i + 1) * 2 ^ i ≤ m + 1 := ptcScale_mul_pow_le m
  have h1 : 204800 * (i + 1) * 2 ^ i = 204800 * ((i + 1) * 2 ^ i) := by ring
  omega

/-- **Paul–Tarjan–Celoni (1976/1977) `Ω(m / log m)` Black Pebbling Lower Bound.**
Every black pebbling of the linear-size fan-in-2 DAG `ptcPebDAG m` using `s` pebbles satisfies
`m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)`. -/
theorem ptc_black_pebbling_omega_n_over_log_n (m s : Nat)
    (h : BlackPebblable (ptcPebDAG m) s) :
    m ≤ 2 * (s + 1) * (Nat.log 2 m + 1) := by
  have hlb : 2 ^ ptcScale m ≤ s + 1 := ptcGraph_blackPebblable_lb (ptcScale m) m s h
  set L := Nat.log 2 m + 1
  set q := m / L
  set i := ptcScale m
  have hL_pos : 1 ≤ L := by omega
  have hdiv_lt : m < (q + 1) * L := by
    have hmod : m % L < L := Nat.mod_lt m hL_pos
    have hdm : L * q + m % L = m := Nat.div_add_mod m L
    have heq : (q + 1) * L = L * q + L := by ring
    omega
  by_cases hq : q = 0
  · have hm_lt : m < L := by rw [hq] at hdiv_lt; omega
    have h1 : L ≤ 2 * (s + 1) * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  · have hq_lt : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) q
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
    have hq1 : q + 1 ≤ 2 * (s + 1) := by omega
    have hmul : (q + 1) * L ≤ 2 * (s + 1) * L := Nat.mul_le_mul_right L hq1
    omega

/-- **Concrete discharge of `BSIWGraphPebblingHardDAGCore.HardBlackPebblingFamily`.** -/
noncomputable def ptcHardBlackPebblingFamily : HardBlackPebblingFamily where
  G := ptcPebDAG
  sizeConst := 205002
  pebConst := 2
  size_le := ptcPebDAG_numVerts_le
  size_ge := ptcPebDAG_numVerts_ge
  peb_lb := ptc_black_pebbling_omega_n_over_log_n

/-- Instantiation of `BSIWGraphPebblingHardDAGCore.hardFamily_price_sandwich` on `ptcPebDAG`. -/
theorem ptc_hardFamily_price_sandwich (m : Nat) :
    BlackPebblable (ptcPebDAG m) (205002 * (m + 1)) ∧
    ∀ s, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1) :=
  hardFamily_price_sandwich ptcHardBlackPebblingFamily m

/-! ## Section 2: Pebbling Segments, Valiant-Cut Upper Bound, and Tight `Θ(m / log m)` Bound -/

/-- A valid multi-step black pebbling segment from configuration `S` to configuration `T` within
pebble budget `s` on a `PebDAG`. -/
structure BlackPebSeg (G : PebDAG) (s : Nat) (S T : List (Fin G.numVerts)) where
  -- Non-empty sequence of configurations.
  configs : List (List (Fin G.numVerts))
  -- Non-emptiness witness.
  nonempty : configs ≠ []
  -- Initial configuration equals `S`.
  head_eq : configs.head nonempty = S
  -- Final configuration equals `T`.
  last_eq : configs.getLast nonempty = T
  -- Every consecutive transition is a valid `BlackPebStep G s`.
  steps_valid : ∀ (i : Nat) (hi : i + 1 < configs.length),
    BlackPebStep G s (configs[i]'(Nat.lt_of_succ_lt hi)) (configs[i + 1]'hi)

/-- Zero-step reflexive segment from `S` to `S`. -/
def BlackPebSeg.refl {G : PebDAG} {s : Nat} (S : List (Fin G.numVerts)) : BlackPebSeg G s S S where
  configs := [S]
  nonempty := by simp
  head_eq := rfl
  last_eq := rfl
  steps_valid := fun i hi => by simp at hi

/-- One-step segment built from a single `BlackPebStep G s S T`. -/
def BlackPebSeg.single {G : PebDAG} {s : Nat} {S T : List (Fin G.numVerts)}
    (st : BlackPebStep G s S T) : BlackPebSeg G s S T where
  configs := [S, T]
  nonempty := by simp
  head_eq := rfl
  last_eq := rfl
  steps_valid := fun i hi => by
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact st

/-- Relax the pebble budget of a `BlackPebSeg` from `s` to any `s' ≥ s`. -/
def BlackPebSeg.relax {G : PebDAG} {s s' : Nat} {S T : List (Fin G.numVerts)}
    (seg : BlackPebSeg G s S T) (hs : s ≤ s') : BlackPebSeg G s' S T where
  configs := seg.configs
  nonempty := seg.nonempty
  head_eq := seg.head_eq
  last_eq := seg.last_eq
  steps_valid := fun i hi =>
    match seg.steps_valid i hi with
    | .del hsub => .del hsub
    | .place v hlen hsub hpars => .place v (le_trans hlen hs) hsub hpars

/-- Concatenate two composable segments `S → M` and `M → T`. -/
def BlackPebSeg.trans {G : PebDAG} {s : Nat} {S M T : List (Fin G.numVerts)}
    (seg1 : BlackPebSeg G s S M) (seg2 : BlackPebSeg G s M T) : BlackPebSeg G s S T := by
  cases h2 : seg2.configs with
  | nil => exact absurd h2 seg2.nonempty
  | cons hd2 tl2 =>
      have hhd2 : hd2 = M := by
        have := seg2.head_eq
        simp only [h2, List.head_cons] at this
        exact this
      refine {
        configs := seg1.configs ++ tl2
        nonempty := by intro h; exact seg1.nonempty (List.append_eq_nil_iff.mp h).1
        head_eq := by
          rw [List.head_append_of_ne_nil seg1.nonempty]
          exact seg1.head_eq
        last_eq := by
          cases tl2 with
          | nil =>
              simp only [List.append_nil]
              have hlast2 : hd2 = T := by
                have := seg2.last_eq
                simp only [h2, List.getLast_singleton] at this
                exact this
              exact seg1.last_eq.trans (hhd2.symm.trans hlast2)
          | cons y ys =>
              rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y ys)]
              have hlast2 := seg2.last_eq
              simp only [h2, List.getLast_cons (List.cons_ne_nil y ys)] at hlast2
              exact hlast2
        steps_valid := by
          intro i hi
          let cs := seg1.configs ++ tl2
          change BlackPebStep G s (cs[i]'(Nat.lt_of_succ_lt hi)) (cs[i + 1]'hi)
          have hi' : i + 1 < seg1.configs.length + tl2.length := by
            rwa [List.length_append] at hi
          have hi0 : i < cs.length := Nat.lt_of_succ_lt hi
          by_cases h1 : i + 1 < seg1.configs.length
          · have hi1 : i < seg1.configs.length := Nat.lt_of_succ_lt h1
            have heq1 : cs[i]'hi0 = seg1.configs[i]'hi1 := List.getElem_append_left hi1
            have heq2 : cs[i + 1]'hi = seg1.configs[i + 1]'h1 := List.getElem_append_left h1
            rw [heq1, heq2]
            exact seg1.steps_valid i h1
          · by_cases hmid : i + 1 = seg1.configs.length
            · have hi1 : i < seg1.configs.length := by omega
              have htl_pos : 0 < tl2.length := by omega
              have heq1 : cs[i]'hi0 = M := by
                rw [show cs[i]'hi0 = seg1.configs[i]'hi1 from List.getElem_append_left hi1]
                have := seg1.last_eq
                rw [List.getLast_eq_getElem] at this
                convert this using 2; omega
              have heq2 : cs[i + 1]'hi = tl2[0]'htl_pos := by
                rw [show cs[i + 1]'hi = tl2[i + 1 - seg1.configs.length]'(by omega) from
                  List.getElem_append_right (by omega)]
                congr 1; omega
              rw [heq1, heq2]
              have hst0 := seg2.steps_valid 0 (by rw [h2]; simp; omega)
              simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ, hhd2] at hst0
              exact hst0
            · have hge : seg1.configs.length ≤ i := by omega
              let j := i - seg1.configs.length
              have hj0 : j < tl2.length := by omega
              have hj1 : j + 1 < tl2.length := by omega
              have heq1 : cs[i]'hi0 = tl2[j]'hj0 := List.getElem_append_right hge
              have heq2 : cs[i + 1]'hi = tl2[j + 1]'hj1 := by
                rw [show cs[i + 1]'hi = tl2[i + 1 - seg1.configs.length]'(by omega) from
                  List.getElem_append_right (by omega)]
                congr 1; omega
              rw [heq1, heq2]
              have hst := seg2.steps_valid (j + 1) (by rw [h2]; simp; omega)
              simp only [h2, List.getElem_cons_succ] at hst
              exact hst
      }

/-- Convert a segment from `[]` to a configuration containing `G.sink` into a `BlackPebTrace G s`. -/
def BlackPebSeg.toTrace {G : PebDAG} {s : Nat} {T : List (Fin G.numVerts)}
    (seg : BlackPebSeg G s [] T) (hsink : G.sink ∈ T) : BlackPebTrace G s where
  configs := seg.configs
  nonempty := seg.nonempty
  init_nil := seg.head_eq
  sink_final := by rw [seg.last_eq]; exact hsink
  steps_valid := seg.steps_valid

/- **Cut-height recursive pebbling helper.**
Given `IsCutHeight (pebToIdxDAG G) K D ht`, any vertex `v`, and any permanent pebble list `P`
already containing all cut vertices `< v`, we can pebble `v` on top of `P` using budget
`P.length + ht v.val + 1`. -/
private noncomputable def pebSegOfCutHeight (G : PebDAG) (K : Finset Nat) (D : Nat)
    (ht : Nat → Nat) (hcut : IsCutHeight (pebToIdxDAG G) K D ht) :
    ∀ (d : Nat) (v : Fin G.numVerts), ht v.val ≤ d →
    ∀ (P : List (Fin G.numVerts)),
    (∀ x : Fin G.numVerts, x.val ∈ K → x.val < v.val → x ∈ P) →
    BlackPebSeg G (P.length + d + 1) P (v :: P)
  | d, v, hvd, P, hP => by
      cases hpar : G.parents v with
      | none =>
          exact BlackPebSeg.single (BlackPebStep.place v (by omega)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxP
              · exact Or.inl rfl
              · exact Or.inr hxP)
            (fun _ _ h => by rw [hpar] at h; cases h))
      | some uw =>
          rcases uw with ⟨u, w⟩
          have hac := G.acyclic v u w hpar
          have hu_pred : u.val ∈ (pebToIdxDAG G).preds v.val := by
            change u.val ∈ pebPreds G v.val
            unfold pebPreds
            simp only [v.isLt, ↓reduceDIte, Fin.eta, hpar, List.mem_cons, true_or]
          have hw_pred : w.val ∈ (pebToIdxDAG G).preds v.val := by
            change w.val ∈ pebPreds G v.val
            unfold pebPreds
            simp only [v.isLt, ↓reduceDIte, Fin.eta, hpar, List.mem_cons, or_true, true_or]
          -- First ensure `u` is pebbled, obtaining `P1` with `u ∈ P1`, `P ⊆ P1`, `P1.length ≤ P.length + 1`.
          have hstepU : ∃ (P1 : List (Fin G.numVerts)),
              Nonempty (BlackPebSeg G (P.length + d + 1) P P1) ∧
              u ∈ P1 ∧ (∀ x ∈ P, x ∈ P1) ∧ P1.length ≤ P.length + 1 ∧
              (P1 = P ∨ 1 ≤ d) := by
            by_cases huP : u ∈ P
            · exact ⟨P, ⟨BlackPebSeg.refl P⟩, huP, fun _ h => h, by omega, Or.inl rfl⟩
            · have huK : u.val ∉ K := fun h => huP (hP u h hac.1)
              have hu_ht : ht u.val < ht v.val := hcut.2 v.val v.isLt u.val hu_pred huK
              cases d with
              | zero => omega
              | succ d' =>
                  have segU := pebSegOfCutHeight G K D ht hcut d' u (by omega) P
                    (fun x hx hxu => hP x hx (by omega))
                  refine ⟨u :: P, ⟨segU.relax (by omega)⟩, List.mem_cons_self,
                    fun _ h => List.mem_cons_of_mem _ h, by simp, Or.inr (by omega)⟩
          -- Use `Classical.choice` to extract `P1` and `seg1`.
          let P1 := Classical.choose hstepU
          have hP1 := Classical.choose_spec hstepU
          let seg1 : BlackPebSeg G (P.length + d + 1) P P1 := Classical.choice hP1.1
          have hu1 : u ∈ P1 := hP1.2.1
          have hPsub1 : ∀ x ∈ P, x ∈ P1 := hP1.2.2.1
          have hlen1 : P1.length ≤ P.length + 1 := hP1.2.2.2.1
          have hd1 : P1 = P ∨ 1 ≤ d := hP1.2.2.2.2
          -- Next ensure `w` is pebbled on top of `P1`, obtaining `P2`.
          have hstepW : ∃ (P2 : List (Fin G.numVerts)),
              Nonempty (BlackPebSeg G (P.length + d + 1) P1 P2) ∧
              u ∈ P2 ∧ w ∈ P2 ∧ (∀ x ∈ P, x ∈ P2) ∧ P2.length ≤ P.length + d + 1 := by
            by_cases hw1 : w ∈ P1
            · refine ⟨P1, ⟨BlackPebSeg.refl P1⟩, hu1, hw1, hPsub1, ?_⟩
              rcases hd1 with hP1eq | hdpos
              · rw [hP1eq]; omega
              · omega
            · have hwP : w ∉ P := fun h => hw1 (hPsub1 w h)
              have hwK : w.val ∉ K := fun h => hwP (hP w h hac.2)
              have hw_ht : ht w.val < ht v.val := hcut.2 v.val v.isLt w.val hw_pred hwK
              cases d with
              | zero => omega
              | succ d' =>
                  have segW := pebSegOfCutHeight G K D ht hcut d' w (by omega) P1
                    (fun x hx hxw => hPsub1 x (hP x hx (by omega)))
                  refine ⟨w :: P1, ⟨segW.relax (by omega)⟩, List.mem_cons_of_mem _ hu1,
                    List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (hPsub1 x hx),
                    by simp; omega⟩
          let P2 := Classical.choose hstepW
          have hP2 := Classical.choose_spec hstepW
          let seg2 : BlackPebSeg G (P.length + d + 1) P1 P2 := Classical.choice hP2.1
          have hplace : BlackPebStep G (P.length + d + 1) P2 (v :: P2) :=
            BlackPebStep.place v hP2.2.2.2.2
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx2
                · exact Or.inl rfl
                · exact Or.inr hx2)
              (fun u' w' h => by
                rw [hpar] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨hP2.2.1, hP2.2.2.1⟩)
          have hdel : BlackPebStep G (P.length + d + 1) (v :: P2) (v :: P) :=
            BlackPebStep.del (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxP
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hP2.2.2.2.1 x hxP))
          exact ((seg1.trans seg2).trans (BlackPebSeg.single hplace)).trans
            (BlackPebSeg.single hdel)

/-- **Cut-height black pebbling upper bound (`pebDAG_cut_height_blackPebblable`).**
Any cut height `IsCutHeight (pebToIdxDAG G) K D ht` yields a black pebbling of `G` with at most
`K.card + D` pebbles. -/
theorem pebDAG_cut_height_blackPebblable (G : PebDAG) (K : Finset Nat) (D : Nat)
    (ht : Nat → Nat) (hcut : IsCutHeight (pebToIdxDAG G) K D ht) :
    BlackPebblable G (K.card + D) := by
  classical
  have hDpos : 1 ≤ D := by
    have := hcut.1 0
    omega
  -- Build a segment from `[]` to a list `P_b` containing `{x ∈ K | x < b}` with `P_b.length ≤ K.card`.
  have hbuild : ∀ b : Nat, b ≤ G.numVerts →
      ∃ P : List (Fin G.numVerts),
        Nonempty (BlackPebSeg G (K.card + D) [] P) ∧
        (∀ x : Fin G.numVerts, x.val ∈ K → x.val < b → x ∈ P) ∧
        (∀ x ∈ P, x.val ∈ K ∧ x.val < b) ∧ P.Nodup := by
    intro b
    induction b with
    | zero =>
        intro _
        exact ⟨[], ⟨BlackPebSeg.refl []⟩, (fun _ _ h => by omega), (fun _ h => by cases h),
          List.nodup_nil⟩
    | succ b ih =>
        intro hb
        obtain ⟨P, ⟨segP⟩, hP_all, hP_mem, hP_nd⟩ := ih (by omega)
        by_cases hbK : b ∈ K
        · let v : Fin G.numVerts := ⟨b, hb⟩
          have hv_not : v ∉ P := fun h => by
            have hlt := (hP_mem v h).2; dsimp only [v] at hlt; omega
          have hP_len : P.length ≤ K.card := by
            have hsub : P.toFinset.image Fin.val ⊆ K := by
              intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              exact (hP_mem x (List.mem_toFinset.mp hx)).1
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Fin.val_injective,
              List.toFinset_card_of_nodup hP_nd] at h1
            exact h1
          have hsegV := pebSegOfCutHeight G K D ht hcut (D - 1) v
            (by have := hcut.1 v.val; omega) P hP_all
          refine ⟨v :: P, ⟨segP.trans (hsegV.relax (by omega))⟩, ?_, ?_,
            List.nodup_cons.mpr ⟨hv_not, hP_nd⟩⟩
          · intro x hxK hxb
            by_cases heq : x.val = b
            · have : x = v := Fin.ext heq; subst this; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hP_all x hxK (by omega))
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxP
            · exact ⟨hbK, by dsimp only [v]; omega⟩
            · have := hP_mem x hxP; exact ⟨this.1, by omega⟩
        · refine ⟨P, ⟨segP⟩, ?_, (fun x hx => by have := hP_mem x hx; exact ⟨this.1, by omega⟩),
            hP_nd⟩
          intro x hxK hxb
          have hne : x.val ≠ b := fun heq => hbK (heq ▸ hxK)
          exact hP_all x hxK (by omega)
  obtain ⟨PK, ⟨segK⟩, hPK_all, hPK_mem, hPK_nd⟩ := hbuild G.numVerts le_rfl
  have hPK_len : PK.length ≤ K.card := by
    have hsub : PK.toFinset.image Fin.val ⊆ K := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hPK_mem x (List.mem_toFinset.mp hx)).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      List.toFinset_card_of_nodup hPK_nd] at h1
    exact h1
  have hsegSink := pebSegOfCutHeight G K D ht hcut (D - 1) G.sink
    (by have := hcut.1 G.sink.val; omega) PK (fun x hx _ => hPK_all x hx x.isLt)
  exact ⟨(segK.trans (hsegSink.relax (by omega))).toTrace List.mem_cons_self⟩

/-- **General fan-in-2 Valiant-cut black pebbling upper bound.**
For every fan-in-2 `PebDAG` with `numVerts ≤ 2 ^ r` and every `s ≤ r`, there is a cut size `k`
with `k * (r - s + 1) ≤ 2 * s * numVerts` such that `G` is black-pebblable with `k + 2 ^ (r - s)`
pebbles (giving `O(N log log N / log N)` when `r - s ≈ log₂ r`). -/
theorem pebDAG_valiant_black_pebbling_ub (G : PebDAG) (r : Nat) (hN : G.numVerts ≤ 2 ^ r)
    (s : Nat) (hs : s ≤ r) :
    ∃ k : Nat, k * (r - s + 1) ≤ 2 * s * G.numVerts ∧ BlackPebblable G (k + 2 ^ (r - s)) := by
  obtain ⟨K, ht, hcard, hcut⟩ := pebDAG_valiant_depth_reduction G r hN s hs
  exact ⟨K.card, hcard, pebDAG_cut_height_blackPebblable G K (2 ^ (r - s)) ht hcut⟩

/-- Predicate stating that `φ : SubDAG H (pebToIdxDAG G)` is topologically runnable starting from
base pebble list `Keep`: every parent in `G` of an image vertex `φ.map v` lies either in `Keep` or
at an earlier image vertex `φ.map a` (`a < v`). -/
private def BlockReady (G : PebDAG) {n : Nat} {H : IODAG n}
    (φ : SubDAG H (pebToIdxDAG G)) (Keep : List (Fin G.numVerts)) : Prop :=
  ∀ (v : Nat) (hv : v < H.size) (u w : Fin G.numVerts),
    G.parents ⟨φ.map v, φ.map_lt v hv⟩ = some (u, w) →
    (u ∈ Keep ∨ ∃ a < v, φ.map a = u.val) ∧ (w ∈ Keep ∨ ∃ b < v, φ.map b = w.val)

/-- List of output vertices of an embedded `IODAG` inside `G : PebDAG`. -/
private def blockOutVerts (G : PebDAG) {n : Nat} {H : IODAG n}
    (φ : SubDAG H (pebToIdxDAG G)) : List (Fin G.numVerts) :=
  (List.finRange n).map (fun j => ⟨φ.map (H.out j), φ.map_lt (H.out j) (H.out_lt j)⟩)

private theorem blockOutVerts_length (G : PebDAG) {n : Nat} {H : IODAG n}
    (φ : SubDAG H (pebToIdxDAG G)) : (blockOutVerts G φ).length = n := by
  simp [blockOutVerts]

/- Topologically pebble an entire `BlockReady` subgraph `φ : SubDAG H (pebToIdxDAG G)` starting
from `Keep` and ending at `Keep ++ blockOutVerts G φ`, within budget `Keep.length + H.size`. -/
private noncomputable def pebSegBlockTopo (G : PebDAG) {n : Nat} {H : IODAG n}
    (φ : SubDAG H (pebToIdxDAG G)) (Keep : List (Fin G.numVerts))
    (hready : BlockReady G φ Keep) :
    BlackPebSeg G (Keep.length + H.size) Keep (Keep ++ blockOutVerts G φ) := by
  let pref : ∀ k : Nat, k ≤ H.size → List (Fin G.numVerts) :=
    fun k hk => Keep ++ (List.finRange k).map (fun a => ⟨φ.map a.val, φ.map_lt a.val (by omega)⟩)
  have hbuild : ∀ k (hk : k ≤ H.size),
      Nonempty (BlackPebSeg G (Keep.length + H.size) Keep (pref k hk)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨?_⟩
        have heq : pref 0 hk = Keep := by simp [pref]
        rw [heq]
        exact BlackPebSeg.refl Keep
    | succ k ih =>
        intro hk
        obtain ⟨segPrev⟩ := ih (by omega)
        let v : Fin G.numVerts := ⟨φ.map k, φ.map_lt k hk⟩
        have hlen : (pref k (by omega)).length ≤ Keep.length + H.size := by
          simp only [pref, List.length_append, List.length_map, List.length_finRange]; omega
        have hstep : BlackPebStep G (Keep.length + H.size) (pref k (by omega)) (pref (k + 1) hk) :=
          BlackPebStep.place v hlen
            (fun x hx => by
              simp only [pref, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hx ⊢
              rcases hx with hxK | ⟨a, rfl⟩
              · exact Or.inr (Or.inl hxK)
              · by_cases ha : a.val = k
                · left; ext; simp only [v, ha]
                · right; right; exact ⟨⟨a.val, by omega⟩, by ext; rfl⟩)
            (fun u w hpar => by
              obtain ⟨hu, hw⟩ := hready k hk u w hpar
              constructor
              · rcases hu with huK | ⟨a, hak, haeq⟩
                · exact List.mem_append_left _ huK
                · apply List.mem_append_right
                  exact List.mem_map.mpr ⟨⟨a, hak⟩, List.mem_finRange _, Fin.ext haeq⟩
              · rcases hw with hwK | ⟨b, hbk, hbeq⟩
                · exact List.mem_append_left _ hwK
                · apply List.mem_append_right
                  exact List.mem_map.mpr ⟨⟨b, hbk⟩, List.mem_finRange _, Fin.ext hbeq⟩)
        exact ⟨segPrev.trans (BlackPebSeg.single hstep)⟩
  let segFull := Classical.choice (hbuild H.size le_rfl)
  have hdel : BlackPebStep G (Keep.length + H.size) (pref H.size le_rfl)
      (Keep ++ blockOutVerts G φ) :=
    BlackPebStep.del (fun x hx => by
      simp only [pref, blockOutVerts, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hx ⊢
      rcases hx with hxK | ⟨j, rfl⟩
      · exact Or.inl hxK
      · exact Or.inr ⟨⟨H.out j, H.out_lt j⟩, rfl⟩)
  exact segFull.trans (BlackPebSeg.single hdel)

/-- In `iodagToPebDAG H hn pad`, every parent of a shifted vertex `v + 1` (`v < H.size`) is either
the dummy source `0` or a shifted predecessor `a + 1` with `a ∈ H.preds v`. -/
private theorem iodagToPebDAG_parents_mem {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat)
    (v : Nat) (hv : v < H.size) (u w : Fin (iodagToPebDAG H hn pad).numVerts)
    (hp : (iodagToPebDAG H hn pad).parents ⟨v + 1, by change v + 1 < 1 + H.size + n + pad; omega⟩ =
      some (u, w)) :
    (u.val = 0 ∨ ∃ a ∈ H.preds v, u.val = a + 1) ∧
    (w.val = 0 ∨ ∃ b ∈ H.preds v, w.val = b + 1) := by
  change iodagToPebParents H hn pad ⟨v + 1, _⟩ = some (u, w) at hp
  unfold iodagToPebParents at hp
  dsimp only at hp
  have h0 : ¬ (v + 1 = 0) := by omega
  have hH : v + 1 < 1 + H.size := by omega
  simp only [h0, hH, ↓reduceDIte, Nat.add_sub_cancel] at hp
  cases hpr : H.preds v with
  | nil => rw [hpr] at hp; cases hp
  | cons a rest =>
      cases rest with
      | nil =>
          rw [hpr] at hp
          dsimp only at hp
          split_ifs at hp
          injection hp with hp'
          injection hp' with hu hw
          exact ⟨Or.inl (by rw [← hu]), Or.inr ⟨a, List.mem_cons_self, by rw [← hw]⟩⟩
      | cons b rest2 =>
          cases rest2 with
          | nil =>
              rw [hpr] at hp
              dsimp only at hp
              split_ifs at hp
              injection hp with hp'
              injection hp' with hu hw
              exact ⟨Or.inr ⟨a, List.mem_cons_self, by rw [← hu]⟩,
                Or.inr ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hw]⟩⟩
          | cons _ _ => rw [hpr] at hp; cases hp

/-- Inward-closed embedding of `K : IODAG k` into `H : IODAG m`: every `H`-predecessor of a
non-input image vertex `ψ.map v` is the image of a `K`-predecessor of `v`. -/
private def InwardClosed {k m : Nat} {K : IODAG k} (H : IODAG m) (ψ : SubDAG K H.toIdxDAG) : Prop :=
  ∀ (v : Nat), v < K.size → ∀ a ∈ H.preds (ψ.map v),
    (∃ r : Fin k, v = K.inp r) ∨ ∃ a' ∈ K.preds v, ψ.map a' = a

/-- External-input readiness: for every input `K.inp r`, every `H`-predecessor of `ψ.map (K.inp r)`
is either already present in `Keep` (shifted by `+ 1`) or the image of an internal predecessor in
`K.preds (K.inp r)`. -/
private def InputsReady {k m : Nat} (H : IODAG m) (hn : 1 ≤ m) (pad : Nat)
    {K : IODAG k} (ψ : SubDAG K H.toIdxDAG) (Keep : List (Fin (iodagToPebDAG H hn pad).numVerts)) :
    Prop :=
  ∀ (r : Fin k), ∀ a ∈ H.preds (ψ.map (K.inp r)),
    (∃ x ∈ Keep, x.val = a + 1) ∨ (∃ a' ∈ K.preds (K.inp r), ψ.map a' = a)

/-- Combining `InwardClosed`, `InputsReady`, and `0 ∈ Keep` implies `BlockReady` in
`iodagToPebDAG H hn pad`. -/
private theorem blockReady_of_inwardClosed {k m : Nat} (H : IODAG m) (hn : 1 ≤ m) (pad : Nat)
    {K : IODAG k} (ψ : SubDAG K H.toIdxDAG) (Keep : List (Fin (iodagToPebDAG H hn pad).numVerts))
    (h0 : (⟨0, (iodagToPebDAG H hn pad).hasVert⟩ : Fin (iodagToPebDAG H hn pad).numVerts) ∈ Keep)
    (hic : InwardClosed H ψ) (hir : InputsReady H hn pad ψ Keep) :
    BlockReady (iodagToPebDAG H hn pad) (ψ.comp (iodagToPebDAG_subDAG H hn pad)) Keep := by
  intro v hv u w hpar
  have hlt := ψ.map_lt v hv
  obtain ⟨hu, hw⟩ := iodagToPebDAG_parents_mem H hn pad (ψ.map v) hlt u w hpar
  have hresolve : ∀ p : Fin (iodagToPebDAG H hn pad).numVerts,
      (p.val = 0 ∨ ∃ a ∈ H.preds (ψ.map v), p.val = a + 1) →
      p ∈ Keep ∨ ∃ a' < v, (ψ.comp (iodagToPebDAG_subDAG H hn pad)).map a' = p.val := by
    intro p hp
    rcases hp with hp0 | ⟨a, haH, hpa⟩
    · left; convert h0 using 1; exact Fin.ext hp0
    · rcases hic v hv a haH with ⟨r, rfl⟩ | ⟨a', ha'K, rfl⟩
      · rcases hir r a haH with ⟨x, hxK, hxa⟩ | ⟨a', ha'K, rfl⟩
        · left; convert hxK using 1; exact Fin.ext (hpa.trans hxa.symm)
        · right; exact ⟨a', K.pred_lt _ (K.inp_lt r) a' ha'K, hpa.symm⟩
      · right
        exact ⟨a', K.pred_lt v hv a' ha'K, hpa.symm⟩
  exact ⟨hresolve u hu, hresolve w hw⟩

/-- Predecessor characterization of the four blocks of `ptcStep G₀`. -/
private theorem ptcStep_inwardClosed_blocks {m : Nat} (G₀ : IODAG m) :
    InwardClosed (ptcStep G₀) (ptcSubBot G₀) ∧
    InwardClosed (ptcStep G₀) (ptcSubG1 G₀) ∧
    InwardClosed (ptcStep G₀) (ptcSubG2 G₀) ∧
    InwardClosed (ptcStep G₀) (ptcSubTop G₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `SC_bot`
    intro v hv a ha
    change a ∈ ptcStepPreds G₀ v at ha
    unfold ptcStepPreds at ha
    dsimp only at ha
    have h1 : v < (valiantSC (2 * m)).size := hv
    simp only [h1, ↓reduceIte] at ha
    exact Or.inr ⟨a, ha, rfl⟩
  · -- `G₁`
    intro v hv a ha
    change a ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + v) at ha
    unfold ptcStepPreds at ha
    dsimp only at ha
    set bS := (valiantSC (2 * m)).size
    have h1 : ¬ (bS + v < bS) := by omega
    have h2 : bS + v < bS + G₀.size := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left] at ha
    cases hf : findRecInp G₀ v with
    | some r => exact Or.inl ⟨r, ((findRecInp_eq_some_iff G₀ v r).mp hf).symm⟩
    | none =>
        rw [hf] at ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        exact Or.inr ⟨a', ha', rfl⟩
  · -- `G₂`
    intro v hv a ha
    change a ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + G₀.size + v) at ha
    unfold ptcStepPreds at ha
    dsimp only at ha
    set bS := (valiantSC (2 * m)).size
    have h1 : ¬ (bS + G₀.size + v < bS) := by omega
    have h2 : ¬ (bS + G₀.size + v < bS + G₀.size) := by omega
    have h3 : bS + G₀.size + v < bS + 2 * G₀.size := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left] at ha
    cases hf : findRecInp G₀ v with
    | some r => exact Or.inl ⟨r, ((findRecInp_eq_some_iff G₀ v r).mp hf).symm⟩
    | none =>
        rw [hf] at ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        exact Or.inr ⟨a', ha', rfl⟩
  · -- `SC_top`
    intro v hv a ha
    change a ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + 2 * G₀.size + v) at ha
    unfold ptcStepPreds at ha
    dsimp only at ha
    set SC := valiantSC (2 * m)
    set bS := SC.size
    have hv' : v < bS := hv
    have h1 : ¬ (bS + 2 * G₀.size + v < bS) := by omega
    have h2 : ¬ (bS + 2 * G₀.size + v < bS + G₀.size) := by omega
    have h3 : ¬ (bS + 2 * G₀.size + v < bS + 2 * G₀.size) := by omega
    have h4 : bS + 2 * G₀.size + v < 2 * bS + 2 * G₀.size := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left] at ha
    cases hf : findRecInp SC v with
    | some r => exact Or.inl ⟨r, ((findRecInp_eq_some_iff SC v r).mp hf).symm⟩
    | none =>
        rw [hf] at ha
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        exact Or.inr ⟨a', ha', rfl⟩

/-- Exact predecessor lists of the inputs of `G₁`, `G₂`, and `SC_top` inside `ptcStep G₀`. -/
private theorem ptcStep_block_inp_preds {m : Nat} (G₀ : IODAG m) :
    (∀ r : Fin m, ∀ b ∈ (ptcStep G₀).preds ((ptcSubG1 G₀).map (G₀.inp r)),
      b = (ptcSubBot G₀).map ((valiantSC (2 * m)).out ⟨r.val, by have := r.isLt; omega⟩)) ∧
    (∀ r : Fin m, ∀ b ∈ (ptcStep G₀).preds ((ptcSubG2 G₀).map (G₀.inp r)),
      b = (ptcSubG1 G₀).map (G₀.out r) ∨
      b = (ptcSubBot G₀).map ((valiantSC (2 * m)).out ⟨m + r.val, by have := r.isLt; omega⟩)) ∧
    (∀ r : Fin (2 * m), ∀ b ∈ (ptcStep G₀).preds ((ptcSubTop G₀).map ((valiantSC (2 * m)).inp r)),
      (∃ r' : Fin m, b = (ptcSubG1 G₀).map (G₀.out r')) ∨
      (∃ r' : Fin m, b = (ptcSubG2 G₀).map (G₀.out r'))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r b hb
    change b ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + G₀.inp r) at hb
    unfold ptcStepPreds at hb
    dsimp only at hb
    set bS := (valiantSC (2 * m)).size
    have hlt := G₀.inp_lt r
    have h1 : ¬ (bS + G₀.inp r < bS) := by omega
    have h2 : bS + G₀.inp r < bS + G₀.size := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left] at hb
    rw [(findRecInp_eq_some_iff G₀ (G₀.inp r) r).mpr rfl] at hb
    simpa [ptcSubBot] using hb
  · intro r b hb
    change b ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + G₀.size + G₀.inp r) at hb
    unfold ptcStepPreds at hb
    dsimp only at hb
    set bS := (valiantSC (2 * m)).size
    have hlt := G₀.inp_lt r
    have h1 : ¬ (bS + G₀.size + G₀.inp r < bS) := by omega
    have h2 : ¬ (bS + G₀.size + G₀.inp r < bS + G₀.size) := by omega
    have h3 : bS + G₀.size + G₀.inp r < bS + 2 * G₀.size := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left] at hb
    rw [(findRecInp_eq_some_iff G₀ (G₀.inp r) r).mpr rfl] at hb
    simpa [ptcSubBot, ptcSubG1] using hb
  · intro r b hb
    change b ∈ ptcStepPreds G₀ ((valiantSC (2 * m)).size + 2 * G₀.size + (valiantSC (2 * m)).inp r) at hb
    unfold ptcStepPreds at hb
    dsimp only at hb
    set SC := valiantSC (2 * m)
    set bS := SC.size
    have hlt := SC.inp_lt r
    have h1 : ¬ (bS + 2 * G₀.size + SC.inp r < bS) := by omega
    have h2 : ¬ (bS + 2 * G₀.size + SC.inp r < bS + G₀.size) := by omega
    have h3 : ¬ (bS + 2 * G₀.size + SC.inp r < bS + 2 * G₀.size) := by omega
    have h4 : bS + 2 * G₀.size + SC.inp r < 2 * bS + 2 * G₀.size := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left] at hb
    rw [(findRecInp_eq_some_iff SC (SC.inp r) r).mpr rfl] at hb
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceDIte, List.mem_singleton] at hb
      exact Or.inl ⟨⟨r.val, hr⟩, hb⟩
    · simp only [hr, ↓reduceDIte, List.mem_singleton] at hb
      exact Or.inr ⟨⟨r.val - m, by have := r.isLt; omega⟩, hb⟩

/-- **Recursive `O(2 ^ i)` black pebbling of `ptcGraph i` inside any inward-closed embedding.**
Given `ψ : SubDAG (ptcGraph i) H.toIdxDAG` that is `InwardClosed` and `InputsReady` with respect
to `Keep` (containing dummy source `0`), we can pebble `ptcGraph i` to leave
`Keep ++ blockOutVerts G φ` using budget `Keep.length + 206000 * 2 ^ i`. -/
private theorem ptcGraph_pebSeg_rec {M : Nat} (H : IODAG M) (hn : 1 ≤ M) (pad : Nat) :
    ∀ (i : Nat) (ψ : SubDAG (ptcGraph i) H.toIdxDAG)
      (Keep : List (Fin (iodagToPebDAG H hn pad).numVerts)),
      (⟨0, (iodagToPebDAG H hn pad).hasVert⟩ : Fin (iodagToPebDAG H hn pad).numVerts) ∈ Keep →
      InwardClosed H ψ → InputsReady H hn pad ψ Keep →
      Nonempty (BlackPebSeg (iodagToPebDAG H hn pad) (Keep.length + 206000 * 2 ^ i) Keep
        (Keep ++ blockOutVerts (iodagToPebDAG H hn pad) (ψ.comp (iodagToPebDAG_subDAG H hn pad)))) := by
  intro i
  induction i with
  | zero =>
      intro ψ Keep h0 hic hir
      have hready := blockReady_of_inwardClosed H hn pad ψ Keep h0 hic hir
      have seg := pebSegBlockTopo (iodagToPebDAG H hn pad)
        (ψ.comp (iodagToPebDAG_subDAG H hn pad)) Keep hready
      have hsz : (ptcGraph 0).size ≤ 206000 * 2 ^ 0 := by
        change ptcK + ptcK * ptcK ≤ 206000 * 1
        unfold ptcK; omega
      exact ⟨seg.relax (by omega)⟩
  | succ i ih =>
      intro ψ Keep h0 hic hir
      let G := iodagToPebDAG H hn pad
      let G₀ := ptcGraph i
      let SC := valiantSC (2 * ptcN i)
      let ψB := (ptcSubBot G₀).comp ψ
      let ψ1 := (ptcSubG1 G₀).comp ψ
      let ψ2 := (ptcSubG2 G₀).comp ψ
      let ψT := (ptcSubTop G₀).comp ψ
      let φ := ψ.comp (iodagToPebDAG_subDAG H hn pad)
      let φB := ψB.comp (iodagToPebDAG_subDAG H hn pad)
      let φ1 := ψ1.comp (iodagToPebDAG_subDAG H hn pad)
      let φ2 := ψ2.comp (iodagToPebDAG_subDAG H hn pad)
      let φT := ψT.comp (iodagToPebDAG_subDAG H hn pad)
      obtain ⟨hicB0, hic10, hic20, hicT0⟩ := ptcStep_inwardClosed_blocks G₀
      obtain ⟨hpr1, hpr2, hprT⟩ := ptcStep_block_inp_preds G₀
      have hcomp_ic : ∀ {k} {K : IODAG k} (ρ : SubDAG K (ptcStep G₀).toIdxDAG),
          InwardClosed (ptcStep G₀) ρ →
          (∀ v < K.size, (∃ r : Fin (ptcN (i + 1)), ρ.map v = (ptcStep G₀).inp r) →
            ∃ r' : Fin k, v = K.inp r') →
          InwardClosed H (ρ.comp ψ) := by
        intro k K ρ hicρ hinp v hv a ha
        rcases hic (ρ.map v) (ρ.map_lt v hv) a ha with ⟨r, hr⟩ | ⟨b, hb, rfl⟩
        · exact Or.inl (hinp v hv ⟨r, hr⟩)
        · rcases hicρ v hv b hb with ⟨r', hr'⟩ | ⟨a', ha', rfl⟩
          · exact Or.inl ⟨r', hr'⟩
          · exact Or.inr ⟨a', ha', rfl⟩
      have hicB : InwardClosed H ψB := hcomp_ic (ptcSubBot G₀) hicB0 (fun v _ ⟨r, hr⟩ => ⟨r, hr⟩)
      have hic1 : InwardClosed H ψ1 := hcomp_ic (ptcSubG1 G₀) hic10 (fun v _ ⟨r, hr⟩ => by
        exfalso; have := SC.inp_lt r; change SC.size + v = SC.inp r at hr; omega)
      have hic2 : InwardClosed H ψ2 := hcomp_ic (ptcSubG2 G₀) hic20 (fun v _ ⟨r, hr⟩ => by
        exfalso; have := SC.inp_lt r; change SC.size + G₀.size + v = SC.inp r at hr; omega)
      have hicT : InwardClosed H ψT := hcomp_ic (ptcSubTop G₀) hicT0 (fun v _ ⟨r, hr⟩ => by
        exfalso; have := SC.inp_lt r; change SC.size + 2 * G₀.size + v = SC.inp r at hr; omega)
      have hN_eq : ptcN i = 200 * 2 ^ i := ptcN_eq i
      have hSC_sz : SC.size ≤ 204800 * 2 ^ i := by
        have h1 : SC.size ≤ 512 * (2 * ptcN i) := valiantSC_size_le (2 * ptcN i)
        omega
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
      let Bgt := Keep.length + 206000 * 2 ^ (i + 1)
      -- Stage 1: Topologically pebble `SC_bot`, keeping `Keep ++ out(SC_bot)`.
      have hirB : InputsReady H hn pad ψB Keep := by
        intro r a ha
        rcases hir r a ha with hK | ⟨b, hb, rfl⟩
        · exact Or.inl hK
        · right
          change b ∈ ptcStepPreds G₀ ((valiantSC (2 * ptcN i)).inp r) at hb
          unfold ptcStepPreds at hb
          dsimp only at hb
          have hlt : (valiantSC (2 * ptcN i)).inp r < (valiantSC (2 * ptcN i)).size := SC.inp_lt r
          simp only [hlt, ↓reduceIte] at hb
          exact ⟨b, hb, rfl⟩
      let segB : BlackPebSeg G Bgt Keep (Keep ++ blockOutVerts G φB) :=
        (pebSegBlockTopo G φB Keep
          (blockReady_of_inwardClosed H hn pad ψB Keep h0 hicB hirB)).relax
          (by change Keep.length + SC.size ≤ Keep.length + 206000 * 2 ^ (i + 1); omega)
      let K1 := Keep ++ blockOutVerts G φB
      have hK1_len : K1.length = Keep.length + 400 * 2 ^ i := by
        simp only [K1, List.length_append, blockOutVerts_length]; omega
      -- Stage 2: Recursively pebble `G₁` on top of `K1`.
      have hir1 : InputsReady H hn pad ψ1 K1 := by
        intro r a ha
        left
        have hnot : ¬ (∃ q : Fin (ptcN (i + 1)), (ptcSubG1 G₀).map (G₀.inp r) = (ptcStep G₀).inp q) := by
          rintro ⟨q, hq⟩; have := SC.inp_lt q; change SC.size + G₀.inp r = SC.inp q at hq; omega
        rcases hic _ ((ptcSubG1 G₀).map_lt _ (G₀.inp_lt r)) a ha with hbad | ⟨b, hb, rfl⟩
        · exact absurd hbad hnot
        · have hb_eq := hpr1 r b hb
          refine ⟨⟨φB.map (SC.out ⟨r.val, by have := r.isLt; omega⟩),
            φB.map_lt _ (SC.out_lt _)⟩,
            List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
          simp only [φB, ψB, iodagToPebDAG_subDAG, SubDAG.comp, hb_eq]; rfl
      obtain ⟨seg1_raw⟩ := ih ψ1 K1 (List.mem_append_left _ h0) hic1 hir1
      let seg1 : BlackPebSeg G Bgt K1 (K1 ++ blockOutVerts G φ1) :=
        seg1_raw.relax (by dsimp only [Bgt]; rw [hK1_len, hpow]; omega)
      -- Delete the first half of `out(SC_bot)` (no longer needed), keeping `Keep ++ B2 ++ out(G₁)`.
      let B2 : List (Fin G.numVerts) :=
        (List.finRange (ptcN i)).map (fun r =>
          ⟨φB.map (SC.out ⟨ptcN i + r.val, by have := r.isLt; omega⟩), φB.map_lt _ (SC.out_lt _)⟩)
      let K2 := Keep ++ B2 ++ blockOutVerts G φ1
      have hK2_len : K2.length = Keep.length + 400 * 2 ^ i := by
        simp only [K2, B2, List.length_append, List.length_map, List.length_finRange,
          blockOutVerts_length]; omega
      have hdel1 : BlackPebStep G Bgt (K1 ++ blockOutVerts G φ1) K2 :=
        BlackPebStep.del (fun x hx => by
          simp only [K2, K1, B2, blockOutVerts, List.mem_append, List.mem_map, List.mem_finRange,
            true_and] at hx ⊢
          rcases hx with (hxK | ⟨r, rfl⟩) | ⟨j, rfl⟩
          · exact Or.inl (Or.inl hxK)
          · exact Or.inl (Or.inr ⟨⟨ptcN i + r.val, by have := r.isLt; omega⟩, rfl⟩)
          · exact Or.inr ⟨j, rfl⟩)
      -- Stage 3: Recursively pebble `G₂` on top of `K2`.
      have hir2 : InputsReady H hn pad ψ2 K2 := by
        intro r a ha
        left
        have hnot : ¬ (∃ q : Fin (ptcN (i + 1)), (ptcSubG2 G₀).map (G₀.inp r) = (ptcStep G₀).inp q) := by
          rintro ⟨q, hq⟩
          have := SC.inp_lt q; change SC.size + G₀.size + G₀.inp r = SC.inp q at hq; omega
        rcases hic _ ((ptcSubG2 G₀).map_lt _ (G₀.inp_lt r)) a ha with hbad | ⟨b, hb, rfl⟩
        · exact absurd hbad hnot
        · rcases hpr2 r b hb with rfl | rfl
          · refine ⟨⟨φ1.map (G₀.out r), φ1.map_lt _ (G₀.out_lt r)⟩,
              List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩), rfl⟩
          · refine ⟨⟨φB.map (SC.out ⟨ptcN i + r.val, by have := r.isLt; omega⟩),
              φB.map_lt _ (SC.out_lt _)⟩,
              List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)), rfl⟩
      obtain ⟨seg2_raw⟩ := ih ψ2 K2 (List.mem_append_left _ (List.mem_append_left _ h0)) hic2 hir2
      let seg2 : BlackPebSeg G Bgt K2 (K2 ++ blockOutVerts G φ2) :=
        seg2_raw.relax (by dsimp only [Bgt]; rw [hK2_len, hpow]; omega)
      -- Delete `B2`, keeping `K3 := Keep ++ out(G₁) ++ out(G₂)`.
      let K3 := Keep ++ blockOutVerts G φ1 ++ blockOutVerts G φ2
      have hK3_len : K3.length = Keep.length + 400 * 2 ^ i := by
        simp only [K3, List.length_append, blockOutVerts_length]; omega
      have hdel2 : BlackPebStep G Bgt (K2 ++ blockOutVerts G φ2) K3 :=
        BlackPebStep.del (fun x hx => by
          simp only [K3, K2, List.mem_append] at hx ⊢
          rcases hx with (hxK | hx1) | hx2
          · exact Or.inl (Or.inl (Or.inl hxK))
          · exact Or.inl (Or.inr hx1)
          · exact Or.inr hx2)
      -- Stage 4: Topologically pebble `SC_top` on top of `K3`, then delete `out(G₁) ++ out(G₂)`.
      have hirT : InputsReady H hn pad ψT K3 := by
        intro r a ha
        left
        have hnot : ¬ (∃ q : Fin (ptcN (i + 1)), (ptcSubTop G₀).map (SC.inp r) = (ptcStep G₀).inp q) := by
          rintro ⟨q, hq⟩
          have := SC.inp_lt q; change SC.size + 2 * G₀.size + SC.inp r = SC.inp q at hq; omega
        rcases hic _ ((ptcSubTop G₀).map_lt _ (SC.inp_lt r)) a ha with hbad | ⟨b, hb, rfl⟩
        · exact absurd hbad hnot
        · rcases hprT r b hb with ⟨r', rfl⟩ | ⟨r', rfl⟩
          · refine ⟨⟨φ1.map (G₀.out r'), φ1.map_lt _ (G₀.out_lt r')⟩,
              List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨r', List.mem_finRange r', rfl⟩)), rfl⟩
          · refine ⟨⟨φ2.map (G₀.out r'), φ2.map_lt _ (G₀.out_lt r')⟩,
              List.mem_append_right _ (List.mem_map.mpr ⟨r', List.mem_finRange r', rfl⟩), rfl⟩
      let segT : BlackPebSeg G Bgt K3 (K3 ++ blockOutVerts G φT) :=
        (pebSegBlockTopo G φT K3
          (blockReady_of_inwardClosed H hn pad ψT K3
            (List.mem_append_left _ (List.mem_append_left _ h0)) hicT hirT)).relax
          (by change K3.length + SC.size ≤ Keep.length + 206000 * 2 ^ (i + 1)
              rw [hK3_len, hpow]; omega)
      have hdel3 : BlackPebStep G Bgt (K3 ++ blockOutVerts G φT) (Keep ++ blockOutVerts G φ) :=
        BlackPebStep.del (fun x hx => by
          simp only [K3, blockOutVerts, List.mem_append, List.mem_map, List.mem_finRange,
            true_and] at hx ⊢
          rcases hx with hxK | ⟨j, rfl⟩
          · exact Or.inl (Or.inl (Or.inl hxK))
          · exact Or.inr ⟨j, rfl⟩)
      exact ⟨(((((segB.trans seg1).trans (BlackPebSeg.single hdel1)).trans seg2).trans
        (BlackPebSeg.single hdel2)).trans segT).trans (BlackPebSeg.single hdel3)⟩

/-- **Matching `O(2 ^ i)` black pebbling upper bound for `iodagToPebDAG (ptcGraph i)`.** -/
theorem ptcGraph_blackPebblable_ub (i pad : Nat) :
    BlackPebblable (iodagToPebDAG (ptcGraph i) (ptcN_pos i) pad) (206000 * 2 ^ i + 3) := by
  let H := ptcGraph i
  let hn := ptcN_pos i
  let G := iodagToPebDAG H hn pad
  let v0 : Fin G.numVerts := ⟨0, G.hasVert⟩
  -- Step 1: Place dummy source `0`.
  have hplace0 : BlackPebStep G (206000 * 2 ^ i + 3) [] [v0] :=
    BlackPebStep.place v0 (by simp)
      (fun x hx => by simp only [List.mem_singleton] at hx; exact Or.inl hx)
      (fun _ _ hp => by change iodagToPebParents H hn pad v0 = _ at hp; simp [iodagToPebParents, v0] at hp)
  let seg0 : BlackPebSeg G (206000 * 2 ^ i + 3) [] [v0] := BlackPebSeg.single hplace0
  -- Step 2: Pebble `ptcGraph i` via `ptcGraph_pebSeg_rec`, leaving `[0] ++ out(H)`.
  have hic : InwardClosed H (SubDAG.id H) := fun _ _ a ha => Or.inr ⟨a, ha, rfl⟩
  have hir : InputsReady H hn pad (SubDAG.id H) [v0] :=
    fun _ a ha => Or.inr ⟨a, ha, rfl⟩
  let φ := (SubDAG.id H).comp (iodagToPebDAG_subDAG H hn pad)
  obtain ⟨segH_raw⟩ := ptcGraph_pebSeg_rec H hn pad i (SubDAG.id H) [v0]
    List.mem_cons_self hic hir
  let segH : BlackPebSeg G (206000 * 2 ^ i + 3) [v0] ([v0] ++ blockOutVerts G φ) :=
    segH_raw.relax (by simp; omega)
  -- Step 3: Sweep the sink-merge comb `1 + H.size + t` (`t = 0 .. ptcN i - 1`), holding `[0] ++ out(H)`
  -- plus at most 2 comb vertices at a time.
  let Base := [v0] ++ blockOutVerts G φ
  have hBase_len : Base.length = 1 + 200 * 2 ^ i := by
    simp only [Base, List.length_append, List.length_singleton, blockOutVerts_length, ptcN_eq i]
  have hcomb : ∀ t (ht : t < ptcN i),
      Nonempty (BlackPebSeg G (206000 * 2 ^ i + 3) Base
        (⟨1 + H.size + t, by change 1 + H.size + t < 1 + H.size + ptcN i + pad; omega⟩ :: Base)) := by
    intro t
    induction t with
    | zero =>
        intro ht
        let c0 : Fin G.numVerts := ⟨1 + H.size + 0, by
          change 1 + H.size + 0 < 1 + H.size + ptcN i + pad; omega⟩
        refine ⟨BlackPebSeg.single (BlackPebStep.place c0 (by omega)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxB
            · exact Or.inl rfl
            · exact Or.inr hxB)
          (fun u w hp => by
            change iodagToPebParents H hn pad c0 = some (u, w) at hp
            unfold iodagToPebParents at hp
            have h0 : ¬ (c0.val = 0) := by change ¬ (1 + H.size + 0 = 0); omega
            have hH : ¬ (c0.val < 1 + H.size) := by change ¬ (1 + H.size + 0 < 1 + H.size); omega
            have hS : c0.val < 1 + H.size + ptcN i := by
              change 1 + H.size + 0 < 1 + H.size + ptcN i; omega
            have ht0 : c0.val - (1 + H.size) = 0 := by change 1 + H.size + 0 - (1 + H.size) = 0; omega
            simp only [h0, hH, hS, ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            refine ⟨List.mem_append_left _ List.mem_cons_self, List.mem_append_right _ ?_⟩
            refine List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, ?_⟩
            ext; change H.out ⟨0, hn⟩ + 1 = 1 + H.out ⟨0, hn⟩; omega))⟩
    | succ t ih =>
        intro ht
        obtain ⟨segPrev⟩ := ih (by omega)
        let ct : Fin G.numVerts := ⟨1 + H.size + t, by
          change 1 + H.size + t < 1 + H.size + ptcN i + pad; omega⟩
        let ct1 : Fin G.numVerts := ⟨1 + H.size + (t + 1), by
          change 1 + H.size + (t + 1) < 1 + H.size + ptcN i + pad; omega⟩
        have hplace : BlackPebStep G (206000 * 2 ^ i + 3) (ct :: Base) (ct1 :: ct :: Base) :=
          BlackPebStep.place ct1 (by simp [hBase_len]; omega)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inl rfl
              · exact Or.inr hx')
            (fun u w hp => by
              change iodagToPebParents H hn pad ct1 = some (u, w) at hp
              unfold iodagToPebParents at hp
              have h0 : ¬ (ct1.val = 0) := by change ¬ (1 + H.size + (t + 1) = 0); omega
              have hH : ¬ (ct1.val < 1 + H.size) := by
                change ¬ (1 + H.size + (t + 1) < 1 + H.size); omega
              have hS : ct1.val < 1 + H.size + ptcN i := by
                change 1 + H.size + (t + 1) < 1 + H.size + ptcN i; omega
              have ht0 : ¬ (ct1.val - (1 + H.size) = 0) := by
                change ¬ (1 + H.size + (t + 1) - (1 + H.size) = 0); omega
              simp only [h0, hH, hS, ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩
              constructor
              · apply List.mem_cons.mpr; left
                ext
                change 1 + H.size + (1 + H.size + (t + 1) - (1 + H.size) - 1) = 1 + H.size + t
                omega
              · apply List.mem_cons.mpr; right; apply List.mem_append_right
                refine List.mem_map.mpr ⟨⟨t + 1, ht⟩, List.mem_finRange _, ?_⟩
                ext; change H.out ⟨t + 1, ht⟩ + 1 = 1 + H.out ⟨1 + H.size + (t + 1) - (1 + H.size), _⟩
                have : (⟨t + 1, ht⟩ : Fin (ptcN i)) = ⟨1 + H.size + (t + 1) - (1 + H.size), by omega⟩ := by
                  ext; dsimp only; omega
                rw [this]; omega)
        have hdel : BlackPebStep G (206000 * 2 ^ i + 3) (ct1 :: ct :: Base) (ct1 :: Base) :=
          BlackPebStep.del (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxB
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxB))
        exact ⟨(segPrev.trans (BlackPebSeg.single hplace)).trans (BlackPebSeg.single hdel)⟩
  obtain ⟨segComb⟩ := hcomb (ptcN i - 1) (by omega)
  exact ⟨((seg0.trans segH).trans segComb).toTrace List.mem_cons_self⟩

/-- **Exact `O(m / log m)` black pebbling upper bound on `ptcPebDAG m`.** -/
theorem ptcPebDAG_black_pebbling_ub (m : Nat) :
    BlackPebblable (ptcPebDAG m) (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) := by
  have h1 := ptcGraph_blackPebblable_ub (ptcScale m) m
  have hpow : 2 ^ ptcScale m ≤ m / (Nat.log 2 m + 1) + 1 := by
    unfold ptcScale
    by_cases hq : m / (Nat.log 2 m + 1) = 0
    · simp [hq]
    · exact le_trans (Nat.pow_log_le_self 2 hq) (Nat.le_succ _)
  exact h1.mono (by omega)

/-- **Tight `Θ(m / log m)` Black Pebbling Sandwich on `ptcPebDAG m`.**
Combines the `Ω(m / log m)` lower bound with the matching `O(m / log m)` upper bound on the
linear-size fan-in-2 family `ptcPebDAG m`. -/
theorem ptcPebDAG_theta_n_over_log_n (m : Nat) :
    m ≤ (ptcPebDAG m).numVerts ∧
    (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
    BlackPebblable (ptcPebDAG m) (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) ∧
    (∀ s, BlackPebblable (ptcPebDAG m) s → m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) :=
  ⟨ptcPebDAG_numVerts_ge m, ptcPebDAG_numVerts_le m,
   ptcPebDAG_black_pebbling_ub m, ptc_black_pebbling_omega_n_over_log_n m⟩

/-! ## Section 3: Black Pebbling ↔ Vertex-Decision Game and BSIW Separation Discharge -/

/-- Inductive core relating Delayer failure in the vertex-decision game to black pebbling:
if `¬ Surv G lab k` and `L` holds exactly the `true`-labeled vertices of `lab`, then from `L`
there is a valid black pebbling segment of budget `L.length + k` preserving `L` and reaching a
configuration containing either `G.sink` or some `false`-labeled vertex. -/
private theorem blackPebSeg_of_not_surv (G : PebDAG) :
    ∀ (k : Nat) (lab : Labeling G) (L : List (Fin G.numVerts)),
      (∀ x, x ∈ L ↔ lab x = some true) →
      ¬ Surv G lab k →
      ∃ T : List (Fin G.numVerts),
        Nonempty (BlackPebSeg G (L.length + k) L T) ∧
        (∀ x ∈ L, x ∈ T) ∧
        (G.sink ∈ T ∨ ∃ v ∈ T, lab v = some false) := by
  intro k
  induction k with
  | zero =>
      intro _ _ _ hns
      exact absurd trivial hns
  | succ k ih =>
      intro lab L hL hns
      by_cases hc : Contra G lab
      · rcases hc with hsink | ⟨v, hsrc, hvF⟩ | ⟨v, u, w, hpar, huT, hwT, hvF⟩
        · exact ⟨L, ⟨BlackPebSeg.refl L⟩, fun _ h => h, Or.inl ((hL G.sink).mpr hsink)⟩
        · have hstep : BlackPebStep G (L.length + (k + 1)) L (v :: L) :=
            BlackPebStep.place v (by omega)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxL
                · exact Or.inl rfl
                · exact Or.inr hxL)
              (fun _ _ hp => by rw [hsrc] at hp; cases hp)
          exact ⟨v :: L, ⟨BlackPebSeg.single hstep⟩,
            fun _ h => List.mem_cons_of_mem _ h, Or.inr ⟨v, List.mem_cons_self, hvF⟩⟩
        · have hstep : BlackPebStep G (L.length + (k + 1)) L (v :: L) :=
            BlackPebStep.place v (by omega)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxL
                · exact Or.inl rfl
                · exact Or.inr hxL)
              (fun u' w' hp => by
                rw [hpar] at hp
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                rcases hp with ⟨rfl, rfl⟩
                exact ⟨(hL u).mpr huT, (hL w).mpr hwT⟩)
          exact ⟨v :: L, ⟨BlackPebSeg.single hstep⟩,
            fun _ h => List.mem_cons_of_mem _ h, Or.inr ⟨v, List.mem_cons_self, hvF⟩⟩
      · -- Not yet contradictory: Prover has a query `v` (`lab v = none`) defeating both answers.
        have hex : ∃ v, lab v = none ∧
            ¬ Surv G (setLab lab v false) k ∧ ¬ Surv G (setLab lab v true) k := by
          by_contra hall
          push Not at hall
          apply hns
          refine ⟨hc, fun v hv => ?_⟩
          by_cases hF : Surv G (setLab lab v false) k
          · exact ⟨false, hF⟩
          · exact ⟨true, hall v hv hF⟩
        obtain ⟨v, hvNone, hnsF, hnsT⟩ := hex
        -- First branch (`setLab lab v false`) keeps the same permanent list `L`.
        have hLF : ∀ x, x ∈ L ↔ setLab lab v false x = some true := by
          intro x
          unfold setLab
          by_cases hxv : x = v
          · subst hxv
            simp only [↓reduceIte]
            constructor
            · intro hxL
              have := (hL x).mp hxL
              rw [hvNone] at this; cases this
            · intro h; cases h
          · simp only [hxv, ↓reduceIte]
            exact hL x
        obtain ⟨TF, ⟨segF⟩, hLsubF, hgoalF⟩ := ih (setLab lab v false) L hLF hnsF
        rcases hgoalF with hsinkF | ⟨w, hwF, hlabwF⟩
        · exact ⟨TF, ⟨segF.relax (by omega)⟩, hLsubF, Or.inl hsinkF⟩
        · by_cases hwv : w = v
          · -- `v ∈ TF`; delete back to `v :: L` and run the second branch (`setLab lab v true`).
            subst hwv
            have hdel : BlackPebStep G (L.length + (k + 1)) TF (w :: L) :=
              BlackPebStep.del (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxL
                · exact hwF
                · exact hLsubF x hxL)
            have hLT : ∀ x, x ∈ w :: L ↔ setLab lab w true x = some true := by
              intro x
              unfold setLab
              by_cases hxw : x = w
              · subst hxw; simp
              · simp only [List.mem_cons, hxw, false_or, ↓reduceIte]
                exact hL x
            obtain ⟨TT, ⟨segT⟩, hLsubT, hgoalT⟩ := ih (setLab lab w true) (w :: L) hLT hnsT
            have hbudget : (w :: L).length + k = L.length + (k + 1) := by simp; omega
            refine ⟨TT,
              ⟨((segF.relax (by omega)).trans (BlackPebSeg.single hdel)).trans
                (segT.relax (by omega))⟩,
              fun x hx => hLsubT x (List.mem_cons_of_mem _ hx), ?_⟩
            rcases hgoalT with hsinkT | ⟨u, huT, hlabuT⟩
            · exact Or.inl hsinkT
            · right
              refine ⟨u, huT, ?_⟩
              unfold setLab at hlabuT
              by_cases huw : u = w
              · simp [huw] at hlabuT
              · simpa [huw] using hlabuT
          · refine ⟨TF, ⟨segF.relax (by omega)⟩, hLsubF, Or.inr ⟨w, hwF, ?_⟩⟩
            unfold setLab at hlabwF
            simpa [hwv] using hlabwF

/-- **Black pebbling vs. vertex-decision game (`blackPebblable_of_not_surv`).**
If the Delayer cannot survive `k` rounds from `emptyLab G`, then `G` is black-pebblable with `k`
pebbles. Equivalently, black pebbling price lower-bounds the BSIW vertex-decision game value. -/
theorem blackPebblable_of_not_surv (G : PebDAG) (k : Nat)
    (h : ¬ Surv G (emptyLab G) k) : BlackPebblable G k := by
  have hL : ∀ x : Fin G.numVerts, x ∈ ([] : List (Fin G.numVerts)) ↔ emptyLab G x = some true := by
    intro x; simp [emptyLab]
  obtain ⟨T, ⟨seg⟩, _, hgoal⟩ := blackPebSeg_of_not_surv G k (emptyLab G) [] hL h
  rcases hgoal with hsink | ⟨v, _, hvF⟩
  · exact ⟨(seg.relax (by simp)).toTrace hsink⟩
  · simp [emptyLab] at hvF

/-- Contrapositive form: if `G` cannot be black-pebbled with `k` pebbles, the Delayer survives `k`
rounds of the BSIW vertex-decision game. -/
theorem surv_of_not_blackPebblable (G : PebDAG) (k : Nat)
    (h : ¬ BlackPebblable G k) : Surv G (emptyLab G) k := by
  by_contra hns
  exact h (blackPebblable_of_not_surv G k hns)

/-- **Vertex-decision game lower bound on `ptcPebDAG m`.**
The Delayer survives at least `m / (5 * (Nat.log 2 m + 1))` rounds on `ptcPebDAG m`. -/
theorem ptcPebDAG_surv (m : Nat) :
    Surv (ptcPebDAG m) (emptyLab (ptcPebDAG m)) (m / (5 * (Nat.log 2 m + 1))) := by
  set L := Nat.log 2 m + 1
  set s := m / (5 * L)
  by_cases hs : s = 0
  · rw [hs]; trivial
  · apply surv_of_not_blackPebblable
    intro hpeb
    have hlb : m ≤ 2 * (s + 1) * L := ptc_black_pebbling_omega_n_over_log_n m s hpeb
    have hdiv : 5 * L * s ≤ m := Nat.mul_div_le m (5 * L)
    have hL_pos : 1 ≤ L := by omega
    have h4 : 2 * (s + 1) * L ≤ 4 * L * s := by
      calc 2 * (s + 1) * L ≤ 2 * (2 * s) * L := Nat.mul_le_mul_right L (by omega)
        _ = 4 * L * s := by ring
    have h5 : 5 * L * s = 4 * L * s + L * s := by ring
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    have hLs : 0 < L * s := Nat.mul_pos hL_pos hs_pos
    omega

/-- **Concrete discharge of `BSIWExpTreeVsLinearDAGSeparation.HardVertexGameFamily`.** -/
noncomputable def ptcHardVertexGameFamily : HardVertexGameFamily where
  G := ptcPebDAG
  sizeConst := 205002
  gameConst := 5
  size_le := ptcPebDAG_numVerts_le
  surv := ptcPebDAG_surv

/-- **Near-Optimal Exponential Tree-Like vs. Linear DAG-Like Resolution Separation
(`bsiw_ptc_near_optimal_separation`).**
Instantiates `bsiw_conditional_separation` on `ptcHardVertexGameFamily`: for every `m`,
`pebXorCNF (ptcPebDAG m)` is a `6`-CNF with `≤ 8 * (205002 * (m + 1)) + 2` clauses admitting a
linear-size DAG-like resolution refutation of size `≤ 26 * (205002 * (m + 1)) + 6`, whereas every
tree-like resolution refutation has at least `2 ^ (m / (5 * (Nat.log 2 m + 1)))` leaves. -/
theorem bsiw_ptc_near_optimal_separation (m : Nat) :
    (pebXorCNF (ptcPebDAG m)).length ≤ 8 * (205002 * (m + 1)) + 2 ∧
    cnfWidth (pebXorCNF (ptcPebDAG m)) ≤ 6 ∧
    (∃ π : DAGResProof (pebXorCNF (ptcPebDAG m)),
      π.size ≤ 26 * (205002 * (m + 1)) + 6) ∧
    ∀ T : TreeResProof (pebXorCNF (ptcPebDAG m)),
      2 ^ (m / (5 * (Nat.log 2 m + 1))) ≤ T.tree.leaves :=
  bsiw_conditional_separation ptcHardVertexGameFamily m

end PTCOmegaNOverLogNPebblingLB

end PNP
