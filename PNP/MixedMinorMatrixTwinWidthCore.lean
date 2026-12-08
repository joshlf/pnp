/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphOrderingPrincipleCore

/-!
# Mixed-Minor Matrix Equivalence and Trigraph Twin-Width Core
Formalizes trigraph contraction sequences, twin-width invariants, exact small-graph witnesses,
the Marcus–Tardos (`2004`, *J. Combin. Theory Ser. A* 107(1):153–160,
`doi:10.1016/j.jcta.2004.04.002`) permutation-matrix avoidance bound, and the bidirectional
equivalence between bounded graph twin-width and adjacency-matrix `k`-mixed-minor freeness from
Bonnet, Kim, Thomassé, and Watrigant (`BKTW '22`, *J. ACM* 69(1):Art. 3, 2022,
`doi:10.1145/3486655`).
## Attribution
Independent formalizations of twin-width and Marcus–Tardos appear in
https://github.com/google-deepmind/formal-papers (`MarcusTardos.lean`, `TwinWidth.lean`,
`TrigraphTwinWidth.lean`, `CliquewidthTwinWidth.lean`, `PlanarLayeredTreewidth.lean`,
`FOTransductionTww.lean`, `ConvexTwinWidth.lean`, and `HereditarySpeed.lean`), and tree-partition
infrastructure appears in https://github.com/cslib-community/cslib-frontier
(`TreePartition/Basic.lean`). Here we anchor directly to `PNP.GraphOrderingPrincipleCore`'s
`SimpleGraphSpec` and bridge downstream modules within this repository without duplicating external
codebases.
## Main Components
1. **Trigraphs, Partition Correspondence, & Contraction Width (`Section 1`):**
   - `TrigraphState`, `ContractionSeq`, `seqWidth`, `HasTwinWidthLe`, and `HasExactTwinWidth`.
   - Exact correspondence between incremental trigraph red edges and non-uniform part pairs
     (`step_red_iff_mixed_part`).
   - Complement invariance (`hasTwinWidthLe_complement`), induced-subgraph monotonicity
     (`hasTwinWidthLe_inducedSubgraph`), and first-merge symmetric-difference lower bound
     (`first_merge_lower_bound`).
2. **Exact Small-Graph Witnesses (`Section 2`):**
   - Kernel-checked `HasExactTwinWidth` witnesses for `K_5` (`0`), `2 K_2` (`0`), `K_{3,3}` (`0`),
     `P_4` (`1`), `P_5` (`1`), `C_5` (`2`), `Paley(9)` (`4`), and the Petersen graph (`4`),
     plus a sound branch-and-bound decision procedure `bbHasTwinWidthLe` for tiny instances.
3. **Matrix Divisions, `k`-Mixed Minors, & Marcus–Tardos (`Section 3`):**
   - `chooseNat`, `HasPermPattern`, `marcus_tardos_perm_avoidance` (`2 * k^4 * choose(k^2, k) * (r + c)`),
     `IsMixedRect`, `HasMixedMinor`, and `marcus_tardos_mixed_minor_blocks`.
4. **Twin-Width vs. `k`-Mixed-Minor Equivalence (`Section 4`):**
   - `hasTwinWidthLe_implies_mixedMinorFree` (`(2 * d + 4)`-mixed-minor-free ordering from DFS
     contraction-tree linearization) and `mixedMinorFree_implies_hasTwinWidthLe` (explicit Marcus–Tardos
     interval coarsening with run-equivalence and high-in-dirty part protection).
-/
namespace PNP.MixedMinorMatrixTwinWidthCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec nbrs mem_nbrs_iff mem_nbrs_comm
  self_not_mem_nbrs nodup_nbrs HasMaxDeg)
section Internal
open List (finRange mem_filter mem_finRange nodup_finRange countP_eq_length_filter mem_map mem_append mem_cons
  mem_flatMap mem_range length_cons length_nil length_append length_map length_finRange length_range getElem_mem
    any_eq_true all_eq_true nodup_cons pairwise_cons map_cons sum_cons countP_cons range_succ flatMap_cons mem_cons_self
      mem_cons_of_mem filter_cons mem_append_left mem_append_right length_singleton nodup_range pairwise_lt_range
        countP_nil countP_pos_iff range_zero take_zero drop_zero take_length isEmpty_iff)
open Bool (and_eq_true eq_false_iff false_eq_true or_eq_true not_eq_true')
private theorem jA {a b c : Nat} : a ≤ b → b ≤ c → a ≤ c := Nat.le_trans
private theorem jB {a b c : Nat} : a < b → b ≤ c → a < c := Nat.lt_of_lt_of_le
private theorem jC {n m : Nat} (k : Nat) (h : n ≤ m) : n * k ≤ m * k := Nat.mul_le_mul_right k h
private theorem jD (k : Nat) {n m : Nat} (h : n ≤ m) : k * n ≤ k * m := Nat.mul_le_mul_left k h
private theorem jE {a b : Nat} : a < b → a ≤ b := Nat.le_of_lt
private theorem jF (a : Nat) : a ≤ a := Nat.le_refl a
private theorem jG (a : Nat) : 0 ≤ a := Nat.zero_le a
private theorem jI {a b c d : Nat} : a ≤ b → c ≤ d → a + c ≤ b + d := Nat.add_le_add
private theorem jL {a b : Nat} : ¬b < a → a ≤ b := Nat.le_of_not_lt
private theorem jM {p : Prop} [Decidable p] : (decide p = true) = p := decide_eq_true_eq
private theorem jN {α : Type} {p : α → Bool} {l : List α} : l.countP p = (l.filter p).length :=
    List.countP_eq_length_filter
private theorem jP {n : Nat} (x : Fin n) : x ∈ List.finRange n := List.mem_finRange x
private theorem jQ (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n
private theorem jS {b : Bool} : b = false ↔ ¬b = true := Bool.eq_false_iff
private theorem jU {α : Type} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true ↔ a = b := beq_iff_eq
private theorem jV {α : Type} [BEq α] [LawfulBEq α] {a b : α} : (a != b) = true ↔ a ≠ b := bne_iff_ne
private theorem jW {n : Nat} {a b : Fin n} : a.val ≠ b.val → a ≠ b := Fin.ne_of_val_ne
private theorem jX {n m : Nat} : n ≤ m → n < m + 1 := Nat.lt_succ_of_le
private theorem jY (a b : Nat) : Nat.min a b ≤ b := Nat.min_le_right a b
private theorem jZ (n : Nat) : n < n + 1 := Nat.lt_succ_self n
private theorem kA {α : Type} [BEq α] [LawfulBEq α] {a b : α} : a ≠ b → (a == b) = false := beq_false_of_ne
private abbrev kSG := @SimpleGraphSpec
open Fin (val_castSucc val_succ)

/-! ## Section 1: Trigraphs, Partition Correspondence, and Contraction Width -/
/-- State of an incremental vertex-contraction sequence on `Fin n`, tracking which canonical part
representatives remain alive, the partition representative map `rep`, the symmetric irreflexive red
adjacency relation `red`, and validity flag `ok`. -/
structure TrigraphState (n : Nat) where
  alive : Fin n → Bool
  rep : Fin n → Fin n
  red : Fin n → Fin n → Bool
  ok : Bool
private abbrev kTS := @TrigraphState
/-- Initial trigraph of any simple graph on `n` vertices: every vertex is its own live singleton
part and no red edges exist. -/
def initTrigraph (n : Nat) : TrigraphState n := ⟨fun _ => true, fun x => x, fun _ _ => false, true⟩
/-- One contraction step merging live part `v` into distinct live part `u` with respect to graph `G`. -/
def stepTrigraph {n : Nat} (G : kSG n) (st : kTS n) (step : Fin n × Fin n) : kTS n :=
  let u := step.1; let v := step.2; if !(st.ok && st.alive u && st.alive v && u != v) then
    { st with ok := false }
  else
    { alive := fun x => st.alive x && x != v
      rep := fun x => if st.rep x == v then u else st.rep x
      red := fun x y =>
        if x == u && y != u then st.red u y || st.red v y || (G.adj u y != G.adj v y)
        else if y == u && x != u then st.red x u || st.red x v || (G.adj x u != G.adj x v) else st.red x y
      ok := true }
/-- Red degree of a vertex `u` in trigraph `st` (counting live vertices distinct from `u` joined to
`u` by a red edge). -/
def redDeg {n : Nat} (st : kTS n) (u : Fin n) : Nat :=
  if st.alive u then (finRange n).countP (fun v => st.alive v && u != v && st.red u v) else 0
/-- Maximum red degree over all live vertices in trigraph `st`. -/
def trigraphMaxRedDeg {n : Nat} (st : kTS n) : Nat := (finRange n).foldl (fun acc u => Nat.max acc (redDeg st u)) 0
/-- Number of live parts remaining in trigraph `st`. -/
def aliveCount {n : Nat} (st : TrigraphState n) : Nat := (finRange n).countP st.alive
/-- Run a sequence of merge pairs starting from `initTrigraph n`, returning the final validity and
alive count together with the maximum red degree encountered at any intermediate step. -/
def evalTraceAux {n : Nat} (G : SimpleGraphSpec n) :
    TrigraphState n → List (Fin n × Fin n) → Nat → (TrigraphState n × Nat)
  | st, [], acc => (st, acc)
  | st, p :: ps, acc => let st' := stepTrigraph G st p
      evalTraceAux G st' ps (Nat.max acc (trigraphMaxRedDeg st'))
/-- Partition-only validity check for a merge trace on `Fin n` (independent of graph edges). -/
def validMergeState (n : Nat) (alive : Fin n → Bool) (ok : Bool) : List (Fin n × Fin n) → Bool
  | [] => ok && (finRange n).countP alive ≤ 1
  | (u, v) :: ps => if ok && alive u && alive v && u != v then
        validMergeState n (fun x => alive x && x != v) true ps else false
/-- Boolean decision procedure checking that `steps` is a valid complete contraction sequence on `Fin n`. -/
def validMergeTrace (n : Nat) (steps : List (Fin n × Fin n)) : Bool := validMergeState n (fun _ => true) true steps
/-- Valid vertex-contraction sequence on `Fin n` ending in at most one live part. -/
structure ContractionSeq (n : Nat) where
  steps : List (Fin n × Fin n)
  valid : validMergeTrace n steps = true
/-- Maximum red degree (contraction width) achieved by `seq` on simple graph `G`. -/
def seqWidth {n : Nat} (G : kSG n) (seq : ContractionSeq n) : Nat := (evalTraceAux G (initTrigraph n) seq.steps 0).2
/-- Certificate predicate stating that `G` admits a contraction sequence of width at most `d`. -/
def HasTwinWidthLe {n : Nat} (G : SimpleGraphSpec n) (d : Nat) : Prop := ∃ seq : ContractionSeq n, seqWidth G seq ≤ d
/-- Exact twin-width predicate `tww(G) = d`. -/
def HasExactTwinWidth {n : Nat} (G : kSG n) (d : Nat) : Prop :=
  HasTwinWidthLe G d ∧ ∀ d', d' < d → ¬ HasTwinWidthLe G d'
private theorem qa {n : Nat} (G : kSG n) {st : kTS n} {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) : (stepTrigraph G st (u, v)).ok = true := by
  simp [stepTrigraph, hc]
private theorem qb {n : Nat} (G : kSG n) {st : kTS n} {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    (stepTrigraph G st (u, v)).alive = fun x => st.alive x && x != v := by simp [stepTrigraph, hc]
private theorem qc {n : Nat} (G : kSG n) {st : kTS n} {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    (stepTrigraph G st (u, v)).rep = fun x => if st.rep x == v then u else st.rep x := by simp [stepTrigraph, hc]
private theorem qd {n : Nat} (G : kSG n) (st : kTS n)
    (u v : Fin n) (ps : List (Fin n × Fin n)) (hval : validMergeState n st.alive st.ok ((u, v) :: ps) = true) :
    st.ok = true ∧ st.alive u = true ∧ st.alive v = true ∧ u ≠ v ∧
      (st.ok && st.alive u && st.alive v && u != v) = true ∧
      validMergeState n (stepTrigraph G st (u, v)).alive (stepTrigraph G st (u, v)).ok ps = true := by
  simp only [validMergeState] at hval; split at hval <;> [rename_i hc; contradiction]
  have hcb := hc; simp only [and_eq_true, jV, ne_eq] at hc; refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, hcb, ?_⟩
  rw [qa G hcb, qb G hcb]; exact hval
private theorem qe {n : Nat} (G : kSG n) (st : kTS n) (steps : List (Fin n × Fin n)) (acc : Nat)
    (hvalid : validMergeState n st.alive st.ok steps = true) : (evalTraceAux G st steps acc).1.ok = true ∧
      (finRange n).countP (evalTraceAux G st steps acc).1.alive ≤ 1 := by
  induction steps generalizing st acc with
  | nil => simp only [validMergeState, and_eq_true, jM] at hvalid; simpa [evalTraceAux] using hvalid
  | cons p _ ih => exact ih _ _ (qd G st p.1 p.2 _ hvalid).2.2.2.2.2
private theorem qf {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    a ≤ l.foldl (fun acc x => Nat.max acc (f x)) a := by
  induction l generalizing a with | nil => exact jF _ | cons _ _ ih => exact jA (Nat.le_max_left _ _) (ih _)
private theorem qg {α : Type} (f : α → Nat) (l : List α) (a : Nat) (x : α) (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => Nat.max acc (f y)) a := by
  induction l generalizing a with | nil => simp at hx | cons _ _ ih =>
    simp only [List.foldl_cons, mem_cons] at hx ⊢
    exact hx.elim (fun h => h ▸ jA (Nat.le_max_right _ _) (qf f _ _)) (ih _)
private theorem qh {α : Type} (f : α → Nat) (l : List α) (a0 M : Nat)
    (hm : ∀ x ∈ l, f x ≤ M) (ha0 : a0 ≤ M) : l.foldl (fun acc x => Nat.max acc (f x)) a0 ≤ M := by
  induction l generalizing a0 with | nil => exact ha0 | cons x _ ih =>
    exact ih _ (fun w hw => hm w (mem_cons_of_mem _ hw)) (Nat.max_le.mpr ⟨ha0, hm x mem_cons_self⟩)
private theorem qj {n : Nat} (st : kTS n) (u : Fin n) : redDeg st u ≤ trigraphMaxRedDeg st :=
  qg (redDeg st) (finRange n) 0 u (jP u)
private theorem qk {n : Nat} (G : kSG n)
    (st : kTS n) (ps : List (Fin n × Fin n)) (acc : Nat) : acc ≤ (evalTraceAux G st ps acc).2 := by
  induction ps generalizing st acc with | nil => exact jF _ | cons _ _ ih => exact jA (Nat.le_max_left _ _) (ih _ _)
/-- Predicate stating that two parts `P` and `Q` are non-uniformly connected (mixed) in `G`. -/
def IsMixedPartPair {n : Nat} (G : kSG n) (P Q : Fin n → Bool) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : Fin n, P a₁ = true ∧ P a₂ = true ∧ Q b₁ = true ∧ Q b₂ = true ∧ G.adj a₁ b₁ ≠ G.adj a₂ b₂
/-- Well-formedness invariants preserved at every prefix of a valid contraction trace. -/
private structure qm {n : Nat} (G : kSG n) (st : kTS n) : Prop where
  ok_true : st.ok = true
  alive_iff_rep : ∀ x, st.alive x = true ↔ st.rep x = x
  rep_idem : ∀ x, st.rep (st.rep x) = st.rep x
  red_symm : ∀ x y, st.red x y = st.red y x
  red_irrefl : ∀ x, st.red x x = false
  red_iff_mixed : ∀ x y, st.alive x = true → st.alive y = true → x ≠ y →
    (st.red x y = true ↔ ∃ a b, st.rep a = x ∧ st.rep b = y ∧ G.adj a b ≠ G.adj x y)
private theorem qn {n : Nat} (G : kSG n) : qm G (initTrigraph n) where
  ok_true := rfl; alive_iff_rep _ := ⟨fun _ => rfl, fun _ => rfl⟩; rep_idem _ := rfl
  red_symm _ _ := rfl; red_irrefl _ := rfl
  red_iff_mixed x y _ _ _ := ⟨fun h => by simp [initTrigraph] at h,
    fun ⟨_, _, ha, hb, hne⟩ => by simp only [initTrigraph] at ha hb; subst ha; subst hb; exact absurd rfl hne⟩
private theorem qp {n : Nat} {G : kSG n} {st : kTS n} (hinv : qm G st) (x : Fin n) : st.alive (st.rep x) = true :=
  (hinv.alive_iff_rep _).mpr (hinv.rep_idem x)
private theorem qq {n : Nat} {st : kTS n} {u v : Fin n}
    (h1 : st.ok = true) (h2 : st.alive u = true) (h3 : st.alive v = true) (h4 : u ≠ v) :
    (st.ok && st.alive u && st.alive v && u != v) = true := by simp [h1, h2, h3, h4]
private theorem qr (n : Nat) : (finRange n).countP (fun _ : Fin n => true) = n := by
  rw [jN, List.filter_eq_self.mpr (fun _ _ => rfl), length_finRange]
private theorem qt {α : Type} {l : List α} (hnd : l.Nodup) {p : α → Bool}
    (heq : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) : l.countP p ≤ 1 := by
  rw [jN]; by_contra hgt; have h2 : 2 ≤ (l.filter p).length := by omega
  match hf : l.filter p with
  | [] | [_] => simp [hf] at h2
  | a :: b :: _ =>
      have ha : a ∈ l.filter p := hf ▸ mem_cons_self; have hb : b ∈ l.filter p := hf ▸ mem_cons_of_mem _ mem_cons_self
      have hndf : (a :: b :: _).Nodup := hf ▸ hnd.filter _
      have := heq a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
      subst this; simp at hndf
private theorem qu {α : Type} {l : List α} {p : α → Bool} {a b : α}
    (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true) : 2 ≤ l.countP p := by
  rw [jN]
  exact jA (by simp) ((by simp [hab] : [a, b].Nodup).length_le_of_subset fun x hx => by
    simp only [mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨‹_›, ‹_›⟩)
private theorem qv {n : Nat} (G : kSG n) {st : kTS n} {u v y : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) (hyu : y ≠ u) : (stepTrigraph G st (u, v)).red u y =
      (st.red u y || st.red v y || (G.adj u y != G.adj v y)) := by simp [stepTrigraph, hc, hyu]
private theorem qw {n : Nat} (G : kSG n) {st : kTS n} {u v x : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) (hxu : x ≠ u) : (stepTrigraph G st (u, v)).red x u =
      (st.red x u || st.red x v || (G.adj x u != G.adj x v)) := by simp [stepTrigraph, hc, hxu]
private theorem qx {n : Nat} (G : kSG n) {st : kTS n} {u v x y : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true) (h1 : ¬(x = u ∧ y ≠ u)) (h2 : ¬(y = u ∧ x ≠ u)) :
    (stepTrigraph G st (u, v)).red x y = st.red x y := by simp [stepTrigraph, hc, h1, h2]
private theorem qy {n : Nat} (G : kSG n) {st : kTS n}
    (hinv : qm G st) {u v y : Fin n} (hu : st.alive u = true) (hv : st.alive v = true) (_huv : u ≠ v)
    (hay : st.alive y = true) (hyv : y ≠ v) (hyu : y ≠ u) (hc : (st.ok && st.alive u && st.alive v && u != v) = true) :
    (stepTrigraph G st (u, v)).red u y = true ↔
      ∃ a b, (stepTrigraph G st (u, v)).rep a = u ∧ (stepTrigraph G st (u, v)).rep b = y ∧ G.adj a b ≠ G.adj u y := by
  rw [qv G hc hyu, qc G hc]; simp only [or_eq_true, jV, ne_eq]; refine ⟨?_, ?_⟩
  · rintro ((hru | hrv) | hdiff)
    · obtain ⟨a, b, ha, hb, hab⟩ := (hinv.red_iff_mixed u y hu hay hyu.symm).mp hru
      exact ⟨a, b, by simp [ha], by simp [hb, hyv], hab⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := (hinv.red_iff_mixed v y hv hay hyv.symm).mp hrv; by_cases h1 : G.adj u y = G.adj v y
      { exact ⟨a, b, by simp [ha], by simp [hb, hyv], h1 ▸ hab⟩ }
      { exact ⟨v, y, by simp [(hinv.alive_iff_rep v).mp hv], by simp [(hinv.alive_iff_rep y).mp hay, hyv], Ne.symm h1⟩ }
    · exact ⟨v, y, by simp [(hinv.alive_iff_rep v).mp hv], by simp [(hinv.alive_iff_rep y).mp hay, hyv], Ne.symm hdiff⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have hb' : st.rep b = y := by
      by_cases hbv : st.rep b = v <;> [exact absurd (by simpa [hbv] using hb) hyu.symm; simpa [kA hbv] using hb]
    by_cases hav : st.rep a = v
    · by_cases h1 : G.adj u y = G.adj v y
      { exact Or.inl (Or.inr ((hinv.red_iff_mixed v y hv hay hyv.symm).mpr ⟨a, b, hav, hb', by rw [← h1]; exact hab⟩)) }
      { exact Or.inr h1 }
    · exact Or.inl (Or.inl ((hinv.red_iff_mixed u y hu hay hyu.symm).mpr
        ⟨a, b, by simpa [kA hav] using ha, hb', hab⟩))
private theorem qz {n : Nat} (G : kSG n) {st : kTS n}
    (hinv : qm G st) {u v : Fin n} (hu : st.alive u = true) (hv : st.alive v = true) (huv : u ≠ v) :
    qm G (stepTrigraph G st (u, v)) := by
  have hc := qq hinv.ok_true hu hv huv; have hal' := qb G hc; have hrep' := qc G hc
  have hred_symm : ∀ x y, (stepTrigraph G st (u, v)).red x y = (stepTrigraph G st (u, v)).red y x := fun x y => by
    by_cases hxu : x = u <;> by_cases hyu : y = u
    { rw [hxu, hyu] }; { rw [hxu, qv G hc hyu, qw G hc hyu]; simp [hinv.red_symm, G.symm] }
    { rw [hyu, qw G hc hxu, qv G hc hxu]; simp [hinv.red_symm, G.symm] }
    { rw [qx G hc (by simp [hxu]) (by simp [hyu]), qx G hc (by simp [hyu]) (by simp [hxu]), hinv.red_symm] }
  refine ⟨qa G hc, fun x => by
    rw [hal', hrep']; simp only [and_eq_true, jV, ne_eq]; by_cases hx : st.rep x = v
    · simp only [hx, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun ⟨hax, hxv⟩ => absurd (((hinv.alive_iff_rep x).mp hax).symm.trans hx) hxv, fun hxu => absurd
                                 ((hinv.alive_iff_rep _).mp hu |>.symm.trans (hxu ▸ hx)) huv⟩
    · simp only [kA hx, false_eq_true, ↓reduceIte]
      exact ⟨fun h => (hinv.alive_iff_rep x).mp h.1, fun hrx => ⟨(hinv.alive_iff_rep x).mpr hrx, fun h => hx (h ▸
                        hrx)⟩⟩,
    fun x => by
      rw [hrep']; dsimp only
      by_cases hx : st.rep x = v <;> [simp [hx, (hinv.alive_iff_rep u).mp hu]; simp [kA hx, hinv.rep_idem]],
    hred_symm, fun x => by rw [qx G hc (by simp) (by simp), hinv.red_irrefl], fun x y hx hy hxy => by
    rw [hal'] at hx hy; simp only [and_eq_true, jV, ne_eq] at hx hy; rcases hx with ⟨hax, hxv⟩
    rcases hy with ⟨hay, hyv⟩; by_cases hxu : x = u
    · subst hxu; exact qy G hinv hu hv huv hay hyv hxy.symm hc
    · by_cases hyu : y = u
      · rw [hyu, hred_symm x u]; have hiff := qy G hinv hu hv huv hax hxv (hyu ▸ hxy) hc
        exact ⟨fun hr => let ⟨a, b, ha, hb, _⟩ := hiff.mp hr; ⟨b, a, hb, ha, by rwa [G.symm b a, G.symm x u]⟩, fun ⟨a,
                           b, ha, hb, _⟩ => hiff.mpr ⟨b, a, hb, ha, by rwa [G.symm b a, G.symm u x]⟩⟩
      · rw [qx G hc (by simp [hxu]) (by simp [hyu]), hrep', hinv.red_iff_mixed x y hax hay hxy]
        exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨a, b, by simp [ha, hxv], by simp [hb, hyv], hab⟩,
          fun ⟨a, b, ha, hb, hab⟩ => ⟨a, b, by simpa [kA (show st.rep a ≠ v from fun h => hxu
                                       (by simpa [h] using ha.symm))] using ha,
                                         by
                                           simpa [kA (show st.rep b ≠ v from fun h => hyu
                                             (by simpa [h] using hb.symm))] using hb, hab⟩⟩⟩
/-- Correspondence between trigraph red edges and mixed part pairs in the underlying graph. -/
theorem step_red_iff_mixed_part {n : Nat} (G : SimpleGraphSpec n)
    (steps : List (Fin n × Fin n)) (hvalid : validMergeTrace n steps = true) :
    let st := (evalTraceAux G (initTrigraph n) steps 0).1; ∀ x y, st.alive x = true → st.alive y = true → x ≠ y →
      (st.red x y = true ↔ IsMixedPartPair G (fun a => st.rep a == x) (fun b => st.rep b == y)) := by
  have go : ∀ st acc ps, qm G st → validMergeState n st.alive st.ok ps = true →
      qm G (evalTraceAux G st ps acc).1 := by
    intro st acc ps hinv hval; induction ps generalizing st acc with
    | nil => simpa [evalTraceAux] using hinv
    | cons p _ ih =>
        obtain ⟨_, hu, hv, huv, _, hval'⟩ := qd G st p.1 p.2 _ hval; exact ih _ _ (qz G hinv hu hv huv) hval'
  have hinv := go (initTrigraph n) 0 steps (qn G) hvalid; intro st x y hx hy hxy
  rw [hinv.red_iff_mixed x y hx hy hxy]; constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨a, x, b, y, jU.mpr ha, jU.mpr ((hinv.alive_iff_rep x).mp hx),
      jU.mpr hb, jU.mpr ((hinv.alive_iff_rep y).mp hy), hab⟩
  · rintro ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, hab⟩
    simp only [jU] at ha1 ha2 hb1 hb2; by_cases h1 : G.adj a1 b1 = G.adj x y
    { rw [h1] at hab; exact ⟨a2, b2, ha2, hb2, hab.symm⟩ }; { exact ⟨a1, b1, ha1, hb1, h1⟩ }
/-- Graph complement of a simple graph `G` (`adj' u v = (u != v && !G.adj u v)`). -/
def complementGraph {n : Nat} (G : kSG n) : kSG n :=
  ⟨fun u v => u != v && !G.adj u v, fun u v => by
    have hb : (u != v) = (v != u) := (by rw [Bool.eq_iff_iff]; simp only [jV, ne_eq]; rw [eq_comm])
    rw [hb, G.symm u v], by simp⟩
private def q0 {n : Nat} (st1 st2 : kTS n) : Prop :=
  st1.ok = st2.ok ∧ st1.alive = st2.alive ∧ st1.rep = st2.rep ∧
    ∀ x y, st1.alive x = true → st1.alive y = true → st1.red x y = st2.red x y
private theorem q1 {n : Nat} {st1 st2 : kTS n} (hc : q0 st1 st2) (u : Fin n) : redDeg st1 u = redDeg st2 u := by
  rcases hc with ⟨_, halive, _, hred⟩; dsimp only [redDeg]; rw [halive]; by_cases hu : st2.alive u = true
  · simp only [hu, ↓reduceIte, jN]; congr 1; refine List.filter_congr (fun v _ => ?_); by_cases hv : st2.alive v = true
    { simp only [hv, Bool.true_and, hred u v (by rw [halive]; exact hu) (by rw [halive]; exact hv)] }
    { simp [jS.mpr hv] }
  · simp [hu]
private theorem q3 {n : Nat} {st1 st2 : kTS n} (hc : q0 st1 st2) : trigraphMaxRedDeg st1 = trigraphMaxRedDeg st2 := by
  dsimp only [trigraphMaxRedDeg]
  have hcongr : ∀ (l : List (Fin n)) (acc : Nat), l.foldl (fun a u => Nat.max a (redDeg st1 u)) acc =
      l.foldl (fun a u => Nat.max a (redDeg st2 u)) acc := fun l acc => by
    induction l generalizing acc with | nil => rfl | cons x _ ih => simp only [List.foldl_cons]; rw [q1 hc x, ih]
  exact hcongr (finRange n) 0
private theorem q4 {n : Nat} (G : kSG n) {st1 st2 : kTS n} (hc : q0 st1 st2) (p : Fin n × Fin n) :
    q0 (stepTrigraph (complementGraph G) st1 p) (stepTrigraph G st2 p) := by
  rcases p with ⟨u, v⟩; rcases hc with ⟨hok, halive, hrep, hred⟩
  by_cases hcond : (st2.ok && st2.alive u && st2.alive v && u != v) = true
  · have hcond1 : (st1.ok && st1.alive u && st1.alive v && u != v) = true := by rw [hok, halive]; exact hcond
    have hcond2 := hcond; simp only [and_eq_true, jV, ne_eq] at hcond
    have hu1 : st1.alive u = true := halive ▸ hcond.1.1.2; have hv1 : st1.alive v = true := halive ▸ hcond.1.2
    refine ⟨by simp [stepTrigraph, hcond1, hcond2],
      by simp only [stepTrigraph, hcond1, hcond2, Bool.not_true, false_eq_true, ↓reduceIte]; rw [halive],
      by
        simp only [stepTrigraph, hcond1, hcond2, Bool.not_true, false_eq_true, ↓reduceIte]
        rw [hrep], fun x y hx hy => ?_⟩
    rw [qb _ hcond1] at hx hy; simp only [and_eq_true, jV, ne_eq] at hx hy
    have hsame : ∀ z, z ≠ u → z ≠ v →
        ((complementGraph G).adj u z != (complementGraph G).adj v z) = (G.adj u z != G.adj v z) := fun z hzu hzv => by
      simp [complementGraph, jV.mpr hzu.symm, jV.mpr hzv.symm]
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · rw [hxu, hyu, qx _ hcond1 (by simp) (by simp),
        qx _ hcond2 (by simp) (by simp), hred u u hu1 hu1]
    · rw [hxu, qv _ hcond1 hyu, qv _ hcond2 hyu,
        hred u y hu1 hy.1, hred v y hv1 hy.1, hsame y hyu hy.2]
    · rw [hyu, qw _ hcond1 hxu, qw _ hcond2 hxu, hred x u hx.1 hu1,
        hred x v hx.1 hv1, (complementGraph G).symm x u, (complementGraph G).symm x v, G.symm x u, G.symm x v,
        hsame x hxu hx.2]
    · rw [qx _ hcond1 (by simp [hxu]) (by simp [hyu]),
        qx _ hcond2 (by simp [hxu]) (by simp [hyu]), hred x y hx.1 hy.1]
  · have h2f := jS.mpr hcond
    have h1f : (st1.ok && st1.alive u && st1.alive v && u != v) = false := (by rw [hok, halive]; exact h2f)
    exact ⟨by simp [stepTrigraph, h1f, h2f],
      by simp only [stepTrigraph, h1f, h2f, Bool.not_false, ↓reduceIte]; exact halive,
      by simp only [stepTrigraph, h1f, h2f, Bool.not_false, ↓reduceIte]; exact hrep, fun x y hx hy => by
        simp only [stepTrigraph, h1f, h2f, Bool.not_false, ↓reduceIte] at hx hy ⊢; exact hred x y hx hy⟩
private theorem q5 {n : Nat} (G : kSG n)
    (st1 st2 : kTS n) (steps : List (Fin n × Fin n)) (acc : Nat) (hc : q0 st1 st2) :
    (evalTraceAux (complementGraph G) st1 steps acc).2 = (evalTraceAux G st2 steps acc).2 := by
  induction steps generalizing st1 st2 acc with | nil => rfl | cons p ps ih =>
    dsimp only [evalTraceAux]; have hc' := q4 G hc p; rw [q3 hc']; exact ih _ _ _ hc'
/-- Twin-width is invariant under graph complementation (`tww(G^c) = tww(G)`). -/
theorem hasTwinWidthLe_complement {n : Nat} (G : SimpleGraphSpec n) (d : Nat) :
    HasTwinWidthLe (complementGraph G) d ↔ HasTwinWidthLe G d := by
  have heq : ∀ seq : ContractionSeq n, seqWidth (complementGraph G) seq = seqWidth G seq := fun seq =>
    q5 G (initTrigraph n) (initTrigraph n) seq.steps 0 ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  exact ⟨fun ⟨s, h⟩ => ⟨s, (heq s) ▸ h⟩, fun ⟨s, h⟩ => ⟨s, (heq s).symm ▸ h⟩⟩
/-- Induced subgraph of `G` along vertex map `f : Fin m → Fin n`. -/
def inducedSubgraph {n m : Nat} (G : kSG n) (f : Fin m → Fin n) : kSG m :=
  ⟨fun u v => G.adj (f u) (f v), fun u v => G.symm (f u) (f v), fun u => G.irrefl (f u)⟩
private def q6 {n m : Nat} (f : Fin m → Fin n) :
    (Fin n → Bool) → (Fin n → Fin n) → (Fin m → Bool) → List (Fin n × Fin n) → List (Fin m × Fin m)
  | _, _, _, [] => []
  | aliveN, repN, aliveM, (u, v) :: ps => if aliveN u && aliveN v && u != v then
        let findRep (target : Fin n) : Option (Fin m) := (finRange m).find? (fun i => aliveM i && repN (f i) == target)
        let aliveN' := fun x => aliveN x && x != v; let repN' := fun x => if repN x == v then u else repN x
        match findRep u, findRep v with
        | some i, some j => if i != j then
              (i, j) :: q6 f aliveN' repN' (fun k => aliveM k && k != j) ps else
              q6 f aliveN' repN' aliveM ps
        | _, _ => q6 f aliveN' repN' aliveM ps else q6 f aliveN repN aliveM ps
private theorem q7 {n m : Nat} (G : kSG n) (f : Fin m → Fin n) (stN : kTS n) (stM : kTS m) (hinvN : qm G stN)
    (hinvM : qm (inducedSubgraph G f) stM) (hrep : ∀ i : Fin m, ∃ x : Fin n, stN.alive x = true ∧
      ∀ k : Fin m, stM.rep k = stM.rep i → stN.rep (f k) = stN.rep (f i))
    (hinj : ∀ i j : Fin m, stM.alive i = true → stM.alive j = true → i ≠ j → stN.rep (f i) ≠ stN.rep (f j))
    (hsame : ∀ i : Fin m, stM.alive i = true → stN.alive (stN.rep (f i)) = true)
    (i : Fin m) (hi : stM.alive i = true) : redDeg stM i ≤ redDeg stN (stN.rep (f i)) := by
  dsimp only [redDeg]; simp only [hi, hsame i hi, ↓reduceIte]; let mapFn : Fin m → Fin n := fun j => stN.rep (f j)
  have hsub : ∀ j ∈ (finRange m).filter (fun j => stM.alive j && i != j && stM.red i j),
      mapFn j ∈ (finRange n).filter
        (fun y => stN.alive y && stN.rep (f i) != y && stN.red (stN.rep (f i)) y) := fun j hj => by
    simp only [mem_filter, jP, true_and, and_eq_true, jV, ne_eq] at hj ⊢
    rcases hj with ⟨⟨haj, hij⟩, hredM⟩; refine ⟨⟨hsame j haj, hinj i j hi haj hij⟩, ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (hinvM.red_iff_mixed i j hi haj hij).mp hredM
    rw [hinvN.red_iff_mixed (stN.rep (f i)) (mapFn j) (hsame i hi) (hsame j haj) (hinj i j hi haj hij)]
    have ha_n : stN.rep (f a) = stN.rep (f i) := (hrep i).choose_spec.2 a (by rw [ha, (hinvM.alive_iff_rep i).mp hi])
    have hb_n : stN.rep (f b) = mapFn j := (hrep j).choose_spec.2 b (by rw [hb, (hinvM.alive_iff_rep j).mp haj])
    by_cases h1 : G.adj (f a) (f b) = G.adj (stN.rep (f i)) (mapFn j)
    { exact ⟨f i, f j, rfl, rfl, fun heq => hab (h1.trans heq.symm)⟩ }; { exact ⟨f a, f b, ha_n, hb_n, h1⟩ }
  have hnodup : (((finRange m).filter (fun j => stM.alive j && i != j && stM.red i j)).map mapFn).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => by
      simp only [mem_filter, and_eq_true] at hx hy; by_contra hne; exact hinj x y hx.2.1.1 hy.2.1.1 hne hxy)
      ((jQ m).filter _)
  rw [jN, jN, ← length_map (f := mapFn)]
  exact hnodup.length_le_of_subset fun y hy => by obtain ⟨j, hj, rfl⟩ := mem_map.mp hy; exact hsub j hj
/-- Any prefix invariant connecting a graph trace to its restricted subgraph trace. -/
private structure q8 {n m : Nat} (G : kSG n) (f : Fin m → Fin n)
    (stN : kTS n) (stM : kTS m) : Prop where
  invN : qm G stN
  invM : qm (inducedSubgraph G f) stM
  alive_inj : ∀ i j : Fin m, stM.alive i = true → stM.alive j = true → i ≠ j → stN.rep (f i) ≠ stN.rep (f j)
  alive_in_N : ∀ i : Fin m, stM.alive i = true → stN.alive (stN.rep (f i)) = true
  part_refine : ∀ k i : Fin m, stM.rep k = i → stM.alive i = true → stN.rep (f k) = stN.rep (f i)
  cover : ∀ k : Fin m, ∃ i : Fin m, stM.alive i = true ∧ stM.rep k = i ∧ stN.rep (f k) = stN.rep (f i)
private theorem q9 {n m : Nat} (G : kSG n) (f : Fin m → Fin n)
    {stN : kTS n} {stM : kTS m} (hrinv : q8 G f stN stM) {u v : Fin n}
    (hu : stN.alive u = true) (hv : stN.alive v = true) (huv : u ≠ v)
    (hnone : (∀ i : Fin m, stM.alive i = true → stN.rep (f i) ≠ u) ∨
      (∀ i : Fin m, stM.alive i = true → stN.rep (f i) ≠ v)) :
    q8 G f (stepTrigraph G stN (u, v)) stM := by
  have hcN := qq hrinv.invN.ok_true hu hv huv; have hal' := qb G hcN; have hrep' := qc G hcN
  refine ⟨qz G hrinv.invN hu hv huv, hrinv.invM, fun i j hai haj hij => by
    rw [hrep']; dsimp only; rcases hnone with hnoU | hnoV
    · by_cases h1 : stN.rep (f i) = v <;> by_cases h2 : stN.rep (f j) = v <;>
        [exact absurd (h1.trans h2.symm) (hrinv.alive_inj i j hai haj hij); simp [h1, kA h2, Ne.symm (hnoU j haj)];
         simp [h2, kA h1, hnoU i hai]; simp [kA h1, kA h2, hrinv.alive_inj i j hai haj hij]]
    · simp [kA (hnoV i hai), kA (hnoV j haj), hrinv.alive_inj i j hai haj hij],
    fun i hai => by
      rw [hal', hrep']; dsimp only
      by_cases hi : stN.rep (f i) = v <;> [simp [hi, hu, huv]; simp [kA hi, hrinv.alive_in_N i hai, hi]],
    fun k i hki hai => by rw [hrep']; dsimp only; rw [hrinv.part_refine k i hki hai],
    fun k => let ⟨i, hai, hki, hkN⟩ := hrinv.cover k; ⟨i, hai, hki, by rw [hrep']; dsimp only; rw [hkN]⟩⟩
private theorem qA {n m : Nat} (G : kSG n) (f : Fin m → Fin n)
    (hf : ∀ i j : Fin m, f i = f j → i = j) (steps : List (Fin n × Fin n)) (hvalid : validMergeTrace n steps = true) :
    let rsteps := q6 f (fun _ => true) (fun x => x) (fun _ => true) steps
    validMergeTrace m rsteps = true ∧ (evalTraceAux (inducedSubgraph G f) (initTrigraph m) rsteps 0).2 ≤
        (evalTraceAux G (initTrigraph n) steps 0).2 := by
  have go : ∀ stN stM accN accM (ps : List (Fin n × Fin n)), q8 G f stN stM →
      validMergeState n stN.alive stN.ok ps = true → accM ≤ accN →
      let rps := q6 f stN.alive stN.rep stM.alive ps; validMergeState m stM.alive stM.ok rps = true ∧
        (evalTraceAux (inducedSubgraph G f) stM rps accM).2 ≤ (evalTraceAux G stN ps accN).2 := by
    intro stN stM accN accM ps hrinv hval hacc; induction ps generalizing stN stM accN accM with
    | nil =>
        simp only [q6, validMergeState, evalTraceAux] at hval ⊢; simp only [and_eq_true, jM] at hval
        refine ⟨and_eq_true _ _ |>.mpr ⟨hrinv.invM.ok_true, decide_eq_true ?_⟩, hacc⟩; rw [jN] at hval
        exact qt (jQ m) fun i _ j _ hai haj => by
          by_contra hij; have h2 := qu (hrinv.alive_inj i j hai haj hij)
            (jP _) (jP _) (hrinv.alive_in_N i hai) (hrinv.alive_in_N j haj)
          rw [jN] at h2; omega
    | cons p ps ih =>
        rcases p with ⟨u, v⟩; obtain ⟨_, hu, hv, huv, hcN, hvalN'⟩ := qd G stN u v ps hval
        let stN' := stepTrigraph G stN (u, v); have invN' := qz G hrinv.invN hu hv huv
        have halN' := qb G hcN; have hrepN' := qc G hcN; dsimp only [q6]
        simp only [show (stN.alive u && stN.alive v && u != v) = true by simp [hu, hv, huv], ↓reduceIte]
        let rps := q6 f (fun x => stN.alive x && x != v) (fun x => if stN.rep x == v then u else stN.rep x) stM.alive ps
        have skipGo : (∀ i, stM.alive i = true → stN.rep (f i) ≠ u) ∨ (∀ i, stM.alive i = true → stN.rep (f i) ≠ v) →
            validMergeState m stM.alive stM.ok rps = true ∧
            (evalTraceAux (inducedSubgraph G f) stM rps accM).2 ≤ (evalTraceAux G stN' ps (Nat.max accN
              (trigraphMaxRedDeg stN'))).2 :=
          fun hnone => by
            have hih := ih stN' stM (Nat.max accN (trigraphMaxRedDeg stN')) accM
              (q9 G f hrinv hu hv huv hnone) hvalN' (jA hacc (Nat.le_max_left _ _))
            rw [halN', hrepN'] at hih; exact hih
        cases hfindU : (finRange m).find? (fun i => stM.alive i && stN.rep (f i) == u) with
        | none => simpa only [hfindU, rps, evalTraceAux] using skipGo (Or.inl fun i hai h => by
            have := List.find?_eq_none.mp hfindU i (jP i); simp [hai, h] at this)
        | some i0 => cases hfindV : (finRange m).find? (fun j => stM.alive j && stN.rep (f j) == v) with
          | none => simpa only [hfindU, hfindV, rps, evalTraceAux] using skipGo (Or.inr fun i hai h => by
              have := List.find?_eq_none.mp hfindV i (jP i); simp [hai, h] at this)
          | some j0 =>
              have hi0_p := List.find?_some hfindU; have hj0_p := List.find?_some hfindV
              simp only [and_eq_true, jU] at hi0_p hj0_p; rcases hi0_p with ⟨hai0, hri0⟩; rcases hj0_p with ⟨haj0, hrj0⟩
              have hij : i0 ≠ j0 := fun heq => huv (by subst heq; exact hri0.symm.trans hrj0)
              dsimp only; simp only [jV.mpr hij, ↓reduceIte]
              let stM' := stepTrigraph (inducedSubgraph G f) stM (i0, j0)
              have invM' := qz (inducedSubgraph G f) hrinv.invM hai0 haj0 hij
              have hcM := qq hrinv.invM.ok_true hai0 haj0 hij
              have halM' := qb (inducedSubgraph G f) hcM; have hrepM' := qc (inducedSubgraph G f) hcM
              have huniq_v : ∀ x, stM.alive x = true → stN.rep (f x) = v → x = j0 := fun x hax hrx => by
                by_contra hxj; exact hrinv.alive_inj x j0 hax haj0 hxj (hrx.trans hrj0.symm)
              have hrinv' : q8 G f stN' stM' := ⟨invN', invM',
                fun i j hai haj hne => by
                  rw [halM'] at hai haj; simp only [and_eq_true, jV, ne_eq] at hai haj; rw [hrepN']
                  by_cases h1 : stN.rep (f i) = v; { exact absurd (huniq_v i hai.1 h1) hai.2 }
                  by_cases h2 : stN.rep (f j) = v; { exact absurd (huniq_v j haj.1 h2) haj.2 }
                  simp [kA h1, kA h2, hrinv.alive_inj i j hai.1 haj.1 hne],
                fun i hai => by
                  rw [halM'] at hai; simp only [and_eq_true, jV, ne_eq] at hai
                  rw [halN', hrepN']; dsimp only; have h1 : stN.rep (f i) ≠ v := fun h => hai.2 (huniq_v i hai.1 h)
                  simp [kA h1, hrinv.alive_in_N i hai.1, h1],
                fun k i hki hai => by
                  rw [halM'] at hai; rw [hrepM'] at hki; rw [hrepN']; dsimp only
                  simp only [and_eq_true, jV, ne_eq] at hai; by_cases hkj : stM.rep k = j0
                  · simp only [hkj, beq_self_eq_true, ↓reduceIte] at hki; subst hki
                    simp [hrinv.part_refine k j0 hkj haj0 |>.trans hrj0, hri0]
                  · simp only [kA hkj, false_eq_true, ↓reduceIte] at hki; rw [hrinv.part_refine k i hki hai.1],
                fun k => by
                  obtain ⟨a, haa, hka, hkN⟩ := hrinv.cover k; by_cases haj : a = j0
                  · subst haj
                    exact ⟨i0, by rw [halM']; simp [hai0, hij], by rw [hrepM']; simp [hka],
                      by rw [hrepN']; dsimp only; rw [hkN, hrj0]; simp [hri0]⟩
                  · exact ⟨a, by rw [halM']; simp [haa, haj], by rw [hrepM']; simp [hka, haj],
                      by rw [hrepN']; dsimp only; rw [hkN]⟩⟩
              have hmax_step : trigraphMaxRedDeg stM' ≤ trigraphMaxRedDeg stN' := qh _ _ 0 _ (fun z _ => by
                by_cases hza : stM'.alive z = true
                · exact jA (q7 G f _ _ invN' invM' (fun a => by
                    obtain ⟨i', hi', hka, hNa⟩ := hrinv'.cover a; exact ⟨_, hrinv'.alive_in_N i' hi', fun k hsame => by
                      rw [hrinv'.part_refine k i' (by rw [hsame, hka]) hi', hNa]⟩)
                    hrinv'.alive_inj hrinv'.alive_in_N z hza) (qj _ _)
                · simp [redDeg, hza]) (jG _)
              have hih := ih stN' stM' _ _ hrinv' hvalN' (Nat.max_le.mpr ⟨jA hacc (Nat.le_max_left _ _),
                jA hmax_step (Nat.le_max_right _ _)⟩)
              rw [halN', hrepN', halM'] at hih; refine ⟨?_, hih.2⟩
              simp only [validMergeState, hcM, ↓reduceIte]; rw [invM'.ok_true] at hih; exact hih.1
  exact go (initTrigraph n) (initTrigraph m) 0 0 steps
    ⟨qn G, qn (inducedSubgraph G f), fun i j _ _ hij h => hij (hf i j h),
      fun _ _ => rfl, fun k i hki _ => by
        simp only [initTrigraph] at hki ⊢; rw [hki], fun k => ⟨k, rfl, rfl, rfl⟩⟩ hvalid (jF 0)
/-- Twin-width is monotone under taking induced subgraphs (`tww(G[S]) ≤ tww(G)`). -/
theorem hasTwinWidthLe_inducedSubgraph {n m : Nat} (G : SimpleGraphSpec n)
    (f : Fin m → Fin n) (hf : ∀ i j : Fin m, f i = f j → i = j) (d : Nat) (hd : HasTwinWidthLe G d) :
    HasTwinWidthLe (inducedSubgraph G f) d := by
  rcases hd with ⟨seq, hseq⟩; have hres := qA G f hf seq.steps seq.valid; refine ⟨⟨_, hres.1⟩, jA hres.2 hseq⟩
/-- Neighborhood symmetric-difference count between two distinct vertices `u ≠ v` in `G`. -/
def symDiffDeg {n : Nat} (G : kSG n) (u v : Fin n) : Nat :=
  (finRange n).countP (fun w => w != u && w != v && (G.adj u w != G.adj v w))
/-- General first-merge lower bound: if every distinct pair `u ≠ v` has symmetric-difference degree
at least `d` (`2 ≤ n`), then every valid contraction sequence has width at least `d`. -/
theorem first_merge_lower_bound {n d : Nat} (G : SimpleGraphSpec n) (hn : 2 ≤ n)
    (hmin : ∀ u v : Fin n, u ≠ v → d ≤ symDiffDeg G u v) : ∀ seq : ContractionSeq n, d ≤ seqWidth G seq := by
  intro seq; have hval := seq.valid; cases hsteps : seq.steps with
  | nil =>
      dsimp only [validMergeTrace] at hval; rw [hsteps] at hval
      simp only [validMergeState, Bool.true_and, jM, qr] at hval; omega
  | cons p ps =>
      rcases p with ⟨u, v⟩; dsimp only [validMergeTrace] at hval; rw [hsteps] at hval
      simp only [validMergeState] at hval; have huv : u ≠ v := fun heq => by subst heq; simp at hval
      have hc : ((initTrigraph n).ok && (initTrigraph n).alive u && (initTrigraph n).alive v && u != v) = true := by
        simp [initTrigraph, huv]
      have halu : (stepTrigraph G (initTrigraph n) (u, v)).alive u = true := (by simp [stepTrigraph, initTrigraph, huv])
      have hcnt : redDeg (stepTrigraph G (initTrigraph n) (u, v)) u = symDiffDeg G u v := by
        dsimp only [redDeg, symDiffDeg]; simp only [halu, ↓reduceIte]; congr 1; funext w
        rw [show (stepTrigraph G (initTrigraph n) (u, v)).alive w = (w != v) by simp [stepTrigraph, initTrigraph, huv]]
        by_cases hwu : w = u; { subst hwu; simp }; rw [qv G hc hwu]; by_cases hwv : w = v; { subst hwv; simp }
        simp only [initTrigraph, Bool.false_or, jV.mpr hwu, jV.mpr (Ne.symm hwu),
          jV.mpr hwv, Bool.and_true, Bool.true_and]
      dsimp only [seqWidth]; rw [hsteps]
      exact jA (hcnt ▸ hmin u v huv) (jA (qj _ u)
        (jA (Nat.le_max_right 0 _) (qk G _ ps _)))
/-- Helper combining an explicit witness trace (`seqWidth ≤ d`) with the first-merge lower bound
into a one-line `HasExactTwinWidth` certificate. -/
theorem exactTwinWidth_of_firstMerge {n d : Nat} (G : SimpleGraphSpec n) (steps : List (Fin n × Fin n))
    (hvalid : validMergeTrace n steps = true) (hupper : (evalTraceAux G (initTrigraph n) steps 0).2 ≤ d)
    (hlower : 0 < d → 2 ≤ n ∧ ∀ u v : Fin n, u ≠ v → d ≤ symDiffDeg G u v) : HasExactTwinWidth G d := by
  refine ⟨⟨⟨steps, hvalid⟩, hupper⟩, fun d' hd' ⟨seq', _⟩ => ?_⟩
  rcases hlower (by omega) with ⟨hn, hmin⟩; have := first_merge_lower_bound G hn hmin seq'; omega
/-- Executable branch-and-bound checker deciding whether trigraph `st` can reach width `≤ d`
within `fuel` remaining contraction steps. -/
def bbSearch {n : Nat} (G : SimpleGraphSpec n) (d : Nat) : Nat → TrigraphState n → Bool
  | 0, st => st.ok && (finRange n).countP st.alive ≤ 1
  | fuel + 1, st => if !st.ok then false else if (finRange n).countP st.alive ≤ 1 then true
      else (finRange n).any fun u => if !st.alive u then false else (finRange n).any fun v =>
          if !st.alive v || u == v then false
          else let st' := stepTrigraph G st (u, v); trigraphMaxRedDeg st' ≤ d && bbSearch G d fuel st'
/-- Soundness of the branch-and-bound decision procedure: if `HasTwinWidthLe G d`, then
`bbSearch G d seq.steps.length (initTrigraph n)` returns `true`. -/
theorem bbSearch_sound {n d : Nat} (G : SimpleGraphSpec n) :
    ∀ (steps : List (Fin n × Fin n)) (st : TrigraphState n) (acc : Nat), qm G st →
      validMergeState n st.alive st.ok steps = true → (evalTraceAux G st steps acc).2 ≤ d → acc ≤ d →
      bbSearch G d steps.length st = true := by
  intro steps st acc hinv hval hmax hacc; induction steps generalizing st acc with
  | nil => simp only [validMergeState, and_eq_true, jM] at hval; simp [bbSearch, hval.1, hval.2]
  | cons p ps ih =>
      rcases p with ⟨u, v⟩; obtain ⟨_, hu, hv, huv, _, hval'⟩ := qd G st u v ps hval
      have hcnt : 2 ≤ (finRange n).countP st.alive := qu huv (jP _) (jP _) hu hv
      have hstep_le := jA (Nat.le_max_right _ _) (jA (qk G _ ps _) hmax)
      have hrec := ih _ _ (qz G hinv hu hv huv) hval' hmax (Nat.max_le.mpr ⟨hacc, hstep_le⟩)
      simp only [length_cons, bbSearch, hinv.ok_true, Bool.not_true, false_eq_true, ↓reduceIte,
        show ¬ ((finRange n).countP st.alive ≤ 1) by omega]
      rw [any_eq_true]; refine ⟨u, jP u, ?_⟩; simp only [hu, Bool.not_true, false_eq_true, ↓reduceIte]; rw [any_eq_true]
      exact ⟨v, jP v, by simp [hv, huv, hstep_le, hrec]⟩
/-- Bounded-length branch-and-bound checker deciding `HasTwinWidthLe G d` using fuel `n`. -/
def bbHasTwinWidthLe {n : Nat} (G : kSG n) (d : Nat) : Bool :=
  bbSearch G d (if n = 0 then 0 else n - 1) (initTrigraph n)
private theorem qB {α : Type} [DecidableEq α] :
    ∀ (l : List α) (p : α → Bool) (a : α), a ∈ l → p a = true → l.countP (fun x => p x && x != a) + 1 ≤ l.countP p := by
  intro l p a ha hpa; induction l with | nil => simp at ha | cons x xs ih =>
    simp only [mem_cons] at ha; rcases ha with rfl | hmem
    · have hle : xs.countP (fun y => p y && y != a) ≤ xs.countP p := by
        clear ih hpa; induction xs with | nil => exact jF 0 | cons y _ ihy =>
          simp only [countP_cons]; by_cases h1 : p y = true <;> by_cases h2 : (y != a) = true <;> simp [h1, h2] <;>
            omega
      simp only [countP_cons, hpa, bne_self_eq_false, Bool.and_false, false_eq_true, ↓reduceIte]; omega
    · have hrec := ih hmem; simp only [countP_cons]
      by_cases h1 : p x = true <;> by_cases h2 : (x != a) = true <;> simp [h1, h2] <;> omega
private theorem qC {n : Nat} (steps : List (Fin n × Fin n))
    (alive : Fin n → Bool) (ok : Bool) (hval : validMergeState n alive ok steps = true) :
    steps.length ≤ if (finRange n).countP alive = 0 then 0 else (finRange n).countP alive - 1 := by
  induction steps generalizing alive ok with | nil => simp | cons p ps ih =>
    rcases p with ⟨u, v⟩; simp only [validMergeState] at hval; split at hval <;> [rename_i hc; contradiction]
    simp only [and_eq_true, jV, ne_eq] at hc; rcases hc with ⟨⟨⟨_, hu⟩, hv⟩, huv⟩
    have hrec := ih (fun x => alive x && x != v) true hval; have hcnt_ge2 := qu huv (jP _) (jP _) hu hv
    have hdrop := qB (finRange n) alive v (jP v) hv; simp only [length_cons]; split at hrec <;> split <;> omega
private theorem qD {n d : Nat} (G : kSG n) (f1 f2 : Nat)
    (st : kTS n) (hf : f1 ≤ f2) (hb : bbSearch G d f1 st = true) : bbSearch G d f2 st = true := by
  induction f1 generalizing f2 st with
  | zero => simp only [bbSearch, and_eq_true, jM] at hb; cases f2 <;> simp [bbSearch, hb.1, hb.2]
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          simp only [bbSearch] at hb ⊢; split at hb <;> [contradiction; rename_i hok]
          simp only [jS.mpr hok, false_eq_true, ↓reduceIte]; split at hb
          · rename_i hcnt; simp only [hcnt, ↓reduceIte]
          · rename_i hcnt; simp only [hcnt, ↓reduceIte]; rw [any_eq_true] at hb ⊢
            rcases hb with ⟨u, hu, hbu⟩; refine ⟨u, hu, ?_⟩; split at hbu <;> [contradiction; rename_i hau]
            simp only [jS.mpr hau, false_eq_true, ↓reduceIte]; rw [any_eq_true] at hbu ⊢
            rcases hbu with ⟨v, hv, hbv⟩; refine ⟨v, hv, ?_⟩; split at hbv <;> [contradiction; rename_i hcv]
            simp only [jS.mpr hcv, false_eq_true, ↓reduceIte, and_eq_true] at hbv ⊢
            exact ⟨hbv.1, ih k2 (stepTrigraph G st (u, v)) (by omega) hbv.2⟩
/-- Refuting `HasTwinWidthLe G d` directly via `bbHasTwinWidthLe G d = false`. -/
theorem not_hasTwinWidthLe_of_bbFalse {n d : Nat} (G : SimpleGraphSpec n)
    (hbb : bbHasTwinWidthLe G d = false) : ¬ HasTwinWidthLe G d := by
  rintro ⟨seq, hseq⟩; have hlen := qC seq.steps (fun _ => true) true seq.valid; rw [qr] at hlen
  have hbs := bbSearch_sound G seq.steps (initTrigraph n) 0 (qn G) seq.valid hseq (jG d)
  dsimp only [bbHasTwinWidthLe] at hbb
  rw [qD G seq.steps.length (if n = 0 then 0 else n - 1) (initTrigraph n) hlen hbs] at hbb; contradiction

/-! ## Section 2: Exact Small-Graph Witnesses -/
/-- Complete graph `K_5` on `5` vertices (`tww = 0`). -/
def graphK5 : SimpleGraphSpec 5 := ⟨fun u v => u != v, fun u v => by fin_cases u <;> fin_cases v <;> decide, by simp⟩
/-- Explicit optimal contraction sequence for `K_5` (width `0`). -/
def traceK5 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
/-- Exact twin-width `0` certificate for `K_5`. -/
theorem k5_exact_tww : HasExactTwinWidth graphK5 0 := exactTwinWidth_of_firstMerge graphK5 traceK5 (by decide) (by
    decide) (by decide)
/-- Disjoint union of two edges `2 K_2` on `4` vertices (`tww = 0`). -/
def graph2K2 : SimpleGraphSpec 4 := ⟨fun u v => (u.val ^^^ 1) == v.val, fun u v => by
  fin_cases u <;> fin_cases v <;> decide, fun u => by fin_cases u <;> decide⟩
/-- Explicit optimal contraction sequence for `2 K_2` (width `0`). -/
def trace2K2 : List (Fin 4 × Fin 4) := [(0, 1), (2, 3), (0, 2)]
/-- Exact twin-width `0` certificate for `2 K_2`. -/
theorem twoK2_exact_tww : HasExactTwinWidth graph2K2 0 := exactTwinWidth_of_firstMerge graph2K2 trace2K2 (by decide) (by
    decide) (by decide)
/-- Complete bipartite graph `K_{3,3}` on `6` vertices (`tww = 0`). -/
def graphK33 : SimpleGraphSpec 6 := ⟨fun u v => (u.val < 3) != (v.val < 3), fun u v => by
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3 <;> simp [hu, hv], by simp⟩
/-- Explicit optimal contraction sequence for `K_{3,3}` (width `0`). -/
def traceK33 : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (3, 4), (3, 5), (0, 3)]
/-- Exact twin-width `0` certificate for `K_{3,3}`. -/
theorem k33_exact_tww : HasExactTwinWidth graphK33 0 := exactTwinWidth_of_firstMerge graphK33 traceK33 (by decide) (by
    decide) (by decide)
/-- Four-vertex path graph `P_4` (`0-1-2-3`, `tww = 1`). -/
def graphP4 : SimpleGraphSpec 4 := ⟨fun u v => u.val + 1 == v.val || v.val + 1 == u.val, fun _ _ => Bool.or_comm _ _, by
    simp⟩
/-- Explicit optimal contraction sequence for `P_4` (width `1`). -/
def traceP4 : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3)]
/-- Exact twin-width `1` certificate for `P_4`, also confirmed by branch-and-bound refutation. -/
theorem p4_exact_tww : HasExactTwinWidth graphP4 1 := by
  have _ : ¬ HasTwinWidthLe graphP4 0 := not_hasTwinWidthLe_of_bbFalse graphP4 (by decide)
  exact exactTwinWidth_of_firstMerge graphP4 traceP4 (by decide) (by decide) (by decide)
/-- Five-vertex path graph `P_5` (`0-1-2-3-4`, `tww = 1`). -/
def graphP5 : SimpleGraphSpec 5 := ⟨fun u v => u.val + 1 == v.val || v.val + 1 == u.val, fun _ _ => Bool.or_comm _ _, by
    simp⟩
/-- Explicit optimal contraction sequence for `P_5` (width `1`). -/
def traceP5 : List (Fin 5 × Fin 5) := [(0, 1), (0, 2), (0, 3), (0, 4)]
/-- Exact twin-width `1` certificate for `P_5`, also confirmed by branch-and-bound refutation. -/
theorem p5_exact_tww : HasExactTwinWidth graphP5 1 := by
  have _ : ¬ HasTwinWidthLe graphP5 0 := not_hasTwinWidthLe_of_bbFalse graphP5 (by decide)
  exact exactTwinWidth_of_firstMerge graphP5 traceP5 (by decide) (by decide) (by decide)
/-- Five-vertex cycle graph `C_5` (`tww = 2`). -/
def graphC5 : kSG 5 :=
  ⟨fun u v => (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val,
   fun _ _ => by rw [Bool.or_comm], fun u => by fin_cases u <;> decide⟩
/-- Explicit optimal contraction sequence for `C_5` (width `2`). -/
def traceC5 : List (Fin 5 × Fin 5) := [(0, 1), (2, 3), (0, 2), (0, 4)]
/-- Exact twin-width `2` certificate for `C_5`, also verified by branch-and-bound at width `1`. -/
theorem c5_exact_tww : HasExactTwinWidth graphC5 2 := by
  have _ : ¬ HasTwinWidthLe graphC5 1 := not_hasTwinWidthLe_of_bbFalse graphC5 (by decide)
  exact exactTwinWidth_of_firstMerge graphC5 traceC5 (by decide) (by decide) (by decide)
/-- Nine-vertex Paley graph `Paley(9)` (`F_3^2` quadratic residues, `4`-regular, `tww = 4`). -/
def graphPaley9 : kSG 9 :=
  ⟨fun u v => u != v && (((u.val / 3 + 3 - v.val / 3) % 3 == 0) || ((u.val % 3 + 3 - v.val % 3) % 3 == 0)),
   fun u v => by fin_cases u <;> fin_cases v <;> decide, fun u => by fin_cases u <;> decide⟩
/-- Explicit optimal contraction sequence for `Paley(9)` (width `4`). -/
def tracePaley9 : List (Fin 9 × Fin 9) := [(0, 1), (3, 4), (2, 5), (6, 7), (0, 3), (2, 6), (0, 2), (0, 8)]
/-- Exact twin-width `4` certificate for `Paley(9)` (strongly regular `srg(9,4,1,2)`). -/
theorem paley9_exact_tww : HasExactTwinWidth graphPaley9 4 :=
  exactTwinWidth_of_firstMerge graphPaley9 tracePaley9 (by decide) (by decide) (by decide)
/-- Ten-vertex Petersen graph encoded via disjoint `2`-subsets of `Fin 5` (`3`-regular, `tww = 4`). -/
def graphPetersen10 : SimpleGraphSpec 10 where
  adj u v :=
    let pair (x : Nat) : Nat × Nat :=
      if x < 4 then (0, x + 1) else if x < 7 then (1, x - 2) else if x < 9 then (2, x - 4) else (3, 4)
    let pu := pair u.val; let pv := pair v.val; pu.1 != pv.1 && pu.1 != pv.2 && pu.2 != pv.1 && pu.2 != pv.2
  symm u v :=  (by fin_cases u <;> fin_cases v <;> decide)
  irrefl u :=  (by fin_cases u <;> decide)
/-- Explicit optimal contraction sequence for the Petersen graph (width `4`). -/
def tracePetersen10 : List (Fin 10 × Fin 10) := [(0, 1), (5, 7), (3, 9), (6, 8), (0, 5), (0, 3), (4, 6), (0, 2), (0, 4)]
/-- Exact twin-width `4` certificate for the Petersen graph (`srg(10,3,0,1)`). -/
theorem petersen10_exact_tww : HasExactTwinWidth graphPetersen10 4 :=
  exactTwinWidth_of_firstMerge graphPetersen10 tracePetersen10 (by decide) (by decide) (by decide)

/-! ## Section 3: Matrix Divisions, `k`-Mixed Minors, and Marcus–Tardos -/
/-- Binomial coefficient `choose n k` defined recursively without external imports. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)
/-- Positivity of `chooseNat n k` whenever `k ≤ n`. -/
theorem chooseNat_pos : ∀ (n k : Nat), k ≤ n → 1 ≤ chooseNat n k := fun n => by
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 :=  (by omega); simp [chooseNat]
  | succ n ih =>
      intro k hk; cases k with
      | zero => simp [chooseNat] | succ k => have := ih k (by omega); simp only [chooseNat]; omega
private def qE : Nat → Nat → List (List Nat)
  | _, 0 => [[]] | 0, _ + 1 => [] | m + 1, k + 1 => (qE m k).map (fun s => s ++ [m]) ++ qE m (k + 1)
private theorem qF (m k : Nat) : (qE m k).length = chooseNat m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [qE, chooseNat]
  | succ m ih => cases k with | zero => simp [qE, chooseNat] | succ k => simp [qE, chooseNat, ih]
private def qG : List Nat → Nat → Prop
  | [], _ => True | [x], m => x < m | x :: y :: rest, m => x < y ∧ qG (y :: rest) m
private theorem qH {l : List Nat} {m1 m2 : Nat} (hm : m1 ≤ m2) : qG l m1 → qG l m2 := by
  induction l with | nil => intro _; trivial | cons _ xs ih =>
    cases xs with | nil => intro h; dsimp [qG] at h ⊢; omega | cons _ _ => intro h; exact ⟨h.1,
      ih h.2⟩
private theorem qI : ∀ (m k : Nat) (s : List Nat), s ∈ qE m k → s.length = k ∧ qG s m := fun m => by
  induction m with
  | zero => intro k s hs; cases k with
    | zero => simp [qE] at hs; subst hs; simp [qG] | succ k => simp [qE] at hs
  | succ m ih => intro k s hs; cases k with
    | zero => simp [qE] at hs; subst hs; simp [qG]
    | succ k =>
      simp only [qE, mem_append, mem_map] at hs; rcases hs with ⟨t, ht, rfl⟩ | hs
      · obtain ⟨hlen, hsort⟩ := ih k t ht; refine ⟨by simp [hlen], ?_⟩; clear ih hlen ht
        induction t with | nil => simp [qG] | cons _ as iha => cases as with
          | nil => dsimp [qG] at hsort ⊢; exact ⟨hsort, by omega⟩
          | cons _ _ => dsimp [qG] at hsort ⊢; exact ⟨hsort.1, iha hsort.2⟩
      · obtain ⟨hlen, hsort⟩ := ih (k + 1) s hs; exact ⟨hlen, qH (Nat.le_succ m) hsort⟩
private theorem qJ {s : List Nat} {m : Nat} (hs : qG s m) :
    (∀ i j : Nat, (hi : i < s.length) → (hj : j < s.length) → i < j → s[i] < s[j]) ∧
      ∀ i : Nat, (hi : i < s.length) → s[i] < m := by
  induction s with
  | nil => exact ⟨fun _ _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | cons x xs ih => cases xs with
    | nil => exact ⟨fun i j hi hj _ => by simp at hi hj; omega,
        fun i hi => by simp only [length_singleton, Nat.lt_one_iff] at hi; subst hi; exact hs⟩
    | cons y ys =>
        obtain ⟨ih_ord, ih_bd⟩ := ih hs.2; refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
        · cases i with
          | zero => cases j with | zero => omega | succ j' => cases j' with
            | zero => exact hs.1
            | succ j'' => exact Nat.lt_trans hs.1 (ih_ord 0 (j'' + 1) (by simp) (by simpa using hj) (by omega))
          | succ i' => cases j with
            | zero => omega | succ j' => exact ih_ord i' j' (by simpa using hi) (by simpa using hj) (by omega)
        · cases i with
        | zero => exact Nat.lt_trans hs.1 (ih_bd 0 (by simp)) | succ i' => exact ih_bd i' (by simpa using hi)
private theorem qK (m k : Nat) (p : Nat → Bool)
    (hcnt : k ≤ (List.range m).countP p) : ∃ s ∈ qE m k, ∀ x ∈ s, p x = true := by
  induction m generalizing k with
  | zero => simp only [range_zero, countP_nil] at hcnt; obtain rfl : k = 0 := by omega
            exact ⟨[], by simp [qE], fun _ h => by simp at h⟩
  | succ m ih => cases k with
    | zero => exact ⟨[], by simp [qE], fun _ h => by simp at h⟩
    | succ k =>
        rw [range_succ, List.countP_append, countP_cons, countP_nil] at hcnt; by_cases hpm : p m = true
        · simp only [hpm, ↓reduceIte] at hcnt; obtain ⟨t, ht, htp⟩ := ih k (by omega)
          refine ⟨t ++ [m], mem_append_left _ (mem_map.mpr ⟨t, ht, rfl⟩), fun x hx => ?_⟩
          simp only [mem_append, mem_cons, List.not_mem_nil, or_false] at hx; exact hx.elim (htp x) (fun h => h ▸ hpm)
        · simp only [jS.mpr hpm, false_eq_true, ↓reduceIte] at hcnt
          obtain ⟨s, hs, hsp⟩ := ih (k + 1) (by omega); exact ⟨s, mem_append_right _ hs, hsp⟩
private theorem qL {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [map_cons, sum_cons, length_cons, Nat.succ_mul]
      have h1 := h x (by simp); have h2 := ih (fun y hy => h y (by simp [hy])); omega
/-- Sum of `countP` over a list mapped to elements of `ys` yields a Pigeonhole witness hit at least
`k` times whenever `xs.length > (k - 1) * ys.length`. -/
private theorem qM {α β : Type} [BEq β] [LawfulBEq β] (k : Nat) (xs : List α) (ys : List β) (f : α → β)
    (hf : ∀ x ∈ xs, f x ∈ ys) (hlen : (k - 1) * ys.length < xs.length) :
    ∃ y ∈ ys, k ≤ xs.countP (fun x => f x == y) := by
  by_cases hk0 : k = 0
  · subst hk0; cases xs with | nil => simp at hlen | cons x0 _ => exact ⟨f x0, hf x0 (by simp), jG _⟩
  have hsum_step : ∀ (l : List β) (a : α) (as : List α), f a ∈ l →
      (l.map (fun y => as.countP (fun x => f x == y))).sum + 1 ≤
        (l.map (fun y => (a :: as).countP (fun x => f x == y))).sum := by
    have hge : ∀ (l : List β) (a : α) (as : List α), (l.map (fun y => as.countP (fun x => f x == y))).sum ≤
        (l.map (fun y => (a :: as).countP (fun x => f x == y))).sum := fun l a as => by
      induction l with | nil => simp | cons z _ ihz =>
        simp only [map_cons, sum_cons]; rw [countP_cons (a := a) (l := as)]
        by_cases hfz : f a = z <;> simp [hfz]; exact jI (Nat.le_succ _) ihz; exact ihz
    intro l a as hl; induction l with | nil => simp at hl | cons b bs ihb =>
      simp only [mem_cons] at hl; simp only [map_cons, sum_cons]; rw [countP_cons (a := a) (l := as)]
      by_cases hfab : f a = b; { simp [hfab]; have := hge bs a as; omega }
      { simp [hfab]; have := ihb (hl.elim (fun h => absurd h hfab) id); omega }
  have hsum : xs.length ≤ (ys.map (fun y => xs.countP (fun x => f x == y))).sum := by
    clear hlen; induction xs with | nil => simp | cons a as ih =>
      have := ih (fun x hx => hf x (by simp [hx]))
      have := hsum_step ys a as (hf a (by simp)); simp only [length_cons]; omega
  by_contra hno
  have hle_all : ∀ y ∈ ys, xs.countP (fun x => f x == y) ≤ k - 1 := fun y hy => by
    by_contra hgt; exact hno ⟨y, hy, by omega⟩
  have hsum_ub := qL ys (fun y => xs.countP (fun x => f x == y)) (k - 1) hle_all; rw [Nat.mul_comm] at hsum_ub; omega
/-- Number of `true` entries in row `i` across columns `0 .. c - 1` of Boolean matrix `M`. -/
def countRowOnes (M : Nat → Nat → Bool) (i c : Nat) : Nat := (List.range c).countP (fun j => M i j)
/-- Number of `true` entries in the `r × c` prefix of Boolean matrix `M`. -/
def countOnes (M : Nat → Nat → Bool) (r c : Nat) : Nat := ((List.range r).map (fun i => countRowOnes M i c)).sum
private theorem qN (M : Nat → Nat → Bool) (i c1 c2 : Nat) :
    countRowOnes M i (c1 + c2) = countRowOnes M i c1 + countRowOnes (fun r c => M r (c1 + c)) i c2 := by
  dsimp only [countRowOnes]; induction c2 with
  | zero => simp | succ c2 ih =>
      rw [← Nat.add_assoc, range_succ, range_succ, List.countP_append, List.countP_append,
        countP_cons, countP_nil, countP_cons, countP_nil]; omega
private theorem qO (M : Nat → Nat → Bool) (r1 r2 c : Nat) :
    countOnes M (r1 + r2) c = countOnes M r1 c + countOnes (fun r k => M (r1 + r) k) r2 c := by
  dsimp only [countOnes]; induction r2 with
  | zero => simp | succ r2 ih =>
      rw [← Nat.add_assoc, range_succ, range_succ, List.map_append, List.map_append, List.sum_append,
        List.sum_append, List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton, ih,
        Nat.add_assoc]; rfl
private theorem qP (M : Nat → Nat → Bool) (r c1 c2 : Nat) :
    countOnes M r (c1 + c2) = countOnes M r c1 + countOnes (fun k c => M k (c1 + c)) r c2 := by
  dsimp only [countOnes]; induction r with
  | zero => simp | succ r ih =>
      rw [range_succ]; simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [ih, qN M r c1 c2]; omega
private theorem qQ (M : Nat → Nat → Bool) (r c : Nat) : countOnes M r c ≤ r * c := by
  dsimp only [countOnes]; induction r with
  | zero => simp | succ r ih =>
      rw [range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.succ_mul]
      have hr : countRowOnes M r c ≤ c := jA List.countP_le_length (by rw [length_range]); omega
/-- Strictly increasing indexing condition on `Fin k → Nat`. -/
def StrictMonoNat {k : Nat} (f : Fin k → Nat) : Prop := ∀ i j : Fin k, i < j → f i < f j
/-- `M` restricted to `r × c` contains the `k × k` permutation pattern `p : Fin k → Fin k`. -/
def HasPermPattern (M : Nat → Nat → Bool) (r c k : Nat) (p : Fin k → Fin k) : Prop :=
  ∃ (rows cols : Fin k → Nat),
    StrictMonoNat rows ∧ StrictMonoNat cols ∧
      (∀ i, rows i < r) ∧ (∀ i, cols i < c) ∧ (∀ i, M (rows i) (cols (p i)) = true)
/-- Marcus–Tardos extremal constant `2 * k^4 * chooseNat (k^2) k`. -/
def mtConst (k : Nat) : Nat := 2 * k ^ 4 * chooseNat (k ^ 2) k
private theorem qR (M : Nat → Nat → Bool) (m r' c' : Nat) :
    ((List.range r').map (fun bi => ((List.range c').map (fun bj =>
        countOnes (fun di dj => M (bi * m + di) (bj * m + dj)) m m)).sum)).sum = countOnes M (r' * m) (c' * m) := by
  induction r' with
  | zero => simp [countOnes]
  | succ r' ih =>
      rw [range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih, Nat.succ_mul, qO]; congr 1; clear ih
      induction c' with
      | zero =>
          dsimp only [countOnes]
          have h0 : ∀ l : List Nat, (l.map (fun i => countRowOnes (fun r k => M (r' * m + r) k) i 0)).sum = 0 :=
            fun l => by induction l with | nil => rfl | cons _ _ => simp [countRowOnes]
          simp [h0]
      | succ c' ihc =>
          rw [range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            ihc, Nat.succ_mul, qP]
private theorem qS {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [map_cons, sum_cons]; have := h x mem_cons_self
    have := ih (fun y hy => h y (mem_cons_of_mem _ hy)); omega
private theorem qT {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with | nil => rfl | cons a _ ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
private theorem qU {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp only [map_cons, sum_cons, ih]; omega
private theorem qV {α : Type} (l : List α) (p : α → Bool) (v : Nat) :
    (l.map (fun x => if p x then v else 0)).sum = l.countP p * v := by
  induction l with | nil => simp | cons a _ ih =>
    simp only [map_cons, sum_cons, countP_cons]; by_cases h : p a = true
    { simp only [h, ↓reduceIte, ih, Nat.succ_mul]; omega }
    { simp only [jS.mpr h, false_eq_true, ↓reduceIte, ih, Nat.add_zero, Nat.zero_add] }
private theorem qW {α β : Type} (l1 : List α) (l2 : List β) (p : α → β → Bool) :
    (l1.map (fun a => l2.countP (fun b => p a b))).sum = (l2.map (fun b => l1.countP (fun a => p a b))).sum := by
  induction l1 with
  | nil =>
      simp only [List.map_nil, List.sum_nil, countP_nil]
      exact (qT (fun _ hx => by obtain ⟨_, _, rfl⟩ := mem_map.mp hx; rfl)).symm
  | cons a as ih =>
      simp only [map_cons, sum_cons, ih]; clear ih; induction l2 with
      | nil => simp
      | cons b bs ihb =>
          simp only [map_cons, sum_cons]; rw [countP_cons (a := b) (l := bs), countP_cons (a := a) (l := as)]
          by_cases h : p a b = true <;> [simp only [h, ↓reduceIte];
            simp only [jS.mpr h, false_eq_true, ↓reduceIte]] <;> omega
private theorem qX (A : Nat → Nat → Bool) (m : Nat) :
    countOnes A m m ≤ (List.range m).countP (fun i => (List.range m).any (fun j => A i j)) *
        (List.range m).countP (fun j => (List.range m).any (fun i => A i j)) := by
  dsimp only [countOnes]
  have hrow : ∀ i ∈ List.range m, countRowOnes A i m ≤ if (List.range m).any (fun j => A i j) then
        (List.range m).countP (fun j => (List.range m).any (fun i' => A i' j)) else 0 := fun i hi => by
    by_cases hny : (List.range m).any (fun j => A i j) = true
    · simp only [hny, ↓reduceIte]; dsimp only [countRowOnes]; rw [jN, jN]
      refine List.Nodup.length_le_of_subset ((nodup_range).filter _) fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, any_eq_true.mpr ⟨i, hi, hj.2⟩⟩
    · have hnyf : (List.range m).any (fun j => A i j) = false := jS.mpr hny
      simp only [hnyf, false_eq_true, ↓reduceIte]; have h0 : countRowOnes A i m = 0 := by
        dsimp only [countRowOnes]; rw [List.countP_eq_zero]
        intro j hj heq; have := any_eq_true.mpr ⟨j, hj, heq⟩; rw [hnyf] at this; contradiction
      omega
  refine jA (qS hrow) ?_; rw [qV (List.range m) (fun i => (List.range m).any (fun j => A i j))]
private theorem qY {l : List Nat} (hp : l.Pairwise (· < ·)) :
    ∀ a b : Nat, (ha : a < l.length) → (hb : b < l.length) → a < b → l[a] < l[b] := by
  induction l with
  | nil => intro a _ ha; simp at ha
  | cons _ xs ih =>
      intro a b ha hb hab; rw [pairwise_cons] at hp; cases a with
      | zero => cases b with
        | zero => omega | succ b' => exact hp.1 _ (getElem_mem (by simp at hb; omega))
      | succ a' => cases b with
        | zero => omega | succ b' => exact ih hp.2 a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
private theorem qZ {m a b da db : Nat} (hab : a < b) (hda : da < m) : a * m + da < b * m + db := by
  have hm := jC m hab; rw [Nat.succ_mul] at hm; omega
private theorem ra {m a d q : Nat} (ha : a < q / m) (hd : d < m) : a * m + d < q := by
  have hm := jC m ha; rw [Nat.succ_mul] at hm
  have hdiv : (q / m) * m ≤ q := (by rw [Nat.mul_comm]; exact Nat.mul_div_le q m); omega
/-- Core Marcus–Tardos bound proved by strong induction on `r + c` for any `k × k` permutation `p`. -/
private def rb (k m : Nat) (M0 : Nat → Nat → Bool) (bi bj : Nat) : Bool :=
  k ≤ (List.range m).countP (fun di => (List.range m).any (fun dj => M0 (bi * m + di) (bj * m + dj)))
private theorem rc (k m : Nat) (hk : 2 ≤ k) (hm : m = k ^ 2) (M0 : Nat → Nat → Bool)
    (r0 c0 : Nat) (q qInv : Fin k → Fin k) (hq2 : ∀ x, qInv (q x) = x) (hno : ¬ HasPermPattern M0 r0 c0 k q)
    (bi : Nat) (hbi : bi < r0 / m) :
    (List.range (c0 / m)).countP (fun bj => rb k m M0 bi bj) ≤ (k - 1) * chooseNat m k := by
  by_contra hgt; let tallBs := (List.range (c0 / m)).filter (fun bj => rb k m M0 bi bj)
  have hlen_gt : (k - 1) * (qE m k).length < tallBs.length := (by rw [qF, ← jN]; omega)
  have hsub_ex : ∀ bj ∈ tallBs, ∃ s ∈ qE m k, ∀ di ∈ s, (List.range m).any (fun dj => M0 (bi * m + di) (bj * m + dj)) =
    true :=
    fun bj hbj => qK m k _ (by simpa [rb] using (mem_filter.mp hbj).2)
  let pick (bj : Nat) : List Nat := if h : bj ∈ tallBs then (hsub_ex bj h).choose else []
  have hp_mem : ∀ bj ∈ tallBs, pick bj ∈ qE m k := fun bj hbj => by
    dsimp only [pick]; simp only [hbj, ↓reduceDIte]; exact (hsub_ex bj hbj).choose_spec.1
  obtain ⟨S, hS_mem, hS_cnt⟩ := qM k tallBs (qE m k) pick hp_mem hlen_gt
  let hits := tallBs.filter (fun bj => pick bj == S)
  have hhits_len : k ≤ hits.length := (by dsimp only [hits]; rwa [← jN])
  have hhits_pw : hits.Pairwise (· < ·) := (pairwise_lt_range.filter _).filter _
  obtain ⟨hS_len, hS_sort⟩ := qI m k S hS_mem; obtain ⟨hS_inc, hS_bd⟩ := qJ hS_sort
  have hdj_ex : ∀ idx : Fin k, ∃ dj : Nat, dj < m ∧ M0 (bi * m + S[idx.val]'(by omega))
      (hits[(q idx).val]'(jB (q idx).isLt hhits_len) * m + dj) = true := fun idx => by
    let bj := hits[(q idx).val]'(jB (q idx).isLt hhits_len)
    have hbj_m : bj ∈ hits := getElem_mem _; have hbj_f : bj ∈ tallBs := (mem_filter.mp hbj_m).1
    have hdi_in : S[idx.val]'(by omega) ∈ pick bj := (jU.mp (mem_filter.mp hbj_m).2).symm ▸ getElem_mem _
    have hspec := (hsub_ex bj hbj_f).choose_spec.2
    rw [← show pick bj = (hsub_ex bj hbj_f).choose by dsimp only [pick]; simp [hbj_f]] at hspec
    obtain ⟨dj, hdj_m, hMeq⟩ := any_eq_true.mp (hspec _ hdi_in); exact ⟨dj, mem_range.mp hdj_m, hMeq⟩
  let djFn : Fin k → Nat := fun idx => (hdj_ex idx).choose
  have hdj_lt : ∀ idx, djFn idx < m := fun idx => (hdj_ex idx).choose_spec.1
  have hm0 : 0 < m := (by subst hm; exact Nat.pow_pos (by omega))
  refine hno ⟨fun idx => bi * m + S[idx.val]'(by omega), fun j => hits[j.val]'(jB j.isLt hhits_len) * m + djFn (qInv j),
    fun a b hab => by dsimp only; have := hS_inc a.val b.val (by omega) (by omega) hab; omega,
    fun a b hab => qZ (qY hhits_pw a.val b.val (jB a.isLt hhits_len) (jB b.isLt hhits_len) hab) (hdj_lt (qInv a)),
    fun a => ra hbi (hS_bd a.val (by omega)),
    fun j => ra (mem_range.mp (mem_filter.mp (mem_filter.mp (getElem_mem _) |>.1)).1) (hdj_lt (qInv j)),
    fun idx => by dsimp only; rw [hq2 idx]; exact (hdj_ex idx).choose_spec.2⟩
private theorem rd (k m r' c' : Nat) (_hk : 2 ≤ k) (_hm : m = k ^ 2) (M B : Nat → Nat → Bool)
    (hB_def : ∀ bi bj, B bi bj = decide (0 < countOnes (fun di dj => M (bi * m + di) (bj * m + dj)) m m))
    (htall_row : ∀ bi < r', (List.range c').countP (fun bj => rb k m M bi bj) ≤ (k - 1) * chooseNat m k)
    (hwide_col : ∀ bj < c', (List.range r').countP (fun bi => rb k m (fun x y => M y x) bj bi) ≤ (k - 1) * chooseNat m
      k) :
    countOnes M (r' * m) (c' * m) ≤ r' * ((k - 1) * chooseNat m k) * (m * m) +
      c' * ((k - 1) * chooseNat m k) * (m * m) + countOnes B r' c' * ((k - 1) * (k - 1)) := by
  let blkA (bi bj di dj : Nat) := M (bi * m + di) (bj * m + dj)
  let isWide (bi bj : Nat) := rb k m (fun x y => M y x) bj bi
  have hblk_le : ∀ bi bj : Nat, countOnes (blkA bi bj) m m ≤ (if rb k m M bi bj then m * m else 0) +
      (if isWide bi bj then m * m else 0) + (if B bi bj then (k - 1) * (k - 1) else 0) := fun bi bj => by
    by_cases hT : rb k m M bi bj = true; { have := qQ (blkA bi bj) m m; simp only [hT, ↓reduceIte]; omega }
    by_cases hW : isWide bi bj = true; { have := qQ (blkA bi bj) m m; simp only [hW, ↓reduceIte]; omega }
    have hTf := jS.mpr hT; have hWf := jS.mpr hW
    have hr_lt : (List.range m).countP (fun di => (List.range m).any (fun dj => blkA bi bj di dj)) ≤ k - 1 := by
      have : ¬ k ≤ (List.range m).countP (fun di => (List.range m).any (fun dj => blkA bi bj di dj)) := by
        simpa [rb] using hT
      omega
    have hc_lt : (List.range m).countP (fun dj => (List.range m).any (fun di => blkA bi bj di dj)) ≤ k - 1 := by
      have : ¬ k ≤ (List.range m).countP (fun dj => (List.range m).any (fun di => blkA bi bj di dj)) := by
        simpa [isWide, rb, blkA] using hW
      omega
    have hbd := qX (blkA bi bj) m; by_cases hB : B bi bj = true
    · simp only [hTf, hWf, hB, false_eq_true, ↓reduceIte]; have := Nat.mul_le_mul hr_lt hc_lt; omega
    · have hB0 : countOnes (blkA bi bj) m m = 0 := by
        by_contra hne; exact absurd (by rw [hB_def]; exact decide_eq_true (Nat.pos_of_ne_zero hne)) hB
      simp only [hTf, hWf, jS.mpr hB, false_eq_true, ↓reduceIte]; omega
  rw [← qR M m r' c']
  have hsum1 := qS (l := List.range r') fun bi _ => qS (fun bj _ => hblk_le bi bj) (l := List.range c')
  let fT (bi : Nat) := (List.range c').countP (fun bj => rb k m M bi bj)
  let fW (bi : Nat) := (List.range c').countP (fun bj => isWide bi bj)
  have hrow_split : ∀ bi, ((List.range c').map (fun bj => (if rb k m M bi bj then m * m else 0) + (if isWide bi bj then
    m * m else 0) + (if B bi bj then (k - 1) * (k - 1) else 0))).sum =
      fT bi * (m * m) + fW bi * (m * m) + countRowOnes B bi c' * ((k - 1) * (k - 1)) := fun bi => by
        rw [qU, qU, qV, qV, qV]; rfl
  have hf1 : ∀ l : List Nat, (l.map (fun bi => fT bi * (m * m) + fW bi * (m * m) + countRowOnes B bi c' * ((k - 1) * (k
    - 1)))).sum =
      (l.map fT).sum * (m * m) + (l.map fW).sum * (m * m) + (l.map (fun bi => countRowOnes B bi c')).sum * ((k - 1) * (k
        - 1)) := fun l => by
    induction l with | nil => simp | cons _ _ iha => simp only [map_cons, sum_cons, iha, Nat.add_mul]; omega
  have htall_ub := jC (m * m) (by simpa [length_range] using qL (List.range r') fT ((k - 1) * chooseNat m k) fun bi h =>
                                    htall_row bi (mem_range.mp h))
  have hwide_ub := jC (m * m) (by simpa [length_range] using qL (List.range c') (fun bj => (List.range r').countP (fun
                                    bi => isWide bi bj)) ((k - 1) * chooseNat m k) fun bj h => hwide_col bj
                                            (mem_range.mp h))
  refine jA hsum1 ?_
  rw [List.map_congr_left (fun bi _ => hrow_split bi), hf1 (List.range r'), qW (List.range r') (List.range c') isWide]
  exact jI (jI htall_ub hwide_ub) (jF _)
private theorem re (k : Nat) (hk : 2 ≤ k) :
    ∀ (s : Nat) (M : Nat → Nat → Bool) (r c : Nat) (p pInv : Fin k → Fin k), r + c ≤ s →
      (∀ x, p (pInv x) = x) → (∀ x, pInv (p x) = x) → ¬ HasPermPattern M r c k p → countOnes M r c ≤ mtConst k * (r +
        c) := by
  intro s; induction s using Nat.strongRecOn with | ind s ih =>
    intro M r c p pInv hsum h1 h2 hno; let m := k ^ 2; have hmpos : 0 < m := Nat.pow_pos (by omega)
    have hC0 : 1 ≤ chooseNat m k := chooseNat_pos m k (by dsimp [m]; rw [Nat.pow_two]; exact Nat.le_mul_self k)
    have hmt_ge_m : m ≤ mtConst k := by
      dsimp only [mtConst, m] at hC0 ⊢; have : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ 2) (jF (k ^ 4))) hC0; omega
    by_cases hsmall : r < m ∨ c < m
    · have hle := qQ M r c; rcases hsmall with hr | hc
      · exact jA hle (jA (jA (jC c (jE hr)) (jD m (Nat.le_add_left c r))) (jC _ hmt_ge_m))
      · exact jA hle (jA (jA (jD r (jE hc)) (jA (Nat.le_of_eq (Nat.mul_comm r m)) (jD m (Nat.le_add_right r c)))) (jC _
          hmt_ge_m))
    · let r' := r / m; let c' := c / m
      have hr_div : r = r' * m + r % m := (Nat.div_add_mod r m).symm.trans (by rw [Nat.mul_comm])
      have hc_div : c = c' * m + c % m := (Nat.div_add_mod c m).symm.trans (by rw [Nat.mul_comm])
      have hr_m_le : r' * m ≤ r := (by omega); have hc_m_le : c' * m ≤ c := (by omega)
      have hsplit1 : countOnes M r c = countOnes M (r' * m) (c' * m) + countOnes (fun i j => M i (c' * m + j)) (r' * m)
        (c % m) + countOnes (fun i j => M (r' * m + i) j) (r % m) c := by
        conv_lhs => rw [hr_div, qO]; arg 1; rw [hc_div, qP]
      have hrem_ub : countOnes (fun i j => M i (c' * m + j)) (r' * m) (c % m) + countOnes (fun i j => M (r' * m + i) j)
                                             (r % m) c ≤ (m - 1) * (r + c) := by
        have hb1 := qQ (fun i j => M i (c' * m + j)) (r' * m) (c % m)
        have hb2 := qQ (fun i j => M (r' * m + i) j) (r % m) c
        have h1' := Nat.mul_le_mul hr_m_le (Nat.le_sub_one_of_lt (Nat.mod_lt c hmpos))
        have h2' := jC c (Nat.le_sub_one_of_lt (Nat.mod_lt r hmpos))
        have := Nat.mul_comm r (m - 1); have := Nat.mul_add (m - 1) r c; omega
      let B (bi bj : Nat) : Bool := 0 < countOnes (fun di dj => M (bi * m + di) (bj * m + dj)) m m
      have hB_no : ¬ HasPermPattern B r' c' k p := fun ⟨rowsB, colsB, hrs, hcs, hrB, hcB, hMB⟩ => by
        have hpick : ∀ i : Fin k, ∃ di dj : Nat, di < m ∧ dj < m ∧ M (rowsB i * m + di) (colsB (p i) * m + dj) = true :=
          fun i => by
          have hiB : 0 < countOnes (fun di dj => M (rowsB i * m + di) (colsB (p i) * m + dj)) m m := by
            simpa [B] using hMB i
          by_contra hnone
          have hzero : countOnes (fun di dj => M (rowsB i * m + di) (colsB (p i) * m + dj)) m m = 0 := by
            refine qT fun x hx => ?_; obtain ⟨di, hdi, rfl⟩ := mem_map.mp hx
            exact List.countP_eq_zero.mpr fun dj hdj ht => hnone ⟨di, dj, mem_range.mp hdi, mem_range.mp hdj, ht⟩
          omega
        let diFn i := (hpick i).choose; let djFn i := (hpick i).choose_spec.choose
        have hdi : ∀ i, diFn i < m := fun i => (hpick i).choose_spec.choose_spec.1
        have hdj : ∀ i, djFn i < m := fun i => (hpick i).choose_spec.choose_spec.2.1
        exact hno ⟨fun i => rowsB i * m + diFn i, fun j => colsB j * m + djFn (pInv j), fun i j hij => qZ (hrs i j hij)
                              (hdi i),
          fun i j hij => qZ (hcs i j hij) (hdj (pInv i)), fun i => ra (hrB i) (hdi i), fun j => ra (hcB j) (hdj (pInv
                           j)),
          fun i => by dsimp only; rw [h2 i]; exact (hpick i).choose_spec.choose_spec.2.2⟩
      have hm4 : 4 ≤ m := (by dsimp [m]; exact jA (by omega) (Nat.pow_le_pow_left hk 2))
      have hrc_lt : r' + c' < s := by
        have := Nat.div_lt_self (by omega : 0 < r) (by omega : 1 < m)
        have := Nat.div_lt_self (by omega : 0 < c) (by omega : 1 < m); omega
      have hB_count := ih (r' + c') hrc_lt B r' c' p pInv (jF _) h1 h2 hB_no
      have hwide_col : ∀ bj < c', (List.range r').countP (fun bi => rb k m (fun x y => M y x) bj bi) ≤ (k - 1) *
        chooseNat m k := fun bj hbj => by
        simpa [rb] using rc k m hk rfl (fun x y => M y x) c r pInv p h1 (fun ⟨rs, cs, hrs, hcs, hrB, hcB, hMB⟩ => hno
          ⟨cs, rs, hcs, hrs, hcB, hrB, fun i => by have := hMB (p i); rwa [h2 i] at this⟩) bj hbj
      have hgrid_ub := rd k m r' c' hk rfl M B (fun _ _ => rfl) (rc k m hk rfl M r c p pInv h2 hno) hwide_col
      have hS : (r' + c') * m ≤ r + c := (by rw [Nat.add_mul]; exact jI hr_m_le hc_m_le)
      have hk4 : k ^ 4 = k ^ 2 * k ^ 2 := (by rw [← Nat.pow_add])
      have hB_term : countOnes B r' c' * ((k - 1) * (k - 1)) ≤ 2 * (k - 1) ^ 2 * k ^ 2 * chooseNat m k * (r + c) :=
        jA (jC _ hB_count) (jA (by dsimp only [mtConst, m]; rw [(Nat.pow_two _).symm, hk4]; exact Nat.le_of_eq (by
                                     ac_rfl)) (jD _ hS))
      have hTW_term : r' * ((k - 1) * chooseNat m k) * (m * m) + c' * ((k - 1) * chooseNat m k) * (m * m) ≤ (k - 1) * k
        ^ 2 * chooseNat m k * (r + c) := by
        have heq1 : r' * ((k - 1) * chooseNat m k) * (m * m) + c' * ((k - 1) * chooseNat m k) * (m * m) = (k - 1) * k ^
          2 * chooseNat m k * ((r' + c') * m) := by
          simp only [Nat.mul_assoc]; rw [← Nat.add_mul, show m = k ^ 2 from rfl]; ac_rfl
        rw [heq1]; exact jD _ hS
      have hrem_term : (m - 1) * (r + c) ≤ k ^ 2 * chooseNat m k * (r + c) := jC _ (jA (Nat.sub_le m 1)
        (Nat.le_mul_of_pos_right m (by omega)))
      have hcoeff : 2 * (k - 1) ^ 2 + (k - 1) + 1 ≤ 2 * k ^ 2 := by
        set x := k - 1; have hk1 : k = x + 1 := (Nat.sub_add_cancel (by omega)).symm
        rw [Nat.pow_two, hk1, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have htotal_coeff : 2 * (k - 1) ^ 2 * k ^ 2 * chooseNat m k + (k - 1) * k ^ 2 * chooseNat m k + k ^ 2 * chooseNat
        m k ≤ mtConst k := by
        dsimp only [mtConst, m]; rw [hk4]
        simpa [Nat.add_mul, Nat.mul_assoc] using jC (k ^ 2 * chooseNat (k ^ 2) k) hcoeff
      have hprod := jC (r + c) htotal_coeff; rw [Nat.add_mul, Nat.add_mul] at hprod; omega
/-- **Marcus–Tardos Permutation-Matrix Avoidance Theorem (`2004`):** any `r × c` Boolean matrix
avoiding a `k × k` permutation matrix (`k ≥ 2`) contains at most `2 * k^4 * choose(k^2, k) * (r + c)`
`true` entries. -/
theorem marcus_tardos_perm_avoidance (k : Nat) (hk : 2 ≤ k)
    (M : Nat → Nat → Bool) (r c : Nat) (p pInv : Fin k → Fin k) (h1 : ∀ x, p (pInv x) = x) (h2 : ∀ x, pInv (p x) = x)
    (hno : ¬ HasPermPattern M r c k p) : countOnes M r c ≤ mtConst k * (r + c) :=
  re k hk (r + c) M r c p pInv (jF _) h1 h2 hno
/-- Predicate stating that subrectangle `[r0, r1) × [c0, c1)` of matrix `M` is mixed (neither all
rows constant across `[c0, c1)` nor all columns constant across `[r0, r1)`). -/
def IsMixedRect (M : Nat → Nat → Bool) (r0 r1 c0 c1 : Nat) : Prop :=
  (∃ r c₁ c₂, r0 ≤ r ∧ r < r1 ∧ c0 ≤ c₁ ∧ c₁ < c1 ∧ c0 ≤ c₂ ∧ c₂ < c1 ∧ M r c₁ ≠ M r c₂) ∧
    (∃ c r₁ r₂, c0 ≤ c ∧ c < c1 ∧ r0 ≤ r₁ ∧ r₁ < r1 ∧ r0 ≤ r₂ ∧ r₂ < r1 ∧ M r₁ c ≠ M r₂ c)
/-- Executable Boolean version of `IsMixedRect`. -/
def isMixedRectB (M : Nat → Nat → Bool) (r0 r1 c0 c1 : Nat) : Bool :=
  let nonHoriz :=
    (List.range (r1 - r0)).any fun dr =>
      (List.range (c1 - c0)).any fun dc1 =>
        (List.range (c1 - c0)).any fun dc2 => M (r0 + dr) (c0 + dc1) != M (r0 + dr) (c0 + dc2)
  let nonVert :=
    (List.range (c1 - c0)).any fun dc =>
      (List.range (r1 - r0)).any fun dr1 =>
        (List.range (r1 - r0)).any fun dr2 => M (r0 + dr1) (c0 + dc) != M (r0 + dr2) (c0 + dc)
  nonHoriz && nonVert
/-- Soundness and completeness between `isMixedRectB` and `IsMixedRect`. -/
theorem isMixedRectB_eq_true (M : Nat → Nat → Bool) (r0 r1 c0 c1 : Nat) :
    isMixedRectB M r0 r1 c0 c1 = true ↔ IsMixedRect M r0 r1 c0 c1 := by
  dsimp only [isMixedRectB, IsMixedRect]; rw [and_eq_true]; constructor
  · rintro ⟨hH, hV⟩; simp only [any_eq_true, mem_range, jV, ne_eq] at hH hV
    rcases hH with ⟨dr, hdr, dc1, hdc1, dc2, hdc2, hd1⟩; rcases hV with ⟨dc, hdc, dr1, hdr1, dr2, hdr2, hd2⟩
    exact ⟨⟨r0 + dr, c0 + dc1, c0 + dc2, by omega, by omega, by omega, by omega, by omega, by omega, hd1⟩,
      ⟨c0 + dc, r0 + dr1, r0 + dr2, by omega, by omega, by omega, by omega, by omega, by omega, hd2⟩⟩
  · rintro ⟨⟨r, c1', c2', hr0, hr1, hc10, hc11, hc20, hc21, hd1⟩,
        ⟨c, r1', r2', hc0, hc1, hr10, hr11, hr20, hr21, hd2⟩⟩
    simp only [any_eq_true, mem_range, jV, ne_eq]
    exact ⟨⟨r - r0, by omega, c1' - c0, by omega, c2' - c0, by omega, by
        simpa only [Nat.add_sub_cancel' hr0, Nat.add_sub_cancel' hc10, Nat.add_sub_cancel' hc20] using hd1⟩,
      ⟨c - c0, by omega, r1' - r0, by omega, r2' - r0, by omega, by
        simpa only [Nat.add_sub_cancel' hc0, Nat.add_sub_cancel' hr10, Nat.add_sub_cancel' hr20] using hd2⟩⟩
/-- `IsMixedRect` is upward monotone under enclosing super-rectangles. -/
theorem isMixedRect_mono {M : Nat → Nat → Bool} {r0 r1 r0' r1' c0 c1 c0' c1' : Nat}
    (hr0 : r0' ≤ r0) (hr1 : r1 ≤ r1') (hc0 : c0' ≤ c0) (hc1 : c1 ≤ c1') :
    IsMixedRect M r0 r1 c0 c1 → IsMixedRect M r0' r1' c0' c1' := by
  rintro ⟨⟨r, c1'', c2'', _, _, _, _, _, _, h1⟩, ⟨c, r1'', r2'', _, _, _, _, _, _, h2⟩⟩
  exact ⟨⟨r, c1'', c2'', by omega, by omega, by omega, by omega, by omega, by omega, h1⟩,
    ⟨c, r1'', r2'', by omega, by omega, by omega, by omega, by omega, by omega, h2⟩⟩
/-- Any mixed rectangle has both height and width at least `2`. -/
theorem isMixedRect_size_ge_two {M : Nat → Nat → Bool} {r0 r1 c0 c1 : Nat}
    (hm : IsMixedRect M r0 r1 c0 c1) : r0 + 2 ≤ r1 ∧ c0 + 2 ≤ c1 := by
  rcases hm with ⟨⟨r, c1', c2', _, _, _, _, _, _, hd1⟩, ⟨c, r1', r2', _, _, _, _, _, _, hd2⟩⟩
  have _ : c1' ≠ c2' := fun h => hd1 (by rw [h]); have _ : r1' ≠ r2' := fun h => hd2 (by rw [h]); omega
/-- Consecutive `k`-interval division of `[0, n)` given by strictly increasing boundary indices
`0 = b 0 < b 1 < ... < b k = n`. -/
structure IntervalDiv (n k : Nat) where
  b : Fin (k + 1) → Nat
  b0 : b ⟨0, Nat.zero_lt_succ k⟩ = 0
  bk : b ⟨k, jZ k⟩ = n
  strict : ∀ i : Fin k, b i.castSucc < b i.succ
private abbrev kID := @IntervalDiv
private theorem rf {n k : Nat} (D : kID n k) :
    ∀ i j : Nat, (hi : i ≤ k) → (hj : j ≤ k) → i ≤ j → D.b ⟨i, by omega⟩ ≤ D.b ⟨j, by omega⟩ := by
  intro i j hi hj hij; have hstep : ∀ (d a : Nat), (had : a + d ≤ k) →
      D.b ⟨a, jX (jA (Nat.le_add_right a d) had)⟩ ≤ D.b ⟨a + d, jX had⟩ := by
    intro d; induction d with
    | zero => intro a _; exact jF _
    | succ d ih => intro a had; have h1 := ih a (by omega); have h2 := D.strict ⟨a + d, by omega⟩; exact jA h1 (jE h2)
  have hsub : i + (j - i) ≤ k :=  (by omega); have hle := hstep (j - i) i hsub
  have heq : (⟨i + (j - i), jX hsub⟩ : Fin (k + 1)) =
      ⟨j, jX hj⟩ := Fin.ext (Nat.add_sub_cancel' hij)
  rwa [← heq]
private theorem rg {n k : Nat} (D : kID n k)
    {a b : Fin (k + 1)} (h : a.val ≤ b.val) : D.b a ≤ D.b b :=
  rf D a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) h
private theorem rh {n q : Nat} (D : kID n q) (j : Fin (q + 1)) : D.b j ≤ n := by
  simpa [D.bk] using rg D (a := j) (b := ⟨q, jZ _⟩) (Nat.le_of_lt_succ j.isLt)
/-- `M` restricted to `r × c` contains a `k`-mixed minor: a `k × k` division `(R, C)` whose every
block `R_i × C_j` is mixed. -/
def HasMixedMinor (M : Nat → Nat → Bool) (r c k : Nat) : Prop :=
  ∃ (R : kID r k) (C : kID c k),
    ∀ i j : Fin k, IsMixedRect M (R.b i.castSucc) (R.b i.succ) (C.b j.castSucc) (C.b j.succ)
/-- Absence of a `k`-mixed minor in `M` restricted to `r × c`. -/
def MixedMinorFree (M : Nat → Nat → Bool) (r c k : Nat) : Prop := ¬ HasMixedMinor M r c k
/-- Canonical `k^2 × k^2` grid-permutation bijection sending `a * k + b` to `b * k + a`. -/
def gridPerm (k : Nat) (x : Fin (k * k)) : Fin (k * k) :=
  ⟨(x.val % k) * k + x.val / k, by
    have hkk : 0 < k * k := Nat.lt_of_le_of_lt (jG _) x.isLt
    have hk : 0 < k := (by by_contra h0; have hk0 : k = 0 :=  (by omega); subst hk0; simp at hkk)
    have hq : x.val / k < k := Nat.div_lt_of_lt_mul x.isLt; have hr : x.val % k < k := Nat.mod_lt x.val hk
    have h1 : (x.val % k) * k + x.val / k < (x.val % k) * k + k := Nat.add_lt_add_left hq _
    have h2 : (x.val % k) * k + k = (x.val % k + 1) * k := (Nat.add_one_mul (x.val % k) k).symm
    have h3 : (x.val % k + 1) * k ≤ k * k := jC k hr; omega⟩
/-- `gridPerm k` is an involution (`gridPerm k (gridPerm k x) = x`). -/
theorem gridPerm_involutive (k : Nat) (x : Fin (k * k)) : gridPerm k (gridPerm k x) = x := by
  have hkk : 0 < k * k := Nat.lt_of_le_of_lt (jG _) x.isLt; have hk : 0 < k := by
    by_contra h0; have hk0 : k = 0 :=  (by omega); subst hk0; simp at hkk
  let v := x.val; let q := v / k; let r := v % k; have hq : q < k := Nat.div_lt_of_lt_mul x.isLt
  have hdiv : (r * k + q) / k = r := by
    rw [Nat.add_comm (r * k) q, Nat.mul_comm r k, Nat.add_mul_div_left q r hk, Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : (r * k + q) % k = q := by
    rw [Nat.add_comm (r * k) q, Nat.mul_comm r k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  apply Fin.ext; dsimp only [gridPerm]; change (r * k + q) % k * k + (r * k + q) / k = v
  rw [hdiv, hmod, Nat.mul_comm q k]; exact Nat.div_add_mod v k
private def rj (k a b : Nat) (ha : a < k) (hb : b < k) : Fin (k * k) :=
  ⟨a * k + b, by
    have h1 : a * k + b < a * k + k := Nat.add_lt_add_left hb _
    have h2 : a * k + k = (a + 1) * k := (Nat.add_one_mul a k).symm
    have h3 : (a + 1) * k ≤ k * k := jC k ha; omega⟩
private theorem rk {k a₁ b₁ a₂ b₂ : Nat} (ha₁ : a₁ < k) (hb₁ : b₁ < k)
    (ha₂ : a₂ < k) (hb₂ : b₂ < k) (hlt : a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)) : rj k a₁ b₁ ha₁ hb₁ < rj k a₂ b₂ ha₂ hb₂ := by
  simp only [Fin.lt_def, rj]; rcases hlt with ha | ⟨rfl, hb⟩
  · have h1 : a₁ * k + b₁ < a₁ * k + k := Nat.add_lt_add_left hb₁ _
    have h2 : a₁ * k + k = (a₁ + 1) * k := (Nat.add_one_mul a₁ k).symm
    have h3 : (a₁ + 1) * k ≤ a₂ * k := jC k ha; omega
  · omega
private theorem rm (k a b : Nat) (ha : a < k) (hb : b < k) : gridPerm k (rj k a b ha hb) = rj k b a hb ha := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (jG _) ha; apply Fin.ext; dsimp only [gridPerm, rj]
  have hmod : (a * k + b) % k = b := by
    rw [Nat.add_comm (a * k) b, Nat.mul_comm a k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hdiv : (a * k + b) / k = a := by
    rw [Nat.add_comm (a * k) b, Nat.mul_comm a k, Nat.add_mul_div_left b a hk, Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [hmod, hdiv]
private def rn {n p k : Nat} (hk : 2 ≤ k) (D : kID n p)
    (f : Fin (k * k) → Nat) (hf_mono : StrictMonoNat f) (hf_lt : ∀ x, f x < p) : kID n k where
  b i := if i.val = 0 then 0 else if i.val = k then n
    else D.b ⟨f (rj k (i.val - 1) (k - 1) (by omega) (by omega)) + 1, Nat.succ_lt_succ (hf_lt _)⟩
  b0 := (by simp); bk := (by simp [show k ≠ 0 by omega])
  strict i := by
    have hi := i.isLt; simp only [val_castSucc, val_succ]; split
    · next hi0 =>
        simp only [show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ k by omega, ↓reduceIte]
        let x0 := rj k (i.val + 1 - 1) (k - 1) (by omega) (by omega)
        have hle0 := rg D (a := ⟨0, Nat.zero_lt_succ p⟩)
          (b := ⟨f x0, Nat.lt_succ_of_lt (hf_lt x0)⟩) (jG _)
        rw [D.b0] at hle0; exact Nat.lt_of_le_of_lt hle0 (D.strict ⟨f x0, hf_lt x0⟩)
    · next hi0 =>
        simp only [show i.val ≠ k by omega, show i.val + 1 ≠ 0 by omega, ↓reduceIte]
        let x1 := rj k (i.val - 1) (k - 1) (by omega) (by omega); split
        · let x2 := rj k i.val 0 hi (by omega); have hfx2 := hf_lt x2
          have h1 := rg D (a := ⟨f x1 + 1, Nat.succ_lt_succ (hf_lt x1)⟩)
            (b := ⟨f x2, Nat.lt_succ_of_lt hfx2⟩) (hf_mono x1 x2 (rk _ _ _ _ (Or.inl (by omega))))
          have h2 := rg D (a := ⟨f x2 + 1, Nat.succ_lt_succ hfx2⟩) (b := ⟨p, jZ p⟩) hfx2
          rw [D.bk] at h2; exact Nat.lt_of_le_of_lt h1 (jB (D.strict ⟨f x2, hfx2⟩) h2)
        · let x2 := rj k (i.val + 1 - 1) (k - 1) (by omega) (by omega); have hfx2 := hf_lt x2
          have h1 := rg D (a := ⟨f x1 + 1, Nat.succ_lt_succ (hf_lt x1)⟩)
            (b := ⟨f x2, Nat.lt_succ_of_lt hfx2⟩) (hf_mono x1 x2 (rk _ _ _ _ (Or.inl (by omega))))
          exact Nat.lt_of_le_of_lt h1 (D.strict ⟨f x2, hfx2⟩)
private theorem rq {n p k : Nat} (hk : 2 ≤ k) (D : kID n p)
    (f : Fin (k * k) → Nat) (hf_mono : StrictMonoNat f) (hf_lt : ∀ x, f x < p) (a b : Nat) (ha : a < k) (hb : b < k) :
    (rn hk D f hf_mono hf_lt).b ⟨a, Nat.lt_succ_of_lt ha⟩ ≤
      D.b ⟨f (rj k a b ha hb), Nat.lt_succ_of_lt (hf_lt _)⟩ ∧
    D.b ⟨f (rj k a b ha hb) + 1, Nat.succ_lt_succ (hf_lt _)⟩ ≤
      (rn hk D f hf_mono hf_lt).b ⟨a + 1, Nat.succ_le_succ ha⟩ := by
  let x := rj k a b ha hb; constructor <;> dsimp only [rn]
  · split
    · simpa only [D.b0] using rg D (a := ⟨0, Nat.zero_lt_succ p⟩)
        (b := ⟨f x, Nat.lt_succ_of_lt (hf_lt x)⟩) (jG _)
    · simp only [show a ≠ k by omega, ↓reduceIte]; exact rg D (hf_mono _ x (rk _ _ _ _ (Or.inl (by omega))))
  · simp only [show a + 1 ≠ 0 by omega, ↓reduceIte]; split
    · simpa only [D.bk] using rg D (a := ⟨f x + 1, Nat.succ_lt_succ (hf_lt x)⟩)
        (b := ⟨p, jZ p⟩) (hf_lt x)
    · let xend := rj k (a + 1 - 1) (k - 1) (by omega) (by omega)
      have hle_x : x.val ≤ xend.val := (by dsimp only [x, xend, rj]; rw [show a + 1 - 1 = a from by omega]; exact
                                             Nat.add_le_add_left (Nat.le_pred_of_lt hb) (a * k))
      exact rg D (by
        dsimp only; by_cases hxeq : rj k a b ha hb = xend
        · rw [hxeq]
        · exact Nat.succ_le_succ (jE (hf_mono _ xend (Nat.lt_of_le_of_ne hle_x fun h => hxeq (Fin.ext h)))))
/-- Lifting a `k^2 × k^2` grid-permutation witness in the block-mixedness matrix to an honest
`k × k` mixed minor in `M` (`BKTW '22`, Lemma 4.2). -/
theorem hasMixedMinor_of_block_gridPerm {M : Nat → Nat → Bool} {r c p q k : Nat} (hk : 2 ≤ k)
    (R : IntervalDiv r p) (C : IntervalDiv c q) (hpat : HasPermPattern
      (fun i j => if hi : i < p then if hj : j < q then isMixedRectB M (R.b ⟨i, by omega⟩) (R.b ⟨i + 1, by omega⟩)
          (C.b ⟨j, by omega⟩) (C.b ⟨j + 1, by omega⟩) else false else false) p q (k * k) (gridPerm k)) :
    HasMixedMinor M r c k := by
  rcases hpat with ⟨rows, cols, hrs, hcs, hr, hc, hB⟩
  let R' := rn hk R rows hrs hr; let C' := rn hk C cols hcs hc; refine ⟨R', C', ?_⟩
  intro i j; let idx := rj k i.val j.val i.isLt j.isLt; have hBm := hB idx; have hri_lt : rows idx < p := hr idx
  have hci_lt : cols (gridPerm k idx) < q := hc (gridPerm k idx)
  simp only [hri_lt, hci_lt, ↓reduceDIte, isMixedRectB_eq_true] at hBm
  have hrow := rq hk R rows hrs hr i.val j.val i.isLt j.isLt; have hcol := rq hk C cols hcs hc j.val i.val j.isLt i.isLt
  have hperm : gridPerm k idx = rj k j.val i.val j.isLt i.isLt := rm k i.val j.val i.isLt j.isLt
  rw [← hperm] at hcol; exact isMixedRect_mono hrow.1 hrow.2 hcol.1 hcol.2 hBm
/-- In a `k`-mixed-minor-free matrix (`k ≥ 2`), any `p × q` division has at most
`mtConst (k * k) * (p + q)` mixed blocks (`BKTW '22`, Lemma 4.2). -/
theorem marcus_tardos_mixed_minor_blocks {M : Nat → Nat → Bool} {r c p q k : Nat}
    (hk : 2 ≤ k) (hfree : MixedMinorFree M r c k) (R : IntervalDiv r p) (C : IntervalDiv c q) :
    countOnes (fun i j => if hi : i < p then if hj : j < q then
        isMixedRectB M (R.b ⟨i, by omega⟩) (R.b ⟨i + 1, by omega⟩)
          (C.b ⟨j, by omega⟩) (C.b ⟨j + 1, by omega⟩) else false else false) p q ≤ mtConst (k * k) * (p + q) := by
  have hk2 : 2 ≤ k * k := (by have := Nat.mul_le_mul hk hk; omega)
  exact marcus_tardos_perm_avoidance (k * k) hk2 _ p q (gridPerm k) (gridPerm k)
    (gridPerm_involutive k) (gridPerm_involutive k)
    (fun hpat => hfree (hasMixedMinor_of_block_gridPerm hk R C hpat))

/-! ## Section 4: Twin-Width vs. `k`-Mixed-Minor Equivalence (`BKTW '22` Theorem 5.1) -/
/-- Explicit bijection (permutation) on `Fin n`. -/
structure PermFin (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
/-- Identity permutation on `Fin n`. -/
def PermFin.id (n : Nat) : PermFin n := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
/-- Ordered adjacency matrix of `G` under vertex ordering `π` on `Nat` indices `[0, n)`. -/
def orderedAdj {n : Nat} (G : kSG n) (π : PermFin n) (i j : Nat) : Bool :=
  if hi : i < n then if hj : j < n then G.adj (π.toFun ⟨i, hi⟩) (π.toFun ⟨j, hj⟩) else false else false
private theorem rr {n : Nat} (G : kSG n) (π : PermFin n) (i j : Nat) : orderedAdj G π i j = orderedAdj G π j i := by
  dsimp only [orderedAdj]; by_cases hi : i < n <;> by_cases hj : j < n <;> simp [hi, hj, G.symm]
private theorem rt {n : Nat} (G : kSG n) (π : PermFin n) (i : Nat) : orderedAdj G π i i = false := by
  dsimp only [orderedAdj]; by_cases hi : i < n <;> simp [hi, G.irrefl]
private def ru {n : Nat} (xs : List (Fin n)) (x : Fin n) : Nat :=
  match xs with | [] => 0 | y :: ys => if y == x then 0 else ru ys x + 1
private theorem rv {n : Nat} (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) : ru xs x < xs.length := by
  induction xs with | nil => simp at hx | cons y ys ih =>
    simp only [ru]; by_cases hyx : y = x
    · simp [hyx]
    · simp only [kA hyx, false_eq_true, ↓reduceIte, length_cons]
      exact Nat.succ_lt_succ (ih ((mem_cons.mp hx).elim (fun h => absurd h.symm hyx) id))
private theorem rx {n : Nat} (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) : xs[ru xs x]'(rv xs x hx) = x := by
  induction xs with | nil => simp at hx | cons y ys ih =>
    by_cases hyx : y = x; { simp only [show ru (y :: ys) x = 0 by simp [ru, hyx], List.getElem_cons_zero]; exact hyx }
    have hx' := (mem_cons.mp hx).elim (fun h => absurd h.symm hyx) id
    simp only [show ru (y :: ys) x = ru ys x + 1 by simp [ru, kA hyx],
      List.getElem_cons_succ]; exact ih hx'
private theorem ry {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup) :
    ∀ (i : Nat) (hi : i < xs.length), ru xs (xs[i]'hi) = i := by
  induction xs with
  | nil => intro _ hi; simp at hi
  | cons y ys ih =>
      intro i hi; rw [nodup_cons] at hnd; cases i with
      | zero => simp [ru]
      | succ i =>
          simp only [List.getElem_cons_succ, ru]
          have hne : y ≠ ys[i]'(Nat.lt_of_succ_lt_succ hi) := fun heq => hnd.1 (heq ▸ getElem_mem _)
          simp only [kA hne, false_eq_true, ↓reduceIte]; have := ih hnd.2 i (Nat.lt_of_succ_lt_succ hi); omega
private def rz {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) (hlen : L.length = n) (hmem : ∀ x, x ∈ L) : PermFin n where
  toFun i := L[i.val]'(by rw [hlen]; exact i.isLt)
  invFun x := ⟨ru L x, Nat.lt_of_lt_of_eq (rv L x (hmem x)) hlen⟩
  left_inv i := Fin.ext (ry L hnd i.val (by rw [hlen]; exact i.isLt))
  right_inv y := rx L y (hmem y)
private theorem r3 {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) (hmem : ∀ x : Fin n, x ∈ L) : L.length = n := by
  have h1 : L.length ≤ (finRange n).length := hnd.length_le_of_subset (fun x _ => jP x)
  have h2 : (finRange n).length ≤ L.length := (jQ n).length_le_of_subset (fun x _ => hmem x)
  simp only [length_finRange] at h1 h2; omega
private def r4 {n : Nat} (tree : Fin n → List (Fin n)) (st : kTS n) (step : Fin n × Fin n) : Fin n → List (Fin n) :=
  if !(st.ok && st.alive step.1 && st.alive step.2 && step.1 != step.2) then tree
  else fun x => if x == step.1 then tree step.1 ++ tree step.2 else if x == step.2 then [] else tree x
private def r5 {n : Nat} (G : kSG n) (st : kTS n)
    (tree : Fin n → List (Fin n)) : List (Fin n × Fin n) → (kTS n × (Fin n → List (Fin n)))
  | [] => (st, tree) | p :: ps => r5 G (stepTrigraph G st p) (r4 tree st p) ps
private theorem r6 {n : Nat} (G : kSG n) (st : kTS n)
    (tree : Fin n → List (Fin n)) (ps : List (Fin n × Fin n)) (acc : Nat) :
    (r5 G st tree ps).1 = (evalTraceAux G st ps acc).1 := by
  induction ps generalizing st tree acc with | nil => rfl | cons _ _ ih => exact ih _ _ _
private theorem r7 {n : Nat} (G : kSG n) (st : kTS n)
    (tree : Fin n → List (Fin n)) (ps qs : List (Fin n × Fin n)) : r5 G st tree (ps ++ qs) =
      let res := r5 G st tree ps; r5 G res.1 res.2 qs := by
  induction ps generalizing st tree with | nil => rfl | cons _ _ ih => exact ih _ _
private structure r8 (n : Nat) (st : kTS n) (tree : Fin n → List (Fin n)) : Prop where
  nonempty_of_alive : ∀ w, st.alive w = true → tree w ≠ []
  empty_of_dead : ∀ w, st.alive w = false → tree w = []
  mem_iff_rep : ∀ x w, st.alive w = true → (x ∈ tree w ↔ st.rep x = w)
  nodup : ∀ w, (tree w).Nodup
private theorem r9 (n : Nat) : r8 n (initTrigraph n) (fun x => [x]) :=
  ⟨fun _ _ => by simp, fun _ h => by simp [initTrigraph] at h, fun _ _ _ => by simp [initTrigraph], fun _ => by simp⟩
private theorem rA {n : Nat} (G : kSG n) {st : kTS n}
    {tree : Fin n → List (Fin n)} (hinv : qm G st) (htinv : r8 n st tree)
    {u v : Fin n} (hu : st.alive u = true) (hv : st.alive v = true) (huv : u ≠ v) :
    r8 n (stepTrigraph G st (u, v)) (r4 tree st (u, v)) := by
  have hc := qq hinv.ok_true hu hv huv; have hst'_alive := qb G hc; have hst'_rep := qc G hc
  have htree' : r4 tree st (u, v) =
      fun x => if x == u then tree u ++ tree v else if x == v then [] else tree x := by simp [r4, hc]
  have hdisj : ∀ a, a ∈ tree u → a ∉ tree v := fun a ha1 ha2 =>
    huv (((htinv.mem_iff_rep a u hu).mp ha1).symm.trans ((htinv.mem_iff_rep a v hv).mp ha2))
  refine ⟨fun w hw => by
    rw [hst'_alive] at hw; simp only [and_eq_true, jV, ne_eq] at hw; rw [htree']; dsimp only; split
    · simp [htinv.nonempty_of_alive u hu]
    · split; { exact absurd (jU.mp ‹_›) hw.2 }; exact htinv.nonempty_of_alive w hw.1,
    fun w hw => by
    rw [hst'_alive] at hw; rw [htree']; dsimp only; split
    · simp only [jU] at *; subst ‹w = u›; simp [hu, huv] at hw
    · split; { rfl }; simp only [jU, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at *
      exact htinv.empty_of_dead w (hw.resolve_right ‹_›),
    fun x w hw => by
    rw [hst'_alive] at hw; simp only [and_eq_true, jV, ne_eq] at hw; rw [htree', hst'_rep]; dsimp only; split
    · simp only [jU] at *; subst ‹w = u›; simp only [mem_append, htinv.mem_iff_rep x w hu, htinv.mem_iff_rep x v hv]
      by_cases hrv : st.rep x = v <;> simp [hrv, Ne.symm huv]
    · rename_i hwu; simp only [jU] at hwu; split
      · exact absurd (jU.mp ‹_›) hw.2
      · rw [htinv.mem_iff_rep x w hw.1]; by_cases hrv : st.rep x = v <;> simp [hrv, Ne.symm hwu, Ne.symm hw.2, kA],
    fun w => by
      rw [htree']; dsimp only; split; { exact List.Nodup.append (htinv.nodup u) (htinv.nodup v) hdisj }
      split <;> [exact List.nodup_nil; exact htinv.nodup w]⟩
private theorem rB {n : Nat} (G : kSG n) (st : kTS n)
    (tree : Fin n → List (Fin n)) (ps : List (Fin n × Fin n)) (hinv : qm G st) (htinv : r8 n st tree)
    (hval : validMergeState n st.alive st.ok ps = true) : qm G (r5 G st tree ps).1 ∧ r8 n (r5 G st tree ps).1
      (r5 G st tree ps).2 := by
  induction ps generalizing st tree with
  | nil => exact ⟨hinv, htinv⟩
  | cons p _ ih =>
      obtain ⟨_, hu, hv, huv, _, hval'⟩ := qd G st p.1 p.2 _ hval
      exact ih _ _ (qz G hinv hu hv huv) (rA G hinv htinv hu hv huv) hval'
private theorem rC {n : Nat} (G : kSG n) (st : kTS n) (ps : List (Fin n × Fin n)) (acc : Nat)
    (hpos : ∃ r : Fin n, st.alive r = true) (_hok : st.ok = true) (hval : validMergeState n st.alive st.ok ps = true) :
    ∃ r : Fin n, (evalTraceAux G st ps acc).1.alive r = true := by
  induction ps generalizing st acc with
  | nil => exact hpos
  | cons p _ ih =>
      obtain ⟨_, hu, hv, huv, hc', hval'⟩ := qd G st p.1 p.2 _ hval
      exact ih _ _ ⟨p.1, by rw [qb G hc']; simp [hu, huv]⟩ (qa G hc') hval'
private theorem rD (n : Nat) : trigraphMaxRedDeg (initTrigraph n) = 0 := by
  dsimp only [trigraphMaxRedDeg]; have goA : ∀ (xs : List (Fin n)) (a : Nat), a = 0 →
      xs.foldl (fun acc u => Nat.max acc (redDeg (initTrigraph n) u)) a = 0 := fun xs a ha => by
    induction xs generalizing a with
    | nil => exact ha | cons _ _ ih => simp only [List.foldl_cons]; exact ih _ (by simp [ha, redDeg, initTrigraph])
  exact goA (finRange n) 0 rfl
private theorem rE {n : Nat} (G : kSG n) (st : kTS n) (ps : List (Fin n × Fin n)) (acc : Nat) (t : Nat)
    (hacc : trigraphMaxRedDeg st ≤ acc) (ht : t ≤ ps.length) :
    trigraphMaxRedDeg (evalTraceAux G st (ps.take t) acc).1 ≤ (evalTraceAux G st ps acc).2 := by
  induction ps generalizing st acc t with
  | nil => simp [evalTraceAux, hacc]
  | cons p ps ih =>
      cases t with
      | zero => simp only [take_zero, evalTraceAux]; exact jA hacc (jA (Nat.le_max_left _ _) (qk G _ _ _))
      | succ t =>
          simp only [List.take_succ_cons, evalTraceAux]
          exact ih (stepTrigraph G st p) (Nat.max acc (trigraphMaxRedDeg (stepTrigraph G st p))) t
            (Nat.le_max_right _ _) (by simp at ht; omega)
private theorem rF {n : Nat} (G : kSG n) (st : kTS n) (tree : Fin n → List (Fin n)) (ps : List (Fin n × Fin n))
    (hinv : qm G st) (htinv : r8 n st tree) (hval : validMergeState n st.alive st.ok ps = true) (r : Fin n)
    (hr : (r5 G st tree ps).1.alive r = true) : ∀ w : Fin n, st.alive w = true →
      ∃ pref suff, (r5 G st tree ps).2 r = pref ++ tree w ++ suff := by
  induction ps generalizing st tree with
  | nil =>
      intro w hw; simp only [r5] at hr ⊢; simp only [validMergeState, and_eq_true, jM, jN] at hval
      have hwr : w = r := (by by_contra hne; have h2 := qu hne (jP _) (jP _) hw hr; rw [jN] at h2; omega)
      subst hwr; exact ⟨[], [], by simp⟩
  | cons p _ ih =>
      rcases p with ⟨u, v⟩; obtain ⟨_, hu, hv, huv, hc', hval'⟩ := qd G st u v _ hval; have hst'_alive := qb G hc'
      have htree' : r4 tree st (u,
        v) = fun x => if x == u then tree u ++ tree v else if x == v then [] else tree x := by simp [r4, hc']
      have ih' := ih _ _ (qz G hinv hu hv huv) (rA G hinv htinv hu hv huv) hval' hr
      intro w hw; have h_u : (stepTrigraph G st (u, v)).alive u = true := by rw [hst'_alive]; simp [hu, huv]
      dsimp only [r5]; rw [htree']; by_cases hwu : w = u
      · obtain ⟨pref, suff, hL⟩ := ih' u h_u; rw [htree'] at hL
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc] at hL ⊢; subst hwu; exact ⟨pref, tree v ++ suff, hL⟩
      · by_cases hwv : w = v
        · obtain ⟨pref, suff, hL⟩ := ih' u h_u; rw [htree'] at hL
          simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc] at hL ⊢; subst hwv
          exact ⟨pref ++ tree u, suff, by simpa [List.append_assoc] using hL⟩
        · obtain ⟨pref, suff, hL⟩ := ih' w (by rw [hst'_alive]; simp [hw, hwv]); rw [htree'] at hL
          simp only [kA hwu, kA hwv, false_eq_true, ↓reduceIte] at hL ⊢; exact ⟨pref, suff, hL⟩
private theorem rG {α : Type} (L pref sub suff : List α)
    (hnd : L.Nodup) (hL : L = pref ++ sub ++ suff) (i : Nat) (hi : i < L.length) :
    L[i]'hi ∈ sub ↔ pref.length ≤ i ∧ i < pref.length + sub.length := by
  constructor
  · intro hmem; by_contra hnot; rcases (by omega : i < pref.length ∨ pref.length + sub.length ≤ i) with hlt | hge
    · have hps : i < (pref ++ sub).length :=  (by simp only [length_append]; omega)
      have heq1 : L[i]'hi = pref[i]'hlt := by
        rcases hL with rfl; rw [List.getElem_append_left hps, List.getElem_append_left hlt]
      have hnd1 : (pref ++ (sub ++ suff)).Nodup :=  (by simpa [hL, List.append_assoc] using hnd)
      exact (List.nodup_append.mp hnd1).2.2 (L[i]'hi) (by rw [heq1]; exact getElem_mem hlt)
        (L[i]'hi) (mem_append_left suff hmem) rfl
    · have hge' : (pref ++ sub).length ≤ i :=  (by simp only [length_append]; omega)
      have hlt_s : i - (pref ++ sub).length < suff.length := by
        have hl : L.length = (pref ++ sub).length + suff.length :=  (by rw [hL, length_append]); omega
      have heq1 : L[i]'hi = suff[i - (pref ++ sub).length]'hlt_s := by
        rcases hL with rfl; exact List.getElem_append_right hge'
      have hnd1 : ((pref ++ sub) ++ suff).Nodup :=  (by simpa [hL] using hnd)
      exact (List.nodup_append.mp hnd1).2.2 (L[i]'hi) (mem_append_right pref hmem)
        (L[i]'hi) (by rw [heq1]; exact getElem_mem hlt_s) rfl
  · rintro ⟨hle, hlt⟩; have hps : i < (pref ++ sub).length :=  (by simp only [length_append]; omega)
    have hlt_sub : i - pref.length < sub.length :=  (by omega)
    have heq : L[i]'hi = sub[i - pref.length]'hlt_sub := by
      rcases hL with rfl; rw [List.getElem_append_left hps, List.getElem_append_right hle]
    rw [heq]; exact getElem_mem hlt_sub
private theorem rH {M : Nat} (P : Nat → Fin M → Bool) (hone : ∀ z : Nat, (finRange M).countP (fun j => P z j) ≤ 1)
    (pts : List Nat) (hcov : ∀ j : Fin M, ∃ z ∈ pts, P z j = true) : M ≤ pts.length := by
  have go : ∀ (rem : List (Fin M)) (zs : List Nat), rem.Nodup → (∀ z : Nat, rem.countP (fun j => P z j) ≤ 1) →
      (∀ j ∈ rem, ∃ z ∈ zs, P z j = true) → rem.length ≤ zs.length := fun rem zs hnd honeR hcovR => by
    induction zs generalizing rem with
    | nil => cases rem with | nil => exact jF 0 | cons j _ => obtain ⟨_, hz, _⟩ := hcovR j (by simp); simp at hz
    | cons z zs ih =>
        let rem' := rem.filter (fun j => !P z j); have hnd' := hnd.filter (fun j => !P z j)
        have ih' := ih rem' hnd' (fun w => jA (by
          rw [jN, jN]
          exact (hnd'.filter _).length_le_of_subset fun j hj => by
            rw [mem_filter] at hj ⊢; exact ⟨(mem_filter.mp hj.1).1, hj.2⟩) (honeR w))
          fun j hj => by
            rw [mem_filter] at hj; simp only [Bool.not_eq_true'] at hj; obtain ⟨w, hw, hwj⟩ := hcovR j hj.1
            exact (mem_cons.mp hw).elim (fun heq => by rw [heq, hj.2] at hwj; cases hwj) (fun hm => ⟨w, hm, hwj⟩)
        have hsplit := List.length_eq_countP_add_countP (p := fun j => P z j) (l := rem)
        have hrem' : rem'.length = rem.countP (fun j => decide (¬ P z j = true)) := by
          rw [jN]; congr 1; exact List.filter_congr fun j _ => by cases P z j <;> rfl
        have hz1 := honeR z; simp only [length_cons]; omega
  simpa only [length_finRange] using go (finRange M) pts (jQ M) hone (fun j _ => hcov j)
private def rI (P : Nat → Prop) [DecidablePred P] (k t : Nat) : Nat :=
  if k < t then if P (k + 1) then k else rI P (k + 1) t else t
private theorem rJ (P : Nat → Prop) [DecidablePred P] (k t : Nat)
    (hk : ¬ P k) (hkt : k ≤ t) (ht : P t) : rI P k t < t ∧ ¬ P (rI P k t) ∧
      P (rI P k t + 1) := by
  induction ht_diff : t - k generalizing k with
  | zero => exact False.elim (hk ((by omega : k = t) ▸ ht))
  | succ _ ih =>
      have hlt : k < t :=  (by omega); by_cases hp : P (k + 1)
      · rw [show rI P k t = k by rw [rI]; simp [hlt, hp]]; exact ⟨hlt, hk, hp⟩
      · rw [show rI P k t = rI P (k + 1) t by
          rw [rI]; simp [hlt, hp]]
        exact ih (k + 1) hp (by omega) (by omega)
private theorem rK {n m : Nat} (D : kID n m) (z : Nat) :
    (finRange m).countP (fun j => decide (D.b j.castSucc < z ∧ z < D.b j.succ)) ≤ 1 :=
  qt (jQ m) fun j1 _ j2 _ h1 h2 => by
    simp only [jM] at h1 h2; rcases Nat.lt_trichotomy j1.val j2.val with hlt | heq | hgt'
    · have hle := rf D (j1.val + 1) j2.val j1.isLt (jE j2.isLt) hlt; change D.b j1.succ ≤ D.b j2.castSucc at hle; omega
    · exact Fin.ext heq
    · have hle := rf D (j2.val + 1) j1.val j2.isLt (jE j1.isLt) hgt'; change D.b j2.succ ≤ D.b j1.castSucc at hle; omega
private theorem rL {n : Nat} (G : kSG n)
    (st : kTS n) (tree : Fin n → List (Fin n)) (ps : List (Fin n × Fin n)) (t : Nat)
    (hinv : qm G st) (htinv : r8 n st tree) (hval : validMergeState n st.alive st.ok ps = true) :
    let res := r5 G st tree (ps.take t); qm G res.1 ∧ r8 n res.1 res.2 ∧
      validMergeState n res.1.alive res.1.ok (ps.drop t) = true ∧ (∀ ht : t < ps.length,
        res.1.alive (ps[t]'ht).1 = true ∧ res.1.alive (ps[t]'ht).2 = true ∧ (ps[t]'ht).1 ≠ (ps[t]'ht).2 ∧
        r5 G st tree (ps.take (t + 1)) =
          (stepTrigraph G res.1 (ps[t]'ht), r4 res.2 res.1 (ps[t]'ht))) := by
  induction ps generalizing st tree t with
  | nil => simp only [List.take_nil, List.drop_nil, r5]; exact ⟨hinv, htinv, hval, fun ht => by simp at ht⟩
  | cons p ps ih =>
      cases t with
      | zero =>
          rcases p with ⟨u, v⟩; simp only [take_zero, drop_zero, r5]
          refine ⟨hinv, htinv, hval, fun ht => ?_⟩; simp only [validMergeState] at hval
          split at hval <;> [rename_i hc; contradiction]
          simp only [and_eq_true, jV, ne_eq] at hc; exact ⟨hc.1.1.2, hc.1.2, hc.2, rfl⟩
      | succ t =>
          rcases p with ⟨u, v⟩; obtain ⟨_, hu, hv, huv, _, hval'⟩ := qd G st u v _ hval
          have hrec := ih _ _ t (qz G hinv hu hv huv) (rA G hinv htinv hu hv huv) hval'
          dsimp only; simp only [List.take_succ_cons, List.drop_succ_cons, r5, List.getElem_cons_succ]
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun ht => hrec.2.2.2 (Nat.lt_of_succ_lt_succ ht)⟩
private theorem rM {n d : Nat} (G : kSG n)
    (L : List (Fin n)) (hL_nd : L.Nodup) (hL_len : L.length = n) (hL_mem : ∀ x, x ∈ L)
    (st st' : kTS n) (tree tree' : Fin n → List (Fin n))
    (u v : Fin n) (hu : st.alive u = true) (hv : st.alive v = true) (huv : u ≠ v)
    (hinv : qm G st) (htinv : r8 n st tree) (hst' : st' = stepTrigraph G st (u, v)) (htree' : tree' = r4 tree st (u, v))
    (hinv' : qm G st') (htinv' : r8 n st' tree') (hdeg : redDeg st' u ≤ d)
    (hslice_other : ∀ w : Fin n, st'.alive w = true → ∃ pref suff, L = pref ++ tree' w ++ suff)
    (R C : kID n (2 * d + 4)) (hM : ∀ i j : Fin (2 * d + 4),
      IsMixedRect (orderedAdj G (rz L hL_nd hL_len hL_mem))
        (R.b i.castSucc) (R.b i.succ) (C.b j.castSucc) (C.b j.succ))
    (hnoC : ∀ j : Fin (2 * d + 4), ∀ w : Fin n, st.alive w = true →
      ¬ (∀ i : Nat, (hi : i < n) → C.b j.castSucc ≤ i → i < C.b j.succ →
        st.rep (L[i]'(by rw [hL_len]; exact hi)) = w))
    (i0 : Fin (2 * d + 4)) (hR : ∀ i : Nat, (hi : i < n) → R.b i0.castSucc ≤ i → i < R.b i0.succ →
      st'.rep (L[i]'(by rw [hL_len]; exact hi)) = u) : False := by
  have hc := qq hinv.ok_true hu hv huv; have hu' : st'.alive u = true := (by rw [hst', qb G hc]; simp [hu, huv])
  have htree'_u : tree' u = tree u ++ tree v := (by rw [htree']; simp [r4, hc])
  have hst'_rep_eq : ∀ x : Fin n, st'.rep x = if st.rep x == v then u else st.rep x := fun x => by rw [hst', qc G hc]
  obtain ⟨prefU, suffU, hLU⟩ := hslice_other u hu'; rw [htree'_u] at hLU
  let p0 := prefU.length; let m := p0 + (tree u).length; let p1 := m + (tree v).length
  have htu_pos : 0 < (tree u).length := List.length_pos_of_ne_nil (htinv.nonempty_of_alive u hu)
  have htv_pos : 0 < (tree v).length := List.length_pos_of_ne_nil (htinv.nonempty_of_alive v hv)
  have hmem_slice : ∀ (st0 : kTS n) (t0 : Fin n → List (Fin n)) (u0 : Fin n) (p0 s0 : List (Fin n)),
      r8 n st0 t0 → st0.alive u0 = true → L = p0 ++ t0 u0 ++ s0 → ∀ (i : Nat) (hi : i < n),
        st0.rep (L[i]'(by rw [hL_len]; exact hi)) = u0 ↔ p0.length ≤ i ∧ i < p0.length + (t0 u0).length :=
    fun st0 t0 u0 p0 s0 hti hal hEq i hi => by
      rw [← hti.mem_iff_rep _ u0 hal]; exact rG L p0 (t0 u0) s0 hL_nd hEq i (by rw [hL_len]; exact hi)
  have hmem_u' : ∀ (i : Nat) (hi : i < n), st'.rep (L[i]'(by rw [hL_len]; exact hi)) = u ↔ p0 ≤ i ∧ i < p1 := fun i
    hi => by
    simpa [p0, m, p1, htree'_u, length_append, Nat.add_assoc] using hmem_slice st' tree' u prefU suffU htinv' hu' (by
      simpa [htree'_u, List.append_assoc] using hLU) i hi
  have hmem_u : ∀ (i : Nat) (hi : i < n), st.rep (L[i]'(by rw [hL_len]; exact hi)) = u ↔ p0 ≤ i ∧ i < m :=
    fun i hi => hmem_slice st tree u prefU (tree v ++ suffU) htinv hu (by simpa [List.append_assoc] using hLU) i hi
  have hmem_v : ∀ (i : Nat) (hi : i < n), st.rep (L[i]'(by rw [hL_len]; exact hi)) = v ↔ m ≤ i ∧ i < p1 := fun i hi =>
    by
    simpa [p0, m, p1, length_append] using hmem_slice st tree v (prefU ++ tree u) suffU htinv hv
      (by simpa [List.append_assoc] using hLU) i hi
  let redNbrs := (finRange n).filter (fun w => st'.alive w && u != w && st'.red u w)
  let getSpan : Fin n → Nat × Nat := fun w => if hw : st'.alive w = true then
      let h := hslice_other w hw; ((h.choose).length, (h.choose).length + (tree' w).length) else (0, 0)
  let pts : List Nat := [p0, m, p1] ++ redNbrs.flatMap (fun w => [(getSpan w).1, (getSpan w).2])
  have hpts_len : pts.length ≤ 2 * d + 3 := by
    have hflat_gen : ∀ l : List (Fin n), (l.flatMap (fun w => [(getSpan w).1, (getSpan w).2])).length = 2 * l.length :=
      fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    have hred_len : redNbrs.length = redDeg st' u := (by dsimp only [redNbrs, redDeg]; simp only [hu', ↓reduceIte, jN])
    have hlen_pts : pts.length = 3 + 2 * redNbrs.length := by
      simp only [pts, length_append, length_cons, length_nil, hflat_gen redNbrs]
    omega
  let getL (i : Nat) (hi : i < n) : Fin n := L[i]'(by rw [hL_len]; exact hi)
  have hcov : ∀ j : Fin (2 * d + 4), ∃ z ∈ pts, decide (C.b j.castSucc < z ∧ z < C.b j.succ) = true := by
    intro j; obtain ⟨_, ⟨c, r1, r2, hc0, hc1, hr10, hr11, hr20, hr21, hdiff⟩⟩ := hM i0 j
    have hc_end := rh C j.succ; have hr_end := rh R i0.succ
    have hc_lt : c < n := (by omega); have hr1_lt : r1 < n := (by omega); have hr2_lt : r2 < n := (by omega)
    let c0 := C.b j.castSucc; let c1 := C.b j.succ; by_cases hcin : p0 ≤ c ∧ c < p1
    · by_cases hlt0 : c0 < p0
      · exact ⟨p0, by simp [pts], decide_eq_true ⟨hlt0, by omega⟩⟩
      · by_cases hle1 : c1 ≤ p1
        · have hm1 : c0 < m ∧ m < c1 := by
            by_contra hbad; by_cases hcm : c1 ≤ m <;>
              [exact hnoC j u hu fun i hi _ _ => (hmem_u i hi).mpr ⟨by omega, by omega⟩;
               exact hnoC j v hv fun i hi _ _ => (hmem_v i hi).mpr ⟨by omega, by omega⟩]
          exact ⟨m, by simp [pts], decide_eq_true hm1⟩
        · exact ⟨p1, by simp [pts], decide_eq_true ⟨by omega, by omega⟩⟩
    · let w := st'.rep (getL c hc_lt); have hw_alive : st'.alive w = true := qp hinv' _
      have hw_ne_u : w ≠ u := fun hwu => hcin ((hmem_u' c hc_lt).mp hwu)
      have hw_red : st'.red u w = true := by
        rw [hinv'.red_iff_mixed u w hu' hw_alive hw_ne_u.symm]
        have hr1_rep := hR r1 hr1_lt hr10 hr11; have hr2_rep := hR r2 hr2_lt hr20 hr21
        dsimp only [orderedAdj, rz] at hdiff; simp only [hr1_lt, hr2_lt, hc_lt, ↓reduceDIte] at hdiff
        by_cases h1 : G.adj (getL r1 hr1_lt) (getL c hc_lt) = G.adj u w
        { exact ⟨_, _, hr2_rep, rfl, fun h2 => hdiff (h1.trans h2.symm)⟩ }; { exact ⟨_, _, hr1_rep, rfl, h1⟩ }
      have hw_in : w ∈ redNbrs := mem_filter.mpr ⟨jP w, by simp [hw_alive, hw_ne_u.symm, hw_red]⟩
      have hst_w_alive : st.alive w = true := by
        rw [hst', qb G hc] at hw_alive; exact (and_eq_true _ _ |>.mp hw_alive).1
      have hspan_mem : ∀ (i : Nat) (hi : i < n), st'.rep (getL i hi) = w ↔ (getSpan w).1 ≤ i ∧ i < (getSpan w).2 := fun
        i hi => by
        dsimp only [getSpan]; simp only [hw_alive, ↓reduceDIte]
        simpa [← htinv'.mem_iff_rep _ w hw_alive] using rG L _ (tree' w) _ hL_nd
          ((hslice_other w hw_alive).choose_spec.choose_spec) i (by rw [hL_len]; exact hi)
      have hspan_c := (hspan_mem c hc_lt).mp rfl; by_cases hlt0 : c0 < (getSpan w).1
      · exact ⟨(getSpan w).1, mem_append_right _ (mem_flatMap.mpr ⟨w, hw_in, by simp⟩), decide_eq_true ⟨hlt0, by omega⟩⟩
      · have hgt1 : (getSpan w).2 < c1 := by
          by_contra hle; apply hnoC j w hst_w_alive; intro i hi _ _
          have hrep' := (hspan_mem i hi).mpr ⟨by omega, by omega⟩; rw [hst'_rep_eq] at hrep'
          by_cases hrv : st.rep (getL i hi) = v <;> [exact absurd (by simpa [hrv] using hrep'.symm) hw_ne_u; simpa [kA
            hrv] using hrep']
        exact ⟨(getSpan w).2, mem_append_right _ (mem_flatMap.mpr ⟨w, hw_in, by simp⟩), decide_eq_true ⟨by omega, hgt1⟩⟩
  have hle := rH (fun z j => decide (C.b j.castSucc < z ∧ z < C.b j.succ)) (rK C) pts hcov; omega
private theorem rN {n k : Nat} (G : kSG n) (π : PermFin n)
    {R C : kID n k} (hM : ∀ i j : Fin k, IsMixedRect (orderedAdj G π)
      (R.b i.castSucc) (R.b i.succ) (C.b j.castSucc) (C.b j.succ)) :
    ∀ i j : Fin k, IsMixedRect (orderedAdj G π) (C.b i.castSucc) (C.b i.succ) (R.b j.castSucc) (R.b j.succ) :=
  fun i j => let ⟨⟨row, c1, c2, ha, hb, hc1, hd, he, hf, h1⟩, ⟨col, r1, r2, ga, gb, gc, gd, ge, gf, h2⟩⟩ := hM j i
  ⟨⟨col, r1, r2, ga, gb, gc, gd, ge, gf, by rwa [rr G π col r1, rr G π col r2]⟩,
    ⟨row, c1, c2, ha, hb, hc1, hd, he, hf, by rwa [rr G π c1 row, rr G π c2 row]⟩⟩
/-- **BKTW '22 Forward Direction:** Any graph of twin-width at most `d` admits a vertex ordering
whose ordered adjacency matrix has no `(2 * d + 4)`-mixed minor. -/
theorem hasTwinWidthLe_implies_mixedMinorFree {n d : Nat} (G : SimpleGraphSpec n) (htww : HasTwinWidthLe G d) :
    ∃ π : PermFin n, MixedMinorFree (orderedAdj G π) n n (2 * d + 4) := by
  by_cases hn0 : n = 0
  · subst hn0; refine ⟨PermFin.id 0, fun ⟨R, _, _⟩ => ?_⟩
    have h0 := R.strict ⟨0, by omega⟩; have h1 := rf R 1 (2 * d + 4) (by omega) (jF _) (by omega)
    have hb0 : R.b ⟨0, by omega⟩ = 0 := R.b0; have hbk : R.b ⟨2 * d + 4, by omega⟩ = 0 := R.bk
    change R.b ⟨0, by omega⟩ < R.b ⟨1, by omega⟩ at h0; omega
  · rcases htww with ⟨seq, hwidth⟩; let est := r5 G (initTrigraph n) (fun x => [x])
    have hlen_valid := rB G (initTrigraph n) (fun x => [x]) seq.steps (qn G) (r9 n) seq.valid
    have hpos_final : ∃ r : Fin n, (est seq.steps).1.alive r = true := by
      rw [r6 G _ _ _ 0]; exact rC G (initTrigraph n) seq.steps 0 ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, rfl⟩ rfl seq.valid
    rcases hpos_final with ⟨rFinal, hrFinal⟩; let L := (est seq.steps).2 rFinal
    have hL_nd : L.Nodup := hlen_valid.2.nodup rFinal
    have hL_mem : ∀ x : Fin n, x ∈ L := fun x => by
      rw [hlen_valid.2.mem_iff_rep x rFinal hrFinal]; have hal := qp hlen_valid.1 x
      have hcnt : ((finRange n).filter (est seq.steps).1.alive).length ≤ 1 := by
        have h0 := (qe G (initTrigraph n) seq.steps 0 seq.valid).2
        dsimp only [est]; rwa [jN, ← r6 G (initTrigraph n) (fun x => [x]) seq.steps 0] at h0
      dsimp only [est] at hcnt; by_contra hne; have h2 := qu hne (jP _) (jP _) hal hrFinal; rw [jN] at h2; omega
    have hL_len : L.length = n := r3 L hL_nd hL_mem; let π := rz L hL_nd hL_len hL_mem; refine ⟨π, fun ⟨R, C, hM⟩ => ?_⟩
    let partCovers (st : kTS n) (w : Fin n) (a b : Nat) : Prop := ∀ i : Nat, (hi : i < n) → a ≤ i → i < b → st.rep
      (L[i]'(by rw [hL_len]; exact hi)) = w
    let someHit (t : Nat) : Prop := let st := (est (seq.steps.take t)).1
      (∃ i : Fin (2 * d + 4), ∃ w : Fin n, st.alive w = true ∧ partCovers st w (R.b i.castSucc) (R.b i.succ)) ∨
        (∃ j : Fin (2 * d + 4), ∃ w : Fin n, st.alive w = true ∧ partCovers st w (C.b j.castSucc) (C.b j.succ))
    have hzero : ¬ someHit 0 := by
      have hbad : ∀ (D0 : kID n (2 * d + 4)) (k0 : Fin (2 * d + 4)) (w : Fin n), D0.b k0.castSucc + 2 ≤ D0.b k0.succ → ¬
        partCovers (est (seq.steps.take 0)).1 w (D0.b k0.castSucc) (D0.b k0.succ) := fun D0 k0 w hsz hcov => by
        have hden := rh D0 k0.succ; have h1 := hcov (D0.b k0.castSucc) (by omega) (jF _) (by omega)
        have h2 := hcov (D0.b k0.castSucc + 1) (by omega) (by omega) (by omega)
        simp only [take_zero, est, r5, initTrigraph] at h1 h2
        exact absurd ((List.Nodup.get_inj_iff hL_nd).mp (h1.trans h2.symm)) (by simp)
      rintro (⟨i, w, _, hcov⟩ | ⟨j, w, _, hcov⟩) <;>
        [exact hbad R i w (isMixedRect_size_ge_two (hM i ⟨0, by omega⟩)).1 hcov; exact hbad C j w
          (isMixedRect_size_ge_two (hM ⟨0, by omega⟩ j)).2 hcov]
    have hfinal : someHit seq.steps.length := by
      left; refine ⟨⟨0, by omega⟩, rFinal, by simpa [take_length] using hrFinal, fun i hi _ _ => ?_⟩
      simp only [take_length]
      exact (hlen_valid.2.mem_iff_rep _ rFinal hrFinal).mp (hL_mem (L[i]'(by rw [hL_len]; exact hi)))
    set t := rI someHit 0 seq.steps.length
    obtain ⟨ht_lt, ht_not, ht_yes⟩ := rJ someHit 0 seq.steps.length hzero (jG _) hfinal
    obtain ⟨hinv_t, htinv_t, _, hstep_t⟩ := rL G (initTrigraph n) (fun x => [x]) seq.steps t (qn G) (r9 n) seq.valid
    obtain ⟨hinv_t1, htinv_t1, hdrop_t1, _⟩ := rL G (initTrigraph n) (fun x => [x]) seq.steps (t + 1) (qn G) (r9 n)
      seq.valid
    obtain ⟨hu, hv, huv, heq_step⟩ := hstep_t ht_lt; let res_t := est (seq.steps.take t)
    let res_t1 := est (seq.steps.take (t + 1)); let u := (seq.steps[t]'ht_lt).1; let v := (seq.steps[t]'ht_lt).2
    have hst' : res_t1.1 = stepTrigraph G res_t.1 (u, v) := congrArg Prod.fst heq_step
    have htree' : res_t1.2 = r4 res_t.2 res_t.1 (u, v) := congrArg Prod.snd heq_step
    have hdeg_le : redDeg res_t1.1 u ≤ d := by
      have h1 := rE G (initTrigraph n) seq.steps 0 (t + 1) (Nat.le_of_eq (rD n)) ht_lt
      rw [← r6 G _ _ _ 0] at h1; exact jA (qj res_t1.1 u) (jA h1 hwidth)
    have hslice_other : ∀ w : Fin n, res_t1.1.alive w = true → ∃ pref suff, L = pref ++ res_t1.2 w ++ suff := fun w
      hw => by
      have hsplit : est seq.steps = r5 G res_t1.1 res_t1.2 (seq.steps.drop (t + 1)) := by
        dsimp only [est]; have happ := (List.take_append_drop (t + 1) seq.steps).symm; conv_lhs => rw [happ, r7]
      have hct := rF G res_t1.1 res_t1.2 (seq.steps.drop (t + 1)) hinv_t1 htinv_t1 hdrop_t1 rFinal (hsplit ▸ hrFinal) w
        hw; rwa [← hsplit] at hct
    have hc : (res_t.1.ok && res_t.1.alive u && res_t.1.alive v && u != v) = true := qq hinv_t.ok_true hu hv huv
    have hnoR : ∀ i : Fin (2 * d + 4), ∀ w : Fin n, res_t.1.alive w = true → ¬ partCovers res_t.1 w (R.b i.castSucc)
      (R.b i.succ) := fun i w hw hcov => ht_not (Or.inl ⟨i, w, hw, hcov⟩)
    have hnoC : ∀ j : Fin (2 * d + 4), ∀ w : Fin n, res_t.1.alive w = true → ¬ partCovers res_t.1 w (C.b j.castSucc)
      (C.b j.succ) := fun j w hw hcov => ht_not (Or.inr ⟨j, w, hw, hcov⟩)
    have hnew_part_only : ∀ (a b : Nat) (w : Fin n), (∀ w0 : Fin n, res_t.1.alive w0 = true → ¬ partCovers res_t.1 w0 a
      b) →
        res_t1.1.alive w = true → partCovers res_t1.1 w a b → w = u := fun a b w hno hw' hcov => by
      by_contra hne; have hw0 : res_t.1.alive w = true := by
        rw [hst', qb G hc] at hw'; exact (and_eq_true _ _ |>.mp hw').1
      apply hno w hw0; intro i hi hai hbi; have hcov' := hcov i hi hai hbi; rw [hst', qc G hc] at hcov'
      dsimp only at hcov'
      by_cases hrv : res_t.1.rep (L[i]'(by rw [hL_len]; exact hi)) = v <;> [exact absurd
        (by simpa [hrv] using hcov'.symm) hne; simpa [kA hrv] using hcov']
    rcases ht_yes with ⟨i0, w, hw', hcov⟩ | ⟨j0, w, hw', hcov⟩
    · obtain rfl := hnew_part_only (R.b i0.castSucc) (R.b i0.succ) w (hnoR i0) hw' hcov
      exact rM G L hL_nd hL_len hL_mem res_t.1 res_t1.1 res_t.2 res_t1.2 u v hu hv huv hinv_t htinv_t hst' htree'
        hinv_t1 htinv_t1 hdeg_le hslice_other R C hM hnoC i0 hcov
    · obtain rfl := hnew_part_only (C.b j0.castSucc) (C.b j0.succ) w (hnoC j0) hw' hcov
      exact rM G L hL_nd hL_len hL_mem res_t.1 res_t1.1 res_t.2 res_t1.2 u v hu hv huv hinv_t htinv_t hst' htree'
        hinv_t1 htinv_t1 hdeg_le hslice_other C R (rN G π hM) hnoR j0 hcov
private theorem rO {n : Nat} (G : kSG n) (π : PermFin n) (d : Nat)
    (h : HasTwinWidthLe (inducedSubgraph G π.toFun) d) : HasTwinWidthLe G d := by
  have hsub := hasTwinWidthLe_inducedSubgraph (inducedSubgraph G π.toFun) π.invFun
    (fun a b hab => by have := congrArg π.toFun hab; simpa [π.right_inv] using this) d h
  have heq : inducedSubgraph (inducedSubgraph G π.toFun) π.invFun = G := by
    cases G; dsimp only [inducedSubgraph]; congr 1; funext u v; simp [π.right_inv]
  rwa [heq] at hsub
private def rP (n : Nat) (alive : Fin n → Bool) (ok : Bool) : List (Fin n × Fin n) → Bool
  | [] => ok
  | (u, v) :: ps =>
      if ok && alive u && alive v && u != v then rP n (fun x => alive x && x != v) true ps else false
private theorem rQ {n : Nat} {alive : Fin n → Bool} {ok : Bool} {ps : List (Fin n × Fin n)}
    (h : rP n alive ok ps = true) : ok = true := by
  cases ps with
  | nil => simpa [rP] using h
  | cons p _ =>
      rcases p with ⟨u, v⟩; simp only [rP] at h; split at h <;> [rename_i hc; contradiction]
      simp only [and_eq_true] at hc; exact hc.1.1.1
private theorem rR {n : Nat} (G : kSG n) (st : kTS n)
    (ps qs : List (Fin n × Fin n)) (acc : Nat) : rP n st.alive st.ok (ps ++ qs) = true ↔
      rP n st.alive st.ok ps = true ∧
        let st1 := (evalTraceAux G st ps acc).1; rP n st1.alive st1.ok qs = true := by
  induction ps generalizing st acc with
  | nil => simp only [List.nil_append, rP, evalTraceAux]; exact ⟨fun h => ⟨rQ h, h⟩,
    fun h => h.2⟩
  | cons p _ ih =>
      rcases p with ⟨u, v⟩; dsimp only [List.cons_append, rP, evalTraceAux]
      by_cases hc : (st.ok && st.alive u && st.alive v && u != v) = true
      · simp only [hc, ↓reduceIte]
        have ih' := ih (stepTrigraph G st (u, v)) (Nat.max acc (trigraphMaxRedDeg (stepTrigraph G st (u, v))))
        rw [qb G hc, qa G hc] at ih'; exact ih'
      · simp [jS.mpr hc]
private theorem rS {n : Nat} (G : kSG n) (st : kTS n)
    (ps : List (Fin n × Fin n)) (acc : Nat) (hpre : rP n st.alive st.ok ps = true)
    (hdone : (evalTraceAux G st ps acc).1.ok = true ∧
      (finRange n).countP (evalTraceAux G st ps acc).1.alive ≤ 1) :
    validMergeState n st.alive st.ok ps = true := by
  induction ps generalizing st acc with
  | nil => simp only [evalTraceAux] at hdone; simp [validMergeState, hdone.1, hdone.2]
  | cons p ps ih =>
      rcases p with ⟨u, v⟩; simp only [rP] at hpre; by_cases hc : (st.ok && st.alive u && st.alive v && u != v) = true
      · simp only [hc, ↓reduceIte] at hpre; simp only [validMergeState, hc, ↓reduceIte]
        have hpre' : rP n (stepTrigraph G st (u, v)).alive (stepTrigraph G st (u, v)).ok ps = true := by
          rw [qb G hc, qa G hc]; exact hpre
        simpa [qb G hc, qa G hc] using ih (stepTrigraph G st (u, v)) _ hpre' hdone
      · simp [jS.mpr hc] at hpre
private theorem rT {n : Nat} (G : kSG n) (st : kTS n) (ps qs : List (Fin n × Fin n)) (acc : Nat) :
    evalTraceAux G st (ps ++ qs) acc = let res := evalTraceAux G st ps acc; evalTraceAux G res.1 qs res.2 := by
  induction ps generalizing st acc with | nil => rfl | cons _ _ ih => exact ih _ _
private structure rU {n : Nat} (G : kSG n) (d : Nat) (st st' : kTS n) : Prop where
  ex : ∃ ps : List (Fin n × Fin n), rP n st.alive st.ok ps = true ∧
    (∀ acc, (evalTraceAux G st ps acc).1 = st' ∧ (acc ≤ d → (evalTraceAux G st ps acc).2 ≤ d))
private theorem rU.refl {n : Nat} {G : kSG n} {d : Nat} (st : kTS n)
    (hok : st.ok = true) : rU G d st st := ⟨[], hok, fun _ => ⟨rfl, id⟩⟩
private theorem rU.step {n : Nat} {G : kSG n} {d : Nat} {st : kTS n} {u v : Fin n}
    (hc : (st.ok && st.alive u && st.alive v && u != v) = true)
    (hdeg : trigraphMaxRedDeg (stepTrigraph G st (u, v)) ≤ d) : rU G d st (stepTrigraph G st (u, v)) :=
  ⟨[(u, v)], by simp [rP, hc], fun _ =>
    ⟨rfl, fun h => by simp only [evalTraceAux]; exact Nat.max_le.mpr ⟨h, hdeg⟩⟩⟩
private theorem rU.trans {n : Nat} {G : kSG n} {d : Nat} {st1 st2 st3 : kTS n}
    (h1 : rU G d st1 st2) (h2 : rU G d st2 st3) : rU G d st1 st3 := by
  rcases h1 with ⟨ps1, hp1, he1⟩; rcases h2 with ⟨ps2, hp2, he2⟩
  refine ⟨ps1 ++ ps2, (rR G st1 ps1 ps2 0).mpr ⟨hp1, by
    have hst2 := (he1 0).1; dsimp only; rw [hst2]; exact hp2⟩, fun acc => ?_⟩
  have h1' := he1 acc; have h2' := he2 (evalTraceAux G st1 ps1 acc).2
  rw [rT]; dsimp only; rw [h1'.1]; exact ⟨h2'.1, fun hacc => h2'.2 (h1'.2 hacc)⟩
private theorem rU.finish {n : Nat} {G : kSG n} {d : Nat} {st : kTS n}
    (hg : rU G d (initTrigraph n) st) (hdone : st.ok = true ∧ (finRange n).countP st.alive ≤ 1) :
    HasTwinWidthLe G d := by
  rcases hg with ⟨ps, hpre, he⟩; have he0 := he 0
  exact ⟨⟨ps, rS G (initTrigraph n) ps 0 hpre (by rwa [he0.1])⟩, he0.2 (jG _)⟩
private theorem rV {n : Nat} (st : kTS n) (hz : ∀ x y, st.red x y = false) : trigraphMaxRedDeg st = 0 := by
  dsimp only [trigraphMaxRedDeg]
  have hr : ∀ u, redDeg st u = 0 := fun u => by dsimp only [redDeg]; split <;> [simp [hz]; rfl]
  have go : ∀ (l : List (Fin n)) (a : Nat), a = 0 → l.foldl (fun acc u => Nat.max acc (redDeg st u)) a = 0 := by
    intro l a ha; induction l generalizing a with
    | nil => exact ha | cons x _ ih => simp only [List.foldl_cons]; exact ih _ (by simp [ha, hr x])
  exact go (finRange n) 0 rfl
private theorem rW {n d : Nat} (G0 : kSG n) (P : kTS n → Prop)
    (hP_step : ∀ st1 r0 v, P st1 → st1.ok = true → st1.alive r0 = true → st1.alive v = true → r0 ≠ v →
      P (stepTrigraph G0 st1 (r0, v)) ∧ trigraphMaxRedDeg (stepTrigraph G0 st1 (r0, v)) ≤ d)
    (r0 : Fin n) : ∀ (ys : List (Fin n)) (st : kTS n), qm G0 st → P st →
      st.alive r0 = true → ys.Nodup → r0 ∉ ys → (∀ w, st.alive w = true → w = r0 ∨ w ∈ ys) →
      (∀ y ∈ ys, st.alive y = true) →
      ∃ st', rU G0 d st st' ∧ st'.ok = true ∧ (finRange n).countP st'.alive ≤ 1 := by
  intro ys; induction ys with
  | nil => intro st hinv _ _ _ _ hcov _; refine ⟨st, rU.refl st hinv.ok_true, hinv.ok_true,
      qt (jQ n) fun x _ y _ hx hy => by
        rcases hcov x hx with rfl | hb <;> rcases hcov y hy with rfl | hb' <;> simp at *⟩
  | cons v vs ih =>
      intro st hinv hP har0 hnd hnr0 hcov hmem; rw [nodup_cons] at hnd
      have hv := hmem v mem_cons_self; have hrv : r0 ≠ v := fun heq => hnr0 (heq ▸ mem_cons_self)
      have hc := qq hinv.ok_true har0 hv hrv; let st1 := stepTrigraph G0 st (r0, v)
      obtain ⟨hP1, hdeg1⟩ := hP_step st r0 v hP hinv.ok_true har0 hv hrv; have hal1 := qb G0 hc
      obtain ⟨st', hg', hok', hcnt'⟩ := ih st1 (qz G0 hinv har0 hv hrv) hP1 (by rw [hal1]; simp [har0, hrv])
        hnd.2 (fun hm => hnr0 (mem_cons_of_mem _ hm))
        (fun w hw => by rw [hal1] at hw; simp only [and_eq_true, jV, ne_eq] at hw
                        exact (hcov w hw.1).elim Or.inl fun hm => Or.inr ((mem_cons.mp hm).elim (fun h => absurd h hw.2)
                          id))
        (fun y hy => by
          rw [hal1]; simp only [and_eq_true, jV, ne_eq]; exact ⟨hmem y (mem_cons_of_mem _ hy), fun h => hnd.1 (h ▸ hy)⟩)
      exact ⟨st', (rU.step hc hdeg1).trans hg', hok', hcnt'⟩
private theorem rX {n : Nat} (G0 : kSG n) (h0 : ∀ a b : Fin n, G0.adj a b = false) (d : Nat) : HasTwinWidthLe G0 d := by
  by_cases hn1 : n ≤ 1
  · exact (rU.refl (G := G0) (d := d) (initTrigraph n) rfl).finish
      ⟨rfl, jA List.countP_le_length (by rw [length_finRange]; exact hn1)⟩
  · have hn2 : 2 ≤ n := (by omega); let r0 : Fin n := ⟨0, by omega⟩
    let xs : List (Fin n) := (finRange (n - 1)).map (fun i => ⟨i.val + 1, by omega⟩)
    have hxs_nd : xs.Nodup := (jQ (n - 1)).map fun a b h => Fin.ext
      (by have := congrArg Fin.val h; dsimp at this; omega)
    have hxs_r0 : r0 ∉ xs := fun hm => by
      obtain ⟨i, _, hi⟩ := mem_map.mp hm; have := congrArg Fin.val hi; dsimp [r0] at this; omega
    obtain ⟨st', hg', hok', hcnt'⟩ := rW (d := d) G0 (fun st1 => ∀ x y, st1.red x y = false)
      (fun st1 a b hred hok ha hb hab => by
        have hc := qq hok ha hb hab
        have hred1 : ∀ x y, (stepTrigraph G0 st1 (a, b)).red x y = false := fun x y => by
          dsimp only [stepTrigraph]; simp only [hc, Bool.not_true, false_eq_true, ↓reduceIte]
          split <;> [simp [hred, h0]; split <;> [simp [hred, h0]; exact hred x y]]
        exact ⟨hred1, by rw [rV _ hred1]; exact jG d⟩)
      r0 xs (initTrigraph n) (qn G0) (fun _ _ => rfl) rfl hxs_nd hxs_r0
      (fun w _ => if hw : w = r0 then Or.inl hw else Or.inr (mem_map.mpr
        ⟨⟨w.val - 1, by have : w.val ≠ 0 := fun h => hw (Fin.ext h); omega⟩, jP _,
          Fin.ext (by dsimp; have : w.val ≠ 0 := fun h => hw (Fin.ext h); omega)⟩))
      (fun _ _ => rfl)
    exact hg'.finish ⟨hok', hcnt'⟩
private theorem rY {n : Nat} (G : kSG n)
    (π : PermFin n) (hfree : MixedMinorFree (orderedAdj G π) n n 1) : HasTwinWidthLe G 0 := by
  let Gπ := inducedSubgraph G π.toFun; have hadj0 : ∀ a b : Fin n, Gπ.adj a b = false := by
    intro a b; by_contra hne; have htrue : Gπ.adj a b = true := Bool.eq_true_of_not_eq_false hne
    have hab : a ≠ b := fun heq => by subst heq; simp [Gπ.irrefl a] at htrue
    have hnpos : 0 < n := Nat.lt_of_le_of_lt (jG _) a.isLt; let D1 : kID n 1 :=
      { b := fun i => if i.val = 0 then 0 else n
        b0 := rfl
        bk := rfl
        strict := fun i => by fin_cases i; exact hnpos }
    apply hfree; refine ⟨D1, D1, fun i j => ?_⟩; fin_cases i; fin_cases j; dsimp only [D1, IsMixedRect]
    have ha0 : orderedAdj G π a.val a.val = false := rt G π a.val
    have hb0 : orderedAdj G π b.val b.val = false := rt G π b.val
    have hab' : orderedAdj G π a.val b.val = true :=  (by simpa [orderedAdj, inducedSubgraph, Gπ] using htrue)
    exact ⟨⟨a.val, a.val, b.val, jG _, a.isLt, jG _, a.isLt, jG _, b.isLt,
        by rw [ha0, hab']; decide⟩,
      ⟨b.val, a.val, b.val, jG _, b.isLt, jG _, a.isLt, jG _, b.isLt,
        by rw [hab', hb0]; decide⟩⟩
  exact rO G π 0 (rX Gπ hadj0 0)
/-- Extremal Marcus–Tardos block parameter `mtConst (k * k)` used in the `BKTW '22` converse. -/
def bridgeC (k : Nat) : Nat := mtConst (k * k)
/-- Bit-width of contraction-equivalence signatures inside good interval pairs (`k ≥ 2`). -/
def bridgeS (k : Nat) : Nat := 60 * bridgeC k * k + 4
/-- Maximum number of live parts per interval bucket (`2 ^ bridgeS k`). -/
def bridgeB (k : Nat) : Nat := 2 ^ bridgeS k
/-- Maximum number of pairs invalidated per high-in-dirty part. -/
def bridgeKvc (k : Nat) : Nat := 1 + 18 * bridgeC k + k * (bridgeB k) ^ (2 * k)
/-- Explicit twin-width upper bound guaranteed for every `k`-mixed-minor-free graph (`k ≥ 2`). -/
def bridgeDin (k : Nat) : Nat := 8000 * bridgeC k * (bridgeB k) ^ 3 * bridgeKvc k
/-- Explicit `BKTW '22` upper bound on graph twin-width from `k`-mixed-minor freeness (`0` for `k ≤ 1`). -/
def mixedMinorTwwBound (k : Nat) : Nat := if k ≤ 1 then 0 else bridgeDin k
private theorem rZ {k : Nat} (hk : 2 ≤ k) : 32 ≤ bridgeC k := by
  have hk2 : 4 ≤ k * k := jA (by decide) (Nat.mul_le_mul hk hk)
  have hcp := chooseNat_pos ((k * k) ^ 2) (k * k) (by rw [Nat.pow_two]; exact Nat.le_mul_self _)
  have hpow : 16 ≤ (k * k) ^ 4 := jA (by decide) (Nat.pow_le_pow_left hk2 4)
  dsimp only [bridgeC, mtConst]; have hm := Nat.mul_le_mul (jD 2 hpow) hcp; omega
private theorem va (k : Nat) : 16 ≤ bridgeB k :=
  jA (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by dsimp [bridgeS]; omega))
private theorem vb {k : Nat} (hk : 2 ≤ k) :
    bridgeDin k / 2 + 36 * bridgeC k * bridgeB k + 4 * bridgeB k ≤ bridgeDin k := by
  have hC := rZ hk; have hB := va k; have hK : 1 ≤ bridgeKvc k :=  (by dsimp [bridgeKvc]; omega)
  have hB2 : 256 ≤ (bridgeB k) ^ 2 :=  (by rw [Nat.pow_two]; exact jA (by decide) (Nat.mul_le_mul hB hB))
  have hB3 : 256 * bridgeB k ≤ (bridgeB k) ^ 3 :=  (by rw [Nat.pow_succ]; exact jC _ hB2)
  have hCB := Nat.mul_le_mul (jD (4000 * bridgeC k) hB3) hK
  have h2 : bridgeDin k = 2 * (4000 * bridgeC k * (bridgeB k) ^ 3 * bridgeKvc k) := by
    dsimp only [bridgeDin]; rw [show (8000 : Nat) = 2 * 4000 from rfl]; ac_rfl
  have hmul : 4000 * bridgeC k * (256 * bridgeB k) * 1 = 1024000 * (bridgeC k * bridgeB k) :=  (by ac_rfl)
  have h36 : 36 * bridgeC k * bridgeB k = 36 * (bridgeC k * bridgeB k) := Nat.mul_assoc _ _ _
  have hB_le : bridgeB k ≤ bridgeC k * bridgeB k := Nat.le_mul_of_pos_left (bridgeB k) (by omega); omega
private def vc (n : Nat) : kID n n := ⟨fun i => i.val, rfl, rfl, fun i => jZ i.val⟩
private def vd {n q : Nat} (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q) : kID n (q - 1) where
  b i := if i.val ≤ 2 * a then D.b ⟨i.val, by omega⟩ else D.b ⟨i.val + 1, by omega⟩
  b0 := show D.b ⟨0, by omega⟩ = 0 by exact D.b0
  bk := by
    have hgt : ¬ (q - 1 ≤ 2 * a) :=  (by omega); simp only [hgt, ↓reduceIte]
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have heq : (⟨q - 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨q, jZ q⟩ := Fin.ext hq1; rw [heq, D.bk]
  strict i := by
    have hi := i.isLt; simp only [val_castSucc, val_succ]; split <;> split
    · exact D.strict ⟨i.val, by omega⟩
    · next h1 h2 =>
        have hi_eq : i.val = 2 * a :=  (by omega); have hi2 : i.val + 1 + 1 = 2 * a + 2 :=  (by omega)
        have heq1 : (⟨i.val, by omega⟩ : Fin (q + 1)) = ⟨2 * a, by omega⟩ := Fin.ext hi_eq
        have heq2 : (⟨i.val + 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨2 * a + 2, by omega⟩ := Fin.ext hi2
        change D.b ⟨i.val, _⟩ < D.b ⟨i.val + 1 + 1, _⟩; rw [heq1, heq2]
        exact Nat.lt_trans (D.strict ⟨2 * a, by omega⟩) (D.strict ⟨2 * a + 1, by omega⟩)
    · next h1 h2 => exfalso; omega
    · exact D.strict ⟨i.val + 1, by omega⟩
private def ve {n q : Nat} (D : kID n q) (_hq : 2 ≤ q) : kID n (q - q / 2) where
  b i := D.b ⟨Nat.min (2 * i.val) q, jX (jY _ _)⟩
  b0 :=  (by simp only [Nat.mul_zero, Nat.zero_min]; exact D.b0)
  bk := by
    have heq : (⟨Nat.min (2 * (q - q / 2)) q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨q, jZ q⟩ := Fin.ext (Nat.min_eq_right (by omega))
    rw [heq, D.bk]
  strict i := by
    have hi := i.isLt; simp only [val_castSucc, val_succ]; have hi_lt : 2 * i.val < q :=  (by omega)
    have heq1 : (⟨Nat.min (2 * i.val) q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨2 * i.val, by omega⟩ := Fin.ext (Nat.min_eq_left (jE hi_lt))
    rw [heq1]; exact jB (D.strict ⟨2 * i.val, hi_lt⟩)
      (rg D (a := ⟨2 * i.val + 1, by omega⟩)
        (b := ⟨Nat.min (2 * (i.val + 1)) q, jX (jY _ _)⟩)
        (by simp only [Nat.min_def]; split <;> omega))
private def vf {n q : Nat} (D : kID n q) (hq : 2 ≤ q) : kID n (q / 2 + 1) where
  b i := if i.val = 0 then 0 else D.b ⟨Nat.min (2 * i.val - 1) q, jX (jY _ _)⟩
  b0 :=  (by simp)
  bk := by
    have hne : q / 2 + 1 ≠ 0 :=  (by omega); simp only [hne, ↓reduceIte]
    have heq : (⟨Nat.min (2 * (q / 2 + 1) - 1) q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨q, jZ q⟩ := Fin.ext (Nat.min_eq_right (by omega))
    rw [heq, D.bk]
  strict i := by
    have hi := i.isLt; simp only [val_castSucc, val_succ]; split
    · next hi0 =>
        simp only [show i.val + 1 ≠ 0 by omega, ↓reduceIte]
        have hfin : (⟨Nat.min (2 * (i.val + 1) - 1) q, jX (jY _ _)⟩ : Fin (q + 1)) =
            ⟨1, by omega⟩ := Fin.ext (by rw [hi0]; exact Nat.min_eq_left (by omega))
        rw [hfin, ← D.b0]; exact D.strict ⟨0, by omega⟩
    · next hi0 =>
        simp only [show i.val + 1 ≠ 0 by omega, ↓reduceIte]; have hi_lt : 2 * i.val - 1 < q :=  (by omega)
        have heq1 : (⟨Nat.min (2 * i.val - 1) q, jX (jY _ _)⟩ : Fin (q + 1)) =
            ⟨2 * i.val - 1, by omega⟩ := Fin.ext (Nat.min_eq_left (jE hi_lt))
        rw [heq1]; exact jB (D.strict ⟨2 * i.val - 1, hi_lt⟩)
          (rg D (a := ⟨2 * i.val - 1 + 1, by omega⟩)
            (b := ⟨Nat.min (2 * (i.val + 1) - 1) q, jX (jY _ _)⟩)
            (by simp only [Nat.min_def]; split <;> omega))
private def vg {n q : Nat} (D : kID n q) (a : Fin q) (x : Fin n) : Bool :=
  decide (D.b a.castSucc ≤ x.val && x.val < D.b a.succ)
private theorem vh {n q : Nat} {D : kID n q} {a : Fin q} {w : Fin n}
    (h : vg D a w = true) : D.b a.castSucc ≤ w.val ∧ w.val < D.b a.succ := by simpa only [vg, jM, and_eq_true] using h
private theorem vj {n q : Nat} (D : kID n q) {a b : Fin q} {x : Fin n}
    (hab : a ≠ b) (ha : vg D a x = true) : vg D b x = false := by
  simp only [vg, jM, decide_eq_false_iff_not, and_eq_true] at ha ⊢
  intro hb; rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
  { have := rg D (show a.succ.val ≤ b.castSucc.val by dsimp [Fin.succ, Fin.castSucc]; omega); omega }
  { exact hab (Fin.ext heq) }
  { have := rg D (show b.succ.val ≤ a.castSucc.val by dsimp [Fin.succ, Fin.castSucc]; omega); omega }
private theorem vk {n q : Nat} (D : kID n q) (x : Fin n) : ∃ a : Fin q, vg D a x = true := by
  let P (i : Nat) : Prop := i ≤ q ∧ x.val < D.b ⟨Nat.min i q, jX (jY _ _)⟩
  let _ : DecidablePred P := Classical.decPred _; have h0 : ¬ P 0 := fun h => by
    have hb : (⟨Nat.min 0 q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨0, Nat.zero_lt_succ q⟩ := Fin.ext (Nat.zero_min _)
    have h2 := h.2; rw [hb, D.b0] at h2; omega
  have hq_pos : 0 < q := by
    by_contra hq0; have hqz : q = 0 :=  (by omega)
    subst hqz; have h1 := D.b0; have h2 := D.bk; have h3 := x.isLt; omega
  have hq : P q := ⟨jF _, by
    have hb : (⟨Nat.min q q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨q, jZ q⟩ := Fin.ext (Nat.min_self q)
    rw [hb, D.bk]; exact x.isLt⟩
  obtain ⟨ha_lt, ha_not, ha_succ⟩ := rJ P 0 q h0 (jG _) hq; let a := rI P 0 q
  refine ⟨⟨a, ha_lt⟩, decide_eq_true (and_eq_true _ _ |>.mpr ⟨decide_eq_true ?_, decide_eq_true ?_⟩)⟩
  · by_contra hgt; apply ha_not; exact ⟨jE ha_lt, by
      have hb : (⟨Nat.min a q, jX (jY _ _)⟩ : Fin (q + 1)) =
          ⟨a, Nat.lt_succ_of_lt ha_lt⟩ := Fin.ext (Nat.min_eq_left (jE ha_lt))
      rw [hb]; exact Nat.lt_of_not_le hgt⟩
  · have hb : (⟨Nat.min (a + 1) q, jX (jY _ _)⟩ : Fin (q + 1)) =
        ⟨a + 1, Nat.succ_lt_succ ha_lt⟩ := Fin.ext (Nat.min_eq_left ha_lt)
    have h2 := ha_succ.2; rwa [hb] at h2
private def vm {n q : Nat} (D : kID n q) (st : kTS n) (a : Fin q) : List (Fin n) :=
  (finRange n).filter (fun w => st.alive w && vg D a w)
private def vn {n : Nat} (G0 : kSG n) (st : kTS n) (c0 c1 : Nat) (u : Fin n) : Bool :=
  (List.range (c1 - c0)).any fun dc => (finRange n).any fun x1 => (finRange n).any fun x2 =>
    st.rep x1 == u && st.rep x2 == u &&
      if hc : c0 + dc < n then G0.adj x1 ⟨c0 + dc, hc⟩ != G0.adj x2 ⟨c0 + dc, hc⟩ else false
private theorem vp {n : Nat} (G0 : kSG n) (st : kTS n)
    (c0 c1 : Nat) (hc1 : c1 ≤ n) (u : Fin n) : vn G0 st c0 c1 u = true ↔
      ∃ (c : Nat) (hc : c < n), c0 ≤ c ∧ c < c1 ∧
        ∃ x1 x2 : Fin n, st.rep x1 = u ∧ st.rep x2 = u ∧ G0.adj x1 ⟨c, hc⟩ ≠ G0.adj x2 ⟨c, hc⟩ := by
  dsimp only [vn]; constructor
  · intro h; simp only [any_eq_true, mem_range, jP, true_and] at h
    rcases h with ⟨dc, hdc, x1, x2, hrest⟩; simp only [and_eq_true, jU] at hrest
    rcases hrest with ⟨⟨h1, h2⟩, hdif⟩; have hc : c0 + dc < n :=  (by omega)
    simp only [hc, ↓reduceDIte, jV, ne_eq] at hdif; exact ⟨c0 + dc, hc, by omega, by omega, x1, x2, h1, h2, hdif⟩
  · rintro ⟨c, hc, hc0, hclt, x1, x2, h1, h2, hdif⟩
    simp only [any_eq_true, mem_range, jP, true_and]; refine ⟨c - c0, by omega, x1, x2, ?_⟩
    have hadd : c0 + (c - c0) = c := Nat.add_sub_cancel' hc0; have hc' : c0 + (c - c0) < n :=  (by omega)
    simp only [and_eq_true, jU, hc', ↓reduceDIte, jV, ne_eq]
    refine ⟨⟨h1, h2⟩, ?_⟩; have hfin : (⟨c0 + (c - c0), hc'⟩ : Fin n) = ⟨c, hc⟩ := Fin.ext hadd; rw [hfin]; exact hdif
private def vq {n : Nat} (G0 : kSG n) (st : kTS n) (u w : Fin n) : Bool :=
  (finRange n).any fun y => st.rep y == w && (finRange n).any fun x1 =>
    (finRange n).any fun x2 => st.rep x1 == u && st.rep x2 == u && (G0.adj x1 y != G0.adj x2 y)
private theorem vr {n : Nat} (G0 : kSG n) (st : kTS n) (u w : Fin n) : vq G0 st u w = true ↔
      ∃ x1 x2 y : Fin n, st.rep x1 = u ∧ st.rep x2 = u ∧ st.rep y = w ∧ G0.adj x1 y ≠ G0.adj x2 y := by
  dsimp only [vq]; constructor
  · intro h; simp only [any_eq_true, jP, true_and, and_eq_true,
      jU, jV, ne_eq] at h
    rcases h with ⟨y, hy, x1, x2, ⟨h1, h2⟩, hdif⟩; exact ⟨x1, x2, y, h1, h2, hy, hdif⟩
  · rintro ⟨x1, x2, y, h1, h2, hy, hdif⟩
    simp only [any_eq_true, jP, true_and, and_eq_true,
      jU, jV, ne_eq]; exact ⟨y, hy, x1, x2, ⟨h1, h2⟩, hdif⟩
private def vt {n q : Nat} (G0 : kSG n) (D : kID n q) (st : kTS n) (a : Fin q) (u : Fin n) : Nat :=
  (finRange q).countP (fun b => b != a && vn G0 st (D.b b.castSucc) (D.b b.succ) u)
private def vu {n q : Nat} (D : kID n q) (st : kTS n) (b : Fin q) (Q : Fin n) : Nat :=
  (finRange n).countP (fun P => st.alive P && !vg D b P && st.red P Q)
private structure vv {n : Nat} (G0 : kSG n) (M : Nat → Nat → Bool) (k : Nat)
    (st : kTS n) (q : Nat) (D : kID n q) : Prop where
  trigraph_ok : qm G0 st
  rep_bucket : ∀ (a : Fin q) (x : Fin n), vg D a (st.rep x) = vg D a x
  owner_nonempty : ∀ a : Fin q, vm D st a ≠ []
  owner_le_B : ∀ a : Fin q, (vm D st a).length ≤ bridgeB k
  nonMixed_clean : ∀ a b : Fin q, b ≠ a →
    ¬ IsMixedRect M (D.b a.castSucc) (D.b a.succ) (D.b b.castSucc) (D.b b.succ) →
    ∀ u ∈ vm D st a, vn G0 st (D.b b.castSucc) (D.b b.succ) u = false
  out_dirty_le : ∀ a : Fin q, ∀ u ∈ vm D st a, vt G0 D st a u ≤ 18 * bridgeC k
  in_dirty_le : ∀ b : Fin q, ∀ Q ∈ vm D st b, vu D st b Q ≤ bridgeDin k / 2 + 18 * bridgeC k * bridgeB k
private theorem vw {n : Nat} (G0 : kSG n) (M : Nat → Nat → Bool)
    {k : Nat} (_hk : 2 ≤ k) : vv G0 M k (initTrigraph n) n (vc n) := by
  have hd0 : ∀ (b : Fin n) (u : Fin n), vn G0 (initTrigraph n) ((vc n).b b.castSucc) ((vc n).b b.succ) u = false := fun
    b u => by
    by_contra ht
    obtain ⟨_, _, _, _, x1, x2, h1, h2, hd⟩ := (vp G0 (initTrigraph n) _ _ b.isLt u).mp (Bool.eq_true_of_not_eq_false
      ht)
    simp only [initTrigraph] at h1 h2; subst h1 h2; exact hd rfl
  refine ⟨qn G0, fun _ _ => rfl, fun a he => ?_, fun a => ?_, fun _ b _ _ u _ => hd0 b u, fun a u _ => ?_, fun _ _ _ =>
                              ?_⟩
  · have hm : ⟨a.val, a.isLt⟩ ∈ vm (vc n) (initTrigraph n) a := mem_filter.mpr ⟨jP _, by simp [initTrigraph, vg, vc]⟩
    rw [he] at hm; simp at hm
  · have hs : vm (vc n) (initTrigraph n) a ⊆ [⟨a.val, a.isLt⟩] := fun w hw => by
      have h1 := (mem_filter.mp hw).2; dsimp only [initTrigraph, vg, vc] at h1
      simp only [Bool.true_and, jM, and_eq_true, val_castSucc, val_succ] at h1
      simp [Fin.ext (by omega : w.val = a.val)]
    have h1 := ((jQ n).filter _).length_le_of_subset hs; have hB := va k; simp only [length_singleton] at h1
    dsimp only [vm]; omega
  { dsimp only [vt]; rw [List.countP_eq_zero.mpr fun b _ hb => by simp [hd0 b u] at hb]; exact jG _ }
  { dsimp only [vu]; rw [List.countP_eq_zero.mpr fun P _ hP => by simp [initTrigraph] at hP]; exact jG _ }
private theorem vx : ∀ (S : Nat) (L : List (List Bool)), L.Nodup → (∀ s ∈ L, s.length = S) → L.length ≤ 2 ^ S := by
  intro S; induction S with
  | zero => intro L hnd hlen; exact jA (hnd.length_le_of_subset fun s hs => by
      rw [List.mem_singleton]; exact List.length_eq_zero_iff.mp (hlen s hs)) (by simp)
  | succ S ih =>
      intro L hnd hlen; let p (b : Bool) : List Bool → Bool | x :: _ => x == b | [] => false
      have hndB : ∀ b, ((L.filter (p b)).map List.tail).Nodup := fun b => List.Nodup.map_on (fun a ha c hc hac => by
        have ha' := (mem_filter.mp ha).2; have hc' := (mem_filter.mp hc).2
        cases a with | nil => simp [p] at ha' | cons x _ => cases c with | nil => simp [p] at hc' | cons y _ =>
          simp only [p, jU] at ha' hc'; subst ha' hc'; simp at hac; subst hac; rfl) (hnd.filter _)
      have hlB : ∀ b, ((L.filter (p b)).map List.tail).length ≤ 2 ^ S := fun b => ih _ (hndB b) (fun t ht => by
        obtain ⟨s, hs, rfl⟩ := mem_map.mp ht; have hls := hlen s (mem_filter.mp hs).1
        cases s with | nil => simp at hls | cons _ _ => simp only [List.tail_cons, length_cons] at *; omega)
      have hsp := List.length_eq_countP_add_countP (p := p true) (l := L)
      have h0eq : (L.filter (p false)).length = L.countP (fun s => decide (¬ p true s = true)) := by
        rw [jN]; refine congrArg List.length (List.filter_congr fun s hs => ?_)
        have hls := hlen s hs; cases s with | nil => simp at hls | cons x _ => cases x <;> simp [p]
      have h1eq : (L.filter (p true)).length = L.countP (p true) := (jN).symm
      have hl1 := hlB true; have hl0 := hlB false; simp only [length_map] at hl1 hl0; rw [Nat.pow_succ]; omega
private def vy (len bound : Nat) : List (List Nat) :=
  match len with | 0 => [[]] | len' + 1 => (List.range bound).flatMap fun x => (vy len' bound).map (x :: ·)
private theorem vz (len bound : Nat) : (vy len bound).length = bound ^ len := by
  induction len with
  | zero => simp [vy]
  | succ len' ih =>
      dsimp only [vy]; have hflat : ∀ l : List Nat,
          (l.flatMap fun x => (vy len' bound).map (x :: ·)).length =
            l.length * (vy len' bound).length := fun l => by
        induction l with | nil => simp | cons _ _ ih2 =>
          simp only [flatMap_cons, length_append, length_map, length_cons, ih2, Nat.succ_mul]; omega
      rw [hflat (List.range bound), length_range, ih, Nat.pow_succ, Nat.mul_comm]
private theorem v0 (len bound : Nat) : ∀ t : List Nat, t ∈ vy len bound ↔ t.length = len ∧ ∀ x ∈ t, x < bound := by
  induction len with
  | zero =>
      intro t; simp only [vy, mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => h ▸ by simp, fun ⟨hlen, _⟩ => List.length_eq_zero_iff.mp hlen⟩
  | succ len' ih =>
      intro t; dsimp only [vy]; rw [mem_flatMap]; constructor
      · rintro ⟨x, hx, hm⟩; rw [mem_map] at hm; rcases hm with ⟨ts, hts, rfl⟩; rw [ih ts] at hts; rw [mem_range] at hx
        exact ⟨by simp [hts.1], fun y hy => (mem_cons.mp hy).elim (fun h => h ▸ hx) (hts.2 y)⟩
      · rintro ⟨hlen, hbd⟩; cases t with | nil => simp at hlen | cons x ts =>
          refine ⟨x, mem_range.mpr (hbd x mem_cons_self), mem_map.mpr ⟨ts, ?_, rfl⟩⟩
          exact (ih ts).mpr ⟨by simp at hlen; omega, fun y hy => hbd y (mem_cons_of_mem _ hy)⟩
private theorem v1 {α : Type} (l : List α) (p1 p2 : α → Bool) :
    l.countP (fun x => p1 x || p2 x) ≤ l.countP p1 + l.countP p2 := by
  induction l with | nil => simp | cons x _ ih => simp only [countP_cons]; cases p1 x <;> cases p2 x <;> simp <;>
    omega
private theorem v2 {α : Type} (l : List α) (p p1 p2 : α → Bool)
    (h : ∀ x ∈ l, p x = true → p1 x = true ∨ p2 x = true) : l.countP p ≤ l.countP p1 + l.countP p2 := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [countP_cons]; have h' := ih (fun y hy => h y (mem_cons_of_mem _ hy)); by_cases hp : p x = true
    · rcases h x mem_cons_self hp with h1 | h2 <;> [simp [hp, h1]; simp [hp, h2]] <;>
        cases p1 x <;> cases p2 x <;> simp <;> omega
    · simp only [jS.mpr hp, false_eq_true, ↓reduceIte, Nat.add_zero]; omega
private theorem v3 {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    xs.countP (fun a => ys.any (p a)) ≤ (ys.map fun b => xs.countP (fun a => p a b)).sum := by
  induction ys with | nil => simp | cons b bs ih =>
    simp only [List.any_cons, map_cons, sum_cons]; have h1 := v1 xs (fun a => p a b) (fun a => bs.any (p a)); omega
private theorem v4 {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum = (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp only [List.map_nil, List.sum_nil]
           exact (qT fun _ hx => by obtain ⟨_, _, rfl⟩ := mem_map.mp hx; rfl).symm
  | cons a _ ih =>
      simp only [map_cons, sum_cons, ih]; clear ih
      induction l2 with | nil => simp | cons _ _ ihb => simp only [map_cons, sum_cons]; omega
private theorem v5 (n : Nat) : (finRange n).Pairwise (fun x y : Fin n => x.val < y.val) := by
  rw [List.pairwise_iff_getElem]; intro i j _ hj hij; simp only [List.getElem_finRange]; exact hij
private theorem v6 {m : Nat} {l : List (Fin m)} (hpw : l.Pairwise (fun x y : Fin m => x.val < y.val)) :
    ∀ a b : Nat, (ha : a < l.length) → (hb : b < l.length) → a < b → l[a].val < l[b].val := fun a b ha hb hab => by
  have hlt := qY (List.pairwise_map.mpr (hpw.imp fun h => h)) a b (by simp [ha]) (by simp [hb]) hab
  simpa only [List.getElem_map] using hlt
private theorem v7 (m : Nat) (f : Nat → Nat) :
    ((finRange m).map fun i => f i.val).sum = ((List.range m).map f).sum := by
  have hmap : (finRange m).map Fin.val = List.range m := List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hmap, List.map_map]; rfl
private theorem v8 {m K : Nat} (f : Nat → Nat) (hm : m ≤ K) :
    ((List.range m).map f).sum ≤ ((List.range K).map f).sum := by
  rw [← Nat.add_sub_cancel' hm, List.range_add, List.map_append, List.sum_append]; omega
private theorem v9 {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.filter fun x => decide (c ≤ f x)).length * c ≤ (l.map f).sum := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [filter_cons, map_cons, sum_cons]; by_cases h : c ≤ f x
    { simp only [decide_eq_true h, ↓reduceIte, length_cons, Nat.succ_mul]; omega }
    { simp only [decide_eq_false h, false_eq_true, ↓reduceIte]; omega }
private theorem vA {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) : ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [filter_cons, map_cons, sum_cons]; by_cases h : p x = true
    { simp only [h, ↓reduceIte, map_cons, sum_cons]; omega }; { simp only [jS.mpr h, false_eq_true, ↓reduceIte]; omega }
private theorem vB {α : Type} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ l, c ≤ f x) :
    l.length * c ≤ (l.map f).sum := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [length_cons, map_cons, sum_cons, Nat.succ_mul]
    have := h x mem_cons_self; have := ih (fun y hy => h y (mem_cons_of_mem _ hy)); omega
private theorem vC {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [flatMap_cons, length_append, length_cons, Nat.succ_mul]
    have h1 := hB x mem_cons_self; have h2 := ih (fun y hy => hB y (mem_cons_of_mem _ hy)); omega
private theorem vD (q target : Nat) : (finRange q).countP (fun j => j.val == target) ≤ 1 :=
  qt (jQ q) fun _ _ _ _ h1 h2 =>
    Fin.ext ((jU.mp h1).trans (jU.mp h2).symm)
private theorem vE (q : Nat) (p : Nat → Bool) :
    (finRange q).countP (fun j => if 1 ≤ j.val then p (j.val - 1) else false) ≤ (List.range q).countP p := by
  have heq : (finRange q).countP (fun j => if 1 ≤ j.val then p (j.val - 1) else false) =
      (List.range q).countP (fun j => if 1 ≤ j then p (j - 1) else false) := by
    rw [← show (finRange q).map Fin.val = List.range q from
      List.ext_getElem (by simp) fun i _ _ => by simp, List.countP_map]; rfl
  rw [heq]; cases q with | zero => simp | succ q =>
    conv_lhs => rw [List.range_succ_eq_map, countP_cons, List.countP_map]
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, false_eq_true]
    have hfun : ((fun j => if 1 ≤ j then p (j - 1) else false) ∘ Nat.succ) = p := funext fun x => by simp
    rw [hfun, Nat.add_zero, range_succ, List.countP_append]; omega
private theorem vF {q p : Nat} (g : Fin q → Bool) (h : Fin p → Bool) (f : Fin q → Fin p)
    (hinj : ∀ x y : Fin q, g x = true → g y = true → f x = f y → x = y)
    (hmap : ∀ x : Fin q, g x = true → h (f x) = true) : (finRange q).countP g ≤ (finRange p).countP h := by
  rw [jN, jN]
  have hnd : (((finRange q).filter g).map f).Nodup := List.Nodup.map_on
    (fun x hx y hy hxy => hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy)
    ((jQ q).filter _)
  have hsub : ((finRange q).filter g).map f ⊆ (finRange p).filter h := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy; exact mem_filter.mpr ⟨jP _, hmap x (mem_filter.mp hx).2⟩
  simpa only [length_map] using hnd.length_le_of_subset hsub
private theorem vG {α : Type} (l : List α) (p1 p2 : α → Bool) :
    l.length ≤ l.countP p1 + l.countP p2 + l.countP (fun x => !p1 x && !p2 x) := by
  induction l with | nil => simp | cons x _ ih =>
    simp only [length_cons, countP_cons]; cases p1 x <;> cases p2 x <;> simp <;> omega
private theorem vH {α β : Type} (xs : List α) (f g : α → β) (h : xs.map f = xs.map g) :
    ∀ x ∈ xs, f x = g x := fun x hx => by
  induction xs with | nil => simp at hx | cons y ys ih =>
    simp only [map_cons, List.cons.injEq] at h; exact (mem_cons.mp hx).elim (fun hxy => hxy ▸ h.1) (ih h.2)
private theorem vI {q x : Nat} (hx : x ≤ q) : (⟨Nat.min x q, jX (jY x q)⟩ : Fin (q + 1)) = ⟨x, jX hx⟩ :=
  Fin.ext (Nat.min_eq_left hx)
private def vJ (k : Nat) : Nat := 1000 * bridgeC k * (bridgeB k) ^ 2 * bridgeKvc k
private theorem vK {k : Nat} (hk : 2 ≤ k) : 1 ≤ bridgeC k := jA (by decide) (rZ hk)
private theorem vL {k : Nat} : 2 * bridgeB k * vJ k ≤ bridgeDin k / 2 := by
  let X := 2000 * bridgeC k * (bridgeB k) ^ 3 * bridgeKvc k
  have h1 : 2 * bridgeB k * vJ k = X := by
    dsimp only [X, vJ]; rw [Nat.pow_succ (bridgeB k) 2, show (2000 : Nat) = 2 * 1000 from rfl]; ac_rfl
  have h2 : bridgeDin k = 2 * (2 * X) := by
    dsimp only [X, bridgeDin]; rw [show (8000 : Nat) = 2 * (2 * 2000) from rfl]; ac_rfl
  omega
private theorem vM {k : Nat} : vJ k ≤ bridgeDin k / 2 := jA (Nat.le_mul_of_pos_left _ (by have := va k; omega)) vL
private theorem vN {n q : Nat} {D : kID n q} {st : kTS n} {a : Fin q} {w : Fin n} :
    w ∈ vm D st a ↔ st.alive w = true ∧ vg D a w = true := by dsimp only [vm]; simp [mem_filter, and_eq_true]
private theorem vO {n q : Nat} {D : kID n q} {st : kTS n} {a b : Fin q} {w : Fin n}
    (hab : a ≠ b) : w ∈ vm D st a → w ∉ vm D st b := fun ha hb => by
  rw [vN] at ha hb; have hf := vj D hab ha.2; rw [hf] at hb; cases hb.2
private def vP {n q : Nat} (D : kID n q) (st : kTS n) (a : Nat) (ha : 2 * a + 2 ≤ q) :
    List (Fin n) := vm D st ⟨2 * a, by omega⟩ ++ vm D st ⟨2 * a + 1, by omega⟩
private theorem vQ {n q : Nat} {D : kID n q} {st : kTS n} {a : Nat}
    {ha : 2 * a + 2 ≤ q} {u : Fin n} (hu : u ∈ vP D st a ha) : st.alive u = true := by
  dsimp only [vP] at hu; rw [mem_append] at hu; rcases hu with h1 | h2 <;> exact (vN.mp ‹_›).1
private theorem vR {n q : Nat} {D : kID n q} {st : kTS n} {a : Nat}
    {ha : 2 * a + 2 ≤ q} {u : Fin n} (hu : u ∈ vP D st a ha) {b : Fin q}
    (hb1 : b.val ≠ 2 * a) (hb2 : b.val ≠ 2 * a + 1) : vg D b u = false := by
  dsimp only [vP] at hu; rw [mem_append] at hu
  rcases hu with h1 | h2 <;> [exact vj D (jW (Ne.symm hb1)) (vN.mp h1).2;
    exact vj D (jW (Ne.symm hb2)) (vN.mp h2).2]
private theorem vS {n q : Nat} (D : kID n q) (st : kTS n) (a : Nat) (ha : 2 * a + 2 ≤ q) : (vP D st a ha).Nodup :=
  List.Nodup.append ((jQ n).filter _) ((jQ n).filter _)
    fun _ h1 h2 => vO (jW (by dsimp; omega)) h1 h2
private theorem vT {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) (a : Nat) (ha : 2 * a + 2 ≤ q) :
    (vP D st a ha).length ≤ 2 * bridgeB k := by
  dsimp only [vP]; rw [length_append]
  have := hbi.owner_le_B ⟨2 * a, by omega⟩; have := hbi.owner_le_B ⟨2 * a + 1, by omega⟩; omega
private def vU {n q : Nat} (M : Nat → Nat → Bool) (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q) (b : Fin q) : Bool :=
  isMixedRectB M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b b.castSucc) (D.b b.succ)
private def vV {n q : Nat} (G0 : kSG n) (M : Nat → Nat → Bool) (D : kID n q)
    (st : kTS n) (a : Nat) (ha : 2 * a + 2 ≤ q) (sig : Fin n → List Bool) : Prop :=
  ∀ u v : Fin n, u ∈ vP D st a ha → v ∈ vP D st a ha → sig u = sig v →
    ∀ b : Fin q, b.val ≠ 2 * a → b.val ≠ 2 * a + 1 → vU M D a ha b = false →
    ∀ (col : Nat) (hc : col < n), D.b b.castSucc ≤ col → col < D.b b.succ → G0.adj u ⟨col, hc⟩ = G0.adj v ⟨col, hc⟩
private def vW {n q : Nat} (G0 : kSG n) (M : Nat → Nat → Bool) (D : kID n q)
    (st : kTS n) (a : Nat) (ha : 2 * a + 2 ≤ q) (thr : Nat) (sig : Fin n → List Bool) : Prop :=
  ∀ u v : Fin n, u ∈ vP D st a ha → v ∈ vP D st a ha → sig u = sig v →
    ∀ b : Fin q, vU M D a ha b = true → ∀ Q ∈ vm D st b, thr ≤ vu D st b Q → G0.adj u Q = G0.adj v Q
private theorem vX {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) : aliveCount st ≤ q * bridgeB k := by
  have hsub : (finRange n).filter st.alive ⊆ (finRange q).flatMap (vm D st) := fun w hw => by
    obtain ⟨a, ha⟩ := vk D w; exact mem_flatMap.mpr ⟨a, jP a, vN.mpr ⟨(mem_filter.mp hw).2, ha⟩⟩
  have hlen := ((jQ n).filter st.alive).length_le_of_subset hsub
  have hflat : ∀ l : List (Fin q), (l.flatMap (vm D st)).length = (l.map fun a => (vm D st a).length).sum :=
    fun l => by induction l with | nil => simp | cons _ _ ih => simp [flatMap_cons, length_append, ih]
  have hub := qL (finRange q) (fun a => (vm D st a).length) (bridgeB k)
    (fun a _ => hbi.owner_le_B a)
  dsimp only [aliveCount]; rw [hflat] at hlen; rw [length_finRange] at hub; rw [jN]; exact jA hlen hub
private theorem vY {n q : Nat} (D : kID n q) (st : kTS n) :
    ((finRange q).map fun b => (vm D st b).length).sum ≤ aliveCount st := by
  have h1 : ∀ b : Fin q, (vm D st b).length = (finRange n).countP (fun w => st.alive w && vg D b w) :=
    fun b => (jN).symm
  rw [show ((finRange q).map fun b => (vm D st b).length) = (finRange q).map
      (fun b => (finRange n).countP (fun w => st.alive w && vg D b w)) from
      List.map_congr_left fun b _ => h1 b, qW]
  have hpt : ∀ w ∈ finRange n, (finRange q).countP (fun b => st.alive w && vg D b w) ≤
      if st.alive w then 1 else 0 := fun w _ => by
    by_cases hw : st.alive w = true
    · simp only [hw, Bool.true_and, ↓reduceIte]; rw [jN]; obtain ⟨a, ha⟩ := vk D w
      exact ((jQ q).filter _).length_le_of_subset fun b hb =>
        List.mem_singleton.mpr (by
          by_contra hne; have hb' := (mem_filter.mp hb).2
          rw [vj D (Ne.symm hne) ha] at hb'; cases hb')
    · simp [jS.mpr hw]
  exact jA (qS hpt) (by rw [qV (finRange n) st.alive 1, Nat.mul_one]; rfl)
private theorem vZ {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) {b : Fin q} {Q P : Fin n}
    (hQ : Q ∈ vm D st b) (hdp : vq G0 st P Q = true) :
    vn G0 st (D.b b.castSucc) (D.b b.succ) P = true := by
  obtain ⟨x1, x2, y, h1, h2, hy, hdif⟩ := (vr G0 st P Q).mp hdp
  have hbin : vg D b y = true :=  (by rw [← hbi.rep_bucket b y, hy]; exact (vN.mp hQ).2)
  simp only [vg, jM, and_eq_true] at hbin
  exact (vp G0 st (D.b b.castSucc) (D.b b.succ) (rh D b.succ) P).mpr ⟨y.val, y.isLt, hbin.1, hbin.2, x1, x2, h1, h2,
    hdif⟩
private theorem wa {n : Nat} {G0 : kSG n} {st : kTS n}
    (hinv : qm G0 st) {u w : Fin n} (hu : st.alive u = true) (hw : st.alive w = true) (huw : u ≠ w)
    (hdp : vq G0 st u w = true) : st.red u w = true := by
  obtain ⟨x1, x2, y, h1, h2, hy, hdif⟩ := (vr G0 st u w).mp hdp; by_cases h1eq : G0.adj x1 y = G0.adj u w
  { exact (hinv.red_iff_mixed u w hu hw huw).mpr ⟨x2, y, h2, hy, fun heq => hdif (h1eq.trans heq.symm)⟩ }
  { exact (hinv.red_iff_mixed u w hu hw huw).mpr ⟨x1, y, h1, hy, h1eq⟩ }
private theorem wb {n : Nat} {G0 : kSG n} {st : kTS n}
    (hinv : qm G0 st) {P Q : Fin n} (hP : st.alive P = true) (hQ : st.alive Q = true) (hPQ : P ≠ Q)
    (hred : st.red P Q = true) : vq G0 st P Q = true ∨ vq G0 st Q P = true := by
  obtain ⟨x, y, hx, hy, hdif⟩ := (hinv.red_iff_mixed P Q hP hQ hPQ).mp hred
  have hP_rep := (hinv.alive_iff_rep P).mp hP; have hQ_rep := (hinv.alive_iff_rep Q).mp hQ
  by_cases heq : G0.adj x Q = G0.adj P Q
  · right; refine (vr G0 st Q P).mpr ⟨y, Q, x, hy, hQ_rep, hx, ?_⟩
    rw [G0.symm y x, G0.symm Q x]; intro hxy; exact hdif (hxy.trans heq)
  · left; exact (vr G0 st P Q).mpr ⟨x, P, Q, hx, hP_rep, hQ_rep, heq⟩
private theorem wc {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) :
    ((finRange q).map fun b => ((vm D st b).map fun Q => vu D st b Q).sum).sum ≤
      36 * bridgeC k * bridgeB k * aliveCount st := by
  let p1 (b : Fin q) (Q P : Fin n) := st.alive P && !vg D b P && vq G0 st P Q
  let p2 (b : Fin q) (Q P : Fin n) := st.alive P && !vg D b P && vq G0 st Q P
  let sumC (p : Fin q → Fin n → Fin n → Bool) :=
    ((finRange q).map fun b => ((vm D st b).map fun Q => (finRange n).countP (p b Q)).sum).sum
  have hbound : ((finRange q).map fun b => ((vm D st b).map fun Q => vu D st b Q).sum).sum ≤ sumC p1 + sumC p2 := by
    dsimp only [sumC]; rw [← qU]; refine qS fun b _ => ?_
    rw [← qU]; refine qS fun Q hQ => v2 _ _ _ _ fun P _ hP => by
      simp only [and_eq_true, Bool.not_eq_true'] at hP
      have hPQ : P ≠ Q := fun heq => by subst heq; rw [(vN.mp hQ).2] at hP; cases hP.1.2
      rcases wb hbi.trigraph_ok hP.1.1 (vN.mp hQ).1 hPQ hP.2 with h | h <;>
        [exact Or.inl (by simp [p1, hP.1, h]); exact Or.inr (by simp [p2, hP.1, h])]
  have hterm1 : sumC p1 ≤ 18 * bridgeC k * bridgeB k * aliveCount st := by
    have hsw : sumC p1 = ((finRange n).map fun P => ((finRange q).map fun b => (vm D st b).countP fun Q => p1 b Q
      P).sum).sum := by
      dsimp only [sumC]
      rw [List.map_congr_left (f := fun b => ((vm D st b).map fun Q => (finRange n).countP (p1 b Q)).sum) fun b _ => qW
        (vm D st b) (finRange n) _, v4]
    have hpt1 : ∀ P ∈ finRange n, ((finRange q).map fun b => (vm D st b).countP fun Q => p1 b Q P).sum ≤ if st.alive P
      then 18 * bridgeC k * bridgeB k else 0 := fun P _ => by
      by_cases hP : st.alive P = true
      · simp only [hP, p1, Bool.true_and, ↓reduceIte]; obtain ⟨a, ha⟩ := vk D P
        have hb_ub : ∀ b ∈ finRange q, (vm D st b).countP (fun Q => !vg D b P && vq G0 st P Q) ≤ if b != a && vn G0 st
          (D.b b.castSucc) (D.b b.succ) P then bridgeB k else 0 := fun b _ => by
          by_cases hc : (b != a && vn G0 st (D.b b.castSucc) (D.b b.succ) P) = true
          · simp only [hc, ↓reduceIte]; exact jA List.countP_le_length (hbi.owner_le_B b)
          · have hcf := jS.mpr hc; simp only [hcf, false_eq_true, ↓reduceIte]
            exact Nat.le_of_eq (List.countP_eq_zero.mpr fun Q hQ ht => by
              simp only [and_eq_true, Bool.not_eq_true'] at ht; have hba : b ≠ a := fun heq => by
                subst heq; rw [ha] at ht; cases ht.1
              exact Bool.false_ne_true (hcf.symm.trans (by simp [hba, vZ hbi hQ ht.2])))
        have h1 := qS hb_ub; rw [qV _ (fun b => b != a && vn G0 st (D.b b.castSucc) (D.b b.succ) P) (bridgeB k)] at h1
        exact jA h1 (jC _ (hbi.out_dirty_le a P (vN.mpr ⟨hP, ha⟩)))
      · simp only [p1, jS.mpr hP, false_eq_true, ↓reduceIte, Bool.false_and, List.countP_false]
        exact Nat.le_of_eq (qT fun _ hx => by obtain ⟨_, _, rfl⟩ := mem_map.mp hx; rfl)
    exact jA (hsw ▸ qS hpt1) (by rw [qV (finRange n) st.alive (18 * bridgeC k * bridgeB k), Nat.mul_comm]; exact jF _)
  have hterm2 : sumC p2 ≤ 18 * bridgeC k * bridgeB k * aliveCount st := by
    have hq_pt : ∀ b ∈ finRange q, ((vm D st b).map fun Q => (finRange n).countP (p2 b Q)).sum ≤ (vm D st b).length *
      (18 * bridgeC k * bridgeB k) := fun b _ =>
      qL (vm D st b) _ _ fun Q hQ => by
      rw [jN]; let dQs := (finRange q).filter fun a => a != b && vn G0 st (D.b a.castSucc) (D.b a.succ) Q
      have hsub : (finRange n).filter (p2 b Q) ⊆ dQs.flatMap (vm D st) := fun P hP => by
        have hP' := (mem_filter.mp hP).2; simp only [p2, and_eq_true, Bool.not_eq_true'] at hP'
        obtain ⟨a, ha⟩ := vk D P; have hPa := vN.mpr ⟨hP'.1.1, ha⟩
        have hab : a ≠ b := fun heq => by subst heq; rw [ha] at hP'; cases hP'.1.2
        exact mem_flatMap.mpr ⟨a, mem_filter.mpr ⟨jP a, by simp [hab, vZ hbi hPa hP'.2]⟩, hPa⟩
      exact jA (((jQ n).filter _).length_le_of_subset hsub) (jA
        (vC dQs (vm D st) (bridgeB k) fun a _ => hbi.owner_le_B a) (jC _
          (by simpa [dQs, vt, jN] using hbi.out_dirty_le b Q hQ)))
    have hrw : ∀ l : List (Fin q), (l.map fun b => (vm D st b).length * (18 * bridgeC k * bridgeB k)).sum = (l.map fun
      b => (vm D st b).length).sum * (18 * bridgeC k * bridgeB k) := fun l => by
      induction l with | nil => simp | cons _ _ ih => simp only [map_cons, sum_cons, ih, Nat.add_mul]
    exact jA (qS hq_pt) (by rw [hrw]; exact jA (jC _ (vY D st)) (Nat.le_of_eq (Nat.mul_comm _ _)))
  rw [show (36 : Nat) = 18 + 18 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul] at *; omega
private def wd {n p q : Nat} (M : Nat → Nat → Bool) (R : kID n p) (C : kID n q) (a : Nat) : Nat :=
  (List.range q).countP fun b => if _ : a < p then if _ : b < q then
    isMixedRectB M (R.b ⟨a, by omega⟩) (R.b ⟨a + 1, by omega⟩) (C.b ⟨b, by omega⟩) (C.b ⟨b + 1, by omega⟩)
  else false else false
private def wf {n : Nat} (G0 : kSG n) (parts : List (Fin n)) (Q Q' : Fin n) : Bool :=
  parts.all fun u => G0.adj u Q == G0.adj u Q'
private def wg {n : Nat} (G0 : kSG n) (parts : List (Fin n)) (Q : Fin n) : Bool :=
  parts.any fun u1 => parts.any fun u2 => G0.adj u1 Q != G0.adj u2 Q
private def wh {n : Nat} (G0 : kSG n) (parts : List (Fin n)) : Nat → List (Fin n) → List (Fin n)
  | 0, _ => [] | _, [] => [] | fuel + 1, Q :: Qs => Q :: wh G0 parts fuel (Qs.filter fun Q' => !wf G0 parts Q Q')
private def wj {n : Nat} (G0 : kSG n) (parts xs : List (Fin n)) : List (Fin n) := wh G0 parts xs.length xs
private theorem wk {n : Nat} (G0 : kSG n) (parts : List (Fin n)) :
    ∀ fuel (xs : List (Fin n)) Q, Q ∈ wh G0 parts fuel xs → Q ∈ xs
  | 0, _, _, hQ => by simp [wh] at hQ
  | _ + 1, [], _, hQ => by simp [wh] at hQ
  | fuel + 1, y :: ys, Q, hQ => by
      simp only [wh, mem_cons] at hQ; rcases hQ with rfl | hQ
      { exact mem_cons_self }; { exact mem_cons_of_mem _ (mem_filter.mp (wk G0 parts fuel _ Q hQ)).1 }
private theorem wm {n : Nat} (G0 : kSG n) (parts xs : List (Fin n)) (Q : Fin n) :
    Q ∈ wj G0 parts xs → Q ∈ xs := wk G0 parts xs.length xs Q
private theorem wn {n : Nat} (G0 : kSG n) (parts : List (Fin n)) :
    ∀ fuel (xs : List (Fin n)), xs.Pairwise (fun x y : Fin n => x.val < y.val) →
      (wh G0 parts fuel xs).Pairwise (fun x y : Fin n => x.val < y.val)
  | 0, _, _ => by simp [wh]
  | _ + 1, [], _ => by simp [wh]
  | fuel + 1, y :: ys, hpw => by
      rw [pairwise_cons] at hpw; simp only [wh, pairwise_cons]
      exact ⟨fun Q hQ => hpw.1 Q (mem_filter.mp (wk G0 parts fuel _ Q hQ)).1,
        wn G0 parts fuel _ (hpw.2.filter _)⟩
private theorem wp {n : Nat} (G0 : kSG n) (parts : List (Fin n)) :
    ∀ fuel (xs : List (Fin n)) (i j : Nat) (hi : i < (wh G0 parts fuel xs).length)
      (hj : j < (wh G0 parts fuel xs).length), i < j →
      let dc := wh G0 parts fuel xs; wf G0 parts (dc[i]'hi) (dc[j]'hj) = false
  | 0, _, _, _, hi, _, _ => by simp [wh] at hi
  | _ + 1, [], _, _, hi, _, _ => by simp [wh] at hi
  | fuel + 1, y :: ys, i, j, hi, hj, hij => by
      dsimp only; simp only [wh] at hi hj ⊢; cases i with
      | zero => cases j with | zero => omega | succ j' =>
          have hj_mem := wk G0 parts fuel _ _ (getElem_mem (Nat.lt_of_succ_lt_succ hj))
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, Bool.not_eq_true'] using (mem_filter.mp hj_mem).2
      | succ i' => cases j with | zero => omega | succ j' =>
          exact wp G0 parts fuel _ i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
private theorem wq {n : Nat} (G0 : kSG n) (parts : List (Fin n)) : ∀ fuel (xs : List (Fin n)), xs.length ≤ fuel →
      ∀ Q ∈ xs, ∃ Q' ∈ wh G0 parts fuel xs, wf G0 parts Q Q' = true
  | 0, [], _, _, hQ => by simp at hQ
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | _ + 1, [], _, _, hQ => by simp at hQ
  | fuel + 1, y :: ys, hlen, Q, hQ => by
      simp only [wh, mem_cons] at hQ ⊢; rcases hQ with rfl | hQ
      · refine ⟨Q, Or.inl rfl, ?_⟩; dsimp only [wf]; rw [all_eq_true]; intro u _; simp
      · by_cases hs : wf G0 parts y Q = true
        · refine ⟨y, Or.inl rfl, ?_⟩; dsimp only [wf] at hs ⊢
          rw [all_eq_true] at hs ⊢; intro u hu; exact jU.mpr (jU.mp (hs u hu)).symm
        · have hflt : (ys.filter fun z => !wf G0 parts y z).length ≤ fuel := by
            have h1 := List.length_filter_le (fun z => !wf G0 parts y z) ys; simp at hlen; omega
          obtain ⟨Q', hQ', hsame⟩ := wq G0 parts fuel
            (ys.filter fun z => !wf G0 parts y z) hflt Q (mem_filter.mpr ⟨hQ, by simp [hs]⟩)
          exact ⟨Q', Or.inr hQ', hsame⟩
private def wr {n q m k : Nat} (_hk : 2 ≤ k) (D : kID n q) (hits : List (Fin m))
    (hklen : k ≤ hits.length) (hpw : hits.Pairwise (fun x y : Fin m => x.val < y.val))
    (hbd : ∀ a ∈ hits, 2 * a.val + 2 ≤ q) : kID n k where
  b i := if hi0 : i.val = 0 then 0 else if hik : i.val = k then n
    else D.b ⟨2 * (hits[i.val - 1]'(jB (by omega : i.val - 1 < k) hklen)).val + 2,
      by have := hbd _ (getElem_mem (jB (by omega : i.val - 1 < k) hklen)); omega⟩
  b0 := (by simp)
  bk := (by simp [show k ≠ 0 by omega])
  strict i := by
    have hi := i.isLt; simp only [val_castSucc, val_succ]; split
    · next hi0 =>
        have hi1k : ¬ i.val + 1 = k := (by omega); simp only [show ¬ i.val + 1 = 0 by omega, ↓reduceDIte, hi1k]
        have hlt_q2 := hbd _ (getElem_mem (jB (by omega) hklen)); rw [← D.b0]
        exact jB (D.strict ⟨0, by omega⟩) (rg D
          (Fin.mk_le_mk.mpr (by change 1 ≤ _; omega)))
    · next hi0 =>
        simp only [show ¬ i.val = k by omega, ↓reduceDIte]; split
        · next h0 => exfalso; omega
        · have h1 := hbd _ (getElem_mem (jB (by omega : i.val - 1 < k) hklen))
          have hgt := v6 hpw (i.val - 1) i.val (by omega) (by omega) (by omega)
          have h2 := hbd _ (getElem_mem (jB hi hklen)); split
          · exact jB
              (jB (D.strict ⟨2 * (hits[i.val - 1]'(by omega)).val + 2, by omega⟩)
                (rg D (Fin.mk_le_mk.mpr (by omega))))
              (Nat.le_of_eq D.bk)
          · exact jB
              (D.strict ⟨2 * (hits[i.val - 1]'(by omega)).val + 2, by omega⟩)
              (rg D (Fin.mk_le_mk.mpr (by dsimp [Fin.succ]; omega)))
private theorem wt {n q m k : Nat} (hk : 2 ≤ k) (D : kID n q) (hits : List (Fin m))
    (hklen : k ≤ hits.length) (hpw : hits.Pairwise (fun x y : Fin m => x.val < y.val))
    (hbd : ∀ a ∈ hits, 2 * a.val + 2 ≤ q) (i : Fin k) : (wr hk D hits hklen hpw hbd).b i.castSucc ≤
      D.b ⟨2 * (hits[i.val]'(jB i.isLt hklen)).val,
        by have := hbd _ (getElem_mem (jB i.isLt hklen)); omega⟩ ∧
    D.b ⟨2 * (hits[i.val]'(jB i.isLt hklen)).val + 2,
      by have := hbd _ (getElem_mem (jB i.isLt hklen)); omega⟩ ≤
      (wr hk D hits hklen hpw hbd).b i.succ := by
  have hi := i.isLt; constructor
  · dsimp only [wr, val_castSucc]; split
    · rw [← D.b0]; exact rg D (jG _)
    · next hi0 =>
        simp only [show ¬ i.val = k by omega, ↓reduceDIte]
        have hgt := v6 hpw (i.val - 1) i.val (by omega) (by omega) (by omega); exact rg D (by dsimp; omega)
  · dsimp only [wr, val_succ]; simp only [show ¬ i.val + 1 = 0 by omega, ↓reduceDIte]; split
    · exact jA (rg D (Fin.mk_le_mk.mpr
        (hbd _ (getElem_mem (jB hi hklen))))) (Nat.le_of_eq D.bk)
    · simp only [show i.val + 1 - 1 = i.val from by omega]; exact jF _
private def wu {n k : Nat} (_hk : 2 ≤ k) (Qs : List (Fin n)) (hlen : 2 * k ≤ Qs.length)
    (hpw : Qs.Pairwise (fun x y : Fin n => x.val < y.val)) : kID n k where
  b j := if hj0 : j.val = 0 then 0 else if hjk : j.val = k then n else (Qs[2 * j.val]'(by omega)).val
  b0 :=  (by simp)
  bk :=  (by simp [show k ≠ 0 by omega])
  strict j := by
    have hj := j.isLt; simp only [val_castSucc, val_succ]; split
    · simp only [show ¬ j.val + 1 = 0 by omega, ↓reduceDIte, show ¬ j.val + 1 = k by omega]
      exact Nat.lt_of_le_of_lt (jG _)
        (v6 hpw 0 (2 * (j.val + 1)) (by omega) (by omega) (by omega))
    · simp only [show ¬ j.val = k by omega, ↓reduceDIte, show ¬ j.val + 1 = 0 by omega]; split
      { exact (Qs[2 * j.val]'(by omega)).isLt }
      { exact v6 hpw (2 * j.val) (2 * (j.val + 1)) (by omega) (by omega) (by omega) }
private theorem wv {n k : Nat} (hk : 2 ≤ k) (Qs : List (Fin n)) (hlen : 2 * k ≤ Qs.length)
    (hpw : Qs.Pairwise (fun x y : Fin n => x.val < y.val)) (j : Fin k) :
    (wu hk Qs hlen hpw).b j.castSucc ≤ (Qs[2 * j.val]'(by omega)).val ∧
    (Qs[2 * j.val + 1]'(by omega)).val < (wu hk Qs hlen hpw).b j.succ := by
  have hj := j.isLt; constructor
  · dsimp only [wu, val_castSucc]; split
    { exact jG _ }; { simp only [show ¬ j.val = k by omega, ↓reduceDIte]; exact jF _ }
  · dsimp only [wu, val_succ]; simp only [show ¬ j.val + 1 = 0 by omega, ↓reduceDIte]; split
    { exact (Qs[2 * j.val + 1]'(by omega)).isLt }
    { exact v6 hpw (2 * j.val + 1) (2 * (j.val + 1)) (by omega) (by omega) (by omega) }
private theorem ww {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    (hk : 2 ≤ k) (_hq : 4 ≤ q) (hGM : ∀ x y : Fin n, G0.adj x y = M x.val y.val)
    (hfree : MixedMinorFree M n n k) {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) (b : Fin q) :
    ((finRange (q / 2)).filter fun a => decide (2 * k ≤ (wj G0
      (vm D st ⟨2 * a.val, by omega⟩ ++ vm D st ⟨2 * a.val + 1, by omega⟩)
      (((vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)).filter
        (wg G0 (vm D st ⟨2 * a.val, by omega⟩ ++
          vm D st ⟨2 * a.val + 1, by omega⟩)))).length)).length ≤ (k - 1) * (bridgeB k) ^ (2 * k) := by
  let m := q / 2; let rp (a : Fin m) := vm D st ⟨2 * a.val, by omega⟩ ++ vm D st ⟨2 * a.val + 1, by omega⟩
  let dInB := (vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)
  let cols (a : Fin m) := wj G0 (rp a) (dInB.filter (wg G0 (rp a)))
  let badA := (finRange m).filter fun a => decide (2 * k ≤ (cols a).length); by_contra hgt
  have hlen_gt : (k - 1) * (vy (2 * k) (bridgeB k)).length < badA.length := by
    rw [vz]; simpa [badA, cols, dInB, rp, m] using Nat.lt_of_not_le hgt
  let pickTup (a : Fin m) : List Nat := ((cols a).take (2 * k)).map (ru (vm D st b))
  have hp_mem : ∀ a ∈ badA, pickTup a ∈ vy (2 * k) (bridgeB k) := fun a ha => by
    have hge : 2 * k ≤ (cols a).length := jM.mp (mem_filter.mp ha).2
    rw [v0]; refine ⟨by simp [pickTup, hge], fun idx hidx => ?_⟩; obtain ⟨Q, hQ, rfl⟩ := mem_map.mp hidx
    exact jB (rv _ _ (mem_filter.mp (mem_filter.mp
      (wm _ _ _ Q (List.mem_of_mem_take hQ))).1).1) (hbi.owner_le_B b)
  obtain ⟨t, _, ht_cnt⟩ := qM k badA (vy (2 * k) (bridgeB k)) pickTup hp_mem hlen_gt
  let hits := badA.filter fun a => pickTup a == t
  have hhits_len : k ≤ hits.length := (by dsimp only [hits]; rwa [← jN])
  have hhits_pw : hits.Pairwise (fun x y : Fin m => x.val < y.val) := ((v5 m).filter _).filter _
  have hhits_bd : ∀ a ∈ hits, 2 * a.val + 2 ≤ q := fun a _ => by have := a.isLt; dsimp [m] at this; omega
  let a0 := hits[0]'(by omega); have ha0_mem : a0 ∈ hits := getElem_mem _
  have ha0_len : 2 * k ≤ (cols a0).length := jM.mp (mem_filter.mp (mem_filter.mp ha0_mem).1).2
  let Qs := (cols a0).take (2 * k); have hQs_len : Qs.length = 2 * k := (by simp [Qs, ha0_len])
  have hQs_pw : Qs.Pairwise (fun x y : Fin n => x.val < y.val) :=
    (wn G0 (rp a0) _ _ (((v5 n).filter _).filter _ |>.filter _)).sublist
      (List.take_sublist _ _)
  let R := wr hk D hits hhits_len hhits_pw hhits_bd; let C := wu hk Qs (by omega) hQs_pw
  apply hfree; refine ⟨R, C, fun i j => ?_⟩
  let a_i := hits[i.val]'(by omega); have hai_mem : a_i ∈ hits := getElem_mem _
  have hai_len : 2 * k ≤ (cols a_i).length := jM.mp (mem_filter.mp (mem_filter.mp hai_mem).1).2
  have hai_eq : pickTup a_i = pickTup a0 :=
    (jU.mp (mem_filter.mp hai_mem).2).trans (jU.mp (mem_filter.mp ha0_mem).2).symm
  let cai := cols a_i; have hcai_len : 2 * k ≤ cai.length := hai_len
  have hget_same : ∀ idx : Nat, (hidx : idx < 2 * k) → cai[idx]'(by omega) = Qs[idx]'(by omega) := fun idx hidx => by
    have hq_ai : cai[idx]'(by omega) ∈ vm D st b := (mem_filter.mp (mem_filter.mp (wm _ _ _ _ (getElem_mem _))).1).1
    have hq_0 : Qs[idx]'(by omega) ∈ vm D st b := (mem_filter.mp (mem_filter.mp (wm _ _ _ _ (List.mem_of_mem_take
      (getElem_mem (by rw [hQs_len]; exact hidx))))).1).1
    have hp_eq : ru (vm D st b) (cai[idx]'(by omega)) = ru (vm D st b) (Qs[idx]'(by omega)) := by
      have hm := congrArg (fun l : List Nat => l[idx]?) hai_eq
      rw [List.getElem?_eq_getElem (by simp [pickTup]; omega), List.getElem?_eq_getElem
        (by simp [pickTup]; omega)] at hm
      have hm := Option.some.inj hm; dsimp only [pickTup] at hm
      rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take] at hm; dsimp only [cai, Qs]
      rw [List.getElem_take]; exact hm
    rw [← rx (vm D st b) _ hq_ai, ← rx (vm D st b) _ hq_0]; congr 1
  have hq0_eq := hget_same (2 * j.val) (by omega); have hq1_eq := hget_same (2 * j.val + 1) (by omega)
  have hq0_nc : wg G0 (rp a_i) (Qs[2 * j.val]'(by omega)) = true := by
    rw [← hq0_eq]; exact (mem_filter.mp (wm _ _ _ _ (getElem_mem _))).2
  have hq01_ne : wf G0 (rp a_i) (Qs[2 * j.val]'(by omega)) (Qs[2 * j.val + 1]'(by omega)) = false := by
    rw [← hq0_eq, ← hq1_eq]; exact wp G0 (rp a_i) _ _ (2 * j.val) (2 * j.val + 1) _ _ (by omega)
  dsimp only [wg, wf] at hq0_nc hq01_ne; simp only [any_eq_true, jV, ne_eq] at hq0_nc
  rw [List.all_eq_false] at hq01_ne; rcases hq0_nc with ⟨u1, hu1, u2, hu2, hudiff⟩
  rcases hq01_ne with ⟨u3, hu3, hudiff2⟩; simp only [jU] at hudiff2
  have hin_R : ∀ u ∈ rp a_i, R.b i.castSucc ≤ u.val ∧ u.val < R.b i.succ := fun u hu => by
    have hbd := hhits_bd a_i hai_mem; have hcont := wt hk D hits hhits_len hhits_pw hhits_bd i
    have heq2 : D.b ⟨2 * a_i.val + 1 + 1, by omega⟩ = D.b ⟨2 * a_i.val + 2, by omega⟩ := congrArg D.b (Fin.ext rfl)
    have hs1 := D.strict ⟨2 * a_i.val, by omega⟩; have hs2 := heq2 ▸ D.strict ⟨2 * a_i.val + 1, by omega⟩
    rw [mem_append, vN, vN, vg, vg] at hu; simp only [jM, and_eq_true, Fin.castSucc, Fin.succ] at hs1 hs2 hu
    rcases hu with ⟨_, ha1⟩ | ⟨_, ha2⟩ <;> [exact ⟨jA hcont.1 ha1.1, jB (Nat.lt_trans ha1.2 hs2) hcont.2⟩;
      exact ⟨jA hcont.1 (jA (jE hs1) ha2.1), jB (heq2 ▸ ha2.2) hcont.2⟩]
  have hc_cont : C.b j.castSucc ≤ (Qs[2 * j.val]'(by omega)).val ∧
      (Qs[2 * j.val + 1]'(by omega)).val < C.b j.succ := wv hk Qs (by omega) hQs_pw j
  have hq0_lt : (Qs[2 * j.val]'(by omega)).val < (Qs[2 * j.val + 1]'(by omega)).val :=
    v6 hQs_pw (2 * j.val) (2 * j.val + 1) (by omega) (by omega) (by omega)
  have hu1b := hin_R u1 hu1; have hu2b := hin_R u2 hu2; have hu3b := hin_R u3 hu3
  exact ⟨⟨u3.val, _, _, hu3b.1, hu3b.2, hc_cont.1, by omega, by omega, hc_cont.2, by simpa [hGM] using hudiff2⟩,
    ⟨(Qs[2 * j.val]'(by omega)).val, _, _, hc_cont.1, by omega, hu1b.1, hu1b.2, hu2b.1, hu2b.2,
      by simpa [hGM] using hudiff⟩⟩
private theorem wx (m q : Nat) (b : Fin q) :
    (finRange m).countP (fun a => (2 * a.val == b.val) || (2 * a.val + 1 == b.val)) ≤ 1 :=
  qt (jQ m) fun _ _ _ _ h1 h2 => by simp only [or_eq_true, jU] at h1 h2; exact Fin.ext (by omega)
private def wy {n q : Nat} (M : Nat → Nat → Bool) (D : kID n q) (a j : Nat) (h2a : 2 * a + 2 ≤ q) (hj : j < q) : Bool :=
  (j == 0) || (j == 2 * a) || (j == 2 * a + 1) || (j == 2 * a + 2) ||
  isMixedRectB M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨j, by omega⟩) (D.b ⟨j + 1, by omega⟩) ||
  (if _ : 1 ≤ j then
    isMixedRectB M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨j - 1, by omega⟩) (D.b ⟨j, by omega⟩) ||
    isMixedRectB M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨j - 1, by omega⟩) (D.b ⟨j + 1, by omega⟩)
  else false)
private theorem wz {M : Nat → Nat → Bool} {r0 r1 c0 c1 : Nat} (hno : ¬ IsMixedRect M r0 r1 c0 c1) :
    (∀ r c₁ c₂, r0 ≤ r → r < r1 → c0 ≤ c₁ → c₁ < c1 → c0 ≤ c₂ → c₂ < c1 → M r c₁ = M r c₂) ∨
      (∀ c r₁ r₂, c0 ≤ c → c < c1 → r0 ≤ r₁ → r₁ < r1 → r0 ≤ r₂ → r₂ < r1 → M r₁ c = M r₂ c) := by
  by_cases hH : ∃ r c₁ c₂, r0 ≤ r ∧ r < r1 ∧ c0 ≤ c₁ ∧ c₁ < c1 ∧ c0 ≤ c₂ ∧ c₂ < c1 ∧ M r c₁ ≠ M r c₂
  · right; intro c r1' r2' hc0 hc1 hr10 hr11 hr20 hr21; by_contra hdiff
    exact hno ⟨hH, ⟨c, r1', r2', hc0, hc1, hr10, hr11, hr20, hr21, hdiff⟩⟩
  · left; intro r c1' c2' hr0 hr1 hc10 hc11 hc20 hc21; by_contra hdiff
    exact hH ⟨r, c1', c2', hr0, hr1, hc10, hc11, hc20, hc21, hdiff⟩
private theorem w3 {n : Nat} (G0 : kSG n) (M : Nat → Nat → Bool)
    (hGM : ∀ x y : Fin n, G0.adj x y = M x.val y.val) {r0 r1 c0 c1 : Nat}
    (hno : ¬ IsMixedRect M r0 r1 c0 c1) {cref : Nat} (hcr0 : c0 ≤ cref) (hcr1 : cref < c1) (hcn : cref < n) :
    ∀ u v : Fin n, r0 ≤ u.val → u.val < r1 → r0 ≤ v.val → v.val < r1 → G0.adj u ⟨cref, hcn⟩ = G0.adj v ⟨cref, hcn⟩ →
      ∀ (col : Nat) (hc : col < n), c0 ≤ col → col < c1 → G0.adj u ⟨col, hc⟩ = G0.adj v ⟨col, hc⟩ := by
  intro u v hu0 hu1 hv0 hv1 heq col hc hcol0 hcol1; by_contra hdiff; rcases wz hno with hrow | hcol
  · have e1 := hrow u.val cref col hu0 hu1 hcr0 hcr1 hcol0 hcol1
    have e2 := hrow v.val cref col hv0 hv1 hcr0 hcr1 hcol0 hcol1
    simp only [hGM] at heq hdiff; exact hdiff (e1.symm.trans (heq.trans e2))
  · have e1 := hcol col u.val v.val hcol0 hcol1 hu0 hu1 hv0 hv1; simp only [hGM] at hdiff; exact hdiff e1
private theorem w4 {n q : Nat} (G0 : kSG n) (M : Nat → Nat → Bool)
    (hGM : ∀ x y : Fin n, G0.adj x y = M x.val y.val) (D : kID n q) (a : Nat) (h2a : 2 * a + 2 ≤ q) :
    ∀ (jVal : Nat) (hj : jVal < q), vU M D a h2a ⟨jVal, hj⟩ = false →
      ∃ j0 : Fin q, j0.val ≤ jVal ∧ wy M D a j0.val h2a j0.isLt = true ∧ vU M D a h2a j0 = false ∧
        ∀ u v : Fin n, D.b ⟨2 * a, by omega⟩ ≤ u.val → u.val < D.b ⟨2 * a + 2, by omega⟩ →
          D.b ⟨2 * a, by omega⟩ ≤ v.val → v.val < D.b ⟨2 * a + 2, by omega⟩ →
          (∃ hc0 : D.b j0.castSucc < n, G0.adj u ⟨D.b j0.castSucc, hc0⟩ = G0.adj v ⟨D.b j0.castSucc, hc0⟩) →
          ∀ (col : Nat) (hc : col < n), D.b ⟨jVal, by omega⟩ ≤ col → col < D.b ⟨jVal + 1, by omega⟩ →
            G0.adj u ⟨col, hc⟩ = G0.adj v ⟨col, hc⟩ := by
  intro jVal; induction jVal with
  | zero =>
      intro hj hmix; refine ⟨⟨0, hj⟩, jG _, by simp [wy], hmix, fun u v hu0 hu1 hv0 hv1 ⟨hc0, heq⟩ col hc h0 h1 => ?_⟩
      have hno : ¬ IsMixedRect M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨0, by omega⟩) (D.b ⟨1, by
        omega⟩) :=
        fun hm => Bool.false_ne_true (hmix.symm.trans ((isMixedRectB_eq_true M _ _ _ _).mpr hm))
      exact w3 G0 M hGM hno (jF _) (D.strict ⟨0, hj⟩) hc0 u v hu0 hu1 hv0 hv1 heq col hc h0 h1
  | succ j' ih =>
      intro hj hmix; by_cases hrs : wy M D a (j' + 1) h2a hj = true
      · refine ⟨⟨j' + 1, hj⟩, jF _, hrs, hmix, fun u v hu0 hu1 hv0 hv1 ⟨hc0, heq⟩ col hc h0 h1 => ?_⟩
        have hno : ¬ IsMixedRect M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨j' + 1, by omega⟩) (D.b ⟨j'
          + 2, by omega⟩) :=
          fun hm => Bool.false_ne_true (hmix.symm.trans ((isMixedRectB_eq_true M _ _ _ _).mpr hm))
        exact w3 G0 M hGM hno (jF _) (D.strict ⟨j' + 1, hj⟩) hc0 u v hu0 hu1 hv0 hv1 heq col hc h0 h1
      · have hrf := jS.mpr hrs
        simp only [wy, Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel, Bool.or_eq_false_iff] at hrf
        obtain ⟨j0, hj0_le, hj0_st, hj0_mix, hj0_ag⟩ := ih (by omega) hrf.2.1
        refine ⟨j0, by omega, hj0_st, hj0_mix, fun u v hu0 hu1 hv0 hv1 hag col hc h0 h1 => ?_⟩
        have hno_pair : ¬ IsMixedRect M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b ⟨j', by omega⟩) (D.b
          ⟨j' + 2, by omega⟩) :=
          fun hm => Bool.false_ne_true (hrf.2.2.symm.trans ((isMixedRectB_eq_true M _ _ _ _).mpr hm))
        have hlt1 := D.strict ⟨j', by omega⟩; have hlt2 := D.strict ⟨j' + 1, hj⟩
        dsimp only [Fin.castSucc, Fin.succ] at hlt1 hlt2
        have hc_prev : D.b ⟨j', by omega⟩ < n := jB (Nat.lt_trans hlt1 hlt2) (rh D ⟨j' + 2, by omega⟩)
        exact w3 G0 M hGM hno_pair (jF _) (Nat.lt_trans hlt1 hlt2) hc_prev u v hu0 hu1
          hv0 hv1 (hj0_ag u v hu0 hu1 hv0 hv1 hag (D.b ⟨j', by omega⟩) hc_prev (jF _) hlt1) col hc
          (jA (jE hlt1) h0) h1
private theorem w5 {n q k : Nat} (G0 : kSG n) (M : Nat → Nat → Bool)
    (hk : 2 ≤ k) (hq : 4 ≤ q) (hGM : ∀ x y : Fin n, G0.adj x y = M x.val y.val)
    (hfree : MixedMinorFree M n n k) {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) :
    ∃ a : Fin (q / 2), ∃ ha : 2 * a.val + 2 ≤ q,
      let R_ev := ve D (by omega : 2 ≤ q); let C_od := vf D (by omega : 2 ≤ q)
      wd M R_ev D a.val + wd M R_ev R_ev a.val + wd M R_ev C_od a.val < 18 * bridgeC k ∧
      (∀ b : Fin q, (2 * a.val = b.val ∨ 2 * a.val + 1 = b.val) → ∀ Q ∈ vm D st b, vu D st b Q < vJ k) ∧
      (∀ b : Fin q, (wj G0 (vP D st a.val ha) (((vm D st b).filter fun Q =>
        decide (vJ k ≤ vu D st b Q)).filter (wg G0 (vP D st a.val ha)))).length < 2 * k) := by
  let m := q / 2; have hm2 : 2 ≤ m := (by dsimp [m]; omega); have hq2 : 2 ≤ q := (by omega)
  let R_ev := ve D hq2; let C_od := vf D hq2
  let n1 (a : Fin m) := wd M R_ev D a.val; let n2 (a : Fin m) := wd M R_ev R_ev a.val
  let n3 (a : Fin m) := wd M R_ev C_od a.val
  have hsum_mt : ((finRange m).map fun a => n1 a + n2 a + n3 a).sum ≤ 10 * bridgeC k * m := by
    have hb : ∀ {q2 : Nat} (C2 : kID n q2), ((finRange m).map (fun a => wd M R_ev C2 a.val)).sum ≤ bridgeC k * ((q - q /
      2) + q2) := fun C2 => by
      rw [v7 m _]; exact jA (v8 _ (by dsimp [m]; omega)) (marcus_tardos_mixed_minor_blocks hk hfree R_ev C2)
    have hs1 := hb D; have hs2 := hb R_ev; have hs3 := hb C_od
    have hm1 : ((finRange m).map fun a => n1 a + n2 a + n3 a).sum = ((finRange m).map n1).sum + ((finRange m).map
                                            n2).sum + ((finRange m).map n3).sum := (by rw [← qU, ← qU])
    dsimp only [n1, n2, n3] at hm1
    have hmul := jD (bridgeC k) (by dsimp [m]; omega : (q - q / 2) + q + ((q - q / 2) + (q - q / 2)) + ((q - q / 2) + (q
                                      / 2 + 1)) ≤ 10 * m)
    rw [Nat.mul_add, Nat.mul_add] at hmul; rw [hm1]
    have heq_r : bridgeC k * (10 * m) = 10 * bridgeC k * m := (by ac_rfl); omega
  let p1 (a : Fin m) : Bool := decide (18 * bridgeC k ≤ n1 a + n2 a + n3 a)
  have hS1 : 18 * (finRange m).countP p1 ≤ 10 * m := by
    rw [jN]; have h1 := jA (v9 (finRange m) (fun a => n1 a + n2 a + n3 a) (18 * bridgeC k)) hsum_mt
    exact Nat.le_of_mul_le_mul_right (by rw [show (18 * ((finRange m).filter p1).length) * bridgeC k = ((finRange
                                           m).filter p1).length * (18 * bridgeC k)
                                             by ac_rfl, show (10 * m) * bridgeC k = 10 * bridgeC k * m
                                               by ac_rfl]; exact h1) (vK hk)
  let rp (a : Fin m) := vm D st ⟨2 * a.val, by dsimp [m] at a; omega⟩ ++ vm D st ⟨2 * a.val + 1,
    by dsimp [m] at a; omega⟩
  let dQs (b : Fin q) := (vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)
  let dangerBs := (finRange q).filter fun b => !(dQs b).isEmpty
  have hdangerBs : 1000 * dangerBs.length * bridgeKvc k ≤ 108 * m := by
    have hbd_b : ∀ b ∈ dangerBs, vJ k ≤ ((vm D st b).map fun Q => vu D st b Q).sum := fun b hb => by
      have hne := (mem_filter.mp hb).2; simp only [Bool.not_eq_true'] at hne
      have hpos : 1 ≤ (dQs b).length := (by cases hq' : dQs b <;> simp_all)
      exact jA (Nat.le_mul_of_pos_left (vJ k) hpos) (v9 (vm D st b) (fun Q => vu D st b Q) (vJ k))
    have htot := jA (jA (jA (vB dangerBs _ (vJ k) hbd_b) (vA (finRange q) _ _)) (wc hbi)) (jD _ (vX hbi))
    have hm_le := jA htot (jD _ (jC _ (by dsimp [m]; omega : q ≤ 3 * m)))
    rw [show dangerBs.length * vJ k = (1000 * dangerBs.length * bridgeKvc k) * (bridgeC k * (bridgeB k) ^ 2) from by
      dsimp only [vJ]; ac_rfl,
      show 36 * bridgeC k * bridgeB k * (3 * m * bridgeB k) = (108 * m) * (bridgeC k * (bridgeB k) ^ 2) from
        by rw [Nat.pow_two]; ac_rfl] at hm_le
    exact Nat.le_of_mul_le_mul_right hm_le (Nat.mul_pos (vK hk) (Nat.pow_pos (jB (by decide) (va k))))
  let badD (a : Fin m) (b : Fin q) : Bool := (2 * a.val == b.val) || (2 * a.val + 1 == b.val) || decide (2 * k ≤ (wj G0
    (rp a) ((dQs b).filter (wg G0 (rp a)))).length)
  let p2 (a : Fin m) : Bool := dangerBs.any (badD a)
  have hS2 : 18 * (finRange m).countP p2 ≤ 2 * m := by
    have hper : ∀ b ∈ dangerBs, (finRange m).countP (fun a => badD a b) ≤ bridgeKvc k := fun b _ => by
      have h1 := v1 (finRange m) (fun a => (2 * a.val == b.val) || (2 * a.val + 1 == b.val)) (fun a => decide (2 * k ≤
                                             (wj G0 (rp a) ((dQs b).filter (wg G0 (rp a)))).length))
      have h2 := wx m q b
      have h3 : (finRange m).countP (fun a => decide (2 * k ≤ (wj G0 (rp a) ((dQs b).filter (wg G0 (rp a)))).length)) ≤
        (k - 1) * (bridgeB k) ^ (2 * k) := by
        rw [jN]; exact ww hk hq hGM hfree hbi b
      dsimp only [badD, bridgeKvc]; have hpow1 : 1 ≤ (bridgeB k) ^ (2 * k) := Nat.pow_pos (by have := va k; omega)
      have hmul_k : (k - 1) * (bridgeB k) ^ (2 * k) + (bridgeB k) ^ (2 * k) = k * (bridgeB k) ^ (2 * k) := by
        rw [← Nat.succ_mul, show (k - 1).succ = k from by omega]
      omega
    have hm1 : 1000 * (finRange m).countP p2 ≤ 108 * m := by
      have h1000 := jD 1000 (jA (v3 (finRange m) dangerBs badD) (qL dangerBs _ (bridgeKvc k) hper))
      rw [← Nat.mul_assoc] at h1000; exact jA h1000 hdangerBs
    omega
  have hsplit := vG (finRange m) p1 p2; rw [length_finRange] at hsplit
  obtain ⟨a, _, ha_ok⟩ := countP_pos_iff.mp (by omega : 0 < (finRange m).countP fun a => !p1 a && !p2 a)
  simp only [and_eq_true, Bool.not_eq_true', p1, p2, decide_eq_false_iff_not, List.any_eq_false, not_le] at ha_ok
  refine ⟨a, by dsimp [m] at a; omega, ha_ok.1, fun b hb Q hQ => ?_, fun b => ?_⟩
  · by_contra hge; have hmem_d : Q ∈ dQs b := mem_filter.mpr ⟨hQ, decide_eq_true (jL hge)⟩
    have hmem_B : b ∈ dangerBs := mem_filter.mpr ⟨jP b, by cases hq' : dQs b <;> simp_all⟩
    have hbad := jS.mpr (ha_ok.2 b hmem_B); simp only [badD, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
    rcases hb with h1 | h2 <;> [exact hbad.1.1 h1; exact hbad.1.2 h2]
  · by_cases hne : (dQs b).isEmpty = true
    · have hemp : dQs b = [] := isEmpty_iff.mp hne; have ha' : 2 * a.val + 2 ≤ q := by dsimp [m] at a; omega
      rw [show ((vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)) = [] from hemp, List.filter_nil]
      simp [wj, wh]; omega
    · have hbad := jS.mpr (ha_ok.2 b (mem_filter.mpr ⟨jP b, by simp [hne]⟩))
      simp only [badD, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad; exact Nat.lt_of_not_le hbad.2
private structure w6 {n : Nat} (G0 : kSG n) (st : kTS n)
    (vP : List (Fin n)) (repOf : Fin n → Fin n) (st0 : kTS n) (todo : List (Fin n)) : Prop where
  inv : qm G0 st0
  todo_nd : todo.Nodup
  todo_mem : ∀ w ∈ todo, w ∈ vP ∧ st0.alive w = true ∧ w ≠ repOf w
  alive_out : ∀ x, x ∉ vP → st0.alive x = st.alive x
  alive_in : ∀ x ∈ vP, st0.alive x = true ↔ (x = repOf x ∨ x ∈ todo)
  rep_out : ∀ x, st.rep x ∉ vP → st0.rep x = st.rep x
  rep_in : ∀ x, st.rep x ∈ vP → st0.rep x = if st.rep x ∈ todo then st.rep x else repOf (st.rep x)
private theorem w7 {n : Nat} (G0 : kSG n) (st : kTS n) (rp : List (Fin n))
    (repOf : Fin n → Fin n) (hrep_mem : ∀ u ∈ rp, repOf u ∈ rp) (hrep_idem : ∀ u ∈ rp, repOf (repOf u) = repOf u)
    {st0 : kTS n} {v : Fin n} {vs : List (Fin n)} (hmsi : w6 G0 st rp repOf st0 (v :: vs)) :
    let r := repOf v; (st0.ok && st0.alive r && st0.alive v && r != v) = true ∧
      w6 G0 st rp repOf (stepTrigraph G0 st0 (r, v)) vs := by
  intro r; obtain ⟨hv_raw, hv_al, hvr⟩ := hmsi.todo_mem v mem_cons_self
  have hr_al : st0.alive r = true := (hmsi.alive_in r (hrep_mem v hv_raw)).mpr (Or.inl (hrep_idem v hv_raw).symm)
  have hrv : r ≠ v := Ne.symm hvr
  have hc : (st0.ok && st0.alive r && st0.alive v && r != v) = true := (by simp [hmsi.inv.ok_true, hr_al, hv_al, hrv])
  have hal' := qb G0 hc; have hrep' := qc G0 hc; have hnd := nodup_cons.mp hmsi.todo_nd
  refine ⟨hc, w6.mk (qz G0 hmsi.inv hr_al hv_al hrv) hnd.2
    (fun w hw => let ⟨hw_raw, hw_al, hw_r⟩ := hmsi.todo_mem w (mem_cons_of_mem _ hw); ⟨hw_raw,
                   by rw [hal']; simp [hw_al, show w ≠ v from fun heq => hnd.1 (heq ▸ hw)], hw_r⟩)
    (fun x hx => by rw [hal']; simp [hmsi.alive_out x hx, show x ≠ v from fun heq => hx (heq ▸ hv_raw)])
    (fun x hx => by
      rw [hal']; simp only [and_eq_true, jV, ne_eq, hmsi.alive_in x hx, mem_cons]
      exact ⟨fun ⟨h, hxv⟩ => h.elim Or.inl (fun h2 => h2.elim (fun hr => absurd hr hxv) Or.inr),
        fun h => h.elim (fun hrx => ⟨Or.inl hrx, fun heq => hrv (heq ▸ hrx).symm⟩) (fun hvs => ⟨Or.inr (Or.inr hvs), fun
                   heq => hnd.1 (heq ▸ hvs)⟩)⟩)
    (fun x hx => by
      have h0 := hmsi.rep_out x hx; rw [hrep']; dsimp only
      split <;> [exact absurd (jU.mp ‹_›) (fun heq => hx ((h0.symm.trans heq) ▸ hv_raw)); exact h0])
    (fun x hx => by
      rw [hrep']; dsimp only; rw [hmsi.rep_in x hx]; by_cases hvs : st.rep x ∈ vs
      · simp [mem_cons_of_mem _ hvs, hvs, kA (show st.rep x ≠ v from fun heq => hnd.1 (heq ▸ hvs))]
      · by_cases hvx : st.rep x = v
        · simp only [hvx, beq_self_eq_true, ↓reduceIte, mem_cons, true_or]; split <;> [exact absurd ‹_› hnd.1; rfl]
        · have hnot : st.rep x ∉ v :: vs := fun hm => (mem_cons.mp hm).elim hvx hvs
          simp [hnot, hvs, kA (show repOf (st.rep x) ≠ v from fun heq => hvr (heq ▸ (hrep_idem _ hx).symm))])⟩
private theorem w8 {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st st0 : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) {a : Nat}
    {ha : 2 * a + 2 ≤ q} {sig : Fin n → List Bool} (hsig_clean : vV G0 M D st a ha sig)
    {repOf : Fin n → Fin n} (hsig_rep : ∀ u ∈ vP D st a ha, sig (repOf u) = sig u)
    {todo : List (Fin n)} (hmsi : w6 G0 st (vP D st a ha) repOf st0 todo)
    {w x' y' : Fin n} (hw : w ∈ vP D st a ha) (hx'w : st0.rep x' = w)
    {b : Fin q} (hba1 : b.val ≠ 2 * a) (hba2 : b.val ≠ 2 * a + 1) (hbmix : vU M D a ha b = false)
    (hy'b : D.b b.castSucc ≤ y'.val) (hy'b2 : y'.val < D.b b.succ) : G0.adj x' y' = G0.adj w y' := by
  have h1 : st.rep x' ∈ vP D st a ha := by
    by_contra hout; have he := hmsi.rep_out x' hout; rw [he] at hx'w; exact hout (hx'w ▸ hw)
  have hsig_eq : sig (st.rep x') = sig w := by
    have hri := hmsi.rep_in x' h1; rw [hri] at hx'w; split at hx'w
    { subst hx'w; rfl }; { rw [← hx'w]; exact (hsig_rep _ h1).symm }
  have hno_part : vn G0 st (D.b b.castSucc) (D.b b.succ) (st.rep x') = false := by
    have hnoJ : ¬ IsMixedRect M (D.b ⟨2 * a, by omega⟩) (D.b ⟨2 * a + 2, by omega⟩) (D.b b.castSucc) (D.b b.succ) :=
      fun hm => by have ht :=
        (isMixedRectB_eq_true M _ _ _ _).mpr hm; dsimp [vU] at hbmix; rw [ht] at hbmix; cases hbmix
    have hst_mid := D.strict ⟨2 * a, by omega⟩; have hst_hi := D.strict ⟨2 * a + 1, by omega⟩
    have hx1 := h1; dsimp only [vP] at hx1; rw [mem_append] at hx1; rcases hx1 with hxa | hxb
    · exact hbi.nonMixed_clean ⟨2 * a, by omega⟩ b (jW hba1)
        (fun hm => hnoJ (isMixedRect_mono (jF _) (jE hst_hi) (jF _) (jF _) hm))
        (st.rep x') hxa
    · exact hbi.nonMixed_clean ⟨2 * a + 1, by omega⟩ b (jW hba2)
        (fun hm => hnoJ (isMixedRect_mono (jE hst_mid) (jF _) (jF _) (jF _) hm))
        (st.rep x') hxb
  have hadj1 : G0.adj x' y' = G0.adj (st.rep x') y' := by
    by_contra hdif
    have ht := (vp G0 st (D.b b.castSucc) (D.b b.succ) (rh D b.succ) (st.rep x')).mpr
      ⟨y'.val, y'.isLt, hy'b, hy'b2, x', st.rep x', rfl, hbi.trigraph_ok.rep_idem x', hdif⟩
    rw [ht] at hno_part; cases hno_part
  exact hadj1.trans (hsig_clean (st.rep x') w h1 hw hsig_eq b hba1 hba2 hbmix y'.val y'.isLt hy'b hy'b2)
private theorem w9 {n q : Nat} (M : Nat → Nat → Bool) (D : kID n q)
    (hq : 2 ≤ q) (a : Fin (q / 2)) (ha : 2 * a.val + 2 ≤ q) :
    (finRange q).countP (vU M D a.val ha) = wd M (ve D hq) D a.val := by
  have hmap : (finRange q).map Fin.val = List.range q := List.ext_getElem (by simp) fun i _ _ => by simp
  dsimp only [wd]; rw [← hmap, List.countP_map]; congr 1; funext b
  have hlt_ev : a.val < q - q / 2 :=  (by have := a.isLt; omega)
  have he1 : (ve D hq).b ⟨a.val, by omega⟩ = D.b ⟨2 * a.val, by omega⟩ := by
    dsimp only [ve]; congr 1; exact Fin.ext (Nat.min_eq_left (by omega))
  have he2 : (ve D hq).b ⟨a.val + 1, by omega⟩ = D.b ⟨2 * a.val + 2, by omega⟩ := by
    dsimp only [ve]; congr 1; exact Fin.ext (Nat.min_eq_left (by omega))
  simp only [hlt_ev, b.isLt, ↓reduceDIte, he1, he2, Function.comp_apply]; rfl
private structure wA (n q k : Nat) where
  G0 : kSG n
  M : Nat → Nat → Bool
  hk : 2 ≤ k
  hq : 4 ≤ q
  st : kTS n
  D : kID n q
  hbi : vv G0 M k st q D
  a : Fin (q / 2)
  ha : 2 * a.val + 2 ≤ q
  n1a_le : wd M (ve D (by omega)) D a.val ≤ 18 * bridgeC k
  hnoD : ∀ b : Fin q, (2 * a.val = b.val ∨ 2 * a.val + 1 = b.val) → ∀ Q ∈ vm D st b, vu D st b Q < vJ k
  sig : Fin n → List Bool
  hsig_clean : vV G0 M D st a.val ha sig
  hsig_danger : vW G0 M D st a.val ha (vJ k) sig
  repOf : Fin n → Fin n
  hrep_mem : ∀ u ∈ vP D st a.val ha, repOf u ∈ vP D st a.val ha
  hsig_rep : ∀ u ∈ vP D st a.val ha, sig (repOf u) = sig u
  hrep_idem : ∀ u ∈ vP D st a.val ha, repOf (repOf u) = repOf u
  hkeep_le : ((vP D st a.val ha).filter fun w => w == repOf w).length ≤ bridgeB k
private theorem wB {n q : Nat} {D : kID n q} {st : kTS n} {a : Nat}
    {ha : 2 * a + 2 ≤ q} {y : Fin n} {b : Fin q} (hy_in : y ∉ vP D st a ha) (hy_ow : y ∈ vm D st b) :
    b.val ≠ 2 * a ∧ b.val ≠ 2 * a + 1 := by
  constructor <;> intro heq <;> apply hy_in <;> dsimp only [vP]
  { exact mem_append_left _ (by rwa [show b = ⟨2 * a, by omega⟩ from Fin.ext heq] at hy_ow) }
  { exact mem_append_right _ (by rwa [show b = ⟨2 * a + 1, by omega⟩ from Fin.ext heq] at hy_ow) }
private theorem wC {n q k : Nat} (E : wA n q k) :
    (((finRange q).filter (vU E.M E.D E.a.val E.ha)).flatMap (vm E.D E.st)).length ≤
      18 * bridgeC k * bridgeB k := by
  have hq := E.hq
  exact jA (vC _ _ (bridgeB k) fun b _ => E.hbi.owner_le_B b)
    (jC _ (by rw [← jN, w9 E.M E.D (by omega) E.a E.ha]; exact E.n1a_le))
private abbrev wA.rp {n q k : Nat} (E : wA n q k) := vP E.D E.st E.a.val E.ha
private abbrev wA.D' {n q k : Nat} (E : wA n q k) := vd E.D E.a.val E.ha
private abbrev wA.bad1 {n q k : Nat} (E : wA n q k) := vU E.M E.D E.a.val E.ha
private abbrev wA.ow {n q k : Nat} (E : wA n q k) := vm E.D E.st
private abbrev wA.tok {n q k : Nat} (E : wA n q k) := E.hbi.trigraph_ok
private abbrev wA.b0 {n q k : Nat} (E : wA n q k) : Fin q := ⟨2 * E.a.val, by have := E.ha; omega⟩
private abbrev wA.b1 {n q k : Nat} (E : wA n q k) : Fin q := ⟨2 * E.a.val + 1, by have := E.ha; omega⟩
private abbrev wA.b2 {n q k : Nat} (E : wA n q k) : Fin (q + 1) := ⟨2 * E.a.val + 2, by have := E.ha; omega⟩
private theorem wD {n q k : Nat} (E : wA n q k) {st0 : kTS n} (todo : List (Fin n))
    (hmsi : w6 E.G0 E.st E.rp E.repOf st0 todo) (z : Fin n) (hz : st0.alive z = true) : redDeg st0 z ≤ bridgeDin k := by
  have hraw_len : E.rp.length ≤ 2 * bridgeB k := vT E.hbi E.a.val E.ha
  have h_out_live : ∀ y, y ∉ E.rp → st0.alive y = true → E.st.alive y = true ∧ st0.rep y = y ∧ E.st.rep y = y := fun y
    hy hy0 => by
    have hy_st : E.st.alive y = true := (by rwa [← hmsi.alive_out y hy])
    exact ⟨hy_st, (hmsi.inv.alive_iff_rep y).mp hy0, (E.tok.alive_iff_rep y).mp hy_st⟩
  have h_rep_out_eq : ∀ y' y, y ∉ E.rp → st0.rep y' = y → E.st.rep y' = y := fun y' y hy_in hy' => by
    by_contra hne; have hy'in : E.st.rep y' ∈ E.rp := by
      by_contra hout; have := hmsi.rep_out y' hout; rw [this] at hy'; exact hne hy'
    have h1 := hmsi.rep_in y' hy'in; rw [h1] at hy'
    split at hy' <;> [exact hy_in (hy' ▸ hy'in); exact hy_in (hy' ▸ E.hrep_mem _ hy'in)]
  dsimp only [redDeg]; simp only [hz, ↓reduceIte, jN]
  let nbrsZ := (finRange n).filter fun y => st0.alive y && z != y && st0.red z y
  change nbrsZ.length ≤ bridgeDin k; have hn_nd : nbrsZ.Nodup := (jQ n).filter _
  have hdin_room := vb E.hk; have hq4 := E.hq
  have h36 : 36 * bridgeC k * bridgeB k = 2 * (18 * bridgeC k * bridgeB k) := by
    rw [show (36 : Nat) = 2 * 18 from rfl]; ac_rfl
  by_cases hz_in : z ∈ E.rp
  · obtain ⟨az, haz⟩ := vk E.D z
    have hnz_sub : nbrsZ ⊆ E.rp ++ (((finRange q).filter E.bad1).flatMap E.ow) ++
        (finRange n).filter (fun P => E.st.alive P && !vg E.D az P && E.st.red P z) := fun y hy => by
      have hyf := (mem_filter.mp hy).2; simp only [and_eq_true, jV, ne_eq] at hyf; rcases hyf with ⟨⟨hy_al, hzy⟩, hred⟩
      by_cases hy_in : y ∈ E.rp; { exact mem_append_left _ (mem_append_left _ hy_in) }
      obtain ⟨hy_st, _, _⟩ := h_out_live y hy_in hy_al; obtain ⟨b, hb⟩ := vk E.D y
      have hby := vN.mpr ⟨hy_st, hb⟩; have hba := wB hy_in hby
      by_cases hb1 : E.bad1 b = true
      · exact mem_append_left _ (mem_append_right _ (mem_flatMap.mpr ⟨b, mem_filter.mpr ⟨jP b, hb1⟩, hby⟩))
      · have hy_ne_az : (!vg E.D az y) = true := by
          by_contra hf; simp only [Bool.not_eq_true'] at hf
          have haz_b : az = b := (by by_contra hne; rw [vj E.D (Ne.symm hne) hb] at hf; exact absurd rfl hf)
          subst haz_b; rw [vR hz_in hba.1 hba.2] at haz; cases haz
        refine mem_append_right _ (mem_filter.mpr ⟨jP y, ?_⟩); simp only [and_eq_true, hy_st, hy_ne_az, true_and]
        rw [hmsi.inv.red_iff_mixed z y hz hy_al hzy] at hred; rcases hred with ⟨x', y', hx', hy', hdiff⟩
        have hy'_st := h_rep_out_eq y' y hy_in hy'
        have hy'_in_b : vg E.D b y' = true := (by rw [← E.hbi.rep_bucket b y', hy'_st]; exact hb)
        simp only [vg, jM, and_eq_true] at hy'_in_b
        rw [w8 E.hbi E.hsig_clean E.hsig_rep hmsi hz_in hx' hba.1 hba.2 (jS.mpr hb1) hy'_in_b.1 hy'_in_b.2] at hdiff
        exact wa E.tok hy_st (vQ hz_in) (Ne.symm hzy)
          ((vr E.G0 E.st y z).mpr ⟨y', y, z, hy'_st, (E.tok.alive_iff_rep y).mp hy_st,
            (E.tok.alive_iff_rep z).mp (vQ hz_in), by simpa [E.G0.symm] using hdiff⟩)
    have hlen_sub := hn_nd.length_le_of_subset hnz_sub
    have hflat_bd : (((finRange q).filter E.bad1).flatMap E.ow).length ≤ 18 * bridgeC k * bridgeB k := wC E
    have hin_bd : vu E.D E.st az z ≤ bridgeDin k / 2 := by
      have hz_raw := hz_in; dsimp only [wA.rp, vP] at hz_raw; rw [mem_append] at hz_raw
      have haz_a : 2 * E.a.val = az.val ∨ 2 * E.a.val + 1 = az.val := by
        rcases hz_raw with h | h <;> have hm := (vN.mp h).2
        · exact Or.inl (by_contra fun hne => by
            have h0 := vj E.D (a := az) (b := E.b0) (jW (Ne.symm hne)) haz; rw [h0] at hm; cases hm)
        · exact Or.inr (by_contra fun hne => by
            have h0 := vj E.D (a := az) (b := E.b1) (jW (Ne.symm hne)) haz; rw [h0] at hm; cases hm)
      exact jA (jE (E.hnoD az haz_a z (vN.mpr ⟨vQ hz_in, haz⟩))) vM
    have hlen_app : (E.rp ++ ((finRange q).filter E.bad1).flatMap E.ow ++ (finRange n).filter fun P => E.st.alive P &&
      !vg E.D az P && E.st.red P z).length =
        E.rp.length + (((finRange q).filter E.bad1).flatMap E.ow).length + vu E.D E.st az z := by
          simp only [length_append, vu, jN]
    rw [hlen_app] at hlen_sub; omega
  · obtain ⟨hz_st, _, _⟩ := h_out_live z hz_in hz; obtain ⟨b0, hb0⟩ := vk E.D z
    have hbz : z ∈ E.ow b0 := vN.mpr ⟨hz_st, hb0⟩
    let dirtyCols := (finRange q).filter fun b => b != b0 && vn E.G0 E.st (E.D.b b.castSucc) (E.D.b b.succ) z
    have hnz_sub : nbrsZ ⊆ E.rp ++ E.ow b0 ++ (dirtyCols.flatMap E.ow) ++
        (finRange n).filter (fun P => E.st.alive P && !vg E.D b0 P && E.st.red P z) := fun y hy => by
      have hyf := (mem_filter.mp hy).2; simp only [and_eq_true, jV, ne_eq] at hyf; rcases hyf with ⟨⟨hy_al, hzy⟩, hred⟩
      by_cases hy_in : y ∈ E.rp; { exact mem_append_left _ (mem_append_left _ (mem_append_left _ hy_in)) }
      obtain ⟨hy_st, _, hy_rep⟩ := h_out_live y hy_in hy_al; obtain ⟨b, hb⟩ := vk E.D y
      have hby := vN.mpr ⟨hy_st, hb⟩; by_cases hbb0 : b = b0
      · subst hbb0; exact mem_append_left _ (mem_append_left _ (mem_append_right _ hby))
      · rw [hmsi.inv.red_iff_mixed z y hz hy_al hzy] at hred; rcases hred with ⟨x', y', hx', hy', hdiff⟩
        have hx'_st := h_rep_out_eq x' z hz_in hx'; have hy'_st := h_rep_out_eq y' y hy_in hy'
        by_cases hzx : E.G0.adj x' y' = E.G0.adj z y'
        · refine mem_append_right _ (mem_filter.mpr ⟨jP y, ?_⟩)
          have hnb0 : (!vg E.D b0 y) = true := (by rw [vj E.D hbb0 hb]; rfl)
          simp only [and_eq_true, hy_st, hnb0, true_and]; rw [hzx] at hdiff
          exact wa E.tok hy_st hz_st (Ne.symm hzy) ((vr E.G0 E.st y z).mpr ⟨y', y, z, hy'_st, hy_rep,
            (E.tok.alive_iff_rep z).mp hz_st, by simpa [E.G0.symm] using hdiff⟩)
        · refine mem_append_left _ (mem_append_right _ (mem_flatMap.mpr ⟨b, mem_filter.mpr ⟨jP b, and_eq_true _
            _ |>.mpr ⟨jV.mpr hbb0, ?_⟩⟩, hby⟩))
          have hy'_in : vg E.D b y' = true := (by rw [← E.hbi.rep_bucket b y', hy'_st]; exact hb)
          simp only [vg, jM, and_eq_true] at hy'_in
          exact (vp E.G0 E.st _ _ (rh E.D b.succ) z).mpr ⟨y'.val, y'.isLt, hy'_in.1, hy'_in.2, x', z, hx'_st,
            (E.tok.alive_iff_rep z).mp hz_st, hzx⟩
    have hlen_sub := hn_nd.length_le_of_subset hnz_sub
    have hflat_bd : (dirtyCols.flatMap E.ow).length ≤ 18 * bridgeC k * bridgeB k :=
      jA (vC dirtyCols E.ow (bridgeB k) fun b _ => E.hbi.owner_le_B b)
        (jC _ (by simpa [dirtyCols, vt, jN] using E.hbi.out_dirty_le b0 z hbz))
    have hin_bd := E.hbi.in_dirty_le b0 z hbz; have hb0_bd : (E.ow b0).length ≤ bridgeB k := E.hbi.owner_le_B b0
    have hlen_app : (E.rp ++ E.ow b0 ++ dirtyCols.flatMap E.ow ++ (finRange n).filter fun P => E.st.alive P && !vg E.D
      b0 P && E.st.red P z).length =
        E.rp.length + (E.ow b0).length + (dirtyCols.flatMap E.ow).length + vu E.D E.st b0 z := by
          simp only [length_append, vu, jN]
    rw [hlen_app] at hlen_sub; omega
private theorem wE {n q k : Nat} (E : wA n q k) : ∀ (todo : List (Fin n)) (st0 : kTS n),
      w6 E.G0 E.st E.rp E.repOf st0 todo →
      ∃ st', rU E.G0 (bridgeDin k) st0 st' ∧ w6 E.G0 E.st E.rp E.repOf st' [] := by
  intro todo; induction todo with
  | nil => intro st0 hmsi; exact ⟨st0, rU.refl st0 hmsi.inv.ok_true, hmsi⟩
  | cons v vs ih =>
      intro st0 hmsi; obtain ⟨hc, hmsi1⟩ := w7 E.G0 E.st E.rp E.repOf E.hrep_mem E.hrep_idem hmsi
      have hdeg1 : trigraphMaxRedDeg (stepTrigraph E.G0 st0 (E.repOf v, v)) ≤ bridgeDin k := by
        dsimp only [trigraphMaxRedDeg]; refine qh _ _ 0 _ (fun z _ => ?_) (jG _)
        by_cases hza : (stepTrigraph E.G0 st0 (E.repOf v, v)).alive z = true
        { exact wD E vs hmsi1 z hza }; { simp [redDeg, hza] }
      obtain ⟨st', hg', hmsi'⟩ := ih (stepTrigraph E.G0 st0 (E.repOf v, v)) hmsi1
      exact ⟨st', (rU.step hc hdeg1).trans hg', hmsi'⟩
private theorem wF {n q : Nat} (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q)
    (c' : Fin (q - 1)) (hc : c'.val < 2 * a) (x : Fin n) : vg (vd D a ha) c' x = vg D ⟨c'.val, by omega⟩ x := by
  dsimp only [vg, vd, val_castSucc, val_succ]
  simp only [show c'.val ≤ 2 * a by omega, show c'.val + 1 ≤ 2 * a by omega, ↓reduceIte]; rfl
private theorem wG {n q : Nat} (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q)
    (c' : Fin (q - 1)) (hc : 2 * a < c'.val) (x : Fin n) : vg (vd D a ha) c' x = vg D ⟨c'.val + 1, by omega⟩ x := by
  dsimp only [vg, vd, val_castSucc, val_succ]
  simp only [show ¬ c'.val ≤ 2 * a by omega, show ¬ c'.val + 1 ≤ 2 * a by omega, ↓reduceIte]; rfl
private theorem wH {n q : Nat} (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q)
    (c' : Fin (q - 1)) (hc : c'.val = 2 * a) (x : Fin n) :
    vg (vd D a ha) c' x = (vg D ⟨2 * a, by omega⟩ x || vg D ⟨2 * a + 1, by omega⟩ x) := by
  rcases c' with ⟨cv, hcv⟩; dsimp only at hc; subst hc; dsimp only [vg, vd, val_castSucc, val_succ]
  simp only [show 2 * a ≤ 2 * a by omega, show ¬ 2 * a + 1 ≤ 2 * a by omega, ↓reduceIte]
  have h1 : D.b ⟨2 * a, by omega⟩ < D.b ⟨2 * a + 1, by omega⟩ := D.strict ⟨2 * a, by omega⟩
  have heq2 : D.b ⟨2 * a + 1 + 1, by omega⟩ = D.b ⟨2 * a + 2, by omega⟩ := congrArg D.b (Fin.ext rfl)
  have h2 : D.b ⟨2 * a + 1, by omega⟩ < D.b ⟨2 * a + 2, by omega⟩ := heq2 ▸ D.strict ⟨2 * a + 1, by omega⟩
  have hlo : D.b (⟨2 * a, by omega⟩ : Fin q).castSucc = D.b ⟨2 * a, by omega⟩ := congrArg D.b (Fin.ext rfl)
  have hhi : D.b (⟨2 * a, by omega⟩ : Fin q).succ = D.b ⟨2 * a + 1, by omega⟩ := congrArg D.b (Fin.ext rfl)
  have hlo1 : D.b (⟨2 * a + 1, by omega⟩ : Fin q).castSucc = D.b ⟨2 * a + 1, by omega⟩ := congrArg D.b (Fin.ext rfl)
  have hhi1 : D.b (⟨2 * a + 1, by omega⟩ : Fin q).succ = D.b ⟨2 * a + 2, by omega⟩ := congrArg D.b (Fin.ext rfl)
  rw [Bool.eq_iff_iff]; simp only [jM, or_eq_true, and_eq_true]; rw [hlo, hhi, hlo1, hhi1]; omega
private def wI {n : Nat} (p : Fin n → Bool) : List (Fin n) → Fin n → Fin n
  | [], u => u | w :: ws, u => if p w then w else wI p ws u
private theorem wJ {n : Nat} (p : Fin n → Bool) (xs : List (Fin n)) (u : Fin n)
    (hex : ∃ w ∈ xs, p w = true) : wI p xs u ∈ xs ∧ p (wI p xs u) = true := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons w ws ih =>
      dsimp only [wI]; by_cases hw : p w = true
      · simp [hw]
      · simp only [jS.mpr hw, false_eq_true, ↓reduceIte]; have hex' : ∃ y ∈ ws, p y = true := by
          obtain ⟨y, hy, hpy⟩ := hex; exact (mem_cons.mp hy).elim (fun h => absurd (h ▸ hpy) hw) (fun h => ⟨y, h, hpy⟩)
        have h := ih hex'; exact ⟨mem_cons_of_mem _ h.1, h.2⟩
private theorem wK {n : Nat} (p q : Fin n → Bool) (xs : List (Fin n)) (u v : Fin n)
    (hex : ∃ w ∈ xs, p w = true) (heq : ∀ w ∈ xs, p w = q w) : wI p xs u = wI q xs v := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons w ws ih =>
      dsimp only [wI]; have hw_eq := heq w mem_cons_self; by_cases hp : p w = true
      · have hq : q w = true := hw_eq ▸ hp; simp [hp, hq]
      · have hpf := jS.mpr hp; have hqf : q w = false := hw_eq ▸ hpf
        simp only [hpf, hqf, false_eq_true, ↓reduceIte]; have hex' : ∃ y ∈ ws, p y = true := by
          obtain ⟨y, hy, hpy⟩ := hex; exact (mem_cons.mp hy).elim (fun h => absurd (h ▸ hpy) hp) (fun h => ⟨y, h, hpy⟩)
        exact ih hex' fun y hy => heq y (mem_cons_of_mem _ hy)
private theorem wL {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {st st' : kTS n} {D : kID n q} (_hbi : vv G0 M k st q D) (a : Nat) (ha : 2 * a + 2 ≤ q)
    (repOf : Fin n → Fin n) (hmsi : w6 G0 st (vP D st a ha) repOf st' [])
    (c' : Fin (q - 1)) (hc' : c'.val ≠ 2 * a) :
    ∃ b : Fin q, b.val ≠ 2 * a ∧ b.val ≠ 2 * a + 1 ∧ b.val = (if c'.val < 2 * a then c'.val else c'.val + 1) ∧
      (∀ x, vg (vd D a ha) c' x = vg D b x) ∧
      (vd D a ha).b c'.castSucc = D.b b.castSucc ∧ (vd D a ha).b c'.succ = D.b b.succ ∧
      vm (vd D a ha) st' c' = vm D st b := by
  have hcq : c'.val < q - 1 := c'.isLt; by_cases hlt : c'.val < 2 * a
  · refine ⟨⟨c'.val, by omega⟩, by dsimp; omega, by dsimp; omega, by simp [hlt],
      fun x => wF D a ha c' hlt x, ?_, ?_, ?_⟩
    · dsimp only [vd, val_castSucc]; simp [show c'.val ≤ 2 * a by omega]
    · dsimp only [vd, val_succ]; simp [show c'.val + 1 ≤ 2 * a by omega]
    · dsimp only [vm]; congr 1; funext w; rw [wF D a ha c' hlt w]; by_cases hw : w ∈ vP D st a ha
      { rw [vR hw (by dsimp; omega) (by dsimp; omega)]; simp }; { rw [hmsi.alive_out w hw] }
  · have hgt : 2 * a < c'.val := by omega
    refine ⟨⟨c'.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega, by simp [show ¬ c'.val < 2 * a by omega],
      fun x => wG D a ha c' hgt x, ?_, ?_, ?_⟩
    · dsimp only [vd, val_castSucc]; simp [show ¬ c'.val ≤ 2 * a by omega]
    · dsimp only [vd, val_succ]; simp [show ¬ c'.val + 1 ≤ 2 * a by omega]
    · dsimp only [vm]; congr 1; funext w; rw [wG D a ha c' hgt w]; by_cases hw : w ∈ vP D st a ha
      { rw [vR hw (by dsimp; omega) (by dsimp; omega)]; simp }; { rw [hmsi.alive_out w hw] }
private theorem wM {n q : Nat} {G0 : kSG n} {D : kID n q}
    {st st' : kTS n} {a : Nat}
    (ha : 2 * a + 2 ≤ q) (repOf : Fin n → Fin n) (hmsi : w6 G0 st (vP D st a ha) repOf st' [])
    (w : Fin n) : w ∈ vm (vd D a ha) st' ⟨2 * a, by omega⟩ ↔ w ∈ vP D st a ha ∧ w = repOf w := by
  rw [vN, wH D a ha ⟨2 * a, by omega⟩ rfl w]; constructor
  · rintro ⟨hal, hor⟩
    have hal_w : st.alive w = true := (by by_contra hf; rw [hmsi.alive_out w fun hr => hf (vQ hr)] at hal; exact hf hal)
    have hw : w ∈ vP D st a ha := by
      dsimp only [vP]; rw [mem_append]
      rcases or_eq_true _ _ |>.mp hor with h1 | h2 <;> [exact Or.inl (vN.mpr ⟨hal_w, h1⟩); exact Or.inr (vN.mpr ⟨hal_w,
        h2⟩)]
    have ha_in := (hmsi.alive_in w hw).mp hal; simp at ha_in; exact ⟨hw, ha_in⟩
  · rintro ⟨hw, hrw⟩; refine ⟨(hmsi.alive_in w hw).mpr (Or.inl hrw), ?_⟩
    dsimp only [vP] at hw; rw [mem_append] at hw; rcases hw with h1 | h2
    { exact or_eq_true _ _ |>.mpr (Or.inl (vN.mp h1).2) }; { exact or_eq_true _ _ |>.mpr (Or.inr (vN.mp h2).2) }
private theorem wN {n q : Nat} {G0 : kSG n} {D : kID n q}
    {st st' : kTS n} {a : Nat}
    {ha : 2 * a + 2 ≤ q} {repOf : Fin n → Fin n} (hmsi : w6 G0 st (vP D st a ha) repOf st' [])
    {x : Fin n} (hx : st.rep x ∈ vP D st a ha) : st'.rep x = repOf (st.rep x) := by
  have := hmsi.rep_in x hx; simp at this; exact this
private theorem wO {n q : Nat} {G0 : kSG n} {D : kID n q}
    {st st' : kTS n} {a : Nat}
    {ha : 2 * a + 2 ≤ q} {repOf : Fin n → Fin n} (hrep_mem : ∀ u ∈ vP D st a ha, repOf u ∈ vP D st a ha)
    (hmsi : w6 G0 st (vP D st a ha) repOf st' []) {x u : Fin n}
    (hu : u ∉ vP D st a ha) (hrx : st'.rep x = u) : st.rep x = u := by
  by_contra hne; have hxin : st.rep x ∈ vP D st a ha :=  (by by_contra ho; rw [hmsi.rep_out x ho] at hrx; exact hne hrx)
  rw [wN hmsi hxin] at hrx; exact hu (hrx ▸ hrep_mem _ hxin)
private theorem wP {n q k : Nat} {G0 : kSG n} {M : Nat → Nat → Bool}
    {D : kID n q} {st : kTS n} (hbi : vv G0 M k st q D) {a : Nat} (ha : 2 * a + 2 ≤ q)
    (x : Fin n) : vg (vd D a ha) ⟨2 * a, by omega⟩ x = true ↔ st.rep x ∈ vP D st a ha := by
  rw [wH D a ha ⟨2 * a, by omega⟩ rfl x, or_eq_true,
    ← hbi.rep_bucket ⟨2 * a, by omega⟩ x, ← hbi.rep_bucket ⟨2 * a + 1, by omega⟩ x]
  dsimp only [vP]; rw [mem_append, vN, vN]
  have hal : st.alive (st.rep x) = true :=  (by rw [hbi.trigraph_ok.alive_iff_rep, hbi.trigraph_ok.rep_idem])
  simp [hal]
private theorem wQ {n q k : Nat} (E : wA n q k) {st' : kTS n} (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) :
    ∀ b' : Fin (q - 1), ∀ Q ∈ vm E.D' st' b', vu E.D' st' b' Q ≤ bridgeDin k / 2 + 18 * bridgeC k * bridgeB k :=
  fun b' Q hQ => by
  dsimp only [vu]; have hq4 := E.hq; by_cases hb' : b'.val = 2 * E.a.val
  · have heqb : b' = ⟨2 * E.a.val, by omega⟩ := Fin.ext hb'
    have hQ_raw := ((wM E.ha E.repOf hmsi Q).mp (heqb ▸ hQ)).1; have hQ_al' := (vN.mp hQ).1
    let L1 := ((finRange q).filter E.bad1).flatMap E.ow
    let L2 := E.rp.flatMap fun u0 => (finRange n).filter (fun P => E.st.alive P && !vg E.D (if vg E.D E.b0 u0 then E.b0
                                       else E.b1) P && E.st.red P u0)
    have hsub : (finRange n).filter (fun P => st'.alive P && !vg E.D' b' P && st'.red P Q) ⊆ L1 ++ L2 := fun P' hP' =>
      by
      have hP'f := (mem_filter.mp hP').2; simp only [and_eq_true, Bool.not_eq_true'] at hP'f
      rcases hP'f with ⟨⟨hP'_al', hP'_nb⟩, hP'_red⟩
      have hP'_out : P' ∉ E.rp := fun hr => by
        have ht := (wP E.hbi E.ha P').mpr (by rwa [(E.tok.alive_iff_rep P').mp (vQ hr)])
        rw [show vg E.D' b' P' = true from heqb ▸ ht] at hP'_nb; cases hP'_nb
      have hP'_al : E.st.alive P' = true := (by rwa [← hmsi.alive_out P' hP'_out])
      obtain ⟨bP, hbP⟩ := vk E.D P'; have hP'_ow := vN.mpr ⟨hP'_al, hbP⟩; have hbP_ne := wB hP'_out hP'_ow
      by_cases hbadP : E.bad1 bP = true
      · exact mem_append_left _ (mem_flatMap.mpr ⟨bP, mem_filter.mpr ⟨jP bP, hbadP⟩, hP'_ow⟩)
      · have hPQ : P' ≠ Q := fun heq => hP'_out (heq ▸ hQ_raw)
        obtain ⟨x, y, hx, hy, hdiff⟩ := (hmsi.inv.red_iff_mixed P' Q hP'_al' hQ_al' hPQ).mp hP'_red
        have hy_in : E.st.rep y ∈ E.rp := (by by_contra ho; rw [hmsi.rep_out y ho] at hy; exact ho (hy ▸ hQ_raw))
        have hsig_eq : E.sig (E.st.rep y) = E.sig Q := by
          rw [← show E.repOf (E.st.rep y) = Q by rw [← wN hmsi hy_in]; exact hy]; exact (E.hsig_rep _ hy_in).symm
        have hP'_bnds := hbP; simp only [vg, jM, and_eq_true] at hP'_bnds
        have hadj_sym := E.hsig_clean (E.st.rep y) Q hy_in hQ_raw hsig_eq bP hbP_ne.1 hbP_ne.2 (jS.mpr hbadP) P'.val
          P'.isLt hP'_bnds.1 hP'_bnds.2
        rw [E.G0.symm (E.st.rep y) P', E.G0.symm Q P'] at hadj_sym
        have hred_o : E.st.red P' (E.st.rep y) = true := (E.tok.red_iff_mixed P' (E.st.rep y) hP'_al (qp E.tok y)
          (fun h => hP'_out (h ▸ hy_in))).mpr ⟨x, y, wO E.hrep_mem hmsi hP'_out hx, rfl, by rwa [hadj_sym]⟩
        have hnb_y0 : (!vg E.D (if vg E.D E.b0 (E.st.rep y) then ⟨2 * E.a.val, by omega⟩ else ⟨2 * E.a.val + 1, by
          omega⟩) P') = true := by
          split <;> [rw [vj E.D (jW hbP_ne.1) hbP]; rw [vj E.D (jW hbP_ne.2) hbP]] <;> rfl
        exact mem_append_right _ (mem_flatMap.mpr ⟨E.st.rep y, hy_in, mem_filter.mpr ⟨jP P',
          by simp [hP'_al, hnb_y0, hred_o]⟩⟩)
    have hl1 : L1.length ≤ 18 * bridgeC k * bridgeB k := wC E; have hdin_room := vb E.hk
    have hl2 : L2.length ≤ bridgeDin k / 2 := by
      refine jA (vC E.rp _ (vJ k) fun u0 hu0 => ?_)
        (jA (jC _ (vT E.hbi E.a.val E.ha)) vL)
      rw [← jN]; rcases mem_append.mp hu0 with h1 | h2
      · simp only [(vN.mp h1).2, ↓reduceIte]; exact jE (E.hnoD E.b0 (Or.inl rfl) u0 h1)
      · have hne_b : E.b1 ≠ ⟨2 * E.a.val, by omega⟩ := jW (by dsimp; omega)
        simp only [vj E.D hne_b (vN.mp h2).2, false_eq_true, ↓reduceIte]; exact jE (E.hnoD E.b1 (Or.inr rfl) u0 h2)
    rw [jN]; have hsub_len := ((jQ n).filter _).length_le_of_subset hsub; rw [length_append] at hsub_len
    exact jA hsub_len (by omega)
  · obtain ⟨bo, hbo1, hbo2, _, hbi_eq, _, _, how_b⟩ := wL E.hbi E.a.val E.ha E.repOf hmsi b' hb'
    have hQ_old : Q ∈ E.ow bo := (by dsimp only [wA.ow]; exact how_b ▸ hQ)
    have hQ_out : Q ∉ E.rp := fun hr => by rw [vN] at hQ_old; rw [vR hr hbo1 hbo2] at hQ_old; cases hQ_old.2
    have hQ_al' := (vN.mp hQ).1; have hQ_al := (vN.mp hQ_old).1
    have hst_red_out : ∀ P', P' ∉ E.rp → (st'.alive P' && !vg E.D' b' P' && st'.red P' Q) = true →
        (E.st.alive P' && !vg E.D bo P' && E.st.red P' Q) = true := fun P' hP'_in hP'f => by
      simp only [and_eq_true, Bool.not_eq_true'] at hP'f; rcases hP'f with ⟨⟨hP'_al', _⟩, hP'_red⟩
      have hP'_al : E.st.alive P' = true := (by rwa [← hmsi.alive_out P' hP'_in])
      have hPQ : P' ≠ Q := fun heq => by subst heq; exact absurd hP'_red (by rw [hmsi.inv.red_irrefl P']; simp)
      obtain ⟨x, y, hx, hy, hdiff⟩ := (hmsi.inv.red_iff_mixed P' Q hP'_al' hQ_al' hPQ).mp hP'_red
      have hred_o := (E.tok.red_iff_mixed P' Q hP'_al hQ_al hPQ).mpr
        ⟨x, y, wO E.hrep_mem hmsi hP'_in hx, wO E.hrep_mem hmsi hQ_out hy, hdiff⟩
      simp [hP'_al, show vg E.D bo P' = false by rwa [← hbi_eq], hred_o]
    by_cases hdq : vu E.D E.st bo Q < vJ k
    · have hsub : (finRange n).filter (fun P => st'.alive P && !vg E.D' b' P && st'.red P Q) ⊆
          vm E.D' st' ⟨2 * E.a.val, by omega⟩ ++ (finRange n).filter (fun P => E.st.alive P && !vg E.D bo P && E.st.red
            P Q) := fun P' hP' => by
        have hP'f := (mem_filter.mp hP').2; by_cases hP'_in : P' ∈ E.rp
        · have hP'_al' := (and_eq_true _ _ |>.mp (and_eq_true _ _ |>.mp hP'f).1).1
          exact mem_append_left _ ((wM E.ha E.repOf hmsi P').mpr ⟨hP'_in,
            by have := (hmsi.alive_in P' hP'_in).mp hP'_al'; simp at this; exact this⟩)
        · exact mem_append_right _ (mem_filter.mpr ⟨jP P', hst_red_out P' hP'_in hP'f⟩)
      rw [jN]; have hl := ((jQ n).filter _).length_le_of_subset hsub; rw [length_append] at hl
      have hB1 : (vm E.D' st' ⟨2 * E.a.val, by omega⟩).length ≤ bridgeB k := jA (((jQ n).filter _).length_le_of_subset
        fun w hw => by
        obtain ⟨hw_r, hrw⟩ := (wM E.ha E.repOf hmsi w).mp hw; exact mem_filter.mpr ⟨hw_r, jU.mpr hrw⟩) E.hkeep_le
      have := vM (k := k); have := Nat.le_mul_of_pos_left (bridgeB k) (by have := vK E.hk; omega : 1 ≤ 18 * bridgeC k)
      dsimp only [vu] at hdq; rw [jN] at hdq; exact jA hl (by omega)
    · have hdq_ge : vJ k ≤ vu E.D E.st bo Q := jL hdq
      let f : Fin n → Fin n := fun P' => if P' ∈ E.rp then wI (fun u0 => E.repOf u0 == P' && E.st.red u0 Q) E.rp P' else
                                           P'
      have hf_sp : ∀ z, (st'.alive z && !vg E.D' b' z && st'.red z Q) = true → z ∈ E.rp →
          f z ∈ E.rp ∧ E.repOf (f z) = z ∧ E.st.red (f z) Q = true := fun z hz hzr => by
        have hex : ∃ u0 ∈ E.rp, E.repOf u0 = z ∧ E.st.red u0 Q = true := by
          simp only [and_eq_true, Bool.not_eq_true'] at hz; rcases hz with ⟨⟨hz_al', _⟩, hz_red⟩
          obtain ⟨x, y, hx, hy, hdiff⟩ := (hmsi.inv.red_iff_mixed z Q hz_al' hQ_al' (fun h => hQ_out (h ▸ hzr))).mp
            hz_red
          have hx_in : E.st.rep x ∈ E.rp := (by by_contra ho; rw [hmsi.rep_out x ho] at hx; exact ho (hx ▸ hzr))
          have hx_rep : E.repOf (E.st.rep x) = z := (by rw [← wN hmsi hx_in]; exact hx)
          refine ⟨E.st.rep x, hx_in, hx_rep, ?_⟩; by_contra hnf
          have hadj_x : E.G0.adj x y = E.G0.adj (E.st.rep x) Q := by
            by_contra hne
            exact hnf ((E.tok.red_iff_mixed (E.st.rep x) Q (qp E.tok x) hQ_al (fun h => hQ_out (h ▸ hx_in))).mpr ⟨x, y,
              rfl, wO E.hrep_mem hmsi hQ_out hy, hne⟩)
          have hadj_P : E.G0.adj (E.st.rep x) Q = E.G0.adj z Q := by
            have hsig_eq : E.sig (E.st.rep x) = E.sig z := (by rw [← hx_rep]; exact (E.hsig_rep _ hx_in).symm)
            by_cases hbadb : E.bad1 bo = true
            · exact E.hsig_danger (E.st.rep x) z hx_in hzr hsig_eq bo hbadb Q hQ_old hdq_ge
            · have hQb := (vN.mp hQ_old).2; simp only [vg, jM, and_eq_true] at hQb
              exact E.hsig_clean (E.st.rep x) z hx_in hzr hsig_eq bo hbo1 hbo2 (jS.mpr hbadb) Q.val Q.isLt hQb.1 hQb.2
          exact hdiff (hadj_x.trans hadj_P)
        obtain ⟨u0, hu0, hr0, hs0⟩ := hex
        have hsp := wJ (fun u => E.repOf u == z && E.st.red u Q) E.rp z ⟨u0, hu0, by simp [hr0, hs0]⟩
        simp only [f, hzr, ↓reduceIte, and_eq_true, jU] at hsp ⊢; exact ⟨hsp.1, hsp.2⟩
      exact jA (vF (fun P => st'.alive P && !vg E.D' b' P && st'.red P Q)
        (fun P => E.st.alive P && !vg E.D bo P && E.st.red P Q) f
        (fun x y hx hy hxy => by
          by_cases hxr : x ∈ E.rp <;> by_cases hyr : y ∈ E.rp
          · rw [← (hf_sp x hx hxr).2.1, ← (hf_sp y hy hyr).2.1, hxy]
          · have hm : f y ∈ E.rp := hxy ▸ (hf_sp x hx hxr).1; simp [f, hyr] at hm
          · have hm : f x ∈ E.rp := hxy.symm ▸ (hf_sp y hy hyr).1; simp [f, hxr] at hm
          · simpa [f, hxr, hyr] using hxy)
        (fun P' hP' => by
          by_cases hP'_in : P' ∈ E.rp
          · obtain ⟨h1, _, h3⟩ := hf_sp P' hP' hP'_in; dsimp only [f] at h1 h3 ⊢
            simp only [hP'_in, ↓reduceIte] at h1 h3 ⊢
            exact and_eq_true _ _ |>.mpr ⟨and_eq_true _ _ |>.mpr ⟨vQ h1, by rw [vR h1 hbo1 hbo2]; rfl⟩, h3⟩
          · simpa [f, hP'_in] using hst_red_out P' hP'_in hP')) (by simpa [vu] using E.hbi.in_dirty_le bo Q hQ_old)
private theorem wR {n q : Nat} (D : kID n q) (a : Nat) (ha : 2 * a + 2 ≤ q)
    {c' : Fin (q - 1)} (hc' : c'.val = 2 * a) :
    (vd D a ha).b c'.castSucc = D.b ⟨2 * a, by omega⟩ ∧
      (vd D a ha).b c'.succ = D.b ⟨2 * a + 2, by omega⟩ := by
  rcases c' with ⟨_, _⟩; dsimp only at hc'; subst hc'; constructor <;> simp [vd, show ¬ 2 * a + 1 ≤ 2 * a by omega]
private theorem wS {n q k : Nat} (E : wA n q k) {st' : kTS n}
    (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) {u' : Fin n} (hu' : u' ∈ E.rp) {b' : Fin (q - 1)}
    (hdir : vn E.G0 st' (E.D'.b b'.castSucc) (E.D'.b b'.succ) u' = true) :
    ∀ b : Fin q, b.val ≠ 2 * E.a.val → b.val ≠ 2 * E.a.val + 1 →
      E.D'.b b'.castSucc = E.D.b b.castSucc → E.D'.b b'.succ = E.D.b b.succ → E.bad1 b = true := by
  intro b hba1 hba2 hbc0 hbc1; by_contra hnf; have hbf := jS.mpr hnf
  obtain ⟨c, hc, hcb0, hcb1, x1, x2, hx1, hx2, hdif⟩ := (vp E.G0 st' _ _ (rh E.D' b'.succ) u').mp hdir
  rw [hbc0] at hcb0; rw [hbc1] at hcb1
  exact hdif ((w8 E.hbi E.hsig_clean E.hsig_rep hmsi hu' hx1 hba1 hba2 hbf hcb0 hcb1).trans
    (w8 E.hbi E.hsig_clean E.hsig_rep hmsi hu' hx2 hba1 hba2 hbf hcb0 hcb1).symm)
private theorem wT {n q k : Nat} (E : wA n q k) {st' : kTS n}
    (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) {u' : Fin n} (hu'_out : u' ∉ E.rp)
    {b' : Fin (q - 1)} (hb' : b'.val = 2 * E.a.val) (hdir : vn E.G0 st' (E.D'.b b'.castSucc) (E.D'.b b'.succ) u' = true)
      :
    vn E.G0 E.st (E.D.b E.b0.castSucc) (E.D.b E.b1.castSucc) u' = true ∨
      vn E.G0 E.st (E.D.b E.b1.castSucc) (E.D.b E.b2) u' = true := by
  have ha := E.ha; obtain ⟨c, hc, hcb0, hcb1, x1, x2, hx1, hx2, hdif⟩ := (vp E.G0 st' _ _ (rh E.D' b'.succ) u').mp hdir
  obtain ⟨hbc0, hbc1⟩ := wR E.D E.a.val E.ha hb'; rw [hbc0] at hcb0; rw [hbc1] at hcb1
  have hx1o := wO E.hrep_mem hmsi hu'_out hx1; have hx2o := wO E.hrep_mem hmsi hu'_out hx2
  by_cases hltc : c < E.D.b E.b1.castSucc
  · exact Or.inl ((vp E.G0 E.st _ _ (rh E.D ⟨2 * E.a.val + 1, by omega⟩) u').mpr ⟨c, hc, hcb0, hltc, x1, x2, hx1o, hx2o,
      hdif⟩)
  · exact Or.inr ((vp E.G0 E.st _ _ (rh E.D ⟨2 * E.a.val + 2, by omega⟩) u').mpr ⟨c, hc, jL hltc, hcb1, x1, x2, hx1o,
      hx2o, hdif⟩)
private theorem wU {n q k : Nat} (E : wA n q k) {st' : kTS n}
    (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) (c' : Fin (q - 1)) (x : Fin n) :
    vg E.D' c' (st'.rep x) = vg E.D' c' x := by
  have ha := E.ha; by_cases hx_in : E.st.rep x ∈ E.rp
  · have hst'x := wN hmsi hx_in; have hr_in := E.hrep_mem _ hx_in
    rcases Nat.lt_trichotomy c'.val (2 * E.a.val) with hlt | heq | hgt
    · rw [wF E.D E.a.val E.ha c' hlt, wF E.D E.a.val E.ha c' hlt, hst'x, ← E.hbi.rep_bucket ⟨c'.val, by omega⟩ x]
      rw [vR hr_in (by dsimp; omega) (by dsimp; omega), vR hx_in (by dsimp; omega) (by dsimp; omega)]
    · have h1 := (wP E.hbi E.ha x).mpr hx_in
      have h2 := (wP E.hbi E.ha (st'.rep x)).mpr
        (by rw [hst'x, (E.hbi.trigraph_ok.alive_iff_rep _).mp (vQ hr_in)]; exact hr_in)
      rw [show c' = ⟨2 * E.a.val, by omega⟩ from Fin.ext heq, h1, h2]
    · rw [wG E.D E.a.val E.ha c' hgt, wG E.D E.a.val E.ha c' hgt, hst'x, ← E.hbi.rep_bucket ⟨c'.val + 1, by omega⟩ x]
      rw [vR hr_in (by dsimp; omega) (by dsimp; omega), vR hx_in (by dsimp; omega) (by dsimp; omega)]
  · rw [hmsi.rep_out x hx_in]; rcases Nat.lt_trichotomy c'.val (2 * E.a.val) with hlt | heq | hgt
    · rw [wF E.D E.a.val E.ha c' hlt, wF E.D E.a.val E.ha c' hlt, E.hbi.rep_bucket ⟨c'.val, by omega⟩ x]
    · have h1 : vg E.D' c' x = false := jS.mpr fun ht =>
        hx_in ((wP E.hbi E.ha x).mp (by rwa [show (⟨2 * E.a.val, by omega⟩ : Fin (q - 1)) = c' from Fin.ext heq.symm]))
      have h2 : vg E.D' c' (E.st.rep x) = false := by
        rw [show c' = ⟨2 * E.a.val, by omega⟩ from Fin.ext heq, wH E.D E.a.val E.ha ⟨2 * E.a.val, by omega⟩ rfl] at h1 ⊢
        rwa [E.hbi.rep_bucket E.b0 x, E.hbi.rep_bucket E.b1 x]
      rw [h1, h2]
    · rw [wG E.D E.a.val E.ha c' hgt, wG E.D E.a.val E.ha c' hgt, E.hbi.rep_bucket ⟨c'.val + 1, by omega⟩ x]
private theorem wV {n q k : Nat} (E : wA n q k) {st' : kTS n}
    (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) {u' : Fin n} (hu'_out : u' ∉ E.rp) {b' : Fin (q - 1)}
    {bo : Fin q} (hbc0 : E.D'.b b'.castSucc = E.D.b bo.castSucc) (hbc1 : E.D'.b b'.succ = E.D.b bo.succ)
    (hdir : vn E.G0 st' (E.D'.b b'.castSucc) (E.D'.b b'.succ) u' = true) :
    vn E.G0 E.st (E.D.b bo.castSucc) (E.D.b bo.succ) u' = true := by
  obtain ⟨c, hc, hcb0, hcb1, x1, x2, hx1, hx2, hdif⟩ := (vp E.G0 st' _ _ (rh E.D' b'.succ) u').mp hdir
  rw [hbc0] at hcb0; rw [hbc1] at hcb1
  exact (vp E.G0 E.st _ _ (rh E.D bo.succ) u').mpr
    ⟨c, hc, hcb0, hcb1, x1, x2, wO E.hrep_mem hmsi hu'_out hx1, wO E.hrep_mem hmsi hu'_out hx2, hdif⟩
private theorem wW {n q k : Nat} (E : wA n q k) {st' : kTS n}
    (hmsi : w6 E.G0 E.st E.rp E.repOf st' []) : vv E.G0 E.M k st' (q - 1) E.D' := by
  have hq4 := E.hq; have ha := E.ha
  have hbad1_bd : (finRange q).countP E.bad1 ≤ 18 * bridgeC k := by rw [w9 E.M E.D (by omega) E.a E.ha]; exact E.n1a_le
  let ba0 : Fin q := ⟨2 * E.a.val, by omega⟩; let ba1 : Fin q := ⟨2 * E.a.val + 1, by omega⟩
  let mapO := wL E.hbi E.a.val E.ha E.repOf hmsi; let howA := wM E.ha E.repOf hmsi
  have how_out : ∀ {a' : Fin (q - 1)}, a'.val ≠ 2 * E.a.val → ∀ {u' : Fin n}, u' ∈ vm E.D' st' a' →
      ∃ ao : Fin q, ao.val ≠ 2 * E.a.val ∧ ao.val ≠ 2 * E.a.val + 1 ∧ ao.val = (if a'.val < 2 * E.a.val then a'.val else
        a'.val + 1) ∧
        E.D'.b a'.castSucc = E.D.b ao.castSucc ∧ E.D'.b a'.succ = E.D.b ao.succ ∧ u' ∈ vm E.D E.st ao ∧ u' ∉ E.rp := by
    intro a' ha' u' hu'; obtain ⟨ao, hao1, hao2, hao_eq, _, hac0, hac1, how_a⟩ := mapO a' ha'
    have ho : u' ∈ vm E.D E.st ao := how_a ▸ hu'
    exact ⟨ao, hao1, hao2, hao_eq, hac0, hac1, ho, fun hr => by rw [vN] at ho; rw [vR hr hao1 hao2] at ho; cases ho.2⟩
  refine ⟨hmsi.inv, wU E hmsi, fun c' => ?_, fun c' => ?_, fun a' b' hba hnm u' hu' => ?_, fun a' u' hu' => ?_, wQ E
                                           hmsi⟩
  · by_cases hc' : c'.val = 2 * E.a.val
    · match h0 : vm E.D E.st ba0 with
      | [] => exact absurd h0 (E.hbi.owner_nonempty ba0)
      | u :: _ => have hu : u ∈ E.rp := mem_append_left _ (h0 ▸ mem_cons_self)
                  have hrm := (howA (E.repOf u)).mpr ⟨E.hrep_mem u hu, (E.hrep_idem u hu).symm⟩
                  intro hemp; rw [← show c' = ⟨2 * E.a.val, by omega⟩ from Fin.ext hc', hemp] at hrm; simp at hrm
    · obtain ⟨b, _, _, _, _, _, _, how⟩ := mapO c' hc'; rw [how]; exact E.hbi.owner_nonempty b
  · by_cases hc' : c'.val = 2 * E.a.val
    · rw [show c' = ⟨2 * E.a.val, by omega⟩ from Fin.ext hc']
      exact jA (((jQ n).filter _).length_le_of_subset fun w hw => by
        obtain ⟨hw_r, hrw⟩ := (howA w).mp hw; exact mem_filter.mpr ⟨hw_r, jU.mpr hrw⟩) E.hkeep_le
    · obtain ⟨b, _, _, _, _, _, _, how⟩ := mapO c' hc'; rw [how]; exact E.hbi.owner_le_B b
  · by_contra ht; have hbt := Bool.eq_true_of_not_eq_false ht; by_cases ha' : a'.val = 2 * E.a.val
    · obtain ⟨b, hba1, hba2, _, _, hbc0, hbc1, _⟩ := mapO b' (fun heq => hba (Fin.ext (heq.trans ha'.symm)))
      obtain ⟨hac0, hac1⟩ := wR E.D E.a.val E.ha ha'
      have hu'_r := ((howA u').mp (by rwa [show (⟨2 * E.a.val, by omega⟩ : Fin (q - 1)) = a' from Fin.ext ha'.symm])).1
      exact hnm (by rw [hac0, hac1, hbc0, hbc1]; exact (isMixedRectB_eq_true E.M _ _ _ _).mp (wS E hmsi hu'_r hbt b hba1
                      hba2 hbc0 hbc1))
    · obtain ⟨ao, hao1, hao2, hao_eq, hac0, hac1, hu'_old, hu'_out⟩ := how_out ha' hu'
      by_cases hb' : b'.val = 2 * E.a.val
      · obtain ⟨hbc0, hbc1⟩ := wR E.D E.a.val E.ha hb'; rcases wT E hmsi hu'_out hb' hbt with h0 | h1
        · exact Bool.false_ne_true.symm (h0.symm.trans (E.hbi.nonMixed_clean ao ba0 (jW (Ne.symm hao1)) (fun hm => hnm
            (by dsimp only [Fin.castSucc, Fin.succ] at hm; rw [hac0, hac1, hbc0, hbc1]; exact isMixedRect_mono (jF _)
                  (jF _) (jF _) (jE (E.D.strict E.b1)) hm)) u' hu'_old))
        · exact Bool.false_ne_true.symm (h1.symm.trans (E.hbi.nonMixed_clean ao ba1 (jW (Ne.symm hao2)) (fun hm => hnm
            (by dsimp only [Fin.castSucc, Fin.succ] at hm; rw [hac0, hac1, hbc0, hbc1]; exact isMixedRect_mono (jF _)
                  (jF _) (jE (E.D.strict E.b0)) (jF _) hm)) u' hu'_old))
      · obtain ⟨bo, _, _, hbo_eq, _, hbc0, hbc1, _⟩ := mapO b' hb'
        have hba_o : bo ≠ ao := fun heq => by
          apply hba; apply Fin.ext; have := congrArg Fin.val heq; rw [hao_eq, hbo_eq] at this
          split at this <;> split at this <;> omega
        exact Bool.false_ne_true.symm ((wV E hmsi hu'_out hbc0 hbc1 hbt).symm.trans (E.hbi.nonMixed_clean ao bo hba_o
          (fun hm => hnm (by rwa [hac0, hac1, hbc0, hbc1])) u' hu'_old))
  · dsimp only [vt]; by_cases ha' : a'.val = 2 * E.a.val
    · have hu'_r := ((howA u').mp (by rwa [show (⟨2 * E.a.val, by omega⟩ : Fin (q - 1)) = a' from Fin.ext ha'.symm])).1
      let f : Fin (q - 1) → Fin q := fun b' => if b'.val < 2 * E.a.val then ⟨b'.val, by omega⟩ else ⟨b'.val + 1, by
        omega⟩
      refine jA (vF _ E.bad1 f (fun x y hx hy hxy => by
          simp only [and_eq_true, jV, ne_eq] at hx hy; have hv := congrArg Fin.val hxy; dsimp only [f] at hv
          have : x.val ≠ 2 * E.a.val := fun h => hx.1 (Fin.ext (h.trans ha'.symm))
          have : y.val ≠ 2 * E.a.val := fun h => hy.1 (Fin.ext (h.trans ha'.symm))
          split at hv <;> split at hv <;> exact Fin.ext (by dsimp at hv; omega))
        (fun b' hb' => by
          simp only [and_eq_true, jV, ne_eq] at hb'
          obtain ⟨bo, hba1, hba2, hbo_eq, _, hbc0, hbc1, _⟩ := mapO b' (fun h => hb'.1 (Fin.ext (h.trans ha'.symm)))
          rw [show f b' = bo from Fin.ext (by dsimp only [f]; split <;> simp [*])]
          exact wS E hmsi hu'_r hb'.2 bo hba1 hba2 hbc0 hbc1)) hbad1_bd
    · obtain ⟨ao, hao1, hao2, hao_eq, _, _, hu'_old, hu'_out⟩ := how_out ha' hu'
      have hne0 : ba0 ≠ ao := jW (Ne.symm hao1); have hne1 : ba1 ≠ ao := jW (Ne.symm hao2)
      let f : Fin (q - 1) → Fin q := fun b' => if b'.val < 2 * E.a.val then ⟨b'.val, by omega⟩
        else if b'.val = 2 * E.a.val then (if vn E.G0 E.st (E.D.b ⟨2 * E.a.val, by omega⟩) (E.D.b ⟨2 * E.a.val + 1, by
          omega⟩) u' then ba0 else ba1) else ⟨b'.val + 1, by omega⟩
      have hfv : ∀ z : Fin (q - 1), (z.val < 2 * E.a.val ∧ (f z).val = z.val) ∨ (z.val = 2 * E.a.val ∧ ((f z).val = 2 *
        E.a.val ∨ (f z).val = 2 * E.a.val + 1)) ∨ (2 * E.a.val < z.val ∧ (f z).val = z.val + 1) := fun z => by
        dsimp only [f]; by_cases h1 : z.val < 2 * E.a.val; { exact Or.inl ⟨h1, by simp [h1]⟩ }
        by_cases h2 : z.val = 2 * E.a.val
        · refine Or.inr (Or.inl ⟨h2, ?_⟩); simp only [h2, ↓reduceIte]
          by_cases hc : vn E.G0 E.st (E.D.b ⟨2 * E.a.val, by omega⟩) (E.D.b ⟨2 * E.a.val + 1, by omega⟩) u' = true <;>
            simp [ba0, ba1, hc]
        exact Or.inr (Or.inr ⟨by omega, by simp [h1, h2]⟩)
      refine jA (vF _ (fun b => b != ao && vn E.G0 E.st (E.D.b b.castSucc) (E.D.b b.succ) u') f
        (fun x y _ _ hxy => by
          have hv := congrArg Fin.val hxy
          rcases hfv x with _ | _ | _ <;> rcases hfv y with _ | _ | _ <;> exact Fin.ext (by omega))
        (fun b' hb' => by
          simp only [and_eq_true, jV, ne_eq] at hb'; by_cases hb'2 : b'.val = 2 * E.a.val
          · rcases wT E hmsi hu'_out hb'2 hb'.2 with h0 | h1 <;> (dsimp only [f]; simp only [hb'2, show ¬ 2 * E.a.val <
              2 * E.a.val by omega, ↓reduceIte])
            · change vn E.G0 E.st (E.D.b ⟨2 * E.a.val, by omega⟩) (E.D.b ⟨2 * E.a.val + 1, by omega⟩) u' = true at h0
              simp [ba0, h0, hne0]
            · change vn E.G0 E.st (E.D.b ⟨2 * E.a.val + 1, by omega⟩) (E.D.b ⟨2 * E.a.val + 1 + 1, by omega⟩) u' =
                true at h1
              by_cases hd0 : vn E.G0 E.st (E.D.b ⟨2 * E.a.val, by omega⟩) (E.D.b ⟨2 * E.a.val + 1, by omega⟩) u' = true
                <;> [simp [ba0, hd0, hne0]; simp [ba0, ba1, jS.mpr hd0, h1, hne1]]
          · obtain ⟨bo, _, _, hbo_eq, _, hbc0, hbc1, _⟩ := mapO b' hb'2
            have hbo_ao : bo ≠ ao := fun heq => hb'.1 (Fin.ext
              (by have := congrArg Fin.val heq; rw [hbo_eq, hao_eq] at this; split at this <;> split at this <;> omega))
            rw [show f b' = bo from Fin.ext (by dsimp only [f]; by_cases hlt : b'.val < 2 * E.a.val <;> simp [*])]
            simp [hbo_ao, wV E hmsi hu'_out hbc0 hbc1 hb'.2])) (by simpa [vt] using E.hbi.out_dirty_le ao u' hu'_old)
private theorem wX {n q k : Nat} (M : Nat → Nat → Bool) (D : kID n q) (_hk : 2 ≤ k)
    (hq : 4 ≤ q) (a : Fin (q / 2)) (ha : 2 * a.val + 2 ≤ q) (hmix : wd M (ve D (by omega : 2 ≤ q)) D a.val +
      wd M (ve D (by omega : 2 ≤ q)) (ve D (by omega : 2 ≤ q)) a.val +
      wd M (ve D (by omega : 2 ≤ q)) (vf D (by omega : 2 ≤ q)) a.val < 18 * bridgeC k) :
    ((finRange q).filter fun j => wy M D a.val j.val ha j.isLt && !vU M D a.val ha j).length ≤
      36 * bridgeC k + 4 := by
  have hq2 : 2 ≤ q := (by omega); let R_ev := ve D hq2; let C_od := vf D hq2
  have hs1 : ((finRange q).filter fun j => wy M D a.val j.val ha j.isLt && !vU M D a.val ha j).length ≤
      (finRange q).countP (fun j => wy M D a.val j.val ha j.isLt) := by
    rw [← jN]; exact List.countP_mono_left fun j _ h => (and_eq_true _ _ |>.mp h).1
  let p_anc (j : Fin q) := (j.val == 0) || (j.val == 2 * a.val) || (j.val == 2 * a.val + 1) || (j.val == 2 * a.val + 2)
  let p_b1 := vU M D a.val ha
  let p_b1p (j : Fin q) := if _ : 1 ≤ j.val then isMixedRectB M (D.b ⟨2 * a.val, by omega⟩)
    (D.b ⟨2 * a.val + 2, by omega⟩) (D.b ⟨j.val - 1, by omega⟩) (D.b ⟨j.val, by omega⟩) else false
  let p_b2p (j : Fin q) := if _ : 1 ≤ j.val then isMixedRectB M (D.b ⟨2 * a.val, by omega⟩)
    (D.b ⟨2 * a.val + 2, by omega⟩) (D.b ⟨j.val - 1, by omega⟩) (D.b ⟨j.val + 1, by omega⟩) else false
  have hanc : (finRange q).countP p_anc ≤ 4 := by
    have h1 := v1 (finRange q) (fun j : Fin q => (j.val == 0) || (j.val == 2 * a.val) || (j.val == 2 * a.val + 1)) (fun
      j : Fin q => j.val == 2 * a.val + 2)
    have h2 := v1 (finRange q) (fun j : Fin q => (j.val == 0) || (j.val == 2 * a.val)) (fun j : Fin q => j.val == 2 *
      a.val + 1)
    have h3 := v1 (finRange q) (fun j : Fin q => j.val == 0) (fun j : Fin q => j.val == 2 * a.val)
    have := vD q 0; have := vD q (2 * a.val); have := vD q (2 * a.val + 1); have := vD q (2 * a.val + 2)
    exact jA h1 (by omega)
  have hfr : ∀ m (f : Nat → Bool), (finRange m).countP (fun j => f j.val) = (List.range m).countP f := fun m f => by
    rw [← show (finRange m).map Fin.val = List.range m from List.ext_getElem (by simp) fun _ _ _ => by
      simp, List.countP_map]; rfl
  have hb1 : (finRange q).countP p_b1 = wd M R_ev D a.val := w9 M D hq2 a ha
  have hb1p : (finRange q).countP p_b1p ≤ wd M R_ev D a.val := by
    let g (x : Nat) : Bool := if hx : x < q then p_b1 ⟨x, hx⟩ else false
    have hg_eq : (finRange q).countP p_b1p = (finRange q).countP (fun j => if 1 ≤ j.val then g (j.val - 1) else
      false) := by
      congr 1; funext j; dsimp only [p_b1p, g]; split
      · simp only [show j.val - 1 < q by omega, ↓reduceDIte, p_b1, vU, Fin.castSucc, Fin.succ]; congr 1
        exact congrArg D.b (Fin.ext (by dsimp; omega))
      · rfl
    rw [hg_eq]
    exact jA (vE q g) (by rw [← hfr q g, show (finRange q).countP (fun j => g j.val) = (finRange q).countP p_b1
                            by congr 1; funext j; simp [g, j.isLt]]; exact Nat.le_of_eq hb1)
  have hb2p : (finRange q).countP p_b2p ≤ wd M R_ev R_ev a.val + wd M R_ev C_od a.val := by
    let evF (t : Fin (q - q / 2)) := isMixedRectB M (R_ev.b ⟨a.val, by omega⟩) (R_ev.b ⟨a.val + 1, by omega⟩) (R_ev.b
      t.castSucc) (R_ev.b t.succ)
    let odF (t : Fin (q / 2 + 1)) := isMixedRectB M (R_ev.b ⟨a.val, by omega⟩) (R_ev.b ⟨a.val + 1, by omega⟩) (C_od.b
      t.castSucc) (C_od.b t.succ)
    have hlt : a.val < q - q / 2 := (by have := a.isLt; omega)
    have hev_eq : (finRange (q - q / 2)).countP evF = wd M R_ev R_ev a.val := by
      dsimp only [wd]; rw [← hfr]; congr 1; funext t; simp [hlt, t.isLt, evF]; exact rfl
    have hod_eq : (finRange (q / 2 + 1)).countP odF = wd M R_ev C_od a.val := by
      dsimp only [wd]; rw [← hfr]; congr 1; funext t; simp [hlt, t.isLt, odF]; exact rfl
    have hsp := v2 (finRange q) p_b2p (fun j => p_b2p j && decide ((j.val - 1) % 2 = 0)) (fun j => p_b2p j && decide
      ((j.val - 1) % 2 = 1))
      fun j _ hj => by
        by_cases hmod : (j.val - 1) % 2 = 0 <;> [exact Or.inl (by simp [hj, hmod]); exact Or.inr
          (by simp [hj, show (j.val - 1) % 2 = 1 by omega])]
    have hmod_le : ∀ (r len : Nat) (F : Fin len → Bool) (idx : Fin q → Fin len),
        (∀ x y : Fin q, 1 ≤ x.val → (x.val - 1) % 2 = r → 1 ≤ y.val → (y.val - 1) % 2 = r → idx x = idx y → x = y) →
        (∀ j : Fin q, p_b2p j = true → (j.val - 1) % 2 = r → F (idx j) = true) →
        (finRange q).countP (fun j => p_b2p j && decide ((j.val - 1) % 2 = r)) ≤ (finRange len).countP F :=
      fun r len F idx hinj hmap => vF _ F idx
        (fun x y hx hy hxy => by
          simp only [and_eq_true, jM, p_b2p] at hx hy
          split at hx <;> [split at hy <;> [exact hinj x y ‹_› hx.2 ‹_› hy.2 hxy; cases hy.1]; cases hx.1])
        (fun j hj => by simp only [and_eq_true, jM] at hj; exact hmap j hj.1 hj.2)
    have hle1 := hmod_le 0 (q - q / 2) evF (fun j => ⟨(j.val - 1) / 2, by omega⟩)
      (fun x y _ hx _ hy hxy => Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega))
      (fun j hj hm => by
        dsimp only [p_b2p] at hj; split at hj
        · dsimp only [evF, R_ev, ve, val_castSucc, val_succ]
          rw [vI (by omega), vI (by omega), vI (by omega), vI (by omega)]
          rw [show (⟨2 * ((j.val - 1) / 2), by omega⟩ : Fin (q + 1)) = ⟨j.val - 1, by omega⟩ from Fin.ext
            (by dsimp; omega),
            show (⟨2 * ((j.val - 1) / 2 + 1), by omega⟩ : Fin (q + 1)) = ⟨j.val + 1, by omega⟩ from Fin.ext
              (by dsimp; omega)]; exact hj
        · cases hj)
    have hle2 := hmod_le 1 (q / 2 + 1) odF (fun j => ⟨(j.val - 1) / 2 + 1, by have := j.isLt; omega⟩)
      (fun x y _ hx _ hy hxy => Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega))
      (fun j hj hm => by
        dsimp only [p_b2p] at hj; split at hj
        · dsimp only [odF, R_ev, ve, C_od, vf, val_castSucc, val_succ]
          simp only [show ¬ ((j.val - 1) / 2 + 1 = 0) by omega, show ¬ ((j.val - 1) / 2 + 1 + 1 = 0)
            by omega, ↓reduceIte]
          rw [vI (by omega), vI (by omega), vI (by omega), vI (by omega)]
          rw [show (⟨2 * ((j.val - 1) / 2 + 1) - 1, by omega⟩ : Fin (q + 1)) = ⟨j.val - 1, by omega⟩ from Fin.ext (by
            dsimp; omega),
            show (⟨2 * ((j.val - 1) / 2 + 1 + 1) - 1, by omega⟩ : Fin (q + 1)) = ⟨j.val + 1, by omega⟩ from Fin.ext (by
              dsimp; omega)]; exact hj
        · cases hj)
    omega
  have hrs_sp : (finRange q).countP (fun j => wy M D a.val j.val ha j.isLt) ≤
      (finRange q).countP p_anc + (finRange q).countP p_b1 + (finRange q).countP p_b1p + (finRange q).countP p_b2p := by
    have h_or1 := v2 (finRange q) (fun j => wy M D a.val j.val ha j.isLt) (fun j => p_anc j || p_b1 j) (fun j => p_b1p
      j || p_b2p j) fun j _ hj => by
      dsimp only [wy, p_anc, p_b1, vU, p_b1p, p_b2p] at hj ⊢; simp only [or_eq_true] at hj ⊢
      rcases hj with (((((h | h) | h) | h) | h) | h) <;>
        [exact Or.inl (.inl (.inl (.inl (.inl h)))); exact Or.inl (.inl (.inl (.inl (.inr h)))); exact Or.inl (.inl
          (.inl (.inr h)));
         exact Or.inl (.inl (.inr h)); exact Or.inl (.inr h);
         (split at h <;> [exact Or.inr ((or_eq_true _ _).mp h |>.imp (fun h1 => by
           simp [*, -or_eq_true]) (fun h2 => by simp [*, -or_eq_true])); cases h])]
    have := v1 (finRange q) p_anc p_b1; have := v1 (finRange q) p_b1p p_b2p; omega
  dsimp only [R_ev, C_od] at *; omega
private theorem wY {n q k : Nat} (G0 : kSG n) (M : Nat → Nat → Bool)
    (hk : 2 ≤ k) (hq : 4 ≤ q) (hGM : ∀ x y : Fin n, G0.adj x y = M x.val y.val)
    (hfree : MixedMinorFree M n n k) {st : kTS n} {D : kID n q} (hbi : vv G0 M k st q D) :
    ∃ a : Fin (q / 2), ∃ ha : 2 * a.val + 2 ≤ q, ∃ st',
      rU G0 (bridgeDin k) st st' ∧ vv G0 M k st' (q - 1) (vd D a.val ha) := by
  obtain ⟨a, ha, hmix, hnoD, hnded⟩ := w5 G0 M hk hq hGM hfree hbi; have hq2 : 2 ≤ q := (by omega)
  have n1a_le : wd M (ve D hq2) D a.val ≤ 18 * bridgeC k := (by omega)
  let rp := vP D st a.val ha; have hraw_nd := vS D st a.val ha; let bad1 := vU M D a.val ha
  let startJs := (finRange q).filter fun j => wy M D a.val j.val ha j.isLt && !bad1 j
  let startCols : List (Fin n) := startJs.map fun j => ⟨D.b j.castSucc, jB (D.strict j) (rh D j.succ)⟩
  let dColsOf (b : Fin q) := wj G0 rp (((vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)).filter (wg G0 rp))
  let dangerCols := ((finRange q).filter bad1).flatMap dColsOf; let sigCols := startCols ++ dangerCols
  have hstart_le : startCols.length ≤ 36 * bridgeC k + 4 := by
    dsimp only [startCols, startJs]; rw [length_map]; exact wX M D hk hq a ha hmix
  have hdanger_le : dangerCols.length ≤ 36 * bridgeC k * k := by
    have hf : dangerCols.length ≤ ((finRange q).filter bad1).length * (2 * k) :=
      vC ((finRange q).filter bad1) dColsOf (2 * k) fun b _ => jE (hnded b)
    have hbad : ((finRange q).filter bad1).length ≤ 18 * bridgeC k := (by rw [← jN, w9 M D hq2 a ha]; exact n1a_le)
    exact jA hf (by rw [show 36 * bridgeC k * k = 18 * bridgeC k * (2 * k) by ac_rfl]; exact jC _ hbad)
  have hsig_le : sigCols.length ≤ bridgeS k := by
    dsimp only [sigCols, bridgeS]; rw [length_append]; have hC := vK hk; have h36 := jC (18 * bridgeC k) hk
    rw [show 2 * (18 * bridgeC k) = 36 * bridgeC k
      by ac_rfl, show k * (18 * bridgeC k) = 18 * (bridgeC k * k) by ac_rfl] at h36
    have h4 : 4 ≤ 6 * (bridgeC k * k) := (by have := Nat.mul_pos hC (by omega : 0 < k); omega)
    have h60 : 18 * (bridgeC k * k) + 6 * (bridgeC k * k) + 36 * (bridgeC k * k) = 60 * bridgeC k * k :=
      (by rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_assoc])
    have hd' : 36 * bridgeC k * k = 36 * (bridgeC k * k) := Nat.mul_assoc _ _ _; omega
  let sig (u : Fin n) : List Bool := sigCols.map fun c => G0.adj u c
  let repOf (u : Fin n) : Fin n := wI (fun w => sig w == sig u) rp u
  have hrep_mem : ∀ u ∈ rp, repOf u ∈ rp := fun u hu => (wJ (fun w => sig w == sig u) rp u ⟨u, hu, beq_self_eq_true
    _⟩).1
  have hsig_rep : ∀ u ∈ rp, sig (repOf u) = sig u := fun u hu => jU.mp (wJ (fun w => sig w == sig u) rp u ⟨u, hu,
    beq_self_eq_true _⟩).2
  have hrep_congr : ∀ u v, u ∈ rp → v ∈ rp → sig u = sig v → repOf u = repOf v := fun u v hu _ huv => wK _ _ rp u v ⟨u,
    hu, beq_self_eq_true _⟩ fun w _ => by rw [huv]
  have hrep_idem : ∀ u ∈ rp, repOf (repOf u) = repOf u := fun u hu => hrep_congr (repOf u) u (hrep_mem u hu) hu
    (hsig_rep u hu)
  let keepParts := rp.filter fun w => w == repOf w
  have hkeep_nd : (keepParts.map sig).Nodup := List.Nodup.map_on (fun w1 hw1 w2 hw2 h => by
    have h1 := mem_filter.mp hw1; have h2 := mem_filter.mp hw2
    rw [jU.mp h1.2, jU.mp h2.2]; exact hrep_congr w1 w2 h1.1 h2.1 h) (hraw_nd.filter _)
  have hkeep_le : keepParts.length ≤ bridgeB k := by
    have hlen := vx sigCols.length (keepParts.map sig) hkeep_nd fun s hs => by
      obtain ⟨_, _, rfl⟩ := mem_map.mp hs; simp [sig]
    rw [length_map] at hlen; exact jA hlen (Nat.pow_le_pow_right (by decide) hsig_le)
  have hsig_clean : vV G0 M D st a.val ha sig := fun u v hu hv hsig_eq b _ _ hmix col hc hcol0 hcol1 => by
    obtain ⟨j0, _, hj0_st, hj0_mix, hj0_ag⟩ := w4 G0 M hGM D a.val ha b.val b.isLt hmix
    let c0 : Fin n := ⟨D.b j0.castSucc, jB (D.strict j0) (rh D j0.succ)⟩
    have hadj_c0 := vH sigCols _ _ hsig_eq c0 (mem_append_left _ (mem_map.mpr ⟨j0, mem_filter.mpr ⟨jP j0,
      by simp [hj0_st, hj0_mix, bad1]⟩, rfl⟩))
    have hbounds : ∀ w ∈ rp, D.b ⟨2 * a.val, by omega⟩ ≤ w.val ∧ w.val < D.b ⟨2 * a.val + 2, by omega⟩ := fun w hw => by
      dsimp only [rp, vP] at hw; rw [mem_append] at hw
      have heq2 : D.b ⟨2 * a.val + 1 + 1, by omega⟩ = D.b ⟨2 * a.val + 2, by omega⟩ := congrArg D.b (Fin.ext rfl)
      rcases hw with h1 | h2
      · have hb := vh (vN.mp h1).2; have hst := heq2 ▸ D.strict ⟨2 * a.val + 1, by omega⟩
        dsimp [Fin.castSucc, Fin.succ] at hb hst; omega
      · have hb := vh (vN.mp h2).2; have hst := D.strict ⟨2 * a.val, by omega⟩
        dsimp [Fin.castSucc, Fin.succ] at hb hst; rw [heq2] at hb; omega
    exact hj0_ag u v (hbounds u hu).1 (hbounds u hu).2 (hbounds v hv).1 (hbounds v hv).2 ⟨c0.isLt, hadj_c0⟩ col hc hcol0
      hcol1
  have hsig_danger : vW G0 M D st a.val ha (vJ k) sig := fun u v hu hv hsig_eq b hbadb Q hQ hd_ge => by
    by_cases hnc : wg G0 rp Q = true
    · let dcIn := ((vm D st b).filter fun Q => decide (vJ k ≤ vu D st b Q)).filter (wg G0 rp)
      obtain ⟨Q', hQ'_dc, hsame⟩ := wq G0 rp dcIn.length dcIn (jF _) Q
        (mem_filter.mpr ⟨mem_filter.mpr ⟨hQ, decide_eq_true hd_ge⟩, hnc⟩)
      have hadj_Q' := vH sigCols _ _ hsig_eq Q' (mem_append_right _ (mem_flatMap.mpr ⟨b, mem_filter.mpr ⟨jP b, hbadb⟩,
        hQ'_dc⟩))
      dsimp only [wf] at hsame; rw [all_eq_true] at hsame; rw [jU.mp (hsame u hu), jU.mp (hsame v hv)]; exact hadj_Q'
    · have hncf := jS.mpr hnc; dsimp only [wg] at hncf; rw [List.any_eq_false] at hncf
      have hu1' : (rp.any fun u2 => G0.adj u Q != G0.adj u2 Q) = false := jS.mpr (hncf u hu)
      rw [List.any_eq_false] at hu1'; simpa [jV] using hu1' v hv
  let todo := rp.filter fun v => v != repOf v
  have hmsi0 : w6 G0 st rp repOf st todo := ⟨hbi.trigraph_ok, hraw_nd.filter _,
    fun w hw => let hwm := mem_filter.mp hw; ⟨hwm.1, vQ hwm.1, jV.mp hwm.2⟩, fun _ _ => rfl,
    fun x hx => by
      simp only [vQ hx, true_iff]
      by_cases heq : x = repOf x <;> [exact Or.inl heq; exact Or.inr (mem_filter.mpr ⟨hx, jV.mpr heq⟩)],
    fun _ _ => rfl, fun x hx => by
        by_cases htd : st.rep x ∈ todo
        · simp [htd]
        · simp only [htd, ↓reduceIte]; by_contra hne; exact htd (mem_filter.mpr ⟨hx, jV.mpr hne⟩)⟩
  let E : wA n q k := ⟨G0, M, hk, hq, st, D, hbi, a, ha, n1a_le, hnoD, sig, hsig_clean, hsig_danger, repOf, hrep_mem,
    hsig_rep, hrep_idem, hkeep_le⟩
  obtain ⟨st', hg, hmsi'⟩ := wE E todo st hmsi0; exact ⟨a, ha, st', hg, wW E hmsi'⟩
private theorem wZ {n : Nat} (st : kTS n) (z : Fin n) : redDeg st z ≤ aliveCount st := by
  dsimp only [redDeg, aliveCount]; split
  { exact List.countP_mono_left fun y _ hy => (and_eq_true _ _ |>.mp (and_eq_true _ _ |>.mp hy).1).1 }; { exact jG _ }
private theorem xa {n k : Nat} (G0 : kSG n) (hk : 2 ≤ k) {st : kTS n}
    (hinv : qm G0 st) (hal_le : aliveCount st ≤ 3 * bridgeB k) :
    ∃ st', rU G0 (bridgeDin k) st st' ∧ st'.ok = true ∧ (finRange n).countP st'.alive ≤ 1 := by
  have hdin_room : 3 * bridgeB k ≤ bridgeDin k := (by have := vb hk; omega)
  by_cases hc1 : aliveCount st ≤ 1; { exact ⟨st, rU.refl st hinv.ok_true, hinv.ok_true, hc1⟩ }
  let live := (finRange n).filter st.alive
  have hlive_len : 0 < live.length := (by dsimp only [aliveCount] at hc1; rw [jN] at hc1; dsimp only [live]; omega)
  let r0 := live[0]'hlive_len; have hr0_al : st.alive r0 = true := (mem_filter.mp (getElem_mem hlive_len)).2
  let ys := live.filter (· != r0)
  exact rW G0 (fun st1 => aliveCount st1 ≤ 3 * bridgeB k)
    (fun st1 a b hbd hok ha hb hab => by
      have hc := qq hok ha hb hab; let st2 := stepTrigraph G0 st1 (a, b)
      have hbd2 : aliveCount st2 ≤ 3 * bridgeB k := by
        dsimp only [aliveCount] at hbd ⊢; rw [qb G0 hc]
        exact jA (List.countP_mono_left fun x _ hx => (and_eq_true _ _ |>.mp hx).1) hbd
      exact ⟨hbd2, qh _ _ 0 _ (fun z _ => jA (wZ st2 z) (by omega)) (jG _)⟩)
    r0 ys st hinv hal_le hr0_al (((jQ n).filter _).filter _)
    (fun h => by have := (mem_filter.mp h).2; simp at this)
    (fun w hw => if hwr : w = r0 then Or.inl hwr else Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨jP w, hw⟩, jV.mpr hwr⟩))
    (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
private theorem xb {n k : Nat} (G : kSG n)
    (hk : 2 ≤ k) (π : PermFin n) (hfree : MixedMinorFree (orderedAdj G π) n n k) : HasTwinWidthLe G (bridgeDin k) := by
  let Gπ := inducedSubgraph G π.toFun
  have hGM : ∀ x y : Fin n, Gπ.adj x y = orderedAdj G π x.val y.val := fun x y => by
    simp [Gπ, inducedSubgraph, orderedAdj, x.isLt, y.isLt]
  have go : ∀ (s q : Nat), q ≤ s → ∀ (st : kTS n) (D : kID n q),
      vv Gπ (orderedAdj G π) k st q D →
      ∃ st', rU Gπ (bridgeDin k) st st' ∧ st'.ok = true ∧ (finRange n).countP st'.alive ≤ 1 := by
    intro s; induction s with
    | zero =>
        intro q hq0 st D hbi
        exact xa Gπ hk hbi.trigraph_ok (jA (vX hbi) (jC _ (by
          omega)))
    | succ s ih =>
        intro q hqs st D hbi; by_cases hq4 : q < 4
        · exact xa Gπ hk hbi.trigraph_ok (jA (vX hbi) (jC _
          (by omega)))
        · have hge4 : 4 ≤ q :=  (by omega)
          obtain ⟨a, ha, st1, hg1, hbi1⟩ := wY Gπ (orderedAdj G π) hk hge4 hGM hfree hbi
          obtain ⟨st', hg2, hok', hcnt'⟩ := ih (q - 1) (by omega) st1 (vd D a.val ha) hbi1
          exact ⟨st', hg1.trans hg2, hok', hcnt'⟩
  obtain ⟨st', hg, hok', hcnt'⟩ := go n n (jF n) (initTrigraph n) (vc n) (vw Gπ (orderedAdj G π) hk)
  exact rO G π (bridgeDin k) (hg.finish ⟨hok', hcnt'⟩)
/-- **BKTW '22 Converse:** Any graph admitting a vertex ordering whose ordered adjacency matrix
avoids `k`-mixed minors (`1 ≤ k`) has twin-width at most `mixedMinorTwwBound k`. -/
theorem mixedMinorFree_implies_hasTwinWidthLe {n k : Nat} (G : SimpleGraphSpec n)
    (hk : 1 ≤ k) (π : PermFin n) (hfree : MixedMinorFree (orderedAdj G π) n n k) :
    HasTwinWidthLe G (mixedMinorTwwBound k) := by
  by_cases hk1 : k = 1; { subst hk1; simpa [mixedMinorTwwBound] using rY G π hfree }; have hk2 : 2 ≤ k :=  (by omega)
  simpa [mixedMinorTwwBound, show ¬ k ≤ 1 by omega] using xb G hk2 π hfree
/-- **BKTW '22 Bidirectional Equivalence:** Existence of bounded twin-width contractions is
equivalent to existence of a vertex ordering avoiding `k`-mixed minors (`1 ≤ k`). -/
theorem tww_bounded_iff_mixedMinorFree {n : Nat} (G : SimpleGraphSpec n) :
    (∃ d, HasTwinWidthLe G d) ↔ ∃ k, 1 ≤ k ∧ ∃ π : PermFin n, MixedMinorFree (orderedAdj G π) n n k :=
  ⟨fun ⟨d, hd⟩ => let ⟨π, hπ⟩ := hasTwinWidthLe_implies_mixedMinorFree G hd; ⟨2 * d + 4, by omega, π, hπ⟩,
   fun ⟨k, hk, π, hfree⟩ => ⟨mixedMinorTwwBound k, mixedMinorFree_implies_hasTwinWidthLe G hk π hfree⟩⟩
end Internal
end PNP.MixedMinorMatrixTwinWidthCore
