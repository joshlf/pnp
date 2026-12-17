/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GayMP24CAMPBroadcastCore

/-!
# Synchronous Radio Broadcast Models and Narayana Prefix-Free Codes (Nanahji 2022)

Formalizes the synchronous radio broadcast models (beeping model and collision-detection radio
broadcast model), undirected connected network BFS levels and source eccentricity, Narayana's
cows recurrence `w_i = w_{i-1} + w_{i-3}`, the pure-`Nat` logarithmic bound
`r(m) <= 2 * ceil(log_2 m) + 2`, the prefix-free binary code family `W_i`, and the hard layered
bipartite graph family `E_D` with its exact 1-dimensional twin-symmetry reduction from:
- Koko Nanahji, *"Exactly Optimal Deterministic Radio Broadcasting with Collision Detection"*,
  *29th International Colloquium on Structural Information and Communication Complexity
  (SIROCCO 2022)*, LNCS Vol. 13298, Springer, 2022 (`doi:10.1007/978-3-031-09993-9_13`;
  full version `arXiv:2202.06375v1`).

## Main Contents

1. **Undirected Radio Networks and BFS Levels (`Section 1`):**
   - `RadioGraph`, `HasWalk`, `Connected`, constructive BFS reachability `reachIn`, exact
     shortest-path distance `level`, source eccentricity `eccentricity`, and `hasHigherNeighbor`.
2. **Beeping and Collision-Detection Synchronous Models (`Section 2`):**
   - `RadioAction`, `CDObs`, `cdChannelObs`, `beepChannelObs`, and `beepChannelObs_eq_cd_collapse`
     showing the beeping model is the collision-collapse specialization of collision detection.
   - `BeepingAlgo` / `beepingRun` (anonymous, topology-oblivious) and `CDAlgo` / `cdRun`
     (strengthened level-aware collision-detection model of Section 5).
   - Trace bridge `radioBroadcastToBTrace` into `PNP.GayMP24CAMPBroadcastCore.BTrace`.
3. **Narayana's Cows Sequence, Pure-`Nat` Logarithmic Bound, and Code `W_i` (`Section 3`):**
   - `narayana` (`w_i`), `clog2`, `minNarayanaRounds` (`r(m)`), and the zero-real bound
     `minNarayanaRounds_le_two_clog2_add_two` via `2 * w_i <= w_{i+2}` (`i >= 2`).
   - `bitCost` (`C`), `narayanaCode` (`W_i`), **Lemma 4.5** (`lemma4_5_narayanaCode_prefixFree`),
     **Lemma 4.6** (`lemma4_6_narayanaCode_cost`), and lossless `encodeMsg` / `decodeMsg`.
4. **Hard Layered Bipartite Family `E_D` and Twin-Symmetry Reduction (`Section 4`):**
   - `edGraph`, `edGraph_connected`, `edGraph_level`, `edGraph_eccentricity`, 1-dimensional level
     execution `levelExec`, exact simulation `cdRun_edGraph_eq_levelExec`, and fundamental `E_D`
     wake-up speed laws (**Observations 5.2-5.3**, **Lemma 5.4**, **Corollary 5.5**).
-/

set_option autoImplicit false

namespace PNP.Nanahji22

open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Undirected Radio Networks, BFS Levels, and Source Eccentricity -/

section RadioNetworks

/-- An undirected simple graph on `n` vertices with a distinguished source node. -/
structure RadioGraph (n : Nat) where
  -- Symmetric adjacency predicate on vertices `Fin n`.
  adj : Fin n -> Fin n -> Bool
  -- Distinguished source node woken externally before round 1.
  source : Fin n
  -- Adjacency is undirected.
  symm : forall u v, adj u v = adj v u
  -- No self-loops.
  irrefl : forall v, adj v v = false

/-- Existence of a walk of exact length `k` from `u` to `v` in `G`. -/
inductive HasWalk {n : Nat} (G : RadioGraph n) : Nat -> Fin n -> Fin n -> Prop where
  | zero (u : Fin n) : HasWalk G 0 u u
  | succ {k : Nat} {u w v : Fin n} : HasWalk G k u w -> G.adj w v = true -> HasWalk G (k + 1) u v

/-- A radio network is connected from its source if every vertex is reachable from `G.source`. -/
def Connected {n : Nat} (G : RadioGraph n) : Prop :=
  forall v : Fin n, Exists fun k => HasWalk G k G.source v

/-- Explicit list of vertices traversed by a walk (starting at `u` and ending at `v`). -/
def IsWalkList {n : Nat} (G : RadioGraph n) : List (Fin n) -> Fin n -> Fin n -> Prop
  | [], _, _ => False
  | [x], u, v => x = u /\ x = v
  | x :: y :: xs, u, v => x = u /\ G.adj x y = true /\ IsWalkList G (y :: xs) y v

/-- Every `HasWalk G k u v` lifts to an explicit vertex list of length `k + 1`. -/
theorem hasWalk_to_walkList {n : Nat} {G : RadioGraph n} {k : Nat} {u v : Fin n}
    (hw : HasWalk G k u v) :
    Exists fun ws : List (Fin n) => ws.length = k + 1 /\ IsWalkList G ws u v := by
  induction hw with
  | zero a => exact Exists.intro [a] (And.intro rfl (And.intro rfl rfl))
  | @succ k a w b _ hadj ih =>
    match ih with
    | Exists.intro ws (And.intro hlen hwl) =>
      have hsnoc : forall (xs : List (Fin n)) (x y z : Fin n),
          IsWalkList G xs x y -> G.adj y z = true -> IsWalkList G (xs ++ [z]) x z := by
        intro xs; induction xs with
        | nil => intro _ _ _ h; exact False.elim h
        | cons p ps ihp =>
          intro x y z hpx hyz; cases ps with
          | nil => match hpx with | And.intro rfl rfl => exact And.intro rfl (And.intro hyz (And.intro rfl rfl))
          | cons q qs =>
            match hpx with
            | And.intro rfl (And.intro hpq ht) =>
              exact And.intro rfl (And.intro hpq (ihp q y z ht hyz))
      exact Exists.intro (ws ++ [b]) (And.intro (by simp [hlen]) (hsnoc ws a w b hwl hadj))

/-- Prepending a single edge to the start of a `HasWalk` increments walk length by `1`. -/
private theorem hasWalk_prepend {n : Nat} {G : RadioGraph n} {m : Nat} {a b c : Fin n}
    (hab : G.adj a b = true) (hbc : HasWalk G m b c) : HasWalk G (m + 1) a c := by
  induction hbc with
  | zero _ => exact HasWalk.succ (HasWalk.zero a) hab
  | succ _ hstep ihs => exact HasWalk.succ (ihs hab) hstep

/-- Every valid vertex walk list projects back to `HasWalk` of length `ws.length - 1`. -/
theorem walkList_to_hasWalk {n : Nat} {G : RadioGraph n} :
    forall (ws : List (Fin n)) (u v : Fin n),
      IsWalkList G ws u v -> HasWalk G (ws.length - 1) u v := by
  intro ws; induction ws with
  | nil => intro _ _ h; exact False.elim h
  | cons x xs ih =>
    intro u v h; cases xs with
    | nil => match h with | And.intro rfl rfl => exact HasWalk.zero x
    | cons y ys =>
      match h with
      | And.intro rfl (And.intro hxy htail) =>
        rw [show (x :: y :: ys).length - 1 = ((y :: ys).length - 1) + 1 by simp]
        exact hasWalk_prepend hxy (ih y v htail)

/-- Removing any loop between repeated vertices yields a duplicate-free walk list with the same
endpoints and non-increasing length. -/
private theorem walkList_shorten_nodup {n : Nat} {G : RadioGraph n} :
    forall (m : Nat) (ws : List (Fin n)) (u v : Fin n),
      ws.length <= m -> IsWalkList G ws u v ->
      Exists fun ws' : List (Fin n) => ws'.Nodup /\ ws'.length <= ws.length /\ IsWalkList G ws' u v := by
  intro m; induction m with
  | zero => intro ws _ _ hlen hwl; cases ws with | nil => exact False.elim hwl | cons _ _ => simp at hlen
  | succ m ih =>
    intro ws u v hlen hwl; cases ws with
    | nil => exact False.elim hwl
    | cons x xs =>
      cases xs with
      | nil => exact Exists.intro [x] (And.intro (by simp) (And.intro (Nat.le_refl _) hwl))
      | cons y ys =>
        match hwl with
        | And.intro rfl (And.intro hxy htail) =>
          match ih (y :: ys) y v (by simp at hlen; omega) htail with
          | Exists.intro ts (And.intro hnd (And.intro htsLen htsWalk)) =>
            by_cases hx : List.Mem x ts
            . have hcut : forall (ls : List (Fin n)) (a b : Fin n),
                  ls.Nodup -> IsWalkList G ls a b -> List.Mem x ls ->
                  Exists fun suf : List (Fin n) => suf.Nodup /\ suf.length <= ls.length /\ IsWalkList G suf x b := by
                intro ls; induction ls with
                | nil => intro _ _ _ _ hm; cases hm
                | cons p ps ihc =>
                  intro a b hndp hwp hmem; rw [List.nodup_cons] at hndp
                  cases List.mem_cons.1 hmem with
                  | inl hxp =>
                    subst hxp; have hxa : x = a := by cases ps with | nil => exact hwp.1 | cons _ _ => exact hwp.1
                    subst hxa
                    exact Exists.intro (x :: ps)
                      (And.intro (List.nodup_cons.2 hndp) (And.intro (Nat.le_refl _) hwp))
                  | inr hxin =>
                    cases ps with
                    | nil => cases hxin
                    | cons q qs =>
                      match ihc q b hndp.2 hwp.2.2 hxin with
                      | Exists.intro suf (And.intro hsnd (And.intro hslen hswalk)) =>
                        exact Exists.intro suf (And.intro hsnd (And.intro (Nat.le_trans hslen (by simp)) hswalk))
              match hcut ts y v hnd htsWalk hx with
              | Exists.intro suf (And.intro hsnd (And.intro hslen hswalk)) =>
                have hle : suf.length <= (x :: y :: ys).length := by
                  simp only [List.length_cons] at htsLen; simp only [List.length_cons]; omega
                exact Exists.intro suf (And.intro hsnd (And.intro hle hswalk))
            . have htsHead : Exists fun rs => ts = y :: rs := by
                cases ts with
                | nil => exact False.elim htsWalk
                | cons p ps =>
                  cases ps with
                  | nil => match htsWalk with | And.intro rfl rfl => exact Exists.intro [] rfl
                  | cons q qs => match htsWalk with | And.intro rfl _ => exact Exists.intro (q :: qs) rfl
              match htsHead with
              | Exists.intro rs hrs =>
                subst hrs
                have hle : (x :: y :: rs).length <= (x :: y :: ys).length := by
                  simp only [List.length_cons] at htsLen; simp only [List.length_cons]; omega
                exact Exists.intro (x :: y :: rs)
                  (And.intro (List.nodup_cons.2 (And.intro hx hnd))
                    (And.intro hle (And.intro rfl (And.intro hxy htsWalk))))

/-- Any walk in an `n`-vertex graph can be shortened to a walk of length at most `n - 1`. -/
theorem hasWalk_short {n : Nat} {G : RadioGraph n} {k : Nat} {u v : Fin n}
    (hw : HasWalk G k u v) : Exists fun k' => k' <= n - 1 /\ HasWalk G k' u v := by
  match hasWalk_to_walkList hw with
  | Exists.intro ws (And.intro _ hwl) =>
    match walkList_shorten_nodup ws.length ws u v (Nat.le_refl _) hwl with
    | Exists.intro ws' (And.intro hnd (And.intro _ hwl')) =>
      have hsub : ws'.length <= n := by
        have h1 := nodup_length_le_of_subset hnd (S := List.finRange n)
          (fun x _ => List.mem_finRange x)
        simpa [List.length_finRange] using h1
      exact Exists.intro (ws'.length - 1) (And.intro (by omega) (walkList_to_hasWalk ws' u v hwl'))

/-- Constructive boolean BFS reachability within `k` hops from `G.source`. -/
def reachIn {n : Nat} (G : RadioGraph n) : Nat -> Fin n -> Bool
  | 0, v => decide (v = G.source)
  | k + 1, v => reachIn G k v || (List.finRange n).any (fun u => reachIn G k u && G.adj u v)

/-- Exact characterization of `reachIn`: `reachIn G k v = true` iff `v` is reachable from
`G.source` by a walk of length `<= k`. -/
theorem reachIn_iff_hasWalk {n : Nat} (G : RadioGraph n) (k : Nat) (v : Fin n) :
    reachIn G k v = true <-> Exists fun d => d <= k /\ HasWalk G d G.source v := by
  induction k generalizing v with
  | zero =>
    simp only [reachIn, decide_eq_true_eq]
    refine Iff.intro (fun h => by subst h; exact Exists.intro 0 (And.intro (Nat.le_refl 0) (HasWalk.zero _))) ?_
    intro hex
    match hex with
    | Exists.intro d (And.intro hd hw) =>
      have hd0 : d = 0 := by omega
      subst hd0; cases hw; rfl
  | succ k ih =>
    simp only [reachIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    constructor
    . intro h; cases h with
      | inl hr =>
        match (ih v).1 hr with
        | Exists.intro d (And.intro hd hw) =>
          exact Exists.intro d (And.intro (Nat.le_succ_of_le hd) hw)
      | inr hex =>
        match hex with
        | Exists.intro u (And.intro _ (And.intro hru hadj)) =>
          match (ih u).1 hru with
          | Exists.intro d (And.intro hd hw) =>
            exact Exists.intro (d + 1) (And.intro (Nat.succ_le_succ hd) (HasWalk.succ hw hadj))
    . intro hex; match hex with
      | Exists.intro d (And.intro hd hw) =>
        cases hw with
        | zero _ => exact Or.inl ((ih G.source).2 (Exists.intro 0 (And.intro (Nat.zero_le k) (HasWalk.zero _))))
        | @succ d' _ w _ hwd hadj =>
          exact Or.inr (Exists.intro w (And.intro (List.mem_finRange w)
            (And.intro ((ih w).2 (Exists.intro d' (And.intro (by omega) hwd))) hadj)))

/-- Monotonicity of `reachIn` in the hop budget. -/
theorem reachIn_mono {n : Nat} (G : RadioGraph n) {k1 k2 : Nat} {v : Fin n}
    (hle : k1 <= k2) (hr : reachIn G k1 v = true) : reachIn G k2 v = true := by
  match (reachIn_iff_hasWalk G k1 v).1 hr with
  | Exists.intro d (And.intro hd hw) =>
    exact (reachIn_iff_hasWalk G k2 v).2 (Exists.intro d (And.intro (Nat.le_trans hd hle) hw))

/-- Bounded search for the smallest hop distance `k <= fuel` with `reachIn G k v = true`. -/
def findLevelAux {n : Nat} (G : RadioGraph n) (v : Fin n) : Nat -> Nat -> Nat
  | 0, k => k
  | fuel + 1, k => if reachIn G k v then k else findLevelAux G v fuel (k + 1)

/-- Exact BFS level (shortest-path distance from `G.source`) of vertex `v` in `G`. -/
def level {n : Nat} (G : RadioGraph n) (v : Fin n) : Nat := findLevelAux G v n 0

/-- Helper establishing exact minimality of `findLevelAux`. -/
private theorem findLevelAux_spec {n : Nat} (G : RadioGraph n) (v : Fin n) :
    forall (fuel k : Nat),
      (forall j, j < k -> reachIn G j v = false) -> reachIn G (k + fuel) v = true ->
      reachIn G (findLevelAux G v fuel k) v = true /\
      (forall j, j < findLevelAux G v fuel k -> reachIn G j v = false) := by
  intro fuel; induction fuel with
  | zero => intro k hprev hr; exact And.intro (by simpa [findLevelAux] using hr) hprev
  | succ f ih =>
    intro k hprev hr; unfold findLevelAux
    cases hcur : reachIn G k v with
    | true => simp only [ite_true]; exact And.intro hcur hprev
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ih (k + 1) (fun j hj => ?_) (by rwa [show k + 1 + f = k + (f + 1) by omega])
      by_cases hjk : j < k
      . exact hprev j hjk
      . rw [show j = k by omega]; exact hcur

/-- Connected graphs reach every vertex within `n` hops. -/
theorem reachIn_n_of_connected {n : Nat} {G : RadioGraph n} (hC : Connected G) (v : Fin n) :
    reachIn G n v = true := by
  match hC v with
  | Exists.intro _ hw =>
    match hasWalk_short hw with
    | Exists.intro k' (And.intro hk' hw') =>
      exact (reachIn_iff_hasWalk G n v).2 (Exists.intro k' (And.intro (by omega) hw'))

/-- In a connected graph, `v` is reachable from `G.source` in exactly `level G v` hops. -/
theorem hasWalk_level {n : Nat} {G : RadioGraph n} (hC : Connected G) (v : Fin n) :
    HasWalk G (level G v) G.source v := by
  have hspec := findLevelAux_spec G v n 0 (fun _ hj => by omega) (by simpa using reachIn_n_of_connected hC v)
  match (reachIn_iff_hasWalk G (level G v) v).1 hspec.1 with
  | Exists.intro d (And.intro hd hw) =>
    by_cases hlt : d < level G v
    . have hf := hspec.2 d hlt
      rw [(reachIn_iff_hasWalk G d v).2 (Exists.intro d (And.intro (Nat.le_refl d) hw))] at hf; cases hf
    . rw [show level G v = d by omega]; exact hw

/-- No walk from `G.source` to `v` is shorter than `level G v`. -/
theorem level_le_of_hasWalk {n : Nat} {G : RadioGraph n} (hC : Connected G)
    {k : Nat} {v : Fin n} (hw : HasWalk G k G.source v) : level G v <= k := by
  have hspec := findLevelAux_spec G v n 0 (fun _ hj => by omega) (by simpa using reachIn_n_of_connected hC v)
  by_cases hlt : k < level G v
  . have hf := hspec.2 k hlt
    rw [(reachIn_iff_hasWalk G k v).2 (Exists.intro k (And.intro (Nat.le_refl k) hw))] at hf; cases hf
  . omega

/-- The source node sits at level `0`. -/
theorem level_source {n : Nat} {G : RadioGraph n} (hC : Connected G) : level G G.source = 0 := by
  have hle := level_le_of_hasWalk hC (HasWalk.zero G.source); omega

/-- A vertex has level `0` iff it is `G.source`. -/
theorem level_eq_zero_iff {n : Nat} {G : RadioGraph n} (hC : Connected G) (v : Fin n) :
    level G v = 0 <-> v = G.source :=
  Iff.intro (fun h => by have hw := hasWalk_level hC v; rw [h] at hw; cases hw; rfl)
    (fun h => by subst h; exact level_source hC)

/-- Adjacent vertices differ in BFS level by at most `1`. -/
theorem adj_level_le {n : Nat} {G : RadioGraph n} (hC : Connected G) {u v : Fin n}
    (hadj : G.adj u v = true) : level G v <= level G u + 1 :=
  level_le_of_hasWalk hC (HasWalk.succ (hasWalk_level hC u) hadj)

/-- Every vertex at level `l + 1` has a neighbor at level `l`. -/
theorem exists_prev_level_neighbor {n : Nat} {G : RadioGraph n} (hC : Connected G)
    {v : Fin n} {l : Nat} (hl : level G v = l + 1) :
    Exists fun u : Fin n => G.adj u v = true /\ level G u = l := by
  have hw := hasWalk_level hC v; rw [hl] at hw
  cases hw with
  | @succ _ _ w _ hwu hadj =>
    have hle1 := level_le_of_hasWalk hC hwu; have hle2 := adj_level_le hC hadj
    exact Exists.intro w (And.intro hadj (by omega))

/-- Source eccentricity `D = max_v level G v` computed via `GayMP24CAMPBroadcastCore.listMax`. -/
def eccentricity {n : Nat} (G : RadioGraph n) : Nat := listMax ((List.finRange n).map (level G))

/-- Every node's level is at most `eccentricity G`. -/
theorem level_le_eccentricity {n : Nat} (G : RadioGraph n) (v : Fin n) :
    level G v <= eccentricity G :=
  le_listMax (List.mem_map.2 (Exists.intro v (And.intro (List.mem_finRange v) rfl)))

/-- Helper: every non-empty list of natural numbers achieves its `listMax`. -/
private theorem exists_mem_eq_listMax :
    forall (xs : List Nat), Not (xs = []) -> Exists fun x => List.Mem x xs /\ x = listMax xs := by
  intro xs; induction xs with
  | nil => intro h; exact False.elim (h rfl)
  | cons a as ih =>
    intro _; cases as with
    | nil => exact Exists.intro a (And.intro List.mem_cons_self (by simp [listMax]))
    | cons b bs =>
      match ih (by simp) with
      | Exists.intro y (And.intro hy hyeq) =>
        by_cases hle : listMax (b :: bs) <= a
        . exact Exists.intro a (And.intro List.mem_cons_self (by change a = max a (listMax (b :: bs)); omega))
        . exact Exists.intro y (And.intro (List.mem_cons_of_mem a hy)
            (by rw [hyeq]; change listMax (b :: bs) = max a (listMax (b :: bs)); omega))

/-- Some vertex attains the maximum level `eccentricity G`. -/
theorem exists_node_at_eccentricity {n : Nat} (G : RadioGraph n) :
    Exists fun v : Fin n => level G v = eccentricity G := by
  have hne : Not (((List.finRange n).map (level G)) = []) := by
    cases n with | zero => exact Fin.elim0 G.source | succ _ => simp [List.finRange_succ]
  match exists_mem_eq_listMax _ hne with
  | Exists.intro _ (And.intro hmem hdeq) =>
    match List.mem_map.1 hmem with | Exists.intro v (And.intro _ hv) => exact Exists.intro v (hv.trans hdeq)

/-- Eccentricity is `0` iff every node equals `G.source`. -/
theorem eccentricity_eq_zero_iff {n : Nat} {G : RadioGraph n} (hC : Connected G) :
    eccentricity G = 0 <-> forall v : Fin n, v = G.source :=
  Iff.intro (fun hD v => (level_eq_zero_iff hC v).1 (by have := level_le_eccentricity G v; omega))
    (fun hall => match exists_node_at_eccentricity G with
      | Exists.intro v hv => by have := (level_eq_zero_iff hC v).2 (hall v); omega)

/-- In a connected graph, every level `0 <= l <= eccentricity G` is populated. -/
theorem exists_node_at_level {n : Nat} {G : RadioGraph n} (hC : Connected G)
    {l : Nat} (hl : l <= eccentricity G) : Exists fun v : Fin n => level G v = l := by
  match exists_node_at_eccentricity G with
  | Exists.intro vMax hvMax =>
    have hdesc : forall (d : Nat) (v : Fin n), d <= level G v -> Exists fun u : Fin n => level G u = level G v - d := by
      intro d; induction d with
      | zero => intro v _; exact Exists.intro v (by omega)
      | succ d ih =>
        intro v hd
        have hl' : level G v = (level G v - 1) + 1 := by omega
        match exists_prev_level_neighbor hC hl' with
        | Exists.intro w (And.intro _ hw) =>
          match ih w (by omega) with | Exists.intro u hu => exact Exists.intro u (by omega)
    match hdesc (eccentricity G - l) vMax (by omega) with | Exists.intro u hu => exact Exists.intro u (by omega)

/-- Boolean check whether vertex `v` is adjacent to at least one vertex at level `level G v + 1`.
-/
def hasHigherNeighbor {n : Nat} (G : RadioGraph n) (v : Fin n) : Bool :=
  (List.finRange n).any (fun u => G.adj v u && decide (level G u = level G v + 1))

/-- Exact characterization of `hasHigherNeighbor`. -/
theorem hasHigherNeighbor_iff {n : Nat} (G : RadioGraph n) (v : Fin n) :
    hasHigherNeighbor G v = true <->
      Exists fun u : Fin n => G.adj v u = true /\ level G u = level G v + 1 := by
  simp only [hasHigherNeighbor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.intro (fun h => match h with | Exists.intro u (And.intro _ ht) => Exists.intro u ht)
    (fun h => match h with | Exists.intro u ht => Exists.intro u (And.intro (List.mem_finRange u) ht))

/-- Nodes at the maximum level `eccentricity G` never have a higher-level neighbor. -/
theorem hasHigherNeighbor_of_eccentricity {n : Nat} (G : RadioGraph n) {v : Fin n}
    (hv : level G v = eccentricity G) : hasHigherNeighbor G v = false := by
  cases h : hasHigherNeighbor G v with
  | false => rfl
  | true =>
    match (hasHigherNeighbor_iff G v).1 h with
    | Exists.intro u (And.intro _ hlu) => have := level_le_eccentricity G u; omega

end RadioNetworks

/-! ## Section 2: Synchronous Beeping and Collision-Detection Models & `BTrace` Bridge -/

section RadioModels

/-- Action performed by a node during a synchronous radio round. -/
inductive RadioAction (Msg : Type) where
  | idle | listen | transmit (msg : Msg) deriving DecidableEq, Repr

/-- Observation received by a listening node in the collision-detection radio broadcast model. -/
inductive CDObs (Msg : Type) where
  | silence | single (msg : Msg) | collision deriving DecidableEq, Repr

/-- Combine a list of neighbor transmissions into a `CDObs` value. -/
def foldCDObs {Msg : Type} : List Msg -> CDObs Msg
  | [] => .silence | [m] => .single m | _ :: _ :: _ => .collision

/-- Per-neighbor transmission extractor matching `neighborTransmissions`. -/
private def nbTx {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v u : Fin n) : Option Msg :=
  if G.adj u v then match acts u with | .transmit m => some m | _ => none else none

/-- Characterization of `nbTx G acts v u = some m`. -/
private theorem nbTx_eq_some {n : Nat} {Msg : Type} {G : RadioGraph n}
    {acts : Fin n -> RadioAction Msg} {v u : Fin n} {m : Msg} :
    nbTx G acts v u = some m <-> G.adj u v = true /\ acts u = .transmit m := by
  unfold nbTx; cases G.adj u v with
  | false => simp | true => simp only [ite_true]; cases acts u <;> simp

/-- List of messages transmitted by neighbors of `v` under action assignment `acts`. -/
def neighborTransmissions {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) : List Msg :=
  (List.finRange n).filterMap (nbTx G acts v)

/-- Exact collision-detection channel observation for a listening node `v`. -/
def cdChannelObs {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) : CDObs Msg :=
  foldCDObs (neighborTransmissions G acts v)

/-- Beeping-model channel observation (`true` iff at least one neighbor transmits). -/
def beepChannelObs {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) : Bool :=
  (List.finRange n).any fun u =>
    G.adj u v && match acts u with | .transmit _ => true | _ => false

/-- Characterization of `beepChannelObs`: `true` iff some adjacent vertex transmits. -/
theorem beepChannelObs_iff {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) :
    beepChannelObs G acts v = true <->
      Exists fun u : Fin n => G.adj u v = true /\ Exists fun m => acts u = .transmit m := by
  simp only [beepChannelObs, List.any_eq_true, Bool.and_eq_true]
  constructor
  . intro hex; match hex with
    | Exists.intro u (And.intro _ (And.intro hadj htx)) =>
      cases ha : acts u with
      | idle => rw [ha] at htx; cases htx | listen => rw [ha] at htx; cases htx
      | transmit m => exact Exists.intro u (And.intro hadj (Exists.intro m ha))
  . intro hex; match hex with
    | Exists.intro u (And.intro hadj (Exists.intro m ha)) =>
      exact Exists.intro u (And.intro (List.mem_finRange u) (And.intro hadj (by rw [ha])))

/-- Collapse a collision-detection observation to a beeping signal. -/
def cdObsToBeep {Msg : Type} : CDObs Msg -> Bool
  | .silence => false | .single _ => true | .collision => true

/-- The beeping channel is strictly the collision-collapse specialization of the
collision-detection channel. -/
theorem beepChannelObs_eq_cd_collapse {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) :
    beepChannelObs G acts v = cdObsToBeep (cdChannelObs G acts v) := by
  have hnil : neighborTransmissions G acts v = [] <-> beepChannelObs G acts v = false := by
    constructor
    . intro h; cases hb : beepChannelObs G acts v with
      | false => rfl
      | true =>
        match (beepChannelObs_iff G acts v).1 hb with
        | Exists.intro u (And.intro hadj (Exists.intro m ha)) =>
          have hm : List.Mem m (neighborTransmissions G acts v) :=
            List.mem_filterMap.2 (Exists.intro u (And.intro (List.mem_finRange u) (nbTx_eq_some.2 (And.intro hadj ha))))
          rw [h] at hm; cases hm
    . intro hb; cases hnt : neighborTransmissions G acts v with
      | nil => rfl
      | cons m _ =>
        have hm : List.Mem m (neighborTransmissions G acts v) := by rw [hnt]; exact List.mem_cons_self
        match List.mem_filterMap.1 hm with
        | Exists.intro u (And.intro _ hs) =>
          have h' := nbTx_eq_some.1 hs
          rw [(beepChannelObs_iff G acts v).2 (Exists.intro u (And.intro h'.1 (Exists.intro m h'.2)))] at hb; cases hb
  unfold cdChannelObs
  cases hnt : neighborTransmissions G acts v with
  | nil => simp [hnil.1 hnt, foldCDObs, cdObsToBeep]
  | cons _ ms =>
    have hb : beepChannelObs G acts v = true := by
      cases hbv : beepChannelObs G acts v with
      | true => rfl | false => rw [hnil.2 hbv] at hnt; cases hnt
    cases ms <;> simp [hb, foldCDObs, cdObsToBeep]

/-- Deterministic anonymous, topology-oblivious algorithm in the synchronous beeping model
broadcasting messages of type `M`. -/
structure BeepingAlgo (M : Type) where
  -- Local state space shared by source and non-source nodes.
  St : Type
  -- Initial state of the source node given input message `mu : M`.
  initSource : M -> St
  -- Initial sleeping state of every non-source node (listens until first beep).
  initNonSource : St
  -- Action chosen by a node in state `st` (`Unit` payload = beep).
  action : St -> RadioAction Unit
  -- State transition given current state and received beep observation.
  step : St -> Bool -> St
  -- Whether the node has terminated.
  isTerminated : St -> Bool
  -- Output message produced upon termination (`none` if not yet decided).
  output : St -> Option M

/-- Synchronous execution of a `BeepingAlgo` on any `RadioGraph n` with input `mu` for `t`
completed rounds. -/
def beepingRun {n : Nat} {M : Type} (G : RadioGraph n) (A : BeepingAlgo M) (mu : M) :
    Nat -> Fin n -> A.St
  | 0, v => if v = G.source then A.initSource mu else A.initNonSource
  | t + 1, v =>
    let prev := beepingRun G A mu t
    let acts : Fin n -> RadioAction Unit := fun u => A.action (prev u)
    let obs := match acts v with | .listen => beepChannelObs G acts v | _ => false
    A.step (prev v) obs

/-- Predicate asserting that `BeepingAlgo` `A` broadcasts `mu` on `G` with every node learning
`mu` and terminating by round `T`. -/
def BeepingSolvesIn {n : Nat} {M : Type} (G : RadioGraph n) (A : BeepingAlgo M)
    (mu : M) (T : Nat) : Prop :=
  forall v : Fin n,
    A.isTerminated (beepingRun G A mu T v) = true /\
    A.output (beepingRun G A mu T v) = some mu

/-- Action chosen by an awake node in the strengthened collision-detection model (Section 5). -/
inductive CDAct (Msg : Type) where
  -- Listen on the channel and observe `.silence`, `.single m`, or `.collision`.
  | listen
  -- Transmit an arbitrary message `msg : Msg`.
  | transmit (msg : Msg)
  deriving DecidableEq, Repr

/-- Embed a `CDAct` into `RadioAction`. -/
def CDAct.toRadioAction {Msg : Type} : CDAct Msg -> RadioAction Msg
  | .listen => .listen | .transmit m => .transmit m

/-- Deterministic collision-detection radio broadcast algorithm (Nanahji 2022 Section 5): nodes
know their BFS level `l` and whether `l = D` (`isLast`), and may transmit arbitrary payloads. -/
structure CDAlgo (M : Type) where
  -- Local state space for awake nodes (`none` represents a sleeping node in `cdRun`).
  St : Type
  -- Arbitrary payload type transmitted over the radio channel.
  Msg : Type
  -- Initial awake state of the source node given input message `mu : M`.
  initSource : M -> St
  -- State entered when a sleeping node wakes up upon receiving non-silent observation `obs`.
  wakeTrans : Nat -> Bool -> CDObs Msg -> St
  -- Action chosen by an awake node at `(level, isLast)` in state `st`.
  action : Nat -> Bool -> St -> CDAct Msg
  -- Next state after transmitting.
  stepTransmit : Nat -> Bool -> St -> St
  -- Next state after listening and observing `obs`.
  stepListen : Nat -> Bool -> St -> CDObs Msg -> St
  -- Optional decision output (`some mu` once a non-source node decides `mu`).
  output : Nat -> Bool -> St -> Option M

/-- Synchronous execution of a `CDAlgo` on any `RadioGraph n` with input `mu` for `t` rounds. -/
def cdRun {n : Nat} {M : Type} (G : RadioGraph n) (A : CDAlgo M) (mu : M) :
    Nat -> Fin n -> Option A.St
  | 0, v => if v = G.source then some (A.initSource mu) else none
  | t + 1, v =>
    let prev := cdRun G A mu t
    let D := eccentricity G
    let acts : Fin n -> RadioAction A.Msg := fun u =>
      match prev u with
      | none => .listen
      | some st => (A.action (level G u) (decide (level G u = D)) st).toRadioAction
    let lv := level G v
    let isLast := decide (lv = D)
    match prev v with
    | none =>
      let obs := cdChannelObs G acts v
      match obs with | .silence => none | _ => some (A.wakeTrans lv isLast obs)
    | some st =>
      match A.action lv isLast st with
      | .transmit _ => some (A.stepTransmit lv isLast st)
      | .listen => some (A.stepListen lv isLast st (cdChannelObs G acts v))

/-- Predicate asserting that node `v` has decided output `out` at round `t` of `cdRun`. -/
def CDDecidedAt {n : Nat} {M : Type} (G : RadioGraph n) (A : CDAlgo M) (mu : M)
    (t : Nat) (v : Fin n) (out : M) : Prop :=
  Exists fun st => cdRun G A mu t v = some st /\
    A.output (level G v) (decide (level G v = eccentricity G)) st = some out

/-- Predicate asserting that `CDAlgo` `A` solves broadcast on `G` for input `mu` within `T`
rounds: every non-source node decides `mu` at some round `t <= T` and never decides wrongly. -/
def CDSolvesIn {n : Nat} {M : Type} (G : RadioGraph n) (A : CDAlgo M) (mu : M) (T : Nat) : Prop :=
  (forall v : Fin n, Not (v = G.source) -> Exists fun t => t <= T /\ CDDecidedAt G A mu t v mu) /\
  (forall v : Fin n, Not (v = G.source) -> forall t out, t <= T -> CDDecidedAt G A mu t v out -> out = mu)

/-- Anchor bridge into `PNP.GayMP24CAMPBroadcastCore`: given a single-source radio broadcast of
message `payload`, emit a `BTrace n BMsg` in which `G.source` invokes `broadcast` at step `0`,
returns at step `1`, and every process `v : Fin n` delivers `payload` at step `2 + v.val`. -/
def radioBroadcastToBTrace {n : Nat} (G : RadioGraph n) (payload : Nat) : BTrace n BMsg where
  steps := fun step =>
    let msg : BMsg := TaggedMsg.mk (encodeProcSeq n G.source 0) payload
    if step = 0 then some (BStep.mk G.source (.invoke msg))
    else if step = 1 then some (BStep.mk G.source (.ret msg))
    else if h : step - 2 < n then some (BStep.mk (Fin.mk (step - 2) h) (.deliver G.source msg))
    else none
  correct := fun _ => True

/-- The `BTrace` projection of a completed single-source radio broadcast satisfies `BCValidity`. -/
theorem radioBroadcastToBTrace_validity {n : Nat} (G : RadioGraph n) (payload : Nat) :
    forall t p s m,
      (radioBroadcastToBTrace G payload).steps t = some (BStep.mk p (.deliver s m)) ->
      Exists fun t' => t' < t /\
        (radioBroadcastToBTrace G payload).steps t' = some (BStep.mk s (.invoke m)) := by
  intro t p s m hdel; unfold radioBroadcastToBTrace at hdel; dsimp at hdel
  split at hdel
  . cases hdel
  . split at hdel
    . cases hdel
    . split at hdel
      . cases hdel; exact Exists.intro 0 (And.intro (by omega) (by simp [radioBroadcastToBTrace]))
      . cases hdel

/-- The `BTrace` projection delivers the broadcast message to every process `v : Fin n`. -/
theorem radioBroadcastToBTrace_all_deliver {n : Nat} (G : RadioGraph n) (payload : Nat)
    (v : Fin n) :
    Exists fun t => (radioBroadcastToBTrace G payload).steps t =
      some (BStep.mk v (.deliver G.source (TaggedMsg.mk (encodeProcSeq n G.source 0) payload))) := by
  refine Exists.intro (2 + v.val) ?_; unfold radioBroadcastToBTrace; dsimp
  have hlt : 2 + v.val - 2 < n := by have := v.isLt; omega
  have hfin : Fin.mk (2 + v.val - 2) hlt = v := Fin.ext (by dsimp; omega)
  simp only [show Not (2 + v.val = 0) by omega, show Not (2 + v.val = 1) by omega, ite_false,
    hlt, dite_true, hfin]

end RadioModels

/-! ## Section 3: Narayana's Cows Sequence, Pure-`Nat` Log Bound, and Code `W_i` -/

section NarayanaCode

/-- Narayana's cows sequence `w_i`: `w_0 = w_1 = w_2 = 1` and `w_{n+3} = w_{n+2} + w_n`. -/
def narayana : Nat -> Nat
  | 0 => 1 | 1 => 1 | 2 => 1 | n + 3 => narayana (n + 2) + narayana n

/-- Every term of Narayana's cows sequence is strictly positive (`>= 1`). -/
theorem narayana_pos : forall i : Nat, 1 <= narayana i
  | 0 => Nat.le_refl 1 | 1 => Nat.le_refl 1 | 2 => Nat.le_refl 1
  | n + 3 => by have := narayana_pos (n + 2); have := narayana_pos n; simp only [narayana]; omega

/-- Adjacent step monotonicity `w_i <= w_{i+1}`. -/
theorem narayana_le_succ : forall i : Nat, narayana i <= narayana (i + 1)
  | 0 => by decide | 1 => by decide | n + 2 => by simp only [narayana]; omega

/-- Monotonicity of Narayana's cows sequence: `i <= j -> w_i <= w_j`. -/
theorem narayana_mono {i j : Nat} (hle : i <= j) : narayana i <= narayana j := by
  induction hle with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_trans ih (narayana_le_succ _)

/-- Strict growth for `i >= 2`: `w_i < w_{i+1}`. -/
theorem narayana_lt_succ {i : Nat} (hi : 2 <= i) : narayana i < narayana (i + 1) := by
  match i, hi with | k + 2, _ => have := narayana_pos k; simp only [narayana]; omega

/-- Key doubling recurrence for `i >= 2`: `2 * w_i <= w_{i+2}` (pure-`Nat` basis for the zero-real
logarithmic upper bound `r(m) <= 2 * clog2 m + 2`). -/
theorem narayana_add_two_ge_double {i : Nat} (hi : 2 <= i) :
    2 * narayana i <= narayana (i + 2) := by
  match i, hi with
  | 2, _ => decide
  | k + 3, _ =>
    change 2 * narayana (k + 3) <= narayana (k + 5)
    have hmono : narayana k <= narayana (k + 1) := narayana_le_succ k
    have h1 : narayana (k + 5) = narayana (k + 4) + narayana (k + 2) := rfl
    have h2 : narayana (k + 4) = narayana (k + 3) + narayana (k + 1) := rfl
    have h3 : narayana (k + 3) = narayana (k + 2) + narayana k := rfl
    omega

/-- Exponential lower bound `2^k <= w_{2k + 2}` for all `k : Nat`, proved purely in `Nat`. -/
theorem pow_two_le_narayana (k : Nat) : 2 ^ k <= narayana (2 * k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hd : 2 * narayana (2 * k + 2) <= narayana (2 * k + 4) :=
      narayana_add_two_ge_double (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, show 2 * (k + 1) + 2 = 2 * k + 4 by omega]; omega

/-- Linear lower bound `m <= w_{m + 2}` guaranteeing termination of bounded search for `r(m)`. -/
theorem le_narayana_add_two (m : Nat) : m <= narayana (m + 2) := by
  induction m with
  | zero => decide
  | succ k ih =>
    change k + 1 <= narayana (k + 3)
    have hp := narayana_pos k; have hstep : narayana (k + 3) = narayana (k + 2) + narayana k := rfl; omega

/-- Auxiliary fuel-bounded computation of `ceil(log_2 m)`. -/
def clog2Aux : Nat -> Nat -> Nat
  | 0, _ => 0 | fuel + 1, m => if m <= 1 then 0 else 1 + clog2Aux fuel ((m + 1) / 2)

/-- Pure-`Nat` ceiling base-2 logarithm `ceil(log_2 m)` (`0` for `m <= 1`). -/
def clog2 (m : Nat) : Nat := clog2Aux m m

/-- Helper proving `clog2Aux fuel m <= k <-> m <= 2^k` whenever `m <= fuel + 1`. -/
private theorem clog2Aux_le_iff :
    forall (fuel m k : Nat), m <= fuel + 1 -> (clog2Aux fuel m <= k <-> m <= 2 ^ k) := by
  intro fuel; induction fuel with
  | zero =>
    intro m k hm; simp only [clog2Aux]; have hp : 1 <= 2 ^ k := Nat.one_le_two_pow
    exact Iff.intro (fun _ => by omega) (fun _ => Nat.zero_le k)
  | succ f ih =>
    intro m k hm; unfold clog2Aux
    by_cases h1 : m <= 1
    . simp only [h1, ite_true]; have hp : 1 <= 2 ^ k := Nat.one_le_two_pow
      exact Iff.intro (fun _ => by omega) (fun _ => Nat.zero_le k)
    . simp only [h1, ite_false]; cases k with
      | zero => simp only [Nat.pow_zero]; exact Iff.intro (fun _ => by omega) (fun _ => by omega)
      | succ k' =>
        have hstep := ih ((m + 1) / 2) k' (by omega)
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Iff.intro (fun _ => by have := hstep.1 (by omega); omega)
          (fun _ => by have := hstep.2 (by omega); omega)

/-- Exact universal specification of `clog2`: `clog2 m <= k <-> m <= 2^k`. -/
theorem clog2_le_iff (m k : Nat) : clog2 m <= k <-> m <= 2 ^ k := clog2Aux_le_iff m m k (by omega)

/-- Every `m : Nat` satisfies `m <= 2 ^ clog2 m`. -/
theorem le_pow_clog2 (m : Nat) : m <= 2 ^ clog2 m := (clog2_le_iff m (clog2 m)).1 (Nat.le_refl _)

/-- Bounded search for the smallest `r` with `narayana r >= m`. -/
def findMinNarayanaAux (m : Nat) : Nat -> Nat -> Nat
  | 0, r => r | fuel + 1, r => if m <= narayana r then r else findMinNarayanaAux m fuel (r + 1)

/-- Exact round-overhead function `r(m) = min { r | w_r >= m }` from Nanahji (2022). -/
def minNarayanaRounds (m : Nat) : Nat := findMinNarayanaAux m (m + 2) 0

/-- Helper establishing correctness and minimality of `findMinNarayanaAux`. -/
private theorem findMinNarayanaAux_spec (m : Nat) :
    forall (fuel r : Nat),
      (forall j, j < r -> narayana j < m) -> m <= narayana (r + fuel) ->
      m <= narayana (findMinNarayanaAux m fuel r) /\
      (forall j, j < findMinNarayanaAux m fuel r -> narayana j < m) := by
  intro fuel; induction fuel with
  | zero => intro r hprev hge; exact And.intro (by simpa [findMinNarayanaAux] using hge) hprev
  | succ f ih =>
    intro r hprev hge; unfold findMinNarayanaAux
    by_cases hcur : m <= narayana r
    . simp only [hcur, ite_true]; exact And.intro trivial hprev
    . simp only [hcur, ite_false]
      refine ih (r + 1) (fun j hj => ?_) (by rwa [show r + 1 + f = r + (f + 1) by omega])
      by_cases hjr : j < r
      . exact hprev j hjr
      . rw [show j = r by omega]; omega

/-- `w_{r(m)} >= m` for every `m : Nat`. -/
theorem narayana_minNarayanaRounds_ge (m : Nat) : m <= narayana (minNarayanaRounds m) :=
  (findMinNarayanaAux_spec m (m + 2) 0 (fun _ h => by omega) (by simpa using le_narayana_add_two m)).1

/-- Minimality of `r(m)`: if `w_r >= m`, then `r(m) <= r`. -/
theorem minNarayanaRounds_minimal {m r : Nat} (hge : m <= narayana r) :
    minNarayanaRounds m <= r := by
  have hlt := (findMinNarayanaAux_spec m (m + 2) 0 (fun _ h => by omega) (by simpa using le_narayana_add_two m)).2
  by_cases h : r < minNarayanaRounds m
  . have := hlt r h; omega
  . omega

/-- For `m >= 2`, `r(m) >= 3`. -/
theorem minNarayanaRounds_ge_three {m : Nat} (hm : 2 <= m) : 3 <= minNarayanaRounds m := by
  have hge := narayana_minNarayanaRounds_ge m
  cases hr : minNarayanaRounds m with
  | zero => rw [hr] at hge; simp [narayana] at hge; omega
  | succ r1 => cases r1 with
    | zero => rw [hr] at hge; simp [narayana] at hge; omega
    | succ r2 => cases r2 with | zero => rw [hr] at hge; simp [narayana] at hge; omega | succ _ => omega

/-- For `m >= 2`, `w_{r(m) - 1} < m`, hence `w_{r(m) - 1} + 1 <= m`. -/
theorem narayana_pred_lt {m : Nat} (hm : 2 <= m) : narayana (minNarayanaRounds m - 1) < m := by
  have hr3 := minNarayanaRounds_ge_three hm
  have hlt : forall j, j < minNarayanaRounds m -> narayana j < m :=
    (findMinNarayanaAux_spec m (m + 2) 0 (fun _ h => by omega)
      (by simpa using le_narayana_add_two m)).2
  exact hlt (minNarayanaRounds m - 1) (by omega)

/-- Pure-`Nat` logarithmic upper bound replacing external real-root approximation: for every `m`,
`r(m) <= 2 * clog2 m + 2`. -/
theorem minNarayanaRounds_le_two_clog2_add_two (m : Nat) :
    minNarayanaRounds m <= 2 * clog2 m + 2 :=
  minNarayanaRounds_minimal (Nat.le_trans (le_pow_clog2 m) (pow_two_le_narayana (clog2 m)))

/-- Binary string (`false` represents bit `0`, `true` represents bit `1`). -/
abbrev BitStr := List Bool

/-- Transmission cost `C(x)`: `1` per `0`-bit (`false`) and `3` per `1`-bit (`true`). -/
def bitCost : BitStr -> Nat
  | [] => 0 | false :: xs => 1 + bitCost xs | true :: xs => 3 + bitCost xs

/-- Cost additivity over string concatenation. -/
theorem bitCost_append (x y : BitStr) : bitCost (x ++ y) = bitCost x + bitCost y := by
  induction x with
  | nil => simp [bitCost]
  | cons b xs ih => cases b <;> simp only [List.cons_append, bitCost, ih] <;> omega

/-- Cost of a single bit (`1` for `false`, `3` for `true`). -/
def bitWeight (b : Bool) : Nat := if b then 3 else 1

/-- Relating `bitCost (s.take (j + 1))` to `bitCost (s.take j)` when `j < s.length`. -/
theorem bitCost_take_succ {s : BitStr} {j : Nat} (hj : j < s.length) :
    bitCost (s.take (j + 1)) = bitCost (s.take j) + bitWeight s[j] := by
  induction s generalizing j with
  | nil => cases hj
  | cons b xs ih =>
    cases j with
    | zero => cases b <;> simp [bitCost, bitWeight]
    | succ j' =>
      have hsub := ih (j := j') (by simp at hj; omega)
      cases b <;> simp only [List.take_succ_cons, bitCost, List.getElem_cons_succ, hsub] <;> omega

/-- Strict monotonicity of `bitCost (s.take j)` for `j1 < j2 <= s.length`. -/
theorem bitCost_take_lt_of_lt {s : BitStr} {j1 j2 : Nat}
    (hlt : j1 < j2) (hle : j2 <= s.length) : bitCost (s.take j1) < bitCost (s.take j2) := by
  induction j2 with
  | zero => omega
  | succ k ih =>
    have hstep := bitCost_take_succ (s := s) (j := k) (by omega)
    have hw : 1 <= bitWeight s[k] := by cases s[k] <;> simp [bitWeight]
    by_cases h1 : j1 = k
    . subst h1; omega
    . have := ih (by omega) (by omega); omega

/-- Monotonicity of `bitCost (s.take j)` for `j1 <= j2 <= s.length`. -/
theorem bitCost_take_le_of_le {s : BitStr} {j1 j2 : Nat}
    (hle1 : j1 <= j2) (hle2 : j2 <= s.length) : bitCost (s.take j1) <= bitCost (s.take j2) := by
  by_cases h : j1 = j2
  . subst h; exact Nat.le_refl _
  . exact Nat.le_of_lt (bitCost_take_lt_of_lt (by omega) hle2)

/-- Injectivity of `j -> bitCost (s.take j)` on `0 <= j <= s.length`. -/
theorem bitCost_take_inj {s : BitStr} {j1 j2 : Nat}
    (h1 : j1 <= s.length) (h2 : j2 <= s.length)
    (heq : bitCost (s.take j1) = bitCost (s.take j2)) : j1 = j2 := by
  by_cases hlt : j1 < j2
  . have := bitCost_take_lt_of_lt hlt h2; omega
  . by_cases hgt : j2 < j1
    . have := bitCost_take_lt_of_lt hgt h1; omega
    . omega

/-- Key pipelining gap lemma: if `s[j'] = true`, no prefix `s.take j` has cost `C(pre_{j'}(s)) + 1`
or `C(pre_{j'}(s)) + 2`. -/
theorem bitCost_take_gap_of_true {s : BitStr} {j j' : Nat}
    (hj : j <= s.length) (hj' : j' < s.length) (ht : s[j'] = true) :
    Not (bitCost (s.take j) = bitCost (s.take j') + 1) /\
    Not (bitCost (s.take j) = bitCost (s.take j') + 2) := by
  have hnext : bitCost (s.take (j' + 1)) = bitCost (s.take j') + 3 := by
    have h := bitCost_take_succ hj'; rw [ht] at h; simpa [bitWeight] using h
  by_cases hle : j <= j'
  . have := bitCost_take_le_of_le (s := s) hle (by omega); exact And.intro (fun _ => by omega) (fun _ => by omega)
  . have := bitCost_take_le_of_le (s := s) (by omega : j' + 1 <= j) hj
    exact And.intro (fun _ => by omega) (fun _ => by omega)

/-- Prefix relation on binary strings. -/
def IsPrefix (x y : BitStr) : Prop := Exists fun z => y = x ++ z

/-- A list of binary strings is prefix-free if no string in `S` is a prefix of another. -/
def PrefixFree (S : List BitStr) : Prop :=
  forall x y, Membership.mem S x -> Membership.mem S y -> IsPrefix x y -> x = y

/-- Recursive Narayana prefix-free code `W_i` (Nanahji 2022 Section 4, p. 6). -/
def narayanaCode : Nat -> List BitStr
  | 0 => [[false]] | 1 => [[true]] | 2 => [[true]] | 3 => [[false], [true]]
  | 4 => [[false, false], [false, true], [true]]
  | 5 => [[false, false, false], [false, false, true], [false, true], [true]]
  | n + 6 => (narayanaCode (n + 5)).map (false :: .) ++ (narayanaCode (n + 3)).map (true :: .)

/-- Exact cardinality `|W_i| = w_i` for every `i >= 0`. -/
theorem narayanaCode_length : forall i : Nat, (narayanaCode i).length = narayana i
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | n + 6 => by simp only [narayanaCode, List.length_append, List.length_map, narayanaCode_length]; rfl

/-- Every codeword in `W_i` is non-empty (`|w| >= 1`). -/
theorem narayanaCode_nonempty_words :
    forall (i : Nat) (w : BitStr), Membership.mem (narayanaCode i) w -> 0 < w.length
  | 0, w, hw => by simp [narayanaCode] at hw; subst hw; decide
  | 1, w, hw => by simp [narayanaCode] at hw; subst hw; decide
  | 2, w, hw => by simp [narayanaCode] at hw; subst hw; decide
  | 3, w, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl <;> decide
  | 4, w, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl | rfl <;> decide
  | 5, w, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
  | n + 6, w, hw => by
    simp only [narayanaCode, List.mem_append, List.mem_map] at hw
    cases hw with
    | inl h => match h with | Exists.intro _ (And.intro _ heq) => subst heq; simp
    | inr h => match h with | Exists.intro _ (And.intro _ heq) => subst heq; simp

/-- Every `W_i` is duplicate-free (`Nodup`). -/
theorem narayanaCode_nodup : forall i : Nat, (narayanaCode i).Nodup
  | 0 => by decide | 1 => by decide | 2 => by decide | 3 => by decide | 4 => by decide | 5 => by decide
  | n + 6 => by
    have h1 := nodup_map_on (f := (false :: .)) (narayanaCode_nodup (n + 5)) (fun _ _ _ _ h => (List.cons.inj h).2)
    have h2 := nodup_map_on (f := (true :: .)) (narayanaCode_nodup (n + 3)) (fun _ _ _ _ h => (List.cons.inj h).2)
    simp only [narayanaCode]; rw [List.nodup_append]
    refine And.intro h1 (And.intro h2 (fun x hx y hy hxy => ?_))
    subst hxy
    match List.mem_map.1 hx, List.mem_map.1 hy with
    | Exists.intro _ (And.intro _ hfx), Exists.intro _ (And.intro _ htx) => rw [<- hfx] at htx; cases htx

/-- **Lemma 4.5 (Nanahji 2022):** For all `i >= 0`, `W_i` is prefix-free. -/
theorem lemma4_5_narayanaCode_prefixFree : forall i : Nat, PrefixFree (narayanaCode i)
  | 0 => fun _ _ hx hy _ => by simp [narayanaCode] at hx hy; subst hx; subst hy; rfl
  | 1 => fun _ _ hx hy _ => by simp [narayanaCode] at hx hy; subst hx; subst hy; rfl
  | 2 => fun _ _ hx hy _ => by simp [narayanaCode] at hx hy; subst hx; subst hy; rfl
  | 3 => fun _ _ hx hy hp => by
    match hp with
    | Exists.intro _ hz =>
      simp [narayanaCode] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try rfl) <;> simp at hz
  | 4 => fun _ _ hx hy hp => by
    match hp with
    | Exists.intro _ hz =>
      simp [narayanaCode] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> (try rfl) <;> simp at hz
  | 5 => fun _ _ hx hy hp => by
    match hp with
    | Exists.intro _ hz =>
      simp [narayanaCode] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        (try rfl) <;> simp at hz
  | n + 6 => fun x y hx hy hp => by
    cases hp with
    | intro z hz =>
      simp only [narayanaCode, List.mem_append, List.mem_map] at hx hy
      cases hx with
      | inl hxu =>
        cases hxu with | intro u hu =>
          rw [<- hu.2] at hz; rw [<- hu.2]; cases hy with
          | inl hyv =>
            cases hyv with | intro v hv =>
              rw [<- hv.2] at hz; rw [<- hv.2]; simp only [List.cons_append] at hz
              rw [lemma4_5_narayanaCode_prefixFree (n + 5) u v hu.1 hv.1 (Exists.intro z (List.cons.inj hz).2)]
          | inr hyv => cases hyv with | intro _ hv => rw [<- hv.2] at hz; simp only [List.cons_append] at hz; cases hz
      | inr hxu =>
        cases hxu with | intro u hu =>
          rw [<- hu.2] at hz; rw [<- hu.2]; cases hy with
          | inl hyv => cases hyv with | intro _ hv => rw [<- hv.2] at hz; simp only [List.cons_append] at hz; cases hz
          | inr hyv =>
            cases hyv with | intro v hv =>
              rw [<- hv.2] at hz; rw [<- hv.2]; simp only [List.cons_append] at hz
              rw [lemma4_5_narayanaCode_prefixFree (n + 3) u v hu.1 hv.1 (Exists.intro z (List.cons.inj hz).2)]

/-- Helper for `take (len - 1)` after prepending a bit to a non-empty string. -/
private theorem take_pred_cons (b : Bool) {u : BitStr} (hu : 0 < u.length) :
    (b :: u).take ((b :: u).length - 1) = b :: u.take (u.length - 1) := by
  cases u with | nil => cases hu | cons _ _ => simp

/-- **Lemma 4.6 (Nanahji 2022):** For all `i >= 3` and all `w in W_i`,
`C(pre_{|w|-1}(w)) <= i - 3`. -/
theorem lemma4_6_narayanaCode_cost :
    forall (i : Nat), 3 <= i ->
      forall w : BitStr, Membership.mem (narayanaCode i) w ->
        bitCost (w.take (w.length - 1)) <= i - 3
  | 0, hi, _, _ => by omega | 1, hi, _, _ => by omega | 2, hi, _, _ => by omega
  | 3, _, _, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl <;> decide
  | 4, _, _, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl | rfl <;> decide
  | 5, _, _, hw => by simp [narayanaCode] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
  | n + 6, _, _, hw => by
    simp only [narayanaCode, List.mem_append, List.mem_map] at hw
    cases hw with
    | inl h =>
      cases h with | intro u hu =>
        rw [<- hu.2]; have hih := lemma4_6_narayanaCode_cost (n + 5) (by omega) u hu.1
        rw [take_pred_cons false (narayanaCode_nonempty_words (n + 5) u hu.1)]; simp only [bitCost]; omega
    | inr h =>
      cases h with | intro u hu =>
        rw [<- hu.2]; have hih := lemma4_6_narayanaCode_cost (n + 3) (by omega) u hu.1
        rw [take_pred_cons true (narayanaCode_nonempty_words (n + 3) u hu.1)]; simp only [bitCost]; omega

/-- Indexing into a `Nodup` list is injective. -/
theorem nodup_getElem_inj {alpha : Type} :
    forall {xs : List alpha}, xs.Nodup ->
      forall {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
        xs[i]'hi = xs[j]'hj -> i = j := by
  intro xs; induction xs with
  | nil => intro _ _ _ hi; cases hi
  | cons x xs ih =>
    intro hnd i j hi hj heq; rw [List.nodup_cons] at hnd
    cases i with
    | zero => cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (by rw [heq]; exact List.getElem_mem (by simp at hj; omega)))
    | succ i' => cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (by rw [<- heq]; exact List.getElem_mem (by simp at hi; omega)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq; omega

/-- Encode message `mu : Fin m` into the `mu`-th codeword of `W_{r(m)}`. -/
def encodeMsg (m : Nat) (mu : Fin m) : BitStr :=
  let r := minNarayanaRounds m
  have hlt : mu.val < (narayanaCode r).length := by
    rw [narayanaCode_length]; exact Nat.lt_of_lt_of_le mu.isLt (narayana_minNarayanaRounds_ge m)
  (narayanaCode r)[mu.val]'hlt

/-- Every encoded codeword belongs to `W_{r(m)}`. -/
theorem encodeMsg_mem (m : Nat) (mu : Fin m) :
    Membership.mem (narayanaCode (minNarayanaRounds m)) (encodeMsg m mu) := by
  unfold encodeMsg; exact List.getElem_mem _

/-- Decode a received binary string back into `Fin m` by scanning `W_{r(m)}`. -/
def decodeMsgAux (m : Nat) (target : BitStr) : Nat -> Option (Fin m)
  | 0 => none
  | k + 1 =>
    if h : k < m then
      if encodeMsg m (Fin.mk k h) == target then some (Fin.mk k h) else decodeMsgAux m target k
    else decodeMsgAux m target k

/-- Lossless decoder inverting `encodeMsg m` on `W_{r(m)}`. -/
def decodeMsg (m : Nat) (target : BitStr) : Option (Fin m) := decodeMsgAux m target m

/-- Injectivity of `encodeMsg m` (follows directly from `(W_{r(m)}).Nodup`). -/
theorem encodeMsg_inj {m : Nat} {mu1 mu2 : Fin m}
    (h : encodeMsg m mu1 = encodeMsg m mu2) : mu1 = mu2 := by
  unfold encodeMsg at h; exact Fin.ext (nodup_getElem_inj (narayanaCode_nodup (minNarayanaRounds m)) _ _ h)

/-- Left-inverse law `decodeMsg m (encodeMsg m mu) = some mu`. -/
theorem decodeMsg_encodeMsg (m : Nat) (mu : Fin m) :
    decodeMsg m (encodeMsg m mu) = some mu := by
  have haux : forall k : Nat, mu.val < k -> k <= m -> decodeMsgAux m (encodeMsg m mu) k = some mu := by
    intro k; induction k with
    | zero => intro _ _; omega
    | succ k ih =>
      intro hlt hle; unfold decodeMsgAux; have hk : k < m := by omega
      simp only [hk, dite_true]
      by_cases heq : k = mu.val
      . subst heq; have hfin : Fin.mk mu.val hk = mu := Fin.ext rfl; simp [hfin]
      . have hne : (encodeMsg m (Fin.mk k hk) == encodeMsg m mu) = false := by
          cases hbeq : (encodeMsg m (Fin.mk k hk) == encodeMsg m mu) with
          | false => rfl
          | true => exact False.elim (heq (congrArg Fin.val (encodeMsg_inj (eq_of_beq hbeq))))
        simp only [hne, Bool.false_eq_true, ite_false]; exact ih (by omega) (by omega)
  exact haux m mu.isLt (Nat.le_refl m)

end NarayanaCode

/-! ## Section 4: Hard Layered Bipartite Family `E_D` and 1D Level Semantics -/

section LayeredGraphED

/-- BFS level assigned to vertex index `v` in `E_D`: `0 -> 0`, `2*l - 1, 2*l -> l`. -/
def edLevel (v : Nat) : Nat := (v + 1) / 2

/-- Hard layered bipartite graph `E_D` on `2*D + 1` vertices (source `0`, two twin nodes at each
level `1 <= l <= D`, complete bipartite edges between adjacent levels). -/
def edGraph (D : Nat) : RadioGraph (2 * D + 1) where
  adj := fun u v => decide (edLevel u.val + 1 = edLevel v.val \/ edLevel v.val + 1 = edLevel u.val)
  source := Fin.mk 0 (by omega)
  symm := fun u v => by
    by_cases h : edLevel u.val + 1 = edLevel v.val \/ edLevel v.val + 1 = edLevel u.val
    . have h' : edLevel v.val + 1 = edLevel u.val \/ edLevel u.val + 1 = edLevel v.val := h.elim Or.inr Or.inl
      simp [h, h']
    . have h' : Not (edLevel v.val + 1 = edLevel u.val \/ edLevel u.val + 1 = edLevel v.val) :=
        fun hc => h (hc.elim Or.inr Or.inl)
      simp [h, h']
  irrefl := fun v => by simp

/-- Exact walk of length `edLevel v.val` from source `0` to `v` in `edGraph D`. -/
private theorem edGraph_hasWalk_edLevel (D : Nat) :
    forall (k : Nat) (v : Fin (2 * D + 1)), edLevel v.val = k -> HasWalk (edGraph D) k (edGraph D).source v := by
  intro k; induction k with
  | zero =>
    intro v hv
    rw [show v = (edGraph D).source from Fin.ext (by unfold edLevel at hv; dsimp [edGraph]; omega)]
    exact HasWalk.zero _
  | succ k ih =>
    intro v hv; let prev : Fin (2 * D + 1) := Fin.mk (2 * k) (by have := v.isLt; unfold edLevel at hv; omega)
    have hprevLv : edLevel prev.val = k := by dsimp [prev, edLevel]; omega
    exact HasWalk.succ (ih prev hprevLv) (by simp [edGraph, hprevLv, hv])

/-- `edGraph D` is connected for every `D : Nat`. -/
theorem edGraph_connected (D : Nat) : Connected (edGraph D) :=
  fun v => Exists.intro (edLevel v.val) (edGraph_hasWalk_edLevel D (edLevel v.val) v rfl)
/-- Every walk of length `k` from `u` to `v` in `edGraph D` satisfies `edLevel v <= edLevel u + k`. -/
private theorem edLevel_le_of_hasWalk {D k : Nat} {u v : Fin (2 * D + 1)}
    (hw : HasWalk (edGraph D) k u v) : edLevel v.val <= edLevel u.val + k := by
  induction hw with
  | zero _ => omega
  | succ _ hadj ih =>
    simp only [edGraph, decide_eq_true_eq] at hadj; cases hadj with | inl _ => omega | inr _ => omega

/-- Exact BFS level formula in `edGraph D`: `level (edGraph D) v = edLevel v.val`. -/
theorem edGraph_level (D : Nat) (v : Fin (2 * D + 1)) :
    level (edGraph D) v = edLevel v.val := by
  have h1 := level_le_of_hasWalk (edGraph_connected D) (edGraph_hasWalk_edLevel D _ v rfl)
  have h2 := edLevel_le_of_hasWalk (hasWalk_level (edGraph_connected D) v)
  have h0 : edLevel (edGraph D).source.val = 0 := by simp [edGraph, edLevel]
  omega

/-- Exact source eccentricity `eccentricity (edGraph D) = D`. -/
theorem edGraph_eccentricity (D : Nat) : eccentricity (edGraph D) = D := by
  have hle : eccentricity (edGraph D) <= D := by
    match exists_node_at_eccentricity (edGraph D) with
    | Exists.intro v hv => rw [<- hv, edGraph_level]; have := v.isLt; unfold edLevel; omega
  have hge : D <= eccentricity (edGraph D) := by
    let vMax : Fin (2 * D + 1) := Fin.mk (2 * D) (by omega)
    have h1 := level_le_eccentricity (edGraph D) vMax; rw [edGraph_level] at h1
    have h2 : edLevel vMax.val = D := by dsimp [vMax, edLevel]; omega
    omega
  omega

/-- Boolean transmission predicate on a `CDAct`. -/
def isTxAct {Msg : Type} : CDAct Msg -> Bool | .listen => false | .transmit _ => true

/-- Message payload extractor on a `CDAct`. -/
def txMsgOf {Msg : Type} : CDAct Msg -> Option Msg | .listen => none | .transmit m => some m

/-- Whether a level state `Option A.St` at `(l, isLast)` transmits in the next round. -/
def levelTxOpt {M : Type} (A : CDAlgo M) (l : Nat) (isLast : Bool) : Option A.St -> Bool
  | none => false | some st => isTxAct (A.action l isLast st)

/-- Optional message transmitted by a level state at `(l, isLast)`. -/
def levelTxMsgOpt {M : Type} (A : CDAlgo M) (l : Nat) (isLast : Bool) : Option A.St -> Option A.Msg
  | none => none | some st => txMsgOf (A.action l isLast st)

/-- Single-node transition on `Option A.St` given channel observation `obs`. -/
def levelStepNode {M : Type} (A : CDAlgo M) (l : Nat) (isLast : Bool)
    (ost : Option A.St) (obs : CDObs A.Msg) : Option A.St :=
  match ost with
  | none => match obs with | .silence => none | _ => some (A.wakeTrans l isLast obs)
  | some st => match A.action l isLast st with
    | .transmit _ => some (A.stepTransmit l isLast st)
    | .listen => some (A.stepListen l isLast st obs)

/-- 1-dimensional collision-detection channel observation at level `l` in `E_D` (`D >= 2`). -/
def levelObs {M : Type} (A : CDAlgo M) (D : Nat) (prev : Nat -> Option A.St) (l : Nat) :
    CDObs A.Msg :=
  match l with
  | 0 => if levelTxOpt A 1 false (prev 1) then .collision else .silence
  | 1 =>
    if levelTxOpt A 2 (decide (2 = D)) (prev 2) then .collision
    else match levelTxMsgOpt A 0 false (prev 0) with | some m => .single m | none => .silence
  | l' + 2 =>
    let txPrev := levelTxOpt A (l' + 1) false (prev (l' + 1))
    let txNext :=
      if l' + 2 < D then levelTxOpt A (l' + 3) (decide (l' + 3 = D)) (prev (l' + 3)) else false
    if txPrev || txNext then .collision else .silence

/-- Closed-form unfolding of `levelObs` for any level `l >= 2`. -/
theorem levelObs_ge2 {M : Type} (A : CDAlgo M) (D : Nat) (prev : Nat -> Option A.St)
    {l : Nat} (hl : 2 <= l) :
    levelObs A D prev l =
      if levelTxOpt A (l - 1) false (prev (l - 1)) ||
         (if l < D then levelTxOpt A (l + 1) (decide (l + 1 = D)) (prev (l + 1)) else false)
      then .collision else .silence := by
  match l, hl with | _ + 2, _ => rfl

/-- 1-dimensional twin-reduced synchronous execution `s_A(D, mu, l, t)` of `CDAlgo` `A` on `E_D`.
-/
def levelExec {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) : Nat -> Nat -> Option A.St
  | 0, l => if l = 0 then some (A.initSource mu) else none
  | t + 1, l =>
    levelStepNode A l (decide (l = D)) (levelExec A D mu t l) (levelObs A D (levelExec A D mu t) l)

/-- `filterMap f xs` has length `>= 2` if two distinct members of `Nodup` `xs` map to `some _`. -/
private theorem filterMap_two {alpha beta : Type} (f : alpha -> Option beta) :
    forall {xs : List alpha}, xs.Nodup ->
      forall {x y : alpha}, Not (x = y) -> Membership.mem xs x -> Membership.mem xs y ->
        (Exists fun a => f x = some a) -> (Exists fun b => f y = some b) ->
        Exists fun a => Exists fun b => Exists fun rest => xs.filterMap f = a :: b :: rest := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ hx; cases hx
  | cons z zs ih =>
    intro hnd x y hne hx hy hfx hfy; rw [List.nodup_cons] at hnd
    have hhead : forall {u v : alpha}, u = z -> Membership.mem zs v ->
        (Exists fun a => f u = some a) -> (Exists fun b => f v = some b) ->
        Exists fun a => Exists fun b => Exists fun rest => (z :: zs).filterMap f = a :: b :: rest := by
      intro u v huz hv hfu hfv; subst huz
      match hfu, hfv with
      | Exists.intro a hfa, Exists.intro b hfb =>
        have hb : Membership.mem (zs.filterMap f) b := List.mem_filterMap.2 (Exists.intro v (And.intro hv hfb))
        cases hfm : zs.filterMap f with
        | nil => rw [hfm] at hb; cases hb
        | cons c cs => exact Exists.intro a (Exists.intro c (Exists.intro cs (by simp [hfa, hfm])))
    cases List.mem_cons.1 hx with
    | inl hxz => cases List.mem_cons.1 hy with
      | inl hyz => exact False.elim (hne (hxz.trans hyz.symm)) | inr hyz => exact hhead hxz hyz hfx hfy
    | inr hxz => cases List.mem_cons.1 hy with
      | inl hyz => exact hhead hyz hxz hfy hfx
      | inr hyz => match ih hnd.2 hne hxz hyz hfx hfy with
        | Exists.intro a (Exists.intro b (Exists.intro rest hfm)) =>
          cases hfz : f z with
          | none => exact Exists.intro a (Exists.intro b (Exists.intro rest (by simp [hfz, hfm])))
          | some c => exact Exists.intro c (Exists.intro a (Exists.intro (b :: rest) (by simp [hfz, hfm])))

/-- `filterMap f xs = [m]` when `x` is the unique member of `Nodup` `xs` mapping to `some _`. -/
private theorem filterMap_one {alpha beta : Type} (f : alpha -> Option beta) :
    forall {xs : List alpha}, xs.Nodup ->
      forall {x : alpha} {m : beta}, Membership.mem xs x -> f x = some m ->
        (forall y, Membership.mem xs y -> (Exists fun b => f y = some b) -> y = x) ->
        xs.filterMap f = [m] := by
  intro xs; induction xs with
  | nil => intro _ _ _ hx; cases hx
  | cons z zs ih =>
    intro hnd x m hx hfx huniq; rw [List.nodup_cons] at hnd
    cases List.mem_cons.1 hx with
    | inl hxz =>
      subst hxz
      have hrest : zs.filterMap f = [] := by
        cases hfm : zs.filterMap f with
        | nil => rfl
        | cons b _ =>
          have hb : Membership.mem (zs.filterMap f) b := by rw [hfm]; exact List.mem_cons_self
          match List.mem_filterMap.1 hb with
          | Exists.intro y (And.intro hy hfy) =>
            have hyx := huniq y (List.mem_cons_of_mem x hy) (Exists.intro b hfy)
            subst hyx; exact False.elim (hnd.1 hy)
      simp [hfx, hrest]
    | inr hxz =>
      have hfz : f z = none := by
        cases h : f z with
        | none => rfl
        | some b =>
          have hzx := huniq z List.mem_cons_self (Exists.intro b h)
          subst hzx; exact False.elim (hnd.1 hxz)
      simp only [List.filterMap_cons, hfz]
      exact ih hnd.2 hxz hfx (fun y hy hb => huniq y (List.mem_cons_of_mem z hy) hb)

/-- Helper: `cdChannelObs` is `.silence` when no neighbor transmits. -/
private theorem cdObs_silence {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n)
    (hnone : forall u : Fin n, G.adj u v = true -> Not (Exists fun m => acts u = .transmit m)) :
    cdChannelObs G acts v = .silence := by
  have hnil : (List.finRange n).filterMap (nbTx G acts v) = [] := by
    cases h : (List.finRange n).filterMap (nbTx G acts v) with
    | nil => rfl
    | cons m _ =>
      have hm : Membership.mem ((List.finRange n).filterMap (nbTx G acts v)) m := by
        rw [h]; exact List.mem_cons_self
      match List.mem_filterMap.1 hm with
      | Exists.intro u (And.intro _ hs) =>
        have h' := nbTx_eq_some.1 hs; exact False.elim (hnone u h'.1 (Exists.intro m h'.2))
  unfold cdChannelObs neighborTransmissions; rw [hnil]; rfl

/-- Helper: `cdChannelObs` is `.collision` when two distinct neighbors transmit. -/
private theorem cdObs_collision {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) {u1 u2 : Fin n} (hne : Not (u1 = u2))
    (ha1 : G.adj u1 v = true) (ha2 : G.adj u2 v = true)
    (ht1 : Exists fun m1 => acts u1 = .transmit m1) (ht2 : Exists fun m2 => acts u2 = .transmit m2) :
    cdChannelObs G acts v = .collision := by
  have hf1 := match ht1 with | Exists.intro m1 h => Exists.intro m1 (nbTx_eq_some.2 (And.intro ha1 h))
  have hf2 := match ht2 with | Exists.intro m2 h => Exists.intro m2 (nbTx_eq_some.2 (And.intro ha2 h))
  match filterMap_two (nbTx G acts v) (List.nodup_finRange n) hne
      (List.mem_finRange u1) (List.mem_finRange u2) hf1 hf2 with
  | Exists.intro _ (Exists.intro _ (Exists.intro _ hfm)) =>
    unfold cdChannelObs neighborTransmissions; rw [hfm]; rfl

/-- Helper: `cdChannelObs` is `.single m` when `u` is the unique transmitting neighbor of `v`. -/
private theorem cdObs_single {n : Nat} {Msg : Type} (G : RadioGraph n)
    (acts : Fin n -> RadioAction Msg) (v : Fin n) {u : Fin n} {m : Msg}
    (ha : G.adj u v = true) (ht : acts u = .transmit m)
    (huniq : forall w : Fin n, G.adj w v = true -> (Exists fun m' => acts w = .transmit m') -> w = u) :
    cdChannelObs G acts v = .single m := by
  have hfm := filterMap_one (nbTx G acts v) (List.nodup_finRange n) (m := m) (List.mem_finRange u)
    (nbTx_eq_some.2 (And.intro ha ht)) (fun w _ hb =>
      match hb with | Exists.intro b hbw => have h' := nbTx_eq_some.1 hbw; huniq w h'.1 (Exists.intro b h'.2))
  unfold cdChannelObs neighborTransmissions; rw [hfm]; rfl

/-- **Twin-Symmetry Reduction (Section 5.1):** For every `D >= 2`, `CDAlgo` `A`, input `mu`, round
`t`, and vertex `v` of `E_D`, the real graph execution `cdRun (edGraph D) A mu t v` equals
`levelExec A D mu t (edLevel v.val)`. -/
theorem cdRun_edGraph_eq_levelExec {M : Type} (A : CDAlgo M) {D : Nat} (hD : 2 <= D) (mu : M) :
    forall (t : Nat) (v : Fin (2 * D + 1)),
      cdRun (edGraph D) A mu t v = levelExec A D mu t (edLevel v.val) := by
  intro t; induction t with
  | zero =>
    intro v; unfold cdRun levelExec
    by_cases hv : v = (edGraph D).source
    . subst hv; simp [edGraph, edLevel]
    . have hl0 : Not (edLevel v.val = 0) := fun h0 => hv (Fin.ext (by unfold edLevel at h0; dsimp [edGraph]; omega))
      simp [hv, hl0]
  | succ t ih =>
    intro v
    have hprev : cdRun (edGraph D) A mu t = fun u => levelExec A D mu t (edLevel u.val) := funext ih
    rw [cdRun, hprev]; dsimp only
    generalize hacts : (fun u : Fin (2 * D + 1) =>
      match levelExec A D mu t (edLevel u.val) with
      | none => RadioAction.listen
      | some st => (A.action (level (edGraph D) u)
          (decide (level (edGraph D) u = eccentricity (edGraph D))) st).toRadioAction) = acts
    have hact_tx : forall u : Fin (2 * D + 1),
        (Exists fun m => acts u = .transmit m) <->
          levelTxOpt A (edLevel u.val) (decide (edLevel u.val = D)) (levelExec A D mu t (edLevel u.val)) = true := by
      intro u; rw [<- hacts]; dsimp only; rw [edGraph_level, edGraph_eccentricity]
      cases levelExec A D mu t (edLevel u.val) with
      | none => exact Iff.intro (fun h => match h with | Exists.intro _ hc => by cases hc) (fun h => by cases h)
      | some st =>
        simp only [levelTxOpt]; cases A.action (edLevel u.val) (decide (edLevel u.val = D)) st with
        | listen => exact Iff.intro (fun h => match h with | Exists.intro _ hc => by cases hc) (fun h => by cases h)
        | transmit m => exact Iff.intro (fun _ => rfl) (fun _ => Exists.intro m rfl)
    have hpair : forall k : Nat, 1 <= k -> k <= D -> (k + 1 = edLevel v.val \/ edLevel v.val + 1 = k) ->
        levelTxOpt A k (decide (k = D)) (levelExec A D mu t k) = true ->
        cdChannelObs (edGraph D) acts v = .collision := by
      intro k hk1 hkD hstep htk
      let u1 : Fin (2 * D + 1) := Fin.mk (2 * k - 1) (by omega)
      let u2 : Fin (2 * D + 1) := Fin.mk (2 * k) (by omega)
      have hl1 : edLevel u1.val = k := by dsimp [u1, edLevel]; omega
      have hl2 : edLevel u2.val = k := by dsimp [u2, edLevel]; omega
      exact cdObs_collision (edGraph D) acts v (u1 := u1) (u2 := u2)
        (fun h => by have := congrArg Fin.val h; dsimp [u1, u2] at this; omega)
        (by simp only [edGraph, decide_eq_true_eq, hl1]; exact hstep)
        (by simp only [edGraph, decide_eq_true_eq, hl2]; exact hstep)
        ((hact_tx u1).2 (by rw [hl1]; exact htk)) ((hact_tx u2).2 (by rw [hl2]; exact htk))
    have hobsEq : cdChannelObs (edGraph D) acts v = levelObs A D (levelExec A D mu t) (edLevel v.val) := by
      have hvlt := v.isLt; have hlvLe : edLevel v.val <= D := by unfold edLevel; omega
      cases hlv : edLevel v.val with
      | zero =>
        unfold levelObs; have hd1 : decide (1 = D) = false := by simp; omega
        cases htx1 : levelTxOpt A 1 false (levelExec A D mu t 1) with
        | true =>
          simp only [ite_true]
          exact hpair 1 (Nat.le_refl 1) (by omega) (Or.inr (by omega)) (by rw [hd1]; exact htx1)
        | false =>
          simp only [Bool.false_eq_true, ite_false]; apply cdObs_silence; intro u hadj htx
          simp only [edGraph, decide_eq_true_eq, hlv] at hadj
          have ht := (hact_tx u).1 htx; rw [show edLevel u.val = 1 by omega, hd1, htx1] at ht; cases ht
      | succ l1 =>
        cases l1 with
        | zero =>
          unfold levelObs
          cases htx2 : levelTxOpt A 2 (decide (2 = D)) (levelExec A D mu t 2) with
          | true => simp only [ite_true]; exact hpair 2 (by omega) hD (Or.inr (by omega)) htx2
          | false =>
            simp only [Bool.false_eq_true, ite_false]; let u0 : Fin (2 * D + 1) := Fin.mk 0 (by omega)
            have hact0 : acts u0 = match levelExec A D mu t 0 with
                | none => RadioAction.listen | some st => (A.action 0 false st).toRadioAction := by
              rw [<- hacts]; dsimp only; rw [edGraph_level, edGraph_eccentricity]
              rw [show edLevel u0.val = 0 by simp [u0, edLevel], show decide (0 = D) = false by simp; omega]
            cases hm0 : levelTxMsgOpt A 0 false (levelExec A D mu t 0) with
            | some m =>
              have hau0 : acts u0 = .transmit m := by
                rw [hact0]; cases hp0 : levelExec A D mu t 0 with
                | none => rw [hp0] at hm0; cases hm0
                | some st =>
                  rw [hp0] at hm0; simp only [levelTxMsgOpt] at hm0
                  cases ha : A.action 0 false st with
                  | listen => rw [ha] at hm0; cases hm0
                  | transmit m' =>
                    rw [ha] at hm0; simp only [txMsgOf, Option.some.injEq] at hm0
                    subst hm0; dsimp only; rw [ha]; rfl
              have hadj0 : (edGraph D).adj u0 v = true := by
                have hu0l : edLevel u0.val = 0 := by simp [u0, edLevel]
                simp only [edGraph, decide_eq_true_eq, hlv, hu0l]; exact Or.inl trivial
              exact cdObs_single (edGraph D) acts v (u := u0) (m := m) hadj0 hau0 (fun w hadj htx => by
                simp only [edGraph, decide_eq_true_eq, hlv] at hadj
                cases hadj with
                | inl hw0 => exact Fin.ext (by unfold edLevel at hw0; dsimp [u0]; omega)
                | inr hw2 => have ht := (hact_tx w).1 htx; rw [show edLevel w.val = 2 by omega, htx2] at ht; cases ht)
            | none =>
              apply cdObs_silence; intro w hadj htx; simp only [edGraph, decide_eq_true_eq, hlv] at hadj
              cases hadj with
              | inl hw0 =>
                have hweq : w = u0 := Fin.ext (by unfold edLevel at hw0; dsimp [u0]; omega)
                subst hweq; rw [hact0] at htx
                match htx with
                | Exists.intro _ hm =>
                  cases hp0 : levelExec A D mu t 0 with
                  | none => rw [hp0] at hm; cases hm
                  | some st =>
                    rw [hp0] at hm hm0; dsimp only at hm; simp only [levelTxMsgOpt] at hm0
                    cases ha : A.action 0 false st with
                    | listen => rw [ha] at hm; cases hm
                    | transmit _ => rw [ha] at hm0; cases hm0
              | inr hw2 => have ht := (hact_tx w).1 htx; rw [show edLevel w.val = 2 by omega, htx2] at ht; cases ht
        | succ l' =>
          unfold levelObs; dsimp only; have hd1 : decide (l' + 1 = D) = false := by simp; omega
          cases htp : levelTxOpt A (l' + 1) false (levelExec A D mu t (l' + 1)) with
          | true =>
            simp only [Bool.true_or, ite_true]
            exact hpair (l' + 1) (by omega) (by omega) (Or.inl (by omega)) (by rw [hd1]; exact htp)
          | false =>
            simp only [Bool.false_or]
            by_cases hltD : l' + 2 < D
            . simp only [hltD, ite_true]
              cases htn : levelTxOpt A (l' + 3) (decide (l' + 3 = D)) (levelExec A D mu t (l' + 3)) with
              | true => simp only [ite_true]; exact hpair (l' + 3) (by omega) (by omega) (Or.inr (by omega)) htn
              | false =>
                simp only [Bool.false_eq_true, ite_false]; apply cdObs_silence; intro w hadj htx
                simp only [edGraph, decide_eq_true_eq, hlv] at hadj; have ht := (hact_tx w).1 htx
                cases hadj with
                | inl _ => rw [show edLevel w.val = l' + 1 by omega, hd1, htp] at ht; cases ht
                | inr _ => rw [show edLevel w.val = l' + 3 by omega, htn] at ht; cases ht
            . simp only [hltD, ite_false, Bool.false_eq_true]; apply cdObs_silence; intro w hadj htx
              simp only [edGraph, decide_eq_true_eq, hlv] at hadj; have ht := (hact_tx w).1 htx
              have hwle : edLevel w.val <= D := by have := w.isLt; unfold edLevel; omega
              cases hadj with
              | inl _ => rw [show edLevel w.val = l' + 1 by omega, hd1, htp] at ht; cases ht
              | inr _ => omega
    rw [edGraph_level, edGraph_eccentricity, hobsEq]; rfl

/-- Nodes at level `l` are awake at the end of round `t` of `levelExec A D mu`. -/
def AwakeAt {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) (l t : Nat) : Prop :=
  (levelExec A D mu t l).isSome = true

/-- Nodes at level `l` wake up at exact round `t` (`t >= 1`). -/
def WakesAt {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) (l t : Nat) : Prop :=
  1 <= t /\ Not (AwakeAt A D mu l (t - 1)) /\ AwakeAt A D mu l t

/-- Canonical post-wake state `c_A(l, 0)` for non-final levels `l >= 2`. -/
def wakeState {M : Type} (A : CDAlgo M) (l : Nat) : A.St := A.wakeTrans l false .collision

/-- Convert `Not (AwakeAt ...)` into `levelExec ... = none`. -/
theorem eq_none_of_not_awake {M : Type} {A : CDAlgo M} {D : Nat} {mu : M} {l t : Nat}
    (hna : Not (AwakeAt A D mu l t)) : levelExec A D mu t l = none := by
  cases h : levelExec A D mu t l with
  | none => rfl | some _ => exact False.elim (hna (by unfold AwakeAt; rw [h]; rfl))

/-- Non-source levels are asleep at round `0`. -/
theorem not_awake_zero {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l : Nat} (hl : 1 <= l) :
    Not (AwakeAt A D mu l 0) := by unfold AwakeAt levelExec; simp [show Not (l = 0) by omega]

/-- Once awake, a level remains awake in all subsequent rounds. -/
theorem awake_succ {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t : Nat}
    (ha : AwakeAt A D mu l t) : AwakeAt A D mu l (t + 1) := by
  unfold AwakeAt at ha; unfold AwakeAt levelExec levelStepNode
  cases h : levelExec A D mu t l with
  | none => rw [h] at ha; cases ha | some st => dsimp only; cases A.action l (decide (l = D)) st <;> rfl

/-- Monotonicity of wakefulness over time. -/
theorem awake_mono {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t1 t2 : Nat}
    (ha : AwakeAt A D mu l t1) (hle : t1 <= t2) : AwakeAt A D mu l t2 := by
  induction hle with | refl => exact ha | step _ ih => exact awake_succ A D mu ih

/-- Uniqueness of wake-up round. -/
theorem wakesAt_unique {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t1 t2 : Nat}
    (h1 : WakesAt A D mu l t1) (h2 : WakesAt A D mu l t2) : t1 = t2 := by
  by_cases hlt : t1 < t2
  . exact False.elim (h2.2.1 (awake_mono A D mu h1.2.2 (by omega)))
  . by_cases hgt : t2 < t1
    . exact False.elim (h1.2.1 (awake_mono A D mu h2.2.2 (by omega)))
    . omega

/-- Transmitting requires being awake. -/
theorem levelTxOpt_imp_awake {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) {l t : Nat} {b : Bool}
    (htx : levelTxOpt A l b (levelExec A D mu t l) = true) : AwakeAt A D mu l t := by
  unfold AwakeAt; cases h : levelExec A D mu t l with | none => rw [h] at htx; cases htx | some _ => rfl

/-- Contrapositive form of **Observation 5.2**: if level `l2 > l1 >= 1` is awake at round `t + 1`,
then level `l1` was already awake at round `t`. -/
theorem awake_succ_imp_prev_level {M : Type} (A : CDAlgo M) (D : Nat) (mu : M) :
    forall (t l1 l2 : Nat), 1 <= l1 -> l1 < l2 -> l2 <= D ->
      AwakeAt A D mu l2 (t + 1) -> AwakeAt A D mu l1 t := by
  intro t; induction t with
  | zero =>
    intro l1 l2 hl1 hlt hle ha; unfold AwakeAt levelExec levelStepNode at ha
    rw [levelObs_ge2 A D _ (by omega), eq_none_of_not_awake (not_awake_zero A D mu (by omega)),
      eq_none_of_not_awake (not_awake_zero A D mu (by omega)),
      eq_none_of_not_awake (not_awake_zero A D mu (by omega))] at ha
    by_cases hltD : l2 < D <;> simp [hltD, levelTxOpt] at ha
  | succ t ih =>
    intro l1 l2 hl1 hlt hle ha
    by_cases haPrev : AwakeAt A D mu l2 (t + 1)
    . exact awake_succ A D mu (ih l1 l2 hl1 hlt hle haPrev)
    . unfold AwakeAt levelExec levelStepNode at ha
      rw [eq_none_of_not_awake haPrev, levelObs_ge2 A D _ (by omega)] at ha
      cases htp : levelTxOpt A (l2 - 1) false (levelExec A D mu (t + 1) (l2 - 1)) with
      | true =>
        have haP := levelTxOpt_imp_awake A D mu htp
        by_cases heq : l1 = l2 - 1
        . rw [heq]; exact haP
        . exact awake_succ A D mu (ih l1 (l2 - 1) hl1 (by omega) (by omega) haP)
      | false =>
        by_cases hltD : l2 < D
        . simp only [htp, Bool.false_or, hltD, ite_true] at ha
          cases htn : levelTxOpt A (l2 + 1) (decide (l2 + 1 = D)) (levelExec A D mu (t + 1) (l2 + 1)) with
          | false => simp [htn] at ha
          | true =>
            exact awake_succ A D mu
              (ih l1 (l2 + 1) hl1 (by omega) (by omega) (levelTxOpt_imp_awake A D mu htn))
        . simp [htp, hltD] at ha

/-- **Observation 5.2 (Nanahji 2022):** Wake-up delay across levels. -/
theorem observation5_2_wake_delay {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l l' t : Nat} (hl : 1 <= l) (hlt : l < l') (hl' : l' <= D)
    (hna : Not (AwakeAt A D mu l t)) : Not (AwakeAt A D mu l' (t + 1)) :=
  fun ha => hna (awake_succ_imp_prev_level A D mu t l l' hl hlt hl' ha)

/-- **Observation 5.3 (Nanahji 2022):** For `2 <= l <= D`, if level `l` wakes at round `t`, then
level `l - 1` transmits at round `t`. -/
theorem observation5_3_prev_transmits {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l t : Nat} (hl : 2 <= l) (_hlD : l <= D) (hw : WakesAt A D mu l t) :
    levelTxOpt A (l - 1) false (levelExec A D mu (t - 1) (l - 1)) = true := by
  have ha := hw.2.2; rw [show t = (t - 1) + 1 by have := hw.1; omega] at ha
  unfold AwakeAt levelExec levelStepNode at ha
  rw [eq_none_of_not_awake hw.2.1, levelObs_ge2 A D _ hl] at ha
  cases htp : levelTxOpt A (l - 1) false (levelExec A D mu (t - 1) (l - 1)) with
  | true => rfl
  | false =>
    by_cases hltD : l < D
    . simp only [htp, Bool.false_or, hltD, ite_true] at ha
      cases htn : levelTxOpt A (l + 1) (decide (l + 1 = D)) (levelExec A D mu (t - 1) (l + 1)) with
      | false => simp [htn] at ha
      | true =>
        have ha3 := levelTxOpt_imp_awake A D mu htn
        cases ht' : t - 1 with
        | zero => rw [ht'] at ha3; exact False.elim (not_awake_zero A D mu (by omega) ha3)
        | succ t'' =>
          rw [ht'] at ha3
          have hb := awake_succ A D mu
            (awake_succ_imp_prev_level A D mu t'' l (l + 1) (by omega) (by omega) (by omega) ha3)
          rw [<- ht'] at hb; exact False.elim (hw.2.1 hb)
    . simp [htp, hltD] at ha

/-- **Lemma 5.4 (Nanahji 2022):** Multi-hop wake-up delay propagation across `d` levels. -/
theorem lemma5_4_multi_hop_delay {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l t : Nat} (hl : 1 <= l) (hna : Not (AwakeAt A D mu l t)) :
    forall d : Nat, l + d <= D -> Not (AwakeAt A D mu (l + d) (t + d)) := by
  intro d; induction d with
  | zero => intro _; simpa using hna
  | succ d ih =>
    intro hle
    exact observation5_2_wake_delay A D mu (l := l + d) (l' := l + d + 1) (t := t + d)
      (by omega) (by omega) (by omega) (ih (by omega))

/-- **Corollary 5.5 (Nanahji 2022):** For all `1 <= l <= D`, level `l` does not wake in the first
`l - 1` rounds. -/
theorem corollary5_5_earliest_wake {M : Type} (A : CDAlgo M) (D : Nat) (mu : M)
    {l : Nat} (hl : 1 <= l) (hlD : l <= D) : Not (AwakeAt A D mu l (l - 1)) := by
  have h := lemma5_4_multi_hop_delay A D mu (l := 1) (t := 0) (Nat.le_refl 1)
    (not_awake_zero A D mu (Nat.le_refl 1)) (l - 1) (by omega)
  simpa [show 1 + (l - 1) = l by omega] using h

end LayeredGraphED

end PNP.Nanahji22
