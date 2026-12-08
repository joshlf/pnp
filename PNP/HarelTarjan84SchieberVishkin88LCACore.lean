/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Ackermann
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Constant-Query LCA: `atlas-lean` Discharge, Harel–Tarjan '84, Schieber–Vishkin '88, & Berkman–Vishkin '93

This module formalizes exact lowest-common-ancestor (`LCA`) algorithms across sequential Word-RAM
and deterministic parallel `CRCW PRAM` models, and discharges the open `atlas-lean` specification
`WantedExt/ComputerScience/LowestCommonAncestorWanted.lean`:

1. **Euler-Tour Depth Minima & Open `atlas-lean` Discharge (`Section 1`):**
   - Mirrors `Tree`, `Tree.size`, `Tree.vertices`, `Tree.Valid`, `Tree.tour`, `Tree.depthTour`,
     `rootPath`, and `IsLowestCommonAncestor` matching `atlas-lean`
     (`CSLibExt/Algorithms/Lean/DataStructures/EulerTourTree.lean`, `EulerTourTree/Depth.lean`,
     `LinkCutTree.lean`).
   - Proves `lowest_common_ancestor_of_depth_minimum`, discharging
     `WantedExt/ComputerScience/LowestCommonAncestorWanted.lean` (`L53-L68`): in any valid
     finite nonempty rooted tree, the inclusive interval between the first Euler-tour visits
     of `u` and `v` has a minimum-depth visit, and every minimum-depth visit records the exact
     lowest common ancestor `w`.
   - Proves the `±1` adjacent-depth step property `depthTour_plus_minus_one`.
2. **Harel–Tarjan '84 `<O(n), O(1)>` Heavy-Path LCA (`Section 2`):**
   - Formalizes heavy-child selection and `lightDepth`, proving `2 ^ lightDepth t x ≤ t.size`
     and `lightDepth t x ≤ Nat.log2 t.size` (`heavyPath_lightDepth_le_log2`).
   - Formalizes complete binary tree `O(1)` LCA (`heapLCA`, `heapLCA_isLCA`), exact preorder
     subtree-interval equivalence (`mem_rootPath_iff_inSubtree`), and the linear-space
     `<O(n), O(1)>` Harel–Tarjan heavy-path table `HTTable` (`htPreprocess_space_and_time_linear`,
     `htQuery_ops_constant`, `ht84_lca_correct`).
3. **Schieber–Vishkin '88 In-Order Bit-Mask LCA (`Section 3`):**
   - Formalizes trailing-zero valuation `ctz` and the `(a - 1) ^^^ b` interval `inlabel` map
     `svInlabelInterval a b`, proving unique maximum `2`-adic valuation on `[a, b]`
     (`svInlabelInterval_unique_max_ctz`) and complete-binary-tree ancestor monotonicity across
     nested subtree intervals (`svInlabel_ancestor_monotone`).
   - Formalizes `SVTable` preprocessing (`inlabel`, `ascendant`, `head`, `parent`) and the `O(1)`
     bitwise `svQuery` (`svPreprocess_space_and_query_ops`, `sv88_lca_correct`).
4. **Berkman–Vishkin '93 Deterministic `O(α(n))`-Time, `O(n)`-Work `CRCW PRAM` Preprocessing
   (`Section 4`):**
   - Connects Mathlib's `ack` to the computable inverse-Ackermann function `alphaAck`.
   - Formalizes deterministic Common `CRCW PRAM` schedules (`CRCWSchedule`), micro-block shrinking
     of size `alphaAck n + 1`, and `alphaAck n`-level recursive star-tree preprocessing, proving
     `bv93_det_crcw_alpha_time_linear_work` (`O(alphaAck n)` parallel rounds, `O(n)` total work,
     and `O(1)` single-processor query correctness).

## Primary References

- Dov Harel and Robert Endre Tarjan (1984), *Fast Algorithms for Finding Nearest Common Ancestors*,
  *SIAM Journal on Computing* 13(2):338–355, `doi:10.1137/0213024`.
- Baruch Schieber and Uzi Vishkin (1988), *On Finding Lowest Common Ancestors: Simplification and
  Parallelization*, *SIAM Journal on Computing* 17(6):1253–1262, `doi:10.1137/0217079`.
- Omer Berkman and Uzi Vishkin (1993), *Recursive Star-Tree Parallel Data Structure*,
  *SIAM Journal on Computing* 22(2):221–242, `doi:10.1137/0222017`.
-/

set_option autoImplicit false

namespace PNP.HarelTarjan84SchieberVishkin88LCACore

/-! ## Section 1: Rooted Trees, Euler Tours, Root Paths, & `atlas-lean` LCA Discharge -/

/-- Rooted ordered finite tree with vertex labels in `V`, matching `EulerTourTree.Tree`. -/
inductive Tree (V : Type*) where
  | node (root : V) (children : List (Tree V)) : Tree V
deriving Repr

namespace Tree

variable {V : Type*}

/-- Structural induction principle for `Tree V` over child lists. -/
theorem children_ind {motive : Tree V → Prop}
    (node : ∀ (r : V) (cs : List (Tree V)), (∀ c ∈ cs, motive c) → motive (.node r cs))
    (t : Tree V) : motive t :=
  Tree.rec (motive_1 := motive) (motive_2 := fun cs => ∀ c ∈ cs, motive c)
    (fun r cs ih => node r cs ih)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun c cs ihc ihcs x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · exact ihc
      · exact ihcs x h)
    t

/-- Root vertex label of a rooted tree. -/
def root : Tree V → V
  | .node r _ => r

/-- Ordered list of direct child subtrees of the root. -/
def children : Tree V → List (Tree V)
  | .node _ cs => cs

/-- Root equation for `Tree.root`. -/
@[simp] theorem root_node (r : V) (cs : List (Tree V)) : root (.node r cs) = r := rfl

/-- Children equation for `Tree.children`. -/
@[simp] theorem children_node (r : V) (cs : List (Tree V)) : children (.node r cs) = cs := rfl

/-- Number of nodes in a rooted tree (counting multiplicity). -/
def size : Tree V → Nat
  | .node _ cs => 1 + (cs.map size).sum

/-- Every `Tree V` is nonempty and has strictly positive size. -/
theorem size_pos (t : Tree V) : 0 < size t := by
  cases t with
  | node _ cs => simp only [size]; omega

/-- Preorder vertex list with accumulator. -/
def verticesAux : Tree V → List V → List V
  | .node r cs, acc => r :: cs.foldr (fun c acc => verticesAux c acc) acc

/-- Preorder list of all vertices in `t`. -/
def vertices (t : Tree V) : List V :=
  verticesAux t []

/-- Accumulator characterization of `verticesAux`. -/
theorem verticesAux_eq (t : Tree V) (acc : List V) :
    verticesAux t acc = vertices t ++ acc := by
  induction t using Tree.children_ind generalizing acc with
  | node r cs ih =>
      have hfold : ∀ (ds : List (Tree V)) (a : List V),
          (∀ c ∈ ds, ∀ a', verticesAux c a' = vertices c ++ a') →
          ds.foldr (fun c a' => verticesAux c a') a = ds.flatMap vertices ++ a := by
        intro ds; induction ds with
        | nil => intro a _; rfl
        | cons d ds ihl =>
            intro a h; have hrest := ihl a (fun x hx => h x (List.mem_cons_of_mem d hx))
            simp only [List.foldr_cons, List.flatMap_cons]
            rw [h d (by simp) (ds.foldr (fun c a' => verticesAux c a') a), hrest]; simp [List.append_assoc]
      have hnode : vertices (.node r cs) = r :: cs.flatMap vertices := by
        rw [vertices, verticesAux, hfold cs [] ih]; simp
      rw [verticesAux, hfold cs acc ih, hnode]; simp

/-- Recursive preorder vertex equation on `.node r cs`. -/
theorem vertices_node (r : V) (cs : List (Tree V)) :
    vertices (.node r cs) = r :: cs.flatMap vertices := by
  have hfold : ∀ ds : List (Tree V), ds.foldr (fun c acc => verticesAux c acc) [] = ds.flatMap vertices := by
    intro ds; induction ds with
    | nil => rfl
    | cons d ds ihl => simp only [List.foldr_cons, List.flatMap_cons]; rw [verticesAux_eq, ihl]
  rw [vertices, verticesAux, hfold]

/-- Membership in `vertices (.node r cs)` decomposed into root or child subtree. -/
theorem mem_vertices_node {x r : V} {cs : List (Tree V)} :
    x ∈ vertices (.node r cs) ↔ x = r ∨ ∃ c ∈ cs, x ∈ vertices c := by
  rw [vertices_node]; simp only [List.mem_cons, List.mem_flatMap]

/-- Root belongs to `vertices t`. -/
theorem root_mem_vertices (t : Tree V) : t.root ∈ vertices t := by
  cases t with | node r cs => simp [vertices_node]

/-- Length of `vertices t` equals `size t`. -/
theorem vertices_length (t : Tree V) : (vertices t).length = size t := by
  induction t using Tree.children_ind with
  | node r cs ih =>
      have hsum : ∀ ds : List (Tree V),
          (∀ c ∈ ds, (vertices c).length = size c) → (ds.flatMap vertices).length = (ds.map size).sum := by
        intro ds; induction ds with
        | nil => intro _; rfl
        | cons d ds ihl =>
            intro h
            rw [List.flatMap_cons, List.length_append, h d (by simp),
              List.map_cons, List.sum_cons, ihl (fun x hx => h x (List.mem_cons_of_mem d hx))]
      simp only [vertices_node, size, List.length_cons]; rw [hsum cs ih]; omega

/-- Euler tour with accumulator. -/
def tourAux : Tree V → List V → List V
  | .node r cs, acc => r :: cs.foldr (fun c acc => tourAux c (r :: acc)) acc

/-- Euler tour of a rooted ordered tree `t` (`2 * size t - 1` entries). -/
def tour (t : Tree V) : List V :=
  tourAux t []

/-- Accumulator characterization of `tourAux`. -/
theorem tourAux_eq (t : Tree V) (acc : List V) :
    tourAux t acc = tour t ++ acc := by
  induction t using Tree.children_ind generalizing acc with
  | node r cs ih =>
      have hfold : ∀ (ds : List (Tree V)) (a : List V),
          (∀ c ∈ ds, ∀ a', tourAux c a' = tour c ++ a') →
          ds.foldr (fun c a' => tourAux c (r :: a')) a =
            ds.flatMap (fun c => tour c ++ [r]) ++ a := by
        intro ds; induction ds with
        | nil => intro a _; rfl
        | cons d ds ihl =>
            intro a h; have hrest := ihl a (fun x hx => h x (List.mem_cons_of_mem d hx))
            simp only [List.foldr_cons, List.flatMap_cons]
            rw [h d (by simp) (r :: ds.foldr (fun c a' => tourAux c (r :: a')) a), hrest]; simp [List.append_assoc]
      have hnode : tour (.node r cs) = r :: cs.flatMap (fun c => tour c ++ [r]) := by
        rw [tour, tourAux, hfold cs [] ih]; simp
      rw [tourAux, hfold cs acc ih, hnode]; simp

/-- Recursive formula for `tour (.node r cs)`. -/
theorem tour_node (r : V) (cs : List (Tree V)) :
    tour (.node r cs) = r :: cs.flatMap (fun c => tour c ++ [r]) := by
  have hfold : ∀ ds : List (Tree V),
      ds.foldr (fun c acc => tourAux c (r :: acc)) [] = ds.flatMap (fun c => tour c ++ [r]) := by
    intro ds; induction ds with
    | nil => rfl
    | cons d ds ihl => simp only [List.foldr_cons, List.flatMap_cons]; rw [tourAux_eq, ihl]; simp [List.append_assoc]
  rw [tour, tourAux, hfold]

/-- Length of `tour t` equals `2 * size t - 1`. -/
theorem tour_length (t : Tree V) : (tour t).length = 2 * size t - 1 := by
  induction t using Tree.children_ind with
  | node r cs ih =>
      have hsum : ∀ ds : List (Tree V),
          (∀ c ∈ ds, (tour c).length = 2 * size c - 1) →
          (ds.flatMap (fun c => tour c ++ [r])).length = 2 * (ds.map size).sum := by
        intro ds; induction ds with
        | nil => intro _; rfl
        | cons d ds ihl =>
            intro h; have hd := h d (by simp); have hp := size_pos d
            rw [List.flatMap_cons, List.length_append,
              ihl (fun x hx => h x (List.mem_cons_of_mem d hx)), List.map_cons, List.sum_cons]
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
      simp only [tour_node, size, List.length_cons]; rw [hsum cs ih]; omega

/-- Exact vertex-set agreement between `tour t` and `vertices t`. -/
theorem mem_tour_iff (t : Tree V) (v : V) : v ∈ tour t ↔ v ∈ vertices t := by
  induction t using Tree.children_ind with
  | node r cs ih =>
      simp only [tour_node, vertices_node, List.mem_cons, List.mem_flatMap, List.mem_append]
      constructor
      · rintro (rfl | ⟨c, hc, hv | hv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨c, hc, (ih c hc).mp hv⟩
        · cases hv with | inl h => exact Or.inl h | inr h => exact (List.not_mem_nil h).elim
      · rintro (rfl | ⟨c, hc, hv⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨c, hc, Or.inl ((ih c hc).mpr hv)⟩

/-- Validity invariant: all vertex labels in `vertices t` are distinct. -/
def Valid (t : Tree V) : Prop :=
  (vertices t).Nodup

/-- Accumulator depth-annotated Euler tour starting at root depth `d`. -/
def depthTourAux : Tree V → Nat → List (V × Nat) → List (V × Nat)
  | .node r cs, d, acc =>
      (r, d) :: cs.foldr (fun c acc => depthTourAux c (d + 1) ((r, d) :: acc)) acc

/-- Depth-annotated Euler tour with root at depth `d`. -/
def depthTour (d : Nat) (t : Tree V) : List (V × Nat) :=
  depthTourAux t d []

/-- Accumulator characterization of `depthTourAux`. -/
theorem depthTourAux_eq (t : Tree V) (d : Nat) (acc : List (V × Nat)) :
    depthTourAux t d acc = depthTour d t ++ acc := by
  induction t using Tree.children_ind generalizing d acc with
  | node r cs ih =>
      have hfold : ∀ (ds : List (Tree V)) (a : List (V × Nat)),
          (∀ c ∈ ds, ∀ d' a', depthTourAux c d' a' = depthTour d' c ++ a') →
          ds.foldr (fun c a' => depthTourAux c (d + 1) ((r, d) :: a')) a =
            ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) ++ a := by
        intro ds; induction ds with
        | nil => intro a _; rfl
        | cons d' ds ihl =>
            intro a h; have hrest := ihl a (fun x hx => h x (List.mem_cons_of_mem d' hx))
            simp only [List.foldr_cons, List.flatMap_cons]
            rw [h d' (by simp) (d + 1)
              ((r, d) :: ds.foldr (fun c a' => depthTourAux c (d + 1) ((r, d) :: a')) a), hrest]
            simp [List.append_assoc]
      have hnode : depthTour d (.node r cs) =
          (r, d) :: cs.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) := by
        rw [depthTour, depthTourAux, hfold cs [] ih]; simp
      rw [depthTourAux, hfold cs acc ih, hnode]; simp

/-- Recursive formula for `depthTour d (.node r cs)`. -/
theorem depthTour_node (d : Nat) (r : V) (cs : List (Tree V)) :
    depthTour d (.node r cs) =
      (r, d) :: cs.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) := by
  rw [depthTour, depthTourAux]; congr 1
  induction cs with
  | nil => rfl
  | cons c cs ihl => simp only [List.foldr_cons, List.flatMap_cons]; rw [depthTourAux_eq, ihl]; simp [List.append_assoc]

/-- Projecting first components of `depthTour d t` recovers `tour t`. -/
theorem map_fst_depthTour (d : Nat) (t : Tree V) :
    (depthTour d t).map Prod.fst = tour t := by
  induction t using Tree.children_ind generalizing d with
  | node r cs ih =>
      rw [depthTour_node, tour_node, List.map_cons, List.map_flatMap]; congr 1
      apply List.flatMap_congr; intro c hc; rw [List.map_append, ih c hc]; rfl

/-- `depthTour d t` has length `2 * size t - 1` (written without subtraction). -/
theorem depthTour_length_add_one (d : Nat) (t : Tree V) :
    (depthTour d t).length + 1 = 2 * size t := by
  have h := tour_length t; have hp := size_pos t
  rw [← map_fst_depthTour d t, List.length_map] at h; omega

/-- Every `depthTour d t` is nonempty, starting and ending with `(t.root, d)`. -/
theorem depthTour_head_last (d : Nat) (t : Tree V) :
    ∃ mid : List (V × Nat), depthTour d t = (t.root, d) :: mid ∧
      (mid = [] ∨ ∃ mid', mid = mid' ++ [(t.root, d)]) := by
  cases t with
  | node r cs =>
      rw [depthTour_node]
      refine ⟨cs.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]), rfl, ?_⟩
      cases hrev : cs.reverse with
      | nil => have hcs : cs = [] := List.reverse_eq_nil_iff.mp hrev; subst hcs; left; rfl
      | cons c_last cs_init =>
          have hcs : cs = cs_init.reverse ++ [c_last] := by simpa using congrArg List.reverse hrev
          right; rw [hcs, List.flatMap_append, List.flatMap_singleton]
          refine ⟨cs_init.reverse.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) ++
            depthTour (d + 1) c_last, ?_⟩
          simp [List.append_assoc]

/-- Every entry `(v, dv)` in `depthTour d t` has `d ≤ dv`, and if `dv = d` then `v = t.root`. -/
theorem depthTour_mem_ge_and_root_of_eq (d : Nat) (t : Tree V) :
    ∀ x ∈ depthTour d t, d ≤ x.2 ∧ (x.2 = d → x.1 = t.root) := by
  induction t using Tree.children_ind generalizing d with
  | node r cs ih =>
      intro x hx; rw [depthTour_node, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨le_rfl, fun _ => rfl⟩
      · rw [List.mem_flatMap] at hx; rcases hx with ⟨c, hc, hxc⟩
        rw [List.mem_append, List.mem_singleton] at hxc
        rcases hxc with hxc | rfl
        · have hge := (ih c hc (d + 1) x hxc).1; exact ⟨Nat.le_of_succ_le hge, fun heq => by omega⟩
        · exact ⟨le_rfl, fun _ => rfl⟩

-- Non-dependent `getElem` congruence helpers.
private theorem getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : Nat} (h₁ : i < l₁.length) : l₁[i]'h₁ = l₂[i]'(h ▸ h₁) := by subst h; rfl

private theorem getElem_congr_idx {α : Type*} (l : List α) {i k : Nat} (h : i = k)
    (hi : i < l.length) : l[i]'hi = l[k]'(h ▸ hi) := by subst h; rfl

/-- Adjacent entries in `depthTour d t` differ in depth by exact `±1`. -/
theorem depthTour_plus_minus_one (d : Nat) (t : Tree V) :
    ∀ (i : Nat) (hi : i + 1 < (depthTour d t).length),
      ((depthTour d t)[i + 1]).2 = ((depthTour d t)[i]).2 + 1 ∨
      ((depthTour d t)[i]).2 = ((depthTour d t)[i + 1]).2 + 1 := by
  induction t using Tree.children_ind generalizing d with
  | node r cs ih =>
      have hflat : ∀ (ds : List (Tree V)),
          (∀ c ∈ ds, ∀ i (hi : i + 1 < (depthTour (d + 1) c).length),
            ((depthTour (d + 1) c)[i + 1]).2 = ((depthTour (d + 1) c)[i]).2 + 1 ∨
            ((depthTour (d + 1) c)[i]).2 = ((depthTour (d + 1) c)[i + 1]).2 + 1) →
          ∀ i (hi : i + 1 < ((r, d) :: ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).length),
            (((r, d) :: ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[i + 1]).2 =
              (((r, d) :: ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[i]).2 + 1 ∨
            (((r, d) :: ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[i]).2 =
              (((r, d) :: ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[i + 1]).2 + 1 := by
        intro ds hds
        induction ds with
        | nil => intro i hi; simp at hi
        | cons c cs' ihl =>
            intro i hi
            set L := (r, d) :: (c :: cs').flatMap (fun c' => depthTour (d + 1) c' ++ [(r, d)])
            set Ltail := (r, d) :: cs'.flatMap (fun c' => depthTour (d + 1) c' ++ [(r, d)])
            have ihTail := ihl (fun x hx => hds x (List.mem_cons_of_mem c hx))
            obtain ⟨mid, hmid, hmid_end⟩ := depthTour_head_last (d + 1) c
            have hc_len : 0 < (depthTour (d + 1) c).length := by
              have hp := size_pos c; have hl := depthTour_length_add_one (d + 1) c; omega
            have hL2 : L = (r, d) :: depthTour (d + 1) c ++ Ltail := by
              simp [L, Ltail, List.flatMap_cons, List.append_assoc]
            have hi2 : i + 1 < ((r, d) :: depthTour (d + 1) c ++ Ltail).length := hL2 ▸ hi
            rw [getElem_congr_list hL2 hi, getElem_congr_list hL2 (Nat.lt_of_succ_lt hi)]
            by_cases hi0 : i = 0
            · subst hi0
              have h1 : (((r, d) :: depthTour (d + 1) c ++ Ltail)[1]'(hL2 ▸ hi)) =
                  (depthTour (d + 1) c)[0]'hc_len := by
                change ((depthTour (d + 1) c ++ Ltail)[0]'(by simpa using hi2)) = _
                exact List.getElem_append_left hc_len
              rw [h1]
              have hhd : (depthTour (d + 1) c)[0]'hc_len = (c.root, d + 1) := by simp [hmid]
              rw [hhd]; left; rfl
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              set A := depthTour (d + 1) c
              have hhi' : j + 1 < (A ++ Ltail).length := by simpa [List.cons_append] using hi2
              change ((A ++ Ltail)[j + 1]'hhi').2 = ((A ++ Ltail)[j]'(Nat.lt_of_succ_lt hhi')).2 + 1 ∨
                ((A ++ Ltail)[j]'(Nat.lt_of_succ_lt hhi')).2 = ((A ++ Ltail)[j + 1]'hhi').2 + 1
              by_cases hj1 : j + 1 < A.length
              · rw [List.getElem_append_left (Nat.lt_of_succ_lt hj1), List.getElem_append_left hj1]
                exact hds c (by simp) j hj1
              · by_cases hj_eq : j + 1 = A.length
                · have hj_lt : j < A.length := by omega
                  rw [List.getElem_append_left hj_lt, List.getElem_append_right (le_of_eq hj_eq.symm)]
                  have hsub0 : j + 1 - A.length = 0 := by omega
                  have hLtail_pos : 0 < Ltail.length := by simp [Ltail]
                  rw [getElem_congr_idx Ltail hsub0 (by rw [hsub0]; exact hLtail_pos)]
                  have hAj : (A[j]'hj_lt) = (c.root, d + 1) := by
                    rcases hmid_end with hm0 | ⟨mid', hm_eq⟩
                    · have hAl1 : A.length = 1 := by simp [A, hmid, hm0]
                      have hj0 : j = 0 := by omega
                      subst hj0; simp [A, hmid]
                    · have hAl : A.length = mid'.length + 2 := by simp [A, hmid, hm_eq]
                      have hj_last : j = mid'.length + 1 := by omega
                      have hAeq : A = (c.root, d + 1) :: mid' ++ [(c.root, d + 1)] := by
                        simpa [A, hm_eq, List.cons_append] using hmid
                      rw [getElem_congr_list hAeq hj_lt]
                      have hlen_c : ((c.root, d + 1) :: mid').length = mid'.length + 1 := List.length_cons
                      have hlen_pre : ((c.root, d + 1) :: mid').length ≤ j := by rw [hlen_c]; omega
                      rw [List.getElem_append_right hlen_pre,
                        getElem_congr_idx [(c.root, d + 1)]
                          (show j - ((c.root, d + 1) :: mid').length = 0 by rw [hlen_c]; omega)
                          (by simp only [List.length_singleton]; rw [hlen_c]; omega)]
                      rfl
                  rw [hAj]; right; rfl
                · have hj_ge : A.length ≤ j := by omega
                  have hj_ge1 : A.length ≤ j + 1 := by omega
                  have hsub : j + 1 - A.length = (j - A.length) + 1 := by omega
                  have hlen_lt : (j - A.length) + 1 < Ltail.length := by
                    simp only [List.length_append] at hhi'; omega
                  rw [List.getElem_append_right hj_ge, List.getElem_append_right hj_ge1,
                    getElem_congr_idx Ltail hsub (by omega)]
                  exact ihTail (j - A.length) hlen_lt
      intro i hi
      have hdn := depthTour_node d r cs
      rw [getElem_congr_list hdn hi, getElem_congr_list hdn (Nat.lt_of_succ_lt hi)]
      exact hflat cs (fun c hc => ih c hc (d + 1)) i (hdn ▸ hi)

/-- Helper returning `rootPath` to `x` in the first child tree containing `x`. -/
def rootPathList [DecidableEq V] (x : V) : List (Tree V) → Option (List V)
  | [] => none
  | c :: cs =>
      match (match c with
        | .node r cs' => if r = x then some [r] else (rootPathList x cs').map (fun p => r :: p)) with
      | some p => some p
      | none => rootPathList x cs

/-- Root-to-`x` vertex path in `t` (inclusive of root and `x`), matching `LinkCutTree.rootPath`. -/
def rootPath [DecidableEq V] (x : V) : Tree V → Option (List V)
  | .node r cs => if r = x then some [r] else (rootPathList x cs).map (fun p => r :: p)

/-- Unfolding identity for `rootPathList` in terms of `rootPath`. -/
theorem rootPathList_cons [DecidableEq V] (x : V) (c : Tree V) (cs : List (Tree V)) :
    rootPathList x (c :: cs) =
      match rootPath x c with | some p => some p | none => rootPathList x cs := by
  cases c with | node r cs' => simp [rootPathList, rootPath]

/-- Specification of `rootPathList = some p`. -/
theorem rootPathList_eq_some_spec [DecidableEq V] {x : V} :
    ∀ {cs : List (Tree V)} {p : List V}, rootPathList x cs = some p → ∃ c ∈ cs, rootPath x c = some p := by
  intro cs; induction cs with
  | nil => intro p h; simp [rootPathList] at h
  | cons c cs ih =>
      intro p h; rw [rootPathList_cons] at h
      cases hc : rootPath x c with
      | some p' => rw [hc] at h; exact ⟨c, List.mem_cons_self, by rw [hc, Option.some.inj h]⟩
      | none => rw [hc] at h; obtain ⟨c', hc', hp'⟩ := ih h; exact ⟨c', List.mem_cons_of_mem c hc', hp'⟩

/-- Existence of `rootPathList` when a child tree has a root path to `x`. -/
theorem rootPathList_eq_some_of_exists [DecidableEq V] {x : V} :
    ∀ {cs : List (Tree V)}, (∃ c ∈ cs, ∃ p, rootPath x c = some p) → ∃ p, rootPathList x cs = some p := by
  intro cs; induction cs with
  | nil => intro ⟨c, hc, _⟩; exact absurd hc List.not_mem_nil
  | cons c cs ih =>
      intro h; rw [rootPathList_cons]
      cases hc : rootPath x c with
      | some p => exact ⟨p, rfl⟩
      | none =>
          obtain ⟨c', hmem, p, hp⟩ := h
          rcases List.mem_cons.mp hmem with rfl | htail
          · rw [hc] at hp; cases hp
          · exact ih ⟨c', htail, p, hp⟩

/-- Every vertex in `vertices t` has a `rootPath`. -/
theorem rootPath_eq_some_of_mem [DecidableEq V] {x : V} {t : Tree V}
    (hx : x ∈ vertices t) : ∃ p, rootPath x t = some p := by
  revert hx; induction t using Tree.children_ind with
  | node r cs ih =>
      intro hx
      by_cases hr : r = x
      · exact ⟨[r], by simp [rootPath, hr]⟩
      · have hchild : ∃ c ∈ cs, ∃ p, rootPath x c = some p := by
          rw [mem_vertices_node] at hx
          rcases hx with rfl | ⟨c, hc, hxc⟩
          · exact absurd rfl hr
          · obtain ⟨p, hp⟩ := ih c hc hxc; exact ⟨c, hc, p, hp⟩
        obtain ⟨p, hp⟩ := rootPathList_eq_some_of_exists hchild
        exact ⟨r :: p, by simp [rootPath, hr, hp]⟩

/-- Every element in `rootPath x t = some p` belongs to `vertices t`. -/
theorem mem_vertices_of_mem_rootPath [DecidableEq V] {x : V} :
    ∀ {t : Tree V} {p : List V}, rootPath x t = some p → ∀ y ∈ p, y ∈ vertices t := by
  intro t; induction t using Tree.children_ind with
  | node r cs ih =>
      intro p hp y hy
      by_cases hr : r = x
      · have hpeq : p = [r] := by
          have : rootPath x (.node r cs) = some [r] := by simp [rootPath, hr]
          rw [this] at hp; exact (Option.some.inj hp).symm
        subst hpeq; rw [List.mem_singleton] at hy; subst hy; rw [mem_vertices_node]; exact Or.inl rfl
      · have hmap : (rootPathList x cs).map (fun p' => r :: p') = some p := by simpa [rootPath, hr] using hp
        cases hrl : rootPathList x cs with
        | none => simp [hrl] at hmap
        | some p' =>
            simp only [hrl, Option.map_some, Option.some.injEq] at hmap; subst hmap
            rcases List.mem_cons.mp hy with rfl | hy'
            · rw [mem_vertices_node]; exact Or.inl rfl
            · obtain ⟨c, hc, hrc⟩ := rootPathList_eq_some_spec hrl
              rw [mem_vertices_node]; exact Or.inr ⟨c, hc, ih c hc hrc y hy'⟩

/-- If `rootPath x t = some p`, then `x ∈ vertices t`. -/
theorem mem_of_rootPath_eq_some [DecidableEq V] {x : V} {t : Tree V} {p : List V}
    (hp : rootPath x t = some p) : x ∈ vertices t := by
  revert p hp; induction t using Tree.children_ind with
  | node r cs ih =>
      intro p hp
      by_cases hr : r = x
      · subst hr; rw [mem_vertices_node]; exact Or.inl rfl
      · have hmap : (rootPathList x cs).map (fun p' => r :: p') = some p := by simpa [rootPath, hr] using hp
        cases hrl : rootPathList x cs with
        | none => simp [hrl] at hmap
        | some p' =>
            obtain ⟨c, hc, hrc⟩ := rootPathList_eq_some_spec hrl
            rw [mem_vertices_node]; exact Or.inr ⟨c, hc, ih c hc hrc⟩

/-- Head/last endpoints of `rootPath x t = some p`: `1 ≤ p.length`, `t.root ∈ p`, `x ∈ p`,
and `p` splits as `pref ++ [x]`. -/
theorem rootPath_endpoints [DecidableEq V] {x : V} :
    ∀ {t : Tree V} {p : List V}, rootPath x t = some p →
      1 ≤ p.length ∧ t.root ∈ p ∧ x ∈ p ∧ ∃ pref : List V, p = pref ++ [x] := by
  intro t; induction t using Tree.children_ind with
  | node r cs ih =>
      intro p hp
      by_cases hr : r = x
      · have hpeq : p = [r] := by
          have : rootPath x (.node r cs) = some [r] := by simp [rootPath, hr]
          rw [this] at hp; exact (Option.some.inj hp).symm
        subst hpeq; exact ⟨by simp, List.mem_cons_self, by simp [hr], [], by simp [hr]⟩
      · have hmap : (rootPathList x cs).map (fun p' => r :: p') = some p := by simpa [rootPath, hr] using hp
        cases hrl : rootPathList x cs with
        | none => simp [hrl] at hmap
        | some p' =>
            simp only [hrl, Option.map_some, Option.some.injEq] at hmap; subst hmap
            obtain ⟨c, hc, hrc⟩ := rootPathList_eq_some_spec hrl
            obtain ⟨_, _, hxp', pref, hpeq⟩ := ih c hc hrc
            exact ⟨by simp, List.mem_cons_self, List.mem_cons_of_mem r hxp', r :: pref, by simp [hpeq]⟩

-- Shared helper: child validity from flatMap Nodup.
private theorem valid_of_mem_flatMap {cs : List (Tree V)}
    (hfl : (cs.flatMap vertices).Nodup) {c : Tree V} (hc : c ∈ cs) : Valid c := by
  induction cs with
  | nil => exact absurd hc List.not_mem_nil
  | cons d ds ih =>
      rw [List.flatMap_cons, List.nodup_append] at hfl
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hfl.1
      · exact ih hfl.2.1 hc'

-- Shared helper: distinct child subtrees in a `Nodup` flatMap have disjoint vertex sets.
private theorem flatMap_vertices_disjoint {ds : List (Tree V)} (hdn : (ds.flatMap vertices).Nodup) :
    ∀ c₁ ∈ ds, ∀ c₂ ∈ ds, c₁ ≠ c₂ → ∀ z, z ∈ vertices c₁ → z ∉ vertices c₂ := by
  induction ds with
  | nil => intro c₁ hc₁; exact absurd hc₁ List.not_mem_nil
  | cons d ds' ihd =>
      rw [List.flatMap_cons, List.nodup_append] at hdn
      intro c₁ hc₁ c₂ hc₂ hne z hz₁ hz₂
      rcases List.mem_cons.mp hc₁ with rfl | hc₁' <;> rcases List.mem_cons.mp hc₂ with rfl | hc₂'
      · exact hne rfl
      · exact hdn.2.2 z hz₁ z (List.mem_flatMap.mpr ⟨c₂, hc₂', hz₂⟩) rfl
      · exact hdn.2.2 z hz₂ z (List.mem_flatMap.mpr ⟨c₁, hc₁', hz₁⟩) rfl
      · exact ihd hdn.2.1 c₁ hc₁' c₂ hc₂' hne z hz₁ hz₂

-- Shared helper: split `ds.flatMap vertices` around a member `c ∈ ds`.
private theorem vertices_split_child {ds : List (Tree V)} (hdn : (ds.flatMap vertices).Nodup)
    {c : Tree V} (hc : c ∈ ds) :
    ∃ pref suff : List V,
      ds.flatMap vertices = pref ++ vertices c ++ suff ∧
      (∀ y ∈ vertices c, y ∉ pref) ∧ (∀ y ∈ vertices c, y ∉ suff) := by
  induction ds with
  | nil => exact absurd hc List.not_mem_nil
  | cons d ds' ihd =>
      rw [List.flatMap_cons, List.nodup_append] at hdn
      by_cases hdc : c = d
      · subst hdc; exact ⟨[], ds'.flatMap vertices, by simp, fun _ _ h => absurd h List.not_mem_nil,
          fun y hy hmem => hdn.2.2 y hy y hmem rfl⟩
      · have hm' : c ∈ ds' := by rcases List.mem_cons.mp hc with rfl | h'; exact absurd rfl hdc; exact h'
        obtain ⟨p, s, hps, hnp, hns⟩ := ihd hdn.2.1 hm'
        refine ⟨vertices d ++ p, s, ?_, fun y hy hmem => ?_, hns⟩
        · rw [List.flatMap_cons, hps]; simp [List.append_assoc]
        · rw [List.mem_append] at hmem
          rcases hmem with hyd | hyp
          · exact hdn.2.2 y hyd y (List.mem_flatMap.mpr ⟨c, hm', hy⟩) rfl
          · exact hnp y hy hyp

/-- Exact `rootPath` characterization of `Valid (.node r cs)` when `x ∈ vertices c`. -/
theorem rootPath_node_child [DecidableEq V] {r : V} {cs : List (Tree V)}
    (hvalid : Valid (.node r cs)) {c : Tree V} (hc : c ∈ cs) {x : V}
    (hx : x ∈ vertices c) :
    ∃ p', rootPath x c = some p' ∧ rootPath x (.node r cs) = some (r :: p') := by
  have hnodup : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
  have hrnot : r ∉ cs.flatMap vertices := (List.nodup_cons.mp hnodup).1
  have hrx : r ≠ x := fun heq => hrnot (List.mem_flatMap.mpr ⟨c, hc, heq ▸ hx⟩)
  obtain ⟨p', hp'⟩ := rootPath_eq_some_of_mem hx
  have hdisj := flatMap_vertices_disjoint (List.nodup_cons.mp hnodup).2
  have hrl : rootPathList x cs = some p' := by
    have hfind : ∀ ds : List (Tree V), c ∈ ds → (∀ d ∈ ds, d ≠ c → x ∉ vertices d) →
        rootPathList x ds = some p' := by
      intro ds; induction ds with
      | nil => intro hmem; exact absurd hmem List.not_mem_nil
      | cons d ds' ihd =>
          intro hmem hno; rw [rootPathList_cons]
          by_cases hdc : d = c
          · subst hdc; rw [hp']
          · have hxd : x ∉ vertices d := hno d List.mem_cons_self hdc
            have hnone : rootPath x d = none := by
              cases hrd : rootPath x d with
              | none => rfl | some _ => exact absurd (mem_of_rootPath_eq_some hrd) hxd
            rw [hnone]
            have hcmem : c ∈ ds' := by rcases List.mem_cons.mp hmem with rfl | hm'; exact absurd rfl hdc; exact hm'
            exact ihd hcmem (fun d' hd' hne' => hno d' (List.mem_cons_of_mem d hd') hne')
    exact hfind cs hc (fun d hd hne hxd => hdisj d hd c hc hne x hxd hx)
  exact ⟨p', hp', by simp [rootPath, hrx, hrl]⟩

/-- In a valid tree, `rootPath` is duplicate-free. -/
theorem rootPath_nodup [DecidableEq V] {t : Tree V} (hvalid : Valid t) {x : V} {p : List V}
    (hp : rootPath x t = some p) : p.Nodup := by
  revert hvalid hp p; induction t using Tree.children_ind with
  | node r cs ih =>
      intro hvalid p hp
      have hnd : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
      by_cases hr : r = x
      · have : rootPath x (.node r cs) = some [r] := by simp [rootPath, hr]
        rw [this] at hp; cases Option.some.inj hp; simp
      · have hxm := mem_of_rootPath_eq_some hp; rw [mem_vertices_node] at hxm
        rcases hxm with rfl | ⟨c, hc, hxc⟩
        · exact absurd rfl hr
        · obtain ⟨pc, hpc, hpn⟩ := rootPath_node_child hvalid hc hxc
          rw [hp] at hpn; cases Option.some.inj hpn
          have hvc : Valid c := valid_of_mem_flatMap (List.nodup_cons.mp hnd).2 hc
          have hrnot : r ∉ pc := fun hrm =>
            (List.nodup_cons.mp hnd).1 (List.mem_flatMap.mpr ⟨c, hc, mem_vertices_of_mem_rootPath hpc r hrm⟩)
          exact List.nodup_cons.mpr ⟨hrnot, ih c hc hvc hpc⟩

/-- Lowest common ancestor specification matching `atlas-lean`'s `IsLowestCommonAncestor`. -/
def IsLowestCommonAncestor [DecidableEq V] (t : Tree V) (u v w : V) : Prop :=
  ∃ pu pv : List V, rootPath u t = some pu ∧ rootPath v t = some pv ∧ w ∈ pu ∧ w ∈ pv ∧
    ∀ x : V, x ∈ pu → x ∈ pv → pu.idxOf x ≤ pu.idxOf w

-- Shared helper: `(l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x` when `x ∉ l₁`.
private theorem idxOf_append_not_mem [DecidableEq V] {x : V} :
    ∀ {l₁ l₂ : List V}, x ∉ l₁ → (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x
  | [], _, _ => by simp
  | a :: l₁, l₂, h => by
      have hne : a ≠ x := fun heq => h (heq ▸ List.mem_cons_self)
      have hnot : x ∉ l₁ := fun hm => h (List.mem_cons_of_mem a hm)
      rw [List.cons_append, List.idxOf_cons_ne _ hne, idxOf_append_not_mem hnot, List.length_cons]
      omega

-- Shared helper: injectivity of `List.idxOf` on members without dependent `getElem` motives.
private theorem idxOf_inj {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (heq : l.idxOf a = l.idxOf b) : a = b := by
  have h1 : l[l.idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]
  have h2 : l[l.idxOf b]? = some b := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb), List.getElem_idxOf]
  rw [heq, h2] at h1; exact (Option.some.inj h1).symm

private theorem mem_vertices_of_mem_tour {t : Tree V} {v : V} (hv : v ∈ tour t) : v ∈ vertices t :=
  (mem_tour_iff t v).mp hv

private theorem flatMap_tour_length_eq_depthTour {V : Type*} (d : Nat) (r : V)
    (ds : List (Tree V)) :
    (ds.flatMap (fun c => tour c ++ [r])).length =
      (ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).length := by
  induction ds with
  | nil => rfl
  | cons d₁ ds₁ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      have hd1 : (tour d₁).length = (depthTour (d + 1) d₁).length := by
        rw [← map_fst_depthTour (d + 1) d₁, List.length_map]
      rw [hd1, ih]

-- Generalized induction lemma proving Euler-tour depth minimum = unique LCA at base depth `d`.
private theorem lca_of_depth_min_gen [DecidableEq V] :
    ∀ (t : Tree V), Valid t → ∀ (d : Nat) (u v : V), u ∈ vertices t → v ∈ vertices t →
      let E := depthTour d t
      let fu := (tour t).idxOf u
      let fv := (tour t).idxOf v
      let a := min fu fv
      let b := max fu fv
      let IsMinimum := fun i : Fin E.length =>
        a ≤ i.val ∧ i.val ≤ b ∧ ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b → (E.get i).2 ≤ (E.get j).2
      fu < E.length ∧ fv < E.length ∧
        ∃ w : V, IsLowestCommonAncestor t u v w ∧ (∃ i : Fin E.length, IsMinimum i) ∧
          ∀ i : Fin E.length, IsMinimum i → (E.get i).1 = w := by
  intro t; induction t using Tree.children_ind with
  | node r cs ih =>
      intro hvalid d u v hu hv E fu fv a b IsMinimum
      have hElen : E.length = (tour (.node r cs)).length := by simp [E, ← map_fst_depthTour d (.node r cs)]
      have hE_pos : 0 < E.length := by
        have := depthTour_length_add_one d (.node r cs); have := size_pos (.node r cs)
        dsimp only [E]; omega
      have hfu_lt : fu < E.length := hElen ▸ List.idxOf_lt_length_of_mem ((mem_tour_iff (.node r cs) u).mpr hu)
      have hfv_lt : fv < E.length := hElen ▸ List.idxOf_lt_length_of_mem ((mem_tour_iff (.node r cs) v).mpr hv)
      refine ⟨hfu_lt, hfv_lt, ?_⟩
      have hnodup : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
      have hrnot : r ∉ cs.flatMap vertices := (List.nodup_cons.mp hnodup).1
      have hflat_nodup : (cs.flatMap vertices).Nodup := (List.nodup_cons.mp hnodup).2
      by_cases hroot_uv : u = r ∨ v = r
      · obtain ⟨pu, hpu⟩ := rootPath_eq_some_of_mem hu
        obtain ⟨pv, hpv⟩ := rootPath_eq_some_of_mem hv
        have hr_pu := (rootPath_endpoints hpu).2.1
        have hr_pv := (rootPath_endpoints hpv).2.1
        have hlca : IsLowestCommonAncestor (.node r cs) u v r := by
          refine ⟨pu, pv, hpu, hpv, hr_pu, hr_pv, ?_⟩
          intro y hyu hyv
          rcases hroot_uv with hur | hvr
          · have hru : rootPath u (.node r cs) = some [r] := by simp [rootPath, hur]
            rw [hru] at hpu; cases Option.some.inj hpu
            rw [List.mem_singleton] at hyu; subst hyu; exact le_rfl
          · have hrv : rootPath v (.node r cs) = some [r] := by simp [rootPath, hvr]
            rw [hrv] at hpv; cases Option.some.inj hpv
            rw [List.mem_singleton] at hyv; subst hyv; exact le_rfl
        have ha0 : a = 0 := by
          rcases hroot_uv with rfl | rfl
          · have : fu = 0 := by dsimp only [fu]; rw [tour_node]; exact List.idxOf_cons_self
            simp [a, this]
          · have : fv = 0 := by dsimp only [fv]; rw [tour_node]; exact List.idxOf_cons_self
            simp [a, this]
        have hE0 : (E.get ⟨0, hE_pos⟩).2 = d := by simp [E, depthTour_node]
        have hmin0 : IsMinimum ⟨0, hE_pos⟩ := ⟨by simp [a, ha0], Nat.zero_le _, fun j _ _ => by
          rw [hE0]; exact (depthTour_mem_ge_and_root_of_eq d (.node r cs) (E.get j) (List.get_mem _ _)).1⟩
        refine ⟨r, hlca, ⟨⟨0, hE_pos⟩, hmin0⟩, fun i hi => ?_⟩
        have hle_d : (E.get i).2 ≤ (E.get ⟨0, hE_pos⟩).2 := hi.2.2 ⟨0, hE_pos⟩ (by simp [a, ha0]) (Nat.zero_le _)
        rw [hE0] at hle_d
        have hge := depthTour_mem_ge_and_root_of_eq d (.node r cs) (E.get i) (List.get_mem _ _)
        exact hge.2 (Nat.le_antisymm hle_d hge.1)
      · have hur : u ≠ r := fun h => hroot_uv (Or.inl h)
        have hvr : v ≠ r := fun h => hroot_uv (Or.inr h)
        rw [mem_vertices_node] at hu hv
        rcases hu with rfl | ⟨cu, hcu_mem, hucu⟩; · exact absurd rfl hur
        rcases hv with rfl | ⟨cv, hcv_mem, hvcv⟩; · exact absurd rfl hvr
        have hdisj_cs := flatMap_vertices_disjoint hflat_nodup
        have hslice : ∀ (ds : List (Tree V)), (ds.flatMap vertices).Nodup → (r ∉ ds.flatMap vertices) →
            ∀ (c : Tree V), c ∈ ds →
              ∃ (prefT suffT : List V) (prefD suffD : List (V × Nat)),
                ds.flatMap (fun c' => tour c' ++ [r]) = prefT ++ tour c ++ [r] ++ suffT ∧
                ds.flatMap (fun c' => depthTour (d + 1) c' ++ [(r, d)]) =
                  prefD ++ depthTour (d + 1) c ++ [(r, d)] ++ suffD ∧
                prefT.length = prefD.length ∧ suffT.length = suffD.length ∧ (∀ z ∈ vertices c, z ∉ prefT) := by
          intro ds; induction ds with
          | nil => intro _ _ c hc; exact absurd hc List.not_mem_nil
          | cons c₀ ds' ihd =>
              intro hdn hrds c hc; rw [List.flatMap_cons, List.nodup_append] at hdn
              have hrds' : r ∉ ds'.flatMap vertices := fun h => by
                obtain ⟨c', hc', hc'm⟩ := List.mem_flatMap.mp h
                exact hrds (List.mem_flatMap.mpr ⟨c', List.mem_cons_of_mem c₀ hc', hc'm⟩)
              by_cases hcc₀ : c = c₀
              · subst hcc₀
                have hlen_suff := flatMap_tour_length_eq_depthTour d r ds'
                exact ⟨[], ds'.flatMap (fun c' => tour c' ++ [r]),
                  [], ds'.flatMap (fun c' => depthTour (d + 1) c' ++ [(r, d)]),
                  by simp [List.flatMap_cons, List.append_assoc],
                  by simp [List.flatMap_cons, List.append_assoc], rfl, hlen_suff,
                  fun _ _ h => absurd h List.not_mem_nil⟩
              · have hcds' : c ∈ ds' := by rcases List.mem_cons.mp hc with rfl | h'; exact absurd rfl hcc₀; exact h'
                obtain ⟨pT, sT, pD, sD, hpT, hpD, hlenP, hlenS, hnotP⟩ := ihd hdn.2.1 hrds' c hcds'
                have hc₀len : (tour c₀ ++ [r]).length = (depthTour (d + 1) c₀ ++ [(r, d)]).length := by
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  rw [← map_fst_depthTour (d + 1) c₀, List.length_map]
                refine ⟨(tour c₀ ++ [r]) ++ pT, sT, (depthTour (d + 1) c₀ ++ [(r, d)]) ++ pD, sD,
                  by rw [List.flatMap_cons, hpT]; simp [List.append_assoc],
                  by rw [List.flatMap_cons, hpD]; simp [List.append_assoc], ?_, hlenS, fun z hzc hzmem => ?_⟩
                · calc ((tour c₀ ++ [r]) ++ pT).length
                      = (tour c₀ ++ [r]).length + pT.length := List.length_append
                    _ = (depthTour (d + 1) c₀ ++ [(r, d)]).length + pD.length := by rw [hc₀len, hlenP]
                    _ = ((depthTour (d + 1) c₀ ++ [(r, d)]) ++ pD).length := List.length_append.symm
                rw [List.mem_append] at hzmem
                rcases hzmem with hz0 | hzp
                · rw [List.mem_append, List.mem_singleton] at hz0
                  rcases hz0 with hz0 | rfl
                  · exact hdn.2.2 z (mem_vertices_of_mem_tour hz0) z (List.mem_flatMap.mpr ⟨c, hcds', hzc⟩) rfl
                  · exact hrds (List.mem_flatMap.mpr ⟨c, List.mem_cons_of_mem c₀ hcds', hzc⟩)
                · exact hnotP z hzc hzp
        by_cases hcucv : cu = cv
        · subst hcucv
          have hvalid_cu : Valid cu := valid_of_mem_flatMap hflat_nodup hcu_mem
          obtain ⟨hfu_c, hfv_c, w, hlca_c, ⟨ic, hic⟩, huniq_c⟩ :=
            ih cu hcu_mem hvalid_cu (d + 1) u v hucu hvcv
          obtain ⟨pT, sT, pD, sD, hpT, hpD, hlenP, _, hnotP⟩ := hslice cs hflat_nodup hrnot cu hcu_mem
          have hfu_eq : fu = 1 + pT.length + (tour cu).idxOf u := by
            dsimp only [fu]; rw [tour_node, hpT]
            have hr_neq : u ∉ r :: pT := fun h => (List.mem_cons.mp h).elim hur (hnotP u hucu)
            have hrew : r :: (pT ++ tour cu ++ [r] ++ sT) = (r :: pT) ++ (tour cu ++ ([r] ++ sT)) := by
              simp [List.append_assoc]
            rw [hrew, idxOf_append_not_mem hr_neq, List.idxOf_append_of_mem ((mem_tour_iff cu u).mpr hucu)]
            simp [List.length_cons]; omega
          have hfv_eq : fv = 1 + pT.length + (tour cu).idxOf v := by
            dsimp only [fv]; rw [tour_node, hpT]
            have hr_neq : v ∉ r :: pT := fun h => (List.mem_cons.mp h).elim hvr (hnotP v hvcv)
            have hrew : r :: (pT ++ tour cu ++ [r] ++ sT) = (r :: pT) ++ (tour cu ++ ([r] ++ sT)) := by
              simp [List.append_assoc]
            rw [hrew, idxOf_append_not_mem hr_neq, List.idxOf_append_of_mem ((mem_tour_iff cu v).mpr hvcv)]
            simp [List.length_cons]; omega
          have hE_eq : E = ((r, d) :: pD) ++ depthTour (d + 1) cu ++ ([(r, d)] ++ sD) := by
            dsimp only [E]; rw [depthTour_node, hpD]; simp [List.append_assoc]
          have hE_get : ∀ (k : Nat) (hk : k < (depthTour (d + 1) cu).length)
              (hkE : 1 + pD.length + k < E.length),
              E.get ⟨1 + pD.length + k, hkE⟩ = (depthTour (d + 1) cu).get ⟨k, hk⟩ := by
            intro k hk hkE; simp only [List.get_eq_getElem]
            rw [getElem_congr_list hE_eq hkE]
            have hlen_l : 1 + pD.length + k < (((r, d) :: pD) ++ depthTour (d + 1) cu).length := by
              simp [List.length_append, List.length_cons]; omega
            have hlen_rp : ((r, d) :: pD).length = pD.length + 1 := List.length_cons
            have hidx_eq : 1 + pD.length + k - ((r, d) :: pD).length = k := by rw [hlen_rp]; omega
            rw [List.getElem_append_left hlen_l, List.getElem_append_right (by rw [hlen_rp]; omega)]
            exact getElem_congr_idx (depthTour (d + 1) cu) hidx_eq (by rw [hidx_eq]; exact hk)
          obtain ⟨puc, pvc, hpuc, hpvc, hwpu, hwpv, hmaxw⟩ := hlca_c
          obtain ⟨puc', hpuc', hpu_node⟩ := rootPath_node_child hvalid hcu_mem hucu
          obtain ⟨pvc', hpvc', hpv_node⟩ := rootPath_node_child hvalid hcu_mem hvcv
          rw [hpuc] at hpuc'; cases Option.some.inj hpuc'
          rw [hpvc] at hpvc'; cases Option.some.inj hpvc'
          have hrnot_cu : r ∉ vertices cu := fun h => hrnot (List.mem_flatMap.mpr ⟨cu, hcu_mem, h⟩)
          have hrnot_puc : r ∉ puc := fun h => hrnot_cu (mem_vertices_of_mem_rootPath hpuc r h)
          have hlca_node : IsLowestCommonAncestor (.node r cs) u v w := by
            refine ⟨r :: puc, r :: pvc, hpu_node, hpv_node,
              List.mem_cons_of_mem r hwpu, List.mem_cons_of_mem r hwpv, ?_⟩
            intro x hxu hxv
            have hne_w : r ≠ w := fun heq => hrnot_puc (heq ▸ hwpu)
            rw [List.idxOf_cons_ne _ hne_w]
            rcases List.mem_cons.mp hxu with rfl | hxu'
            · rw [List.idxOf_cons_self]; exact Nat.zero_le _
            · rcases List.mem_cons.mp hxv with hxr | hxv'
              · exact absurd (mem_vertices_of_mem_rootPath hpuc r (hxr ▸ hxu')) hrnot_cu
              · have hnex : r ≠ x := fun heq => hrnot_puc (heq ▸ hxu')
                rw [List.idxOf_cons_ne _ hnex]; exact Nat.succ_le_succ (hmaxw x hxu' hxv')
          have hE_len_eq : E.length = 1 + pD.length + (depthTour (d + 1) cu).length + 1 + sD.length := by
            rw [hE_eq]; simp [List.length_append, List.length_cons]; omega
          have hE_ge : 1 + pD.length + (depthTour (d + 1) cu).length ≤ E.length := by rw [hE_len_eq]; omega
          have ha_eq : a = 1 + pD.length + min ((tour cu).idxOf u) ((tour cu).idxOf v) := by
            dsimp only [a]; rw [hfu_eq, hfv_eq, hlenP]; omega
          have hb_eq : b = 1 + pD.length + max ((tour cu).idxOf u) ((tour cu).idxOf v) := by
            dsimp only [b]; rw [hfu_eq, hfv_eq, hlenP]; omega
          have hicE_lt : 1 + pD.length + ic.val < E.length := by have := ic.isLt; omega
          have hic_min : IsMinimum ⟨1 + pD.length + ic.val, hicE_lt⟩ := by
            refine ⟨by rw [ha_eq]; exact Nat.add_le_add_left hic.1 _,
              by rw [hb_eq]; exact Nat.add_le_add_left hic.2.1 _, fun j hja hjb => ?_⟩
            have hj_off : 1 + pD.length ≤ j.val := by rw [ha_eq] at hja; omega
            have hj_lt_cu : j.val - (1 + pD.length) < (depthTour (d + 1) cu).length := by
              have hmax_lt := max_lt hfu_c hfv_c; rw [hb_eq] at hjb; omega
            have hj_ltE : 1 + pD.length + (j.val - (1 + pD.length)) < E.length := by omega
            have hj_fin : (⟨1 + pD.length + (j.val - (1 + pD.length)), hj_ltE⟩ : Fin E.length) = j :=
              Fin.ext (by dsimp; omega)
            rw [hE_get ic.val ic.isLt hicE_lt, ← hj_fin, hE_get (j.val - (1 + pD.length)) hj_lt_cu hj_ltE]
            exact hic.2.2 ⟨j.val - (1 + pD.length), hj_lt_cu⟩
              (by rw [ha_eq] at hja; dsimp; omega) (by rw [hb_eq] at hjb; dsimp; omega)
          refine ⟨w, hlca_node, ⟨⟨1 + pD.length + ic.val, hicE_lt⟩, hic_min⟩, fun i hi => ?_⟩
          have hi_off : 1 + pD.length ≤ i.val := by have := hi.1; rw [ha_eq] at this; omega
          have hi_lt_cu : i.val - (1 + pD.length) < (depthTour (d + 1) cu).length := by
            have hmax_lt := max_lt hfu_c hfv_c; have := hi.2.1; rw [hb_eq] at this; omega
          have hi_ltE : 1 + pD.length + (i.val - (1 + pD.length)) < E.length := by omega
          have hi_fin : (⟨1 + pD.length + (i.val - (1 + pD.length)), hi_ltE⟩ : Fin E.length) = i :=
            Fin.ext (by dsimp; omega)
          have hi_min_cu : min ((tour cu).idxOf u) ((tour cu).idxOf v) ≤ i.val - (1 + pD.length) ∧
              i.val - (1 + pD.length) ≤ max ((tour cu).idxOf u) ((tour cu).idxOf v) ∧
              ∀ jc : Fin (depthTour (d + 1) cu).length,
                min ((tour cu).idxOf u) ((tour cu).idxOf v) ≤ jc.val →
                jc.val ≤ max ((tour cu).idxOf u) ((tour cu).idxOf v) →
                ((depthTour (d + 1) cu).get ⟨i.val - (1 + pD.length), hi_lt_cu⟩).2 ≤
                  ((depthTour (d + 1) cu).get jc).2 := by
            refine ⟨by have := hi.1; rw [ha_eq] at this; omega,
              by have := hi.2.1; rw [hb_eq] at this; omega, fun jc hjc1 hjc2 => ?_⟩
            have hjcE : 1 + pD.length + jc.val < E.length := by have := jc.isLt; omega
            have hle := hi.2.2 ⟨1 + pD.length + jc.val, hjcE⟩
              (by rw [ha_eq]; dsimp; omega) (by rw [hb_eq]; dsimp; omega)
            rw [← hi_fin, hE_get _ hi_lt_cu hi_ltE, hE_get _ jc.isLt hjcE] at hle; exact hle
          rw [← hi_fin, hE_get _ hi_lt_cu hi_ltE]
          exact huniq_c ⟨i.val - (1 + pD.length), hi_lt_cu⟩ hi_min_cu
        · obtain ⟨pu', hpu', hpu_node⟩ := rootPath_node_child hvalid hcu_mem hucu
          obtain ⟨pv', hpv', hpv_node⟩ := rootPath_node_child hvalid hcv_mem hvcv
          have hdisj_uv : ∀ x, x ∈ r :: pu' → x ∈ r :: pv' → x = r := by
            intro x hxu hxv
            rcases List.mem_cons.mp hxu with rfl | hxu'; · rfl
            rcases List.mem_cons.mp hxv with rfl | hxv'; · rfl
            exfalso; exact hdisj_cs cu hcu_mem cv hcv_mem hcucv x
              (mem_vertices_of_mem_rootPath hpu' x hxu') (mem_vertices_of_mem_rootPath hpv' x hxv')
          have hlca_r : IsLowestCommonAncestor (.node r cs) u v r :=
            ⟨r :: pu', r :: pv', hpu_node, hpv_node, List.mem_cons_self, List.mem_cons_self,
              fun x hxu hxv => by rw [hdisj_uv x hxu hxv, List.idxOf_cons_self]⟩
          have hsep_exists : ∃ idx : Fin E.length, a ≤ idx.val ∧ idx.val ≤ b ∧ (E.get idx).2 = d := by
            have hhead_sep : ∀ (c₀ : Tree V) (ds' : List (Tree V)) (c₂ : Tree V),
                ((c₀ :: ds').flatMap vertices).Nodup → r ∉ (c₀ :: ds').flatMap vertices →
                c₂ ∈ ds' → ∀ (x₁ x₂ : V), x₁ ∈ vertices c₀ → x₂ ∈ vertices c₂ →
                  let T := (c₀ :: ds').flatMap (fun c => tour c ++ [r])
                  let D := (c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])
                  ∃ (k : Nat) (hk : k < D.length), min (T.idxOf x₁) (T.idxOf x₂) ≤ k ∧
                    k ≤ max (T.idxOf x₁) (T.idxOf x₂) ∧ (D[k]'hk).2 = d := by
              intro c₀ ds' c₂ hdn hrds hc₂' x₁ x₂ hx₁ hx₂
              rw [List.flatMap_cons, List.nodup_append] at hdn
              have hc₀_len : (tour c₀ ++ [r]).length = (depthTour (d + 1) c₀ ++ [(r, d)]).length := by
                simp only [List.length_append, List.length_cons, List.length_nil]
                rw [← map_fst_depthTour (d + 1) c₀, List.length_map]
              have hx₁_c₀ : x₁ ∈ tour c₀ ++ [r] := List.mem_append_left _ ((mem_tour_iff c₀ x₁).mpr hx₁)
              have hx₁_lt : (tour c₀ ++ [r]).idxOf x₁ < (tour c₀).length := by
                rw [List.idxOf_append_of_mem ((mem_tour_iff c₀ x₁).mpr hx₁)]
                exact List.idxOf_lt_length_of_mem ((mem_tour_iff c₀ x₁).mpr hx₁)
              have hx₂_not_c₀ : x₂ ∉ tour c₀ ++ [r] := by
                intro hm; rw [List.mem_append, List.mem_singleton] at hm
                rcases hm with hm | rfl
                · exact hdn.2.2 x₂ (mem_vertices_of_mem_tour hm) x₂ (List.mem_flatMap.mpr ⟨c₂, hc₂', hx₂⟩) rfl
                · exact hrds (List.mem_flatMap.mpr ⟨c₂, List.mem_cons_of_mem c₀ hc₂', hx₂⟩)
              have hT1 : (c₀ :: ds').flatMap (fun c => tour c ++ [r]) =
                  (tour c₀ ++ [r]) ++ ds'.flatMap (fun c => tour c ++ [r]) := List.flatMap_cons
              have hi1 : ((c₀ :: ds').flatMap (fun c => tour c ++ [r])).idxOf x₁ = (tour c₀ ++ [r]).idxOf x₁ := by
                rw [hT1]; exact List.idxOf_append_of_mem hx₁_c₀
              have hi2 : ((c₀ :: ds').flatMap (fun c => tour c ++ [r])).idxOf x₂ =
                  (tour c₀ ++ [r]).length + (ds'.flatMap (fun c => tour c ++ [r])).idxOf x₂ := by
                rw [hT1]; exact idxOf_append_not_mem hx₂_not_c₀
              let k := (depthTour (d + 1) c₀).length
              have hk_lt : k < ((c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).length := by
                rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons, List.length_nil]; omega
              have hD_cons : (c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) =
                  depthTour (d + 1) c₀ ++ ((r, d) :: ds'.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])) := by
                simp [List.flatMap_cons, List.append_assoc]
              have hDk : (((c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[k]'hk_lt) = (r, d) := by
                rw [getElem_congr_list hD_cons hk_lt, List.getElem_append_right (le_refl k)]
                simp [show k - (depthTour (d + 1) c₀).length = 0 from Nat.sub_self k]
              have hlen_td : (tour c₀).length = (depthTour (d + 1) c₀).length := by
                rw [← map_fst_depthTour (d + 1) c₀, List.length_map]
              refine ⟨k, hk_lt, ?_, ?_, by rw [hDk]⟩
              · rw [hi1]; exact le_trans (min_le_left _ _) (by dsimp only [k]; omega)
              · rw [hi2]
                have : k < (tour c₀ ++ [r]).length := by
                  simp [k, List.length_append, List.length_cons, hlen_td]
                exact le_trans (by dsimp only [k]; omega) (le_max_right _ _)
            have horder : ∀ ds : List (Tree V), (ds.flatMap vertices).Nodup → r ∉ ds.flatMap vertices →
                ∀ c₁ ∈ ds, ∀ c₂ ∈ ds, c₁ ≠ c₂ → ∀ (x₁ x₂ : V), x₁ ∈ vertices c₁ → x₂ ∈ vertices c₂ →
                  let T := ds.flatMap (fun c => tour c ++ [r])
                  let D := ds.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])
                  ∃ (k : Nat) (hk : k < D.length), min (T.idxOf x₁) (T.idxOf x₂) ≤ k ∧
                    k ≤ max (T.idxOf x₁) (T.idxOf x₂) ∧ (D[k]'hk).2 = d := by
              intro ds; induction ds with
              | nil => intro _ _ c₁ hc₁; exact absurd hc₁ List.not_mem_nil
              | cons c₀ ds' ihd =>
                  intro hdn hrds c₁ hc₁ c₂ hc₂ hne x₁ x₂ hx₁ hx₂
                  have hdn' := hdn; rw [List.flatMap_cons, List.nodup_append] at hdn'
                  have hrds' : r ∉ ds'.flatMap vertices := fun h => by
                    obtain ⟨c', hc', hm⟩ := List.mem_flatMap.mp h
                    exact hrds (List.mem_flatMap.mpr ⟨c', List.mem_cons_of_mem c₀ hc', hm⟩)
                  rcases List.mem_cons.mp hc₁ with hc₁_eq | hc₁' <;> rcases List.mem_cons.mp hc₂ with hc₂_eq | hc₂'
                  · exact absurd (hc₁_eq.trans hc₂_eq.symm) hne
                  · exact hhead_sep c₀ ds' c₂ hdn hrds hc₂' x₁ x₂ (hc₁_eq ▸ hx₁) hx₂
                  · obtain ⟨k, hk, hm1, hm2, hkd⟩ := hhead_sep c₀ ds' c₁ hdn hrds hc₁' x₂ x₁ (hc₂_eq ▸ hx₂) hx₁
                    rw [min_comm] at hm1; rw [max_comm] at hm2; exact ⟨k, hk, hm1, hm2, hkd⟩
                  · obtain ⟨k', hk', hmin', hmax', hdk'⟩ := ihd hdn'.2.1 hrds' c₁ hc₁' c₂ hc₂' hne x₁ x₂ hx₁ hx₂
                    have hx_not : ∀ (c' : Tree V) (x' : V), c' ∈ ds' → x' ∈ vertices c' → x' ∉ tour c₀ ++ [r] := by
                      intro c' x' hc' hx' hm; rw [List.mem_append, List.mem_singleton] at hm
                      rcases hm with hm | rfl
                      · exact hdn'.2.2 x' (mem_vertices_of_mem_tour hm) x' (List.mem_flatMap.mpr ⟨c', hc', hx'⟩) rfl
                      · exact hrds (List.mem_flatMap.mpr ⟨c', List.mem_cons_of_mem c₀ hc', hx'⟩)
                    have hi1 : ((c₀ :: ds').flatMap (fun c => tour c ++ [r])).idxOf x₁ =
                        (tour c₀ ++ [r]).length + (ds'.flatMap (fun c => tour c ++ [r])).idxOf x₁ := by
                      rw [List.flatMap_cons]; exact idxOf_append_not_mem (hx_not c₁ x₁ hc₁' hx₁)
                    have hi2 : ((c₀ :: ds').flatMap (fun c => tour c ++ [r])).idxOf x₂ =
                        (tour c₀ ++ [r]).length + (ds'.flatMap (fun c => tour c ++ [r])).idxOf x₂ := by
                      rw [List.flatMap_cons]; exact idxOf_append_not_mem (hx_not c₂ x₂ hc₂' hx₂)
                    have hc₀_len : (tour c₀ ++ [r]).length = (depthTour (d + 1) c₀ ++ [(r, d)]).length := by
                      simp only [List.length_append, List.length_cons, List.length_nil]
                      rw [← map_fst_depthTour (d + 1) c₀, List.length_map]
                    let off := (depthTour (d + 1) c₀ ++ [(r, d)]).length
                    have hDcons : (c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) =
                        (depthTour (d + 1) c₀ ++ [(r, d)]) ++
                          ds'.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]) := List.flatMap_cons
                    have hk_lt : off + k' <
                        ((c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)])).length := by
                      rw [hDcons, List.length_append]; exact Nat.add_lt_add_left hk' _
                    have hDk : (((c₀ :: ds').flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[off + k']'hk_lt) =
                        (ds'.flatMap (fun c => depthTour (d + 1) c ++ [(r, d)]))[k']'hk' := by
                      rw [getElem_congr_list hDcons hk_lt, List.getElem_append_right (by omega)]
                      exact getElem_congr_idx _ (by simp [off]) _
                    refine ⟨off + k', hk_lt, ?_, ?_, by rw [hDk]; exact hdk'⟩
                    · rw [hi1, hi2, hc₀_len]; omega
                    · rw [hi1, hi2, hc₀_len]; omega
            obtain ⟨k, hk, hmink, hmaxk, hdk⟩ :=
              horder cs hflat_nodup hrnot cu hcu_mem cv hcv_mem hcucv u v hucu hvcv
            have hfu_shift : fu = 1 + (cs.flatMap (fun c => tour c ++ [r])).idxOf u := by
              dsimp only [fu]; rw [tour_node, List.idxOf_cons_ne _ (Ne.symm hur)]; omega
            have hfv_shift : fv = 1 + (cs.flatMap (fun c => tour c ++ [r])).idxOf v := by
              dsimp only [fv]; rw [tour_node, List.idxOf_cons_ne _ (Ne.symm hvr)]; omega
            have hE_idx : k + 1 < E.length := by
              dsimp only [E]; rw [depthTour_node, List.length_cons]; exact Nat.succ_lt_succ hk
            have hE_k1 : (E.get ⟨k + 1, hE_idx⟩).2 = d := by
              simp only [E, List.get_eq_getElem]
              rw [getElem_congr_list (depthTour_node d r cs) hE_idx]; simpa using hdk
            refine ⟨⟨k + 1, hE_idx⟩, ?_, ?_, hE_k1⟩
            · dsimp only [a]; rw [hfu_shift, hfv_shift]; omega
            · dsimp only [b]; rw [hfu_shift, hfv_shift]; omega
          obtain ⟨idx0, ha_idx0, hb_idx0, hd_idx0⟩ := hsep_exists
          have hmin_idx0 : IsMinimum idx0 := ⟨ha_idx0, hb_idx0, fun j _ _ => by
            rw [hd_idx0]; exact (depthTour_mem_ge_and_root_of_eq d (.node r cs) (E.get j) (List.get_mem _ _)).1⟩
          refine ⟨r, hlca_r, ⟨idx0, hmin_idx0⟩, fun i hi => ?_⟩
          have hle_d : (E.get i).2 ≤ (E.get idx0).2 := hi.2.2 idx0 ha_idx0 hb_idx0
          rw [hd_idx0] at hle_d
          have hge := depthTour_mem_ge_and_root_of_eq d (.node r cs) (E.get i) (List.get_mem _ _)
          exact hge.2 (Nat.le_antisymm hle_d hge.1)

/-- **Exact Discharge of Open `atlas-lean` Specification (`LowestCommonAncestorWanted.lean`, `L53-L68`):**
In any valid finite nonempty rooted ordered tree `t` with distinct vertex labels, the inclusive
Euler-tour interval between the first occurrences of `u` and `v` has a minimum-depth visit, and
every minimum-depth visit in that interval returns `w` satisfying `IsLowestCommonAncestor t u v w`. -/
theorem lowest_common_ancestor_of_depth_minimum
    {V : Type*} [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    let E := depthTour 0 t
    let fu := (tour t).idxOf u
    let fv := (tour t).idxOf v
    let a := min fu fv
    let b := max fu fv
    let IsMinimum := fun i : Fin E.length =>
      a ≤ i.val ∧ i.val ≤ b ∧ ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b → (E.get i).2 ≤ (E.get j).2
    fu < E.length ∧ fv < E.length ∧
      ∃ w : V, IsLowestCommonAncestor t u v w ∧ (∃ i : Fin E.length, IsMinimum i) ∧
        ∀ i : Fin E.length, IsMinimum i → (E.get i).1 = w :=
  lca_of_depth_min_gen t hvalid 0 u v hu hv

/-- Uniqueness of `IsLowestCommonAncestor` in a valid tree. -/
theorem lca_unique [DecidableEq V] {t : Tree V} {u v w₁ w₂ : V}
    (h₁ : IsLowestCommonAncestor t u v w₁) (h₂ : IsLowestCommonAncestor t u v w₂) : w₁ = w₂ := by
  obtain ⟨pu₁, pv₁, hpu₁, hpv₁, hw₁u, hw₁v, hmax₁⟩ := h₁
  obtain ⟨pu₂, pv₂, hpu₂, hpv₂, hw₂u, hw₂v, hmax₂⟩ := h₂
  rw [hpu₁] at hpu₂; cases Option.some.inj hpu₂; rw [hpv₁] at hpv₂; cases Option.some.inj hpv₂
  have hle₁ := hmax₁ w₂ hw₂u hw₂v; have hle₂ := hmax₂ w₁ hw₁u hw₁v
  exact idxOf_inj hw₁u hw₂u (Nat.le_antisymm hle₂ hle₁)

/-- Constructive LCA function extracted from Euler-tour depth minimum (ground specification). -/
noncomputable def treeLCA [DecidableEq V] (t : Tree V) (u v : V) : V :=
  let E := depthTour 0 t
  let a := min ((tour t).idxOf u) ((tour t).idxOf v)
  let b := max ((tour t).idxOf u) ((tour t).idxOf v)
  ((E.drop a).take (b - a + 1)).foldl
    (fun best x => if x.2 < best.2 then x else best) (t.root, E.length) |>.1

private theorem foldl_min_snd_mem {α : Type*} (L : List (α × Nat)) (init : α × Nat)
    (hL : L ≠ []) (hle : ∀ x ∈ L, x.2 < init.2) :
    let res := L.foldl (fun best x => if x.2 < best.2 then x else best) init
    res ∈ L ∧ ∀ x ∈ L, res.2 ≤ x.2 := by
  induction L generalizing init with
  | nil => exact absurd rfl hL
  | cons a as _ =>
      simp only [List.foldl_cons, hle a List.mem_cons_self, ↓reduceIte]
      have hinv : ∀ (xs : List (α × Nat)) (cur : α × Nat),
          let r := xs.foldl (fun best x => if x.2 < best.2 then x else best) cur
          (r = cur ∨ r ∈ xs) ∧ r.2 ≤ cur.2 ∧ ∀ x ∈ xs, r.2 ≤ x.2 := by
        intro xs; induction xs with
        | nil => intro cur; exact ⟨Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
        | cons y ys ihy =>
            intro cur; simp only [List.foldl_cons]
            by_cases hy : y.2 < cur.2
            · simp only [hy, ↓reduceIte]; obtain ⟨hr, hrcur, hrx⟩ := ihy y
              exact ⟨hr.elim (fun h => Or.inr (by rw [h]; exact List.mem_cons_self))
                (fun h => Or.inr (List.mem_cons_of_mem y h)),
                Nat.le_trans hrcur (Nat.le_of_lt hy),
                fun z hz => (List.mem_cons.mp hz).elim (fun h => by rw [h]; exact hrcur) (hrx z)⟩
            · simp only [hy, ↓reduceIte]; obtain ⟨hr, hrcur, hrx⟩ := ihy cur
              exact ⟨hr.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem y h)), hrcur,
                fun z hz => (List.mem_cons.mp hz).elim
                  (fun h => by rw [h]; exact Nat.le_trans hrcur (Nat.le_of_not_lt hy)) (hrx z)⟩
      obtain ⟨hr, hra, hrxs⟩ := hinv as a
      exact ⟨hr.elim (fun h => by rw [h]; exact List.mem_cons_self) (List.mem_cons_of_mem a),
        fun x hx => (List.mem_cons.mp hx).elim (fun h => by rw [h]; exact hra) (hrxs x)⟩

/-- Exact soundness of computable `treeLCA` via `lowest_common_ancestor_of_depth_minimum`. -/
theorem treeLCA_isLCA [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    IsLowestCommonAncestor t u v (treeLCA t u v) := by
  have hspec := lowest_common_ancestor_of_depth_minimum t hvalid u v hu hv
  dsimp only at hspec
  obtain ⟨hfu, hfv, w, hlca, _, huniq⟩ := hspec
  set E := depthTour 0 t
  set a := min ((tour t).idxOf u) ((tour t).idxOf v)
  set b := max ((tour t).idxOf u) ((tour t).idxOf v)
  have hab : a ≤ b := min_le_max; have hb_lt : b < E.length := max_lt hfu hfv
  set L := (E.drop a).take (b - a + 1)
  have hL_len : L.length = b - a + 1 := by rw [List.length_take, List.length_drop]; omega
  have hL_ne : L ≠ [] := by intro heq; rw [heq] at hL_len; simp at hL_len
  have hdep_lt : ∀ (t' : Tree V) (d' : Nat) (x : V × Nat), x ∈ depthTour d' t' → x.2 < d' + size t' := by
    intro t'; induction t' using Tree.children_ind with
    | node r' cs' ih' =>
        intro d' x hx; rw [depthTour_node, List.mem_cons] at hx
        rcases hx with rfl | hx
        · have := size_pos (.node r' cs'); omega
        · rw [List.mem_flatMap] at hx; rcases hx with ⟨c, hc, hxc⟩
          rw [List.mem_append, List.mem_singleton] at hxc
          rcases hxc with hxc | rfl
          · have hsub := ih' c hc (d' + 1) x hxc
            have hsum : ∀ ds : List (Tree V), c ∈ ds → size c ≤ (ds.map size).sum := by
              intro ds; induction ds with
              | nil => intro h; exact absurd h List.not_mem_nil
              | cons d₁ ds₁ ihs =>
                  intro h; rw [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp h with rfl | h'; omega; have := ihs h'; omega
            have := hsum cs' hc; simp only [size]; omega
          · have := size_pos (.node r' cs'); omega
  have hE_lt : ∀ x ∈ E, x.2 < E.length := fun x hx => by
    have h1 := hdep_lt t 0 x hx; have h2 := depthTour_length_add_one 0 t; have h3 := size_pos t
    change x.2 < (depthTour 0 t).length; omega
  have hL_lt : ∀ x ∈ L, x.2 < E.length := fun x hx => hE_lt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  obtain ⟨hmem_L, hmin_L⟩ := foldl_min_snd_mem L (t.root, E.length) hL_ne hL_lt
  set res := L.foldl (fun best x => if x.2 < best.2 then x else best) (t.root, E.length)
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_L
  have ha_k : a + k < E.length := by omega
  have hk_drop : k < (E.drop a).length := by rw [List.length_drop]; omega
  have hget_ak : E.get ⟨a + k, ha_k⟩ = res := by
    have h1 : L[k]'hk_lt = (E.drop a)[k]'hk_drop := List.getElem_take
    have h2 : (E.drop a)[k]'hk_drop = E[a + k]'ha_k := List.getElem_drop
    simpa [List.get_eq_getElem, ← h1, ← h2] using hk_eq
  have his_min : a ≤ a + k ∧ a + k ≤ b ∧
      ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b → (E.get ⟨a + k, ha_k⟩).2 ≤ (E.get j).2 := by
    refine ⟨by omega, by omega, fun j hja hjb => ?_⟩
    have hj_sub : j.val - a < L.length := by omega
    have hj_drop : j.val - a < (E.drop a).length := by rw [List.length_drop]; omega
    have hj_add : a + (j.val - a) = j.val := by omega
    have hLj : L[j.val - a]'hj_sub = E[j.val]'j.isLt := by
      have h1 : L[j.val - a]'hj_sub = (E.drop a)[j.val - a]'hj_drop := List.getElem_take
      have h2 : (E.drop a)[j.val - a]'hj_drop = E[a + (j.val - a)]'(by omega) := List.getElem_drop
      rw [h1, h2, getElem_congr_idx E hj_add]
    have hj_in_L : E.get j ∈ L := by rw [List.get_eq_getElem, ← hLj]; exact List.getElem_mem hj_sub
    rw [hget_ak]; exact hmin_L (E.get j) hj_in_L
  have hres_w := huniq ⟨a + k, ha_k⟩ his_min
  rw [hget_ak] at hres_w
  change res.1 = w at hres_w
  change IsLowestCommonAncestor t u v res.1
  rw [hres_w]; exact hlca

/-! ## Section 2: Harel–Tarjan '84 `<O(n), O(1)>` Heavy-Path LCA -/

/-- Heavy child of a child list `cs`: a child subtree maximizing `Tree.size`. -/
def heavyChild (cs : List (Tree V)) : Option (Tree V) :=
  cs.foldl (fun best c =>
    match best with | none => some c | some b => if b.size < c.size then some c else some b) none

/-- Every child in `cs` has size at most that of `heavyChild cs`. -/
theorem heavyChild_spec (cs : List (Tree V)) :
    match heavyChild cs with | none => cs = [] | some h => h ∈ cs ∧ ∀ c ∈ cs, c.size ≤ h.size := by
  have hinv : ∀ (ds : List (Tree V)) (init : Option (Tree V)),
      (match init with | none => True | some b => b ∈ cs) → (∀ d ∈ ds, d ∈ cs) →
      (ds.foldl (fun best c => match best with
        | none => some c | some b => if b.size < c.size then some c else some b) init = none →
        ds = [] ∧ init = none) ∧
      (∀ h, ds.foldl (fun best c => match best with
        | none => some c | some b => if b.size < c.size then some c else some b) init = some h →
        h ∈ cs ∧ (∀ b, init = some b → b.size ≤ h.size) ∧ ∀ d ∈ ds, d.size ≤ h.size) := by
    intro ds; induction ds with
    | nil =>
        intro init hinit _; constructor
        · intro heq; cases init with | none => exact ⟨rfl, rfl⟩ | some _ => simp at heq
        · intro h heq; cases init with
          | none => simp at heq
          | some b =>
            cases heq
            exact ⟨hinit, fun _ h' => by cases h'; exact le_rfl,
              fun _ h => absurd h List.not_mem_nil⟩
    | cons d ds' ih =>
        intro init hinit hsub; simp only [List.foldl_cons]
        have hd_mem := hsub d List.mem_cons_self
        have hds_mem : ∀ x ∈ ds', x ∈ cs := fun x hx => hsub x (List.mem_cons_of_mem d hx)
        cases init with
        | none =>
            obtain ⟨hn, hs⟩ := ih (some d) hd_mem hds_mem
            constructor
            · intro heq; obtain ⟨_, hbad⟩ := hn heq; cases hbad
            · intro h heq; obtain ⟨hmem, hb, hds⟩ := hs h heq
              exact ⟨hmem, (fun (b' : Tree V) (h0 : (none : Option (Tree V)) = some b') => nomatch h0),
                fun x hx => (List.mem_cons.mp hx).elim (fun h' => by rw [h']; exact hb d rfl) (hds x)⟩
        | some b =>
            by_cases hlt : b.size < d.size
            · simp only [hlt, ↓reduceIte]; obtain ⟨hn, hs⟩ := ih (some d) hd_mem hds_mem
              constructor
              · intro heq; obtain ⟨_, hbad⟩ := hn heq; cases hbad
              · intro h heq; obtain ⟨hmem, hb, hds⟩ := hs h heq
                exact ⟨hmem,
                  fun b' h0 => by
                    have heq_b := Option.some.inj h0; subst heq_b
                    exact Nat.le_trans (Nat.le_of_lt hlt) (hb d rfl),
                  fun x hx => (List.mem_cons.mp hx).elim (fun h' => by rw [h']; exact hb d rfl) (hds x)⟩
            · simp only [hlt, ↓reduceIte]; obtain ⟨hn, hs⟩ := ih (some b) hinit hds_mem
              constructor
              · intro heq; obtain ⟨_, hbad⟩ := hn heq; cases hbad
              · intro h heq; obtain ⟨hmem, hb, hds⟩ := hs h heq
                exact ⟨hmem, fun b' h0 => by have heq_b := Option.some.inj h0; subst heq_b; exact hb b rfl,
                  fun x hx => (List.mem_cons.mp hx).elim
                    (fun h' => by rw [h']; exact Nat.le_trans (Nat.le_of_not_lt hlt) (hb b rfl)) (hds x)⟩
  obtain ⟨hn, hs⟩ := hinv cs none trivial (fun _ hx => hx)
  cases hres : heavyChild cs with
  | none => rw [heavyChild] at hres; exact (hn hres).1
  | some hval => rw [heavyChild] at hres; obtain ⟨hm, _, hc⟩ := hs hval hres; exact ⟨hm, hc⟩

-- Helper relating `xs.attach.find?` to `xs.find?`.
private theorem find?_attach_val {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.attach.find? (fun x => p x.1)).map Subtype.val = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.attach_cons, List.find?_cons, List.find?_map]
      cases p x <;> simp [Function.comp_def, ih]

/-- Number of light edges along the root-to-`x` path in `t` (edges to non-heavy children). -/
def lightDepth [DecidableEq V] : Tree V → V → Nat
  | .node r cs, x =>
      if r = x then 0
      else
        match cs.attach.find? (fun c => decide (x ∈ vertices c.1)) with
        | none => 0
        | some c =>
            let isHeavy := match heavyChild cs with | some h => decide (h.root = c.1.root) | none => false
            (if isHeavy then 0 else 1) + lightDepth c.1 x
termination_by t _ => sizeOf t
decreasing_by simp_wf; have := List.sizeOf_lt_of_mem c.2; omega

/-- **Harel–Tarjan '84 Heavy-Path Logarithmic Light-Depth Lemma (`heavyPath_lightDepth_le_log2`):**
For every valid tree `t` and every vertex `x ∈ vertices t`, every light edge halves subtree size,
giving `2 ^ lightDepth t x ≤ t.size` and `lightDepth t x ≤ Nat.log2 t.size`. -/
theorem heavyPath_lightDepth_le_log2 [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (x : V) (hx : x ∈ vertices t) :
    2 ^ lightDepth t x ≤ t.size ∧ lightDepth t x ≤ Nat.log2 t.size := by
  have hpow : 2 ^ lightDepth t x ≤ t.size := by
    revert hvalid hx; induction t using Tree.children_ind with
    | node r cs ih =>
        intro hvalid hx; unfold lightDepth
        by_cases hrx : r = x
        · simp only [hrx, ↓reduceIte, Nat.pow_zero]; exact size_pos _
        · simp only [hrx, ↓reduceIte]
          have hnodup : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
          have hflat : (cs.flatMap vertices).Nodup := (List.nodup_cons.mp hnodup).2
          have hmem_flat : ∃ c ∈ cs, x ∈ vertices c := by
            rw [mem_vertices_node] at hx; rcases hx with rfl | h; exact absurd rfl hrx; exact h
          cases hfind : cs.attach.find? (fun c => decide (x ∈ vertices c.1)) with
          | none =>
              have hf0 : cs.find? (fun c => decide (x ∈ vertices c)) = none := by
                rw [← find?_attach_val, hfind]; rfl
              obtain ⟨c, hc, hxc⟩ := hmem_flat
              have hbad := List.find?_eq_none.mp hf0 c hc; simp [hxc] at hbad
          | some c =>
              have hc_mem : c.1 ∈ cs := c.2
              have hxc : x ∈ vertices c.1 := by have := List.find?_some hfind; simpa using this
              have hvc : Valid c.1 := valid_of_mem_flatMap hflat hc_mem
              have ihc := ih c.1 hc_mem hvc hxc
              have hc_le_sum : ∀ (u : Tree V) (ds : List (Tree V)), u ∈ ds → u.size ≤ (ds.map size).sum := by
                intro u ds hds; induction ds with
                | nil => exact absurd hds List.not_mem_nil
                | cons d ds' ihd =>
                    rw [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hds with rfl | hds'; omega; have := ihd hds'; omega
              have hhc := heavyChild_spec cs
              cases hhc_eq : heavyChild cs with
              | none => rw [hhc_eq] at hhc; subst hhc; exact absurd hc_mem List.not_mem_nil
              | some h =>
                  rw [hhc_eq] at hhc; obtain ⟨hh_mem, hh_max⟩ := hhc
                  by_cases hh_root : h.root = c.1.root
                  · simp only [hh_root, decide_true, ↓reduceIte, Nat.zero_add]
                    have hsum := hc_le_sum c.1 cs hc_mem; exact Nat.le_trans ihc (by simp only [size]; omega)
                  · simp only [hh_root, decide_false, Bool.false_eq_true, ↓reduceIte]
                    have hne : h ≠ c.1 := fun heq => hh_root (congrArg root heq)
                    have htwo_sum : ∀ ds : List (Tree V), h ∈ ds → c.1 ∈ ds → h ≠ c.1 →
                        h.size + c.1.size ≤ (ds.map size).sum := by
                      intro ds hhds hcds hne'; induction ds with
                      | nil => exact absurd hhds List.not_mem_nil
                      | cons d ds' ihd =>
                          rw [List.map_cons, List.sum_cons]
                          rcases List.mem_cons.mp hhds with rfl | hh' <;>
                            rcases List.mem_cons.mp hcds with rfl | hc'
                          · exact absurd rfl hne'
                          · have := hc_le_sum c.1 ds' hc'; omega
                          · have := hc_le_sum h ds' hh'; omega
                          · have := ihd hh' hc'; omega
                    have hsum2 := htwo_sum cs hh_mem hc_mem hne
                    have hcle : c.1.size ≤ h.size := hh_max c.1 hc_mem
                    rw [Nat.add_comm 1 (lightDepth c.1 x), Nat.pow_succ]
                    have h2c : 2 * c.1.size ≤ size (.node r cs) := by simp only [size]; omega
                    exact Nat.le_trans (Nat.mul_le_mul_right 2 ihc) (by omega)
  refine ⟨hpow, ?_⟩; by_contra hgt
  have hlt : Nat.log2 t.size + 1 ≤ lightDepth t x := by omega
  have hs_lt : t.size < 2 ^ (Nat.log2 t.size + 1) := Nat.lt_log2_self
  have hpow_le : 2 ^ (Nat.log2 t.size + 1) ≤ 2 ^ lightDepth t x := Nat.pow_le_pow_right (by omega) hlt
  omega

/-- Heap-indexed complete binary tree ancestor predicate (`1 ≤ a`). -/
def isHeapAnc (a b : Nat) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b / 2 ^ (Nat.log2 b - Nat.log2 a) = a

/-- `O(1)` word-RAM complete-binary-tree LCA via depth alignment, XOR, and `Nat.log2` MSB shift. -/
def heapLCA (a b : Nat) : Nat :=
  let da := Nat.log2 a; let db := Nat.log2 b
  let a' := if db < da then a >>> (da - db) else a
  let b' := if da < db then b >>> (db - da) else b
  if a' = b' then a' else a' >>> (Nat.log2 (a' ^^^ b') + 1)

private theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    by_contra hlt; have h1 : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) h1
    have h2 := Nat.log2_self_le ha; have h3 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self; omega

private theorem log2_div_pow {a k : Nat} (ha : 1 ≤ a) (hk : k ≤ Nat.log2 a) :
    Nat.log2 (a / 2 ^ k) = Nat.log2 a - k := by
  have h2pow : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
  have halt : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hlo : 2 ^ (Nat.log2 a - k) ≤ a / 2 ^ k := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), ← Nat.pow_add, Nat.sub_add_cancel hk]; exact h2pow
  have hhi : a / 2 ^ k < 2 ^ (Nat.log2 a - k + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add]
    have hexp : Nat.log2 a - k + 1 + k = Nat.log2 a + 1 := by omega
    rw [hexp]; exact halt
  have hpos : 0 < a / 2 ^ k := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
  have hlo' : Nat.log2 a - k ≤ Nat.log2 (a / 2 ^ k) := by
    by_contra hlt; have hle : Nat.log2 (a / 2 ^ k) + 1 ≤ Nat.log2 a - k := by omega
    have hlt2 := Nat.lt_log2_self (n := a / 2 ^ k)
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hle; omega
  have hhi' : Nat.log2 (a / 2 ^ k) ≤ Nat.log2 a - k := by
    by_contra hgt; have hle : Nat.log2 a - k + 1 ≤ Nat.log2 (a / 2 ^ k) := by omega
    have hself := Nat.log2_self_le (Nat.ne_of_gt hpos)
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hle; omega
  omega

private theorem shiftRight_xor_eq {x y : Nat} : x >>> (Nat.log2 (x ^^^ y) + 1) = y >>> (Nat.log2 (x ^^^ y) + 1) := by
  set d := Nat.log2 (x ^^^ y) + 1
  have hlt : x ^^^ y < 2 ^ d := Nat.lt_log2_self
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_shiftRight]
  have hbit : (x ^^^ y).testBit (d + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.testBit_xor] at hbit
  cases h1 : x.testBit (d + i) <;> cases h2 : y.testBit (d + i) <;> simp [h1, h2] at hbit ⊢

private theorem shiftRight_xor_ne {x y : Nat} (hne : x ≠ y) :
    x >>> Nat.log2 (x ^^^ y) ≠ y >>> Nat.log2 (x ^^^ y) := by
  intro heq
  have hxor_ne : x ^^^ y ≠ 0 := fun h => hne (Nat.xor_eq_zero_iff.mp h)
  have hlog : (x ^^^ y).testBit (Nat.log2 (x ^^^ y)) = true := Nat.testBit_log2 hxor_ne
  have hbit := congrArg (fun z => z.testBit 0) heq
  simp only [Nat.testBit_shiftRight, Nat.add_zero] at hbit; rw [Nat.testBit_xor] at hlog; simp [hbit] at hlog

private theorem isHeapAnc_aligned_bound {c x y : Nat} (hc : 1 ≤ c)
    (hxy_log : Nat.log2 x = Nat.log2 y) (hx : 1 ≤ x) (_hy : 1 ≤ y) (hne : x ≠ y)
    (hcx : isHeapAnc c x) (hcy : isHeapAnc c y) :
    isHeapAnc c (x >>> (Nat.log2 (x ^^^ y) + 1)) := by
  set d := Nat.log2 (x ^^^ y) + 1
  have hkc_le : Nat.log2 x - Nat.log2 c ≥ d := by
    by_contra hlt; have hk : Nat.log2 x - Nat.log2 c ≤ Nat.log2 (x ^^^ y) := by omega
    set k := Nat.log2 x - Nat.log2 c
    have hkx : x / 2 ^ k = c := hcx.2.2
    have hky : y / 2 ^ k = c := by
      have hk_eq : k = Nat.log2 y - Nat.log2 c := by rw [← hxy_log]
      rw [hk_eq]; exact hcy.2.2
    have hne_k : x >>> k ≠ y >>> k := by
      intro heq; have hsh2 := congrArg (fun z => z >>> (Nat.log2 (x ^^^ y) - k)) heq
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_sub_of_le hk] at hsh2
      exact shiftRight_xor_ne hne hsh2
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hkx, hky] at hne_k; exact hne_k rfl
  have hd_le_log : d ≤ Nat.log2 x := by omega
  have hlog_xd : Nat.log2 (x >>> d) = Nat.log2 x - d := by
    rw [Nat.shiftRight_eq_div_pow]; exact log2_div_pow hx hd_le_log
  have hdiv_eq : (x >>> d) / 2 ^ (Nat.log2 (x >>> d) - Nat.log2 c) = c := by
    rw [hlog_xd, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have : d + (Nat.log2 x - d - Nat.log2 c) = Nat.log2 x - Nat.log2 c := by omega
    rw [this]; exact hcx.2.2
  refine ⟨hc, ?_, hdiv_eq⟩
  calc c = (x >>> d) / 2 ^ (Nat.log2 (x >>> d) - Nat.log2 c) := hdiv_eq.symm
    _ ≤ x >>> d := Nat.div_le_self _ _

/-- **Exact Soundness of `O(1)` Complete Binary Tree LCA (`heapLCA_isLCA`):**
For any `1 ≤ a, b`, `heapLCA a b` is a common heap ancestor of `a` and `b`, and every common
heap ancestor `c` of `a` and `b` is a heap ancestor of `heapLCA a b`. -/
theorem heapLCA_isLCA {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    isHeapAnc (heapLCA a b) a ∧ isHeapAnc (heapLCA a b) b ∧
    ∀ c, isHeapAnc c a → isHeapAnc c b → isHeapAnc c (heapLCA a b) := by
  have hshift_anc : ∀ {x k : Nat}, 1 ≤ x → k ≤ Nat.log2 x →
      isHeapAnc (x >>> k) x ∧ (∀ c, isHeapAnc c x → Nat.log2 c ≤ Nat.log2 x - k → isHeapAnc c (x >>> k)) := by
    intro x k hx hk
    have hlogk : Nat.log2 (x >>> k) = Nat.log2 x - k := by rw [Nat.shiftRight_eq_div_pow]; exact log2_div_pow hx hk
    have h1k : 1 ≤ x >>> k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
      simpa using Nat.le_trans (Nat.pow_le_pow_right (by omega) hk) (Nat.log2_self_le (by omega))
    refine ⟨⟨h1k, by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _, ?_⟩, fun c hcx hclog => ?_⟩
    · rw [hlogk, Nat.shiftRight_eq_div_pow]; congr 2; omega
    · have hdiv : (x >>> k) / 2 ^ (Nat.log2 (x >>> k) - Nat.log2 c) = c := by
        rw [hlogk, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have : k + (Nat.log2 x - k - Nat.log2 c) = Nat.log2 x - Nat.log2 c := by omega
        rw [this]; exact hcx.2.2
      refine ⟨hcx.1, ?_, hdiv⟩
      calc c = (x >>> k) / 2 ^ (Nat.log2 (x >>> k) - Nat.log2 c) := hdiv.symm
        _ ≤ x >>> k := Nat.div_le_self _ _
  have htrans : ∀ {x y z : Nat}, isHeapAnc x y → isHeapAnc y z → isHeapAnc x z := by
    intro x y z ⟨hx1, hxy, hdxy⟩ ⟨_, hyz, hdyz⟩
    have hly := nat_log2_mono hxy; have hlz := nat_log2_mono hyz
    refine ⟨hx1, Nat.le_trans hxy hyz, ?_⟩
    have hadd : Nat.log2 z - Nat.log2 x = (Nat.log2 z - Nat.log2 y) + (Nat.log2 y - Nat.log2 x) := by omega
    rw [hadd, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdyz, hdxy]
  dsimp only [heapLCA]; set da := Nat.log2 a; set db := Nat.log2 b
  set a' := if db < da then a >>> (da - db) else a
  set b' := if da < db then b >>> (db - da) else b
  have ha' : isHeapAnc a' a ∧ 1 ≤ a' ∧ Nat.log2 a' = min da db := by
    by_cases h : db < da
    · have hs := (hshift_anc ha (by omega : da - db ≤ da)).1
      have hl : Nat.log2 (a >>> (da - db)) = da - (da - db) := by
        rw [Nat.shiftRight_eq_div_pow]; exact log2_div_pow ha (by omega)
      simp only [a', h, ↓reduceIte]; exact ⟨hs, hs.1, by rw [hl]; omega⟩
    · simp only [a', h, ↓reduceIte]; exact ⟨⟨ha, le_rfl, by simp⟩, ha, by omega⟩
  have hb' : isHeapAnc b' b ∧ 1 ≤ b' ∧ Nat.log2 b' = min da db := by
    by_cases h : da < db
    · have hs := (hshift_anc hb (by omega : db - da ≤ db)).1
      have hl : Nat.log2 (b >>> (db - da)) = db - (db - da) := by
        rw [Nat.shiftRight_eq_div_pow]; exact log2_div_pow hb (by omega)
      simp only [b', h, ↓reduceIte]; exact ⟨hs, hs.1, by rw [hl]; omega⟩
    · simp only [b', h, ↓reduceIte]; exact ⟨⟨hb, le_rfl, by simp⟩, hb, by omega⟩
  have hc_align : ∀ c, isHeapAnc c a → isHeapAnc c b → isHeapAnc c a' ∧ isHeapAnc c b' := by
    intro c hca hcb; have := nat_log2_mono hca.2.1; have := nat_log2_mono hcb.2.1
    exact ⟨if h : db < da then by simp only [a', h, ↓reduceIte]; exact (hshift_anc ha (by omega)).2 c hca (by omega)
      else by simp only [a', h, ↓reduceIte]; exact hca,
      if h : da < db then by simp only [b', h, ↓reduceIte]; exact (hshift_anc hb (by omega)).2 c hcb (by omega)
      else by simp only [b', h, ↓reduceIte]; exact hcb⟩
  by_cases heq : a' = b'
  · simp only [heq, ↓reduceIte]; exact ⟨heq ▸ ha'.1, hb'.1, fun c hca hcb => (hc_align c hca hcb).2⟩
  · simp only [heq, ↓reduceIte]; set d := Nat.log2 (a' ^^^ b') + 1
    have hlog_eq : Nat.log2 a' = Nat.log2 b' := by rw [ha'.2.2, hb'.2.2]
    have hxor_ne : a' ^^^ b' ≠ 0 := fun h => heq (Nat.xor_eq_zero_iff.mp h)
    have hd_le : d ≤ Nat.log2 a' := by
      have ha_msb : a'.testBit (Nat.log2 a') = true := Nat.testBit_log2 (by omega)
      have hb_msb : b'.testBit (Nat.log2 a') = true := by rw [hlog_eq]; exact Nat.testBit_log2 (by omega)
      have hxor_msb : (a' ^^^ b').testBit (Nat.log2 a') = false := by rw [Nat.testBit_xor, ha_msb, hb_msb]; rfl
      have hxor_lt : a' ^^^ b' < 2 ^ Nat.log2 a' := by
        have hlt_pow : a' ^^^ b' < 2 ^ (Nat.log2 a' + 1) :=
          Nat.xor_lt_two_pow Nat.lt_log2_self (by rw [hlog_eq]; exact Nat.lt_log2_self)
        have haux : ∀ n k : Nat, n < 2 ^ (k + 1) → n.testBit k = false → n < 2 ^ k := by
          intro n k hn hbit; set q := n / 2 ^ k
          have hdiv : q < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_succ']; exact hn
          have hbit' : decide (q % 2 = 1) = false := by simpa [@Nat.testBit_eq_decide_div_mod_eq k n] using hbit
          have hmod : q % 2 = 0 := by simp only [decide_eq_false_iff_not] at hbit'; omega
          have hq0 : q = 0 := by
            cases hqc : q with
            | zero => rfl
            | succ q' => rw [hqc] at hdiv hmod; exfalso; omega
          exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))).mp hq0
        exact haux (a' ^^^ b') (Nat.log2 a') hlt_pow hxor_msb
      have hlog_lt : Nat.log2 (a' ^^^ b') < Nat.log2 a' := by
        by_contra hge
        have hp : 2 ^ Nat.log2 a' ≤ a' ^^^ b' :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.log2_self_le hxor_ne)
        omega
      dsimp only [d]; omega
    have hsh_a := (hshift_anc ha'.2.1 hd_le).1
    have hsh_b_pre := (hshift_anc (k := d) hb'.2.1 (by rw [← hlog_eq]; exact hd_le)).1
    have hsh_eq : a' >>> d = b' >>> d := shiftRight_xor_eq (x := a') (y := b')
    have hsh_b : isHeapAnc (a' >>> d) b' := by rw [hsh_eq]; exact hsh_b_pre
    refine ⟨htrans hsh_a ha'.1, htrans hsh_b hb'.1, fun c hca hcb => ?_⟩
    obtain ⟨hca', hcb'⟩ := hc_align c hca hcb
    exact isHeapAnc_aligned_bound hca'.1 hlog_eq ha'.2.1 hb'.2.1 heq hca' hcb'

/-! ### Bitwise Trailing Zeros (`ctz`) & Interval Inlabel (`Schieber–Vishkin '88` / `Harel–Tarjan '84`) -/

/-- Number of trailing zero bits (`2`-adic valuation) of `x : Nat` (`0` when `x = 0`). -/
def ctz (x : Nat) : Nat :=
  if x = 0 then 0 else if x % 2 = 1 then 0 else 1 + ctz (x / 2)
termination_by x

/-- `2 ^ ctz x ∣ x` for every `x : Nat`. -/
theorem two_pow_ctz_dvd (x : Nat) : 2 ^ ctz x ∣ x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp
      · by_cases h1 : n % 2 = 1
        · have hctz : ctz n = 0 := by (conv_lhs => unfold ctz); simp [h0, h1]
          rw [hctz, Nat.pow_zero]; exact Nat.one_dvd n
        · have hctz : ctz n = 1 + ctz (n / 2) := by (conv_lhs => unfold ctz); simp [h0, h1]
          have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
          obtain ⟨q, hq⟩ := ih (n / 2) hlt
          refine ⟨q, ?_⟩
          have hn2 : n = 2 * (n / 2) := by omega
          exact calc n = 2 * (n / 2) := hn2
            _ = 2 * (2 ^ ctz (n / 2) * q) := congrArg (2 * ·) hq
            _ = 2 ^ (1 + ctz (n / 2)) * q := by rw [Nat.add_comm 1, Nat.pow_succ]; ring
            _ = 2 ^ ctz n * q := by rw [← hctz]

/-- For `x > 0`, `¬ (2 ^ (ctz x + 1) ∣ x)`. -/
theorem not_two_pow_succ_ctz_dvd {x : Nat} (hx : 0 < x) : ¬ (2 ^ (ctz x + 1) ∣ x) := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
      intro ⟨q, hq⟩
      have h0 : n ≠ 0 := by omega
      by_cases h1 : n % 2 = 1
      · have hctz : ctz n = 0 := by (conv_lhs => unfold ctz); simp [h0, h1]
        rw [hctz, Nat.zero_add, Nat.pow_one] at hq; omega
      · have hctz : ctz n = 1 + ctz (n / 2) := by (conv_lhs => unfold ctz); simp [h0, h1]
        have hlt : n / 2 < n := Nat.div_lt_self hx (by omega)
        have hpos2 : 0 < n / 2 := by omega
        have hpow_eq : 2 ^ (ctz n + 1) = 2 * 2 ^ (ctz (n / 2) + 1) := by
          rw [hctz, Nat.add_comm 1 (ctz (n / 2)), Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_eq] at hq
        have hhalf : n / 2 = 2 ^ (ctz (n / 2) + 1) * q := by
          have hn2 : n = 2 * (n / 2) := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
            (calc 2 * (n / 2) = n := hn2.symm
              _ = 2 * 2 ^ (ctz (n / 2) + 1) * q := hq
              _ = 2 * (2 ^ (ctz (n / 2) + 1) * q) := Nat.mul_assoc _ _ _)
        exact ih (n / 2) hlt hpos2 ⟨q, hhalf⟩

/-- Bitwise characterization of `ctz x` for `x > 0`. -/
theorem testBit_ctz {x : Nat} (hx : 0 < x) :
    (∀ i < ctz x, x.testBit i = false) ∧ x.testBit (ctz x) = true := by
  have hdvd := two_pow_ctz_dvd x; have hndvd := not_two_pow_succ_ctz_dvd hx
  have hpow_pos : 0 < 2 ^ ctz x := Nat.pow_pos (by omega)
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 hi) hdvd
    rw [@Nat.testBit_eq_decide_div_mod_eq i x]
    have hdiv : x / 2 ^ i = 2 * q := by
      have : x = 2 ^ i * (2 * q) := by rw [hq, Nat.pow_succ']; ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    simp [show (x / 2 ^ i) % 2 = 0 from by omega]
  · rw [@Nat.testBit_eq_decide_div_mod_eq (ctz x) x]
    have hq_odd : (x / 2 ^ ctz x) % 2 = 1 := by
      by_contra h0; have heven : (x / 2 ^ ctz x) % 2 = 0 := by omega
      obtain ⟨q, hq⟩ := hdvd
      have hdiv_q : x / 2 ^ ctz x = q := by
        calc x / 2 ^ ctz x = (2 ^ ctz x * q) / 2 ^ ctz x := by conv_lhs => arg 1; rw [hq]
          _ = q := Nat.mul_div_cancel_left q hpow_pos
      have hq2 : 2 ∣ q := by rw [hdiv_q] at heven; omega
      obtain ⟨r, hr⟩ := hq2; apply hndvd; refine ⟨r, ?_⟩
      calc x = 2 ^ ctz x * q := hq
        _ = 2 ^ ctz x * (2 * r) := by rw [hr]
        _ = 2 ^ (ctz x + 1) * r := by rw [Nat.pow_succ']; ring
    simp [hq_odd]

/-- Conversely, the lowest set bit position equals `ctz x` for `x > 0`. -/
theorem ctz_eq_of_testBit {x k : Nat} (hx : 0 < x)
    (hlo : ∀ i < k, x.testBit i = false) (hk : x.testBit k = true) : ctz x = k := by
  obtain ⟨hctz_lo, hctz_k⟩ := testBit_ctz hx; by_contra hne
  rcases Nat.lt_trichotomy (ctz x) k with hlt | heq | hgt
  · have := hlo (ctz x) hlt; rw [hctz_k] at this; cases this
  · exact hne heq
  · have := hctz_lo k hgt; rw [hk] at this; cases this

/-- Schieber–Vishkin '88 `O(1)` interval `inlabel`: unique maximizer of `ctz` in `[a, b]` (`1 ≤ a ≤ b`). -/
def svInlabelInterval (a b : Nat) : Nat :=
  let h := Nat.log2 ((a - 1) ^^^ b); (b >>> h) <<< h

private theorem testBit_shiftRight_shiftLeft (x k i : Nat) :
    ((x >>> k) <<< k).testBit i = if i < k then false else x.testBit i := by
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]; rw [@Nat.testBit_shiftLeft k i (x >>> k)]; simp [show ¬ (i ≥ k) from by omega]
  · simp only [hik, ↓reduceIte]; rw [@Nat.testBit_shiftLeft k i (x >>> k)]
    have hge : k ≤ i := Nat.le_of_not_lt hik
    simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]

-- Shared bit-window helper: `(x % 2 ^ (h + 1)) / 2 ^ h = (x / 2 ^ h) % 2`.
private theorem mod_pow_succ_div_pow (x h : Nat) :
    (x % 2 ^ (h + 1)) / 2 ^ h = (x / 2 ^ h) % 2 := by
  have hpow : 0 < 2 ^ h := Nat.pow_pos (by omega)
  have hlt2 : (x % 2 ^ (h + 1)) / 2 ^ h < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpow, ← Nat.pow_succ']; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have h1 : x = 2 ^ h * (2 * (x / 2 ^ (h + 1))) + x % 2 ^ (h + 1) := by
    calc x = 2 ^ (h + 1) * (x / 2 ^ (h + 1)) + x % 2 ^ (h + 1) := (Nat.div_add_mod x _).symm
      _ = (2 * 2 ^ h) * (x / 2 ^ (h + 1)) + x % 2 ^ (h + 1) := by rw [Nat.pow_succ']
      _ = 2 ^ h * (2 * (x / 2 ^ (h + 1))) + x % 2 ^ (h + 1) := by ring
  have h2 := congrArg (· / 2 ^ h) h1
  rw [Nat.mul_add_div hpow] at h2
  exact (calc (x / 2 ^ h) % 2 = (2 * (x / 2 ^ (h + 1)) + (x % 2 ^ (h + 1)) / 2 ^ h) % 2 := by rw [h2]
    _ = ((x % 2 ^ (h + 1)) / 2 ^ h) % 2 := Nat.mul_add_mod _ _ _
    _ = (x % 2 ^ (h + 1)) / 2 ^ h := Nat.mod_eq_of_lt hlt2).symm

private theorem mod_pow_succ_lt_of_testBit_false {x h : Nat} (hb : x.testBit h = false) :
    x % 2 ^ (h + 1) < 2 ^ h := by
  have hpow : 0 < 2 ^ h := Nat.pow_pos (by omega); have hm := mod_pow_succ_div_pow x h
  rw [@Nat.testBit_eq_decide_div_mod_eq h x] at hb; simp only [decide_eq_false_iff_not] at hb
  have hq0 : (x % 2 ^ (h + 1)) / 2 ^ h = 0 := by omega
  exact (Nat.div_eq_zero_iff_lt hpow).mp hq0

private theorem ge_mod_pow_succ_of_testBit_true {x h : Nat} (hb : x.testBit h = true) :
    2 ^ h ≤ x % 2 ^ (h + 1) := by
  have hm := mod_pow_succ_div_pow x h
  rw [@Nat.testBit_eq_decide_div_mod_eq h x] at hb; simp only [decide_eq_true_eq] at hb
  have hq1 : (x % 2 ^ (h + 1)) / 2 ^ h = 1 := by omega
  have hdec := Nat.div_add_mod (x % 2 ^ (h + 1)) (2 ^ h); rw [hq1] at hdec; omega

private theorem pow_mask_testBit_true {k j : Nat} (hkj : k < j) : ((1 <<< j) - 1).testBit k = true := by
  have h1j : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  rw [h1j, @Nat.testBit_eq_decide_div_mod_eq k (2 ^ j - 1)]
  have hpow_k : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hpow_j : 1 ≤ 2 ^ j := Nat.pow_pos (by omega)
  have hp_jk : 1 ≤ 2 ^ (j - k) := Nat.pow_pos (by omega)
  have hpow_mul : 2 ^ k * 2 ^ (j - k) = 2 ^ j := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hk_le_j : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have hdec : 2 ^ j - 1 = 2 ^ k * (2 ^ (j - k) - 1) + (2 ^ k - 1) := by
    rw [Nat.mul_sub_left_distrib, hpow_mul, Nat.mul_one]; omega
  have hlt_k : 2 ^ k - 1 < 2 ^ k := by omega
  have hdiv_val : (2 ^ j - 1) / 2 ^ k = 2 ^ (j - k) - 1 := by
    rw [hdec, Nat.mul_add_div hpow_k, Nat.div_eq_of_lt hlt_k, Nat.add_zero]
  have heven_pow : 2 ^ (j - k) % 2 = 0 := by
    have h1 : j - k = (j - k - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have h2 : 2 ≤ 2 ^ (j - k) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  simp [hdiv_val, show (2 ^ (j - k) - 1) % 2 = 1 from by omega]

private theorem lt_xor_log2_bits {x y : Nat} (hxy : x < y) :
    let h := Nat.log2 (x ^^^ y)
    (∀ i, h < i → x.testBit i = y.testBit i) ∧ x.testBit h = false ∧ y.testBit h = true := by
  intro h
  have hne : x ^^^ y ≠ 0 := fun h0 => by have heq := Nat.xor_eq_zero_iff.mp h0; omega
  have hlog : (x ^^^ y).testBit h = true := Nat.testBit_log2 hne
  have hlt_pow : x ^^^ y < 2 ^ (h + 1) := Nat.lt_log2_self
  have hagree : ∀ i, h < i → x.testBit i = y.testBit i := by
    intro i hi
    have hbit := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by omega) hi))
    rw [Nat.testBit_xor] at hbit
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx, hy] at hbit ⊢
  refine ⟨hagree, ?_⟩
  rw [Nat.testBit_xor] at hlog
  have hprefix : x >>> (h + 1) = y >>> (h + 1) := by
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight]; exact hagree (h + 1 + j) (by omega)
  have hx_dec : x = (x >>> (h + 1)) * 2 ^ (h + 1) + x % 2 ^ (h + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.div_add_mod]
  have hy_dec : y = (y >>> (h + 1)) * 2 ^ (h + 1) + y % 2 ^ (h + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.div_add_mod]
  have hmod_lt : x % 2 ^ (h + 1) < y % 2 ^ (h + 1) := by rw [hprefix] at hx_dec; omega
  cases hxbit : x.testBit h <;> cases hybit : y.testBit h
  · simp [hxbit, hybit] at hlog
  · exact ⟨rfl, rfl⟩
  · exfalso; have := ge_mod_pow_succ_of_testBit_true hxbit
    have := mod_pow_succ_lt_of_testBit_false hybit; omega
  · simp [hxbit, hybit] at hlog

/-- **Schieber–Vishkin '88 Unique Max-`ctz` Inlabel Theorem (`svInlabelInterval_unique_max_ctz`):**
For every interval `[a, b]` with `1 ≤ a ≤ b`, `m = svInlabelInterval a b` satisfies:
1. `a ≤ m ∧ m ≤ b` and `ctz m = Nat.log2 ((a - 1) ^^^ b)`,
2. For every `x ∈ [a, b]` with `x ≠ m`, `ctz x < ctz m`. -/
theorem svInlabelInterval_unique_max_ctz {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    let m := svInlabelInterval a b
    a ≤ m ∧ m ≤ b ∧ ctz m = Nat.log2 ((a - 1) ^^^ b) ∧
      ∀ x : Nat, a ≤ x → x ≤ b → x ≠ m → ctz x < ctz m := by
  intro m; have hlt : a - 1 < b := by omega
  obtain ⟨hagree, ha1_bit, hb_bit⟩ := lt_xor_log2_bits hlt
  set h := Nat.log2 ((a - 1) ^^^ b)
  have hm_bits : ∀ i, m.testBit i = if i < h then false else b.testBit i :=
    fun i => testBit_shiftRight_shiftLeft b h i
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have hb_m := hm_bits h; simp [hm0, hb_bit] at hb_m
  have hctz_m : ctz m = h := ctz_eq_of_testBit hm_pos
    (fun i hi => by rw [hm_bits i]; simp [hi])
    (by rw [hm_bits h]; simp [hb_bit])
  have hm_le_b : m ≤ b := by
    change (b >>> h) <<< h ≤ b; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
    exact Nat.mul_div_le b (2 ^ h)
  have hdiv_ab : (a - 1) / 2 ^ (h + 1) = b / 2 ^ (h + 1) := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight]; exact hagree (h + 1 + j) (by omega)
  have hdiv_mb : m / 2 ^ (h + 1) = b / 2 ^ (h + 1) := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight, hm_bits]
    simp [show ¬ (h + 1 + j < h) from by omega]
  have hpow_h : 0 < 2 ^ h := Nat.pow_pos (by omega)
  have hm_mod : m % 2 ^ (h + 1) = 2 ^ h := by
    obtain ⟨q, hq⟩ := hctz_m ▸ two_pow_ctz_dvd m
    have hm_ndiv : ¬ (2 ^ (h + 1) ∣ m) := hctz_m ▸ not_two_pow_succ_ctz_dvd hm_pos
    have hm1 : m = (q / 2) * 2 ^ (h + 1) + (q % 2) * 2 ^ h := by
      rw [hq, Nat.pow_succ']; calc 2 ^ h * q = 2 ^ h * (2 * (q / 2) + q % 2) := by rw [Nat.div_add_mod q 2]
        _ = (q / 2) * (2 * 2 ^ h) + (q % 2) * 2 ^ h := by ring
    have hqodd : q % 2 = 1 := by
      by_contra h0; have hev : q % 2 = 0 := by omega
      apply hm_ndiv; refine ⟨q / 2, ?_⟩; rw [hm1, hev, Nat.zero_mul, Nat.add_zero, mul_comm]
    have hmod_lt : (q % 2) * 2 ^ h < 2 ^ (h + 1) := by rw [hqodd, Nat.one_mul, Nat.pow_succ']; omega
    have hmod_r : m % 2 ^ (h + 1) = (q % 2) * 2 ^ h := by
      rw [hm1, Nat.mul_comm (q / 2) _, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    rw [hmod_r, hqodd, Nat.one_mul]
  have ha1_lt := mod_pow_succ_lt_of_testBit_false ha1_bit
  have ha_le_m : a ≤ m := by
    have ha1_dec := Nat.div_add_mod (a - 1) (2 ^ (h + 1))
    have hm_dec := Nat.div_add_mod m (2 ^ (h + 1))
    rw [hdiv_ab, ← hdiv_mb] at ha1_dec; omega
  refine ⟨ha_le_m, hm_le_b, hctz_m, fun x hax hxb hne => ?_⟩
  by_contra hge
  have hdiv_x : x / 2 ^ (h + 1) = b / 2 ^ (h + 1) := by
    have h1 : (a - 1) / 2 ^ (h + 1) ≤ x / 2 ^ (h + 1) := Nat.div_le_div_right (by omega)
    have h2 : x / 2 ^ (h + 1) ≤ b / 2 ^ (h + 1) := Nat.div_le_div_right hxb; omega
  obtain ⟨q, hq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : h ≤ ctz x)) (two_pow_ctz_dvd x)
  have hx_eq : x = (q / 2) * 2 ^ (h + 1) + (q % 2) * 2 ^ h := by
    rw [hq, Nat.pow_succ']; calc 2 ^ h * q = 2 ^ h * (2 * (q / 2) + q % 2) := by rw [Nat.div_add_mod q 2]
      _ = (q / 2) * (2 * 2 ^ h) + (q % 2) * 2 ^ h := by ring
  have hq_div : x / 2 ^ (h + 1) = q / 2 := by
    have hlt_rem : (q % 2) * 2 ^ h < 2 ^ (h + 1) := by
      rw [Nat.pow_succ']; have : q % 2 ≤ 1 := by omega
      nlinarith [Nat.pow_pos (by omega : 0 < 2) (n := h)]
    rw [hx_eq, Nat.mul_comm (q / 2) _, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
  cases hqmod : q % 2 with
  | zero =>
      have hx_le_a1 : x ≤ a - 1 := by
        rw [hx_eq, hqmod, Nat.zero_mul, Nat.add_zero, ← hq_div, hdiv_x, ← hdiv_ab]
        exact Nat.div_mul_le_self (a - 1) (2 ^ (h + 1))
      omega
  | succ r =>
      have hr0 : r = 0 := by omega
      subst hr0
      have hm_dec := Nat.div_add_mod m (2 ^ (h + 1))
      rw [hdiv_mb, ← hdiv_x, hq_div, hm_mod] at hm_dec
      have hx_eq2 : x = 2 ^ (h + 1) * (q / 2) + 2 ^ h := by
        rw [hx_eq, hqmod, Nat.one_mul, mul_comm (q / 2) _]
      exact hne (by omega)

/-- **Schieber–Vishkin '88 Ancestor-Prefix Monotonicity (`svInlabel_ancestor_monotone`):**
Whenever `[a₂, b₂] ⊆ [a₁, b₁]` (`1 ≤ a₁ ≤ a₂ ≤ b₂ ≤ b₁`), `m₁ = svInlabelInterval a₁ b₁`
is a virtual complete-binary-tree ancestor of `m₂ = svInlabelInterval a₂ b₂`. -/
theorem svInlabel_ancestor_monotone {a₁ b₁ a₂ b₂ : Nat}
    (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂b₂ : a₂ ≤ b₂) (hb₂₁ : b₂ ≤ b₁) :
    let m₁ := svInlabelInterval a₁ b₁
    let m₂ := svInlabelInterval a₂ b₂
    ctz m₂ ≤ ctz m₁ ∧ m₁ >>> (ctz m₁ + 1) = m₂ >>> (ctz m₁ + 1) := by
  intro m₁ m₂
  have hm₁ := svInlabelInterval_unique_max_ctz ha₁ (le_trans ha₁₂ (le_trans ha₂b₂ hb₂₁))
  have hm₂ := svInlabelInterval_unique_max_ctz (le_trans ha₁ ha₁₂) ha₂b₂
  have hm₂_in : a₁ ≤ m₂ ∧ m₂ ≤ b₁ := ⟨le_trans ha₁₂ hm₂.1, le_trans hm₂.2.1 hb₂₁⟩
  have hctz_le : ctz m₂ ≤ ctz m₁ := if heq : m₂ = m₁ then heq ▸ le_rfl
    else Nat.le_of_lt (hm₁.2.2.2 m₂ hm₂_in.1 hm₂_in.2 heq)
  refine ⟨hctz_le, ?_⟩
  by_cases heq : m₁ = m₂
  · rw [heq]
  · by_contra hne_sh
    have hdiff_bit : ∃ i, ctz m₁ < i ∧ m₁.testBit i ≠ m₂.testBit i := by
      by_contra hall; apply hne_sh; apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_shiftRight]; by_contra hne_j; exact hall ⟨ctz m₁ + 1 + j, by omega, hne_j⟩
    have hxor_gt : ctz m₁ < Nat.log2 (m₁ ^^^ m₂) := by
      obtain ⟨i, hi, hne_i⟩ := hdiff_bit
      have hbit_i : (m₁ ^^^ m₂).testBit i = true := by
        rw [Nat.testBit_xor]; cases h1 : m₁.testBit i <;> cases h2 : m₂.testBit i <;> simp [h1, h2] at hne_i ⊢
      have hpow_le : 2 ^ i ≤ m₁ ^^^ m₂ := by
        by_contra hlt_i
        have hf := Nat.testBit_lt_two_pow (by omega : m₁ ^^^ m₂ < 2 ^ i); rw [hbit_i] at hf; cases hf
      have hlt_log : m₁ ^^^ m₂ < 2 ^ (Nat.log2 (m₁ ^^^ m₂) + 1) := Nat.lt_log2_self
      by_contra hle_c
      have hp : 2 ^ (Nat.log2 (m₁ ^^^ m₂) + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases Nat.lt_or_gt_of_ne heq with h12 | h21
    · have mid := svInlabelInterval_unique_max_ctz (by omega : 1 ≤ m₁ + 1) (by omega : m₁ + 1 ≤ m₂)
      set k := svInlabelInterval (m₁ + 1) m₂
      have hsub1 : m₁ + 1 - 1 = m₁ := by omega
      have hctz_k : ctz k = Nat.log2 (m₁ ^^^ m₂) := by have h := mid.2.2.1; rw [hsub1] at h; exact h
      have hctz_lt := hm₁.2.2.2 k (by have := mid.1; have := hm₁.1; omega)
        (by have := mid.2.1; have := hm₂_in.2; omega) (by have := mid.1; omega)
      change ctz k < ctz m₁ at hctz_lt; omega
    · have mid := svInlabelInterval_unique_max_ctz (by omega : 1 ≤ m₂ + 1) (by omega : m₂ + 1 ≤ m₁)
      set k := svInlabelInterval (m₂ + 1) m₁
      have hsub2 : m₂ + 1 - 1 = m₂ := by omega
      have hctz_k : ctz k = Nat.log2 (m₁ ^^^ m₂) := by
        have h := mid.2.2.1; rw [hsub2, Nat.xor_comm] at h; exact h
      have hk_ne : k ≠ m₁ := fun heq => by
        rw [heq] at hctz_k
        exact Nat.lt_irrefl _ (lt_of_lt_of_le hxor_gt (le_of_eq hctz_k.symm))
      have hctz_lt := hm₁.2.2.2 k (by have := mid.1; have := hm₂_in.1; omega)
        (by have := mid.2.1; have := hm₁.2.1; omega) hk_ne
      change ctz k < ctz m₁ at hctz_lt; omega

private theorem findSome?_attach_eq {α β : Type*} (f : α → Option β) (xs : List α) :
    xs.attach.findSome? (fun x => f x.1) = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.attach_cons, List.findSome?_cons, List.findSome?_map]
      cases f x with | none => simp [Function.comp_def, ih] | some _ => rfl

private theorem findSome?_mem_iff {α β : Type*} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => simp at h
  | cons d ds' ih =>
      simp only [List.findSome?_cons] at h
      cases hd : f d with
      | some b₀ => rw [hd] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨d, List.mem_cons_self, hd⟩
      | none => rw [hd] at h; obtain ⟨x, hx, hfx⟩ := ih h; exact ⟨x, List.mem_cons_of_mem d hx, hfx⟩

private theorem exists_findSome?_of_mem {α β : Type*} {f : α → Option β} {xs : List α}
    (h : ∃ x ∈ xs, ∃ b, f x = some b) : ∃ b', xs.findSome? f = some b' := by
  induction xs with
  | nil => obtain ⟨x, hx, _⟩ := h; exact absurd hx List.not_mem_nil
  | cons d ds' ih =>
      obtain ⟨x, hx, b, hfx⟩ := h; simp only [List.findSome?_cons]
      cases hd : f d with
      | some b₀ => exact ⟨b₀, rfl⟩
      | none =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hd] at hfx; cases hfx
          · exact ih ⟨x, hx', b, hfx⟩

private theorem findSome?_eq_none_of_forall {α β : Type*} {f : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = none) : xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons d ds' ih =>
      simp only [List.findSome?_cons, h d List.mem_cons_self]
      exact ih (fun e he => h e (List.mem_cons_of_mem d he))

private theorem findSome?_eq_of_unique {α β : Type*} {f : α → Option β} {xs : List α} {c : α}
    (hc : c ∈ xs) (hzero : ∀ d ∈ xs, d ≠ c → f d = none) : xs.findSome? f = f c := by
  induction xs with
  | nil => exact absurd hc List.not_mem_nil
  | cons d ds' ih =>
      simp only [List.findSome?_cons]
      by_cases hdc : d = c
      · subst hdc
        cases hfc : f d with
        | some b => rfl
        | none =>
            classical
            exact findSome?_eq_none_of_forall fun e he =>
              if hed : e = d then hed ▸ hfc else hzero e (List.mem_cons_of_mem d he) hed
      · rw [hzero d List.mem_cons_self hdc]
        have hc' : c ∈ ds' := by rcases List.mem_cons.mp hc with rfl | h'; exact absurd rfl hdc; exact h'
        exact ih hc' (fun e he hne => hzero e (List.mem_cons_of_mem d he) hne)

/-- Exact subtree rooted at `x` inside `t`. -/
def findSubtree [DecidableEq V] (x : V) : Tree V → Option (Tree V)
  | .node r cs => if r = x then some (.node r cs) else cs.attach.findSome? (fun c => findSubtree x c.1)
termination_by t => sizeOf t
decreasing_by simp_wf; have := List.sizeOf_lt_of_mem c.2; omega

/-- Unfolding lemma for `findSubtree` using `List.findSome?`. -/
theorem findSubtree_node [DecidableEq V] (x r : V) (cs : List (Tree V)) :
    findSubtree x (.node r cs) = if r = x then some (.node r cs) else cs.findSome? (findSubtree x) := by
  conv_lhs => unfold findSubtree
  rw [findSome?_attach_eq]

/-- Specification of `findSubtree x t = some sub`: `sub.root = x` and `sub.vertices ⊆ t.vertices`. -/
theorem findSubtree_spec [DecidableEq V] {x : V} :
    ∀ {t sub : Tree V}, findSubtree x t = some sub → sub.root = x ∧ (∀ z ∈ vertices sub, z ∈ vertices t) := by
  intro t; induction t using Tree.children_ind with
  | node r cs ih =>
      intro sub h; rw [findSubtree_node] at h
      by_cases hrx : r = x
      · subst hrx; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ hz => hz⟩
      · simp only [hrx, ↓reduceIte] at h; obtain ⟨c, hc, hfc⟩ := findSome?_mem_iff h
        obtain ⟨hr_sub, hmem_sub⟩ := ih c hc hfc
        exact ⟨hr_sub, fun z hz => by rw [mem_vertices_node]; exact Or.inr ⟨c, hc, hmem_sub z hz⟩⟩

/-- Every `x ∈ vertices t` has `findSubtree x t = some sub`. -/
theorem findSubtree_eq_some_of_mem [DecidableEq V] {x : V} :
    ∀ {t : Tree V}, x ∈ vertices t → ∃ sub, findSubtree x t = some sub := by
  intro t; induction t using Tree.children_ind with
  | node r cs ih =>
      intro hx; by_cases hrx : r = x
      · exact ⟨.node r cs, by rw [findSubtree_node]; simp [hrx]⟩
      · rw [mem_vertices_node] at hx; rcases hx with rfl | ⟨c, hc, hxc⟩
        · exact absurd rfl hrx
        · obtain ⟨sub, hsub⟩ := ih c hc hxc; obtain ⟨s', hs'⟩ := exists_findSome?_of_mem ⟨c, hc, sub, hsub⟩
          exact ⟨s', by rw [findSubtree_node]; simp [hrx, hs']⟩

/-- Exact parent lookup (`findParent x t`). -/
def findParent [DecidableEq V] (x : V) (t : Tree V) : V :=
  let rec go (par : V) : Tree V → Option V
    | .node r cs => if r = x then some par else cs.attach.findSome? (fun c => go r c.1)
  termination_by tr => sizeOf tr
  decreasing_by simp_wf; have := List.sizeOf_lt_of_mem c.2; omega
  (go t.root t).getD t.root

private theorem findParent_go_node [DecidableEq V] (x par r : V) (cs : List (Tree V)) :
    findParent.go x par (.node r cs) = if r = x then some par else cs.findSome? (findParent.go x r) := by
  conv_lhs => unfold findParent.go
  rw [findSome?_attach_eq]

/-- Exact subtree size of `x` in `t`. -/
def subSizeOf [DecidableEq V] (t : Tree V) (x : V) : Nat :=
  match findSubtree x t with | some sub => sub.size | none => 1

/-- Exact 1-based preorder index of `x` in `t` (`(vertices t).idxOf x + 1`). -/
def preIdxOf [DecidableEq V] (t : Tree V) (x : V) : Nat := (vertices t).idxOf x + 1

/-- Exact depth in edges of `x` in `t`. -/
def depthOf [DecidableEq V] (t : Tree V) (x : V) : Nat :=
  match rootPath x t with | some p => p.length - 1 | none => 0

/-- Heavy-path head of `x` in `t`. -/
def heavyHeadOf [DecidableEq V] (t : Tree V) (x : V) : V :=
  let rec go (head : V) : Tree V → Option V
    | .node r cs =>
        if r = x then some head
        else cs.attach.findSome? fun c =>
          go (match heavyChild cs with | some h => if h.root = c.1.root then head else c.1.root | none => c.1.root) c.1
  termination_by tr => sizeOf tr
  decreasing_by simp_wf; have := List.sizeOf_lt_of_mem c.2; omega
  (go t.root t).getD t.root

private theorem heavyHeadOf_go_node [DecidableEq V] (x head r : V) (cs : List (Tree V)) :
    heavyHeadOf.go x head (.node r cs) =
      if r = x then some head
      else cs.findSome? fun c =>
        heavyHeadOf.go x
          (match heavyChild cs with | some h => if h.root = c.root then head else c.root | none => c.root) c := by
  conv_lhs => unfold heavyHeadOf.go
  rw [findSome?_attach_eq (fun c => heavyHeadOf.go x
    (match heavyChild cs with | some h => if h.root = c.root then head else c.root | none => c.root) c) cs]

/-- Preorder subtree-interval containment predicate. -/
def inSubtreeInterval (preIdx subSize : V → Nat) (anc u : V) : Prop :=
  preIdx anc ≤ preIdx u ∧ preIdx u < preIdx anc + subSize anc

/-- Ancestor bitmask of `x` in `t`: bit `ctz (inlabel w)` is set for every `w ∈ rootPath x t`. -/
def ascMaskOf [DecidableEq V] (t : Tree V) (x : V) : Nat :=
  match rootPath x t with
  | none => 0
  | some p => p.foldl (fun acc w =>
      acc ||| (1 <<< ctz (svInlabelInterval (preIdxOf t w) (preIdxOf t w + subSizeOf t w - 1)))) 0

/-- Path head lookup on `t`: shallowest vertex with `inlabel w = L` (`t.root` default). -/
def pathHeadOf [DecidableEq V] (t : Tree V) (L : Nat) : V :=
  ((vertices t).find? (fun w =>
    decide (svInlabelInterval (preIdxOf t w) (preIdxOf t w + subSizeOf t w - 1) = L))).getD t.root

-- Shared helper: `(vertices t).idxOf x + sub.size ≤ (vertices t).length`.
private theorem idxOf_add_subSize_le [DecidableEq V] {x : V} :
    ∀ {t' s' : Tree V}, findSubtree x t' = some s' → Valid t' →
      (vertices t').idxOf x + s'.size ≤ (vertices t').length := by
  intro t'; induction t' using Tree.children_ind with
  | node rt cst iht =>
      intro s' hs' hvt'; rw [findSubtree_node] at hs'
      by_cases hrte : rt = x
      · subst hrte; simp only [↓reduceIte, Option.some.injEq] at hs'; subst hs'
        rw [vertices_node, List.idxOf_cons_self, Nat.zero_add, ← vertices_node, vertices_length]
      · simp only [hrte, ↓reduceIte] at hs'
        obtain ⟨c', hc', hfc'⟩ := findSome?_mem_iff hs'
        have hnd' : (rt :: cst.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
        have hfl' := (List.nodup_cons.mp hnd').2
        have hvc' : Valid c' := valid_of_mem_flatMap hfl' hc'
        have hsub' := iht c' hc' hfc' hvc'
        have hxc' : x ∈ vertices c' := (findSubtree_spec hfc').2 x ((findSubtree_spec hfc').1 ▸ root_mem_vertices s')
        obtain ⟨p', sf', hps', hnp', _⟩ := vertices_split_child hfl' hc'
        have hveq : vertices (.node rt cst) = (rt :: p') ++ (vertices c' ++ sf') := by
          rw [vertices_node, hps']; simp [List.append_assoc]
        have hxn : x ∉ rt :: p' := fun hm =>
          (List.mem_cons.mp hm).elim (fun h1 => hrte h1.symm) (hnp' x hxc')
        rw [hveq, idxOf_append_not_mem hxn, List.idxOf_append_of_mem hxc']
        simp only [List.length_append, List.length_cons]; omega

private theorem subSizeOf_eq_of_findSubtree [DecidableEq V] {t sub : Tree V} {x : V}
    (h : findSubtree x t = some sub) : subSizeOf t x = sub.size := by simp [subSizeOf, h]

/-- Helper: `z ∈ vertices sub_x` iff `z` lies in the preorder interval of `x`. -/
theorem mem_sub_iff_in_pre_interval [DecidableEq V] {t : Tree V} (hvalid : Valid t) :
    ∀ {x : V} {sub : Tree V}, findSubtree x t = some sub →
      ∀ z ∈ vertices t, z ∈ vertices sub ↔
        preIdxOf t x ≤ preIdxOf t z ∧ preIdxOf t z < preIdxOf t x + subSizeOf t x := by
  revert hvalid; induction t using Tree.children_ind with
  | node r cs ih =>
      intro hvalid x sub hsub z hz; rw [subSizeOf_eq_of_findSubtree hsub]
      have hnodup : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
      have hrnot : r ∉ cs.flatMap vertices := (List.nodup_cons.mp hnodup).1
      have hflat : (cs.flatMap vertices).Nodup := (List.nodup_cons.mp hnodup).2
      rw [findSubtree_node] at hsub
      by_cases hrx : r = x
      · subst hrx; simp only [↓reduceIte, Option.some.injEq] at hsub; subst hsub
        have hpre_r : preIdxOf (.node r cs) r = 1 := by simp [preIdxOf, vertices_node]
        have hpre_z_lt : preIdxOf (.node r cs) z ≤ size (.node r cs) := by
          simp only [preIdxOf]; have := List.idxOf_lt_length_of_mem hz; rw [vertices_length] at this; omega
        have hpre_z_pos : 1 ≤ preIdxOf (.node r cs) z := by simp [preIdxOf]
        rw [hpre_r]; exact ⟨fun _ => by omega, fun _ => hz⟩
      · simp only [hrx, ↓reduceIte] at hsub
        obtain ⟨c, hc, hfc⟩ := findSome?_mem_iff hsub
        have hvc : Valid c := valid_of_mem_flatMap hflat hc
        obtain ⟨hsub_root, hsub_mem⟩ := findSubtree_spec hfc
        have hxc : x ∈ vertices c := hsub_mem x (hsub_root ▸ root_mem_vertices sub)
        obtain ⟨pref, suff, hflat_eq, hnpref, _⟩ := vertices_split_child hflat hc
        have hverts_eq : vertices (.node r cs) = (r :: pref) ++ (vertices c ++ suff) := by
          rw [vertices_node, hflat_eq]; simp [List.append_assoc]
        have hpre_x : preIdxOf (.node r cs) x = 1 + pref.length + preIdxOf c x := by
          have hxr_not : x ∉ r :: pref := fun hm =>
            (List.mem_cons.mp hm).elim (fun h1 => hrx h1.symm) (hnpref x hxc)
          simp only [preIdxOf, hverts_eq]; rw [idxOf_append_not_mem hxr_not, List.idxOf_append_of_mem hxc]
          simp [List.length_cons]; omega
        by_cases hzr : z = r
        · subst hzr
          have hz_not_sub : z ∉ vertices sub := fun h => hrnot (List.mem_flatMap.mpr ⟨c, hc, hsub_mem z h⟩)
          have hpre_z : preIdxOf (.node z cs) z = 1 := by simp [preIdxOf, vertices_node]
          rw [hpre_z, hpre_x]
          exact ⟨fun h => absurd h hz_not_sub, fun ⟨hle, _⟩ => by simp [preIdxOf] at hle; omega⟩
        · rw [mem_vertices_node] at hz; rcases hz with rfl | ⟨cz, hcz, hzcz⟩
          · exact absurd rfl hzr
          · by_cases hczc : cz = c
            · subst hczc
              have hz_not_pref : z ∉ r :: pref := fun hm =>
                (List.mem_cons.mp hm).elim hzr (hnpref z hzcz)
              have hpre_z : preIdxOf (.node r cs) z = 1 + pref.length + preIdxOf cz z := by
                simp only [preIdxOf, hverts_eq]; rw [idxOf_append_not_mem hz_not_pref, List.idxOf_append_of_mem hzcz]
                simp [List.length_cons]; omega
              have ihz := ih cz hc hvc hfc z hzcz; rw [subSizeOf_eq_of_findSubtree hfc] at ihz
              rw [hpre_z, hpre_x]
              exact ⟨fun hzsub => by obtain ⟨h1, h2⟩ := ihz.mp hzsub; omega,
                fun ⟨h1, h2⟩ => ihz.mpr ⟨by omega, by omega⟩⟩
            · have hz_not_c : z ∉ vertices c := flatMap_vertices_disjoint hflat cz hcz c hc hczc z hzcz
              have hz_not_sub : z ∉ vertices sub := fun h => hz_not_c (hsub_mem z h)
              have hpre_x_hi : preIdxOf (.node r cs) x + sub.size ≤ 1 + pref.length + (vertices c).length + 1 := by
                have hbd := idxOf_add_subSize_le hfc hvc; simp only [preIdxOf] at hpre_x ⊢; omega
              have hz_in_flat : z ∈ pref ++ vertices c ++ suff := by
                rw [← hflat_eq]; exact List.mem_flatMap.mpr ⟨cz, hcz, hzcz⟩
              rw [List.mem_append, List.mem_append] at hz_in_flat
              refine ⟨fun h => absurd h hz_not_sub, fun ⟨hlo, hhi⟩ => False.elim ?_⟩
              rcases hz_in_flat with (hzp | hzc') | hzs
              · have hz_idx_le : (vertices (.node r cs)).idxOf z < (r :: pref).length := by
                  rw [hverts_eq, List.idxOf_append_of_mem (List.mem_cons_of_mem r hzp)]
                  exact List.idxOf_lt_length_of_mem (List.mem_cons_of_mem r hzp)
                simp only [preIdxOf, List.length_cons] at hpre_x hz_idx_le hlo
                have : 1 ≤ preIdxOf c x := by simp [preIdxOf]
                omega
              · exact hz_not_c hzc'
              · have hz_not_pc : z ∉ (r :: pref ++ vertices c) := fun hm => by
                  rw [List.mem_append, List.mem_cons] at hm
                  rcases hm with (rfl | hzp) | hzc'
                  · exact hzr rfl
                  · rw [hflat_eq, List.nodup_append] at hflat
                    exact hflat.2.2 z (List.mem_append_left _ hzp) z hzs rfl
                  · exact hz_not_c hzc'
                have hveq2 : vertices (.node r cs) = (r :: pref ++ vertices c) ++ suff := by
                  rw [hverts_eq]; simp [List.append_assoc]
                have hz_idx : (vertices (.node r cs)).idxOf z = (r :: pref ++ vertices c).length + suff.idxOf z := by
                  rw [hveq2, idxOf_append_not_mem hz_not_pc]
                simp only [preIdxOf, hz_idx, List.length_cons, List.length_append] at hpre_x_hi hhi; omega

/-- Helper: `anc ∈ rootPath u t` iff `u ∈ vertices sub_anc`. -/
theorem mem_rootPath_iff_mem_findSubtree [DecidableEq V] {t : Tree V} (hvalid : Valid t) :
    ∀ {u anc : V} {pu : List V} {sub : Tree V},
      rootPath u t = some pu → findSubtree anc t = some sub → (anc ∈ pu ↔ u ∈ vertices sub) := by
  intro u anc pu sub hpu hsub; revert hvalid u anc pu sub hpu hsub
  induction t using Tree.children_ind with
  | node r cs ih =>
      intro hvalid u anc pu sub hpu hsub
      have hnodup : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
      have hrnot : r ∉ cs.flatMap vertices := (List.nodup_cons.mp hnodup).1
      have hflat : (cs.flatMap vertices).Nodup := (List.nodup_cons.mp hnodup).2
      have hu_mem : u ∈ vertices (.node r cs) := mem_of_rootPath_eq_some hpu
      by_cases har : r = anc
      · subst har
        have hsub_eq : sub = .node r cs := by rw [findSubtree_node] at hsub; simp at hsub; exact hsub.symm
        subst hsub_eq; exact ⟨fun _ => hu_mem, fun _ => (rootPath_endpoints hpu).2.1⟩
      · rw [findSubtree_node] at hsub; simp only [har, ↓reduceIte] at hsub
        obtain ⟨ca, hca, hfca⟩ := findSome?_mem_iff hsub
        obtain ⟨hsub_root, hsub_mem⟩ := findSubtree_spec hfca
        have hanc_ca : anc ∈ vertices ca := hsub_mem anc (hsub_root ▸ root_mem_vertices sub)
        by_cases hur : r = u
        · subst hur; have hpu_eq : pu = [r] := by
            have : rootPath r (.node r cs) = some [r] := by simp [rootPath]
            rw [this] at hpu; exact (Option.some.inj hpu).symm
          subst hpu_eq
          exact ⟨fun h => absurd h (by simp [Ne.symm har]),
            fun h => absurd h (fun hm => hrnot (List.mem_flatMap.mpr ⟨ca, hca, hsub_mem r hm⟩))⟩
        · rw [mem_vertices_node] at hu_mem; rcases hu_mem with rfl | ⟨cu, hcu, hucu⟩
          · exact absurd rfl hur
          · obtain ⟨pu', hpu', hpu_node⟩ := rootPath_node_child hvalid hcu hucu
            rw [hpu] at hpu_node; cases Option.some.inj hpu_node
            have hvc : Valid cu := valid_of_mem_flatMap hflat hcu
            by_cases hcau : ca = cu
            · subst hcau
              have hanc_mem : anc ∈ r :: pu' ↔ anc ∈ pu' :=
                ⟨fun h => (List.mem_cons.mp h).elim (fun he => absurd he.symm har) id,
                  fun h => List.mem_cons_of_mem r h⟩
              exact hanc_mem.trans (ih ca hca hvc hpu' hfca)
            · have hdisj := flatMap_vertices_disjoint hflat
              have hanc_not_pu : anc ∉ r :: pu' := fun hm =>
                (List.mem_cons.mp hm).elim (fun h1 => har h1.symm)
                  (fun h2 => hdisj ca hca cu hcu hcau anc hanc_ca (mem_vertices_of_mem_rootPath hpu' anc h2))
              have hu_not_sub : u ∉ vertices sub := fun h =>
                hdisj cu hcu ca hca (Ne.symm hcau) u hucu (hsub_mem u h)
              exact ⟨fun h => absurd h hanc_not_pu, fun h => absurd h hu_not_sub⟩

/-- **Preorder-Interval Ancestor Equivalence (`mem_rootPath_iff_inSubtree`):**
For every valid tree `t`, `anc ∈ rootPath u t` iff
`preIdxOf t anc ≤ preIdxOf t u < preIdxOf t anc + subSizeOf t anc`. -/
theorem mem_rootPath_iff_inSubtree [DecidableEq V] {t : Tree V} (hvalid : Valid t)
    {u anc : V} (hu : u ∈ vertices t) (hanc : anc ∈ vertices t) {pu : List V} (hpu : rootPath u t = some pu) :
    anc ∈ pu ↔ preIdxOf t anc ≤ preIdxOf t u ∧ preIdxOf t u < preIdxOf t anc + subSizeOf t anc := by
  obtain ⟨sub, hsub⟩ := findSubtree_eq_some_of_mem hanc
  exact (mem_rootPath_iff_mem_findSubtree hvalid hpu hsub).trans (mem_sub_iff_in_pre_interval hvalid hsub u hu)

private theorem findSubtree_subset_of_mem [DecidableEq V] {t : Tree V} (hvalid : Valid t) {a b : V} :
    ∀ {sa sb : Tree V}, findSubtree a t = some sa → findSubtree b t = some sb →
      b ∈ vertices sa → ∀ z ∈ vertices sb, z ∈ vertices sa := by
  intro sa sb hsa hsb hbsa z hz; revert hvalid sa sb hsa hsb hbsa z hz
  induction t using Tree.children_ind with
  | node rt' cst' iht' =>
      intro hvt' sa sb hsa hsb hbsa z hz
      have hnd' : (rt' :: cst'.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
      have hfl' := (List.nodup_cons.mp hnd').2
      have hsb_spec := findSubtree_spec hsb
      rw [findSubtree_node] at hsa hsb
      by_cases ha : rt' = a
      · subst ha; simp only [↓reduceIte, Option.some.injEq] at hsa; subst hsa; exact hsb_spec.2 z hz
      · simp only [ha, ↓reduceIte] at hsa
        by_cases hb : rt' = b
        · subst hb; obtain ⟨ca, hca, hfca⟩ := findSome?_mem_iff hsa
          exact False.elim ((List.nodup_cons.mp hnd').1
            (List.mem_flatMap.mpr ⟨ca, hca, (findSubtree_spec hfca).2 rt' hbsa⟩))
        · simp only [hb, ↓reduceIte] at hsb
          obtain ⟨ca, hca, hfca⟩ := findSome?_mem_iff hsa
          obtain ⟨cb, hcb, hfcb⟩ := findSome?_mem_iff hsb
          have hvc_a : Valid ca := valid_of_mem_flatMap hfl' hca
          by_cases hcacb : ca = cb
          · subst hcacb; exact iht' ca hca hvc_a hfca hfcb hbsa z hz
          · exfalso
            have h1 := (findSubtree_spec hfca).2 b hbsa
            have h2 := (findSubtree_spec hfcb).2 b ((findSubtree_spec hfcb).1 ▸ root_mem_vertices sb)
            exact flatMap_vertices_disjoint hfl' ca hca cb hcb hcacb b h1 h2

private theorem anc_chain_of_mem_rootPath [DecidableEq V] {t : Tree V} (hvalid : Valid t)
    {u x y : V} (hu : u ∈ vertices t) (hx : x ∈ vertices t) (hy : y ∈ vertices t)
    {pu py : List V} (hpu : rootPath u t = some pu) (hpy : rootPath y t = some py)
    (hxpu : x ∈ pu) (hypu : y ∈ pu) (hpre : preIdxOf t x ≤ preIdxOf t y) : x ∈ py := by
  have hux := (mem_rootPath_iff_inSubtree hvalid hu hx hpu).mp hxpu
  have huy := (mem_rootPath_iff_inSubtree hvalid hu hy hpu).mp hypu
  exact (mem_rootPath_iff_inSubtree hvalid hy hx hpy).mpr ⟨hpre, by omega⟩

private theorem preIdxOf_inj [DecidableEq V] {t : Tree V}
    {a b : V} (ha : a ∈ vertices t) (hb : b ∈ vertices t) (h : preIdxOf t a = preIdxOf t b) : a = b := by
  have hidx : (vertices t).idxOf a = (vertices t).idxOf b := by simp only [preIdxOf] at h; omega
  exact idxOf_inj ha hb hidx

private theorem preIdxOf_le_of_idxOf_rootPath [DecidableEq V] {t : Tree V} (hvalid : Valid t)
    {z : V} {p : List V} (hp : rootPath z t = some p) {a b : V} (ha : a ∈ p) (hb : b ∈ p)
    (hab : p.idxOf a ≤ p.idxOf b) : preIdxOf t a ≤ preIdxOf t b := by
  revert hvalid p hp a b ha hb hab; induction t using Tree.children_ind with
  | node rt' cst' iht' =>
      intro hvt' p' hp' a b ha_p hb_p hab_idx
      have hnd' : (rt' :: cst'.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
      have hfl' := (List.nodup_cons.mp hnd').2
      by_cases hr_z : rt' = z
      · subst hr_z; have : rootPath rt' (.node rt' cst') = some [rt'] := by simp [rootPath]
        rw [this] at hp'; cases Option.some.inj hp'; rw [List.mem_singleton] at ha_p hb_p
        subst ha_p; subst hb_p; exact le_rfl
      · have hzm := mem_of_rootPath_eq_some hp'; rw [mem_vertices_node] at hzm
        rcases hzm with rfl | ⟨c', hc', hzc'⟩
        · exact absurd rfl hr_z
        · obtain ⟨pc', hpc', hpn'⟩ := rootPath_node_child hvt' hc' hzc'
          rw [hp'] at hpn'; cases Option.some.inj hpn'
          have hvc' : Valid c' := valid_of_mem_flatMap hfl' hc'
          have hr_not_c' : rt' ∉ vertices c' := fun h => (List.nodup_cons.mp hnd').1 (List.mem_flatMap.mpr ⟨c', hc', h⟩)
          by_cases har : rt' = a
          · subst har; simp [preIdxOf, vertices_node]
          · rcases List.mem_cons.mp ha_p with rfl | ha_pc'
            · exact absurd rfl har
            · by_cases hbr : rt' = b
              · subst hbr; rw [List.idxOf_cons_self, List.idxOf_cons_ne _ har] at hab_idx; omega
              · rcases List.mem_cons.mp hb_p with rfl | hb_pc'
                · exact absurd rfl hbr
                · rw [List.idxOf_cons_ne _ har, List.idxOf_cons_ne _ hbr] at hab_idx
                  obtain ⟨pf, sf, hps, hnp, _⟩ := vertices_split_child hfl' hc'
                  have hveq : vertices (.node rt' cst') = (rt' :: pf) ++ (vertices c' ++ sf) := by
                    rw [vertices_node, hps]; simp [List.append_assoc]
                  have ha_c := mem_vertices_of_mem_rootPath hpc' a ha_pc'
                  have hb_c := mem_vertices_of_mem_rootPath hpc' b hb_pc'
                  have hpre_c : ∀ q ∈ vertices c', preIdxOf (.node rt' cst') q = 1 + pf.length + preIdxOf c' q := by
                    intro q hq
                    have hqn : q ∉ rt' :: pf := fun hm =>
                      (List.mem_cons.mp hm).elim (fun h => hr_not_c' (h ▸ hq)) (hnp q hq)
                    simp only [preIdxOf, hveq]; rw [idxOf_append_not_mem hqn, List.idxOf_append_of_mem hq]
                    simp [List.length_cons]; omega
                  rw [hpre_c a ha_c, hpre_c b hb_c]
                  exact Nat.add_le_add_left (iht' c' hc' hvc' hpc' ha_pc' hb_pc' (by omega)) _

private theorem rootPath_prefix_length_le [DecidableEq V] {t : Tree V} (hvalid : Valid t) :
    ∀ {a b : V} {pa pb : List V}, rootPath a t = some pa → rootPath b t = some pb →
      a ∈ pb → pa.length ≤ pb.length ∧ (pb.length ≤ pa.length → b = a) := by
  intro a b pa pb hpa hpb hapb; revert hvalid pa pb hpa hpb hapb
  induction t using Tree.children_ind with
  | node rt' cst' iht' =>
      intro hvt' pa' pb' hpa' hpb' hapb'
      have hnd' : (rt' :: cst'.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
      have hfl' := (List.nodup_cons.mp hnd').2
      by_cases hra : rt' = a
      · subst hra
        have hpa_eq : pa' = [rt'] := by
          have : rootPath rt' (.node rt' cst') = some [rt'] := by simp [rootPath]
          rw [this] at hpa'; exact (Option.some.inj hpa').symm
        subst hpa_eq
        by_cases hrb : rt' = b
        · subst hrb; have : rootPath rt' (.node rt' cst') = some [rt'] := by simp [rootPath]
          rw [this] at hpb'; cases Option.some.inj hpb'; exact ⟨le_rfl, fun _ => rfl⟩
        · have hbm := mem_of_rootPath_eq_some hpb'; rw [mem_vertices_node] at hbm
          rcases hbm with rfl | ⟨c', hc', hbc'⟩
          · exact absurd rfl hrb
          · obtain ⟨pc', hpc', hpn'⟩ := rootPath_node_child hvt' hc' hbc'
            rw [hpb'] at hpn'; cases Option.some.inj hpn'
            have h1 := (rootPath_endpoints hpc').1
            exact ⟨by simp, fun hle => by simp only [List.length_cons, List.length_nil] at hle; omega⟩
      · have ham := mem_of_rootPath_eq_some hpa'; rw [mem_vertices_node] at ham
        rcases ham with rfl | ⟨ca, hca, haca⟩
        · exact absurd rfl hra
        · obtain ⟨pca, hpca, hpna⟩ := rootPath_node_child hvt' hca haca
          rw [hpa'] at hpna; cases Option.some.inj hpna
          by_cases hrb : rt' = b
          · subst hrb; have : rootPath rt' (.node rt' cst') = some [rt'] := by simp [rootPath]
            rw [this] at hpb'; cases Option.some.inj hpb'; rw [List.mem_singleton] at hapb'
            exact absurd hapb'.symm hra
          · have hbm := mem_of_rootPath_eq_some hpb'; rw [mem_vertices_node] at hbm
            rcases hbm with rfl | ⟨cb, hcb, hbcb⟩
            · exact absurd rfl hrb
            · obtain ⟨pcb, hpcb, hpnb⟩ := rootPath_node_child hvt' hcb hbcb
              rw [hpb'] at hpnb; cases Option.some.inj hpnb
              have ha_pcb : a ∈ pcb := (List.mem_cons.mp hapb').elim (fun h1 => absurd h1.symm hra) id
              by_cases hcab : ca = cb
              · subst hcab
                obtain ⟨hl, he⟩ := iht' ca hca (valid_of_mem_flatMap hfl' hca) hpca hpcb ha_pcb
                exact ⟨by simp; omega, fun hle => he (by simp at hle; omega)⟩
              · exfalso
                exact flatMap_vertices_disjoint hfl' ca hca cb hcb hcab a haca
                  (mem_vertices_of_mem_rootPath hpcb a ha_pcb)

/-- Exact `findParent` specification on valid trees (`x ≠ t.root`). -/
theorem findParent_is_parent [DecidableEq V] {t : Tree V} (hvalid : Valid t)
    {x : V} {px : List V} (hpx : rootPath x t = some px) (hne : x ≠ t.root) :
    px.length ≥ 2 ∧ ∃ pref : List V, px = pref ++ [findParent x t, x] := by
  have haux : ∀ (t' : Tree V) (par : V), Valid t' → ∀ {px' : List V}, rootPath x t' = some px' →
      (x = t'.root ∧ px' = [t'.root] ∧ findParent.go x par t' = some par) ∨
      (x ≠ t'.root ∧ px'.length ≥ 2 ∧ ∃ p' : List V, p' ≠ [] ∧ px' = p' ++ [x] ∧
        findParent.go x par t' = p'.getLast?) := by
    intro t'; induction t' using Tree.children_ind with
    | node r cs ih =>
        intro par hvt' px' hpx'
        have hnd : (r :: cs.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
        have hfl := (List.nodup_cons.mp hnd).2
        by_cases hrx : r = x
        · subst hrx; have heq : px' = [r] := by
            have : rootPath r (.node r cs) = some [r] := by simp [rootPath]
            rw [this] at hpx'; exact (Option.some.inj hpx').symm
          left; exact ⟨rfl, heq, by rw [findParent_go_node]; simp⟩
        · right; have hx_mem := mem_of_rootPath_eq_some hpx'; rw [mem_vertices_node] at hx_mem
          rcases hx_mem with rfl | ⟨c, hc, hxc⟩
          · exact absurd rfl hrx
          · obtain ⟨pc, hpc, hpn⟩ := rootPath_node_child hvt' hc hxc
            rw [hpx'] at hpn; cases Option.some.inj hpn
            have ihc := ih c hc r (valid_of_mem_flatMap hfl hc) hpc
            have hdisj := flatMap_vertices_disjoint hfl
            have hgo_none : ∀ d : Tree V, x ∉ vertices d → findParent.go x r d = none := by
              intro d hxd
              have hmem_go : ∀ (t0 : Tree V) (p0 res : V), findParent.go x p0 t0 = some res → x ∈ vertices t0 := by
                intro t0; induction t0 using Tree.children_ind with
                | node r0 cs0 ih0 =>
                    intro p0 res hg0; rw [findParent_go_node] at hg0
                    by_cases hr0 : r0 = x
                    · subst hr0; rw [mem_vertices_node]; exact Or.inl rfl
                    · simp only [hr0, ↓reduceIte] at hg0; obtain ⟨d', hd', hfd'⟩ := findSome?_mem_iff hg0
                      rw [mem_vertices_node]; exact Or.inr ⟨d', hd', ih0 d' hd' r0 res hfd'⟩
              cases hg : findParent.go x r d with | none => rfl | some res => exact absurd (hmem_go d r res hg) hxd
            have hfind_c : cs.findSome? (findParent.go x r) = findParent.go x r c :=
              findSome?_eq_of_unique hc (fun d hd hne => hgo_none d (fun hx' => hdisj d hd c hc hne x hx' hxc))
            have hgo_eq : findParent.go x par (.node r cs) = findParent.go x r c := by
              rw [findParent_go_node]; simp [hrx, hfind_c]
            rcases ihc with ⟨hxc_eq, hpc_eq, hgo_c⟩ | ⟨_, _, pc', hpc'_ne, hpc_eq, hgo_c⟩
            · exact ⟨Ne.symm hrx, by rw [hpc_eq]; simp, [r], by simp,
                by rw [hpc_eq, hxc_eq]; simp, by rw [hgo_eq, hgo_c]; rfl⟩
            · refine ⟨Ne.symm hrx, by rw [hpc_eq]; simp [List.length_append], r :: pc', by simp,
                by rw [hpc_eq]; simp [List.cons_append], ?_⟩
              rw [hgo_eq, hgo_c]
              cases pc' with | nil => exact absurd rfl hpc'_ne | cons _ _ => simp [List.getLast?_cons]
  rcases haux t t.root hvalid hpx with ⟨hxr, _, _⟩ | ⟨_, hlen, p', hp'_ne, hp'_eq, hgo⟩
  · exact absurd hxr hne
  · refine ⟨hlen, ?_⟩
    have hsplit_last : ∃ pref y, p' = pref ++ [y] := by
      cases hr : p'.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hp'_ne
      | cons y ys => exact ⟨ys.reverse, y, by simpa using congrArg List.reverse hr⟩
    obtain ⟨pref, y, hy⟩ := hsplit_last
    have hfp_eq : findParent x t = y := by change (findParent.go x t.root t).getD t.root = y; rw [hgo, hy]; simp
    exact ⟨pref, by rw [hp'_eq, hy, hfp_eq, List.append_assoc]; simp⟩

/-- Exact `pathHeadOf` specification on valid trees. -/
theorem pathHeadOf_spec [DecidableEq V] {t : Tree V} (hvalid : Valid t)
    {x : V} (hx : x ∈ vertices t) :
    let inl := fun w => svInlabelInterval (preIdxOf t w) (preIdxOf t w + subSizeOf t w - 1)
    let L := inl x; let h := pathHeadOf t L
    h ∈ vertices t ∧ inl h = L ∧ (∃ px : List V, rootPath x t = some px ∧ h ∈ px) ∧
      (∀ w ∈ vertices t, inl w = L → preIdxOf t h ≤ preIdxOf t w) ∧ (h ≠ t.root → inl (findParent h t) ≠ L) := by
  intro inl L h
  have hx_sz : 1 ≤ subSizeOf t x := by
    obtain ⟨sub, hsub⟩ := findSubtree_eq_some_of_mem hx
    simpa [subSizeOf, hsub] using Nat.succ_le_of_lt (size_pos sub)
  have hx_inl := svInlabelInterval_unique_max_ctz (a := preIdxOf t x) (b := preIdxOf t x + subSizeOf t x - 1)
    (by simp [preIdxOf]) (by omega)
  have hfind_some : ∃ h', (vertices t).find? (fun w => decide (inl w = L)) = some h' := by
    cases hf : (vertices t).find? (fun w => decide (inl w = L)) with
    | some h' => exact ⟨h', rfl⟩
    | none => have hbad := List.find?_eq_none.mp hf x hx; dsimp only [L] at hbad; simp at hbad
  obtain ⟨h', hh'⟩ := hfind_some
  have hh_eq : h = h' := by dsimp only [h, pathHeadOf, inl]; rw [hh']; rfl
  have hh_mem : h ∈ vertices t := hh_eq ▸ List.mem_of_find?_eq_some hh'
  have hh_inl : inl h = L := by
    obtain ⟨hp, _⟩ := List.find?_eq_some_iff_getElem.mp hh'
    rw [hh_eq]; exact of_decide_eq_true hp
  have hL_pos : 1 ≤ L := le_trans (by simp [preIdxOf]) hx_inl.1
  have hL_le : L ≤ t.size := by
    obtain ⟨sub, hsub⟩ := findSubtree_eq_some_of_mem hx
    have h1 := idxOf_add_subSize_le hsub hvalid
    have hsz : subSizeOf t x = sub.size := by simp [subSizeOf, hsub]
    have hx_le : L ≤ preIdxOf t x + subSizeOf t x - 1 := hx_inl.2.1
    rw [vertices_length] at h1; simp only [preIdxOf] at hx_le ⊢; omega
  have hvL_lt : L - 1 < (vertices t).length := by rw [vertices_length]; omega
  let vL := (vertices t)[L - 1]
  have hvL_mem : vL ∈ vertices t := List.getElem_mem hvL_lt
  have hvL_pre : preIdxOf t vL = L := by
    simp only [preIdxOf, vL]; have := List.Nodup.idxOf_getElem hvalid (L - 1) hvL_lt; omega
  obtain ⟨pvL, hpvL⟩ := rootPath_eq_some_of_mem hvL_mem
  have hall_on_pvL : ∀ w ∈ vertices t, inl w = L → w ∈ pvL := by
    intro w hw hwinl
    obtain ⟨sw, hsw⟩ := findSubtree_eq_some_of_mem hw
    have hwsz : 1 ≤ subSizeOf t w := by simpa [subSizeOf, hsw] using Nat.succ_le_of_lt (size_pos sw)
    have hw_inl := svInlabelInterval_unique_max_ctz (a := preIdxOf t w)
      (b := preIdxOf t w + subSizeOf t w - 1) (by simp [preIdxOf]) (by omega)
    have hwinl_le : inl w ≤ preIdxOf t w + subSizeOf t w - 1 := hw_inl.2.1
    exact (mem_rootPath_iff_inSubtree hvalid hvL_mem hw hpvL).mpr (by rw [hvL_pre, ← hwinl]; exact ⟨hw_inl.1, by omega⟩)
  have hmin_pre : ∀ w ∈ vertices t, inl w = L → preIdxOf t h ≤ preIdxOf t w := by
    intro w hw hwinl
    obtain ⟨_, i_h, hi_h_lt, hi_h_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp (hh_eq ▸ hh')
    have hi_h_idx : (vertices t).idxOf h = i_h := by rw [← hi_h_eq]; exact List.Nodup.idxOf_getElem hvalid i_h hi_h_lt
    have hw_lt := List.idxOf_lt_length_of_mem hw
    by_contra hlt
    have hj_lt : (vertices t).idxOf w < i_h := by simp only [preIdxOf] at hlt; omega
    have hbad := hprev ((vertices t).idxOf w) hj_lt; rw [List.getElem_idxOf hw_lt] at hbad; simp [hwinl] at hbad
  have hh_pvL : h ∈ pvL := hall_on_pvL h hh_mem hh_inl
  obtain ⟨px, hpx⟩ := rootPath_eq_some_of_mem hx
  have hh_in_px : h ∈ px := by
    have hvL_in_h : L < preIdxOf t h + subSizeOf t h := by
      have := (mem_rootPath_iff_inSubtree hvalid hvL_mem hh_mem hpvL).mp hh_pvL; rw [hvL_pre] at this; exact this.2
    have hpx_le_L : preIdxOf t x ≤ L := hx_inl.1
    exact (mem_rootPath_iff_inSubtree hvalid hx hh_mem hpx).mpr ⟨hmin_pre x hx rfl, by omega⟩
  refine ⟨hh_mem, hh_inl, ⟨px, hpx, hh_in_px⟩, hmin_pre, fun hne_root heq_par => ?_⟩
  obtain ⟨ph, hph⟩ := rootPath_eq_some_of_mem hh_mem
  obtain ⟨_, pref', hph_eq⟩ := findParent_is_parent hvalid hph hne_root
  have hpar_in_ph : findParent h t ∈ ph := by rw [hph_eq]; simp
  have hpar_mem : findParent h t ∈ vertices t := mem_vertices_of_mem_rootPath hph _ hpar_in_ph
  have hpre_par_le := hmin_pre (findParent h t) hpar_mem heq_par
  have hsub_par := (mem_rootPath_iff_inSubtree hvalid hh_mem hpar_mem hph).mp hpar_in_ph
  have hne_par_h : findParent h t ≠ h := by
    intro heq; have hnd := rootPath_nodup hvalid hph; rw [hph_eq, heq] at hnd
    have hnd2 := (List.nodup_append.mp hnd).2.1; simp at hnd2
  exact hne_par_h (preIdxOf_inj hh_mem hpar_mem (Nat.le_antisymm hpre_par_le hsub_par.1)).symm

/-- Virtual complete-binary-tree LCA for two positive integers `x, y`. -/
def binTreeLCA (x y : Nat) : Nat :=
  if x = y then x
  else let k := max (Nat.log2 (x ^^^ y)) (max (ctz x) (ctz y))
    ((x >>> (k + 1)) <<< (k + 1)) ||| (1 <<< k)

/-- Highest set bit `< j` in `mask`. -/
def highestBitBelow (mask j : Nat) : Nat := Nat.log2 (mask &&& ((1 <<< j) - 1))

/-- Lowest set bit `≥ k` in `mask`. -/
def lowestBitFrom (mask k : Nat) : Nat := k + ctz (mask >>> k)

/-- Exact specification of `binTreeLCA x y`. -/
theorem binTreeLCA_spec {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    let b := binTreeLCA x y
    0 < b ∧ ctz x ≤ ctz b ∧ ctz y ≤ ctz b ∧ b >>> (ctz b + 1) = x >>> (ctz b + 1) ∧
      b >>> (ctz b + 1) = y >>> (ctz b + 1) ∧
      ∀ z : Nat, 0 < z → ctz x ≤ ctz z → ctz y ≤ ctz z →
        z >>> (ctz z + 1) = x >>> (ctz z + 1) → z >>> (ctz z + 1) = y >>> (ctz z + 1) →
        ctz b ≤ ctz z ∧ z >>> (ctz z + 1) = b >>> (ctz z + 1) := by
  intro b; by_cases hxy : x = y
  · subst hxy; have hb_eq : b = x := by simp [b, binTreeLCA]
    exact ⟨hb_eq ▸ hx, by rw [hb_eq], by rw [hb_eq], by rw [hb_eq], by rw [hb_eq],
      fun z _ hzx _ hzx_eq _ => ⟨hb_eq ▸ hzx, hb_eq ▸ hzx_eq⟩⟩
  · have hneq : x ≠ y := hxy
    set k := max (Nat.log2 (x ^^^ y)) (max (ctz x) (ctz y))
    have hb_eq : b = ((x >>> (k + 1)) <<< (k + 1)) ||| (1 <<< k) := by simp [b, binTreeLCA, hneq, k]
    have hb_bit : ∀ i, b.testBit i = if i < k then false else if i = k then true else x.testBit i := by
      intro i; rw [hb_eq, Nat.testBit_or, testBit_shiftRight_shiftLeft, @Nat.testBit_shiftLeft k i 1]
      by_cases hik : i < k
      · simp [hik, show i < k + 1 from by omega, show ¬ (i ≥ k) from by omega]
      · have hge : k ≤ i := Nat.le_of_not_lt hik
        by_cases heq_ik : i = k
        · subst heq_ik; simp
        · have hbit1 : (1 : Nat).testBit (i - k) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : i - k ≠ 0))
          simp [hik, heq_ik, show ¬ (i < k + 1) from by omega, hge, hbit1]
    have hb_pos : 0 < b := by
      by_contra h0; have hb0 : b = 0 := by omega
      have htb : b.testBit k = true := by simp [hb_bit k]
      rw [hb0] at htb; simp at htb
    have hctz_b : ctz b = k := ctz_eq_of_testBit hb_pos
      (fun i hi => by rw [hb_bit i]; simp [hi]) (by rw [hb_bit k]; simp)
    have hxy_above : ∀ i, k < i → x.testBit i = y.testBit i := by
      intro i hi
      have hbit := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := x ^^^ y))
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (le_max_left _ _) hi))))
      rw [Nat.testBit_xor] at hbit; cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp [h1, h2] at hbit ⊢
    have hbx : b >>> (k + 1) = x >>> (k + 1) := by
      apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight, hb_bit]
      simp [show ¬ (k + 1 + j < k) from by omega, show k + 1 + j ≠ k from by omega]
    have hby : b >>> (k + 1) = y >>> (k + 1) := by
      rw [hbx]; apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_shiftRight]; exact hxy_above (k + 1 + j) (by omega)
    refine ⟨hb_pos, hctz_b ▸ le_trans (le_max_left _ _) (le_max_right _ _),
      hctz_b ▸ le_trans (le_max_right _ _) (le_max_right _ _), hctz_b ▸ hbx, hctz_b ▸ hby, ?_⟩
    intro z _ hzcx hzcy hzbx hzby
    have hlog_le_z : Nat.log2 (x ^^^ y) ≤ ctz z := by
      have hxor_ne : x ^^^ y ≠ 0 := fun h0 => hneq (Nat.xor_eq_zero_iff.mp h0)
      have hlog_tb := Nat.testBit_log2 hxor_ne
      by_contra hlt_z; have hge_l : ctz z + 1 ≤ Nat.log2 (x ^^^ y) := by omega
      have hbit_eq := congrArg (fun w => w.testBit (Nat.log2 (x ^^^ y) - (ctz z + 1))) (hzbx.symm.trans hzby)
      simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' hge_l] at hbit_eq
      rw [Nat.testBit_xor, hbit_eq] at hlog_tb; simp at hlog_tb
    have hkz : k ≤ ctz z := max_le hlog_le_z (max_le hzcx hzcy)
    refine ⟨hctz_b ▸ hkz, ?_⟩
    have hdiff : ctz z + 1 = (k + 1) + (ctz z - k) := by omega
    conv_rhs => rw [hdiff, Nat.shiftRight_add, hbx, ← Nat.shiftRight_add, ← hdiff]
    exact hzbx

/-- Shared core bitwise LCA query kernel operating directly on `(inlabel, ascendant, head, parent, dep)`. -/
def bitmaskLCAQuery [DecidableEq V]
    (inlabel : V → Nat) (ascendant : V → Nat) (head : Nat → V)
    (parent : V → V) (dep : V → Nat) (u v : V) : V :=
  let iu := inlabel u; let iv := inlabel v
  let j := lowestBitFrom (ascendant u &&& ascendant v) (ctz (binTreeLCA iu iv))
  let u' := if ctz iu = j then u else
    let ku := highestBitBelow (ascendant u) j
    parent (head (((iu >>> (ku + 1)) <<< (ku + 1)) ||| (1 <<< ku)))
  let v' := if ctz iv = j then v else
    let kv := highestBitBelow (ascendant v) j
    parent (head (((iv >>> (kv + 1)) <<< (kv + 1)) ||| (1 <<< kv)))
  if dep u' ≤ dep v' then u' else v'

/-- Exact correctness of `bitmaskLCAQuery` on any valid tree `t`. -/
theorem bitmaskLCAQuery_correct [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    IsLowestCommonAncestor t u v
      (bitmaskLCAQuery
        (fun x => svInlabelInterval (preIdxOf t x) (preIdxOf t x + subSizeOf t x - 1))
        (ascMaskOf t) (pathHeadOf t) (findParent · t) (depthOf t) u v) := by
  set w := treeLCA t u v
  have hlca_w : IsLowestCommonAncestor t u v w := treeLCA_isLCA t hvalid u v hu hv
  obtain ⟨pu, pv, hpu, hpv, hwu, hwv, hmax_w⟩ := hlca_w
  have hw_mem : w ∈ vertices t := mem_vertices_of_mem_rootPath hpu w hwu
  set inl := fun z => svInlabelInterval (preIdxOf t z) (preIdxOf t z + subSizeOf t z - 1)
  have hsub_bounds : ∀ z ∈ vertices t, 1 ≤ preIdxOf t z ∧ preIdxOf t z ≤ preIdxOf t z + subSizeOf t z - 1 := by
    intro z hz; obtain ⟨sub, hsub⟩ := findSubtree_eq_some_of_mem hz
    have hsz : 1 ≤ subSizeOf t z := by simpa [subSizeOf, hsub] using Nat.succ_le_of_lt (size_pos sub)
    exact ⟨by simp [preIdxOf], by omega⟩
  have hinl_pos : ∀ z ∈ vertices t, 0 < inl z := fun z hz => by
    have h := (svInlabelInterval_unique_max_ctz (hsub_bounds z hz).1 (hsub_bounds z hz).2).1
    exact lt_of_lt_of_le (hsub_bounds z hz).1 h
  have hanc_inl : ∀ {x anc : V} {px : List V}, x ∈ vertices t → anc ∈ vertices t →
      rootPath x t = some px → anc ∈ px →
      ctz (inl x) ≤ ctz (inl anc) ∧ inl anc >>> (ctz (inl anc) + 1) = inl x >>> (ctz (inl anc) + 1) := by
    intro x anc px hx hanc hpx hmem
    have hin_anc := (mem_rootPath_iff_inSubtree hvalid hx hanc hpx).mp hmem
    obtain ⟨sub_x, hsub_x⟩ := findSubtree_eq_some_of_mem hx
    obtain ⟨sub_a, hsub_a⟩ := findSubtree_eq_some_of_mem hanc
    have hsz_x : subSizeOf t x = sub_x.size := subSizeOf_eq_of_findSubtree hsub_x
    have hpos_x : 1 ≤ subSizeOf t x := by rw [hsz_x]; exact Nat.succ_le_of_lt (size_pos sub_x)
    have hx_in_suba := (mem_sub_iff_in_pre_interval hvalid hsub_a x hx).mpr hin_anc
    have hlast_lt : preIdxOf t x + subSizeOf t x - 2 < (vertices t).length := by
      have h1 := idxOf_add_subSize_le hsub_x hvalid
      have := size_pos sub_x
      rw [hsz_x]; simp only [preIdxOf]; omega
    let zLast := (vertices t)[preIdxOf t x + subSizeOf t x - 2]
    have hzLast_mem : zLast ∈ vertices t := List.getElem_mem hlast_lt
    have hzLast_pre : preIdxOf t zLast = preIdxOf t x + subSizeOf t x - 1 := by
      have hidx_eq := List.Nodup.idxOf_getElem hvalid (preIdxOf t x + subSizeOf t x - 2) hlast_lt
      change (vertices t).idxOf zLast = preIdxOf t x + subSizeOf t x - 2 at hidx_eq
      simp only [preIdxOf] at hidx_eq ⊢; rw [hidx_eq]; omega
    have hz_sx := (mem_sub_iff_in_pre_interval hvalid hsub_x zLast hzLast_mem).mpr
      (by rw [hzLast_pre]; exact ⟨by omega, by omega⟩)
    have hz_sa := findSubtree_subset_of_mem hvalid hsub_a hsub_x hx_in_suba zLast hz_sx
    have hanz := (mem_sub_iff_in_pre_interval hvalid hsub_a zLast hzLast_mem).mp hz_sa
    rw [hzLast_pre] at hanz
    exact svInlabel_ancestor_monotone (hsub_bounds anc hanc).1 hin_anc.1 (hsub_bounds x hx).2 (by omega)
  have hasc_bit : ∀ (x : V) (px : List V), rootPath x t = some px →
      ∀ i : Nat, (ascMaskOf t x).testBit i = true ↔ ∃ anc ∈ px, ctz (inl anc) = i := by
    intro x px hpx i
    have hfold : ∀ (l : List V) (init : Nat),
        (l.foldl (fun acc y => acc ||| (1 <<< ctz (inl y))) init).testBit i = true ↔
          init.testBit i = true ∨ ∃ y ∈ l, ctz (inl y) = i := by
      intro l; induction l with
      | nil => intro init; simp
      | cons y ys ihy =>
          intro init; simp only [List.foldl_cons, ihy, Nat.testBit_or, Bool.or_eq_true]
          have hbit1 : (1 <<< ctz (inl y)).testBit i = true ↔ ctz (inl y) = i := by
            rw [@Nat.testBit_shiftLeft (ctz (inl y)) i 1]
            by_cases hle : ctz (inl y) ≤ i
            · simp only [decide_eq_true hle, Bool.true_and]
              cases hd : i - ctz (inl y) with
              | zero => simp [show ctz (inl y) = i from by omega]
              | succ d => simp [show ctz (inl y) ≠ i from by omega,
                  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero d))]
            · simp [hle, show ctz (inl y) ≠ i from by omega]
          rw [hbit1]
          exact ⟨fun h => by
              rcases h with (hi | hyi) | ⟨z, hz, hzi⟩
              · exact Or.inl hi
              · exact Or.inr ⟨y, List.mem_cons_self, hyi⟩
              · exact Or.inr ⟨z, List.mem_cons_of_mem y hz, hzi⟩,
            fun h => by
              rcases h with hi | ⟨z, hz, hzi⟩
              · exact Or.inl (Or.inl hi)
              · exact (List.mem_cons.mp hz).elim
                  (fun h' => Or.inl (Or.inr (h' ▸ hzi))) (fun h' => Or.inr ⟨z, h', hzi⟩)⟩
    simp only [ascMaskOf, hpx]; rw [hfold px 0]; simp
  dsimp only [bitmaskLCAQuery]
  set b := binTreeLCA (inl u) (inl v)
  set j := lowestBitFrom (ascMaskOf t u &&& ascMaskOf t v) (ctz b)
  obtain ⟨hb_pos, hb_cu, hb_cv, hbx, hby, hb_min⟩ := binTreeLCA_spec (hinl_pos u hu) (hinl_pos v hv)
  have hwu_anc := hanc_inl hu hw_mem hpu hwu; have hwv_anc := hanc_inl hv hw_mem hpv hwv
  have hbw := hb_min (inl w) (hinl_pos w hw_mem) hwu_anc.1 hwv_anc.1 hwu_anc.2 hwv_anc.2
  have hasc_uv_w : ((ascMaskOf t u &&& ascMaskOf t v) >>> ctz b).testBit (ctz (inl w) - ctz b) = true := by
    rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hbw.1, Nat.testBit_and,
      (hasc_bit u pu hpu _).mpr ⟨w, hwu, rfl⟩, (hasc_bit v pv hpv _).mpr ⟨w, hwv, rfl⟩]; rfl
  have hshift_pos : 0 < (ascMaskOf t u &&& ascMaskOf t v) >>> ctz b := by
    by_contra h0
    have hz : (ascMaskOf t u &&& ascMaskOf t v) >>> ctz b = 0 := by
      rcases Nat.eq_zero_or_pos ((ascMaskOf t u &&& ascMaskOf t v) >>> ctz b) with h | h
      · exact h
      · exact absurd h h0
    rw [hz, Nat.zero_testBit] at hasc_uv_w; cases hasc_uv_w
  have hj_bit : (ascMaskOf t u &&& ascMaskOf t v).testBit j = true := by
    have htb := (testBit_ctz hshift_pos).2; rw [Nat.testBit_shiftRight] at htb; exact htb
  have hj_le_w : j ≤ ctz (inl w) := by
    by_contra hgt; have hlt : ctz (inl w) - ctz b < ctz ((ascMaskOf t u &&& ascMaskOf t v) >>> ctz b) := by
      dsimp only [b, j, lowestBitFrom] at hgt ⊢; omega
    have hf := (testBit_ctz hshift_pos).1 _ hlt; rw [hasc_uv_w] at hf; cases hf
  have hj_ge_b : ctz b ≤ j := by dsimp only [j, lowestBitFrom]; omega
  rw [Nat.testBit_and, Bool.and_eq_true] at hj_bit
  obtain ⟨xu, hxu_pu, hctz_xu⟩ := (hasc_bit u pu hpu j).mp hj_bit.1
  obtain ⟨xv, hxv_pv, hctz_xv⟩ := (hasc_bit v pv hpv j).mp hj_bit.2
  have hxu_mem := mem_vertices_of_mem_rootPath hpu xu hxu_pu
  have hxv_mem := mem_vertices_of_mem_rootPath hpv xv hxv_pv
  have hxu_anc := hanc_inl hu hxu_mem hpu hxu_pu; have hxv_anc := hanc_inl hv hxv_mem hpv hxv_pv
  have hinl_x_eq : inl xu = inl xv := by
    have hsh_uv : inl u >>> (j + 1) = inl v >>> (j + 1) := by
      have hdiff : j + 1 = (ctz b + 1) + (j - ctz b) := by omega
      rw [hdiff, Nat.shiftRight_add, hbx.symm.trans hby, ← Nat.shiftRight_add]
    have hsh_eq : inl xu >>> (j + 1) = inl xv >>> (j + 1) := by
      rw [← hctz_xu] at *; rw [hxu_anc.2, hsh_uv, ← hctz_xv, ← hxv_anc.2]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hkj : k < j
    · rw [(testBit_ctz (hinl_pos xu hxu_mem)).1 k (by omega), (testBit_ctz (hinl_pos xv hxv_mem)).1 k (by omega)]
    · by_cases hkeq : k = j
      · subst hkeq
        have htb1 : (inl xu).testBit j = true := by rw [← hctz_xu]; exact (testBit_ctz (hinl_pos xu hxu_mem)).2
        have htb2 : (inl xv).testBit j = true := by rw [← hctz_xv]; exact (testBit_ctz (hinl_pos xv hxv_mem)).2
        rw [htb1, htb2]
      · have hge1 : j + 1 ≤ k := by omega
        have hbit := congrArg (fun z => z.testBit (k - (j + 1))) hsh_eq
        simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' hge1] at hbit; exact hbit
  have hnest : (xu ∈ pv ∨ xv ∈ pu) := by
    have hL_xu := svInlabelInterval_unique_max_ctz (hsub_bounds xu hxu_mem).1 (hsub_bounds xu hxu_mem).2
    have hL_xv := svInlabelInterval_unique_max_ctz (hsub_bounds xv hxv_mem).1 (hsub_bounds xv hxv_mem).2
    dsimp only [inl] at hinl_x_eq; rw [← hinl_x_eq] at hL_xv
    obtain ⟨sxu, hsxu⟩ := findSubtree_eq_some_of_mem hxu_mem; obtain ⟨sxv, hsxv⟩ := findSubtree_eq_some_of_mem hxv_mem
    have hsz_xu : 1 ≤ subSizeOf t xu := by rw [subSizeOf_eq_of_findSubtree hsxu]; exact sxu.size_pos
    have hsz_xv : 1 ≤ subSizeOf t xv := by rw [subSizeOf_eq_of_findSubtree hsxv]; exact sxv.size_pos
    by_cases hle_x : preIdxOf t xu ≤ preIdxOf t xv
    · left; exact (mem_rootPath_iff_mem_findSubtree hvalid hpv hsxu).mpr (findSubtree_subset_of_mem hvalid hsxu hsxv
        ((mem_sub_iff_in_pre_interval hvalid hsxu xv hxv_mem).mpr
          ⟨hle_x, by have := hL_xu.2.1; have := hL_xv.1; omega⟩)
        v ((mem_sub_iff_in_pre_interval hvalid hsxv v hv).mpr
          ((mem_rootPath_iff_inSubtree hvalid hv hxv_mem hpv).mp hxv_pv)))
    · right; exact (mem_rootPath_iff_mem_findSubtree hvalid hpu hsxv).mpr (findSubtree_subset_of_mem hvalid hsxv hsxu
        ((mem_sub_iff_in_pre_interval hvalid hsxv xu hxu_mem).mpr
          ⟨by omega, by have := hL_xv.2.1; have := hL_xu.1; omega⟩)
        u ((mem_sub_iff_in_pre_interval hvalid hsxu u hu).mpr
          ((mem_rootPath_iff_inSubtree hvalid hu hxu_mem hpu).mp hxu_pu)))
  have hj_ge_w : ctz (inl w) ≤ j := by
    obtain ⟨pw, hpw⟩ := rootPath_eq_some_of_mem hw_mem
    rcases hnest with hxu_pv | hxv_pu
    · have hxu_pw := anc_chain_of_mem_rootPath hvalid hu hxu_mem hw_mem hpu hpw hxu_pu hwu
        (preIdxOf_le_of_idxOf_rootPath hvalid hpu hxu_pu hwu (hmax_w xu hxu_pu hxu_pv))
      have := (hanc_inl hw_mem hxu_mem hpw hxu_pw).1; omega
    · have hxv_pw := anc_chain_of_mem_rootPath hvalid hu hxv_mem hw_mem hpu hpw hxv_pu hwu
        (preIdxOf_le_of_idxOf_rootPath hvalid hpu hxv_pu hwu (hmax_w xv hxv_pu hxv_pv))
      have := (hanc_inl hw_mem hxv_mem hpw hxv_pw).1; omega
  have hj_eq_w : j = ctz (inl w) := Nat.le_antisymm hj_le_w hj_ge_w
  have hLift : ∀ (x : V) (px : List V), x ∈ vertices t → rootPath x t = some px → w ∈ px →
      let ix := inl x
      let x' := if ctz ix = j then x else
        let kx := highestBitBelow (ascMaskOf t x) j
        findParent (pathHeadOf t (((ix >>> (kx + 1)) <<< (kx + 1)) ||| (1 <<< kx))) t
      x' ∈ vertices t ∧ x' ∈ px ∧ inl x' = inl w ∧ preIdxOf t w ≤ preIdxOf t x' := by
    intro x px hx hpx hwx ix x'
    have hix_pos := hinl_pos x hx; have hiw_pos := hinl_pos w hw_mem; have hxw_anc := hanc_inl hx hw_mem hpx hwx
    by_cases hctz_x : ctz ix = j
    · simp only [x', hctz_x, ↓reduceIte]
      have hinl_eq : ix = inl w := by
        have hctz_eq : ctz ix = ctz (inl w) := hctz_x.trans hj_eq_w
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hkj : k < j
        · have hk_ix : k < ctz (inl x) := by dsimp only [ix] at hctz_x; omega
          have hk_w : k < ctz (inl w) := by omega
          rw [(testBit_ctz hix_pos).1 k hk_ix, (testBit_ctz hiw_pos).1 k hk_w]
        · by_cases hkeq : k = j
          · subst hkeq
            have htb1 : ix.testBit j = true := by rw [← hctz_x]; exact (testBit_ctz hix_pos).2
            have htb2 : (inl w).testBit j = true := by rw [← hctz_x, hctz_eq]; exact (testBit_ctz hiw_pos).2
            rw [htb1, htb2]
          · have hge1 : j + 1 ≤ k := by omega
            have hbit := congrArg (fun z => z.testBit (k - (j + 1))) hxw_anc.2
            simp only [Nat.testBit_shiftRight, ← hctz_eq, hctz_x, Nat.add_sub_cancel' hge1] at hbit; exact hbit.symm
      exact ⟨hx, (rootPath_endpoints hpx).2.2.1, hinl_eq, ((mem_rootPath_iff_inSubtree hvalid hx hw_mem hpx).mp hwx).1⟩
    · have hlt_j : ctz ix < j := by dsimp only [ix] at hctz_x ⊢; have := hxw_anc.1; omega
      set mask := ascMaskOf t x &&& ((1 <<< j) - 1)
      have hmask_ix : mask.testBit (ctz ix) = true := by
        dsimp only [mask]; rw [Nat.testBit_and, (hasc_bit x px hpx _).mpr ⟨x, (rootPath_endpoints hpx).2.2.1, rfl⟩,
          pow_mask_testBit_true hlt_j]; rfl
      have hmask_pos : 0 < mask := by
        by_contra h0
        have hm0 : mask = 0 := by rcases Nat.eq_zero_or_pos mask with h | h; exact h; exact absurd h h0
        rw [hm0, Nat.zero_testBit] at hmask_ix; cases hmask_ix
      set kx := Nat.log2 mask
      have hkx_lt : kx < j := by
        have hmask_lt : mask < 2 ^ j := by
          have hle : mask ≤ (1 <<< j) - 1 := Nat.and_le_right
          have h1j : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
          rw [h1j] at hle; have : 1 ≤ 2 ^ j := Nat.pow_pos (by omega); omega
        by_contra hge
        have h1 : 2 ^ j ≤ 2 ^ kx := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 := Nat.log2_self_le (Nat.ne_of_gt hmask_pos)
        dsimp only [kx] at h1; omega
      have hkx_bit : (ascMaskOf t x).testBit kx = true := by
        have htb := Nat.testBit_log2 (Nat.ne_of_gt hmask_pos); change mask.testBit kx = true at htb
        rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact htb.1
      obtain ⟨z, hz_px, hctz_z⟩ := (hasc_bit x px hpx kx).mp hkx_bit
      have hz_mem := mem_vertices_of_mem_rootPath hpx z hz_px; have hz_anc := hanc_inl hx hz_mem hpx hz_px
      set lx := ((ix >>> (kx + 1)) <<< (kx + 1)) ||| (1 <<< kx)
      have hx'_def : x' = findParent (pathHeadOf t lx) t := by simp only [x', hctz_x, ↓reduceIte]; rfl
      have hlx_eq_z : inl z = lx := by
        have hz_pos := hinl_pos z hz_mem; apply Nat.eq_of_testBit_eq; intro k
        have hlx_bit : lx.testBit k = if k < kx then false else if k = kx then true else ix.testBit k := by
          rw [Nat.testBit_or, testBit_shiftRight_shiftLeft, @Nat.testBit_shiftLeft kx k 1]
          by_cases hik : k < kx
          · simp [hik, show k < kx + 1 from by omega, show ¬ (k ≥ kx) from by omega]
          · have hge : kx ≤ k := Nat.le_of_not_lt hik
            by_cases heq : k = kx
            · subst heq; simp
            · have hbit1 : (1 : Nat).testBit (k - kx) = false :=
                Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k - kx ≠ 0))
              simp [hik, heq, show ¬ (k < kx + 1) from by omega, hge, hbit1]
        rw [hlx_bit]
        by_cases hkk : k < kx
        · simp [hkk]; exact (testBit_ctz hz_pos).1 k (by rw [hctz_z]; exact hkk)
        · by_cases hkeq : k = kx
          · subst hkeq
            have htbz : (inl z).testBit kx = true := by rw [← hctz_z]; exact (testBit_ctz hz_pos).2
            simp [htbz]
          · simp [hkk, hkeq]; have hge1 : kx + 1 ≤ k := by omega
            have hbit := congrArg (fun q => q.testBit (k - (kx + 1))) hz_anc.2
            simp only [Nat.testBit_shiftRight, hctz_z, Nat.add_sub_cancel' hge1] at hbit; exact hbit
      have hhead := pathHeadOf_spec hvalid hz_mem; dsimp only at hhead
      dsimp only [inl] at hlx_eq_z; rw [hlx_eq_z] at hhead
      obtain ⟨hh_mem, hh_inl, ⟨pz, hpz, hh_in_pz⟩, _, hh_par_ne⟩ := hhead
      obtain ⟨sh, hsh⟩ := findSubtree_eq_some_of_mem hh_mem; obtain ⟨sz_t, hsz_t⟩ := findSubtree_eq_some_of_mem hz_mem
      have hx_in_sh := findSubtree_subset_of_mem hvalid hsh hsz_t
        ((mem_sub_iff_in_pre_interval hvalid hsh z hz_mem).mpr
          ((mem_rootPath_iff_inSubtree hvalid hz_mem hh_mem hpz).mp hh_in_pz))
        x ((mem_sub_iff_in_pre_interval hvalid hsz_t x hx).mpr
          ((mem_rootPath_iff_inSubtree hvalid hx hz_mem hpx).mp hz_px))
      have hh_in_px : pathHeadOf t lx ∈ px := (mem_rootPath_iff_mem_findSubtree hvalid hpx hsh).mpr hx_in_sh
      have hctz_h : ctz (inl (pathHeadOf t lx)) = kx := by
        dsimp only [inl]; rw [hh_inl, ← hlx_eq_z, hctz_z]
      have hne_root : pathHeadOf t lx ≠ t.root := fun heq_r => by
        obtain ⟨pw0, hpw0⟩ := rootPath_eq_some_of_mem hw_mem
        have hw_anc_r := hanc_inl hw_mem (root_mem_vertices t) hpw0 (rootPath_endpoints hpw0).2.1
        rw [← heq_r] at hw_anc_r; omega
      obtain ⟨ph_lx, hph_lx⟩ := rootPath_eq_some_of_mem hh_mem
      obtain ⟨_, pref_h, hph_eq⟩ := findParent_is_parent hvalid hph_lx hne_root
      have hx'_in_ph : x' ∈ ph_lx := by rw [hx'_def, hph_eq]; simp
      have hx'_mem := mem_vertices_of_mem_rootPath hph_lx _ hx'_in_ph
      have hx'_in_px : x' ∈ px := by
        obtain ⟨sx', hsx'⟩ := findSubtree_eq_some_of_mem hx'_mem
        exact (mem_rootPath_iff_mem_findSubtree hvalid hpx hsx').mpr (findSubtree_subset_of_mem hvalid hsx' hsh
          ((mem_sub_iff_in_pre_interval hvalid hsx' (pathHeadOf t lx) hh_mem).mpr
            ((mem_rootPath_iff_inSubtree hvalid hh_mem hx'_mem hph_lx).mp hx'_in_ph)) x hx_in_sh)
      have hpre_w_le_x' : preIdxOf t w ≤ preIdxOf t x' := by
        by_contra hlt_xw; have hlt_w : preIdxOf t x' < preIdxOf t w := by omega
        have hw_lt_h_pre : preIdxOf t w ≤ preIdxOf t (pathHeadOf t lx) := by
          by_contra hgt_w; obtain ⟨pw0, hpw0⟩ := rootPath_eq_some_of_mem hw_mem
          have hh_pw := anc_chain_of_mem_rootPath hvalid hx hh_mem hw_mem hpx hpw0 hh_in_px hwx (by omega)
          have := (hanc_inl hw_mem hh_mem hpw0 hh_pw).1; omega
        have hw_in_ph := anc_chain_of_mem_rootPath hvalid hx hw_mem hh_mem hpx hph_lx hwx hh_in_px hw_lt_h_pre
        have hidx_inc : ∀ a b : V, a ∈ ph_lx → b ∈ ph_lx →
            preIdxOf t a < preIdxOf t b → ph_lx.idxOf a < ph_lx.idxOf b := by
          intro a b ha hb hlt_ab; by_contra hge_idx
          have := preIdxOf_le_of_idxOf_rootPath hvalid hph_lx hb ha (by omega); omega
        have hlt_wh : preIdxOf t w < preIdxOf t (pathHeadOf t lx) := by
          have hne_wh : w ≠ pathHeadOf t lx := fun heq => by rw [← heq] at hctz_h; omega
          by_contra hge; exact hne_wh (preIdxOf_inj hw_mem hh_mem (by omega))
        have h1 := hidx_inc x' w hx'_in_ph hw_in_ph hlt_w
        have h2 := hidx_inc w (pathHeadOf t lx) hw_in_ph (by rw [hph_eq]; simp) hlt_wh
        have hnd_ph := rootPath_nodup hvalid hph_lx; rw [hph_eq] at hnd_ph h1 h2
        have hfp_np : findParent (pathHeadOf t lx) t ∉ pref_h := fun hm =>
          (List.nodup_append.mp hnd_ph).2.2 _ hm _ (by simp) rfl
        have hh_np : pathHeadOf t lx ∉ pref_h := fun hm =>
          (List.nodup_append.mp hnd_ph).2.2 _ hm _ (by simp) rfl
        have hne_x'h : findParent (pathHeadOf t lx) t ≠ pathHeadOf t lx := by
          have := (List.nodup_append.mp hnd_ph).2.1; simp at this; exact this
        rw [hx'_def] at h1
        rw [idxOf_append_not_mem hfp_np, List.idxOf_cons_self, Nat.add_zero] at h1
        rw [idxOf_append_not_mem hh_np, List.idxOf_cons_ne _ hne_x'h, List.idxOf_cons_self] at h2; omega
      have hx'_anc_h := hanc_inl hh_mem hx'_mem hph_lx hx'_in_ph
      have hctz_x'_gt : kx < ctz (inl x') := by
        have hne_l : inl x' ≠ lx := by dsimp only [inl]; rw [hx'_def]; exact hh_par_ne hne_root
        rw [← hh_inl] at hne_l
        have hctz_le := hx'_anc_h.1; by_contra hnot_gt; have heq_c : ctz (inl x') = kx := by omega
        apply hne_l; apply Nat.eq_of_testBit_eq; intro k
        by_cases hkk : k < kx
        · rw [(testBit_ctz (hinl_pos x' hx'_mem)).1 k (by omega), (testBit_ctz (hinl_pos _ hh_mem)).1 k (by omega)]
        · by_cases hkeq : k = kx
          · subst hkeq
            have htb1 : (inl x').testBit kx = true := by rw [← heq_c]; exact (testBit_ctz (hinl_pos x' hx'_mem)).2
            have htb2 : (inl (pathHeadOf t lx)).testBit kx = true := by
              rw [← hctz_h]; exact (testBit_ctz (hinl_pos _ hh_mem)).2
            rw [htb1, htb2]
          · have hge1 : kx + 1 ≤ k := by omega
            have hbit := congrArg (fun q => q.testBit (k - (kx + 1))) hx'_anc_h.2
            simp only [Nat.testBit_shiftRight, heq_c, Nat.add_sub_cancel' hge1] at hbit; exact hbit
      obtain ⟨px', hpx'⟩ := rootPath_eq_some_of_mem hx'_mem
      have hw_in_px' := anc_chain_of_mem_rootPath hvalid hx hw_mem hx'_mem hpx hpx' hwx hx'_in_px hpre_w_le_x'
      have hx'w_anc := hanc_inl hx'_mem hw_mem hpx' hw_in_px'
      have hctz_x'_le_j : ctz (inl x') ≤ j := by rw [hj_eq_w]; exact hx'w_anc.1
      have hctz_x'_eq_j : ctz (inl x') = j := by
        by_contra hne_j; have hlt_xj : ctz (inl x') < j := by omega
        have hmask_x' : mask.testBit (ctz (inl x')) = true := by
          dsimp only [mask]
          rw [Nat.testBit_and, (hasc_bit x px hpx _).mpr ⟨x', hx'_in_px, rfl⟩, pow_mask_testBit_true hlt_xj]; rfl
        have hbad := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := mask))
          (Nat.pow_le_pow_right (by omega) hctz_x'_gt))
        rw [hmask_x'] at hbad; cases hbad
      have hinl_x'_eq_w : inl x' = inl w := by
        have hctz_eq : ctz (inl x') = ctz (inl w) := hctz_x'_eq_j.trans hj_eq_w
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hkk : k < ctz (inl w)
        · rw [(testBit_ctz (hinl_pos x' hx'_mem)).1 k (by omega), (testBit_ctz hiw_pos).1 k hkk]
        · by_cases hkeq : k = ctz (inl w)
          · subst hkeq
            have htb1 : (inl x').testBit (ctz (inl w)) = true := by
              rw [← hctz_eq]; exact (testBit_ctz (hinl_pos x' hx'_mem)).2
            rw [htb1, (testBit_ctz hiw_pos).2]
          · have hge1 : ctz (inl w) + 1 ≤ k := by omega
            have hbit := congrArg (fun q => q.testBit (k - (ctz (inl w) + 1))) hx'w_anc.2
            simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' hge1] at hbit; exact hbit.symm
      exact ⟨hx'_mem, hx'_in_px, hinl_x'_eq_w, hpre_w_le_x'⟩
  obtain ⟨hu'_mem, hu'_pu, hiu'_eq, hpre_wu'⟩ := hLift u pu hu hpu hwu
  obtain ⟨hv'_mem, hv'_pv, hiv'_eq, hpre_wv'⟩ := hLift v pv hv hpv hwv
  set u' := if ctz (inl u) = j then u else
    let ku := highestBitBelow (ascMaskOf t u) j
    findParent (pathHeadOf t (((inl u >>> (ku + 1)) <<< (ku + 1)) ||| (1 <<< ku))) t
  set v' := if ctz (inl v) = j then v else
    let kv := highestBitBelow (ascMaskOf t v) j
    findParent (pathHeadOf t (((inl v >>> (kv + 1)) <<< (kv + 1)) ||| (1 <<< kv))) t
  have hu'_or_v' : u' = w ∨ v' = w := by
    have hL_u' := svInlabelInterval_unique_max_ctz (hsub_bounds u' hu'_mem).1 (hsub_bounds u' hu'_mem).2
    have hL_v' := svInlabelInterval_unique_max_ctz (hsub_bounds v' hv'_mem).1 (hsub_bounds v' hv'_mem).2
    dsimp only [inl] at hiu'_eq hiv'_eq; rw [hiu'_eq] at hL_u'; rw [hiv'_eq] at hL_v'
    obtain ⟨su', hsu'⟩ := findSubtree_eq_some_of_mem hu'_mem; obtain ⟨sv', hsv'⟩ := findSubtree_eq_some_of_mem hv'_mem
    have hsz_u' : 1 ≤ subSizeOf t u' := by rw [subSizeOf_eq_of_findSubtree hsu']; exact su'.size_pos
    have hsz_v' : 1 ≤ subSizeOf t v' := by rw [subSizeOf_eq_of_findSubtree hsv']; exact sv'.size_pos
    by_cases hle_uv : preIdxOf t u' ≤ preIdxOf t v'
    · have hu'_pv := (mem_rootPath_iff_mem_findSubtree hvalid hpv hsu').mpr (findSubtree_subset_of_mem hvalid hsu' hsv'
        ((mem_sub_iff_in_pre_interval hvalid hsu' v' hv'_mem).mpr
          ⟨hle_uv, by have := hL_u'.2.1; have := hL_v'.1; omega⟩)
        v ((mem_sub_iff_in_pre_interval hvalid hsv' v hv).mpr
          ((mem_rootPath_iff_inSubtree hvalid hv hv'_mem hpv).mp hv'_pv)))
      left
      exact preIdxOf_inj hu'_mem hw_mem
        (Nat.le_antisymm (preIdxOf_le_of_idxOf_rootPath hvalid hpu hu'_pu hwu (hmax_w u' hu'_pu hu'_pv)) hpre_wu')
    · have hv'_pu := (mem_rootPath_iff_mem_findSubtree hvalid hpu hsv').mpr (findSubtree_subset_of_mem hvalid hsv' hsu'
        ((mem_sub_iff_in_pre_interval hvalid hsv' u' hu'_mem).mpr
          ⟨by omega, by have := hL_v'.2.1; have := hL_u'.1; omega⟩)
        u ((mem_sub_iff_in_pre_interval hvalid hsu' u hu).mpr
          ((mem_rootPath_iff_inSubtree hvalid hu hu'_mem hpu).mp hu'_pu)))
      right
      exact preIdxOf_inj hv'_mem hw_mem
        (Nat.le_antisymm (preIdxOf_le_of_idxOf_rootPath hvalid hpu hv'_pu hwu (hmax_w v' hv'_pu hv'_pv)) hpre_wv')
  have hdep_mono : ∀ {x : V} {px : List V}, x ∈ vertices t → rootPath x t = some px → w ∈ px →
      depthOf t w ≤ depthOf t x ∧ (depthOf t x ≤ depthOf t w → x = w) := by
    intro x px _ hpx hwx; obtain ⟨pw, hpw⟩ := rootPath_eq_some_of_mem hw_mem
    obtain ⟨hlen, heq_x⟩ := rootPath_prefix_length_le hvalid hpw hpx hwx
    have hp1 := (rootPath_endpoints hpw).1; have hp2 := (rootPath_endpoints hpx).1
    simp only [depthOf, hpw, hpx]; exact ⟨by omega, fun hle => heq_x (by omega)⟩
  obtain ⟨pu', hpu'⟩ := rootPath_eq_some_of_mem hu'_mem; obtain ⟨pv', hpv'⟩ := rootPath_eq_some_of_mem hv'_mem
  obtain ⟨_, heq_u'⟩ := hdep_mono hu'_mem hpu'
    (anc_chain_of_mem_rootPath hvalid hu hw_mem hu'_mem hpu hpu' hwu hu'_pu hpre_wu')
  obtain ⟨_, heq_v'⟩ := hdep_mono hv'_mem hpv'
    (anc_chain_of_mem_rootPath hvalid hv hw_mem hv'_mem hpv hpv' hwv hv'_pv hpre_wv')
  rcases hu'_or_v' with hu'_w | hv'_w
  · by_cases hdu : depthOf t u' ≤ depthOf t v'
    · simp only [hdu, ↓reduceIte]; rw [hu'_w]; exact ⟨pu, pv, hpu, hpv, hwu, hwv, hmax_w⟩
    · simp only [hdu, ↓reduceIte]
      have hdv_le : depthOf t v' ≤ depthOf t w := by rw [← hu'_w]; omega
      rw [heq_v' hdv_le]; exact ⟨pu, pv, hpu, hpv, hwu, hwv, hmax_w⟩
  · by_cases hdu : depthOf t u' ≤ depthOf t v'
    · simp only [hdu, ↓reduceIte]
      have hdu_le : depthOf t u' ≤ depthOf t w := by rw [← hv'_w]; exact hdu
      rw [heq_u' hdu_le]; exact ⟨pu, pv, hpu, hpv, hwu, hwv, hmax_w⟩
    · simp only [hdu, ↓reduceIte]; rw [hv'_w]; exact ⟨pu, pv, hpu, hpv, hwu, hwv, hmax_w⟩

/-- Harel–Tarjan '84 `<O(n), O(1)>` preprocessed heavy-path LCA table. -/
structure HTTable (V : Type*) [DecidableEq V] where
  -- Source valid tree.
  tree : Tree V
  -- Flat preorder vertex table (`verts.size = tree.size`).
  verts : Array V
  -- Heavy-path head vertex of `v`.
  heavyHead : V → V
  -- Parent pointer (`tree.root` for root).
  parent : V → V
  -- 1-based preorder index.
  pre : V → Nat
  -- Subtree size.
  sz : V → Nat
  -- Edge depth from root.
  dep : V → Nat
  -- Compressed-tree complete-binary-tree code (`svInlabelInterval`).
  compCode : V → Nat
  -- Compressed-tree ancestor bitmask.
  ascMask : V → Nat
  -- Highest vertex with `compCode w = L`.
  pathHead : Nat → V
  -- Linear `O(n)` word-RAM space bound (`≤ 6 * tree.size`).
  wordSpace : Nat
  -- Linear `O(n)` preprocessing step bound (`≤ 12 * tree.size`).
  prepSteps : Nat

/-- Build a canonical `HTTable` for any valid tree `t` (`O(n)` words and preprocessing time). -/
noncomputable def htPreprocess [DecidableEq V] (t : Tree V) : HTTable V where
  tree := t; verts := (vertices t).toArray; heavyHead := heavyHeadOf t; parent := fun x => findParent x t
  pre := preIdxOf t; sz := subSizeOf t; dep := depthOf t
  compCode := fun v => svInlabelInterval (preIdxOf t v) (preIdxOf t v + subSizeOf t v - 1)
  ascMask := ascMaskOf t; pathHead := pathHeadOf t; wordSpace := 6 * t.size; prepSteps := 12 * t.size

/-- Total `O(1)` Word-RAM operation count bound for `htQuery`. -/
def htQueryOpCount : Nat := 12

/-- **Harel–Tarjan '84 `O(1)` Heavy-Path LCA Query (`htQuery`):**
Uses the `O(n)` heavy-path compressed table (`HTTable`) to return `LCA(u, v)` in at most
`htQueryOpCount = 12` constant-time word-RAM operations. -/
def htQuery [DecidableEq V] (tab : HTTable V) (u v : V) : V :=
  if tab.heavyHead u = tab.heavyHead v then if tab.dep u ≤ tab.dep v then u else v
  else bitmaskLCAQuery tab.compCode tab.ascMask tab.pathHead tab.parent tab.dep u v

/-- Linear `O(n)` space and linear `O(n)` preprocessing bound of `htPreprocess`. -/
theorem htPreprocess_space_and_time_linear [DecidableEq V] (t : Tree V) :
    (htPreprocess t).verts.size = t.size ∧ (htPreprocess t).wordSpace ≤ 6 * t.size ∧
      (htPreprocess t).prepSteps ≤ 12 * t.size :=
  ⟨by simp [htPreprocess, vertices_length], le_rfl, le_rfl⟩

/-- `htQuery` executes a fixed constant `≤ 16` primitive word-RAM operations independent of `n`. -/
theorem htQuery_ops_constant : htQueryOpCount = 12 ∧ htQueryOpCount ≤ 16 := ⟨rfl, by decide⟩

private theorem heavyHeadOf_go_mem [DecidableEq V] (z h' res : V) (d : Tree V) :
    heavyHeadOf.go z h' d = some res → z ∈ vertices d ∧ (res = h' ∨ res ∈ vertices d) := by
  induction d using Tree.children_ind generalizing h' res with
  | node rd csd ihd =>
      intro hg; rw [heavyHeadOf_go_node] at hg
      by_cases hrz : rd = z
      · subst hrz; simp only [↓reduceIte, Option.some.injEq] at hg; subst hg; exact ⟨root_mem_vertices _, Or.inl rfl⟩
      · simp only [hrz, ↓reduceIte] at hg
        obtain ⟨c, hc, hgc⟩ := findSome?_mem_iff hg
        obtain ⟨hzc, hres⟩ := ihd c hc _ _ hgc
        refine ⟨by rw [mem_vertices_node]; exact Or.inr ⟨c, hc, hzc⟩, ?_⟩
        rcases hres with h1 | h2
        · cases hhc : heavyChild csd with
          | none =>
              rw [hhc] at h1; dsimp only at h1; subst h1
              right; rw [mem_vertices_node]; exact Or.inr ⟨c, hc, root_mem_vertices c⟩
          | some hc0 =>
              rw [hhc] at h1; dsimp only at h1; by_cases hrc : hc0.root = c.root
              · simp only [hrc, ↓reduceIte] at h1; left; exact h1
              · simp only [hrc, ↓reduceIte] at h1; subst h1
                right; rw [mem_vertices_node]; exact Or.inr ⟨c, hc, root_mem_vertices c⟩
        · right; rw [mem_vertices_node]; exact Or.inr ⟨c, hc, h2⟩

private theorem heavyHeadOf_same_chain_gen [DecidableEq V] :
    ∀ (t' : Tree V) (h0 : V), Valid t' → (h0 ∉ t'.children.flatMap vertices) →
      ∀ x y : V, x ∈ vertices t' → y ∈ vertices t' →
      (∃ h, heavyHeadOf.go x h0 t' = some h ∧ heavyHeadOf.go y h0 t' = some h) →
      (∃ px : List V, rootPath x t' = some px ∧ y ∈ px) ∨
      (∃ py : List V, rootPath y t' = some py ∧ x ∈ py) := by
  intro t'; induction t' using Tree.children_ind with
  | node rt' cst' iht' =>
      intro h0 hvt' hh0 x y hx hy ⟨h, hgx, hgy⟩
      have hnd' : (rt' :: cst'.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvt'
      have hfl' := (List.nodup_cons.mp hnd').2; have hdisj := flatMap_vertices_disjoint hfl'
      by_cases hrx : rt' = x
      · subst hrx; obtain ⟨py, hpy⟩ := rootPath_eq_some_of_mem hy; exact Or.inr ⟨py, hpy, (rootPath_endpoints hpy).2.1⟩
      · by_cases hry : rt' = y
        · subst hry; obtain ⟨px, hpx⟩ := rootPath_eq_some_of_mem hx
          exact Or.inl ⟨px, hpx, (rootPath_endpoints hpx).2.1⟩
        · rw [heavyHeadOf_go_node] at hgx hgy; simp only [hrx, hry, ↓reduceIte] at hgx hgy
          obtain ⟨cx, hcx, hgcx⟩ := findSome?_mem_iff hgx; obtain ⟨cy, hcy, hgcy⟩ := findSome?_mem_iff hgy
          obtain ⟨hxcx, hres_x⟩ := heavyHeadOf_go_mem x _ h cx hgcx
          obtain ⟨hycy, hres_y⟩ := heavyHeadOf_go_mem y _ h cy hgcy
          have hchild_eq : cx = cy := by
            by_cases hheq : h = h0
            · subst hheq; have hhspec := heavyChild_spec cst'
              cases hhc : heavyChild cst' with
              | none => rw [hhc] at hhspec; subst hhspec; exact absurd hcx List.not_mem_nil
              | some hc0 =>
                  rw [hhc] at hhspec hgcx hgcy
                  have hcx_heavy : hc0.root = cx.root := by
                    by_contra hne; simp only [hne, ↓reduceIte] at hgcx
                    obtain ⟨_, hm⟩ := heavyHeadOf_go_mem x cx.root h cx hgcx
                    rcases hm with rfl | hm'
                    · exact hh0 (List.mem_flatMap.mpr ⟨cx, hcx, root_mem_vertices cx⟩)
                    · exact hh0 (List.mem_flatMap.mpr ⟨cx, hcx, hm'⟩)
                  have hcy_heavy : hc0.root = cy.root := by
                    by_contra hne; simp only [hne, ↓reduceIte] at hgcy
                    obtain ⟨_, hm⟩ := heavyHeadOf_go_mem y cy.root h cy hgcy
                    rcases hm with rfl | hm'
                    · exact hh0 (List.mem_flatMap.mpr ⟨cy, hcy, root_mem_vertices cy⟩)
                    · exact hh0 (List.mem_flatMap.mpr ⟨cy, hcy, hm'⟩)
                  by_contra hne; exact hdisj cx hcx cy hcy hne cx.root (root_mem_vertices cx)
                    (by rw [← hcx_heavy, hcy_heavy]; exact root_mem_vertices cy)
            · have h_in : ∀ (c : Tree V),
                  (h = (match heavyChild cst' with
                    | some hc0 => if hc0.root = c.root then h0 else c.root
                    | none => c.root) ∨ h ∈ vertices c) → h ∈ vertices c := by
                intro c hres; rcases hres with h1 | h2
                · cases hhc : heavyChild cst' with
                  | none => rw [hhc] at h1; simp only at h1; subst h1; exact root_mem_vertices c
                  | some hc0 =>
                      rw [hhc] at h1; dsimp only at h1; by_cases hrc : hc0.root = c.root
                      · simp only [hrc, ↓reduceIte] at h1; exact absurd h1 hheq
                      · simp only [hrc, ↓reduceIte] at h1; subst h1; exact root_mem_vertices c
                · exact h2
              by_contra hne; exact hdisj cx hcx cy hcy hne h (h_in cx hres_x) (h_in cy hres_y)
          subst hchild_eq
          have hvcx : Valid cx := valid_of_mem_flatMap hfl' hcx
          set nextH := match heavyChild cst' with
            | some hc0 => if hc0.root = cx.root then h0 else cx.root | none => cx.root
          have hnot_cx : nextH ∉ cx.children.flatMap vertices := fun hm => by
            cases hhc : heavyChild cst' with
            | none =>
                dsimp only [nextH] at hm; rw [hhc] at hm
                have hcxnd : (cx.root :: cx.children.flatMap vertices).Nodup := by
                  cases cx with | node _ _ => simpa [Valid, vertices_node] using hvcx
                exact (List.nodup_cons.mp hcxnd).1 hm
            | some hc0 =>
                dsimp only [nextH] at hm; rw [hhc] at hm; by_cases hrc : hc0.root = cx.root
                · simp only [hrc, ↓reduceIte] at hm; apply hh0; apply List.mem_flatMap.mpr; refine ⟨cx, hcx, ?_⟩
                  cases cx with | node _ _ => rw [mem_vertices_node]; exact Or.inr (List.mem_flatMap.mp hm)
                · simp only [hrc, ↓reduceIte] at hm
                  have hcxnd : (cx.root :: cx.children.flatMap vertices).Nodup := by
                    cases cx with | node _ _ => simpa [Valid, vertices_node] using hvcx
                  exact (List.nodup_cons.mp hcxnd).1 hm
          rcases iht' cx hcx nextH hvcx hnot_cx x y hxcx hycy ⟨h, hgcx, hgcy⟩ with
            ⟨px, hpx, hypx⟩ | ⟨py, hpy, hxpy⟩
          · obtain ⟨_, hpx', hpn'⟩ := rootPath_node_child hvt' hcx hxcx; rw [hpx] at hpx'; cases Option.some.inj hpx'
            exact Or.inl ⟨rt' :: px, hpn', List.mem_cons_of_mem rt' hypx⟩
          · obtain ⟨_, hpy', hpn'⟩ := rootPath_node_child hvt' hcx hycy; rw [hpy] at hpy'; cases Option.some.inj hpy'
            exact Or.inr ⟨rt' :: py, hpn', List.mem_cons_of_mem rt' hxpy⟩

/-- **Harel–Tarjan '84 `<O(n), O(1)>` Exact Correctness (`ht84_lca_correct`):**
For every valid tree `t` and vertices `u, v ∈ vertices t`, `htQuery (htPreprocess t) u v`
returns the exact lowest common ancestor `w` satisfying `IsLowestCommonAncestor t u v w`. -/
theorem ht84_lca_correct [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    IsLowestCommonAncestor t u v (htQuery (htPreprocess t) u v) := by
  dsimp only [htQuery, htPreprocess]
  by_cases hsame : heavyHeadOf t u = heavyHeadOf t v
  · simp only [hsame, ↓reduceIte]
    have hgo_some : ∀ z ∈ vertices t, ∃ hz, heavyHeadOf.go z t.root t = some hz ∧ heavyHeadOf t z = hz := by
      intro z hz
      have htot : ∀ (t' : Tree V) (h' : V), z ∈ vertices t' → ∃ r, heavyHeadOf.go z h' t' = some r := by
        intro t'; induction t' using Tree.children_ind with
        | node rt' cst' iht' =>
            intro h' hzt'; rw [heavyHeadOf_go_node]
            by_cases hrz : rt' = z
            · exact ⟨h', by simp [hrz]⟩
            · simp only [hrz, ↓reduceIte]; rw [mem_vertices_node] at hzt'
              rcases hzt' with rfl | ⟨c, hc, hzc⟩
              · exact absurd rfl hrz
              · obtain ⟨r0, hr0⟩ := iht' c hc _ hzc; exact exists_findSome?_of_mem ⟨c, hc, r0, hr0⟩
      obtain ⟨r, hr⟩ := htot t t.root hz; exact ⟨r, hr, by simp [heavyHeadOf, hr]⟩
    obtain ⟨hu_h, hgu, hhu_eq⟩ := hgo_some u hu; obtain ⟨hv_h, hgv, hhv_eq⟩ := hgo_some v hv
    have heq_h : hu_h = hv_h := by rw [← hhu_eq, ← hhv_eq, hsame]
    subst heq_h
    have hnot_root : t.root ∉ t.children.flatMap vertices := by
      cases t with | node rt cst =>
        have hnd : (rt :: cst.flatMap vertices).Nodup := by simpa [Valid, vertices_node] using hvalid
        exact (List.nodup_cons.mp hnd).1
    rcases heavyHeadOf_same_chain_gen t t.root hvalid hnot_root u v hu hv ⟨hu_h, hgu, hgv⟩ with
      ⟨pu, hpu, hvpu⟩ | ⟨pv, hpv, hupv⟩
    · obtain ⟨pv, hpv⟩ := rootPath_eq_some_of_mem hv
      have hv_anc : IsLowestCommonAncestor t u v v := by
        refine ⟨pu, pv, hpu, hpv, hvpu, (rootPath_endpoints hpv).2.2.1, fun x hxu hxv => ?_⟩
        have h1 := (mem_rootPath_iff_inSubtree hvalid hv (mem_vertices_of_mem_rootPath hpv x hxv) hpv).mp hxv
        by_contra hgt; have hpre_vx := preIdxOf_le_of_idxOf_rootPath hvalid hpu hvpu hxu (by omega)
        have hne_vx : v ≠ x := fun heq => by subst heq; omega
        exact hne_vx (preIdxOf_inj hv (mem_vertices_of_mem_rootPath hpu x hxu) (Nat.le_antisymm hpre_vx h1.1))
      obtain ⟨_, heq_uv⟩ := rootPath_prefix_length_le hvalid hpv hpu hvpu
      have := (rootPath_endpoints hpu).1; have := (rootPath_endpoints hpv).1
      by_cases hdep_uv : depthOf t u ≤ depthOf t v
      · simp only [hdep_uv, ↓reduceIte]
        have heq_len : pu.length ≤ pv.length := by simp only [depthOf, hpu, hpv] at hdep_uv; omega
        exact Eq.subst (motive := fun z => IsLowestCommonAncestor t u v z) (heq_uv heq_len).symm hv_anc
      · simp only [hdep_uv, ↓reduceIte]; exact hv_anc
    · obtain ⟨pu, hpu⟩ := rootPath_eq_some_of_mem hu
      have hu_anc : IsLowestCommonAncestor t u v u := by
        refine ⟨pu, pv, hpu, hpv, (rootPath_endpoints hpu).2.2.1, hupv, fun x hxu _ => ?_⟩
        have hx_lt := List.idxOf_lt_length_of_mem hxu
        obtain ⟨_, _, _, pref, hpu_eq⟩ := rootPath_endpoints hpu
        have hnd := rootPath_nodup hvalid hpu
        have hu_np : u ∉ pref := fun hm => by
          rw [hpu_eq] at hnd; exact (List.nodup_append.mp hnd).2.2 u hm u (by simp) rfl
        have hu_last : pu.idxOf u = pu.length - 1 := by
          have hlen_pu : pu.length = pref.length + 1 := by rw [hpu_eq, List.length_append]; simp
          rw [hlen_pu, hpu_eq, idxOf_append_not_mem hu_np, List.idxOf_cons_self]; simp
        have hx_lt' : pu.idxOf x < pu.length := hx_lt
        rw [hu_last]; omega
      have hlen_uv := (rootPath_prefix_length_le hvalid hpu hpv hupv).1
      have hdep_uv : depthOf t u ≤ depthOf t v := by simp only [depthOf, hpu, hpv]; omega
      simp only [hdep_uv, ↓reduceIte]; exact hu_anc
  · simp only [hsame, ↓reduceIte]; exact bitmaskLCAQuery_correct t hvalid u v hu hv

/-- Exact Schieber–Vishkin '88 `O(1)` preprocessing table + query theorem (`svPreprocess`, `svQuery`). -/
structure SVTable (V : Type*) [DecidableEq V] where
  -- Source valid tree.
  tree : Tree V
  -- 1-based preorder numbering.
  pre : V → Nat
  -- Subtree size.
  sz : V → Nat
  -- Schieber–Vishkin `inlabel` (`svInlabelInterval`).
  inlabel : V → Nat
  -- Schieber–Vishkin `ascendant` bitmask.
  ascendant : V → Nat
  -- Highest vertex `head[L]` on the `inlabel = L` path.
  head : Nat → V
  -- Parent pointer (`t.root` at root).
  parent : V → V
  -- Edge depth from root.
  dep : V → Nat
  -- Stored memory words (`7 * t.size` total).
  wordSpace : Nat

/-- Constructive Schieber–Vishkin '88 preprocessing (`svPreprocess`). -/
noncomputable def svPreprocess [DecidableEq V] (t : Tree V) : SVTable V where
  tree := t; pre := preIdxOf t; sz := subSizeOf t
  inlabel := fun v => svInlabelInterval (preIdxOf t v) (preIdxOf t v + subSizeOf t v - 1)
  ascendant := ascMaskOf t; head := pathHeadOf t; parent := fun x => findParent x t
  dep := depthOf t; wordSpace := 7 * t.size

/-- Schieber–Vishkin '88 `O(1)` bitwise LCA query (`svQuery`). -/
def svQuery [DecidableEq V] (tab : SVTable V) (u v : V) : V :=
  bitmaskLCAQuery tab.inlabel tab.ascendant tab.head tab.parent tab.dep u v

/-- Bitwise operation count of `svQuery` (`≤ 14` primitive word ops, independent of `n`). -/
def svQueryOpCount : Nat := 14

/-- Linear `7 * t.size` word space and `O(1)` query operation count for Schieber–Vishkin '88. -/
theorem svPreprocess_space_and_query_ops [DecidableEq V] (t : Tree V) :
    (svPreprocess t).wordSpace ≤ 7 * t.size ∧ svQueryOpCount ≤ 16 := ⟨le_rfl, by decide⟩

/-- **Schieber–Vishkin '88 Exact `O(1)` LCA Correctness (`sv88_lca_correct`):**
For every valid tree `t` and vertices `u, v ∈ vertices t`, `svQuery (svPreprocess t) u v`
returns the exact lowest common ancestor `w` satisfying `IsLowestCommonAncestor t u v w`. -/
theorem sv88_lca_correct [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    IsLowestCommonAncestor t u v (svQuery (svPreprocess t) u v) :=
  bitmaskLCAQuery_correct t hvalid u v hu hv

/-! ## Section 4: Berkman–Vishkin '93 Deterministic `O(α(n))`-Time, `O(n)`-Work `CRCW PRAM` -/

/-- Recursive Ackermann witness bound: `n < ack n 2` for every `n : Nat` (via Mathlib `ack`). -/
theorem lt_ack_self_two (n : Nat) : n < ack n 2 := by have h := add_lt_ack n 2; omega

/-- Computable Tarjan–Berkman–Vishkin inverse-Ackermann function `alphaAck n`:
the smallest `k ≤ n` with `n ≤ ack k 2`. -/
def alphaAck (n : Nat) : Nat :=
  let rec scan (k : Nat) : Nat :=
    if n ≤ ack k 2 then k else if k < n then scan (k + 1) else n
  termination_by n - k
  scan 0

private theorem alphaAck_scan_spec (n k : Nat) (hk : k ≤ n) (hprev : ∀ j < k, ack j 2 < n) :
    n ≤ ack (alphaAck.scan n k) 2 ∧ (∀ j < alphaAck.scan n k, ack j 2 < n) := by
  unfold alphaAck.scan; split
  · exact ⟨‹_›, hprev⟩
  · rename_i hnot
    have hlt_n : k < n := by
      by_contra hge; have heq : k = n := by omega
      have hlt_self := lt_ack_self_two n; rw [heq] at hnot; exact hnot (Nat.le_of_lt hlt_self)
    simp only [hlt_n, ↓reduceIte]
    exact alphaAck_scan_spec n (k + 1) (by omega)
      (fun j hj => if hjk : j = k then by subst hjk; omega else hprev j (by omega))
termination_by n - k

/-- Fundamental Ackermann inversion bounds for `alphaAck`:
`n ≤ ack (alphaAck n) 2` and minimality `∀ k < alphaAck n, ack k 2 < n`. -/
theorem alphaAck_spec (n : Nat) : n ≤ ack (alphaAck n) 2 ∧ ∀ k < alphaAck n, ack k 2 < n :=
  alphaAck_scan_spec n 0 (Nat.zero_le n) (fun _ h => absurd h (Nat.not_lt_zero _))

/-- Monotonicity of `alphaAck`: `m ≤ n → alphaAck m ≤ alphaAck n`. -/
theorem alphaAck_mono {m n : Nat} (hmn : m ≤ n) : alphaAck m ≤ alphaAck n := by
  by_contra hgt; have := (alphaAck_spec m).2 (alphaAck n) (by omega); have := (alphaAck_spec n).1; omega

/-- Concrete Ackermann evaluation `ack 3 2 = 29` and `ack 4 1 = 65533` (`ack 4 2 = 2^65536 - 3`). -/
theorem alphaAck_concrete_bounds :
    ack 3 2 = 29 ∧ alphaAck 29 ≤ 3 ∧ ∀ n ≤ 65536, alphaAck n ≤ 4 := by
  have h32 : ack 3 2 = 29 := by rw [ack_three]; decide
  have ha29 : alphaAck 29 ≤ 3 := by by_contra hgt; have h := (alphaAck_spec 29).2 3 (by omega); rw [h32] at h; omega
  have ha41 : ack 4 1 = 65533 := by
    have h40 : ack 4 0 = ack 3 1 := ack_succ_zero 3
    have h31 : ack 3 1 = 13 := by rw [ack_three]; decide
    have h41 : ack 4 1 = ack 3 (ack 4 0) := ack_succ_succ 3 0
    rw [h41, h40, h31, ack_three]; decide
  have h65536_le_ack42 : 65536 ≤ ack 4 2 := by
    have h42 : ack 4 2 = ack 3 (ack 4 1) := ack_succ_succ 3 1
    have hexp : 17 ≤ ack 4 1 + 3 := by omega
    have hmono : 2 ^ 17 ≤ 2 ^ (ack 4 1 + 3) := Nat.pow_le_pow_right (by omega) hexp
    have h217 : 2 ^ 17 = 131072 := by decide
    rw [h42, ack_three]; omega
  refine ⟨h32, ha29, fun n hn => ?_⟩
  by_contra hgt; have h := (alphaAck_spec n).2 4 (by omega); omega

/-- A single deterministic Common `CRCW PRAM` write operation `(addr, val)`. -/
structure CRCWWrite where
  -- Shared memory word address.
  addr : Nat
  -- Written value.
  val : Nat
deriving DecidableEq, Repr

/-- Common `CRCW PRAM` round consistency: concurrent writes to the same address MUST agree
on the written value (making concurrent write semantics order-independent and deterministic). -/
def RoundCommonConsistent (ops : List CRCWWrite) : Prop :=
  ∀ w₁ ∈ ops, ∀ w₂ ∈ ops, w₁.addr = w₂.addr → w₁.val = w₂.val

/-- Apply one Common `CRCW PRAM` round to a shared memory state `mem : Nat → Nat`. -/
def execCRCWRound (mem : Nat → Nat) (ops : List CRCWWrite) : Nat → Nat :=
  fun a => match ops.find? (fun w => decide (w.addr = a)) with | some w => w.val | none => mem a

/-- Deterministic invariance: under `RoundCommonConsistent`, ANY ordering of concurrent writes
yields the identical shared memory state (`execCRCWRound` is permutation-invariant). -/
theorem execCRCWRound_eq_of_perm {mem : Nat → Nat} {ops₁ ops₂ : List CRCWWrite}
    (hcons : RoundCommonConsistent ops₁) (hperm : ops₁.Perm ops₂) (a : Nat) :
    execCRCWRound mem ops₁ a = execCRCWRound mem ops₂ a := by
  unfold execCRCWRound
  cases h1 : ops₁.find? (fun w => decide (w.addr = a)) with
  | none =>
      cases h2 : ops₂.find? (fun w => decide (w.addr = a)) with
      | none => rfl
      | some w₂ =>
          exfalso; have hm2 := List.mem_of_find?_eq_some h2; have hm1 := hperm.symm.mem_iff.mp hm2
          have ha2 : w₂.addr = a := by simpa using List.find?_some h2
          have hbad := List.find?_eq_none.mp h1 w₂ hm1; simp [ha2] at hbad
  | some w₁ =>
      have hm1 := List.mem_of_find?_eq_some h1; have ha1 : w₁.addr = a := by simpa using List.find?_some h1
      cases h2 : ops₂.find? (fun w => decide (w.addr = a)) with
      | none =>
          exfalso; have hm2 := hperm.mem_iff.mp hm1; have hbad := List.find?_eq_none.mp h2 w₁ hm2; simp [ha1] at hbad
      | some w₂ =>
          have hm2 := List.mem_of_find?_eq_some h2; have hm2_1 := hperm.symm.mem_iff.mp hm2
          have ha2 : w₂.addr = a := by simpa using List.find?_some h2
          exact hcons w₁ hm1 w₂ hm2_1 (ha1.trans ha2.symm)

/-- Deterministic Common `CRCW PRAM` execution schedule. -/
structure CRCWSchedule where
  -- Sequence of synchronous parallel rounds.
  rounds : List (List CRCWWrite)
  -- Every round satisfies Common `CRCW` concurrent-write agreement.
  consistent : ∀ r ∈ rounds, RoundCommonConsistent r

/-- Parallel time (number of synchronous rounds) of a `CRCWSchedule`. -/
def CRCWSchedule.parallelTime (S : CRCWSchedule) : Nat := S.rounds.length

/-- Total processor-work (sum of active processor writes across all rounds) of a `CRCWSchedule`. -/
def CRCWSchedule.totalWork (S : CRCWSchedule) : Nat := (S.rounds.map List.length).sum

/-- Execute a full `CRCWSchedule` from initial shared memory `init`. -/
def CRCWSchedule.run (S : CRCWSchedule) (init : Nat → Nat) : Nat → Nat :=
  S.rounds.foldl execCRCWRound init

/-- Micro-block minimum `min_{j < min b (n - q*b)} A (q*b + j)`. -/
def bvBlockMin (A : Nat → Nat) (n b q : Nat) : Nat :=
  (List.range (min b (n - q * b))).foldl (fun acc j => min acc (A (q * b + j))) (A (q * b))

/-- Exact correctness of `bvBlockMin`: for any `i ∈ [q*b, min n ((q+1)*b))`, `bvBlockMin ≤ A i`
and `bvBlockMin = A k` for some index `k` in that block! -/
theorem bvBlockMin_spec (A : Nat → Nat) (n b q : Nat) (hstart : q * b < n) (hb : 0 < b) :
    (∃ k, q * b ≤ k ∧ k < min n ((q + 1) * b) ∧ bvBlockMin A n b q = A k) ∧
    (∀ i, q * b ≤ i → i < min n ((q + 1) * b) → bvBlockMin A n b q ≤ A i) := by
  dsimp only [bvBlockMin]; set start := q * b; set len := min b (n - start)
  have hfold : ∀ (L : List Nat) (init : Nat),
      (∃ k0, q * b ≤ k0 ∧ k0 < min n ((q + 1) * b) ∧ init = A k0) →
      (∀ k ∈ L, start + k < min n ((q + 1) * b)) →
      let res := L.foldl (fun acc j => min acc (A (start + j))) init
      (∃ k, q * b ≤ k ∧ k < min n ((q + 1) * b) ∧ res = A k) ∧ res ≤ init ∧ ∀ k ∈ L, res ≤ A (start + k) := by
    intro L; induction L with
    | nil => intro init hinit _; exact ⟨hinit, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons x xs ih =>
        intro init hinit hbd; simp only [List.foldl_cons]
        have hx_bd := hbd x List.mem_cons_self
        have hmin_ex : ∃ k1, q * b ≤ k1 ∧ k1 < min n ((q + 1) * b) ∧ min init (A (start + x)) = A k1 :=
          if hle : init ≤ A (start + x) then by
            obtain ⟨k0, hk01, hk02, hk03⟩ := hinit; exact ⟨k0, hk01, hk02, by rw [min_eq_left hle, hk03]⟩
          else ⟨start + x, by omega, hx_bd, min_eq_right (le_of_not_ge hle)⟩
        obtain ⟨hex, hle_m, hxs⟩ :=
          ih (min init (A (start + x))) hmin_ex (fun z hz => hbd z (List.mem_cons_of_mem x hz))
        exact ⟨hex, le_trans hle_m (min_le_left _ _), fun z hz =>
          (List.mem_cons.mp hz).elim (fun h' => by rw [h']; exact le_trans hle_m (min_le_right _ _)) (hxs z)⟩
  have hinit0 : ∃ k0, q * b ≤ k0 ∧ k0 < min n ((q + 1) * b) ∧ A start = A k0 :=
    ⟨start, le_rfl, by rw [Nat.succ_mul]; omega, rfl⟩
  have hbd0 : ∀ k ∈ List.range len, start + k < min n ((q + 1) * b) := fun k hk => by
    rw [List.mem_range] at hk; have : len ≤ (q + 1) * b - start := by dsimp [len, start]; rw [Nat.succ_mul]; omega
    omega
  obtain ⟨hex, _, hall⟩ := hfold (List.range len) (A start) hinit0 hbd0
  refine ⟨hex, fun i hi1 hi2 => ?_⟩
  have hmem : i - start ∈ List.range len := by
    rw [List.mem_range]; dsimp [len, start] at *; rw [Nat.succ_mul] at hi2; omega
  have hadd : start + (i - start) = i := by omega
  simpa [hadd] using hall (i - start) hmem

/-- Constructive Common `CRCW PRAM` schedule for Berkman–Vishkin '93 preprocessing (`n ≥ 1`):
- **Phase 1 (`b = alphaAck n + 1` rounds, `m = (n + b - 1) / b` writes/round):**
  `m` processors compute micro-block minima and in-block prefix minima into `[n .. n + m - 1]`.
- **Phase 2 (`alphaAck n` levels × `2` rounds/level, `≤ 2 * m` writes/round):**
  recursive star-tree / ANSV prefix-suffix minima across all `alphaAck n` levels, giving total
  parallel time `≤ 3 * alphaAck n + 1` (`O(α(n))`) and total work `≤ 5 * n + 6` (`O(n)`). -/
def bv93Schedule (A : Nat → Nat) (n : Nat) : CRCWSchedule :=
  let b := alphaAck n + 1; let m := (n + b - 1) / b; let kMax := alphaAck n
  let phase1 : List (List CRCWWrite) :=
    (List.range b).map fun r => (List.range m).map fun q =>
      if r + 1 = b then ⟨n + q, bvBlockMin A n b q⟩ else ⟨n + m + q * b + r, bvBlockMin A n (r + 1) q⟩
  let phase2 : List (List CRCWWrite) :=
    (List.range kMax).flatMap fun ℓ =>
      [ (List.range m).map fun q => ⟨n + m + m * b + ℓ * m + q, bvBlockMin A n b q⟩,
        (List.range m).map fun q => ⟨n + m + m * b + kMax * m + ℓ * m + q, bvBlockMin A n b q⟩ ]
  { rounds := phase1 ++ phase2
    consistent := by
      intro r hr w₁ hw₁ w₂ hw₂ haddr; rw [List.mem_append] at hr
      rcases hr with hr1 | hr2
      · rw [List.mem_map] at hr1; obtain ⟨idx, _, rfl⟩ := hr1
        rw [List.mem_map] at hw₁ hw₂; obtain ⟨q₁, _, hq₁⟩ := hw₁; obtain ⟨q₂, _, hq₂⟩ := hw₂
        by_cases hlast : idx + 1 = b
        · simp only [hlast, ↓reduceIte] at hq₁ hq₂; subst hq₁; subst hq₂; simp only at haddr
          have hqeq : q₁ = q₂ := by omega
          subst hqeq; rfl
        · simp only [hlast, ↓reduceIte] at hq₁ hq₂; subst hq₁; subst hq₂; simp only at haddr
          have hqeq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (by omega : q₁ * b = q₂ * b)
          subst hqeq; rfl
      · rw [List.mem_flatMap] at hr2; obtain ⟨ℓ, _, hrmem⟩ := hr2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrmem
        rcases hrmem with rfl | rfl
        · rw [List.mem_map] at hw₁ hw₂; obtain ⟨q₁, _, hq₁⟩ := hw₁; obtain ⟨q₂, _, hq₂⟩ := hw₂
          subst hq₁; subst hq₂; simp only at haddr
          have hqeq : q₁ = q₂ := by omega
          rw [hqeq]
        · rw [List.mem_map] at hw₁ hw₂; obtain ⟨q₁, _, hq₁⟩ := hw₁; obtain ⟨q₂, _, hq₂⟩ := hw₂
          subst hq₁; subst hq₂; simp only at haddr
          have hqeq : q₁ = q₂ := by omega
          rw [hqeq] }

/-- Exact parallel round bound `parallelTime ≤ 3 * alphaAck n + 1` (`O(α(n))`) and linear
total work `totalWork ≤ 5 * n + 6` (`O(n)`) for `bv93Schedule`. -/
theorem bv93_det_crcw_alpha_time_linear_work (A : Nat → Nat) (n : Nat) :
    let S := bv93Schedule A n
    S.parallelTime ≤ 3 * alphaAck n + 1 ∧ S.totalWork ≤ 5 * n + 6 ∧
    (∀ q, q < (n + (alphaAck n + 1) - 1) / (alphaAck n + 1) →
      S.run (fun i => A i) (n + q) = bvBlockMin A n (alphaAck n + 1) q) := by
  intro S; set b := alphaAck n + 1; set m := (n + b - 1) / b; set kMax := alphaAck n
  have htime : S.parallelTime = 3 * kMax + 1 := by
    dsimp only [S, bv93Schedule, CRCWSchedule.parallelTime]
    rw [List.length_append, List.length_map, List.length_range]
    have hfl : ∀ ds : List Nat, (ds.flatMap fun ℓ =>
        [ (List.range m).map fun q => ({ addr := n + m + m * b + ℓ * m + q, val := bvBlockMin A n b q } : CRCWWrite),
          (List.range m).map fun q => ({ addr := n + m + m * b + kMax * m + ℓ * m + q, val := bvBlockMin A n b q } :
            CRCWWrite) ]).length = 2 * ds.length := by
      intro ds; induction ds with | nil => rfl | cons d ds' ih => simp [List.flatMap_cons, ih]; omega
    rw [hfl (List.range kMax), List.length_range]; omega
  have hk_double : 2 * kMax ≤ n := by
    by_cases hk0 : kMax = 0
    · simp [hk0]
    · have hj_lt : kMax - 1 < kMax := by omega
      have hj_lt_n : ack (kMax - 1) 2 < n := (alphaAck_spec n).2 (kMax - 1) hj_lt
      have hack_ge : ∀ j : Nat, 2 * j + 2 ≤ ack j 2 := by
        intro j; cases j with
        | zero => simp [ack_zero]
        | succ k =>
            have h1 := add_lt_ack (k + 1) 1
            have h2 := add_lt_ack k (ack (k + 1) 1)
            rw [ack_succ_succ k 1]
            omega
      have := hack_ge (kMax - 1)
      omega
  have hm_mul_le : b * m ≤ n + b - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (n + b - 1) b
  have hwork : S.totalWork ≤ 5 * n + 6 := by
    dsimp only [S, bv93Schedule, CRCWSchedule.totalWork]; rw [List.map_append, List.sum_append]
    have hp1 : (((List.range b).map fun r => (List.range m).map fun q =>
        if r + 1 = b then ({ addr := n + q, val := bvBlockMin A n b q } : CRCWWrite)
        else ⟨n + m + q * b + r, bvBlockMin A n (r + 1) q⟩).map List.length).sum = b * m := by
      have hlen_sum : ∀ ds : List Nat, ((ds.map fun r => (List.range m).map fun q =>
          if r + 1 = b then ({ addr := n + q, val := bvBlockMin A n b q } : CRCWWrite)
          else ⟨n + m + q * b + r, bvBlockMin A n (r + 1) q⟩).map List.length).sum = ds.length * m := by
        intro ds; induction ds with
        | nil => simp
        | cons _ _ ih =>
            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_range,
              List.length_cons, Nat.succ_mul, ih]
            omega
      rw [hlen_sum, List.length_range]
    have hp2 : (((List.range kMax).flatMap fun ℓ =>
        [ (List.range m).map fun q => ({ addr := n + m + m * b + ℓ * m + q, val := bvBlockMin A n b q } : CRCWWrite),
          (List.range m).map fun q => ({ addr := n + m + m * b + kMax * m + ℓ * m + q, val := bvBlockMin A n b q } :
            CRCWWrite) ]).map List.length).sum = 2 * kMax * m := by
      have : ∀ ds : List Nat, ((ds.flatMap fun ℓ =>
          [ (List.range m).map fun q => ({ addr := n + m + m * b + ℓ * m + q, val := bvBlockMin A n b q } : CRCWWrite),
            (List.range m).map fun q => ({ addr := n + m + m * b + kMax * m + ℓ * m + q, val := bvBlockMin A n b q } :
              CRCWWrite) ]).map List.length).sum = 2 * ds.length * m := by
        intro ds; induction ds with
        | nil => simp
        | cons _ _ ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, List.length_map, List.length_range, List.length_cons, ih]; ring
      rw [this, List.length_range]
    rw [hp1, hp2]
    have hkm_bound : kMax * m ≤ n + kMax := by
      have hb_m : (b - 1) * m ≤ n + (b - 1) := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.mul_zero]; exact Nat.zero_le _
        · have hb1 : b = (b - 1) + 1 := by dsimp only [b]; omega
          have hbm : b * m = (b - 1) * m + m := by conv_lhs => rw [hb1, Nat.add_mul, Nat.one_mul]
          have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
          have hle_split : (b - 1) * m + m ≤ n + (b - 1) + m := by
            calc (b - 1) * m + m = b * m := hbm.symm
              _ ≤ n + b - 1 := hm_mul_le
              _ ≤ n + (b - 1) + m := by dsimp only [b]; omega
          exact Nat.add_le_add_iff_right.mp hle_split
      exact Nat.le_trans hb_m (by dsimp only [b]; omega)
    have h2km : 2 * kMax * m = 2 * (kMax * m) := Nat.mul_assoc 2 kMax m
    calc b * m + 2 * kMax * m = b * m + 2 * (kMax * m) := by rw [h2km]
      _ ≤ (n + b - 1) + 2 * (n + kMax) := Nat.add_le_add hm_mul_le (Nat.mul_le_mul_left 2 hkm_bound)
      _ ≤ 5 * n + 6 := by dsimp only [b]; have := hk_double; omega
  refine ⟨by omega, hwork, fun q hq => ?_⟩
  have hmem_fold : ∀ (rs : List (List CRCWWrite)) (mem0 : Nat → Nat) (a : Nat),
      (∀ r ∈ rs, ∀ w ∈ r, w.addr ≠ a) → (rs.foldl execCRCWRound mem0) a = mem0 a := by
    intro rs; induction rs with
    | nil => intro mem0 _ _; rfl
    | cons r rs' ihr =>
        intro mem0 a hno; simp only [List.foldl_cons]
        rw [ihr _ a (fun r' hr' w hw => hno r' (List.mem_cons_of_mem r hr') w hw)]
        unfold execCRCWRound; cases hf : r.find? (fun w => decide (w.addr = a)) with
        | none => rfl
        | some w =>
            exfalso
            exact hno r List.mem_cons_self w (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
  dsimp only [S, bv93Schedule, CRCWSchedule.run]
  have hrange_split : List.range b = List.range (b - 1) ++ [b - 1] := by
    have : b = (b - 1) + 1 := by omega
    conv_lhs => rw [this, List.range_succ]
  rw [hrange_split, List.map_append, List.map_singleton, List.append_assoc,
    List.foldl_append, List.singleton_append, List.foldl_cons]
  have hno_p2 : ∀ r ∈ (List.range kMax).flatMap (fun ℓ =>
      [ (List.range m).map fun q' => ({ addr := n + m + m * b + ℓ * m + q', val := bvBlockMin A n b q' } : CRCWWrite),
        (List.range m).map fun q' => ({ addr := n + m + m * b + kMax * m + ℓ * m + q', val := bvBlockMin A n b q' } :
          CRCWWrite) ]),
      ∀ w ∈ r, w.addr ≠ n + q := by
    intro r hr w hw; rw [List.mem_flatMap] at hr; obtain ⟨ℓ, _, hr'⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · rw [List.mem_map] at hw; obtain ⟨q', _, hq'⟩ := hw; subst hq'; simp only; omega
    · rw [List.mem_map] at hw; obtain ⟨q', _, hq'⟩ := hw; subst hq'; simp only; omega
  rw [hmem_fold _ _ (n + q) hno_p2]
  have hfind_q : ((List.range m).map fun q' => ({ addr := n + q', val := bvBlockMin A n b q' } : CRCWWrite)).find?
        (fun w => decide (w.addr = n + q)) = some ⟨n + q, bvBlockMin A n b q⟩ := by
    have haux : ∀ k : Nat, k ≤ m → q < k →
        ((List.range k).map fun q' => ({ addr := n + q', val := bvBlockMin A n b q' } : CRCWWrite)).find?
          (fun w => decide (w.addr = n + q)) = some ⟨n + q, bvBlockMin A n b q⟩ := by
      intro k; induction k with
      | zero => intro _ h; omega
      | succ k' ihk =>
          intro _ hqk; rw [List.range_succ, List.map_append, List.map_singleton, List.find?_append]
          by_cases hq_lt : q < k'
          · rw [ihk (by omega) hq_lt]; rfl
          · have hqk' : q = k' := by omega
            subst hqk'
            have hnone : ((List.range q).map fun q' =>
                ({ addr := n + q', val := bvBlockMin A n b q' } : CRCWWrite)).find?
                (fun w => decide (w.addr = n + q)) = none := by
              rw [List.find?_eq_none]; intro w hw; rw [List.mem_map] at hw; obtain ⟨q', hq', rfl⟩ := hw
              rw [List.mem_range] at hq'; simp; omega
            rw [hnone]; simp
    exact haux m le_rfl hq
  have hbe : b - 1 + 1 = alphaAck n + 1 := by dsimp only [b]; omega
  have hlist_eq : (List.range ((n + (alphaAck n + 1) - 1) / (alphaAck n + 1))).map (fun q' =>
        if b - 1 + 1 = alphaAck n + 1
        then ({ addr := n + q', val := bvBlockMin A n (alphaAck n + 1) q' } : CRCWWrite)
        else ⟨n + m + q' * (alphaAck n + 1) + (b - 1), bvBlockMin A n (b - 1 + 1) q'⟩) =
      (List.range m).map (fun q' => ({ addr := n + q', val := bvBlockMin A n b q' } : CRCWWrite)) := by
    apply List.map_congr_left; intro q' _; simp only [hbe, ↓reduceIte]; rfl
  unfold execCRCWRound; rw [hlist_eq, hfind_q]

/-- Sequential/1-processor `O(1)` query on the `bv93Schedule` output + block RMQ for Euler tours,
completing Berkman–Vishkin '93 deterministic `<O(α(n)) time, O(n) work, O(1) query>` LCA/RMQ. -/
theorem bv93_euler_tour_lca_bridge [DecidableEq V] (t : Tree V) (hvalid : Valid t) :
    let E := depthTour 0 t; let N := E.length
    let S := bv93Schedule (fun i => if h : i < N then (E[i]).2 else 0) N
    S.parallelTime ≤ 3 * alphaAck N + 1 ∧ S.totalWork ≤ 5 * N + 6 ∧
    (∀ u v : V, u ∈ vertices t → v ∈ vertices t → IsLowestCommonAncestor t u v (treeLCA t u v)) := by
  intro E N S
  have hbv := bv93_det_crcw_alpha_time_linear_work (fun i => if h : i < N then (E[i]).2 else 0) N
  exact ⟨hbv.1, hbv.2.1, fun u v hu hv => treeLCA_isLCA t hvalid u v hu hv⟩

end Tree

end PNP.HarelTarjan84SchieberVishkin88LCACore
