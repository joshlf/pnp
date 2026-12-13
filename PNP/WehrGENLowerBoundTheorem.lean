/-
Copyright (c) 2026 Josh Liebow-Feeser.
-/
import PNP.ThriftyDAGPebblingLBTheorem
import PNP.PTCOmegaNOverLogNPebblingLB

/-!
# Wehr (2011) Lower Bound for Deterministic Semantic-Incremental BPs Solving m-GEN

Formalizes Wehr's reduction from thrifty `k`-way branching programs solving `DE_G(k)` to
deterministic semantic-incremental `m`-way branching programs solving `m-GEN` (`m = 3kn + n + 1`),
together with the unconditional `2 ^ Ω(m / log m)` state lower bound via `[PTC76]` (`PTCOmegaNOverLogNPebblingLB`).

## Main Results
- Section 1: Partitioned bijection `WehrElem G k ≃ Fin (wehrM G.numVerts k)`, Wehr's reduction
  instance `redGenInst`, and bidirectional correctness `redGenInst_correct` (`t < l - 1` indexing
  for leaf queries).
- Section 2: `nextReal` dummy-chain bypass compilation `compiledThriftyBP` preserving state bound
  `size ≤ B.size`, correctness on hard inputs, and `IsThriftyOn`.
- Section 3 (`wehr_semantic_incremental_gen_lb`): For any connected `PebDAG` `G` with
  `2 ≤ G.numVerts`, `k ≥ 2`, `p` bounding `BlackPebblable G s`, and `m = 3 * k * G.numVerts + G.numVerts + 1`,
  every deterministic semantic-incremental `m`-way BP solving `mGEN m` has size `≥ k ^ p`.
- Section 4 (`wehr_corollary1_infinitely_many_gen`): Taking `k = 2` and `G = ancSubDAG (ptcPebDAG t)`
  yields infinitely many `m` with an unconditional `2 ^ (m / (C * (Nat.log 2 m + 1)))` lower bound.
-/

namespace PNP

namespace WehrGENLowerBoundTheorem

open SemanticIncrementalBPCore
open ThriftyDAGPebblingLBTheorem
open BSIWGraphPebblingHardDAGCore
open PTCOmegaNOverLogNPebblingLB

/-! ## Section 1: Problem Parameters, Bijective Encoding, and Wehr Reduction Instance -/

/-- Universe size `m = 3 * k * n + n + 1` in Wehr Theorem 3. -/
def wehrM (n k : Nat) : Nat :=
  3 * k * n + n + 1

/-- `2 ≤ wehrM n k` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem two_le_wehrM {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) : 2 ≤ wehrM n k := by
  unfold wehrM
  have h1 : 1 ≤ k * n := Nat.mul_pos hk hn
  omega

-- Linearized decomposition `wehrM n k = n + 1 + 2 * (k * n) + k * n` for `omega`.
private theorem wehrM_eq_split (n k : Nat) :
    wehrM n k = n + 1 + 2 * (k * n) + k * n := by
  unfold wehrM
  ring

/-- Decoded symbolic elements of `Fin (wehrM G.numVerts k)` representing zero, dummy nodes,
arc markers, and node-value markers. -/
inductive WehrElem (G : PebDAG) (k : Nat) where
  -- Distinguished starting element `0`.
  | zero
  -- Auxiliary node index `u + 1` (`1 ≤ val ≤ n`) used to trigger arc generation for node `u`.
  | dummy (u : Fin G.numVerts)
  -- Arc marker for `(u, side, a)` in `[n + 1, n + 2 * k * n]`.
  | arc (u : Fin G.numVerts) (side : Fin 2) (a : Fin k)
  -- Node-value marker `v_a^u` in `[n + 1 + 2 * k * n, 3 * k * n + n]`.
  | node (u : Fin G.numVerts) (a : Fin k)
  deriving DecidableEq

-- Self-inverse transposition of two indices in `Fin N`, used to place `(G.sink, 0)` at `m - 1`.
private def swapFin {N : Nat} (p q x : Fin N) : Fin N :=
  if x = p then q else if x = q then p else x

-- `swapFin` is an involution.
private theorem swapFin_involutive {N : Nat} (p q x : Fin N) :
    swapFin p q (swapFin p q x) = x := by
  unfold swapFin
  split_ifs with h1 h2 h3 h4 <;> simp_all

-- Canonical sink-zero slot `(G.sink, 0)` in `Fin (k * G.numVerts)`.
private def sinkRaw (G : PebDAG) {k : Nat} (hk : 1 ≤ k) : Fin (k * G.numVerts) :=
  ⟨G.sink.val * k, by
    have hs := G.sink.isLt
    calc G.sink.val * k
        < (G.sink.val + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_add_of_pos_right hk
      _ ≤ G.numVerts * k := Nat.mul_le_mul_right k hs
      _ = k * G.numVerts := Nat.mul_comm G.numVerts k⟩

-- Last slot `k * G.numVerts - 1` in `Fin (k * G.numVerts)`.
private def lastRaw (G : PebDAG) {k : Nat} (hk : 1 ≤ k) : Fin (k * G.numVerts) :=
  ⟨k * G.numVerts - 1, Nat.sub_lt (Nat.mul_pos hk G.hasVert) Nat.one_pos⟩

/-- Encodes a `WehrElem G k` into `Fin (wehrM G.numVerts k)`, placing `.node G.sink ⟨0, hk⟩` at
`wehrM G.numVerts k - 1`. -/
def encodeWehrElem (G : PebDAG) {k : Nat} (hk : 1 ≤ k) :
    WehrElem G k → Fin (wehrM G.numVerts k)
  | .zero => ⟨0, by unfold wehrM; omega⟩
  | .dummy u => ⟨u.val + 1, by unfold wehrM; omega⟩
  | .arc u side a =>
      ⟨G.numVerts + 1 + ((2 * u.val + side.val) * k + a.val), by
        have hu : 2 * u.val + side.val + 1 ≤ 2 * G.numVerts := by omega
        have hmul : (2 * u.val + side.val) * k + a.val < 2 * (k * G.numVerts) := by
          calc (2 * u.val + side.val) * k + a.val
              < (2 * u.val + side.val) * k + k := Nat.add_lt_add_left a.isLt _
            _ = (2 * u.val + side.val + 1) * k := by ring
            _ ≤ (2 * G.numVerts) * k := Nat.mul_le_mul_right k hu
            _ = 2 * (k * G.numVerts) := by ring
        have hm_eq := wehrM_eq_split G.numVerts k
        omega⟩
  | .node u a =>
      let raw : Fin (k * G.numVerts) := ⟨u.val * k + a.val, by
        calc u.val * k + a.val
            < u.val * k + k := Nat.add_lt_add_left a.isLt _
          _ = (u.val + 1) * k := by ring
          _ ≤ G.numVerts * k := Nat.mul_le_mul_right k u.isLt
          _ = k * G.numVerts := Nat.mul_comm G.numVerts k⟩
      let swapped := swapFin (sinkRaw G hk) (lastRaw G hk) raw
      ⟨G.numVerts + 1 + 2 * k * G.numVerts + swapped.val, by
        have hs := swapped.isLt
        have hm_eq := wehrM_eq_split G.numVerts k
        have h2kn : 2 * k * G.numVerts = 2 * (k * G.numVerts) := by ring
        omega⟩

/-- Decodes `Fin (wehrM G.numVerts k)` back into `WehrElem G k`. -/
def decodeWehrElem (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (x : Fin (wehrM G.numVerts k)) : WehrElem G k :=
  if h0 : x.val = 0 then
    .zero
  else if h1 : x.val < G.numVerts + 1 then
    .dummy ⟨x.val - 1, by omega⟩
  else if h2 : x.val < G.numVerts + 1 + 2 * k * G.numVerts then
    let r := x.val - (G.numVerts + 1)
    let q := r / k
    let a := r % k
    have hr : r < 2 * k * G.numVerts := by omega
    have hq : q < 2 * G.numVerts := by
      dsimp only [q]
      rw [Nat.div_lt_iff_lt_mul hk]
      calc r < 2 * k * G.numVerts := hr
        _ = 2 * G.numVerts * k := by ring
    .arc ⟨q / 2, by omega⟩ ⟨q % 2, Nat.mod_lt q (by omega)⟩ ⟨a, Nat.mod_lt r hk⟩
  else
    let r0 : Fin (k * G.numVerts) := ⟨x.val - (G.numVerts + 1 + 2 * k * G.numVerts), by
      have hx := x.isLt
      have hm_eq := wehrM_eq_split G.numVerts k
      have h2kn : 2 * k * G.numVerts = 2 * (k * G.numVerts) := by ring
      omega⟩
    let r := swapFin (sinkRaw G hk) (lastRaw G hk) r0
    have hru : r.val / k < G.numVerts := by
      rw [Nat.div_lt_iff_lt_mul hk]
      calc r.val < k * G.numVerts := r.isLt
        _ = G.numVerts * k := Nat.mul_comm k G.numVerts
    .node ⟨r.val / k, hru⟩ ⟨r.val % k, Nat.mod_lt r.val hk⟩

/-- `decodeWehrElem` is a left inverse of `encodeWehrElem`. -/
theorem decode_encodeWehrElem (G : PebDAG) {k : Nat} (hk : 1 ≤ k) (e : WehrElem G k) :
    decodeWehrElem G hk (encodeWehrElem G hk e) = e := by
  cases e with
  | zero =>
      unfold encodeWehrElem decodeWehrElem
      simp
  | dummy u =>
      unfold encodeWehrElem decodeWehrElem
      have hlt : u.val + 1 < G.numVerts + 1 := by omega
      simp [hlt]
  | arc u side a =>
      unfold encodeWehrElem decodeWehrElem
      have hne0 : G.numVerts + 1 + ((2 * u.val + side.val) * k + a.val) ≠ 0 := by omega
      have hnlt1 : ¬ G.numVerts + 1 + ((2 * u.val + side.val) * k + a.val) < G.numVerts + 1 := by
        omega
      have hu : 2 * u.val + side.val + 1 ≤ 2 * G.numVerts := by omega
      have hmul : (2 * u.val + side.val) * k + a.val < 2 * k * G.numVerts := by
        calc (2 * u.val + side.val) * k + a.val
            < (2 * u.val + side.val) * k + k := Nat.add_lt_add_left a.isLt _
          _ = (2 * u.val + side.val + 1) * k := by ring
          _ ≤ (2 * G.numVerts) * k := Nat.mul_le_mul_right k hu
          _ = 2 * k * G.numVerts := by ring
      have hlt2 :
          G.numVerts + 1 + ((2 * u.val + side.val) * k + a.val) <
            G.numVerts + 1 + 2 * k * G.numVerts := by omega
      simp only [hne0, hnlt1, hlt2, ↓reduceDIte]
      have hsub :
          G.numVerts + 1 + ((2 * u.val + side.val) * k + a.val) - (G.numVerts + 1) =
            (2 * u.val + side.val) * k + a.val := by omega
      have hq : ((2 * u.val + side.val) * k + a.val) / k = 2 * u.val + side.val := by
        rw [Nat.add_comm, Nat.mul_comm]
        rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
      have ha : ((2 * u.val + side.val) * k + a.val) % k = a.val := by
        rw [Nat.add_comm, Nat.mul_comm]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      have hu_eq : (2 * u.val + side.val) / 2 = u.val := by omega
      have hside_eq : (2 * u.val + side.val) % 2 = side.val := by omega
      congr 1 <;> apply Fin.ext <;> simp [hsub, hq, ha, hu_eq, hside_eq]
  | node u a =>
      unfold encodeWehrElem decodeWehrElem
      dsimp only
      have hn0 : ∀ w : Nat, ¬ G.numVerts + 1 + 2 * k * G.numVerts + w = 0 := fun w => by omega
      have hn1 : ∀ w : Nat, ¬ G.numVerts + 1 + 2 * k * G.numVerts + w < G.numVerts + 1 :=
        fun w => by omega
      have hn2 :
          ∀ w : Nat, ¬ G.numVerts + 1 + 2 * k * G.numVerts + w < G.numVerts + 1 + 2 * k * G.numVerts :=
        fun w => by omega
      simp only [hn0, hn1, hn2, ↓reduceDIte]
      set raw : Fin (k * G.numVerts) := ⟨u.val * k + a.val, by
        calc u.val * k + a.val
            < u.val * k + k := Nat.add_lt_add_left a.isLt _
          _ = (u.val + 1) * k := by ring
          _ ≤ G.numVerts * k := Nat.mul_le_mul_right k u.isLt
          _ = k * G.numVerts := Nat.mul_comm G.numVerts k⟩
      set swapped := swapFin (sinkRaw G hk) (lastRaw G hk) raw
      have hr0_eq :
          (⟨G.numVerts + 1 + 2 * k * G.numVerts + swapped.val -
              (G.numVerts + 1 + 2 * k * G.numVerts),
            by omega⟩ : Fin (k * G.numVerts)) = swapped := by
        apply Fin.ext
        dsimp only
        omega
      have hinv : swapFin (sinkRaw G hk) (lastRaw G hk) swapped = raw :=
        swapFin_involutive (sinkRaw G hk) (lastRaw G hk) raw
      have hu_eq : raw.val / k = u.val := by
        change (u.val * k + a.val) / k = u.val
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt a.isLt,
          Nat.zero_add]
      have ha_eq : raw.val % k = a.val := by
        change (u.val * k + a.val) % k = a.val
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      congr 1
      · apply Fin.ext
        dsimp only
        rw [hr0_eq, hinv]
        exact hu_eq
      · apply Fin.ext
        dsimp only
        rw [hr0_eq, hinv]
        exact ha_eq

/-- `encodeWehrElem` is a left inverse of `decodeWehrElem`. -/
theorem encode_decodeWehrElem (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (x : Fin (wehrM G.numVerts k)) :
    encodeWehrElem G hk (decodeWehrElem G hk x) = x := by
  unfold decodeWehrElem
  by_cases h0 : x.val = 0
  · simp only [h0, ↓reduceDIte]
    unfold encodeWehrElem
    exact Fin.ext h0.symm
  · by_cases h1 : x.val < G.numVerts + 1
    · simp only [h0, h1, ↓reduceDIte]
      unfold encodeWehrElem
      apply Fin.ext
      dsimp only
      omega
    · by_cases h2 : x.val < G.numVerts + 1 + 2 * k * G.numVerts
      · simp only [h0, h1, h2, ↓reduceDIte]
        unfold encodeWehrElem
        apply Fin.ext
        dsimp only
        have hdm1 : 2 * ((x.val - (G.numVerts + 1)) / k / 2) +
            (x.val - (G.numVerts + 1)) / k % 2 = (x.val - (G.numVerts + 1)) / k :=
          Nat.div_add_mod _ 2
        rw [hdm1, Nat.mul_comm _ k, Nat.div_add_mod]
        omega
      · simp only [h0, h1, h2, ↓reduceDIte]
        unfold encodeWehrElem
        apply Fin.ext
        dsimp only
        set r0 : Fin (k * G.numVerts) := ⟨x.val - (G.numVerts + 1 + 2 * k * G.numVerts), by
          have hx := x.isLt
          have hm_eq := wehrM_eq_split G.numVerts k
          have h2kn : 2 * k * G.numVerts = 2 * (k * G.numVerts) := by ring
          omega⟩
        set r := swapFin (sinkRaw G hk) (lastRaw G hk) r0
        have hr_mk :
            (⟨r.val / k * k + r.val % k, by
              calc r.val / k * k + r.val % k
                  < r.val / k * k + k := Nat.add_lt_add_left (Nat.mod_lt r.val hk) _
                _ = (r.val / k + 1) * k := by ring
                _ ≤ G.numVerts * k := by
                    apply Nat.mul_le_mul_right k
                    rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hk]
                    calc r.val < k * G.numVerts := r.isLt
                      _ = G.numVerts * k := Nat.mul_comm k G.numVerts
                _ = k * G.numVerts := Nat.mul_comm G.numVerts k⟩ : Fin (k * G.numVerts)) = r := by
          apply Fin.ext
          dsimp only
          rw [Nat.mul_comm _ k, Nat.div_add_mod]
        rw [hr_mk, swapFin_involutive (sinkRaw G hk) (lastRaw G hk) r0]
        dsimp only [r0]
        omega

/-- `encodeWehrElem` is injective. -/
theorem encodeWehrElem_inj (G : PebDAG) {k : Nat} (hk : 1 ≤ k) :
    Function.Injective (encodeWehrElem G hk) := by
  intro e₁ e₂ heq
  have hd := congrArg (decodeWehrElem G hk) heq
  rwa [decode_encodeWehrElem, decode_encodeWehrElem] at hd

/-- Encoding `.node G.sink ⟨0, hk⟩` lands on the `mGEN` target element `⟨wehrM G.numVerts k - 1, _⟩`. -/
theorem encodeWehrElem_sink_zero (G : PebDAG) {k : Nat} (hk : 1 ≤ k) :
    encodeWehrElem G hk (.node G.sink ⟨0, hk⟩) =
      ⟨wehrM G.numVerts k - 1, Nat.sub_lt (by unfold wehrM; omega) Nat.one_pos⟩ := by
  unfold encodeWehrElem
  apply Fin.ext
  dsimp only
  have hraw : (⟨G.sink.val * k + (⟨0, hk⟩ : Fin k).val, by
      calc G.sink.val * k + (⟨0, hk⟩ : Fin k).val
          < G.sink.val * k + k := Nat.add_lt_add_left hk _
        _ = (G.sink.val + 1) * k := by ring
        _ ≤ G.numVerts * k := Nat.mul_le_mul_right k G.sink.isLt
        _ = k * G.numVerts := Nat.mul_comm G.numVerts k⟩ : Fin (k * G.numVerts)) =
      sinkRaw G hk := by
    apply Fin.ext
    simp [sinkRaw]
  rw [hraw]
  have hswap : swapFin (sinkRaw G hk) (lastRaw G hk) (sinkRaw G hk) = lastRaw G hk := by
    simp [swapFin]
  rw [hswap]
  dsimp only [lastRaw]
  have hpos : 1 ≤ k * G.numVerts := Nat.mul_pos hk G.hasVert
  have hm_eq := wehrM_eq_split G.numVerts k
  have h2kn : 2 * k * G.numVerts = 2 * (k * G.numVerts) := by ring
  omega

-- Helper isolating the dependent leaf-construction match for `leafList`.
private def leafOpt (G : PebDAG) (v : Fin G.numVerts) : Option (DELeaf G) :=
  match hp : G.parents v with
  | none => some ⟨v, hp⟩
  | some _ => none

-- `leafOpt` yields `some` on vertices with `G.parents v = none`.
private theorem leafOpt_eq_some {G : PebDAG} {v : Fin G.numVerts}
    (hp : G.parents v = none) : leafOpt G v = some ⟨v, hp⟩ := by
  unfold leafOpt
  split
  · rfl
  · rename_i h; rw [hp] at h; cases h

-- `leafOpt` yields `none` on vertices with `G.parents v = some p`.
private theorem leafOpt_eq_none {G : PebDAG} {v : Fin G.numVerts} {p : Fin G.numVerts × Fin G.numVerts}
    (hp : G.parents v = some p) : leafOpt G v = none := by
  unfold leafOpt
  split
  · rename_i h; rw [hp] at h; cases h
  · rfl

/-- Canonical list of all leaves of `G : PebDAG` without duplicates. -/
def leafList (G : PebDAG) : List (DELeaf G) :=
  (List.finRange G.numVerts).filterMap (leafOpt G)

/-- Indexed leaf element `leafList[i]` avoiding parenthesized indexing syntax. -/
def leafAt (G : PebDAG) (i : Fin (leafList G).length) : DELeaf G :=
  let L := leafList G
  L[i.val]'i.isLt

/-- Every leaf `w : DELeaf G` occurs in `leafList G`. -/
theorem mem_leafList {G : PebDAG} (w : DELeaf G) : w ∈ leafList G := by
  unfold leafList
  rw [List.mem_filterMap]
  exact ⟨w.node, List.mem_finRange w.node, leafOpt_eq_some w.isLeaf⟩

/-- Vertex `0` is always a leaf, so `0 < (leafList G).length`. -/
theorem leafList_length_pos (G : PebDAG) : 0 < (leafList G).length := by
  have h0 : G.parents ⟨0, G.hasVert⟩ = none := by
    cases hp : G.parents ⟨0, G.hasVert⟩ with
    | none => rfl
    | some ab =>
        rcases ab with ⟨a, b⟩
        have hac := G.acyclic ⟨0, G.hasVert⟩ a b hp
        dsimp only at hac
        omega
  exact List.length_pos_of_mem (mem_leafList ⟨⟨0, G.hasVert⟩, h0⟩)

/-- Underlying vertex projection on `leafList G` is duplicate-free. -/
theorem leafList_nodup_node (G : PebDAG) : ((leafList G).map DELeaf.node).Nodup := by
  unfold leafList
  have hsub : ((List.finRange G.numVerts).filterMap (leafOpt G)).map DELeaf.node =
      (List.finRange G.numVerts).filter (fun v => (G.parents v).isNone) := by
    have hgen : ∀ l : List (Fin G.numVerts),
        (l.filterMap (leafOpt G)).map DELeaf.node =
          l.filter (fun v => (G.parents v).isNone) := by
      intro l
      induction l with
      | nil => rfl
      | cons v vs ih =>
          dsimp only [List.filterMap_cons, List.filter_cons]
          cases hp : G.parents v with
          | none =>
              rw [leafOpt_eq_some hp]
              simp [hp, ih]
          | some p =>
              rw [leafOpt_eq_none hp]
              simp [hp, ih]
    exact hgen (List.finRange G.numVerts)
  rw [hsub]
  exact (List.nodup_finRange G.numVerts).filter _

/-- Index of leaf vertex `u` in `leafList G`, or `none` if `u` is not a leaf. -/
def leafPos (G : PebDAG) (u : Fin G.numVerts) : Option (Fin (leafList G).length) :=
  (List.finRange (leafList G).length).find? (fun i => decide ((leafAt G i).node = u))

/-- `leafPos G u = some i` iff `(leafAt G i).node = u`. -/
theorem leafPos_eq_some_iff {G : PebDAG} {u : Fin G.numVerts} {i : Fin (leafList G).length} :
    leafPos G u = some i ↔ (leafAt G i).node = u := by
  constructor
  · intro h
    unfold leafPos at h
    have hs := List.find?_some h
    simp at hs
    exact hs
  · intro h
    unfold leafPos
    cases hfind :
        (List.finRange (leafList G).length).find? (fun j => decide ((leafAt G j).node = u)) with
    | none =>
        rw [List.find?_eq_none] at hfind
        have hfalse := hfind i (List.mem_finRange i)
        simp [h] at hfalse
    | some j =>
        have hj : (leafAt G j).node = u := by
          have hs := List.find?_some hfind
          simp at hs
          exact hs
        let nodes := (leafList G).map DELeaf.node
        have hnd : nodes.Nodup := leafList_nodup_node G
        have hget : nodes[j.val]'(by simp [nodes]) =
            nodes[i.val]'(by simp [nodes]) := by
          simp only [nodes, List.getElem_map]
          exact hj.trans h.symm
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hget
        exact congrArg some (Fin.ext hidx)

/-- Variable queried by a `DEVar G k` item. -/
def deVarNode {G : PebDAG} {k : Nat} : DEVar G k → Fin G.numVerts
  | .leaf u => u.node
  | .internal u _ _ => u.node

-- Helper isolating the dependent internal-variable query constructor.
private def queryInternal? (G : PebDAG) {k : Nat} (u : Fin G.numVerts) (a₁ a₂ : Fin k) :
    Option (DEVar G k) :=
  match hp : G.parents u with
  | none => none
  | some _ => some (.internal ⟨u, by simp [hp]⟩ a₁ a₂)

-- `queryInternal?` is `none` at a leaf vertex.
private theorem queryInternal_none {G : PebDAG} {k : Nat} {u : Fin G.numVerts}
    {a₁ a₂ : Fin k} (hp : G.parents u = none) : queryInternal? G u a₁ a₂ = none := by
  unfold queryInternal?
  split
  · rfl
  · rename_i h; rw [hp] at h; cases h

-- `queryInternal?` is `some (.internal ...)` at an internal vertex.
private theorem queryInternal_some {G : PebDAG} {k : Nat} {u : Fin G.numVerts}
    {a₁ a₂ : Fin k} {p : Fin G.numVerts × Fin G.numVerts} (hp : G.parents u = some p) :
    queryInternal? G u a₁ a₂ = some (.internal ⟨u, by simp [hp]⟩ a₁ a₂) := by
  unfold queryInternal?
  split
  · rename_i h; rw [hp] at h; cases h
  · rfl

/-- Classifies a pair `(x, y)` in `m-GEN` as either a genuine `DEVar G k` query (`some dv`) or
a dummy/constant pair (`none`), using Wehr's Eqs. (1)–(5) with leaf chain index `t < l - 1`. -/
def queryDEVar? (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) : Option (DEVar G k) :=
  match decodeWehrElem G hk xy.1 with
  | .zero =>
      if _hlt : xy.2.val < G.numVerts then none
      else if _heq : xy.2.val = G.numVerts then
        some (.leaf (leafAt G ⟨0, leafList_length_pos G⟩))
      else
        match decodeWehrElem G hk xy.2 with
        | .node u _ =>
            match leafPos G u with
            | some idx =>
                if hnxt : idx.val + 1 < (leafList G).length then
                  some (.leaf (leafAt G ⟨idx.val + 1, hnxt⟩))
                else none
            | none => none
        | _ => none
  | .dummy _ => none
  | .arc u side₁ a₁ =>
      if side₁.val = 0 then
        match decodeWehrElem G hk xy.2 with
        | .arc u₂ side₂ a₂ =>
            if u₂ = u ∧ side₂.val = 1 then
              queryInternal? G u a₁ a₂
            else none
        | _ => none
      else none
  | .node _ _ => none

/-- Constant `I`-independent answer produced by `redGenInst` on every dummy pair (`queryDEVar? = none`). -/
def dummyAns (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) :
    Fin (wehrM G.numVerts k) :=
  match decodeWehrElem G hk xy.1 with
  | .zero =>
      if hlt : xy.2.val < G.numVerts then
        ⟨xy.2.val + 1, by unfold wehrM; omega⟩
      else
        encodeWehrElem G hk .zero
  | .dummy u =>
      match G.parents u with
      | none => encodeWehrElem G hk .zero
      | some (p₁, p₂) =>
          match decodeWehrElem G hk xy.2 with
          | .node v d =>
              if v = p₁ then encodeWehrElem G hk (.arc u ⟨0, by omega⟩ d)
              else if v = p₂ then encodeWehrElem G hk (.arc u ⟨1, by omega⟩ d)
              else encodeWehrElem G hk .zero
          | _ => encodeWehrElem G hk .zero
  | .arc _ _ _ => encodeWehrElem G hk .zero
  | .node _ _ => encodeWehrElem G hk .zero

/-- Wehr's reduction from `DEProblem G k I` to `m-GEN` over universe `m = wehrM G.numVerts k`. -/
def redGenInst {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k) :
    Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k) → Fin (wehrM G.numVerts k) :=
  fun xy =>
    match queryDEVar? G hk xy with
    | some dv => encodeWehrElem G hk (.node (deVarNode dv) (I dv))
    | none => dummyAns G hk xy

/-- On dummy queries, `redGenInst` agrees identically with `dummyAns`. -/
theorem redGenInst_eq_dummyAns {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)}
    (hdum : queryDEVar? G hk xy = none) :
    redGenInst hk I xy = dummyAns G hk xy := by
  simp [redGenInst, hdum]

/-- On real queries (`queryDEVar? = some dv`), `redGenInst` returns `encodeWehrElem (.node dv.node (I dv))`. -/
theorem redGenInst_eq_real {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)} {dv : DEVar G k}
    (hreal : queryDEVar? G hk xy = some dv) :
    redGenInst hk I xy = encodeWehrElem G hk (.node (deVarNode dv) (I dv)) := by
  simp [redGenInst, hreal]

/-- Semantic invariant preserved by all `redGenInst hk I` transitions: every arc `(u, side, d)` has
`d = deNodeVal I p_{side}` and every node `(u, d)` has `d = deNodeVal I u`. -/
def RedGenInv {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    (z : Fin (wehrM G.numVerts k)) : Prop :=
  match decodeWehrElem G hk z with
  | .zero => True
  | .dummy _ => True
  | .arc u side d =>
      ∃ p₁ p₂, G.parents u = some (p₁, p₂) ∧
        ((side.val = 0 ∧ d = deNodeVal I p₁) ∨ (side.val = 1 ∧ d = deNodeVal I p₂))
  | .node u d => d = deNodeVal I u

/-- `RedGenInv` holds on `0`. -/
theorem redGenInv_zero {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k) :
    RedGenInv hk I ⟨0, by unfold wehrM; omega⟩ := by
  unfold RedGenInv decodeWehrElem
  simp

/-- Every `redGenInst hk I` step preserves `RedGenInv`. -/
theorem redGenInv_step {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)}
    (hx : RedGenInv hk I xy.1) (hy : RedGenInv hk I xy.2) :
    RedGenInv hk I (redGenInst hk I xy) := by
  unfold redGenInst
  cases hq : queryDEVar? G hk xy with
  | some dv =>
      dsimp only
      unfold RedGenInv
      rw [decode_encodeWehrElem]
      unfold queryDEVar? at hq
      cases hdx : decodeWehrElem G hk xy.1 with
      | zero =>
          rw [hdx] at hq
          dsimp only at hq
          split_ifs at hq with h1 h2
          · obtain rfl := Option.some.inj hq
            exact (deNodeVal_leaf I _ (leafAt G ⟨0, leafList_length_pos G⟩).isLeaf).symm
          · cases hdy : decodeWehrElem G hk xy.2 with
            | zero => simp [hdy] at hq
            | dummy _ => simp [hdy] at hq
            | arc _ _ _ => simp [hdy] at hq
            | node u _ =>
                simp only [hdy] at hq
                cases hlp : leafPos G u with
                | none => simp [hlp] at hq
                | some idx =>
                    simp only [hlp] at hq
                    split_ifs at hq with hnxt
                    obtain rfl := Option.some.inj hq
                    exact (deNodeVal_leaf I _ (leafAt G ⟨idx.val + 1, hnxt⟩).isLeaf).symm
      | dummy _ => simp [hdx] at hq
      | node _ _ => simp [hdx] at hq
      | arc u side₁ a₁ =>
          rw [hdx] at hq
          dsimp only at hq
          split_ifs at hq with hs₁
          cases hdy : decodeWehrElem G hk xy.2 with
          | zero => simp [hdy] at hq
          | dummy _ => simp [hdy] at hq
          | node _ _ => simp [hdy] at hq
          | arc u₂ side₂ a₂ =>
              simp only [hdy] at hq
              split_ifs at hq with hu₂
              cases hp : G.parents u with
              | none =>
                  rw [queryInternal_none hp] at hq
                  cases hq
              | some ab =>
                  rw [queryInternal_some hp] at hq
                  obtain rfl := Option.some.inj hq
                  rcases ab with ⟨p₁, p₂⟩
                  dsimp only [deVarNode]
                  rw [deNodeVal_internal I u p₁ p₂ hp]
                  have hix : RedGenInv hk I xy.1 := hx
                  have hiy : RedGenInv hk I xy.2 := hy
                  unfold RedGenInv at hix hiy
                  rw [hdx] at hix
                  rw [hdy] at hiy
                  obtain ⟨q₁, q₂, hqpar, hsq⟩ := hix
                  rw [hp] at hqpar
                  rcases Prod.mk.inj (Option.some.inj hqpar) with ⟨rfl, rfl⟩
                  rcases hsq with ⟨_, ha₁⟩ | ⟨hbad, _⟩
                  · obtain ⟨r₁, r₂, hrpar, hsr⟩ := hiy
                    rw [hu₂.1, hp] at hrpar
                    rcases Prod.mk.inj (Option.some.inj hrpar) with ⟨rfl, rfl⟩
                    rcases hsr with ⟨hbad, _⟩ | ⟨_, ha₂⟩
                    · omega
                    · rw [ha₁, ha₂]
                  · omega
  | none =>
      dsimp only
      unfold dummyAns RedGenInv
      cases hdx : decodeWehrElem G hk xy.1 with
      | zero =>
          dsimp only
          split_ifs with hlt
          · have heq :
                (⟨xy.2.val + 1, by unfold wehrM; omega⟩ : Fin (wehrM G.numVerts k)) =
                  encodeWehrElem G hk (.dummy ⟨xy.2.val, hlt⟩) := by
              apply Fin.ext
              simp [encodeWehrElem]
            rw [heq, decode_encodeWehrElem]
            trivial
          · rw [decode_encodeWehrElem]
            trivial
      | dummy u =>
          dsimp only
          cases hp : G.parents u with
          | none =>
              rw [decode_encodeWehrElem]
              trivial
          | some ab =>
              rcases ab with ⟨p₁, p₂⟩
              dsimp only
              cases hdy : decodeWehrElem G hk xy.2 with
              | zero => rw [decode_encodeWehrElem]; trivial
              | dummy _ => rw [decode_encodeWehrElem]; trivial
              | arc _ _ _ => rw [decode_encodeWehrElem]; trivial
              | node v d =>
                  have hiy : RedGenInv hk I xy.2 := hy
                  unfold RedGenInv at hiy
                  rw [hdy] at hiy
                  dsimp only
                  split_ifs with hvp1 hvp2
                  · rw [decode_encodeWehrElem]
                    rw [hvp1] at hiy
                    exact ⟨p₁, p₂, hp, Or.inl ⟨rfl, hiy⟩⟩
                  · rw [decode_encodeWehrElem]
                    rw [hvp2] at hiy
                    exact ⟨p₁, p₂, hp, Or.inr ⟨rfl, hiy⟩⟩
                  · rw [decode_encodeWehrElem]
                    trivial
      | arc _ _ _ => rw [decode_encodeWehrElem]; trivial
      | node _ _ => rw [decode_encodeWehrElem]; trivial

/-- Soundness of Wehr's reduction: every `GenReach` element satisfies `RedGenInv`. -/
theorem redGenInst_genReach_inv {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {z : Fin (wehrM G.numVerts k)}
    (hr : GenReach (by have := G.hasVert; unfold wehrM; omega) (redGenInst hk I) z) :
    RedGenInv hk I z := by
  induction hr with
  | base => exact redGenInv_zero hk I
  | step _ _ ihx ihy => exact redGenInv_step hk I ihx ihy

/-- **Wehr Reduction Correctness:** `mGEN` accepts `redGenInst hk I` iff `DEProblem G k I = true`. -/
theorem redGenInst_correct {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k) :
    mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert hk) (redGenInst hk I) = true ↔
      DEProblem G k I = true := by
  rw [mGEN_eq_true_iff (two_le_wehrM G.hasVert hk)]
  constructor
  · intro hr
    have hinv := redGenInst_genReach_inv hk I hr
    have hsink :
        (⟨wehrM G.numVerts k - 1, Nat.sub_lt (by unfold wehrM; omega) Nat.one_pos⟩ :
          Fin (wehrM G.numVerts k)) =
          encodeWehrElem G hk (.node G.sink ⟨0, hk⟩) :=
      (encodeWehrElem_sink_zero G hk).symm
    rw [hsink] at hinv
    unfold RedGenInv at hinv
    rw [decode_encodeWehrElem] at hinv
    unfold DEProblem
    simp [← hinv]
  · intro hprob
    have hsink0 : deNodeVal I G.sink = ⟨0, hk⟩ := by
      unfold DEProblem at hprob
      apply Fin.ext
      simpa using hprob
    have hm_eq := wehrM_eq_split G.numVerts k
    have hpos_kn : 1 ≤ k * G.numVerts := Nat.mul_pos hk G.hasVert
    have h1 : 1 ≤ wehrM G.numVerts k := by omega
    have hreach_num : ∀ (j : Nat) (_hj : j ≤ G.numVerts),
        GenReach h1 (redGenInst hk I) ⟨j, by rw [hm_eq]; omega⟩ := by
      intro j hj
      induction j with
      | zero => exact GenReach.base
      | succ j ih =>
          have hprev := ih (by omega)
          have hstep :
              redGenInst hk I
                  (⟨0, h1⟩, ⟨j, by rw [hm_eq]; omega⟩) =
                ⟨j + 1, by rw [hm_eq]; omega⟩ := by
            unfold redGenInst queryDEVar? dummyAns
            have hdx : decodeWehrElem G hk ⟨0, h1⟩ = .zero := by
              unfold decodeWehrElem; simp
            rw [hdx]
            have hlt : j < G.numVerts := by omega
            simp [hlt]
          rw [← hstep]
          exact GenReach.step GenReach.base hprev
    have hreach_n := hreach_num G.numVerts (le_refl _)
    have hreach_leaf : ∀ t (ht : t < (leafList G).length),
        GenReach h1 (redGenInst hk I)
          (encodeWehrElem G hk (.node (leafAt G ⟨t, ht⟩).node
            (deNodeVal I (leafAt G ⟨t, ht⟩).node))) := by
      intro t ht
      induction t with
      | zero =>
          have hstep :
              redGenInst hk I (⟨0, h1⟩, ⟨G.numVerts, by rw [hm_eq]; omega⟩) =
                encodeWehrElem G hk
                  (.node (leafAt G ⟨0, ht⟩).node (deNodeVal I (leafAt G ⟨0, ht⟩).node)) := by
            unfold redGenInst queryDEVar?
            have hdx : decodeWehrElem G hk ⟨0, h1⟩ = .zero := by
              unfold decodeWehrElem; simp
            rw [hdx]
            simp only [lt_irrefl, ↓reduceDIte]
            dsimp only [deVarNode]
            rw [deNodeVal_leaf I _ (leafAt G ⟨0, ht⟩).isLeaf]
          rw [← hstep]
          exact GenReach.step GenReach.base hreach_n
      | succ t ih =>
          have ht_prev : t < (leafList G).length := by omega
          have hprev := ih ht_prev
          set w_t := leafAt G ⟨t, ht_prev⟩
          set prevNode := encodeWehrElem G hk (.node w_t.node (deNodeVal I w_t.node))
          have hgt : G.numVerts < prevNode.val := by
            dsimp only [prevNode, encodeWehrElem]
            omega
          have hne_lt : ¬ prevNode.val < G.numVerts := by omega
          have hne_eq : prevNode.val ≠ G.numVerts := by omega
          have hdx : decodeWehrElem G hk ⟨0, h1⟩ = .zero := by
            unfold decodeWehrElem; simp
          have hdy : decodeWehrElem G hk prevNode = .node w_t.node (deNodeVal I w_t.node) :=
            decode_encodeWehrElem G hk _
          have hlp : leafPos G w_t.node = some ⟨t, ht_prev⟩ :=
            leafPos_eq_some_iff.mpr rfl
          have hstep :
              redGenInst hk I (⟨0, h1⟩, prevNode) =
                encodeWehrElem G hk
                  (.node (leafAt G ⟨t + 1, ht⟩).node
                    (deNodeVal I (leafAt G ⟨t + 1, ht⟩).node)) := by
            unfold redGenInst queryDEVar?
            rw [hdx]
            simp only [hne_lt, hne_eq, ↓reduceDIte, hdy, hlp, ht]
            dsimp only [deVarNode]
            rw [deNodeVal_leaf I _ (leafAt G ⟨t + 1, ht⟩).isLeaf]
          rw [← hstep]
          exact GenReach.step GenReach.base hprev
    have hreach_node : ∀ u : Fin G.numVerts,
        GenReach h1 (redGenInst hk I) (encodeWehrElem G hk (.node u (deNodeVal I u))) := by
      intro u
      obtain ⟨m, hm⟩ : ∃ m, u.val = m := ⟨_, rfl⟩
      induction m using Nat.strong_induction_on generalizing u with
      | _ m ih =>
          subst hm
          cases hp : G.parents u with
          | none =>
              have hmem := mem_leafList ⟨u, hp⟩
              obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hmem
              have hu_eq : (leafAt G ⟨t, ht⟩).node = u := congrArg DELeaf.node hget
              rw [← hu_eq]
              exact hreach_leaf t ht
          | some ab =>
              rcases ab with ⟨p₁, p₂⟩
              have hac := G.acyclic u p₁ p₂ hp
              have hr1 := ih p₁.val hac.1 p₁ rfl
              have hr2 := ih p₂.val hac.2 p₂ rfl
              have hdu : GenReach h1 (redGenInst hk I)
                  (encodeWehrElem G hk (.dummy u)) := by
                have hdum_eq : encodeWehrElem G hk (.dummy u) =
                    ⟨u.val + 1, by rw [hm_eq]; omega⟩ := rfl
                rw [hdum_eq]
                exact hreach_num (u.val + 1) u.isLt
              have hstep_arc1 :
                  redGenInst hk I (encodeWehrElem G hk (.dummy u),
                    encodeWehrElem G hk (.node p₁ (deNodeVal I p₁))) =
                  encodeWehrElem G hk (.arc u ⟨0, by omega⟩ (deNodeVal I p₁)) := by
                unfold redGenInst queryDEVar? dummyAns
                rw [decode_encodeWehrElem, decode_encodeWehrElem]
                simp [hp]
              have hstep_arc2 :
                  redGenInst hk I (encodeWehrElem G hk (.dummy u),
                    encodeWehrElem G hk (.node p₂ (deNodeVal I p₂))) =
                  encodeWehrElem G hk (.arc u ⟨1, by omega⟩ (deNodeVal I p₂)) := by
                unfold redGenInst queryDEVar? dummyAns
                rw [decode_encodeWehrElem, decode_encodeWehrElem]
                have hne := G.distinct_parents u p₁ p₂ hp
                simp [hp, Ne.symm hne]
              have harc1 : GenReach h1 (redGenInst hk I)
                  (encodeWehrElem G hk (.arc u ⟨0, by omega⟩ (deNodeVal I p₁))) := by
                rw [← hstep_arc1]
                exact GenReach.step hdu hr1
              have harc2 : GenReach h1 (redGenInst hk I)
                  (encodeWehrElem G hk (.arc u ⟨1, by omega⟩ (deNodeVal I p₂))) := by
                rw [← hstep_arc2]
                exact GenReach.step hdu hr2
              have hstep_node :
                  redGenInst hk I
                    (encodeWehrElem G hk (.arc u ⟨0, by omega⟩ (deNodeVal I p₁)),
                     encodeWehrElem G hk (.arc u ⟨1, by omega⟩ (deNodeVal I p₂))) =
                  encodeWehrElem G hk (.node u (deNodeVal I u)) := by
                unfold redGenInst queryDEVar?
                rw [decode_encodeWehrElem, decode_encodeWehrElem]
                simp only [↓reduceIte, and_self, queryInternal_some hp]
                dsimp only [deVarNode]
                rw [deNodeVal_internal I u p₁ p₂ hp]
              rw [← hstep_node]
              exact GenReach.step harc1 harc2
    have hsink := hreach_node G.sink
    rw [hsink0, encodeWehrElem_sink_zero G hk] at hsink
    exact hsink

/-! ## Section 2: `nextReal` Dummy-Chain Bypass Compilation to a Thrifty `k`-Way BP -/

/-- State `q` is either a sink or queries a genuine `DEVar G k` pair. -/
def isRealOrSink (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q : Fin B.size) : Bool :=
  B.isSink q || (queryDEVar? G hk (B.var q)).isSome

/-- Single transition step along a dummy state `q` using constant answer `dummyAns`. -/
def skipDummyStep (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q : Fin B.size) : Fin B.size :=
  B.next q (dummyAns G hk (B.var q))

/-- Follows dummy transitions up to `fuel` steps until reaching a sink or real `DEVar` state,
redirecting exhausted dummy cycles to an existing NO sink `q_no`. -/
def skipDummies (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q_no : Fin B.size) : Nat → Fin B.size → Fin B.size
  | 0, q => if isRealOrSink G hk B q then q else q_no
  | fuel + 1, q =>
      if isRealOrSink G hk B q then q else skipDummies G hk B q_no fuel (skipDummyStep G hk B q)

/-- Every `skipDummies` call returns a state satisfying `isRealOrSink` whenever `B.isSink q_no = true`. -/
theorem isRealOrSink_skipDummies (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (fuel : Nat) (q : Fin B.size) :
    isRealOrSink G hk B (skipDummies G hk B q_no fuel q) = true := by
  induction fuel generalizing q with
  | zero =>
      unfold skipDummies
      split_ifs with h
      · exact h
      · simp [isRealOrSink, hno]
  | succ fuel ih =>
      unfold skipDummies
      split_ifs with h
      · exact h
      · exact ih _

-- Minimal `pos' ≥ pos` at or before `B.haltTime (redGenInst hk I)` satisfying `isRealOrSink`.
private theorem skipDummies_eq_min_real (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q_no : Fin B.size) (I : DEInput G k) :
    ∀ (fuel pos : Nat), pos ≤ B.haltTime (redGenInst hk I) →
      B.haltTime (redGenInst hk I) - pos ≤ fuel →
      ∃ pos', pos ≤ pos' ∧ pos' ≤ B.haltTime (redGenInst hk I) ∧
        isRealOrSink G hk B (B.stateAt (redGenInst hk I) pos') = true ∧
        (∀ j, pos ≤ j → j < pos' →
          isRealOrSink G hk B (B.stateAt (redGenInst hk I) j) = false) ∧
        skipDummies G hk B q_no fuel (B.stateAt (redGenInst hk I) pos) =
          B.stateAt (redGenInst hk I) pos' := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos hle hfuel
      have hEq : pos = B.haltTime (redGenInst hk I) := by omega
      subst hEq
      have hreal : isRealOrSink G hk B (B.stateAt (redGenInst hk I) (B.haltTime (redGenInst hk I))) =
          true := by
        simp [isRealOrSink, B.isSink_stateAt_haltTime (redGenInst hk I)]
      refine ⟨B.haltTime (redGenInst hk I), le_rfl, le_rfl, hreal, ?_, ?_⟩
      · intro j hj1 hj2; omega
      · simp [skipDummies, hreal]
  | succ fuel ih =>
      intro pos hle hfuel
      by_cases hr : isRealOrSink G hk B (B.stateAt (redGenInst hk I) pos) = true
      · refine ⟨pos, le_rfl, hle, hr, ?_, ?_⟩
        · intro j hj1 hj2; omega
        · simp [skipDummies, hr]
      · have hrf : isRealOrSink G hk B (B.stateAt (redGenInst hk I) pos) = false := by
          cases h : isRealOrSink G hk B (B.stateAt (redGenInst hk I) pos) <;> simp_all
        have hlt : pos < B.haltTime (redGenInst hk I) := by
          by_contra hge
          have hEq : pos = B.haltTime (redGenInst hk I) := by omega
          subst hEq
          have hs := B.isSink_stateAt_haltTime (redGenInst hk I)
          simp [isRealOrSink, hs] at hrf
        have hs_not : B.isSink (B.stateAt (redGenInst hk I) pos) = false :=
          B.isSink_stateAt_lt_haltTime (redGenInst hk I) hlt
        have hdum : queryDEVar? G hk (B.var (B.stateAt (redGenInst hk I) pos)) = none := by
          unfold isRealOrSink at hrf
          simp only [hs_not, Bool.false_or, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hrf
          exact hrf
        have hstep_eq : skipDummyStep G hk B (B.stateAt (redGenInst hk I) pos) =
            B.stateAt (redGenInst hk I) (pos + 1) := by
          rw [KWayBP.stateAt_succ]
          unfold KWayBP.step skipDummyStep
          rw [hs_not, redGenInst_eq_dummyAns hk I hdum]
          rfl
        obtain ⟨pos', hp1, hp2, hreal', hmin', hskip⟩ :=
          ih (pos + 1) hlt (by omega)
        refine ⟨pos', by omega, hp2, hreal', ?_, ?_⟩
        · intro j hj1 hj2
          by_cases hjp : j = pos
          · subst hjp; exact hrf
          · exact hmin' j (by omega) hj2
        · unfold skipDummies
          simp only [hrf, Bool.false_eq_true, ↓reduceIte, hstep_eq]
          exact hskip

-- Raw branching program construction before attaching the halting proof.
private def compiledBPPre (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q_no : Fin B.size) :
    (Fin B.size) × (Fin B.size → Bool) × (Fin B.size → DEVar G k) ×
      (Fin B.size → Fin k → Fin B.size) × (Fin B.size → Bool) :=
  (skipDummies G hk B q_no B.size B.start,
   B.isSink,
   fun q =>
     match queryDEVar? G hk (B.var q) with
     | some dv => dv
     | none => .leaf (leafAt G ⟨0, leafList_length_pos G⟩),
   fun q c =>
     match queryDEVar? G hk (B.var q) with
     | some dv => skipDummies G hk B q_no B.size (B.next q (encodeWehrElem G hk (.node (deVarNode dv) c)))
     | none => q_no,
   B.out)

-- Single deterministic transition step for a raw branching-program transition triple.
private def bpStep1 {Var : Type} {k S : Nat} (isSink : Fin S → Bool)
    (var : Fin S → Var) (next : Fin S → Fin k → Fin S)
    (I : Var → Fin k) (q : Fin S) : Fin S :=
  if isSink q then q else next q (I (var q))

-- One-step unfolding of `bpStepFrom` into `bpStep1`.
private theorem bpStepFrom_succ_step1 {Var : Type} {k S : Nat} (isSink : Fin S → Bool)
    (var : Fin S → Var) (next : Fin S → Fin k → Fin S)
    (I : Var → Fin k) (q : Fin S) (s : Nat) :
    bpStepFrom isSink var next I q (s + 1) =
      bpStep1 isSink var next I (bpStepFrom isSink var next I q s) := by
  rw [bpStepFrom]
  rfl

-- Recursive real-time step correspondence `τ(s)` matching `compiledBPPre` to `B` on `redGenInst hk I`.
private theorem compiledBPPre_trace_aux (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (_hno : B.isSink q_no = true) (I : DEInput G k) :
    ∀ s : Nat, ∃ τ : Nat,
      τ ≤ B.haltTime (redGenInst hk I) ∧
      isRealOrSink G hk B (B.stateAt (redGenInst hk I) τ) = true ∧
      bpStepFrom (compiledBPPre G hk B q_no).2.1
        (compiledBPPre G hk B q_no).2.2.1 (compiledBPPre G hk B q_no).2.2.2.1
        I (compiledBPPre G hk B q_no).1 s = B.stateAt (redGenInst hk I) τ ∧
      (B.isSink (B.stateAt (redGenInst hk I) τ) = false → s ≤ τ) := by
  intro s
  induction s with
  | zero =>
      have hhalt : B.haltTime (redGenInst hk I) ≤ B.size :=
        le_of_lt (B.haltTime_lt_size (redGenInst hk I))
      obtain ⟨τ₀, _, hle, hreal, _, hskip⟩ :=
        skipDummies_eq_min_real G hk B q_no I B.size 0 (Nat.zero_le _) hhalt
      refine ⟨τ₀, hle, hreal, ?_, fun _ => Nat.zero_le _⟩
      simpa [bpStepFrom, compiledBPPre, KWayBP.stateAt] using hskip
  | succ s ih =>
      obtain ⟨τ, hle, hreal, hst, hsle⟩ := ih
      by_cases hsink : B.isSink (B.stateAt (redGenInst hk I) τ) = true
      · refine ⟨τ, hle, hreal, ?_, fun hbad => by rw [hsink] at hbad; cases hbad⟩
        rw [bpStepFrom_succ_step1, hst]
        unfold bpStep1 compiledBPPre
        simp only [hsink, ↓reduceIte]
      · have hsinkf : B.isSink (B.stateAt (redGenInst hk I) τ) = false := by
          cases h : B.isSink (B.stateAt (redGenInst hk I) τ) <;> simp_all
        have hlt_halt : τ < B.haltTime (redGenInst hk I) := by
          by_contra hge
          have hEq : τ = B.haltTime (redGenInst hk I) := by omega
          subst hEq
          have htrue := B.isSink_stateAt_haltTime (redGenInst hk I)
          rw [htrue] at hsinkf
          cases hsinkf
        have hqdv : (queryDEVar? G hk (B.var (B.stateAt (redGenInst hk I) τ))).isSome = true := by
          unfold isRealOrSink at hreal
          simpa [hsinkf] using hreal
        obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp hqdv
        have hnext_eq :
            B.next (B.stateAt (redGenInst hk I) τ)
                (encodeWehrElem G hk (.node (deVarNode dv) (I dv))) =
              B.stateAt (redGenInst hk I) (τ + 1) := by
          rw [KWayBP.stateAt_succ]
          unfold KWayBP.step
          rw [hsinkf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [redGenInst_eq_real hk I hdv]
        have hhalt : B.haltTime (redGenInst hk I) - (τ + 1) ≤ B.size := by
          have := B.haltTime_lt_size (redGenInst hk I)
          omega
        obtain ⟨τ', hp1, hp2, hreal', _, hskip⟩ :=
          skipDummies_eq_min_real G hk B q_no I B.size (τ + 1) hlt_halt hhalt
        refine ⟨τ', hp2, hreal', ?_, ?_⟩
        · rw [bpStepFrom_succ_step1, hst]
          unfold bpStep1 compiledBPPre
          dsimp only
          simp only [hsinkf, Bool.false_eq_true, ↓reduceIte, hdv, hnext_eq]
          exact hskip
        · intro _
          exact Nat.le_trans (Nat.succ_le_succ (hsle hsinkf)) hp1

/-- Compiled thrifty `k`-way branching program `compiledThriftyBP` of size `B.size` with dummy
chains collapsed via `skipDummies` into `q_no`. -/
def compiledThriftyBP (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) :
    KWayBP (DEVar G k) k where
  size := B.size
  size_pos := B.size_pos
  start := (compiledBPPre G hk B q_no).1
  isSink := (compiledBPPre G hk B q_no).2.1
  var := (compiledBPPre G hk B q_no).2.2.1
  next := (compiledBPPre G hk B q_no).2.2.2.1
  out := (compiledBPPre G hk B q_no).2.2.2.2
  halts := by
    intro I
    let T := redGenInst hk I
    obtain ⟨τ, hle, _, hst, hsle⟩ :=
      compiledBPPre_trace_aux G hk B hno I (B.haltTime T)
    refine ⟨B.haltTime T, ?_⟩
    change B.isSink (bpStepFrom (compiledBPPre G hk B q_no).2.1
      (compiledBPPre G hk B q_no).2.2.1 (compiledBPPre G hk B q_no).2.2.2.1
      I (compiledBPPre G hk B q_no).1 (B.haltTime T)) = true
    rw [hst]
    by_contra hsink
    have hsinkf : B.isSink (B.stateAt T τ) = false := by
      cases h : B.isSink (B.stateAt T τ) with
      | false => rfl
      | true => dsimp only [T] at h; rw [h] at hsink; cases hsink rfl
    have hge := hsle hsinkf
    have hEq : τ = B.haltTime T := le_antisymm hle hge
    subst hEq
    exact absurd (B.isSink_stateAt_haltTime T) (by simp [hsinkf])

-- One-step `stateAt` unfolding at a sink state for `compiledThriftyBP`.
private theorem compiledThriftyBP_stateAt_succ_sink (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (I : DEInput G k) (s : Nat)
    {q : Fin B.size} (hq : (compiledThriftyBP G hk B hno).stateAt I s = q)
    (hs : B.isSink q = true) :
    (compiledThriftyBP G hk B hno).stateAt I (s + 1) = q := by
  rw [KWayBP.stateAt_succ]
  have hstep : KWayBP.step (compiledThriftyBP G hk B hno) I
      ((compiledThriftyBP G hk B hno).stateAt I s) =
      KWayBP.step (compiledThriftyBP G hk B hno) I q :=
    congrArg (KWayBP.step (compiledThriftyBP G hk B hno) I) hq
  rw [hstep]
  apply Fin.ext
  unfold KWayBP.step compiledThriftyBP compiledBPPre
  dsimp only
  rw [apply_ite Fin.val]
  simp only [hs, ↓reduceIte]

-- One-step `stateAt` unfolding at a non-sink real query state for `compiledThriftyBP`.
private theorem compiledThriftyBP_stateAt_succ_step (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (I : DEInput G k) (s : Nat)
    {q : Fin B.size} (hq : (compiledThriftyBP G hk B hno).stateAt I s = q)
    (hs : B.isSink q = false) {dv : DEVar G k} (hdv : queryDEVar? G hk (B.var q) = some dv) :
    (compiledThriftyBP G hk B hno).stateAt I (s + 1) =
      skipDummies G hk B q_no B.size
        (B.next q (encodeWehrElem G hk (.node (deVarNode dv) (I dv)))) := by
  rw [KWayBP.stateAt_succ]
  have hstep : KWayBP.step (compiledThriftyBP G hk B hno) I
      ((compiledThriftyBP G hk B hno).stateAt I s) =
      KWayBP.step (compiledThriftyBP G hk B hno) I q :=
    congrArg (KWayBP.step (compiledThriftyBP G hk B hno) I) hq
  rw [hstep]
  apply Fin.ext
  unfold KWayBP.step compiledThriftyBP compiledBPPre
  dsimp only
  rw [apply_ite Fin.val]
  simp only [hs, Bool.false_eq_true, ↓reduceIte, hdv]

-- Definitional equality for `.out` on `compiledThriftyBP`.
private theorem compiledThriftyBP_out (G : PebDAG) {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (q : Fin B.size) :
    (compiledThriftyBP G hk B hno).out q = B.out q := rfl

open Classical in
-- Exact time index in `B` on `redGenInst hk I` corresponding to step `s` of `compiledThriftyBP`.
private noncomputable def compiledTime {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (q_no : Fin B.size) (I : DEInput G k) : Nat → Nat
  | 0 =>
      let hhalt : B.haltTime (redGenInst hk I) ≤ B.size :=
        le_of_lt (B.haltTime_lt_size (redGenInst hk I))
      Classical.choose (skipDummies_eq_min_real G hk B q_no I B.size 0 (Nat.zero_le _) hhalt)
  | s + 1 =>
      let τ := compiledTime hk B q_no I s
      if _hs : B.isSink (B.stateAt (redGenInst hk I) τ) = true then τ
      else
        if hlt : τ < B.haltTime (redGenInst hk I) then
          Classical.choose (skipDummies_eq_min_real G hk B q_no I B.size (τ + 1) hlt
            (Nat.le_trans (Nat.sub_le _ _) (le_of_lt (B.haltTime_lt_size (redGenInst hk I)))))
        else τ

open Classical in
-- Trajectory invariants of `compiledTime` relating `compiledThriftyBP` and `B`, including coverage
-- of all non-dummy steps strictly before `compiledTime ... s`.
private theorem compiledTime_spec {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (I : DEInput G k) :
    ∀ s : Nat,
      compiledTime hk B q_no I s ≤ B.haltTime (redGenInst hk I) ∧
      isRealOrSink G hk B (B.stateAt (redGenInst hk I) (compiledTime hk B q_no I s)) = true ∧
      (compiledThriftyBP G hk B hno).stateAt I s =
        B.stateAt (redGenInst hk I) (compiledTime hk B q_no I s) ∧
      (∀ j < compiledTime hk B q_no I s,
        isRealOrSink G hk B (B.stateAt (redGenInst hk I) j) = true →
          ∃ r < s, compiledTime hk B q_no I r = j) := by
  intro s
  induction s with
  | zero =>
      have hhalt : B.haltTime (redGenInst hk I) ≤ B.size :=
        le_of_lt (B.haltTime_lt_size (redGenInst hk I))
      have hspec :=
        Classical.choose_spec (skipDummies_eq_min_real G hk B q_no I B.size 0 (Nat.zero_le _) hhalt)
      have hdef : compiledTime hk B q_no I 0 =
          Classical.choose
            (skipDummies_eq_min_real G hk B q_no I B.size 0 (Nat.zero_le _) hhalt) := rfl
      rw [hdef]
      refine ⟨hspec.2.1, hspec.2.2.1, ?_, ?_⟩
      · simpa [KWayBP.stateAt_zero, compiledThriftyBP, compiledBPPre] using hspec.2.2.2.2
      · intro j hj hr
        have hfalse := hspec.2.2.2.1 j (Nat.zero_le j) hj
        rw [hfalse] at hr
        cases hr
  | succ s ih =>
      obtain ⟨hle, hreal, hst, hcov⟩ := ih
      let τ := compiledTime hk B q_no I s
      by_cases hsink : B.isSink (B.stateAt (redGenInst hk I) τ) = true
      · have hτ' : compiledTime hk B q_no I (s + 1) = τ := by
          change (if _ : B.isSink (B.stateAt (redGenInst hk I) τ) = true then τ else _) = τ
          simp only [hsink, ↓reduceDIte]
        rw [hτ']
        refine ⟨hle, hreal, ?_, ?_⟩
        · exact compiledThriftyBP_stateAt_succ_sink G hk B hno I s hst hsink
        · intro j hj hr
          obtain ⟨r, hr_lt, hreq⟩ := hcov j hj hr
          exact ⟨r, Nat.lt_succ_of_lt hr_lt, hreq⟩
      · have hsinkf : B.isSink (B.stateAt (redGenInst hk I) τ) = false := by
          cases h : B.isSink (B.stateAt (redGenInst hk I) τ) <;> simp_all
        have hlt : τ < B.haltTime (redGenInst hk I) := by
          by_contra hge
          have hEq : τ = B.haltTime (redGenInst hk I) := by omega
          rw [hEq, B.isSink_stateAt_haltTime (redGenInst hk I)] at hsinkf
          cases hsinkf
        have hτ' : compiledTime hk B q_no I (s + 1) =
            Classical.choose (skipDummies_eq_min_real G hk B q_no I B.size (τ + 1) hlt
              (Nat.le_trans (Nat.sub_le _ _)
                (le_of_lt (B.haltTime_lt_size (redGenInst hk I))))) := by
          change (if _ : B.isSink (B.stateAt (redGenInst hk I) τ) = true then τ else
            if _ : τ < B.haltTime (redGenInst hk I) then _ else τ) = _
          simp only [hsinkf, Bool.false_eq_true, hlt, ↓reduceDIte]
        have hspec :=
          Classical.choose_spec (skipDummies_eq_min_real G hk B q_no I B.size (τ + 1) hlt
            (Nat.le_trans (Nat.sub_le _ _)
              (le_of_lt (B.haltTime_lt_size (redGenInst hk I)))))
        rw [hτ']
        refine ⟨hspec.2.1, hspec.2.2.1, ?_, ?_⟩
        · have hqdv : (queryDEVar? G hk (B.var (B.stateAt (redGenInst hk I) τ))).isSome = true := by
            change isRealOrSink G hk B (B.stateAt (redGenInst hk I) τ) = true at hreal
            unfold isRealOrSink at hreal
            simpa [hsinkf] using hreal
          obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp hqdv
          have hnext_eq :
              B.next (B.stateAt (redGenInst hk I) τ)
                  (encodeWehrElem G hk (.node (deVarNode dv) (I dv))) =
                B.stateAt (redGenInst hk I) (τ + 1) := by
            rw [KWayBP.stateAt_succ]
            unfold KWayBP.step
            rw [hsinkf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [redGenInst_eq_real hk I hdv]
          rw [compiledThriftyBP_stateAt_succ_step G hk B hno I s hst hsinkf hdv, hnext_eq]
          exact hspec.2.2.2.2
        · intro j hj hr
          by_cases hjτ : j < τ
          · obtain ⟨r, hr_lt, hreq⟩ := hcov j hjτ hr
            exact ⟨r, Nat.lt_succ_of_lt hr_lt, hreq⟩
          · by_cases hjeq : j = τ
            · subst hjeq
              exact ⟨s, Nat.lt_succ_self s, rfl⟩
            · have hgt : τ + 1 ≤ j := by omega
              have hfalse := hspec.2.2.2.1 j hgt hj
              rw [hfalse] at hr
              cases hr

/-- Every `compiledThriftyBP` run computes the exact same Boolean output as `B` on `redGenInst hk I`. -/
theorem compiledThriftyBP_eval {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true) (I : DEInput G k) :
    (compiledThriftyBP G hk B hno).eval I = B.eval (redGenInst hk I) := by
  set C := compiledThriftyBP G hk B hno
  obtain ⟨hle, _, hst, _⟩ := compiledTime_spec hk B hno I (C.haltTime I)
  have hcsink : C.isSink (C.stateAt I (C.haltTime I)) = true := C.isSink_stateAt_haltTime I
  have hbsink : B.isSink (B.stateAt (redGenInst hk I) (compiledTime hk B q_no I (C.haltTime I))) =
      true := by
    rw [← hst]
    exact hcsink
  have heq_t : compiledTime hk B q_no I (C.haltTime I) = B.haltTime (redGenInst hk I) := by
    by_contra hne
    have hlt : compiledTime hk B q_no I (C.haltTime I) < B.haltTime (redGenInst hk I) := by omega
    have hf := B.isSink_stateAt_lt_haltTime (redGenInst hk I) hlt
    rw [hbsink] at hf
    cases hf
  unfold KWayBP.eval
  change C.out (C.stateAt I (C.haltTime I)) =
    B.out (B.stateAt (redGenInst hk I) (B.haltTime (redGenInst hk I)))
  rw [hst]
  dsimp only [C]
  rw [compiledThriftyBP_out, heq_t]

-- Inductive `RedGenInv` along any semantic-incremental execution on `redGenInst hk I`.
private theorem semInc_redGenInv_along_trace {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {S : (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k) → Fin (wehrM G.numVerts k)) → Prop}
    (hsem : IsSemanticIncrementalOn B S) {I : DEInput G k} (hSI : S (redGenInst hk I)) :
    ∀ t < B.haltTime (redGenInst hk I),
      RedGenInv hk I (B.var (B.stateAt (redGenInst hk I) t)).1 ∧
      RedGenInv hk I (B.var (B.stateAt (redGenInst hk I) t)).2 ∧
      RedGenInv hk I (redGenInst hk I (B.var (B.stateAt (redGenInst hk I) t))) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      intro ht
      have hinc := hsem (redGenInst hk I) hSI t ht
      have inv_coord : ∀ z : Fin (wehrM G.numVerts k),
          (z.val = 0 ∨ ∃ t' < t, redGenInst hk I (B.var (B.stateAt (redGenInst hk I) t')) = z) →
          RedGenInv hk I z := by
        intro z hz
        rcases hz with hz0 | ⟨t', ht', hteq⟩
        · have hz_eq : z = ⟨0, by unfold wehrM; omega⟩ := Fin.ext hz0
          rw [hz_eq]
          exact redGenInv_zero hk I
        · rw [← hteq]
          exact (ih t' ht' (lt_trans ht' ht)).2.2
      have h1 := inv_coord _ hinc.1
      have h2 := inv_coord _ hinc.2
      exact ⟨h1, h2, redGenInv_step hk I h1 h2⟩

-- When `redGenInst hk I xy = encodeWehrElem G hk (.arc u side a)`, `xy` must come from `dummyAns`
-- with `xy.2 = encodeWehrElem G hk (.node p_side a)`.
private theorem redGenInst_eq_arc_inv {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)}
    {u : Fin G.numVerts} {side : Fin 2} {a : Fin k}
    (heq : redGenInst hk I xy = encodeWehrElem G hk (.arc u side a)) :
    ∃ p₁ p₂, G.parents u = some (p₁, p₂) ∧
      ((side.val = 0 ∧ xy.2 = encodeWehrElem G hk (.node p₁ a)) ∨
       (side.val = 1 ∧ xy.2 = encodeWehrElem G hk (.node p₂ a))) := by
  unfold redGenInst at heq
  cases hq : queryDEVar? G hk xy with
  | some dv =>
      rw [hq] at heq
      dsimp only at heq
      have hinj := encodeWehrElem_inj G hk heq
      cases hinj
  | none =>
      rw [hq] at heq
      dsimp only at heq
      unfold dummyAns at heq
      cases hdx : decodeWehrElem G hk xy.1 with
      | zero =>
          rw [hdx] at heq
          dsimp only at heq
          split_ifs at heq with hlt
          · have hfin : encodeWehrElem G hk (.dummy ⟨xy.2.val, hlt⟩) =
                encodeWehrElem G hk (.arc u side a) := by
              rw [← heq]
              apply Fin.ext
              simp [encodeWehrElem]
            cases encodeWehrElem_inj G hk hfin
          · cases encodeWehrElem_inj G hk heq
      | arc _ _ _ =>
          rw [hdx] at heq
          cases encodeWehrElem_inj G hk heq
      | node _ _ =>
          rw [hdx] at heq
          cases encodeWehrElem_inj G hk heq
      | dummy w =>
          rw [hdx] at heq
          dsimp only at heq
          cases hp : G.parents w with
          | none =>
              rw [hp] at heq
              cases encodeWehrElem_inj G hk heq
          | some ab =>
              rcases ab with ⟨p₁, p₂⟩
              rw [hp] at heq
              dsimp only at heq
              cases hdy : decodeWehrElem G hk xy.2 with
              | zero => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | dummy _ => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | arc _ _ _ => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | node v d =>
                  rw [hdy] at heq
                  dsimp only at heq
                  have hy_eq : xy.2 = encodeWehrElem G hk (.node v d) := by
                    rw [← hdy, encode_decodeWehrElem]
                  split_ifs at heq with hv1 hv2
                  · have hinj := encodeWehrElem_inj G hk heq
                    injection hinj with hu hs hd
                    subst hu hd
                    refine ⟨p₁, p₂, hp, Or.inl ⟨congrArg Fin.val hs.symm, by rw [← hv1]; exact hy_eq⟩⟩
                  · have hinj := encodeWehrElem_inj G hk heq
                    injection hinj with hu hs hd
                    subst hu hd
                    refine ⟨p₁, p₂, hp, Or.inr ⟨congrArg Fin.val hs.symm, by rw [← hv2]; exact hy_eq⟩⟩
                  · cases encodeWehrElem_inj G hk heq

-- When `redGenInst hk I xy = encodeWehrElem G hk (.node v a)` and `RedGenInv` holds on `xy`,
-- `xy` must be a genuine `queryDEVar?` querying vertex `v` and giving `a = deNodeVal I v`.
private theorem redGenInst_eq_node_inv {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (I : DEInput G k)
    {xy : Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)}
    (hx : RedGenInv hk I xy.1) (hy : RedGenInv hk I xy.2)
    {v : Fin G.numVerts} {a : Fin k}
    (heq : redGenInst hk I xy = encodeWehrElem G hk (.node v a)) :
    ∃ dv : DEVar G k, queryDEVar? G hk xy = some dv ∧ deVarNode dv = v ∧ a = deNodeVal I v := by
  have hinv_out := redGenInv_step hk I hx hy
  rw [heq] at hinv_out
  unfold RedGenInv at hinv_out
  rw [decode_encodeWehrElem] at hinv_out
  dsimp only at hinv_out
  unfold redGenInst at heq
  cases hq : queryDEVar? G hk xy with
  | some dv =>
      rw [hq] at heq
      dsimp only at heq
      have hinj := encodeWehrElem_inj G hk heq
      injection hinj with hnode ha
      exact ⟨dv, rfl, hnode, hinv_out⟩
  | none =>
      rw [hq] at heq
      dsimp only at heq
      unfold dummyAns at heq
      cases hdx : decodeWehrElem G hk xy.1 with
      | zero =>
          rw [hdx] at heq
          dsimp only at heq
          split_ifs at heq with hlt
          · have hfin : encodeWehrElem G hk (.dummy ⟨xy.2.val, hlt⟩) =
                encodeWehrElem G hk (.node v a) := by
              rw [← heq]
              apply Fin.ext
              simp [encodeWehrElem]
            cases encodeWehrElem_inj G hk hfin
          · cases encodeWehrElem_inj G hk heq
      | arc _ _ _ =>
          rw [hdx] at heq
          cases encodeWehrElem_inj G hk heq
      | node _ _ =>
          rw [hdx] at heq
          cases encodeWehrElem_inj G hk heq
      | dummy w =>
          rw [hdx] at heq
          dsimp only at heq
          cases hp : G.parents w with
          | none =>
              rw [hp] at heq
              cases encodeWehrElem_inj G hk heq
          | some ab =>
              rcases ab with ⟨p₁, p₂⟩
              rw [hp] at heq
              dsimp only at heq
              cases hdy : decodeWehrElem G hk xy.2 with
              | zero => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | dummy _ => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | arc _ _ _ => rw [hdy] at heq; cases encodeWehrElem_inj G hk heq
              | node _ _ =>
                  rw [hdy] at heq
                  dsimp only at heq
                  split_ifs at heq <;> cases encodeWehrElem_inj G hk heq

/-- If `B` is semantic-incremental on `S_red`, then `compiledThriftyBP G hk B hno` is thrifty
on all `I` whose reduction `redGenInst hk I` belongs to `S_red`. -/
theorem compiledThriftyBP_thriftyOn {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    {q_no : Fin B.size} (hno : B.isSink q_no = true)
    {P : DEInput G k → Prop}
    (hsem : IsSemanticIncrementalOn B (fun T => ∃ I, P I ∧ T = redGenInst hk I)) :
    IsThriftyOn (compiledThriftyBP G hk B hno) P := by
  set C := compiledThriftyBP G hk B hno
  intro I hPI t ht u a₁ a₂ v₁ v₂ hvar hpar
  set T := redGenInst hk I
  have hSI : ∃ I', P I' ∧ T = redGenInst hk I' := ⟨I, hPI, rfl⟩
  obtain ⟨hle, hreal, hst, hcov⟩ := compiledTime_spec hk B hno I t
  set τ := compiledTime hk B q_no I t
  have hcsink_f : C.isSink (C.stateAt I t) = false := C.isSink_stateAt_lt_haltTime I ht
  have hbsink_f : B.isSink (B.stateAt T τ) = false := by
    rw [← hst]
    exact hcsink_f
  have hτ_lt : τ < B.haltTime T := by
    by_contra hge
    have hτ_le : τ ≤ B.haltTime T := hle
    have hEq : τ = B.haltTime T := le_antisymm hτ_le (Nat.le_of_not_lt hge)
    rw [hEq, B.isSink_stateAt_haltTime T] at hbsink_f
    cases hbsink_f
  have hqdv : (queryDEVar? G hk (B.var (B.stateAt T τ))).isSome = true := by
    dsimp only [T] at hbsink_f
    unfold isRealOrSink at hreal
    simp only [hbsink_f, Bool.false_or] at hreal
    exact hreal
  obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp hqdv
  have hdv_eq : dv = .internal u a₁ a₂ := by
    have hv : C.var (C.stateAt I t) = dv := by
      rw [hst]
      dsimp only [C, compiledThriftyBP, compiledBPPre]
      rw [hdv]
    rw [← hvar, hv]
  rw [hdv_eq] at hdv
  have hxy_arc : B.var (B.stateAt T τ) =
      (encodeWehrElem G hk (.arc u.node ⟨0, by omega⟩ a₁),
       encodeWehrElem G hk (.arc u.node ⟨1, by omega⟩ a₂)) := by
    unfold queryDEVar? at hdv
    cases hdx : decodeWehrElem G hk (B.var (B.stateAt T τ)).1 with
    | zero =>
        simp only [hdx] at hdv
        split_ifs at hdv with h1 h2
        · cases hdv
        · cases hdy : decodeWehrElem G hk (B.var (B.stateAt T τ)).2 with
          | zero => simp only [hdy] at hdv; cases hdv
          | dummy _ => simp only [hdy] at hdv; cases hdv
          | arc _ _ _ => simp only [hdy] at hdv; cases hdv
          | node u₂ _ =>
              simp only [hdy] at hdv
              cases hlp : leafPos G u₂ with
              | none => simp only [hlp] at hdv; cases hdv
              | some idx =>
                  simp only [hlp] at hdv
                  split_ifs at hdv
                  cases hdv
    | dummy _ => simp only [hdx] at hdv; cases hdv
    | node _ _ => simp only [hdx] at hdv; cases hdv
    | arc u₁ s₁ b₁ =>
        simp only [hdx] at hdv
        split_ifs at hdv with hs₁
        cases hdy : decodeWehrElem G hk (B.var (B.stateAt T τ)).2 with
        | zero => simp only [hdy] at hdv; cases hdv
        | dummy _ => simp only [hdy] at hdv; cases hdv
        | node _ _ => simp only [hdy] at hdv; cases hdv
        | arc u₂ s₂ b₂ =>
            simp only [hdy] at hdv
            split_ifs at hdv with hu₂
            cases hpu : G.parents u₁ with
            | none => rw [queryInternal_none hpu] at hdv; cases hdv
            | some _ =>
                rw [queryInternal_some hpu] at hdv
                have hinj := Option.some.inj hdv
                injection hinj with hu ha1 ha2
                have hu1_eq : u₁ = u.node := congrArg DEInternal.node hu
                have hs1_eq : s₁ = ⟨0, by omega⟩ := Fin.ext hs₁
                have hs2_eq : s₂ = ⟨1, by omega⟩ := Fin.ext hu₂.2
                ext
                · rw [← encode_decodeWehrElem G hk (B.var (B.stateAt T τ)).1, hdx, hu1_eq, hs1_eq,
                    ha1]
                · rw [← encode_decodeWehrElem G hk (B.var (B.stateAt T τ)).2, hdy, hu₂.1, hu1_eq,
                    hs2_eq, ha2]
  have hinc_τ := hsem T hSI τ hτ_lt
  have htrace := semInc_redGenInv_along_trace hk B hsem hSI
  have trace_arc : ∀ {side : Fin 2} {a : Fin k} {p : Fin G.numVerts},
      ((side.val = 0 ∧ p = v₁) ∨ (side.val = 1 ∧ p = v₂)) →
      (∃ j < τ, T (B.var (B.stateAt T j)) = encodeWehrElem G hk (.arc u.node side a)) →
      a = deNodeVal I p := by
    intro side a p hsp ⟨j, hj_lt, hjeq⟩
    have hj_halt : j < B.haltTime T := lt_trans hj_lt hτ_lt
    have harc := redGenInst_eq_arc_inv hk I hjeq
    obtain ⟨q₁, q₂, hqpar, hqside⟩ := harc
    rw [hpar] at hqpar
    rcases Prod.mk.inj (Option.some.inj hqpar) with ⟨rfl, rfl⟩
    have hy_eq : (B.var (B.stateAt T j)).2 = encodeWehrElem G hk (.node p a) := by
      rcases hsp with ⟨hs0, rfl⟩ | ⟨hs1, rfl⟩
      · rcases hqside with ⟨_, hy⟩ | ⟨hbad, _⟩
        · exact hy
        · omega
      · rcases hqside with ⟨hbad, _⟩ | ⟨_, hy⟩
        · omega
        · exact hy
    have hinc_j := hsem T hSI j hj_halt
    have hy_ne0 : (B.var (B.stateAt T j)).2.val ≠ 0 := by
      rw [hy_eq]
      dsimp only [encodeWehrElem]
      omega
    rcases hinc_j.2 with hbad | ⟨j', hj'_lt, hj'eq⟩
    · exact absurd hbad hy_ne0
    · rw [hy_eq] at hj'eq
      have hj'_halt : j' < B.haltTime T := lt_trans hj'_lt hj_halt
      have hinv_j' := htrace j' hj'_halt
      obtain ⟨_, _, _, ha_eq⟩ :=
        redGenInst_eq_node_inv hk I hinv_j'.1 hinv_j'.2.1 hj'eq
      exact ha_eq
  have hres1 := trace_arc (side := ⟨0, by omega⟩) (a := a₁) (p := v₁) (Or.inl ⟨rfl, rfl⟩) (by
    rcases hinc_τ.1 with h0 | ⟨j, hj, hjeq⟩
    · rw [hxy_arc] at h0
      dsimp only [encodeWehrElem] at h0
      omega
    · refine ⟨j, hj, ?_⟩
      rw [hxy_arc] at hjeq
      exact hjeq)
  have hres2 := trace_arc (side := ⟨1, by omega⟩) (a := a₂) (p := v₂) (Or.inr ⟨rfl, rfl⟩) (by
    rcases hinc_τ.2 with h0 | ⟨j, hj, hjeq⟩
    · rw [hxy_arc] at h0
      dsimp only [encodeWehrElem] at h0
      omega
    · refine ⟨j, hj, ?_⟩
      rw [hxy_arc] at hjeq
      exact hjeq)
  exact ⟨hres1.symm, hres2.symm⟩

/-! ## Section 3: Wehr Theorem 3 (`wehr_semantic_incremental_gen_lb`) -/

/-- **Wehr Theorem 3 (Easy-Inputs Form):** Let `G` be a connected `PebDAG` with `2 ≤ G.numVerts`,
`k ≥ 2`, `p : Nat` with `∀ s, BlackPebblable G s → p ≤ s`, and `m = 3 * k * G.numVerts + G.numVerts + 1`.
Every deterministic `m`-way BP `B` that is semantic-incremental and computes `mGEN m` on
`{redGenInst (by omega) I | IsHardInput I}` satisfies `k ^ p ≤ B.size`. -/
theorem wehr_semantic_incremental_gen_lb_on {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (hsem : IsSemanticIncrementalOn B
      (fun T => ∃ I, IsHardInput I ∧ T = redGenInst (by omega : 1 ≤ k) I))
    (hcorr : B.ComputesOn
      (fun T => ∃ I, IsHardInput I ∧ T = redGenInst (by omega : 1 ≤ k) I)
      (mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert (by omega)))) :
    k ^ p ≤ B.size := by
  have hk1 : 1 ≤ k := by omega
  let I₀ : DEInput G k := hardInputOfVals hk1 (fun _ => ⟨1, hk⟩)
  have hI₀ : IsHardInput I₀ := isHardInput_hardInputOfVals hk1 _
  let T₀ := redGenInst hk1 I₀
  let q_no : Fin B.size := B.stateAt T₀ (B.haltTime T₀)
  have hno : B.isSink q_no = true := B.isSink_stateAt_haltTime T₀
  let C := compiledThriftyBP G hk1 B hno
  have hC_thrifty : IsThriftyOn C IsHardInput :=
    compiledThriftyBP_thriftyOn hk1 B hno hsem
  have hC_corr : C.ComputesOn IsHardInput (DEProblem G k) := by
    intro I hI
    rw [compiledThriftyBP_eval hk1 B hno I]
    rw [hcorr (redGenInst hk1 I) ⟨I, hI, rfl⟩]
    exact Bool.eq_iff_iff.mpr (redGenInst_correct hk1 I)
  have hlb := thrifty_bp_easyinputs_lower_bound hc h2 hk C hC_thrifty hC_corr p hp
  simpa [C, compiledThriftyBP] using hlb

/-- **Wehr Theorem 3 (`wehr_semantic_incremental_gen_lb`):** Every full-domain deterministic
semantic-incremental `(3 * k * n + n + 1)`-way branching program computing `mGEN` has at least
`k ^ p` states, where `p` lower-bounds black pebbling of a connected `n`-vertex `PebDAG` (`n ≥ 2`). -/
theorem wehr_semantic_incremental_gen_lb {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (hsem : IsSemanticIncremental B)
    (hcorr : B.Computes (mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert (by omega)))) :
    k ^ p ≤ B.size :=
  wehr_semantic_incremental_gen_lb_on hc h2 hk p hp B
    (fun T _ => hsem T trivial) (fun T _ => hcorr T)

/-! ## Section 4: Unconditional `2 ^ Ω(m / log m)` Lower Bound via `[PTC76]` (Corollary 1) -/

/-- Ancestor-restricted `[PTC76]` DAG at parameter `t`: connected, `ancSubDAG_blackPebblable`
preserves the `Ω(t / log t)` black-pebbling lower bound, and `ptcPebDAG_numVerts_le` bounds size. -/
noncomputable def ptcAncDAG (t : Nat) : PebDAG :=
  ancSubDAG (ptcPebDAG t)

-- Elementary exponential bound `(L + 1)^2 ≤ 4 * 2^L` for all `L : Nat`.
private theorem sq_succ_le_four_mul_pow : ∀ L : Nat, (L + 1) * (L + 1) ≤ 4 * 2 ^ L
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | L + 3 => by
      have ih := sq_succ_le_four_mul_pow (L + 2)
      have hquad : (L + 4) * (L + 4) ≤ 2 * ((L + 3) * (L + 3)) := by nlinarith
      calc (L + 4) * (L + 4)
          ≤ 2 * ((L + 3) * (L + 3)) := hquad
        _ ≤ 2 * (4 * 2 ^ (L + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (L + 3) := by rw [pow_succ]; ring

-- ` (Nat.log 2 t + 1)^2 ≤ 4 * t ` for all `t ≥ 1`.
private theorem log2_succ_sq_le_four_mul {t : Nat} (ht : 1 ≤ t) :
    (Nat.log 2 t + 1) * (Nat.log 2 t + 1) ≤ 4 * t := by
  have hpow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
  calc (Nat.log 2 t + 1) * (Nat.log 2 t + 1)
      ≤ 4 * 2 ^ Nat.log 2 t := sq_succ_le_four_mul_pow (Nat.log 2 t)
    _ ≤ 4 * t := Nat.mul_le_mul_left 4 hpow

-- Log bound `t ≤ m * m → Nat.log 2 t + 1 ≤ 2 * (Nat.log 2 m + 1)` for `m ≥ 1`, `t ≥ 1`.
private theorem log2_succ_le_two_mul_of_le_sq {t m : Nat} (hm : 1 ≤ m) (hle : t ≤ m * m) :
    Nat.log 2 t + 1 ≤ 2 * (Nat.log 2 m + 1) := by
  have hlt_m : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hlt_sq : m * m < 2 ^ (2 * Nat.log 2 m + 2) := by
    calc m * m
        < m * 2 ^ (Nat.log 2 m + 1) := Nat.mul_lt_mul_of_pos_left hlt_m hm
      _ < 2 ^ (Nat.log 2 m + 1) * 2 ^ (Nat.log 2 m + 1) :=
          Nat.mul_lt_mul_of_pos_right hlt_m (Nat.pow_pos (by omega))
      _ = 2 ^ (2 * Nat.log 2 m + 2) := by rw [← pow_add]; congr 1; omega
  have hlog_sq : Nat.log 2 (m * m) < 2 * Nat.log 2 m + 2 :=
    (Nat.log_lt_iff_lt_pow (by omega) (by nlinarith)).mpr hlt_sq
  have hlog_mono : Nat.log 2 t ≤ Nat.log 2 (m * m) := Nat.log_mono_right hle
  omega

/-- **Wehr Corollary 1 (Unconditional Exponential Lower Bound for `mGEN`):**
With explicit constant `C = 22960240`, for every `N : Nat` there exists `m ≥ N` (`m ≥ 2`) such
that every deterministic semantic-incremental `m`-way branching program `B` solving `mGEN m` has
size at least `2 ^ (m / (C * (Nat.log 2 m + 1)))`. -/
theorem wehr_corollary1_infinitely_many_gen (N : Nat) :
    ∃ m : Nat, N ≤ m ∧ ∃ hm : 2 ≤ m,
      ∀ B : KWayBP (Fin m × Fin m) m,
        IsSemanticIncremental B → B.Computes (mGEN m hm) →
        2 ^ (m / (22960240 * (Nat.log 2 m + 1))) ≤ B.size := by
  let t : Nat := max 65 (N * N)
  have ht65 : 65 ≤ t := le_max_left 65 (N * N)
  have htNN : N * N ≤ t := le_max_right 65 (N * N)
  let G := ptcAncDAG t
  let n := G.numVerts
  let p := pebCost G
  have hbp_G_n : BlackPebblable (ptcPebDAG t) n :=
    ancSubDAG_blackPebblable (blackPebblable_numVerts G)
  have hlb_n : t ≤ 2 * (n + 1) * (Nat.log 2 t + 1) :=
    ptc_black_pebbling_omega_n_over_log_n t n hbp_G_n
  have hlog_sq : (Nat.log 2 t + 1) * (Nat.log 2 t + 1) ≤ 4 * t :=
    log2_succ_sq_le_four_mul (by omega)
  have htn_sq : t * t ≤ 16 * (n + 1) * (n + 1) * t := by
    calc t * t
        ≤ (2 * (n + 1) * (Nat.log 2 t + 1)) * (2 * (n + 1) * (Nat.log 2 t + 1)) :=
          Nat.mul_le_mul hlb_n hlb_n
      _ = 4 * (n + 1) * (n + 1) * ((Nat.log 2 t + 1) * (Nat.log 2 t + 1)) := by ring
      _ ≤ 4 * (n + 1) * (n + 1) * (4 * t) := Nat.mul_le_mul_left _ hlog_sq
      _ = 16 * (n + 1) * (n + 1) * t := by ring
  have ht_n_sq : t ≤ 16 * (n + 1) * (n + 1) := by
    have hmul : t * t ≤ (16 * (n + 1) * (n + 1)) * t := htn_sq
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have h2n : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    nlinarith
  let m := wehrM n 2
  have hm_eq : m = 7 * n + 1 := by
    unfold m wehrM
    omega
  have hm_ge : 4 * (n + 1) ≤ m := by omega
  have ht_msq : t ≤ m * m := by
    calc t ≤ 16 * (n + 1) * (n + 1) := ht_n_sq
      _ = (4 * (n + 1)) * (4 * (n + 1)) := by ring
      _ ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
  have hNm : N ≤ m := by nlinarith
  have hm2 : 2 ≤ m := two_le_wehrM G.hasVert (by omega)
  have hbp_G_p : BlackPebblable (ptcPebDAG t) p :=
    ancSubDAG_blackPebblable (blackPebblable_pebCost G)
  have hlb_p : t ≤ 2 * (p + 1) * (Nat.log 2 t + 1) :=
    ptc_black_pebbling_omega_n_over_log_n t p hbp_G_p
  have h2p : 2 ≤ p := by
    by_contra hlt
    have hp1 : p ≤ 1 := by omega
    have h4l : t ≤ 4 * (Nat.log 2 t + 1) := by nlinarith
    have hsq : t * t ≤ 16 * ((Nat.log 2 t + 1) * (Nat.log 2 t + 1)) := by nlinarith
    have h64 : t * t ≤ 64 * t := by nlinarith
    have ht64 : t ≤ 64 := Nat.le_of_mul_le_mul_right h64 (by omega)
    omega
  have hn_ub : n ≤ 205002 * (t + 1) :=
    le_trans (ancSubDAG_numVerts_le (ptcPebDAG t)) (ptcPebDAG_numVerts_le t)
  have hlog_m : Nat.log 2 t + 1 ≤ 2 * (Nat.log 2 m + 1) :=
    log2_succ_le_two_mul_of_le_sq (by omega) ht_msq
  have hm_ub : m ≤ 2870028 * t := by
    have : 1435015 ≤ 1435014 * t := by omega
    omega
  have hm_div : m / (22960240 * (Nat.log 2 m + 1)) ≤ p := by
    apply Nat.div_le_of_le_mul
    have hp_plus : p + 1 ≤ 2 * p := by omega
    have h1 : t ≤ 8 * p * (Nat.log 2 m + 1) := by
      calc t ≤ 2 * (p + 1) * (Nat.log 2 t + 1) := hlb_p
        _ ≤ 2 * (2 * p) * (2 * (Nat.log 2 m + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp_plus) hlog_m
        _ = 8 * p * (Nat.log 2 m + 1) := by ring
    calc m ≤ 2870028 * t := hm_ub
      _ ≤ 2870028 * (8 * p * (Nat.log 2 m + 1)) := Nat.mul_le_mul_left _ h1
      _ = 22960224 * (Nat.log 2 m + 1) * p := by ring
      _ ≤ 22960240 * (Nat.log 2 m + 1) * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨m, hNm, hm2, fun B hsem hcorr => ?_⟩
  have hlb := wehr_semantic_incremental_gen_lb (ancSubDAG_connected (ptcPebDAG t))
    h2n (by omega : 2 ≤ 2) p (fun s hs => pebCost_le hs) B hsem hcorr
  have hpow_mono : 2 ^ (m / (22960240 * (Nat.log 2 m + 1))) ≤ 2 ^ p :=
    Nat.pow_le_pow_right (by omega) hm_div
  exact le_trans hpow_mono hlb

end WehrGENLowerBoundTheorem

end PNP
