/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Kildall73SemilatticeCFGCore

set_option autoImplicit false

/-!
# Kildall (1973) Worklist Algorithm, Maximum Fixed Point (`MFP`), and Soundness (`MFP ≤ MOP`)

This module formalizes the executable worklist algorithm, Lyapunov termination proofs,
maximum-fixed-point (`MFP`) optimality, chaotic round-based iteration equivalence, and
Kildall's Fundamental Soundness Theorem (`MFP ≤ MOP`) from Gary A. Kildall,
*"A unified approach to global program optimization"*, *Proceedings of the 1st Annual ACM
SIGACT-SIGPLAN Symposium on Principles of Programming Languages (POPL '73)*, pp. 194–206 (1973),
`doi:10.1145/512927.512945`.

## Main Components

1. **Post-Fixpoints and the Global Dataflow Operator (`dataflowOp`):**
   Defines `IsPostFixpoint df st` (`st entry ≤ entryFact` and `st v ≤ transfer u v (st u)` on
   every CFG edge `u → v`), characterizes post-fixpoints via the monotone operator
   `dataflowOp df`, and proves by path induction that every post-fixpoint of a monotone framework
   lies below `MOP` (`postFixpoint_le_mop`).
2. **Executable Kildall Worklist Algorithm (`kildallStep`, `kildallWorklist`):**
   Implements Kildall's deduplicated worklist algorithm over `(val : Fin n → L, wl : List (Fin n),
   updates : Nat)` with two explicit Lyapunov bounds:
   - **Strict Lattice-Update Bound (`kildallWorklist_updates_le`):** Total strict lattice updates
     are strictly bounded by `|V| · H = n * df.lat.maxHeight` via conservation of
     `potential val + updates`.
   - **Total Worklist Termination (`kildallWorklist_terminates`):** Every non-empty worklist pop
     strictly decreases `worklistMeasure ws = potential ws.val + ws.wl.length`, guaranteeing empty
     worklist termination within `n * (df.lat.maxHeight + 1)` pops.
3. **Soundness, Greatest Post-Fixpoint Optimality, and Exact Fixed Point:**
   Proves `mfp_isPostFixpoint`, `mfp_greatest_postFixpoint` (for every monotone framework),
   `mfp_isFixedPoint` (`dataflowOp df (mfp df) v = mfp df v` for all `v`), and
   `kildall_mfp_le_mop` (`MFP u ≤ MOP u` for every monotone framework and node `u`).
4. **Exact `|V| · H` Round-Based Convergence (`kildallIter`):**
   Proves that synchronous Kleene/Kildall iteration from `initVal df` stabilizes to an exact
   fixed point in at most `n * df.lat.maxHeight` rounds (`kildallIter_isFixedPoint`) and
   computes the exact same `MFP` as the executable worklist (`mfp_eq_kildallIter`).

## Historical Context and Prior Art

- **Gary A. Kildall (1973, POPL '73, `doi:10.1145/512927.512945`):** Introduced the worklist
  algorithm (Algorithm A), proved termination under finite descending chains, and established
  that the resulting maximum fixed point safely approximates `MOP` (`MFP ≤ MOP`) for all
  monotone (order-preserving) optimizing functions.
- **John B. Kam & Jeffrey D. Ullman (1977):** Analyzed iterative algorithms over general
  monotone frameworks and tightened convergence analyses via reverse postorder traversals.
- **Prior Mechanizations:** Executable Kildall worklist solvers and soundness/optimality proofs
  have been mechanized in CompCert (`backend/Kildall.v`) and Isabelle/HOL (`Jinja`/`DataFlow`).
-/

namespace PNP.Kildall73WorklistMFPAndMOPCore

open PNP.Kildall73SemilatticeCFGCore

/-! ## Section 1: Post-Fixpoints, Exact Fixed Points, and Global Dataflow Operator -/

section PostFixpoints

variable {n : Nat} {L : Type} (df : DataflowFramework n L)

/-- A node valuation `st : Fin n → L` is a post-fixpoint (also called a safe / consistent
dataflow assignment) when `st entry ≤ entryFact` and `st v ≤ transfer u v (st u)` on every
directed CFG edge `u → v`. -/
def IsPostFixpoint (st : Fin n → L) : Prop :=
  df.lat.le (st df.cfg.entry) df.entryFact ∧
  ∀ u v : Fin n, df.cfg.HasEdge u v → df.lat.le (st v) (df.transfer u v (st u))

/-- Global one-step dataflow operator `F(st)(v)`: meets the entry fact (at `entry`, else `⊤`)
with `transfer u v (st u)` over all incoming predecessors `u` of `v`. -/
def dataflowOp (st : Fin n → L) (v : Fin n) : L :=
  df.lat.meet
    (if v = df.cfg.entry then df.entryFact else df.lat.top)
    (df.lat.listMeet ((df.cfg.preds v).map (fun u => df.transfer u v (st u))))

/-- A valuation `st` is an exact fixed point of the dataflow equations when
`dataflowOp df st v = st v` for every node `v`. -/
def IsFixedPoint (st : Fin n → L) : Prop :=
  ∀ v : Fin n, dataflowOp df st v = st v

/-- `IsPostFixpoint df st` holds if and only if `st ≤ dataflowOp df st` pointwise. -/
theorem isPostFixpoint_iff_le_dataflowOp (st : Fin n → L) :
    IsPostFixpoint df st ↔ df.lat.StateLe st (dataflowOp df st) := by
  constructor
  · intro ⟨hentry, hedge⟩ v
    refine df.lat.le_meet ?_ ?_
    · by_cases hv : v = df.cfg.entry
      · subst hv; simpa using hentry
      · simp [hv, df.lat.le_top]
    · refine df.lat.le_listMeet (fun y hy => ?_)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact hedge u v ((df.cfg.mem_preds_iff u v).mp hu)
  · intro hle
    refine ⟨?_, ?_⟩
    · have h0 := hle df.cfg.entry
      have h1 := df.lat.le_trans h0 (df.lat.meet_le_left _ _)
      simpa using h1
    · intro u v huv
      have h0 := hle v
      have h1 := df.lat.le_trans h0 (df.lat.meet_le_right _ _)
      have hmem : df.transfer u v (st u) ∈
          (df.cfg.preds v).map (fun x => df.transfer x v (st x)) :=
        List.mem_map.mpr ⟨u, (df.cfg.mem_preds_iff u v).mpr huv, rfl⟩
      exact df.lat.le_trans h1 (df.lat.listMeet_le hmem)

/-- The global dataflow operator `dataflowOp df` is monotone whenever `df.IsMonotone`. -/
theorem dataflowOp_monotone (hm : df.IsMonotone) {s₁ s₂ : Fin n → L}
    (hle : df.lat.StateLe s₁ s₂) :
    df.lat.StateLe (dataflowOp df s₁) (dataflowOp df s₂) := by
  intro v
  refine df.lat.meet_mono (df.lat.le_refl _) ?_
  refine df.lat.le_listMeet (fun y hy => ?_)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
  have huv : df.cfg.HasEdge u v := (df.cfg.mem_preds_iff u v).mp hu
  have hmem : df.transfer u v (s₁ u) ∈
      (df.cfg.preds v).map (fun x => df.transfer x v (s₁ x)) :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  exact df.lat.le_trans (df.lat.listMeet_le hmem) (hm u v huv _ _ (hle u))

/-- Every exact fixed point is a post-fixpoint. -/
theorem IsFixedPoint.isPostFixpoint {st : Fin n → L} (hfp : IsFixedPoint df st) :
    IsPostFixpoint df st :=
  (isPostFixpoint_iff_le_dataflowOp df st).mpr (fun v => by rw [hfp v]; exact df.lat.le_refl _)

/-- **Knaster–Tarski Fixed-Point Property for Greatest Post-Fixpoints:** any post-fixpoint `g`
that lies above every other post-fixpoint of a monotone framework is an exact fixed point of
`dataflowOp df`. -/
theorem isFixedPoint_of_greatest_postFixpoint (hm : df.IsMonotone) {g : Fin n → L}
    (hpost : IsPostFixpoint df g)
    (hgreat : ∀ h : Fin n → L, IsPostFixpoint df h → df.lat.StateLe h g) :
    IsFixedPoint df g := by
  have hg_le : df.lat.StateLe g (dataflowOp df g) :=
    (isPostFixpoint_iff_le_dataflowOp df g).mp hpost
  have hFg_post : IsPostFixpoint df (dataflowOp df g) :=
    (isPostFixpoint_iff_le_dataflowOp df (dataflowOp df g)).mpr
      (dataflowOp_monotone df hm hg_le)
  have hFg_le : df.lat.StateLe (dataflowOp df g) g := hgreat (dataflowOp df g) hFg_post
  intro v
  exact df.lat.le_antisymm (hFg_le v) (hg_le v)

/-- **Path-Induction Soundness Lemma:** every post-fixpoint `st` of a monotone framework lies
below `pathTransfer p entryFact` along every path `p : entry →* u`. -/
theorem postFixpoint_le_pathTransfer (hm : df.IsMonotone) {st : Fin n → L}
    (hpost : IsPostFixpoint df st) :
    ∀ {u : Fin n} (p : CFGPath df.cfg df.cfg.entry u),
      df.lat.le (st u) (df.pathTransfer p df.entryFact)
  | _, .nil => hpost.1
  | _, .snoc p h =>
    df.lat.le_trans (hpost.2 _ _ h)
      (hm _ _ h _ _ (postFixpoint_le_pathTransfer hm hpost p))

/-- Every post-fixpoint of a monotone framework safely under-approximates `MOP` at every node. -/
theorem postFixpoint_le_mop (hm : df.IsMonotone) {st : Fin n → L}
    (hpost : IsPostFixpoint df st) (u : Fin n) :
    df.lat.le (st u) (df.mop u) :=
  df.le_mop_of_forall_paths (fun p => postFixpoint_le_pathTransfer df hm hpost p)

end PostFixpoints

/-! ## Section 2: Executable Kildall Worklist Algorithm and Termination Bounds -/

/-- Runtime state of Kildall's worklist algorithm: current node valuation `val`, deduplicated
worklist `wl` of nodes whose outgoing edges need propagation, and exact strict-update counter
`updates`. -/
structure WorklistState (n : Nat) (L : Type) where
  -- Current lattice assignment at each CFG node.
  val : Fin n → L
  -- Pending worklist of nodes to propagate from.
  wl : List (Fin n)
  -- Count of strict lattice updates performed so far.
  updates : Nat

section WorklistAlgorithm

variable {n : Nat} {L : Type} (df : DataflowFramework n L)

/-- Initial optimistic valuation: `entryFact` at `cfg.entry` and `⊤` at all other nodes. -/
def initVal : Fin n → L :=
  fun u => if u = df.cfg.entry then df.entryFact else df.lat.top

/-- Initial worklist state seeding all `n` nodes with `initVal df` and `0` updates. -/
def initWorklistState : WorklistState n L :=
  ⟨initVal df, List.finRange n, 0⟩

/-- Relax a single outgoing edge `u → v` using the captured valuation `valU` at `u`. If
`ws.val v ⊓ transfer u v valU` strictly lowers `ws.val v`, update `val v`, enqueue `v` if not
already on the worklist, and increment `updates`. -/
def relaxEdge (u v : Fin n) (valU : L) (ws : WorklistState n L) : WorklistState n L :=
  letI : DecidableEq L := df.lat.decEq
  let cand := df.lat.meet (ws.val v) (df.transfer u v valU)
  if cand = ws.val v then ws
  else ⟨fnUpdate ws.val v cand, if v ∈ ws.wl then ws.wl else v :: ws.wl, ws.updates + 1⟩

/-- Relax all edges from `u` to targets in `succs` using `valU`. -/
def relaxSuccs (u : Fin n) (valU : L) : List (Fin n) → WorklistState n L → WorklistState n L
  | [], ws => ws
  | v :: vs, ws => relaxSuccs u valU vs (relaxEdge df u v valU ws)

/-- One step of Kildall's worklist algorithm: pop the head node `u` of `ws.wl` and relax all
its outgoing edges `df.cfg.succs u`. -/
def kildallStep (ws : WorklistState n L) : WorklistState n L :=
  match ws.wl with
  | [] => ws
  | u :: rest => relaxSuccs df u (ws.val u) (df.cfg.succs u) ⟨ws.val, rest, ws.updates⟩

/-- Fuel-bounded execution of Kildall's worklist loop, halting early as soon as `ws.wl = []`. -/
def kildallWorklistFuel : Nat → WorklistState n L → WorklistState n L
  | 0, ws => ws
  | k + 1, ws =>
    match ws.wl with
    | [] => ws
    | _ :: _ => kildallWorklistFuel k (kildallStep df ws)

/-- Canonical executable Kildall worklist execution with guaranteed sufficient fuel
`n * (maxHeight + 1)` (`|V| · (H + 1)`). -/
def kildallWorklist : WorklistState n L :=
  kildallWorklistFuel df (n * (df.lat.maxHeight + 1)) (initWorklistState df)

/-- Computed **Maximum Fixed Point (`MFP`)** returned by Kildall's worklist algorithm. -/
def mfp : Fin n → L :=
  (kildallWorklist df).val

/-! ### Elementary `relaxEdge` and `relaxSuccs` Properties -/

/-- `relaxEdge` only lowers (or leaves unchanged) the node valuation pointwise. -/
theorem relaxEdge_val_le (u v : Fin n) (valU : L) (ws : WorklistState n L) :
    df.lat.StateLe (relaxEdge df u v valU ws).val ws.val := by
  letI : DecidableEq L := df.lat.decEq
  unfold relaxEdge
  dsimp only
  split
  · exact df.lat.stateLe_refl ws.val
  · intro w
    by_cases hwv : w = v
    · subst hwv; simpa using df.lat.meet_le_left (ws.val w) (df.transfer u w valU)
    · simp [hwv, df.lat.le_refl]

/-- `relaxEdge` never removes any node already present in `ws.wl`. -/
theorem relaxEdge_wl_subset (u v : Fin n) (valU : L) (ws : WorklistState n L) {x : Fin n}
    (hx : x ∈ ws.wl) : x ∈ (relaxEdge df u v valU ws).wl := by
  letI : DecidableEq L := df.lat.decEq
  unfold relaxEdge
  dsimp only
  split
  · exact hx
  · dsimp only
    split
    · exact hx
    · exact List.mem_cons_of_mem _ hx

/-- Any node absent from the worklist after `relaxEdge` retained its exact previous valuation. -/
theorem relaxEdge_val_eq_of_not_mem_wl (u v : Fin n) (valU : L) (ws : WorklistState n L)
    {x : Fin n} (hx : x ∉ (relaxEdge df u v valU ws).wl) :
    (relaxEdge df u v valU ws).val x = ws.val x := by
  letI : DecidableEq L := df.lat.decEq
  unfold relaxEdge at hx ⊢
  dsimp only at hx ⊢
  split at hx
  · rename_i heq
    simp [heq]
  · rename_i hne
    simp only [hne, ↓reduceIte]
    have hxv : x ≠ v := by
      intro hEq
      subst hEq
      dsimp only at hx
      split at hx
      · rename_i hmem; exact hx hmem
      · exact hx (List.mem_cons_self ..)
    simp [hxv]

/-- After `relaxEdge df u v valU ws`, the valuation at `v` lies below `transfer u v valU`. -/
theorem relaxEdge_le_transfer (u v : Fin n) (valU : L) (ws : WorklistState n L) :
    df.lat.le ((relaxEdge df u v valU ws).val v) (df.transfer u v valU) := by
  letI : DecidableEq L := df.lat.decEq
  unfold relaxEdge
  dsimp only
  split
  · rename_i heq
    exact df.lat.le_iff_meet_eq_left.mpr heq
  · simpa using df.lat.meet_le_right (ws.val v) (df.transfer u v valU)

/-- Potential-plus-updates conservation under `relaxEdge`: every strict update increments
`updates` by `1` while strictly lowering `potential` by at least `1`. -/
theorem relaxEdge_potential_add_updates_le (u v : Fin n) (valU : L) (ws : WorklistState n L) :
    df.lat.potential (relaxEdge df u v valU ws).val + (relaxEdge df u v valU ws).updates ≤
      df.lat.potential ws.val + ws.updates := by
  letI : DecidableEq L := df.lat.decEq
  unfold relaxEdge
  dsimp only
  split
  · exact Nat.le_refl _
  · rename_i hne
    have hlt := df.lat.potential_update_lt ws.val v
      (df.lat.meet (ws.val v) (df.transfer u v valU))
      (df.lat.meet_le_left _ _) hne
    dsimp only
    omega

/-- Lyapunov measure `potential ws.val + ws.wl.length` for total worklist pop termination. -/
def worklistMeasure (ws : WorklistState n L) : Nat :=
  df.lat.potential ws.val + ws.wl.length

/-- `relaxEdge` never increases `worklistMeasure`: any `+1` growth in `wl.length` is paid for
by a strict drop of at least `1` in `potential ws.val`. -/
theorem relaxEdge_measure_le (u v : Fin n) (valU : L) (ws : WorklistState n L) :
    worklistMeasure df (relaxEdge df u v valU ws) ≤ worklistMeasure df ws := by
  letI : DecidableEq L := df.lat.decEq
  unfold worklistMeasure relaxEdge
  dsimp only
  split
  · exact Nat.le_refl _
  · rename_i hne
    have hlt := df.lat.potential_update_lt ws.val v
      (df.lat.meet (ws.val v) (df.transfer u v valU))
      (df.lat.meet_le_left _ _) hne
    dsimp only
    split
    · omega
    · simp only [List.length_cons]; omega

/-- `relaxSuccs` only lowers (or leaves unchanged) the valuation pointwise. -/
theorem relaxSuccs_val_le (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L),
      df.lat.StateLe (relaxSuccs df u valU succs ws).val ws.val
  | [], ws => df.lat.stateLe_refl ws.val
  | v :: vs, ws =>
    df.lat.stateLe_trans
      (relaxSuccs_val_le u valU vs (relaxEdge df u v valU ws))
      (relaxEdge_val_le df u v valU ws)

/-- `relaxSuccs` never removes any node already present in `ws.wl`. -/
theorem relaxSuccs_wl_subset (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L) {x : Fin n},
      x ∈ ws.wl → x ∈ (relaxSuccs df u valU succs ws).wl
  | [], _, _, hx => hx
  | v :: vs, ws, _, hx =>
    relaxSuccs_wl_subset u valU vs (relaxEdge df u v valU ws)
      (relaxEdge_wl_subset df u v valU ws hx)

/-- Any node absent from the worklist after `relaxSuccs` retained its exact valuation. -/
theorem relaxSuccs_val_eq_of_not_mem_wl (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L) {x : Fin n},
      x ∉ (relaxSuccs df u valU succs ws).wl →
      (relaxSuccs df u valU succs ws).val x = ws.val x
  | [], _, _, _ => rfl
  | v :: vs, ws, x, hx => by
    have h1 := relaxSuccs_val_eq_of_not_mem_wl u valU vs (relaxEdge df u v valU ws) hx
    have hx_mid : x ∉ (relaxEdge df u v valU ws).wl :=
      fun hmem => hx (relaxSuccs_wl_subset df u valU vs (relaxEdge df u v valU ws) hmem)
    have h2 := relaxEdge_val_eq_of_not_mem_wl df u v valU ws hx_mid
    exact h1.trans h2

/-- For every target `v ∈ succs`, `relaxSuccs df u valU succs ws` sets `val v ≤ transfer u v valU`. -/
theorem relaxSuccs_le_transfer (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L) {v : Fin n},
      v ∈ succs → df.lat.le ((relaxSuccs df u valU succs ws).val v) (df.transfer u v valU)
  | [], _, _, hv => nomatch hv
  | w :: ws_list, st, v, hv => by
    rcases List.mem_cons.mp hv with rfl | htail
    · exact df.lat.le_trans
        (relaxSuccs_val_le df u valU ws_list (relaxEdge df u v valU st) v)
        (relaxEdge_le_transfer df u v valU st)
    · exact relaxSuccs_le_transfer u valU ws_list (relaxEdge df u w valU st) htail

/-- `relaxSuccs` conserves `potential ws.val + ws.updates`. -/
theorem relaxSuccs_potential_add_updates_le (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L),
      df.lat.potential (relaxSuccs df u valU succs ws).val +
        (relaxSuccs df u valU succs ws).updates ≤
      df.lat.potential ws.val + ws.updates
  | [], _ => Nat.le_refl _
  | v :: vs, ws =>
    Nat.le_trans
      (relaxSuccs_potential_add_updates_le u valU vs (relaxEdge df u v valU ws))
      (relaxEdge_potential_add_updates_le df u v valU ws)

/-- `relaxSuccs` never increases `worklistMeasure`. -/
theorem relaxSuccs_measure_le (u : Fin n) (valU : L) :
    ∀ (succs : List (Fin n)) (ws : WorklistState n L),
      worklistMeasure df (relaxSuccs df u valU succs ws) ≤ worklistMeasure df ws
  | [], _ => Nat.le_refl _
  | v :: vs, ws =>
    Nat.le_trans
      (relaxSuccs_measure_le u valU vs (relaxEdge df u v valU ws))
      (relaxEdge_measure_le df u v valU ws)

/-! ### Termination and `≤ |V| · H` Strict Update Bound -/

/-- Every worklist step conserves `potential ws.val + ws.updates`. -/
theorem kildallStep_potential_add_updates_le (ws : WorklistState n L) :
    df.lat.potential (kildallStep df ws).val + (kildallStep df ws).updates ≤
      df.lat.potential ws.val + ws.updates := by
  unfold kildallStep
  cases hwl : ws.wl with
  | nil => exact Nat.le_refl _
  | cons u rest =>
    exact relaxSuccs_potential_add_updates_le df u (ws.val u) (df.cfg.succs u)
      ⟨ws.val, rest, ws.updates⟩

/-- Every non-empty worklist pop strictly decreases `worklistMeasure` by at least `1`. -/
theorem kildallStep_measure_lt (ws : WorklistState n L) (hne : ws.wl ≠ []) :
    worklistMeasure df (kildallStep df ws) < worklistMeasure df ws := by
  unfold kildallStep
  cases hwl : ws.wl with
  | nil => exact False.elim (hne hwl)
  | cons u rest =>
    have h1 := relaxSuccs_measure_le df u (ws.val u) (df.cfg.succs u) ⟨ws.val, rest, ws.updates⟩
    have h2 : worklistMeasure df ⟨ws.val, rest, ws.updates⟩ < worklistMeasure df ws := by
      simp [worklistMeasure, hwl]
    exact Nat.lt_of_le_of_lt h1 h2

/-- Fuel-bounded execution conserves `potential ws.val + ws.updates`. -/
theorem kildallWorklistFuel_potential_add_updates_le :
    ∀ (fuel : Nat) (ws : WorklistState n L),
      df.lat.potential (kildallWorklistFuel df fuel ws).val +
        (kildallWorklistFuel df fuel ws).updates ≤
      df.lat.potential ws.val + ws.updates
  | 0, _ => Nat.le_refl _
  | k + 1, ws => by
    unfold kildallWorklistFuel
    cases hwl : ws.wl with
    | nil => exact Nat.le_refl _
    | cons u rest =>
      exact Nat.le_trans
        (kildallWorklistFuel_potential_add_updates_le k (kildallStep df ws))
        (kildallStep_potential_add_updates_le df ws)

/-- Whenever `fuel ≥ worklistMeasure df ws`, `kildallWorklistFuel` terminates with an empty
worklist. -/
theorem kildallWorklistFuel_terminates :
    ∀ (fuel : Nat) (ws : WorklistState n L),
      worklistMeasure df ws ≤ fuel → (kildallWorklistFuel df fuel ws).wl = []
  | 0, ws, hle => by
    have hlen : ws.wl.length = 0 := by
      unfold worklistMeasure at hle; omega
    exact List.eq_nil_of_length_eq_zero hlen
  | k + 1, ws, hle => by
    unfold kildallWorklistFuel
    cases hwl : ws.wl with
    | nil => exact hwl
    | cons u rest =>
      have hlt : worklistMeasure df (kildallStep df ws) < worklistMeasure df ws :=
        kildallStep_measure_lt df ws (by simp [hwl])
      exact kildallWorklistFuel_terminates k (kildallStep df ws) (by omega)

/-- **Strict Termination Theorem:** Kildall's worklist algorithm always terminates with an empty
worklist within `n * (maxHeight + 1)` pops. -/
theorem kildallWorklist_terminates : (kildallWorklist df).wl = [] := by
  refine kildallWorklistFuel_terminates df (n * (df.lat.maxHeight + 1)) (initWorklistState df) ?_
  have hpot := df.lat.potential_le_mul_maxHeight (initVal df)
  unfold worklistMeasure initWorklistState
  simp only [List.length_finRange, Nat.mul_add, Nat.mul_one]
  omega

/-- **Kildall `|V| · H` Strict Lattice-Update Bound:** Across the entire execution of
`kildallWorklist df`, the total number of strict lattice updates is at most `n * maxHeight`
(`|V| · H`). -/
theorem kildallWorklist_updates_le :
    (kildallWorklist df).updates ≤ n * df.lat.maxHeight := by
  have hcons := kildallWorklistFuel_potential_add_updates_le df
    (n * (df.lat.maxHeight + 1)) (initWorklistState df)
  have hpot := df.lat.potential_le_mul_maxHeight (initVal df)
  change df.lat.potential (kildallWorklist df).val + (kildallWorklist df).updates ≤
    df.lat.potential (initVal df) + 0 at hcons
  omega

/-! ## Section 3: Soundness, Optimality, Fixed-Point Property, and `MFP ≤ MOP` -/

/-- Core worklist invariant: the entry node lies below `entryFact`, and every node not currently
pending on `ws.wl` has all of its outgoing edges satisfied. -/
def WorklistInv (ws : WorklistState n L) : Prop :=
  df.lat.le (ws.val df.cfg.entry) df.entryFact ∧
  ∀ u v : Fin n, df.cfg.HasEdge u v → u ∉ ws.wl →
    df.lat.le (ws.val v) (df.transfer u v (ws.val u))

/-- The initial worklist state satisfies `WorklistInv` (all nodes are pending initially). -/
theorem initWorklistState_inv : WorklistInv df (initWorklistState df) := by
  refine ⟨?_, ?_⟩
  · simp [initWorklistState, initVal, df.lat.le_refl]
  · intro u _ _ hnot
    exact False.elim (hnot (List.mem_finRange u))

/-- Every worklist step preserves `WorklistInv`. -/
theorem kildallStep_preserves_inv {ws : WorklistState n L} (hinv : WorklistInv df ws) :
    WorklistInv df (kildallStep df ws) := by
  unfold kildallStep
  cases hwl : ws.wl with
  | nil => exact hinv
  | cons u rest =>
    dsimp only
    let ws1 : WorklistState n L := ⟨ws.val, rest, ws.updates⟩
    refine ⟨df.lat.le_trans (relaxSuccs_val_le df u (ws.val u) (df.cfg.succs u) ws1 df.cfg.entry)
      hinv.1, ?_⟩
    intro x y hxy hxnot
    have hxeq : (relaxSuccs df u (ws.val u) (df.cfg.succs u) ws1).val x = ws.val x :=
      relaxSuccs_val_eq_of_not_mem_wl df u (ws.val u) (df.cfg.succs u) ws1 hxnot
    rw [hxeq]
    by_cases hxu : x = u
    · subst hxu
      exact relaxSuccs_le_transfer df x (ws.val x) (df.cfg.succs x) ws1 hxy
    · have hxrest : x ∉ rest :=
        fun hmem => hxnot (relaxSuccs_wl_subset df u (ws.val u) (df.cfg.succs u) ws1 hmem)
      have hxwl : x ∉ ws.wl := by
        rw [hwl]
        simp [hxu, hxrest]
      exact df.lat.le_trans
        (relaxSuccs_val_le df u (ws.val u) (df.cfg.succs u) ws1 y)
        (hinv.2 x y hxy hxwl)

/-- Fuel-bounded worklist execution preserves `WorklistInv`. -/
theorem kildallWorklistFuel_preserves_inv :
    ∀ (fuel : Nat) (ws : WorklistState n L),
      WorklistInv df ws → WorklistInv df (kildallWorklistFuel df fuel ws)
  | 0, _, hinv => hinv
  | k + 1, ws, hinv => by
    unfold kildallWorklistFuel
    cases hwl : ws.wl with
    | nil => exact hinv
    | cons _ _ =>
      exact kildallWorklistFuel_preserves_inv k (kildallStep df ws)
        (kildallStep_preserves_inv df hinv)

/-- **Soundness of `MFP`:** the valuation returned by Kildall's worklist algorithm is always a
valid post-fixpoint (satisfies the entry bound and every edge inequality). -/
theorem mfp_isPostFixpoint : IsPostFixpoint df (mfp df) := by
  have hinv := kildallWorklistFuel_preserves_inv df
    (n * (df.lat.maxHeight + 1)) (initWorklistState df) (initWorklistState_inv df)
  have hnil : (kildallWorklistFuel df (n * (df.lat.maxHeight + 1)) (initWorklistState df)).wl = [] :=
    kildallWorklist_terminates df
  refine ⟨hinv.1, ?_⟩
  intro u v huv
  exact hinv.2 u v huv (by rw [hnil]; exact List.not_mem_nil)

/-- Optimality invariant: `val` lies pointwise above every post-fixpoint of `df`. -/
def AboveAllPostFixpoints (val : Fin n → L) : Prop :=
  ∀ g : Fin n → L, IsPostFixpoint df g → df.lat.StateLe g val

/-- The initial optimistic valuation `initVal df` lies above every post-fixpoint. -/
theorem initVal_aboveAllPostFixpoints : AboveAllPostFixpoints df (initVal df) := by
  intro g hpost u
  unfold initVal
  by_cases hu : u = df.cfg.entry
  · subst hu; simpa using hpost.1
  · simp [hu, df.lat.le_top]

/-- Relaxing a valid CFG edge `u → v` preserves `AboveAllPostFixpoints` in a monotone framework. -/
theorem relaxEdge_preserves_above (hm : df.IsMonotone) {u v : Fin n} (huv : df.cfg.HasEdge u v)
    {valU : L} (hvalU : ∀ g : Fin n → L, IsPostFixpoint df g → df.lat.le (g u) valU)
    {ws : WorklistState n L} (habove : AboveAllPostFixpoints df ws.val) :
    AboveAllPostFixpoints df (relaxEdge df u v valU ws).val := by
  letI : DecidableEq L := df.lat.decEq
  intro g hpost w
  unfold relaxEdge
  dsimp only
  split
  · exact habove g hpost w
  · by_cases hwv : w = v
    · subst hwv
      simp only [fnUpdate_self]
      exact df.lat.le_meet (habove g hpost w)
        (df.lat.le_trans (hpost.2 u w huv) (hm u w huv _ _ (hvalU g hpost)))
    · simp only [fnUpdate_ne _ hwv]
      exact habove g hpost w

/-- Relaxing a list of valid outgoing edges from `u` preserves `AboveAllPostFixpoints`. -/
theorem relaxSuccs_preserves_above (hm : df.IsMonotone) (u : Fin n) {valU : L}
    (hvalU : ∀ g : Fin n → L, IsPostFixpoint df g → df.lat.le (g u) valU) :
    ∀ (succs : List (Fin n)), (∀ v ∈ succs, df.cfg.HasEdge u v) →
      ∀ (ws : WorklistState n L), AboveAllPostFixpoints df ws.val →
        AboveAllPostFixpoints df (relaxSuccs df u valU succs ws).val
  | [], _, _, habove => habove
  | v :: vs, hsub, ws, habove =>
    relaxSuccs_preserves_above hm u hvalU vs
      (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
      (relaxEdge df u v valU ws)
      (relaxEdge_preserves_above df hm (hsub v (List.mem_cons_self ..)) hvalU habove)

/-- Every worklist step preserves `AboveAllPostFixpoints` in a monotone framework. -/
theorem kildallStep_preserves_above (hm : df.IsMonotone) {ws : WorklistState n L}
    (habove : AboveAllPostFixpoints df ws.val) :
    AboveAllPostFixpoints df (kildallStep df ws).val := by
  unfold kildallStep
  cases hwl : ws.wl with
  | nil => exact habove
  | cons u rest =>
    exact relaxSuccs_preserves_above df hm u (fun g hpost => habove g hpost u)
      (df.cfg.succs u) (fun _ hv => hv) ⟨ws.val, rest, ws.updates⟩ habove

/-- Fuel-bounded worklist execution preserves `AboveAllPostFixpoints`. -/
theorem kildallWorklistFuel_preserves_above (hm : df.IsMonotone) :
    ∀ (fuel : Nat) (ws : WorklistState n L),
      AboveAllPostFixpoints df ws.val →
      AboveAllPostFixpoints df (kildallWorklistFuel df fuel ws).val
  | 0, _, habove => habove
  | k + 1, ws, habove => by
    unfold kildallWorklistFuel
    cases hwl : ws.wl with
    | nil => exact habove
    | cons _ _ =>
      exact kildallWorklistFuel_preserves_above hm k (kildallStep df ws)
        (kildallStep_preserves_above df hm habove)

/-- **Optimality of `MFP` (Greatest Post-Fixpoint Theorem):** in any monotone framework,
`mfp df` lies pointwise above every post-fixpoint `g`. -/
theorem mfp_greatest_postFixpoint (hm : df.IsMonotone) {g : Fin n → L}
    (hpost : IsPostFixpoint df g) : df.lat.StateLe g (mfp df) :=
  kildallWorklistFuel_preserves_above df hm (n * (df.lat.maxHeight + 1))
    (initWorklistState df) (initVal_aboveAllPostFixpoints df) g hpost

/-- **Exact Fixed-Point Theorem:** in any monotone framework, `mfp df` is an exact fixed point
of the global dataflow equations `dataflowOp df`. -/
theorem mfp_isFixedPoint (hm : df.IsMonotone) : IsFixedPoint df (mfp df) :=
  isFixedPoint_of_greatest_postFixpoint df hm (mfp_isPostFixpoint df)
    (fun _ hpost => mfp_greatest_postFixpoint df hm hpost)

/-- **Kildall's Fundamental Soundness Theorem (`MFP ≤ MOP`):** for every monotone dataflow
framework and every CFG node `u`, the executable worklist solution `mfp df u` safely
approximates the semantic Meet-Over-All-Paths solution `df.mop u`. -/
theorem kildall_mfp_le_mop (hm : df.IsMonotone) (u : Fin n) :
    df.lat.le (mfp df u) (df.mop u) :=
  postFixpoint_le_mop df hm (mfp_isPostFixpoint df) u

/-! ## Section 4: Synchronous Round-Based Iteration and Exact `≤ |V| · H` Convergence -/

/-- `k`-round synchronous iteration of `dataflowOp df` starting from `val`. -/
def kildallIter : Nat → (Fin n → L) → (Fin n → L)
  | 0, val => val
  | k + 1, val => kildallIter k (dataflowOp df val)

/-- `initVal df` is a pre-fixpoint: one application of `dataflowOp df` only lowers `initVal df`. -/
theorem dataflowOp_initVal_le : df.lat.StateLe (dataflowOp df (initVal df)) (initVal df) := by
  intro v
  unfold dataflowOp initVal
  by_cases hv : v = df.cfg.entry
  · subst hv; simpa using df.lat.meet_le_left df.entryFact _
  · simp [hv, df.lat.le_top]

/-- Stepping a pre-fixpoint `val` (`dataflowOp val ≤ val`) under a monotone operator yields a
descending sequence `kildallIter (k + 1) val ≤ kildallIter k val`. -/
theorem kildallIter_succ_le (hm : df.IsMonotone) :
    ∀ (k : Nat) (val : Fin n → L),
      df.lat.StateLe (dataflowOp df val) val →
      df.lat.StateLe (dataflowOp df (kildallIter df k val)) (kildallIter df k val)
  | 0, _, hpre => hpre
  | k + 1, val, hpre =>
    kildallIter_succ_le hm k (dataflowOp df val) (dataflowOp_monotone df hm hpre)

/-- Once `dataflowOp df val = val`, further `kildallIter` rounds leave `val` unchanged. -/
theorem kildallIter_of_fixed :
    ∀ (k : Nat) (val : Fin n → L), dataflowOp df val = val → kildallIter df k val = val
  | 0, _, _ => rfl
  | k + 1, val, hfix => by
    simp only [kildallIter, hfix]
    exact kildallIter_of_fixed k val hfix

/-- Every round of `kildallIter` preserves `AboveAllPostFixpoints` for monotone frameworks. -/
theorem kildallIter_preserves_above (hm : df.IsMonotone) :
    ∀ (k : Nat) (val : Fin n → L),
      AboveAllPostFixpoints df val → AboveAllPostFixpoints df (kildallIter df k val)
  | 0, _, habove => habove
  | k + 1, val, habove => by
    refine kildallIter_preserves_above hm k (dataflowOp df val) (fun g hpost => ?_)
    have hg : df.lat.StateLe g (dataflowOp df g) :=
      (isPostFixpoint_iff_le_dataflowOp df g).mp hpost
    exact df.lat.stateLe_trans hg (dataflowOp_monotone df hm (habove g hpost))

/-- Core Lyapunov descent lemma for round-based iteration: starting from any pre-fixpoint `val`,
after `k ≥ potential val` rounds, `kildallIter df k val` is already an exact fixed point! -/
theorem kildallIter_isFixedPoint_of_ge_potential (hm : df.IsMonotone) :
    ∀ (k : Nat) (val : Fin n → L),
      df.lat.StateLe (dataflowOp df val) val →
      df.lat.potential val ≤ k →
      IsFixedPoint df (kildallIter df k val)
  | 0, val, hpre, hpot => by
    have hzero : df.lat.potential val = 0 := Nat.le_zero.mp hpot
    intro v
    have hv0 : df.lat.height (val v) = 0 := by
      exact Classical.byContradiction (fun hne => by
        have hpos : 0 < df.lat.height (val v) := Nat.pos_of_ne_zero hne
        have hlt : 0 < df.lat.potential val := by
          have hsum := listSum_map_lt_of_le_exists_lt (fun _ : Fin n => 0)
            (fun u => df.lat.height (val u)) (List.finRange n)
            (fun _ _ => Nat.zero_le _) ⟨v, List.mem_finRange v, hpos⟩
          have hz : listSum ((List.finRange n).map (fun _ : Fin n => 0)) = 0 := by
            have hb := listSum_map_le_mul (fun _ : Fin n => 0) 0 (List.finRange n)
              (fun _ _ => Nat.le_refl 0)
            simpa using hb
          simpa [MeetSemilattice.potential, hz] using hsum
        omega)
    exact df.lat.eq_of_le_of_height_zero (hpre v) hv0
  | k + 1, val, hpre, hpot => by
    letI : DecidableEq L := df.lat.decEq
    by_cases hfix : ∀ v : Fin n, dataflowOp df val v = val v
    · have heq : dataflowOp df val = val := funext hfix
      have hsame : kildallIter df (k + 1) val = val := kildallIter_of_fixed df (k + 1) val heq
      rw [hsame]
      exact hfix
    · have hex : ∃ v : Fin n, dataflowOp df val v ≠ val v := by
        exact Classical.byContradiction (fun hall => by
          apply hfix
          intro v
          exact Classical.byContradiction (fun hv => hall ⟨v, hv⟩))
      have hdrop : df.lat.potential (dataflowOp df val) < df.lat.potential val :=
        df.lat.potential_lt_of_stateLe_exists_ne hpre hex
      exact kildallIter_isFixedPoint_of_ge_potential hm k (dataflowOp df val)
        (dataflowOp_monotone df hm hpre) (by omega)

/-- **Exact `|V| · H` Round Termination Theorem:** in any monotone framework, synchronous
iteration reaches an exact fixed point within `n * maxHeight` (`|V| · H`) rounds. -/
theorem kildallIter_isFixedPoint (hm : df.IsMonotone) :
    IsFixedPoint df (kildallIter df (n * df.lat.maxHeight) (initVal df)) :=
  kildallIter_isFixedPoint_of_ge_potential df hm (n * df.lat.maxHeight) (initVal df)
    (dataflowOp_initVal_le df) (df.lat.potential_le_mul_maxHeight (initVal df))

/-- **Worklist–Iteration Equivalence Theorem:** in any monotone framework, Kildall's executable
worklist algorithm and `|V| · H`-round synchronous iteration compute the exact same `MFP`. -/
theorem mfp_eq_kildallIter (hm : df.IsMonotone) :
    mfp df = kildallIter df (n * df.lat.maxHeight) (initVal df) := by
  have hfp_iter := kildallIter_isFixedPoint df hm
  have hpost_iter : IsPostFixpoint df (kildallIter df (n * df.lat.maxHeight) (initVal df)) :=
    hfp_iter.isPostFixpoint df
  have hle1 : df.lat.StateLe (kildallIter df (n * df.lat.maxHeight) (initVal df)) (mfp df) :=
    mfp_greatest_postFixpoint df hm hpost_iter
  have hle2 : df.lat.StateLe (mfp df) (kildallIter df (n * df.lat.maxHeight) (initVal df)) :=
    kildallIter_preserves_above df hm (n * df.lat.maxHeight) (initVal df)
      (initVal_aboveAllPostFixpoints df) (mfp df) (mfp_isPostFixpoint df)
  exact df.lat.stateLe_antisymm hle2 hle1

end WorklistAlgorithm

end PNP.Kildall73WorklistMFPAndMOPCore
