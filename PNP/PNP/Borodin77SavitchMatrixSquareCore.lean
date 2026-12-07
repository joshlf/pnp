/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin77DepthSpaceCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Borodin (1977) Parallel Boolean Matrix Squaring & Savitch Simulation Core

Formalizes Theorem 2 of Allan Borodin, *On Relating Time and Space to Size and Depth*,
*SIAM Journal on Computing* 6(4):733–744, 1977 (`doi:10.1137/0206054`), together with Borodin's
circuit-theoretic derivation of Savitch's Theorem:

1. **Graph Reachability and Reflexive Matrix Squaring (`Section 1`):**
   - Monotonicity (`WalkLe.mono`), transitivity (`WalkLe.trans`), exact midpoint splitting
     (`walkLe_add_iff`), and power-of-two doubling (`walkLe_two_pow_succ_iff`).
   - Pigeonhole shortest-walk theorem (`walkLe_of_reachable`): every directed walk in an `N`-vertex
     graph shortens to length `< N` (hence `≤ N ≤ 2 ^ Nat.clog 2 N`), giving exact transitive
     closure (`walkLe_two_pow_clog_iff_reachable`).

2. **Parallel Boolean Matrix Squaring Circuits (`Section 2`):**
   - Input-guard emitter (`emitGuard`, `≤ 2` gates, depth `≤ 1`), pairwise balanced binary `OR`-tree
     emitter (`emitOrPass`, `emitOrTreeLoop`, `emitBalancedOr`, telescoping size `≤ L`, depth
     `+ Nat.clog 2 L`), single-round parallel matrix squaring (`emitBoolMatSq`, size `≤ 2 * N³`,
     depth `+ Nat.clog 2 N + 1`), and `r`-round iterated matrix squaring (`emitBoolMatIterSq`).

3. **Borodin's Theorem 2 and Circuit-Theoretic Savitch's Theorem (`Section 3`):**
   - Compiles any `NSpaceMachine n` with `N ≤ 2 ^ S` configurations into `borodinReachCircuit M`
     of depth `≤ (S + 1)²` and size `≤ 2 * (S + 1) * 2 ^ (3 * S) + 1`, proving exact equivalence
     `borodin77_matSq_reach_iff : (borodinReachCircuit M).eval x = true ↔ M.accepts x`.
   - Composes `borodinReachCircuit` with `dfsSpaceMachine` (`Borodin77DepthSpaceCore`) to derive
     Savitch's `NSPACE(S) ⊆ DSPACE(O(S²))` (`borodin77_savitch_machine`,
     `borodin77_savitch_machine_spec`) in `2 * (S + 1)² + 3` deterministic space bits.
-/

namespace PNP.Borodin77SavitchMatrixSquareCore

open PNP.Borodin77DepthSpaceCore

/-! ## Section 1: Graph Reachability, Midpoint Splitting, and Pigeonhole Bound -/

/-- Reflexive closure of a Boolean adjacency matrix `E` on `Fin N`. -/
def reflEdge {N : Nat} (E : Fin N → Fin N → Bool) (u v : Fin N) : Bool :=
  decide (u = v) || E u v

/-- Reflexivity of `reflEdge E`. -/
theorem reflEdge_self {N : Nat} (E : Fin N → Fin N → Bool) (u : Fin N) :
    reflEdge E u u = true := by
  simp [reflEdge]

/-- Monotonicity of `WalkLe` in the step bound `k`. -/
theorem walkLe_mono {N : Nat} {E : Fin N → Fin N → Bool} {k m : Nat} {u v : Fin N}
    (hkm : k ≤ m) (hw : WalkLe E k u v) : WalkLe E m u v := by
  induction hw generalizing m with
  | refl _ u => exact WalkLe.refl m u
  | step h _ ih =>
      cases m with
      | zero => omega
      | succ m => exact WalkLe.step h (ih (by omega))

/-- Concatenation of two bounded walks adds their step bounds. -/
theorem walkLe_trans {N : Nat} {E : Fin N → Fin N → Bool} {k₁ k₂ : Nat} {u w v : Fin N}
    (h₁ : WalkLe E k₁ u w) (h₂ : WalkLe E k₂ w v) : WalkLe E (k₁ + k₂) u v := by
  induction h₁ with
  | refl _ u => exact walkLe_mono (Nat.le_add_left _ _) h₂
  | step h _ ih =>
      rw [Nat.succ_add]
      exact WalkLe.step h (ih h₂)

/-- **Exact Walk-Splitting Equivalence (`walkLe_add_iff`):**
A walk of length `≤ k₁ + k₂` from `u` to `v` exists iff there is a midpoint `w` with a walk of
length `≤ k₁` from `u` to `w` and a walk of length `≤ k₂` from `w` to `v`. -/
theorem walkLe_add_iff {N : Nat} (E : Fin N → Fin N → Bool) (k₁ k₂ : Nat) (u v : Fin N) :
    WalkLe E (k₁ + k₂) u v ↔ ∃ w : Fin N, WalkLe E k₁ u w ∧ WalkLe E k₂ w v := by
  constructor
  · intro hw
    induction k₁ generalizing u with
    | zero =>
        rw [Nat.zero_add] at hw
        exact ⟨u, WalkLe.refl 0 u, hw⟩
    | succ k₁ ih =>
        rw [Nat.succ_add] at hw
        cases hw with
        | refl => exact ⟨v, WalkLe.refl (k₁ + 1) v, WalkLe.refl k₂ v⟩
        | step h hw' =>
            obtain ⟨w, hw₁, hw₂⟩ := ih _ hw'
            exact ⟨w, WalkLe.step h hw₁, hw₂⟩
  · rintro ⟨w, h₁, h₂⟩
    exact walkLe_trans h₁ h₂

/-- Power-of-two doubling law corresponding to one round of Boolean matrix squaring. -/
theorem walkLe_two_pow_succ_iff {N : Nat} (E : Fin N → Fin N → Bool) (r : Nat) (u v : Fin N) :
    WalkLe E (2 ^ (r + 1)) u v ↔
      ∃ w : Fin N, WalkLe E (2 ^ r) u w ∧ WalkLe E (2 ^ r) w v := by
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [hpow]
  exact walkLe_add_iff E (2 ^ r) (2 ^ r) u v

/-- A walk of length `≤ 1` exists iff `reflEdge E u v = true`. -/
theorem walkLe_one_iff_reflEdge {N : Nat} (E : Fin N → Fin N → Bool) (u v : Fin N) :
    WalkLe E 1 u v ↔ reflEdge E u v = true := by
  constructor
  · intro hw
    cases hw with
    | refl => exact reflEdge_self E u
    | step h hw0 =>
        cases hw0 with
        | refl => simp [reflEdge, h]
  · intro h
    unfold reflEdge at h
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact WalkLe.refl 1 u
    · exact WalkLe.step h (WalkLe.refl 0 v)

/-- Adding self-loops via `reflEdge` does not change `WalkLe`. -/
theorem walkLe_reflEdge_iff {N : Nat} (E : Fin N → Fin N → Bool) (k : Nat) (u v : Fin N) :
    WalkLe (reflEdge E) k u v ↔ WalkLe E k u v := by
  constructor
  · intro hw
    induction hw with
    | refl k u => exact WalkLe.refl k u
    | step h _ ih =>
        unfold reflEdge at h
        rw [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with rfl | h
        · exact walkLe_mono (Nat.le_succ _) ih
        · exact WalkLe.step h ih
  · intro hw
    induction hw with
    | refl k u => exact WalkLe.refl k u
    | @step _ u w _ h _ ih =>
        have h' : reflEdge E u w = true := by simp [reflEdge, h]
        exact WalkLe.step h' ih

/-- An exact-length directed walk of `m` steps represented by its `m + 1` vertex sequence. -/
private structure ExactWalk {N : Nat} (E : Fin N → Fin N → Bool) (m : Nat) (u v : Fin N) : Type where
  seq : Fin (m + 1) → Fin N
  start_eq : seq ⟨0, Nat.zero_lt_succ m⟩ = u
  end_eq : seq ⟨m, Nat.lt_succ_self m⟩ = v
  step_ok : ∀ i : Fin m, E (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩) = true

private theorem exactWalk_of_walkLe {N : Nat} {E : Fin N → Fin N → Bool} {k : Nat} {u v : Fin N}
    (hw : WalkLe E k u v) : ∃ m ≤ k, Nonempty (ExactWalk E m u v) := by
  induction hw with
  | refl k u =>
      refine ⟨0, Nat.zero_le k, ⟨⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩⟩⟩
  | @step k u w v hedge _ ih =>
      obtain ⟨m, hm, ⟨⟨seq, hs, he, hok⟩⟩⟩ := ih
      refine ⟨m + 1, Nat.succ_le_succ hm, ⟨?_⟩⟩
      let seq' : Fin (m + 2) → Fin N := fun j =>
        if hj : j.val = 0 then u else seq ⟨j.val - 1, by omega⟩
      refine ⟨seq', ?_, ?_, ?_⟩
      · simp [seq']
      · dsimp only [seq']
        simp [he]
      · intro i
        dsimp only [seq']
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte, Nat.one_ne_zero, Nat.zero_add, hs]
          exact hedge
        · have hne1 : ¬ (i.val = 0) := hi0
          have hne2 : ¬ (i.val + 1 = 0) := by omega
          simp only [hne1, hne2, ↓reduceDIte]
          have hi_lt : i.val < m + 1 := i.isLt
          have hstep := hok ⟨i.val - 1, by omega⟩
          have h2 : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) =
              ⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [h2]
          exact hstep

private theorem walkLe_of_exactWalk {N : Nat} {E : Fin N → Fin N → Bool} {m : Nat} {u v : Fin N}
    (hw : ExactWalk E m u v) : WalkLe E m u v := by
  induction m generalizing u with
  | zero =>
      rcases hw with ⟨seq, hs, he, _⟩
      have huv : u = v := hs.symm.trans he
      subst huv
      exact WalkLe.refl 0 u
  | succ m ih =>
      rcases hw with ⟨seq, hs, he, hok⟩
      have hedge : E u (seq ⟨1, by omega⟩) = true := by
        have h0 := hok ⟨0, Nat.zero_lt_succ m⟩
        rw [hs] at h0
        exact h0
      have htail : ExactWalk E m (seq ⟨1, by omega⟩) v := by
        refine ⟨fun j => seq ⟨j.val + 1, by omega⟩, rfl, ?_, ?_⟩
        · exact he
        · intro i
          exact hok ⟨i.val + 1, by omega⟩
      exact WalkLe.step hedge (ih htail)

private def splice_exactWalk {N : Nat} {E : Fin N → Fin N → Bool} {m : Nat} {u v : Fin N}
    (hw : ExactWalk E m u v) {i j : Fin (m + 1)} (hij : i.val < j.val)
    (heq : hw.seq i = hw.seq j) :
    ExactWalk E (m - (j.val - i.val)) u v := by
  let d := j.val - i.val
  let m' := m - d
  have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hi_le : i.val ≤ m := by omega
  have hm' : m' + d = m := by omega
  let seq' : Fin (m' + 1) → Fin N := fun t =>
    if ht : t.val ≤ i.val then hw.seq ⟨t.val, by omega⟩
    else hw.seq ⟨t.val + d, by omega⟩
  refine ⟨seq', ?_, ?_, ?_⟩
  · dsimp only [seq']
    have h0 : 0 ≤ i.val := Nat.zero_le _
    simp only [h0, ↓reduceDIte]
    exact hw.start_eq
  · dsimp only [seq']
    split
    · rename_i hmi
      have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp only; omega
      have hime : (⟨m', by omega⟩ : Fin (m + 1)) = i := by
        apply Fin.ext; dsimp only; omega
      rw [hime, heq, hjeq, hw.end_eq]
    · have hfin : (⟨m' + d, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hfin, hw.end_eq]
  · intro t
    dsimp only [seq']
    have ht_lt : t.val < m' := t.isLt
    by_cases ht1 : t.val < i.val
    · have hle1 : t.val ≤ i.val := by omega
      have hle2 : t.val + 1 ≤ i.val := by omega
      simp only [hle1, hle2, ↓reduceDIte]
      exact hw.step_ok ⟨t.val, by omega⟩
    · by_cases hteq : t.val = i.val
      · have hle1 : t.val ≤ i.val := by omega
        have hnot2 : ¬ (t.val + 1 ≤ i.val) := by omega
        simp only [hle1, hnot2, ↓reduceDIte]
        have hfi : (⟨t.val, by omega⟩ : Fin (m + 1)) = i := by apply Fin.ext; exact hteq
        have hfj : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨j.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfi, heq, hfj]
        exact hw.step_ok ⟨j.val, by omega⟩
      · have hnot1 : ¬ (t.val ≤ i.val) := by omega
        have hnot2 : ¬ (t.val + 1 ≤ i.val) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        have hstep := hw.step_ok ⟨t.val + d, by omega⟩
        have hfin : (⟨t.val + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨t.val + d + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfin]
        exact hstep

/-- **Pigeonhole Shortest-Walk Bound (`walkLe_of_reachable`):**
Every reachable pair `(u, v)` in an `N`-vertex directed graph is connected by a walk of length
`≤ N` (obtained by shortcutting cycles via the finite pigeonhole principle). -/
theorem walkLe_of_reachable {N : Nat} {E : Fin N → Fin N → Bool} {u v : Fin N}
    (hreach : Reachable E u v) : WalkLe E N u v := by
  obtain ⟨k, hk⟩ := hreach
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
      obtain ⟨m, hmle, ⟨hwalk⟩⟩ := exactWalk_of_walkLe hk
      by_cases hmN : m ≤ N
      · exact walkLe_mono hmN (walkLe_of_exactWalk hwalk)
      · have hcard : Fintype.card (Fin N) < Fintype.card (Fin (m + 1)) := by
          simp only [Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt hwalk.seq hcard
        have hlt_or : i.val < j.val ∨ j.val < i.val := by
          have hv : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
          omega
        rcases hlt_or with hlt | hlt
        · have hshort := splice_exactWalk hwalk hlt heq
          exact ih (m - (j.val - i.val)) (by omega) (walkLe_of_exactWalk hshort)
        · have hshort := splice_exactWalk hwalk hlt heq.symm
          exact ih (m - (i.val - j.val)) (by omega) (walkLe_of_exactWalk hshort)

/-- **Exact Transitive Closure at `2 ^ Nat.clog 2 N` (`walkLe_two_pow_clog_iff_reachable`):**
`Nat.clog 2 N` rounds of Boolean matrix squaring compute exact directed reachability on `Fin N`. -/
theorem walkLe_two_pow_clog_iff_reachable {N : Nat} (E : Fin N → Fin N → Bool) (u v : Fin N) :
    WalkLe E (2 ^ Nat.clog 2 N) u v ↔ Reachable E u v := by
  constructor
  · intro hw
    exact ⟨2 ^ Nat.clog 2 N, hw⟩
  · intro hr
    have hN : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N
    exact walkLe_mono hN (walkLe_of_reachable hr)

/-! ## Section 2: Parallel Balanced `OR`-Tree and Boolean Matrix Squaring Emitters -/

/-- Emit a single `InputGuard n` as `≤ 2` gates of depth `≤ 1`. -/
def emitGuard {n : Nat} (b : BorBuilder n) : InputGuard n → BorBuilder n × Nat
  | .never => b.emit (.const false)
  | .always => b.emit (.const true)
  | .varTrue i => b.emit (.var i)
  | .varFalse i =>
      let (b₁, w) := b.emit (.var i)
      b₁.emit (.not w)

/-- Exactness, depth `≤ 1`, and size `≤ +2` specification for `emitGuard`. -/
theorem emitGuard_spec {n : Nat} {b : BorBuilder n} (hb : b.WellFormed) (g : InputGuard n) :
    let res := emitGuard b g
    b.IsPrefix res.1 ∧
    res.1.WellFormed ∧
    res.2 < res.1.size ∧
    res.1.size ≤ b.size + 2 ∧
    depthWire res.1.gates res.2 ≤ 1 ∧
    ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = g.eval x := by
  cases g with
  | never =>
      dsimp only [emitGuard]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; omega
      · rw [(b.emit_const_spec false (fun _ => false)).2]; omega
      · exact (b.emit_const_spec false x).1
  | always =>
      dsimp only [emitGuard]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; omega
      · rw [(b.emit_const_spec true (fun _ => false)).2]; omega
      · exact (b.emit_const_spec true x).1
  | varTrue i =>
      dsimp only [emitGuard]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; omega
      · rw [(b.emit_var_spec i (fun _ => false)).2]; omega
      · exact (b.emit_var_spec i x).1
  | varFalse i =>
      dsimp only [emitGuard]
      let r1 := b.emit (.var i)
      have hb1 : r1.1.WellFormed := b.emit_wellFormed hb trivial
      have hw1 : r1.2 < r1.1.size := by rw [b.emit_size]; exact Nat.lt_succ_self _
      have hb2 : (r1.1.emit (.not r1.2)).1.WellFormed := r1.1.emit_wellFormed hb1 hw1
      refine ⟨(b.emit_isPrefix _).trans (r1.1.emit_isPrefix _), hb2, ?_, ?_, ?_, fun x => ?_⟩
      · rw [r1.1.emit_size]; exact Nat.lt_succ_self _
      · rw [r1.1.emit_size, b.emit_size]
      · rw [(r1.1.emit_not_spec r1.2 (fun _ => false)).2,
          (b.emit_var_spec i (fun _ => false)).2]
      · rw [(r1.1.emit_not_spec r1.2 x).1, (b.emit_var_spec i x).1]
        rfl

/-- One parallel pairwise `OR`-reduction pass over a list of wires. -/
def emitOrPass {n : Nat} (b : BorBuilder n) : List Nat → BorBuilder n × List Nat
  | [] => (b, [])
  | [w] => (b, [w])
  | w₁ :: w₂ :: ws =>
      let (b₁, w) := b.emit (.or w₁ w₂)
      let (b₂, rs) := emitOrPass b₁ ws
      (b₂, w :: rs)

private theorem list_any_congr {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ a ∈ xs, p a = q a) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..),
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Exact specification for `emitOrPass`: halves list length, increases max depth by `≤ 1`,
preserves disjunction semantics, and obeys the exact telescoping identity
`rs.length + (b'.size - b.size) = ws.length`. -/
theorem emitOrPass_spec {n : Nat} :
    ∀ (ws : List Nat) (b : BorBuilder n) (d : Nat),
      b.WellFormed →
      (∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) →
      let res := emitOrPass b ws
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2.length = (ws.length + 1) / 2 ∧
      res.2.length + (res.1.size - b.size) = ws.length ∧
      (∀ r ∈ res.2, r < res.1.size ∧ depthWire res.1.gates r ≤ d + 1) ∧
      ∀ x : Fin n → Bool, res.2.any (evalWire res.1.gates x) = ws.any (evalWire b.gates x)
  | [], b, d, hb, _ => by
      dsimp only [emitOrPass]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, rfl, by simp, (fun _ h => nomatch h), fun _ => rfl⟩
  | [w], b, d, hb, hws => by
      dsimp only [emitOrPass]
      have hw := hws w (List.mem_singleton_self w)
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, by simp, ?_, fun _ => rfl⟩
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hw.1, Nat.le_trans hw.2 (Nat.le_succ d)⟩
  | w₁ :: w₂ :: ws, b, d, hb, hws => by
      dsimp only [emitOrPass]
      have hw₁ := hws w₁ (List.mem_cons_self ..)
      have hw₂ := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hp1 : b.IsPrefix (b.emit (.or w₁ w₂)).1 := b.emit_isPrefix _
      have hb1 : (b.emit (.or w₁ w₂)).1.WellFormed := b.emit_wellFormed hb ⟨hw₁.1, hw₂.1⟩
      have hsz1 : (b.emit (.or w₁ w₂)).1.size = b.size + 1 := b.emit_size _
      have hw_new_lt : (b.emit (.or w₁ w₂)).2 < (b.emit (.or w₁ w₂)).1.size := by
        rw [hsz1]; exact Nat.lt_succ_self _
      have hw_new_dep : depthWire (b.emit (.or w₁ w₂)).1.gates (b.emit (.or w₁ w₂)).2 ≤ d + 1 := by
        rw [(b.emit_or_spec w₁ w₂ (fun _ => false)).2]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hw₁.2, hw₂.2⟩)
      have hws1 : ∀ w ∈ ws, w < (b.emit (.or w₁ w₂)).1.size ∧
          depthWire (b.emit (.or w₁ w₂)).1.gates w ≤ d := by
        intro w hw
        have h0 := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        exact ⟨Nat.lt_of_lt_of_le h0.1 hp1.size_le, by rw [hp1.depthWire_eq w h0.1]; exact h0.2⟩
      have ih := emitOrPass_spec ws (b.emit (.or w₁ w₂)).1 d hb1 hws1
      have hp12 : (b.emit (.or w₁ w₂)).1.IsPrefix (emitOrPass (b.emit (.or w₁ w₂)).1 ws).1 := ih.1
      have hsz_le12 : (b.emit (.or w₁ w₂)).1.size ≤ (emitOrPass (b.emit (.or w₁ w₂)).1 ws).1.size :=
        hp12.size_le
      refine ⟨hp1.trans hp12, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · have hlen := ih.2.2.1
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        have htel := ih.2.2.2.1
        omega
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨Nat.lt_of_lt_of_le hw_new_lt hsz_le12,
            by rw [hp12.depthWire_eq (b.emit (.or w₁ w₂)).2 hw_new_lt]; exact hw_new_dep⟩
        · exact ih.2.2.2.2.1 r hr
      · simp only [List.any_cons]
        rw [hp12.evalWire_eq x (b.emit (.or w₁ w₂)).2 hw_new_lt, (b.emit_or_spec w₁ w₂ x).1]
        have hany_ws : ws.any (evalWire (b.emit (.or w₁ w₂)).1.gates x) =
            ws.any (evalWire b.gates x) := by
          apply list_any_congr
          intro w hw
          have h0 := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          rw [hp1.evalWire_eq x w h0.1]
        rw [ih.2.2.2.2.2 x, hany_ws, Bool.or_assoc]

/-- Iterate `emitOrPass` for `rounds` parallel levels. -/
def emitOrTreeLoop {n : Nat} (b : BorBuilder n) : Nat → List Nat → BorBuilder n × List Nat
  | 0, ws => (b, ws)
  | r + 1, ws =>
      let (b₁, ws₁) := emitOrPass b ws
      emitOrTreeLoop b₁ r ws₁

/-- Exact specification for `emitOrTreeLoop` over `r` rounds. -/
theorem emitOrTreeLoop_spec {n : Nat} :
    ∀ (r : Nat) (b : BorBuilder n) (ws : List Nat) (d : Nat),
      b.WellFormed →
      (∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) →
      let res := emitOrTreeLoop b r ws
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2.length + (res.1.size - b.size) = ws.length ∧
      (ws ≠ [] → ws.length ≤ 2 ^ r → res.2.length = 1) ∧
      (∀ w ∈ res.2, w < res.1.size ∧ depthWire res.1.gates w ≤ d + r) ∧
      ∀ x : Fin n → Bool, res.2.any (evalWire res.1.gates x) = ws.any (evalWire b.gates x)
  | 0, b, ws, d, hb, hws => by
      dsimp only [emitOrTreeLoop]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, ?_, ?_, fun _ => rfl⟩
      · intro hne hle
        cases ws with
        | nil => exact absurd rfl hne
        | cons _ tl =>
            simp only [List.length_cons, Nat.pow_zero] at hle ⊢
            omega
      · intro w hw
        simpa using hws w hw
  | r + 1, b, ws, d, hb, hws => by
      dsimp only [emitOrTreeLoop]
      have hp := emitOrPass_spec ws b d hb hws
      have ih := emitOrTreeLoop_spec r (emitOrPass b ws).1 (emitOrPass b ws).2 (d + 1)
        hp.2.1 hp.2.2.2.2.1
      have hsz01 : b.size ≤ (emitOrPass b ws).1.size := hp.1.size_le
      have hsz12 : (emitOrPass b ws).1.size ≤
          (emitOrTreeLoop (emitOrPass b ws).1 r (emitOrPass b ws).2).1.size := ih.1.size_le
      refine ⟨hp.1.trans ih.1, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · have h1 := hp.2.2.2.1
        have h2 := ih.2.2.1
        omega
      · intro hne hle
        have hp_len : (emitOrPass b ws).2.length = (ws.length + 1) / 2 := hp.2.2.1
        have hp_ne : (emitOrPass b ws).2 ≠ [] := by
          intro he
          rw [he, List.length_nil] at hp_len
          cases ws with
          | nil => exact absurd rfl hne
          | cons _ _ =>
              simp only [List.length_cons] at hp_len
              omega
        have hp_le : (emitOrPass b ws).2.length ≤ 2 ^ r := by
          rw [hp_len]
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        exact ih.2.2.2.1 hp_ne hp_le
      · intro w hw
        have hw' := ih.2.2.2.2.1 w hw
        exact ⟨hw'.1, by omega⟩
      · rw [ih.2.2.2.2.2 x, hp.2.2.2.2.2 x]

/-- Emit a balanced binary `OR`-tree over wire list `ws` (depth `+ Nat.clog 2 ws.length`,
gates added `≤ ws.length` for nonempty `ws`, `1` gate for empty `ws`). -/
def emitBalancedOr {n : Nat} (b : BorBuilder n) (ws : List Nat) : BorBuilder n × Nat :=
  match ws with
  | [] => b.emit (.const false)
  | _ :: _ =>
      let (b', rs) := emitOrTreeLoop b (Nat.clog 2 ws.length) ws
      (b', rs.headD 0)

/-- Exact specification for `emitBalancedOr`. -/
theorem emitBalancedOr_spec {n : Nat} {b : BorBuilder n} (hb : b.WellFormed)
    (ws : List Nat) (d : Nat) (hws : ∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) :
    let res := emitBalancedOr b ws
    b.IsPrefix res.1 ∧
    res.1.WellFormed ∧
    res.2 < res.1.size ∧
    res.1.size ≤ b.size + max ws.length 1 ∧
    depthWire res.1.gates res.2 ≤ d + Nat.clog 2 ws.length ∧
    ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = ws.any (evalWire b.gates x) := by
  cases ws with
  | nil =>
      dsimp only [emitBalancedOr]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; simp
      · rw [(b.emit_const_spec false (fun _ => false)).2]; omega
      · exact (b.emit_const_spec false x).1
  | cons w₀ tl =>
      dsimp only [emitBalancedOr]
      have hloop := emitOrTreeLoop_spec (Nat.clog 2 (w₀ :: tl).length) b (w₀ :: tl) d hb hws
      let res := emitOrTreeLoop b (Nat.clog 2 (w₀ :: tl).length) (w₀ :: tl)
      have hlen1 : res.2.length = 1 :=
        hloop.2.2.2.1 (List.cons_ne_nil _ _) (Nat.le_pow_clog (by omega) _)
      cases hrs : res.2 with
      | nil => rw [hrs] at hlen1; simp at hlen1
      | cons r₀ rrest =>
          rw [hrs] at hlen1
          have hrest_nil : rrest = [] := by
            cases rrest with
            | nil => rfl
            | cons _ _ => simp at hlen1
          subst hrest_nil
          have hr₀ := hloop.2.2.2.2.1 r₀ (by rw [hrs]; exact List.mem_cons_self ..)
          refine ⟨hloop.1, hloop.2.1, ?_, ?_, ?_, fun x => ?_⟩
          · simpa [List.headD] using hr₀.1
          · have htel := hloop.2.2.1
            rw [hrs, List.length_singleton] at htel
            have hsz := hloop.1.size_le
            simp only [List.length_cons] at htel ⊢
            omega
          · simpa [List.headD] using hr₀.2
          · have hany := hloop.2.2.2.2.2 x
            rw [hrs] at hany
            simpa [List.headD] using hany

/-- Generic duplicate-free list of all matrix index pairs `(i, j) : Fin N × Fin N`. -/
def allFinPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)

/-- Exact length `(allFinPairs N).length = N * N`. -/
theorem allFinPairs_length (N : Nat) : (allFinPairs N).length = N * N := by
  unfold allFinPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).map fun i => ((List.finRange N).map fun j => (i, j)).length) =
      List.replicate N N := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.sum_replicate, Nat.nsmul_eq_mul]

/-- Every pair `(i, j) : Fin N × Fin N` belongs to `allFinPairs N`. -/
theorem mem_allFinPairs {N : Nat} (p : Fin N × Fin N) : p ∈ allFinPairs N := by
  unfold allFinPairs
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

/-- `allFinPairs N` contains no duplicate pairs. -/
theorem nodup_allFinPairs (N : Nat) : (allFinPairs N).Nodup := by
  unfold allFinPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    exact (List.nodup_finRange N).map fun a b h => by injection h
  · exact (List.nodup_finRange N).pairwise_of_forall_ne fun i _ j _ hne p hp1 hp2 => by
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      injection h2 with h1 _
      exact hne h1.symm

/-- Emit one wire per pair in `ps` using `emitOne`, updating a wire matrix `acc`. -/
def emitEntriesAux {n N : Nat} (b : BorBuilder n)
    (emitOne : BorBuilder n → Fin N → Fin N → BorBuilder n × Nat)
    (acc : Fin N → Fin N → Nat) :
    List (Fin N × Fin N) → BorBuilder n × (Fin N → Fin N → Nat)
  | [] => (b, acc)
  | (i, j) :: rest =>
      let (b₁, w) := emitOne b i j
      let acc₁ := fun i' j' => if i' = i ∧ j' = j then w else acc i' j'
      emitEntriesAux b₁ emitOne acc₁ rest

/-- General specification for `emitEntriesAux` over any duplicate-free list `ps` of matrix entries. -/
theorem emitEntriesAux_spec {n N : Nat}
    (emitOne : BorBuilder n → Fin N → Fin N → BorBuilder n × Nat)
    (stepSize maxDepth : Nat)
    (P : (Fin n → Bool) → Fin N → Fin N → Bool)
    (hEmit : ∀ (b : BorBuilder n) (i j : Fin N), b.WellFormed →
      let r := emitOne b i j
      b.IsPrefix r.1 ∧ r.1.WellFormed ∧ r.2 < r.1.size ∧
      r.1.size ≤ b.size + stepSize ∧
      depthWire r.1.gates r.2 ≤ maxDepth ∧
      ∀ x : Fin n → Bool, evalWire r.1.gates x r.2 = P x i j) :
    ∀ (ps : List (Fin N × Fin N)) (b : BorBuilder n) (acc : Fin N → Fin N → Nat),
      ps.Nodup → b.WellFormed →
      let res := emitEntriesAux b emitOne acc ps
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.1.size ≤ b.size + ps.length * stepSize ∧
      (∀ i j, (i, j) ∉ ps → res.2 i j = acc i j) ∧
      (∀ i j, (i, j) ∈ ps →
        res.2 i j < res.1.size ∧
        depthWire res.1.gates (res.2 i j) ≤ maxDepth ∧
        ∀ x : Fin n → Bool, evalWire res.1.gates x (res.2 i j) = P x i j)
  | [], b, acc, _, hb => by
      dsimp only [emitEntriesAux]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, fun _ _ _ => rfl, (fun _ _ h => nomatch h)⟩
  | (i, j) :: rest, b, acc, hnd, hb => by
      rw [List.nodup_cons] at hnd
      dsimp only [emitEntriesAux]
      have h1 := hEmit b i j hb
      let acc₁ : Fin N → Fin N → Nat :=
        fun i' j' => if i' = i ∧ j' = j then (emitOne b i j).2 else acc i' j'
      have ih := emitEntriesAux_spec emitOne stepSize maxDepth P hEmit rest
        (emitOne b i j).1 acc₁ hnd.2 h1.2.1
      refine ⟨h1.1.trans ih.1, ih.2.1, ?_, ?_, ?_⟩
      · have hsz1 := h1.2.2.2.1
        have hsz2 := ih.2.2.1
        dsimp only [acc₁] at hsz2
        simp only [List.length_cons]
        have hmul : (rest.length + 1) * stepSize = stepSize + rest.length * stepSize := by ring
        omega
      · intro i' j' hnot
        have hne : ¬ (i' = i ∧ j' = j) := by
          rintro ⟨rfl, rfl⟩
          exact hnot (List.mem_cons_self ..)
        have hnot_rest : (i', j') ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
        rw [ih.2.2.2.1 i' j' hnot_rest]
        dsimp only [acc₁]
        simp [hne]
      · intro i' j' hmem
        rw [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hkeep := ih.2.2.2.1 i' j' hnd.1
          rw [hkeep]
          dsimp only [acc₁]
          simp only [and_self, ↓reduceIte]
          refine ⟨Nat.lt_of_lt_of_le h1.2.2.1 ih.1.size_le, ?_, fun x => ?_⟩
          · rw [ih.1.depthWire_eq (emitOne b i' j').2 h1.2.2.1]
            exact h1.2.2.2.2.1
          · rw [ih.1.evalWire_eq x (emitOne b i' j').2 h1.2.2.1]
            exact h1.2.2.2.2.2 x
        · exact ih.2.2.2.2 i' j' hmem

/-- Emit the `N` pairwise `AND` products `mat i k ∧ mat k j` for `k ∈ ks`. -/
def emitAndList {n N : Nat} (b : BorBuilder n) (mat : Fin N → Fin N → Nat)
    (i j : Fin N) : List (Fin N) → BorBuilder n × List Nat
  | [] => (b, [])
  | k :: ks =>
      let (b₁, w) := b.emit (.and (mat i k) (mat k j))
      let (b₂, ws) := emitAndList b₁ mat i j ks
      (b₂, w :: ws)

/-- Exact specification for `emitAndList`. -/
theorem emitAndList_spec {n N : Nat} (mat : Fin N → Fin N → Nat) (i j : Fin N) :
    ∀ (ks : List (Fin N)) (b : BorBuilder n) (d : Nat),
      b.WellFormed →
      (∀ u v, mat u v < b.size ∧ depthWire b.gates (mat u v) ≤ d) →
      let res := emitAndList b mat i j ks
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2.length = ks.length ∧
      res.1.size = b.size + ks.length ∧
      (∀ w ∈ res.2, w < res.1.size ∧ depthWire res.1.gates w ≤ d + 1) ∧
      ∀ x : Fin n → Bool,
        res.2.any (evalWire res.1.gates x) =
          ks.any (fun k => evalWire b.gates x (mat i k) && evalWire b.gates x (mat k j))
  | [], b, d, hb, _ => by
      dsimp only [emitAndList]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, rfl, (Nat.add_zero _).symm,
        (fun _ h => nomatch h), fun _ => rfl⟩
  | k :: ks, b, d, hb, hmat => by
      dsimp only [emitAndList]
      have hik := hmat i k
      have hkj := hmat k j
      have hp1 : b.IsPrefix (b.emit (.and (mat i k) (mat k j))).1 := b.emit_isPrefix _
      have hb1 : (b.emit (.and (mat i k) (mat k j))).1.WellFormed :=
        b.emit_wellFormed hb ⟨hik.1, hkj.1⟩
      have hsz1 : (b.emit (.and (mat i k) (mat k j))).1.size = b.size + 1 := b.emit_size _
      have hw1_lt : (b.emit (.and (mat i k) (mat k j))).2 <
          (b.emit (.and (mat i k) (mat k j))).1.size := by
        rw [hsz1]; exact Nat.lt_succ_self _
      have hw1_dep : depthWire (b.emit (.and (mat i k) (mat k j))).1.gates
          (b.emit (.and (mat i k) (mat k j))).2 ≤ d + 1 := by
        rw [(b.emit_and_spec (mat i k) (mat k j) (fun _ => false)).2]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hik.2, hkj.2⟩)
      have hmat1 : ∀ u v, mat u v < (b.emit (.and (mat i k) (mat k j))).1.size ∧
          depthWire (b.emit (.and (mat i k) (mat k j))).1.gates (mat u v) ≤ d := fun u v =>
        ⟨Nat.lt_of_lt_of_le (hmat u v).1 hp1.size_le,
         by rw [hp1.depthWire_eq (mat u v) (hmat u v).1]; exact (hmat u v).2⟩
      have ih := emitAndList_spec mat i j ks (b.emit (.and (mat i k) (mat k j))).1 d hb1 hmat1
      refine ⟨hp1.trans ih.1, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · simp only [List.length_cons, ih.2.2.1]
      · have hsz2 := ih.2.2.2.1
        simp only [List.length_cons]
        omega
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨Nat.lt_of_lt_of_le hw1_lt ih.1.size_le,
            by rw [ih.1.depthWire_eq (b.emit (.and (mat i k) (mat k j))).2 hw1_lt]; exact hw1_dep⟩
        · exact ih.2.2.2.2.1 w hw
      · simp only [List.any_cons]
        rw [ih.1.evalWire_eq x (b.emit (.and (mat i k) (mat k j))).2 hw1_lt,
          (b.emit_and_spec (mat i k) (mat k j) x).1, ih.2.2.2.2.2 x]
        congr 1
        apply list_any_congr
        intro k' _
        rw [hp1.evalWire_eq x (mat i k') (hmat i k').1,
          hp1.evalWire_eq x (mat k' j) (hmat k' j).1]

/-- Emit one entry `(i, j)` of the squared Boolean matrix: `⋁_{k : Fin N} (mat i k ∧ mat k j)`. -/
def emitSqEntry {n N : Nat} (b : BorBuilder n) (mat : Fin N → Fin N → Nat)
    (i j : Fin N) : BorBuilder n × Nat :=
  let (b₁, prods) := emitAndList b mat i j (List.finRange N)
  emitBalancedOr b₁ prods

/-- Exact specification for `emitSqEntry`. -/
theorem emitSqEntry_spec {n N : Nat} {b : BorBuilder n} (hb : b.WellFormed)
    (mat : Fin N → Fin N → Nat) (d : Nat)
    (hmat : ∀ u v, mat u v < b.size ∧ depthWire b.gates (mat u v) ≤ d) (i j : Fin N) :
    let res := emitSqEntry b mat i j
    b.IsPrefix res.1 ∧
    res.1.WellFormed ∧
    res.2 < res.1.size ∧
    res.1.size ≤ b.size + (N + max N 1) ∧
    depthWire res.1.gates res.2 ≤ d + Nat.clog 2 N + 1 ∧
    ∀ x : Fin n → Bool,
      evalWire res.1.gates x res.2 = true ↔
        ∃ k : Fin N, evalWire b.gates x (mat i k) = true ∧ evalWire b.gates x (mat k j) = true := by
  dsimp only [emitSqEntry]
  have hand := emitAndList_spec mat i j (List.finRange N) b d hb hmat
  have hplen : (emitAndList b mat i j (List.finRange N)).2.length = N := by
    rw [hand.2.2.1, List.length_finRange]
  have hor := emitBalancedOr_spec hand.2.1 (emitAndList b mat i j (List.finRange N)).2
    (d + 1) hand.2.2.2.2.1
  refine ⟨hand.1.trans hor.1, hor.2.1, hor.2.2.1, ?_, ?_, fun x => ?_⟩
  · have hsz1 := hand.2.2.2.1
    rw [List.length_finRange] at hsz1
    have hsz2 := hor.2.2.2.1
    rw [hplen] at hsz2
    omega
  · have hdep := hor.2.2.2.2.1
    rw [hplen] at hdep
    omega
  · rw [hor.2.2.2.2.2 x, hand.2.2.2.2.2 x, List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      rw [Bool.and_eq_true] at hk
      exact ⟨k, hk⟩
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨k, List.mem_finRange k, by simp [hk1, hk2]⟩

/-- One parallel round of `N × N` Boolean matrix squaring (`depth + ⌈log₂ N⌉ + 1`,
`size + N² * (N + max N 1) ≤ size + 2 * N³` for `N ≥ 1`). -/
def emitBoolMatSq {n N : Nat} (b : BorBuilder n) (mat : Fin N → Fin N → Nat) :
    BorBuilder n × (Fin N → Fin N → Nat) :=
  emitEntriesAux b (fun b' i j => emitSqEntry b' mat i j) (fun _ _ => 0) (allFinPairs N)

/-- Exact specification for `emitBoolMatSq`. -/
theorem emitBoolMatSq_spec {n N : Nat} {b : BorBuilder n} (hb : b.WellFormed)
    (mat : Fin N → Fin N → Nat) (d : Nat)
    (hmat : ∀ u v, mat u v < b.size ∧ depthWire b.gates (mat u v) ≤ d) :
    let res := emitBoolMatSq b mat
    b.IsPrefix res.1 ∧
    res.1.WellFormed ∧
    res.1.size ≤ b.size + N * N * (N + max N 1) ∧
    (∀ i j, res.2 i j < res.1.size ∧ depthWire res.1.gates (res.2 i j) ≤ d + Nat.clog 2 N + 1) ∧
    ∀ (x : Fin n → Bool) (i j : Fin N),
      evalWire res.1.gates x (res.2 i j) = true ↔
        ∃ k : Fin N, evalWire b.gates x (mat i k) = true ∧ evalWire b.gates x (mat k j) = true := by
  dsimp only [emitBoolMatSq]
  have hEmit : ∀ (b' : BorBuilder n) (i j : Fin N), b'.WellFormed →
      b.IsPrefix b' →
      let r := emitSqEntry b' mat i j
      b'.IsPrefix r.1 ∧ r.1.WellFormed ∧ r.2 < r.1.size ∧
      r.1.size ≤ b'.size + (N + max N 1) ∧
      depthWire r.1.gates r.2 ≤ d + Nat.clog 2 N + 1 ∧
      ∀ x : Fin n → Bool,
        evalWire r.1.gates x r.2 =
          (List.finRange N).any
            (fun k => evalWire b.gates x (mat i k) && evalWire b.gates x (mat k j)) := by
    intro b' i j hb' hpref
    have hmat' : ∀ u v, mat u v < b'.size ∧ depthWire b'.gates (mat u v) ≤ d := fun u v =>
      ⟨Nat.lt_of_lt_of_le (hmat u v).1 hpref.size_le,
       by rw [hpref.depthWire_eq (mat u v) (hmat u v).1]; exact (hmat u v).2⟩
    have hsq := emitSqEntry_spec hb' mat d hmat' i j
    refine ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2.1, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hsq.2.2.2.2.2 x, List.any_eq_true]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      rw [hpref.evalWire_eq x (mat i k) (hmat i k).1] at hk1
      rw [hpref.evalWire_eq x (mat k j) (hmat k j).1] at hk2
      exact ⟨k, List.mem_finRange k, by simp [hk1, hk2]⟩
    · rintro ⟨k, _, hk⟩
      rw [Bool.and_eq_true] at hk
      refine ⟨k, ?_, ?_⟩
      · rw [hpref.evalWire_eq x (mat i k) (hmat i k).1]; exact hk.1
      · rw [hpref.evalWire_eq x (mat k j) (hmat k j).1]; exact hk.2
  have haux :
      ∀ (ps : List (Fin N × Fin N)) (b' : BorBuilder n) (acc : Fin N → Fin N → Nat),
        ps.Nodup → b'.WellFormed → b.IsPrefix b' →
        let res := emitEntriesAux b' (fun b'' i j => emitSqEntry b'' mat i j) acc ps
        b'.IsPrefix res.1 ∧
        res.1.WellFormed ∧
        res.1.size ≤ b'.size + ps.length * (N + max N 1) ∧
        (∀ i j, (i, j) ∉ ps → res.2 i j = acc i j) ∧
        (∀ i j, (i, j) ∈ ps →
          res.2 i j < res.1.size ∧
          depthWire res.1.gates (res.2 i j) ≤ d + Nat.clog 2 N + 1 ∧
          ∀ x : Fin n → Bool,
            evalWire res.1.gates x (res.2 i j) =
              (List.finRange N).any
                (fun k => evalWire b.gates x (mat i k) && evalWire b.gates x (mat k j))) := by
    intro ps
    induction ps with
    | nil =>
        intro b' acc _ hb' _
        dsimp only [emitEntriesAux]
        exact ⟨BorBuilder.IsPrefix.refl b', hb', by simp, fun _ _ _ => rfl,
          (fun _ _ h => nomatch h)⟩
    | cons p rest ih =>
        rcases p with ⟨i, j⟩
        intro b' acc hnd hb' hpref
        rw [List.nodup_cons] at hnd
        dsimp only [emitEntriesAux]
        have h1 := hEmit b' i j hb' hpref
        let acc₁ : Fin N → Fin N → Nat :=
          fun i' j' => if i' = i ∧ j' = j then (emitSqEntry b' mat i j).2 else acc i' j'
        have h2 := ih (emitSqEntry b' mat i j).1 acc₁ hnd.2 h1.2.1 (hpref.trans h1.1)
        refine ⟨h1.1.trans h2.1, h2.2.1, ?_, ?_, ?_⟩
        · have hsz1 := h1.2.2.2.1
          have hsz2 := h2.2.2.1
          dsimp only [acc₁] at hsz2
          simp only [List.length_cons]
          have hmul : (rest.length + 1) * (N + max N 1) =
              (N + max N 1) + rest.length * (N + max N 1) := by ring
          omega
        · intro i' j' hnot
          have hne : ¬ (i' = i ∧ j' = j) := by
            rintro ⟨rfl, rfl⟩; exact hnot (List.mem_cons_self ..)
          have hnot_rest : (i', j') ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
          rw [h2.2.2.2.1 i' j' hnot_rest]
          dsimp only [acc₁]
          simp [hne]
        · intro i' j' hmem
          rw [List.mem_cons] at hmem
          rcases hmem with heq | hmem
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [h2.2.2.2.1 i' j' hnd.1]
            dsimp only [acc₁]
            simp only [and_self, ↓reduceIte]
            refine ⟨Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le, ?_, fun x => ?_⟩
            · rw [h2.1.depthWire_eq (emitSqEntry b' mat i' j').2 h1.2.2.1]; exact h1.2.2.2.2.1
            · rw [h2.1.evalWire_eq x (emitSqEntry b' mat i' j').2 h1.2.2.1]; exact h1.2.2.2.2.2 x
          · exact h2.2.2.2.2 i' j' hmem
  have hall := haux (allFinPairs N) b (fun _ _ => 0) (nodup_allFinPairs N) hb
    (BorBuilder.IsPrefix.refl b)
  refine ⟨hall.1, hall.2.1, ?_, ?_, ?_⟩
  · rw [allFinPairs_length] at hall
    exact hall.2.2.1
  · intro i j
    have hm := hall.2.2.2.2 i j (mem_allFinPairs (i, j))
    exact ⟨hm.1, hm.2.1⟩
  · intro x i j
    have hm := hall.2.2.2.2 i j (mem_allFinPairs (i, j))
    rw [hm.2.2 x, List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      rw [Bool.and_eq_true] at hk
      exact ⟨k, hk⟩
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨k, List.mem_finRange k, by simp [hk1, hk2]⟩

/-- Iterate parallel Boolean matrix squaring `rounds` times. -/
def emitBoolMatIterSq {n N : Nat} (b : BorBuilder n) :
    Nat → (Fin N → Fin N → Nat) → BorBuilder n × (Fin N → Fin N → Nat)
  | 0, mat => (b, mat)
  | r + 1, mat =>
      let (b₁, mat₁) := emitBoolMatSq b mat
      emitBoolMatIterSq b₁ r mat₁

/-- Exact specification for `emitBoolMatIterSq`: `r` rounds of matrix squaring compute exact
`WalkLe E (2 ^ r)` in depth `+ r * (Nat.clog 2 N + 1)` and size `+ r * N² * (N + max N 1)`. -/
theorem emitBoolMatIterSq_spec {n N : Nat} :
    ∀ (r : Nat) (b : BorBuilder n) (mat : Fin N → Fin N → Nat) (d : Nat)
      (E : (Fin n → Bool) → Fin N → Fin N → Bool),
      b.WellFormed →
      (∀ u v, mat u v < b.size ∧ depthWire b.gates (mat u v) ≤ d) →
      (∀ x u v, evalWire b.gates x (mat u v) = reflEdge (E x) u v) →
      let res := emitBoolMatIterSq b r mat
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.1.size ≤ b.size + r * (N * N * (N + max N 1)) ∧
      (∀ i j, res.2 i j < res.1.size ∧
        depthWire res.1.gates (res.2 i j) ≤ d + r * (Nat.clog 2 N + 1)) ∧
      ∀ (x : Fin n → Bool) (i j : Fin N),
        evalWire res.1.gates x (res.2 i j) = true ↔ WalkLe (E x) (2 ^ r) i j
  | 0, b, mat, d, E, hb, hmat, heval => by
      dsimp only [emitBoolMatIterSq]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, ?_, ?_⟩
      · intro i j
        exact ⟨(hmat i j).1, by simpa using (hmat i j).2⟩
      · intro x i j
        rw [Nat.pow_zero, walkLe_one_iff_reflEdge, heval x i j]
  | r + 1, b, mat, d, E, hb, hmat, heval => by
      dsimp only [emitBoolMatIterSq]
      have hsq := emitBoolMatSq_spec hb mat d hmat
      have hmat_step : ∀ (x : Fin n → Bool) (i j : Fin N),
          evalWire (emitBoolMatSq b mat).1.gates x ((emitBoolMatSq b mat).2 i j) = true ↔
            WalkLe (E x) 2 i j := by
        intro x i j
        rw [hsq.2.2.2.2 x i j]
        have h1 : WalkLe (E x) 2 i j ↔ WalkLe (E x) (1 + 1) i j := Iff.rfl
        rw [h1, walkLe_add_iff]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          rw [heval x i k, ← walkLe_one_iff_reflEdge] at hk1
          rw [heval x k j, ← walkLe_one_iff_reflEdge] at hk2
          exact ⟨k, hk1, hk2⟩
        · rintro ⟨k, hk1, hk2⟩
          rw [walkLe_one_iff_reflEdge, ← heval x i k] at hk1
          rw [walkLe_one_iff_reflEdge, ← heval x k j] at hk2
          exact ⟨k, hk1, hk2⟩
      let E₂ : (Fin n → Bool) → Fin N → Fin N → Bool :=
        fun x i j => evalWire (emitBoolMatSq b mat).1.gates x ((emitBoolMatSq b mat).2 i j)
      have hE₂_refl : ∀ x u v,
          evalWire (emitBoolMatSq b mat).1.gates x ((emitBoolMatSq b mat).2 u v) =
            reflEdge (E₂ x) u v := by
        intro x u v
        dsimp only [E₂, reflEdge]
        by_cases huv : u = v
        · subst huv
          have hself : evalWire (emitBoolMatSq b mat).1.gates x
              ((emitBoolMatSq b mat).2 u u) = true :=
            (hmat_step x u u).mpr (WalkLe.refl 2 u)
          simp [hself]
        · simp [huv]
      have ih := emitBoolMatIterSq_spec r (emitBoolMatSq b mat).1 (emitBoolMatSq b mat).2
        (d + Nat.clog 2 N + 1) E₂ hsq.2.1 hsq.2.2.2.1 hE₂_refl
      have hwalk_scale : ∀ (m : Nat) (x : Fin n → Bool) (i j : Fin N),
          WalkLe (E₂ x) m i j ↔ WalkLe (E x) (2 * m) i j := by
        intro m
        induction m with
        | zero =>
            intro x i j
            constructor
            · intro hw; cases hw; exact WalkLe.refl 0 i
            · intro hw; cases hw; exact WalkLe.refl 0 i
        | succ m ihm =>
            intro x i j
            have h2m : 2 * (m + 1) = 2 + 2 * m := by ring
            have hm1 : m + 1 = 1 + m := by ring
            rw [h2m, hm1, walkLe_add_iff, walkLe_add_iff]
            constructor
            · rintro ⟨w, hw1, hwm⟩
              rw [walkLe_one_iff_reflEdge, ← hE₂_refl x i w, hmat_step x i w] at hw1
              exact ⟨w, hw1, (ihm x w j).mp hwm⟩
            · rintro ⟨w, hw2, hwm⟩
              rw [← hmat_step x i w, hE₂_refl x i w, ← walkLe_one_iff_reflEdge] at hw2
              exact ⟨w, hw2, (ihm x w j).mpr hwm⟩
      refine ⟨hsq.1.trans ih.1, ih.2.1, ?_, ?_, ?_⟩
      · have hsz1 := hsq.2.2.1
        have hsz2 := ih.2.2.1
        have hmul : (r + 1) * (N * N * (N + max N 1)) =
            N * N * (N + max N 1) + r * (N * N * (N + max N 1)) := by ring
        omega
      · intro i j
        have hij := ih.2.2.2.1 i j
        refine ⟨hij.1, ?_⟩
        have hmul : (r + 1) * (Nat.clog 2 N + 1) =
            Nat.clog 2 N + 1 + r * (Nat.clog 2 N + 1) := by ring
        omega
      · intro x i j
        rw [ih.2.2.2.2 x i j, hwalk_scale (2 ^ r) x i j]
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]

/-! ## Section 3: Borodin's Theorem 2 (`NSPACE(S) ⊆ SIZE_DEPTH(2^{O(S)}, O(S²))`) & Savitch -/

/-- Emit the initial reflexive configuration adjacency matrix `A₀(u, v) = (u = v) ∨ guard u v`
of a nondeterministic space-bounded machine `M : NSpaceMachine n`. -/
def emitInitReflMat {n : Nat} (b : BorBuilder n) (M : NSpaceMachine n) :
    BorBuilder n × (Fin M.numConfigs → Fin M.numConfigs → Nat) :=
  emitEntriesAux b
    (fun b' u v => if u = v then b'.emit (.const true) else emitGuard b' (M.guard u v))
    (fun _ _ => 0)
    (allFinPairs M.numConfigs)

/-- Exact specification for `emitInitReflMat`: adds `≤ 2 * N²` gates, depth `≤ 1`, exact
`reflEdge (M.edge x)` semantics. -/
theorem emitInitReflMat_spec {n : Nat} (M : NSpaceMachine n) :
    let res := emitInitReflMat (BorBuilder.empty n) M
    res.1.WellFormed ∧
    res.1.size ≤ 2 * M.numConfigs ^ 2 ∧
    (∀ u v, res.2 u v < res.1.size ∧ depthWire res.1.gates (res.2 u v) ≤ 1) ∧
    ∀ (x : Fin n → Bool) (u v : Fin M.numConfigs),
      evalWire res.1.gates x (res.2 u v) = reflEdge (M.edge x) u v := by
  dsimp only [emitInitReflMat]
  have hEmit : ∀ (b' : BorBuilder n) (u v : Fin M.numConfigs), b'.WellFormed →
      let r := if u = v then b'.emit (.const true) else emitGuard b' (M.guard u v)
      b'.IsPrefix r.1 ∧ r.1.WellFormed ∧ r.2 < r.1.size ∧
      r.1.size ≤ b'.size + 2 ∧
      depthWire r.1.gates r.2 ≤ 1 ∧
      ∀ x : Fin n → Bool, evalWire r.1.gates x r.2 = reflEdge (M.edge x) u v := by
    intro b' u v hb'
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine ⟨b'.emit_isPrefix _, b'.emit_wellFormed hb' trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b'.emit_size]; exact Nat.lt_succ_self _
      · rw [b'.emit_size]; omega
      · rw [(b'.emit_const_spec true (fun _ => false)).2]; omega
      · rw [(b'.emit_const_spec true x).1, reflEdge_self]
    · simp only [huv, ↓reduceIte]
      have hg := emitGuard_spec hb' (M.guard u v)
      refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, fun x => ?_⟩
      rw [hg.2.2.2.2.2 x]
      simp [reflEdge, huv, NSpaceMachine.edge]
  have hall := emitEntriesAux_spec
    (fun b' u v => if u = v then b'.emit (.const true) else emitGuard b' (M.guard u v))
    2 1 (fun x u v => reflEdge (M.edge x) u v) hEmit
    (allFinPairs M.numConfigs) (BorBuilder.empty n) (fun _ _ => 0)
    (nodup_allFinPairs M.numConfigs) (BorBuilder.empty_wellFormed n)
  refine ⟨hall.2.1, ?_, ?_, ?_⟩
  · have hsz := hall.2.2.1
    rw [allFinPairs_length] at hsz
    dsimp only [BorBuilder.empty, BorBuilder.size, List.length_nil] at hsz ⊢
    have hsq : M.numConfigs * M.numConfigs * 2 = 2 * M.numConfigs ^ 2 := by ring
    omega
  · intro u v
    have hm := hall.2.2.2.2 u v (mem_allFinPairs (u, v))
    exact ⟨hm.1, hm.2.1⟩
  · intro x u v
    exact (hall.2.2.2.2 u v (mem_allFinPairs (u, v))).2.2 x

/-- **Borodin's Transitive-Closure Circuit (`borodinReachCircuit`):**
Compiles any nondeterministic space-`S` machine `M : NSpaceMachine n` into a fan-in-2 Boolean DAG
circuit via `Nat.clog 2 M.numConfigs` rounds of parallel Boolean matrix squaring. -/
def borodinReachCircuit {n : Nat} (M : NSpaceMachine n) : BorCircuit n :=
  let (b₀, mat₀) := emitInitReflMat (BorBuilder.empty n) M
  let (bF, matF) := emitBoolMatIterSq b₀ (Nat.clog 2 M.numConfigs) mat₀
  bF.toCircuit (matF M.start M.accept)

/-- `borodinReachCircuit M` is topologically well-formed. -/
theorem borodinReachCircuit_wellFormed {n : Nat} (M : NSpaceMachine n) :
    (borodinReachCircuit M).WellFormed := by
  dsimp only [borodinReachCircuit, BorBuilder.toCircuit, BorCircuit.WellFormed]
  have hinit := emitInitReflMat_spec M
  let r0 := emitInitReflMat (BorBuilder.empty n) M
  have hiter := emitBoolMatIterSq_spec (Nat.clog 2 M.numConfigs) r0.1 r0.2 1 M.edge
    hinit.1 hinit.2.2.1 hinit.2.2.2
  exact ⟨(hiter.2.2.2.1 M.start M.accept).1, hiter.2.1⟩

/-- Exact depth bound for `borodinReachCircuit M`:
`depth ≤ 1 + ⌈log₂ N⌉ * (⌈log₂ N⌉ + 1) ≤ (M.space + 1) ^ 2`. -/
theorem borodinReachCircuit_depth_le {n : Nat} (M : NSpaceMachine n) :
    (borodinReachCircuit M).depth ≤
      1 + Nat.clog 2 M.numConfigs * (Nat.clog 2 M.numConfigs + 1) ∧
    (borodinReachCircuit M).depth ≤ (M.space + 1) ^ 2 := by
  dsimp only [borodinReachCircuit, BorBuilder.toCircuit, BorCircuit.depth, BorCircuit.depthWire]
  have hinit := emitInitReflMat_spec M
  have hiter := emitBoolMatIterSq_spec (Nat.clog 2 M.numConfigs)
    (emitInitReflMat (BorBuilder.empty n) M).1 (emitInitReflMat (BorBuilder.empty n) M).2 1 M.edge
    hinit.1 hinit.2.2.1 hinit.2.2.2
  have hd1 := (hiter.2.2.2.1 M.start M.accept).2
  have hclog : Nat.clog 2 M.numConfigs ≤ M.space := Nat.clog_le_of_le_pow M.configs_le
  refine ⟨hd1, ?_⟩
  have hmul : Nat.clog 2 M.numConfigs * (Nat.clog 2 M.numConfigs + 1) ≤
      M.space * (M.space + 1) :=
    Nat.mul_le_mul hclog (Nat.succ_le_succ hclog)
  have hsq : (M.space + 1) ^ 2 = 1 + M.space * (M.space + 1) + M.space := by ring
  omega

/-- Exact size bound for `borodinReachCircuit M`:
`size ≤ 2 * N² + 2 * ⌈log₂ N⌉ * N³ + 1 ≤ 2 * (S + 1) * 2 ^ (3 * S) + 1`. -/
theorem borodinReachCircuit_size_le {n : Nat} (M : NSpaceMachine n) :
    (borodinReachCircuit M).size ≤
      2 * M.numConfigs ^ 2 + 2 * Nat.clog 2 M.numConfigs * M.numConfigs ^ 3 + 1 ∧
    (borodinReachCircuit M).size ≤ 2 * (M.space + 1) * 2 ^ (3 * M.space) + 1 := by
  dsimp only [borodinReachCircuit, BorBuilder.toCircuit, BorCircuit.size]
  have hinit := emitInitReflMat_spec M
  have hiter := emitBoolMatIterSq_spec (Nat.clog 2 M.numConfigs)
    (emitInitReflMat (BorBuilder.empty n) M).1 (emitInitReflMat (BorBuilder.empty n) M).2 1 M.edge
    hinit.1 hinit.2.2.1 hinit.2.2.2
  have hNpos : 1 ≤ M.numConfigs := Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ M.start))
  have hmax : max M.numConfigs 1 = M.numConfigs := Nat.max_eq_left hNpos
  have hsz1 :
      (emitBoolMatIterSq (emitInitReflMat (BorBuilder.empty n) M).1
        (Nat.clog 2 M.numConfigs) (emitInitReflMat (BorBuilder.empty n) M).2).1.gates.length ≤
      2 * M.numConfigs ^ 2 + 2 * Nat.clog 2 M.numConfigs * M.numConfigs ^ 3 := by
    have ha := hinit.2.1
    have hb := hiter.2.2.1
    dsimp only [BorBuilder.size] at ha hb
    rw [hmax] at hb
    have hcube :
        Nat.clog 2 M.numConfigs * (M.numConfigs * M.numConfigs * (M.numConfigs + M.numConfigs)) =
        2 * Nat.clog 2 M.numConfigs * M.numConfigs ^ 3 := by ring
    omega
  refine ⟨by omega, ?_⟩
  have hclog : Nat.clog 2 M.numConfigs ≤ M.space := Nat.clog_le_of_le_pow M.configs_le
  have hN2_le_N3 : M.numConfigs ^ 2 ≤ M.numConfigs ^ 3 := by
    have h1 : M.numConfigs ^ 2 * 1 ≤ M.numConfigs ^ 2 * M.numConfigs :=
      Nat.mul_le_mul_left _ hNpos
    simpa [pow_succ, Nat.mul_one] using h1
  have hN3_le : M.numConfigs ^ 3 ≤ 2 ^ (3 * M.space) := by
    calc M.numConfigs ^ 3 ≤ (2 ^ M.space) ^ 3 := Nat.pow_le_pow_left M.configs_le 3
      _ = 2 ^ (M.space * 3) := (Nat.pow_mul 2 M.space 3).symm
      _ = 2 ^ (3 * M.space) := by rw [Nat.mul_comm]
  have hterm1 : 2 * M.numConfigs ^ 2 ≤ 2 * 2 ^ (3 * M.space) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans hN2_le_N3 hN3_le)
  have hterm2 : 2 * Nat.clog 2 M.numConfigs * M.numConfigs ^ 3 ≤ 2 * M.space * 2 ^ (3 * M.space) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog) hN3_le
  have hexp : 2 * (M.space + 1) * 2 ^ (3 * M.space) =
      2 * 2 ^ (3 * M.space) + 2 * M.space * 2 ^ (3 * M.space) := by ring
  omega

/-- **Borodin's Theorem 2 (`borodin77_matSq_reach_iff`):**
For every nondeterministic space-`S` machine `M : NSpaceMachine n` and input `x : Fin n → Bool`,
`borodinReachCircuit M` accepts `x` iff `M` accepts `x`. -/
theorem borodin77_matSq_reach_iff {n : Nat} (M : NSpaceMachine n) (x : Fin n → Bool) :
    (borodinReachCircuit M).eval x = true ↔ M.accepts x := by
  dsimp only [borodinReachCircuit, BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire,
    NSpaceMachine.accepts]
  have hinit := emitInitReflMat_spec M
  let r0 := emitInitReflMat (BorBuilder.empty n) M
  have hiter := emitBoolMatIterSq_spec (Nat.clog 2 M.numConfigs) r0.1 r0.2 1 M.edge
    hinit.1 hinit.2.2.1 hinit.2.2.2
  rw [hiter.2.2.2.2 x M.start M.accept, walkLe_two_pow_clog_iff_reachable]

/-- **Borodin's Circuit-Theoretic Savitch Machine (`borodin77_savitch_machine`):**
Composing Theorem 2 (`borodinReachCircuit`) with Theorem 1 (`dfsSpaceMachine`) compiles any
nondeterministic space-`S` machine into a deterministic space-`O(S²)` machine. -/
def borodin77_savitch_machine {n : Nat} (M : NSpaceMachine n) : SpaceMachine n :=
  dfsSpaceMachine (borodinReachCircuit M)

/-- Exact correctness and `2 * (S + 1)² + 3`-bit deterministic space bound for
`borodin77_savitch_machine` (`NSPACE(S) ⊆ DSPACE(O(S²))`). -/
theorem borodin77_savitch_machine_spec {n : Nat} (M : NSpaceMachine n) :
    (borodin77_savitch_machine M).space ≤ 2 * (M.space + 1) ^ 2 + 3 ∧
    ∀ x : Fin n → Bool, (borodin77_savitch_machine M).accepts x ↔ M.accepts x := by
  have h1 := borodin77_depth_subseteq_dspace (borodinReachCircuit_wellFormed M)
  have h2 := (borodinReachCircuit_depth_le M).2
  refine ⟨by dsimp only [borodin77_savitch_machine]; omega, fun x => ?_⟩
  dsimp only [borodin77_savitch_machine]
  rw [h1.2 x, borodin77_matSq_reach_iff M x]

end PNP.Borodin77SavitchMatrixSquareCore
