/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16RenamingModelCore

/-!
# Wait-Free Adaptive Renaming Atomic-Scan Core (Helmi-Higham-Woelfel 2014/2016)

This module formalizes Section 5.1 (Wait-Free One-Shot `(b - 1)`-Bounded `(k(k + 1)/2)`-Adaptive
Renaming Using Atomic Scan, Algorithm 1 / Figure 1, and Lemmas 5.1-5.11) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Atomic-Scan Algorithm 1 Model & Invariants:**
   - `WFAtomState`, `WFAtomConfig`, `wfAtomStep`, `wfAtomExec`, `wfWriteCount`,
     `wfAtom_invariants`, and Observation 5.1 (`obs_5_1_write_self_mem`).
2. **Safety (Lemmas 5.1-5.4):**
   - `wfAtom_badRegs_inj`: unified bad-register writer injection yielding both Lemma 5.1
     (`lemma_5_1_regConfig`) and Lemma 5.5 (`lemma_5_5_kcomplete`).
   - `lemma_5_2_same_size_eq`, `lemma_5_3_atom_distinct`, and `lemma_5_4_atom_namespace`:
     name uniqueness and `(b - 1)`-bounded `(k(k + 1)/2)`-adaptive name-space bounds.
3. **Wait-Free Write Complexity (Lemmas 5.5-5.11):**
   - `lemma_5_6_second_write`, `lemma_5_7_b_writes_progress`, `lemma_5_8_bk2_write`,
     `lemma_5_9_interrupt_writers`, `lemma_5_10_k_to_k_succ`, and `lemma_5_11_all_writes`:
     every process performs at most `totalWriteBound b <= 2 * b^4 * (Nat.log2 b + 1)` writes.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16WaitFreeAtomicCore

open PNP.HelmiHW16RenamingModelCore

/-! ## Section 1: Atomic-Scan Algorithm 1 (Safety and Write Complexity) -/

/-- Reflexivity of `NatSet.subset`. -/
theorem natSet_subset_refl (s : NatSet) : s.subset s :=
  fun _ h => h

/-- Transitivity of `NatSet.subset`. -/
theorem natSet_subset_trans {s t u : NatSet} (hst : s.subset t) (htu : t.subset u) :
    s.subset u :=
  fun x hx => htu x (hst x hx)

/-- Left inclusion into `NatSet.union`. -/
theorem natSet_subset_union_left (s t : NatSet) : s.subset (s.union t) :=
  fun x hx => (NatSet.mem_union x s t).mpr (Or.inl hx)

/-- Right inclusion into `NatSet.union`. -/
theorem natSet_subset_union_right (s t : NatSet) : t.subset (s.union t) :=
  fun x hx => (NatSet.mem_union x s t).mpr (Or.inr hx)

/-- Union of two subsets of `u` is a subset of `u`. -/
theorem natSet_union_subset {s t u : NatSet} (hs : s.subset u) (ht : t.subset u) :
    (s.union t).subset u := by
  intro x hx
  cases (NatSet.mem_union x s t).mp hx with
  | inl h1 => exact hs x h1
  | inr h2 => exact ht x h2

/-- Strict subset between `NatSet`s implies strict cardinality inequality. -/
theorem natSet_card_lt_of_ssubset {s t : NatSet} (hsub : s.subset t) (hne : Not (s = t)) :
    s.card < t.card := by
  have hle := NatSet.card_le_of_subset hsub
  by_cases heq : s.card = t.card
  . exact False.elim (hne (NatSet.eq_of_subset_of_card_eq hsub heq))
  . omega

/-- Union of all `b` register sets in a register view `Fin b -> NatSet`. -/
def unionRegs {b : Nat} (view : Fin b -> NatSet) : NatSet :=
  (List.finRange b).foldr (fun j acc => (view j).union acc) NatSet.empty

/-- Membership in a `foldr` union of `NatSet`s over a list of register indices. -/
theorem mem_foldr_unionRegs {b : Nat} (view : Fin b -> NatSet) (xs : List (Fin b)) (x : Nat) :
    (xs.foldr (fun j acc => (view j).union acc) NatSet.empty).mem x <->
      Exists fun j : Fin b => Membership.mem xs j /\ (view j).mem x := by
  induction xs with
  | nil =>
    exact Iff.intro (fun h => False.elim (NatSet.not_mem_empty x h))
      (fun h => by cases h with | intro _ hj => cases hj.1)
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rw [NatSet.mem_union, ih]
    constructor
    . intro h
      cases h with
      | inl ha => exact Exists.intro a (And.intro List.mem_cons_self ha)
      | inr hr =>
        cases hr with | intro j hj =>
          exact Exists.intro j (And.intro (List.mem_cons_of_mem a hj.1) hj.2)
    . intro h
      cases h with | intro j hj =>
        cases hj.1 with
        | head => exact Or.inl hj.2
        | tail _ hmem => exact Or.inr (Exists.intro j (And.intro hmem hj.2))

/-- Membership characterization for `unionRegs`. -/
theorem mem_unionRegs {b : Nat} (view : Fin b -> NatSet) (x : Nat) :
    (unionRegs view).mem x <-> Exists fun j : Fin b => (view j).mem x := by
  unfold unionRegs
  rw [mem_foldr_unionRegs]
  exact Iff.intro
    (fun h => by cases h with | intro j hj => exact Exists.intro j hj.2)
    (fun h => by cases h with | intro j hj => exact Exists.intro j (And.intro (List.mem_finRange j) hj))

/-- Every single register view entry is a subset of `unionRegs view`. -/
theorem subset_unionRegs {b : Nat} (view : Fin b -> NatSet) (j : Fin b) :
    (view j).subset (unionRegs view) :=
  fun x hx => (mem_unionRegs view x).mpr (Exists.intro j hx)

/-- Return name formula for Algorithms 1 and 2 on `0`-indexed process `p : Fin n` (encoding 1-based
identifier `p.val + 1` in the `|S| >= b` branch). -/
def wfReturnName {n : Nat} (b : Nat) (p : Fin n) (S : NatSet) : Nat :=
  if S.card <= b - 1 then
    S.card * (S.card - 1) / 2 + S.rank p.val
  else
    b * (b - 1) / 2 + p.val + 1

/-- Triangular step identity: `m * (m - 1) / 2 + m = (m + 1) * m / 2` for `1 <= m`. -/
theorem tri_add_self (m : Nat) (hm : 1 <= m) :
    m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  cases m with
  | zero => omega
  | succ k =>
    have heq : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by
      rw [Nat.mul_comm (k + 1) k]
      have h1 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.add_mul]
      omega
    have hdiv : ((k + 1) * k + 2 * (k + 1)) / 2 = (k + 1) * k / 2 + (k + 1) := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    simp only [Nat.add_sub_cancel]
    rw [<- hdiv, heq]

/-- Monotonicity of `m * (m - 1) / 2`. -/
theorem tri_pred_mono {a c : Nat} (h : a <= c) :
    a * (a - 1) / 2 <= c * (c - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- Strict triangular separation: for `1 <= a < c`, `a * (a - 1) / 2 + a <= c * (c - 1) / 2`. -/
theorem tri_strict_sep {a c : Nat} (ha : 1 <= a) (hlt : a < c) :
    a * (a - 1) / 2 + a <= c * (c - 1) / 2 := by
  rw [tri_add_self a ha]
  have h1 : (a + 1) * a = (a + 1) * ((a + 1) - 1) := by simp
  rw [h1]
  exact tri_pred_mono hlt

/-- Positivity of `wfReturnName` when `p.val` belongs to `S`. -/
theorem wfReturnName_pos {n : Nat} (b : Nat) (p : Fin n) (S : NatSet) (hp : S.mem p.val) :
    1 <= wfReturnName b p S := by
  unfold wfReturnName
  by_cases hle : S.card <= b - 1
  . simp only [hle, ite_true]
    have hrb := NatSet.rank_bounds hp
    omega
  . simp only [hle, ite_false]; omega

/-- Upper bound for `wfReturnName`: `<= k * (k + 1) / 2` when `S.card <= k <= b - 1`, and
`<= n + b * (b - 1) / 2` always (for `b >= 2`). -/
theorem wfReturnName_bounds {n : Nat} (b : Nat) (p : Fin n) (S : NatSet) (hp : S.mem p.val) :
    (forall k, S.card <= k -> k <= b - 1 -> wfReturnName b p S <= k * (k + 1) / 2) /\
    wfReturnName b p S <= n + b * (b - 1) / 2 := by
  have hrb := NatSet.rank_bounds hp
  have hsc1 : 1 <= S.card := by omega
  constructor
  . intro k hsk hkb
    have hle : S.card <= b - 1 := Nat.le_trans hsk hkb
    unfold wfReturnName; simp only [hle, ite_true]
    have h1 : S.card * (S.card - 1) / 2 + S.rank p.val <= (S.card + 1) * S.card / 2 := by
      rw [<- tri_add_self S.card hsc1]; omega
    have h2 : (S.card + 1) * S.card / 2 <= k * (k + 1) / 2 := by
      rw [Nat.mul_comm (S.card + 1) S.card]
      exact Nat.div_le_div_right (Nat.mul_le_mul hsk (Nat.add_le_add_right hsk 1))
    exact Nat.le_trans h1 h2
  . unfold wfReturnName
    by_cases hle : S.card <= b - 1
    . simp only [hle, ite_true]
      have h1 : S.card * (S.card - 1) / 2 + S.rank p.val <= (S.card + 1) * S.card / 2 := by
        rw [<- tri_add_self S.card hsc1]; omega
      have h2 : (S.card + 1) * S.card / 2 <= b * (b - 1) / 2 := by
        have hlt : S.card < b := by omega
        have hsep := tri_strict_sep hsc1 hlt
        rw [tri_add_self S.card hsc1] at hsep
        exact hsep
      omega
    . simp only [hle, ite_false]
      have hpn : p.val + 1 <= n := p.isLt
      omega

/-- Dyadic upper bound on harmonic floor-division sums: for `b < 2^e`,
`sum_{j=0}^{b-1} (N / (j + 1)) <= N * e`. -/
theorem sum_div_lt_pow2 (N : Nat) :
    forall (e b : Nat), b < 2 ^ e ->
      ((List.range b).map (fun j => N / (j + 1))).sum <= N * e := by
  intro e
  induction e with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp
  | succ e' ih =>
    intro b hb
    by_cases hlo : b < 2 ^ e'
    . have hrec := ih b hlo
      have hle : N * e' <= N * (e' + 1) := Nat.mul_le_mul_left N (Nat.le_succ e')
      exact Nat.le_trans hrec hle
    . have hpow_pos : 1 <= 2 ^ e' := Nat.one_le_pow e' 2 (by decide)
      have hsplit_len : b = (2 ^ e' - 1) + (b - (2 ^ e' - 1)) := by omega
      have hrange : List.range b =
          List.range (2 ^ e' - 1) ++
            (List.range (b - (2 ^ e' - 1))).map (fun i => i + (2 ^ e' - 1)) := by
        have haux : forall a c : Nat,
            List.range (a + c) = List.range a ++ (List.range c).map (fun i => i + a) := by
          intro a c
          induction c with
          | zero => simp
          | succ c' ihc =>
            rw [<- Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
              List.map_singleton, <- List.append_assoc, ihc]
            have hcomm : c' + a = a + c' := Nat.add_comm c' a
            rw [hcomm]
        conv => lhs; rw [hsplit_len]
        exact haux (2 ^ e' - 1) (b - (2 ^ e' - 1))
      rw [hrange, List.map_append, List.sum_append]
      have h1 : ((List.range (2 ^ e' - 1)).map (fun j => N / (j + 1))).sum <= N * e' :=
        ih (2 ^ e' - 1) (by omega)
      have h2 : (((List.range (b - (2 ^ e' - 1))).map (fun i => i + (2 ^ e' - 1))).map
          (fun j => N / (j + 1))).sum <= N := by
        have hterm : forall xs : List Nat,
            (forall x, Membership.mem xs x -> x <= N / (2 ^ e')) ->
            xs.sum <= xs.length * (N / (2 ^ e')) := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons a rest ihr =>
            intro hall
            simp only [List.sum_cons, List.length_cons]
            have ha := hall a List.mem_cons_self
            have hr := ihr (fun x hx => hall x (List.mem_cons_of_mem a hx))
            rw [Nat.add_mul, Nat.one_mul]
            omega
        have hle_len := hterm
          (((List.range (b - (2 ^ e' - 1))).map (fun i => i + (2 ^ e' - 1))).map
            (fun j => N / (j + 1)))
          (fun x hx => by
            rw [List.mem_map] at hx
            cases hx with | intro j hj =>
              rw [List.mem_map] at hj
              cases hj.1 with | intro i hi =>
                rw [<- hj.2, <- hi.2]
                have hge : 2 ^ e' <= i + (2 ^ e' - 1) + 1 := by omega
                exact Nat.div_le_div_left hge hpow_pos)
        simp only [List.length_map, List.length_range] at hle_len
        have hlen_le : b - (2 ^ e' - 1) <= 2 ^ e' := by
          have h2e : 2 ^ (e' + 1) = 2 ^ e' * 2 := Nat.pow_succ 2 e'
          omega
        have hmul1 : (b - (2 ^ e' - 1)) * (N / 2 ^ e') <= 2 ^ e' * (N / 2 ^ e') :=
          Nat.mul_le_mul_right _ hlen_le
        have hmul2 : 2 ^ e' * (N / 2 ^ e') <= N := Nat.mul_div_le N (2 ^ e')
        exact Nat.le_trans hle_len (Nat.le_trans hmul1 hmul2)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Elementary binary logarithm upper bound: `b < 2 ^ (Nat.log2 b + 1)` for every `b : Nat`. -/
theorem nat_lt_pow2_log2_succ (b : Nat) : b < 2 ^ (Nat.log2 b + 1) := by
  have haux : forall m k : Nat, k <= m -> k < 2 ^ (Nat.log2 k + 1) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; decide
    | succ m' ih =>
      intro k hk
      by_cases hlt : k < 2
      . have h1 : 1 <= 2 ^ (Nat.log2 k) := Nat.one_le_pow _ 2 (by decide)
        rw [Nat.pow_succ]; omega
      . have hlog : Nat.log2 k = Nat.log2 (k / 2) + 1 := by
          rw [Nat.log2_def]; simp only [show 2 <= k by omega, ite_true]
        have hrec := ih (k / 2) (by omega)
        rw [hlog, Nat.pow_succ]
        omega
  exact haux b b (Nat.le_refl b)

/-- Harmonic floor-division bound in terms of `Nat.log2 b + 1`. -/
theorem sum_div_le_log2 (N b : Nat) :
    ((List.range b).map (fun j => N / (j + 1))).sum <= N * (Nat.log2 b + 1) :=
  sum_div_lt_pow2 N (Nat.log2 b + 1) b (nat_lt_pow2_log2_succ b)

/-- Cyclic register index advancement `(pos + 1) mod b` (Algorithm 1 Line 5). -/
def nextPos {b : Nat} (hb : 0 < b) (pos : Fin b) : Fin b :=
  Fin.mk ((pos.val + 1) % b) (Nat.mod_lt _ hb)

/-- Local process state for atomic-scan Algorithm 1 (Figure 1, Section 5.1). -/
inductive WFAtomState (n b : Nat) where
  -- Process has not yet invoked `getName()`.
  | idle
  -- Process is poised to write `S` into `R[pos]`.
  | poisedWrite (S : NatSet) (pos : Fin b)
  -- Process just wrote `S` into `R[pos]` and is poised to execute `scan()`.
  | poisedScan (S : NatSet) (pos : Fin b)
  -- Process has completed `getName()` with final set `S` and returned name `ret`.
  | done (S : NatSet) (ret : Nat)
  deriving DecidableEq

/-- Global configuration of atomic-scan Algorithm 1. -/
structure WFAtomConfig (n b : Nat) where
  -- Local state of each process `p : Fin n`.
  proc : Fin n -> WFAtomState n b
  -- Current `NatSet` stored in each register `r : Fin b`.
  reg : Fin b -> NatSet

/-- Initial configuration of atomic-scan Algorithm 1: all processes `idle`, all registers empty. -/
def wfAtomInitCfg (n b : Nat) : WFAtomConfig n b :=
  WFAtomConfig.mk (fun _ => WFAtomState.idle) (fun _ => NatSet.empty)

/-- Post-scan transition of process `p` in Algorithm 1 given local `(S, pos)` and scanned `view`. -/
def applyWFScan {n b : Nat} (hb : 0 < b) (p : Fin n) (S : NatSet) (pos : Fin b)
    (view : Fin b -> NatSet) : WFAtomState n b :=
  let S' := (unionRegs view).union S
  let allEq := (List.finRange b).all (fun j => decide (view j = S'))
  if b <= S'.card || allEq then
    WFAtomState.done S' (wfReturnName b p S')
  else
    WFAtomState.poisedWrite S' (nextPos hb pos)

/-- Execute one atomic step of process `p` in Algorithm 1. -/
def wfAtomStep {n b : Nat} (hb : 0 < b) (C : WFAtomConfig n b) (p : Fin n) : WFAtomConfig n b :=
  match C.proc p with
  | WFAtomState.idle =>
    WFAtomConfig.mk
      (updateFn C.proc p (WFAtomState.poisedWrite (NatSet.singleton p.val) (Fin.mk 0 hb))) C.reg
  | WFAtomState.poisedWrite S pos =>
    WFAtomConfig.mk
      (updateFn C.proc p (WFAtomState.poisedScan S pos))
      (updateFn C.reg pos S)
  | WFAtomState.poisedScan S pos =>
    WFAtomConfig.mk
      (updateFn C.proc p (applyWFScan hb p S pos C.reg)) C.reg
  | WFAtomState.done _ _ => C

/-- Execute a finite process schedule in atomic-scan Algorithm 1. -/
def wfAtomExec {n b : Nat} (hb : 0 < b) :
    WFAtomConfig n b -> List (Fin n) -> WFAtomConfig n b
  | C, [] => C
  | C, p :: rest => wfAtomExec hb (wfAtomStep hb C p) rest

/-- Concatenation law for `wfAtomExec`. -/
theorem wfAtomExec_append {n b : Nat} (hb : 0 < b) (C : WFAtomConfig n b)
    (s1 s2 : List (Fin n)) :
    wfAtomExec hb C (s1 ++ s2) = wfAtomExec hb (wfAtomExec hb C s1) s2 := by
  induction s1 generalizing C with
  | nil => rfl
  | cons p _ ih => exact ih (wfAtomStep hb C p)

/-- Configuration of atomic-scan Algorithm 1 after the first `t` steps of `trace`. -/
def wfAtomCfgAt {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat) : WFAtomConfig n b :=
  wfAtomExec hb (wfAtomInitCfg n b) (trace.take t)

/-- One-step recurrence for `wfAtomCfgAt`. -/
theorem wfAtomCfgAt_succ {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) {t : Nat}
    (ht : t < trace.length) :
    wfAtomCfgAt hb trace (t + 1) = wfAtomStep hb (wfAtomCfgAt hb trace t) (trace[t]'ht) := by
  unfold wfAtomCfgAt
  rw [List.take_succ_eq_append_getElem ht, wfAtomExec_append]
  rfl

/-- Stepping process `p` leaves every other process `q != p` unchanged in `wfAtomStep`. -/
theorem wfAtomStep_proc_other {n b : Nat} (hb : 0 < b) (C : WFAtomConfig n b) {p q : Fin n}
    (hqp : Not (q = p)) : (wfAtomStep hb C p).proc q = C.proc q := by
  unfold wfAtomStep
  cases C.proc p with
  | idle => exact updateFn_other C.proc _ hqp
  | poisedWrite _ _ => exact updateFn_other C.proc _ hqp
  | poisedScan _ _ => exact updateFn_other C.proc _ hqp
  | done _ _ => rfl

/-- Local naming set carried by process `p` in `WFAtomState` (`{p.val}` while `idle`). -/
def wfAtomSetOf {n b : Nat} (p : Fin n) : WFAtomState n b -> NatSet
  | WFAtomState.idle => NatSet.singleton p.val
  | WFAtomState.poisedWrite S _ => S
  | WFAtomState.poisedScan S _ => S
  | WFAtomState.done S _ => S

/-- Predicate that step `t` in `trace` is a register write by `p` of `V` into `r`. -/
inductive IsWFAtomWrite {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat)
    (p : Fin n) (r : Fin b) (V : NatSet) : Prop where
  -- Witness of the step index, process identity, and pre-step `poisedWrite` state.
  | mk (ht : t < trace.length) (hp : trace[t]'ht = p)
      (hst : (wfAtomCfgAt hb trace t).proc p = WFAtomState.poisedWrite V r)

/-- Predicate that step `t` in `trace` is an atomic scan by `p` from state `poisedScan S pos`. -/
inductive IsWFAtomScan {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (t : Nat)
    (p : Fin n) (S : NatSet) (pos : Fin b) : Prop where
  -- Witness of the step index, process identity, and pre-step `poisedScan` state.
  | mk (ht : t < trace.length) (hp : trace[t]'ht = p)
      (hst : (wfAtomCfgAt hb trace t).proc p = WFAtomState.poisedScan S pos)

/-- Boolean indicator that step `t` in `trace` is a write by `p`. -/
def isWFWriteBy {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (p : Fin n) (t : Nat) : Bool :=
  if ht : t < trace.length then
    if trace[t]'ht = p then
      match (wfAtomCfgAt hb trace t).proc p with
      | WFAtomState.poisedWrite _ _ => true
      | _ => false
    else false
  else false

/-- Number of write steps performed by `p` in the prefix `trace.take t`. -/
def wfWriteCount {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (p : Fin n) : Nat -> Nat
  | 0 => 0
  | t + 1 => wfWriteCount hb trace p t + if isWFWriteBy hb trace p t then 1 else 0

/-- Monotonicity of `wfWriteCount`. -/
theorem wfWriteCount_mono {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (p : Fin n)
    {t1 t2 : Nat} (hle : t1 <= t2) :
    wfWriteCount hb trace p t1 <= wfWriteCount hb trace p t2 := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact Nat.le_refl 0
  | succ k ih =>
    by_cases heq : t1 = k + 1
    . subst heq; exact Nat.le_refl _
    . have hrec := ih (by omega)
      simp only [wfWriteCount]; omega

/-- A write by `p` at step `t` strictly increases `wfWriteCount` from `t` to `t + 1`. -/
theorem wfWriteCount_of_write {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) {t : Nat}
    {p : Fin n} {r : Fin b} {V : NatSet} (hw : IsWFAtomWrite hb trace t p r V) :
    wfWriteCount hb trace p (t + 1) = wfWriteCount hb trace p t + 1 := by
  cases hw with | mk ht hp hst =>
    simp only [wfWriteCount, isWFWriteBy, ht, dite_true, hp, ite_true, hst]

/-- Any strict increase in `wfWriteCount` from `t1` to `t2` yields a write by `p` in `[t1, t2)`. -/
theorem exists_write_of_wfWriteCount_lt {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    (p : Fin n) {t1 t2 : Nat} (hlt : wfWriteCount hb trace p t1 < wfWriteCount hb trace p t2) :
    Exists fun tw => t1 <= tw /\ tw < t2 /\ Exists fun r => Exists fun V =>
      IsWFAtomWrite hb trace tw p r V := by
  induction t2 with
  | zero => simp [wfWriteCount] at hlt
  | succ k ih =>
    by_cases h1 : t1 <= k
    . by_cases hwk : isWFWriteBy hb trace p k = true
      . unfold isWFWriteBy at hwk
        split at hwk
        . next hk =>
          split at hwk
          . next hp =>
            cases hst : (wfAtomCfgAt hb trace k).proc p with
            | poisedWrite V r =>
              exact Exists.intro k (And.intro h1 (And.intro (Nat.lt_succ_self k)
                (Exists.intro r (Exists.intro V (IsWFAtomWrite.mk hk hp hst)))))
            | idle => rw [hst] at hwk; cases hwk
            | poisedScan _ _ => rw [hst] at hwk; cases hwk
            | done _ _ => rw [hst] at hwk; cases hwk
          . cases hwk
        . cases hwk
      . have hwf : isWFWriteBy hb trace p k = false := by
          cases hb' : isWFWriteBy hb trace p k
          . rfl
          . exact False.elim (hwk hb')
        simp only [wfWriteCount, hwf, Bool.false_eq_true, ite_false, Nat.add_zero] at hlt
        cases ih hlt with | intro tw htw =>
          exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
    . have hge : k + 1 <= t1 := by omega
      have hm := wfWriteCount_mono hb trace p hge
      omega

/-- Exact write index localization: for any `c` with `wfWriteCount p t1 <= c < wfWriteCount p t2`,
there is a write step `tw in [t1, t2)` by `p` with `wfWriteCount p tw = c`. -/
theorem exists_write_at_count {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (p : Fin n)
    {t1 t2 c : Nat} (hlo : wfWriteCount hb trace p t1 <= c)
    (hhi : c < wfWriteCount hb trace p t2) :
    Exists fun tw => t1 <= tw /\ tw < t2 /\ wfWriteCount hb trace p tw = c /\
      Exists fun r => Exists fun V => IsWFAtomWrite hb trace tw p r V := by
  induction t2 with
  | zero => simp [wfWriteCount] at hhi
  | succ k ih =>
    by_cases hlt : c < wfWriteCount hb trace p k
    . cases ih hlt with | intro tw htw =>
        exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
    . have hck : wfWriteCount hb trace p k = c := by
        simp only [wfWriteCount] at hhi
        split at hhi <;> omega
      have hwk : isWFWriteBy hb trace p k = true := by
        simp only [wfWriteCount] at hhi
        cases hb' : isWFWriteBy hb trace p k
        . rw [hb'] at hhi; simp at hhi; omega
        . rfl
      have h1k : t1 <= k := by
        by_cases hle : t1 <= k
        . exact hle
        . have hge : k + 1 <= t1 := by omega
          have hm := wfWriteCount_mono hb trace p hge
          omega
      unfold isWFWriteBy at hwk
      split at hwk
      . next hk =>
        split at hwk
        . next hp =>
          cases hst : (wfAtomCfgAt hb trace k).proc p with
          | poisedWrite V r =>
            exact Exists.intro k (And.intro h1k (And.intro (Nat.lt_succ_self k) (And.intro hck
              (Exists.intro r (Exists.intro V (IsWFAtomWrite.mk hk hp hst))))))
          | idle => rw [hst] at hwk; cases hwk
          | poisedScan _ _ => rw [hst] at hwk; cases hwk
          | done _ _ => rw [hst] at hwk; cases hwk
        . cases hwk
      . cases hwk

/-- Single-step monotonicity of `wfAtomSetOf` and self-membership (`p.val in S_p`). -/
theorem wfAtomStep_set_mono {n b : Nat} (hb : 0 < b) (C : WFAtomConfig n b) (q p : Fin n) :
    (wfAtomSetOf p (C.proc p)).subset (wfAtomSetOf p ((wfAtomStep hb C q).proc p)) := by
  by_cases hqp : p = q
  . subst hqp
    unfold wfAtomStep
    cases hst : C.proc p with
    | idle => dsimp only; rw [updateFn_same]; exact natSet_subset_refl _
    | poisedWrite S pos => dsimp only; rw [updateFn_same]; exact natSet_subset_refl _
    | poisedScan S pos =>
      dsimp only; rw [updateFn_same]; unfold applyWFScan; dsimp only
      split <;> exact natSet_subset_union_right _ _
    | done S ret => dsimp only; rw [hst]; exact natSet_subset_refl _
  . rw [wfAtomStep_proc_other hb C hqp]; exact natSet_subset_refl _

/-- Monotonicity of `wfAtomSetOf` across steps `t1 <= t2`. -/
theorem wfAtom_set_mono {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (p : Fin n)
    {t1 t2 : Nat} (hle : t1 <= t2) (ht2 : t2 <= trace.length) :
    (wfAtomSetOf p ((wfAtomCfgAt hb trace t1).proc p)).subset
      (wfAtomSetOf p ((wfAtomCfgAt hb trace t2).proc p)) := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact natSet_subset_refl _
  | succ k ih =>
    by_cases heq : t1 = k + 1
    . subst heq; exact natSet_subset_refl _
    . have hrec := ih (by omega) (by omega)
      rw [wfAtomCfgAt_succ hb trace (by omega : k < trace.length)]
      exact natSet_subset_trans hrec (wfAtomStep_set_mono hb _ _ p)

/-- Observation 5.1 (`obs:simple`) and register/state invariants for Algorithm 1 (`2 <= b`):
(1) `p.val` belongs to `wfAtomSetOf p`, (2) every register and non-`done` process set has
cardinality `< b`, (3) every element of every register or active process set is `< n` and belongs
to a participating process, and (4) cyclic `pos` equals `wfWriteCount % b` (or `(pos + 1) % b` at
`poisedScan`). -/
theorem wfAtom_invariants {n b : Nat} (hb : 2 <= b) (trace : List (Fin n)) :
    let hb0 : 0 < b := by omega
    forall t : Nat, t <= trace.length ->
      let C := wfAtomCfgAt hb0 trace t
      (forall p : Fin n, (wfAtomSetOf p (C.proc p)).mem p.val) /\
      (forall r : Fin b, (C.reg r).card < b) /\
      (forall p S pos, C.proc p = WFAtomState.poisedWrite S pos ->
        S.card < b /\ pos.val = wfWriteCount hb0 trace p t % b) /\
      (forall p S pos, C.proc p = WFAtomState.poisedScan S pos ->
        S.card < b /\ (pos.val + 1) % b = wfWriteCount hb0 trace p t % b) /\
      (forall r x, (C.reg r).mem x ->
        Exists fun q : Fin n => q.val = x /\ Membership.mem (trace.take t) q) /\
      (forall p x, Not (C.proc p = WFAtomState.idle) -> (wfAtomSetOf p (C.proc p)).mem x ->
        Exists fun q : Fin n => q.val = x /\ Membership.mem (trace.take t) q) := by
  intro hb0 t ht
  induction t with
  | zero =>
    refine And.intro (fun p => (NatSet.mem_singleton p.val p.val).mpr rfl)
      (And.intro (fun _ => by
        dsimp only [wfAtomCfgAt, List.take, wfAtomExec, wfAtomInitCfg, NatSet.empty, NatSet.card]
        omega)
        (And.intro (fun _ _ _ h => by cases h)
          (And.intro (fun _ _ _ h => by cases h)
            (And.intro (fun _ _ hx => False.elim (NatSet.not_mem_empty _ hx))
              (fun _ _ hni _ => False.elim (hni rfl))))))
  | succ k ih =>
    have hk : k < trace.length := by omega
    have ihk := ih (by omega)
    let Ck := wfAtomCfgAt hb0 trace k
    let pk := trace[k]'hk
    have hsucc : wfAtomCfgAt hb0 trace (k + 1) = wfAtomStep hb0 Ck pk :=
      wfAtomCfgAt_succ hb0 trace hk
    have htake_sub : forall q : Fin n, Membership.mem (trace.take k) q ->
        Membership.mem (trace.take (k + 1)) q := fun q hq => by
      rw [List.take_succ_eq_append_getElem hk]
      exact List.mem_append.mpr (Or.inl hq)
    have hpk_mem : Membership.mem (trace.take (k + 1)) pk := by
      rw [List.take_succ_eq_append_getElem hk]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hwc_other : forall q : Fin n, Not (q = pk) ->
        wfWriteCount hb0 trace q (k + 1) = wfWriteCount hb0 trace q k := fun q hqp => by
      simp only [wfWriteCount, isWFWriteBy, hk, dite_true]
      have hne : Not (trace[k]'hk = q) := fun h => hqp h.symm
      simp only [hne, ite_false, Bool.false_eq_true, Nat.add_zero]
    have hself : forall p : Fin n, (wfAtomSetOf p ((wfAtomCfgAt hb0 trace (k + 1)).proc p)).mem p.val := by
      intro p; rw [hsucc]
      exact wfAtomStep_set_mono hb0 Ck pk p p.val (ihk.1 p)
    have hreg_b : forall r : Fin b, ((wfAtomCfgAt hb0 trace (k + 1)).reg r).card < b := by
      intro r; rw [hsucc]; unfold wfAtomStep
      cases hst : Ck.proc pk with
      | idle => exact ihk.2.1 r
      | poisedScan _ _ => exact ihk.2.1 r
      | done _ _ => exact ihk.2.1 r
      | poisedWrite S pos =>
        dsimp only
        by_cases hrp : r = pos
        . subst hrp; rw [updateFn_same]; exact (ihk.2.2.1 pk S r hst).1
        . rw [updateFn_other _ _ hrp]; exact ihk.2.1 r
    have hreg_part : forall r x, ((wfAtomCfgAt hb0 trace (k + 1)).reg r).mem x ->
        Exists fun q : Fin n => q.val = x /\ Membership.mem (trace.take (k + 1)) q := by
      intro r x hx; rw [hsucc] at hx; unfold wfAtomStep at hx
      cases hst : Ck.proc pk with
      | idle =>
        rw [hst] at hx
        cases ihk.2.2.2.2.1 r x hx with | intro q hq =>
          exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
      | poisedScan _ _ =>
        rw [hst] at hx
        cases ihk.2.2.2.2.1 r x hx with | intro q hq =>
          exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
      | done _ _ =>
        rw [hst] at hx
        cases ihk.2.2.2.2.1 r x hx with | intro q hq =>
          exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
      | poisedWrite S pos =>
        rw [hst] at hx; dsimp only at hx
        by_cases hrp : r = pos
        . subst hrp; rw [updateFn_same] at hx
          have hni : Not (Ck.proc pk = WFAtomState.idle) := by rw [hst]; intro h; cases h
          have hx' : (wfAtomSetOf pk (Ck.proc pk)).mem x := by rw [hst]; exact hx
          cases ihk.2.2.2.2.2 pk x hni hx' with | intro q hq =>
            exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
        . rw [updateFn_other _ _ hrp] at hx
          cases ihk.2.2.2.2.1 r x hx with | intro q hq =>
            exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
    refine And.intro hself (And.intro hreg_b (And.intro ?_ (And.intro ?_ (And.intro hreg_part ?_))))
    . intro p S pos hpst
      rw [hsucc] at hpst
      by_cases hqp : p = pk
      . subst hqp
        have hwc_same : wfWriteCount hb0 trace pk (k + 1) = wfWriteCount hb0 trace pk k := by
          have hpp : trace[k]'hk = pk := rfl
          unfold wfAtomStep at hpst
          cases hst : Ck.proc pk with
          | idle =>
            have hst' : (wfAtomCfgAt hb0 trace k).proc pk = WFAtomState.idle := hst
            simp only [wfWriteCount, isWFWriteBy, hk, dite_true, hpp, ite_true, hst',
              Bool.false_eq_true, ite_false, Nat.add_zero]
          | poisedWrite _ _ => rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst; cases hpst
          | poisedScan _ _ =>
            have hst' : (wfAtomCfgAt hb0 trace k).proc pk = WFAtomState.poisedScan _ _ := hst
            simp only [wfWriteCount, isWFWriteBy, hk, dite_true, hpp, ite_true, hst',
              Bool.false_eq_true, ite_false, Nat.add_zero]
          | done _ _ => rw [hst] at hpst; dsimp only at hpst; rw [hst] at hpst; cases hpst
        unfold wfAtomStep at hpst
        cases hst : Ck.proc pk with
        | idle =>
          rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst
          injection hpst with hS hpos; subst hS; subst hpos
          have hwc0 : wfWriteCount hb0 trace pk k = 0 := by
            by_cases hz : wfWriteCount hb0 trace pk k = 0
            . exact hz
            . exfalso
              cases exists_write_of_wfWriteCount_lt hb0 trace pk (t1 := 0) (t2 := k)
                  (by simp only [wfWriteCount]; omega) with
              | intro tw htw =>
                cases htw.2.2 with | intro rw0 hrw0 => cases hrw0 with | intro V0 hw0 =>
                  cases hw0 with | mk htw_lt htw_p htw_st =>
                    have hnot_idle : forall m, tw < m -> m <= k ->
                        Not ((wfAtomCfgAt hb0 trace m).proc pk = WFAtomState.idle) := by
                      intro m hm1 hm2
                      induction m with
                      | zero => omega
                      | succ j ihj =>
                        by_cases hj : j = tw
                        . subst hj
                          rw [wfAtomCfgAt_succ hb0 trace htw_lt]
                          unfold wfAtomStep; rw [htw_p, htw_st]; dsimp only; rw [updateFn_same]
                          intro hc; cases hc
                        . have hni := ihj (by omega) (by omega)
                          rw [wfAtomCfgAt_succ hb0 trace (by omega : j < trace.length)]
                          by_cases hjp : pk = trace[j]'(by omega)
                          . unfold wfAtomStep; rw [<- hjp]
                            cases hcj : (wfAtomCfgAt hb0 trace j).proc pk with
                            | idle => exact False.elim (hni hcj)
                            | poisedWrite _ _ => dsimp only; rw [updateFn_same]; intro hc; cases hc
                            | poisedScan _ _ =>
                              dsimp only; rw [updateFn_same]; unfold applyWFScan; dsimp only
                              split <;> (intro hc; cases hc)
                            | done _ _ => dsimp only; rw [hcj]; intro hc; cases hc
                          . rw [wfAtomStep_proc_other hb0 _ hjp]; exact hni
                    exact hnot_idle k (by omega) (Nat.le_refl k) hst
          rw [hwc_same, hwc0]
          exact And.intro (by dsimp only [NatSet.singleton, NatSet.card, List.length]; omega) (by simp)
        | poisedWrite _ _ => rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst; cases hpst
        | poisedScan S0 pos0 =>
          rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst
          unfold applyWFScan at hpst; dsimp only at hpst
          by_cases hcond : (b <= ((unionRegs Ck.reg).union S0).card ||
              (List.finRange b).all (fun j => decide (Ck.reg j = (unionRegs Ck.reg).union S0))) = true
          . rw [hcond] at hpst; cases hpst
          . have hcf : (b <= ((unionRegs Ck.reg).union S0).card ||
                (List.finRange b).all (fun j => decide (Ck.reg j = (unionRegs Ck.reg).union S0))) = false := by
              cases hc' : (b <= ((unionRegs Ck.reg).union S0).card ||
                (List.finRange b).all (fun j => decide (Ck.reg j = (unionRegs Ck.reg).union S0)))
              . rfl
              . exact False.elim (hcond hc')
            rw [hcf] at hpst; simp only [Bool.false_eq_true, ite_false] at hpst
            injection hpst with hS hpos; subst hS; subst hpos
            have hlt : ((unionRegs Ck.reg).union S0).card < b := by
              have h1 : decide (b <= ((unionRegs Ck.reg).union S0).card) = false := by
                cases h2 : decide (b <= ((unionRegs Ck.reg).union S0).card)
                . rfl
                . rw [h2, Bool.true_or] at hcf; cases hcf
              have hnot := of_decide_eq_false h1; omega
            rw [hwc_same]
            exact And.intro hlt (ihk.2.2.2.1 pk S0 pos0 hst).2
        | done _ _ => rw [hst] at hpst; dsimp only at hpst; rw [hst] at hpst; cases hpst
      . rw [wfAtomStep_proc_other hb0 Ck hqp] at hpst
        rw [hwc_other p hqp]
        exact ihk.2.2.1 p S pos hpst
    . intro p S pos hpst
      rw [hsucc] at hpst
      by_cases hqp : p = pk
      . subst hqp
        unfold wfAtomStep at hpst
        cases hst : Ck.proc pk with
        | idle => rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst; cases hpst
        | poisedScan _ _ =>
          rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst
          unfold applyWFScan at hpst; dsimp only at hpst; split at hpst <;> cases hpst
        | done _ _ => rw [hst] at hpst; dsimp only at hpst; rw [hst] at hpst; cases hpst
        | poisedWrite S0 pos0 =>
          rw [hst] at hpst; dsimp only at hpst; rw [updateFn_same] at hpst
          injection hpst with hS hpos; subst hS; subst hpos
          have hw : IsWFAtomWrite hb0 trace k pk pos0 S0 := IsWFAtomWrite.mk hk rfl hst
          have hwc1 := wfWriteCount_of_write hb0 trace hw
          have ihpw := ihk.2.2.1 pk S0 pos0 hst
          refine And.intro ihpw.1 ?_
          rw [hwc1, ihpw.2, Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
      . rw [wfAtomStep_proc_other hb0 Ck hqp] at hpst
        rw [hwc_other p hqp]
        exact ihk.2.2.2.1 p S pos hpst
    . intro p x hni hx
      rw [hsucc] at hni hx
      by_cases hqp : p = pk
      . subst hqp
        unfold wfAtomStep at hni hx
        cases hst : Ck.proc pk with
        | idle =>
          rw [hst] at hx; dsimp only at hx; rw [updateFn_same] at hx
          have hxp : x = pk.val := (NatSet.mem_singleton pk.val x).mp hx
          exact Exists.intro pk (And.intro hxp.symm hpk_mem)
        | poisedWrite S pos =>
          rw [hst] at hx; dsimp only at hx; rw [updateFn_same] at hx
          have hni0 : Not (Ck.proc pk = WFAtomState.idle) := by rw [hst]; intro h; cases h
          have hx0 : (wfAtomSetOf pk (Ck.proc pk)).mem x := by rw [hst]; exact hx
          cases ihk.2.2.2.2.2 pk x hni0 hx0 with | intro q hq =>
            exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
        | poisedScan S pos =>
          rw [hst] at hx; dsimp only at hx; rw [updateFn_same] at hx
          have hx_u : ((unionRegs Ck.reg).union S).mem x := by
            unfold applyWFScan at hx; dsimp only at hx; split at hx <;> exact hx
          cases (NatSet.mem_union x _ _).mp hx_u with
          | inl hreg =>
            cases (mem_unionRegs Ck.reg x).mp hreg with | intro r hr =>
              cases ihk.2.2.2.2.1 r x hr with | intro q hq =>
                exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
          | inr hs =>
            have hni0 : Not (Ck.proc pk = WFAtomState.idle) := by rw [hst]; intro h; cases h
            have hx0 : (wfAtomSetOf pk (Ck.proc pk)).mem x := by rw [hst]; exact hs
            cases ihk.2.2.2.2.2 pk x hni0 hx0 with | intro q hq =>
              exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
        | done S ret =>
          rw [hst] at hx; dsimp only at hx; rw [hst] at hx
          have hni0 : Not (Ck.proc pk = WFAtomState.idle) := by rw [hst]; intro h; cases h
          have hx0 : (wfAtomSetOf pk (Ck.proc pk)).mem x := by rw [hst]; exact hx
          cases ihk.2.2.2.2.2 pk x hni0 hx0 with | intro q hq =>
            exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))
      . rw [wfAtomStep_proc_other hb0 Ck hqp] at hni hx
        cases ihk.2.2.2.2.2 p x hni hx with | intro q hq =>
          exact Exists.intro q (And.intro hq.1 (htake_sub q hq.2))

/-- Observation 5.1 (`obs:simple`): every write of `V` by `p` satisfies `p.val in V`. -/
theorem obs_5_1_write_self_mem {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {t : Nat} {p : Fin n} {r : Fin b} {V : NatSet}
    (hw : IsWFAtomWrite (by omega : 0 < b) trace t p r V) : V.mem p.val := by
  cases hw with | mk ht _ hst =>
    have hinv := (wfAtom_invariants hb trace t (Nat.le_of_lt ht)).1 p
    rw [hst] at hinv; exact hinv

/-- Between any two distinct writes by `p` at `t1 < t2`, `p` performs a scan at some `ts` with
`t1 < ts < t2`. -/
theorem wfAtom_scan_between_writes {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t1 t2 : Nat} {p : Fin n} {r1 r2 : Fin b} {V1 V2 : NatSet}
    (hlt : t1 < t2)
    (hw1 : IsWFAtomWrite hb trace t1 p r1 V1)
    (hw2 : IsWFAtomWrite hb trace t2 p r2 V2) :
    Exists fun ts => t1 < ts /\ ts < t2 /\ Exists fun S => Exists fun pos =>
      IsWFAtomScan hb trace ts p S pos := by
  cases hw1 with | mk ht1 hp1 hst1 =>
    cases hw2 with | mk ht2 hp2 hst2 =>
      have haux : forall m : Nat, t1 < m -> m <= t2 ->
          (Exists fun S => Exists fun pos => (wfAtomCfgAt hb trace m).proc p = WFAtomState.poisedScan S pos) \/
          (Exists fun ts => t1 < ts /\ ts < m /\ Exists fun S => Exists fun pos =>
            IsWFAtomScan hb trace ts p S pos) := by
        intro m
        induction m with
        | zero => intro h1; omega
        | succ k ih =>
          intro h1 h2
          by_cases hk1 : k = t1
          . subst hk1
            left
            rw [wfAtomCfgAt_succ hb trace ht1]; unfold wfAtomStep; rw [hp1, hst1]; dsimp only
            rw [updateFn_same]
            exact Exists.intro V1 (Exists.intro r1 rfl)
          . cases ih (by omega) (by omega) with
            | inr hex =>
              right
              cases hex with | intro ts hts =>
                exact Exists.intro ts (And.intro hts.1 (And.intro (by omega) hts.2.2))
            | inl hps =>
              cases hps with | intro S hS => cases hS with | intro pos hpos =>
                have hklt : k < trace.length := by omega
                by_cases hpk : trace[k]'hklt = p
                . right
                  exact Exists.intro k (And.intro (by omega) (And.intro (Nat.lt_succ_self k)
                    (Exists.intro S (Exists.intro pos (IsWFAtomScan.mk hklt hpk hpos)))))
                . left
                  rw [wfAtomCfgAt_succ hb trace hklt, wfAtomStep_proc_other hb _ (fun h => hpk h.symm)]
                  exact Exists.intro S (Exists.intro pos hpos)
      cases haux t2 hlt (Nat.le_refl t2) with
      | inl hps =>
        cases hps with | intro _ hS => cases hS with | intro _ hpos =>
          rw [hst2] at hpos; cases hpos
      | inr hex => exact hex

/-- After any scan by `p` at `ts`, `p`'s set at every later step `t > ts` contains `unionRegs` of
the register view at `ts`. -/
theorem wfAtom_scan_absorbs_regs {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {ts t : Nat} {p : Fin n} {S : NatSet} {pos : Fin b}
    (hsc : IsWFAtomScan hb trace ts p S pos) (hlt : ts < t) (ht : t <= trace.length) :
    (unionRegs (wfAtomCfgAt hb trace ts).reg).subset
      (wfAtomSetOf p ((wfAtomCfgAt hb trace t).proc p)) := by
  cases hsc with | mk hts hp hst =>
    have h1 : (unionRegs (wfAtomCfgAt hb trace ts).reg).subset
        (wfAtomSetOf p ((wfAtomCfgAt hb trace (ts + 1)).proc p)) := by
      rw [wfAtomCfgAt_succ hb trace hts]; unfold wfAtomStep; rw [hp, hst]; dsimp only
      rw [updateFn_same]; unfold applyWFScan; dsimp only
      split <;> exact natSet_subset_union_left _ _
    exact natSet_subset_trans h1 (wfAtom_set_mono hb trace p (by omega) ht)

/-- Unified bad-register writer injection (proves both Lemma 5.1 and Lemma 5.5):
given a nodup subset `R'` of registers all non-`bad` at `a`, if `bad` is downward-closed and
impossible for sets of size `>= R'.length` (with `< b`), then at every step `e >= a` there is a
function `f : Fin b -> Fin n` injective on `{ r in R' | bad (C_e.reg r) }` such that for each such
`r`, `(f r).val in C_e.reg r` and `f r` wrote in `[a, e)`. -/
theorem wfAtom_badRegs_inj {n b : Nat} (hn : 0 < n) (hb : 2 <= b) (trace : List (Fin n))
    (a : Nat) (ha : a <= trace.length) (R' : List (Fin b)) (hnd : R'.Nodup)
    (bad : NatSet -> Prop)
    (hinit : forall r, Membership.mem R' r -> Not (bad ((wfAtomCfgAt (by omega : 0 < b) trace a).reg r)))
    (hdown : forall s t, s.subset t -> Not (bad s) -> Not (bad t))
    (hsize : forall V, V.card < b -> R'.length <= V.card -> Not (bad V)) :
    let hb0 : 0 < b := by omega
    forall e : Nat, a <= e -> e <= trace.length ->
      Exists fun f : Fin b -> Fin n =>
        (forall r, Membership.mem R' r -> bad ((wfAtomCfgAt hb0 trace e).reg r) ->
          ((wfAtomCfgAt hb0 trace e).reg r).mem (f r).val /\
          Exists fun tw => a <= tw /\ tw < e /\ Exists fun r0 => Exists fun V0 =>
            IsWFAtomWrite hb0 trace tw (f r) r0 V0) /\
        (forall r1 r2, Membership.mem R' r1 -> Membership.mem R' r2 ->
          bad ((wfAtomCfgAt hb0 trace e).reg r1) -> bad ((wfAtomCfgAt hb0 trace e).reg r2) ->
          f r1 = f r2 -> r1 = r2) := by
  intro hb0
  have hstrong : forall d : Nat, forall e : Nat, a <= e -> e <= a + d -> e <= trace.length ->
      Exists fun f : Fin b -> Fin n =>
        (forall r, Membership.mem R' r -> bad ((wfAtomCfgAt hb0 trace e).reg r) ->
          ((wfAtomCfgAt hb0 trace e).reg r).mem (f r).val /\
          Exists fun tw => a <= tw /\ tw < e /\ Exists fun r0 => Exists fun V0 =>
            IsWFAtomWrite hb0 trace tw (f r) r0 V0) /\
        (forall r1 r2, Membership.mem R' r1 -> Membership.mem R' r2 ->
          bad ((wfAtomCfgAt hb0 trace e).reg r1) -> bad ((wfAtomCfgAt hb0 trace e).reg r2) ->
          f r1 = f r2 -> r1 = r2) := by
    intro d
    induction d with
    | zero =>
      intro e hae hea _
      have he : e = a := by omega
      subst he
      exact Exists.intro (fun _ => Fin.mk 0 hn)
        (And.intro (fun r hr hbad => False.elim (hinit r hr hbad))
          (fun r1 _ hr1 _ hbad1 _ _ => False.elim (hinit r1 hr1 hbad1)))
    | succ d' ih =>
      intro e hae hea het
      by_cases hle : e <= a + d'
      . exact ih e hae hle het
      . have heq : e = a + d' + 1 := by omega
        subst heq
        let k := a + d'
        have hk : k < trace.length := by omega
        cases ih k (by omega) (Nat.le_refl k) (by omega) with | intro f hf =>
          let pk := trace[k]'hk
          have hsucc : wfAtomCfgAt hb0 trace (k + 1) = wfAtomStep hb0 (wfAtomCfgAt hb0 trace k) pk :=
            wfAtomCfgAt_succ hb0 trace hk
          cases hst : (wfAtomCfgAt hb0 trace k).proc pk with
          | idle =>
            have hreg : (wfAtomCfgAt hb0 trace (k + 1)).reg = (wfAtomCfgAt hb0 trace k).reg := by
              rw [hsucc]; unfold wfAtomStep; rw [hst]
            refine Exists.intro f (And.intro (fun r hr hbad => ?_) (fun r1 r2 hr1 hr2 h1 h2 he => ?_))
            . rw [hreg] at hbad |-
              have hfr := hf.1 r hr hbad
              cases hfr.2 with | intro tw htw =>
                exact And.intro hfr.1 (Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2)))
            . rw [hreg] at h1 h2; exact hf.2 r1 r2 hr1 hr2 h1 h2 he
          | poisedScan _ _ =>
            have hreg : (wfAtomCfgAt hb0 trace (k + 1)).reg = (wfAtomCfgAt hb0 trace k).reg := by
              rw [hsucc]; unfold wfAtomStep; rw [hst]
            refine Exists.intro f (And.intro (fun r hr hbad => ?_) (fun r1 r2 hr1 hr2 h1 h2 he => ?_))
            . rw [hreg] at hbad |-
              have hfr := hf.1 r hr hbad
              cases hfr.2 with | intro tw htw =>
                exact And.intro hfr.1 (Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2)))
            . rw [hreg] at h1 h2; exact hf.2 r1 r2 hr1 hr2 h1 h2 he
          | done _ _ =>
            have hreg : (wfAtomCfgAt hb0 trace (k + 1)).reg = (wfAtomCfgAt hb0 trace k).reg := by
              rw [hsucc]; unfold wfAtomStep; rw [hst]
            refine Exists.intro f (And.intro (fun r hr hbad => ?_) (fun r1 r2 hr1 hr2 h1 h2 he => ?_))
            . rw [hreg] at hbad |-
              have hfr := hf.1 r hr hbad
              cases hfr.2 with | intro tw htw =>
                exact And.intro hfr.1 (Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2)))
            . rw [hreg] at h1 h2; exact hf.2 r1 r2 hr1 hr2 h1 h2 he
          | poisedWrite V rhat =>
            have hreg : (wfAtomCfgAt hb0 trace (k + 1)).reg =
                updateFn (wfAtomCfgAt hb0 trace k).reg rhat V := by
              rw [hsucc]; unfold wfAtomStep; rw [hst]
            by_cases hbadV : bad V /\ Membership.mem R' rhat
            . have hpk_nowrite : forall tw, a <= tw -> tw < k ->
                  forall r0 V0, Not (IsWFAtomWrite hb0 trace tw pk r0 V0) := by
                intro tw htw1 htw2 r0 V0 hw0
                have hwk : IsWFAtomWrite hb0 trace k pk rhat V := IsWFAtomWrite.mk hk rfl hst
                cases wfAtom_scan_between_writes hb0 trace htw2 hw0 hwk with
                | intro ts hts =>
                  cases hts.2.2 with | intro S0 hS0 => cases hS0 with | intro pos0 hsc =>
                    have habs := wfAtom_scan_absorbs_regs hb0 trace hsc hts.2.1 (by omega)
                    rw [hst] at habs; dsimp only [wfAtomSetOf] at habs
                    by_cases hall_bad : forall r', Membership.mem R' r' ->
                        bad ((wfAtomCfgAt hb0 trace ts).reg r')
                    . cases ih ts (by omega) (by omega) (by omega) with | intro fts hfts =>
                        have hcard : R'.length <= V.card := by
                          exact nodup_card_le_of_inj (fun r' => (fts r').val) hnd
                            (fun r' hr' => habs _ ((mem_unionRegs _ _).mpr
                              (Exists.intro r' (hfts.1 r' hr' (hall_bad r' hr')).1)))
                            (fun r1 r2 hr1 hr2 heqv => hfts.2 r1 r2 hr1 hr2
                              (hall_bad r1 hr1) (hall_bad r2 hr2) (Fin.ext heqv))
                        have hVb := (wfAtom_invariants hb trace k (by omega)).2.2.1 pk V rhat hst
                        exact hsize V hVb.1 hcard hbadV.1
                    . have hex_good : Exists fun r' => Membership.mem R' r' /\
                          Not (bad ((wfAtomCfgAt hb0 trace ts).reg r')) := by
                        by_cases h : Exists fun r' => Membership.mem R' r' /\
                            Not (bad ((wfAtomCfgAt hb0 trace ts).reg r'))
                        . exact h
                        . exfalso; apply hall_bad; intro r' hr'
                          by_cases hbr : bad ((wfAtomCfgAt hb0 trace ts).reg r')
                          . exact hbr
                          . exact False.elim (h (Exists.intro r' (And.intro hr' hbr)))
                      cases hex_good with | intro r' hr' =>
                        have hsub : ((wfAtomCfgAt hb0 trace ts).reg r').subset V :=
                          natSet_subset_trans (subset_unionRegs _ r') habs
                        exact hdown _ V hsub hr'.2 hbadV.1
              let f' := updateFn f rhat pk
              refine Exists.intro f' (And.intro ?_ ?_)
              . intro r hr hbad
                rw [hreg] at hbad |-
                by_cases hrr : r = rhat
                . subst hrr; rw [updateFn_same]; dsimp only [f']; rw [updateFn_same]
                  have hwk : IsWFAtomWrite hb0 trace k pk r V := IsWFAtomWrite.mk hk rfl hst
                  exact And.intro (obs_5_1_write_self_mem hb trace hwk)
                    (Exists.intro k (And.intro (by omega) (And.intro (Nat.lt_succ_self k)
                      (Exists.intro r (Exists.intro V hwk)))))
                . rw [updateFn_other _ _ hrr] at hbad |-
                  dsimp only [f']; rw [updateFn_other _ _ hrr]
                  have hfr := hf.1 r hr hbad
                  cases hfr.2 with | intro tw htw =>
                    exact And.intro hfr.1 (Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2)))
              . intro r1 r2 hr1 hr2 h1 h2 he
                rw [hreg] at h1 h2
                by_cases h1r : r1 = rhat
                . by_cases h2r : r2 = rhat
                  . exact h1r.trans h2r.symm
                  . exfalso
                    subst h1r
                    dsimp only [f'] at he; rw [updateFn_same, updateFn_other _ _ h2r] at he
                    rw [updateFn_other _ _ h2r] at h2
                    cases (hf.1 r2 hr2 h2).2 with | intro tw htw =>
                      cases htw.2.2 with | intro r0 hr0 => cases hr0 with | intro V0 hw0 =>
                        rw [<- he] at hw0
                        exact hpk_nowrite tw htw.1 htw.2.1 r0 V0 hw0
                . by_cases h2r : r2 = rhat
                  . exfalso
                    subst h2r
                    dsimp only [f'] at he; rw [updateFn_other _ _ h1r, updateFn_same] at he
                    rw [updateFn_other _ _ h1r] at h1
                    cases (hf.1 r1 hr1 h1).2 with | intro tw htw =>
                      cases htw.2.2 with | intro r0 hr0 => cases hr0 with | intro V0 hw0 =>
                        rw [he] at hw0
                        exact hpk_nowrite tw htw.1 htw.2.1 r0 V0 hw0
                  . dsimp only [f'] at he
                    rw [updateFn_other _ _ h1r, updateFn_other _ _ h2r] at he
                    rw [updateFn_other _ _ h1r] at h1; rw [updateFn_other _ _ h2r] at h2
                    exact hf.2 r1 r2 hr1 hr2 h1 h2 he
            . refine Exists.intro f (And.intro ?_ ?_)
              . intro r hr hbad
                rw [hreg] at hbad |-
                by_cases hrr : r = rhat
                . subst hrr; rw [updateFn_same] at hbad; exact False.elim (hbadV (And.intro hbad hr))
                . rw [updateFn_other _ _ hrr] at hbad |-
                  have hfr := hf.1 r hr hbad
                  cases hfr.2 with | intro tw htw =>
                    exact And.intro hfr.1 (Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2)))
              . intro r1 r2 hr1 hr2 h1 h2 he
                rw [hreg] at h1 h2
                have h1n : Not (r1 = rhat) := fun e => by
                  subst e; rw [updateFn_same] at h1; exact hbadV (And.intro h1 hr1)
                have h2n : Not (r2 = rhat) := fun e => by
                  subst e; rw [updateFn_same] at h2; exact hbadV (And.intro h2 hr2)
                rw [updateFn_other _ _ h1n] at h1; rw [updateFn_other _ _ h2n] at h2
                exact hf.2 r1 r2 hr1 hr2 h1 h2 he
  intro e hae het
  exact hstrong (e - a) e hae (by omega) het

/-- Lemma 5.1 (`lem:regConfig`): after a consistent register configuration `C_a` with content
`S_hat`, at every later step `e >= a`, there is an injection `f` mapping every register `r` whose
set does not contain `S_hat` to a process `f r` in `C_e.reg r` that wrote in `[a, e)`. -/
theorem lemma_5_1_regConfig {n b : Nat} (hn : 0 < n) (hb : 2 <= b) (trace : List (Fin n))
    {a e : Nat} (hae : a <= e) (he : e <= trace.length) (Shat : NatSet)
    (hcons : forall r : Fin b, (wfAtomCfgAt (by omega : 0 < b) trace a).reg r = Shat) :
    let hb0 : 0 < b := by omega
    Exists fun f : Fin b -> Fin n =>
      (forall r : Fin b, Not (Shat.subset ((wfAtomCfgAt hb0 trace e).reg r)) ->
        ((wfAtomCfgAt hb0 trace e).reg r).mem (f r).val /\
        Exists fun tw => a <= tw /\ tw < e /\ Exists fun r0 => Exists fun V0 =>
          IsWFAtomWrite hb0 trace tw (f r) r0 V0) /\
      (forall r1 r2 : Fin b,
        Not (Shat.subset ((wfAtomCfgAt hb0 trace e).reg r1)) ->
        Not (Shat.subset ((wfAtomCfgAt hb0 trace e).reg r2)) ->
        f r1 = f r2 -> r1 = r2) := by
  have hgen := wfAtom_badRegs_inj hn hb trace a (by omega) (List.finRange b) (List.nodup_finRange b)
    (fun s => Not (Shat.subset s))
    (fun r _ h => h (by rw [hcons r]; exact natSet_subset_refl Shat))
    (fun s t hst hns => fun hnt => hns (fun hss => hnt (natSet_subset_trans hss hst)))
    (fun V hVb hlen => by simp only [List.length_finRange] at hlen; omega)
    e hae he
  cases hgen with | intro f hf =>
    exact Exists.intro f (And.intro (fun r hr => hf.1 r (List.mem_finRange r) hr)
      (fun r1 r2 h1 h2 eq => hf.2 r1 r2 (List.mem_finRange r1) (List.mem_finRange r2) h1 h2 eq))

/-- If `p` is in `done S ret` with `S.card < b`, then `p` completed a consistent scan with content
`S` at some earlier step `ts < t` and `ret = wfReturnName b p S`. -/
theorem wfAtom_done_low_witness {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) {p : Fin n} {S : NatSet} {ret : Nat}
    (hdone : (wfAtomCfgAt hb trace t).proc p = WFAtomState.done S ret) :
    ret = wfReturnName b p S /\
    (S.card < b -> Exists fun ts => ts < t /\
      forall r : Fin b, (wfAtomCfgAt hb trace ts).reg r = S) := by
  induction t with
  | zero => cases hdone
  | succ k ih =>
    have hk : k < trace.length := by omega
    rw [wfAtomCfgAt_succ hb trace hk] at hdone
    by_cases hqp : p = trace[k]'hk
    . subst hqp
      unfold wfAtomStep at hdone
      cases hst : (wfAtomCfgAt hb trace k).proc (trace[k]'hk) with
      | idle => rw [hst] at hdone; dsimp only at hdone; rw [updateFn_same] at hdone; cases hdone
      | poisedWrite _ _ => rw [hst] at hdone; dsimp only at hdone; rw [updateFn_same] at hdone; cases hdone
      | done S0 ret0 =>
        rw [hst] at hdone; rw [hst] at hdone
        injection hdone with hS hr; subst hS; subst hr
        have hrec := ih (by omega) hst
        refine And.intro hrec.1 (fun hlt => ?_)
        cases hrec.2 hlt with | intro ts hts =>
          exact Exists.intro ts (And.intro (by omega) hts.2)
      | poisedScan S0 pos0 =>
        rw [hst] at hdone; dsimp only at hdone; rw [updateFn_same] at hdone
        unfold applyWFScan at hdone; dsimp only at hdone
        by_cases hcond : (b <= ((unionRegs (wfAtomCfgAt hb trace k).reg).union S0).card ||
            (List.finRange b).all (fun j =>
              decide ((wfAtomCfgAt hb trace k).reg j = (unionRegs (wfAtomCfgAt hb trace k).reg).union S0))) = true
        . rw [hcond] at hdone; simp only [ite_true] at hdone
          injection hdone with hS hr; subst hS; subst hr
          refine And.intro rfl (fun hlt => ?_)
          have hnotb : decide (b <= ((unionRegs (wfAtomCfgAt hb trace k).reg).union S0).card) = false :=
            decide_eq_false (by omega)
          rw [hnotb, Bool.false_or] at hcond
          exact Exists.intro k (And.intro (Nat.lt_succ_self k) (fun r =>
            of_decide_eq_true (List.all_eq_true.mp hcond r (List.mem_finRange r))))
        . have hcf : (b <= ((unionRegs (wfAtomCfgAt hb trace k).reg).union S0).card ||
              (List.finRange b).all (fun j =>
                decide ((wfAtomCfgAt hb trace k).reg j =
                  (unionRegs (wfAtomCfgAt hb trace k).reg).union S0))) = false := by
            cases hc' : (b <= ((unionRegs (wfAtomCfgAt hb trace k).reg).union S0).card ||
              (List.finRange b).all (fun j =>
                decide ((wfAtomCfgAt hb trace k).reg j =
                  (unionRegs (wfAtomCfgAt hb trace k).reg).union S0)))
            . rfl
            . exact False.elim (hcond hc')
          rw [hcf] at hdone; simp only [Bool.false_eq_true, ite_false] at hdone; cases hdone
    . rw [wfAtomStep_proc_other hb _ hqp] at hdone
      have hrec := ih (by omega) hdone
      refine And.intro hrec.1 (fun hlt => ?_)
      cases hrec.2 hlt with | intro ts hts =>
        exact Exists.intro ts (And.intro (by omega) hts.2)

/-- Lemma 5.2 (`lem:LA`): if two processes `p` and `q` complete Algorithm 1 with final sets `Sp`
and `Sq` of equal cardinality `< b`, then `Sp = Sq`. -/
theorem lemma_5_2_same_size_eq {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) {p q : Fin n} {Sp Sq : NatSet} {rp rq : Nat}
    (hp : (wfAtomCfgAt (by omega : 0 < b) trace t).proc p = WFAtomState.done Sp rp)
    (hq : (wfAtomCfgAt (by omega : 0 < b) trace t).proc q = WFAtomState.done Sq rq)
    (heq : Sp.card = Sq.card) (hlt : Sp.card < b) : Sp = Sq := by
  have hb0 : 0 < b := by omega
  cases (wfAtom_done_low_witness hb0 trace ht hp).2 hlt with | intro tp htp =>
    cases (wfAtom_done_low_witness hb0 trace ht hq).2 (by omega) with | intro tq htq =>
      have hstep : forall a e Sa Sb, a <= e -> e <= trace.length ->
          Sa.card = Sb.card -> Sa.card < b ->
          (forall r : Fin b, (wfAtomCfgAt hb0 trace a).reg r = Sa) ->
          (forall r : Fin b, (wfAtomCfgAt hb0 trace e).reg r = Sb) ->
          Sa = Sb := by
        intro a e Sa Sb hae he hcard hsb hca hce
        by_cases hsub : Sa.subset Sb
        . exact NatSet.eq_of_subset_of_card_eq hsub hcard
        . exfalso
          have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
          cases lemma_5_1_regConfig hn0 hb trace hae he Sa hca with | intro f hf =>
            have hnb : forall r : Fin b, Not (Sa.subset ((wfAtomCfgAt hb0 trace e).reg r)) := by
              intro r; rw [hce r]; exact hsub
            have hle : b <= Sb.card := by
              have hlen := nodup_card_le_of_inj (ys := Sb.elems) (fun r : Fin b => (f r).val)
                (List.nodup_finRange b)
                (fun r _ => by rw [<- hce r]; exact (hf.1 r (hnb r)).1)
                (fun r1 r2 _ _ hfe => hf.2 r1 r2 (hnb r1) (hnb r2) (Fin.ext hfe))
              simp only [List.length_finRange] at hlen; exact hlen
            omega
      by_cases hord : tp <= tq
      . exact hstep tp tq Sp Sq hord (by omega) heq hlt htp.2 htq.2
      . exact (hstep tq tp Sq Sp (by omega) (by omega) heq.symm (by omega) htq.2 htp.2).symm

/-- Lemma 5.3 (`lem:wfub:name-distinctness`): distinct processes returning from Algorithm 1 receive
distinct names. -/
theorem lemma_5_3_atom_distinct {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) {p q : Fin n} {Sp Sq : NatSet} {rp rq : Nat}
    (hne : Not (p = q))
    (hp : (wfAtomCfgAt (by omega : 0 < b) trace t).proc p = WFAtomState.done Sp rp)
    (hq : (wfAtomCfgAt (by omega : 0 < b) trace t).proc q = WFAtomState.done Sq rq) :
    Not (rp = rq) := by
  have hb0 : 0 < b := by omega
  have hrp := (wfAtom_done_low_witness hb0 trace ht hp).1
  have hrq := (wfAtom_done_low_witness hb0 trace ht hq).1
  have hpm : Sp.mem p.val := by
    have h := (wfAtom_invariants hb trace t ht).1 p; rw [hp] at h; exact h
  have hqm : Sq.mem q.val := by
    have h := (wfAtom_invariants hb trace t ht).1 q; rw [hq] at h; exact h
  have hpb := NatSet.rank_bounds hpm
  have hqb := NatSet.rank_bounds hqm
  rw [hrp, hrq]; unfold wfReturnName
  by_cases hplo : Sp.card <= b - 1
  . by_cases hqlo : Sq.card <= b - 1
    . simp only [hplo, hqlo, ite_true]
      by_cases hlt : Sp.card < Sq.card
      . have hsep := tri_strict_sep (by omega : 1 <= Sp.card) hlt
        omega
      . by_cases hgt : Sq.card < Sp.card
        . have hsep := tri_strict_sep (by omega : 1 <= Sq.card) hgt
          omega
        . have hceq : Sp.card = Sq.card := by omega
          have hseq := lemma_5_2_same_size_eq hb trace ht hp hq hceq (by omega)
          subst hseq
          have hri := NatSet.rank_injective hpm hqm (fun h => hne (Fin.ext h))
          omega
    . simp only [hplo, hqlo, ite_true, ite_false]
      have hsep := tri_strict_sep (by omega : 1 <= Sp.card) (by omega : Sp.card < b)
      omega
  . by_cases hqlo : Sq.card <= b - 1
    . simp only [hplo, hqlo, ite_true, ite_false]
      have hsep := tri_strict_sep (by omega : 1 <= Sq.card) (by omega : Sq.card < b)
      omega
    . simp only [hplo, hqlo, ite_false]
      intro heq; exact hne (Fin.ext (by omega))

/-- Lemma 5.4 (`lem:wfub:namespace-range`): any name returned by `p` in Algorithm 1 lies in
`{1, ..., k * (k + 1) / 2}` when `k < b` and `{1, ..., n + b * (b - 1) / 2}` always, where `k` is
the cardinality of any nodup list `P` containing all processes appearing in `trace.take t`. -/
theorem lemma_5_4_atom_namespace {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {t : Nat} (ht : t <= trace.length) {p : Fin n} {S : NatSet} {ret : Nat}
    (hp : (wfAtomCfgAt (by omega : 0 < b) trace t).proc p = WFAtomState.done S ret)
    (P : List (Fin n))
    (hP : forall q : Fin n, Membership.mem (trace.take t) q -> Membership.mem P q) :
    1 <= ret /\
    (P.length < b -> ret <= P.length * (P.length + 1) / 2) /\
    ret <= n + b * (b - 1) / 2 := by
  have hb0 : 0 < b := by omega
  have hinv := wfAtom_invariants hb trace t ht
  have hpm : S.mem p.val := by have h := hinv.1 p; rw [hp] at h; exact h
  have hret := (wfAtom_done_low_witness hb0 trace ht hp).1
  have hS_le_P : S.card <= P.length := by
    have hni : Not ((wfAtomCfgAt hb0 trace t).proc p = WFAtomState.idle) := by
      rw [hp]; intro h; cases h
    have hmap : S.elems.length <= (P.map Fin.val).length := by
      apply nodup_subset_length_le S.nodup
      intro x hx
      have hx' : (wfAtomSetOf p ((wfAtomCfgAt hb0 trace t).proc p)).mem x := by rw [hp]; exact hx
      cases hinv.2.2.2.2.2 p x hni hx' with | intro q hq =>
        exact List.mem_map.mpr (Exists.intro q (And.intro (hP q hq.2) hq.1))
    simp only [List.length_map] at hmap; exact hmap
  rw [hret]
  have hbnds := wfReturnName_bounds b p S hpm
  exact And.intro (wfReturnName_pos b p S hpm)
    (And.intro (fun hlt => hbnds.1 P.length hS_le_P (by omega)) hbnds.2)

/-- A register configuration at step `a` is `k`-complete if some nodup list `R'` of `k` registers
each holds a set of cardinality `>= k`. -/
def IsKComplete {n b : Nat} (hb : 0 < b) (trace : List (Fin n)) (a k : Nat) : Prop :=
  Exists fun R' : List (Fin b) =>
    R'.Nodup /\ R'.length = k /\
    forall r : Fin b, Membership.mem R' r -> k <= ((wfAtomCfgAt hb trace a).reg r).card

/-- Lemma 5.5 (`lem:kcomplete`): after a `k`-complete configuration `C_a` with `k`-full set `R'`
(`k < b`), at every later step `e >= a`, there is an injection `g` mapping each register `r in R'`
holding `< k` elements to a process `g r` in `C_e.reg r` that wrote in `[a, e)`. -/
theorem lemma_5_5_kcomplete {n b : Nat} (hn : 0 < n) (hb : 2 <= b) (trace : List (Fin n))
    {a e k : Nat} (hae : a <= e) (he : e <= trace.length)
    (R' : List (Fin b)) (hnd : R'.Nodup) (hlen : R'.length = k)
    (hfull : forall r, Membership.mem R' r -> k <= ((wfAtomCfgAt (by omega : 0 < b) trace a).reg r).card) :
    let hb0 : 0 < b := by omega
    Exists fun g : Fin b -> Fin n =>
      (forall r, Membership.mem R' r -> ((wfAtomCfgAt hb0 trace e).reg r).card < k ->
        ((wfAtomCfgAt hb0 trace e).reg r).mem (g r).val /\
        Exists fun tw => a <= tw /\ tw < e /\ Exists fun r0 => Exists fun V0 =>
          IsWFAtomWrite hb0 trace tw (g r) r0 V0) /\
      (forall r1 r2, Membership.mem R' r1 -> Membership.mem R' r2 ->
        ((wfAtomCfgAt hb0 trace e).reg r1).card < k ->
        ((wfAtomCfgAt hb0 trace e).reg r2).card < k ->
        g r1 = g r2 -> r1 = r2) :=
  wfAtom_badRegs_inj hn hb trace a (by omega) R' hnd (fun s => s.card < k)
    (fun r hr hlt => by have := hfull r hr; omega)
    (fun s t hst hns hlt => by have := NatSet.card_le_of_subset hst; omega)
    (fun V _ hcard hlt => by omega)
    e hae he

/-- Lemma 5.6 (`lem:secondWrite`): after a `k`-complete configuration `C_a`, any process `p`'s
second write after `a` writes a set of cardinality `>= k`. -/
theorem lemma_5_6_second_write {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {a t1 t2 k : Nat} {p : Fin n} {r1 r2 : Fin b} {V1 V2 : NatSet}
    (ha : a <= t1) (hlt : t1 < t2)
    (hcomp : IsKComplete (by omega : 0 < b) trace a k)
    (hw1 : IsWFAtomWrite (by omega : 0 < b) trace t1 p r1 V1)
    (hw2 : IsWFAtomWrite (by omega : 0 < b) trace t2 p r2 V2) :
    k <= V2.card := by
  have hb0 : 0 < b := by omega
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  cases hw2 with | mk ht2 hp2 hst2 =>
    have hw2' : IsWFAtomWrite hb0 trace t2 p r2 V2 := IsWFAtomWrite.mk ht2 hp2 hst2
    cases hcomp with | intro R' hR =>
      cases wfAtom_scan_between_writes hb0 trace hlt hw1 hw2' with | intro ts hts =>
        cases hts.2.2 with | intro S0 hS0 => cases hS0 with | intro pos0 hsc =>
          have habs := wfAtom_scan_absorbs_regs hb0 trace hsc hts.2.1 (Nat.le_of_lt ht2)
          rw [hst2] at habs; dsimp only [wfAtomSetOf] at habs
          by_cases hall : forall r, Membership.mem R' r ->
              ((wfAtomCfgAt hb0 trace ts).reg r).card < k
          . cases lemma_5_5_kcomplete hn0 hb trace (by omega : a <= ts) (by omega : ts <= trace.length)
                R' hR.1 hR.2.1 hR.2.2 with | intro g hg =>
              have hlen := nodup_card_le_of_inj (fun r => (g r).val) hR.1
                (fun r hr => habs _ ((mem_unionRegs _ _).mpr
                  (Exists.intro r (hg.1 r hr (hall r hr)).1)))
                (fun r1 r2 hr1 hr2 heqv => hg.2 r1 r2 hr1 hr2 (hall r1 hr1) (hall r2 hr2) (Fin.ext heqv))
              rw [hR.2.1] at hlen; exact hlen
          . have hex : Exists fun r => Membership.mem R' r /\
                k <= ((wfAtomCfgAt hb0 trace ts).reg r).card := by
              by_cases h : Exists fun r => Membership.mem R' r /\
                  k <= ((wfAtomCfgAt hb0 trace ts).reg r).card
              . exact h
              . exfalso; apply hall; intro r hr
                by_cases hlt' : ((wfAtomCfgAt hb0 trace ts).reg r).card < k
                . exact hlt'
                . exact False.elim (h (Exists.intro r (And.intro hr (by omega))))
            cases hex with | intro r hr =>
              have hsub : ((wfAtomCfgAt hb0 trace ts).reg r).subset V2 :=
                natSet_subset_trans (subset_unionRegs _ r) habs
              exact Nat.le_trans hr.2 (NatSet.card_le_of_subset hsub)

/-- Cyclic write coverage: if `p` performs at least `b` writes during `[t1, t2)`, then for every
register `r : Fin b`, `p` writes to `r` at some step `tw in [t1, t2)`. -/
theorem wfAtom_b_writes_cover_all_regs {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    (p : Fin n) {t1 t2 : Nat}
    (hcnt : wfWriteCount (by omega : 0 < b) trace p t1 + b <= wfWriteCount (by omega : 0 < b) trace p t2)
    (r : Fin b) :
    Exists fun tw => t1 <= tw /\ tw < t2 /\ Exists fun V =>
      IsWFAtomWrite (by omega : 0 < b) trace tw p r V := by
  have hb0 : 0 < b := by omega
  let c0 := wfWriteCount hb0 trace p t1
  let d := (r.val + b - c0 % b) % b
  have hd_lt : d < b := Nat.mod_lt _ hb0
  have hmod : (c0 + d) % b = r.val := by
    have hcm : c0 % b < b := Nat.mod_lt _ hb0
    have h1 : (c0 + d) % b = (c0 % b + (r.val + b - c0 % b)) % b := by
      dsimp only [d]
      simp only [Nat.add_mod, Nat.mod_mod]
    have h2 : c0 % b + (r.val + b - c0 % b) = r.val + b := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  cases exists_write_at_count hb0 trace p (t1 := t1) (t2 := t2) (c := c0 + d)
      (by omega) (by omega) with | intro tw htw =>
    cases htw.2.2.2 with | intro r0 hr0 => cases hr0 with | intro V hw =>
      cases hw with | mk htw_lt htw_p htw_st =>
        have hpos := ((wfAtom_invariants hb trace tw (by omega)).2.2.1 p V r0 htw_st).2
        rw [htw.2.2.1, hmod] at hpos
        have hr_eq : r0 = r := Fin.ext hpos
        subst hr_eq
        exact Exists.intro tw (And.intro htw.1 (And.intro htw.2.1
          (Exists.intro V (IsWFAtomWrite.mk htw_lt htw_p htw_st))))

/-- Most recent write to register `r` before step `t2` after a known write at `tw < t2`: if `r` was
written at `tw < t2`, then `C_{t2}.reg r` equals the value written at some last write step
`tlast` with `tw <= tlast < t2`. -/
theorem wfAtom_last_write_since {n b : Nat} (hb : 0 < b) (trace : List (Fin n))
    {tw t2 : Nat} {pw : Fin n} {r : Fin b} {Vw : NatSet}
    (hlt : tw < t2) (ht2 : t2 <= trace.length)
    (hw : IsWFAtomWrite hb trace tw pw r Vw) :
    Exists fun tlast => tw <= tlast /\ tlast < t2 /\ Exists fun q =>
      IsWFAtomWrite hb trace tlast q r ((wfAtomCfgAt hb trace t2).reg r) := by
  induction t2 with
  | zero => omega
  | succ k ih =>
    have hk : k < trace.length := by omega
    rw [wfAtomCfgAt_succ hb trace hk]
    by_cases heq : k = tw
    . subst heq
      cases hw with | mk htw hp hst =>
        have hreg : (wfAtomStep hb (wfAtomCfgAt hb trace k) (trace[k]'hk)).reg r = Vw := by
          unfold wfAtomStep; rw [hp, hst]; exact updateFn_same _ _ _
        rw [hreg]
        exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (Nat.lt_succ_self k)
          (Exists.intro pw (IsWFAtomWrite.mk htw hp hst))))
    . unfold wfAtomStep
      cases hst : (wfAtomCfgAt hb trace k).proc (trace[k]'hk) with
      | poisedWrite V rhat =>
        by_cases hrr : r = rhat
        . subst hrr; dsimp only; rw [updateFn_same]
          exact Exists.intro k (And.intro (by omega) (And.intro (Nat.lt_succ_self k)
            (Exists.intro (trace[k]'hk) (IsWFAtomWrite.mk hk rfl hst))))
        . dsimp only; rw [updateFn_other _ _ hrr]
          cases ih (by omega) (by omega) with | intro tl htl =>
            exact Exists.intro tl (And.intro htl.1 (And.intro (by omega) htl.2.2))
      | idle =>
        cases ih (by omega) (by omega) with | intro tl htl =>
          exact Exists.intro tl (And.intro htl.1 (And.intro (by omega) htl.2.2))
      | poisedScan _ _ =>
        cases ih (by omega) (by omega) with | intro tl htl =>
          exact Exists.intro tl (And.intro htl.1 (And.intro (by omega) htl.2.2))
      | done _ _ =>
        cases ih (by omega) (by omega) with | intro tl htl =>
          exact Exists.intro tl (And.intro htl.1 (And.intro (by omega) htl.2.2))

/-- Lemma 5.7 (`lem:mWrite`): if `p` performs `b` writes during `[t1, ts)` followed by a scan at
`ts` (so `b + 1`-st write after `t1` occurs at `t2 > ts`), every write by `p` in `[t1, ts)` has
value `Q`, and no write in `[t1, ts)` has a proper subset of `Q`, then `p`'s set after `ts` is
strictly larger than `Q` (or `p` terminates at `ts`). -/
theorem lemma_5_7_b_writes_progress {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {t1 ts : Nat} {p : Fin n} {S0 : NatSet} {pos0 : Fin b} {Q : NatSet}
    (hts_lt : ts < trace.length)
    (hsc : IsWFAtomScan (by omega : 0 < b) trace ts p S0 pos0)
    (hcnt : wfWriteCount (by omega : 0 < b) trace p t1 + b <= wfWriteCount (by omega : 0 < b) trace p ts)
    (hQsub : Q.subset S0)
    (hS0Q : S0.subset Q)
    (hno_ssub : forall tw q r V, t1 <= tw -> tw < ts ->
      IsWFAtomWrite (by omega : 0 < b) trace tw q r V ->
      V.subset Q -> V = Q) :
    let hb0 : 0 < b := by omega
    (Exists fun S1 => Exists fun ret =>
      (wfAtomCfgAt hb0 trace (ts + 1)).proc p = WFAtomState.done S1 ret) \/
    Q.card < (wfAtomSetOf p ((wfAtomCfgAt hb0 trace (ts + 1)).proc p)).card := by
  have hb0 : 0 < b := by omega
  have hS0_eq : S0 = Q := NatSet.ext (fun x => Iff.intro (hS0Q x) (hQsub x))
  subst hS0_eq
  have hreg_ge : forall r : Fin b, (wfAtomCfgAt hb0 trace ts).reg r = S0 \/
      Not (((wfAtomCfgAt hb0 trace ts).reg r).subset S0) := by
    intro r
    cases wfAtom_b_writes_cover_all_regs hb trace p hcnt r with
    | intro tw htw =>
      cases htw.2.2 with | intro Vw hw =>
        cases wfAtom_last_write_since hb0 trace htw.2.1 (Nat.le_of_lt hts_lt) hw with
        | intro tl htl =>
          cases htl.2.2 with | intro q hwl =>
            by_cases hsub : ((wfAtomCfgAt hb0 trace ts).reg r).subset S0
            . exact Or.inl (hno_ssub tl q r _ (by omega) htl.2.1 hwl hsub)
            . exact Or.inr hsub
  cases hsc with | mk hts' hp hst =>
    dsimp only
    rw [wfAtomCfgAt_succ hb0 trace hts']; unfold wfAtomStep; rw [hp, hst]; dsimp only
    rw [updateFn_same]; unfold applyWFScan; dsimp only
    by_cases hall : forall r : Fin b, (wfAtomCfgAt hb0 trace ts).reg r = S0
    . left
      have hu : (unionRegs (wfAtomCfgAt hb0 trace ts).reg).union S0 = S0 := by
        apply NatSet.ext; intro x
        rw [NatSet.mem_union, mem_unionRegs]
        constructor
        . intro h
          cases h with
          | inl h1 => cases h1 with | intro r hr => rw [hall r] at hr; exact hr
          | inr h2 => exact h2
        . intro h; exact Or.inr h
      have halleq : (List.finRange b).all (fun j =>
          decide ((wfAtomCfgAt hb0 trace ts).reg j = (unionRegs (wfAtomCfgAt hb0 trace ts).reg).union S0)) = true := by
        apply List.all_eq_true.mpr; intro j _
        rw [hall j, hu]; exact decide_eq_true rfl
      rw [halleq, Bool.or_true]; simp only [ite_true]
      exact Exists.intro _ (Exists.intro _ rfl)
    . have hex : Exists fun r : Fin b => Not (((wfAtomCfgAt hb0 trace ts).reg r).subset S0) := by
        by_cases h : Exists fun r : Fin b => Not (((wfAtomCfgAt hb0 trace ts).reg r).subset S0)
        . exact h
        . exfalso; apply hall; intro r
          cases hreg_ge r with
          | inl e => exact e
          | inr hns => exact False.elim (h (Exists.intro r hns))
      cases hex with | intro r hr =>
        have hlt : S0.card < ((unionRegs (wfAtomCfgAt hb0 trace ts).reg).union S0).card := by
          apply natSet_card_lt_of_ssubset (natSet_subset_union_right _ S0)
          intro heq
          apply hr
          have hsub := subset_unionRegs (wfAtomCfgAt hb0 trace ts).reg r
          have hsub2 := natSet_subset_trans hsub (natSet_subset_union_left _ S0)
          rw [<- heq] at hsub2; exact hsub2
        right
        split <;> exact hlt

/-- Helper: counting writes of size `< k` by a single process `q` after `k`-complete `a` is at
most `1` (direct corollary of Lemma 5.6). -/
theorem wfAtom_at_most_one_small_write {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {a k t1 t2 : Nat} {q : Fin n} {r1 r2 : Fin b} {V1 V2 : NatSet}
    (hcomp : IsKComplete (by omega : 0 < b) trace a k)
    (ha : a <= t1) (hlt : t1 < t2)
    (hw1 : IsWFAtomWrite (by omega : 0 < b) trace t1 q r1 V1)
    (hw2 : IsWFAtomWrite (by omega : 0 < b) trace t2 q r2 V2) :
    Not (V2.card < k) := by
  have hge := lemma_5_6_second_write hb trace ha hlt hcomp hw1 hw2
  omega

/-- Lemma 5.8 (`lem:mkWrites`): after a `k`-complete configuration `C_a`, any write by `p` whose
write-count since `a` is at least `b * k + 1` (i.e. `p`'s `(b * k + 2)`-nd or later write after
`a`) writes a set of cardinality `>= k + 1`. -/
theorem lemma_5_8_bk2_write {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {a tw k : Nat} {p : Fin n} {r : Fin b} {V : NatSet}
    (hcomp : IsKComplete (by omega : 0 < b) trace a k)
    (hw : IsWFAtomWrite (by omega : 0 < b) trace tw p r V)
    (hcnt : wfWriteCount (by omega : 0 < b) trace p a + (b * k + 1) <=
      wfWriteCount (by omega : 0 < b) trace p tw) :
    k + 1 <= V.card := by
  have hb0 : 0 < b := by omega
  cases hw with | mk htw_lt htw_p htw_st =>
    have hw' : IsWFAtomWrite hb0 trace tw p r V := IsWFAtomWrite.mk htw_lt htw_p htw_st
    cases k with
    | zero =>
      have hpm := obs_5_1_write_self_mem hb trace hw'
      have hrb := NatSet.rank_bounds hpm
      omega
    | succ k' =>
      let c0 := wfWriteCount hb0 trace p a
      have hbm_pos : b <= b * (k' + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos k')
      have hw0_ex := exists_write_at_count hb0 trace p (t1 := a) (t2 := tw) (c := c0)
        (Nat.le_refl c0) (by omega)
      have hw1_ex := exists_write_at_count hb0 trace p (t1 := a) (t2 := tw) (c := c0 + 1)
        (by omega) (by omega)
      cases hw0_ex with | intro t0 ht0 =>
        cases ht0.2.2.2 with | intro r0 hr0 => cases hr0 with | intro V0 hw0 =>
          cases hw1_ex with | intro t1 ht1 =>
            cases ht1.2.2.2 with | intro r1 hr1 => cases hr1 with | intro Q hw1 =>
              have ht01 : t0 < t1 := by
                by_cases h : t0 < t1
                . exact h
                . have hle := wfWriteCount_mono hb0 trace p (by omega : t1 <= t0)
                  omega
              have hQge : k' + 1 <= Q.card :=
                lemma_5_6_second_write hb trace ht0.1 ht01 hcomp hw0 hw1
              have hQV : Q.subset V := by
                cases hw1 with | mk _ _ hst1 =>
                  have hm := wfAtom_set_mono hb0 trace p (Nat.le_of_lt ht1.2.1) (Nat.le_of_lt htw_lt)
                  rw [hst1, htw_st] at hm; exact hm
              by_cases hQgt : k' + 2 <= Q.card
              . exact Nat.le_trans hQgt (NatSet.card_le_of_subset hQV)
              . have hQeq : Q.card = k' + 1 := by omega
                by_cases hVgt : k' + 2 <= V.card
                . exact hVgt
                . exfalso
                  have hVeq : V = Q := (NatSet.eq_of_subset_of_card_eq hQV (by
                    have hle := NatSet.card_le_of_subset hQV; omega)).symm
                  have hseg_pts : forall l : Nat, l <= k' + 1 ->
                      Exists fun ts => t1 <= ts /\ ts <= tw /\
                        wfWriteCount hb0 trace p ts = c0 + 1 + b * l /\
                        Exists fun rl => Exists fun Vl => IsWFAtomWrite hb0 trace ts p rl Vl := by
                    intro l hl
                    by_cases hlast : l = k' + 1
                    . subst hlast
                      by_cases heq_c : wfWriteCount hb0 trace p tw = c0 + 1 + b * (k' + 1)
                      . exact Exists.intro tw (And.intro (Nat.le_of_lt ht1.2.1) (And.intro (Nat.le_refl tw)
                          (And.intro heq_c (Exists.intro r (Exists.intro V hw')))))
                      . cases exists_write_at_count hb0 trace p (t1 := t1) (t2 := tw)
                            (c := c0 + 1 + b * (k' + 1)) (by rw [ht1.2.2.1]; omega) (by omega) with
                        | intro ts hts =>
                          exact Exists.intro ts (And.intro hts.1 (And.intro (Nat.le_of_lt hts.2.1) hts.2.2))
                    . have hmul_lt : b * l < b * (k' + 1) := by
                        have hle1 : l + 1 <= k' + 1 := by omega
                        have hm1 : b * (l + 1) <= b * (k' + 1) := Nat.mul_le_mul_left b hle1
                        rw [Nat.mul_add, Nat.mul_one] at hm1; omega
                      cases exists_write_at_count hb0 trace p (t1 := t1) (t2 := tw)
                          (c := c0 + 1 + b * l) (by rw [ht1.2.2.1]; omega) (by omega) with
                      | intro ts hts =>
                        exact Exists.intro ts (And.intro hts.1 (And.intro (Nat.le_of_lt hts.2.1) hts.2.2))
                  let segStart (l : Fin (k' + 2)) : Nat := Classical.choose (hseg_pts l.val (by omega))
                  have hseg_spec : forall l : Fin (k' + 2),
                      t1 <= segStart l /\ segStart l <= tw /\
                      wfWriteCount hb0 trace p (segStart l) = c0 + 1 + b * l.val /\
                      Exists fun rl => Exists fun Vl =>
                        IsWFAtomWrite hb0 trace (segStart l) p rl Vl :=
                    fun l => Classical.choose_spec (hseg_pts l.val (by omega))
                  have hseg_mono : forall l1 l2 : Fin (k' + 2), l1.val <= l2.val ->
                      segStart l1 <= segStart l2 := by
                    intro l1 l2 hle
                    by_cases h : segStart l1 <= segStart l2
                    . exact h
                    . exfalso
                      have h1 := hseg_spec l1; have h2 := hseg_spec l2
                      have hlt21 : segStart l2 < segStart l1 := by omega
                      cases h2.2.2.2 with | intro r2 hr2 => cases hr2 with | intro V2 hw2 =>
                        have hinc := wfWriteCount_of_write hb0 trace hw2
                        have hm := wfWriteCount_mono hb0 trace p (by omega : segStart l2 + 1 <= segStart l1)
                        have hbm : b * l1.val <= b * l2.val := Nat.mul_le_mul_left b hle
                        omega
                  have hseg : forall l : Fin (k' + 1),
                      Exists fun tbad => Exists fun qbad =>
                        segStart (Fin.mk l.val (by omega)) <= tbad /\
                        tbad < segStart (Fin.mk (l.val + 1) (by omega)) /\
                        Q.mem qbad.val /\ Not (qbad = p) /\
                        Exists fun rbad => Exists fun Vbad =>
                          a <= tbad /\ IsWFAtomWrite hb0 trace tbad qbad rbad Vbad /\
                          Vbad.card < k' + 1 := by
                    intro l
                    let l0 : Fin (k' + 2) := Fin.mk l.val (by omega)
                    let l1 : Fin (k' + 2) := Fin.mk (l.val + 1) (by omega)
                    have hs0 := hseg_spec l0
                    have hs1 := hseg_spec l1
                    have hmul : b * l.val + b = b * (l.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
                    have hend_ex := exists_write_at_count hb0 trace p (t1 := segStart l0)
                      (t2 := segStart l1) (c := c0 + 1 + b * (l.val + 1) - 1)
                      (by rw [hs0.2.2.1]; dsimp only [l0]; omega)
                      (by rw [hs1.2.2.1]; dsimp only [l1]; omega)
                    cases hend_ex with | intro te1 hte1 =>
                      cases hte1.2.2.2 with | intro re1 hre1 => cases hre1 with | intro Ve1 hwe1 =>
                        cases hs1.2.2.2 with | intro rn hrn => cases hrn with | intro Vn hwn =>
                          cases wfAtom_scan_between_writes hb0 trace hte1.2.1 hwe1 hwn with
                          | intro tsc htsc =>
                            cases htsc.2.2 with | intro Ssc hSsc => cases hSsc with | intro possc hsc =>
                              have hcnt_seg : wfWriteCount hb0 trace p (segStart l0) + b <=
                                  wfWriteCount hb0 trace p tsc := by
                                have hte1_inc := wfWriteCount_of_write hb0 trace hwe1
                                have hm := wfWriteCount_mono hb0 trace p (by omega : te1 + 1 <= tsc)
                                rw [hs0.2.2.1, hte1.2.2.1] at *; dsimp only [l0] at *; omega
                              have hSsc_sub : Q.subset Ssc /\ Ssc.subset Q := by
                                cases hsc with | mk _ _ hst_sc =>
                                  cases hw1 with | mk _ _ hst1 =>
                                    have h1 := wfAtom_set_mono hb0 trace p (by omega : t1 <= tsc) (by omega)
                                    have h2 := wfAtom_set_mono hb0 trace p (by omega : tsc <= tw) (Nat.le_of_lt htw_lt)
                                    rw [hst1, hst_sc] at h1
                                    rw [hst_sc, htw_st, hVeq] at h2
                                    exact And.intro h1 h2
                              by_cases hex : Exists fun tbad => Exists fun qbad => Exists fun rbad =>
                                  Exists fun Vbad => segStart l0 <= tbad /\ tbad < tsc /\
                                    IsWFAtomWrite hb0 trace tbad qbad rbad Vbad /\
                                    Vbad.subset Q /\ Not (Vbad = Q)
                              . cases hex with | intro tbad h1 => cases h1 with | intro qbad h2 =>
                                cases h2 with | intro rbad h3 => cases h3 with | intro Vbad h4 =>
                                  have hqmem : Q.mem qbad.val := h4.2.2.2.1 _
                                    (obs_5_1_write_self_mem hb trace h4.2.2.1)
                                  have hVlt : Vbad.card < k' + 1 := by
                                    rw [<- hQeq]; exact natSet_card_lt_of_ssubset h4.2.2.2.1 h4.2.2.2.2
                                  have hqne : Not (qbad = p) := by
                                    intro heq; subst heq
                                    cases h4.2.2.1 with | mk _ _ hstb =>
                                      cases hw1 with | mk _ _ hst1 =>
                                        have hm := wfAtom_set_mono hb0 trace qbad (by omega : t1 <= tbad) (by omega)
                                        rw [hst1, hstb] at hm; dsimp only [wfAtomSetOf] at hm
                                        have hle := NatSet.card_le_of_subset hm
                                        omega
                                  exact Exists.intro tbad (Exists.intro qbad
                                    (And.intro h4.1 (And.intro (by dsimp only [l1] at htsc; omega)
                                      (And.intro hqmem (And.intro hqne
                                        (Exists.intro rbad (Exists.intro Vbad
                                          (And.intro (by omega) (And.intro h4.2.2.1 hVlt)))))))))
                              . exfalso
                                have hprog := lemma_5_7_b_writes_progress hb trace (by omega : tsc < trace.length)
                                  hsc hcnt_seg hSsc_sub.1 hSsc_sub.2 (fun tbad qbad rbad Vbad h1 h2 hw_b hsub => by
                                    by_cases heq_b : Vbad = Q
                                    . exact heq_b
                                    . exact False.elim (hex (Exists.intro tbad (Exists.intro qbad
                                        (Exists.intro rbad (Exists.intro Vbad
                                          (And.intro h1 (And.intro h2 (And.intro hw_b
                                            (And.intro hsub heq_b))))))))))
                                cases hprog with
                                | inl hdone =>
                                  cases hdone with | intro Sd hSd => cases hSd with | intro rd hrd =>
                                    have hstay : forall m, tsc + 1 <= m -> m <= tw ->
                                        (wfAtomCfgAt hb0 trace m).proc p = WFAtomState.done Sd rd := by
                                      intro m hm1 hm2
                                      induction m with
                                      | zero => omega
                                      | succ j ihj =>
                                        by_cases hj : j = tsc
                                        . subst hj; exact hrd
                                        . have hprev := ihj (by omega) (by omega)
                                          rw [wfAtomCfgAt_succ hb0 trace (by omega : j < trace.length)]
                                          by_cases hjp : p = trace[j]'(by omega)
                                          . rw [<- hjp]; unfold wfAtomStep; rw [hprev]; exact hprev
                                          . rw [wfAtomStep_proc_other hb0 _ hjp]; exact hprev
                                    have hd := hstay tw (by omega) (Nat.le_refl tw)
                                    rw [htw_st] at hd; cases hd
                                | inr hcard_gt =>
                                  have hm := wfAtom_set_mono hb0 trace p
                                    (by omega : tsc + 1 <= tw) (Nat.le_of_lt htw_lt)
                                  rw [htw_st, hVeq] at hm
                                  change (wfAtomSetOf p ((wfAtomCfgAt hb0 trace (tsc + 1)).proc p)).subset Q at hm
                                  have hle := NatSet.card_le_of_subset hm
                                  omega
                  have hchoice : Exists fun f : Fin (k' + 1) -> Nat =>
                      Exists fun g : Fin (k' + 1) -> Fin n =>
                        forall l : Fin (k' + 1),
                          segStart (Fin.mk l.val (by omega)) <= f l /\
                          f l < segStart (Fin.mk (l.val + 1) (by omega)) /\
                          Q.mem (g l).val /\ Not (g l = p) /\
                          Exists fun rbad => Exists fun Vbad =>
                            a <= f l /\ IsWFAtomWrite hb0 trace (f l) (g l) rbad Vbad /\
                            Vbad.card < k' + 1 := by
                    have hfn : forall l : Fin (k' + 1), Exists fun pair : Prod Nat (Fin n) =>
                        segStart (Fin.mk l.val (by omega)) <= pair.1 /\
                        pair.1 < segStart (Fin.mk (l.val + 1) (by omega)) /\
                        Q.mem pair.2.val /\ Not (pair.2 = p) /\
                        Exists fun rbad => Exists fun Vbad =>
                          a <= pair.1 /\ IsWFAtomWrite hb0 trace pair.1 pair.2 rbad Vbad /\
                          Vbad.card < k' + 1 := fun l => by
                      cases hseg l with | intro tb htb =>
                        cases htb with | intro qb hqb =>
                          exact Exists.intro (tb, qb) hqb
                    exact Exists.intro (fun l => (Classical.choose (hfn l)).1)
                      (Exists.intro (fun l => (Classical.choose (hfn l)).2)
                        (fun l => Classical.choose_spec (hfn l)))
                  cases hchoice with | intro f hf => cases hf with | intro g hg =>
                    have hginj : forall l1 l2 : Fin (k' + 1), g l1 = g l2 -> l1 = l2 := by
                      intro l1 l2 hge
                      by_cases heq : l1 = l2
                      . exact heq
                      . exfalso
                        have hne_f : Not (f l1 = f l2) := by
                          intro hfe
                          have h1 := hg l1; have h2 := hg l2
                          rw [hfe] at h1
                          have hlt_or : l1.val < l2.val \/ l2.val < l1.val := by
                            have : Not (l1.val = l2.val) := fun h => heq (Fin.ext h); omega
                          cases hlt_or with
                          | inl hlt12 =>
                            have hm := hseg_mono (Fin.mk (l1.val + 1) (by omega))
                              (Fin.mk l2.val (by omega)) hlt12
                            omega
                          | inr hlt21 =>
                            have hm := hseg_mono (Fin.mk (l2.val + 1) (by omega))
                              (Fin.mk l1.val (by omega)) hlt21
                            omega
                        cases (hg l1).2.2.2.2 with | intro r1 hr1 => cases hr1 with | intro V1 h1 =>
                          cases (hg l2).2.2.2.2 with | intro r2 hr2 => cases hr2 with | intro V2 h2 =>
                            rw [<- hge] at h2
                            by_cases h12 : f l1 < f l2
                            . exact wfAtom_at_most_one_small_write hb trace hcomp h1.1 h12 h1.2.1 h2.2.1 h2.2.2
                            . exact wfAtom_at_most_one_small_write hb trace hcomp h2.1 (by omega) h2.2.1 h1.2.1 h1.2.2
                    have hcard_le : k' + 1 <= (Q.elems.filter (fun x => decide (Not (x = p.val)))).length := by
                      have himg : forall l : Fin (k' + 1), Membership.mem (List.finRange (k' + 1)) l ->
                          Membership.mem (Q.elems.filter (fun x => decide (Not (x = p.val)))) (g l).val :=
                        fun l _ => List.mem_filter.mpr (And.intro (hg l).2.2.1
                          (decide_eq_true (fun h => (hg l).2.2.2.1 (Fin.ext h))))
                      have hlen := nodup_card_le_of_inj (fun l : Fin (k' + 1) => (g l).val)
                        (List.nodup_finRange (k' + 1)) himg
                        (fun l1 l2 _ _ heqv => hginj l1 l2 (Fin.ext heqv))
                      simp only [List.length_finRange] at hlen; exact hlen
                    have hpmQ : Q.mem p.val := obs_5_1_write_self_mem hb trace hw1
                    have hpart_len : (Q.elems.filter (fun x => decide (Not (x = p.val)))).length + 1 <=
                        Q.elems.length := by
                      have hsplit : forall xs : List Nat, xs.Nodup -> Membership.mem xs p.val ->
                          (xs.filter (fun x => decide (Not (x = p.val)))).length + 1 = xs.length := by
                        intro xs hnd_x hmem_x
                        induction xs with
                        | nil => cases hmem_x
                        | cons a rest ihx =>
                          have hc := List.nodup_cons.mp hnd_x
                          cases hmem_x with
                          | head =>
                            simp only [List.filter_cons, not_true_eq_false, decide_false,
                              Bool.false_eq_true, ite_false, List.length_cons]
                            have hfeq : rest.filter (fun x => decide (Not (x = p.val))) = rest := by
                              apply List.filter_eq_self.mpr
                              intro y hy
                              exact decide_eq_true (fun h => by rw [h] at hy; exact hc.1 hy)
                            rw [hfeq]
                          | tail _ hmr =>
                            have hne : Not (a = p.val) := fun h => by rw [h] at hc; exact hc.1 hmr
                            simp only [List.filter_cons, decide_eq_true hne, ite_true, List.length_cons]
                            have hrec := ihx hc.2 hmr; omega
                      exact Nat.le_of_eq (hsplit Q.elems Q.nodup hpmQ)
                    have hqcard : Q.elems.length = k' + 1 := hQeq
                    omega

/-- Lemma 5.9 (`lem:interrupt`): if `p` is still in `poisedWrite S pos` at step `tend`, then for
every scan `ts < tend` by `p` and every register `r`, any writer `q` of `C_{ts}.reg r` belongs to
`S`, and `S.card < b`. -/
theorem lemma_5_9_interrupt_writers {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {tend : Nat} (htend : tend <= trace.length) {p : Fin n} {S : NatSet} {pos : Fin b}
    (hst : (wfAtomCfgAt (by omega : 0 < b) trace tend).proc p = WFAtomState.poisedWrite S pos) :
    let hb0 : 0 < b := by omega
    S.card < b /\
    forall ts S0 pos0 r tw q, ts < tend ->
      IsWFAtomScan hb0 trace ts p S0 pos0 ->
      IsWFAtomWrite hb0 trace tw q r ((wfAtomCfgAt hb0 trace ts).reg r) ->
      S.mem q.val := by
  have hb0 : 0 < b := by omega
  refine And.intro ((wfAtom_invariants hb trace tend htend).2.2.1 p S pos hst).1 ?_
  intro ts S0 pos0 r tw q hts hsc hw
  have habs := wfAtom_scan_absorbs_regs hb0 trace hsc hts htend
  rw [hst] at habs; dsimp only [wfAtomSetOf] at habs
  exact habs q.val ((mem_unionRegs _ _).mpr (Exists.intro r (obs_5_1_write_self_mem hb trace hw)))

/-- Per-level write budget `bk + 1 + b * (((b - 1) * (bk + 1)) / (b - k) + 1)` from Lemma 5.10. -/
def stepWriteBudget (b k : Nat) : Nat :=
  b * k + 1 + b * (((b - 1) * (b * k + 1)) / (b - k) + 1)

/-- Helper: flattening a list of lists of lengths `>= K` yields length `>= xs.length * K`. -/
theorem length_flatMap_ge {alpha beta : Type} (xs : List alpha) (f : alpha -> List beta) (K : Nat)
    (hge : forall x, Membership.mem xs x -> K <= (f x).length) :
    xs.length * K <= (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hge a List.mem_cons_self
    have hr := ih (fun x hx => hge x (List.mem_cons_of_mem a hx))
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: flattening a list of lists of lengths `= K` yields length `= xs.length * K`. -/
theorem length_flatMap_eq {alpha beta : Type} (xs : List alpha) (f : alpha -> List beta) (K : Nat)
    (heq : forall x, Membership.mem xs x -> (f x).length = K) :
    (xs.flatMap f).length = xs.length * K := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := heq a List.mem_cons_self
    have hr := ih (fun x hx => heq x (List.mem_cons_of_mem a hx))
    rw [Nat.add_mul, Nat.one_mul, ha, hr]; omega

/-- Helper: `flatMap` over a `Nodup` list of pairwise-disjoint `Nodup` lists is `Nodup`. -/
theorem nodup_flatMap {alpha beta : Type} {xs : List alpha} {f : alpha -> List beta}
    (hnd : xs.Nodup)
    (hnd_f : forall x, Membership.mem xs x -> (f x).Nodup)
    (hdisj : forall x y z, Membership.mem xs x -> Membership.mem xs y ->
      Membership.mem (f x) z -> Membership.mem (f y) z -> x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have hc := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine And.intro (hnd_f a List.mem_cons_self)
      (And.intro (ih hc.2 (fun x hx => hnd_f x (List.mem_cons_of_mem a hx))
        (fun x y z hx hy => hdisj x y z (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))) ?_)
    intro z hza z' hz' hzz
    subst hzz
    rw [List.mem_flatMap] at hz'
    cases hz' with | intro y hy =>
      have hay := hdisj a y z List.mem_cons_self (List.mem_cons_of_mem a hy.1) hza hy.2
      rw [hay] at hc; exact hc.1 hy.1

/-- Lemma 5.10 (`lem:kComplete`): after a `k`-complete configuration `C_a` (`k < b`), if process
`p` performs strictly more than `stepWriteBudget b k` writes after `a`, then some configuration
`C_e` with `a <= e <= tend` and `wfWriteCount p e <= wfWriteCount p a + stepWriteBudget b k` is
`(k + 1)`-complete. -/
theorem lemma_5_10_k_to_k_succ {n b : Nat} (hb : 2 <= b) (trace : List (Fin n))
    {a tend k : Nat} {p : Fin n}
    (hkb : k < b)
    (hcomp : IsKComplete (by omega : 0 < b) trace a k)
    (hcnt : wfWriteCount (by omega : 0 < b) trace p a + stepWriteBudget b k <
      wfWriteCount (by omega : 0 < b) trace p tend) :
    let hb0 : 0 < b := by omega
    Exists fun e => a <= e /\ e <= tend /\
      wfWriteCount hb0 trace p e <= wfWriteCount hb0 trace p a + stepWriteBudget b k /\
      IsKComplete hb0 trace e (k + 1) := by
  have hb0 : 0 < b := by omega
  let c0 := wfWriteCount hb0 trace p a
  let M := ((b - 1) * (b * k + 1)) / (b - k) + 1
  have hM_mul : (b - 1) * (b * k + 1) < M * (b - k) := by
    dsimp only [M]
    have hdk : 0 < b - k := by omega
    have hmod := Nat.div_add_mod ((b - 1) * (b * k + 1)) (b - k)
    have hmlt := Nat.mod_lt ((b - 1) * (b * k + 1)) hdk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (b - k)]
    omega
  have hseg_pts : forall l : Nat, l <= M ->
      Exists fun ts => a <= ts /\ ts < tend /\
        wfWriteCount hb0 trace p ts = c0 + (b * k + 1) + b * l /\
        Exists fun rl => Exists fun Vl => IsWFAtomWrite hb0 trace ts p rl Vl := by
    intro l hl
    have hbm : b * l <= b * M := Nat.mul_le_mul_left b hl
    have hlt : c0 + (b * k + 1) + b * l < wfWriteCount hb0 trace p tend := by
      dsimp only [c0, stepWriteBudget, M] at hcnt hbm |-; omega
    exact exists_write_at_count hb0 trace p (t1 := a) (t2 := tend)
      (c := c0 + (b * k + 1) + b * l) (by dsimp only [c0]; omega) hlt
  let segStart (l : Fin (M + 1)) : Nat := Classical.choose (hseg_pts l.val (by omega))
  have hseg_spec : forall l : Fin (M + 1),
      a <= segStart l /\ segStart l < tend /\
      wfWriteCount hb0 trace p (segStart l) = c0 + (b * k + 1) + b * l.val /\
      Exists fun rl => Exists fun Vl => IsWFAtomWrite hb0 trace (segStart l) p rl Vl :=
    fun l => Classical.choose_spec (hseg_pts l.val (by omega))
  have hseg_mono : forall l1 l2 : Fin (M + 1), l1.val <= l2.val ->
      segStart l1 <= segStart l2 := by
    intro l1 l2 hle
    by_cases h : segStart l1 <= segStart l2
    . exact h
    . exfalso
      have h1 := hseg_spec l1; have h2 := hseg_spec l2
      cases h2.2.2.2 with | intro r2 hr2 => cases hr2 with | intro V2 hw2 =>
        have hinc := wfWriteCount_of_write hb0 trace hw2
        have hm := wfWriteCount_mono hb0 trace p (by omega : segStart l2 + 1 <= segStart l1)
        have hbm : b * l1.val <= b * l2.val := Nat.mul_le_mul_left b hle
        omega
  let tEndM := segStart (Fin.mk M (Nat.lt_succ_self M))
  have htEndM_spec := hseg_spec (Fin.mk M (Nat.lt_succ_self M))
  cases htEndM_spec.2.2.2 with | intro rM hrM => cases hrM with | intro SM hwM =>
    cases hwM with | mk htM_lt htM_p htM_st =>
      have hint := lemma_5_9_interrupt_writers hb trace (Nat.le_of_lt htM_lt) htM_st
      have hscan_ex : forall l : Fin M,
          Exists fun tsc => segStart (Fin.mk l.val (by omega)) <= tsc /\
            tsc < segStart (Fin.mk (l.val + 1) (by omega)) /\
            wfWriteCount hb0 trace p (segStart (Fin.mk l.val (by omega))) + b <=
              wfWriteCount hb0 trace p tsc /\
            Exists fun S0 => Exists fun pos0 => IsWFAtomScan hb0 trace tsc p S0 pos0 := by
        intro l
        let l0 : Fin (M + 1) := Fin.mk l.val (by omega)
        let l1 : Fin (M + 1) := Fin.mk (l.val + 1) (by omega)
        have hs0 := hseg_spec l0; have hs1 := hseg_spec l1
        have hmul : b * l.val + b = b * (l.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        cases exists_write_at_count hb0 trace p (t1 := segStart l0) (t2 := segStart l1)
            (c := c0 + (b * k + 1) + b * (l.val + 1) - 1)
            (by rw [hs0.2.2.1]; dsimp only [l0]; omega)
            (by rw [hs1.2.2.1]; dsimp only [l1]; omega) with | intro te1 hte1 =>
          cases hte1.2.2.2 with | intro re1 hre1 => cases hre1 with | intro Ve1 hwe1 =>
            cases hs1.2.2.2 with | intro rn hrn => cases hrn with | intro Vn hwn =>
              cases wfAtom_scan_between_writes hb0 trace hte1.2.1 hwe1 hwn with | intro tsc htsc =>
                have hinc := wfWriteCount_of_write hb0 trace hwe1
                have hm := wfWriteCount_mono hb0 trace p (by omega : te1 + 1 <= tsc)
                exact Exists.intro tsc (And.intro (by dsimp only [l0] at hte1; omega)
                  (And.intro htsc.2.1
                    (And.intro (by rw [hs0.2.2.1, hte1.2.2.1] at *; dsimp only [l0] at *; omega) htsc.2.2)))
      let tscOf (l : Fin M) : Nat := Classical.choose (hscan_ex l)
      have htsc_spec : forall l : Fin M,
          segStart (Fin.mk l.val (by omega)) <= tscOf l /\
          tscOf l < segStart (Fin.mk (l.val + 1) (by omega)) /\
          wfWriteCount hb0 trace p (segStart (Fin.mk l.val (by omega))) + b <=
            wfWriteCount hb0 trace p (tscOf l) /\
          Exists fun S0 => Exists fun pos0 => IsWFAtomScan hb0 trace (tscOf l) p S0 pos0 :=
        fun l => Classical.choose_spec (hscan_ex l)
      by_cases hex_comp : Exists fun l : Fin M => IsKComplete hb0 trace (tscOf l) (k + 1)
      . cases hex_comp with | intro l hl =>
          have hsc := htsc_spec l
          have hm1 := hseg_mono (Fin.mk (l.val + 1) (by omega)) (Fin.mk M (Nat.lt_succ_self M))
            (by dsimp only; omega)
          have hwc_le : wfWriteCount hb0 trace p (tscOf l) <= c0 + stepWriteBudget b k := by
            have hm := wfWriteCount_mono hb0 trace p (by omega : tscOf l <= tEndM)
            have hte := htEndM_spec.2.2.1; dsimp only [tEndM, stepWriteBudget, M] at *; omega
          exact Exists.intro (tscOf l) (And.intro (by have := (hseg_spec (Fin.mk l.val (by omega))).1; omega)
            (And.intro (by omega) (And.intro hwc_le hl)))
      . exfalso
        let smallRegs (l : Fin M) : List (Fin b) :=
          (List.finRange b).filter (fun r => decide (((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1))
        have hsmall_len : forall l : Fin M, b - k <= (smallRegs l).length := by
          intro l
          have hpart := fin_partition_card (fun r : Fin b =>
            decide (((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1))
          let goodRegs := (List.finRange b).filter (fun r =>
            !(decide (((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1)))
          have hgood_lt : goodRegs.length < k + 1 := by
            by_cases hge : k + 1 <= goodRegs.length
            . exfalso; apply hex_comp; refine Exists.intro l (Exists.intro (goodRegs.take (k + 1)) ?_)
              have hnd_g : goodRegs.Nodup := (List.nodup_finRange b).filter _
              refine And.intro (hnd_g.sublist (List.take_sublist _ _))
                (And.intro (by rw [List.length_take]; omega) ?_)
              intro r hr
              have hmem := (List.mem_filter.mp (List.mem_of_mem_take hr)).2
              have hfalse : decide (((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1) = false := by
                cases hd : decide (((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1)
                . rfl
                . rw [hd] at hmem; cases hmem
              have hnot := of_decide_eq_false hfalse; omega
            . omega
          dsimp only [smallRegs, goodRegs] at *; omega
        have hlast_ex : forall (l : Fin M) (r : Fin b), Membership.mem (smallRegs l) r ->
            Exists fun tlast => segStart (Fin.mk l.val (by omega)) <= tlast /\
              tlast < tscOf l /\ Exists fun q =>
                IsWFAtomWrite hb0 trace tlast q r ((wfAtomCfgAt hb0 trace (tscOf l)).reg r) /\
                SM.mem q.val /\ ((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card <= k := by
          intro l r hr
          have hsc := htsc_spec l
          have hm1 := hseg_mono (Fin.mk (l.val + 1) (by omega)) (Fin.mk M (Nat.lt_succ_self M))
            (by dsimp only; omega)
          have hcov := wfAtom_b_writes_cover_all_regs hb trace p hsc.2.2.1 r
          cases hcov with | intro tw htw =>
            cases htw.2.2 with | intro Vw hw =>
              cases wfAtom_last_write_since hb0 trace htw.2.1 (by omega) hw with | intro tl htl =>
                cases htl.2.2 with | intro q hwl =>
                  have hlt_k : ((wfAtomCfgAt hb0 trace (tscOf l)).reg r).card < k + 1 :=
                    of_decide_eq_true (List.mem_filter.mp hr).2
                  have hqSM : SM.mem q.val := by
                    cases hsc.2.2.2 with | intro S0 hS0 => cases hS0 with | intro pos0 hscan =>
                      exact hint.2 (tscOf l) S0 pos0 r tl q (by omega) hscan hwl
                  exact Exists.intro tl (And.intro (by omega) (And.intro htl.2.1
                    (Exists.intro q (And.intro hwl (And.intro hqSM (by omega))))))
        let isU (t : Nat) : Bool :=
          if ht : t < trace.length then
            let q := trace[t]'ht
            if SM.contains q.val then
              match (wfAtomCfgAt hb0 trace t).proc q with
              | WFAtomState.poisedWrite V _ => decide (V.card <= k)
              | _ => false
            else false
          else false
        let tStart := segStart (Fin.mk 0 (Nat.zero_lt_succ M))
        have htStart_le : tStart <= tEndM := hseg_mono _ _ (Nat.zero_le M)
        let uSteps : List Nat :=
          ((List.range (tEndM - tStart)).map (fun i => tStart + i)).filter isU
        have hu_mem : forall l : Fin M, forall r : Fin b, (hr : Membership.mem (smallRegs l) r) ->
            Membership.mem uSteps (Classical.choose (hlast_ex l r hr)) := by
          intro l r hr
          have hsp := Classical.choose_spec (hlast_ex l r hr)
          let tl := Classical.choose (hlast_ex l r hr)
          have hm0 := hseg_mono (Fin.mk 0 (Nat.zero_lt_succ M)) (Fin.mk l.val (by omega)) (Nat.zero_le _)
          have hm1 := hseg_mono (Fin.mk (l.val + 1) (by omega)) (Fin.mk M (Nat.lt_succ_self M))
            (by dsimp only; omega)
          have hsc := htsc_spec l
          have hrange_mem : Membership.mem ((List.range (tEndM - tStart)).map (fun i => tStart + i)) tl := by
            rw [List.mem_map]
            exact Exists.intro (tl - tStart) (And.intro (List.mem_range.mpr (by omega)) (by omega))
          apply List.mem_filter.mpr
          refine And.intro hrange_mem ?_
          cases hsp.2.2 with | intro q hq =>
            cases hq.1 with | mk htl_lt htl_q htl_st =>
              unfold isU; simp only [htl_lt, dite_true, htl_q]
              rw [(NatSet.contains_eq_true q.val SM).mpr hq.2.1]
              simp only [ite_true, htl_st]
              exact decide_eq_true hq.2.2
        let witnessList : List Nat :=
          (List.finRange M).flatMap (fun l =>
            (smallRegs l).attach.map (fun rh => Classical.choose (hlast_ex l rh.1 rh.2)))
        have hwit_len : M * (b - k) <= witnessList.length := by
          have hle := length_flatMap_ge (List.finRange M)
            (fun l => (smallRegs l).attach.map (fun rh => Classical.choose (hlast_ex l rh.1 rh.2)))
            (b - k) (fun l _ => by simp only [List.length_map, List.length_attach]; exact hsmall_len l)
          simp only [List.length_finRange] at hle; exact hle
        have hwit_sub : forall t, Membership.mem witnessList t -> Membership.mem uSteps t := by
          intro t ht
          rw [List.mem_flatMap] at ht
          cases ht with | intro l hl =>
            rw [List.mem_map] at hl
            cases hl.2 with | intro rh hrh =>
              rw [<- hrh.2]; exact hu_mem l rh.1 rh.2
        have hwit_nd : witnessList.Nodup := by
          apply nodup_flatMap (List.nodup_finRange M)
          . intro l _
            have hnd_att : (smallRegs l).attach.Nodup :=
              nodup_attach_of_nodup ((List.nodup_finRange b).filter _)
            apply nodup_map_of_inj _ hnd_att
            intro rh1 rh2 heq
            have h1 := Classical.choose_spec (hlast_ex l rh1.1 rh1.2)
            have h2 := Classical.choose_spec (hlast_ex l rh2.1 rh2.2)
            rw [heq] at h1
            cases h1.2.2 with | intro q1 hq1 => cases h2.2.2 with | intro q2 hq2 =>
              cases hq1.1 with | mk hlt1 hp1 hst1 => cases hq2.1 with | mk hlt2 hp2 hst2 =>
                have hqeq : q1 = q2 := hp1.symm.trans hp2
                subst hqeq; rw [hst1] at hst2; injection hst2 with _ hr_eq
                exact Subtype.ext hr_eq
          . intro l1 l2 t _ _ ht1 ht2
            rw [List.mem_map] at ht1 ht2
            cases ht1 with | intro rh1 h1 => cases ht2 with | intro rh2 h2 =>
              have hs1 := Classical.choose_spec (hlast_ex l1 rh1.1 rh1.2)
              have hs2 := Classical.choose_spec (hlast_ex l2 rh2.1 rh2.2)
              rw [h1.2] at hs1; rw [h2.2] at hs2
              have hsc1 := htsc_spec l1; have hsc2 := htsc_spec l2
              by_cases heq : l1 = l2
              . exact heq
              . exfalso
                have hlt_or : l1.val < l2.val \/ l2.val < l1.val := by
                  have : Not (l1.val = l2.val) := fun h => heq (Fin.ext h); omega
                cases hlt_or with
                | inl hlt12 =>
                  have hm := hseg_mono (Fin.mk (l1.val + 1) (by omega)) (Fin.mk l2.val (by omega)) hlt12
                  omega
                | inr hlt21 =>
                  have hm := hseg_mono (Fin.mk (l2.val + 1) (by omega)) (Fin.mk l1.val (by omega)) hlt21
                  omega
        have hu_ge : M * (b - k) <= uSteps.length :=
          Nat.le_trans hwit_len (nodup_subset_length_le hwit_nd hwit_sub)
        have hu_nd : uSteps.Nodup :=
          (nodup_map_of_inj _ List.nodup_range (fun x y h => by omega)).filter _
        let pairs : List (Prod Nat Nat) :=
          SM.elems.flatMap (fun x => (List.range (b * k + 1)).map (fun j => (x, j)))
        have hpairs_len : pairs.length = SM.card * (b * k + 1) := by
          have h := length_flatMap_eq SM.elems
            (fun x => (List.range (b * k + 1)).map (fun j => (x, j))) (b * k + 1)
            (fun _ _ => by simp)
          exact h
        have hu_le : uSteps.length <= pairs.length := by
          let keyOf (t : Nat) : Prod Nat Nat :=
            if ht : t < trace.length then
              let q := trace[t]'ht
              (q.val, wfWriteCount hb0 trace q t - wfWriteCount hb0 trace q a)
            else (0, 0)
          apply nodup_card_le_of_inj keyOf hu_nd
          . intro t ht
            have hmem := List.mem_filter.mp ht
            have hrange := List.mem_map.mp hmem.1
            cases hrange with | intro i hi =>
              have ha_t : a <= t := by
                have h0 := (hseg_spec (Fin.mk 0 (Nat.zero_lt_succ M))).1; omega
              have his := hmem.2
              unfold isU at his
              split at his
              . next ht_lt =>
                dsimp only at his
                cases hcont : SM.contains (trace[t]'ht_lt).val with
                | true =>
                  rw [hcont] at his; simp only [ite_true] at his
                  cases hstq : (wfAtomCfgAt hb0 trace t).proc (trace[t]'ht_lt) with
                  | poisedWrite V rq =>
                    rw [hstq] at his
                    have hVle : V.card <= k := of_decide_eq_true his
                    have hwq : IsWFAtomWrite hb0 trace t (trace[t]'ht_lt) rq V :=
                      IsWFAtomWrite.mk ht_lt rfl hstq
                    have hwc_lt : wfWriteCount hb0 trace (trace[t]'ht_lt) t <
                        wfWriteCount hb0 trace (trace[t]'ht_lt) a + (b * k + 1) := by
                      by_cases hge : wfWriteCount hb0 trace (trace[t]'ht_lt) a + (b * k + 1) <=
                          wfWriteCount hb0 trace (trace[t]'ht_lt) t
                      . have hbig := lemma_5_8_bk2_write hb trace hcomp hwq hge; omega
                      . omega
                    have hwc_ge : wfWriteCount hb0 trace (trace[t]'ht_lt) a <=
                        wfWriteCount hb0 trace (trace[t]'ht_lt) t :=
                      wfWriteCount_mono hb0 trace (trace[t]'ht_lt) ha_t
                    dsimp only [keyOf]; simp only [ht_lt, dite_true]
                    rw [List.mem_flatMap]
                    refine Exists.intro (trace[t]'ht_lt).val
                      (And.intro ((NatSet.contains_eq_true (trace[t]'ht_lt).val SM).mp hcont) ?_)
                    rw [List.mem_map]
                    exact Exists.intro (wfWriteCount hb0 trace (trace[t]'ht_lt) t -
                        wfWriteCount hb0 trace (trace[t]'ht_lt) a)
                      (And.intro (List.mem_range.mpr (by omega)) rfl)
                  | idle => rw [hstq] at his; cases his
                  | poisedScan _ _ => rw [hstq] at his; cases his
                  | done _ _ => rw [hstq] at his; cases his
                | false =>
                  rw [hcont] at his; simp only [Bool.false_eq_true, ite_false] at his
              . cases his
          . intro t1 t2 ht1 ht2 hkeq
            have h1 := List.mem_filter.mp ht1; have h2 := List.mem_filter.mp ht2
            have ha1 : a <= t1 := by
              cases List.mem_map.mp h1.1 with | intro i hi =>
                have h0 := (hseg_spec (Fin.mk 0 (Nat.zero_lt_succ M))).1; omega
            have ha2 : a <= t2 := by
              cases List.mem_map.mp h2.1 with | intro i hi =>
                have h0 := (hseg_spec (Fin.mk 0 (Nat.zero_lt_succ M))).1; omega
            have his1 := h1.2; have his2 := h2.2
            unfold isU at his1 his2
            split at his1
            . next hlt1 =>
              split at his2
              . next hlt2 =>
                dsimp only [keyOf] at hkeq; simp only [hlt1, hlt2, dite_true] at hkeq
                have hqeq : trace[t1]'hlt1 = trace[t2]'hlt2 := Fin.ext (congrArg Prod.fst hkeq)
                have hceq : wfWriteCount hb0 trace (trace[t1]'hlt1) t1 -
                    wfWriteCount hb0 trace (trace[t1]'hlt1) a =
                    wfWriteCount hb0 trace (trace[t2]'hlt2) t2 -
                    wfWriteCount hb0 trace (trace[t2]'hlt2) a := congrArg Prod.snd hkeq
                rw [<- hqeq] at hceq
                have hge1 := wfWriteCount_mono hb0 trace (trace[t1]'hlt1) ha1
                have hge2 := wfWriteCount_mono hb0 trace (trace[t1]'hlt1) ha2
                have hwc_eq : wfWriteCount hb0 trace (trace[t1]'hlt1) t1 =
                    wfWriteCount hb0 trace (trace[t1]'hlt1) t2 := by omega
                have hget_w : forall t (hlt : t < trace.length), isU t = true ->
                    Exists fun rq => Exists fun Vq =>
                      IsWFAtomWrite hb0 trace t (trace[t]'hlt) rq Vq := by
                  intro t hlt his
                  unfold isU at his; simp only [hlt, dite_true] at his
                  split at his
                  . cases hstq : (wfAtomCfgAt hb0 trace t).proc (trace[t]'hlt) with
                    | poisedWrite Vq rq => exact Exists.intro rq (Exists.intro Vq (IsWFAtomWrite.mk hlt rfl hstq))
                    | idle => rw [hstq] at his; cases his
                    | poisedScan _ _ => rw [hstq] at his; cases his
                    | done _ _ => rw [hstq] at his; cases his
                  . cases his
                cases hget_w t1 hlt1 h1.2 with | intro r1 hr1 => cases hr1 with | intro V1 hw1 =>
                  cases hget_w t2 hlt2 h2.2 with | intro r2 hr2 => cases hr2 with | intro V2 hw2 =>
                    rw [<- hqeq] at hw2
                    by_cases heq12 : t1 = t2
                    . exact heq12
                    . exfalso
                      by_cases h12 : t1 < t2
                      . have hinc := wfWriteCount_of_write hb0 trace hw1
                        have hm := wfWriteCount_mono hb0 trace (trace[t1]'hlt1) (by omega : t1 + 1 <= t2)
                        omega
                      . have hinc := wfWriteCount_of_write hb0 trace hw2
                        have hm := wfWriteCount_mono hb0 trace (trace[t1]'hlt1) (by omega : t2 + 1 <= t1)
                        omega
              . cases his2
            . cases his1
        have hsm_le : SM.card * (b * k + 1) <= (b - 1) * (b * k + 1) :=
          Nat.mul_le_mul_right _ (by omega : SM.card <= b - 1)
        omega

/-- Exact wait-free per-process write bound `sum_{k=0}^{b-1} stepWriteBudget b k` (Lemma 5.11). -/
def totalWriteBound (b : Nat) : Nat :=
  ((List.range b).map (stepWriteBudget b)).sum

/-- Lemma 5.11 (`lem:allWrites`): in any execution of Algorithm 1 (`b >= 2`), no process performs
more than `totalWriteBound b` writes. -/
theorem lemma_5_11_all_writes {n b : Nat} (hb : 2 <= b) (trace : List (Fin n)) (p : Fin n) :
    wfWriteCount (by omega : 0 < b) trace p trace.length <= totalWriteBound b := by
  have hb0 : 0 < b := by omega
  by_cases hle : wfWriteCount hb0 trace p trace.length <= totalWriteBound b
  . exact hle
  . exfalso
    have hgt : totalWriteBound b < wfWriteCount hb0 trace p trace.length := by omega
    have hreach : forall k : Nat, k <= b ->
        Exists fun a => a <= trace.length /\
          wfWriteCount hb0 trace p a <= ((List.range k).map (stepWriteBudget b)).sum /\
          IsKComplete hb0 trace a k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Exists.intro 0 (And.intro (Nat.zero_le _) (And.intro (Nat.le_refl 0)
          (Exists.intro [] (And.intro List.nodup_nil (And.intro rfl (fun _ h => by cases h))))))
      | succ k' ih =>
        intro hk
        cases ih (by omega) with | intro a ha =>
          have hsum_le : ((List.range (k' + 1)).map (stepWriteBudget b)).sum <= totalWriteBound b := by
            unfold totalWriteBound
            have hpre : List.range (k' + 1) <+: List.range b := by
              have hsplit : b = (k' + 1) + (b - (k' + 1)) := by omega
              have haux : forall x y : Nat,
                  List.range (x + y) = List.range x ++ (List.range y).map (fun i => i + x) := by
                intro x y
                induction y with
                | zero => simp
                | succ y' ihy =>
                  rw [<- Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
                    List.map_singleton, <- List.append_assoc, ihy]
                  rw [Nat.add_comm y' x]
              refine Exists.intro ((List.range (b - (k' + 1))).map (fun i => i + (k' + 1))) ?_
              conv => rhs; rw [hsplit]
              exact (haux (k' + 1) (b - (k' + 1))).symm
            cases hpre with | intro rest hrest =>
              rw [<- hrest, List.map_append, List.sum_append]; omega
          have hstep_sum : ((List.range (k' + 1)).map (stepWriteBudget b)).sum =
              ((List.range k').map (stepWriteBudget b)).sum + stepWriteBudget b k' := by
            rw [List.range_succ, List.map_append, List.sum_append]; simp
          have hcnt : wfWriteCount hb0 trace p a + stepWriteBudget b k' <
              wfWriteCount hb0 trace p trace.length := by omega
          cases lemma_5_10_k_to_k_succ hb trace (by omega) ha.2.2 hcnt with
          | intro e he =>
            exact Exists.intro e (And.intro he.2.1 (And.intro (by omega) he.2.2.2))
    cases hreach b (Nat.le_refl b) with | intro ab hab =>
      cases hab.2.2 with | intro R' hR =>
        cases R' with
        | nil => simp at hR; omega
        | cons r0 _ =>
          have hge := hR.2.2 r0 List.mem_cons_self
          have hlt := (wfAtom_invariants hb trace ab hab.1).2.1 r0
          omega

/-- Explicit `O(b^4 log b)` elementary upper bound on `totalWriteBound b` in pure `Nat` (`2 <= b`):
`totalWriteBound b <= 2 * b ^ 4 * (Nat.log2 b + 1)`. -/
theorem totalWriteBound_le_log2 (b : Nat) (hb : 2 <= b) :
    totalWriteBound b <= 2 * b ^ 4 * (Nat.log2 b + 1) := by
  have hterm : forall k : Nat, k < b ->
      stepWriteBudget b k <= b ^ 3 + b * (b ^ 3 / (b - k)) := by
    intro k hk
    unfold stepWriteBudget
    have hk1 : k <= b - 1 := by omega
    have hbk : b * k + 1 <= b * (b - 1) + 1 := by
      have hm := Nat.mul_le_mul_left b hk1; omega
    have hbb1 : b * (b - 1) + 1 <= b * b := by
      have h1 : b * (b - 1) + b = b * b := by
        rw [<- Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 <= b)]
      omega
    have hnum : (b - 1) * (b * k + 1) <= b ^ 3 := by
      have h1 : (b - 1) * (b * k + 1) <= (b - 1) * (b * b) := Nat.mul_le_mul_left _ (Nat.le_trans hbk hbb1)
      have h2 : (b - 1) * (b * b) <= b * (b * b) := Nat.mul_le_mul_right _ (by omega)
      have h3 : b * (b * b) = b ^ 3 := by simp [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdiv : ((b - 1) * (b * k + 1)) / (b - k) <= b ^ 3 / (b - k) :=
      Nat.div_le_div_right hnum
    have hlin : b * k + 1 + b <= b ^ 3 := by
      have h1 : b * k + 1 + b <= b * b + b := by omega
      have h2 : b * b + b <= 2 * (b * b) := by
        have : b <= b * b := Nat.le_mul_of_pos_left b (by omega); omega
      have h3 : 2 * (b * b) <= b * (b * b) := Nat.mul_le_mul_right _ hb
      have h4 : b * (b * b) = b ^ 3 := by simp [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_le_mul_left b hdiv
    omega
  have hsum_le : forall (xs : List Nat) (f g : Nat -> Nat),
      (forall x, Membership.mem xs x -> f x <= g x) ->
      (xs.map f).sum <= (xs.map g).sum := by
    intro xs f g hle
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hle a List.mem_cons_self
      have hr := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
      omega
  have h1 := hsum_le (List.range b) (stepWriteBudget b) (fun k => b ^ 3 + b * (b ^ 3 / (b - k)))
    (fun k hk => hterm k (List.mem_range.mp hk))
  have hsplit_sum : forall (xs : List Nat) (f g : Nat -> Nat),
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hsplit_sum] at h1
  have hconst : ((List.range b).map (fun _ => b ^ 3)).sum = b ^ 4 := by
    have haux : forall m c : Nat, ((List.range m).map (fun _ => c)).sum = m * c := by
      intro m c
      induction m with
      | zero => simp
      | succ m' ihm =>
        rw [List.range_succ, List.map_append, List.sum_append, ihm, List.map_singleton,
          List.sum_singleton, Nat.add_mul, Nat.one_mul]
    rw [haux b (b ^ 3)]
    simp [Nat.pow_succ, Nat.mul_comm]
  have hmul_sum : forall (xs : List Nat) (c : Nat) (f : Nat -> Nat),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro xs c f
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hrev_eq : ((List.range b).map (fun k => b ^ 3 / (b - k))).sum =
      ((List.range b).map (fun j => b ^ 3 / (j + 1))).sum := by
    have hrev_range : (List.range b).reverse.map (fun k => b ^ 3 / (b - k)) =
        (List.range b).map (fun j => b ^ 3 / (j + 1)) := by
      apply List.ext_getElem
      . simp
      . intro i h1' h2'
        simp only [List.length_map, List.length_range] at h2'
        simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
        congr 1; omega
    rw [<- hrev_range, List.map_reverse, List.sum_reverse]
  rw [hconst, hmul_sum, hrev_eq] at h1
  have hharm := sum_div_le_log2 (b ^ 3) b
  have hbmul : b * ((List.range b).map (fun j => b ^ 3 / (j + 1))).sum <=
      b * (b ^ 3 * (Nat.log2 b + 1)) := Nat.mul_le_mul_left b hharm
  have hb4 : b * (b ^ 3 * (Nat.log2 b + 1)) = b ^ 4 * (Nat.log2 b + 1) := by
    rw [<- Nat.mul_assoc]; congr 1; simp [Nat.pow_succ, Nat.mul_comm]
  have hlog_pos : 1 <= Nat.log2 b + 1 := by omega
  have hb4_le : b ^ 4 <= b ^ 4 * (Nat.log2 b + 1) := Nat.le_mul_of_pos_right _ hlog_pos
  have h2mul : 2 * b ^ 4 * (Nat.log2 b + 1) = b ^ 4 * (Nat.log2 b + 1) + b ^ 4 * (Nat.log2 b + 1) := by
    rw [Nat.two_mul, Nat.add_mul]
  unfold totalWriteBound; omega

end PNP.HelmiHW16WaitFreeAtomicCore
