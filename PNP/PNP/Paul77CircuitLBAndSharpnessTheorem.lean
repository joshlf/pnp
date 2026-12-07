/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Paul77StorageAccessAndGateElimCore

/-!
# Paul (1977) Full-Basis `2.5n - O(log n)` Circuit Lower Bound & Sharpness

This module completes the full binary basis (`B_2`) `2.5n - O(log n)` circuit lower bound of
Wolfgang J. Paul (1977), *"A `2.5n`-Lower Bound on the Combinational Complexity of Boolean
Functions"*, *SIAM Journal on Computing* **6**(3):427–443 (`doi:10.1137/0206030`):

- **Section 1 (Pillar 2 & Terminal `S₂` Global Counting):** Proves vertex-disjointness of
  first-split paths (`firstSplitPath_disjoint`), no cross-feed from split gates to first `AND`
  gates (`no_split_to_first`), and the exact global `2.5|S| - 1` bound when every variable has
  degree `1` into an `AND`-type gate (`terminal_s2_count`).
- **Section 2 (Main Gate-Elimination Induction):** Combines the local degree/gate-type reductions
  (degree `≥ 3`, degree `2` with `AND`, degree `1` `XOR` push-up, degree `2` `XOR` push-up, and
  degree `1` `AND` split/chain) with `terminal_s2_count` to prove
  `paul77_active_gate_lower_bound : 5 * S.length ≤ 2 * activeGateCount C S + 10`.
- **Section 3 (Flagship Lower Bounds, Explicit Linear Upper Bound & Sharpness):** Establishes
  `paul77_exact_2_5m_lower_bound`, `paul77_2_5n_minus_o_n_lower_bound`, explicit linear-size `B_2`
  circuits `paulFnCircuit k` (`size = 9 * 2^k - 1`), the `(n - 1)`-gate `B_2` `parity` sharpness
  contrast, and executable `decide` witnesses.
-/

namespace PNP.Paul77

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Pillar 2 (Disjoint First-Split Paths, No Cross-Feed & `S₂` Counting) -/

/-- Helper: `OracleCircuit.lookup (setBit z i b) r` using an explicit length equality `z.length = N`. -/
theorem lookup_setBit_of_len (z : Word) (i r N : Nat) (b : Bool)
    (hz : z.length = N) (hr : r < N) :
    OracleCircuit.lookup (setBit z i b) r = if r = i then b else OracleCircuit.lookup z r :=
  lookup_setBit (by omega) b

/-- Helper: if `l.head? = some x`, then `x ∈ l`. -/
theorem mem_of_head?_eq_some {α : Type} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => cases h
  | cons a as => injection h with h'; subst h'; exact List.mem_cons_self

/-- Helper: `getLastD` on a nonempty list agrees with `getLast`. -/
theorem getLastD_eq_getLast {α : Type} {l : List α} (hne : l ≠ []) (d : α) :
    l.getLastD d = l.getLast hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as => simp [List.getLastD]

/-- Wrapper specification of `firstSplitPath C g` in terms of `firstSplitPath` directly. -/
theorem firstSplitPath_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {g : Nat} (hg : g < C.gates.length) :
    let P := firstSplitPath C g
    P ≠ [] ∧ P.head? = some g ∧ P.Pairwise (· < ·) ∧
    (∀ v ∈ P, v < C.gates.length) ∧
    (∀ t (ht : t + 1 < P.length),
      wireUses C (C.varCount + P[t]'(by omega)) = 1 ∧
      (∀ neg, C.out ≠ .wire (C.varCount + P[t]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + P[t]'(by omega)) = [P[t + 1]'ht]) ∧
    (let s := P.getLastD g
     2 ≤ wireUses C (C.varCount + s) ∨ ∃ neg, C.out = .wire (C.varCount + s) neg) :=
  firstSplitPathFuel_spec hwf hred C.gates.length g hg (by omega)

/-- Helper: if `P.head? = some x` and `0 < P.length`, then `P[0] = x`. -/
theorem getElem_zero_of_head?_eq_some {α : Type} {P : List α} {x : α}
    (hhd : P.head? = some x) (hpos : 0 < P.length) : P[0]'hpos = x := by
  have hget : P[0]? = some (P[0]'hpos) := List.getElem?_eq_getElem hpos
  rw [← List.head?_eq_getElem?, hhd] at hget
  exact (Option.some.inj hget).symm

/-- Helper: if `j, k ∈ S` with `j ≠ k`, then `2 ≤ S.length`. -/
theorem two_le_length_of_two_mem {α : Type} {S : List α} {j k : α}
    (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) : 2 ≤ S.length := by
  cases hS : S with
  | nil => rw [hS] at hj; cases hj
  | cons a as =>
      cases has : as with
      | nil =>
          rw [hS, has] at hj hk
          have h1 : j = a := List.mem_singleton.mp hj
          have h2 : k = a := List.mem_singleton.mp hk
          exact absurd (h1.trans h2.symm) hjk
      | cons _ _ => simp

/-- **Pillar 2a (Vertex-Disjoint First-Split Paths):** Under `HasPaulProps`, any two distinct
degree-1 variables `j ≠ k ∈ S` have vertex-disjoint first-split paths `P_j ∩ P_k = ∅`, because
a minimal intersection gate `u` would act as a single-wire bottleneck simultaneously realizing
both `x_j ∧ x_k` and `x_j ⊕ x_k`, contradicting `b2Op_no_and_xor_bottleneck`. -/
theorem firstSplitPath_disjoint {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    {j k g_j g_k : Nat} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k)
    (hgj : g_j < C.gates.length) (hgk : g_k < C.gates.length)
    (hrj : wireRefGates C j = [g_j]) (hrk : wireRefGates C k = [g_k]) :
    ∀ u, u ∈ firstSplitPath C g_j → u ∉ firstSplitPath C g_k := by
  let P₁ := firstSplitPath C g_j
  let P₂ := firstSplitPath C g_k
  obtain ⟨hne₁, hhd₁, hpw₁, hlt₁, hadj₁, _⟩ := firstSplitPath_spec hwf hred hgj
  obtain ⟨hne₂, hhd₂, hpw₂, hlt₂, hadj₂, _⟩ := firstSplitPath_spec hwf hred hgk
  change P₁ ≠ [] at hne₁; change P₁.head? = some g_j at hhd₁; change P₁.Pairwise (· < ·) at hpw₁
  change ∀ v ∈ P₁, v < C.gates.length at hlt₁
  change ∀ t (ht : t + 1 < P₁.length),
    wireUses C (C.varCount + P₁[t]'(by omega)) = 1 ∧
    (∀ neg, C.out ≠ .wire (C.varCount + P₁[t]'(by omega)) neg) ∧
    wireRefGates C (C.varCount + P₁[t]'(by omega)) = [P₁[t + 1]'ht] at hadj₁
  change P₂ ≠ [] at hne₂; change P₂.head? = some g_k at hhd₂; change P₂.Pairwise (· < ·) at hpw₂
  change ∀ v ∈ P₂, v < C.gates.length at hlt₂
  change ∀ t (ht : t + 1 < P₂.length),
    wireUses C (C.varCount + P₂[t]'(by omega)) = 1 ∧
    (∀ neg, C.out ≠ .wire (C.varCount + P₂[t]'(by omega)) neg) ∧
    wireRefGates C (C.varCount + P₂[t]'(by omega)) = [P₂[t + 1]'ht] at hadj₂
  have hjN : j < C.varCount := hp.2.1 j hj
  have hkN : k < C.varCount := hp.2.1 k hk
  have hge2 : 2 ≤ S.length := two_le_length_of_two_mem hj hk hjk
  have hout_j : ∀ neg, C.out ≠ .wire j neg := hasPaulProps_out_ne_input hp hge2 hjN
  have hout_k : ∀ neg, C.out ≠ .wire k neg := hasPaulProps_out_ne_input hp hge2 hkN
  have hhd1_0 : P₁[0]'(List.length_pos_of_ne_nil hne₁) = g_j :=
    getElem_zero_of_head?_eq_some hhd₁ (List.length_pos_of_ne_nil hne₁)
  have hhd2_0 : P₂[0]'(List.length_pos_of_ne_nil hne₂) = g_k :=
    getElem_zero_of_head?_eq_some hhd₂ (List.length_pos_of_ne_nil hne₂)
  intro u hu1 hu2
  -- Find the earliest index `t₁` in `P₁` whose element also lies in `P₂`.
  have hex : ∃ t₁ : Nat, ∃ ht₁ : t₁ < P₁.length, P₁[t₁]'ht₁ ∈ P₂ := by
    rcases List.mem_iff_getElem.mp hu1 with ⟨t₁, ht₁, rfl⟩; exact ⟨t₁, ht₁, hu2⟩
  have hmin : ∃ t₁ : Nat, ∃ ht₁ : t₁ < P₁.length, P₁[t₁]'ht₁ ∈ P₂ ∧
      ∀ m (hm : m < t₁), P₁[m]'(by omega) ∉ P₂ := by
    rcases hex with ⟨t0, ht0, h0⟩
    induction t0 using Nat.strongRecOn with
    | ind t0 ih =>
        by_cases hprev : ∃ m, ∃ hm : m < t0, P₁[m]'(by omega) ∈ P₂
        · rcases hprev with ⟨m, hmt, hm2⟩; exact ih m hmt (by omega) hm2
        · refine ⟨t0, ht0, h0, fun m hm hm2 => hprev ⟨m, hm, hm2⟩⟩
  rcases hmin with ⟨t₁, ht₁, hu_in2, hmin1⟩
  rcases List.mem_iff_getElem.mp hu_in2 with ⟨t₂, ht₂, hu_eq⟩
  set v := P₁[t₁]'ht₁
  have hv_lt : v < C.gates.length := hlt₁ v (List.getElem_mem ht₁)
  let w₁ : Nat := if ht : t₁ = 0 then j else C.varCount + P₁[t₁ - 1]'(by omega)
  let w₂ : Nat := if ht : t₂ = 0 then k else C.varCount + P₂[t₂ - 1]'(by omega)
  have hw1_reads : (C.gates[v]'hv_lt).lhs = w₁ ∨ (C.gates[v]'hv_lt).rhs = w₁ := by
    dsimp only [w₁]; split
    · next h0 =>
        subst h0; have hv_eq : v = g_j := hhd1_0
        have hm : v ∈ wireRefGates C j := by rw [hrj, hv_eq]; exact List.mem_cons_self
        exact (mem_wireRefGates.mp hm).2
    · next h0 =>
        have hstep := (hadj₁ (t₁ - 1) (by omega)).2.2
        have hm : v ∈ wireRefGates C (C.varCount + P₁[t₁ - 1]'(by omega)) := by
          rw [hstep]; simp [v, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        exact (mem_wireRefGates.mp hm).2
  have hw2_reads : (C.gates[v]'hv_lt).lhs = w₂ ∨ (C.gates[v]'hv_lt).rhs = w₂ := by
    dsimp only [w₂]; split
    · next h0 =>
        subst h0; have hv_eq : v = g_k := by rw [← hu_eq]; exact hhd2_0
        have hm : v ∈ wireRefGates C k := by rw [hrk, hv_eq]; exact List.mem_cons_self
        exact (mem_wireRefGates.mp hm).2
    · next h0 =>
        have hstep := (hadj₂ (t₂ - 1) (by omega)).2.2
        have hm : v ∈ wireRefGates C (C.varCount + P₂[t₂ - 1]'(by omega)) := by
          rw [hstep]; simp [v, ← hu_eq, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        exact (mem_wireRefGates.mp hm).2
  have hw_ne : w₁ ≠ w₂ := by
    dsimp only [w₁, w₂]; split <;> split
    · exact hjk
    · omega
    · omega
    · next h1 h2 =>
        intro hEq
        have hpeq : P₁[t₁ - 1]'(by omega) = P₂[t₂ - 1]'(by omega) := by omega
        exact hmin1 (t₁ - 1) (by omega) (by rw [hpeq]; exact List.getElem_mem _)
  have hw1_lt : w₁ < C.varCount + v := by
    have hwf_v := hwf.2 ⟨v, hv_lt⟩; dsimp only at hwf_v
    rcases hw1_reads with hl | hr <;> omega
  have hw2_lt : w₂ < C.varCount + v := by
    have hwf_v := hwf.2 ⟨v, hv_lt⟩; dsimp only at hwf_v
    rcases hw2_reads with hl | hr <;> omega
  -- `w₁` is independent of `k`, and `w₂` is independent of `j`.
  have hw1_indep_k : ∀ z₁ z₂ : Word,
      (∀ r < C.varCount, r ≠ k → OracleCircuit.lookup z₁ r = OracleCircuit.lookup z₂ r) →
      evalWire C z₁ w₁ = evalWire C z₂ w₁ := by
    intro z₁ z₂ hagr
    refine (path_separates hwf hkN hout_k hne₂ (by rw [hhd2_0]; exact hrk) hpw₂ hlt₂
      (fun t ht => ⟨(hadj₂ t ht).2.1, (hadj₂ t ht).2.2⟩) hagr ht₂).1 w₁ (by rw [hu_eq]; exact hw1_lt) ?_ ?_
    · dsimp only [w₁]; split
      · exact hjk
      · omega
    · intro m hm; dsimp only [w₁]; split
      · omega
      · next h0 =>
          intro hEq
          have hpeq : P₁[t₁ - 1]'(by omega) = P₂[m]'(by omega) := by omega
          exact hmin1 (t₁ - 1) (by omega) (by rw [hpeq]; exact List.getElem_mem _)
  have hw2_indep_j : ∀ z₁ z₂ : Word,
      (∀ r < C.varCount, r ≠ j → OracleCircuit.lookup z₁ r = OracleCircuit.lookup z₂ r) →
      evalWire C z₁ w₂ = evalWire C z₂ w₂ := by
    intro z₁ z₂ hagr
    refine (path_separates hwf hjN hout_j hne₁ (by rw [hhd1_0]; exact hrj) hpw₁ hlt₁
      (fun t ht => ⟨(hadj₁ t ht).2.1, (hadj₁ t ht).2.2⟩) hagr ht₁).1 w₂ hw2_lt ?_ ?_
    · dsimp only [w₂]; split
      · exact Ne.symm hjk
      · omega
    · intro m hm; dsimp only [w₂]; split
      · omega
      · next h0 =>
          intro hEq
          have hpeq : P₁[m]'(by omega) = P₂[t₂ - 1]'(by omega) := by omega
          exact hmin1 m hm (by rw [hpeq]; exact List.getElem_mem _)
  -- Build a helper turning any target binary op `tgt` realized by `HasPaulProps` on `(j, k)` into
  -- `(fL, fR, fOut)` with `fOut (op_v.eval (fL a) (fR b)) = tgt a b` (up to swapping pins).
  have hrealize : ∀ (y : Nat → Bool) (tgt : Bool → Bool → Bool),
      (∀ z : Word, z.length = C.varCount →
        (∀ r < C.varCount, r ≠ j → r ≠ k → OracleCircuit.lookup z r = y r) →
        C.eval z = tgt (OracleCircuit.lookup z j) (OracleCircuit.lookup z k)) →
      ∃ (fL fR fOut : Bool → Bool), ∀ a b : Bool,
        fOut ((C.gates[v]'hv_lt).op.eval (fL a) (fR b)) =
          if (C.gates[v]'hv_lt).lhs = w₁ then tgt a b else tgt b a := by
    intro y tgt hy
    let z0 := mkWord C.varCount y
    let mkZ : Bool → Bool → Word := fun a b => setBit (setBit z0 j a) k b
    have hmkZ_len : ∀ a b, (mkZ a b).length = C.varCount := fun a b => by
      simp [mkZ, z0, mkWord_length]
    have hmkZ_agr : ∀ a b r, r < C.varCount → r ≠ j → r ≠ k →
        OracleCircuit.lookup (mkZ a b) r = y r := by
      intro a b r hr hrj' hrk'
      dsimp only [mkZ, z0]
      rw [lookup_setBit (by simp [mkWord_length]; exact hr), ite_eq_right_iff.mpr (fun h => absurd h hrk'),
        lookup_setBit (by simp [mkWord_length]; exact hr), ite_eq_right_iff.mpr (fun h => absurd h hrj'),
        lookup_mkWord y hr]
    have hmkZ_eval : ∀ a b, C.eval (mkZ a b) = tgt a b := by
      intro a b
      rw [hy (mkZ a b) (hmkZ_len a b) (hmkZ_agr a b)]
      have hjv : OracleCircuit.lookup (mkZ a b) j = a := by
        dsimp only [mkZ, z0]
        rw [lookup_setBit (by simp [mkWord_length]; exact hjN), ite_eq_right_iff.mpr (fun h => absurd h hjk),
          lookup_setBit (by simp [mkWord_length]; exact hjN)]; simp
      have hkv : OracleCircuit.lookup (mkZ a b) k = b := by
        dsimp only [mkZ, z0]; rw [lookup_setBit (by simp [mkWord_length]; exact hkN)]; simp
      rw [hjv, hkv]
    have hw1_fn : ∀ a b, evalWire C (mkZ a b) w₁ = evalWire C (mkZ a false) w₁ := fun a b =>
      hw1_indep_k (mkZ a b) (mkZ a false) fun r hr hrk' => by
        dsimp only [mkZ]
        rw [lookup_setBit_of_len _ k r C.varCount b (by simp [z0, mkWord_length]) hr,
          lookup_setBit_of_len _ k r C.varCount false (by simp [z0, mkWord_length]) hr]
        simp [hrk']
    have hw2_fn : ∀ a b, evalWire C (mkZ a b) w₂ = evalWire C (mkZ false b) w₂ := fun a b =>
      hw2_indep_j (mkZ a b) (mkZ false b) fun r hr hrj' => by
        dsimp only [mkZ]
        rw [lookup_setBit_of_len (setBit z0 j a) k r C.varCount b (by simp [z0, mkWord_length]) hr,
          lookup_setBit_of_len (setBit z0 j false) k r C.varCount b (by simp [z0, mkWord_length]) hr]
        by_cases hrk' : r = k
        · simp [hrk']
        · simp only [hrk', ↓reduceIte]
          rw [lookup_setBit_of_len z0 j r C.varCount a (by simp [z0, mkWord_length]) hr,
            lookup_setBit_of_len z0 j r C.varCount false (by simp [z0, mkWord_length]) hr]
          simp [hrj']
    have hsep_pair : ∀ a₁ b₁ a₂ b₂,
        evalWire C (mkZ a₁ b₁) (C.varCount + v) = evalWire C (mkZ a₂ b₂) (C.varCount + v) →
        tgt a₁ b₁ = tgt a₂ b₂ := by
      intro a₁ b₁ a₂ b₂ heqv
      rw [← hmkZ_eval a₁ b₁, ← hmkZ_eval a₂ b₂]
      exact path_separates_pair hwf hjN hkN hout_j hout_k hne₁ hne₂
        (by rw [hhd1_0]; exact hrj) (by rw [hhd2_0]; exact hrk) hpw₁ hpw₂
        (fun t ht => ⟨(hadj₁ t ht).2.1, (hadj₁ t ht).2.2⟩)
        (fun t ht => ⟨(hadj₂ t ht).2.1, (hadj₂ t ht).2.2⟩)
        ht₁ ht₂ rfl hu_eq
        (fun r hr hrj' hrk' => by rw [hmkZ_agr a₁ b₁ r hr hrj' hrk', hmkZ_agr a₂ b₂ r hr hrj' hrk']) heqv
    let u₁ : Bool → Bool := fun a => evalWire C (mkZ a false) w₁
    let u₂ : Bool → Bool := fun b => evalWire C (mkZ false b) w₂
    let evGate : Bool → Bool → Bool := fun a b => evalWire C (mkZ a b) (C.varCount + v)
    let fOut : Bool → Bool := fun bit =>
      if bit = evGate false false then tgt false false
      else if bit = evGate false true then tgt false true
      else if bit = evGate true false then tgt true false
      else tgt true true
    have hfOut : ∀ a b, fOut (evGate a b) = tgt a b := by
      intro a b; dsimp only [fOut]
      by_cases h1 : evGate a b = evGate false false
      · simp only [h1, ↓reduceIte]; exact (hsep_pair a b false false h1).symm
      · simp only [h1, ↓reduceIte]
        by_cases h2 : evGate a b = evGate false true
        · simp only [h2, ↓reduceIte]; exact (hsep_pair a b false true h2).symm
        · simp only [h2, ↓reduceIte]
          by_cases h3 : evGate a b = evGate true false
          · simp only [h3, ↓reduceIte]; exact (hsep_pair a b true false h3).symm
          · simp only [h3, ↓reduceIte]
            have h4 : evGate a b = evGate true true := by
              cases a <;> cases b <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
            exact (hsep_pair a b true true h4).symm
    by_cases hl : (C.gates[v]'hv_lt).lhs = w₁
    · have hr : (C.gates[v]'hv_lt).rhs = w₂ := by
        rcases hw2_reads with h2l | h2r
        · exact absurd (hl.symm.trans h2l) hw_ne
        · exact h2r
      refine ⟨u₁, u₂, fOut, fun a b => ?_⟩
      simp only [hl, ↓reduceIte]
      have hge : evGate a b = (C.gates[v]'hv_lt).op.eval (u₁ a) (u₂ b) := by
        dsimp only [evGate]; rw [evalWire_gate hwf (mkZ a b) hv_lt, hl, hr, hw1_fn a b, hw2_fn a b]
      rw [← hge]; exact hfOut a b
    · have hr : (C.gates[v]'hv_lt).rhs = w₁ := hw1_reads.resolve_left hl
      have hl2 : (C.gates[v]'hv_lt).lhs = w₂ := by
        rcases hw2_reads with h2l | h2r
        · exact h2l
        · exact absurd (hr.symm.trans h2r) hw_ne
      refine ⟨u₂, u₁, fOut, fun a b => ?_⟩
      simp only [hl, ↓reduceIte]
      have hge : evGate b a = (C.gates[v]'hv_lt).op.eval (u₂ a) (u₁ b) := by
        dsimp only [evGate]; rw [evalWire_gate hwf (mkZ b a) hv_lt, hl2, hr, hw1_fn b a, hw2_fn b a]
      rw [← hge]; exact hfOut b a
  obtain ⟨y_and, hy_and⟩ := hp.2.2.2.1 j hj k hk hjk
  obtain ⟨y_xor, hy_xor⟩ := hp.2.2.2.2 j hj k hk hjk
  obtain ⟨fL1, fR1, fO1, h1⟩ := hrealize y_and (fun a b => a && b) fun z hz hagr =>
    hy_and z hz fun t ht htS => hagr t ht (fun h => htS (h ▸ hj)) (fun h => htS (h ▸ hk))
  obtain ⟨fL2, fR2, fO2, h2⟩ := hrealize y_xor (fun a b => xor a b) fun z hz hagr =>
    hy_xor z hz fun t ht htS => hagr t ht (fun h => htS (h ▸ hj)) (fun h => htS (h ▸ hk))
  have h1' : ∀ a b, fO1 ((C.gates[v]'hv_lt).op.eval (fL1 a) (fR1 b)) = (a && b) := fun a b => by
    have := h1 a b; split at this
    · exact this
    · rw [this, Bool.and_comm]
  have h2' : ∀ a b, fO2 ((C.gates[v]'hv_lt).op.eval (fL2 a) (fR2 b)) = xor a b := fun a b => by
    have := h2 a b; split at this
    · exact this
    · rw [this, Bool.xor_comm]
  exact b2Op_no_and_xor_bottleneck (C.gates[v]'hv_lt).op ⟨⟨fL1, fR1, fO1, h1'⟩, ⟨fL2, fR2, fO2, h2'⟩⟩

/-- **Pillar 2b (No Cross-Feed from Split Gates to First `AND` Gates):** Under `HasPaulProps`,
for any two `S₂` variables `j, k ∈ S`, the split gate `s_j` of `P_j` cannot be an input to the
first `AND`-type gate `g_k` of `k`. -/
theorem no_split_to_first {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    {j k g_j g_k : Nat} (hj : j ∈ S) (hk : k ∈ S)
    (hgj : g_j < C.gates.length) (hgk : g_k < C.gates.length)
    (hrj : wireRefGates C j = [g_j]) (hrk : wireRefGates C k = [g_k])
    (hand_k : (C.gates[g_k]'hgk).op.isAndType = true) :
    let P_j := firstSplitPath C g_j
    let hne_j : P_j ≠ [] := (firstSplitPathFuel_spec hwf hred C.gates.length g_j hgj (by omega)).1
    let s_j := P_j.getLast hne_j
    (C.gates[g_k]'hgk).lhs ≠ C.varCount + s_j ∧ (C.gates[g_k]'hgk).rhs ≠ C.varCount + s_j := by
  intro P_j hne_j s_j
  let P_k := firstSplitPath C g_k
  obtain ⟨_, hhd_j, hpw_j, hlt_j, hadj_j, _⟩ := firstSplitPath_spec hwf hred hgj
  obtain ⟨hne_k, hhd_k, hpw_k, hlt_k, hadj_k, _⟩ := firstSplitPath_spec hwf hred hgk
  change P_j.head? = some g_j at hhd_j; change P_j.Pairwise (· < ·) at hpw_j
  change ∀ v ∈ P_j, v < C.gates.length at hlt_j
  change ∀ t (ht : t + 1 < P_j.length),
    wireUses C (C.varCount + P_j[t]'(by omega)) = 1 ∧
    (∀ neg, C.out ≠ .wire (C.varCount + P_j[t]'(by omega)) neg) ∧
    wireRefGates C (C.varCount + P_j[t]'(by omega)) = [P_j[t + 1]'ht] at hadj_j
  change P_k ≠ [] at hne_k; change P_k.head? = some g_k at hhd_k; change P_k.Pairwise (· < ·) at hpw_k
  change ∀ v ∈ P_k, v < C.gates.length at hlt_k
  change ∀ t (ht : t + 1 < P_k.length),
    wireUses C (C.varCount + P_k[t]'(by omega)) = 1 ∧
    (∀ neg, C.out ≠ .wire (C.varCount + P_k[t]'(by omega)) neg) ∧
    wireRefGates C (C.varCount + P_k[t]'(by omega)) = [P_k[t + 1]'ht] at hadj_k
  have hhd_j0 : P_j[0]'(List.length_pos_of_ne_nil hne_j) = g_j :=
    getElem_zero_of_head?_eq_some hhd_j (List.length_pos_of_ne_nil hne_j)
  have hhd_k0 : P_k[0]'(List.length_pos_of_ne_nil hne_k) = g_k :=
    getElem_zero_of_head?_eq_some hhd_k (List.length_pos_of_ne_nil hne_k)
  have hs_idx : s_j = P_j[P_j.length - 1]'(by have := List.length_pos_of_ne_nil hne_j; omega) :=
    List.getLast_eq_getElem hne_j
  have hgj_le_sj : g_j ≤ s_j := by
    rw [hs_idx]
    conv_lhs => rw [← hhd_j0]
    by_cases h0 : P_j.length - 1 = 0
    · simp [h0]
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw_j 0 (P_j.length - 1) _ _ (by omega))
  suffices hno : ¬ ((C.gates[g_k]'hgk).lhs = C.varCount + s_j ∨ (C.gates[g_k]'hgk).rhs = C.varCount + s_j) by
    exact ⟨fun h => hno (Or.inl h), fun h => hno (Or.inr h)⟩
  intro hreads
  have hsj_lt_gk : s_j < g_k := by
    have hwf_k := hwf.2 ⟨g_k, hgk⟩; dsimp only at hwf_k
    rcases hreads with hl | hr <;> omega
  have hkj : k ≠ j := by
    intro hEq; subst hEq
    have : g_j = g_k := by rw [hrj] at hrk; injection hrk
    omega
  have hjN : j < C.varCount := hp.2.1 j hj
  have hkN : k < C.varCount := hp.2.1 k hk
  have hge2 : 2 ≤ S.length := two_le_length_of_two_mem hk hj hkj
  have hout_j : ∀ neg, C.out ≠ .wire j neg := hasPaulProps_out_ne_input hp hge2 hjN
  have hout_k : ∀ neg, C.out ≠ .wire k neg := hasPaulProps_out_ne_input hp hge2 hkN
  obtain ⟨y, hy⟩ := hp.2.2.2.2 k hk j hj hkj
  let z0 := mkWord C.varCount y
  let mkZ : Bool → Bool → Word := fun a b => setBit (setBit z0 k a) j b
  have hmkZ_eval : ∀ a b, C.eval (mkZ a b) = xor a b := by
    intro a b
    have hlen : (mkZ a b).length = C.varCount := by simp [mkZ, z0, mkWord_length]
    rw [hy (mkZ a b) hlen fun r hr hrS => by
      have hrk' : r ≠ k := fun h => hrS (h ▸ hk)
      have hrj' : r ≠ j := fun h => hrS (h ▸ hj)
      dsimp only [mkZ, z0]
      rw [lookup_setBit (by simp [mkWord_length]; exact hr), ite_eq_right_iff.mpr (fun h => absurd h hrj'),
        lookup_setBit (by simp [mkWord_length]; exact hr), ite_eq_right_iff.mpr (fun h => absurd h hrk'),
        lookup_mkWord y hr]]
    have hkv : OracleCircuit.lookup (mkZ a b) k = a := by
      dsimp only [mkZ, z0]
      rw [lookup_setBit (by simp [mkWord_length]; exact hkN), ite_eq_right_iff.mpr (fun h => absurd h hkj),
        lookup_setBit (by simp [mkWord_length]; exact hkN)]; simp
    have hjv : OracleCircuit.lookup (mkZ a b) j = b := by
      dsimp only [mkZ, z0]; rw [lookup_setBit (by simp [mkWord_length]; exact hjN)]; simp
    rw [hkv, hjv]
  -- `s_j` is independent of `k` (since `s_j < g_k`).
  have hsj_indep_k : ∀ b : Bool,
      evalWire C (mkZ false b) (C.varCount + s_j) = evalWire C (mkZ true b) (C.varCount + s_j) := by
    intro b
    refine (path_separates hwf hkN hout_k hne_k (by rw [hhd_k0]; exact hrk) hpw_k hlt_k
      (fun t ht => ⟨(hadj_k t ht).2.1, (hadj_k t ht).2.2⟩)
      (fun r hr hrk' => by
        dsimp only [mkZ]
        rw [lookup_setBit_of_len (setBit z0 k false) j r C.varCount b (by simp [z0, mkWord_length]) hr,
          lookup_setBit_of_len (setBit z0 k true) j r C.varCount b (by simp [z0, mkWord_length]) hr]
        by_cases hrj' : r = j
        · simp [hrj']
        · simp only [hrj', ↓reduceIte]
          rw [lookup_setBit_of_len z0 k r C.varCount false (by simp [z0, mkWord_length]) hr,
            lookup_setBit_of_len z0 k r C.varCount true (by simp [z0, mkWord_length]) hr]
          simp [hrk'])
      (List.length_pos_of_ne_nil hne_k)).1 (C.varCount + s_j) (by rw [hhd_k0]; omega) (by omega)
      (fun m hm => by omega)
  -- `s_j` MUST flip when `j` flips (else `C.eval` wouldn't depend on `j`).
  have hsj_flips : evalWire C (mkZ false false) (C.varCount + s_j) ≠
      evalWire C (mkZ false true) (C.varCount + s_j) := by
    intro hEq
    have hce := (path_separates hwf hjN hout_j hne_j (by rw [hhd_j0]; exact hrj) hpw_j hlt_j
      (fun t ht => ⟨(hadj_j t ht).2.1, (hadj_j t ht).2.2⟩)
      (z₁ := mkZ false false) (z₂ := mkZ false true)
      (fun r hr hrj' => by
        dsimp only [mkZ]
        rw [lookup_setBit_of_len (setBit z0 k false) j r C.varCount false (by simp [z0, mkWord_length]) hr,
          lookup_setBit_of_len (setBit z0 k false) j r C.varCount true (by simp [z0, mkWord_length]) hr]
        simp [hrj'])
      (by have := List.length_pos_of_ne_nil hne_j; omega : P_j.length - 1 < P_j.length)).2 (by
        rw [← hs_idx]; exact hEq)
    have h1 := hce.2; rw [hmkZ_eval false false, hmkZ_eval false true] at h1; cases h1
  -- Pick `b₀` where `evalWire (mkZ _ b₀) (C.varCount + s_j)` equals the blocking input of `g_k`.
  let blk : Bool := if (C.gates[g_k]'hgk).lhs = C.varCount + s_j
    then (C.gates[g_k]'hgk).op.andFixLeftVal else (C.gates[g_k]'hgk).op.andFixRightVal
  have hex_b : ∃ b₀ : Bool, evalWire C (mkZ false b₀) (C.varCount + s_j) = blk := by
    cases h0 : evalWire C (mkZ false false) (C.varCount + s_j) <;>
      cases h1 : evalWire C (mkZ false true) (C.varCount + s_j) <;> cases blk
    · exact ⟨false, h0⟩
    · exact absurd (h0.trans h1.symm) hsj_flips
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
    · exact ⟨true, h1⟩
    · exact ⟨false, h0⟩
    · exact absurd (h0.trans h1.symm) hsj_flips
    · exact ⟨false, h0⟩
  rcases hex_b with ⟨b₀, hb₀⟩
  have hgk_eq : evalWire C (mkZ false b₀) (C.varCount + g_k) =
      evalWire C (mkZ true b₀) (C.varCount + g_k) := by
    rw [evalWire_gate hwf (mkZ false b₀) hgk, evalWire_gate hwf (mkZ true b₀) hgk]
    rcases hreads with hl | hr
    · have hblk : blk = (C.gates[g_k]'hgk).op.andFixLeftVal := by simp [blk, hl]
      rw [hl, hb₀, ← hsj_indep_k b₀, hb₀, hblk]
      rw [eval_andFixLeftVal hand_k _, eval_andFixLeftVal hand_k _]
    · have hne_l : (C.gates[g_k]'hgk).lhs ≠ C.varCount + s_j := fun hl => (hred g_k hgk).2.1 (hl.trans hr.symm)
      have hblk : blk = (C.gates[g_k]'hgk).op.andFixRightVal := by simp [blk, hne_l]
      rw [hr, hb₀, ← hsj_indep_k b₀, hb₀, hblk]
      rw [eval_andFixRightVal hand_k _, eval_andFixRightVal hand_k _]
  have hce := (path_separates hwf hkN hout_k hne_k (by rw [hhd_k0]; exact hrk) hpw_k hlt_k
    (fun t ht => ⟨(hadj_k t ht).2.1, (hadj_k t ht).2.2⟩)
    (z₁ := mkZ false b₀) (z₂ := mkZ true b₀)
    (fun r hr hrk' => by
      dsimp only [mkZ]
      rw [lookup_setBit_of_len (setBit z0 k false) j r C.varCount b₀ (by simp [z0, mkWord_length]) hr,
        lookup_setBit_of_len (setBit z0 k true) j r C.varCount b₀ (by simp [z0, mkWord_length]) hr]
      by_cases hrj' : r = j
      · simp [hrj']
      · simp only [hrj', ↓reduceIte]
        rw [lookup_setBit_of_len z0 k r C.varCount false (by simp [z0, mkWord_length]) hr,
          lookup_setBit_of_len z0 k r C.varCount true (by simp [z0, mkWord_length]) hr]
        simp [hrk'])
    (List.length_pos_of_ne_nil hne_k)).2 (by rw [hhd_k0]; exact hgk_eq)
  have h1 := hce.2; rw [hmkZ_eval false b₀, hmkZ_eval true b₀] at h1
  cases b₀ <;> cases h1

/-- **Terminal `S₂` Global Counting Bound:** If `C` is `WellFormed`, `Reduced`, satisfies
`HasPaulProps C.varCount S C.eval`, and every variable `j ∈ S` is in `S₂` (unique `AND`-type gate
`g_j` with `wireUses C (C.varCount + g_j) = 1` and `C.out ≠ .wire (C.varCount + g_j) _`), then
`5 * S.length ≤ 2 * activeGateCount C S + 2`. -/
theorem terminal_s2_count {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    (hS2 : ∀ j ∈ S, ∃ g : Nat, ∃ hg : g < C.gates.length,
      wireRefGates C j = [g] ∧
      (C.gates[g]'hg).op.isAndType = true ∧
      wireUses C (C.varCount + g) = 1 ∧
      ∀ neg, C.out ≠ .wire (C.varCount + g) neg) :
    5 * S.length ≤ 2 * activeGateCount C S + 2 := by
  let gOf : Nat → Nat := fun j => (wireRefGates C j).headD 0
  let pOf : Nat → List Nat := fun j => firstSplitPath C (gOf j)
  let sOf : Nat → Nat := fun j => (pOf j).getLastD 0
  have hgOf : ∀ j ∈ S, ∃ hg : gOf j < C.gates.length,
      wireRefGates C j = [gOf j] ∧ (C.gates[gOf j]'hg).op.isAndType = true ∧
      wireUses C (C.varCount + gOf j) = 1 ∧ ∀ neg, C.out ≠ .wire (C.varCount + gOf j) neg := by
    intro j hj; obtain ⟨g, hg, hr, hand, hu1, ho⟩ := hS2 j hj
    have hEq : gOf j = g := by dsimp only [gOf]; rw [hr]; rfl
    rw [hEq]; exact ⟨hg, hr, hand, hu1, ho⟩
  have hpOf_spec : ∀ j ∈ S,
      (pOf j) ≠ [] ∧ (pOf j).head? = some (gOf j) ∧ (pOf j).Pairwise (· < ·) ∧
      (∀ v ∈ pOf j, v < C.gates.length ∧ isActiveWire C S (C.varCount + v) = true) ∧
      2 ≤ (pOf j).length ∧
      gOf j < sOf j ∧ sOf j ∈ pOf j ∧
      (2 ≤ wireUses C (C.varCount + sOf j) ∨ ∃ neg, C.out = .wire (C.varCount + sOf j) neg) := by
    intro j hj
    obtain ⟨hg, hr, _, hu1, ho⟩ := hgOf j hj
    let Pj := pOf j
    obtain ⟨hne, hhd, hpw, hlt, hadj, hlast⟩ := firstSplitPath_spec hwf hred hg
    change Pj ≠ [] at hne; change Pj.head? = some (gOf j) at hhd; change Pj.Pairwise (· < ·) at hpw
    change ∀ v ∈ Pj, v < C.gates.length at hlt
    change ∀ t (ht : t + 1 < Pj.length),
      wireUses C (C.varCount + Pj[t]'(by omega)) = 1 ∧
      (∀ neg, C.out ≠ .wire (C.varCount + Pj[t]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + Pj[t]'(by omega)) = [Pj[t + 1]'ht] at hadj
    change 2 ≤ wireUses C (C.varCount + Pj.getLastD (gOf j)) ∨
      ∃ neg, C.out = .wire (C.varCount + Pj.getLastD (gOf j)) neg at hlast
    have hact_g : isActiveWire C S (C.varCount + gOf j) = true := by
      have hm : gOf j ∈ wireRefGates C j := by rw [hr]; exact List.mem_cons_self
      obtain ⟨_, hreads⟩ := mem_wireRefGates.mp hm
      rw [isActiveWire_gate_nonDegenerate hwf S hg (hred (gOf j) hg).1]
      rcases hreads with hl | hr'
      · rw [hl, isActiveWire_input C S (hp.2.1 j hj)]; simp [hj]
      · rw [hr', isActiveWire_input C S (hp.2.1 j hj)]; simp [hj]
    have hact_all : ∀ t (ht : t < Pj.length),
        isActiveWire C S (C.varCount + Pj[t]'ht) = true := by
      intro t; induction t with
      | zero =>
          intro ht
          have h0 : Pj[0]'ht = gOf j := getElem_zero_of_head?_eq_some hhd ht
          rw [h0]; exact hact_g
      | succ t ih =>
          intro ht
          have hprev : isActiveWire C S (C.varCount + Pj[t]'(by omega)) = true := ih (by omega)
          have hstep := (hadj t ht).2.2
          have hm : Pj[t + 1]'ht ∈ wireRefGates C (C.varCount + Pj[t]'(by omega)) := by
            rw [hstep]; exact List.mem_cons_self
          obtain ⟨hgt, hreads⟩ := mem_wireRefGates.mp hm
          rw [isActiveWire_gate_nonDegenerate hwf S hgt (hred _ hgt).1]
          rcases hreads with hl | hr'
          · rw [hl, hprev]; rfl
          · rw [hr', hprev]; simp
    have hlen2 : 2 ≤ Pj.length := by
      have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + gOf j)
      have hrc1 : gateRefCount C (C.varCount + gOf j) = 1 := by
        cases ho' : C.out with
        | const _ => rw [ho', hu1] at hgt; simp at hgt; omega
        | wire idx neg =>
            have hne_o : idx ≠ C.varCount + gOf j := fun h => ho neg (by rw [ho', h])
            rw [ho', hu1] at hgt; simp [hne_o] at hgt; omega
      have hlen_r : (wireRefGates C (C.varCount + gOf j)).length = 1 := by rw [wireRefGates_length, hrc1]
      cases hrg : wireRefGates C (C.varCount + gOf j) with
      | nil => rw [hrg] at hlen_r; simp at hlen_r
      | cons v vs =>
          cases vs with
          | cons _ _ => rw [hrg] at hlen_r; simp at hlen_r
          | nil =>
              have hcl : 0 < C.gates.length := by omega
              cases hcl_eq : C.gates.length with
              | zero => omega
              | succ m =>
                  dsimp only [Pj, pOf, firstSplitPath]; rw [hcl_eq]; dsimp only [firstSplitPathFuel]
                  simp only [hu1, ↓reduceIte, hrg, List.length_cons]
                  have hne_v : firstSplitPathFuel C v m ≠ [] := firstSplitPathFuel_ne_nil C v m
                  have := List.length_pos_of_ne_nil hne_v; omega
    have hs_eq : sOf j = Pj.getLast hne := getLastD_eq_getLast hne 0
    have hs_eq_d : sOf j = Pj.getLastD (gOf j) :=
      hs_eq.trans (getLastD_eq_getLast hne (gOf j)).symm
    have h0_eq : Pj[0]'(by omega) = gOf j := getElem_zero_of_head?_eq_some hhd (by omega)
    have hgs : gOf j < sOf j := by
      rw [hs_eq, List.getLast_eq_getElem hne, ← h0_eq]
      exact List.pairwise_iff_getElem.mp hpw 0 (Pj.length - 1) (by omega) (by omega) (by omega)
    refine ⟨hne, hhd, hpw, fun v hv => ⟨hlt v hv, by
      rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩; exact hact_all t ht⟩,
      hlen2, hgs, by rw [hs_eq]; exact List.getLast_mem hne, by rw [hs_eq_d]; exact hlast⟩
  -- Define the four disjoint partitions of active gates `G_S`.
  let G_S : List Nat := (List.range C.gates.length).filter fun v => isActiveWire C S (C.varCount + v)
  let P_first : List Nat := S.map gOf
  let P_split : List Nat := S.map sOf
  let inAnyP : Nat → Bool := fun v => S.any fun j => (pOf j).contains v
  let P_mid : List Nat := G_S.filter fun v => inAnyP v && !P_first.contains v && !P_split.contains v
  let Q : List Nat := G_S.filter fun v => !inAnyP v
  have hdisj : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ v, v ∈ pOf j → v ∉ pOf k := by
    intro j hj k hk hjk v hv1 hv2
    obtain ⟨hgj, hrj, _, _, _⟩ := hgOf j hj
    obtain ⟨hgk, hrk, _, _, _⟩ := hgOf k hk
    exact firstSplitPath_disjoint hwf hred hp hj hk hjk hgj hgk hrj hrk v hv1 hv2
  have hgOf_inj : ∀ j ∈ S, ∀ k ∈ S, gOf j = gOf k → j = k := by
    intro j hj k hk hEq
    by_contra hne
    have h1 : gOf j ∈ pOf j := by
      obtain ⟨_, hhd1, _⟩ := hpOf_spec j hj
      exact mem_of_head?_eq_some hhd1
    have h2 : gOf j ∈ pOf k := by
      rw [hEq]; obtain ⟨_, hhd2, _⟩ := hpOf_spec k hk; exact mem_of_head?_eq_some hhd2
    exact hdisj j hj k hk hne (gOf j) h1 h2
  have hsOf_inj : ∀ j ∈ S, ∀ k ∈ S, sOf j = sOf k → j = k := by
    intro j hj k hk hEq
    by_contra hne
    exact hdisj j hj k hk hne (sOf j) (hpOf_spec j hj).2.2.2.2.2.2.1
      (hEq ▸ (hpOf_spec k hk).2.2.2.2.2.2.1)
  have hnd_pf : P_first.Nodup := List.Nodup.map_on (fun a ha b hb hab => hgOf_inj a ha b hb hab) hp.1
  have hnd_ps : P_split.Nodup := List.Nodup.map_on (fun a ha b hb hab => hsOf_inj a ha b hb hab) hp.1
  have hpf_ps_disj : ∀ v, v ∈ P_first → v ∉ P_split := by
    intro v h1 h2
    rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
    rcases List.mem_map.mp h2 with ⟨k, hk, hEq⟩
    by_cases hjk : j = k
    · subst hjk; have := (hpOf_spec j hj).2.2.2.2.2.1; omega
    · exact hdisj j hj k hk hjk (gOf j) (mem_of_head?_eq_some (hpOf_spec j hj).2.1)
        (hEq ▸ (hpOf_spec k hk).2.2.2.2.2.2.1)
  -- `G_S.length = P_first.length + P_split.length + P_mid.length + Q.length = 2 * S.length + P_mid.length + Q.length`.
  have hGS_len : G_S.length = 2 * S.length + P_mid.length + Q.length := by
    have hnd_GS : G_S.Nodup := List.Nodup.filter _ List.nodup_range
    have hpf_in_GS : ∀ v ∈ P_first, v ∈ G_S := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hm := mem_of_head?_eq_some (hpOf_spec j hj).2.1
      have ⟨hlt, hact⟩ := (hpOf_spec j hj).2.2.2.1 (gOf j) hm
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hact⟩
    have hps_in_GS : ∀ v ∈ P_split, v ∈ G_S := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hm := (hpOf_spec j hj).2.2.2.2.2.2.1
      have ⟨hlt, hact⟩ := (hpOf_spec j hj).2.2.2.1 (sOf j) hm
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hact⟩
    let L_all := P_first ++ P_split ++ P_mid ++ Q
    have hnd_mid : P_mid.Nodup := List.Nodup.filter _ hnd_GS
    have hnd_Q : Q.Nodup := List.Nodup.filter _ hnd_GS
    have hpf_inP : ∀ v ∈ P_first, inAnyP v = true := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      exact List.any_eq_true.mpr ⟨j, hj, List.contains_iff_mem.mpr (mem_of_head?_eq_some (hpOf_spec j hj).2.1)⟩
    have hps_inP : ∀ v ∈ P_split, inAnyP v = true := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      exact List.any_eq_true.mpr ⟨j, hj, List.contains_iff_mem.mpr (hpOf_spec j hj).2.2.2.2.2.2.1⟩
    have hnd_all : L_all.Nodup := by
      have h12 : (P_first ++ P_split).Nodup :=
        List.nodup_append.mpr ⟨hnd_pf, hnd_ps, fun a ha b hb hEq => hpf_ps_disj a ha (hEq ▸ hb)⟩
      have h123 : (P_first ++ P_split ++ P_mid).Nodup := List.nodup_append.mpr ⟨h12, hnd_mid, fun a ha b hb hEq => by
        subst hEq; have hb' := (List.mem_filter.mp hb).2
        rcases List.mem_append.mp ha with h1 | h2
        · have hc : P_first.contains a = true := List.contains_iff_mem.mpr h1; rw [hc] at hb'; simp at hb'
        · have hc : P_split.contains a = true := List.contains_iff_mem.mpr h2; rw [hc] at hb'; simp at hb'⟩
      refine List.nodup_append.mpr ⟨h123, hnd_Q, fun a ha b hb hEq => by
        subst hEq; have hna : inAnyP a = false := by
          have := (List.mem_filter.mp hb).2; simp at this; exact this
        rcases List.mem_append.mp ha with h12' | h3
        · rcases List.mem_append.mp h12' with h1 | h2
          · rw [hpf_inP a h1] at hna; cases hna
          · rw [hps_inP a h2] at hna; cases hna
        · have h3' := (List.mem_filter.mp h3).2; rw [hna] at h3'; simp at h3'⟩
    have hmem_all : ∀ v, v ∈ L_all ↔ v ∈ G_S := by
      intro v; constructor
      · intro hv
        rcases List.mem_append.mp hv with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hpf_in_GS v h1
            · exact hps_in_GS v h2
          · exact (List.mem_filter.mp h3).1
        · exact (List.mem_filter.mp h4).1
      · intro hv
        by_cases h1 : v ∈ P_first
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))
        · by_cases h2 : v ∈ P_split
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))
          · cases hi : inAnyP v
            · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hv, by simp [hi]⟩)
            · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hv, ?_⟩))
              simp [hi, h1, h2]
    have hperm : L_all.Perm G_S := (List.perm_ext_iff_of_nodup hnd_all hnd_GS).mpr hmem_all
    have hlen_eq := hperm.length_eq
    dsimp only [L_all] at hlen_eq
    rw [List.length_append, List.length_append, List.length_append, List.length_map, List.length_map] at hlen_eq
    omega
  -- Lower bound on total outgoing uses from `P_split`: `∑_{s ∈ P_split} wireUses C (N + s) ≥ 2 * S.length - 1`.
  let outMatches : Nat → Nat := fun s =>
    match C.out with | .const _ => 0 | .wire idx _ => if idx = C.varCount + s then 1 else 0
  have hout_sum_le : (P_split.map outMatches).sum ≤ 1 := by
    have haux : ∀ (xs : List Nat) (target : Nat), xs.Nodup →
        (xs.map fun s => if target = C.varCount + s then 1 else 0).sum ≤ 1 := by
      intro xs target hnd; induction xs with
      | nil => simp
      | cons x xs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hx, hnd_xs⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases hEq : target = C.varCount + x
          · simp only [hEq, ↓reduceIte]
            have h0 : (xs.map fun s => if C.varCount + x = C.varCount + s then 1 else 0).sum = 0 := by
              apply List.sum_eq_zero; intro y hy
              rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
              have hne : C.varCount + x ≠ C.varCount + s := fun h => by
                have heq : x = s := by omega
                exact hx (heq ▸ hs)
              simp only [hne, ↓reduceIte]
            rw [h0]
          · simp only [hEq, ↓reduceIte, Nat.zero_add]; exact ih hnd_xs
    cases ho : C.out with
    | const _ =>
        have h0 : (P_split.map outMatches).sum = 0 := by
          apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨s, _, rfl⟩; simp [outMatches, ho]
        omega
    | wire idx neg =>
        have hEq : (P_split.map outMatches) = P_split.map fun s => if idx = C.varCount + s then 1 else 0 := by
          congr 1; funext s; simp [outMatches, ho]
        rw [hEq]; exact haux P_split idx hnd_ps
  have huses_lb : 2 * S.length ≤
      (P_split.map fun s => wireUses C (C.varCount + s)).sum + (P_split.map outMatches).sum := by
    have haux : ∀ xs : List Nat, (∀ s ∈ xs, 2 ≤ wireUses C (C.varCount + s) ∨ outMatches s = 1) →
        (∀ s ∈ xs, 1 ≤ wireUses C (C.varCount + s)) →
        2 * xs.length ≤ (xs.map fun s => wireUses C (C.varCount + s)).sum + (xs.map outMatches).sum := by
      intro xs h1 h2; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hrec := ih (fun s hs => h1 s (List.mem_cons_of_mem x hs)) (fun s hs => h2 s (List.mem_cons_of_mem x hs))
          have hx2 := h2 x List.mem_cons_self
          rcases h1 x List.mem_cons_self with hge2 | hom
          · omega
          · omega
    have hlen_ps : P_split.length = S.length := List.length_map _
    rw [← hlen_ps]
    refine haux P_split (fun s hs => ?_) (fun s hs => ?_)
    · rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
      rcases (hpOf_spec j hj).2.2.2.2.2.2.2 with hge2 | ⟨neg, ho⟩
      · exact Or.inl hge2
      · right; simp [outMatches, ho]
    · rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
      have ⟨hlt, _⟩ := (hpOf_spec j hj).2.2.2.1 (sOf j) (hpOf_spec j hj).2.2.2.2.2.2.1
      exact (hred (sOf j) hlt).2.2
  -- Express `∑_{s ∈ P_split} gateRefCount C (N + s)` by summing over all gates `v ∈ G_S`.
  let splitPinsOfGate : Nat → Nat := fun v =>
    match C.gates[v]? with
    | some g =>
        (if P_split.any (fun s => decide (g.lhs = C.varCount + s)) then 1 else 0) +
        (if P_split.any (fun s => decide (g.rhs = C.varCount + s)) then 1 else 0)
    | none => 0
  have huses_eq_pins : (P_split.map fun s => wireUses C (C.varCount + s)).sum =
      (P_split.map fun s => gateRefCount C (C.varCount + s)).sum + (P_split.map outMatches).sum := by
    have haux : ∀ xs : List Nat,
        (xs.map fun s => wireUses C (C.varCount + s)).sum =
        (xs.map fun s => gateRefCount C (C.varCount + s)).sum + (xs.map outMatches).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := wireUses_eq_gateRefCount_add_out hred (C.varCount + x)
          rw [h1, ih]; dsimp only [outMatches]; cases C.out <;> (dsimp only; omega)
    exact haux P_split
  -- Double counting: `∑_{s ∈ P_split} gateRefCount C (N + s) ≤ ∑_{v ∈ G_S} splitPinsOfGate v`.
  have hdouble : (P_split.map fun s => gateRefCount C (C.varCount + s)).sum ≤ (G_S.map splitPinsOfGate).sum := by
    have hpin_eq : ∀ s ∈ P_split, gateRefCount C (C.varCount + s) =
        (G_S.map fun v => match C.gates[v]? with
          | some g => (if g.lhs = C.varCount + s then 1 else 0) + (if g.rhs = C.varCount + s then 1 else 0)
          | none => 0).sum := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
      have ⟨hlt_s, hact_s⟩ := (hpOf_spec j hj).2.2.2.1 (sOf j) (hpOf_spec j hj).2.2.2.2.2.2.1
      rw [← wireRefGates_length]
      have haux : ∀ (xs : List Nat),
          (∀ v ∈ xs, v < C.gates.length) →
          (xs.filter fun v => match C.gates[v]? with
            | some g => decide (g.lhs = C.varCount + sOf j ∨ g.rhs = C.varCount + sOf j)
            | none => false).length =
          (xs.map fun v => match C.gates[v]? with
            | some g => (if g.lhs = C.varCount + sOf j then 1 else 0) + (if g.rhs = C.varCount + sOf j then 1 else 0)
            | none => 0).sum := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons v vs ih =>
            have hv := hxs v List.mem_cons_self
            have hrec := ih fun x hx => hxs x (List.mem_cons_of_mem v hx)
            simp only [List.filter_cons, List.map_cons, List.sum_cons, List.getElem?_eq_getElem hv]
            have hne := (hred v hv).2.1
            by_cases hl : (C.gates[v]'hv).lhs = C.varCount + sOf j <;>
              by_cases hr : (C.gates[v]'hv).rhs = C.varCount + sOf j
            · exact absurd (hl.trans hr.symm) hne
            · simp only [hl, hr, true_or, decide_true, ↓reduceIte, List.length_cons, Nat.add_zero]
              omega
            · simp only [hl, hr, or_true, decide_true, ↓reduceIte, List.length_cons, Nat.zero_add]
              omega
            · simp only [hl, hr, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact hrec
      -- Every gate reading `C.varCount + sOf j` is active, so filtering `List.range` equals filtering `G_S`.
      have hfil_eq : wireRefGates C (C.varCount + sOf j) =
          G_S.filter fun v => match C.gates[v]? with
            | some g => decide (g.lhs = C.varCount + sOf j ∨ g.rhs = C.varCount + sOf j)
            | none => false := by
        dsimp only [wireRefGates, G_S]
        rw [List.filter_filter]
        congr 1; funext v
        cases hv : C.gates[v]? with
        | none => simp
        | some g =>
            by_cases hlt_v : v < C.gates.length
            · have hg_eq : g = C.gates[v]'hlt_v := by
                rw [List.getElem?_eq_getElem hlt_v] at hv; injection hv with h; exact h.symm
              by_cases hr' : g.lhs = C.varCount + sOf j ∨ g.rhs = C.varCount + sOf j
              · have hact_v : isActiveWire C S (C.varCount + v) = true := by
                  rw [isActiveWire_gate_nonDegenerate hwf S hlt_v (hred v hlt_v).1, ← hg_eq]
                  rcases hr' with hl | hr0
                  · rw [hl, hact_s]; rfl
                  · rw [hr0, hact_s]; simp
                simp [hr', hact_v]
              · simp [hr']
            · rw [List.getElem?_eq_none (by omega)] at hv; cases hv
      rw [hfil_eq]
      exact haux G_S fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
    -- Swap sums and bound per-gate pin contribution by `splitPinsOfGate v` (since `P_split.Nodup`).
    have hswap : ∀ (ss vs : List Nat) (f : Nat → Nat → Nat),
        (ss.map fun s => (vs.map fun v => f s v).sum).sum =
        (vs.map fun v => (ss.map fun s => f s v).sum).sum := by
      intro ss vs f; induction ss with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          symm; apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨v, _, rfl⟩; rfl
      | cons s ss ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          clear ih; induction vs with
          | nil => simp
          | cons v vs ihv => simp only [List.map_cons, List.sum_cons]; omega
    have hle_map : (P_split.map fun s => gateRefCount C (C.varCount + s)).sum =
        (P_split.map fun s => (G_S.map fun v => match C.gates[v]? with
          | some g => (if g.lhs = C.varCount + s then 1 else 0) + (if g.rhs = C.varCount + s then 1 else 0)
          | none => 0).sum).sum := by
      congr 1; exact List.map_congr_left hpin_eq
    rw [hle_map, hswap]
    have hsum_le : ∀ (vs : List Nat) (f g : Nat → Nat), (∀ v ∈ vs, f v ≤ g v) →
        (vs.map f).sum ≤ (vs.map g).sum := by
      intro vs f g hfg; induction vs with
      | nil => simp
      | cons v vs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hfg v List.mem_cons_self
          have h2 := ih fun x hx => hfg x (List.mem_cons_of_mem v hx)
          omega
    refine hsum_le G_S _ _ fun v _ => ?_
    dsimp only [splitPinsOfGate]
    cases hg : C.gates[v]? with
    | none =>
        have h0 : (P_split.map fun _ => 0).sum = 0 := by
          apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
        dsimp only; rw [h0]
    | some g =>
        have hpin1 : ∀ (xs : List Nat) (pin : Nat), xs.Nodup →
            (xs.map fun s => if pin = C.varCount + s then 1 else 0).sum ≤
            if xs.any (fun s => decide (pin = C.varCount + s)) then 1 else 0 := by
          intro xs pin hnd; induction xs with
          | nil => simp
          | cons s xs ih =>
              rcases List.nodup_cons.mp hnd with ⟨hs, hnd_xs⟩
              simp only [List.map_cons, List.sum_cons, List.any_cons]
              by_cases hEq : pin = C.varCount + s
              · simp only [hEq, decide_true, Bool.true_or, ↓reduceIte]
                have h0 : (xs.map fun s' => if C.varCount + s = C.varCount + s' then 1 else 0).sum = 0 := by
                  apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨s', hs', rfl⟩
                  have hne : C.varCount + s ≠ C.varCount + s' := fun h => by
                    have heq : s = s' := by omega
                    exact hs (heq ▸ hs')
                  simp only [hne, ↓reduceIte]
                rw [h0]
              · simp only [hEq, decide_false, Bool.false_or, ↓reduceIte, Nat.zero_add]; exact ih hnd_xs
        have hsplit_sum : ∀ (xs : List Nat) (f1 f2 : Nat → Nat),
            (xs.map fun s => f1 s + f2 s).sum = (xs.map f1).sum + (xs.map f2).sum := by
          intro xs f1 f2; induction xs with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
        dsimp only
        rw [hsplit_sum]
        exact Nat.add_le_add (hpin1 P_split g.lhs hnd_ps) (hpin1 P_split g.rhs hnd_ps)
  -- Per-partition pin bounds: `0` on `P_first`, `≤ 1` on `P_split ⊔ P_mid`, `≤ 2` on `Q`!
  have hpins_pf : ∀ v ∈ P_first, splitPinsOfGate v = 0 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨k, hk, rfl⟩
    obtain ⟨hgk, hrk, hand_k, _, _⟩ := hgOf k hk
    dsimp only [splitPinsOfGate]; rw [List.getElem?_eq_getElem hgk]
    have hno_l : P_split.any (fun s => decide ((C.gates[gOf k]'hgk).lhs = C.varCount + s)) = false := by
      cases h : P_split.any (fun s => decide ((C.gates[gOf k]'hgk).lhs = C.varCount + s))
      · rfl
      · rcases List.any_eq_true.mp h with ⟨s, hs, hEq⟩
        rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
        obtain ⟨hgj, hrj, _, _, _⟩ := hgOf j hj
        have hno := no_split_to_first hwf hred hp hj hk hgj hgk hrj hrk hand_k
        have hs_eq : sOf j = (firstSplitPath C (gOf j)).getLast
            (firstSplitPathFuel_spec hwf hred C.gates.length (gOf j) hgj (by omega)).1 :=
          getLastD_eq_getLast _ 0
        rw [hs_eq] at hEq
        exact absurd (of_decide_eq_true hEq) hno.1
    have hno_r : P_split.any (fun s => decide ((C.gates[gOf k]'hgk).rhs = C.varCount + s)) = false := by
      cases h : P_split.any (fun s => decide ((C.gates[gOf k]'hgk).rhs = C.varCount + s))
      · rfl
      · rcases List.any_eq_true.mp h with ⟨s, hs, hEq⟩
        rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
        obtain ⟨hgj, hrj, _, _, _⟩ := hgOf j hj
        have hno := no_split_to_first hwf hred hp hj hk hgj hgk hrj hrk hand_k
        have hs_eq : sOf j = (firstSplitPath C (gOf j)).getLast
            (firstSplitPathFuel_spec hwf hred C.gates.length (gOf j) hgj (by omega)).1 :=
          getLastD_eq_getLast _ 0
        rw [hs_eq] at hEq
        exact absurd (of_decide_eq_true hEq) hno.2
    simp [hno_l, hno_r]
  have hpins_rest : ∀ v ∈ G_S, inAnyP v = true → v ∉ P_first → splitPinsOfGate v ≤ 1 := by
    intro v hv hin hnpf
    rcases List.any_eq_true.mp hin with ⟨k, hk, hmem_k⟩
    let Pk := pOf k
    have hv_pk : v ∈ Pk := List.contains_iff_mem.mp hmem_k
    rcases List.mem_iff_getElem.mp hv_pk with ⟨t, ht, hv_eq⟩
    obtain ⟨hgk, _, _, _, _⟩ := hgOf k hk
    obtain ⟨hne_k, hhd_k, hpw_k, _, hadj_k, _⟩ := firstSplitPath_spec hwf hred hgk
    change Pk ≠ [] at hne_k; change Pk.head? = some (gOf k) at hhd_k; change Pk.Pairwise (· < ·) at hpw_k
    change ∀ t0 (ht0 : t0 + 1 < Pk.length),
      wireUses C (C.varCount + Pk[t0]'(by omega)) = 1 ∧
      (∀ neg, C.out ≠ .wire (C.varCount + Pk[t0]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + Pk[t0]'(by omega)) = [Pk[t0 + 1]'ht0] at hadj_k
    have ht_pos : 0 < t := by
      cases t with
      | zero =>
          have h0 : Pk[0]'ht = gOf k := getElem_zero_of_head?_eq_some hhd_k ht
          exact absurd (List.mem_map.mpr ⟨k, hk, h0.symm.trans hv_eq⟩) hnpf
      | succ _ => omega
    set u := Pk[t - 1]'(by omega)
    have hstep := hadj_k (t - 1) (by omega)
    have hm_v : v ∈ wireRefGates C (C.varCount + u) := by
      rw [hstep.2.2]; simp [← hv_eq, Nat.sub_add_cancel ht_pos]
    obtain ⟨hv_lt, hv_reads⟩ := mem_wireRefGates.mp hm_v
    have hu_not_ps : u ∉ P_split := by
      intro hu_ps
      rcases List.mem_map.mp hu_ps with ⟨j, hj, hEq⟩
      by_cases hjk : j = k
      · subst hjk
        have hs_eq : sOf j = Pk[Pk.length - 1]'(by have := List.length_pos_of_ne_nil hne_k; omega) :=
          (getLastD_eq_getLast hne_k 0).trans (List.getLast_eq_getElem hne_k)
        have hlt_u : u < sOf j := by
          rw [hs_eq]; exact List.pairwise_iff_getElem.mp hpw_k (t - 1) (Pk.length - 1) (by omega) (by omega) (by omega)
        omega
      · exact hdisj j hj k hk hjk u (hEq ▸ (hpOf_spec j hj).2.2.2.2.2.2.1) (List.getElem_mem _)
    have hu_any_false : P_split.any (fun s => decide (C.varCount + u = C.varCount + s)) = false := by
      cases h : P_split.any (fun s => decide (C.varCount + u = C.varCount + s))
      · rfl
      · rcases List.any_eq_true.mp h with ⟨s, hs, hEq⟩
        have : u = s := by have := of_decide_eq_true hEq; omega
        exact absurd (this ▸ hs) hu_not_ps
    dsimp only [splitPinsOfGate]; rw [List.getElem?_eq_getElem hv_lt]; dsimp only
    rcases hv_reads with hl | hr
    · rw [hl, hu_any_false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split <;> omega
    · rw [hr, hu_any_false]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> omega
  have hpins_Q : ∀ v, splitPinsOfGate v ≤ 2 := by
    intro v; dsimp only [splitPinsOfGate]
    cases C.gates[v]? with
    | none => simp
    | some g => dsimp only; split <;> split <;> omega
  -- Sum `splitPinsOfGate` across `G_S` using the 4-way partition.
  have hpins_ub : (G_S.map splitPinsOfGate).sum ≤ S.length + P_mid.length + 2 * Q.length := by
    have haux : ∀ (xs : List Nat),
        (∀ v ∈ xs, v ∈ G_S) →
        (xs.map splitPinsOfGate).sum ≤
          (xs.filter fun v => P_split.contains v).length +
          (xs.filter fun v => inAnyP v && !P_first.contains v && !P_split.contains v).length +
          2 * (xs.filter fun v => !inAnyP v).length := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons v vs ih =>
          have hv := hxs v List.mem_cons_self
          have hrec := ih fun x hx => hxs x (List.mem_cons_of_mem v hx)
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases h1 : v ∈ P_first
          · have hsp0 := hpins_pf v h1
            have hc1 : P_first.contains v = true := List.contains_iff_mem.mpr h1
            have hc2 : P_split.contains v = false := by
              cases h : P_split.contains v <;> [rfl; exact absurd (List.contains_iff_mem.mp h) (hpf_ps_disj v h1)]
            simp only [hsp0, hc1, hc2, Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            cases inAnyP v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, List.length_cons] <;> omega
          · by_cases h2 : v ∈ P_split
            · have hin : inAnyP v = true := by
                rcases List.mem_map.mp h2 with ⟨j, hj, rfl⟩
                exact List.any_eq_true.mpr ⟨j, hj, List.contains_iff_mem.mpr (hpOf_spec j hj).2.2.2.2.2.2.1⟩
              have hsp1 := hpins_rest v hv hin h1
              have hc2 : P_split.contains v = true := List.contains_iff_mem.mpr h2
              simp only [hin, hc2, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.length_cons]; omega
            · cases hin : inAnyP v
              · have hsp2 := hpins_Q v
                have hc2 : P_split.contains v = false := by
                  cases h : P_split.contains v <;> [rfl; exact absurd (List.contains_iff_mem.mp h) h2]
                simp only [hc2, Bool.not_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, List.length_cons]; omega
              · have hsp1 := hpins_rest v hv hin h1
                have hc1 : P_first.contains v = false := by
                  cases h : P_first.contains v <;> [rfl; exact absurd (List.contains_iff_mem.mp h) h1]
                have hc2 : P_split.contains v = false := by
                  cases h : P_split.contains v <;> [rfl; exact absurd (List.contains_iff_mem.mp h) h2]
                simp only [hc1, hc2, Bool.not_true, Bool.not_false, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    have h1 := haux G_S fun _ h => h
    have hps_fil : (G_S.filter fun v => P_split.contains v).length = S.length := by
      have hnd_GS : G_S.Nodup := List.Nodup.filter _ List.nodup_range
      have hnd_f : (G_S.filter fun v => P_split.contains v).Nodup := List.Nodup.filter _ hnd_GS
      have hperm : (G_S.filter fun v => P_split.contains v).Perm P_split :=
        (List.perm_ext_iff_of_nodup hnd_f hnd_ps).mpr fun v => by
          rw [List.mem_filter, List.contains_iff_mem]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rcases List.mem_map.mp h with ⟨j, hj, rfl⟩
          have ⟨hlt, hact⟩ := (hpOf_spec j hj).2.2.2.1 (sOf j) (hpOf_spec j hj).2.2.2.2.2.2.1
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hact⟩
      exact hperm.length_eq.trans (List.length_map _)
    rw [hps_fil] at h1; exact h1
  have hact_eq : activeGateCount C S = G_S.length := rfl
  omega

/-! ## Section 2: Main Gate-Elimination Induction (`5 * |S| ≤ 2 * activeGateCount C S + 10`) -/

/-- Any non-degenerate, non-`AND`-type `B_2` operation is `XOR`-type (`isLinearXor = true`). -/
theorem isLinearXor_of_not_deg_not_and {op : B2Op} (hnd : op.isDegenerate = false)
    (hna : op.isAndType = false) : op.isLinearXor = true := by
  rcases op with ⟨a, b, c, d⟩; revert hnd hna
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A constant `B_2` operation evaluates to `op.f00` on every input pair. -/
theorem eval_of_isConst {op : B2Op} (hc : op.isConst = true) (x y : Bool) :
    op.eval x y = op.f00 := by
  rcases op with ⟨a, b, c, d⟩; revert hc x y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- `B2Op.constOp d` is constant with `f00 = d`. -/
theorem constOp_isConst_and_f00 (d : Bool) :
    (B2Op.constOp d).isConst = true ∧ (B2Op.constOp d).f00 = d := by
  cases d <;> decide

/-- Gate lookup in `substVarByWireKeep C i w sgn`. -/
theorem substVarByWireKeep_getElem (C : B2Circuit) (i w : Nat) (sgn : Bool)
    {t : Nat} (ht : t < C.gates.length) (ht1 : t < (substVarByWireKeep C i w sgn).gates.length) :
    (substVarByWireKeep C i w sgn).gates[t]'ht1 =
      let g0 := C.gates[t]'ht
      let op1 := if decide (g0.lhs = i) && sgn then g0.op.flipLeft else g0.op
      let op2 := if decide (g0.rhs = i) && sgn then op1.flipRight else op1
      ⟨op2, if g0.lhs = i then w else g0.lhs, if g0.rhs = i then w else g0.rhs⟩ := by
  dsimp only [substVarByWireKeep]; exact List.getElem_map _

/-- Gate lookup in `C.restrictVarKeep i b`. -/
theorem restrictVarKeep_getElem (C : B2Circuit) (i : Nat) (b : Bool)
    {t : Nat} (ht : t < C.gates.length) (ht1 : t < (C.restrictVarKeep i b).gates.length) :
    (C.restrictVarKeep i b).gates[t]'ht1 =
      let dummy := if i = 0 then 1 else 0
      let g := C.gates[t]'ht
      if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
      else if g.lhs = i then ⟨g.op.fixLeft b, dummy, g.rhs⟩
      else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, dummy⟩
      else g := by
  dsimp only [B2Circuit.restrictVarKeep]; exact List.getElem_map _

/-- Helper: replacing a gate `k` by a constant gate `.constOp d` never increases `isActiveWire` on
any wire (regardless of whether `k` was active). -/
theorem replaceGateAt_const_isActiveWire_imp {C : B2Circuit} (hwf : C.WellFormed)
    (S : List Nat) {k : Nat} (hk : k < C.gates.length) (d : Bool) (hvc : 0 < C.varCount) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire (replaceGateAt C k ⟨.constOp d, 0, 0⟩) S w = true →
      isActiveWire C S w = true := by
  let gNew : B2Gate := ⟨.constOp d, 0, 0⟩
  have hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k := by
    dsimp only [gNew]; exact ⟨by omega, by omega⟩
  set C' := replaceGateAt C k gNew
  have hwf' : C'.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_set
  intro w; induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw ha'
      by_cases hwn : w < C.varCount
      · rw [isActiveWire_input C' S hwn] at ha'
        rw [isActiveWire_input C S hwn]; exact ha'
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq, ← hvc', isActiveWire_gate hwf' S ht'] at ha'
        by_cases htk : t = k
        · subst htk
          have hget : C'.gates[t]'ht' = gNew := List.getElem_set_self (h := ht')
          rw [hget] at ha'; dsimp only [gNew] at ha'
          cases d <;> simp [B2Op.constOp, B2Op.dependsOnlyRight, B2Op.dependsOnlyLeft] at ha'
        · have hget : C'.gates[t]'ht' = C.gates[t]'ht := List.getElem_set_ne (Ne.symm htk) (hj := ht')
          rw [hget] at ha'
          rw [hw_eq, isActiveWire_gate hwf S ht]
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          rcases Bool.or_eq_true_iff.mp ha' with hl | hr
          · rcases Bool.and_eq_true_iff.mp hl with ⟨hdep, hal⟩
            rw [hdep, ih _ (by omega) (by omega) hal]; rfl
          · rcases Bool.and_eq_true_iff.mp hr with ⟨hdep, har⟩
            rw [hdep, ih _ (by omega) (by omega) har]; simp

/-- Helper: `flipLeft` and `flipRight` preserve `isLinearXor`. -/
theorem flipLeft_isLinearXor {op : B2Op} (h : op.isLinearXor = true) :
    op.flipLeft.isLinearXor = true := by
  rcases op with ⟨a, b, c, d⟩; revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper: `flipRight` preserves `isLinearXor`. -/
theorem flipRight_isLinearXor {op : B2Op} (h : op.isLinearXor = true) :
    op.flipRight.isLinearXor = true := by
  rcases op with ⟨a, b, c, d⟩; revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper: a `B2Circuit` with `HasPaulProps` on `S` (`3 ≤ S.length`) cannot have `C.out = .wire w neg`
when gate `w = C.varCount + g` is forced constant under a `HasPaulProps`-preserving transform. -/
theorem eval_not_const_of_hasPaulProps {C : B2Circuit} {S : List Nat}
    (hp : HasPaulProps C.varCount S C.eval) (hne : S ≠ []) (c : Bool)
    (hconst : ∀ z, z.length = C.varCount → C.eval z = c) : False := by
  cases hS : S with
  | nil => exact hne hS
  | cons a as =>
      have ha : a ∈ S := by rw [hS]; exact List.mem_cons_self
      obtain ⟨z, hz, hdiff⟩ := hasPaulProps_influential hp ha
      have h1 := hconst (setBit z a false) (by simp [hz])
      have h2 := hconst (setBit z a true) (by simp [hz])
      exact hdiff (h1.trans h2.symm)

/-- Shared local analysis of the earliest `XOR`-type gate `g` reading a variable `i ∈ S`
(used identically for both degree-1 `XOR` variables and degree-2 `XOR`-only variables):
either `i` eliminates `≥ 3` active gates (Outcome 1), a local contraction strictly drops
`activeGateCount` on the same `S` (Outcome 2), or `g` has `wireUses = 1` feeding a unique
`XOR`-type consumer `h > g` with other input `u ∉ {i, w}` ready for `bubbleXorPush` (Outcome 3). -/
theorem elimFirstXorGate {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval) (hge3 : 3 ≤ S.length)
    {i g w : Nat} (hi : i ∈ S) (hg : g < C.gates.length)
    (hxor_g : (C.gates[g]'hg).op.isLinearXor = true)
    (hg_pins : ((C.gates[g]'hg).lhs = i ∧ (C.gates[g]'hg).rhs = w) ∨
               ((C.gates[g]'hg).lhs = w ∧ (C.gates[g]'hg).rhs = i))
    (hfirst : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → g ≤ t)
    (hdeg_le2 : wireRefGates C i = [g] ∨
      ∃ g₂ : Nat, ∃ hg₂ : g₂ < C.gates.length, g < g₂ ∧ wireRefGates C i = [g, g₂] ∧
        (C.gates[g₂]'hg₂).op.isLinearXor = true) :
    (∃ C' : B2Circuit, C'.varCount = C.varCount ∧ C'.WellFormed ∧
      HasPaulProps C'.varCount (S.erase i) C'.eval ∧
      activeGateCount C' (S.erase i) + 3 ≤ activeGateCount C S) ∨
    (∃ C' : B2Circuit, C'.varCount = C.varCount ∧ C'.WellFormed ∧
      HasPaulProps C'.varCount S C'.eval ∧
      activeGateCount C' S < activeGateCount C S) ∨
    (∃ h u : Nat, ∃ hh : h < C.gates.length, g < h ∧
      wireUses C (C.varCount + g) = 1 ∧
      (C.gates[h]'hh).op.isLinearXor = true ∧
      (((C.gates[h]'hh).lhs = C.varCount + g ∧ (C.gates[h]'hh).rhs = u) ∨
       ((C.gates[h]'hh).lhs = u ∧ (C.gates[h]'hh).rhs = C.varCount + g)) ∧
      u ≠ i ∧ u ≠ w) := by
  have hiN : i < C.varCount := hp.2.1 i hi
  have hvc_pos : 0 < C.varCount := by omega
  have hwf_g := hwf.2 ⟨g, hg⟩; dsimp only at hwf_g
  have hw_lt : w < C.varCount + g := by rcases hg_pins with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
  have hw_ne_i : w ≠ i := by
    have hne := (hred g hg).2.1
    rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
  have hprec : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → w < C.varCount + t := by
    intro t ht hreads; have := hfirst t ht hreads; omega
  have hact_g : isActiveWire C S (C.varCount + g) = true := by
    rw [isActiveWire_gate_nonDegenerate hwf S hg (hred g hg).1]
    rcases hg_pins with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [hl, isActiveWire_input C S hiN]; simp [hi]
    · rw [hr, isActiveWire_input C S hiN]; simp [hi]
  have hact_cons : ∀ q (hq : q < C.gates.length),
      ((C.gates[q]'hq).lhs = C.varCount + g ∨ (C.gates[q]'hq).rhs = C.varCount + g) →
      isActiveWire C S (C.varCount + q) = true := by
    intro q hq hr
    rw [isActiveWire_gate_nonDegenerate hwf S hq (hred q hq).1]
    rcases hr with hl | hr'
    · rw [hl, hact_g]; rfl
    · rw [hr', hact_g]; simp
  have hsub_er : ∀ x ∈ S.erase i, x ∈ S := fun x hx => List.mem_of_mem_erase hx
  have her_ne : S.erase i ≠ [] := by
    intro h; have hlen := List.length_erase_of_mem hi; rw [h] at hlen; simp at hlen; omega
  -- Helper building the constant-replaced substituted circuit `C_sub sgn` for any polarity `sgn : Bool`.
  have hbuild_sub : ∀ sgn : Bool,
      let d := xor sgn (C.gates[g]'hg).op.f00
      let C₁ := substVarByWireKeep C i w sgn
      let C₂ := replaceGateAt C₁ g ⟨.constOp d, 0, 0⟩
      C₂.varCount = C.varCount ∧ C₂.gates.length = C.gates.length ∧ C₂.WellFormed ∧
      HasPaulProps C₂.varCount (S.erase i) C₂.eval ∧
      (∀ t < C.gates.length, isActiveWire C₂ (S.erase i) (C.varCount + t) = true →
        isActiveWire C S (C.varCount + t) = true) ∧
      (∀ z, z.length = C.varCount → evalWire C₂ z (C.varCount + g) = d) ∧
      (∀ (ht : g < C₂.gates.length), (C₂.gates[g]'ht).op.isConst = true ∧ (C₂.gates[g]'ht).op.f00 = d) ∧
      (∀ t (ht : t < C.gates.length) (ht2 : t < C₂.gates.length), t ≠ g →
        ((C.gates[t]'ht).lhs ≠ i ∧ (C.gates[t]'ht).rhs ≠ i → C₂.gates[t]'ht2 = C.gates[t]'ht) ∧
        (∀ x, x ≠ i → ((C.gates[t]'ht).lhs = x → (C₂.gates[t]'ht2).lhs = x) ∧
                      ((C.gates[t]'ht).rhs = x → (C₂.gates[t]'ht2).rhs = x))) := by
    intro sgn d C₁ C₂
    have hwf1 : C₁.WellFormed := substVarByWireKeep_wellFormed hwf sgn (by omega) hprec
    have hlen1 : C₁.gates.length = C.gates.length := List.length_map _
    have hg1 : g < C₁.gates.length := by omega
    have hgNew_wf : (⟨.constOp d, 0, 0⟩ : B2Gate).lhs < C₁.varCount + g ∧
        (⟨.constOp d, 0, 0⟩ : B2Gate).rhs < C₁.varCount + g :=
      ⟨by change 0 < C.varCount + g; omega, by change 0 < C.varCount + g; omega⟩
    have hwf2 : C₂.WellFormed := replaceGateAt_wellFormed hwf1 hg1 hgNew_wf
    have hlen2 : C₂.gates.length = C.gates.length := by
      dsimp only [C₂, replaceGateAt]; rw [List.length_set, hlen1]
    have hgate_g_eval : ∀ z : Word, z.length = C₁.varCount →
        (⟨.constOp d, 0, 0⟩ : B2Gate).op.eval (evalWire C₁ z 0) (evalWire C₁ z 0) =
        evalWire C₁ z (C₁.varCount + g) := by
      intro z _
      rw [B2Op.eval_constOp, evalWire_gate hwf1 z hg1, substVarByWireKeep_getElem C i w sgn hg hg1]
      dsimp only
      have hxg := eval_of_isLinearXor hxor_g
      rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · cases sgn with
        | false =>
            simp only [hl, hr, hw_ne_i, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hxg]
            have hb : ∀ a c : Bool, xor false c = xor (xor a a) c := by decide
            exact hb _ _
        | true =>
            simp only [hl, hr, hw_ne_i, decide_true, decide_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte, B2Op.eval_flipLeft, hxg]
            have hb : ∀ a c : Bool, xor true c = xor (xor (!a) a) c := by decide
            exact hb _ _
      · cases sgn with
        | false =>
            simp only [hl, hr, hw_ne_i, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hxg]
            have hb : ∀ a c : Bool, xor false c = xor (xor a a) c := by decide
            exact hb _ _
        | true =>
            simp only [hl, hr, hw_ne_i, decide_true, decide_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte, B2Op.eval_flipRight, hxg]
            have hb : ∀ a c : Bool, xor true c = xor (xor a (!a)) c := by decide
            exact hb _ _
    have hp1 : HasPaulProps C₁.varCount (S.erase i) C₁.eval :=
      hasPaulProps_substVarByWireKeep hwf hp hi sgn hw_ne_i (by omega) hprec
    have hp2 : HasPaulProps C₂.varCount (S.erase i) C₂.eval :=
      hasPaulProps_congr hp1 (replaceGateAt_eval hwf1 hg1 hgNew_wf hgate_g_eval)
    have hvc1 : C₁.varCount = C.varCount := rfl
    refine ⟨rfl, hlen2, hwf2, hp2, ?_, ?_, ?_, ?_⟩
    · intro t ht ha2
      have ha1 := replaceGateAt_const_isActiveWire_imp hwf1 (S.erase i) hg1 d hvc_pos
        (C.varCount + t) (by omega) ha2
      exact substVarByWireKeep_isActiveWire_imp hwf hred sgn hiN hi hsub_er (by omega) hprec
        (C.varCount + t) (by omega) ha1
    · intro z _
      change evalWire C₂ z (C₂.varCount + g) = d
      rw [evalWire_gate hwf2 z (by omega)]
      have hg2 : C₂.gates[g]'(by omega) = ⟨.constOp d, 0, 0⟩ := by
        dsimp only [C₂, replaceGateAt]; exact List.getElem_set_self (by rw [List.length_set]; omega)
      rw [hg2]; exact B2Op.eval_constOp _ _ _
    · intro ht
      have hg2 : C₂.gates[g]'ht = ⟨.constOp d, 0, 0⟩ := by
        dsimp only [C₂, replaceGateAt]; exact List.getElem_set_self (by rw [List.length_set]; omega)
      rw [hg2]; exact constOp_isConst_and_f00 d
    · intro t ht ht2 hne_tg
      have ht1 : t < C₁.gates.length := by omega
      have hset : C₂.gates[t]'ht2 = C₁.gates[t]'ht1 := List.getElem_set_ne (Ne.symm hne_tg) (hj := ht2)
      rw [hset, substVarByWireKeep_getElem C i w sgn ht ht1]; dsimp only
      refine ⟨fun ⟨hl, hr⟩ => by simp [hl, hr], fun x hxi => ⟨fun hl => ?_, fun hr => ?_⟩⟩
      · rw [hl]; simp [hxi]
      · rw [hr]; simp [hxi]
  -- Helper: `C.out ≠ .wire (C.varCount + g) neg`.
  have hout_ne_g : ∀ neg, C.out ≠ .wire (C.varCount + g) neg := by
    intro neg ho
    obtain ⟨_, _, _, hp2, _, hev_g, _, _⟩ := hbuild_sub false
    refine eval_not_const_of_hasPaulProps hp2 her_ne (xor (xor false (C.gates[g]'hg).op.f00) neg) fun z hz => ?_
    rw [eval_eq_evalOut_wire]
    have ho2 :
        (replaceGateAt (substVarByWireKeep C i w false) g
          ⟨.constOp (xor false (C.gates[g]'hg).op.f00), 0, 0⟩).out =
        .wire (C.varCount + g) neg := by
      dsimp only [replaceGateAt, substVarByWireKeep]; rw [ho]; dsimp only
      have hne_o : C.varCount + g ≠ i := by omega
      simp [hne_o]
    rw [ho2]; dsimp only; rw [hev_g z hz]
  -- Check whether `g₂` (if present) reads `C.varCount + g`: if so, `g₂` cancels `i` (`Outcome 2`).
  have hcancel_g2 : ∀ g₂ (hg₂ : g₂ < C.gates.length), g < g₂ →
      (C.gates[g₂]'hg₂).op.isLinearXor = true →
      ((C.gates[g₂]'hg₂).lhs = i ∨ (C.gates[g₂]'hg₂).rhs = i) →
      ((C.gates[g₂]'hg₂).lhs = C.varCount + g ∨ (C.gates[g₂]'hg₂).rhs = C.varCount + g) →
      ∃ C' : B2Circuit, C'.varCount = C.varCount ∧ C'.WellFormed ∧
        HasPaulProps C'.varCount S C'.eval ∧ activeGateCount C' S < activeGateCount C S := by
    intro g₂ hg₂ hgg2 hxor2 hr_i hr_g
    have hact2 : isActiveWire C S (C.varCount + g₂) = true := hact_cons g₂ hg₂ hr_g
    let d_tot := xor (C.gates[g]'hg).op.f00 (C.gates[g₂]'hg₂).op.f00
    let gNew : B2Gate := ⟨ofFnOp fun a _ => xor a d_tot, w, 0⟩
    have hgNew_wf : gNew.lhs < C.varCount + g₂ ∧ gNew.rhs < C.varCount + g₂ := by
      dsimp only [gNew]; exact ⟨by omega, by omega⟩
    have hdeg : gNew.op.isDegenerate = true := by dsimp only [gNew]; cases d_tot <;> decide
    have heq : ∀ z, z.length = C.varCount →
        gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) = evalWire C z (C.varCount + g₂) := by
      intro z _; dsimp only [gNew]; rw [ofFnOp_eval, evalWire_gate hwf z hg₂, eval_of_isLinearXor hxor2]
      have hgv := evalWire_gate hwf z hg
      have hxg := eval_of_isLinearXor hxor_g
      have hpin2 : xor (evalWire C z (C.gates[g₂]'hg₂).lhs) (evalWire C z (C.gates[g₂]'hg₂).rhs) =
          xor (evalWire C z i) (evalWire C z (C.varCount + g)) := by
        rcases hr_i with hl | hr <;> rcases hr_g with gl | gr
        · omega
        · rw [hl, gr]
        · rw [hr, gl, Bool.xor_comm]
        · omega
      have hpin1 : xor (evalWire C z (C.gates[g]'hg).lhs) (evalWire C z (C.gates[g]'hg).rhs) =
          xor (evalWire C z i) (evalWire C z w) := by
        rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [hl, hr]
        · rw [hl, hr, Bool.xor_comm]
      rw [hpin2, hgv, hxg, hpin1]
      have hbool : ∀ a b c d : Bool, xor b (xor c d) = xor (xor a (xor (xor a b) c)) d := by decide
      exact hbool _ _ _ _
    obtain ⟨C', hvc', hwf', hev', hlt'⟩ := elimActiveByDegenerateReplace hwf S hg₂ hact2 hgNew_wf hdeg heq
    exact ⟨C', hvc', hwf', by rw [hvc']; exact hasPaulProps_congr hp hev', hlt'⟩
  -- Inspect `wireRefGates C (C.varCount + g)` (nonempty since `wireUses > 0` and `C.out ≠ g`).
  have hgt_g := wireUses_eq_gateRefCount_add_out hred (C.varCount + g)
  have hpos_g := (hred g hg).2.2
  have hrc_g_pos : 0 < (wireRefGates C (C.varCount + g)).length := by
    rw [wireRefGates_length]
    cases ho : C.out with
    | const _ => rw [ho] at hgt_g; simp at hgt_g; omega
    | wire idx neg =>
        have hne_o : idx ≠ C.varCount + g := fun h => hout_ne_g neg (by rw [ho, h])
        rw [ho] at hgt_g; simp [hne_o] at hgt_g; omega
  cases hrg : wireRefGates C (C.varCount + g) with
  | nil => rw [hrg] at hrc_g_pos; simp at hrc_g_pos
  | cons h₁ hs =>
      obtain ⟨hh₁, hr_h1⟩ := mem_wireRefGates.mp (by rw [hrg]; exact List.mem_cons_self)
      have hgh1 : g < h₁ := by
        have hwf_1 := hwf.2 ⟨h₁, hh₁⟩; dsimp only at hwf_1
        rcases hr_h1 with hl | hr <;> omega
      -- First check if `h₁` reads `i` (i.e. `h₁ = g₂`), which immediately cancels `i`!
      by_cases hh1_i : (C.gates[h₁]'hh₁).lhs = i ∨ (C.gates[h₁]'hh₁).rhs = i
      · have hmem_i : h₁ ∈ wireRefGates C i := mem_wireRefGates.mpr ⟨hh₁, hh1_i⟩
        rcases hdeg_le2 with h1 | ⟨g₂, hg₂, _, h2, hxor2⟩
        · rw [h1] at hmem_i; simp at hmem_i; omega
        · rw [h2] at hmem_i; simp at hmem_i
          have heq2 : h₁ = g₂ := hmem_i.resolve_left (by omega)
          subst heq2; exact Or.inr (Or.inl (hcancel_g2 h₁ hh₁ hgh1 hxor2 hh1_i hr_h1))
      · have hh1_ni : (C.gates[h₁]'hh₁).lhs ≠ i ∧ (C.gates[h₁]'hh₁).rhs ≠ i :=
          ⟨fun h => hh1_i (Or.inl h), fun h => hh1_i (Or.inr h)⟩
        cases hs with
        | cons h₂ hs' =>
            -- `gateRefCount C (C.varCount + g) ≥ 2`: two distinct consumers `h₁ < h₂` of `g`!
            obtain ⟨hh₂, hr_h2⟩ := mem_wireRefGates.mp (by rw [hrg]; exact List.mem_cons_of_mem h₁ List.mem_cons_self)
            have hh12 : h₁ < h₂ := by
              have hpw := wireRefGates_pairwise_lt C (C.varCount + g); rw [hrg] at hpw
              exact (List.pairwise_cons.mp hpw).1 h₂ List.mem_cons_self
            by_cases hh2_i : (C.gates[h₂]'hh₂).lhs = i ∨ (C.gates[h₂]'hh₂).rhs = i
            · have hmem_i : h₂ ∈ wireRefGates C i := mem_wireRefGates.mpr ⟨hh₂, hh2_i⟩
              rcases hdeg_le2 with h1 | ⟨g₂, hg₂, _, h2, hxor2⟩
              · rw [h1] at hmem_i; simp at hmem_i; omega
              · rw [h2] at hmem_i; simp at hmem_i
                have heq2 : h₂ = g₂ := hmem_i.resolve_left (by omega)
                subst heq2; exact Or.inr (Or.inl (hcancel_g2 h₂ hh₂ (by omega) hxor2 hh2_i hr_h2))
            · have hh2_ni : (C.gates[h₂]'hh₂).lhs ≠ i ∧ (C.gates[h₂]'hh₂).rhs ≠ i :=
                ⟨fun h => hh2_i (Or.inl h), fun h => hh2_i (Or.inr h)⟩
              obtain ⟨hvc2, hlen2, hwf2, hp2, himp2, _, hconst2, hpres2⟩ := hbuild_sub false
              set C₂ := replaceGateAt (substVarByWireKeep C i w false) g
                ⟨.constOp (xor false (C.gates[g]'hg).op.f00), 0, 0⟩
              have hg2 : g < C₂.gates.length := by omega
              have hh1_2 : h₁ < C₂.gates.length := by omega
              have hh2_2 : h₂ < C₂.gates.length := by omega
              have hget_h1 : C₂.gates[h₁]'hh1_2 = C.gates[h₁]'hh₁ := (hpres2 h₁ hh₁ hh1_2 (by omega)).1 hh1_ni
              have hget_h2 : C₂.gates[h₂]'hh2_2 = C.gates[h₂]'hh₂ := (hpres2 h₂ hh₂ hh2_2 (by omega)).1 hh2_ni
              obtain ⟨C₃, hvc3, hwf3, hev3, hact3⟩ := elimConstAndTwo hwf2 (S.erase i) hg2 hh1_2 hh2_2
                hgh1 (by omega) (by omega) (hconst2 hg2).1 (by rw [hget_h1, hvc2]; exact hr_h1)
                (Or.inl ⟨by omega, by rw [hget_h2, hvc2]; exact hr_h2⟩)
              have hdrop := activeGateCountExcept_drop_of_nodup (C := C) (C' := C₂) (S := S) (S' := S.erase i)
                (excl := [g, h₁, h₂]) hvc2 hlen2 himp2
                (by simp; omega)
                (fun e he => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with heq | heq | heq
                  · rw [heq]; exact ⟨hg, hact_g⟩
                  · rw [heq]; exact ⟨hh₁, hact_cons h₁ hh₁ hr_h1⟩
                  · rw [heq]; exact ⟨hh₂, hact_cons h₂ hh₂ hr_h2⟩)
              simp only [List.length_cons, List.length_nil] at hdrop
              exact Or.inl ⟨C₃, by omega, hwf3, by rw [hvc3]; exact hasPaulProps_congr hp2 hev3, by omega⟩
        | nil =>
            -- `wireUses C (C.varCount + g) = 1` with sole consumer `h₁ > g` (not reading `i`).
            have hu1_g : wireUses C (C.varCount + g) = 1 := by
              have hrc1 : gateRefCount C (C.varCount + g) = 1 := by rw [← wireRefGates_length, hrg]; rfl
              cases ho : C.out with
              | const _ => rw [ho, hrc1] at hgt_g; simp at hgt_g; exact hgt_g
              | wire idx neg =>
                  have hne_o : idx ≠ C.varCount + g := fun h => hout_ne_g neg (by rw [ho, h])
                  rw [ho, hrc1] at hgt_g; simp [hne_o] at hgt_g; exact hgt_g
            cases hand_h1 : (C.gates[h₁]'hh₁).op.isAndType with
            | true =>
                -- `h₁` is `AND`-type: choose `sgn` so `g` outputs `h₁`'s blocking constant, killing `g, h₁, h'`.
                let blk := if (C.gates[h₁]'hh₁).lhs = C.varCount + g
                  then (C.gates[h₁]'hh₁).op.andFixLeftVal else (C.gates[h₁]'hh₁).op.andFixRightVal
                let sgn := xor blk (C.gates[g]'hg).op.f00
                have hd_eq : xor sgn (C.gates[g]'hg).op.f00 = blk := by
                  dsimp only [sgn]; cases blk <;> cases (C.gates[g]'hg).op.f00 <;> decide
                obtain ⟨hvc2, hlen2, hwf2, hp2, himp2, hev_g2, hconst2, hpres2⟩ := hbuild_sub sgn
                set C₂ := replaceGateAt (substVarByWireKeep C i w sgn) g
                  ⟨.constOp (xor sgn (C.gates[g]'hg).op.f00), 0, 0⟩
                have hg2 : g < C₂.gates.length := by omega
                have hh1_2 : h₁ < C₂.gates.length := by omega
                have hget_h1 : C₂.gates[h₁]'hh1_2 = C.gates[h₁]'hh₁ := (hpres2 h₁ hh₁ hh1_2 (by omega)).1 hh1_ni
                have hsub_const : (substWireInGate (C₂.varCount + g) (.const (C₂.gates[g]'hg2).op.f00)
                    (C₂.gates[h₁]'hh1_2)).op.isConst = true := by
                  rw [(hconst2 hg2).2, hd_eq, hget_h1, hvc2]
                  dsimp only [substWireInGate]
                  rcases hr_h1 with hl | hr
                  · have hnr : (C.gates[h₁]'hh₁).rhs ≠ C.varCount + g := fun h => (hred h₁ hh₁).2.1 (hl.trans h.symm)
                    have hblk : blk = (C.gates[h₁]'hh₁).op.andFixLeftVal := by simp [blk, hl]
                    simp only [hl, hnr, and_false, ↓reduceIte, hblk]
                    exact fixLeft_andFixLeftVal_isConst hand_h1
                  · have hnl : (C.gates[h₁]'hh₁).lhs ≠ C.varCount + g := fun h => (hred h₁ hh₁).2.1 (h.trans hr.symm)
                    have hblk : blk = (C.gates[h₁]'hh₁).op.andFixRightVal := by simp [blk, hnl]
                    simp only [hnl, hr, false_and, ↓reduceIte, hblk]
                    exact fixRight_andFixRightVal_isConst hand_h1
                -- `C.out` cannot be `.wire (C.varCount + h₁) neg`, else `C₂.eval` is constant.
                have hout_ne_h1 : ∀ neg, C.out ≠ .wire (C.varCount + h₁) neg := by
                  intro neg ho
                  let d_h1 := if (C.gates[h₁]'hh₁).lhs = C.varCount + g
                    then andBlockOutLeft (C.gates[h₁]'hh₁).op else andBlockOutRight (C.gates[h₁]'hh₁).op
                  refine eval_not_const_of_hasPaulProps hp2 her_ne (xor d_h1 neg) fun z hz => ?_
                  rw [eval_eq_evalOut_wire]
                  have ho2 : C₂.out = .wire (C.varCount + h₁) neg := by
                    dsimp only [C₂, replaceGateAt, substVarByWireKeep]; rw [ho]; dsimp only
                    have : C.varCount + h₁ ≠ i := by omega
                    simp [this]
                  rw [ho2]; dsimp only
                  have hh1_ev : evalWire C₂ z (C.varCount + h₁) = d_h1 := by
                    change evalWire C₂ z (C₂.varCount + h₁) = d_h1
                    rw [evalWire_gate hwf2 z hh1_2, hget_h1]
                    rcases hr_h1 with hl | hr
                    · have hblk : blk = (C.gates[h₁]'hh₁).op.andFixLeftVal := by simp [blk, hl]
                      have hd1 : d_h1 = andBlockOutLeft (C.gates[h₁]'hh₁).op := by simp [d_h1, hl]
                      rw [hl, hev_g2 z hz, hd_eq, hblk, hd1]; exact eval_andFixLeftVal hand_h1 _
                    · have hnl : (C.gates[h₁]'hh₁).lhs ≠ C.varCount + g := fun h => (hred h₁ hh₁).2.1 (h.trans hr.symm)
                      have hblk : blk = (C.gates[h₁]'hh₁).op.andFixRightVal := by simp [blk, hnl]
                      have hd1 : d_h1 = andBlockOutRight (C.gates[h₁]'hh₁).op := by simp [d_h1, hnl]
                      rw [hr, hev_g2 z hz, hd_eq, hblk, hd1]; exact eval_andFixRightVal hand_h1 _
                  rw [hh1_ev]
                -- Hence `h₁` has a consumer gate `h' > h₁` (even if `h' = g₂`, `C₂.gates[h']` still reads `h₁`!).
                have hgt_h1 := wireUses_eq_gateRefCount_add_out hred (C.varCount + h₁)
                have hpos_h1 := (hred h₁ hh₁).2.2
                have hrc_h1_pos : 0 < (wireRefGates C (C.varCount + h₁)).length := by
                  rw [wireRefGates_length]
                  cases ho : C.out with
                  | const _ => rw [ho] at hgt_h1; simp at hgt_h1; omega
                  | wire idx neg =>
                      have hne_o : idx ≠ C.varCount + h₁ := fun h => hout_ne_h1 neg (by rw [ho, h])
                      rw [ho] at hgt_h1; simp [hne_o] at hgt_h1; omega
                cases hrg1 : wireRefGates C (C.varCount + h₁) with
                | nil => rw [hrg1] at hrc_h1_pos; simp at hrc_h1_pos
                | cons h' _ =>
                    obtain ⟨hh', hr_h'⟩ := mem_wireRefGates.mp (by rw [hrg1]; exact List.mem_cons_self)
                    have hh1' : h₁ < h' := by
                      have hwf' := hwf.2 ⟨h', hh'⟩; dsimp only at hwf'
                      rcases hr_h' with hl | hr <;> omega
                    have hh'_2 : h' < C₂.gates.length := by omega
                    have hr_h'_2 : (C₂.gates[h']'hh'_2).lhs = C₂.varCount + h₁ ∨
                        (C₂.gates[h']'hh'_2).rhs = C₂.varCount + h₁ := by
                      rw [hvc2]
                      have hpr := (hpres2 h' hh' hh'_2 (by omega)).2 (C.varCount + h₁) (by omega)
                      rcases hr_h' with hl | hr
                      · exact Or.inl (hpr.1 hl)
                      · exact Or.inr (hpr.2 hr)
                    obtain ⟨C₃, hvc3, hwf3, hev3, hact3⟩ :=
                      elimConstChain3 hwf2 (S.erase i) hgh1 hh1' hh'_2 (hconst2 hg2).1 hsub_const hr_h'_2
                    have hact_h1 : isActiveWire C S (C.varCount + h₁) = true := hact_cons h₁ hh₁ hr_h1
                    have hact_h' : isActiveWire C S (C.varCount + h') = true := by
                      rw [isActiveWire_gate_nonDegenerate hwf S hh' (hred h' hh').1]
                      rcases hr_h' with hl | hr
                      · rw [hl, hact_h1]; rfl
                      · rw [hr, hact_h1]; simp
                    have hdrop := activeGateCountExcept_drop_of_nodup (C := C) (C' := C₂) (S := S) (S' := S.erase i)
                      (excl := [g, h₁, h']) hvc2 hlen2 himp2
                      (by simp; omega)
                      (fun e he => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with rfl | rfl | rfl
                        · exact ⟨hg, hact_g⟩
                        · exact ⟨hh₁, hact_h1⟩
                        · exact ⟨hh', hact_h'⟩)
                    simp only [List.length_cons, List.length_nil] at hdrop
                    exact Or.inl ⟨C₃, by omega, hwf3, by rw [hvc3]; exact hasPaulProps_congr hp2 hev3, by omega⟩
            | false =>
                -- `h₁` is `XOR`-type! Let `u` be its other input (`u ≠ i` since `hh1_ni`).
                have hxor_h1 : (C.gates[h₁]'hh₁).op.isLinearXor = true :=
                  isLinearXor_of_not_deg_not_and (hred h₁ hh₁).1 hand_h1
                let u := if (C.gates[h₁]'hh₁).lhs = C.varCount + g then (C.gates[h₁]'hh₁).rhs else (C.gates[h₁]'hh₁).lhs
                have hh1_pins : ((C.gates[h₁]'hh₁).lhs = C.varCount + g ∧ (C.gates[h₁]'hh₁).rhs = u) ∨
                    ((C.gates[h₁]'hh₁).lhs = u ∧ (C.gates[h₁]'hh₁).rhs = C.varCount + g) := by
                  dsimp only [u]
                  rcases hr_h1 with hl | hr
                  · left; exact ⟨hl, by simp [hl]⟩
                  · have hnl : (C.gates[h₁]'hh₁).lhs ≠ C.varCount + g := fun h => (hred h₁ hh₁).2.1 (h.trans hr.symm)
                    right; exact ⟨by simp [hnl], hr⟩
                have hu_ne_i : u ≠ i := by
                  rcases hh1_pins with ⟨_, hr⟩ | ⟨hl, _⟩
                  · exact hr ▸ hh1_ni.2
                  · exact hl ▸ hh1_ni.1
                by_cases huw : u = w
                · -- `h₁ = XOR(XOR(i, w), w) = i ⊕ d`: replace `h₁` by unary `i` (`Outcome 2`)!
                  subst huw
                  let d_tot := xor (C.gates[g]'hg).op.f00 (C.gates[h₁]'hh₁).op.f00
                  let gNew : B2Gate := ⟨ofFnOp fun a _ => xor a d_tot, i, 0⟩
                  have hgNew_wf : gNew.lhs < C.varCount + h₁ ∧ gNew.rhs < C.varCount + h₁ := by
                    dsimp only [gNew]; exact ⟨by omega, by omega⟩
                  have hdeg : gNew.op.isDegenerate = true := by dsimp only [gNew]; cases d_tot <;> decide
                  have heq : ∀ z, z.length = C.varCount →
                      gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) =
                        evalWire C z (C.varCount + h₁) := by
                    intro z _; dsimp only [gNew]; rw [ofFnOp_eval, evalWire_gate hwf z hh₁, eval_of_isLinearXor hxor_h1]
                    have hgv := evalWire_gate hwf z hg
                    have hxg := eval_of_isLinearXor hxor_g
                    have hpin1 : xor (evalWire C z (C.gates[h₁]'hh₁).lhs) (evalWire C z (C.gates[h₁]'hh₁).rhs) =
                        xor (evalWire C z (C.varCount + g)) (evalWire C z u) := by
                      rcases hh1_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
                      · rw [hl, hr]
                      · rw [hl, hr, Bool.xor_comm]
                    have hpin0 : xor (evalWire C z (C.gates[g]'hg).lhs) (evalWire C z (C.gates[g]'hg).rhs) =
                        xor (evalWire C z i) (evalWire C z u) := by
                      rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
                      · rw [hl, hr]
                      · rw [hl, hr, Bool.xor_comm]
                    rw [hpin1, hgv, hxg, hpin0]
                    have hbool : ∀ a b c d : Bool, xor a (xor c d) = xor (xor (xor (xor a b) c) b) d := by decide
                    exact hbool _ _ _ _
                  obtain ⟨C', hvc', hwf', hev', hlt'⟩ :=
                    elimActiveByDegenerateReplace hwf S hh₁ (hact_cons h₁ hh₁ hr_h1) hgNew_wf hdeg heq
                  exact Or.inr (Or.inl ⟨C', hvc', hwf', by rw [hvc']; exact hasPaulProps_congr hp hev', hlt'⟩)
                · exact Or.inr (Or.inr ⟨h₁, u, hh₁, hgh1, hu1_g, hxor_h1, hh1_pins, hu_ne_i, huw⟩)

/-- Fixing the left input of an `AND`-type gate to `andFixLeftVal` sets `f00` to `andBlockOutLeft`. -/
private theorem fixLeft_andFixLeftVal_f00 {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).f00 = andBlockOutLeft op := by
  rcases op with ⟨a, b, c, d⟩; revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the right input of an `AND`-type gate to `andFixRightVal` sets `f00` to `andBlockOutRight`. -/
private theorem fixRight_andFixRightVal_f00 {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight op.andFixRightVal).f00 = andBlockOutRight op := by
  rcases op with ⟨a, b, c, d⟩; revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Main Paul (1977) Active-Gate Lower Bound (`2.5|S| - 5`):**
Every `WellFormed` `B_2` circuit `C` satisfying `HasPaulProps C.varCount S C.eval` has at least
`2.5 * |S| - 5` active gates (`5 * S.length ≤ 2 * activeGateCount C S + 10`). -/
theorem paul77_active_gate_lower_bound :
    ∀ (nS : Nat) (nG : Nat) (C : B2Circuit) (S : List Nat),
      S.length = nS →
      activeGateCount C S = nG →
      C.WellFormed →
      HasPaulProps C.varCount S C.eval →
      5 * S.length ≤ 2 * activeGateCount C S + 10 := by
  intro nS; induction nS using Nat.strongRecOn with
  | ind nS ihS =>
      intro nG; induction nG using Nat.strongRecOn with
      | ind nG ihG =>
          intro C S hlenS hlenG hwf hp
          by_cases hsmall : S.length ≤ 2
          · omega
          have hge3 : 3 ≤ S.length := by omega
          have hvc2 : 2 ≤ C.varCount := by
            cases hS : S with
            | nil => rw [hS] at hge3; simp at hge3
            | cons a as =>
                cases has : as with
                | nil => rw [hS, has] at hge3; simp at hge3
                | cons b bs =>
                    have hnd := hp.1; rw [hS, has, List.nodup_cons] at hnd
                    have ha := hp.2.1 a (by rw [hS]; simp)
                    have hb := hp.2.1 b (by rw [hS, has]; simp)
                    have hab : a ≠ b := fun h => hnd.1 (by simp [h])
                    omega
          -- Step 0: simplify `C` to a `Reduced` circuit `C₁` without increasing `activeGateCount`.
          set C₁ := C.simplify
          have hwf1 : C₁.WellFormed := C.simplify_wellFormed hwf
          have hred1 : C₁.Reduced := C.simplify_reduced
          have hvc1 : C₁.varCount = C.varCount := C.simplify_varCount
          have hp1 : HasPaulProps C₁.varCount S C₁.eval := by
            rw [hvc1]; exact hasPaulProps_congr hp fun z hz => C.simplify_eval hwf hz
          have hact1 : activeGateCount C₁ S ≤ activeGateCount C S :=
            simplify_activeGateCount_le hwf S
          have hvc1_ge2 : 2 ≤ C₁.varCount := by omega
          suffices hsuff : 5 * S.length ≤ 2 * activeGateCount C₁ S + 10 by omega
          -- Helper to close via `ihS` on `S.erase i` after dropping `≥ 3` active gates.
          have close_drop3 : ∀ (i : Nat), i ∈ S →
              (∃ C' : B2Circuit, C'.varCount = C₁.varCount ∧ C'.WellFormed ∧
                HasPaulProps C'.varCount (S.erase i) C'.eval ∧
                activeGateCount C' (S.erase i) + 3 ≤ activeGateCount C₁ S) →
              5 * S.length ≤ 2 * activeGateCount C₁ S + 10 := by
            intro i hi ⟨C', _, hwf', hp', hdrop⟩
            have her : (S.erase i).length + 1 = S.length := by rw [List.length_erase_of_mem hi]; omega
            have hrec := ihS (S.erase i).length (by omega) (activeGateCount C' (S.erase i)) C' (S.erase i)
              rfl rfl hwf' hp'
            omega
          -- Helper to close via `ihG` after strictly reducing `activeGateCount` on the same `S`.
          have close_dropG :
              (∃ C' : B2Circuit, C'.varCount = C₁.varCount ∧ C'.WellFormed ∧
                HasPaulProps C'.varCount S C'.eval ∧
                activeGateCount C' S < activeGateCount C₁ S) →
              5 * S.length ≤ 2 * activeGateCount C₁ S + 10 := by
            intro ⟨C', _, hwf', hp', hlt⟩
            have hrec := ihG (activeGateCount C' S) (by omega) C' S hlenS rfl hwf' hp'
            omega
          -- Check if every `j ∈ S` already satisfies the `S₂` predicate; if so, `terminal_s2_count` wins!
          let isS2 : Nat → Bool := fun j =>
            match wireRefGates C₁ j with
            | [g] =>
                match C₁.gates[g]? with
                | some gt => gt.op.isAndType && decide (wireUses C₁ (C₁.varCount + g) = 1) &&
                    match C₁.out with
                    | .const _ => true
                    | .wire idx _ => decide (idx ≠ C₁.varCount + g)
                | none => false
            | _ => false
          by_cases hall_s2 : ∀ j ∈ S, isS2 j = true
          · have hS2 : ∀ j ∈ S, ∃ g : Nat, ∃ hg : g < C₁.gates.length,
                wireRefGates C₁ j = [g] ∧ (C₁.gates[g]'hg).op.isAndType = true ∧
                wireUses C₁ (C₁.varCount + g) = 1 ∧ ∀ neg, C₁.out ≠ .wire (C₁.varCount + g) neg := by
              intro j hj
              have hs := hall_s2 j hj; dsimp only [isS2] at hs
              cases hrg : wireRefGates C₁ j with
              | nil => rw [hrg] at hs; cases hs
              | cons g gs =>
                  cases gs with
                  | cons _ _ => rw [hrg] at hs; cases hs
                  | nil =>
                      rw [hrg] at hs; dsimp only at hs
                      have hg : g < C₁.gates.length := (mem_wireRefGates.mp (by rw [hrg]; exact List.mem_cons_self)).1
                      rw [List.getElem?_eq_getElem hg] at hs; dsimp only at hs
                      rcases Bool.and_eq_true_iff.mp hs with ⟨h12, h3⟩
                      rcases Bool.and_eq_true_iff.mp h12 with ⟨hand, hu1⟩
                      refine ⟨g, hg, rfl, hand, of_decide_eq_true hu1, fun neg ho => ?_⟩
                      rw [ho] at h3; exact of_decide_eq_true h3 rfl
            have hterm := terminal_s2_count hwf1 hred1 hp1 hS2
            omega
          -- Otherwise, some `i ∈ S` has `isS2 i = false`! Dispatch on `wireRefGates C₁ i`.
          have hex_not : ∃ i ∈ S, isS2 i = false := by
            by_contra hnone
            exact hall_s2 fun j hj => by
              cases hs : isS2 j
              · exact absurd ⟨j, hj, hs⟩ hnone
              · rfl
          rcases hex_not with ⟨i, hi, hnot_s2⟩
          have hiN : i < C₁.varCount := hp1.2.1 i hi
          have hpos_i : 0 < (wireRefGates C₁ i).length := by
            rw [wireRefGates_length]
            exact hasPaulProps_gateRefCount_pos hwf1 hp1 (by omega) hi
          cases hrg : wireRefGates C₁ i with
          | nil => rw [hrg] at hpos_i; simp at hpos_i
          | cons g₁ gs =>
              obtain ⟨hg₁, hr_g1⟩ := mem_wireRefGates.mp (by rw [hrg]; exact List.mem_cons_self)
              have hact_g1 : isActiveWire C₁ S (C₁.varCount + g₁) = true := by
                rw [isActiveWire_gate_nonDegenerate hwf1 S hg₁ (hred1 g₁ hg₁).1]
                rcases hr_g1 with hl | hr
                · rw [hl, isActiveWire_input C₁ S hiN]; simp [hi]
                · rw [hr, isActiveWire_input C₁ S hiN]; simp [hi]
              cases gs with
              | nil =>
                  -- `wireRefGates C₁ i = [g₁]` (`gateRefCount = 1`).
                  cases hand1 : (C₁.gates[g₁]'hg₁).op.isAndType with
                  | true =>
                      -- Case 1.4: `g₁` is `AND`-type; since `isS2 i = false`, `C₁.out = g₁` or `wireUses ≥ 2`.
                      let blk := if (C₁.gates[g₁]'hg₁).lhs = i
                        then (C₁.gates[g₁]'hg₁).op.andFixLeftVal else (C₁.gates[g₁]'hg₁).op.andFixRightVal
                      let d_blk := if (C₁.gates[g₁]'hg₁).lhs = i
                        then andBlockOutLeft (C₁.gates[g₁]'hg₁).op else andBlockOutRight (C₁.gates[g₁]'hg₁).op
                      set C₂ := C₁.restrictVarKeep i blk
                      have hwf2 : C₂.WellFormed := C₁.restrictVarKeep_wellFormed hwf1 i blk hvc1_ge2
                      have hlen2 : C₂.gates.length = C₁.gates.length := List.length_map _
                      have hp2 : HasPaulProps C₂.varCount (S.erase i) C₂.eval :=
                        hasPaulProps_restrictVarKeep hwf1 hp1 hi blk
                      have her_ne : S.erase i ≠ [] := by
                        intro h; have := List.length_erase_of_mem hi; rw [h] at this; simp at this; omega
                      have hg1_2 : g₁ < C₂.gates.length := by omega
                      have hg1_const : (C₂.gates[g₁]'hg1_2).op.isConst = true ∧
                          (C₂.gates[g₁]'hg1_2).op.f00 = d_blk := by
                        rw [restrictVarKeep_getElem C₁ i blk hg₁ hg1_2]; dsimp only
                        rcases hr_g1 with hl | hr
                        · have hnr : (C₁.gates[g₁]'hg₁).rhs ≠ i := fun h => (hred1 g₁ hg₁).2.1 (hl.trans h.symm)
                          have hblk : blk = (C₁.gates[g₁]'hg₁).op.andFixLeftVal := by simp [blk, hl]
                          have hdb : d_blk = andBlockOutLeft (C₁.gates[g₁]'hg₁).op := by simp [d_blk, hl]
                          simp only [hl, hnr, and_false, ↓reduceIte, hblk, hdb]
                          exact ⟨fixLeft_andFixLeftVal_isConst hand1, fixLeft_andFixLeftVal_f00 hand1⟩
                        · have hnl : (C₁.gates[g₁]'hg₁).lhs ≠ i := fun h => (hred1 g₁ hg₁).2.1 (h.trans hr.symm)
                          have hblk : blk = (C₁.gates[g₁]'hg₁).op.andFixRightVal := by simp [blk, hnl]
                          have hdb : d_blk = andBlockOutRight (C₁.gates[g₁]'hg₁).op := by simp [d_blk, hnl]
                          simp only [hnl, hr, false_and, ↓reduceIte, hblk, hdb]
                          exact ⟨fixRight_andFixRightVal_isConst hand1, fixRight_andFixRightVal_f00 hand1⟩
                      have hout_ne_g1 : ∀ neg, C₁.out ≠ .wire (C₁.varCount + g₁) neg := by
                        intro neg ho
                        refine eval_not_const_of_hasPaulProps hp2 her_ne (xor d_blk neg) fun z _ => ?_
                        rw [eval_eq_evalOut_wire]
                        have ho2 : C₂.out = .wire (C₁.varCount + g₁) neg := by
                          dsimp only [C₂, B2Circuit.restrictVarKeep]; rw [ho]; dsimp only
                          have : C₁.varCount + g₁ ≠ i := by omega
                          simp [this]
                        rw [ho2]; dsimp only
                        have hv : evalWire C₂ z (C₁.varCount + g₁) = d_blk := by
                          change evalWire C₂ z (C₂.varCount + g₁) = d_blk
                          rw [evalWire_gate hwf2 z hg1_2, eval_of_isConst hg1_const.1, hg1_const.2]
                        rw [hv]
                      -- Since `isS2 i = false`, `hand1 = true`, and `hout_ne_g1`, `wireUses ≥ 2`.
                      have hge2_uses : 2 ≤ (wireRefGates C₁ (C₁.varCount + g₁)).length := by
                        have hu_ne1 : wireUses C₁ (C₁.varCount + g₁) ≠ 1 := by
                          intro hu1
                          dsimp only [isS2] at hnot_s2
                          rw [hrg] at hnot_s2; dsimp only at hnot_s2
                          rw [List.getElem?_eq_getElem hg₁] at hnot_s2; dsimp only at hnot_s2
                          cases ho : C₁.out with
                          | const _ => rw [ho, hand1, hu1] at hnot_s2; simp at hnot_s2
                          | wire idx neg =>
                              have hne_o : idx ≠ C₁.varCount + g₁ := fun h => hout_ne_g1 neg (by rw [ho, h])
                              rw [ho, hand1, hu1] at hnot_s2; simp [hne_o] at hnot_s2
                        have hpos_u := (hred1 g₁ hg₁).2.2
                        have hgt_u := wireUses_eq_gateRefCount_add_out hred1 (C₁.varCount + g₁)
                        rw [wireRefGates_length]
                        cases ho : C₁.out with
                        | const _ => rw [ho] at hgt_u; simp at hgt_u; omega
                        | wire idx neg =>
                            have hne_o : idx ≠ C₁.varCount + g₁ := fun h => hout_ne_g1 neg (by rw [ho, h])
                            rw [ho] at hgt_u; simp [hne_o] at hgt_u; omega
                      cases hrg_g1 : wireRefGates C₁ (C₁.varCount + g₁) with
                      | nil => rw [hrg_g1] at hge2_uses; simp at hge2_uses
                      | cons h₁ hs =>
                          cases hs with
                          | nil => rw [hrg_g1] at hge2_uses; simp at hge2_uses
                          | cons h₂ _ =>
                              obtain ⟨hh₁, hr_h1⟩ := mem_wireRefGates.mp (by rw [hrg_g1]; exact List.mem_cons_self)
                              obtain ⟨hh₂, hr_h2⟩ := mem_wireRefGates.mp
                                (by rw [hrg_g1]; exact List.mem_cons_of_mem h₁ List.mem_cons_self)
                              have hh12 : h₁ < h₂ := by
                                have hpw := wireRefGates_pairwise_lt C₁ (C₁.varCount + g₁); rw [hrg_g1] at hpw
                                exact (List.pairwise_cons.mp hpw).1 h₂ List.mem_cons_self
                              have hgh1 : g₁ < h₁ := by
                                have hwf_1 := hwf1.2 ⟨h₁, hh₁⟩; dsimp only at hwf_1
                                rcases hr_h1 with hl | hr <;> omega
                              have hne_i : ∀ q (hq : q < C₁.gates.length), q ≠ g₁ →
                                  (C₁.gates[q]'hq).lhs ≠ i ∧ (C₁.gates[q]'hq).rhs ≠ i := by
                                intro q hq hqne; constructor <;> intro hread <;>
                                  (have hm : q ∈ wireRefGates C₁ i := mem_wireRefGates.mpr ⟨hq, by simp [hread]⟩
                                   rw [hrg] at hm; simp at hm; exact hqne hm)
                              have hget_same : ∀ q (hq : q < C₁.gates.length) (hq2 : q < C₂.gates.length), q ≠ g₁ →
                                  C₂.gates[q]'hq2 = C₁.gates[q]'hq := by
                                intro q hq hq2 hqne
                                rw [restrictVarKeep_getElem C₁ i blk hq hq2]; dsimp only
                                have ⟨hnl, hnr⟩ := hne_i q hq hqne; simp [hnl, hnr]
                              have hh1_2 : h₁ < C₂.gates.length := by omega
                              have hh2_2 : h₂ < C₂.gates.length := by omega
                              obtain ⟨C₃, hvc3, hwf3, hev3, hact3⟩ := elimConstAndTwo hwf2 (S.erase i)
                                hg1_2 hh1_2 hh2_2 hgh1 (by omega) (by omega) hg1_const.1
                                (by rw [hget_same h₁ hh₁ hh1_2 (by omega)]; exact hr_h1)
                                (Or.inl ⟨by omega, by rw [hget_same h₂ hh₂ hh2_2 (by omega)]; exact hr_h2⟩)
                              have hact_c : ∀ q (hq : q < C₁.gates.length),
                                  ((C₁.gates[q]'hq).lhs = C₁.varCount + g₁ ∨ (C₁.gates[q]'hq).rhs = C₁.varCount + g₁) →
                                  isActiveWire C₁ S (C₁.varCount + q) = true := by
                                intro q hq hr; rw [isActiveWire_gate_nonDegenerate hwf1 S hq (hred1 q hq).1]
                                rcases hr with hl | hr' <;> [rw [hl, hact_g1]; rw [hr', hact_g1]] <;> simp
                              have hdrop := activeGateCountExcept_drop_of_nodup (C := C₁) (C' := C₂)
                                (S := S) (S' := S.erase i) (excl := [g₁, h₁, h₂]) rfl hlen2
                                (fun t ht ha => restrictVarKeep_isActiveWire_imp hwf1 hvc1_ge2 i blk
                                  (fun x hx => List.mem_of_mem_erase hx) (C₁.varCount + t) (by omega) ha)
                                (by simp; omega)
                                (fun e he => by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                                  rcases he with heq | heq | heq
                                  · rw [heq]; exact ⟨hg₁, hact_g1⟩
                                  · rw [heq]; exact ⟨hh₁, hact_c h₁ hh₁ hr_h1⟩
                                  · rw [heq]; exact ⟨hh₂, hact_c h₂ hh₂ hr_h2⟩)
                              simp only [List.length_cons, List.length_nil] at hdrop
                              exact close_drop3 i hi
                                ⟨C₃, hvc3, hwf3, by rw [hvc3]; exact hasPaulProps_congr hp2 hev3, by omega⟩
                  | false =>
                      -- Case 1.3: `gateRefCount = 1` with `XOR`-type gate `g₁` -> push-up induction on `len - g`!
                      have hxor1 : (C₁.gates[g₁]'hg₁).op.isLinearXor = true :=
                        isLinearXor_of_not_deg_not_and (hred1 g₁ hg₁).1 hand1
                      have hpush1 : ∀ (dist : Nat) (D : B2Circuit) (g : Nat),
                          D.gates.length - g = dist →
                          D.varCount = C₁.varCount → D.WellFormed → D.Reduced →
                          HasPaulProps D.varCount S D.eval →
                          activeGateCount D S ≤ activeGateCount C₁ S →
                          ∀ (hg : g < D.gates.length),
                            wireRefGates D i = [g] → (D.gates[g]'hg).op.isLinearXor = true →
                            5 * S.length ≤ 2 * activeGateCount C₁ S + 10 := by
                        intro dist; induction dist using Nat.strongRecOn with
                        | ind dist ihD =>
                            intro D g hdist hvcD hwfD hredD hpD hactD hg hrgD hxorD
                            have hreadsD : (D.gates[g]'hg).lhs = i ∨ (D.gates[g]'hg).rhs = i :=
                              (mem_wireRefGates.mp (by rw [hrgD]; exact List.mem_cons_self)).2
                            let w := if (D.gates[g]'hg).lhs = i then (D.gates[g]'hg).rhs else (D.gates[g]'hg).lhs
                            have hpinsD : ((D.gates[g]'hg).lhs = i ∧ (D.gates[g]'hg).rhs = w) ∨
                                ((D.gates[g]'hg).lhs = w ∧ (D.gates[g]'hg).rhs = i) := by
                              dsimp only [w]
                              rcases hreadsD with hl | hr
                              · left; exact ⟨hl, by simp [hl]⟩
                              · have hnl : (D.gates[g]'hg).lhs ≠ i := fun h => (hredD g hg).2.1 (h.trans hr.symm)
                                right; exact ⟨by simp [hnl], hr⟩
                            have hfirstD : ∀ t (ht : t < D.gates.length),
                                ((D.gates[t]'ht).lhs = i ∨ (D.gates[t]'ht).rhs = i) → g ≤ t := by
                              intro t ht hr
                              have hm : t ∈ wireRefGates D i := mem_wireRefGates.mpr ⟨ht, hr⟩
                              rw [hrgD] at hm; simp at hm; omega
                            rcases elimFirstXorGate hwfD hredD hpD hge3 hi hg hxorD hpinsD hfirstD (Or.inl hrgD) with
                              ⟨C', hvc', hwf', hp', hdrop⟩ | ⟨C', hvc', hwf', hp', hlt⟩ |
                              ⟨h, u, hh, hgh, hu1, hxor_h, hh_pins, hu_ne_i, hu_ne_w⟩
                            · exact close_drop3 i hi ⟨C', by omega, hwf', hp', by omega⟩
                            · exact close_dropG ⟨C', by omega, hwf', hp', by omega⟩
                            · obtain ⟨hvc', hlen', hwf', hred', hev', hact', hreads', hops'⟩ :=
                                bubbleXorPush_spec hwfD hredD S hi (by omega) hg hh hgh hu1 hxorD hxor_h
                                  hpinsD hh_pins hu_ne_i hu_ne_w
                              let d_tot := xor (D.gates[g]'hg).op.f00 (D.gates[h]'hh).op.f00
                              set D' := bubbleXorPush D i g h w u d_tot
                              have hh' : h < D'.gates.length := by omega
                              have hrgD' : wireRefGates D' i = [h] := by
                                have hnd := wireRefGates_nodup D' i
                                have hmem : ∀ t, t ∈ wireRefGates D' i ↔ t = h := by
                                  intro t; rw [mem_wireRefGates]; constructor
                                  · rintro ⟨ht, hrt⟩
                                    rcases (hreads' t ht).mp hrt with rfl | ⟨hne_h1, ht0, hr0⟩
                                    · rfl
                                    · have hm0 : bubbleGateInv g h t ∈ wireRefGates D i :=
                                        mem_wireRefGates.mpr ⟨ht0, hr0⟩
                                      rw [hrgD] at hm0; simp at hm0
                                      have hinv_g : bubbleGate g h (bubbleGateInv g h t) =
                                          bubbleGate g h g := by rw [hm0]
                                      have hbg_inv : bubbleGate g h (bubbleGateInv g h t) = t := by
                                        have h1 := bubbleWire_bubbleWireInv (N := D.varCount) hgh (D.varCount + t)
                                        rw [bubbleWireInv_add, bubbleWire_add] at h1; omega
                                      rw [hbg_inv] at hinv_g
                                      have hg_eq : bubbleGate g h g = h - 1 := by simp [bubbleGate]
                                      omega
                                  · intro ht_eq; rw [ht_eq]; exact ⟨hh', (hreads' h hh').mpr (Or.inl rfl)⟩
                                cases hl : wireRefGates D' i with
                                | nil => have := (hmem h).mpr rfl; rw [hl] at this; cases this
                                | cons a as =>
                                    have ha : a = h := (hmem a).mp (by rw [hl]; exact List.mem_cons_self)
                                    rw [ha] at hl
                                    cases as with
                                    | nil => exact congrArg (· :: []) ha
                                    | cons b bs =>
                                        have hb : b = h :=
                                          (hmem b).mp (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                                        rw [hb] at hl; rw [hl, List.nodup_cons] at hnd
                                        exact absurd List.mem_cons_self hnd.1
                              have hxorD' : (D'.gates[h]'hh').op.isLinearXor = true :=
                                ((hops' h hh' ((hreads' h hh').mpr (Or.inl rfl))).1 rfl)
                              have hpD' : HasPaulProps D'.varCount S D'.eval := by
                                rw [hvc']; exact hasPaulProps_congr hpD hev'
                              exact ihD (D'.gates.length - h) (by omega) D' h rfl (by omega) hwf' hred' hpD'
                                (by omega) hh' hrgD' hxorD'
                      exact hpush1 (C₁.gates.length - g₁) C₁ g₁ rfl rfl hwf1 hred1 hp1 (Nat.le_refl _) hg₁ hrg hxor1
              | cons g₂ gs' =>
                  obtain ⟨hg₂, hr_g2⟩ := mem_wireRefGates.mp
                    (by rw [hrg]; exact List.mem_cons_of_mem g₁ List.mem_cons_self)
                  have hg12 : g₁ < g₂ := by
                    have hpw := wireRefGates_pairwise_lt C₁ i; rw [hrg] at hpw
                    exact (List.pairwise_cons.mp hpw).1 g₂ List.mem_cons_self
                  have hact_g2 : isActiveWire C₁ S (C₁.varCount + g₂) = true := by
                    rw [isActiveWire_gate_nonDegenerate hwf1 S hg₂ (hred1 g₂ hg₂).1]
                    rcases hr_g2 with hl | hr
                    · rw [hl, isActiveWire_input C₁ S hiN]; simp [hi]
                    · rw [hr, isActiveWire_input C₁ S hiN]; simp [hi]
                  cases gs' with
                  | cons g₃ _ =>
                      -- Case 1.1: `gateRefCount ≥ 3` (`g₁ < g₂ < g₃`) via `restrictVarKeep i false`.
                      obtain ⟨hg₃, hr_g3⟩ := mem_wireRefGates.mp
                        (by rw [hrg]; exact List.mem_cons_of_mem g₁ (List.mem_cons_of_mem g₂ List.mem_cons_self))
                      have hg23 : g₂ < g₃ := by
                        have hpw := wireRefGates_pairwise_lt C₁ i; rw [hrg] at hpw
                        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 g₃ List.mem_cons_self
                      have hact_g3 : isActiveWire C₁ S (C₁.varCount + g₃) = true := by
                        rw [isActiveWire_gate_nonDegenerate hwf1 S hg₃ (hred1 g₃ hg₃).1]
                        rcases hr_g3 with hl | hr
                        · rw [hl, isActiveWire_input C₁ S hiN]; simp [hi]
                        · rw [hr, isActiveWire_input C₁ S hiN]; simp [hi]
                      set C₂ := C₁.restrictVarKeep i false
                      have hwf2 : C₂.WellFormed := C₁.restrictVarKeep_wellFormed hwf1 i false hvc1_ge2
                      have hlen2 : C₂.gates.length = C₁.gates.length := List.length_map _
                      have hp2 : HasPaulProps C₂.varCount (S.erase i) C₂.eval :=
                        hasPaulProps_restrictVarKeep hwf1 hp1 hi false
                      have hdeg_of_read : ∀ q (hq : q < C₁.gates.length) (hq2 : q < C₂.gates.length),
                          ((C₁.gates[q]'hq).lhs = i ∨ (C₁.gates[q]'hq).rhs = i) →
                          (C₂.gates[q]'hq2).op.isDegenerate = true := by
                        intro q hq hq2 hr
                        rw [restrictVarKeep_getElem C₁ i false hq hq2]; dsimp only
                        by_cases hl : (C₁.gates[q]'hq).lhs = i <;> by_cases hr' : (C₁.gates[q]'hq).rhs = i <;>
                          simp only [hl, hr', and_self, and_false, false_and, ↓reduceIte]
                        · cases (C₁.gates[q]'hq).op.eval false false <;> decide
                        · simp [B2Op.isDegenerate, dependsOnlyRight_fixLeft]
                        · simp [B2Op.isDegenerate, dependsOnlyLeft_fixRight]
                        · rcases hr with h | h <;> contradiction
                      obtain ⟨C₃, hvc3, hwf3, hev3, hact3⟩ := elim3DistinctDegenerate hwf2 (S.erase i)
                        hg12 hg23 (by omega) (hdeg_of_read g₁ hg₁ (by omega) hr_g1)
                        (hdeg_of_read g₂ hg₂ (by omega) hr_g2) (hdeg_of_read g₃ hg₃ (by omega) hr_g3)
                      have hdrop := activeGateCountExcept_drop_of_nodup (C := C₁) (C' := C₂)
                        (S := S) (S' := S.erase i) (excl := [g₁, g₂, g₃]) rfl hlen2
                        (fun t ht ha => restrictVarKeep_isActiveWire_imp hwf1 hvc1_ge2 i false
                          (fun x hx => List.mem_of_mem_erase hx) (C₁.varCount + t) (by omega) ha)
                        (by simp; omega)
                        (fun e he => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                          rcases he with rfl | rfl | rfl
                          · exact ⟨hg₁, hact_g1⟩
                          · exact ⟨hg₂, hact_g2⟩
                          · exact ⟨hg₃, hact_g3⟩)
                      simp only [List.length_cons, List.length_nil] at hdrop
                      exact close_drop3 i hi ⟨C₃, hvc3, hwf3, by rw [hvc3]; exact hasPaulProps_congr hp2 hev3, by omega⟩
                  | nil =>
                      -- `wireRefGates C₁ i = [g₁, g₂]` (`gateRefCount = 2`).
                      -- Helper for Case 1.2: an `AND`-type gate `ga` and the other gate `gb` reading `i`.
                      have hcase12 : ∀ ga gb (hga : ga < C₁.gates.length) (hgb : gb < C₁.gates.length),
                          ga ≠ gb →
                          ((C₁.gates[ga]'hga).lhs = i ∨ (C₁.gates[ga]'hga).rhs = i) →
                          ((C₁.gates[gb]'hgb).lhs = i ∨ (C₁.gates[gb]'hgb).rhs = i) →
                          isActiveWire C₁ S (C₁.varCount + ga) = true →
                          isActiveWire C₁ S (C₁.varCount + gb) = true →
                          (∀ q (hq : q < C₁.gates.length), q ≠ ga → q ≠ gb →
                            (C₁.gates[q]'hq).lhs ≠ i ∧ (C₁.gates[q]'hq).rhs ≠ i) →
                          (C₁.gates[ga]'hga).op.isAndType = true →
                          5 * S.length ≤ 2 * activeGateCount C₁ S + 10 := by
                        intro ga gb hga hgb hne_ab hra hrb hact_a hact_b hno_other hand_a
                        let blk := if (C₁.gates[ga]'hga).lhs = i
                          then (C₁.gates[ga]'hga).op.andFixLeftVal else (C₁.gates[ga]'hga).op.andFixRightVal
                        let d_blk := if (C₁.gates[ga]'hga).lhs = i
                          then andBlockOutLeft (C₁.gates[ga]'hga).op else andBlockOutRight (C₁.gates[ga]'hga).op
                        set C₂ := C₁.restrictVarKeep i blk
                        have hwf2 : C₂.WellFormed := C₁.restrictVarKeep_wellFormed hwf1 i blk hvc1_ge2
                        have hlen2 : C₂.gates.length = C₁.gates.length := List.length_map _
                        have hp2 : HasPaulProps C₂.varCount (S.erase i) C₂.eval :=
                          hasPaulProps_restrictVarKeep hwf1 hp1 hi blk
                        have her_ne : S.erase i ≠ [] := by
                          intro h; have := List.length_erase_of_mem hi; rw [h] at this; simp at this; omega
                        have hga2 : ga < C₂.gates.length := by omega
                        have hgb2 : gb < C₂.gates.length := by omega
                        have hga_const : (C₂.gates[ga]'hga2).op.isConst = true ∧
                            (C₂.gates[ga]'hga2).op.f00 = d_blk := by
                          rw [restrictVarKeep_getElem C₁ i blk hga hga2]; dsimp only
                          rcases hra with hl | hr
                          · have hnr : (C₁.gates[ga]'hga).rhs ≠ i := fun h => (hred1 ga hga).2.1 (hl.trans h.symm)
                            have hblk : blk = (C₁.gates[ga]'hga).op.andFixLeftVal := by simp [blk, hl]
                            have hdb : d_blk = andBlockOutLeft (C₁.gates[ga]'hga).op := by simp [d_blk, hl]
                            simp only [hl, hnr, and_false, ↓reduceIte, hblk, hdb]
                            exact ⟨fixLeft_andFixLeftVal_isConst hand_a, fixLeft_andFixLeftVal_f00 hand_a⟩
                          · have hnl : (C₁.gates[ga]'hga).lhs ≠ i := fun h => (hred1 ga hga).2.1 (h.trans hr.symm)
                            have hblk : blk = (C₁.gates[ga]'hga).op.andFixRightVal := by simp [blk, hnl]
                            have hdb : d_blk = andBlockOutRight (C₁.gates[ga]'hga).op := by simp [d_blk, hnl]
                            simp only [hnl, hr, false_and, ↓reduceIte, hblk, hdb]
                            exact ⟨fixRight_andFixRightVal_isConst hand_a, fixRight_andFixRightVal_f00 hand_a⟩
                        have hgb_deg : (C₂.gates[gb]'hgb2).op.isDegenerate = true := by
                          rw [restrictVarKeep_getElem C₁ i blk hgb hgb2]; dsimp only
                          by_cases hl : (C₁.gates[gb]'hgb).lhs = i <;> by_cases hr : (C₁.gates[gb]'hgb).rhs = i <;>
                            simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
                          · cases (C₁.gates[gb]'hgb).op.eval blk blk <;> decide
                          · simp [B2Op.isDegenerate, dependsOnlyRight_fixLeft]
                          · simp [B2Op.isDegenerate, dependsOnlyLeft_fixRight]
                          · rcases hrb with h | h <;> contradiction
                        have hout_ne_a : ∀ neg, C₁.out ≠ .wire (C₁.varCount + ga) neg := by
                          intro neg ho
                          refine eval_not_const_of_hasPaulProps hp2 her_ne (xor d_blk neg) fun z _ => ?_
                          rw [eval_eq_evalOut_wire]
                          have ho2 : C₂.out = .wire (C₁.varCount + ga) neg := by
                            dsimp only [C₂, B2Circuit.restrictVarKeep]; rw [ho]; dsimp only
                            have : C₁.varCount + ga ≠ i := by omega
                            simp [this]
                          rw [ho2]; dsimp only
                          have hv : evalWire C₂ z (C₁.varCount + ga) = d_blk := by
                            change evalWire C₂ z (C₂.varCount + ga) = d_blk
                            rw [evalWire_gate hwf2 z hga2, eval_of_isConst hga_const.1, hga_const.2]
                          rw [hv]
                        -- Check whether `ga` has a consumer gate `h ≠ gb`:
                        by_cases hex_h : ∃ h ∈ wireRefGates C₁ (C₁.varCount + ga), h ≠ gb
                        · rcases hex_h with ⟨h, hh_mem, hne_hb⟩
                          obtain ⟨hh, hr_h⟩ := mem_wireRefGates.mp hh_mem
                          have hah : ga < h := by
                            have hwf_h := hwf1.2 ⟨h, hh⟩; dsimp only at hwf_h
                            rcases hr_h with hl | hr <;> omega
                          have hh2 : h < C₂.gates.length := by omega
                          have hget_h : C₂.gates[h]'hh2 = C₁.gates[h]'hh := by
                            rw [restrictVarKeep_getElem C₁ i blk hh hh2]; dsimp only
                            have ⟨hnl, hnr⟩ := hno_other h hh (by omega) hne_hb; simp [hnl, hnr]
                          obtain ⟨C₃, hvc3, hwf3, hev3, hact3⟩ := elimConstAndTwo hwf2 (S.erase i)
                            hga2 hh2 hgb2 hah (Ne.symm hne_ab) (Ne.symm hne_hb) hga_const.1
                            (by rw [hget_h]; exact hr_h) (Or.inr hgb_deg)
                          have hact_h : isActiveWire C₁ S (C₁.varCount + h) = true := by
                            rw [isActiveWire_gate_nonDegenerate hwf1 S hh (hred1 h hh).1]
                            rcases hr_h with hl | hr <;> [rw [hl, hact_a]; rw [hr, hact_a]] <;> simp
                          have hdrop := activeGateCountExcept_drop_of_nodup (C := C₁) (C' := C₂)
                            (S := S) (S' := S.erase i) (excl := [ga, h, gb]) rfl hlen2
                            (fun t ht ha => restrictVarKeep_isActiveWire_imp hwf1 hvc1_ge2 i blk
                              (fun x hx => List.mem_of_mem_erase hx) (C₁.varCount + t) (by omega) ha)
                            (by simp; omega)
                            (fun e he => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                              rcases he with rfl | rfl | rfl
                              · exact ⟨hga, hact_a⟩
                              · exact ⟨hh, hact_h⟩
                              · exact ⟨hgb, hact_b⟩)
                          simp only [List.length_cons, List.length_nil] at hdrop
                          exact close_drop3 i hi
                            ⟨C₃, hvc3, hwf3, by rw [hvc3]; exact hasPaulProps_congr hp2 hev3, by omega⟩
                        · -- `ga`'s ONLY consumer is `gb`: triangle contraction (`contractTriangle`) -> `close_dropG`!
                          have hgt_a := wireUses_eq_gateRefCount_add_out hred1 (C₁.varCount + ga)
                          have hpos_a := (hred1 ga hga).2.2
                          have hrc_pos : 0 < (wireRefGates C₁ (C₁.varCount + ga)).length := by
                            rw [wireRefGates_length]
                            cases ho : C₁.out with
                            | const _ => rw [ho] at hgt_a; simp at hgt_a; omega
                            | wire idx neg =>
                                have hne_o : idx ≠ C₁.varCount + ga := fun h => hout_ne_a neg (by rw [ho, h])
                                rw [ho] at hgt_a; simp [hne_o] at hgt_a; omega
                          have hrg_a_eq : wireRefGates C₁ (C₁.varCount + ga) = [gb] := by
                            have hnd := wireRefGates_nodup C₁ (C₁.varCount + ga)
                            cases hl : wireRefGates C₁ (C₁.varCount + ga) with
                            | nil => rw [hl] at hrc_pos; simp at hrc_pos
                            | cons x xs =>
                                have hx : x = gb := by
                                  by_contra hne; exact hex_h ⟨x, by rw [hl]; exact List.mem_cons_self, hne⟩
                                cases xs with
                                | nil => rw [hx]
                                | cons y _ =>
                                    have hy : y = gb := by
                                      by_contra hne
                                      exact hex_h ⟨y, by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self, hne⟩
                                    rw [hx, hy] at hl; rw [hl, List.nodup_cons] at hnd
                                    exact absurd List.mem_cons_self hnd.1
                          have hu1_a : wireUses C₁ (C₁.varCount + ga) = 1 := by
                            have hrc1 : gateRefCount C₁ (C₁.varCount + ga) = 1 := by
                              rw [← wireRefGates_length, hrg_a_eq]; rfl
                            cases ho : C₁.out with
                            | const _ => rw [ho, hrc1] at hgt_a; simp at hgt_a; exact hgt_a
                            | wire idx neg =>
                                have hne_o : idx ≠ C₁.varCount + ga := fun h => hout_ne_a neg (by rw [ho, h])
                                rw [ho, hrc1] at hgt_a; simp [hne_o] at hgt_a; exact hgt_a
                          have hgb_reads_a : (C₁.gates[gb]'hgb).lhs = C₁.varCount + ga ∨
                              (C₁.gates[gb]'hgb).rhs = C₁.varCount + ga :=
                            (mem_wireRefGates.mp (by rw [hrg_a_eq]; exact List.mem_cons_self)).2
                          have hgab : ga < gb := by
                            have hwf_b := hwf1.2 ⟨gb, hgb⟩; dsimp only at hwf_b
                            rcases hgb_reads_a with hl | hr <;> omega
                          let w := if (C₁.gates[ga]'hga).lhs = i then (C₁.gates[ga]'hga).rhs else (C₁.gates[ga]'hga).lhs
                          have hga_pins : ((C₁.gates[ga]'hga).lhs = i ∧ (C₁.gates[ga]'hga).rhs = w) ∨
                              ((C₁.gates[ga]'hga).lhs = w ∧ (C₁.gates[ga]'hga).rhs = i) := by
                            dsimp only [w]; rcases hra with hl | hr
                            · left; exact ⟨hl, by simp [hl]⟩
                            · have hnl : (C₁.gates[ga]'hga).lhs ≠ i := fun h => (hred1 ga hga).2.1 (h.trans hr.symm)
                              right; exact ⟨by simp [hnl], hr⟩
                          have hw_lt : w < C₁.varCount + ga := by
                            have hwf_a := hwf1.2 ⟨ga, hga⟩; dsimp only at hwf_a
                            rcases hga_pins with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
                          have hgb_pins : ((C₁.gates[gb]'hgb).lhs = i ∧ (C₁.gates[gb]'hgb).rhs = C₁.varCount + ga) ∨
                              ((C₁.gates[gb]'hgb).lhs = C₁.varCount + ga ∧ (C₁.gates[gb]'hgb).rhs = i) := by
                            rcases hrb with hl | hr <;> rcases hgb_reads_a with al | ar
                            · omega
                            · exact Or.inl ⟨hl, ar⟩
                            · exact Or.inr ⟨al, hr⟩
                            · omega
                          obtain ⟨C', hvc', hwf', hev', hlt'⟩ := contractTriangle hwf1 hred1 S hga hgb hgab
                            hact_a hact_b hu1_a (by omega) hw_lt hga_pins hgb_pins
                          exact close_dropG ⟨C', hvc', hwf', by rw [hvc']; exact hasPaulProps_congr hp1 hev', hlt'⟩
                      have hno_other12 : ∀ q (hq : q < C₁.gates.length), q ≠ g₁ → q ≠ g₂ →
                          (C₁.gates[q]'hq).lhs ≠ i ∧ (C₁.gates[q]'hq).rhs ≠ i := by
                        intro q hq hne1 hne2; constructor <;> intro hread <;>
                          (have hm : q ∈ wireRefGates C₁ i := mem_wireRefGates.mpr ⟨hq, by simp [hread]⟩
                           rw [hrg] at hm; simp [hne1, hne2] at hm)
                      cases hand1 : (C₁.gates[g₁]'hg₁).op.isAndType with
                      | true =>
                          exact hcase12 g₁ g₂ hg₁ hg₂ (by omega) hr_g1 hr_g2 hact_g1 hact_g2 hno_other12 hand1
                      | false =>
                          cases hand2 : (C₁.gates[g₂]'hg₂).op.isAndType with
                          | true =>
                              exact hcase12 g₂ g₁ hg₂ hg₁ (by omega) hr_g2 hr_g1 hact_g2 hact_g1
                                (fun q hq h1 h2 => hno_other12 q hq h2 h1) hand2
                          | false =>
                              -- Case 1.5: `gateRefCount = 2`, both `g₁ < g₂` are `XOR`-type (push-up induction).
                              have hxor1 : (C₁.gates[g₁]'hg₁).op.isLinearXor = true :=
                                isLinearXor_of_not_deg_not_and (hred1 g₁ hg₁).1 hand1
                              have hxor2 : (C₁.gates[g₂]'hg₂).op.isLinearXor = true :=
                                isLinearXor_of_not_deg_not_and (hred1 g₂ hg₂).1 hand2
                              have hpush2 : ∀ (dist : Nat) (D : B2Circuit) (a b : Nat),
                                  2 * D.gates.length - (a + b) = dist →
                                  D.varCount = C₁.varCount → D.WellFormed → D.Reduced →
                                  HasPaulProps D.varCount S D.eval →
                                  activeGateCount D S ≤ activeGateCount C₁ S →
                                  ∀ (ha : a < D.gates.length) (hb : b < D.gates.length), a < b →
                                    wireRefGates D i = [a, b] →
                                    (D.gates[a]'ha).op.isLinearXor = true →
                                    (D.gates[b]'hb).op.isLinearXor = true →
                                    5 * S.length ≤ 2 * activeGateCount C₁ S + 10 := by
                                intro dist; induction dist using Nat.strongRecOn with
                                | ind dist ihD =>
                                    intro D a b hdist hvcD hwfD hredD hpD hactD ha hb hab hrgD hxa hxb
                                    have hreadsA : (D.gates[a]'ha).lhs = i ∨ (D.gates[a]'ha).rhs = i :=
                                      (mem_wireRefGates.mp (by rw [hrgD]; exact List.mem_cons_self)).2
                                    let w := if (D.gates[a]'ha).lhs = i
                                      then (D.gates[a]'ha).rhs else (D.gates[a]'ha).lhs
                                    have hpinsA : ((D.gates[a]'ha).lhs = i ∧ (D.gates[a]'ha).rhs = w) ∨
                                        ((D.gates[a]'ha).lhs = w ∧ (D.gates[a]'ha).rhs = i) := by
                                      dsimp only [w]
                                      rcases hreadsA with hl | hr
                                      · left; exact ⟨hl, by simp [hl]⟩
                                      · have hnl : (D.gates[a]'ha).lhs ≠ i :=
                                          fun h => (hredD a ha).2.1 (h.trans hr.symm)
                                        right; exact ⟨by simp [hnl], hr⟩
                                    have hfirstA : ∀ t (ht : t < D.gates.length),
                                        ((D.gates[t]'ht).lhs = i ∨ (D.gates[t]'ht).rhs = i) → a ≤ t := by
                                      intro t ht hr
                                      have hm : t ∈ wireRefGates D i := mem_wireRefGates.mpr ⟨ht, hr⟩
                                      rw [hrgD] at hm; simp at hm; rcases hm with rfl | rfl <;> omega
                                    rcases elimFirstXorGate hwfD hredD hpD hge3 hi ha hxa hpinsA hfirstA
                                        (Or.inr ⟨b, hb, hab, hrgD, hxb⟩) with
                                      ⟨C', hvc', hwf', hp', hdrop⟩ | ⟨C', hvc', hwf', hp', hlt⟩ |
                                      ⟨h, u, hh, hah, hu1, hxor_h, hh_pins, hu_ne_i, hu_ne_w⟩
                                    · exact close_drop3 i hi ⟨C', by omega, hwf', hp', by omega⟩
                                    · exact close_dropG ⟨C', by omega, hwf', hp', by omega⟩
                                    · have hne_hb : h ≠ b := by
                                        intro hEq; subst hEq
                                        -- `elimFirstXorGate` guaranteed `u ≠ i`, wait: could `b` read `i`?
                                        -- `b` reads `i`, so `hh_pins` forces `u = i` since `D.varCount + a ≠ i`!
                                        have hrb : (D.gates[h]'hh).lhs = i ∨ (D.gates[h]'hh).rhs = i :=
                                          (mem_wireRefGates.mp
                                            (by rw [hrgD]; exact List.mem_cons_of_mem a List.mem_cons_self)).2
                                        rcases hh_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hrb with h1 | h2 <;> omega
                                      obtain ⟨hvc', hlen', hwf', hred', hev', hact', hreads', hops'⟩ :=
                                        bubbleXorPush_spec hwfD hredD S hi (by omega) ha hh hah hu1 hxa hxor_h
                                          hpinsA hh_pins hu_ne_i hu_ne_w
                                      let d_tot := xor (D.gates[a]'ha).op.f00 (D.gates[h]'hh).op.f00
                                      set D' := bubbleXorPush D i a h w u d_tot
                                      let b' := bubbleGate a h b
                                      have hb' : b' < D'.gates.length := by
                                        dsimp only [b', bubbleGate]
                                        have ha1 : ¬ (b < a) := by omega
                                        have ha2 : b ≠ a := by omega
                                        by_cases hbh : b < h <;> simp only [ha1, ha2, hbh, ↓reduceIte] <;> omega
                                      have hh' : h < D'.gates.length := by omega
                                      have hbg_inv : ∀ t, bubbleGate a h (bubbleGateInv a h t) = t := fun t => by
                                        have h1 := bubbleWire_bubbleWireInv (N := D.varCount) hah (D.varCount + t)
                                        rw [bubbleWireInv_add, bubbleWire_add] at h1; omega
                                      have hbg_inv2 : ∀ t, bubbleGateInv a h (bubbleGate a h t) = t := fun t => by
                                        have h1 := bubbleWireInv_bubbleWire (N := D.varCount) hah (D.varCount + t)
                                        rw [bubbleWire_add, bubbleWireInv_add] at h1; omega
                                      have hb'_ne_h : b' ≠ h := by
                                        dsimp only [b', bubbleGate]
                                        have ha1 : ¬ (b < a) := by omega
                                        have ha2 : b ≠ a := by omega
                                        by_cases hbh : b < h <;> simp only [ha1, ha2, hbh, ↓reduceIte] <;> omega
                                      have hb'_ne_h1 : b' ≠ h - 1 := by
                                        intro hEq
                                        have h1 := congrArg (bubbleGateInv a h) hEq
                                        rw [hbg_inv2] at h1
                                        have hinv : bubbleGateInv a h (h - 1) = a := by
                                          dsimp only [bubbleGateInv]
                                          have a1 : ¬ (h - 1 < a) := by omega
                                          simp [a1]
                                        omega
                                      have hmem' : ∀ t, t ∈ wireRefGates D' i ↔ t = h ∨ t = b' := by
                                        intro t; rw [mem_wireRefGates]; constructor
                                        · rintro ⟨ht, hrt⟩
                                          rcases (hreads' t ht).mp hrt with rfl | ⟨hne_h1, ht0, hr0⟩
                                          · exact Or.inl rfl
                                          · have hm0 : bubbleGateInv a h t ∈ wireRefGates D i :=
                                              mem_wireRefGates.mpr ⟨ht0, hr0⟩
                                            rw [hrgD] at hm0; simp at hm0
                                            rcases hm0 with hta | htb
                                            · have h1 := congrArg (bubbleGate a h) hta; rw [hbg_inv] at h1
                                              have ha_eq : bubbleGate a h a = h - 1 := by simp [bubbleGate]
                                              omega
                                            · right; have h1 := congrArg (bubbleGate a h) htb; rwa [hbg_inv] at h1
                                        · rintro (ht_h | ht_b)
                                          · rw [ht_h]; exact ⟨hh', (hreads' h hh').mpr (Or.inl rfl)⟩
                                          · rw [ht_b]
                                            refine ⟨hb', (hreads' b' hb').mpr
                                              (Or.inr ⟨hb'_ne_h1, by rw [hbg_inv2]; exact hb, ?_⟩)⟩
                                            have hrb : (D.gates[b]'hb).lhs = i ∨ (D.gates[b]'hb).rhs = i :=
                                              (mem_wireRefGates.mp
                                                (by rw [hrgD]; exact List.mem_cons_of_mem a List.mem_cons_self)).2
                                            have hget_b :
                                                D.gates[bubbleGateInv a h b']'(by rw [hbg_inv2]; exact hb) =
                                                  D.gates[b]'hb := by
                                              congr 1; exact hbg_inv2 b
                                            rw [hget_b]; exact hrb
                                      have hxor_h' : (D'.gates[h]'hh').op.isLinearXor = true :=
                                        ((hops' h hh' ((hreads' h hh').mpr (Or.inl rfl))).1 rfl)
                                      have hxor_b' : (D'.gates[b']'hb').op.isLinearXor = true := by
                                        have hrt := (mem_wireRefGates.mp ((hmem' b').mpr (Or.inr rfl))).2
                                        obtain ⟨ht0, hop_eq⟩ := (hops' b' hb' hrt).2 hb'_ne_h
                                        rw [hop_eq]
                                        have hget_b : D.gates[bubbleGateInv a h b']'ht0 = D.gates[b]'hb := by
                                          congr 1; exact hbg_inv2 b
                                        rw [hget_b]; exact hxb
                                      have hpD' : HasPaulProps D'.varCount S D'.eval := by
                                        rw [hvc']; exact hasPaulProps_congr hpD hev'
                                      -- Strictly increasing list with elements `{x, y}` (`x < y`) is `[x, y]`.
                                      have hpair_eq : ∀ (xs : List Nat) (x y : Nat),
                                          xs.Pairwise (· < ·) → x < y →
                                          (∀ t, t ∈ xs ↔ t = x ∨ t = y) → xs = [x, y] := by
                                        intro xs x y hpw hxy hmem
                                        cases xs with
                                        | nil => have := (hmem x).mpr (Or.inl rfl); cases this
                                        | cons p ps =>
                                            rcases List.pairwise_cons.mp hpw with ⟨hp_lt, hpw_ps⟩
                                            cases ps with
                                            | nil =>
                                                have hx := (hmem x).mpr (Or.inl rfl)
                                                have hy := (hmem y).mpr (Or.inr rfl)
                                                simp at hx hy; omega
                                            | cons q qs =>
                                                rcases List.pairwise_cons.mp hpw_ps with ⟨hq_lt, _⟩
                                                have hp_xy := (hmem p).mp List.mem_cons_self
                                                have hq_xy := (hmem q).mp (List.mem_cons_of_mem p List.mem_cons_self)
                                                have hpq : p < q := hp_lt q List.mem_cons_self
                                                have hpe : p = x ∧ q = y := by
                                                  rcases hp_xy with rfl | rfl <;> rcases hq_xy with rfl | rfl <;> omega
                                                cases qs with
                                                | nil => rw [hpe.1, hpe.2]
                                                | cons r _ =>
                                                    have hr_xy := (hmem r).mp
                                                      (List.mem_cons_of_mem p
                                                        (List.mem_cons_of_mem q List.mem_cons_self))
                                                    have hqr : q < r := hq_lt r List.mem_cons_self
                                                    rcases hr_xy with rfl | rfl <;> omega
                                      by_cases hhb : h < b
                                      · have hb'_eq : b' = b := by
                                          dsimp only [b', bubbleGate]
                                          have ha1 : ¬ (b < a) := by omega
                                          have ha2 : b ≠ a := by omega
                                          have ha3 : ¬ (b < h) := by omega
                                          simp [ha1, ha2, ha3]
                                        have hrgD' : wireRefGates D' i = [h, b'] :=
                                          hpair_eq _ h b' (wireRefGates_pairwise_lt D' i) (by omega) hmem'
                                        exact ihD (2 * D'.gates.length - (h + b')) (by omega) D' h b' rfl
                                          (by omega) hwf' hred' hpD' (by omega) hh' hb' (by omega) hrgD' hxor_h' hxor_b'
                                      · have hb'_eq : b' = b - 1 := by
                                          dsimp only [b', bubbleGate]
                                          have ha1 : ¬ (b < a) := by omega
                                          have ha2 : b ≠ a := by omega
                                          have ha3 : b < h := by omega
                                          simp [ha1, ha2, ha3]
                                        have hrgD' : wireRefGates D' i = [b', h] :=
                                          hpair_eq _ b' h (wireRefGates_pairwise_lt D' i) (by omega)
                                            (fun t => by rw [hmem' t, or_comm])
                                        exact ihD (2 * D'.gates.length - (b' + h)) (by omega) D' b' h rfl
                                          (by omega) hwf' hred' hpD' (by omega) hb' hh' (by omega) hrgD' hxor_b' hxor_h'
                              exact hpush2 (2 * C₁.gates.length - (g₁ + g₂)) C₁ g₁ g₂ rfl rfl hwf1 hred1 hp1
                                (Nat.le_refl _) hg₁ hg₂ hg12 hrg hxor1 hxor2

/-! ## Section 3: Flagship `2.5n - O(log n)` Theorems, Linear Upper Bound, Sharpness & Witnesses -/

/-- **Flagship Theorem 1 (Exact `2.5m - 5` Full-Basis Lower Bound, Paul 1977):**
For every `k : Nat` (`m = 2^k` data bits, `n = 2^k + 3k + 2` total inputs), every well-formed
`B_2` circuit `C` computing `paulFn k` satisfies `5 * 2^k ≤ 2 * C.size + 10`, i.e.
`C.size ≥ 2.5 * 2^k - 5`. -/
theorem paul77_exact_2_5m_lower_bound (k : Nat) (C : B2Circuit)
    (hcomp : ComputesB2Slice C (paulFn k) (paulInputLen k)) :
    5 * 2 ^ k ≤ 2 * C.size + 10 := by
  rcases hcomp with ⟨hwf, hvc, heval⟩
  have hp : HasPaulProps C.varCount (List.range (2 ^ k)) C.eval := by
    rw [hvc]
    exact hasPaulProps_congr (paulFn_hasPaulProps k) fun z hz => heval z hz
  have hlb := paul77_active_gate_lower_bound (2 ^ k) (activeGateCount C (List.range (2 ^ k)))
    C (List.range (2 ^ k)) List.length_range rfl hwf hp
  have hle := activeGateCount_le_size C (List.range (2 ^ k))
  rw [List.length_range] at hlb
  omega

/-- **Flagship Theorem 2 (Exact `2.5n - O(log n)` Lower Bound in Total Input Length):**
Expressed directly in terms of the total input length `n = paulInputLen k = 2^k + 3k + 2`,
every well-formed `B_2` circuit computing `paulFn k` satisfies
`5 * n ≤ 2 * C.size + 15 * k + 20`, i.e. `C.size ≥ 2.5 * n - 7.5 * k - 10`. -/
theorem paul77_2_5n_minus_o_n_lower_bound (k : Nat) (C : B2Circuit)
    (hcomp : ComputesB2Slice C (paulFn k) (paulInputLen k)) :
    5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20 := by
  have h := paul77_exact_2_5m_lower_bound k C hcomp
  unfold paulInputLen
  omega

/-- Exponential domination `747 * k + 998 < 2 ^ k` for all `k ≥ 14`. -/
private theorem two_pow_gt_747_mul_add : ∀ k ≥ 14, 747 * k + 998 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ]
      omega

/-- Exponential domination `12 * k + 18 < 2 ^ k` for all `k ≥ 7`. -/
private theorem two_pow_gt_12_mul_add : ∀ k ≥ 7, 12 * k + 18 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ]
      omega

/-- For every `k ≥ 14`, Paul's explicit `B_2` lower bound strictly exceeds `2.49 * n`
(`249 * paulInputLen k < 100 * C.size`). -/
theorem paul77_exceeds_249_hundredths (k : Nat) (hk : 14 ≤ k) (C : B2Circuit)
    (hcomp : ComputesB2Slice C (paulFn k) (paulInputLen k)) :
    249 * paulInputLen k < 100 * C.size := by
  have hlb := paul77_2_5n_minus_o_n_lower_bound k C hcomp
  have hexp := two_pow_gt_747_mul_add k hk
  unfold paulInputLen at hlb ⊢
  omega

/-- For every `k ≥ 7` (`paulInputLen k ≥ 151`), Paul's `B_2` lower bound strictly exceeds
`2 * n` (and therefore strictly improves the `2 * n - 3` full-basis lower bound). -/
theorem paul77_strictly_beats_2n (k : Nat) (hk : 7 ≤ k) (C : B2Circuit)
    (hcomp : ComputesB2Slice C (paulFn k) (paulInputLen k)) :
    2 * paulInputLen k < C.size ∧ 2 * paulInputLen k - 3 < C.size := by
  have hlb := paul77_2_5n_minus_o_n_lower_bound k C hcomp
  have hexp := two_pow_gt_12_mul_add k hk
  unfold paulInputLen at hlb ⊢
  omega

/-! ### Explicit Linear-Size `B_2` Upper Bound for `paulFn k` -/

/-- Well-formedness predicate for a gate list appended on top of `N` primary inputs. -/
def GateListWF (N : Nat) (gs : List B2Gate) : Prop :=
  ∀ i (hi : i < gs.length), (gs[i]'hi).lhs < N + i ∧ (gs[i]'hi).rhs < N + i

/-- Appending a single gate whose inputs lie below `N + gs.length` preserves `GateListWF N`. -/
private theorem gateListWF_append_one {N : Nat} {gs : List B2Gate} {g : B2Gate}
    (hwf : GateListWF N gs) (hl : g.lhs < N + gs.length) (hr : g.rhs < N + gs.length) :
    GateListWF N (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < gs.length
  · rw [List.getElem_append_left hilt]
    exact hwf i hilt
  · have hieq : i = gs.length := by omega
    subst hieq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact ⟨hl, hr⟩

/-- Evaluating `gs ++ [g]` at index `vals.length + gs.length` yields `g.op.eval` on the
evaluated `lhs` and `rhs` wires of `gs`. -/
private theorem evalB2Gates_append_one_last (gs : List B2Gate) (g : B2Gate) (vals : Word) :
    OracleCircuit.lookup (evalB2Gates (gs ++ [g]) vals) (vals.length + gs.length) =
      g.op.eval (OracleCircuit.lookup (evalB2Gates gs vals) g.lhs)
                (OracleCircuit.lookup (evalB2Gates gs vals) g.rhs) := by
  rw [evalB2Gates_append]
  simp only [evalB2Gates, OracleCircuit.lookup]
  rw [← evalB2Gates_length gs vals, List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Truth-table evaluation of `B2Op.andOp`. -/
private theorem eval_andOp (a b : Bool) : B2Op.andOp.eval a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Truth-table evaluation of `B2Op.orOp`. -/
private theorem eval_orOp (a b : Bool) : B2Op.orOp.eval a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Truth-table evaluation of `B2Op.xorOp`. -/
private theorem eval_xorOp (a b : Bool) : B2Op.xorOp.eval a b = xor a b := by
  cases a <;> cases b <;> rfl

/-- Append 3 `B_2` gates computing the 2-to-1 multiplexer `if s then b else a`, returning the
extended gate list and the index of the output wire. -/
def appendMux3 (N : Nat) (gs : List B2Gate) (s a b : Nat) : List B2Gate × Nat :=
  let w0 := N + gs.length
  let w1 := w0 + 1
  let w2 := w0 + 2
  let g0 : B2Gate := ⟨B2Op.andOp, s, b⟩
  let g1 : B2Gate := ⟨B2Op.andOp.flipLeft, s, a⟩
  let g2 : B2Gate := ⟨B2Op.orOp, w0, w1⟩
  (gs ++ [g0, g1, g2], w2)

/-- Specification of `appendMux3`: appends exactly `3` well-formed gates, preserves all prior
wires, and evaluates the returned wire to `if lookup vals s then lookup vals b else lookup vals a`. -/
private theorem appendMux3_spec {N : Nat} {gs : List B2Gate} {s a b : Nat}
    (hwf : GateListWF N gs)
    (hs : s < N + gs.length) (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let res := appendMux3 N gs s a b
    (∃ ext, res.1 = gs ++ ext ∧ ext.length = 3) ∧
    GateListWF N res.1 ∧
    res.2 < N + res.1.length ∧
    ∀ z : Word, z.length = N →
      OracleCircuit.lookup (evalB2Gates res.1 (padInput N z)) res.2 =
        if OracleCircuit.lookup (evalB2Gates gs (padInput N z)) s
        then OracleCircuit.lookup (evalB2Gates gs (padInput N z)) b
        else OracleCircuit.lookup (evalB2Gates gs (padInput N z)) a := by
  dsimp only [appendMux3]
  set g0 : B2Gate := ⟨B2Op.andOp, s, b⟩
  set g1 : B2Gate := ⟨B2Op.andOp.flipLeft, s, a⟩
  set g2 : B2Gate := ⟨B2Op.orOp, N + gs.length, N + gs.length + 1⟩
  have hwf1 : GateListWF N (gs ++ [g0]) := gateListWF_append_one hwf hs hb
  have hwf2 : GateListWF N ((gs ++ [g0]) ++ [g1]) :=
    gateListWF_append_one hwf1 (by simp [g1]; omega) (by simp [g1]; omega)
  have hwf3 : GateListWF N (((gs ++ [g0]) ++ [g1]) ++ [g2]) :=
    gateListWF_append_one hwf2 (by simp [g2]) (by simp [g2]; omega)
  have hassoc : gs ++ [g0, g1, g2] = ((gs ++ [g0]) ++ [g1]) ++ [g2] := by simp [List.append_assoc]
  refine ⟨⟨[g0, g1, g2], rfl, rfl⟩, by rw [hassoc]; exact hwf3, by simp; omega, ?_⟩
  intro z _
  set vals := padInput N z
  have hvlen : vals.length = N := padInput_length N z
  set t0 := evalB2Gates gs vals
  set t1 := evalB2Gates (gs ++ [g0]) vals
  set t2 := evalB2Gates ((gs ++ [g0]) ++ [g1]) vals
  have hpre1 : ∀ w < N + gs.length, OracleCircuit.lookup t1 w = OracleCircuit.lookup t0 w := by
    intro w hw
    dsimp only [t1, t0]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g0] (evalB2Gates gs vals) (by rw [evalB2Gates_length, hvlen]; exact hw)
  have hpre2 : ∀ w < N + gs.length + 1, OracleCircuit.lookup t2 w = OracleCircuit.lookup t1 w := by
    intro w hw
    dsimp only [t2, t1]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g1] (evalB2Gates (gs ++ [g0]) vals)
      (by rw [evalB2Gates_length, hvlen, List.length_append, List.length_singleton]; omega)
  have hv0 : OracleCircuit.lookup t1 (N + gs.length) =
      (OracleCircuit.lookup t0 s && OracleCircuit.lookup t0 b) := by
    dsimp only [t1, t0]
    have h := evalB2Gates_append_one_last gs g0 vals
    rw [hvlen] at h; rw [h]; dsimp only [g0]; exact eval_andOp _ _
  have hv1 : OracleCircuit.lookup t2 (N + gs.length + 1) =
      ((!OracleCircuit.lookup t0 s) && OracleCircuit.lookup t0 a) := by
    dsimp only [t2]
    have h := evalB2Gates_append_one_last (gs ++ [g0]) g1 vals
    have hidx1 : vals.length + (gs ++ [g0]).length = N + gs.length + 1 := by
      rw [hvlen, List.length_append, List.length_singleton]; omega
    rw [← hidx1, h]; dsimp only [g1]
    rw [B2Op.eval_flipLeft, eval_andOp, hpre1 s hs, hpre1 a ha]
  rw [hassoc]
  have hlast := evalB2Gates_append_one_last ((gs ++ [g0]) ++ [g1]) g2 vals
  have hidx : vals.length + ((gs ++ [g0]) ++ [g1]).length = N + gs.length + 2 := by
    rw [hvlen]; simp; omega
  rw [← hidx, hlast]; dsimp only [g2]
  rw [eval_orOp, hpre2 (N + gs.length) (by omega), hv0, hv1]
  cases OracleCircuit.lookup t0 s <;> cases OracleCircuit.lookup t0 a <;>
    cases OracleCircuit.lookup t0 b <;> rfl

/-- Recursive binary multiplexer tree in `B_2` selecting `z[dataOff + stride * bitsToNat z selOff len]`
using exactly `3 * (2 ^ len - 1)` gates. -/
def buildMuxTree (N : Nat) (gs : List B2Gate) (selOff : Nat) :
    Nat → Nat → Nat → List B2Gate × Nat
  | 0, dataOff, _ => (gs, dataOff)
  | len + 1, dataOff, stride =>
      let rEven := buildMuxTree N gs (selOff + 1) len dataOff (2 * stride)
      let rOdd := buildMuxTree N rEven.1 (selOff + 1) len (dataOff + stride) (2 * stride)
      appendMux3 N rOdd.1 selOff rEven.2 rOdd.2

/-- Correctness and exact `3 * (2 ^ len - 1)` gate count of `buildMuxTree`. -/
private theorem buildMuxTree_spec (N : Nat) :
    ∀ (len : Nat) (gs : List B2Gate) (selOff dataOff stride : Nat),
      GateListWF N gs →
      selOff + len ≤ N →
      dataOff + stride * (2 ^ len - 1) < N →
      let res := buildMuxTree N gs selOff len dataOff stride
      (∃ ext, res.1 = gs ++ ext ∧ ext.length = 3 * (2 ^ len - 1)) ∧
      GateListWF N res.1 ∧
      res.2 < N + res.1.length ∧
      ∀ z : Word, z.length = N →
        OracleCircuit.lookup (evalB2Gates res.1 (padInput N z)) res.2 =
          OracleCircuit.lookup z (dataOff + stride * bitsToNat z selOff len) := by
  intro len
  induction len with
  | zero =>
      intro gs selOff dataOff stride hwf _ hdata
      dsimp only [buildMuxTree]
      refine ⟨⟨[], by simp, by simp⟩, hwf, by omega, ?_⟩
      intro z hz
      simp only [bitsToNat, Nat.mul_zero, Nat.add_zero]
      have hpre := evalB2Gates_prefix gs (padInput N z) (i := dataOff) (by rw [padInput_length]; omega)
      rw [hpre, padInput_eq_self hz]
  | succ len ih =>
      intro gs selOff dataOff stride hwf hsel hdata
      dsimp only [buildMuxTree]
      have hpow_pos : 1 ≤ 2 ^ len := Nat.one_le_two_pow
      have hpow_split : 2 ^ (len + 1) - 1 = 1 + 2 * (2 ^ len - 1) := by
        rw [Nat.pow_succ]; omega
      have hmul_split : stride * (2 ^ (len + 1) - 1) = stride + 2 * stride * (2 ^ len - 1) := by
        rw [hpow_split, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm stride 2]
      have hdata_even : dataOff + 2 * stride * (2 ^ len - 1) < N := by omega
      have hdata_odd : dataOff + stride + 2 * stride * (2 ^ len - 1) < N := by omega
      obtain ⟨⟨extE, hgsE, hlenE⟩, hwfE, hwE_lt, hevE⟩ :=
        ih gs (selOff + 1) dataOff (2 * stride) hwf (by omega) hdata_even
      set rE := buildMuxTree N gs (selOff + 1) len dataOff (2 * stride)
      obtain ⟨⟨extO, hgsO, hlenO⟩, hwfO, hwO_lt, hevO⟩ :=
        ih rE.1 (selOff + 1) (dataOff + stride) (2 * stride) hwfE (by omega) hdata_odd
      set rO := buildMuxTree N rE.1 (selOff + 1) len (dataOff + stride) (2 * stride)
      have hlen_rO : rO.1.length = rE.1.length + extO.length := by rw [hgsO, List.length_append]
      obtain ⟨⟨extM, hgsM, hlenM⟩, hwfM, hwM_lt, hevM⟩ :=
        appendMux3_spec hwfO (s := selOff) (a := rE.2) (b := rO.2)
          (by omega) (by omega) hwO_lt
      refine ⟨⟨extE ++ extO ++ extM, ?_, ?_⟩, hwfM, hwM_lt, ?_⟩
      · rw [hgsM, hgsO, hgsE]; simp [List.append_assoc]
      · simp only [List.length_append, hlenE, hlenO, hlenM, Nat.pow_succ]; omega
      · intro z hz
        rw [hevM z hz]
        have hs_val : OracleCircuit.lookup (evalB2Gates rO.1 (padInput N z)) selOff =
            OracleCircuit.lookup z selOff := by
          rw [evalB2Gates_prefix rO.1 (padInput N z) (by rw [padInput_length]; omega),
              padInput_eq_self hz]
        have hE_val : OracleCircuit.lookup (evalB2Gates rO.1 (padInput N z)) rE.2 =
            OracleCircuit.lookup z (dataOff + 2 * stride * bitsToNat z (selOff + 1) len) := by
          rw [hgsO, evalB2Gates_append,
              evalB2Gates_prefix extO (evalB2Gates rE.1 (padInput N z))
                (by rw [evalB2Gates_length, padInput_length]; exact hwE_lt)]
          exact hevE z hz
        have hO_val : OracleCircuit.lookup (evalB2Gates rO.1 (padInput N z)) rO.2 =
            OracleCircuit.lookup z (dataOff + stride + 2 * stride * bitsToNat z (selOff + 1) len) :=
          hevO z hz
        rw [hs_val, hE_val, hO_val]
        simp only [bitsToNat]
        cases OracleCircuit.lookup z selOff with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm 2 stride]
        | true =>
            simp only [↓reduceIte]
            congr 1
            rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 stride]

/-- Explicit linear-size `B_2` circuit computing `paulFn k` with exactly `9 * 2 ^ k - 1` gates. -/
def paulFnCircuit (k : Nat) : B2Circuit :=
  let m := 2 ^ k
  let N := paulInputLen k
  let rA := buildMuxTree N [] m k 0 1
  let rB := buildMuxTree N rA.1 (m + k) k 0 1
  let rC := buildMuxTree N rB.1 (m + 2 * k) k 0 1
  let q1 := m + 3 * k
  let q2 := m + 3 * k + 1
  let base := N + rC.1.length
  -- Compute `lo = xa ⊕ (q2 ∧ xb)` and `hi = (xa ∧ xb) ⊕ (q2 ∧ xc)`, then multiplex on `q1`.
  let g_q2xb : B2Gate := ⟨B2Op.andOp, q2, rB.2⟩
  let g_lo   : B2Gate := ⟨B2Op.xorOp, rA.2, base⟩
  let g_ab   : B2Gate := ⟨B2Op.andOp, rA.2, rB.2⟩
  let g_q2xc : B2Gate := ⟨B2Op.andOp, q2, rC.2⟩
  let g_hi   : B2Gate := ⟨B2Op.xorOp, base + 2, base + 3⟩
  let gsTop := rC.1 ++ [g_q2xb, g_lo, g_ab, g_q2xc, g_hi]
  let rOut := appendMux3 N gsTop q1 (base + 1) (base + 4)
  { varCount := N, gates := rOut.1, out := .wire rOut.2 false }

/-- **Flagship Theorem 3 (Explicit Linear-Size `B_2` Upper Bound for `paulFn k`):**
For every `k : Nat`, `paulFnCircuit k` is a well-formed `B_2` circuit of size
`9 * 2 ^ k - 1 ≤ 9 * 2 ^ k` computing `paulFn k` on `{0,1}^{paulInputLen k}`. -/
theorem paulFnCircuit_spec (k : Nat) :
    (paulFnCircuit k).size = 9 * 2 ^ k - 1 ∧
    ComputesB2Slice (paulFnCircuit k) (paulFn k) (paulInputLen k) := by
  set m := 2 ^ k
  set N := paulInputLen k
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  have hN_def : N = m + 3 * k + 2 := rfl
  have hwf0 : GateListWF N [] := fun i hi => by simp at hi
  obtain ⟨⟨extA, hgsA, hlenA⟩, hwfA, hwA_lt, hevA⟩ :=
    buildMuxTree_spec N k [] m 0 1 hwf0 (by omega) (by omega)
  set rA := buildMuxTree N [] m k 0 1
  obtain ⟨⟨extB, hgsB, hlenB⟩, hwfB, hwB_lt, hevB⟩ :=
    buildMuxTree_spec N k rA.1 (m + k) 0 1 hwfA (by omega) (by omega)
  set rB := buildMuxTree N rA.1 (m + k) k 0 1
  obtain ⟨⟨extC, hgsC, hlenC⟩, hwfC, hwC_lt, hevC⟩ :=
    buildMuxTree_spec N k rB.1 (m + 2 * k) 0 1 hwfB (by omega) (by omega)
  set rC := buildMuxTree N rB.1 (m + 2 * k) k 0 1
  have hlen_rA : rA.1.length = 3 * (m - 1) := by rw [hgsA]; simp [hlenA, m]
  have hlen_rB : rB.1.length = 6 * (m - 1) := by rw [hgsB, List.length_append, hlen_rA, hlenB]; omega
  have hlen_rC : rC.1.length = 9 * (m - 1) := by rw [hgsC, List.length_append, hlen_rB, hlenC]; omega
  set q1 := m + 3 * k
  set q2 := m + 3 * k + 1
  set base := N + rC.1.length
  set g0 : B2Gate := ⟨B2Op.andOp, q2, rB.2⟩
  set g1 : B2Gate := ⟨B2Op.xorOp, rA.2, base⟩
  set g2 : B2Gate := ⟨B2Op.andOp, rA.2, rB.2⟩
  set g3 : B2Gate := ⟨B2Op.andOp, q2, rC.2⟩
  set g4 : B2Gate := ⟨B2Op.xorOp, base + 2, base + 3⟩
  have hwf1 : GateListWF N (rC.1 ++ [g0]) :=
    gateListWF_append_one hwfC (by dsimp only [g0]; omega) (by dsimp only [g0]; omega)
  have hwf2 : GateListWF N ((rC.1 ++ [g0]) ++ [g1]) :=
    gateListWF_append_one hwf1 (by simp [g1]; omega) (by simp [g1, base])
  have hwf3 : GateListWF N (((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) :=
    gateListWF_append_one hwf2 (by simp [g2]; omega) (by simp [g2]; omega)
  have hwf4 : GateListWF N ((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) :=
    gateListWF_append_one hwf3 (by simp [g3]; omega) (by simp [g3]; omega)
  have hwf5 : GateListWF N (((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4]) :=
    gateListWF_append_one hwf4 (by simp [g4, base]; omega) (by simp [g4, base]; omega)
  have htop_assoc : rC.1 ++ [g0, g1, g2, g3, g4] =
      ((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) ++ [g4] := by simp [List.append_assoc]
  set gsTop := rC.1 ++ [g0, g1, g2, g3, g4]
  have hwfTop : GateListWF N gsTop := by rw [htop_assoc]; exact hwf5
  have hlenTop : gsTop.length = rC.1.length + 5 := by simp [gsTop]
  obtain ⟨⟨extM, hgsM, hlenM⟩, hwfM, hwM_lt, hevM⟩ :=
    appendMux3_spec hwfTop (s := q1) (a := base + 1) (b := base + 4)
      (by omega) (by omega) (by omega)
  set rOut := appendMux3 N gsTop q1 (base + 1) (base + 4)
  have hsz : rOut.1.length = 9 * m - 1 := by
    rw [hgsM, List.length_append, hlenTop, hlen_rC, hlenM]; omega
  refine ⟨hsz, ⟨⟨by simp only [paulFnCircuit, B2Out.valid]; exact decide_eq_true hwM_lt,
    fun i => hwfM i.1 i.2⟩, rfl, ?_⟩⟩
  intro z hz
  change (B2Out.wire rOut.2 false).eval (evalB2Gates rOut.1 (padInput N z)) = paulFn k z
  simp only [B2Out.eval, Bool.xor_false]
  rw [hevM z hz]
  set vals := padInput N z
  have hvlen : vals.length = N := padInput_length N z
  set tC := evalB2Gates rC.1 vals
  have htC_len : tC.length = base := by rw [evalB2Gates_length, hvlen]
  have hA_tC : OracleCircuit.lookup tC rA.2 = OracleCircuit.lookup z (bitsToNat z m k) := by
    dsimp only [tC]
    rw [hgsC, hgsB, List.append_assoc, evalB2Gates_append,
        evalB2Gates_prefix (extB ++ extC) (evalB2Gates rA.1 vals)
          (by rw [evalB2Gates_length, hvlen]; exact hwA_lt)]
    simpa [Nat.zero_add, Nat.one_mul] using hevA z hz
  have hB_tC : OracleCircuit.lookup tC rB.2 = OracleCircuit.lookup z (bitsToNat z (m + k) k) := by
    dsimp only [tC]
    rw [hgsC, evalB2Gates_append,
        evalB2Gates_prefix extC (evalB2Gates rB.1 vals)
          (by rw [evalB2Gates_length, hvlen]; exact hwB_lt)]
    simpa [Nat.zero_add, Nat.one_mul] using hevB z hz
  have hC_tC : OracleCircuit.lookup tC rC.2 = OracleCircuit.lookup z (bitsToNat z (m + 2 * k) k) := by
    simpa [Nat.zero_add, Nat.one_mul] using hevC z hz
  have hq2_tC : OracleCircuit.lookup tC q2 = OracleCircuit.lookup z q2 := by
    dsimp only [tC]
    rw [evalB2Gates_prefix rC.1 vals (by rw [hvlen]; omega)]
    dsimp only [vals]; rw [padInput_eq_self hz]
  have hq1_top : OracleCircuit.lookup (evalB2Gates gsTop vals) q1 = OracleCircuit.lookup z q1 := by
    rw [evalB2Gates_prefix gsTop vals (by rw [hvlen]; omega)]
    dsimp only [vals]; rw [padInput_eq_self hz]
  -- Evaluate each of the 5 top gates step by step.
  set t1 := evalB2Gates (rC.1 ++ [g0]) vals
  set t2 := evalB2Gates ((rC.1 ++ [g0]) ++ [g1]) vals
  set t3 := evalB2Gates (((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) vals
  set t4 := evalB2Gates ((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) vals
  set t5 := evalB2Gates gsTop vals
  have hp1 : ∀ w < base, OracleCircuit.lookup t1 w = OracleCircuit.lookup tC w := fun w hw => by
    dsimp only [t1, tC]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g0] tC (by rw [htC_len]; exact hw)
  have hp2 : ∀ w < base + 1, OracleCircuit.lookup t2 w = OracleCircuit.lookup t1 w := fun w hw => by
    dsimp only [t2, t1]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g1] t1 (by rw [evalB2Gates_length, hvlen]; simp; omega)
  have hp3 : ∀ w < base + 2, OracleCircuit.lookup t3 w = OracleCircuit.lookup t2 w := fun w hw => by
    dsimp only [t3, t2]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g2] t2 (by rw [evalB2Gates_length, hvlen]; simp; omega)
  have hp4 : ∀ w < base + 3, OracleCircuit.lookup t4 w = OracleCircuit.lookup t3 w := fun w hw => by
    dsimp only [t4, t3]; rw [evalB2Gates_append]
    exact evalB2Gates_prefix [g3] t3 (by rw [evalB2Gates_length, hvlen]; simp; omega)
  have hp5 : ∀ w < base + 4, OracleCircuit.lookup t5 w = OracleCircuit.lookup t4 w := fun w hw => by
    dsimp only [t5]; rw [htop_assoc, evalB2Gates_append]
    exact evalB2Gates_prefix [g4] t4 (by rw [evalB2Gates_length, hvlen]; simp; omega)
  have hv0 : OracleCircuit.lookup t1 base =
      (OracleCircuit.lookup z q2 && OracleCircuit.lookup z (bitsToNat z (m + k) k)) := by
    have h := evalB2Gates_append_one_last rC.1 g0 vals
    rw [hvlen] at h; change OracleCircuit.lookup t1 (N + rC.1.length) = _; rw [h]
    dsimp only [g0]; rw [eval_andOp, hq2_tC, hB_tC]
  have hv1 : OracleCircuit.lookup t2 (base + 1) =
      xor (OracleCircuit.lookup z (bitsToNat z m k))
          (OracleCircuit.lookup z q2 && OracleCircuit.lookup z (bitsToNat z (m + k) k)) := by
    have h := evalB2Gates_append_one_last (rC.1 ++ [g0]) g1 vals
    have hlen : vals.length + (rC.1 ++ [g0]).length = base + 1 := by
      rw [hvlen]; simp [base]; omega
    rw [← hlen, h]; dsimp only [g1]
    rw [eval_xorOp, hp1 rA.2 (by omega), hA_tC, hv0]
  have hv2 : OracleCircuit.lookup t3 (base + 2) =
      (OracleCircuit.lookup z (bitsToNat z m k) && OracleCircuit.lookup z (bitsToNat z (m + k) k)) := by
    have h := evalB2Gates_append_one_last ((rC.1 ++ [g0]) ++ [g1]) g2 vals
    have hlen : vals.length + ((rC.1 ++ [g0]) ++ [g1]).length = base + 2 := by
      rw [hvlen]; simp [base]; omega
    rw [← hlen, h]; dsimp only [g2]
    rw [eval_andOp, hp2 rA.2 (by omega), hp1 rA.2 (by omega), hA_tC,
        hp2 rB.2 (by omega), hp1 rB.2 (by omega), hB_tC]
  have hv3 : OracleCircuit.lookup t4 (base + 3) =
      (OracleCircuit.lookup z q2 && OracleCircuit.lookup z (bitsToNat z (m + 2 * k) k)) := by
    have h := evalB2Gates_append_one_last (((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) g3 vals
    have hlen : vals.length + (((rC.1 ++ [g0]) ++ [g1]) ++ [g2]).length = base + 3 := by
      rw [hvlen]; simp [base]; omega
    rw [← hlen, h]; dsimp only [g3]
    rw [eval_andOp, hp3 q2 (by omega), hp2 q2 (by omega), hp1 q2 (by omega), hq2_tC,
        hp3 rC.2 (by omega), hp2 rC.2 (by omega), hp1 rC.2 (by omega), hC_tC]
  have hv4 : OracleCircuit.lookup t5 (base + 4) =
      xor (OracleCircuit.lookup z (bitsToNat z m k) && OracleCircuit.lookup z (bitsToNat z (m + k) k))
          (OracleCircuit.lookup z q2 && OracleCircuit.lookup z (bitsToNat z (m + 2 * k) k)) := by
    dsimp only [t5]; rw [htop_assoc]
    have h := evalB2Gates_append_one_last ((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]) g4 vals
    have hlen : vals.length + ((((rC.1 ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3]).length = base + 4 := by
      rw [hvlen]; simp [base]; omega
    rw [← hlen, h]; dsimp only [g4]
    rw [eval_xorOp, hp4 (base + 2) (by omega), hv2, hv3]
  have hlo : OracleCircuit.lookup t5 (base + 1) =
      xor (OracleCircuit.lookup z (bitsToNat z m k))
          (OracleCircuit.lookup z q2 && OracleCircuit.lookup z (bitsToNat z (m + k) k)) := by
    rw [hp5 (base + 1) (by omega), hp4 (base + 1) (by omega), hp3 (base + 1) (by omega), hv1]
  rw [hq1_top, hlo, hv4]
  dsimp only [paulFn, q1, q2, m]
  cases OracleCircuit.lookup z (2 ^ k + 3 * k) <;>
    cases OracleCircuit.lookup z (2 ^ k + 3 * k + 1) <;> simp

/-- `HasB2Size` corollary: `paulFn k` admits an explicit `B_2` circuit of size `≤ 9 * 2 ^ k`. -/
theorem paulFn_hasB2Size_linear (k : Nat) :
    HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k) :=
  ⟨paulFnCircuit k, by rw [(paulFnCircuit_spec k).1]; omega, (paulFnCircuit_spec k).2⟩

/-! ### Sharpness Contrast: `(n - 1)`-Gate `B_2` Upper Bound for `parity` -/

/-- Recursive `XOR`-chain gate list over primary inputs `0, …, j` in an `n`-input `B_2` circuit. -/
def parityChainGates (n : Nat) : Nat → List B2Gate
  | 0 => []
  | 1 => [⟨B2Op.xorOp, 0, 1⟩]
  | j + 2 => parityChainGates n (j + 1) ++ [⟨B2Op.xorOp, n + j, j + 2⟩]

/-- Length of `parityChainGates n k` is `k`. -/
private theorem parityChainGates_length (n k : Nat) : (parityChainGates n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ j => simp only [parityChainGates, List.length_append, List.length_singleton, ih]

/-- Well-formedness of `parityChainGates n k` whenever `k < n`. -/
private theorem parityChainGates_wf (n : Nat) :
    ∀ k < n, GateListWF n (parityChainGates n k) := by
  intro k
  induction k with
  | zero => intro _ i hi; simp [parityChainGates] at hi
  | succ k ih =>
      intro hk
      cases k with
      | zero =>
          intro i hi
          simp only [parityChainGates, List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0; simp [parityChainGates]
          omega
      | succ j =>
          have hwfj := ih (by omega)
          have hlenj := parityChainGates_length n (j + 1)
          exact gateListWF_append_one hwfj (by simp [hlenj]) (by simp [hlenj]; omega)

/-- Evaluation of `parity` on a prefix of length `k + 1` via `parityChainGates`. -/
private theorem parity_take_succ (z : Word) (j : Nat) (hj : j < z.length) :
    parity (z.take (j + 1)) = xor (parity (z.take j)) (OracleCircuit.lookup z j) := by
  induction z generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
      cases j with
      | zero =>
          simp only [List.take_succ_cons, List.take_zero, parity_cons, parity_nil,
            OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
            Bool.xor_false, Bool.false_xor]
      | succ j =>
          simp only [List.take_succ_cons, parity_cons]
          rw [ih j (by simp at hj; omega), Bool.xor_assoc]
          rfl

/-- Evaluating `parityChainGates n k` (`1 ≤ k < n`) places `parity (z.take (k + 1))` on wire
`n + k - 1`. -/
private theorem parityChainGates_eval (n : Nat) (z : Word) (hz : z.length = n) :
    ∀ k, 1 ≤ k → k < n →
      OracleCircuit.lookup (evalB2Gates (parityChainGates n k) (padInput n z)) (n + k - 1) =
        parity (z.take (k + 1)) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp only [parityChainGates, evalB2Gates, padInput_eq_self hz, OracleCircuit.lookup]
          rw [List.getElem?_append_right (by omega)]
          have hsub : n + 1 - 1 - z.length = 0 := by omega
          rw [hsub, List.getElem?_cons_zero, Option.getD_some]
          have h0 : 0 < z.length := by omega
          have h1 : 1 < z.length := by omega
          rw [parity_take_succ z 1 h1, parity_take_succ z 0 h0]
          simp only [List.take_zero, parity_nil, Bool.false_xor, B2Op.xorOp, B2Op.eval,
            OracleCircuit.lookup]
          cases (z[0]?.getD false) <;> cases (z[1]?.getD false) <;> rfl
      | succ j =>
          have hlenj := parityChainGates_length n (j + 1)
          have hprev := ih (by omega) (by omega)
          have hlast := evalB2Gates_append_one_last (parityChainGates n (j + 1))
            ⟨B2Op.xorOp, n + j, j + 2⟩ (padInput n z)
          rw [padInput_length, hlenj] at hlast
          have hidx : n + (j + 1 + 1) - 1 = n + (j + 1) := by omega
          rw [hidx, parityChainGates, hlast]
          have hpre_in : OracleCircuit.lookup
              (evalB2Gates (parityChainGates n (j + 1)) (padInput n z)) (j + 2) =
              OracleCircuit.lookup z (j + 2) := by
            rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega), padInput_eq_self hz]
          have hidx2 : n + (j + 1) - 1 = n + j := by omega
          rw [hidx2] at hprev
          rw [eval_xorOp, hprev, hpre_in, parity_take_succ z (j + 2) (by omega)]

/-- Explicit `(n - 1)`-gate `B_2` circuit computing `parity` on `{0,1}^n`. -/
def parityB2Circuit (n : Nat) : B2Circuit :=
  match n with
  | 0 => { varCount := 0, gates := [], out := .const false }
  | 1 => { varCount := 1, gates := [], out := .wire 0 false }
  | k + 2 =>
      { varCount := k + 2
        gates := parityChainGates (k + 2) (k + 1)
        out := .wire (k + 2 + k) false }

/-- **Sharpness Contrast (`B_2` Parity Upper Bound):**
For every `n : Nat`, `parityB2Circuit n` is a well-formed `B_2` circuit of size `n - 1`
computing `parity` on `{0,1}^n`, demonstrating that `XOR` collapses `parity` from `3n - 3`
in `U_2` to `n - 1` in `B_2` and that nonlinear `AND`/`XOR` mixing is essential for `2.5n`. -/
theorem parityB2Circuit_spec (n : Nat) :
    (parityB2Circuit n).size = n - 1 ∧
    ComputesB2Slice (parityB2Circuit n) parity n := by
  cases n with
  | zero =>
      refine ⟨rfl, ⟨⟨by trivial, fun i => by cases i.2⟩, rfl, ?_⟩⟩
      intro z hz; cases z with
      | nil => rfl
      | cons _ _ => simp at hz
  | succ m =>
      cases m with
      | zero =>
          refine ⟨rfl, ⟨⟨by decide, fun i => by cases i.2⟩, rfl, ?_⟩⟩
          intro z hz
          cases z with
          | nil => simp at hz
          | cons b bs =>
              cases bs with
              | cons _ _ => simp at hz
              | nil =>
                  simp [parityB2Circuit, B2Circuit.eval, B2Out.eval, evalB2Gates, padInput,
                    OracleCircuit.lookup]
      | succ k =>
          have hlen := parityChainGates_length (k + 2) (k + 1)
          have hwf := parityChainGates_wf (k + 2) (k + 1) (by omega)
          refine ⟨by simp [parityB2Circuit, B2Circuit.size, hlen],
            ⟨⟨by simp [parityB2Circuit, B2Out.valid, hlen], fun i => hwf i.1 i.2⟩, rfl, ?_⟩⟩
          intro z hz
          simp only [parityB2Circuit, B2Circuit.eval, B2Out.eval, Bool.xor_false]
          have hev := parityChainGates_eval (k + 2) z hz (k + 1) (by omega) (by omega)
          have hidx : k + 2 + (k + 1) - 1 = k + 2 + k := by omega
          rw [hidx] at hev
          rw [hev, List.take_of_length_le (by omega)]

/-- `HasB2Size` corollary: `parity` has `B_2` circuit size at most `n - 1`. -/
theorem parity_hasB2Size_n_sub_one (n : Nat) : HasB2Size parity n (n - 1) :=
  ⟨parityB2Circuit n, by rw [(parityB2Circuit_spec n).1], (parityB2Circuit_spec n).2⟩

/-! ### Executable `decide` Witnesses -/

/-- Executable `decide` witness verifying all four control modes of `paulFn 1` on concrete inputs. -/
theorem paulFn_k1_witness :
    paulFn 1 [true, false, false, true, false, false, false] = true ∧
    paulFn 1 [true, false, false, true, false, false, true] = true ∧
    paulFn 1 [true, false, false, true, false, true, false] = false ∧
    paulFn 1 [true, true, false, true, true, true, true] = false := by
  decide

/-- Executable `decide` witness checking `paulFn 2` and `paulFnCircuit 2` agreement across all
four control modes `(q1, q2) ∈ {0,1}^2` on a concrete `12`-bit input. -/
theorem paulFn_k2_witness :
    let base := [true, false, true, true, false, false, true, false, true, true]
    (paulFnCircuit 2).size = 35 ∧
    (paulFnCircuit 2).eval (base ++ [false, false]) = paulFn 2 (base ++ [false, false]) ∧
    (paulFnCircuit 2).eval (base ++ [false, true]) = paulFn 2 (base ++ [false, true]) ∧
    (paulFnCircuit 2).eval (base ++ [true, false]) = paulFn 2 (base ++ [true, false]) ∧
    (paulFnCircuit 2).eval (base ++ [true, true]) = paulFn 2 (base ++ [true, true]) := by
  decide

/-- Executable `decide` witness verifying the `16`-gate `B_2` partition (`2 + 4 + 2 + 8`) and
the blocking-constant characterization of every `AND`-type gate. -/
theorem b2Op_classification_witness :
    allConstB2Ops.length = 2 ∧
    allUnaryB2Ops.length = 4 ∧
    allLinearXorB2Ops.length = 2 ∧
    allAndTypeB2Ops.length = 8 ∧
    allAndTypeB2Ops.all (fun op =>
      (op.fixLeft op.andFixLeftVal).isConst && (op.fixRight op.andFixRightVal).isConst) = true := by
  decide

/-- Executable `decide` witness showing a single blocking restriction `x_0 := false` followed
by `simplify` eliminates `3` gates from a concrete `3`-gate `AND`-cascade `B_2` circuit. -/
theorem gate_elim_step_witness :
    let C : B2Circuit :=
      { varCount := 3
        gates := [⟨B2Op.andOp, 0, 1⟩, ⟨B2Op.andOp, 3, 2⟩, ⟨B2Op.xorOp, 3, 4⟩]
        out := .wire 5 false }
    C.size = 3 ∧ ((C.restrictVarKeep 0 false).simplify).size = 0 := by
  decide

/-! ### Complete Paul (1977) Theorem Package -/

/-- **Complete Paul (1977) `2.5n - O(log n)` Full-Basis Circuit Lower Bound Package:**
Bundles the exact `2.5m - 5` lower bound, the `2.5n - 7.5k - 10` total-input-length bound,
the `> 2.49n` (`k ≥ 14`) and `> 2n` (`k ≥ 7`) separation corollaries, the explicit `9 * 2^k - 1`
linear-size `B_2` upper bound for `paulFn k`, and the `(n - 1)`-gate `B_2` parity sharpness bound. -/
theorem paul77_2_5n_circuit_lower_bound_package :
    (∀ (k : Nat) (C : B2Circuit),
      ComputesB2Slice C (paulFn k) (paulInputLen k) → 5 * 2 ^ k ≤ 2 * C.size + 10) ∧
    (∀ (k : Nat) (C : B2Circuit),
      ComputesB2Slice C (paulFn k) (paulInputLen k) →
        5 * paulInputLen k ≤ 2 * C.size + 15 * k + 20) ∧
    (∀ (k : Nat), 14 ≤ k → ∀ (C : B2Circuit),
      ComputesB2Slice C (paulFn k) (paulInputLen k) → 249 * paulInputLen k < 100 * C.size) ∧
    (∀ (k : Nat), 7 ≤ k → ∀ (C : B2Circuit),
      ComputesB2Slice C (paulFn k) (paulInputLen k) →
        2 * paulInputLen k < C.size ∧ 2 * paulInputLen k - 3 < C.size) ∧
    (∀ k : Nat, HasB2Size (paulFn k) (paulInputLen k) (9 * 2 ^ k)) ∧
    (∀ n : Nat, HasB2Size parity n (n - 1)) :=
  ⟨paul77_exact_2_5m_lower_bound,
   paul77_2_5n_minus_o_n_lower_bound,
   paul77_exceeds_249_hundredths,
   paul77_strictly_beats_2n,
   paulFn_hasB2Size_linear,
   parity_hasB2Size_n_sub_one⟩

end PNP.Paul77
