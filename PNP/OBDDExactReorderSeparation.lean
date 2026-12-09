/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OBDDReorderPHPAndSeparation
import PNP.BPSLovaszSchrijverLowerBounds

/-!
# Strict Separation `OBDD(∧) ⊊_p OBDD(∧, reorder)` via Shifted Parity Matching

Establishes the unconditional exponential proof-system separation between weakening-free fixed-order
`OBDD(∧)` and projection-free dynamic `OBDD(∧, reorder)` (Itsykson, Knop, Romashchenko, & Sokolov
2020, `doi:10.1017/jsl.2019.53`):

1. **Shifted Parity-Matching Family (`exactReorderSepCNF m`):**
   - On `5 * m` variables (`x, y, p, q, z`), combines `⋁_s z_s` with `m` shift-guarded parity-matching
     contradictions `rsShiftCNF m hm s`, each evaluating identically to `¬z_s`.
2. **All-Orders Exponential Lower Bound for Fixed-Order `OBDD(∧)`
   (`obddConjExact_exactReorderSep_exp_lb`):**
   - For every `m ≥ 8`, every fixed permutation `τ : Equiv.Perm (Fin (5 * m))`, and every
     `OBDDConjExactProof τ (exactReorderSepCNF m)`, cyclic-shift averaging and minimal-unsatisfiability
     deletion witnesses force `2 ^ (m / 4 - 2) ≤ P.totalSize`.
3. **Polynomial Dynamic `OBDD(∧, reorder)` Refutation & Strict Separation
   (`obddReorderConj_exactReorderSep_poly_refutation`,
   `obddConjExact_strictly_weaker_than_obddReorderConj`):**
   - Compiles each shift block into a `64`-state layered DFA OBDD under `rsOrder m hm s`, transports
     `[¬z_s]` to `Equiv.refl` via `reorderConjFamily_along_adjSwapChain`, and peels `⋁_s z_s` in total
     OBDD size `≤ 2500 * (m + 1) ^ 4`, proving `OBDD(∧) ⊊_p OBDD(∧, reorder)`.
4. **Tree-Like Multi-Order `OBDD(∧, w, r_ℓ)` NOF Lower Bounds (`BIKRS '21`,
   `doi:10.1145/3468855`):**
   - Formalizes `TreeOBDDWeakReorderTree` / `TreeOBDDWeakReorderProof`, proves soundness, proves
     simultaneous `ℓ`-order cut separation (`multi_order_simultaneous_separation`), compiles
     cut-separable trees into `k`-party NOF protocols (`treeOBDDWeakReorder_to_nof_protocol`), and
     deduces unconditional lower bounds on `GIP_{n, m + 1}`, arbitrary-order `ℓ`-reordering `IP₂`,
     and general pure CNFs.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDExactReorderSeparation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_append exp_dominates_poly)
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.ReadOnceNBPProofCore
open PNP.OBDDReorderPHPAndSeparation
open PNP.DegreeKThresholdAndCCProofCore (CommModel NOFProtocol nofBind nofModel nofSend
  nofSend_eval nofSend_cost SemTree axLine AxFalse Refutation
  TccRefutation SolvesSearch tcc_size_protocol tcc_size_lb_of_search_lb)
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain NOFView nofViewOf nofMap nofMap_eval nofMap_cost
  two_pow_double_clog_mul_le_three_pow)
open PNP.BPSNOFDiscrepancyAndGIPBounds (gip ip_nof_comm_lb gip3_nof_comm_lb gip_nof_comm_lb)

private theorem rs_cnfSize_le_mul_max {n : Nat} (F : CNF n) (B : Nat) (hB : ∀ c ∈ F, c.length ≤ B) :
    cnfSize F ≤ F.length * (B + 1) := by
  induction F with
  | nil => simp [cnfSize]
  | cons c cs ih =>
      simp only [cnfSize, List.length_cons, Nat.succ_mul]
      have h1 := hB c List.mem_cons_self
      have h2 := ih (fun d hd => hB d (List.mem_cons_of_mem _ hd))
      omega

private theorem rs_parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool), (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | v :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (rs_parityClausesAux_length_le vs (!target))
        (rs_parityClausesAux_length_le vs target)

/-! ## Section 3: Strict Separation `OBDD(∧) ⊊_p OBDD(∧, reorder)` via Shifted Parity Matching -/

/-- First `x`-block variable `x_i` (`0 ≤ i < m`) in `exactReorderSepCNF m`. -/
def rsX (m : Nat) (i : Fin m) : Fin (5 * m) := ⟨i.val, by omega⟩

/-- Second `y`-block variable `y_j` (`0 ≤ j < m`) in `exactReorderSepCNF m`. -/
def rsY (m : Nat) (j : Fin m) : Fin (5 * m) := ⟨m + j.val, by omega⟩

/-- Prefix-parity accumulator `p_i` for `x_0 ⊕ ... ⊕ x_i`. -/
def rsP (m : Nat) (i : Fin m) : Fin (5 * m) := ⟨2 * m + i.val, by omega⟩

/-- Prefix-parity accumulator `q_i` for `y_s ⊕ ... ⊕ y_{(i+s)%m}`. -/
def rsQ (m : Nat) (i : Fin m) : Fin (5 * m) := ⟨3 * m + i.val, by omega⟩

/-- Shift selector variable `z_s` (`0 ≤ s < m`). -/
def rsZ (m : Nat) (s : Fin m) : Fin (5 * m) := ⟨4 * m + s.val, by omega⟩

/-- Cyclic shift `(i + s) mod m` on `Fin m`. -/
def rsShift (m : Nat) (i s : Fin m) : Fin m :=
  ⟨(i.val + s.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Inverse cyclic shift `(j + m - s) mod m` on `Fin m`. -/
def rsUnshift (m : Nat) (j s : Fin m) : Fin m :=
  ⟨(j.val + m - s.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

private theorem rsUnshift_rsShift {m : Nat} (i s : Fin m) : rsUnshift m (rsShift m i s) s = i := by
  apply Fin.ext; dsimp only [rsUnshift, rsShift]
  have hi := i.isLt; have hs := s.isLt
  by_cases h : i.val + s.val < m
  · rw [Nat.mod_eq_of_lt h, show i.val + s.val + m - s.val = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show (i.val + s.val) % m = i.val + s.val - m by
        have := Nat.mod_eq_sub_mod (by omega : m ≤ i.val + s.val)
        rw [this, Nat.mod_eq_of_lt (by omega)],
      show i.val + s.val - m + m - s.val = i.val by omega, Nat.mod_eq_of_lt hi]

private theorem rsShift_rsUnshift {m : Nat} (j s : Fin m) : rsShift m (rsUnshift m j s) s = j := by
  apply Fin.ext; dsimp only [rsUnshift, rsShift]
  have hj := j.isLt; have hs := s.isLt
  by_cases h : j.val < s.val
  · have hin : (j.val + m - s.val) % m = j.val + m - s.val := Nat.mod_eq_of_lt (by omega)
    rw [hin, show j.val + m - s.val + s.val = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hin : (j.val + m - s.val) % m = j.val - s.val := by
      rw [show j.val + m - s.val = (j.val - s.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hin, show j.val - s.val + s.val = j.val by omega, Nat.mod_eq_of_lt hj]

private def rsGuard (m : Nat) (s : Fin m) (c : Clause (5 * m)) : Clause (5 * m) :=
  ⟨rsZ m s, false⟩ :: c

/-- Positive matching clause `¬z_s ∨ ¬x_i ∨ y_{(i+s)%m}`. -/
def rsMatchPos (m : Nat) (s i : Fin m) : Clause (5 * m) :=
  [⟨rsZ m s, false⟩, ⟨rsX m i, false⟩, ⟨rsY m (rsShift m i s), true⟩]

/-- Negative matching clause `¬z_s ∨ x_i ∨ ¬y_{(i+s)%m}`. -/
def rsMatchNeg (m : Nat) (s i : Fin m) : Clause (5 * m) :=
  [⟨rsZ m s, false⟩, ⟨rsX m i, true⟩, ⟨rsY m (rsShift m i s), false⟩]

/-- Guarded `p`-chain parity clauses at step `i` for shift `s`. -/
def rsPClauses (m : Nat) (s i : Fin m) : CNF (5 * m) :=
  if h0 : i.val = 0 then
    (parityClausesAux [rsP m i, rsX m i] false).map (rsGuard m s)
  else
    (parityClausesAux [rsP m i, rsP m ⟨i.val - 1, by omega⟩, rsX m i] false).map (rsGuard m s)

/-- Guarded `q`-chain parity clauses at step `i` for shift `s`. -/
def rsQClauses (m : Nat) (s i : Fin m) : CNF (5 * m) :=
  if h0 : i.val = 0 then
    (parityClausesAux [rsQ m i, rsY m (rsShift m i s)] false).map (rsGuard m s)
  else
    (parityClausesAux [rsQ m i, rsQ m ⟨i.val - 1, by omega⟩, rsY m (rsShift m i s)] false).map
      (rsGuard m s)

/-- Block `i` clauses for shift `s` (`Match` + `p`-step + `q`-step). -/
def rsBlockClauses (m : Nat) (s i : Fin m) : CNF (5 * m) :=
  [rsMatchPos m s i, rsMatchNeg m s i] ++ rsPClauses m s i ++ rsQClauses m s i

/-- Final guarded parity-contradiction clauses `¬z_s ∨ (p_{m-1} ⊕ q_{m-1})` for shift `s`. -/
def rsFinalClauses (m : Nat) (hm : 0 < m) (s : Fin m) : CNF (5 * m) :=
  (parityClausesAux [rsP m ⟨m - 1, by omega⟩, rsQ m ⟨m - 1, by omega⟩] true).map (rsGuard m s)

/-- Complete guarded clause block for shift `s`, evaluating identically to `¬z_s`. -/
def rsShiftCNF (m : Nat) (hm : 0 < m) (s : Fin m) : CNF (5 * m) :=
  (List.finRange m).flatMap (rsBlockClauses m s) ++ rsFinalClauses m hm s

/-- Selector totality clause `z_0 ∨ z_1 ∨ ... ∨ z_{m-1}`. -/
def rsTotClause (m : Nat) : Clause (5 * m) :=
  (List.finRange m).map fun s => ⟨rsZ m s, true⟩

/-- **Shifted Parity-Matching Separation Formula (`exactReorderSepCNF m`):**
On `5 * m` variables (`x, y, p, q, z`), combines `⋁_s z_s` with `m` shift-guarded parity-matching
contradictions `rsShiftCNF m hm s`. Every fixed-order `OBDD(∧)` refutation requires size
`≥ 2 ^ (m / 4 - 2)`, while `OBDD(∧, reorder)` refutes it in size `O(m ^ 4)`. -/
def exactReorderSepCNF (m : Nat) : CNF (5 * m) :=
  if hm : 0 < m then rsTotClause m :: (List.finRange m).flatMap (rsShiftCNF m hm) else []

private theorem rsGuard_eval {m : Nat} (s : Fin m) (c : Clause (5 * m)) (x : Assignment (5 * m)) :
    (rsGuard m s c).eval x = (!x (rsZ m s) || c.eval x) := by
  simp only [rsGuard, Clause.eval, List.any_cons, Lit.eval]
  cases x (rsZ m s) <;> rfl

private theorem rsShiftCNF_eval {m : Nat} (hm : 0 < m) (s : Fin m) (x : Assignment (5 * m)) :
    (rsShiftCNF m hm s).eval x = !x (rsZ m s) := by
  cases hzs : x (rsZ m s) with
  | false =>
      rw [Bool.not_false, CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.mp hc with hb | hf
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
        rcases List.mem_append.mp hci with hmp | hq
        · rcases List.mem_append.mp hmp with hm' | hp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl <;>
              simp [rsMatchPos, rsMatchNeg, Clause.eval, Lit.eval, hzs]
          · dsimp only [rsPClauses] at hp; split_ifs at hp
            · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hp; simp [rsGuard_eval, hzs]
            · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hp; simp [rsGuard_eval, hzs]
        · dsimp only [rsQClauses] at hq; split_ifs at hq
          · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hq; simp [rsGuard_eval, hzs]
          · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hq; simp [rsGuard_eval, hzs]
      · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hf; simp [rsGuard_eval, hzs]
  | true =>
      rw [Bool.not_true]; cases hev : (rsShiftCNF m hm s).eval x; · rfl
      exfalso
      have hall := (CNF.eval_eq_true_iff _ _).mp hev
      have hxy : ∀ i : Fin m, x (rsX m i) = x (rsY m (rsShift m i s)) := fun i => by
        have h1 := hall (rsMatchPos m s i) (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩))
        have h2 := hall (rsMatchNeg m s i) (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_append_left _
            (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩))
        simp only [rsMatchPos, rsMatchNeg, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, hzs] at h1 h2
        cases hxi : x (rsX m i) <;> cases hyi : x (rsY m (rsShift m i s)) <;>
          simp_all
      have hguard_sat : ∀ (cs : CNF (5 * m)),
          (∀ c ∈ cs.map (rsGuard m s), c ∈ rsShiftCNF m hm s) → cs.eval x = true := fun cs hsub =>
        (CNF.eval_eq_true_iff _ _).mpr fun c hc => by
          have h1 := hall (rsGuard m s c) (hsub _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
          rw [rsGuard_eval, hzs] at h1; simpa using h1
      have hpq : ∀ k (hk : k < m), x (rsP m ⟨k, hk⟩) = x (rsQ m ⟨k, hk⟩) := by
        intro k; induction k with
        | zero =>
            intro hk
            have hp0 := hguard_sat (parityClausesAux [rsP m ⟨0, hk⟩, rsX m ⟨0, hk⟩] false) fun c hc =>
              List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨0, hk⟩, List.mem_finRange _,
                List.mem_append_left _ (List.mem_append_right _ (by simpa [rsPClauses] using hc))⟩)
            have hq0 := hguard_sat (parityClausesAux [rsQ m ⟨0, hk⟩, rsY m (rsShift m ⟨0, hk⟩ s)] false)
              fun c hc => List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨0, hk⟩, List.mem_finRange _,
                List.mem_append_right _ (by simpa [rsQClauses] using hc)⟩)
            rw [parityClausesAux_eval] at hp0 hq0
            simp only [xorList, Bool.xor_false, beq_iff_eq] at hp0 hq0
            have h0 := hxy ⟨0, hk⟩
            cases hx0 : x (rsX m ⟨0, hk⟩) <;> cases hpv : x (rsP m ⟨0, hk⟩) <;>
              cases hqv : x (rsQ m ⟨0, hk⟩) <;> simp_all
        | succ k ih =>
            intro hk
            have hpk := hguard_sat
              (parityClausesAux [rsP m ⟨k + 1, hk⟩, rsP m ⟨k, by omega⟩, rsX m ⟨k + 1, hk⟩] false)
              fun c hc => List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k + 1, hk⟩, List.mem_finRange _,
                List.mem_append_left _ (List.mem_append_right _ (by simpa [rsPClauses] using hc))⟩)
            have hqk := hguard_sat
              (parityClausesAux [rsQ m ⟨k + 1, hk⟩, rsQ m ⟨k, by omega⟩,
                rsY m (rsShift m ⟨k + 1, hk⟩ s)] false)
              fun c hc => List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨k + 1, hk⟩, List.mem_finRange _,
                List.mem_append_right _ (by simpa [rsQClauses] using hc)⟩)
            rw [parityClausesAux_eval] at hpk hqk
            simp only [xorList, Bool.xor_false, beq_iff_eq] at hpk hqk
            have hprev := ih (by omega); have hcur := hxy ⟨k + 1, hk⟩
            cases hx1 : x (rsX m ⟨k + 1, hk⟩) <;> cases hpp : x (rsP m ⟨k, by omega⟩) <;>
              cases hp1 : x (rsP m ⟨k + 1, hk⟩) <;> cases hq1 : x (rsQ m ⟨k + 1, hk⟩) <;>
              simp_all
      have hfin := hguard_sat (parityClausesAux [rsP m ⟨m - 1, by omega⟩, rsQ m ⟨m - 1, by omega⟩] true)
        fun c hc => List.mem_append_right _ hc
      rw [parityClausesAux_eval] at hfin
      simp only [xorList, Bool.xor_false, beq_iff_eq, hpq (m - 1) (by omega)] at hfin
      cases x (rsQ m ⟨m - 1, by omega⟩) <;> simp at hfin

/-! ### Section 3A: Fixed-Order Exact `OBDD(∧)` Exponential Lower Bound on `exactReorderSepCNF` -/

private def prefXorRec (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | k + 1 => xor (prefXorRec f k) (f (k + 1))

private theorem prefXorRec_flip_zero (f : Nat → Bool) (b : Bool) :
    ∀ k : Nat, prefXorRec (fun i => if i = 0 then xor b (f 0) else f i) k = xor b (prefXorRec f k)
  | 0 => by simp [prefXorRec]
  | k + 1 => by
      simp only [prefXorRec, Nat.succ_ne_zero, ↓reduceIte, prefXorRec_flip_zero f b k]
      cases b <;> cases prefXorRec f k <;> cases f (k + 1) <;> rfl

private theorem prefXorRec_eq_of_eq (f g : Nat → Bool) :
    ∀ k : Nat, (∀ i ≤ k, f i = g i) → prefXorRec f k = prefXorRec g k
  | 0, h => h 0 (Nat.le_refl 0)
  | k + 1, h => by
      simp only [prefXorRec, prefXorRec_eq_of_eq f g k (fun i hi => h i (by omega)),
        h (k + 1) (Nat.le_refl _)]

private theorem prefXorRec_flip_one (f g : Nat → Bool) (i₀ : Nat)
    (heq : ∀ i, i ≠ i₀ → f i = g i) (hneq : f i₀ = !g i₀) :
    ∀ k : Nat, prefXorRec f k = if k < i₀ then prefXorRec g k else !prefXorRec g k
  | 0 => by
      dsimp only [prefXorRec]; split_ifs with hlt
      · exact heq 0 (by omega)
      · have h0 : i₀ = 0 := by omega
        subst h0; exact hneq
  | k + 1 => by
      simp only [prefXorRec, prefXorRec_flip_one f g i₀ heq hneq k]
      by_cases hlt : k + 1 < i₀
      · have h1 : k < i₀ := by omega
        simp only [hlt, h1, ↓reduceIte, heq (k + 1) (by omega)]
      · by_cases heqk : k + 1 = i₀
        · have h1 : k < i₀ := by omega
          simp only [hlt, h1, ↓reduceIte, heqk ▸ hneq]
          cases prefXorRec g k <;> cases g (k + 1) <;> rfl
        · have h1 : ¬ (k < i₀) := by omega
          simp only [hlt, h1, ↓reduceIte, heq (k + 1) heqk]
          cases prefXorRec g k <;> cases g (k + 1) <;> rfl

private theorem rs_div_mul (k r m : Nat) (hr : r < m) : (k * m + r) / m = k := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem rs_mod_mul (k r m : Nat) (hr : r < m) : (k * m + r) % m = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private def rsMkAssign {m : Nat} (hm : 0 < m) (sStar : Fin m)
    (xVal yOnI pVal qVal : Fin m → Bool) : Assignment (5 * m) := fun v =>
  let blk := v.val / m
  let off : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
  if blk = 0 then xVal off
  else if blk = 1 then yOnI (rsUnshift m off sStar)
  else if blk = 2 then pVal off
  else if blk = 3 then qVal off
  else decide (off = sStar)

private theorem rsMkAssign_eval {m : Nat} (hm : 0 < m) (sStar : Fin m)
    (xVal yOnI pVal qVal : Fin m → Bool) :
    (∀ i, rsMkAssign hm sStar xVal yOnI pVal qVal (rsX m i) = xVal i) ∧
    (∀ i, rsMkAssign hm sStar xVal yOnI pVal qVal (rsY m (rsShift m i sStar)) = yOnI i) ∧
    (∀ i, rsMkAssign hm sStar xVal yOnI pVal qVal (rsP m i) = pVal i) ∧
    (∀ i, rsMkAssign hm sStar xVal yOnI pVal qVal (rsQ m i) = qVal i) ∧
    (∀ s, rsMkAssign hm sStar xVal yOnI pVal qVal (rsZ m s) = decide (s = sStar)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_⟩
  · dsimp only [rsMkAssign, rsX]
    have hd : i.val / m = 0 := Nat.div_eq_of_lt i.isLt
    have hmo : (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp [hd, hmo]
  · dsimp only [rsMkAssign, rsY]
    have hj := (rsShift m i sStar).isLt
    have hd : (m + (rsShift m i sStar).val) / m = 1 := by
      have := rs_div_mul 1 (rsShift m i sStar).val m hj; simpa using this
    have hmo : (⟨(m + (rsShift m i sStar).val) % m, Nat.mod_lt _ hm⟩ : Fin m) = rsShift m i sStar :=
      Fin.ext (by have := rs_mod_mul 1 (rsShift m i sStar).val m hj; simpa using this)
    simp only [hd, hmo, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, rsUnshift_rsShift]
  · dsimp only [rsMkAssign, rsP]
    have hd : (2 * m + i.val) / m = 2 := rs_div_mul 2 i.val m i.isLt
    have hmo : (⟨(2 * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (rs_mod_mul 2 i.val m i.isLt)
    simp only [hd, hmo, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  · dsimp only [rsMkAssign, rsQ]
    have hd : (3 * m + i.val) / m = 3 := rs_div_mul 3 i.val m i.isLt
    have hmo : (⟨(3 * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (rs_mod_mul 3 i.val m i.isLt)
    simp only [hd, hmo, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  · dsimp only [rsMkAssign, rsZ]
    have hd : (4 * m + s.val) / m = 4 := rs_div_mul 4 s.val m s.isLt
    have hmo : (⟨(4 * m + s.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = s :=
      Fin.ext (rs_mod_mul 4 s.val m s.isLt)
    simp only [hd, hmo, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]

private theorem rs_parity2_sat_except {n : Nat} (u v : Fin n) (t : Bool) (c : Clause n)
    (hc : c ∈ parityClausesAux [u, v] t) :
    ∃ bu bv : Bool, xor bu bv = !t ∧
      ∀ d ∈ parityClausesAux [u, v] t, d ≠ c →
        ∀ a : Assignment n, a u = bu → a v = bv → d.eval a = true := by
  cases t <;> simp only [parityClausesAux, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  · rcases hc with rfl | rfl
    · refine ⟨true, false, rfl, fun d hd hne a hu hv => ?_⟩
      rcases hd with rfl | rfl
      · exact absurd rfl hne
      · simp [Clause.eval, Lit.eval, hu, hv]
    · refine ⟨false, true, rfl, fun d hd hne a hu hv => ?_⟩
      rcases hd with rfl | rfl
      · simp [Clause.eval, Lit.eval, hu, hv]
      · exact absurd rfl hne
  · rcases hc with rfl | rfl
    · refine ⟨true, true, rfl, fun d hd hne a hu hv => ?_⟩
      rcases hd with rfl | rfl
      · exact absurd rfl hne
      · simp [Clause.eval, Lit.eval, hu, hv]
    · refine ⟨false, false, rfl, fun d hd hne a hu hv => ?_⟩
      rcases hd with rfl | rfl
      · simp [Clause.eval, Lit.eval, hu, hv]
      · exact absurd rfl hne

private theorem rs_parity3_sat_except {n : Nat} (u v w : Fin n) (c : Clause n)
    (hc : c ∈ parityClausesAux [u, v, w] false) :
    ∃ bu bv bw : Bool, bu = !(xor bv bw) ∧
      ∀ d ∈ parityClausesAux [u, v, w] false, d ≠ c →
        ∀ a : Assignment n, a u = bu → a v = bv → a w = bw → d.eval a = true := by
  simp only [parityClausesAux, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨true, true, true, rfl, fun d hd hne a hu hv hw => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [Clause.eval, Lit.eval, hu, hv, hw]
  · refine ⟨true, false, false, rfl, fun d hd hne a hu hv hw => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [Clause.eval, Lit.eval, hu, hv, hw]
  · refine ⟨false, true, false, rfl, fun d hd hne a hu hv hw => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [Clause.eval, Lit.eval, hu, hv, hw]
  · refine ⟨false, false, true, rfl, fun d hd hne a hu hv hw => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [Clause.eval, Lit.eval, hu, hv, hw]

private theorem rsWrapSat {m : Nat} (hm : 0 < m) (sStar : Fin m) (cDel : Clause (5 * m))
    (a : Assignment (5 * m))
    (hz1 : a (rsZ m sStar) = true) (hz0 : ∀ s, s ≠ sStar → a (rsZ m s) = false)
    (hsh : ∀ c ∈ rsShiftCNF m hm sStar, c ≠ cDel → c.eval a = true) :
    ∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval a = true := fun c hc hne => by
  simp only [exactReorderSepCNF, hm, ↓reduceDIte, List.mem_cons] at hc
  rcases hc with rfl | hrest
  · rw [Clause.eval, List.any_eq_true]
    exact ⟨⟨rsZ m sStar, true⟩, List.mem_map.mpr ⟨sStar, List.mem_finRange _, rfl⟩,
      by simp [Lit.eval, hz1]⟩
  · obtain ⟨s, _, hcs⟩ := List.mem_flatMap.mp hrest
    by_cases hs : s = sStar
    · subst hs; exact hsh c hcs hne
    · have hev := rsShiftCNF_eval hm s a
      rw [hz0 s hs, Bool.not_false] at hev
      exact (CNF.eval_eq_true_iff _ _).mp hev c hcs

private theorem rsMkChainSat {m : Nat} (hm : 0 < m) (sStar : Fin m)
    (a : Assignment (5 * m)) (xV yV pV qV : Fin m → Bool)
    (hx : ∀ i, a (rsX m i) = xV i) (hy : ∀ i, a (rsY m (rsShift m i sStar)) = yV i)
    (hp : ∀ i, a (rsP m i) = pV i) (hq : ∀ i, a (rsQ m i) = qV i) :
    (∀ i : Fin m, xV i = yV i →
      (rsMatchPos m sStar i).eval a = true ∧ (rsMatchNeg m sStar i).eval a = true) ∧
    (∀ i : Fin m,
      (i.val = 0 → pV i = xV i) →
      (∀ hpos : 0 < i.val, pV i = xor (pV ⟨i.val - 1, by omega⟩) (xV i)) →
      ∀ c ∈ rsPClauses m sStar i, c.eval a = true) ∧
    (∀ i : Fin m,
      (i.val = 0 → qV i = yV i) →
      (∀ hpos : 0 < i.val, qV i = xor (qV ⟨i.val - 1, by omega⟩) (yV i)) →
      ∀ c ∈ rsQClauses m sStar i, c.eval a = true) ∧
    (pV ⟨m - 1, by omega⟩ = !qV ⟨m - 1, by omega⟩ →
      ∀ c ∈ rsFinalClauses m hm sStar, c.eval a = true) := by
  refine ⟨fun i heq => by
      simp only [rsMatchPos, rsMatchNeg, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Lit.eval, hx, hy, heq]; cases yV i <;> simp,
    fun i h0 hpos c hc => by
      dsimp only [rsPClauses] at hc; split_ifs at hc with hi0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rw [rsGuard_eval, Bool.or_eq_true]; right
        have hsat : (parityClausesAux [rsP m i, rsX m i] false).eval a = true := by
          rw [parityClausesAux_eval]; simp [xorList, hp, hx, h0 hi0]
        exact (CNF.eval_eq_true_iff _ _).mp hsat c₀ hc₀
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rw [rsGuard_eval, Bool.or_eq_true]; right
        have hsat : (parityClausesAux [rsP m i, rsP m ⟨i.val - 1, by omega⟩, rsX m i] false).eval a =
            true := by
          rw [parityClausesAux_eval]; simp only [xorList, Bool.xor_false, hp, hx,
            hpos (Nat.pos_of_ne_zero hi0), beq_iff_eq]
          cases pV ⟨i.val - 1, by omega⟩ <;> cases xV i <;> rfl
        exact (CNF.eval_eq_true_iff _ _).mp hsat c₀ hc₀,
    fun i h0 hpos c hc => by
      dsimp only [rsQClauses] at hc; split_ifs at hc with hi0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rw [rsGuard_eval, Bool.or_eq_true]; right
        have hsat : (parityClausesAux [rsQ m i, rsY m (rsShift m i sStar)] false).eval a = true := by
          rw [parityClausesAux_eval]; simp [xorList, hq, hy, h0 hi0]
        exact (CNF.eval_eq_true_iff _ _).mp hsat c₀ hc₀
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rw [rsGuard_eval, Bool.or_eq_true]; right
        have hsat : (parityClausesAux [rsQ m i, rsQ m ⟨i.val - 1, by omega⟩,
            rsY m (rsShift m i sStar)] false).eval a = true := by
          rw [parityClausesAux_eval]; simp only [xorList, Bool.xor_false, hq, hy,
            hpos (Nat.pos_of_ne_zero hi0), beq_iff_eq]
          cases qV ⟨i.val - 1, by omega⟩ <;> cases yV i <;> rfl
        exact (CNF.eval_eq_true_iff _ _).mp hsat c₀ hc₀,
    fun hneq c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      rw [rsGuard_eval, Bool.or_eq_true]; right
      have hsat : (parityClausesAux [rsP m ⟨m - 1, by omega⟩, rsQ m ⟨m - 1, by omega⟩] true).eval a =
          true := by
        rw [parityClausesAux_eval]; simp only [xorList, Bool.xor_false, hp, hq, hneq, beq_iff_eq]
        cases qV ⟨m - 1, by omega⟩ <;> rfl
      exact (CNF.eval_eq_true_iff _ _).mp hsat c₀ hc₀⟩

private theorem prefXorRec_fin_rec {m : Nat} (f : Fin m → Bool) (i : Fin m) :
    let fN : Nat → Bool := fun k => if hk : k < m then f ⟨k, hk⟩ else false
    (i.val = 0 → prefXorRec fN i.val = f i) ∧
    (∀ hpos : 0 < i.val, prefXorRec fN i.val = xor (prefXorRec fN (i.val - 1)) (f i)) := by
  intro fN
  refine ⟨fun h0 => by
      rw [h0]; dsimp only [prefXorRec, fN]
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      simp only [hm, ↓reduceDIte]
      exact congrArg f (Fin.ext h0.symm),
    fun hpos => by
      conv_lhs => rw [show i.val = (i.val - 1) + 1 by omega]
      dsimp only [prefXorRec, fN]
      have hlt : i.val - 1 + 1 < m := by have := i.isLt; omega
      simp only [hlt, ↓reduceDIte]
      congr 1; apply congrArg f; apply Fin.ext; dsimp only; omega⟩

private theorem rsShiftCNF_sat_except_match {m : Nat} (hm : 0 < m) (sStar i₀ : Fin m) (bPos : Bool) :
    let cDel := if bPos then rsMatchPos m sStar i₀ else rsMatchNeg m sStar i₀
    ∃ Res : Finset (Fin m), Res.card ≤ 2 ∧
      ∀ A : Fin m → Bool, ∃ a : Assignment (5 * m),
        a (rsZ m sStar) = true ∧ (∀ s : Fin m, s ≠ sStar → a (rsZ m s) = false) ∧
        (∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval a = true) ∧
        (∀ i : Fin m, i ∉ Res → a (rsX m i) = A i ∧ a (rsY m (rsShift m i sStar)) = A i) := by
  intro cDel
  refine ⟨{i₀}, by simp, fun A => ?_⟩
  let xV : Fin m → Bool := fun i => if i = i₀ then bPos else A i
  let yV : Fin m → Bool := fun i => if i = i₀ then !bPos else A i
  let xN : Nat → Bool := fun k => if hk : k < m then xV ⟨k, hk⟩ else false
  let yN : Nat → Bool := fun k => if hk : k < m then yV ⟨k, hk⟩ else false
  let pV : Fin m → Bool := fun i => prefXorRec xN i.val
  let qV : Fin m → Bool := fun i => prefXorRec yN i.val
  let a := rsMkAssign hm sStar xV yV pV qV
  obtain ⟨hx, hy, hp, hq, hz⟩ := rsMkAssign_eval hm sStar xV yV pV qV
  obtain ⟨hM, hP, hQ, hF⟩ := rsMkChainSat hm sStar a xV yV pV qV hx hy hp hq
  have hpq_last : pV ⟨m - 1, by omega⟩ = !qV ⟨m - 1, by omega⟩ := by
    have hfl := prefXorRec_flip_one xN yN i₀.val
      (fun k hk => by
        dsimp only [xN, yN]; split_ifs with hkm
        · have hne : (⟨k, hkm⟩ : Fin m) ≠ i₀ := fun e => hk (congrArg Fin.val e)
          simp [xV, yV, hne]
        · rfl)
      (by simp [xN, yN, i₀.isLt, xV, yV]) (m - 1)
    have hnot : ¬ (m - 1 < i₀.val) := by have := i₀.isLt; omega
    simpa [pV, qV, hnot] using hfl
  refine ⟨a, by simp [a, hz], fun s hs => by simp [a, hz, hs],
    rsWrapSat hm sStar cDel a (by simp [a, hz]) (fun s hs => by simp [a, hz, hs]) fun c hc hne => ?_,
    fun i hi => by
      have hni : i ≠ i₀ := fun e => hi (Finset.mem_singleton.mpr e)
      simp [a, hx, hy, xV, yV, hni]⟩
  rcases List.mem_append.mp hc with hb | hf
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
    rcases List.mem_append.mp hci with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
        rcases h1a with rfl | rfl
        · by_cases hi : i = i₀
          · subst hi; cases bPos
            · simp only [rsMatchPos, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                Lit.eval, a, hx, xV, ↓reduceIte]; simp
            · exact absurd rfl hne
          · exact (hM i (by simp [xV, yV, hi])).1
        · by_cases hi : i = i₀
          · subst hi; cases bPos
            · exact absurd rfl hne
            · simp only [rsMatchNeg, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                Lit.eval, a, hx, xV, ↓reduceIte]; simp
          · exact (hM i (by simp [xV, yV, hi])).2
      · exact hP i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h1b
    · exact hQ i (prefXorRec_fin_rec yV i).1 (prefXorRec_fin_rec yV i).2 c h2
  · exact hF hpq_last c hf

private theorem rsShiftCNF_sat_except_pq {m : Nat} (hm : 0 < m) (sStar i₀ : Fin m) (isP : Bool)
    {cDel : Clause (5 * m)}
    (hcDel : cDel ∈ (if isP then rsPClauses m sStar i₀ else rsQClauses m sStar i₀)) :
    ∃ Res : Finset (Fin m), Res.card ≤ 2 ∧
      ∀ A : Fin m → Bool, ∃ a : Assignment (5 * m),
        a (rsZ m sStar) = true ∧ (∀ s : Fin m, s ≠ sStar → a (rsZ m s) = false) ∧
        (∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval a = true) ∧
        (∀ i : Fin m, i ∉ Res → a (rsX m i) = A i ∧ a (rsY m (rsShift m i sStar)) = A i) := by
  by_cases hi0 : i₀.val = 0
  · -- Subcase `i₀ = 0`
    have hspec : ∃ bp bx : Bool, bp = !bx ∧
        ∀ d ∈ (if isP then rsPClauses m sStar i₀ else rsQClauses m sStar i₀), d ≠ cDel →
          ∀ a : Assignment (5 * m),
            a (if isP then rsP m i₀ else rsQ m i₀) = bp →
            a (if isP then rsX m i₀ else rsY m (rsShift m i₀ sStar)) = bx → d.eval a = true := by
      cases isP <;> simp only [↓reduceIte, Bool.false_eq_true, rsPClauses, rsQClauses, hi0,
        ↓reduceDIte] at hcDel ⊢
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcDel
        obtain ⟨bp, bx, hxor, hsat0⟩ :=
          rs_parity2_sat_except (rsQ m i₀) (rsY m (rsShift m i₀ sStar)) false c₀ hc₀
        refine ⟨bp, bx, by cases bp <;> cases bx <;> simp_all, fun d hd hne a h1 h2 => ?_⟩
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        rw [rsGuard_eval, Bool.or_eq_true]; right
        exact hsat0 d₀ hd₀ (fun e => hne (congrArg (rsGuard m sStar) e)) a h1 h2
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcDel
        obtain ⟨bp, bx, hxor, hsat0⟩ := rs_parity2_sat_except (rsP m i₀) (rsX m i₀) false c₀ hc₀
        refine ⟨bp, bx, by cases bp <;> cases bx <;> simp_all, fun d hd hne a h1 h2 => ?_⟩
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        rw [rsGuard_eval, Bool.or_eq_true]; right
        exact hsat0 d₀ hd₀ (fun e => hne (congrArg (rsGuard m sStar) e)) a h1 h2
    obtain ⟨bp, bx, hbp, hsat0⟩ := hspec
    refine ⟨{i₀}, by simp, fun A => ?_⟩
    let xV : Fin m → Bool := fun i => if i = i₀ then bx else A i
    let xN : Nat → Bool := fun k => if hk : k < m then xV ⟨k, hk⟩ else false
    let pV : Fin m → Bool := fun i => if isP then !prefXorRec xN i.val else prefXorRec xN i.val
    let qV : Fin m → Bool := fun i => if isP then prefXorRec xN i.val else !prefXorRec xN i.val
    let a := rsMkAssign hm sStar xV xV pV qV
    obtain ⟨hx, hy, hp, hq, hz⟩ := rsMkAssign_eval hm sStar xV xV pV qV
    obtain ⟨hM, hP, hQ, hF⟩ := rsMkChainSat hm sStar a xV xV pV qV hx hy hp hq
    refine ⟨a, by simp [a, hz], fun s hs => by simp [a, hz, hs],
      rsWrapSat hm sStar cDel a (by simp [a, hz]) (fun s hs => by simp [a, hz, hs])
        fun c hc hne => ?_,
      fun i hi => by
        have hni : i ≠ i₀ := fun e => hi (Finset.mem_singleton.mpr e)
        simp [a, hx, hy, xV, hni]⟩
    have hflip_step : ∀ (i : Fin m) (hpos : 0 < i.val),
        (!prefXorRec xN i.val) = xor (!prefXorRec xN (i.val - 1)) (xV i) := fun i hpos => by
      rw [(prefXorRec_fin_rec xV i).2 hpos]
      cases prefXorRec xN (i.val - 1) <;> cases xV i <;> rfl
    rcases List.mem_append.mp hc with hb | hf
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
      rcases List.mem_append.mp hci with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
          rcases h1a with rfl | rfl
          · exact (hM i rfl).1
          · exact (hM i rfl).2
        · cases isP
          · exact hP i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h1b
          · by_cases hi : i = i₀
            · rcases hi with rfl
              exact hsat0 c (by simpa using h1b) hne a
                (by dsimp only [a]; simp only [↓reduceIte]; rw [hp]; dsimp only [pV];
                    simp only [↓reduceIte]; rw [(prefXorRec_fin_rec xV i).1 hi0]; simp [xV, hbp])
                (by dsimp only [a]; simp only [↓reduceIte]; rw [hx]; simp only [xV, ↓reduceIte])
            · exact hP i (fun h0 => absurd (Fin.ext (h0.trans hi0.symm)) hi) (hflip_step i) c h1b
      · cases isP
        · by_cases hi : i = i₀
          · rcases hi with rfl
            exact hsat0 c (by simpa using h2) hne a
              (by dsimp only [a]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hq];
                  dsimp only [qV]; simp only [Bool.false_eq_true, ↓reduceIte];
                  rw [(prefXorRec_fin_rec xV i).1 hi0]; simp [xV, hbp])
              (by dsimp only [a]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hy];
                  simp only [xV, ↓reduceIte])
          · exact hQ i (fun h0 => absurd (Fin.ext (h0.trans hi0.symm)) hi) (hflip_step i) c h2
        · exact hQ i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h2
    · exact hF (by cases isP <;> simp [pV, qV]) c hf
  · -- Subcase `i₀ > 0`
    have hspec : ∃ bp bprev bx : Bool, bp = !(xor bprev bx) ∧
        ∀ d ∈ (if isP then rsPClauses m sStar i₀ else rsQClauses m sStar i₀), d ≠ cDel →
          ∀ a : Assignment (5 * m),
            a (if isP then rsP m i₀ else rsQ m i₀) = bp →
            a (if isP then rsP m ⟨i₀.val - 1, by omega⟩ else rsQ m ⟨i₀.val - 1, by omega⟩) = bprev →
            a (if isP then rsX m i₀ else rsY m (rsShift m i₀ sStar)) = bx → d.eval a = true := by
      cases isP <;> simp only [↓reduceIte, Bool.false_eq_true, rsPClauses, rsQClauses, hi0,
        ↓reduceDIte] at hcDel ⊢
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcDel
        obtain ⟨bp, bprev, bx, hbp, hsat0⟩ := rs_parity3_sat_except (rsQ m i₀)
          (rsQ m ⟨i₀.val - 1, by omega⟩) (rsY m (rsShift m i₀ sStar)) c₀ hc₀
        refine ⟨bp, bprev, bx, hbp, fun d hd hne a h1 h2 h3 => ?_⟩
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        rw [rsGuard_eval, Bool.or_eq_true]; right
        exact hsat0 d₀ hd₀ (fun e => hne (congrArg (rsGuard m sStar) e)) a h1 h2 h3
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcDel
        obtain ⟨bp, bprev, bx, hbp, hsat0⟩ := rs_parity3_sat_except (rsP m i₀)
          (rsP m ⟨i₀.val - 1, by omega⟩) (rsX m i₀) c₀ hc₀
        refine ⟨bp, bprev, bx, hbp, fun d hd hne a h1 h2 h3 => ?_⟩
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        rw [rsGuard_eval, Bool.or_eq_true]; right
        exact hsat0 d₀ hd₀ (fun e => hne (congrArg (rsGuard m sStar) e)) a h1 h2 h3
    obtain ⟨bp, bprev, bx, hbp, hsat0⟩ := hspec
    let z0 : Fin m := ⟨0, hm⟩
    refine ⟨{z0, i₀}, (Finset.card_insert_le _ _).trans (by simp), fun A => ?_⟩
    let x0 : Fin m → Bool := fun i => if i = i₀ then bx else A i
    let x0N : Nat → Bool := fun k => if hk : k < m then x0 ⟨k, hk⟩ else false
    let flp : Bool := xor bprev (prefXorRec x0N (i₀.val - 1))
    let xV : Fin m → Bool := fun i => if i.val = 0 then xor flp (x0 i) else x0 i
    let xN : Nat → Bool := fun k => if hk : k < m then xV ⟨k, hk⟩ else false
    let flippedV : Fin m → Bool := fun i =>
      if i.val < i₀.val then prefXorRec xN i.val else !prefXorRec xN i.val
    let pV : Fin m → Bool := fun i => if isP then flippedV i else prefXorRec xN i.val
    let qV : Fin m → Bool := fun i => if isP then prefXorRec xN i.val else flippedV i
    let a := rsMkAssign hm sStar xV xV pV qV
    obtain ⟨hx, hy, hp, hq, hz⟩ := rsMkAssign_eval hm sStar xV xV pV qV
    obtain ⟨hM, hP, hQ, hF⟩ := rsMkChainSat hm sStar a xV xV pV qV hx hy hp hq
    have hxN_eq : ∀ k < m, xN k = if k = 0 then xor flp (x0N 0) else x0N k := fun k hk => by
      dsimp only [xN, x0N, xV]; split_ifs <;> simp_all
    have hpref_prev : prefXorRec xN (i₀.val - 1) = bprev := by
      have h1 := prefXorRec_eq_of_eq xN (fun k => if k = 0 then xor flp (x0N 0) else x0N k)
        (i₀.val - 1) (fun k hk => hxN_eq k (by have := i₀.isLt; omega))
      rw [h1, prefXorRec_flip_zero x0N flp (i₀.val - 1)]
      dsimp only [flp]; cases bprev <;> cases prefXorRec x0N (i₀.val - 1) <;> rfl
    have hxi0 : xV i₀ = bx := by simp [xV, x0, hi0]
    have hfl_prev : flippedV ⟨i₀.val - 1, by have := i₀.isLt; omega⟩ = bprev := by
      have hlt : i₀.val - 1 < i₀.val := by omega
      dsimp only [flippedV]; simp only [hlt, ↓reduceIte]; exact hpref_prev
    have hfl_cur : flippedV i₀ = bp := by
      dsimp only [flippedV]; simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [(prefXorRec_fin_rec xV i₀).2 (by omega), hpref_prev, hxi0, hbp]
    have hfl_ne : ∀ i : Fin m, i ≠ i₀ →
        (i.val = 0 → flippedV i = xV i) ∧
        (∀ hpos : 0 < i.val, flippedV i = xor (flippedV ⟨i.val - 1, by omega⟩) (xV i)) := fun i hi =>
      ⟨fun h0 => by
          have hlt : i.val < i₀.val := by omega
          simp only [flippedV, hlt, ↓reduceIte]; exact (prefXorRec_fin_rec xV i).1 h0,
       fun hpos => by
          dsimp only [flippedV]
          by_cases hlt : i.val < i₀.val
          · have hlt' : i.val - 1 < i₀.val := by omega
            simp only [hlt, hlt', ↓reduceIte]; exact (prefXorRec_fin_rec xV i).2 hpos
          · have hgt : i₀.val < i.val := by have := Fin.val_ne_of_ne hi; omega
            have hlt' : ¬ (i.val - 1 < i₀.val) := by omega
            simp only [hlt, hlt', ↓reduceIte]
            rw [(prefXorRec_fin_rec xV i).2 hpos]
            cases prefXorRec xN (i.val - 1) <;> cases xV i <;> rfl⟩
    refine ⟨a, by simp [a, hz], fun s hs => by simp [a, hz, hs],
      rsWrapSat hm sStar cDel a (by simp [a, hz]) (fun s hs => by simp [a, hz, hs])
        fun c hc hne => ?_,
      fun i hi => by
        have hnz : i ≠ z0 := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
        have hni : i ≠ i₀ := fun e => hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))
        have hv0 : i.val ≠ 0 := fun e => hnz (Fin.ext e)
        simp [a, hx, hy, xV, x0, hv0, hni]⟩
    rcases List.mem_append.mp hc with hb | hf
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
      rcases List.mem_append.mp hci with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
          rcases h1a with rfl | rfl
          · exact (hM i rfl).1
          · exact (hM i rfl).2
        · cases isP
          · exact hP i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h1b
          · by_cases hi : i = i₀
            · rcases hi with rfl
              exact hsat0 c (by simpa using h1b) hne a
                (by dsimp only [a]; simp only [↓reduceIte]; rw [hp]; simpa [pV] using hfl_cur)
                (by dsimp only [a]; simp only [↓reduceIte]; rw [hp]; simpa [pV] using hfl_prev)
                (by dsimp only [a]; simp only [↓reduceIte]; rw [hx]; exact hxi0)
            · exact hP i (hfl_ne i hi).1 (hfl_ne i hi).2 c h1b
      · cases isP
        · by_cases hi : i = i₀
          · rcases hi with rfl
            exact hsat0 c (by simpa using h2) hne a
              (by dsimp only [a]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hq];
                  simpa [qV] using hfl_cur)
              (by dsimp only [a]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hq];
                  simpa [qV] using hfl_prev)
              (by dsimp only [a]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hy]; exact hxi0)
          · exact hQ i (hfl_ne i hi).1 (hfl_ne i hi).2 c h2
        · exact hQ i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h2
    · exact hF (by
        have hnot : ¬ (m - 1 < i₀.val) := by have := i₀.isLt; omega
        cases isP <;> (dsimp only [pV, qV, flippedV]; simp [hnot])) c hf

private theorem rsShiftCNF_sat_except_final {m : Nat} (hm : 0 < m) (sStar : Fin m)
    {cDel : Clause (5 * m)} (hcDel : cDel ∈ rsFinalClauses m hm sStar) :
    ∃ Res : Finset (Fin m), Res.card ≤ 2 ∧
      ∀ A : Fin m → Bool, ∃ a : Assignment (5 * m),
        a (rsZ m sStar) = true ∧ (∀ s : Fin m, s ≠ sStar → a (rsZ m s) = false) ∧
        (∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval a = true) ∧
        (∀ i : Fin m, i ∉ Res → a (rsX m i) = A i ∧ a (rsY m (rsShift m i sStar)) = A i) := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcDel
  obtain ⟨bp, bq, hxor, hsat0⟩ :=
    rs_parity2_sat_except (rsP m ⟨m - 1, by omega⟩) (rsQ m ⟨m - 1, by omega⟩) true c₀ hc₀
  have hpeq : bp = bq := by cases bp <;> cases bq <;> simp_all
  let z0 : Fin m := ⟨0, hm⟩
  refine ⟨{z0}, by simp, fun A => ?_⟩
  let a0N : Nat → Bool := fun k => if hk : k < m then A ⟨k, hk⟩ else false
  let flp : Bool := xor bp (prefXorRec a0N (m - 1))
  let xV : Fin m → Bool := fun i => if i.val = 0 then xor flp (A i) else A i
  let xN : Nat → Bool := fun k => if hk : k < m then xV ⟨k, hk⟩ else false
  let pV : Fin m → Bool := fun i => prefXorRec xN i.val
  let a := rsMkAssign hm sStar xV xV pV pV
  obtain ⟨hx, hy, hp, hq, hz⟩ := rsMkAssign_eval hm sStar xV xV pV pV
  obtain ⟨hM, hP, hQ, _⟩ := rsMkChainSat hm sStar a xV xV pV pV hx hy hp hq
  have hxN_eq : ∀ k < m, xN k = if k = 0 then xor flp (a0N 0) else a0N k := fun k hk => by
    dsimp only [xN, a0N, xV]; split_ifs <;> simp_all
  have hlast : pV ⟨m - 1, by omega⟩ = bp := by
    dsimp only [pV]
    have h1 := prefXorRec_eq_of_eq xN (fun k => if k = 0 then xor flp (a0N 0) else a0N k)
      (m - 1) (fun k hk => hxN_eq k (by omega))
    rw [h1, prefXorRec_flip_zero a0N flp (m - 1)]
    dsimp only [flp]; cases bp <;> cases prefXorRec a0N (m - 1) <;> rfl
  refine ⟨a, by simp [a, hz], fun s hs => by simp [a, hz, hs],
    rsWrapSat hm sStar (rsGuard m sStar c₀) a (by simp [a, hz]) (fun s hs => by simp [a, hz, hs])
      fun c hc hne => ?_,
    fun i hi => by
      have hnz : i ≠ z0 := fun e => hi (Finset.mem_singleton.mpr e)
      have hv0 : i.val ≠ 0 := fun e => hnz (Fin.ext e)
      simp [a, hx, hy, xV, hv0]⟩
  rcases List.mem_append.mp hc with hb | hf
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
    rcases List.mem_append.mp hci with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
        rcases h1a with rfl | rfl
        · exact (hM i rfl).1
        · exact (hM i rfl).2
      · exact hP i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h1b
    · exact hQ i (prefXorRec_fin_rec xV i).1 (prefXorRec_fin_rec xV i).2 c h2
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hf
    rw [rsGuard_eval, Bool.or_eq_true]; right
    exact hsat0 d₀ hd₀ (fun e => hne (congrArg (rsGuard m sStar) e)) a
      (by dsimp only [a]; rw [hp, hlast]) (by dsimp only [a]; rw [hq, hlast, hpeq])

private theorem rsShiftCNF_sat_except {m : Nat} (hm : 0 < m) (sStar : Fin m)
    {cDel : Clause (5 * m)} (hcDel : cDel ∈ rsShiftCNF m hm sStar) :
    ∃ Res : Finset (Fin m), Res.card ≤ 2 ∧
      ∀ A : Fin m → Bool, ∃ a : Assignment (5 * m),
        a (rsZ m sStar) = true ∧ (∀ s : Fin m, s ≠ sStar → a (rsZ m s) = false) ∧
        (∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval a = true) ∧
        (∀ i : Fin m, i ∉ Res → a (rsX m i) = A i ∧ a (rsY m (rsShift m i sStar)) = A i) := by
  rcases List.mem_append.mp hcDel with hblk | hfin
  · obtain ⟨i₀, _, hci₀⟩ := List.mem_flatMap.mp hblk
    rcases List.mem_append.mp hci₀ with hmp | hq_mem
    · rcases List.mem_append.mp hmp with hm_mem | hp_mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
        rcases hm_mem with rfl | rfl
        · exact rsShiftCNF_sat_except_match hm sStar i₀ true
        · exact rsShiftCNF_sat_except_match hm sStar i₀ false
      · exact rsShiftCNF_sat_except_pq hm sStar i₀ true hp_mem
    · exact rsShiftCNF_sat_except_pq hm sStar i₀ false hq_mem
  · exact rsShiftCNF_sat_except_final hm sStar hfin

private theorem rs_good_cut_and_shift {m : Nat} (hm : 0 < m) (τ : Equiv.Perm (Fin (5 * m))) :
    ∃ K : Nat, K ≤ 5 * m ∧ ∃ sStar : Fin m,
      m / 2 ≤ (Finset.univ.filter fun i : Fin m =>
        decide ((τ.symm (rsX m i)).val < K) ≠
        decide ((τ.symm (rsY m (rsShift m i sStar))).val < K)).card := by
  let cntXY : Nat → Nat := fun K =>
    (Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K).card +
    (Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K).card
  have h0 : cntXY 0 = 0 := by simp [cntXY]
  have htop : cntXY (5 * m) = 2 * m := by
    have h1 : ∀ i : Fin m, (τ.symm (rsX m i)).val < 5 * m := fun i => (τ.symm _).isLt
    have h2 : ∀ j : Fin m, (τ.symm (rsY m j)).val < 5 * m := fun j => (τ.symm _).isLt
    simp [cntXY, h1, h2]; omega
  have hstep : ∀ K, K < 5 * m → cntXY (K + 1) ≤ cntXY K + 1 := fun K hK => by
    let v := τ ⟨K, hK⟩
    have hX : (Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K + 1).card ≤
        (Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K).card +
          if v.val < m then 1 else 0 := by
      by_cases hv : v.val < m
      · simp only [hv, ↓reduceIte]
        let i0 : Fin m := ⟨v.val, hv⟩
        have hsub : (Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K + 1) ⊆
            insert i0 (Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K) := fun i hi => by
          have hlt := (Finset.mem_filter.mp hi).2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h1
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · have hveq : rsX m i = v := by
              have h' : τ.symm (rsX m i) = ⟨K, hK⟩ := Fin.ext h1
              simpa [v] using congrArg τ h'
            have hii0 : i = i0 := Fin.ext (by have := congrArg Fin.val hveq; simpa [rsX, i0] using this)
            rw [hii0]; exact Finset.mem_insert_self _ _
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · simp only [hv, ↓reduceIte, Nat.add_zero]
        apply Finset.card_le_card; intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hne : (τ.symm (rsX m i)).val ≠ K := fun he => by
          have hveq : rsX m i = v := by
            have := congrArg τ (Fin.ext he : τ.symm (rsX m i) = ⟨K, hK⟩); simpa [v] using this
          exact hv (by rw [← hveq]; exact i.isLt)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hY : (Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K + 1).card ≤
        (Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K).card +
          if m ≤ v.val ∧ v.val < 2 * m then 1 else 0 := by
      by_cases hv : m ≤ v.val ∧ v.val < 2 * m
      · simp only [hv, ↓reduceIte]
        let j0 : Fin m := ⟨v.val - m, by omega⟩
        have hsub : (Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K + 1) ⊆
            insert j0 (Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K) := fun j hj => by
          have hlt := (Finset.mem_filter.mp hj).2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h1
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · have hveq : rsY m j = v := by
              have := congrArg τ (Fin.ext h1 : τ.symm (rsY m j) = ⟨K, hK⟩); simpa [v] using this
            have : j = j0 := Fin.ext (by have := congrArg Fin.val hveq; dsimp [rsY, j0] at this ⊢; omega)
            rw [this]; exact Finset.mem_insert_self _ _
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · simp only [hv, ↓reduceIte, Nat.add_zero]
        apply Finset.card_le_card; intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hne : (τ.symm (rsY m j)).val ≠ K := fun he => by
          have hveq : rsY m j = v := by
            have := congrArg τ (Fin.ext he : τ.symm (rsY m j) = ⟨K, hK⟩); simpa [v] using this
          exact hv (by rw [← hveq]; dsimp [rsY]; omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    dsimp only [cntXY]; split_ifs at hX hY <;> omega
  have hIVT : ∀ N ≤ 5 * m, m ≤ cntXY N → ∃ K ≤ N, cntXY K = m := by
    intro N; induction N with
    | zero => intro _ h; omega
    | succ N ih =>
        intro hN hge
        by_cases hprev : m ≤ cntXY N
        · obtain ⟨K, hKN, hKm⟩ := ih (by omega) hprev; exact ⟨K, by omega, hKm⟩
        · have hs := hstep N (by omega)
          exact ⟨N + 1, Nat.le_refl _, by omega⟩
  obtain ⟨K, hK, hKm⟩ := hIVT (5 * m) (Nat.le_refl _) (by omega)
  let XL := Finset.univ.filter fun i : Fin m => (τ.symm (rsX m i)).val < K
  let XR := Finset.univ.filter fun i : Fin m => ¬ (τ.symm (rsX m i)).val < K
  let YL := Finset.univ.filter fun j : Fin m => (τ.symm (rsY m j)).val < K
  let YR := Finset.univ.filter fun j : Fin m => ¬ (τ.symm (rsY m j)).val < K
  have ha : XL.card + YL.card = m := hKm
  have hXtot : XL.card + XR.card = m := by
    simpa [XL, XR] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => (τ.symm (rsX m i)).val < K)
  have hYtot : YL.card + YR.card = m := by
    simpa [YL, YR] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j => (τ.symm (rsY m j)).val < K)
  let cross : Fin m → Finset (Fin m) := fun s =>
    Finset.univ.filter fun i : Fin m =>
      decide ((τ.symm (rsX m i)).val < K) ≠ decide ((τ.symm (rsY m (rsShift m i s))).val < K)
  have hsum : ∑ s : Fin m, (cross s).card = XL.card * YR.card + XR.card * YL.card := by
    have h1 : ∑ s : Fin m, (cross s).card =
        ∑ i : Fin m, (Finset.univ.filter fun s : Fin m =>
          decide ((τ.symm (rsX m i)).val < K) ≠
          decide ((τ.symm (rsY m (rsShift m i s))).val < K)).card := by
      simp only [cross, Finset.card_filter]; rw [Finset.sum_comm]
    rw [h1]
    have hbij : ∀ i : Fin m,
        (Finset.univ.filter fun s : Fin m =>
          decide ((τ.symm (rsX m i)).val < K) ≠
          decide ((τ.symm (rsY m (rsShift m i s))).val < K)).card =
        if (τ.symm (rsX m i)).val < K then YR.card else YL.card := fun i => by
      split_ifs with hxi
      · refine Finset.card_bij (fun s _ => rsShift m i s) ?_ ?_ ?_
        · intro s hs
          have hc := (Finset.mem_filter.mp hs).2
          simp only [decide_eq_true hxi, ne_eq, decide_eq_true_eq] at hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hc (by simp [h])⟩
        · intro s₁ _ s₂ _ heq
          have h1' := congrArg (fun j => rsUnshift m j i) heq
          have hcomm : ∀ a b : Fin m, rsShift m a b = rsShift m b a := fun a b =>
            Fin.ext (by simp [rsShift, Nat.add_comm])
          rw [hcomm i s₁, hcomm i s₂, rsUnshift_rsShift, rsUnshift_rsShift] at h1'; exact h1'
        · intro j hj
          have hcomm : rsShift m i (rsUnshift m j i) = j := by
            have hc : rsShift m i (rsUnshift m j i) = rsShift m (rsUnshift m j i) i :=
              Fin.ext (by simp [rsShift, Nat.add_comm])
            rw [hc, rsShift_rsUnshift]
          refine ⟨rsUnshift m j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcomm⟩
          rw [hcomm]; have hnj := (Finset.mem_filter.mp hj).2; simp [hxi, hnj]
      · refine Finset.card_bij (fun s _ => rsShift m i s) ?_ ?_ ?_
        · intro s hs
          have hc := (Finset.mem_filter.mp hs).2
          simp only [decide_eq_false hxi, ne_eq, decide_eq_false_iff_not] at hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by by_contra h; exact hc (by simp [h])⟩
        · intro s₁ _ s₂ _ heq
          have h1' := congrArg (fun j => rsUnshift m j i) heq
          have hcomm : ∀ a b : Fin m, rsShift m a b = rsShift m b a := fun a b =>
            Fin.ext (by simp [rsShift, Nat.add_comm])
          rw [hcomm i s₁, hcomm i s₂, rsUnshift_rsShift, rsUnshift_rsShift] at h1'; exact h1'
        · intro j hj
          have hcomm : rsShift m i (rsUnshift m j i) = j := by
            have hc : rsShift m i (rsUnshift m j i) = rsShift m (rsUnshift m j i) i :=
              Fin.ext (by simp [rsShift, Nat.add_comm])
            rw [hc, rsShift_rsUnshift]
          refine ⟨rsUnshift m j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcomm⟩
          rw [hcomm]; have hlj := (Finset.mem_filter.mp hj).2; simp [hxi, hlj]
    simp_rw [hbij, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    rfl
  have hge : m * (m / 2) ≤ ∑ s : Fin m, (cross s).card := by
    rw [hsum]
    have hYR : YR.card = XL.card := by omega
    have hXR : XR.card = YL.card := by omega
    rw [hYR, hXR]
    have hsq : m * m ≤ 2 * (XL.card * XL.card + YL.card * YL.card) := by
      have : m = XL.card + YL.card := ha.symm
      by_cases hle : XL.card ≤ YL.card <;> nlinarith
    have hhalf : 2 * (m * (m / 2)) ≤ m * m := by
      have : 2 * (m / 2) ≤ m := by omega
      nlinarith
    omega
  refine ⟨K, hK, ?_⟩
  by_contra hnone; push Not at hnone
  have hlt : ∑ s : Fin m, (cross s).card < m * (m / 2) := by
    by_cases h0m : m / 2 = 0
    · exfalso; exact absurd (hnone ⟨0, hm⟩) (by omega)
    · calc ∑ s : Fin m, (cross s).card
          ≤ ∑ _ : Fin m, (m / 2 - 1) := Finset.sum_le_sum fun s _ => Nat.le_sub_one_of_lt (hnone s)
        _ = m * (m / 2 - 1) := by simp
        _ < m * (m / 2) := Nat.mul_lt_mul_of_pos_left (by omega) hm
  omega

/-- **All-Orders Exponential Lower Bound for Exact Fixed-Order `OBDD(∧)` on `exactReorderSepCNF`:**
For every `m ≥ 8`, every fixed variable permutation `τ : Equiv.Perm (Fin (5 * m))`, and every
weakening-free fixed-order refutation `P : OBDDConjExactProof τ (exactReorderSepCNF m)`,
`2 ^ (m / 4 - 2) ≤ P.totalSize`. -/
theorem obddConjExact_exactReorderSep_exp_lb {m : Nat} (hm : 8 ≤ m)
    (τ : Equiv.Perm (Fin (5 * m)))
    (P : OBDDConjExactProof τ (exactReorderSepCNF m)) :
    2 ^ (m / 4 - 2) ≤ P.totalSize := by
  have hm0 : 0 < m := by omega
  obtain ⟨K, hK, sStar, hcross⟩ := rs_good_cut_and_shift hm0 τ
  let Icross := Finset.univ.filter fun i : Fin m =>
    decide ((τ.symm (rsX m i)).val < K) ≠
    decide ((τ.symm (rsY m (rsShift m i sStar))).val < K)
  let Pre := obddConjExact_embeds_in_obddReorderConj P
  have hsz_eq : Pre.totalSize = P.totalSize := (obddConjExact_embeds_in_obddReorderConj_size P).1
  rw [← hsz_eq]
  obtain ⟨hlen_anc, hanc⟩ := obddReorderConj_ancClauses_spec Pre
  let anc := reorderConjAncClausesRun [] Pre.steps
  let Good (x : Assignment (5 * m)) : Prop :=
    x (rsZ m sStar) = true ∧ ∀ s : Fin m, s ≠ sStar → x (rsZ m s) = false
  let GoodSat (S : CNF (5 * m)) : Prop := ∃ x, Good x ∧ S.eval x = true
  have hlast_not : ¬ GoodSat (anc.getD (Pre.steps.length - 1) []) := by
    rintro ⟨x, _, hsat⟩
    have hlt : Pre.steps.length - 1 < Pre.steps.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil Pre.nonempty) Nat.one_pos
    have hsp := hanc (Pre.steps.length - 1) hlt
    have hlast_eq : (Pre.steps[Pre.steps.length - 1]).obdd = OBDD.falseConst (5 * m) := by
      have := Pre.last_false; rwa [List.getLast_eq_getElem] at this
    have hev := hsp.2.2 x
    change evalOBDD (Pre.steps[Pre.steps.length - 1]).obdd x = _ at hev
    rw [hlast_eq, evalOBDD_falseConst, hsat] at hev; cases hev
  have hex_bad : ∃ k : Nat, k < Pre.steps.length ∧ ¬ GoodSat (anc.getD k []) :=
    ⟨Pre.steps.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil Pre.nonempty) Nat.one_pos, hlast_not⟩
  classical
  let kStar := Nat.find hex_bad
  have hkStar : kStar < Pre.steps.length ∧ ¬ GoodSat (anc.getD kStar []) := Nat.find_spec hex_bad
  have hkMin : ∀ j < kStar, GoodSat (anc.getD j []) := fun j hj => by
    by_contra hnot; exact Nat.find_min hex_bad hj ⟨Nat.lt_trans hj hkStar.1, hnot⟩
  have hget_step : ∀ k (hk : k < Pre.steps.length),
      anc.getD k [] = reorderConjStepClauses (anc.take k) (Pre.steps[k]) := by
    have haux : ∀ (ss : List (OBDDReorderConjStep (5 * m))) (prevC : List (CNF (5 * m)))
        (k : Nat) (hk : k < ss.length),
        (reorderConjAncClausesRun prevC ss).getD (prevC.length + k) [] =
          reorderConjStepClauses ((reorderConjAncClausesRun prevC ss).take (prevC.length + k)) ss[k] := by
      intro ss; induction ss with
      | nil => intro _ _ hk; cases hk
      | cons s ss ih =>
          intro prevC k hk
          have hpref : ∀ (ts : List (OBDDReorderConjStep (5 * m))) (p : List (CNF (5 * m))),
              (reorderConjAncClausesRun p ts).take p.length = p := by
            intro ts; induction ts with
            | nil => intro p; simp [reorderConjAncClausesRun]
            | cons t ts iht =>
                intro p; simp only [reorderConjAncClausesRun]
                have h1 := iht (p ++ [reorderConjStepClauses p t])
                have h2 : p.length ≤ (p ++ [reorderConjStepClauses p t]).length := by simp
                calc (reorderConjAncClausesRun (p ++ [reorderConjStepClauses p t]) ts).take p.length
                    = ((reorderConjAncClausesRun (p ++ [reorderConjStepClauses p t]) ts).take
                        (p ++ [reorderConjStepClauses p t]).length).take p.length := by
                      rw [List.take_take, Nat.min_eq_left h2]
                  _ = (p ++ [reorderConjStepClauses p t]).take p.length := by rw [h1]
                  _ = p := by simp
          cases k with
          | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero, reorderConjAncClausesRun]
              have h1 := hpref ss (prevC ++ [reorderConjStepClauses prevC s])
              have hlt1 : prevC.length < (prevC ++ [reorderConjStepClauses prevC s]).length := by simp
              have hget1 : (reorderConjAncClausesRun (prevC ++ [reorderConjStepClauses prevC s]) ss).getD
                  prevC.length [] = reorderConjStepClauses prevC s := by
                have h2 := congrArg (fun l => l.getD prevC.length []) h1
                rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt1] at h2
                simpa [List.getD_eq_getElem?_getD] using h2
              have htk1 : (reorderConjAncClausesRun (prevC ++ [reorderConjStepClauses prevC s]) ss).take
                  prevC.length = prevC := by
                calc _ = ((reorderConjAncClausesRun (prevC ++ [reorderConjStepClauses prevC s]) ss).take
                          (prevC ++ [reorderConjStepClauses prevC s]).length).take prevC.length := by
                        rw [List.take_take, Nat.min_eq_left (by simp)]
                  _ = prevC := by rw [h1]; simp
              rw [hget1, htk1]
          | succ k =>
              have hrec := ih (prevC ++ [reorderConjStepClauses prevC s]) k (Nat.lt_of_succ_lt_succ hk)
              simpa only [reorderConjAncClausesRun, List.length_append, List.length_singleton,
                Nat.add_assoc, Nat.add_comm 1 k, List.getElem_cons_succ] using hrec
    intro k hk; simpa using haux Pre.steps [] k hk
  have hsingle_good : ∀ c ∈ exactReorderSepCNF m, GoodSat [c] := fun c hc => by
    have hc_any : c ∈ rsShiftCNF m hm0 sStar ∨ c ∉ rsShiftCNF m hm0 sStar := Classical.em _
    have hother : ∃ cDel ∈ rsShiftCNF m hm0 sStar, cDel ≠ c := by
      by_cases h1 : rsMatchPos m sStar ⟨0, hm0⟩ = c
      · refine ⟨rsMatchNeg m sStar ⟨0, hm0⟩, List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨0, hm0⟩, List.mem_finRange _, List.mem_append_left _
            (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩), fun he => ?_⟩
        rw [← h1] at he; simp [rsMatchPos, rsMatchNeg] at he
      · exact ⟨rsMatchPos m sStar ⟨0, hm0⟩, List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨⟨0, hm0⟩, List.mem_finRange _, List.mem_append_left _
            (List.mem_append_left _ List.mem_cons_self)⟩), h1⟩
    obtain ⟨cDel, hcDel, hne⟩ := hother
    obtain ⟨_, _, hsat⟩ := rsShiftCNF_sat_except hm0 sStar hcDel
    obtain ⟨a, ha1, ha0, hall, _⟩ := hsat (fun _ => false)
    exact ⟨a, ⟨ha1, ha0⟩, by simp [CNF.eval, hall c hc (Ne.symm hne)]⟩
  have hstep_conj : ∃ i j : Nat, i < kStar ∧ j < kStar ∧
      anc.getD kStar [] = anc.getD i [] ++ anc.getD j [] := by
    have hPre_mem : Pre.steps[kStar] =
        (P.steps[kStar]'(by simpa [Pre, obddConjExact_embeds_in_obddReorderConj] using hkStar.1)).toReorderConj τ := by
      simp [Pre, obddConjExact_embeds_in_obddReorderConj]
    have hstep_eq := hget_step kStar hkStar.1
    cases hs : P.steps[kStar]'(by simpa [Pre, obddConjExact_embeds_in_obddReorderConj] using hkStar.1) with
    | axiomClause c D =>
        exfalso
        have hmem := (hanc kStar hkStar.1).1 c (by
          rw [hstep_eq, hPre_mem, hs]; exact List.mem_cons_self)
        apply hkStar.2
        rw [hstep_eq, hPre_mem, hs]; exact hsingle_good c hmem
    | conjEquiv i j D =>
        have hv_all : obddReorderConjStepsValid (exactReorderSepCNF m) [] Pre.steps = true := Pre.valid
        have hij : i < kStar ∧ j < kStar := by
          have hval : ∀ (ss : List (OBDDReorderConjStep (5 * m))) (prev : List (OrderedOBDD (5 * m)))
              (k : Nat) (hk : k < ss.length),
              obddReorderConjStepsValid (exactReorderSepCNF m) prev ss = true →
              (ss[k]).isValid (exactReorderSepCNF m) (prev ++ (ss.take k).map OBDDReorderConjStep.line) = true := by
            intro ss; induction ss with
            | nil => intro _ _ hk; cases hk
            | cons s ss ih =>
                intro prev k hk hv
                simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
                cases k with
                | zero => simpa using hv.1
                | succ k =>
                    simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
                      ih (prev ++ [s.line]) k (Nat.lt_of_succ_lt_succ hk) hv.2
          have hvk := hval Pre.steps [] kStar hkStar.1 hv_all
          rw [hPre_mem, hs] at hvk
          dsimp only [OBDDConjExactStep.toReorderConj, OBDDReorderConjStep.isValid, List.nil_append] at hvk
          let ls := (Pre.steps.take kStar).map OBDDReorderConjStep.line
          rcases hi : ls[i]? with _ | L₁
          · dsimp only [ls] at hi; rw [hi] at hvk; cases hvk
          · rcases hj : ls[j]? with _ | L₂
            · dsimp only [ls] at hi hj; rw [hi, hj] at hvk; cases hvk
            · have hi' := (List.getElem?_eq_some_iff.mp hi).1
              have hj' := (List.getElem?_eq_some_iff.mp hj).1
              simp only [ls, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hkStar.1)] at hi' hj'
              exact ⟨hi', hj'⟩
        refine ⟨i, j, hij.1, hij.2, ?_⟩
        rw [hstep_eq, hPre_mem, hs]
        dsimp only [OBDDConjExactStep.toReorderConj, reorderConjStepClauses]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hij.1, List.getElem?_take_of_lt hij.2]
  obtain ⟨i, j, hik, hjk, hS_eq⟩ := hstep_conj
  let S₁ := anc.getD i []; let S₂ := anc.getD j []
  have hcov : ∀ c ∈ rsShiftCNF m hm0 sStar, c ∈ S₁ ∨ c ∈ S₂ := fun c hc => by
    by_contra hnot; push Not at hnot
    obtain ⟨_, _, hsat⟩ := rsShiftCNF_sat_except hm0 sStar hc
    obtain ⟨a, ha1, ha0, hall, _⟩ := hsat (fun _ => false)
    apply hkStar.2; refine ⟨a, ⟨ha1, ha0⟩, (CNF.eval_eq_true_iff _ _).mpr fun d hd => ?_⟩
    have hd_mem := (hanc kStar hkStar.1).1 d hd
    have hd_ne : d ≠ c := by
      intro he; subst he; rw [hS_eq, List.mem_append] at hd
      exact hd.elim hnot.1 hnot.2
    exact hall d hd_mem hd_ne
  have hmiss : ∀ S : CNF (5 * m), GoodSat S → ∃ cDel ∈ rsShiftCNF m hm0 sStar, cDel ∉ S :=
      fun S ⟨a, ⟨ha1, _⟩, hsat⟩ => by
    by_contra hall; push Not at hall
    have hev : (rsShiftCNF m hm0 sStar).eval a = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc => (CNF.eval_eq_true_iff _ _).mp hsat c (hall c hc)
    rw [rsShiftCNF_eval hm0 sStar a, ha1] at hev; cases hev
  let I₁ := Icross.filter fun r => decide (rsMatchPos m sStar r ∈ S₁)
  let I₂ := Icross.filter fun r => decide (rsMatchPos m sStar r ∈ S₂)
  have hI_cov : Icross.card ≤ I₁.card + I₂.card := by
    have hsub : Icross ⊆ I₁ ∪ I₂ := fun r hr => by
      have hmr : rsMatchPos m sStar r ∈ rsShiftCNF m hm0 sStar :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
          List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩)
      rcases hcov _ hmr with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, decide_eq_true h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, decide_eq_true h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le I₁ I₂)
  have hside_lb : ∀ (idx : Nat) (hidx : idx < Pre.steps.length) (Iown : Finset (Fin m)),
      m / 4 ≤ Iown.card →
      (∀ r ∈ Iown, r ∈ Icross ∧ rsMatchPos m sStar r ∈ anc.getD idx []) →
      GoodSat (anc.getD idx []) →
      2 ^ (m / 4 - 2) ≤ Pre.totalSize := fun idx hidx Iown hcard hown hgs => by
    obtain ⟨cDel, hcDel, hnin⟩ := hmiss _ hgs
    obtain ⟨Res, hRes_card, hsat⟩ := rsShiftCNF_sat_except hm0 sStar hcDel
    let Ifree := Iown \ Res
    have hfree_card : m / 4 - 2 ≤ Ifree.card := by
      have h1 : Ifree.card + (Iown ∩ Res).card = Iown.card := Finset.card_sdiff_add_card_inter Iown Res
      have h2 : (Iown ∩ Res).card ≤ Res.card := Finset.card_le_card Finset.inter_subset_right
      omega
    let Lf := Ifree.toList
    have hLf_len : Lf.length = Ifree.card := Finset.length_toList Ifree
    have hLf_nd : Lf.Nodup := Ifree.nodup_toList
    let k0 := m / 4 - 2
    let enc : Fin (2 ^ k0) → Fin m → Bool := fun code r =>
      if h : ∃ t : Fin k0, Lf[t.val]'(by omega) = r then
        Nat.testBit code.val (Classical.choose h).val
      else false
    let aFn : Fin (2 ^ k0) → Assignment (5 * m) := fun code =>
      Classical.choose (hsat (enc code))
    have haSpec : ∀ code,
        aFn code (rsZ m sStar) = true ∧
        (∀ s, s ≠ sStar → aFn code (rsZ m s) = false) ∧
        (∀ c ∈ exactReorderSepCNF m, c ≠ cDel → c.eval (aFn code) = true) ∧
        (∀ r ∉ Res, aFn code (rsX m r) = enc code r ∧ aFn code (rsY m (rsShift m r sStar)) = enc code r) :=
      fun code => Classical.choose_spec (hsat (enc code))
    have hL_sp := hanc idx hidx
    have hord_eq : (Pre.steps[idx]).line.ord = τ := by
      have : Pre.steps[idx] =
          (P.steps[idx]'(by simpa [Pre, obddConjExact_embeds_in_obddReorderConj] using hidx)).toReorderConj τ := by
        simp [Pre, obddConjExact_embeds_in_obddReorderConj]
      rw [this]; cases P.steps[idx]'(by simpa [Pre, obddConjExact_embeds_in_obddReorderConj] using hidx) <;> rfl
    have hordD : WellOrderedOBDD τ (Pre.steps[idx]).obdd = true := by
      have h1 := hL_sp.2.1; rw [hord_eq] at h1; exact h1
    have hD_sat : ∀ code, evalOBDD (Pre.steps[idx]).obdd (aFn code) = true := fun code => by
      change evalOBDD (Pre.steps[idx]).line.obdd (aFn code) = true
      rw [hL_sp.2.2, CNF.eval_eq_true_iff]
      intro c hc
      exact (haSpec code).2.2.1 c (hL_sp.1 c hc) (fun he => hnin (he ▸ hc))
    have hdist : ∀ c₁ c₂ : Fin (2 ^ k0), c₁ ≠ c₂ →
        ∃ b : Assignment (5 * m),
          evalOBDD (Pre.steps[idx]).obdd (mergeByOrder τ K (aFn c₁) b) ≠
          evalOBDD (Pre.steps[idx]).obdd (mergeByOrder τ K (aFn c₂) b) := fun c₁ c₂ hne => by
      have hex_bit : ∃ t : Fin k0, Nat.testBit c₁.val t.val ≠ Nat.testBit c₂.val t.val := by
        by_contra hall; push Not at hall
        apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro t
        by_cases ht : t < k0
        · exact hall ⟨t, ht⟩
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c₁.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c₂.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      obtain ⟨t, hbt⟩ := hex_bit
      let r := Lf[t.val]'(by omega)
      have hr_free : r ∈ Ifree := Finset.mem_toList.mp (List.getElem_mem _)
      have hr_own : r ∈ Iown := (Finset.mem_sdiff.mp hr_free).1
      have hr_nres : r ∉ Res := (Finset.mem_sdiff.mp hr_free).2
      have henc : ∀ code, enc code r = Nat.testBit code.val t.val := fun code => by
        have hex : ∃ t' : Fin k0, Lf[t'.val]'(by omega) = r := ⟨t, rfl⟩
        dsimp only [enc]; simp only [hex, ↓reduceDIte]
        have heqt : Classical.choose hex = t := by
          have h1 := Classical.choose_spec hex
          exact Fin.ext ((List.Nodup.getElem_inj_iff hLf_nd).mp h1)
        rw [heqt]
      have hfalse_of : ∀ p q : Fin (2 ^ k0),
          mergeByOrder τ K (aFn p) (aFn q) (rsX m r) = true →
          mergeByOrder τ K (aFn p) (aFn q) (rsY m (rsShift m r sStar)) = false →
          evalOBDD (Pre.steps[idx]).obdd (mergeByOrder τ K (aFn p) (aFn q)) = false := fun p q hxt hyf => by
        change evalOBDD (Pre.steps[idx]).line.obdd _ = false
        rw [hL_sp.2.2]; cases hev : (anc.getD idx []).eval (mergeByOrder τ K (aFn p) (aFn q)); · rfl
        exfalso
        have hcl := (CNF.eval_eq_true_iff _ _).mp hev (rsMatchPos m sStar r) (hown r hr_own).2
        have hzm : mergeByOrder τ K (aFn p) (aFn q) (rsZ m sStar) = true := by
          dsimp only [mergeByOrder]; split_ifs <;> exact (haSpec _).1
        simp only [rsMatchPos, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
          hzm, hxt, hyf] at hcl
        cases hcl
      have hcr := (Finset.mem_filter.mp (hown r hr_own).1).2
      have hself : ∀ p, mergeByOrder τ K (aFn p) (aFn p) = aFn p := fun p => by
        funext v; dsimp [mergeByOrder]; split_ifs <;> rfl
      by_cases hxL : (τ.symm (rsX m r)).val < K
      · have hyR : ¬ (τ.symm (rsY m (rsShift m r sStar))).val < K := by
          intro hyL; exact hcr (by simp [hxL, hyL])
        cases hb1 : Nat.testBit c₁.val t.val with
        | true =>
            have hb2 : Nat.testBit c₂.val t.val = false := by
              cases hb2' : Nat.testBit c₂.val t.val <;> simp_all
            refine ⟨aFn c₂, ?_⟩
            rw [hself c₂, hD_sat c₂, hfalse_of c₁ c₂
              (by simp [mergeByOrder, hxL, (haSpec c₁).2.2.2 r hr_nres, henc, hb1])
              (by simp [mergeByOrder, hyR, (haSpec c₂).2.2.2 r hr_nres, henc, hb2])]
            decide
        | false =>
            have hb2 : Nat.testBit c₂.val t.val = true := by
              cases hb2' : Nat.testBit c₂.val t.val <;> simp_all
            refine ⟨aFn c₁, ?_⟩
            rw [hself c₁, hD_sat c₁, hfalse_of c₂ c₁
              (by simp [mergeByOrder, hxL, (haSpec c₂).2.2.2 r hr_nres, henc, hb2])
              (by simp [mergeByOrder, hyR, (haSpec c₁).2.2.2 r hr_nres, henc, hb1])]
            decide
      · have hyL : (τ.symm (rsY m (rsShift m r sStar))).val < K := by
          by_contra hyR; exact hcr (by simp [hxL, hyR])
        cases hb1 : Nat.testBit c₁.val t.val with
        | false =>
            have hb2 : Nat.testBit c₂.val t.val = true := by
              cases hb2' : Nat.testBit c₂.val t.val <;> simp_all
            refine ⟨aFn c₂, ?_⟩
            rw [hself c₂, hD_sat c₂, hfalse_of c₁ c₂
              (by simp [mergeByOrder, hxL, (haSpec c₂).2.2.2 r hr_nres, henc, hb2])
              (by simp [mergeByOrder, hyL, (haSpec c₁).2.2.2 r hr_nres, henc, hb1])]
            decide
        | true =>
            have hb2 : Nat.testBit c₂.val t.val = false := by
              cases hb2' : Nat.testBit c₂.val t.val <;> simp_all
            refine ⟨aFn c₁, ?_⟩
            rw [hself c₁, hD_sat c₁, hfalse_of c₂ c₁
              (by simp [mergeByOrder, hxL, (haSpec c₁).2.2.2 r hr_nres, henc, hb1])
              (by simp [mergeByOrder, hyL, (haSpec c₂).2.2.2 r hr_nres, henc, hb2])]
            decide
    have hD_le_tot : (Pre.steps[idx]).obdd.size ≤ Pre.totalSize := by
      have hfold : ∀ (ls : List (OBDDReorderConjStep (5 * m))) (acc : Nat)
          (s : OBDDReorderConjStep (5 * m)), s ∈ ls →
          s.obdd.size ≤ ls.foldl (fun a t => a + t.obdd.size) acc := by
        intro ls; induction ls with
        | nil => intro _ _ h; cases h
        | cons t ts ih =>
            intro acc s hs
            have hmono : ∀ (us : List (OBDDReorderConjStep (5 * m))) (a : Nat),
                a ≤ us.foldl (fun x y => x + y.obdd.size) a := by
              intro us; induction us with
              | nil => intro a; exact Nat.le_refl a
              | cons u us' ihu => intro a; exact (Nat.le_add_right a _).trans (ihu _)
            rcases List.mem_cons.mp hs with rfl | hmem
            · exact (Nat.le_add_left _ acc).trans (hmono ts _)
            · exact ih _ s hmem
      exact hfold Pre.steps 0 _ (List.getElem_mem hidx)
    exact (obdd_size_ge_distinct_subfunctions τ K hK hordD aFn hdist).trans hD_le_tot
  by_cases h1 : m / 4 ≤ I₁.card
  · exact hside_lb i (Nat.lt_trans hik hkStar.1) I₁ h1
      (fun r hr => ⟨(Finset.mem_filter.mp hr).1, of_decide_eq_true (Finset.mem_filter.mp hr).2⟩)
      (hkMin i hik)
  · exact hside_lb j (Nat.lt_trans hjk hkStar.1) I₂ (by have : m / 2 ≤ Icross.card := hcross; omega)
      (fun r hr => ⟨(Finset.mem_filter.mp hr).1, of_decide_eq_true (Finset.mem_filter.mp hr).2⟩)
      (hkMin j hjk)

/-! ### Section 3B: Polynomial `OBDD(∧, reorder)` Upper Bound & Strict Separation -/

private def rsOrderFwd (m : Nat) (hm : 0 < m) (s : Fin m) (lvl : Fin (5 * m)) : Fin (5 * m) :=
  if h0 : lvl.val = 0 then rsZ m s
  else if hblk : lvl.val < 1 + 4 * m then
    let i : Fin m := ⟨(lvl.val - 1) / 4, by omega⟩
    let r := (lvl.val - 1) % 4
    if r = 0 then rsX m i
    else if r = 1 then rsY m (rsShift m i s)
    else if r = 2 then rsP m i
    else rsQ m i
  else
    let k := lvl.val - (1 + 4 * m)
    rsZ m ⟨(s.val + 1 + k) % m, Nat.mod_lt _ hm⟩

private def rsOrderInv (m : Nat) (hm : 0 < m) (s : Fin m) (v : Fin (5 * m)) : Fin (5 * m) :=
  let blk := v.val / m
  let off : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
  if blk = 0 then ⟨1 + 4 * off.val, by omega⟩
  else if blk = 1 then ⟨1 + 4 * (rsUnshift m off s).val + 1, by omega⟩
  else if blk = 2 then ⟨1 + 4 * off.val + 2, by omega⟩
  else if blk = 3 then ⟨1 + 4 * off.val + 3, by omega⟩
  else if hos : off = s then ⟨0, by omega⟩
  else ⟨1 + 4 * m + ((off.val + m - s.val) % m - 1), by
    have hne : off.val ≠ s.val := fun e => hos (Fin.ext e)
    have hpos : 0 < (off.val + m - s.val) % m := by
      have ho := off.isLt; have hs := s.isLt
      by_cases hlt : off.val < s.val
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show off.val + m - s.val = (off.val - s.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hltm : (off.val + m - s.val) % m < m := Nat.mod_lt _ hm
    omega⟩

private theorem rsOrderInv_rsZ {m : Nat} (hm : 0 < m) (s s' : Fin m) :
    rsOrderInv m hm s (rsZ m s') =
      if hos : s' = s then ⟨0, by omega⟩
      else ⟨1 + 4 * m + ((s'.val + m - s.val) % m - 1), by
        have hne : s'.val ≠ s.val := fun e => hos (Fin.ext e)
        have hpos : 0 < (s'.val + m - s.val) % m := by
          have ho := s'.isLt; have hs := s.isLt
          by_cases hlt : s'.val < s.val
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show s'.val + m - s.val = (s'.val - s.val) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hltm : (s'.val + m - s.val) % m < m := Nat.mod_lt _ hm; omega⟩ := by
  dsimp only [rsOrderInv, rsZ]
  have hd4 : (4 * m + s'.val) / m = 4 := rs_div_mul 4 s'.val m s'.isLt
  have hrm4 : (4 * m + s'.val) % m = s'.val := rs_mod_mul 4 s'.val m s'.isLt
  have hmo : (⟨(4 * m + s'.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = s' := Fin.ext hrm4
  simp only [hd4, hmo, hrm4, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
    show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]

private def rsOrder (m : Nat) (hm : 0 < m) (s : Fin m) : Equiv.Perm (Fin (5 * m)) where
  toFun := rsOrderFwd m hm s
  invFun := rsOrderInv m hm s
  left_inv lvl := by
    apply Fin.ext; dsimp only [rsOrderFwd]
    have hlvl := lvl.isLt
    by_cases h0 : lvl.val = 0
    · simp only [h0, ↓reduceDIte]; rw [rsOrderInv_rsZ]; simp [h0]
    · by_cases hblk : lvl.val < 1 + 4 * m
      · simp only [h0, hblk, ↓reduceDIte]
        set i : Fin m := ⟨(lvl.val - 1) / 4, by omega⟩
        set r := (lvl.val - 1) % 4
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        have hlv : 1 + 4 * i.val + r = lvl.val := by dsimp [i, r]; omega
        rcases hr with hr0 | hr1 | hr2 | hr3
        · simp only [hr0, ↓reduceIte, rsOrderInv, rsX, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
          omega
        · simp only [hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, rsOrderInv, rsY]
          have hj := (rsShift m i s).isLt
          have hd : (m + (rsShift m i s).val) / m = 1 := by
            have := rs_div_mul 1 (rsShift m i s).val m hj; simpa using this
          have hmo : (⟨(m + (rsShift m i s).val) % m, Nat.mod_lt _ hm⟩ : Fin m) = rsShift m i s :=
            Fin.ext (by have := rs_mod_mul 1 (rsShift m i s).val m hj; simpa using this)
          simp only [hd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hmo, rsUnshift_rsShift]; omega
        · simp only [hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
            rsOrderInv, rsP]
          have hd2 : (2 * m + i.val) / m = 2 := rs_div_mul 2 i.val m i.isLt
          have hm2 : (2 * m + i.val) % m = i.val := rs_mod_mul 2 i.val m i.isLt
          simp only [hd2, hm2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          omega
        · simp only [hr3, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte, rsOrderInv, rsQ]
          have hd3 : (3 * m + i.val) / m = 3 := rs_div_mul 3 i.val m i.isLt
          have hm3 : (3 * m + i.val) % m = i.val := rs_mod_mul 3 i.val m i.isLt
          simp only [hd3, hm3, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          omega
      · simp only [h0, hblk, ↓reduceDIte]
        set k := lvl.val - (1 + 4 * m)
        have hk : k + 1 < m := by dsimp [k]; omega
        rw [rsOrderInv_rsZ]
        have hsub : ((s.val + 1 + k) % m + m - s.val) % m = k + 1 := by
          have hs := s.isLt
          by_cases hlt : s.val + 1 + k < m
          · rw [Nat.mod_eq_of_lt hlt, show s.val + 1 + k + m - s.val = (k + 1) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hin : (s.val + 1 + k) % m = s.val + 1 + k - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hin, show s.val + 1 + k - m + m - s.val = k + 1 by omega, Nat.mod_eq_of_lt hk]
        have hne : (⟨(s.val + 1 + k) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ s := fun he => by
          have hv' : (s.val + 1 + k) % m = s.val := congrArg Fin.val he
          rw [hv'] at hsub
          have : (s.val + m - s.val) % m = 0 := by
            rw [show s.val + m - s.val = m by omega, Nat.mod_self]
          omega
        dsimp only [k] at hne hsub
        simp only [hne, ↓reduceDIte, hsub]; omega
  right_inv v := by
    apply Fin.ext
    let blk := v.val / m
    let off : Fin m := ⟨v.val % m, Nat.mod_lt _ hm⟩
    have hv : blk * m + off.val = v.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m
    have hoff : off.val < m := off.isLt
    have hblk_lt : blk < 5 :=
      Nat.div_lt_of_lt_mul (by have := v.isLt; omega : v.val < m * 5)
    have hblk_cases : blk = 0 ∨ blk = 1 ∨ blk = 2 ∨ blk = 3 ∨ blk = 4 := by
      have : ∀ b : Nat, b < 5 → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := fun b hb => by omega
      exact this blk hblk_lt
    rcases hblk_cases with hb | hb | hb | hb | hb
    · rw [hb] at hv
      have hinv : rsOrderInv m hm s v = ⟨1 + 4 * off.val, by omega⟩ := by
        apply Fin.ext; dsimp only [rsOrderInv]
        change (if blk = 0 then (⟨1 + 4 * off.val, _⟩ : Fin (5 * m)) else _).val = _
        simp only [hb, ↓reduceIte]
      rw [hinv]; dsimp only [rsOrderFwd]
      simp only [show 1 + 4 * off.val ≠ 0 by omega, show 1 + 4 * off.val < 1 + 4 * m by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide : 0 < 4),
        Nat.mul_mod_right, ↓reduceIte, rsX]
      omega
    · rw [hb] at hv
      have hun := (rsUnshift m off s).isLt
      have hinv : rsOrderInv m hm s v = ⟨1 + 4 * (rsUnshift m off s).val + 1, by omega⟩ := by
        apply Fin.ext; dsimp only [rsOrderInv]
        change (if blk = 0 then _ else if blk = 1 then
          (⟨1 + 4 * (rsUnshift m off s).val + 1, _⟩ : Fin (5 * m)) else _).val = _
        simp only [hb, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [hinv]; dsimp only [rsOrderFwd]
      have hd : (1 + 4 * (rsUnshift m off s).val + 1 - 1) / 4 = (rsUnshift m off s).val := by omega
      have hm4 : (1 + 4 * (rsUnshift m off s).val + 1 - 1) % 4 = 1 := by omega
      simp only [show 1 + 4 * (rsUnshift m off s).val + 1 ≠ 0 by omega,
        show 1 + 4 * (rsUnshift m off s).val + 1 < 1 + 4 * m by omega, ↓reduceDIte, hd, hm4,
        show (1 : Nat) ≠ 0 by decide, ↓reduceIte, rsY, Fin.eta, rsShift_rsUnshift]
      omega
    · rw [hb] at hv
      have hinv : rsOrderInv m hm s v = ⟨1 + 4 * off.val + 2, by omega⟩ := by
        apply Fin.ext; dsimp only [rsOrderInv]
        change (if blk = 0 then _ else if blk = 1 then _ else if blk = 2 then
          (⟨1 + 4 * off.val + 2, _⟩ : Fin (5 * m)) else _).val = _
        simp only [hb, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [hinv]; dsimp only [rsOrderFwd]
      have hd : (1 + 4 * off.val + 2 - 1) / 4 = off.val := by omega
      have hm4 : (1 + 4 * off.val + 2 - 1) % 4 = 2 := by omega
      simp only [show 1 + 4 * off.val + 2 ≠ 0 by omega, show 1 + 4 * off.val + 2 < 1 + 4 * m by omega,
        ↓reduceDIte, hd, hm4, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, rsP]
      omega
    · rw [hb] at hv
      have hinv : rsOrderInv m hm s v = ⟨1 + 4 * off.val + 3, by omega⟩ := by
        apply Fin.ext; dsimp only [rsOrderInv]
        change (if blk = 0 then _ else if blk = 1 then _ else if blk = 2 then _ else if blk = 3 then
          (⟨1 + 4 * off.val + 3, _⟩ : Fin (5 * m)) else _).val = _
        simp only [hb, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      rw [hinv]; dsimp only [rsOrderFwd]
      have hd : (1 + 4 * off.val + 3 - 1) / 4 = off.val := by omega
      have hm4 : (1 + 4 * off.val + 3 - 1) % 4 = 3 := by omega
      simp only [show 1 + 4 * off.val + 3 ≠ 0 by omega, show 1 + 4 * off.val + 3 < 1 + 4 * m by omega,
        ↓reduceDIte, hd, hm4, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, ↓reduceIte, rsQ]
      omega
    · rw [hb] at hv
      by_cases hos : off = s
      · have hinv : rsOrderInv m hm s v = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only [rsOrderInv]
          change (if blk = 0 then _ else if blk = 1 then _ else if blk = 2 then _ else if blk = 3 then _
            else if h : off = s then (⟨0, _⟩ : Fin (5 * m)) else _).val = _
          simp only [hb, hos, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
            show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte, ↓reduceDIte]
        rw [hinv]; dsimp only [rsOrderFwd]
        simp only [↓reduceDIte, rsZ]; rw [← hos]; omega
      · have hpos : 0 < (off.val + m - s.val) % m := by
          have hs := s.isLt
          have hne : off.val ≠ s.val := fun e => hos (Fin.ext e)
          by_cases hlt : off.val < s.val
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show off.val + m - s.val = (off.val - s.val) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hltm : (off.val + m - s.val) % m < m := Nat.mod_lt _ hm
        have hinv : rsOrderInv m hm s v = ⟨1 + 4 * m + ((off.val + m - s.val) % m - 1), by omega⟩ := by
          apply Fin.ext; dsimp only [rsOrderInv]
          change (if blk = 0 then _ else if blk = 1 then _ else if blk = 2 then _ else if blk = 3 then _
            else if h : off = s then _ else
              (⟨1 + 4 * m + ((off.val + m - s.val) % m - 1), _⟩ : Fin (5 * m))).val = _
          simp only [hb, hos, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
            show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte, ↓reduceDIte]
        rw [hinv]; dsimp only [rsOrderFwd]
        have h1 : 1 + 4 * m + ((off.val + m - s.val) % m - 1) ≠ 0 := by omega
        have h2 : ¬ (1 + 4 * m + ((off.val + m - s.val) % m - 1) < 1 + 4 * m) := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, rsZ]
        have hsh : (s.val + 1 + ((off.val + m - s.val) % m - 1)) % m = off.val := by
          have h3 : s.val + 1 + ((off.val + m - s.val) % m - 1) =
              (rsUnshift m off s).val + s.val := by dsimp [rsUnshift]; omega
          rw [h3]; exact congrArg Fin.val (rsShift_rsUnshift off s)
        rw [hsh]; omega

private def rsEncSt (ok zs pPrev qPrev xCur yCur : Bool) : Fin 64 :=
  ⟨ok.toNat + 2 * zs.toNat + 4 * pPrev.toNat + 8 * qPrev.toNat + 16 * xCur.toNat + 32 * yCur.toNat,
    by cases ok <;> cases zs <;> cases pPrev <;> cases qPrev <;> cases xCur <;> cases yCur <;> decide⟩

private def rsDecOk (st : Fin 64) : Bool := st.val % 2 == 1
private def rsDecZs (st : Fin 64) : Bool := (st.val / 2) % 2 == 1
private def rsDecP (st : Fin 64) : Bool := (st.val / 4) % 2 == 1
private def rsDecQ (st : Fin 64) : Bool := (st.val / 8) % 2 == 1
private def rsDecX (st : Fin 64) : Bool := (st.val / 16) % 2 == 1
private def rsDecY (st : Fin 64) : Bool := (st.val / 32) % 2 == 1

private theorem rsDec_rsEnc (ok zs p q x y : Bool) :
    rsDecOk (rsEncSt ok zs p q x y) = ok ∧
    rsDecZs (rsEncSt ok zs p q x y) = zs ∧
    rsDecP (rsEncSt ok zs p q x y) = p ∧
    rsDecQ (rsEncSt ok zs p q x y) = q ∧
    rsDecX (rsEncSt ok zs p q x y) = x ∧
    rsDecY (rsEncSt ok zs p q x y) = y := by
  cases ok <;> cases zs <;> cases p <;> cases q <;> cases x <;> cases y <;> decide

private def rsEvalLocal {m : Nat} (s i : Fin m) (zs pPrev qPrev xCur yCur pCur qCur : Bool)
    (c : Clause (5 * m)) : Bool :=
  c.any fun l =>
    let val :=
      if l.var = rsZ m s then zs
      else if l.var = rsX m i then xCur
      else if l.var = rsY m (rsShift m i s) then yCur
      else if l.var = rsP m i then pCur
      else if l.var = rsQ m i then qCur
      else if hpos : 0 < i.val then
        if l.var = rsP m ⟨i.val - 1, by omega⟩ then pPrev
        else if l.var = rsQ m ⟨i.val - 1, by omega⟩ then qPrev
        else false
      else false
    val == l.sign

private theorem rsEvalLocal_eq {m : Nat} (s i : Fin m) (x : Assignment (5 * m))
    (c : Clause (5 * m))
    (hvars : ∀ l ∈ c, l.var = rsZ m s ∨ l.var = rsX m i ∨ l.var = rsY m (rsShift m i s) ∨
      l.var = rsP m i ∨ l.var = rsQ m i ∨
      (∃ hpos : 0 < i.val, l.var = rsP m ⟨i.val - 1, by omega⟩ ∨
        l.var = rsQ m ⟨i.val - 1, by omega⟩)) :
    rsEvalLocal s i (x (rsZ m s))
      (if hpos : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false)
      (if hpos : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
      (x (rsX m i)) (x (rsY m (rsShift m i s))) (x (rsP m i)) (x (rsQ m i)) c = c.eval x := by
  dsimp only [rsEvalLocal, Clause.eval]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.any_cons, ih (fun l' hl' => hvars l' (List.mem_cons_of_mem _ hl'))]
      congr 1; dsimp only [Lit.eval]
      rcases hvars l List.mem_cons_self with h | h | h | h | h | ⟨hpos, h | h⟩
      · simp [h]
      · simp [h, show rsX m i ≠ rsZ m s from fun e => by have := congrArg Fin.val e; dsimp [rsX, rsZ] at this; omega]
      · simp [h,
          show rsY m (rsShift m i s) ≠ rsZ m s from fun e => by
            have := congrArg Fin.val e; dsimp [rsY, rsZ] at this; omega,
          show rsY m (rsShift m i s) ≠ rsX m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsY, rsX] at this; omega]
      · simp [h,
          show rsP m i ≠ rsZ m s from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsZ] at this; omega,
          show rsP m i ≠ rsX m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsX] at this; omega,
          show rsP m i ≠ rsY m (rsShift m i s) from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsY] at this; omega]
      · simp [h,
          show rsQ m i ≠ rsZ m s from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsZ] at this; omega,
          show rsQ m i ≠ rsX m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsX] at this; omega,
          show rsQ m i ≠ rsY m (rsShift m i s) from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsY] at this; omega,
          show rsQ m i ≠ rsP m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsP] at this; omega]
      · simp [h, hpos,
          show rsP m ⟨i.val - 1, by omega⟩ ≠ rsZ m s from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsZ] at this; omega,
          show rsP m ⟨i.val - 1, by omega⟩ ≠ rsX m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsX] at this; omega,
          show rsP m ⟨i.val - 1, by omega⟩ ≠ rsY m (rsShift m i s) from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsY] at this; omega,
          show rsP m ⟨i.val - 1, by omega⟩ ≠ rsP m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsP] at this; omega,
          show rsP m ⟨i.val - 1, by omega⟩ ≠ rsQ m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsP, rsQ] at this; omega]
      · simp [h, hpos,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsZ m s from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsZ] at this; omega,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsX m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsX] at this; omega,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsY m (rsShift m i s) from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsY] at this; omega,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsP m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsP] at this; omega,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsQ m i from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ] at this; omega,
          show rsQ m ⟨i.val - 1, by omega⟩ ≠ rsP m ⟨i.val - 1, by omega⟩ from fun e => by
            have := congrArg Fin.val e; dsimp [rsQ, rsP] at this; omega]

private def rsSubsetStep (m : Nat) (hm : 0 < m) (s : Fin m) (S : CNF (5 * m))
    (lvl : Fin (5 * m)) (st : Fin 64) (b : Bool) : Fin 64 :=
  let ok := rsDecOk st; let zs := rsDecZs st; let pP := rsDecP st
  let qP := rsDecQ st; let xC := rsDecX st; let yC := rsDecY st
  if lvl.val = 0 then rsEncSt ok b pP qP xC yC
  else if hblk : lvl.val < 1 + 4 * m then
    let i : Fin m := ⟨(lvl.val - 1) / 4, by omega⟩
    let r := (lvl.val - 1) % 4
    if r = 0 then rsEncSt ok zs pP qP b yC
    else if r = 1 then
      let mcs := [rsMatchPos m s i, rsMatchNeg m s i].filter fun c => decide (c ∈ S)
      let ok' := ok && mcs.all (rsEvalLocal s i zs pP qP xC b false false)
      rsEncSt ok' zs pP qP xC b
    else if r = 2 then
      let pcs := (rsPClauses m s i).filter fun c => decide (c ∈ S)
      let ok' := ok && pcs.all (rsEvalLocal s i zs pP qP xC yC b false)
      rsEncSt ok' zs b qP xC yC
    else
      let qcs := (rsQClauses m s i).filter fun c => decide (c ∈ S)
      let ok1 := ok && qcs.all (rsEvalLocal s i zs pP qP xC yC pP b)
      let ok2 :=
        if i.val = m - 1 then
          let fcs := (rsFinalClauses m hm s).filter fun c => decide (c ∈ S)
          ok1 && fcs.all (rsEvalLocal s i zs pP qP xC yC pP b)
        else ok1
      rsEncSt ok2 zs pP b xC yC
  else st

private def rsSubsetOBDD (m : Nat) (hm : 0 < m) (s : Fin m) (S : CNF (5 * m)) : OBDD (5 * m) :=
  dfaToOBDD (rsOrder m hm s) 64 (by decide)
    (rsEncSt true false false false false false) rsDecOk (rsSubsetStep m hm s S)

private theorem parityClausesAux_mem_vars {n : Nat} :
    ∀ (vs : List (Fin n)) (t : Bool) (c : Clause n),
      c ∈ parityClausesAux vs t → ∀ l ∈ c, l.var ∈ vs
  | [], false, _, hc => by cases hc
  | [], true, _, hc => by
      simp only [parityClausesAux, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; intro _ hl; cases hl
  | v :: vs, t, c, hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
        intro l hl; rcases List.mem_cons.mp hl with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClausesAux_mem_vars vs (!t) c₀ hc₀ l hm)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h2
        intro l hl; rcases List.mem_cons.mp hl with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClausesAux_mem_vars vs t c₀ hc₀ l hm)

private theorem rsEvalLocal_filter_eq {m : Nat} (s i : Fin m) (S : CNF (5 * m))
    (x : Assignment (5 * m)) (cs : CNF (5 * m)) (pPrev pCur qCur : Bool)
    (hv : ∀ c ∈ cs, ∀ l ∈ c, l.var = rsZ m s ∨ l.var = rsX m i ∨
      l.var = rsY m (rsShift m i s) ∨ l.var = rsP m i ∨ l.var = rsQ m i ∨
      (∃ hpos : 0 < i.val, l.var = rsP m ⟨i.val - 1, by omega⟩ ∨
        l.var = rsQ m ⟨i.val - 1, by omega⟩))
    (hppv : ∀ c ∈ cs, ∀ l ∈ c, (∀ hpos : 0 < i.val, l.var ≠ rsP m ⟨i.val - 1, by omega⟩) ∨
      pPrev = (if h0 : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false))
    (hpv : ∀ c ∈ cs, ∀ l ∈ c, l.var ≠ rsP m i ∨ pCur = x (rsP m i))
    (hqv : ∀ c ∈ cs, ∀ l ∈ c, l.var ≠ rsQ m i ∨ qCur = x (rsQ m i)) :
    (cs.filter fun c => decide (c ∈ S)).all
      (rsEvalLocal s i (x (rsZ m s)) pPrev
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) pCur qCur) =
    (cs.filter fun c => decide (c ∈ S)).all fun c => c.eval x := by
  have hitem : ∀ c ∈ cs.filter fun c => decide (c ∈ S),
      rsEvalLocal s i (x (rsZ m s)) pPrev
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) pCur qCur c = c.eval x := by
    intro c hc
    have hcm := (List.mem_filter.mp hc).1
    have heq_loc : rsEvalLocal s i (x (rsZ m s)) pPrev
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) pCur qCur c =
      rsEvalLocal s i (x (rsZ m s))
        (if h0 : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false)
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) (x (rsP m i)) (x (rsQ m i)) c := by
      dsimp only [rsEvalLocal]
      have hlit : ∀ l ∈ c,
          ((if l.var = rsZ m s then x (rsZ m s)
            else if l.var = rsX m i then x (rsX m i)
            else if l.var = rsY m (rsShift m i s) then x (rsY m (rsShift m i s))
            else if l.var = rsP m i then pCur
            else if l.var = rsQ m i then qCur
            else if hpos : 0 < i.val then
              if l.var = rsP m ⟨i.val - 1, by omega⟩ then pPrev
              else if l.var = rsQ m ⟨i.val - 1, by omega⟩ then
                if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false
              else false
            else false) == l.sign) =
          ((if l.var = rsZ m s then x (rsZ m s)
            else if l.var = rsX m i then x (rsX m i)
            else if l.var = rsY m (rsShift m i s) then x (rsY m (rsShift m i s))
            else if l.var = rsP m i then x (rsP m i)
            else if l.var = rsQ m i then x (rsQ m i)
            else if hpos : 0 < i.val then
              if l.var = rsP m ⟨i.val - 1, by omega⟩ then
                if h0 : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false
              else if l.var = rsQ m ⟨i.val - 1, by omega⟩ then
                if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false
              else false
            else false) == l.sign) := fun l hl => by
        congr 1; split_ifs with h1 h2 h3 h4 h5 hpos h6 h7
        · rfl
        · rfl
        · rfl
        · exact (hpv c hcm l hl).resolve_left (by simp [h4])
        · exact (hqv c hcm l hl).resolve_left (by simp [h5])
        · exact ((hppv c hcm l hl).resolve_left (fun hall => hall hpos h6)).trans (by simp [hpos])
        · rfl
        · rfl
        · rfl
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [← hlit l hl]⟩,
        fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [hlit l hl]⟩⟩
    rw [heq_loc, rsEvalLocal_eq s i x c (hv c hcm)]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h c hc => by rw [← hitem c hc]; exact h c hc,
    fun h c hc => by rw [hitem c hc]; exact h c hc⟩

private theorem rsEvalLocal_match_eq {m : Nat} (s i : Fin m) (S : CNF (5 * m))
    (x : Assignment (5 * m)) :
    ([rsMatchPos m s i, rsMatchNeg m s i].filter fun c => decide (c ∈ S)).all
      (rsEvalLocal s i (x (rsZ m s))
        (if h0 : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false)
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) false false) =
    ([rsMatchPos m s i, rsMatchNeg m s i].filter fun c => decide (c ∈ S)).all fun c => c.eval x :=
  rsEvalLocal_filter_eq s i S x _ _ false false
    (fun c hc l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [rsMatchPos, rsMatchNeg, List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> simp))
    (fun _ _ _ _ => Or.inr rfl)
    (fun c hc l hl => Or.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [rsMatchPos, rsMatchNeg, List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;>
         (intro e; have := congrArg Fin.val e; dsimp [rsZ, rsX, rsY, rsP] at this; omega))))
    (fun c hc l hl => Or.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [rsMatchPos, rsMatchNeg, List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;>
         (intro e; have := congrArg Fin.val e; dsimp [rsZ, rsX, rsY, rsQ] at this; omega))))

private theorem rsEvalLocal_p_eq {m : Nat} (s i : Fin m) (S : CNF (5 * m))
    (x : Assignment (5 * m)) :
    ((rsPClauses m s i).filter fun c => decide (c ∈ S)).all
      (rsEvalLocal s i (x (rsZ m s))
        (if h0 : 0 < i.val then x (rsP m ⟨i.val - 1, by omega⟩) else false)
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) (x (rsP m i)) false) =
    ((rsPClauses m s i).filter fun c => decide (c ∈ S)).all fun c => c.eval x :=
  rsEvalLocal_filter_eq s i S x _ _ (x (rsP m i)) false
    (fun c hc l hl => by
      dsimp only [rsPClauses] at hc; split_ifs at hc with h0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inl rfl
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h <;> simp [h]
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inl rfl
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h | h
          · simp [h]
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h0, Or.inl h⟩))))
          · simp [h])
    (fun _ _ _ _ => Or.inr rfl) (fun _ _ _ _ => Or.inr rfl)
    (fun c hc l hl => Or.inl (by
      dsimp only [rsPClauses] at hc; split_ifs at hc with h0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · intro e; have := congrArg Fin.val e; dsimp [rsZ, rsQ] at this; omega
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h <;>
            (rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsP, rsX, rsQ] at this; omega)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · intro e; have := congrArg Fin.val e; dsimp [rsZ, rsQ] at this; omega
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h | h <;>
            (rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsP, rsX, rsQ] at this; omega)))

private theorem rsEvalLocal_q_eq {m : Nat} (s i : Fin m) (S : CNF (5 * m))
    (x : Assignment (5 * m)) :
    ((rsQClauses m s i).filter fun c => decide (c ∈ S)).all
      (rsEvalLocal s i (x (rsZ m s)) (x (rsP m i))
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) (x (rsP m i)) (x (rsQ m i))) =
    ((rsQClauses m s i).filter fun c => decide (c ∈ S)).all fun c => c.eval x :=
  rsEvalLocal_filter_eq s i S x _ (x (rsP m i)) (x (rsP m i)) (x (rsQ m i))
    (fun c hc l hl => by
      dsimp only [rsQClauses] at hc; split_ifs at hc with h0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inl rfl
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h <;> simp [h]
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inl rfl
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h | h
          · simp [h]
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h0, Or.inr h⟩))))
          · simp [h])
    (fun c hc l hl => Or.inl (fun _ => by
      dsimp only [rsQClauses] at hc; split_ifs at hc with h0
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · intro e; have := congrArg Fin.val e; dsimp [rsZ, rsP] at this; omega
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h <;>
            (rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsQ, rsY, rsP] at this; omega)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_cons.mp hl with rfl | hl'
        · intro e; have := congrArg Fin.val e; dsimp [rsZ, rsP] at this; omega
        · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h | h | h <;>
            (rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsQ, rsY, rsP] at this; omega)))
    (fun _ _ _ _ => Or.inr rfl) (fun _ _ _ _ => Or.inr rfl)

private theorem rsEvalLocal_fin_eq {m : Nat} (hm : 0 < m) (s i : Fin m) (S : CNF (5 * m))
    (x : Assignment (5 * m)) (hkm : i.val = m - 1) :
    ((rsFinalClauses m hm s).filter fun c => decide (c ∈ S)).all
      (rsEvalLocal s i (x (rsZ m s)) (x (rsP m i))
        (if h0 : 0 < i.val then x (rsQ m ⟨i.val - 1, by omega⟩) else false)
        (x (rsX m i)) (x (rsY m (rsShift m i s))) (x (rsP m i)) (x (rsQ m i))) =
    ((rsFinalClauses m hm s).filter fun c => decide (c ∈ S)).all fun c => c.eval x := by
  have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext hkm
  exact rsEvalLocal_filter_eq s i S x _ (x (rsP m i)) (x (rsP m i)) (x (rsQ m i))
    (fun c hc l hl => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact Or.inl rfl
      · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h <;> simp [h, hi_last])
    (fun c hc l hl => Or.inl (fun hpos => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hl with rfl | hl'
      · intro e; have := congrArg Fin.val e; dsimp [rsZ, rsP] at this; omega
      · have := parityClausesAux_mem_vars _ _ c₀ hc₀ l hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h
        · rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsP] at this; omega
        · rw [h]; intro e; have := congrArg Fin.val e; dsimp [rsQ, rsP] at this; omega))
    (fun _ _ _ _ => Or.inr rfl) (fun _ _ _ _ => Or.inr rfl)

private theorem rsSubsetOBDD_eval {m : Nat} (hm : 0 < m) (s : Fin m) (S : CNF (5 * m))
    (hsub : ∀ c ∈ S, c ∈ rsShiftCNF m hm s) (x : Assignment (5 * m)) :
    evalOBDD (rsSubsetOBDD m hm s S) x = S.eval x := by
  dsimp only [rsSubsetOBDD]
  rw [evalOBDD_dfaToOBDD]
  let stp : Fin 64 → Fin (5 * m) → Fin 64 := fun st lvl =>
    rsSubsetStep m hm s S lvl st (x (rsOrder m hm s lvl))
  have hfold_take : ∀ k (hk : k ≤ m),
      ((List.finRange (5 * m)).take (1 + 4 * k)).foldl stp
        (rsEncSt true false false false false false) =
      rsEncSt
        ((((List.finRange m).take k).all fun i =>
          ((rsBlockClauses m s i).filter fun c => decide (c ∈ S)).all fun c => c.eval x) &&
         (if k = m then
            ((rsFinalClauses m hm s).filter fun c => decide (c ∈ S)).all fun c => c.eval x
          else true))
        (x (rsZ m s))
        (if h0 : 0 < k then x (rsP m ⟨k - 1, by omega⟩) else false)
        (if h0 : 0 < k then x (rsQ m ⟨k - 1, by omega⟩) else false)
        (if h0 : 0 < k then x (rsX m ⟨k - 1, by omega⟩) else false)
        (if h0 : 0 < k then x (rsY m (rsShift m ⟨k - 1, by omega⟩ s)) else false) := by
    intro k; induction k with
    | zero =>
        intro _
        have htk : (List.finRange (5 * m)).take 1 = [⟨0, by omega⟩] := by
          rw [List.take_add_one, List.take_zero, List.nil_append,
            List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]; rfl
        rw [htk, List.foldl_cons, List.foldl_nil]
        dsimp only [stp, rsSubsetStep, rsOrder, rsOrderFwd]
        simp [rsDec_rsEnc, Nat.ne_of_lt hm, rsOrderFwd]
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hkne : k ≠ m := by omega
        simp only [hkne, ↓reduceIte, Bool.and_true] at hih
        let i : Fin m := ⟨k, by omega⟩
        have htk4 : (List.finRange (5 * m)).take (1 + 4 * (k + 1)) =
            (List.finRange (5 * m)).take (1 + 4 * k) ++
            [⟨1 + 4 * k, by omega⟩, ⟨1 + 4 * k + 1, by omega⟩,
             ⟨1 + 4 * k + 2, by omega⟩, ⟨1 + 4 * k + 3, by omega⟩] := by
          have h1 : ∀ a (ha : a < 5 * m), (List.finRange (5 * m)).take (a + 1) =
              (List.finRange (5 * m)).take a ++ [⟨a, ha⟩] := fun a ha => by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ha]), List.getElem_finRange]
            rfl
          rw [show 1 + 4 * (k + 1) = (1 + 4 * k + 3) + 1 by omega,
            h1 (1 + 4 * k + 3) (by omega), h1 (1 + 4 * k + 2) (by omega),
            h1 (1 + 4 * k + 1) (by omega), h1 (1 + 4 * k) (by omega)]
          simp [List.append_assoc]
        rw [htk4, List.foldl_append, hih]
        have hx0 : rsOrder m hm s ⟨1 + 4 * k, by omega⟩ = rsX m i := by
          dsimp only [rsOrder, Equiv.coe_fn_mk, rsOrderFwd, i]
          simp only [show 1 + 4 * k ≠ 0 by omega, show 1 + 4 * k < 1 + 4 * m by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide : 0 < 4), Nat.mul_mod_right,
            ↓reduceIte]
        have hy1 : rsOrder m hm s ⟨1 + 4 * k + 1, by omega⟩ = rsY m (rsShift m i s) := by
          have hd : (1 + 4 * k + 1 - 1) / 4 = k := by omega
          have hm4 : (1 + 4 * k + 1 - 1) % 4 = 1 := by omega
          dsimp only [rsOrder, Equiv.coe_fn_mk, rsOrderFwd, i]
          simp only [show 1 + 4 * k + 1 ≠ 0 by omega, show 1 + 4 * k + 1 < 1 + 4 * m by omega,
            ↓reduceDIte, hd, hm4, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have hp2 : rsOrder m hm s ⟨1 + 4 * k + 2, by omega⟩ = rsP m i := by
          have hd : (1 + 4 * k + 2 - 1) / 4 = k := by omega
          have hm4 : (1 + 4 * k + 2 - 1) % 4 = 2 := by omega
          dsimp only [rsOrder, Equiv.coe_fn_mk, rsOrderFwd, i]
          simp only [show 1 + 4 * k + 2 ≠ 0 by omega, show 1 + 4 * k + 2 < 1 + 4 * m by omega,
            ↓reduceDIte, hd, hm4, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            ↓reduceIte]
        have hq3 : rsOrder m hm s ⟨1 + 4 * k + 3, by omega⟩ = rsQ m i := by
          have hd : (1 + 4 * k + 3 - 1) / 4 = k := by omega
          have hm4 : (1 + 4 * k + 3 - 1) % 4 = 3 := by omega
          dsimp only [rsOrder, Equiv.coe_fn_mk, rsOrderFwd, i]
          simp only [show 1 + 4 * k + 3 ≠ 0 by omega, show 1 + 4 * k + 3 < 1 + 4 * m by omega,
            ↓reduceDIte, hd, hm4, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        simp only [List.foldl_cons, List.foldl_nil, stp, hx0, hy1, hp2, hq3]
        have hM_eq := rsEvalLocal_match_eq s i S x
        have hP_eq := rsEvalLocal_p_eq s i S x
        have hQ_eq := rsEvalLocal_q_eq s i S x
        have hfin_eq := rsEvalLocal_fin_eq hm s i S x
        have hd0 : (1 + 4 * k - 1) / 4 = k := by omega
        have hm0' : (1 + 4 * k - 1) % 4 = 0 := by omega
        have hd1 : (1 + 4 * k + 1 - 1) / 4 = k := by omega
        have hm1' : (1 + 4 * k + 1 - 1) % 4 = 1 := by omega
        have hd2 : (1 + 4 * k + 2 - 1) / 4 = k := by omega
        have hm2' : (1 + 4 * k + 2 - 1) % 4 = 2 := by omega
        have hd3 : (1 + 4 * k + 3 - 1) / 4 = k := by omega
        have hm3' : (1 + 4 * k + 3 - 1) % 4 = 3 := by omega
        let ok0 := ((List.finRange m).take k).all fun j =>
          ((rsBlockClauses m s j).filter fun c => decide (c ∈ S)).all fun c => c.eval x
        let pP0 := if h0 : 0 < k then x (rsP m ⟨k - 1, by omega⟩) else false
        let qP0 := if h0 : 0 < k then x (rsQ m ⟨k - 1, by omega⟩) else false
        let xC0 := if h0 : 0 < k then x (rsX m ⟨k - 1, by omega⟩) else false
        let yC0 := if h0 : 0 < k then x (rsY m (rsShift m ⟨k - 1, by omega⟩ s)) else false
        let mEv := ([rsMatchPos m s i, rsMatchNeg m s i].filter fun c => decide (c ∈ S)).all
          fun c => c.eval x
        let pEv := ((rsPClauses m s i).filter fun c => decide (c ∈ S)).all fun c => c.eval x
        let qEv := ((rsQClauses m s i).filter fun c => decide (c ∈ S)).all fun c => c.eval x
        let fEv := if k = m - 1 then
          ((rsFinalClauses m hm s).filter fun c => decide (c ∈ S)).all fun c => c.eval x
          else true
        have hi_mk : (⟨k, by omega⟩ : Fin m) = i := rfl
        have hst0 : rsSubsetStep m hm s S ⟨1 + 4 * k, by omega⟩
            (rsEncSt ok0 (x (rsZ m s)) pP0 qP0 xC0 yC0) (x (rsX m i)) =
            rsEncSt ok0 (x (rsZ m s)) pP0 qP0 (x (rsX m i)) yC0 := by
          dsimp only [rsSubsetStep]
          simp only [show 1 + 4 * k ≠ 0 by omega, show 1 + 4 * k < 1 + 4 * m by omega,
            ↓reduceIte, ↓reduceDIte, hm0', rsDec_rsEnc]
        have hst1 : rsSubsetStep m hm s S ⟨1 + 4 * k + 1, by omega⟩
            (rsEncSt ok0 (x (rsZ m s)) pP0 qP0 (x (rsX m i)) yC0) (x (rsY m (rsShift m i s))) =
            rsEncSt (ok0 && mEv) (x (rsZ m s)) pP0 qP0 (x (rsX m i)) (x (rsY m (rsShift m i s))) := by
          dsimp only [rsSubsetStep]
          simp only [show 1 + 4 * k + 1 ≠ 0 by omega, show 1 + 4 * k + 1 < 1 + 4 * m by omega,
            ↓reduceIte, ↓reduceDIte, hd1, hm1', show (1 : Nat) ≠ 0 by decide, rsDec_rsEnc, hi_mk]
          dsimp only [pP0, qP0, mEv]; rw [hM_eq]
        have hst2 : rsSubsetStep m hm s S ⟨1 + 4 * k + 2, by omega⟩
            (rsEncSt (ok0 && mEv) (x (rsZ m s)) pP0 qP0 (x (rsX m i)) (x (rsY m (rsShift m i s))))
            (x (rsP m i)) =
            rsEncSt ((ok0 && mEv) && pEv) (x (rsZ m s)) (x (rsP m i)) qP0
              (x (rsX m i)) (x (rsY m (rsShift m i s))) := by
          dsimp only [rsSubsetStep]
          simp only [show 1 + 4 * k + 2 ≠ 0 by omega, show 1 + 4 * k + 2 < 1 + 4 * m by omega,
            ↓reduceIte, ↓reduceDIte, hd2, hm2', show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, rsDec_rsEnc, hi_mk]
          dsimp only [pP0, qP0, pEv]; rw [hP_eq]
        have hst3 : rsSubsetStep m hm s S ⟨1 + 4 * k + 3, by omega⟩
            (rsEncSt ((ok0 && mEv) && pEv) (x (rsZ m s)) (x (rsP m i)) qP0
              (x (rsX m i)) (x (rsY m (rsShift m i s)))) (x (rsQ m i)) =
            rsEncSt ((((ok0 && mEv) && pEv) && qEv) && fEv) (x (rsZ m s)) (x (rsP m i)) (x (rsQ m i))
              (x (rsX m i)) (x (rsY m (rsShift m i s))) := by
          dsimp only [rsSubsetStep]
          simp only [show 1 + 4 * k + 3 ≠ 0 by omega, show 1 + 4 * k + 3 < 1 + 4 * m by omega,
            ↓reduceIte, ↓reduceDIte, hd3, hm3', show (3 : Nat) ≠ 0 by decide,
            show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, rsDec_rsEnc, hi_mk]
          dsimp only [qP0, qEv, fEv]; rw [hQ_eq]
          by_cases hkm : k = m - 1
          · have hikm : i.val = m - 1 := hkm
            rw [ite_eq_left_of_eq_true _ _ (eq_true hikm),
              ite_eq_left_of_eq_true _ _ (eq_true hkm), hfin_eq hikm]
          · have hikm : i.val ≠ m - 1 := hkm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hikm),
              ite_eq_right_of_eq_false _ _ (eq_false hkm), Bool.and_true]
        change rsSubsetStep m hm s S ⟨1 + 4 * k + 3, _⟩
          (rsSubsetStep m hm s S ⟨1 + 4 * k + 2, _⟩
            (rsSubsetStep m hm s S ⟨1 + 4 * k + 1, _⟩
              (rsSubsetStep m hm s S ⟨1 + 4 * k, _⟩
                (rsEncSt ok0 (x (rsZ m s)) pP0 qP0 xC0 yC0) (x (rsX m i)))
              (x (rsY m (rsShift m i s))))
            (x (rsP m i))) (x (rsQ m i)) = _
        rw [hst0, hst1, hst2, hst3]
        simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte]
        have htk_i : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [i] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
          rfl
        have hblk_split : ((rsBlockClauses m s i).filter fun c => decide (c ∈ S)).all (fun c => c.eval x) =
            ((mEv && pEv) && qEv) := by
          simp only [rsBlockClauses, List.filter_append, List.all_append, mEv, pEv, qEv]
        have hok_eq : ((((ok0 && mEv) && pEv) && qEv) && fEv) =
            ((((List.finRange m).take (k + 1)).all fun j =>
              ((rsBlockClauses m s j).filter fun c => decide (c ∈ S)).all fun c => c.eval x) &&
             (if k + 1 = m then
                ((rsFinalClauses m hm s).filter fun c => decide (c ∈ S)).all fun c => c.eval x
              else true)) := by
          rw [htk_i, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hblk_split]
          dsimp only [ok0, fEv]
          generalize ((List.finRange m).take k).all (fun j =>
            ((rsBlockClauses m s j).filter fun c => decide (c ∈ S)).all fun c => c.eval x) = b0
          by_cases hkm : k = m - 1
          · have hkm1 : k + 1 = m := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hkm),
              ite_eq_left_of_eq_true _ _ (eq_true hkm1)]
            cases b0 <;> cases mEv <;> cases pEv <;> cases qEv <;> rfl
          · have hkm1 : k + 1 ≠ m := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hkm),
              ite_eq_right_of_eq_false _ _ (eq_false hkm1), Bool.and_true, Bool.and_true]
            cases b0 <;> cases mEv <;> cases pEv <;> cases qEv <;> rfl
        rw [hok_eq]
  have hsplit : List.finRange (5 * m) =
      (List.finRange (5 * m)).take (1 + 4 * m) ++ (List.finRange (5 * m)).drop (1 + 4 * m) :=
    (List.take_append_drop _ _).symm
  have hnoop : ∀ (ls : List (Fin (5 * m))) (st : Fin 64),
      (∀ v ∈ ls, 1 + 4 * m ≤ v.val) → ls.foldl stp st = st := by
    intro ls; induction ls with
    | nil => intro st _; rfl
    | cons v vs ih =>
        intro st hall
        have hv := hall v List.mem_cons_self
        have hstep_v : stp st v = st := by
          dsimp only [stp, rsSubsetStep]
          simp only [show v.val ≠ 0 by omega, show ¬ (v.val < 1 + 4 * m) by omega, ↓reduceIte, ↓reduceDIte]
        rw [List.foldl_cons, hstep_v]
        exact ih st fun w hw => hall w (List.mem_cons_of_mem _ hw)
  have hdrop_ge : ∀ v ∈ (List.finRange (5 * m)).drop (1 + 4 * m), 1 + 4 * m ≤ v.val := by
    intro v hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.getElem_drop, List.getElem_finRange]; exact Nat.le_add_right _ _
  rw [hsplit, List.foldl_append, hfold_take m (Nat.le_refl m), hnoop _ _ hdrop_ge,
    (rsDec_rsEnc _ _ _ _ _ _).1]
  simp only [List.take_of_length_le (by simp : (List.finRange m).length ≤ m), ↓reduceIte]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩ c hcS
    have hcm := hsub c hcS
    rcases List.mem_append.mp hcm with hb | hf
    · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
      exact List.all_eq_true.mp (h1 i (List.mem_finRange i)) c
        (List.mem_filter.mpr ⟨hci, decide_eq_true hcS⟩)
    · exact h2 c (List.mem_filter.mpr ⟨hf, decide_eq_true hcS⟩)
  · intro hall
    refine ⟨fun i _ => List.all_eq_true.mpr fun c hc => hall c (of_decide_eq_true (List.mem_filter.mp hc).2),
      fun c hc => hall c (of_decide_eq_true (List.mem_filter.mp hc).2)⟩

private theorem obddReorderConjStepsValid_append {n : Nat} {cnf : CNF n} :
    ∀ (s₁ s₂ : List (OBDDReorderConjStep n)) (prev : List (OrderedOBDD n)),
      obddReorderConjStepsValid cnf prev s₁ = true →
      obddReorderConjStepsValid cnf (prev ++ s₁.map OBDDReorderConjStep.line) s₂ = true →
      obddReorderConjStepsValid cnf prev (s₁ ++ s₂) = true
  | [], _, _, _, h2 => by simpa using h2
  | s :: s₁, s₂, prev, hv1, hv2 => by
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv1
      simp only [List.cons_append, obddReorderConjStepsValid, Bool.and_eq_true]
      exact ⟨hv1.1, obddReorderConjStepsValid_append s₁ s₂ (prev ++ [s.line]) hv1.2
        (by simpa [List.append_assoc] using hv2)⟩

private theorem foldl_obddSize_append {n : Nat} (s₁ s₂ : List (OBDDReorderConjStep n)) :
    (s₁ ++ s₂).foldl (fun acc s => acc + s.obdd.size) 0 =
      s₁.foldl (fun acc s => acc + s.obdd.size) 0 + s₂.foldl (fun acc s => acc + s.obdd.size) 0 := by
  have hshift : ∀ (ls : List (OBDDReorderConjStep n)) (a : Nat),
      ls.foldl (fun acc s => acc + s.obdd.size) a = a + ls.foldl (fun acc s => acc + s.obdd.size) 0 := by
    intro ls; induction ls with
    | nil => intro a; simp
    | cons s ls ih =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (a + s.obdd.size), ih s.obdd.size, Nat.add_assoc]
  rw [List.foldl_append, hshift]

private def rsPeelStep (m : Nat) (k : Nat) (lvl : Fin (5 * m)) (st : Fin 3) (b : Bool) : Fin 3 :=
  if lvl.val < 4 * m then st
  else
    let s := lvl.val - 4 * m
    if st.val = 2 then ⟨2, by decide⟩
    else if s < k then
      if b then ⟨2, by decide⟩ else st
    else
      if b then ⟨1, by decide⟩ else st

private def rsPeelOBDD (m : Nat) (k : Nat) : OBDD (5 * m) :=
  dfaToOBDD (Equiv.refl (Fin (5 * m))) 3 (by decide) ⟨0, by decide⟩
    (fun st => decide (st.val = 1)) (rsPeelStep m k)

private theorem rsPeelOBDD_eval {m : Nat} (k : Nat) (hk : k ≤ m) (x : Assignment (5 * m)) :
    evalOBDD (rsPeelOBDD m k) x =
      (((List.finRange m).take k).all (fun s => !x (rsZ m s)) &&
       ((List.finRange m).drop k).any (fun s => x (rsZ m s))) := by
  dsimp only [rsPeelOBDD]
  rw [evalOBDD_dfaToOBDD]
  simp only [Equiv.refl_apply]
  let stp : Fin 3 → Fin (5 * m) → Fin 3 := fun st lvl => rsPeelStep m k lvl st (x lvl)
  have hsplit : List.finRange (5 * m) =
      (List.finRange (5 * m)).take (4 * m) ++ (List.finRange (5 * m)).drop (4 * m) :=
    (List.take_append_drop _ _).symm
  have hpre : ∀ (ls : List (Fin (5 * m))) (st : Fin 3),
      (∀ v ∈ ls, v.val < 4 * m) → ls.foldl stp st = st := by
    intro ls; induction ls with
    | nil => intro st _; rfl
    | cons v vs ih =>
        intro st hall
        have hv := hall v List.mem_cons_self
        rw [List.foldl_cons, show stp st v = st from by dsimp [stp, rsPeelStep]; simp only [hv, ↓reduceIte]]
        exact ih st fun w hw => hall w (List.mem_cons_of_mem _ hw)
  have htake_lt : ∀ v ∈ (List.finRange (5 * m)).take (4 * m), v.val < 4 * m := fun v hv => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_take, List.length_finRange] at hidx
    have hmin : min (4 * m) (5 * m) = 4 * m := by omega
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
  have hdrop_eq : (List.finRange (5 * m)).drop (4 * m) = (List.finRange m).map (rsZ m) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2; apply Fin.ext; simp [rsZ]
  change decide (((List.finRange (5 * m)).foldl stp ⟨0, by decide⟩).val = 1) = _
  rw [hsplit, List.foldl_append, hpre _ _ htake_lt, hdrop_eq]
  have hfold_z : ∀ t (ht : t ≤ m),
      (((List.finRange m).take t).map (rsZ m)).foldl stp ⟨0, by decide⟩ =
      if !(((List.finRange m).take (min t k)).all fun s => !x (rsZ m s)) then ⟨2, by decide⟩
      else if (((List.finRange m).take t).drop k).any (fun s => x (rsZ m s)) then ⟨1, by decide⟩
      else ⟨0, by decide⟩ := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        have hih := ih (by omega)
        let s : Fin m := ⟨t, by omega⟩
        have htk : (List.finRange m).take (t + 1) = (List.finRange m).take t ++ [s] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]; rfl
        rw [htk, List.map_append, List.map_singleton, List.foldl_append, hih, List.foldl_cons,
          List.foldl_nil]
        dsimp only [stp, rsPeelStep]
        have hznlt : ¬ ((rsZ m s).val < 4 * m) := by dsimp [rsZ]; omega
        have hzsub : (rsZ m s).val - 4 * m = t := by dsimp [rsZ, s]; omega
        simp only [hznlt, hzsub, ↓reduceIte]
        by_cases htk_lt : t < k
        · have hmin1 : min (t + 1) k = t + 1 := by omega
          have hmin0 : min t k = t := by omega
          have hdrop0 : ((List.finRange m).take t).drop k = [] :=
            List.drop_eq_nil_of_le (by simp; omega)
          have hdrop1 : ((List.finRange m).take t ++ [s]).drop k = [] :=
            List.drop_eq_nil_of_le (by simp; omega)
          have htk_all : ((List.finRange m).take (t + 1)).all (fun u => !x (rsZ m u)) =
              (((List.finRange m).take t).all (fun u => !x (rsZ m u)) && !x (rsZ m s)) := by
            rw [htk, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
          simp only [hmin1, hmin0, htk_all, hdrop0, hdrop1, htk_lt, ↓reduceIte,
            List.any_nil, Bool.false_eq_true]
          cases ((List.finRange m).take t).all fun u => !x (rsZ m u) <;>
            cases x (rsZ m s) <;> rfl
        · have hmin1 : min (t + 1) k = k := by omega
          have hmin0 : min t k = k := by omega
          have hdrop1 : ((List.finRange m).take t ++ [s]).drop k =
              ((List.finRange m).take t).drop k ++ [s] := by
            rw [List.drop_append_of_le_length (by simp; omega)]
          have hdrop_any : (((List.finRange m).take t ++ [s]).drop k).any (fun u => x (rsZ m u)) =
              ((((List.finRange m).take t).drop k).any (fun u => x (rsZ m u)) || x (rsZ m s)) := by
            rw [hdrop1, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          simp only [hmin1, hmin0, hdrop_any, htk_lt, ↓reduceIte]
          cases ((List.finRange m).take k).all fun u => !x (rsZ m u) <;>
            cases (((List.finRange m).take t).drop k).any fun u => x (rsZ m u) <;>
            cases x (rsZ m s) <;> rfl
  have hm_take : (List.finRange m).take m = List.finRange m :=
    List.take_of_length_le (by simp)
  have hres := hfold_z m (Nat.le_refl m)
  rw [hm_take, Nat.min_eq_right hk] at hres
  rw [hres]
  cases (((List.finRange m).take k).all fun s => !x (rsZ m s)) <;>
    cases (((List.finRange m).drop k).any fun s => x (rsZ m s)) <;> rfl

private theorem rs_parity2_len {n : Nat} (u v : Fin n) (t : Bool) :
    (parityClausesAux [u, v] t).length = 2 := by
  cases t <;> rfl

private theorem rs_parity3_len {n : Nat} (u v w : Fin n) (t : Bool) :
    (parityClausesAux [u, v, w] t).length = 4 := by
  cases t <;> rfl

/-- **Polynomial `OBDD(∧, reorder)` Upper Bound on `exactReorderSepCNF m`:**
For every `m ≥ 1`, dynamic `OBDD(∧, reorder)` refutes `exactReorderSepCNF m` in polynomial total
OBDD node count `≤ 2500 * (m + 1) ^ 4`. -/
theorem obddReorderConj_exactReorderSep_poly_refutation {m : Nat} (hm : 1 ≤ m) :
    ∃ P : OBDDReorderConjProof (exactReorderSepCNF m), P.totalSize ≤ 2500 * (m + 1) ^ 4 := by
  have hm0 : 0 < m := by omega
  let F := exactReorderSepCNF m
  let ord0 := Equiv.refl (Fin (5 * m))
  have hshift_sub : ∀ s : Fin m, ∀ c ∈ rsShiftCNF m hm0 s, c ∈ F := fun s c hc => by
    dsimp only [F, exactReorderSepCNF]; simp only [hm0, ↓reduceDIte]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, hc⟩)
  have hshift_len : ∀ s : Fin m, (rsShiftCNF m hm0 s).length ≤ 10 * m + 2 := fun s => by
    dsimp only [rsShiftCNF]; rw [List.length_append, List.length_flatMap]
    have hfin : (rsFinalClauses m hm0 s).length ≤ 2 := by
      dsimp [rsFinalClauses]; rw [List.length_map, rs_parity2_len]
    have hblk : ((List.finRange m).map fun i => (rsBlockClauses m s i).length).sum ≤ 10 * m := by
      calc ((List.finRange m).map fun i => (rsBlockClauses m s i).length).sum
          ≤ ((List.finRange m).map fun _ => 10).sum := mix_sum_map_le_map _ _ _ fun i _ => by
            have hp : (rsPClauses m s i).length ≤ 4 := by
              dsimp only [rsPClauses]; split_ifs
              · rw [List.length_map, rs_parity2_len]; omega
              · rw [List.length_map, rs_parity3_len]
            have hq : (rsQClauses m s i).length ≤ 4 := by
              dsimp only [rsQClauses]; split_ifs
              · rw [List.length_map, rs_parity2_len]; omega
              · rw [List.length_map, rs_parity3_len]
            dsimp only [rsBlockClauses]
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
        _ = 10 * m := by simp [Nat.mul_comm]
    omega
  -- Helper: from any prefix `prev`, derive `⟨ord0, clauseOBDD ord0 [⟨rsZ m s, false⟩]⟩`
  have hderive_negZ : ∀ (s : Fin m) (prev : List (OrderedOBDD (5 * m))),
      ∃ ext : List (OBDDReorderConjStep (5 * m)),
        ext ≠ [] ∧
        obddReorderConjStepsValid F prev ext = true ∧
        (prev ++ ext.map OBDDReorderConjStep.line).getLast? =
          some ⟨ord0, clauseOBDD ord0 [⟨rsZ m s, false⟩]⟩ ∧
        ext.foldl (fun acc t => acc + t.obdd.size) 0 ≤ 2000 * (m + 1) ^ 3 := fun s prev => by
    let π := rsOrder m hm0 s
    let cs := rsShiftCNF m hm0 s
    have hcs_ne : cs ≠ [] := by
      intro he; have hmem : rsMatchPos m s ⟨0, hm0⟩ ∈ cs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨0, hm0⟩, List.mem_finRange _,
          List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩)
      rw [he] at hmem; cases hmem
    -- Fold `cs` into `rsSubsetOBDD m hm0 s cs` at order `π`:
    have hfold_cs : ∀ (rem accS : CNF (5 * m)) (cur : List (OrderedOBDD (5 * m))),
        (∀ c ∈ rem, c ∈ cs) → (∀ c ∈ accS, c ∈ cs) →
        cur.getLast? = some ⟨π, rsSubsetOBDD m hm0 s accS⟩ →
        ∃ ext : List (OBDDReorderConjStep (5 * m)),
          obddReorderConjStepsValid F cur ext = true ∧
          (cur ++ ext.map OBDDReorderConjStep.line).getLast? =
            some ⟨π, rsSubsetOBDD m hm0 s (accS ++ rem)⟩ ∧
          ext.foldl (fun acc t => acc + t.obdd.size) 0 ≤ rem.length * (66 * (5 * m + 1)) := by
      intro rem; induction rem with
      | nil =>
          intro accS cur _ _ hlast
          exact ⟨[], rfl, by simpa using hlast, by simp⟩
      | cons c rest ih =>
          intro accS cur hrem hacc hlast
          have hcur_pos : 0 < cur.length := by
            cases cur with | nil => cases hlast | cons _ _ => exact Nat.succ_pos _
          have hget_last : cur[cur.length - 1]? = some ⟨π, rsSubsetOBDD m hm0 s accS⟩ := by
            rwa [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hcur_pos),
              List.getLast_eq_getElem, ← List.getElem?_eq_getElem (Nat.sub_lt hcur_pos Nat.one_pos)] at hlast
          let sAx : OBDDReorderConjStep (5 * m) := .axiomClause π c (clauseOBDD π c)
          let Dnext := rsSubsetOBDD m hm0 s (accS ++ [c])
          let sConj : OBDDReorderConjStep (5 * m) := .conjEquiv π (cur.length - 1) cur.length Dnext
          have hc_cs : c ∈ cs := hrem c List.mem_cons_self
          have hvAx : sAx.isValid F cur = true := by
            simp only [sAx, OBDDReorderConjStep.isValid, decide_eq_true (hshift_sub s c hc_cs),
              wellOrdered_clauseOBDD, Bool.true_and]
            exact (obddEquivSameOrder_iff (wellOrdered_clauseOBDD π c) (wellOrdered_clauseOBDD π c)).2
              fun _ => rfl
          have hord_prev : WellOrderedOBDD π (rsSubsetOBDD m hm0 s accS) = true :=
            wellOrdered_dfaToOBDD _ _ _ _ _ _
          have hord_next : WellOrderedOBDD π Dnext = true := wellOrdered_dfaToOBDD _ _ _ _ _ _
          have hvConj : sConj.isValid F (cur ++ [sAx.line]) = true := by
            dsimp only [sConj, OBDDReorderConjStep.isValid]
            rw [List.getElem?_append_left (Nat.sub_lt hcur_pos Nat.one_pos), hget_last,
              List.getElem?_append_right (Nat.le_refl cur.length), Nat.sub_self, List.getElem?_cons_zero]
            simp only [sAx, OBDDReorderConjStep.line, (permEqBool_iff π π).mpr rfl, hord_next,
              Bool.true_and]
            obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hord_prev (wellOrdered_clauseOBDD π c)
            exact (obddEquivSameOrder_iff hand_ord hord_next).2 fun x => by
              rw [hand_ev x, rsSubsetOBDD_eval hm0 s accS hacc x, evalOBDD_clauseOBDD,
                rsSubsetOBDD_eval hm0 s (accS ++ [c])
                  (fun d hd => (List.mem_append.mp hd).elim (hacc d)
                    (fun hm' => (List.mem_singleton.mp hm') ▸ hc_cs)) x]
              simp [CNF.eval, List.all_append]
          have hcur2_last : ((cur ++ [sAx.line, sConj.line])).getLast? = some ⟨π, Dnext⟩ := by
            rw [show cur ++ [sAx.line, sConj.line] = (cur ++ [sAx.line]) ++ [sConj.line] by simp,
              List.getLast?_append_of_ne_nil _ (by simp)]; rfl
          obtain ⟨ext2, hv2, hlast2, hsz2⟩ := ih (accS ++ [c]) (cur ++ [sAx.line, sConj.line])
            (fun d hd => hrem d (List.mem_cons_of_mem _ hd))
            (fun d hd => (List.mem_append.mp hd).elim (hacc d) (fun hm' => (List.mem_singleton.mp hm') ▸ hc_cs))
            hcur2_last
          refine ⟨[sAx, sConj] ++ ext2, ?_, ?_, ?_⟩
          · exact obddReorderConjStepsValid_append [sAx, sConj] ext2 cur
              (by simp only [obddReorderConjStepsValid, hvAx, hvConj, Bool.true_and])
              (by simpa [List.map_cons] using hv2)
          · simpa [List.append_assoc] using hlast2
          · rw [foldl_obddSize_append]
            have h12 : [sAx, sConj].foldl (fun acc t => acc + t.obdd.size) 0 = 66 * (5 * m + 1) := by
              simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, sAx, sConj,
                OBDDReorderConjStep.obdd, OBDDReorderConjStep.line, clauseOBDD_size, Dnext,
                rsSubsetOBDD, dfaToOBDD_size]
              omega
            have hsm : (rest.length + 1) * (66 * (5 * m + 1)) =
                rest.length * (66 * (5 * m + 1)) + 66 * (5 * m + 1) := Nat.succ_mul _ _
            rw [h12, List.length_cons, hsm]; omega
    rcases hcs_cons : cs with _ | ⟨c0, rest⟩
    · exact absurd hcs_cons hcs_ne
    · have hc0 : c0 ∈ cs := hcs_cons ▸ List.mem_cons_self
      let s0 : OBDDReorderConjStep (5 * m) := .axiomClause π c0 (rsSubsetOBDD m hm0 s [c0])
      have hv0 : s0.isValid F prev = true := by
        have hwo0 : WellOrderedOBDD π (rsSubsetOBDD m hm0 s [c0]) = true :=
          wellOrdered_dfaToOBDD _ _ _ _ _ _
        simp only [s0, OBDDReorderConjStep.isValid, decide_eq_true (hshift_sub s c0 hc0),
          hwo0, Bool.true_and]
        exact (obddEquivSameOrder_iff (wellOrdered_clauseOBDD π c0) hwo0).2 fun x => by
          rw [evalOBDD_clauseOBDD, rsSubsetOBDD_eval hm0 s [c0]
            (fun d hd => (List.mem_singleton.mp hd) ▸ hc0) x]
          simp [CNF.eval]
      obtain ⟨ext1, hv1, hlast1, hsz1⟩ := hfold_cs rest [c0] (prev ++ [s0.line])
        (fun d hd => hcs_cons ▸ List.mem_cons_of_mem _ hd)
        (fun d hd => (List.mem_singleton.mp hd) ▸ hc0)
        (by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
      have hmid_last : (prev ++ (s0 :: ext1).map OBDDReorderConjStep.line).getLast? =
          some ⟨π, rsSubsetOBDD m hm0 s cs⟩ := by
        simpa [hcs_cons, List.append_assoc] using hlast1
      let prev1 := prev ++ (s0 :: ext1).map OBDDReorderConjStep.line
      have hprev1_pos : 0 < prev1.length := by simp [prev1]
      have hget1 : prev1[prev1.length - 1]? = some ⟨π, rsSubsetOBDD m hm0 s cs⟩ := by
        rwa [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hprev1_pos),
          List.getLast_eq_getElem, ← List.getElem?_eq_getElem (Nat.sub_lt hprev1_pos Nat.one_pos)] at hmid_last
      obtain ⟨ext2, hext2_ne, hv2, hlast2, _, hsz2⟩ := reorderConjFamily_along_adjSwapChain F
        (fun ord => clauseOBDD ord [⟨rsZ m s, false⟩]) (2 * (5 * m + 1))
        (fun ord => wellOrdered_clauseOBDD ord _)
        (fun ord => by rw [clauseOBDD_size]; omega)
        (fun ord₁ ord₂ x => by rw [evalOBDD_clauseOBDD, evalOBDD_clauseOBDD])
        π ord0 prev1 (prev1.length - 1) (rsSubsetOBDD m hm0 s cs) hget1
        (wellOrdered_dfaToOBDD _ _ _ _ _ _)
        (fun x => by
          rw [rsSubsetOBDD_eval hm0 s cs (fun _ h => h) x, evalOBDD_clauseOBDD,
            rsShiftCNF_eval hm0 s x]
          simp [Clause.eval, Lit.eval])
      refine ⟨(s0 :: ext1) ++ ext2, List.append_ne_nil_of_right_ne_nil _ hext2_ne, ?_, ?_, ?_⟩
      · exact obddReorderConjStepsValid_append (s0 :: ext1) ext2 prev
          (by simp only [obddReorderConjStepsValid, hv0, hv1, Bool.true_and]) hv2
      · simpa [prev1, List.append_assoc] using hlast2
      · rw [foldl_obddSize_append]
        have hs0_sz : (s0 :: ext1).foldl (fun acc t => acc + t.obdd.size) 0 =
            64 * (5 * m + 1) + ext1.foldl (fun acc t => acc + t.obdd.size) 0 := by
          have h1 := foldl_obddSize_append [s0] ext1
          simpa [s0, OBDDReorderConjStep.obdd, OBDDReorderConjStep.line, rsSubsetOBDD,
            dfaToOBDD_size, Nat.mul_comm] using h1
        rw [hs0_sz]
        have hrest_le : rest.length ≤ 10 * m + 2 := by
          have : cs.length ≤ 10 * m + 2 := hshift_len s
          rw [hcs_cons, List.length_cons] at this; omega
        have hsz1' : ext1.foldl (fun acc t => acc + t.obdd.size) 0 ≤ (10 * m + 2) * (66 * (5 * m + 1)) :=
          hsz1.trans (Nat.mul_le_mul_right _ hrest_le)
        have hsq : (5 * m) ^ 2 ≤ 25 * (m + 1) ^ 2 := by nlinarith
        have hm3 : (m + 1) ^ 3 = (m + 1) * (m + 1) ^ 2 := by ring
        nlinarith
  -- Step 1: start with `rsTotClause m` at `ord0`, then peel `s = 0, 1, ..., m - 1`:
  let sInit : OBDDReorderConjStep (5 * m) := .axiomClause ord0 (rsTotClause m) (rsPeelOBDD m 0)
  have hvInit : obddReorderConjStepsValid F [] [sInit] = true := by
    simp only [obddReorderConjStepsValid, sInit, OBDDReorderConjStep.isValid, Bool.and_true]
    have hmem : rsTotClause m ∈ F := by
      dsimp [F, exactReorderSepCNF]; simp only [hm0, ↓reduceDIte]; exact List.mem_cons_self
    have hwoInit : WellOrderedOBDD ord0 (rsPeelOBDD m 0) = true := wellOrdered_dfaToOBDD _ _ _ _ _ _
    simp only [decide_eq_true hmem, hwoInit, Bool.true_and]
    exact (obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord0 (rsTotClause m)) hwoInit).2 fun x => by
      rw [evalOBDD_clauseOBDD, rsPeelOBDD_eval 0 (Nat.zero_le m) x]
      simp [rsTotClause, Clause.eval, Lit.eval, List.any_map, Function.comp_def]
  have hpeel : ∀ k (hk : k ≤ m),
      ∃ ss : List (OBDDReorderConjStep (5 * m)),
        ss ≠ [] ∧
        obddReorderConjStepsValid F [] ss = true ∧
        (ss.map OBDDReorderConjStep.line).getLast? = some ⟨ord0, rsPeelOBDD m k⟩ ∧
        ss.foldl (fun acc t => acc + t.obdd.size) 0 ≤
          3 * (5 * m + 1) + k * (2000 * (m + 1) ^ 3 + 3 * (5 * m + 1)) := by
    intro k; induction k with
    | zero =>
        intro _
        refine ⟨[sInit], by simp, hvInit, rfl, ?_⟩
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
          sInit, OBDDReorderConjStep.obdd, OBDDReorderConjStep.line, rsPeelOBDD, dfaToOBDD_size]
        omega
    | succ k ih =>
        intro hk
        obtain ⟨ss0, hne0, hv0, hlast0, hsz0⟩ := ih (by omega)
        let prev0 := ss0.map OBDDReorderConjStep.line
        have hprev0_pos : 0 < prev0.length := by simp [prev0, List.length_pos_of_ne_nil hne0]
        have hget0 : prev0[prev0.length - 1]? = some ⟨ord0, rsPeelOBDD m k⟩ := by
          rwa [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hprev0_pos),
            List.getLast_eq_getElem, ← List.getElem?_eq_getElem (Nat.sub_lt hprev0_pos Nat.one_pos)] at hlast0
        let sk : Fin m := ⟨k, by omega⟩
        obtain ⟨extZ, hextZ_ne, hvZ, hlastZ, hszZ⟩ := hderive_negZ sk prev0
        let prev1 := prev0 ++ extZ.map OBDDReorderConjStep.line
        have hprev1_pos : 0 < prev1.length := by simp [prev1, hprev0_pos]
        have hget1 : prev1[prev1.length - 1]? = some ⟨ord0, clauseOBDD ord0 [⟨rsZ m sk, false⟩]⟩ := by
          rwa [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hprev1_pos),
            List.getLast_eq_getElem, ← List.getElem?_eq_getElem (Nat.sub_lt hprev1_pos Nat.one_pos)] at hlastZ
        let sNext : OBDDReorderConjStep (5 * m) :=
          .conjEquiv ord0 (prev0.length - 1) (prev1.length - 1) (rsPeelOBDD m (k + 1))
        have hvNext : sNext.isValid F prev1 = true := by
          dsimp only [sNext, OBDDReorderConjStep.isValid]
          rw [show prev1[prev0.length - 1]? = some ⟨ord0, rsPeelOBDD m k⟩ from by
            dsimp only [prev1]; rw [List.getElem?_append_left (Nat.sub_lt hprev0_pos Nat.one_pos), hget0],
            hget1]
          have hwoK : WellOrderedOBDD ord0 (rsPeelOBDD m k) = true :=
            wellOrdered_dfaToOBDD _ _ _ _ _ _
          have hwoNext : WellOrderedOBDD ord0 (rsPeelOBDD m (k + 1)) = true :=
            wellOrdered_dfaToOBDD _ _ _ _ _ _
          simp only [(permEqBool_iff ord0 ord0).mpr rfl, hwoNext, Bool.true_and]
          obtain ⟨hand_ord, _, hand_ev⟩ :=
            obddAnd_spec hwoK (wellOrdered_clauseOBDD ord0 [⟨rsZ m sk, false⟩])
          exact (obddEquivSameOrder_iff hand_ord hwoNext).2 fun x => by
            rw [hand_ev x, rsPeelOBDD_eval k (by omega) x, evalOBDD_clauseOBDD,
              rsPeelOBDD_eval (k + 1) hk x]
            have htk1 : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [sk] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
              rfl
            have hdr1 : (List.finRange m).drop k = sk :: (List.finRange m).drop (k + 1) := by
              have := List.drop_eq_getElem_cons (l := List.finRange m) (i := k) (by simp; omega)
              simpa [List.getElem_finRange, sk] using this
            rw [htk1, hdr1, List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.any_cons]
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
            cases ((List.finRange m).take k).all (fun s => !x (rsZ m s)) <;>
              cases x (rsZ m sk) <;>
              cases ((List.finRange m).drop (k + 1)).any (fun s => x (rsZ m s)) <;> rfl
        refine ⟨ss0 ++ extZ ++ [sNext], by simp, ?_, ?_, ?_⟩
        · have hv01 := obddReorderConjStepsValid_append ss0 extZ [] hv0 (by simpa [prev0] using hvZ)
          exact obddReorderConjStepsValid_append (ss0 ++ extZ) [sNext] [] hv01
            (by simpa [prev1, prev0, obddReorderConjStepsValid] using hvNext)
        · rw [List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        · rw [foldl_obddSize_append, foldl_obddSize_append]
          have hsN : [sNext].foldl (fun acc t => acc + t.obdd.size) 0 = 3 * (5 * m + 1) := by
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, sNext,
              OBDDReorderConjStep.obdd, OBDDReorderConjStep.line, rsPeelOBDD, dfaToOBDD_size]
            omega
          rw [hsN, Nat.succ_mul k]; omega
  obtain ⟨ssM, hneM, hvM, hlastM, hszM⟩ := hpeel m (Nat.le_refl m)
  let prevM := ssM.map OBDDReorderConjStep.line
  have hprevM_pos : 0 < prevM.length := by simp [prevM, List.length_pos_of_ne_nil hneM]
  have hgetM : prevM[prevM.length - 1]? = some ⟨ord0, rsPeelOBDD m m⟩ := by
    rwa [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hprevM_pos),
      List.getLast_eq_getElem, ← List.getElem?_eq_getElem (Nat.sub_lt hprevM_pos Nat.one_pos)] at hlastM
  let sFin : OBDDReorderConjStep (5 * m) :=
    .conjEquiv ord0 (prevM.length - 1) (prevM.length - 1) (OBDD.falseConst (5 * m))
  have hvFin : sFin.isValid F prevM = true := by
    dsimp only [sFin, OBDDReorderConjStep.isValid]
    rw [hgetM]
    simp only [(permEqBool_iff ord0 ord0).mpr rfl, wellOrdered_falseConst, Bool.true_and]
    have hwoM : WellOrderedOBDD ord0 (rsPeelOBDD m m) = true := wellOrdered_dfaToOBDD _ _ _ _ _ _
    obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hwoM hwoM
    exact (obddEquivSameOrder_iff hand_ord (wellOrdered_falseConst ord0)).2 fun x => by
      rw [hand_ev x, rsPeelOBDD_eval m (Nat.le_refl m) x,
        List.drop_eq_nil_of_le (by simp : (List.finRange m).length ≤ m)]
      simp [evalOBDD_falseConst]
  let P : OBDDReorderConjProof F :=
    { steps := ssM ++ [sFin]
      valid := obddReorderConjStepsValid_append ssM [sFin] [] hvM
        (by simpa [prevM, obddReorderConjStepsValid] using hvFin)
      nonempty := by simp
      last_false := by rw [List.getLast_append_singleton]; rfl }
  refine ⟨P, ?_⟩
  dsimp only [OBDDReorderConjProof.totalSize, P]
  rw [foldl_obddSize_append]
  have hsF : [sFin].foldl (fun acc t => acc + t.obdd.size) 0 = 1 := rfl
  rw [hsF]
  have h1 : 3 * (5 * m + 1) ≤ 15 * (m + 1) := by omega
  have h2 : 2000 * (m + 1) ^ 3 + 3 * (5 * m + 1) ≤ 2015 * (m + 1) ^ 3 := by
    have hsq : 1 ≤ (m + 1) ^ 2 := by nlinarith
    have : (m + 1) ≤ (m + 1) ^ 3 := by nlinarith
    omega
  have h3 : m * (2000 * (m + 1) ^ 3 + 3 * (5 * m + 1)) ≤ 2015 * (m + 1) ^ 4 := by
    calc m * (2000 * (m + 1) ^ 3 + 3 * (5 * m + 1))
        ≤ (m + 1) * (2015 * (m + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ m) h2
      _ = 2015 * (m + 1) ^ 4 := by ring
  have h4 : 15 * (m + 1) + 1 ≤ 485 * (m + 1) ^ 4 := by nlinarith
  omega

/-- **`OBDD(∧)` Does Not `p`-Simulate `OBDD(∧, reorder)` (`not_obddConjExact_p_simulates_obddReorderConj`):**
Every fixed-order `OBDD(∧)` proof of `exactReorderSepCNF m` requires `≥ 2 ^ (m / 4 - 2)` nodes,
whereas `OBDD(∧, reorder)` refutes it in `O(m ^ 4)` nodes. -/
theorem not_obddConjExact_p_simulates_obddReorderConj :
    ¬ PSimulates obddConjExactSystem obddReorderConjSystem := by
  rintro ⟨c, d, hsim⟩
  let C : Nat := 3000 * 625
  obtain ⟨k0, hk02, hdom⟩ := exp_dominates_poly (4 * d) (c * C ^ d)
  let m := 4 * (k0 + 2)
  have hm8 : 8 ≤ m := by dsimp [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨Pre, hPre⟩ := obddReorderConj_exactReorderSep_poly_refutation hm1
  obtain ⟨Pex, hPex⟩ := hsim Pre
  have hlb := obddConjExact_exactReorderSep_exp_lb hm8 (Equiv.refl _) Pex
  have hdiv : m / 4 - 2 = k0 := by dsimp [m]; omega
  rw [hdiv] at hlb
  have hcnf_sz : cnfSize (exactReorderSepCNF m) ≤ 100 * (m + 1) ^ 2 := by
    dsimp only [exactReorderSepCNF]; simp only [hm0, ↓reduceDIte, cnfSize]
    have htot : (rsTotClause m).length = m := by simp [rsTotClause]
    rw [htot]
    have hflat_le : cnfSize ((List.finRange m).flatMap (rsShiftCNF m hm0)) ≤
        (m * (10 * m + 2)) * 5 := by
      refine (rs_cnfSize_le_mul_max _ 4 fun c hc => ?_).trans (Nat.mul_le_mul_right 5 ?_)
      · obtain ⟨s, _, hcs⟩ := List.mem_flatMap.mp hc
        rcases List.mem_append.mp hcs with hb | hf
        · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hb
          rcases List.mem_append.mp hci with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1a
              rcases h1a with rfl | rfl <;> simp [rsMatchPos, rsMatchNeg]
            · dsimp only [rsPClauses] at h1b; split_ifs at h1b
              · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1b
                have := parityClausesAux_clause_len_bound _ _ c₀ hc₀; simp [rsGuard] at this ⊢; omega
              · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1b
                have := parityClausesAux_clause_len_bound _ _ c₀ hc₀; simp [rsGuard] at this ⊢; omega
          · dsimp only [rsQClauses] at h2; split_ifs at h2
            · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h2
              have := parityClausesAux_clause_len_bound _ _ c₀ hc₀; simp [rsGuard] at this ⊢; omega
            · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h2
              have := parityClausesAux_clause_len_bound _ _ c₀ hc₀; simp [rsGuard] at this ⊢; omega
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hf
          have := parityClausesAux_clause_len_bound _ _ c₀ hc₀; simp [rsGuard] at this ⊢; omega
      · rw [List.length_flatMap]
        calc ((List.finRange m).map fun s => (rsShiftCNF m hm0 s).length).sum
            ≤ ((List.finRange m).map fun _ => 10 * m + 2).sum := mix_sum_map_le_map _ _ _ fun s _ => by
              dsimp only [rsShiftCNF]; rw [List.length_append, List.length_flatMap]
              have hfin : (rsFinalClauses m hm0 s).length ≤ 2 := by
                dsimp [rsFinalClauses]; rw [List.length_map, rs_parity2_len]
              have hblk : ((List.finRange m).map fun i => (rsBlockClauses m s i).length).sum ≤ 10 * m := by
                calc ((List.finRange m).map fun i => (rsBlockClauses m s i).length).sum
                    ≤ ((List.finRange m).map fun _ => 10).sum := mix_sum_map_le_map _ _ _ fun i _ => by
                      have hp : (rsPClauses m s i).length ≤ 4 := by
                        dsimp only [rsPClauses]; split_ifs
                        · rw [List.length_map, rs_parity2_len]; omega
                        · rw [List.length_map, rs_parity3_len]
                      have hq : (rsQClauses m s i).length ≤ 4 := by
                        dsimp only [rsQClauses]; split_ifs
                        · rw [List.length_map, rs_parity2_len]; omega
                        · rw [List.length_map, rs_parity3_len]
                      dsimp only [rsBlockClauses]
                      simp only [List.length_append, List.length_cons, List.length_nil]
                      omega
                  _ = 10 * m := by simp [Nat.mul_comm]
              omega
          _ = m * (10 * m + 2) := by simp
    nlinarith
  have hm_le : m + 1 ≤ 5 * (k0 + 2) := by dsimp [m]; omega
  have hbase : Pre.totalSize + cnfSize (exactReorderSepCNF m) + 5 * m + 2 ≤
      C * (k0 + 2) ^ 4 := by
    have h1 : (m + 1) ^ 4 ≤ 625 * (k0 + 2) ^ 4 := by
      calc (m + 1) ^ 4 ≤ (5 * (k0 + 2)) ^ 4 := Nat.pow_le_pow_left hm_le 4
        _ = 625 * (k0 + 2) ^ 4 := by ring
    have hpow24 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : 100 * (m + 1) ^ 2 + 5 * m + 2 ≤ 500 * (m + 1) ^ 4 := by nlinarith
    have h3 : Pre.totalSize + cnfSize (exactReorderSepCNF m) + 5 * m + 2 ≤ 3000 * (m + 1) ^ 4 := by omega
    have : 3000 * (m + 1) ^ 4 ≤ C * (k0 + 2) ^ 4 := by dsimp [C]; nlinarith
    exact h3.trans this
  have hPex' : Pex.totalSize ≤ c * (Pre.totalSize + cnfSize (exactReorderSepCNF m) + 5 * m + 2) ^ d := hPex
  have hpow : c * (Pre.totalSize + cnfSize (exactReorderSepCNF m) + 5 * m + 2) ^ d ≤
      (c * C ^ d) * (k0 + 2) ^ (4 * d) := by
    calc _ ≤ c * (C * (k0 + 2) ^ 4) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
      _ = (c * C ^ d) * (k0 + 2) ^ (4 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  omega

/-- **Strict `p`-Simulation Separation `OBDD(∧) ⊊_p OBDD(∧, reorder)`
(`obddConjExact_strictly_weaker_than_obddReorderConj`):**
`OBDD(∧, reorder)` `p`-simulates exact fixed-order `OBDD(∧)` with zero node-count overhead, while
exact fixed-order `OBDD(∧)` cannot `p`-simulate `OBDD(∧, reorder)`. -/
theorem obddConjExact_strictly_weaker_than_obddReorderConj :
    PSimulates obddReorderConjSystem obddConjExactSystem ∧
    ¬ PSimulates obddConjExactSystem obddReorderConjSystem := by
  refine ⟨⟨1, 1, fun {n cnf} P => ⟨obddConjExact_embeds_in_obddReorderConj P, ?_⟩⟩,
    not_obddConjExact_p_simulates_obddReorderConj⟩
  show (obddConjExact_embeds_in_obddReorderConj P).totalSize ≤
    1 * (P.totalSize + cnfSize cnf + n + 2) ^ 1
  rw [(obddConjExact_embeds_in_obddReorderConj_size P).1, Nat.pow_one, Nat.one_mul]
  omega


/-! ## Section 3: Tree-Like Multi-Order `OBDD(∧, w, r_ℓ)` NOF Lower Bounds

Formalizes weakening-enabled tree-like `OBDD(∧, w, reorder)` refutations (Buss, Itsykson, Knop,
Riazanov, & Sokolov 2021, `doi:10.1145/3468855`), proves soundness, proves simultaneous `ℓ`-order
cut separation (`multi_order_simultaneous_separation`), compiles cut-separable tree-like OBDD
proofs into `k`-party NOF protocols via `tcc_size_protocol`, and deduces unconditional exponential
lower bounds on `GIP_{n, m + 1}`, arbitrary-order `ℓ`-reordering `IP₂`, and general pure CNFs. -/

/-- A tree-like `OBDD(∧, w, reorder)` derivation tree allowing axiom OBDD leaves, same-order
semantic conjunction-plus-weakening nodes, and arbitrary-order reordering-plus-weakening nodes. -/
inductive TreeOBDDWeakReorderTree (n : Nat) where
  | leaf (axIdx : Nat) (ord : Equiv.Perm (Fin n)) (D : OBDD n)
  | conj (ord : Equiv.Perm (Fin n)) (D : OBDD n) (l r : TreeOBDDWeakReorderTree n)
  | reorder (ord : Equiv.Perm (Fin n)) (D : OBDD n) (child : TreeOBDDWeakReorderTree n)

/-- The variable ordering attached to the root of a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.ord {n : Nat} : TreeOBDDWeakReorderTree n → Equiv.Perm (Fin n)
  | .leaf _ ord _ => ord
  | .conj ord _ _ _ => ord
  | .reorder ord _ _ => ord

/-- The OBDD attached to the root of a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.obdd {n : Nat} : TreeOBDDWeakReorderTree n → OBDD n
  | .leaf _ _ D => D
  | .conj _ D _ _ => D
  | .reorder _ D _ => D

/-- Number of axiom leaves in a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.leaves {n : Nat} : TreeOBDDWeakReorderTree n → Nat
  | .leaf _ _ _ => 1
  | .conj _ _ l r => l.leaves + r.leaves
  | .reorder _ _ ch => ch.leaves

/-- Total OBDD node count summed across every node of a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.totalSize {n : Nat} : TreeOBDDWeakReorderTree n → Nat
  | .leaf _ _ D => D.size
  | .conj _ D l r => D.size + l.totalSize + r.totalSize
  | .reorder _ D ch => D.size + ch.totalSize

/-- Maximum single-node OBDD size across a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.maxNodeSize {n : Nat} : TreeOBDDWeakReorderTree n → Nat
  | .leaf _ _ D => D.size
  | .conj _ D l r => max D.size (max l.maxNodeSize r.maxNodeSize)
  | .reorder _ D ch => max D.size ch.maxNodeSize

/-- List of all variable orderings appearing at nodes of a `TreeOBDDWeakReorderTree`. -/
def TreeOBDDWeakReorderTree.ordersUsed {n : Nat} :
    TreeOBDDWeakReorderTree n → List (Equiv.Perm (Fin n))
  | .leaf _ ord _ => [ord]
  | .conj ord _ l r => ord :: (l.ordersUsed ++ r.ordersUsed)
  | .reorder ord _ ch => ord :: ch.ordersUsed

/-- Maximum number of `.reorder` transitions on any root-to-leaf path. -/
def TreeOBDDWeakReorderTree.reorderDepth {n : Nat} : TreeOBDDWeakReorderTree n → Nat
  | .leaf _ _ _ => 0
  | .conj _ _ l r => max l.reorderDepth r.reorderDepth
  | .reorder _ _ ch => ch.reorderDepth + 1

/-- Semantic validity of a `TreeOBDDWeakReorderTree` with respect to a list of Boolean axioms `Φ`:
every leaf computes its designated axiom as a well-ordered OBDD, every `.conj` node is
semantically implied by its same-order children (`L ∧ R ⊨ D`), and every `.reorder` node is
semantically implied by its child (`child ⊨ D`). -/
def TreeOBDDWeakReorderTree.Valid {n : Nat} (Φ : List (Assignment n → Bool)) :
    TreeOBDDWeakReorderTree n → Prop
  | .leaf i ord D =>
      i < Φ.length ∧ WellOrderedOBDD ord D = true ∧ ∀ x, evalOBDD D x = axLine Φ i x
  | .conj ord D l r =>
      l.Valid Φ ∧ r.Valid Φ ∧ WellOrderedOBDD ord D = true ∧ l.ord = ord ∧ r.ord = ord ∧
      ∀ x, evalOBDD l.obdd x = true → evalOBDD r.obdd x = true → evalOBDD D x = true
  | .reorder ord D ch =>
      ch.Valid Φ ∧ WellOrderedOBDD ord D = true ∧
      ∀ x, evalOBDD ch.obdd x = true → evalOBDD D x = true

/-- A tree-like `OBDD(∧, w, reorder)` refutation of a list of semantic Boolean axioms `Φ`. -/
structure TreeOBDDWeakReorderProof {n : Nat} (Φ : List (Assignment n → Bool)) where
  tree : TreeOBDDWeakReorderTree n
  valid : tree.Valid Φ
  root_false : tree.obdd = OBDD.falseConst n

/-- **Soundness of Tree-Like `OBDD(∧, w, reorder)` (`treeOBDDWeakReorder_sound`):**
Every assignment falsifies at least one axiom of `Φ` whenever `Φ` has a `TreeOBDDWeakReorderProof`. -/
theorem treeOBDDWeakReorder_sound {n : Nat} {Φ : List (Assignment n → Bool)}
    (P : TreeOBDDWeakReorderProof Φ) (x : Assignment n) : ∃ i, AxFalse Φ x i := by
  have hwalk : ∀ T : TreeOBDDWeakReorderTree n, T.Valid Φ → evalOBDD T.obdd x = false →
      ∃ i, AxFalse Φ x i := by
    intro T; induction T with
    | leaf i ord D =>
        intro hv hf; exact ⟨i, hv.1, by rw [← hv.2.2 x]; exact hf⟩
    | conj ord D l r ihl ihr =>
        intro hv hf
        cases hl : evalOBDD l.obdd x with
        | false => exact ihl hv.1 hl
        | true =>
            cases hr : evalOBDD r.obdd x with
            | false => exact ihr hv.2.1 hr
            | true =>
                have := hv.2.2.2.2.2 x hl hr
                simp only [TreeOBDDWeakReorderTree.obdd] at hf
                rw [this] at hf; cases hf
    | reorder ord D ch ih =>
        intro hv hf
        cases hc : evalOBDD ch.obdd x with
        | false => exact ih hv.1 hc
        | true =>
            have := hv.2.2 x hc
            simp only [TreeOBDDWeakReorderTree.obdd] at hf
            rw [this] at hf; cases hf
  exact hwalk P.tree P.valid (by rw [P.root_false, evalOBDD_falseConst])

/-- **CNF Soundness Corollary:** Every CNF admitting a `TreeOBDDWeakReorderProof` (viewing clauses
as Boolean axioms `cnf.map Clause.eval`) is unsatisfiable. -/
theorem treeOBDDWeakReorder_cnf_sound {n : Nat} {cnf : CNF n}
    (P : TreeOBDDWeakReorderProof (cnf.map Clause.eval)) : cnf.Unsatisfiable := by
  intro x
  cases hx : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨i, hi_lt, hi_f⟩ := treeOBDDWeakReorder_sound P x
      rw [List.length_map] at hi_lt
      have hmem : cnf[i] ∈ cnf := List.getElem_mem hi_lt
      have hsat : (cnf[i]).eval x = true := (CNF.eval_eq_true_iff cnf x).mp hx _ hmem
      have hax : axLine (cnf.map Clause.eval) i x = (cnf[i]).eval x := by
        simp [axLine, List.getElem?_map, List.getElem?_eq_getElem hi_lt]
      rw [hax, hsat] at hi_f; cases hi_f

private theorem exists_median_cut {N : Nat} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    ∃ K ≤ N, (S.filter fun u => (π.symm u).val < K).card = S.card / 2 := by
  let f : Nat → Nat := fun K => (S.filter fun u => (π.symm u).val < K).card
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f N = S.card := by
    have : S.filter (fun u => (π.symm u).val < N) = S :=
      Finset.filter_true_of_mem fun u _ => (π.symm u).isLt
    dsimp only [f]; rw [this]
  have hf_step : ∀ K, K < N → f (K + 1) ≤ f K + 1 := fun K hK => by
    let v := π ⟨K, hK⟩
    have hsub : S.filter (fun u => (π.symm u).val < K + 1) ⊆
        insert v (S.filter fun u => (π.symm u).val < K) := fun u hu => by
      obtain ⟨huS, hlt⟩ := Finset.mem_filter.mp hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h1
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huS, h1⟩)
      · have hveq : u = v := by
          have h' : π.symm u = ⟨K, hK⟩ := Fin.ext h1
          simpa [v] using congrArg π h'
        rw [hveq]; exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hex : ∃ K, K ≤ N ∧ S.card / 2 ≤ f K := ⟨N, Nat.le_refl N, by rw [hfN]; omega⟩
  classical
  let K0 := Nat.find hex
  have hK0 := Nat.find_spec hex
  refine ⟨K0, hK0.1, ?_⟩
  rcases Nat.eq_zero_or_pos K0 with h0 | hpos
  · have hK0' : S.card / 2 ≤ f K0 := hK0.2
    change f K0 = S.card / 2
    rw [h0, hf0] at hK0' ⊢; omega
  · have hK0_le : K0 ≤ N := hK0.1
    have hK0_ge : S.card / 2 ≤ f K0 := hK0.2
    let K1 := K0 - 1
    have hK1_lt : K1 < K0 := by omega
    have hnot : ¬ (K1 ≤ N ∧ S.card / 2 ≤ f K1) := Nat.find_min hex hK1_lt
    have hlt : f K1 < S.card / 2 := by
      by_contra hc; exact hnot ⟨by omega, Nat.le_of_not_lt hc⟩
    have hst := hf_step K1 (by omega)
    rw [show K1 + 1 = K0 by omega] at hst
    change f K0 = S.card / 2; omega

/-- **Simultaneous Multi-Order Cut Separation (`multi_order_simultaneous_separation`, BIKRS '21,
`doi:10.1145/3468855`):**
For any list `ords` of `ℓ` variable orderings on `Fin N`, there exist disjoint subsets
`B_X, B_Y ⊆ Fin N` of equal cardinality `B_X.card = B_Y.card ≥ N / 2 ^ (ℓ + 1)` that are
simultaneously separated by a single cut `K ≤ N` in EVERY ordering `π ∈ ords` (either every
element of `B_X` precedes every element of `B_Y` under `π`, or vice versa). -/
theorem multi_order_simultaneous_separation {N : Nat} (ords : List (Equiv.Perm (Fin N))) :
    ∃ (B_X B_Y : Finset (Fin N)), Disjoint B_X B_Y ∧
      N / 2 ^ (ords.length + 1) ≤ B_X.card ∧ B_X.card = B_Y.card ∧
      ∀ π ∈ ords, ∃ K ≤ N,
        ((∀ u ∈ B_X, (π.symm u).val < K) ∧ (∀ v ∈ B_Y, K ≤ (π.symm v).val)) ∨
        ((∀ v ∈ B_Y, (π.symm v).val < K) ∧ (∀ u ∈ B_X, K ≤ (π.symm u).val)) := by
  induction ords with
  | nil =>
      let m := N / 2
      let B_X : Finset (Fin N) := Finset.univ.filter fun u => u.val < m
      let B_Y : Finset (Fin N) := Finset.univ.filter fun u => m ≤ u.val ∧ u.val < 2 * m
      have hdisj : Disjoint B_X B_Y :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hX_card : B_X.card = m := by
        have h1 : B_X = ((List.finRange m).map fun i => (⟨i.val, by omega⟩ : Fin N)).toFinset := by
          ext u; simp only [B_X, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
            List.mem_map, List.mem_finRange]
          exact ⟨fun h => ⟨⟨u.val, h⟩, Fin.ext rfl⟩,
            fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
        rw [h1, List.toFinset_card_of_nodup]
        · simp
        · exact (List.nodup_finRange m).map fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      have hY_card : B_Y.card = m := by
        have h1 : B_Y = ((List.finRange m).map fun i => (⟨m + i.val, by omega⟩ : Fin N)).toFinset := by
          ext u; simp only [B_Y, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
            List.mem_map, List.mem_finRange]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨i, hi⟩ => by rw [← hi]; dsimp; have := i.isLt; omega⟩
        rw [h1, List.toFinset_card_of_nodup]
        · simp
        · exact (List.nodup_finRange m).map fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)
      exact ⟨B_X, B_Y, hdisj, by simp [hX_card, m], hX_card.trans hY_card.symm,
        fun _ h => by cases h⟩
  | cons π₀ rest ih =>
      obtain ⟨A, B, hAB_disj, hA_ge, hAB_eq, hrest⟩ := ih
      obtain ⟨K₀, hK0_le, hAL_card⟩ := exists_median_cut π₀ A
      let A_L := A.filter fun u => (π₀.symm u).val < K₀
      let A_R := A.filter fun u => ¬ (π₀.symm u).val < K₀
      let B_L := B.filter fun u => (π₀.symm u).val < K₀
      let B_R := B.filter fun u => ¬ (π₀.symm u).val < K₀
      have hA_split : A_L.card + A_R.card = A.card := Finset.card_filter_add_card_filter_not _
      have hB_split : B_L.card + B_R.card = B.card := Finset.card_filter_add_card_filter_not _
      let m' := A.card / 2
      have hm'_ge : N / 2 ^ ((π₀ :: rest).length + 1) ≤ m' := by
        simp only [List.length_cons]
        rw [show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega, Nat.pow_succ,
          ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hA_ge
      have hcut_sub : ∀ {X Y : Finset (Fin N)}, X ⊆ A → Y ⊆ B →
          ∀ π ∈ rest, ∃ K ≤ N,
            ((∀ u ∈ X, (π.symm u).val < K) ∧ (∀ v ∈ Y, K ≤ (π.symm v).val)) ∨
            ((∀ v ∈ Y, (π.symm v).val < K) ∧ (∀ u ∈ X, K ≤ (π.symm u).val)) := by
        intro X Y hXA hYB π hπ
        obtain ⟨K, hK, hdir⟩ := hrest π hπ
        refine ⟨K, hK, hdir.elim (fun ⟨h1, h2⟩ => Or.inl ⟨fun u hu => h1 u (hXA hu),
          fun v hv => h2 v (hYB hv)⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨fun v hv => h1 v (hYB hv),
          fun u hu => h2 u (hXA hu)⟩)⟩
      by_cases hBR : m' ≤ B_R.card
      · obtain ⟨B_Y, hBY_sub, hBY_card⟩ := Finset.exists_subset_card_eq hBR
        have hAX : A_L ⊆ A := Finset.filter_subset _ A
        have hBY_B : B_Y ⊆ B := hBY_sub.trans (Finset.filter_subset _ B)
        refine ⟨A_L, B_Y, Disjoint.mono hAX hBY_B hAB_disj, hAL_card ▸ hm'_ge,
          hAL_card.trans hBY_card.symm, fun π hπ => ?_⟩
        rcases List.mem_cons.mp hπ with rfl | hπr
        · exact ⟨K₀, hK0_le, Or.inl ⟨fun u hu => (Finset.mem_filter.mp hu).2,
            fun v hv => Nat.le_of_not_lt (Finset.mem_filter.mp (hBY_sub hv)).2⟩⟩
        · exact hcut_sub hAX hBY_B π hπr
      · have hBL : m' ≤ B_L.card := by dsimp only [m'] at hBR ⊢; omega
        have hAR : m' ≤ A_R.card := by
          have hAL' : A_L.card = A.card / 2 := hAL_card
          dsimp only [m']; omega
        obtain ⟨B_X, hBX_sub, hBX_card⟩ := Finset.exists_subset_card_eq hAR
        obtain ⟨B_Y, hBY_sub, hBY_card⟩ := Finset.exists_subset_card_eq hBL
        have hBX_A : B_X ⊆ A := hBX_sub.trans (Finset.filter_subset _ A)
        have hBY_B : B_Y ⊆ B := hBY_sub.trans (Finset.filter_subset _ B)
        refine ⟨B_X, B_Y, Disjoint.mono hBX_A hBY_B hAB_disj, hBX_card ▸ hm'_ge,
          hBX_card.trans hBY_card.symm, fun π hπ => ?_⟩
        rcases List.mem_cons.mp hπ with rfl | hπr
        · exact ⟨K₀, hK0_le, Or.inr ⟨fun v hv => (Finset.mem_filter.mp (hBY_sub hv)).2,
            fun u hu => Nat.le_of_not_lt (Finset.mem_filter.mp (hBX_sub hu)).2⟩⟩
        · exact hcut_sub hBX_A hBY_B π hπr

/-- A variable ordering `ord : Equiv.Perm (Fin N)` is **NOF cut-separable** with respect to a
`k`-party input embedding `embed : NOFDomain k X → Assignment N` if there exist parties `p, q`
and a cut `K ≤ N` such that every variable at `ord`-rank `< K` is independent of party `q`'s input
(hence visible to party `q`), while every variable at `ord`-rank `≥ K` is independent of party `p`'s
input (hence visible to party `p`). -/
def OrderCutSeparatesEmbed {N k : Nat} {X : Fin k → Type}
    (embed : NOFDomain k X → Assignment N) (ord : Equiv.Perm (Fin N)) : Prop :=
  ∃ (p q : Fin k) (K : Nat), K ≤ N ∧
    (∀ (x x' : NOFDomain k X), (∀ i, i ≠ q → x i = x' i) →
      ∀ v : Fin N, (ord.symm v).val < K → embed x v = embed x' v) ∧
    (∀ (x x' : NOFDomain k X), (∀ i, i ≠ p → x i = x' i) →
      ∀ v : Fin N, K ≤ (ord.symm v).val → embed x v = embed x' v)

/-- **Cut-Separable OBDD Evaluation in `k`-Party NOF (`obddCutNOFProto`):**
Every well-ordered `ord`-OBDD `D` whose ordering satisfies `OrderCutSeparatesEmbed embed ord` can be
evaluated on `embed x` by a `k`-party deterministic NOF protocol of communication cost
`≤ b + 1` whenever `D.size ≤ 2 ^ b`. -/
theorem obddCutNOFProto {N k b : Nat} {X : Fin k → Type}
    (x₀ : NOFDomain k X) (embed : NOFDomain k X → Assignment N)
    {ord : Equiv.Perm (Fin N)} {D : OBDD N}
    (hwo : WellOrderedOBDD ord D = true) (hsz : D.size ≤ 2 ^ b)
    (hsep : OrderCutSeparatesEmbed embed ord) :
    (nofModel k X).HasCost (fun x => evalOBDD D (embed x)) (b + 1) := by
  obtain ⟨p, q, K, hK_le, hpre, hsuf⟩ := hsep
  let fillQ : NOFView k X q → NOFDomain k X := fun w i =>
    if h : i = q then h ▸ x₀ q else w i h
  let fillP : NOFView k X p → NOFDomain k X := fun w i =>
    if h : i = p then h ▸ x₀ p else w i h
  let fQ : NOFView k X q → Nat := fun w => topTarget ord K D (embed (fillQ w))
  let cont : Nat → NOFProtocol k X Bool := fun u =>
    .speak p (fun w => (evalOBDDNodes (embed (fillP w)) D.nodes []).getD u false)
      (.leaf false) (.leaf true)
  refine ⟨nofSend q fQ b cont, ?_, fun x => ?_⟩
  · exact nofSend_cost q fQ b cont 1 fun u => by simp [cont, NOFProtocol.cost]
  · change (nofSend q fQ b cont).eval x = evalOBDD D (embed x)
    rw [nofSend_eval q fQ x b cont]
    have hq_agree : ∀ i, i ≠ q → fillQ (nofViewOf q x) i = x i := fun i hi => by
      simp [fillQ, nofViewOf, hi]
    have hp_agree : ∀ i, i ≠ p → fillP (nofViewOf p x) i = x i := fun i hi => by
      simp [fillP, nofViewOf, hi]
    have hsp := topTarget_spec K hK_le hwo (embed x)
    have htop_eq : fQ (nofViewOf q x) = topTarget ord K D (embed x) := by
      dsimp only [fQ]
      exact hsp.2.2.1 (embed (fillQ (nofViewOf q x))) fun v hv =>
        (hpre (fillQ (nofViewOf q x)) x hq_agree v hv).symm
    have hlt_pow : topTarget ord K D (embed x) < 2 ^ b := Nat.lt_of_lt_of_le hsp.1 hsz
    have hmod : fQ (fun i _ => x i) % 2 ^ b = topTarget ord K D (embed x) := by
      change fQ (nofViewOf q x) % 2 ^ b = _; rw [htop_eq, Nat.mod_eq_of_lt hlt_pow]
    rw [hmod]
    have heval_cont : (cont (topTarget ord K D (embed x))).eval x =
        (evalOBDDNodes (embed (fillP (nofViewOf p x))) D.nodes []).getD
          (topTarget ord K D (embed x)) false := by
      dsimp only [cont, NOFProtocol.eval, nofViewOf]
      simp; rfl
    rw [heval_cont]
    exact (hsp.2.2.2 (embed x) (embed (fillP (nofViewOf p x)))
      (fun _ _ => rfl) (fun v hv => (hsuf (fillP (nofViewOf p x)) x hp_agree v hv).symm)).symm

private def treeOBDDToSemTree {N k : Nat} {X : Fin k → Type}
    (embed : NOFDomain k X → Assignment N) :
    TreeOBDDWeakReorderTree N → SemTree (NOFDomain k X)
  | .leaf i _ D => .leaf (some i) (fun x => evalOBDD D (embed x))
  | .conj _ D l r =>
      .node2 (fun x => evalOBDD D (embed x)) (treeOBDDToSemTree embed l) (treeOBDDToSemTree embed r)
  | .reorder _ D ch =>
      .node1 (fun x => evalOBDD D (embed x)) (treeOBDDToSemTree embed ch)

private theorem treeOBDDToSemTree_props {N k : Nat} {X : Fin k → Type}
    (x₀ : NOFDomain k X) (embed : NOFDomain k X → Assignment N)
    (Φ : List (Assignment N → Bool)) (b : Nat) :
    ∀ (T : TreeOBDDWeakReorderTree N),
      T.Valid Φ → T.maxNodeSize ≤ 2 ^ b →
      (∀ ord ∈ T.ordersUsed, OrderCutSeparatesEmbed embed ord) →
      (treeOBDDToSemTree embed T).Valid (Φ.map fun ℓ x => ℓ (embed x)) ∧
      (∀ x, (treeOBDDToSemTree embed T).HypsTrue x) ∧
      (∀ x, (treeOBDDToSemTree embed T).line x = evalOBDD T.obdd (embed x)) ∧
      (treeOBDDToSemTree embed T).axLeaves = T.leaves ∧
      (treeOBDDToSemTree embed T).NonAxLines (fun ℓ => (nofModel k X).HasCost ℓ (b + 1)) := by
  intro T; induction T with
  | leaf i ord D =>
      intro hv _ _
      refine ⟨⟨by simpa using hv.1, fun x => ?_⟩, fun _ => trivial, fun _ => rfl, rfl, trivial⟩
      simp only [axLine, List.getElem?_map, hv.2.2 (embed x)]
      cases Φ[i]? <;> rfl
  | conj ord D l r ihl ihr =>
      intro hv hsz hord
      have hszD : D.size ≤ 2 ^ b := le_trans (Nat.le_max_left _ _) hsz
      have hszL : l.maxNodeSize ≤ 2 ^ b :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hsz)
      have hszR : r.maxNodeSize ≤ 2 ^ b :=
        le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hsz)
      have hL := ihl hv.1 hszL fun o ho =>
        hord o (List.mem_cons_of_mem _ (List.mem_append_left _ ho))
      have hR := ihr hv.2.1 hszR fun o ho =>
        hord o (List.mem_cons_of_mem _ (List.mem_append_right _ ho))
      have hcostD := obddCutNOFProto x₀ embed hv.2.2.1 hszD (hord ord List.mem_cons_self)
      refine ⟨⟨hL.1, hR.1, fun x hl hr => ?_⟩, fun x => ⟨hL.2.1 x, hR.2.1 x⟩, fun _ => rfl,
        by simp [treeOBDDToSemTree, SemTree.axLeaves, TreeOBDDWeakReorderTree.leaves,
          hL.2.2.2.1, hR.2.2.2.1], ⟨hcostD, hL.2.2.2.2, hR.2.2.2.2⟩⟩
      rw [hL.2.2.1 x] at hl; rw [hR.2.2.1 x] at hr
      exact hv.2.2.2.2.2 (embed x) hl hr
  | reorder ord D ch ih =>
      intro hv hsz hord
      have hszD : D.size ≤ 2 ^ b := le_trans (Nat.le_max_left _ _) hsz
      have hszC : ch.maxNodeSize ≤ 2 ^ b := le_trans (Nat.le_max_right _ _) hsz
      have hC := ih hv.1 hszC fun o ho => hord o (List.mem_cons_of_mem _ ho)
      have hcostD := obddCutNOFProto x₀ embed hv.2.1 hszD (hord ord List.mem_cons_self)
      refine ⟨⟨hC.1, fun x hc => ?_⟩, hC.2.1, fun _ => rfl, hC.2.2.2.1, ⟨hcostD, hC.2.2.2.2⟩⟩
      rw [hC.2.2.1 x] at hc; exact hv.2.2 (embed x) hc

/-- **Tree-Like Multi-Order `OBDD(∧, w, reorder)` to `k`-Party NOF Protocol Compiler
(`treeOBDDWeakReorder_to_nof_protocol`):**
Compiles any cut-separable `TreeOBDDWeakReorderProof Φ` (with cheap axioms except at most one
designated axiom `e`) via `tcc_size_protocol` into a `k`-party deterministic NOF protocol solving
the falsified-axiom search problem of `Φ` at communication cost
`≤ (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3)`. -/
theorem treeOBDDWeakReorder_to_nof_protocol {N k e : Nat} {X : Fin k → Type}
    (x₀ : NOFDomain k X) (embed : NOFDomain k X → Assignment N)
    {Φ : List (Assignment N → Bool)} (P : TreeOBDDWeakReorderProof Φ)
    (hord : ∀ ord ∈ P.tree.ordersUsed, OrderCutSeparatesEmbed embed ord)
    (hax : ∀ i, i ≠ e → i < Φ.length →
      (nofModel k X).HasCost (fun x => axLine Φ i (embed x))
        (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1)) :
    ∃ π : NOFProtocol k X Nat,
      π.cost ≤ (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3) ∧
      SolvesSearch (nofModel k X) (Φ.map fun ℓ x => ℓ (embed x)) π := by
  let b := Nat.clog 2 (P.tree.maxNodeSize + 1)
  have hsz : P.tree.maxNodeSize ≤ 2 ^ b :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hp := treeOBDDToSemTree_props x₀ embed Φ b P.tree P.valid hsz hord
  let T := treeOBDDToSemTree embed P.tree
  have href : Refutation (Φ.map fun ℓ x => ℓ (embed x)) T :=
    ⟨hp.1, hp.2.1, fun x => by rw [hp.2.2.1 x, P.root_false, evalOBDD_falseConst]⟩
  have htcc : TccRefutation (nofModel k X) (b + 1) e (Φ.map fun ℓ x => ℓ (embed x)) T :=
    ⟨href, hp.2.2.2.2, fun i hne hi => by
      have hi' : i < Φ.length := by simpa using hi
      obtain ⟨πi, hπic, hπie⟩ := hax i hne hi'
      refine ⟨πi, hπic, fun x => ?_⟩
      rw [hπie x]; simp only [axLine, List.getElem?_map]
      cases Φ[i]? <;> rfl⟩
  have hpot : 2 ^ (2 * Nat.clog 2 T.axLeaves) * T.axLeaves ≤ 3 ^ (2 * Nat.clog 2 T.axLeaves) :=
    two_pow_double_clog_mul_le_three_pow T.axLeaves
  obtain ⟨π, hπc, hπs⟩ := tcc_size_protocol htcc (2 * Nat.clog 2 T.axLeaves) hpot
  rw [hp.2.2.2.1] at hπc
  exact ⟨π, hπc, hπs⟩

/-- Embed an `(m + 1)`-party `GIP` input tuple `x : NOFDomain (m + 1) (fun _ => Fin n → Bool)` into
a flat Boolean assignment over `(m + 1) * n` variables. -/
def gipEmbed (m n : Nat) (x : NOFDomain (m + 1) (fun _ => Fin n → Bool)) :
    Assignment ((m + 1) * n) := fun v =>
  if hn : 0 < n then
    x ⟨v.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm (m + 1) n))⟩
      ⟨v.val % n, Nat.mod_lt _ hn⟩
  else false

/-- Decode a flat Boolean assignment over `(m + 1) * n` variables back into an `(m + 1)`-party
`GIP` input tuple. -/
def gipDecode (m n : Nat) (a : Assignment ((m + 1) * n)) :
    NOFDomain (m + 1) (fun _ => Fin n → Bool) := fun j r =>
  a ⟨j.val * n + r.val, by
    have hj := j.isLt; have hr := r.isLt
    calc j.val * n + r.val < j.val * n + n := Nat.add_lt_add_left hr _
      _ = (j.val + 1) * n := by ring
      _ ≤ (m + 1) * n := Nat.mul_le_mul_right n hj⟩

private theorem gipDecode_gipEmbed (m n : Nat) (x : NOFDomain (m + 1) (fun _ => Fin n → Bool)) :
    gipDecode m n (gipEmbed m n x) = x := by
  funext j r
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  dsimp only [gipDecode, gipEmbed]; simp only [hn, ↓reduceDIte]
  have hd : (j.val * n + r.val) / n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hm : (j.val * n + r.val) % n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  congr 1
  · exact Fin.ext hd
  · exact Fin.ext hm

/-- Two-axiom semantic contradiction expressing `GIP_{n, m + 1}(x) ∧ ¬GIP_{n, m + 1}(x)` over
`Assignment ((m + 1) * n)`. -/
def gipFormula (m n : Nat) : List (Assignment ((m + 1) * n) → Bool) :=
  [fun a => gip (m + 1) n (gipDecode m n a), fun a => !gip (m + 1) n (gipDecode m n a)]

private theorem treeOBDD_leaf_cost_of_mem {N k b : Nat} {X : Fin k → Type}
    (x₀ : NOFDomain k X) (embed : NOFDomain k X → Assignment N)
    {Φ : List (Assignment N → Bool)} {T : TreeOBDDWeakReorderTree N}
    (hv : T.Valid Φ) (hsz : T.maxNodeSize ≤ 2 ^ b)
    (hord : ∀ ord ∈ T.ordersUsed, OrderCutSeparatesEmbed embed ord)
    (i : Nat) (happear : ∃ (ord : Equiv.Perm (Fin N)) (D : OBDD N),
      WellOrderedOBDD ord D = true ∧ D.size ≤ 2 ^ b ∧ ord ∈ T.ordersUsed ∧
      ∀ x, evalOBDD D x = axLine Φ i x) :
    (nofModel k X).HasCost (fun x => axLine Φ i (embed x)) (b + 1) := by
  obtain ⟨ord, D, hwo, hDsz, hmem, hev⟩ := happear
  obtain ⟨π, hπc, hπe⟩ := obddCutNOFProto x₀ embed hwo hDsz (hord ord hmem)
  exact ⟨π, hπc, fun x => (hπe x).trans (hev (embed x))⟩

private theorem treeOBDD_exists_leaf_falsified {N : Nat} {Φ : List (Assignment N → Bool)}
    (x : Assignment N) :
    ∀ (T : TreeOBDDWeakReorderTree N), T.Valid Φ → evalOBDD T.obdd x = false →
      ∃ (i : Nat) (ord : Equiv.Perm (Fin N)) (D : OBDD N),
        i < Φ.length ∧ axLine Φ i x = false ∧ WellOrderedOBDD ord D = true ∧
        D.size ≤ T.maxNodeSize ∧ ord ∈ T.ordersUsed ∧ ∀ y, evalOBDD D y = axLine Φ i y
  | .leaf i ord D, hv, hf =>
      ⟨i, ord, D, hv.1, by rw [← hv.2.2 x]; exact hf, hv.2.1, Nat.le_refl _,
        List.mem_cons_self, hv.2.2⟩
  | .conj ord D l r, hv, hf => by
      cases hl : evalOBDD l.obdd x with
      | false =>
          obtain ⟨i, o, D', h1, h2, h3, h4, h5, h6⟩ := treeOBDD_exists_leaf_falsified x l hv.1 hl
          exact ⟨i, o, D', h1, h2, h3,
            h4.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)),
            List.mem_cons_of_mem _ (List.mem_append_left _ h5), h6⟩
      | true =>
          cases hr : evalOBDD r.obdd x with
          | false =>
              obtain ⟨i, o, D', h1, h2, h3, h4, h5, h6⟩ := treeOBDD_exists_leaf_falsified x r hv.2.1 hr
              exact ⟨i, o, D', h1, h2, h3,
                h4.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)),
                List.mem_cons_of_mem _ (List.mem_append_right _ h5), h6⟩
          | true =>
              have := hv.2.2.2.2.2 x hl hr
              simp only [TreeOBDDWeakReorderTree.obdd] at hf; rw [this] at hf; cases hf
  | .reorder ord D ch, hv, hf => by
      cases hc : evalOBDD ch.obdd x with
      | false =>
          obtain ⟨i, o, D', h1, h2, h3, h4, h5, h6⟩ := treeOBDD_exists_leaf_falsified x ch hv.1 hc
          exact ⟨i, o, D', h1, h2, h3, h4.trans (Nat.le_max_right _ _),
            List.mem_cons_of_mem _ h5, h6⟩
      | true =>
          have := hv.2.2 x hc
          simp only [TreeOBDDWeakReorderTree.obdd] at hf; rw [this] at hf; cases hf

/-- **Unconditional Multi-Order `Tree-OBDD(∧, w, reorder)` Lower Bound on `GIP_{n, m + 1}`
(`treeOBDDWeakReorder_gip_exp_lb`, BIKRS '21, `doi:10.1145/3468855`):**
Every `(m + 1)`-party cut-separable tree-like `OBDD(∧, w, reorder)` refutation `P` of
`gipFormula m n` (`m ≥ 1`) satisfies:
- `n < 4 ^ m * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3) + 1)`,
- and for `m = 2` (3 parties),
  `n ≤ 12 * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3)) + 2`. -/
theorem treeOBDDWeakReorder_gip_exp_lb {m n : Nat} (hm : 1 ≤ m)
    (P : TreeOBDDWeakReorderProof (gipFormula m n))
    (hord : ∀ ord ∈ P.tree.ordersUsed, OrderCutSeparatesEmbed (gipEmbed m n) ord) :
    n < 4 ^ m * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) *
      (2 * Nat.clog 2 P.tree.leaves + 3) + 1) ∧
    (m = 2 → n ≤ 12 * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) *
      (2 * Nat.clog 2 P.tree.leaves + 3)) + 2) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _), fun _ => Nat.zero_le _⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let xF : NOFDomain (m + 1) (fun _ => Fin n → Bool) := fun _ _ => false
    let xT : NOFDomain (m + 1) (fun _ => Fin n → Bool) := fun _ r => decide (r.val = 0)
    have hgipF : gip (m + 1) n xF = false := by
      dsimp only [gip, xF, PNP.BPSNOFDiscrepancyAndGIPBounds.xorFinset]
      have hall : ∀ r : Fin n, (List.finRange (m + 1)).all (fun _ => false) = false := fun _ =>
        List.all_eq_false.mpr ⟨⟨0, Nat.succ_pos m⟩, List.mem_finRange _, Bool.false_ne_true⟩
      simp [hall, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
    have hgipT : gip (m + 1) n xT = true := by
      dsimp only [gip, xT, PNP.BPSNOFDiscrepancyAndGIPBounds.xorFinset]
      have hterm : ∀ r : Fin n, (List.finRange (m + 1)).all (fun _ => decide (r.val = 0)) =
          decide (r = ⟨0, hn_pos⟩) := fun r => by
        by_cases hr : r.val = 0
        · have heq : r = ⟨0, hn_pos⟩ := Fin.ext hr; simp [hr, heq]
        · have hne : r ≠ ⟨0, hn_pos⟩ := fun e => hr (congrArg Fin.val e)
          simp only [hr, hne, decide_false]
          exact List.all_eq_false.mpr ⟨⟨0, Nat.succ_pos m⟩, List.mem_finRange _, Bool.false_ne_true⟩
      simp only [hterm]
      rw [Finset.prod_eq_single (⟨0, hn_pos⟩ : Fin n)
        (fun r _ hne => by simp [hne, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
    let b := Nat.clog 2 (P.tree.maxNodeSize + 1)
    have hsz : P.tree.maxNodeSize ≤ 2 ^ b :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
    have hax : ∀ i, i ≠ 2 → i < (gipFormula m n).length →
        (nofModel (m + 1) (fun _ => Fin n → Bool)).HasCost
          (fun x => axLine (gipFormula m n) i (gipEmbed m n x)) (b + 1) := by
      intro i _ hi
      have hi2 : i < 2 := by simpa [gipFormula] using hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · obtain ⟨j, o, D, hjlt, hjf, hwo, hDsz, hom, hDev⟩ :=
          treeOBDD_exists_leaf_falsified (gipEmbed m n xF) P.tree P.valid
            (by rw [P.root_false, evalOBDD_falseConst])
        have hj0 : j = 0 := by
          have hj2 : j < 2 := by simpa [gipFormula] using hjlt
          have hcj : j = 0 ∨ j = 1 := by omega
          rcases hcj with rfl | rfl
          · rfl
          · exfalso; simp [gipFormula, axLine, gipDecode_gipEmbed, hgipF] at hjf
        subst hj0
        exact treeOBDD_leaf_cost_of_mem xF (gipEmbed m n) P.valid hsz hord 0
          ⟨o, D, hwo, hDsz.trans hsz, hom, hDev⟩
      · obtain ⟨j, o, D, hjlt, hjf, hwo, hDsz, hom, hDev⟩ :=
          treeOBDD_exists_leaf_falsified (gipEmbed m n xT) P.tree P.valid
            (by rw [P.root_false, evalOBDD_falseConst])
        have hj1 : j = 1 := by
          have hj2 : j < 2 := by simpa [gipFormula] using hjlt
          have hcj : j = 0 ∨ j = 1 := by omega
          rcases hcj with rfl | rfl
          · exfalso; simp [gipFormula, axLine, gipDecode_gipEmbed, hgipT] at hjf
          · rfl
        subst hj1
        exact treeOBDD_leaf_cost_of_mem xF (gipEmbed m n) P.valid hsz hord 1
          ⟨o, D, hwo, hDsz.trans hsz, hom, hDev⟩
    obtain ⟨π, hπc, hsol⟩ := treeOBDDWeakReorder_to_nof_protocol (e := 2) xF (gipEmbed m n) P hord hax
    let πb : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool :=
      nofMap (fun idx => decide (idx = 1)) π
    have hcomp : ∀ x, πb.eval x = gip (m + 1) n x := fun x => by
      rw [nofMap_eval]
      obtain ⟨hlt, hfalse⟩ := hsol x
      change π.eval x < _ at hlt
      change axLine _ (π.eval x) x = false at hfalse
      have hlt2 : π.eval x < 2 := by simpa [gipFormula] using hlt
      cases hv : π.eval x with
      | zero =>
          rw [hv] at hfalse
          simp only [gipFormula, List.map_cons, List.map_nil, axLine, List.getElem?_cons_zero,
            Option.getD_some, gipDecode_gipEmbed] at hfalse
          simp [hfalse]
      | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; rw [hv] at hfalse
          simp only [gipFormula, List.map_cons, List.map_nil, axLine, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, gipDecode_gipEmbed,
            Bool.not_eq_false'] at hfalse
          simp [hfalse]
    have h1 := gip_nof_comm_lb hm n πb hcomp
    rw [nofMap_cost] at h1
    refine ⟨Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hπc 1)), fun hm2 => ?_⟩
    subst hm2
    have h3 := gip3_nof_comm_lb n πb hcomp
    rw [nofMap_cost] at h3
    omega

/-- **Unconditional Arbitrary-Order `ℓ`-Reordering `Tree-OBDD(∧, w, r_ℓ)` Lower Bound on `IP₂`
(`treeOBDDWeakReorder_multiOrder_ip_lb`, BIKRS '21, `doi:10.1145/3468855`):**
For ANY list `ords` of `ℓ` arbitrary variable orderings on `Fin N` (with zero block-alignment
assumptions), there exist disjoint equal-sized variable sets `B_X, B_Y ⊆ Fin N` of size
`s ≥ N / 2 ^ (ℓ + 1)` and bijections `φ : Fin s ≃ B_X`, `ψ : Fin s ≃ B_Y` such that every
tree-like `OBDD(∧, w, reorder)` refutation `P` of the `IP₂` contradiction on `(B_X, B_Y)` whose
nodes use only orderings in `ords` satisfies
`N / 2 ^ (ords.length + 1) ≤ 2 * (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3)`. -/
theorem treeOBDDWeakReorder_multiOrder_ip_lb {N : Nat} (ords : List (Equiv.Perm (Fin N))) :
    ∃ (s : Nat) (xVar yVar : Fin s → Fin N),
      N / 2 ^ (ords.length + 1) ≤ s ∧
      Function.Injective xVar ∧ Function.Injective yVar ∧
      (∀ i j : Fin s, xVar i ≠ yVar j) ∧
      ∀ (P : TreeOBDDWeakReorderProof
          [fun a : Assignment N =>
            gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r)),
           fun a : Assignment N =>
            !gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r))]),
        (∀ ord ∈ P.tree.ordersUsed, ord ∈ ords) →
        N / 2 ^ (ords.length + 1) ≤
          2 * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3)) := by
  obtain ⟨B_X, B_Y, hdisj, hge, heq, hsep⟩ := multi_order_simultaneous_separation ords
  let s := B_X.card
  let lx := B_X.toList; let ly := B_Y.toList
  have hlx : lx.length = s := Finset.length_toList B_X
  have hly : ly.length = s := by dsimp [ly]; rw [Finset.length_toList, ← heq]
  let xVar : Fin s → Fin N := fun r => lx[r.val]'(by omega)
  let yVar : Fin s → Fin N := fun r => ly[r.val]'(by omega)
  have hxMem : ∀ r, xVar r ∈ B_X := fun r => Finset.mem_toList.mp (List.getElem_mem _)
  have hyMem : ∀ r, yVar r ∈ B_Y := fun r => Finset.mem_toList.mp (List.getElem_mem _)
  have hxInj : Function.Injective xVar := fun r₁ r₂ h => by
    have hnd := B_X.nodup_toList
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hyInj : Function.Injective yVar := fun r₁ r₂ h => by
    have hnd := B_Y.nodup_toList
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hxyNe : ∀ i j, xVar i ≠ yVar j := fun i j e =>
    Finset.disjoint_left.mp hdisj (hxMem i) (e ▸ hyMem j)
  refine ⟨s, xVar, yVar, hge, hxInj, hyInj, hxyNe, fun P hords => ?_⟩
  by_cases hs0 : s = 0
  · omega
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    classical
    let embed : NOFDomain 2 (fun _ => Fin s → Bool) → Assignment N := fun x v =>
      if hx : ∃ r : Fin s, xVar r = v then x ⟨0, by decide⟩ (Classical.choose hx)
      else if hy : ∃ r : Fin s, yVar r = v then x ⟨1, by decide⟩ (Classical.choose hy)
      else false
    have hembed_x : ∀ x r, embed x (xVar r) = x ⟨0, by decide⟩ r := fun x r => by
      dsimp only [embed]
      have hex : ∃ r', xVar r' = xVar r := ⟨r, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [hxInj (Classical.choose_spec hex)]
    have hembed_y : ∀ x r, embed x (yVar r) = x ⟨1, by decide⟩ r := fun x r => by
      dsimp only [embed]
      have hnx : ¬ ∃ r', xVar r' = yVar r := fun ⟨r', hr'⟩ => hxyNe r' r hr'
      have hex : ∃ r', yVar r' = yVar r := ⟨r, rfl⟩
      simp only [hnx, hex, ↓reduceDIte]
      rw [hyInj (Classical.choose_spec hex)]
    have hsep_embed : ∀ ord ∈ P.tree.ordersUsed, OrderCutSeparatesEmbed embed ord := fun ord ho => by
      obtain ⟨K, hK_le, hdir⟩ := hsep ord (hords ord ho)
      rcases hdir with ⟨hXL, hYR⟩ | ⟨hYL, hXR⟩
      · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, K, hK_le, fun x x' hq v hv => ?_,
          fun x x' hp v hv => ?_⟩
        · dsimp only [embed]
          split_ifs with hx hy
          · exact congrFun (hq ⟨0, by decide⟩ (by decide)) _
          · exfalso
            have := hYR v (Classical.choose_spec hy ▸ hyMem (Classical.choose hy)); omega
          · rfl
        · dsimp only [embed]
          split_ifs with hx hy
          · exfalso
            have := hXL v (Classical.choose_spec hx ▸ hxMem (Classical.choose hx)); omega
          · exact congrFun (hp ⟨1, by decide⟩ (by decide)) _
          · rfl
      · refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, K, hK_le, fun x x' hq v hv => ?_,
          fun x x' hp v hv => ?_⟩
        · dsimp only [embed]
          split_ifs with hx hy
          · exfalso
            have := hXR v (Classical.choose_spec hx ▸ hxMem (Classical.choose hx)); omega
          · exact congrFun (hq ⟨1, by decide⟩ (by decide)) _
          · rfl
        · dsimp only [embed]
          split_ifs with hx hy
          · exact congrFun (hp ⟨0, by decide⟩ (by decide)) _
          · exfalso
            have := hYL v (Classical.choose_spec hy ▸ hyMem (Classical.choose hy)); omega
          · rfl
    have hdec_emb : ∀ x : NOFDomain 2 (fun _ => Fin s → Bool),
        (fun (p : Fin 2) r => if p.val = 0 then embed x (xVar r) else embed x (yVar r)) = x := by
      intro x; funext p r
      have hp : p = ⟨0, by decide⟩ ∨ p = ⟨1, by decide⟩ := by
        cases p with | mk val hlt =>
          have : val = 0 ∨ val = 1 := by omega
          rcases this with rfl | rfl <;> simp
      rcases hp with rfl | rfl
      · simp [hembed_x]
      · simp [hembed_y]
    let xF : NOFDomain 2 (fun _ => Fin s → Bool) := fun _ _ => false
    let xT : NOFDomain 2 (fun _ => Fin s → Bool) := fun _ r => decide (r.val = 0)
    have hgipF : gip 2 s xF = false := by
      dsimp only [gip, xF, PNP.BPSNOFDiscrepancyAndGIPBounds.xorFinset]
      have hall : ∀ r : Fin s, (List.finRange 2).all (fun _ => false) = false := fun _ => rfl
      simp [hall, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
    have hgipT : gip 2 s xT = true := by
      dsimp only [gip, xT, PNP.BPSNOFDiscrepancyAndGIPBounds.xorFinset]
      have hterm : ∀ r : Fin s, (List.finRange 2).all (fun _ => decide (r.val = 0)) =
          decide (r = ⟨0, hs_pos⟩) := fun r => by
        by_cases hr : r.val = 0
        · have heq : r = ⟨0, hs_pos⟩ := Fin.ext hr; simp [hr, heq]
        · have hne : r ≠ ⟨0, hs_pos⟩ := fun e => hr (congrArg Fin.val e)
          simp [hr, hne]
      simp only [hterm]
      rw [Finset.prod_eq_single (⟨0, hs_pos⟩ : Fin s)
        (fun r _ hne => by simp [hne, PNP.BPSNOFDiscrepancyAndGIPBounds.sgn])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [PNP.BPSNOFDiscrepancyAndGIPBounds.sgn]
    let Φ :=
      [fun a : Assignment N =>
        gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r)),
       fun a : Assignment N =>
        !gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r))]
    let b := Nat.clog 2 (P.tree.maxNodeSize + 1)
    have hsz : P.tree.maxNodeSize ≤ 2 ^ b :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
    have hax : ∀ i, i ≠ 2 → i < Φ.length →
        (nofModel 2 (fun _ => Fin s → Bool)).HasCost (fun x => axLine Φ i (embed x)) (b + 1) := by
      intro i _ hi
      have hi2 : i < 2 := by simpa [Φ] using hi
      have hc : i = 0 ∨ i = 1 := by omega
      rcases hc with rfl | rfl
      · obtain ⟨j, o, D, hjlt, hjf, hwo, hDsz, hom, hDev⟩ :=
          treeOBDD_exists_leaf_falsified (embed xF) P.tree P.valid
            (by rw [P.root_false, evalOBDD_falseConst])
        have hj0 : j = 0 := by
          have hj2 : j < 2 := by simpa [Φ] using hjlt
          have hcj : j = 0 ∨ j = 1 := by omega
          rcases hcj with rfl | rfl
          · rfl
          · exfalso
            simp only [Φ, axLine, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some] at hjf
            rw [hdec_emb, hgipF] at hjf; cases hjf
        subst hj0
        exact treeOBDD_leaf_cost_of_mem xF embed P.valid hsz hsep_embed 0
          ⟨o, D, hwo, hDsz.trans hsz, hom, hDev⟩
      · obtain ⟨j, o, D, hjlt, hjf, hwo, hDsz, hom, hDev⟩ :=
          treeOBDD_exists_leaf_falsified (embed xT) P.tree P.valid
            (by rw [P.root_false, evalOBDD_falseConst])
        have hj1 : j = 1 := by
          have hj2 : j < 2 := by simpa [Φ] using hjlt
          have hcj : j = 0 ∨ j = 1 := by omega
          rcases hcj with rfl | rfl
          · exfalso
            simp only [Φ, axLine, List.getElem?_cons_zero, Option.getD_some] at hjf
            rw [hdec_emb, hgipT] at hjf; cases hjf
          · rfl
        subst hj1
        exact treeOBDD_leaf_cost_of_mem xF embed P.valid hsz hsep_embed 1
          ⟨o, D, hwo, hDsz.trans hsz, hom, hDev⟩
    obtain ⟨π, hπc, hsol⟩ := treeOBDDWeakReorder_to_nof_protocol (e := 2) xF embed P hsep_embed hax
    let πb : NOFProtocol 2 (fun _ => Fin s → Bool) Bool :=
      nofMap (fun idx => decide (idx = 1)) π
    have hcomp : ∀ x, πb.eval x = gip 2 s x := fun x => by
      rw [nofMap_eval]
      obtain ⟨hlt, hfalse⟩ := hsol x
      change π.eval x < _ at hlt
      change axLine _ (π.eval x) x = false at hfalse
      have hlt2 : π.eval x < 2 := by simpa [Φ] using hlt
      cases hv : π.eval x with
      | zero =>
          rw [hv] at hfalse
          simp only [Φ, List.map_cons, List.map_nil, axLine, List.getElem?_cons_zero,
            Option.getD_some, hdec_emb] at hfalse
          simp [hfalse]
      | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; rw [hv] at hfalse
          simp only [Φ, List.map_cons, List.map_nil, axLine, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, hdec_emb, Bool.not_eq_false'] at hfalse
          simp [hfalse]
    have hlb := ip_nof_comm_lb s πb hcomp
    rw [nofMap_cost] at hlb
    omega

/-- **Every CNF Clause Has `k`-Party NOF Cost `≤ 2` (`clause_nof_hasCost_two`):**
For any `k ≥ 2`, any variable-partition embedding `embed` assigning each variable `v : Fin N` to a
single owning party `owner v : Fin k`, and any clause `c : Clause N`, the clause predicate
`fun x => c.eval (embed x)` is computed by a 2-bit deterministic `k`-party NOF protocol: party `0`
evaluates all literals owned by parties `≠ 0` (1 bit) and party `1` evaluates all literals owned by
party `0` (1 bit). -/
theorem clause_nof_hasCost_two {N k : Nat} (hk : 2 ≤ k) {X : Fin k → Type}
    (x₀ : NOFDomain k X) (owner : Fin N → Fin k) (embed : NOFDomain k X → Assignment N)
    (hown : ∀ v (x x' : NOFDomain k X), x (owner v) = x' (owner v) → embed x v = embed x' v)
    (c : Clause N) :
    (nofModel k X).HasCost (fun x => c.eval (embed x)) 2 := by
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  let fill0 : NOFView k X p0 → NOFDomain k X := fun w i => if h : i = p0 then h ▸ x₀ p0 else w i h
  let fill1 : NOFView k X p1 → NOFDomain k X := fun w i => if h : i = p1 then h ▸ x₀ p1 else w i h
  let cOther : Clause N := c.filter fun l => decide (owner l.var ≠ p0)
  let cZero : Clause N := c.filter fun l => decide (owner l.var = p0)
  let π : NOFProtocol k X Bool :=
    .speak p0 (fun w => cOther.eval (embed (fill0 w)))
      (.speak p1 (fun w => cZero.eval (embed (fill1 w))) (.leaf false) (.leaf true))
      (.leaf true)
  refine ⟨π, by simp [π, nofModel, NOFProtocol.cost], fun x => ?_⟩
  have h1 : cOther.eval (embed (fill0 (nofViewOf p0 x))) = cOther.eval (embed x) := by
    have hall : ∀ l ∈ cOther, l.eval (embed (fill0 (nofViewOf p0 x))) = l.eval (embed x) := by
      intro l hl
      have hne : owner l.var ≠ p0 := of_decide_eq_true (List.mem_filter.mp hl).2
      dsimp only [Lit.eval]
      rw [hown l.var (fill0 (nofViewOf p0 x)) x (by simp [fill0, nofViewOf, hne])]
    dsimp only [Clause.eval]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [← hall l hl]⟩,
      fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [hall l hl]⟩⟩
  have h2 : cZero.eval (embed (fill1 (nofViewOf p1 x))) = cZero.eval (embed x) := by
    have hall : ∀ l ∈ cZero, l.eval (embed (fill1 (nofViewOf p1 x))) = l.eval (embed x) := by
      intro l hl
      have heq : owner l.var = p0 := of_decide_eq_true (List.mem_filter.mp hl).2
      have hne : owner l.var ≠ p1 := by rw [heq]; intro e; have := congrArg Fin.val e; simp [p0, p1] at this
      dsimp only [Lit.eval]
      rw [hown l.var (fill1 (nofViewOf p1 x)) x (by simp [fill1, nofViewOf, hne])]
    dsimp only [Clause.eval]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [← hall l hl]⟩,
      fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [hall l hl]⟩⟩
  have hsplit : (cOther.eval (embed x) || cZero.eval (embed x)) = c.eval (embed x) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Clause.eval, Clause.eval, Clause.eval,
      List.any_eq_true, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
      · exact ⟨l, (List.mem_filter.mp hl).1, h⟩
      · exact ⟨l, (List.mem_filter.mp hl).1, h⟩
    · rintro ⟨l, hl, h⟩
      by_cases he : owner l.var = p0
      · exact Or.inr ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true he⟩, h⟩
      · exact Or.inl ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true he⟩, h⟩
  change (if cOther.eval (embed (fill0 (nofViewOf p0 x))) then true else
    if cZero.eval (embed (fill1 (nofViewOf p1 x))) then true else false) = c.eval (embed x)
  rw [h1, h2, ← hsplit]
  cases cOther.eval (embed x) <;> cases cZero.eval (embed x) <;> rfl

/-- **General Pure-CNF NOF Transfer Lower Bound for Tree-Like `OBDD(∧, w, reorder)`
(`treeOBDDWeakReorder_cnf_exp_lb_of_nof_search_lb`):**
For ANY `k ≥ 2`, ANY pure CNF `F : CNF N`, and ANY variable-partition embedding `embed`, if every
`k`-party deterministic NOF protocol solving the falsified-clause search problem of `F` costs at
least `d`, then EVERY cut-separable `TreeOBDDWeakReorderProof` of `F` satisfies
`d ≤ (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3)` and
`3 ^ t < 2 ^ t * P.tree.leaves` whenever `(Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (t + 3) < d`. -/
theorem treeOBDDWeakReorder_cnf_exp_lb_of_nof_search_lb {N k d : Nat} (hk : 2 ≤ k)
    {X : Fin k → Type} (x₀ : NOFDomain k X) (owner : Fin N → Fin k)
    (embed : NOFDomain k X → Assignment N)
    (hown : ∀ v (x x' : NOFDomain k X), x (owner v) = x' (owner v) → embed x v = embed x' v)
    (F : CNF N)
    (hsearch : ∀ π : NOFProtocol k X Nat,
      SolvesSearch (nofModel k X) (F.map fun c x => c.eval (embed x)) π → d ≤ π.cost)
    (P : TreeOBDDWeakReorderProof (F.map Clause.eval))
    (hord : ∀ ord ∈ P.tree.ordersUsed, OrderCutSeparatesEmbed embed ord) :
    d ≤ (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3) ∧
    ∀ t : Nat, (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (t + 3) < d →
      3 ^ t < 2 ^ t * P.tree.leaves := by
  have hmax_pos : 1 ≤ P.tree.maxNodeSize := by
    have haux : ∀ T : TreeOBDDWeakReorderTree N, T.Valid (F.map Clause.eval) → 1 ≤ T.maxNodeSize := by
      intro T; induction T with
      | leaf _ ord D =>
          intro hv; obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hv.2.1
          change 1 ≤ D.nodes.length; omega
      | conj ord D l r _ _ =>
          intro hv; obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hv.2.2.1
          have : 1 ≤ D.size := by change 1 ≤ D.nodes.length; omega
          exact this.trans (Nat.le_max_left _ _)
      | reorder ord D ch _ =>
          intro hv; obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hv.2.1
          have : 1 ≤ D.size := by change 1 ≤ D.nodes.length; omega
          exact this.trans (Nat.le_max_left _ _)
    exact haux P.tree P.valid
  have hb_ge1 : 1 ≤ Nat.clog 2 (P.tree.maxNodeSize + 1) := by
    have h2 : 2 ^ 0 < P.tree.maxNodeSize + 1 := by omega
    by_contra h0; have hb0 : Nat.clog 2 (P.tree.maxNodeSize + 1) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (P.tree.maxNodeSize + 1)
    rw [hb0] at hle; omega
  have hax : ∀ i, i ≠ (F.map Clause.eval).length → i < (F.map Clause.eval).length →
      (nofModel k X).HasCost (fun x => axLine (F.map Clause.eval) i (embed x))
        (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) := by
    intro i _ hi
    have hiF : i < F.length := by simpa using hi
    obtain ⟨π, hπc, hπe⟩ := clause_nof_hasCost_two hk x₀ owner embed hown (F[i]'hiF)
    refine ⟨π, by omega, fun x => ?_⟩
    rw [hπe x]; simp [axLine, List.getElem?_map, List.getElem?_eq_getElem hiF]
  have hmap_eq : ((F.map Clause.eval).map fun ℓ x => ℓ (embed x)) =
      (F.map fun c x => c.eval (embed x)) := by
    rw [List.map_map]; rfl
  obtain ⟨π, hπc, hsol⟩ := treeOBDDWeakReorder_to_nof_protocol (e := (F.map Clause.eval).length)
    x₀ embed P hord hax
  rw [hmap_eq] at hsol
  have hd_le : d ≤ (Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) * (2 * Nat.clog 2 P.tree.leaves + 3) :=
    (hsearch π hsol).trans hπc
  refine ⟨hd_le, fun t ht => ?_⟩
  let b := Nat.clog 2 (P.tree.maxNodeSize + 1)
  have hsz : P.tree.maxNodeSize ≤ 2 ^ b :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hp := treeOBDDToSemTree_props x₀ embed (F.map Clause.eval) b P.tree P.valid hsz hord
  let T := treeOBDDToSemTree embed P.tree
  have href : Refutation (F.map fun c x => c.eval (embed x)) T := by
    rw [← hmap_eq]
    exact ⟨hp.1, hp.2.1, fun x => by rw [hp.2.2.1 x, P.root_false, evalOBDD_falseConst]⟩
  have htcc : TccRefutation (nofModel k X) (b + 1) (F.map Clause.eval).length
      (F.map fun c x => c.eval (embed x)) T := by
    refine ⟨href, hp.2.2.2.2, fun i hne hi => ?_⟩
    have hiF : i < F.length := by simpa using hi
    obtain ⟨πi, hπic, hπie⟩ := hax i hne (by simpa using hiF)
    refine ⟨πi, hπic, fun x => ?_⟩
    rw [hπie x]; simp [axLine, List.getElem?_map, List.getElem?_eq_getElem hiF]
  have hlb := tcc_size_lb_of_search_lb htcc t fun π' hsol' =>
    Nat.lt_of_lt_of_le ht (hsearch π' hsol')
  rwa [hp.2.2.2.1] at hlb

end PNP.OBDDExactReorderSeparation
