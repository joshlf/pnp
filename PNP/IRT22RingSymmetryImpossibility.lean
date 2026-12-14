/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IRT22AnonElectionModelCore

/-!
# Ring Symmetry and Read-Write Impossibility Theorems (Imbs, Raynal, and Taubenfeld 2022)

Unified adversarial impossibility framework for election in symmetric and fully anonymous
asynchronous shared-memory systems, formalizing Sections 2.1, 3.1, 4.1, and 5 of:
- Damien Imbs, Michel Raynal, and Gadi Taubenfeld, *Election in Fully Anonymous Shared Memory
  Systems: Tight Space Bounds and Algorithms*, *SIROCCO 2022*, LNCS Vol. 13298,
  `https://doi.org/10.1007/978-3-031-09993-9_10` (full version:
  `https://doi.org/10.48550/arXiv.2203.02988`).

## Main Results and Self-Contained Repairs

1. **Repaired Ring-Spacing Analysis (Section 1):**
   - Places the initial registers of the `δ = gcd(m, k)` process groups `P_0, ..., P_{δ - 1}` at
     clockwise spacing `m / δ` on the `m`-register ring (`ringInitPos_injective`,
     `ringInitPos_cyclic_step`), repairing the published spacing `δ` in Section 2.1.
   - Explicitly refutes the published spacing `δ` on concrete witnesses (`(m=4, k=4)`,
     `(m=6, k=3)`, and `(m=6, k=4)`).
2. **Unified Ring Lock-Step Adversary (Sections 2–3):**
   - For any symmetric RMW algorithm `A`, any `1 ≤ k ≤ n` participating processes, and `m ≥ 1`
     registers, the static cyclic register permutations `ringMemPerms` and fair lock-step schedule
     `ringLockstepSched` preserve exact equivariance (`RingSymInv`) across every `Q_t`-wave of
     size `δ = gcd(m, k)`.
   - **Master Divisibility Theorem (`ring_lockstep_elected_mul_gcd`):** Whenever the lock-step
     run terminates, the number of elected leaders equals `a * gcd(m, k)` for some
     `a ≤ k / gcd(m, k)`.
3. **Inline Self-Contained Proofs of Theorems 1, 3, and 6 (Section 4):**
   - **Theorem 1 (`irt22_theorem1_sym_nonmandatory_impossibility`):** No symmetric (hence no
     fully anonymous) RMW algorithm solves non-mandatory `d`-election if `m ∉ M(n, d)`.
   - **Theorem 3 (`irt22_theorem3_sym_mandatory_exact_impossibility`):** Self-contained proof
     (via `k = n` in the unified ring adversary) that no symmetric or fully anonymous RMW
     algorithm solves mandatory exact `d`-election if `¬ (gcd(m, n) ∣ d)`.
   - **Theorem 6 (`irt22_theorem6_sym_mandatory_impossibility`):** Self-contained proof (via
     `k = n`) that no symmetric or fully anonymous RMW algorithm solves mandatory `d`-election
     if `gcd(m, n) > d`.
4. **Read-Write Impossibility — Theorem 8 and Corollary 2 (Section 5):**
   - Lock-step identical-state execution over non-anonymous RW registers forces all `n`
     processes to reach identical decisions (`0` or `n` leaders), establishing impossibility of
     both `d`-election and exact `d`-election in process-anonymous RW non-anonymous memory
     (`irt22_theorem8_rw_nonanon_mem_impossibility`) and in fully anonymous RW systems
     (`irt22_corollary2_rw_fully_anon_impossibility`), together with a `MooreMach` trace-equality
     bridge.
-/

set_option autoImplicit false

namespace PNP.IRT22RingSymmetryImpossibility

open PNP.Moore56SequentialMachineCore
open PNP.IRT22AnonElectionModelCore

/-! ## Section 1: Repaired Clockwise Ring Spacing `m / δ` vs Published Spacing `δ` -/

/-- The symmetry group size `δ = gcd(m, k)` for `m` registers and `k` participating processes. -/
def ringDelta (m k : ℕ) : ℕ :=
  Nat.gcd m k

/-- Repaired clockwise distance `m / gcd(m, k)` between consecutive initial registers on the
`m`-register ring. -/
def ringSpacing (m k : ℕ) : ℕ :=
  m / Nat.gcd m k

/-- Initial register position `r * (m / δ) mod m` assigned to process group `P_r`. -/
def ringInitPos (m k r : ℕ) : ℕ :=
  (r * ringSpacing m k) % m

/-- The erroneous clockwise position `r * δ mod m` from Section 2.1 of the published paper,
retained solely to formalize its explicit counterexamples. -/
def ringBuggyPos (m k r : ℕ) : ℕ :=
  (r * ringDelta m k) % m

/-- `ringDelta m k` is positive whenever `m > 0`. -/
theorem ringDelta_pos {m k : ℕ} (hm : 0 < m) : 0 < ringDelta m k :=
  Nat.gcd_pos_of_pos_left k hm

/-- `ringSpacing m k * ringDelta m k = m`. -/
theorem ringSpacing_mul_delta (m k : ℕ) : ringSpacing m k * ringDelta m k = m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left m k)

/-- `ringSpacing m k` is positive whenever `m > 0`. -/
theorem ringSpacing_pos {m k : ℕ} (hm : 0 < m) : 0 < ringSpacing m k := by
  have hmul := ringSpacing_mul_delta m k
  by_contra h0
  have hzero : ringSpacing m k = 0 := by omega
  rw [hzero, zero_mul] at hmul
  omega

/-- `ringSpacing m k ≤ m`. -/
theorem ringSpacing_le (m k : ℕ) : ringSpacing m k ≤ m :=
  Nat.div_le_self m (Nat.gcd m k)

/-- Quotient `(k / δ) * δ = k`. -/
theorem quotient_mul_delta (m k : ℕ) : (k / ringDelta m k) * ringDelta m k = k :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right m k)

/-- For `r < δ`, the initial register position `r * (m / δ)` does not wrap around `m`. -/
theorem ringInitPos_eq_mul {m k r : ℕ} (hr : r < ringDelta m k) :
    ringInitPos m k r = r * ringSpacing m k := by
  by_cases hm : m = 0
  · subst hm
    simp [ringInitPos, ringSpacing]
  · unfold ringInitPos
    have hlt : r * ringSpacing m k < m := by
      calc r * ringSpacing m k
          < ringDelta m k * ringSpacing m k :=
            Nat.mul_lt_mul_of_pos_right hr (ringSpacing_pos (by omega))
        _ = m := by rw [mul_comm, ringSpacing_mul_delta]
    exact Nat.mod_eq_of_lt hlt

/-- **Pairwise Distinctness of Repaired Ring Positions:** The `δ` initial positions
`r * (m / δ) mod m` (`0 ≤ r < δ`) are pairwise distinct for all `m > 0`. -/
theorem ringInitPos_injective {m k r₁ r₂ : ℕ} (hm : 0 < m)
    (hr₁ : r₁ < ringDelta m k) (hr₂ : r₂ < ringDelta m k)
    (heq : ringInitPos m k r₁ = ringInitPos m k r₂) : r₁ = r₂ := by
  rw [ringInitPos_eq_mul hr₁, ringInitPos_eq_mul hr₂] at heq
  exact Nat.eq_of_mul_eq_mul_right (ringSpacing_pos hm) heq

/-- **Exact Cyclic Symmetry of Repaired Ring Positions:** Advancing any group's initial
position clockwise by `m / δ` lands on the next group `((r + 1) mod δ)` modulo `m`. -/
theorem ringInitPos_cyclic_step {m k r : ℕ} (hm : 0 < m) (hr : r < ringDelta m k) :
    (ringInitPos m k r + ringSpacing m k) % m =
      ringInitPos m k ((r + 1) % ringDelta m k) := by
  rw [ringInitPos_eq_mul hr]
  by_cases hlast : r + 1 < ringDelta m k
  · rw [Nat.mod_eq_of_lt hlast, ringInitPos_eq_mul hlast]
    have hsum : r * ringSpacing m k + ringSpacing m k = (r + 1) * ringSpacing m k := by ring
    rw [hsum]
    have hlt : (r + 1) * ringSpacing m k < m := by
      calc (r + 1) * ringSpacing m k
          < ringDelta m k * ringSpacing m k :=
            Nat.mul_lt_mul_of_pos_right hlast (ringSpacing_pos hm)
        _ = m := by rw [mul_comm, ringSpacing_mul_delta]
    exact Nat.mod_eq_of_lt hlt
  · have heq : r + 1 = ringDelta m k := by omega
    rw [heq, Nat.mod_self]
    simp only [ringInitPos, zero_mul, Nat.zero_mod]
    have hsum : r * ringSpacing m k + ringSpacing m k = m := by
      calc r * ringSpacing m k + ringSpacing m k
          = (r + 1) * ringSpacing m k := by ring
        _ = ringDelta m k * ringSpacing m k := by rw [heq]
        _ = m := by rw [mul_comm, ringSpacing_mul_delta]
    rw [hsum, Nat.mod_self]

/-- Counterexample to the published spacing `δ` at `(m = 4, k = 4, δ = 4)`: groups `P_0` and
`P_1` (indeed all four groups) collide at physical register `0`. -/
theorem ringBuggyPos_collision_4_4 :
    ringBuggyPos 4 4 0 = ringBuggyPos 4 4 1 := by
  decide

/-- Counterexample to the published spacing `δ` at `(m = 6, k = 3, δ = 3)`: groups `P_0` and
`P_2` collide at physical register `0`. -/
theorem ringBuggyPos_collision_6_3 :
    ringBuggyPos 6 3 0 = ringBuggyPos 6 3 2 := by
  decide

/-- Counterexample to cyclic symmetry of the published spacing `δ` at `(m = 6, k = 4, δ = 2)`:
stepping clockwise by `δ = 2` from `P_1` lands on `4 ≠ 0 = ringBuggyPos 6 4 0`. -/
theorem ringBuggyPos_asymmetry_6_4 :
    (ringBuggyPos 6 4 1 + ringDelta 6 4) % 6 ≠ ringBuggyPos 6 4 0 := by
  decide

/-! ## Section 2: Cyclic Register and Process Permutations -/

/-- Clockwise rotation by `ringSpacing m k = m / gcd(m, k)` on the `m`-register ring. -/
def ringShiftPerm {m : ℕ} (hm : 0 < m) (k : ℕ) : Equiv.Perm (Fin m) where
  toFun x := ⟨(x.val + ringSpacing m k) % m, Nat.mod_lt _ hm⟩
  invFun x := ⟨(x.val + (m - ringSpacing m k)) % m, Nat.mod_lt _ hm⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    have hs : ringSpacing m k ≤ m := ringSpacing_le m k
    have hx : x.val < m := x.isLt
    rw [Nat.mod_add_mod]
    have hsum : x.val + ringSpacing m k + (m - ringSpacing m k) = x.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv x := by
    apply Fin.ext
    dsimp only
    have hs : ringSpacing m k ≤ m := ringSpacing_le m k
    have hx : x.val < m := x.isLt
    rw [Nat.mod_add_mod]
    have hsum : x.val + (m - ringSpacing m k) + ringSpacing m k = x.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- Explicit modular formula for iterating `ringShiftPerm` `r` times. -/
theorem ringShiftPerm_pow_val {m : ℕ} (hm : 0 < m) (k r : ℕ) (x : Fin m) :
    ((ringShiftPerm hm k ^ r) x).val = (x.val + r * ringSpacing m k) % m := by
  induction r with
  | zero =>
      simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((ringShiftPerm hm k ^ r) x).val + ringSpacing m k) % m = _
      rw [ih, Nat.mod_add_mod]
      congr 1
      ring

/-- Rotating `δ = gcd(m, k)` times by `m / δ` returns every register to itself. -/
theorem ringShiftPerm_pow_delta {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ringShiftPerm hm k ^ ringDelta m k = 1 := by
  ext x
  change ((ringShiftPerm hm k ^ ringDelta m k) x).val = x.val
  rw [ringShiftPerm_pow_val]
  have hmul : ringDelta m k * ringSpacing m k = m := by
    rw [mul_comm, ringSpacing_mul_delta]
  rw [hmul, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- The first `δ` iterates `(ringShiftPerm ^ r) x` (`0 ≤ r < δ`) of any register `x` are
pairwise distinct physical registers. -/
theorem ringShiftPerm_orbit_injective {m : ℕ} (hm : 0 < m) {k r₁ r₂ : ℕ}
    (hr₁ : r₁ < ringDelta m k) (hr₂ : r₂ < ringDelta m k) (x : Fin m)
    (heq : (ringShiftPerm hm k ^ r₁) x = (ringShiftPerm hm k ^ r₂) x) : r₁ = r₂ := by
  have hv : (x.val + r₁ * ringSpacing m k) % m = (x.val + r₂ * ringSpacing m k) % m := by
    have h := congrArg Fin.val heq
    rwa [ringShiftPerm_pow_val, ringShiftPerm_pow_val] at h
  have hs_pos : 0 < ringSpacing m k := ringSpacing_pos hm
  have hmd : ringDelta m k * ringSpacing m k = m := by
    rw [mul_comm, ringSpacing_mul_delta]
  have aux : ∀ a b : ℕ, a ≤ b → b < ringDelta m k →
      (x.val + a * ringSpacing m k) % m = (x.val + b * ringSpacing m k) % m → a = b := by
    intro a b hab hb he
    have hdiff_lt : (b - a) * ringSpacing m k < m := by
      have hba : b - a < ringDelta m k := by omega
      calc (b - a) * ringSpacing m k
          < ringDelta m k * ringSpacing m k := Nat.mul_lt_mul_of_pos_right hba hs_pos
        _ = m := hmd
    have hsplit : x.val + b * ringSpacing m k =
        (x.val + a * ringSpacing m k) + (b - a) * ringSpacing m k := by
      have h1 : b * ringSpacing m k = a * ringSpacing m k + (b - a) * ringSpacing m k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hab]
      omega
    rw [hsplit] at he
    have hmod0 : ((b - a) * ringSpacing m k) % m = 0 := by
      set u := (x.val + a * ringSpacing m k) % m
      set v := ((b - a) * ringSpacing m k) % m
      have hsub : u = (u + v) % m := by
        dsimp only [u, v]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        exact he
      have hlt1 : u < m := Nat.mod_lt _ hm
      have hlt2 : v < m := Nat.mod_lt _ hm
      by_cases hsum : u + v < m
      · rw [Nat.mod_eq_of_lt hsum] at hsub
        omega
      · have hwrap : (u + v) % m = u + v - m := by
          have h1 : u + v - m < m := by omega
          have h2 : u + v = m + (u + v - m) := by omega
          conv_lhs => rw [h2]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt h1]
        rw [hwrap] at hsub
        omega
    rw [Nat.mod_eq_of_lt hdiff_lt] at hmod0
    have hba0 : b - a = 0 := by
      rcases Nat.mul_eq_zero.mp hmod0 with h0 | h0
      · exact h0
      · omega
    omega
  rcases le_total r₁ r₂ with hle | hle
  · exact aux r₁ r₂ hle hr₂ hv
  · exact (aux r₂ r₁ hle hr₁ hv.symm).symm

/-- Helper: `(t * δ + r) / δ = t + r / δ` for `0 < δ`. -/
private theorem mul_add_div_right {t δ r : ℕ} (hd : 0 < δ) :
    (t * δ + r) / δ = t + r / δ := by
  rw [mul_comm t δ, Nat.mul_add_div hd]

/-- Helper: `(t * δ + r) % δ = r % δ`. -/
private theorem mul_add_mod_right (t δ r : ℕ) : (t * δ + r) % δ = r % δ := by
  rw [mul_comm t δ, Nat.mul_add_mod]

/-- Helper: `(a / δ) * δ + a % δ = a`. -/
private theorem div_mul_add_mod (a δ : ℕ) : (a / δ) * δ + a % δ = a := by
  rw [mul_comm]
  exact Nat.div_add_mod a δ

/-- Helper bound: if `i < k`, then `(i / δ) * δ + r' < k` whenever `r' < δ` and `δ = gcd(m, k)`. -/
private theorem block_add_lt_k {m k i r' : ℕ} (hm : 0 < m) (hi : i < k)
    (hr' : r' < ringDelta m k) :
    (i / ringDelta m k) * ringDelta m k + r' < k := by
  have hd : 0 < ringDelta m k := ringDelta_pos hm
  have hqk : (k / ringDelta m k) * ringDelta m k = k := quotient_mul_delta m k
  have hdiv_lt : i / ringDelta m k < k / ringDelta m k := by
    by_contra hge
    have hle : k / ringDelta m k ≤ i / ringDelta m k := by omega
    have h1 : k ≤ (i / ringDelta m k) * ringDelta m k := by
      calc k = (k / ringDelta m k) * ringDelta m k := hqk.symm
        _ ≤ (i / ringDelta m k) * ringDelta m k := Nat.mul_le_mul_right _ hle
    have h2 : (i / ringDelta m k) * ringDelta m k ≤ i := Nat.div_mul_le_self i _
    omega
  have hstep : (i / ringDelta m k + 1) * ringDelta m k ≤ k := by
    calc (i / ringDelta m k + 1) * ringDelta m k
        ≤ (k / ringDelta m k) * ringDelta m k := Nat.mul_le_mul_right _ (by omega)
      _ = k := hqk
  have hexp : (i / ringDelta m k) * ringDelta m k + ringDelta m k =
      (i / ringDelta m k + 1) * ringDelta m k := by ring
  omega

/-- Cyclic process permutation `σ_proc : Equiv.Perm (Fin n)` shifting `P_r ↦ P_{(r+1) mod δ}`
within each lock-step cohort `Q_t = {t·δ, ..., t·δ + δ - 1}` (`0 ≤ t < k / δ`) and fixing all
non-participating processes `i ≥ k`. -/
def ringProcPerm {n m k : ℕ} (hm : 0 < m) (hkn : k ≤ n) : Equiv.Perm (Fin n) where
  toFun p :=
    if hp : p.val < k then
      ⟨(p.val / ringDelta m k) * ringDelta m k + (p.val % ringDelta m k + 1) % ringDelta m k,
        lt_of_lt_of_le (block_add_lt_k hm hp (Nat.mod_lt _ (ringDelta_pos hm))) hkn⟩
    else p
  invFun p :=
    if hp : p.val < k then
      ⟨(p.val / ringDelta m k) * ringDelta m k +
          (p.val % ringDelta m k + (ringDelta m k - 1)) % ringDelta m k,
        lt_of_lt_of_le (block_add_lt_k hm hp (Nat.mod_lt _ (ringDelta_pos hm))) hkn⟩
    else p
  left_inv p := by
    apply Fin.ext
    dsimp only
    have hd : 0 < ringDelta m k := ringDelta_pos hm
    by_cases hp : p.val < k
    · have hlt' : (p.val / ringDelta m k) * ringDelta m k +
          (p.val % ringDelta m k + 1) % ringDelta m k < k :=
        block_add_lt_k hm hp (Nat.mod_lt _ hd)
      simp only [hp, hlt', dite_true]
      set δ := ringDelta m k
      set t := p.val / δ
      set r := p.val % δ
      have hr : r < δ := Nat.mod_lt _ hd
      have hdiv : (t * δ + (r + 1) % δ) / δ = t := by
        rw [mul_add_div_right hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
      have hmod : (t * δ + (r + 1) % δ) % δ = (r + 1) % δ := by
        rw [mul_add_mod_right, Nat.mod_mod]
      rw [hdiv, hmod, Nat.mod_add_mod]
      have hback : (r + 1 + (δ - 1)) % δ = r := by
        have hsum : r + 1 + (δ - 1) = r + δ := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rw [hback]
      exact div_mul_add_mod p.val δ
    · simp [hp]
  right_inv p := by
    apply Fin.ext
    dsimp only
    have hd : 0 < ringDelta m k := ringDelta_pos hm
    by_cases hp : p.val < k
    · have hlt' : (p.val / ringDelta m k) * ringDelta m k +
          (p.val % ringDelta m k + (ringDelta m k - 1)) % ringDelta m k < k :=
        block_add_lt_k hm hp (Nat.mod_lt _ hd)
      simp only [hp, hlt', dite_true]
      set δ := ringDelta m k
      set t := p.val / δ
      set r := p.val % δ
      have hr : r < δ := Nat.mod_lt _ hd
      have hdiv : (t * δ + (r + (δ - 1)) % δ) / δ = t := by
        rw [mul_add_div_right hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
      have hmod : (t * δ + (r + (δ - 1)) % δ) % δ = (r + (δ - 1)) % δ := by
        rw [mul_add_mod_right, Nat.mod_mod]
      rw [hdiv, hmod, Nat.mod_add_mod]
      have hback : (r + (δ - 1) + 1) % δ = r := by
        have hsum : r + (δ - 1) + 1 = r + δ := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rw [hback]
      exact div_mul_add_mod p.val δ
    · simp [hp]

/-- `ringProcPerm` maps participating indices `< k` to participating indices `< k`. -/
theorem ringProcPerm_lt_k {n m k : ℕ} (hm : 0 < m) (hkn : k ≤ n) {p : Fin n} (hp : p.val < k) :
    (ringProcPerm hm hkn p).val < k := by
  simp only [ringProcPerm, Equiv.coe_fn_mk, hp, dite_true]
  exact block_add_lt_k hm hp (Nat.mod_lt _ (ringDelta_pos hm))

/-- Explicit modular formula for iterating `ringProcPerm` `a` times on a participating process
`p` with `p.val < k`. -/
theorem ringProcPerm_pow_val {n m k : ℕ} (hm : 0 < m) (hkn : k ≤ n) (a : ℕ)
    {p : Fin n} (hp : p.val < k) :
    ((ringProcPerm hm hkn ^ a) p).val =
      (p.val / ringDelta m k) * ringDelta m k + (p.val % ringDelta m k + a) % ringDelta m k := by
  have hd : 0 < ringDelta m k := ringDelta_pos hm
  induction a with
  | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_mod]
      exact (div_mul_add_mod p.val (ringDelta m k)).symm
  | succ a ih =>
      have hlt_a : ((ringProcPerm hm hkn ^ a) p).val < k := by
        rw [ih]
        exact block_add_lt_k hm hp (Nat.mod_lt _ hd)
      have hstep_val : ∀ q : Fin n, q.val < k →
          (ringProcPerm hm hkn q).val =
            (q.val / ringDelta m k) * ringDelta m k +
              (q.val % ringDelta m k + 1) % ringDelta m k := by
        intro q hq
        simp only [ringProcPerm, Equiv.coe_fn_mk, hq, dite_true]
      rw [pow_succ', Equiv.Perm.mul_apply, hstep_val _ hlt_a, ih]
      set δ := ringDelta m k
      set t := p.val / δ
      set r := p.val % δ
      have hdiv : (t * δ + (r + a) % δ) / δ = t := by
        rw [mul_add_div_right hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
      have hmod : (t * δ + (r + a) % δ) % δ = (r + a) % δ := by
        rw [mul_add_mod_right, Nat.mod_mod]
      rw [hdiv, hmod, Nat.mod_add_mod, Nat.add_assoc]

/-- On a cohort base process `t * δ`, iterating `ringProcPerm` `r` times (`r < δ`) hits
process `t * δ + r`. -/
theorem ringProcPerm_pow_cohort {n m k t r : ℕ} (hm : 0 < m) (hkn : k ≤ n)
    (ht : t < k / ringDelta m k) (hr : r < ringDelta m k)
    (h0 : t * ringDelta m k < n) (hrn : t * ringDelta m k + r < n) :
    (ringProcPerm hm hkn ^ r) ⟨t * ringDelta m k, h0⟩ = ⟨t * ringDelta m k + r, hrn⟩ := by
  apply Fin.ext
  have hd : 0 < ringDelta m k := ringDelta_pos hm
  have hbase_k : t * ringDelta m k < k := by
    have hqk := quotient_mul_delta m k
    calc t * ringDelta m k
        < (k / ringDelta m k) * ringDelta m k := Nat.mul_lt_mul_of_pos_right ht hd
      _ = k := hqk
  rw [ringProcPerm_pow_val hm hkn r hbase_k]
  simp only [Nat.mul_div_cancel _ hd, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hr]

/-- Iterating `ringProcPerm` `δ = gcd(m, k)` times yields the identity permutation on `Fin n`. -/
theorem ringProcPerm_pow_delta {n m k : ℕ} (hm : 0 < m) (hkn : k ≤ n) :
    ringProcPerm hm hkn ^ ringDelta m k = 1 := by
  ext p
  change ((ringProcPerm hm hkn ^ ringDelta m k) p).val = p.val
  by_cases hp : p.val < k
  · rw [ringProcPerm_pow_val hm hkn (ringDelta m k) hp]
    rw [Nat.add_mod_right, Nat.mod_mod]
    exact div_mul_add_mod p.val (ringDelta m k)
  · have hfix : ∀ a : ℕ, (ringProcPerm hm hkn ^ a) p = p := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          simp [ringProcPerm, hp]
    rw [hfix]

/-- Static adversarial memory permutations for the ring lock-step adversary: process `p ∈ P_r`
(`r = p % δ`) accesses local register `x` at physical ring position `(x + r * (m / δ)) % m`. -/
def ringMemPerms {n m : ℕ} (hm : 0 < m) (k : ℕ) : MemPerms n m :=
  fun p => ringShiftPerm hm k ^ (p.val % ringDelta m k)

/-- Equivariance of `ringMemPerms` under `ringProcPerm`: shifting process `p` by `σ_proc`
shifts its accessed physical register clockwise by `σ_reg`. -/
theorem ringMemPerms_ringProcPerm {n m k : ℕ} (hm : 0 < m) (hkn : k ≤ n)
    {p : Fin n} (hp : p.val < k) (x : Fin m) :
    ringMemPerms hm k (ringProcPerm hm hkn p) x =
      ringShiftPerm hm k (ringMemPerms hm k p x) := by
  unfold ringMemPerms
  have hd : 0 < ringDelta m k := ringDelta_pos hm
  have hmod : (ringProcPerm hm hkn p).val % ringDelta m k =
      (p.val % ringDelta m k + 1) % ringDelta m k := by
    simp only [ringProcPerm, Equiv.coe_fn_mk, hp, dite_true]
    rw [mul_add_mod_right, Nat.mod_mod]
  rw [hmod]
  set r := p.val % ringDelta m k
  have hr : r < ringDelta m k := Nat.mod_lt _ hd
  by_cases hlt : r + 1 < ringDelta m k
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
  · have heq : r + 1 = ringDelta m k := by omega
    rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
    have hback : ringShiftPerm hm k ((ringShiftPerm hm k ^ r) x) =
        ((ringShiftPerm hm k ^ (r + 1)) x) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hback, heq, ringShiftPerm_pow_delta hm k, Equiv.Perm.coe_one, id_eq]

/-! ## Section 3: Unified Ring Lock-Step Symmetry Invariant and Divisibility Theorem -/

/-- The participating prefix subset `{p : Fin n | p.val < k}` of cardinality `k`. -/
def partPrefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => p.val < k)

/-- `partPrefixSet n k` is nonempty whenever `0 < k ≤ n`. -/
theorem partPrefixSet_nonempty {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (partPrefixSet n k).Nonempty :=
  ⟨⟨0, by omega⟩, by simp [partPrefixSet, hk]⟩

/-- When `k = n`, `partPrefixSet n n = Finset.univ`. -/
theorem partPrefixSet_eq_univ (n : ℕ) : partPrefixSet n n = Finset.univ := by
  ext p
  simp [partPrefixSet]

/-- Fair lock-step round-robin schedule `p_0, p_1, ..., p_{k - 1}, p_0, ...` over the first `k`
processes. -/
def ringLockstepSched {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (t : ℕ) : Fin n :=
  ⟨t % k, lt_of_lt_of_le (Nat.mod_lt t hk) hkn⟩

/-- The periodic lock-step schedule `ringLockstepSched` is fair on `partPrefixSet n k`. -/
theorem ringLockstepSched_fair {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    IsFairSchedule (partPrefixSet n k) (ringLockstepSched hk hkn) := by
  constructor
  · intro t
    simp [partPrefixSet, ringLockstepSched, Nat.mod_lt t hk]
  · intro p hp t₀
    have hpk : p.val < k := (Finset.mem_filter.mp hp).2
    refine ⟨(t₀ / k + 1) * k + p.val, ?_, ?_⟩
    · have h1 : t₀ < (t₀ / k + 1) * k := by
        have hdm := Nat.div_add_mod t₀ k
        have hm := Nat.mod_lt t₀ hk
        have hexp : (t₀ / k + 1) * k = k * (t₀ / k) + k := by ring
        omega
      omega
    · apply Fin.ext
      simp only [ringLockstepSched]
      rw [mul_add_mod_right, Nat.mod_eq_of_lt hpk]

/-- Ring symmetry invariant: at any cohort boundary, process states across each `Q_t` and
physical register values around the ring are equivariant under `(σ_proc, σ_reg)`. -/
def RingSymInv {n m k : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (hm : 0 < m) (hkn : k ≤ n) (cfg : SysCfg n m S V) : Prop :=
  (∀ p : Fin n, p.val < k →
    cfg.proc (ringProcPerm hm hkn p) = A.relabelS (ringProcPerm hm hkn) (cfg.proc p)) ∧
  (∀ x : Fin m,
    cfg.mem (ringShiftPerm hm k x) = A.relabelV (ringProcPerm hm hkn) (cfg.mem x))

/-- Iterated process equivariance derived from `RingSymInv`. -/
theorem RingSymInv.proc_pow {n m k : ℕ} {S V : Type} {A : SymRMWAlgo n m S V}
    {hm : 0 < m} {hkn : k ≤ n} {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg)
    (a : ℕ) {p : Fin n} (hp : p.val < k) :
    cfg.proc ((ringProcPerm hm hkn ^ a) p) =
      A.relabelS (ringProcPerm hm hkn ^ a) (cfg.proc p) := by
  induction a with
  | zero =>
      simp [A.relabelS_one]
  | succ a ih =>
      have hlt_a : ((ringProcPerm hm hkn ^ a) p).val < k := by
        rw [ringProcPerm_pow_val hm hkn a hp]
        exact block_add_lt_k hm hp (Nat.mod_lt _ (ringDelta_pos hm))
      rw [pow_succ', Equiv.Perm.mul_apply, hinv.1 _ hlt_a, ih, ← A.relabelS_mul]

/-- Iterated memory equivariance derived from `RingSymInv`. -/
theorem RingSymInv.mem_pow {n m k : ℕ} {S V : Type} {A : SymRMWAlgo n m S V}
    {hm : 0 < m} {hkn : k ≤ n} {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg)
    (a : ℕ) (x : Fin m) :
    cfg.mem ((ringShiftPerm hm k ^ a) x) =
      A.relabelV (ringProcPerm hm hkn ^ a) (cfg.mem x) := by
  induction a with
  | zero =>
      simp [A.relabelV_one]
  | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hinv.2, ih, ← A.relabelV_mul, ← pow_succ']

/-- Under `RingSymInv`, every process in cohort `Q_t` has the exact same election decision as
the cohort representative `p_{t·δ}`. -/
theorem RingSymInv.decision_eq_cohort {n m k t r : ℕ} {S V : Type} {A : SymRMWAlgo n m S V}
    {hm : 0 < m} {hkn : k ≤ n} {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg)
    (ht : t < k / ringDelta m k) (hr : r < ringDelta m k)
    (h0 : t * ringDelta m k < n) (hrn : t * ringDelta m k + r < n) :
    A.decision (cfg.proc ⟨t * ringDelta m k + r, hrn⟩) =
      A.decision (cfg.proc ⟨t * ringDelta m k, h0⟩) := by
  have hd : 0 < ringDelta m k := ringDelta_pos hm
  have hbase_k : t * ringDelta m k < k := by
    have hqk := quotient_mul_delta m k
    calc t * ringDelta m k
        < (k / ringDelta m k) * ringDelta m k := Nat.mul_lt_mul_of_pos_right ht hd
      _ = k := hqk
  rw [← ringProcPerm_pow_cohort hm hkn ht hr h0 hrn]
  rw [hinv.proc_pow r hbase_k, A.decision_relabel]

/-- The initial configuration `initSymCfg A` satisfies `RingSymInv`. -/
theorem ringSymInv_init {n m k : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (hm : 0 < m) (hkn : k ≤ n) :
    RingSymInv A hm hkn (initSymCfg A) := by
  constructor
  · intro p _
    exact (A.initState_equiv (ringProcPerm hm hkn) p).symm
  · intro x
    exact (A.initVal_inv (ringProcPerm hm hkn)).symm

/-- Run the first `j` processes (`0 ≤ j ≤ δ`) of cohort `Q_t` in lock-step order. -/
def runQWave {n m k : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (hm : 0 < m) (hkn : k ≤ n) (t : ℕ) (ht : t < k / ringDelta m k)
    (cfg : SysCfg n m S V) : ∀ j : ℕ, j ≤ ringDelta m k → SysCfg n m S V
  | 0, _ => cfg
  | j + 1, hj =>
      have hidx_k : t * ringDelta m k + j < k := by
        have hqk := quotient_mul_delta m k
        have h1 : (t + 1) * ringDelta m k ≤ k := by
          calc (t + 1) * ringDelta m k
              ≤ (k / ringDelta m k) * ringDelta m k := Nat.mul_le_mul_right _ (by omega)
            _ = k := hqk
        have h2 : t * ringDelta m k + ringDelta m k = (t + 1) * ringDelta m k := by ring
        omega
      stepSymCfg A (ringMemPerms hm k) (runQWave A hm hkn t ht cfg j (by omega))
        ⟨t * ringDelta m k + j, lt_of_lt_of_le hidx_k hkn⟩

/-- Helper lemma: updating every process in `Q_t` equivariantly preserves `RingSymInv` on
processes. -/
private theorem ringSymInv_proc_after_Q {n m k t : ℕ} {S V : Type} {A : SymRMWAlgo n m S V}
    {hm : 0 < m} {hkn : k ≤ n} {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg)
    (ht : t < k / ringDelta m k) (h0 : t * ringDelta m k < n) (next₀ : S)
    (proc' : Fin n → S)
    (hQ : ∀ r : ℕ, (hr : r < ringDelta m k) →
      proc' ((ringProcPerm hm hkn ^ r) ⟨t * ringDelta m k, h0⟩) =
        A.relabelS (ringProcPerm hm hkn ^ r) next₀)
    (hOut : ∀ p : Fin n, p.val / ringDelta m k ≠ t → proc' p = cfg.proc p) :
    ∀ p : Fin n, p.val < k →
      proc' (ringProcPerm hm hkn p) = A.relabelS (ringProcPerm hm hkn) (proc' p) := by
  intro p hp
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  set σp := ringProcPerm hm hkn
  by_cases hdiv : p.val / δ = t
  · set r := p.val % δ
    have hr : r < δ := Nat.mod_lt _ hd
    have hp_val : p.val = t * δ + r := by
      have hdm := div_mul_add_mod p.val δ
      rw [hdiv] at hdm
      exact hdm.symm
    have hp_n : t * δ + r < n := by
      rw [← hp_val]
      exact p.isLt
    have hp_eq : p = (σp ^ r) ⟨t * δ, h0⟩ := by
      rw [ringProcPerm_pow_cohort hm hkn ht hr h0 hp_n]
      exact Fin.ext hp_val
    rw [hp_eq, hQ r hr]
    by_cases hlt : r + 1 < δ
    · have hstep : σp ((σp ^ r) ⟨t * δ, h0⟩) = (σp ^ (r + 1)) ⟨t * δ, h0⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep, hQ (r + 1) hlt, pow_succ', A.relabelS_mul]
    · have heq : r + 1 = δ := by omega
      have hstep : σp ((σp ^ r) ⟨t * δ, h0⟩) = (σp ^ 0) ⟨t * δ, h0⟩ := by
        have h1 : σp ((σp ^ r) ⟨t * δ, h0⟩) = (σp ^ (r + 1)) ⟨t * δ, h0⟩ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, heq, ringProcPerm_pow_delta hm hkn, pow_zero]
      rw [hstep, hQ 0 hd, ← A.relabelS_mul, ← pow_succ', heq,
        ringProcPerm_pow_delta hm hkn, pow_zero]
  · have hdiv' : (σp p).val / δ ≠ t := by
      simp only [σp, ringProcPerm, Equiv.coe_fn_mk, hp, dite_true]
      rw [mul_add_div_right hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), add_zero]
      exact hdiv
    rw [hOut (σp p) hdiv', hOut p hdiv, hinv.1 p hp]

/-- Helper lemma: updating the entire `σ_reg`-orbit of `x₀` equivariantly preserves `RingSymInv`
on memory. -/
private theorem ringSymInv_mem_after_Q {n m k : ℕ} {S V : Type} {A : SymRMWAlgo n m S V}
    {hm : 0 < m} {hkn : k ≤ n} {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg)
    (x₀ : Fin m) (newVal₀ : V) (mem' : Fin m → V)
    (hOrb : ∀ r : ℕ, r < ringDelta m k →
      mem' ((ringShiftPerm hm k ^ r) x₀) = A.relabelV (ringProcPerm hm hkn ^ r) newVal₀)
    (hOut : ∀ x : Fin m, (∀ r < ringDelta m k, x ≠ (ringShiftPerm hm k ^ r) x₀) →
      mem' x = cfg.mem x) :
    ∀ x : Fin m, mem' (ringShiftPerm hm k x) = A.relabelV (ringProcPerm hm hkn) (mem' x) := by
  intro x
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  set σr := ringShiftPerm hm k
  set σp := ringProcPerm hm hkn
  by_cases hx : ∃ r < δ, x = (σr ^ r) x₀
  · obtain ⟨r, hr, rfl⟩ := hx
    rw [hOrb r hr]
    by_cases hlt : r + 1 < δ
    · have hstep : σr ((σr ^ r) x₀) = (σr ^ (r + 1)) x₀ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep, hOrb (r + 1) hlt, pow_succ', A.relabelV_mul]
    · have heq : r + 1 = δ := by omega
      have hstep : σr ((σr ^ r) x₀) = (σr ^ 0) x₀ := by
        have h1 : σr ((σr ^ r) x₀) = (σr ^ (r + 1)) x₀ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, heq, ringShiftPerm_pow_delta hm k, pow_zero]
      rw [hstep, hOrb 0 hd, ← A.relabelV_mul, ← pow_succ', heq,
        ringProcPerm_pow_delta hm hkn, pow_zero]
  · have hnotx : ∀ r < δ, x ≠ (σr ^ r) x₀ := by
      intro r hr hEq
      exact hx ⟨r, hr, hEq⟩
    have hnot_sx : ∀ r < δ, σr x ≠ (σr ^ r) x₀ := by
      intro r hr hEq
      by_cases hr0 : r = 0
      · subst hr0
        have hstep : σr ((σr ^ (δ - 1)) x₀) = x₀ := by
          have h1 : σr ((σr ^ (δ - 1)) x₀) = (σr ^ ((δ - 1) + 1)) x₀ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : (δ - 1) + 1 = δ := by omega
          rw [h1, h2, ringShiftPerm_pow_delta hm k, Equiv.Perm.coe_one, id_eq]
        have hx' : x = (σr ^ (δ - 1)) x₀ := σr.injective (by simpa [hstep] using hEq)
        exact hnotx (δ - 1) (by omega) hx'
      · have hstep : σr ((σr ^ (r - 1)) x₀) = (σr ^ r) x₀ := by
          have h1 : σr ((σr ^ (r - 1)) x₀) = (σr ^ ((r - 1) + 1)) x₀ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          have h2 : (r - 1) + 1 = r := by omega
          rw [h1, h2]
        have hx' : x = (σr ^ (r - 1)) x₀ := σr.injective (hEq.trans hstep.symm)
        exact hnotx (r - 1) (by omega) hx'
    rw [hOut (σr x) hnot_sx, hOut x hnotx, hinv.2 x]

/-- **Core Cohort-Wave Preservation Theorem:** Executing all `δ = gcd(m, k)` processes in
cohort `Q_t` in lock-step order preserves `RingSymInv`. -/
theorem ringSymInv_runQWave {n m k t : ℕ} {S V : Type} [DecidableEq V] (A : SymRMWAlgo n m S V)
    (hm : 0 < m) (hkn : k ≤ n) (ht : t < k / ringDelta m k) {cfg : SysCfg n m S V}
    (hinv : RingSymInv A hm hkn cfg) :
    RingSymInv A hm hkn (runQWave A hm hkn t ht cfg (ringDelta m k) (le_refl _)) := by
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  set σp := ringProcPerm hm hkn
  set σr := ringShiftPerm hm k
  have hbase_k : t * δ < k := by
    have hqk := quotient_mul_delta m k
    calc t * δ < (k / δ) * δ := Nat.mul_lt_mul_of_pos_right ht hd
      _ = k := hqk
  have h0 : t * δ < n := lt_of_lt_of_le hbase_k hkn
  let p₀ : Fin n := ⟨t * δ, h0⟩
  cases hact : A.step (cfg.proc p₀) with
  | done res =>
      have hunch : ∀ (j : ℕ) (hj : j ≤ δ), runQWave A hm hkn t ht cfg j hj = cfg := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
            simp only [runQWave]
            rw [ih (by omega)]
            have hj_k : t * δ + j < k := by
              have hqk := quotient_mul_delta m k
              have h1 : (t + 1) * δ ≤ k := by
                calc (t + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
                  _ = k := hqk
              have h2 : t * δ + δ = (t + 1) * δ := by ring
              omega
            have hj_n : t * δ + j < n := lt_of_lt_of_le hj_k hkn
            have hjp : (⟨t * δ + j, hj_n⟩ : Fin n) = (σp ^ j) p₀ :=
              (ringProcPerm_pow_cohort hm hkn ht (by omega) h0 hj_n).symm
            unfold stepSymCfg
            rw [hjp, hinv.proc_pow j hbase_k, A.step_equiv, hact]
            rfl
      rw [hunch δ (le_refl _)]
      exact hinv
  | localStep next₀ =>
      have hpartial : ∀ (j : ℕ) (hj : j ≤ δ),
          let c := runQWave A hm hkn t ht cfg j hj
          c.mem = cfg.mem ∧
          (∀ r : ℕ, (hr : r < j) →
            c.proc ((σp ^ r) p₀) = A.relabelS (σp ^ r) next₀) ∧
          (∀ p : Fin n, (∀ r < j, p ≠ (σp ^ r) p₀) → c.proc p = cfg.proc p) := by
        intro j hj
        induction j with
        | zero =>
            refine ⟨rfl, fun r hr => by omega, fun p _ => rfl⟩
        | succ j ih =>
            obtain ⟨hmem_j, hdone_j, hrest_j⟩ := ih (by omega)
            have hjp_lt : j < δ := by omega
            have hjp_k : t * δ + j < k := by
              have hqk := quotient_mul_delta m k
              have h1 : (t + 1) * δ ≤ k := by
                calc (t + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
                  _ = k := hqk
              have h2 : t * δ + δ = (t + 1) * δ := by ring
              omega
            have hjp_n : t * δ + j < n := lt_of_lt_of_le hjp_k hkn
            let pj : Fin n := ⟨t * δ + j, hjp_n⟩
            have hpj_eq : pj = (σp ^ j) p₀ :=
              (ringProcPerm_pow_cohort hm hkn ht hjp_lt h0 hjp_n).symm
            have hpj_fresh : ∀ r < j, pj ≠ (σp ^ r) p₀ := by
              intro r hr hEq
              have hval := congrArg Fin.val hEq
              have hr_n : t * δ + r < n := by omega
              have hco := congrArg Fin.val
                (ringProcPerm_pow_cohort hm hkn ht (by omega : r < ringDelta m k) h0 hr_n)
              change t * δ + j = ((ringProcPerm hm hkn ^ r) ⟨t * δ, h0⟩).val at hval
              change ((ringProcPerm hm hkn ^ r) ⟨t * δ, h0⟩).val = t * δ + r at hco
              rw [hco] at hval
              omega
            have hstate_pj : (runQWave A hm hkn t ht cfg j (by omega)).proc pj =
                A.relabelS (σp ^ j) (cfg.proc p₀) := by
              rw [hrest_j pj hpj_fresh, hpj_eq, hinv.proc_pow j hbase_k]
            have hstep_pj : A.step ((runQWave A hm hkn t ht cfg j (by omega)).proc pj) =
                .localStep (A.relabelS (σp ^ j) next₀) := by
              rw [hstate_pj, A.step_equiv, hact]
              rfl
            have hcfg_eq : runQWave A hm hkn t ht cfg (j + 1) hj =
                ⟨(runQWave A hm hkn t ht cfg j (by omega)).mem,
                  Function.update (runQWave A hm hkn t ht cfg j (by omega)).proc pj
                    (A.relabelS (σp ^ j) next₀)⟩ := by
              simp only [runQWave, stepSymCfg]
              change match A.step ((runQWave A hm hkn t ht cfg j (by omega)).proc pj) with
                | _ => _ = _
              rw [hstep_pj]
            dsimp only
            rw [hcfg_eq]
            refine ⟨hmem_j, ?_, ?_⟩
            · intro r hr
              dsimp only
              by_cases hrj : r = j
              · subst hrj
                rw [← hpj_eq, Function.update_self]
              · have hne : (σp ^ r) p₀ ≠ pj := fun hEq => hpj_fresh r (by omega) hEq.symm
                rw [Function.update_of_ne hne, hdone_j r (by omega)]
            · intro p hp
              dsimp only
              have hne : p ≠ pj := by
                rw [hpj_eq]
                exact hp j (Nat.lt_succ_self j)
              rw [Function.update_of_ne hne, hrest_j p (fun r hr => hp r (by omega))]
      obtain ⟨hmem_d, hdone_d, hrest_d⟩ := hpartial δ (le_refl _)
      refine ⟨ringSymInv_proc_after_Q hinv ht h0 next₀ _ hdone_d ?_, ?_⟩
      · intro p hdiv
        apply hrest_d
        intro r hr hEq
        have hval := congrArg Fin.val hEq
        have hr_k : t * δ + r < k := by
          have hqk := quotient_mul_delta m k
          have h1 : (t + 1) * δ ≤ k := by
            calc (t + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
              _ = k := hqk
          have h2 : t * δ + δ = (t + 1) * δ := by ring
          omega
        rw [ringProcPerm_pow_cohort hm hkn ht hr h0 (lt_of_lt_of_le hr_k hkn)] at hval
        have hdiv' : p.val / δ = t := by
          rw [hval, mul_add_div_right hd, Nat.div_eq_of_lt hr, add_zero]
        exact hdiv hdiv'
      · intro x
        rw [hmem_d, hinv.2 x]
  | memOp reg₀ op₀ cont₀ =>
      let res₀ := applyRMW (cfg.mem reg₀) op₀
      let newVal₀ := res₀.1
      let next₀ := cont₀ res₀.2
      have hpartial : ∀ (j : ℕ) (hj : j ≤ δ),
          let c := runQWave A hm hkn t ht cfg j hj
          (∀ r : ℕ, r < j → c.mem ((σr ^ r) reg₀) = A.relabelV (σp ^ r) newVal₀) ∧
          (∀ x : Fin m, (∀ r < j, x ≠ (σr ^ r) reg₀) → c.mem x = cfg.mem x) ∧
          (∀ r : ℕ, (hr : r < j) → c.proc ((σp ^ r) p₀) = A.relabelS (σp ^ r) next₀) ∧
          (∀ p : Fin n, (∀ r < j, p ≠ (σp ^ r) p₀) → c.proc p = cfg.proc p) := by
        intro j hj
        induction j with
        | zero =>
            refine ⟨fun _ hr => by omega, fun _ _ => rfl,
              fun _ hr => by omega, fun _ _ => rfl⟩
        | succ j ih =>
            obtain ⟨hmem_done, hmem_rest, hproc_done, hproc_rest⟩ := ih (by omega)
            have hjp_lt : j < δ := by omega
            have hjp_k : t * δ + j < k := by
              have hqk := quotient_mul_delta m k
              have h1 : (t + 1) * δ ≤ k := by
                calc (t + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
                  _ = k := hqk
              have h2 : t * δ + δ = (t + 1) * δ := by ring
              omega
            have hjp_n : t * δ + j < n := lt_of_lt_of_le hjp_k hkn
            let pj : Fin n := ⟨t * δ + j, hjp_n⟩
            have hpj_eq : pj = (σp ^ j) p₀ :=
              (ringProcPerm_pow_cohort hm hkn ht hjp_lt h0 hjp_n).symm
            have hpj_fresh : ∀ r < j, pj ≠ (σp ^ r) p₀ := by
              intro r hr hEq
              have hval := congrArg Fin.val hEq
              have hr_n : t * δ + r < n := by omega
              have hco := congrArg Fin.val
                (ringProcPerm_pow_cohort hm hkn ht (by omega : r < ringDelta m k) h0 hr_n)
              change t * δ + j = ((ringProcPerm hm hkn ^ r) ⟨t * δ, h0⟩).val at hval
              change ((ringProcPerm hm hkn ^ r) ⟨t * δ, h0⟩).val = t * δ + r at hco
              rw [hco] at hval
              omega
            have hstate_pj : (runQWave A hm hkn t ht cfg j (by omega)).proc pj =
                A.relabelS (σp ^ j) (cfg.proc p₀) := by
              rw [hproc_rest pj hpj_fresh, hpj_eq, hinv.proc_pow j hbase_k]
            have hstep_pj : A.step ((runQWave A hm hkn t ht cfg j (by omega)).proc pj) =
                .memOp reg₀ (mapRMWOp (A.relabelV (σp ^ j)) op₀)
                  (fun out => A.relabelS (σp ^ j)
                    (cont₀ (mapRMWOutcome (A.relabelV (σp ^ j)⁻¹) out))) := by
              rw [hstate_pj, A.step_equiv, hact]
              rfl
            have hphys_eq : ringMemPerms hm k pj reg₀ = (σr ^ j) reg₀ := by
              unfold ringMemPerms
              have hmod : pj.val % δ = j := by
                dsimp only [pj]
                rw [mul_add_mod_right, Nat.mod_eq_of_lt hjp_lt]
              rw [hmod]
            have hphys_fresh : ∀ r < j, (σr ^ j) reg₀ ≠ (σr ^ r) reg₀ := by
              intro r hr hEq
              have hjeq := ringShiftPerm_orbit_injective hm hjp_lt (by omega) reg₀ hEq
              omega
            have hmem_at_phys : (runQWave A hm hkn t ht cfg j (by omega)).mem ((σr ^ j) reg₀) =
                A.relabelV (σp ^ j) (cfg.mem reg₀) := by
              rw [hmem_rest _ hphys_fresh, hinv.mem_pow j reg₀]
            have happly : applyRMW (A.relabelV (σp ^ j) (cfg.mem reg₀))
                (mapRMWOp (A.relabelV (σp ^ j)) op₀) =
                (A.relabelV (σp ^ j) newVal₀, mapRMWOutcome (A.relabelV (σp ^ j)) res₀.2) :=
              applyRMW_map_of_injective (A.relabelV_injective (σp ^ j)) (cfg.mem reg₀) op₀
            have hcont_eval : A.relabelS (σp ^ j)
                (cont₀ (mapRMWOutcome (A.relabelV (σp ^ j)⁻¹)
                  (mapRMWOutcome (A.relabelV (σp ^ j)) res₀.2))) =
                A.relabelS (σp ^ j) next₀ := by
              rw [← mapRMWOutcome_comp]
              have hid : (fun v => A.relabelV (σp ^ j)⁻¹ (A.relabelV (σp ^ j) v)) = id := by
                funext v
                exact A.relabelV_inv_left (σp ^ j) v
              rw [hid, mapRMWOutcome_id]
            have hcfg_eq : runQWave A hm hkn t ht cfg (j + 1) hj =
                ⟨Function.update (runQWave A hm hkn t ht cfg j (by omega)).mem ((σr ^ j) reg₀)
                    (A.relabelV (σp ^ j) newVal₀),
                  Function.update (runQWave A hm hkn t ht cfg j (by omega)).proc pj
                    (A.relabelS (σp ^ j) next₀)⟩ := by
              simp only [runQWave, stepSymCfg]
              change match A.step ((runQWave A hm hkn t ht cfg j (by omega)).proc pj) with
                | _ => _ = _
              rw [hstep_pj]
              dsimp only
              rw [hphys_eq, hmem_at_phys, happly, hcont_eval]
            dsimp only
            rw [hcfg_eq]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro r hr
              dsimp only
              by_cases hrj : r = j
              · subst hrj
                rw [Function.update_self]
              · have hne : (σr ^ r) reg₀ ≠ (σr ^ j) reg₀ :=
                  fun hEq => hphys_fresh r (by omega) hEq.symm
                rw [Function.update_of_ne hne, hmem_done r (by omega)]
            · intro x hx
              dsimp only
              have hne : x ≠ (σr ^ j) reg₀ := hx j (Nat.lt_succ_self j)
              rw [Function.update_of_ne hne, hmem_rest x (fun r hr => hx r (by omega))]
            · intro r hr
              dsimp only
              by_cases hrj : r = j
              · subst hrj
                rw [← hpj_eq, Function.update_self]
              · have hne : (σp ^ r) p₀ ≠ pj := fun hEq => hpj_fresh r (by omega) hEq.symm
                rw [Function.update_of_ne hne, hproc_done r (by omega)]
            · intro p hp
              dsimp only
              have hne : p ≠ pj := by
                rw [hpj_eq]
                exact hp j (Nat.lt_succ_self j)
              rw [Function.update_of_ne hne, hproc_rest p (fun r hr => hp r (by omega))]
      obtain ⟨hmem_done, hmem_rest, hproc_done, hproc_rest⟩ := hpartial δ (le_refl _)
      refine ⟨ringSymInv_proc_after_Q hinv ht h0 next₀ _ hproc_done ?_,
        ringSymInv_mem_after_Q hinv reg₀ newVal₀ _ hmem_done hmem_rest⟩
      intro p hdiv
      apply hproc_rest
      intro r hr hEq
      have hval := congrArg Fin.val hEq
      have hr_k : t * δ + r < k := by
        have hqk := quotient_mul_delta m k
        have h1 : (t + 1) * δ ≤ k := by
          calc (t + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
            _ = k := hqk
        have h2 : t * δ + δ = (t + 1) * δ := by ring
        omega
      rw [ringProcPerm_pow_cohort hm hkn ht hr h0 (lt_of_lt_of_le hr_k hkn)] at hval
      have hdiv' : p.val / δ = t := by
        rw [hval, mul_add_div_right hd, Nat.div_eq_of_lt hr, add_zero]
      exact hdiv hdiv'

/-- Executing `δ` consecutive steps of `ringLockstepSched` starting at `c * δ` coincides with
`runQWave` on cohort `c % (k / δ)`. -/
theorem execSym_ringLockstep_wave {n m k : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) (c : ℕ) :
    have hq : 0 < k / ringDelta m k := by
      have hqk := quotient_mul_delta m k
      by_contra h0
      have hz : k / ringDelta m k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, zero_mul] at hqk
      omega
    execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) ((c + 1) * ringDelta m k) =
      runQWave A hm hkn (c % (k / ringDelta m k)) (Nat.mod_lt c hq)
        (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) (c * ringDelta m k))
        (ringDelta m k) (le_refl _) := by
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  have hqk : (k / δ) * δ = k := quotient_mul_delta m k
  have hq : 0 < k / δ := by
    by_contra h0
    have hz : k / δ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hqk
    omega
  have haux : ∀ (j : ℕ) (hj : j ≤ δ),
      execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) (c * δ + j) =
        runQWave A hm hkn (c % (k / δ)) (Nat.mod_lt c hq)
          (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) (c * δ)) j hj := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
        have hstep_eq : c * δ + (j + 1) = (c * δ + j) + 1 := by omega
        rw [hstep_eq]
        simp only [execSym, runQWave]
        rw [ih (by omega)]
        congr 1
        apply Fin.ext
        simp only [ringLockstepSched]
        have hmod : (c * δ + j) % k = (c % (k / δ)) * δ + j := by
          have hc_eq : c = (c / (k / δ)) * (k / δ) + c % (k / δ) :=
            (div_mul_add_mod c (k / δ)).symm
          have hmul : c * δ + j = (c / (k / δ)) * k + ((c % (k / δ)) * δ + j) := by
            calc c * δ + j
                = ((c / (k / δ)) * (k / δ) + c % (k / δ)) * δ + j := by rw [← hc_eq]
              _ = (c / (k / δ)) * ((k / δ) * δ) + ((c % (k / δ)) * δ + j) := by ring
              _ = (c / (k / δ)) * k + ((c % (k / δ)) * δ + j) := by rw [hqk]
          rw [hmul, mul_add_mod_right]
          have hlt : (c % (k / δ)) * δ + j < k := by
            have hrem : c % (k / δ) < k / δ := Nat.mod_lt c hq
            have h1 : (c % (k / δ) + 1) * δ ≤ k := by
              calc (c % (k / δ) + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
                _ = k := hqk
            have h2 : (c % (k / δ)) * δ + δ = (c % (k / δ) + 1) * δ := by ring
            omega
          exact Nat.mod_eq_of_lt hlt
        exact hmod
  have heq : (c + 1) * δ = c * δ + δ := by ring
  rw [heq]
  exact haux δ (le_refl _)

/-- `RingSymInv` holds at every cohort boundary `c * gcd(m, k)` of the lock-step execution. -/
theorem ringSymInv_execSym_mul_delta {n m k : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) (c : ℕ) :
    RingSymInv A hm hkn
      (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) (c * ringDelta m k)) := by
  induction c with
  | zero =>
      simpa [execSym] using ringSymInv_init A hm hkn
  | succ c ih =>
      rw [execSym_ringLockstep_wave A hm hk hkn c]
      exact ringSymInv_runQWave A hm hkn _ ih

/-- Once all processes in `P` have terminated at step `t₀`, every later step `t ≥ t₀` leaves
their local states (and hence `electedCount`) unchanged. -/
theorem execSym_proc_stable_of_terminated {n m : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (perms : MemPerms n m) (sched : ℕ → Fin n)
    (P : Finset (Fin n)) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hterm : TerminatedOn P A.decision (execSym A perms sched t₀)) :
    ∀ p ∈ P, (execSym A perms sched t).proc p = (execSym A perms sched t₀).proc p := by
  induction t with
  | zero =>
      have h0 : t₀ = 0 := by omega
      subst h0
      intro p _
      rfl
  | succ t ih =>
      by_cases heq : t₀ = t + 1
      · subst heq
        intro p _
        rfl
      · intro p hp
        have hprev := ih (by omega) p hp
        have hsome := hterm p hp
        obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
        have hres' : A.decision ((execSym A perms sched t).proc p) = some res := by
          rw [hprev, hres]
        rw [execSym, stepSymCfg_proc_of_done A perms _ (sched t) p hres', hprev]

/-- Under `RingSymInv`, the number of elected leaders among `partPrefixSet n k` is a multiple
`a * gcd(m, k)` with `a ≤ k / gcd(m, k)`. -/
theorem ringSymInv_electedCount_mul_delta {n m k : ℕ} {S V : Type} (A : SymRMWAlgo n m S V)
    (hm : 0 < m) (hkn : k ≤ n) {cfg : SysCfg n m S V} (hinv : RingSymInv A hm hkn cfg) :
    ∃ a : ℕ, a ≤ k / ringDelta m k ∧
      electedCount (partPrefixSet n k) A.decision cfg = a * ringDelta m k := by
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  have hqk : (k / δ) * δ = k := quotient_mul_delta m k
  let baseIdx : Fin (k / δ) → Fin n := fun g =>
    ⟨g.val * δ, by
      have hlt : g.val * δ < k := by
        calc g.val * δ < (k / δ) * δ := Nat.mul_lt_mul_of_pos_right g.isLt hd
          _ = k := hqk
      exact lt_of_lt_of_le hlt hkn⟩
  let electedGroups : Finset (Fin (k / δ)) :=
    Finset.univ.filter (fun g => A.decision (cfg.proc (baseIdx g)) = some .leader)
  refine ⟨electedGroups.card, ?_, ?_⟩
  · calc electedGroups.card ≤ (Finset.univ : Finset (Fin (k / δ))).card :=
          Finset.card_filter_le _ _
      _ = k / δ := Fintype.card_fin _
  · unfold electedCount
    have hcard_prod : (electedGroups ×ˢ (Finset.univ : Finset (Fin δ))).card =
        electedGroups.card * δ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_prod]
    symm
    apply Finset.card_bij
      (fun (gr : Fin (k / δ) × Fin δ) _ =>
        (⟨gr.1.val * δ + gr.2.val, by
          have h1 : (gr.1.val + 1) * δ ≤ k := by
            calc (gr.1.val + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
              _ = k := hqk
          have h2 : gr.1.val * δ + δ = (gr.1.val + 1) * δ := by ring
          have h3 := gr.2.isLt
          omega⟩ : Fin n))
    · intro gr hgr
      have hg : gr.1 ∈ electedGroups := (Finset.mem_product.mp hgr).1
      have hdec : A.decision (cfg.proc (baseIdx gr.1)) = some .leader :=
        (Finset.mem_filter.mp hg).2
      simp only [electedSet, partPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt_k : gr.1.val * δ + gr.2.val < k := by
        have h1 : (gr.1.val + 1) * δ ≤ k := by
          calc (gr.1.val + 1) * δ ≤ (k / δ) * δ := Nat.mul_le_mul_right _ (by omega)
            _ = k := hqk
        have h2 : gr.1.val * δ + δ = (gr.1.val + 1) * δ := by ring
        have h3 := gr.2.isLt
        omega
      refine ⟨hlt_k, ?_⟩
      rw [hinv.decision_eq_cohort gr.1.isLt gr.2.isLt (baseIdx gr.1).isLt (lt_of_lt_of_le hlt_k hkn)]
      exact hdec
    · intro gr₁ _ gr₂ _ hEq
      have hv : gr₁.1.val * δ + gr₁.2.val = gr₂.1.val * δ + gr₂.2.val := congrArg Fin.val hEq
      have hdiv : gr₁.1.val = gr₂.1.val := by
        have h1 : (gr₁.1.val * δ + gr₁.2.val) / δ = gr₁.1.val := by
          rw [mul_add_div_right hd, Nat.div_eq_of_lt gr₁.2.isLt, add_zero]
        have h2 : (gr₂.1.val * δ + gr₂.2.val) / δ = gr₂.1.val := by
          rw [mul_add_div_right hd, Nat.div_eq_of_lt gr₂.2.isLt, add_zero]
        rw [← h1, ← h2, hv]
      have hmod : gr₁.2.val = gr₂.2.val := by
        have h1 : (gr₁.1.val * δ + gr₁.2.val) % δ = gr₁.2.val := by
          rw [mul_add_mod_right, Nat.mod_eq_of_lt gr₁.2.isLt]
        have h2 : (gr₂.1.val * δ + gr₂.2.val) % δ = gr₂.2.val := by
          rw [mul_add_mod_right, Nat.mod_eq_of_lt gr₂.2.isLt]
        rw [← h1, ← h2, hv]
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    · intro p hp
      simp only [electedSet, partPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hpk, hdec⟩ := hp
      have hdiv_lt : p.val / δ < k / δ := by
        by_contra hge
        have hle : k / δ ≤ p.val / δ := by omega
        have h1 : k ≤ (p.val / δ) * δ := by
          calc k = (k / δ) * δ := hqk.symm
            _ ≤ (p.val / δ) * δ := Nat.mul_le_mul_right _ hle
        have h2 : (p.val / δ) * δ ≤ p.val := Nat.div_mul_le_self p.val δ
        omega
      let g : Fin (k / δ) := ⟨p.val / δ, hdiv_lt⟩
      let r : Fin δ := ⟨p.val % δ, Nat.mod_lt _ hd⟩
      have hp_eq : g.val * δ + r.val = p.val := div_mul_add_mod p.val δ
      have hgr_n : g.val * δ + r.val < n := hp_eq.symm ▸ p.isLt
      refine ⟨(g, r), ?_, Fin.ext hp_eq⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true, electedGroups, Finset.mem_filter,
        true_and]
      have hdec_eq := hinv.decision_eq_cohort g.isLt r.isLt (baseIdx g).isLt hgr_n
      have hfin_eq : (⟨g.val * δ + r.val, hgr_n⟩ : Fin n) = p := Fin.ext hp_eq
      rw [hfin_eq] at hdec_eq
      exact hdec_eq.symm.trans hdec

/-- **Master Unified Ring Lock-Step Divisibility Theorem:** For any symmetric RMW algorithm `A`
and any participating prefix size `1 ≤ k ≤ n`, if the fair ring lock-step run terminates at
step `t₀`, then the elected count equals `a * gcd(m, k)` for some `a ≤ k / gcd(m, k)`. -/
theorem ring_lockstep_elected_mul_gcd {n m k : ℕ} {S V : Type} [DecidableEq V]
    (A : SymRMWAlgo n m S V) (hm : 0 < m) (hk : 0 < k) (hkn : k ≤ n) {t₀ : ℕ}
    (hterm : TerminatedOn (partPrefixSet n k) A.decision
      (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) t₀)) :
    ∃ a : ℕ, a ≤ k / Nat.gcd m k ∧
      electedCount (partPrefixSet n k) A.decision
        (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) t₀) = a * Nat.gcd m k := by
  set δ := ringDelta m k
  have hd : 0 < δ := ringDelta_pos hm
  let c := t₀ / δ + 1
  have hle : t₀ ≤ c * δ := by
    dsimp only [c]
    have hdm := Nat.div_add_mod t₀ δ
    have hlt := Nat.mod_lt t₀ hd
    have hexp : (t₀ / δ + 1) * δ = δ * (t₀ / δ) + δ := by ring
    omega
  have hstable := execSym_proc_stable_of_terminated A (ringMemPerms hm k)
    (ringLockstepSched hk hkn) (partPrefixSet n k) hle hterm
  have hcount_eq :
      electedCount (partPrefixSet n k) A.decision
        (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) t₀) =
      electedCount (partPrefixSet n k) A.decision
        (execSym A (ringMemPerms hm k) (ringLockstepSched hk hkn) (c * δ)) := by
    unfold electedCount electedSet
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hdec⟩
      exact ⟨hp, by rw [hstable p hp]; exact hdec⟩
    · rintro ⟨hp, hdec⟩
      exact ⟨hp, by rw [← hstable p hp]; exact hdec⟩
  rw [hcount_eq]
  exact ringSymInv_electedCount_mul_delta A hm hkn
    (ringSymInv_execSym_mul_delta A hm hk hkn c)

/-! ## Section 4: Inline Proofs of Theorems 1, 3, and 6 -/

/-- **Theorem 1 (Imbs–Raynal–Taubenfeld 2022, Symmetric Non-Mandatory Impossibility):**
For `n ≥ 2`, `1 ≤ d < n`, and `m ≥ 1`, there is no symmetric RMW `d`-election algorithm
(where participation is not required) if `m ∉ M(n, d)`. -/
theorem irt22_theorem1_sym_nonmandatory_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hm : 0 < m) (hM : ¬ inMSet n d m) (A : SymRMWAlgo n m S V) :
    ¬ SymSolvesNonMandatoryDElection d A := by
  intro hsolves
  obtain ⟨k, hk_gt, hkn, hgcd_gt⟩ := exists_gt_gcd_of_not_inMSet hM
  have hk : 0 < k := by omega
  obtain ⟨t₀, hterm, hge1, hled⟩ :=
    hsolves (partPrefixSet n k) (partPrefixSet_nonempty hk hkn)
      (ringMemPerms hm k) (ringLockstepSched hk hkn) (ringLockstepSched_fair hk hkn)
  obtain ⟨a, _, ha_eq⟩ := ring_lockstep_elected_mul_gcd A hm hk hkn hterm
  rw [ha_eq] at hge1 hled
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have haz : a = 0 := by omega
    rw [haz, zero_mul] at hge1
    omega
  have hgcd_le : Nat.gcd m k ≤ a * Nat.gcd m k := by
    calc Nat.gcd m k = 1 * Nat.gcd m k := (one_mul _).symm
      _ ≤ a * Nat.gcd m k := Nat.mul_le_mul_right _ ha_pos
  omega

/-- **Theorem 1 Corollary (Fully Anonymous RMW Non-Mandatory Impossibility):**
If `m ∉ M(n, d)` and `m ≥ 1`, no fully anonymous RMW algorithm solves non-mandatory
`d`-election. -/
theorem irt22_theorem1_anon_nonmandatory_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hm : 0 < m) (hM : ¬ inMSet n d m) (A : AnonRMWAlgo m S V) :
    ¬ AnonSolvesNonMandatoryDElection n d A :=
  irt22_theorem1_sym_nonmandatory_impossibility hm hM (A.toSymRMWAlgo n)

/-- **Theorem 3 (Inline Self-Contained Proof, Mandatory Exact `d`-Election Impossibility):**
For `n ≥ 1` and `m ≥ 1`, there is no symmetric RMW mandatory exact `d`-election algorithm if
`gcd(m, n)` does not divide `d`. Proved directly by setting `k = n` in the unified ring
lock-step adversary. -/
theorem irt22_theorem3_sym_mandatory_exact_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hn : 0 < n) (hm : 0 < m) (hndvd : ¬ (Nat.gcd m n ∣ d)) (A : SymRMWAlgo n m S V) :
    ¬ SymSolvesMandatoryExactDElection d A := by
  intro hsolves
  have hfair : IsFairSchedule (Finset.univ : Finset (Fin n))
      (ringLockstepSched hn (le_refl n)) := by
    rw [← partPrefixSet_eq_univ n]
    exact ringLockstepSched_fair hn (le_refl n)
  obtain ⟨t₀, hterm, heq⟩ := hsolves (ringMemPerms hm n) (ringLockstepSched hn (le_refl n)) hfair
  have hterm' : TerminatedOn (partPrefixSet n n) A.decision
      (execSym A (ringMemPerms hm n) (ringLockstepSched hn (le_refl n)) t₀) := by
    rwa [partPrefixSet_eq_univ]
  obtain ⟨a, _, ha_eq⟩ := ring_lockstep_elected_mul_gcd A hm hn (le_refl n) hterm'
  rw [partPrefixSet_eq_univ] at ha_eq
  rw [heq] at ha_eq
  exact hndvd ⟨a, by rw [ha_eq, mul_comm]⟩

/-- **Theorem 3 Corollary (Fully Anonymous RMW Mandatory Exact Impossibility):**
If `¬ (gcd(m, n) ∣ d)`, no fully anonymous RMW algorithm solves mandatory exact `d`-election. -/
theorem irt22_theorem3_anon_mandatory_exact_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hn : 0 < n) (hm : 0 < m) (hndvd : ¬ (Nat.gcd m n ∣ d)) (A : AnonRMWAlgo m S V) :
    ¬ AnonSolvesMandatoryExactDElection n d A :=
  irt22_theorem3_sym_mandatory_exact_impossibility hn hm hndvd (A.toSymRMWAlgo n)

/-- **Theorem 6 (Inline Self-Contained Proof, Mandatory `d`-Election Impossibility):**
For `n ≥ 1` and `m ≥ 1`, there is no symmetric RMW mandatory `d`-election algorithm if
`gcd(m, n) > d`. Proved directly by setting `k = n` in the unified ring lock-step adversary. -/
theorem irt22_theorem6_sym_mandatory_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hn : 0 < n) (hm : 0 < m) (hgt : d < Nat.gcd m n) (A : SymRMWAlgo n m S V) :
    ¬ SymSolvesMandatoryDElection d A := by
  intro hsolves
  have hfair : IsFairSchedule (Finset.univ : Finset (Fin n))
      (ringLockstepSched hn (le_refl n)) := by
    rw [← partPrefixSet_eq_univ n]
    exact ringLockstepSched_fair hn (le_refl n)
  obtain ⟨t₀, hterm, hge1, hled⟩ :=
    hsolves (ringMemPerms hm n) (ringLockstepSched hn (le_refl n)) hfair
  have hterm' : TerminatedOn (partPrefixSet n n) A.decision
      (execSym A (ringMemPerms hm n) (ringLockstepSched hn (le_refl n)) t₀) := by
    rwa [partPrefixSet_eq_univ]
  obtain ⟨a, _, ha_eq⟩ := ring_lockstep_elected_mul_gcd A hm hn (le_refl n) hterm'
  rw [partPrefixSet_eq_univ] at ha_eq
  rw [ha_eq] at hge1 hled
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have haz : a = 0 := by omega
    rw [haz, zero_mul] at hge1
    omega
  have hgcd_le : Nat.gcd m n ≤ a * Nat.gcd m n := by
    calc Nat.gcd m n = 1 * Nat.gcd m n := (one_mul _).symm
      _ ≤ a * Nat.gcd m n := Nat.mul_le_mul_right _ ha_pos
  omega

/-- **Theorem 6 Corollary (Fully Anonymous RMW Mandatory Impossibility):**
If `gcd(m, n) > d`, no fully anonymous RMW algorithm solves mandatory `d`-election. -/
theorem irt22_theorem6_anon_mandatory_impossibility {n m d : ℕ} {S V : Type} [DecidableEq V]
    (hn : 0 < n) (hm : 0 < m) (hgt : d < Nat.gcd m n) (A : AnonRMWAlgo m S V) :
    ¬ AnonSolvesMandatoryDElection n d A :=
  irt22_theorem6_sym_mandatory_impossibility hn hm hgt (A.toSymRMWAlgo n)

/-! ## Section 5: Read-Write Impossibility — Theorem 8 and Corollary 2 -/

/-- All-equal local-state invariant for process-anonymous RW lock-step executions. -/
def RWAllEqual {n m : ℕ} {S V : Type} (cfg : SysCfg n m S V) : Prop :=
  ∀ p q : Fin n, cfg.proc p = cfg.proc q

/-- Execute the first `j` processes (`0 ≤ j ≤ n`) in lock-step order on non-anonymous RW
memory (`idMemPerms n m`). -/
def runRWRound {n m : ℕ} {S V : Type} (A : AnonRWAlgo m S V)
    (cfg : SysCfg n m S V) : ∀ j : ℕ, j ≤ n → SysCfg n m S V
  | 0, _ => cfg
  | j + 1, hj =>
      stepRWCfg A (idMemPerms n m) (runRWRound A cfg j (by omega)) ⟨j, by omega⟩

/-- One complete lock-step round of `AnonRWAlgo` on non-anonymous memory preserves `RWAllEqual`. -/
theorem rwAllEqual_runRWRound {n m : ℕ} {S V : Type} (hn : 0 < n) (A : AnonRWAlgo m S V)
    {cfg : SysCfg n m S V} (heq : RWAllEqual cfg) :
    RWAllEqual (runRWRound A cfg n (le_refl n)) := by
  let s₀ : S := cfg.proc ⟨0, hn⟩
  have hall : ∀ p : Fin n, cfg.proc p = s₀ := fun p => heq p ⟨0, hn⟩
  cases hact : A.step s₀ with
  | done res =>
      have hunch : ∀ (j : ℕ) (hj : j ≤ n), runRWRound A cfg j hj = cfg := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
            simp only [runRWRound]
            rw [ih (by omega)]
            unfold stepRWCfg
            rw [hall ⟨j, by omega⟩, hact]
      rw [hunch n (le_refl n)]
      exact heq
  | localStep next =>
      have hpart : ∀ (j : ℕ) (hj : j ≤ n),
          (runRWRound A cfg j hj).mem = cfg.mem ∧
          (∀ p : Fin n, (runRWRound A cfg j hj).proc p = if p.val < j then next else s₀) := by
        intro j hj
        induction j with
        | zero =>
            refine ⟨rfl, fun p => by simp [runRWRound, hall p]⟩
        | succ j ih =>
            obtain ⟨hmem_j, hproc_j⟩ := ih (by omega)
            have hst_j : (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩ = s₀ := by
              rw [hproc_j ⟨j, by omega⟩]
              simp
            have hcfg_eq : runRWRound A cfg (j + 1) hj =
                ⟨(runRWRound A cfg j (by omega)).mem,
                  Function.update (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩ next⟩ := by
              simp only [runRWRound, stepRWCfg]
              rw [hst_j, hact]
            rw [hcfg_eq]
            refine ⟨hmem_j, fun p => ?_⟩
            dsimp only
            by_cases hpj : p = ⟨j, by omega⟩
            · subst hpj
              simp [Function.update]
            · have hne : p.val ≠ j := fun h => hpj (Fin.ext h)
              rw [Function.update_of_ne hpj, hproc_j p]
              by_cases hlt : p.val < j
              · have hlt1 : p.val < j + 1 := by omega
                simp [hlt, hlt1]
              · have hlt1 : ¬ p.val < j + 1 := by omega
                simp [hlt, hlt1]
      obtain ⟨_, hproc_n⟩ := hpart n (le_refl n)
      intro p q
      rw [hproc_n p, hproc_n q]
      simp [p.isLt, q.isLt]
  | memOp reg op cont =>
      cases op with
      | read =>
          let next := cont (.readVal (cfg.mem reg))
          have hpart : ∀ (j : ℕ) (hj : j ≤ n),
              (runRWRound A cfg j hj).mem = cfg.mem ∧
              (∀ p : Fin n, (runRWRound A cfg j hj).proc p = if p.val < j then next else s₀) := by
            intro j hj
            induction j with
            | zero =>
                refine ⟨rfl, fun p => by simp [runRWRound, hall p]⟩
            | succ j ih =>
                obtain ⟨hmem_j, hproc_j⟩ := ih (by omega)
                have hst_j : (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩ = s₀ := by
                  rw [hproc_j ⟨j, by omega⟩]
                  simp
                have hcfg_eq : runRWRound A cfg (j + 1) hj =
                    ⟨Function.update (runRWRound A cfg j (by omega)).mem reg
                        ((runRWRound A cfg j (by omega)).mem reg),
                      Function.update (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩
                        (cont (.readVal ((runRWRound A cfg j (by omega)).mem reg)))⟩ := by
                  simp only [runRWRound, stepRWCfg]
                  rw [hst_j, hact]
                  rfl
                rw [hcfg_eq, hmem_j, Function.update_eq_self]
                refine ⟨rfl, fun p => ?_⟩
                dsimp only
                by_cases hpj : p = ⟨j, by omega⟩
                · subst hpj
                  simp [Function.update, next]
                · have hne : p.val ≠ j := fun h => hpj (Fin.ext h)
                  rw [Function.update_of_ne hpj, hproc_j p]
                  by_cases hlt : p.val < j
                  · have hlt1 : p.val < j + 1 := by omega
                    simp [hlt, hlt1]
                  · have hlt1 : ¬ p.val < j + 1 := by omega
                    simp [hlt, hlt1]
          obtain ⟨_, hproc_n⟩ := hpart n (le_refl n)
          intro p q
          rw [hproc_n p, hproc_n q]
          simp [p.isLt, q.isLt]
      | write w =>
          let next := cont .writeAck
          have hpart : ∀ (j : ℕ) (hj : j ≤ n),
              (∀ p : Fin n, (runRWRound A cfg j hj).proc p = if p.val < j then next else s₀) := by
            intro j hj
            induction j with
            | zero =>
                intro p
                simp [runRWRound, hall p]
            | succ j ih =>
                have hproc_j := ih (by omega)
                have hst_j : (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩ = s₀ := by
                  rw [hproc_j ⟨j, by omega⟩]
                  simp
                have hcfg_eq : runRWRound A cfg (j + 1) hj =
                    ⟨Function.update (runRWRound A cfg j (by omega)).mem reg w,
                      Function.update (runRWRound A cfg j (by omega)).proc ⟨j, by omega⟩ next⟩ := by
                  simp only [runRWRound, stepRWCfg]
                  rw [hst_j, hact]
                  rfl
                rw [hcfg_eq]
                intro p
                dsimp only
                by_cases hpj : p = ⟨j, by omega⟩
                · subst hpj
                  simp [Function.update]
                · have hne : p.val ≠ j := fun h => hpj (Fin.ext h)
                  rw [Function.update_of_ne hpj, hproc_j p]
                  by_cases hlt : p.val < j
                  · have hlt1 : p.val < j + 1 := by omega
                    simp [hlt, hlt1]
                  · have hlt1 : ¬ p.val < j + 1 := by omega
                    simp [hlt, hlt1]
          have hproc_n := hpart n (le_refl n)
          intro p q
          rw [hproc_n p, hproc_n q]
          simp [p.isLt, q.isLt]

/-- `RWAllEqual` holds at every round boundary `c * n` of the full-participation lock-step
execution on non-anonymous RW memory. -/
theorem rwAllEqual_execRW_mul_n {n m : ℕ} {S V : Type} (hn : 0 < n) (A : AnonRWAlgo m S V)
    (c : ℕ) :
    RWAllEqual (execRW A (idMemPerms n m) (ringLockstepSched hn (le_refl n)) (c * n)) := by
  induction c with
  | zero =>
      intro p q
      simp [execRW, initRWCfg]
  | succ c ih =>
      have haux : ∀ (j : ℕ) (hj : j ≤ n),
          execRW A (idMemPerms n m) (ringLockstepSched hn (le_refl n)) (c * n + j) =
            runRWRound A
              (execRW A (idMemPerms n m) (ringLockstepSched hn (le_refl n)) (c * n)) j hj := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
            have hstep : c * n + (j + 1) = (c * n + j) + 1 := by omega
            rw [hstep]
            simp only [execRW, runRWRound]
            rw [ihj (by omega)]
            congr 1
            apply Fin.ext
            simp only [ringLockstepSched, mul_add_mod_right, Nat.mod_eq_of_lt (by omega : j < n)]
      have heq : (c + 1) * n = c * n + n := by ring
      rw [heq, haux n (le_refl n)]
      exact rwAllEqual_runRWRound hn A ih

/-- Stability of decided RW process states after termination. -/
private theorem execRW_proc_stable_of_terminated {n m : ℕ} {S V : Type} (A : AnonRWAlgo m S V)
    (perms : MemPerms n m) (sched : ℕ → Fin n) (P : Finset (Fin n)) {t₀ t : ℕ} (ht : t₀ ≤ t)
    (hterm : TerminatedOn P A.decision (execRW A perms sched t₀)) :
    ∀ p ∈ P, (execRW A perms sched t).proc p = (execRW A perms sched t₀).proc p := by
  induction t with
  | zero =>
      have h0 : t₀ = 0 := by omega
      subst h0
      intro p _
      rfl
  | succ t ih =>
      by_cases heq : t₀ = t + 1
      · subst heq
        intro p _
        rfl
      · intro p hp
        have hprev := ih (by omega) p hp
        obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (hterm p hp)
        have hres' : A.decision ((execRW A perms sched t).proc p) = some res := by
          rw [hprev, hres]
        rw [execRW]
        by_cases hsp : p = sched t
        · subst hsp
          unfold stepRWCfg
          unfold AnonRWAlgo.decision at hres'
          cases hst : A.step ((execRW A perms sched t).proc (sched t)) with
          | done _ => exact hprev
          | localStep _ => rw [hst] at hres'; simp [RWAction.decision?] at hres'
          | memOp _ _ _ => rw [hst] at hres'; simp [RWAction.decision?] at hres'
        · unfold stepRWCfg
          cases A.step ((execRW A perms sched t).proc (sched t)) with
          | done _ => exact hprev
          | localStep _ => simpa [Function.update, hsp] using hprev
          | memOp _ _ _ => simpa [Function.update, hsp] using hprev

/-- Under `RWAllEqual`, either `0` or all `n` processes are elected leaders. -/
theorem rwAllEqual_electedCount_zero_or_n {n m : ℕ} {S V : Type} (hn : 0 < n)
    (A : AnonRWAlgo m S V) {cfg : SysCfg n m S V} (heq : RWAllEqual cfg) :
    electedCount Finset.univ A.decision cfg = 0 ∨
      electedCount Finset.univ A.decision cfg = n := by
  by_cases hlead : A.decision (cfg.proc ⟨0, hn⟩) = some .leader
  · right
    unfold electedCount electedSet
    have huniv : Finset.univ.filter (fun p : Fin n => A.decision (cfg.proc p) = some .leader) =
        Finset.univ := by
      ext p
      simp [heq p ⟨0, hn⟩, hlead]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · left
    unfold electedCount electedSet
    have hempty : Finset.univ.filter (fun p : Fin n => A.decision (cfg.proc p) = some .leader) =
        ∅ := by
      ext p
      simp [heq p ⟨0, hn⟩, hlead]
    rw [hempty, Finset.card_empty]

/-- `Moore56` trace bridge for RW lock-step executions: at every round boundary `c * n`, the
output vector of `symMooreMach` is constant across all `n` processes. -/
theorem rw_lockstep_mooreMach_out_const {n m : ℕ} {S V : Type} [DecidableEq V] (hn : 0 < n)
    (A : AnonRWAlgo m S V) (c : ℕ) (p q : Fin n) :
    (symMooreMach (A.toSymRMWAlgo n) (idMemPerms n m)).out
      (execRW A (idMemPerms n m) (ringLockstepSched hn (le_refl n)) (c * n)) p =
    (symMooreMach (A.toSymRMWAlgo n) (idMemPerms n m)).out
      (execRW A (idMemPerms n m) (ringLockstepSched hn (le_refl n)) (c * n)) q := by
  simp only [symMooreMach]
  rw [rwAllEqual_execRW_mul_n hn A c p q]

/-- **Theorem 8 (Imbs–Raynal–Taubenfeld 2022, Process-Anonymous Non-Anonymous-Memory RW
Impossibility):** For `n ≥ 2` and `1 ≤ d < n`, there is neither a mandatory `d`-election nor
a mandatory exact `d`-election algorithm in the process-anonymous RW non-anonymous memory
model. -/
theorem irt22_theorem8_rw_nonanon_mem_impossibility {n m d : ℕ} {S V : Type}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d < n) (A : AnonRWAlgo m S V) :
    ¬ RWSolvesNonAnonMemMandatoryDElection n d A ∧
      ¬ RWSolvesNonAnonMemMandatoryExactDElection n d A := by
  have hn0 : 0 < n := by omega
  have hfair : IsFairSchedule (Finset.univ : Finset (Fin n))
      (ringLockstepSched hn0 (le_refl n)) := by
    rw [← partPrefixSet_eq_univ n]
    exact ringLockstepSched_fair hn0 (le_refl n)
  have hzero_or_n : ∀ {t₀ : ℕ},
      TerminatedOn Finset.univ A.decision
        (execRW A (idMemPerms n m) (ringLockstepSched hn0 (le_refl n)) t₀) →
      electedCount Finset.univ A.decision
        (execRW A (idMemPerms n m) (ringLockstepSched hn0 (le_refl n)) t₀) = 0 ∨
      electedCount Finset.univ A.decision
        (execRW A (idMemPerms n m) (ringLockstepSched hn0 (le_refl n)) t₀) = n := by
    intro t₀ hterm
    let c := t₀ / n + 1
    have hle : t₀ ≤ c * n := by
      dsimp only [c]
      have hdm := Nat.div_add_mod t₀ n
      have hlt := Nat.mod_lt t₀ hn0
      have hexp : (t₀ / n + 1) * n = n * (t₀ / n) + n := by ring
      omega
    have hstab := execRW_proc_stable_of_terminated A (idMemPerms n m)
      (ringLockstepSched hn0 (le_refl n)) Finset.univ hle hterm
    have hceq :
        electedCount Finset.univ A.decision
          (execRW A (idMemPerms n m) (ringLockstepSched hn0 (le_refl n)) t₀) =
        electedCount Finset.univ A.decision
          (execRW A (idMemPerms n m) (ringLockstepSched hn0 (le_refl n)) (c * n)) := by
      unfold electedCount electedSet
      congr 1
      ext p
      simp [hstab p (Finset.mem_univ p)]
    rw [hceq]
    exact rwAllEqual_electedCount_zero_or_n hn0 A (rwAllEqual_execRW_mul_n hn0 A c)
  constructor
  · intro hsolves
    obtain ⟨t₀, hterm, hge1, hled⟩ := hsolves (ringLockstepSched hn0 (le_refl n)) hfair
    rcases hzero_or_n hterm with h0 | hn_eq <;> omega
  · intro hsolves
    obtain ⟨t₀, hterm, heq⟩ := hsolves (ringLockstepSched hn0 (le_refl n)) hfair
    rcases hzero_or_n hterm with h0 | hn_eq <;> omega

/-- **Corollary 2 (Imbs–Raynal–Taubenfeld 2022, Fully Anonymous RW Impossibility):**
For `n ≥ 2` and `1 ≤ d < n`, there is neither a `d`-election nor an exact `d`-election
algorithm (whether participation is mandatory or non-mandatory) in the fully anonymous RW
communication model. -/
theorem irt22_corollary2_rw_fully_anon_impossibility {n m d : ℕ} {S V : Type}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d < n) (A : AnonRWAlgo m S V) :
    ¬ RWSolvesAnonMemMandatoryDElection n d A ∧
      ¬ RWSolvesAnonMemNonMandatoryDElection n d A ∧
      ¬ RWSolvesAnonMemMandatoryExactDElection n d A := by
  obtain ⟨h1, h2⟩ := irt22_theorem8_rw_nonanon_mem_impossibility hn hd hdn A
  exact ⟨fun h => h1 (rw_nonanon_of_anon_mandatory h),
    fun h => h1 (rw_nonanon_mandatory_of_anon_nonmandatory (by omega) h),
    fun h => h2 (rw_nonanon_of_anon_mandatory_exact h)⟩

end PNP.IRT22RingSymmetryImpossibility
