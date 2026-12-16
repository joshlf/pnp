/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.JayantiJ18InvariantsAndAFCFS

/-!
# Starvation Freedom (`Theorem 4.5`) and Tight Amortized RMR Complexity (`Theorem 5.4`)

Complete mechanization of Section 4.1, Section 5, Appendix B, and Appendix C of Prasad Jayanti and
Siddhartha Jayanti, *Constant Amortized RMR Complexity Deterministic Abortable Mutual Exclusion
Algorithm for CC and DSM Models* (`arXiv:1809.04561v1`, *PODC 2019*, *ACM TOPC 2021*), together
with exact proof repairs and tight sharpness witnesses:

1. **Starvation Freedom (`digitF`, `deltaVal`, `promoters`, `Lemma 4.3`, `Lemma 4.4`, `Theorem 4.5`):**
   - Completes Equation (1) with `digitF .line11 _ = 4` (completing the strict monotone chain
     `9 → 8 → 7 → 6 → 5 → 4 → 3 → 2 → 1`).
   - Proves nonemptiness and activity of the promoter set `promoters cfg p` (`Ψ(p, C) ≠ ∅`, every
     `r ∈ Ψ(p, C)` satisfies `pc r ≠ line1`) via `I_7` and `I_11`.
   - Proves `Lemma 4.3`, `Lemma 4.4`, and `Theorem 4.5` (every non-aborting process in Try
     eventually enters CS under any fair infinite schedule).
2. **DSM Potential `Φ_DSM`, `Lemma 5.2`, and Tight `≤ 8` Bound with `n = 4` `> 7` Refutation:**
   - Proves exact per-line DSM amortized costs (`≤ 1` on `1,2,3,7,9`; `≤ 2` on `8,10,11`; `≤ 0` on
     `4,5,6`), including Line 3 Case 3 potential cancellation (`+1` on `pc = 6`, `-1` on
     `*mynode = pred`).
   - Pure-`ℕ` per-process remaining-budget telescoping proves `totalRMR_DSM owner σ ≤ 8 * totalAttempts σ`
     for every valid DSM partition (`≤ 6 * totalAttempts σ` when abort-free).
   - Explicit periodic `n = 4` schedule over `defaultDsmOwner 4` witnessing `7 * attempts < totalRMR_DSM`
     and approaching ratio `8` asymptotically, proving tightness of `8`.
3. **CC Potential `Φ_CC`, Repaired `Lemma 5.3`, and `≤ 12` (`≤ 10` Abort-Free) Bound:**
   - Proves exact repaired per-line CC amortized costs with `α_CC(8), α_CC(11) ≤ 5` (accounting for
     the `+1` cache eviction of `go_q` when setting `go_q := true`), plus concrete `n = 2`
     witnesses achieving `α_CC(8) = 5` and `α_CC(11) = 5` (refuting `≤ 4`).
   - Pure-`ℕ` telescoping proves `totalRMR_CC σ ≤ 11 * totalAttempts σ + joinedCount ≤ 12 * totalAttempts σ`
     and `totalRMR_CC σ ≤ 9 * totalAttempts σ + joinedCount ≤ 10 * totalAttempts σ` when abort-free.
-/

set_option autoImplicit false

namespace PNP.JayantiJ18StarvationAndAmortizedRMR

open PNP.EghbaliW18SignalModelCore
open PNP.JayantiJ18AbortableQueueCore
open PNP.JayantiJ18InvariantsAndAFCFS

/-! ## Section 1: Repaired Digit Function `digitF`, `deltaVal`, and `promoters` -/

/-- Auxiliary decimal digit map `f(r)` from Equation (1) (p. 9), completed with `f(11) = 4` so
the aborting chain `9 (6) → 10 (5) → 11 (4) → 1 (3)` is strictly decreasing. -/
def digitF (pc : PC) (go : Bool) : Nat :=
  match pc with
  | .line1 => 3
  | .line3 => 2
  | .line4 => if go then 8 else 9
  | .line5 => 7
  | .line6 => 2
  | .line7 => 1
  | .line9 => 6
  | .line10 => 5
  | .line11 => 4
  | .line2 => 0
  | .line8 => 0

/-- For every program counter reachable inside `Q` (`pc ≠ line2 ∧ pc ≠ line8`),
`1 ≤ digitF pc go ≤ 9`. -/
theorem digitF_bounds {pc : PC} {go : Bool} (h2 : pc ≠ .line2) (h8 : pc ≠ .line8) :
    1 ≤ digitF pc go ∧ digitF pc go ≤ 9 := by
  cases pc <;> cases go <;> simp [digitF] at h2 h8 ⊢

/-- `digitF pc go = 1` iff `pc = line7`. -/
theorem digitF_eq_one_iff {pc : PC} {go : Bool} :
    digitF pc go = 1 ↔ pc = .line7 := by
  cases pc <;> cases go <;> simp [digitF]

/-- Decimal repunit of `k` threes (`0, 3, 33, 333, ...`). -/
def rep3 : Nat → Nat
  | 0 => 0
  | k + 1 => 10 * rep3 k + 3

/-- Closed-form decimal distance number `d_0 ... d_i` where `d_j = 3` for `j < m`, `d_m = dm`,
and `d_j = 0` for `m < j ≤ i` (`0`-indexed). -/
def deltaFormula (i m dm : Nat) : Nat :=
  (10 * rep3 m + dm) * 10 ^ (i - m)

/-- `rep3 m + 1 ≤ 10 ^ m` for every `m`. -/
theorem rep3_add_one_le_pow (m : Nat) : rep3 m + 1 ≤ 10 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    simp only [rep3, Nat.pow_succ]
    omega

/-- Helper: `10 ^ m ≤ 10 * rep3 m + 1`. -/
private theorem pow_le_rep3_succ (m : Nat) : 10 ^ m ≤ 10 * rep3 m + 1 := by
  induction m with
  | zero => simp [rep3]
  | succ k ih =>
    simp only [rep3, Nat.pow_succ]
    omega

/-- `10 ^ m ≤ 10 * rep3 m + dm` whenever `1 ≤ dm`. -/
theorem pow_le_ten_rep3_add (m dm : Nat) (h1 : 1 ≤ dm) : 10 ^ m ≤ 10 * rep3 m + dm := by
  have := pow_le_rep3_succ m
  omega

/-- Splitting identity for `rep3`: `rep3 (a + b) = rep3 a * 10 ^ b + rep3 b`. -/
theorem rep3_add (a b : Nat) : rep3 (a + b) = rep3 a * 10 ^ b + rep3 b := by
  induction b with
  | zero => simp [rep3]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, rep3, ih, rep3, Nat.pow_succ]
    ring

/-- Strict bounds for `deltaFormula`: for `m ≤ i` and `1 ≤ dm ≤ 9`,
`10 ^ i ≤ deltaFormula i m dm < 10 ^ (i + 1)`. -/
theorem deltaFormula_bounds {i m dm : Nat} (hm : m ≤ i) (h1 : 1 ≤ dm) (h9 : dm ≤ 9) :
    10 ^ i ≤ deltaFormula i m dm ∧ deltaFormula i m dm < 10 ^ (i + 1) := by
  unfold deltaFormula
  have hpow : 10 ^ m * 10 ^ (i - m) = 10 ^ i := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hm]
  have hpow1 : 10 ^ (m + 1) * 10 ^ (i - m) = 10 ^ (i + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 10 ^ (i - m) := Nat.pow_pos (by decide)
  constructor
  · calc 10 ^ i = 10 ^ m * 10 ^ (i - m) := hpow.symm
      _ ≤ (10 * rep3 m + dm) * 10 ^ (i - m) :=
        Nat.mul_le_mul_right _ (pow_le_ten_rep3_add m dm h1)
  · have hlt : 10 * rep3 m + dm < 10 ^ (m + 1) := by
      have hle := rep3_add_one_le_pow m
      rw [Nat.pow_succ]
      omega
    calc (10 * rep3 m + dm) * 10 ^ (i - m)
        < 10 ^ (m + 1) * 10 ^ (i - m) := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ = 10 ^ (i + 1) := hpow1

/-- Shortening the queue prefix (`i' < i`) strictly decreases `deltaFormula`. -/
theorem deltaFormula_lt_of_i_lt {i' m' dm' i m dm : Nat} (hi : i' < i)
    (hm' : m' ≤ i') (h1' : 1 ≤ dm') (h9' : dm' ≤ 9)
    (hm : m ≤ i) (h1 : 1 ≤ dm) (h9 : dm ≤ 9) :
    deltaFormula i' m' dm' < deltaFormula i m dm := by
  have hb' := deltaFormula_bounds hm' h1' h9'
  have hb := deltaFormula_bounds hm h1 h9
  have hpow : 10 ^ (i' + 1) ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) hi
  omega

/-- Strictly decreasing digit `dm' < dm` at identical `(i, m)` strictly decreases `deltaFormula`. -/
theorem deltaFormula_lt_of_dm_lt {i m dm' dm : Nat} (hlt : dm' < dm) :
    deltaFormula i m dm' < deltaFormula i m dm := by
  unfold deltaFormula
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

/-- Advancing an earlier process `j < m` from Line 1 (`digit = 3`) to Line 3 (`digit = 2`)
strictly decreases `deltaFormula`. -/
theorem deltaFormula_lt_of_reclaim {i j m dm : Nat} (hjm : j < m) (hmi : m ≤ i) (h1 : 1 ≤ dm) :
    deltaFormula i j 2 < deltaFormula i m dm := by
  unfold deltaFormula
  have hsplit : m = (j + 1) + (m - (j + 1)) := by omega
  have hrep : rep3 m = (10 * rep3 j + 3) * 10 ^ (m - (j + 1)) + rep3 (m - (j + 1)) := by
    conv => lhs; rw [hsplit]
    rw [rep3_add, rep3]
  have hmul : (10 * rep3 j + 3) * 10 ^ (i - j) ≤ (10 * rep3 m + dm) * 10 ^ (i - m) := by
    have hpow : 10 ^ (i - j) = 10 * 10 ^ (m - (j + 1)) * 10 ^ (i - m) := by
      have h1' : 10 * 10 ^ (m - (j + 1)) = 10 ^ (m - j) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [h1', ← Nat.pow_add]; congr 1; omega
    rw [hpow, hrep]
    have hge : (10 * rep3 j + 3) * (10 * 10 ^ (m - (j + 1))) ≤
        10 * ((10 * rep3 j + 3) * 10 ^ (m - (j + 1)) + rep3 (m - (j + 1))) + dm := by
      have : (10 * rep3 j + 3) * (10 * 10 ^ (m - (j + 1))) =
          10 * ((10 * rep3 j + 3) * 10 ^ (m - (j + 1))) := by ring
      omega
    calc (10 * rep3 j + 3) * (10 * 10 ^ (m - (j + 1)) * 10 ^ (i - m))
        = (10 * rep3 j + 3) * (10 * 10 ^ (m - (j + 1))) * 10 ^ (i - m) := by ring
      _ ≤ (10 * ((10 * rep3 j + 3) * 10 ^ (m - (j + 1)) + rep3 (m - (j + 1))) + dm) *
            10 ^ (i - m) := Nat.mul_le_mul_right _ hge
  have hstrict : (10 * rep3 j + 2) * 10 ^ (i - j) < (10 * rep3 j + 3) * 10 ^ (i - j) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  omega

/-- When `q_m` drops to Line 1 (`digit = 3`) from `dm ≥ 4` (i.e., `10 → 1` or `11 → 1`) and the
new first active index advances to `m' > m`, `deltaFormula` strictly decreases. -/
theorem deltaFormula_lt_of_drop_to_line1 {i m m' dm dm' : Nat}
    (hmm' : m < m') (hm'i : m' ≤ i) (h4 : 4 ≤ dm) (h9' : dm' ≤ 9) :
    deltaFormula i m' dm' < deltaFormula i m dm := by
  unfold deltaFormula
  have hsplit : m' = (m + 1) + (m' - (m + 1)) := by omega
  have hrep : rep3 m' = (10 * rep3 m + 3) * 10 ^ (m' - (m + 1)) + rep3 (m' - (m + 1)) := by
    conv => lhs; rw [hsplit]
    rw [rep3_add, rep3]
  have hrem_lt : 10 * rep3 (m' - (m + 1)) + dm' < 10 * 10 ^ (m' - (m + 1)) := by
    have hle := rep3_add_one_le_pow (m' - (m + 1))
    omega
  have hlt1 : 10 * rep3 m' + dm' < (10 * rep3 m + 4) * (10 * 10 ^ (m' - (m + 1))) := by
    rw [hrep]
    have hlin : (10 * rep3 m + 4) * (10 * 10 ^ (m' - (m + 1))) =
        10 * ((10 * rep3 m + 3) * 10 ^ (m' - (m + 1))) + 10 * 10 ^ (m' - (m + 1)) := by ring
    omega
  have hpow : 10 * 10 ^ (m' - (m + 1)) * 10 ^ (i - m') = 10 ^ (i - m) := by
    have h1' : 10 * 10 ^ (m' - (m + 1)) = 10 ^ (m' - m) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [h1', ← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 10 ^ (i - m') := Nat.pow_pos (by decide)
  calc (10 * rep3 m' + dm') * 10 ^ (i - m')
      < (10 * rep3 m + 4) * (10 * 10 ^ (m' - (m + 1))) * 10 ^ (i - m') :=
        Nat.mul_lt_mul_of_pos_right hlt1 hpos
    _ = (10 * rep3 m + 4) * (10 * 10 ^ (m' - (m + 1)) * 10 ^ (i - m')) := by ring
    _ = (10 * rep3 m + 4) * 10 ^ (i - m) := by rw [hpow]
    _ ≤ (10 * rep3 m + dm) * 10 ^ (i - m) := Nat.mul_le_mul_right _ (by omega)

/-- Computable `0`-based index of `p` in list `Q`. -/
def listIdx {n : Nat} : List (Fin n) → Fin n → Nat
  | [], _ => 0
  | q :: qs, p => if q = p then 0 else listIdx qs p + 1

/-- If `p ∈ Q`, then `listIdx Q p < Q.length`. -/
theorem listIdx_lt_length {n : Nat} {Q : List (Fin n)} {p : Fin n} (hp : p ∈ Q) :
    listIdx Q p < Q.length := by
  induction Q with
  | nil => cases hp
  | cons q qs ih =>
    simp only [listIdx, List.length_cons]
    split_ifs with hq
    · omega
    · rcases List.mem_cons.1 hp with rfl | htail
      · exact False.elim (hq rfl)
      · have := ih htail; omega

/-- If `p ∈ Q`, then `Q[listIdx Q p] = p`. -/
theorem getElem_listIdx {n : Nat} {Q : List (Fin n)} {p : Fin n} (hp : p ∈ Q) :
    Q[listIdx Q p]'(listIdx_lt_length hp) = p := by
  induction Q with
  | nil => cases hp
  | cons q qs ih =>
    by_cases hq : q = p
    · subst hq; simp [listIdx]
    · have htail : p ∈ qs := (List.mem_cons.1 hp).resolve_left (fun h => hq h.symm)
      simp only [listIdx, hq, ite_false, List.getElem_cons_succ]
      exact ih htail

/-- In a `Nodup` list `Q`, if `Q[i] = p`, then `listIdx Q p = i`. -/
theorem listIdx_eq_of_getElem {n : Nat} {Q : List (Fin n)} (hnd : Q.Nodup)
    {i : Nat} (hi : i < Q.length) {p : Fin n} (hQi : Q[i] = p) :
    listIdx Q p = i := by
  have hp : p ∈ Q := hQi ▸ List.getElem_mem hi
  have hget := getElem_listIdx hp
  exact (getElem_eq_iff_of_nodup hnd (listIdx_lt_length hp) hi).1 (hget.trans hQi.symm)

/-- Computable index `m` of the first process in `Q` whose program counter is not `line1`. -/
def firstActiveIdx {n : Nat} (cfg : JJ18Cfg n) : List (Fin n) → Nat
  | [] => 0
  | q :: qs => if cfg.pc q ≠ .line1 then 0 else firstActiveIdx cfg qs + 1

/-- If `Q[i]` is not at `line1`, then `firstActiveIdx cfg Q ≤ i`. -/
theorem firstActiveIdx_le {n : Nat} (cfg : JJ18Cfg n) {Q : List (Fin n)}
    {i : Nat} (hi : i < Q.length) (hne : cfg.pc Q[i] ≠ .line1) :
    firstActiveIdx cfg Q ≤ i := by
  induction Q generalizing i with
  | nil => cases hi
  | cons q qs ih =>
    simp only [firstActiveIdx]
    split_ifs with hq
    · exact Nat.zero_le _
    · cases i with
      | zero => simp at hne; exact False.elim (hq hne)
      | succ i' =>
        simp only [List.getElem_cons_succ] at hne
        have := ih (by simp at hi; omega) hne; omega

/-- Every index strictly before `firstActiveIdx cfg Q` has `pc = line1`. -/
theorem pc_eq_line1_of_lt_firstActiveIdx {n : Nat} (cfg : JJ18Cfg n) {Q : List (Fin n)}
    {j : Nat} (hj : j < Q.length) (hlt : j < firstActiveIdx cfg Q) :
    cfg.pc Q[j] = .line1 := by
  induction Q generalizing j with
  | nil => cases hj
  | cons q qs ih =>
    simp only [firstActiveIdx] at hlt
    split_ifs at hlt with hq
    · omega
    · cases j with
      | zero => simpa using hq
      | succ j' => exact ih (by simp at hj; omega) (by omega)

/-- If `firstActiveIdx cfg Q < Q.length`, the process at that index has `pc ≠ line1`. -/
theorem pc_ne_line1_of_firstActiveIdx {n : Nat} (cfg : JJ18Cfg n) {Q : List (Fin n)}
    (hlt : firstActiveIdx cfg Q < Q.length) :
    cfg.pc Q[firstActiveIdx cfg Q] ≠ .line1 := by
  induction Q with
  | nil => cases hlt
  | cons q qs ih =>
    by_cases hq : cfg.pc q ≠ .line1
    · simp [firstActiveIdx, hq]
    · simp only [firstActiveIdx, hq, ite_false, List.getElem_cons_succ]
      exact ih (by simp [firstActiveIdx, hq] at hlt; omega)

/-- Uniqueness characterization of `firstActiveIdx`: if `m < Q.length`, `pc Q[m] ≠ line1`, and
every `j < m` has `pc Q[j] = line1`, then `firstActiveIdx cfg Q = m`. -/
theorem firstActiveIdx_eq_of_spec {n : Nat} (cfg : JJ18Cfg n) {Q : List (Fin n)}
    {m : Nat} (hm : m < Q.length) (hne : cfg.pc Q[m] ≠ .line1)
    (hprev : ∀ j (hj : j < m), cfg.pc (Q[j]'(by omega)) = .line1) :
    firstActiveIdx cfg Q = m := by
  have hle := firstActiveIdx_le cfg hm hne
  by_contra hne_m
  have hlt : firstActiveIdx cfg Q < m := by omega
  exact pc_ne_line1_of_firstActiveIdx cfg (by omega) (hprev _ hlt)

/-- Distance function `δ(p, C)` from Definition 4.1 (p. 10), computed directly from the unique
extracted queue `extractQueue cfg`. -/
def deltaVal {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : Nat :=
  let Q := extractQueue cfg
  let i := listIdx Q p
  let m := firstActiveIdx cfg Q
  match Q[m]? with
  | none => 0
  | some qm => deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))

/-- Promoter set `Ψ(p, C)` from Definition 4.1 (p. 10): when the first active queued process `q_m`
spins at Line 4 with `go_{q_m} = false`, the set of all processes at Lines 8 or 11 holding
`v_r = &go_{q_m}`; otherwise `{q_m}`. -/
def promoters {n : Nat} (cfg : JJ18Cfg n) (_p : Fin n) : Finset (Fin n) :=
  let Q := extractQueue cfg
  let m := firstActiveIdx cfg Q
  match Q[m]? with
  | none => ∅
  | some qm =>
    if cfg.pc qm = .line4 ∧ cfg.go qm = false then
      Finset.univ.filter (fun r : Fin n =>
        (cfg.pc r = .line8 ∨ cfg.pc r = .line11) ∧ cfg.v r = .goAddr qm)
    else
      {qm}

/-- Under `MainInv cfg d` and `pc p ∈ {3,4,5,6,7}`, `p` lies in `d.Q` at `i`, `m ≤ i < d.Q.length`,
and `deltaVal cfg p` unfolds directly to `deltaFormula i m (digitF (cfg.pc d.Q[m]) (cfg.go d.Q[m]))`. -/
theorem deltaVal_eq_formula {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hp : (cfg.pc p).inWaitOrCS = true) :
    let i := listIdx d.Q p
    let m := firstActiveIdx cfg d.Q
    ∃ (hi : i < d.Q.length) (hm : m ≤ i),
      d.Q[i] = p ∧
      cfg.pc d.Q[m] ≠ .line1 ∧
      1 ≤ digitF (cfg.pc d.Q[m]) (cfg.go d.Q[m]) ∧
      digitF (cfg.pc d.Q[m]) (cfg.go d.Q[m]) ≤ 9 ∧
      deltaVal cfg p = deltaFormula i m (digitF (cfg.pc d.Q[m]) (cfg.go d.Q[m])) := by
  have hact : (cfg.pc p).inQueueActive = true := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitOrCS, PC.inQueueActive] at hp ⊢
  have hne1 : cfg.pc p ≠ .line1 := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitOrCS] at hp ⊢
  have hmem : p ∈ d.Q := h.mem_Q_of_inQueueActive hact
  have hi : listIdx d.Q p < d.Q.length := listIdx_lt_length hmem
  have hQi : d.Q[listIdx d.Q p] = p := getElem_listIdx hmem
  have hm : firstActiveIdx cfg d.Q ≤ listIdx d.Q p :=
    firstActiveIdx_le cfg hi (by rw [hQi]; exact hne1)
  have hm_lt : firstActiveIdx cfg d.Q < d.Q.length := by omega
  have hqm_ne1 : cfg.pc d.Q[firstActiveIdx cfg d.Q] ≠ .line1 :=
    pc_ne_line1_of_firstActiveIdx cfg hm_lt
  have hne28 := h.pc_ne_line2_line8_of_mem_Q (List.getElem_mem hm_lt)
  have hbd := digitF_bounds hne28.1 hne28.2 (go := cfg.go d.Q[firstActiveIdx cfg d.Q])
  refine ⟨hi, hm, hQi, hqm_ne1, hbd.1, hbd.2, ?_⟩
  unfold deltaVal
  rw [extractQueue_eq_Q h]
  simp [List.getElem?_eq_getElem hm_lt]

/-- Explicit unfolding of `promoters cfg p` under `MainInv cfg d`. -/
private theorem promoters_eq_of_mainInv {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) (p : Fin n) {m : Nat} (hm : firstActiveIdx cfg d.Q = m)
    (hlt : m < d.Q.length) :
    promoters cfg p =
      if cfg.pc d.Q[m] = .line4 ∧ cfg.go d.Q[m] = false then
        Finset.univ.filter (fun r : Fin n =>
          (cfg.pc r = .line8 ∨ cfg.pc r = .line11) ∧ cfg.v r = .goAddr d.Q[m])
      else {d.Q[m]} := by
  unfold promoters
  simp only [extractQueue_eq_Q h, hm, List.getElem?_eq_getElem hlt]

/-- Nonemptiness and activity of `Ψ(p, C)` (repairing the implicit gap in `Theorem 4.5`):
when `q_m` is at `line4` with `go = false`, `I_7` and `I_11b` force `m = 0`, whence `I_11a`
produces an active promoter `r` at Line 8; otherwise `q_m` itself is active. -/
theorem promoters_nonempty_and_active {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hp : (cfg.pc p).inWaitRoom = true) :
    (promoters cfg p).Nonempty ∧ ∀ r ∈ promoters cfg p, cfg.pc r ≠ .line1 := by
  have hp' : (cfg.pc p).inWaitOrCS = true := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom, PC.inWaitOrCS] at hp ⊢
  obtain ⟨hi, hm, _, hqm_ne1, _, _, _⟩ := deltaVal_eq_formula h hp'
  have hm_lt : firstActiveIdx cfg d.Q < d.Q.length := by omega
  set m := firstActiveIdx cfg d.Q
  set qm := d.Q[m]
  have hprom : promoters cfg p =
      if cfg.pc qm = .line4 ∧ cfg.go qm = false then
        Finset.univ.filter (fun r : Fin n =>
          (cfg.pc r = .line8 ∨ cfg.pc r = .line11) ∧ cfg.v r = .goAddr qm)
      else {qm} := by
    unfold promoters
    rw [extractQueue_eq_Q h]
    simp [m, qm, List.getElem?_eq_getElem hm_lt]
  rw [hprom]
  split_ifs with hspin
  · -- Prove `m = 0` by contradiction from `I_7` and `I_11b`, then invoke `I_11a`.
    have hm0 : m = 0 := by
      cases hm_eq : m with
      | zero => rfl
      | succ m' =>
        have hm'_lt : m' < d.Q.length := by omega
        have hpc_m' : cfg.pc d.Q[m'] = .line1 :=
          pc_eq_line1_of_lt_firstActiveIdx cfg hm'_lt (by omega)
        have hnv_m' : cfg.nodeVal (cfg.mynode d.Q[m']) = .nodeAddr (cfg.pred d.Q[m']) :=
          h.I7_aborted m' hm'_lt (Or.inl hpc_m')
        have h11 := h.I11_succ m' (by omega)
          (by simpa [qm, hm_eq] using hspin.1) (by simpa [qm, hm_eq] using hspin.2)
        rcases h11 with hgo_eq | ⟨_, h11pc, _⟩
        · rw [hnv_m'] at hgo_eq; cases hgo_eq
        · rw [hpc_m'] at h11pc; cases h11pc
    have hpos : 0 < d.Q.length := by omega
    obtain ⟨r, hr8, hrv⟩ := h.I11_head hpos
      (by simpa [qm, hm0] using hspin.1) (by simpa [qm, hm0] using hspin.2)
    refine ⟨⟨r, ?_⟩, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl hr8, by simpa [qm, hm0] using hrv⟩
    · intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      rcases hr'.1 with hr | hr <;> simp [hr]
  · refine ⟨⟨qm, Finset.mem_singleton_self qm⟩, ?_⟩
    intro r hr
    rw [Finset.mem_singleton.1 hr]
    exact hqm_ne1

/-- Wait-spin at `q_m` (`pc q_m = line4 ∧ go q_m = false`) can occur only at `m = 0`. -/
theorem firstActiveIdx_eq_zero_of_spin {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {m : Nat} (hm : m < d.Q.length) (hm_eq : firstActiveIdx cfg d.Q = m)
    (h4 : cfg.pc d.Q[m] = .line4) (hgo : cfg.go d.Q[m] = false) : m = 0 := by
  cases m with
  | zero => rfl
  | succ m' =>
    have hpc_m' : cfg.pc d.Q[m'] = .line1 :=
      pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) (by omega)
    have hnv_m' : cfg.nodeVal (cfg.mynode d.Q[m']) = .nodeAddr (cfg.pred d.Q[m']) :=
      h.I7_aborted m' (by omega) (Or.inl hpc_m')
    rcases h.I11_succ m' hm h4 hgo with hgo_eq | ⟨_, h11pc, _⟩
    · rw [hnv_m'] at hgo_eq; cases hgo_eq
    · rw [hpc_m'] at h11pc; cases h11pc

/-! ## Section 2: `Lemma 4.3`, `Lemma 4.4`, and `Theorem 4.5` (Starvation Freedom) -/

/-- **Lemma 4.3 (Section 4.1):** For any process `p` in the Try waiting room or CS (`pc p ∈
{3,4,5,6,7}`) in a reachable configuration, `1 ≤ deltaVal cfg p` and
`deltaVal cfg p = 1 ↔ cfg.pc p = line7`. -/
theorem lemma_4_3 {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg)
    {p : Fin n} (hp : (cfg.pc p).inWaitOrCS = true) :
    1 ≤ deltaVal cfg p ∧ (deltaVal cfg p = 1 ↔ cfg.pc p = .line7) := by
  have h := mainInv_extractDecomp hreach
  obtain ⟨hi, hm, hQi, _, h1, h9, hdelta⟩ := deltaVal_eq_formula h hp
  set i := listIdx (extractDecomp cfg).Q p
  set m := firstActiveIdx cfg (extractDecomp cfg).Q
  set dm := digitF (cfg.pc (extractDecomp cfg).Q[m]) (cfg.go (extractDecomp cfg).Q[m])
  change m ≤ i at hm
  change (extractDecomp cfg).Q[i] = p at hQi
  change 1 ≤ dm at h1
  change dm ≤ 9 at h9
  change deltaVal cfg p = deltaFormula i m dm at hdelta
  have hbd := deltaFormula_bounds hm h1 h9
  rw [hdelta]
  refine ⟨by have : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by decide); omega, ?_⟩
  constructor
  · intro heq1
    have hi0 : i = 0 := by
      by_contra hne
      have hpow : 10 ≤ 10 ^ i := by
        calc 10 = 10 ^ 1 := rfl
          _ ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hm0 : m = 0 := by omega
    simp only [deltaFormula, hi0, hm0, Nat.sub_self, Nat.pow_zero, Nat.mul_one, rep3,
      Nat.mul_zero, Nat.zero_add] at heq1
    have h7 := digitF_eq_one_iff.1 heq1
    have hqeq : (extractDecomp cfg).Q[m] = p := by simpa [hm0, hi0] using hQi
    rwa [hqeq] at h7
  · intro h7
    obtain ⟨hpos, hp0⟩ := h.I10 p h7
    have hi0 : i = 0 := listIdx_eq_of_getElem h.nodupQ hpos hp0.symm
    have hm0 : m = 0 := by omega
    have hqm : (extractDecomp cfg).Q[m] = p := by simpa [hm0] using hp0.symm
    have hdm1 : dm = 1 := by simp [dm, hqm, h7, digitF]
    simp [deltaFormula, hi0, hm0, rep3, hdm1]

/-- Helper: when process `p` is in `inWaitRoom` with `abortFlag p = false`, stepping `p` keeps `p`
in `inWaitOrCS`. -/
theorem stepProc_inWaitOrCS_of_no_abort {n : Nat} {cfg : JJ18Cfg n}
    {p : Fin n} (hwait : (cfg.pc p).inWaitRoom = true)
    (hnoab : cfg.abortFlag p = false) :
    ((stepProc cfg p).cfg'.pc p).inWaitOrCS = true := by
  cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait
  · -- line3
    simp only [stepProc, hpc, stepFASPred]
    cases cfg.nodeVal (cfg.pred p)
    · simp [hnoab, PC.inWaitOrCS]
    · simp [PC.inWaitOrCS]
    · simp [hnoab, PC.inWaitOrCS]
    · simp only [hnoab, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      split_ifs <;> rfl
  · -- line4
    simp only [stepProc, hpc, hnoab, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    split_ifs <;> rfl
  · -- line5
    simp [stepProc, hpc, hnoab, PC.inWaitOrCS]
  · -- line6
    simp only [stepProc, hpc, stepFASPred]
    cases cfg.nodeVal (cfg.pred p)
    · simp [hnoab, PC.inWaitOrCS]
    · simp [PC.inWaitOrCS]
    · simp [hnoab, PC.inWaitOrCS]
    · simp only [hnoab, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      split_ifs <;> rfl

/-- Helper: stepping `π` leaves `go q` unchanged unless `π` is at Line 5 (changing `go π`) or
at Lines `8, 11` with `v π = .goAddr q`. -/
private theorem stepProc_go_unchanged {n : Nat} (cfg : JJ18Cfg n) {π q : Fin n}
    (h5 : cfg.pc π = .line5 → q ≠ π)
    (h811 : (cfg.pc π = .line8 ∨ cfg.pc π = .line11) → cfg.v π ≠ .goAddr q) :
    (stepProc cfg π).cfg'.go q = cfg.go q := by
  cases hpc : cfg.pc π
  · simp [stepProc, hpc]
  · simp [stepProc, hpc]
  · simp only [stepProc, hpc, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> rfl
  · simp [stepProc, hpc]
  · simp [stepProc, hpc, h5 hpc]
  · simp only [stepProc, hpc, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> rfl
  · simp [stepProc, hpc]
  · simp only [stepProc, hpc]
    cases hv : cfg.v π with
    | goAddr r =>
      have hne : q ≠ r := fun heq => h811 (Or.inl hpc) (by rw [hv, heq])
      simp [hne]
    | nil => rfl
    | token => rfl
    | nodeAddr _ => rfl
  · simp only [stepProc, hpc]; cases cfg.nodeVal (cfg.pred π) <;> rfl
  · simp [stepProc, hpc]
  · simp only [stepProc, hpc]
    cases hv : cfg.v π with
    | goAddr r =>
      have hne : q ≠ r := fun heq => h811 (Or.inr hpc) (by rw [hv, heq])
      simp [hne]
    | nil => rfl
    | token => rfl
    | nodeAddr _ => rfl

/-- Helper for `Lemma 4.4` Part 1 (`π ∈ promoters cfg p`) under prefix agreement `d'.Q[r] = d.Q[r]`. -/
private theorem lemma_4_4_part1 {n : Nat} {cfg : JJ18Cfg n} {d d' : QueueDecomp n} {π : Fin n}
    (h : MainInv cfg d) (h' : MainInv (stepProc cfg π).cfg' d')
    {p : Fin n} (hp_wocs : (cfg.pc p).inWaitOrCS = true)
    (hp'_wocs : ((stepProc cfg π).cfg'.pc p).inWaitOrCS = true)
    (hi_eq : listIdx d'.Q p = listIdx d.Q p)
    (hQ_eq : ∀ r (hr : r ≤ listIdx d.Q p),
      d'.Q[r]'(by
        have := (deltaVal_eq_formula h' hp'_wocs).1; omega) =
      d.Q[r]'(by
        have := (deltaVal_eq_formula h hp_wocs).1; omega))
    (hmem_prom : π ∈ promoters cfg p) :
    deltaVal (stepProc cfg π).cfg' p < deltaVal cfg p := by
  set cfg' := (stepProc cfg π).cfg'
  obtain ⟨hi, hm, hQi, hqm_ne1, h1, h9, hdelta⟩ := deltaVal_eq_formula h hp_wocs
  obtain ⟨hi', hm', hQi', hqm'_ne1, h1', h9', hdelta'⟩ := deltaVal_eq_formula h' hp'_wocs
  set i := listIdx d.Q p
  set m := firstActiveIdx cfg d.Q
  set qm := d.Q[m]
  set i' := listIdx d'.Q p
  set m' := firstActiveIdx cfg' d'.Q
  set qm' := d'.Q[m']
  have hprom : promoters cfg p =
      if cfg.pc qm = .line4 ∧ cfg.go qm = false then
        Finset.univ.filter (fun r : Fin n =>
          (cfg.pc r = .line8 ∨ cfg.pc r = .line11) ∧ cfg.v r = .goAddr qm)
      else {qm} :=
    promoters_eq_of_mainInv h p rfl (by omega)
  rw [hprom] at hmem_prom
  split_ifs at hmem_prom with hspin
  · -- Subcase 1a: `q_m` spinning at Line 4 (`go = false`), `π` at Line 8 or 11 with `v π = &go_{q_m}`
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_prom
    have hπ_ne_le : ∀ r (hr : r ≤ m), π ≠ d.Q[r]'(by omega) := by
      intro r hr heq
      by_cases hrm : r < m
      · have h1r := pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hrm
        rw [← heq] at h1r; rcases hmem_prom.1 with hr | hr <;> (rw [h1r] at hr; cases hr)
      · have hr_eq : r = m := by omega
        subst hr_eq; change π = qm at heq; rw [← heq] at hspin
        rcases hmem_prom.1 with hr | hr <;> (rw [hspin.1] at hr; cases hr)
    have hm'_eq : m' = m := by
      apply firstActiveIdx_eq_of_spec cfg' (by omega)
      · rw [hQ_eq m hm, (stepProc_other_locals cfg (hπ_ne_le m le_rfl)).1]; exact hqm_ne1
      · intro r hr
        rw [hQ_eq r (by omega), (stepProc_other_locals cfg (hπ_ne_le r (by omega))).1]
        exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hr
    have hqm'_eq : qm' = qm := by
      dsimp only [qm', qm]; simp only [hm'_eq]; exact hQ_eq m hm
    have hpc'_qm : cfg'.pc qm = .line4 := by
      rw [(stepProc_other_locals cfg (hπ_ne_le m le_rfl)).1]; exact hspin.1
    have hgo'_qm : cfg'.go qm = true := by
      dsimp only [cfg']
      rcases hmem_prom.1 with hr | hr <;> simp [stepProc, hr, hmem_prom.2]
    rw [hdelta', hdelta]
    change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
      deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
    rw [hi_eq, hm'_eq, hqm'_eq, hpc'_qm, hgo'_qm, hspin.1, hspin.2]
    exact deltaFormula_lt_of_dm_lt (by decide)
  · -- Subcase 1b: `π = q_m`!
    rw [Finset.mem_singleton] at hmem_prom
    have hπeq : π = qm := hmem_prom
    have hprev1 : ∀ r (hr : r < m), cfg'.pc (d'.Q[r]'(by omega)) = .line1 := by
      intro r hr
      have hne : π ≠ d.Q[r]'(by omega) := fun heq => by
        have := h.Q_idx_eq (by omega) (by omega) (hπeq.symm.trans heq); omega
      rw [hQ_eq r (by omega), (stepProc_other_locals cfg hne).1]
      exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hr
    have hsame_m : cfg'.pc qm ≠ .line1 → m' = m ∧ qm' = qm := fun hne1' => by
      have hm'_eq : m' = m := by
        apply firstActiveIdx_eq_of_spec cfg' (by omega)
        · rw [hQ_eq m hm]; exact hne1'
        · exact hprev1
      exact ⟨hm'_eq, by dsimp only [qm', qm]; simp only [hm'_eq]; exact hQ_eq m hm⟩
    have hne28 := h.pc_ne_line2_line8_of_mem_Q (List.getElem_mem (by omega : m < d.Q.length))
    cases hpc_qm : cfg.pc qm with
    | line1 => exact False.elim (hqm_ne1 hpc_qm)
    | line2 => exact False.elim (hne28.1 hpc_qm)
    | line8 => exact False.elim (hne28.2 hpc_qm)
    | line3 =>
      by_cases hm0 : m = 0
      · have hqm0 : qm = d.Q[0]'(by omega) := by simp [qm, hm0]
        have hpred : cfg.pred qm = d.a0 := by rw [hqm0]; exact h.I3_head (by omega)
        have htok : cfg.nodeVal d.a0 = .token :=
          (h.I9_nonempty (by omega)).1 (by rw [← hqm0]; simp [hpc_qm])
        have hpc' : cfg'.pc qm = .line7 := by
          simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, htok]
        obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rw [hpc']; decide)
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, hpc', hpc_qm]
        exact deltaFormula_lt_of_dm_lt (by simp [digitF])
      · set m0 := m - 1
        have hqm_s : qm = d.Q[m0 + 1]'(by omega) := by dsimp only [qm]; congr 1; omega
        have hpc_m0 : cfg.pc (d.Q[m0]'(by omega)) = .line1 :=
          pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) (by omega)
        have hnv_m0 : cfg.nodeVal (cfg.mynode (d.Q[m0]'(by omega))) =
            .nodeAddr (cfg.pred (d.Q[m0]'(by omega))) :=
          h.I7_aborted m0 (by omega) (Or.inl hpc_m0)
        have hpred : cfg.pred qm = cfg.mynode (d.Q[m0]'(by omega)) := by
          rw [hqm_s]; exact h.I3_succ m0 (by omega)
        have hnot_in : d.Q[m0]'(by omega) ∉ d'.Q := by
          have hnv' : cfg'.nodeVal (cfg'.mynode (d.Q[m0]'(by omega))) = .goAddr qm := by
            have hmn' : cfg'.mynode (d.Q[m0]'(by omega)) = cfg.mynode (d.Q[m0]'(by omega)) := by
              simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, hnv_m0]
            rw [hmn']; simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, hnv_m0]
          have hpc' : cfg'.pc (d.Q[m0]'(by omega)) = .line1 := by
            have hne : π ≠ d.Q[m0]'(by omega) := fun heq => by
              have := h.Q_idx_eq (by omega) (by omega) (hπeq.symm.trans heq); omega
            rw [(stepProc_other_locals cfg hne).1, hpc_m0]
          intro hmem'
          have h7' := h'.nodeVal_eq_pred_of_mem_Q_line1 hmem' hpc'
          rw [hnv'] at h7'; cases h7'
        exact False.elim (hnot_in (by rw [← hQ_eq m0 (by omega)]; exact List.getElem_mem (by omega)))
    | line6 =>
      by_cases hm0 : m = 0
      · have hqm0 : qm = d.Q[0]'(by omega) := by simp [qm, hm0]
        have hpred : cfg.pred qm = d.a0 := by rw [hqm0]; exact h.I3_head (by omega)
        have htok : cfg.nodeVal d.a0 = .token :=
          (h.I9_nonempty (by omega)).1 (by rw [← hqm0]; simp [hpc_qm])
        have hpc' : cfg'.pc qm = .line7 := by
          simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, htok]
        obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rw [hpc']; decide)
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, hpc', hpc_qm]
        exact deltaFormula_lt_of_dm_lt (by simp [digitF])
      · set m0 := m - 1
        have hqm_s : qm = d.Q[m0 + 1]'(by omega) := by dsimp only [qm]; congr 1; omega
        have hpc_m0 : cfg.pc (d.Q[m0]'(by omega)) = .line1 :=
          pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) (by omega)
        have hnv_m0 : cfg.nodeVal (cfg.mynode (d.Q[m0]'(by omega))) =
            .nodeAddr (cfg.pred (d.Q[m0]'(by omega))) :=
          h.I7_aborted m0 (by omega) (Or.inl hpc_m0)
        have hpred : cfg.pred qm = cfg.mynode (d.Q[m0]'(by omega)) := by
          rw [hqm_s]; exact h.I3_succ m0 (by omega)
        have hnot_in : d.Q[m0]'(by omega) ∉ d'.Q := by
          have hnv' : cfg'.nodeVal (cfg'.mynode (d.Q[m0]'(by omega))) = .goAddr qm := by
            have hmn' : cfg'.mynode (d.Q[m0]'(by omega)) = cfg.mynode (d.Q[m0]'(by omega)) := by
              simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, hnv_m0]
            rw [hmn']; simp [cfg', hπeq, stepProc, hpc_qm, stepFASPred, hpred, hnv_m0]
          have hpc' : cfg'.pc (d.Q[m0]'(by omega)) = .line1 := by
            have hne : π ≠ d.Q[m0]'(by omega) := fun heq => by
              have := h.Q_idx_eq (by omega) (by omega) (hπeq.symm.trans heq); omega
            rw [(stepProc_other_locals cfg hne).1, hpc_m0]
          intro hmem'
          have h7' := h'.nodeVal_eq_pred_of_mem_Q_line1 hmem' hpc'
          rw [hnv'] at h7'; cases h7'
        exact False.elim (hnot_in (by rw [← hQ_eq m0 (by omega)]; exact List.getElem_mem (by omega)))
    | line4 =>
      have hgo_true : cfg.go qm = true := by
        cases hgo : cfg.go qm
        · exact False.elim (hspin ⟨hpc_qm, hgo⟩)
        · rfl
      have hpc' : cfg'.pc qm = .line9 ∨ cfg'.pc qm = .line5 := by
        simp only [cfg', hπeq, stepProc, hpc_qm, hgo_true, Function.update_self]
        by_cases hab : cfg.abortFlag qm <;> simp [hab]
      obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rcases hpc' with hr | hr <;> simp [hr])
      rw [hdelta', hdelta]
      change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
        deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
      rw [hi_eq, hm'_eq, hqm'_eq, hpc_qm, hgo_true]
      rcases hpc' with hr | hr <;> (rw [hr]; exact deltaFormula_lt_of_dm_lt (by simp [digitF]))
    | line5 =>
      have hpc' : cfg'.pc qm = .line9 ∨ cfg'.pc qm = .line6 := by
        simp only [cfg', hπeq, stepProc, hpc_qm, Function.update_self]
        by_cases hab : cfg.abortFlag qm <;> simp [hab]
      obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rcases hpc' with hr | hr <;> simp [hr])
      rw [hdelta', hdelta]
      change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
        deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
      rw [hi_eq, hm'_eq, hqm'_eq, hpc_qm]
      rcases hpc' with hr | hr <;> (rw [hr]; exact deltaFormula_lt_of_dm_lt (by simp [digitF]))
    | line7 =>
      have hnot_in : qm ∉ d'.Q := by
        have hd7 := mainInv_step_line7 h (hπeq.symm ▸ hpc_qm)
        have heq7 : d' = ⟨cfg.mynode π, d.Q.tail⟩ := queueDecomp_unique h' hd7
        rw [heq7]
        obtain ⟨hpos, hq0⟩ := h.I10 qm hpc_qm
        cases hQ : d.Q with
        | nil => rw [hQ] at hpos; cases hpos
        | cons a as =>
          have hnd := h.nodupQ; rw [hQ, List.nodup_cons] at hnd
          simp only [hQ, List.getElem_cons_zero] at hq0
          simpa [hq0] using hnd.1
      exact False.elim (hnot_in (by dsimp only [qm]; rw [← hQ_eq m hm]; exact List.getElem_mem (by omega)))
    | line9 =>
      by_cases hm0 : m = 0
      · have hqm0 : qm = d.Q[0]'(by omega) := by simp [qm, hm0]
        have hpred : cfg.pred qm = d.a0 := by rw [hqm0]; exact h.I3_head (by omega)
        have htok : cfg.nodeVal d.a0 = .token :=
          (h.I9_nonempty (by omega)).1 (by rw [← hqm0]; simp [hpc_qm])
        have hpc' : cfg'.pc qm = .line7 := by simp [cfg', hπeq, stepProc, hpc_qm, hpred, htok]
        obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rw [hpc']; decide)
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, hpc', hpc_qm]
        exact deltaFormula_lt_of_dm_lt (by simp [digitF])
      · set m0 := m - 1
        have hqm_s : qm = d.Q[m0 + 1]'(by omega) := by dsimp only [qm]; congr 1; omega
        have hpc_m0 : cfg.pc (d.Q[m0]'(by omega)) = .line1 :=
          pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) (by omega)
        have hnv_m0 : cfg.nodeVal (cfg.mynode (d.Q[m0]'(by omega))) =
            .nodeAddr (cfg.pred (d.Q[m0]'(by omega))) :=
          h.I7_aborted m0 (by omega) (Or.inl hpc_m0)
        have hpred : cfg.pred qm = cfg.mynode (d.Q[m0]'(by omega)) := by
          rw [hqm_s]; exact h.I3_succ m0 (by omega)
        have hnot_in : d.Q[m0]'(by omega) ∉ d'.Q := by
          have hnv' : cfg'.nodeVal (cfg'.mynode (d.Q[m0]'(by omega))) = .nil := by
            have hmn' : cfg'.mynode (d.Q[m0]'(by omega)) = cfg.mynode (d.Q[m0]'(by omega)) := by
              simp [cfg', hπeq, stepProc, hpc_qm, hpred, hnv_m0]
            rw [hmn']; simp [cfg', hπeq, stepProc, hpc_qm, hpred, hnv_m0]
          have hpc' : cfg'.pc (d.Q[m0]'(by omega)) = .line1 := by
            have hne : π ≠ d.Q[m0]'(by omega) := fun heq => by
              have := h.Q_idx_eq (by omega) (by omega) (hπeq.symm.trans heq); omega
            rw [(stepProc_other_locals cfg hne).1, hpc_m0]
          intro hmem'
          have h7' := h'.nodeVal_eq_pred_of_mem_Q_line1 hmem' hpc'
          rw [hnv'] at h7'; cases h7'
        exact False.elim (hnot_in (by rw [← hQ_eq m0 (by omega)]; exact List.getElem_mem (by omega)))
    | line10 =>
      have hpc' : cfg'.pc qm = .line11 ∨ cfg'.pc qm = .line1 := by
        simp only [cfg', hπeq, stepProc, hpc_qm, Function.update_self]
        by_cases hnil : cfg.nodeVal (cfg.mynode qm) ≠ .nil <;> simp [hnil]
      rcases hpc' with h11' | h1'
      · obtain ⟨hm'_eq, hqm'_eq⟩ := hsame_m (by rw [h11']; decide)
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, h11', hpc_qm]
        exact deltaFormula_lt_of_dm_lt (by simp [digitF])
      · have hmm' : m < m' := by
          by_contra hle
          by_cases hlt : m' < m
          · exact hqm'_ne1 (hprev1 m' hlt)
          · have heqm : m' = m := by omega
            have h1m : cfg'.pc qm' = .line1 := by
              dsimp only [qm']; simp only [heqm]; rw [hQ_eq m hm]; exact h1'
            exact hqm'_ne1 h1m
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hpc_qm]
        exact deltaFormula_lt_of_drop_to_line1 hmm' (by omega) (by simp [digitF]) h9'
    | line11 =>
      have hpc' : cfg'.pc qm = .line1 := by
        obtain ⟨q, hvq⟩ := h.I11_v qm (Or.inr hpc_qm)
        simp [cfg', hπeq, stepProc, hpc_qm, hvq]
      have hmm' : m < m' := by
        by_contra hle
        by_cases hlt : m' < m
        · exact hqm'_ne1 (hprev1 m' hlt)
        · have heqm : m' = m := by omega
          have h1m : cfg'.pc qm' = .line1 := by
            dsimp only [qm']; simp only [heqm]; rw [hQ_eq m hm]; exact hpc'
          exact hqm'_ne1 h1m
      rw [hdelta', hdelta]
      change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
        deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
      rw [hi_eq, hpc_qm]
      exact deltaFormula_lt_of_drop_to_line1 hmm' (by omega) (by simp [digitF]) h9'

/-- Helper for `Lemma 4.4` Part 2 (`π ∉ promoters cfg p`) under prefix agreement. -/
private theorem lemma_4_4_part2 {n : Nat} {cfg : JJ18Cfg n} {d d' : QueueDecomp n} {π : Fin n}
    (h : MainInv cfg d) (h' : MainInv (stepProc cfg π).cfg' d')
    {p : Fin n} (hp_wocs : (cfg.pc p).inWaitOrCS = true)
    (hp'_wocs : ((stepProc cfg π).cfg'.pc p).inWaitOrCS = true)
    (hi_eq : listIdx d'.Q p = listIdx d.Q p)
    (hQ_eq : ∀ r (hr : r ≤ listIdx d.Q p),
      d'.Q[r]'(by
        have := (deltaVal_eq_formula h' hp'_wocs).1; omega) =
      d.Q[r]'(by
        have := (deltaVal_eq_formula h hp_wocs).1; omega))
    (hnot_prom : π ∉ promoters cfg p) :
    deltaVal (stepProc cfg π).cfg' p < deltaVal cfg p ∨
      (deltaVal (stepProc cfg π).cfg' p = deltaVal cfg p ∧
        promoters (stepProc cfg π).cfg' p = promoters cfg p) := by
  set cfg' := (stepProc cfg π).cfg'
  obtain ⟨hi, hm, hQi, hqm_ne1, h1, h9, hdelta⟩ := deltaVal_eq_formula h hp_wocs
  obtain ⟨hi', hm', hQi', hqm'_ne1, h1', h9', hdelta'⟩ := deltaVal_eq_formula h' hp'_wocs
  set i := listIdx d.Q p
  set m := firstActiveIdx cfg d.Q
  set qm := d.Q[m]
  set i' := listIdx d'.Q p
  set m' := firstActiveIdx cfg' d'.Q
  set qm' := d'.Q[m']
  have hprom : promoters cfg p =
      if cfg.pc qm = .line4 ∧ cfg.go qm = false then
        Finset.univ.filter (fun r : Fin n =>
          (cfg.pc r = .line8 ∨ cfg.pc r = .line11) ∧ cfg.v r = .goAddr qm)
      else {qm} :=
    promoters_eq_of_mainInv h p rfl (by omega)
  by_cases hlt_m : ∃ (j : Nat) (_hj : j < m), d.Q[j]'(by omega) = π
  · -- Subcase 2a: `π = d.Q[j]` (`j < m`), reclaims at Line 1 (`1 → 3`), strictly decreases!
    obtain ⟨j, hj_lt, hQj⟩ := hlt_m
    have hpc_π : cfg.pc π = .line1 := by
      rw [← hQj]; exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hj_lt
    have hnv_π : cfg.nodeVal (cfg.mynode π) = .nodeAddr (cfg.pred π) := by
      rw [← hQj]; exact h.I7_aborted j (by omega) (Or.inl (hQj ▸ hpc_π))
    have hpc'_π : cfg'.pc π = .line3 := by simp [cfg', stepProc, hpc_π, hnv_π]
    have hm'_eq : m' = j := by
      apply firstActiveIdx_eq_of_spec cfg' (by omega)
      · rw [hQ_eq j (by omega), hQj, hpc'_π]; decide
      · intro r hr
        have hne : π ≠ d.Q[r]'(by omega) := fun heq => by
          have := h.Q_idx_eq (by omega) (by omega) (hQj.trans heq); omega
        rw [hQ_eq r (by omega), (stepProc_other_locals cfg hne).1]
        exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) (by omega)
    have hqm'_eq : qm' = π := by
      dsimp only [qm']; simp only [hm'_eq]; rw [hQ_eq j (by omega), hQj]
    left
    rw [hdelta', hdelta]
    change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
      deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
    rw [hi_eq, hm'_eq, hqm'_eq, hpc'_π]
    exact deltaFormula_lt_of_reclaim hj_lt hm h1
  · by_cases hπ_qm : π = qm
    · -- Subcase 2b: `π = qm ∉ promoters cfg p`, so `cfg.pc qm = line4 ∧ cfg.go qm = false`!
      have hπeq : π = qm := hπ_qm
      have hspin : cfg.pc qm = .line4 ∧ cfg.go qm = false := by
        by_contra hns
        exact hnot_prom (by rw [hprom]; simp [hns, hπeq])
      have hprev1 : ∀ r (hr : r < m), cfg'.pc (d'.Q[r]'(by omega)) = .line1 := by
        intro r hr
        have hne : π ≠ d.Q[r]'(by omega) := fun heq => by
          have := h.Q_idx_eq (by omega) (by omega) (hπeq.symm.trans heq); omega
        rw [hQ_eq r (by omega), (stepProc_other_locals cfg hne).1]
        exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hr
      by_cases hab : cfg.abortFlag qm = true
      · have hpc' : cfg'.pc qm = .line9 := by simp [cfg', hπeq, stepProc, hspin.1, hab]
        have hm'_eq : m' = m := by
          apply firstActiveIdx_eq_of_spec cfg' (by omega)
          · rw [hQ_eq m hm, hpc']; decide
          · exact hprev1
        have hqm'_eq : qm' = qm := by
          dsimp only [qm', qm]; simp only [hm'_eq]; exact hQ_eq m hm
        left
        rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) <
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, hpc', hspin.1, hspin.2]
        exact deltaFormula_lt_of_dm_lt (by simp [digitF])
      · have habF : cfg.abortFlag qm = false := Bool.eq_false_iff.2 hab
        have hpc_all : cfg'.pc = cfg.pc := by
          funext r; by_cases hr : r = qm
          · subst hr; simp [cfg', hπeq, stepProc, hspin.1, hspin.2, habF]
          · exact (stepProc_other_locals cfg (hπeq.symm ▸ Ne.symm hr)).1
        have hgo_all : cfg'.go = cfg.go := by simp [cfg', hπeq, stepProc, hspin.1]
        have hv_all : cfg'.v = cfg.v := by simp [cfg', hπeq, stepProc, hspin.1]
        have hm'_eq : m' = m := by
          apply firstActiveIdx_eq_of_spec cfg' (by omega)
          · rw [hQ_eq m hm, hpc_all]; exact hqm_ne1
          · exact hprev1
        have hqm'_eq : qm' = qm := by
          dsimp only [qm', qm]; simp only [hm'_eq]; exact hQ_eq m hm
        right
        constructor
        · rw [hdelta', hdelta]
          change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) =
            deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
          rw [hi_eq, hm'_eq, hqm'_eq, hpc_all, hgo_all]
        · rw [promoters_eq_of_mainInv h' p rfl (by omega : m' < d'.Q.length),
            promoters_eq_of_mainInv h p rfl (by omega : m < d.Q.length)]
          have hq_raw : d'.Q[firstActiveIdx cfg' d'.Q]'(by omega) =
              d.Q[firstActiveIdx cfg d.Q]'(by omega) := hqm'_eq
          rw [hq_raw, hpc_all, hgo_all, hv_all]
    · -- Subcase 2c: `π ≠ d.Q[r]` for all `r ≤ m`! Both `deltaVal` and `promoters` preserved!
      have hπ_ne_qm : π ≠ qm := hπ_qm
      have hπ_ne_le : ∀ r (hr : r ≤ m), π ≠ d.Q[r]'(by omega) := by
        intro r hr heq
        by_cases hrm : r < m
        · exact hlt_m ⟨r, hrm, heq.symm⟩
        · have hr_eq : r = m := by omega
          subst hr_eq; exact hπ_ne_qm heq
      have hm'_eq : m' = m := by
        apply firstActiveIdx_eq_of_spec cfg' (by omega)
        · rw [hQ_eq m hm, (stepProc_other_locals cfg (hπ_ne_le m le_rfl)).1]; exact hqm_ne1
        · intro r hr
          rw [hQ_eq r (by omega), (stepProc_other_locals cfg (hπ_ne_le r (by omega))).1]
          exact pc_eq_line1_of_lt_firstActiveIdx cfg (by omega) hr
      have hqm'_eq : qm' = qm := by
        dsimp only [qm', qm]; simp only [hm'_eq]; exact hQ_eq m hm
      have hpc'_qm : cfg'.pc qm = cfg.pc qm :=
        (stepProc_other_locals cfg (hπ_ne_le m le_rfl)).1
      have hgo_or_eq :
          (cfg.pc qm = .line4 ∧ cfg.go qm = false → cfg'.go qm = false) ∧
          digitF (cfg'.pc qm) (cfg'.go qm) = digitF (cfg.pc qm) (cfg.go qm) := by
        have hgo_same : cfg.pc qm = .line4 ∧ cfg.go qm = false → cfg'.go qm = cfg.go qm := by
          intro hspin
          apply stepProc_go_unchanged cfg
          · intro _; exact hπ_ne_qm.symm
          · intro h811 hv
            exact hnot_prom (by rw [hprom]; simp [hspin, h811, hv])
        refine ⟨fun hspin => (hgo_same hspin).trans hspin.2, ?_⟩
        rw [hpc'_qm]
        cases hpc_qm : cfg.pc qm
        case line4 =>
          cases hgo_qm : cfg.go qm
          · rw [hgo_same ⟨hpc_qm, hgo_qm⟩, hgo_qm]
          · have hgt : cfg'.go qm = true := by
              cases hpc_π : cfg.pc π
              · simp [cfg', stepProc, hpc_π, hgo_qm]
              · simp [cfg', stepProc, hpc_π, hgo_qm]
              · simp only [cfg', stepProc, hpc_π, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo_qm
              · simp [cfg', stepProc, hpc_π, hgo_qm]
              · simp [cfg', stepProc, hpc_π, hπ_ne_qm.symm, hgo_qm]
              · simp only [cfg', stepProc, hpc_π, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo_qm
              · simp [cfg', stepProc, hpc_π, hgo_qm]
              · simp only [cfg', stepProc, hpc_π]
                cases cfg.v π with
                | goAddr r => by_cases hqr : qm = r <;> simp [hqr, hgo_qm]
                | _ => exact hgo_qm
              · simp only [cfg', stepProc, hpc_π]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo_qm
              · simp [cfg', stepProc, hpc_π, hgo_qm]
              · simp only [cfg', stepProc, hpc_π]
                cases cfg.v π with
                | goAddr r => by_cases hqr : qm = r <;> simp [hqr, hgo_qm]
                | _ => exact hgo_qm
            rw [hgt]
        all_goals rfl
      right
      constructor
      · rw [hdelta', hdelta]
        change deltaFormula i' m' (digitF (cfg'.pc qm') (cfg'.go qm')) =
          deltaFormula i m (digitF (cfg.pc qm) (cfg.go qm))
        rw [hi_eq, hm'_eq, hqm'_eq, hgo_or_eq.2]
      · rw [promoters_eq_of_mainInv h' p rfl (by omega : m' < d'.Q.length),
          promoters_eq_of_mainInv h p rfl (by omega : m < d.Q.length)]
        have hq_raw : d'.Q[firstActiveIdx cfg' d'.Q]'(by omega) = qm := hqm'_eq
        have hq_raw0 : d.Q[firstActiveIdx cfg d.Q]'(by omega) = qm := rfl
        rw [hq_raw, hq_raw0, hpc'_qm]
        by_cases hspin : cfg.pc qm = .line4 ∧ cfg.go qm = false
        · have hspin' : cfg.pc qm = .line4 ∧ cfg'.go qm = false :=
            ⟨hspin.1, hgo_or_eq.1 hspin⟩
          simp only [hspin'.1, hspin'.2, hspin.2, and_self, ite_true]
          have hm0 : m = 0 := firstActiveIdx_eq_zero_of_spin h (by omega) rfl hspin.1 hspin.2
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hrπ : r = π
          · subst r
            constructor
            · intro ⟨h811', hv'⟩
              exfalso
              cases hpc_π : cfg.pc π with
              | line7 =>
                obtain ⟨_, hπ0⟩ := h.I10 π hpc_π
                have hqm0 : qm = d.Q[0]'(by omega) := by simp [qm, hm0]
                exact hπ_qm (hπ0.trans hqm0.symm)
              | line10 =>
                have hv_eq : cfg.nodeVal (cfg.mynode π) = .goAddr qm := by
                  simpa [cfg', stepProc, hpc_π] using hv'
                have hmem_π : π ∈ d.Q := h.mem_Q_of_inQueueActive (by simp [hpc_π, PC.inQueueActive])
                obtain ⟨k, hk, hQk⟩ := h.exists_idx_of_mem hmem_π
                by_cases hlast : k + 1 = d.Q.length
                · have hnil := h.I7_last_active k hk hlast (by simp [hQk, hpc_π, PC.inQueueActive])
                  rw [hQk, hv_eq] at hnil; cases hnil
                · rcases h.I7_mid_active k (by omega) (by simp [hQk, hpc_π, PC.inQueueActive]) with hnil | hgo
                  · rw [hQk, hv_eq] at hnil; cases hnil
                  · rw [hQk, hv_eq] at hgo
                    injection hgo with hqeq
                    have hqm0 : qm = d.Q[0]'(by omega) := by simp [qm, hm0]
                    have := h.Q_idx_eq (by omega) (by omega) (hqm0.symm.trans hqeq)
                    omega
              | line1 =>
                simp only [cfg', stepProc, hpc_π, Function.update_self] at h811'
                split_ifs at h811' <;> simp at h811'
              | line2 => simp [cfg', stepProc, hpc_π] at h811'
              | line3 =>
                simp only [cfg', stepProc, hpc_π, stepFASPred] at h811'
                cases hnv : cfg.nodeVal (cfg.pred π) <;> cases hab : cfg.abortFlag π <;>
                  simp [hnv, hab] at h811'
                split_ifs at h811' <;> simp at h811'
              | line4 =>
                simp only [cfg', stepProc, hpc_π, Function.update_self] at h811'
                split_ifs at h811' <;> simp at h811'
              | line5 =>
                simp only [cfg', stepProc, hpc_π, Function.update_self] at h811'
                split_ifs at h811' <;> simp at h811'
              | line6 =>
                simp only [cfg', stepProc, hpc_π, stepFASPred] at h811'
                cases hnv : cfg.nodeVal (cfg.pred π) <;> cases hab : cfg.abortFlag π <;>
                  simp [hnv, hab] at h811'
                split_ifs at h811' <;> simp at h811'
              | line8 =>
                simp only [cfg', stepProc, hpc_π] at h811'
                cases hv : cfg.v π <;> simp [hv] at h811'
              | line9 =>
                simp only [cfg', stepProc, hpc_π] at h811'
                cases hnv : cfg.nodeVal (cfg.pred π) <;> simp [hnv] at h811'
              | line11 =>
                simp only [cfg', stepProc, hpc_π] at h811'
                cases hv : cfg.v π <;> simp [hv] at h811'
            · intro hmem0
              exact False.elim (hnot_prom (by rw [hprom]; simp [hspin, hmem0]))
          · have hloc := stepProc_other_locals cfg (Ne.symm hrπ)
            rw [hloc.1, hloc.2.2.2.1]
        · have hns' : ¬(cfg.pc qm = .line4 ∧ cfg'.go qm = false) := by
            intro ⟨h4, hgoF⟩
            apply hspin
            refine ⟨h4, ?_⟩
            cases hgo0 : cfg.go qm
            · rfl
            · have hgt : cfg'.go qm = true := by
                cases hpc_π : cfg.pc π
                · simp [cfg', stepProc, hpc_π, hgo0]
                · simp [cfg', stepProc, hpc_π, hgo0]
                · simp only [cfg', stepProc, hpc_π, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo0
                · simp [cfg', stepProc, hpc_π, hgo0]
                · simp [cfg', stepProc, hpc_π, hπ_ne_qm.symm, hgo0]
                · simp only [cfg', stepProc, hpc_π, stepFASPred]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo0
                · simp [cfg', stepProc, hpc_π, hgo0]
                · simp only [cfg', stepProc, hpc_π]
                  cases cfg.v π with
                  | goAddr r => by_cases hqr : qm = r <;> simp [hqr, hgo0]
                  | _ => exact hgo0
                · simp only [cfg', stepProc, hpc_π]; cases cfg.nodeVal (cfg.pred π) <;> exact hgo0
                · simp [cfg', stepProc, hpc_π, hgo0]
                · simp only [cfg', stepProc, hpc_π]
                  cases cfg.v π with
                  | goAddr r => by_cases hqr : qm = r <;> simp [hqr, hgo0]
                  | _ => exact hgo0
              rw [hgt] at hgoF; cases hgoF
          simp only [eq_false hns', eq_false hspin, ite_false]

/-- **Lemma 4.4 (Appendix B, repaired with `f(11) = 4`):**
Suppose `p` is in the Try waiting room (`pc p ∈ {3,4,5,6}`) in a reachable configuration `cfg`,
and process `π` executes `.step π` without `p` aborting (`π = p → cfg.abortFlag p = false`).
Let `cfg' = (stepProc cfg π).cfg'`. Then:
1. `π ∈ promoters cfg p → deltaVal cfg' p < deltaVal cfg p`,
2. `π ∉ promoters cfg p → deltaVal cfg' p < deltaVal cfg p ∨
     (deltaVal cfg' p = deltaVal cfg p ∧ promoters cfg' p = promoters cfg p)`. -/
theorem lemma_4_4 {n : Nat} {cfg : JJ18Cfg n} (hreach : Reachable cfg)
    {p : Fin n} (hwait : (cfg.pc p).inWaitRoom = true)
    (π : Fin n) (hnoab : π = p → cfg.abortFlag p = false) :
    let cfg' := (stepProc cfg π).cfg'
    (cfg'.pc p).inWaitOrCS = true ∧
    (π ∈ promoters cfg p → deltaVal cfg' p < deltaVal cfg p) ∧
    (π ∉ promoters cfg p →
      deltaVal cfg' p < deltaVal cfg p ∨
        (deltaVal cfg' p = deltaVal cfg p ∧ promoters cfg' p = promoters cfg p)) := by
  intro cfg'
  have h := mainInv_extractDecomp hreach
  set d := extractDecomp cfg
  have hreach' : Reachable cfg' := hreach.step (.step π)
  have h' := mainInv_extractDecomp hreach'
  set d' := extractDecomp cfg'
  have hp_wocs : (cfg.pc p).inWaitOrCS = true := by
    cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom, PC.inWaitOrCS] at hwait ⊢
  have hp'_wocs : (cfg'.pc p).inWaitOrCS = true := by
    by_cases hπp : π = p
    · subst hπp; exact stepProc_inWaitOrCS_of_no_abort hwait (hnoab rfl)
    · rw [(stepProc_other_locals cfg hπp).1]; exact hp_wocs
  refine ⟨hp'_wocs, ?_⟩
  obtain ⟨hi, hm, hQi, _, h1, h9, hdelta⟩ := deltaVal_eq_formula h hp_wocs
  obtain ⟨hi', hm', hQi', _, h1', h9', hdelta'⟩ := deltaVal_eq_formula h' hp'_wocs
  set i := listIdx d.Q p
  set i' := listIdx d'.Q p
  change d.Q[i] = p at hQi
  change d'.Q[i'] = p at hQi'
  obtain ⟨d'', hd'', hcls⟩ := mainInv_stepAct_classified h (.step π)
  have hd'_eq : d' = d'' := queueDecomp_unique h' hd''
  have hQ_cls : d'.Q = d.Q ∨
      (∃ r : Fin n, r ∉ d.Q ∧ d'.Q = d.Q ++ [r]) ∨
      (∃ r : Fin n, cfg.pc r = .line7 ∧ d.Q = r :: d'.Q) ∨
      (∃ (j : Nat) (_hj1 : j + 1 < d.Q.length),
        (cfg.pc d.Q[j] = .line1 ∨ cfg.pc d.Q[j] = .line11) ∧ d'.Q = d.Q.eraseIdx j) := by
    rw [hd'_eq]; exact hcls
  by_cases hi_lt : i' < i
  · have hlt : deltaVal cfg' p < deltaVal cfg p := by
      rw [hdelta', hdelta]
      exact deltaFormula_lt_of_i_lt hi_lt hm' h1' h9' hm h1 h9
    exact ⟨fun _ => hlt, fun _ => Or.inl hlt⟩
  · have hpref : i' = i ∧ ∀ r (hr : r ≤ i),
        d'.Q[r]'(by omega) = d.Q[r]'(by omega) := by
      have hp_ne7 : cfg.pc p ≠ .line7 := by
        cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
      have hp_ne1 : cfg.pc p ≠ .line1 := by
        cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
      have hp_ne11 : cfg.pc p ≠ .line11 := by
        cases hpc : cfg.pc p <;> simp [hpc, PC.inWaitRoom] at hwait ⊢
      rcases hQ_cls with hEq | ⟨r, _, hApp⟩ | ⟨r, hr7, hCons⟩ | ⟨j, hj1, hqj_ab, hErase⟩
      · have hi_eq : i' = i := by simp [i', i, hEq]
        refine ⟨hi_eq, fun k hk => by simp [hEq]⟩
      · have hi_eq : i' = i := by
          apply listIdx_eq_of_getElem h'.nodupQ (by rw [hApp]; simp; omega)
          simp only [hApp, List.getElem_append_left hi, hQi]
        refine ⟨hi_eq, fun k hk => ?_⟩
        simp [hApp, List.getElem_append_left (by omega : k < d.Q.length)]
      · have hp_ne_r : p ≠ r := fun heq => hp_ne7 (heq ▸ hr7)
        by_cases hi0 : i = 0
        · have h0 : d.Q[0]'(by omega) = r := by simp [hCons]
          have hp0 : d.Q[0]'(by omega) = p := by simpa [hi0] using hQi
          exact False.elim (hp_ne_r (hp0.symm.trans h0))
        · have hi'_eq : i' = i - 1 := by
            apply listIdx_eq_of_getElem h'.nodupQ (by simp [hCons] at hi; omega)
            have hsub : (i - 1) + 1 = i := by omega
            have hget : d.Q[(i - 1) + 1]'(by omega) = p := by simpa [hsub] using hQi
            simpa [hCons] using hget
          omega
      · have hj : j < d.Q.length := by omega
        have hp_ne_qj : p ≠ d.Q[j] := fun heq => by
          rcases hqj_ab with h1 | h11
          · exact hp_ne1 (heq ▸ h1)
          · exact hp_ne11 (heq ▸ h11)
        have hij : j ≠ i := fun heq => by subst heq; exact hp_ne_qj hQi.symm
        by_cases hji : j < i
        · have hlen : (d.Q.eraseIdx j).length = d.Q.length - 1 := List.length_eraseIdx_of_lt hj
          have hi'_eq : i' = i - 1 := by
            apply listIdx_eq_of_getElem h'.nodupQ (by rw [hErase]; omega)
            simp only [hErase]
            rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
            have : i - 1 + 1 = i := by omega
            simp only [this]; exact hQi
          omega
        · have hij_gt : i < j := by omega
          have hlen : (d.Q.eraseIdx j).length = d.Q.length - 1 := List.length_eraseIdx_of_lt hj
          have hi'_eq : i' = i := by
            apply listIdx_eq_of_getElem h'.nodupQ (by rw [hErase]; omega)
            simp only [hErase]
            rw [List.getElem_eraseIdx_of_lt (by omega) hij_gt]; exact hQi
          refine ⟨hi'_eq, fun k hk => ?_⟩
          simp only [hErase]
          exact List.getElem_eraseIdx_of_lt (by omega) (by omega)
    exact ⟨lemma_4_4_part1 h h' hp_wocs hp'_wocs hpref.1 hpref.2,
      lemma_4_4_part2 h h' hp_wocs hp'_wocs hpref.1 hpref.2⟩

/-- Environment abort signal `.abort q` leaves `deltaVal cfg p` and `promoters cfg p` unchanged. -/
theorem stepAct_abort_preserves_delta_promoters {n : Nat} (cfg : JJ18Cfg n) (p q : Fin n) :
    deltaVal (stepAct cfg (.abort q)).cfg' p = deltaVal cfg p ∧
      promoters (stepAct cfg (.abort q)).cfg' p = promoters cfg p := by
  have hQ : extractQueue (stepAct cfg (.abort q)).cfg' = extractQueue cfg := by
    have haux : ∀ fuel cur acc,
        extractQueueAux (stepAct cfg (.abort q)).cfg' fuel cur acc =
          extractQueueAux cfg fuel cur acc := by
      intro fuel; induction fuel with
      | zero => intros; rfl
      | succ f ih =>
        intro cur acc
        have ho : ownerOfNode (stepAct cfg (.abort q)).cfg' cur = ownerOfNode cfg cur := rfl
        simp only [extractQueueAux, ho]
        cases ownerOfNode cfg cur
        · rfl
        · exact ih _ _
    exact haux _ _ _
  have hfa : ∀ Q, firstActiveIdx (stepAct cfg (.abort q)).cfg' Q = firstActiveIdx cfg Q := by
    intro Q; induction Q with
    | nil => rfl
    | cons a t ih =>
      have hpc : (stepAct cfg (.abort q)).cfg'.pc a = cfg.pc a := rfl
      simp only [firstActiveIdx, hpc, ih]
  constructor
  · unfold deltaVal; simp only [hQ, hfa]; rfl
  · unfold promoters; simp only [hQ, hfa]; rfl

/-- Configuration reached after `t` actions of an infinite schedule `S : Nat → SchedAct n`. -/
def execPrefix {n : Nat} (S : Nat → SchedAct n) : Nat → JJ18Cfg n
  | 0 => initCfg n
  | t + 1 => (stepAct (execPrefix S t) (S t)).cfg'

/-- Every configuration `execPrefix S t` is reachable from `initCfg n`. -/
theorem execPrefix_reachable {n : Nat} (S : Nat → SchedAct n) (t : Nat) :
    Reachable (execPrefix S t) := by
  induction t with
  | zero => exact reachable_init n
  | succ t ih => exact ih.step (S t)

/-- Fairness of an infinite schedule `S`: every process currently outside Remainder (`pc r ≠ line1`)
eventually takes a `.step r` action. -/
def FairSchedule {n : Nat} (S : Nat → SchedAct n) : Prop :=
  ∀ (t : Nat) (r : Fin n), (execPrefix S t).pc r ≠ .line1 → ∃ t' : Nat, t ≤ t' ∧ S t' = .step r

/-- **Theorem 4.5 (Starvation Freedom, Section 4.1):** Under any fair infinite schedule `S`, if
process `p` is in the Try waiting room at time `t₀` with `abortFlag p = false` and receives no
`.abort p` signal from `t₀` onward, then `p` eventually enters the CS (`pc p = line7`). -/
theorem theorem_4_5_starvation_freedom {n : Nat} (S : Nat → SchedAct n)
    (hfair : FairSchedule S) (p : Fin n) (t₀ : Nat)
    (hwait : ((execPrefix S t₀).pc p).inWaitRoom = true)
    (haf : (execPrefix S t₀).abortFlag p = false)
    (hnoab : ∀ t, t₀ ≤ t → S t ≠ .abort p) :
    ∃ t : Nat, t₀ ≤ t ∧ (execPrefix S t).pc p = .line7 := by
  suffices hstrong : ∀ (D : Nat) (t : Nat),
      t₀ ≤ t →
      ((execPrefix S t).pc p).inWaitOrCS = true →
      (execPrefix S t).abortFlag p = false →
      deltaVal (execPrefix S t) p ≤ D →
      ∃ t' : Nat, t ≤ t' ∧ (execPrefix S t').pc p = .line7 by
    obtain ⟨t', ht', h7⟩ := hstrong (deltaVal (execPrefix S t₀) p) t₀ le_rfl
      (by cases hpc : (execPrefix S t₀).pc p <;> simp [hpc, PC.inWaitRoom, PC.inWaitOrCS] at hwait ⊢)
      haf le_rfl
    exact ⟨t', ht', h7⟩
  intro D
  induction D with
  | zero =>
    intro t _ hw _ hle
    have h1 := (lemma_4_3 (execPrefix_reachable S t) hw).1
    omega
  | succ D ih =>
    intro t ht hw haf_t hle
    by_cases h7 : (execPrefix S t).pc p = .line7
    · exact ⟨t, le_rfl, h7⟩
    · have hwait_t : ((execPrefix S t).pc p).inWaitRoom = true := by
        cases hpc : (execPrefix S t).pc p <;> simp [hpc, PC.inWaitOrCS, PC.inWaitRoom] at hw h7 ⊢
      have ht_reach := execPrefix_reachable S t
      have ht_inv := mainInv_extractDecomp ht_reach
      obtain ⟨⟨r, hr_mem⟩, hact⟩ := promoters_nonempty_and_active ht_inv hwait_t
      have hr_ne1 : (execPrefix S t).pc r ≠ .line1 := hact r hr_mem
      obtain ⟨t₁, ht₁_ge, hSt₁⟩ := hfair t r hr_ne1
      -- Walk from `t` to `t₁`: either `deltaVal` already dropped `≤ D` at some step `≤ t₁`, or
      -- it drops at `t₁ → t₁ + 1`!
      have hwalk : ∀ (k : Nat), t + k ≤ t₁ →
          (∃ u, t ≤ u ∧ u ≤ t + k ∧
            ((execPrefix S u).pc p).inWaitOrCS = true ∧
            (execPrefix S u).abortFlag p = false ∧
            deltaVal (execPrefix S u) p ≤ D) ∨
          (((execPrefix S (t + k)).pc p).inWaitRoom = true ∧
            (execPrefix S (t + k)).abortFlag p = false ∧
            deltaVal (execPrefix S (t + k)) p = deltaVal (execPrefix S t) p ∧
            promoters (execPrefix S (t + k)) p = promoters (execPrefix S t) p) := by
        intro k
        induction k with
        | zero =>
          intro _; right; exact ⟨hwait_t, haf_t, rfl, rfl⟩
        | succ k ihk =>
          intro hkle
          rcases ihk (by omega) with ⟨u, htu, huk, huw, huaf, hud⟩ | ⟨hkw, hkaf, hkd, hkp⟩
          · exact Or.inl ⟨u, htu, by omega, huw, huaf, hud⟩
          · have hstep_eq : execPrefix S (t + (k + 1)) =
                (stepAct (execPrefix S (t + k)) (S (t + k))).cfg' := rfl
            cases hS : S (t + k) with
            | abort q =>
              have hqp : q ≠ p := fun heq => hnoab (t + k) (by omega) (by rw [hS, heq])
              have hloc := stepAct_abort_other (execPrefix S (t + k)) hqp
              have hdp := stepAct_abort_preserves_delta_promoters (execPrefix S (t + k)) p q
              right
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hstep_eq, hS, hloc.1]; exact hkw
              · rw [hstep_eq, hS, hloc.2.2.2.2.1]; exact hkaf
              · rw [hstep_eq, hS, hdp.1, hkd]
              · rw [hstep_eq, hS, hdp.2, hkp]
            | step π =>
              have hl44 := lemma_4_4 (execPrefix_reachable S (t + k)) hkw π (fun _ => hkaf)
              have haf' : (execPrefix S (t + (k + 1))).abortFlag p = false := by
                rw [hstep_eq, hS]; dsimp only [stepAct]
                by_cases hπp : π = p
                · subst π
                  cases hpc : (execPrefix S (t + k)).pc p <;>
                    simp [hpc, PC.inWaitRoom] at hkw
                  · simp only [stepProc, hpc, stepFASPred]
                    cases (execPrefix S (t + k)).nodeVal ((execPrefix S (t + k)).pred p) <;> simp
                  · simp [stepProc, hpc]
                  · simp [stepProc, hpc]
                  · simp only [stepProc, hpc, stepFASPred]
                    cases (execPrefix S (t + k)).nodeVal ((execPrefix S (t + k)).pred p) <;> simp
                · exact (stepProc_other_locals _ hπp).2.2.2.2.1.trans hkaf
              by_cases hπin : π ∈ promoters (execPrefix S (t + k)) p
              · have hlt := hl44.2.1 hπin
                left
                refine ⟨t + (k + 1), by omega, le_rfl, ?_, haf', ?_⟩
                · rw [hstep_eq, hS]; exact hl44.1
                · rw [hstep_eq, hS]; dsimp only [stepAct]; omega
              · rcases hl44.2.2 hπin with hlt | ⟨heqd, heqp⟩
                · left
                  refine ⟨t + (k + 1), by omega, le_rfl, ?_, haf', ?_⟩
                  · rw [hstep_eq, hS]; exact hl44.1
                  · rw [hstep_eq, hS]; dsimp only [stepAct]; omega
                · by_cases h7' : (execPrefix S (t + (k + 1))).pc p = .line7
                  · have hd1 : deltaVal (execPrefix S (t + (k + 1))) p = 1 :=
                      (lemma_4_3 (execPrefix_reachable S (t + (k + 1)))
                        (by rw [hstep_eq, hS]; exact hl44.1)).2.2 h7'
                    have hdgt : 1 < deltaVal (execPrefix S t) p := by
                      have h1' := (lemma_4_3 ht_reach hw).1
                      have hne1' : deltaVal (execPrefix S t) p ≠ 1 := fun heq =>
                        h7 ((lemma_4_3 ht_reach hw).2.1 heq)
                      omega
                    have hcontr : deltaVal (execPrefix S (t + (k + 1))) p =
                        deltaVal (execPrefix S t) p := by
                      rw [hstep_eq, hS]; exact heqd.trans hkd
                    omega
                  · right
                    have hw' : ((execPrefix S (t + (k + 1))).pc p).inWaitRoom = true := by
                      have hwocs' : ((execPrefix S (t + (k + 1))).pc p).inWaitOrCS = true := by
                        rw [hstep_eq, hS]; exact hl44.1
                      cases hpc : (execPrefix S (t + (k + 1))).pc p <;>
                        simp [hpc, PC.inWaitOrCS, PC.inWaitRoom] at hwocs' h7' ⊢
                    exact ⟨hw', haf', by rw [hstep_eq, hS]; exact heqd.trans hkd,
                      by rw [hstep_eq, hS]; exact heqp.trans hkp⟩
      rcases hwalk (t₁ - t) (by omega) with ⟨u, htu, _, huw, huaf, hud⟩ | ⟨hw1, haf1, hd1, hp1⟩
      · obtain ⟨t', ht', h7'⟩ := ih u (by omega) huw huaf hud
        exact ⟨t', by omega, h7'⟩
      · have htk : t + (t₁ - t) = t₁ := by omega
        rw [htk] at hw1 haf1 hd1 hp1
        have hl44 := lemma_4_4 (execPrefix_reachable S t₁) hw1 r (fun _ => haf1)
        have hlt := hl44.2.1 (hp1.symm ▸ hr_mem)
        have hstep1 : execPrefix S (t₁ + 1) = (stepProc (execPrefix S t₁) r).cfg' := by
          simp [execPrefix, hSt₁, stepAct]
        have haf1' : (execPrefix S (t₁ + 1)).abortFlag p = false := by
          rw [hstep1]
          by_cases hrp : r = p
          · subst r
            cases hpc : (execPrefix S t₁).pc p <;> simp [hpc, PC.inWaitRoom] at hw1
            · simp only [stepProc, hpc, stepFASPred]
              cases (execPrefix S t₁).nodeVal ((execPrefix S t₁).pred p) <;> simp
            · simp [stepProc, hpc]
            · simp [stepProc, hpc]
            · simp only [stepProc, hpc, stepFASPred]
              cases (execPrefix S t₁).nodeVal ((execPrefix S t₁).pred p) <;> simp
          · exact (stepProc_other_locals _ hrp).2.2.2.2.1.trans haf1
        obtain ⟨t', ht', h7'⟩ := ih (t₁ + 1) (by omega)
          (by rw [hstep1]; exact hl44.1) haf1' (by rw [hstep1]; omega)
        exact ⟨t', by omega, h7'⟩

/-! ## Section 3: Pure-`ℕ` Finset Sum Helpers & DSM Potential `Φ_DSM` (`Lemma 5.2`) -/

/-- If `f'` and `f` agree on every `x ≠ p`, then `∑ f' + f p = ∑ f + f' p`. -/
private theorem sum_univ_update_one {n : Nat} {f f' : Fin n → Nat} {p : Fin n}
    (hother : ∀ x : Fin n, x ≠ p → f' x = f x) :
    (∑ x : Fin n, f' x) + f p = (∑ x : Fin n, f x) + f' p := by
  have h1 := (Finset.add_sum_erase Finset.univ f' (Finset.mem_univ p)).symm
  have h2 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ p)).symm
  have hrest : ∑ x ∈ Finset.univ.erase p, f' x = ∑ x ∈ Finset.univ.erase p, f x :=
    Finset.sum_congr rfl (fun x hx => hother x (Finset.mem_erase.1 hx).1)
  omega

/-- If `f'` and `f` agree on every `x ∉ {p, q}` with `p ≠ q`, then
`∑ f' + f p + f q = ∑ f + f' p + f' q`. -/
private theorem sum_univ_update_two {n : Nat} {f f' : Fin n → Nat} {p q : Fin n} (hne : p ≠ q)
    (hother : ∀ x : Fin n, x ≠ p → x ≠ q → f' x = f x) :
    (∑ x : Fin n, f' x) + f p + f q = (∑ x : Fin n, f x) + f' p + f' q := by
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ q⟩
  have h1 : (∑ x : Fin n, f' x) =
      f' p + f' q + ∑ x ∈ (Finset.univ.erase p).erase q, f' x := by
    rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) f' hq_mem]
    omega
  have h2 : (∑ x : Fin n, f x) =
      f p + f q + ∑ x ∈ (Finset.univ.erase p).erase q, f x := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) f hq_mem]
    omega
  have hrest : ∑ x ∈ (Finset.univ.erase p).erase q, f' x =
      ∑ x ∈ (Finset.univ.erase p).erase q, f x :=
    Finset.sum_congr rfl fun x hx => by
      have h1x := Finset.mem_erase.1 hx
      have h2x := Finset.mem_erase.1 h1x.2
      exact hother x h2x.1 h1x.1
  omega

/-- Per-process contribution to the DSM potential `Φ_DSM` (Section 5, p. 11). -/
def phiDSMTerm {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : Nat :=
  (if cfg.go p = true then 1 else 0) +
  (if cfg.pc p = .line6 then 1 else 0) +
  (if cfg.nodeVal (cfg.mynode p) = .nodeAddr (cfg.pred p) then 1 else 0)

/-- Total DSM potential `Φ_DSM(C) = ∑_p (1{go_p=true} + 1{PC_p=6} + 1{*mynode_p=pred_p})`. -/
def phiDSM {n : Nat} (cfg : JJ18Cfg n) : Nat :=
  ∑ p : Fin n, phiDSMTerm cfg p

/-- `Φ_DSM` vanishes in the initial configuration. -/
@[simp]
theorem phiDSM_init (n : Nat) : phiDSM (initCfg n) = 0 := by
  simp [phiDSM, phiDSMTerm, initCfg]

/-- Per-line DSM amortized cost upper bound `α_DSM(ℓ)` from `Lemma 5.2`. -/
def alphaDSM : PC → Nat
  | .line1 => 1
  | .line2 => 1
  | .line3 => 1
  | .line4 => 0
  | .line5 => 0
  | .line6 => 0
  | .line7 => 1
  | .line8 => 2
  | .line9 => 1
  | .line10 => 2
  | .line11 => 2

/-- **Lemma 5.2 (DSM Amortized Line Costs, Section 5 & Appendix C):** For every reachable
configuration `cfg`, valid DSM partition `owner`, and process `π`,
`dsmCost + Φ_DSM(cfg') ≤ Φ_DSM(cfg) + α_DSM(PC_π)` (including Line 3 Case 3 potential cancellation). -/
theorem lemma_5_2_dsm {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d)
    {owner : JJ18Obj n → Option (Fin n)} (hown : ValidDsmOwner owner) (π : Fin n) :
    (stepProc cfg π).dsmCost owner + phiDSM (stepProc cfg π).cfg' ≤
      phiDSM cfg + alphaDSM (cfg.pc π) := by
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  -- Shared bound for `stepFASPred` (Lines 3 and 6).
  have hfas : (cfg.pc π = .line3 ∨ cfg.pc π = .line6) →
      (stepFASPred cfg π).dsmCost owner + phiDSM (stepFASPred cfg π).cfg' ≤
        phiDSM cfg + (if cfg.pc π = .line6 then 0 else 1) := by
    intro h36
    have hact : (cfg.pc π).inQueueActive = true := by
      rcases h36 with hp | hp <;> simp [hp, PC.inQueueActive]
    obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem (h.mem_Q_of_inQueueActive hact)
    cases i with
    | zero =>
      have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
      have htok : cfg.nodeVal d.a0 = .token :=
        (h.I9_nonempty hi).1 (by rw [hQi]; rcases h36 with hp | hp <;> simp [hp])
      have hcost : (stepFASPred cfg π).dsmCost owner ≤ 1 := by
        simp only [stepFASPred, hpred, htok, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
      have hsum : phiDSM (stepFASPred cfg π).cfg' + phiDSMTerm cfg π =
          phiDSM cfg + phiDSMTerm (stepFASPred cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx
        simp [phiDSMTerm, stepFASPred, hpred, htok, hx, ha0 x]
      have hterm : phiDSMTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
          phiDSMTerm cfg π := by
        simp only [phiDSMTerm, stepFASPred, hpred, htok, Function.update_self,
          Function.update_of_ne (ha0 π), reduceCtorEq, ite_false]
        omega
      rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm ⊢ <;> omega
    | succ j =>
      have hj : j < d.Q.length := by omega
      have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
      have hne_qj : π ≠ d.Q[j] := fun heq => by
        have := h.Q_idx_eq hi hj (hQi.trans heq); omega
      rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
      · have hval := h.I7_mid_active j hi hqj_act; rw [hQi] at hval
        have hcost : (stepFASPred cfg π).dsmCost owner ≤ 1 := by
          rcases hval with hv | hv <;>
            (simp only [stepFASPred, hpred, hv, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..)
        have hsum : phiDSM (stepFASPred cfg π).cfg' + phiDSMTerm cfg π =
            phiDSM cfg + phiDSMTerm (stepFASPred cfg π).cfg' π := by
          apply sum_univ_update_one; intro x hx
          by_cases hxj : x = d.Q[j]
          · subst hxj
            rcases hval with hv | hv <;> simp [phiDSMTerm, stepFASPred, hpred, hv, hx]
          · have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
            rcases hval with hv | hv <;> simp [phiDSMTerm, stepFASPred, hpred, hv, hx, hmn]
        have hterm : phiDSMTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
            phiDSMTerm cfg π := by
          have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
          rcases hval with hv | hv <;>
            (cases hab : cfg.abortFlag π <;>
              simp [phiDSMTerm, stepFASPred, hpred, hv, hab, hmn] <;> omega)
        rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm ⊢ <;> omega
      · -- Case 3: splices out aborted `d.Q[j]`! `-1` on `Q[j]` cancels `+1` on `PC'_π = 6`!
        have hval := h.I7_aborted j hj hqj_ab
        have hcost : (stepFASPred cfg π).dsmCost owner ≤ 1 := by
          simp only [stepFASPred, hpred, hval, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
        have hsum : phiDSM (stepFASPred cfg π).cfg' + phiDSMTerm cfg π + phiDSMTerm cfg d.Q[j] =
            phiDSM cfg + phiDSMTerm (stepFASPred cfg π).cfg' π +
              phiDSMTerm (stepFASPred cfg π).cfg' d.Q[j] := by
          apply sum_univ_update_two hne_qj; intro x hxπ hxj
          have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
          simp [phiDSMTerm, stepFASPred, hpred, hval, hxπ, hmn]
        -- Before: `*mynode π ≠ pred π` (active `π`), `*mynode Q[j] = pred Q[j]` (`1`).
        -- After: `*mynode π` unchanged (still `≠ pred' π`, since `I_7` on active `π` gives `{nil, &go}`!),
        -- `*mynode Q[j] = &go_π ≠ pred Q[j]` (`0`)!
        have hnv_π : cfg.nodeVal (cfg.mynode π) = .nil ∨
            ∃ q, cfg.nodeVal (cfg.mynode π) = .goAddr q := by
          by_cases hlast : j + 1 + 1 = d.Q.length
          · exact Or.inl (by simpa [hQi] using h.I7_last_active (j + 1) hi hlast (by rw [hQi]; exact hact))
          · rcases h.I7_mid_active (j + 1) (by omega) (by rw [hQi]; exact hact) with hnil | hgo
            · exact Or.inl (by simpa [hQi] using hnil)
            · exact Or.inr ⟨d.Q[j + 2], by simpa [hQi] using hgo⟩
        have hne_pred' : cfg.nodeVal (cfg.mynode π) ≠ .nodeAddr (cfg.pred d.Q[j]) := by
          rcases hnv_π with hv | ⟨q, hv⟩ <;> simp [hv]
        have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
        have hterm_qj : phiDSMTerm (stepFASPred cfg π).cfg' d.Q[j] + 1 = phiDSMTerm cfg d.Q[j] := by
          simp [phiDSMTerm, stepFASPred, hpred, hval, hne_qj.symm]
        have hterm_π : phiDSMTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
            phiDSMTerm cfg π + 1 := by
          cases hab : cfg.abortFlag π <;>
            simp [phiDSMTerm, stepFASPred, hpred, hval, hab, hmn, hne_pred'] <;> omega
        rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm_π ⊢ <;> omega
  cases hpc : cfg.pc π with
  | line1 =>
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiDSMTerm, stepProc, hpc, hx, hmn]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
      simp only [phiDSMTerm, stepProc, hpc, Function.update_self, reduceCtorEq, ite_false]
      split_ifs <;> (try contradiction) <;> omega
    simp only [alphaDSM]; omega
  | line2 =>
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    have hnil := h.I6_line2 π hpc
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      simp [phiDSMTerm, stepProc, hpc, hx]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
      simp [phiDSMTerm, stepProc, hpc, hnil]
    simp only [alphaDSM]; omega
  | line3 =>
    have hf := hfas (Or.inl hpc)
    simpa [stepProc, hpc, alphaDSM] using hf
  | line4 =>
    have hcost : (stepProc cfg π).dsmCost owner = 0 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_go_self hown π
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      simp [phiDSMTerm, stepProc, hpc, hx]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
      simp only [phiDSMTerm, stepProc, hpc, Function.update_self, reduceCtorEq, ite_false]
      split_ifs <;> (try contradiction) <;> omega
    simp only [alphaDSM]; omega
  | line5 =>
    have hcost : (stepProc cfg π).dsmCost owner = 0 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_go_self hown π
    have hgo := h.I12 π hpc
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      simp [phiDSMTerm, stepProc, hpc, hx]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
      cases hab : cfg.abortFlag π <;> simp [phiDSMTerm, stepProc, hpc, hgo, hab]
    simp only [alphaDSM]; omega
  | line6 =>
    have hf := hfas (Or.inr hpc)
    simpa [stepProc, hpc, alphaDSM] using hf
  | line7 =>
    obtain ⟨hpos, hπ0⟩ := h.I10 π hpc
    have hpred : cfg.pred π = d.a0 := by rw [hπ0]; exact h.I3_head hpos
    have ha0_val : cfg.nodeVal d.a0 = .nil ∨ cfg.nodeVal d.a0 = .goAddr π := by
      have h9 := (h.I9_nonempty hpos).2 (by rw [← hπ0]; exact hpc); rwa [← hπ0] at h9
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiDSMTerm, stepProc, hpc, hx, hmn]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
      have hne_a0 : cfg.nodeVal d.a0 ≠ .nodeAddr d.a0 := by
        rcases ha0_val with hv | hv <;> simp [hv]
      simp only [phiDSMTerm, stepProc, hpc, hpred, Function.update_self,
        Function.update_of_ne (ha0 π).symm, hne_a0, reduceCtorEq, ite_false]
      split_ifs <;> (try contradiction) <;> omega
    simp only [alphaDSM]; omega
  | line8 =>
    obtain ⟨q, hvq⟩ := h.I11_v π (Or.inl hpc)
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, hvq, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    by_cases hπq : π = q
    · subst hπq
      have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
          phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx; simp [phiDSMTerm, stepProc, hpc, hvq, hx]
      have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π + 1 := by
        simp only [phiDSMTerm, stepProc, hpc, hvq, Function.update_self, reduceCtorEq, ite_false]
        split_ifs <;> omega
      simp only [alphaDSM]; omega
    · have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π + phiDSMTerm cfg q =
          phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π + phiDSMTerm (stepProc cfg π).cfg' q := by
        apply sum_univ_update_two hπq; intro x hxπ hxq
        simp [phiDSMTerm, stepProc, hpc, hvq, hxπ, hxq]
      have ht1 : phiDSMTerm (stepProc cfg π).cfg' π = phiDSMTerm cfg π := by
        simp [phiDSMTerm, stepProc, hpc, hvq, hπq]
      have ht2 : phiDSMTerm (stepProc cfg π).cfg' q ≤ phiDSMTerm cfg q + 1 := by
        simp only [phiDSMTerm, stepProc, hpc, hvq, Function.update_self,
          Function.update_of_ne (Ne.symm hπq)]; split_ifs <;> omega
      simp only [alphaDSM]; omega
  | line9 =>
    have hact : (cfg.pc π).inQueueActive = true := by simp [hpc, PC.inQueueActive]
    obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem (h.mem_Q_of_inQueueActive hact)
    cases i with
    | zero =>
      have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
      have htok : cfg.nodeVal d.a0 = .token := (h.I9_nonempty hi).1 (by rw [hQi, hpc]; decide)
      have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
        simp only [stepProc, hpc, hpred, htok, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
      have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
          phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx
        simp [phiDSMTerm, stepProc, hpc, hpred, htok, hx, ha0 x]
      have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
        simp [phiDSMTerm, stepProc, hpc, hpred, htok, ha0 π]
      simp only [alphaDSM]; omega
    | succ j =>
      have hj : j < d.Q.length := by omega
      have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
      have hne_qj : π ≠ d.Q[j] := fun heq => by
        have := h.Q_idx_eq hi hj (hQi.trans heq); omega
      rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
      · have hval := h.I7_mid_active j hi hqj_act; rw [hQi] at hval
        have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
          rcases hval with hv | hv <;>
            (simp only [stepProc, hpc, hpred, hv, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..)
        have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
            phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
          apply sum_univ_update_one; intro x hx
          by_cases hxj : x = d.Q[j]
          · subst hxj; rcases hval with hv | hv <;> simp [phiDSMTerm, stepProc, hpc, hpred, hv, hx]
          · have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
            rcases hval with hv | hv <;> simp [phiDSMTerm, stepProc, hpc, hpred, hv, hx, hmn]
        have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
          have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
          rcases hval with hv | hv <;> simp [phiDSMTerm, stepProc, hpc, hpred, hv, hmn]
        simp only [alphaDSM]; omega
      · have hval := h.I7_aborted j hj hqj_ab
        have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
          simp only [stepProc, hpc, hpred, hval, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
        have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π + phiDSMTerm cfg d.Q[j] =
            phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π +
              phiDSMTerm (stepProc cfg π).cfg' d.Q[j] := by
          apply sum_univ_update_two hne_qj; intro x hxπ hxj
          have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
          simp [phiDSMTerm, stepProc, hpc, hpred, hval, hxπ, hmn]
        have hnv_π : cfg.nodeVal (cfg.mynode π) = .nil ∨
            ∃ q, cfg.nodeVal (cfg.mynode π) = .goAddr q := by
          by_cases hlast : j + 1 + 1 = d.Q.length
          · exact Or.inl (by simpa [hQi] using h.I7_last_active (j + 1) hi hlast (by rw [hQi]; exact hact))
          · rcases h.I7_mid_active (j + 1) (by omega) (by rw [hQi]; exact hact) with hnil | hgo
            · exact Or.inl (by simpa [hQi] using hnil)
            · exact Or.inr ⟨d.Q[j + 2], by simpa [hQi] using hgo⟩
        have hne_pred' : cfg.nodeVal (cfg.mynode π) ≠ .nodeAddr (cfg.pred d.Q[j]) := by
          rcases hnv_π with hv | ⟨q, hv⟩ <;> simp [hv]
        have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
        have hterm_qj : phiDSMTerm (stepProc cfg π).cfg' d.Q[j] + 1 = phiDSMTerm cfg d.Q[j] := by
          simp [phiDSMTerm, stepProc, hpc, hpred, hval, hne_qj.symm]
        have hterm_π : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π := by
          simp [phiDSMTerm, stepProc, hpc, hpred, hval, hmn, hne_pred']
        simp only [alphaDSM]; omega
  | line10 =>
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
        phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiDSMTerm, stepProc, hpc, hx, hmn]
    have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π + 1 := by
      simp only [phiDSMTerm, stepProc, hpc, Function.update_self, reduceCtorEq, ite_false]
      split_ifs <;> (try contradiction) <;> omega
    simp only [alphaDSM]; omega
  | line11 =>
    obtain ⟨q, hvq⟩ := h.I11_v π (Or.inr hpc)
    have hcost : (stepProc cfg π).dsmCost owner ≤ 1 := by
      simp only [stepProc, hpc, hvq, StepOutcome.dsmCost]; exact dsmAccessCost_le_one ..
    by_cases hπq : π = q
    · subst hπq
      have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π =
          phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx; simp [phiDSMTerm, stepProc, hpc, hvq, hx]
      have hterm : phiDSMTerm (stepProc cfg π).cfg' π ≤ phiDSMTerm cfg π + 1 := by
        simp only [phiDSMTerm, stepProc, hpc, hvq, Function.update_self, reduceCtorEq, ite_false]
        split_ifs <;> omega
      simp only [alphaDSM]; omega
    · have hsum : phiDSM (stepProc cfg π).cfg' + phiDSMTerm cfg π + phiDSMTerm cfg q =
          phiDSM cfg + phiDSMTerm (stepProc cfg π).cfg' π + phiDSMTerm (stepProc cfg π).cfg' q := by
        apply sum_univ_update_two hπq; intro x hxπ hxq
        simp [phiDSMTerm, stepProc, hpc, hvq, hxπ, hxq]
      have ht1 : phiDSMTerm (stepProc cfg π).cfg' π = phiDSMTerm cfg π := by
        simp [phiDSMTerm, stepProc, hpc, hvq, hπq]
      have ht2 : phiDSMTerm (stepProc cfg π).cfg' q ≤ phiDSMTerm cfg q + 1 := by
        simp only [phiDSMTerm, stepProc, hpc, hvq, Function.update_self,
          Function.update_of_ne (Ne.symm hπq)]; split_ifs <;> omega
      simp only [alphaDSM]; omega

/-- Per-process remaining-attempt DSM credit `remDSM` (`8` credited at Line 1). -/
def remDSM : PC → Nat
  | .line1 => 0
  | .line2 => 7
  | .line3 => 6
  | .line4 => 5
  | .line5 => 5
  | .line6 => 5
  | .line7 => 3
  | .line8 => 2
  | .line9 => 5
  | .line10 => 4
  | .line11 => 2

/-- Sum of remaining-attempt DSM credits across all processes. -/
def sumRemDSM {n : Nat} (cfg : JJ18Cfg n) : Nat :=
  ∑ p : Fin n, remDSM (cfg.pc p)

/-- Per-step DSM credit transition inequality: `alphaDSM pc + remDSM pc' ≤ remDSM pc + 8 * 1{pc = line1}`. -/
private theorem remDSM_step {n : Nat} (cfg : JJ18Cfg n) (π : Fin n) :
    alphaDSM (cfg.pc π) + remDSM ((stepProc cfg π).cfg'.pc π) ≤
      remDSM (cfg.pc π) + if (stepProc cfg π).startedAttempt then 8 else 0 := by
  cases hpc : cfg.pc π
  · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSM, ite_true]
    split_ifs <;> decide
  · simp [stepProc, hpc, alphaDSM, remDSM]
  · simp only [stepProc, hpc, stepFASPred, alphaDSM, remDSM]
    cases cfg.nodeVal (cfg.pred π) <;> simp
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSM]
    split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSM]
    split_ifs <;> decide
  · simp only [stepProc, hpc, stepFASPred, alphaDSM, remDSM]
    cases cfg.nodeVal (cfg.pred π) <;> simp
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSM]
    split_ifs <;> decide
  · simp only [stepProc, hpc, alphaDSM, remDSM]; cases cfg.v π <;> simp
  · simp only [stepProc, hpc, alphaDSM, remDSM]; cases cfg.nodeVal (cfg.pred π) <;> simp
  · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSM]
    split_ifs <;> decide
  · simp only [stepProc, hpc, alphaDSM, remDSM]; cases cfg.v π <;> simp

/-- **Theorem 5.4 (Tight DSM Amortized RMR Bound `≤ 8`):** For any valid DSM memory partition
`owner` and any finite schedule `σ`, `totalRMR_DSM owner σ ≤ 8 * totalAttempts σ`. -/
theorem theorem_5_4_dsm_bound {n : Nat} {owner : JJ18Obj n → Option (Fin n)}
    (hown : ValidDsmOwner owner) (σ : Schedule n) :
    totalRMR_DSM owner σ ≤ 8 * totalAttempts σ := by
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c →
      totalRMR_DSM_from owner c τ + phiDSM (execCfg c τ) + sumRemDSM (execCfg c τ) ≤
        phiDSM c + sumRemDSM c + 8 * totalAttempts_from c τ := by
    intro c τ
    induction τ generalizing c with
    | nil => intro _; simp [totalRMR_DSM_from, totalAttempts_from, execCfg]
    | cons a τ ih =>
      intro hrc
      have hrc' := hrc.step a
      have hih := ih (stepAct c a).cfg' hrc'
      cases a with
      | abort q =>
        have hphi : phiDSM (stepAct c (.abort q)).cfg' = phiDSM c := rfl
        have hrem : sumRemDSM (stepAct c (.abort q)).cfg' = sumRemDSM c := rfl
        have hc0 : (stepAct c (.abort q)).dsmCost owner = 0 := rfl
        have hs0 : (stepAct c (.abort q)).startedAttempt = false := rfl
        simp only [totalRMR_DSM_from, totalAttempts_from, execCfg, hc0, hs0, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add]
        rw [hphi, hrem] at hih
        exact hih
      | step π =>
        have h52 := lemma_5_2_dsm (mainInv_extractDecomp hrc) hown π
        have hrem_sum : sumRemDSM (stepProc c π).cfg' + remDSM (c.pc π) =
            sumRemDSM c + remDSM ((stepProc c π).cfg'.pc π) := by
          unfold sumRemDSM
          exact sum_univ_update_one (f := fun x => remDSM (c.pc x))
            (f' := fun x => remDSM ((stepProc c π).cfg'.pc x))
            (fun x hx => by rw [(stepProc_other_locals c (Ne.symm hx)).1])
        have hrem_step := remDSM_step c π
        dsimp only [stepAct] at hih
        simp only [totalRMR_DSM_from, totalAttempts_from, execCfg, stepAct]
        by_cases hs : (stepProc c π).startedAttempt = true
        · simp only [hs, ite_true] at hrem_step ⊢; omega
        · simp only [hs, Bool.false_eq_true, ite_false] at hrem_step ⊢; omega
  have h0 := hgen (initCfg n) σ (reachable_init n)
  have hrem0 : sumRemDSM (initCfg n) = 0 := by simp [sumRemDSM, remDSM, initCfg]
  simp only [phiDSM_init, hrem0, Nat.zero_add] at h0
  unfold totalRMR_DSM totalAttempts
  omega

/-- Per-process remaining-attempt DSM credit for abort-free executions (`6` credited at Line 1). -/
def remDSMNoAbort : PC → Nat
  | .line1 => 0
  | .line2 => 5
  | .line3 => 4
  | .line4 => 3
  | .line5 => 3
  | .line6 => 3
  | .line7 => 3
  | .line8 => 2
  | .line9 => 0
  | .line10 => 0
  | .line11 => 0

/-- Abort-free invariant: no process has `abortFlag = true` or `pc ∈ {9, 10, 11}`. -/
def NoAbortCfg {n : Nat} (cfg : JJ18Cfg n) : Prop :=
  ∀ p : Fin n, cfg.abortFlag p = false ∧ cfg.pc p ≠ .line9 ∧ cfg.pc p ≠ .line10 ∧ cfg.pc p ≠ .line11

/-- `NoAbortCfg` is preserved by `.step π`. -/
private theorem noAbortCfg_stepProc {n : Nat} {cfg : JJ18Cfg n} (hna : NoAbortCfg cfg) (π : Fin n) :
    NoAbortCfg (stepProc cfg π).cfg' := by
  intro p
  by_cases hpπ : p = π
  · subst hpπ
    obtain ⟨haf, h9, h10, h11⟩ := hna p
    cases hpc : cfg.pc p
    · simp only [stepProc, hpc, Function.update_self]
      split_ifs <;> simp [haf]
    · simp [stepProc, hpc, haf]
    · simp only [stepProc, hpc, stepFASPred]
      cases cfg.nodeVal (cfg.pred p) <;> simp [haf]
      split_ifs <;> simp
    · simp only [stepProc, hpc, haf, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      split_ifs <;> simp
    · simp [stepProc, hpc, haf]
    · simp only [stepProc, hpc, stepFASPred]
      cases cfg.nodeVal (cfg.pred p) <;> simp [haf]
      split_ifs <;> simp
    · simp only [stepProc, hpc, Function.update_self]; split_ifs <;> simp
    · simp only [stepProc, hpc]; cases cfg.v p <;> simp
    · exact False.elim (h9 hpc)
    · exact False.elim (h10 hpc)
    · exact False.elim (h11 hpc)
  · have hloc := stepProc_other_locals cfg (Ne.symm hpπ)
    rw [hloc.1, hloc.2.2.2.2.1]; exact hna p

/-- **Abort-Free DSM Bound (`≤ 6` per successful attempt):** Under any abort-free schedule `σ` and
valid DSM partition `owner`, `totalRMR_DSM owner σ ≤ 6 * totalAttempts σ`. -/
theorem theorem_5_4_dsm_abort_free_bound {n : Nat} {owner : JJ18Obj n → Option (Fin n)}
    (hown : ValidDsmOwner owner) {σ : Schedule n} (haf_σ : AbortFree σ) :
    totalRMR_DSM owner σ ≤ 6 * totalAttempts σ := by
  let sumR (c : JJ18Cfg n) : Nat := ∑ p : Fin n, remDSMNoAbort (c.pc p)
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c → NoAbortCfg c → AbortFree τ →
      totalRMR_DSM_from owner c τ + phiDSM (execCfg c τ) + sumR (execCfg c τ) ≤
        phiDSM c + sumR c + 6 * totalAttempts_from c τ := by
    intro c τ
    induction τ generalizing c with
    | nil => intro _ _ _; simp [totalRMR_DSM_from, totalAttempts_from, execCfg]
    | cons a τ ih =>
      intro hrc hna hτ
      cases a with
      | abort q => exact False.elim (hτ (.abort q) List.mem_cons_self q rfl)
      | step π =>
        have hih := ih (stepProc c π).cfg' (hrc.step (.step π)) (noAbortCfg_stepProc hna π)
          (fun b hb => hτ b (List.mem_cons_of_mem _ hb))
        have h52 := lemma_5_2_dsm (mainInv_extractDecomp hrc) hown π
        have hrem_sum : sumR (stepProc c π).cfg' + remDSMNoAbort (c.pc π) =
            sumR c + remDSMNoAbort ((stepProc c π).cfg'.pc π) := by
          dsimp only [sumR]
          exact sum_univ_update_one (f := fun x => remDSMNoAbort (c.pc x))
            (f' := fun x => remDSMNoAbort ((stepProc c π).cfg'.pc x))
            (fun x hx => by rw [(stepProc_other_locals c (Ne.symm hx)).1])
        obtain ⟨hafπ, h9, h10, h11⟩ := hna π
        have hrem_step : alphaDSM (c.pc π) + remDSMNoAbort ((stepProc c π).cfg'.pc π) ≤
            remDSMNoAbort (c.pc π) + if (stepProc c π).startedAttempt then 6 else 0 := by
          cases hpc : c.pc π
          · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSMNoAbort, ite_true]
            split_ifs <;> decide
          · simp [stepProc, hpc, alphaDSM, remDSMNoAbort]
          · simp only [stepProc, hpc, stepFASPred, alphaDSM, remDSMNoAbort, hafπ]
            cases c.nodeVal (c.pred π) <;> simp
            split_ifs <;> decide
          · simp only [stepProc, hpc, hafπ, Bool.false_eq_true, ↓reduceIte, Function.update_self,
              alphaDSM, remDSMNoAbort]
            split_ifs <;> decide
          · simp [stepProc, hpc, hafπ, alphaDSM, remDSMNoAbort]
          · simp only [stepProc, hpc, stepFASPred, alphaDSM, remDSMNoAbort, hafπ]
            cases c.nodeVal (c.pred π) <;> simp
            split_ifs <;> decide
          · simp only [stepProc, hpc, Function.update_self, alphaDSM, remDSMNoAbort]
            split_ifs <;> decide
          · simp only [stepProc, hpc, alphaDSM, remDSMNoAbort]; cases c.v π <;> simp
          · exact False.elim (h9 hpc)
          · exact False.elim (h10 hpc)
          · exact False.elim (h11 hpc)
        simp only [totalRMR_DSM_from, totalAttempts_from, execCfg, stepAct]
        by_cases hs : (stepProc c π).startedAttempt = true
        · simp only [hs, ite_true] at hrem_step ⊢; omega
        · simp only [hs, Bool.false_eq_true, ite_false] at hrem_step ⊢; omega
  have hna0 : NoAbortCfg (initCfg n) := fun _ => by simp [initCfg]
  have h0 := hgen (initCfg n) σ (reachable_init n) hna0 haf_σ
  have hrem0 : sumR (initCfg n) = 0 := by simp [sumR, remDSMNoAbort, initCfg]
  simp only [phiDSM_init, hrem0, Nat.zero_add] at h0
  unfold totalRMR_DSM totalAttempts
  omega

/-! ## Section 4: `n = 4` DSM Tightness Counterexample Refuting `≤ 7` -/

/-- Setup prefix on `Fin 4` that swaps `mynode 1 := sentinel` and `mynode 2 := procNode 3` (both
remote under `defaultDsmOwner 4`), places process `0` in CS, and queues process `1` behind `0`. -/
def dsmSetup4 : Schedule 4 :=
  [ .step 1, .step 1, .step 1, .step 1,
    .step 3, .step 3, .step 3, .step 3,
    .step 2, .step 2, .step 2, .step 2,
    .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1 ]

/-- Periodic 24-action double-cycle on `Fin 4` where processes `1` and `2` alternate entering
behind `0`, aborting (6 remote DSM ops), and being spliced out by the other (2 remote DSM ops),
incurring `16` DSM RMRs across `2` attempts (`8` RMRs/attempt) while returning to the exact same
configuration. -/
def dsmCycle4 : Schedule 4 :=
  [ .step 2, .step 2, .step 2,
    .abort 1, .step 1, .step 1, .step 1, .step 1,
    .step 2, .step 2, .step 2, .step 2,
    .step 1, .step 1, .step 1,
    .abort 2, .step 2, .step 2, .step 2, .step 2,
    .step 1, .step 1, .step 1, .step 1 ]

/-- Steady-state prefix (`dsmSetup4 ++ dsmCycle4`) after which `dsmCycle4` is an exact fixed point. -/
def dsmSteadySetup4 : Schedule 4 := dsmSetup4 ++ dsmCycle4

/-- Repeat schedule `τ` `m` times. -/
def repeatSched {n : Nat} (τ : Schedule n) : Nat → Schedule n
  | 0 => []
  | m + 1 => τ ++ repeatSched τ m

/-- First 12-action chunk of `dsmSetup4`: swaps `mynode 1 := sentinel`, `mynode 2 := procNode 3`. -/
private def dsmSetup4a : Schedule 4 :=
  [ .step 1, .step 1, .step 1, .step 1,
    .step 3, .step 3, .step 3, .step 3,
    .step 2, .step 2, .step 2, .step 2 ]

/-- Second 6-action chunk of `dsmSetup4`: places process `0` in CS and queues `1` behind `0`. -/
private def dsmSetup4b : Schedule 4 :=
  [ .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1 ]

/-- First 12-action half-cycle of `dsmCycle4`: `2` enters behind `1`, `1` aborts, `2` splices `1`. -/
private def dsmHalf1 : Schedule 4 :=
  [ .step 2, .step 2, .step 2,
    .abort 1, .step 1, .step 1, .step 1, .step 1,
    .step 2, .step 2, .step 2, .step 2 ]

/-- Second 12-action half-cycle of `dsmCycle4`: `1` enters behind `2`, `2` aborts, `1` splices `2`. -/
private def dsmHalf2 : Schedule 4 :=
  [ .step 1, .step 1, .step 1,
    .abort 2, .step 2, .step 2, .step 2, .step 2,
    .step 1, .step 1, .step 1, .step 1 ]

/-- Flat checkpoint configuration after `dsmSetup4a`. -/
private def cfgS1 : JJ18Cfg 4 :=
  { tail := .procNode 2
    nodeVal := fun
      | .sentinel => .goAddr 1 | .procNode 0 => .nil | .procNode 1 => .goAddr 3
      | .procNode 2 => .token | .procNode 3 => .goAddr 2
    go := fun _ => false
    pc := fun _ => .line1
    mynode := fun | 0 => .procNode 0 | 1 => .sentinel | 2 => .procNode 3 | 3 => .procNode 1
    pred := fun | 0 => .procNode 0 | 1 => .sentinel | 2 => .procNode 3 | 3 => .procNode 1
    v := fun _ => .nil
    abortFlag := fun _ => false
    cached := fun _ => false
    joined := fun | 0 => false | 1 => true | 2 => true | 3 => true }

/-- Flat checkpoint configuration after `dsmSetup4`. -/
private def cfgS2 : JJ18Cfg 4 :=
  { tail := .sentinel
    nodeVal := fun
      | .sentinel => .nil | .procNode 0 => .goAddr 1 | .procNode 1 => .goAddr 3
      | .procNode 2 => .goAddr 0 | .procNode 3 => .goAddr 2
    go := fun _ => false
    pc := fun | 0 => .line7 | 1 => .line4 | 2 => .line1 | 3 => .line1
    mynode := fun | 0 => .procNode 0 | 1 => .sentinel | 2 => .procNode 3 | 3 => .procNode 1
    pred := fun | 0 => .procNode 2 | 1 => .procNode 0 | 2 => .procNode 3 | 3 => .procNode 1
    v := fun | 0 => .token | 1 => .nil | 2 => .nil | 3 => .nil
    abortFlag := fun _ => false
    cached := fun _ => false
    joined := fun _ => true }

/-- Flat checkpoint configuration after `dsmHalf1` (from either `cfgS2` or `cfgSteady`). -/
private def cfgH1 : JJ18Cfg 4 :=
  { tail := .procNode 3
    nodeVal := fun
      | .sentinel => .goAddr 2 | .procNode 0 => .goAddr 2 | .procNode 1 => .goAddr 3
      | .procNode 2 => .goAddr 0 | .procNode 3 => .nil
    go := fun _ => false
    pc := fun | 0 => .line7 | 1 => .line1 | 2 => .line4 | 3 => .line1
    mynode := fun | 0 => .procNode 0 | 1 => .sentinel | 2 => .procNode 3 | 3 => .procNode 1
    pred := fun | 0 => .procNode 2 | 1 => .procNode 0 | 2 => .procNode 0 | 3 => .procNode 1
    v := fun | 0 => .token | 1 => .goAddr 2 | 2 => .nil | 3 => .nil
    abortFlag := fun _ => false
    cached := fun | 0 => false | 1 => true | 2 => false | 3 => false
    joined := fun _ => true }

/-- Flat steady-state checkpoint configuration after `dsmSteadySetup4`. -/
private def cfgSteady : JJ18Cfg 4 :=
  { tail := .sentinel
    nodeVal := fun
      | .sentinel => .nil | .procNode 0 => .goAddr 1 | .procNode 1 => .goAddr 3
      | .procNode 2 => .goAddr 0 | .procNode 3 => .goAddr 1
    go := fun _ => false
    pc := fun | 0 => .line7 | 1 => .line4 | 2 => .line1 | 3 => .line1
    mynode := fun | 0 => .procNode 0 | 1 => .sentinel | 2 => .procNode 3 | 3 => .procNode 1
    pred := fun | 0 => .procNode 2 | 1 => .procNode 0 | 2 => .procNode 0 | 3 => .procNode 1
    v := fun | 0 => .token | 1 => .nil | 2 => .goAddr 1 | 3 => .nil
    abortFlag := fun _ => false
    cached := fun | 0 => false | 1 => false | 2 => true | 3 => false
    joined := fun _ => true }

private theorem dsm_step_s1 :
    execCfg (initCfg 4) dsmSetup4a = cfgS1 ∧
      totalAttempts_from (initCfg 4) dsmSetup4a = 3 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) (initCfg 4) dsmSetup4a = 6 := by decide

private theorem dsm_step_s2 :
    execCfg cfgS1 dsmSetup4b = cfgS2 ∧
      totalAttempts_from cfgS1 dsmSetup4b = 2 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) cfgS1 dsmSetup4b = 4 := by decide

private theorem dsm_step_h1 :
    execCfg cfgS2 dsmHalf1 = cfgH1 ∧
      totalAttempts_from cfgS2 dsmHalf1 = 1 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) cfgS2 dsmHalf1 = 8 := by decide

private theorem dsm_step_h2 :
    execCfg cfgH1 dsmHalf2 = cfgSteady ∧
      totalAttempts_from cfgH1 dsmHalf2 = 1 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) cfgH1 dsmHalf2 = 8 := by decide

private theorem dsm_step_h1_steady :
    execCfg cfgSteady dsmHalf1 = cfgH1 ∧
      totalAttempts_from cfgSteady dsmHalf1 = 1 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) cfgSteady dsmHalf1 = 8 := by decide

/-- Exact steady-state recurrence of `dsmCycle4` verified by kernel reduction (`decide`):
executing `dsmCycle4` from `steadyCfg4` returns to the identical configuration while adding `2`
attempts and `16` DSM RMRs (`8` per attempt) under `defaultDsmOwner 4`. -/
theorem dsmCycle4_fixed_point :
    let c := execCfg (initCfg 4) dsmSteadySetup4
    execCfg c dsmCycle4 = c ∧
      totalAttempts_from c dsmCycle4 = 2 ∧
      totalRMR_DSM_from (defaultDsmOwner 4) c dsmCycle4 = 16 ∧
      totalAttempts dsmSteadySetup4 = 7 ∧
      totalRMR_DSM (defaultDsmOwner 4) dsmSteadySetup4 = 26 := by
  have hs : dsmSetup4 = dsmSetup4a ++ dsmSetup4b := rfl
  have hc : dsmCycle4 = dsmHalf1 ++ dsmHalf2 := rfl
  have hst : dsmSteadySetup4 = dsmSetup4a ++ dsmSetup4b ++ dsmHalf1 ++ dsmHalf2 := rfl
  have hcfg : execCfg (initCfg 4) dsmSteadySetup4 = cfgSteady := by
    rw [hst, execCfg_append, execCfg_append, execCfg_append,
      dsm_step_s1.1, dsm_step_s2.1, dsm_step_h1.1, dsm_step_h2.1]
  dsimp only
  rw [hcfg, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [execCfg_append, dsm_step_h1_steady.1, dsm_step_h2.1]
  · rw [totalAttempts_from_append, dsm_step_h1_steady.1, dsm_step_h1_steady.2.1, dsm_step_h2.2.1]
  · rw [totalRMR_DSM_from_append, dsm_step_h1_steady.1, dsm_step_h1_steady.2.2, dsm_step_h2.2.2]
  · simp only [totalAttempts, hst, totalAttempts_from_append, execCfg_append,
      dsm_step_s1.1, dsm_step_s2.1, dsm_step_h1.1,
      dsm_step_s1.2.1, dsm_step_s2.2.1, dsm_step_h1.2.1, dsm_step_h2.2.1]
  · simp only [totalRMR_DSM, hst, totalRMR_DSM_from_append, execCfg_append,
      dsm_step_s1.1, dsm_step_s2.1, dsm_step_h1.1,
      dsm_step_s1.2.2, dsm_step_s2.2.2, dsm_step_h1.2.2, dsm_step_h2.2.2]

/-- Iterating `dsmCycle4` `m` times from `dsmSteadySetup4` yields `7 + 2 * m` attempts and
`26 + 16 * m` DSM RMRs under `defaultDsmOwner 4`. -/
theorem dsm_repeat_counts (m : Nat) :
    totalAttempts (dsmSteadySetup4 ++ repeatSched dsmCycle4 m) = 7 + 2 * m ∧
      totalRMR_DSM (defaultDsmOwner 4) (dsmSteadySetup4 ++ repeatSched dsmCycle4 m) = 26 + 16 * m := by
  obtain ⟨hfix, hatt_c, hrmr_c, hatt0, hrmr0⟩ := dsmCycle4_fixed_point
  set c := execCfg (initCfg 4) dsmSteadySetup4
  have hiter : ∀ k, execCfg c (repeatSched dsmCycle4 k) = c ∧
      totalAttempts_from c (repeatSched dsmCycle4 k) = 2 * k ∧
      totalRMR_DSM_from (defaultDsmOwner 4) c (repeatSched dsmCycle4 k) = 16 * k := by
    intro k
    induction k with
    | zero => simp [repeatSched, execCfg, totalAttempts_from, totalRMR_DSM_from]
    | succ k ih =>
      simp only [repeatSched, execCfg_append, totalAttempts_from_append, totalRMR_DSM_from_append,
        hfix, hatt_c, hrmr_c, ih.1, ih.2.1, ih.2.2]
      refine ⟨trivial, by omega, by omega⟩
  unfold totalAttempts totalRMR_DSM
  rw [totalAttempts_from_append, totalRMR_DSM_from_append]
  have h0a : totalAttempts_from (initCfg 4) dsmSteadySetup4 = 7 := hatt0
  have h0r : totalRMR_DSM_from (defaultDsmOwner 4) (initCfg 4) dsmSteadySetup4 = 26 := hrmr0
  rw [h0a, h0r, (hiter m).2.1, (hiter m).2.2]
  exact ⟨rfl, rfl⟩

/-- Concrete `n = 4` DSM counterexample schedule refuting `totalRMR_DSM ≤ 7 * totalAttempts`:
`12` iterations of `dsmCycle4` yield `31` attempts and `218 > 217 = 7 * 31` DSM RMRs. -/
def dsmRefutesSevenSched : Schedule 4 := dsmSteadySetup4 ++ repeatSched dsmCycle4 12

/-- **Tightness Refutation of `≤ 7` DSM Amortized RMR:** Over `Fin 4` with `defaultDsmOwner 4`
(where every shared variable resides in a real processor's partition, and both `go_p` and `node_p`
reside locally in `p`'s partition), `dsmRefutesSevenSched` achieves `218` DSM RMRs over `31`
attempts (`218 > 217 = 7 * 31`), refuting any `≤ 7` bound. -/
theorem dsm_refutes_seven :
    totalAttempts dsmRefutesSevenSched = 31 ∧
      totalRMR_DSM (defaultDsmOwner 4) dsmRefutesSevenSched = 218 ∧
      7 * totalAttempts dsmRefutesSevenSched <
        totalRMR_DSM (defaultDsmOwner 4) dsmRefutesSevenSched := by
  unfold dsmRefutesSevenSched
  have hc := dsm_repeat_counts 12
  refine ⟨hc.1, hc.2, by omega⟩

/-- **Sharpness of Constant `8` in DSM:** For every rational `a / b < 8` (`a < 8 * b`, `b > 0`),
there exists a finite schedule `σ` over `Fin 4` exceeding `a / b` DSM RMRs per attempt. -/
theorem dsm_tight_asymptotic_eight {a b : Nat} (hb : 0 < b) (hlt : a < 8 * b) :
    ∃ σ : Schedule 4, a * totalAttempts σ < b * totalRMR_DSM (defaultDsmOwner 4) σ := by
  have _ := hb
  let m := 7 * a + 1
  refine ⟨dsmSteadySetup4 ++ repeatSched dsmCycle4 m, ?_⟩
  obtain ⟨ha, hr⟩ := dsm_repeat_counts m
  rw [ha, hr]
  have hle_ab : a + 1 ≤ 8 * b := by omega
  have h1 : a * (7 + 2 * m) + 2 * m = 7 * a + 2 * m * (a + 1) := by ring
  have h2 : 2 * m * (a + 1) ≤ 2 * m * (8 * b) := Nat.mul_le_mul_left _ hle_ab
  have h3 : 2 * m * (8 * b) = b * (16 * m) := by ring
  have h4 : 7 * a < 2 * m := by omega
  have h5 : b * (16 * m) ≤ b * (26 + 16 * m) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## Section 5: Active CC Potential `Φ_CC`, Repaired `Lemma 5.3`, and `Theorem 5.4` CC Bounds -/

/-- Per-process contribution to the active CC potential `Φ_CC` (Section 5, p. 11), summed over
joined processes (`cfg.joined p = true`) so `Φ_CC(initCfg n) = 0` while charging `+1` when a
process joins the protocol on its first Line 1 step. -/
def phiCCTerm {n : Nat} (cfg : JJ18Cfg n) (p : Fin n) : Nat :=
  if cfg.joined p = true then
    3 * (if cfg.go p = true then 1 else 0) +
    (if cfg.pc p = .line6 then 1 else 0) +
    (if cfg.nodeVal (cfg.mynode p) = .nodeAddr (cfg.pred p) then 1 else 0) +
    (if cfg.cached p = true then 0 else 1)
  else 0

/-- Total active CC potential `Φ_CC(C)`. -/
def phiCC {n : Nat} (cfg : JJ18Cfg n) : Nat :=
  ∑ p : Fin n, phiCCTerm cfg p

/-- `Φ_CC` vanishes in the initial configuration. -/
@[simp]
theorem phiCC_init (n : Nat) : phiCC (initCfg n) = 0 := by
  simp [phiCC, phiCCTerm, initCfg]

/-- Repaired per-line CC amortized cost bound `α_CC(ℓ)` (refuting the paper's `α_CC(8), α_CC(11) ≤ 4`
via exact `+1` cache-eviction accounting giving `α_CC(8) = α_CC(11) = 5`). -/
def alphaCC : PC → Nat
  | .line1 => 1
  | .line2 => 1
  | .line3 => 1
  | .line4 => 0
  | .line5 => 0
  | .line6 => 0
  | .line7 => 1
  | .line8 => 5
  | .line9 => 1
  | .line10 => 2
  | .line11 => 5

/-- Helper: any process not at `line1` has `joined = true` under `MainInv`. -/
private theorem joined_of_pc_ne_line1 {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hne : cfg.pc p ≠ .line1) : cfg.joined p = true := by
  cases hj : cfg.joined p
  · exact False.elim (hne (h.I_joined p hj).2.1)
  · rfl

/-- Helper: any process in `d.Q` has `joined = true` under `MainInv`. -/
private theorem joined_of_mem_Q {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n}
    (h : MainInv cfg d) {p : Fin n} (hm : p ∈ d.Q) : cfg.joined p = true := by
  cases hj : cfg.joined p
  · exact False.elim ((h.I_joined p hj).1 hm)
  · rfl

/-- **Repaired Lemma 5.3 (CC Amortized Line Costs, Section 5 & Appendix C):**
For every reachable configuration `cfg` and process `π`,
`ccCost + Φ_CC(cfg') ≤ Φ_CC(cfg) + α_CC(PC_π) + 1{¬joined(π)}`,
where `α_CC(ℓ) ≤ 0` for `ℓ ∈ {4, 5, 6}`, `α_CC(ℓ) ≤ 1` for `ℓ ∈ {1, 2, 3, 7, 9}`,
`α_CC(10) ≤ 2`, and tight repaired `α_CC(8), α_CC(11) ≤ 5`. -/
theorem lemma_5_3_cc {n : Nat} {cfg : JJ18Cfg n} {d : QueueDecomp n} (h : MainInv cfg d)
    (π : Fin n) :
    (stepProc cfg π).ccCost + phiCC (stepProc cfg π).cfg' ≤
      phiCC cfg + alphaCC (cfg.pc π) + (if cfg.joined π = true then 0 else 1) := by
  have hinj := h.mynode_inj
  have ha0 := h.mynode_ne_a0
  -- Shared bound for `stepFASPred` (Lines 3 and 6).
  have hfas : (cfg.pc π = .line3 ∨ cfg.pc π = .line6) →
      (stepFASPred cfg π).ccCost + phiCC (stepFASPred cfg π).cfg' ≤
        phiCC cfg + (if cfg.pc π = .line6 then 0 else 1) := by
    intro h36
    have hjπ : cfg.joined π = true :=
      joined_of_pc_ne_line1 h (by rcases h36 with hp | hp <;> simp [hp])
    have hact : (cfg.pc π).inQueueActive = true := by
      rcases h36 with hp | hp <;> simp [hp, PC.inQueueActive]
    obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem (h.mem_Q_of_inQueueActive hact)
    cases i with
    | zero =>
      have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
      have htok : cfg.nodeVal d.a0 = .token :=
        (h.I9_nonempty hi).1 (by rw [hQi]; rcases h36 with hp | hp <;> simp [hp])
      have hsum : phiCC (stepFASPred cfg π).cfg' + phiCCTerm cfg π =
          phiCC cfg + phiCCTerm (stepFASPred cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx
        simp [phiCCTerm, stepFASPred, hpred, htok, hx, ha0 x]
      have hterm : phiCCTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
          phiCCTerm cfg π := by
        simp only [phiCCTerm, stepFASPred, hpred, htok, hjπ, Function.update_self,
          Function.update_of_ne (ha0 π), reduceCtorEq, ite_true, ite_false]
        omega
      have hcost : (stepFASPred cfg π).ccCost = 1 := by simp [stepFASPred, hpred, htok]
      rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm ⊢ <;> omega
    | succ j =>
      have hj : j < d.Q.length := by omega
      have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
      have hne_qj : π ≠ d.Q[j] := fun heq => by
        have := h.Q_idx_eq hi hj (hQi.trans heq); omega
      rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
      · have hval := h.I7_mid_active j hi hqj_act; rw [hQi] at hval
        have hcost : (stepFASPred cfg π).ccCost = 1 := by
          rcases hval with hv | hv <;> simp [stepFASPred, hpred, hv]
        have hsum : phiCC (stepFASPred cfg π).cfg' + phiCCTerm cfg π =
            phiCC cfg + phiCCTerm (stepFASPred cfg π).cfg' π := by
          apply sum_univ_update_one; intro x hx
          by_cases hxj : x = d.Q[j]
          · subst hxj; rcases hval with hv | hv <;> simp [phiCCTerm, stepFASPred, hpred, hv, hx]
          · have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
            rcases hval with hv | hv <;> simp [phiCCTerm, stepFASPred, hpred, hv, hx, hmn]
        have hterm : phiCCTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
            phiCCTerm cfg π := by
          have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
          rcases hval with hv | hv <;>
            (cases hab : cfg.abortFlag π <;>
              simp [phiCCTerm, stepFASPred, hpred, hv, hjπ, hab, hmn] <;> omega)
        rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm ⊢ <;> omega
      · -- Case 3: splices out aborted `d.Q[j]` (`joined Q[j] = true` since `Q[j] ∈ Q`)!
        have hval := h.I7_aborted j hj hqj_ab
        have hjqj : cfg.joined d.Q[j] = true := joined_of_mem_Q h (List.getElem_mem hj)
        have hcost : (stepFASPred cfg π).ccCost = 1 := by simp [stepFASPred, hpred, hval]
        have hsum : phiCC (stepFASPred cfg π).cfg' + phiCCTerm cfg π + phiCCTerm cfg d.Q[j] =
            phiCC cfg + phiCCTerm (stepFASPred cfg π).cfg' π +
              phiCCTerm (stepFASPred cfg π).cfg' d.Q[j] := by
          apply sum_univ_update_two hne_qj; intro x hxπ hxj
          have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
          simp [phiCCTerm, stepFASPred, hpred, hval, hxπ, hmn]
        have hnv_π : cfg.nodeVal (cfg.mynode π) = .nil ∨
            ∃ q, cfg.nodeVal (cfg.mynode π) = .goAddr q := by
          by_cases hlast : j + 1 + 1 = d.Q.length
          · exact Or.inl (by simpa [hQi] using h.I7_last_active (j + 1) hi hlast (by rw [hQi]; exact hact))
          · rcases h.I7_mid_active (j + 1) (by omega) (by rw [hQi]; exact hact) with hnil | hgo
            · exact Or.inl (by simpa [hQi] using hnil)
            · exact Or.inr ⟨d.Q[j + 2], by simpa [hQi] using hgo⟩
        have hne_pred' : cfg.nodeVal (cfg.mynode π) ≠ .nodeAddr (cfg.pred d.Q[j]) := by
          rcases hnv_π with hv | ⟨q, hv⟩ <;> simp [hv]
        have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
        have hterm_qj : phiCCTerm (stepFASPred cfg π).cfg' d.Q[j] + 1 = phiCCTerm cfg d.Q[j] := by
          simp [phiCCTerm, stepFASPred, hpred, hval, hne_qj.symm, hjqj]; omega
        have hterm_π : phiCCTerm (stepFASPred cfg π).cfg' π + (if cfg.pc π = .line6 then 1 else 0) ≤
            phiCCTerm cfg π + 1 := by
          cases hab : cfg.abortFlag π <;>
            simp [phiCCTerm, stepFASPred, hpred, hval, hjπ, hab, hmn, hne_pred'] <;> omega
        rcases h36 with hpc_π | hpc_π <;> simp [hpc_π] at hterm_π ⊢ <;> omega
  cases hpc : cfg.pc π with
  | line1 =>
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiCCTerm, stepProc, hpc, hx, hmn]
    have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤
        phiCCTerm cfg π + (if cfg.joined π = true then 0 else 1) := by
      cases hjπ : cfg.joined π
      · have hgoF : cfg.go π = false := (h.I_joined π hjπ).2.2.1
        simp only [phiCCTerm, stepProc, hpc, hjπ, hgoF, Function.update_self, ite_true,
          Bool.false_eq_true, reduceCtorEq, ite_false]
        split_ifs <;> (try contradiction) <;> omega
      · simp only [phiCCTerm, stepProc, hpc, hjπ, Function.update_self, reduceCtorEq, ite_true,
          ite_false]
        split_ifs <;> (try contradiction) <;> omega
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc]
    simp only [alphaCC]; omega
  | line2 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    have hnil := h.I6_line2 π hpc
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx; simp [phiCCTerm, stepProc, hpc, hx]
    have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
      simp [phiCCTerm, stepProc, hpc, hjπ, hnil]
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc]
    simp only [alphaCC, hjπ]; omega
  | line3 =>
    have hf := hfas (Or.inl hpc)
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    simpa [stepProc, hpc, alphaCC, hjπ] using hf
  | line4 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx; simp [phiCCTerm, stepProc, hpc, hx]
    have hterm : (stepProc cfg π).ccCost + phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
      simp only [phiCCTerm, stepProc, hpc, hjπ, Function.update_self, reduceCtorEq, ite_true,
        ite_false]
      cases hca : cfg.cached π <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        split_ifs <;> (try contradiction) <;> omega
    simp only [alphaCC, hjπ]; omega
  | line5 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    have hgo := h.I12 π hpc
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx; simp [phiCCTerm, stepProc, hpc, hx]
    have hterm : (stepProc cfg π).ccCost + phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
      cases hab : cfg.abortFlag π <;>
        simp [phiCCTerm, stepProc, hpc, hjπ, hgo, hab] <;> split_ifs <;> omega
    simp only [alphaCC, hjπ]; omega
  | line6 =>
    have hf := hfas (Or.inr hpc)
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    simpa [stepProc, hpc, alphaCC, hjπ] using hf
  | line7 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    obtain ⟨hpos, hπ0⟩ := h.I10 π hpc
    have hpred : cfg.pred π = d.a0 := by rw [hπ0]; exact h.I3_head hpos
    have ha0_val : cfg.nodeVal d.a0 = .nil ∨ cfg.nodeVal d.a0 = .goAddr π := by
      have h9 := (h.I9_nonempty hpos).2 (by rw [← hπ0]; exact hpc); rwa [← hπ0] at h9
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiCCTerm, stepProc, hpc, hx, hmn]
    have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
      have hne_a0 : cfg.nodeVal d.a0 ≠ .nodeAddr d.a0 := by rcases ha0_val with hv | hv <;> simp [hv]
      simp only [phiCCTerm, stepProc, hpc, hjπ, hpred, Function.update_self,
        Function.update_of_ne (ha0 π).symm, hne_a0, reduceCtorEq, ite_true, ite_false]
      split_ifs <;> (try contradiction) <;> omega
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc]
    simp only [alphaCC, hjπ]; omega
  | line8 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    obtain ⟨q, hvq⟩ := h.I11_v π (Or.inl hpc)
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc, hvq]
    by_cases hπq : π = q
    · subst hπq
      have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
          phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx; simp [phiCCTerm, stepProc, hpc, hvq, hx]
      have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π + 4 := by
        simp only [phiCCTerm, stepProc, hpc, hvq, hjπ, Function.update_self, reduceCtorEq, ite_true,
          ite_false]
        split_ifs <;> omega
      simp only [alphaCC, hjπ]; omega
    · have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π + phiCCTerm cfg q =
          phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π + phiCCTerm (stepProc cfg π).cfg' q := by
        apply sum_univ_update_two hπq; intro x hxπ hxq
        simp [phiCCTerm, stepProc, hpc, hvq, hxπ, hxq]
      have ht1 : phiCCTerm (stepProc cfg π).cfg' π = phiCCTerm cfg π := by
        simp [phiCCTerm, stepProc, hpc, hvq, hjπ, hπq]
      have ht2 : phiCCTerm (stepProc cfg π).cfg' q ≤ phiCCTerm cfg q + 4 := by
        simp only [phiCCTerm, stepProc, hpc, hvq, Function.update_self,
          Function.update_of_ne (Ne.symm hπq)]
        split_ifs <;> omega
      simp only [alphaCC, hjπ]; omega
  | line9 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    have hact : (cfg.pc π).inQueueActive = true := by simp [hpc, PC.inQueueActive]
    obtain ⟨i, hi, hQi⟩ := h.exists_idx_of_mem (h.mem_Q_of_inQueueActive hact)
    cases i with
    | zero =>
      have hpred : cfg.pred π = d.a0 := by rw [← hQi]; exact h.I3_head hi
      have htok : cfg.nodeVal d.a0 = .token := (h.I9_nonempty hi).1 (by rw [hQi, hpc]; decide)
      have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
          phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx
        simp [phiCCTerm, stepProc, hpc, hpred, htok, hx, ha0 x]
      have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
        simp [phiCCTerm, stepProc, hpc, hjπ, hpred, htok, ha0 π]
      have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc, hpred, htok]
      simp only [alphaCC, hjπ]; omega
    | succ j =>
      have hj : j < d.Q.length := by omega
      have hpred : cfg.pred π = cfg.mynode d.Q[j] := by rw [← hQi]; exact h.I3_succ j hi
      have hne_qj : π ≠ d.Q[j] := fun heq => by
        have := h.Q_idx_eq hi hj (hQi.trans heq); omega
      rcases h.pc_cases_of_mem_Q (List.getElem_mem hj) with hqj_act | hqj_ab
      · have hval := h.I7_mid_active j hi hqj_act; rw [hQi] at hval
        have hcost : (stepProc cfg π).ccCost = 1 := by
          rcases hval with hv | hv <;> simp [stepProc, hpc, hpred, hv]
        have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
            phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
          apply sum_univ_update_one; intro x hx
          by_cases hxj : x = d.Q[j]
          · subst hxj; rcases hval with hv | hv <;> simp [phiCCTerm, stepProc, hpc, hpred, hv, hx]
          · have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
            rcases hval with hv | hv <;> simp [phiCCTerm, stepProc, hpc, hpred, hv, hx, hmn]
        have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
          have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
          rcases hval with hv | hv <;> simp [phiCCTerm, stepProc, hpc, hjπ, hpred, hv, hmn]
        simp only [alphaCC, hjπ]; omega
      · have hval := h.I7_aborted j hj hqj_ab
        have hjqj : cfg.joined d.Q[j] = true := joined_of_mem_Q h (List.getElem_mem hj)
        have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc, hpred, hval]
        have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π + phiCCTerm cfg d.Q[j] =
            phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π +
              phiCCTerm (stepProc cfg π).cfg' d.Q[j] := by
          apply sum_univ_update_two hne_qj; intro x hxπ hxj
          have hmn : cfg.mynode x ≠ cfg.mynode d.Q[j] := fun heq => hxj (hinj heq)
          simp [phiCCTerm, stepProc, hpc, hpred, hval, hxπ, hmn]
        have hnv_π : cfg.nodeVal (cfg.mynode π) = .nil ∨
            ∃ q, cfg.nodeVal (cfg.mynode π) = .goAddr q := by
          by_cases hlast : j + 1 + 1 = d.Q.length
          · exact Or.inl (by simpa [hQi] using h.I7_last_active (j + 1) hi hlast (by rw [hQi]; exact hact))
          · rcases h.I7_mid_active (j + 1) (by omega) (by rw [hQi]; exact hact) with hnil | hgo
            · exact Or.inl (by simpa [hQi] using hnil)
            · exact Or.inr ⟨d.Q[j + 2], by simpa [hQi] using hgo⟩
        have hne_pred' : cfg.nodeVal (cfg.mynode π) ≠ .nodeAddr (cfg.pred d.Q[j]) := by
          rcases hnv_π with hv | ⟨q, hv⟩ <;> simp [hv]
        have hmn : cfg.mynode π ≠ cfg.mynode d.Q[j] := fun heq => hne_qj (hinj heq)
        have hterm_qj : phiCCTerm (stepProc cfg π).cfg' d.Q[j] + 1 = phiCCTerm cfg d.Q[j] := by
          simp [phiCCTerm, stepProc, hpc, hpred, hval, hne_qj.symm, hjqj]; omega
        have hterm_π : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π := by
          simp [phiCCTerm, stepProc, hpc, hjπ, hpred, hval, hmn, hne_pred']
        simp only [alphaCC, hjπ]; omega
  | line10 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
        phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
      apply sum_univ_update_one; intro x hx
      have hmn : cfg.mynode x ≠ cfg.mynode π := fun heq => hx (hinj heq)
      simp [phiCCTerm, stepProc, hpc, hx, hmn]
    have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π + 1 := by
      simp only [phiCCTerm, stepProc, hpc, hjπ, Function.update_self, reduceCtorEq, ite_true,
        ite_false]
      split_ifs <;> (try contradiction) <;> omega
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc]
    simp only [alphaCC, hjπ]; omega
  | line11 =>
    have hjπ := joined_of_pc_ne_line1 h (by rw [hpc]; decide)
    obtain ⟨q, hvq⟩ := h.I11_v π (Or.inr hpc)
    have hcost : (stepProc cfg π).ccCost = 1 := by simp [stepProc, hpc, hvq]
    by_cases hπq : π = q
    · subst hπq
      have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π =
          phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π := by
        apply sum_univ_update_one; intro x hx; simp [phiCCTerm, stepProc, hpc, hvq, hx]
      have hterm : phiCCTerm (stepProc cfg π).cfg' π ≤ phiCCTerm cfg π + 4 := by
        simp only [phiCCTerm, stepProc, hpc, hvq, hjπ, Function.update_self, reduceCtorEq, ite_true,
          ite_false]
        split_ifs <;> omega
      simp only [alphaCC, hjπ]; omega
    · have hsum : phiCC (stepProc cfg π).cfg' + phiCCTerm cfg π + phiCCTerm cfg q =
          phiCC cfg + phiCCTerm (stepProc cfg π).cfg' π + phiCCTerm (stepProc cfg π).cfg' q := by
        apply sum_univ_update_two hπq; intro x hxπ hxq
        simp [phiCCTerm, stepProc, hpc, hvq, hxπ, hxq]
      have ht1 : phiCCTerm (stepProc cfg π).cfg' π = phiCCTerm cfg π := by
        simp [phiCCTerm, stepProc, hpc, hvq, hjπ, hπq]
      have ht2 : phiCCTerm (stepProc cfg π).cfg' q ≤ phiCCTerm cfg q + 4 := by
        simp only [phiCCTerm, stepProc, hpc, hvq, Function.update_self,
          Function.update_of_ne (Ne.symm hπq)]
        split_ifs <;> omega
      simp only [alphaCC, hjπ]; omega

/-- Per-process remaining-attempt CC credit `remCC` (`11` per attempt + `1` first-join credit). -/
def remCC : PC → Nat
  | .line1 => 0
  | .line2 => 10
  | .line3 => 9
  | .line4 => 8
  | .line5 => 8
  | .line6 => 8
  | .line7 => 6
  | .line8 => 5
  | .line9 => 8
  | .line10 => 7
  | .line11 => 5

/-- Sum of remaining-attempt CC credits across all processes. -/
def sumRemCC {n : Nat} (cfg : JJ18Cfg n) : Nat :=
  ∑ p : Fin n, remCC (cfg.pc p)

/-- Per-step CC credit transition inequality: `alphaCC pc + remCC pc' ≤ remCC pc + 11 * 1{pc = line1}`. -/
private theorem remCC_step {n : Nat} (cfg : JJ18Cfg n) (π : Fin n) :
    alphaCC (cfg.pc π) + remCC ((stepProc cfg π).cfg'.pc π) ≤
      remCC (cfg.pc π) + if (stepProc cfg π).startedAttempt then 11 else 0 := by
  cases hpc : cfg.pc π
  · simp only [stepProc, hpc, Function.update_self, alphaCC, remCC, ite_true]
    split_ifs <;> decide
  · simp [stepProc, hpc, alphaCC, remCC]
  · simp only [stepProc, hpc, stepFASPred, alphaCC, remCC]
    cases cfg.nodeVal (cfg.pred π) <;> simp
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaCC, remCC]
    split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaCC, remCC]
    split_ifs <;> decide
  · simp only [stepProc, hpc, stepFASPred, alphaCC, remCC]
    cases cfg.nodeVal (cfg.pred π) <;> simp
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
  · simp only [stepProc, hpc, Function.update_self, alphaCC, remCC]
    split_ifs <;> decide
  · simp only [stepProc, hpc, alphaCC, remCC]; cases cfg.v π <;> simp
  · simp only [stepProc, hpc, alphaCC, remCC]; cases cfg.nodeVal (cfg.pred π) <;> simp
  · simp only [stepProc, hpc, Function.update_self, alphaCC, remCC]
    split_ifs <;> decide
  · simp only [stepProc, hpc, alphaCC, remCC]; cases cfg.v π <;> simp

/-- Number of joined processes never exceeds `totalAttempts σ`. -/
theorem joinedCount_le_totalAttempts {n : Nat} (σ : Schedule n) :
    joinedCount (execCfg (initCfg n) σ) ≤ totalAttempts σ := by
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c →
      joinedCount (execCfg c τ) ≤ joinedCount c + totalAttempts_from c τ := by
    intro c τ
    induction τ generalizing c with
    | nil => intro _; simp [execCfg, totalAttempts_from]
    | cons a τ ih =>
      intro hrc
      have hih := ih (stepAct c a).cfg' (hrc.step a)
      cases a with
      | abort q =>
        have hs0 : (stepAct c (.abort q)).startedAttempt = false := rfl
        have hj0 : joinedCount (stepAct c (.abort q)).cfg' = joinedCount c := joinedCount_abort c q
        simp only [execCfg, totalAttempts_from, hs0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hj0] at hih; exact hih
      | step π =>
        have hj := joinedCount_stepProc c π
        have hstart : c.joined π = false → (stepProc c π).startedAttempt = true := by
          intro hnf
          have h1 := ((mainInv_extractDecomp hrc).I_joined π hnf).2.1
          simp [stepProc, h1]
        dsimp only [stepAct] at hih
        simp only [execCfg, totalAttempts_from, stepAct]
        cases hjp : c.joined π
        · have hs := hstart hjp
          rw [hj] at hih; simp only [hs, hjp, Bool.false_eq_true, ite_true, ite_false] at hih ⊢; omega
        · rw [hj] at hih; simp only [hjp, ite_true] at hih ⊢; omega
  have h0 := hgen (initCfg n) σ (reachable_init n)
  simpa [totalAttempts] using h0

/-- **Theorem 5.4 (Repaired CC Amortized RMR Bounds):** For every finite schedule `σ`:
1. `totalRMR_CC σ ≤ 11 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ)`,
2. `totalRMR_CC σ ≤ 12 * totalAttempts σ`,
3. `totalRMR_CC σ ≤ 11 * totalAttempts σ + n`. -/
theorem theorem_5_4_cc_bound {n : Nat} (σ : Schedule n) :
    totalRMR_CC σ ≤ 11 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) ∧
      totalRMR_CC σ ≤ 12 * totalAttempts σ ∧
      totalRMR_CC σ ≤ 11 * totalAttempts σ + n := by
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c →
      totalRMR_CC_from c τ + phiCC (execCfg c τ) + sumRemCC (execCfg c τ) + joinedCount c ≤
        phiCC c + sumRemCC c + 11 * totalAttempts_from c τ + joinedCount (execCfg c τ) := by
    intro c τ
    induction τ generalizing c with
    | nil => intro _; simp [totalRMR_CC_from, totalAttempts_from, execCfg]
    | cons a τ ih =>
      intro hrc
      have hih := ih (stepAct c a).cfg' (hrc.step a)
      cases a with
      | abort q =>
        have hphi : phiCC (stepAct c (.abort q)).cfg' = phiCC c := rfl
        have hrem : sumRemCC (stepAct c (.abort q)).cfg' = sumRemCC c := rfl
        have hj : joinedCount (stepAct c (.abort q)).cfg' = joinedCount c := rfl
        have hc0 : (stepAct c (.abort q)).ccCost = 0 := rfl
        have hs0 : (stepAct c (.abort q)).startedAttempt = false := rfl
        simp only [totalRMR_CC_from, totalAttempts_from, execCfg, hc0, hs0, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add]
        rw [hphi, hrem, hj] at hih; exact hih
      | step π =>
        have h53 := lemma_5_3_cc (mainInv_extractDecomp hrc) π
        have hrem_sum : sumRemCC (stepProc c π).cfg' + remCC (c.pc π) =
            sumRemCC c + remCC ((stepProc c π).cfg'.pc π) := by
          unfold sumRemCC
          exact sum_univ_update_one (f := fun x => remCC (c.pc x))
            (f' := fun x => remCC ((stepProc c π).cfg'.pc x))
            (fun x hx => by rw [(stepProc_other_locals c (Ne.symm hx)).1])
        have hrem_step := remCC_step c π
        have hj := joinedCount_stepProc c π
        dsimp only [stepAct] at hih
        simp only [totalRMR_CC_from, totalAttempts_from, execCfg, stepAct]
        by_cases hs : (stepProc c π).startedAttempt = true
        · simp only [hs, ite_true] at hrem_step ⊢; omega
        · simp only [hs, Bool.false_eq_true, ite_false] at hrem_step ⊢; omega
  have h0 := hgen (initCfg n) σ (reachable_init n)
  have hrem0 : sumRemCC (initCfg n) = 0 := by simp [sumRemCC, remCC, initCfg]
  simp only [phiCC_init, hrem0, joinedCount_init, Nat.add_zero, Nat.zero_add] at h0
  have h1 : totalRMR_CC σ ≤ 11 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) := by
    unfold totalRMR_CC totalAttempts; omega
  have hj_att := joinedCount_le_totalAttempts σ
  have hj_n := joinedCount_le_n (execCfg (initCfg n) σ)
  exact ⟨h1, by omega, by omega⟩

/-- Per-process remaining-attempt CC credit for abort-free executions (`9` + `1` join `≤ 10`). -/
def remCCNoAbort : PC → Nat
  | .line1 => 0
  | .line2 => 8
  | .line3 => 7
  | .line4 => 6
  | .line5 => 6
  | .line6 => 6
  | .line7 => 6
  | .line8 => 5
  | .line9 => 0
  | .line10 => 0
  | .line11 => 0

/-- **Abort-Free CC Bound (`≤ 10` per successful attempt):** Under any abort-free schedule `σ`,
`totalRMR_CC σ ≤ 9 * totalAttempts σ + joinedCount ≤ 10 * totalAttempts σ`. -/
theorem theorem_5_4_cc_abort_free_bound {n : Nat} {σ : Schedule n} (haf_σ : AbortFree σ) :
    totalRMR_CC σ ≤ 9 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) ∧
      totalRMR_CC σ ≤ 10 * totalAttempts σ := by
  let sumR (c : JJ18Cfg n) : Nat := ∑ p : Fin n, remCCNoAbort (c.pc p)
  have hgen : ∀ (c : JJ18Cfg n) (τ : Schedule n), Reachable c → NoAbortCfg c → AbortFree τ →
      totalRMR_CC_from c τ + phiCC (execCfg c τ) + sumR (execCfg c τ) + joinedCount c ≤
        phiCC c + sumR c + 9 * totalAttempts_from c τ + joinedCount (execCfg c τ) := by
    intro c τ
    induction τ generalizing c with
    | nil => intro _ _ _; simp [totalRMR_CC_from, totalAttempts_from, execCfg]
    | cons a τ ih =>
      intro hrc hna hτ
      cases a with
      | abort q => exact False.elim (hτ (.abort q) List.mem_cons_self q rfl)
      | step π =>
        have hih := ih (stepProc c π).cfg' (hrc.step (.step π)) (noAbortCfg_stepProc hna π)
          (fun b hb => hτ b (List.mem_cons_of_mem _ hb))
        have h53 := lemma_5_3_cc (mainInv_extractDecomp hrc) π
        have hrem_sum : sumR (stepProc c π).cfg' + remCCNoAbort (c.pc π) =
            sumR c + remCCNoAbort ((stepProc c π).cfg'.pc π) := by
          dsimp only [sumR]
          exact sum_univ_update_one (f := fun x => remCCNoAbort (c.pc x))
            (f' := fun x => remCCNoAbort ((stepProc c π).cfg'.pc x))
            (fun x hx => by rw [(stepProc_other_locals c (Ne.symm hx)).1])
        obtain ⟨hafπ, h9, h10, h11⟩ := hna π
        have hrem_step : alphaCC (c.pc π) + remCCNoAbort ((stepProc c π).cfg'.pc π) ≤
            remCCNoAbort (c.pc π) + if (stepProc c π).startedAttempt then 9 else 0 := by
          cases hpc : c.pc π
          · simp only [stepProc, hpc, Function.update_self, alphaCC, remCCNoAbort, ite_true]
            split_ifs <;> decide
          · simp [stepProc, hpc, alphaCC, remCCNoAbort]
          · simp only [stepProc, hpc, stepFASPred, alphaCC, remCCNoAbort, hafπ]
            cases c.nodeVal (c.pred π) <;> simp
            split_ifs <;> decide
          · simp only [stepProc, hpc, hafπ, Bool.false_eq_true, ↓reduceIte, Function.update_self,
              alphaCC, remCCNoAbort]
            split_ifs <;> decide
          · simp [stepProc, hpc, hafπ, alphaCC, remCCNoAbort]
          · simp only [stepProc, hpc, stepFASPred, alphaCC, remCCNoAbort, hafπ]
            cases c.nodeVal (c.pred π) <;> simp
            split_ifs <;> decide
          · simp only [stepProc, hpc, Function.update_self, alphaCC, remCCNoAbort]
            split_ifs <;> decide
          · simp only [stepProc, hpc, alphaCC, remCCNoAbort]; cases c.v π <;> simp
          · exact False.elim (h9 hpc)
          · exact False.elim (h10 hpc)
          · exact False.elim (h11 hpc)
        have hj := joinedCount_stepProc c π
        simp only [totalRMR_CC_from, totalAttempts_from, execCfg, stepAct]
        by_cases hs : (stepProc c π).startedAttempt = true
        · simp only [hs, ite_true] at hrem_step ⊢; omega
        · simp only [hs, Bool.false_eq_true, ite_false] at hrem_step ⊢; omega
  have hna0 : NoAbortCfg (initCfg n) := fun _ => by simp [initCfg]
  have h0 := hgen (initCfg n) σ (reachable_init n) hna0 haf_σ
  have hrem0 : sumR (initCfg n) = 0 := by simp [sumR, remCCNoAbort, initCfg]
  simp only [phiCC_init, hrem0, joinedCount_init, Nat.add_zero, Nat.zero_add] at h0
  have h1 : totalRMR_CC σ ≤ 9 * totalAttempts σ + joinedCount (execCfg (initCfg n) σ) := by
    unfold totalRMR_CC totalAttempts; omega
  have hj_att := joinedCount_le_totalAttempts σ
  exact ⟨h1, by omega⟩

/-! ## Section 6: Concrete `n = 2` Witnesses Refuting Paper's `α_CC(8), α_CC(11) ≤ 4` -/

/-- `n = 2` schedule reaching a configuration where process `0` is at Line `8` and process `1` has
`go 1 = false` and `cached 1 = true`, so Line `8` incurs exact CC amortized cost `5 > 4`. -/
def ccLine8WitnessSched : Schedule 2 :=
  [ .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1, .step 1,
    .step 0 ]

/-- **Exact `α_CC(8) = 5` Witness (Refuting Paper's `≤ 4` on p. 17):**
In the reachable configuration reached by `ccLine8WitnessSched`, process `0` is at Line `8` with
`v 0 = &go_1`, `go 1 = false`, and `cached 1 = true`; executing Line `8` has `ccCost = 1` and
`ΔΦ_CC = +4` (`+3` for `go_1 := true`, `+1` for evicting `go_1` from cache), giving exact
amortized cost `5 > 4`. -/
theorem cc_line8_witness_five :
    let cfg := execCfg (initCfg 2) ccLine8WitnessSched
    let out := stepProc cfg 0
    cfg.pc 0 = .line8 ∧ cfg.go 1 = false ∧ cfg.cached 1 = true ∧
      out.ccCost = 1 ∧ out.ccCost + phiCC out.cfg' = phiCC cfg + 5 := by
  decide

/-- `n = 3` schedule reaching a configuration where process `1` is at Line `11` with `v 1 = &go_2`,
`go 2 = false`, and `cached 2 = true` (process `0` holds CS while `1` aborts ahead of `2`), so
Line `11` incurs exact CC amortized cost `5 > 4`. -/
def ccLine11WitnessSched : Schedule 3 :=
  [ .step 0, .step 0, .step 0,
    .step 1, .step 1, .step 1,
    .step 2, .step 2, .step 2, .step 2,
    .abort 1, .step 1, .step 1, .step 1 ]

/-- **Exact `α_CC(11) = 5` Witness (Refuting Paper's `≤ 4` on p. 17):**
In the reachable configuration reached by `ccLine11WitnessSched`, process `1` is at Line `11` with
`v 1 = &go_2`, `go 2 = false`, and `cached 2 = true`; executing Line `11` has `ccCost = 1` and
`ΔΦ_CC = +4`, giving exact amortized cost `5 > 4`. -/
theorem cc_line11_witness_five :
    let cfg := execCfg (initCfg 3) ccLine11WitnessSched
    let out := stepProc cfg 1
    cfg.pc 1 = .line11 ∧ cfg.go 2 = false ∧ cfg.cached 2 = true ∧
      out.ccCost = 1 ∧ out.ccCost + phiCC out.cfg' = phiCC cfg + 5 := by
  decide

end PNP.JayantiJ18StarvationAndAmortizedRMR
