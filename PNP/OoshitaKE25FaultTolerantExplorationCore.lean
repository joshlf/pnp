/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OoshitaKE25RingModelCore

/-!
# Crash-Tolerant Perpetual Exploration in FSYNC with `f + 2` Robots

This module formalizes Algorithm 1 and Section 3.2 of:
- Fukuhito Ooshita, Naoki Kitamura, Ryota Eguchi, Michiko Inoue, Hirotsugu Kakugawa, Sayaka Kamei,
  Masahiro Shibata, and Yuichi Sudo, *"Crash-Tolerant Perpetual Exploration with Myopic Luminous
  Robots on Rings"*, *OPODIS 2024*, LIPIcs Vol. 324, Art. 12, pp. 12:1-12:16
  (`doi:10.4230/LIPIcs.OPODIS.2024.12`).

## Main Contents

1. **Ring Neighbor Geometry and Counting Helpers (Section 1):**
   - Distinctness and non-adjacency properties on `ringTrack n hn` for `4 <= n`, full ring
     reachability (`ringReachable_all`), finite boolean counting (`countFin`), and natural-index
     pigeonhole bounds (`countNat_le_countFin_of_witness`).
2. **Algorithm 1 Colors, Unoriented Equivariant Transitions, and Full-Cycle FSYNC (Section 2):**
   - `Alg1Col f` (`3 * f + 2` colors: `F_0..F_f`, `B_0..B_f`, `S_1..S_f`), `allAlg1Cols`,
     `maxIndexIn`, `bagCmp`, `alg1`, `FsyncCycleStep` (supporting both pre-Compute and
     Compute-before-Move crashes), and embedding `fsyncStep_to_cycleStep`.
3. **Strengthened Legitimate Configurations and Recovery State Machine (Section 3):**
   - Strengthened `Definition 3` (`Legitimate`, adding the spare-slot crash-budget invariant
     `slotInv`), `Definition 4` (`GammaSafe`, `GammaF`, `GammaB`, `GammaFB`), and the complete
     10-mode reachable invariant `Alg1Inv` covering multi-step spare shifting (`Case 1-2`),
     compute-before-move crashes of `F_m` (`Case 3-1`, `Case 3-2` entering `Gamma_{m+2}^b`),
     `B_m` crashes during waiting, and local-vs-global `m(gamma)` agreement (`mLocal_eq_global`).
4. **Local-vs-Global Agreement and Spare Evaluation (`Section 4`, Part A):**
   - `mLocal_eq_global`, `step_orient_rule`, `eval_S1`, and `eval_S_shift` (with `Lemma 5`
     through `Theorem 10` proved in `PNP.OoshitaKE25FaultTolerantExplorationTheorem`).
-/

set_option autoImplicit false

namespace PNP.OoshitaKE25

/-! ## Section 1: Ring Geometry (`n >= 4`) and Constructive Counting Helpers -/

/-- On a ring of size `n >= 4`, forward and backward neighbors of `p` are distinct. -/
theorem ringMove_true_ne_false (n : Nat) (hn : 4 <= n) (p : Fin n) :
    Not (ringMove n (by omega) p true = ringMove n (by omega) p false) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ringMove] at hv
  have hp := p.isLt
  by_cases h1 : p.val + 1 < n <;> by_cases h0 : p.val = 0
  . have h0b : (0 + n - 1) % n = n - 1 := by
      rw [show 0 + n - 1 = n - 1 from by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h0] at h1 hv; rw [Nat.mod_eq_of_lt h1, h0b] at hv; omega
  . have hg : p.val + n - 1 = n + (p.val - 1) := by omega
    rw [Nat.mod_eq_of_lt h1, hg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  . omega
  . have hpn : p.val + 1 = n := by omega
    have hg : p.val + n - 1 = n + (p.val - 1) := by omega
    rw [hpn, Nat.mod_self, hg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Stepping one edge along `ringTrack n` never stays at `p` when `4 <= n`. -/
theorem ringMove_ne_self (n : Nat) (hn : 4 <= n) (p : Fin n) (d : Bool) :
    Not (ringMove n (by omega) p d = p) := by
  intro h
  have hv := congrArg Fin.val h
  have hp := p.isLt
  cases d <;> simp only [ringMove] at hv
  . by_cases h0 : p.val = 0
    . have h0b : (0 + n - 1) % n = n - 1 := by
        rw [show 0 + n - 1 = n - 1 from by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0, h0b] at hv; omega
    . have hg : p.val + n - 1 = n + (p.val - 1) := by omega
      rw [hg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  . by_cases h1 : p.val + 1 < n
    . rw [Nat.mod_eq_of_lt h1] at hv; omega
    . have hpn : p.val + 1 = n := by omega
      rw [hpn, Nat.mod_self] at hv; omega

/-- Predicate asserting that `p` is neither `u` nor any neighbor of `u` on `ringTrack n`. -/
def NotNear (n : Nat) (hn : 0 < n) (p u : Fin n) : Prop :=
  Not (p = u) /\ forall d : Bool, Not (p = walk (ringTrack n hn) u d 1)

/-- Moving away from neighbor `walk u d 1` reaches a node `NotNear` to `walk u d 1`. -/
theorem notNear_opp (n : Nat) (hn : 4 <= n) (u : Fin n) (d : Bool) :
    NotNear n (by omega) (walk (ringTrack n (by omega)) u (!d) 1)
      (walk (ringTrack n (by omega)) u d 1) := by
  let T := ringTrack n (by omega)
  have h1ne : Not (walk T u (!d) 1 = walk T u d 1) := by
    cases d
    . exact ringMove_true_ne_false n hn u
    . exact fun h => ringMove_true_ne_false n hn u h.symm
  refine And.intro h1ne ?_
  intro b heq; cases b <;> cases d
  . have hv := congrArg Fin.val heq
    have hwa : walk T (walk T u false 1) false 1 = walk T u false 2 := (walk_add T u false 1 1).symm
    change (walk (ringTrack n (by omega)) u true 1).val =
      (walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) u false 1) false 1).val at hv
    rw [hwa, ringWalk_true n (by omega), ringWalk_false n (by omega),
      Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    have hu := u.isLt
    by_cases hu1 : u.val + 1 < n <;> by_cases hu2 : u.val < 2
    . rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt (by omega : u.val + (n - 2) < n)] at hv; omega
    . have hg : u.val + (n - 2) = n + (u.val - 2) := by omega
      rw [Nat.mod_eq_of_lt hu1, hg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
    . omega
    . have hg : u.val + (n - 2) = n + (u.val - 2) := by omega
      rw [show u.val + 1 = n from by omega, Nat.mod_self, hg,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  . have hcan : walk T (walk T u true 1) false 1 = u := T.move_true_false u
    rw [hcan] at heq; exact ringMove_ne_self n hn u false heq
  . have hcan : walk T (walk T u false 1) true 1 = u := T.move_false_true u
    rw [hcan] at heq; exact ringMove_ne_self n hn u true heq
  . have hv := congrArg Fin.val heq
    have hwa : walk T (walk T u true 1) true 1 = walk T u true 2 := (walk_add T u true 1 1).symm
    change (walk (ringTrack n (by omega)) u false 1).val =
      (walk (ringTrack n (by omega)) (walk (ringTrack n (by omega)) u true 1) true 1).val at hv
    rw [hwa, ringWalk_false n (by omega), ringWalk_true n (by omega),
      Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    have hu := u.isLt
    by_cases hu0 : u.val = 0
    . have h0b : (0 + (n - 1)) % n = n - 1 := by
        rw [show 0 + (n - 1) = n - 1 from by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hu0, h0b, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv; omega
    . have hg : u.val + (n - 1) = n + (u.val - 1) := by omega
      rw [hg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
      by_cases hu2 : u.val + 2 < n
      . rw [Nat.mod_eq_of_lt hu2] at hv; omega
      . have hg2 : u.val + 2 = n + (u.val + 2 - n) := by omega
        rw [hg2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Every node `v` on `ringTrack n` is visited from `u` along `dir` after `t0` steps. -/
theorem ringReachable_all (n : Nat) (hn : 0 < n) (u : Fin n) (dir : Bool) (v : Fin n)
    (t0 : Nat) : exists k, t0 <= k /\ walk (ringTrack n hn) u dir k = v := by
  cases dir with
  | true =>
    let rem : Nat := (v.val + n - (u.val + t0) % n) % n
    refine Exists.intro (t0 + rem) (And.intro (by omega) (Fin.ext ?_))
    rw [ringWalk_true, <- Nat.add_assoc, Nat.add_mod_mod]
    have h2 := Nat.mod_lt (u.val + t0) hn
    have hv := v.isLt
    have h4 : (u.val + t0) % n + (v.val + n - (u.val + t0) % n) = v.val + n := by omega
    rw [<- Nat.mod_add_mod, h4, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  | false =>
    let target : Nat := (u.val + n - v.val) % n
    let k : Nat := (t0 / n + 1) * n + target
    have hmul : t0 < (t0 / n + 1) * n := by
      have hdm := Nat.div_add_mod t0 n
      have hmod := Nat.mod_lt t0 hn
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    refine Exists.intro k (And.intro (by omega) (Fin.ext ?_))
    rw [ringWalk_false]
    have hkmod : k % n = target := by
      dsimp only [k]; rw [Nat.mul_add_mod_of_lt]; exact Nat.mod_lt _ hn
    rw [hkmod]
    have hu := u.isLt; have hv := v.isLt
    by_cases hle : v.val <= u.val
    . have ht : target = u.val - v.val := by
        dsimp only [target]
        have hs : u.val + n - v.val = n + (u.val - v.val) := by omega
        rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [ht]
      by_cases heq : u.val = v.val
      . rw [heq, Nat.sub_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      . have hs : u.val + (n - (u.val - v.val)) = n + v.val := by omega
        rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
    . have ht : target = u.val + n - v.val := Nat.mod_eq_of_lt (by omega)
      rw [ht, show u.val + (n - (u.val + n - v.val)) = v.val by omega, Nat.mod_eq_of_lt hv]

/-- Auxiliary recursive count of `Fin R` elements satisfying `p` with index `< k`. -/
def countFinAux {R : Nat} (p : Fin R -> Bool) : (k : Nat) -> k <= R -> Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := countFinAux p k (Nat.le_of_succ_le hk)
    if p (Fin.mk k hk) = true then rest + 1 else rest

/-- Number of elements `r : Fin R` satisfying `p r = true`. -/
def countFin (R : Nat) (p : Fin R -> Bool) : Nat :=
  countFinAux p R (Nat.le_refl R)

/-- Monotonicity of `countFinAux` under pointwise implication. -/
theorem countFinAux_mono {R : Nat} (p q : Fin R -> Bool)
    (h : forall r, p r = true -> q r = true) :
    forall (k : Nat) (hk : k <= R), countFinAux p k hk <= countFinAux q k hk := by
  intro k; induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk; simp only [countFinAux]
    have ihr := ih (Nat.le_of_succ_le hk)
    by_cases hp : p (Fin.mk k hk) = true
    . rw [ite_eq_left hp, ite_eq_left (h _ hp)]; omega
    . rw [ite_eq_right hp]
      by_cases hq : q (Fin.mk k hk) = true
      . rw [ite_eq_left hq]; omega
      . rw [ite_eq_right hq]; exact ihr

/-- Monotonicity of `countFin` under pointwise implication. -/
theorem countFin_mono {R : Nat} (p q : Fin R -> Bool)
    (h : forall r, p r = true -> q r = true) : countFin R p <= countFin R q :=
  countFinAux_mono p q h R (Nat.le_refl R)

/-- Strict inequality on `countFin` when an extra witness `r0` satisfies `q` but not `p`. -/
theorem countFin_strict_of_witness {R : Nat} (p q : Fin R -> Bool)
    (h : forall r, p r = true -> q r = true) (r0 : Fin R)
    (hp0 : p r0 = false) (hq0 : q r0 = true) :
    countFin R p + 1 <= countFin R q := by
  have aux : forall (k : Nat) (hk : k <= R),
      r0.val < k -> countFinAux p k hk + 1 <= countFinAux q k hk := by
    intro k; induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro hk hlt; simp only [countFinAux]
      by_cases heq : r0.val = k
      . have hr : Fin.mk k hk = r0 := Fin.ext heq.symm
        rw [hr, hp0, hq0, ite_eq_right (by decide), ite_eq_left (rfl : true = true)]
        have hm := countFinAux_mono p q h k (Nat.le_of_succ_le hk); omega
      . have ihr := ih (Nat.le_of_succ_le hk) (by omega)
        by_cases hp : p (Fin.mk k hk) = true
        . rw [ite_eq_left hp, ite_eq_left (h _ hp)]; omega
        . rw [ite_eq_right hp]
          by_cases hq : q (Fin.mk k hk) = true
          . rw [ite_eq_left hq]; omega
          . rw [ite_eq_right hq]; exact ihr
  exact aux R (Nat.le_refl R) r0.isLt

/-- Partitioning `countFin R p` according to a boolean predicate `q`. -/
theorem countFin_split {R : Nat} (p q : Fin R -> Bool) :
    countFin R p = countFin R (fun r => p r && q r) + countFin R (fun r => p r && !q r) := by
  have aux : forall (k : Nat) (hk : k <= R),
      countFinAux p k hk =
        countFinAux (fun r => p r && q r) k hk + countFinAux (fun r => p r && !q r) k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [countFinAux]; rw [ih (Nat.le_of_succ_le hk)]
      by_cases hp : p (Fin.mk k hk) = true <;> by_cases hq : q (Fin.mk k hk) = true
      . simp [hp, hq]; omega
      . have hqf : q (Fin.mk k hk) = false := Bool.eq_false_iff.mpr hq
        simp [hp, hqf]; omega
      . have hpf : p (Fin.mk k hk) = false := Bool.eq_false_iff.mpr hp
        simp [hpf, hq]
      . have hpf : p (Fin.mk k hk) = false := Bool.eq_false_iff.mpr hp
        simp [hpf]
  exact aux R (Nat.le_refl R)

/-- `countFin R p + countFin R (fun r => !p r) = R`. -/
theorem countFin_add_not (R : Nat) (p : Fin R -> Bool) :
    countFin R p + countFin R (fun r => !p r) = R := by
  have aux : forall (k : Nat) (hk : k <= R),
      countFinAux p k hk + countFinAux (fun r => !p r) k hk = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [countFinAux]; have ihr := ih (Nat.le_of_succ_le hk)
      by_cases hp : p (Fin.mk k hk) = true
      . simp [hp]; omega
      . have hpf : p (Fin.mk k hk) = false := Bool.eq_false_iff.mpr hp
        simp [hpf]; omega
  exact aux R (Nat.le_refl R)

/-- `countFin` is `0` when `p` is identically `false`. -/
theorem countFin_eq_zero {R : Nat} (p : Fin R -> Bool) (hz : forall r, p r = false) :
    countFin R p = 0 := by
  have aux : forall (k : Nat) (hk : k <= R), countFinAux p k hk = 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [countFinAux, hz]; exact ih (Nat.le_of_succ_le hk)
  exact aux R (Nat.le_refl R)

/-- If at most one element satisfies `p`, then `countFin R p <= 1`. -/
theorem countFin_le_one {R : Nat} (p : Fin R -> Bool)
    (huniq : forall r1 r2, p r1 = true -> p r2 = true -> r1 = r2) : countFin R p <= 1 := by
  have aux : forall (k : Nat) (hk : k <= R), countFinAux p k hk <= 1 := by
    intro k; induction k with
    | zero => intro _; dsimp only [countFinAux]; exact Nat.zero_le 1
    | succ k ih =>
      intro hk; simp only [countFinAux]
      by_cases hp : p (Fin.mk k hk) = true
      . rw [ite_eq_left hp]
        have hz : forall (j : Nat) (hj : j <= R), j <= k -> countFinAux p j hj = 0 := by
          intro j; induction j with
          | zero => intro _ _; rfl
          | succ j ihj =>
            intro hj hjk; simp only [countFinAux]
            have hnot : Not (p (Fin.mk j hj) = true) := fun hpj => by
              have heq : j = k := congrArg Fin.val (huniq (Fin.mk j hj) (Fin.mk k hk) hpj hp)
              omega
            rw [ite_eq_right hnot]; exact ihj (Nat.le_of_succ_le hj) (by omega)
        rw [hz k (Nat.le_of_succ_le hk) (Nat.le_refl k)]
        omega
      . rw [ite_eq_right hp]; exact ih (Nat.le_of_succ_le hk)
  exact aux R (Nat.le_refl R)

/-- A positive `countFin` guarantees a witness satisfying `p`. -/
theorem exists_of_countFin_pos {R : Nat} (p : Fin R -> Bool) (hpos : 0 < countFin R p) :
    exists r, p r = true := by
  have aux : forall (k : Nat) (hk : k <= R), 0 < countFinAux p k hk -> exists r, p r = true := by
    intro k; induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro hk h; simp only [countFinAux] at h
      by_cases hp : p (Fin.mk k hk) = true
      . exact Exists.intro (Fin.mk k hk) hp
      . rw [ite_eq_right hp] at h; exact ih (Nat.le_of_succ_le hk) h
  exact aux R (Nat.le_refl R) hpos

/-- Count of natural numbers `j < k` satisfying `p j = true`. -/
def countNat (p : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | k + 1 => countNat p k + if p k = true then 1 else 0

/-- Filtered list of `j < k` satisfying `p j = true`. -/
def filterNat (p : Nat -> Bool) : Nat -> List Nat
  | 0 => []
  | k + 1 => if p k = true then k :: filterNat p k else filterNat p k

/-- Length of `filterNat p k` equals `countNat p k`. -/
theorem length_filterNat (p : Nat -> Bool) (k : Nat) :
    (filterNat p k).length = countNat p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [filterNat, countNat]
    by_cases hp : p k = true
    . rw [ite_eq_left hp, ite_eq_left hp, List.length_cons, ih]
    . rw [ite_eq_right hp, ite_eq_right hp, ih]; exact (Nat.add_zero _).symm

/-- Membership in `filterNat p k`. -/
theorem mem_filterNat_iff (p : Nat -> Bool) (k j : Nat) :
    MemL j (filterNat p k) <-> j < k /\ p j = true := by
  induction k with
  | zero => simp [filterNat]
  | succ k ih =>
    simp only [filterNat]
    by_cases hp : p k = true
    . rw [ite_eq_left hp]; constructor
      . intro hm; cases List.mem_cons.mp hm with
        | inl hjk => rw [hjk]; exact And.intro (Nat.lt_succ_self k) hp
        | inr hrest => have hr := ih.mp hrest; exact And.intro (Nat.lt_trans hr.1 (Nat.lt_succ_self k)) hr.2
      . intro h; by_cases heq : j = k
        . rw [heq]; exact List.mem_cons_self
        . exact List.mem_cons_of_mem k (ih.mpr (And.intro (by omega) h.2))
    . rw [ite_eq_right hp]; constructor
      . intro hm; have hr := ih.mp hm; exact And.intro (Nat.lt_trans hr.1 (Nat.lt_succ_self k)) hr.2
      . intro h; have hne : Not (j = k) := fun heq => by rw [heq] at h; exact hp h.2
        exact ih.mpr (And.intro (by omega) h.2)

/-- `filterNat p k` is duplicate-free. -/
theorem noDup_filterNat (p : Nat -> Bool) (k : Nat) : NoDup (filterNat p k) := by
  induction k with
  | zero => exact NoDup.nil
  | succ k ih =>
    simp only [filterNat]
    by_cases hp : p k = true
    . rw [ite_eq_left hp]; exact NoDup.cons (fun hm => Nat.lt_irrefl k ((mem_filterNat_iff p k k).mp hm).1) ih
    . rw [ite_eq_right hp]; exact ih

/-- List of elements of `Fin R` satisfying `h`. -/
def filterFinList (R : Nat) (h : Fin R -> Bool) : List (Fin R) :=
  (allFin R).filter h

/-- Length of `filterFinList R h` equals `countFin R h`. -/
theorem length_filterFinList (R : Nat) (h : Fin R -> Bool) :
    (filterFinList R h).length = countFin R h := by
  dsimp only [filterFinList, allFin, countFin]
  have aux : forall (k : Nat) (hk : k <= R),
      ((allFinAux k R hk).filter h).length = countFinAux h k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [allFinAux, countFinAux]
      by_cases hkx : h (Fin.mk k hk) = true
      . simp [hkx, ih (Nat.le_of_succ_le hk)]
      . simp [hkx, ih (Nat.le_of_succ_le hk)]
  exact aux R (Nat.le_refl R)

/-- Pigeonhole bound: if every `j < k` with `q j = true` has a witness `r` with `h r = true`
and `tag r = j`, then `countNat q k <= countFin R h`. -/
theorem countNat_le_countFin_of_witness {R : Nat} (k : Nat) (q : Nat -> Bool)
    (h : Fin R -> Bool) (tag : Fin R -> Nat)
    (hwit : forall j, j < k -> q j = true -> exists r, h r = true /\ tag r = j) :
    countNat q k <= countFin R h := by
  let xs : List Nat := filterNat q k
  let ys : List Nat := (filterFinList R h).map tag
  have hsub : forall z, MemL z xs -> MemL z ys := by
    intro z hz
    have hz' := (mem_filterNat_iff q k z).mp hz
    cases hwit z hz'.1 hz'.2 with | intro r hr =>
    have hm : MemL (tag r) ys :=
      List.mem_map_of_mem (List.mem_filter.mpr (And.intro (mem_allFin r) hr.1))
    rw [<- hr.2]; exact hm
  have hle := noDup_length_le xs ys (noDup_filterNat q k) hsub
  rw [length_filterNat, List.length_map, length_filterFinList] at hle
  exact hle

/-- Monotonicity of `countNat` up to a shifted residual error bound. -/
theorem countNat_le_add (q a b : Nat -> Bool) (k : Nat)
    (hsub : forall j, j < k -> q j = true -> a j = true \/ b j = true) :
    countNat q k <= countNat a k + countNat b k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countNat]
    have ihr := ih (fun j hj hq => hsub j (Nat.lt_trans hj (Nat.lt_succ_self k)) hq)
    by_cases hq : q k = true <;> by_cases ha : a k = true <;> by_cases hb : b k = true
    . simp [hq, ha, hb]; omega
    . simp [hq, ha, hb]; omega
    . simp [hq, ha, hb]; omega
    . exfalso; cases hsub k (Nat.lt_succ_self k) hq with | inl h1 => exact ha h1 | inr h2 => exact hb h2
    . simp [hq, ha, hb]; omega
    . simp [hq, ha, hb]; omega
    . simp [hq, ha, hb]; omega
    . simp [hq, ha, hb]; exact ihr

/-- Shifting `countNat p (k + 1)` pulls out `p 0`. -/
theorem countNat_succ_shift (p : Nat -> Bool) (k : Nat) :
    countNat p (k + 1) = (if p 0 = true then 1 else 0) + countNat (fun j => p (j + 1)) k := by
  induction k with
  | zero => simp only [countNat]; cases p 0 <;> simp
  | succ k ih =>
    change countNat p (k + 1) + (if p (k + 1) = true then 1 else 0) = _
    rw [ih]; simp only [countNat]; omega

/-! ## Section 2: Algorithm 1 Colors, Equivariant Rules, and Full-Cycle FSYNC -/

/-- The `3 * f + 2` light colors used by Algorithm 1 (`F_0..F_f`, `B_0..B_f`, `S_1..S_f`). -/
inductive Alg1Col (f : Nat) where
  | F : Fin (f + 1) -> Alg1Col f
  | B : Fin (f + 1) -> Alg1Col f
  | S : Fin f -> Alg1Col f
  deriving DecidableEq, Repr

/-- Complete enumeration of all `3 * f + 2` colors in `Alg1Col f`. -/
def allAlg1Cols (f : Nat) : List (Alg1Col f) :=
  (allFin (f + 1)).map Alg1Col.F ++ (allFin (f + 1)).map Alg1Col.B ++ (allFin f).map Alg1Col.S

/-- Every color `c : Alg1Col f` belongs to `allAlg1Cols f`. -/
theorem mem_allAlg1Cols (f : Nat) (c : Alg1Col f) : MemL c (allAlg1Cols f) := by
  cases c with
  | F i => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allFin i)))
  | B i => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (mem_allFin i)))
  | S i => exact List.mem_append_right _ (List.mem_map_of_mem (mem_allFin i))

/-- `allAlg1Cols f` has exact length `3 * f + 2`. -/
theorem length_allAlg1Cols (f : Nat) : (allAlg1Cols f).length = 3 * f + 2 := by
  simp only [allAlg1Cols, List.length_append, List.length_map, length_allFin]; omega

/-- Extracts the `0`-based spare index (`0 .. f - 1`, corresponding to `S_1 .. S_f`). -/
def spareIdx? {f : Nat} : Alg1Col f -> Option Nat
  | .S i => some i.val
  | _ => none

/-- Boolean check for whether a color bag contains at least one robot of color `c`. -/
def bagHas {f : Nat} (b : ColorBag (Alg1Col f)) (c : Alg1Col f) : Bool :=
  decide (0 < b c)

/-- `bagHas b c = true` iff `0 < b c`. -/
theorem bagHas_iff {f : Nat} (b : ColorBag (Alg1Col f)) (c : Alg1Col f) :
    bagHas b c = true <-> 0 < b c :=
  decide_eq_true_iff

/-- Auxiliary computation of the largest index `i < k` such that `F_i` or `B_i` appears in
`bL`, `b0`, or `bR`. -/
def maxIndexInAux (f : Nat) (bL b0 bR : ColorBag (Alg1Col f)) :
    (k : Nat) -> k <= f + 1 -> Option (Fin (f + 1))
  | 0, _ => none
  | k + 1, hk =>
    let fk : Fin (f + 1) := Fin.mk k hk
    if bagHas bL (.F fk) || bagHas b0 (.F fk) || bagHas bR (.F fk) ||
       bagHas bL (.B fk) || bagHas b0 (.B fk) || bagHas bR (.B fk)
    then some fk
    else maxIndexInAux f bL b0 bR k (Nat.le_of_succ_le hk)

/-- Maximum index `m` of `F_i` or `B_i` present in `C_all = C_{-1} union C_0 union C_1`. -/
def maxIndexIn (f : Nat) (bL b0 bR : ColorBag (Alg1Col f)) : Option (Fin (f + 1)) :=
  maxIndexInAux f bL b0 bR (f + 1) (Nat.le_refl (f + 1))

/-- Swapping `bL` and `bR` leaves `maxIndexIn` unchanged. -/
theorem maxIndexIn_swap (f : Nat) (bL b0 bR : ColorBag (Alg1Col f)) :
    maxIndexIn f bR b0 bL = maxIndexIn f bL b0 bR := by
  dsimp only [maxIndexIn]
  have aux : forall (k : Nat) (hk : k <= f + 1),
      maxIndexInAux f bR b0 bL k hk = maxIndexInAux f bL b0 bR k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [maxIndexInAux]
      have hs :
          (bagHas bR (.F (Fin.mk k hk)) || bagHas b0 (.F (Fin.mk k hk)) ||
            bagHas bL (.F (Fin.mk k hk)) || bagHas bR (.B (Fin.mk k hk)) ||
            bagHas b0 (.B (Fin.mk k hk)) || bagHas bL (.B (Fin.mk k hk))) =
          (bagHas bL (.F (Fin.mk k hk)) || bagHas b0 (.F (Fin.mk k hk)) ||
            bagHas bR (.F (Fin.mk k hk)) || bagHas bL (.B (Fin.mk k hk)) ||
            bagHas b0 (.B (Fin.mk k hk)) || bagHas bR (.B (Fin.mk k hk))) := by
        cases bagHas bL (.F (Fin.mk k hk)) <;> cases bagHas b0 (.F (Fin.mk k hk)) <;>
        cases bagHas bR (.F (Fin.mk k hk)) <;> cases bagHas bL (.B (Fin.mk k hk)) <;>
        cases bagHas b0 (.B (Fin.mk k hk)) <;> cases bagHas bR (.B (Fin.mk k hk)) <;> rfl
      rw [hs, ih (Nat.le_of_succ_le hk)]
  exact aux (f + 1) (Nat.le_refl (f + 1))

/-- Characterization of `maxIndexIn`: `maxIndexIn = some m` iff `m` appears and no larger
index appears in `{bL, b0, bR}`. -/
theorem maxIndexIn_eq_some_iff (f : Nat) (bL b0 bR : ColorBag (Alg1Col f)) (m : Fin (f + 1)) :
    maxIndexIn f bL b0 bR = some m <->
      (bagHas bL (.F m) = true \/ bagHas b0 (.F m) = true \/ bagHas bR (.F m) = true \/
       bagHas bL (.B m) = true \/ bagHas b0 (.B m) = true \/ bagHas bR (.B m) = true) /\
      (forall j : Fin (f + 1), m.val < j.val ->
        bagHas bL (.F j) = false /\ bagHas b0 (.F j) = false /\ bagHas bR (.F j) = false /\
        bagHas bL (.B j) = false /\ bagHas b0 (.B j) = false /\ bagHas bR (.B j) = false) := by
  let hit (i : Fin (f + 1)) : Bool :=
    bagHas bL (.F i) || bagHas b0 (.F i) || bagHas bR (.F i) ||
    bagHas bL (.B i) || bagHas b0 (.B i) || bagHas bR (.B i)
  have hit_iff : forall i, hit i = true <->
      (bagHas bL (.F i) = true \/ bagHas b0 (.F i) = true \/ bagHas bR (.F i) = true \/
       bagHas bL (.B i) = true \/ bagHas b0 (.B i) = true \/ bagHas bR (.B i) = true) := by
    intro i; dsimp only [hit]
    cases bagHas bL (.F i) <;> cases bagHas b0 (.F i) <;> cases bagHas bR (.F i) <;>
    cases bagHas bL (.B i) <;> cases bagHas b0 (.B i) <;> cases bagHas bR (.B i) <;> decide
  have hit_false_iff : forall i, hit i = false <->
      (bagHas bL (.F i) = false /\ bagHas b0 (.F i) = false /\ bagHas bR (.F i) = false /\
       bagHas bL (.B i) = false /\ bagHas b0 (.B i) = false /\ bagHas bR (.B i) = false) := by
    intro i; dsimp only [hit]
    cases bagHas bL (.F i) <;> cases bagHas b0 (.F i) <;> cases bagHas bR (.F i) <;>
    cases bagHas bL (.B i) <;> cases bagHas b0 (.B i) <;> cases bagHas bR (.B i) <;> decide
  have aux : forall (k : Nat) (hk : k <= f + 1),
      maxIndexInAux f bL b0 bR k hk = some m <->
        m.val < k /\ hit m = true /\ forall j : Fin (f + 1), m.val < j.val -> j.val < k ->
          hit j = false := by
    intro k; induction k with
    | zero => intro _; simp [maxIndexInAux]
    | succ k ih =>
      intro hk; simp only [maxIndexInAux]
      change (if hit (Fin.mk k hk) = true then some (Fin.mk k hk)
        else maxIndexInAux f bL b0 bR k (Nat.le_of_succ_le hk)) = some m <-> _
      by_cases hhit : hit (Fin.mk k hk) = true
      . rw [ite_eq_left hhit]; constructor
        . intro hs
          have hmeq : Fin.mk k hk = m := Option.some.inj hs
          rw [<- hmeq]
          refine And.intro (Nat.lt_succ_self k) (And.intro hhit (fun j h1 h2 => ?_))
          dsimp only at h1 h2; omega
        . intro h; by_cases hmk : m.val = k
          . congr 1; exact Fin.ext hmk.symm
          . have hf := h.2.2 (Fin.mk k hk) (by dsimp only; omega) (Nat.lt_succ_self k)
            rw [hhit] at hf; cases hf
      . rw [ite_eq_right hhit, ih (Nat.le_of_succ_le hk)]; constructor
        . intro h
          refine And.intro (Nat.lt_trans h.1 (Nat.lt_succ_self k)) (And.intro h.2.1 ?_)
          intro j hm hj; by_cases hjk : j.val = k
          . have hjf : j = Fin.mk k hk := Fin.ext hjk
            rw [hjf]
            cases hb : hit (Fin.mk k hk)
            . rfl
            . exact absurd hb hhit
          . exact h.2.2 j hm (by omega)
        . intro h
          have hne : Not (m.val = k) := fun heq => hhit (by
            have hmf : m = Fin.mk k hk := Fin.ext heq; rw [<- hmf]; exact h.2.1)
          exact And.intro (by omega) (And.intro h.2.1
            (fun j hm hj => h.2.2 j hm (Nat.lt_trans hj (Nat.lt_succ_self k))))
  dsimp only [maxIndexIn]; rw [aux (f + 1) (Nat.le_refl (f + 1))]; constructor
  . intro h; exact And.intro ((hit_iff m).mp h.2.1) (fun j hj => (hit_false_iff j).mp (h.2.2 j hj j.isLt))
  . intro h; exact And.intro m.isLt (And.intro ((hit_iff m).mpr h.1) (fun j hj _ => (hit_false_iff j).mpr (h.2 j hj)))

/-- Lexicographic list comparison of two color bags over a list of colors. -/
def bagCmpAux {f : Nat} (b1 b2 : ColorBag (Alg1Col f)) : List (Alg1Col f) -> Ordering
  | [] => .eq
  | c :: cs =>
    match compare (b1 c) (b2 c) with
    | .lt => .lt
    | .gt => .gt
    | .eq => bagCmpAux b1 b2 cs

/-- Computable total comparison of two `ColorBag (Alg1Col f)` multisets. -/
def bagCmp (f : Nat) (b1 b2 : ColorBag (Alg1Col f)) : Ordering :=
  bagCmpAux b1 b2 (allAlg1Cols f)

/-- `bagCmpAux b1 b2 cs = .eq` iff `b1` and `b2` agree on all colors in `cs`. -/
theorem bagCmpAux_eq_iff {f : Nat} (b1 b2 : ColorBag (Alg1Col f)) (cs : List (Alg1Col f)) :
    bagCmpAux b1 b2 cs = .eq <-> forall c, MemL c cs -> b1 c = b2 c := by
  induction cs with
  | nil => simp [bagCmpAux]
  | cons c cs ih =>
    simp only [bagCmpAux]
    cases hcmp : compare (b1 c) (b2 c) with
    | lt =>
      simp only [reduceCtorEq, false_iff]; intro hall
      rw [hall c List.mem_cons_self, Nat.compare_eq_eq.mpr rfl] at hcmp; cases hcmp
    | gt =>
      simp only [reduceCtorEq, false_iff]; intro hall
      rw [hall c List.mem_cons_self, Nat.compare_eq_eq.mpr rfl] at hcmp; cases hcmp
    | eq =>
      rw [ih]; have hce : b1 c = b2 c := Nat.compare_eq_eq.mp hcmp
      constructor
      . intro hrest x hx; cases List.mem_cons.mp hx with
        | inl hxc => rw [hxc]; exact hce
        | inr hxs => exact hrest x hxs
      . intro hall x hx; exact hall x (List.mem_cons_of_mem c hx)

/-- `bagCmp f b1 b2 = .eq` iff `b1 = b2`. -/
theorem bagCmp_eq_iff (f : Nat) (b1 b2 : ColorBag (Alg1Col f)) :
    bagCmp f b1 b2 = .eq <-> b1 = b2 := by
  dsimp only [bagCmp]; rw [bagCmpAux_eq_iff]
  exact Iff.intro (fun h => funext fun c => h c (mem_allAlg1Cols f c)) (fun h c _ => by rw [h])

/-- Swapping arguments reverses `bagCmp`. -/
theorem bagCmp_swap (f : Nat) (b1 b2 : ColorBag (Alg1Col f)) :
    bagCmp f b2 b1 = (bagCmp f b1 b2).swap := by
  dsimp only [bagCmp]
  induction (allAlg1Cols f) with
  | nil => rfl
  | cons c cs ih =>
    simp only [bagCmpAux]
    cases h1 : compare (b1 c) (b2 c) with
    | lt => rw [Nat.compare_eq_gt.mpr (Nat.compare_eq_lt.mp h1)]; rfl
    | gt => rw [Nat.compare_eq_lt.mpr (Nat.compare_eq_gt.mp h1)]; rfl
    | eq => rw [Nat.compare_eq_eq.mpr (Nat.compare_eq_eq.mp h1).symm]; exact ih

/-- Deterministic Compute rule for Algorithm 1 on view `v : View (Alg1Col f) 1`. -/
def alg1Decide (f : Nat) (v : View (Alg1Col f) 1) : Prod (Alg1Col f) MoveDir :=
  let bL := v.left 0; let b0 := v.here; let bR := v.right 0
  match maxIndexIn f bL b0 bR with
  | none => (v.selfCol, .stay)
  | some m =>
    let fm : Alg1Col f := .F m; let bm : Alg1Col f := .B m
    let hasF0 := bagHas b0 fm; let hasFL := bagHas bL fm; let hasFR := bagHas bR fm
    let hasBL := bagHas bL bm; let hasBR := bagHas bR bm
    match v.selfCol with
    | .S i =>
      if hasF0 && (hasBL || hasBR) then
        (.S i, if hasBL && !hasBR then .fwd else if hasBR && !hasBL then .bwd else .stay)
      else if (hasBL && !hasFL) || (hasBR && !hasFR) then
        (if h : i.val = 0 then fm else .S (Fin.mk (i.val - 1) (by omega)), .stay)
      else
        (if h : i.val = 0 then
          (if hm : m.val < f then .F (Fin.mk (m.val + 1) (by omega)) else v.selfCol)
        else .S (Fin.mk (i.val - 1) (by omega)), .stay)
    | .F k =>
      if k = m then
        if hasBL || hasBR then
          (fm, if hasBL && !hasBR then .fwd else if hasBR && !hasBL then .bwd else .stay)
        else
          (if hm : m.val < f then .B (Fin.mk (m.val + 1) (by omega)) else v.selfCol,
           match bagCmp f bL bR with | .gt => .bwd | _ => .fwd)
      else (v.selfCol, .stay)
    | .B k =>
      if k = m then
        if hasFL || hasFR then
          (bm, if hasFL && !hasFR then .bwd else if hasFR && !hasFL then .fwd else .stay)
        else if hasF0 then
          (if hm : m.val < f then .B (Fin.mk (m.val + 1) (by omega)) else v.selfCol, .stay)
        else (v.selfCol, .stay)
      else (v.selfCol, .stay)

/-- Proof that `alg1Decide` is equivariant on all unoriented views. -/
theorem alg1_equivariant (f : Nat) (v : View (Alg1Col f) 1) :
    (alg1Decide f v).1 = (alg1Decide f v.rev).1 /\
    (Not (v.left = v.right) -> (alg1Decide f v.rev).2 = (alg1Decide f v).2.flip) := by
  have dir_flip : forall a b : Bool,
      (if b && !a then MoveDir.fwd else if a && !b then MoveDir.bwd else MoveDir.stay) =
      (if a && !b then MoveDir.fwd else if b && !a then MoveDir.bwd else MoveDir.stay).flip := by
    intro a b; cases a <;> cases b <;> rfl
  have bdir_flip : forall a b : Bool,
      (if b && !a then MoveDir.bwd else if a && !b then MoveDir.fwd else MoveDir.stay) =
      (if a && !b then MoveDir.bwd else if b && !a then MoveDir.fwd else MoveDir.stay).flip := by
    intro a b; cases a <;> cases b <;> rfl
  unfold alg1Decide View.rev; dsimp only
  rw [maxIndexIn_swap f (v.left 0) v.here (v.right 0)]
  cases hm : maxIndexIn f (v.left 0) v.here (v.right 0) with
  | none => exact And.intro rfl (fun _ => rfl)
  | some m =>
    dsimp only
    cases v.selfCol with
    | S i =>
      dsimp only
      have hor1 : (bagHas (v.left 0) (.B m) || bagHas (v.right 0) (.B m)) =
          (bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m)) := Bool.or_comm _ _
      have hor2 : (bagHas (v.left 0) (.B m) && !bagHas (v.left 0) (.F m) ||
            bagHas (v.right 0) (.B m) && !bagHas (v.right 0) (.F m)) =
          (bagHas (v.right 0) (.B m) && !bagHas (v.right 0) (.F m) ||
            bagHas (v.left 0) (.B m) && !bagHas (v.left 0) (.F m)) := Bool.or_comm _ _
      constructor
      . rw [hor1, hor2]
        cases bagHas v.here (.F m) && (bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m)) <;>
        cases bagHas (v.right 0) (.B m) && !bagHas (v.right 0) (.F m) ||
            bagHas (v.left 0) (.B m) && !bagHas (v.left 0) (.F m) <;> rfl
      . intro _; rw [hor1, hor2]
        by_cases h1 : (bagHas v.here (.F m) &&
            (bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m))) = true
        . simp only [h1]
          exact dir_flip (bagHas (v.left 0) (.B m)) (bagHas (v.right 0) (.B m))
        . simp only [h1]
          by_cases h2 : (bagHas (v.right 0) (.B m) && !bagHas (v.right 0) (.F m) ||
              bagHas (v.left 0) (.B m) && !bagHas (v.left 0) (.F m)) = true <;>
            simp [h2, MoveDir.flip]
    | F k =>
      dsimp only
      by_cases hkm : k = m
      . rw [hkm, ite_eq_left (rfl : m = m), ite_eq_left (rfl : m = m)]
        have hor1 : (bagHas (v.left 0) (.B m) || bagHas (v.right 0) (.B m)) =
            (bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m)) := Bool.or_comm _ _
        constructor
        . rw [hor1]; cases bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m) <;> rfl
        . intro hnsym; rw [hor1]
          by_cases hb : (bagHas (v.right 0) (.B m) || bagHas (v.left 0) (.B m)) = true
          . rw [ite_eq_left hb, ite_eq_left hb]
            exact dir_flip (bagHas (v.left 0) (.B m)) (bagHas (v.right 0) (.B m))
          . rw [ite_eq_right hb, ite_eq_right hb]
            have hne0 : Not (v.left 0 = v.right 0) := fun h0 =>
              hnsym (funext fun j => by
                have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); rw [hj]; exact h0)
            have hneq : Not (bagCmp f (v.left 0) (v.right 0) = .eq) := fun heq =>
              hne0 ((bagCmp_eq_iff f (v.left 0) (v.right 0)).mp heq)
            rw [bagCmp_swap f (v.left 0) (v.right 0)]
            cases hbc : bagCmp f (v.left 0) (v.right 0) with
            | eq => exact absurd hbc hneq
            | lt => rfl
            | gt => rfl
      . rw [ite_eq_right hkm, ite_eq_right hkm]; exact And.intro rfl (fun _ => rfl)
    | B k =>
      dsimp only
      by_cases hkm : k = m
      . rw [hkm, ite_eq_left (rfl : m = m), ite_eq_left (rfl : m = m)]
        have hor1 : (bagHas (v.left 0) (.F m) || bagHas (v.right 0) (.F m)) =
            (bagHas (v.right 0) (.F m) || bagHas (v.left 0) (.F m)) := Bool.or_comm _ _
        constructor
        . rw [hor1]
          cases bagHas (v.right 0) (.F m) || bagHas (v.left 0) (.F m) <;>
          cases bagHas v.here (.F m) <;> rfl
        . intro _; rw [hor1]
          by_cases hf : (bagHas (v.right 0) (.F m) || bagHas (v.left 0) (.F m)) = true
          . rw [ite_eq_left hf, ite_eq_left hf]
            exact bdir_flip (bagHas (v.left 0) (.F m)) (bagHas (v.right 0) (.F m))
          . rw [ite_eq_right hf, ite_eq_right hf]
            cases bagHas v.here (.F m) <;> rfl
      . rw [ite_eq_right hkm, ite_eq_right hkm]; exact And.intro rfl (fun _ => rfl)

/-- Algorithm 1 packaged as an unoriented deterministic algorithm (`Algo (Alg1Col f) 1`). -/
def alg1 (f : Nat) : Algo (Alg1Col f) 1 where
  decide := alg1Decide f
  equivariant := alg1_equivariant f

/-- Full-cycle `FSYNC` transition allowing crashes either before `Compute` (preserving color
and position) or after `Compute` before `Move` (updating color to `res.1` and preserving
position), matching Section 2.1 and Lemma 7 Case 3. -/
structure FsyncCycleStep (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg cfg' : Config T Col phi R) : Prop where
  -- Both endpoints sit at `look` boundaries.
  all_look : forall r, cfg.phase r = .look /\ cfg'.phase r = .look
  -- Crashed robots remain crashed forever.
  crashed_mono : forall r, cfg.crashed r = true -> cfg'.crashed r = true
  -- Total crashed robots never exceed `f`.
  crashed_bound : numCrashed cfg' <= f
  -- Per-robot cycle transition.
  step_rule : forall r,
    if cfg.crashed r = true then cfg'.pos r = cfg.pos r /\ cfg'.col r = cfg.col r
    else exists d : Bool,
      let v := viewAt T phi R cfg.pos cfg.col r d
      let res := alg.decide v
      if cfg'.crashed r = true then cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = res.1)
      else cfg'.col r = res.1 /\ MoveOutcome T (cfg.pos r) d v res.2 (cfg'.pos r)

/-- Every `FsyncStep` (crashing only before `Compute`) is a `FsyncCycleStep`. -/
theorem fsyncStep_to_cycleStep {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg cfg' : Config T Col phi R}
    (h : FsyncStep T alg f cfg cfg') : FsyncCycleStep T alg f cfg cfg' := by
  refine FsyncCycleStep.mk h.all_look h.crashed_mono h.crashed_bound ?_
  intro r
  by_cases hwas : cfg.crashed r = true
  . rw [ite_eq_left hwas]
    have hrule := h.step_rule r
    rw [ite_eq_left (Or.inl (h.crashed_mono r hwas))] at hrule
    exact hrule
  . rw [ite_eq_right hwas]; have hrule := h.step_rule r
    by_cases hcr' : cfg'.crashed r = true
    . rw [ite_eq_left (Or.inl hcr')] at hrule
      exact Exists.intro true (by rw [ite_eq_left hcr']; exact And.intro hrule.1 (Or.inl hrule.2))
    . have hnot : Not (cfg'.crashed r = true \/ true = false) := fun hor =>
        Or.elim hor hcr' (fun hf => by cases hf)
      rw [ite_eq_right hnot] at hrule
      cases hrule with | intro d hd => exact Exists.intro d (by rw [ite_eq_right hcr']; exact hd)

/-- Fair full-cycle `FSYNC` execution starting from `cfg0`. -/
structure FairFsyncCycleExec (T : Track) {Col : Type} [DecidableEq Col] {phi R : Nat}
    (alg : Algo Col phi) (f : Nat) (cfg0 : Config T Col phi R) where
  -- Sequence of system configurations.
  cfg : Nat -> Config T Col phi R
  -- Initial configuration equality.
  init : cfg 0 = cfg0
  -- Every step satisfies `FsyncCycleStep`.
  steps : forall t, FsyncCycleStep T alg f (cfg t) (cfg (t + 1))

/-- Every `FairFsyncExec` embeds directly into `FairFsyncCycleExec`. -/
def fairFsyncExec_to_cycle {T : Track} {Col : Type} [DecidableEq Col] {phi R : Nat}
    {alg : Algo Col phi} {f : Nat} {cfg0 : Config T Col phi R}
    (e : FairFsyncExec T alg f cfg0) : FairFsyncCycleExec T alg f cfg0 where
  cfg := e.cfg
  init := e.init
  steps := fun t => fsyncStep_to_cycleStep (e.steps t)

/-- Initial configuration for Algorithm 1 on `n >= 4` nodes with `f + 2` robots. -/
def alg1InitCfg (n f : Nat) (hn : 4 <= n) (w : Fin n) (d0 : Bool) :
    Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2) :=
  let T := ringTrack n (by omega)
  let pos : Fin (f + 2) -> Fin n := fun r => if r.val = 1 then walk T w d0 1 else w
  let col : Fin (f + 2) -> Alg1Col f := fun r =>
    if h0 : r.val = 0 then .F (Fin.mk 0 (Nat.zero_lt_succ f))
    else if h1 : r.val = 1 then .B (Fin.mk 0 (Nat.zero_lt_succ f))
    else .S (Fin.mk (r.val - 2) (by have hr := r.isLt; omega))
  { pos := pos, col := col, crashed := fun _ => false, phase := fun _ => .look,
    snapDir := fun _ => true, snapView := fun r => viewAt T 1 (f + 2) pos col r true,
    nextCol := col, nextMove := fun _ => .stay }

/-! ## Section 3: Strengthened Definition 3, Definition 4, and Reachable Invariants -/

/-- Auxiliary global maximum `F_i`/`B_i` color index across robots `< k`. -/
def globalMAux (f R : Nat) (col : Fin R -> Alg1Col f) : (k : Nat) -> k <= R -> Nat
  | 0, _ => 0
  | k + 1, hk =>
    let rest := globalMAux f R col k (Nat.le_of_succ_le hk)
    match col (Fin.mk k hk) with
    | .F i => Nat.max i.val rest
    | .B i => Nat.max i.val rest
    | .S _ => rest

/-- Global `m(gamma)`: maximum index `i` of `F_i` or `B_i` occurring in `cfg`. -/
def globalM (f R : Nat) (col : Fin R -> Alg1Col f) : Nat :=
  globalMAux f R col R (Nat.le_refl R)

/-- `globalMAux` is bounded above by `f`. -/
theorem globalMAux_le (f R : Nat) (col : Fin R -> Alg1Col f) :
    forall (k : Nat) (hk : k <= R), globalMAux f R col k hk <= f := by
  intro k; induction k with
  | zero => intro _; exact Nat.zero_le f
  | succ k ih =>
    intro hk; simp only [globalMAux]; have ihr := ih (Nat.le_of_succ_le hk)
    cases hcol : col (Fin.mk k hk) with
    | F i => exact Nat.max_le.mpr (And.intro (Nat.le_of_lt_succ i.isLt) ihr)
    | B i => exact Nat.max_le.mpr (And.intro (Nat.le_of_lt_succ i.isLt) ihr)
    | S _ => exact ihr

/-- `globalM f R col <= f`. -/
theorem globalM_le (f R : Nat) (col : Fin R -> Alg1Col f) : globalM f R col <= f :=
  globalMAux_le f R col R (Nat.le_refl R)

/-- Any robot with color `F i` or `B i` has `i.val <= globalM f R col`. -/
theorem le_globalM_of_FB {f R : Nat} (col : Fin R -> Alg1Col f) (r : Fin R) (i : Fin (f + 1))
    (h : col r = .F i \/ col r = .B i) : i.val <= globalM f R col := by
  have aux : forall (k : Nat) (hk : k <= R), r.val < k -> i.val <= globalMAux f R col k hk := by
    intro k; induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro hk hlt; simp only [globalMAux]
      by_cases heq : r.val = k
      . have hr : Fin.mk k hk = r := Fin.ext heq.symm; rw [hr]
        rcases h with hF | hB
        . rw [hF]; exact Nat.le_max_left _ _
        . rw [hB]; exact Nat.le_max_left _ _
      . have ihr := ih (Nat.le_of_succ_le hk) (by omega)
        cases col (Fin.mk k hk)
        . exact Nat.le_trans ihr (Nat.le_max_right _ _)
        . exact Nat.le_trans ihr (Nat.le_max_right _ _)
        . exact ihr
  exact aux R (Nat.le_refl R) r.isLt

/-- Exact characterization `globalM = m.val` when `m` bounds all `F`/`B` indices and is realized. -/
theorem globalM_eq_of_witness {f R : Nat} (col : Fin R -> Alg1Col f) (m : Fin (f + 1))
    (hb : forall r (k : Fin (f + 1)), (col r = .F k \/ col r = .B k) -> k.val <= m.val)
    (hw : (exists r, col r = .F m) \/ (exists r, col r = .B m)) :
    globalM f R col = m.val := by
  have aux : forall (k : Nat) (hk : k <= R), globalMAux f R col k hk <= m.val := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le m.val
    | succ k ih =>
      intro hk; simp only [globalMAux]; have ihr := ih (Nat.le_of_succ_le hk)
      cases hcol : col (Fin.mk k hk) with
      | F i => exact Nat.max_le.mpr (And.intro (hb _ i (Or.inl hcol)) ihr)
      | B i => exact Nat.max_le.mpr (And.intro (hb _ i (Or.inr hcol)) ihr)
      | S _ => exact ihr
  have hle : globalM f R col <= m.val := aux R (Nat.le_refl R)
  have hge : m.val <= globalM f R col := by
    cases hw with
    | inl h => exact le_globalM_of_FB col h.choose m (Or.inl h.choose_spec)
    | inr h => exact le_globalM_of_FB col h.choose m (Or.inr h.choose_spec)
  omega

/-- Number of crashed robots in `cfg` whose color is neither `F_m` nor `B_m` (`f'(gamma)`). -/
def fPrime {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (m : Fin (f + 1)) : Nat :=
  countFin R (fun r => cfg.crashed r && decide (Not (cfg.col r = .F m) /\ Not (cfg.col r = .B m)))

/-- `countFin R cr` equals `numCrashedAux cr R (Nat.le_refl R)`. -/
theorem countFin_eq_numCrashedAux {R : Nat} (cr : Fin R -> Bool) :
    forall (k : Nat) (hk : k <= R), countFinAux cr k hk = numCrashedAux cr k hk := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk; simp only [countFinAux, numCrashedAux]; rw [ih (Nat.le_of_succ_le hk)]

/-- `fPrime cfg m <= numCrashed cfg`. -/
theorem fPrime_le_numCrashed {T : Track} {f R : Nat}
    (cfg : Config T (Alg1Col f) 1 R) (m : Fin (f + 1)) : fPrime cfg m <= numCrashed cfg := by
  dsimp only [fPrime, numCrashed]
  rw [<- countFin_eq_numCrashedAux cfg.crashed R (Nat.le_refl R)]
  exact countFin_mono _ cfg.crashed (fun _ h => (Bool.and_eq_true_iff.mp h).1)

/-- Whether some robot in `cfg` carries color `c`. -/
def hasColor {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (c : Alg1Col f) : Bool :=
  (allFin R).any fun r => decide (cfg.col r = c)

/-- `hasColor cfg c = true` iff some robot has color `c`. -/
theorem hasColor_iff {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (c : Alg1Col f) :
    hasColor cfg c = true <-> exists r, cfg.col r = c := by
  simp only [hasColor, List.any_eq_true, decide_eq_true_eq]
  exact Iff.intro (fun h => Exists.intro h.choose h.choose_spec.2)
    (fun h => Exists.intro h.choose (And.intro (mem_allFin h.choose) h.choose_spec))

/-- Whether some live robot in `cfg` carries spare index `j` (`S_{j+1}`). -/
def hasLiveSpare {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (j : Nat) : Bool :=
  (allFin R).any fun r => decide (cfg.crashed r = false /\ spareIdx? (cfg.col r) = some j)

/-- `hasLiveSpare cfg j = true` iff some live robot carries spare index `j`. -/
theorem hasLiveSpare_iff {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (j : Nat) :
    hasLiveSpare cfg j = true <->
      exists r, cfg.crashed r = false /\ spareIdx? (cfg.col r) = some j := by
  simp only [hasLiveSpare, List.any_eq_true, decide_eq_true_eq]
  exact Iff.intro (fun h => Exists.intro h.choose h.choose_spec.2)
    (fun h => Exists.intro h.choose (And.intro (mem_allFin h.choose) h.choose_spec))

/-- Number of spare slots `< j` (`S_1 .. S_j`) without a live spare robot in `cfg`. -/
def missingBelow {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (j : Nat) : Nat :=
  countNat (fun k => !hasLiveSpare cfg k) j

/-- Smallest `0`-based spare index `j < f` of a live spare in `cfg`, or `f` if none exists. -/
def minLiveSpareAux {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) : Nat -> Nat
  | 0 => f
  | k + 1 => if hasLiveSpare cfg (f - (k + 1)) = true then f - (k + 1) else minLiveSpareAux cfg k

/-- Smallest `0`-based live spare index in `cfg` (`f` if no live spare exists). -/
def minLiveSpare {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) : Nat :=
  minLiveSpareAux cfg f

/-- Characterization of `minLiveSpare`: returns the smallest live spare index `< f` if any. -/
theorem minLiveSpare_spec {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) :
    minLiveSpare cfg <= f /\
    (forall j, j < minLiveSpare cfg -> hasLiveSpare cfg j = false) /\
    (minLiveSpare cfg < f -> hasLiveSpare cfg (minLiveSpare cfg) = true) /\
    (forall j, hasLiveSpare cfg j = true -> minLiveSpare cfg <= j) := by
  have aux : forall k, k <= f ->
      let res := minLiveSpareAux cfg k
      res <= f /\ (forall j, f - k <= j -> j < res -> hasLiveSpare cfg j = false) /\
      (res < f -> hasLiveSpare cfg res = true) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [minLiveSpareAux]
      exact And.intro (Nat.le_refl f) (And.intro (fun j h1 h2 => by omega) (fun h => absurd h (Nat.lt_irrefl f)))
    | succ k ih =>
      intro hk; simp only [minLiveSpareAux]; have ihr := ih (Nat.le_of_succ_le hk)
      by_cases hhit : hasLiveSpare cfg (f - (k + 1)) = true
      . rw [ite_eq_left hhit]; exact And.intro (by omega) (And.intro (fun j h1 h2 => by omega) (fun _ => hhit))
      . rw [ite_eq_right hhit]; refine And.intro ihr.1 (And.intro ?_ ihr.2.2)
        intro j h1 h2; by_cases heq : j = f - (k + 1)
        . rw [heq]; exact Bool.eq_false_iff.mpr hhit
        . exact ihr.2.1 j (by omega) h2
  have h := aux f (Nat.le_refl f); dsimp only at h; rw [Nat.sub_self] at h
  refine And.intro h.1 (And.intro (fun j hj => h.2.1 j (Nat.zero_le j) hj) (And.intro h.2.2 ?_))
  intro j hj; by_cases hlt : j < minLiveSpare cfg
  . have hf := h.2.1 j (Nat.zero_le j) hlt; rw [hj] at hf; cases hf
  . omega

/-- Extra budget offset `1` whenever either `F_m` or `B_m` is absent from `cfg`. -/
def needsPlusOne {T : Track} {f R : Nat} (cfg : Config T (Alg1Col f) 1 R) (m : Fin (f + 1)) : Nat :=
  if hasColor cfg (.F m) && hasColor cfg (.B m) then 0 else 1

/-- Strengthened **Definition 3** (legitimate configuration) incorporating the spare-slot
crash-budget invariant `slotInv` (`m + needsPlusOne + missingBelow <= f'`). -/
def Legitimate (n f : Nat) (hn : 4 <= n)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  let mVal := globalM f (f + 2) cfg.col
  exists (hm : mVal <= f),
    let m : Fin (f + 1) := Fin.mk mVal (Nat.lt_succ_of_le hm)
    let T := ringTrack n (by omega)
    mVal + needsPlusOne cfg m <= fPrime cfg m /\
    (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
      mVal + needsPlusOne cfg m + missingBelow cfg i.val <= fPrime cfg m) /\
    (exists u d, forall r, cfg.crashed r = false -> cfg.pos r = u \/ cfg.pos r = walk T u d 1) /\
    (forall r, cfg.crashed r = false ->
      (exists i : Fin f, cfg.col r = .S i) \/ cfg.col r = .F m \/ cfg.col r = .B m) /\
    (exists us,
      (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = us) /\
      (forall r1 r2 (i : Fin f), cfg.crashed r1 = false -> cfg.crashed r2 = false ->
        cfg.col r1 = .S i -> cfg.col r2 = .S i -> r1 = r2)) /\
    (forall r1 r2, cfg.col r1 = .F m -> cfg.col r2 = .F m -> r1 = r2) /\
    (forall r1 r2, cfg.col r1 = .B m -> cfg.col r2 = .B m -> r1 = r2) /\
    (forall rF rS (i : Fin f), cfg.crashed rF = false -> cfg.col rF = .F m ->
      cfg.crashed rS = false -> cfg.col rS = .S i -> cfg.pos rF = cfg.pos rS) /\
    (forall rB rS (i : Fin f), cfg.crashed rB = false -> cfg.col rB = .B m ->
      cfg.crashed rS = false -> cfg.col rS = .S i ->
      exists d : Bool, cfg.pos rB = walk T (cfg.pos rS) d 1) /\
    numCrashed cfg <= f

/-- **Definition 4 (`Gamma_m^{safe}`):** legitimate config with `m = m(gamma)`, `F_m` and live
spares on `u`, and `B_m` on a neighboring node of `F_m`. -/
def GammaSafe (n f : Nat) (hn : 4 <= n) (m : Nat)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  let T := ringTrack n (by omega)
  Legitimate n f hn cfg /\ globalM f (f + 2) cfg.col = m /\
  exists (hm : m <= f) (rF rB : Fin (f + 2)) (d : Bool),
    let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
    cfg.col rF = .F mf /\ cfg.crashed rF = false /\
    cfg.col rB = .B mf /\ cfg.pos rB = walk T (cfg.pos rF) d 1 /\
    forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = cfg.pos rF

/-- Strict live `Gamma_m^{safe}` where both `F_m` and `B_m` are non-crashed. -/
def GammaSafeLive (n f : Nat) (hn : 4 <= n) (m : Nat)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  GammaSafe n f hn m cfg /\
  exists (hm : m <= f) (rB : Fin (f + 2)),
    cfg.col rB = .B (Fin.mk m (Nat.lt_succ_of_le hm)) /\ cfg.crashed rB = false

/-- **Definition 4 (`Gamma_m^f`):** `F_m` has crashed on the same node as live `B_m`, while all
live spares stay on a neighboring node. -/
def GammaF (n f : Nat) (hn : 4 <= n) (m : Nat)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  let T := ringTrack n (by omega)
  Legitimate n f hn cfg /\ globalM f (f + 2) cfg.col = m /\
  exists (hm : m <= f) (rF rB : Fin (f + 2)) (u : Fin n) (d : Bool),
    let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
    cfg.col rF = .F mf /\ cfg.crashed rF = true /\ cfg.pos rF = walk T u d 1 /\
    cfg.col rB = .B mf /\ cfg.crashed rB = false /\ cfg.pos rB = walk T u d 1 /\
    forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = u

/-- **Definition 4 (`Gamma_m^b`):** live `F_m` and live spares stay on `u`; if `B_m` exists, it
has crashed and does not stay on any neighbor of `F_m`; if `B_m` is absent, `m + 1 <= f'(gamma)`. -/
def GammaB (n f : Nat) (hn : 4 <= n) (m : Nat)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  let T := ringTrack n (by omega)
  Legitimate n f hn cfg /\ globalM f (f + 2) cfg.col = m /\
  exists (hm : m <= f) (rF : Fin (f + 2)),
    let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
    cfg.col rF = .F mf /\ cfg.crashed rF = false /\
    (forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = cfg.pos rF) /\
    (forall rB, cfg.col rB = .B mf ->
      cfg.crashed rB = true /\ forall d : Bool, Not (cfg.pos rB = walk T (cfg.pos rF) d 1)) /\
    ((forall rB, Not (cfg.col rB = .B mf)) -> m + 1 <= fPrime cfg mf)

/-- **Definition 4 (`Gamma_m^{fb}`):** `F_m` has crashed on a neighbor of live spares at `u`, and
`B_m` has crashed and does not stay on any neighbor of `u`. -/
def GammaFB (n f : Nat) (hn : 4 <= n) (m : Nat)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop :=
  let T := ringTrack n (by omega)
  Legitimate n f hn cfg /\ globalM f (f + 2) cfg.col = m /\
  exists (hm : m <= f) (rF rB : Fin (f + 2)) (u : Fin n) (d : Bool),
    let mf : Fin (f + 1) := Fin.mk m (Nat.lt_succ_of_le hm)
    cfg.col rF = .F mf /\ cfg.crashed rF = true /\ cfg.pos rF = walk T u d 1 /\
    cfg.col rB = .B mf /\ cfg.crashed rB = true /\
    (forall b : Bool, Not (cfg.pos rB = walk T u b 1)) /\
    forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = u

/-- Fine-grained 10-mode phase classification closed under arbitrary `FsyncCycleStep` crashes. -/
inductive Alg1Mode where
  | safeLive | safeBDead | gammaF | gammaFDeadB | gammaB
  | gammaFB | gammaWaitB | gammaCrashF | gammaCrashB | gammaFCrashedSame
  deriving DecidableEq, Repr

/-- Lexicographic recovery sub-rank ensuring every 0-crash non-`safeLive` step reduces measure. -/
def phaseRank : Alg1Mode -> Nat
  | .safeLive => 0
  | .gammaB => 0
  | .safeBDead => 1
  | .gammaF | .gammaFDeadB | .gammaFB | .gammaCrashF | .gammaCrashB | .gammaWaitB => 2
  | .gammaFCrashedSame => 3

/-- Complete closed invariant for reachable configurations of Algorithm 1 on `n >= 4` nodes. -/
structure Alg1Inv (n f : Nat) (hn : 4 <= n) (mode : Alg1Mode)
    (m : Fin (f + 1)) (u : Fin n) (d : Bool)
    (cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)) : Prop where
  -- All robots sit at `look` phase boundaries.
  all_look : forall r, cfg.phase r = .look
  -- Total crashed robots at most `f`.
  crashed_bound : numCrashed cfg <= f
  -- Every live spare sits at `u`.
  live_spares_u : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i -> cfg.pos r = u
  -- Live spares carry distinct colors.
  live_spares_uniq : forall r1 r2 (i : Fin f), cfg.crashed r1 = false -> cfg.crashed r2 = false ->
    cfg.col r1 = .S i -> cfg.col r2 = .S i -> r1 = r2
  -- Live `F`/`B` robots have index `m`.
  live_FB_eq_m : forall r (k : Fin (f + 1)),
    cfg.crashed r = false -> (cfg.col r = .F k \/ cfg.col r = .B k) -> k = m
  -- Every `F`/`B` robot (live or crashed) has index `<= m`.
  all_FB_le_m : forall r (k : Fin (f + 1)), (cfg.col r = .F k \/ cfg.col r = .B k) -> k.val <= m.val
  -- At most one robot carries `F_m`.
  uniq_Fm : forall r1 r2, cfg.col r1 = .F m -> cfg.col r2 = .F m -> r1 = r2
  -- At most one robot carries `B_m`.
  uniq_Bm : forall r1 r2, cfg.col r1 = .B m -> cfg.col r2 = .B m -> r1 = r2
  -- Strengthened spare-slot crash-budget invariant (`slotInv`).
  budget_base : m.val + needsPlusOne cfg m <= fPrime cfg m
  budget_spares : forall r (i : Fin f), cfg.crashed r = false -> cfg.col r = .S i ->
    m.val + needsPlusOne cfg m + missingBelow cfg i.val <= fPrime cfg m
  -- Mode-specific placement and liveness of `F_m` and `B_m`.
  f_spec : match mode with
    | .safeLive | .safeBDead | .gammaB =>
      exists rF, cfg.col rF = .F m /\ cfg.crashed rF = false /\ cfg.pos rF = u
    | .gammaF | .gammaFDeadB | .gammaFB =>
      exists rF, cfg.col rF = .F m /\ cfg.crashed rF = true /\
        cfg.pos rF = walk (ringTrack n (by omega)) u d 1
    | .gammaCrashF | .gammaFCrashedSame =>
      exists rF, cfg.col rF = .F m /\ cfg.crashed rF = true /\ cfg.pos rF = u
    | .gammaWaitB | .gammaCrashB => forall r, Not (cfg.col r = .F m)
  b_spec : match mode with
    | .safeLive | .gammaF =>
      exists rB, cfg.col rB = .B m /\ cfg.crashed rB = false /\
        cfg.pos rB = walk (ringTrack n (by omega)) u d 1
    | .safeBDead | .gammaFDeadB =>
      exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\
        cfg.pos rB = walk (ringTrack n (by omega)) u d 1
    | .gammaWaitB | .gammaFCrashedSame =>
      exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1
    | .gammaFB =>
      exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\
        forall b : Bool, Not (cfg.pos rB = walk (ringTrack n (by omega)) u b 1)
    | .gammaB | .gammaCrashF =>
      forall rB, cfg.col rB = .B m -> cfg.crashed rB = true /\
        forall b : Bool, Not (cfg.pos rB = walk (ringTrack n (by omega)) u b 1)
    | .gammaCrashB =>
      exists rB, cfg.col rB = .B m /\ cfg.crashed rB = true /\ cfg.pos rB = u

/-- Extracts `F_m` live placement when `mode` has live `F_m`, or proves no live `F_m` exists. -/
private theorem alg1Inv_f_summary {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) :
    (exists rF, cfg.col rF = .F m /\ cfg.pos rF = u /\
      (cfg.crashed rF = false \/ cfg.pos rF = u)) \/
    (exists rF, cfg.col rF = .F m /\ cfg.crashed rF = true /\
      cfg.pos rF = walk (ringTrack n (by omega)) u d 1) \/
    (forall r, Not (cfg.col r = .F m)) := by
  have hf := hinv.f_spec
  cases mode <;> simp only at hf
  . cases hf with | intro r h => exact Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.2 (Or.inl h.2.1))))
  . cases hf with | intro r h => exact Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.2 (Or.inl h.2.1))))
  . cases hf with | intro r h => exact Or.inr (Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.1 h.2.2))))
  . cases hf with | intro r h => exact Or.inr (Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.1 h.2.2))))
  . cases hf with | intro r h => exact Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.2 (Or.inl h.2.1))))
  . cases hf with | intro r h => exact Or.inr (Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.1 h.2.2))))
  . exact Or.inr (Or.inr hf)
  . cases hf with | intro r h => exact Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.2 (Or.inr h.2.2))))
  . exact Or.inr (Or.inr hf)
  . cases hf with | intro r h => exact Or.inl (Exists.intro r (And.intro h.1 (And.intro h.2.2 (Or.inr h.2.2))))

/-- `Alg1Inv` implies `globalM = m.val`. -/
theorem alg1Inv_globalM {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) : globalM f (f + 2) cfg.col = m.val := by
  apply globalM_eq_of_witness cfg.col m hinv.all_FB_le_m
  have hf := hinv.f_spec; have hb := hinv.b_spec
  cases mode <;> simp only at hf hb
  all_goals first
    | (cases hf with | intro r h => exact Or.inl (Exists.intro r h.1))
    | (cases hb with | intro r h => exact Or.inr (Exists.intro r h.1))

/-- Every `Alg1Inv` configuration satisfies strengthened `Definition 3` (`Legitimate`). -/
theorem alg1Inv_legitimate {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) : Legitimate n f hn cfg := by
  have hm_eq := alg1Inv_globalM hinv
  have hm_le := globalM_le f (f + 2) cfg.col
  have hmf : Fin.mk (globalM f (f + 2) cfg.col) (Nat.lt_succ_of_le hm_le) = m := Fin.ext hm_eq
  refine Exists.intro hm_le ?_; rw [hmf, hm_eq]
  have hF_u : forall rF, cfg.crashed rF = false -> cfg.col rF = .F m -> cfg.pos rF = u := by
    intro rF hcr hcol; have hf := hinv.f_spec
    cases mode <;> simp only at hf
    all_goals first
      | (cases hf with | intro rf h => rw [hinv.uniq_Fm rF rf hcol h.1]; exact h.2.2)
      | (cases hf with | intro rf h => rw [hinv.uniq_Fm rF rf hcol h.1] at hcr; rw [h.2.1] at hcr; cases hcr)
      | exact absurd hcol (hf rF)
  have hB_nbr : forall rB, cfg.crashed rB = false -> cfg.col rB = .B m ->
      cfg.pos rB = walk (ringTrack n (by omega)) u d 1 := by
    intro rB hcr hcol; have hb := hinv.b_spec
    cases mode <;> simp only at hb
    all_goals first
      | (cases hb with | intro rb h => rw [hinv.uniq_Bm rB rb hcol h.1]; exact h.2.2)
      | (cases hb with | intro rb h => rw [hinv.uniq_Bm rB rb hcol h.1]; exact h.2)
      | (cases hb with | intro rb h => rw [hinv.uniq_Bm rB rb hcol h.1] at hcr; rw [h.2.1] at hcr; cases hcr)
      | (have hc := (hb rB hcol).1; rw [hc] at hcr; cases hcr)
  refine And.intro hinv.budget_base
    (And.intro hinv.budget_spares
    (And.intro (Exists.intro u (Exists.intro d fun r hcr => ?_))
    (And.intro (fun r hcr => ?_)
    (And.intro (Exists.intro u (And.intro hinv.live_spares_u hinv.live_spares_uniq))
    (And.intro hinv.uniq_Fm (And.intro hinv.uniq_Bm (And.intro ?_ (And.intro ?_ hinv.crashed_bound))))))))
  . cases hcol : cfg.col r with
    | S i => exact Or.inl (hinv.live_spares_u r i hcr hcol)
    | F k => exact Or.inl (hF_u r hcr (by rw [hinv.live_FB_eq_m r k hcr (Or.inl hcol)] at hcol; exact hcol))
    | B k => exact Or.inr (hB_nbr r hcr (by rw [hinv.live_FB_eq_m r k hcr (Or.inr hcol)] at hcol; exact hcol))
  . cases hcol : cfg.col r with
    | S i => exact Or.inl (Exists.intro i rfl)
    | F k => right; left; rw [hinv.live_FB_eq_m r k hcr (Or.inl hcol)]
    | B k => right; right; rw [hinv.live_FB_eq_m r k hcr (Or.inr hcol)]
  . intro rF rS i hcrF hcolF hcrS hcolS; rw [hF_u rF hcrF hcolF, hinv.live_spares_u rS i hcrS hcolS]
  . intro rB rS i hcrB hcolB hcrS hcolS
    rw [hinv.live_spares_u rS i hcrS hcolS]; exact Exists.intro d (hB_nbr rB hcrB hcolB)

/-- Embeddings from `Alg1Inv` modes into `Definition 4` sets. -/
theorem alg1Inv_safeLive_to_gammaSafe {n f : Nat} {hn : 4 <= n} {m : Fin (f + 1)} {u : Fin n}
    {d : Bool} {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .safeLive m u d cfg) : GammaSafeLive n f hn m.val cfg := by
  cases hinv.f_spec with | intro rF hrF => cases hinv.b_spec with | intro rB hrB =>
  refine And.intro (And.intro (alg1Inv_legitimate hinv) (And.intro (alg1Inv_globalM hinv) ?_))
    (Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rB (And.intro hrB.1 hrB.2.1)))
  refine Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rF (Exists.intro rB (Exists.intro d
    (And.intro hrF.1 (And.intro hrF.2.1 (And.intro hrB.1 (And.intro (by rw [hrF.2.2, hrB.2.2]) ?_)))))))
  intro r i hcr hcol; rw [hrF.2.2]; exact hinv.live_spares_u r i hcr hcol

/-- Every `safeBDead` configuration is in `GammaSafe` (`Definition 4`). -/
theorem alg1Inv_safeBDead_to_gammaSafe {n f : Nat} {hn : 4 <= n} {m : Fin (f + 1)} {u : Fin n}
    {d : Bool} {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .safeBDead m u d cfg) : GammaSafe n f hn m.val cfg := by
  cases hinv.f_spec with | intro rF hrF => cases hinv.b_spec with | intro rB hrB =>
  refine And.intro (alg1Inv_legitimate hinv) (And.intro (alg1Inv_globalM hinv)
    (Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rF (Exists.intro rB (Exists.intro d
      (And.intro hrF.1 (And.intro hrF.2.1 (And.intro hrB.1 (And.intro (by rw [hrF.2.2, hrB.2.2]) ?_)))))))))
  intro r i hcr hcol; rw [hrF.2.2]; exact hinv.live_spares_u r i hcr hcol

/-- Every `gammaF` configuration satisfies `GammaF` (`Definition 4`). -/
theorem alg1Inv_gammaF_to_def4 {n f : Nat} {hn : 4 <= n} {m : Fin (f + 1)} {u : Fin n}
    {d : Bool} {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaF m u d cfg) : GammaF n f hn m.val cfg := by
  cases hinv.f_spec with | intro rF hrF => cases hinv.b_spec with | intro rB hrB =>
  exact And.intro (alg1Inv_legitimate hinv) (And.intro (alg1Inv_globalM hinv)
    (Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rF (Exists.intro rB (Exists.intro u
      (Exists.intro d (And.intro hrF.1 (And.intro hrF.2.1 (And.intro hrF.2.2
        (And.intro hrB.1 (And.intro hrB.2.1 (And.intro hrB.2.2 hinv.live_spares_u))))))))))))

/-- Every `gammaB` configuration satisfies `GammaB` (`Definition 4`). -/
theorem alg1Inv_gammaB_to_def4 {n f : Nat} {hn : 4 <= n} {m : Fin (f + 1)} {u : Fin n}
    {d : Bool} {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaB m u d cfg) : GammaB n f hn m.val cfg := by
  cases hinv.f_spec with | intro rF hrF =>
  refine And.intro (alg1Inv_legitimate hinv) (And.intro (alg1Inv_globalM hinv)
    (Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rF
      (And.intro hrF.1 (And.intro hrF.2.1 (And.intro ?_ (And.intro ?_ ?_)))))))
  . intro r i hcr hcol; rw [hrF.2.2]; exact hinv.live_spares_u r i hcr hcol
  . intro rB hrB; rw [hrF.2.2]; exact hinv.b_spec rB hrB
  . intro hnone; have h1 := hinv.budget_base
    have hbf : hasColor cfg (.B m) = false := by
      cases hb : hasColor cfg (.B m)
      . rfl
      . cases (hasColor_iff cfg (.B m)).mp hb with | intro r hr => exact absurd hr (hnone r)
    have hnp : needsPlusOne cfg m = 1 := by simp [needsPlusOne, hbf]
    rw [hnp] at h1; exact h1

/-- Every `gammaFB` configuration satisfies `GammaFB` (`Definition 4`). -/
theorem alg1Inv_gammaFB_to_def4 {n f : Nat} {hn : 4 <= n} {m : Fin (f + 1)} {u : Fin n}
    {d : Bool} {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn .gammaFB m u d cfg) : GammaFB n f hn m.val cfg := by
  cases hinv.f_spec with | intro rF hrF => cases hinv.b_spec with | intro rB hrB =>
  exact And.intro (alg1Inv_legitimate hinv) (And.intro (alg1Inv_globalM hinv)
    (Exists.intro (Nat.le_of_lt_succ m.isLt) (Exists.intro rF (Exists.intro rB (Exists.intro u
      (Exists.intro d (And.intro hrF.1 (And.intro hrF.2.1 (And.intro hrF.2.2
        (And.intro hrB.1 (And.intro hrB.2.1 (And.intro hrB.2.2 hinv.live_spares_u))))))))))))

/-- In every non-`safeLive` mode, `m.val < f` holds, so `m + 1 <= f` never overflows colors. -/
theorem alg1Inv_m_lt_f {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hmode : Not (mode = .safeLive)) : m.val < f := by
  have hb := hinv.budget_base; have hcb := hinv.crashed_bound
  have hf_cr : forall r, cfg.crashed r = true -> cfg.col r = .F m -> fPrime cfg m + 1 <= numCrashed cfg := by
    intro r hcr hcol; dsimp only [fPrime, numCrashed]
    rw [<- countFin_eq_numCrashedAux cfg.crashed (f + 2) (Nat.le_refl (f + 2))]
    exact countFin_strict_of_witness _ cfg.crashed
      (fun _ h => (Bool.and_eq_true_iff.mp h).1) r
      (Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false fun hc => absurd hcol hc.1))) hcr
  have hb_cr : forall r, cfg.crashed r = true -> cfg.col r = .B m -> fPrime cfg m + 1 <= numCrashed cfg := by
    intro r hcr hcol; dsimp only [fPrime, numCrashed]
    rw [<- countFin_eq_numCrashedAux cfg.crashed (f + 2) (Nat.le_refl (f + 2))]
    exact countFin_strict_of_witness _ cfg.crashed
      (fun _ h => (Bool.and_eq_true_iff.mp h).1) r
      (Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false fun hc => absurd hcol hc.2))) hcr
  have hf := hinv.f_spec; have hbb := hinv.b_spec
  cases mode <;> simp only at hf hbb
  . exact absurd rfl hmode
  . cases hbb with | intro rB hrB => have := hb_cr rB hrB.2.1 hrB.1; omega
  . cases hf with | intro rF hrF => have := hf_cr rF hrF.2.1 hrF.1; omega
  . cases hf with | intro rF hrF => have := hf_cr rF hrF.2.1 hrF.1; omega
  . by_cases hexB : exists rB, cfg.col rB = .B m
    . cases hexB with | intro rB hrB => have := hb_cr rB (hbb rB hrB).1 hrB; omega
    . have hbf : hasColor cfg (.B m) = false := by
        cases h0 : hasColor cfg (.B m)
        . rfl
        . cases (hasColor_iff cfg (.B m)).mp h0 with
          | intro r hr => exact absurd (Exists.intro r hr) hexB
      have hnp : needsPlusOne cfg m = 1 := by simp [needsPlusOne, hbf]
      have hfp := fPrime_le_numCrashed cfg m
      rw [hnp] at hb; omega
  . cases hf with | intro rF hrF => have := hf_cr rF hrF.2.1 hrF.1; omega
  . have hff : hasColor cfg (.F m) = false := by
      cases h0 : hasColor cfg (.F m)
      . rfl
      . cases (hasColor_iff cfg (.F m)).mp h0 with | intro r hr => exact absurd hr (hf r)
    have hnp : needsPlusOne cfg m = 1 := by simp [needsPlusOne, hff]
    have hfp := fPrime_le_numCrashed cfg m
    rw [hnp] at hb; omega
  . cases hf with | intro rF hrF => have := hf_cr rF hrF.2.1 hrF.1; omega
  . cases hbb with | intro rB hrB => have := hb_cr rB hrB.2.1 hrB.1; omega
  . cases hf with | intro rF hrF => have := hf_cr rF hrF.2.1 hrF.1; omega

/-- Helper: whenever `Legitimate` holds, `numCrashed cfg <= f`, and at most one live non-spare
exists, `cfg` contains at least one live spare robot. -/
private theorem eq_false_of_and_true {a b : Bool} (h : (a && b) = true) : Not (a = true) -> False :=
  fun hnt => hnt (Bool.and_eq_true_iff.mp h).1

private theorem bool_eq_false_of_not_true {b : Bool} (h : Not (b = true)) : b = false :=
  Bool.eq_false_iff.mpr h

private theorem exists_live_spare_of_bound {n f : Nat} {hn : 4 <= n}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (_hleg : Legitimate n f hn cfg) (hcb : numCrashed cfg <= f)
    (hle1 : countFin (f + 2) (fun r => !cfg.crashed r &&
      !decide (exists i : Fin f, cfg.col r = .S i)) <= 1) :
    exists r, cfg.crashed r = false /\ exists i : Fin f, cfg.col r = .S i := by
  let isLive (r : Fin (f + 2)) : Bool := !cfg.crashed r
  let isLiveSpare (r : Fin (f + 2)) : Bool := !cfg.crashed r && decide (exists i : Fin f, cfg.col r = .S i)
  have hsum : numCrashed cfg + countFin (f + 2) isLive = f + 2 := by
    dsimp only [numCrashed]
    rw [<- countFin_eq_numCrashedAux cfg.crashed (f + 2) (Nat.le_refl (f + 2))]
    exact countFin_add_not (f + 2) cfg.crashed
  have hsp_eq := countFin_split isLive (fun r => decide (exists i : Fin f, cfg.col r = .S i))
  change countFin (f + 2) isLive = countFin (f + 2) isLiveSpare +
      countFin (f + 2) (fun r => !cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i))
    at hsp_eq
  have hpos : 0 < countFin (f + 2) isLiveSpare := by omega
  cases exists_of_countFin_pos isLiveSpare hpos with | intro r hr =>
  have h' := Bool.and_eq_true_iff.mp hr
  have hnc : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by rw [ht] at h'; cases h'.1
  exact Exists.intro r (And.intro hnc (decide_eq_true_iff.mp h'.2))

/-- In any non-`safeLive` mode of `Alg1Inv`, at least one live spare robot exists. -/
theorem alg1Inv_exists_live_spare {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (hmode : Not (mode = .safeLive)) :
    exists r, cfg.crashed r = false /\ exists i : Fin f, cfg.col r = .S i := by
  apply exists_live_spare_of_bound (alg1Inv_legitimate hinv) hinv.crashed_bound
  have hnoBoth : (forall r, Not (cfg.col r = .F m /\ cfg.crashed r = false)) \/
      (forall r, Not (cfg.col r = .B m /\ cfg.crashed r = false)) := by
    have hf := hinv.f_spec; have hb := hinv.b_spec
    cases mode <;> simp only at hf hb
    . exact absurd rfl hmode
    . right; intro r h; cases hb with | intro rB hb =>
        rw [hinv.uniq_Bm r rB h.1 hb.1, hb.2.1] at h; cases h.2
    . left; intro r h; cases hf with | intro rF hf =>
        rw [hinv.uniq_Fm r rF h.1 hf.1, hf.2.1] at h; cases h.2
    . left; intro r h; cases hf with | intro rF hf =>
        rw [hinv.uniq_Fm r rF h.1 hf.1, hf.2.1] at h; cases h.2
    . right; intro r h; rw [(hb r h.1).1] at h; cases h.2
    . left; intro r h; cases hf with | intro rF hf =>
        rw [hinv.uniq_Fm r rF h.1 hf.1, hf.2.1] at h; cases h.2
    . left; intro r h; exact hf r h.1
    . left; intro r h; cases hf with | intro rF hf =>
        rw [hinv.uniq_Fm r rF h.1 hf.1, hf.2.1] at h; cases h.2
    . left; intro r h; exact hf r h.1
    . left; intro r h; cases hf with | intro rF hf =>
        rw [hinv.uniq_Fm r rF h.1 hf.1, hf.2.1] at h; cases h.2
  apply countFin_le_one; intro r1 r2 h1 h2
  have pick : forall r, (!cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i)) = true ->
      cfg.crashed r = false /\ (cfg.col r = .F m \/ cfg.col r = .B m) := by
    intro r hr; have ha := Bool.and_eq_true_iff.mp hr
    have hnc : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by rw [ht] at ha; cases ha.1
    refine And.intro hnc ?_
    cases hcol : cfg.col r with
    | S i =>
      exfalso; have hf := decide_eq_false_iff_not.mp (Bool.eq_false_iff.mpr fun ht => by
        rw [ht] at ha; cases ha.2)
      exact hf (Exists.intro i hcol)
    | F k => left; rw [hinv.live_FB_eq_m r k hnc (Or.inl hcol)]
    | B k => right; rw [hinv.live_FB_eq_m r k hnc (Or.inr hcol)]
  have d1 := pick r1 h1; have d2 := pick r2 h2
  cases hnoBoth with
  | inl hnoF =>
    have b1 := Or.elim d1.2 (fun hf => absurd (And.intro hf d1.1) (hnoF r1)) id
    have b2 := Or.elim d2.2 (fun hf => absurd (And.intro hf d2.1) (hnoF r2)) id
    exact hinv.uniq_Bm r1 r2 b1 b2
  | inr hnoB =>
    have f1 := Or.elim d1.2 id (fun hb => absurd (And.intro hb d1.1) (hnoB r1))
    have f2 := Or.elim d2.2 id (fun hb => absurd (And.intro hb d2.1) (hnoB r2))
    exact hinv.uniq_Fm r1 r2 f1 f2

/-- **Corollary 6:** From any `gamma in Gamma_m^f union Gamma_m^b union Gamma_m^{fb}`, in any
execution with at most `f` crashes, at least one robot that is a live spare in `gamma` never
crashes. -/
theorem cor6_live_spare {n f : Nat} {hn : 4 <= n} {m : Nat}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hdef4 : GammaF n f hn m cfg \/ GammaB n f hn m cfg \/ GammaFB n f hn m cfg)
    (e : FairFsyncCycleExec (ringTrack n (by omega)) (alg1 f) f cfg) :
    exists r : Fin (f + 2),
      cfg.crashed r = false /\ (exists i : Fin f, cfg.col r = .S i) /\
      forall t, (e.cfg t).crashed r = false := by
  have hleg : Legitimate n f hn cfg := by
    cases hdef4 with | inl h => exact h.1 | inr h => cases h with | inl h => exact h.1 | inr h => exact h.1
  let hm_le := hleg.choose
  let hl := hleg.choose_spec
  let mf : Fin (f + 1) := Fin.mk (globalM f (f + 2) cfg.col) (Nat.lt_succ_of_le hm_le)
  have h3 : forall r, cfg.crashed r = false -> (exists i : Fin f, cfg.col r = .S i) \/
      cfg.col r = .F mf \/ cfg.col r = .B mf := hl.2.2.2.1
  have h5 : forall r1 r2, cfg.col r1 = .F mf -> cfg.col r2 = .F mf -> r1 = r2 := hl.2.2.2.2.2.1
  have h6 : forall r1 r2, cfg.col r1 = .B mf -> cfg.col r2 = .B mf -> r1 = r2 := hl.2.2.2.2.2.2.1
  have hAtMostOne : countFin (f + 2) (fun r => !cfg.crashed r &&
      !decide (exists i : Fin f, cfg.col r = .S i)) <= 1 := by
    apply countFin_le_one; intro r1 r2 hr1 hr2
    have dec_r : forall r, (!cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i)) = true ->
        cfg.crashed r = false /\ (cfg.col r = .F mf \/ cfg.col r = .B mf) := by
      intro r hr; have ha := Bool.and_eq_true_iff.mp hr
      have hnc : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by rw [ht] at ha; cases ha.1
      refine And.intro hnc ?_; cases h3 r hnc with
      | inl hs => exact absurd hs (by simpa using ha.2)
      | inr hfb => exact hfb
    have d1 := dec_r r1 hr1; have d2 := dec_r r2 hr2
    cases hdef4 with
    | inl hF =>
      cases hF.2.2 with | intro hm' h1 =>
      cases h1 with | intro rF h2 => cases h2 with | intro _ h3 =>
      cases h3 with | intro u h4 => cases h4 with | intro d hFspec =>
      have hme : mf = Fin.mk m (Nat.lt_succ_of_le hm') := Fin.ext hF.2.1
      rw [hme] at h5 h6 d1 d2
      have b1 := Or.elim d1.2 (fun hf => by rw [h5 r1 rF hf hFspec.1, hFspec.2.1] at d1; cases d1.1) id
      have b2 := Or.elim d2.2 (fun hf => by rw [h5 r2 rF hf hFspec.1, hFspec.2.1] at d2; cases d2.1) id
      exact h6 r1 r2 b1 b2
    | inr hRest => cases hRest with
      | inl hB =>
        cases hB.2.2 with | intro hm' h1 =>
        cases h1 with | intro rF hBspec =>
        have hme : mf = Fin.mk m (Nat.lt_succ_of_le hm') := Fin.ext hB.2.1
        rw [hme] at d1 d2 h5
        have f1 := Or.elim d1.2 id (fun hb => by rw [(hBspec.2.2.2.1 r1 hb).1] at d1; cases d1.1)
        have f2 := Or.elim d2.2 id (fun hb => by rw [(hBspec.2.2.2.1 r2 hb).1] at d2; cases d2.1)
        exact h5 r1 r2 f1 f2
      | inr hFB =>
        cases hFB.2.2 with | intro hm' h1 =>
        cases h1 with | intro rF h2 => cases h2 with | intro rB h3 =>
        cases h3 with | intro u h4 => cases h4 with | intro d hFBspec =>
        have hme : mf = Fin.mk m (Nat.lt_succ_of_le hm') := Fin.ext hFB.2.1
        rw [hme] at h5 h6 d1; exfalso
        cases d1.2 with
        | inl hf => rw [h5 r1 rF hf hFBspec.1, hFBspec.2.1] at d1; cases d1.1
        | inr hb => rw [h6 r1 rB hb hFBspec.2.2.2.1, hFBspec.2.2.2.2.1] at d1; cases d1.1
  let isLiveSpare (r : Fin (f + 2)) : Bool :=
    !cfg.crashed r && decide (exists i : Fin f, cfg.col r = .S i)
  have hcr_mono : forall r t1 t2, t1 <= t2 ->
      (e.cfg t1).crashed r = true -> (e.cfg t2).crashed r = true := by
    intro r t1 t2 hle h1; cases Nat.exists_eq_add_of_le hle with | intro k hk =>
    subst hk; clear hle
    induction k with
    | zero => exact h1
    | succ k ih => exact (e.steps (t1 + k)).crashed_mono r ih
  by_cases hwin : exists r, isLiveSpare r = true /\ forall t, (e.cfg t).crashed r = false
  . cases hwin with | intro r hr =>
    have ha := Bool.and_eq_true_iff.mp hr.1
    have hnc : cfg.crashed r = false := Bool.eq_false_iff.mpr fun ht => by rw [ht] at ha; cases ha.1
    exact Exists.intro r (And.intro hnc (And.intro (decide_eq_true_iff.mp ha.2) hr.2))
  . exfalso
    have hallCrash : forall r, isLiveSpare r = true -> exists t, (e.cfg t).crashed r = true := by
      intro r hr; by_cases hnever : forall t, (e.cfg t).crashed r = false
      . exact absurd (Exists.intro r (And.intro hr hnever)) hwin
      . by_cases hex : exists t, (e.cfg t).crashed r = true
        . exact hex
        . exfalso; apply hnever; intro t; cases hc : (e.cfg t).crashed r with
          | false => rfl
          | true => exact absurd (Exists.intro t hc) hex
    have hboundT : forall (k : Nat) (hk : k <= f + 2), exists T : Nat,
        forall r : Fin (f + 2), r.val < k -> isLiveSpare r = true -> (e.cfg T).crashed r = true := by
      intro k; induction k with
      | zero => intro _; exact Exists.intro 0 (fun _ hlt _ => absurd hlt (Nat.not_lt_zero _))
      | succ k ih =>
        intro hk; cases ih (Nat.le_of_succ_le hk) with | intro T1 hT1 =>
        by_cases hsp : isLiveSpare (Fin.mk k hk) = true
        . cases hallCrash (Fin.mk k hk) hsp with | intro T2 hT2 =>
          refine Exists.intro (Nat.max T1 T2) (fun r hlt hr => ?_)
          by_cases heq : r.val = k
          . have hrf : r = Fin.mk k hk := Fin.ext heq; rw [hrf]
            exact hcr_mono _ T2 _ (Nat.le_max_right _ _) hT2
          . exact hcr_mono r T1 _ (Nat.le_max_left _ _) (hT1 r (by omega) hr)
        . exact Exists.intro T1 (fun r hlt hr => by
            by_cases heq : r.val = k
            . have hrf : r = Fin.mk k hk := Fin.ext heq; rw [hrf] at hr; exact absurd hr hsp
            . exact hT1 r (by omega) hr)
    cases hboundT (f + 2) (Nat.le_refl (f + 2)) with | intro T hT =>
    let T1 := Nat.max T 1
    have hle_cr : countFin (f + 2) (fun r => cfg.crashed r || isLiveSpare r) <=
        countFin (f + 2) (e.cfg T1).crashed := by
      apply countFin_mono; intro r hr
      cases Bool.or_eq_true_iff.mp hr with
      | inl h0 => exact hcr_mono r 0 T1 (Nat.zero_le _) (by rw [e.init]; exact h0)
      | inr h1 => exact hcr_mono r T T1 (Nat.le_max_left _ _) (hT r r.isLt h1)
    have hT1_pos : 1 <= T1 := Nat.le_max_right T 1
    have hT1_bound : numCrashed (e.cfg T1) <= f := by
      have hk : T1 = (T1 - 1) + 1 := by omega
      rw [hk]; exact (e.steps (T1 - 1)).crashed_bound
    have hsum_all : countFin (f + 2) (fun r => cfg.crashed r || isLiveSpare r) +
        countFin (f + 2) (fun r => !cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i)) =
        f + 2 := by
      have heq1 : countFin (f + 2) (fun r => cfg.crashed r || isLiveSpare r) =
          countFin (f + 2) (fun r => !(!cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i))) := by
        congr 1; funext r; dsimp only [isLiveSpare]
        cases cfg.crashed r <;> cases decide (exists i : Fin f, cfg.col r = .S i) <;> rfl
      have hnot := countFin_add_not (f + 2) (fun r => !cfg.crashed r && !decide (exists i : Fin f, cfg.col r = .S i))
      rw [<- heq1, Nat.add_comm] at hnot; exact hnot
    dsimp only [numCrashed] at hT1_bound
    rw [<- countFin_eq_numCrashedAux (e.cfg T1).crashed (f + 2) (Nat.le_refl (f + 2))] at hT1_bound
    have hle_f := Nat.le_trans hle_cr hT1_bound
    omega

/-! ## Section 4: Local-vs-Global Agreement, Lemma 5, Step Preservation, and Theorem 10 -/

/-- `bagHas` on `viewAt ... dir` characterizes existence of a robot with color `c` at `pos r`
or its neighbors. -/
theorem view_bagHas_here_iff {f R : Nat} {T : Track} (pos : Fin R -> T.Pos)
    (col : Fin R -> Alg1Col f) (r : Fin R) (dir : Bool) (c : Alg1Col f) :
    bagHas (viewAt T 1 R pos col r dir).here c = true <-> exists i, pos i = pos r /\ col i = c := by
  rw [bagHas_iff]; exact countAt_pos_iff R pos col (pos r) c

/-- `bagHas` on `viewAt ... left 0` characterizes neighbor color presence along `!dir`. -/
theorem view_bagHas_left_iff {f R : Nat} {T : Track} (pos : Fin R -> T.Pos)
    (col : Fin R -> Alg1Col f) (r : Fin R) (dir : Bool) (c : Alg1Col f) :
    bagHas ((viewAt T 1 R pos col r dir).left 0) c = true <->
      exists i, pos i = walk T (pos r) (!dir) 1 /\ col i = c := by
  rw [bagHas_iff]; exact countAt_pos_iff R pos col (walk T (pos r) (!dir) 1) c

/-- `bagHas` on `viewAt ... right 0` characterizes neighbor color presence along `dir`. -/
theorem view_bagHas_right_iff {f R : Nat} {T : Track} (pos : Fin R -> T.Pos)
    (col : Fin R -> Alg1Col f) (r : Fin R) (dir : Bool) (c : Alg1Col f) :
    bagHas ((viewAt T 1 R pos col r dir).right 0) c = true <->
      exists i, pos i = walk T (pos r) dir 1 /\ col i = c := by
  rw [bagHas_iff]; exact countAt_pos_iff R pos col (walk T (pos r) dir 1) c

/-- **Local-vs-Global `m(gamma)` Agreement:** under `Alg1Inv`, every live robot computes
`m_local(C_all) = m(gamma)` regardless of crashed lower-index `F_k`/`B_k` robots nearby. -/
theorem mLocal_eq_global {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg) (r : Fin (f + 2))
    (hcr : cfg.crashed r = false) (dir : Bool) :
    let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r dir
    maxIndexIn f (v.left 0) v.here (v.right 0) = some m := by
  intro v; apply (maxIndexIn_eq_some_iff f (v.left 0) v.here (v.right 0) m).mpr
  constructor
  . cases hcol : cfg.col r with
    | F k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inl hcol); rw [hk] at hcol
      right; left; exact (view_bagHas_here_iff cfg.pos cfg.col r dir (.F m)).mpr (Exists.intro r (And.intro rfl hcol))
    | B k =>
      have hk := hinv.live_FB_eq_m r k hcr (Or.inr hcol); rw [hk] at hcol
      right; right; right; right; left
      exact (view_bagHas_here_iff cfg.pos cfg.col r dir (.B m)).mpr (Exists.intro r (And.intro rfl hcol))
    | S i =>
      have hpu := hinv.live_spares_u r i hcr hcol
      have hnbr : forall (c : Alg1Col f) (rc : Fin (f + 2)), cfg.col rc = c ->
          cfg.pos rc = walk (ringTrack n (by omega)) u d 1 ->
          bagHas (v.left 0) c = true \/ bagHas v.here c = true \/ bagHas (v.right 0) c = true := by
        intro c rc hc hp; by_cases heq : d = dir
        . right; right; rw [view_bagHas_right_iff]
          exact Exists.intro rc (And.intro (by rw [hpu, <- heq]; exact hp) hc)
        . have hnd : (!dir) = d := by cases dir <;> cases d <;> first | rfl | exact absurd rfl heq
          left; rw [view_bagHas_left_iff]
          exact Exists.intro rc (And.intro (by rw [hpu, hnd]; exact hp) hc)
      have hf := hinv.f_spec; have hb := hinv.b_spec
      let G := bagHas (v.left 0) (.F m) = true \/ bagHas v.here (.F m) = true \/
        bagHas (v.right 0) (.F m) = true \/ bagHas (v.left 0) (.B m) = true \/
        bagHas v.here (.B m) = true \/ bagHas (v.right 0) (.B m) = true
      have hitF_here : (exists rF, cfg.col rF = .F m /\ cfg.pos rF = u) -> G := fun hF =>
        Or.inr (Or.inl ((view_bagHas_here_iff cfg.pos cfg.col r dir (.F m)).mpr
          (Exists.intro hF.choose (And.intro (by rw [hpu, hF.choose_spec.2]) hF.choose_spec.1))))
      have hitF_nbr : (exists rF, cfg.col rF = .F m /\ cfg.pos rF = walk (ringTrack n (by omega)) u d 1) -> G :=
        fun hF => by
          rcases hnbr (.F m) hF.choose hF.choose_spec.1 hF.choose_spec.2 with h1 | h2 | h3
          . exact Or.inl h1
          . exact Or.inr (Or.inl h2)
          . exact Or.inr (Or.inr (Or.inl h3))
      cases mode <;> simp only at hf hb
      . cases hf with | intro rF h => exact hitF_here (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hf with | intro rF h => exact hitF_here (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hf with | intro rF h => exact hitF_nbr (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hf with | intro rF h => exact hitF_nbr (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hf with | intro rF h => exact hitF_here (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hf with | intro rF h => exact hitF_nbr (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hb with | intro rB h =>
        rcases hnbr (.B m) rB h.1 h.2 with h1 | h2 | h3
        . exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
      . cases hf with | intro rF h => exact hitF_here (Exists.intro rF (And.intro h.1 h.2.2))
      . cases hb with | intro rB h =>
        right; right; right; right; left
        exact (view_bagHas_here_iff cfg.pos cfg.col r dir (.B m)).mpr
          (Exists.intro rB (And.intro (by rw [hpu, h.2.2]) h.1))
      . cases hf with | intro rF h => exact hitF_here (Exists.intro rF (And.intro h.1 h.2.2))
  . intro j hj
    have noHit : forall p c, (c = .F j \/ c = .B j) ->
        Not (exists i, cfg.pos i = p /\ cfg.col i = c) := by
      intro p c hc hex; cases hex with | intro i hi =>
      rcases hc with rfl | rfl
      . exact absurd (hinv.all_FB_le_m i j (Or.inl hi.2)) (by omega)
      . exact absurd (hinv.all_FB_le_m i j (Or.inr hi.2)) (by omega)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;>
    first
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.F j) (Or.inl rfl) ((view_bagHas_left_iff _ _ _ _ _).mp h))
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.F j) (Or.inl rfl) ((view_bagHas_here_iff _ _ _ _ _).mp h))
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.F j) (Or.inl rfl) ((view_bagHas_right_iff _ _ _ _ _).mp h))
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.B j) (Or.inr rfl) ((view_bagHas_left_iff _ _ _ _ _).mp h))
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.B j) (Or.inr rfl) ((view_bagHas_here_iff _ _ _ _ _).mp h))
      | exact Bool.eq_false_iff.mpr (fun h => noHit _ (.B j) (Or.inr rfl) ((view_bagHas_right_iff _ _ _ _ _).mp h))

/-- Re-orients an active `FsyncCycleStep` transition along any chosen local orientation
`desired : Bool` using `viewAt_rev`, `alg1_equivariant`, and `moveOutcome_rev`. -/
theorem step_orient_rule {T : Track} {f R : Nat}
    {cfg cfg' : Config T (Alg1Col f) 1 R}
    (hstep : FsyncCycleStep T (alg1 f) f cfg cfg') {r : Fin R}
    (hcr : cfg.crashed r = false) (desired : Bool) :
    let v := viewAt T 1 R cfg.pos cfg.col r desired
    let res := alg1Decide f v
    if cfg'.crashed r = true then cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = res.1)
    else cfg'.col r = res.1 /\ MoveOutcome T (cfg.pos r) desired v res.2 (cfg'.pos r) := by
  have hrule := hstep.step_rule r
  rw [ite_eq_right (by rw [hcr]; decide)] at hrule
  cases hrule with | intro dir hdir =>
  by_cases heq : dir = desired
  . subst heq; exact hdir
  . have hnd : desired = !dir := by cases dir <;> cases desired <;> first | rfl | exact absurd rfl heq
    have hvr : (viewAt T 1 R cfg.pos cfg.col r dir).rev = viewAt T 1 R cfg.pos cfg.col r desired := by
      rw [viewAt_rev, <- hnd]
    have heqCol : (alg1Decide f (viewAt T 1 R cfg.pos cfg.col r dir)).1 =
        (alg1Decide f (viewAt T 1 R cfg.pos cfg.col r desired)).1 := by
      rw [<- hvr]; exact (alg1_equivariant f _).1
    by_cases hcr' : cfg'.crashed r = true
    . rw [ite_eq_left hcr'] at hdir |-
      rw [<- heqCol]; exact hdir
    . rw [ite_eq_right hcr'] at hdir |-
      refine And.intro (hdir.1.trans heqCol) ?_
      have hmo := moveOutcome_rev (alg1 f) (cfg.pos r) desired
        (viewAt T 1 R cfg.pos cfg.col r desired) (cfg'.pos r)
      have hrev2 : (viewAt T 1 R cfg.pos cfg.col r desired).rev =
          viewAt T 1 R cfg.pos cfg.col r dir := by rw [viewAt_rev, hnd, Bool.not_not]
      have hnotd : (!desired) = dir := by rw [hnd, Bool.not_not]
      rw [hrev2, hnotd] at hmo
      exact hmo hdir.2

/-- Determines the moved position under `MoveOutcome` when the left and right bags differ. -/
theorem moveOutcome_dir_of_asym {T : Track} {Col : Type} {phi : Nat}
    {p p' : T.Pos} {dir : Bool} {v : View Col phi} {m : MoveDir}
    (hasym : Not (v.left = v.right)) (hm : MoveOutcome T p dir v m p') :
    p' = match m with | .stay => p | .fwd => T.move p dir | .bwd => T.move p (!dir) := by
  cases m with
  | stay => exact hm
  | fwd => cases hm with | inl h => exact absurd h.1 hasym | inr h => exact h.2
  | bwd => cases hm with | inl h => exact absurd h.1 hasym | inr h => exact h.2

/-- Distinct membership of a color in left vs. right neighbor bags implies view asymmetry. -/
theorem asym_of_bagHas_diff {f : Nat} {v : View (Alg1Col f) 1} {c : Alg1Col f}
    (h1 : (bagHas (v.left 0) c = false /\ bagHas (v.right 0) c = true) \/
          (bagHas (v.left 0) c = true /\ bagHas (v.right 0) c = false)) :
    Not (v.left = v.right) := by
  intro heq; have h0 := congrFun heq 0
  rcases h1 with hl | hr
  . rw [<- h0, hl.1] at hl; have := hl.2; cases this
  . rw [h0, hr.2] at hr; have := hr.1; cases this

/-- Non-stay `MoveOutcome` steps move to one of the two adjacent neighbors. -/
theorem moveOutcome_nbr_of_nonstay {T : Track} {Col : Type} {phi : Nat}
    {p p' : T.Pos} {dir : Bool} {v : View Col phi} {m : MoveDir}
    (hns : m = .fwd \/ m = .bwd) (hm : MoveOutcome T p dir v m p') :
    exists b : Bool, p' = T.move p b := by
  rcases hns with rfl | rfl <;> cases hm with
  | inl h => exact h.2
  | inr h => exact Exists.intro _ h.2

/-- Evaluates Rule S1 for a live spare when `F_m` is at `u` and `B_m` is at `walk u d 1`. -/
theorem eval_S1 {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hF : exists rF, cfg.col rF = .F m /\ cfg.pos rF = u)
    (hB : exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1)
    {r : Fin (f + 2)} {i : Fin f} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .S i) :
    cfg'.col r = .S i /\
    (if cfg'.crashed r = true then cfg'.pos r = u
     else cfg'.pos r = walk (ringTrack n (by omega)) u (!d) 1) := by
  have hpu := hinv.live_spares_u r i hcr hcol
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hF0 : bagHas v.here (.F m) = true := by
    rw [view_bagHas_here_iff]; cases hF with
    | intro rF hrF => exact Exists.intro rF (And.intro (by rw [hpu, hrF.2]) hrF.1)
  have hBR : bagHas (v.right 0) (.B m) = true := by
    rw [view_bagHas_right_iff]; cases hB with
    | intro rB hrB => exact Exists.intro rB (And.intro (by rw [hpu, hrB.2]) hrB.1)
  have hBL : bagHas (v.left 0) (.B m) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    cases (view_bagHas_left_iff cfg.pos cfg.col r d (.B m)).mp h with | intro r1 hr1 =>
    cases hB with | intro rB hrB =>
    rw [hinv.uniq_Bm r1 rB hr1.2 hrB.1, hpu] at hr1
    have hne : Not (walk (ringTrack n (by omega)) u (!d) 1 = walk (ringTrack n (by omega)) u d 1) := by
      cases d
      . exact ringMove_true_ne_false n hn u
      . exact fun he => ringMove_true_ne_false n hn u he.symm
    exact hne (hr1.1.symm.trans hrB.2)
  have hdec : alg1Decide f v = (.S i, .bwd) := by
    have hsc : v.selfCol = .S i := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc, hF0, hBL, hBR]; rfl
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  rw [hdec] at hor; dsimp only at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor |-
    refine And.intro ?_ (hor.1.trans hpu)
    rcases hor.2 with h1 | h2 <;> first | exact h1.trans hcol | exact h2
  . rw [ite_eq_right hcr'] at hor |-
    have hasym := asym_of_bagHas_diff (Or.inl (And.intro hBL hBR))
    have hmv := moveOutcome_dir_of_asym hasym hor.2
    dsimp only at hmv
    refine And.intro hor.1 (hmv.trans (by rw [hpu]; rfl))

/-- Evaluates Rule S2 or S3 for a live spare at `u`. -/
theorem eval_S_shift {n f : Nat} {hn : 4 <= n} {mode : Alg1Mode}
    {m : Fin (f + 1)} {u : Fin n} {d : Bool}
    {cfg cfg' : Config (ringTrack n (by omega)) (Alg1Col f) 1 (f + 2)}
    (hinv : Alg1Inv n f hn mode m u d cfg)
    (hstep : FsyncCycleStep (ringTrack n (by omega)) (alg1 f) f cfg cfg')
    (hm_lt : m.val < f)
    (isS2 : Bool)
    (hcond : if isS2 = true then
        (forall rF, Not (cfg.col rF = .F m)) /\
        (exists rB, cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u d 1)
      else
        (Not (exists rF, cfg.col rF = .F m /\ cfg.pos rF = u) \/
         forall rB b, Not (cfg.col rB = .B m /\ cfg.pos rB = walk (ringTrack n (by omega)) u b 1)) /\
        (forall rB b, cfg.col rB = .B m -> cfg.pos rB = walk (ringTrack n (by omega)) u b 1 ->
          exists rF, cfg.col rF = .F m /\ cfg.pos rF = walk (ringTrack n (by omega)) u b 1))
    {r : Fin (f + 2)} {i : Fin f} (hcr : cfg.crashed r = false) (hcol : cfg.col r = .S i) :
    let targetF : Fin (f + 1) := if isS2 then m else Fin.mk (m.val + 1) (by omega)
    cfg'.pos r = u /\
    (i.val = 0 -> (cfg'.crashed r = false -> cfg'.col r = .F targetF) /\
                  (cfg'.crashed r = true -> cfg'.col r = .S i \/ cfg'.col r = .F targetF)) /\
    (0 < i.val -> (cfg'.crashed r = false -> cfg'.col r = .S (Fin.mk (i.val - 1) (by omega))) /\
                  (cfg'.crashed r = true -> cfg'.col r = .S i \/
                    cfg'.col r = .S (Fin.mk (i.val - 1) (by omega)))) := by
  intro targetF
  have hpu := hinv.live_spares_u r i hcr hcol
  have hor := step_orient_rule hstep hcr d
  let v := viewAt (ringTrack n (by omega)) 1 (f + 2) cfg.pos cfg.col r d
  have hm := mLocal_eq_global hinv r hcr d
  have hdec_col : (alg1Decide f v).1 =
      (if i.val = 0 then .F targetF else .S (Fin.mk (i.val - 1) (by omega))) /\
      (alg1Decide f v).2 = .stay := by
    have hsc : v.selfCol = .S i := hcol
    dsimp only [alg1Decide]; rw [hm]; dsimp only; rw [hsc]
    cases isS2 with
    | true =>
      dsimp only at hcond
      have hF0 : bagHas v.here (.F m) = false := Bool.eq_false_iff.mpr fun h =>
        let hrF := (view_bagHas_here_iff cfg.pos cfg.col r d (.F m)).mp h
        hcond.1 hrF.choose hrF.choose_spec.2
      have hFL : bagHas (v.left 0) (.F m) = false := Bool.eq_false_iff.mpr fun h =>
        let hrF := (view_bagHas_left_iff cfg.pos cfg.col r d (.F m)).mp h
        hcond.1 hrF.choose hrF.choose_spec.2
      have hFR : bagHas (v.right 0) (.F m) = false := Bool.eq_false_iff.mpr fun h =>
        let hrF := (view_bagHas_right_iff cfg.pos cfg.col r d (.F m)).mp h
        hcond.1 hrF.choose hrF.choose_spec.2
      have hBR : bagHas (v.right 0) (.B m) = true := by
        rw [view_bagHas_right_iff]; cases hcond.2 with
        | intro rB hrB => exact Exists.intro rB (And.intro (by rw [hpu, hrB.2]) hrB.1)
      rw [hF0, hFL, hFR, hBR]; dsimp only [targetF]
      by_cases hi0 : i.val = 0 <;> simp [hi0]
    | false =>
      dsimp only at hcond
      have h1f : (bagHas v.here (.F m) && (bagHas (v.left 0) (.B m) || bagHas (v.right 0) (.B m))) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        have ha := Bool.and_eq_true_iff.mp h
        cases hcond.1 with
        | inl hnoF =>
          cases (view_bagHas_here_iff cfg.pos cfg.col r d (.F m)).mp ha.1 with | intro rF hrF =>
          exact hnoF (Exists.intro rF (And.intro hrF.2 (by rw [<- hpu]; exact hrF.1)))
        | inr hnoB =>
          cases Bool.or_eq_true_iff.mp ha.2 with
          | inl hl =>
            cases (view_bagHas_left_iff cfg.pos cfg.col r d (.B m)).mp hl with | intro rB hrB =>
            exact hnoB rB (!d) (And.intro hrB.2 (by rw [<- hpu]; exact hrB.1))
          | inr hr =>
            cases (view_bagHas_right_iff cfg.pos cfg.col r d (.B m)).mp hr with | intro rB hrB =>
            exact hnoB rB d (And.intro hrB.2 (by rw [<- hpu]; exact hrB.1))
      have h2f : (bagHas (v.left 0) (.B m) && !bagHas (v.left 0) (.F m) ||
            bagHas (v.right 0) (.B m) && !bagHas (v.right 0) (.F m)) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        cases Bool.or_eq_true_iff.mp h with
        | inl hl =>
          have ha := Bool.and_eq_true_iff.mp hl
          cases (view_bagHas_left_iff cfg.pos cfg.col r d (.B m)).mp ha.1 with | intro rB hrB =>
          cases hcond.2 rB (!d) hrB.2 (by rw [<- hpu]; exact hrB.1) with | intro rF hrF =>
          have hft : bagHas (v.left 0) (.F m) = true :=
            (view_bagHas_left_iff cfg.pos cfg.col r d (.F m)).mpr
              (Exists.intro rF (And.intro (by rw [hpu]; exact hrF.2) hrF.1))
          rw [hft] at ha; cases ha.2
        | inr hr =>
          have ha := Bool.and_eq_true_iff.mp hr
          cases (view_bagHas_right_iff cfg.pos cfg.col r d (.B m)).mp ha.1 with | intro rB hrB =>
          cases hcond.2 rB d hrB.2 (by rw [<- hpu]; exact hrB.1) with | intro rF hrF =>
          have hft : bagHas (v.right 0) (.F m) = true :=
            (view_bagHas_right_iff cfg.pos cfg.col r d (.F m)).mpr
              (Exists.intro rF (And.intro (by rw [hpu]; exact hrF.2) hrF.1))
          rw [hft] at ha; cases ha.2
      rw [h1f, h2f]; dsimp only [targetF]
      by_cases hi0 : i.val = 0 <;> simp [hi0, hm_lt]
  have hstay : (alg1Decide f v).2 = .stay := hdec_col.2
  have hcolv : (alg1Decide f v).1 =
      if i.val = 0 then .F targetF else .S (Fin.mk (i.val - 1) (by omega)) := hdec_col.1
  change if cfg'.crashed r = true then
      cfg'.pos r = cfg.pos r /\ (cfg'.col r = cfg.col r \/ cfg'.col r = (alg1Decide f v).1)
    else cfg'.col r = (alg1Decide f v).1 /\
      MoveOutcome (ringTrack n (by omega)) (cfg.pos r) d v (alg1Decide f v).2 (cfg'.pos r) at hor
  by_cases hcr' : cfg'.crashed r = true
  . rw [ite_eq_left hcr'] at hor
    refine And.intro (hor.1.trans hpu) (And.intro ?_ ?_)
    . intro hi0; refine And.intro (fun hf => absurd hcr' (by rw [hf]; decide)) (fun _ => ?_)
      rw [hcolv, ite_eq_left hi0, hcol] at hor; exact hor.2
    . intro hipos; refine And.intro (fun hf => absurd hcr' (by rw [hf]; decide)) (fun _ => ?_)
      rw [hcolv, ite_eq_right (by omega), hcol] at hor; exact hor.2
  . rw [ite_eq_right hcr', hstay] at hor
    have hp' : cfg'.pos r = u := hor.2.trans hpu
    refine And.intro hp' (And.intro ?_ ?_)
    . intro hi0; refine And.intro (fun _ => by rw [hor.1, hcolv, ite_eq_left hi0]) (fun ht => absurd ht hcr')
    . intro hipos; refine And.intro (fun _ => by rw [hor.1, hcolv, ite_eq_right (by omega)]) (fun ht => absurd ht hcr')

end PNP.OoshitaKE25
