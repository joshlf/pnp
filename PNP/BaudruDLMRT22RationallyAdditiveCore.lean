/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# Rationally Additive Semirings and Pre-Rational Monoids (Baudru et al. 2022)

Zero-Mathlib foundation for Nicolas Baudru, Louis-Marie Dando, Nathan Lhote, Benjamin Monmege,
Pierre-Alain Reynier, and Jean-Marc Talbot, *"Weighted Automata and Expressions over Pre-Rational
Monoids"*, *CSL 2022* (`doi:10.4230/LIPIcs.CSL.2022.6`, full version `arXiv:2110.12395v1`,
`doi:10.48550/arXiv.2110.12395`).

## Contents

1. **Cantor Pairing and Finite Alphabets:**
   - `pairNat` / `unpairNat` Cantor pairing bijection (`unpairNat_pairNat`).
   - `FinAlpha` finite alphabet listing interface.
2. **Semirings and Rationally Additive Semirings (`Definition 3`, `Ax.1-Ax.5`):**
   - `RationallyAdditiveSemiring` formalizing partial countable sums over `Nat -> Option K`.
   - Esik-Kuich (2002) sum calculus: `hasSum_unique`, `hasSum_allZero`, `sum_bijection_equiv`
     ([Esik-Kuich 2002, Prop. 3]), **Lemma 4** (`lemma4_support`, `lemma4_characteristic`),
     **Lemma 5** (`lemma5_disjoint_sum`), and **Lemma 6** (`lemma6_double_sum`).
3. **Concrete Zero-Mathlib `RationallyAdditiveSemiring` Instances:**
   - Boolean semiring `Bool` and counting semiring `NatInfty`; extended `TropicalInt` and exact
     non-negative rationals `QPlusInfty` (`Q_+ U {infty}`) live in
     `BaudruDLMRT22ConcreteSemiringsCore`.
4. **Monoids, Deterministic Finite Automata, and Pre-Rationality (`Definition 1`, `Lemma 2`):**
   - `MonoidStr`, `FinDFA`, `IsRegular`, `PreRationalMonoid`, `EffectivePreRational`,
     **Lemma 2** (`lemma2_finitePrefixes_preRational`), and Myhill-Nerode proof that `(Int, +, 0)`
     is not pre-rational.
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Cantor Pairing and Finite Alphabets -/

/-- Sum of `1 + ... + n` used by Cantor pairing. -/
def triSum : Nat -> Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

/-- Monotonicity of `triSum` when `a < b`. -/
theorem triSum_lt_of_lt {a b : Nat} (h : a < b) : triSum a + a < triSum b := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    by_cases hak : a = k
    . subst hak; simp [triSum]
    . have := ih (by omega : a < k); simp [triSum]; omega

/-- Cantor pairing function `Nat -> Nat -> Nat`. -/
def pairNat (a b : Nat) : Nat :=
  triSum (a + b) + b

/-- Diagonal index search helper for `unpairNat`. -/
def unpairSearch (z s : Nat) : Prod Nat Nat :=
  match s with
  | 0 => (0, 0)
  | k + 1 =>
    if triSum (k + 1) <= z then
      let b := z - triSum (k + 1)
      (k + 1 - b, b)
    else
      unpairSearch z k

/-- Inverse of `pairNat`. -/
def unpairNat (z : Nat) : Prod Nat Nat :=
  unpairSearch z z

/-- Lower bound `s <= triSum s` for all `s`. -/
theorem le_triSum (s : Nat) : s <= triSum s := by
  induction s with
  | zero => simp [triSum]
  | succ k _ => simp [triSum]

/-- Helper: if `triSum s <= z < triSum (s + 1)` and `s <= k`, `unpairSearch z k` recovers
`(s - (z - triSum s), z - triSum s)`. -/
theorem unpairSearch_eq {z s k : Nat} (hlo : triSum s <= z) (hhi : z < triSum (s + 1))
    (hsk : s <= k) : unpairSearch z k = (s - (z - triSum s), z - triSum s) := by
  induction k with
  | zero =>
    have hs0 : s = 0 := Nat.le_zero.mp hsk; subst hs0
    simp only [triSum] at hlo hhi
    have hz : z = 0 := by omega
    subst hz; simp [unpairSearch, triSum]
  | succ m ih =>
    by_cases hsm : s = m + 1
    . subst hsm; simp only [unpairSearch]; simp [hlo]
    . have hlt_tri := triSum_lt_of_lt (by omega : s < m + 1)
      have hnot : Not (triSum (m + 1) <= z) := by simp only [triSum] at hhi; omega
      simp only [unpairSearch, hnot]; exact ih (by omega)

/-- `unpairNat` strictly inverts `pairNat`. -/
theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  have hz : pairNat a b = triSum (a + b) + b := rfl
  have hlo : triSum (a + b) <= pairNat a b := by rw [hz]; omega
  have hhi : pairNat a b < triSum (a + b + 1) := by rw [hz]; simp [triSum]; omega
  have hle : a + b <= pairNat a b := by have := le_triSum (a + b); rw [hz]; omega
  unfold unpairNat; rw [unpairSearch_eq hlo hhi hle]
  have hsub : pairNat a b - triSum (a + b) = b := by rw [hz]; omega
  rw [hsub]; exact Prod.ext (by omega) rfl

/-- Second argument of `pairNat` never exceeds `pairNat a b`. -/
theorem snd_le_pairNat (a b : Nat) : b <= pairNat a b := by simp only [pairNat]; omega

/-- A finite alphabet interface providing an exhaustive duplicate-free enumeration. -/
class FinAlpha (alpha : Type) where
  univ : List alpha
  mem_univ : forall a : alpha, Membership.mem univ a
  nodup_univ : univ.Nodup

/-- Enumerate all `Fin n` elements in order `0, ..., n - 1`. -/
def finList : (n : Nat) -> List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

/-- Every element of `Fin n` belongs to `finList n`. -/
theorem mem_finList {n : Nat} (x : Fin n) : Membership.mem (finList n) x := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ k ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt) with hlt | heq
    . exact Or.inl (Exists.intro (Fin.mk x.val hlt) (And.intro (ih _) (Fin.ext rfl)))
    . exact Or.inr (Fin.ext heq)

/-- `finList n` is duplicate-free. -/
theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    simp only [finList]
    refine List.nodup_append.mpr
      (And.intro (List.Pairwise.map Fin.castSucc (fun _ _ hne heq => hne (Fin.castSucc_inj.mp heq)) ih)
      (And.intro (by simp) (fun x hx y hy heq => ?_)))
    rw [List.mem_map] at hx; rw [List.mem_singleton] at hy
    match hx with
    | Exists.intro j (And.intro _ hxj) =>
      subst hxj; subst hy
      have hlt : j.val < k := j.isLt
      have hval : (Fin.castSucc j).val = (Fin.last k).val := congrArg Fin.val heq
      simp at hval; omega

/-- Construct a `FinAlpha` instance on `Fin n`. -/
instance (n : Nat) : FinAlpha (Fin n) where
  univ := finList n
  mem_univ := mem_finList
  nodup_univ := nodup_finList n

/-! ## Section 2: Rationally Additive Semirings (`Definition 3`, `Ax.1-Ax.5`) and Sum Calculus -/

/-- Algebraic semiring structure `(K, +, *, 0, 1)` without requiring decidable equality. -/
class SemiringStr (K : Type) where
  zero : K
  one : K
  add : K -> K -> K
  mul : K -> K -> K
  add_assoc : forall a b c : K, add (add a b) c = add a (add b c)
  zero_add : forall a : K, add zero a = a
  add_zero : forall a : K, add a zero = a
  add_comm : forall a b : K, add a b = add b a
  mul_assoc : forall a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : forall a : K, mul one a = a
  mul_one : forall a : K, mul a one = a
  zero_mul : forall a : K, mul zero a = zero
  mul_zero : forall a : K, mul a zero = zero
  left_distrib : forall a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : forall a b c : K, mul (add a b) c = add (mul a c) (mul b c)

/-- Repeated product `a^n` in a semiring (`a^0 = 1`). -/
def powK {K : Type} [SemiringStr K] (a : K) : Nat -> K
  | 0 => SemiringStr.one
  | n + 1 => SemiringStr.mul a (powK a n)

/-- Finite prefix sum of an optional `Nat`-indexed family over `{0, ..., N - 1}`. -/
def finPrefixSum {K : Type} [SemiringStr K] (f : Nat -> Option K) : Nat -> K
  | 0 => SemiringStr.zero
  | n + 1 => SemiringStr.add (finPrefixSum f n) ((f n).getD SemiringStr.zero)

/-- Disjoint countable partition of a partial family `f` into blocks indexed by `activeJ`. -/
structure PartitionOf {K : Type} (f : Nat -> Option K)
    (blocks : Nat -> Nat -> Option K) (activeJ : Nat -> Prop) : Prop where
  inactive_none : forall j i, Not (activeJ j) -> blocks j i = none
  none_all_none : forall i, f i = none -> forall j, blocks j i = none
  some_unique : forall i x, f i = some x ->
    Exists fun j => activeJ j /\ blocks j i = some x /\
      forall j', Not (j' = j) -> blocks j' i = none
  block_sub : forall j i x, blocks j i = some x -> f i = some x

/-- Rationally additive semiring (`Definition 3`, `Ax.1-Ax.5`, Esik-Kuich 2002 / Baudru et al.
2022) equipped with a partial countable sum operator `sumOp : (Nat -> Option K) -> Option K`. -/
class RationallyAdditiveSemiring (K : Type) extends SemiringStr K where
  sumOp : (Nat -> Option K) -> Option K
  ax1_finite : forall (f : Nat -> Option K) (N : Nat),
    (forall n, N <= n -> f n = none) -> sumOp f = some (finPrefixSum f N)
  ax2_geom : forall a : K,
    Exists fun s : K => sumOp (fun n => some (powK a n)) = some s
  ax3_mul_left : forall (f : Nat -> Option K) (s beta : K),
    sumOp f = some s ->
    sumOp (fun n => (f n).map (SemiringStr.mul beta)) = some (SemiringStr.mul beta s)
  ax3_mul_right : forall (f : Nat -> Option K) (s beta : K),
    sumOp f = some s ->
    sumOp (fun n => (f n).map (fun x => SemiringStr.mul x beta)) = some (SemiringStr.mul s beta)
  ax4_partition_join : forall (f : Nat -> Option K) (blocks : Nat -> Nat -> Option K)
      (activeJ : Nat -> Prop) (r : Nat -> Option K) (s : K),
    PartitionOf f blocks activeJ ->
    (forall j, activeJ j -> Exists fun rj => r j = some rj /\ sumOp (blocks j) = some rj) ->
    (forall j, Not (activeJ j) -> r j = none) ->
    sumOp r = some s -> sumOp f = some s
  ax5_partition_split : forall (f : Nat -> Option K) (blocks : Nat -> Nat -> Option K)
      (activeJ : Nat -> Prop) (r : Nat -> Option K) (s : K),
    PartitionOf f blocks activeJ ->
    sumOp f = some s ->
    (forall j, activeJ j -> Exists fun rj => r j = some rj /\ sumOp (blocks j) = some rj) ->
    (forall j, Not (activeJ j) -> r j = none) ->
    sumOp r = some s

/-- Relational view of summability in a rationally additive semiring. -/
def HasSum (K : Type) [RationallyAdditiveSemiring K] (f : Nat -> Option K) (s : K) : Prop :=
  RationallyAdditiveSemiring.sumOp f = some s

/-- Sums in a rationally additive semiring are unique. -/
theorem hasSum_unique {K : Type} [RationallyAdditiveSemiring K]
    {f : Nat -> Option K} {s1 s2 : K} (h1 : HasSum K f s1) (h2 : HasSum K f s2) :
    s1 = s2 := by
  unfold HasSum at h1 h2
  rw [h1] at h2
  injection h2

/-- Extensional equality of optional families preserves `HasSum`. -/
theorem hasSum_congr {K : Type} [RationallyAdditiveSemiring K]
    {f g : Nat -> Option K} {s : K} (hfg : forall n, f n = g n) (hf : HasSum K f s) :
    HasSum K g s := by
  have heq : f = g := funext hfg
  subst heq
  exact hf

/-- The empty family has sum `zero`. -/
theorem hasSum_none {K : Type} [RationallyAdditiveSemiring K] :
    HasSum K (fun _ => none) SemiringStr.zero := by
  unfold HasSum
  exact RationallyAdditiveSemiring.ax1_finite (fun _ => none) 0 (fun _ _ => rfl)

/-- If `f n = none` for all `n < N`, then `finPrefixSum f N = zero`. -/
theorem finPrefixSum_none_below {K : Type} [SemiringStr K] (f : Nat -> Option K) (N : Nat)
    (h : forall n, n < N -> f n = none) : finPrefixSum f N = SemiringStr.zero := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [finPrefixSum]
    rw [ih (fun n hn => h n (Nat.lt_succ_of_lt hn)), h k (Nat.lt_succ_self k)]
    simp [SemiringStr.zero_add]

/-- Prefix sum of a singleton family supported only at `idx` equals `x` for `idx < N`. -/
theorem finPrefixSum_singleton {K : Type} [SemiringStr K] (idx : Nat) (x : K) (N : Nat)
    (h : idx < N) :
    finPrefixSum (fun n => if n = idx then some x else none) N = x := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    simp only [finPrefixSum]
    by_cases hkeq : k = idx
    . subst hkeq
      have hbelow := finPrefixSum_none_below
        (fun n => if n = k then some x else none) k (fun n hn => by
          have hne : Not (n = k) := Nat.ne_of_lt hn
          simp [hne])
      simp [hbelow, SemiringStr.zero_add]
    . have hlt : idx < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm hkeq)
      rw [ih hlt]
      simp [hkeq, SemiringStr.add_zero]

/-- A singleton family `(idx |-> x)` has sum `x`. -/
theorem hasSum_singleton {K : Type} [RationallyAdditiveSemiring K] (idx : Nat) (x : K) :
    HasSum K (fun n => if n = idx then some x else none) x := by
  unfold HasSum
  have hfin := RationallyAdditiveSemiring.ax1_finite
    (fun n => if n = idx then some x else none) (idx + 1)
    (fun n hn => by
      have hne : Not (n = idx) := by omega
      simp [hne])
  rw [hfin, finPrefixSum_singleton idx x (idx + 1) (Nat.lt_succ_self idx)]

/-- A finite family whose values are `none` or `some zero` has `finPrefixSum = zero`. -/
theorem finPrefixSum_allZero {K : Type} [SemiringStr K] (f : Nat -> Option K) (N : Nat)
    (hz : forall n, f n = none \/ f n = some SemiringStr.zero) :
    finPrefixSum f N = SemiringStr.zero := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [finPrefixSum, ih]
    rcases hz k with hnone | hzero
    . simp [hnone, SemiringStr.zero_add]
    . simp [hzero, SemiringStr.zero_add]

/-- Bijection invariance for countable sums ([Esik-Kuich 2002, Prop. 3]):
an active-domain bijection preserving values implies identical summability and value. -/
theorem sum_bijection_equiv {K : Type} [RationallyAdditiveSemiring K]
    (f g : Nat -> Option K) (toG : Nat -> Nat) (toF : Nat -> Nat)
    (hfg : forall i x, f i = some x -> g (toG i) = some x /\ toF (toG i) = i)
    (hgf : forall j y, g j = some y -> f (toF j) = some y /\ toG (toF j) = j) :
    RationallyAdditiveSemiring.sumOp f = RationallyAdditiveSemiring.sumOp g := by
  classical
  suffices hdir : forall (u v : Nat -> Option K) (uToV vToU : Nat -> Nat),
      (forall i x, u i = some x -> v (uToV i) = some x /\ vToU (uToV i) = i) ->
      (forall j y, v j = some y -> u (vToU j) = some y /\ uToV (vToU j) = j) ->
      forall s, HasSum K u s -> HasSum K v s by
    cases hsf : RationallyAdditiveSemiring.sumOp f with
    | none => cases hsg : RationallyAdditiveSemiring.sumOp g with
      | none => rfl
      | some s => have hf := hdir g f toF toG hgf hfg s hsg; unfold HasSum at hf; rw [hsf] at hf; cases hf
    | some s => exact (hdir f g toG toF hfg hgf s hsf).symm
  intro u v uToV vToU huv hvu s hu
  let activeJ : Nat -> Prop := fun i => (u i).isSome = true
  let blocks : Nat -> Nat -> Option K := fun i j => if activeJ i /\ uToV i = j then v j else none
  have hpart : PartitionOf v blocks activeJ := {
    inactive_none := fun j i hnot => by
      simp only [blocks]
      split
      . next hc => exact False.elim (hnot hc.1)
      . rfl
    none_all_none := fun i hi j => by simp only [blocks, hi]; split <;> rfl
    some_unique := fun j y hj => by
      have hback := hvu j y hj
      have hact : activeJ (vToU j) := by simp [activeJ, hback.1]
      refine Exists.intro (vToU j) (And.intro hact (And.intro ?_ (fun j' hne => ?_)))
      . simp only [blocks]; split; exact hj; next hno => exact False.elim (hno (And.intro hact hback.2))
      . simp only [blocks]
        split
        . next hc =>
          cases hxj' : u j' with
          | none => have hact' := hc.1; simp [activeJ, hxj'] at hact'
          | some x' => exact False.elim (hne (by rw [(huv j' x' hxj').2.symm, hc.2]))
        . rfl
    block_sub := fun j i y hblk => by
      simp only [blocks] at hblk
      split at hblk
      . exact hblk
      . cases hblk
  }
  refine RationallyAdditiveSemiring.ax4_partition_join v blocks activeJ u s hpart ?_ ?_ hu
  . intro i hi
    cases hxi : u i with
    | none => simp [activeJ, hxi] at hi
    | some x =>
      refine Exists.intro x (And.intro rfl ?_)
      have hfwd := huv i x hxi
      refine hasSum_congr (fun j => ?_) (hasSum_singleton (uToV i) x)
      by_cases heq : j = uToV i
      . subst heq; simp [blocks, hi, hfwd.1]
      . have hne : Not (activeJ i /\ uToV i = j) := fun h => heq h.2.symm
        simp [blocks, heq, hne]
  . intro i hnot; cases hxi : u i with
    | none => rfl
    | some _ => exact False.elim (hnot (by simp [activeJ, hxi]))

private theorem exists_min_nat (P : Nat -> Prop) (h : Exists P) :
    Exists fun m : Nat => P m /\ forall k, k < m -> Not (P k) := by
  match h with
  | Exists.intro n0 hn0 =>
    induction n0 using Nat.strongRecOn with
    | ind n ih =>
      classical
      by_cases hex : Exists fun k => k < n /\ P k
      . match hex with | Exists.intro k (And.intro hkn hk) => exact ih k hkn hk
      . exact Exists.intro n (And.intro hn0 (fun k hkn hk => hex (Exists.intro k (And.intro hkn hk))))

private noncomputable def minWitnessFrom (P : Nat -> Prop)
    (hinf : forall N, Exists fun n => N <= n /\ P n) (lo : Nat) : Nat :=
  Classical.choose (exists_min_nat (fun n => lo <= n /\ P n) (hinf lo))

private theorem minWitnessFrom_spec (P : Nat -> Prop)
    (hinf : forall N, Exists fun n => N <= n /\ P n) (lo : Nat) :
    lo <= minWitnessFrom P hinf lo /\ P (minWitnessFrom P hinf lo) /\
      (forall m, lo <= m -> m < minWitnessFrom P hinf lo -> Not (P m)) := by
  have hsp := Classical.choose_spec (exists_min_nat (fun n => lo <= n /\ P n) (hinf lo))
  exact And.intro hsp.1.1 (And.intro hsp.1.2 (fun m hm1 hm2 hpm => hsp.2 m hm2 (And.intro hm1 hpm)))

private noncomputable def enumInf (P : Nat -> Prop)
    (hinf : forall N, Exists fun n => N <= n /\ P n) : Nat -> Nat
  | 0 => minWitnessFrom P hinf 0
  | k + 1 => minWitnessFrom P hinf (enumInf P hinf k + 1)

private theorem enumInf_spec (P : Nat -> Prop)
    (hinf : forall N, Exists fun n => N <= n /\ P n) :
    (forall k, P (enumInf P hinf k)) /\ (forall k, k <= enumInf P hinf k) /\
      (forall k1 k2, enumInf P hinf k1 = enumInf P hinf k2 -> k1 = k2) /\
      (forall m, P m -> Exists fun k => enumInf P hinf k = m) := by
  have hP : forall k, P (enumInf P hinf k) := fun k => by
    cases k with
    | zero => exact (minWitnessFrom_spec P hinf 0).2.1
    | succ j => exact (minWitnessFrom_spec P hinf (enumInf P hinf j + 1)).2.1
  have hstep : forall k, enumInf P hinf k < enumInf P hinf (k + 1) := fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (minWitnessFrom_spec P hinf (enumInf P hinf k + 1)).1
  have hmono : forall k1 k2, k1 < k2 -> enumInf P hinf k1 < enumInf P hinf k2 := fun k1 k2 hlt => by
    induction hlt with
    | refl => exact hstep k1
    | step _ ih => exact Nat.lt_trans ih (hstep _)
  have hge : forall k, k <= enumInf P hinf k := fun k => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hstep j))
  have hinj : forall k1 k2, enumInf P hinf k1 = enumInf P hinf k2 -> k1 = k2 := fun k1 k2 heq => by
    rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
    . exact False.elim (Nat.ne_of_lt (hmono k1 k2 hlt) heq)
    . rfl
    . exact False.elim (Nat.ne_of_gt (hmono k2 k1 hgt) heq)
  have hsurj : forall m, P m -> Exists fun k => enumInf P hinf k = m := fun m hm => by
    have hex := exists_min_nat (fun k => m < enumInf P hinf k)
      (Exists.intro (m + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hge (m + 1))))
    let k0 := Classical.choose hex
    have hk0_lt : m < enumInf P hinf k0 := (Classical.choose_spec hex).1
    have hk0_min := (Classical.choose_spec hex).2
    cases hk : k0 with
    | zero =>
      rw [hk] at hk0_lt
      exact False.elim ((minWitnessFrom_spec P hinf 0).2.2 m (Nat.zero_le m) hk0_lt hm)
    | succ j =>
      have hnot := hk0_min j (by show j < k0; rw [hk]; exact Nat.lt_succ_self j)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heq | hlt
      . exact Exists.intro j heq
      . rw [hk] at hk0_lt
        exact False.elim ((minWitnessFrom_spec P hinf (enumInf P hinf j + 1)).2.2 m hlt hk0_lt hm)
  exact And.intro hP (And.intro hge (And.intro hinj hsurj))

/-- The constant-zero sequence `fun _ => some zero` has sum `zero` (from `Ax.2` and `Ax.3`). -/
theorem hasSum_const_zero {K : Type} [RationallyAdditiveSemiring K] :
    HasSum K (fun _ => some SemiringStr.zero) SemiringStr.zero := by
  cases RationallyAdditiveSemiring.ax2_geom (K := K) SemiringStr.zero with
  | intro s0 hs0 =>
    have hmul := RationallyAdditiveSemiring.ax3_mul_left
      (fun n => some (powK SemiringStr.zero n)) s0 SemiringStr.zero hs0
    rw [SemiringStr.zero_mul] at hmul
    refine hasSum_congr ?_ hmul
    intro n
    simp [SemiringStr.zero_mul]

/-- Any family taking only values `none` or `some zero` has sum `zero`. -/
theorem hasSum_allZero {K : Type} [RationallyAdditiveSemiring K]
    (f : Nat -> Option K) (hz : forall n, f n = none \/ f n = some SemiringStr.zero) :
    HasSum K f SemiringStr.zero := by
  classical
  by_cases hfin : Exists fun N : Nat => forall n, N <= n -> f n = none
  . match hfin with
    | Exists.intro N hN =>
      unfold HasSum; rw [RationallyAdditiveSemiring.ax1_finite f N hN, finPrefixSum_allZero f N hz]
  . have hinf : forall N : Nat, Exists fun n => N <= n /\ (f n).isSome = true := fun N =>
      Classical.byContradiction (fun hno => hfin (Exists.intro N (fun n hn =>
        match hfn : f n with
        | none => rfl
        | some _ => False.elim (hno (Exists.intro n (And.intro hn (by simp [hfn])))))))
    let e := enumInf (fun n => (f n).isSome = true) hinf
    have he := enumInf_spec (fun n => (f n).isSome = true) hinf
    let invE : Nat -> Nat := fun m =>
      if hm : (f m).isSome = true then Classical.choose (he.2.2.2 m hm) else 0
    have hbij := sum_bijection_equiv (fun _ => some SemiringStr.zero) f e invE
      (fun i x hi => by
        injection hi with hx; subst hx
        have hact : (f (e i)).isSome = true := he.1 i
        have hfi := (hz (e i)).resolve_left (fun h => by rw [h] at hact; cases hact)
        refine And.intro hfi ?_
        dsimp only [invE]; split
        . exact he.2.2.1 _ _ (Classical.choose_spec (he.2.2.2 (e i) hact))
        . next hno => exact False.elim (hno hact))
      (fun j y hj => by
        have hact : (f j).isSome = true := by simp [hj]
        have hzero := (hz j).resolve_left (fun h => by rw [h] at hj; cases hj)
        rw [hzero] at hj; injection hj with hy
        refine And.intro (congrArg some hy) ?_
        dsimp only [invE]; split
        . exact Classical.choose_spec (he.2.2.2 j hact)
        . next hno => exact False.elim (hno hact))
    unfold HasSum; rw [<- hbij]; exact hasSum_const_zero

/-- Restrict a family to its nonzero support (`{i | f i = some x /\ x != 0}`). -/
noncomputable def suppFamily {K : Type} [SemiringStr K] (f : Nat -> Option K) : Nat -> Option K := by
  classical
  exact fun n => match f n with
    | some x => if x = SemiringStr.zero then none else some x
    | none => none

private theorem hasSum_disjoint_binary {K : Type} [RationallyAdditiveSemiring K]
    (u v fg : Nat -> Option K) {su sv : K}
    (hdisj : forall i, Not ((u i).isSome = true /\ (v i).isSome = true))
    (hcov : forall i, fg i = if (u i).isSome then u i else v i)
    (hu : HasSum K u su) (hv : HasSum K v sv) :
    HasSum K fg (SemiringStr.add su sv) := by
  classical
  let blocks : Nat -> Nat -> Option K := fun j i => if j = 0 then u i else if j = 1 then v i else none
  let activeJ : Nat -> Prop := fun j => j < 2
  let r : Nat -> Option K := fun j => if j = 0 then some su else if j = 1 then some sv else none
  have hpart : PartitionOf fg blocks activeJ := {
    inactive_none := fun j i hnot => by
      have h0 : Not (j = 0) := fun h => hnot (by omega)
      have h1 : Not (j = 1) := fun h => hnot (by omega)
      simp [blocks, h0, h1]
    none_all_none := fun i hi j => by
      have heq := hcov i; rw [hi] at heq
      cases hui : u i <;> cases hvi : v i <;> simp [hui, hvi] at heq <;>
        by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> simp [blocks, hui, hvi, hj0, hj1]
    some_unique := fun i x hi => by
      have heq := hcov i; rw [hi] at heq
      cases hui : u i with
      | some _ =>
        have hvn : v i = none := by
          cases hvi : v i with | none => rfl | some _ => exact False.elim (hdisj i (by simp [hui, hvi]))
        simp [hui] at heq
        exact Exists.intro 0 (And.intro (by omega) (And.intro (by simp [blocks, hui, heq])
          (fun j' hne => by by_cases hj1 : j' = 1 <;> simp [blocks, hne, hj1, hvn])))
      | none =>
        simp [hui] at heq
        exact Exists.intro 1 (And.intro (by omega) (And.intro (by simp [blocks, heq])
          (fun j' hne => by by_cases hj0 : j' = 0 <;> simp [blocks, hne, hj0, hui])))
    block_sub := fun j i x hblk => by
      have heq := hcov i; simp only [blocks] at hblk; split at hblk
      . simp [hblk] at heq; exact heq
      . split at hblk
        . cases hui : u i with
          | none => simp [hui, hblk] at heq; exact heq
          | some _ => exact False.elim (hdisj i (by simp [hui, hblk]))
        . cases hblk
  }
  have hr : HasSum K r (SemiringStr.add su sv) := by
    unfold HasSum
    rw [RationallyAdditiveSemiring.ax1_finite r 2 (fun n hn => by
      have h0 : Not (n = 0) := by omega
      have h1 : Not (n = 1) := by omega
      simp [r, h0, h1])]
    simp [finPrefixSum, r, SemiringStr.zero_add]
  refine RationallyAdditiveSemiring.ax4_partition_join fg blocks activeJ r _ hpart (fun j hj => ?_)
    (fun j hj => by
      have h0 : Not (j = 0) := fun h => hj (by omega)
      have h1 : Not (j = 1) := fun h => hj (by omega)
      simp [r, h0, h1]) hr
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
  . have hj0 : j = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp hlt)
    subst hj0; exact Exists.intro su (And.intro rfl (hasSum_congr (fun i => by simp [blocks]) hu))
  . exact Exists.intro sv (And.intro rfl (hasSum_congr (fun i => by simp [blocks]) hv))

/-- Support summability implies full family summability. -/
theorem lemma4_supp_to_full {K : Type} [RationallyAdditiveSemiring K]
    (f : Nat -> Option K) {s : K} (hs : HasSum K (suppFamily f) s) : HasSum K f s := by
  classical
  let zeroPart : Nat -> Option K := fun n => if f n = some SemiringStr.zero then some SemiringStr.zero else none
  have hzPart : HasSum K zeroPart SemiringStr.zero :=
    hasSum_allZero zeroPart (fun n => by simp only [zeroPart]; split <;> simp)
  have hres := hasSum_disjoint_binary (suppFamily f) zeroPart f
    (fun i hc => by
      cases hfi : f i with
      | none => simp [suppFamily, hfi] at hc
      | some x => by_cases hx : x = SemiringStr.zero <;> simp [suppFamily, zeroPart, hfi, hx] at hc)
    (fun i => by
      cases hfi : f i with
      | none => simp [suppFamily, zeroPart, hfi]
      | some x => by_cases hx : x = SemiringStr.zero <;> simp [suppFamily, zeroPart, hfi, hx])
    hs hzPart
  rw [SemiringStr.add_zero] at hres
  exact hres

/-- **Lemma 4 (Baudru et al. 2022 / Esik-Kuich 2002):**
Summability and sum value of any countable family coincide with its nonzero support. -/
theorem lemma4_support {K : Type} [RationallyAdditiveSemiring K] (f : Nat -> Option K) :
    RationallyAdditiveSemiring.sumOp f = RationallyAdditiveSemiring.sumOp (suppFamily f) := by
  classical
  have h2 : forall s, HasSum K f s -> HasSum K (suppFamily f) s := fun s hs => by
    by_cases hne : Exists fun j0 : Nat => (suppFamily f j0).isSome = true
    . match hne with
      | Exists.intro j0 hj0 =>
        cases hxj0 : suppFamily f j0 with
        | none => simp [hxj0] at hj0
        | some x0 =>
          let activeJ : Nat -> Prop := fun j => (suppFamily f j).isSome = true
          let blocks : Nat -> Nat -> Option K := fun j i =>
            if j = j0 then
              (if i = j0 then some x0 else if f i = some SemiringStr.zero then some SemiringStr.zero else none)
            else if activeJ j /\ i = j then suppFamily f j else none
          have hfj0 : f j0 = some x0 /\ Not (x0 = SemiringStr.zero) := by
            cases hfi : f j0 with
            | none => simp [suppFamily, hfi] at hxj0
            | some y =>
              simp only [suppFamily, hfi] at hxj0; split at hxj0
              . cases hxj0
              . next hnz => injection hxj0 with hy; exact And.intro (congrArg some hy) (fun h => hnz (hy.trans h))
          have hpart : PartitionOf f blocks activeJ := {
            inactive_none := fun j i hnot => by
              by_cases hjj0 : j = j0
              . subst hjj0; exact False.elim (hnot hj0)
              . simp [blocks, hjj0, hnot]
            none_all_none := fun i hi j => by
              by_cases hjj0 : j = j0
              . subst hjj0
                by_cases hij : i = j
                . subst hij; rw [hi] at hfj0; cases hfj0.1
                . simp [blocks, hij, hi]
              . by_cases hij : i = j
                . subst hij; simp [blocks, hjj0, suppFamily, hi]
                . simp [blocks, hjj0, hij]
            some_unique := fun i x hi => by
              by_cases hxz : x = SemiringStr.zero
              . have hij0 : Not (i = j0) := fun heq => by
                  subst heq; rw [hi] at hfj0; apply hfj0.2; injection hfj0.1 with h; exact h.symm.trans hxz
                refine Exists.intro j0 (And.intro hj0 (And.intro (by simp [blocks, hij0, hi, hxz]) (fun j' hne' => ?_)))
                by_cases hc : activeJ j' /\ i = j'
                . have hij' := hc.2; subst hij'; exfalso; have h := hc.1; simp [activeJ, suppFamily, hi, hxz] at h
                . simp [blocks, hne', hc]
              . refine Exists.intro i
                  (And.intro (by simp [activeJ, suppFamily, hi, hxz]) (And.intro ?_ (fun j' hne' => ?_)))
                . by_cases hij0 : i = j0
                  . subst hij0; rw [hfj0.1] at hi; injection hi with hx; simp [blocks, hx]
                  . simp [blocks, hij0, activeJ, suppFamily, hi, hxz]
                . by_cases hj'0 : j' = j0
                  . subst hj'0; simp [blocks, Ne.symm hne', hi, hxz]
                  . have hnotc : Not (activeJ j' /\ i = j') := fun h => hne' h.2.symm
                    simp [blocks, hj'0, hnotc]
            block_sub := fun j i x hblk => by
              simp only [blocks] at hblk; split at hblk
              . split at hblk
                . next heq => subst heq; injection hblk with hx; rw [<- hx, hfj0.1]
                . split at hblk
                  . next heq => injection hblk with hx; rw [<- hx, heq]
                  . cases hblk
              . split at hblk
                . next hc =>
                  rw [<- hc.2] at hblk; simp only [suppFamily] at hblk
                  cases hfi : f i with
                  | none => simp [hfi] at hblk
                  | some y =>
                    simp only [hfi] at hblk; split at hblk
                    cases hblk; injection hblk with hy; exact congrArg some hy
                . cases hblk
          }
          refine RationallyAdditiveSemiring.ax5_partition_split f blocks activeJ (suppFamily f) s hpart hs
            (fun j hj => ?_)
            (fun j hj => by
              cases hxj : suppFamily f j <;> first | rfl | exact False.elim (hj (by simp [activeJ, hxj])))
          cases hxj : suppFamily f j with
          | none => simp [activeJ, hxj] at hj
          | some x =>
            refine Exists.intro x (And.intro rfl ?_)
            by_cases hjj0 : j = j0
            . subst hjj0; rw [hxj0] at hxj; injection hxj with hx; subst hx
              apply lemma4_supp_to_full (blocks j)
              refine hasSum_congr (fun i => ?_) (hasSum_singleton j x0)
              by_cases hij : i = j
              . subst hij; simp [suppFamily, blocks, hfj0.2]
              . by_cases hfz : f i = some SemiringStr.zero <;> simp [suppFamily, blocks, hij, hfz]
            . refine hasSum_congr (fun i => ?_) (hasSum_singleton j x)
              by_cases hij : i = j <;> simp [blocks, hjj0, hij, hj, hxj]
    . have hz : forall n, f n = none \/ f n = some SemiringStr.zero := fun n => by
        cases hfn : f n with
        | none => exact Or.inl rfl
        | some y =>
          by_cases hy : y = SemiringStr.zero
          . exact Or.inr (congrArg some hy)
          . exact False.elim (hne (Exists.intro n (by simp [suppFamily, hfn, hy])))
      have hs0 : s = SemiringStr.zero := hasSum_unique hs (hasSum_allZero f hz)
      subst hs0; refine hasSum_congr (fun n => ?_) hasSum_none
      cases hz n with | inl h => simp [suppFamily, h] | inr h => simp [suppFamily, h]
  cases hsf : RationallyAdditiveSemiring.sumOp f with
  | none => cases hss : RationallyAdditiveSemiring.sumOp (suppFamily f) with
    | none => rfl
    | some s => have hf := lemma4_supp_to_full f hss; unfold HasSum at hf; rw [hsf] at hf; cases hf
  | some s => exact (h2 s hsf).symm

/-- **Lemma 4, Equation (1) (Characteristic Restriction):**
Restricting a family to indices satisfying `P` agrees with multiplying by `0`/`1`. -/
noncomputable def restrictFamily {K : Type} (f : Nat -> Option K) (P : Nat -> Prop) :
    Nat -> Option K := by
  classical
  exact fun n => if P n then f n else none

/-- Zero-masked family agreeing with `f` on `P` and `some 0` elsewhere on `dom f`. -/
noncomputable def zeroMaskFamily {K : Type} [SemiringStr K]
    (f : Nat -> Option K) (P : Nat -> Prop) : Nat -> Option K := by
  classical
  exact fun n => (f n).map (fun x => if P n then x else SemiringStr.zero)

/-- Equation (1) of Section 3: summing `f` on `P` equals summing `zeroMaskFamily f P`. -/
theorem lemma4_characteristic {K : Type} [RationallyAdditiveSemiring K]
    (f : Nat -> Option K) (P : Nat -> Prop) :
    RationallyAdditiveSemiring.sumOp (restrictFamily f P) =
      RationallyAdditiveSemiring.sumOp (zeroMaskFamily f P) := by
  classical
  rw [lemma4_support (restrictFamily f P), lemma4_support (zeroMaskFamily f P)]
  congr 1; funext n; simp only [suppFamily, restrictFamily, zeroMaskFamily]
  cases hfn : f n <;> by_cases hp : P n <;> simp [hp]

/-- Pointwise optional addition used by Lemma 5. -/
def addFamily {K : Type} [SemiringStr K] (f g : Nat -> Option K) : Nat -> Option K :=
  fun n => match f n, g n with
    | some a, some b => some (SemiringStr.add a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none

/-- **Lemma 5 (Disjoint-Support Additivity, Baudru et al. 2022):**
Summable families with disjoint supports add componentwise. -/
theorem lemma5_disjoint_sum {K : Type} [RationallyAdditiveSemiring K]
    (f g : Nat -> Option K) {sf sg : K}
    (hdisj : forall i a b, f i = some a -> g i = some b ->
      a = SemiringStr.zero \/ b = SemiringStr.zero)
    (hf : HasSum K f sf) (hg : HasSum K g sg) :
    HasSum K (addFamily f g) (SemiringStr.add sf sg) := by
  classical
  have hsf : HasSum K (suppFamily f) sf := by
    unfold HasSum at hf; unfold HasSum; rw [<- lemma4_support f]; exact hf
  have hsg : HasSum K (suppFamily g) sg := by
    unfold HasSum at hg; unfold HasSum; rw [<- lemma4_support g]; exact hg
  have hdisj_supp : forall n, Not ((suppFamily f n).isSome = true /\ (suppFamily g n).isSome = true) := fun n hc => by
    cases hfn : f n with
    | none => simp [suppFamily, hfn] at hc
    | some a => cases hgn : g n with
      | none => simp [suppFamily, hgn] at hc
      | some b => cases hdisj n a b hfn hgn with
        | inl ha0 => simp [suppFamily, hfn, ha0] at hc
        | inr hb0 => simp [suppFamily, hgn, hb0] at hc
  have hfg_supp : forall n, suppFamily (addFamily f g) n =
      if (suppFamily f n).isSome then suppFamily f n else suppFamily g n := fun n => by
    cases hfn : f n with
    | none => cases hgn : g n <;> simp [suppFamily, addFamily, hfn, hgn]
    | some a => cases hgn : g n with
      | none => simp [suppFamily, addFamily, hfn, hgn]
      | some b => cases hdisj n a b hfn hgn with
        | inl ha0 => simp [suppFamily, addFamily, hfn, hgn, ha0, SemiringStr.zero_add]
        | inr hb0 => simp [suppFamily, addFamily, hfn, hgn, hb0, SemiringStr.add_zero]
  have hsupp := hasSum_disjoint_binary (suppFamily f) (suppFamily g) (suppFamily (addFamily f g))
    hdisj_supp hfg_supp hsf hsg
  unfold HasSum at hsupp; unfold HasSum; rw [lemma4_support (addFamily f g)]; exact hsupp

/-- `pairNat` recovers `z` from `unpairSearch z k` whenever `z < triSum (k + 1)`. -/
theorem pairNat_unpairSearch {z k : Nat} (h : z < triSum (k + 1)) :
    pairNat (unpairSearch z k).1 (unpairSearch z k).2 = z := by
  induction k with
  | zero =>
    simp only [triSum] at h
    have hz : z = 0 := by omega
    subst hz
    simp [unpairSearch, pairNat, triSum]
  | succ m ih =>
    simp only [unpairSearch]
    by_cases hle : triSum (m + 1) <= z
    . simp only [hle, ite_true, pairNat]
      have htri : triSum (m + 2) = triSum (m + 1) + (m + 2) := rfl
      rw [htri] at h
      have hsum : m + 1 - (z - triSum (m + 1)) + (z - triSum (m + 1)) = m + 1 := by omega
      rw [hsum]
      omega
    . simp only [hle, ite_false]
      exact ih (Nat.lt_of_not_le hle)

/-- `pairNat` inverts `unpairNat`. -/
theorem pairNat_unpairNat (z : Nat) : pairNat (unpairNat z).1 (unpairNat z).2 = z := by
  apply pairNat_unpairSearch; have := le_triSum z; simp only [triSum]; omega

private theorem lemma6_flat_equiv {K : Type} [RationallyAdditiveSemiring K]
    (a : Nat -> Nat -> Option K) (activeI : Nat -> Prop) (rowSum : Nat -> Option K)
    (hact : forall i j x, a i j = some x -> activeI i)
    (hrow : forall i, activeI i -> Exists fun ri => rowSum i = some ri /\ HasSum K (a i) ri)
    (hrow_none : forall i, Not (activeI i) -> rowSum i = none) (s : K) :
    HasSum K rowSum s <-> HasSum K (fun k => a (unpairNat k).1 (unpairNat k).2) s := by
  classical
  let flat : Nat -> Option K := fun k => a (unpairNat k).1 (unpairNat k).2
  let rowBlocks : Nat -> Nat -> Option K := fun i k =>
    if activeI i /\ (unpairNat k).1 = i then a i (unpairNat k).2 else none
  have hpartRow : PartitionOf flat rowBlocks activeI := {
    inactive_none := fun i k hnot => by simp [rowBlocks, hnot]
    none_all_none := fun k hk i => by
      simp only [flat] at hk
      by_cases hc : activeI i /\ (unpairNat k).1 = i
      . simp only [rowBlocks, hc]; rw [<- hc.2]; exact hk
      . simp only [rowBlocks, hc, ite_false]
    some_unique := fun k x hk => by
      simp only [flat] at hk; have ha := hact _ _ _ hk
      refine Exists.intro (unpairNat k).1 (And.intro ha (And.intro (by simp [rowBlocks, ha, hk]) (fun i' hne => ?_)))
      have hnot : Not (activeI i' /\ (unpairNat k).1 = i') := fun h => hne h.2.symm
      simp only [rowBlocks, hnot, ite_false]
    block_sub := fun i k x hblk => by
      simp only [rowBlocks] at hblk; split at hblk
      . next hc => simp only [flat, hc.2]; exact hblk
      . cases hblk }
  have hrowBlk : forall i, activeI i ->
      Exists fun ri => rowSum i = some ri /\ RationallyAdditiveSemiring.sumOp (rowBlocks i) = some ri :=
    fun i hi => match hrow i hi with
    | Exists.intro ri (And.intro hri hsum) =>
      Exists.intro ri (And.intro hri (by
        have hbij := sum_bijection_equiv (a i) (rowBlocks i) (fun j => pairNat i j) (fun k => (unpairNat k).2)
          (fun j x hj => by simp [rowBlocks, hi, unpairNat_pairNat, hj])
          (fun k y hk => by
            simp only [rowBlocks] at hk; split at hk
            . next hc => exact And.intro hk (by rw [<- hc.2]; exact pairNat_unpairNat k)
            . cases hk)
        unfold HasSum at hsum; rw [<- hbij]; exact hsum))
  exact Iff.intro
    (RationallyAdditiveSemiring.ax4_partition_join flat rowBlocks activeI rowSum s hpartRow hrowBlk hrow_none)
    (fun hf => RationallyAdditiveSemiring.ax5_partition_split
      flat rowBlocks activeI rowSum s hpartRow hf hrowBlk hrow_none)

/-- **Lemma 6 (Double-Sum Permutation / Fubini, Baudru et al. 2022):**
Summing by rows agrees with summing by columns whenever all row and column sums exist. -/
theorem lemma6_double_sum {K : Type} [RationallyAdditiveSemiring K]
    (a : Nat -> Nat -> Option K) (activeI activeJ : Nat -> Prop)
    (rowSum colSum : Nat -> Option K) (s : K)
    (hact : forall i j x, a i j = some x -> activeI i /\ activeJ j)
    (hrow : forall i, activeI i -> Exists fun ri => rowSum i = some ri /\ HasSum K (a i) ri)
    (hrow_none : forall i, Not (activeI i) -> rowSum i = none)
    (hcol : forall j, activeJ j -> Exists fun cj => colSum j = some cj /\ HasSum K (fun i => a i j) cj)
    (hcol_none : forall j, Not (activeJ j) -> colSum j = none) :
    HasSum K rowSum s <-> HasSum K colSum s := by
  have h1 := lemma6_flat_equiv a activeI rowSum (fun i j x h => (hact i j x h).1) hrow hrow_none s
  have h2 := lemma6_flat_equiv (fun j i => a i j) activeJ colSum (fun j i x h => (hact i j x h).2) hcol hcol_none s
  have hswap : RationallyAdditiveSemiring.sumOp (fun k => a (unpairNat k).1 (unpairNat k).2) =
      RationallyAdditiveSemiring.sumOp (fun k => a (unpairNat k).2 (unpairNat k).1) :=
    sum_bijection_equiv _ _ (fun k => pairNat (unpairNat k).2 (unpairNat k).1)
      (fun k => pairNat (unpairNat k).2 (unpairNat k).1)
      (fun k x hk => by simp [unpairNat_pairNat, hk, pairNat_unpairNat])
      (fun k y hk => by simp [unpairNat_pairNat, hk, pairNat_unpairNat])
  exact h1.trans (by unfold HasSum; rw [hswap]; exact h2.symm)

/-! ## Section 3: Concrete Rationally Additive Semiring Instances -/

/-- Boolean semiring `(Bool, ||, &&, false, true)` as a `SemiringStr`. -/
instance : SemiringStr Bool where
  zero := false; one := true; add := Bool.or; mul := Bool.and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Extended natural numbers `N_infty = Nat U {infty}` (`Section 6` counting semiring). -/
inductive NatInfty : Type where
  | finite : Nat -> NatInfty
  | infty : NatInfty
  deriving DecidableEq

/-- Addition on `NatInfty` with `infty` absorbing. -/
def NatInfty.add : NatInfty -> NatInfty -> NatInfty
  | .finite a, .finite b => .finite (a + b)
  | _, _ => .infty

/-- Multiplication on `NatInfty` (`0` strictly absorbing `infty`). -/
def NatInfty.mul : NatInfty -> NatInfty -> NatInfty
  | .finite 0, _ => .finite 0
  | _, .finite 0 => .finite 0
  | .finite a, .finite b => .finite (a * b)
  | _, _ => .infty

/-- Ordering on `NatInfty`. -/
def NatInfty.le : NatInfty -> NatInfty -> Prop
  | .finite a, .finite b => a <= b
  | _, .infty => True
  | .infty, .finite _ => False

/-- `NatInfty` forms a `SemiringStr`. -/
private theorem NatInfty.cases3 {P : NatInfty -> Prop}
    (hz : P (.finite 0)) (hs : forall n, P (.finite (n + 1))) (hi : P .infty) :
    forall x, P x
  | .finite 0 => hz
  | .finite (n + 1) => hs n
  | .infty => hi

/-- `NatInfty` forms a `SemiringStr`. -/
instance : SemiringStr NatInfty where
  zero := .finite 0
  one := .finite 1
  add := NatInfty.add
  mul := NatInfty.mul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [NatInfty.add, Nat.add_assoc]
  zero_add a := by cases a <;> simp [NatInfty.add]
  add_zero a := by cases a <;> simp [NatInfty.add]
  add_comm a b := by cases a <;> cases b <;> simp [NatInfty.add, Nat.add_comm]
  mul_assoc a b c := by
    induction a using NatInfty.cases3 <;> induction b using NatInfty.cases3 <;>
      induction c using NatInfty.cases3 <;> simp [NatInfty.mul, Nat.mul_assoc]
  one_mul a := by cases a with | infty => rfl | finite k => cases k <;> simp [NatInfty.mul]
  mul_one a := by cases a with | infty => rfl | finite k => cases k <;> simp [NatInfty.mul]
  zero_mul _ := rfl
  mul_zero a := by cases a with | infty => rfl | finite i => cases i <;> rfl
  left_distrib a b c := by
    induction a using NatInfty.cases3 <;> induction b using NatInfty.cases3 <;>
      induction c using NatInfty.cases3 <;> simp [NatInfty.add, NatInfty.mul, Nat.mul_add]
  right_distrib a b c := by
    induction c using NatInfty.cases3 <;> induction a using NatInfty.cases3 <;>
      induction b using NatInfty.cases3 <;> simp [NatInfty.add, NatInfty.mul, Nat.add_mul]

/-- Maximum `k <= B` satisfying `P k`, defaulting to `0`. -/
def maxBoundedNat (P : Nat -> Prop) [DecidablePred P] : Nat -> Nat
  | 0 => 0
  | b + 1 => if P (b + 1) then b + 1 else maxBoundedNat P b

/-- Specification of `maxBoundedNat`: bounded by `B`, and if `P 0` and all witnesses `<= B`,
satisfies `P` and bounds every witness `<= B`. -/
theorem maxBoundedNat_spec (P : Nat -> Prop) [DecidablePred P] (B : Nat)
    (hp0 : P 0) (hbnd : forall k, P k -> k <= B) :
    P (maxBoundedNat P B) /\ (forall k, P k -> k <= maxBoundedNat P B) := by
  induction B with
  | zero =>
    simp only [maxBoundedNat]
    exact And.intro hp0 (fun k hk => hbnd k hk)
  | succ b ih =>
    simp only [maxBoundedNat]
    split
    . next hp => exact And.intro hp (fun k hk => hbnd k hk)
    . next hp =>
      apply ih
      intro k hk
      rcases Nat.lt_or_eq_of_le (hbnd k hk) with hlt | heq
      . exact Nat.lt_succ_iff.mp hlt
      . subst heq; exact False.elim (hp hk)

/-- Transitivity of `NatInfty.le`. -/
theorem NatInfty.le_trans {a b c : NatInfty} (h1 : NatInfty.le a b) (h2 : NatInfty.le b c) :
    NatInfty.le a c := by
  cases a <;> cases b <;> cases c <;> simp [NatInfty.le] at h1 <;> simp [NatInfty.le] at h2 <;>
    simp [NatInfty.le] <;> omega

/-- Monotonicity of `NatInfty.add`. -/
theorem NatInfty.add_le_add {a1 a2 b1 b2 : NatInfty}
    (ha : NatInfty.le a1 a2) (hb : NatInfty.le b1 b2) :
    NatInfty.le (NatInfty.add a1 b1) (NatInfty.add a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [NatInfty.le] at ha <;> simp [NatInfty.le] at hb <;>
    simp [NatInfty.le, NatInfty.add] <;> omega

/-! ### Generic Finite Prefix-Sum Helpers -/

private theorem finPrefixSum_const_zero {K : Type} [SemiringStr K] (M : Nat) :
    finPrefixSum (fun _ : Nat => some (SemiringStr.zero : K)) M = SemiringStr.zero := by
  induction M with | zero => rfl | succ _ ih => simp [finPrefixSum, ih, SemiringStr.zero_add]

private theorem finPrefixSum_all_none {K : Type} [SemiringStr K] (f : Nat -> Option K) (N : Nat)
    (h : forall n, f n = none) : finPrefixSum f N = SemiringStr.zero := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [finPrefixSum, h k, Option.getD_none, ih, SemiringStr.add_zero]

private theorem finPrefixSum_eq_of_tail_none {K : Type} [SemiringStr K] (f : Nat -> Option K)
    (N : Nat) (hN : forall n, N <= n -> f n = none) : forall M, N <= M -> finPrefixSum f M = finPrefixSum f N := by
  intro M hNM
  induction hNM with
  | refl => rfl
  | step h ih =>
    rename_i k
    change SemiringStr.add (finPrefixSum f k) ((f k).getD SemiringStr.zero) = finPrefixSum f N
    rw [hN k h, Option.getD_none, SemiringStr.add_zero, ih]

private theorem finPrefixSum_add_fun {K : Type} [SemiringStr K] (f g : Nat -> K) (N : Nat) :
    finPrefixSum (fun n => some (SemiringStr.add (f n) (g n))) N =
      SemiringStr.add (finPrefixSum (fun n => some (f n)) N) (finPrefixSum (fun n => some (g n)) N) := by
  induction N with
  | zero => simp [finPrefixSum, SemiringStr.zero_add]
  | succ k ih =>
    simp only [finPrefixSum, Option.getD_some, ih]
    rw [SemiringStr.add_assoc, SemiringStr.add_assoc]; congr 1
    rw [<- SemiringStr.add_assoc, SemiringStr.add_comm (finPrefixSum (fun n => some (g n)) k),
      SemiringStr.add_assoc]

private theorem finPrefixSum_some_getD {K : Type} [SemiringStr K] (f : Nat -> Option K) (M : Nat) :
    finPrefixSum (fun j => some ((f j).getD SemiringStr.zero)) M = finPrefixSum f M := by
  induction M with | zero => rfl | succ _ ih => simp [finPrefixSum, Option.getD_some, ih]

private theorem finPrefixSum_transpose {K : Type} [SemiringStr K] (g : Nat -> Nat -> Option K) (M N : Nat) :
    finPrefixSum (fun j => some (finPrefixSum (fun i => g j i) N)) M =
      finPrefixSum (fun i => some (finPrefixSum (fun j => g j i) M)) N := by
  induction N with
  | zero => exact finPrefixSum_const_zero M
  | succ k ih =>
    change finPrefixSum (fun j => some (SemiringStr.add (finPrefixSum (fun i => g j i) k)
      ((g j k).getD SemiringStr.zero))) M =
      SemiringStr.add (finPrefixSum (fun i => some (finPrefixSum (fun j => g j i) M)) k)
        (finPrefixSum (fun j => g j k) M)
    rw [finPrefixSum_add_fun, ih, finPrefixSum_some_getD]

/-- Distributing left multiplication over a finite prefix sum. -/
theorem finPrefixSum_map_mul_left {K : Type} [SemiringStr K] (f : Nat -> Option K) (beta : K) (N : Nat) :
    finPrefixSum (fun n => (f n).map (SemiringStr.mul beta)) N = SemiringStr.mul beta (finPrefixSum f N) := by
  induction N with
  | zero => simp [finPrefixSum, SemiringStr.mul_zero]
  | succ k ih => cases hfk : f k <;> simp [finPrefixSum, hfk, ih, SemiringStr.mul_zero, SemiringStr.left_distrib]

private theorem finPrefixSum_partition_col {K : Type} [SemiringStr K]
    {blocks : Nat -> Nat -> Option K} (i j0 : Nat) (x : K)
    (hb : blocks j0 i = some x) (hu : forall j', Not (j' = j0) -> blocks j' i = none) (M : Nat) :
    finPrefixSum (fun j => blocks j i) M = if j0 < M then x else SemiringStr.zero := by
  induction M with
  | zero => simp [finPrefixSum]
  | succ m ih =>
    simp only [finPrefixSum]
    by_cases hjm : j0 = m
    . subst hjm; have hnot : Not (j0 < j0) := Nat.lt_irrefl j0
      simp only [hnot, ite_false] at ih
      simp only [ih, hb, Option.getD_some, SemiringStr.zero_add, Nat.lt_succ_self, ite_true]
    . have hne : Not (m = j0) := fun h => hjm h.symm
      rw [hu m hne, Option.getD_none, SemiringStr.add_zero, ih]
      simp only [show j0 < m + 1 <-> j0 < m from by omega]

private theorem finPrefixSum_partition_cover {K : Type} [SemiringStr K]
    {f : Nat -> Option K} {blocks : Nat -> Nat -> Option K} {activeJ : Nat -> Prop}
    (hpart : PartitionOf f blocks activeJ) (N : Nat) :
    Exists fun M : Nat => forall M', M <= M' ->
      forall i, i < N -> finPrefixSum (fun j => blocks j i) M' = (f i).getD SemiringStr.zero := by
  induction N with
  | zero => exact Exists.intro 0 (fun _ _ i hi => False.elim (Nat.not_lt_zero i hi))
  | succ k ih =>
    match ih with
    | Exists.intro M0 hM0 =>
      cases hfk : f k with
      | none =>
        refine Exists.intro M0 (fun M' hMM i hi => ?_)
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        . exact hM0 M' hMM i hlt
        . rw [hfk, Option.getD_none]; exact finPrefixSum_all_none _ M' (fun j => hpart.none_all_none i hfk j)
      | some x =>
        match hpart.some_unique k x hfk with
        | Exists.intro j0 (And.intro _ (And.intro hblk hu)) =>
          refine Exists.intro (max M0 (j0 + 1)) (fun M' hMM i hi => ?_)
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          . exact hM0 M' (Nat.le_trans (Nat.le_max_left _ _) hMM) i hlt
          . have hj : j0 < M' := Nat.lt_of_lt_of_le (Nat.lt_succ_self j0) (Nat.le_trans (Nat.le_max_right _ _) hMM)
            rw [finPrefixSum_partition_col i j0 x hblk hu M', hfk, Option.getD_some]
            by_cases hc : j0 < M' <;> simp [hc] <;> exact absurd hj hc

/-! ### Shared LUB Order Infrastructure for Ordered Semirings -/

/-- Least-upper-bound order structure on a semiring `K` (`0 <= x` and `+` monotone). -/
structure LUBOrder (K : Type) [SemiringStr K] where
  le : K -> K -> Prop
  le_refl : forall a, le a a
  le_trans : forall {a b c}, le a b -> le b c -> le a c
  le_antisymm : forall {a b}, le a b -> le b a -> a = b
  zero_le : forall a, le SemiringStr.zero a
  add_le_add : forall {a1 a2 b1 b2}, le a1 a2 -> le b1 b2 ->
    le (SemiringStr.add a1 b1) (SemiringStr.add a2 b2)

/-- `s` is the least upper bound of finite prefix sums of `f` under `O`. -/
def IsLUB {K : Type} [SemiringStr K] (O : LUBOrder K) (f : Nat -> Option K) (s : K) : Prop :=
  (forall N, O.le (finPrefixSum f N) s) /\
    (forall B, (forall N, O.le (finPrefixSum f N) B) -> O.le s B)

/-- Partial sum operator returning the unique `IsLUB` when it exists. -/
noncomputable def lubSumOp {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) : Option K := by
  classical
  exact if h : Exists fun s => IsLUB O f s then some (Classical.choose h) else none

/-- Characterization of `lubSumOp O f = some s` via `IsLUB O f s`. -/
theorem lubSumOp_eq_some_iff {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) (s : K) :
    lubSumOp O f = some s <-> IsLUB O f s := by
  classical
  simp only [lubSumOp]
  constructor
  . intro h; split at h
    . next hex => injection h with hs; rw [<- hs]; exact Classical.choose_spec hex
    . cases h
  . intro h; split
    . next hex =>
      have hc := Classical.choose_spec hex
      exact congrArg some (O.le_antisymm (hc.2 s h.1) (h.2 _ hc.1))
    . next hno => exact False.elim (hno (Exists.intro s h))

/-- Monotonicity of `finPrefixSum` in prefix length under `LUBOrder`. -/
theorem lub_finPrefixSum_mono {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) {M N : Nat} (h : M <= N) :
    O.le (finPrefixSum f M) (finPrefixSum f N) := by
  have hstep : forall k, O.le (finPrefixSum f k) (finPrefixSum f (k + 1)) := fun k => by
    have h1 := O.add_le_add (O.le_refl (finPrefixSum f k))
      (O.zero_le ((f k).getD SemiringStr.zero))
    rw [SemiringStr.add_zero] at h1
    exact h1
  induction h with
  | refl => exact O.le_refl _
  | step _ ih => exact O.le_trans ih (hstep _)

/-- Pointwise comparison of finite prefix sums under `LUBOrder`. -/
theorem lub_finPrefixSum_le_of_le {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f g : Nat -> Option K) (N : Nat)
    (h : forall i, i < N -> O.le ((f i).getD SemiringStr.zero) ((g i).getD SemiringStr.zero)) :
    O.le (finPrefixSum f N) (finPrefixSum g N) := by
  induction N with
  | zero => exact O.le_refl _
  | succ k ih => exact O.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem lub_finPrefixSum_eq_of_eq {K : Type} [SemiringStr K] (g1 g2 : Nat -> Option K) (N : Nat)
    (h : forall i, i < N -> (g1 i).getD SemiringStr.zero = (g2 i).getD SemiringStr.zero) :
    finPrefixSum g1 N = finPrefixSum g2 N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [finPrefixSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem lub_ax1_finite {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) (N : Nat) (hN : forall n, N <= n -> f n = none) :
    lubSumOp O f = some (finPrefixSum f N) := by
  apply (lubSumOp_eq_some_iff O f (finPrefixSum f N)).mpr
  refine And.intro (fun M => ?_) (fun _ hB => hB N)
  by_cases hMN : N <= M
  . rw [finPrefixSum_eq_of_tail_none f N hN M hMN]; exact O.le_refl _
  . exact lub_finPrefixSum_mono O f (Nat.le_of_not_le hMN)

private theorem lub_partition_lower {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) (blocks : Nat -> Nat -> Option K) (activeJ : Nat -> Prop)
    (r : Nat -> Option K) (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB O (blocks j) rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (B : K)
    (hr : forall M, O.le (finPrefixSum r M) B) (N : Nat) : O.le (finPrefixSum f N) B := by
  classical
  match finPrefixSum_partition_cover hpart N with
  | Exists.intro M hM =>
    have heq : finPrefixSum f N = finPrefixSum (fun j => some (finPrefixSum (blocks j) N)) M := by
      rw [finPrefixSum_transpose]; symm
      exact lub_finPrefixSum_eq_of_eq _ _ N (fun i hi => by rw [hM M (Nat.le_refl M) i hi, Option.getD_some])
    rw [heq]
    apply O.le_trans (lub_finPrefixSum_le_of_le O _ r M (fun j _ => by
      simp only [Option.getD_some]
      by_cases hj : activeJ j
      . match hr_act j hj with
        | Exists.intro rj (And.intro hrm hsum) => rw [hrm, Option.getD_some]; exact hsum.1 N
      . rw [finPrefixSum_all_none (blocks j) N (fun n => hpart.inactive_none j n hj), hr_none j hj]
        exact O.le_refl _))
    exact hr M

/-- Row-bound lemma: finite sum of block prefix sums never exceeds `finPrefixSum f N`. -/
theorem lub_partition_row_bound {K : Type} [SemiringStr K] (O : LUBOrder K)
    {f : Nat -> Option K} {blocks : Nat -> Nat -> Option K} {activeJ : Nat -> Prop}
    (hpart : PartitionOf f blocks activeJ) (M N : Nat) :
    O.le (finPrefixSum (fun j => some (finPrefixSum (blocks j) N)) M) (finPrefixSum f N) := by
  rw [finPrefixSum_transpose]
  apply lub_finPrefixSum_le_of_le O _ f N (fun i _ => by
    simp only [Option.getD_some]
    cases hfi : f i with
    | none =>
      rw [finPrefixSum_all_none (fun j => blocks j i) M (fun j => hpart.none_all_none i hfi j), Option.getD_none]
      exact O.le_refl _
    | some x =>
      match hpart.some_unique i x hfi with
      | Exists.intro j0 (And.intro _ (And.intro hblk hu)) =>
        rw [finPrefixSum_partition_col i j0 x hblk hu M, Option.getD_some]
        split <;> first | exact O.le_refl _ | exact O.zero_le _)

/-- Partition upper bound when each block sum is either `<= 0`, attained finitely, or exceeds `B`. -/
theorem lub_partition_ub_attained {K : Type} [SemiringStr K] (O : LUBOrder K)
    (f : Nat -> Option K) (blocks : Nat -> Nat -> Option K) (activeJ : Nat -> Prop)
    (r : Nat -> Option K) (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB O (blocks j) rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (B : K)
    (hf : forall N, O.le (finPrefixSum f N) B)
    (hatt : forall j rj, IsLUB O (blocks j) rj ->
      O.le rj SemiringStr.zero \/ (Exists fun N => finPrefixSum (blocks j) N = rj) \/
        Exists fun N => Not (O.le (finPrefixSum (blocks j) N) B))
    (M : Nat) : O.le (finPrefixSum r M) B := by
  have hM : Exists fun N => O.le (finPrefixSum r M)
      (finPrefixSum (fun j => some (finPrefixSum (blocks j) N)) M) := by
    induction M with
    | zero => exact Exists.intro 0 (O.le_refl _)
    | succ m ih =>
      match ih with
      | Exists.intro N1 hN1 =>
        by_cases hm : activeJ m
        . match hr_act m hm with
          | Exists.intro rm (And.intro hrm hsum) =>
            match hatt m rm hsum with
            | Or.inl hzero =>
              refine Exists.intro N1 (O.add_le_add hN1 ?_)
              rw [hrm, Option.getD_some, Option.getD_some]; exact O.le_trans hzero (O.zero_le _)
            | Or.inr (Or.inl (Exists.intro N2 hN2)) =>
              refine Exists.intro (max N1 N2) (O.add_le_add ?_ ?_)
              . exact O.le_trans hN1 (lub_finPrefixSum_le_of_le O _ _ m (fun j _ => by
                  simp only [Option.getD_some]; exact lub_finPrefixSum_mono O (blocks j) (Nat.le_max_left N1 N2)))
              . rw [hrm, Option.getD_some, Option.getD_some, <- hN2]
                exact lub_finPrefixSum_mono O (blocks m) (Nat.le_max_right N1 N2)
            | Or.inr (Or.inr (Exists.intro Nb hNb)) =>
              have hcol := lub_finPrefixSum_le_of_le O (blocks m) f Nb (fun i _ => by
                cases hbi : blocks m i <;> simp [Option.getD_none, Option.getD_some]
                . exact O.zero_le _
                . rw [hpart.block_sub m i _ hbi]; exact O.le_refl _)
              exact False.elim (hNb (O.le_trans hcol (hf Nb)))
        . refine Exists.intro N1 (O.add_le_add hN1 ?_)
          rw [hr_none m hm, Option.getD_none, Option.getD_some]; exact O.zero_le _
  match hM with
  | Exists.intro N hN =>
    exact O.le_trans hN (O.le_trans (lub_partition_row_bound O hpart M N) (hf N))

/-- Build a `RationallyAdditiveSemiring` from a commutative `LUBOrder` semiring. -/
@[implicit_reducible] noncomputable def lub_mkRAS_comm {K : Type} [SemiringStr K] (O : LUBOrder K)
    (hmul_comm : forall a b : K, SemiringStr.mul a b = SemiringStr.mul b a)
    (hgeom : forall a : K, Exists fun s => IsLUB O (fun n => some (powK a n)) s)
    (hmul : forall f s beta, IsLUB O f s ->
      IsLUB O (fun n => (f n).map (SemiringStr.mul beta)) (SemiringStr.mul beta s))
    (hub : forall f blocks activeJ r, PartitionOf f blocks activeJ ->
      (forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB O (blocks j) rj) ->
      (forall j, Not (activeJ j) -> r j = none) ->
      forall B, (forall N, O.le (finPrefixSum f N) B) -> forall M, O.le (finPrefixSum r M) B) :
    RationallyAdditiveSemiring K where
  sumOp := lubSumOp O
  ax1_finite := lub_ax1_finite O
  ax2_geom a := match hgeom a with
    | Exists.intro s hs => Exists.intro s ((lubSumOp_eq_some_iff O _ s).mpr hs)
  ax3_mul_left f s beta hs := by
    rw [lubSumOp_eq_some_iff] at hs; rw [lubSumOp_eq_some_iff]; exact hmul f s beta hs
  ax3_mul_right f s beta hs := by
    have h1 := (lubSumOp_eq_some_iff O _ _).mpr (hmul f s beta ((lubSumOp_eq_some_iff O f s).mp hs))
    have h2 : (fun n => (f n).map (fun x => SemiringStr.mul x beta)) =
        (fun n => (f n).map (SemiringStr.mul beta)) := by
      funext n; cases f n with | none => rfl | some x => exact congrArg some (hmul_comm x beta)
    rw [h2, hmul_comm s beta]; exact h1
  ax4_partition_join f blocks activeJ r s hpart hr_act hr_none hrs := by
    rw [lubSumOp_eq_some_iff] at hrs; rw [lubSumOp_eq_some_iff]
    have hr' : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB O (blocks j) rj :=
      fun j hj => match hr_act j hj with
        | Exists.intro rj (And.intro h1 h2) =>
          Exists.intro rj (And.intro h1 ((lubSumOp_eq_some_iff O _ _).mp h2))
    exact And.intro (lub_partition_lower O f blocks activeJ r hpart hr' hr_none s hrs.1)
      (fun B hBN => hrs.2 B (hub f blocks activeJ r hpart hr' hr_none B hBN))
  ax5_partition_split f blocks activeJ r s hpart hf hr_act hr_none := by
    rw [lubSumOp_eq_some_iff] at hf; rw [lubSumOp_eq_some_iff]
    have hr' : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB O (blocks j) rj :=
      fun j hj => match hr_act j hj with
        | Exists.intro rj (And.intro h1 h2) =>
          Exists.intro rj (And.intro h1 ((lubSumOp_eq_some_iff O _ _).mp h2))
    exact And.intro (hub f blocks activeJ r hpart hr' hr_none s hf.1)
      (fun B hBM => hf.2 B (lub_partition_lower O f blocks activeJ r hpart hr' hr_none B hBM))

/-! ### Boolean Semiring Rational Additivity (`Section 2`) -/

private def boolOrder : LUBOrder Bool where
  le a b := a = true -> b = true
  le_refl _ h := h; le_trans h1 h2 ha := h2 (h1 ha)
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;>
      first | rfl | exact False.elim (Bool.false_ne_true (h1 rfl)) | exact False.elim (Bool.false_ne_true (h2 rfl))
  zero_le _ h := by cases h
  add_le_add {a1 a2 b1 b2} ha hb h := by cases a1 <;> cases b1 <;> simp_all [SemiringStr.add]

private theorem bool_lub_total (f : Nat -> Option Bool) : Exists fun s => IsLUB boolOrder f s := by
  classical
  by_cases h : Exists fun N => finPrefixSum f N = true
  . match h with
    | Exists.intro N0 hN0 => exact Exists.intro true (And.intro (fun _ _ => rfl) (fun _ hBN _ => hBN N0 hN0))
  . exact Exists.intro false
      (And.intro (fun N hn => False.elim (h (Exists.intro N hn))) (fun _ _ hf => False.elim (by cases hf)))

private theorem bool_mul_left_lub (f : Nat -> Option Bool) (s beta : Bool) (h : IsLUB boolOrder f s) :
    IsLUB boolOrder (fun n => (f n).map (SemiringStr.mul beta)) (SemiringStr.mul beta s) := by
  cases beta with
  | false =>
    refine And.intro (fun N hn => ?_) (fun _ _ hf => False.elim (by cases hf))
    rw [finPrefixSum_map_mul_left] at hn; cases hn
  | true =>
    have heq : (fun n => (f n).map (SemiringStr.mul true)) = f := by
      funext n; cases f n with | none => rfl | some x => simp [SemiringStr.mul]
    rw [heq]; change IsLUB boolOrder f s; exact h

/-- Boolean semiring is rationally additive (`Section 2`). -/
noncomputable
instance : RationallyAdditiveSemiring Bool :=
  lub_mkRAS_comm boolOrder (fun a b => by cases a <;> cases b <;> rfl)
    (fun a => bool_lub_total (fun n => some (powK a n))) bool_mul_left_lub
    (fun f blocks activeJ r hpart hr_act hr_none B hf M => by
      cases B with
      | true => intro _; rfl
      | false =>
        refine lub_partition_ub_attained boolOrder f blocks activeJ r hpart hr_act hr_none false hf ?_ M
        intro j rj hsum
        cases rj with
        | false => exact Or.inl (fun h => h)
        | true => exact Or.inr (Or.inr (Classical.byContradiction (fun h =>
          (fun htf : boolOrder.le true false => by cases htf rfl)
            (hsum.2 false (fun N => Classical.byContradiction (fun h' => h (Exists.intro N h'))))))))

/-! ### `NatInfty` Rational Additivity (`Section 6` Counting Semiring) -/

private def natInftyOrder : LUBOrder NatInfty where
  le := NatInfty.le
  le_refl a := by cases a <;> simp [NatInfty.le]
  le_trans := NatInfty.le_trans
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;>
      first | exact congrArg NatInfty.finite (Nat.le_antisymm h1 h2) | exact False.elim h2 | exact False.elim h1 | rfl
  zero_le a := by change NatInfty.le (.finite 0) a; cases a <;> simp [NatInfty.le]
  add_le_add := NatInfty.add_le_add

private theorem natInfty_mul_comm (a b : NatInfty) : NatInfty.mul a b = NatInfty.mul b a := by
  induction a using NatInfty.cases3 <;> induction b using NatInfty.cases3 <;> simp [NatInfty.mul, Nat.mul_comm]

private theorem NatInfty.le_infty (a : NatInfty) : NatInfty.le a .infty := by cases a <;> trivial

private theorem natInfty_mul_le_left (beta a b : NatInfty) (h : NatInfty.le a b) :
    NatInfty.le (NatInfty.mul beta a) (NatInfty.mul beta b) := by
  induction beta using NatInfty.cases3 <;> induction a using NatInfty.cases3 <;>
    induction b using NatInfty.cases3 <;>
    simp [NatInfty.le] at h <;> simp [NatInfty.mul, NatInfty.le] <;>
    first | exact True.intro | exact False.elim h | exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

private theorem natInfty_lub_attained (f : Nat -> Option NatInfty) (m : Nat)
    (h : IsLUB natInftyOrder f (.finite m)) : Exists fun N => finPrefixSum f N = .finite m := by
  cases m with
  | zero => exact Exists.intro 0 rfl
  | succ k =>
    refine Classical.byContradiction (fun hno => ?_)
    have hle := h.2 (.finite k) (fun N => by
      have hN := h.1 N
      cases hfn : finPrefixSum f N with
      | infty => rw [hfn] at hN; cases hN
      | finite j =>
        rw [hfn] at hN
        have hne : Not (j = k + 1) := fun heq => hno (Exists.intro N (by rw [hfn, heq]))
        change j <= k; change j <= k + 1 at hN; omega)
    change k + 1 <= k at hle; omega

private theorem natInfty_lub_total (f : Nat -> Option NatInfty) : Exists fun s => IsLUB natInftyOrder f s := by
  classical
  by_cases hB : Exists fun B : Nat => forall N, NatInfty.le (finPrefixSum f N) (.finite B)
  . let m := maxBoundedNat (fun k => Exists fun N => finPrefixSum f N = .finite k) (Classical.choose hB)
    have hsp := maxBoundedNat_spec (fun k => Exists fun N => finPrefixSum f N = .finite k) (Classical.choose hB)
      (Exists.intro 0 rfl) (fun k hk => match hk with
        | Exists.intro N hN => by have hle := Classical.choose_spec hB N; rw [hN] at hle; exact hle)
    refine Exists.intro (.finite m) (And.intro (fun N => ?_) (fun B hBN => ?_))
    . have hleB := Classical.choose_spec hB N
      cases hfn : finPrefixSum f N with
      | infty => rw [hfn] at hleB; cases hleB | finite k => exact hsp.2 k (Exists.intro N hfn)
    . match hsp.1 with | Exists.intro N0 hN0 => have := hBN N0; rw [hN0] at this; exact this
  . exact Exists.intro .infty (And.intro (fun _ => NatInfty.le_infty _) (fun B hBN => by
      cases B with | infty => trivial | finite b => exact False.elim (hB (Exists.intro b hBN))))

private theorem natInfty_mul_left_lub (f : Nat -> Option NatInfty) (s beta : NatInfty)
    (h : IsLUB natInftyOrder f s) :
    IsLUB natInftyOrder (fun n => (f n).map (SemiringStr.mul beta)) (NatInfty.mul beta s) := by
  have hmulN : forall N, finPrefixSum (fun n => (f n).map (SemiringStr.mul beta)) N =
      NatInfty.mul beta (finPrefixSum f N) := fun N => finPrefixSum_map_mul_left f beta N
  refine And.intro (fun N => by rw [hmulN N]; exact natInfty_mul_le_left beta _ _ (h.1 N)) (fun B hBN => ?_)
  cases B with
  | infty => exact NatInfty.le_infty _
  | finite q =>
    cases beta with
    | finite b =>
      cases b with
      | zero => exact Nat.zero_le _
      | succ b' =>
        cases s with
        | finite m =>
          match natInfty_lub_attained f m h with
          | Exists.intro N0 hN0 => have := hBN N0; rw [hmulN N0, hN0] at this; exact this
        | infty =>
          exact h.2 (.finite q) (fun N => by
            have hle := hBN N; rw [hmulN N] at hle
            cases hfn : finPrefixSum f N with
            | infty => rw [hfn] at hle; cases hle
            | finite k => cases k with
              | zero => exact Nat.zero_le _
              | succ k' =>
                rw [hfn] at hle; change (b' + 1) * (k' + 1) <= q at hle
                have h1 := Nat.mul_le_mul_right (k' + 1) (Nat.succ_pos b'); rw [Nat.one_mul] at h1
                exact Nat.le_trans h1 hle)
    | infty =>
      cases s with
      | finite m => cases m with
        | zero => exact Nat.zero_le _
        | succ m' =>
          match natInfty_lub_attained f (m' + 1) h with
          | Exists.intro N0 hN0 => have := hBN N0; rw [hmulN N0, hN0] at this; exact this
      | infty =>
        have hex : Exists fun N => Not (NatInfty.le (finPrefixSum f N) (.finite 0)) :=
          Classical.byContradiction (fun hno => h.2 (.finite 0) (fun N =>
            Classical.byContradiction (fun h' => hno (Exists.intro N h'))))
        match hex with
        | Exists.intro N0 hN0 =>
          have h0 := hBN N0; rw [hmulN N0] at h0
          cases hfn : finPrefixSum f N0 with
          | infty => rw [hfn] at h0; cases h0
          | finite k => cases k with
            | zero => exact False.elim (hN0 (by rw [hfn]; exact Nat.le_refl 0))
            | succ _ => rw [hfn] at h0; cases h0

private theorem natInfty_partition_ub (f : Nat -> Option NatInfty)
    (blocks : Nat -> Nat -> Option NatInfty) (activeJ : Nat -> Prop) (r : Nat -> Option NatInfty)
    (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB natInftyOrder (blocks j) rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (B : NatInfty)
    (hf : forall N, NatInfty.le (finPrefixSum f N) B) (M : Nat) : NatInfty.le (finPrefixSum r M) B := by
  cases B with
  | infty => exact NatInfty.le_infty _
  | finite b =>
    refine lub_partition_ub_attained natInftyOrder f blocks activeJ r hpart hr_act hr_none (.finite b) hf ?_ M
    intro j rj hsum
    cases rj with
    | finite km => exact Or.inr (Or.inl (natInfty_lub_attained (blocks j) km hsum))
    | infty =>
      exact Or.inr (Or.inr (Classical.byContradiction (fun h =>
        hsum.2 (.finite b) (fun N => Classical.byContradiction (fun h' => h (Exists.intro N h'))))))

/-- Counting semiring `NatInfty` is rationally additive (`Section 6`). -/
noncomputable
instance natInftyRAS : RationallyAdditiveSemiring NatInfty :=
  lub_mkRAS_comm natInftyOrder natInfty_mul_comm
    (fun a => natInfty_lub_total (fun n => some (powK a n)))
    natInfty_mul_left_lub natInfty_partition_ub

/-! ## Section 4: Monoids, Finite Automata, and Pre-Rationality (`Definition 1`, `Lemma 2`) -/

/-- Construct a `FinAlpha` instance on `Unit`. -/
instance : FinAlpha Unit where
  univ := [()]
  mem_univ _ := by simp
  nodup_univ := by simp

/-- Construct a `FinAlpha` instance on `Bool`. -/
instance : FinAlpha Bool where
  univ := [false, true]
  mem_univ b := by cases b <;> simp
  nodup_univ := by simp

/-- Construct a `FinAlpha` instance on `Option alpha`. -/
instance {alpha : Type} [FinAlpha alpha] : FinAlpha (Option alpha) where
  univ := none :: (FinAlpha.univ : List alpha).map some
  mem_univ x := by
    cases x with
    | none => simp
    | some a => simp [FinAlpha.mem_univ a]
  nodup_univ := List.nodup_cons.mpr (And.intro (by simp)
    (List.Pairwise.map some (fun _ _ hne heq => hne (Option.some.inj heq)) FinAlpha.nodup_univ))

/-- Cartesian product list helper for `FinAlpha (Prod alpha beta)`. -/
def prodList {alpha beta : Type} : List alpha -> List beta -> List (Prod alpha beta)
  | [], _ => []
  | a :: xs, ys => ys.map (fun b => (a, b)) ++ prodList xs ys

private theorem mem_prodList {alpha beta : Type} {xs : List alpha} {ys : List beta}
    {a : alpha} {b : beta} (ha : Membership.mem xs a) (hb : Membership.mem ys b) :
    Membership.mem (prodList xs ys) (a, b) := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [prodList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with rfl | hmem
    . exact Or.inl (Exists.intro b (And.intro hb rfl))
    . exact Or.inr (ih hmem)

private theorem fst_mem_of_mem_prodList {alpha beta : Type} {xs : List alpha} {ys : List beta}
    {x : alpha} {b : beta} (hm : Membership.mem (prodList xs ys) (x, b)) : Membership.mem xs x := by
  induction xs with
  | nil => cases hm
  | cons z zs ih =>
    simp only [prodList, List.mem_append, List.mem_map] at hm
    match hm with
    | Or.inl (Exists.intro _ (And.intro _ hpair)) => exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst hpair).symm)
    | Or.inr hm' => exact List.mem_cons.mpr (Or.inr (ih hm'))

private theorem nodup_prodList {alpha beta : Type} {xs : List alpha} {ys : List beta}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    match List.nodup_cons.mp hx with
    | And.intro hxmem hxs =>
      simp only [prodList]
      refine List.nodup_append.mpr (And.intro
        (List.Pairwise.map (fun b => (x, b)) (fun _ _ hne heq => hne (congrArg Prod.snd heq)) hy)
        (And.intro (ih hxs) (fun _ hp1 _ hp2 heq => by
          rw [List.mem_map] at hp1
          match hp1 with
          | Exists.intro _ (And.intro _ hp1eq) => subst hp1eq; subst heq; exact hxmem (fst_mem_of_mem_prodList hp2))))

/-- Construct a `FinAlpha` instance on `Prod alpha beta`. -/
instance {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] : FinAlpha (Prod alpha beta) where
  univ := prodList FinAlpha.univ FinAlpha.univ
  mem_univ p := mem_prodList (FinAlpha.mem_univ p.1) (FinAlpha.mem_univ p.2)
  nodup_univ := nodup_prodList FinAlpha.nodup_univ FinAlpha.nodup_univ

/-- Construct a `FinAlpha` instance on `Sum alpha beta`. -/
instance {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] : FinAlpha (Sum alpha beta) where
  univ := (FinAlpha.univ : List alpha).map Sum.inl ++ (FinAlpha.univ : List beta).map Sum.inr
  mem_univ x := by
    cases x with
    | inl a => simp [FinAlpha.mem_univ a]
    | inr b => simp [FinAlpha.mem_univ b]
  nodup_univ := List.nodup_append.mpr (And.intro
    (List.Pairwise.map Sum.inl (fun _ _ hne heq => hne (Sum.inl.inj heq)) FinAlpha.nodup_univ)
    (And.intro
      (List.Pairwise.map Sum.inr (fun _ _ hne heq => hne (Sum.inr.inj heq)) FinAlpha.nodup_univ)
      (fun _ hx _ hy heq => by
        rw [List.mem_map] at hx hy
        match hx, hy with
        | Exists.intro _ (And.intro _ h1), Exists.intro _ (And.intro _ h2) =>
          rw [<- h1, <- h2] at heq; cases heq)))

/-- Abstract monoid structure `(M, *, 1)` without requiring decidable equality. -/
class MonoidStr (M : Type) where
  one : M
  mul : M -> M -> M
  mul_assoc : forall a b c : M, mul (mul a b) c = mul a (mul b c)
  one_mul : forall a : M, mul one a = a
  mul_one : forall a : M, mul a one = a

/-- Monoid homomorphism preserving identity and multiplication. -/
structure MonoidMorphism (M N : Type) [MonoidStr M] [MonoidStr N] where
  toFun : M -> N
  map_one : toFun MonoidStr.one = MonoidStr.one
  map_mul : forall a b : M, toFun (MonoidStr.mul a b) = MonoidStr.mul (toFun a) (toFun b)

/-- Free monoid `(List A, ++, [])`. -/
instance (A : Type) : MonoidStr (List A) where
  one := []
  mul := List.append
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

/-- Additive natural number monoid `(Nat, +, 0)`. -/
instance : MonoidStr Nat where
  one := 0; mul := Nat.add
  mul_assoc := Nat.add_assoc; one_mul := Nat.zero_add; mul_one := Nat.add_zero

/-- Additive integer monoid `(Int, +, 0)`. -/
instance : MonoidStr Int where
  one := 0; mul := Int.add
  mul_assoc := Int.add_assoc; one_mul := Int.zero_add; mul_one := Int.add_zero

/-- Product monoid `Prod M N`. -/
instance {M N : Type} [MonoidStr M] [MonoidStr N] : MonoidStr (Prod M N) where
  one := (MonoidStr.one, MonoidStr.one); mul p q := (MonoidStr.mul p.1 q.1, MonoidStr.mul p.2 q.2)
  mul_assoc _ _ _ := Prod.ext (MonoidStr.mul_assoc _ _ _) (MonoidStr.mul_assoc _ _ _)
  one_mul _ := Prod.ext (MonoidStr.one_mul _) (MonoidStr.one_mul _)
  mul_one _ := Prod.ext (MonoidStr.mul_one _) (MonoidStr.mul_one _)

/-- Evaluate a word `List A` in a monoid `M` given letter assignment `f : A -> M`. -/
def evalWord {A M : Type} [MonoidStr M] (f : A -> M) : List A -> M
  | [] => MonoidStr.one
  | a :: w => MonoidStr.mul (f a) (evalWord f w)

/-- `evalWord` distributes over list concatenation. -/
theorem evalWord_append {A M : Type} [MonoidStr M] (f : A -> M) (u v : List A) :
    evalWord f (u ++ v) = MonoidStr.mul (evalWord f u) (evalWord f v) := by
  induction u with
  | nil => simp [evalWord, MonoidStr.one_mul]
  | cons a u ih => simp [evalWord, ih, MonoidStr.mul_assoc]

/-- Lift `f : A -> M` to a `MonoidMorphism (List A) M`. -/
def evalWordMorphism {A M : Type} [MonoidStr M] (f : A -> M) : MonoidMorphism (List A) M where
  toFun := evalWord f
  map_one := rfl
  map_mul := evalWord_append f

/-- Every monoid morphism `List A -> M` coincides with `evalWord` on singleton images. -/
theorem monoidMorphism_eq_evalWord {A M : Type} [MonoidStr M]
    (mu : MonoidMorphism (List A) M) (w : List A) :
    mu.toFun w = evalWord (fun a => mu.toFun [a]) w := by
  induction w with
  | nil => exact mu.map_one
  | cons a w ih =>
    have happ : (a :: w) = MonoidStr.mul [a] w := rfl
    rw [happ, mu.map_mul, ih]
    rfl

/-- Deterministic finite automaton over alphabet `A` with finite state space `Q`. -/
structure FinDFA (A : Type) where
  Q : Type
  [finQ : FinAlpha Q]
  [decQ : DecidableEq Q]
  start : Q
  step : Q -> A -> Q
  accept : Q -> Bool

attribute [instance] FinDFA.finQ FinDFA.decQ

/-- Run a `FinDFA` from state `q` on word `w`. -/
def FinDFA.run {A : Type} (d : FinDFA A) : d.Q -> List A -> d.Q
  | q, [] => q
  | q, a :: w => d.run (d.step q a) w

/-- `FinDFA.run` decomposes over word concatenation. -/
theorem FinDFA.run_append {A : Type} (d : FinDFA A) (q : d.Q) (u v : List A) :
    d.run q (u ++ v) = d.run (d.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (d.step q a)

/-- Acceptance predicate of a `FinDFA`. -/
def FinDFA.Accepts {A : Type} (d : FinDFA A) (w : List A) : Prop :=
  d.accept (d.run d.start w) = true

/-- Regularity of a language `List A -> Prop` via `FinDFA`. -/
def IsRegular {A : Type} (L : List A -> Prop) : Prop :=
  Exists fun d : FinDFA A => forall w : List A, L w <-> d.Accepts w

/-- Product DFA computing intersection (`&&`) or union (`||`) of two `FinDFA`s. -/
def FinDFA.prod {A : Type} (d1 d2 : FinDFA A) (comb : Bool -> Bool -> Bool) : FinDFA A where
  Q := Prod d1.Q d2.Q
  start := (d1.start, d2.start)
  step p a := (d1.step p.1 a, d2.step p.2 a)
  accept p := comb (d1.accept p.1) (d2.accept p.2)

private theorem FinDFA.prod_run {A : Type} (d1 d2 : FinDFA A) (comb : Bool -> Bool -> Bool)
    (q1 : d1.Q) (q2 : d2.Q) (w : List A) :
    (FinDFA.prod d1 d2 comb).run (q1, q2) w = (d1.run q1 w, d2.run q2 w) := by
  induction w generalizing q1 q2 with
  | nil => rfl
  | cons a w ih => exact ih (d1.step q1 a) (d2.step q2 a)

private theorem FinDFA.prod_accepts {A : Type} (d1 d2 : FinDFA A) (comb : Bool -> Bool -> Bool)
    (w : List A) :
    (FinDFA.prod d1 d2 comb).Accepts w <->
      comb (d1.accept (d1.run d1.start w)) (d2.accept (d2.run d2.start w)) = true := by
  have hst : (FinDFA.prod d1 d2 comb).start = (d1.start, d2.start) := rfl
  dsimp only [FinDFA.Accepts]
  rw [hst, FinDFA.prod_run]
  rfl

/-- Regular languages are closed under intersection. -/
theorem isRegular_inter {A : Type} {L1 L2 : List A -> Prop}
    (h1 : IsRegular L1) (h2 : IsRegular L2) : IsRegular (fun w => L1 w /\ L2 w) := by
  match h1, h2 with
  | Exists.intro d1 hd1, Exists.intro d2 hd2 =>
    refine Exists.intro (FinDFA.prod d1 d2 Bool.and) (fun w => ?_)
    rw [FinDFA.prod_accepts, Bool.and_eq_true]
    exact and_congr (hd1 w) (hd2 w)

/-- Regular languages are closed under union. -/
theorem isRegular_union {A : Type} {L1 L2 : List A -> Prop}
    (h1 : IsRegular L1) (h2 : IsRegular L2) : IsRegular (fun w => L1 w \/ L2 w) := by
  match h1, h2 with
  | Exists.intro d1 hd1, Exists.intro d2 hd2 =>
    refine Exists.intro (FinDFA.prod d1 d2 Bool.or) (fun w => ?_)
    rw [FinDFA.prod_accepts, Bool.or_eq_true]
    exact or_congr (hd1 w) (hd2 w)

/-- Complement of a `FinDFA`. -/
def FinDFA.compl {A : Type} (d : FinDFA A) : FinDFA A where
  Q := d.Q
  start := d.start
  step := d.step
  accept q := !(d.accept q)

private theorem FinDFA.compl_run {A : Type} (d : FinDFA A) (q : d.Q) (w : List A) :
    d.compl.run q w = d.run q w := by
  induction w generalizing q with | nil => rfl | cons _ _ ih => dsimp only [FinDFA.run]; exact ih _

/-- Regular languages are closed under complement. -/
theorem isRegular_compl {A : Type} {L : List A -> Prop} (h : IsRegular L) :
    IsRegular (fun w => Not (L w)) := by
  match h with
  | Exists.intro d hd =>
    refine Exists.intro d.compl (fun w => ?_)
    dsimp only [FinDFA.Accepts]
    have hst : d.compl.start = d.start := rfl
    rw [hst, FinDFA.compl_run, hd w, FinDFA.Accepts]
    dsimp only [FinDFA.compl]
    cases d.accept (d.run d.start w) <;> simp

/-- Pre-rational monoid (`Definition 1`, Baudru et al. 2022): for every finite alphabet `A`,
monoid morphism `mu : List A -> M`, and `m : M`, the preimage `mu^{-1}(m)` is regular. -/
def PreRationalMonoid (M : Type) [MonoidStr M] : Prop :=
  forall (A : Type) [FinAlpha A] [DecidableEq A] (mu : MonoidMorphism (List A) M) (m : M),
    IsRegular (fun w : List A => mu.toFun w = m)

/-- Effective pre-rationality (`Section 3`): computable DFA construction for `evalWord f w = m`. -/
structure EffectivePreRational (M : Type) [MonoidStr M] where
  dfaFor : forall {A : Type} [FinAlpha A] [DecidableEq A], (A -> M) -> M -> FinDFA A
  dfaFor_spec : forall {A : Type} [FinAlpha A] [DecidableEq A] (f : A -> M) (m : M) (w : List A),
    (dfaFor f m).Accepts w <-> evalWord f w = m

/-- Any `EffectivePreRational` monoid is `PreRationalMonoid`. -/
theorem effectivePreRational_to_preRational {M : Type} [MonoidStr M]
    (heff : EffectivePreRational M) : PreRationalMonoid M := by
  intro A _ _ mu m
  refine Exists.intro (heff.dfaFor (fun a => mu.toFun [a]) m) (fun w => ?_)
  dsimp only
  rw [monoidMorphism_eq_evalWord mu w, (heff.dfaFor_spec (fun a => mu.toFun [a]) m w).symm]

/-- Finite-prefix property (`Lemma 2`): every `m : M` has finitely many left divisors `p`. -/
def FinitePrefixes (M : Type) [MonoidStr M] : Prop :=
  forall m : M, Exists fun ps : List M =>
    forall p : M, (Exists fun p' : M => MonoidStr.mul p p' = m) -> Membership.mem ps p

/-- Computable finite-prefix witness for effective pre-rationality. -/
structure EffectivePrefixes (M : Type) [MonoidStr M] [DecidableEq M] where
  prefixesOf : M -> List M
  mem_prefixesOf : forall m p p' : M, MonoidStr.mul p p' = m -> Membership.mem (prefixesOf m) p

/-- Find the index of the first occurrence of `x` in `xs`, or `none` if absent. -/
def findListIdx? {alpha : Type} [DecidableEq alpha] : (xs : List alpha) -> alpha -> Option (Fin xs.length)
  | [], _ => none
  | a :: xs, x => if a = x then some (Fin.mk 0 (Nat.zero_lt_succ _)) else (findListIdx? xs x).map Fin.succ

private theorem findListIdx?_some {alpha : Type} [DecidableEq alpha]
    {xs : List alpha} {x : alpha} {i : Fin xs.length} (h : findListIdx? xs x = some i) :
    xs.get i = x := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    simp only [findListIdx?] at h
    split at h
    . next heq => injection h with hi; subst hi; exact heq
    . cases h' : findListIdx? xs x with
      | none => rw [h'] at h; cases h
      | some j => rw [h'] at h; injection h with hi; subst hi; exact ih h'

private theorem findListIdx?_eq_none {alpha : Type} [DecidableEq alpha]
    {xs : List alpha} {x : alpha} (h : findListIdx? xs x = none) : Not (Membership.mem xs x) := by
  induction xs with
  | nil => intro hm; cases hm
  | cons a xs ih =>
    simp only [findListIdx?] at h
    split at h
    . cases h
    . next hne =>
      cases h' : findListIdx? xs x with
      | some _ => rw [h'] at h; cases h
      | none =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | hmem
        . exact hne rfl
        . exact ih h' hmem

/-- Prefix-tracking DFA recognizing `{w | evalWord f w = m}` from prefix list `ps`. -/
def prefixDFA {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M) : FinDFA A where
  Q := Option (Fin ps.length)
  start := findListIdx? ps MonoidStr.one
  step q a := match q with | none => none | some i => findListIdx? ps (MonoidStr.mul (ps.get i) (f a))
  accept q := match q with | none => false | some i => decide (ps.get i = m)

private theorem prefixDFA_run_cons {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M) (q : Option (Fin ps.length)) (a : A) (w : List A) :
    (prefixDFA f m ps).run q (a :: w) = (prefixDFA f m ps).run ((prefixDFA f m ps).step q a) w := rfl

private theorem prefixDFA_run_none {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M) (w : List A) : (prefixDFA f m ps).run none w = none := by
  induction w with | nil => rfl | cons a w ih => rw [prefixDFA_run_cons]; exact ih

private theorem prefixDFA_sound {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M) (q : Option (Fin ps.length)) (w : List A) (j : Fin ps.length)
    (h : (prefixDFA f m ps).run q w = some j) :
    Exists fun i => q = some i /\ ps.get j = MonoidStr.mul (ps.get i) (evalWord f w) := by
  induction w generalizing q with
  | nil =>
    cases q with
    | none => cases h
    | some i => injection h with hj; subst hj; exact Exists.intro i (And.intro rfl (MonoidStr.mul_one _).symm)
  | cons a w ih =>
    cases q with
    | none => rw [prefixDFA_run_none] at h; cases h
    | some i =>
      rw [prefixDFA_run_cons] at h
      have hst : (prefixDFA f m ps).step (some i) a = findListIdx? ps (MonoidStr.mul (ps.get i) (f a)) := rfl
      rw [hst] at h
      cases hfind : findListIdx? ps (MonoidStr.mul (ps.get i) (f a)) with
      | none => rw [hfind, prefixDFA_run_none] at h; cases h
      | some i' =>
        rw [hfind] at h
        match ih (some i') h with
        | Exists.intro k (And.intro hk hmul) =>
          injection hk with hk'; subst hk'
          refine Exists.intro i (And.intro rfl ?_)
          rw [hmul, findListIdx?_some hfind, MonoidStr.mul_assoc]; rfl

private theorem prefixDFA_complete {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M)
    (hps : forall p p' : M, MonoidStr.mul p p' = m -> Membership.mem ps p)
    (w : List A) (i : Fin ps.length) (r : M)
    (hr : MonoidStr.mul (MonoidStr.mul (ps.get i) (evalWord f w)) r = m) :
    Exists fun j => (prefixDFA f m ps).run (some i) w = some j /\
      ps.get j = MonoidStr.mul (ps.get i) (evalWord f w) := by
  induction w generalizing i with
  | nil => exact Exists.intro i (And.intro rfl (MonoidStr.mul_one _).symm)
  | cons a w ih =>
    let y := MonoidStr.mul (ps.get i) (f a)
    have hpref : Membership.mem ps y :=
      hps y (MonoidStr.mul (evalWord f w) r) (by
        dsimp only [y]; rw [<- MonoidStr.mul_assoc, MonoidStr.mul_assoc (M := M) (ps.get i)]; exact hr)
    cases hfind : findListIdx? ps y with
    | none => exact False.elim (findListIdx?_eq_none hfind hpref)
    | some i' =>
      have hy : ps.get i' = y := findListIdx?_some hfind
      have hr' : MonoidStr.mul (MonoidStr.mul (ps.get i') (evalWord f w)) r = m := by
        rw [hy]; dsimp only [y]; rw [MonoidStr.mul_assoc (M := M) (ps.get i)]; exact hr
      match ih i' hr' with
      | Exists.intro j (And.intro hrun hj) =>
        refine Exists.intro j (And.intro ?_ ?_)
        . rw [prefixDFA_run_cons]; have hst : (prefixDFA f m ps).step (some i) a = some i' := hfind
          rw [hst]; exact hrun
        . rw [hj, hy]; dsimp only [y]; exact MonoidStr.mul_assoc _ _ _

/-- Correctness of `prefixDFA` whenever `ps` contains all prefixes of `m`. -/
theorem prefixDFA_accepts_iff {A M : Type} [MonoidStr M] [DecidableEq M]
    (f : A -> M) (m : M) (ps : List M)
    (hps : forall p p' : M, MonoidStr.mul p p' = m -> Membership.mem ps p)
    (w : List A) : (prefixDFA f m ps).Accepts w <-> evalWord f w = m := by
  have h1 : Membership.mem ps MonoidStr.one := hps MonoidStr.one m (MonoidStr.one_mul m)
  cases hst : findListIdx? ps MonoidStr.one with
  | none => exact False.elim (findListIdx?_eq_none hst h1)
  | some i0 =>
    have hi0 : ps.get i0 = MonoidStr.one := findListIdx?_some hst
    have hstart : (prefixDFA f m ps).start = some i0 := hst
    constructor
    . intro hacc
      dsimp only [FinDFA.Accepts] at hacc; rw [hstart] at hacc
      cases hrun : (prefixDFA f m ps).run (some i0) w with
      | none => rw [hrun] at hacc; cases hacc
      | some j =>
        rw [hrun] at hacc; have hjm : ps.get j = m := of_decide_eq_true hacc
        match prefixDFA_sound f m ps (some i0) w j hrun with
        | Exists.intro _ (And.intro hk hmul) =>
          injection hk with hk'; subst hk'; rw [<- hjm, hmul, hi0, MonoidStr.one_mul]
    . intro heval
      have hr : MonoidStr.mul (MonoidStr.mul (ps.get i0) (evalWord f w)) MonoidStr.one = m := by
        rw [hi0, MonoidStr.one_mul, MonoidStr.mul_one, heval]
      match prefixDFA_complete f m ps hps w i0 MonoidStr.one hr with
      | Exists.intro j (And.intro hrun hj) =>
        dsimp only [FinDFA.Accepts]; rw [hstart, hrun]; exact decide_eq_true (by rw [hj, hi0, MonoidStr.one_mul, heval])

/-- **Effective Lemma 2:** computable finite prefixes yield `EffectivePreRational`. -/
def lemma2_effectivePrefixes_effectivePreRational {M : Type} [MonoidStr M] [DecidableEq M]
    (hep : EffectivePrefixes M) : EffectivePreRational M where
  dfaFor f m := prefixDFA f m (hep.prefixesOf m)
  dfaFor_spec f m w := prefixDFA_accepts_iff f m (hep.prefixesOf m) (hep.mem_prefixesOf m) w

/-- **Lemma 2 (Baudru et al. 2022):** Every monoid with finite prefixes is pre-rational. -/
theorem lemma2_finitePrefixes_preRational {M : Type} [MonoidStr M]
    (hfp : FinitePrefixes M) : PreRationalMonoid M := by
  classical
  intro A _ _ mu m
  match hfp m with
  | Exists.intro ps hps =>
    refine Exists.intro (prefixDFA (fun a => mu.toFun [a]) m ps) (fun w => ?_)
    dsimp only; rw [monoidMorphism_eq_evalWord mu w]
    exact (prefixDFA_accepts_iff _ m ps (fun p p' h => hps p (Exists.intro p' h)) w).symm

/-- Enumerate all prefixes of a list `w`. -/
def listPrefixes {A : Type} : List A -> List (List A)
  | [] => [[]]
  | a :: w => [] :: (listPrefixes w).map (fun x => a :: x)

private theorem mem_listPrefixes_of_append {A : Type} (p p' : List A) :
    Membership.mem (listPrefixes (p ++ p')) p := by
  induction p with
  | nil => cases p' <;> simp [listPrefixes]
  | cons a p ih =>
    simp only [List.cons_append, listPrefixes, List.mem_cons, List.mem_map]
    exact Or.inr (Exists.intro p (And.intro ih rfl))

/-- Free monoid `(List A, ++, [])` is effectively pre-rational (`Section 2`). -/
def freeMonoid_effectivePreRational (A : Type) [DecidableEq A] : EffectivePreRational (List A) :=
  lemma2_effectivePrefixes_effectivePreRational
    { prefixesOf := listPrefixes, mem_prefixesOf := fun _ p p' h => by subst h; exact mem_listPrefixes_of_append p p' }

/-- Natural number monoid `(Nat, +, 0)` is effectively pre-rational (`Section 2`). -/
def nat_effectivePreRational : EffectivePreRational Nat :=
  lemma2_effectivePrefixes_effectivePreRational
    { prefixesOf := fun m => List.range (m + 1)
      mem_prefixesOf := fun m p p' h => List.mem_range.mpr (by change p + p' = m at h; omega) }

/-- Additive monoid `(NatInfty, +, 0)`. -/
instance : MonoidStr NatInfty where
  one := .finite 0
  mul := NatInfty.add
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [NatInfty.add, Nat.add_assoc]
  one_mul a := by cases a <;> simp [NatInfty.add]
  mul_one a := by cases a <;> simp [NatInfty.add]

private def maxNatInfty : List NatInfty -> Nat
  | [] => 0
  | .finite k :: xs => max k (maxNatInfty xs)
  | .infty :: xs => maxNatInfty xs

private theorem le_maxNatInfty {xs : List NatInfty} {k : Nat}
    (h : Membership.mem xs (.finite k)) : k <= maxNatInfty xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    . exact Nat.le_max_left _ _
    . cases x <;> first | exact Nat.le_trans (ih hm) (Nat.le_max_right _ _) | exact ih hm

/-- `NatInfty` lacks finite prefixes (`infty` has every `.finite k` as a prefix). -/
theorem natInfty_not_finitePrefixes : Not (FinitePrefixes NatInfty) := fun hfp => by
  match hfp .infty with
  | Exists.intro ps hps =>
    have hmem := hps (.finite (maxNatInfty ps + 1)) (Exists.intro .infty rfl)
    have hle := le_maxNatInfty hmem; omega

/-- `(NatInfty, +, 0)` is nonetheless pre-rational (`Section 2`). -/
theorem natInfty_preRational : PreRationalMonoid NatInfty := by
  intro A _ _ mu m
  cases m with
  | finite k =>
    let ps := (List.range (k + 1)).map NatInfty.finite
    refine Exists.intro (prefixDFA (fun a => mu.toFun [a]) (.finite k) ps) (fun w => ?_)
    dsimp only; rw [monoidMorphism_eq_evalWord mu w]
    refine (prefixDFA_accepts_iff _ (.finite k) ps (fun p p' h => ?_) w).symm
    cases p with
    | infty => cases p' <;> cases h
    | finite a =>
      have hle : a <= k := by cases p' with | infty => cases h | finite b => injection h with heq; omega
      exact List.mem_map.mpr (Exists.intro a (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le hle)) rfl))
  | infty =>
    let d : FinDFA A :=
      { Q := Bool, start := false, step := fun q a => q || decide (mu.toFun [a] = .infty), accept := id }
    refine Exists.intro d (fun w => ?_); dsimp only; rw [monoidMorphism_eq_evalWord mu w]
    suffices h :
        forall q : Bool, (evalWord (fun a => mu.toFun [a]) w = .infty \/ q = true) <-> d.accept (d.run q w) = true by
      simpa [FinDFA.Accepts, d] using h false
    induction w with
    | nil => intro q; cases q <;> simp [evalWord, MonoidStr.one, d, FinDFA.run]
    | cons a w ih =>
      intro q
      change (NatInfty.add (mu.toFun [a]) (evalWord (fun x => mu.toFun [x]) w) = .infty \/ q = true) <->
        d.accept (d.run (q || decide (mu.toFun [a] = .infty)) w) = true
      rw [<- ih (q || decide (mu.toFun [a] = .infty))]
      cases mu.toFun [a] <;> cases evalWord (fun x => mu.toFun [x]) w <;> cases q <;> simp [NatInfty.add]

private theorem mem_eraseFirst_of_mem_of_ne {alpha : Type} [DecidableEq alpha]
    {x y : alpha} {xs : List alpha} (hy : Membership.mem xs y) (hne : Not (y = x)) :
    Membership.mem (PNP.OlkhovskyO21LinConjGrammarCore.eraseFirst x xs) y := by
  induction xs with
  | nil => cases hy
  | cons a xs ih =>
    simp only [PNP.OlkhovskyO21LinConjGrammarCore.eraseFirst]
    split
    . next heq => exact (List.mem_cons.mp hy).resolve_left (fun h => hne (h.trans heq))
    . rcases List.mem_cons.mp hy with rfl | hm
      . exact List.mem_cons.mpr (Or.inl rfl)
      . exact List.mem_cons.mpr (Or.inr (ih hm))

private theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha]
    {xs ys : List alpha} (hn : xs.Nodup) (hsub : forall x, Membership.mem xs x -> Membership.mem ys x) :
    xs.length <= ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    match List.nodup_cons.mp hn with
    | And.intro hamem hxs =>
      have hlen := PNP.OlkhovskyO21LinConjGrammarCore.length_eraseFirst_of_mem
        (hsub a (List.mem_cons.mpr (Or.inl rfl)))
      have hle := ih hxs (fun x hx =>
        mem_eraseFirst_of_mem_of_ne (hsub x (List.mem_cons.mpr (Or.inr hx)))
          (fun heq => hamem (by subst heq; exact hx)))
      simp only [List.length_cons]; omega

private theorem not_nodup_range_map_exists {Q : Type} (g : Nat -> Q) (n : Nat)
    (h : Not ((List.range n).map g).Nodup) : Exists fun i => Exists fun j => i < j /\ g i = g j := by
  induction n with
  | zero => exact False.elim (h List.nodup_nil)
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append] at h
    by_cases h1 : ((List.range k).map g).Nodup
    . refine Classical.byContradiction (fun hno => h (And.intro h1 (And.intro (by simp) (fun x hx y hy heq => ?_))))
      match List.mem_map.mp hx with
      | Exists.intro i (And.intro hi hx') =>
        subst hx'; simp only [List.mem_map, List.mem_singleton] at hy
        match hy with
        | Exists.intro _ (And.intro rfl heq2) =>
          exact hno (Exists.intro i (Exists.intro k (And.intro (List.mem_range.mp hi) (heq.trans heq2.symm))))
    . exact ih h1

private theorem evalWord_int_rep (b : Bool) (k : Nat) :
    evalWord (fun c : Bool => if c then (1 : Int) else (-1 : Int)) (List.replicate k b) =
      if b then (k : Int) else -(k : Int) := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih => cases b <;> simp [List.replicate_succ, evalWord, ih, MonoidStr.mul] <;> omega

/-- `(Int, +, 0)` is NOT pre-rational (`Section 2`, via Myhill-Nerode pumping on `{a, a^{-1}}*`). -/
theorem int_not_preRational : Not (PreRationalMonoid Int) := fun hpr => by
  let f : Bool -> Int := fun b => if b then 1 else -1
  match hpr Bool (evalWordMorphism f) 0 with
  | Exists.intro d hd =>
    let g : Nat -> d.Q := fun k => d.run d.start (List.replicate k true)
    have hnot : Not ((List.range ((FinAlpha.univ : List d.Q).length + 1)).map g).Nodup := fun hnd => by
      have hle := nodup_length_le_of_subset hnd (fun q _ => FinAlpha.mem_univ q); simp at hle; omega
    match not_nodup_range_map_exists g _ hnot with
    | Exists.intro i (Exists.intro j (And.intro hij heq)) =>
      have hrun : d.run d.start (List.replicate i true ++ List.replicate i false) =
          d.run d.start (List.replicate j true ++ List.replicate i false) := by
        rw [FinDFA.run_append, FinDFA.run_append]; exact congrArg (fun q => d.run q _) heq
      have hacc1 : d.Accepts (List.replicate i true ++ List.replicate i false) := (hd _).mp (by
        change evalWord f (List.replicate i true ++ List.replicate i false) = 0
        rw [evalWord_append, evalWord_int_rep, evalWord_int_rep]; change (i : Int) + -(i : Int) = 0; omega)
      have hacc2 : d.Accepts (List.replicate j true ++ List.replicate i false) := by
        change d.accept (d.run d.start (List.replicate j true ++ List.replicate i false)) = true
        rw [<- hrun]; exact hacc1
      have heval2 := (hd _).mpr hacc2
      change evalWord f (List.replicate j true ++ List.replicate i false) = 0 at heval2
      rw [evalWord_append, evalWord_int_rep, evalWord_int_rep] at heval2
      change (j : Int) + -(i : Int) = 0 at heval2; omega


