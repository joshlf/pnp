/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.Bryant86OBDDCore

/-!
# Čepek–Chromý (IJCAI 2020) Switch-List Core, KCM Languages, & Propositions 3–4

This module establishes the foundational definitions, representation bijections, Knowledge
Compilation Map (KCM) language instances, and first two succinctness theorems of Ondřej Čepek
and Miloš Chromý, *"Switch-List Representations in a Knowledge Compilation Map"*, *IJCAI-20*,
pp. 1651–1657, `doi:10.24963/ijcai.2020/229`:

1. **Binary Vector–Integer Encoding (`Section 1`):**
   - Exact big-endian bijection between `Fin n → Bool` and `[0, 2 ^ n - 1]` via `bitsToNat` /
     `natToBits`, lifted to an arbitrary variable permutation `π : Equiv.Perm (Fin n)` via
     `vecToNat` / `natToVec`, together with exact block-triple `(ℓ, b, q)` decomposition lemmas.
2. **Switch-List (`SLR`) and Interval (`IR`) Representations (`Section 2`):**
   - Formalizes `SwitchListRep n` (`Definition 1`), `IntervalRep n`, canonical validity
     invariants, discrete intermediate-value switch lemmas, same-order SLR canonicity, and the
     exact linear-time two-sided bijection `slrToIR` / `irToSLR` with sharp cardinality bounds.
3. **KCM Languages in `DM02.CompilationLanguage` (`Section 3`):**
   - Instantiates `slLang` (`SL`), `modsLang` (`MODS`), `negModsLang` (`¬MODS`), `piLang` (`PI`),
     `ipLang` (`IP`), and explicitly fixed-order `obddFixedOrderLang ord` (`OBDD_<`, distinct
     from free-order `DM02.obddLang`), plus De Morgan duality between `PI` and `IP`.
4. **Inline Dyadic Interval-to-DNF Compiler & `Proposition 3` (`Section 4`):**
   - Constructs a self-contained dyadic subcube compiler `dyadicIntervalDNF` achieving at most
     `max (2 * n - 2) 1` terms per interval (term width `≤ n`), proves `CNF <_s SL` and
     `DNF <_s SL` (`Proposition 3`), and proves the exact refutation of the published `2 * n - 4`
     DNF term bound on `[1, 6]` at `n = 3` (every valid DNF requires `≥ 3` terms).
5. **`Proposition 4` (`Section 5`):**
   - Proves `SL <_s MODS` and `SL <_s ¬MODS` via the `≤ 2 · |models|` switch bound and the
     `1`-switch disjunction `⋁_{i < n} x_i` (`2 ^ n - 1` models) and its negation.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CepekChromy20SwitchListCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore

/-! ## Section 1: Big-Endian Bit-Vector Bijection & Block Decomposition -/

/-- Big-endian natural number value of a bit-vector `b : Fin n → Bool` (`b 0` is MSB). -/
def bitsToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | m + 1, b => (if b 0 then 2 ^ m else 0) + bitsToNat (fun k : Fin m => b k.succ)

/-- Big-endian `n`-bit binary representation of a natural number `m`. -/
def natToBits (n : Nat) (m : Nat) (k : Fin n) : Bool :=
  (m / 2 ^ (n - 1 - k.val)) % 2 == 1

/-- Every `n`-bit vector encodes to a natural number strictly less than `2 ^ n`. -/
theorem bitsToNat_lt : {n : Nat} → (b : Fin n → Bool) → bitsToNat b < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | m + 1, b => by
    have ih := bitsToNat_lt (fun k : Fin m => b k.succ)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [bitsToNat]; cases b 0 <;> simp <;> omega

/-- Shifting `natToBits (m + 1) x` by one index reads `natToBits m (x % 2 ^ m)`. -/
theorem natToBits_succ (m x : Nat) (k : Fin m) :
    natToBits (m + 1) x k.succ = natToBits m (x % 2 ^ m) k := by
  unfold natToBits
  have hsub : m + 1 - 1 - k.succ.val = m - 1 - k.val := by simp [Fin.val_succ]; omega
  rw [hsub]; set r := m - 1 - k.val
  rcases Nat.pow_dvd_pow 2 (show r + 1 ≤ m by omega) with ⟨q, hq⟩
  have hrpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hmod : x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
  have h2 : 2 ^ m = 2 ^ r * (2 * q) := by rw [hq, Nat.pow_succ]; ring
  have hx : x = x % 2 ^ m + 2 ^ r * (2 * q * (x / 2 ^ m)) := by
    have : 2 ^ m * (x / 2 ^ m) = 2 ^ r * (2 * q * (x / 2 ^ m)) := by rw [h2]; ring
    omega
  have hstep : x / 2 ^ r = (x % 2 ^ m) / 2 ^ r + 2 * (q * (x / 2 ^ m)) := by
    conv_lhs => rw [hx]
    rw [Nat.add_mul_div_left _ _ hrpos]; ring
  rw [hstep, Nat.add_mul_mod_self_left]

/-- `bitsToNat` is a left inverse to `natToBits n` on `[0, 2 ^ n)`. -/
theorem bitsToNat_natToBits : {n : Nat} → ∀ {x : Nat}, x < 2 ^ n → bitsToNat (natToBits n x) = x
  | 0, x, hx => by simp [bitsToNat]; omega
  | m + 1, x, hx => by
    simp only [bitsToNat]
    have htail : (fun k : Fin m => natToBits (m + 1) x k.succ) = natToBits m (x % 2 ^ m) :=
      funext (natToBits_succ m x)
    rw [htail, bitsToNat_natToBits (Nat.mod_lt x (Nat.two_pow_pos m))]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hbit : natToBits (m + 1) x 0 = decide (2 ^ m ≤ x) := by
      unfold natToBits
      rw [show m + 1 - 1 - (0 : Fin (m + 1)).val = m by simp]
      by_cases hle : 2 ^ m ≤ x
      · have hq : x / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simp; exact hle) (by omega)
        simp [hq, hle]
      · simp [Nat.div_eq_of_lt (by omega : x < 2 ^ m), hle]
    rw [hbit]
    by_cases hle : 2 ^ m ≤ x
    · have hq : x / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simp; exact hle) (by omega)
      have hdm := Nat.div_add_mod x (2 ^ m); rw [hq] at hdm
      simp [hle]; omega
    · simp [hle, Nat.mod_eq_of_lt (by omega : x < 2 ^ m)]

/-- `natToBits n` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat : {n : Nat} → (b : Fin n → Bool) → natToBits n (bitsToNat b) = b
  | 0, b => funext fun k => Fin.elim0 k
  | m + 1, b => by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · unfold natToBits
      rw [show m + 1 - 1 - (0 : Fin (m + 1)).val = m by simp]; simp only [bitsToNat]
      have hlt := bitsToNat_lt (fun i : Fin m => b i.succ)
      cases b 0
      · simp [Nat.div_eq_of_lt hlt]
      · have hq : (2 ^ m + bitsToNat (fun i : Fin m => b i.succ)) / 2 ^ m = 1 :=
          Nat.div_eq_of_lt_le (by simp) (by omega)
        simp [hq]
    · rw [natToBits_succ]; simp only [bitsToNat]
      have hlt := bitsToNat_lt (fun i : Fin m => b i.succ)
      have hmod : ((if b 0 then 2 ^ m else 0) + bitsToNat (fun i : Fin m => b i.succ)) % 2 ^ m =
          bitsToNat (fun i : Fin m => b i.succ) := by
        cases b 0
        · simp [Nat.mod_eq_of_lt hlt]
        · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      rw [hmod]; exact congrFun (natToBits_bitsToNat (fun i : Fin m => b i.succ)) j

/-- `bitsToNat` is injective. -/
theorem bitsToNat_injective {n : Nat} : Function.Injective (@bitsToNat n) := fun b₁ b₂ h => by
  have := congrArg (natToBits n) h; rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this

/-- Encodes assignment `x : Fin n → Bool` as a natural number under variable ordering `π`. -/
def vecToNat {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Nat :=
  bitsToNat (fun k : Fin n => x (π k))

/-- Decodes natural number `m` as an assignment `Fin n → Bool` under variable ordering `π`. -/
def natToVec {n : Nat} (π : Equiv.Perm (Fin n)) (m : Nat) : Fin n → Bool :=
  fun v => natToBits n m (π.symm v)

/-- `vecToNat π x` lies strictly below `2 ^ n`. -/
theorem vecToNat_lt {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    vecToNat π x < 2 ^ n := bitsToNat_lt _

/-- `vecToNat π` is a left inverse to `natToVec π` on `[0, 2 ^ n)`. -/
theorem vecToNat_natToVec {n : Nat} (π : Equiv.Perm (Fin n)) {m : Nat} (hm : m < 2 ^ n) :
    vecToNat π (natToVec π m) = m := by
  unfold vecToNat natToVec; simp only [Equiv.symm_apply_apply]; exact bitsToNat_natToBits hm

/-- `natToVec π` is a left inverse to `vecToNat π`. -/
theorem natToVec_vecToNat {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    natToVec π (vecToNat π x) = x := funext fun v => by
  unfold natToVec vecToNat
  simpa using congrFun (natToBits_bitsToNat (fun k : Fin n => x (π k))) (π.symm v)

/-- `vecToNat π` is injective. -/
theorem vecToNat_injective {n : Nat} (π : Equiv.Perm (Fin n)) : Function.Injective (vecToNat π) :=
  fun x y h => by have := congrArg (natToVec π) h; rwa [natToVec_vecToNat, natToVec_vecToNat] at this

/-- Equivalence between Boolean assignments `Fin n → Bool` and `Fin (2 ^ n)` under ordering `π`. -/
def vecEquivFin {n : Nat} (π : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨vecToNat π x, vecToNat_lt π x⟩
  invFun m := natToVec π m.val
  left_inv x := natToVec_vecToNat π x
  right_inv m := Fin.ext (vecToNat_natToVec π m.isLt)

/-- Packs a block triple `(ℓ, bit, q)` with suffix width `s` into a binary index. -/
def packTriple (s ℓ : Nat) (bit : Bool) (q : Nat) : Nat :=
  (2 * ℓ + if bit then 1 else 0) * 2 ^ s + q

/-- Packs a block pair `(ℓ, q)` with suffix width `s` into a binary index. -/
def packPair (s ℓ q : Nat) : Nat :=
  ℓ * 2 ^ s + q

/-! ## Section 2: Switch-List Representations (`SLR`), Interval Representations (`IR`), & Bijection -/

/-- Evaluates a switch-list `(f0, sw)` at binary index `m`: starts at `f0` and toggles once for
each switch `w ∈ sw` with `w ≤ m`. -/
def evalAtIdx (f0 : Bool) (sw : List Nat) (m : Nat) : Bool :=
  sw.foldl (fun acc w => if w ≤ m then !acc else acc) f0

/-- `evalAtIdx` commutes with initial-bit negation. -/
theorem evalAtIdx_not (f0 : Bool) (sw : List Nat) (m : Nat) :
    evalAtIdx (!f0) sw m = !evalAtIdx f0 sw m := by
  induction sw generalizing f0 with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalAtIdx, List.foldl_cons]
    by_cases hw : w ≤ m <;> simp only [hw, ↓reduceIte] <;> exact ih _

/-- Appending two switch lists composes `evalAtIdx`. -/
theorem evalAtIdx_append (f0 : Bool) (sw₁ sw₂ : List Nat) (m : Nat) :
    evalAtIdx f0 (sw₁ ++ sw₂) m = evalAtIdx (evalAtIdx f0 sw₁ m) sw₂ m := by
  simp [evalAtIdx, List.foldl_append]

/-- If every `w ∈ sw` satisfies `m < w`, `evalAtIdx f0 sw m = f0`. -/
theorem evalAtIdx_eq_of_all_gt (f0 : Bool) (sw : List Nat) (m : Nat)
    (hgt : ∀ w ∈ sw, m < w) : evalAtIdx f0 sw m = f0 := by
  induction sw generalizing f0 with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalAtIdx, List.foldl_cons, Nat.not_le.2 (hgt w List.mem_cons_self), ↓reduceIte]
    exact ih f0 (fun u hu => hgt u (List.mem_cons_of_mem w hu))

/-- If no switch `w ∈ sw` lies in `(a, b]`, then `evalAtIdx f0 sw a = evalAtIdx f0 sw b`. -/
theorem evalAtIdx_eq_of_no_switch (f0 : Bool) (sw : List Nat) {a b : Nat} (hab : a ≤ b)
    (hno : ∀ w ∈ sw, ¬ (a < w ∧ w ≤ b)) : evalAtIdx f0 sw a = evalAtIdx f0 sw b := by
  induction sw generalizing f0 with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalAtIdx, List.foldl_cons]
    have hw := hno w List.mem_cons_self
    have hiff : (w ≤ a) ↔ (w ≤ b) := ⟨fun h => Nat.le_trans h hab, fun h => by omega⟩
    by_cases hwa : w ≤ a
    · simp only [hwa, hiff.1 hwa, ↓reduceIte]
      exact ih (!f0) (fun u hu => hno u (List.mem_cons_of_mem w hu))
    · simp only [hwa, show ¬ w ≤ b from fun h => hwa (hiff.2 h), ↓reduceIte]
      exact ih f0 (fun u hu => hno u (List.mem_cons_of_mem w hu))

/-- Discrete intermediate-value lemma: if `evalAtIdx f0 sw a ≠ evalAtIdx f0 sw b` with `a ≤ b`,
then some switch `w ∈ sw` satisfies `a < w ∧ w ≤ b`. -/
theorem exists_switch_of_evalAtIdx_ne {f0 : Bool} {sw : List Nat} {a b : Nat} (hab : a ≤ b)
    (hne : evalAtIdx f0 sw a ≠ evalAtIdx f0 sw b) : ∃ w ∈ sw, a < w ∧ w ≤ b := by
  by_contra hall
  exact hne (evalAtIdx_eq_of_no_switch f0 sw hab (fun w hw h => hall ⟨w, hw, h⟩))

/-- For strictly sorted `sw`, an index `m ≥ 1` belongs to `sw` iff `evalAtIdx` flips at `m`. -/
theorem mem_switches_iff_evalAtIdx_ne {f0 : Bool} {sw : List Nat}
    (hpair : sw.Pairwise (· < ·)) {m : Nat} (hm : 1 ≤ m) :
    m ∈ sw ↔ evalAtIdx f0 sw (m - 1) ≠ evalAtIdx f0 sw m := by
  induction sw generalizing f0 with
  | nil => simp [evalAtIdx]
  | cons w rest ih =>
    rcases List.pairwise_cons.1 hpair with ⟨hlt, hpair_rest⟩
    simp only [evalAtIdx, List.foldl_cons]
    by_cases hwm : w = m
    · rcases hwm with rfl
      simp only [show ¬ w ≤ w - 1 by omega, Nat.le_refl w, ↓reduceIte, List.mem_cons, true_or,
        true_iff]
      change evalAtIdx f0 rest (w - 1) ≠ evalAtIdx (!f0) rest w
      rw [evalAtIdx_eq_of_all_gt f0 rest (w - 1) (fun u hu => by have := hlt u hu; omega),
          evalAtIdx_eq_of_all_gt (!f0) rest w hlt]
      cases f0 <;> decide
    · have hiff : (w ≤ m - 1) ↔ (w ≤ m) := by omega
      by_cases hw1 : w ≤ m - 1
      · simp only [hw1, hiff.1 hw1, ↓reduceIte, List.mem_cons, Ne.symm hwm, false_or]
        exact ih hpair_rest
      · simp only [hw1, show ¬ w ≤ m from fun h => hw1 (hiff.2 h), ↓reduceIte, List.mem_cons,
          Ne.symm hwm, false_or]
        exact ih hpair_rest

/-- Two strictly increasing lists of natural numbers with the same membership are equal. -/
theorem pairwise_lt_eq_of_mem_iff : ∀ {l₁ l₂ : List Nat},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 List.mem_cons_self) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, hp1, hp2, h => by
    rcases List.pairwise_cons.1 hp1 with ⟨hx, hpxs⟩
    rcases List.pairwise_cons.1 hp2 with ⟨hy, hpys⟩
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with rfl | hxys
      · rfl
      · rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with h1 | hyxs
        · exact h1.symm
        · have := hy x hxys; have := hx y hyxs; omega
    subst hxy; congr 1
    apply pairwise_lt_eq_of_mem_iff hpxs hpys
    intro z
    exact ⟨fun hz => by
      rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem x hz)) with rfl | h'
      · exact absurd rfl (Nat.ne_of_gt (hx z hz))
      · exact h',
      fun hz => by
      rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem x hz)) with rfl | h'
      · exact absurd rfl (Nat.ne_of_gt (hy z hz))
      · exact h'⟩

/-- **Switch-List Representation (`SLR`, Definition 1 of Čepek–Chromý 2020):** a variable ordering
`order`, the value `f0 = f(0)`, and the strictly sorted list `switches` in `[1, 2^n - 1]`. -/
structure SwitchListRep (n : Nat) where
  -- Linear order of the `n` Boolean variables (`order 0` is most significant).
  order : Equiv.Perm (Fin n)
  -- Function value on the all-zero vector `0`.
  f0 : Bool
  -- Strictly increasing list of switch indices in `[1, 2^n - 1]`.
  switches : List Nat

/-- Well-formedness invariant for a `SwitchListRep n`. -/
def SwitchListRep.Valid {n : Nat} (s : SwitchListRep n) : Prop :=
  s.switches.Pairwise (· < ·) ∧ ∀ w ∈ s.switches, 1 ≤ w ∧ w < 2 ^ n

/-- Boolean function represented by a `SwitchListRep n`. -/
def evalSLR {n : Nat} (s : SwitchListRep n) (x : Fin n → Bool) : Bool :=
  evalAtIdx s.f0 s.switches (vecToNat s.order x)

/-- Syntactic size of a `SwitchListRep n`: `(1 + k) * (n + 1)`. -/
def SwitchListRep.size {n : Nat} (s : SwitchListRep n) : Nat :=
  (1 + s.switches.length) * (n + 1)

/-- Constant-time SLR negation (`¬C`): flips `f0` and preserves `switches` verbatim. -/
def negSLR {n : Nat} (s : SwitchListRep n) : SwitchListRep n :=
  ⟨s.order, !s.f0, s.switches⟩

/-- `negSLR` preserves `SwitchListRep.Valid`. -/
theorem negSLR_valid {n : Nat} {s : SwitchListRep n} (hs : s.Valid) : (negSLR s).Valid := hs

/-- `negSLR` negates the represented Boolean function. -/
theorem evalSLR_negSLR {n : Nat} (s : SwitchListRep n) (x : Fin n → Bool) :
    evalSLR (negSLR s) x = !evalSLR s x :=
  evalAtIdx_not s.f0 s.switches (vecToNat s.order x)

/-- Same-order SLR canonicity: two valid SLRs with the same order compute the same function iff
their `f0` and `switches` are identical. -/
theorem slr_canonicity {n : Nat} {s₁ s₂ : SwitchListRep n}
    (h₁ : s₁.Valid) (h₂ : s₂.Valid) (hord : s₁.order = s₂.order) :
    (∀ x, evalSLR s₁ x = evalSLR s₂ x) ↔ (s₁.f0 = s₂.f0 ∧ s₁.switches = s₂.switches) := by
  constructor
  · intro hev
    have hevIdx : ∀ m, m < 2 ^ n →
        evalAtIdx s₁.f0 s₁.switches m = evalAtIdx s₂.f0 s₂.switches m := fun m hm => by
      have h := hev (natToVec s₁.order m); unfold evalSLR at h
      rwa [← hord, vecToNat_natToVec s₁.order hm] at h
    have hf0 : s₁.f0 = s₂.f0 := by
      have h0 := hevIdx 0 (Nat.two_pow_pos n)
      rwa [evalAtIdx_eq_of_all_gt s₁.f0 s₁.switches 0 (fun w hw => (h₁.2 w hw).1),
           evalAtIdx_eq_of_all_gt s₂.f0 s₂.switches 0 (fun w hw => (h₂.2 w hw).1)] at h0
    have hsw : s₁.switches = s₂.switches := pairwise_lt_eq_of_mem_iff h₁.1 h₂.1 fun m => by
      by_cases hm : 1 ≤ m ∧ m < 2 ^ n
      · rw [mem_switches_iff_evalAtIdx_ne h₁.1 hm.1, mem_switches_iff_evalAtIdx_ne h₂.1 hm.1,
            hevIdx (m - 1) (by omega), hevIdx m hm.2]
      · exact ⟨fun h => absurd (h₁.2 m h) hm, fun h => absurd (h₂.2 m h) hm⟩
    exact ⟨hf0, hsw⟩
  · rintro ⟨hf0, hsw⟩ x; unfold evalSLR; rw [hord, hf0, hsw]

/-- Constructs the canonical `SwitchListRep n` of any Boolean function `f` under ordering `π`. -/
def fnToSLR {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : SwitchListRep n :=
  ⟨π, f (natToVec π 0), (List.range (2 ^ n)).filter fun m =>
    decide (1 ≤ m) && (f (natToVec π (m - 1)) != f (natToVec π m))⟩

/-- `fnToSLR π f` is always valid. -/
theorem fnToSLR_valid {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    (fnToSLR π f).Valid := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, fun w hw => ?_⟩
  simp only [fnToSLR, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨hw.2.1, hw.1⟩

/-- `fnToSLR π f` computes `f` on every input assignment. -/
theorem evalSLR_fnToSLR {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : evalSLR (fnToSLR π f) x = f x := by
  have hval := fnToSLR_valid π f
  suffices h : ∀ m, m < 2 ^ n → evalAtIdx (fnToSLR π f).f0 (fnToSLR π f).switches m =
      f (natToVec π m) by
    change evalAtIdx (fnToSLR π f).f0 (fnToSLR π f).switches (vecToNat π x) = f x
    rw [h (vecToNat π x) (vecToNat_lt π x), natToVec_vecToNat]
  intro m
  induction m with
  | zero => intro _; rw [evalAtIdx_eq_of_all_gt _ _ 0 (fun w hw => (hval.2 w hw).1)]; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hmem : k + 1 ∈ (fnToSLR π f).switches ↔ f (natToVec π k) ≠ f (natToVec π (k + 1)) := by
      simp [fnToSLR, hk, bne_iff_ne]
    have hsw := mem_switches_iff_evalAtIdx_ne (f0 := (fnToSLR π f).f0) hval.1 (m := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsw; rw [hprev] at hsw
    cases ha : evalAtIdx (fnToSLR π f).f0 (fnToSLR π f).switches (k + 1) <;>
    cases hb : f (natToVec π (k + 1)) <;> cases hc : f (natToVec π k) <;> simp_all

/-- **Interval Representation (`IR`):** ordered list of disjoint, non-adjacent closed intervals
`[a, b] ⊆ [0, 2^n - 1]` of models under variable ordering `order`. -/
structure IntervalRep (n : Nat) where
  -- Linear order of the `n` Boolean variables.
  order : Equiv.Perm (Fin n)
  -- Strictly separated closed intervals `[a, b]` of models.
  intervals : List (Nat × Nat)

/-- Canonical validity of an `IntervalRep n`: each `[a, b]` has `a ≤ b < 2 ^ n`, and consecutive
intervals satisfy `b₁ + 1 < a₂`. -/
def IntervalRep.Valid {n : Nat} (ir : IntervalRep n) : Prop :=
  (∀ iv ∈ ir.intervals, iv.1 ≤ iv.2 ∧ iv.2 < 2 ^ n) ∧
  ir.intervals.Pairwise (fun p q => p.2 + 1 < q.1)

/-- Evaluates a raw list of closed intervals at index `m`. -/
def evalIntervalsAt (ivs : List (Nat × Nat)) (m : Nat) : Bool :=
  ivs.any fun iv => decide (iv.1 ≤ m ∧ m ≤ iv.2)

/-- Boolean function represented by an `IntervalRep n`. -/
def evalIR {n : Nat} (ir : IntervalRep n) (x : Fin n → Bool) : Bool :=
  evalIntervalsAt ir.intervals (vecToNat ir.order x)

/-- Initial function value `f(0)` read off from a canonical interval list. -/
def irF0 : List (Nat × Nat) → Bool
  | (0, _) :: _ => true
  | _ => false

/-- Pairs a sorted list of model-run start/end switch points into closed intervals `[a, b]`. -/
def pairSwitchesToIntervals (lim : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | [a] => [(a, lim)]
  | a :: b :: rest => (a, b - 1) :: pairSwitchesToIntervals lim rest

/-- Linear-time compilation from `SwitchListRep n` to `IntervalRep n`. -/
def slrToIR {n : Nat} (s : SwitchListRep n) : IntervalRep n :=
  ⟨s.order, pairSwitchesToIntervals (2 ^ n - 1) (if s.f0 then 0 :: s.switches else s.switches)⟩

/-- Emits switch endpoints for a list of canonical non-adjacent intervals within `[0, bound)`. -/
def intervalsToSwitchesAux (bound : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a, b) :: rest =>
    (if 0 < a then [a] else []) ++ (if b + 1 < bound then [b + 1] else []) ++
      intervalsToSwitchesAux bound rest

/-- Linear-time compilation from `IntervalRep n` to `SwitchListRep n`. -/
def irToSLR {n : Nat} (ir : IntervalRep n) : SwitchListRep n :=
  ⟨ir.order, irF0 ir.intervals, intervalsToSwitchesAux (2 ^ n) ir.intervals⟩

/-- Exact length bound for `pairSwitchesToIntervals`. -/
theorem pairSwitchesToIntervals_length_le (lim : Nat) :
    ∀ pts : List Nat, (pairSwitchesToIntervals lim pts).length ≤ (pts.length + 1) / 2
  | [] => by simp [pairSwitchesToIntervals]
  | [_] => by simp [pairSwitchesToIntervals]
  | _ :: _ :: rest => by
    have ih := pairSwitchesToIntervals_length_le lim rest
    simp only [pairSwitchesToIntervals, List.length_cons]; omega

/-- `slrToIR s` has at most `s.switches.length / 2 + 1` intervals. -/
theorem slrToIR_length_le {n : Nat} (s : SwitchListRep n) :
    (slrToIR s).intervals.length ≤ s.switches.length / 2 + 1 := by
  unfold slrToIR
  cases hf : s.f0
  · have h := pairSwitchesToIntervals_length_le (2 ^ n - 1) s.switches
    simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega
  · have h := pairSwitchesToIntervals_length_le (2 ^ n - 1) (0 :: s.switches)
    simp only [hf, ↓reduceIte, List.length_cons] at h ⊢; omega

/-- Exact length bound for `intervalsToSwitchesAux`. -/
theorem intervalsToSwitchesAux_length_le (bound : Nat) :
    ∀ ivs : List (Nat × Nat), (intervalsToSwitchesAux bound ivs).length ≤ 2 * ivs.length
  | [] => by simp [intervalsToSwitchesAux]
  | (a, b) :: rest => by
    have ih := intervalsToSwitchesAux_length_le bound rest
    simp only [intervalsToSwitchesAux, List.length_append, List.length_cons]
    split <;> split <;> simp <;> omega

/-- `irToSLR ir` has at most `2 * ir.intervals.length` switches. -/
theorem irToSLR_length_le {n : Nat} (ir : IntervalRep n) :
    (irToSLR ir).switches.length ≤ 2 * ir.intervals.length :=
  intervalsToSwitchesAux_length_le (2 ^ n) ir.intervals

private theorem pairSwitchesToIntervals_gt (lim b : Nat) :
    ∀ l : List Nat, (∀ p ∈ l, b < p) → ∀ iv ∈ pairSwitchesToIntervals lim l, b < iv.1
  | [], _, _, h => by simp [pairSwitchesToIntervals] at h
  | [x], hl, iv, hiv => by
    simp only [pairSwitchesToIntervals, List.mem_singleton] at hiv; subst hiv
    exact hl x List.mem_cons_self
  | x :: y :: t, hl, iv, hiv => by
    rcases List.mem_cons.1 hiv with rfl | hrest
    · exact hl x List.mem_cons_self
    · exact pairSwitchesToIntervals_gt lim b t
        (fun p hp => hl p (List.mem_cons_of_mem x (List.mem_cons_of_mem y hp))) iv hrest

private theorem pairSwitchesToIntervals_spec (lim : Nat) :
    ∀ (pts : List Nat), pts.Pairwise (· < ·) → (∀ p ∈ pts, p ≤ lim) →
      (∀ iv ∈ pairSwitchesToIntervals lim pts, iv.1 ≤ iv.2 ∧ iv.2 ≤ lim) ∧
      (pairSwitchesToIntervals lim pts).Pairwise (fun p q => p.2 + 1 < q.1) ∧
      (∀ m, m ≤ lim → evalIntervalsAt (pairSwitchesToIntervals lim pts) m = evalAtIdx false pts m)
  | [], _, _ => ⟨by simp [pairSwitchesToIntervals], by simp [pairSwitchesToIntervals],
      fun _ _ => by simp [pairSwitchesToIntervals, evalIntervalsAt, evalAtIdx]⟩
  | [a], _, hle => by
    have ha := hle a List.mem_cons_self
    refine ⟨fun iv hiv => by simp [pairSwitchesToIntervals] at hiv; subst hiv; exact ⟨ha, Nat.le_refl _⟩,
      by simp [pairSwitchesToIntervals], fun m hm => ?_⟩
    simp only [pairSwitchesToIntervals, evalIntervalsAt, List.any_cons, List.any_nil, Bool.or_false,
      evalAtIdx, List.foldl_cons, List.foldl_nil]
    by_cases ham : a ≤ m <;> simp [ham, hm]
  | a :: b :: rest, hpair, hle => by
    rcases List.pairwise_cons.1 hpair with ⟨ha_lt, hpair1⟩
    rcases List.pairwise_cons.1 hpair1 with ⟨hb_lt, hpair_rest⟩
    have hab : a < b := ha_lt b List.mem_cons_self
    have ha_lim := hle a List.mem_cons_self
    have hb_lim := hle b (List.mem_cons_of_mem a List.mem_cons_self)
    have ih := pairSwitchesToIntervals_spec lim rest hpair_rest
      (fun p hp => hle p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp)))
    refine ⟨fun iv hiv => ?_, ?_, fun m hm => ?_⟩
    · rcases List.mem_cons.1 hiv with rfl | hrest'
      · exact ⟨by omega, by omega⟩
      · exact ih.1 iv hrest'
    · simp only [pairSwitchesToIntervals, List.pairwise_cons]
      exact ⟨fun q hq => by have := pairSwitchesToIntervals_gt lim b rest hb_lt q hq; omega, ih.2.1⟩
    · simp only [pairSwitchesToIntervals, evalIntervalsAt, List.any_cons, evalAtIdx, List.foldl_cons]
      by_cases hbm : b ≤ m
      · have hnot : ¬ (a ≤ m ∧ m ≤ b - 1) := by omega
        rw [decide_eq_false hnot, Bool.false_or]
        simp only [show a ≤ m by omega, hbm, ↓reduceIte, Bool.not_false, Bool.not_true]
        exact ih.2.2 m hm
      · have hgt : ∀ p ∈ rest, m < p := fun p hp => by have := hb_lt p hp; omega
        have hrf : evalIntervalsAt (pairSwitchesToIntervals lim rest) m = false := by
          rw [ih.2.2 m hm, evalAtIdx_eq_of_all_gt false rest m hgt]
        by_cases ham : a ≤ m
        · rw [decide_eq_true (show a ≤ m ∧ m ≤ b - 1 by omega), Bool.true_or]
          simp only [ham, hbm, ↓reduceIte, Bool.not_false]
          exact (evalAtIdx_eq_of_all_gt true rest m hgt).symm
        · rw [decide_eq_false (show ¬ (a ≤ m ∧ m ≤ b - 1) by omega), Bool.false_or]
          simp only [ham, hbm, ↓reduceIte]
          exact hrf.trans (evalAtIdx_eq_of_all_gt false rest m hgt).symm

private theorem slrToIR_pts_spec {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    let pts := if s.f0 then 0 :: s.switches else s.switches
    pts.Pairwise (· < ·) ∧ ∀ p ∈ pts, p ≤ 2 ^ n - 1 := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  cases hf : s.f0
  · exact ⟨hs.1, fun p hp => by have := (hs.2 p hp).2; omega⟩
  · refine ⟨List.pairwise_cons.2 ⟨fun w hw => (hs.2 w hw).1, hs.1⟩, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hmem
    · omega
    · have := (hs.2 p hmem).2; omega

/-- `slrToIR` preserves validity. -/
theorem slrToIR_valid {n : Nat} {s : SwitchListRep n} (hs : s.Valid) : (slrToIR s).Valid := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpts := slrToIR_pts_spec hs
  have hspec := pairSwitchesToIntervals_spec (2 ^ n - 1) _ hpts.1 hpts.2
  exact ⟨fun iv hiv => ⟨(hspec.1 iv hiv).1, by have := (hspec.1 iv hiv).2; omega⟩, hspec.2.1⟩

/-- `slrToIR` preserves exact Boolean semantics. -/
theorem evalIR_slrToIR {n : Nat} {s : SwitchListRep n} (hs : s.Valid) (x : Fin n → Bool) :
    evalIR (slrToIR s) x = evalSLR s x := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpts := slrToIR_pts_spec hs
  have hspec := pairSwitchesToIntervals_spec (2 ^ n - 1) _ hpts.1 hpts.2
  unfold evalIR evalSLR slrToIR
  rw [hspec.2.2 (vecToNat s.order x) (by have := vecToNat_lt s.order x; omega)]
  cases s.f0 <;> simp [evalAtIdx]

private theorem intervalsToSwitchesAux_spec (bound : Nat) :
    ∀ (ivs : List (Nat × Nat)),
      (∀ iv ∈ ivs, iv.1 ≤ iv.2 ∧ iv.2 < bound) →
      ivs.Pairwise (fun p q => p.2 + 1 < q.1) →
      (intervalsToSwitchesAux bound ivs).Pairwise (· < ·) ∧
      (∀ w ∈ intervalsToSwitchesAux bound ivs, 1 ≤ w ∧ w < bound) ∧
      (∀ w ∈ intervalsToSwitchesAux bound ivs, match ivs with | [] => True | (a, _) :: _ => a ≤ w) ∧
      (∀ m, m < bound → evalAtIdx (irF0 ivs) (intervalsToSwitchesAux bound ivs) m = evalIntervalsAt ivs m)
  | [], _, _ => ⟨List.Pairwise.nil, by simp [intervalsToSwitchesAux], by simp [intervalsToSwitchesAux],
      fun _ _ => by simp [intervalsToSwitchesAux, irF0, evalAtIdx, evalIntervalsAt]⟩
  | (a, b) :: rest, hbd, hpair => by
    rcases List.pairwise_cons.1 hpair with ⟨hab_rest, hpair_rest⟩
    have hab := hbd (a, b) List.mem_cons_self
    have ih := intervalsToSwitchesAux_spec bound rest
      (fun iv hiv => hbd iv (List.mem_cons_of_mem (a, b) hiv)) hpair_rest
    have hrest_gt : ∀ w ∈ intervalsToSwitchesAux bound rest, b + 1 < w := fun w hw => by
      cases rest with
      | nil => simp [intervalsToSwitchesAux] at hw
      | cons r rs =>
        have h1 := ih.2.2.1 w hw; have h2 := hab_rest r List.mem_cons_self; omega
    have hrest_f0 : irF0 rest = false := by
      cases rest with
      | nil => rfl
      | cons r rs =>
        rcases r with ⟨r1, r2⟩; have h2 := hab_rest (r1, r2) List.mem_cons_self
        cases r1 with | zero => omega | succ _ => rfl
    set head := if 0 < a then [a] else []
    set tail := if b + 1 < bound then [b + 1] else []
    have hht_pair : (head ++ tail).Pairwise (· < ·) := by
      dsimp [head, tail]; split <;> split <;> simp; omega
    have hht_lt_rest : ∀ u ∈ head ++ tail, ∀ v ∈ intervalsToSwitchesAux bound rest, u < v := by
      intro u hu v hv; have hv' := hrest_gt v hv
      dsimp [head, tail] at hu; split at hu <;> split at hu <;> simp at hu <;> omega
    refine ⟨List.pairwise_append.2 ⟨hht_pair, ih.1, hht_lt_rest⟩, ?_, ?_, fun m hm => ?_⟩
    · intro w hw; simp only [intervalsToSwitchesAux, List.mem_append] at hw
      rcases hw with (h1 | h2) | h3
      · split at h1 <;> simp at h1; omega
      · split at h2 <;> simp at h2; omega
      · exact ih.2.1 w h3
    · intro w hw; simp only [intervalsToSwitchesAux, List.mem_append] at hw
      rcases hw with (h1 | h2) | h3
      · split at h1 <;> simp at h1; omega
      · split at h2 <;> simp at h2; omega
      · have := hrest_gt w h3; omega
    · simp only [intervalsToSwitchesAux, evalIntervalsAt, List.any_cons]
      rw [evalAtIdx_append]
      have hf0_step : evalAtIdx (irF0 ((a, b) :: rest)) (head ++ tail) m =
          decide (a ≤ m ∧ m ≤ b) := by
        dsimp [head, tail]
        cases a with
        | zero =>
          simp only [irF0, Nat.lt_irrefl, ↓reduceIte, List.nil_append, Nat.zero_le, true_and]
          by_cases hb1 : b + 1 < bound
          · simp only [hb1, ↓reduceIte, evalAtIdx, List.foldl_cons, List.foldl_nil]
            by_cases hmb : m ≤ b
            · simp [show ¬ b + 1 ≤ m by omega, hmb]
            · simp [show b + 1 ≤ m by omega, hmb]
          · simp only [hb1, ↓reduceIte, evalAtIdx, List.foldl_nil, show m ≤ b by omega, decide_true]
        | succ a' =>
          simp only [irF0, Nat.succ_pos, ↓reduceIte]
          by_cases hb1 : b + 1 < bound
          · simp only [hb1, ↓reduceIte, List.cons_append, List.nil_append, evalAtIdx,
              List.foldl_cons, List.foldl_nil]
            by_cases ha1 : a' + 1 ≤ m
            · by_cases hmb : m ≤ b
              · simp [ha1, show ¬ b + 1 ≤ m by omega, hmb]
              · simp [ha1, show b + 1 ≤ m by omega, hmb]
            · simp [ha1, show ¬ b + 1 ≤ m by omega]
          · simp only [hb1, ↓reduceIte, List.append_nil, evalAtIdx, List.foldl_cons, List.foldl_nil]
            have hmb : m ≤ b := by omega
            by_cases ha1 : a' + 1 ≤ m <;> simp [ha1, hmb]
      rw [hf0_step]
      have hrest_ev := ih.2.2.2 m hm; rw [hrest_f0] at hrest_ev
      by_cases hin : a ≤ m ∧ m ≤ b
      · rw [decide_eq_true hin, Bool.true_or]
        exact evalAtIdx_eq_of_all_gt true _ m (fun w hw => by have := hrest_gt w hw; omega)
      · rw [decide_eq_false hin, Bool.false_or]; exact hrest_ev

/-- `irToSLR` preserves validity. -/
theorem irToSLR_valid {n : Nat} {ir : IntervalRep n} (hir : ir.Valid) : (irToSLR ir).Valid := by
  have h := intervalsToSwitchesAux_spec (2 ^ n) ir.intervals hir.1 hir.2; exact ⟨h.1, h.2.1⟩

/-- `irToSLR` preserves exact Boolean semantics. -/
theorem evalSLR_irToSLR {n : Nat} {ir : IntervalRep n} (hir : ir.Valid) (x : Fin n → Bool) :
    evalSLR (irToSLR ir) x = evalIR ir x :=
  (intervalsToSwitchesAux_spec (2 ^ n) ir.intervals hir.1 hir.2).2.2.2
    (vecToNat ir.order x) (vecToNat_lt ir.order x)

/-- `irToSLR` is a left inverse to `slrToIR` on valid `SwitchListRep n`. -/
theorem irToSLR_slrToIR {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    irToSLR (slrToIR s) = s := by
  have hir := slrToIR_valid hs
  have hcan := (slr_canonicity (irToSLR_valid hir) hs rfl).1
    (fun x => (evalSLR_irToSLR hir x).trans (evalIR_slrToIR hs x))
  cases s; simp only [irToSLR, slrToIR] at hcan ⊢; rcases hcan with ⟨h1, h2⟩; simp [h1, h2]

private theorem ir_list_canonicity (bound : Nat) :
    ∀ {l₁ l₂ : List (Nat × Nat)},
      (∀ iv ∈ l₁, iv.1 ≤ iv.2 ∧ iv.2 < bound) → l₁.Pairwise (fun p q => p.2 + 1 < q.1) →
      (∀ iv ∈ l₂, iv.1 ≤ iv.2 ∧ iv.2 < bound) → l₂.Pairwise (fun p q => p.2 + 1 < q.1) →
      (∀ m, m < bound → evalIntervalsAt l₁ m = evalIntervalsAt l₂ m) → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], iv :: _, _, _, hbd2, _, h => by
    have hiv := hbd2 iv List.mem_cons_self; have hm := h iv.1 (by omega)
    simp [evalIntervalsAt, hiv.1] at hm
  | iv :: _, [], hbd1, _, _, _, h => by
    have hiv := hbd1 iv List.mem_cons_self; have hm := h iv.1 (by omega)
    simp [evalIntervalsAt, hiv.1] at hm
  | iv₁ :: r₁, iv₂ :: r₂, hbd1, hp1, hbd2, hp2, h => by
    rcases List.pairwise_cons.1 hp1 with ⟨hsep1, hpr1⟩
    rcases List.pairwise_cons.1 hp2 with ⟨hsep2, hpr2⟩
    have hb1 := hbd1 iv₁ List.mem_cons_self; have hb2 := hbd2 iv₂ List.mem_cons_self
    have ha_eq : iv₁.1 = iv₂.1 := by
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hm := h iv₁.1 (by omega)
        have h1 : evalIntervalsAt (iv₁ :: r₁) iv₁.1 = true := by simp [evalIntervalsAt, hb1.1]
        have h2 : evalIntervalsAt (iv₂ :: r₂) iv₁.1 = false := by
          simp only [evalIntervalsAt, List.any_eq_false, List.mem_cons, decide_eq_true_eq]
          rintro u (rfl | hu); · omega
          · have := hsep2 u hu; omega
        rw [h1, h2] at hm; cases hm
      · have hm := h iv₂.1 (by omega)
        have h2 : evalIntervalsAt (iv₂ :: r₂) iv₂.1 = true := by simp [evalIntervalsAt, hb2.1]
        have h1 : evalIntervalsAt (iv₁ :: r₁) iv₂.1 = false := by
          simp only [evalIntervalsAt, List.any_eq_false, List.mem_cons, decide_eq_true_eq]
          rintro u (rfl | hu); · omega
          · have := hsep1 u hu; omega
        rw [h1, h2] at hm; cases hm
    have hb_eq : iv₁.2 = iv₂.2 := by
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hm := h (iv₁.2 + 1) (by omega)
        have h2 : evalIntervalsAt (iv₂ :: r₂) (iv₁.2 + 1) = true := by
          simp only [evalIntervalsAt, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]; left; omega
        have h1 : evalIntervalsAt (iv₁ :: r₁) (iv₁.2 + 1) = false := by
          simp only [evalIntervalsAt, List.any_eq_false, List.mem_cons, decide_eq_true_eq]
          rintro u (rfl | hu); · omega
          · have := hsep1 u hu; omega
        rw [h1, h2] at hm; cases hm
      · have hm := h (iv₂.2 + 1) (by omega)
        have h1 : evalIntervalsAt (iv₁ :: r₁) (iv₂.2 + 1) = true := by
          simp only [evalIntervalsAt, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]; left; omega
        have h2 : evalIntervalsAt (iv₂ :: r₂) (iv₂.2 + 1) = false := by
          simp only [evalIntervalsAt, List.any_eq_false, List.mem_cons, decide_eq_true_eq]
          rintro u (rfl | hu); · omega
          · have := hsep2 u hu; omega
        rw [h1, h2] at hm; cases hm
    have hiv_eq : iv₁ = iv₂ := Prod.ext ha_eq hb_eq
    subst hiv_eq; congr 1
    apply ir_list_canonicity bound (fun q hq => hbd1 q (List.mem_cons_of_mem _ hq)) hpr1
      (fun q hq => hbd2 q (List.mem_cons_of_mem _ hq)) hpr2
    intro m hm
    by_cases hle : m ≤ iv₁.2 + 1
    · have h1 : evalIntervalsAt r₁ m = false := by
        simp only [evalIntervalsAt, List.any_eq_false, decide_eq_true_eq]
        intro q hq; have := hsep1 q hq; omega
      have h2 : evalIntervalsAt r₂ m = false := by
        simp only [evalIntervalsAt, List.any_eq_false, decide_eq_true_eq]
        intro q hq; have := hsep2 q hq; omega
      rw [h1, h2]
    · have hm' := h m hm
      have hnot : ¬ (iv₁.1 ≤ m ∧ m ≤ iv₁.2) := by omega
      rw [evalIntervalsAt, List.any_cons, decide_eq_false hnot, Bool.false_or,
          evalIntervalsAt, List.any_cons, decide_eq_false hnot, Bool.false_or] at hm'
      exact hm'

/-- `slrToIR` is a left inverse to `irToSLR` on valid `IntervalRep n`. -/
theorem slrToIR_irToSLR {n : Nat} {ir : IntervalRep n} (hir : ir.Valid) :
    slrToIR (irToSLR ir) = ir := by
  have hslr := irToSLR_valid hir
  have hir2 := slrToIR_valid hslr
  have hev : ∀ m, m < 2 ^ n → evalIntervalsAt (slrToIR (irToSLR ir)).intervals m =
      evalIntervalsAt ir.intervals m := fun m hm => by
    have h1 := evalIR_slrToIR hslr (natToVec ir.order m)
    have h2 := evalSLR_irToSLR hir (natToVec ir.order m)
    unfold evalIR evalSLR at h1 h2
    simp only [slrToIR, irToSLR, vecToNat_natToVec ir.order hm] at h1 h2
    exact h1.trans h2
  cases ir; simp only [slrToIR, irToSLR] at hir2 hev ⊢
  congr 1; exact ir_list_canonicity (2 ^ n) hir2.1 hir2.2 hir.1 hir.2 hev

/-! ## Section 3: Knowledge Compilation Map Languages (`SL`, `MODS`, `¬MODS`, `PI`, `IP`, `OBDD_<`) -/

/-- Concrete `CompilationLanguage` for Switch-List Representations (`SL`). -/
def slLang : CompilationLanguage :=
  ⟨SwitchListRep, @SwitchListRep.Valid, @evalSLR, @SwitchListRep.size⟩

/-- Concrete `CompilationLanguage` for Lists of Models (`MODS`). -/
def modsLang : CompilationLanguage :=
  ⟨fun n => List (Fin n → Bool), fun L => L.Nodup,
    fun L x => decide (x ∈ L), fun {n} L => (1 + L.length) * (n + 1)⟩

/-- Concrete `CompilationLanguage` for Lists of Non-Models (`¬MODS`). -/
def negModsLang : CompilationLanguage :=
  ⟨fun n => List (Fin n → Bool), fun L => L.Nodup,
    fun L x => !decide (x ∈ L), fun {n} L => (1 + L.length) * (n + 1)⟩

/-- A clause `c` is an implicate of Boolean function `f` if every model of `f` satisfies `c`. -/
def IsImplicate {n : Nat} (f : (Fin n → Bool) → Bool) (c : Clause n) : Prop :=
  DistinctVars c ∧ ∀ x : Fin n → Bool, f x = true → evalClause c x = true

/-- A clause `c` is a prime implicate of `f` if no strictly shorter sub-clause is an implicate. -/
def IsPrimeImplicate {n : Nat} (f : (Fin n → Bool) → Bool) (c : Clause n) : Prop :=
  IsImplicate f c ∧
    ∀ c' : Clause n, (∀ l ∈ c', l ∈ c) → c'.length < c.length → ¬ IsImplicate f c'

/-- A `CNF n` formula `φ` is a valid Prime Implicates (`PI`) representation. -/
def IsPrimeImplicatesCNF {n : Nat} (φ : CNF n) : Prop :=
  (∀ c ∈ φ, IsPrimeImplicate (evalCNF φ) c) ∧
  (∀ c : Clause n, IsPrimeImplicate (evalCNF φ) c → ∃ c' ∈ φ, ∀ l, l ∈ c' ↔ l ∈ c)

/-- Concrete `CompilationLanguage` for Prime Implicates (`PI`). -/
def piLang : CompilationLanguage :=
  ⟨CNF, @IsPrimeImplicatesCNF, @evalCNF, @CNF.size⟩

/-- A term `t` is an implicant of Boolean function `f` if every model of `t` satisfies `f`. -/
def IsImplicant {n : Nat} (f : (Fin n → Bool) → Bool) (t : Term n) : Prop :=
  DistinctVars t ∧ ∀ x : Fin n → Bool, evalTerm t x = true → f x = true

/-- A term `t` is a prime implicant of `f` if no strictly shorter sub-term is an implicant. -/
def IsPrimeImplicant {n : Nat} (f : (Fin n → Bool) → Bool) (t : Term n) : Prop :=
  IsImplicant f t ∧
    ∀ t' : Term n, (∀ l ∈ t', l ∈ t) → t'.length < t.length → ¬ IsImplicant f t'

/-- A `DNF n` formula `φ` is a valid Prime Implicants (`IP`) representation. -/
def IsPrimeImplicantsDNF {n : Nat} (φ : DNF n) : Prop :=
  (∀ t ∈ φ, IsPrimeImplicant (evalDNF φ) t) ∧
  (∀ t : Term n, IsPrimeImplicant (evalDNF φ) t → ∃ t' ∈ φ, ∀ l, l ∈ t' ↔ l ∈ t)

/-- Concrete `CompilationLanguage` for Prime Implicants (`IP`). -/
def ipLang : CompilationLanguage :=
  ⟨DNF, @IsPrimeImplicantsDNF, @evalDNF, @DNF.size⟩

/-- Flips the polarity of every literal in a clause/term (De Morgan dual). -/
def flipLits {n : Nat} (ls : List (Lit n)) : List (Lit n) :=
  ls.map fun l => (l.1, !l.2)

/-- `flipLits` is an involution. -/
theorem flipLits_involutive {n : Nat} (ls : List (Lit n)) : flipLits (flipLits ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l rest ih => rcases l with ⟨v, p⟩; simp [flipLits] at ih ⊢; exact ih

/-- `flipLits` preserves `DistinctVars`. -/
theorem distinctVars_flipLits {n : Nat} (ls : List (Lit n)) :
    DistinctVars (flipLits ls) ↔ DistinctVars ls := by
  unfold DistinctVars flipLits; rw [List.map_map]; rfl

/-- De Morgan duality between `evalClause` and `evalTerm`. -/
theorem evalClause_flipLits {n : Nat} (ls : List (Lit n)) (x : Fin n → Bool) :
    evalClause (flipLits ls) x = !evalTerm ls x := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨v, pos⟩
    simp only [flipLits, List.map_cons, evalClause, evalTerm, List.any_cons, List.all_cons,
      Bool.not_and]
    have hlit : evalLit (v, !pos) x = !evalLit (v, pos) x := by cases pos <;> simp [evalLit]
    rw [hlit]; exact congrArg (fun b => (!evalLit (v, pos) x) || b) ih

/-- De Morgan duality between `evalTerm` and `evalClause`. -/
theorem evalTerm_flipLits {n : Nat} (ls : List (Lit n)) (x : Fin n → Bool) :
    evalTerm (flipLits ls) x = !evalClause ls x := by
  have h := congrArg Bool.not (evalClause_flipLits (flipLits ls) x)
  rw [flipLits_involutive, Bool.not_not] at h; exact h.symm

/-- De Morgan duality between `IsImplicant` and `IsImplicate`. -/
theorem isImplicant_iff_isImplicate_flipLits {n : Nat} (f : (Fin n → Bool) → Bool) (t : Term n) :
    IsImplicant f t ↔ IsImplicate (fun x => !f x) (flipLits t) := by
  unfold IsImplicant IsImplicate; rw [distinctVars_flipLits]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x hx => ?_⟩; rw [evalClause_flipLits]
    cases ht : evalTerm t x
    · rfl
    · have := h x ht; simp [this] at hx
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x hx => ?_⟩
    cases hfx : f x
    · have h1 := h x (by simp [hfx]); rw [evalClause_flipLits, hx] at h1; cases h1
    · rfl

/-- De Morgan duality between `IsPrimeImplicant` and `IsPrimeImplicate`. -/
theorem isPrimeImplicant_iff_isPrimeImplicate_flipLits {n : Nat} (f : (Fin n → Bool) → Bool)
    (t : Term n) : IsPrimeImplicant f t ↔ IsPrimeImplicate (fun x => !f x) (flipLits t) := by
  unfold IsPrimeImplicant IsPrimeImplicate; rw [isImplicant_iff_isImplicate_flipLits]
  constructor
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun c' hsub hlen hci => ?_⟩
    have hsub' : ∀ l ∈ flipLits c', l ∈ t := fun l hl => by
      rcases List.mem_map.1 hl with ⟨⟨w, q⟩, hl', rfl⟩
      rcases List.mem_map.1 (hsub (w, q) hl') with ⟨⟨v, p⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      simpa using hmem
    have himp' : IsImplicant f (flipLits c') := by
      rw [isImplicant_iff_isImplicate_flipLits, flipLits_involutive]; exact hci
    exact hmin (flipLits c') hsub' (by simpa [flipLits] using hlen) himp'
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun t' hsub hlen hti => ?_⟩
    exact hmin (flipLits t') (fun l hl => by
      rcases List.mem_map.1 hl with ⟨l', hl', rfl⟩; exact List.mem_map.2 ⟨l', hsub l' hl', rfl⟩)
      (by simpa [flipLits] using hlen) ((isImplicant_iff_isImplicate_flipLits f t').1 hti)

/-- De Morgan dual conversion of a `DNF n` into a `CNF n` representing `!evalDNF φ`. -/
def dnfToNegCNF {n : Nat} (φ : DNF n) : CNF n := φ.map flipLits

/-- `evalCNF (dnfToNegCNF φ) x = !evalDNF φ x`. -/
theorem evalCNF_dnfToNegCNF {n : Nat} (φ : DNF n) (x : Fin n → Bool) :
    evalCNF (dnfToNegCNF φ) x = !evalDNF φ x := by
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [dnfToNegCNF, List.map_cons, evalCNF, evalDNF, List.all_cons, List.any_cons,
      Bool.not_or, evalClause_flipLits]
    exact congrArg (fun b => (!evalTerm t x) && b) ih

/-- `CNF.size (dnfToNegCNF φ) = DNF.size φ`. -/
theorem size_dnfToNegCNF {n : Nat} (φ : DNF n) : (dnfToNegCNF φ).size = φ.size := by
  unfold CNF.size DNF.size dnfToNegCNF
  simp only [List.length_map, List.map_map]
  have hmap : List.map (List.length ∘ flipLits) φ = List.map List.length φ :=
    List.map_congr_left fun t _ => by simp [flipLits]
  rw [hmap]

/-- Concrete `CompilationLanguage` for Fixed-Order OBDDs (`OBDD_<`), parameterized by a prescribed
family of linear variable orders `ord : ∀ n, Equiv.Perm (Fin n)`. Distinct from free-order
`DM02.obddLang`. -/
def obddFixedOrderLang (ord : ∀ n : Nat, Equiv.Perm (Fin n)) : CompilationLanguage :=
  ⟨OBDD, fun {n} G => WellOrdered (ord n) G, fun G x => evalOBDD G x, fun G => G.size⟩

/-- Free-order `OBDD` is at least as succinct as `OBDD_<` for every fixed ordering `ord`. -/
theorem obdd_le_obddFixedOrder (ord : ∀ n : Nat, Equiv.Perm (Fin n)) :
    AtLeastAsSuccinct obddLang (obddFixedOrderLang ord) :=
  ⟨1, 1, fun _ G hG => ⟨⟨ord _, G⟩, hG, fun _ => rfl, by simp [obddLang, obddFixedOrderLang]; omega⟩⟩

/-! ## Section 4: Inline Dyadic Interval-to-DNF Compiler & `Proposition 3` (`CNF < SL`, `DNF < SL`) -/

/-- Prepends literal `(0, pos)` to a term on `m` variables lifted via `Fin.succ` to `m + 1`. -/
def liftTermWithMSB {m : Nat} (pos : Bool) (t : Term m) : Term (m + 1) :=
  (0, pos) :: t.map fun l => (l.1.succ, l.2)

/-- Lifts every term of a `DNF m` by prepending `(0, pos)` to variables `Fin.succ`. -/
def liftDNFWithMSB {m : Nat} (pos : Bool) (φ : DNF m) : DNF (m + 1) :=
  φ.map (liftTermWithMSB pos)

/-- Semantics of `liftTermWithMSB`. -/
theorem evalTerm_liftTermWithMSB {m : Nat} (pos : Bool) (t : Term m) (b : Fin (m + 1) → Bool) :
    evalTerm (liftTermWithMSB pos t) b =
      (evalLit (0, pos) b && evalTerm t (fun k : Fin m => b k.succ)) := by
  unfold liftTermWithMSB evalTerm; simp only [List.all_cons, List.all_map]; rfl

/-- Semantics of `liftDNFWithMSB`. -/
theorem evalDNF_liftDNFWithMSB {m : Nat} (pos : Bool) (φ : DNF m) (b : Fin (m + 1) → Bool) :
    evalDNF (liftDNFWithMSB pos φ) b =
      (evalLit (0, pos) b && evalDNF φ (fun k : Fin m => b k.succ)) := by
  induction φ with
  | nil => simp [liftDNFWithMSB, evalDNF]
  | cons t rest ih =>
    unfold liftDNFWithMSB evalDNF at ih ⊢
    simp only [List.map_cons, List.any_cons, evalTerm_liftTermWithMSB]
    rw [ih, Bool.and_or_distrib_left]

/-- Lifting a `DNF m` of term width `≤ m` produces term width `≤ m + 1`. -/
theorem liftDNFWithMSB_width {m : Nat} (pos : Bool) {φ : DNF m} (h : ∀ t ∈ φ, t.length ≤ m) :
    ∀ t ∈ liftDNFWithMSB pos φ, t.length ≤ m + 1 := fun t ht => by
  rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
  have := h t' ht'; simp [liftTermWithMSB]; omega

/-- Dyadic DNF compiler for left-anchored intervals `[0, r] ⊆ [0, 2^n - 1]`. -/
def leftAnchoredDNF : (n : Nat) → Nat → DNF n
  | 0, _ => [[]]
  | m + 1, r =>
    if r = 2 ^ (m + 1) - 1 then [[]]
    else if r < 2 ^ m then liftDNFWithMSB false (leftAnchoredDNF m r)
    else [(0, false)] :: liftDNFWithMSB true (leftAnchoredDNF m (r - 2 ^ m))

/-- Dyadic DNF compiler for right-anchored intervals `[l, 2^n - 1] ⊆ [0, 2^n - 1]`. -/
def rightAnchoredDNF : (n : Nat) → Nat → DNF n
  | 0, _ => [[]]
  | m + 1, l =>
    if l = 0 then [[]]
    else if 2 ^ m ≤ l then liftDNFWithMSB true (rightAnchoredDNF m (l - 2 ^ m))
    else [(0, true)] :: liftDNFWithMSB false (rightAnchoredDNF m l)

/-- Exact specification of `leftAnchoredDNF`: semantics, `≤ max n 1` terms, term width `≤ n`. -/
theorem leftAnchoredDNF_spec : ∀ (n r : Nat), r < 2 ^ n →
    (∀ b : Fin n → Bool, evalDNF (leftAnchoredDNF n r) b = decide (bitsToNat b ≤ r)) ∧
    (leftAnchoredDNF n r).length ≤ max n 1 ∧
    (∀ t ∈ leftAnchoredDNF n r, t.length ≤ n)
  | 0, r, hr => by
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    exact ⟨fun _ => by simp [leftAnchoredDNF, evalDNF, evalTerm, bitsToNat],
      by simp [leftAnchoredDNF], fun t ht => by simp [leftAnchoredDNF] at ht; subst ht; simp⟩
  | m + 1, r, hr => by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold leftAnchoredDNF
    by_cases hfull : r = 2 ^ (m + 1) - 1
    · simp only [hfull, ↓reduceIte]
      exact ⟨fun b => by
          have := bitsToNat_lt b
          simp [evalDNF, evalTerm, show bitsToNat b ≤ 2 ^ (m + 1) - 1 by omega],
        by simp, fun t ht => by simp at ht; subst ht; simp⟩
    · simp only [hfull, ↓reduceIte]
      by_cases hlt : r < 2 ^ m
      · simp only [hlt, ↓reduceIte]
        have ih := leftAnchoredDNF_spec m r hlt
        refine ⟨fun b => ?_,
          by simp only [liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
          liftDNFWithMSB_width false ih.2.2⟩
        rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => b k.succ)
        apply Bool.eq_iff_iff.2
        rcases Bool.eq_false_or_eq_true (b 0) with h0 | h0
        · simp [bitsToNat, evalLit, h0]; omega
        · simp [bitsToNat, evalLit, h0]
      · simp only [hlt, ↓reduceIte]
        have ih := leftAnchoredDNF_spec m (r - 2 ^ m) (by omega)
        have hmpos : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          subst hm0; simp at hfull hlt hr; omega
        refine ⟨fun b => ?_, by simp only [List.length_cons, liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
          fun t ht => ?_⟩
        · change (evalTerm [(0, false)] b || evalDNF (liftDNFWithMSB true (leftAnchoredDNF m (r - 2 ^ m))) b) = _
          rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => b k.succ)
          apply Bool.eq_iff_iff.2
          rcases Bool.eq_false_or_eq_true (b 0) with h0 | h0
          · simp [evalTerm, bitsToNat, evalLit, h0]; omega
          · simp [evalTerm, bitsToNat, evalLit, h0]; omega
        · rcases List.mem_cons.1 ht with rfl | hmem
          · simp
          · rcases List.mem_map.1 hmem with ⟨t', ht', rfl⟩; have := ih.2.2 t' ht'; simp [liftTermWithMSB]; omega

/-- Exact specification of `rightAnchoredDNF`: semantics, `≤ max n 1` terms, term width `≤ n`. -/
theorem rightAnchoredDNF_spec : ∀ (n l : Nat), l < 2 ^ n →
    (∀ b : Fin n → Bool, evalDNF (rightAnchoredDNF n l) b = decide (l ≤ bitsToNat b)) ∧
    (rightAnchoredDNF n l).length ≤ max n 1 ∧
    (∀ t ∈ rightAnchoredDNF n l, t.length ≤ n)
  | 0, l, hl => by
    have hl0 : l = 0 := by simp at hl; omega
    subst hl0
    exact ⟨fun _ => by simp [rightAnchoredDNF, evalDNF, evalTerm, bitsToNat],
      by simp [rightAnchoredDNF], fun t ht => by simp [rightAnchoredDNF] at ht; subst ht; simp⟩
  | m + 1, l, hl => by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold rightAnchoredDNF
    by_cases hzero : l = 0
    · simp only [hzero, ↓reduceIte]
      exact ⟨fun _ => by simp [evalDNF, evalTerm], by simp,
        fun t ht => by simp at ht; subst ht; simp⟩
    · simp only [hzero, ↓reduceIte]
      by_cases hge : 2 ^ m ≤ l
      · simp only [hge, ↓reduceIte]
        have ih := rightAnchoredDNF_spec m (l - 2 ^ m) (by omega)
        refine ⟨fun b => ?_,
          by simp only [liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
          liftDNFWithMSB_width true ih.2.2⟩
        rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => b k.succ)
        apply Bool.eq_iff_iff.2
        rcases Bool.eq_false_or_eq_true (b 0) with h0 | h0
        · simp [bitsToNat, evalLit, h0]; omega
        · simp [bitsToNat, evalLit, h0]; omega
      · simp only [hge, ↓reduceIte]
        have ih := rightAnchoredDNF_spec m l (by omega)
        have hmpos : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          subst hm0; simp at hzero hge hl; omega
        refine ⟨fun b => ?_, by simp only [List.length_cons, liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
          fun t ht => ?_⟩
        · change (evalTerm [(0, true)] b || evalDNF (liftDNFWithMSB false (rightAnchoredDNF m l)) b) = _
          rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => b k.succ)
          apply Bool.eq_iff_iff.2
          rcases Bool.eq_false_or_eq_true (b 0) with h0 | h0
          · simp [evalTerm, bitsToNat, evalLit, h0]; omega
          · simp [evalTerm, bitsToNat, evalLit, h0]
        · rcases List.mem_cons.1 ht with rfl | hmem
          · simp
          · rcases List.mem_map.1 hmem with ⟨t', ht', rfl⟩; have := ih.2.2 t' ht'; simp [liftTermWithMSB]; omega

/-- Self-contained dyadic subcube compiler `dyadicIntervalDNF n a b`: compiles any interval
`[a, b] ⊆ [0, 2^n - 1]` into an equivalent `DNF n` with at most `max (2 * n - 2) 1` terms. -/
def dyadicIntervalDNF : (n : Nat) → Nat → Nat → DNF n
  | 0, _, _ => [[]]
  | m + 1, a, b =>
    if a = 0 ∧ b = 2 ^ (m + 1) - 1 then [[]]
    else if b < 2 ^ m then liftDNFWithMSB false (dyadicIntervalDNF m a b)
    else if 2 ^ m ≤ a then liftDNFWithMSB true (dyadicIntervalDNF m (a - 2 ^ m) (b - 2 ^ m))
    else liftDNFWithMSB false (rightAnchoredDNF m a) ++
      liftDNFWithMSB true (leftAnchoredDNF m (b - 2 ^ m))

/-- Exact specification of `dyadicIntervalDNF`: semantic equivalence, `≤ max (2 * n - 2) 1` terms
(so `≤ 2 * n - 2` for every `n ≥ 2`), and term width `≤ n`. -/
theorem dyadicIntervalDNF_spec : ∀ (n a b : Nat), a ≤ b → b < 2 ^ n →
    (∀ x : Fin n → Bool,
      evalDNF (dyadicIntervalDNF n a b) x = decide (a ≤ bitsToNat x ∧ bitsToNat x ≤ b)) ∧
    (dyadicIntervalDNF n a b).length ≤ max (2 * n - 2) 1 ∧
    (∀ t ∈ dyadicIntervalDNF n a b, t.length ≤ n)
  | 0, a, b, hab, hb => by
    have ha0 : a = 0 := by simp at hb; omega
    have hb0 : b = 0 := by simp at hb; omega
    subst ha0; subst hb0
    exact ⟨fun _ => by simp [dyadicIntervalDNF, evalDNF, evalTerm, bitsToNat],
      by simp [dyadicIntervalDNF], fun t ht => by simp [dyadicIntervalDNF] at ht; subst ht; simp⟩
  | m + 1, a, b, hab, hb => by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    unfold dyadicIntervalDNF
    by_cases hfull : a = 0 ∧ b = 2 ^ (m + 1) - 1
    · simp only [hfull, and_self, ↓reduceIte]
      exact ⟨fun x => by have := bitsToNat_lt x; simp [evalDNF, evalTerm, hfull.1, hfull.2,
          show bitsToNat x ≤ 2 ^ (m + 1) - 1 by omega],
        by simp, fun t ht => by simp at ht; subst ht; simp⟩
    · simp only [hfull, ↓reduceIte]
      by_cases hb_lt : b < 2 ^ m
      · simp only [hb_lt, ↓reduceIte]
        have ih := dyadicIntervalDNF_spec m a b hab hb_lt
        refine ⟨fun x => ?_,
          by simp only [liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
          liftDNFWithMSB_width false ih.2.2⟩
        rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => x k.succ)
        apply Bool.eq_iff_iff.2
        rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0
        · simp [bitsToNat, evalLit, h0]; omega
        · simp [bitsToNat, evalLit, h0]
      · simp only [hb_lt, ↓reduceIte]
        by_cases ha_ge : 2 ^ m ≤ a
        · simp only [ha_ge, ↓reduceIte]
          have ih := dyadicIntervalDNF_spec m (a - 2 ^ m) (b - 2 ^ m) (by omega) (by omega)
          refine ⟨fun x => ?_,
            by simp only [liftDNFWithMSB, List.length_map]; have := ih.2.1; omega,
            liftDNFWithMSB_width true ih.2.2⟩
          rw [evalDNF_liftDNFWithMSB, ih.1]; have htail := bitsToNat_lt (fun k : Fin m => x k.succ)
          apply Bool.eq_iff_iff.2
          rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
            simp [bitsToNat, evalLit, h0] <;> omega
        · simp only [ha_ge, ↓reduceIte]
          have hR := rightAnchoredDNF_spec m a (by omega)
          have hL := leftAnchoredDNF_spec m (b - 2 ^ m) (by omega)
          have hmpos : 1 ≤ m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            subst hm0'; simp at hfull hb_lt ha_ge hb; exact hfull (by omega) (by omega)
          refine ⟨fun x => ?_,
            by simp only [List.length_append, liftDNFWithMSB, List.length_map]; have := hR.2.1; have := hL.2.1; omega,
            fun t ht => ?_⟩
          · unfold evalDNF; rw [List.any_append]
            change (evalDNF (liftDNFWithMSB false (rightAnchoredDNF m a)) x ||
                evalDNF (liftDNFWithMSB true (leftAnchoredDNF m (b - 2 ^ m))) x) = _
            rw [evalDNF_liftDNFWithMSB, evalDNF_liftDNFWithMSB, hR.1, hL.1]
            have htail := bitsToNat_lt (fun k : Fin m => x k.succ)
            apply Bool.eq_iff_iff.2
            rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
              simp [bitsToNat, evalLit, h0] <;> omega
          · rcases List.mem_append.1 ht with h1 | h2
            · rcases List.mem_map.1 h1 with ⟨t', ht', rfl⟩; have := hR.2.2 t' ht'; simp [liftTermWithMSB]; omega
            · rcases List.mem_map.1 h2 with ⟨t', ht', rfl⟩; have := hL.2.2 t' ht'; simp [liftTermWithMSB]; omega

private theorem card_biUnion_le_mul_two {α β : Type} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (hf : ∀ a ∈ s, (f a).card ≤ 2) :
    (s.biUnion f).card ≤ 2 * s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hat]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hu := Finset.card_union_le (f a) (t.biUnion f)
    omega

/-- **Refutation of the Published `2n - 4` DNF Bound on `[1, 6]` at `n = 3`:**
Every DNF computing the 1-interval function `[1, 6] ⊆ [0, 7]` on `3` variables requires at least
`3` terms (strictly exceeding `2 * 3 - 4 = 2`). -/
theorem refute_prop3_two_n_minus_four (φ : DNF 3)
    (hev : ∀ x : Fin 3 → Bool,
      evalDNF φ x = decide (1 ≤ bitsToNat x ∧ bitsToNat x ≤ 6)) :
    3 ≤ φ.length := by
  classical
  have hpair_bound : ∀ i j : Fin 3,
      (Finset.univ.filter fun x : Fin 3 → Bool => x i = true ∧ x j = false).card ≤ 2 := by decide
  have hterm_card : ∀ t ∈ φ,
      (Finset.univ.filter fun x : Fin 3 → Bool => evalTerm t x = true).card ≤ 2 := by
    intro t ht
    have hfalse0 : evalTerm t (fun _ => false) = false := by
      have h0 := hev (fun _ => false)
      rw [show bitsToNat (fun _ : Fin 3 => false) = 0 by decide] at h0
      simp only [evalDNF, show decide (1 ≤ 0 ∧ 0 ≤ 6) = false by decide, List.any_eq_false] at h0
      exact Bool.eq_false_iff.2 (h0 t ht)
    have hfalse1 : evalTerm t (fun _ => true) = false := by
      have h1 := hev (fun _ => true)
      rw [show bitsToNat (fun _ : Fin 3 => true) = 7 by decide] at h1
      simp only [evalDNF, show decide (1 ≤ 7 ∧ 7 ≤ 6) = false by decide, List.any_eq_false] at h1
      exact Bool.eq_false_iff.2 (h1 t ht)
    have hexPos : ∃ i : Fin 3, (i, true) ∈ t := by
      rw [evalTerm, List.all_eq_false] at hfalse0
      rcases hfalse0 with ⟨⟨i, p⟩, hmem, hfl⟩
      cases p
      · simp [evalLit] at hfl
      · exact ⟨i, hmem⟩
    have hexNeg : ∃ j : Fin 3, (j, false) ∈ t := by
      rw [evalTerm, List.all_eq_false] at hfalse1
      rcases hfalse1 with ⟨⟨j, p⟩, hmem, hfl⟩
      cases p
      · exact ⟨j, hmem⟩
      · simp [evalLit] at hfl
    rcases hexPos with ⟨i, hi⟩; rcases hexNeg with ⟨j, hj⟩
    have hsub : (Finset.univ.filter fun x : Fin 3 → Bool => evalTerm t x = true) ⊆
        (Finset.univ.filter fun x : Fin 3 → Bool => x i = true ∧ x j = false) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hall := List.all_eq_true.1 hx
      have h1 := hall (i, true) hi; have h2 := hall (j, false) hj
      simp [evalLit] at h1 h2; exact ⟨h1, h2⟩
    exact Nat.le_trans (Finset.card_le_card hsub) (hpair_bound i j)
  have hsub_u : (Finset.univ.filter fun x : Fin 3 → Bool =>
      decide (1 ≤ bitsToNat x ∧ bitsToNat x ≤ 6) = true) ⊆
      φ.toFinset.biUnion (fun t => Finset.univ.filter fun x : Fin 3 → Bool => evalTerm t x = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [← hev x] at hx
    rcases List.any_eq_true.1 hx with ⟨t, ht, htx⟩
    exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, Finset.mem_filter.2 ⟨Finset.mem_univ x, htx⟩⟩
  have hcover := Nat.le_trans (Finset.card_le_card hsub_u)
    (card_biUnion_le_mul_two φ.toFinset _ (fun t ht => hterm_card t (List.mem_toFinset.1 ht)))
  have hsix : (Finset.univ.filter fun x : Fin 3 → Bool =>
      decide (1 ≤ bitsToNat x ∧ bitsToNat x ≤ 6) = true).card = 6 := by decide
  have hcard_le := List.toFinset_card_le φ
  omega

/-- Renames every variable index in a `DNF n` along permutation `π : Equiv.Perm (Fin n)`. -/
def permuteDNF {n : Nat} (π : Equiv.Perm (Fin n)) (φ : DNF n) : DNF n :=
  φ.map fun t => t.map fun l => (π l.1, l.2)

/-- `evalDNF (permuteDNF π φ) x = evalDNF φ (fun k => x (π k))`. -/
theorem evalDNF_permuteDNF {n : Nat} (π : Equiv.Perm (Fin n)) (φ : DNF n) (x : Fin n → Bool) :
    evalDNF (permuteDNF π φ) x = evalDNF φ (fun k => x (π k)) := by
  unfold permuteDNF evalDNF; rw [List.any_map]
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.any_cons, Function.comp_apply]
    have ht : evalTerm (t.map fun l => (π l.1, l.2)) x = evalTerm t (fun k => x (π k)) := by
      unfold evalTerm; rw [List.all_map]
      induction t with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, p⟩; simp only [List.all_cons, Function.comp_apply, evalLit] at ihr ⊢
        exact congrArg (fun b => (if p then x (π v) else !x (π v)) && b) ihr
    rw [ht, ih]

/-- Compiles a valid `SwitchListRep n` into an equivalent `DNF n`. -/
def slrToDNF {n : Nat} (s : SwitchListRep n) : DNF n :=
  permuteDNF s.order ((slrToIR s).intervals.flatMap fun iv => dyadicIntervalDNF n iv.1 iv.2)

/-- Compiles a valid `SwitchListRep n` into an equivalent `CNF n` via `negSLR` and De Morgan. -/
def slrToCNF {n : Nat} (s : SwitchListRep n) : CNF n :=
  dnfToNegCNF (slrToDNF (negSLR s))

/-- Exact specification of `slrToDNF`: semantic equivalence and polynomial size bound. -/
theorem slrToDNF_spec {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    (∀ x, evalDNF (slrToDNF s) x = evalSLR s x) ∧
    (slrToDNF s).size ≤ 4 * (s.size + n + 1) ^ 2 := by
  have hir := slrToIR_valid hs
  have hev : ∀ x, evalDNF (slrToDNF s) x = evalSLR s x := fun x => by
    rw [← evalIR_slrToIR hs x]; unfold slrToDNF evalIR evalIntervalsAt
    rw [evalDNF_permuteDNF]; unfold evalDNF; rw [List.any_flatMap]
    change (slrToIR s).intervals.any (fun iv => evalDNF (dyadicIntervalDNF n iv.1 iv.2)
        (fun k => x (s.order k))) = _
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    exact ⟨fun ⟨iv, hiv, h⟩ => ⟨iv, hiv, by
        have hbd := hir.1 iv hiv
        rwa [(dyadicIntervalDNF_spec n iv.1 iv.2 hbd.1 hbd.2).1 (fun k => x (s.order k))] at h⟩,
      fun ⟨iv, hiv, h⟩ => ⟨iv, hiv, by
        have hbd := hir.1 iv hiv
        rwa [(dyadicIntervalDNF_spec n iv.1 iv.2 hbd.1 hbd.2).1 (fun k => x (s.order k))]⟩⟩
  have hraw_len : ∀ l : List (Nat × Nat), (∀ iv ∈ l, iv.1 ≤ iv.2 ∧ iv.2 < 2 ^ n) →
      (l.flatMap fun iv => dyadicIntervalDNF n iv.1 iv.2).length ≤ l.length * (2 * n + 1) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons iv rest ih =>
      intro hl
      have hbd := hl iv List.mem_cons_self
      have hlen := (dyadicIntervalDNF_spec n iv.1 iv.2 hbd.1 hbd.2).2.1
      have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem iv hq))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : max (2 * n - 2) 1 ≤ 2 * n + 1 := by omega
      nlinarith
  have hsum_le : ∀ (φ : DNF n), (∀ t ∈ φ, t.length ≤ n) →
      (φ.map List.length).sum ≤ φ.length * n := by
    intro φ; induction φ with
    | nil => intro _; simp
    | cons t rest ih =>
      intro hφ
      have ht := hφ t List.mem_cons_self
      have hr := ih (fun u hu => hφ u (List.mem_cons_of_mem t hu))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
  have hperm_len : (slrToDNF s).length ≤ (slrToIR s).intervals.length * (2 * n + 1) := by
    simpa [slrToDNF, permuteDNF] using hraw_len (slrToIR s).intervals hir.1
  have hperm_w : ∀ t ∈ slrToDNF s, t.length ≤ n := fun t ht => by
    rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
    rcases List.mem_flatMap.1 ht' with ⟨iv, hiv, htiv⟩
    have hbd := hir.1 iv hiv
    simpa using (dyadicIntervalDNF_spec n iv.1 iv.2 hbd.1 hbd.2).2.2 t' htiv
  have hsum := hsum_le (slrToDNF s) hperm_w
  have hivs_le : (slrToIR s).intervals.length ≤ s.switches.length + 1 := by
    have := slrToIR_length_le s; omega
  have hssz : s.size = (1 + s.switches.length) * (n + 1) := rfl
  have h1 : (slrToIR s).intervals.length * (n + 1) ≤ s.size := by nlinarith
  have hlen_bound : (slrToDNF s).length * (n + 1) ≤ (2 * n + 1) * s.size := by
    calc (slrToDNF s).length * (n + 1)
        ≤ ((slrToIR s).intervals.length * (2 * n + 1)) * (n + 1) := Nat.mul_le_mul_right _ hperm_len
      _ = (2 * n + 1) * ((slrToIR s).intervals.length * (n + 1)) := by ring
      _ ≤ (2 * n + 1) * s.size := Nat.mul_le_mul_left _ h1
  refine ⟨hev, ?_⟩
  unfold DNF.size; nlinarith

/-- `DNF ≤_s SL` (first half of `Proposition 3`). -/
theorem dnf_le_sl : AtLeastAsSuccinct dnfLang slLang :=
  ⟨4, 2, fun _ s hs => ⟨slrToDNF s, trivial, (slrToDNF_spec hs).1, (slrToDNF_spec hs).2⟩⟩

/-- `CNF ≤_s SL` (via constant-time SLR negation and De Morgan duality). -/
theorem cnf_le_sl : AtLeastAsSuccinct cnfLang slLang := by
  refine ⟨4, 2, fun n s hs => ?_⟩
  dsimp only [slLang, cnfLang] at s hs ⊢
  have hsp := slrToDNF_spec (negSLR_valid hs)
  refine ⟨slrToCNF s, trivial, fun x => ?_, ?_⟩
  · unfold slrToCNF; rw [evalCNF_dnfToNegCNF, hsp.1 x, evalSLR_negSLR, Bool.not_not]
  · unfold slrToCNF; rw [size_dnfToNegCNF]; exact hsp.2

/-- `SL ≰_s DNF`: otherwise `CNF ≤_s SL ≤_s DNF` would contradict `DM02.cnf_not_le_dnf`. -/
theorem sl_not_le_dnf : ¬ AtLeastAsSuccinct slLang dnfLang :=
  fun h => cnf_not_le_dnf (atLeastAsSuccinct_trans cnf_le_sl h)

/-- `SL ≰_s CNF`: otherwise `DNF ≤_s SL ≤_s CNF` would contradict `DM02.dnf_not_le_cnf`. -/
theorem sl_not_le_cnf : ¬ AtLeastAsSuccinct slLang cnfLang :=
  fun h => dnf_not_le_cnf (atLeastAsSuccinct_trans dnf_le_sl h)

/-- **`Proposition 3` (Čepek–Chromý 2020):** `CNF <_s SL` and `DNF <_s SL`. -/
theorem prop3_cnf_and_dnf_lt_sl :
    StrictlyMoreSuccinct cnfLang slLang ∧ StrictlyMoreSuccinct dnfLang slLang :=
  ⟨⟨cnf_le_sl, sl_not_le_cnf⟩, ⟨dnf_le_sl, sl_not_le_dnf⟩⟩

/-! ## Section 5: `Proposition 4` (`SL <_s MODS` and `SL <_s ¬MODS`) -/

/-- A function with `m` models has at most `2 * m` switches under any ordering `π`. -/
theorem fnToSLR_switches_le_two_mul_models {n : Nat} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) :
    (fnToSLR π f).switches.length ≤
      2 * (Finset.univ.filter fun x : Fin n → Bool => f x = true).card := by
  classical
  have hval := fnToSLR_valid π f
  set S := (fnToSLR π f).switches.toFinset
  set M := (Finset.univ.filter fun x : Fin n → Bool => f x = true).image (vecToNat π)
  have hS_card : S.card = (fnToSLR π f).switches.length :=
    List.toFinset_card_of_nodup hval.1.nodup
  have hM_card : M.card = (Finset.univ.filter fun x : Fin n → Bool => f x = true).card :=
    Finset.card_image_of_injective _ (vecToNat_injective π)
  have hsub : S ⊆ M ∪ M.image (· + 1) := by
    intro w hw
    have hw' : w ∈ (fnToSLR π f).switches := List.mem_toFinset.1 hw
    simp only [fnToSLR, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hw'
    rcases hw' with ⟨hlt, hge1, hne⟩
    have hcase : f (natToVec π w) = true ∨ f (natToVec π (w - 1)) = true := by
      cases h1 : f (natToVec π (w - 1)) <;> cases h2 : f (natToVec π w) <;> simp_all
    rw [Finset.mem_union]
    rcases hcase with h2 | h1
    · left; exact Finset.mem_image.2 ⟨natToVec π w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩,
        vecToNat_natToVec π hlt⟩
    · right; refine Finset.mem_image.2 ⟨w - 1, ?_, by omega⟩
      exact Finset.mem_image.2 ⟨natToVec π (w - 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
        vecToNat_natToVec π (by omega)⟩
  calc (fnToSLR π f).switches.length = S.card := hS_card.symm
    _ ≤ (M ∪ M.image (· + 1)).card := Finset.card_le_card hsub
    _ ≤ M.card + (M.image (· + 1)).card := Finset.card_union_le _ _
    _ ≤ M.card + M.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (Finset.univ.filter fun x : Fin n → Bool => f x = true).card := by rw [hM_card]; omega

/-- `SL ≤_s MODS`: every model list of length `m` yields a valid SLR with `≤ 2 * m` switches. -/
theorem sl_le_mods : AtLeastAsSuccinct slLang modsLang := by
  classical
  refine ⟨2, 1, fun n L hL => ?_⟩
  dsimp only [slLang, modsLang] at L hL ⊢
  let s := fnToSLR (Equiv.refl (Fin n)) (fun x => decide (x ∈ L))
  have hle := fnToSLR_switches_le_two_mul_models (Equiv.refl (Fin n)) (fun x => decide (x ∈ L))
  have hset : (Finset.univ.filter fun x : Fin n → Bool => decide (x ∈ L) = true) = L.toFinset := by
    ext x; simp
  rw [hset, List.toFinset_card_of_nodup hL] at hle
  refine ⟨s, fnToSLR_valid _ _, fun x => evalSLR_fnToSLR _ _ x, ?_⟩
  simp only [SwitchListRep.size, Nat.pow_one]; nlinarith

/-- `SL ≤_s ¬MODS`: symmetric via SLR negation (`negSLR`). -/
theorem sl_le_negMods : AtLeastAsSuccinct slLang negModsLang := by
  classical
  refine ⟨2, 1, fun n L hL => ?_⟩
  dsimp only [slLang, negModsLang] at L hL ⊢
  let base := fnToSLR (Equiv.refl (Fin n)) (fun x => decide (x ∈ L))
  have hle := fnToSLR_switches_le_two_mul_models (Equiv.refl (Fin n)) (fun x => decide (x ∈ L))
  have hset : (Finset.univ.filter fun x : Fin n → Bool => decide (x ∈ L) = true) = L.toFinset := by
    ext x; simp
  rw [hset, List.toFinset_card_of_nodup hL] at hle
  refine ⟨negSLR base, negSLR_valid (fnToSLR_valid _ _), fun x => ?_, ?_⟩
  · rw [evalSLR_negSLR, evalSLR_fnToSLR]
  · simp only [SwitchListRep.size, negSLR, Nat.pow_one]; nlinarith

/-- The `n`-variable disjunction `⋁_{i < n} x_i` (false only on the all-zero vector). -/
def orAllFn (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).any x

/-- `1`-switch SLR for `orAllFn n` (`n ≥ 1`). -/
def orAllSLR (n : Nat) : SwitchListRep n :=
  ⟨Equiv.refl (Fin n), false, if n = 0 then [] else [1]⟩

/-- `orAllSLR n` is valid. -/
theorem orAllSLR_valid (n : Nat) : (orAllSLR n).Valid := by
  unfold orAllSLR SwitchListRep.Valid
  cases n with
  | zero => simp
  | succ m =>
    have h2 : 1 < 2 ^ (m + 1) := by have := Nat.one_le_two_pow (n := m); rw [Nat.pow_succ]; omega
    simp [h2]

/-- `orAllSLR n` computes `orAllFn n`. -/
theorem evalSLR_orAllSLR (n : Nat) (x : Fin n → Bool) :
    evalSLR (orAllSLR n) x = orAllFn n x := by
  cases n with
  | zero => simp [evalSLR, orAllSLR, evalAtIdx, orAllFn]
  | succ m =>
    simp only [evalSLR, orAllSLR, Nat.succ_ne_zero, ↓reduceIte, evalAtIdx, List.foldl_cons,
      List.foldl_nil, Bool.not_false]
    have hzero : vecToNat (Equiv.refl (Fin (m + 1))) x = 0 ↔ ∀ i, x i = false := by
      constructor
      · intro h i
        have := congrFun (natToVec_vecToNat (Equiv.refl (Fin (m + 1))) x) i
        rw [h] at this; simpa [natToVec, natToBits] using this.symm
      · intro hall
        have hx : x = natToVec (Equiv.refl (Fin (m + 1))) 0 :=
          funext fun i => by rw [hall i]; simp [natToVec, natToBits]
        rw [hx, vecToNat_natToVec _ (Nat.two_pow_pos _)]
    by_cases h1 : 1 ≤ vecToNat (Equiv.refl (Fin (m + 1))) x
    · simp only [h1, ↓reduceIte]; symm; unfold orAllFn; rw [List.any_eq_true]
      by_contra hall
      have hfalse : ∀ i, x i = false := fun i => by
        cases hxi : x i
        · rfl
        · exact absurd ⟨i, List.mem_finRange i, hxi⟩ hall
      have := hzero.2 hfalse; omega
    · simp only [h1, ↓reduceIte]; have hz := hzero.1 (by omega)
      symm; unfold orAllFn; rw [List.any_eq_false]; intro i _; simp [hz i]

/-- `orAllFn n` has exactly `2 ^ n - 1` models. -/
theorem card_models_orAllFn (n : Nat) :
    (Finset.univ.filter fun x : Fin n → Bool => orAllFn n x = true).card = 2 ^ n - 1 := by
  classical
  have hset : (Finset.univ.filter fun x : Fin n → Bool => orAllFn n x = true) =
      Finset.univ \ {fun _ : Fin n => false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton,
      orAllFn, List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩ heq; rw [heq] at hi; cases hi
    · intro hne; by_contra hall
      apply hne; funext i
      cases hxi : x i
      · rfl
      · exact absurd ⟨i, List.mem_finRange i, hxi⟩ hall
  rw [hset, Finset.card_sdiff]
  simp [Fintype.card_pi]

private theorem exp_not_le_orAll_poly (C d : Nat)
    (h : ∀ n : Nat, ∃ L : List (Fin n → Bool), L.Nodup ∧
      (∀ x, decide (x ∈ L) = orAllFn n x) ∧
      (1 + L.length) * (n + 1) ≤ C * ((orAllSLR n).size + n + 1) ^ d) : False := by
  classical
  rcases exists_nat_pow_gt_poly (C + 1) 3 3 d with ⟨n, hn⟩
  rcases h n with ⟨L, hL, hev, hsz⟩
  have hset : L.toFinset = Finset.univ.filter fun x : Fin n → Bool => orAllFn n x = true := by
    ext x; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, ← hev x]
    simp
  have hmodels : L.length = 2 ^ n - 1 := by
    rw [← List.toFinset_card_of_nodup hL, hset, card_models_orAllFn]
  have hsw_le : (orAllSLR n).size ≤ 2 * (n + 1) := by
    unfold SwitchListRep.size orAllSLR; split <;> simp
  have hszL : 2 ^ n - 1 ≤ (1 + L.length) * (n + 1) := by rw [hmodels]; nlinarith
  have hpoly : C * ((orAllSLR n).size + n + 1) ^ d ≤ C * (3 * n + 3 + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
  have hpow1 : 1 ≤ (3 * n + 3 + 1) ^ d := Nat.one_le_pow d _ (by omega)
  have hcomb : C * (3 * n + 3 + 1) ^ d + 1 ≤ (C + 1) * (3 * n + 3 + 1) ^ d := by
    have : (C + 1) * (3 * n + 3 + 1) ^ d = C * (3 * n + 3 + 1) ^ d + (3 * n + 3 + 1) ^ d := by ring
    omega
  omega

/-- `MODS ≰_s SL`: witnessed by `orAllFn n` (`1` switch, `2 ^ n - 1` models). -/
theorem mods_not_le_sl : ¬ AtLeastAsSuccinct modsLang slLang := by
  rintro ⟨C, d, h⟩
  refine exp_not_le_orAll_poly C d fun n => ?_
  rcases h n (orAllSLR n) (orAllSLR_valid n) with ⟨L, hL, hev, hsz⟩
  exact ⟨L, hL, fun x => (hev x).trans (evalSLR_orAllSLR n x), hsz⟩

/-- `¬MODS ≰_s SL`: witnessed by `negSLR (orAllSLR n)` (`1` switch, `2 ^ n - 1` non-models). -/
theorem negMods_not_le_sl : ¬ AtLeastAsSuccinct negModsLang slLang := by
  rintro ⟨C, d, h⟩
  refine exp_not_le_orAll_poly C d fun n => ?_
  rcases h n (negSLR (orAllSLR n)) (negSLR_valid (orAllSLR_valid n)) with ⟨L, hL, hev, hsz⟩
  refine ⟨L, hL, fun x => ?_, hsz⟩
  have hx := hev x
  dsimp only [negModsLang, slLang] at hx
  rw [evalSLR_negSLR, evalSLR_orAllSLR] at hx
  exact Bool.not_inj hx

/-- **`Proposition 4` (Čepek–Chromý 2020):** `SL <_s MODS` and `SL <_s ¬MODS`. -/
theorem prop4_sl_lt_mods_and_negMods :
    StrictlyMoreSuccinct slLang modsLang ∧ StrictlyMoreSuccinct slLang negModsLang :=
  ⟨⟨sl_le_mods, mods_not_le_sl⟩, ⟨sl_le_negMods, negMods_not_le_sl⟩⟩

end PNP.CepekChromy20SwitchListCore
