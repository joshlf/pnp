/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resource-Bounded Finite-Injury Priority Framework (Buhrman–Torenvliet 1994, Core 1)

This module lays the concrete computational and priority-engine foundation for formalizing
Harry Buhrman and Leen Torenvliet (1994), *"On the cutting edge of relativization: The resource
bounded injury method"*, *21st International Colloquium on Automata, Languages and Programming
(ICALP '94)*, Lecture Notes in Computer Science **820**, pp. 263–273
(`doi:10.1007/3-540-58201-0_74`).

## Main Components

1. **Binary Words, Self-Delimiting Codecs, Polynomial Bounds, and Constructive Pigeonhole (`Section 1`):**
   Provides self-delimiting word pairings (`unary`, `pairNatWord`, `pairWord`, `pairBit`),
   disjoint tagged oracle namespaces (`tagDiag`, `tagWit`, `tagCode`), padded universal `NP`
   instances (`padNPInstance`, `unpadNPInstance`), polynomial clock algebra (`polyBound`,
   `exists_two_pow_gt_poly`), and the computable unqueried-witness selector (`findUnqueriedWord`).

2. **Concrete Countable Clocked Oracle Machines (`OracleTransducer`, `OracleProg`, `Section 2`):**
   Defines finite-syntax, bijectively enumerable polynomial-time oracle word transducers
   (`OracleTransducer`, `decodeTransducer_encodeTransducer`) and Boolean oracle decision programs
   (`OracleProg`, `decodeProg_encodeProg`) with charged query fuel: every oracle query `q` costs
   `q.length + 1` units of fuel, yielding exact query-count, query-length, polynomial output-length,
   and query-footprint locality (`evalTransducer_congr`, `evalProg_congr`) laws.

3. **Relativized Complexity Classes & Reducibilities (`Section 3`):**
   Defines `InPRel`, `InNPRel`, `InCoNPRel`, `InPNPRel`, `PolyManyOneRel` (`≤_m^{p,O}`),
   `PolyBoundedTTRel` (`≤_{m-tt}^{p,O}`), and `PolyTuringRel` (`≤_T^{p,O}`), proves the universal
   `NP^O`-complete language `univNP` depends strictly on queries shorter than the input
   (`univNP_congr_lt`), and establishes the inclusion and composition hierarchy.

4. **Abstract Resource-Bounded Finite-Injury Priority Engine (`Section 4`):**
   Formalizes `ReqKind`, `Restraint`, `Requirement`, `InjuryStage`, and `PriorityRun`, proving:
   - `bt94_cascading_injury_budget`: cascading priority resets bound actions by `2^k` and injuries
     by `2^k - 1` at every horizon;
   - `bt94_finite_injury_stabilization`: constructive Master Injury Convergence Theorem guaranteeing
     bounded injury count `∑_{j < k} f(j)`, an explicit stabilization stage `s*(k)`, and permanent
     satisfaction in the limit oracle `A = lim_s A_s`;
   - `bt94_limit_oracle_agrees_on_restraint`: restraint-preservation and query-locality transfer
     from stabilized stage `A_s` to the limit oracle `A` for all clocked `OracleProg` and
     `OracleTransducer` evaluations.
-/

set_option autoImplicit false

namespace PNP.BT94

/-- Local non-deprecated positive `if`-reduction lemma. -/
private theorem ite_pos {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

/-- Local non-deprecated negative `if`-reduction lemma. -/
private theorem ite_neg {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-! ## Section 1: Binary Words, Self-Delimiting Codecs, Polynomial Bounds & Pigeonhole -/

/-- Binary words over `{false, true}` used for inputs, witnesses, and oracle queries. -/
abbrev Word := List Bool

/-- Unary self-delimiting prefix `1^n 0` of length `n + 1`. -/
def unary (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading unary prefix `1^n 0`, returning `some (n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]
    rfl

/-- Soundness of `parseUnary`: any word parsing to `(n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    parseUnary w = some (n, rest) → w = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: _, n, rest, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary] at h
    cases hp : parseUnary rs with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := parseUnary_sound rs p.1 p.2 hp
      simp [unary, List.replicate_succ, ih]

/-- Self-delimiting pairing of a natural number and a word: `unary e ++ x`. -/
def pairNatWord (e : Nat) (x : Word) : Word :=
  unary e ++ x

/-- Inverse of `pairNatWord`. -/
def unpairNatWord (z : Word) : Option (Nat × Word) :=
  parseUnary z

/-- Exact length of `pairNatWord e x`. -/
@[simp] theorem pairNatWord_length (e : Nat) (x : Word) :
    (pairNatWord e x).length = e + 1 + x.length := by
  simp [pairNatWord, Nat.add_assoc]

/-- Round-trip law for `pairNatWord` and `unpairNatWord`. -/
@[simp] theorem unpairNatWord_pairNatWord (e : Nat) (x : Word) :
    unpairNatWord (pairNatWord e x) = some (e, x) :=
  parseUnary_unary_append e x

/-- Soundness of `unpairNatWord`. -/
theorem unpairNatWord_sound {z x : Word} {e : Nat} (h : unpairNatWord z = some (e, x)) :
    z = pairNatWord e x :=
  parseUnary_sound z e x h

/-- Injectivity of `pairNatWord` in both coordinates. -/
theorem pairNatWord_injective {e₁ e₂ : Nat} {x₁ x₂ : Word}
    (h : pairNatWord e₁ x₁ = pairNatWord e₂ x₂) : e₁ = e₂ ∧ x₁ = x₂ := by
  have h' := congrArg unpairNatWord h
  simpa using h'

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]
  omega

/-- Round-trip law for `pairWord` and `unpairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_unary_append]
  simp

/-- Soundness of `unpairWord`: `unpairWord z = some (x, y)` implies `z = pairWord x y`. -/
theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary z with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen : (p.2.take p.1).length = p.1 := by simp [Nat.min_eq_left hle]
      rw [parseUnary_sound z p.1 p.2 hp, pairWord, hlen, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Tag a word `u` with a single half-selector bit `b`: `b :: u`. -/
def pairBit (u : Word) (b : Bool) : Word :=
  b :: u

/-- Inverse of `pairBit`. -/
def unpairBit : Word → Option (Word × Bool)
  | [] => none
  | b :: u => some (u, b)

/-- Round-trip law for `pairBit` and `unpairBit`. -/
@[simp] theorem unpairBit_pairBit (u : Word) (b : Bool) :
    unpairBit (pairBit u b) = some (u, b) := rfl

/-- Exact length of `pairBit u b`. -/
@[simp] theorem pairBit_length (u : Word) (b : Bool) :
    (pairBit u b).length = u.length + 1 := rfl

/-- Exact enumeration of all `2 ^ len` binary words of length `len`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | len + 1 =>
    let prev := allWordsOfLen len
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exact cardinality of `allWordsOfLen len`. -/
@[simp] theorem allWordsOfLen_length (len : Nat) :
    (allWordsOfLen len).length = 2 ^ len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp [allWordsOfLen, ih, Nat.pow_succ]
    omega

/-- Membership characterization for `allWordsOfLen len`. -/
theorem mem_allWordsOfLen {len : Nat} {w : Word} :
    w ∈ allWordsOfLen len ↔ w.length = len := by
  induction len generalizing w with
  | zero => simp [allWordsOfLen]
  | succ k ih =>
    cases w with
    | nil => simp [allWordsOfLen]
    | cons b ws => cases b <;> simp [allWordsOfLen, ih]

/-- `allWordsOfLen len` has no duplicate words. -/
theorem allWordsOfLen_nodup (len : Nat) : (allWordsOfLen len).Nodup := by
  induction len with
  | zero => simp [allWordsOfLen]
  | succ k ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp

/-- Helper: if `xs` is duplicate-free and strictly longer than `Q`, some `x ∈ xs` avoids `Q`. -/
private theorem exists_mem_not_mem_of_nodup_gt {α : Type} [DecidableEq α] :
    ∀ (xs Q : List α), xs.Nodup → Q.length < xs.length → ∃ x ∈ xs, x ∉ Q
  | [], _, _, hlt => by simp at hlt
  | a :: xs, Q, hnd, hlt => by
    by_cases ha : a ∈ Q
    · have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ xs := (List.nodup_cons.mp hnd).1
      have hlen : (Q.erase a).length < xs.length := by
        have he := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨x, hx_xs, hx_not⟩ := exists_mem_not_mem_of_nodup_gt xs (Q.erase a) hnd' hlen
      refine ⟨x, List.mem_cons_of_mem a hx_xs, fun hxQ => ?_⟩
      have hne : x ≠ a := fun h => hna (h ▸ hx_xs)
      exact hx_not ((List.mem_erase_of_ne hne).mpr hxQ)
    · exact ⟨a, List.mem_cons_self .., ha⟩

/-- Constructive computable selector returning a length-`n` word `w` whose image `f w` avoids `Q`. -/
def findUnqueriedWord (n : Nat) (f : Word → Word) (Q : List Word) : Word :=
  ((allWordsOfLen n).find? fun w => !Q.contains (f w)).getD (List.replicate n false)

/-- Specification of `findUnqueriedWord`: whenever `Q.length < 2 ^ n` and `f` is injective on
length-`n` words, `findUnqueriedWord n f Q` has length `n` and its `f`-image avoids `Q`. -/
theorem findUnqueriedWord_spec {n : Nat} {f : Word → Word} {Q : List Word}
    (hQ : Q.length < 2 ^ n)
    (hinj : ∀ w₁ w₂ : Word, w₁.length = n → w₂.length = n → f w₁ = f w₂ → w₁ = w₂) :
    (findUnqueriedWord n f Q).length = n ∧ f (findUnqueriedWord n f Q) ∉ Q := by
  have hmap_nd : ((allWordsOfLen n).map f).Nodup := by
    rw [List.nodup_map_iff_inj_on (allWordsOfLen_nodup n)]
    intro w₁ hw₁ w₂ hw₂ heq
    exact hinj w₁ w₂ (mem_allWordsOfLen.mp hw₁) (mem_allWordsOfLen.mp hw₂) heq
  have hlen : Q.length < ((allWordsOfLen n).map f).length := by
    simp [hQ]
  obtain ⟨y, hy_mem, hy_not⟩ := exists_mem_not_mem_of_nodup_gt ((allWordsOfLen n).map f) Q hmap_nd hlen
  rcases List.mem_map.mp hy_mem with ⟨w₀, hw₀_mem, rfl⟩
  have hpred : (!Q.contains (f w₀)) = true := by
    simp [hy_not]
  have hsome : ((allWordsOfLen n).find? fun w => !Q.contains (f w)).isSome = true :=
    List.find?_isSome.mpr ⟨w₀, hw₀_mem, hpred⟩
  cases hf : (allWordsOfLen n).find? (fun w => !Q.contains (f w)) with
  | none =>
    rw [hf] at hsome
    simp at hsome
  | some w =>
    have hw_mem : w ∈ allWordsOfLen n := List.mem_of_find?_eq_some hf
    have hw_pred : (!Q.contains (f w)) = true :=
      List.find?_some (p := fun w => !Q.contains (f w)) hf
    simp only [findUnqueriedWord, hf, Option.getD_some]
    refine ⟨mem_allWordsOfLen.mp hw_mem, ?_⟩
    simpa [List.contains_iff_mem] using hw_pred

/-- Canonical polynomial resource bound `c * (n + 1) ^ k + 1` (always positive). -/
def polyBound (c k n : Nat) : Nat :=
  c * (n + 1) ^ k + 1

/-- Every `polyBound` is strictly positive. -/
theorem polyBound_pos (c k n : Nat) : 0 < polyBound c k n := by
  unfold polyBound; omega

/-- Monotonicity of `polyBound` in `n`. -/
theorem polyBound_mono {c k n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c k n₁ ≤ polyBound c k n₂ := by
  unfold polyBound
  have hp : (n₁ + 1) ^ k ≤ (n₂ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hm : c * (n₁ + 1) ^ k ≤ c * (n₂ + 1) ^ k := Nat.mul_le_mul_left c hp
  omega

/-- Monotonicity of `polyBound` in `(c, k)`. -/
theorem polyBound_le_of_le {c₁ c₂ k₁ k₂ n : Nat} (hc : c₁ ≤ c₂) (hk : k₁ ≤ k₂) :
    polyBound c₁ k₁ n ≤ polyBound c₂ k₂ n := by
  unfold polyBound
  have hp : (n + 1) ^ k₁ ≤ (n + 1) ^ k₂ := Nat.pow_le_pow_right (by omega) hk
  have hm : c₁ * (n + 1) ^ k₁ ≤ c₂ * (n + 1) ^ k₂ := Nat.mul_le_mul hc hp
  omega

/-- Upper-bounding the sum of two `polyBound`s by a single `polyBound`. -/
theorem polyBound_add_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n + polyBound c₂ k₂ n ≤ polyBound (c₁ + c₂ + 1) (max k₁ k₂) n := by
  unfold polyBound
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 1 ≤ (n + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
  have hm1 : c₁ * (n + 1) ^ k₁ ≤ c₁ * (n + 1) ^ max k₁ k₂ := Nat.mul_le_mul_left c₁ h1
  have hm2 : c₂ * (n + 1) ^ k₂ ≤ c₂ * (n + 1) ^ max k₁ k₂ := Nat.mul_le_mul_left c₂ h2
  have hexp : (c₁ + c₂ + 1) * (n + 1) ^ max k₁ k₂ =
      c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ + (n + 1) ^ max k₁ k₂ := by ring
  omega

/-- Upper-bounding the composition of two `polyBound`s by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₂ k₂ (polyBound c₁ k₁ n) ≤
      polyBound (c₂ * (c₁ + 2) ^ k₂) (k₁ * k₂) n := by
  unfold polyBound
  have hbase : c₁ * (n + 1) ^ k₁ + 1 + 1 ≤ (c₁ + 2) * (n + 1) ^ k₁ := by
    have h1 : 1 ≤ (n + 1) ^ k₁ := Nat.one_le_pow _ _ (by omega)
    have : (c₁ + 2) * (n + 1) ^ k₁ = c₁ * (n + 1) ^ k₁ + 2 * (n + 1) ^ k₁ := by ring
    omega
  have hpow : (c₁ * (n + 1) ^ k₁ + 1 + 1) ^ k₂ ≤ ((c₁ + 2) * (n + 1) ^ k₁) ^ k₂ :=
    Nat.pow_le_pow_left hbase k₂
  have hmul : ((c₁ + 2) * (n + 1) ^ k₁) ^ k₂ = (c₁ + 2) ^ k₂ * (n + 1) ^ (k₁ * k₂) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hmul] at hpow
  have hfinal : c₂ * (c₁ * (n + 1) ^ k₁ + 1 + 1) ^ k₂ ≤
      c₂ * ((c₁ + 2) ^ k₂ * (n + 1) ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ hpow
  rw [← Nat.mul_assoc] at hfinal
  omega

/-- Elementary helper: `2 ^ m > m` for all `m`. -/
private theorem lt_two_pow (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Exponential domination of any polynomial bound: for any `c, k, B, M`, there exists `n ≥ B`
with `M * polyBound c k n + 2 < 2 ^ n`. -/
theorem exists_two_pow_gt_poly (M c k B : Nat) :
    ∃ n : Nat, B ≤ n ∧ M * polyBound c k n + 2 < 2 ^ n := by
  -- Use `n = 2 ^ r` with `r` large enough so `(n + 1) ≤ 2 ^ (r + 1)` and `2 ^ r` dominates `(r+1)*k + ...`.
  let d := M * c + M + 4
  let r := max (B + 1) (max (d + 2) (2 * (k + 1) + 4))
  refine ⟨2 ^ r, ?_, ?_⟩
  · have h1 : r < 2 ^ r := lt_two_pow r
    have h2 : B + 1 ≤ r := le_max_left _ _
    omega
  · have hr_d : d + 2 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr_k : 2 * (k + 1) + 4 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    have hbase : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow : (2 ^ r + 1) ^ k ≤ 2 ^ ((r + 1) * k) := by
      calc (2 ^ r + 1) ^ k ≤ (2 ^ (r + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ ((r + 1) * k) := by rw [← Nat.pow_mul]
    have hd_lt : d < 2 ^ d := lt_two_pow d
    have hlin : M * polyBound c k (2 ^ r) + 2 ≤ d * (2 ^ r + 1) ^ k := by
      unfold polyBound
      have hp1 : 1 ≤ (2 ^ r + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      have hexp : d * (2 ^ r + 1) ^ k =
          M * c * (2 ^ r + 1) ^ k + M * (2 ^ r + 1) ^ k + 4 * (2 ^ r + 1) ^ k := by
        dsimp [d]; ring
      have hmul_eq : M * (c * (2 ^ r + 1) ^ k + 1) = M * c * (2 ^ r + 1) ^ k + M := by ring
      have hm_le : M ≤ M * (2 ^ r + 1) ^ k := by
        simpa using Nat.mul_le_mul_left M hp1
      omega
    have hstep2 : d * (2 ^ r + 1) ^ k < 2 ^ (d + (r + 1) * k) := by
      calc d * (2 ^ r + 1) ^ k
          ≤ d * 2 ^ ((r + 1) * k) := Nat.mul_le_mul_left d hpow
        _ < 2 ^ d * 2 ^ ((r + 1) * k) := Nat.mul_lt_mul_of_pos_right hd_lt (Nat.two_pow_pos _)
        _ = 2 ^ (d + (r + 1) * k) := by rw [← Nat.pow_add]
    have hexp_le : d + (r + 1) * k ≤ 2 ^ r := by
      -- Prove `r * (r + 1) ≤ 2 ^ r` for `r ≥ 6`, and bound `d + (r + 1) * k ≤ r * (r + 1)`.
      have hsq : ∀ m : Nat, 6 ≤ m → m * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ t ih =>
          by_cases ht : 6 ≤ t
          · have iht := ih ht
            rw [Nat.pow_succ]
            have hstep : (t + 1) * (t + 1 + 1) ≤ 2 * (t * (t + 1)) := by
              have h1 : t * (t + 1) = t * t + t := by ring
              have h2 : (t + 1) * (t + 1 + 1) = t * t + 3 * t + 2 := by ring
              nlinarith
            have h2pow : 2 * (t * (t + 1)) ≤ 2 ^ t * 2 := by omega
            omega
          · have ht5 : t = 5 := by omega
            subst ht5
            decide
      have hr6 : 6 ≤ r := by omega
      have hrr : r * (r + 1) ≤ 2 ^ r := hsq r hr6
      have hdk : d + (r + 1) * k ≤ r * (r + 1) := by
        have hd_r : d ≤ r := by omega
        have hk_r : k + 1 ≤ r := by omega
        have h1 : (r + 1) * (k + 1) ≤ (r + 1) * r := Nat.mul_le_mul_left (r + 1) hk_r
        have h2 : (r + 1) * (k + 1) = (r + 1) * k + (r + 1) := by ring
        have h3 : (r + 1) * r = r * (r + 1) := Nat.mul_comm _ _
        omega
      omega
    have hpow2 : 2 ^ (d + (r + 1) * k) ≤ 2 ^ (2 ^ r) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    omega

/-! ### Tagged Oracle Namespaces & Universal `NP` Padded Instances -/

/-- Oracle query address for the `P^O ≠ NP^O` unary diagonalization lane: `0 :: 0 :: w`. -/
def tagDiag (w : Word) : Word :=
  false :: false :: w

/-- Oracle query address for the `≤_m^{p,O}` / `≤_{1-tt}^{p,O}` witness lane: `0 :: 1 :: pairNatWord n w`. -/
def tagWit (n : Nat) (w : Word) : Word :=
  false :: true :: pairNatWord n w

/-- Oracle query address for the global 2-half `NP^O` coding set: `1 :: b :: pairWord u w`. -/
def tagCode (u : Word) (b : Bool) (w : Word) : Word :=
  true :: b :: pairWord u w

/-- Exact length of `tagDiag w`. -/
@[simp] theorem tagDiag_length (w : Word) : (tagDiag w).length = w.length + 2 := by
  simp [tagDiag]

/-- Exact length of `tagWit n w`. -/
@[simp] theorem tagWit_length (n : Nat) (w : Word) :
    (tagWit n w).length = n + w.length + 3 := by
  simp [tagWit, pairNatWord_length]
  omega

/-- Exact length of `tagCode u b w`. -/
@[simp] theorem tagCode_length (u : Word) (b : Bool) (w : Word) :
    (tagCode u b w).length = 2 * u.length + w.length + 3 := by
  simp [tagCode, pairWord_length]

/-- Injectivity of `tagDiag`. -/
theorem tagDiag_injective {w₁ w₂ : Word} (h : tagDiag w₁ = tagDiag w₂) : w₁ = w₂ := by
  simpa [tagDiag] using h

/-- Injectivity of `tagWit` in both coordinates. -/
theorem tagWit_injective {n₁ n₂ : Nat} {w₁ w₂ : Word} (h : tagWit n₁ w₁ = tagWit n₂ w₂) :
    n₁ = n₂ ∧ w₁ = w₂ := by
  simp only [tagWit, List.cons.injEq, true_and] at h
  exact pairNatWord_injective h

/-- Injectivity of `tagCode` in all three coordinates. -/
theorem tagCode_injective {u₁ u₂ w₁ w₂ : Word} {b₁ b₂ : Bool}
    (h : tagCode u₁ b₁ w₁ = tagCode u₂ b₂ w₂) : u₁ = u₂ ∧ b₁ = b₂ ∧ w₁ = w₂ := by
  simp only [tagCode, List.cons.injEq, true_and] at h
  rcases h with ⟨hb, hp⟩
  rcases pairWord_injective hp with ⟨hu, hw⟩
  exact ⟨hu, hb, hw⟩

/-- Disjointness of `tagDiag` and `tagWit`. -/
theorem tagDiag_ne_tagWit (w₁ : Word) (n : Nat) (w₂ : Word) :
    tagDiag w₁ ≠ tagWit n w₂ := by
  simp [tagDiag, tagWit]

/-- Disjointness of `tagDiag` and `tagCode`. -/
theorem tagDiag_ne_tagCode (w₁ u : Word) (b : Bool) (w₂ : Word) :
    tagDiag w₁ ≠ tagCode u b w₂ := by
  simp [tagDiag, tagCode]

/-- Disjointness of `tagWit` and `tagCode`. -/
theorem tagWit_ne_tagCode (n : Nat) (w₁ u : Word) (b : Bool) (w₂ : Word) :
    tagWit n w₁ ≠ tagCode u b w₂ := by
  simp [tagWit, tagCode]

/-- Padded universal `NP^O` instance encoding `(progCode, c_t, k_t, c_w, k_w, x, padLen)`. -/
def padNPInstance (progCode c_t k_t c_w k_w : Nat) (x : Word) (padLen : Nat) : Word :=
  pairNatWord (Nat.pair progCode (Nat.pair c_t (Nat.pair k_t (Nat.pair c_w k_w))))
    (pairWord x (List.replicate padLen true))

/-- Decode a padded universal `NP^O` instance into `(progCode, c_t, k_t, c_w, k_w, x, padLen)`. -/
def unpadNPInstance (z : Word) : Option (Nat × Nat × Nat × Nat × Nat × Word × Nat) :=
  match unpairNatWord z with
  | none => none
  | some (hdr, rest) =>
    match unpairWord rest with
    | none => none
    | some (x, pad) =>
      let p1 := Nat.unpair hdr
      let p2 := Nat.unpair p1.2
      let p3 := Nat.unpair p2.2
      let p4 := Nat.unpair p3.2
      some (p1.1, p2.1, p3.1, p4.1, p4.2, x, pad.length)

/-- Round-trip law for `padNPInstance` and `unpadNPInstance`. -/
@[simp] theorem unpadNPInstance_padNPInstance (progCode c_t k_t c_w k_w : Nat)
    (x : Word) (padLen : Nat) :
    unpadNPInstance (padNPInstance progCode c_t k_t c_w k_w x padLen) =
      some (progCode, c_t, k_t, c_w, k_w, x, padLen) := by
  simp [unpadNPInstance, padNPInstance, Nat.unpair_pair]

/-- Exact length of `padNPInstance`. -/
@[simp] theorem padNPInstance_length (progCode c_t k_t c_w k_w : Nat)
    (x : Word) (padLen : Nat) :
    (padNPInstance progCode c_t k_t c_w k_w x padLen).length =
      Nat.pair progCode (Nat.pair c_t (Nat.pair k_t (Nat.pair c_w k_w))) +
        2 * x.length + padLen + 2 := by
  simp [padNPInstance, pairNatWord_length, pairWord_length]
  omega

/-- Strict length bound: any successfully unpacked `padLen` is strictly smaller than `z.length`. -/
theorem unpadNPInstance_padLen_lt {z x : Word} {progCode c_t k_t c_w k_w padLen : Nat}
    (h : unpadNPInstance z = some (progCode, c_t, k_t, c_w, k_w, x, padLen)) :
    padLen < z.length := by
  unfold unpadNPInstance at h
  cases h1 : unpairNatWord z with
  | none => simp [h1] at h
  | some p =>
    simp only [h1] at h
    cases h2 : unpairWord p.2 with
    | none => simp [h2] at h
    | some q =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, _, _, _, _, rfl⟩
      have hz := unpairNatWord_sound h1
      have hp := unpairWord_sound h2
      rw [hz, hp, pairNatWord_length, pairWord_length]
      omega

/-- Bijective encoding of `List Nat` into `Nat` via Cantor pairing. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Inverse decoding of `Nat` into `List Nat`. -/
def decodeNatList (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else
    let p := Nat.unpair (n - 1)
    have hlt : p.2 < n := by
      have hle : p.2 ≤ n - 1 := Nat.unpair_right_le (n - 1)
      omega
    p.1 :: decodeNatList p.2
termination_by n

/-- Round-trip law for `encodeNatList` and `decodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List Nat) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => simp [encodeNatList, decodeNatList]
  | cons a as ih =>
    rw [encodeNatList, decodeNatList]
    simp [Nat.unpair_pair, ih]

/-- Bijective encoding of `Word` (`List Bool`) into `Nat`. -/
def encodeWord (w : Word) : Nat :=
  encodeNatList (w.map fun b => if b then 1 else 0)

/-- Inverse decoding of `Nat` into `Word`. -/
def decodeWord (n : Nat) : Word :=
  (decodeNatList n).map fun k => k != 0

/-- Round-trip law for `encodeWord` and `decodeWord`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) :
    decodeWord (encodeWord w) = w := by
  unfold decodeWord encodeWord
  rw [decodeNatList_encodeNatList, List.map_map]
  have hid : ((fun k => k != 0) ∘ fun b => if b then 1 else 0) = id := by
    funext b; cases b <;> rfl
  simp [hid]

/-! ## Section 2: Concrete Countable Clocked Oracle Transducers & Decision Programs -/

/-- Concrete finite-syntax clocked polynomial-time oracle word transducer AST.
Supports identity, constants, bit-tagging, universal `NP` instance padding, composition,
adaptive oracle-query branching, left-join oracle lifting, and explicit polynomial fuel caps. -/
inductive OracleTransducer where
  -- Return the input word unchanged.
  | idT
  -- Return a constant word `w₀`.
  | constT (w₀ : Word)
  -- Prepend bit `b` to the output of `t`.
  | prependBit (b : Bool) (t : OracleTransducer)
  -- Pad input `x` into a universal `NP` instance for `(progCode, c_t, k_t, c_w, k_w)`.
  | padUniversalT (progCode c_t k_t c_w k_w : Nat)
  -- Sequentially compose `t₂ ∘ t₁`.
  | compT (t₂ t₁ : OracleTransducer)
  -- Compute query `qT x`, query the oracle (charged `|q| + 1`), and branch to `tTrue`/`tFalse`.
  | queryBranchT (qT tTrue tFalse : OracleTransducer)
  -- Evaluate `t` against the left half `fun q => O (false :: q)` of a joined oracle.
  | onLeftT (t : OracleTransducer)
  -- Cap the fuel passed to `t` at `polyBound c k x.length`.
  | withFuelT (c k : Nat) (t : OracleTransducer)
  deriving DecidableEq, Repr

/-- Encode a 5-tuple of natural numbers into `Nat`. -/
def encodeNat5 (a b c d e : Nat) : Nat :=
  Nat.pair a (Nat.pair b (Nat.pair c (Nat.pair d e)))

/-- Decode a 5-tuple of natural numbers from `Nat`. -/
def decodeNat5 (n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let p1 := Nat.unpair n
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  (p1.1, p2.1, p3.1, p4.1, p4.2)

/-- Round-trip law for `encodeNat5` and `decodeNat5`. -/
@[simp] theorem decodeNat5_encodeNat5 (a b c d e : Nat) :
    decodeNat5 (encodeNat5 a b c d e) = (a, b, c, d, e) := by
  simp [decodeNat5, encodeNat5, Nat.unpair_pair]

/-- Bijective encoding of `OracleTransducer` into `Nat`. -/
def encodeTransducer : OracleTransducer → Nat
  | .idT => 0
  | .constT w₀ => 8 * (encodeWord w₀ + 1) + 1
  | .prependBit b t => 8 * (Nat.pair (if b then 1 else 0) (encodeTransducer t) + 1) + 2
  | .padUniversalT p ct kt cw kw => 8 * (encodeNat5 p ct kt cw kw + 1) + 3
  | .compT t₂ t₁ => 8 * (Nat.pair (encodeTransducer t₂) (encodeTransducer t₁) + 1) + 4
  | .queryBranchT qT tT tF =>
    8 * (Nat.pair (encodeTransducer qT) (Nat.pair (encodeTransducer tT) (encodeTransducer tF)) + 1) + 5
  | .onLeftT t => 8 * (encodeTransducer t + 1) + 6
  | .withFuelT c k t => 8 * (Nat.pair c (Nat.pair k (encodeTransducer t)) + 1) + 7

/-- Inverse decoding of `Nat` into `OracleTransducer`. -/
def decodeTransducer (n : Nat) : OracleTransducer :=
  match n % 8 with
  | 0 => .idT
  | 1 => .constT (decodeWord (n / 8 - 1))
  | 2 =>
    if h : n / 8 = 0 then .idT
    else
      let p := Nat.unpair (n / 8 - 1)
      have _hlt : p.2 < n := by
        have hle : p.2 ≤ n / 8 - 1 := Nat.unpair_right_le (n / 8 - 1)
        omega
      .prependBit (p.1 != 0) (decodeTransducer p.2)
  | 3 =>
    let (p, ct, kt, cw, kw) := decodeNat5 (n / 8 - 1)
    .padUniversalT p ct kt cw kw
  | 4 =>
    if h : n / 8 = 0 then .idT
    else
      let p := Nat.unpair (n / 8 - 1)
      have _h1 : p.1 < n := by
        have hle : p.1 ≤ n / 8 - 1 := Nat.unpair_left_le (n / 8 - 1)
        omega
      have _h2 : p.2 < n := by
        have hle : p.2 ≤ n / 8 - 1 := Nat.unpair_right_le (n / 8 - 1)
        omega
      .compT (decodeTransducer p.1) (decodeTransducer p.2)
  | 5 =>
    if h : n / 8 = 0 then .idT
    else
      let p1 := Nat.unpair (n / 8 - 1)
      let p2 := Nat.unpair p1.2
      have _h1 : p1.1 < n := by
        have hle : p1.1 ≤ n / 8 - 1 := Nat.unpair_left_le (n / 8 - 1)
        omega
      have _h2 : p2.1 < n := by
        have hle1 : p2.1 ≤ p1.2 := Nat.unpair_left_le p1.2
        have hle2 : p1.2 ≤ n / 8 - 1 := Nat.unpair_right_le (n / 8 - 1)
        omega
      have _h3 : p2.2 < n := by
        have hle1 : p2.2 ≤ p1.2 := Nat.unpair_right_le p1.2
        have hle2 : p1.2 ≤ n / 8 - 1 := Nat.unpair_right_le (n / 8 - 1)
        omega
      .queryBranchT (decodeTransducer p1.1) (decodeTransducer p2.1) (decodeTransducer p2.2)
  | 6 =>
    if h : n / 8 = 0 then .idT
    else
      have _h1 : n / 8 - 1 < n := by omega
      .onLeftT (decodeTransducer (n / 8 - 1))
  | _ =>
    if h : n / 8 = 0 then .idT
    else
      let p1 := Nat.unpair (n / 8 - 1)
      let p2 := Nat.unpair p1.2
      have _h1 : p2.2 < n := by
        have hle1 : p2.2 ≤ p1.2 := Nat.unpair_right_le p1.2
        have hle2 : p1.2 ≤ n / 8 - 1 := Nat.unpair_right_le (n / 8 - 1)
        omega
      .withFuelT p1.1 p2.1 (decodeTransducer p2.2)
termination_by n

/-- Round-trip law: `decodeTransducer (encodeTransducer t) = t`. -/
@[simp] theorem decodeTransducer_encodeTransducer (t : OracleTransducer) :
    decodeTransducer (encodeTransducer t) = t := by
  induction t with
  | idT => simp [encodeTransducer, decodeTransducer]
  | constT w₀ =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (encodeWord w₀ + 1) + 1) % 8 = 1 := by omega
    have hd : (8 * (encodeWord w₀ + 1) + 1) / 8 - 1 = encodeWord w₀ := by omega
    simp [hm, hd]
  | prependBit b t ih =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (Nat.pair (if b then 1 else 0) (encodeTransducer t) + 1) + 2) % 8 = 2 := by omega
    have hd0 : (8 * (Nat.pair (if b then 1 else 0) (encodeTransducer t) + 1) + 2) / 8 ≠ 0 := by omega
    have hd : (8 * (Nat.pair (if b then 1 else 0) (encodeTransducer t) + 1) + 2) / 8 - 1 =
        Nat.pair (if b then 1 else 0) (encodeTransducer t) := by omega
    simp only [hm, hd0, ↓reduceDIte, hd, Nat.unpair_pair, ih]
    cases b <;> rfl
  | padUniversalT p ct kt cw kw =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (encodeNat5 p ct kt cw kw + 1) + 3) % 8 = 3 := by omega
    have hd : (8 * (encodeNat5 p ct kt cw kw + 1) + 3) / 8 - 1 = encodeNat5 p ct kt cw kw := by omega
    simp [hm, hd]
  | compT t₂ t₁ ih₂ ih₁ =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (Nat.pair (encodeTransducer t₂) (encodeTransducer t₁) + 1) + 4) % 8 = 4 := by omega
    have hd0 : (8 * (Nat.pair (encodeTransducer t₂) (encodeTransducer t₁) + 1) + 4) / 8 ≠ 0 := by omega
    have hd : (8 * (Nat.pair (encodeTransducer t₂) (encodeTransducer t₁) + 1) + 4) / 8 - 1 =
        Nat.pair (encodeTransducer t₂) (encodeTransducer t₁) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ih₂, ih₁]
  | queryBranchT qT tT tF ihq iht ihf =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (Nat.pair (encodeTransducer qT)
        (Nat.pair (encodeTransducer tT) (encodeTransducer tF)) + 1) + 5) % 8 = 5 := by omega
    have hd0 : (8 * (Nat.pair (encodeTransducer qT)
        (Nat.pair (encodeTransducer tT) (encodeTransducer tF)) + 1) + 5) / 8 ≠ 0 := by omega
    have hd : (8 * (Nat.pair (encodeTransducer qT)
        (Nat.pair (encodeTransducer tT) (encodeTransducer tF)) + 1) + 5) / 8 - 1 =
        Nat.pair (encodeTransducer qT) (Nat.pair (encodeTransducer tT) (encodeTransducer tF)) := by
      omega
    simp [hm, hd0, hd, Nat.unpair_pair, ihq, iht, ihf]
  | onLeftT t ih =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (encodeTransducer t + 1) + 6) % 8 = 6 := by omega
    have hd0 : (8 * (encodeTransducer t + 1) + 6) / 8 ≠ 0 := by omega
    have hd : (8 * (encodeTransducer t + 1) + 6) / 8 - 1 = encodeTransducer t := by omega
    simp [hm, hd0, hd, ih]
  | withFuelT c k t ih =>
    rw [encodeTransducer, decodeTransducer]
    have hm : (8 * (Nat.pair c (Nat.pair k (encodeTransducer t)) + 1) + 7) % 8 = 7 := by omega
    have hd0 : (8 * (Nat.pair c (Nat.pair k (encodeTransducer t)) + 1) + 7) / 8 ≠ 0 := by omega
    have hd : (8 * (Nat.pair c (Nat.pair k (encodeTransducer t)) + 1) + 7) / 8 - 1 =
        Nat.pair c (Nat.pair k (encodeTransducer t)) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ih]

/-- Structural recursive evaluator for `OracleTransducer` returning `(output, queriesMade, remFuel)`.
Every oracle query `q` requires `q.length + 1 ≤ curFuel` and deducts `q.length + 1` fuel. -/
private def evalTransducerAux : OracleTransducer → (Word → Bool) → Nat → Word → Word × List Word × Nat
  | .idT, _, fuel, x => (x, [], fuel)
  | .constT w₀, _, fuel, _ => (w₀, [], fuel)
  | .prependBit b t, O, fuel, x =>
    let r := evalTransducerAux t O fuel x
    (b :: r.1, r.2.1, r.2.2)
  | .padUniversalT p ct kt cw kw, _, fuel, x =>
    let padLen := max (polyBound ct kt x.length) (polyBound cw kw x.length)
    (padNPInstance p ct kt cw kw x padLen, [], fuel)
  | .compT t₂ t₁, O, fuel, x =>
    let r₁ := evalTransducerAux t₁ O fuel x
    let r₂ := evalTransducerAux t₂ O r₁.2.2 r₁.1
    (r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2)
  | .queryBranchT qT tT tF, O, fuel, x =>
    let r₀ := evalTransducerAux qT O fuel x
    if r₀.1.length + 1 ≤ r₀.2.2 then
      let rem₁ := r₀.2.2 - (r₀.1.length + 1)
      let r₁ := if O r₀.1 then evalTransducerAux tT O rem₁ x else evalTransducerAux tF O rem₁ x
      (r₁.1, r₀.2.1 ++ r₀.1 :: r₁.2.1, r₁.2.2)
    else
      ([], r₀.2.1, 0)
  | .onLeftT t, O, fuel, x =>
    let r := evalTransducerAux t (fun q => O (false :: q)) (fuel / 2) x
    let spent := fuel / 2 - r.2.2
    (r.1, r.2.1.map (false :: ·), fuel - 2 * spent)
  | .withFuelT c k t, O, fuel, x =>
    let cap := min fuel (polyBound c k x.length)
    let r := evalTransducerAux t O cap x
    (r.1, r.2.1, fuel - (cap - r.2.2))

/-- Charged evaluation of an `OracleTransducer` returning `(output, queriesMade, remFuel)`. -/
def evalTransducer (O : Word → Bool) (fuel : Nat) (t : OracleTransducer) (x : Word) :
    Word × List Word × Nat :=
  evalTransducerAux t O fuel x

/-- Reduction equation for `evalTransducer` on `.idT`. -/
@[simp] theorem evalTransducer_idT (O : Word → Bool) (fuel : Nat) (x : Word) :
    evalTransducer O fuel .idT x = (x, [], fuel) := rfl

/-- Reduction equation for `evalTransducer` on `.constT`. -/
@[simp] theorem evalTransducer_constT (O : Word → Bool) (fuel : Nat) (w₀ x : Word) :
    evalTransducer O fuel (.constT w₀) x = (w₀, [], fuel) := rfl

/-- Reduction equation for `evalTransducer` on `.prependBit`. -/
@[simp] theorem evalTransducer_prependBit (O : Word → Bool) (fuel : Nat) (b : Bool)
    (t : OracleTransducer) (x : Word) :
    evalTransducer O fuel (.prependBit b t) x =
      let r := evalTransducer O fuel t x
      (b :: r.1, r.2.1, r.2.2) := rfl

/-- Reduction equation for `evalTransducer` on `.padUniversalT`. -/
@[simp] theorem evalTransducer_padUniversalT (O : Word → Bool) (fuel p ct kt cw kw : Nat) (x : Word) :
    evalTransducer O fuel (.padUniversalT p ct kt cw kw) x =
      (padNPInstance p ct kt cw kw x (max (polyBound ct kt x.length) (polyBound cw kw x.length)),
        [], fuel) := rfl

/-- Reduction equation for `evalTransducer` on `.compT`. -/
@[simp] theorem evalTransducer_compT (O : Word → Bool) (fuel : Nat)
    (t₂ t₁ : OracleTransducer) (x : Word) :
    evalTransducer O fuel (.compT t₂ t₁) x =
      let r₁ := evalTransducer O fuel t₁ x
      let r₂ := evalTransducer O r₁.2.2 t₂ r₁.1
      (r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2) := rfl

/-- Reduction equation for `evalTransducer` on `.queryBranchT`. -/
@[simp] theorem evalTransducer_queryBranchT (O : Word → Bool) (fuel : Nat)
    (qT tT tF : OracleTransducer) (x : Word) :
    evalTransducer O fuel (.queryBranchT qT tT tF) x =
      let r₀ := evalTransducer O fuel qT x
      if r₀.1.length + 1 ≤ r₀.2.2 then
        let rem₁ := r₀.2.2 - (r₀.1.length + 1)
        let r₁ := if O r₀.1 then evalTransducer O rem₁ tT x else evalTransducer O rem₁ tF x
        (r₁.1, r₀.2.1 ++ r₀.1 :: r₁.2.1, r₁.2.2)
      else ([], r₀.2.1, 0) := rfl

/-- Reduction equation for `evalTransducer` on `.onLeftT`. -/
@[simp] theorem evalTransducer_onLeftT (O : Word → Bool) (fuel : Nat)
    (t : OracleTransducer) (x : Word) :
    evalTransducer O fuel (.onLeftT t) x =
      let r := evalTransducer (fun q => O (false :: q)) (fuel / 2) t x
      let spent := fuel / 2 - r.2.2
      (r.1, r.2.1.map (false :: ·), fuel - 2 * spent) := rfl

/-- Reduction equation for `evalTransducer` on `.withFuelT`. -/
@[simp] theorem evalTransducer_withFuelT (O : Word → Bool) (fuel c k : Nat)
    (t : OracleTransducer) (x : Word) :
    evalTransducer O fuel (.withFuelT c k t) x =
      let cap := min fuel (polyBound c k x.length)
      let r := evalTransducer O cap t x
      (r.1, r.2.1, fuel - (cap - r.2.2)) := rfl

/-- Output word of `evalTransducer`. -/
def evalTransducerOut (O : Word → Bool) (fuel : Nat) (t : OracleTransducer) (x : Word) : Word :=
  (evalTransducer O fuel t x).1

/-- List of oracle queries issued during `evalTransducer`. -/
def evalTransducerQueries (O : Word → Bool) (fuel : Nat) (t : OracleTransducer) (x : Word) :
    List Word :=
  (evalTransducer O fuel t x).2.1

/-- Remaining fuel never exceeds initial fuel, and `queries.length + remFuel ≤ fuel`. -/
theorem evalTransducer_fuel_inv (O : Word → Bool) (t : OracleTransducer) :
    ∀ (fuel : Nat) (x : Word),
      let r := evalTransducer O fuel t x
      r.2.2 ≤ fuel ∧ r.2.1.length + r.2.2 ≤ fuel := by
  induction t generalizing O with
  | idT => intro fuel x; simp
  | constT w₀ => intro fuel x; simp
  | prependBit b t ih => intro fuel x; simpa using ih O fuel x
  | padUniversalT p ct kt cw kw => intro fuel x; simp
  | compT t₂ t₁ ih₂ ih₁ =>
    intro fuel x
    simp only [evalTransducer_compT, List.length_append]
    have h1 := ih₁ O fuel x
    have h2 := ih₂ O (evalTransducer O fuel t₁ x).2.2 (evalTransducer O fuel t₁ x).1
    omega
  | queryBranchT qT tT tF ihq iht ihf =>
    intro fuel x
    simp only [evalTransducer_queryBranchT]
    have h0 := ihq O fuel x
    split_ifs with hle hO
    · have h1 := iht O ((evalTransducer O fuel qT x).2.2 -
          ((evalTransducer O fuel qT x).1.length + 1)) x
      simp only [List.length_append, List.length_cons]
      omega
    · have h1 := ihf O ((evalTransducer O fuel qT x).2.2 -
          ((evalTransducer O fuel qT x).1.length + 1)) x
      simp only [List.length_append, List.length_cons]
      omega
    · simp only []
      omega
  | onLeftT t ih =>
    intro fuel x
    simp only [evalTransducer_onLeftT, List.length_map]
    have h := ih (fun q => O (false :: q)) (fuel / 2) x
    omega
  | withFuelT c k t ih =>
    intro fuel x
    simp only [evalTransducer_withFuelT]
    have h := ih O (min fuel (polyBound c k x.length)) x
    have hmin : min fuel (polyBound c k x.length) ≤ fuel := Nat.min_le_left _ _
    omega

/-- Query-count bound: `evalTransducer` makes at most `fuel` oracle queries. -/
theorem evalTransducer_queries_length_le (O : Word → Bool) (fuel : Nat)
    (t : OracleTransducer) (x : Word) :
    (evalTransducerQueries O fuel t x).length ≤ fuel := by
  have h := evalTransducer_fuel_inv O t fuel x
  unfold evalTransducerQueries
  omega

/-- Query-length bound: every query made by `evalTransducer` has length strictly less than `fuel`. -/
theorem evalTransducer_query_length_lt (O : Word → Bool) (t : OracleTransducer) :
    ∀ (fuel : Nat) (x q : Word), q ∈ evalTransducerQueries O fuel t x → q.length < fuel := by
  induction t generalizing O with
  | idT => intro fuel x q hq; simp [evalTransducerQueries] at hq
  | constT w₀ => intro fuel x q hq; simp [evalTransducerQueries] at hq
  | prependBit b t ih =>
    intro fuel x q hq
    exact ih O fuel x q (by simpa [evalTransducerQueries] using hq)
  | padUniversalT p ct kt cw kw =>
    intro fuel x q hq; simp [evalTransducerQueries] at hq
  | compT t₂ t₁ ih₂ ih₁ =>
    intro fuel x q hq
    simp only [evalTransducerQueries, evalTransducer_compT, List.mem_append] at hq
    have h1 := (evalTransducer_fuel_inv O t₁ fuel x).1
    rcases hq with hq₁ | hq₂
    · exact ih₁ O fuel x q hq₁
    · exact Nat.lt_of_lt_of_le (ih₂ O _ _ q hq₂) h1
  | queryBranchT qT tT tF ihq iht ihf =>
    intro fuel x q hq
    simp only [evalTransducerQueries, evalTransducer_queryBranchT] at hq
    have h0 := (evalTransducer_fuel_inv O qT fuel x).1
    split_ifs at hq with hle hO
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq₀ | rfl | hq₁
      · exact ihq O fuel x q hq₀
      · omega
      · have hlt := iht O _ x q hq₁
        omega
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq₀ | rfl | hq₁
      · exact ihq O fuel x q hq₀
      · omega
      · have hlt := ihf O _ x q hq₁
        omega
    · exact ihq O fuel x q hq
  | onLeftT t ih =>
    intro fuel x q hq
    simp only [evalTransducerQueries, evalTransducer_onLeftT, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    have hlt := ih (fun q => O (false :: q)) (fuel / 2) x q₀ hq₀
    simp only [List.length_cons]
    omega
  | withFuelT c k t ih =>
    intro fuel x q hq
    simp only [evalTransducerQueries, evalTransducer_withFuelT] at hq
    have hlt := ih O (min fuel (polyBound c k x.length)) x q hq
    have hmin : min fuel (polyBound c k x.length) ≤ fuel := Nat.min_le_left _ _
    omega

/-- Query-footprint locality for `OracleTransducer`: agreeing on every queried string preserves
output, query trace, and remaining fuel identically. -/
theorem evalTransducer_congr (t : OracleTransducer) :
    ∀ (O₁ O₂ : Word → Bool) (fuel : Nat) (x : Word),
      (∀ q ∈ evalTransducerQueries O₁ fuel t x, O₁ q = O₂ q) →
      evalTransducer O₁ fuel t x = evalTransducer O₂ fuel t x := by
  induction t with
  | idT => intro _ _ _ _ _; rfl
  | constT w₀ => intro _ _ _ _ _; rfl
  | prependBit b t ih =>
    intro O₁ O₂ fuel x hag
    simp only [evalTransducer_prependBit]
    rw [ih O₁ O₂ fuel x (by simpa [evalTransducerQueries] using hag)]
  | padUniversalT p ct kt cw kw => intro _ _ _ _ _; rfl
  | compT t₂ t₁ ih₂ ih₁ =>
    intro O₁ O₂ fuel x hag
    simp only [evalTransducerQueries, evalTransducer_compT, List.mem_append] at hag
    have h1 := ih₁ O₁ O₂ fuel x (fun q hq => hag q (Or.inl hq))
    have h2 := ih₂ O₁ O₂ (evalTransducer O₁ fuel t₁ x).2.2 (evalTransducer O₁ fuel t₁ x).1
      (fun q hq => hag q (Or.inr hq))
    simp only [evalTransducer_compT]
    rw [← h1, h2]
  | queryBranchT qT tT tF ihq iht ihf =>
    intro O₁ O₂ fuel x hag
    simp only [evalTransducerQueries, evalTransducer_queryBranchT] at hag
    by_cases hle : (evalTransducer O₁ fuel qT x).1.length + 1 ≤ (evalTransducer O₁ fuel qT x).2.2
    · simp only [hle, ↓reduceIte] at hag
      have hag₀ : ∀ q ∈ evalTransducerQueries O₁ fuel qT x, O₁ q = O₂ q := fun q hq => by
        unfold evalTransducerQueries at hq
        exact hag q (by simp [hq])
      have hqeq := ihq O₁ O₂ fuel x hag₀
      have hOeq : O₁ (evalTransducer O₁ fuel qT x).1 = O₂ (evalTransducer O₁ fuel qT x).1 :=
        hag _ (by simp)
      cases hval : O₁ (evalTransducer O₁ fuel qT x).1 with
      | true =>
        have hag₁ : ∀ q ∈ evalTransducerQueries O₁
            ((evalTransducer O₁ fuel qT x).2.2 - ((evalTransducer O₁ fuel qT x).1.length + 1))
            tT x, O₁ q = O₂ q := fun q hq => by
          unfold evalTransducerQueries at hq
          exact hag q (by simp [hval, hq])
        have hteq := iht O₁ O₂ _ x hag₁
        simp only [evalTransducer_queryBranchT, ← hqeq, hle, ↓reduceIte, ← hOeq, hval, hteq]
      | false =>
        have hag₁ : ∀ q ∈ evalTransducerQueries O₁
            ((evalTransducer O₁ fuel qT x).2.2 - ((evalTransducer O₁ fuel qT x).1.length + 1))
            tF x, O₁ q = O₂ q := fun q hq => by
          unfold evalTransducerQueries at hq
          exact hag q (by simp [hval, hq])
        have hfeq := ihf O₁ O₂ _ x hag₁
        simp only [evalTransducer_queryBranchT, ← hqeq, hle, ↓reduceIte, ← hOeq, hval,
          Bool.false_eq_true, hfeq]
    · simp only [hle, ↓reduceIte] at hag
      have hag₀ : ∀ q ∈ evalTransducerQueries O₁ fuel qT x, O₁ q = O₂ q := fun q hq => by
        unfold evalTransducerQueries at hq
        exact hag q hq
      have hqeq := ihq O₁ O₂ fuel x hag₀
      simp only [evalTransducer_queryBranchT, ← hqeq, hle, ↓reduceIte]
  | onLeftT t ih =>
    intro O₁ O₂ fuel x hag
    simp only [evalTransducerQueries, evalTransducer_onLeftT, List.mem_map] at hag
    have h := ih (fun q => O₁ (false :: q)) (fun q => O₂ (false :: q)) (fuel / 2) x
      (fun q hq => hag (false :: q) ⟨q, hq, rfl⟩)
    simp only [evalTransducer_onLeftT, h]
  | withFuelT c k t ih =>
    intro O₁ O₂ fuel x hag
    simp only [evalTransducerQueries, evalTransducer_withFuelT] at hag
    have h := ih O₁ O₂ (min fuel (polyBound c k x.length)) x hag
    simp only [evalTransducer_withFuelT, h]

/-- Every `OracleTransducer` has an explicit polynomial upper bound on its output length,
uniform across all oracles and fuel budgets. -/
theorem evalTransducer_output_polyBound (t : OracleTransducer) :
    ∃ c k : Nat, ∀ (O : Word → Bool) (fuel : Nat) (x : Word),
      (evalTransducerOut O fuel t x).length ≤ polyBound c k x.length := by
  induction t with
  | idT =>
    refine ⟨1, 1, fun _ _ x => ?_⟩
    simp [evalTransducerOut, polyBound]
    omega
  | constT w₀ =>
    refine ⟨w₀.length, 0, fun _ _ _ => ?_⟩
    simp [evalTransducerOut, polyBound]
  | prependBit b t ih =>
    rcases ih with ⟨c, k, h⟩
    refine ⟨c + 1, k, fun O fuel x => ?_⟩
    have ht := h O fuel x
    simp only [evalTransducerOut, evalTransducer_prependBit, List.length_cons, polyBound] at ht ⊢
    have hp : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have : (c + 1) * (x.length + 1) ^ k = c * (x.length + 1) ^ k + (x.length + 1) ^ k := by ring
    omega
  | padUniversalT p ct kt cw kw =>
    let K := max (max kt kw) 1
    let H := Nat.pair p (Nat.pair ct (Nat.pair kt (Nat.pair cw kw)))
    let C := H + ct + cw + 6
    refine ⟨C, K, fun _ _ x => ?_⟩
    simp only [evalTransducerOut, evalTransducer_padUniversalT, padNPInstance_length]
    have h1 : polyBound ct kt x.length ≤ polyBound (ct + cw + 1) (max kt kw) x.length := by
      have := polyBound_add_le ct kt cw kw x.length
      omega
    have h2 : polyBound cw kw x.length ≤ polyBound (ct + cw + 1) (max kt kw) x.length := by
      have := polyBound_add_le ct kt cw kw x.length
      omega
    have hm : max (polyBound ct kt x.length) (polyBound cw kw x.length) ≤
        polyBound (ct + cw + 1) (max kt kw) x.length := max_le h1 h2
    have hK1 : (x.length + 1) ^ max kt kw ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hK2 : x.length + 1 ≤ (x.length + 1) ^ K := by
      have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 1) (le_max_right (max kt kw) 1)
      simpa only [Nat.pow_one] using hpow
    have hK3 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    have hpb : polyBound (ct + cw + 1) (max kt kw) x.length ≤
        (ct + cw + 2) * (x.length + 1) ^ K := by
      unfold polyBound
      have := Nat.mul_le_mul_left (ct + cw + 1) hK1
      have : (ct + cw + 2) * (x.length + 1) ^ K =
          (ct + cw + 1) * (x.length + 1) ^ K + (x.length + 1) ^ K := by ring
      omega
    have hexp : C * (x.length + 1) ^ K =
        H * (x.length + 1) ^ K +
        (ct + cw + 2) * (x.length + 1) ^ K + 4 * (x.length + 1) ^ K := by
      dsimp [C]; ring
    have hpair : H ≤ H * (x.length + 1) ^ K := by
      simpa using Nat.mul_le_mul_left H hK3
    have h2x : 2 * x.length + 2 ≤ 4 * (x.length + 1) ^ K := by omega
    show H + 2 * x.length + max (polyBound ct kt x.length) (polyBound cw kw x.length) + 2 ≤
      C * (x.length + 1) ^ K + 1
    omega
  | compT t₂ t₁ ih₂ ih₁ =>
    rcases ih₁ with ⟨c₁, k₁, h₁⟩
    rcases ih₂ with ⟨c₂, k₂, h₂⟩
    refine ⟨c₂ * (c₁ + 2) ^ k₂, k₁ * k₂, fun O fuel x => ?_⟩
    simp only [evalTransducerOut, evalTransducer_compT]
    have hy : (evalTransducerOut O fuel t₁ x).length ≤ polyBound c₁ k₁ x.length := h₁ O fuel x
    have hz := h₂ O (evalTransducer O fuel t₁ x).2.2 (evalTransducer O fuel t₁ x).1
    exact le_trans hz (le_trans (polyBound_mono hy) (polyBound_comp_le c₁ k₁ c₂ k₂ x.length))
  | queryBranchT qT tT tF _ iht ihf =>
    rcases iht with ⟨c₁, k₁, h₁⟩
    rcases ihf with ⟨c₂, k₂, h₂⟩
    refine ⟨c₁ + c₂ + 1, max k₁ k₂, fun O fuel x => ?_⟩
    simp only [evalTransducerOut, evalTransducer_queryBranchT]
    split_ifs with hle hO
    · exact le_trans (h₁ O _ x)
        (le_trans (Nat.le_add_right _ _) (polyBound_add_le c₁ k₁ c₂ k₂ x.length))
    · exact le_trans (h₂ O _ x)
        (le_trans (Nat.le_add_left _ _) (polyBound_add_le c₁ k₁ c₂ k₂ x.length))
    · simp [polyBound]
  | onLeftT t ih =>
    rcases ih with ⟨c, k, h⟩
    exact ⟨c, k, fun O fuel x => by
      simpa [evalTransducerOut] using h (fun q => O (false :: q)) (fuel / 2) x⟩
  | withFuelT c₀ k₀ t ih =>
    rcases ih with ⟨c, k, h⟩
    exact ⟨c, k, fun O fuel x => by
      simpa [evalTransducerOut] using h O (min fuel (polyBound c₀ k₀ x.length)) x⟩

/-- Execute a finite-state DFA transition table over a binary word without oracle queries. -/
def runDFASteps (stepF stepT : List Nat) : Nat → Word → Nat
  | st, [] => st
  | st, false :: bs => runDFASteps stepF stepT (stepF.getD st st) bs
  | st, true :: bs => runDFASteps stepF stepT (stepT.getD st st) bs

/-- Evaluate an oracle-free finite-state DFA table on input `x`. -/
def evalDFA (init : Nat) (acc : List Bool) (stepF stepT : List Nat) (x : Word) : Bool :=
  acc.getD (runDFASteps stepF stepT init x) false

/-- Concrete finite-syntax clocked polynomial-time oracle decision program AST.
Covers deterministic `P^O`, nondeterministic `NP^O` verifiers, universal `NP^O` simulation,
joined-oracle `P^{NP^O}` and Turing reductions, bounded truth-table evaluators, and oracle-free DFAs. -/
inductive OracleProg where
  -- Output a constant Boolean value without querying the oracle.
  | constB (b : Bool)
  -- Boolean negation of `p`.
  | notP (p : OracleProg)
  -- Short-circuit/sequential Boolean conjunction of `p` and `q`.
  | andP (p q : OracleProg)
  -- Sequential Boolean disjunction of `p` and `q`.
  | orP (p q : OracleProg)
  -- Sequential Boolean exclusive-or of `p` and `q`.
  | xorP (p q : OracleProg)
  -- Adaptive conditional branching: evaluate `c`, then run `tBranch` or `fBranch`.
  | ifP (c tBranch fBranch : OracleProg)
  -- Run `p` with the witness tape cleared to `[]`.
  | maskWitness (p : OracleProg)
  -- Evaluate transducer `t` on `x` to produce query `q`, then query `O q`.
  | queryT (t : OracleTransducer)
  -- Verifier for `diagLang O`: check `x = 1^n`, `|w| = n`, and query `O (tagDiag w)`.
  | queryDiag
  -- Verifier for `witLang O`: check `x = 1^n`, `|w| = n`, and query `O (tagWit n w)`.
  | queryWit
  -- Verifier for `codedSet O`: check `x = b :: u`, `|w| = |u|`, and query `O (tagCode u b w)`.
  | queryCoded
  -- Universal clocked `NP^O` verifier checking padded instances `(progCode, c_t, k_t, x₀, padLen)`.
  | univNPCheck
  -- Evaluate `p` against the left oracle `fun q => O (false :: q)` of a joined oracle.
  | queryOnLeft (p : OracleProg)
  -- Precompose `p` with word transducer `t` on the input `x`.
  | precompT (t : OracleTransducer) (p : OracleProg)
  -- Cap the fuel passed to `p` at `polyBound c k x.length`.
  | withFuelP (c k : Nat) (p : OracleProg)
  -- Oracle-free finite-state DFA interpreter over `{false, true}`.
  | runDFA (init : Nat) (acc : List Bool) (stepF stepT : List Nat)
  deriving DecidableEq, Repr

/-- Bijective encoding of `OracleProg` into `Nat`. -/
def encodeProg : OracleProg → Nat
  | .constB false => 0
  | .constB true => 1
  | .notP p => 16 * (encodeProg p + 1) + 2
  | .andP p q => 16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 3
  | .orP p q => 16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 4
  | .xorP p q => 16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 5
  | .ifP c t f =>
    16 * (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 1) + 6
  | .maskWitness p => 16 * (encodeProg p + 1) + 7
  | .queryT t => 16 * (encodeTransducer t + 1) + 8
  | .queryDiag => 9
  | .queryWit => 10
  | .queryCoded => 11
  | .univNPCheck => 12
  | .queryOnLeft p => 16 * (encodeProg p + 1) + 13
  | .precompT t p => 16 * (Nat.pair (encodeTransducer t) (encodeProg p) + 1) + 14
  | .withFuelP c k p => 16 * (Nat.pair c (Nat.pair k (encodeProg p)) + 1) + 15
  | .runDFA init acc sf st =>
    16 * (Nat.pair init (Nat.pair (encodeWord acc)
      (Nat.pair (encodeNatList sf) (encodeNatList st))) + 1) + 0

/-- Inverse decoding of `Nat` into `OracleProg`. -/
def decodeProg (n : Nat) : OracleProg :=
  match n % 16 with
  | 0 =>
    if n = 0 then .constB false
    else
      let p1 := Nat.unpair (n / 16 - 1)
      let p2 := Nat.unpair p1.2
      let p3 := Nat.unpair p2.2
      .runDFA p1.1 (decodeWord p2.1) (decodeNatList p3.1) (decodeNatList p3.2)
  | 1 => .constB true
  | 2 =>
    if h : n / 16 = 0 then .constB false
    else
      have _h1 : n / 16 - 1 < n := by omega
      .notP (decodeProg (n / 16 - 1))
  | 3 =>
    if h : n / 16 = 0 then .constB false
    else
      let p := Nat.unpair (n / 16 - 1)
      have _h1 : p.1 < n := by have hle : p.1 ≤ n / 16 - 1 := Nat.unpair_left_le (n / 16 - 1); omega
      have _h2 : p.2 < n := by have hle : p.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1); omega
      .andP (decodeProg p.1) (decodeProg p.2)
  | 4 =>
    if h : n / 16 = 0 then .constB false
    else
      let p := Nat.unpair (n / 16 - 1)
      have _h1 : p.1 < n := by have hle : p.1 ≤ n / 16 - 1 := Nat.unpair_left_le (n / 16 - 1); omega
      have _h2 : p.2 < n := by have hle : p.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1); omega
      .orP (decodeProg p.1) (decodeProg p.2)
  | 5 =>
    if h : n / 16 = 0 then .constB false
    else
      let p := Nat.unpair (n / 16 - 1)
      have _h1 : p.1 < n := by have hle : p.1 ≤ n / 16 - 1 := Nat.unpair_left_le (n / 16 - 1); omega
      have _h2 : p.2 < n := by have hle : p.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1); omega
      .xorP (decodeProg p.1) (decodeProg p.2)
  | 6 =>
    if h : n / 16 = 0 then .constB false
    else
      let p1 := Nat.unpair (n / 16 - 1)
      let p2 := Nat.unpair p1.2
      have _h1 : p1.1 < n := by have hle : p1.1 ≤ n / 16 - 1 := Nat.unpair_left_le (n / 16 - 1); omega
      have _h2 : p2.1 < n := by
        have hle1 : p2.1 ≤ p1.2 := Nat.unpair_left_le p1.2
        have hle2 : p1.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1)
        omega
      have _h3 : p2.2 < n := by
        have hle1 : p2.2 ≤ p1.2 := Nat.unpair_right_le p1.2
        have hle2 : p1.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1)
        omega
      .ifP (decodeProg p1.1) (decodeProg p2.1) (decodeProg p2.2)
  | 7 =>
    if h : n / 16 = 0 then .constB false
    else
      have _h1 : n / 16 - 1 < n := by omega
      .maskWitness (decodeProg (n / 16 - 1))
  | 8 => .queryT (decodeTransducer (n / 16 - 1))
  | 9 => .queryDiag
  | 10 => .queryWit
  | 11 => .queryCoded
  | 12 => .univNPCheck
  | 13 =>
    if h : n / 16 = 0 then .constB false
    else
      have _h1 : n / 16 - 1 < n := by omega
      .queryOnLeft (decodeProg (n / 16 - 1))
  | 14 =>
    if h : n / 16 = 0 then .constB false
    else
      let p := Nat.unpair (n / 16 - 1)
      have _h2 : p.2 < n := by have hle : p.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1); omega
      .precompT (decodeTransducer p.1) (decodeProg p.2)
  | _ =>
    if h : n / 16 = 0 then .constB false
    else
      let p1 := Nat.unpair (n / 16 - 1)
      let p2 := Nat.unpair p1.2
      have _h2 : p2.2 < n := by
        have hle1 : p2.2 ≤ p1.2 := Nat.unpair_right_le p1.2
        have hle2 : p1.2 ≤ n / 16 - 1 := Nat.unpair_right_le (n / 16 - 1)
        omega
      .withFuelP p1.1 p2.1 (decodeProg p2.2)
termination_by n

/-- Round-trip law: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) :
    decodeProg (encodeProg p) = p := by
  induction p with
  | constB b => cases b <;> simp [encodeProg, decodeProg]
  | notP p ih =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (encodeProg p + 1) + 2) % 16 = 2 := by omega
    have hd0 : (16 * (encodeProg p + 1) + 2) / 16 ≠ 0 := by omega
    have hd : (16 * (encodeProg p + 1) + 2) / 16 - 1 = encodeProg p := by omega
    simp [hm, hd0, hd, ih]
  | andP p q ihp ihq =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 3) % 16 = 3 := by omega
    have hd0 : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 3) / 16 ≠ 0 := by omega
    have hd : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 3) / 16 - 1 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ihp, ihq]
  | orP p q ihp ihq =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 4) % 16 = 4 := by omega
    have hd0 : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 4) / 16 ≠ 0 := by omega
    have hd : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 4) / 16 - 1 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ihp, ihq]
  | xorP p q ihp ihq =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 5) % 16 = 5 := by omega
    have hd0 : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 5) / 16 ≠ 0 := by omega
    have hd : (16 * (Nat.pair (encodeProg p) (encodeProg q) + 1) + 5) / 16 - 1 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ihp, ihq]
  | ifP c t f ihc iht ihf =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 1) + 6) % 16 =
        6 := by omega
    have hd0 : (16 * (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 1) + 6) / 16 ≠
        0 := by omega
    have hd : (16 * (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 1) + 6) / 16 - 1 =
        Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ihc, iht, ihf]
  | maskWitness p ih =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (encodeProg p + 1) + 7) % 16 = 7 := by omega
    have hd0 : (16 * (encodeProg p + 1) + 7) / 16 ≠ 0 := by omega
    have hd : (16 * (encodeProg p + 1) + 7) / 16 - 1 = encodeProg p := by omega
    simp [hm, hd0, hd, ih]
  | queryT t =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (encodeTransducer t + 1) + 8) % 16 = 8 := by omega
    have hd : (16 * (encodeTransducer t + 1) + 8) / 16 - 1 = encodeTransducer t := by omega
    simp [hm, hd]
  | queryDiag => simp [encodeProg, decodeProg]
  | queryWit => simp [encodeProg, decodeProg]
  | queryCoded => simp [encodeProg, decodeProg]
  | univNPCheck => simp [encodeProg, decodeProg]
  | queryOnLeft p ih =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (encodeProg p + 1) + 13) % 16 = 13 := by omega
    have hd0 : (16 * (encodeProg p + 1) + 13) / 16 ≠ 0 := by omega
    have hd : (16 * (encodeProg p + 1) + 13) / 16 - 1 = encodeProg p := by omega
    simp [hm, hd0, hd, ih]
  | precompT t p ih =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair (encodeTransducer t) (encodeProg p) + 1) + 14) % 16 = 14 := by omega
    have hd0 : (16 * (Nat.pair (encodeTransducer t) (encodeProg p) + 1) + 14) / 16 ≠ 0 := by omega
    have hd : (16 * (Nat.pair (encodeTransducer t) (encodeProg p) + 1) + 14) / 16 - 1 =
        Nat.pair (encodeTransducer t) (encodeProg p) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ih]
  | withFuelP c k p ih =>
    rw [encodeProg, decodeProg]
    have hm : (16 * (Nat.pair c (Nat.pair k (encodeProg p)) + 1) + 15) % 16 = 15 := by omega
    have hd0 : (16 * (Nat.pair c (Nat.pair k (encodeProg p)) + 1) + 15) / 16 ≠ 0 := by omega
    have hd : (16 * (Nat.pair c (Nat.pair k (encodeProg p)) + 1) + 15) / 16 - 1 =
        Nat.pair c (Nat.pair k (encodeProg p)) := by omega
    simp [hm, hd0, hd, Nat.unpair_pair, ih]
  | runDFA init acc sf st =>
    rw [encodeProg, decodeProg]
    set v := Nat.pair init (Nat.pair (encodeWord acc) (Nat.pair (encodeNatList sf) (encodeNatList st)))
    simp [v, Nat.unpair_pair]

/-- Helper for lexicographic termination on `(fuel, sizeOf p)`. -/
private theorem lex_of_le_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    Prod.Lex (· < ·) (· < ·) (a, c) (b, d) := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · exact Prod.Lex.right _ h2
  · exact Prod.Lex.left _ _ hlt

/-- Charged evaluation of an `OracleProg` returning `(decision, queriesMade, fuelSpent)`.
Every oracle query `q` requires `q.length + 1 ≤ remainingFuel` and adds `q.length + 1` to `fuelSpent`. -/
def evalProg (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) :
    Bool × List Word × Nat :=
  match p with
  | .constB b => (b, [], 0)
  | .notP p₁ =>
    let r := evalProg O fuel p₁ x w
    (!r.1, r.2.1, r.2.2)
  | .andP p₁ p₂ =>
    let r₁ := evalProg O fuel p₁ x w
    let r₂ := evalProg O (fuel - r₁.2.2) p₂ x w
    (r₁.1 && r₂.1, r₁.2.1 ++ r₂.2.1, min fuel (r₁.2.2 + r₂.2.2))
  | .orP p₁ p₂ =>
    let r₁ := evalProg O fuel p₁ x w
    let r₂ := evalProg O (fuel - r₁.2.2) p₂ x w
    (r₁.1 || r₂.1, r₁.2.1 ++ r₂.2.1, min fuel (r₁.2.2 + r₂.2.2))
  | .xorP p₁ p₂ =>
    let r₁ := evalProg O fuel p₁ x w
    let r₂ := evalProg O (fuel - r₁.2.2) p₂ x w
    (xor r₁.1 r₂.1, r₁.2.1 ++ r₂.2.1, min fuel (r₁.2.2 + r₂.2.2))
  | .ifP c tB fB =>
    let r₀ := evalProg O fuel c x w
    let r₁ := if r₀.1 then evalProg O (fuel - r₀.2.2) tB x w
              else evalProg O (fuel - r₀.2.2) fB x w
    (r₁.1, r₀.2.1 ++ r₁.2.1, min fuel (r₀.2.2 + r₁.2.2))
  | .maskWitness p₁ =>
    evalProg O fuel p₁ x []
  | .queryT t =>
    let r := evalTransducer O fuel t x
    if r.1.length + 1 ≤ r.2.2 then
      (O r.1, r.2.1 ++ [r.1], fuel - (r.2.2 - (r.1.length + 1)))
    else
      (false, r.2.1, fuel - r.2.2)
  | .queryDiag =>
    if x = List.replicate x.length true ∧ w.length = x.length then
      let q := tagDiag w
      if q.length + 1 ≤ fuel then (O q, [q], q.length + 1) else (false, [], 0)
    else (false, [], 0)
  | .queryWit =>
    if x = List.replicate x.length true ∧ w.length = x.length then
      let q := tagWit x.length w
      if q.length + 1 ≤ fuel then (O q, [q], q.length + 1) else (false, [], 0)
    else (false, [], 0)
  | .queryCoded =>
    match unpairBit x with
    | none => (false, [], 0)
    | some (u, b) =>
      if w.length = u.length then
        let q := tagCode u b w
        if q.length + 1 ≤ fuel then (O q, [q], q.length + 1) else (false, [], 0)
      else (false, [], 0)
  | .univNPCheck =>
    match unpadNPInstance x with
    | none => (false, [], 0)
    | some (code, ct, kt, cw, kw, x₀, padLen) =>
      let pt := polyBound ct kt x₀.length
      let pw := polyBound cw kw x₀.length
      if _h : w.length ≤ pw ∧ pw ≤ padLen ∧ pt ≤ padLen ∧ pt < fuel then
        let r := evalProg O pt (decodeProg code) x₀ w
        (r.1, r.2.1, min fuel r.2.2)
      else (false, [], 0)
  | .queryOnLeft p₁ =>
    let r := evalProg (fun q => O (false :: q)) (fuel / 2) p₁ x w
    (r.1, r.2.1.map (false :: ·), min fuel (2 * r.2.2))
  | .precompT t p₁ =>
    let r₁ := evalTransducer O (fuel / 2) t x
    let r₂ := evalProg O (fuel - fuel / 2) p₁ r₁.1 w
    (r₂.1, r₁.2.1 ++ r₂.2.1, min fuel ((fuel / 2 - r₁.2.2) + r₂.2.2))
  | .withFuelP c k p₁ =>
    let cap := min fuel (polyBound c k x.length)
    let r := evalProg O cap p₁ x w
    (r.1, r.2.1, min fuel r.2.2)
  | .runDFA init acc sf st =>
    (evalDFA init acc sf st x, [], 0)
termination_by (fuel, sizeOf p)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by simp +arith)

/-- Decision output of `evalProg`. -/
def evalProgOut (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) : Bool :=
  (evalProg O fuel p x w).1

/-- List of oracle queries made by `evalProg`. -/
def evalProgQueries (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) : List Word :=
  (evalProg O fuel p x w).2.1

/-- Core fuel and query-count invariant for `evalProg`: `queries.length ≤ spent ≤ fuel`. -/
theorem evalProg_fuel_inv (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) :
    let r := evalProg O fuel p x w
    r.2.1.length ≤ r.2.2 ∧ r.2.2 ≤ fuel := by
  induction fuel using Nat.strong_induction_on generalizing O p x w with
  | _ fuel ih_fuel =>
    induction p generalizing O x w with
    | constB b => rw [evalProg]; simp
    | notP p₁ ih =>
      rw [evalProg]
      simpa using ih O x w
    | andP p₁ p₂ ih₁ ih₂ =>
      rw [evalProg]
      have h1 := ih₁ O x w
      have h2 : (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.1.length ≤
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ∧
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ≤
            fuel - (evalProg O fuel p₁ x w).2.2 :=
        (Nat.eq_or_lt_of_le (Nat.sub_le fuel _)).elim
          (fun heq => by rw [heq]; exact ih₂ O x w)
          (fun hlt => ih_fuel _ hlt O p₂ x w)
      simp only [List.length_append]
      omega
    | orP p₁ p₂ ih₁ ih₂ =>
      rw [evalProg]
      have h1 := ih₁ O x w
      have h2 : (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.1.length ≤
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ∧
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ≤
            fuel - (evalProg O fuel p₁ x w).2.2 :=
        (Nat.eq_or_lt_of_le (Nat.sub_le fuel _)).elim
          (fun heq => by rw [heq]; exact ih₂ O x w)
          (fun hlt => ih_fuel _ hlt O p₂ x w)
      simp only [List.length_append]
      omega
    | xorP p₁ p₂ ih₁ ih₂ =>
      rw [evalProg]
      have h1 := ih₁ O x w
      have h2 : (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.1.length ≤
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ∧
          (evalProg O (fuel - (evalProg O fuel p₁ x w).2.2) p₂ x w).2.2 ≤
            fuel - (evalProg O fuel p₁ x w).2.2 :=
        (Nat.eq_or_lt_of_le (Nat.sub_le fuel _)).elim
          (fun heq => by rw [heq]; exact ih₂ O x w)
          (fun hlt => ih_fuel _ hlt O p₂ x w)
      simp only [List.length_append]
      omega
    | ifP c tB fB ihc iht ihf =>
      rw [evalProg]
      have hc := ihc O x w
      dsimp only []
      split_ifs with hcv
      · have h1 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel c x w).2.2)).elim
          (fun heq => by rw [heq]; exact iht O x w)
          (fun hlt => ih_fuel _ hlt O tB x w)
        simp only [List.length_append]
        omega
      · have h1 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel c x w).2.2)).elim
          (fun heq => by rw [heq]; exact ihf O x w)
          (fun hlt => ih_fuel _ hlt O fB x w)
        simp only [List.length_append]
        omega
    | maskWitness p₁ ih =>
      rw [evalProg]
      exact ih O x []
    | queryT t =>
      rw [evalProg]
      have ht := evalTransducer_fuel_inv O t fuel x
      dsimp only []
      split_ifs with hle
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only []
        omega
    | queryDiag =>
      rw [evalProg]
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1]
        by_cases h2 : (tagDiag w).length + 1 ≤ fuel
        · rw [ite_pos h2]; simp only [List.length_singleton]; omega
        · rw [ite_neg h2]; simp
      · rw [ite_neg h1]; simp
    | queryWit =>
      rw [evalProg]
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1]
        by_cases h2 : (tagWit x.length w).length + 1 ≤ fuel
        · rw [ite_pos h2]; simp only [List.length_singleton]; omega
        · rw [ite_neg h2]; simp
      · rw [ite_neg h1]; simp
    | queryCoded =>
      rw [evalProg]
      cases hu : unpairBit x with
      | none => simp
      | some p =>
        dsimp only []
        by_cases h1 : w.length = p.1.length
        · rw [ite_pos h1]
          by_cases h2 : (tagCode p.1 p.2 w).length + 1 ≤ fuel
          · rw [ite_pos h2]; simp only [List.length_singleton]; omega
          · rw [ite_neg h2]; simp
        · rw [ite_neg h1]; simp
    | univNPCheck =>
      rw [evalProg]
      cases unpadNPInstance x with
      | none => simp
      | some p =>
        rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
        dsimp only []
        split_ifs with hcond
        · have hsub := ih_fuel (polyBound ct kt x₀.length) hcond.2.2.2 O (decodeProg code) x₀ w
          simp only []
          omega
        · simp
    | queryOnLeft p₁ ih =>
      rw [evalProg]
      have h1 := (Nat.eq_or_lt_of_le (Nat.div_le_self fuel 2)).elim
        (fun heq => by rw [heq]; exact ih (fun q => O (false :: q)) x w)
        (fun hlt => ih_fuel _ hlt (fun q => O (false :: q)) p₁ x w)
      simp only [List.length_map]
      omega
    | precompT t p₁ ih =>
      rw [evalProg]
      have ht := evalTransducer_fuel_inv O t (fuel / 2) x
      have h1 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (fuel / 2))).elim
        (fun heq => by rw [heq]; exact ih O (evalTransducer O (fuel / 2) t x).1 w)
        (fun hlt => ih_fuel _ hlt O p₁ (evalTransducer O (fuel / 2) t x).1 w)
      simp only [List.length_append]
      omega
    | withFuelP c k p₁ ih =>
      rw [evalProg]
      have hmin : min fuel (polyBound c k x.length) ≤ fuel := Nat.min_le_left _ _
      have h1 := (Nat.eq_or_lt_of_le hmin).elim
        (fun heq => by rw [heq]; exact ih O x w)
        (fun hlt => ih_fuel _ hlt O p₁ x w)
      simp only []
      omega
    | runDFA init acc sf st =>
      rw [evalProg]; simp

/-- Query-count bound: `evalProg` makes at most `fuel` oracle queries. -/
theorem evalProg_queries_length_le (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) :
    (evalProgQueries O fuel p x w).length ≤ fuel := by
  have h := evalProg_fuel_inv O fuel p x w
  unfold evalProgQueries
  omega

/-- Query-length bound: every query made by `evalProg` has length strictly less than `fuel`. -/
theorem evalProg_query_length_lt (O : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) :
    ∀ q ∈ evalProgQueries O fuel p x w, q.length < fuel := by
  induction fuel using Nat.strong_induction_on generalizing O p x w with
  | _ fuel ih_fuel =>
    induction p generalizing O x w with
    | constB b => intro q hq; unfold evalProgQueries at hq; rw [evalProg] at hq; simp at hq
    | notP p₁ ih =>
      intro q hq; unfold evalProgQueries at hq; rw [evalProg] at hq; exact ih O x w q hq
    | andP p₁ p₂ ih₁ ih₂ =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      simp only [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact ih₁ O x w q hq₁
      · have h2 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel p₁ x w).2.2)).elim
          (fun heq => by rw [heq] at hq₂; exact ih₂ O x w q hq₂)
          (fun hlt => lt_trans (ih_fuel _ hlt O p₂ x w q hq₂) hlt)
        exact h2
    | orP p₁ p₂ ih₁ ih₂ =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      simp only [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact ih₁ O x w q hq₁
      · exact (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel p₁ x w).2.2)).elim
          (fun heq => by rw [heq] at hq₂; exact ih₂ O x w q hq₂)
          (fun hlt => lt_trans (ih_fuel _ hlt O p₂ x w q hq₂) hlt)
    | xorP p₁ p₂ ih₁ ih₂ =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      simp only [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact ih₁ O x w q hq₁
      · exact (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel p₁ x w).2.2)).elim
          (fun heq => by rw [heq] at hq₂; exact ih₂ O x w q hq₂)
          (fun hlt => lt_trans (ih_fuel _ hlt O p₂ x w q hq₂) hlt)
    | ifP c tB fB ihc iht ihf =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      dsimp only [] at hq
      split_ifs at hq with hc
      · simp only [List.mem_append] at hq
        rcases hq with hq₁ | hq₂
        · exact ihc O x w q hq₁
        · exact (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel c x w).2.2)).elim
            (fun heq => by rw [heq] at hq₂; exact iht O x w q hq₂)
            (fun hlt => lt_trans (ih_fuel _ hlt O tB x w q hq₂) hlt)
      · simp only [List.mem_append] at hq
        rcases hq with hq₁ | hq₂
        · exact ihc O x w q hq₁
        · exact (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O fuel c x w).2.2)).elim
            (fun heq => by rw [heq] at hq₂; exact ihf O x w q hq₂)
            (fun hlt => lt_trans (ih_fuel _ hlt O fB x w q hq₂) hlt)
    | maskWitness p₁ ih =>
      intro q hq; unfold evalProgQueries at hq; rw [evalProg] at hq; exact ih O x [] q hq
    | queryT t =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      have ht := (evalTransducer_fuel_inv O t fuel x).1
      split_ifs at hq with hle
      · simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq₀ | rfl
        · exact evalTransducer_query_length_lt O t fuel x q hq₀
        · omega
      · exact evalTransducer_query_length_lt O t fuel x q hq
    | queryDiag =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1] at hq
        by_cases h2 : (tagDiag w).length + 1 ≤ fuel
        · rw [ite_pos h2] at hq
          simp only [List.mem_singleton] at hq
          subst hq; omega
        · rw [ite_neg h2] at hq; simp at hq
      · rw [ite_neg h1] at hq; simp at hq
    | queryWit =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1] at hq
        by_cases h2 : (tagWit x.length w).length + 1 ≤ fuel
        · rw [ite_pos h2] at hq
          simp only [List.mem_singleton] at hq
          subst hq; omega
        · rw [ite_neg h2] at hq; simp at hq
      · rw [ite_neg h1] at hq; simp at hq
    | queryCoded =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      cases hu : unpairBit x with
      | none => simp [hu] at hq
      | some p =>
        simp only [hu] at hq
        by_cases h1 : w.length = p.1.length
        · rw [ite_pos h1] at hq
          by_cases h2 : (tagCode p.1 p.2 w).length + 1 ≤ fuel
          · rw [ite_pos h2] at hq
            simp only [List.mem_singleton] at hq
            subst hq; omega
          · rw [ite_neg h2] at hq; simp at hq
        · rw [ite_neg h1] at hq; simp at hq
    | univNPCheck =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      cases hp : unpadNPInstance x with
      | none => simp [hp] at hq
      | some p =>
        rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
        simp only [hp] at hq
        split_ifs at hq with hcond
        · exact lt_trans (ih_fuel _ hcond.2.2.2 O (decodeProg code) x₀ w q hq) hcond.2.2.2
        · simp at hq
    | queryOnLeft p₁ ih =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      simp only [List.mem_map] at hq
      rcases hq with ⟨q₀, hq₀, rfl⟩
      have hlt : q₀.length < fuel / 2 :=
        (Nat.eq_or_lt_of_le (Nat.div_le_self fuel 2)).elim
          (fun heq => by rw [heq] at hq₀ ⊢; exact ih (fun q => O (false :: q)) x w q₀ hq₀)
          (fun hlt => ih_fuel _ hlt (fun q => O (false :: q)) p₁ x w q₀ hq₀)
      simp only [List.length_cons]
      omega
    | precompT t p₁ ih =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      simp only [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · have hlt := evalTransducer_query_length_lt O t (fuel / 2) x q hq₁
        omega
      · exact (Nat.eq_or_lt_of_le (Nat.sub_le fuel (fuel / 2))).elim
          (fun heq => by rw [heq] at hq₂; exact ih O _ w q hq₂)
          (fun hlt => lt_trans (ih_fuel _ hlt O p₁ _ w q hq₂) hlt)
    | withFuelP c k p₁ ih =>
      intro q hq
      unfold evalProgQueries at hq; rw [evalProg] at hq
      have hmin : min fuel (polyBound c k x.length) ≤ fuel := Nat.min_le_left _ _
      exact (Nat.eq_or_lt_of_le hmin).elim
        (fun heq => by rw [heq] at hq; exact ih O x w q hq)
        (fun hlt => lt_trans (ih_fuel _ hlt O p₁ x w q hq) hlt)
    | runDFA init acc sf st =>
      intro q hq; unfold evalProgQueries at hq; rw [evalProg] at hq; simp at hq

/-- Query-footprint locality for `OracleProg`: agreeing on every queried string preserves decision,
query trace, and spent fuel identically. -/
theorem evalProg_congr (O₁ O₂ : Word → Bool) (fuel : Nat) (p : OracleProg) (x w : Word) :
    (∀ q ∈ evalProgQueries O₁ fuel p x w, O₁ q = O₂ q) →
    evalProg O₁ fuel p x w = evalProg O₂ fuel p x w := by
  induction fuel using Nat.strong_induction_on generalizing O₁ O₂ p x w with
  | _ fuel ih_fuel =>
    induction p generalizing O₁ O₂ x w with
    | constB b => intro _; rw [evalProg, evalProg]
    | notP p₁ ih =>
      intro hag
      rw [evalProg, evalProg]
      have h := ih O₁ O₂ x w (fun q hq => by apply hag q; unfold evalProgQueries; rw [evalProg]; exact hq)
      simp only [h]
    | andP p₁ p₂ ih₁ ih₂ =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      simp only [List.mem_append] at hag
      have h1 := ih₁ O₁ O₂ x w (fun q hq => hag q (Or.inl hq))
      have h2 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O₁ fuel p₁ x w).2.2)).elim
        (fun heq => by
          rw [heq]
          exact ih₂ O₁ O₂ x w (fun q hq => hag q (Or.inr (by rw [heq]; exact hq))))
        (fun hlt => ih_fuel _ hlt O₁ O₂ p₂ x w (fun q hq => hag q (Or.inr hq)))
      rw [evalProg, evalProg]
      simp only [← h1, h2]
    | orP p₁ p₂ ih₁ ih₂ =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      simp only [List.mem_append] at hag
      have h1 := ih₁ O₁ O₂ x w (fun q hq => hag q (Or.inl hq))
      have h2 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O₁ fuel p₁ x w).2.2)).elim
        (fun heq => by
          rw [heq]
          exact ih₂ O₁ O₂ x w (fun q hq => hag q (Or.inr (by rw [heq]; exact hq))))
        (fun hlt => ih_fuel _ hlt O₁ O₂ p₂ x w (fun q hq => hag q (Or.inr hq)))
      rw [evalProg, evalProg]
      simp only [← h1, h2]
    | xorP p₁ p₂ ih₁ ih₂ =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      simp only [List.mem_append] at hag
      have h1 := ih₁ O₁ O₂ x w (fun q hq => hag q (Or.inl hq))
      have h2 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O₁ fuel p₁ x w).2.2)).elim
        (fun heq => by
          rw [heq]
          exact ih₂ O₁ O₂ x w (fun q hq => hag q (Or.inr (by rw [heq]; exact hq))))
        (fun hlt => ih_fuel _ hlt O₁ O₂ p₂ x w (fun q hq => hag q (Or.inr hq)))
      rw [evalProg, evalProg]
      simp only [← h1, h2]
    | ifP c tB fB ihc iht ihf =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      dsimp only [] at hag
      have hc_ag : ∀ q ∈ evalProgQueries O₁ fuel c x w, O₁ q = O₂ q := fun q hq => by
        unfold evalProgQueries at hq
        exact hag q (by simp [hq])
      have hceq := ihc O₁ O₂ x w hc_ag
      rw [evalProg, evalProg]
      cases hcv : (evalProg O₁ fuel c x w).1 with
      | true =>
        have ht_ag : ∀ q ∈ evalProgQueries O₁ (fuel - (evalProg O₁ fuel c x w).2.2) tB x w,
            O₁ q = O₂ q := fun q hq => by
          unfold evalProgQueries at hq
          exact hag q (by simp [hcv, hq])
        have hteq := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O₁ fuel c x w).2.2)).elim
          (fun heq => by
            rw [heq]
            exact iht O₁ O₂ x w (fun q hq => ht_ag q (by rw [heq]; exact hq)))
          (fun hlt => ih_fuel _ hlt O₁ O₂ tB x w ht_ag)
        simp only [← hceq, hcv, ↓reduceIte, hteq]
      | false =>
        have hf_ag : ∀ q ∈ evalProgQueries O₁ (fuel - (evalProg O₁ fuel c x w).2.2) fB x w,
            O₁ q = O₂ q := fun q hq => by
          unfold evalProgQueries at hq
          exact hag q (by simp [hcv, hq])
        have hfeq := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (evalProg O₁ fuel c x w).2.2)).elim
          (fun heq => by
            rw [heq]
            exact ihf O₁ O₂ x w (fun q hq => hf_ag q (by rw [heq]; exact hq)))
          (fun hlt => ih_fuel _ hlt O₁ O₂ fB x w hf_ag)
        simp only [← hceq, hcv, Bool.false_eq_true, ↓reduceIte, hfeq]
    | maskWitness p₁ ih =>
      intro hag
      rw [evalProg, evalProg]
      exact ih O₁ O₂ x [] (fun q hq => by apply hag q; unfold evalProgQueries; rw [evalProg]; exact hq)
    | queryT t =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      rw [evalProg, evalProg]
      by_cases hle : (evalTransducer O₁ fuel t x).1.length + 1 ≤ (evalTransducer O₁ fuel t x).2.2
      · simp only [hle, ↓reduceIte] at hag
        have ht_ag : ∀ q ∈ evalTransducerQueries O₁ fuel t x, O₁ q = O₂ q := fun q hq => by
          unfold evalTransducerQueries at hq
          exact hag q (by simp [hq])
        have hteq := evalTransducer_congr t O₁ O₂ fuel x ht_ag
        have hOeq : O₁ (evalTransducer O₁ fuel t x).1 = O₂ (evalTransducer O₁ fuel t x).1 :=
          hag _ (by simp)
        simp only [← hteq, hle, ↓reduceIte, hOeq]
      · simp only [hle, ↓reduceIte] at hag
        have ht_ag : ∀ q ∈ evalTransducerQueries O₁ fuel t x, O₁ q = O₂ q := fun q hq => by
          unfold evalTransducerQueries at hq
          exact hag q hq
        have hteq := evalTransducer_congr t O₁ O₂ fuel x ht_ag
        simp only [← hteq, hle, ↓reduceIte]
    | queryDiag =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      rw [evalProg, evalProg]
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1] at hag; rw [ite_pos h1, ite_pos h1]
        by_cases h2 : (tagDiag w).length + 1 ≤ fuel
        · rw [ite_pos h2] at hag; rw [ite_pos h2, ite_pos h2]
          have hO := hag (tagDiag w) (by simp)
          simp [hO]
        · rw [ite_neg h2, ite_neg h2]
      · rw [ite_neg h1, ite_neg h1]
    | queryWit =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      rw [evalProg, evalProg]
      by_cases h1 : x = List.replicate x.length true ∧ w.length = x.length
      · rw [ite_pos h1] at hag; rw [ite_pos h1, ite_pos h1]
        by_cases h2 : (tagWit x.length w).length + 1 ≤ fuel
        · rw [ite_pos h2] at hag; rw [ite_pos h2, ite_pos h2]
          have hO := hag (tagWit x.length w) (by simp)
          simp [hO]
        · rw [ite_neg h2, ite_neg h2]
      · rw [ite_neg h1, ite_neg h1]
    | queryCoded =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      rw [evalProg, evalProg]
      cases hu : unpairBit x with
      | none => rfl
      | some p =>
        simp only [hu] at hag ⊢
        by_cases h1 : w.length = p.1.length
        · rw [ite_pos h1] at hag; rw [ite_pos h1, ite_pos h1]
          by_cases h2 : (tagCode p.1 p.2 w).length + 1 ≤ fuel
          · rw [ite_pos h2] at hag; rw [ite_pos h2, ite_pos h2]
            have hO := hag (tagCode p.1 p.2 w) (by simp)
            simp [hO]
          · rw [ite_neg h2, ite_neg h2]
        · rw [ite_neg h1, ite_neg h1]
    | univNPCheck =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      rw [evalProg, evalProg]
      cases hp : unpadNPInstance x with
      | none => rfl
      | some p =>
        rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
        simp only [hp] at hag ⊢
        split_ifs with hcond
        · simp only [hcond] at hag
          have h := ih_fuel _ hcond.2.2.2 O₁ O₂ (decodeProg code) x₀ w hag
          simp only [h]
        · rfl
    | queryOnLeft p₁ ih =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      simp only [List.mem_map] at hag
      have h := (Nat.eq_or_lt_of_le (Nat.div_le_self fuel 2)).elim
        (fun heq => by
          rw [heq]
          exact ih (fun q => O₁ (false :: q)) (fun q => O₂ (false :: q)) x w
            (fun q hq => hag (false :: q) ⟨q, by rw [heq]; exact hq, rfl⟩))
        (fun hlt => ih_fuel _ hlt (fun q => O₁ (false :: q)) (fun q => O₂ (false :: q)) p₁ x w
          (fun q hq => hag (false :: q) ⟨q, hq, rfl⟩))
      rw [evalProg, evalProg]
      simp only [h]
    | precompT t p₁ ih =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      simp only [List.mem_append] at hag
      have h1 := evalTransducer_congr t O₁ O₂ (fuel / 2) x (fun q hq => hag q (Or.inl hq))
      have h2 := (Nat.eq_or_lt_of_le (Nat.sub_le fuel (fuel / 2))).elim
        (fun heq => by
          rw [heq]
          exact ih O₁ O₂ (evalTransducer O₁ (fuel / 2) t x).1 w
            (fun q hq => hag q (Or.inr (by rw [heq]; exact hq))))
        (fun hlt => ih_fuel _ hlt O₁ O₂ p₁ (evalTransducer O₁ (fuel / 2) t x).1 w
          (fun q hq => hag q (Or.inr hq)))
      rw [evalProg, evalProg]
      simp only [← h1, h2]
    | withFuelP c k p₁ ih =>
      intro hag
      unfold evalProgQueries at hag; rw [evalProg] at hag
      have hmin : min fuel (polyBound c k x.length) ≤ fuel := Nat.min_le_left _ _
      have h := (Nat.eq_or_lt_of_le hmin).elim
        (fun heq => by
          rw [heq]
          exact ih O₁ O₂ x w (fun q hq => hag q (by rw [heq]; exact hq)))
        (fun hlt => ih_fuel _ hlt O₁ O₂ p₁ x w hag)
      rw [evalProg, evalProg]
      simp only [h]
    | runDFA init acc sf st =>
      intro _; rw [evalProg, evalProg]

/-- Every oracle query issued by `univNPCheck` on input `x` is strictly shorter than `x.length`. -/
theorem evalProg_univNPCheck_query_lt (O : Word → Bool) (fuel : Nat) (x w q : Word)
    (hq : q ∈ evalProgQueries O fuel .univNPCheck x w) :
    q.length < x.length := by
  simp only [evalProgQueries, evalProg] at hq
  cases hp : unpadNPInstance x with
  | none => simp [hp] at hq
  | some p =>
    rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
    simp only [hp] at hq
    split_ifs at hq with hcond
    · have hqlt := evalProg_query_length_lt O (polyBound ct kt x₀.length) (decodeProg code) x₀ w q hq
      have hpad := unpadNPInstance_padLen_lt hp
      omega
    · simp at hq

/-! ## Section 3: Relativized Complexity Classes & Polynomial-Time Reducibilities -/

/-- Disjoint tagged union `O ⊕ B` of two oracles: `false :: q ↦ O q`, `true :: q ↦ B q`. -/
def oracleJoin (O B : Word → Bool) : Word → Bool
  | [] => false
  | false :: q => O q
  | true :: q => B q

/-- Relativized deterministic polynomial time `P^O`. -/
def InPRel (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c k : Nat),
    ∀ x : Word, evalProgOut O (polyBound c k x.length) p x [] = L x

/-- Relativized nondeterministic polynomial time `NP^O`. -/
def InNPRel (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c_t k_t c_w k_w : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c_w k_w x.length ∧
        evalProgOut O (polyBound c_t k_t x.length) p x w = true

/-- Relativized co-nondeterministic polynomial time `co-NP^O`. -/
def InCoNPRel (O : Word → Bool) (L : Word → Bool) : Prop :=
  InNPRel O (fun x => !L x)

/-- Relativized `P^{NP^O}` (`Δ_2^{P,O}`). -/
def InPNPRel (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ K : Word → Bool, InNPRel O K ∧ InPRel (oracleJoin O K) L

/-- Relativized polynomial-time many-one reducibility `L₁ ≤_m^{p,O} L₂`. -/
def PolyManyOneRel (O : Word → Bool) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (t : OracleTransducer) (c k : Nat),
    ∀ x : Word, L₁ x = L₂ (evalTransducerOut O (polyBound c k x.length) t x)

/-- Relativized polynomial-time `m`-bounded truth-table reducibility `L₁ ≤_{m-tt}^{p,O} L₂`. -/
def PolyBoundedTTRel (O : Word → Bool) (m : Nat) (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (qs : Fin m → OracleTransducer) (evalTT : (Fin m → Bool) → OracleProg) (c k : Nat),
    ∀ x : Word,
      let ans : Fin m → Bool := fun i =>
        L₂ (evalTransducerOut O (polyBound c k x.length) (qs i) x)
      L₁ x = evalProgOut O (polyBound c k x.length) (evalTT ans) x []

/-- Relativized polynomial-time Turing reducibility `L₁ ≤_T^{p,O} L₂`. -/
def PolyTuringRel (O : Word → Bool) (L₁ L₂ : Word → Bool) : Prop :=
  InPRel (oracleJoin O L₂) L₁

/-- `S` is `≤_m^{p,O}`-complete for `NP^O`. -/
def IsNPManyOneComplete (O : Word → Bool) (S : Word → Bool) : Prop :=
  InNPRel O S ∧ ∀ L : Word → Bool, InNPRel O L → PolyManyOneRel O L S

/-- `S` is `≤_{m-tt}^{p,O}`-complete for `NP^O`. -/
def IsNPBoundedTTComplete (O : Word → Bool) (m : Nat) (S : Word → Bool) : Prop :=
  InNPRel O S ∧ ∀ L : Word → Bool, InNPRel O L → PolyBoundedTTRel O m L S

/-- `S` is `≤_T^{p,O}`-complete for `NP^O`. -/
def IsNPTuringComplete (O : Word → Bool) (S : Word → Bool) : Prop :=
  InNPRel O S ∧ ∀ L : Word → Bool, InNPRel O L → PolyTuringRel O L S

/-- Computable universal clocked `NP^O` complete language `univNP O`: accepts `z` iff
`unpadNPInstance z = some (code, ct, kt, cw, kw, x₀, padLen)`, both polynomial bounds fit within
`padLen`, and there exists a witness `w` of length `≤ polyBound cw kw x₀.length` accepted by
`decodeProg code` within fuel `polyBound ct kt x₀.length`. -/
def univNP (O : Word → Bool) (z : Word) : Bool :=
  match unpadNPInstance z with
  | none => false
  | some (code, ct, kt, cw, kw, x₀, padLen) =>
    let pt := polyBound ct kt x₀.length
    let pw := polyBound cw kw x₀.length
    if pw ≤ padLen ∧ pt ≤ padLen then
      (List.range (pw + 1)).any fun len =>
        (allWordsOfLen len).any fun w =>
          evalProgOut O pt (decodeProg code) x₀ w
    else false

/-- Semantic characterization of `univNP O z = true`. -/
theorem univNP_iff (O : Word → Bool) (z : Word) :
    univNP O z = true ↔
      ∃ code ct kt cw kw x₀ padLen,
        unpadNPInstance z = some (code, ct, kt, cw, kw, x₀, padLen) ∧
        polyBound cw kw x₀.length ≤ padLen ∧
        polyBound ct kt x₀.length ≤ padLen ∧
        ∃ w : Word, w.length ≤ polyBound cw kw x₀.length ∧
          evalProgOut O (polyBound ct kt x₀.length) (decodeProg code) x₀ w = true := by
  unfold univNP
  cases hp : unpadNPInstance z with
  | none => simp
  | some p =>
    rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
    simp only []
    split_ifs with hle
    · simp only [List.any_eq_true, List.mem_range, mem_allWordsOfLen]
      constructor
      · rintro ⟨len, hlen, w, hw, hacc⟩
        exact ⟨code, ct, kt, cw, kw, x₀, padLen, rfl, hle.1, hle.2, w, by omega, hacc⟩
      · rintro ⟨_, _, _, _, _, _, _, heq, _, _, w, hw, hacc⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨w.length, by omega, w, rfl, hacc⟩
    · constructor
      · intro h; cases h
      · rintro ⟨_, _, _, _, _, _, _, heq, hpw, hpt, _⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact absurd ⟨hpw, hpt⟩ hle

/-- Strict query-length locality of `univNP`: `univNP O₁ z = univNP O₂ z` whenever `O₁` and `O₂`
agree on all oracle strings of length strictly less than `z.length`. -/
theorem univNP_congr_lt {O₁ O₂ : Word → Bool} {z : Word}
    (h : ∀ q : Word, q.length < z.length → O₁ q = O₂ q) :
    univNP O₁ z = univNP O₂ z := by
  apply Bool.eq_iff_iff.mpr
  rw [univNP_iff, univNP_iff]
  have hstep : ∀ (code ct kt cw kw padLen : Nat) (x₀ w : Word),
      unpadNPInstance z = some (code, ct, kt, cw, kw, x₀, padLen) →
      polyBound ct kt x₀.length ≤ padLen →
      evalProgOut O₁ (polyBound ct kt x₀.length) (decodeProg code) x₀ w =
        evalProgOut O₂ (polyBound ct kt x₀.length) (decodeProg code) x₀ w := by
    intro code ct kt cw kw padLen x₀ w hp hle
    have hpad := unpadNPInstance_padLen_lt hp
    have heq := evalProg_congr O₁ O₂ (polyBound ct kt x₀.length) (decodeProg code) x₀ w fun q hq => by
      have hlt := evalProg_query_length_lt O₁ (polyBound ct kt x₀.length) (decodeProg code) x₀ w q hq
      exact h q (by omega)
    exact congrArg Prod.fst heq
  constructor
  · rintro ⟨code, ct, kt, cw, kw, x₀, padLen, hp, hpw, hpt, w, hw, hacc⟩
    exact ⟨code, ct, kt, cw, kw, x₀, padLen, hp, hpw, hpt, w, hw,
      (hstep _ _ _ _ _ _ _ _ hp hpt) ▸ hacc⟩
  · rintro ⟨code, ct, kt, cw, kw, x₀, padLen, hp, hpw, hpt, w, hw, hacc⟩
    exact ⟨code, ct, kt, cw, kw, x₀, padLen, hp, hpw, hpt, w, hw,
      (hstep _ _ _ _ _ _ _ _ hp hpt).symm ▸ hacc⟩

/-- `univNP O` belongs to `NP^O` for every oracle `O`. -/
theorem univNP_inNPRel (O : Word → Bool) : InNPRel O (univNP O) := by
  refine ⟨.univNPCheck, 1, 1, 1, 1, fun z => ?_⟩
  rw [univNP_iff]
  constructor
  · rintro ⟨code, ct, kt, cw, kw, x₀, padLen, hp, hpw, hpt, w, hw, hacc⟩
    have hpad := unpadNPInstance_padLen_lt hp
    have hpb11 : polyBound 1 1 z.length = z.length + 2 := by
      simp [polyBound]
    refine ⟨w, by omega, ?_⟩
    have hcond : w.length ≤ polyBound cw kw x₀.length ∧
        polyBound cw kw x₀.length ≤ padLen ∧
        polyBound ct kt x₀.length ≤ padLen ∧
        polyBound ct kt x₀.length < polyBound 1 1 z.length := by
      omega
    simp only [evalProgOut, evalProg, hp, hcond]
    exact hacc
  · rintro ⟨w, _, hacc⟩
    simp only [evalProgOut, evalProg] at hacc
    cases hp : unpadNPInstance z with
    | none => simp [hp] at hacc
    | some p =>
      rcases p with ⟨code, ct, kt, cw, kw, x₀, padLen⟩
      simp only [hp] at hacc
      split_ifs at hacc with hcond
      exact ⟨code, ct, kt, cw, kw, x₀, padLen, rfl, hcond.2.1, hcond.2.2.1, w, hcond.1, hacc⟩

/-- Every language in `NP^O` reduces to `univNP O` via a polynomial-time many-one reduction. -/
theorem univNP_manyOne_hard (O : Word → Bool) {L : Word → Bool} (hL : InNPRel O L) :
    PolyManyOneRel O L (univNP O) := by
  rcases hL with ⟨p, c_t, k_t, c_w, k_w, hp⟩
  refine ⟨.padUniversalT (encodeProg p) c_t k_t c_w k_w, 1, 0, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hp x, univNP_iff]
  simp only [evalTransducerOut, evalTransducer_padUniversalT, unpadNPInstance_padNPInstance]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨encodeProg p, c_t, k_t, c_w, k_w, x,
      max (polyBound c_t k_t x.length) (polyBound c_w k_w x.length),
      rfl, le_max_right _ _, le_max_left _ _, w, hw, ?_⟩
    simpa [decodeProg_encodeProg] using hacc
  · rintro ⟨_, _, _, _, _, _, _, heq, _, _, w, hw, hacc⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [decodeProg_encodeProg] at hacc
    exact ⟨w, hw, hacc⟩

/-- `univNP O` is `≤_m^{p,O}`-complete for `NP^O` for every oracle `O`. -/
theorem univNP_isNPManyOneComplete (O : Word → Bool) :
    IsNPManyOneComplete O (univNP O) :=
  ⟨univNP_inNPRel O, fun _ hL => univNP_manyOne_hard O hL⟩

/-- `P^O ⊆ NP^O` for every oracle `O`. -/
theorem inPRel_subset_inNPRel {O L : Word → Bool} (h : InPRel O L) : InNPRel O L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.maskWitness p, c, k, 0, 0, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨[], by simp [polyBound], ?_⟩
    simp only [evalProgOut, evalProg]
    change evalProgOut O (polyBound c k x.length) p x [] = true
    rw [hp x, hx]
  · rintro ⟨_, _, hacc⟩
    simp only [evalProgOut, evalProg] at hacc
    change evalProgOut O (polyBound c k x.length) p x [] = true at hacc
    rw [hp x] at hacc
    exact hacc

/-- `P^O` is closed under complementation for every oracle `O`. -/
theorem inPRel_compl {O L : Word → Bool} (h : InPRel O L) : InPRel O (fun x => !L x) := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.notP p, c, k, fun x => ?_⟩
  have hpx := hp x
  unfold evalProgOut at hpx ⊢
  rw [evalProg]
  simp [hpx]

/-- `P^O ⊆ co-NP^O` for every oracle `O`. -/
theorem inPRel_subset_inCoNPRel {O L : Word → Bool} (h : InPRel O L) : InCoNPRel O L :=
  inPRel_subset_inNPRel (inPRel_compl h)

/-- `NP^O ⊆ P^{NP^O}` for every oracle `O`. -/
theorem inNPRel_subset_inPNPRel {O L : Word → Bool} (h : InNPRel O L) : InPNPRel O L := by
  refine ⟨L, h, .queryT (.prependBit true .idT), 1, 1, fun x => ?_⟩
  have hle : x.length + 1 + 1 ≤ polyBound 1 1 x.length := by
    simp [polyBound]
  simp [evalProgOut, evalProg, hle, oracleJoin]

/-- `co-NP^O ⊆ P^{NP^O}` for every oracle `O`. -/
theorem inCoNPRel_subset_inPNPRel {O L : Word → Bool} (h : InCoNPRel O L) : InPNPRel O L := by
  refine ⟨fun x => !L x, h, .notP (.queryT (.prependBit true .idT)), 1, 1, fun x => ?_⟩
  have hle : x.length + 1 + 1 ≤ polyBound 1 1 x.length := by
    simp [polyBound]
  simp [evalProgOut, evalProg, hle, oracleJoin]

/-- `P^O` is closed downward under `≤_T^{p,O}` when the target language is in `P^O`. -/
theorem inPRel_of_polyManyOne {O L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRel O L₁ L₂) (h₂ : InPRel O L₂) : InPRel O L₁ := by
  rcases hred with ⟨t, c₁, k₁, ht⟩
  rcases h₂ with ⟨p, c₂, k₂, hp⟩
  rcases evalTransducer_output_polyBound t with ⟨c_o, k_o, ho⟩
  let c₃ := c₂ * (c_o + 2) ^ k₂
  let k₃ := k_o * k₂
  let C := 2 * (c₁ + c₃ + 1) + 2
  let K := max k₁ k₃
  refine ⟨.precompT (.withFuelT c₁ k₁ t) (.withFuelP c₂ k₂ p), C, K, fun x => ?_⟩
  have hhalf : polyBound (c₁ + c₃ + 1) K x.length ≤ polyBound C K x.length / 2 := by
    unfold polyBound
    have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
    have hmul : C * (x.length + 1) ^ K =
        2 * ((c₁ + c₃ + 1) * (x.length + 1) ^ K) + 2 * (x.length + 1) ^ K := by
      dsimp [C]; ring
    omega
  have h1 : polyBound c₁ k₁ x.length ≤ polyBound C K x.length / 2 := by
    have ha := polyBound_add_le c₁ k₁ c₃ k₃ x.length
    change polyBound c₁ k₁ x.length + polyBound c₃ k₃ x.length ≤
      polyBound (c₁ + c₃ + 1) K x.length at ha
    omega
  have hout : (evalTransducerOut O (polyBound c₁ k₁ x.length) t x).length ≤ polyBound c_o k_o x.length :=
    ho O (polyBound c₁ k₁ x.length) x
  have h2 : polyBound c₂ k₂ (evalTransducerOut O (polyBound c₁ k₁ x.length) t x).length ≤
      polyBound C K x.length - polyBound C K x.length / 2 := by
    have hcomp := le_trans (polyBound_mono hout) (polyBound_comp_le c_o k_o c₂ k₂ x.length)
    change polyBound c₂ k₂ (evalTransducerOut O (polyBound c₁ k₁ x.length) t x).length ≤
      polyBound c₃ k₃ x.length at hcomp
    have ha := polyBound_add_le c₁ k₁ c₃ k₃ x.length
    change polyBound c₁ k₁ x.length + polyBound c₃ k₃ x.length ≤
      polyBound (c₁ + c₃ + 1) K x.length at ha
    omega
  simp only [evalProgOut, evalProg, evalTransducer_withFuelT]
  have hmin1 : min (polyBound C K x.length / 2) (polyBound c₁ k₁ x.length) =
      polyBound c₁ k₁ x.length := Nat.min_eq_right h1
  rw [hmin1]
  have hmin2 : min (polyBound C K x.length - polyBound C K x.length / 2)
      (polyBound c₂ k₂ (evalTransducer O (polyBound c₁ k₁ x.length) t x).1.length) =
      polyBound c₂ k₂ (evalTransducerOut O (polyBound c₁ k₁ x.length) t x).length :=
    Nat.min_eq_right h2
  rw [hmin2]
  exact (hp (evalTransducerOut O (polyBound c₁ k₁ x.length) t x)).trans (ht x).symm

/-- `≤_m^{p,O}` implies `≤_{1-tt}^{p,O}` for all oracles `O` and languages `L₁, L₂`. -/
theorem polyManyOne_imp_boundedTT1 {O L₁ L₂ : Word → Bool}
    (h : PolyManyOneRel O L₁ L₂) : PolyBoundedTTRel O 1 L₁ L₂ := by
  rcases h with ⟨t, c, k, ht⟩
  refine ⟨fun _ => t, fun ans => .constB (ans 0), c, k, fun x => ?_⟩
  simpa [evalProgOut, evalProg] using ht x

/-- Monotonicity in query count: `≤_{m-tt}^{p,O}` implies `≤_{(m+1)-tt}^{p,O}`. -/
theorem polyBoundedTT_mono {O L₁ L₂ : Word → Bool} {m : Nat}
    (h : PolyBoundedTTRel O m L₁ L₂) : PolyBoundedTTRel O (m + 1) L₁ L₂ := by
  rcases h with ⟨qs, evalTT, c, k, hspec⟩
  refine ⟨fun i => if hi : i.val < m then qs ⟨i.val, hi⟩ else .idT,
    fun ans => evalTT (fun i => ans ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), c, k, fun x => ?_⟩
  simpa using hspec x

/-- Helper: `evalTransducer` under `oracleJoin O B` wrapped in `onLeftT` computes the same output
as direct evaluation under `O`, provided `2 * cap ≤ fuel`. -/
theorem evalTransducer_onLeftT_join (O B : Word → Bool) (t : OracleTransducer)
    (c k fuel : Nat) (x : Word) (hfuel : 2 * polyBound c k x.length ≤ fuel) :
    (evalTransducer (oracleJoin O B) fuel (.onLeftT (.withFuelT c k t)) x).1 =
      evalTransducerOut O (polyBound c k x.length) t x := by
  simp only [evalTransducer_onLeftT, evalTransducer_withFuelT, evalTransducerOut]
  have hhalf : polyBound c k x.length ≤ fuel / 2 := by omega
  have hmin : min (fuel / 2) (polyBound c k x.length) = polyBound c k x.length :=
    Nat.min_eq_right hhalf
  have hfn : (fun q => oracleJoin O B (false :: q)) = O := funext fun _ => rfl
  rw [hfn, hmin]

/-- Helper: `evalProg` under `oracleJoin O B` wrapped in `queryOnLeft` computes the same decision
as direct evaluation under `O`, provided `2 * cap ≤ fuel`. -/
theorem evalProg_queryOnLeft_join (O B : Word → Bool) (p : OracleProg)
    (c k fuel : Nat) (x w : Word) (hfuel : 2 * polyBound c k x.length ≤ fuel) :
    evalProgOut (oracleJoin O B) fuel (.queryOnLeft (.withFuelP c k p)) x w =
      evalProgOut O (polyBound c k x.length) p x w := by
  simp only [evalProgOut, evalProg]
  have hhalf : polyBound c k x.length ≤ fuel / 2 := by omega
  have hmin : min (fuel / 2) (polyBound c k x.length) = polyBound c k x.length :=
    Nat.min_eq_right hhalf
  have hfn : (fun q => oracleJoin O B (false :: q)) = O := funext fun _ => rfl
  rw [hfn, hmin]

/-- Every `≤_{2-tt}^{p,O}` reduction implies `≤_T^{p,O}` (`PolyTuringRel`). -/
theorem polyBoundedTT2_imp_turing {O L₁ L₂ : Word → Bool}
    (h : PolyBoundedTTRel O 2 L₁ L₂) : PolyTuringRel O L₁ L₂ := by
  rcases h with ⟨qs, evalTT, c, k, hspec⟩
  rcases evalTransducer_output_polyBound (qs 0) with ⟨c₀, k₀, ho₀⟩
  rcases evalTransducer_output_polyBound (qs 1) with ⟨c₁, k₁, ho₁⟩
  let q0Prog : OracleProg := .queryT (.prependBit true (.onLeftT (.withFuelT c k (qs 0))))
  let q1Prog : OracleProg := .queryT (.prependBit true (.onLeftT (.withFuelT c k (qs 1))))
  let evalB (b0 b1 : Bool) : OracleProg :=
    .queryOnLeft (.withFuelP c k (evalTT fun i => if i.val = 0 then b0 else b1))
  let prog : OracleProg :=
    .ifP q0Prog (.ifP q1Prog (evalB true true) (evalB true false))
      (.ifP q1Prog (evalB false true) (evalB false false))
  let K := max k (max k₀ k₁)
  let C := 8 * (c + c₀ + c₁ + 4)
  refine ⟨prog, C, K, fun x => ?_⟩
  have hK_k : (x.length + 1) ^ k ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hK_k0 : (x.length + 1) ^ k₀ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK_k1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK_1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hpb_c : polyBound c k x.length ≤ (c + 1) * (x.length + 1) ^ K := by
    unfold polyBound
    have := Nat.mul_le_mul_left c hK_k
    have : (c + 1) * (x.length + 1) ^ K = c * (x.length + 1) ^ K + (x.length + 1) ^ K := by ring
    omega
  have hpb_c0 : polyBound c₀ k₀ x.length ≤ (c₀ + 1) * (x.length + 1) ^ K := by
    unfold polyBound
    have := Nat.mul_le_mul_left c₀ hK_k0
    have : (c₀ + 1) * (x.length + 1) ^ K = c₀ * (x.length + 1) ^ K + (x.length + 1) ^ K := by ring
    omega
  have hpb_c1 : polyBound c₁ k₁ x.length ≤ (c₁ + 1) * (x.length + 1) ^ K := by
    unfold polyBound
    have := Nat.mul_le_mul_left c₁ hK_k1
    have : (c₁ + 1) * (x.length + 1) ^ K = c₁ * (x.length + 1) ^ K + (x.length + 1) ^ K := by ring
    omega
  set F := polyBound C K x.length
  have hF_def : F = 8 * (c + c₀ + c₁ + 4) * (x.length + 1) ^ K + 1 := rfl
  have hCsplit : 8 * (c + c₀ + c₁ + 4) * (x.length + 1) ^ K =
      8 * ((c + 1) * (x.length + 1) ^ K) + 8 * ((c₀ + 1) * (x.length + 1) ^ K) +
      8 * ((c₁ + 1) * (x.length + 1) ^ K) + 8 * (x.length + 1) ^ K := by ring
  set t0 := evalTransducerOut O (polyBound c k x.length) (qs 0) x
  set t1 := evalTransducerOut O (polyBound c k x.length) (qs 1) x
  have ht0_len : t0.length ≤ polyBound c₀ k₀ x.length := ho₀ O (polyBound c k x.length) x
  have ht1_len : t1.length ≤ polyBound c₁ k₁ x.length := ho₁ O (polyBound c k x.length) x
  have hF_ge : 8 * polyBound c k x.length + 8 * t0.length + 8 * t1.length + 8 ≤ F := by omega
  have hfn : (fun q => oracleJoin O L₂ (false :: q)) = O := funext fun _ => rfl
  -- Evaluate `q0Prog` under fuel `F`.
  have hq0_spec : (evalProg (oracleJoin O L₂) F q0Prog x []).1 = L₂ t0 ∧
      (evalProg (oracleJoin O L₂) F q0Prog x []).2.2 ≤ 2 * polyBound c k x.length + t0.length + 2 := by
    dsimp [q0Prog]
    simp only [evalProg, evalTransducer_prependBit, evalTransducer_onLeftT, evalTransducer_withFuelT, hfn]
    have hhalf0 : polyBound c k x.length ≤ F / 2 := by omega
    have hmin0 : min (F / 2) (polyBound c k x.length) = polyBound c k x.length :=
      Nat.min_eq_right hhalf0
    rw [hmin0]
    have hinv0 := (evalTransducer_fuel_inv O (qs 0) (polyBound c k x.length) x).1
    have hsub0 : F / 2 - (F / 2 - (polyBound c k x.length -
        (evalTransducer O (polyBound c k x.length) (qs 0) x).2.2)) =
        polyBound c k x.length - (evalTransducer O (polyBound c k x.length) (qs 0) x).2.2 := by
      omega
    rw [hsub0]
    have hfit0 : (true :: (evalTransducer O (polyBound c k x.length) (qs 0) x).1).length + 1 ≤
        F - 2 * (polyBound c k x.length - (evalTransducer O (polyBound c k x.length) (qs 0) x).2.2) := by
      simp only [List.length_cons]
      change t0.length + 1 + 1 ≤ _
      omega
    simp only [hfit0, ↓reduceIte, oracleJoin]
    refine ⟨rfl, ?_⟩
    simp only [List.length_cons]
    change F - (F - 2 * (polyBound c k x.length -
      (evalTransducer O (polyBound c k x.length) (qs 0) x).2.2) - (t0.length + 1 + 1)) ≤ _
    omega
  set F1 := F - (evalProg (oracleJoin O L₂) F q0Prog x []).2.2
  have hF1_ge : 4 * polyBound c k x.length + t1.length + 4 ≤ F1 := by omega
  -- Evaluate `q1Prog` under fuel `F1`.
  have hq1_spec : (evalProg (oracleJoin O L₂) F1 q1Prog x []).1 = L₂ t1 ∧
      (evalProg (oracleJoin O L₂) F1 q1Prog x []).2.2 ≤ 2 * polyBound c k x.length + t1.length + 2 := by
    dsimp [q1Prog]
    simp only [evalProg, evalTransducer_prependBit, evalTransducer_onLeftT, evalTransducer_withFuelT, hfn]
    have hhalf1 : polyBound c k x.length ≤ F1 / 2 := by omega
    have hmin1 : min (F1 / 2) (polyBound c k x.length) = polyBound c k x.length :=
      Nat.min_eq_right hhalf1
    rw [hmin1]
    have hinv1 := (evalTransducer_fuel_inv O (qs 1) (polyBound c k x.length) x).1
    have hsub1 : F1 / 2 - (F1 / 2 - (polyBound c k x.length -
        (evalTransducer O (polyBound c k x.length) (qs 1) x).2.2)) =
        polyBound c k x.length - (evalTransducer O (polyBound c k x.length) (qs 1) x).2.2 := by
      omega
    rw [hsub1]
    have hfit1 : (true :: (evalTransducer O (polyBound c k x.length) (qs 1) x).1).length + 1 ≤
        F1 - 2 * (polyBound c k x.length - (evalTransducer O (polyBound c k x.length) (qs 1) x).2.2) := by
      simp only [List.length_cons]
      change t1.length + 1 + 1 ≤ _
      omega
    simp only [hfit1, ↓reduceIte, oracleJoin]
    refine ⟨rfl, ?_⟩
    simp only [List.length_cons]
    change F1 - (F1 - 2 * (polyBound c k x.length -
      (evalTransducer O (polyBound c k x.length) (qs 1) x).2.2) - (t1.length + 1 + 1)) ≤ _
    omega
  set F2 := F1 - (evalProg (oracleJoin O L₂) F1 q1Prog x []).2.2
  have hF2_ge : 2 * polyBound c k x.length ≤ F2 := by omega
  have heval_eq : ∀ b0 b1 : Bool,
      evalProgOut (oracleJoin O L₂) F2 (evalB b0 b1) x [] =
        evalProgOut O (polyBound c k x.length)
          (evalTT fun i => if i.val = 0 then b0 else b1) x [] :=
    fun b0 b1 => evalProg_queryOnLeft_join O L₂ _ c k F2 x [] hF2_ge
  have hans_eq : (fun i : Fin 2 => if i.val = 0 then L₂ t0 else L₂ t1) =
      (fun i : Fin 2 => L₂ (evalTransducerOut O (polyBound c k x.length) (qs i) x)) := by
    funext i
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · rfl
    · omega
  have hmain := hspec x
  dsimp only [evalProgOut, prog]
  rw [evalProg]
  dsimp only []
  change (if (evalProg (oracleJoin O L₂) F q0Prog x []).1 = true then
      evalProg (oracleJoin O L₂) F1 (.ifP q1Prog (evalB true true) (evalB true false)) x []
    else
      evalProg (oracleJoin O L₂) F1 (.ifP q1Prog (evalB false true) (evalB false false)) x []).1 = L₁ x
  rw [hq0_spec.1]
  cases hb0 : L₂ t0 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [evalProg]
    dsimp only []
    change (if (evalProg (oracleJoin O L₂) F1 q1Prog x []).1 = true then
        evalProg (oracleJoin O L₂) F2 (evalB false true) x []
      else evalProg (oracleJoin O L₂) F2 (evalB false false) x []).1 = L₁ x
    rw [hq1_spec.1]
    cases hb1 : L₂ t1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · change evalProgOut (oracleJoin O L₂) F2 (evalB false false) x [] = L₁ x
      rw [heval_eq, hmain, ← hans_eq, hb0, hb1]
    · change evalProgOut (oracleJoin O L₂) F2 (evalB false true) x [] = L₁ x
      rw [heval_eq, hmain, ← hans_eq, hb0, hb1]
  · rw [evalProg]
    dsimp only []
    change (if (evalProg (oracleJoin O L₂) F1 q1Prog x []).1 = true then
        evalProg (oracleJoin O L₂) F2 (evalB true true) x []
      else evalProg (oracleJoin O L₂) F2 (evalB true false) x []).1 = L₁ x
    rw [hq1_spec.1]
    cases hb1 : L₂ t1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · change evalProgOut (oracleJoin O L₂) F2 (evalB true false) x [] = L₁ x
      rw [heval_eq, hmain, ← hans_eq, hb0, hb1]
    · change evalProgOut (oracleJoin O L₂) F2 (evalB true true) x [] = L₁ x
      rw [heval_eq, hmain, ← hans_eq, hb0, hb1]

/-- Every `≤_m^{p,O}` reduction implies `≤_T^{p,O}` (`PolyTuringRel`). -/
theorem polyManyOne_imp_turing {O L₁ L₂ : Word → Bool}
    (h : PolyManyOneRel O L₁ L₂) : PolyTuringRel O L₁ L₂ :=
  polyBoundedTT2_imp_turing (polyBoundedTT_mono (polyManyOne_imp_boundedTT1 h))

/-- Every `≤_{2-tt}^{p,O}`-complete set for `NP^O` is also `≤_T^{p,O}`-complete for `NP^O`. -/
theorem isNPBoundedTT2Complete_imp_turing {O S : Word → Bool}
    (h : IsNPBoundedTTComplete O 2 S) : IsNPTuringComplete O S :=
  ⟨h.1, fun _ hL => polyBoundedTT2_imp_turing (h.2 _ hL)⟩

/-! ## Section 4: Abstract Resource-Bounded Finite-Injury Priority Engine -/

/-- Classification of a requirement in a Buhrman–Torenvliet priority list. -/
inductive ReqKind where
  -- Positive global coding requirement `C_e` encoding a language into oracle blocks.
  | coding
  -- Negative diagonalization requirement `D_i` preserving finite computation restraints.
  | diag
  deriving DecidableEq, Repr

/-- A finite computation restraint protecting all oracle queries of length `< bound`. -/
structure Restraint where
  -- Strict length ceiling: all oracle bits `q` with `q.length < bound` are protected.
  bound : Nat
  deriving DecidableEq, Repr

/-- A single priority-indexed requirement `R_k` with semantic satisfaction predicate on an oracle. -/
structure Requirement where
  -- Priority rank (smaller index = strictly higher priority).
  priority : Nat
  -- Whether this requirement is a positive coding or negative diagonalization requirement.
  kind : ReqKind
  -- Semantic truth condition on an oracle `A`.
  satisfied : (Word → Bool) → Prop

/-- Snapshot of a finite-injury priority construction at stage `s`. -/
structure InjuryStage where
  -- Current construction stage index `s`.
  stage : Nat
  -- Current finite-stage oracle approximation `A_s`.
  oracle : Word → Bool
  -- Current restraint `r(k, s)` maintained by priority-`k` requirement at stage `s`.
  restraint : Nat → Restraint
  -- Which requirement priority `j` (if any) acts at stage `s → s + 1`.
  acted : Option Nat
  -- Minimum oracle-string length modified during transition `s → s + 1`.
  modMinLen : Nat

/-- Abstract Buhrman–Torenvliet (1994) resource-bounded finite-injury priority run.
Encapsulates the priority-respecting restraint discipline, explicit per-requirement action budgets
`actionBudget j`, and length separation guaranteeing pointwise limit-oracle convergence. -/
structure PriorityRun where
  -- Stage sequence `s ↦ InjuryStage`.
  stages : Nat → InjuryStage
  -- Stage index coherence: `(stages s).stage = s`.
  stage_index : ∀ s, (stages s).stage = s
  -- Idle stages leave the oracle unchanged everywhere.
  idle_preserves : ∀ s, (stages s).acted = none →
    ∀ q, (stages (s + 1)).oracle q = (stages s).oracle q
  -- Every transition `s → s + 1` leaves all strings strictly shorter than `modMinLen` unchanged.
  mod_preserves_below : ∀ s q, q.length < (stages s).modMinLen →
    (stages (s + 1)).oracle q = (stages s).oracle q
  -- Priority rule: when requirement `j` acts at stage `s`, it respects every strictly
  -- higher-priority restraint `r(k, s)` (`k < j`).
  respects_higher_restraint : ∀ s j k, (stages s).acted = some j → k < j →
    ((stages s).restraint k).bound ≤ (stages s).modMinLen
  -- Once no requirement `j ≤ k` acts at stage `s`, requirement `k`'s restraint does not shrink.
  restraint_preserved_uninjured : ∀ s k,
    (∀ j ≤ k, (stages s).acted ≠ some j) →
    ((stages s).restraint k).bound ≤ ((stages (s + 1)).restraint k).bound
  -- Explicit upper bound `f(j)` on the number of stages at which requirement `j` acts.
  actionBudget : Nat → Nat
  -- Concrete finite witness set bounding all stages at which requirement `j` acts.
  actionStages : Nat → Finset Nat
  -- Cardinality bound: `(actionStages j).card ≤ actionBudget j`.
  actionStages_card_le : ∀ j, (actionStages j).card ≤ actionBudget j
  -- Completeness of `actionStages`: every action of requirement `j` occurs in `actionStages j`.
  acted_mem_actionStages : ∀ s j, (stages s).acted = some j → s ∈ actionStages j
  -- Length separation: for every string length `L`, there is a priority cutoff `K` such that
  -- every action by a requirement `j ≥ K` only modifies strings of length `≥ L`.
  length_separation : ∀ L : Nat, ∃ K : Nat,
    ∀ s j, (stages s).acted = some j → K ≤ j → L ≤ (stages s).modMinLen

/-- Finite set of all stages at which any strictly higher-priority requirement `j < k` acts
(the complete injury set for priority `k`). -/
def PriorityRun.injurySet (run : PriorityRun) (k : Nat) : Finset Nat :=
  (Finset.range k).biUnion run.actionStages

/-- Every stage at which a higher-priority requirement `j < k` acts lies in `run.injurySet k`. -/
theorem PriorityRun.higher_acted_mem_injurySet (run : PriorityRun) {s j k : Nat}
    (hact : (run.stages s).acted = some j) (hjk : j < k) :
    s ∈ run.injurySet k := by
  unfold PriorityRun.injurySet
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, run.acted_mem_actionStages s j hact⟩

/-- Master injury-count upper bound: priority `k` suffers at most `∑_{j < k} actionBudget j`
total injuries from higher-priority requirements. -/
theorem PriorityRun.injurySet_card_le (run : PriorityRun) (k : Nat) :
    (run.injurySet k).card ≤ ∑ j ∈ Finset.range k, run.actionBudget j := by
  unfold PriorityRun.injurySet
  exact le_trans Finset.card_biUnion_le
    (Finset.sum_le_sum fun j _ => run.actionStages_card_le j)

/-- Specialization for simple `≤ 1`-action requirements: `injuries(k) ≤ k`. -/
theorem PriorityRun.injurySet_card_le_linear (run : PriorityRun)
    (h1 : ∀ j, run.actionBudget j ≤ 1) (k : Nat) :
    (run.injurySet k).card ≤ k := by
  calc (run.injurySet k).card
      ≤ ∑ j ∈ Finset.range k, run.actionBudget j := run.injurySet_card_le k
    _ ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => h1 j
    _ = k := by simp

/-- Geometric sum identity `∑_{j < k} 2^j = 2^k - 1`. -/
theorem sum_two_pow_range (k : Nat) :
    ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    omega

/-- Specialization for cascading `≤ 2^j`-action requirements: `injuries(k) ≤ 2^k - 1`. -/
theorem PriorityRun.injurySet_card_le_cascading (run : PriorityRun)
    (h2 : ∀ j, run.actionBudget j ≤ 2 ^ j) (k : Nat) :
    (run.injurySet k).card ≤ 2 ^ k - 1 := by
  calc (run.injurySet k).card
      ≤ ∑ j ∈ Finset.range k, run.actionBudget j := run.injurySet_card_le k
    _ ≤ ∑ j ∈ Finset.range k, 2 ^ j := Finset.sum_le_sum fun j _ => h2 j
    _ = 2 ^ k - 1 := sum_two_pow_range k

/-- Abstract cascading-injury recurrence theorem (`bt94_cascading_injury_budget`):
if every requirement `k` acts at most once initially plus at most once after each injury by any
strictly higher-priority requirement `j < k`, then `actions k ≤ 2 ^ k` and total higher-priority
injuries `∑_{j < k} actions j ≤ 2 ^ k - 1`. -/
theorem bt94_cascading_injury_budget (actions : Nat → Nat)
    (hrec : ∀ k, actions k ≤ 1 + ∑ j ∈ Finset.range k, actions j) :
    ∀ k, actions k ≤ 2 ^ k ∧ ∑ j ∈ Finset.range k, actions j ≤ 2 ^ k - 1 := by
  intro k
  induction k with
  | zero =>
    have h0 := hrec 0
    simp at h0 ⊢
    exact h0
  | succ m ih =>
    have hsum : ∑ j ∈ Finset.range (m + 1), actions j ≤ 2 ^ (m + 1) - 1 := by
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      omega
    have hact : actions (m + 1) ≤ 2 ^ (m + 1) := by
      have hm := hrec (m + 1)
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    exact ⟨hact, hsum⟩

/-- Explicit strict upper bound on a finite set of natural numbers (always strictly greater
than every member of `S`). -/
def strictSupFinset (S : Finset Nat) : Nat :=
  (∑ x ∈ S, x) + 1

/-- Every element of `S` is strictly less than `strictSupFinset S`. -/
theorem lt_strictSupFinset {S : Finset Nat} {s : Nat} (hs : s ∈ S) :
    s < strictSupFinset S := by
  unfold strictSupFinset
  have hle : s ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hs
  omega

/-- Explicit stabilization stage `s*(k)` after which NO strictly higher-priority requirement
`j < k` ever acts again. -/
def PriorityRun.stabStage (run : PriorityRun) (k : Nat) : Nat :=
  strictSupFinset (run.injurySet k)

/-- Explicit final stage `s**(k)` after which NO requirement `j ≤ k` (including `k` itself)
ever acts again. -/
def PriorityRun.finalStage (run : PriorityRun) (k : Nat) : Nat :=
  strictSupFinset (run.injurySet (k + 1))

/-- After `run.stabStage k`, no strictly higher-priority requirement `j < k` ever acts. -/
theorem PriorityRun.no_higher_action_after_stab (run : PriorityRun) (k : Nat) :
    ∀ s ≥ run.stabStage k, ∀ j < k, (run.stages s).acted ≠ some j := by
  intro s hs j hjk hact
  have hmem := run.higher_acted_mem_injurySet hact hjk
  have hlt := lt_strictSupFinset hmem
  unfold PriorityRun.stabStage at hs
  omega

/-- After `run.finalStage k`, no requirement `j ≤ k` ever acts. -/
theorem PriorityRun.no_le_action_after_final (run : PriorityRun) (k : Nat) :
    ∀ s ≥ run.finalStage k, ∀ j ≤ k, (run.stages s).acted ≠ some j := by
  intro s hs j hjk
  exact run.no_higher_action_after_stab (k + 1) s hs j (by omega)

/-- Monotonicity of `k`'s restraint for all stages `t ≥ s ≥ run.finalStage k`. -/
theorem PriorityRun.restraint_mono_after_final (run : PriorityRun) (k s : Nat)
    (hs : run.finalStage k ≤ s) :
    ∀ t ≥ s, ((run.stages s).restraint k).bound ≤ ((run.stages t).restraint k).bound := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simp
  | succ m ih =>
    have hstep := run.restraint_preserved_uninjured (s + m) k
      (run.no_le_action_after_final k (s + m) (by omega))
    exact le_trans ih hstep

/-- Stage-to-stage oracle preservation below `k`'s restraint after `run.finalStage k`. -/
theorem PriorityRun.oracle_preserved_below_restraint (run : PriorityRun) (k s : Nat)
    (hs : run.finalStage k ≤ s) :
    ∀ t ≥ s, ∀ q : Word, q.length < ((run.stages s).restraint k).bound →
      (run.stages t).oracle q = (run.stages s).oracle q := by
  intro t ht q hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    have hstep : s + (m + 1) = s + m + 1 := by omega
    rw [hstep]
    cases hact : (run.stages (s + m)).acted with
    | none => exact run.idle_preserves (s + m) hact q
    | some j =>
      have hkj : k < j := by
        by_contra hle
        exact run.no_le_action_after_final k (s + m) (by omega) j (by omega) hact
      have hrmono := run.restraint_mono_after_final k s hs (s + m) (by omega)
      have hresp := run.respects_higher_restraint (s + m) j k hact hkj
      exact run.mod_preserves_below (s + m) q (by omega)

/-- Every word length `L` has a freeze stage after which all oracle bits of length `< L`
never change again. -/
theorem PriorityRun.exists_freeze_stage (run : PriorityRun) (L : Nat) :
    ∃ S : Nat, ∀ t ≥ S, ∀ q : Word, q.length < L →
      (run.stages t).oracle q = (run.stages S).oracle q := by
  obtain ⟨K, hK⟩ := run.length_separation L
  refine ⟨run.stabStage K, fun t ht q hq => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    have hstep : run.stabStage K + (m + 1) = run.stabStage K + m + 1 := by omega
    rw [hstep]
    cases hact : (run.stages (run.stabStage K + m)).acted with
    | none => exact run.idle_preserves (run.stabStage K + m) hact q
    | some j =>
      have hge : K ≤ j := by
        by_contra hlt
        exact run.no_higher_action_after_stab K (run.stabStage K + m) (by omega) j (by omega) hact
      have hmin := hK (run.stabStage K + m) j hact hge
      exact run.mod_preserves_below (run.stabStage K + m) q (by omega)

/-- Noncomputable limit oracle `A = lim_s A_s` of a `PriorityRun`. -/
noncomputable def PriorityRun.limitOracle (run : PriorityRun) (q : Word) : Bool :=
  let S := Classical.choose (run.exists_freeze_stage (q.length + 1))
  (run.stages S).oracle q

/-- Pointwise convergence of every string `q` to `run.limitOracle q`. -/
theorem PriorityRun.limitOracle_stabilizes (run : PriorityRun) (q : Word) :
    ∃ S : Nat, ∀ t ≥ S, (run.stages t).oracle q = run.limitOracle q := by
  let S := Classical.choose (run.exists_freeze_stage (q.length + 1))
  have hS := Classical.choose_spec (run.exists_freeze_stage (q.length + 1))
  exact ⟨S, fun t ht => hS t ht q (by omega)⟩

/-- Uniform convergence on all words of length `< L`: after a single stage `S`, `(run.stages t).oracle`
equals `run.limitOracle` on every word shorter than `L`. -/
theorem PriorityRun.limitOracle_agrees_below_len (run : PriorityRun) (L : Nat) :
    ∃ S : Nat, ∀ t ≥ S, ∀ q : Word, q.length < L →
      (run.stages t).oracle q = run.limitOracle q := by
  obtain ⟨S, hS⟩ := run.exists_freeze_stage L
  refine ⟨S, fun t ht q hq => ?_⟩
  obtain ⟨Sq, hSq⟩ := run.limitOracle_stabilizes q
  let M := max t Sq
  have h1 : (run.stages M).oracle q = (run.stages S).oracle q := hS M (le_trans ht (le_max_left _ _)) q hq
  have h2 : (run.stages M).oracle q = run.limitOracle q := hSq M (le_max_right _ _)
  have h3 : (run.stages t).oracle q = (run.stages S).oracle q := hS t ht q hq
  rw [h3, ← h1, h2]

/-- **Restraint-Preservation & Query-Locality Lemma (`bt94_limit_oracle_agrees_on_restraint`):**
Once stage `s ≥ run.finalStage k` establishes restraint `Q ≤ ((run.stages s).restraint k).bound`,
1. The limit oracle `A = run.limitOracle` agrees identically with `(run.stages s).oracle` on every
   string `q` of length `< Q`;
2. Every clocked `OracleProg` `p` running with fuel `≤ Q` produces the exact same decision, query
   trace, and spent fuel under `A` as under `(run.stages s).oracle`;
3. Every clocked `OracleTransducer` `t` running with fuel `≤ Q` produces the exact same output word,
   query trace, and remaining fuel under `A` as under `(run.stages s).oracle`. -/
theorem bt94_limit_oracle_agrees_on_restraint (run : PriorityRun) (k s Q : Nat)
    (hs : run.finalStage k ≤ s)
    (hQ : Q ≤ ((run.stages s).restraint k).bound) :
    (∀ q : Word, q.length < Q → run.limitOracle q = (run.stages s).oracle q) ∧
    (∀ (fuel : Nat) (p : OracleProg) (x w : Word), fuel ≤ Q →
      evalProg run.limitOracle fuel p x w = evalProg (run.stages s).oracle fuel p x w) ∧
    (∀ (fuel : Nat) (t : OracleTransducer) (x : Word), fuel ≤ Q →
      evalTransducer run.limitOracle fuel t x = evalTransducer (run.stages s).oracle fuel t x) := by
  have hbit : ∀ q : Word, q.length < Q → run.limitOracle q = (run.stages s).oracle q := by
    intro q hq
    obtain ⟨Sq, hSq⟩ := run.limitOracle_stabilizes q
    let t := max s Sq
    have h1 := run.oracle_preserved_below_restraint k s hs t (le_max_left _ _) q (by omega)
    have h2 := hSq t (le_max_right _ _)
    rw [← h2, h1]
  refine ⟨hbit, fun fuel p x w hf => ?_, fun fuel t x hf => ?_⟩
  · exact (evalProg_congr (run.stages s).oracle run.limitOracle fuel p x w fun q hq =>
      (hbit q (lt_of_lt_of_le (evalProg_query_length_lt _ fuel p x w q hq) hf)).symm).symm
  · exact (evalTransducer_congr t (run.stages s).oracle run.limitOracle fuel x fun q hq =>
      (hbit q (lt_of_lt_of_le (evalTransducer_query_length_lt _ t fuel x q hq) hf)).symm).symm

/-- **Master Injury Convergence Theorem (`bt94_finite_injury_stabilization`):**
For any `PriorityRun` and well-ordered family of requirements `reqs : Nat → Requirement`:
1. Every requirement `k` suffers at most `∑_{j < k} run.actionBudget j` injuries from higher-priority
   requirements (`run.injurySet k`);
2. Every requirement `k` reaches explicit stabilization stages `run.stabStage k` (no higher actions)
   and `run.finalStage k` (no actions at priority `≤ k`);
3. If every requirement `k` is locally satisfied at some stage `s ≥ run.finalStage k` by a property
   that transfers to any oracle agreeing below `((run.stages s).restraint k).bound`, then **every**
   requirement `reqs k` is permanently satisfied in the limit oracle `A = run.limitOracle`. -/
theorem bt94_finite_injury_stabilization (run : PriorityRun) (reqs : Nat → Requirement)
    (hlocal : ∀ k : Nat, ∃ s : Nat, run.finalStage k ≤ s ∧
      ∀ A : Word → Bool,
        (∀ q : Word, q.length < ((run.stages s).restraint k).bound →
          A q = (run.stages s).oracle q) →
        (reqs k).satisfied A) :
    (∀ k : Nat, (run.injurySet k).card ≤ ∑ j ∈ Finset.range k, run.actionBudget j) ∧
    (∀ k : Nat, ∀ s ≥ run.stabStage k, ∀ j < k, (run.stages s).acted ≠ some j) ∧
    (∀ q : Word, ∃ S : Nat, ∀ t ≥ S, (run.stages t).oracle q = run.limitOracle q) ∧
    (∀ k : Nat, (reqs k).satisfied run.limitOracle) := by
  refine ⟨fun k => run.injurySet_card_le k,
    fun k => run.no_higher_action_after_stab k,
    fun q => run.limitOracle_stabilizes q,
    fun k => ?_⟩
  obtain ⟨s, hs, htrans⟩ := hlocal k
  have hag := (bt94_limit_oracle_agrees_on_restraint run k s
    ((run.stages s).restraint k).bound hs (le_refl _)).1
  exact htrans run.limitOracle hag

end PNP.BT94

