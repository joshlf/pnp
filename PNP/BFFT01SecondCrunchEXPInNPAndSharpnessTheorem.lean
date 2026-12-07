/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BFFT01RelativizedExpAndHierarchyBoundsCore
import PNP.BFFT01FirstCrunchNEXPInPNPCore

/-!
# Second Big Crunch Oracle (`EXP^B = UP^B = NP^B = co-NP^B`, `P^B ⊊ UP^B`) and Sharpness Bounds

This module formalizes the second main oracle theorem and sharpness boundary analysis of Buhrman,
Fenner, Fortnow, and Torenvliet (2001), *"Two Oracles That Force a Big Crunch"*, *Computational
Complexity* **10**(1):22–32 (`doi:10.1007/s00037-001-8190-2`):

> There exists an oracle `B : Word → Bool` such that `EXP^B = UP^B = NP^B = co-NP^B` while
> simultaneously `P^B ⊊ UP^B = NP^B = EXP^B`.

## Proof Architecture: Forward Hidden-Key Coding with Explicit `P^B` Diagonalization

1. **Universal `EXP` Predicate (`univEXP`):** For any padded instance `z`, `univEXP O z` evaluates
   the decoded deterministic machine inside strict `< 2 ^ z.length` fuel, yielding a deterministic
   negative-query freeze set `univEXPFreeze O z` of cardinality `< 2 ^ z.length` whose preservation
   locks both accepting and rejecting outcomes under every monotone oracle extension.
2. **Injury-Free Forward Stage Construction (`stateB`):** Stage `m` maintains disjoint finite sets
   `(oracle, frozen)` with `frozen.card < 2 ^ (2 * m)`:
   - *Phase 1 (Explicit `P^B` Diagonalization):* At strictly increasing sparse stages
     `m = diagStage s ≥ 2`, the `s`-th deterministic polynomial-time machine is simulated on
     `1^{4m}` inside `< 2 ^ (2m)` steps, its negative queries are frozen, and if it does not
     accept, a single unfrozen witness `y* ∈ {0,1}^{4m}` is inserted at `encodeDiagB (4m) y*`.
   - *Phase 2 (Unique Hidden-Key `UP^B ∩ co-UP^B` Coding):* Every word `z ∈ {0,1}^m` is processed
     sequentially: `univEXP` is evaluated and its `< 2 ^ m` negative queries are frozen, leaving
     `frozen.card < 3 * 2 ^ (2m) < 2 ^ (3m + 4) = 2 ^ (keyBLen m)`, so pigeonhole supplies a key
     `k_z ∈ {0,1}^{keyBLen m}` avoiding `frozen` at both truth bits; `encodeCodeB z k_z b_z` is
     inserted into `oracle`.
3. **Second Big Crunch, Unified Master Theorem, Sharpness, and Concrete Witnesses:** Passing to
   the monotone limit `crunchOracleB` yields `InEXPRel B = InUPRel B = InNPRel B = InCoNPRel B`
   alongside the explicit unary separation witness `diagLangB B ∈ InUPRel B \ InPRel B`. We then
   assemble `bfft01_two_oracles_master_theorem`, prove the four unconditional sharpness
   impossibility boundaries (`bfft01_crunch_impossibility_boundaries`), and verify concrete finite
   combinatorial witnesses (`m = 4` `max_lex` 4-query adaptive recovery with monotone flip adversary,
   and `{0,1}^4` unique hidden-key lookup versus bounded-query blindness) by `decide`.
-/

namespace PNP.BFFT01SecondCrunchEXPInNPAndSharpnessTheorem

open PNP.BFFT01RelativizedExpAndHierarchyBoundsCore
open PNP.BFFT01FirstCrunchNEXPInPNPCore

private theorem ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Section 1: Universal `EXP` Predicate and Deterministic Freeze Sets -/

/-- Computable universal `EXP` predicate on padded instances `z`, guarded so that every evaluated
deterministic machine uses fuel `< 2 ^ z.length`. -/
def univEXP (O : Word → Bool) (z : Word) : Bool :=
  match unpadInstance z with
  | none => false
  | some (packed, x, _) =>
    let p := Nat.unpair packed
    let ck := Nat.unpair p.2
    if expBound ck.1 ck.2 x.length < 2 ^ z.length then
      (evalProg O (decodeProg p.1) x [] (expBound ck.1 ck.2 x.length)).1 == some true
    else
      false

/-- Negative-query freeze set for `univEXP O z`: records every query `q` issued during the
deterministic run of `univEXP O z` with `O q = false`. -/
def univEXPFreeze (O : Word → Bool) (z : Word) : Finset Word :=
  match unpadInstance z with
  | none => ∅
  | some (packed, x, _) =>
    let p := Nat.unpair packed
    let ck := Nat.unpair p.2
    if expBound ck.1 ck.2 x.length < 2 ^ z.length then
      ((evalProg O (decodeProg p.1) x [] (expBound ck.1 ck.2 x.length)).2.filter
        (fun q => !O q)).toFinset
    else
      ∅

/-- Cardinality bound on `univEXPFreeze O z`: strictly fewer than `2 ^ z.length` queries. -/
theorem univEXPFreeze_card_lt (O : Word → Bool) (z : Word) :
    (univEXPFreeze O z).card < 2 ^ z.length := by
  unfold univEXPFreeze
  cases hu : unpadInstance z with
  | none => exact Nat.two_pow_pos _
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    dsimp only
    split_ifs with hlt
    · have h1 := List.toFinset_card_le
        ((evalProg O (decodeProg (Nat.unpair packed).1) x []
          (expBound (Nat.unpair (Nat.unpair packed).2).1
            (Nat.unpair (Nat.unpair packed).2).2 x.length)).2.filter (fun q => !O q))
      have h2 := List.length_filter_le (fun q => !O q)
        (evalProg O (decodeProg (Nat.unpair packed).1) x []
          (expBound (Nat.unpair (Nat.unpair packed).2).1
            (Nat.unpair (Nat.unpair packed).2).2 x.length)).2
      have h3 := evalProg_queries_length_le O (decodeProg (Nat.unpair packed).1) x []
        (expBound (Nat.unpair (Nat.unpair packed).2).1
          (Nat.unpair (Nat.unpair packed).2).2 x.length)
      exact Nat.lt_of_le_of_lt (le_trans (le_trans h1 h2) h3) hlt
    · exact Nat.two_pow_pos _

/-- Every word in `univEXPFreeze O z` evaluates to `false` under `O`. -/
theorem univEXPFreeze_all_false (O : Word → Bool) (z : Word) :
    ∀ q ∈ univEXPFreeze O z, O q = false := by
  intro q hq
  unfold univEXPFreeze at hq
  cases hu : unpadInstance z with
  | none => simp [hu] at hq
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    simp only [hu] at hq
    split_ifs at hq with hlt
    · simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hq
      exact hq.2
    · exact absurd hq (Finset.notMem_empty q)

/-- Exact two-sided preservation of `univEXP`: any oracle `O₂` extending `O₁` positively while
keeping every query in `univEXPFreeze O₁ z` false agrees with `O₁` on `univEXP` at `z`. -/
theorem univEXP_preserved_of_freeze {O₁ O₂ : Word → Bool} {z : Word}
    (hmono : ∀ q, O₁ q = true → O₂ q = true)
    (hfrz : ∀ q ∈ univEXPFreeze O₁ z, O₂ q = false) :
    univEXP O₂ z = univEXP O₁ z := by
  unfold univEXP
  cases hu : unpadInstance z with
  | none => rfl
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    dsimp only
    split_ifs with hlt
    · have hagree : ∀ q ∈ (evalProg O₁ (decodeProg (Nat.unpair packed).1) x []
          (expBound (Nat.unpair (Nat.unpair packed).2).1
            (Nat.unpair (Nat.unpair packed).2).2 x.length)).2,
          O₁ q = O₂ q := by
        intro q hq
        cases hO1 : O₁ q with
        | true => exact (hmono q hO1).symm
        | false =>
          have hq_frz : q ∈ univEXPFreeze O₁ z := by
            unfold univEXPFreeze
            rw [hu]; dsimp only; rw [ite_pos hlt]
            simp only [List.mem_toFinset, List.mem_filter]
            exact ⟨hq, by simp [hO1]⟩
          exact (hfrz q hq_frz).symm
      rw [← evalProg_congr hagree]
    · rfl

/-- Universal completeness of `univEXP` on `padEXPInstance`: for any language `L` decided by
a deterministic `EXP` machine `(p, c_t, k_t)`, `univEXP O (padEXPInstance ... x) = L x`. -/
theorem univEXP_padEXPInstance {O L : Word → Bool} {p : OracleProg} {c_t k_t : Nat}
    (hp : ∀ x : Word, (evalProg O p x [] (expBound c_t k_t x.length)).1 = some (L x))
    (x : Word) :
    univEXP O (padEXPInstance (encodeProg p) c_t k_t x) = L x := by
  set z := padEXPInstance (encodeProg p) c_t k_t x
  have hlen : z.length =
      Nat.pair (encodeProg p) (Nat.pair c_t k_t) + 2 * x.length +
      polyBound c_t k_t x.length + 2 := by
    simp [z, padEXPInstance, padInstance_length]
  have ht_lt : expBound c_t k_t x.length < 2 ^ z.length := by
    unfold expBound
    have hexp : c_t * (x.length + 1) ^ k_t + 2 < z.length := by
      have : polyBound c_t k_t x.length = c_t * (x.length + 1) ^ k_t + 1 := rfl
      omega
    exact Nat.pow_lt_pow_right (by omega) hexp
  unfold univEXP
  simp only [z, padEXPInstance, unpadInstance_padInstance, Nat.unpair_pair,
    decodeProg_encodeProg]
  dsimp only [z, padEXPInstance] at ht_lt
  rw [ite_pos ht_lt, hp x]
  cases L x <;> rfl

/-! ## Section 2: Diagonalization Schedule and Pigeonhole Key Selection -/

/-- Unpack a deterministic polynomial-time machine index `s` into `(code, c, k)`. -/
def unpackPIdx (s : Nat) : Nat × Nat × Nat :=
  let p1 := Nat.unpair s
  let p2 := Nat.unpair p1.2
  (p1.1, p2.1, p2.2)

/-- Pack a deterministic polynomial-time machine tuple `(code, c, k)` into a natural index. -/
def packPIdx (code c k : Nat) : Nat :=
  Nat.pair code (Nat.pair c k)

/-- Round-trip law for `packPIdx` and `unpackPIdx`. -/
@[simp] theorem unpackPIdx_packPIdx (code c k : Nat) :
    unpackPIdx (packPIdx code c k) = (code, c, k) := by
  simp [unpackPIdx, packPIdx, Nat.unpair_pair]

/-- Sparse strictly increasing stage schedule `diagStage s` assigning each `P`-machine index `s`
a stage `m ≥ 2` satisfying `polyBound c k (4 * m) < 2 ^ (2 * m)`. -/
def diagStage : Nat → Nat
  | 0 =>
    let (_, c, k) := unpackPIdx 0
    max 2 (polyDomThresh (c * 2 ^ k + 1) k)
  | s + 1 =>
    let (_, c, k) := unpackPIdx (s + 1)
    max (diagStage s + 1) (polyDomThresh (c * 2 ^ k + 1) k)

/-- Strict monotonicity of `diagStage`. -/
theorem diagStage_lt_succ (s : Nat) : diagStage s < diagStage (s + 1) := by
  conv_rhs => unfold diagStage
  dsimp only
  omega

/-- Order-preservation of `diagStage`: `s₁ < s₂ → diagStage s₁ < diagStage s₂`. -/
theorem diagStage_strictMono {s₁ s₂ : Nat} (h : s₁ < s₂) : diagStage s₁ < diagStage s₂ := by
  induction h with
  | refl => exact diagStage_lt_succ s₁
  | step _ ih => exact Nat.lt_trans ih (diagStage_lt_succ _)

/-- Injectivity of `diagStage`. -/
theorem diagStage_injective {s₁ s₂ : Nat} (h : diagStage s₁ = diagStage s₂) : s₁ = s₂ := by
  rcases Nat.lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (diagStage_strictMono hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_gt (diagStage_strictMono hgt))

/-- Lower bound `2 ≤ diagStage s` for every `s`. -/
theorem two_le_diagStage (s : Nat) : 2 ≤ diagStage s := by
  induction s with
  | zero => unfold diagStage; dsimp only; omega
  | succ s ih => have := diagStage_lt_succ s; omega

/-- Linear lower bound `s ≤ diagStage s` for every `s`. -/
theorem le_diagStage (s : Nat) : s ≤ diagStage s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => have := diagStage_lt_succ s; omega

/-- Polynomial-vs-exponential margin at every diagonalization stage `m = diagStage s`:
`polyBound c k (4 * m) < 2 ^ (2 * m)`. -/
theorem diagStage_time_lt (s : Nat) :
    let (_, c, k) := unpackPIdx s
    polyBound c k (4 * diagStage s) < 2 ^ (2 * diagStage s) := by
  have hdom : polyDomThresh ((unpackPIdx s).2.1 * 2 ^ (unpackPIdx s).2.2 + 1)
      (unpackPIdx s).2.2 ≤ diagStage s := by
    cases s with
    | zero => unfold diagStage; exact le_max_right _ _
    | succ s => unfold diagStage; exact le_max_right _ _
  rcases hup : unpackPIdx s with ⟨e, c, k⟩
  rw [hup] at hdom
  dsimp only at hdom ⊢
  set m := diagStage s
  have h1 : 4 * m + 1 ≤ 2 * (2 * m + 1) := by omega
  have hpow : (4 * m + 1) ^ k ≤ (2 * (2 * m + 1)) ^ k := Nat.pow_le_pow_left h1 k
  rw [Nat.mul_pow] at hpow
  have hmul : c * (4 * m + 1) ^ k ≤ (c * 2 ^ k) * (2 * m + 1) ^ k := by
    have := Nat.mul_le_mul_left c hpow
    rwa [← Nat.mul_assoc] at this
  have hpos : 0 < (2 * m + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
  have hlt : polyBound c k (4 * m) < polyBound (c * 2 ^ k + 1) k (2 * m) := by
    unfold polyBound
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle : polyBound (c * 2 ^ k + 1) k (2 * m) ≤ 2 ^ (2 * m) :=
    polyBound_le_two_pow (c * 2 ^ k + 1) k (2 * m) (by omega)
  exact Nat.lt_of_lt_of_le hlt hle

/-- Computable inverse lookup finding the unique `s` with `diagStage s = m`, if one exists. -/
def findDiagIdx (m : Nat) : Option Nat :=
  (List.range (m + 1)).find? fun s => decide (diagStage s = m)

/-- Exact specification of `findDiagIdx` on `diagStage s`. -/
theorem findDiagIdx_diagStage (s : Nat) : findDiagIdx (diagStage s) = some s := by
  unfold findDiagIdx
  cases hf : (List.range (diagStage s + 1)).find? (fun t => decide (diagStage t = diagStage s)) with
  | none =>
    have hmem : s ∈ List.range (diagStage s + 1) := List.mem_range.mpr (Nat.lt_succ_of_le (le_diagStage s))
    have hno := List.find?_eq_none.mp hf s hmem
    simp at hno
  | some t =>
    have ht := List.find?_some hf
    simp only [decide_eq_true_eq] at ht
    rw [diagStage_injective ht]

/-- Soundness of `findDiagIdx`: if `findDiagIdx m = some s`, then `diagStage s = m`. -/
theorem findDiagIdx_eq_some_imp {m s : Nat} (h : findDiagIdx m = some s) : diagStage s = m := by
  have hs := List.find?_some h
  simpa using hs

/-- Pick the first witness `y ∈ {0,1}^n` whose diagonalization word `encodeDiagB n y` avoids
`forbid`. -/
def pickFreeDiagY (n : Nat) (forbid : Finset Word) : Word :=
  match (allWordsOfLen n).find? (fun y => decide (encodeDiagB n y ∉ forbid)) with
  | some y => y
  | none => List.replicate n false

/-- Pigeonhole guarantee for `pickFreeDiagY`: whenever `forbid.card < 2 ^ n`, `pickFreeDiagY`
returns a word of length `n` with `encodeDiagB n y ∉ forbid`. -/
theorem pickFreeDiagY_spec (n : Nat) (forbid : Finset Word) (hcard : forbid.card < 2 ^ n) :
    let y := pickFreeDiagY n forbid
    y.length = n ∧ encodeDiagB n y ∉ forbid := by
  have hex : ∃ y ∈ allWordsOfLen n, encodeDiagB n y ∉ forbid := by
    by_contra hall
    push Not at hall
    set S : Finset Word := (allWordsOfLen n).toFinset
    have hScard : S.card = 2 ^ n := by
      rw [List.toFinset_card_of_nodup (allWordsOfLen_nodup n), allWordsOfLen_length]
    have hinj : Set.InjOn (encodeDiagB n) (S : Set Word) := fun y₁ _ y₂ _ heq =>
      (encodeDiagB_injective heq).2
    have hsub : S.image (encodeDiagB n) ⊆ forbid := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨y, hy, rfl⟩
      exact hall y (List.mem_toFinset.mp hy)
    have him : (S.image (encodeDiagB n)).card = 2 ^ n := by
      rw [Finset.card_image_of_injOn hinj, hScard]
    have hle := Finset.card_le_card hsub
    omega
  unfold pickFreeDiagY
  cases hf : (allWordsOfLen n).find? (fun y => decide (encodeDiagB n y ∉ forbid)) with
  | none =>
    rcases hex with ⟨y, hy_mem, hy_out⟩
    have hno := List.find?_eq_none.mp hf y hy_mem
    simp [hy_out] at hno
  | some y =>
    have hy_len : y.length = n := mem_allWordsOfLen.mp (List.mem_of_find?_eq_some hf)
    have hy_out : encodeDiagB n y ∉ forbid := by
      have := List.find?_some hf
      simpa using this
    exact ⟨hy_len, hy_out⟩

/-- Pick the first hidden key `k ∈ {0,1}^{keyBLen |z|}` such that neither `encodeCodeB z k false`
nor `encodeCodeB z k true` lies in `forbid`. -/
def pickFreeKeyB (z : Word) (forbid : Finset Word) : Word :=
  match (allWordsOfLen (keyBLen z.length)).find? (fun k =>
      decide (encodeCodeB z k false ∉ forbid ∧ encodeCodeB z k true ∉ forbid)) with
  | some k => k
  | none => List.replicate (keyBLen z.length) false

/-- Pigeonhole guarantee for `pickFreeKeyB`: whenever `forbid.card < 2 ^ keyBLen |z|`,
`pickFreeKeyB` returns a key `k` of length `keyBLen |z|` avoiding `forbid` on both truth bits. -/
theorem pickFreeKeyB_spec (z : Word) (forbid : Finset Word)
    (hcard : forbid.card < 2 ^ keyBLen z.length) :
    let k := pickFreeKeyB z forbid
    k.length = keyBLen z.length ∧
    encodeCodeB z k false ∉ forbid ∧ encodeCodeB z k true ∉ forbid := by
  have hex : ∃ k ∈ allWordsOfLen (keyBLen z.length),
      encodeCodeB z k false ∉ forbid ∧ encodeCodeB z k true ∉ forbid := by
    by_contra hall
    push Not at hall
    set S : Finset Word := (allWordsOfLen (keyBLen z.length)).toFinset
    have hScard : S.card = 2 ^ keyBLen z.length := by
      rw [List.toFinset_card_of_nodup (allWordsOfLen_nodup _), allWordsOfLen_length]
    let hit : Word → Word := fun k =>
      if encodeCodeB z k false ∈ forbid then encodeCodeB z k false else encodeCodeB z k true
    have hinj : Set.InjOn hit (S : Set Word) := by
      intro k₁ _ k₂ _ heq
      dsimp only [hit] at heq
      split_ifs at heq <;> exact (encodeCodeB_injective heq).2.1
    have hsub : S.image hit ⊆ forbid := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨k, hk, rfl⟩
      dsimp only [hit]
      by_cases h0 : encodeCodeB z k false ∈ forbid
      · rw [ite_pos h0]; exact h0
      · rw [ite_neg h0]
        exact hall k (List.mem_toFinset.mp hk) h0
    have him : (S.image hit).card = 2 ^ keyBLen z.length := by
      rw [Finset.card_image_of_injOn hinj, hScard]
    have hle := Finset.card_le_card hsub
    omega
  unfold pickFreeKeyB
  cases hf : (allWordsOfLen (keyBLen z.length)).find? (fun k =>
      decide (encodeCodeB z k false ∉ forbid ∧ encodeCodeB z k true ∉ forbid)) with
  | none =>
    rcases hex with ⟨k, hk_mem, hk0, hk1⟩
    have hno := List.find?_eq_none.mp hf k hk_mem
    simp [hk0, hk1] at hno
  | some k =>
    have hk_len : k.length = keyBLen z.length := mem_allWordsOfLen.mp (List.mem_of_find?_eq_some hf)
    have hk_out : encodeCodeB z k false ∉ forbid ∧ encodeCodeB z k true ∉ forbid := by
      have := List.find?_some hf
      simpa using this
    exact ⟨hk_len, hk_out.1, hk_out.2⟩

/-! ## Section 3: Injury-Free Forward Stage Construction of Oracle `B` -/

/-- State of the Second Big Crunch forward stage construction: monotone finite set `oracle` of
committed strings and monotone finite set `frozen` of permanently forbidden negative queries. -/
structure StateB where
  -- Finite set of positive strings committed to oracle `B`.
  oracle : Finset Word
  -- Finite set of negative queries permanently barred from entering `B`.
  frozen : Finset Word

/-- Initial state `(∅, ∅)` before stage `0`. -/
def initStateB : StateB :=
  { oracle := ∅, frozen := ∅ }

/-- Phase 1 at stage `m`: if `m = diagStage s`, diagonalize against the `s`-th `P`-machine on
input `1^{4m}` and freeze its negative queries. -/
def phase1B (m : Nat) (st : StateB) : StateB :=
  match findDiagIdx m with
  | none => st
  | some s =>
    let (e, c, k) := unpackPIdx s
    let n := 4 * m
    let res := evalProg (finsetOracle st.oracle) (decodeProg e) (List.replicate n true) []
      (polyBound c k n)
    let F := (res.2.filter (fun q => !finsetOracle st.oracle q)).toFinset
    let frozen1 := st.frozen ∪ F
    if res.1 == some true then
      { oracle := st.oracle, frozen := frozen1 }
    else
      let y := pickFreeDiagY n frozen1
      { oracle := insert (encodeDiagB n y) st.oracle, frozen := frozen1 }

/-- Single word coding step in Phase 2: evaluate `univEXP`, freeze its negative queries, pick an
unfrozen hidden key `k_z ∈ {0,1}^{keyBLen |z|}`, and insert `encodeCodeB z k_z b_z`. -/
def phase2StepB (st : StateB) (z : Word) : StateB :=
  let b := univEXP (finsetOracle st.oracle) z
  let F := univEXPFreeze (finsetOracle st.oracle) z
  let frozen1 := st.frozen ∪ F
  let k := pickFreeKeyB z frozen1
  { oracle := insert (encodeCodeB z k b) st.oracle, frozen := frozen1 }

/-- Full stage `m` transition: Phase 1 diagonalization followed by Phase 2 sequential coding over
all words of length `m`. -/
def stepStateB (m : Nat) (st : StateB) : StateB :=
  (allWordsOfLen m).foldl phase2StepB (phase1B m st)

/-- State of the Second Big Crunch construction before stage `m` (after stages `0, ..., m - 1`). -/
def stateB : Nat → StateB
  | 0 => initStateB
  | m + 1 => stepStateB m (stateB m)

/-- Monotonicity of `phase1B` on both `oracle` and `frozen`. -/
theorem phase1B_mono (m : Nat) (st : StateB) :
    st.oracle ⊆ (phase1B m st).oracle ∧ st.frozen ⊆ (phase1B m st).frozen := by
  unfold phase1B
  cases findDiagIdx m with
  | none => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | some s =>
    dsimp only
    split_ifs
    · exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
    · exact ⟨Finset.subset_insert _ _, Finset.subset_union_left⟩

/-- Monotonicity of `phase2StepB` on both `oracle` and `frozen`. -/
theorem phase2StepB_mono (st : StateB) (z : Word) :
    st.oracle ⊆ (phase2StepB st z).oracle ∧ st.frozen ⊆ (phase2StepB st z).frozen :=
  ⟨Finset.subset_insert _ _, Finset.subset_union_left⟩

/-- Monotonicity of folding `phase2StepB` over any list `L`. -/
theorem foldl_phase2StepB_mono (L : List Word) (st : StateB) :
    st.oracle ⊆ (L.foldl phase2StepB st).oracle ∧ st.frozen ⊆ (L.foldl phase2StepB st).frozen := by
  induction L generalizing st with
  | nil => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have h1 := phase2StepB_mono st a
    have h2 := ih (phase2StepB st a)
    exact ⟨Finset.Subset.trans h1.1 h2.1, Finset.Subset.trans h1.2 h2.2⟩

/-- Stage-to-stage monotonicity of `stateB`. -/
theorem stateB_mono {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    (stateB m₁).oracle ⊆ (stateB m₂).oracle ∧ (stateB m₁).frozen ⊆ (stateB m₂).frozen := by
  induction hle with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @step k _ ih =>
    have h1 := phase1B_mono k (stateB k)
    have h2 := foldl_phase2StepB_mono (allWordsOfLen k) (phase1B k (stateB k))
    exact ⟨Finset.Subset.trans ih.1 (Finset.Subset.trans h1.1 h2.1),
      Finset.Subset.trans ih.2 (Finset.Subset.trans h1.2 h2.2)⟩

/-- Helper characterizing the exact set of newly inserted words during `L.foldl phase2StepB st`. -/
theorem foldl_phase2StepB_spec (m : Nat) (L : List Word) (st : StateB)
    (hLlen : ∀ z ∈ L, z.length = m)
    (hLnodup : L.Nodup)
    (hdisj : ∀ q ∈ st.frozen, q ∉ st.oracle)
    (hfresh : ∀ z ∈ L, ∀ k b, encodeCodeB z k b ∉ st.oracle)
    (hcard : st.frozen.card + L.length * 2 ^ m ≤ 3 * 2 ^ (2 * m)) :
    let st' := L.foldl phase2StepB st
    (∀ q ∈ st'.frozen, q ∉ st'.oracle) ∧
    st'.frozen.card ≤ st.frozen.card + L.length * 2 ^ m ∧
    (∀ q ∈ st'.oracle, q ∈ st.oracle ∨ ∃ z ∈ L, ∃ k b, k.length = keyBLen m ∧ q = encodeCodeB z k b) ∧
    (∀ z ∈ L, ∃ k b, k.length = keyBLen m ∧
      (∀ k' b', encodeCodeB z k' b' ∈ st'.oracle ↔ k' = k ∧ b' = b) ∧
      ∀ O' : Word → Bool, (∀ q ∈ st'.oracle, O' q = true) →
        (∀ q ∈ st'.frozen, O' q = false) → univEXP O' z = b) := by
  induction L generalizing st with
  | nil =>
    refine ⟨hdisj, by simp, fun q hq => Or.inl hq, fun z hz => by cases hz⟩
  | cons a tl ih =>
    simp only [List.foldl_cons, List.length_cons] at hcard ⊢
    rw [List.nodup_cons] at hLnodup
    rcases hLnodup with ⟨ha_not_tl, htl_nodup⟩
    have ha_len : a.length = m := hLlen a (List.mem_cons_self ..)
    have htl_len : ∀ z ∈ tl, z.length = m := fun z hz => hLlen z (List.mem_cons_of_mem _ hz)
    set st1 := phase2StepB st a
    set b_a := univEXP (finsetOracle st.oracle) a
    set F_a := univEXPFreeze (finsetOracle st.oracle) a
    set frz1 := st.frozen ∪ F_a
    set k_a := pickFreeKeyB a frz1
    have hFa_card : F_a.card < 2 ^ m := by
      have := univEXPFreeze_card_lt (finsetOracle st.oracle) a
      rwa [ha_len] at this
    have hfrz1_card : frz1.card < st.frozen.card + 2 ^ m := by
      have hu : frz1.card ≤ st.frozen.card + F_a.card := Finset.card_union_le st.frozen F_a
      omega
    have hkey_fit : frz1.card < 2 ^ keyBLen a.length := by
      rw [ha_len]
      have h3 : 3 * 2 ^ (2 * m) < 2 ^ (2 * m + 2) := by
        rw [show 2 * m + 2 = 2 * m + 2 from rfl, Nat.pow_add]
        have hpos : 0 < 2 ^ (2 * m) := Nat.two_pow_pos _
        omega
      have hexp : 2 * m + 2 ≤ keyBLen m := by unfold keyBLen; omega
      have hpow : 2 ^ (2 * m + 2) ≤ 2 ^ keyBLen m := Nat.pow_le_pow_right (by omega) hexp
      have h1 : 1 * 2 ^ m ≤ (tl.length + 1) * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    obtain ⟨hka_len, hka0, hka1⟩ := pickFreeKeyB_spec a frz1 hkey_fit
    have hka_out : encodeCodeB a k_a b_a ∉ frz1 := by
      cases b_a <;> [exact hka0; exact hka1]
    have hdisj1 : ∀ q ∈ st1.frozen, q ∉ st1.oracle := by
      intro q hq hmem
      change q ∈ frz1 at hq
      change q ∈ insert (encodeCodeB a k_a b_a) st.oracle at hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hS
      · exact hka_out hq
      · rw [Finset.mem_union] at hq
        rcases hq with hsf | hFa
        · exact hdisj q hsf hS
        · have hfalse := univEXPFreeze_all_false (finsetOracle st.oracle) a q hFa
          simp [hS] at hfalse
    have hfresh1 : ∀ z ∈ tl, ∀ k b, encodeCodeB z k b ∉ st1.oracle := by
      intro z hz k b hmem
      change encodeCodeB z k b ∈ insert (encodeCodeB a k_a b_a) st.oracle at hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with heq | hS
      · exact ha_not_tl ((encodeCodeB_injective heq).1 ▸ hz)
      · exact hfresh z (List.mem_cons_of_mem _ hz) k b hS
    have hcard1 : st1.frozen.card + tl.length * 2 ^ m ≤ 3 * 2 ^ (2 * m) := by
      have hmul : (tl.length + 1) * 2 ^ m = tl.length * 2 ^ m + 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      change frz1.card + tl.length * 2 ^ m ≤ 3 * 2 ^ (2 * m)
      omega
    obtain ⟨hdisj_end, hcard_end, horacle_end, htl_coded⟩ :=
      ih st1 htl_len htl_nodup hdisj1 hfresh1 hcard1
    have hmono_tl := foldl_phase2StepB_mono tl st1
    refine ⟨hdisj_end, ?_, ?_, ?_⟩
    · have hmul : (tl.length + 1) * 2 ^ m = tl.length * 2 ^ m + 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      change (tl.foldl phase2StepB st1).frozen.card ≤ _
      have hfrz_eq : st1.frozen.card = frz1.card := rfl
      omega
    · intro q hq
      rcases horacle_end q hq with h1 | ⟨z, hz_tl, k, b, hk_len, rfl⟩
      · change q ∈ insert (encodeCodeB a k_a b_a) st.oracle at h1
        rw [Finset.mem_insert] at h1
        rcases h1 with rfl | hS
        · exact Or.inr ⟨a, List.mem_cons_self .., k_a, b_a, ha_len ▸ hka_len, rfl⟩
        · exact Or.inl hS
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz_tl, k, b, hk_len, rfl⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz_tl
      · refine ⟨k_a, b_a, ha_len ▸ hka_len, ?_, ?_⟩
        · intro k' b'
          constructor
          · intro hmem
            rcases horacle_end _ hmem with h1 | ⟨z', hz'_tl, k2, b2, _, heq⟩
            · change encodeCodeB z k' b' ∈ insert (encodeCodeB z k_a b_a) st.oracle at h1
              rw [Finset.mem_insert] at h1
              rcases h1 with heq | hS
              · exact (encodeCodeB_injective heq).2
              · exact absurd hS (hfresh z (List.mem_cons_self ..) k' b')
            · exact absurd ((encodeCodeB_injective heq).1 ▸ hz'_tl) ha_not_tl
          · rintro ⟨rfl, rfl⟩
            exact hmono_tl.1 (Finset.mem_insert_self _ _)
        · intro O' hO'pos hO'frz
          refine univEXP_preserved_of_freeze ?_ ?_
          · intro q hq
            rw [finsetOracle_eq_true] at hq
            exact hO'pos q (hmono_tl.1 (Finset.mem_insert_of_mem hq))
          · intro q hq
            exact hO'frz q (hmono_tl.2 (Finset.mem_union_right _ hq))
      · exact htl_coded z hz_tl

/-- Master invariant package maintained before stage `m` of the Second Big Crunch construction. -/
def StateBInv (m : Nat) : Prop :=
  -- (1) Disjointness of `oracle` and `frozen`.
  (∀ q ∈ (stateB m).frozen, q ∉ (stateB m).oracle) ∧
  -- (2) Exponential frozen-set budget `< 2 ^ (2 * m)`.
  (stateB m).frozen.card < 2 ^ (2 * m) ∧
  -- (3) Every oracle word has valid coding form (`z.length < m`) or diagonal form (`diagStage s < m`).
  (∀ q ∈ (stateB m).oracle,
    (∃ z k b, z.length < m ∧ k.length = keyBLen z.length ∧ q = encodeCodeB z k b) ∨
    (∃ s y, diagStage s < m ∧ y.length = 4 * diagStage s ∧ q = encodeDiagB (4 * diagStage s) y)) ∧
  -- (4) Unique hidden-key coding for every `z` of length `< m`.
  (∀ z : Word, z.length < m → ∃ k b, k.length = keyBLen z.length ∧
    (∀ k' b', encodeCodeB z k' b' ∈ (stateB m).oracle ↔ k' = k ∧ b' = b) ∧
    ∀ O' : Word → Bool, (∀ q ∈ (stateB m).oracle, O' q = true) →
      (∀ q ∈ (stateB m).frozen, O' q = false) → univEXP O' z = b) ∧
  -- (5) At most one diagonalization witness per length `n`.
  (∀ n y₁ y₂, encodeDiagB n y₁ ∈ (stateB m).oracle → encodeDiagB n y₂ ∈ (stateB m).oracle →
    y₁ = y₂) ∧
  -- (6) Explicit `P^B` diagonalization witness for every `s` with `diagStage s < m`.
  (∀ s : Nat, diagStage s < m →
    let (e, c, k) := unpackPIdx s
    let n := 4 * diagStage s
    ∀ O' : Word → Bool,
      (∀ q ∈ (stateB m).oracle, O' q = true) →
      (∀ q ∈ (stateB m).frozen, O' q = false) →
      (∀ y : Word, y.length = n → (O' (encodeDiagB n y) = true ↔ encodeDiagB n y ∈ (stateB m).oracle)) →
      ((∃ y : Word, y.length = n ∧ O' (encodeDiagB n y) = true) ↔
        (evalProg O' (decodeProg e) (List.replicate n true) [] (polyBound c k n)).1 ≠ some true))

/-- Every stage `m` satisfies the complete forward invariant `StateBInv m`. -/
theorem stateB_inv (m : Nat) : StateBInv m := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq; simp [stateB, initStateB] at hq
    · simp [stateB, initStateB]
    · intro q hq; simp [stateB, initStateB] at hq
    · intro z hz; omega
    · intro n y₁ y₂ h1 _; simp [stateB, initStateB] at h1
    · intro s hs; omega
  | succ m ih =>
    rcases ih with ⟨hdisj, hcard, hform, hcoded, huniqD, hdiag⟩
    set st0 := stateB m
    set st1 := phase1B m st0
    -- Establish Phase 1 properties
    have hp1 :
        (∀ q ∈ st1.frozen, q ∉ st1.oracle) ∧
        st1.frozen.card < 2 * 2 ^ (2 * m) ∧
        (∀ q ∈ st1.oracle, q ∈ st0.oracle ∨
          ∃ s y, diagStage s = m ∧ y.length = 4 * m ∧ q = encodeDiagB (4 * m) y) ∧
        (∀ n y₁ y₂, encodeDiagB n y₁ ∈ st1.oracle → encodeDiagB n y₂ ∈ st1.oracle → y₁ = y₂) ∧
        (∀ s : Nat, diagStage s = m →
          let (e, c, k) := unpackPIdx s
          let n := 4 * m
          ∀ O' : Word → Bool,
            (∀ q ∈ st1.oracle, O' q = true) →
            (∀ q ∈ st1.frozen, O' q = false) →
            (∀ y : Word, y.length = n → (O' (encodeDiagB n y) = true ↔ encodeDiagB n y ∈ st1.oracle)) →
            ((∃ y : Word, y.length = n ∧ O' (encodeDiagB n y) = true) ↔
              (evalProg O' (decodeProg e) (List.replicate n true) [] (polyBound c k n)).1 ≠ some true)) := by
      cases hfd : findDiagIdx m with
      | none =>
        have hst1_eq : st1 = st0 := by simp [st1, phase1B, hfd]
        rw [hst1_eq]
        refine ⟨hdisj, by omega, fun q hq => Or.inl hq, huniqD, ?_⟩
        intro s hs
        rw [← hs, findDiagIdx_diagStage] at hfd
        cases hfd
      | some s0 =>
        have hs0_eq : diagStage s0 = m := findDiagIdx_eq_some_imp hfd
        have hm_ge2 : 2 ≤ m := hs0_eq ▸ two_le_diagStage s0
        rcases hup : unpackPIdx s0 with ⟨e0, c0, k0⟩
        have ht_lt : polyBound c0 k0 (4 * m) < 2 ^ (2 * m) := by
          have := diagStage_time_lt s0
          rw [hup, hs0_eq] at this
          exact this
        set res := evalProg (finsetOracle st0.oracle) (decodeProg e0) (List.replicate (4 * m) true) []
          (polyBound c0 k0 (4 * m))
        set F := (res.2.filter (fun q => !finsetOracle st0.oracle q)).toFinset
        set frz1 := st0.frozen ∪ F
        have hF_card : F.card < 2 ^ (2 * m) := by
          have h1 := List.toFinset_card_le (res.2.filter (fun q => !finsetOracle st0.oracle q))
          have h2 := List.length_filter_le (fun q => !finsetOracle st0.oracle q) res.2
          have h3 := evalProg_queries_length_le (finsetOracle st0.oracle) (decodeProg e0)
            (List.replicate (4 * m) true) [] (polyBound c0 k0 (4 * m))
          exact Nat.lt_of_le_of_lt (le_trans (le_trans h1 h2) h3) ht_lt
        have hfrz1_card : frz1.card < 2 * 2 ^ (2 * m) := by
          have hu : frz1.card ≤ st0.frozen.card + F.card := Finset.card_union_le st0.frozen F
          omega
        have hno_old_diag : ∀ y : Word, encodeDiagB (4 * m) y ∉ st0.oracle := by
          intro y hmem
          rcases hform _ hmem with ⟨z, k, b, _, _, heq⟩ | ⟨s', y', hs', _, heq⟩
          · exact encodeCodeB_ne_encodeDiagB z k y b (4 * m) heq.symm
          · have := (encodeDiagB_injective heq).1; omega
        have hF_disj : ∀ q ∈ F, q ∉ st0.oracle := by
          intro q hq hmem
          simp only [F, List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
            finsetOracle_eq_false] at hq
          exact hq.2 hmem
        have hagree_res : ∀ O' : Word → Bool,
            (∀ q ∈ st0.oracle, O' q = true) → (∀ q ∈ F, O' q = false) →
            evalProg O' (decodeProg e0) (List.replicate (4 * m) true) [] (polyBound c0 k0 (4 * m)) = res := by
          intro O' hpos hneg
          symm
          apply evalProg_congr
          intro q hq
          cases h0 : finsetOracle st0.oracle q with
          | true =>
            rw [finsetOracle_eq_true] at h0
            exact (hpos q h0).symm
          | false =>
            have hqF : q ∈ F := by
              simp only [F, List.mem_toFinset, List.mem_filter]
              exact ⟨hq, by simp [h0]⟩
            exact (hneg q hqF).symm
        by_cases hacc : (res.1 == some true) = true
        · have hst1_eq : st1 = { oracle := st0.oracle, frozen := frz1 } := by
            unfold st1 phase1B
            rw [hfd]; dsimp only; rw [hup]; dsimp only
            change (if (res.1 == some true) = true then _ else _) = _
            rw [ite_pos hacc]
          have hres_true : res.1 = some true := beq_iff_eq.mp hacc
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro q hq hmem
            rw [hst1_eq] at hq hmem; dsimp only at hq hmem
            rw [Finset.mem_union] at hq
            rcases hq with hsf | hqF
            · exact hdisj q hsf hmem
            · exact hF_disj q hqF hmem
          · rw [hst1_eq]; exact hfrz1_card
          · intro q hq; rw [hst1_eq] at hq; exact Or.inl hq
          · intro n y₁ y₂ h1 h2; rw [hst1_eq] at h1 h2; exact huniqD n y₁ y₂ h1 h2
          · intro s hs
            have hseq : s = s0 := diagStage_injective (hs.trans hs0_eq.symm)
            subst hseq
            rw [hup]; dsimp only
            intro O' hpos hneg hdiagEq
            have hrun : (evalProg O' (decodeProg e0) (List.replicate (4 * m) true) []
                (polyBound c0 k0 (4 * m))).1 = some true := by
              rw [hagree_res O' (fun q hq => hpos q (by rw [hst1_eq]; exact hq))
                (fun q hq => hneg q (by rw [hst1_eq]; exact Finset.mem_union_right _ hq))]
              exact hres_true
            rw [hrun]
            simp only [ne_eq, not_true_eq_false, iff_false, not_exists, not_and]
            intro y hy hOy
            rw [hdiagEq y hy, hst1_eq] at hOy
            exact hno_old_diag y hOy
        · have hst1_eq : st1 =
              StateB.mk (insert (encodeDiagB (4 * m) (pickFreeDiagY (4 * m) frz1)) st0.oracle) frz1 := by
            unfold st1 phase1B
            rw [hfd]; dsimp only; rw [hup]; dsimp only
            change (if (res.1 == some true) = true then _ else _) = _
            rw [ite_neg hacc]
          have hres_ne : res.1 ≠ some true := fun h => hacc (beq_iff_eq.mpr h)
          have hfit_y : frz1.card < 2 ^ (4 * m) := by
            have h1 : 2 * 2 ^ (2 * m) = 2 ^ (2 * m + 1) := by rw [Nat.pow_succ]; ring
            have h2 : 2 ^ (2 * m + 1) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          obtain ⟨hy_len, hy_out⟩ := pickFreeDiagY_spec (4 * m) frz1 hfit_y
          set yStar := pickFreeDiagY (4 * m) frz1
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro q hq hmem
            rw [hst1_eq] at hq hmem; dsimp only at hq hmem
            rw [Finset.mem_insert] at hmem
            rcases hmem with rfl | hS
            · exact hy_out hq
            · rw [Finset.mem_union] at hq
              rcases hq with hsf | hqF
              · exact hdisj q hsf hS
              · exact hF_disj q hqF hS
          · rw [hst1_eq]; exact hfrz1_card
          · intro q hq
            rw [hst1_eq] at hq; dsimp only at hq; rw [Finset.mem_insert] at hq
            rcases hq with rfl | hS
            · exact Or.inr ⟨s0, yStar, hs0_eq, hy_len, rfl⟩
            · exact Or.inl hS
          · intro n y₁ y₂ h1 h2
            rw [hst1_eq] at h1 h2; dsimp only at h1 h2
            rw [Finset.mem_insert] at h1 h2
            rcases h1 with heq1 | hS1 <;> rcases h2 with heq2 | hS2
            · rcases encodeDiagB_injective heq1 with ⟨_, rfl⟩
              rcases encodeDiagB_injective heq2 with ⟨_, rfl⟩
              rfl
            · rcases encodeDiagB_injective heq1 with ⟨rfl, _⟩
              exact absurd hS2 (hno_old_diag y₂)
            · rcases encodeDiagB_injective heq2 with ⟨rfl, _⟩
              exact absurd hS1 (hno_old_diag y₁)
            · exact huniqD n y₁ y₂ hS1 hS2
          · intro s hs
            have hseq : s = s0 := diagStage_injective (hs.trans hs0_eq.symm)
            subst hseq
            rw [hup]; dsimp only
            intro O' hpos hneg hdiagEq
            have hrun : (evalProg O' (decodeProg e0) (List.replicate (4 * m) true) []
                (polyBound c0 k0 (4 * m))).1 = res.1 := by
              rw [hagree_res O'
                (fun q hq => hpos q (by rw [hst1_eq]; exact Finset.mem_insert_of_mem hq))
                (fun q hq => hneg q (by rw [hst1_eq]; exact Finset.mem_union_right _ hq))]
            rw [hrun]
            constructor
            · intro _; exact hres_ne
            · intro _
              refine ⟨yStar, hy_len, ?_⟩
              rw [hdiagEq yStar hy_len, hst1_eq]
              exact Finset.mem_insert_self _ _
    rcases hp1 with ⟨hdisj1, hcard1, horacle1, huniqD1, hdiag1⟩
    have hfresh_m : ∀ z ∈ allWordsOfLen m, ∀ k b, encodeCodeB z k b ∉ st1.oracle := by
      intro z hz k b hmem
      have hz_len : z.length = m := mem_allWordsOfLen.mp hz
      rcases horacle1 _ hmem with h0 | ⟨s', y', _, _, heq⟩
      · rcases hform _ h0 with ⟨z', k', b', hz'_lt, _, heq⟩ | ⟨s', y', _, _, heq⟩
        · have hzeq := congrArg List.length (encodeCodeB_injective heq).1; omega
        · exact encodeCodeB_ne_encodeDiagB z k y' b (4 * diagStage s') heq
      · exact encodeCodeB_ne_encodeDiagB z k y' b (4 * m) heq
    have hcard_budget : st1.frozen.card + (allWordsOfLen m).length * 2 ^ m ≤ 3 * 2 ^ (2 * m) := by
      rw [allWordsOfLen_length]
      have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
        rw [← Nat.pow_add, show m + m = 2 * m by omega]
      omega
    obtain ⟨hdisj2, hcard2, horacle2, hcoded_m⟩ :=
      foldl_phase2StepB_spec m (allWordsOfLen m) st1
        (fun z hz => mem_allWordsOfLen.mp hz) (allWordsOfLen_nodup m)
        hdisj1 hfresh_m hcard_budget
    have hst_next : stateB (m + 1) = (allWordsOfLen m).foldl phase2StepB st1 := rfl
    have hmono1 := phase1B_mono m st0
    have hmono2 := foldl_phase2StepB_mono (allWordsOfLen m) st1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) Disjointness
      exact hdisj2
    · -- (2) Frozen cardinality `< 2 ^ (2 * (m + 1))`
      rw [allWordsOfLen_length] at hcard2
      have hsq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
        rw [← Nat.pow_add, show m + m = 2 * m by omega]
      have hpow4 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]; ring
      have hpos : 0 < 2 ^ (2 * m) := Nat.two_pow_pos _
      change ((allWordsOfLen m).foldl phase2StepB st1).frozen.card < _
      omega
    · -- (3) Form bound
      intro q hq
      rcases horacle2 q hq with h1 | ⟨z, hz, k, b, hk_len, rfl⟩
      · rcases horacle1 q h1 with h0 | ⟨s, y, hs, hy, rfl⟩
        · rcases hform q h0 with ⟨z, k, b, hz_lt, hk_len, rfl⟩ | ⟨s, y, hs_lt, hy, rfl⟩
          · exact Or.inl ⟨z, k, b, Nat.lt_succ_of_lt hz_lt, hk_len, rfl⟩
          · exact Or.inr ⟨s, y, Nat.lt_succ_of_lt hs_lt, hy, rfl⟩
        · exact Or.inr ⟨s, y, by omega, hs ▸ hy, by rw [hs]⟩
      · have hz_len : z.length = m := mem_allWordsOfLen.mp hz
        exact Or.inl ⟨z, k, b, by omega, hz_len ▸ hk_len, rfl⟩
    · -- (4) Unique hidden-key coding for `z.length < m + 1`
      intro z hz_lt
      by_cases hzm : z.length = m
      · obtain ⟨k, b, hk_len, hiff, hpres⟩ := hcoded_m z (mem_allWordsOfLen.mpr hzm)
        exact ⟨k, b, hzm ▸ hk_len, hiff, hpres⟩
      · have hz_lt' : z.length < m := by omega
        obtain ⟨k, b, hk_len, hiff, hpres⟩ := hcoded z hz_lt'
        refine ⟨k, b, hk_len, ?_, ?_⟩
        · intro k' b'
          constructor
          · intro hmem
            rcases horacle2 _ hmem with h1 | ⟨z', hz', k2, b2, _, heq⟩
            · rcases horacle1 _ h1 with h0 | ⟨s', y', _, _, heq⟩
              · exact (hiff k' b').mp h0
              · exact absurd heq (encodeCodeB_ne_encodeDiagB z k' y' b' (4 * m))
            · have hz'_len : z'.length = m := mem_allWordsOfLen.mp hz'
              have := congrArg List.length (encodeCodeB_injective heq).1; omega
          · intro hkb
            exact hmono2.1 (hmono1.1 ((hiff k' b').mpr hkb))
        · intro O' hpos hneg
          exact hpres O'
            (fun q hq => hpos q (hmono2.1 (hmono1.1 hq)))
            (fun q hq => hneg q (hmono2.2 (hmono1.2 hq)))
    · -- (5) Uniqueness of `encodeDiagB`
      intro n y₁ y₂ h1 h2
      have hto1 : ∀ y, encodeDiagB n y ∈ (stateB (m + 1)).oracle → encodeDiagB n y ∈ st1.oracle := by
        intro y hy
        rcases horacle2 _ hy with h | ⟨z', _, k', b', _, heq⟩
        · exact h
        · exact absurd heq.symm (encodeCodeB_ne_encodeDiagB z' k' y b' n)
      exact huniqD1 n y₁ y₂ (hto1 y₁ h1) (hto1 y₂ h2)
    · -- (6) Diagonalization preservation for `diagStage s < m + 1`
      intro s hs_lt
      by_cases hsm : diagStage s = m
      · have h := hdiag1 s hsm
        rw [hsm]
        intro O' hpos hneg hdiagEq
        apply h O'
        · intro q hq; exact hpos q (hmono2.1 hq)
        · intro q hq; exact hneg q (hmono2.2 hq)
        · intro y hy
          rw [hdiagEq y hy]
          constructor
          · intro hmem
            rcases horacle2 _ hmem with h1 | ⟨z', _, k', b', _, heq⟩
            · exact h1
            · exact absurd heq.symm (encodeCodeB_ne_encodeDiagB z' k' y b' (4 * m))
          · exact fun h1 => hmono2.1 h1
      · have hs_lt' : diagStage s < m := by omega
        have h := hdiag s hs_lt'
        intro O' hpos hneg hdiagEq
        apply h O'
        · intro q hq; exact hpos q (hmono2.1 (hmono1.1 hq))
        · intro q hq; exact hneg q (hmono2.2 (hmono1.2 hq))
        · intro y hy
          rw [hdiagEq y hy]
          constructor
          · intro hmem
            rcases horacle2 _ hmem with h1 | ⟨z', _, k', b', _, heq⟩
            · rcases horacle1 _ h1 with h0 | ⟨s', y', hs', _, heq⟩
              · exact h0
              · have := (encodeDiagB_injective heq).1; omega
            · exact absurd heq.symm (encodeCodeB_ne_encodeDiagB z' k' y b' (4 * diagStage s))
          · exact fun h0 => hmono2.1 (hmono1.1 h0)

/-! ## Section 4: Limit Oracle `crunchOracleB` and Second Big Crunch Theorem -/

/-- The Second Big Crunch oracle `B`: monotone pointwise union of `(stateB m).oracle`. -/
noncomputable def crunchOracleB (q : Word) : Bool :=
  @decide (∃ m : Nat, q ∈ (stateB m).oracle) (Classical.propDecidable _)

/-- Characterization of `crunchOracleB q = true`. -/
theorem crunchOracleB_eq_true_iff (q : Word) :
    crunchOracleB q = true ↔ ∃ m : Nat, q ∈ (stateB m).oracle := by
  simp [crunchOracleB]

/-- Every positive string in `(stateB m).oracle` remains `true` in `crunchOracleB`. -/
theorem crunchOracleB_of_mem_oracle {m : Nat} {q : Word} (h : q ∈ (stateB m).oracle) :
    crunchOracleB q = true :=
  (crunchOracleB_eq_true_iff q).mpr ⟨m, h⟩

/-- Every frozen string in `(stateB m).frozen` remains `false` in `crunchOracleB`. -/
theorem crunchOracleB_of_mem_frozen {m : Nat} {q : Word} (h : q ∈ (stateB m).frozen) :
    crunchOracleB q = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  rw [crunchOracleB_eq_true_iff] at htrue
  rcases htrue with ⟨m', hm'⟩
  have hdisj := (stateB_inv (max m m')).1
  have hfrz := (stateB_mono (le_max_left m m')).2 h
  have hor := (stateB_mono (le_max_right m m')).1 hm'
  exact hdisj q hfrz hor

/-- Exact stabilization of `encodeCodeB z k' b'` in `crunchOracleB` at stage `z.length + 1`. -/
theorem crunchOracleB_code_iff_stage (z k' : Word) (b' : Bool) :
    crunchOracleB (encodeCodeB z k' b') = true ↔
      encodeCodeB z k' b' ∈ (stateB (z.length + 1)).oracle := by
  rw [crunchOracleB_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hle : m ≤ z.length + 1
    · exact (stateB_mono hle).1 hm
    · -- Induct down from `m` to `z.length + 1` using the fact that stages `≥ z.length + 1` never
      -- insert `encodeCodeB z _ _`.
      have hdown : ∀ d : Nat,
          encodeCodeB z k' b' ∈ (stateB (z.length + 1 + d)).oracle →
          encodeCodeB z k' b' ∈ (stateB (z.length + 1)).oracle := by
        intro d
        induction d with
        | zero => intro h; exact h
        | succ d ih =>
          intro hmem
          apply ih
          set t := z.length + 1 + d
          have hstep : encodeCodeB z k' b' ∈ ((allWordsOfLen t).foldl phase2StepB
              (phase1B t (stateB t))).oracle := hmem
          have hinv := stateB_inv t
          -- Check if `encodeCodeB z k' b'` came from Phase 2 at length `t > z.length` or Phase 1
          have hnot_p2 : ∀ (L : List Word) (st : StateB),
              (∀ w ∈ L, w.length = t) →
              encodeCodeB z k' b' ∈ (L.foldl phase2StepB st).oracle →
              encodeCodeB z k' b' ∈ st.oracle := by
            intro L
            induction L with
            | nil => intro st _ h; exact h
            | cons a tl ihL =>
              intro st hlen h
              simp only [List.foldl_cons] at h
              have h1 := ihL (phase2StepB st a) (fun w hw => hlen w (List.mem_cons_of_mem _ hw)) h
              change encodeCodeB z k' b' ∈ insert (encodeCodeB a _ _) st.oracle at h1
              rw [Finset.mem_insert] at h1
              rcases h1 with heq | hS
              · have ha_len : a.length = t := hlen a (List.mem_cons_self ..)
                have hzeq : z.length = a.length := congrArg List.length (encodeCodeB_injective heq).1
                omega
              · exact hS
          have h1 := hnot_p2 (allWordsOfLen t) (phase1B t (stateB t))
            (fun w hw => mem_allWordsOfLen.mp hw) hstep
          unfold phase1B at h1
          cases hfd : findDiagIdx t with
          | none => simp [hfd] at h1; exact h1
          | some s =>
            simp only [hfd] at h1
            split_ifs at h1
            · exact h1
            · rw [Finset.mem_insert] at h1
              rcases h1 with heq | hS
              · exact absurd heq (encodeCodeB_ne_encodeDiagB z k' _ b' (4 * t))
              · exact hS
      have hm' : m = z.length + 1 + (m - (z.length + 1)) := by omega
      rw [hm'] at hm
      exact hdown (m - (z.length + 1)) hm
  · intro h; exact ⟨z.length + 1, h⟩

/-- **Unique Hidden-Key Coding Theorem for `crunchOracleB`:** For every word `z`, there exists a
unique hidden key `k ∈ {0,1}^{keyBLen |z|}` and unique truth bit `b = univEXP crunchOracleB z`
such that `crunchOracleB (encodeCodeB z k b) = true`. -/
theorem crunchOracleB_unique_key (z : Word) :
    ∃ k : Word, k.length = keyBLen z.length ∧
      ∀ k' : Word, ∀ b' : Bool,
        crunchOracleB (encodeCodeB z k' b') = true ↔
          (k' = k ∧ b' = univEXP crunchOracleB z) := by
  obtain ⟨k, b, hk_len, hiff, hpres⟩ := (stateB_inv (z.length + 1)).2.2.2.1 z (Nat.lt_succ_self _)
  have hb_eq : univEXP crunchOracleB z = b :=
    hpres crunchOracleB (fun q hq => crunchOracleB_of_mem_oracle hq)
      (fun q hq => crunchOracleB_of_mem_frozen hq)
  refine ⟨k, hk_len, fun k' b' => ?_⟩
  rw [crunchOracleB_code_iff_stage, hiff, hb_eq]

/-- **Second Big Crunch Collapse (`EXP^B ⊆ UP^B`):** Every language in `InEXPRel crunchOracleB`
belongs to `InUPRel crunchOracleB` via `OracleProg.padAndKeyCheck`. -/
theorem inEXPRel_subset_inUPRel_crunchOracleB {L : Word → Bool}
    (hL : InEXPRel crunchOracleB L) : InUPRel crunchOracleB L := by
  rcases hL with ⟨p, c_t, k_t, hp⟩
  let Cpad := Nat.pair (encodeProg p) (Nat.pair c_t k_t) + c_t + 6
  let Ctot := 10 * Cpad + 20
  let Ktot := k_t + 1
  refine ⟨.padAndKeyCheck (encodeProg p) c_t k_t true, Ctot, Ktot, Ctot, Ktot, fun x => ?_⟩
  set z := padEXPInstance (encodeProg p) c_t k_t x
  have hz_le : z.length ≤ Cpad * (x.length + 1) ^ Ktot := by
    have hlen : z.length = Nat.pair (encodeProg p) (Nat.pair c_t k_t) + 2 * x.length +
        polyBound c_t k_t x.length + 2 := by
      simp [z, padEXPInstance, padInstance_length]
    have h1 : (x.length + 1) ^ k_t ≤ (x.length + 1) ^ Ktot :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2 : x.length + 1 ≤ (x.length + 1) ^ Ktot := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos k_t)
    have h3 : 1 ≤ (x.length + 1) ^ Ktot := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm1 : c_t * (x.length + 1) ^ k_t ≤ c_t * (x.length + 1) ^ Ktot :=
      Nat.mul_le_mul_left c_t h1
    have hnp : Nat.pair (encodeProg p) (Nat.pair c_t k_t) ≤
        Nat.pair (encodeProg p) (Nat.pair c_t k_t) * (x.length + 1) ^ Ktot :=
      Nat.le_mul_of_pos_right _ h3
    unfold polyBound at hlen
    have hmul : Cpad * (x.length + 1) ^ Ktot =
        Nat.pair (encodeProg p) (Nat.pair c_t k_t) * (x.length + 1) ^ Ktot +
        c_t * (x.length + 1) ^ Ktot + 6 * (x.length + 1) ^ Ktot := by
      dsimp only [Cpad]; ring
    omega
  set fuel := polyBound Ctot Ktot x.length
  have hfuel_pos : 0 < fuel := polyBound_pos Ctot Ktot x.length
  set f := fuel - 1
  have hf_succ : fuel = f + 1 := by omega
  have hkey_le : keyBLen z.length ≤ fuel := by
    unfold keyBLen fuel polyBound Ctot
    have h3 : 1 ≤ (x.length + 1) ^ Ktot := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul : (10 * Cpad + 20) * (x.length + 1) ^ Ktot =
        10 * (Cpad * (x.length + 1) ^ Ktot) + 20 * (x.length + 1) ^ Ktot := by ring
    omega
  have hq_le : ∀ w : Word, w.length = keyBLen z.length →
      (encodeCodeB z w true).length + 1 ≤ f := by
    intro w hw
    rw [encodeCodeB_length, hw]
    unfold keyBLen f fuel polyBound Ctot
    have h3 : 1 ≤ (x.length + 1) ^ Ktot := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul : (10 * Cpad + 20) * (x.length + 1) ^ Ktot =
        10 * (Cpad * (x.length + 1) ^ Ktot) + 20 * (x.length + 1) ^ Ktot := by ring
    omega
  obtain ⟨k_z, hk_len, huniq⟩ := crunchOracleB_unique_key z
  have huniv_eq : univEXP crunchOracleB z = L x := univEXP_padEXPInstance hp x
  constructor
  · constructor
    · intro hLx
      refine ⟨k_z, by omega, ?_⟩
      rw [hf_succ, evalProg]
      change (if k_z.length = keyBLen z.length then
        chargedQuery crunchOracleB (encodeCodeB z k_z true) f else (some false, [])).1 = some true
      rw [ite_pos hk_len]
      simp only [chargedQuery, ite_pos (hq_le k_z hk_len), Option.some.injEq]
      exact (huniq k_z true).mpr ⟨rfl, huniv_eq.trans hLx |>.symm⟩
    · rintro ⟨w, _, hacc⟩
      rw [hf_succ, evalProg] at hacc
      change (if w.length = keyBLen z.length then
        chargedQuery crunchOracleB (encodeCodeB z w true) f else (some false, [])).1 = some true at hacc
      by_cases hw : w.length = keyBLen z.length
      · rw [ite_pos hw] at hacc
        simp only [chargedQuery, ite_pos (hq_le w hw), Option.some.injEq] at hacc
        have hkb := (huniq w true).mp hacc
        rw [← huniv_eq]
        exact hkb.2.symm
      · rw [ite_neg hw] at hacc; cases hacc
  · intro w₁ w₂ _ _ h1 h2
    rw [hf_succ, evalProg] at h1 h2
    change (if w₁.length = keyBLen z.length then
      chargedQuery crunchOracleB (encodeCodeB z w₁ true) f else (some false, [])).1 = some true at h1
    change (if w₂.length = keyBLen z.length then
      chargedQuery crunchOracleB (encodeCodeB z w₂ true) f else (some false, [])).1 = some true at h2
    by_cases hw1 : w₁.length = keyBLen z.length
    · by_cases hw2 : w₂.length = keyBLen z.length
      · rw [ite_pos hw1] at h1
        rw [ite_pos hw2] at h2
        simp only [chargedQuery, ite_pos (hq_le w₁ hw1), Option.some.injEq] at h1
        simp only [chargedQuery, ite_pos (hq_le w₂ hw2), Option.some.injEq] at h2
        rw [((huniq w₁ true).mp h1).1, ((huniq w₂ true).mp h2).1]
      · rw [ite_neg hw2] at h2; cases h2
    · rw [ite_neg hw1] at h1; cases h1

/-- Exact class equalities `EXP^B = UP^B = NP^B = co-NP^B = P^{NP^B}` for `crunchOracleB`. -/
theorem crunchOracleB_class_equalities :
    InEXPRel crunchOracleB = InUPRel crunchOracleB ∧
    InEXPRel crunchOracleB = InNPRel crunchOracleB ∧
    InNPRel crunchOracleB = InCoNPRel crunchOracleB ∧
    InPNPRel crunchOracleB = InEXPRel crunchOracleB := by
  have hEU : InEXPRel crunchOracleB = InUPRel crunchOracleB := by
    funext L; apply propext
    exact ⟨inEXPRel_subset_inUPRel_crunchOracleB,
      fun h => inPNPRel_subset_inEXPRel (inNPRel_subset_inPNPRel (inUPRel_subset_inNPRel h))⟩
  have hEN : InEXPRel crunchOracleB = InNPRel crunchOracleB := by
    funext L; apply propext
    exact ⟨fun h => inUPRel_subset_inNPRel (inEXPRel_subset_inUPRel_crunchOracleB h),
      fun h => inPNPRel_subset_inEXPRel (inNPRel_subset_inPNPRel h)⟩
  have hNC : InNPRel crunchOracleB = InCoNPRel crunchOracleB :=
    (bfft01_EXP_eq_NP_implies_P_strict_subset_NP crunchOracleB hEN).1
  have hPE : InPNPRel crunchOracleB = InEXPRel crunchOracleB := by
    funext L; apply propext
    exact ⟨inPNPRel_subset_inEXPRel, fun h => inNPRel_subset_inPNPRel ((congrFun hEN L).mp h)⟩
  exact ⟨hEU, hEN, hNC, hPE⟩

/-- Explicit unary separation language `diagLangB O`: accepts `1^n` iff some `y ∈ {0,1}^n` has
`O (encodeDiagB n y) = true`. -/
def diagLangB (O : Word → Bool) (x : Word) : Bool :=
  if x = List.replicate x.length true then
    (allWordsOfLen x.length).any fun y => O (encodeDiagB x.length y)
  else
    false

/-- Exact stabilization of `encodeDiagB n y` in `crunchOracleB` at stage `n + 1`. -/
theorem crunchOracleB_diag_iff_stage (n : Nat) (y : Word) :
    crunchOracleB (encodeDiagB n y) = true ↔ encodeDiagB n y ∈ (stateB (n + 1)).oracle := by
  rw [crunchOracleB_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hle : m ≤ n + 1
    · exact (stateB_mono hle).1 hm
    · have hdown : ∀ d : Nat,
          encodeDiagB n y ∈ (stateB (n + 1 + d)).oracle →
          encodeDiagB n y ∈ (stateB (n + 1)).oracle := by
        intro d
        induction d with
        | zero => intro h; exact h
        | succ d ih =>
          intro hmem
          apply ih
          set t := n + 1 + d
          have hstep : encodeDiagB n y ∈ ((allWordsOfLen t).foldl phase2StepB
              (phase1B t (stateB t))).oracle := hmem
          have hnot_p2 : ∀ (L : List Word) (st : StateB),
              encodeDiagB n y ∈ (L.foldl phase2StepB st).oracle →
              encodeDiagB n y ∈ st.oracle := by
            intro L
            induction L with
            | nil => intro st h; exact h
            | cons a tl ihL =>
              intro st h
              simp only [List.foldl_cons] at h
              have h1 := ihL (phase2StepB st a) h
              change encodeDiagB n y ∈ insert (encodeCodeB a _ _) st.oracle at h1
              rw [Finset.mem_insert] at h1
              rcases h1 with heq | hS
              · exact absurd heq.symm (encodeCodeB_ne_encodeDiagB a _ y _ n)
              · exact hS
          have h1 := hnot_p2 (allWordsOfLen t) (phase1B t (stateB t)) hstep
          unfold phase1B at h1
          cases hfd : findDiagIdx t with
          | none => simp [hfd] at h1; exact h1
          | some s =>
            simp only [hfd] at h1
            split_ifs at h1
            · exact h1
            · rw [Finset.mem_insert] at h1
              rcases h1 with heq | hS
              · have := (encodeDiagB_injective heq).1; omega
              · exact hS
      have hm' : m = n + 1 + (m - (n + 1)) := by omega
      rw [hm'] at hm
      exact hdown (m - (n + 1)) hm
  · intro h; exact ⟨n + 1, h⟩

/-- `diagLangB crunchOracleB` belongs to `UP^{crunchOracleB}` via `OracleProg.diagUnaryCheck`. -/
theorem diagLangB_inUPRel_crunchOracleB : InUPRel crunchOracleB (diagLangB crunchOracleB) := by
  refine ⟨.diagUnaryCheck, 5, 1, 2, 1, fun x => ?_⟩
  set n := x.length
  set fuel := polyBound 5 1 n
  have hf_pos : 0 < fuel := polyBound_pos 5 1 n
  set f := fuel - 1
  have hf_succ : fuel = f + 1 := by omega
  have hq_le : ∀ w : Word, w.length = x.length → (encodeDiagB x.length w).length + 1 ≤ f := by
    intro w hw
    rw [encodeDiagB, List.length_cons, pairWord_length, List.length_replicate, hw]
    unfold f fuel polyBound n
    simp only [Nat.pow_one]
    omega
  have hw_bd : x.length ≤ polyBound 2 1 x.length := by
    unfold polyBound; simp only [Nat.pow_one]; omega
  constructor
  · unfold diagLangB
    by_cases hx : x = List.replicate x.length true
    · rw [ite_pos hx, List.any_eq_true]
      simp only [mem_allWordsOfLen]
      constructor
      · rintro ⟨w, hw, hO⟩
        refine ⟨w, hw.symm ▸ hw_bd, ?_⟩
        rw [hf_succ, evalProg]
        rw [ite_pos ⟨hx, hw⟩]
        simp only [chargedQuery, ite_pos (hq_le w hw), Option.some.injEq]
        exact hO
      · rintro ⟨w, _, hacc⟩
        rw [hf_succ, evalProg] at hacc
        by_cases hw : w.length = x.length
        · rw [ite_pos ⟨hx, hw⟩] at hacc
          simp only [chargedQuery, ite_pos (hq_le w hw), Option.some.injEq] at hacc
          exact ⟨w, hw, hacc⟩
        · have hnot : ¬ (x = List.replicate x.length true ∧ w.length = x.length) := fun h => hw h.2
          rw [ite_neg hnot] at hacc; cases hacc
    · rw [ite_neg hx]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hacc
      rw [hf_succ, evalProg] at hacc
      have hnot : ¬ (x = List.replicate x.length true ∧ w.length = x.length) := fun h => hx h.1
      rw [ite_neg hnot] at hacc; cases hacc
  · intro w₁ w₂ _ _ h1 h2
    rw [hf_succ, evalProg] at h1 h2
    by_cases hc1 : x = List.replicate x.length true ∧ w₁.length = x.length
    · by_cases hc2 : x = List.replicate x.length true ∧ w₂.length = x.length
      · rw [ite_pos hc1] at h1
        rw [ite_pos hc2] at h2
        simp only [chargedQuery, ite_pos (hq_le w₁ hc1.2), Option.some.injEq] at h1
        simp only [chargedQuery, ite_pos (hq_le w₂ hc2.2), Option.some.injEq] at h2
        rw [crunchOracleB_diag_iff_stage] at h1 h2
        exact (stateB_inv (x.length + 1)).2.2.2.2.1 x.length w₁ w₂ h1 h2
      · rw [ite_neg hc2] at h2; cases h2
    · rw [ite_neg hc1] at h1; cases h1

/-- Direct diagonalization proof that `diagLangB crunchOracleB ∉ P^{crunchOracleB}`. -/
theorem diagLangB_not_inPRel_crunchOracleB : ¬ InPRel crunchOracleB (diagLangB crunchOracleB) := by
  rintro ⟨p, c, k, hp⟩
  let s := packPIdx (encodeProg p) c k
  set m := diagStage s
  set n := 4 * m
  have hdiag := (stateB_inv (n + 1)).2.2.2.2.2 s (by omega)
  simp only [s, unpackPIdx_packPIdx, decodeProg_encodeProg] at hdiag
  have hspec := hdiag crunchOracleB
    (fun q hq => crunchOracleB_of_mem_oracle hq)
    (fun q hq => crunchOracleB_of_mem_frozen hq)
    (fun y _ => crunchOracleB_diag_iff_stage n y)
  have hrun := hp (List.replicate n true)
  rw [List.length_replicate] at hrun
  have hdl : diagLangB crunchOracleB (List.replicate n true) = true ↔
      ∃ y : Word, y.length = n ∧ crunchOracleB (encodeDiagB n y) = true := by
    unfold diagLangB
    rw [List.length_replicate, ite_pos rfl, List.any_eq_true]
    simp only [mem_allWordsOfLen]
  cases hval : diagLangB crunchOracleB (List.replicate n true) with
  | true =>
    rw [hval] at hrun
    exact (hspec.mp (hdl.mp hval)) hrun
  | false =>
    rw [hval] at hrun
    have hne : (evalProg crunchOracleB p (List.replicate n true) [] (polyBound c k n)).1 ≠ some true := by
      rw [hrun]; simp
    have htrue := hdl.mpr (hspec.mpr hne)
    rw [hval] at htrue
    cases htrue

/-- **Second Big Crunch Theorem (Buhrman, Fenner, Fortnow, & Torenvliet 2001, Theorem 2.2):**
There exists an oracle `B` forcing `EXP^B = UP^B = NP^B = co-NP^B = P^{NP^B}` while simultaneously
separating `P^B ⊊ UP^B` via the explicit unary language `diagLangB B`. -/
theorem bfft01_second_big_crunch :
    ∃ B : Word → Bool,
      InEXPRel B = InUPRel B ∧
      InEXPRel B = InNPRel B ∧
      InNPRel B = InCoNPRel B ∧
      InPNPRel B = InEXPRel B ∧
      InPRel B ≠ InUPRel B ∧
      InPRel B ≠ InNPRel B ∧
      (∀ L, InPRel B L → InUPRel B L) ∧
      (∃ L, InUPRel B L ∧ ¬ InPRel B L) := by
  obtain ⟨hEU, hEN, hNC, hPE⟩ := crunchOracleB_class_equalities
  refine ⟨crunchOracleB, hEU, hEN, hNC, hPE, ?_, ?_,
    fun _ h => inPRel_subset_inUPRel h,
    ⟨diagLangB crunchOracleB, diagLangB_inUPRel_crunchOracleB, diagLangB_not_inPRel_crunchOracleB⟩⟩
  · intro hEq
    exact diagLangB_not_inPRel_crunchOracleB
      ((congrFun hEq (diagLangB crunchOracleB)).mpr diagLangB_inUPRel_crunchOracleB)
  · exact (bfft01_EXP_eq_NP_implies_P_strict_subset_NP crunchOracleB hEN).2

/-- Corollary naming the Second Big Crunch separation directly: there exists an oracle `B` with
`EXP^B = NP^B`, `NP^B = co-NP^B`, and `P^B ≠ NP^B`. -/
theorem bfft01_exp_eq_np_with_p_ne_np :
    ∃ B : Word → Bool,
      InEXPRel B = InNPRel B ∧
      InNPRel B = InCoNPRel B ∧
      InPRel B ≠ InNPRel B := by
  obtain ⟨B, _, h2, h3, _, _, h6, _, _⟩ := bfft01_second_big_crunch
  exact ⟨B, h2, h3, h6⟩

/-! ## Section 5: Unified Master Package, Sharpness Boundaries, and Concrete `decide` Witnesses -/

/-- **Unconditional Sharpness Impossibility Boundaries:** For *every* oracle `O`, neither Big
Crunch can be pushed one step past the relativized time-hierarchy floor:
1. `NEXP^O = P^{NP^O}` is incompatible with `NP^O = co-NP^O`.
2. `NEXP^O = P^{NP^O}` is incompatible with `P^O = NP^O`.
3. `EXP^O = NP^O` is incompatible with `P^O = NP^O`.
4. `EXP^O = NP^O` is incompatible with `NP^O ≠ co-NP^O`. -/
theorem bfft01_crunch_impossibility_boundaries (O : Word → Bool) :
    ¬ (InNEXPRel O = InPNPRel O ∧ InNPRel O = InCoNPRel O) ∧
    ¬ (InNEXPRel O = InPNPRel O ∧ InPRel O = InNPRel O) ∧
    ¬ (InEXPRel O = InNPRel O ∧ InPRel O = InNPRel O) ∧
    ¬ (InEXPRel O = InNPRel O ∧ InNPRel O ≠ InCoNPRel O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact (bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP O h1).1 h2
  · rintro ⟨h1, h2⟩
    exact (bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP O h1).2.1 h2
  · rintro ⟨h1, h2⟩
    exact (bfft01_EXP_eq_NP_implies_P_strict_subset_NP O h1).2 h2
  · rintro ⟨h1, h2⟩
    exact h2 (bfft01_EXP_eq_NP_implies_P_strict_subset_NP O h1).1

/-- **Buhrman–Fenner–Fortnow–Torenvliet (2001) Unified Two-Oracles Master Theorem:**
Simultaneously packages:
- Oracle `A` (`crunchOracleA`): `P^A ⊊ NP^A ≠ co-NP^A` with `NP^A ⊊ P^{NP^A} = EXP^A = NEXP^A`;
- Oracle `B` (`crunchOracleB`): `P^B ⊊ UP^B = NP^B = co-NP^B = P^{NP^B} = EXP^B`;
- Unconditional relativized time-hierarchy floors (`∀ O, P^O ⊊ EXP^O ∧ NP^O ⊊ NEXP^O`);
- Unconditional sharpness impossibility boundaries for every oracle `O`. -/
theorem bfft01_two_oracles_master_theorem :
    (∃ A : Word → Bool,
      InNEXPRel A = InPNPRel A ∧ InEXPRel A = InPNPRel A ∧
      InNPRel A ≠ InCoNPRel A ∧ InPRel A ≠ InNPRel A ∧ InNPRel A ≠ InPNPRel A) ∧
    (∃ B : Word → Bool,
      InEXPRel B = InUPRel B ∧ InEXPRel B = InNPRel B ∧
      InNPRel B = InCoNPRel B ∧ InPNPRel B = InEXPRel B ∧
      InPRel B ≠ InUPRel B ∧ InPRel B ≠ InNPRel B) ∧
    (∀ O : Word → Bool, InPRel O ≠ InEXPRel O ∧ InNPRel O ≠ InNEXPRel O) ∧
    (∀ O : Word → Bool,
      ¬ (InNEXPRel O = InPNPRel O ∧ InNPRel O = InCoNPRel O) ∧
      ¬ (InEXPRel O = InNPRel O ∧ InPRel O = InNPRel O)) := by
  obtain ⟨A, hA1, hA2, hA3, hA4, _, _, hA5⟩ := bfft01_first_big_crunch
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5, hB6, _, _⟩ := bfft01_second_big_crunch
  refine ⟨⟨A, hA1, hA5, hA2, hA3, hA4⟩, ⟨B, hB1, hB2, hB3, hB4, hB5, hB6⟩,
    fun O => ⟨(bfft01_P_strict_subset_EXP_all_oracles O).2.2,
      (bfft01_NP_strict_subset_NEXP_all_oracles O).2.2⟩,
    fun O => ⟨(bfft01_crunch_impossibility_boundaries O).1,
      (bfft01_crunch_impossibility_boundaries O).2.2.1⟩⟩

/-- Finite `m = 4` prefix-extension query predicate on a finite table of 4-bit keys in `Fin 16`. -/
def finPrefixQuery4 (S : List Nat) (pfx : List Bool) : Bool :=
  S.any fun v =>
    v < 16 && (natToBitsBE 4 v).take pfx.length == pfx

/-- Exact 4-query adaptive `max_lex` binary search on 4-bit keys (`m = 4`), mirroring
`OracleProg.padAndMaxLex`. -/
def finMaxLex4 (S : List Nat) : Option (List Bool) :=
  if finPrefixQuery4 S [] then
    let b0 := finPrefixQuery4 S [true]
    let p1 := [b0]
    let b1 := finPrefixQuery4 S (p1 ++ [true])
    let p2 := p1 ++ [b1]
    let b2 := finPrefixQuery4 S (p2 ++ [true])
    let p3 := p2 ++ [b2]
    let b3 := finPrefixQuery4 S (p3 ++ [true])
    some (p3 ++ [b3])
  else
    none

/-- Decoded last-write-wins bit from `finMaxLex4 S`. -/
def finDecode4 (S : List Nat) : Bool :=
  match finMaxLex4 S with
  | none => false
  | some bits => bits.getLast? == some true

/-- Concrete finite witness (`decide`) of the `m = 4` `max_lex` 4-query adaptive recovery and
monotone insertion-only flip adversary: `{3, 9}` decodes `true` (`9 = 1001₂`), inserting `10`
flips the decoded bit to `false` (`10 = 1010₂`) without deleting `9`, and inserting `15` flips it
back to `true` (`15 = 1111₂`). -/
theorem witness_maxLex4_adaptive_recovery_and_monotone_flip :
    finMaxLex4 [] = none ∧
    finDecode4 [] = false ∧
    finMaxLex4 [3, 9] = some [true, false, false, true] ∧
    finDecode4 [3, 9] = true ∧
    finMaxLex4 [3, 9, 10] = some [true, false, true, false] ∧
    finDecode4 [3, 9, 10] = false ∧
    finMaxLex4 [3, 9, 10, 15] = some [true, true, true, true] ∧
    finDecode4 [3, 9, 10, 15] = true := by
  decide

/-- Concrete finite witness (`decide` + pigeonhole over `{8, 10, 12, 14}`) that against any
`< 4`-query observer `{q₁, q₂, q₃}` trying to certify `finDecode4 [7] = true` (`7 = 0111₂`),
there always exists an unqueried lexicographically larger 4-bit key `w' > 7` flipping
`finDecode4 [7, w'] = false`. -/
theorem witness_maxLex4_flip_against_lt4_queries (q₁ q₂ q₃ : Nat) :
    finDecode4 [7] = true ∧
    ∃ w' : Nat, w' < 16 ∧ 7 < w' ∧ w' ≠ q₁ ∧ w' ≠ q₂ ∧ w' ≠ q₃ ∧
      finDecode4 [7, w'] = false := by
  have hdec : finDecode4 [7] = true ∧ finDecode4 [7, 8] = false ∧ finDecode4 [7, 10] = false ∧
      finDecode4 [7, 12] = false ∧ finDecode4 [7, 14] = false := by decide
  refine ⟨hdec.1, ?_⟩
  by_cases h8 : 8 ≠ q₁ ∧ 8 ≠ q₂ ∧ 8 ≠ q₃
  · exact ⟨8, by omega, by omega, h8.1, h8.2.1, h8.2.2, hdec.2.1⟩
  · by_cases h10 : 10 ≠ q₁ ∧ 10 ≠ q₂ ∧ 10 ≠ q₃
    · exact ⟨10, by omega, by omega, h10.1, h10.2.1, h10.2.2, hdec.2.2.1⟩
    · by_cases h12 : 12 ≠ q₁ ∧ 12 ≠ q₂ ∧ 12 ≠ q₃
      · exact ⟨12, by omega, by omega, h12.1, h12.2.1, h12.2.2, hdec.2.2.2.1⟩
      · exact ⟨14, by omega, by omega, by omega, by omega, by omega, hdec.2.2.2.2⟩

/-- Unique hidden-key oracle on `{0,1}^4` (`Fin 16`): responds `true` solely on `(kSecret, bSecret)`. -/
def finHiddenKeyOracle4 (kSecret : Nat) (bSecret : Bool) (k : Nat) (b : Bool) : Bool :=
  (k == kSecret) && (b == bSecret)

/-- Unique-key `UP ∩ co-UP` recognizer on `{0,1}^4`: counts keys witnessing `targetBit`. -/
def finHiddenKeyWitnessCount4 (O : Nat → Bool → Bool) (targetBit : Bool) : Nat :=
  ((List.range 16).filter fun k => O k targetBit).length

/-- Concrete finite witness (`decide`) of the `{0,1}^4` unique hidden-key `UP ∩ co-UP` lookup
versus bounded-query deterministic blindness: on any 3 queried keys `[0, 1, 2]`, the two valid
unique-key oracles `(k = 11, b = true)` and `(k = 13, b = false)` are completely indistinguishable
to every 3-query deterministic observer, yet each has a unique accepting witness (`count = 1`) for
its true bit and zero witnesses (`count = 0`) for the opposite bit. -/
theorem witness_hiddenKey4_unique_lookup_vs_blindness :
    let O1 := finHiddenKeyOracle4 11 true
    let O0 := finHiddenKeyOracle4 13 false
    finHiddenKeyWitnessCount4 O1 true = 1 ∧
    finHiddenKeyWitnessCount4 O1 false = 0 ∧
    finHiddenKeyWitnessCount4 O0 false = 1 ∧
    finHiddenKeyWitnessCount4 O0 true = 0 ∧
    ([0, 1, 2].all fun k => O1 k false == O0 k false && O1 k true == O0 k true) = true := by
  decide

end PNP.BFFT01SecondCrunchEXPInNPAndSharpnessTheorem
