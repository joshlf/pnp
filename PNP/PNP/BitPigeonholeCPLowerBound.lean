/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneUnsatCertificateCore

/-!
# Hrubeš–Pudlák (2017) Weak Bit Pigeonhole Principle Cutting Planes Lower Bound

This module formalizes the unconditional exponential `2 ^ (2 ^ Ω(n))` (`2 ^ (N ^ Ω(1))`) Cutting
Planes lower bound for the Weak Bit Pigeonhole Principle `BPHP_n^M` (`M > 2 ^ n`, clause width
`2 * n = O(log N)`), following Pavel Hrubeš and Pavel Pudlák (*Proc. 58th IEEE FOCS*,
pp. 121–131, 2017, `ECCC TR17-042`, Sections 3.3 and 6.3).

## Main Results

1. **Weak Bit Pigeonhole Principle (`bphpCNF`, `bphp_unsat`):**
   - Encodes `M` pigeons in `{0, ..., M - 1}` mapping to `n = n₀ + n₁` bits (`M * n₀ + M * n₁`
     Boolean variables partitioned into `X₀` of `M * n₀` first-half bits and `X₁` of `M * n₁`
     second-half bits).
   - Every clause `bphpClause` has width `2 * (n₀ + n₁)` and rules out a shared `(a₀, a₁)` bit
     string on a pair `i < j` of pigeons; `bphp_unsat` proves unsatisfiability whenever
     `2 ^ (n₀ + n₁) < M`.

2. **Monotone Reduction to `M`-Vertex Graph Chromatic Separation:**
   - `bphp_unsatCertificate_to_graph_chromatic`: projects any `IsRealUnsatCertificate` for
     `bphpCNF n₀ n₁ M` (of size `S`) onto `M`-vertex graph edge variables `EdgeIdx M`
     (`y_{i,j,a₀,a₁} ↦ y_{i,j}`), yielding a monotone real circuit of identical size `≤ S`
     distinguishing graphs `G` with `χ(G) ≤ 2 ^ n₀` (`≤ 0`) from graphs with `χ(Ḡ) ≤ 2 ^ n₁`
     (`≥ 1`), hence for `n₀ ≤ n₁` distinguishing `χ(G) ≤ q` from `χ(Ḡ) ≤ q` (`q = 2 ^ n₀`).

3. **Spanning-Forest Measure & Jukna–Hrubeš–Pudlák Monotone Real Circuit Lower Bound:**
   - Defines the spanning-forest rank measure `graphRank S := M - (graphComps S).card` and
     closure `graphClosure S` on `EdgeIdx M`, proving `graphRank_empty`, `graphRank_insert`,
     `graphRank_closure`, `card_graphClosure_le_sq`, and `card_colorings_containing_le`
     (`|{ f : Fin M → Fin q | S ⊆ G_f }| ≤ q ^ (M - graphRank S)`).
   - Proves the weighted `RealApprox` / `graphClosure` branching-plucking lower bound
     (`graph_chromatic_mrc_lower_bound`): for `q = 2 ^ n₀` and `M > q ^ 2`, every monotone
     real circuit distinguishing `χ(G) ≤ q` from `χ(Ḡ) ≤ q` requires size `2 ^ Ω(q ^ (1/7))`.
   - Composes with `cp_extracts_monotone_real_unsat_certificate` (`MonotoneUnsatCertificateCore`)
     to prove `bphp_monotone_real_certificate_exp_lb` and `bphp_cp_exponential_lower_bound`.

## References

- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*, in
  Proc. 58th IEEE FOCS, pp. 121–131, 2017 (`ECCC TR17-042`).
- Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*, Ch. 9 (Theorem 9.25),
  Springer, 2012.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BitPigeonholeCPLowerBound

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore

/-! ## Section 1: Binary Encoding Helpers and `BPHP_n^M` Formula -/

/-- Canonical bit vector of length `w` representing `a : Fin (2 ^ w)` (`k ↦ Nat.testBit a.val k.val`). -/
def bitEncode (w : Nat) (a : Fin (2 ^ w)) (k : Fin w) : Bool :=
  Nat.testBit a.val k.val

/-- Decode a Boolean vector `Fin w → Bool` into `Fin (2 ^ w)` by summing `2 ^ k` over `true` bits. -/
def bitDecode (w : Nat) (f : Fin w → Bool) : Fin (2 ^ w) :=
  match w with
  | 0 => ⟨0, by decide⟩
  | w' + 1 =>
      let rest := bitDecode w' (fun k => f ⟨k.val + 1, by omega⟩)
      ⟨(if f ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + 2 * rest.val, by
        have hlt := rest.isLt
        rw [Nat.pow_succ']
        split_ifs <;> omega⟩

/-- Bit `k` of `(bitDecode w f).val` equals `f k`. -/
theorem bitDecode_testBit (w : Nat) (f : Fin w → Bool) (k : Fin w) :
    Nat.testBit (bitDecode w f).val k.val = f k := by
  induction w with
  | zero => exact Fin.elim0 k
  | succ w' ih =>
      dsimp only [bitDecode]
      have hdiv : ∀ (b : Bool) (r : Nat),
          ((if b then 1 else 0) + 2 * r) / 2 = r := by
        intro b r
        cases b
        · simp
        · simp; omega
      have hmod : ∀ (b : Bool) (r : Nat),
          ((if b then 1 else 0) + 2 * r) % 2 = (if b then 1 else 0) := by
        intro b r
        cases b
        · simp
        · simp
      cases hk : k.val with
      | zero =>
          have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk
          subst hk0
          rw [Nat.testBit_zero]
          rw [hmod]
          cases f ⟨0, Nat.zero_lt_succ _⟩ <;> rfl
      | succ k' =>
          rw [Nat.testBit_succ, hdiv]
          have ih' := ih (fun j => f ⟨j.val + 1, by omega⟩) ⟨k', by omega⟩
          have hk_eq : (⟨k' + 1, by omega⟩ : Fin (w' + 1)) = k := Fin.ext hk.symm
          rw [hk_eq] at ih'
          exact ih'

/-- Injectivity characterization of `bitDecode`: `bitDecode w f = a ↔ ∀ k, f k = bitEncode w a k`. -/
theorem bitDecode_eq_iff (w : Nat) (f : Fin w → Bool) (a : Fin (2 ^ w)) :
    bitDecode w f = a ↔ ∀ k : Fin w, f k = bitEncode w a k := by
  constructor
  · rintro rfl k
    exact (bitDecode_testBit w f k).symm
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · have hk : Nat.testBit (bitDecode w f).val i = f ⟨i, hi⟩ :=
        bitDecode_testBit w f ⟨i, hi⟩
      rw [hk]
      exact h ⟨i, hi⟩
    · have h1 : (bitDecode w f).val < 2 ^ w := (bitDecode w f).isLt
      have h2 : a.val < 2 ^ w := a.isLt
      have hn1 : (bitDecode w f).val < 2 ^ i :=
        lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
      have hn2 : a.val < 2 ^ i :=
        lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
      rw [Nat.testBit_lt_two_pow hn1, Nat.testBit_lt_two_pow hn2]

/-- Map a pigeon index `p : Fin M` and left-half bit index `k : Fin n₀` into `Fin (M * n₀)`. -/
def pigeonVar0 (n₀ M : Nat) (p : Fin M) (k : Fin n₀) : Fin (M * n₀) :=
  ⟨p.val * n₀ + k.val, by
    have hp := p.isLt
    have hk := k.isLt
    calc
      p.val * n₀ + k.val < p.val * n₀ + n₀ := Nat.add_lt_add_left hk _
      _ = (p.val + 1) * n₀ := by ring
      _ ≤ M * n₀ := Nat.mul_le_mul_right n₀ hp⟩

/-- Map a pigeon index `p : Fin M` and right-half bit index `k : Fin n₁` into `Fin (M * n₁)`. -/
def pigeonVar1 (n₁ M : Nat) (p : Fin M) (k : Fin n₁) : Fin (M * n₁) :=
  ⟨p.val * n₁ + k.val, by
    have hp := p.isLt
    have hk := k.isLt
    calc
      p.val * n₁ + k.val < p.val * n₁ + n₁ := Nat.add_lt_add_left hk _
      _ = (p.val + 1) * n₁ := by ring
      _ ≤ M * n₁ := Nat.mul_le_mul_right n₁ hp⟩

/-- Clause `[x_i ≠ x_j]` ruled out at bit pair `(a₀, a₁) : Fin (2 ^ n₀) × Fin (2 ^ n₁)` on
variables partitioned as `X₀` (`M * n₀`) followed by `X₁` (`M * n₁`). -/
def bphpClause (n₀ n₁ M : Nat) (i j : Fin M) (a₀ : Fin (2 ^ n₀)) (a₁ : Fin (2 ^ n₁)) :
    Clause (M * n₀ + M * n₁) :=
  ((List.finRange n₀).map fun k =>
      ⟨leftVar (pigeonVar0 n₀ M i k), !(bitEncode n₀ a₀ k)⟩) ++
  ((List.finRange n₀).map fun k =>
      ⟨leftVar (pigeonVar0 n₀ M j k), !(bitEncode n₀ a₀ k)⟩) ++
  ((List.finRange n₁).map fun k =>
      ⟨rightVar (pigeonVar1 n₁ M i k), !(bitEncode n₁ a₁ k)⟩) ++
  ((List.finRange n₁).map fun k =>
      ⟨rightVar (pigeonVar1 n₁ M j k), !(bitEncode n₁ a₁ k)⟩)

/-- Every `bphpClause n₀ n₁ M i j a₀ a₁` has width exactly `2 * (n₀ + n₁)`. -/
theorem bphpClause_length (n₀ n₁ M : Nat) (i j : Fin M)
    (a₀ : Fin (2 ^ n₀)) (a₁ : Fin (2 ^ n₁)) :
    (bphpClause n₀ n₁ M i j a₀ a₁).length = 2 * (n₀ + n₁) := by
  dsimp only [bphpClause]
  simp only [List.length_append, List.length_map, List.length_finRange]
  omega

/-- An ordered pair `(i, j) : Fin M × Fin M` with `i < j`, representing an undirected edge on
`M` vertices. -/
abbrev EdgeIdx (M : Nat) := { p : Fin M × Fin M // p.1 < p.2 }

/-- Enumerate all ordered pairs `(i, j) : Fin M × Fin M` with `i < j`. -/
def allEdgesList (M : Nat) : List (EdgeIdx M) :=
  (List.finRange M).flatMap fun i =>
    (List.finRange M).filterMap fun j =>
      if h : i < j then some ⟨(i, j), h⟩ else none

/-- Membership in `allEdgesList M` covers every `e : EdgeIdx M`. -/
theorem mem_allEdgesList {M : Nat} (e : EdgeIdx M) : e ∈ allEdgesList M := by
  dsimp only [allEdgesList]
  rw [List.mem_flatMap]
  refine ⟨e.1.1, List.mem_finRange _, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨e.1.2, List.mem_finRange _, ?_⟩
  simp only [e.2, ↓reduceDIte]

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hB x (List.mem_cons_self)
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
      omega

/-- Length of `allEdgesList M` is at most `M * M`. -/
theorem allEdgesList_length_le (M : Nat) : (allEdgesList M).length ≤ M * M := by
  dsimp only [allEdgesList]
  have h1 : ∀ i : Fin M,
      ((List.finRange M).filterMap fun j =>
        if h : i < j then some (⟨(i, j), h⟩ : EdgeIdx M) else none).length ≤ M := by
    intro i
    calc
      ((List.finRange M).filterMap _).length ≤ (List.finRange M).length :=
        List.length_filterMap_le _ _
      _ = M := List.length_finRange
  calc
    ((List.finRange M).flatMap _).length ≤ (List.finRange M).length * M :=
      length_flatMap_le _ _ _ (fun i _ => h1 i)
    _ = M * M := by rw [List.length_finRange]

/-- Metadata tag identifying each clause of `bphpCNF n₀ n₁ M` by `(edge, a₀, a₁)`. -/
def bphpClauseSpecs (n₀ n₁ M : Nat) :
    List (EdgeIdx M × Fin (2 ^ n₀) × Fin (2 ^ n₁)) :=
  (allEdgesList M).flatMap fun e =>
    (List.finRange (2 ^ n₀)).flatMap fun a₀ =>
      (List.finRange (2 ^ n₁)).map fun a₁ => (e, a₀, a₁)

/-- Weak Bit Pigeonhole Principle `BPHP_{n₀ + n₁}^M` over `M * n₀ + M * n₁` variables. -/
def bphpCNF (n₀ n₁ M : Nat) : CNF (M * n₀ + M * n₁) :=
  (bphpClauseSpecs n₀ n₁ M).map fun s =>
    bphpClause n₀ n₁ M s.1.1.1 s.1.1.2 s.2.1 s.2.2

/-- Total number of clauses in `bphpCNF n₀ n₁ M` is at most `M * M * 2 ^ (n₀ + n₁)`. -/
theorem bphpCNF_length_le (n₀ n₁ M : Nat) :
    (bphpCNF n₀ n₁ M).length ≤ M * M * 2 ^ (n₀ + n₁) := by
  dsimp only [bphpCNF, bphpClauseSpecs]
  rw [List.length_map]
  have hinner : ∀ e : EdgeIdx M,
      ((List.finRange (2 ^ n₀)).flatMap fun a₀ =>
        (List.finRange (2 ^ n₁)).map fun a₁ => (e, a₀, a₁)).length ≤ 2 ^ (n₀ + n₁) := by
    intro e
    have hfin : ∀ a₀ : Fin (2 ^ n₀),
        ((List.finRange (2 ^ n₁)).map fun a₁ => (e, a₀, a₁)).length = 2 ^ n₁ := by
      intro a₀; simp
    calc
      ((List.finRange (2 ^ n₀)).flatMap _).length
          ≤ (List.finRange (2 ^ n₀)).length * 2 ^ n₁ :=
            length_flatMap_le _ _ _ (fun a₀ _ => by rw [hfin a₀])
      _ = 2 ^ n₀ * 2 ^ n₁ := by rw [List.length_finRange]
      _ = 2 ^ (n₀ + n₁) := (Nat.pow_add 2 n₀ n₁).symm
  calc
    ((allEdgesList M).flatMap _).length
        ≤ (allEdgesList M).length * 2 ^ (n₀ + n₁) :=
          length_flatMap_le _ _ _ (fun e _ => hinner e)
    _ ≤ M * M * 2 ^ (n₀ + n₁) :=
          Nat.mul_le_mul_right _ (allEdgesList_length_le M)

/-- Every clause of `bphpCNF n₀ n₁ M` has width `≤ 2 * (n₀ + n₁)`. -/
theorem bphpCNF_width_le (n₀ n₁ M : Nat) :
    ∀ c ∈ bphpCNF n₀ n₁ M, c.length ≤ 2 * (n₀ + n₁) := by
  intro c hc
  obtain ⟨⟨e, a₀, a₁⟩, _, rfl⟩ := List.mem_map.mp hc
  exact Nat.le_of_eq (bphpClause_length n₀ n₁ M e.1.1 e.1.2 a₀ a₁)

private theorem clause_eval_append_local {m : Nat} (c₁ c₂ : Clause m) (α : Assignment m) :
    (c₁ ++ c₂).eval α = (c₁.eval α || c₂.eval α) := by
  induction c₁ with
  | nil => simp [Clause.eval_nil]
  | cons l ls ih => simp [Clause.eval_cons, ih, Bool.or_assoc]

private theorem clause_eval_map_eq_true_iff {α : Type*} {m : Nat} (xs : List α)
    (f : α → Lit m) (assign : Assignment m) :
    Clause.eval (xs.map f) assign = true ↔ ∃ x ∈ xs, (f x).eval assign = true := by
  induction xs with
  | nil => simp [Clause.eval_nil]
  | cons x xs ih =>
      simp only [List.map_cons, Clause.eval_cons, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨x, Or.inl rfl, h⟩
        · obtain ⟨y, hy, hev⟩ := ih.mp h
          exact ⟨y, Or.inr hy, hev⟩
      · rintro ⟨y, rfl | hy, hev⟩
        · exact Or.inl hev
        · exact Or.inr (ih.mpr ⟨y, hy, hev⟩)

private theorem bphp_lit0_eval (n₀ n₁ M : Nat) (p : Fin M) (a₀ : Fin (2 ^ n₀))
    (k : Fin n₀) (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀ k)⟩ :
      Lit (M * n₀ + M * n₁)).eval (joinAssign α₀ α₁) = true ↔
      α₀ (pigeonVar0 n₀ M p k) ≠ bitEncode n₀ a₀ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_left]
  cases α₀ (pigeonVar0 n₀ M p k) <;> cases bitEncode n₀ a₀ k <;> decide

private theorem bphp_lit1_eval (n₀ n₁ M : Nat) (p : Fin M) (a₁ : Fin (2 ^ n₁))
    (k : Fin n₁) (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁ k)⟩ :
      Lit (M * n₀ + M * n₁)).eval (joinAssign α₀ α₁) = true ↔
      α₁ (pigeonVar1 n₁ M p k) ≠ bitEncode n₁ a₁ k := by
  dsimp only [Lit.eval]
  rw [joinAssign_right]
  cases α₁ (pigeonVar1 n₁ M p k) <;> cases bitEncode n₁ a₁ k <;> decide

/-- Left-half code extracted for pigeon `p : Fin M` from `α₀ : Assignment (M * n₀)`. -/
def decodePigeon0 (n₀ M : Nat) (α₀ : Assignment (M * n₀)) (p : Fin M) : Fin (2 ^ n₀) :=
  bitDecode n₀ (fun k => α₀ (pigeonVar0 n₀ M p k))

/-- Right-half code extracted for pigeon `p : Fin M` from `α₁ : Assignment (M * n₁)`. -/
def decodePigeon1 (n₁ M : Nat) (α₁ : Assignment (M * n₁)) (p : Fin M) : Fin (2 ^ n₁) :=
  bitDecode n₁ (fun k => α₁ (pigeonVar1 n₁ M p k))

private theorem eval_lit_map_leftVar {n₀ n₁ M : Nat} (p : Fin M) (a₀ : Fin (2 ^ n₀))
    (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    Clause.eval ((List.finRange n₀).map fun k =>
        (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀ k)⟩ :
          Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) =
      decide (decodePigeon0 n₀ M α₀ p ≠ a₀) := by
  have hiff : Clause.eval ((List.finRange n₀).map fun k =>
      (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀ k)⟩ :
        Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) = true ↔
      decodePigeon0 n₀ M α₀ p ≠ a₀ := by
    rw [clause_eval_map_eq_true_iff]
    constructor
    · rintro ⟨k, _, hk⟩ heq
      exact (bphp_lit0_eval n₀ n₁ M p a₀ k α₀ α₁).mp hk
        ((bitDecode_eq_iff n₀ _ a₀).mp heq k)
    · intro hne
      by_contra hno
      apply hne
      rw [decodePigeon0, bitDecode_eq_iff]
      intro k
      by_contra hkn
      exact hno ⟨k, List.mem_finRange k, (bphp_lit0_eval n₀ n₁ M p a₀ k α₀ α₁).mpr hkn⟩
  cases hev : Clause.eval ((List.finRange n₀).map fun k =>
      (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀ k)⟩ :
        Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) with
  | true => simp [hiff.mp hev]
  | false =>
      have hn : ¬ (decodePigeon0 n₀ M α₀ p ≠ a₀) := fun h => by
        have ht := hiff.mpr h
        rw [ht] at hev; cases hev
      simp [hn]

private theorem eval_lit_map_rightVar {n₀ n₁ M : Nat} (p : Fin M) (a₁ : Fin (2 ^ n₁))
    (α₀ : Assignment (M * n₀)) (α₁ : Assignment (M * n₁)) :
    Clause.eval ((List.finRange n₁).map fun k =>
        (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁ k)⟩ :
          Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) =
      decide (decodePigeon1 n₁ M α₁ p ≠ a₁) := by
  have hiff : Clause.eval ((List.finRange n₁).map fun k =>
      (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁ k)⟩ :
        Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) = true ↔
      decodePigeon1 n₁ M α₁ p ≠ a₁ := by
    rw [clause_eval_map_eq_true_iff]
    constructor
    · rintro ⟨k, _, hk⟩ heq
      exact (bphp_lit1_eval n₀ n₁ M p a₁ k α₀ α₁).mp hk
        ((bitDecode_eq_iff n₁ _ a₁).mp heq k)
    · intro hne
      by_contra hno
      apply hne
      rw [decodePigeon1, bitDecode_eq_iff]
      intro k
      by_contra hkn
      exact hno ⟨k, List.mem_finRange k, (bphp_lit1_eval n₀ n₁ M p a₁ k α₀ α₁).mpr hkn⟩
  cases hev : Clause.eval ((List.finRange n₁).map fun k =>
      (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁ k)⟩ :
        Lit (M * n₀ + M * n₁))) (joinAssign α₀ α₁) with
  | true => simp [hiff.mp hev]
  | false =>
      have hn : ¬ (decodePigeon1 n₁ M α₁ p ≠ a₁) := fun h => by
        have ht := hiff.mpr h
        rw [ht] at hev; cases hev
      simp [hn]

private theorem clausePart0_bphpClause_eval (n₀ n₁ M : Nat) (i j : Fin M)
    (a₀ : Fin (2 ^ n₀)) (a₁ : Fin (2 ^ n₁)) (α₀ : Assignment (M * n₀)) :
    (clausePart0 (n₀ := M * n₀) (n₁ := M * n₁)
        (bphpClause n₀ n₁ M i j a₀ a₁)).eval α₀ =
      decide (decodePigeon0 n₀ M α₀ i ≠ a₀ ∨ decodePigeon0 n₀ M α₀ j ≠ a₀) := by
  have hjoin : (clausePart0 (n₀ := M * n₀) (n₁ := M * n₁)
      (bphpClause n₀ n₁ M i j a₀ a₁)).eval α₀ =
      (Clause.eval ((List.finRange n₀).map fun k =>
          (⟨leftVar (pigeonVar0 n₀ M i k), !(bitEncode n₀ a₀ k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign α₀ (fun _ => false)) ||
        Clause.eval ((List.finRange n₀).map fun k =>
          (⟨leftVar (pigeonVar0 n₀ M j k), !(bitEncode n₀ a₀ k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign α₀ (fun _ => false))) := by
    have h1f : ∀ (p : Fin M) (a₁' : Fin (2 ^ n₁)),
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁)
          ((List.finRange n₁).map fun k =>
            (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁' k)⟩ :
              Lit (M * n₀ + M * n₁))) = [] := by
      intro p a₁'
      induction (List.finRange n₁) with
      | nil => rfl
      | cons k ks ih =>
          simp only [List.map_cons, clausePart0, rightVar]
          have hnot : ¬ (M * n₀ + (pigeonVar1 n₁ M p k).val < M * n₀) := by omega
          simp only [hnot, ↓reduceDIte]
          exact ih
    have h0id : ∀ (p : Fin M) (a₀' : Fin (2 ^ n₀)),
        ((clausePart0 (n₀ := M * n₀) (n₁ := M * n₁)
          ((List.finRange n₀).map fun k =>
            (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀' k)⟩ :
              Lit (M * n₀ + M * n₁)))).eval α₀) =
        Clause.eval ((List.finRange n₀).map fun k =>
          (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀' k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign α₀ (fun _ => false)) := by
      intro p a₀'
      induction (List.finRange n₀) with
      | nil => simp [clausePart0, Clause.eval_nil]
      | cons k ks ih =>
          simp only [List.map_cons, clausePart0, leftVar]
          have hlt : (pigeonVar0 n₀ M p k).val < M * n₀ := (pigeonVar0 n₀ M p k).isLt
          simp only [hlt, ↓reduceDIte, Clause.eval_cons, ih]
          congr 1
          dsimp only [Lit.eval, joinAssign]
          simp only [hlt, ↓reduceDIte]
    have hcp_app : ∀ c₁ c₂ : Clause (M * n₀ + M * n₁),
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) (c₁ ++ c₂) =
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) c₁ ++
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) c₂ := by
      intro c₁ c₂
      induction c₁ with
      | nil => rfl
      | cons l ls ih =>
          dsimp only [List.cons_append, clausePart0]
          split_ifs <;> simp [ih]
    have hcp_eq : clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) (bphpClause n₀ n₁ M i j a₀ a₁) =
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) ((List.finRange n₀).map fun k =>
          (⟨leftVar (pigeonVar0 n₀ M i k), !(bitEncode n₀ a₀ k)⟩ : Lit (M * n₀ + M * n₁))) ++
        clausePart0 (n₀ := M * n₀) (n₁ := M * n₁) ((List.finRange n₀).map fun k =>
          (⟨leftVar (pigeonVar0 n₀ M j k), !(bitEncode n₀ a₀ k)⟩ : Lit (M * n₀ + M * n₁))) := by
      dsimp only [bphpClause]
      rw [hcp_app, hcp_app, hcp_app, h1f, h1f, List.append_nil, List.append_nil]
    rw [hcp_eq, clause_eval_append_local, h0id, h0id]
  rw [hjoin, eval_lit_map_leftVar, eval_lit_map_leftVar]
  by_cases h1 : decodePigeon0 n₀ M α₀ i ≠ a₀ <;>
    by_cases h2 : decodePigeon0 n₀ M α₀ j ≠ a₀ <;> simp [h1, h2]

private theorem clausePart1_bphpClause_eval (n₀ n₁ M : Nat) (i j : Fin M)
    (a₀ : Fin (2 ^ n₀)) (a₁ : Fin (2 ^ n₁)) (α₁ : Assignment (M * n₁)) :
    (clausePart1 (n₀ := M * n₀) (n₁ := M * n₁)
        (bphpClause n₀ n₁ M i j a₀ a₁)).eval α₁ =
      decide (decodePigeon1 n₁ M α₁ i ≠ a₁ ∨ decodePigeon1 n₁ M α₁ j ≠ a₁) := by
  have hjoin : (clausePart1 (n₀ := M * n₀) (n₁ := M * n₁)
      (bphpClause n₀ n₁ M i j a₀ a₁)).eval α₁ =
      (Clause.eval ((List.finRange n₁).map fun k =>
          (⟨rightVar (pigeonVar1 n₁ M i k), !(bitEncode n₁ a₁ k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign (fun _ => false) α₁) ||
        Clause.eval ((List.finRange n₁).map fun k =>
          (⟨rightVar (pigeonVar1 n₁ M j k), !(bitEncode n₁ a₁ k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign (fun _ => false) α₁)) := by
    have h0f : ∀ (p : Fin M) (a₀' : Fin (2 ^ n₀)),
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁)
          ((List.finRange n₀).map fun k =>
            (⟨leftVar (pigeonVar0 n₀ M p k), !(bitEncode n₀ a₀' k)⟩ :
              Lit (M * n₀ + M * n₁))) = [] := by
      intro p a₀'
      induction (List.finRange n₀) with
      | nil => rfl
      | cons k ks ih =>
          simp only [List.map_cons, clausePart1, leftVar]
          have hlt : (pigeonVar0 n₀ M p k).val < M * n₀ := (pigeonVar0 n₀ M p k).isLt
          simp only [hlt, ↓reduceDIte]
          exact ih
    have h1id : ∀ (p : Fin M) (a₁' : Fin (2 ^ n₁)),
        ((clausePart1 (n₀ := M * n₀) (n₁ := M * n₁)
          ((List.finRange n₁).map fun k =>
            (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁' k)⟩ :
              Lit (M * n₀ + M * n₁)))).eval α₁) =
        Clause.eval ((List.finRange n₁).map fun k =>
          (⟨rightVar (pigeonVar1 n₁ M p k), !(bitEncode n₁ a₁' k)⟩ :
            Lit (M * n₀ + M * n₁))) (joinAssign (fun _ => false) α₁) := by
      intro p a₁'
      induction (List.finRange n₁) with
      | nil => simp [clausePart1, Clause.eval_nil]
      | cons k ks ih =>
          simp only [List.map_cons, clausePart1]
          have hnot : ¬ ((rightVar (n₀ := M * n₀) (pigeonVar1 n₁ M p k)).val < M * n₀) := by
            dsimp only [rightVar]; omega
          simp only [hnot, ↓reduceDIte, Clause.eval_cons, ih]
          have hle : (⟨rightVar (n₀ := M * n₀) (pigeonVar1 n₁ M p k),
              !(bitEncode n₁ a₁' k)⟩ : Lit (M * n₀ + M * n₁)).eval
              (joinAssign (fun _ => false) α₁) =
              (⟨⟨(rightVar (n₀ := M * n₀) (pigeonVar1 n₁ M p k)).val - M * n₀, by
                have := (pigeonVar1 n₁ M p k).isLt; dsimp only [rightVar]; omega⟩,
                !(bitEncode n₁ a₁' k)⟩ : Lit (M * n₁)).eval α₁ := by
            dsimp only [Lit.eval]
            rw [joinAssign_right]
            congr 1; congr 1; ext; dsimp only [rightVar]; omega
          rw [hle]
    have hcp_app : ∀ c₁ c₂ : Clause (M * n₀ + M * n₁),
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) (c₁ ++ c₂) =
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) c₁ ++
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) c₂ := by
      intro c₁ c₂
      induction c₁ with
      | nil => rfl
      | cons l ls ih =>
          dsimp only [List.cons_append, clausePart1]
          split_ifs <;> simp [ih]
    have hcp_eq : clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) (bphpClause n₀ n₁ M i j a₀ a₁) =
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) ((List.finRange n₁).map fun k =>
          (⟨rightVar (pigeonVar1 n₁ M i k), !(bitEncode n₁ a₁ k)⟩ : Lit (M * n₀ + M * n₁))) ++
        clausePart1 (n₀ := M * n₀) (n₁ := M * n₁) ((List.finRange n₁).map fun k =>
          (⟨rightVar (pigeonVar1 n₁ M j k), !(bitEncode n₁ a₁ k)⟩ : Lit (M * n₀ + M * n₁))) := by
      dsimp only [bphpClause]
      rw [hcp_app, hcp_app, hcp_app, h0f, h0f, List.nil_append, List.nil_append]
    rw [hcp_eq, clause_eval_append_local, h1id, h1id]
  rw [hjoin, eval_lit_map_rightVar, eval_lit_map_rightVar]
  by_cases h1 : decodePigeon1 n₁ M α₁ i ≠ a₁ <;>
    by_cases h2 : decodePigeon1 n₁ M α₁ j ≠ a₁ <;> simp [h1, h2]

/-- **Unsatisfiability of `BPHP_n^M` for `M > 2 ^ (n₀ + n₁)` (`[propext, Quot.sound]`):**
Every Boolean assignment falsifies at least one clause of `bphpCNF n₀ n₁ M`. -/
theorem bphp_unsat {n₀ n₁ M : Nat} (hM : 2 ^ (n₀ + n₁) < M)
    (α : Assignment (M * n₀ + M * n₁)) :
    (bphpCNF n₀ n₁ M).eval α = false := by
  let α₀ : Assignment (M * n₀) := fun v => α (leftVar v)
  let α₁ : Assignment (M * n₁) := fun v => α (rightVar v)
  have hjoin : α = joinAssign α₀ α₁ := by
    funext v
    by_cases hv : v.val < M * n₀
    · have hv_eq : v = leftVar ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv_eq, joinAssign_left]
    · have hv_eq : v = rightVar ⟨v.val - M * n₀, by omega⟩ := Fin.ext (by
        dsimp only [rightVar]; omega)
      rw [hv_eq, joinAssign_right]
  rw [hjoin]
  let φ : Fin M → Fin (2 ^ n₀) × Fin (2 ^ n₁) :=
    fun p => (decodePigeon0 n₀ M α₀ p, decodePigeon1 n₁ M α₁ p)
  have hcard : Fintype.card (Fin (2 ^ n₀) × Fin (2 ^ n₁)) < Fintype.card (Fin M) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.pow_add]
    exact hM
  obtain ⟨p, q, hpq_ne, hpq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have hlt_or : p < q ∨ q < p := lt_or_gt_of_ne hpq_ne
  have hpair : ∃ (e : EdgeIdx M),
      decodePigeon0 n₀ M α₀ e.1.1 = decodePigeon0 n₀ M α₀ e.1.2 ∧
      decodePigeon1 n₁ M α₁ e.1.1 = decodePigeon1 n₁ M α₁ e.1.2 := by
    rcases hlt_or with hlt | hlt
    · exact ⟨⟨(p, q), hlt⟩, congrArg Prod.fst hpq_eq, congrArg Prod.snd hpq_eq⟩
    · exact ⟨⟨(q, p), hlt⟩, (congrArg Prod.fst hpq_eq).symm, (congrArg Prod.snd hpq_eq).symm⟩
  obtain ⟨e, he0, he1⟩ := hpair
  let a₀ := decodePigeon0 n₀ M α₀ e.1.1
  let a₁ := decodePigeon1 n₁ M α₁ e.1.1
  have hmem_spec : (e, a₀, a₁) ∈ bphpClauseSpecs n₀ n₁ M := by
    dsimp only [bphpClauseSpecs]
    rw [List.mem_flatMap]
    refine ⟨e, mem_allEdgesList e, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a₀, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    exact ⟨a₁, List.mem_finRange _, rfl⟩
  have hc_mem : bphpClause n₀ n₁ M e.1.1 e.1.2 a₀ a₁ ∈ bphpCNF n₀ n₁ M :=
    List.mem_map.mpr ⟨(e, a₀, a₁), hmem_spec, rfl⟩
  have hcf : (bphpClause n₀ n₁ M e.1.1 e.1.2 a₀ a₁).eval (joinAssign α₀ α₁) = false := by
    rw [clause_eval_joinAssign, clausePart0_bphpClause_eval, clausePart1_bphpClause_eval]
    simp [a₀, a₁, he0, he1]
  cases hev : (bphpCNF n₀ n₁ M).eval (joinAssign α₀ α₁) with
  | false => rfl
  | true =>
      have hall := (CNF.eval_eq_true_iff _ _).mp hev _ hc_mem
      rw [hcf] at hall
      cases hall

/-! ## Section 2: Reduction to `M`-Vertex Graph Chromatic Separation -/

/-- An `M`-vertex undirected graph represented as a Boolean edge predicate on `EdgeIdx M`. -/
abbrev EdgeGraph (M : Nat) := EdgeIdx M → Bool

/-- Proper `q`-coloring predicate for an `EdgeGraph M`: adjacent vertices receive distinct colors. -/
def IsProperColoring {M q : Nat} (G : EdgeGraph M) (c : Fin M → Fin q) : Prop :=
  ∀ e : EdgeIdx M, G e = true → c e.1.1 ≠ c e.1.2

/-- Complement `Ḡ` of an `EdgeGraph M`: an edge is present iff it is absent in `G`. -/
def compGraph {M : Nat} (G : EdgeGraph M) : EdgeGraph M :=
  fun e => !(G e)

/-- Flatten `EdgeIdx M` into `Fin (M * M)` via `i * M + j`. -/
def edgeToFin {M : Nat} (e : EdgeIdx M) : Fin (M * M) :=
  ⟨e.1.1.val * M + e.1.2.val, by
    have h1 := e.1.1.isLt
    have h2 := e.1.2.isLt
    calc
      e.1.1.val * M + e.1.2.val < e.1.1.val * M + M := Nat.add_lt_add_left h2 _
      _ = (e.1.1.val + 1) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right M h1⟩

/-- Lift an `EdgeGraph M` to `Assignment (M * M)` via `edgeToFin`. -/
def graphToAssign {M : Nat} (G : EdgeGraph M) : Assignment (M * M) :=
  fun v =>
    let i := v.val / M
    let j := v.val % M
    if hij : i < j then
      if hi : i < M then
        if hj : j < M then
          G ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩
        else false
      else false
    else false

/-- `graphToAssign G (edgeToFin e) = G e` for every `e : EdgeIdx M`. -/
theorem graphToAssign_edgeToFin {M : Nat} (G : EdgeGraph M) (e : EdgeIdx M) :
    graphToAssign G (edgeToFin e) = G e := by
  dsimp only [graphToAssign, edgeToFin]
  have h1 := e.1.1.isLt
  have h2 := e.1.2.isLt
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have hdiv : (e.1.1.val * M + e.1.2.val) / M = e.1.1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt h2, Nat.add_zero]
  have hmod : (e.1.1.val * M + e.1.2.val) % M = e.1.2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hij : e.1.1.val < e.1.2.val := e.2
  simp only [hdiv, hmod, hij, h1, h2, ↓reduceDIte]

/-- A `MonotoneRealCircuit (M * M)` separates `(q₀, q₁)`-chromatic graphs if it outputs `≤ 0` on
every graph `G` with `χ(G) ≤ q₀` and `≥ 1` on every graph `G` with `χ(Ḡ) ≤ q₁`. -/
def SeparatesGraphChromatic (M q₀ q₁ : Nat) (C : MonotoneRealCircuit (M * M)) : Prop :=
  C.WellFormed ∧
  (∀ (G : EdgeGraph M), (∃ c : Fin M → Fin q₀, IsProperColoring G c) →
    C.eval (graphToAssign G) ≤ 0) ∧
  (∀ (G : EdgeGraph M), (∃ d : Fin M → Fin q₁, IsProperColoring (compGraph G) d) →
    (1 : ℚ) ≤ C.eval (graphToAssign G))

/-- Projection wire map sending every `bphpCNF` clause `(e, a₀, a₁)` to edge wire `edgeToFin e`. -/
def bphpToGraphWireMap (n₀ n₁ M : Nat) :
    Fin (bphpCNF n₀ n₁ M).length → MRCWire (M * M) :=
  fun idx =>
    let specs := bphpClauseSpecs n₀ n₁ M
    let spec := specs[idx.val]'(by
      have hlen : (bphpCNF n₀ n₁ M).length = (bphpClauseSpecs n₀ n₁ M).length :=
        List.length_map _
      exact hlen ▸ idx.isLt)
    .var (edgeToFin spec.1)

/-- Encode a coloring `c : Fin M → Fin (2 ^ w)` into `Assignment (M * w)`. -/
def encodeColoring0 (n₀ M : Nat) (c : Fin M → Fin (2 ^ n₀)) : Assignment (M * n₀) :=
  fun v => bitEncode n₀ (c ⟨v.val / n₀, by
    have hv := v.isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hv))).mpr hv⟩)
    ⟨v.val % n₀, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by
      have hv := v.isLt; simp [h0] at hv))⟩

/-- Encode a coloring `d : Fin M → Fin (2 ^ n₁)` into `Assignment (M * n₁)`. -/
def encodeColoring1 (n₁ M : Nat) (d : Fin M → Fin (2 ^ n₁)) : Assignment (M * n₁) :=
  encodeColoring0 n₁ M d

private theorem decodePigeon0_encodeColoring0 (n₀ M : Nat) (c : Fin M → Fin (2 ^ n₀))
    (p : Fin M) :
    decodePigeon0 n₀ M (encodeColoring0 n₀ M c) p = c p := by
  dsimp only [decodePigeon0]
  rw [bitDecode_eq_iff]
  intro k
  dsimp only [encodeColoring0, pigeonVar0]
  have hnpos : 0 < n₀ := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hdiv : (p.val * n₀ + k.val) / n₀ = p.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : (p.val * n₀ + k.val) % n₀ = k.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  exact congrArg₂ (bitEncode n₀) (congrArg c (Fin.ext hdiv)) (Fin.ext hmod)

private theorem decodePigeon1_encodeColoring1 (n₁ M : Nat) (d : Fin M → Fin (2 ^ n₁))
    (p : Fin M) :
    decodePigeon1 n₁ M (encodeColoring1 n₁ M d) p = d p :=
  decodePigeon0_encodeColoring0 n₁ M d p

/-- **Hrubeš–Pudlák (2017) Section 3.3 Reduction (`[propext, Quot.sound]`):**
Any monotone real `X₀, X₁`-unsatisfiability certificate `C` for `bphpCNF n₀ n₁ M` projects to a
monotone real circuit `restrictMRC (bphpToGraphWireMap n₀ n₁ M) C` of identical size separating
`χ(G) ≤ 2 ^ n₀` (`≤ 0`) from `χ(Ḡ) ≤ 2 ^ n₁` (`≥ 1`). -/
theorem bphp_unsatCertificate_to_graph_chromatic {n₀ n₁ M : Nat}
    {C : MonotoneRealCircuit (bphpCNF n₀ n₁ M).length}
    (hcert : IsRealUnsatCertificate (bphpCNF n₀ n₁ M) C) :
    let Cg := restrictMRC (bphpToGraphWireMap n₀ n₁ M) C
    Cg.size ≤ C.size ∧ SeparatesGraphChromatic M (2 ^ n₀) (2 ^ n₁) Cg := by
  intro Cg
  have hf : ∀ v, (bphpToGraphWireMap n₀ n₁ M v).valid 0 = true := fun _ => rfl
  dsimp only [IsRealUnsatCertificate] at hcert
  rw [isRealGammaCertificate_iff_vecs] at hcert
  obtain ⟨hwf, h1, h0⟩ := hcert
  refine ⟨Nat.le_of_eq (restrictMRC_size _ _), restrictMRC_wellFormed _ hf hwf, ?_, ?_⟩
  · rintro G ⟨c, hc⟩
    let α₀ := encodeColoring0 n₀ M c
    let ext0 : Assignment (bphpCNF n₀ n₁ M).length := fun idx =>
      let specs := bphpClauseSpecs n₀ n₁ M
      let spec := specs[idx.val]'(by
        have hlen : (bphpCNF n₀ n₁ M).length = (bphpClauseSpecs n₀ n₁ M).length :=
          List.length_map _
        exact hlen ▸ idx.isLt)
      G spec.1
    have hassign : ∀ idx, (bphpToGraphWireMap n₀ n₁ M idx).eval (graphToAssign G) [] =
        boolToRat (ext0 idx) := by
      intro idx
      dsimp only [bphpToGraphWireMap, MRCWire.eval, ext0]
      rw [graphToAssign_edgeToFin]
    rw [restrictMRC_eval _ hf C _ ext0 hassign]
    have hle : ∀ idx, ext0 idx = true → certVec0 (bphpCNF n₀ n₁ M) α₀ idx = true := by
      intro idx hG
      dsimp only [certVec0, bphpCNF]
      rw [List.getElem_map]
      dsimp only [ext0] at hG
      let specs := bphpClauseSpecs n₀ n₁ M
      let spec := specs[idx.val]'(by
        have hlen : (bphpCNF n₀ n₁ M).length = (bphpClauseSpecs n₀ n₁ M).length :=
          List.length_map _
        exact hlen ▸ idx.isLt)
      change (clausePart0 (bphpClause n₀ n₁ M spec.1.1.1 spec.1.1.2 spec.2.1 spec.2.2)).eval α₀ = true
      rw [clausePart0_bphpClause_eval, decide_eq_true_eq]
      simp only [α₀, decodePigeon0_encodeColoring0]
      have hne := hc spec.1 hG
      by_contra hnot
      push Not at hnot
      exact hne (hnot.1.trans hnot.2.symm)
    exact le_trans (C.eval_monotone hle) (h0 α₀ trivial)
  · rintro G ⟨d, hd⟩
    let α₁ := encodeColoring1 n₁ M d
    let ext1 : Assignment (bphpCNF n₀ n₁ M).length := fun idx =>
      let specs := bphpClauseSpecs n₀ n₁ M
      let spec := specs[idx.val]'(by
        have hlen : (bphpCNF n₀ n₁ M).length = (bphpClauseSpecs n₀ n₁ M).length :=
          List.length_map _
        exact hlen ▸ idx.isLt)
      G spec.1
    have hassign : ∀ idx, (bphpToGraphWireMap n₀ n₁ M idx).eval (graphToAssign G) [] =
        boolToRat (ext1 idx) := by
      intro idx
      dsimp only [bphpToGraphWireMap, MRCWire.eval, ext1]
      rw [graphToAssign_edgeToFin]
    rw [restrictMRC_eval _ hf C _ ext1 hassign]
    have hle : ∀ idx, certVec1 (bphpCNF n₀ n₁ M) α₁ idx = true → ext1 idx = true := by
      intro idx hcv
      dsimp only [certVec1, bphpCNF] at hcv
      rw [List.getElem_map] at hcv
      let specs := bphpClauseSpecs n₀ n₁ M
      let spec := specs[idx.val]'(by
        have hlen : (bphpCNF n₀ n₁ M).length = (bphpClauseSpecs n₀ n₁ M).length :=
          List.length_map _
        exact hlen ▸ idx.isLt)
      rw [clausePart1_bphpClause_eval] at hcv
      dsimp only [ext1]
      cases hGe : G spec.1 with
      | true => rfl
      | false =>
          exfalso
          have hcGe : compGraph G spec.1 = true := by simp [compGraph, hGe]
          have hne := hd spec.1 hcGe
          have hfalse : decide (decodePigeon1 n₁ M α₁ spec.1.1.1 ≠ spec.2.2 ∨
              decodePigeon1 n₁ M α₁ spec.1.1.2 ≠ spec.2.2) = false := by
            cases hdec : decide (decodePigeon1 n₁ M α₁ spec.1.1.1 ≠ spec.2.2 ∨
                decodePigeon1 n₁ M α₁ spec.1.1.2 ≠ spec.2.2) with
            | false => rfl
            | true => rw [hdec] at hcv; cases hcv
          rw [decide_eq_false_iff_not] at hfalse
          push Not at hfalse
          simp only [α₁, decodePigeon1_encodeColoring1] at hfalse
          exact hne (hfalse.1.trans hfalse.2.symm)
    exact le_trans (h1 α₁ trivial) (C.eval_monotone hle)

/-! ## Section 3: Spanning-Forest Rank Measure and Closure on `EdgeIdx M` -/

/-- Reachability relation induced by an edge set `S : Finset (EdgeIdx M)` on `Fin M`. -/
def edgeReach {M : Nat} (S : Finset (EdgeIdx M)) : Fin M → Fin M → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e ∈ S, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u))

private theorem edgeReach_refl {M : Nat} (S : Finset (EdgeIdx M)) (u : Fin M) :
    edgeReach S u u :=
  Relation.ReflTransGen.refl

private theorem edgeReach_trans {M : Nat} (S : Finset (EdgeIdx M)) {u v w : Fin M}
    (h1 : edgeReach S u v) (h2 : edgeReach S v w) : edgeReach S u w :=
  Relation.ReflTransGen.trans h1 h2

private theorem edgeReach_symm {M : Nat} (S : Finset (EdgeIdx M)) {u v : Fin M}
    (h : edgeReach S u v) : edgeReach S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, heS, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hstep
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩) ih
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩) ih

private theorem edgeReach_mono {M : Nat} {S₁ S₂ : Finset (EdgeIdx M)} (hsub : S₁ ⊆ S₂)
    {u v : Fin M} (h : edgeReach S₁ u v) : edgeReach S₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      obtain ⟨e, heS, hor⟩ := hstep
      exact Relation.ReflTransGen.tail ih ⟨e, hsub heS, hor⟩

private theorem edgeReach_empty {M : Nat} {u v : Fin M} :
    edgeReach (∅ : Finset (EdgeIdx M)) u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => obtain ⟨_, hmem, _⟩ := hstep; cases hmem
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- Connected component of vertex `u` in `S : Finset (EdgeIdx M)`. -/
noncomputable def graphComp {M : Nat} (S : Finset (EdgeIdx M)) (u : Fin M) : Finset (Fin M) :=
  by
    classical
    exact Finset.univ.filter (fun v => edgeReach S u v)

/-- Set of connected components of `S : Finset (EdgeIdx M)` as a `Finset (Finset (Fin M))`. -/
noncomputable def graphComps {M : Nat} (S : Finset (EdgeIdx M)) : Finset (Finset (Fin M)) :=
  Finset.univ.image (graphComp S)

/-- Spanning-forest rank measure `μ(S) := M - (graphComps S).card` on `Finset (EdgeIdx M)`. -/
noncomputable def graphRank {M : Nat} (S : Finset (EdgeIdx M)) : Nat :=
  M - (graphComps S).card

/-- Closure `cl(S)` containing all edges whose endpoints are already connected in `S`. -/
noncomputable def graphClosure {M : Nat} (S : Finset (EdgeIdx M)) : Finset (EdgeIdx M) :=
  by
    classical
    exact Finset.univ.filter (fun e : EdgeIdx M => edgeReach S e.1.1 e.1.2)

private theorem mem_graphComp_iff {M : Nat} (S : Finset (EdgeIdx M)) (u v : Fin M) :
    v ∈ graphComp S u ↔ edgeReach S u v := by
  classical
  simp [graphComp]

private theorem graphComp_eq_iff {M : Nat} (S : Finset (EdgeIdx M)) (u v : Fin M) :
    graphComp S u = graphComp S v ↔ edgeReach S u v := by
  constructor
  · intro h
    have hv : v ∈ graphComp S v := (mem_graphComp_iff S v v).mpr (edgeReach_refl S v)
    rw [← h] at hv
    exact (mem_graphComp_iff S u v).mp hv
  · intro h
    ext w
    rw [mem_graphComp_iff, mem_graphComp_iff]
    exact ⟨fun hw => edgeReach_trans S (edgeReach_symm S h) hw,
           fun hw => edgeReach_trans S h hw⟩

private theorem graphComps_nonempty_mem {M : Nat} (S : Finset (EdgeIdx M))
    {C : Finset (Fin M)} (hC : C ∈ graphComps S) : C.Nonempty := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
  exact ⟨u, (mem_graphComp_iff S u u).mpr (edgeReach_refl S u)⟩

private theorem graphComps_disjoint {M : Nat} (S : Finset (EdgeIdx M))
    {C₁ C₂ : Finset (Fin M)} (h1 : C₁ ∈ graphComps S) (h2 : C₂ ∈ graphComps S)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [mem_graphComp_iff] at hw1 hw2
  exact hne ((graphComp_eq_iff S u v).mpr (edgeReach_trans S hw1 (edgeReach_symm S hw2)))

private theorem graphComps_sum_card {M : Nat} (S : Finset (EdgeIdx M)) :
    (∑ C ∈ graphComps S, C.card) = M := by
  have huniv : (Finset.univ : Finset (Fin M)) = (graphComps S).biUnion id := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨graphComp S u, Finset.mem_image_of_mem _ (Finset.mem_univ u),
      (mem_graphComp_iff S u u).mpr (edgeReach_refl S u)⟩
  calc
    (∑ C ∈ graphComps S, C.card) = ((graphComps S).biUnion (fun C => C)).card := by
        rw [Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => graphComps_disjoint S h1 h2 hne)]
    _ = ((graphComps S).biUnion id).card := rfl
    _ = (Finset.univ : Finset (Fin M)).card := congrArg Finset.card huniv.symm
    _ = M := Finset.card_fin M

private theorem graphComps_card_le (M : Nat) (S : Finset (EdgeIdx M)) :
    (graphComps S).card ≤ M := by
  calc
    (graphComps S).card = ∑ _ ∈ graphComps S, 1 := by simp
    _ ≤ ∑ C ∈ graphComps S, C.card := Finset.sum_le_sum fun C hC =>
        Finset.card_pos.mpr (graphComps_nonempty_mem S hC)
    _ = M := graphComps_sum_card S

/-- `graphRank ∅ = 0`. -/
theorem graphRank_empty (M : Nat) : graphRank (∅ : Finset (EdgeIdx M)) = 0 := by
  dsimp only [graphRank, graphComps]
  have hinj : Set.InjOn (graphComp (∅ : Finset (EdgeIdx M))) (Finset.univ : Finset (Fin M)) := by
    intro u _ v _ huv
    have hr := (graphComp_eq_iff (∅ : Finset (EdgeIdx M)) u v).mp huv
    exact edgeReach_empty.mp hr
  rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

/-- `graphRank` is monotone with respect to subset inclusion. -/
theorem graphRank_mono {M : Nat} {S₁ S₂ : Finset (EdgeIdx M)} (hsub : S₁ ⊆ S₂) :
    graphRank S₁ ≤ graphRank S₂ := by
  classical
  dsimp only [graphRank]
  let f : Finset (Fin M) → Finset (Fin M) := fun C =>
    if h : ∃ u : Fin M, graphComp S₁ u = C then graphComp S₂ h.choose else ∅
  have himg : graphComps S₂ ⊆ (graphComps S₁).image f := by
    intro C₂ hC₂
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC₂
    have hmem1 : graphComp S₁ v ∈ graphComps S₁ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ v)
    refine Finset.mem_image.mpr ⟨graphComp S₁ v, hmem1, ?_⟩
    have hex : ∃ u : Fin M, graphComp S₁ u = graphComp S₁ v := ⟨v, rfl⟩
    dsimp only [f]
    simp only [hex, ↓reduceDIte]
    have hr1 : edgeReach S₁ hex.choose v := (graphComp_eq_iff S₁ _ _).mp hex.choose_spec
    exact (graphComp_eq_iff S₂ _ _).mpr (edgeReach_mono hsub hr1)
  have hcards : (graphComps S₂).card ≤ (graphComps S₁).card :=
    le_trans (Finset.card_le_card himg) Finset.card_image_le
  omega

/-- Adding a single edge `e` increases `graphRank` by at most `1`. -/
theorem graphRank_insert_le {M : Nat} (e : EdgeIdx M) (S : Finset (EdgeIdx M)) :
    graphRank (insert e S) ≤ graphRank S + 1 := by
  classical
  dsimp only [graphRank]
  have h1le : (graphComps S).card ≤ (graphComps (insert e S)).card + 1 := by
    let g : Finset (Fin M) → Finset (Fin M) := fun C =>
      if C = graphComp S e.1.2 then graphComp S e.1.1 else C
    let hmap : Finset (Fin M) → Finset (Fin M) := fun C₂ =>
      if h : ∃ u : Fin M, graphComp (insert e S) u = C₂ then
        if C₂ = graphComp (insert e S) e.1.1 then graphComp S e.1.1
        else graphComp S h.choose
      else ∅
    have himg : (graphComps S).image g ⊆ (graphComps (insert e S)).image hmap := by
      intro C₁ hC₁
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC₀
      by_cases hw : graphComp S w = graphComp S e.1.2
      · dsimp only [g]; simp only [hw, ↓reduceIte]
        refine Finset.mem_image.mpr
          ⟨graphComp (insert e S) e.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ e.1.1), ?_⟩
        have hex : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) e.1.1 :=
          ⟨e.1.1, rfl⟩
        dsimp only [hmap]
        simp only [hex, ↓reduceDIte, ↓reduceIte]
      · dsimp only [g]; simp only [hw, ↓reduceIte]
        by_cases hw1 : graphComp S w = graphComp S e.1.1
        · rw [hw1]
          refine Finset.mem_image.mpr
            ⟨graphComp (insert e S) e.1.1, Finset.mem_image_of_mem _ (Finset.mem_univ e.1.1), ?_⟩
          have hex : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) e.1.1 :=
            ⟨e.1.1, rfl⟩
          dsimp only [hmap]
          simp only [hex, ↓reduceDIte, ↓reduceIte]
        · refine Finset.mem_image.mpr
            ⟨graphComp (insert e S) w, Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
          have hex : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) w := ⟨w, rfl⟩
          dsimp only [hmap]
          simp only [hex, ↓reduceDIte]
          have hreach : edgeReach (insert e S) hex.choose w :=
            (graphComp_eq_iff (insert e S) _ _).mp hex.choose_spec
          have hno_step : ∀ {a b : Fin M}, edgeReach (insert e S) a b →
              ¬ edgeReach S a e.1.1 → ¬ edgeReach S a e.1.2 → edgeReach S a b := by
            intro a b hr ha1 ha2
            induction hr with
            | refl => exact edgeReach_refl S a
            | @tail b c h_ab h_bc ih =>
                have ih' := ih
                obtain ⟨e', he', hor⟩ := h_bc
                rcases Finset.mem_insert.mp he' with rfl | heS
                · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact False.elim (ha1 ih')
                  · exact False.elim (ha2 ih')
                · exact edgeReach_trans S ih' (Relation.ReflTransGen.single ⟨e', heS, hor⟩)
          have hnw1 : ¬ edgeReach S w e.1.1 :=
            fun h => hw1 ((graphComp_eq_iff S w e.1.1).mpr h)
          have hnw2 : ¬ edgeReach S w e.1.2 :=
            fun h => hw ((graphComp_eq_iff S w e.1.2).mpr h)
          have hS_hw : edgeReach S w hex.choose :=
            hno_step (edgeReach_symm _ hreach) hnw1 hnw2
          have hne_comp : graphComp (insert e S) w ≠ graphComp (insert e S) e.1.1 := by
            intro heq
            have hrw1 : edgeReach (insert e S) w e.1.1 := (graphComp_eq_iff _ _ _).mp heq
            exact hnw1 (hno_step hrw1 hnw1 hnw2)
          simp only [hne_comp, ↓reduceIte]
          exact (graphComp_eq_iff S _ _).mpr (edgeReach_symm S hS_hw)
    have hmem2 : graphComp S e.1.2 ∈ graphComps S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e.1.2)
    have hsub_erase : (graphComps S).erase (graphComp S e.1.2) ⊆ (graphComps S).image g := by
      intro C hC
      obtain ⟨hne, hCmem⟩ := Finset.mem_erase.mp hC
      refine Finset.mem_image.mpr ⟨C, hCmem, ?_⟩
      dsimp only [g]; simp only [hne, ↓reduceIte]
    calc
      (graphComps S).card = ((graphComps S).erase (graphComp S e.1.2)).card + 1 :=
        (Finset.card_erase_add_one hmem2).symm
      _ ≤ ((graphComps S).image g).card + 1 := Nat.add_le_add_right (Finset.card_le_card hsub_erase) 1
      _ ≤ ((graphComps (insert e S)).image hmap).card + 1 :=
          Nat.add_le_add_right (Finset.card_le_card himg) 1
      _ ≤ (graphComps (insert e S)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hle_M := graphComps_card_le M (insert e S)
  omega

/-- Adding an edge `e ∉ graphClosure S` strictly increases `graphRank`:
`graphRank (insert e S) = graphRank S + 1`. -/
theorem graphRank_insert_of_not_mem_closure {M : Nat} {e : EdgeIdx M} {S : Finset (EdgeIdx M)}
    (hne : e ∉ graphClosure S) :
    graphRank (insert e S) = graphRank S + 1 := by
  classical
  have hnot_reach : ¬ edgeReach S e.1.1 e.1.2 := by
    intro hr
    exact hne (by simp [graphClosure, hr])
  have hne_comp : graphComp S e.1.1 ≠ graphComp S e.1.2 :=
    fun heq => hnot_reach ((graphComp_eq_iff S _ _).mp heq)
  dsimp only [graphRank]
  have hsub : (graphComps (insert e S)).card + 1 ≤ (graphComps S).card := by
    let g : Finset (Fin M) → Finset (Fin M) := fun C =>
      if h : ∃ u : Fin M, graphComp (insert e S) u = C then
        if C = graphComp (insert e S) e.1.1 then graphComp S e.1.1
        else graphComp S h.choose
      else ∅
    have himg : (graphComps (insert e S)).image g ⊆ (graphComps S).erase (graphComp S e.1.2) := by
      intro C₁ hC₁
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC₂
      have hex : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) w := ⟨w, rfl⟩
      dsimp only [g]; simp only [hex, ↓reduceDIte]
      by_cases hw : graphComp (insert e S) w = graphComp (insert e S) e.1.1
      · simp only [hw, ↓reduceIte]
        exact Finset.mem_erase.mpr ⟨hne_comp, Finset.mem_image_of_mem _ (Finset.mem_univ e.1.1)⟩
      · simp only [hw, ↓reduceIte]
        have hno_step : ∀ {a b : Fin M}, edgeReach (insert e S) a b →
            ¬ edgeReach S a e.1.1 → ¬ edgeReach S a e.1.2 → edgeReach S a b := by
          intro a b hr ha1 ha2
          induction hr with
          | refl => exact edgeReach_refl S a
          | @tail b c h_ab h_bc ih =>
              obtain ⟨e', he', hor⟩ := h_bc
              rcases Finset.mem_insert.mp he' with rfl | heS
              · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact False.elim (ha1 ih)
                · exact False.elim (ha2 ih)
              · exact edgeReach_trans S ih (Relation.ReflTransGen.single ⟨e', heS, hor⟩)
        have hnw1 : ¬ edgeReach S w e.1.1 :=
          fun h => hw ((graphComp_eq_iff _ _ _).mpr (edgeReach_mono (Finset.subset_insert _ _) h))
        have hnw2 : ¬ edgeReach S w e.1.2 := by
          intro h
          apply hw
          rw [graphComp_eq_iff]
          exact edgeReach_trans _ (edgeReach_mono (Finset.subset_insert _ _) h)
            (Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self _ _, Or.inr ⟨rfl, rfl⟩⟩)
        have hreach : edgeReach (insert e S) hex.choose w :=
          (graphComp_eq_iff (insert e S) _ _).mp hex.choose_spec
        have hS_hw : edgeReach S w hex.choose := hno_step (edgeReach_symm _ hreach) hnw1 hnw2
        have hne2 : graphComp S hex.choose ≠ graphComp S e.1.2 := by
          intro heq
          have hr2 := (graphComp_eq_iff S _ _).mp heq
          exact hnw2 (edgeReach_trans S hS_hw hr2)
        exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hinj : Set.InjOn g (graphComps (insert e S)) := by
      intro C₁ h1 C₂ h2 heq
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hx1 : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) w₁ := ⟨w₁, rfl⟩
      have hx2 : ∃ u : Fin M, graphComp (insert e S) u = graphComp (insert e S) w₂ := ⟨w₂, rfl⟩
      dsimp only [g] at heq
      simp only [hx1, hx2, ↓reduceDIte] at heq
      by_cases hw1 : graphComp (insert e S) w₁ = graphComp (insert e S) e.1.1 <;>
        by_cases hw2 : graphComp (insert e S) w₂ = graphComp (insert e S) e.1.1
      · exact hw1.trans hw2.symm
      · simp only [hw1, hw2, ↓reduceIte] at heq
        exfalso
        have hS12 : edgeReach S e.1.1 hx2.choose := (graphComp_eq_iff S _ _).mp heq
        have h12 : edgeReach (insert e S) e.1.1 w₂ :=
          edgeReach_trans _ (edgeReach_mono (Finset.subset_insert _ _) hS12)
            ((graphComp_eq_iff (insert e S) _ _).mp hx2.choose_spec)
        exact hw2 ((graphComp_eq_iff (insert e S) _ _).mpr (edgeReach_symm _ h12))
      · simp only [hw1, hw2, ↓reduceIte] at heq
        exfalso
        have hS12 : edgeReach S hx1.choose e.1.1 := (graphComp_eq_iff S _ _).mp heq
        have h12 : edgeReach (insert e S) w₁ e.1.1 :=
          edgeReach_trans _
            (edgeReach_symm _ ((graphComp_eq_iff (insert e S) _ _).mp hx1.choose_spec))
            (edgeReach_mono (Finset.subset_insert _ _) hS12)
        exact hw1 ((graphComp_eq_iff (insert e S) _ _).mpr h12)
      · simp only [hw1, hw2, ↓reduceIte] at heq
        have hS : edgeReach S hx1.choose hx2.choose := (graphComp_eq_iff S _ _).mp heq
        have hr1 : edgeReach (insert e S) w₁ hx1.choose :=
          edgeReach_symm _ ((graphComp_eq_iff (insert e S) _ _).mp hx1.choose_spec)
        have hr2 : edgeReach (insert e S) hx2.choose w₂ :=
          (graphComp_eq_iff (insert e S) _ _).mp hx2.choose_spec
        exact (graphComp_eq_iff (insert e S) _ _).mpr
          (edgeReach_trans _ hr1 (edgeReach_trans _ (edgeReach_mono (Finset.subset_insert _ _) hS) hr2))
    have hmem2 : graphComp S e.1.2 ∈ graphComps S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ e.1.2)
    have hcard_le_sub : (graphComps (insert e S)).card ≤ (graphComps S).card - 1 := by
      calc
        (graphComps (insert e S)).card = ((graphComps (insert e S)).image g).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((graphComps S).erase (graphComp S e.1.2)).card := Finset.card_le_card himg
        _ = (graphComps S).card - 1 := Finset.card_erase_of_mem hmem2
    have hpos : 0 < (graphComps S).card := Finset.card_pos.mpr ⟨_, hmem2⟩
    have := hcard_le_sub
    omega
  have hle_ins := graphRank_insert_le e S
  dsimp only [graphRank] at hle_ins
  have hle_M := graphComps_card_le M S
  have hle_M2 := graphComps_card_le M (insert e S)
  omega

/-- `graphClosure S` contains `S` and preserves reachability (`edgeReach (graphClosure S) = edgeReach S`). -/
theorem subset_graphClosure {M : Nat} (S : Finset (EdgeIdx M)) : S ⊆ graphClosure S := by
  classical
  intro e heS
  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩

private theorem edgeReach_graphClosure {M : Nat} (S : Finset (EdgeIdx M)) (u v : Fin M) :
    edgeReach (graphClosure S) u v ↔ edgeReach S u v := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact edgeReach_refl S u
    | @tail b c _ h_bc ih =>
        obtain ⟨e, he, hor⟩ := h_bc
        simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact edgeReach_trans S ih he
        · exact edgeReach_trans S ih (edgeReach_symm S he)
  · exact edgeReach_mono (subset_graphClosure S)

/-- `graphClosure` is idempotent: `graphClosure (graphClosure S) = graphClosure S`. -/
theorem graphClosure_idem {M : Nat} (S : Finset (EdgeIdx M)) :
    graphClosure (graphClosure S) = graphClosure S := by
  classical
  ext e
  rw [graphClosure, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [graphClosure, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact edgeReach_graphClosure S e.1.1 e.1.2

/-- `graphClosure` is monotone with respect to subset inclusion. -/
theorem graphClosure_mono {M : Nat} {S₁ S₂ : Finset (EdgeIdx M)} (hsub : S₁ ⊆ S₂) :
    graphClosure S₁ ⊆ graphClosure S₂ := by
  classical
  intro e he
  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact edgeReach_mono hsub he

/-- `graphClosure` preserves `graphRank`: `graphRank (graphClosure S) = graphRank S`. -/
theorem graphRank_closure {M : Nat} (S : Finset (EdgeIdx M)) :
    graphRank (graphClosure S) = graphRank S := by
  dsimp only [graphRank, graphComps]
  have hcomp_eq : ∀ u, graphComp (graphClosure S) u = graphComp S u := by
    intro u
    ext v
    rw [mem_graphComp_iff, mem_graphComp_iff]
    exact edgeReach_graphClosure S u v
  have himg : Finset.univ.image (graphComp (graphClosure S)) = Finset.univ.image (graphComp S) := by
    ext C
    simp [hcomp_eq]
  rw [himg]

private theorem sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → Nat) :
    (∑ x ∈ s, (f x) ^ 2) ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsq : (f a + ∑ x ∈ s, f x) ^ 2 =
          (f a) ^ 2 + 2 * f a * (∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
      omega

/-- Every edge set `S` has closure size bounded by `(graphRank S) ^ 2`:
`(graphClosure S).card ≤ (graphRank S) ^ 2`. -/
theorem card_graphClosure_le_sq {M : Nat} (S : Finset (EdgeIdx M)) :
    (graphClosure S).card ≤ (graphRank S) ^ 2 := by
  classical
  let compEdges : Finset (Fin M) → Finset (EdgeIdx M) := fun C =>
    (graphClosure S).filter (fun e => e.1.1 ∈ C)
  have hpart : graphClosure S ⊆ (graphComps S).biUnion compEdges := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨graphComp S e.1.1,
      Finset.mem_image_of_mem _ (Finset.mem_univ e.1.1), ?_⟩
    exact Finset.mem_filter.mpr ⟨he, (mem_graphComp_iff S _ _).mpr (edgeReach_refl S _)⟩
  have hcomp_le : ∀ C ∈ graphComps S, (compEdges C).card ≤ (C.card - 1) ^ 2 := by
    intro C hC
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    let fwd : EdgeIdx M → Fin M × Fin M := fun e => (e.1.1, e.1.2)
    let rev : EdgeIdx M → Fin M × Fin M := fun e => (e.1.2, e.1.1)
    have hfwd_mem : ∀ e ∈ compEdges (graphComp S u), fwd e ∈ (graphComp S u).offDiag := by
      intro e he
      obtain ⟨hecl, he1⟩ := Finset.mem_filter.mp he
      simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hecl
      rw [mem_graphComp_iff] at he1
      have he2 : e.1.2 ∈ graphComp S u := (mem_graphComp_iff S u _).mpr (edgeReach_trans S he1 hecl)
      have he1' : e.1.1 ∈ graphComp S u := (mem_graphComp_iff S u _).mpr he1
      exact Finset.mem_offDiag.mpr ⟨he1', he2, ne_of_lt e.2⟩
    have hrev_mem : ∀ e ∈ compEdges (graphComp S u), rev e ∈ (graphComp S u).offDiag := by
      intro e he
      obtain ⟨hecl, he1⟩ := Finset.mem_filter.mp he
      simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hecl
      rw [mem_graphComp_iff] at he1
      have he2 : e.1.2 ∈ graphComp S u := (mem_graphComp_iff S u _).mpr (edgeReach_trans S he1 hecl)
      have he1' : e.1.1 ∈ graphComp S u := (mem_graphComp_iff S u _).mpr he1
      exact Finset.mem_offDiag.mpr ⟨he2, he1', (ne_of_lt e.2).symm⟩
    have hdisj : Disjoint ((compEdges (graphComp S u)).image fwd)
        ((compEdges (graphComp S u)).image rev) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hp2
      have h1 : e₁.1.1 < e₁.1.2 := e₁.2
      have h2 : e₂.1.1 < e₂.1.2 := e₂.2
      have ha : e₁.1.1 = e₂.1.2 := congrArg Prod.fst heq.symm
      have hb : e₁.1.2 = e₂.1.1 := congrArg Prod.snd heq.symm
      omega
    have hfwd_inj : Set.InjOn fwd (compEdges (graphComp S u)) := fun e₁ _ e₂ _ h =>
      Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hrev_inj : Set.InjOn rev (compEdges (graphComp S u)) := fun e₁ _ e₂ _ h =>
      Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hunion_sub : (compEdges (graphComp S u)).image fwd ∪
        (compEdges (graphComp S u)).image rev ⊆ (graphComp S u).offDiag :=
      Finset.union_subset (fun p hp => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; exact hfwd_mem e he)
        (fun p hp => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp; exact hrev_mem e he)
    have h2card : 2 * (compEdges (graphComp S u)).card ≤ (graphComp S u).offDiag.card := by
      have hcard_union := Finset.card_union_of_disjoint hdisj
      rw [Finset.card_image_of_injOn hfwd_inj, Finset.card_image_of_injOn hrev_inj] at hcard_union
      have hle := Finset.card_le_card hunion_sub
      omega
    rw [Finset.offDiag_card] at h2card
    set k := (graphComp S u).card
    have hsq_le : k * k - k ≤ 2 * (k - 1) ^ 2 := by
      rcases k with _ | k'
      · simp
      · rcases k' with _ | k''
        · simp
        · have h1 : k'' + 2 ≤ 2 * (k'' + 1) := by omega
          have hpos : (k'' + 1) * (k'' + 2) ≤ 2 * (k'' + 1) * (k'' + 1) := by
            calc
              (k'' + 1) * (k'' + 2) ≤ (k'' + 1) * (2 * (k'' + 1)) := Nat.mul_le_mul_left _ h1
              _ = 2 * (k'' + 1) * (k'' + 1) := by ring
          have hkk : (k'' + 2) * (k'' + 2) - (k'' + 2) = (k'' + 1) * (k'' + 2) := by
            have heq : (k'' + 2) * (k'' + 2) = (k'' + 1) * (k'' + 2) + (k'' + 2) := by ring
            omega
          rw [hkk, Nat.add_sub_cancel]
          calc
            (k'' + 1) * (k'' + 2) ≤ 2 * (k'' + 1) * (k'' + 1) := hpos
            _ = 2 * (k'' + 1) ^ 2 := by ring
    omega
  have hsum_minus : (∑ C ∈ graphComps S, (C.card - 1)) = graphRank S := by
    have hpos : ∀ C ∈ graphComps S, 1 ≤ C.card := fun C hC =>
      Finset.card_pos.mpr (graphComps_nonempty_mem S hC)
    have hadd : (∑ C ∈ graphComps S, (C.card - 1)) + (graphComps S).card =
        ∑ C ∈ graphComps S, C.card := by
      calc
        (∑ C ∈ graphComps S, (C.card - 1)) + (graphComps S).card
            = (∑ C ∈ graphComps S, (C.card - 1)) + (∑ _ ∈ graphComps S, 1) := by simp
        _ = ∑ C ∈ graphComps S, ((C.card - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ C ∈ graphComps S, C.card := Finset.sum_congr rfl fun C hC =>
            Nat.sub_add_cancel (hpos C hC)
    rw [graphComps_sum_card S] at hadd
    dsimp only [graphRank]
    omega
  calc
    (graphClosure S).card ≤ ((graphComps S).biUnion compEdges).card := Finset.card_le_card hpart
    _ ≤ ∑ C ∈ graphComps S, (compEdges C).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ graphComps S, (C.card - 1) ^ 2 := Finset.sum_le_sum hcomp_le
    _ ≤ (∑ C ∈ graphComps S, (C.card - 1)) ^ 2 := sum_sq_le_sq_sum (graphComps S) _
    _ = (graphRank S) ^ 2 := by rw [hsum_minus]

/-- Monochromatic graph `G_f` induced by coloring `f : Fin M → Fin q`: `(i, j) ∈ G_f ↔ f i = f j`. -/
def colorMonoEdges {M q : Nat} (f : Fin M → Fin q) : Finset (EdgeIdx M) :=
  by
    classical
    exact Finset.univ.filter (fun e : EdgeIdx M => f e.1.1 = f e.1.2)

/-- Boolean `EdgeGraph M` corresponding to `colorMonoEdges f`. -/
def colorMonoGraph {M q : Nat} (f : Fin M → Fin q) : EdgeGraph M :=
  fun e => decide (f e.1.1 = f e.1.2)

/-- `compGraph (colorMonoGraph f)` has `f` as a proper `q`-coloring (`χ(Ḡ_f) ≤ q`). -/
theorem isProperColoring_comp_colorMonoGraph {M q : Nat} (f : Fin M → Fin q) :
    IsProperColoring (compGraph (colorMonoGraph f)) f := by
  intro e he
  dsimp only [compGraph, colorMonoGraph] at he
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at he
  exact he

/-- `colorMonoGraph (compGraph ...)` is proper-colored by `f` on `Ḡ_f`: in `compGraph (colorMonoGraph f)`,
`compGraph (compGraph (colorMonoGraph f)) = colorMonoGraph f` has `χ(Ḡ) ≤ q`. -/
theorem compGraph_involutive {M : Nat} (G : EdgeGraph M) :
    compGraph (compGraph G) = G := by
  funext e
  dsimp only [compGraph]
  exact Bool.not_not (G e)

private theorem colorMonoEdges_constant_on_reach {M q : Nat} (f : Fin M → Fin q)
    (S : Finset (EdgeIdx M)) (hS : S ⊆ colorMonoEdges f)
    {u v : Fin M} (h : edgeReach S u v) : f u = f v := by
  classical
  induction h with
  | refl => rfl
  | @tail b c _ h_bc ih =>
      obtain ⟨e, heS, hor⟩ := h_bc
      have he := hS heS
      simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans he
      · exact ih.trans he.symm

/-- Number of `q`-colorings `f : Fin M → Fin q` whose monochromatic edge set `colorMonoEdges f`
contains `S` is at most `q ^ (M - graphRank S)` (`= q ^ (graphComps S).card`). -/
theorem card_colorings_containing_le {M q : Nat} (S : Finset (EdgeIdx M)) :
    let F := @Finset.univ (Fin M → Fin q) _
    (F.filter (fun f => S ⊆ colorMonoEdges f)).card ≤ q ^ (M - graphRank S) := by
  classical
  intro F
  by_cases hM0 : M = 0
  · subst hM0
    have hcard0 : (F.filter (fun f => S ⊆ colorMonoEdges f)).card ≤ 1 := by
      calc
        (F.filter (fun f => S ⊆ colorMonoEdges f)).card ≤ F.card := Finset.card_filter_le _ _
        _ = 1 := by simp [F, Finset.card_univ, Fintype.card_fun]
    have hpow : q ^ (0 - graphRank S) = 1 := by simp
    rw [hpow]
    exact hcard0
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hdiff : M - graphRank S = (graphComps S).card := by
    dsimp only [graphRank]
    have hle := graphComps_card_le M S
    omega
  rw [hdiff]
  let rep : Finset (Fin M) → Fin M := fun C =>
    if h : C.Nonempty then h.choose else ⟨0, hMpos⟩
  have hrep_mem : ∀ C ∈ graphComps S, rep C ∈ C := by
    intro C hC
    have hne := graphComps_nonempty_mem S hC
    dsimp only [rep]; simp only [hne, ↓reduceDIte]
    exact hne.choose_spec
  let mapFn : (Fin M → Fin q) → (↥(graphComps S) → Fin q) :=
    fun f C => f (rep C.1)
  have hinj : Set.InjOn mapFn (F.filter (fun f => S ⊆ colorMonoEdges f)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hS1 : S ⊆ colorMonoEdges f₁ := (Finset.mem_filter.mp hf₁).2
    have hS2 : S ⊆ colorMonoEdges f₂ := (Finset.mem_filter.mp hf₂).2
    funext v
    let C := graphComp S v
    have hCmem : C ∈ graphComps S := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hvC : v ∈ C := (mem_graphComp_iff S v v).mpr (edgeReach_refl S v)
    have hrC : rep C ∈ C := hrep_mem C hCmem
    have hr_reach : edgeReach S v (rep C) := (mem_graphComp_iff S v (rep C)).mp hrC
    have h1 : f₁ v = f₁ (rep C) := colorMonoEdges_constant_on_reach f₁ S hS1 hr_reach
    have h2 : f₂ v = f₂ (rep C) := colorMonoEdges_constant_on_reach f₂ S hS2 hr_reach
    have h3 : f₁ (rep C) = f₂ (rep C) := congrFun heq ⟨C, hCmem⟩
    exact h1.trans (h3.trans h2.symm)
  calc
    (F.filter (fun f => S ⊆ colorMonoEdges f)).card
        ≤ (Finset.univ : Finset (↥(graphComps S) → Fin q)).card :=
          Finset.card_le_card_of_injOn mapFn (fun _ _ => Finset.mem_univ _) hinj
    _ = q ^ (graphComps S).card := by
        simp [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

/-! ## Section 4: Jukna–Hrubeš–Pudlák Monotone Real Circuit Lower Bound (`2 ^ Ω(q ^ (1/7))`) -/

open PNP.PudlakCuttingPlanesLowerBound (evalMax evalMax_empty evalMax_insert le_evalMax_base
  le_evalMax_of_mem evalMax_le_iff)

private theorem evalMax_eq_base_or_mem {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ)
    (F : Finset α) :
    evalMax base w F = base ∨ ∃ a ∈ F, base ≤ w a ∧ evalMax base w F = w a := by
  induction F using Finset.induction with
  | empty => left; exact evalMax_empty base w
  | @insert a s ha ih =>
      rw [evalMax_insert base w ha]
      rcases le_total (w a) (evalMax base w s) with hle | hge
      · rw [max_eq_right hle]
        rcases ih with hbase | ⟨b, hb, hbw, hbe⟩
        · left; exact hbase
        · right; exact ⟨b, Finset.mem_insert_of_mem hb, hbw, hbe⟩
      · rw [max_eq_left hge]
        right
        exact ⟨a, Finset.mem_insert_self a s, le_trans (le_evalMax_base base w s) hge, rfl⟩

private theorem evalMax_mono_subset {α : Type*} [DecidableEq α] (base : ℚ) (w : α → ℚ)
    {F₁ F₂ : Finset α} (hsub : F₁ ⊆ F₂) :
    evalMax base w F₁ ≤ evalMax base w F₂ := by
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base base w F₂, fun a ha => le_evalMax_of_mem base w (hsub ha)⟩

private theorem evalMax_congr_weights {α : Type*} [DecidableEq α] (base : ℚ) (w₁ w₂ : α → ℚ)
    (F : Finset α) (hw : ∀ a ∈ F, w₁ a = w₂ a) :
    evalMax base w₁ F = evalMax base w₂ F := by
  induction F using Finset.induction with
  | empty => simp [evalMax_empty]
  | @insert a s ha ih =>
      rw [evalMax_insert base w₁ ha, evalMax_insert base w₂ ha,
        hw a (Finset.mem_insert_self _ _),
        ih (fun b hb => hw b (Finset.mem_insert_of_mem hb))]

/-- Weighted graph approximator over `EdgeIdx M`: evaluates `max` over closed edge subgraphs
contained in `colorMonoEdges f` (`evalMono`) or in `compColorEdges f` (`evalComp`). -/
structure GraphApprox (M : Nat) where
  -- Constant baseline value evaluated when no supporting subgraph fires.
  base : ℚ
  -- Finite collection of `graphClosure`-closed edge sets of bounded rank.
  supp : Finset (Finset (EdgeIdx M))
  -- Rational threshold/output weight assigned to each supporting subgraph.
  weight : Finset (EdgeIdx M) → ℚ

/-- Edge set of the complement graph `Ḡ_f` for `f : Fin M → Fin q`. -/
def compColorEdges {M q : Nat} (f : Fin M → Fin q) : Finset (EdgeIdx M) :=
  Finset.univ.filter (fun e : EdgeIdx M => f e.1.1 ≠ f e.1.2)

/-- Evaluate `Φ : GraphApprox M` on the monochromatic graph `G_f` (`colorMonoEdges f`). -/
noncomputable def GraphApprox.evalMono {M q : Nat} (Φ : GraphApprox M)
    (f : Fin M → Fin q) : ℚ :=
  evalMax Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ colorMonoEdges f))

/-- Evaluate `Φ : GraphApprox M` on the complement graph `Ḡ_f` (`compColorEdges f`). -/
noncomputable def GraphApprox.evalComp {M q : Nat} (Φ : GraphApprox M)
    (f : Fin M → Fin q) : ℚ :=
  evalMax Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ compColorEdges f))

/-- Branching-tree size bound `treeSize r d` (`1 + r^2 + ... + r^{2d}`). -/
def treeSize (r : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => 1 + r ^ 2 * treeSize r d

/-- Tight upper bound `treeSize r d ≤ 2 * r ^ (2 * d) - 1` whenever `2 ≤ r`. -/
theorem treeSize_le_pred {r d : Nat} (hr : 2 ≤ r) : treeSize r d ≤ 2 * r ^ (2 * d) - 1 := by
  induction d with
  | zero => simp [treeSize]
  | succ d ih =>
      dsimp only [treeSize]
      have hpow_ge : 1 ≤ r ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
      have hsq_ge : 4 ≤ r ^ 2 := by
        calc
          4 = 2 * 2 := by decide
          _ ≤ r * r := Nat.mul_le_mul hr hr
          _ = r ^ 2 := by ring
      have hexp : r ^ (2 * (d + 1)) = r ^ 2 * r ^ (2 * d) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (r ^ (2 * d))]
      rw [hexp]
      have h1 : 1 + r ^ 2 * treeSize r d ≤ 1 + r ^ 2 * (2 * r ^ (2 * d) - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) 1
      have h2 : r ^ 2 * (2 * r ^ (2 * d) - 1) = 2 * (r ^ 2 * r ^ (2 * d)) - r ^ 2 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        ring_nf
      have h3 : r ^ 2 ≤ 2 * (r ^ 2 * r ^ (2 * d)) := by
        calc
          r ^ 2 = 1 * r ^ 2 := by ring
          _ ≤ (2 * r ^ (2 * d)) * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (r ^ 2 * r ^ (2 * d)) := by ring
      rw [h2] at h1
      omega

/-- Upper bound `treeSize r d ≤ 2 * r ^ (2 * d)` whenever `2 ≤ r`. -/
theorem treeSize_le {r d : Nat} (hr : 2 ≤ r) : treeSize r d ≤ 2 * r ^ (2 * d) :=
  Nat.le_trans (treeSize_le_pred hr) (Nat.sub_le _ _)

private theorem one_le_treeSize (r d : Nat) : 1 ≤ treeSize r d := by
  cases d <;> simp [treeSize]

private theorem graphClosure_empty (M : Nat) :
    graphClosure (∅ : Finset (EdgeIdx M)) = ∅ := by
  classical
  ext e
  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro h
  have heq : ∀ u v : Fin M, edgeReach (∅ : Finset (EdgeIdx M)) u v → u = v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | tail _ hstep _ =>
        obtain ⟨e', he', _⟩ := hstep
        simp at he'
  exact Nat.ne_of_lt e.2 (congrArg Fin.val (heq e.1.1 e.1.2 h))

private theorem graphRank_singleton {M : Nat} (e : EdgeIdx M) :
    graphRank ({e} : Finset (EdgeIdx M)) = 1 := by
  have hnot : e ∉ graphClosure (∅ : Finset (EdgeIdx M)) := by
    rw [graphClosure_empty]; simp
  have heq : ({e} : Finset (EdgeIdx M)) = insert e ∅ := rfl
  rw [heq, graphRank_insert_of_not_mem_closure hnot, graphRank_empty]

private theorem graphClosure_subset_colorMonoEdges {M q : Nat} (f : Fin M → Fin q)
    {S : Finset (EdgeIdx M)} (hS : S ⊆ colorMonoEdges f) :
    graphClosure S ⊆ colorMonoEdges f := by
  classical
  intro e he
  simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact colorMonoEdges_constant_on_reach f S hS he

private theorem graphRank_strict_mono_of_closed_ssubset {M : Nat}
    {K S : Finset (EdgeIdx M)} (hK : graphClosure K = K) (hKS : K ⊂ S) :
    graphRank K < graphRank S := by
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hKS
  have hex : ∃ e ∈ S, e ∉ K := by
    by_contra hall
    apply hne
    ext x
    constructor
    · exact fun hx => hsub hx
    · intro hx
      by_contra hnx
      exact hall ⟨x, hx, hnx⟩
  obtain ⟨e, heS, heK⟩ := hex
  have hnot : e ∉ graphClosure K := by rw [hK]; exact heK
  have hinc : graphRank (insert e K) = graphRank K + 1 :=
    graphRank_insert_of_not_mem_closure hnot
  have hsub' : insert e K ⊆ S := Finset.insert_subset_iff.mpr ⟨heS, hsub⟩
  have hmono := graphRank_mono hsub'
  omega

/-- Valid bounded-rank graph approximator: `supp.card ≤ treeSize r r`, every `S ∈ supp` is
`graphClosure`-closed, and `graphRank S < r`. -/
structure ValidGraphApprox (r M : Nat) (Φ : GraphApprox M) : Prop where
  -- Support cardinality satisfies the branching-tree bound `treeSize r r`.
  card_le : Φ.supp.card ≤ treeSize r r
  -- Every edge set in `supp` is closed under connected-component transitive closure.
  closed : ∀ S ∈ Φ.supp, graphClosure S = S
  -- Every edge set in `supp` has spanning-forest rank strictly below `r`.
  rank_lt : ∀ S ∈ Φ.supp, graphRank S < r

private def val1 {M : Nat} (Φ : GraphApprox M) (S : Finset (EdgeIdx M)) : ℚ :=
  if S ∈ Φ.supp then max Φ.base (Φ.weight S) else Φ.base

private theorem val1_le_evalMono {M q : Nat} (Φ : GraphApprox M) (f : Fin M → Fin q)
    {S : Finset (EdgeIdx M)} (hS : S ⊆ colorMonoEdges f) :
    val1 Φ S ≤ Φ.evalMono f := by
  dsimp only [val1, GraphApprox.evalMono]
  split_ifs with hmem
  · exact max_le (le_evalMax_base _ _ _)
      (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hmem, hS⟩))
  · exact le_evalMax_base _ _ _

private theorem val1_le_evalComp {M q : Nat} (Φ : GraphApprox M) (f : Fin M → Fin q)
    {S : Finset (EdgeIdx M)} (hS : S ⊆ compColorEdges f) :
    val1 Φ S ≤ Φ.evalComp f := by
  dsimp only [val1, GraphApprox.evalComp]
  split_ifs with hmem
  · exact max_le (le_evalMax_base _ _ _)
      (le_evalMax_of_mem _ _ (Finset.mem_filter.mpr ⟨hmem, hS⟩))
  · exact le_evalMax_base _ _ _

private theorem evalMono_witness {M q : Nat} (Φ : GraphApprox M) (f : Fin M → Fin q) :
    ∃ S ∈ insert ∅ Φ.supp, S ⊆ colorMonoEdges f ∧ Φ.evalMono f ≤ val1 Φ S := by
  dsimp only [GraphApprox.evalMono]
  rcases evalMax_eq_base_or_mem Φ.base Φ.weight
      (Φ.supp.filter (fun S => S ⊆ colorMonoEdges f)) with hbase | ⟨S, hSf, _, heq⟩
  · refine ⟨∅, Finset.mem_insert_self _ _, Finset.empty_subset _, ?_⟩
    rw [hbase]
    dsimp only [val1]
    split_ifs <;> simp
  · rw [Finset.mem_filter] at hSf
    refine ⟨S, Finset.mem_insert_of_mem hSf.1, hSf.2, ?_⟩
    rw [heq]
    dsimp only [val1]
    simp only [hSf.1, ↓reduceIte]
    exact le_max_right _ _

/-- Combine two `GraphApprox M` objects across a monotone binary gate `g : ℚ → ℚ → ℚ`
by taking connected-component closures of unions `(S₁ ∪ S₂)`. -/
noncomputable def combineGraphApprox {M : Nat} (g : ℚ → ℚ → ℚ)
    (Φ₁ Φ₂ : GraphApprox M) : GraphApprox M :=
  let pairs := (insert ∅ Φ₁.supp) ×ˢ (insert ∅ Φ₂.supp)
  { base := g Φ₁.base Φ₂.base
    supp := pairs.image (fun p => graphClosure (p.1 ∪ p.2))
    weight := fun T => evalMax (g Φ₁.base Φ₂.base) (fun p => g (val1 Φ₁ p.1) (val1 Φ₂ p.2))
      (pairs.filter (fun p => graphClosure (p.1 ∪ p.2) = T)) }

private theorem combine_evalMono {M q : Nat} (g : ℚ → ℚ → ℚ)
    (hg : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → g a₁ a₂ ≤ g b₁ b₂)
    (Φ₁ Φ₂ : GraphApprox M) (f : Fin M → Fin q) :
    g (Φ₁.evalMono f) (Φ₂.evalMono f) ≤ (combineGraphApprox g Φ₁ Φ₂).evalMono f := by
  obtain ⟨S₁, hS₁m, hS₁sub, hS₁v⟩ := evalMono_witness Φ₁ f
  obtain ⟨S₂, hS₂m, hS₂sub, hS₂v⟩ := evalMono_witness Φ₂ f
  let T := graphClosure (S₁ ∪ S₂)
  have hTsub : T ⊆ colorMonoEdges f :=
    graphClosure_subset_colorMonoEdges f (Finset.union_subset hS₁sub hS₂sub)
  have hp_mem : (S₁, S₂) ∈ (insert ∅ Φ₁.supp) ×ˢ (insert ∅ Φ₂.supp) :=
    Finset.mem_product.mpr ⟨hS₁m, hS₂m⟩
  have hT_supp : T ∈ (combineGraphApprox g Φ₁ Φ₂).supp :=
    Finset.mem_image.mpr ⟨(S₁, S₂), hp_mem, rfl⟩
  have hT_filt : T ∈ (combineGraphApprox g Φ₁ Φ₂).supp.filter (fun S => S ⊆ colorMonoEdges f) :=
    Finset.mem_filter.mpr ⟨hT_supp, hTsub⟩
  have hw_le : g (val1 Φ₁ S₁) (val1 Φ₂ S₂) ≤ (combineGraphApprox g Φ₁ Φ₂).weight T := by
    have hmem : (S₁, S₂) ∈ ((insert ∅ Φ₁.supp) ×ˢ (insert ∅ Φ₂.supp)).filter
        (fun p => graphClosure (p.1 ∪ p.2) = T) := Finset.mem_filter.mpr ⟨hp_mem, rfl⟩
    have hle := le_evalMax_of_mem (g Φ₁.base Φ₂.base)
      (fun p => g (val1 Φ₁ p.1) (val1 Φ₂ p.2)) hmem
    exact hle
  have hge := le_evalMax_of_mem (combineGraphApprox g Φ₁ Φ₂).base
    (combineGraphApprox g Φ₁ Φ₂).weight hT_filt
  exact le_trans (hg _ _ _ _ hS₁v hS₂v) (le_trans hw_le hge)

private theorem combine_evalComp {M q : Nat} (g : ℚ → ℚ → ℚ)
    (hg : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → g a₁ a₂ ≤ g b₁ b₂)
    (Φ₁ Φ₂ : GraphApprox M) (f : Fin M → Fin q) :
    (combineGraphApprox g Φ₁ Φ₂).evalComp f ≤ g (Φ₁.evalComp f) (Φ₂.evalComp f) := by
  dsimp only [GraphApprox.evalComp]
  rw [evalMax_le_iff]
  have hbase : g Φ₁.base Φ₂.base ≤ g (Φ₁.evalComp f) (Φ₂.evalComp f) :=
    hg _ _ _ _ (le_evalMax_base _ _ _) (le_evalMax_base _ _ _)
  refine ⟨hbase, fun T hT => ?_⟩
  rw [Finset.mem_filter] at hT
  dsimp only [combineGraphApprox]
  rw [evalMax_le_iff]
  refine ⟨hbase, fun p hp => ?_⟩
  rw [Finset.mem_filter] at hp
  have hp1 : p.1 ⊆ compColorEdges f := by
    intro e he
    exact hT.2 (hp.2 ▸ subset_graphClosure _ (Finset.mem_union_left p.2 he))
  have hp2 : p.2 ⊆ compColorEdges f := by
    intro e he
    exact hT.2 (hp.2 ▸ subset_graphClosure _ (Finset.mem_union_right p.1 he))
  exact hg _ _ _ _ (val1_le_evalComp Φ₁ f hp1) (val1_le_evalComp Φ₂ f hp2)

private theorem combine_supp_card_le {M : Nat} (g : ℚ → ℚ → ℚ)
    (Φ₁ Φ₂ : GraphApprox M) :
    (combineGraphApprox g Φ₁ Φ₂).supp.card ≤ (1 + Φ₁.supp.card) * (1 + Φ₂.supp.card) := by
  dsimp only [combineGraphApprox]
  calc
    ((insert ∅ Φ₁.supp ×ˢ insert ∅ Φ₂.supp).image (fun p => graphClosure (p.1 ∪ p.2))).card
        ≤ (insert ∅ Φ₁.supp ×ˢ insert ∅ Φ₂.supp).card := Finset.card_image_le
    _ = (insert ∅ Φ₁.supp).card * (insert ∅ Φ₂.supp).card := Finset.card_product _ _
    _ ≤ (1 + Φ₁.supp.card) * (1 + Φ₂.supp.card) := by
        apply Nat.mul_le_mul
        · rw [Nat.add_comm]; exact Finset.card_insert_le _ _
        · rw [Nat.add_comm]; exact Finset.card_insert_le _ _

private theorem combine_closed {M : Nat} (g : ℚ → ℚ → ℚ)
    (Φ₁ Φ₂ : GraphApprox M) :
    ∀ S ∈ (combineGraphApprox g Φ₁ Φ₂).supp, graphClosure S = S := by
  intro S hS
  dsimp only [combineGraphApprox] at hS
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
  exact graphClosure_idem _

/-- Truncate a `GraphApprox M` to edge sets with `graphRank S < r`. -/
noncomputable def truncateRank {M : Nat} (r : Nat) (Φ : GraphApprox M) : GraphApprox M :=
  { base := Φ.base
    supp := Φ.supp.filter (fun S => graphRank S < r)
    weight := Φ.weight }

private theorem truncate_evalComp {M q : Nat} (r : Nat) (Φ : GraphApprox M)
    (f : Fin M → Fin q) :
    (truncateRank r Φ).evalComp f ≤ Φ.evalComp f := by
  dsimp only [GraphApprox.evalComp, truncateRank]
  exact evalMax_mono_subset _ _ (fun S hS => by
    simp only [Finset.mem_filter] at hS ⊢
    exact ⟨hS.1.1, hS.2⟩)

private theorem truncate_evalMono_bad_card {M q₁ r : Nat} (hq₁ : 0 < q₁)
    (Φ : GraphApprox M) :
    ((Finset.univ : Finset (Fin M → Fin q₁)).filter
      (fun f => (truncateRank r Φ).evalMono f < Φ.evalMono f)).card ≤
      Φ.supp.card * q₁ ^ (M - r) := by
  classical
  let bad := (Finset.univ : Finset (Fin M → Fin q₁)).filter
    (fun f => (truncateRank r Φ).evalMono f < Φ.evalMono f)
  let hiSupp := Φ.supp.filter (fun S => r ≤ graphRank S)
  have hsub : bad ⊆ hiSupp.biUnion (fun S => Finset.univ.filter (fun f => S ⊆ colorMonoEdges f)) := by
    intro f hf
    have hlt : (truncateRank r Φ).evalMono f < Φ.evalMono f := (Finset.mem_filter.mp hf).2
    dsimp only [GraphApprox.evalMono] at hlt
    rcases evalMax_eq_base_or_mem Φ.base Φ.weight
        (Φ.supp.filter (fun S => S ⊆ colorMonoEdges f)) with hbase | ⟨S, hSf, _, heq⟩
    · have hge := le_evalMax_base (truncateRank r Φ).base (truncateRank r Φ).weight
        ((truncateRank r Φ).supp.filter (fun S => S ⊆ colorMonoEdges f))
      dsimp only [truncateRank] at hge
      rw [hbase] at hlt
      exact absurd hge (not_le_of_gt hlt)
    · rw [Finset.mem_filter] at hSf
      have hge_r : r ≤ graphRank S := by
        by_contra hlt_r
        have hlt_r' : graphRank S < r := Nat.lt_of_not_ge hlt_r
        have hmem_tr : S ∈ (truncateRank r Φ).supp.filter (fun S => S ⊆ colorMonoEdges f) := by
          dsimp only [truncateRank]
          simp only [Finset.mem_filter]
          exact ⟨⟨hSf.1, hlt_r'⟩, hSf.2⟩
        have hle := le_evalMax_of_mem (truncateRank r Φ).base (truncateRank r Φ).weight hmem_tr
        dsimp only [truncateRank] at hle
        rw [heq] at hlt
        exact absurd hle (not_le_of_gt hlt)
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSf.1, hge_r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSf.2⟩⟩
  calc
    bad.card ≤ (hiSupp.biUnion (fun S => Finset.univ.filter (fun f => S ⊆ colorMonoEdges f))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ hiSupp, (Finset.univ.filter (fun f : Fin M → Fin q₁ => S ⊆ colorMonoEdges f)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ hiSupp, q₁ ^ (M - r) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hge_r : r ≤ graphRank S := (Finset.mem_filter.mp hS).2
        have hle1 := card_colorings_containing_le (M := M) (q := q₁) S
        have hpow : q₁ ^ (M - graphRank S) ≤ q₁ ^ (M - r) :=
          Nat.pow_le_pow_right hq₁ (Nat.sub_le_sub_left hge_r M)
        exact Nat.le_trans hle1 hpow
    _ = hiSupp.card * q₁ ^ (M - r) := Finset.sum_const _
    _ ≤ Φ.supp.card * q₁ ^ (M - r) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

private theorem tree_bound_of_all_hit {r M : Nat}
    (ℱ : Finset (Finset (EdgeIdx M)))
    (hclosed : ∀ S ∈ ℱ, graphClosure S = S)
    (hrank : ∀ S ∈ ℱ, graphRank S < r)
    (hhit : ∀ K : Finset (EdgeIdx M), graphClosure K = K → graphRank K < r →
      (ℱ.filter (fun S => K ⊂ S)).Nonempty →
      ∃ T : Finset (EdgeIdx M), graphClosure T = T ∧ graphRank T < r ∧
        ∀ S ∈ ℱ, K ⊂ S → ∃ e ∈ T, e ∈ S ∧ e ∉ K) :
    ∀ d : Nat, ∀ K : Finset (EdgeIdx M), graphClosure K = K →
      r - graphRank K ≤ d →
      (ℱ.filter (fun S => K ⊆ S)).card ≤ treeSize r d := by
  classical
  intro d
  induction d with
  | zero =>
      intro K _ hle
      have hrK : r ≤ graphRank K := by omega
      have hemp : ℱ.filter (fun S => K ⊆ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hS hKS
        have h1 : graphRank S < r := hrank S hS
        have h2 : graphRank K ≤ graphRank S := graphRank_mono hKS
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  | succ d ih =>
      intro K hK_closed hle
      by_cases hle' : r - graphRank K ≤ d
      · calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ treeSize r d := ih K hK_closed hle'
          _ ≤ 1 + r ^ 2 * treeSize r d := by
              by_cases hr0 : r = 0
              · cases d <;> simp [hr0, treeSize]
              have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (Nat.pos_of_ne_zero hr0)
              nlinarith
      have hK_lt : graphRank K < r := by omega
      let ℱK := ℱ.filter (fun S => K ⊂ S)
      have hsplit : ℱ.filter (fun S => K ⊆ S) ⊆ insert K ℱK := by
        intro S hS
        rw [Finset.mem_filter] at hS
        rcases eq_or_ne S K with rfl | hne
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hS.1, Finset.ssubset_iff_subset_ne.mpr ⟨hS.2, hne.symm⟩⟩)
      have hcard_split : (ℱ.filter (fun S => K ⊆ S)).card ≤ 1 + ℱK.card := by
        calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ (insert K ℱK).card := Finset.card_le_card hsplit
          _ ≤ ℱK.card + 1 := Finset.card_insert_le _ _
          _ = 1 + ℱK.card := Nat.add_comm _ _
      by_cases hne : ℱK.Nonempty
      · obtain ⟨T, hT_closed, hT_lt, hT_hit⟩ := hhit K hK_closed hK_lt hne
        have hT_card : (T \ K).card ≤ r ^ 2 := by
          calc
            (T \ K).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
            _ = (graphClosure T).card := by rw [hT_closed]
            _ ≤ (graphRank T) ^ 2 := card_graphClosure_le_sq T
            _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hT_lt) 2
        have hsub_union :
            ℱK ⊆ (T \ K).biUnion (fun e => ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)) := by
          intro S hS
          rw [Finset.mem_filter] at hS
          obtain ⟨e, heT, heS, heK⟩ := hT_hit S hS.1 hS.2
          have hsub_ins : insert e K ⊆ S :=
            Finset.insert_subset_iff.mpr ⟨heS, hS.2.1⟩
          have hsub_cl : graphClosure (insert e K) ⊆ S := by
            rw [← hclosed S hS.1]
            exact graphClosure_mono hsub_ins
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heT, heK⟩,
            Finset.mem_filter.mpr ⟨hS.1, hsub_cl⟩⟩
        have hsum_le :
            ℱK.card ≤ ∑ e ∈ T \ K,
              (ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)).card :=
          Nat.le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
        have heach : ∀ e ∈ T \ K,
            (ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)).card ≤ treeSize r d := by
          intro e he
          have heK : e ∉ K := (Finset.mem_sdiff.mp he).2
          have hnot : e ∉ graphClosure K := by rw [hK_closed]; exact heK
          have hrank_inc : graphRank (graphClosure (insert e K)) = graphRank K + 1 := by
            rw [graphRank_closure, graphRank_insert_of_not_mem_closure hnot]
          exact ih (graphClosure (insert e K)) (graphClosure_idem _) (by omega)
        calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ 1 + ℱK.card := hcard_split
          _ ≤ 1 + ∑ e ∈ T \ K,
                (ℱ.filter (fun S => graphClosure (insert e K) ⊆ S)).card :=
              Nat.add_le_add_left hsum_le 1
          _ ≤ 1 + ∑ _e ∈ T \ K, treeSize r d :=
              Nat.add_le_add_left (Finset.sum_le_sum heach) 1
          _ = 1 + (T \ K).card * treeSize r d := by simp [Finset.sum_const]
          _ ≤ 1 + r ^ 2 * treeSize r d :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hT_card) 1
          _ = treeSize r (d + 1) := rfl
      · have hemp : ℱK = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hemp, Finset.card_empty] at hcard_split
        calc
          (ℱ.filter (fun S => K ⊆ S)).card ≤ 1 := hcard_split
          _ ≤ treeSize r (d + 1) := one_le_treeSize r (d + 1)

private theorem exists_bad_core_of_card_gt {r M : Nat}
    (ℱ : Finset (Finset (EdgeIdx M)))
    (hclosed : ∀ S ∈ ℱ, graphClosure S = S)
    (hrank : ∀ S ∈ ℱ, graphRank S < r)
    (hgt : treeSize r r < ℱ.card) :
    ∃ K : Finset (EdgeIdx M), graphClosure K = K ∧ graphRank K < r ∧
      (ℱ.filter (fun S => K ⊂ S)).Nonempty ∧
      ∀ T : Finset (EdgeIdx M), graphClosure T = T → graphRank T < r →
        ∃ S ∈ ℱ, K ⊂ S ∧ ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K) := by
  classical
  by_contra hno
  have hhit : ∀ K : Finset (EdgeIdx M), graphClosure K = K → graphRank K < r →
      (ℱ.filter (fun S => K ⊂ S)).Nonempty →
      ∃ T : Finset (EdgeIdx M), graphClosure T = T ∧ graphRank T < r ∧
        ∀ S ∈ ℱ, K ⊂ S → ∃ e ∈ T, e ∈ S ∧ e ∉ K := by
    intro K hKc hKr hne
    by_contra hnoT
    apply hno
    refine ⟨K, hKc, hKr, hne, fun T hTc hTr => ?_⟩
    by_contra hS
    apply hnoT
    refine ⟨T, hTc, hTr, fun S hSF hKS => ?_⟩
    by_contra he
    exact hS ⟨S, hSF, hKS, fun e heT hc => he ⟨e, heT, hc⟩⟩
  have hbound := tree_bound_of_all_hit ℱ hclosed hrank hhit r ∅ (graphClosure_empty M) (by omega)
  have hfilt : ℱ.filter (fun S => (∅ : Finset (EdgeIdx M)) ⊆ S) = ℱ := by
    ext S; simp
  rw [hfilt] at hbound
  omega

private theorem card_hitting_colorings_aux {M q₀ r : Nat}
    (ℱK : Finset (Finset (EdgeIdx M))) (K : Finset (EdgeIdx M))
    (hS_rank : ∀ S ∈ ℱK, graphRank S < r)
    (hnohit : ∀ T : Finset (EdgeIdx M), graphClosure T = T → graphRank T < r →
      ∃ S ∈ ℱK, ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K)) :
    ∀ (k : Nat) (T : Finset (EdgeIdx M)),
      graphClosure T = T → graphRank T + k = r →
      ((Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
        T ⊆ colorMonoEdges f ∧
        ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges f, e ∈ S ∧ e ∉ K)).card
        ≤ (r ^ 2) ^ k * q₀ ^ (M - r) := by
  classical
  intro k
  induction k with
  | zero =>
      intro T _ hsum
      have hTr : graphRank T = r := by omega
      have hsub :
          (Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
            T ⊆ colorMonoEdges f ∧
            ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges f, e ∈ S ∧ e ∉ K)
          ⊆ Finset.univ.filter (fun f => T ⊆ colorMonoEdges f) := by
        intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨hf.1, hf.2.1⟩
      calc
        ((Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
          T ⊆ colorMonoEdges f ∧
          ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges f, e ∈ S ∧ e ∉ K)).card
            ≤ (Finset.univ.filter (fun f : Fin M → Fin q₀ => T ⊆ colorMonoEdges f)).card :=
              Finset.card_le_card hsub
        _ ≤ q₀ ^ (M - graphRank T) := card_colorings_containing_le T
        _ = (r ^ 2) ^ 0 * q₀ ^ (M - r) := by rw [hTr, pow_zero, one_mul]
  | succ k ih =>
      intro T hTc hsum
      have hT_lt : graphRank T < r := by omega
      obtain ⟨S, hSF, hS_disj⟩ := hnohit T hTc hT_lt
      have hS_card : (S \ K).card ≤ r ^ 2 := by
        calc
          (S \ K).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ (graphClosure S).card := Finset.card_le_card (subset_graphClosure S)
          _ ≤ (graphRank S) ^ 2 := card_graphClosure_le_sq S
          _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt (hS_rank S hSF)) 2
      let lhs := (Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
        T ⊆ colorMonoEdges f ∧
        ∀ S' ∈ ℱK, ∃ e ∈ colorMonoEdges f, e ∈ S' ∧ e ∉ K)
      have hsub : lhs ⊆ (S \ K).biUnion (fun e =>
          Finset.univ.filter (fun f : Fin M → Fin q₀ =>
            graphClosure (insert e T) ⊆ colorMonoEdges f ∧
            ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges f, e' ∈ S' ∧ e' ∉ K)) := by
        intro f hf
        rw [Finset.mem_filter] at hf
        obtain ⟨e, he_mono, heS, heK⟩ := hf.2.2 S hSF
        have hcl_sub : graphClosure (insert e T) ⊆ colorMonoEdges f :=
          graphClosure_subset_colorMonoEdges f (Finset.insert_subset_iff.mpr ⟨he_mono, hf.2.1⟩)
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heS, heK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_sub, hf.2.2⟩⟩
      have heach : ∀ e ∈ S \ K,
          ((Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
            graphClosure (insert e T) ⊆ colorMonoEdges f ∧
            ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges f, e' ∈ S' ∧ e' ∉ K)).card
            ≤ (r ^ 2) ^ k * q₀ ^ (M - r) := by
        intro e he
        rw [Finset.mem_sdiff] at he
        have heT : e ∉ T := fun h => hS_disj e h ⟨he.1, he.2⟩
        have hnot : e ∉ graphClosure T := by rw [hTc]; exact heT
        have hrank_inc : graphRank (graphClosure (insert e T)) = graphRank T + 1 := by
          rw [graphRank_closure, graphRank_insert_of_not_mem_closure hnot]
        exact ih (graphClosure (insert e T)) (graphClosure_idem _) (by omega)
      calc
        lhs.card ≤ ((S \ K).biUnion (fun e =>
            Finset.univ.filter (fun f : Fin M → Fin q₀ =>
              graphClosure (insert e T) ⊆ colorMonoEdges f ∧
              ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges f, e' ∈ S' ∧ e' ∉ K))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ S \ K, ((Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
              graphClosure (insert e T) ⊆ colorMonoEdges f ∧
              ∀ S' ∈ ℱK, ∃ e' ∈ colorMonoEdges f, e' ∈ S' ∧ e' ∉ K)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S \ K, (r ^ 2) ^ k * q₀ ^ (M - r) := Finset.sum_le_sum heach
        _ = (S \ K).card * ((r ^ 2) ^ k * q₀ ^ (M - r)) := by simp [Finset.sum_const]
        _ ≤ r ^ 2 * ((r ^ 2) ^ k * q₀ ^ (M - r)) := Nat.mul_le_mul_right _ hS_card
        _ = (r ^ 2) ^ (k + 1) * q₀ ^ (M - r) := by rw [← mul_assoc, ← pow_succ']

private noncomputable def approxPotential {M : Nat} (Φ : GraphApprox M) : Nat :=
  ∑ S ∈ Φ.supp, (graphRank S + 1)

private noncomputable def pluckOneStep {M : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) : GraphApprox M :=
  { base := Φ.base
    supp := insert K (Φ.supp.erase Smin)
    weight := fun T => if T = K then max (val1 Φ K) (Φ.weight Smin) else Φ.weight T }

private theorem pluckOneStep_potential_lt {M : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) (hKc : graphClosure K = K)
    (hSmin : Smin ∈ Φ.supp) (hKS : K ⊂ Smin) :
    approxPotential (pluckOneStep Φ K Smin) < approxPotential Φ := by
  have hrank_lt : graphRank K < graphRank Smin := graphRank_strict_mono_of_closed_ssubset hKc hKS
  have hsum_erase :
      approxPotential Φ = (graphRank Smin + 1) + ∑ S ∈ Φ.supp.erase Smin, (graphRank S + 1) := by
    dsimp only [approxPotential]
    rw [← Finset.add_sum_erase Φ.supp (fun S => graphRank S + 1) hSmin]
  have hsum_ins :
      approxPotential (pluckOneStep Φ K Smin) ≤
        (graphRank K + 1) + ∑ S ∈ Φ.supp.erase Smin, (graphRank S + 1) := by
    dsimp only [approxPotential, pluckOneStep]
    by_cases hKm : K ∈ Φ.supp.erase Smin
    · rw [Finset.insert_eq_of_mem hKm]
      omega
    · rw [Finset.sum_insert hKm]
  omega

private theorem pluckOneStep_evalMono {M q₁ : Nat} (Φ : GraphApprox M)
    (K Smin : Finset (EdgeIdx M)) (hKS : K ⊂ Smin) (f : Fin M → Fin q₁) :
    Φ.evalMono f ≤ (pluckOneStep Φ K Smin).evalMono f := by
  dsimp only [GraphApprox.evalMono]
  rw [evalMax_le_iff]
  refine ⟨le_evalMax_base _ _ _, fun S hS => ?_⟩
  rw [Finset.mem_filter] at hS
  rcases eq_or_ne S Smin with rfl | hne
  · have hKsub : K ⊆ colorMonoEdges f := Finset.Subset.trans hKS.1 hS.2
    have hKmem : K ∈ (pluckOneStep Φ K S).supp.filter (fun T => T ⊆ colorMonoEdges f) := by
      dsimp only [pluckOneStep]
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hKsub⟩
    have hle := le_evalMax_of_mem (pluckOneStep Φ K S).base (pluckOneStep Φ K S).weight hKmem
    have hw : Φ.weight S ≤ (pluckOneStep Φ K S).weight K := by
      dsimp only [pluckOneStep]
      simp only [↓reduceIte]
      exact le_max_right _ _
    exact le_trans hw hle
  · have hmem : S ∈ (pluckOneStep Φ K Smin).supp.filter (fun T => T ⊆ colorMonoEdges f) := by
      dsimp only [pluckOneStep]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hS.1⟩), hS.2⟩
    have hle := le_evalMax_of_mem (pluckOneStep Φ K Smin).base
      (pluckOneStep Φ K Smin).weight hmem
    have hw : Φ.weight S ≤ (pluckOneStep Φ K Smin).weight S := by
      dsimp only [pluckOneStep]
      split_ifs with heq
      · subst heq
        dsimp only [val1]
        simp only [hS.1, ↓reduceIte]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_rfl
    exact le_trans hw hle

private theorem pluckOneStep_evalComp_bad_card {M q₀ r : Nat}
    (Φ : GraphApprox M) (K Smin : Finset (EdgeIdx M))
    (hrank : ∀ S ∈ Φ.supp, graphRank S < r)
    (hSmin_mem : Smin ∈ Φ.supp.filter (fun S => K ⊂ S))
    (hSmin_min : ∀ S ∈ Φ.supp.filter (fun S => K ⊂ S), Φ.weight Smin ≤ Φ.weight S)
    (hnohit : ∀ T : Finset (EdgeIdx M), graphClosure T = T → graphRank T < r →
      ∃ S ∈ Φ.supp, K ⊂ S ∧ ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K)) :
    ((Finset.univ : Finset (Fin M → Fin q₀)).filter
      (fun f => Φ.evalComp f < (pluckOneStep Φ K Smin).evalComp f)).card ≤
      r ^ (2 * r) * q₀ ^ (M - r) := by
  classical
  let ℱK := Φ.supp.filter (fun S => K ⊂ S)
  let bad := (Finset.univ : Finset (Fin M → Fin q₀)).filter
    (fun f => Φ.evalComp f < (pluckOneStep Φ K Smin).evalComp f)
  have hsub : bad ⊆ (Finset.univ : Finset (Fin M → Fin q₀)).filter (fun f =>
      (∅ : Finset (EdgeIdx M)) ⊆ colorMonoEdges f ∧
      ∀ S ∈ ℱK, ∃ e ∈ colorMonoEdges f, e ∈ S ∧ e ∉ K) := by
    intro f hf
    have hlt : Φ.evalComp f < (pluckOneStep Φ K Smin).evalComp f := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _, ?_⟩
    have hK_active : K ⊆ compColorEdges f ∧ Φ.evalComp f < Φ.weight Smin := by
      dsimp only [GraphApprox.evalComp] at hlt
      rcases evalMax_eq_base_or_mem (pluckOneStep Φ K Smin).base
          (pluckOneStep Φ K Smin).weight
          ((pluckOneStep Φ K Smin).supp.filter (fun S => S ⊆ compColorEdges f))
          with hbase | ⟨T, hTf, _, hTeq⟩
      · have hge := le_evalMax_base Φ.base Φ.weight
          (Φ.supp.filter (fun S => S ⊆ compColorEdges f))
        have hbase' : evalMax (pluckOneStep Φ K Smin).base (pluckOneStep Φ K Smin).weight
            ((pluckOneStep Φ K Smin).supp.filter (fun S => S ⊆ compColorEdges f)) = Φ.base :=
          hbase
        rw [hbase'] at hlt
        exact absurd hge (not_le_of_gt hlt)
      · rw [Finset.mem_filter] at hTf
        dsimp only [pluckOneStep] at hTf hTeq
        rcases Finset.mem_insert.mp hTf.1 with rfl | hT_erase
        · simp only [↓reduceIte] at hTeq
          have hlt' : evalMax Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ compColorEdges f)) <
              max (val1 Φ T) (Φ.weight Smin) := hTeq ▸ hlt
          rcases lt_max_iff.mp hlt' with hval | hwS
          · exact absurd (val1_le_evalComp Φ f hTf.2) (not_le_of_gt hval)
          · exact ⟨hTf.2, hwS⟩
        · have hTsupp : T ∈ Φ.supp := (Finset.mem_erase.mp hT_erase).2
          have hTle := le_evalMax_of_mem Φ.base Φ.weight
            (F := Φ.supp.filter (fun S => S ⊆ compColorEdges f))
            (Finset.mem_filter.mpr ⟨hTsupp, hTf.2⟩)
          split_ifs at hTeq with heqK
          · subst heqK
            have hlt' : evalMax Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ compColorEdges f)) <
                max (val1 Φ T) (Φ.weight Smin) := hTeq ▸ hlt
            rcases lt_max_iff.mp hlt' with hval | hwS
            · exact absurd (val1_le_evalComp Φ f hTf.2) (not_le_of_gt hval)
            · exact ⟨hTf.2, hwS⟩
          · have hlt' : evalMax Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ compColorEdges f)) <
                Φ.weight T := hTeq ▸ hlt
            exact absurd hTle (not_le_of_gt hlt')
    intro S hSF
    have hnot_sub : ¬ (S ⊆ compColorEdges f) := by
      intro hSsub
      have hSmem : S ∈ Φ.supp := (Finset.mem_filter.mp hSF).1
      have hle1 := hSmin_min S hSF
      have hle2 : Φ.weight S ≤ Φ.evalComp f :=
        le_evalMax_of_mem Φ.base Φ.weight (Finset.mem_filter.mpr ⟨hSmem, hSsub⟩)
      exact absurd (le_trans hle1 hle2) (not_le_of_gt hK_active.2)
    have hex : ∃ e ∈ S, e ∉ compColorEdges f := by
      by_contra hall
      apply hnot_sub
      intro e heS
      by_contra henc
      exact hall ⟨e, heS, henc⟩
    obtain ⟨e, heS, henc⟩ := hex
    have heK : e ∉ K := fun h => henc (hK_active.1 h)
    have heMono : e ∈ colorMonoEdges f := by
      simp only [compColorEdges, Finset.mem_filter, Finset.mem_univ, true_and] at henc
      simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      exact henc hne
    exact ⟨e, heMono, heS, heK⟩
  have hS_rank : ∀ S ∈ ℱK, graphRank S < r := fun S hS =>
    hrank S (Finset.mem_filter.mp hS).1
  have hnohit' : ∀ T : Finset (EdgeIdx M), graphClosure T = T → graphRank T < r →
      ∃ S ∈ ℱK, ∀ e ∈ T, ¬ (e ∈ S ∧ e ∉ K) := by
    intro T hTc hTr
    obtain ⟨S, hSF, hKS, he⟩ := hnohit T hTc hTr
    exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hKS⟩, he⟩
  have hcard := card_hitting_colorings_aux (q₀ := q₀) ℱK K hS_rank hnohit' r ∅
    (graphClosure_empty M) (by rw [graphRank_empty, zero_add])
  have heq : (r ^ 2) ^ r = r ^ (2 * r) := by rw [← pow_mul]
  rw [heq] at hcard
  exact Nat.le_trans (Finset.card_le_card hsub) hcard

private theorem pluck_reduce_exists {M q₀ q₁ r : Nat}
    (Φ : GraphApprox M)
    (hclosed : ∀ S ∈ Φ.supp, graphClosure S = S)
    (hrank : ∀ S ∈ Φ.supp, graphRank S < r) :
    ∃ (Φ' : GraphApprox M) (bad₀ : Finset (Fin M → Fin q₀)),
      ValidGraphApprox r M Φ' ∧
      bad₀.card ≤ approxPotential Φ * (r ^ (2 * r) * q₀ ^ (M - r)) ∧
      (∀ f : Fin M → Fin q₁, Φ.evalMono f ≤ Φ'.evalMono f) ∧
      (∀ f : Fin M → Fin q₀, f ∉ bad₀ → Φ'.evalComp f ≤ Φ.evalComp f) := by
  classical
  have hstrong : ∀ p : Nat, ∀ Φ : GraphApprox M,
      approxPotential Φ = p →
      (∀ S ∈ Φ.supp, graphClosure S = S) →
      (∀ S ∈ Φ.supp, graphRank S < r) →
      ∃ (Φ' : GraphApprox M) (bad₀ : Finset (Fin M → Fin q₀)),
        ValidGraphApprox r M Φ' ∧
        bad₀.card ≤ approxPotential Φ * (r ^ (2 * r) * q₀ ^ (M - r)) ∧
        (∀ f : Fin M → Fin q₁, Φ.evalMono f ≤ Φ'.evalMono f) ∧
        (∀ f : Fin M → Fin q₀, f ∉ bad₀ → Φ'.evalComp f ≤ Φ.evalComp f) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro Φ hp hcl hrk
        by_cases hcard : Φ.supp.card ≤ treeSize r r
        · exact ⟨Φ, ∅, ⟨hcard, hcl, hrk⟩, by simp, fun _ => le_rfl, fun _ _ => le_rfl⟩
        · have hgt : treeSize r r < Φ.supp.card := Nat.lt_of_not_ge hcard
          obtain ⟨K, hKc, hKr, hne, hnohit⟩ := exists_bad_core_of_card_gt Φ.supp hcl hrk hgt
          let ℱK := Φ.supp.filter (fun S => K ⊂ S)
          obtain ⟨Smin, hSmin_mem, hSmin_min⟩ := ℱK.exists_min_image Φ.weight hne
          have hSmin_supp : Smin ∈ Φ.supp := (Finset.mem_filter.mp hSmin_mem).1
          have hKS : K ⊂ Smin := (Finset.mem_filter.mp hSmin_mem).2
          let Φ1 := pluckOneStep Φ K Smin
          have hpot_lt : approxPotential Φ1 < approxPotential Φ :=
            pluckOneStep_potential_lt Φ K Smin hKc hSmin_supp hKS
          have hcl1 : ∀ S ∈ Φ1.supp, graphClosure S = S := by
            intro S hS
            dsimp only [Φ1, pluckOneStep] at hS
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hKc
            · exact hcl S (Finset.mem_erase.mp hS').2
          have hrk1 : ∀ S ∈ Φ1.supp, graphRank S < r := by
            intro S hS
            dsimp only [Φ1, pluckOneStep] at hS
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hKr
            · exact hrk S (Finset.mem_erase.mp hS').2
          obtain ⟨Φ', bad_rest, hval', hcard_rest, hmono_rest, hcomp_rest⟩ :=
            ih (approxPotential Φ1) (hp ▸ hpot_lt) Φ1 rfl hcl1 hrk1
          let bad_step := (Finset.univ : Finset (Fin M → Fin q₀)).filter
            (fun f => Φ.evalComp f < Φ1.evalComp f)
          have hbad_step := pluckOneStep_evalComp_bad_card (q₀ := q₀) Φ K Smin hrk
            hSmin_mem hSmin_min hnohit
          refine ⟨Φ', bad_step ∪ bad_rest, hval', ?_, ?_, ?_⟩
          · have hpot_ge : approxPotential Φ1 + 1 ≤ approxPotential Φ := hpot_lt
            calc
              (bad_step ∪ bad_rest).card ≤ bad_step.card + bad_rest.card := Finset.card_union_le _ _
              _ ≤ r ^ (2 * r) * q₀ ^ (M - r) +
                    approxPotential Φ1 * (r ^ (2 * r) * q₀ ^ (M - r)) :=
                  Nat.add_le_add hbad_step hcard_rest
              _ = (approxPotential Φ1 + 1) * (r ^ (2 * r) * q₀ ^ (M - r)) := by ring
              _ ≤ approxPotential Φ * (r ^ (2 * r) * q₀ ^ (M - r)) :=
                  Nat.mul_le_mul_right _ hpot_ge
          · intro f
            exact le_trans (pluckOneStep_evalMono Φ K Smin hKS f) (hmono_rest f)
          · intro f hf
            have h1 : f ∉ bad_step := fun h => hf (Finset.mem_union_left _ h)
            have h2 : f ∉ bad_rest := fun h => hf (Finset.mem_union_right _ h)
            have hle1 : Φ1.evalComp f ≤ Φ.evalComp f := by
              by_contra hlt
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩)
            exact le_trans (hcomp_rest f h2) hle1
  exact hstrong (approxPotential Φ) Φ rfl hclosed hrank

private def wireApprox {M : Nat} (Φs : List (GraphApprox M))
    (w : MRCWire (M * M)) : GraphApprox M :=
  match w with
  | .const c => { base := c, supp := ∅, weight := fun _ => c }
  | .var x =>
      let i := x.val / M
      let j := x.val % M
      if hij : i < j then
        if hi : i < M then
          if hj : j < M then
            let e : EdgeIdx M := ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩
            { base := 0, supp := {({e} : Finset (EdgeIdx M))}, weight := fun _ => 1 }
          else { base := 0, supp := ∅, weight := fun _ => 0 }
        else { base := 0, supp := ∅, weight := fun _ => 0 }
      else { base := 0, supp := ∅, weight := fun _ => 0 }
  | .gate idx => Φs.getD idx { base := 0, supp := ∅, weight := fun _ => 0 }

private theorem edgeReach_singleton_cases {M : Nat} (e0 : EdgeIdx M) (u v : Fin M)
    (h : edgeReach ({e0} : Finset (EdgeIdx M)) u v) :
    u = v ∨ (u = e0.1.1 ∧ v = e0.1.2) ∨ (u = e0.1.2 ∧ v = e0.1.1) := by
  induction h with
  | refl => left; rfl
  | @tail b c _ hbc ih =>
      obtain ⟨e1, he1, hor⟩ := hbc
      rw [Finset.mem_singleton] at he1
      rw [he1] at hor
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with rfl | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · right; left; exact ⟨rfl, rfl⟩
        · exact absurd h2 (Fin.ne_of_lt e0.2)
        · left; rfl
      · rcases ih with rfl | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · right; right; exact ⟨rfl, rfl⟩
        · left; rfl
        · exact absurd h2.symm (Fin.ne_of_lt e0.2)

private theorem wireApprox_valid {r M : Nat} (hr : 2 ≤ r)
    (Φs : List (GraphApprox M)) (hΦs : ∀ Φ ∈ Φs, ValidGraphApprox r M Φ)
    (w : MRCWire (M * M)) : ValidGraphApprox r M (wireApprox Φs w) := by
  cases w with
  | const c =>
      exact ⟨by simp [wireApprox, one_le_treeSize], fun S hS => by simp [wireApprox] at hS,
        fun S hS => by simp [wireApprox] at hS⟩
  | var x =>
      dsimp only [wireApprox]
      split_ifs with hij hi hj
      · refine ⟨?_, ?_, ?_⟩
        · simpa using one_le_treeSize r r
        · intro S hS
          rw [Finset.mem_singleton] at hS
          subst hS
          ext e'
          simp only [graphClosure, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hreach
            let e0 : EdgeIdx M := ⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩
            rcases edgeReach_singleton_cases e0 e'.1.1 e'.1.2 hreach with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd heq (Fin.ne_of_lt e'.2)
            · exact Subtype.ext (Prod.ext (by simp [h1, e0]) (by simp [h2, e0]))
            · have : e'.1.1 < e'.1.2 := e'.2
              rw [h1, h2] at this
              exact absurd this (not_lt_of_gt e0.2)
          · rintro rfl
            exact Relation.ReflTransGen.single ⟨_, Finset.mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩
        · intro S hS
          rw [Finset.mem_singleton] at hS
          subst hS
          rw [graphRank_singleton]
          omega
      · exact ⟨by simp [one_le_treeSize], by simp, by simp⟩
      · exact ⟨by simp [one_le_treeSize], by simp, by simp⟩
      · exact ⟨by simp [one_le_treeSize], by simp, by simp⟩
  | gate idx =>
      dsimp only [wireApprox, List.getD]
      cases hget : Φs[idx]? with
      | none => exact ⟨by simp [one_le_treeSize], by simp, by simp⟩
      | some Φ =>
          simp only [Option.getD_some]
          exact hΦs Φ (List.mem_of_getElem? hget)

private theorem wireApprox_evalMono {M q : Nat} (Φs : List (GraphApprox M))
    (valsMono : List ℚ) (fM : Fin M → Fin q)
    (hMono : ∀ i (hi : i < Φs.length), valsMono.getD i 0 ≤ (Φs[i]).evalMono fM)
    (hlenM : valsMono.length = Φs.length)
    (w : MRCWire (M * M)) :
    MRCWire.eval (graphToAssign (colorMonoGraph fM)) valsMono w ≤ (wireApprox Φs w).evalMono fM := by
  classical
  cases w with
  | const c =>
      simp [MRCWire.eval, wireApprox, GraphApprox.evalMono, evalMax_empty]
  | gate idx =>
      dsimp only [MRCWire.eval, wireApprox, List.getD]
      by_cases hlt : idx < Φs.length
      · have h1 := hMono idx hlt
        simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact h1
      · have hnot : Φs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnotM : valsMono[idx]? = none := List.getElem?_eq_none (hlenM ▸ Nat.le_of_not_lt hlt)
        simp only [hnot, hnotM, Option.getD_none, GraphApprox.evalMono,
          Finset.filter_empty, evalMax_empty, le_refl]
  | var x =>
      dsimp only [MRCWire.eval, wireApprox, graphToAssign]
      split_ifs with hij hi hj
      · let e : EdgeIdx M := ⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩
        have hM_iff : colorMonoGraph fM e = true ↔ e ∈ colorMonoEdges fM := by
          simp [colorMonoGraph, colorMonoEdges]
        by_cases heM : colorMonoGraph fM e = true
        · have heM' : e ∈ colorMonoEdges fM := hM_iff.mp heM
          have hfilt : ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
              (fun S => S ⊆ colorMonoEdges fM) = insert ({e} : Finset (EdgeIdx M)) ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, or_false]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, Finset.singleton_subset_iff.mpr heM'⟩
          simp only [heM, boolToRat, GraphApprox.evalMono, wireApprox, hij, hi, hj, ↓reduceDIte]
          rw [hfilt, evalMax_insert _ _ (Finset.notMem_empty _), evalMax_empty]
          split_ifs <;> norm_num
        · have hfalse : colorMonoGraph fM e = false := Bool.eq_false_iff.mpr heM
          have hnotM' : ¬ (e ∈ colorMonoEdges fM) := fun h => heM (hM_iff.mpr h)
          have hfilt : ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
              (fun S => S ⊆ colorMonoEdges fM) = ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            rintro rfl hsub
            exact hnotM' (Finset.singleton_subset_iff.mp hsub)
          simp only [hfalse, boolToRat, GraphApprox.evalMono, wireApprox, hij, hi, hj, ↓reduceDIte]
          rw [hfilt, evalMax_empty]
          have hfalse' : colorMonoGraph fM ⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩ = false := hfalse
          rw [hfalse']
          norm_num
      · simp [boolToRat, GraphApprox.evalMono, evalMax_empty]
      · simp [boolToRat, GraphApprox.evalMono, evalMax_empty]
      · simp [boolToRat, GraphApprox.evalMono, evalMax_empty]

private theorem wireApprox_evalComp {M q : Nat} (Φs : List (GraphApprox M))
    (valsComp : List ℚ) (fC : Fin M → Fin q)
    (hComp : ∀ i (hi : i < Φs.length), (Φs[i]).evalComp fC ≤ valsComp.getD i 0)
    (hlenC : valsComp.length = Φs.length)
    (w : MRCWire (M * M)) :
    (wireApprox Φs w).evalComp fC ≤
      MRCWire.eval (graphToAssign (compGraph (colorMonoGraph fC))) valsComp w := by
  classical
  cases w with
  | const c =>
      simp [MRCWire.eval, wireApprox, GraphApprox.evalComp, evalMax_empty]
  | gate idx =>
      dsimp only [MRCWire.eval, wireApprox, List.getD]
      by_cases hlt : idx < Φs.length
      · have h2 := hComp idx hlt
        simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact h2
      · have hnot : Φs[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hnotC : valsComp[idx]? = none := List.getElem?_eq_none (hlenC ▸ Nat.le_of_not_lt hlt)
        simp only [hnot, hnotC, Option.getD_none, GraphApprox.evalComp,
          Finset.filter_empty, evalMax_empty, le_refl]
  | var x =>
      dsimp only [MRCWire.eval, wireApprox, graphToAssign]
      split_ifs with hij hi hj
      · let e : EdgeIdx M := ⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩
        have hC_iff : compGraph (colorMonoGraph fC) e = true ↔ e ∈ compColorEdges fC := by
          simp [compGraph, colorMonoGraph, compColorEdges]
        by_cases heC : compGraph (colorMonoGraph fC) e = true
        · have heC' : e ∈ compColorEdges fC := hC_iff.mp heC
          have hfilt : ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
              (fun S => S ⊆ compColorEdges fC) = insert ({e} : Finset (EdgeIdx M)) ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, or_false]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, Finset.singleton_subset_iff.mpr heC'⟩
          simp only [heC, boolToRat, GraphApprox.evalComp, wireApprox, hij, hi, hj, ↓reduceDIte]
          rw [hfilt, evalMax_insert _ _ (Finset.notMem_empty _), evalMax_empty]
          have heC'' : compGraph (colorMonoGraph fC) ⟨(⟨x.val / M, hi⟩, ⟨x.val % M, hj⟩), hij⟩ = true := heC
          rw [heC'']
          norm_num
        · have hfalse : compGraph (colorMonoGraph fC) e = false := Bool.eq_false_iff.mpr heC
          have hnotC' : ¬ (e ∈ compColorEdges fC) := fun h => heC (hC_iff.mpr h)
          have hfilt : ({({e} : Finset (EdgeIdx M))} : Finset (Finset (EdgeIdx M))).filter
              (fun S => S ⊆ compColorEdges fC) = ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
              not_and]
            rintro rfl hsub
            exact hnotC' (Finset.singleton_subset_iff.mp hsub)
          simp only [hfalse, boolToRat, GraphApprox.evalComp, wireApprox, hij, hi, hj, ↓reduceDIte]
          rw [hfilt, evalMax_empty]
          split_ifs <;> norm_num
      · simp [boolToRat, GraphApprox.evalComp, evalMax_empty]
      · simp [boolToRat, GraphApprox.evalComp, evalMax_empty]
      · simp [boolToRat, GraphApprox.evalComp, evalMax_empty]

private theorem evalMRCGates_append_single {n : Nat} (x : Assignment n)
    (g : MRCGate n) (gs : List (MRCGate n)) (acc : List ℚ) :
    evalMRCGates x (g :: gs) acc = evalMRCGates x gs (acc ++ [g.eval x acc]) := rfl

private theorem evalMRCGates_prefix_getD {n : Nat} (x : Assignment n)
    (gs : List (MRCGate n)) (acc : List ℚ) (i : Nat) (hi : i < acc.length) :
    (evalMRCGates x gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
      rw [evalMRCGates_append_single, ih (acc ++ [g.eval x acc]) (by simp; omega)]
      simp only [List.getD]
      rw [List.getElem?_append_left hi]

private theorem evalMRCGates_build_approx {M q₀ q₁ r : Nat}
    (hr : 2 ≤ r) (_hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (gs : List (MRCGate (M * M)))
    (hbin : ∀ g ∈ gs, ∃ fn hmono wL wR, g = MRCGate.binary fn hmono wL wR) :
    ∀ (accApprox : List (GraphApprox M))
      (accMono : (Fin M → Fin q₁) → List ℚ)
      (accComp : (Fin M → Fin q₀) → List ℚ)
      (accBadMono : Finset (Fin M → Fin q₁))
      (accBadComp : Finset (Fin M → Fin q₀)),
      (∀ f, (accMono f).length = accApprox.length) →
      (∀ f, (accComp f).length = accApprox.length) →
      (∀ Φ ∈ accApprox, ValidGraphApprox r M Φ) →
      (∀ f ∉ accBadMono, ∀ i (hi : i < accApprox.length),
        (accMono f).getD i 0 ≤ (accApprox[i]).evalMono f) →
      (∀ f ∉ accBadComp, ∀ i (hi : i < accApprox.length),
        (accApprox[i]).evalComp f ≤ (accComp f).getD i 0) →
      ∃ (outApprox : List (GraphApprox M))
        (badMono : Finset (Fin M → Fin q₁))
        (badComp : Finset (Fin M → Fin q₀)),
        outApprox.length = accApprox.length + gs.length ∧
        (∀ Φ ∈ outApprox, ValidGraphApprox r M Φ) ∧
        badMono.card ≤ accBadMono.card + gs.length * (16 * r ^ (4 * r) * q₁ ^ (M - r)) ∧
        badComp.card ≤ accBadComp.card + gs.length * (16 * r * r ^ (6 * r) * q₀ ^ (M - r)) ∧
        (∀ f ∉ badMono, ∀ i (hi : i < outApprox.length),
          (evalMRCGates (graphToAssign (colorMonoGraph f)) gs (accMono f)).getD i 0 ≤
            (outApprox[i]).evalMono f) ∧
        (∀ f ∉ badComp, ∀ i (hi : i < outApprox.length),
          (outApprox[i]).evalComp f ≤
            (evalMRCGates (graphToAssign (compGraph (colorMonoGraph f))) gs (accComp f)).getD i 0) := by
  classical
  induction gs with
  | nil =>
      intro accApprox accMono accComp accBadMono accBadComp _ _ hval hM hC
      exact ⟨accApprox, accBadMono, accBadComp, rfl, hval, by simp, by simp, hM, hC⟩
  | cons g rest ih =>
      intro accApprox accMono accComp accBadMono accBadComp hlenM hlenC hval hM hC
      obtain ⟨fn, hmono, wL, wR, rfl⟩ := hbin g List.mem_cons_self
      let ΦL := wireApprox accApprox wL
      let ΦR := wireApprox accApprox wR
      have hvalL : ValidGraphApprox r M ΦL := wireApprox_valid hr accApprox hval wL
      have hvalR : ValidGraphApprox r M ΦR := wireApprox_valid hr accApprox hval wR
      let Φcomb := combineGraphApprox fn ΦL ΦR
      let Φtr := truncateRank r Φcomb
      have hcomb_card : Φcomb.supp.card ≤ 16 * r ^ (4 * r) := by
        have htrL : 1 + ΦL.supp.card ≤ 4 * r ^ (2 * r) := by
          have := hvalL.card_le
          have h1 := one_le_treeSize r r
          have h2 := treeSize_le (d := r) hr
          omega
        have htrR : 1 + ΦR.supp.card ≤ 4 * r ^ (2 * r) := by
          have := hvalR.card_le
          have h1 := one_le_treeSize r r
          have h2 := treeSize_le (d := r) hr
          omega
        calc
          Φcomb.supp.card ≤ (1 + ΦL.supp.card) * (1 + ΦR.supp.card) :=
              combine_supp_card_le fn ΦL ΦR
          _ ≤ (4 * r ^ (2 * r)) * (4 * r ^ (2 * r)) := Nat.mul_le_mul htrL htrR
          _ = 16 * r ^ (4 * r) := by
              have h4r : r ^ (4 * r) = r ^ (2 * r) * r ^ (2 * r) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [h4r]; ring
      have htr_card : Φtr.supp.card ≤ 16 * r ^ (4 * r) :=
        Nat.le_trans (Finset.card_filter_le _ _) hcomb_card
      have htr_closed : ∀ S ∈ Φtr.supp, graphClosure S = S := by
        intro S hS
        exact combine_closed fn ΦL ΦR S (Finset.mem_filter.mp hS).1
      have htr_rank : ∀ S ∈ Φtr.supp, graphRank S < r := by
        intro S hS
        exact (Finset.mem_filter.mp hS).2
      have hpot_bound : approxPotential Φtr ≤ 16 * r * r ^ (4 * r) := by
        calc
          approxPotential Φtr = ∑ S ∈ Φtr.supp, (graphRank S + 1) := rfl
          _ ≤ ∑ _S ∈ Φtr.supp, r := Finset.sum_le_sum fun S hS => htr_rank S hS
          _ = Φtr.supp.card * r := by simp [Finset.sum_const]
          _ ≤ (16 * r ^ (4 * r)) * r := Nat.mul_le_mul_right _ htr_card
          _ = 16 * r * r ^ (4 * r) := by ring
      obtain ⟨Φnew, bad_pluck, hval_new, hpluck_card, hpluck_mono, hpluck_comp⟩ :=
        pluck_reduce_exists (q₀ := q₀) (q₁ := q₁) Φtr htr_closed htr_rank
      let bad_trunc : Finset (Fin M → Fin q₁) :=
        Finset.univ.filter (fun f => Φtr.evalMono f < Φcomb.evalMono f)
      have htrunc_card : bad_trunc.card ≤ 16 * r ^ (4 * r) * q₁ ^ (M - r) :=
        Nat.le_trans (truncate_evalMono_bad_card hq₁ Φcomb) (Nat.mul_le_mul_right _ hcomb_card)
      have hpluck_card' : bad_pluck.card ≤ 16 * r * r ^ (6 * r) * q₀ ^ (M - r) := by
        calc
          bad_pluck.card ≤ approxPotential Φtr * (r ^ (2 * r) * q₀ ^ (M - r)) := hpluck_card
          _ ≤ (16 * r * r ^ (4 * r)) * (r ^ (2 * r) * q₀ ^ (M - r)) :=
              Nat.mul_le_mul_right _ hpot_bound
          _ = 16 * r * (r ^ (4 * r) * r ^ (2 * r)) * q₀ ^ (M - r) := by ring
          _ = 16 * r * r ^ (6 * r) * q₀ ^ (M - r) := by
              have h6r : r ^ (6 * r) = r ^ (4 * r) * r ^ (2 * r) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [h6r]
      let accApprox' := accApprox ++ [Φnew]
      let accMono' : (Fin M → Fin q₁) → List ℚ :=
        fun f => accMono f ++ [(MRCGate.binary fn hmono wL wR).eval (graphToAssign (colorMonoGraph f)) (accMono f)]
      let accComp' : (Fin M → Fin q₀) → List ℚ :=
        fun f => accComp f ++
          [(MRCGate.binary fn hmono wL wR).eval (graphToAssign (compGraph (colorMonoGraph f))) (accComp f)]
      let accBadMono' := accBadMono ∪ bad_trunc
      let accBadComp' := accBadComp ∪ bad_pluck
      have hlenM' : ∀ f, (accMono' f).length = accApprox'.length := by
        intro f; simp [accMono', accApprox', hlenM f]
      have hlenC' : ∀ f, (accComp' f).length = accApprox'.length := by
        intro f; simp [accComp', accApprox', hlenC f]
      have hval' : ∀ Φ ∈ accApprox', ValidGraphApprox r M Φ := by
        intro Φ hΦ
        rw [List.mem_append, List.mem_singleton] at hΦ
        rcases hΦ with h | rfl
        · exact hval Φ h
        · exact hval_new
      have hM' : ∀ f ∉ accBadMono', ∀ i (hi : i < accApprox'.length),
          (accMono' f).getD i 0 ≤ (accApprox'[i]).evalMono f := by
        intro f hf i hi
        have hf0 : f ∉ accBadMono := fun h => hf (Finset.mem_union_left _ h)
        have hft : f ∉ bad_trunc := fun h => hf (Finset.mem_union_right _ h)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < accApprox.length
        · have hiM : i < (accMono f).length := (hlenM f) ▸ hlt
          dsimp only [accMono', List.getD]
          rw [List.getElem?_append_left hiM]
          have hget : accApprox'[i] = accApprox[i] := List.getElem_append_left hlt
          rw [hget]
          exact hM f hf0 i hlt
        · have heq : i = accApprox.length := by omega
          subst heq
          have hgetA : accApprox'[accApprox.length] = Φnew := by
            dsimp only [accApprox']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp
          have hgetM : (accMono' f).getD accApprox.length 0 =
              (MRCGate.binary fn hmono wL wR).eval (graphToAssign (colorMonoGraph f)) (accMono f) := by
            dsimp only [accMono', List.getD]
            rw [List.getElem?_append_right ((hlenM f).symm ▸ Nat.le_refl _), hlenM f, Nat.sub_self]
            simp
          rw [hgetA, hgetM]
          dsimp only [MRCGate.eval]
          have hL := wireApprox_evalMono accApprox (accMono f) f (hM f hf0) (hlenM f) wL
          have hR := wireApprox_evalMono accApprox (accMono f) f (hM f hf0) (hlenM f) wR
          have h1 : fn (MRCWire.eval (graphToAssign (colorMonoGraph f)) (accMono f) wL)
              (MRCWire.eval (graphToAssign (colorMonoGraph f)) (accMono f) wR) ≤
              fn (ΦL.evalMono f) (ΦR.evalMono f) := hmono _ _ _ _ hL hR
          have h2 : fn (ΦL.evalMono f) (ΦR.evalMono f) ≤ Φcomb.evalMono f :=
            combine_evalMono fn (fun a₁ a₂ b₁ b₂ h1' h2' => hmono a₁ b₁ a₂ b₂ h1' h2') ΦL ΦR f
          have h3 : Φcomb.evalMono f ≤ Φtr.evalMono f := by
            by_contra hlt3
            exact hft (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt3⟩)
          exact le_trans h1 (le_trans h2 (le_trans h3 (hpluck_mono f)))
      have hC' : ∀ f ∉ accBadComp', ∀ i (hi : i < accApprox'.length),
          (accApprox'[i]).evalComp f ≤ (accComp' f).getD i 0 := by
        intro f hf i hi
        have hf0 : f ∉ accBadComp := fun h => hf (Finset.mem_union_left _ h)
        have hfp : f ∉ bad_pluck := fun h => hf (Finset.mem_union_right _ h)
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < accApprox.length
        · have hiC : i < (accComp f).length := (hlenC f) ▸ hlt
          dsimp only [accComp', List.getD]
          rw [List.getElem?_append_left hiC]
          have hget : accApprox'[i] = accApprox[i] := List.getElem_append_left hlt
          rw [hget]
          exact hC f hf0 i hlt
        · have heq : i = accApprox.length := by omega
          subst heq
          have hgetA : accApprox'[accApprox.length] = Φnew := by
            dsimp only [accApprox']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp
          have hgetC : (accComp' f).getD accApprox.length 0 =
              (MRCGate.binary fn hmono wL wR).eval
                (graphToAssign (compGraph (colorMonoGraph f))) (accComp f) := by
            dsimp only [accComp', List.getD]
            rw [List.getElem?_append_right ((hlenC f).symm ▸ Nat.le_refl _), hlenC f, Nat.sub_self]
            simp
          rw [hgetA, hgetC]
          dsimp only [MRCGate.eval]
          have hL := wireApprox_evalComp accApprox (accComp f) f (hC f hf0) (hlenC f) wL
          have hR := wireApprox_evalComp accApprox (accComp f) f (hC f hf0) (hlenC f) wR
          have h1 : Φnew.evalComp f ≤ Φtr.evalComp f := hpluck_comp f hfp
          have h2 : Φtr.evalComp f ≤ Φcomb.evalComp f := truncate_evalComp r Φcomb f
          have h3 : Φcomb.evalComp f ≤ fn (ΦL.evalComp f) (ΦR.evalComp f) :=
            combine_evalComp fn (fun a₁ a₂ b₁ b₂ h1' h2' => hmono a₁ b₁ a₂ b₂ h1' h2') ΦL ΦR f
          have h4 : fn (ΦL.evalComp f) (ΦR.evalComp f) ≤
              fn (MRCWire.eval (graphToAssign (compGraph (colorMonoGraph f))) (accComp f) wL)
                (MRCWire.eval (graphToAssign (compGraph (colorMonoGraph f))) (accComp f) wR) :=
            hmono _ _ _ _ hL hR
          exact le_trans h1 (le_trans h2 (le_trans h3 h4))
      have hbin_rest : ∀ g' ∈ rest, ∃ fn' hmono' wL' wR',
          g' = MRCGate.binary fn' hmono' wL' wR' :=
        fun g' hg' => hbin g' (List.mem_cons_of_mem _ hg')
      obtain ⟨outApprox, badMono, badComp, hout_len, hout_val, hbm_card, hbc_card, hm_out, hc_out⟩ :=
        ih hbin_rest accApprox' accMono' accComp' accBadMono' accBadComp'
          hlenM' hlenC' hval' hM' hC'
      refine ⟨outApprox, badMono, badComp, ?_, hout_val, ?_, ?_, ?_, ?_⟩
      · simp only [accApprox', List.length_append, List.length_singleton] at hout_len
        simp only [List.length_cons]
        omega
      · calc
          badMono.card ≤ accBadMono'.card + rest.length * (16 * r ^ (4 * r) * q₁ ^ (M - r)) := hbm_card
          _ ≤ (accBadMono.card + bad_trunc.card) +
                rest.length * (16 * r ^ (4 * r) * q₁ ^ (M - r)) :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ accBadMono.card + 16 * r ^ (4 * r) * q₁ ^ (M - r) +
                rest.length * (16 * r ^ (4 * r) * q₁ ^ (M - r)) := by
              have := htrunc_card; omega
          _ = accBadMono.card + (rest.length + 1) * (16 * r ^ (4 * r) * q₁ ^ (M - r)) := by ring
      · calc
          badComp.card ≤ accBadComp'.card + rest.length * (16 * r * r ^ (6 * r) * q₀ ^ (M - r)) := hbc_card
          _ ≤ (accBadComp.card + bad_pluck.card) +
                rest.length * (16 * r * r ^ (6 * r) * q₀ ^ (M - r)) :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ accBadComp.card + 16 * r * r ^ (6 * r) * q₀ ^ (M - r) +
                rest.length * (16 * r * r ^ (6 * r) * q₀ ^ (M - r)) := by
              have := hpluck_card'; omega
          _ = accBadComp.card + (rest.length + 1) * (16 * r * r ^ (6 * r) * q₀ ^ (M - r)) := by ring
      · exact fun f hf i hi => hm_out f hf i hi
      · exact fun f hf i hi => hc_out f hf i hi

private theorem final_approx_contradiction {M q₀ q₁ r : Nat}
    (Φ : GraphApprox M) (hval : ValidGraphApprox r M Φ)
    (badMono : Finset (Fin M → Fin q₁)) (badComp : Finset (Fin M → Fin q₀))
    (hsepMono : ∀ f ∉ badMono, (1 : ℚ) ≤ Φ.evalMono f)
    (hsepComp : ∀ f ∉ badComp, Φ.evalComp f ≤ 0)
    (hbm_lt : badMono.card < q₁ ^ M) :
    q₀ ^ M ≤ badComp.card + r ^ 2 * q₀ ^ (M - 1) := by
  classical
  have hex₁ : ∃ f₁ : Fin M → Fin q₁, f₁ ∉ badMono := by
    by_contra hall
    have huniv : badMono = Finset.univ := by
      ext f; simp only [Finset.mem_univ, iff_true]
      by_contra hnf; exact hall ⟨f, hnf⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun] at hbm_lt
    simp only [Fintype.card_fin] at hbm_lt
    exact Nat.lt_irrefl _ hbm_lt
  obtain ⟨f₁, hf₁⟩ := hex₁
  have h1 : (1 : ℚ) ≤ Φ.evalMono f₁ := hsepMono f₁ hf₁
  have hcomp_bad_of_one : ∀ f₀ : Fin M → Fin q₀, (1 : ℚ) ≤ Φ.evalComp f₀ → f₀ ∈ badComp := by
    intro f₀ hf₀
    by_contra hnf
    have hle := hsepComp f₀ hnf
    linarith
  dsimp only [GraphApprox.evalMono] at h1
  rcases evalMax_eq_base_or_mem Φ.base Φ.weight
      (Φ.supp.filter (fun S => S ⊆ colorMonoEdges f₁)) with hbase | ⟨S, hSf, _, hSeq⟩
  · have hbase1 : (1 : ℚ) ≤ Φ.base := hbase ▸ h1
    have huniv : badComp = Finset.univ := by
      ext f₀; simp only [Finset.mem_univ, iff_true]
      exact hcomp_bad_of_one f₀ (le_trans hbase1
        (le_evalMax_base Φ.base Φ.weight (Φ.supp.filter (fun S => S ⊆ compColorEdges f₀))))
    calc
      q₀ ^ M = (Finset.univ : Finset (Fin M → Fin q₀)).card := by
          simp [Finset.card_univ, Fintype.card_fun]
      _ = badComp.card := by rw [huniv]
      _ ≤ badComp.card + r ^ 2 * q₀ ^ (M - 1) := Nat.le_add_right _ _
  · rw [Finset.mem_filter] at hSf
    have hSw1 : (1 : ℚ) ≤ Φ.weight S := hSeq ▸ h1
    have hS_card : S.card ≤ r ^ 2 := by
      calc
        S.card = (graphClosure S).card := by rw [hval.closed S hSf.1]
        _ ≤ (graphRank S) ^ 2 := card_graphClosure_le_sq S
        _ ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt (hval.rank_lt S hSf.1)) 2
    let cover : Finset (Fin M → Fin q₀) :=
      S.biUnion (fun e => Finset.univ.filter (fun f₀ => ({e} : Finset (EdgeIdx M)) ⊆ colorMonoEdges f₀))
    have hcov_sub : (Finset.univ : Finset (Fin M → Fin q₀)) ⊆ badComp ∪ cover := by
      intro f₀ _
      by_cases hsub : S ⊆ compColorEdges f₀
      · refine Finset.mem_union_left _ (hcomp_bad_of_one f₀ ?_)
        have hle := le_evalMax_of_mem Φ.base Φ.weight
          (F := Φ.supp.filter (fun S => S ⊆ compColorEdges f₀))
          (Finset.mem_filter.mpr ⟨hSf.1, hsub⟩)
        exact le_trans hSw1 hle
      · have hex : ∃ e ∈ S, e ∉ compColorEdges f₀ := by
          by_contra hall
          apply hsub
          intro e heS
          by_contra henc
          exact hall ⟨e, heS, henc⟩
        obtain ⟨e, heS, henc⟩ := hex
        have heMono : e ∈ colorMonoEdges f₀ := by
          simp only [compColorEdges, Finset.mem_filter, Finset.mem_univ, true_and] at henc
          simp only [colorMonoEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hne; exact henc hne
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heS,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_subset_iff.mpr heMono⟩⟩)
    have hcov_card : cover.card ≤ r ^ 2 * q₀ ^ (M - 1) := by
      calc
        cover.card ≤ ∑ e ∈ S,
            (Finset.univ.filter (fun f₀ : Fin M → Fin q₀ =>
              ({e} : Finset (EdgeIdx M)) ⊆ colorMonoEdges f₀)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S, q₀ ^ (M - 1) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hle := card_colorings_containing_le (M := M) (q := q₀) {e}
            rw [graphRank_singleton] at hle
            exact hle
        _ = S.card * q₀ ^ (M - 1) := by simp [Finset.sum_const]
        _ ≤ r ^ 2 * q₀ ^ (M - 1) := Nat.mul_le_mul_right _ hS_card
    calc
      q₀ ^ M = (Finset.univ : Finset (Fin M → Fin q₀)).card := by
          simp [Finset.card_univ, Fintype.card_fun]
      _ ≤ (badComp ∪ cover).card := Finset.card_le_card hcov_sub
      _ ≤ badComp.card + cover.card := Finset.card_union_le _ _
      _ ≤ badComp.card + r ^ 2 * q₀ ^ (M - 1) := Nat.add_le_add_left hcov_card _

private theorem thirty_two_mul_le_pow64 (r : Nat) (hr : 1 ≤ r) : 32 * r ≤ 64 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · decide
      · have ih' := ih hrpos
        calc
          32 * (r + 1) ≤ 32 * r + 32 := by ring_nf; rfl
          _ ≤ 64 ^ r + 32 := Nat.add_le_add_right ih' 32
          _ ≤ 64 * 64 ^ r := by
              have h1 : 1 ≤ 64 ^ r := Nat.one_le_pow _ _ (by omega)
              omega
          _ = 64 ^ (r + 1) := by rw [pow_succ']

/-- **Jukna–Hrubeš–Pudlák Graph Chromatic Monotone Real Circuit Lower Bound**
(`propext`, `Quot.sound`, `Classical.choice`): any monotone real circuit `C` separating
`χ(G) ≤ q₀` from `χ(Ḡ) ≤ q₁` on `M`-vertex graphs must have size at least `2 ^ r`, for
any `r ≥ 2` with `r ≤ M` and `128 * r ^ 6 ≤ min q₀ q₁`. -/
theorem graph_chromatic_mrc_lower_bound {M q₀ q₁ r : Nat}
    (hr : 2 ≤ r) (hrM : r ≤ M) (hq : 128 * r ^ 6 ≤ min q₀ q₁)
    {C : MonotoneRealCircuit (M * M)}
    (hsep : SeparatesGraphChromatic M q₀ q₁ C) :
    2 ^ r ≤ C.size := by
  classical
  have hq₀ : 0 < q₀ := by
    have := Nat.le_trans hq (min_le_left q₀ q₁)
    have hpow : 1 ≤ r ^ 6 := Nat.one_le_pow 6 r (by omega)
    omega
  have hq₁ : 0 < q₁ := by
    have := Nat.le_trans hq (min_le_right q₀ q₁)
    have hpow : 1 ≤ r ^ 6 := Nat.one_le_pow 6 r (by omega)
    omega
  obtain ⟨hwf, hsep0, hsep1⟩ := hsep
  let Cb := normalizeToBinaryMRC C
  obtain ⟨hcb_size, hcb_bin, hcb_wf, hcb_eval⟩ := normalizeToBinaryMRC_spec C
  have hwf_b : Cb.WellFormed := hcb_wf hwf
  have hbin_gates : ∀ g ∈ Cb.gates, ∃ fn hmono wL wR, g = MRCGate.binary fn hmono wL wR :=
    fun g hg => hcb_bin g hg
  obtain ⟨outApprox, badMono, badComp, hout_len, hout_val, hbm_card, hbc_card, hm_out, hc_out⟩ :=
    evalMRCGates_build_approx (q₀ := q₀) (q₁ := q₁) hr hq₀ hq₁ Cb.gates hbin_gates
      [] (fun _ => []) (fun _ => []) ∅ ∅
      (fun _ => rfl) (fun _ => rfl) (fun _ h => absurd h (List.not_mem_nil))
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hout_len hbm_card hbc_card
  let Φout := wireApprox outApprox Cb.output
  have hval_out : ValidGraphApprox r M Φout := wireApprox_valid hr outApprox hout_val Cb.output
  have hm_exact : ∀ f ∉ badMono, (1 : ℚ) ≤ Φout.evalMono f := by
    intro f hf
    have h1 : (1 : ℚ) ≤ C.eval (graphToAssign (colorMonoGraph f)) :=
      hsep1 (colorMonoGraph f) ⟨f, isProperColoring_comp_colorMonoGraph f⟩
    rw [← hcb_eval] at h1
    dsimp only [MonotoneRealCircuit.eval] at h1
    have hw := wireApprox_evalMono outApprox
      (evalMRCGates (graphToAssign (colorMonoGraph f)) Cb.gates []) f
      (hm_out f hf)
      (by rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hout_len]) Cb.output
    exact le_trans h1 hw
  have hc_exact : ∀ f ∉ badComp, Φout.evalComp f ≤ 0 := by
    intro f hf
    have h0 : C.eval (graphToAssign (compGraph (colorMonoGraph f))) ≤ 0 :=
      hsep0 (compGraph (colorMonoGraph f)) ⟨f, isProperColoring_comp_colorMonoGraph f⟩
    rw [← hcb_eval] at h0
    dsimp only [MonotoneRealCircuit.eval] at h0
    have hw := wireApprox_evalComp outApprox
      (evalMRCGates (graphToAssign (compGraph (colorMonoGraph f))) Cb.gates []) f
      (hc_out f hf)
      (by rw [evalMRCGates_length, List.length_nil, Nat.zero_add, hout_len]) Cb.output
    exact le_trans hw h0
  by_contra hlt
  have hcb_len : Cb.gates.length = C.size := by
    change Cb.size = C.size
    exact hcb_size
  have hlt_b : Cb.gates.length < 2 ^ r := by omega
  have h32r : 32 * r ≤ 64 ^ r := thirty_two_mul_le_pow64 r (by omega)
  have hbase_le_q : 128 * r ^ 6 ≤ q₀ ∧ 128 * r ^ 6 ≤ q₁ :=
    ⟨Nat.le_trans hq (min_le_left _ _), Nat.le_trans hq (min_le_right _ _)⟩
  have hbm_lt_M : badMono.card < q₁ ^ M := by
    have hq1_r : (128 * r ^ 6) ^ r ≤ q₁ ^ r := Nat.pow_le_pow_left hbase_le_q.2 r
    have hmul : Cb.gates.length * (16 * r ^ (4 * r)) < q₁ ^ r := by
      have h46 : r ^ (4 * r) ≤ r ^ (6 * r) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h16 : 16 * r ^ (4 * r) ≤ 64 ^ r * r ^ (6 * r) := by
        calc
          16 * r ^ (4 * r) ≤ (32 * r) * r ^ (6 * r) := by
              apply Nat.mul_le_mul _ h46; omega
          _ ≤ 64 ^ r * r ^ (6 * r) := Nat.mul_le_mul_right _ h32r
      calc
        Cb.gates.length * (16 * r ^ (4 * r))
            ≤ Cb.gates.length * (64 ^ r * r ^ (6 * r)) := Nat.mul_le_mul_left _ h16
        _ < 2 ^ r * (64 ^ r * r ^ (6 * r)) := by
            apply Nat.mul_lt_mul_of_pos_right hlt_b
            have h64 : 0 < 64 ^ r := Nat.pow_pos (by omega)
            have hr6 : 0 < r ^ (6 * r) := Nat.pow_pos (by omega)
            exact Nat.mul_pos h64 hr6
        _ = (128 * r ^ 6) ^ r := by
            rw [← mul_assoc, ← Nat.mul_pow, pow_mul, ← Nat.mul_pow]
        _ ≤ q₁ ^ r := hq1_r
    have hsplit1 : q₁ ^ M = q₁ ^ r * q₁ ^ (M - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hrM]
    calc
      badMono.card ≤ Cb.gates.length * (16 * r ^ (4 * r) * q₁ ^ (M - r)) := hbm_card
      _ = (Cb.gates.length * (16 * r ^ (4 * r))) * q₁ ^ (M - r) := by ring
      _ < q₁ ^ r * q₁ ^ (M - r) := Nat.mul_lt_mul_of_pos_right hmul (Nat.pow_pos hq₁)
      _ = q₁ ^ M := hsplit1.symm
  have hcontr := final_approx_contradiction Φout hval_out badMono badComp hm_exact hc_exact hbm_lt_M
  have hbc_lt_half : 2 * badComp.card < q₀ ^ M := by
    have hq0_r : (128 * r ^ 6) ^ r ≤ q₀ ^ r := Nat.pow_le_pow_left hbase_le_q.1 r
    have hmul : 2 * (Cb.gates.length * (16 * r * r ^ (6 * r))) < q₀ ^ r := by
      calc
        2 * (Cb.gates.length * (16 * r * r ^ (6 * r)))
            = Cb.gates.length * ((32 * r) * r ^ (6 * r)) := by ring
        _ ≤ Cb.gates.length * (64 ^ r * r ^ (6 * r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h32r)
        _ < 2 ^ r * (64 ^ r * r ^ (6 * r)) := by
            apply Nat.mul_lt_mul_of_pos_right hlt_b
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        _ = (128 * r ^ 6) ^ r := by
            rw [← mul_assoc, ← Nat.mul_pow, pow_mul, ← Nat.mul_pow]
        _ ≤ q₀ ^ r := hq0_r
    have hsplit0 : q₀ ^ M = q₀ ^ r * q₀ ^ (M - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hrM]
    calc
      2 * badComp.card ≤ 2 * (Cb.gates.length * (16 * r * r ^ (6 * r) * q₀ ^ (M - r))) :=
          Nat.mul_le_mul_left 2 hbc_card
      _ = (2 * (Cb.gates.length * (16 * r * r ^ (6 * r)))) * q₀ ^ (M - r) := by ring
      _ < q₀ ^ r * q₀ ^ (M - r) := Nat.mul_lt_mul_of_pos_right hmul (Nat.pow_pos hq₀)
      _ = q₀ ^ M := hsplit0.symm
  have hr2_le_half : 2 * (r ^ 2 * q₀ ^ (M - 1)) ≤ q₀ ^ M := by
    have hr6_ge : r ^ 2 ≤ r ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2r2 : 2 * r ^ 2 ≤ q₀ := by
      calc
        2 * r ^ 2 ≤ 128 * r ^ 6 := by nlinarith
        _ ≤ q₀ := hbase_le_q.1
    have hM1 : 1 ≤ M := le_trans (by omega) hrM
    have hsplitM : q₀ ^ M = q₀ * q₀ ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hM1]
    calc
      2 * (r ^ 2 * q₀ ^ (M - 1)) = (2 * r ^ 2) * q₀ ^ (M - 1) := by ring
      _ ≤ q₀ * q₀ ^ (M - 1) := Nat.mul_le_mul_right _ h2r2
      _ = q₀ ^ M := hsplitM.symm
  omega

/-! ## Section 5: Exponential `CP` Lower Bound for Weak Bit Pigeonhole `BPHP_n^M` -/

private theorem bphp_r_arith (m : Nat) (hm : 49 ≤ m) :
    let r := 2 ^ (m / 7)
    2 ≤ r ∧ 128 * r ^ 6 ≤ 2 ^ m := by
  intro r
  have hm7 : 7 ≤ m / 7 := by omega
  have hr2 : 2 ≤ r := by
    have hm1 : 1 ≤ m / 7 := by omega
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (m / 7) := Nat.pow_le_pow_right (by omega) hm1
  have h128 : 128 * r ^ 6 ≤ 2 ^ m := by
    have h6 : r ^ 6 = 2 ^ (6 * (m / 7)) := by
      dsimp only [r]; rw [← pow_mul, mul_comm]
    have h7 : 128 = 2 ^ 7 := by decide
    have hexp : 7 + 6 * (m / 7) ≤ m := by omega
    rw [h6, h7, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hexp
  exact ⟨hr2, h128⟩

/-- **Hrubeš–Pudlák (2017) Monotone Real Certificate Lower Bound for `BPHP`**
(`propext`, `Quot.sound`, `Classical.choice`): any monotone real `X₀, X₁`-unsatisfiability
certificate for `bphpCNF n₀ n₁ M` (`M > 2 ^ (n₀ + n₁)`, `49 ≤ min n₀ n₁`) has circuit size
at least `2 ^ (2 ^ (min n₀ n₁ / 7))`. -/
theorem bphp_monotone_real_certificate_exp_lb {n₀ n₁ M : Nat}
    (hm : 49 ≤ min n₀ n₁) (hM : 2 ^ (n₀ + n₁) < M)
    {C : MonotoneRealCircuit (bphpCNF n₀ n₁ M).length}
    (hcert : IsRealUnsatCertificate (bphpCNF n₀ n₁ M) C) :
    2 ^ (2 ^ (min n₀ n₁ / 7)) ≤ C.size := by
  obtain ⟨hsize_eq, hsep⟩ := bphp_unsatCertificate_to_graph_chromatic hcert
  obtain ⟨hr2, hr6⟩ := bphp_r_arith (min n₀ n₁) hm
  let r := 2 ^ (min n₀ n₁ / 7)
  have hmin_pow : min (2 ^ n₀) (2 ^ n₁) = 2 ^ (min n₀ n₁) := by
    rcases le_total n₀ n₁ with h | h
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by omega) h)]
    · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by omega) h)]
  have hrq : 128 * r ^ 6 ≤ min (2 ^ n₀) (2 ^ n₁) := hmin_pow ▸ hr6
  have hrM : r ≤ M := by
    have hr_le : r ≤ 2 ^ (n₀ + n₁) := by
      have h1 : 2 ^ (min n₀ n₁ / 7) ≤ 2 ^ (min n₀ n₁) :=
        Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
      have h2 : 2 ^ (min n₀ n₁) ≤ 2 ^ (n₀ + n₁) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_trans (min_le_left _ _) (Nat.le_add_right _ _))
      exact le_trans h1 h2
    omega
  exact le_trans (graph_chromatic_mrc_lower_bound hr2 hrM hrq hsep) hsize_eq

/-- **Doubly-Exponential Cutting Planes Lower Bound for Weak `BPHP_n^M` (`[propext, Quot.sound, Classical.choice]`):**
For `70 ≤ n` and `M = 2 ^ (2 * n) + 1`, every Cutting Planes refutation `π` of `bphpCNF n n M`
(a CNF with `4 * n = O(log N)` clause width and `≤ (2^(2n) + 1)^2 * 2^(2n)` clauses)
satisfies `2 ^ (2 ^ (n / 7) - 1) ≤ π.size`. -/
theorem bphp_cp_exponential_lower_bound {n : Nat} (hn : 70 ≤ n)
    (π : CPProof (bphpCNF n n (2 ^ (2 * n) + 1))) :
    2 ^ (2 ^ (n / 7) - 1) ≤ π.size := by
  let M := 2 ^ (2 * n) + 1
  have hM : 2 ^ (n + n) < M := by dsimp only [M]; rw [← two_mul]; omega
  obtain ⟨C, hCsize, hcert⟩ := cp_extracts_monotone_real_unsat_certificate (bphpCNF n n M) π
  have hlb : 2 ^ (2 ^ (n / 7)) ≤ C.size := by
    have hm : 49 ≤ min n n := by simp; omega
    have h := bphp_monotone_real_certificate_exp_lb hm hM hcert
    simpa only [min_self] using h
  have hlen_le := bphpCNF_length_le n n M
  have hcnf_small : 3 * (bphpCNF n n M).length + 2 ≤ 2 ^ (2 ^ (n / 7) - 1) := by
    have hexp_ge : 6 * n + 10 ≤ 2 ^ (n / 7) := by
      have hm7 : 10 ≤ n / 7 := by omega
      have h1024 : 2 ^ 10 ≤ 2 ^ (n / 7) := Nat.pow_le_pow_right (by omega) hm7
      -- Note: for n ≥ 70, `2^(n/7)` dominates `6*n + 10`: check induction for `k = n / 7 ≥ 10`.
      have hind : ∀ k : Nat, 10 ≤ k → 6 * (7 * k + 6) + 10 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk' ih =>
            have h1 : 6 * (7 * (k + 1) + 6) + 10 = (6 * (7 * k + 6) + 10) + 42 := by omega
            have h42 : 42 ≤ 2 ^ k := by
              have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk'
              omega
            rw [h1, pow_succ']
            omega
      have hsub : n ≤ 7 * (n / 7) + 6 := by omega
      exact le_trans (by omega) (hind (n / 7) hm7)
    have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]
      have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      omega
    have hlen_pow : 3 * (bphpCNF n n M).length + 2 ≤ 2 ^ (6 * n + 9) := by
      have h1 : M ^ 2 ≤ 2 ^ (4 * n + 2) := by
        calc
          M ^ 2 ≤ (2 ^ (2 * n + 1)) ^ 2 := Nat.pow_le_pow_left hM2 2
          _ = 2 ^ (4 * n + 2) := by rw [← pow_mul]; congr 1; omega
      have h2 : M * M * 2 ^ (n + n) ≤ 2 ^ (6 * n + 2) := by
        calc
          M * M * 2 ^ (n + n) = M ^ 2 * 2 ^ (n + n) := by rw [sq]
          _ ≤ 2 ^ (4 * n + 2) * 2 ^ (2 * n) := by
              apply Nat.mul_le_mul h1; rw [← two_mul]
          _ = 2 ^ (6 * n + 2) := by rw [← pow_add]; congr 1; omega
      have h3 : 3 * (bphpCNF n n M).length + 2 ≤ 4 * 2 ^ (6 * n + 2) := by
        have hlen3 : 3 * (bphpCNF n n M).length ≤ 3 * 2 ^ (6 * n + 2) :=
          Nat.mul_le_mul_left 3 (le_trans hlen_le h2)
        have hp : 4 ≤ 2 ^ (6 * n + 2) :=
          Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 6 * n + 2))
        omega
      calc
        3 * (bphpCNF n n M).length + 2 ≤ 4 * 2 ^ (6 * n + 2) := h3
        _ = 2 ^ 2 * 2 ^ (6 * n + 2) := by ring
        _ = 2 ^ (6 * n + 4) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (6 * n + 9) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hlen_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hsplit : 2 ^ (2 ^ (n / 7)) = 2 * 2 ^ (2 ^ (n / 7) - 1) := by
    have hpos : 1 ≤ 2 ^ (n / 7) := Nat.one_le_pow _ _ (by omega)
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

/-- Parameterized Weak `BPHP_n^M` exponential `CP` lower bound in `N = 2 ^ n`
(`N ^ Ω(1)` in the exponent, i.e., `2 ^ (N ^ (1 / 7) / 2)` for `70 ≤ n`): every Cutting Planes
refutation `π` of the `4 * n`-width CNF `bphpCNF n n (2 ^ (2 * n) + 1)` satisfies
`2 ^ (2 ^ (n / 7) - 1) ≤ π.size` while `(bphpCNF n n (2 ^ (2 * n) + 1)).length ≤ 2 ^ (6 * n + 2)`. -/
theorem bphp_cp_exponential_lower_bound_with_cnf_upper {n : Nat} (hn : 70 ≤ n)
    (π : CPProof (bphpCNF n n (2 ^ (2 * n) + 1))) :
    2 ^ (2 ^ (n / 7) - 1) ≤ π.size ∧
      (bphpCNF n n (2 ^ (2 * n) + 1)).length ≤ 2 ^ (6 * n + 2) ∧
      ∀ c ∈ bphpCNF n n (2 ^ (2 * n) + 1), c.length ≤ 4 * n := by
  let M := 2 ^ (2 * n) + 1
  refine ⟨bphp_cp_exponential_lower_bound hn π, ?_, ?_⟩
  · have hM2 : M ≤ 2 ^ (2 * n + 1) := by
      dsimp only [M]
      have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']; omega
    calc
      (bphpCNF n n M).length ≤ M * M * 2 ^ (n + n) := bphpCNF_length_le n n M
      _ = M ^ 2 * 2 ^ (n + n) := by rw [sq]
      _ ≤ (2 ^ (2 * n + 1)) ^ 2 * 2 ^ (2 * n) := by
          apply Nat.mul_le_mul (Nat.pow_le_pow_left hM2 2)
          rw [← two_mul]
      _ = 2 ^ (6 * n + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
  · intro c hc
    have hw := bphpCNF_width_le n n M c hc
    omega

end PNP.BitPigeonholeCPLowerBound

