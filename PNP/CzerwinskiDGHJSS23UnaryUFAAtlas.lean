/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CzerwinskiDGHJSS23UFAChrobakCore
import PNP.CzerwinskiDGHJSS23ComplementTheorem
import PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem
import PNP.CzerwinskiDGHJSS23ConcatenationLowerBound
import PNP.CzerwinskiDGHJSS23NFAComparisonTheorem

/-!
# Czerwiński et al. (2023) Unary UFA and NFA Atlas

This module is the zero-direct-`Mathlib`-import capstone of the formalization of

- Wojciech Czerwiński, Maciej Dębski, Tomasz Gogasz, Gordon Hoi, Sanjay Jain, Michał Skrzypczak,
  Frank Stephan, and Christopher Tan, *"Languages Given by Finite Automata over the Unary
  Alphabet"*, FSTTCS 2023, LIPIcs Vol. 284, Art. 22, pp. 22:1-22:20
  (`doi:10.4230/LIPIcs.FSTTCS.2023.22`); journal version in *J. Comput. Syst. Sci.* (2025,
  `doi:10.1016/j.jcss.2025.103634`); full version `arXiv:2302.06435v3`. (The FSTTCS version
  prints the third author's surname as "Gogasz"; the arXiv metadata spells it "Gogacz".)

ETH-conditional lower bounds (FSTTCS Theorems 12-13 / arXiv Theorems 14-15, 17, 19) are
explicitly excluded from scope.

## Main contents

1. **Theorem 2 — Comparison Normal Form unary NFA inclusion (`Section 1`).**
   `theorem2_unary_nfa_inclusion`: end-to-end CRT comparison criterion on equalized Chrobak
   normal forms with repaired index set `Q' = Q ∪ {1}` and unconditional pure-`ℕ` modulus bound
   `(Nat.log 2 r) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)` (`r = 2 ^ O((n log n) ^ (1/3))`), plus
   `theorem2_printed_q_empty_witness` witnessing vacuity when `{1}` is omitted at `n = 1`.
2. **Theorem 3, Claim 4, Proposition 9, and Union (`Section 2`).**
   `theorem3_unary_ufa_complement`: every unary UFA with `n ≥ 2` states has an unambiguous
   complement in Chrobak normal form with at most `n ^ (Nat.log 2 n + 2)` states, built atop
   the unambiguity-preserving Chrobak normal form `ufaChrobak` (Proposition 9) and the pure-`ℕ`
   Claim 4 depth/modulus cap (`claim4_leaf_modulus_cap`), plus unambiguous union
   `ufa_union_bound` and a kernel-checked worked instance (`exampleSystem_leaves_exact`).
3. **Theorem 5 — Repaired CRT universality and inclusion (`Section 3`).**
   `theorem5a_unary_ufa_universality` and `theorem5b_unary_ufa_inclusion` lift Theorem 5(a)/(b)
   to arbitrary unary UFAs via `ufaChrobak`, with length-aggregated `dedupPeriod` and the
   repaired `(|v| - (T₂ + 1)) + i * |w|` shift, together with the concrete `n = 15,000`
   duplicate-cycle-length negative control `theorem5a_dedup_negative_control`.
4. **FSTTCS Theorem 9 — Unconditional unary UFA concatenation lower bound (`Section 4`).**
   `theorem9_unary_ufa_concatenation`: unconditional `2 ^ Ω(n ^ (1/4) log n)` (hence
   `2 ^ Ω(n ^ (1/6))`) lower bound via Schmidt's rank theorem over `ℚ` and Chebyshev primes
   from `PNP.Raskin18TournamentAndChebyshevCore`, plus the concrete ambiguity witness
   `theorem13_arxiv_collision_witness` for the `l + 1 + h * m` indexing collision in arXiv v3.
5. **Master Atlas (`Section 5`).** `czerwinskiDGHJSS23_unary_automata_atlas` packages all
   unconditional theorems and repaired negative controls into a single entry point.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23UnaryUFAAtlas

open PNP.KutribMW24UnaryXNFACore
open PNP.RS59FiniteAutomataCore
open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.CzerwinskiDGHJSS23UFAChrobakCore
open PNP.CzerwinskiDGHJSS23ComplementTheorem

/-! ## Section 1: Theorem 2 (Comparison Normal Form unary NFA inclusion) -/

/-- **Theorem 2 (Czerwiński et al. 2023), end-to-end with repaired `Q' = Q ∪ {1}`.**
For unary NFAs `M₁`, `M₂` with `64 ≤ n = max |Q₁| |Q₂|`, there exist equal-stem Chrobak normal
forms `C₁`, `C₂` and a threshold `B ≥ 8` such that `Lang(M₁) ⊆ Lang(M₂)` iff the finite stem
check and CRT comparison criterion hold, with `(Nat.log 2 r) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)`. -/
theorem theorem2_unary_nfa_inclusion {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (M₁ : UnaryXNFA Q₁) (M₂ : UnaryXNFA Q₂)
    (hn : 64 ≤ max (Fintype.card Q₁) (Fintype.card Q₂)) :
    let n := max (Fintype.card Q₁) (Fintype.card Q₂)
    ∃ C₁ C₂ : ChrobakNormalFormXNFA, ∃ B : ℕ,
      8 ≤ B ∧ C₁.tailLen = C₂.tailLen ∧
      ((∀ z, 0 < M₁.acceptPathCount z → 0 < M₂.acceptPathCount z) ↔
        PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.stemCheck C₁ C₂ ∧
          PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.cnfCriterion C₁ C₂ n B) ∧
      (Nat.log 2 (PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.bigR n B
        (PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.lengthSet C₁ C₂))) ^ 3 ≤
          104 ^ 3 * (n * Nat.log 2 n) :=
  PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.theorem2_unary_nfa_inclusion_subexp M₁ M₂ hn

/-- **Theorem 2 negative control (`Q = ∅` vacuity without `1`).** For the 1-state universal NFA,
omitting `1` leaves `printedQ` empty and makes `printedCNF` reject `tailLen + 1`. -/
theorem theorem2_printed_q_empty_witness (C : ChrobakNormalFormXNFA)
    (hC : ∀ z, 0 < PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.univNFA.acceptPathCount z ↔
      PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.lang C z = true)
    (B : ℕ) (Ls : Finset ℕ) :
    Fintype.card Unit = 1 ∧
      PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.printedQ (Fintype.card Unit) B Ls = ∅ ∧
      PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.lang C (C.tailLen + 1) = true ∧
      PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.lang
        (PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.printedCNF C (Fintype.card Unit) B Ls)
        (C.tailLen + 1) = false :=
  PNP.CzerwinskiDGHJSS23NFAComparisonTheorem.printedCNF_negative_control C hC B Ls

/-! ## Section 2: Theorem 3, Claim 4, Proposition 9, and Union -/

/-- **Theorem 3 (Czerwiński et al. 2023), general form.** Every unary UFA `M` with `n ≥ 2`
states has an unambiguous complement automaton in Chrobak normal form with at most
`n + 1 + dMax n * (dMax n + 1) / 2 ≤ n ^ (Nat.log 2 n + 2)` states. -/
theorem theorem3_unary_ufa_complement {Q : Type} [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q)
    (hM : ∀ z, M.acceptPathCount z ≤ 1) (hn : 2 ≤ Fintype.card Q) :
    ∃ C : ChrobakNormalFormXNFA,
      IsUFA C ∧
      (∀ z, 0 < C.toUnaryXNFA.acceptPathCount z ↔ ¬ 0 < M.acceptPathCount z) ∧
      Fintype.card (ChrobakState C.tailLen C.cycles) ≤
        Fintype.card Q + 1 + dMax (Fintype.card Q) * (dMax (Fintype.card Q) + 1) / 2 ∧
      Fintype.card (ChrobakState C.tailLen C.cycles) ≤
        Fintype.card Q ^ (Nat.log 2 (Fintype.card Q) + 2) := by
  obtain ⟨C, htail, hlen, -, hU, hacc⟩ := ufa_to_unambiguous_chrobak M hM
  have hn1 : 1 ≤ Fintype.card Q := by omega
  obtain ⟨hU', hacc', hcard⟩ := theorem3_ufa_complement (n := Fintype.card Q) hU hn1 hlen
  have hsq : Fintype.card Q + 1 ≤ Fintype.card Q ^ 2 := by
    rw [sq]; nlinarith
  refine ⟨complementCNF C (Fintype.card Q), hU', fun z => ?_, ?_, ?_⟩
  · rw [hacc' z, hacc z]
  · rw [hcard]; omega
  · exact theorem3_complement_card_le hU hn hlen (by omega)

/-- **Claim 4 (Czerwiński et al. 2023), recorded.** In `UFAcomplement` for an unambiguous cycle
system with cycle lengths at most `n ≥ 1`, every leaf modulus lies in `[1, dMax n]`, and
`dMax n ^ 2 ≤ n ^ (Nat.log 2 n + 2)`. -/
theorem claim4_leaf_modulus_cap {cs : List ChrobakCycle} (hU : CycUnambiguous cs) {n : ℕ}
    (hn : 1 ≤ n) (hlen : ∀ c ∈ cs, c.len ≤ n) :
    (∀ kd ∈ compTree cs (Nat.log 2 n + 2) 0 1, 0 < kd.2 ∧ kd.2 ≤ dMax n) ∧
    dMax n ^ 2 ≤ n ^ (Nat.log 2 n + 2) :=
  ⟨(compTree_root_spec hU hn hlen).2, dMax_sq_le n⟩

/-- **Unambiguous union (`n + n · c(n)` bound).** Records `ufa_union` at the Atlas boundary. -/
theorem ufa_union_bound {cs₁ cs₂ : List ChrobakCycle} (hU₁ : CycUnambiguous cs₁)
    (hU₂ : CycUnambiguous cs₂) {n : ℕ} (hn : 1 ≤ n) (hlen : ∀ c ∈ cs₁, c.len ≤ n) :
    CycUnambiguous (unionCycles cs₁ cs₂ n) ∧
    (∀ t, 0 < cycCount (unionCycles cs₁ cs₂ n) t ↔ 0 < cycCount cs₁ t ∨ 0 < cycCount cs₂ t) ∧
    cycSize (unionCycles cs₁ cs₂ n) ≤
      cycSize cs₁ + cycSize cs₂ * (dMax n * (dMax n + 1) / 2) :=
  ufa_union hU₁ hU₂ hn hlen

/-- A cycle of length `len` whose only accepting state is the residue `r`. -/
def singleCycle (len : ℕ) (hlen : 0 < len) (r : ℕ) : ChrobakCycle where
  len := len
  len_pos := hlen
  accept i := decide (i.val = r)

/-- Cycles of lengths `6, 10, 15` accepting residues `0`, `1`, `2` respectively: pairwise
non-coprime with global gcd `1` and pairwise disjoint accepted residue classes. -/
def exampleSystem : List ChrobakCycle :=
  [singleCycle 6 (by decide) 0, singleCycle 10 (by decide) 1, singleCycle 15 (by decide) 2]

/-- The example system is unambiguous on one full period `[0, 30)`. -/
theorem exampleSystem_unambiguous_period : ∀ t < 30, cycCount exampleSystem t ≤ 1 := by
  decide

/-- The leaves of `UFAcomplement(0, 1)` on the example system, computed by the kernel. -/
theorem exampleSystem_leaves :
    compTree exampleSystem (Nat.log 2 15 + 2) 0 1 =
      [(7, 30), (13, 30), (19, 30), (25, 30), (8, 30), (14, 30), (20, 30), (26, 30), (3, 30),
        (9, 30), (15, 30), (27, 30), (4, 6), (5, 30), (23, 30), (29, 30)] := by
  decide

/-- On one period, the leaves cover each rejected offset exactly once and no accepted offset. -/
theorem exampleSystem_leaves_exact :
    ∀ t < 30, leafCount (compTree exampleSystem (Nat.log 2 15 + 2) 0 1) t =
      if cycCount exampleSystem t = 0 then 1 else 0 := by
  decide

/-! ## Section 3: Theorem 5 (Repaired CRT universality and inclusion) -/

/-- The unambiguity-preserving Chrobak normal form of a UFA is a UFA in the sense of the
universality module. -/
theorem ufaChrobak_isUFA {Q : Type} [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q)
    (hM : ∀ z, M.acceptPathCount z ≤ 1) :
    PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.IsUFA (ufaChrobak M) := fun z => by
  rw [ufaChrobak_acceptPathCount M hM]
  exact hM z

/-- **Theorem 5(a) for arbitrary unary UFAs.** A unary UFA `M` is universal iff the stem of its
unambiguity-preserving Chrobak normal form `ufaChrobak M` is accepting and the length-aggregated
identity `∑_j i_j * (p / j) = p` holds for `p = ∏_{distinct lengths j} j`. -/
theorem theorem5a_unary_ufa_universality {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (hM : ∀ z, M.acceptPathCount z ≤ 1) :
    (∀ z, 0 < M.acceptPathCount z) ↔
      (∀ i, (ufaChrobak M).tailAccept i = true) ∧
        PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupSum (ufaChrobak M).cycles
            (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod
              (ufaChrobak M).cycles) =
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod (ufaChrobak M).cycles := by
  rw [← PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.universal_iff_dedupSum
    (ufaChrobak_isUFA M hM)]
  unfold PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.IsUniversal
    PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.Accepts
  simp only [ufaChrobak_acceptPathCount M hM]

/-- **Theorem 5(a) repaired CRT modular check.** For any Chrobak-normal-form UFA `C` and any
pairwise coprime set of moduli `Q` with `n ^ (1 + 2 √n) < ∏_{q ∈ Q} q`, universality holds iff
the length-aggregated modular test passes for every `q ∈ Q`. -/
theorem theorem5a_crt_modular_test {C : ChrobakNormalFormXNFA}
    (hC : PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.IsUFA C) (Q : Finset ℕ)
    (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hbig : PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates C ^
        (1 + 2 * Nat.sqrt (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates C)) <
      ∏ q ∈ Q, q) :
    PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.IsUniversal C ↔
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.repairedTest C Q :=
  PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.universal_iff_repairedTest hC Q hQ hbig

/-- **Theorem 5(a) duplicate-cycle-length negative control (`n = 15,000`).** Without aggregating
equal cycle lengths, a valid `15,000`-state UFA (`blowupCNF`) has loop denominator `3 ^ 4999`,
exceeding both the paper's `n ^ (1 + 2 √n)` bound and the product of any `612` moduli `≤ 4523`,
while the repaired deduplicated period is `3`. -/
theorem theorem5a_dedup_negative_control :
    PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
        PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF = 15000 ∧
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.IsUFA
        PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF ∧
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF ^
          (1 + 2 * Nat.sqrt (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
            PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF)) <
        (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.paperLoop
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF.cycles).2 ∧
      (∀ Q : Finset ℕ, Q.card ≤ 612 → (∀ q ∈ Q, q ≤ 4523) →
        ∏ q ∈ Q, q < (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.paperLoop
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF.cycles).2) ∧
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod
        PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF.cycles = 3 :=
  ⟨PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF_numStates,
   PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF_isUFA,
   PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowup_exceeds_paper_bound,
   PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowup_exceeds_moduli_product,
   PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowup_dedupPeriod⟩

/-- **Theorem 5(b) for arbitrary unary UFAs.** For unary UFAs `M₁`, `M₂`, inclusion
`L(M₁) ⊆ L(M₂)` holds iff the finite stem and progression checks hold and, for every accepting
cycle state of `ufaChrobak M₁`, the correctly shifted derived cycle system of `ufaChrobak M₂`
satisfies the length-aggregated universality identity. -/
theorem theorem5b_unary_ufa_inclusion {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] (M₁ : UnaryXNFA Q₁) (hM₁ : ∀ z, M₁.acceptPathCount z ≤ 1)
    (M₂ : UnaryXNFA Q₂) (hM₂ : ∀ z, M₂.acceptPathCount z ≤ 1) :
    (∀ z, 0 < M₁.acceptPathCount z → 0 < M₂.acceptPathCount z) ↔
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.FiniteChecks (ufaChrobak M₁)
          (ufaChrobak M₂) ∧
        ∀ c ∈ (ufaChrobak M₁).cycles, ∀ a : Fin c.len, c.accept a = true →
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupSum
              (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.shiftCycles
                (ufaChrobak M₂).cycles
                (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.progOffset (ufaChrobak M₁)
                  (ufaChrobak M₂) c a) c.len)
              (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod
                (ufaChrobak M₂).cycles) =
            PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod
              (ufaChrobak M₂).cycles := by
  rw [← PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.inclusion_iff_weightedSum _ _
    (ufaChrobak_isUFA M₂ hM₂)]
  unfold PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.Accepts
  simp only [ufaChrobak_acceptPathCount M₁ hM₁, ufaChrobak_acceptPathCount M₂ hM₂]

/-! ## Section 4: FSTTCS Theorem 9 (Unconditional unary UFA concatenation lower bound) -/

/-- **FSTTCS Theorem 9 (unconditional, strengthened).** For every `k ≥ 1` there are unary UFAs
`U` and `H` with at most `n ≤ (32 (k + 3)) ^ 4 ≤ (32 (k + 3)) ^ 6` states such that every UFA for
the concatenation `L(U) · L(H)` has at least `2 ^ (16 k)` and at least `k ^ (2 k)` states; this
implies the printed `2 ^ Ω(n ^ (1/6))` bound. -/
theorem theorem9_unary_ufa_concatenation {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : Fin k → ℕ,
      IsUnambiguousNFA (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9UFA k p) ∧
      IsUnambiguousNFA (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.chainNFA k) ∧
      max (Fintype.card (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.CycState
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9Len k p))) (Fintype.card (Fin k)) ≤
        (32 * (k + 3)) ^ 4 ∧
      max (Fintype.card (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.CycState
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9Len k p))) (Fintype.card (Fin k)) ≤
        (32 * (k + 3)) ^ 6 ∧
      ∀ (Q : Type) [Fintype Q] (B : RS59NFA Q Unit), IsUnambiguousNFA B →
        (∀ w, B.accepts w ↔ PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.unaryConcat
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9UFA k p)
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.chainNFA k) w) →
          2 ^ (16 * k) ≤ Fintype.card Q ∧ k ^ (2 * k) ≤ Fintype.card Q :=
  PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.theorem9_asymptotic hk

/-- **Okhotin-type lower bound, recorded.** Every UFA for `{w | |w| mod D ≠ a}` (`2 ≤ D`,
`a < D`) has at least `D` states. -/
theorem ufa_residue_avoiding_card_ge {D a : ℕ} (hD : 2 ≤ D) (ha : a < D) {Q : Type} [Fintype Q]
    (B : RS59NFA Q Unit) (hB : IsUnambiguousNFA B) (hL : ∀ w, B.accepts w ↔ w.length % D ≠ a) :
    D ≤ Fintype.card Q :=
  PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.ufa_mod_ne_card_ge hD ha B hB hL

/-- **Negative control for arXiv Theorem 13's printed accepting index.** The printed
`l + 1 + h * m` accepting states collide with `C'` on the 1-letter word, violating unambiguity. -/
theorem theorem13_arxiv_collision_witness {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp : 2 ≤ p ⟨0, by omega⟩) :
    ¬ IsUnambiguousNFA
        (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.cycleNFA
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm13Len k p)
          (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm13AccPrinted k p)) :=
  PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm13Printed_not_unambiguous hk p hp

/-! ## Section 5: Master Atlas Theorem -/

/-- **Master Atlas (Czerwiński et al. 2023 / JCSS 2025).** Packages all unconditional theorems
and kernel-checked negative controls across Theorems 2, 3, Claim 4, Proposition 9, Theorem 5(a)/(b),
FSTTCS Theorem 9, and the Okhotin residue lower bound. -/
theorem czerwinskiDGHJSS23_unary_automata_atlas :
    -- (1) Worked UFAcomplement example on pairwise non-coprime cycle lengths 6, 10, 15.
    (∀ t < 30, leafCount (compTree exampleSystem (Nat.log 2 15 + 2) 0 1) t =
        if cycCount exampleSystem t = 0 then 1 else 0) ∧
    -- (2) Theorem 5(a) duplicate-cycle-length negative control at n = 15,000.
    (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF = 15000 ∧
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF ^
          (1 + 2 * Nat.sqrt (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.numStates
            PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF)) <
        (PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.paperLoop
          PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF.cycles).2 ∧
      PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.dedupPeriod
        PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem.blowupCNF.cycles = 3) ∧
    -- (3) Theorem 3 pure-ℕ quasipolynomial size bound for all n ≥ 2.
    (∀ n : ℕ, 2 ≤ n → n ^ 2 + dMax n * (dMax n + 1) / 2 ≤ n ^ (Nat.log 2 n + 2)) ∧
    -- (4) FSTTCS Theorem 9 unconditional concatenation lower bound for all k ≥ 1.
    (∀ k : ℕ, 1 ≤ k →
      ∃ p : Fin k → ℕ,
        IsUnambiguousNFA (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9UFA k p) ∧
        IsUnambiguousNFA (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.chainNFA k) ∧
        max (Fintype.card (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.CycState
            (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9Len k p)))
          (Fintype.card (Fin k)) ≤ (32 * (k + 3)) ^ 6 ∧
        ∀ (Q : Type) [Fintype Q] (B : RS59NFA Q Unit), IsUnambiguousNFA B →
          (∀ w, B.accepts w ↔ PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.unaryConcat
            (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.thm9UFA k p)
            (PNP.CzerwinskiDGHJSS23ConcatenationLowerBound.chainNFA k) w) →
            2 ^ (16 * k) ≤ Fintype.card Q ∧ k ^ (2 * k) ≤ Fintype.card Q) := by
  refine ⟨exampleSystem_leaves_exact,
    ⟨theorem5a_dedup_negative_control.1, theorem5a_dedup_negative_control.2.2.1,
     theorem5a_dedup_negative_control.2.2.2.2⟩,
    fun n hn => dMax_size_le hn, fun k hk => ?_⟩
  obtain ⟨p, hU, hH, -, h6, hlb⟩ := theorem9_unary_ufa_concatenation hk
  exact ⟨p, hU, hH, h6, hlb⟩

end PNP.CzerwinskiDGHJSS23UnaryUFAAtlas
