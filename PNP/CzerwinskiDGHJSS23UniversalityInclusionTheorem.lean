/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFACore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Sqrt

/-!
# Universality and Inclusion for Unary UFAs in Chrobak Normal Form

This module formalizes the correctness core of Theorem 5 of

- Wojciech Czerwiński, Maciej Dębski, Tomasz Gogacz, Gordon Hoi, Sanjay Jain,
  Michał Skrzypczak, Frank Stephan, and Christopher Tan,
  *Languages Given by Finite Automata over the Unary Alphabet*,
  FSTTCS 2023, LIPIcs 284, Art. 22, pp. 22:1–22:20 (`doi:10.4230/LIPIcs.FSTTCS.2023.22`);
  journal version in J. Comput. Syst. Sci. 2025 (`doi:10.1016/j.jcss.2025.103634`);
  preprint `arXiv:2302.06435v3`.
  (The FSTTCS version prints the third author's name as "Gogasz".)

Theorem 5 has the same number in all three versions.

An automaton in Chrobak normal form (`ChrobakNormalFormXNFA`) has a deterministic stem of
`tailLen + 1` states followed by disjoint deterministic cycles entered from the last stem
state. It is unambiguous (a UFA) when every length has at most one accepting path, and it
accepts a length when that length has at least one accepting path. A length `z > tailLen`
reaches state `(z - (tailLen + 1)) % len` of every cycle, so membership of long words is a
question about the cycle residues.

## Main results (kernel-checked)

1. **Theorem 5(a), exact criterion** (`universal_iff_weightedSum`): for a UFA in Chrobak
   normal form and any common multiple `P > 0` of the cycle lengths, the automaton accepts
   every length iff all stem states accept and `∑ₖ iₖ · (P / jₖ) = P`, where cycle `k` has
   length `jₖ` and `iₖ` accepting states. This is the natural-number form of the paper's
   condition `∑ₖ iₖ / jₖ = 1`. The underlying count is `sum_range_sysCount`: over one
   period, the total number of accepting paths equals `∑ₖ iₖ · (P / jₖ)`.
2. **Repair of the size bound** (`blowup_paperLoop_period`, `blowup_exceeds_paper_bound`,
   `blowup_exceeds_moduli_product`): the paper's loop multiplies all cycle lengths, and the
   bound `p ≤ n^(1 + 2√n)` that justifies the modular check relies on all cycles having
   different lengths. The paper combines equal-length cycles "for the analysis" but runs the
   loop on the original cycles. A UFA with `n = 15000` states and `4999` cycles of length `3`
   makes the loop compute `p = 3^4999`, which exceeds `n^(1 + 2·⌊√n⌋)` and exceeds the product
   of any `5·⌊√n⌋ + 2 = 612` numbers that are at most `4523` (in particular the product of
   the first `612` primes, all of which are at most `4523`). The repair aggregates
   `i_j := ∑ {iₖ | jₖ = j}` and runs the loop over the distinct lengths only
   (`dedupPairs`). For this repaired loop, `r` distinct lengths satisfy
   `r · (r + 1) ≤ 2n` (`numLengths_bound`), hence `r ≤ 2·⌊√n⌋ + 1`, and the period is at most
   `n^r ≤ n^(1 + 2·⌊√n⌋)` (`dedupPeriod_le_paper_bound`).
3. **Chinese remainder check** (`eq_of_mod_eq_of_pairwise_coprime`,
   `universal_iff_repairedTest`): if pairwise coprime moduli have product larger than both
   `s` and `p`, then `s = p` iff `s ≡ p` modulo every modulus. Applied to the repaired loop,
   run with all arithmetic reduced modulo each modulus, this decides universality whenever
   the product of the moduli exceeds `n^(1 + 2·⌊√n⌋)`.
4. **Theorem 5(b), inclusion with explicit indexing** (`inclusion_iff`,
   `inclusion_iff_weightedSum`): the long words of `U₁` coming from cycle `c` and accepting
   residue `a` are the lengths `(T₁ + 1) + a + i · len_c`. The first `T₂ + 1` of them, and
   the stem words of `U₁`, are checked directly. From index `T₂ + 1` on, the lengths lie
   beyond the stem of `U₂`. With `v` the length at index `T₂ + 1`, each such length reaches
   state `((v - (T₂ + 1)) + i · len_c) % len_d` of cycle `d` of `U₂`. The derived cycle
   system `shiftCycles` keeps the lengths of `U₂` and declares residue `x` of cycle `d`
   accepting iff residue `((v - (T₂ + 1)) + x · len_c) % len_d` of the original is. The paper
   describes this shift in words ("the difference between |v| and the length of the stem
   part"); here the offset `v - (T₂ + 1)` is explicit, counting the step from the last stem
   state into the cycle. The derived system has the same counts as `U₂` on the
   progression, so it is unambiguous whenever `U₂` is, and part (a) decides it.

## Not formalized

The LOGSPACE and `O(n^{3/2} log n)` complexity claims are not formalized. The existence of
enough small primes (the paper uses the prime number theorem) is not formalized; the
modular theorem takes any pairwise coprime family with a large enough product as a
hypothesis. Conversion of an arbitrary UFA to Chrobak normal form is not formalized here.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem

open Finset PNP.KutribMW24UnaryXNFACore

/-! ## Section 1: Cycle systems and their counts -/

/-- Indicator (`0` or `1`) that cycle `c` accepts at cycle offset `m`, i.e. that residue
`m % c.len` of `c` is accepting. -/
def cycleHit (c : ChrobakCycle) (m : ℕ) : ℕ :=
  if c.accept ⟨m % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0

/-- Number of cycles in `cs` that accept at cycle offset `m`. -/
def sysCount (cs : List ChrobakCycle) (m : ℕ) : ℕ :=
  (cs.map fun c => cycleHit c m).sum

/-- Number of accepting states of the cycle `c`. -/
def accCount (c : ChrobakCycle) : ℕ :=
  (univ.filter fun h : Fin c.len => c.accept h = true).card

/-- The paper's weighted sum `∑ₖ iₖ · (P / jₖ)` over the cycles `cs`, taken over the full
list, so equal lengths appear once per cycle. -/
def weightedSum (cs : List ChrobakCycle) (P : ℕ) : ℕ :=
  (cs.map fun c => accCount c * (P / c.len)).sum

/-- `cycleHit c m` depends only on `m % c.len`. -/
theorem cycleHit_congr (c : ChrobakCycle) {m m' : ℕ} (h : m % c.len = m' % c.len) :
    cycleHit c m = cycleHit c m' := by
  unfold cycleHit
  simp only [h]

/-- `cycleHit` is at most `1`. -/
theorem cycleHit_le_one (c : ChrobakCycle) (m : ℕ) : cycleHit c m ≤ 1 := by
  unfold cycleHit
  split <;> omega

/-- A single cycle's indicator is bounded by the count of any list containing it. -/
theorem cycleHit_le_sysCount {cs : List ChrobakCycle} {c : ChrobakCycle} (hc : c ∈ cs)
    (m : ℕ) : cycleHit c m ≤ sysCount cs m := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
      simp only [sysCount, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · have := ih hc
        omega

/-- A positive count has a witness cycle accepting at the given offset. -/
theorem exists_accept_of_sysCount_pos {cs : List ChrobakCycle} {m : ℕ}
    (h : 0 < sysCount cs m) :
    ∃ c ∈ cs, c.accept ⟨m % c.len, Nat.mod_lt _ c.len_pos⟩ = true := by
  induction cs with
  | nil => simp [sysCount] at h
  | cons d ds ih =>
      simp only [sysCount, List.map_cons, List.sum_cons] at h ih
      by_cases hd : d.accept ⟨m % d.len, Nat.mod_lt _ d.len_pos⟩ = true
      · exact ⟨d, List.mem_cons_self, hd⟩
      · have h0 : cycleHit d m = 0 := by simp [cycleHit, hd]
        obtain ⟨c, hc, hca⟩ := ih (by omega)
        exact ⟨c, List.mem_cons_of_mem _ hc, hca⟩

/-- When every cycle length divides `P`, the count is `P`-periodic. -/
theorem sysCount_mod {cs : List ChrobakCycle} {P : ℕ} (hdvd : ∀ c ∈ cs, c.len ∣ P) (m : ℕ) :
    sysCount cs (m % P) = sysCount cs m := by
  unfold sysCount
  congr 1
  apply List.map_congr_left
  intro c hc
  exact cycleHit_congr c (Nat.mod_mod_of_dvd m (hdvd c hc))

/-- Over one block of `c.len` consecutive offsets starting at `0`, cycle `c` accepts exactly
`accCount c` times. -/
theorem sum_range_len_cycleHit (c : ChrobakCycle) :
    ∑ t ∈ range c.len, cycleHit c t = accCount c := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => cycleHit c t) c.len]
  unfold accCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [cycleHit, Nat.mod_eq_of_lt i.isLt]

/-- Over `k` full turns of cycle `c`, it accepts exactly `accCount c * k` times. -/
theorem sum_range_mul_cycleHit (c : ChrobakCycle) (k : ℕ) :
    ∑ t ∈ range (c.len * k), cycleHit c t = accCount c * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.mul_succ]
      congr 1
      rw [← sum_range_len_cycleHit c]
      apply Finset.sum_congr rfl
      intro x _
      exact cycleHit_congr c (by rw [Nat.add_comm, Nat.add_mul_mod_self_left])

/-- Over one period `P` (a multiple of `c.len`), cycle `c` accepts
`accCount c * (P / c.len)` times. -/
theorem sum_range_cycleHit {c : ChrobakCycle} {P : ℕ} (h : c.len ∣ P) :
    ∑ t ∈ range P, cycleHit c t = accCount c * (P / c.len) := by
  conv_lhs => rw [← Nat.mul_div_cancel' h]
  exact sum_range_mul_cycleHit c _

/-- **Counting identity behind Theorem 5(a).** Over one common period `P`, the total number
of accepting paths of the cycle system equals `∑ₖ iₖ · (P / jₖ)`. -/
theorem sum_range_sysCount {cs : List ChrobakCycle} {P : ℕ} (hdvd : ∀ c ∈ cs, c.len ∣ P) :
    ∑ t ∈ range P, sysCount cs t = weightedSum cs P := by
  induction cs with
  | nil => simp [sysCount, weightedSum]
  | cons c cs ih =>
      simp only [sysCount, weightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finset.sum_add_distrib, sum_range_cycleHit (hdvd c List.mem_cons_self),
        ih (fun d hd => hdvd d (List.mem_cons_of_mem _ hd))]

/-- For an unambiguous cycle system, the weighted sum is at most the period. -/
theorem weightedSum_le {cs : List ChrobakCycle} {P : ℕ} (hdvd : ∀ c ∈ cs, c.len ∣ P)
    (hufa : ∀ m, sysCount cs m ≤ 1) : weightedSum cs P ≤ P := by
  rw [← sum_range_sysCount hdvd]
  calc ∑ t ∈ range P, sysCount cs t ≤ ∑ _t ∈ range P, 1 := Finset.sum_le_sum fun t _ => hufa t
    _ = P := by simp

/-- **Theorem 5(a), cycle part.** For an unambiguous cycle system and a common multiple
`P > 0` of its lengths, every offset is accepted iff `∑ₖ iₖ · (P / jₖ) = P`. -/
theorem cycles_universal_iff {cs : List ChrobakCycle} {P : ℕ} (hP : 0 < P)
    (hdvd : ∀ c ∈ cs, c.len ∣ P) (hufa : ∀ m, sysCount cs m ≤ 1) :
    (∀ m, 0 < sysCount cs m) ↔ weightedSum cs P = P := by
  rw [← sum_range_sysCount hdvd]
  constructor
  · intro h
    have hone : ∀ t ∈ range P, sysCount cs t = 1 := fun t _ => le_antisymm (hufa t) (h t)
    rw [Finset.sum_congr rfl hone]
    simp
  · intro h m
    have hsum : ∑ t ∈ range P, sysCount cs t = ∑ _t ∈ range P, 1 := by simp [h]
    have hall := (Finset.sum_eq_sum_iff_of_le fun t _ => hufa t).1 hsum
    have := hall (m % P) (mem_range.2 (Nat.mod_lt _ hP))
    rw [← sysCount_mod hdvd m]
    omega

/-! ## Section 2: Theorem 5(a) for automata in Chrobak normal form -/

/-- The automaton `C` accepts length `z`: some path of length `z` ends in an accepting state. -/
def Accepts (C : ChrobakNormalFormXNFA) (z : ℕ) : Prop :=
  0 < C.toUnaryXNFA.acceptPathCount z

/-- The automaton `C` is unambiguous: every length has at most one accepting path. -/
def IsUFA (C : ChrobakNormalFormXNFA) : Prop :=
  ∀ z, C.toUnaryXNFA.acceptPathCount z ≤ 1

/-- The automaton `C` accepts every length. -/
def IsUniversal (C : ChrobakNormalFormXNFA) : Prop :=
  ∀ z, Accepts C z

/-- Beyond the stem, the accepting path count is the cycle system's count at offset
`z - (tailLen + 1)`. -/
theorem acceptPathCount_eq_sysCount (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : C.tailLen < z) :
    C.toUnaryXNFA.acceptPathCount z = sysCount C.cycles (z - (C.tailLen + 1)) := by
  rw [C.acceptPathCount_cycle hz]
  simp only [Fin.getElem_fin]
  exact Fin.sum_univ_fun_getElem C.cycles (fun c => cycleHit c (z - (C.tailLen + 1)))

/-- On the stem, `C` accepts `z` iff stem state `z` is accepting. -/
theorem accepts_tail_iff (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : z ≤ C.tailLen) :
    Accepts C z ↔ C.tailAccept ⟨z, by omega⟩ = true := by
  unfold Accepts
  rw [C.acceptPathCount_tail hz]
  split <;> simp_all

/-- Beyond the stem, `C` accepts `z` iff the cycle count at offset `z - (tailLen + 1)` is
positive. -/
theorem accepts_cycle_iff (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : C.tailLen < z) :
    Accepts C z ↔ 0 < sysCount C.cycles (z - (C.tailLen + 1)) := by
  unfold Accepts
  rw [acceptPathCount_eq_sysCount C hz]

/-- An unambiguous automaton has an unambiguous cycle system. -/
theorem sysCount_le_one_of_isUFA {C : ChrobakNormalFormXNFA} (h : IsUFA C) (m : ℕ) :
    sysCount C.cycles m ≤ 1 := by
  have := h (C.tailLen + 1 + m)
  rwa [acceptPathCount_eq_sysCount C (by omega),
    show C.tailLen + 1 + m - (C.tailLen + 1) = m by omega] at this

/-- `C` is universal iff all stem states accept and the cycle system accepts every offset. -/
theorem isUniversal_iff_tail_and_cycles (C : ChrobakNormalFormXNFA) :
    IsUniversal C ↔ (∀ i, C.tailAccept i = true) ∧ ∀ m, 0 < sysCount C.cycles m := by
  constructor
  · intro h
    refine ⟨fun i => (accepts_tail_iff C (Nat.le_of_lt_succ i.isLt)).1 (h i), fun m => ?_⟩
    have := (accepts_cycle_iff C (by omega : C.tailLen < C.tailLen + 1 + m)).1 (h _)
    rwa [show C.tailLen + 1 + m - (C.tailLen + 1) = m by omega] at this
  · rintro ⟨ht, hc⟩ z
    by_cases hz : z ≤ C.tailLen
    · exact (accepts_tail_iff C hz).2 (ht _)
    · exact (accepts_cycle_iff C (by omega)).2 (hc _)

/-- **Theorem 5(a), exact criterion.** A UFA in Chrobak normal form is universal iff all stem
states accept and `∑ₖ iₖ · (P / jₖ) = P` for a common multiple `P > 0` of the cycle
lengths. -/
theorem universal_iff_weightedSum {C : ChrobakNormalFormXNFA} (hufa : IsUFA C) {P : ℕ}
    (hP : 0 < P) (hdvd : ∀ c ∈ C.cycles, c.len ∣ P) :
    IsUniversal C ↔ (∀ i, C.tailAccept i = true) ∧ weightedSum C.cycles P = P := by
  rw [isUniversal_iff_tail_and_cycles, cycles_universal_iff hP hdvd (sysCount_le_one_of_isUFA hufa)]

/-! ## Section 3: The paper's loop and its repair by aggregating equal lengths -/

/-- One step of the paper's loop: on input `(i, j)`, update `s := s·j + i·p` and `p := p·j`. -/
def loopStep (sp ij : ℕ × ℕ) : ℕ × ℕ :=
  (sp.1 * ij.2 + ij.1 * sp.2, sp.2 * ij.2)

/-- The paper's loop over a list of pairs `(i, j)`, started at `(s, p) = (0, 1)`. -/
def loopPairs (l : List (ℕ × ℕ)) : ℕ × ℕ :=
  l.foldl loopStep (0, 1)

/-- Product of the second components of a pair list. -/
def pairProd (l : List (ℕ × ℕ)) : ℕ :=
  (l.map Prod.snd).prod

/-- The weighted sum `∑ i · (P / j)` over a pair list. -/
def pairSum (l : List (ℕ × ℕ)) (P : ℕ) : ℕ :=
  (l.map fun ij => ij.1 * (P / ij.2)).sum

/-- Scaling the period scales the weighted sum, when every `j` divides the period. -/
theorem pairSum_mul {l : List (ℕ × ℕ)} {P : ℕ} (h : ∀ ij ∈ l, ij.2 ∣ P) (k : ℕ) :
    pairSum l (k * P) = k * pairSum l P := by
  induction l with
  | nil => simp [pairSum]
  | cons ij l ih =>
      simp only [pairSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
        Nat.mul_div_assoc k (h ij List.mem_cons_self)]
      ring

/-- Invariant of the loop: from `(s, p)`, it ends at `(s·Π + p·W, p·Π)` with `Π` the product
of the `j` and `W = ∑ i · (Π / j)`. -/
theorem foldl_loopStep (l : List (ℕ × ℕ)) (hpos : ∀ ij ∈ l, 0 < ij.2) (s p : ℕ) :
    l.foldl loopStep (s, p) = (s * pairProd l + p * pairSum l (pairProd l), p * pairProd l) := by
  induction l generalizing s p with
  | nil => simp [pairProd, pairSum]
  | cons ij l ih =>
      rw [List.foldl_cons, ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))]
      have hdvd : ∀ x ∈ l, x.2 ∣ pairProd l := fun x hx =>
        List.dvd_prod (List.mem_map_of_mem hx)
      have hj := hpos ij List.mem_cons_self
      have hsum : pairSum (ij :: l) (ij.2 * pairProd l) =
          ij.1 * pairProd l + ij.2 * pairSum l (pairProd l) := by
        simp only [pairSum, List.map_cons, List.sum_cons]
        rw [Nat.mul_div_cancel_left _ hj]
        exact congrArg _ (pairSum_mul hdvd ij.2)
      have hprod : pairProd (ij :: l) = ij.2 * pairProd l := by
        simp [pairProd]
      rw [hprod, hsum]
      simp only [loopStep, Prod.mk.injEq]
      constructor <;> ring

/-- The loop computes `(∑ i · (Π / j), Π)` with `Π` the product of the `j`. -/
theorem loopPairs_eq (l : List (ℕ × ℕ)) (hpos : ∀ ij ∈ l, 0 < ij.2) :
    loopPairs l = (pairSum l (pairProd l), pairProd l) := by
  unfold loopPairs
  rw [foldl_loopStep l hpos]
  simp

/-- The pairs `(iₖ, jₖ)` the published algorithm feeds to its loop, one per cycle. -/
def paperPairs (cs : List ChrobakCycle) : List (ℕ × ℕ) :=
  cs.map fun c => (accCount c, c.len)

/-- The published loop's output `(s, p)`, run over all cycles. -/
def paperLoop (cs : List ChrobakCycle) : ℕ × ℕ :=
  loopPairs (paperPairs cs)

/-- The product of all cycle lengths, with repetitions; the published loop's `p`. -/
def naivePeriod (cs : List ChrobakCycle) : ℕ :=
  (cs.map (·.len)).prod

/-- The published loop computes `p = ∏ₖ jₖ` and `s = ∑ₖ iₖ · (p / jₖ)`. -/
theorem paperLoop_eq (cs : List ChrobakCycle) :
    paperLoop cs = (weightedSum cs (naivePeriod cs), naivePeriod cs) := by
  unfold paperLoop
  rw [loopPairs_eq _ (by simp [paperPairs]; exact fun c _ => c.len_pos)]
  simp [pairSum, pairProd, paperPairs, weightedSum, naivePeriod, Function.comp_def]

/-- The distinct cycle lengths, as a duplicate-free list. -/
def lengthList (cs : List ChrobakCycle) : List ℕ :=
  (cs.map (·.len)).dedup

/-- The distinct cycle lengths, as a finite set. -/
def lengths (cs : List ChrobakCycle) : Finset ℕ :=
  (lengthList cs).toFinset

/-- Aggregated count `i_j`: the total number of accepting states over cycles of length `j`. -/
def aggAcc (cs : List ChrobakCycle) (j : ℕ) : ℕ :=
  (cs.map fun c => if c.len = j then accCount c else 0).sum

/-- The pairs `(i_j, j)` of the repaired algorithm, one per distinct length `j`. -/
def dedupPairs (cs : List ChrobakCycle) : List (ℕ × ℕ) :=
  (lengthList cs).map fun j => (aggAcc cs j, j)

/-- The repaired period: product of the distinct cycle lengths. -/
def dedupPeriod (cs : List ChrobakCycle) : ℕ :=
  ∏ j ∈ lengths cs, j

/-- The repaired weighted sum `∑_j i_j · (P / j)` over distinct lengths `j`. -/
def dedupSum (cs : List ChrobakCycle) (P : ℕ) : ℕ :=
  ∑ j ∈ lengths cs, aggAcc cs j * (P / j)

/-- Membership in the distinct lengths. -/
theorem mem_lengths {cs : List ChrobakCycle} {j : ℕ} :
    j ∈ lengths cs ↔ ∃ c ∈ cs, c.len = j := by
  simp [lengths, lengthList]

/-- Every cycle length is among the distinct lengths. -/
theorem len_mem_lengths {cs : List ChrobakCycle} {c : ChrobakCycle} (hc : c ∈ cs) :
    c.len ∈ lengths cs :=
  mem_lengths.2 ⟨c, hc, rfl⟩

/-- Distinct lengths are positive. -/
theorem pos_of_mem_lengths {cs : List ChrobakCycle} {j : ℕ} (hj : j ∈ lengths cs) : 0 < j := by
  obtain ⟨c, _, rfl⟩ := mem_lengths.1 hj
  exact c.len_pos

/-- Aggregating over any finite set of lengths that covers all cycles gives the paper's
weighted sum. -/
theorem sum_aggAcc_eq (cs : List ChrobakCycle) (S : Finset ℕ) (hS : ∀ c ∈ cs, c.len ∈ S)
    (P : ℕ) : ∑ j ∈ S, aggAcc cs j * (P / j) = weightedSum cs P := by
  induction cs with
  | nil => simp [aggAcc, weightedSum]
  | cons c cs ih =>
      have hrest := ih (fun d hd => hS d (List.mem_cons_of_mem _ hd))
      simp only [aggAcc, weightedSum, List.map_cons, List.sum_cons] at hrest ⊢
      simp only [add_mul, Finset.sum_add_distrib, hrest, ite_mul, zero_mul,
        Finset.sum_ite_eq, hS c List.mem_cons_self, ite_true]

/-- The repaired sum equals the paper's weighted sum for every period. -/
theorem dedupSum_eq (cs : List ChrobakCycle) (P : ℕ) : dedupSum cs P = weightedSum cs P :=
  sum_aggAcc_eq cs _ (fun _ hc => len_mem_lengths hc) P

/-- Every cycle length divides the repaired period. -/
theorem dvd_dedupPeriod {cs : List ChrobakCycle} {c : ChrobakCycle} (hc : c ∈ cs) :
    c.len ∣ dedupPeriod cs :=
  Finset.dvd_prod_of_mem _ (len_mem_lengths hc)

/-- The repaired period is positive. -/
theorem dedupPeriod_pos (cs : List ChrobakCycle) : 0 < dedupPeriod cs :=
  Finset.prod_induction (fun j => j) (fun x => 0 < x) (fun _ _ ha hb => Nat.mul_pos ha hb)
    Nat.one_pos fun _ hj => pos_of_mem_lengths hj

/-- The repaired loop computes the repaired pair `(∑_j i_j · (P / j), P)` with
`P = ∏_j j` over distinct lengths. -/
theorem loopPairs_dedupPairs (cs : List ChrobakCycle) :
    loopPairs (dedupPairs cs) = (dedupSum cs (dedupPeriod cs), dedupPeriod cs) := by
  have hnd : (lengthList cs).Nodup := List.nodup_dedup _
  have hprod : pairProd (dedupPairs cs) = dedupPeriod cs := by
    simp only [pairProd, dedupPairs, dedupPeriod, lengths, List.map_map, Function.comp_def]
    rw [List.prod_toFinset _ hnd]
  rw [loopPairs_eq _ (fun ij hij => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hij
    exact pos_of_mem_lengths (List.mem_toFinset.2 hj)), hprod]
  simp only [pairSum, dedupPairs, dedupSum, lengths, List.map_map, Function.comp_def]
  rw [List.sum_toFinset _ hnd]

/-- **Theorem 5(a), repaired form.** Universality of a UFA in Chrobak normal form, decided by
aggregated counts over the distinct cycle lengths. -/
theorem universal_iff_dedupSum {C : ChrobakNormalFormXNFA} (hufa : IsUFA C) :
    IsUniversal C ↔
      (∀ i, C.tailAccept i = true) ∧ dedupSum C.cycles (dedupPeriod C.cycles) =
        dedupPeriod C.cycles := by
  rw [dedupSum_eq]
  exact universal_iff_weightedSum hufa (dedupPeriod_pos _) (fun _ hc => dvd_dedupPeriod hc)

/-! ## Section 4: Size bounds for the repaired loop -/

/-- A finite set of `r` positive integers has sum at least `r (r + 1) / 2`. -/
theorem card_mul_succ_le_two_mul_sum (S : Finset ℕ) (h0 : 0 ∉ S) :
    S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
      have has : a ∉ s := fun ha => lt_irrefl a (hlt a ha)
      have hs0 : 0 ∉ s := fun h => h0 (mem_insert_of_mem h)
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ mem_insert_self a s)
      have hsub : s ⊆ (range a).erase 0 := fun x hx =>
        mem_erase.2 ⟨fun h => hs0 (h ▸ hx), mem_range.2 (hlt x hx)⟩
      have hcard : s.card ≤ a - 1 := by
        have := card_le_card hsub
        rwa [card_erase_of_mem (mem_range.2 (Nat.pos_of_ne_zero ha0)), card_range] at this
      have ih' := ih hs0
      rw [card_insert_of_notMem has, sum_insert has]
      have hle : s.card + 1 ≤ a := by omega
      nlinarith

/-- The distinct lengths sum to at most the total length of all cycles. -/
theorem sum_lengths_le (cs : List ChrobakCycle) :
    ∑ j ∈ lengths cs, j ≤ (cs.map (·.len)).sum := by
  have key : ∀ l : List ℕ, ∑ j ∈ l.toFinset, j ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.toFinset_cons, List.sum_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [insert_eq_of_mem ha]
          omega
        · rw [sum_insert ha]
          omega
  have := key (cs.map (·.len))
  simpa [lengths, lengthList, List.toFinset_dedup] using this

/-- The state count of an automaton in Chrobak normal form. -/
def numStates (C : ChrobakNormalFormXNFA) : ℕ :=
  Fintype.card (ChrobakState C.tailLen C.cycles)

/-- The total cycle length is below the state count. -/
theorem sum_len_lt_numStates (C : ChrobakNormalFormXNFA) :
    (C.cycles.map (·.len)).sum < numStates C := by
  unfold numStates
  rw [chrobakState_card]
  omega

/-- **Repaired count of cycles.** With `r` distinct cycle lengths and `n` states,
`r (r + 1) ≤ 2n`; hence `r ≤ 2⌊√n⌋ + 1`. -/
theorem numLengths_bound (C : ChrobakNormalFormXNFA) :
    (lengths C.cycles).card * ((lengths C.cycles).card + 1) ≤ 2 * numStates C ∧
      (lengths C.cycles).card ≤ 2 * Nat.sqrt (numStates C) + 1 := by
  have h1 := card_mul_succ_le_two_mul_sum (lengths C.cycles)
    (fun h => lt_irrefl 0 (pos_of_mem_lengths h))
  have h2 := sum_lengths_le C.cycles
  have h3 := sum_len_lt_numStates C
  have hA : (lengths C.cycles).card * ((lengths C.cycles).card + 1) ≤ 2 * numStates C := by
    omega
  refine ⟨hA, ?_⟩
  by_contra hcon
  have hr : 2 * Nat.sqrt (numStates C) + 2 ≤ (lengths C.cycles).card := by omega
  have hsq := Nat.lt_succ_sqrt (numStates C)
  set r := (lengths C.cycles).card
  set s := Nat.sqrt (numStates C)
  have : (2 * s + 2) * (2 * s + 2) ≤ r * (r + 1) :=
    Nat.mul_le_mul hr (by omega)
  nlinarith

/-- Every distinct cycle length is at most the state count. -/
theorem le_numStates_of_mem_lengths {C : ChrobakNormalFormXNFA} {j : ℕ}
    (hj : j ∈ lengths C.cycles) : j ≤ numStates C := by
  have h1 : j ≤ ∑ i ∈ lengths C.cycles, i :=
    Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hj
  have h2 := sum_lengths_le C.cycles
  have h3 := sum_len_lt_numStates C
  omega

/-- **Repaired period bound.** The repaired period is at most `n^r`, where `r` is the number
of distinct lengths, hence at most the paper's bound `n^(1 + 2⌊√n⌋)`. -/
theorem dedupPeriod_le_paper_bound (C : ChrobakNormalFormXNFA) :
    dedupPeriod C.cycles ≤ numStates C ^ (lengths C.cycles).card ∧
      dedupPeriod C.cycles ≤ numStates C ^ (1 + 2 * Nat.sqrt (numStates C)) := by
  have hA : dedupPeriod C.cycles ≤ numStates C ^ (lengths C.cycles).card :=
    Finset.prod_le_pow_card _ _ _ fun _ hj => le_numStates_of_mem_lengths hj
  refine ⟨hA, hA.trans (Nat.pow_le_pow_right ?_ ?_)⟩
  · have := sum_len_lt_numStates C
    omega
  · have := (numLengths_bound C).2
    omega

/-! ## Section 5: Negative control for the unrepaired loop -/

/-- A cycle of length `3` with no accepting state. -/
def rejectingThreeCycle : ChrobakCycle where
  len := 3
  len_pos := by norm_num
  accept := fun _ => false

/-- The list of `4999` rejecting cycles of length `3`. -/
def blowupCycles : List ChrobakCycle :=
  List.replicate 4999 rejectingThreeCycle

/-- A Chrobak normal form with a rejecting stem of `3` states and `4999` rejecting cycles of
length `3`: `15000` states in total. -/
def blowupCNF : ChrobakNormalFormXNFA where
  tailLen := 2
  tailAccept := fun _ => false
  cycles := blowupCycles

/-- `blowupCNF` has exactly `15000` states. -/
theorem blowupCNF_numStates : numStates blowupCNF = 15000 := by
  unfold numStates
  have hc : blowupCNF.cycles = List.replicate 4999 rejectingThreeCycle := rfl
  have ht : blowupCNF.tailLen = 2 := rfl
  have hl : rejectingThreeCycle.len = 3 := rfl
  rw [chrobakState_card, hc, ht, List.map_replicate, List.sum_replicate, hl]
  rfl

/-- `blowupCNF` is unambiguous: it has no accepting path at all. -/
theorem blowupCNF_isUFA : IsUFA blowupCNF := by
  intro z
  by_cases hz : z ≤ blowupCNF.tailLen
  · rw [blowupCNF.acceptPathCount_tail hz]
    simp [blowupCNF]
  · rw [acceptPathCount_eq_sysCount _ (by omega)]
    change sysCount (List.replicate 4999 rejectingThreeCycle) _ ≤ 1
    simp only [sysCount, List.map_replicate, List.sum_replicate]
    simp [cycleHit, rejectingThreeCycle]

/-- The paper's own number of moduli for `n = 15000`, namely `5⌊√n⌋ + 2`, is `612`. -/
theorem blowup_num_moduli : 5 * Nat.sqrt 15000 + 2 = 612 := by
  rw [← (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩ : 122 = Nat.sqrt 15000)]

/-- The unrepaired loop computes `p = 3^4999` on `blowupCNF`. -/
theorem blowup_paperLoop_period : (paperLoop blowupCNF.cycles).2 = 3 ^ 4999 := by
  have hc : blowupCNF.cycles = List.replicate 4999 rejectingThreeCycle := rfl
  have hl : rejectingThreeCycle.len = 3 := rfl
  rw [paperLoop_eq, naivePeriod, hc, List.map_replicate, List.prod_replicate, hl]

/-- **The paper's size bound fails without aggregation.** On `blowupCNF` (`n = 15000`
states), the unrepaired `p` exceeds `n^(1 + 2⌊√n⌋)`. -/
theorem blowup_exceeds_paper_bound :
    numStates blowupCNF ^ (1 + 2 * Nat.sqrt (numStates blowupCNF)) <
      (paperLoop blowupCNF.cycles).2 := by
  rw [blowup_paperLoop_period, blowupCNF_numStates,
    ← (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩ : 122 = Nat.sqrt 15000)]
  decide +kernel

/-- **The modular check is not justified without aggregation.** On `blowupCNF`, the
unrepaired `p` exceeds the product of any `612` (the paper's count `5⌊√n⌋ + 2`) moduli that
are each at most `4523`; the first `612` primes are such moduli. -/
theorem blowup_exceeds_moduli_product (Q : Finset ℕ) (hcard : Q.card ≤ 612)
    (hle : ∀ q ∈ Q, q ≤ 4523) : ∏ q ∈ Q, q < (paperLoop blowupCNF.cycles).2 := by
  rw [blowup_paperLoop_period]
  calc ∏ q ∈ Q, q ≤ 4523 ^ Q.card := Finset.prod_le_pow_card _ _ _ hle
    _ ≤ 4523 ^ 612 := Nat.pow_le_pow_right (by norm_num) hcard
    _ < 3 ^ 4999 := by decide +kernel

/-- On `blowupCNF`, the repaired period is just `3`, within the paper's bound. -/
theorem blowup_dedupPeriod : dedupPeriod blowupCNF.cycles = 3 := by
  have h : lengths blowupCNF.cycles = {3} := by
    ext j
    rw [mem_lengths, Finset.mem_singleton]
    change (∃ c ∈ List.replicate 4999 rejectingThreeCycle, c.len = j) ↔ j = 3
    simp only [List.mem_replicate]
    constructor
    · rintro ⟨c, ⟨_, rfl⟩, rfl⟩
      rfl
    · rintro rfl
      exact ⟨rejectingThreeCycle, ⟨by norm_num, rfl⟩, rfl⟩
  rw [dedupPeriod, h, Finset.prod_singleton]

/-! ## Section 6: The Chinese remainder check -/

/-- A product of pairwise coprime divisors of `n` divides `n`. -/
theorem prod_dvd_of_pairwise_coprime (Q : Finset ℕ) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    {n : ℕ} (h : ∀ q ∈ Q, q ∣ n) : ∏ q ∈ Q, q ∣ n := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a Q ha ih =>
      rw [prod_insert ha]
      have hQ' : (Q : Set ℕ).Pairwise Nat.Coprime := fun x hx y hy hxy =>
        hQ (by simp [Finset.mem_coe.1 hx]) (by simp [Finset.mem_coe.1 hy]) hxy
      have hcop : Nat.Coprime a (∏ q ∈ Q, q) := Nat.Coprime.prod_right fun b hb =>
        hQ (by simp) (by simp [hb]) (fun hab => ha (hab ▸ hb))
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self a Q))
        (ih hQ' fun q hq => h q (mem_insert_of_mem hq))

/-- **Chinese remainder check.** If pairwise coprime moduli have product larger than both
`s` and `p`, and `s ≡ p` modulo each, then `s = p`. -/
theorem eq_of_mod_eq_of_pairwise_coprime (Q : Finset ℕ) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    {s p : ℕ} (hs : s < ∏ q ∈ Q, q) (hp : p < ∏ q ∈ Q, q) (h : ∀ q ∈ Q, s % q = p % q) :
    s = p := by
  wlog hle : s ≤ p generalizing s p
  · exact (this hp hs (fun q hq => (h q hq).symm) (by omega)).symm
  have hdvd : ∏ q ∈ Q, q ∣ p - s := prod_dvd_of_pairwise_coprime Q hQ fun q hq =>
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (h q hq).symm)
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- One step of the loop with all arithmetic reduced modulo `q`. -/
def loopStepMod (q : ℕ) (sp ij : ℕ × ℕ) : ℕ × ℕ :=
  ((sp.1 * ij.2 + ij.1 * sp.2) % q, (sp.2 * ij.2) % q)

/-- The loop run modulo `q`, as in the paper's space-efficient algorithm. -/
def loopPairsMod (q : ℕ) (l : List (ℕ × ℕ)) : ℕ × ℕ :=
  l.foldl (loopStepMod q) (0 % q, 1 % q)

/-- Running the loop modulo `q` gives the residues of the exact loop. -/
theorem loopPairsMod_eq (q : ℕ) (l : List (ℕ × ℕ)) :
    loopPairsMod q l = ((loopPairs l).1 % q, (loopPairs l).2 % q) := by
  have key : ∀ (l : List (ℕ × ℕ)) (s p : ℕ), l.foldl (loopStepMod q) (s % q, p % q) =
      ((l.foldl loopStep (s, p)).1 % q, (l.foldl loopStep (s, p)).2 % q) := by
    intro l
    induction l with
    | nil => simp
    | cons ij l ih =>
        intro s p
        have hstep : loopStepMod q (s % q, p % q) ij =
            ((s * ij.2 + ij.1 * p) % q, (p * ij.2) % q) := by
          simp only [loopStepMod, Prod.mk.injEq]
          constructor
          · simp [Nat.add_mod, Nat.mul_mod]
          · simp [Nat.mul_mod]
        rw [List.foldl_cons, List.foldl_cons, hstep]
        exact ih _ _
  exact key l 0 1

/-- The repaired modular test: all stem states accept and, for every modulus `q`, the
repaired loop run modulo `q` ends with `s ≡ p`. -/
def repairedTest (C : ChrobakNormalFormXNFA) (Q : Finset ℕ) : Prop :=
  (∀ i, C.tailAccept i = true) ∧
    ∀ q ∈ Q, (loopPairsMod q (dedupPairs C.cycles)).1 = (loopPairsMod q (dedupPairs C.cycles)).2

/-- **Theorem 5(a), repaired modular algorithm.** For a UFA with `n` states and pairwise
coprime moduli whose product exceeds `n^(1 + 2⌊√n⌋)`, the repaired modular test decides
universality. -/
theorem universal_iff_repairedTest {C : ChrobakNormalFormXNFA} (hufa : IsUFA C)
    (Q : Finset ℕ) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hbig : numStates C ^ (1 + 2 * Nat.sqrt (numStates C)) < ∏ q ∈ Q, q) :
    IsUniversal C ↔ repairedTest C Q := by
  have hP : dedupPeriod C.cycles < ∏ q ∈ Q, q :=
    lt_of_le_of_lt (dedupPeriod_le_paper_bound C).2 hbig
  have hS : dedupSum C.cycles (dedupPeriod C.cycles) ≤ dedupPeriod C.cycles := by
    rw [dedupSum_eq]
    exact weightedSum_le (fun _ hc => dvd_dedupPeriod hc) (sysCount_le_one_of_isUFA hufa)
  rw [universal_iff_dedupSum hufa]
  unfold repairedTest
  simp only [loopPairsMod_eq, loopPairs_dedupPairs]
  refine and_congr Iff.rfl ⟨fun h q _ => by rw [h], fun h => ?_⟩
  exact eq_of_mod_eq_of_pairwise_coprime Q hQ (by omega) hP h

/-! ## Section 7: Theorem 5(b), inclusion -/

/-- The derived cycle system: same lengths as `cs`, with residue `x` of cycle `d` accepting
iff residue `(off + x · w) % d.len` of `d` is accepting. -/
def shiftCycles (cs : List ChrobakCycle) (off w : ℕ) : List ChrobakCycle :=
  cs.map fun d =>
    { len := d.len
      len_pos := d.len_pos
      accept := fun x => d.accept ⟨(off + x.val * w) % d.len, Nat.mod_lt _ d.len_pos⟩ }

/-- The derived system at index `i` counts exactly the original system at offset
`off + i · w`. -/
theorem sysCount_shiftCycles (cs : List ChrobakCycle) (off w i : ℕ) :
    sysCount (shiftCycles cs off w) i = sysCount cs (off + i * w) := by
  unfold sysCount shiftCycles
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, cycleHit]
  have hmod : (off + i % d.len * w) % d.len = (off + i * w) % d.len := by
    simp [Nat.add_mod, Nat.mul_mod]
  simp only [hmod]

/-- The derived system is unambiguous whenever the original is. -/
theorem shiftCycles_ufa {cs : List ChrobakCycle} (h : ∀ m, sysCount cs m ≤ 1) (off w : ℕ) :
    ∀ i, sysCount (shiftCycles cs off w) i ≤ 1 := fun i => by
  rw [sysCount_shiftCycles]
  exact h _

/-- The derived system has the same lengths as the original. -/
theorem lengths_shiftCycles (cs : List ChrobakCycle) (off w : ℕ) :
    lengths (shiftCycles cs off w) = lengths cs := by
  simp [lengths, lengthList, shiftCycles, List.map_map, Function.comp_def]

/-- The length at index `i` of the progression of `C₁`-words from cycle `c` with accepting
residue `a`. -/
def progTerm (C₁ : ChrobakNormalFormXNFA) (c : ChrobakCycle) (a : Fin c.len) (i : ℕ) : ℕ :=
  C₁.tailLen + 1 + a.val + i * c.len

/-- The offset into the cycles of `C₂` of the first progression term beyond the stem of `C₂`
(the term with index `C₂.tailLen + 1`). -/
def progOffset (C₁ C₂ : ChrobakNormalFormXNFA) (c : ChrobakCycle) (a : Fin c.len) : ℕ :=
  progTerm C₁ c a (C₂.tailLen + 1) - (C₂.tailLen + 1)

/-- The finitely many direct checks: stem words of `C₁`, and the first `C₂.tailLen + 1` terms
of each progression of `C₁`, are accepted by `C₂`. -/
def FiniteChecks (C₁ C₂ : ChrobakNormalFormXNFA) : Prop :=
  (∀ i : Fin (C₁.tailLen + 1), C₁.tailAccept i = true → Accepts C₂ i.val) ∧
    ∀ c ∈ C₁.cycles, ∀ a : Fin c.len, c.accept a = true →
      ∀ i ≤ C₂.tailLen, Accepts C₂ (progTerm C₁ c a i)

/-- Every derived cycle system of `C₂` (one per cycle and accepting residue of `C₁`) accepts
every index. -/
def DerivedUniversal (C₁ C₂ : ChrobakNormalFormXNFA) : Prop :=
  ∀ c ∈ C₁.cycles, ∀ a : Fin c.len, c.accept a = true →
    ∀ i, 0 < sysCount (shiftCycles C₂.cycles (progOffset C₁ C₂ c a) c.len) i

/-- Every progression term is accepted by `C₁`. -/
theorem accepts_progTerm (C₁ : ChrobakNormalFormXNFA) {c : ChrobakCycle} (hc : c ∈ C₁.cycles)
    {a : Fin c.len} (ha : c.accept a = true) (i : ℕ) : Accepts C₁ (progTerm C₁ c a i) := by
  unfold progTerm
  rw [accepts_cycle_iff C₁ (by omega),
    show C₁.tailLen + 1 + a.val + i * c.len - (C₁.tailLen + 1) = a.val + i * c.len by omega]
  have h1 := cycleHit_le_sysCount hc (a.val + i * c.len)
  have h2 : cycleHit c (a.val + i * c.len) = 1 := by
    rw [cycleHit_congr c (m' := a.val) (by rw [Nat.add_mul_mod_self_right])]
    simp [cycleHit, Nat.mod_eq_of_lt a.isLt, ha]
  omega

/-- Progression terms from index `C₂.tailLen + 1` on lie beyond the stem of `C₂`, at the
predicted cycle offset. -/
theorem progTerm_shift (C₁ C₂ : ChrobakNormalFormXNFA) (c : ChrobakCycle) (a : Fin c.len)
    (i : ℕ) :
    C₂.tailLen < progTerm C₁ c a (C₂.tailLen + 1 + i) ∧
      progTerm C₁ c a (C₂.tailLen + 1 + i) - (C₂.tailLen + 1) =
        progOffset C₁ C₂ c a + i * c.len := by
  unfold progOffset progTerm
  have hl := c.len_pos
  have hge : C₂.tailLen + 1 ≤ (C₂.tailLen + 1) * c.len := Nat.le_mul_of_pos_right _ hl
  rw [Nat.add_mul (C₂.tailLen + 1) i c.len]
  constructor <;> omega

/-- **Theorem 5(b), structural form.** `L(C₁) ⊆ L(C₂)` iff the finite checks pass and every
derived cycle system of `C₂` accepts every index. -/
theorem inclusion_iff (C₁ C₂ : ChrobakNormalFormXNFA) :
    (∀ z, Accepts C₁ z → Accepts C₂ z) ↔ FiniteChecks C₁ C₂ ∧ DerivedUniversal C₁ C₂ := by
  constructor
  · intro hsub
    refine ⟨⟨fun i hi => hsub _ ((accepts_tail_iff C₁ (Nat.le_of_lt_succ i.isLt)).2 hi),
      fun c hc a ha i _ => hsub _ (accepts_progTerm C₁ hc ha i)⟩, ?_⟩
    intro c hc a ha i
    obtain ⟨hlt, heq⟩ := progTerm_shift C₁ C₂ c a i
    have := (accepts_cycle_iff C₂ hlt).1 (hsub _ (accepts_progTerm C₁ hc ha _))
    rwa [heq, ← sysCount_shiftCycles] at this
  · rintro ⟨⟨htail, hfin⟩, hder⟩ z hz
    by_cases hzt : z ≤ C₁.tailLen
    · exact htail ⟨z, by omega⟩ ((accepts_tail_iff C₁ hzt).1 hz)
    · have hz' := (accepts_cycle_iff C₁ (by omega)).1 hz
      obtain ⟨c, hc, hca⟩ := exists_accept_of_sysCount_pos hz'
      set m := z - (C₁.tailLen + 1) with hm
      set a : Fin c.len := ⟨m % c.len, Nat.mod_lt _ c.len_pos⟩
      have hzeq : z = progTerm C₁ c a (m / c.len) := by
        unfold progTerm
        have := Nat.mod_add_div m c.len
        rw [Nat.mul_comm] at this
        simp only [a]
        omega
      rw [hzeq]
      by_cases hq : m / c.len ≤ C₂.tailLen
      · exact hfin c hc a hca _ hq
      · obtain ⟨i, hi⟩ : ∃ i, m / c.len = C₂.tailLen + 1 + i :=
          ⟨m / c.len - (C₂.tailLen + 1), by omega⟩
        rw [hi]
        obtain ⟨hlt, heq⟩ := progTerm_shift C₁ C₂ c a i
        rw [accepts_cycle_iff C₂ hlt, heq, ← sysCount_shiftCycles]
        exact hder c hc a hca i

/-- **Theorem 5(b), decision procedure.** If `C₂` is a UFA, then `L(C₁) ⊆ L(C₂)` iff the
finite checks pass and, for every cycle `c` of `C₁` and accepting residue `a`, the derived
cycle system passes the exact test of part (a) over the distinct lengths of `C₂`. -/
theorem inclusion_iff_weightedSum (C₁ C₂ : ChrobakNormalFormXNFA) (h₂ : IsUFA C₂) :
    (∀ z, Accepts C₁ z → Accepts C₂ z) ↔
      FiniteChecks C₁ C₂ ∧ ∀ c ∈ C₁.cycles, ∀ a : Fin c.len, c.accept a = true →
        dedupSum (shiftCycles C₂.cycles (progOffset C₁ C₂ c a) c.len) (dedupPeriod C₂.cycles) =
          dedupPeriod C₂.cycles := by
  rw [inclusion_iff]
  refine and_congr Iff.rfl (forall₂_congr fun c _ => forall₂_congr fun a _ => ?_)
  rw [dedupSum_eq]
  refine cycles_universal_iff (dedupPeriod_pos _) (fun d hd => ?_)
    (shiftCycles_ufa (sysCount_le_one_of_isUFA h₂) _ _)
  show d.len ∣ ∏ j ∈ lengths C₂.cycles, j
  rw [← lengths_shiftCycles C₂.cycles (progOffset C₁ C₂ c a) c.len]
  exact Finset.dvd_prod_of_mem _ (len_mem_lengths hd)

end PNP.CzerwinskiDGHJSS23UniversalityInclusionTheorem
