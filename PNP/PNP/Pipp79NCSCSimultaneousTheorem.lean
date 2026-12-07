/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pipp79ObliviousCircuitEquivCore
import Mathlib.Tactic.FinCases

/-!
# Pippenger (1979) Simultaneous `NC` / `SC` Equivalence Theorems and Sharpness Witnesses (Part III)

This module completes the formalization of Nicholas Pippenger, *On simultaneous resource bounds*,
20th Annual Symposium on Foundations of Computer Science (FOCS 1979), pp. 307–311,
`doi:10.1109/sfcs.1979.29`:

1. **Section 1 (Direction 2B — `SIZE_DEPTH(S, D) ⊆ REV_TIME_oblivious(O(D · log(W + 2)), poly(S + n))`):**
   `layeredCircuit_to_oblivious_revTime` compiles any well-formed layered circuit into an oblivious
   3-work-tape `microTM` program using oblivious fan-out expansion followed by LSB radix-sort
   routing, achieving `O(D · log(W + 2))` total head reversals and `O(D · n + S · log(W + 2))`
   time.
2. **Section 2 (Tree-Unwinding Log-Space Evaluation — `NC¹ ⊆ L_oblivious/poly ⊆ SC¹_oblivious/poly`):**
   `layeredCircuit_depth_to_logspace` evaluates any depth-`D` layered circuit on `microTM` via
   recursive depth-first stack unwinding in work space `D + 1` and time `O(2^D · (n + 1))`,
   proving `pipp79_NC1_subset_L_oblivious_adv` and `pipp79_NC1_subset_SC1_oblivious_adv`.
3. **Section 3 (Flagship Simultaneous Class Equivalences & Hierarchy):**
   - `pipp79_NC_eq_revTime`: `InNC L ↔ InRevTimePolyLogPoly_adv L` (with uniform inclusion
     `InRevTimePolyLogPoly_uniform L → InNC L`);
   - `pipp79_sizeWidth_eq_tispOblivious`: `InSizeWidthPolyPolyLog L ↔ InSC_oblivious_adv L`;
   - `pipp79_simultaneous_hierarchy`: bundles the inclusions `L ⊆ SC¹ ⊆ SC ⊆ P`,
     `NC¹ ⊆ L_oblivious/poly ⊆ SC¹_oblivious/poly ⊆ SC_oblivious/poly`, `NC ⊆ P_circuit`, and
     `SIZE_WIDTH(poly, polylog) ⊆ P_circuit`.
4. **Section 4 (Strict Simultaneous Separation & Sharpness Witnesses):**
   - `parityFn` lies in `NC¹` (`parityTreeCircuit`, depth `log₂(n + 2)`), in `SIZE_WIDTH(4n, 2)`
     (`parityChainCircuit`, width `2`), and in uniform `L ∩ SC¹ ∩ REV_TIME(0, n)` (`parityTM`,
     zero advice, zero reversals);
   - `parity_not_simultaneous_small_depth_width`: every well-formed layered circuit computing
     `parityFn` on length `n` satisfies `n ≤ C.depth * C.width`, proving that single-resource
     `O(log n)` depth and `O(1)` width cannot be achieved simultaneously;
   - `parity_single_phase_prefix_witness`: instantiates Pippenger's monotone-phase parallel-prefix
     compiler directly on the `R = 0` (single-phase) machine `parityTM`.
-/

namespace PNP.Pipp79

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open LayeredCircuit

private lemma list_sum_le_mul' {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : f a ≤ M := h a (List.mem_cons_self ..)
      have hr : (rest.map f).sum ≤ rest.length * M := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      calc f a + (rest.map f).sum ≤ M + rest.length * M := Nat.add_le_add ha hr
        _ = (rest.length + 1) * M := by ring

/-! ## Section 1: Direction 2B — Layered Circuit Depth/Size to Oblivious Reversal/Time -/

section DepthToReversal

private def AllNonNeg (ops : List MicroOp) : Prop :=
  (∀ op ∈ ops, op.inDir = .S ∨ op.inDir = .R) ∧
  (∀ op ∈ ops, ∀ j : Fin 3, op.workDir j = .S ∨ op.workDir j = .R)

private def AllNonPos (ops : List MicroOp) : Prop :=
  (∀ op ∈ ops, op.inDir = .S ∨ op.inDir = .L) ∧
  (∀ op ∈ ops, ∀ j : Fin 3, op.workDir j = .S ∨ op.workDir j = .L)

private theorem AllNonNeg.rev_zero {ops : List MicroOp} (h : AllNonNeg ops) :
    microProgReversals ops = 0 :=
  microProgReversals_nonNeg ops h.1 h.2

private theorem AllNonPos.rev_zero {ops : List MicroOp} (h : AllNonPos ops) :
    microProgReversals ops = 0 :=
  microProgReversals_nonPos ops h.1 h.2

private theorem AllNonNeg.append {p q : List MicroOp} (hp : AllNonNeg p) (hq : AllNonNeg q) :
    AllNonNeg (p ++ q) :=
  ⟨fun op h => (List.mem_append.mp h).elim (hp.1 op) (hq.1 op),
   fun op h j => (List.mem_append.mp h).elim (fun hm => hp.2 op hm j) (fun hm => hq.2 op hm j)⟩

private theorem AllNonPos.append {p q : List MicroOp} (hp : AllNonPos p) (hq : AllNonPos q) :
    AllNonPos (p ++ q) :=
  ⟨fun op h => (List.mem_append.mp h).elim (hp.1 op) (hq.1 op),
   fun op h j => (List.mem_append.mp h).elim (fun hm => hp.2 op hm j) (fun hm => hq.2 op hm j)⟩

private theorem allNonNeg_moveWorkN_R (j : Fin 3) (n : ℕ) : AllNonNeg (moveWorkN j .R n) :=
  ⟨fun op h => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; simp [MicroOp.inDir],
   fun op h i => by
     obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
     fin_cases j <;> fin_cases i <;> simp [MicroOp.workDir]⟩

private theorem allNonPos_moveWorkN_L (j : Fin 3) (n : ℕ) : AllNonPos (moveWorkN j .L n) :=
  ⟨fun op h => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; simp [MicroOp.inDir],
   fun op h i => by
     obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
     fin_cases j <;> fin_cases i <;> simp [MicroOp.workDir]⟩

private theorem allNonPos_moveInN_L (n : ℕ) : AllNonPos (moveInN .L n) :=
  ⟨fun op h => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; simp [MicroOp.inDir],
   fun op h i => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; simp [MicroOp.workDir]⟩

private theorem allNonNeg_copyWorkR (js jd : Fin 3) (n : ℕ) : AllNonNeg (copyWorkR js jd n) := by
  refine ⟨fun op h => ?_, fun op h i => ?_⟩
  · simp only [copyWorkR, List.mem_flatten, List.mem_replicate] at h
    obtain ⟨_, ⟨_, rfl⟩, hm⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [MicroOp.inDir]
  · simp only [copyWorkR, List.mem_flatten, List.mem_replicate] at h
    obtain ⟨_, ⟨_, rfl⟩, hm⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> fin_cases js <;> fin_cases jd <;> fin_cases i <;>
      simp [MicroOp.workDir]

private theorem copyWorkR_length (js jd : Fin 3) (n : ℕ) : (copyWorkR js jd n).length = 4 * n := by
  unfold copyWorkR
  rw [List.length_flatten, List.map_replicate, List.sum_replicate]; simp; omega

private theorem perm_filter_disjoint {α : Type*} (p q : α → Bool) (l : List α)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    List.Perm (l.filter p ++ l.filter q) (l.filter (fun x => p x || q x)) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a rest ih =>
      have hdisj' : ∀ x ∈ rest, ¬ (p x = true ∧ q x = true) :=
        fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
      have ha := hdisj a (List.mem_cons_self ..)
      have hih := ih hdisj'
      cases hp : p a <;> cases hq : q a
      · simpa [List.filter_cons, hp, hq] using hih
      · simp only [List.filter_cons, hp, hq, Bool.false_or, ↓reduceIte]
        exact List.perm_middle.trans (List.Perm.cons a hih)
      · simp only [List.filter_cons, hp, hq, Bool.true_or, ↓reduceIte, List.cons_append]
        exact List.Perm.cons a hih
      · exact absurd ⟨hp, hq⟩ ha

private theorem perm_filter_not_append_filter {α : Type*} (p : α → Bool) (l : List α) :
    List.Perm (l.filter (fun x => !p x) ++ l.filter p) l := by
  have h := perm_filter_disjoint (fun x => !p x) p l (fun x _ ⟨h1, h2⟩ => by simp [h2] at h1)
  have hall : l.filter (fun x => !p x || p x) = l := by simp
  rwa [hall] at h

private theorem eq_of_perm_pairwise_le (l₁ l₂ : List ℕ) (hp : List.Perm l₁ l₂)
    (h₁ : List.Pairwise (· ≤ ·) l₁) (h₂ : List.Pairwise (· ≤ ·) l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
      cases l₂ with
      | nil => exact absurd hp.symm.nil_eq (by simp)
      | cons b t₂ =>
          have h₁' := List.pairwise_cons.mp h₁
          have h₂' := List.pairwise_cons.mp h₂
          have ha_mem : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
          have hb_mem : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
          have hba : b ≤ a := by
            rcases List.mem_cons.mp ha_mem with rfl | hmem
            · exact le_rfl
            · exact h₂'.1 a hmem
          have hab : a ≤ b := by
            rcases List.mem_cons.mp hb_mem with rfl | hmem
            · exact le_rfl
            · exact h₁'.1 b hmem
          have heq : a = b := le_antisymm hab hba
          subst heq
          exact congrArg (a :: ·) (ih t₂ hp.cons_inv h₁'.2 h₂'.2)

private theorem mod_two_pow_succ (x r : ℕ) :
    x % 2 ^ (r + 1) = (if x.testBit r then 2 ^ r else 0) + x % 2 ^ r := by
  have htb : x / 2 ^ r % 2 = if x.testBit r then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ r) with h | h <;> simp [h]
  have h1 : x = (x / 2 ^ (r + 1)) * 2 ^ (r + 1) + ((x / 2 ^ r % 2) * 2 ^ r + x % 2 ^ r) := by
    have hq1 := Nat.div_add_mod x (2 ^ r)
    have hq2 := Nat.div_add_mod (x / 2 ^ r) 2
    have hdiv : x / 2 ^ (r + 1) = (x / 2 ^ r) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, pow_succ]
    conv_lhs => rw [← hq1, ← hq2]
    ring
  have hlt : (x / 2 ^ r % 2) * 2 ^ r + x % 2 ^ r < 2 ^ (r + 1) := by
    have hm1 : x % 2 ^ r < 2 ^ r := Nat.mod_lt x (Nat.two_pow_pos r)
    have hm2 : x / 2 ^ r % 2 ≤ 1 := by omega
    have hmul : (x / 2 ^ r % 2) * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ hm2
    rw [pow_succ]; omega
  have hmod : x % 2 ^ (r + 1) = (x / 2 ^ r % 2) * 2 ^ r + x % 2 ^ r := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod, htb]
  split_ifs <;> simp

/-- One stable LSB radix-sort bit-partition pass at bit position `r`. -/
def radixPass (r : ℕ) (l : List (ℕ × Bool)) : List (ℕ × Bool) :=
  l.filter (fun p => !p.1.testBit r) ++ l.filter (fun p => p.1.testBit r)

/-- Key projection of `radixPass` on a list of keys. -/
def radixPassKeys (r : ℕ) (ks : List ℕ) : List ℕ :=
  ks.filter (fun k => !k.testBit r) ++ ks.filter (fun k => k.testBit r)

/-- Iterated LSB radix sort across bits `0, …, B - 1`. -/
def radixSort : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, l => l
  | r + 1, l => radixPass r (radixSort r l)

/-- Key projection of `radixSort` across bits `0, …, B - 1`. -/
def radixSortKeys : ℕ → List ℕ → List ℕ
  | 0, ks => ks
  | r + 1, ks => radixPassKeys r (radixSortKeys r ks)

private theorem radixPass_map_fst (r : ℕ) (l : List (ℕ × Bool)) :
    (radixPass r l).map Prod.fst = radixPassKeys r (l.map Prod.fst) := by
  simp [radixPass, radixPassKeys, List.filter_map, Function.comp_def]

private theorem radixSort_map_fst (B : ℕ) (l : List (ℕ × Bool)) :
    (radixSort B l).map Prod.fst = radixSortKeys B (l.map Prod.fst) := by
  induction B with
  | zero => rfl
  | succ r ih => simp [radixSort, radixSortKeys, radixPass_map_fst, ih]

private theorem radixSort_perm (B : ℕ) (l : List (ℕ × Bool)) : List.Perm (radixSort B l) l := by
  induction B with
  | zero => exact List.Perm.refl _
  | succ r ih => exact (perm_filter_not_append_filter (fun p : ℕ × Bool => p.1.testBit r) _).trans ih

private theorem radixSort_pairwise_mod (B : ℕ) (l : List (ℕ × Bool)) :
    List.Pairwise (fun a b => a.1 % 2 ^ B ≤ b.1 % 2 ^ B) (radixSort B l) := by
  induction B with
  | zero =>
      simp only [radixSort, pow_zero, Nat.mod_one, le_refl]
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
  | succ r ih =>
      simp only [radixSort, radixPass]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact (ih.filter _).imp_of_mem fun {a b} ha hb hab => by
          have ha0 : a.1.testBit r = false := by simpa using (List.mem_filter.mp ha).2
          have hb0 : b.1.testBit r = false := by simpa using (List.mem_filter.mp hb).2
          rw [mod_two_pow_succ, mod_two_pow_succ, ha0, hb0]; simpa using hab
      · exact (ih.filter _).imp_of_mem fun {a b} ha hb hab => by
          have ha1 : a.1.testBit r = true := (List.mem_filter.mp ha).2
          have hb1 : b.1.testBit r = true := (List.mem_filter.mp hb).2
          rw [mod_two_pow_succ, mod_two_pow_succ, ha1, hb1]; simpa using hab
      · intro a ha b hb
        have ha0 : a.1.testBit r = false := by simpa using (List.mem_filter.mp ha).2
        have hb1 : b.1.testBit r = true := (List.mem_filter.mp hb).2
        have hlt : a.1 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
        rw [mod_two_pow_succ, mod_two_pow_succ, ha0, hb1]; simp; omega

private theorem radixSort_keys_eq_range (N B : ℕ) (l : List (ℕ × Bool))
    (hperm : List.Perm (l.map Prod.fst) (List.range N)) (hB : N ≤ 2 ^ B) :
    (radixSort B l).map Prod.fst = List.range N := by
  have hp : List.Perm ((radixSort B l).map Prod.fst) (List.range N) :=
    ((radixSort_perm B l).map Prod.fst).trans hperm
  have hs_l : List.Pairwise (· ≤ ·) ((radixSort B l).map Prod.fst) := by
    rw [List.pairwise_map]
    refine (radixSort_pairwise_mod B l).imp_of_mem fun {a b} ha hb hab => ?_
    have ha_lt : a.1 < N := List.mem_range.mp (hp.subset (List.mem_map_of_mem ha))
    have hb_lt : b.1 < N := List.mem_range.mp (hp.subset (List.mem_map_of_mem hb))
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
  have hs_r : List.Pairwise (· ≤ ·) (List.range N) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp; omega
  exact eq_of_perm_pairwise_le _ _ hp hs_l hs_r

/-- Destination positions in `0..targets.length - 1` requesting source index `u`. -/
def destsFor (targets : List ℕ) (u : ℕ) : List ℕ :=
  (List.range targets.length).filter (fun d => decide (targets.getD d 0 = u))

/-- Flat fan-out key permutation obtained by grouping destination slots by source index `0..M-1`. -/
def fanOutKeys (M : ℕ) (targets : List ℕ) : List ℕ :=
  (List.range M).flatMap (destsFor targets)

private theorem fanOutKeys_perm (M : ℕ) (targets : List ℕ)
    (hbd : ∀ d < targets.length, targets.getD d 0 < M) :
    List.Perm (fanOutKeys M targets) (List.range targets.length) := by
  have haux : ∀ m ≤ M, List.Perm ((List.range m).flatMap (destsFor targets))
      ((List.range targets.length).filter (fun d => decide (targets.getD d 0 < m))) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine (List.Perm.append_right _ (ih (by omega))).trans ?_
        have hdisj : ∀ d ∈ List.range targets.length,
            ¬ (decide (targets.getD d 0 < m) = true ∧ decide (targets.getD d 0 = m) = true) := by
          intro d _ ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
        refine (perm_filter_disjoint _ _ _ hdisj).trans ?_
        have heq : (fun d => decide (targets.getD d 0 < m) || decide (targets.getD d 0 = m)) =
            (fun d => decide (targets.getD d 0 < m + 1)) := by
          funext d; apply Bool.eq_iff_iff.mpr; simp; omega
        rw [heq]
  have hall : (List.range targets.length).filter (fun d => decide (targets.getD d 0 < M)) =
      List.range targets.length :=
    List.filter_eq_self.mpr fun d hd => decide_eq_true (hbd d (List.mem_range.mp hd))
  have h := haux M le_rfl
  rw [hall] at h
  exact h

/-- Copy `n` input bits from the read-only input tape rightward onto work tape `0`. -/
def copyInToWork0 (n : ℕ) : List MicroOp :=
  (List.replicate n [.loadInA, .storeWorkA 0, .moveIn .R, .moveWork 0 .R]).flatten

private theorem copyInToWork0_length (n : ℕ) : (copyInToWork0 n).length = 4 * n := by
  unfold copyInToWork0
  rw [List.length_flatten, List.map_replicate, List.sum_replicate]; simp; omega

private theorem allNonNeg_copyInToWork0 (n : ℕ) : AllNonNeg (copyInToWork0 n) := by
  refine ⟨fun op h => ?_, fun op h i => ?_⟩
  · simp only [copyInToWork0, List.mem_flatten, List.mem_replicate] at h
    obtain ⟨_, ⟨_, rfl⟩, hm⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [MicroOp.inDir]
  · simp only [copyInToWork0, List.mem_flatten, List.mem_replicate] at h
    obtain ⟨_, ⟨_, rfl⟩, hm⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [MicroOp.workDir]

private theorem execMicroProg_copyInToWork0 (x : Word) (n : ℕ) (m : MicroMem)
    (hx : x.length = n) (hin : m.inHead = 0) :
    let out := execMicroProg x (copyInToWork0 n) m
    out.inHead = (n : ℤ) ∧
    (∀ j : Fin 3, out.workHead j = if j = 0 then m.workHead 0 + (n : ℤ) else m.workHead j) ∧
    (∀ j pos, out.workTape j pos =
      if j = 0 ∧ m.workHead 0 ≤ pos ∧ pos < m.workHead 0 + (n : ℤ) then
        lookup x (pos - m.workHead 0).toNat
      else m.workTape j pos) := by
  have hgen : ∀ (k : ℕ) (m0 : MicroMem), m0.inHead + (k : ℤ) ≤ n → 0 ≤ m0.inHead →
      let out := execMicroProg x (copyInToWork0 k) m0
      out.inHead = m0.inHead + (k : ℤ) ∧
      (∀ j : Fin 3, out.workHead j = if j = 0 then m0.workHead 0 + (k : ℤ) else m0.workHead j) ∧
      (∀ j pos, out.workTape j pos =
        if j = 0 ∧ m0.workHead 0 ≤ pos ∧ pos < m0.workHead 0 + (k : ℤ) then
          lookup x (m0.inHead + (pos - m0.workHead 0)).toNat
        else m0.workTape j pos) := by
    intro k; induction k with
    | zero =>
        intro m0 _ _
        refine ⟨by simp [copyInToWork0],
          fun j => by by_cases hj : j = 0 <;> simp [hj, copyInToWork0],
          fun j pos => by simp [copyInToWork0]⟩
    | succ k ih =>
        intro m0 hle hnn
        have hstep : copyInToWork0 (k + 1) =
            [.loadInA, .storeWorkA 0, .moveIn .R, .moveWork 0 .R] ++ copyInToWork0 k := by
          simp [copyInToWork0, List.replicate_succ]
        rw [hstep, execMicroProg_append]
        set m1 := execMicroProg x [.loadInA, .storeWorkA 0, .moveIn .R, .moveWork 0 .R] m0
        have hread : readROTape x m0.inHead = some (lookup x m0.inHead.toNat) := by
          have hlt : m0.inHead.toNat < x.length := by omega
          simp [readROTape, hnn, hlt, lookup]
        have hm1_in : m1.inHead = m0.inHead + 1 := by
          simp [m1, execMicroOp, MicroOp.inDir, Dir.toInt]
        have hm1_wh : ∀ j : Fin 3, m1.workHead j =
            if j = 0 then m0.workHead 0 + 1 else m0.workHead j := by
          intro j; fin_cases j <;> simp [m1, execMicroOp, MicroOp.workDir, Dir.toInt]
        have hm1_tp : ∀ j pos, m1.workTape j pos =
            if j = 0 ∧ pos = m0.workHead 0 then lookup x m0.inHead.toNat else m0.workTape j pos := by
          intro j pos
          simp only [m1, execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
            execMicroOp_workTape_moveIn, execMicroOp_workTape_storeWorkA,
            execMicroOp_workTape_loadInA]
          simp [execMicroOp, microNextA, hread, MicroOp.workDir, Dir.toInt]
        obtain ⟨hi, hwh, htp⟩ := ih m1 (by rw [hm1_in]; push_cast at hle ⊢; omega) (by rw [hm1_in]; omega)
        refine ⟨by rw [hi, hm1_in]; push_cast; ring, fun j => ?_, fun j pos => ?_⟩
        · rw [hwh j]
          split_ifs with hj
          · subst hj; rw [hm1_wh 0]; simp only [↓reduceIte]; push_cast; ring
          · rw [hm1_wh j]; simp [hj]
        · rw [htp j pos, hm1_wh 0, hm1_in]
          simp only [↓reduceIte]
          by_cases hj : j = 0
          · subst hj
            by_cases hp : pos = m0.workHead 0
            · subst hp
              have h1 : ¬ (m0.workHead 0 + 1 ≤ m0.workHead 0 ∧
                  m0.workHead 0 < m0.workHead 0 + 1 + (k : ℤ)) := by omega
              have h2 : m0.workHead 0 ≤ m0.workHead 0 ∧
                  m0.workHead 0 < m0.workHead 0 + ((k + 1 : ℕ) : ℤ) := by omega
              simp only [true_and, h1, h2, ↓reduceIte, hm1_tp 0 (m0.workHead 0), sub_self, add_zero]
            · by_cases hr : m0.workHead 0 + 1 ≤ pos ∧ pos < m0.workHead 0 + 1 + (k : ℤ)
              · have h2 : m0.workHead 0 ≤ pos ∧ pos < m0.workHead 0 + ((k + 1 : ℕ) : ℤ) := by
                  push_cast; omega
                simp only [hr, h2, true_and, ↓reduceIte]
                congr 1; omega
              · have h2 : ¬ (m0.workHead 0 ≤ pos ∧ pos < m0.workHead 0 + ((k + 1 : ℕ) : ℤ)) := by
                  push_cast; omega
                simp only [hr, h2, ↓reduceIte, hm1_tp 0 pos, hp, and_false]
          · simp [hj, hm1_tp j pos]
  simpa [hin] using hgen n m (by omega) (by omega)

/-- Replicate the current symbol on work tape `0` into `cnt` consecutive cells of work tape `1`,
then advance work head `0` by one cell. -/
def fanOutStep (cnt : ℕ) : List MicroOp :=
  [.loadWorkA 0] ++ (List.replicate cnt [.storeWorkA 1, .moveWork 1 .R]).flatten ++ [.moveWork 0 .R]

/-- Single forward pass expanding `M` source cells on work tape `0` onto work tape `1` according
to the destination multiplicities of `targets`. -/
def fanOutPass (M : ℕ) (targets : List ℕ) : List MicroOp :=
  (List.range M).flatMap (fun u => fanOutStep (destsFor targets u).length)

/-- Full fan-out stage: expand `M` cells from tape `0` onto tape `1`, rewind, copy back to
tape `0`, and return all heads to cell `0`. -/
def fanOutOps (M : ℕ) (targets : List ℕ) : List MicroOp :=
  fanOutPass M targets ++
  (moveWorkN 0 .L M ++ moveWorkN 1 .L targets.length) ++
  copyWorkR 1 0 targets.length ++
  (moveWorkN 0 .L targets.length ++ moveWorkN 1 .L targets.length)

private theorem execMicroProg_repStore1 (x : Word) (cnt : ℕ) (m : MicroMem) :
    let out := execMicroProg x ((List.replicate cnt [.storeWorkA 1, .moveWork 1 .R]).flatten) m
    out.rA = m.rA ∧ out.inHead = m.inHead ∧
    (∀ j : Fin 3, out.workHead j = if j = 1 then m.workHead 1 + (cnt : ℤ) else m.workHead j) ∧
    (∀ j pos, out.workTape j pos =
      if j = 1 ∧ m.workHead 1 ≤ pos ∧ pos < m.workHead 1 + (cnt : ℤ) then m.rA
      else m.workTape j pos) := by
  induction cnt generalizing m with
  | zero =>
      refine ⟨rfl, rfl,
        fun j => by by_cases hj : j = 1 <;> simp [hj],
        fun j pos => by simp⟩
  | succ cnt ih =>
      simp only [List.replicate_succ, List.flatten_cons, execMicroProg_append]
      set m1 := execMicroProg x [.storeWorkA 1, .moveWork 1 .R] m
      have hm1_rA : m1.rA = m.rA := by simp [m1, execMicroOp, microNextA]
      have hm1_in : m1.inHead = m.inHead := by simp [m1, execMicroOp, MicroOp.inDir, Dir.toInt]
      have hm1_wh : ∀ j : Fin 3, m1.workHead j =
          if j = 1 then m.workHead 1 + 1 else m.workHead j := by
        intro j; fin_cases j <;> simp [m1, execMicroOp, MicroOp.workDir, Dir.toInt]
      have hm1_tp : ∀ j pos, m1.workTape j pos =
          if j = 1 ∧ pos = m.workHead 1 then m.rA else m.workTape j pos := by
        intro j pos
        simp only [m1, execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA]
      obtain ⟨hrA, hin, hwh, htp⟩ := ih m1
      refine ⟨hrA.trans hm1_rA, hin.trans hm1_in, fun j => ?_, fun j pos => ?_⟩
      · rw [hwh j]
        split_ifs with hj
        · subst hj; rw [hm1_wh 1]; simp only [↓reduceIte]; push_cast; ring
        · rw [hm1_wh j]; simp [hj]
      · rw [htp j pos, hm1_wh 1, hm1_rA]
        simp only [↓reduceIte]
        by_cases hj : j = 1
        · subst hj
          by_cases hp : pos = m.workHead 1
          · subst hp
            have h1 : ¬ (m.workHead 1 + 1 ≤ m.workHead 1 ∧
                m.workHead 1 < m.workHead 1 + 1 + (cnt : ℤ)) := by omega
            have h2 : m.workHead 1 ≤ m.workHead 1 ∧
                m.workHead 1 < m.workHead 1 + ((cnt + 1 : ℕ) : ℤ) := by omega
            simp only [true_and, h1, h2, ↓reduceIte, hm1_tp 1 (m.workHead 1)]
          · by_cases hr : m.workHead 1 + 1 ≤ pos ∧ pos < m.workHead 1 + 1 + (cnt : ℤ)
            · have h2 : m.workHead 1 ≤ pos ∧ pos < m.workHead 1 + ((cnt + 1 : ℕ) : ℤ) := by
                push_cast; omega
              simp only [true_and, hr, h2, ↓reduceIte]
            · have h2 : ¬ (m.workHead 1 ≤ pos ∧ pos < m.workHead 1 + ((cnt + 1 : ℕ) : ℤ)) := by
                push_cast; omega
              simp only [hr, h2, ↓reduceIte, hm1_tp 1 pos, hp, and_false]
        · simp [hj, hm1_tp j pos]

private theorem execMicroProg_fanOutPass (x : Word) (M : ℕ) (targets : List ℕ) (f : ℕ → Bool)
    (m : MicroMem) (hin : m.inHead = 0) (hw : ∀ j : Fin 3, m.workHead j = 0)
    (hf : ∀ u < M, m.workTape 0 (u : ℤ) = f u) :
    let keys := fanOutKeys M targets
    let out := execMicroProg x (fanOutPass M targets) m
    out.inHead = 0 ∧ out.workHead 0 = (M : ℤ) ∧ out.workHead 1 = (keys.length : ℤ) ∧
    out.workHead 2 = 0 ∧
    (∀ i (hi : i < keys.length), out.workTape 1 (i : ℤ) = f (targets.getD keys[i] 0)) := by
  have haux : ∀ mLen ≤ M,
      let keys := (List.range mLen).flatMap (destsFor targets)
      let out := execMicroProg x
        ((List.range mLen).flatMap (fun u => fanOutStep (destsFor targets u).length)) m
      out.inHead = 0 ∧ out.workHead 0 = (mLen : ℤ) ∧ out.workHead 1 = (keys.length : ℤ) ∧
      out.workHead 2 = 0 ∧
      (∀ u < M, out.workTape 0 (u : ℤ) = f u) ∧
      (∀ i (hi : i < keys.length), out.workTape 1 (i : ℤ) = f (targets.getD keys[i] 0)) := by
    intro mLen; induction mLen with
    | zero =>
        intro _
        exact ⟨hin, hw 0, by simp [hw 1], hw 2, hf, fun i hi => by simp at hi⟩
    | succ u ih =>
        intro hu
        obtain ⟨hi1, hw01, hw11, hw21, ht01, ht11⟩ := ih (by omega)
        set preK := (List.range u).flatMap (destsFor targets)
        set m1 := execMicroProg x
          ((List.range u).flatMap (fun j => fanOutStep (destsFor targets j).length)) m
        set cnt := (destsFor targets u).length
        have hkeys : (List.range (u + 1)).flatMap (destsFor targets) =
            preK ++ destsFor targets u := by
          simp [preK, List.range_succ, List.flatMap_append]
        have hops : (List.range (u + 1)).flatMap (fun j => fanOutStep (destsFor targets j).length) =
            (List.range u).flatMap (fun j => fanOutStep (destsFor targets j).length) ++
              fanOutStep cnt := by
          simp [cnt, List.range_succ, List.flatMap_append]
        rw [hops, execMicroProg_append]
        set mLoad := execMicroOp x (.loadWorkA 0) m1
        obtain ⟨_, hi2, hwh2, htp2⟩ := execMicroProg_repStore1 x cnt mLoad
        have hmLoad_in : mLoad.inHead = 0 := by
          simp [mLoad, execMicroOp, MicroOp.inDir, Dir.toInt, hi1]
        have hmLoad_rA : mLoad.rA = f u := by
          simp only [mLoad, execMicroOp, microNextA, hw01]; exact ht01 u (by omega)
        have hmLoad_wh : ∀ j : Fin 3, mLoad.workHead j = m1.workHead j := by
          intro j; simp [mLoad, execMicroOp, MicroOp.workDir, Dir.toInt]
        have hmLoad_tp : mLoad.workTape = m1.workTape := execMicroOp_workTape_loadWorkA x 0 m1
        have hstep_eq : execMicroProg x (fanOutStep cnt) m1 =
            execMicroOp x (.moveWork 0 .R)
              (execMicroProg x ((List.replicate cnt [.storeWorkA 1, .moveWork 1 .R]).flatten) mLoad) := by
          simp [fanOutStep, mLoad]
        rw [hstep_eq]
        refine ⟨?_, ?_, ?_, ?_, fun v hv => ?_, fun i hi => ?_⟩
        · simp only [execMicroOp, MicroOp.inDir, Dir.toInt, add_zero, hi2, hmLoad_in]
        · simp only [execMicroOp, MicroOp.workDir, ↓reduceIte, Dir.toInt, hwh2 0, hmLoad_wh 0, hw01]
          push_cast; ring
        · simp only [execMicroOp, MicroOp.workDir, Dir.toInt, hwh2 1, hmLoad_wh 1, hw11,
            hkeys, List.length_append, cnt]
          push_cast; ring
        · simp [execMicroOp, MicroOp.workDir, Dir.toInt, hwh2 2, hmLoad_wh 2, hw21]
        · rw [execMicroOp_workTape_moveWork, htp2 0 (v : ℤ)]; simp [hmLoad_tp, ht01 v hv]
        · rw [execMicroOp_workTape_moveWork, htp2 1 (i : ℤ), hmLoad_wh 1, hw11, hmLoad_rA, hmLoad_tp]
          by_cases hpre : i < preK.length
          · have hnot : ¬ ((preK.length : ℤ) ≤ (i : ℤ) ∧
                (i : ℤ) < (preK.length : ℤ) + (cnt : ℤ)) := by omega
            simp only [hnot, and_false, ↓reduceIte]
            have hget : ((List.range (u + 1)).flatMap (destsFor targets))[i] = preK[i] := by
              simp only [hkeys, List.getElem_append_left hpre]
            rw [hget]; exact ht11 i hpre
          · have hinR : (preK.length : ℤ) ≤ (i : ℤ) ∧
                (i : ℤ) < (preK.length : ℤ) + (cnt : ℤ) := by
              rw [hkeys, List.length_append] at hi; omega
            simp only [hinR, and_self, ↓reduceIte]
            have hget : ((List.range (u + 1)).flatMap (destsFor targets))[i] ∈
                destsFor targets u := by
              have hlt : i - preK.length < (destsFor targets u).length := by
                rw [hkeys, List.length_append] at hi; omega
              have he : ((List.range (u + 1)).flatMap (destsFor targets))[i] =
                  (destsFor targets u)[i - preK.length] := by
                simp only [hkeys, List.getElem_append_right (by omega : preK.length ≤ i)]
              rw [he]; exact List.getElem_mem hlt
            have hteq : targets.getD ((List.range (u + 1)).flatMap (destsFor targets))[i] 0 = u := by
              simpa [destsFor] using (List.mem_filter.mp hget).2
            rw [hteq]
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := haux M le_rfl
  exact ⟨h1, h2, h3, h4, h6⟩

/-- Route one item from work tape `0` to work tape `1` (`bit = false`) or work tape `2`
(`bit = true`). -/
def splitItem (bit : Bool) : List MicroOp :=
  if !bit then [.loadWorkA 0, .storeWorkA 1, .moveWork 0 .R, .moveWork 1 .R]
  else [.loadWorkA 0, .storeWorkA 2, .moveWork 0 .R, .moveWork 2 .R]

/-- Single forward split pass partitioning `ks.length` bits on tape `0` onto tapes `1` and `2`
according to bit `r` of each compile-time key in `ks`. -/
def radixSplitPass (r : ℕ) (ks : List ℕ) : List MicroOp :=
  ks.flatMap (fun k => splitItem (k.testBit r))

/-- One complete oblivious radix-sort bit pass: split onto tapes `1`/`2`, rewind, concatenate back
onto tape `0`, and rewind. -/
def radixPassOps (r : ℕ) (ks : List ℕ) : List MicroOp :=
  let n0 := (ks.filter (fun k => !k.testBit r)).length
  let n1 := (ks.filter (fun k => k.testBit r)).length
  radixSplitPass r ks ++
  (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1) ++
  (copyWorkR 1 0 n0 ++ copyWorkR 2 0 n1) ++
  (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1)

/-- Full `B`-round LSB radix sort compiled to oblivious `MicroOp`s. -/
def radixSortOps : ℕ → List ℕ → List MicroOp
  | 0, _ => []
  | r + 1, ks => radixSortOps r ks ++ radixPassOps r (radixSortKeys r ks)

private theorem execMicroProg_splitItem (x : Word) (bit : Bool) (m : MicroMem) :
    let out := execMicroProg x (splitItem bit) m
    let dst : Fin 3 := if !bit then 1 else 2
    out.inHead = m.inHead ∧
    out.workHead 0 = m.workHead 0 + 1 ∧
    out.workHead 1 = (if !bit then m.workHead 1 + 1 else m.workHead 1) ∧
    out.workHead 2 = (if !bit then m.workHead 2 else m.workHead 2 + 1) ∧
    ∀ j pos, out.workTape j pos =
      if j = dst ∧ pos = m.workHead dst then m.workTape 0 (m.workHead 0) else m.workTape j pos := by
  cases bit <;>
  · refine ⟨by simp [splitItem, execMicroOp, MicroOp.inDir, Dir.toInt],
      by simp [splitItem, execMicroOp, MicroOp.workDir, Dir.toInt],
      by simp [splitItem, execMicroOp, MicroOp.workDir, Dir.toInt],
      by simp [splitItem, execMicroOp, MicroOp.workDir, Dir.toInt], fun j pos => ?_⟩
    simp only [splitItem, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
      execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadWorkA]
    simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt]

private theorem execMicroProg_radixSplitPass (x : Word) (r : ℕ) (l : List (ℕ × Bool))
    (m : MicroMem) (hin : m.inHead = 0)
    (hf : ∀ i (hi : i < l.length), m.workTape 0 (m.workHead 0 + (i : ℤ)) = l[i].2) :
    let l0 := l.filter (fun p => !p.1.testBit r)
    let l1 := l.filter (fun p => p.1.testBit r)
    let out := execMicroProg x (radixSplitPass r (l.map Prod.fst)) m
    out.inHead = 0 ∧
    out.workHead 0 = m.workHead 0 + (l.length : ℤ) ∧
    out.workHead 1 = m.workHead 1 + (l0.length : ℤ) ∧
    out.workHead 2 = m.workHead 2 + (l1.length : ℤ) ∧
    (∀ i (hi : i < l0.length), out.workTape 1 (m.workHead 1 + (i : ℤ)) = l0[i].2) ∧
    (∀ i (hi : i < l1.length), out.workTape 2 (m.workHead 2 + (i : ℤ)) = l1[i].2) ∧
    (∀ pos, pos < m.workHead 1 → out.workTape 1 pos = m.workTape 1 pos) ∧
    (∀ pos, pos < m.workHead 2 → out.workTape 2 pos = m.workTape 2 pos) := by
  induction l generalizing m with
  | nil =>
      refine ⟨hin, by simp [radixSplitPass], by simp [radixSplitPass], by simp [radixSplitPass],
        fun i hi => by simp at hi, fun i hi => by simp at hi,
        fun _ _ => rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
      have hsplit : radixSplitPass r ((p :: rest).map Prod.fst) =
          splitItem (p.1.testBit r) ++ radixSplitPass r (rest.map Prod.fst) := rfl
      rw [hsplit, execMicroProg_append]
      set m1 := execMicroProg x (splitItem (p.1.testBit r)) m
      have hp0 : m.workTape 0 (m.workHead 0) = p.2 := by
        have h := hf 0 (by simp)
        simpa [List.getElem_cons_zero] using h
      have hm1_spec := execMicroProg_splitItem x (p.1.testBit r) m
      have hm1_in : m1.inHead = m.inHead := hm1_spec.1
      have hm1_wh0 : m1.workHead 0 = m.workHead 0 + 1 := hm1_spec.2.1
      have hm1_wh1 : m1.workHead 1 =
          if !(p.1.testBit r) then m.workHead 1 + 1 else m.workHead 1 := hm1_spec.2.2.1
      have hm1_wh2 : m1.workHead 2 =
          if !(p.1.testBit r) then m.workHead 2 else m.workHead 2 + 1 := hm1_spec.2.2.2.1
      have hm1_tp : ∀ j pos, m1.workTape j pos =
          if j = (if !(p.1.testBit r) then (1 : Fin 3) else 2) ∧
              pos = m.workHead (if !(p.1.testBit r) then (1 : Fin 3) else 2) then
            m.workTape 0 (m.workHead 0)
          else m.workTape j pos := hm1_spec.2.2.2.2
      have hm1_tp0 : ∀ pos, m1.workTape 0 pos = m.workTape 0 pos := by
        intro pos
        have h := hm1_tp 0 pos
        cases hb0 : p.1.testBit r <;> simpa [hb0] using h
      have hf1 : ∀ i (hi : i < rest.length),
          m1.workTape 0 (m1.workHead 0 + (i : ℤ)) = rest[i].2 := by
        intro i hi
        rw [hm1_tp0, hm1_wh0]
        have h := hf (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa [show m.workHead 0 + 1 + (i : ℤ) = m.workHead 0 + ((i + 1 : ℕ) : ℤ) by
          push_cast; ring] using h
      obtain ⟨hi, hw0, hw1, hw2, ht1, ht2, hp1, hp2⟩ := ih m1 (hm1_in.trans hin) hf1
      cases hb : p.1.testBit r with
      | false =>
          rw [hb] at hm1_wh1 hm1_wh2 hm1_tp
          simp only [Bool.not_false, ↓reduceIte] at hm1_wh1 hm1_wh2 hm1_tp
          refine ⟨hi, by rw [hw0, hm1_wh0]; simp; ring,
            by rw [hw1, hm1_wh1]; simp [hb]; ring,
            by rw [hw2, hm1_wh2]; simp [hb],
            fun i hi' => ?_, fun i hi' => ?_, fun pos hpos => ?_, fun pos hpos => ?_⟩
          · simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte] at hi' ⊢
            cases i with
            | zero =>
                have h := hp1 (m.workHead 1) (by rw [hm1_wh1]; omega)
                simpa [hm1_tp 1 (m.workHead 1), hp0] using h
            | succ i' =>
                have h := ht1 i' (by simpa using hi')
                rw [hm1_wh1] at h
                have heq : m.workHead 1 + ((i' + 1 : ℕ) : ℤ) = m.workHead 1 + 1 + (i' : ℤ) := by
                  push_cast; ring
                rw [heq]; exact h
          · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte] at hi' ⊢
            simpa [hm1_wh2] using ht2 i hi'
          · rw [hp1 pos (by rw [hm1_wh1]; omega), hm1_tp 1 pos]
            simp [show pos ≠ m.workHead 1 by omega]
          · rw [hp2 pos (by rw [hm1_wh2]; omega), hm1_tp 2 pos]; simp
      | true =>
          rw [hb] at hm1_wh1 hm1_wh2 hm1_tp
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm1_wh1 hm1_wh2 hm1_tp
          refine ⟨hi, by rw [hw0, hm1_wh0]; simp; ring,
            by rw [hw1, hm1_wh1]; simp [hb],
            by rw [hw2, hm1_wh2]; simp [hb]; ring,
            fun i hi' => ?_, fun i hi' => ?_, fun pos hpos => ?_, fun pos hpos => ?_⟩
          · simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi' ⊢
            simpa [hm1_wh1] using ht1 i hi'
          · simp only [List.filter_cons, hb, ↓reduceIte] at hi' ⊢
            cases i with
            | zero =>
                have h := hp2 (m.workHead 2) (by rw [hm1_wh2]; omega)
                simpa [hm1_tp 2 (m.workHead 2), hp0] using h
            | succ i' =>
                have h := ht2 i' (by simpa using hi')
                rw [hm1_wh2] at h
                have heq : m.workHead 2 + ((i' + 1 : ℕ) : ℤ) = m.workHead 2 + 1 + (i' : ℤ) := by
                  push_cast; ring
                rw [heq]; exact h
          · rw [hp1 pos (by rw [hm1_wh1]; omega), hm1_tp 1 pos]; simp
          · rw [hp2 pos (by rw [hm1_wh2]; omega), hm1_tp 2 pos]
            simp [show pos ≠ m.workHead 2 by omega]

private theorem execMicroProg_radixPassOps (x : Word) (r : ℕ) (l : List (ℕ × Bool))
    (m : MicroMem) (hin : m.inHead = 0) (hw : ∀ j : Fin 3, m.workHead j = 0)
    (hf : ∀ i (hi : i < l.length), m.workTape 0 (i : ℤ) = l[i].2) :
    let out := execMicroProg x (radixPassOps r (l.map Prod.fst)) m
    out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
    ∀ i (hi : i < (radixPass r l).length), out.workTape 0 (i : ℤ) = (radixPass r l)[i].2 := by
  set ks := l.map Prod.fst
  set l0 := l.filter (fun p => !p.1.testBit r)
  set l1 := l.filter (fun p => p.1.testBit r)
  have hn0 : (ks.filter (fun k => !k.testBit r)).length = l0.length := by
    simp [ks, l0, List.filter_map, Function.comp_def]
  have hn1 : (ks.filter (fun k => k.testBit r)).length = l1.length := by
    simp [ks, l1, List.filter_map, Function.comp_def]
  have hsum : l0.length + l1.length = l.length := by
    have := (perm_filter_not_append_filter (fun p : ℕ × Bool => p.1.testBit r) l).length_eq
    simpa [l0, l1, List.length_append] using this
  have hsp := execMicroProg_radixSplitPass x r l m hin (fun i hi => by simpa [hw 0] using hf i hi)
  set m1 := execMicroProg x (radixSplitPass r ks) m
  have hi1 : m1.inHead = 0 := hsp.1
  have hw01 : m1.workHead 0 = (l.length : ℤ) := by simpa [hw 0] using hsp.2.1
  have hw11 : m1.workHead 1 = (l0.length : ℤ) := by simpa [hw 1, l0] using hsp.2.2.1
  have hw21 : m1.workHead 2 = (l1.length : ℤ) := by simpa [hw 2, l1] using hsp.2.2.2.1
  have ht11 : ∀ i (hi : i < l0.length), m1.workTape 1 (i : ℤ) = l0[i].2 := fun i hi => by
    simpa [hw 1, l0] using hsp.2.2.2.2.1 i hi
  have ht21 : ∀ i (hi : i < l1.length), m1.workTape 2 (i : ℤ) = l1[i].2 := fun i hi => by
    simpa [hw 2, l1] using hsp.2.2.2.2.2.1 i hi
  set m2 := execMicroProg x
    (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L l0.length ++ moveWorkN 2 .L l1.length) m1
  have hm2_in : m2.inHead = 0 := by simp [m2, execMicroProg_moveWorkN, hi1]
  have hm2_wh : ∀ j : Fin 3, m2.workHead j = 0 := by
    intro j; fin_cases j <;>
      simp [m2, execMicroProg_moveWorkN, hw01, hw11, hw21, ks, Dir.toInt]
  have hm2_tp : m2.workTape = m1.workTape := by simp [m2, execMicroProg_moveWorkN]
  have hm3_spec := execMicroProg_copyWorkR x 1 0 (by decide) l0.length m2
  set m3 := execMicroProg x (copyWorkR 1 0 l0.length) m2
  have hm3_in : m3.inHead = m2.inHead := hm3_spec.1
  have hm3_wh : ∀ j : Fin 3, m3.workHead j =
      if j = 1 ∨ j = 0 then m2.workHead j + (l0.length : ℤ) else m2.workHead j := hm3_spec.2.1
  have hm3_tp : ∀ j pos, m3.workTape j pos =
      if j = 0 ∧ m2.workHead 0 ≤ pos ∧ pos < m2.workHead 0 + (l0.length : ℤ) then
        m2.workTape 1 (m2.workHead 1 + (pos - m2.workHead 0))
      else m2.workTape j pos := hm3_spec.2.2
  have hm4_spec := execMicroProg_copyWorkR x 2 0 (by decide) l1.length m3
  set m4 := execMicroProg x (copyWorkR 2 0 l1.length) m3
  have hm4_in : m4.inHead = m3.inHead := hm4_spec.1
  have hm4_wh : ∀ j : Fin 3, m4.workHead j =
      if j = 2 ∨ j = 0 then m3.workHead j + (l1.length : ℤ) else m3.workHead j := hm4_spec.2.1
  have hm4_tp : ∀ j pos, m4.workTape j pos =
      if j = 0 ∧ m3.workHead 0 ≤ pos ∧ pos < m3.workHead 0 + (l1.length : ℤ) then
        m3.workTape 2 (m3.workHead 2 + (pos - m3.workHead 0))
      else m3.workTape j pos := hm4_spec.2.2
  set m5 := execMicroProg x
    (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L l0.length ++ moveWorkN 2 .L l1.length) m4
  have hout : execMicroProg x (radixPassOps r ks) m = m5 := by
    simp [radixPassOps, hn0, hn1, m5, m4, m3, m2, m1, ks]
  rw [hout]
  refine ⟨by simp [m5, execMicroProg_moveWorkN, hm4_in, hm3_in, hm2_in], fun j => ?_, fun i hi => ?_⟩
  · fin_cases j <;>
      simp [m5, execMicroProg_moveWorkN, hm4_wh, hm3_wh, hm2_wh, ks, Dir.toInt]; omega
  · simp only [m5, execMicroProg_append, execMicroProg_moveWorkN]
    rw [hm4_tp 0 (i : ℤ), hm3_wh 0, hm3_wh 2, hm2_wh 0, hm2_wh 2]
    simp only [or_true, Fin.reduceEq, or_self, ↓reduceIte, zero_add]
    have hhi : i < l0.length + l1.length := by simpa [radixPass, l0, l1] using hi
    by_cases hlt0 : i < l0.length
    · have hnot : ¬ ((l0.length : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (l0.length : ℤ) + (l1.length : ℤ)) := by
        omega
      simp only [hnot, and_false, ↓reduceIte]
      rw [hm3_tp 0 (i : ℤ), hm2_wh 0, hm2_wh 1]
      simp only [true_and, Int.natCast_nonneg, zero_add, Int.ofNat_lt.mpr hlt0, ↓reduceIte, sub_zero,
        hm2_tp]
      simpa [radixPass, l0, l1, List.getElem_append_left hlt0] using ht11 i hlt0
    · have hin1 : (l0.length : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (l0.length : ℤ) + (l1.length : ℤ) := by
        omega
      simp only [hin1, and_self, ↓reduceIte]
      rw [hm3_tp 2 _, hm2_tp]
      simp only [Fin.reduceEq, false_and, ↓reduceIte]
      have hlt1 : i - l0.length < l1.length := by omega
      have hidx : ((i : ℤ) - (l0.length : ℤ)) = ((i - l0.length : ℕ) : ℤ) := by omega
      rw [hidx, ht21 (i - l0.length) hlt1]
      simp [radixPass, l0, l1, List.getElem_append_right (by omega : l0.length ≤ i)]

private theorem radixPassOps_reversals_and_len (r : ℕ) (ks : List ℕ) :
    microProgReversals (radixPassOps r ks) ≤ 12 ∧ (radixPassOps r ks).length = 12 * ks.length := by
  set n0 := (ks.filter (fun k => !k.testBit r)).length
  set n1 := (ks.filter (fun k => k.testBit r)).length
  have hsum : n0 + n1 = ks.length := by
    have := (perm_filter_not_append_filter (fun k : ℕ => k.testBit r) ks).length_eq
    simpa [n0, n1, List.length_append] using this
  have hr1 : microProgReversals (radixSplitPass r ks) = 0 := by
    apply AllNonNeg.rev_zero
    refine ⟨fun op hop => ?_, fun op hop j => ?_⟩
    · simp only [radixSplitPass, List.mem_flatMap] at hop
      obtain ⟨k, _, h⟩ := hop; unfold splitItem at h; split_ifs at h <;> simp at h <;>
        rcases h with rfl | rfl | rfl | rfl <;> simp [MicroOp.inDir]
    · simp only [radixSplitPass, List.mem_flatMap] at hop
      obtain ⟨k, _, h⟩ := hop; unfold splitItem at h; split_ifs at h <;> simp at h <;>
        rcases h with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [MicroOp.workDir]
  have hr2 : microProgReversals
      (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1) = 0 :=
    (((allNonPos_moveWorkN_L 0 ks.length).append (allNonPos_moveWorkN_L 1 n0)).append
      (allNonPos_moveWorkN_L 2 n1)).rev_zero
  have hr3 : microProgReversals (copyWorkR 1 0 n0 ++ copyWorkR 2 0 n1) = 0 :=
    ((allNonNeg_copyWorkR 1 0 n0).append (allNonNeg_copyWorkR 2 0 n1)).rev_zero
  have hrev : microProgReversals (radixPassOps r ks) ≤ 12 := by
    change microProgReversals
      (radixSplitPass r ks ++ (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1) ++
        (copyWorkR 1 0 n0 ++ copyWorkR 2 0 n1) ++
        (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1)) ≤ 12
    have hA := microProgReversals_append_le (radixSplitPass r ks)
      (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1)
    have hB := microProgReversals_append_le
      (radixSplitPass r ks ++ (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1))
      (copyWorkR 1 0 n0 ++ copyWorkR 2 0 n1)
    have hC := microProgReversals_append_le
      (radixSplitPass r ks ++ (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1) ++
        (copyWorkR 1 0 n0 ++ copyWorkR 2 0 n1))
      (moveWorkN 0 .L ks.length ++ moveWorkN 1 .L n0 ++ moveWorkN 2 .L n1)
    omega
  have hlen : (radixPassOps r ks).length = 12 * ks.length := by
    have hsp : (radixSplitPass r ks).length = 4 * ks.length := by
      have h := list_flatMap_length_const ks (fun k => splitItem (k.testBit r)) 4
        (fun k _ => by unfold splitItem; split_ifs <;> rfl)
      unfold radixSplitPass; omega
    simp only [radixPassOps, List.length_append, hsp, moveWorkN, List.length_replicate,
      copyWorkR_length]
    dsimp only [n0, n1] at hsum; omega
  exact ⟨hrev, hlen⟩

private theorem execMicroProg_radixSortOps_full (x : Word) (B : ℕ) (l : List (ℕ × Bool))
    (m : MicroMem) (hin : m.inHead = 0) (hw : ∀ j : Fin 3, m.workHead j = 0)
    (hf : ∀ i (hi : i < l.length), m.workTape 0 (i : ℤ) = l[i].2) :
    let out := execMicroProg x (radixSortOps B (l.map Prod.fst)) m
    out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
    (∀ i (hi : i < (radixSort B l).length), out.workTape 0 (i : ℤ) = (radixSort B l)[i].2) ∧
    microProgReversals (radixSortOps B (l.map Prod.fst)) ≤ 16 * B ∧
    (radixSortOps B (l.map Prod.fst)).length = 12 * B * l.length := by
  induction B with
  | zero =>
      exact ⟨hin, hw, hf, by simp [radixSortOps, microProgReversals, countDirReversals,
        countDirReversalsAux], by simp [radixSortOps]⟩
  | succ r ih =>
      obtain ⟨hi1, hw1, ht1, hr1, hl1⟩ := ih
      simp only [radixSortOps, execMicroProg_append, radixSort, List.length_append]
      rw [← radixSort_map_fst r l]
      obtain ⟨hi2, hw2, ht2⟩ := execMicroProg_radixPassOps x r (radixSort r l) _ hi1 hw1 ht1
      obtain ⟨hpr, hpl⟩ := radixPassOps_reversals_and_len r ((radixSort r l).map Prod.fst)
      have ha := microProgReversals_append_le (radixSortOps r (l.map Prod.fst))
        (radixPassOps r ((radixSort r l).map Prod.fst))
      have hlen_r : ((radixSort r l).map Prod.fst).length = l.length := by
        rw [List.length_map, (radixSort_perm r l).length_eq]
      refine ⟨hi2, hw2, ht2, by omega, by rw [hl1, hpl, hlen_r]; ring⟩

/-- Unified source index in `[0, W + n)` for a gate's first operand. -/
def gateSrcA (W : ℕ) : LayerGate → ℕ
  | .const _ => 0
  | .input idx => W + idx
  | .gate _ a _ => a

/-- Unified source index in `[0, W + n)` for a gate's second operand. -/
def gateSrcB : LayerGate → ℕ
  | .const _ => 0
  | .input _ => 0
  | .gate _ _ b => b

/-- Target source-index list of length `2 * W` for a layer of width `W`. -/
def layerTargets (W : ℕ) (layer : List LayerGate) : List ℕ :=
  layer.flatMap (fun g => [gateSrcA W g, gateSrcB g])

/-- Single-gate evaluation from two consecutive cells on tape `0` onto tape `1`. -/
def evalPairGate : LayerGate → List MicroOp
  | .const b => [.setA b, .storeWorkA 1, .moveWork 0 .R, .moveWork 0 .R, .moveWork 1 .R]
  | .input _ => [.loadWorkA 0, .storeWorkA 1, .moveWork 0 .R, .moveWork 0 .R, .moveWork 1 .R]
  | .gate op _ _ =>
      [.loadWorkA 0, .moveWork 0 .R, .loadWorkB 0, .moveWork 0 .R,
        .applyOp op, .storeWorkA 1, .moveWork 1 .R]

/-- Complete single-layer reversal-bounded evaluator on `microTM`. -/
def compileRevLayer (n W : ℕ) (layer : List LayerGate) : List MicroOp :=
  let targets := layerTargets W layer
  let keys0 := fanOutKeys (W + n) targets
  let B := Nat.log 2 (2 * W + 1) + 1
  (moveWorkN 0 .R W ++ copyInToWork0 n) ++
  (moveInN .L n ++ moveWorkN 0 .L (W + n)) ++
  fanOutOps (W + n) targets ++
  radixSortOps B keys0 ++
  layer.flatMap evalPairGate ++
  (moveWorkN 0 .L (2 * W) ++ moveWorkN 1 .L W) ++
  copyWorkR 1 0 W ++
  (moveWorkN 0 .L W ++ moveWorkN 1 .L W)

/-- Compile an entire layered circuit `C` into a reversal-bounded `MicroOp` program on `microTM`. -/
def compileRevCircuit (C : LayeredCircuit) : List MicroOp :=
  C.layers.flatMap (compileRevLayer C.varCount C.width) ++
  (moveWorkN 0 .R C.outputWire ++ [.loadWorkA 0])

private theorem execMicroProg_evalPairGates (x : Word) (W : ℕ) (prev : List Bool)
    (gs : List LayerGate) (hvg : ∀ g ∈ gs, g.Valid x.length W)
    (m : MicroMem) (hin : m.inHead = 0) (hw0 : m.workHead 0 = 0) (hw1 : m.workHead 1 = 0)
    (hw2 : m.workHead 2 = 0)
    (hsrc : ∀ i (hi : i < gs.length),
      m.workTape 0 ((2 * i : ℕ) : ℤ) =
        (let u := gateSrcA W gs[i]; if u < W then lookup prev u else lookup x (u - W)) ∧
      m.workTape 0 ((2 * i + 1 : ℕ) : ℤ) =
        (let u := gateSrcB gs[i]; if u < W then lookup prev u else lookup x (u - W))) :
    let out := execMicroProg x (gs.flatMap evalPairGate) m
    out.inHead = 0 ∧ out.workHead 0 = ((2 * gs.length : ℕ) : ℤ) ∧
    out.workHead 1 = (gs.length : ℤ) ∧ out.workHead 2 = 0 ∧
    ∀ i (hi : i < gs.length), out.workTape 1 (i : ℤ) = gs[i].eval x prev := by
  have hgen : ∀ (l : List LayerGate) (m0 : MicroMem),
      (∀ g ∈ l, g.Valid x.length W) → m0.inHead = 0 →
      (∀ i (hi : i < l.length),
        m0.workTape 0 (m0.workHead 0 + (2 * i : ℕ)) =
          (let u := gateSrcA W l[i]; if u < W then lookup prev u else lookup x (u - W)) ∧
        m0.workTape 0 (m0.workHead 0 + (2 * i + 1 : ℕ)) =
          (let u := gateSrcB l[i]; if u < W then lookup prev u else lookup x (u - W))) →
      let out := execMicroProg x (l.flatMap evalPairGate) m0
      out.inHead = 0 ∧ out.workHead 0 = m0.workHead 0 + (2 * l.length : ℕ) ∧
      out.workHead 1 = m0.workHead 1 + (l.length : ℕ) ∧ out.workHead 2 = m0.workHead 2 ∧
      (∀ pos, pos < m0.workHead 1 → out.workTape 1 pos = m0.workTape 1 pos) ∧
      ∀ i (hi : i < l.length), out.workTape 1 (m0.workHead 1 + (i : ℤ)) = l[i].eval x prev := by
    intro l; induction l with
    | nil =>
        intro m0 _ hi0 _
        exact ⟨hi0, by simp, by simp, rfl, fun _ _ => rfl, fun i hi => by simp at hi⟩
    | cons g rest ih =>
        intro m0 hv hi0 hs
        simp only [List.flatMap_cons, execMicroProg_append]
        set m1 := execMicroProg x (evalPairGate g) m0
        have hgv := hv g (List.mem_cons_self ..)
        obtain ⟨hs0a, hs0b⟩ := hs 0 (by simp)
        have hstep : m1.inHead = 0 ∧ m1.workHead 0 = m0.workHead 0 + 2 ∧
            m1.workHead 1 = m0.workHead 1 + 1 ∧ m1.workHead 2 = m0.workHead 2 ∧
            (∀ pos, m1.workTape 0 pos = m0.workTape 0 pos) ∧
            (∀ pos, m1.workTape 1 pos =
              if pos = m0.workHead 1 then g.eval x prev else m0.workTape 1 pos) := by
          cases g with
          | const b =>
              refine ⟨by simp [m1, evalPairGate, execMicroOp, MicroOp.inDir, Dir.toInt, hi0],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt]; ring,
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_setA]; simp,
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_setA]
                  simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, LayerGate.eval]⟩
          | input idx =>
              have hnot : ¬ (W + idx < W) := by omega
              have hsub : W + idx - W = idx := by omega
              have hs0a' : m0.workTape 0 (m0.workHead 0) = lookup x idx := by
                simpa [gateSrcA, hnot, hsub] using hs0a
              refine ⟨by simp [m1, evalPairGate, execMicroOp, MicroOp.inDir, Dir.toInt, hi0],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt]; ring,
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_loadWorkA]; simp,
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_loadWorkA]
                  simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, hs0a', LayerGate.eval]⟩
          | gate op a b =>
              simp only [LayerGate.Valid] at hgv
              have hs0a' : m0.workTape 0 (m0.workHead 0) = lookup prev a := by
                simpa [gateSrcA, hgv.1] using hs0a
              have hs0b' : m0.workTape 0 (m0.workHead 0 + 1) = lookup prev b := by
                simpa [gateSrcB, hgv.2] using hs0b
              refine ⟨by simp [m1, evalPairGate, execMicroOp, MicroOp.inDir, Dir.toInt, hi0],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt]; ring,
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                by simp [m1, evalPairGate, execMicroOp, MicroOp.workDir, Dir.toInt],
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_applyOp, execMicroOp_workTape_loadWorkB,
                    execMicroOp_workTape_loadWorkA]; simp,
                fun pos => by
                  simp only [m1, evalPairGate, execMicroProg_cons, execMicroProg_nil,
                    execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA,
                    execMicroOp_workTape_applyOp, execMicroOp_workTape_loadWorkB,
                    execMicroOp_workTape_loadWorkA]
                  simp [execMicroOp, microNextA, microNextB, MicroOp.workDir, Dir.toInt,
                    hs0a', hs0b', LayerGate.eval]⟩
        obtain ⟨hi1, hw01, hw11, hw21, ht01, ht11⟩ := hstep
        have hs1 : ∀ i (hi : i < rest.length),
            m1.workTape 0 (m1.workHead 0 + (2 * i : ℕ)) =
              (let u := gateSrcA W rest[i]; if u < W then lookup prev u else lookup x (u - W)) ∧
            m1.workTape 0 (m1.workHead 0 + (2 * i + 1 : ℕ)) =
              (let u := gateSrcB rest[i]; if u < W then lookup prev u else lookup x (u - W)) := by
          intro i hi
          rw [ht01, ht01, hw01]
          have h := hs (i + 1) (by simpa using Nat.succ_lt_succ hi)
          constructor
          · have heq : m0.workHead 0 + 2 + ((2 * i : ℕ) : ℤ) =
                m0.workHead 0 + ((2 * (i + 1) : ℕ) : ℤ) := by push_cast; ring
            rw [heq]; exact h.1
          · have heq : m0.workHead 0 + 2 + ((2 * i + 1 : ℕ) : ℤ) =
                m0.workHead 0 + ((2 * (i + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq]; exact h.2
        obtain ⟨hi2, hw02, hw12, hw22, hp2, he2⟩ := ih m1
          (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) hi1 hs1
        refine ⟨hi2, by rw [hw02, hw01]; simp; ring,
          by rw [hw12, hw11]; simp; ring, hw22.trans hw21,
          fun pos hpos => by
            rw [hp2 pos (by rw [hw11]; omega), ht11 pos]
            simp [show pos ≠ m0.workHead 1 by omega],
          fun i hi' => ?_⟩
        cases i with
        | zero =>
            have h := hp2 (m0.workHead 1) (by rw [hw11]; omega)
            simpa [ht11 (m0.workHead 1)] using h
        | succ i' =>
            have h := he2 i' (by simpa using hi')
            rw [hw11] at h
            have heq : m0.workHead 1 + ((i' + 1 : ℕ) : ℤ) = m0.workHead 1 + 1 + (i' : ℤ) := by
              push_cast; ring
            rw [heq]; exact h
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := hgen gs m hvg hin
    (fun i hi => by simpa [hw0] using hsrc i hi)
  exact ⟨h1, by simpa [hw0] using h2, by simpa [hw1] using h3, h4.trans hw2,
    fun i hi => by simpa [hw1] using h6 i hi⟩

private theorem compileRevLayer_spec (x : Word) (W : ℕ) (layer : List LayerGate)
    (hlen : layer.length = W) (hval : ∀ g ∈ layer, g.Valid x.length W) (prev : List Bool)
    (m : MicroMem) (hin : m.inHead = 0) (hw : ∀ j : Fin 3, m.workHead j = 0)
    (hprev : ∀ i < W, m.workTape 0 (i : ℤ) = lookup prev i) :
    let out := execMicroProg x (compileRevLayer x.length W layer) m
    out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
    (∀ i < W, out.workTape 0 (i : ℤ) = lookup (evalLayer x prev layer) i) ∧
    microProgReversals (compileRevLayer x.length W layer) ≤
      16 * (Nat.log 2 (2 * W + 1) + 1) + 44 ∧
    (compileRevLayer x.length W layer).length ≤
      9 * x.length + (24 * (Nat.log 2 (2 * W + 1) + 1) + 39) * W := by
  set n := x.length
  set targets := layerTargets W layer
  set keys0 := fanOutKeys (W + n) targets
  set B := Nat.log 2 (2 * W + 1) + 1
  have htlen : targets.length = 2 * W := by
    have h := list_flatMap_length_const layer (fun g => [gateSrcA W g, gateSrcB g]) 2 (fun _ _ => rfl)
    unfold targets layerTargets; rw [h, hlen]; omega
  have htbd : ∀ d < targets.length, targets.getD d 0 < W + n := by
    intro d hd
    have hget : targets.getD d 0 = targets[d] := List.getD_eq_getElem targets 0 hd
    have hmem : targets[d] ∈ layer.flatMap (fun g => [gateSrcA W g, gateSrcB g]) :=
      List.getElem_mem hd
    rw [hget]
    rw [List.mem_flatMap] at hmem
    obtain ⟨g, hg, htg⟩ := hmem
    have hgv := hval g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htg
    rcases htg with heq | heq <;> rw [heq] <;> cases g with
    | const _ => simp [gateSrcA, gateSrcB]; omega
    | input idx => simp [LayerGate.Valid] at hgv; simp [gateSrcA, gateSrcB]; omega
    | gate _ a b => simp [LayerGate.Valid] at hgv; simp [gateSrcA, gateSrcB]; omega
  have ht_get : ∀ i (hi : i < layer.length),
      targets.getD (2 * i) 0 = gateSrcA W layer[i] ∧
      targets.getD (2 * i + 1) 0 = gateSrcB layer[i] := by
    have hrec : ∀ (l : List LayerGate) (i : ℕ) (hi : i < l.length),
        (l.flatMap (fun g => [gateSrcA W g, gateSrcB g])).getD (2 * i) 0 = gateSrcA W l[i] ∧
        (l.flatMap (fun g => [gateSrcA W g, gateSrcB g])).getD (2 * i + 1) 0 = gateSrcB l[i] := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons g r ihr =>
          intro i hi
          cases i with
          | zero => simp [List.getD]
          | succ i' =>
              have hi' : i' < r.length := by simpa using hi
              have hlen_r := list_flatMap_length_const r (fun g => [gateSrcA W g, gateSrcB g]) 2
                (fun _ _ => rfl)
              have h := ihr i' hi'
              simp only [List.flatMap_cons, List.getD, List.cons_append, List.nil_append] at h ⊢
              constructor
              · have hlt1 : 2 * (i' + 1) < (r.flatMap (fun g => [gateSrcA W g, gateSrcB g])).length + 2 := by
                  omega
                have hlt2 : 2 * i' < (r.flatMap (fun g => [gateSrcA W g, gateSrcB g])).length := by omega
                simpa [hlt1, hlt2, show 2 * (i' + 1) = (2 * i').succ.succ by omega] using h.1
              · have hlt1 : 2 * (i' + 1) + 1 < (r.flatMap (fun g => [gateSrcA W g, gateSrcB g])).length + 2 := by
                  omega
                have hlt2 : 2 * i' + 1 < (r.flatMap (fun g => [gateSrcA W g, gateSrcB g])).length := by omega
                simpa [hlt1, hlt2, show 2 * (i' + 1) + 1 = (2 * i' + 1).succ.succ by omega] using h.2
    exact hrec layer
  have hperm0 : List.Perm keys0 (List.range (2 * W)) := by
    simpa [keys0, htlen] using fanOutKeys_perm (W + n) targets htbd
  have hk0len : keys0.length = 2 * W := by rw [hperm0.length_eq, List.length_range]
  -- Stage A semantics
  let srcVal : ℕ → Bool := fun u => if u < W then lookup prev u else lookup x (u - W)
  set mA1 := execMicroProg x (moveWorkN 0 .R W) m
  have hmA1_eq : mA1 = ⟨m.rA, m.rB, m.inHead,
      fun i => if i = 0 then m.workHead 0 + (W : ℤ) * Dir.R.toInt else m.workHead i, m.workTape⟩ :=
    execMicroProg_moveWorkN x 0 .R W m
  have hA2_spec := execMicroProg_copyInToWork0 x n mA1 rfl (by rw [hmA1_eq]; exact hin)
  set mA2 := execMicroProg x (copyInToWork0 n) mA1
  have hA2_in : mA2.inHead = (n : ℤ) := hA2_spec.1
  have hA2_wh : ∀ j : Fin 3, mA2.workHead j =
      if j = 0 then mA1.workHead 0 + (n : ℤ) else mA1.workHead j := hA2_spec.2.1
  have hA2_tp : ∀ j pos, mA2.workTape j pos =
      if j = 0 ∧ mA1.workHead 0 ≤ pos ∧ pos < mA1.workHead 0 + (n : ℤ) then
        lookup x (pos - mA1.workHead 0).toNat
      else mA1.workTape j pos := hA2_spec.2.2
  set mA := execMicroProg x (moveInN .L n ++ moveWorkN 0 .L (W + n)) mA2
  have hmA_in : mA.inHead = 0 := by
    simp [mA, execMicroProg_moveInN, execMicroProg_moveWorkN, hA2_in, Dir.toInt]
  have hmA_wh : ∀ j : Fin 3, mA.workHead j = 0 := by
    intro j; fin_cases j <;>
      simp [mA, execMicroProg_moveInN, execMicroProg_moveWorkN, hA2_wh, hmA1_eq,
        hw 0, hw 1, hw 2, Dir.toInt]
  have hmA_tp : ∀ u < W + n, mA.workTape 0 (u : ℤ) = srcVal u := by
    intro u hu
    simp only [mA, execMicroProg_append, execMicroProg_moveInN, execMicroProg_moveWorkN]
    rw [hA2_tp 0 (u : ℤ), hmA1_eq]
    simp only [↓reduceIte, hw 0, zero_add, Dir.toInt, mul_one]
    by_cases huW : u < W
    · simp [hprev u huW, srcVal, huW]
    · have hinR : (W : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < (W : ℤ) + (n : ℤ) := by omega
      simp only [hinR, and_self, ↓reduceIte, srcVal, huW]
      congr 1; omega
  -- Stage B semantics (fan-out)
  have hB1_spec := execMicroProg_fanOutPass x (W + n) targets srcVal mA hmA_in hmA_wh hmA_tp
  set mB1 := execMicroProg x (fanOutPass (W + n) targets) mA
  have hB1_in : mB1.inHead = 0 := hB1_spec.1
  have hB1_w0 : mB1.workHead 0 = ((W + n : ℕ) : ℤ) := hB1_spec.2.1
  have hB1_w1 : mB1.workHead 1 = (keys0.length : ℤ) := hB1_spec.2.2.1
  have hB1_w2 : mB1.workHead 2 = 0 := hB1_spec.2.2.2.1
  have hB1_tp : ∀ i (hi : i < keys0.length), mB1.workTape 1 (i : ℤ) =
      srcVal (targets.getD keys0[i] 0) := hB1_spec.2.2.2.2
  set mB2 := execMicroProg x (moveWorkN 0 .L (W + n) ++ moveWorkN 1 .L targets.length) mB1
  have hmB2_in : mB2.inHead = 0 := by simp [mB2, execMicroProg_moveWorkN, hB1_in]
  have hmB2_wh : ∀ j : Fin 3, mB2.workHead j = 0 := by
    intro j; fin_cases j <;>
      simp [mB2, execMicroProg_moveWorkN, hB1_w0, hB1_w1, hB1_w2, hk0len, htlen, Dir.toInt]
  have hmB2_tp : mB2.workTape = mB1.workTape := by simp [mB2, execMicroProg_moveWorkN]
  have hB3_spec := execMicroProg_copyWorkR x 1 0 (by decide) targets.length mB2
  set mB3 := execMicroProg x (copyWorkR 1 0 targets.length) mB2
  have hB3_in : mB3.inHead = mB2.inHead := hB3_spec.1
  have hB3_wh : ∀ j : Fin 3, mB3.workHead j =
      if j = 1 ∨ j = 0 then mB2.workHead j + (targets.length : ℤ) else mB2.workHead j := hB3_spec.2.1
  have hB3_tp : ∀ j pos, mB3.workTape j pos =
      if j = 0 ∧ mB2.workHead 0 ≤ pos ∧ pos < mB2.workHead 0 + (targets.length : ℤ) then
        mB2.workTape 1 (mB2.workHead 1 + (pos - mB2.workHead 0))
      else mB2.workTape j pos := hB3_spec.2.2
  set mB := execMicroProg x (moveWorkN 0 .L targets.length ++ moveWorkN 1 .L targets.length) mB3
  have hmB_in : mB.inHead = 0 := by simp [mB, execMicroProg_moveWorkN, hB3_in, hmB2_in]
  have hmB_wh : ∀ j : Fin 3, mB.workHead j = 0 := by
    intro j; fin_cases j <;> simp [mB, execMicroProg_moveWorkN, hB3_wh, hmB2_wh, Dir.toInt]
  let S0 : List (ℕ × Bool) := keys0.map (fun d => (d, srcVal (targets.getD d 0)))
  have hS0_fst : S0.map Prod.fst = keys0 := by simp [S0, Function.comp_def]
  have hmB_tp : ∀ i (hi : i < S0.length), mB.workTape 0 (i : ℤ) = S0[i].2 := by
    intro i hi
    have hi' : i < keys0.length := by simpa [S0] using hi
    simp only [mB, execMicroProg_append, execMicroProg_moveWorkN]
    rw [hB3_tp 0 (i : ℤ), hmB2_wh 0, hmB2_wh 1]
    have hlt : i < targets.length := by omega
    simp only [true_and, Int.natCast_nonneg, zero_add, Int.ofNat_lt.mpr hlt, ↓reduceIte, sub_zero,
      hmB2_tp]
    simpa [S0] using hB1_tp i hi'
  -- Stage C semantics (LSB radix sort)
  obtain ⟨hmC_in, hmC_wh, hmC_tp, hC_rev, hC_len⟩ :=
    execMicroProg_radixSortOps_full x B S0 mB hmB_in hmB_wh hmB_tp
  rw [hS0_fst] at hmC_in hmC_wh hmC_tp hC_rev hC_len
  set mC := execMicroProg x (radixSortOps B keys0) mB
  have hBpow : 2 * W ≤ 2 ^ B := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * W + 1)
    dsimp only [B]; omega
  have hsort_keys : (radixSort B S0).map Prod.fst = List.range (2 * W) :=
    radixSort_keys_eq_range (2 * W) B S0 (by rwa [hS0_fst]) hBpow
  have hsort_len : (radixSort B S0).length = 2 * W := by
    have := congrArg List.length hsort_keys; simpa using this
  have hmC_val : ∀ d < 2 * W, mC.workTape 0 (d : ℤ) = srcVal (targets.getD d 0) := by
    intro d hd
    rw [hmC_tp d (by omega)]
    have hmem : (radixSort B S0)[d]'(by omega) ∈ S0 :=
      (radixSort_perm B S0).subset (List.getElem_mem (by omega))
    have hfst : ((radixSort B S0)[d]'(by omega)).1 = d := by
      have h := congrArg (fun l => l[d]?) hsort_keys
      have hd1 : d < ((radixSort B S0).map Prod.fst).length := by simp [hsort_len, hd]
      have hd2 : d < (List.range (2 * W)).length := by simp [hd]
      rw [List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2] at h
      simpa using h
    simp only [S0, List.mem_map] at hmem
    obtain ⟨d', _, heq⟩ := hmem
    have : d' = d := by rw [← hfst, ← heq]
    rw [← heq, this]
  -- Stage D semantics (single-pass gate evaluation)
  have hD1_spec := execMicroProg_evalPairGates x W prev layer hval mC hmC_in (hmC_wh 0) (hmC_wh 1)
    (hmC_wh 2) (fun i hi => ⟨by rw [hmC_val (2 * i) (by omega), (ht_get i hi).1],
      by rw [hmC_val (2 * i + 1) (by omega), (ht_get i hi).2]⟩)
  set mD1 := execMicroProg x (layer.flatMap evalPairGate) mC
  have hD1_in : mD1.inHead = 0 := hD1_spec.1
  have hD1_w0 : mD1.workHead 0 = ((2 * layer.length : ℕ) : ℤ) := hD1_spec.2.1
  have hD1_w1 : mD1.workHead 1 = (layer.length : ℤ) := hD1_spec.2.2.1
  have hD1_w2 : mD1.workHead 2 = 0 := hD1_spec.2.2.2.1
  have hD1_tp : ∀ i (hi : i < layer.length), mD1.workTape 1 (i : ℤ) = layer[i].eval x prev :=
    hD1_spec.2.2.2.2
  set mD2 := execMicroProg x (moveWorkN 0 .L (2 * W) ++ moveWorkN 1 .L W) mD1
  have hmD2_in : mD2.inHead = 0 := by simp [mD2, execMicroProg_moveWorkN, hD1_in]
  have hmD2_wh : ∀ j : Fin 3, mD2.workHead j = 0 := by
    intro j; fin_cases j <;>
      simp [mD2, execMicroProg_moveWorkN, hD1_w0, hD1_w1, hD1_w2, hlen, Dir.toInt]
  have hmD2_tp : mD2.workTape = mD1.workTape := by simp [mD2, execMicroProg_moveWorkN]
  have hD3_spec := execMicroProg_copyWorkR x 1 0 (by decide) W mD2
  set mD3 := execMicroProg x (copyWorkR 1 0 W) mD2
  have hD3_in : mD3.inHead = mD2.inHead := hD3_spec.1
  have hD3_wh : ∀ j : Fin 3, mD3.workHead j =
      if j = 1 ∨ j = 0 then mD2.workHead j + (W : ℤ) else mD2.workHead j := hD3_spec.2.1
  have hD3_tp : ∀ j pos, mD3.workTape j pos =
      if j = 0 ∧ mD2.workHead 0 ≤ pos ∧ pos < mD2.workHead 0 + (W : ℤ) then
        mD2.workTape 1 (mD2.workHead 1 + (pos - mD2.workHead 0))
      else mD2.workTape j pos := hD3_spec.2.2
  set mD := execMicroProg x (moveWorkN 0 .L W ++ moveWorkN 1 .L W) mD3
  have hout : execMicroProg x (compileRevLayer n W layer) m = mD := by
    simp [compileRevLayer, fanOutOps, mD, mD3, mD2, mD1, mC, mB, mB3, mB2, mB1, mA, mA2, mA1,
      targets, keys0, B]
  -- Reversal and length bounds
  have hrev_le : microProgReversals (compileRevLayer n W layer) ≤ 16 * B + 44 := by
    have hA1 : microProgReversals (moveWorkN 0 .R W ++ copyInToWork0 n) = 0 :=
      ((allNonNeg_moveWorkN_R 0 W).append (allNonNeg_copyInToWork0 n)).rev_zero
    have hA2 : microProgReversals (moveInN .L n ++ moveWorkN 0 .L (W + n)) = 0 :=
      ((allNonPos_moveInN_L n).append (allNonPos_moveWorkN_L 0 (W + n))).rev_zero
    have hB1 : microProgReversals (fanOutPass (W + n) targets) = 0 := by
      apply AllNonNeg.rev_zero
      refine ⟨fun op hop => ?_, fun op hop j => ?_⟩
      · simp only [fanOutPass, fanOutStep, List.mem_flatMap, List.mem_append, List.mem_singleton,
          List.mem_flatten, List.mem_replicate] at hop
        obtain ⟨_, _, (rfl | ⟨_, ⟨_, rfl⟩, hm2⟩) | rfl⟩ := hop
        · simp [MicroOp.inDir]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with rfl | rfl <;> simp [MicroOp.inDir]
        · simp [MicroOp.inDir]
      · simp only [fanOutPass, fanOutStep, List.mem_flatMap, List.mem_append, List.mem_singleton,
          List.mem_flatten, List.mem_replicate] at hop
        obtain ⟨_, _, (rfl | ⟨_, ⟨_, rfl⟩, hm2⟩) | rfl⟩ := hop
        · fin_cases j <;> simp [MicroOp.workDir]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with rfl | rfl <;> fin_cases j <;> simp [MicroOp.workDir]
        · fin_cases j <;> simp [MicroOp.workDir]
    have hB2 : microProgReversals
        (moveWorkN 0 .L (W + n) ++ moveWorkN 1 .L targets.length) = 0 :=
      ((allNonPos_moveWorkN_L 0 (W + n)).append (allNonPos_moveWorkN_L 1 targets.length)).rev_zero
    have hB3 : microProgReversals (copyWorkR 1 0 targets.length) = 0 :=
      (allNonNeg_copyWorkR 1 0 targets.length).rev_zero
    have hB4 : microProgReversals
        (moveWorkN 0 .L targets.length ++ moveWorkN 1 .L targets.length) = 0 :=
      ((allNonPos_moveWorkN_L 0 targets.length).append
        (allNonPos_moveWorkN_L 1 targets.length)).rev_zero
    have hB_rev : microProgReversals (fanOutOps (W + n) targets) ≤ 12 := by
      let b1 := fanOutPass (W + n) targets
      let b2 := moveWorkN 0 .L (W + n) ++ moveWorkN 1 .L targets.length
      let b3 := copyWorkR 1 0 targets.length
      let b4 := moveWorkN 0 .L targets.length ++ moveWorkN 1 .L targets.length
      have hb1 : microProgReversals b1 = 0 := hB1
      have hb2 : microProgReversals b2 = 0 := hB2
      have hb3 : microProgReversals b3 = 0 := hB3
      have hb4 : microProgReversals b4 = 0 := hB4
      change microProgReversals (b1 ++ b2 ++ b3 ++ b4) ≤ 12
      have h1 := microProgReversals_append_le b1 b2
      have h2 := microProgReversals_append_le (b1 ++ b2) b3
      have h3 := microProgReversals_append_le (b1 ++ b2 ++ b3) b4
      omega
    have hD1 : microProgReversals (layer.flatMap evalPairGate) = 0 := by
      apply AllNonNeg.rev_zero
      refine ⟨fun op hop => ?_, fun op hop j => ?_⟩
      · simp only [List.mem_flatMap] at hop; obtain ⟨g, _, h⟩ := hop
        cases g <;> simp [evalPairGate] at h <;>
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MicroOp.inDir]
      · simp only [List.mem_flatMap] at hop; obtain ⟨g, _, h⟩ := hop
        cases g <;> simp [evalPairGate] at h <;>
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
            simp [MicroOp.workDir]
    have hD2 : microProgReversals (moveWorkN 0 .L (2 * W) ++ moveWorkN 1 .L W) = 0 :=
      ((allNonPos_moveWorkN_L 0 (2 * W)).append (allNonPos_moveWorkN_L 1 W)).rev_zero
    have hD3 : microProgReversals (copyWorkR 1 0 W) = 0 := (allNonNeg_copyWorkR 1 0 W).rev_zero
    have hD4 : microProgReversals (moveWorkN 0 .L W ++ moveWorkN 1 .L W) = 0 :=
      ((allNonPos_moveWorkN_L 0 W).append (allNonPos_moveWorkN_L 1 W)).rev_zero
    let p1 := moveWorkN 0 .R W ++ copyInToWork0 n
    let p2 := moveInN .L n ++ moveWorkN 0 .L (W + n)
    let p3 := fanOutOps (W + n) targets
    let p4 := radixSortOps B keys0
    let p5 := layer.flatMap evalPairGate
    let p6 := moveWorkN 0 .L (2 * W) ++ moveWorkN 1 .L W
    let p7 := copyWorkR 1 0 W
    let p8 := moveWorkN 0 .L W ++ moveWorkN 1 .L W
    have hp1 : microProgReversals p1 = 0 := hA1
    have hp2 : microProgReversals p2 = 0 := hA2
    have hp3 : microProgReversals p3 ≤ 12 := hB_rev
    have hp4 : microProgReversals p4 ≤ 16 * B := hC_rev
    have hp5 : microProgReversals p5 = 0 := hD1
    have hp6 : microProgReversals p6 = 0 := hD2
    have hp7 : microProgReversals p7 = 0 := hD3
    have hp8 : microProgReversals p8 = 0 := hD4
    change microProgReversals (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) ≤ 16 * B + 44
    have h1 := microProgReversals_append_le p1 p2
    have h2 := microProgReversals_append_le (p1 ++ p2) p3
    have h3 := microProgReversals_append_le (p1 ++ p2 ++ p3) p4
    have h4 := microProgReversals_append_le (p1 ++ p2 ++ p3 ++ p4) p5
    have h5 := microProgReversals_append_le (p1 ++ p2 ++ p3 ++ p4 ++ p5) p6
    have h6 := microProgReversals_append_le (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) p7
    have h7 := microProgReversals_append_le (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) p8
    omega
  have hlen_le : (compileRevLayer n W layer).length ≤ 9 * n + (24 * B + 39) * W := by
    have hfo : (fanOutPass (W + n) targets).length = 2 * (W + n) + 2 * (2 * W) := by
      have hstep_len : ∀ u, (fanOutStep (destsFor targets u).length).length =
          2 + 2 * (destsFor targets u).length := by
        intro u; unfold fanOutStep
        rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton,
          List.length_flatten, List.map_replicate, List.sum_replicate]; simp; omega
      unfold fanOutPass
      rw [List.length_flatMap]
      have hsum_map : ∀ (l : List ℕ),
          (l.map (fun u => (fanOutStep (destsFor targets u).length).length)).sum =
            2 * l.length + 2 * (l.map (fun u => (destsFor targets u).length)).sum := by
        intro l; induction l with
        | nil => simp
        | cons u r ihr => simp only [List.map_cons, List.sum_cons, List.length_cons, hstep_len u, ihr]; omega
      rw [hsum_map, List.length_range, ← List.length_flatMap]
      change 2 * (W + n) + 2 * keys0.length = _
      rw [hk0len]
    have hrad_len : (radixSortOps B keys0).length = 24 * B * W := by
      have hS0len : S0.length = 2 * W := by simp [S0, hk0len]
      rw [hC_len, hS0len]; ring
    have hev_len : (layer.flatMap evalPairGate).length ≤ 7 * W := by
      rw [List.length_flatMap]
      have h := list_sum_le_mul' layer (fun g => (evalPairGate g).length) 7
        (fun g _ => by cases g <;> simp [evalPairGate])
      rw [hlen] at h; linarith
    unfold compileRevLayer fanOutOps
    change ((moveWorkN 0 .R W ++ copyInToWork0 n) ++
      (moveInN .L n ++ moveWorkN 0 .L (W + n)) ++
      (fanOutPass (W + n) targets ++
        (moveWorkN 0 .L (W + n) ++ moveWorkN 1 .L targets.length) ++
        copyWorkR 1 0 targets.length ++
        (moveWorkN 0 .L targets.length ++ moveWorkN 1 .L targets.length)) ++
      radixSortOps B keys0 ++
      layer.flatMap evalPairGate ++
      (moveWorkN 0 .L (2 * W) ++ moveWorkN 1 .L W) ++
      copyWorkR 1 0 W ++
      (moveWorkN 0 .L W ++ moveWorkN 1 .L W)).length ≤ _
    simp only [List.length_append, moveWorkN, moveInN, List.length_replicate, copyInToWork0_length,
      hfo, copyWorkR_length, htlen, hrad_len]
    linarith
  rw [hout]
  refine ⟨by simp [mD, execMicroProg_moveWorkN, hD3_in, hmD2_in],
    fun j => by fin_cases j <;> simp [mD, execMicroProg_moveWorkN, hD3_wh, hmD2_wh, Dir.toInt],
    fun i hi => ?_, hrev_le, hlen_le⟩
  simp only [mD, execMicroProg_append, execMicroProg_moveWorkN]
  rw [hD3_tp 0 (i : ℤ), hmD2_wh 0, hmD2_wh 1]
  simp only [true_and, Int.natCast_nonneg, zero_add, Int.ofNat_lt.mpr hi, ↓reduceIte, sub_zero,
    hmD2_tp, lookup_evalLayer x prev layer i (by omega)]
  exact hD1_tp i (by omega)

/-- **Direction 2B (`SIZE_DEPTH(S, D) ⊆ REV_TIME_oblivious(O(D · log(W + 2)), O(D · n + S · log(W + 2)))`):**
Every well-formed layered Boolean circuit `C` on `n` inputs compiles into an oblivious 3-work-tape
`microTM` program using at most
`48 * C.depth * (Nat.log 2 (2 * C.width + 1) + 2) + 4` total head reversals and time at most
`6 * (9 * C.depth * n + (24 * (Nat.log 2 (2 * C.width + 1) + 1) + 39) * C.size + C.width + 1)`. -/
theorem layeredCircuit_to_oblivious_revTime (C : LayeredCircuit) (hC : C.WellFormed) :
    let ops := compileRevCircuit C
    let α := encodeMicroProg ops
    let T := 6 * ops.length
    let sched := microSchedule ops
    microTM.FollowsSchedule C.varCount α T sched ∧
    sched.totalReversals T ≤ 48 * C.depth * (Nat.log 2 (2 * C.width + 1) + 2) + 4 ∧
    T ≤ 6 * (9 * C.depth * C.varCount +
      (24 * (Nat.log 2 (2 * C.width + 1) + 1) + 39) * C.size + C.width + 1) ∧
    ∀ x : Word, x.length = C.varCount → microTM.accepts x α T = C.eval x := by
  intro ops α T sched
  obtain ⟨hfol, hrev_eq, hrun, _⟩ := microTM_run_program C.varCount ops
  set B := Nat.log 2 (2 * C.width + 1) + 1
  have hlayers : ∀ (x : Word), x.length = C.varCount →
      ∀ (ls : List (List LayerGate)) (prev : List Bool) (m : MicroMem),
        (∀ l ∈ ls, l.length = C.width ∧ ∀ g ∈ l, g.Valid C.varCount C.width) →
        m.inHead = 0 → (∀ j : Fin 3, m.workHead j = 0) →
        (∀ i < C.width, m.workTape 0 (i : ℤ) = lookup prev i) →
        let out := execMicroProg x (ls.flatMap (compileRevLayer C.varCount C.width)) m
        out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
        (∀ i < C.width, out.workTape 0 (i : ℤ) = lookup (evalLayers x ls prev) i) ∧
        microProgReversals (ls.flatMap (compileRevLayer C.varCount C.width)) ≤
          ls.length * (16 * B + 48) ∧
        (ls.flatMap (compileRevLayer C.varCount C.width)).length ≤
          ls.length * (9 * C.varCount + (24 * B + 39) * C.width) := by
    intro x hx ls; induction ls with
    | nil =>
        intro prev m _ hi hw hp
        exact ⟨hi, hw, hp,
          by simp [microProgReversals, countDirReversals, countDirReversalsAux], by simp⟩
    | cons l rest ih =>
        intro prev m hvl hi hw hp
        simp only [List.flatMap_cons, execMicroProg_append, evalLayers, List.length_append,
          List.length_cons]
        obtain ⟨hlen, hvg⟩ := hvl l (List.mem_cons_self ..)
        obtain ⟨hi1, hw1, ht1, hr1, hl1⟩ := compileRevLayer_spec x C.width l hlen
          (by simpa [hx] using hvg) prev m hi hw hp
        rw [hx] at hi1 hw1 ht1 hr1 hl1
        obtain ⟨hi2, hw2, ht2, hr2, hl2⟩ := ih (evalLayer x prev l) _
          (fun l' hl' => hvl l' (List.mem_cons_of_mem _ hl')) hi1 hw1 ht1
        have hr_app := microProgReversals_append_le (compileRevLayer C.varCount C.width l)
          (rest.flatMap (compileRevLayer C.varCount C.width))
        refine ⟨hi2, hw2, ht2, ?_, ?_⟩
        · calc microProgReversals _ ≤ (16 * B + 44) + rest.length * (16 * B + 48) + 4 := by omega
            _ = (rest.length + 1) * (16 * B + 48) := by ring
        · calc (compileRevLayer C.varCount C.width l).length +
              (rest.flatMap (compileRevLayer C.varCount C.width)).length
              ≤ (9 * C.varCount + (24 * B + 39) * C.width) +
                rest.length * (9 * C.varCount + (24 * B + 39) * C.width) := Nat.add_le_add hl1 hl2
            _ = (rest.length + 1) * (9 * C.varCount + (24 * B + 39) * C.width) := by ring
  obtain ⟨_, _, _, hrev_ls, hlen_ls⟩ := hlayers (List.replicate C.varCount false) (by simp)
    C.layers (List.replicate C.width false) initMicroMem hC.2.2 rfl (fun _ => rfl)
    (fun i hi => by simp [initMicroMem, lookup, hi])
  have htail_rev : microProgReversals (moveWorkN 0 .R C.outputWire ++ [.loadWorkA 0]) = 0 := by
    apply ((allNonNeg_moveWorkN_R 0 C.outputWire).append _).rev_zero
    exact ⟨fun op h => by rcases List.mem_singleton.mp h with rfl; simp [MicroOp.inDir],
      fun op h j => by rcases List.mem_singleton.mp h with rfl; simp [MicroOp.workDir]⟩
  have hrev_tot : sched.totalReversals T ≤ 48 * C.depth * (Nat.log 2 (2 * C.width + 1) + 2) + 4 := by
    rw [hrev_eq]
    have ha := microProgReversals_append_le
      (C.layers.flatMap (compileRevLayer C.varCount C.width))
      (moveWorkN 0 .R C.outputWire ++ [.loadWorkA 0])
    have hB2 : 16 * B + 48 ≤ 48 * (Nat.log 2 (2 * C.width + 1) + 2) := by dsimp only [B]; omega
    have hmul : C.depth * (16 * B + 48) ≤
        48 * C.depth * (Nat.log 2 (2 * C.width + 1) + 2) := by
      calc C.depth * (16 * B + 48)
          ≤ C.depth * (48 * (Nat.log 2 (2 * C.width + 1) + 2)) := Nat.mul_le_mul_left _ hB2
        _ = 48 * C.depth * (Nat.log 2 (2 * C.width + 1) + 2) := by ring
    change microProgReversals (C.layers.flatMap (compileRevLayer C.varCount C.width) ++
      (moveWorkN 0 .R C.outputWire ++ [.loadWorkA 0])) ≤ _
    unfold LayeredCircuit.depth at hmul ⊢
    omega
  have hT_tot : T ≤ 6 * (9 * C.depth * C.varCount +
      (24 * (Nat.log 2 (2 * C.width + 1) + 1) + 39) * C.size + C.width + 1) := by
    have h1 : ops.length ≤ 9 * C.depth * C.varCount + (24 * B + 39) * C.size + C.width + 1 := by
      simp only [ops, compileRevCircuit, List.length_append, moveWorkN, List.length_replicate,
        List.length_singleton]
      have hout := hC.2.1
      have hdist : C.layers.length * (9 * C.varCount + (24 * B + 39) * C.width) =
          9 * C.depth * C.varCount + (24 * B + 39) * C.size := by
        unfold LayeredCircuit.size LayeredCircuit.depth; ring
      omega
    dsimp only [T, B] at h1 ⊢; omega
  refine ⟨hfol, hrev_tot, hT_tot, fun x hx => ?_⟩
  rw [(hrun x).2]
  obtain ⟨_, hw1, ht1, _, _⟩ := hlayers x hx C.layers (List.replicate C.width false) initMicroMem
    hC.2.2 rfl (fun _ => rfl) (fun i hi => by simp [initMicroMem, lookup, hi])
  simp only [ops, compileRevCircuit, execMicroProg_append, execMicroProg_moveWorkN,
    execMicroProg_cons, execMicroProg_nil, execMicroOp, microNextA, hw1 0, zero_add, Dir.toInt,
    mul_one, ↓reduceIte, ht1 C.outputWire hC.2.1, LayeredCircuit.eval]

end DepthToReversal

/-! ## Section 2: Tree-Unwinding Log-Space Evaluation (`NC¹ ⊆ L_oblivious/poly`) -/

section TreeUnwinding

/-- Depth-first recursive RPN stack evaluator on work tape `0` of `microTM`. Given the reversed
layer list `revLs` (head = current top layer) and target wire `w`, leaves the evaluated bit at
`workHead 0`, restores all heads, and never modifies cells strictly below `workHead 0`. -/
def evalTreeOps : List (List LayerGate) → ℕ → List MicroOp
  | [], _ => [.setA false, .storeWorkA 0]
  | layer :: below, w =>
      match layer.getD w (.const false) with
      | .const b => [.setA b, .storeWorkA 0]
      | .input idx => moveInN .R idx ++ [.loadInA] ++ moveInN .L idx ++ [.storeWorkA 0]
      | .gate op a b =>
          evalTreeOps below a ++ [.moveWork 0 .R] ++ evalTreeOps below b ++
            [.loadWorkB 0, .moveWork 0 .L, .loadWorkA 0, .applyOp op, .storeWorkA 0]

/-- Compile a layered circuit into its depth-first tree-unwinding `microTM` program. -/
def compileTreeCircuit (C : LayeredCircuit) : List MicroOp :=
  evalTreeOps C.layers.reverse C.outputWire ++ [.loadWorkA 0]

private theorem evalTreeOps_length_bound (n W : ℕ) :
    ∀ (revLs : List (List LayerGate)),
      (∀ l ∈ revLs, l.length = W ∧ ∀ g ∈ l, g.Valid n W) →
      ∀ w < W, (evalTreeOps revLs w).length + 6 ≤ (2 * n + 8) * 2 ^ revLs.length
  | [], _, _, _ => by simp [evalTreeOps]
  | layer :: below, hvl, w, hw => by
      obtain ⟨hlen, hvg⟩ := hvl layer (List.mem_cons_self ..)
      have hw' : w < layer.length := by omega
      have hget : layer.getD w (.const false) = layer[w] := List.getD_eq_getElem layer _ hw'
      have hgv := hvg layer[w] (List.getElem_mem hw')
      simp only [evalTreeOps, hget, List.length_cons]
      cases hg : layer[w] with
      | const b =>
          have hpow : 1 ≤ 2 ^ (below.length + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [List.length_cons, List.length_nil]
          nlinarith
      | input idx =>
          rw [hg] at hgv
          simp only [LayerGate.Valid] at hgv
          have hpow : 1 ≤ 2 ^ (below.length + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [List.length_append, List.length_cons, List.length_nil, moveInN,
            List.length_replicate]
          nlinarith
      | gate op a b =>
          rw [hg] at hgv
          simp only [LayerGate.Valid] at hgv
          have hbelow : ∀ l ∈ below, l.length = W ∧ ∀ g ∈ l, g.Valid n W :=
            fun l hl => hvl l (List.mem_cons_of_mem _ hl)
          have ha := evalTreeOps_length_bound n W below hbelow a hgv.1
          have hb := evalTreeOps_length_bound n W below hbelow b hgv.2
          simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]
          linarith

private theorem execMicroProg_evalTreeOps (x : Word) (W S : ℕ) :
    ∀ (revLs : List (List LayerGate)) (w : ℕ) (m : MicroMem),
      (∀ l ∈ revLs, l.length = W ∧ ∀ g ∈ l, g.Valid x.length W) →
      w < W → m.inHead = 0 →
      0 ≤ m.workHead 0 → m.workHead 0 + (revLs.length : ℤ) < (S : ℤ) →
      m.workHead 1 = 0 → m.workHead 2 = 0 →
      let out := execMicroProg x (evalTreeOps revLs w) m
      out.inHead = 0 ∧
      (∀ j : Fin 3, out.workHead j = m.workHead j) ∧
      out.workTape 0 (m.workHead 0) =
        lookup (evalLayers x revLs.reverse (List.replicate W false)) w ∧
      (∀ pos, pos < m.workHead 0 → out.workTape 0 pos = m.workTape 0 pos) ∧
      MicroSpaceBound S m (evalTreeOps revLs w)
  | [], w, m, _, hw, hin, h0nn, h0lt, hw1, hw2 => by
      have hmS : ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < (S : ℤ) := by
        intro j; fin_cases j <;> simp [hw1, hw2] <;> omega
      refine ⟨by simp [evalTreeOps, execMicroOp, MicroOp.inDir, Dir.toInt, hin],
        fun j => by simp [evalTreeOps, execMicroOp, MicroOp.workDir, Dir.toInt],
        ?_, fun pos hpos => ?_, ?_⟩
      · simp only [evalTreeOps, execMicroProg_cons, execMicroProg_nil,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_setA]
        simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, evalLayers, lookup, hw]
      · simp only [evalTreeOps, execMicroProg_cons, execMicroProg_nil,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_setA]
        have hne : pos ≠ m.workHead 0 := by omega
        simp [execMicroOp, MicroOp.workDir, Dir.toInt, hne]
      · refine ⟨hmS, fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j,
          fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j⟩
  | layer :: below, w, m, hvl, hw, hin, h0nn, h0lt, hw1, hw2 => by
      have hmS : ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < (S : ℤ) := by
        intro j; fin_cases j <;> simp [hw1, hw2] <;> omega
      obtain ⟨hlen, hvg⟩ := hvl layer (List.mem_cons_self ..)
      have hw' : w < layer.length := by omega
      have hget : layer.getD w (.const false) = layer[w] := List.getD_eq_getElem layer _ hw'
      have hgv := hvg layer[w] (List.getElem_mem hw')
      have hrev_eval : lookup (evalLayers x (layer :: below).reverse (List.replicate W false)) w =
          layer[w].eval x (evalLayers x below.reverse (List.replicate W false)) := by
        simp only [List.reverse_cons, evalLayers_append, evalLayers]
        exact lookup_evalLayer x _ layer w hw'
      rw [hrev_eval]
      simp only [evalTreeOps, hget]
      cases hg : layer[w] with
      | const b =>
          refine ⟨by simp [execMicroOp, MicroOp.inDir, Dir.toInt, hin],
            fun j => by simp [execMicroOp, MicroOp.workDir, Dir.toInt],
            ?_, fun pos hpos => ?_, ?_⟩
          · simp only [execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_storeWorkA,
              execMicroOp_workTape_setA]
            simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, LayerGate.eval]
          · simp only [execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_storeWorkA,
              execMicroOp_workTape_setA]
            simp [execMicroOp, MicroOp.workDir, Dir.toInt, show pos ≠ m.workHead 0 by omega]
          · refine ⟨hmS, fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j,
              fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j⟩
      | input idx =>
          rw [hg] at hgv
          simp only [LayerGate.Valid] at hgv
          refine ⟨by simp [execMicroProg_moveInN, execMicroOp, MicroOp.inDir, Dir.toInt, hin],
            fun j => by simp [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt],
            ?_, fun pos hpos => ?_, ?_⟩
          · simp only [execMicroProg_append, execMicroProg_moveInN, execMicroProg_cons,
              execMicroProg_nil, execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadInA]
            simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, hin, readROTape, hgv, lookup,
              LayerGate.eval]
          · simp only [execMicroProg_append, execMicroProg_moveInN, execMicroProg_cons,
              execMicroProg_nil, execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadInA]
            simp [execMicroOp, MicroOp.workDir, Dir.toInt, show pos ≠ m.workHead 0 by omega]
          · refine microSpaceBound_append S x m _ _
              (microSpaceBound_append S x m _ _
                (microSpaceBound_append S x m _ _ (microSpaceBound_moveInN S .R idx m hmS)
                  ⟨fun j => by simpa [execMicroProg_moveInN] using hmS j,
                   fun j => by simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir,
                     Dir.toInt] using hmS j⟩)
                (microSpaceBound_moveInN S .L idx _ fun j => by
                  simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j))
              ⟨fun j => by
                  simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j,
               fun j => by
                  simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt] using hmS j⟩
      | gate op a b =>
          rw [hg] at hgv
          simp only [LayerGate.Valid] at hgv
          have hbelow : ∀ l ∈ below, l.length = W ∧ ∀ g ∈ l, g.Valid x.length W :=
            fun l hl => hvl l (List.mem_cons_of_mem _ hl)
          have h1 := execMicroProg_evalTreeOps x W S below a m hbelow hgv.1 hin h0nn
            (by simp only [List.length_cons] at h0lt; push_cast at h0lt ⊢; omega) hw1 hw2
          set m1 := execMicroProg x (evalTreeOps below a) m
          have hm1_in : m1.inHead = 0 := h1.1
          have hm1_wh : ∀ j : Fin 3, m1.workHead j = m.workHead j := h1.2.1
          have hm1_tp : m1.workTape 0 (m.workHead 0) =
              lookup (evalLayers x below.reverse (List.replicate W false)) a := h1.2.2.1
          have hm1_pre : ∀ pos, pos < m.workHead 0 → m1.workTape 0 pos = m.workTape 0 pos := h1.2.2.2.1
          have hsb1 : MicroSpaceBound S m (evalTreeOps below a) := h1.2.2.2.2
          set m2 := execMicroOp x (.moveWork 0 .R) m1
          have hm2_in : m2.inHead = 0 := by simp [m2, execMicroOp, MicroOp.inDir, Dir.toInt, hm1_in]
          have hm2_wh0 : m2.workHead 0 = m.workHead 0 + 1 := by
            simp [m2, execMicroOp, MicroOp.workDir, Dir.toInt, hm1_wh 0]
          have hm2_wh1 : m2.workHead 1 = 0 := by
            simp [m2, execMicroOp, MicroOp.workDir, Dir.toInt, hm1_wh 1, hw1]
          have hm2_wh2 : m2.workHead 2 = 0 := by
            simp [m2, execMicroOp, MicroOp.workDir, Dir.toInt, hm1_wh 2, hw2]
          have hm2_tp : m2.workTape = m1.workTape := execMicroOp_workTape_moveWork x 0 .R m1
          have hm2S : ∀ j : Fin 3, 0 ≤ m2.workHead j ∧ m2.workHead j < (S : ℤ) := by
            intro j; fin_cases j <;> simp [hm2_wh0, hm2_wh1, hm2_wh2] <;>
              (simp only [List.length_cons] at h0lt; push_cast at h0lt ⊢; omega)
          have h2 := execMicroProg_evalTreeOps x W S below b m2 hbelow hgv.2 hm2_in
            (by rw [hm2_wh0]; omega)
            (by rw [hm2_wh0]; simp only [List.length_cons] at h0lt; push_cast at h0lt ⊢; omega)
            hm2_wh1 hm2_wh2
          set m3 := execMicroProg x (evalTreeOps below b) m2
          have hm3_in : m3.inHead = 0 := h2.1
          have hm3_wh : ∀ j : Fin 3, m3.workHead j = m2.workHead j := h2.2.1
          have hm3_tpB : m3.workTape 0 (m.workHead 0 + 1) =
              lookup (evalLayers x below.reverse (List.replicate W false)) b := by
            simpa [hm2_wh0] using h2.2.2.1
          have hm3_pre : ∀ pos, pos < m.workHead 0 + 1 → m3.workTape 0 pos = m1.workTape 0 pos := by
            intro pos hpos
            have := h2.2.2.2.1 pos (by rw [hm2_wh0]; exact hpos)
            rwa [hm2_tp] at this
          have hm3_tpA : m3.workTape 0 (m.workHead 0) =
              lookup (evalLayers x below.reverse (List.replicate W false)) a := by
            rw [hm3_pre (m.workHead 0) (by omega), hm1_tp]
          have hsb2 : MicroSpaceBound S m2 (evalTreeOps below b) := h2.2.2.2.2
          have hm3S : ∀ j : Fin 3, 0 ≤ m3.workHead j ∧ m3.workHead j < (S : ℤ) := by
            intro j; rw [hm3_wh j]; exact hm2S j
          have hm3_wh0 : m3.workHead 0 = m.workHead 0 + 1 := (hm3_wh 0).trans hm2_wh0
          have hm3_wh1 : m3.workHead 1 = 0 := (hm3_wh 1).trans hm2_wh1
          have hm3_wh2 : m3.workHead 2 = 0 := (hm3_wh 2).trans hm2_wh2
          set tail := [MicroOp.loadWorkB 0, .moveWork 0 .L, .loadWorkA 0, .applyOp op, .storeWorkA 0]
          have hfull : execMicroProg x (evalTreeOps below a ++ [.moveWork 0 .R] ++
              evalTreeOps below b ++ tail) m = execMicroProg x tail m3 := by
            simp [m3, m2, m1]
          rw [hfull]
          refine ⟨by simp [tail, execMicroOp, MicroOp.inDir, Dir.toInt, hm3_in],
            fun j => by fin_cases j <;> simp [tail, execMicroOp, MicroOp.workDir, Dir.toInt,
              hm3_wh0, hm3_wh1, hm3_wh2, hw1, hw2],
            ?_, fun pos hpos => ?_, ?_⟩
          · simp only [tail, execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_storeWorkA,
              execMicroOp_workTape_applyOp, execMicroOp_workTape_loadWorkA,
              execMicroOp_workTape_moveWork, execMicroOp_workTape_loadWorkB]
            simp [execMicroOp, microNextA, microNextB, MicroOp.workDir, Dir.toInt, hm3_wh0,
              hm3_tpA, hm3_tpB, LayerGate.eval]
          · simp only [tail, execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_storeWorkA,
              execMicroOp_workTape_applyOp, execMicroOp_workTape_loadWorkA,
              execMicroOp_workTape_moveWork, execMicroOp_workTape_loadWorkB]
            simp only [execMicroOp, MicroOp.workDir, Dir.toInt, hm3_wh0, add_zero, ↓reduceIte,
              add_neg_cancel_right]
            have hne : pos ≠ m.workHead 0 := by omega
            simp only [hne, and_false, ↓reduceIte]
            exact (hm3_pre pos (by omega)).trans (hm1_pre pos hpos)
          · have hstep_r : MicroSpaceBound S m1 [.moveWork 0 .R] :=
              ⟨fun j => by rw [hm1_wh j]; exact hmS j, hm2S⟩
            have hsb_aR : MicroSpaceBound S m (evalTreeOps below a ++ [.moveWork 0 .R]) :=
              microSpaceBound_append S x m _ _ hsb1 hstep_r
            have hsb_aRb : MicroSpaceBound S m
                (evalTreeOps below a ++ [.moveWork 0 .R] ++ evalTreeOps below b) := by
              refine microSpaceBound_append S x m _ _ hsb_aR ?_
              simpa [m2, m1] using hsb2
            have hsb_tail : MicroSpaceBound S m3 tail := by
              have hback : ∀ j : Fin 3,
                  0 ≤ (execMicroOp [] (.moveWork 0 .L) (execMicroOp [] (.loadWorkB 0) m3)).workHead j ∧
                  (execMicroOp [] (.moveWork 0 .L) (execMicroOp [] (.loadWorkB 0) m3)).workHead j <
                    (S : ℤ) := by
                intro j
                have hwh_eq :
                    (execMicroOp [] (.moveWork 0 .L) (execMicroOp [] (.loadWorkB 0) m3)).workHead j =
                      m.workHead j := by
                  fin_cases j <;> simp [execMicroOp, MicroOp.workDir, Dir.toInt,
                    hm3_wh0, hm3_wh1, hm3_wh2, hw1, hw2]
                rw [hwh_eq]; exact hmS j
              refine ⟨hm3S,
                fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hm3S j,
                hback,
                fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hback j,
                fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hback j,
                fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hback j⟩
            refine microSpaceBound_append S x m _ _ hsb_aRb ?_
            simpa [m3, m2, m1] using hsb_tail

/-- **Tree-Unwinding Log-Space Evaluation (`DEPTH(D) ⊆ TISP_oblivious(O(2^D · (n + 1)), D + 1)`):**
Every well-formed layered Boolean circuit `C` of depth `D` on `n` inputs compiles into an oblivious
3-work-tape `microTM` program using work space `≤ D + 1` and time
`≤ 6 * ((2 * n + 8) * 2 ^ D)`. -/
theorem layeredCircuit_depth_to_logspace (C : LayeredCircuit) (hC : C.WellFormed) :
    let ops := compileTreeCircuit C
    let α := encodeMicroProg ops
    let T := 6 * ops.length
    let sched := microSchedule ops
    microTM.FollowsSchedule C.varCount α T sched ∧
    sched.SpaceBounded T (C.depth + 1) ∧
    T ≤ 6 * ((2 * C.varCount + 8) * 2 ^ C.depth) ∧
    ∀ x : Word, x.length = C.varCount → microTM.accepts x α T = C.eval x := by
  intro ops α T sched
  obtain ⟨hfol, _, hrun, hsp_bridge⟩ := microTM_run_program C.varCount ops
  have hrev_vl : ∀ l ∈ C.layers.reverse,
      l.length = C.width ∧ ∀ g ∈ l, g.Valid C.varCount C.width := by
    intro l hl; exact hC.2.2 l (List.mem_reverse.mp hl)
  have hlen : ops.length ≤ (2 * C.varCount + 8) * 2 ^ C.depth := by
    have h := evalTreeOps_length_bound C.varCount C.width C.layers.reverse hrev_vl C.outputWire hC.2.1
    simp only [ops, compileTreeCircuit, List.length_append, List.length_singleton,
      List.length_reverse] at h ⊢
    unfold LayeredCircuit.depth; omega
  have hsb : MicroSpaceBound (C.depth + 1) initMicroMem ops := by
    have hx : (List.replicate C.varCount false).length = C.varCount := by simp
    have h1 := execMicroProg_evalTreeOps (List.replicate C.varCount false) C.width (C.depth + 1)
      C.layers.reverse C.outputWire initMicroMem (by simpa [hx] using hrev_vl) hC.2.1 rfl
      (by simp [initMicroMem])
      (by simp [initMicroMem, LayeredCircuit.depth]) rfl rfl
    refine microSpaceBound_append (C.depth + 1) (List.replicate C.varCount false) initMicroMem _ _
      h1.2.2.2.2 ⟨fun j => by rw [h1.2.1 j]; simp [initMicroMem],
        fun j => by
          simp only [execMicroOp, MicroOp.workDir, Dir.toInt, add_zero]
          rw [h1.2.1 j]; simp [initMicroMem]⟩
  refine ⟨hfol, hsp_bridge (C.depth + 1) hsb, by dsimp only [T]; omega, fun x hx => ?_⟩
  rw [(hrun x).2]
  have h1 := execMicroProg_evalTreeOps x C.width (C.depth + 1) C.layers.reverse C.outputWire
    initMicroMem (by simpa [hx] using hrev_vl) hC.2.1 rfl (by simp [initMicroMem])
    (by simp [initMicroMem, LayeredCircuit.depth]) rfl rfl
  simp only [ops, compileTreeCircuit, execMicroProg_append, execMicroProg_cons, execMicroProg_nil,
    execMicroOp, microNextA, h1.2.1 0]
  simpa [initMicroMem, LayeredCircuit.eval] using h1.2.2.1

/-- **`NC¹ ⊆ L_oblivious/poly`:** Every language in `NC¹` is decided by an advice-assisted
oblivious Turing machine in simultaneous polynomial time and `O(log n)` work space. -/
theorem pipp79_NC1_subset_L_oblivious_adv {L : Word → Bool} (h : InNCk 1 L) :
    InL_oblivious_adv L := by
  obtain ⟨S, D, _, hD_deg, hSD⟩ := h
  have hD_log : IsLogBound D := (isLogBound_iff_isPolyLogDeg_one D).mpr hD_deg
  choose C hwf hvc _ hdp hev using hSD
  let T : ℕ → ℕ := fun n => 6 * (compileTreeCircuit (C n)).length
  let Sp : ℕ → ℕ := fun n => (C n).depth + 1
  have hT_poly : IsPoly T := by
    have h2D : IsPoly (fun n => 2 ^ D n) := two_pow_isLogBound_isPoly hD_log
    have hfac : IsPoly (fun n => 6 * ((2 * n + 8) * 2 ^ D n)) :=
      (IsPoly.const 6).mul ((((IsPoly.const 2).mul IsPoly.id).add (IsPoly.const 8)).mul h2D)
    refine hfac.of_le fun n => ?_
    have hstep := (layeredCircuit_depth_to_logspace (C n) (hwf n)).2.2.1
    rw [hvc n] at hstep
    have hpow : 2 ^ (C n).depth ≤ 2 ^ D n := Nat.pow_le_pow_right (by omega) (hdp n)
    calc T n ≤ 6 * ((2 * n + 8) * 2 ^ (C n).depth) := hstep
      _ ≤ 6 * ((2 * n + 8) * 2 ^ D n) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hpow)
  have hSp_log : IsLogBound Sp := by
    obtain ⟨c, hc⟩ := hD_log
    refine ⟨c + 1, fun n => ?_⟩
    have hl : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
    calc Sp n = (C n).depth + 1 := rfl
      _ ≤ D n + 1 := Nat.add_le_add_right (hdp n) 1
      _ ≤ c * log2Plus2 n + log2Plus2 n := Nat.add_le_add (hc n) hl
      _ = (c + 1) * log2Plus2 n := by ring
  refine ⟨T, Sp, hT_poly, hSp_log, 3, MicroState, Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, microTM, fun n => encodeMicroProg (compileTreeCircuit (C n)),
    fun n => microSchedule (compileTreeCircuit (C n)), fun n => ?_⟩
  obtain ⟨hfol, hsp, _, hacc⟩ := layeredCircuit_depth_to_logspace (C n) (hwf n)
  rw [hvc n] at hfol hacc
  exact ⟨hfol, hsp, fun x hx => (hacc x hx).trans (hev n x hx)⟩

/-- **`NC¹ ⊆ SC¹_oblivious/poly`:** Immediate corollary of `pipp79_NC1_subset_L_oblivious_adv`. -/
theorem pipp79_NC1_subset_SC1_oblivious_adv {L : Word → Bool} (h : InNCk 1 L) :
    InSCk_oblivious_adv 1 L :=
  inL_oblivious_adv_subset_inSC1 (pipp79_NC1_subset_L_oblivious_adv h)

end TreeUnwinding

/-! ## Section 3: Flagship Pippenger (1979) Simultaneous Class Equivalences -/

/-- Normalize a 0-layer circuit to width `1` without changing its semantics, depth, or size,
guaranteeing `width ≤ size + 1` for every well-formed circuit. -/
def normalizeEmptyCircuit (C : LayeredCircuit) : LayeredCircuit :=
  match C.layers with
  | [] => ⟨C.varCount, 1, [], 0⟩
  | _ :: _ => C

private theorem normalizeEmptyCircuit_spec (C : LayeredCircuit) (hC : C.WellFormed) :
    let C' := normalizeEmptyCircuit C
    C'.WellFormed ∧ C'.varCount = C.varCount ∧ C'.depth = C.depth ∧ C'.size = C.size ∧
    C'.width ≤ C.size + 1 ∧ ∀ x : Word, C'.eval x = C.eval x := by
  rcases C with ⟨n, W, ls, out⟩
  cases ls with
  | nil =>
      change (LayeredCircuit.mk n 1 [] 0).WellFormed ∧
        (LayeredCircuit.mk n 1 [] 0).varCount = n ∧
        (LayeredCircuit.mk n 1 [] 0).depth = (LayeredCircuit.mk n W [] out).depth ∧
        (LayeredCircuit.mk n 1 [] 0).size = (LayeredCircuit.mk n W [] out).size ∧
        (LayeredCircuit.mk n 1 [] 0).width ≤ (LayeredCircuit.mk n W [] out).size + 1 ∧
        ∀ x : Word, (LayeredCircuit.mk n 1 [] 0).eval x = (LayeredCircuit.mk n W [] out).eval x
      refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun _ hm => by simp at hm⟩, rfl,
        by simp [LayeredCircuit.depth],
        by simp [LayeredCircuit.size, LayeredCircuit.depth],
        by simp, fun x => ?_⟩
      simp [LayeredCircuit.eval, evalLayers, lookup, hC.2.1]
  | cons hd tl =>
      have hpos : 1 ≤ (LayeredCircuit.mk n W (hd :: tl) out).depth := by
        simp [LayeredCircuit.depth]
      have hw : W ≤ (LayeredCircuit.mk n W (hd :: tl) out).size := by
        unfold LayeredCircuit.size
        exact Nat.le_mul_of_pos_left W hpos
      exact ⟨hC, rfl, rfl, rfl, by dsimp [normalizeEmptyCircuit]; omega, fun _ => rfl⟩

/-- **Pippenger (1979) Forward Inclusion (`REV_TIME_oblivious_adv(polylog, poly) ⊆ NC`):**
Every language decided by an advice-assisted oblivious Turing machine in polylogarithmic reversals
and polynomial time lies in `NC`. -/
theorem pipp79_revTime_subset_NC {L : Word → Bool} (h : InRevTimePolyLogPoly_adv L) : InNC L := by
  obtain ⟨R, T, ⟨kR, cR, hR⟩, hT_poly, k, Q, Γ, hQ, hQd, hG, hGd, M, α, sched, hM⟩ := h
  have hlogT : IsLogBound (fun n => Nat.log 2 (T n + 2)) := hT_poly.log_isLogBound
  obtain ⟨cL, hL⟩ := hlogT
  let cD := revDepthConst k Q Γ
  let cS := revSizeConst k Q Γ
  let D_bd : ℕ → ℕ := fun n => cD * (R n + 1) * (Nat.log 2 (T n + 1) + 2)
  let S_bd : ℕ → ℕ := fun n => cS * (R n + 1) * (T n + 1) * (Nat.log 2 (T n + 1) + 2)
  have hD_pl : IsPolyLogDeg (kR + 1) D_bd := by
    refine ⟨cD * (cR + 1) * (cL + 2), fun n => ?_⟩
    have hl1 : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
    have hlpow : 1 ≤ (log2Plus2 n) ^ kR := Nat.one_le_pow kR _ hl1
    have hR1 : R n + 1 ≤ (cR + 1) * (log2Plus2 n) ^ kR := by
      have := hR n
      calc R n + 1 ≤ cR * (log2Plus2 n) ^ kR + 1 * (log2Plus2 n) ^ kR := by omega
        _ = (cR + 1) * (log2Plus2 n) ^ kR := by ring
    have hL2 : Nat.log 2 (T n + 1) + 2 ≤ (cL + 2) * log2Plus2 n := by
      have hm : Nat.log 2 (T n + 1) ≤ Nat.log 2 (T n + 2) := Nat.log_mono_right (by omega)
      have hLn : Nat.log 2 (T n + 2) ≤ cL * log2Plus2 n := hL n
      calc Nat.log 2 (T n + 1) + 2 ≤ cL * log2Plus2 n + 2 * log2Plus2 n := by omega
        _ = (cL + 2) * log2Plus2 n := by ring
    calc D_bd n = cD * ((R n + 1) * (Nat.log 2 (T n + 1) + 2)) := by dsimp [D_bd]; ring
      _ ≤ cD * (((cR + 1) * (log2Plus2 n) ^ kR) * ((cL + 2) * log2Plus2 n)) :=
          Nat.mul_le_mul_left cD (Nat.mul_le_mul hR1 hL2)
      _ = cD * (cR + 1) * (cL + 2) * (log2Plus2 n) ^ (kR + 1) := by rw [pow_succ]; ring
  have hS_poly : IsPoly S_bd := by
    have hR_poly : IsPoly (fun n => R n + 1) :=
      (IsPolyLog.to_isPoly ⟨kR, cR, hR⟩).add (IsPoly.const 1)
    have hT1_poly : IsPoly (fun n => T n + 1) := hT_poly.add (IsPoly.const 1)
    have hL_poly : IsPoly (fun n => Nat.log 2 (T n + 1) + 2) := by
      refine ((hT_poly.log_isLogBound.to_isPolyLog.to_isPoly).add (IsPoly.const 2)).of_le fun n => ?_
      have := Nat.log_mono_right (b := 2) (by omega : T n + 1 ≤ T n + 2); omega
    exact (((IsPoly.const cS).mul hR_poly).mul hT1_poly).mul hL_poly
  refine ⟨kR + 1, S_bd, D_bd, hS_poly, hD_pl, fun n => ?_⟩
  obtain ⟨hfol, hrev, hacc⟩ := hM n
  obtain ⟨C, hwf, hvc, hdp, hsz, hev⟩ :=
    obliviousRevTM_to_layeredCircuit_sizeDepth M n (T n) (R n) (α n) (sched n) hfol hrev
  exact ⟨C, hwf, hvc, hsz, hdp, fun x hx => (hev x hx).trans (hacc x hx)⟩

/-- Uniform specialization of `pipp79_revTime_subset_NC`: zero-advice oblivious
`REV_TIME(polylog, poly)` is contained in `NC`. -/
theorem pipp79_revTime_uniform_subset_NC {L : Word → Bool}
    (h : InRevTimePolyLogPoly_uniform L) : InNC L := by
  obtain ⟨R, T, hR, hT, hRT⟩ := h
  exact pipp79_revTime_subset_NC ⟨R, T, hR, hT, rev_time_oblivious_subset_adv hRT⟩

/-- **Pippenger (1979) Converse Inclusion (`NC ⊆ REV_TIME_oblivious_adv(polylog, poly)`):**
Every language in `NC` is decided by an advice-assisted oblivious Turing machine in simultaneous
polylogarithmic reversals and polynomial time. -/
theorem pipp79_NC_subset_revTime_adv {L : Word → Bool} (h : InNC L) :
    InRevTimePolyLogPoly_adv L := by
  obtain ⟨k, S, D, hS_poly, hD_deg, hSD⟩ := h
  choose C0 hwf0 hvc0 hsz0 hdp0 hev0 using hSD
  let C : ℕ → LayeredCircuit := fun n => normalizeEmptyCircuit (C0 n)
  let ops : ℕ → List MicroOp := fun n => compileRevCircuit (C n)
  let T_fn : ℕ → ℕ := fun n => 6 * (ops n).length
  let R_fn : ℕ → ℕ := fun n => 48 * D n * (Nat.log 2 (2 * (S n + 1) + 1) + 2) + 4
  have hlogW : IsLogBound (fun n => Nat.log 2 (2 * (S n + 1) + 1) + 2) := by
    have hpoly : IsPoly (fun n => 2 * (S n + 1) + 1) :=
      ((IsPoly.const 2).mul (hS_poly.add (IsPoly.const 1))).add (IsPoly.const 1)
    obtain ⟨c, hc⟩ := hpoly.log_isLogBound
    refine ⟨c + 2, fun n => ?_⟩
    have hm : Nat.log 2 (2 * (S n + 1) + 1) ≤ Nat.log 2 (2 * (S n + 1) + 1 + 2) :=
      Nat.log_mono_right (by omega)
    have hl : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
    have hcn : Nat.log 2 (2 * (S n + 1) + 1 + 2) ≤ c * log2Plus2 n := hc n
    calc Nat.log 2 (2 * (S n + 1) + 1) + 2
        ≤ c * log2Plus2 n + 2 * log2Plus2 n := by omega
      _ = (c + 2) * log2Plus2 n := by ring
  have hR_pl : IsPolyLog R_fn :=
    IsPolyLog.add
      (IsPolyLog.mul (IsPolyLog.mul ⟨0, IsPolyLogDeg.const 48⟩ ⟨k, hD_deg⟩) hlogW.to_isPolyLog)
      ⟨0, IsPolyLogDeg.const 4⟩
  have hT_poly : IsPoly T_fn := by
    have hD_poly : IsPoly D := IsPolyLog.to_isPoly ⟨k, hD_deg⟩
    have hlog_poly : IsPoly (fun n => Nat.log 2 (2 * (S n + 1) + 1) + 2) :=
      hlogW.to_isPolyLog.to_isPoly
    have hbound : IsPoly (fun n =>
        6 * (9 * D n * n + (24 * (Nat.log 2 (2 * (S n + 1) + 1) + 2) + 39) * S n +
          (S n + 1) + 1)) :=
      (IsPoly.const 6).mul
        ((((((IsPoly.const 9).mul hD_poly).mul IsPoly.id).add
          ((((IsPoly.const 24).mul hlog_poly).add (IsPoly.const 39)).mul hS_poly)).add
          (hS_poly.add (IsPoly.const 1))).add (IsPoly.const 1))
    refine hbound.of_le fun n => ?_
    obtain ⟨hwf, hvc, hdp, hsz, hwd, _⟩ := normalizeEmptyCircuit_spec (C0 n) (hwf0 n)
    have hstep := (layeredCircuit_to_oblivious_revTime (C n) hwf).2.2.1
    rw [hvc, hvc0 n, hdp, hsz] at hstep
    have hwn : (C n).width ≤ S n + 1 := by dsimp only [C]; have := hsz0 n; omega
    have hlog_le : Nat.log 2 (2 * (C n).width + 1) + 1 ≤ Nat.log 2 (2 * (S n + 1) + 1) + 2 := by
      have := Nat.log_mono_right (b := 2) (by omega : 2 * (C n).width + 1 ≤ 2 * (S n + 1) + 1)
      omega
    have h1 : 9 * (C0 n).depth * n ≤ 9 * D n * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 9 (hdp0 n))
    have h2 : (24 * (Nat.log 2 (2 * (C n).width + 1) + 1) + 39) * (C0 n).size ≤
        (24 * (Nat.log 2 (2 * (S n + 1) + 1) + 2) + 39) * S n :=
      Nat.mul_le_mul (by omega) (hsz0 n)
    calc T_fn n ≤ 6 * (9 * (C0 n).depth * n +
          (24 * (Nat.log 2 (2 * (C n).width + 1) + 1) + 39) * (C0 n).size + (C n).width + 1) := hstep
      _ ≤ 6 * (9 * D n * n + (24 * (Nat.log 2 (2 * (S n + 1) + 1) + 2) + 39) * S n +
          (S n + 1) + 1) := by omega
  refine ⟨R_fn, T_fn, hR_pl, hT_poly, 3, MicroState, Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, microTM, fun n => encodeMicroProg (ops n),
    fun n => microSchedule (ops n), fun n => ?_⟩
  obtain ⟨hwf, hvc, hdp, hsz, hwd, hevN⟩ := normalizeEmptyCircuit_spec (C0 n) (hwf0 n)
  obtain ⟨hfol, hrev, _, hacc⟩ := layeredCircuit_to_oblivious_revTime (C n) hwf
  rw [hvc, hvc0 n] at hfol hacc
  have hwn : (C n).width ≤ S n + 1 := by dsimp only [C]; have := hsz0 n; omega
  have hrev_bd : (microSchedule (ops n)).totalReversals (T_fn n) ≤ R_fn n := by
    have hlog_le : Nat.log 2 (2 * (C n).width + 1) + 2 ≤ Nat.log 2 (2 * (S n + 1) + 1) + 2 := by
      have := Nat.log_mono_right (b := 2) (by omega : 2 * (C n).width + 1 ≤ 2 * (S n + 1) + 1)
      omega
    have hmul : 48 * (C n).depth * (Nat.log 2 (2 * (C n).width + 1) + 2) ≤
        48 * D n * (Nat.log 2 (2 * (S n + 1) + 1) + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 48 (by rw [hdp]; exact hdp0 n)) hlog_le
    dsimp only [R_fn, T_fn, ops]; omega
  exact ⟨hfol, hrev_bd, fun x hx => (hacc x hx).trans ((hevN x).trans (hev0 n x hx))⟩

/-- **Pippenger (1979) Flagship Theorem 1 (`NC = REV_TIME_oblivious_adv(polylog, poly)`):**
A Boolean language lies in `NC` (simultaneous polynomial circuit size and polylogarithmic depth)
if and only if it is decided by an advice-assisted oblivious Turing machine in simultaneous
polylogarithmic head reversals and polynomial time. -/
theorem pipp79_NC_eq_revTime (L : Word → Bool) :
    InNC L ↔ InRevTimePolyLogPoly_adv L :=
  ⟨pipp79_NC_subset_revTime_adv, pipp79_revTime_subset_NC⟩

/-- **Pippenger (1979) Forward Width Inclusion (`SC_oblivious_adv ⊆ SIZE_WIDTH(poly, polylog)`):**
Every language decided by an advice-assisted oblivious Turing machine in simultaneous polynomial
time and polylogarithmic work space has layered circuits of simultaneous polynomial size and
polylogarithmic width. -/
theorem pipp79_tispOblivious_subset_sizeWidth {L : Word → Bool} (h : InSC_oblivious_adv L) :
    InSizeWidthPolyPolyLog L := by
  obtain ⟨T, S, hT_poly, hS_pl, k, Q, Γ, hQ, hQd, hG, hGd, M, α, sched, hM⟩ := h
  let cW := tmWidthConst k Q Γ
  let cD := tmStepDepthConst k Q Γ
  let W_bd : ℕ → ℕ := fun n => cW * (S n + 1)
  let Sz_bd : ℕ → ℕ := fun n => cW * cD * (T n + 1) * (S n + 1)
  have hW_pl : IsPolyLog W_bd :=
    IsPolyLog.mul ⟨0, IsPolyLogDeg.const cW⟩ (hS_pl.add ⟨0, IsPolyLogDeg.const 1⟩)
  have hSz_poly : IsPoly Sz_bd :=
    (((IsPoly.const (cW * cD)).mul (hT_poly.add (IsPoly.const 1))).mul
      (hS_pl.to_isPoly.add (IsPoly.const 1)))
  refine ⟨Sz_bd, W_bd, hSz_poly, hW_pl, fun n => ?_⟩
  obtain ⟨hfol, hsp, hacc⟩ := hM n
  obtain ⟨C, hwf, hvc, hwd, _, hsz, hev⟩ :=
    obliviousTM_to_layeredCircuit_sizeWidth M n (T n) (S n) (α n) (sched n) hfol hsp
  exact ⟨C, hwf, hvc, hsz, hwd, fun x hx => (hev x hx).trans (hacc x hx)⟩

/-- **Pippenger (1979) Converse Width Inclusion (`SIZE_WIDTH(poly, polylog) ⊆ SC_oblivious_adv`):**
Every language decided by layered circuits of simultaneous polynomial size and polylogarithmic
width is decided by an advice-assisted oblivious Turing machine in simultaneous polynomial time
and polylogarithmic work space. -/
theorem pipp79_sizeWidth_subset_tispOblivious {L : Word → Bool}
    (h : InSizeWidthPolyPolyLog L) : InSC_oblivious_adv L := by
  obtain ⟨S, W, hS_poly, hW_pl, hSW⟩ := h
  choose C hwf hvc hsz hwd hev using hSW
  let ops : ℕ → List MicroOp := fun n => compileWidthCircuit (C n)
  let T_fn : ℕ → ℕ := fun n => 6 * (ops n).length
  let Sp_fn : ℕ → ℕ := fun n => W n + 1
  have hSp_pl : IsPolyLog Sp_fn := hW_pl.add ⟨0, IsPolyLogDeg.const 1⟩
  have hT_poly : IsPoly T_fn := by
    have hW_poly : IsPoly W := hW_pl.to_isPoly
    have hbound : IsPoly (fun n => 6 * ((4 * (n + W n) + 12) * S n + W n + 1)) :=
      (IsPoly.const 6).mul
        ((((((IsPoly.const 4).mul (IsPoly.id.add hW_poly)).add (IsPoly.const 12)).mul hS_poly).add
          hW_poly).add (IsPoly.const 1))
    refine hbound.of_le fun n => ?_
    have hstep := (layeredCircuit_to_oblivious_tisp (C n) (hwf n)).2.2.1
    rw [hvc n] at hstep
    have h1 : (4 * (n + (C n).width) + 12) * (C n).size ≤ (4 * (n + W n) + 12) * S n :=
      Nat.mul_le_mul (by have := hwd n; omega) (hsz n)
    have h2 := hwd n
    calc T_fn n ≤ 6 * ((4 * (n + (C n).width) + 12) * (C n).size + (C n).width + 1) := hstep
      _ ≤ 6 * ((4 * (n + W n) + 12) * S n + W n + 1) := by omega
  refine ⟨T_fn, Sp_fn, hT_poly, hSp_pl, 3, MicroState, Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, microTM, fun n => encodeMicroProg (ops n),
    fun n => microSchedule (ops n), fun n => ?_⟩
  obtain ⟨hfol, hsp, _, hacc⟩ := layeredCircuit_to_oblivious_tisp (C n) (hwf n)
  rw [hvc n] at hfol hacc
  have hsp' : (microSchedule (ops n)).SpaceBounded (T_fn n) (Sp_fn n) := by
    intro t ht j
    obtain ⟨h0, h1⟩ := hsp t ht j
    have h2 := hwd n
    exact ⟨h0, by dsimp only [Sp_fn, ops]; omega⟩
  exact ⟨hfol, hsp', fun x hx => (hacc x hx).trans (hev n x hx)⟩

/-- **Pippenger (1979) Flagship Theorem 2 (`SIZE_WIDTH(poly, polylog) = SC_oblivious_adv`):**
Simultaneous polynomial circuit size and polylogarithmic width coincides exactly with
advice-assisted oblivious simultaneous polynomial time and polylogarithmic space. -/
theorem pipp79_sizeWidth_eq_tispOblivious (L : Word → Bool) :
    InSizeWidthPolyPolyLog L ↔ InSC_oblivious_adv L :=
  ⟨pipp79_sizeWidth_subset_tispOblivious, pipp79_tispOblivious_subset_sizeWidth⟩

/-- **Unified Pippenger (1979) Simultaneous Complexity Hierarchy:** Packages the structural
inclusions connecting `L`, `SC¹`, `SC`, `P`, `NC¹`, `NC`, `SIZE_WIDTH(poly, polylog)`, and
`REV_TIME(polylog, poly)`. -/
theorem pipp79_simultaneous_hierarchy (L : Word → Bool) :
    (InL L → InSCk 1 L) ∧
    (InSCk 1 L → InSC L) ∧
    (InSC L → InP_TM L) ∧
    (InNCk 1 L → InL_oblivious_adv L) ∧
    (InL_oblivious_adv L → InSC_oblivious_adv L) ∧
    (InNC L ↔ InRevTimePolyLogPoly_adv L) ∧
    (InSizeWidthPolyPolyLog L ↔ InSC_oblivious_adv L) ∧
    (InNC L → InPCircuit L) ∧
    (InSizeWidthPolyPolyLog L → InPCircuit L) :=
  ⟨inL_subset_inSC1,
   inSCk_subset_inSC,
   inSC_subset_inP_TM,
   pipp79_NC1_subset_L_oblivious_adv,
   fun h => inSCk_oblivious_adv_subset_inSC (inL_oblivious_adv_subset_inSC1 h),
   pipp79_NC_eq_revTime L,
   pipp79_sizeWidth_eq_tispOblivious L,
   inNC_subset_inPCircuit,
   inSizeWidthPolyPolyLog_subset_inPCircuit⟩

/-! ## Section 4: Strict Simultaneous Separation and Sharpness Witnesses -/

section SharpnessWitnesses

/-- The Boolean parity language `PARITY(x) = x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{n-1}`. -/
def parityFn (x : Word) : Bool := x.foldl xor false

private theorem parityFn_append (x y : Word) :
    parityFn (x ++ y) = xor (parityFn x) (parityFn y) := by
  have hgen : ∀ (l : Word) (acc : Bool), l.foldl xor acc = xor acc (l.foldl xor false) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
        intro acc
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor acc b), ih b, Bool.xor_assoc]
  unfold parityFn
  rw [List.foldl_append, hgen y (x.foldl xor false)]

private theorem parityFn_replicate_false (n : ℕ) :
    parityFn (List.replicate n false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have : List.replicate (n + 1) false = false :: List.replicate n false := rfl
      rw [this]; unfold parityFn; simpa [parityFn] using ih

private theorem parityFn_set_true (n i : ℕ) (hi : i < n) :
    parityFn ((List.replicate n false).set i true) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero =>
          have h1 : (List.replicate (n + 1) false).set 0 true = [true] ++ List.replicate n false := rfl
          rw [h1, parityFn_append, parityFn_replicate_false]
          rfl
      | succ i' =>
          have h1 : (List.replicate (n + 1) false).set (i' + 1) true =
              [false] ++ (List.replicate n false).set i' true := rfl
          rw [h1, parityFn_append, ih i' (by omega)]
          rfl

/-- Balanced binary-tree XOR over `2^k` consecutive indices starting at `start`. -/
def xorSlice (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => f start
  | k + 1 => xor (xorSlice f start k) (xorSlice f (start + 2 ^ k) k)

private theorem xorSlice_pair (f : ℕ → Bool) (k : ℕ) :
    ∀ start, xorSlice (fun i => xor (f (2 * i)) (f (2 * i + 1))) start k =
      xorSlice f (2 * start) (k + 1) := by
  induction k with
  | zero => intro start; simp [xorSlice]
  | succ k ih =>
      intro start
      simp only [xorSlice, ih start, ih (start + 2 ^ k)]
      have hidx : 2 * (start + 2 ^ k) = 2 * start + 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hidx]

private theorem xorSlice_eq_foldl (f : ℕ → Bool) (k : ℕ) :
    ∀ start, xorSlice f start k =
      (List.range (2 ^ k)).foldl (fun acc j => xor acc (f (start + j))) false := by
  induction k with
  | zero => intro start; simp [xorSlice, List.range_one]
  | succ k ih =>
      intro start
      have hrange : List.range (2 ^ (k + 1)) =
          List.range (2 ^ k) ++ (List.range (2 ^ k)).map (fun j => 2 ^ k + j) := by
        rw [pow_succ, Nat.mul_two, List.range_add]
      have hgen : ∀ (l : List ℕ) (g : ℕ → Bool) (acc : Bool),
          l.foldl (fun a j => xor a (g j)) acc =
            xor acc (l.foldl (fun a j => xor a (g j)) false) := by
        intro l g; induction l with
        | nil => intro acc; simp
        | cons a rest ihr =>
            intro acc
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ihr (xor acc (g a)), ihr (g a), Bool.xor_assoc]
      rw [hrange, List.foldl_append, List.foldl_map, hgen]
      simp only [xorSlice, ih start, ih (start + 2 ^ k), Nat.add_assoc]

/-- Depth parameter `⌊log₂ n⌋ + 1` of the balanced binary XOR tree on `n` inputs. -/
def parityTreeDepth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Single binary-tree XOR reduction layer reducing `2^(k+1)` wires into `2^k` wires. -/
def parityReduceLayer (W k : ℕ) : List LayerGate :=
  mkLayer W (fun i => if i < 2 ^ k then .gate BinOp.xor (2 * i) (2 * i + 1) else .const false)

/-- Sequence of `d` reduction layers reducing `2^d` wires down to wire `0`. -/
def parityReduceLayers (W : ℕ) : ℕ → List (List LayerGate)
  | 0 => []
  | k + 1 => parityReduceLayer W k :: parityReduceLayers W k

/-- Explicit `NC¹` balanced binary XOR-tree circuit deciding `parityFn` on length `n`. -/
def parityTreeCircuit (n : ℕ) : LayeredCircuit :=
  let d := parityTreeDepth n
  let W := 2 ^ d
  let l0 := mkLayer W (fun i => if i < n then .input i else .const false)
  ⟨n, W, l0 :: parityReduceLayers W d, 0⟩

private theorem evalLayers_parityReduceLayers (x : Word) (W : ℕ) :
    ∀ (d : ℕ) (_ : 2 ^ d ≤ W) (prev : List Bool) (f : ℕ → Bool),
      (∀ i < 2 ^ d, lookup prev i = f i) →
      lookup (evalLayers x (parityReduceLayers W d) prev) 0 = xorSlice f 0 d
  | 0, _, prev, f, hf => by simpa [parityReduceLayers, evalLayers, xorSlice] using hf 0 (by omega)
  | k + 1, hdW, prev, f, hf => by
      simp only [parityReduceLayers, evalLayers]
      have hkW : 2 ^ k ≤ W := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hdW
      have hnext := evalLayers_parityReduceLayers x W k hkW (evalLayer x prev (parityReduceLayer W k))
        (fun i => xor (f (2 * i)) (f (2 * i + 1))) (fun i hi => by
          rw [parityReduceLayer, lookup_evalLayer_mkLayer x prev W _ i (by omega)]
          simp only [hi, ↓reduceIte, LayerGate.eval, BinOp.eval_xor]
          rw [hf (2 * i) (by rw [pow_succ]; omega), hf (2 * i + 1) (by rw [pow_succ]; omega)])
      rw [hnext, xorSlice_pair]

/-- **`PARITY ∈ NC¹`:** `parityTreeCircuit n` decides `parityFn` in depth `log₂(n + 2)` and
size `O(n log n)`. -/
theorem parityFn_in_NC1 : InNCk 1 parityFn := by
  let S : ℕ → ℕ := fun n => (n + 2) * (2 * n + 2)
  let D : ℕ → ℕ := fun n => 3 * log2Plus2 n
  have hS : IsPoly S := (IsPoly.id.add (IsPoly.const 2)).mul
    (((IsPoly.const 2).mul IsPoly.id).add (IsPoly.const 2))
  have hD : IsPolyLogDeg 1 D := ⟨3, fun n => by simp [D]⟩
  refine ⟨S, D, hS, hD, fun n => ?_⟩
  let C := parityTreeCircuit n
  let d := parityTreeDepth n
  let W := 2 ^ d
  have hWpos : 0 < W := Nat.two_pow_pos d
  have hnW : n < W := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hWle : W ≤ 2 * n + 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      dsimp only [W, d, parityTreeDepth]; rw [pow_succ]; omega
  have hd_le : d + 1 ≤ 3 * log2Plus2 n := by
    have hm : Nat.log 2 n ≤ log2Plus2 n := Nat.log_mono_right (by omega)
    have hl : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
    dsimp only [d, parityTreeDepth]; omega
  have hlen_red : ∀ k, (parityReduceLayers W k).length = k := by
    intro k; induction k with | zero => rfl | succ k ih => simp [parityReduceLayers, ih]
  have hval_red : ∀ k, 2 ^ k ≤ W → LayerValid n W (parityReduceLayers W k) := by
    intro k; induction k with
    | zero => intro _; exact layerValid_nil n W
    | succ k ih =>
        intro hkW
        have h1 : LayerValid n W [parityReduceLayer W k] :=
          layerValid_mkLayer n W _ fun i _ => by
            split_ifs with hi
            · simp only [LayerGate.Valid]; rw [pow_succ] at hkW; omega
            · trivial
        have h2 := ih (le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hkW)
        exact layerValid_append h1 h2
  have hwf : C.WellFormed := by
    have h0 : LayerValid n W [mkLayer W (fun i => if i < n then .input i else .const false)] :=
      layerValid_mkLayer n W _ fun i _ => by split_ifs with hi <;> simp [LayerGate.Valid, hi]
    have hall : LayerValid n W
        (mkLayer W (fun i => if i < n then .input i else .const false) :: parityReduceLayers W d) :=
      layerValid_append h0 (hval_red d le_rfl)
    exact ⟨hWpos, hWpos, hall⟩
  have hdp : C.depth ≤ D n := by
    have h1 : C.depth = d + 1 := by
      change (mkLayer W (fun i => if i < n then .input i else .const false) ::
        parityReduceLayers W d).length = d + 1
      rw [List.length_cons, hlen_red]
    rw [h1]; exact hd_le
  have hsz : C.size ≤ S n := by
    have hdp2 : C.depth ≤ n + 2 := by
      have hm : Nat.log 2 n ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · exact (Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self).le
      have h1 : C.depth = d + 1 := by
        change (mkLayer W (fun i => if i < n then .input i else .const false) ::
          parityReduceLayers W d).length = d + 1
        rw [List.length_cons, hlen_red]
      dsimp only [d, parityTreeDepth] at h1; omega
    exact Nat.mul_le_mul hdp2 hWle
  refine ⟨C, hwf, rfl, hsz, hdp, fun x hx => ?_⟩
  unfold LayeredCircuit.eval
  simp only [C, parityTreeCircuit, evalLayers]
  have hL0 : ∀ i < W, lookup (evalLayer x (List.replicate W false)
      (mkLayer W (fun i => if i < n then .input i else .const false))) i = lookup x i := by
    intro i hi
    rw [lookup_evalLayer_mkLayer x _ W _ i hi]
    split_ifs with hin
    · rfl
    · simp [LayerGate.eval, lookup, show ¬ i < x.length by omega]
  rw [evalLayers_parityReduceLayers x W d le_rfl _ (lookup x) hL0, xorSlice_eq_foldl]
  have hsplit : List.range W = List.range n ++ (List.range (W - n)).map (fun j => n + j) := by
    have h : n + (W - n) = W := by omega
    conv_lhs => rw [← h]
    exact List.range_add
  have hzero : ∀ (m : ℕ) (acc : Bool),
      ((List.range m).map (fun j => n + j)).foldl (fun a j => xor a (lookup x (0 + j))) acc = acc := by
    intro m; induction m with
    | zero => intro acc; simp
    | succ m ih =>
        intro acc
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, ih]
        simp [lookup, show ¬ n + m < x.length by omega]
  have hfold_x : ∀ (l : Word),
      (List.range l.length).foldl (fun a j => xor a (lookup l j)) false = parityFn l := by
    intro l
    have hmap : (List.range l.length).map (lookup l) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp [lookup, hi₂]
    unfold parityFn
    conv_rhs => rw [← hmap]
    rw [List.foldl_map]
  change (List.range W).foldl (fun a j => xor a (lookup x (0 + j))) false = parityFn x
  rw [hsplit, List.foldl_append, hzero (W - n)]
  simpa [hx] using hfold_x x

/-- Width-2 sequential XOR-chain circuit deciding `parityFn` on length `n` in depth `2 * n` and
constant width `2`. -/
def parityChainCircuit (n : ℕ) : LayeredCircuit :=
  let step : ℕ → List (List LayerGate) := fun i =>
    [[LayerGate.copy 0, .input i], [.gate BinOp.xor 0 1, .const false]]
  ⟨n, 2, (List.range n).flatMap step, 0⟩

/-- **`PARITY ∈ SIZE_WIDTH(4n, 2)`:** Explicit constant-width layered circuit for `parityFn`. -/
theorem parityFn_in_sizeWidth_const :
    SIZE_WIDTH (fun n => 4 * n) (fun _ => 2) parityFn := by
  intro n
  let step : ℕ → List (List LayerGate) := fun i =>
    [[LayerGate.copy 0, .input i], [.gate BinOp.xor 0 1, .const false]]
  refine ⟨parityChainCircuit n, ?_, rfl, ?_, le_rfl, fun x hx => ?_⟩
  · refine ⟨by simp [parityChainCircuit], by simp [parityChainCircuit], fun l hl => ?_⟩
    simp only [parityChainCircuit, List.mem_flatMap, List.mem_range] at hl
    obtain ⟨i, hi, hmem⟩ := hl
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · refine ⟨rfl, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [parityChainCircuit, LayerGate.copy, LayerGate.Valid, hi]
    · rcases List.mem_singleton.mp hmem' with rfl
      refine ⟨rfl, fun g hg => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [parityChainCircuit, LayerGate.Valid]
  · have hdp : (parityChainCircuit n).depth = 2 * n := by
      have h := list_flatMap_length_const (List.range n) step 2 (fun _ _ => rfl)
      change ((List.range n).flatMap step).length = 2 * n
      rw [h, List.length_range]; ring
    unfold LayeredCircuit.size; rw [hdp]; change 2 * n * 2 ≤ 4 * n; omega
  · have haux : ∀ k ≤ n,
        lookup (evalLayers x ((List.range k).flatMap step) [false, false]) 0 =
          (List.range k).foldl (fun a j => xor a (lookup x j)) false := by
      intro k; induction k with
      | zero => intro _; simp [evalLayers, lookup]
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalLayers_append,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
          simp [step, evalLayers, evalLayer, lookup, LayerGate.eval, LayerGate.copy, BinOp.eval_xor]
    have hmap : (List.range x.length).map (lookup x) = x := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp [lookup, hi₂]
    unfold LayeredCircuit.eval parityChainCircuit parityFn
    have h0 := haux n le_rfl
    change lookup (evalLayers x ((List.range n).flatMap step) [false, false]) 0 = x.foldl xor false
    rw [h0, ← hx, ← List.foldl_map, hmap]

/-- **`PARITY ∈ SIZE_WIDTH(poly, polylog)`:** Immediate consequence of `parityFn_in_sizeWidth_const`. -/
theorem parityFn_in_SizeWidthPolyPolyLog : InSizeWidthPolyPolyLog parityFn :=
  ⟨fun n => 4 * n, fun _ => 2, (IsPoly.const 4).mul IsPoly.id, ⟨0, IsPolyLogDeg.const 2⟩,
    parityFn_in_sizeWidth_const⟩

/-- Zero-reversal, constant-space, zero-advice oblivious `SimTM` deciding `parityFn` in `n` steps. -/
def parityTM : SimTM 1 Bool Bool where
  start := false
  blank := false
  accept := id
  δ q inSym _ _ :=
    match inSym with
    | some b => (xor q b, .R, .S, fun _ => false, fun _ => .S)
    | none => (q, .R, .S, fun _ => false, fun _ => .S)

/-- Oblivious schedule for `parityTM`: input head scans strictly rightward, all other heads stay. -/
def paritySchedule : ObliviousSchedule 1 where
  inDir _ := .R
  advDir _ := .S
  workDir _ _ := .S

private theorem parityTM_spec (n : ℕ) :
    parityTM.FollowsSchedule n [] n paritySchedule ∧
    paritySchedule.SpaceBounded n 1 ∧
    paritySchedule.totalReversals n = 0 ∧
    ∀ x : Word, x.length = n → parityTM.accepts x [] n = parityFn x := by
  have hrun : ∀ (x : Word) (t : ℕ), t ≤ x.length →
      (parityTM.run x [] t).inHead = (t : ℤ) ∧
      (parityTM.run x [] t).advHead = 0 ∧
      (∀ j : Fin 1, (parityTM.run x [] t).workHead j = 0) ∧
      (parityTM.run x [] t).state = (List.range t).foldl (fun a j => xor a (lookup x j)) false := by
    intro x t; induction t with
    | zero => intro _; simp [SimTM.run, SimTM.initCfg, parityTM]
    | succ t ih =>
        intro ht
        obtain ⟨hin, hadv, hwh, hst⟩ := ih (by omega)
        have hread : readROTape x (t : ℤ) = some (lookup x t) := by
          simp [readROTape, show t < x.length by omega, lookup]
        have hstep : parityTM.run x [] (t + 1) =
            { state := xor (parityTM.run x [] t).state (lookup x t)
              inHead := (t : ℤ) + 1
              advHead := 0
              workTape := fun j => Function.update ((parityTM.run x [] t).workTape j) 0 false
              workHead := fun _ => 0 } := by
          change parityTM.step x [] (parityTM.run x [] t) = _
          unfold SimTM.step
          rw [hin, hread, hadv]
          have hδ : parityTM.δ (parityTM.run x [] t).state (some (lookup x t)) (readROTape [] 0)
              (SimTM.scannedWork (parityTM.run x [] t)) =
              (xor (parityTM.run x [] t).state (lookup x t), .R, .S, fun _ => false, fun _ => .S) :=
            rfl
          rw [hδ]
          dsimp only
          congr 1
          · funext j; rw [hwh j]
          · funext j; rw [hwh j]; simp [Dir.toInt]
        rw [hstep]
        refine ⟨by push_cast; ring, rfl, fun _ => rfl, ?_⟩
        simp [List.range_succ, hst]
  have hfol : parityTM.FollowsSchedule n [] n paritySchedule := by
    intro x _ t _
    refine ⟨?_, ?_, fun j => ?_⟩
    · unfold SimTM.inDirAt paritySchedule; dsimp only [parityTM]; split <;> rfl
    · unfold SimTM.advDirAt paritySchedule; dsimp only [parityTM]; split <;> rfl
    · unfold SimTM.workDirAt paritySchedule; dsimp only [parityTM]; split <;> rfl
  have hsp : paritySchedule.SpaceBounded n 1 := by
    intro t _ j
    have hpos : ∀ m, ObliviousSchedule.posOf (fun _ => Dir.S) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [ObliviousSchedule.posOf, Dir.toInt, ihm]
    change 0 ≤ ObliviousSchedule.posOf (fun _ => Dir.S) t ∧
      ObliviousSchedule.posOf (fun _ => Dir.S) t < (1 : ℤ)
    rw [hpos t]; omega
  have hrev : paritySchedule.totalReversals n = 0 := by
    have hR : countDirReversals (List.replicate n Dir.R) = 0 :=
      countDirReversalsAux_nonNeg _ (fun d hd => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; exact Or.inr rfl) none (Or.inl rfl)
    have hS : countDirReversals (List.replicate n Dir.S) = 0 :=
      countDirReversalsAux_nonNeg _ (fun d hd => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; exact Or.inl rfl) none (Or.inl rfl)
    simp [ObliviousSchedule.totalReversals, paritySchedule, hR, hS]
  refine ⟨hfol, hsp, hrev, fun x hx => ?_⟩
  have hmap : (List.range x.length).map (lookup x) = x := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp [lookup, hi₂]
  unfold SimTM.accepts parityFn
  change (parityTM.run x [] n).state = x.foldl xor false
  rw [(hrun x n (by omega)).2.2.2, ← hx, ← List.foldl_map, hmap]

/-- **`PARITY ∈ L ∩ SC¹ ∩ REV_TIME_oblivious(0, n)` (uniform, zero advice).** -/
theorem parityFn_in_uniform_L_SC1_RevTime0 :
    InL parityFn ∧ InSCk 1 parityFn ∧ REV_TIME_oblivious (fun _ => 0) id parityFn ∧
    InRevTimePolyLogPoly_uniform parityFn := by
  have htisp_ob : TISP_oblivious id (fun _ => 1) parityFn :=
    ⟨1, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, parityTM,
      fun _ => paritySchedule, fun n =>
        let h := parityTM_spec n; ⟨h.1, h.2.1, h.2.2.2⟩⟩
  have hL : InL parityFn :=
    ⟨id, fun _ => 1, IsPoly.id, ⟨1, fun n => by simpa using one_le_log2Plus2 n⟩,
      tisp_oblivious_subset_tisp htisp_ob⟩
  have hrev0 : REV_TIME_oblivious (fun _ => 0) id parityFn :=
    ⟨1, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, parityTM,
      fun _ => paritySchedule, fun n =>
        let h := parityTM_spec n; ⟨h.1, by simp [h.2.2.1], h.2.2.2⟩⟩
  exact ⟨hL, inL_subset_inSC1 hL, hrev0, ⟨fun _ => 0, id, ⟨0, IsPolyLogDeg.const 0⟩, IsPoly.id, hrev0⟩⟩

/-- Input variable indices directly read by a single `LayerGate`. -/
def usedInputsGate : LayerGate → Finset ℕ
  | .input idx => {idx}
  | _ => ∅

/-- Input variable indices directly read by a layer of gates. -/
def usedInputsLayer : List LayerGate → Finset ℕ
  | [] => ∅
  | g :: gs => usedInputsGate g ∪ usedInputsLayer gs

/-- Input variable indices directly read anywhere in a list of layers. -/
def usedInputsLayers : List (List LayerGate) → Finset ℕ
  | [] => ∅
  | l :: ls => usedInputsLayer l ∪ usedInputsLayers ls

private theorem card_usedInputsLayer_le :
    ∀ l : List LayerGate, (usedInputsLayer l).card ≤ l.length
  | [] => by simp [usedInputsLayer]
  | g :: gs => by
      have hg : (usedInputsGate g).card ≤ 1 := by cases g <;> simp [usedInputsGate]
      have hih := card_usedInputsLayer_le gs
      calc (usedInputsGate g ∪ usedInputsLayer gs).card
          ≤ (usedInputsGate g).card + (usedInputsLayer gs).card := Finset.card_union_le _ _
        _ ≤ 1 + gs.length := Nat.add_le_add hg hih
        _ = (g :: gs).length := by simp; omega

private theorem card_usedInputsLayers_le (W : ℕ) :
    ∀ ls : List (List LayerGate), (∀ l ∈ ls, l.length = W) →
      (usedInputsLayers ls).card ≤ ls.length * W
  | [], _ => by simp [usedInputsLayers]
  | l :: ls, hlen => by
      have hl : l.length = W := hlen l (List.mem_cons_self ..)
      have h1 := card_usedInputsLayer_le l
      have h2 := card_usedInputsLayers_le W ls (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl'))
      calc (usedInputsLayer l ∪ usedInputsLayers ls).card
          ≤ (usedInputsLayer l).card + (usedInputsLayers ls).card := Finset.card_union_le _ _
        _ ≤ W + ls.length * W := by omega
        _ = (l :: ls).length * W := by simp; ring

private theorem evalLayers_congr_usedInputs (x y : Word) :
    ∀ (ls : List (List LayerGate)) (prev : List Bool),
      (∀ idx ∈ usedInputsLayers ls, lookup x idx = lookup y idx) →
      evalLayers x ls prev = evalLayers y ls prev
  | [], prev, _ => rfl
  | l :: ls, prev, hagree => by
      have hlayer : evalLayer x prev l = evalLayer y prev l := by
        unfold evalLayer
        have hmap : ∀ (gs : List LayerGate),
            (∀ idx ∈ usedInputsLayer gs, lookup x idx = lookup y idx) →
            gs.map (LayerGate.eval x prev) = gs.map (LayerGate.eval y prev) := by
          intro gs; induction gs with
          | nil => intro _; rfl
          | cons g rest ih =>
              intro hg
              simp only [List.map_cons]
              congr 1
              · cases g with
                | const _ => rfl
                | input idx =>
                    exact hg idx (Finset.mem_union_left _ (by simp [usedInputsGate]))
                | gate _ _ _ => rfl
              · exact ih fun idx hidx => hg idx (Finset.mem_union_right _ hidx)
        exact hmap l fun idx hidx => hagree idx (Finset.mem_union_left _ hidx)
      simp only [evalLayers, hlayer]
      exact evalLayers_congr_usedInputs x y ls _ fun idx hidx =>
        hagree idx (Finset.mem_union_right _ hidx)

/-- **Strict Simultaneous Depth–Width Lower Bound (`D · W ≥ n` for `PARITY`):**
Every well-formed layered circuit deciding `parityFn` on length-`n` inputs must satisfy
`n ≤ C.depth * C.width`. Consequently, `O(log n)` depth (`parityTreeCircuit`) and `O(1)` width
(`parityChainCircuit`) are each individually achievable for `parityFn` yet impossible to achieve
simultaneously! -/
theorem parity_not_simultaneous_small_depth_width (n : ℕ) (C : LayeredCircuit)
    (hC : C.WellFormed) (_hvc : C.varCount = n)
    (hcomp : ∀ x : Word, x.length = n → C.eval x = parityFn x) :
    n ≤ C.depth * C.width := by
  by_contra hlt
  push Not at hlt
  have hcard : (usedInputsLayers C.layers).card < (Finset.range n).card := by
    have hle := card_usedInputsLayers_le C.width C.layers (fun l hl => (hC.2.2 l hl).1)
    rw [Finset.card_range]
    unfold LayeredCircuit.depth at hlt
    omega
  obtain ⟨i₀, hi₀_range, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hi₀ : i₀ < n := Finset.mem_range.mp hi₀_range
  let x := List.replicate n false
  let y := x.set i₀ true
  have hxlen : x.length = n := by simp [x]
  have hylen : y.length = n := by simp [y, x]
  have hagree : ∀ idx ∈ usedInputsLayers C.layers, lookup x idx = lookup y idx := by
    intro idx hidx
    have hne : idx ≠ i₀ := fun heq => hi₀_not (heq ▸ hidx)
    simp only [lookup, y]
    by_cases hlt' : idx < n
    · simp [x, hlt', List.getElem_set_ne (Ne.symm hne)]
    · simp [x, hlt']
  have hev_eq : C.eval x = C.eval y := by
    unfold LayeredCircuit.eval
    rw [evalLayers_congr_usedInputs x y C.layers (List.replicate C.width false) hagree]
  have hpx : C.eval x = false := (hcomp x hxlen).trans (parityFn_replicate_false n)
  have hpy : C.eval y = true := (hcomp y hylen).trans (parityFn_set_true n i₀ hi₀)
  rw [hpx, hpy] at hev_eq
  exact Bool.noConfusion hev_eq

/-- **Exact `R = 0` (Single Monotone Phase) Parallel-Prefix Compilation Witness:**
Instantiating Pippenger's monotone-phase compiler (`obliviousRevTM_to_layeredCircuit_sizeDepth`)
directly on the zero-reversal `parityTM` yields an explicit layered circuit deciding `parityFn`
on length `n` in depth `O(log n)` and size `O(n log n)`. -/
theorem parity_single_phase_prefix_witness (n : ℕ) :
    ∃ C : LayeredCircuit,
      C.WellFormed ∧ C.varCount = n ∧
      C.depth ≤ revDepthConst 1 Bool Bool * (Nat.log 2 (n + 1) + 2) ∧
      C.size ≤ revSizeConst 1 Bool Bool * (n + 1) * (Nat.log 2 (n + 1) + 2) ∧
      ∀ x : Word, x.length = n → C.eval x = parityFn x := by
  have hspec := parityTM_spec n
  obtain ⟨C, hwf, hvc, hdp, hsz, hev⟩ :=
    obliviousRevTM_to_layeredCircuit_sizeDepth parityTM n n 0 [] paritySchedule hspec.1
      (by omega)
  refine ⟨C, hwf, hvc, by simpa using hdp, by simpa using hsz,
    fun x hx => (hev x hx).trans (hspec.2.2.2 x hx)⟩

/-- **Combined Simultaneous Sharpness Package for `PARITY`:**
Unites `PARITY ∈ NC¹`, `PARITY ∈ SIZE_WIDTH(4n, 2)`, `PARITY ∈ L ∩ SC¹ ∩ REV_TIME(0, n)`,
the strict simultaneous depth–width lower bound `D · W ≥ n`, and the `R = 0` monotone-phase
parallel-prefix compilation witness. -/
theorem parity_simultaneous_tradeoff_witness :
    InNCk 1 parityFn ∧
    SIZE_WIDTH (fun n => 4 * n) (fun _ => 2) parityFn ∧
    InL parityFn ∧
    InSCk 1 parityFn ∧
    REV_TIME_oblivious (fun _ => 0) id parityFn ∧
    (∀ (n : ℕ) (C : LayeredCircuit), C.WellFormed → C.varCount = n →
      (∀ x : Word, x.length = n → C.eval x = parityFn x) → n ≤ C.depth * C.width) ∧
    (∀ n : ℕ, ∃ C : LayeredCircuit,
      C.WellFormed ∧ C.varCount = n ∧
      C.depth ≤ revDepthConst 1 Bool Bool * (Nat.log 2 (n + 1) + 2) ∧
      C.size ≤ revSizeConst 1 Bool Bool * (n + 1) * (Nat.log 2 (n + 1) + 2) ∧
      ∀ x : Word, x.length = n → C.eval x = parityFn x) :=
  ⟨parityFn_in_NC1, parityFn_in_sizeWidth_const,
   parityFn_in_uniform_L_SC1_RevTime0.1, parityFn_in_uniform_L_SC1_RevTime0.2.1,
   parityFn_in_uniform_L_SC1_RevTime0.2.2.1,
   parity_not_simultaneous_small_depth_width,
   parity_single_phase_prefix_witness⟩

end SharpnessWitnesses

end PNP.Pipp79
