import PNP.ViPHKPTDeltaAdvice

/-!
# Karp–Lipton-Style Collapse `Π^p_{i+1} ⊆ Σ^p_{i+1}` from KPT Batch Protocols

Assume that for every valid batch layout with a `Π^B_{i-1}` kernel (`i ≥ 2`) there is a KPT
protocol winning bare-word batch truth (which follows from `V^i ⊢ BatchTruth`). Then every
`Π^p_{i+1}` language lies in `Σ^p_{i+1}`:

`x ∈ L ⟺ ∃ α. Complete(α) ∧ ∀ w ≤ b(|x|). covAll(⟨⟨x, w⟩, α⟩)`,

where the advice `α` lists covering contexts for all relevant lengths, `covAll` is the
`Δ^p_i` coverage test of `ViPHKPTDeltaAdvice` (sound for *every* advice word), and `Complete(α)`
(a `Π^p_i` condition) asserts that every member of every relevant length is covered.

## Sections
1. Padded advice lists.
2. Unary length arithmetic and length bounds for covering advice.
3. The advice languages and their complexity.
4. Semantics of the advice language and the collapse theorem `piP_succ_subset_sigmaP_succ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

namespace KarpLipton

open DeltaAdvice

/-! ## Section 1: Padded Advice Lists -/

/-- Unfolding a packed list followed by padding. -/
theorem packWords_append (c : List Bool) (cs : List (List Bool)) (q : List Bool) :
    packWords (c :: cs) ++ q = pairWord c (packWords cs ++ q) := by
  simp [packWords, pairWord, List.append_assoc]

/-- Slot lookup in a padded packed list. -/
theorem getSlot_packWords_append : ∀ (cs : List (List Bool)) (q : List Bool) (t : Nat)
    (ht : t < cs.length), getSlot t (packWords cs ++ q) = cs[t]
  | [], _, _, ht => absurd ht (by simp)
  | c :: cs, q, 0, _ => by
      rw [packWords_append c cs q]
      simp [getSlot]
  | c :: cs, q, t + 1, ht => by
      rw [packWords_append c cs q]
      simp only [getSlot, sndWord_pairWord, List.getElem_cons_succ]
      exact getSlot_packWords_append cs q t (by simpa using ht)

/-- A packed list is at least as long as the number of its entries. -/
theorem length_le_packWords' : ∀ cs : List (List Bool), cs.length ≤ (packWords cs).length
  | [] => le_refl _
  | c :: cs => by
      have := length_le_packWords' cs
      simp only [packWords, pairWord_length, List.length_cons]
      omega

/-- Completeness of coverage for padded advice lists. -/
theorem covAll_complete_pad (B : BatchLayout) {lvl r : Nat} (P : SOKPTProtocol lvl r)
    (cs : List (List Bool)) (q x c : List Bool) (hc : c ∈ cs) (h : covCtx B P (pairWord x c) = true) :
    covAll B P (pairWord x (packWords cs ++ q)) = true := by
  unfold covAll
  rw [List.any_eq_true]
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨t, List.mem_range.mpr ?_, ?_⟩
  · simp only [sndWord_pairWord, List.length_append]
    have := length_le_packWords' cs
    omega
  · simp only [fstWord_pairWord, sndWord_pairWord, getSlot_packWords_append cs q t ht]
    exact h

/-! ## Section 2: Unary Length Arithmetic and Advice Length Bounds -/

/-- `g` is computable in unary: `u ↦ 1^{g u}` is a `CorePolyTimeFn`. -/
def UL (g : List Bool → Nat) : Prop := CorePolyTimeFn (fun u => List.replicate (g u) true)

/-- Pointwise congruence for unary length functions. -/
theorem ul_congr {g g' : List Bool → Nat} (hg : UL g) (h : ∀ u, g u = g' u) : UL g' :=
  CorePolyTimeFn.of_eq hg fun u => by rw [h u]

/-- Constant lengths are unary computable. -/
theorem ul_const (c : Nat) : UL (fun _ => c) := core_const _

/-- Lengths of `CorePolyTimeFn` outputs are unary computable. -/
theorem ul_len {f : List Bool → List Bool} (hf : CorePolyTimeFn f) : UL (fun u => (f u).length) :=
  core_toUnary hf

/-- Unary computable lengths are closed under addition. -/
theorem ul_add {g h : List Bool → Nat} (hg : UL g) (hh : UL h) : UL (fun u => g u + h u) :=
  CorePolyTimeFn.of_eq (core_append hg hh) fun u => by rw [List.replicate_add]

/-- Unary computable lengths are closed under multiplication. -/
theorem ul_mul {g h : List Bool → Nat} (hg : UL g) (hh : UL h) : UL (fun u => g u * h u) :=
  CorePolyTimeFn.of_eq (core_unaryLenMul hg hh) fun u => by simp only [List.length_replicate]

/-- Unary computable lengths are closed under `m ↦ (m + 2)^d`. -/
theorem ul_powTwo {g : List Bool → Nat} (hg : UL g) (d : Nat) : UL (fun u => (g u + 2) ^ d) :=
  CorePolyTimeFn.of_eq (core_polyPlusTwoUnary hg d) fun u => by simp only [List.length_replicate]

/-- Upper bound on the length of a paired input `⟨x, w⟩` with `|w| ≤ (|x| + 2)^{d₀}`. -/
def lbN (d0 n : Nat) : Nat := 2 * n + (n + 2) ^ d0 + 1

/-- Upper bound on the length of a context word at input length `m` (`r` slots, witness degree `dB`). -/
def cB (r dB m : Nat) : Nat := 2 * r + 3 + 4 * (r * m) + r * (2 * (2 * (m + 2) ^ dB + 1) + 1)

/-- Length of the advice word at input length `n`. -/
def aB (r d0 dB n : Nat) : Nat :=
  (lbN d0 n + 1) * (r * (lbN d0 n + 1)) * (2 * cB r dB (lbN d0 n) + 1)

/-- `lbN` is unary computable. -/
theorem ul_lbN (d0 : Nat) {g : List Bool → Nat} (hg : UL g) : UL (fun u => lbN d0 (g u)) :=
  ul_congr (ul_add (ul_add (ul_mul (ul_const 2) hg) (ul_powTwo hg d0)) (ul_const 1)) fun _ => rfl

/-- `cB` is unary computable. -/
theorem ul_cB (r dB : Nat) {g : List Bool → Nat} (hg : UL g) : UL (fun u => cB r dB (g u)) :=
  ul_congr (ul_add (ul_add (ul_const (2 * r + 3)) (ul_mul (ul_const 4) (ul_mul (ul_const r) hg)))
    (ul_mul (ul_const r) (ul_add (ul_mul (ul_const 2)
      (ul_add (ul_mul (ul_const 2) (ul_powTwo hg dB)) (ul_const 1))) (ul_const 1)))) fun _ => rfl

/-- The advice length `aB` is unary computable from the input length. -/
theorem ul_aB (r d0 dB : Nat) : UL (fun u => aB r d0 dB u.length) := by
  have hL := ul_lbN d0 (ul_len core_id)
  exact ul_congr (ul_mul (ul_mul (ul_add hL (ul_const 1)) (ul_mul (ul_const r) (ul_add hL (ul_const 1))))
    (ul_add (ul_mul (ul_const 2) (ul_cB r dB hL)) (ul_const 1))) fun _ => rfl

/-- Monotonicity of `cB` in the input length. -/
theorem cB_mono (r dB : Nat) {m m' : Nat} (h : m ≤ m') : cB r dB m ≤ cB r dB m' := by
  unfold cB
  have h1 : r * m ≤ r * m' := Nat.mul_le_mul_left _ h
  have h2 : (m + 2) ^ dB ≤ (m' + 2) ^ dB := Nat.pow_le_pow_left (by omega) _
  have h3 : r * (2 * (2 * (m + 2) ^ dB + 1) + 1) ≤ r * (2 * (2 * (m' + 2) ^ dB + 1) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Length bound for a `flatMap` over `range k` with uniformly bounded pieces. -/
theorem length_flatMap_range_le {α : Type} (f : Nat → List α) (M : Nat) :
    ∀ k : Nat, (∀ j, j < k → (f j).length ≤ M) → ((List.range k).flatMap f).length ≤ k * M
  | 0, _ => by simp
  | k + 1, h => by
      have ih := length_flatMap_range_le f M k (fun j hj => h j (by omega))
      have hk := h k (by omega)
      simp only [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [Nat.succ_mul]
      omega

/-- Length bound for packed lists of uniformly bounded words. -/
theorem packWords_length_le (M : Nat) :
    ∀ cs : List (List Bool), (∀ c ∈ cs, c.length ≤ M) → (packWords cs).length ≤ cs.length * (2 * M + 1)
  | [], _ => by simp [packWords]
  | c :: cs, h => by
      have h1 := h c List.mem_cons_self
      have h2 := packWords_length_le M cs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [packWords, pairWord_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Slot inputs of a tuple of length-`m` words have length at most `m`. -/
theorem toU_length_le {D : Nat} (t : Fin D → List Bool) (m : Nat) (ht : ∀ j, (t j).length = m)
    (j : Nat) : (KPTGame.SlotGame.toU t j).length ≤ m := by
  unfold KPTGame.SlotGame.toU
  split_ifs with h
  · exact (ht _).le
  · simp

/-- Length bound for canonical context words. -/
theorem ctxOf_length_le (B : BatchLayout) {r dB : Nat} (hmV : ∀ n, B.mVal n = 2 * (n + 2) ^ dB + 1)
    (m : Nat) (t : Fin r → List Bool) (p : Fin r) (ht : ∀ j, (t j).length = m ∧ B.IsMember m (t j)) :
    (ctxOf B m (B.wsOf m) t p).length ≤ cB r dB m := by
  have htl : ∀ j, (t j).length = m := fun j => (ht j).1
  have hpre : (preOf t p).length ≤ r * m := by
    unfold preOf
    have h1 := length_flatMap_range_le (KPTGame.SlotGame.toU t) m p
      (fun j _ => toU_length_le t m htl j)
    have h2 := Nat.mul_le_mul_right m (Nat.le_of_lt p.2)
    omega
  have hsuf : (sufOf t p).length ≤ r * m := by
    unfold sufOf
    have h1 := length_flatMap_range_le (fun i => KPTGame.SlotGame.toU t (p + 1 + i)) m (r - p - 1)
      (fun j _ => toU_length_le t m htl _)
    have h2 := Nat.mul_le_mul_right m (by omega : r - (p : Nat) - 1 ≤ r)
    omega
  have hws : (wsWOf (B.wsOf m) t p (B.mVal m)).length ≤ r * (2 * B.mVal m + 1) := by
    unfold wsWOf
    refine (packWords_length_le (B.mVal m) _ ?_).trans (by simp)
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    have hj' := List.mem_range.mp hj
    split_ifs with hjp
    · simp
    · have hU : KPTGame.SlotGame.toU t j = t ⟨j, hj'⟩ := by simp [KPTGame.SlotGame.toU, hj']
      rw [hU, (B.wsOf_spec m _ (ht ⟨j, hj'⟩).2).1]
  have he : r * (2 * B.mVal m + 1) = r * (2 * (2 * (m + 2) ^ dB + 1) + 1) := by rw [hmV m]
  have hp := p.2
  unfold ctxOf mkCtx
  simp only [pairWord_length, List.length_replicate]
  unfold cB
  omega

/-! ## Section 3: The Advice Languages and Their Complexity -/

section Lang

variable (B : BatchLayout) {lvl r : Nat} (P : SOKPTProtocol lvl r)

/-- Inner test of `allCov` on `⟨q, v⟩`: if `w = fstWord v` is short then `⟨⟨x, w⟩, α⟩` is covered. -/
def allCovIn (d0 : Nat) (z : List Bool) : Bool :=
  !decide ((fstWord (sndWord z)).length ≤ ((fstWord (fstWord z)).length + 2) ^ d0) ||
    covAll B P (pairWord (pairWord (fstWord (fstWord z)) (fstWord (sndWord z))) (sndWord (fstWord z)))

/-- `allCov ⟨x, α⟩`: every `w` with `|w| ≤ (|x| + 2)^{d₀}` has `⟨x, w⟩` covered by the advice `α`. -/
def allCov (d0 : Nat) (q : List Bool) : Bool :=
  (allWordsOfLen (2 * ((fstWord q).length + 2) ^ d0 + 1)).all fun v => allCovIn B P d0 (pairWord q v)

/-- Inner test of `complete` on `⟨⟨q, y'⟩, w'⟩` with `y = fstWord y'`: a short `y` witnessed by `w'`
is covered by the advice. -/
def complIn (d0 : Nat) (z : List Bool) : Bool :=
  !decide ((fstWord (sndWord (fstWord z))).length ≤ lbN d0 (fstWord (fstWord (fstWord z))).length) ||
    !phiB B (pairWord (fstWord (sndWord (fstWord z))) (sndWord z)) ||
    covAll B P (pairWord (fstWord (sndWord (fstWord z))) (sndWord (fstWord (fstWord z))))

/-- Middle layer of `complete`: all candidate witnesses of the exact witness length. -/
def complMid (d0 : Nat) (z : List Bool) : Bool :=
  (allWordsOfLen (B.mVal (fstWord (sndWord z)).length)).all fun w => complIn B P d0 (pairWord z w)

/-- `complete ⟨x, α⟩`: every member of length at most `lbN d₀ |x|` is covered by the advice `α`. -/
def complete (d0 : Nat) (q : List Bool) : Bool :=
  (allWordsOfLen (2 * lbN d0 (fstWord q).length + 1)).all fun y => complMid B P d0 (pairWord q y)

/-- The Karp–Lipton advice language: some advice word of length `aB` is complete and covers all
`⟨x, w⟩`. -/
def klLang (d0 dB : Nat) (x : List Bool) : Bool :=
  (allWordsOfLen (aB r d0 dB x.length)).any fun α =>
    complete B P d0 (pairWord x α) && allCov B P d0 (pairWord x α)

/-- Transport of class membership along pointwise Boolean equivalence. -/
theorem inBM_Alt_congr_iff {pol : Bool} {i : Nat} {L L' : List Bool → Bool} (h : InBM_Alt pol i L)
    (he : ∀ x, L x = true ↔ L' x = true) : InBM_Alt pol i L' := by
  obtain ⟨d, R, hR, hs⟩ := h
  exact ⟨d, R, hR, fun x => (he x).symm.trans (hs x)⟩

/-- Negated head-bit test is polynomial time. -/
private theorem inBM_P_headD_not : InBM_P (fun w : List Bool => !w.headD false) :=
  inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr (core_headBool core_id))

/-- The inner test of `allCov` is in `Π^p_{lvl+1}`. -/
theorem allCovIn_pi (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 : Nat) :
    InBM_PiP (lvl + 1) (allCovIn B P d0) := by
  have hdec : InBM_P (fun z : List Bool =>
      !decide ((fstWord (sndWord z)).length ≤ ((fstWord (fstWord z)).length + 2) ^ d0)) :=
    inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr ((core_lenLe (core_fst_of core_snd)
      (core_polyPlusTwoUnary (core_fst_of core_fst) d0)).of_eq fun z => by
        simp only [List.length_replicate]))
  have hmap : InBM_FP (fun z => pairWord (pairWord (fstWord (fstWord z)) (fstWord (sndWord z)))
      (sndWord (fstWord z))) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair (core_pair (core_fst_of core_fst) (core_fst_of core_snd)) (core_snd_of core_fst))
  exact inBM_Alt_congr_iff (inBM_Alt_or (inBM_P_to_alt false (lvl + 1) hdec)
    (inBM_Alt_precomp (covAll_delta B P hl hψ).2 hmap)) fun _ => Iff.rfl

/-- `allCov` is in `Π^p_{lvl+1}`. -/
theorem allCov_pi (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 : Nat) :
    InBM_PiP (lvl + 1) (allCov B P d0) := by
  have ht : UL (fun q => 2 * ((fstWord q).length + 2) ^ d0 + 1) :=
    ul_add (ul_mul (ul_const 2) (ul_powTwo (ul_len core_fst) d0)) (ul_const 1)
  exact inBM_Alt_congr_iff (inBM_PiP_allStr (k := lvl) ht (allCovIn_pi B P hl hψ d0)) fun q => by
    simp only [allCov, List.length_replicate]

/-- The inner test of `complete` is in `Π^p_{lvl+1}`. -/
theorem complIn_pi (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 : Nat) :
    InBM_PiP (lvl + 1) (complIn B P d0) := by
  have hdec : InBM_P (fun z : List Bool => !decide ((fstWord (sndWord (fstWord z))).length ≤
      lbN d0 (fstWord (fstWord (fstWord z))).length)) :=
    inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr ((core_lenLe (core_fst_of (core_snd_of core_fst))
      (ul_lbN d0 (ul_len (core_fst_of (core_fst_of core_fst))))).of_eq fun z => by
        simp only [List.length_replicate]))
  have hmap1 : CorePolyTimeFn (fun z => pairWord (fstWord (sndWord (fstWord z))) (sndWord z)) :=
    core_pair (core_fst_of (core_snd_of core_fst)) core_snd
  have hphi : InBM_PiP (lvl + 1) (fun z => !phiB B (pairWord (fstWord (sndWord (fstWord z))) (sndWord z))) :=
    (inBM_FP_SigmaP_decider_in_deltaP
      (f := fun z => [phiB B (pairWord (fstWord (sndWord (fstWord z))) (sndWord z))])
      (dec := fun w => !w.headD false)
      (inBM_FP_SigmaP_comp (phiB_fp B hl hψ) (corePolyTimeFn_to_inBM_FP_SigmaP hmap1))
      inBM_P_headD_not).2
  have hmap2 : InBM_FP (fun z => pairWord (fstWord (sndWord (fstWord z))) (sndWord (fstWord (fstWord z)))) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_pair (core_fst_of (core_snd_of core_fst)) (core_snd_of (core_fst_of core_fst)))
  exact inBM_Alt_congr_iff (inBM_Alt_or (inBM_Alt_or (inBM_P_to_alt false (lvl + 1) hdec) hphi)
    (inBM_Alt_precomp (covAll_delta B P hl hψ).2 hmap2)) fun _ => Iff.rfl

/-- The middle layer of `complete` is in `Π^p_{lvl+1}`. -/
theorem complMid_pi (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 : Nat) {dB : Nat}
    (hmV : ∀ n, B.mVal n = 2 * (n + 2) ^ dB + 1) : InBM_PiP (lvl + 1) (complMid B P d0) := by
  have ht : UL (fun z => 2 * ((fstWord (sndWord z)).length + 2) ^ dB + 1) :=
    ul_add (ul_mul (ul_const 2) (ul_powTwo (ul_len (core_fst_of core_snd)) dB)) (ul_const 1)
  exact inBM_Alt_congr_iff (inBM_PiP_allStr (k := lvl) ht (complIn_pi B P hl hψ d0)) fun z => by
    simp only [complMid, List.length_replicate, hmV]

/-- `complete` is in `Π^p_{lvl+1}`. -/
theorem complete_pi (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 : Nat) {dB : Nat}
    (hmV : ∀ n, B.mVal n = 2 * (n + 2) ^ dB + 1) : InBM_PiP (lvl + 1) (complete B P d0) := by
  have ht : UL (fun q => 2 * lbN d0 (fstWord q).length + 1) :=
    ul_add (ul_mul (ul_const 2) (ul_lbN d0 (ul_len core_fst))) (ul_const 1)
  exact inBM_Alt_congr_iff (inBM_PiP_allStr (k := lvl) ht (complMid_pi B P hl hψ d0 hmV)) fun q => by
    simp only [complete, List.length_replicate]

/-- The advice language is in `Σ^p_{lvl+2}`. -/
theorem klLang_sigma (hl : 1 ≤ lvl) (hψ : IsPiB lvl B.ψ = true) (d0 dB : Nat)
    (hmV : ∀ n, B.mVal n = 2 * (n + 2) ^ dB + 1) : InBM_SigmaP (lvl + 2) (klLang B P d0 dB) := by
  have hKL : InBM_SigmaP (lvl + 1 + 1) (fun q => complete B P d0 q && allCov B P d0 q) :=
    inBM_Alt_and (inBM_PiP_to_SigmaP_succ (complete_pi B P hl hψ d0 hmV))
      (inBM_PiP_to_SigmaP_succ (allCov_pi B P hl hψ d0))
  exact inBM_Alt_congr_iff (inBM_SigmaP_exStr (k := lvl + 1) (ul_aB r d0 dB) hKL) fun x => by
    simp only [klLang, List.length_replicate]

/-! ## Section 4: Semantics and the Collapse Theorem -/

/-- **Semantics of the advice language.** `klLang` accepts `x` iff every `⟨x, w⟩` with
`|w| ≤ (|x| + 2)^{d₀}` is a batch member. -/
theorem klLang_iff (hV : B.Valid)
    (hP : ∀ u₀, P.WinsDelta lvl B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀) (d0 dB : Nat)
    (hmV : ∀ n, B.mVal n = 2 * (n + 2) ^ dB + 1) (x : List Bool) :
    klLang B P d0 dB x = true ↔ ∀ w : List Bool, w.length ≤ (x.length + 2) ^ d0 →
      B.IsMember (pairWord x w).length (pairWord x w) := by
  constructor
  · intro h w hw
    unfold klLang at h
    rw [List.any_eq_true] at h
    obtain ⟨α, -, hα⟩ := h
    rw [Bool.and_eq_true] at hα
    have hA := hα.2
    unfold allCov at hA
    rw [List.all_eq_true] at hA
    have hv := hA (BatchNormalForm.padW ((x.length + 2) ^ d0) w) (by
      rw [mem_allWordsOfLen_iff, BatchNormalForm.padW_length _ _ hw, fstWord_pairWord])
    unfold allCovIn at hv
    simp only [fstWord_pairWord, sndWord_pairWord, BatchNormalForm.fstWord_padW] at hv
    simp only [hw, decide_true, Bool.not_true, Bool.false_or] at hv
    have hs := covAll_sound B P hV _ hv
    simpa only [fstWord_pairWord] using hs
  · intro hmem
    let csOf : Nat → List (List Bool) := fun m => Classical.choose (exists_advice_words B P hV hP m)
    have hcsOf : ∀ m, (csOf m).length ≤ r * (m + 1) ∧
        (∀ c ∈ csOf m, ∃ t : Fin r → List Bool, ∃ p : Fin r,
          (∀ j, (t j).length = m ∧ B.IsMember m (t j)) ∧ c = ctxOf B m (B.wsOf m) t p) ∧
        ∀ y, y.length = m → B.IsMember m y → ∃ c ∈ csOf m, covCtx B P (pairWord y c) = true :=
      fun m => Classical.choose_spec (exists_advice_words B P hV hP m)
    let cs := (List.range (lbN d0 x.length + 1)).flatMap csOf
    have hcov : ∀ y : List Bool, y.length ≤ lbN d0 x.length → B.IsMember y.length y →
        ∃ c ∈ cs, covCtx B P (pairWord y c) = true := by
      intro y hy hm
      obtain ⟨c, hc, hcv⟩ := (hcsOf y.length).2.2 y rfl hm
      exact ⟨c, List.mem_flatMap.mpr ⟨y.length, List.mem_range.mpr (by omega), hc⟩, hcv⟩
    have hlen : (packWords cs).length ≤ aB r d0 dB x.length := by
      have hc : ∀ c ∈ cs, c.length ≤ cB r dB (lbN d0 x.length) := by
        intro c hc
        obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
        obtain ⟨t, p, ht, rfl⟩ := (hcsOf m).2.1 c hcm
        have hm' := List.mem_range.mp hm
        exact (ctxOf_length_le B hmV m t p ht).trans (cB_mono r dB (by omega))
      have hn : cs.length ≤ (lbN d0 x.length + 1) * (r * (lbN d0 x.length + 1)) :=
        length_flatMap_range_le csOf (r * (lbN d0 x.length + 1)) (lbN d0 x.length + 1) fun m hm =>
          (hcsOf m).1.trans (Nat.mul_le_mul_left _ (by omega))
      exact (packWords_length_le _ cs hc).trans (Nat.mul_le_mul_right _ hn)
    have hcomp : ∀ q y w : List Bool, (!decide (y.length ≤ lbN d0 x.length) || !phiB B (pairWord y w) ||
        covAll B P (pairWord y (packWords cs ++ q))) = true := by
      intro q y w
      by_cases hy : y.length ≤ lbN d0 x.length
      · cases hph : phiB B (pairWord y w)
        · simp
        · obtain ⟨hwl, hψw⟩ := (phiB_pair B hV y w).mp hph
          obtain ⟨c, hc, hcv⟩ := hcov y hy ⟨w, hwl, hψw⟩
          rw [covAll_complete_pad B P cs q y c hc hcv]
          simp
      · simp [hy]
    unfold klLang
    rw [List.any_eq_true]
    refine ⟨packWords cs ++ List.replicate (aB r d0 dB x.length - (packWords cs).length) false,
      (mem_allWordsOfLen_iff _ _).mpr (by simp only [List.length_append, List.length_replicate]; omega), ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · unfold complete
      rw [List.all_eq_true]
      intro y' _
      unfold complMid
      rw [List.all_eq_true]
      intro w' _
      unfold complIn
      simp only [fstWord_pairWord, sndWord_pairWord]
      exact hcomp _ _ _
    · unfold allCov
      rw [List.all_eq_true]
      intro v _
      unfold allCovIn
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hv : (fstWord v).length ≤ (x.length + 2) ^ d0
      · have hm := hmem _ hv
        have hy : (pairWord x (fstWord v)).length ≤ lbN d0 x.length := by
          simp only [pairWord_length, lbN]
          omega
        obtain ⟨c, hc, hcv⟩ := hcov _ hy hm
        rw [covAll_complete_pad B P cs _ _ c hc hcv]
        simp
      · simp [hv]

end Lang

/-- **Karp–Lipton-style collapse (`i ≥ 2`).** If every valid batch layout with a `Π^B_{i-1}` kernel
admits a KPT protocol winning bare-word batch truth, then `Π^p_{i+1} ⊆ Σ^p_{i+1}`. -/
theorem piP_succ_subset_sigmaP_succ {i : Nat} (hi : 2 ≤ i)
    (hKPT : ∀ B : BatchLayout, B.Valid → IsPiB (i - 1) B.ψ = true →
      ∃ r, ∃ P : SOKPTProtocol (i - 1) r,
        ∀ u₀, P.WinsDelta (i - 1) B.YVar B.lenY B.ZVar B.mLenN B.batchKernel u₀)
    {L : List Bool → Bool} (hL : InBM_PiP (i + 1) L) : InBM_SigmaP (i + 1) L := by
  obtain ⟨degs, R, hR, hspec⟩ := hL
  have hRS : InBM_SigmaP i (altQuantSatBool true i (fun j => degs j.succ) R) :=
    ⟨fun j => degs j.succ, R, hR, fun z => altQuantSatBool_iff _ _ _ _ _⟩
  obtain ⟨B, hV, hψ, ⟨dB, hmV⟩, hNF⟩ := BatchNormalForm.sigmaP_batch_normal_form hi hRS
  obtain ⟨r, P, hP⟩ := hKPT B hV hψ
  have hl : 1 ≤ i - 1 := by omega
  have hK := klLang_sigma B P hl hψ (degs 0) dB hmV
  rw [show i - 1 + 2 = i + 1 by omega] at hK
  refine inBM_Alt_congr_iff hK fun x => ?_
  rw [klLang_iff B P hV hP (degs 0) dB hmV x, hspec x]
  show _ ↔ ∀ w : List Bool, w.length ≤ (x.length + 2) ^ degs 0 →
    altQuantSat true i (fun j => degs j.succ) R (pairWord x w)
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [← altQuantSatBool_iff, hNF]

end KarpLipton

end PNP.SecondOrderPHHierarchy
