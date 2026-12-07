/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.Cai89PHToAC0OracleCore
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform

/-!
# A Random Oracle Separates `PSPACE` from `PH` with Probability One (Cai 1989, Part 3)

This module is the third of four modules formalizing Jin-Yi Cai, *With probability one, a
random oracle separates `PSPACE` from the polynomial-time hierarchy*, J. Comput. System Sci.
38(1):68–85, 1989 (see also László Babai, *Random oracles separate `PSPACE` from the
polynomial-time hierarchy*, Inf. Process. Lett. 26(1):51–53, 1987).

1. **The random oracle (`oracleMeasure`)**: the product of fair coins on Cantor space
   `ℕ → Bool`, built with Mathlib's `Measure.infinitePi`; it is a probability measure.
2. **Cylinder counting (`measure_of_dependsBelow`)**: an event that only depends on the first
   `K` coordinates has measure `#{good prefixes} * 2⁻¹ ^ K`.
3. **Independent slices (`corr_count_step`, `measure_allCorrect_le`)**: for a fixed
   `Σ_k^{P,A}` machine `M`, along a sparse sequence of good slice lengths `n_0 < n_1 < ⋯` (each
   chosen beyond the query range of the previous one), the probability that `M` answers
   `oddParityLang` correctly on all of `1^{n_0}, …, 1^{n_{r-1}}` is at most `(7 / 8) ^ r`.
4. **Measure zero for each machine (`measure_machine_decides_null`)**: hence `M` decides
   `oddParityLang ω` for a null set of `ω`.
5. **Countable union (`cai89_random_oracle_pspace_neq_ph_ae`)**: since there are countably many
   machines, with probability one `oddParityLang ω ∈ PSPACE^ω` and `oddParityLang ω ∉ PH^ω`.
6. **Consequences**: some oracle separates `PSPACE` from `PH`; with probability one
   `P^A ≠ PSPACE^A` and `NP^A ≠ PSPACE^A` for the published classes `InPA` / `InNPA`.

## Scope

The theorem is relativized: it says nothing about unrelativized `PSPACE` versus `PH`. It is
consistent with non-relativizing results such as `IP = PSPACE`, which hold relative to no
random oracle in the same form. The `PSPACE` side uses the restricted register-machine class
`InCounterPSPACEA` of `PNP.Cai89PHToAC0OracleCore`.
-/

namespace PNP.Cai89RandomOraclePSPACEvsPHTheorem

open MeasureTheory Filter Topology
open scoped ENNReal
open PNP.Cai89AC0ParityCorrelationCore PNP.Cai89PHToAC0OracleCore PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_nodup wordsOfLen_length
  mem_wordsUpTo_iff)

/-! ## Section 1: The Uniform Random Oracle -/

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The fair coin is a probability measure. -/
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- Each outcome of the fair coin has probability `1 / 2`. -/
theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply]
  simp

/-- The uniform random oracle: the product of fair coins on Cantor space `ℕ → Bool`. -/
noncomputable def oracleMeasure : Measure (Nat → Bool) := Measure.infinitePi (fun _ => coin)

/-- The uniform random oracle is a probability measure. -/
instance : IsProbabilityMeasure oracleMeasure := by unfold oracleMeasure; infer_instance

/-! ## Section 2: Events Determined by Finite Prefixes -/

/-- The first `K` coordinates of `ω` as a word. -/
def prefixWord (K : Nat) (ω : Nat → Bool) : Word := (List.range K).map ω

/-- `prefixWord K ω` has length `K`. -/
@[simp] theorem prefixWord_length (K : Nat) (ω : Nat → Bool) : (prefixWord K ω).length = K := by
  simp [prefixWord]

/-- The point of Cantor space extending a word by `false`. -/
def extendWord (z : Word) : Nat → Bool := fun i => OracleCircuit.lookup z i

/-- `extendWord (prefixWord K ω)` agrees with `ω` below `K`. -/
theorem extendWord_prefixWord {K : Nat} (ω : Nat → Bool) {i : Nat} (hi : i < K) :
    extendWord (prefixWord K ω) i = ω i := by
  simp [extendWord, prefixWord, OracleCircuit.lookup, hi]

/-- An event `P` depends only on the first `K` coordinates. -/
def DependsBelow (K : Nat) (P : (Nat → Bool) → Prop) : Prop :=
  ∀ ω ω' : Nat → Bool, (∀ i < K, ω i = ω' i) → (P ω ↔ P ω')

/-- Dependence below `K` is inherited by every larger cut-off. -/
theorem DependsBelow.mono {K K' : Nat} {P : (Nat → Bool) → Prop} (h : DependsBelow K P)
    (hK : K ≤ K') : DependsBelow K' P :=
  fun ω ω' hω => h ω ω' (fun i hi => hω i (lt_of_lt_of_le hi hK))

/-- The cylinder of points with a prescribed length-`K` prefix `z` is a coordinate box. -/
theorem prefix_set_eq_pi (K : Nat) (z : Word) (hz : z.length = K) :
    {ω : Nat → Bool | prefixWord K ω = z} =
      Set.pi (↑(Finset.range K)) (fun i => {OracleCircuit.lookup z i}) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · rintro rfl i hi
    simp [prefixWord, OracleCircuit.lookup, hi]
  · intro h
    apply List.ext_getElem (by simp [hz])
    intro i h1 h2
    have hi : i < K := by simpa using h1
    simp [prefixWord, h i hi, OracleCircuit.lookup, h2]

/-- Each prefix cylinder of length `K` has measure `2⁻¹ ^ K`. -/
theorem measure_prefix_set (K : Nat) (z : Word) (hz : z.length = K) :
    oracleMeasure {ω | prefixWord K ω = z} = 2⁻¹ ^ K := by
  rw [prefix_set_eq_pi K z hz, oracleMeasure,
    Measure.infinitePi_pi (μ := fun _ : Nat => coin) (s := Finset.range K)
      (t := fun i => {OracleCircuit.lookup z i}) (fun i _ => measurableSet_singleton _)]
  simp [coin_singleton]

/-- Prefix cylinders are measurable. -/
theorem measurableSet_prefix_set (K : Nat) (z : Word) (hz : z.length = K) :
    MeasurableSet {ω : Nat → Bool | prefixWord K ω = z} := by
  rw [prefix_set_eq_pi K z hz]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => measurableSet_singleton _)

/-- Cylinder counting: an event depending only on the first `K` coordinates has measure
`#{z ∈ {0,1}^K : P (extendWord z)} * 2⁻¹ ^ K`. -/
theorem measure_of_dependsBelow (K : Nat) (P : (Nat → Bool) → Prop) [DecidablePred P]
    (hP : DependsBelow K P) :
    oracleMeasure {ω | P ω} =
      (((wordsOfLen K).filter (fun z => decide (P (extendWord z)))).length : ℝ≥0∞) *
        2⁻¹ ^ K := by
  set S := ((wordsOfLen K).filter (fun z => decide (P (extendWord z)))).toFinset
  have hset : {ω | P ω} = ⋃ z ∈ S, {ω : Nat → Bool | prefixWord K ω = z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, mem_wordsOfLen_iff]
    constructor
    · intro h
      refine ⟨prefixWord K ω, ⟨by simp, ?_⟩, rfl⟩
      exact (hP _ _ (fun i hi => extendWord_prefixWord ω hi)).mpr h
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      exact (hP _ _ (fun i hi => extendWord_prefixWord ω hi)).mp hz
  have hmem : ∀ z ∈ S, z.length = K := by
    intro z hz
    simp only [S, List.mem_toFinset, List.mem_filter] at hz
    exact (mem_wordsOfLen_iff K z).mp hz.1
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun z hz => measure_prefix_set K z (hmem z hz)), Finset.sum_const,
      nsmul_eq_mul, List.toFinset_card_of_nodup ((wordsOfLen_nodup K).filter _)]
  · intro z₁ _ z₂ _ hne
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hne ?_)
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [← h1, ← h2]
  · exact fun z hz => measurableSet_prefix_set K z (hmem z hz)

/-! ## Section 3: Counting over Concatenated Blocks -/

private theorem filter_map_cons_length' (c : Bool) (l : List Word) (P : Word → Bool) :
    ((l.map (c :: ·)).filter P).length = (l.filter (fun x => P (c :: x))).length := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : P (c :: x) <;> simp [h, ih]

/-- Counting length-`(a + b)` words by their length-`a` prefixes. -/
theorem count_append_split (a b : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + b)).filter P).length =
      ((wordsOfLen a).map (fun u => ((wordsOfLen b).filter (fun v => P (u ++ v))).length)).sum := by
  induction a generalizing P with
  | zero => simp [wordsOfLen]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [wordsOfLen, List.filter_append, List.length_append, filter_map_cons_length',
        List.map_append, List.map_map, List.sum_append]
      rw [ih, ih]
      rfl

/-- Number of elements of a list satisfying `p`, as a sum of indicators. -/
theorem filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun a => if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]; omega

/-- Double counting: summing row counts equals summing column counts. -/
theorem sum_filter_swap {α β : Type} (L1 : List α) (L2 : List β) (R : α → β → Bool) :
    (L1.map (fun a => (L2.filter (R a)).length)).sum =
      (L2.map (fun b => (L1.filter (fun a => R a b)).length)).sum := by
  induction L1 with
  | nil => simp
  | cons a L1 ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih, filter_length_eq_sum L2 (R a), ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro b _
      by_cases h : R a b <;> simp [h]; omega

/-- A sum of `m` terms each `≤ K` is `≤ m * K`. -/
theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (K : Nat) (h : ∀ a ∈ l, f a ≤ K) :
    (l.map f).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h a List.mem_cons_self
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega

/-- Overwriting the middle block of `u ++ (x ++ v)` agrees with splicing slice `n` when the
middle block is exactly slice `n`. -/
theorem extendWord_eq_splice (n : Nat) (u x x' v : Word) (hu : u.length = 2 ^ n - 1)
    (hx : x.length = 2 ^ n) (hx' : x'.length = 2 ^ n) :
    extendWord (u ++ (x ++ v)) = splice (extendWord (u ++ (x' ++ v))) n x := by
  funext i
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hs : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n := by rw [Nat.pow_succ]; omega
  simp only [extendWord, splice, OracleCircuit.lookup]
  split_ifs with hc
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hu]
  · by_cases h1 : i < 2 ^ n - 1
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · have h2 : 2 ^ (n + 1) - 1 ≤ i := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hx, hx']

/-! ## Section 4: One Machine Fails on a Sparse Sequence of Slices -/

variable (M : SigmaMachine)

/-- A threshold beyond which every slice is good for `M`. -/
noncomputable def goodThreshold : Nat := Classical.choose (goodSlice_eventually M)

/-- Every slice length `≥ goodThreshold M` is good. -/
theorem goodThreshold_spec (n : Nat) (hn : goodThreshold M ≤ n) : GoodSlice M n :=
  Classical.choose_spec (goodSlice_eventually M) n hn

/-- Sparse sequence of slice lengths: start at the good threshold, then jump beyond both the
next length and the query range of `M` on the current one. -/
noncomputable def sliceSeq : Nat → Nat
  | 0 => goodThreshold M
  | j + 1 => max (sliceSeq j + 1) (sigmaFuelBound M (sliceSeq j))

/-- The sequence is strictly increasing. -/
theorem sliceSeq_lt (j : Nat) : sliceSeq M j < sliceSeq M (j + 1) := by
  simp only [sliceSeq]; omega

/-- The sequence is monotone. -/
theorem sliceSeq_mono {i j : Nat} (h : i ≤ j) : sliceSeq M i ≤ sliceSeq M j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (sliceSeq_lt M _).le

/-- Every term of the sequence is a good slice. -/
theorem sliceSeq_good (j : Nat) : GoodSlice M (sliceSeq M j) :=
  goodThreshold_spec M _ (sliceSeq_mono M (Nat.zero_le j))

/-- Cut-off before slice `sliceSeq M j`: the number of oracle positions of shorter words. -/
noncomputable def cut (j : Nat) : Nat := 2 ^ sliceSeq M j - 1

/-- The event that `M` answers `oddParityLang ω` correctly on `1^{sliceSeq M j}`. -/
def Corr (j : Nat) (ω : Nat → Bool) : Prop :=
  sigmaAccept M (oracleOf ω) (List.replicate (sliceSeq M j) true) =
    oddParityLang ω (List.replicate (sliceSeq M j) true)

/-- The event that `M` is correct on the first `r` slices of the sequence. -/
def AllCorr (r : Nat) (ω : Nat → Bool) : Prop := ∀ j < r, Corr M j ω

/-- Correctness on slice `j` only depends on positions before the next cut-off. -/
theorem corr_dependsBelow (j : Nat) : DependsBelow (cut M (j + 1)) (Corr M j) := by
  intro ω ω' h
  have hlt := sliceSeq_lt M j
  have hfuel : sigmaFuelBound M (sliceSeq M j) ≤ sliceSeq M (j + 1) := by
    simp only [sliceSeq]; omega
  have hacc : sigmaAccept M (oracleOf ω) (List.replicate (sliceSeq M j) true) =
      sigmaAccept M (oracleOf ω') (List.replicate (sliceSeq M j) true) := by
    apply sigmaAccept_congr
    intro q hq
    rw [List.length_replicate] at hq
    exact h _ (wordCode_lt_of_length_lt (lt_of_lt_of_le hq hfuel))
  have hpar : oddParityLang ω (List.replicate (sliceSeq M j) true) =
      oddParityLang ω' (List.replicate (sliceSeq M j) true) := by
    simp only [oddParityLang, List.length_replicate, sliceBits]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < 2 ^ sliceSeq M j := List.mem_range.mp hi
    apply h
    have h2 : 2 ^ (sliceSeq M j + 1) ≤ 2 ^ sliceSeq M (j + 1) :=
      Nat.pow_le_pow_right (by norm_num) hlt
    simp only [cut]
    rw [Nat.pow_succ] at h2
    omega
  simp only [Corr, hacc, hpar]

/-- Correctness on the first `r` slices only depends on positions before cut-off `r`. -/
theorem allCorr_dependsBelow (r : Nat) : DependsBelow (cut M r) (AllCorr M r) := by
  intro ω ω' h
  simp only [AllCorr]
  apply forall₂_congr
  intro j hj
  have hmono : cut M (j + 1) ≤ cut M r := by
    simp only [cut]
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (sliceSeq_mono M (show j + 1 ≤ r by omega))
    omega
  exact corr_dependsBelow M j ω ω' (fun i hi => h i (lt_of_lt_of_le hi hmono))

-- `Corr M j` is a decidable event.
noncomputable instance (j : Nat) : DecidablePred (Corr M j) := fun ω => by unfold Corr; infer_instance

-- `AllCorr M r` is a decidable event.
noncomputable instance (r : Nat) : DecidablePred (AllCorr M r) := fun ω => by unfold AllCorr; infer_instance

/-- Number of good length-`cut M r` prefixes for `AllCorr M r`. -/
noncomputable def goodCount (r : Nat) : Nat :=
  ((wordsOfLen (cut M r)).filter (fun z => decide (AllCorr M r (extendWord z)))).length

/-- The key counting step: going from `r` to `r + 1` slices loses a factor `7 / 8`. -/
theorem corr_count_step (r : Nat) :
    8 * goodCount M (r + 1) ≤ 7 * goodCount M r * 2 ^ (cut M (r + 1) - cut M r) := by
  set a := cut M r
  set N := 2 ^ sliceSeq M r
  set m := cut M (r + 1) - a - N
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hblock : a + N ≤ cut M (r + 1) := by
    have h2 : 2 ^ (sliceSeq M r + 1) ≤ 2 ^ sliceSeq M (r + 1) :=
      Nat.pow_le_pow_right (by norm_num) (sliceSeq_lt M r)
    simp only [a, N, cut]; rw [Nat.pow_succ] at h2; omega
  have hK : cut M (r + 1) = a + (N + m) := by omega
  have hd : cut M (r + 1) - a = N + m := by omega
  -- Decompose `AllCorr (r + 1)` on extended words.
  have hsplit : ∀ u y : Word, u.length = a →
      (AllCorr M (r + 1) (extendWord (u ++ y)) ↔
        AllCorr M r (extendWord u) ∧ Corr M r (extendWord (u ++ y))) := by
    intro u y hu
    have hagree : ∀ i < cut M r, extendWord (u ++ y) i = extendWord u i := by
      intro i hi
      simp [extendWord, OracleCircuit.lookup, List.getElem?_append_left (show i < u.length by
        omega)]
    rw [← allCorr_dependsBelow M r _ _ hagree]
    simp only [AllCorr]
    constructor
    · intro h; exact ⟨fun j hj => h j (by omega), h r (by omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
  -- The per-slice bound for each fixed prefix and suffix.
  have hslice : ∀ u v : Word, u.length = a → v.length = m →
      8 * ((wordsOfLen N).filter (fun x => decide (Corr M r (extendWord (u ++ (x ++ v)))))).length
        ≤ 7 * 2 ^ N := by
    intro u v hu hv
    have hb := cai89_single_slice_error M (sliceSeq M r) (sliceSeq_good M r)
      (extendWord (u ++ (List.replicate N false ++ v)))
    have hcongr : (wordsOfLen N).filter (fun x => decide (Corr M r (extendWord (u ++ (x ++ v))))) =
        (wordsOfLen (2 ^ sliceSeq M r)).filter (fun x =>
          sigmaAccept M (oracleOf (splice (extendWord (u ++ (List.replicate N false ++ v)))
            (sliceSeq M r) x)) (List.replicate (sliceSeq M r) true) ==
          oddParityLang (splice (extendWord (u ++ (List.replicate N false ++ v))) (sliceSeq M r) x)
            (List.replicate (sliceSeq M r) true)) := by
      apply List.filter_congr
      intro x hx
      have hxl : x.length = N := (mem_wordsOfLen_iff N x).mp hx
      rw [extendWord_eq_splice (sliceSeq M r) u x (List.replicate N false) v hu hxl
        (by rw [List.length_replicate])]
      simp only [Corr, beq_eq_decide]
    rw [hcongr]; exact hb
  -- Assemble the count.
  have hcount : goodCount M (r + 1) =
      ((wordsOfLen a).map (fun u => if AllCorr M r (extendWord u) then
        ((wordsOfLen (N + m)).filter (fun y => decide (Corr M r (extendWord (u ++ y))))).length
        else 0)).sum := by
    simp only [goodCount]
    rw [hK, count_append_split]
    congr 1
    apply List.map_congr_left
    intro u hu
    have hul : u.length = a := (mem_wordsOfLen_iff a u).mp hu
    by_cases hc : AllCorr M r (extendWord u)
    · simp only [hc, ↓reduceIte]
      congr 1; apply List.filter_congr; intro y _
      simp [hsplit u y hul, hc]
    · simp only [hc, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y _
      simp [hsplit u y hul, hc]
  rw [hcount]
  have hrow : ∀ u ∈ wordsOfLen a, 8 * (if AllCorr M r (extendWord u) then
      ((wordsOfLen (N + m)).filter (fun y => decide (Corr M r (extendWord (u ++ y))))).length
      else 0) ≤ (if AllCorr M r (extendWord u) then 1 else 0) * (7 * 2 ^ (N + m)) := by
    intro u hu
    have hul := (mem_wordsOfLen_iff a u).mp hu
    by_cases hc : AllCorr M r (extendWord u)
    · simp only [hc, ↓reduceIte, Nat.one_mul]
      rw [count_append_split N m, sum_filter_swap (wordsOfLen N) (wordsOfLen m)
        (fun x v => decide (Corr M r (extendWord (u ++ (x ++ v)))))]
      rw [← List.sum_map_mul_left]
      have hb := sum_map_le (wordsOfLen m) (fun v => 8 * ((wordsOfLen N).filter
        (fun x => decide (Corr M r (extendWord (u ++ (x ++ v)))))).length) (7 * 2 ^ N)
        (fun v hv => hslice u v hul ((mem_wordsOfLen_iff m v).mp hv))
      rw [wordsOfLen_length] at hb
      calc _ ≤ 2 ^ m * (7 * 2 ^ N) := hb
        _ = 7 * 2 ^ (N + m) := by rw [Nat.pow_add]; ring
    · simp [hc]
  calc 8 * ((wordsOfLen a).map (fun u => if AllCorr M r (extendWord u) then
        ((wordsOfLen (N + m)).filter (fun y => decide (Corr M r (extendWord (u ++ y))))).length
        else 0)).sum
      = ((wordsOfLen a).map (fun u => 8 * (if AllCorr M r (extendWord u) then
        ((wordsOfLen (N + m)).filter (fun y => decide (Corr M r (extendWord (u ++ y))))).length
        else 0))).sum := by rw [List.sum_map_mul_left]
    _ ≤ ((wordsOfLen a).map (fun u => (if AllCorr M r (extendWord u) then 1 else 0) *
        (7 * 2 ^ (N + m)))).sum := List.sum_le_sum hrow
    _ = ((wordsOfLen a).map (fun u => if AllCorr M r (extendWord u) then 1 else 0)).sum *
        (7 * 2 ^ (N + m)) := by rw [List.sum_map_mul_right]
    _ = goodCount M r * (7 * 2 ^ (N + m)) := by
        rw [goodCount, filter_length_eq_sum]; simp only [decide_eq_true_eq]; rfl
    _ = 7 * goodCount M r * 2 ^ (cut M (r + 1) - cut M r) := by rw [hd]; ring

/-- Cut-offs are monotone. -/
theorem cut_le_succ (r : Nat) : cut M r ≤ cut M (r + 1) := by
  simp only [cut]
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) (sliceSeq_lt M r).le
  omega

/-- Iterated counting bound: `goodCount M r * 8 ^ r ≤ 7 ^ r * 2 ^ cut M r`. -/
theorem goodCount_bound : ∀ r, goodCount M r * 8 ^ r ≤ 7 ^ r * 2 ^ cut M r
  | 0 => by
      simp only [pow_zero, Nat.mul_one, Nat.one_mul, goodCount]
      exact (List.length_filter_le _ _).trans (wordsOfLen_length _).le
  | r + 1 => by
      have h1 := corr_count_step M r
      have h2 := goodCount_bound r
      have hc : 2 ^ cut M (r + 1) = 2 ^ cut M r * 2 ^ (cut M (r + 1) - cut M r) := by
        rw [← Nat.pow_add]; congr 1; have := cut_le_succ M r; omega
      calc goodCount M (r + 1) * 8 ^ (r + 1) = 8 * goodCount M (r + 1) * 8 ^ r := by ring
        _ ≤ 7 * goodCount M r * 2 ^ (cut M (r + 1) - cut M r) * 8 ^ r :=
            Nat.mul_le_mul_right _ h1
        _ = 7 * 2 ^ (cut M (r + 1) - cut M r) * (goodCount M r * 8 ^ r) := by ring
        _ ≤ 7 * 2 ^ (cut M (r + 1) - cut M r) * (7 ^ r * 2 ^ cut M r) :=
            Nat.mul_le_mul_left _ h2
        _ = 7 ^ (r + 1) * 2 ^ cut M (r + 1) := by rw [hc]; ring

/-- Main Theorem 1 (independent slices): the probability that `M` answers `oddParityLang`
correctly on the first `r` slices of the sparse sequence is at most `(7 / 8) ^ r`. -/
theorem measure_allCorr_le (r : Nat) :
    oracleMeasure {ω | AllCorr M r ω} ≤ (7 / 8 : ℝ≥0∞) ^ r := by
  rw [measure_of_dependsBelow _ _ (allCorr_dependsBelow M r)]
  have h : ((goodCount M r * 8 ^ r : Nat) : ℝ≥0∞) ≤ ((7 ^ r * 2 ^ cut M r : Nat) : ℝ≥0∞) := by
    exact_mod_cast goodCount_bound M r
  push_cast at h
  change (goodCount M r : ℝ≥0∞) * 2⁻¹ ^ cut M r ≤ (7 / 8 : ℝ≥0∞) ^ r
  have h8 : (8 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have h8' : (8 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ cut M r ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2' : (2 : ℝ≥0∞) ^ cut M r ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff h2 h2', div_eq_mul_inv, mul_pow,
    ← ENNReal.inv_pow]
  calc (goodCount M r : ℝ≥0∞) = goodCount M r * 8 ^ r * (8 ^ r)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h8 h8', mul_one]
    _ ≤ 7 ^ r * 2 ^ cut M r * (8 ^ r)⁻¹ := by gcongr
    _ = 7 ^ r * (8 ^ r)⁻¹ * 2 ^ cut M r := by ring

/-- `7 / 8 < 1` in `ℝ≥0∞`. -/
theorem seven_eighths_lt_one : (7 / 8 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Measure zero for a fixed machine: `M` decides `oddParityLang ω` only for a null set
of `ω`. -/
theorem measure_machine_decides_null :
    oracleMeasure {ω | ∀ x, sigmaAccept M (oracleOf ω) x = oddParityLang ω x} = 0 := by
  have hle : ∀ r, oracleMeasure {ω | ∀ x, sigmaAccept M (oracleOf ω) x = oddParityLang ω x} ≤
      (7 / 8 : ℝ≥0∞) ^ r := fun r =>
    (measure_mono (by intro ω hω j _; exact hω _)).trans (measure_allCorr_le M r)
  exact le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one seven_eighths_lt_one) hle) (by simp)

/-! ## Section 5: Countable Union and the Probability-One Separation -/

/-- With probability one, `oddParityLang ω ∉ PH^ω`: countably many machines, each succeeding
only on a null set. -/
theorem measure_inPHA_null :
    oracleMeasure {ω | InPHA (oracleOf ω) (oddParityLang ω)} = 0 := by
  have hsub : {ω | InPHA (oracleOf ω) (oddParityLang ω)} ⊆
      ⋃ M : SigmaMachine, {ω | ∀ x, sigmaAccept M (oracleOf ω) x = oddParityLang ω x} := by
    rintro ω ⟨k, M, _, hM⟩
    exact Set.mem_iUnion.mpr ⟨M, hM⟩
  exact measure_mono_null hsub (measure_iUnion_null (fun M => measure_machine_decides_null M))

/-- In a probability space, a set whose complement is null has measure one. -/
theorem measure_eq_one_of_compl_null {s : Set (Nat → Bool)} (h : oracleMeasure sᶜ = 0) :
    oracleMeasure s = 1 := by
  apply le_antisymm prob_le_one
  have := measure_union_le (μ := oracleMeasure) s sᶜ
  rwa [Set.union_compl_self, measure_univ, h, add_zero] at this

/-- **Cai 1989 (Main Theorem 2).** With probability one over a uniformly random oracle `ω`,
Cai's parity language is in `PSPACE^ω` but not in `PH^ω`. -/
theorem cai89_random_oracle_pspace_neq_ph_ae :
    oracleMeasure {ω | InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
      ¬ InPHA (oracleOf ω) (oddParityLang ω)} = 1 := by
  apply measure_eq_one_of_compl_null
  have hset : {ω | InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
      ¬ InPHA (oracleOf ω) (oddParityLang ω)}ᶜ = {ω | InPHA (oracleOf ω) (oddParityLang ω)} := by
    ext ω; simp [oddParityLang_inCounterPSPACE ω]
  rw [hset]; exact measure_inPHA_null

/-- Almost-everywhere form of the main theorem. -/
theorem cai89_ae_separation :
    ∀ᵐ ω ∂oracleMeasure, InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
      ¬ InPHA (oracleOf ω) (oddParityLang ω) := by
  rw [ae_iff]
  have hset : {ω | ¬(InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
      ¬ InPHA (oracleOf ω) (oddParityLang ω))} = {ω | InPHA (oracleOf ω) (oddParityLang ω)} := by
    ext ω; simp [oddParityLang_inCounterPSPACE ω]
  rw [hset]; exact measure_inPHA_null

/-! ## Section 6: Consequences -/

/-- Existence of a separating oracle (Furst–Saxe–Sipser / Yao / Håstad): some oracle `A` has a
language in `PSPACE^A` outside `PH^A`. -/
theorem exists_oracle_pspace_not_subset_ph :
    ∃ ω : Nat → Bool, ∃ L : Word → Bool,
      InCounterPSPACEA (oracleOf ω) L ∧ ¬ InPHA (oracleOf ω) L := by
  have h := cai89_random_oracle_pspace_neq_ph_ae
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero (μ := oracleMeasure) (by rw [h]; exact one_ne_zero)
  exact ⟨ω, oddParityLang ω, hω⟩

/-- Published relativized polynomial time is contained in `Σ_0^{P,A} ⊆ PH^A`. -/
theorem inPA_imp_inPHA {A L : Word → Bool} (h : OracleComplexityClasses.InPA A L) :
    InPHA A L := by
  obtain ⟨e, c, k, h⟩ := h
  refine ⟨0, ⟨0, e, 0, 0, c, k⟩, rfl, fun x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := h x
  simp only [sigmaAccept, SigmaMachine.qeval, SigmaMachine.fuel, hb]
  cases L x <;> rfl

/-- Published relativized nondeterministic polynomial time is contained in
`Σ_1^{P,A} ⊆ PH^A`. -/
theorem inNPA_imp_inPHA {A L : Word → Bool} (h : OracleComplexityClasses.InNPA A L) :
    InPHA A L := by
  obtain ⟨eV, cV, kV, cw, kw, h⟩ := h
  refine ⟨1, ⟨1, eV, cw, kw, cV, kV⟩, rfl, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [h x]
  simp only [sigmaAccept, SigmaMachine.qeval, SigmaMachine.witBound, SigmaMachine.fuel, ite_true,
    List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]

/-- With probability one, `P^ω ≠ PSPACE^ω`: some language in `PSPACE^ω` is not in the published
class `InPA`. -/
theorem cai89_random_oracle_p_neq_pspace :
    oracleMeasure {ω | ∃ L : Word → Bool, InCounterPSPACEA (oracleOf ω) L ∧
      ¬ OracleComplexityClasses.InPA (oracleOf ω) L} = 1 := by
  apply le_antisymm prob_le_one
  rw [← cai89_random_oracle_pspace_neq_ph_ae]
  exact measure_mono (fun ω h => ⟨oddParityLang ω, h.1, fun hp => h.2 (inPA_imp_inPHA hp)⟩)

/-- With probability one, `NP^ω ≠ PSPACE^ω`: some language in `PSPACE^ω` is not in the
published class `InNPA`. -/
theorem cai89_random_oracle_np_neq_pspace :
    oracleMeasure {ω | ∃ L : Word → Bool, InCounterPSPACEA (oracleOf ω) L ∧
      ¬ OracleComplexityClasses.InNPA (oracleOf ω) L} = 1 := by
  apply le_antisymm prob_le_one
  rw [← cai89_random_oracle_pspace_neq_ph_ae]
  exact measure_mono (fun ω h => ⟨oddParityLang ω, h.1, fun hp => h.2 (inNPA_imp_inPHA hp)⟩)

end PNP.Cai89RandomOraclePSPACEvsPHTheorem
