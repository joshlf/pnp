/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BLW94AlgorithmicRandomnessCore

/-!
# Book–Lutz–Wagner (1994) Probability vs. Randomness Core & Flagship Theorems

Core theorem module for Ronald V. Book, Jack H. Lutz, and Klaus W. Wagner (1994),
*"An observation on probability versus randomness with applications to complexity classes"*,
*Mathematical Systems Theory* **27**(3):201–209, May 1994 (`doi:10.1007/bf01578842`).

## Contents

1. **Cantor Compactness, Finite-Prefix Density & Kučera's Shift-Null Theorem:**
   Proves binary-tree compactness on `{0,1}^∞` (`cantor_compactness`), equivalence of classical
   and effective measure zero for effective `Π⁰_1` classes
   (`effectivePi01_hasMeasureZero_iff_effective`), elementary rational finite-prefix density
   (`finite_prefix_density`), Kolmogorov's 0-1 lemma for finite-variation closures
   (`hasFullMeasure_of_closed_subset_not_null`), and Kučera's shift-null theorem
   (`kucera_shift_null_effective`).
2. **Flagship Theorem 1 (`blw94_prob_one_iff_contains_random` & `blw94_prob_one_iff_all_random`):**
   Every finite-variation invariant effective `Σ⁰_2` oracle class satisfies `μ(𝒞) = 1` iff `𝒞`
   contains an algorithmically random oracle `R` (and iff every random oracle lies in `𝒞` when `𝒞`
   is also closed under prefix shifts).
3. **Constructive Rational Chernoff Amplification & Exact Lazy Oracle Simulation:**
   Elementary `(8/9)^6 < 1/2` moment-method amplification for `BPP`, Borel–Cantelli computable
   Martin-Löf error tests (`inBPP_subset_oracleInP_of_random`, `inBPP_subset_almostP`), and the
   exact natural-number coin-to-cylinder correspondence for lazy prefix-oracle simulation
   (`lazySimLoop_count_exact`, `lazySim_accepts_count_exact`), feeding `ALMOST(P) = BPP`,
   `ALMOST(NP)`/`PH`/`PSPACE` lifting, and random-oracle `P = NP` characterizations in
   `PNP.BLW94AlmostClassesCore`.
-/

namespace PNP.BLW94

open scoped BigOperators

/-! ## Section 1: Cantor Compactness, Finite-Prefix Density & Kučera's Shift-Null Theorem -/

/-- Decidable check whether a finite list of prefixes `ps` covers every sequence in `{0,1}^∞`. -/
def listCoversAll (ps : List Prefix) : Bool :=
  let M := ps.foldl (fun acc u => max acc u.length) 0
  (allWordsOfLen M).all (fun w => listCoversWord ps w)

/-- Soundness and completeness of `listCoversAll`. -/
theorem listCoversAll_iff (ps : List Prefix) :
    listCoversAll ps = true ↔ ∀ A : Seq, ∃ p ∈ ps, A ∈ Cyl p := by
  set M := ps.foldl (fun acc u => max acc u.length) 0
  unfold listCoversAll
  simp only [List.all_eq_true]
  constructor
  · intro h A
    have hw : takeSeq A M ∈ allWordsOfLen M :=
      (mem_allWordsOfLen_iff M _).mpr (takeSeq_length A M)
    obtain ⟨p, hp, hpre⟩ := (listCoversWord_iff ps _).mp (h _ hw)
    exact ⟨p, hp, cyl_subset_of_prefix hpre (mem_cyl_takeSeq A M)⟩
  · intro h w hw
    have hwL : w.length = M := (mem_allWordsOfLen_iff M w).mp hw
    obtain ⟨p, hp, hAp⟩ := h (ofPrefix w)
    have hpL : p.length ≤ M := foldl_max_ge_mem ps 0 hp
    rcases (cyl_inter_nonempty_iff p w).mp ⟨ofPrefix w, hAp, ofPrefix_mem_cyl w⟩ with hpw | hwp
    · exact (listCoversWord_iff ps w).mpr ⟨p, hp, hpw⟩
    · obtain ⟨t, ht⟩ := hwp
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length ht; simp [hwL] at this; omega)
      subst ht0; simp at ht; subst ht
      exact (listCoversWord_iff ps w).mpr ⟨w, hp, List.prefix_refl _⟩

/-- **Cantor Space Compactness (König's Lemma on `{0,1}^∞`):**
Every open cover `U : PrefixTest` of all of Cantor space has a finite subcover `N`. -/
theorem cantor_compactness (U : PrefixTest) (hcov : ∀ A : Seq, InOpen U A) :
    ∃ N : Nat, ∀ A : Seq, ∃ i < N, ∃ w, U i = some w ∧ A ∈ Cyl w := by
  by_contra hno
  push Not at hno
  have hbad : ∀ w : Prefix, (∀ N, ∃ A ∈ Cyl w, ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u) →
      ∃ b : Bool, ∀ N, ∃ A ∈ Cyl (w ++ [b]), ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u := by
    intro w hw
    by_contra hboth
    push Not at hboth
    obtain ⟨N₁, h1⟩ := hboth false
    obtain ⟨N₂, h2⟩ := hboth true
    obtain ⟨A, hAw, hA⟩ := hw (max N₁ N₂)
    cases hAb : A w.length
    · have hAF : A ∈ Cyl (w ++ [false]) := by
        intro i hi
        by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]; exact hAw i hlt
        · have heq : i = w.length := by simp at hi; omega
          subst heq; simp [hAb]
      obtain ⟨i, hi, u, hUi, hAu⟩ := h1 A hAF
      exact hA i (lt_of_lt_of_le hi (le_max_left _ _)) u hUi hAu
    · have hAT : A ∈ Cyl (w ++ [true]) := by
        intro i hi
        by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]; exact hAw i hlt
        · have heq : i = w.length := by simp at hi; omega
          subst heq; simp [hAb]
      obtain ⟨i, hi, u, hUi, hAu⟩ := h2 A hAT
      exact hA i (lt_of_lt_of_le hi (le_max_right _ _)) u hUi hAu
  have hroot : ∀ N, ∃ A ∈ Cyl [], ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u := fun N => by
    obtain ⟨A, hA⟩ := hno N
    exact ⟨A, (fun _ hi => by cases hi), hA⟩
  let nextW : {w : Prefix // ∀ N, ∃ A ∈ Cyl w, ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u} →
      {w : Prefix // ∀ N, ∃ A ∈ Cyl w, ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u} :=
    fun ⟨w, hw⟩ =>
      let b := Classical.choose (hbad w hw)
      ⟨w ++ [b], Classical.choose_spec (hbad w hw)⟩
  let chain : Nat → {w : Prefix // ∀ N, ∃ A ∈ Cyl w, ∀ i < N, ∀ u, U i = some u → A ∉ Cyl u} :=
    Nat.rec ⟨[], hroot⟩ (fun _ cur => nextW cur)
  have hlen : ∀ n, (chain n).1.length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show ((chain n).1 ++ [_]).length = n + 1; simp [ih]
  have hpref : ∀ n, (chain n).1 <+: (chain (n + 1)).1 := fun n => List.prefix_append _ _
  have hpref_le : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := by
    intro m n hmn; induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hpref _)
  let R : Seq := fun i => (chain (i + 1)).1.getD i false
  have hR_cyl : ∀ n, R ∈ Cyl (chain n).1 := by
    intro n i hi
    have hi' : i < n := by rwa [hlen n] at hi
    obtain ⟨t, ht⟩ := hpref_le (Nat.succ_le_of_lt hi')
    have hli : i < (chain (i + 1)).1.length := by rw [hlen (i + 1)]; omega
    show (chain (i + 1)).1.getD i false = (chain n).1[i]'hi
    simp only [List.getD, List.getElem?_eq_getElem hli, Option.getD_some]
    have hget : (chain n).1[i]'hi = (chain (i + 1)).1[i]'hli := by
      have : (chain n).1[i]'hi = ((chain (i + 1)).1 ++ t)[i]'(ht ▸ hi) := by
        congr 1; exact ht.symm
      rw [this, List.getElem_append_left hli]
    exact hget.symm
  obtain ⟨k, u, hUk, hRu⟩ := hcov R
  have heq : u = (chain u.length).1 := by
    have h1 := (mem_cyl_iff_takeSeq R u).mp hRu
    have h2 := (mem_cyl_iff_takeSeq R (chain u.length).1).mp (hR_cyl u.length)
    rw [hlen u.length] at h2
    exact h1.symm.trans h2
  obtain ⟨A, hA, hAnot⟩ := (chain u.length).2 (k + 1)
  rw [← heq] at hA
  exact hAnot k (Nat.lt_succ_self k) u hUk hA

/-- Exact integer check whether the sum of `cylMeasure w` over `F` is at most `2 ^ (-k)`. -/
def sumMeasureLePow2 (F : List Prefix) (k : Nat) : Bool :=
  let L : Nat := F.foldl (fun (acc : Nat) w => max acc w.length) k
  let num : Nat := F.foldl (fun (acc : Nat) w => acc + 2 ^ (L - w.length)) 0
  decide (num ≤ 2 ^ (L - k))

/-- Exact specification of `sumMeasureLePow2`. -/
theorem sumMeasureLePow2_iff (F : List Prefix) (k : Nat) :
    sumMeasureLePow2 F k = true ↔
      (F.map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
  set L := F.foldl (fun acc w => max acc w.length) k
  have hLk : k ≤ L := foldl_max_ge_init F k
  have hfold : ∀ (G : List Prefix) (acc : Nat),
      G.foldl (fun a w => a + 2 ^ (L - w.length)) acc =
        acc + (G.map (fun w => (2 : Nat) ^ (L - w.length))).sum := by
    intro G; induction G with
    | nil => intro acc; simp
    | cons w ws ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; omega
  have hscale : ∀ (G : List Prefix), (∀ w ∈ G, w.length ≤ L) →
      (G.map cylMeasure).sum * (2 ^ L : ℚ) =
        (((G.map (fun w => (2 : Nat) ^ (L - w.length))).sum : Nat) : ℚ) := by
    intro G hG; induction G with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Nat.cast_add]
      rw [ih (fun u hu => hG u (List.mem_cons_of_mem _ hu))]
      congr 1
      have hwL : w.length ≤ L := hG w (List.mem_cons_self ..)
      unfold cylMeasure
      have hpow : (2 : ℚ) ^ L = (2 : ℚ) ^ (L - w.length) * (2 : ℚ) ^ w.length := by
        rw [← pow_add, Nat.sub_add_cancel hwL]
      have hne : (2 : ℚ) ^ w.length ≠ 0 := by positivity
      rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hne]
  have hF_le : ∀ w ∈ F, w.length ≤ L := fun w hw => foldl_max_ge_mem F k hw
  unfold sumMeasureLePow2
  simp only [decide_eq_true_eq]
  change F.foldl (fun acc w => acc + 2 ^ (L - w.length)) 0 ≤ 2 ^ (L - k) ↔ _
  rw [hfold F 0, zero_add]
  have hposL : (0 : ℚ) < (2 ^ L : ℚ) := by positivity
  have hpowk : ((1 : ℚ) / (2 ^ k : ℚ)) * (2 ^ L : ℚ) = ((2 ^ (L - k) : Nat) : ℚ) := by
    have h1 : (2 : ℚ) ^ L = (2 : ℚ) ^ (L - k) * (2 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hLk]
    have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [h1, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hne]
  constructor
  · intro h
    have hq : (((F.map (fun w => (2 : Nat) ^ (L - w.length))).sum : Nat) : ℚ) ≤
        ((2 ^ (L - k) : Nat) : ℚ) := Nat.cast_le.mpr h
    rw [← hscale F hF_le, ← hpowk] at hq
    exact le_of_mul_le_mul_right hq hposL
  · intro h
    have hq : (F.map cylMeasure).sum * (2 ^ L : ℚ) ≤ ((1 : ℚ) / (2 ^ k : ℚ)) * (2 ^ L : ℚ) :=
      mul_le_mul_of_nonneg_right h (le_of_lt hposL)
    rw [hscale F hF_le, hpowk] at hq
    exact Nat.cast_le.mp hq

/-- Effective `Π⁰_1` class: a closed subset `S ⊆ {0,1}^∞` whose complement `Sᶜ` is generated by a
computable `PrefixTest`. -/
def IsEffectivePi01 (S : Set Seq) : Prop :=
  ∃ U : PrefixTest, IsComputablePrefixTest U ∧ ∀ A : Seq, A ∈ S ↔ ¬ InOpen U A

/-- Effective `Σ⁰_2` class: a countable union of effective `Π⁰_1` classes. -/
def IsEffectiveSigma02 (𝒞 : Set Seq) : Prop :=
  ∃ S : Nat → Set Seq, (∀ e, IsEffectivePi01 (S e)) ∧ 𝒞 = ⋃ e, S e

/-- `PrimrecPred` for prefix relation `p <+: w` on `Prefix × Prefix`. -/
theorem primrec_isPrefixPred : PrimrecRel ((· <+: ·) : Prefix → Prefix → Prop) := by
  have hlen : PrimrecPred (fun pw : Prefix × Prefix => pw.1.length ≤ pw.2.length) :=
    Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have htake : PrimrecPred (fun pw : Prefix × Prefix => pw.1 = pw.2.take pw.1.length) :=
    Primrec.eq.comp Primrec.fst (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  exact (PrimrecPred.and hlen htake).of_eq fun pw => by
    rcases pw with ⟨p, w⟩
    constructor
    · rintro ⟨hle, heq⟩
      refine ⟨w.drop p.length, ?_⟩
      dsimp only at heq ⊢
      nth_rw 1 [heq]
      exact List.take_append_drop p.length w
    · rintro ⟨t, ht⟩
      dsimp only at ht ⊢
      rw [← ht]
      exact ⟨by simp, by simp⟩

/-- `Primrec₂` for `listCoversWord`. -/
theorem primrec_listCoversWord : Primrec₂ listCoversWord := by
  have hrel : PrimrecRel (fun (ps : List Prefix) (w : Prefix) => ∃ p ∈ ps, p <+: w) :=
    PrimrecRel.exists_mem_list primrec_isPrefixPred
  exact (Primrec.ite hrel (Primrec.const true) (Primrec.const false)).of_eq fun q => by
    rcases q with ⟨ps, w⟩
    by_cases h : ∃ p ∈ ps, p <+: w
    · simp only [h, ↓reduceIte]
      exact ((listCoversWord_iff ps w).mpr h).symm
    · have hf : listCoversWord ps w = false :=
        Bool.eq_false_iff.mpr fun ht => h ((listCoversWord_iff ps w).mp ht)
      simp only [h, ↓reduceIte, hf]

/-- `Primrec` for `listCoversAll`. -/
theorem primrec_listCoversAll : Primrec listCoversAll := by
  have hM : Primrec (fun ps : List Prefix => ps.foldl (fun acc u => max acc u.length) 0) :=
    Primrec.list_foldl (α := List Prefix) (β := Prefix) (σ := Nat)
      (f := id) (g := fun _ => 0) (h := fun _ au => max au.1 au.2.length)
      Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
  have hrel : PrimrecPred (fun ps : List Prefix =>
      ∀ w ∈ allWordsOfLen (ps.foldl (fun acc u => max acc u.length) 0),
        listCoversWord ps w = true) :=
    (PrimrecRel.forall_mem_list (α := Prefix) (β := List Prefix)
      (R := fun w ps => listCoversWord ps w = true)
      (Primrec.eq.comp (primrec_listCoversWord.comp Primrec.snd Primrec.fst) (Primrec.const true))).comp
      (primrec_allWordsOfLen.comp hM) Primrec.id
  exact (Primrec.ite hrel (Primrec.const true) (Primrec.const false)).of_eq fun ps => by
    unfold listCoversAll
    split_ifs with h
    · exact (List.all_eq_true.mpr h).symm
    · exact (Bool.eq_false_iff.mpr fun ht => h (List.all_eq_true.mp ht)).symm

/-- `Primrec₂` for `sumMeasureLePow2`. -/
theorem primrec_sumMeasureLePow2 : Primrec₂ sumMeasureLePow2 := by
  have hL : Primrec (fun p : List Prefix × Nat =>
      p.1.foldl (fun acc w => max acc w.length) p.2) :=
    Primrec.list_foldl (α := List Prefix × Nat) (β := Prefix) (σ := Nat)
      (f := Prod.fst) (g := Prod.snd) (h := fun _ aw => max aw.1 aw.2.length)
      Primrec.fst Primrec.snd
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
  have hnum : Primrec (fun p : List Prefix × Nat =>
      let L := p.1.foldl (fun acc w => max acc w.length) p.2
      p.1.foldl (fun acc w => acc + 2 ^ (L - w.length)) 0) :=
    Primrec.list_foldl (α := List Prefix × Nat) (β := Prefix) (σ := Nat)
      (f := Prod.fst) (g := fun _ => 0)
      (h := fun p aw => aw.1 + 2 ^ (p.1.foldl (fun acc w => max acc w.length) p.2 - aw.2.length))
      Primrec.fst (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (primrec_nat_pow.comp (Primrec.const 2)
          (Primrec.nat_sub.comp (hL.comp Primrec.fst)
            (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))))
  have hrhs : Primrec (fun p : List Prefix × Nat =>
      2 ^ (p.1.foldl (fun acc w => max acc w.length) p.2 - p.2)) :=
    primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp hL Primrec.snd)
  exact (Primrec.ite (Primrec.nat_le.comp hnum hrhs) (Primrec.const true) (Primrec.const false)).of_eq
    fun p => by
      unfold sumMeasureLePow2
      by_cases h : p.1.foldl (fun acc w => acc + 2 ^ (p.1.foldl (fun acc w => max acc w.length) p.2 - w.length)) 0 ≤
          2 ^ (p.1.foldl (fun acc w => max acc w.length) p.2 - p.2)
      · simp only [h, ↓reduceIte, decide_true]
      · simp only [h, ↓reduceIte, decide_false]

/-- Helper: extracts a total `Computable U` from `IsComputablePrefixTest U`. -/
theorem computable_of_isComputablePrefixTest {U : PrefixTest} (hU : IsComputablePrefixTest U) :
    Computable U := by
  obtain ⟨cU, hcU⟩ := hU
  have h1 : Computable (fun n => encodeOptPrefix (U n)) := by
    have hp : Nat.Partrec (fun n => Part.some (encodeOptPrefix (U n))) :=
      Nat.Partrec.Code.exists_code.mpr ⟨cU, funext hcU⟩
    exact Partrec.nat_iff.mpr hp
  exact (primrec_decodeOptPrefix.to_comp.comp h1).of_eq fun n => by simp

/-- Helper: partial sum of `optCylMeasure (l[i]?)` never exceeds `(l.map cylMeasure).sum`. -/
theorem partialMeasure_list_le (l : List Prefix) (m : Nat) :
    partialMeasure (fun i => l[i]?) m ≤ (l.map cylMeasure).sum := by
  unfold partialMeasure
  induction l generalizing m with
  | nil => simp [optCylMeasure]
  | cons x xs ih =>
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact List.sum_nonneg fun q hq => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hq; exact cylMeasure_nonneg w
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons,
        List.sum_cons]
      have hih := ih m
      have h0 : optCylMeasure (some x) = cylMeasure x := rfl
      rw [h0]
      linarith

/-- Helper: `Computable` for `(List.range N).filterMap U` when `U : PrefixTest` is `Computable`. -/
theorem computable_range_filterMap {U : PrefixTest} (hU : Computable U) :
    Computable (fun N : Nat => (List.range N).filterMap U) := by
  have hcode : Computable (fun N : Nat =>
      Nat.rec (motive := fun _ => List Nat) ([] : List Nat)
        (fun i acc =>
          cond (decide (encodeOptPrefix (U i) = 0)) acc (acc ++ [encodeOptPrefix (U i) - 1])) N) := by
    have hUenc : Computable (fun i : Nat => encodeOptPrefix (U i)) :=
      primrec_encodeOptPrefix.to_comp.comp hU
    have hbeq0 : Primrec (fun n : Nat => decide (n = 0)) :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const true) (Primrec.const false)).of_eq fun n => by
        by_cases h : n = 0 <;> simp [h]
    have hcond : Computable (fun q : Nat × Nat × List Nat => decide (encodeOptPrefix (U q.2.1) = 0)) :=
      hbeq0.to_comp.comp (hUenc.comp (Computable.fst.comp Computable.snd))
    have hsub : Computable (fun q : Nat × Nat × List Nat => encodeOptPrefix (U q.2.1) - 1) :=
      Primrec.nat_sub.to_comp.comp (hUenc.comp (Computable.fst.comp Computable.snd)) (Computable.const 1)
    have happ : Computable (fun q : Nat × Nat × List Nat => q.2.2 ++ [encodeOptPrefix (U q.2.1) - 1]) :=
      Primrec.list_append.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp hsub (Computable.const ([] : List Nat)))
    have hstep : Computable (fun q : Nat × Nat × List Nat =>
        cond (decide (encodeOptPrefix (U q.2.1) = 0)) q.2.2 (q.2.2 ++ [encodeOptPrefix (U q.2.1) - 1])) :=
      Computable.cond hcond (Computable.snd.comp Computable.snd) happ
    exact @Computable.nat_rec Nat (List Nat) _ _
      id (fun _ => ([] : List Nat))
      (fun _ p => cond (decide (encodeOptPrefix (U p.1) = 0)) p.2 (p.2 ++ [encodeOptPrefix (U p.1) - 1]))
      Computable.id (Computable.const ([] : List Nat)) (Computable.to₂ hstep)
  have hdecList : Primrec (fun l : List Nat => l.map natToWord) :=
    Primrec.list_map Primrec.id (Primrec₂.mk (f := fun (_ : List Nat) (n : Nat) => natToWord n)
      (primrec_natToWord.comp Primrec.snd))
  refine (hdecList.to_comp.comp hcode).of_eq fun N => ?_
  induction N with
  | zero => rfl
  | succ n ih =>
    let step : Nat → List Nat → List Nat := fun i acc =>
      cond (decide (encodeOptPrefix (U i) = 0)) acc (acc ++ [encodeOptPrefix (U i) - 1])
    change (step n (Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n)).map natToWord =
      (List.range (n + 1)).filterMap U
    change (Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n).map natToWord =
      (List.range n).filterMap U at ih
    rw [List.range_succ, List.filterMap_append]
    cases hUn : U n with
    | none =>
      have hst : step n (Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n) =
          Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n := by
        simp [step, hUn, encodeOptPrefix]
      rw [hst, ih]
      simp [hUn]
    | some w =>
      have hst : step n (Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n) =
          Nat.rec (motive := fun _ => List Nat) ([] : List Nat) step n ++ [wordToNat w] := by
        simp [step, hUn, encodeOptPrefix]
      rw [hst, List.map_append, ih]
      simp [hUn, natToWord_wordToNat]

/-- Helper: `Computable` for `List.map U` when `U : Nat → Option Prefix` is `Computable`. -/
theorem computable_list_map_prefixTest {U : PrefixTest} (hU : Computable U) :
    Computable (fun l : List Nat => l.map U) := by
  have hUenc : Computable (fun a : Nat => encodeOptPrefix (U a)) :=
    primrec_encodeOptPrefix.to_comp.comp hU
  have hcode : Computable (fun l : List Nat =>
      Nat.rec (motive := fun _ => List Nat) ([] : List Nat)
        (fun i acc => acc ++ [encodeOptPrefix (U (l.getD i 0))]) l.length) := by
    have hget : Computable (fun q : List Nat × Nat × List Nat => q.1.getD q.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hstep : Computable (fun q : List Nat × Nat × List Nat =>
        q.2.2 ++ [encodeOptPrefix (U (q.1.getD q.2.1 0))]) :=
      Primrec.list_append.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (hUenc.comp hget) (Computable.const ([] : List Nat)))
    exact @Computable.nat_rec (List Nat) (List Nat) _ _
      List.length (fun _ => ([] : List Nat))
      (fun l p => p.2 ++ [encodeOptPrefix (U (l.getD p.1 0))])
      Primrec.list_length.to_comp (Computable.const ([] : List Nat)) (Computable.to₂ hstep)
  have hdecList : Primrec (fun l : List Nat => l.map decodeOptPrefix) :=
    Primrec.list_map Primrec.id (Primrec₂.mk (f := fun (_ : List Nat) (n : Nat) => decodeOptPrefix n)
      (primrec_decodeOptPrefix.comp Primrec.snd))
  refine (hdecList.to_comp.comp hcode).of_eq fun l => ?_
  have hgen : ∀ k ≤ l.length,
      (Nat.rec (motive := fun _ => List Nat) ([] : List Nat)
        (fun i acc => acc ++ [encodeOptPrefix (U (l.getD i 0))]) k).map decodeOptPrefix =
      (l.take k).map U := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      dsimp only
      rw [List.map_append, ih (Nat.le_of_succ_le hk), List.map_cons, List.map_nil,
        decodeOptPrefix_encodeOptPrefix]
      have hlt : k < l.length := by omega
      have hget : l.getD k 0 = l[k]'hlt := by
        simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      have htake : l.take (k + 1) = l.take k ++ [l[k]'hlt] := List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.map_singleton]
  simpa [List.take_length] using hgen l.length (le_refl _)

/-- Helper: elementary Archimedean bound on `ℚ` without extra imports. -/
theorem exists_nat_gt_rat (q : ℚ) : ∃ n : Nat, q < (n : ℚ) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hle : q ≤ (q.num.natAbs : ℚ) := by
    have hnum_int : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
    have hnum : (q.num : ℚ) ≤ ((q.num.natAbs : Int) : ℚ) := Int.cast_le.mpr hnum_int
    rw [Int.cast_natCast] at hnum
    have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
    have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := by positivity
    have hqdiv : (q.num : ℚ) / (q.den : ℚ) ≤ (q.num.natAbs : ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rwa [Rat.num_div_den] at hqdiv
  push_cast; linarith

/-- **Constructive Compactness Theorem (`effectivePi01_hasMeasureZero_iff_effective`):**
For every effective `Π⁰_1` class `S`, classical Cantor measure zero is equivalent to effective
Martin-Löf measure zero! -/
theorem effectivePi01_hasMeasureZero_iff_effective {S : Set Seq} (hPi : IsEffectivePi01 S) :
    HasMeasureZero S ↔ EffectiveMeasureZero S := by
  refine ⟨?_, effectiveMeasureZero_implies_hasMeasureZero⟩
  intro hZero
  obtain ⟨U, hUcomp, hSdef⟩ := hPi
  have hcompU : Computable U := computable_of_isComputablePrefixTest hUcomp
  let checkPair : Nat → Nat → Bool := fun k m =>
    let F := ((Encodable.decode (α := List Nat) (Nat.unpair m).1).getD []).map natToWord
    let N := (Nat.unpair m).2
    sumMeasureLePow2 F k && listCoversAll (F ++ (List.range N).filterMap U)
  have hcomp_check : Computable₂ checkPair := by
    have hdecL : Primrec (fun n : Nat => (Encodable.decode (α := List Nat) n).getD []) :=
      Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List Nat))
    have hF : Computable (fun p : Nat × Nat =>
        ((Encodable.decode (α := List Nat) (Nat.unpair p.2).1).getD []).map natToWord) :=
      ((Primrec.list_map Primrec.id
          (Primrec₂.mk (f := fun (_ : List Nat) (n : Nat) => natToWord n)
            (primrec_natToWord.comp Primrec.snd))).comp
        (hdecL.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
    have hN : Computable (fun p : Nat × Nat => (Nat.unpair p.2).2) :=
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
    have hfilt : Computable (fun N : Nat => (List.range N).filterMap U) :=
      computable_range_filterMap hcompU
    have hsum : Computable (fun p : Nat × Nat =>
        sumMeasureLePow2 (((Encodable.decode (α := List Nat) (Nat.unpair p.2).1).getD []).map natToWord) p.1) :=
      primrec_sumMeasureLePow2.to_comp.comp hF Computable.fst
    have hcovB : Computable (fun p : Nat × Nat =>
        listCoversAll ((((Encodable.decode (α := List Nat) (Nat.unpair p.2).1).getD []).map natToWord) ++
          (List.range (Nat.unpair p.2).2).filterMap U)) :=
      primrec_listCoversAll.to_comp.comp (Primrec.list_append.to_comp.comp hF (hfilt.comp hN))
    exact Computable.to₂ ((Primrec.dom_bool₂ Bool.and).to_comp.comp hsum hcovB)
  have hex : ∀ k : Nat, ∃ m : Nat, checkPair k m = true := by
    intro k
    obtain ⟨C, hCb, hCcov⟩ := hZero k
    let comb : PrefixTest := fun n => if n % 2 = 0 then C (n / 2) else U (n / 2)
    have hcomb_cov : ∀ A : Seq, InOpen comb A := by
      intro A
      by_cases hAS : A ∈ S
      · obtain ⟨i, w, hCi, hAw⟩ := hCcov A hAS
        exact ⟨2 * i, w, by simp [comb, hCi], hAw⟩
      · have hAU : InOpen U A := not_not.mp ((hSdef A).not.mp hAS)
        obtain ⟨i, w, hUi, hAw⟩ := hAU
        refine ⟨2 * i + 1, w, ?_, hAw⟩
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2 : (2 * i + 1) / 2 = i := by omega
        simp [comb, h1, h2, hUi]
    obtain ⟨M, hM⟩ := cantor_compactness comb hcomb_cov
    let F := (List.range M).filterMap C
    have hsumF : (F.map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
      have hle : ∀ n, (((List.range n).filterMap C).map cylMeasure).sum = partialMeasure C n := by
        intro n; induction n with
        | zero => simp [partialMeasure]
        | succ n ih =>
          rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih]
          unfold partialMeasure
          rw [Finset.sum_range_succ]
          cases hCn : C n <;> simp [optCylMeasure, hCn]
      rw [hle M]; exact hCb M
    have hcovAll : ∀ A : Seq, ∃ p ∈ F ++ (List.range M).filterMap U, A ∈ Cyl p := by
      intro A
      obtain ⟨j, hj, w, hcomb, hAw⟩ := hM A
      have hdiv : j / 2 < M := lt_of_le_of_lt (Nat.div_le_self j 2) hj
      by_cases heven : j % 2 = 0
      · simp only [comb, heven, ↓reduceIte] at hcomb
        exact ⟨w, List.mem_append_left _ (List.mem_filterMap.mpr ⟨j / 2, List.mem_range.mpr hdiv, hcomb⟩), hAw⟩
      · simp only [comb, heven, ↓reduceIte] at hcomb
        exact ⟨w, List.mem_append_right _ (List.mem_filterMap.mpr ⟨j / 2, List.mem_range.mpr hdiv, hcomb⟩), hAw⟩
    refine ⟨Nat.pair (Encodable.encode (F.map wordToNat)) M, ?_⟩
    have hFdec :
        ((Encodable.decode (α := List Nat) (Encodable.encode (F.map wordToNat))).getD []).map natToWord = F := by
      simp [List.map_map, Function.comp_def, natToWord_wordToNat]
    simp only [checkPair, Nat.unpair_pair, hFdec, Bool.and_eq_true]
    exact ⟨(sumMeasureLePow2_iff F k).mpr hsumF, (listCoversAll_iff _).mpr hcovAll⟩
  let findCode : Nat → Nat := fun k => Nat.find (hex k)
  have hcomp_find : Computable findCode := by
    have hr := Partrec.rfind (p := fun k m => Part.some (checkPair k m)) hcomp_check.partrec
    have hdom : ∀ k, (Nat.rfind (fun m => Part.some (checkPair k m))).Dom := fun k =>
      Nat.rfind_dom.mpr (let ⟨m, hm⟩ := hex k; ⟨m, by simp [hm], fun {_} _ => trivial⟩)
    refine Partrec.of_eq hr fun k => ?_
    have hspec := Nat.rfind_spec (Part.get_mem (hdom k))
    have hval : (Nat.rfind (fun m => Part.some (checkPair k m))).get (hdom k) = findCode k := by
      apply le_antisymm
      · by_contra hgt
        have hlt : findCode k < (Nat.rfind (fun m => Part.some (checkPair k m))).get (hdom k) :=
          lt_of_not_ge hgt
        have hfalse := Nat.rfind_min (Part.get_mem (hdom k)) hlt
        have htrue : checkPair k (findCode k) = true := Nat.find_spec (hex k)
        have hfeq : checkPair k (findCode k) = false := (Part.mem_some_iff.mp hfalse).symm
        rw [htrue] at hfeq; cases hfeq
      · exact Nat.find_min' (hex k) (Part.mem_some_iff.mp hspec).symm
    exact Part.ext' (by simp [hdom k]) (fun _ _ => hval)
  let foundList : Nat → List Prefix := fun k =>
    ((Encodable.decode (α := List Nat) (Nat.unpair (findCode k)).1).getD []).map natToWord
  have hfound_spec : ∀ k, ∃ N : Nat,
      (((foundList k).map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ k : ℚ)) ∧
      (∀ A : Seq, ∃ p ∈ foundList k ++ (List.range N).filterMap U, A ∈ Cyl p) := by
    intro k
    have hspec : checkPair k (findCode k) = true := Nat.find_spec (hex k)
    simp only [checkPair, Bool.and_eq_true] at hspec
    refine ⟨(Nat.unpair (findCode k)).2, ?_, ?_⟩
    · exact (sumMeasureLePow2_iff (foundList k) k).mp hspec.1
    · exact (listCoversAll_iff _).mp hspec.2
  let T : MartinLofTest :=
    { cover := fun k n => (foundList k)[n]?
      bound := fun k N => by
        obtain ⟨_, hsum, _⟩ := hfound_spec k
        exact le_trans (partialMeasure_list_le (foundList k) N) hsum }
  have hcomp_found : Computable foundList := by
    have hdecL : Primrec (fun n : Nat => (Encodable.decode (α := List Nat) n).getD []) :=
      Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List Nat))
    exact ((Primrec.list_map Primrec.id
        (Primrec₂.mk (f := fun (_ : List Nat) (n : Nat) => natToWord n)
          (primrec_natToWord.comp Primrec.snd))).comp
      (hdecL.comp (Primrec.fst.comp Primrec.unpair))).to_comp.comp hcomp_find
  have hTcomp : IsComputableMLTest T := by
    refine isComputableMLTest_of_computable T ?_
    have hcov : Computable (fun p : Nat => T.cover (Nat.unpair p).1 (Nat.unpair p).2) :=
      Primrec.list_getElem?.to_comp.comp
        (hcomp_found.comp (Computable.fst.comp Primrec.unpair.to_comp))
        (Computable.snd.comp Primrec.unpair.to_comp)
    exact primrec_encodeOptPrefix.to_comp.comp hcov
  refine ⟨T, hTcomp, fun A hAS k => ?_⟩
  obtain ⟨N, _, hcov⟩ := hfound_spec k
  obtain ⟨p, hp, hAp⟩ := hcov A
  rcases List.mem_append.mp hp with hpF | hpU
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hpF
    exact ⟨n, (foundList k)[n], List.getElem?_eq_getElem hn, hAp⟩
  · exfalso
    obtain ⟨i, _, hUi⟩ := List.mem_filterMap.mp hpU
    exact (hSdef A).mp hAS ⟨i, p, hUi, hAp⟩

/-! ### Finite-Prefix Density & Kolmogorov 0-1 Lemma -/

/-- Exact conservation of relative measure across all `2 ^ L` prefixes of length `L`. -/
theorem sum_cylRelMeasure_allWords (u : Prefix) (L : Nat) :
    ∑ w ∈ (allWordsOfLen L).toFinset, ((1 : ℚ) / (2 ^ L : ℚ)) * cylRelMeasure u w =
      cylMeasure u := by
  induction L with
  | zero => simp [allWordsOfLen]
  | succ L ih =>
    have hsplit : (allWordsOfLen (L + 1)).toFinset =
        ((allWordsOfLen L).map (· ++ [false])).toFinset ∪
        ((allWordsOfLen L).map (· ++ [true])).toFinset := by
      ext w
      simp only [List.mem_toFinset, Finset.mem_union, List.mem_map, mem_allWordsOfLen_iff]
      constructor
      · intro hlen
        cases hrev : w.reverse with
        | nil =>
          have : w = [] := List.reverse_eq_nil_iff.mp hrev
          subst this; simp at hlen
        | cons b bs =>
          have hw : w = bs.reverse ++ [b] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hbsL : bs.reverse.length = L := by
            have h1 := congrArg List.length hw
            rw [hlen, List.length_append, List.length_singleton] at h1
            omega
          cases b
          · exact Or.inl ⟨bs.reverse, hbsL, hw.symm⟩
          · exact Or.inr ⟨bs.reverse, hbsL, hw.symm⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    have hdisj : Disjoint ((allWordsOfLen L).map (· ++ [false])).toFinset
        ((allWordsOfLen L).map (· ++ [true])).toFinset := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [List.mem_toFinset, List.mem_map] at h1 h2
      obtain ⟨v₁, _, rfl⟩ := h1
      obtain ⟨v₂, _, hEq⟩ := h2
      have := congrArg List.reverse hEq
      simp at this
    rw [hsplit, Finset.sum_union hdisj]
    have hmapF : ((allWordsOfLen L).map (· ++ [false])).toFinset =
        (allWordsOfLen L).toFinset.image (· ++ [false]) := by ext w; simp
    have hmapT : ((allWordsOfLen L).map (· ++ [true])).toFinset =
        (allWordsOfLen L).toFinset.image (· ++ [true]) := by ext w; simp
    rw [hmapF, hmapT,
      Finset.sum_image (fun a _ b _ h => List.append_inj_left' h rfl),
      Finset.sum_image (fun a _ b _ h => List.append_inj_left' h rfl),
      ← Finset.sum_add_distrib]
    calc ∑ v ∈ (allWordsOfLen L).toFinset,
            (((1 : ℚ) / (2 ^ (L + 1) : ℚ)) * cylRelMeasure u (v ++ [false]) +
             ((1 : ℚ) / (2 ^ (L + 1) : ℚ)) * cylRelMeasure u (v ++ [true]))
        = ∑ v ∈ (allWordsOfLen L).toFinset,
            ((1 : ℚ) / (2 ^ L : ℚ)) * cylRelMeasure u v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← mul_add, cylRelMeasure_split, pow_succ]
          have hne : (2 : ℚ) ^ L ≠ 0 := by positivity
          field_simp [hne]
      _ = cylMeasure u := ih

/-- Exact conservation of `relMeasure` across all `2 ^ L` words of length `L`. -/
theorem sum_relMeasure_allWords (V : PrefixTest) (L N : Nat) :
    ∑ w ∈ (allWordsOfLen L).toFinset, ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N =
      partialMeasure V N := by
  unfold relMeasure partialMeasure
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases V i with
  | none => simp [optCylRelMeasure, optCylMeasure]
  | some u => exact sum_cylRelMeasure_allWords u L

/-- For a pairwise-disjoint `V`, `relMeasure V w N ≤ 1` for every prefix `w` and stage `N`. -/
theorem relMeasure_le_one_of_pairwiseDisjoint (V : PrefixTest) (hpd : PairwiseDisjoint V)
    (w : Prefix) (N : Nat) : relMeasure V w N ≤ 1 := by
  let L := max w.length (((List.range N).filterMap V).foldl (fun acc u => max acc u.length) 0)
  have hLw : w.length ≤ L := le_max_left _ _
  have hLu : ∀ i < N, ∀ u, V i = some u → u.length ≤ L := fun i hi u hVi =>
    le_trans (foldl_max_ge_mem _ 0 (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, hVi⟩))
      (le_max_right _ _)
  let extW := (allWordsOfLen (L - w.length)).toFinset
  have hcard : (extW.card : ℚ) = (2 ^ (L - w.length) : ℚ) := by
    rw [List.toFinset_card_of_nodup (allWordsOfLen_nodup (L - w.length)), allWordsOfLen_length]
    norm_cast
  have hsingle : ∀ v : Prefix, v.length = L → relMeasure V v N ≤ 1 := by
    intro v hvL
    unfold relMeasure
    by_cases hex : ∃ i ∈ Finset.range N, ∃ u, V i = some u ∧ u <+: v
    · obtain ⟨i₀, hi₀, u₀, hVi₀, hu₀v⟩ := hex
      have hother : ∀ j ∈ Finset.range N, j ≠ i₀ → optCylRelMeasure (V j) v = 0 := by
        intro j hj hne
        cases hVj : V j with
        | none => rfl
        | some u =>
          have huL : u.length ≤ L := hLu j (Finset.mem_range.mp hj) u hVj
          have hnot1 : ¬ (u <+: v) := fun huv => by
            rcases List.prefix_or_prefix_of_prefix hu₀v huv with h1 | h2
            · exact hpd i₀ j u₀ u hVi₀ hVj hne.symm h1
            · exact hpd j i₀ u u₀ hVj hVi₀ hne h2
          have hnot2 : ¬ (v <+: u) := fun hvu => by
            obtain ⟨t, ht⟩ := hvu
            have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg List.length ht; simp [hvL] at this; omega)
            subst ht0; simp at ht; subst ht
            exact hnot1 (List.prefix_refl _)
          simp [optCylRelMeasure, cylRelMeasure, hnot1, hnot2]
      rw [Finset.sum_eq_single i₀ (fun j hj hne => hother j hj hne) (fun h => absurd hi₀ h)]
      simp [optCylRelMeasure, hVi₀, cylRelMeasure, hu₀v]
    · push Not at hex
      have hzero : ∀ j ∈ Finset.range N, optCylRelMeasure (V j) v = 0 := by
        intro j hj
        cases hVj : V j with
        | none => rfl
        | some u =>
          have huL : u.length ≤ L := hLu j (Finset.mem_range.mp hj) u hVj
          have hnot1 : ¬ (u <+: v) := hex j hj u hVj
          have hnot2 : ¬ (v <+: u) := fun hvu => by
            obtain ⟨t, ht⟩ := hvu
            have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg List.length ht; simp [hvL] at this; omega)
            subst ht0; simp at ht; subst ht
            exact hnot1 (List.prefix_refl _)
          simp [optCylRelMeasure, cylRelMeasure, hnot1, hnot2]
      rw [Finset.sum_eq_zero hzero]; norm_num
  have havg : ∀ (d : Nat) (p : Prefix),
      ∑ e ∈ (allWordsOfLen d).toFinset, relMeasure V (p ++ e) N =
        (2 ^ d : ℚ) * relMeasure V p N := by
    intro d; induction d with
    | zero => intro p; simp [allWordsOfLen]
    | succ d ih =>
      intro p
      have hsplit : (allWordsOfLen (d + 1)).toFinset =
          ((allWordsOfLen d).toFinset.image (false :: ·)) ∪
          ((allWordsOfLen d).toFinset.image (true :: ·)) := by ext e; simp [allWordsOfLen]
      have hdisj : Disjoint ((allWordsOfLen d).toFinset.image (false :: ·))
          ((allWordsOfLen d).toFinset.image (true :: ·)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        cases hEq
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      have hF : ∑ e ∈ (allWordsOfLen d).toFinset, relMeasure V (p ++ false :: e) N =
          (2 ^ d : ℚ) * relMeasure V (p ++ [false]) N := by
        simpa [List.append_assoc] using ih (p ++ [false])
      have hT : ∑ e ∈ (allWordsOfLen d).toFinset, relMeasure V (p ++ true :: e) N =
          (2 ^ d : ℚ) * relMeasure V (p ++ [true]) N := by
        simpa [List.append_assoc] using ih (p ++ [true])
      rw [hF, hT, ← mul_add, relMeasure_split, pow_succ]; ring
  have hsum_le : ∑ e ∈ extW, relMeasure V (w ++ e) N ≤ (2 ^ (L - w.length) : ℚ) := by
    calc ∑ e ∈ extW, relMeasure V (w ++ e) N
        ≤ ∑ _e ∈ extW, (1 : ℚ) := by
          refine Finset.sum_le_sum fun e he => hsingle (w ++ e) ?_
          have heL : e.length = L - w.length :=
            (mem_allWordsOfLen_iff _ _).mp (List.mem_toFinset.mp he)
          simp [heL]; omega
      _ = (extW.card : ℚ) := by simp
      _ = (2 ^ (L - w.length) : ℚ) := hcard
  rw [havg (L - w.length) w] at hsum_le
  have hpos : (0 : ℚ) < (2 ^ (L - w.length) : ℚ) := by positivity
  nlinarith

/-- Helper: on words of length `L ≥ max length of V 0..N-1`, `relMeasure V w N` is `1` if covered
by `prev` and `0` otherwise. -/
theorem relMeasure_eq_ite_covered (V : PrefixTest) (hpd : PairwiseDisjoint V) (N : Nat) :
    let prev := (List.range N).filterMap V
    let L := prev.foldl (fun acc u => max acc u.length) 0
    ∀ w ∈ (allWordsOfLen L).toFinset,
      relMeasure V w N = if listCoversWord prev w then 1 else 0 := by
  intro prev L w hw
  have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp (List.mem_toFinset.mp hw)
  have hLu : ∀ i < N, ∀ u, V i = some u → u.length ≤ L := fun i hi u hVi =>
    foldl_max_ge_mem prev 0 (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, hVi⟩)
  by_cases hc : listCoversWord prev w = true
  · simp only [hc, ↓reduceIte]
    obtain ⟨u₀, hu₀, hu₀w⟩ := (listCoversWord_iff prev w).mp hc
    obtain ⟨i₀, hi₀, hVi₀⟩ := List.mem_filterMap.mp hu₀
    have hi₀' : i₀ ∈ Finset.range N := Finset.mem_range.mpr (List.mem_range.mp hi₀)
    unfold relMeasure
    rw [Finset.sum_eq_single i₀]
    · simp [optCylRelMeasure, hVi₀, cylRelMeasure, hu₀w]
    · intro j hj hne
      cases hVj : V j with
      | none => rfl
      | some u =>
        have huL := hLu j (Finset.mem_range.mp hj) u hVj
        have hnot1 : ¬ (u <+: w) := fun huw => by
          rcases List.prefix_or_prefix_of_prefix hu₀w huw with h1 | h2
          · exact hpd i₀ j u₀ u hVi₀ hVj hne.symm h1
          · exact hpd j i₀ u u₀ hVj hVi₀ hne h2
        have hnot2 : ¬ (w <+: u) := fun hwu => by
          obtain ⟨t, ht⟩ := hwu
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length ht; simp [hwL] at this; omega)
          subst ht0; simp at ht; subst ht
          exact hnot1 (List.prefix_refl _)
        simp [optCylRelMeasure, cylRelMeasure, hnot1, hnot2]
    · intro h; exact absurd hi₀' h
  · have hcF : listCoversWord prev w = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.false_eq_true, ↓reduceIte]
    unfold relMeasure
    refine Finset.sum_eq_zero fun j hj => ?_
    cases hVj : V j with
    | none => rfl
    | some u =>
      have huL := hLu j (Finset.mem_range.mp hj) u hVj
      have hnot1 : ¬ (u <+: w) := fun huw =>
        hc ((listCoversWord_iff prev w).mpr
          ⟨u, List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), hVj⟩, huw⟩)
      have hnot2 : ¬ (w <+: u) := fun hwu => by
        obtain ⟨t, ht⟩ := hwu
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; simp [hwL] at this; omega)
        subst ht0; simp at ht; subst ht
        exact hnot1 (List.prefix_refl _)
      simp [optCylRelMeasure, cylRelMeasure, hnot1, hnot2]

/-- If a pairwise-disjoint open cover `V` leaves a non-null closed complement, then `V` has a
strict rational gap `δ > 0` below `1`. -/
theorem exists_gap_of_not_hasMeasureZero (V : PrefixTest) (hpd : PairwiseDisjoint V)
    (hpos : ¬ HasMeasureZero {A : Seq | ¬ InOpen V A}) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ N : Nat, partialMeasure V N ≤ 1 - δ := by
  by_contra hno
  push Not at hno
  apply hpos
  intro k
  obtain ⟨N, hN⟩ := hno ((1 : ℚ) / (2 ^ k : ℚ)) (by positivity)
  let prev := (List.range N).filterMap V
  let L := prev.foldl (fun acc u => max acc u.length) 0
  let uncov := (allWordsOfLen L).filter (fun w => !listCoversWord prev w)
  have hcov_eq := relMeasure_eq_ite_covered V hpd N
  have hsum_uncov : (uncov.map cylMeasure).sum = 1 - partialMeasure V N := by
    have htotal : ∑ _w ∈ (allWordsOfLen L).toFinset, ((1 : ℚ) / (2 ^ L : ℚ)) = 1 := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup (allWordsOfLen_nodup L),
        allWordsOfLen_length, nsmul_eq_mul]
      have hne : (2 : ℚ) ^ L ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have h1 : partialMeasure V N =
        ∑ _w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) := by
      rw [← sum_relMeasure_allWords V L N, ← Finset.sum_filter_add_sum_filter_not
        (allWordsOfLen L).toFinset (fun w => listCoversWord prev w = true)]
      have hA : ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N =
          ∑ _w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
            ((1 : ℚ) / (2 ^ L : ℚ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hcov_eq w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]; simp
      have hB : ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hF : listCoversWord prev w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        have hrel0 : relMeasure V w N = 0 := by
          rw [hcov_eq w (Finset.mem_filter.mp hw).1]
          change (if listCoversWord prev w = true then (1 : ℚ) else 0) = 0
          simp [hF]
        simp [hrel0]
      rw [hA, hB, add_zero]
    have h2 : (uncov.map cylMeasure).sum =
        ∑ _w ∈ (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) := by
      have hndU : uncov.Nodup := (allWordsOfLen_nodup L).filter _
      have hset : uncov.toFinset =
          (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true) := by
        ext w; simp [uncov]
      rw [← hset, ← List.sum_toFinset _ hndU]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwL : w.length = L :=
        (mem_allWordsOfLen_iff L w).mp (List.mem_of_mem_filter (List.mem_toFinset.mp hw))
      simp [cylMeasure, hwL]
    have hsumSplit := Finset.sum_filter_add_sum_filter_not (allWordsOfLen L).toFinset
      (fun w => listCoversWord prev w = true) (f := fun _ => (1 : ℚ) / (2 ^ L : ℚ))
    linarith
  refine ⟨fun n => uncov[n]?, fun M => by linarith [partialMeasure_list_le uncov M, hsum_uncov, hN], ?_⟩
  intro A hA
  have hnot : listCoversWord prev (takeSeq A L) = false := by
    cases hc : listCoversWord prev (takeSeq A L)
    · rfl
    · exfalso
      obtain ⟨u, hu, huA⟩ := (listCoversWord_iff prev _).mp hc
      obtain ⟨i, _, hVi⟩ := List.mem_filterMap.mp hu
      exact hA ⟨i, u, hVi, cyl_subset_of_prefix huA (mem_cyl_takeSeq A L)⟩
  have hmem : takeSeq A L ∈ uncov :=
    List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff L _).mpr (takeSeq_length A L), by simp [hnot]⟩
  obtain ⟨n, hn, hEq⟩ := List.getElem_of_mem hmem
  exact ⟨n, takeSeq A L, by dsimp only; rw [List.getElem?_eq_getElem hn, hEq], mem_cyl_takeSeq A L⟩

/-- **Finite-Prefix Density Lemma (`finite_prefix_density`):**
If a pairwise-disjoint open cover `V` leaves a non-null closed complement, then for every rational
`ε > 0`, there exists a finite prefix `p` with `∀ N, relMeasure V p N ≤ ε`. -/
theorem finite_prefix_density (V : PrefixTest) (hpd : PairwiseDisjoint V)
    (hpos : ¬ HasMeasureZero {A : Seq | ¬ InOpen V A}) (ε : ℚ) (hε : 0 < ε) :
    ∃ p : Prefix, ∀ N : Nat, relMeasure V p N ≤ ε := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap_of_not_hasMeasureZero V hpd hpos
  have hexM : ∃ m : Nat, (1 : ℚ) / (2 ^ m : ℚ) < ε * δ := by
    have hprod : 0 < ε * δ := mul_pos hε hδpos
    obtain ⟨m, hm⟩ := exists_nat_gt_rat (1 / (ε * δ))
    refine ⟨m, ?_⟩
    have h2m : (m : ℚ) < (2 ^ m : ℚ) := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      exact_mod_cast this
    have hlt : 1 / (ε * δ) < (2 ^ m : ℚ) := lt_trans hm h2m
    have hpos2 : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    rw [div_lt_iff₀ hpos2]
    rw [div_lt_iff₀ hprod] at hlt
    linarith
  obtain ⟨m, hm⟩ := hexM
  have hgrid_ex : ∃ j : Nat, j ≤ 2 ^ m ∧ (∃ N, (j : ℚ) / (2 ^ m : ℚ) ≤ partialMeasure V N) ∧
      ∀ N, partialMeasure V N < ((j + 1 : Nat) : ℚ) / (2 ^ m : ℚ) := by
    have haux : ∀ k : Nat, (∀ N, partialMeasure V N < ((k + 1 : Nat) : ℚ) / (2 ^ m : ℚ)) →
        ∃ j : Nat, j ≤ k ∧ (∃ N, (j : ℚ) / (2 ^ m : ℚ) ≤ partialMeasure V N) ∧
          ∀ N, partialMeasure V N < ((j + 1 : Nat) : ℚ) / (2 ^ m : ℚ) := by
      intro k; induction k with
      | zero => intro hk; exact ⟨0, le_refl 0, ⟨0, by simp [partialMeasure]⟩, hk⟩
      | succ k ih =>
        intro hk
        by_cases hreach : ∃ N, ((k + 1 : Nat) : ℚ) / (2 ^ m : ℚ) ≤ partialMeasure V N
        · exact ⟨k + 1, le_refl _, hreach, hk⟩
        · push Not at hreach
          obtain ⟨j, hj, h1, h2⟩ := ih hreach
          exact ⟨j, Nat.le_succ_of_le hj, h1, h2⟩
    refine haux (2 ^ m) fun N => ?_
    have hle1 : partialMeasure V N ≤ 1 := by
      simpa using relMeasure_le_one_of_pairwiseDisjoint V hpd [] N
    have hpos2 : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    have hlt : (1 : ℚ) < ((2 ^ m + 1 : Nat) : ℚ) / (2 ^ m : ℚ) := by
      rw [lt_div_iff₀ hpos2]; push_cast; linarith
    exact lt_of_le_of_lt hle1 hlt
  obtain ⟨j, _, ⟨N₀, hN₀lo⟩, hN₀hi⟩ := hgrid_ex
  have htail : ∀ N ≥ N₀, partialMeasure V N - partialMeasure V N₀ < ε * δ := by
    intro N _
    have hhi := hN₀hi N
    have hdiff : ((j + 1 : Nat) : ℚ) / (2 ^ m : ℚ) - (j : ℚ) / (2 ^ m : ℚ) =
        (1 : ℚ) / (2 ^ m : ℚ) := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    linarith
  let prev := (List.range N₀).filterMap V
  let L := prev.foldl (fun acc u => max acc u.length) 0
  let uncov := (allWordsOfLen L).toFinset.filter (fun w => !listCoversWord prev w)
  have hcov_eq := relMeasure_eq_ite_covered V hpd N₀
  have huncov_mass : ∑ _w ∈ uncov, ((1 : ℚ) / (2 ^ L : ℚ)) = 1 - partialMeasure V N₀ := by
    have htotal : ∑ _w ∈ (allWordsOfLen L).toFinset, ((1 : ℚ) / (2 ^ L : ℚ)) = 1 := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup (allWordsOfLen_nodup L),
        allWordsOfLen_length, nsmul_eq_mul]
      have hne : (2 : ℚ) ^ L ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have h1 : partialMeasure V N₀ =
        ∑ _w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) := by
      rw [← sum_relMeasure_allWords V L N₀, ← Finset.sum_filter_add_sum_filter_not
        (allWordsOfLen L).toFinset (fun w => listCoversWord prev w = true)]
      have hA : ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N₀ =
          ∑ _w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
            ((1 : ℚ) / (2 ^ L : ℚ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hcov_eq w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]; simp
      have hB : ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N₀ = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hF : listCoversWord prev w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
        have hrel0 : relMeasure V w N₀ = 0 := by
          rw [hcov_eq w (Finset.mem_filter.mp hw).1]
          change (if listCoversWord prev w = true then (1 : ℚ) else 0) = 0
          simp [hF]
        simp [hrel0]
      rw [hA, hB, add_zero]
    have hset : uncov = (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true) := by
      ext w; simp [uncov]
    have hsumSplit := Finset.sum_filter_add_sum_filter_not (allWordsOfLen L).toFinset
      (fun w => listCoversWord prev w = true) (f := fun _ => (1 : ℚ) / (2 ^ L : ℚ))
    rw [hset]
    linarith
  have huncov_ne : uncov.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at huncov_mass
    linarith [hδ N₀]
  have huncov_sum_le : ∀ N ≥ N₀,
      ∑ w ∈ uncov, ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N ≤
        partialMeasure V N - partialMeasure V N₀ := by
    intro N hge
    have htotN := sum_relMeasure_allWords V L N
    have hcov_ge : partialMeasure V N₀ ≤
        ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
          ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N := by
      have h1 : partialMeasure V N₀ =
          ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => listCoversWord prev w = true),
            ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N₀ := by
        rw [← sum_relMeasure_allWords V L N₀, ← Finset.sum_filter_add_sum_filter_not
          (allWordsOfLen L).toFinset (fun w => listCoversWord prev w = true)]
        have hB : ∑ w ∈ (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true),
            ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w N₀ = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hF : listCoversWord prev w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
          have hrel0 : relMeasure V w N₀ = 0 := by
            rw [hcov_eq w (Finset.mem_filter.mp hw).1]
            change (if listCoversWord prev w = true then (1 : ℚ) else 0) = 0
            simp [hF]
          simp [hrel0]
        rw [hB, add_zero]
      rw [h1]
      refine Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (relMeasure_mono V w hge) (by positivity)
    have hset : uncov = (allWordsOfLen L).toFinset.filter (fun w => ¬ listCoversWord prev w = true) := by
      ext w; simp [uncov]
    rw [hset]
    rw [← Finset.sum_filter_add_sum_filter_not (allWordsOfLen L).toFinset
      (fun w => listCoversWord prev w = true)] at htotN
    linarith
  by_contra hnoP
  push Not at hnoP
  choose Nw hNw using hnoP
  let Nall := max N₀ (uncov.sup Nw)
  have hgt : ∑ _w ∈ uncov, ((1 : ℚ) / (2 ^ L : ℚ)) * ε <
      ∑ w ∈ uncov, ((1 : ℚ) / (2 ^ L : ℚ)) * relMeasure V w Nall := by
    refine Finset.sum_lt_sum_of_nonempty huncov_ne fun w hw => ?_
    have hleN : Nw w ≤ Nall := le_trans (Finset.le_sup (f := Nw) hw) (le_max_right _ _)
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (hNw w) (relMeasure_mono V w hleN)) (by positivity)
  have hlhs : ∑ _w ∈ uncov, ((1 : ℚ) / (2 ^ L : ℚ)) * ε = (1 - partialMeasure V N₀) * ε := by
    rw [← Finset.sum_mul, huncov_mass]
  have hge_ed : ε * δ ≤ (1 - partialMeasure V N₀) * ε := by
    have h1 : δ ≤ 1 - partialMeasure V N₀ := by linarith [hδ N₀]
    nlinarith
  linarith [huncov_sum_le Nall (le_max_left _ _), htail Nall (le_max_left _ _)]

/-- **Kolmogorov 0-1 Lemma for Finite-Variation Closure of a Non-Null Closed Set:**
If a closed set `S = (InOpen U)ᶜ` does not have measure zero and `S ⊆ 𝒞` where `𝒞` is closed under
finite variations, then `HasFullMeasure 𝒞` (`μ(𝒞) = 1`). -/
theorem hasFullMeasure_of_closed_subset_not_null {U : PrefixTest} {𝒞 : Set Seq}
    (hfv : ClosedUnderFiniteVariations 𝒞)
    (hsub : ∀ A, ¬ InOpen U A → A ∈ 𝒞)
    (hpos : ¬ HasMeasureZero {A : Seq | ¬ InOpen U A}) :
    HasFullMeasure 𝒞 := by
  let V := makePrefixFree U
  have hpd : PairwiseDisjoint V := makePrefixFree_pairwiseDisjoint U
  have hposV : ¬ HasMeasureZero {A : Seq | ¬ InOpen V A} := by
    intro h0; apply hpos
    refine hasMeasureZero_mono (fun A hA => ?_) h0
    simpa [V, inOpen_makePrefixFree_iff] using hA
  intro k
  obtain ⟨p, hp⟩ := finite_prefix_density V hpd hposV ((1 : ℚ) / (2 ^ (k + 1) : ℚ)) (by positivity)
  have hnot_pre : ∀ i u, V i = some u → ¬ (u <+: p) := by
    intro i u hVi hup
    have h1 := hp (i + 1)
    have hmem : i ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_self i)
    have hsingle : optCylRelMeasure (V i) p ≤ relMeasure V p (i + 1) := by
      unfold relMeasure
      refine Finset.single_le_sum (f := fun j => optCylRelMeasure (V j) p) (fun j _ => ?_) hmem
      cases V j with
      | none => exact le_refl 0
      | some v => exact cylRelMeasure_nonneg v p
    have hone : optCylRelMeasure (V i) p = 1 := by simp [optCylRelMeasure, hVi, cylRelMeasure, hup]
    have hlt : (1 : ℚ) / (2 ^ (k + 1) : ℚ) < 1 := by
      have : (1 : ℚ) < (2 ^ (k + 1) : ℚ) := by
        have : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact_mod_cast this
      rw [div_lt_one (by positivity)]; exact this
    linarith
  let allP := allWordsOfLen p.length
  let W : PrefixTest := fun n =>
    let q := Nat.unpair n
    match V q.1, allP[q.2]? with
    | some u, some v => if p <+: u then some (v ++ u.drop p.length) else none
    | _, _ => none
  refine ⟨W, ?_, ?_⟩
  · intro N
    let E := N + 1
    have hle : partialMeasure W N ≤
        ∑ i ∈ Finset.range E, ∑ j ∈ Finset.range allP.length, optCylMeasure (W (Nat.pair i j)) := by
      unfold partialMeasure
      let S := (Finset.range N).filter (fun n => W n ≠ none)
      have hS : ∑ n ∈ Finset.range N, optCylMeasure (W n) = ∑ n ∈ S, optCylMeasure (W n) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => W n ≠ none)]
        have hz : ∑ n ∈ (Finset.range N).filter (fun n => ¬ W n ≠ none), optCylMeasure (W n) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hnone : W n = none := not_not.mp (Finset.mem_filter.mp hn).2
          simp [hnone, optCylMeasure]
        rw [hz, add_zero]
      rw [hS, ← Finset.sum_product']
      have hinj : Set.InjOn Nat.unpair (S : Set Nat) := fun a _ b _ h => by
        simpa [Nat.pair_unpair] using congrArg (fun r => Nat.pair r.1 r.2) h
      have himg : Finset.image Nat.unpair S ⊆ Finset.range E ×ˢ Finset.range allP.length := by
        intro q hq
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
        have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        have hne : W n ≠ none := (Finset.mem_filter.mp hn).2
        have h1 : (Nat.unpair n).1 < E := lt_of_le_of_lt (Nat.unpair_left_le n) (by omega)
        have h2 : (Nat.unpair n).2 < allP.length := by
          by_contra hge
          have hnone : allP[(Nat.unpair n).2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
          apply hne; unfold W; cases V (Nat.unpair n).1 <;> simp [hnone]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
      calc ∑ n ∈ S, optCylMeasure (W n)
          = ∑ q ∈ Finset.image Nat.unpair S, optCylMeasure (W (Nat.pair q.1 q.2)) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun n _ => by simp [Nat.pair_unpair]
        _ ≤ ∑ q ∈ Finset.range E ×ˢ Finset.range allP.length,
              optCylMeasure (W (Nat.pair q.1 q.2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => optCylMeasure_nonneg _
    have hinner : ∀ i : Nat,
        ∑ j ∈ Finset.range allP.length, optCylMeasure (W (Nat.pair i j)) =
          optCylRelMeasure (V i) p := by
      intro i
      cases hVi : V i with
      | none => simp [W, hVi, optCylMeasure, optCylRelMeasure]
      | some u =>
        have hnot : ¬ (u <+: p) := hnot_pre i u hVi
        by_cases hpu : p <+: u
        · have hterm : ∀ j ∈ Finset.range allP.length,
              optCylMeasure (W (Nat.pair i j)) = cylMeasure u := by
            intro j hj
            have hj' : j < allP.length := Finset.mem_range.mp hj
            have hvL : allP[j].length = p.length :=
              (mem_allWordsOfLen_iff p.length _).mp (List.getElem_mem hj')
            have hlen : (allP[j] ++ u.drop p.length).length = u.length := by
              have hle : p.length ≤ u.length := List.IsPrefix.length_le hpu
              simp [hvL]; omega
            simp [W, Nat.unpair_pair, hVi, List.getElem?_eq_getElem hj', hpu, optCylMeasure,
              cylMeasure, hlen]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [allP, allWordsOfLen_length, optCylRelMeasure, cylRelMeasure, hnot, hpu,
            ↓reduceIte, cylMeasure]
          have hle : p.length ≤ u.length := List.IsPrefix.length_le hpu
          have hpow : (2 : ℚ) ^ u.length = (2 : ℚ) ^ p.length * (2 : ℚ) ^ (u.length - p.length) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          have hne1 : (2 : ℚ) ^ p.length ≠ 0 := by positivity
          have hne2 : (2 : ℚ) ^ (u.length - p.length) ≠ 0 := by positivity
          rw [hpow]; push_cast; field_simp [hne1, hne2]
        · simp only [optCylRelMeasure, cylRelMeasure, hnot, hpu, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' : j < allP.length := Finset.mem_range.mp hj
          simp [W, Nat.unpair_pair, hVi, List.getElem?_eq_getElem hj', hpu, optCylMeasure]
    have hpow : (1 : ℚ) / (2 ^ (k + 1) : ℚ) ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
      rw [pow_succ]
      have hpos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
      field_simp [ne_of_gt hpos]; norm_num
    calc partialMeasure W N
        ≤ ∑ i ∈ Finset.range E, optCylRelMeasure (V i) p := by simpa [hinner] using hle
      _ = relMeasure V p E := rfl
      _ ≤ (1 : ℚ) / (2 ^ (k + 1) : ℚ) := hp E
      _ ≤ (1 : ℚ) / (2 ^ k : ℚ) := hpow
  · intro A hAnot
    have hpatch_not : patchPrefixTo p A ∉ 𝒞 := fun hmem =>
      hAnot ((hfv A (patchPrefixTo p A) (finiteDiff_patchPrefixTo p A)).mpr hmem)
    have hinU : InOpen U (patchPrefixTo p A) := by
      by_contra hnoU; exact hpatch_not (hsub _ hnoU)
    obtain ⟨i, u, hVi, hApu⟩ := (inOpen_makePrefixFree_iff U _).mpr hinU
    have hpu : p <+: u := by
      rcases (cyl_inter_nonempty_iff p u).mp ⟨patchPrefixTo p A, patchPrefixTo_mem_cyl p A, hApu⟩
        with hpu | hup
      · exact hpu
      · exact absurd hup (hnot_pre i u hVi)
    have hvMem : takeSeq A p.length ∈ allP :=
      (mem_allWordsOfLen_iff p.length _).mpr (takeSeq_length A p.length)
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hvMem
    refine ⟨Nat.pair i j, takeSeq A p.length ++ u.drop p.length, ?_, ?_⟩
    · dsimp only [W]
      rw [Nat.unpair_pair]
      have hVi' : V i = some u := hVi
      rw [hVi', List.getElem?_eq_getElem hj, hjEq]
      simp [hpu]
    · intro idx hidx
      by_cases hlt : idx < p.length
      · have hlt' : idx < (takeSeq A p.length).length := by simpa using hlt
        rw [List.getElem_append_left hlt', takeSeq_getElem]
      · have hge : p.length ≤ idx := Nat.le_of_not_lt hlt
        have hltU : idx < u.length := by
          have hle : p.length ≤ u.length := List.IsPrefix.length_le hpu
          simp at hidx; omega
        have hge' : (takeSeq A p.length).length ≤ idx := by simpa using hge
        rw [List.getElem_append_right hge', List.getElem_drop]
        have heqIdx : p.length + (idx - (takeSeq A p.length).length) = idx := by simp; omega
        simp only [heqIdx]
        simpa [patchPrefixTo, hlt] using hApu idx hltU

/-! ### Kučera's Shift-Null Theorem -/

/-- `Primrec₂` for `disjointExtensions`. -/
theorem primrec_disjointExtensions : Primrec₂ disjointExtensions := by
  have hM : Primrec (fun p : List Prefix × Prefix =>
      p.1.foldl (fun acc u => max acc u.length) p.2.length) :=
    Primrec.list_foldl (α := List Prefix × Prefix) (β := Prefix) (σ := Nat)
      (f := Prod.fst) (g := fun p => p.2.length) (h := fun _ au => max au.1 au.2.length)
      Primrec.fst (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
  have hexts : Primrec (fun p : List Prefix × Prefix =>
      allWordsOfLen (p.1.foldl (fun acc u => max acc u.length) p.2.length - p.2.length)) :=
    primrec_allWordsOfLen.comp (Primrec.nat_sub.comp hM (Primrec.list_length.comp Primrec.snd))
  refine Primrec.listFilterMap hexts ?_
  have hv : Primrec (fun q : (List Prefix × Prefix) × Prefix => q.1.2 ++ q.2) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hcov : PrimrecPred (fun q : (List Prefix × Prefix) × Prefix =>
      listCoversWord q.1.1 (q.1.2 ++ q.2) = true) :=
    Primrec.eq.comp (primrec_listCoversWord.comp (Primrec.fst.comp Primrec.fst) hv)
      (Primrec.const true)
  exact Primrec₂.mk (Primrec.ite hcov (Primrec.const none) (Primrec.option_some.comp hv))

/-- `makePrefixFree` preserves `Computable` prefix enumerators. -/
theorem computable_makePrefixFree {U : PrefixTest} (hU : Computable U) :
    Computable (makePrefixFree U) := by
  have hprev : Computable (fun n : Nat => (List.range (Nat.unpair n).1).filterMap U) :=
    (computable_range_filterMap hU).comp (Computable.fst.comp Primrec.unpair.to_comp)
  have hUn : Computable (fun n : Nat => U (Nat.unpair n).1) :=
    hU.comp (Computable.fst.comp Primrec.unpair.to_comp)
  have hbody : Computable (fun q : Nat × Prefix =>
      (disjointExtensions ((List.range (Nat.unpair q.1).1).filterMap U) q.2)[(Nat.unpair q.1).2]?) := by
    have hdisj : Computable (fun q : Nat × Prefix =>
        disjointExtensions ((List.range (Nat.unpair q.1).1).filterMap U) q.2) :=
      primrec_disjointExtensions.to_comp.comp (hprev.comp Computable.fst) Computable.snd
    exact Primrec.list_getElem?.to_comp.comp hdisj
      ((Computable.snd.comp Primrec.unpair.to_comp).comp Computable.fst)
  refine (Computable.option_casesOn
    (o := fun n : Nat => U (Nat.unpair n).1)
    (f := fun _ : Nat => (none : Option Prefix))
    (g := fun (n : Nat) (w : Prefix) =>
      (disjointExtensions ((List.range (Nat.unpair n).1).filterMap U) w)[(Nat.unpair n).2]?)
    hUn (Computable.const (none : Option Prefix)) (Computable.to₂ hbody)).of_eq fun n => ?_
  unfold makePrefixFree
  dsimp only
  cases h : U (Nat.unpair n).1 <;> rfl

/-- Iterated `d`-fold concatenation of prefixes from `V : PrefixTest`. -/
def iterConcat (V : PrefixTest) : Nat → PrefixTest
  | 0 => fun n => if n = 0 then some [] else none
  | d + 1 => fun n =>
    let p := Nat.unpair n
    match V p.1, iterConcat V d p.2 with
    | some w, some v => some (w ++ v)
    | _, _ => none

/-- Exact measure multiplication for `iterConcat`: `partialMeasure (iterConcat V d) N ≤ q ^ d`. -/
theorem partialMeasure_iterConcat_le (V : PrefixTest) (q : ℚ) (hq : 0 ≤ q)
    (hV : ∀ N, partialMeasure V N ≤ q) (d : Nat) :
    ∀ N, partialMeasure (iterConcat V d) N ≤ q ^ d := by
  induction d with
  | zero =>
    intro N
    unfold partialMeasure iterConcat
    cases N with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have hz : ∑ i ∈ Finset.range m,
          optCylMeasure (if i + 1 = 0 then some ([] : Prefix) else none) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [optCylMeasure]
      rw [hz, zero_add]; simp [optCylMeasure, cylMeasure]
  | succ d ih =>
    intro N
    let E := N + 1
    have hle : partialMeasure (iterConcat V (d + 1)) N ≤
        (partialMeasure V E) * (partialMeasure (iterConcat V d) E) := by
      unfold partialMeasure
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) := fun a _ b _ h => by
        simpa [Nat.pair_unpair] using congrArg (fun p => Nat.pair p.1 p.2) h
      have himg : Finset.image Nat.unpair (Finset.range N) ⊆ Finset.range E ×ˢ Finset.range E := by
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        have hn' : n < N := Finset.mem_range.mp hn
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.unpair_left_le n) (by omega)),
           Finset.mem_range.mpr (lt_of_le_of_lt (Nat.unpair_right_le n) (by omega))⟩
      have hmul : ∀ i j : Nat,
          optCylMeasure (iterConcat V (d + 1) (Nat.pair i j)) =
            optCylMeasure (V i) * optCylMeasure (iterConcat V d j) := by
        intro i j
        simp only [iterConcat, Nat.unpair_pair]
        cases V i with
        | none => simp [optCylMeasure]
        | some w =>
          cases iterConcat V d j with
          | none => simp [optCylMeasure]
          | some v => simp only [optCylMeasure, cylMeasure, List.length_append, pow_add]; ring
      calc ∑ n ∈ Finset.range N, optCylMeasure (iterConcat V (d + 1) n)
          = ∑ p ∈ Finset.image Nat.unpair (Finset.range N),
              optCylMeasure (V p.1) * optCylMeasure (iterConcat V d p.2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← hmul (Nat.unpair n).1 (Nat.unpair n).2, Nat.pair_unpair]
        _ ≤ ∑ p ∈ Finset.range E ×ˢ Finset.range E,
              optCylMeasure (V p.1) * optCylMeasure (iterConcat V d p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ =>
              mul_nonneg (optCylMeasure_nonneg _) (optCylMeasure_nonneg _)
    have hnn : 0 ≤ partialMeasure (iterConcat V d) E :=
      Finset.sum_nonneg fun _ _ => optCylMeasure_nonneg _
    calc partialMeasure (iterConcat V (d + 1)) N
        ≤ partialMeasure V E * partialMeasure (iterConcat V d) E := hle
      _ ≤ q * q ^ d := mul_le_mul (hV E) (ih E) hnn hq
      _ = q ^ (d + 1) := by rw [pow_succ']

/-- If `shiftSeq m A ∈ InOpen V` for every `m`, then `A ∈ InOpen (iterConcat V d)` for every `d`. -/
theorem inOpen_iterConcat_of_all_shifts (V : PrefixTest) (d : Nat) :
    ∀ A : Seq, (∀ m : Nat, InOpen V (shiftSeq m A)) → InOpen (iterConcat V d) A := by
  induction d with
  | zero => intro A _; exact ⟨0, [], rfl, fun _ hi => by cases hi⟩
  | succ d ih =>
    intro A hA
    obtain ⟨i, w, hVi, hAw⟩ := hA 0
    have hAw' : A ∈ Cyl w := fun idx hidx => by
      have h1 := hAw idx hidx
      simpa [shiftSeq] using h1
    have hshift : ∀ m, InOpen V (shiftSeq m (shiftSeq w.length A)) := fun m => by
      have hEq : shiftSeq m (shiftSeq w.length A) = shiftSeq (w.length + m) A := by
        funext j; simp [shiftSeq, Nat.add_assoc]
      rw [hEq]; exact hA (w.length + m)
    obtain ⟨j, v, hIter, hSv⟩ := ih (shiftSeq w.length A) hshift
    refine ⟨Nat.pair i j, w ++ v, by simp [iterConcat, hVi, hIter], ?_⟩
    intro idx hidx
    by_cases hlt : idx < w.length
    · rw [List.getElem_append_left hlt]; exact hAw' idx hlt
    · have hge : w.length ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hidx' : idx - w.length < v.length := by simp at hidx; omega
      have h1 := hSv (idx - w.length) hidx'
      simp only [shiftSeq] at h1
      have hadd : w.length + (idx - w.length) = idx := by omega
      rwa [hadd] at h1

/-- Extracts the `d` unpair coordinates and final tail index for `iterConcat V d n`. -/
def unpairPath (d n : Nat) : List Nat × Nat :=
  Nat.iterate (fun st : List Nat × Nat => ((Nat.unpair st.2).1 :: st.1, (Nat.unpair st.2).2)) d ([], n)

/-- Evaluates `iterConcat V d n` directly from `unpairPath d n`. -/
theorem iterConcat_eq_fold_unpairPath (V : PrefixTest) (d n : Nat) :
    iterConcat V d n =
      if (unpairPath d n).2 = 0 then
        (unpairPath d n).1.foldl (fun acc i =>
          match V i, acc with
          | some w, some v => some (w ++ v)
          | _, _ => none) (some [])
      else none := by
  have hgen : ∀ (d : Nat) (acc : List Nat) (n : Nat),
      let st := Nat.iterate
        (fun s : List Nat × Nat => ((Nat.unpair s.2).1 :: s.1, (Nat.unpair s.2).2)) d (acc, n)
      (if st.2 = 0 then
        st.1.foldl (fun a i =>
          match V i, a with
          | some w, some v => some (w ++ v)
          | _, _ => none) (some [])
      else none) =
      acc.foldl (fun a i =>
        match V i, a with
        | some w, some v => some (w ++ v)
        | _, _ => none) (iterConcat V d n) := by
    intro d; induction d with
    | zero =>
      intro acc n
      simp only [Function.iterate_zero, id_eq, iterConcat]
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h0, ↓reduceIte]
        have hnone : ∀ l : List Nat,
            l.foldl (fun a i =>
              match V i, a with
              | some w, some v => some (w ++ v)
              | _, _ => none) (none : Option Prefix) = none := by
          intro l; induction l with
          | nil => rfl
          | cons a as iha => simp only [List.foldl_cons]; cases V a <;> exact iha
        exact (hnone acc).symm
    | succ d ih =>
      intro acc n
      dsimp only
      rw [Function.iterate_succ_apply]
      have hstep := ih ((Nat.unpair n).1 :: acc) (Nat.unpair n).2
      dsimp only at hstep
      rw [hstep]
      simp only [List.foldl_cons, iterConcat]
  have h0 := (hgen d [] n).symm
  dsimp only [List.foldl_nil] at h0
  exact h0

/-- `Computable` for `(d, n) ↦ iterConcat V d n`. -/
theorem computable_iterConcat {V : PrefixTest} (hV : Computable V) :
    Computable (fun dn : Nat × Nat => iterConcat V dn.1 dn.2) := by
  have hpath : Primrec (fun dn : Nat × Nat => unpairPath dn.1 dn.2) :=
    Primrec.nat_iterate Primrec.fst (Primrec.pair (Primrec.const ([] : List Nat)) Primrec.snd)
      (Primrec.pair
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  have hfold : Computable (fun l : List Nat =>
      l.foldl (fun acc i =>
        match V i, acc with
        | some w, some v => some (w ++ v)
        | _, _ => none) (some ([] : Prefix))) := by
    have hmap : Computable (fun l : List Nat => l.map V) :=
      computable_list_map_prefixTest hV
    have hfold_opt : Primrec (fun xs : List (Option Prefix) =>
        xs.foldl (fun acc o =>
          match o, acc with
          | some w, some v => some (w ++ v)
          | _, _ => none) (some ([] : Prefix))) := by
      have hcomb : Primrec (fun ao : Option Prefix × Option Prefix =>
          match ao.2, ao.1 with
          | some w, some v => some (w ++ v)
          | _, _ => none) := by
        refine (Primrec.option_casesOn
          (o := fun ao : Option Prefix × Option Prefix => ao.2)
          (f := fun _ => (none : Option Prefix))
          (g := fun (ao : Option Prefix × Option Prefix) (w : Prefix) =>
            Option.casesOn ao.1 (none : Option Prefix) (fun v => some (w ++ v)))
          Primrec.snd (Primrec.const none) ?_).of_eq fun ao => by
            cases ao.2 <;> cases ao.1 <;> rfl
        refine Primrec₂.mk ?_
        refine Primrec.option_casesOn
          (o := fun q : (Option Prefix × Option Prefix) × Prefix => q.1.1)
          (f := fun _ => (none : Option Prefix))
          (g := fun (q : (Option Prefix × Option Prefix) × Prefix) (v : Prefix) => some (q.2 ++ v))
          (Primrec.fst.comp Primrec.fst) (Primrec.const none) ?_
        exact Primrec₂.mk (Primrec.option_some.comp
          (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      exact Primrec.list_foldl (α := List (Option Prefix)) (β := Option Prefix) (σ := Option Prefix)
        (f := id) (g := fun _ => some [])
        (h := fun _ ao => match ao.2, ao.1 with | some w, some v => some (w ++ v) | _, _ => none)
        Primrec.id (Primrec.const (some ([] : Prefix))) (hcomb.comp Primrec.snd)
    exact (hfold_opt.to_comp.comp hmap).of_eq fun l => by
      have haux : ∀ (xs : List Nat) (init : Option Prefix),
          (xs.map V).foldl (fun acc o =>
            match o, acc with | some w, some v => some (w ++ v) | _, _ => none) init =
          xs.foldl (fun acc i =>
            match V i, acc with | some w, some v => some (w ++ v) | _, _ => none) init := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a as ih => intro init; simp [List.map_cons, List.foldl_cons, ih]
      exact haux l (some [])
  have hcond : Computable (fun dn : Nat × Nat => decide ((unpairPath dn.1 dn.2).2 = 0)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hpath) (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun dn => by
      by_cases h : (unpairPath dn.1 dn.2).2 = 0 <;> simp [h]
  exact (Computable.cond hcond (hfold.comp (Computable.fst.comp hpath.to_comp))
    (Computable.const none)).of_eq fun dn => by
    rw [iterConcat_eq_fold_unpairPath V dn.1 dn.2]
    by_cases h : (unpairPath dn.1 dn.2).2 = 0 <;> simp [h]

/-- **Kučera's Shift-Null Theorem (`kucera_shift_null_effective`):**
If `S` is an effective `Π⁰_1` class with non-zero Cantor measure (`¬ HasMeasureZero S`), then the
set `{O | ∀ m, shiftSeq m O ∉ S}` of oracles having no shifted tail in `S` has effective
Martin-Löf measure zero (`EffectiveMeasureZero`). -/
theorem kucera_shift_null_effective {S : Set Seq} (hPi : IsEffectivePi01 S)
    (hpos : ¬ HasMeasureZero S) :
    EffectiveMeasureZero {A : Seq | ∀ m : Nat, shiftSeq m A ∉ S} := by
  obtain ⟨U, hUcomp, hSdef⟩ := hPi
  have hcompU : Computable U := computable_of_isComputablePrefixTest hUcomp
  let V := makePrefixFree U
  have hpd : PairwiseDisjoint V := makePrefixFree_pairwiseDisjoint U
  have hcompV : Computable V := computable_makePrefixFree hcompU
  have hposV : ¬ HasMeasureZero {A : Seq | ¬ InOpen V A} := by
    intro h0; apply hpos
    refine hasMeasureZero_mono (fun A hA => ?_) h0
    have hnotU : ¬ InOpen U A := (hSdef A).mp hA
    simpa [V, inOpen_makePrefixFree_iff] using hnotU
  obtain ⟨δ, hδpos, hδ⟩ := exists_gap_of_not_hasMeasureZero V hpd hposV
  let q : ℚ := 1 - δ
  have hqnn : 0 ≤ q := by
    have h0 := hδ 0
    have hz : partialMeasure V 0 = 0 := by simp [partialMeasure]
    linarith
  have hqlt : q < 1 := by linarith
  have hexC : ∃ c : Nat, q ^ c ≤ (1 : ℚ) / 2 := by
    by_cases hq0 : q = 0
    · exact ⟨1, by simp [hq0]⟩
    · have hqpos : 0 < q := lt_of_le_of_ne hqnn (Ne.symm hq0)
      have hinv : 1 < 1 / q := (one_lt_div hqpos).mpr hqlt
      have hdelta : 0 < 1 / q - 1 := by linarith
      obtain ⟨c, hc⟩ := exists_nat_gt_rat (1 / (1 / q - 1))
      refine ⟨c, ?_⟩
      have hbern : 1 + (c : ℚ) * (1 / q - 1) ≤ (1 / q) ^ c := by
        have hgen : ∀ (a : ℚ), 0 ≤ a → ∀ n : Nat, 1 + (n : ℚ) * a ≤ (1 + a) ^ n := by
          intro a ha n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ, Nat.cast_succ]
            have hna : 0 ≤ (n : ℚ) * a ^ 2 := by positivity
            nlinarith
        have h1 := hgen (1 / q - 1) (by linarith) c
        simpa [add_sub_cancel] using h1
      have hge2 : (2 : ℚ) ≤ (1 / q) ^ c := by
        have h2 : 1 < (c : ℚ) * (1 / q - 1) := by
          have := (div_lt_iff₀ hdelta).mp hc; linarith
        linarith
      have hpow : (1 / q) ^ c = 1 / q ^ c := by rw [one_div_pow]
      rw [hpow] at hge2
      have hqcp : 0 < q ^ c := pow_pos hqpos c
      have := (le_div_iff₀ hqcp).mp hge2
      linarith
  obtain ⟨c, hc⟩ := hexC
  let T : MartinLofTest :=
    { cover := fun k => iterConcat V (c * k)
      bound := fun k N => by
        have h1 := partialMeasure_iterConcat_le V q hqnn hδ (c * k) N
        have h2 : q ^ (c * k) ≤ ((1 : ℚ) / 2) ^ k := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg hqnn c) hc k
        have h3 : ((1 : ℚ) / 2) ^ k = (1 : ℚ) / (2 ^ k : ℚ) := by rw [one_div_pow]
        linarith }
  have hTcomp : IsComputableMLTest T := by
    refine isComputableMLTest_of_computable T ?_
    have hck : Computable (fun p : Nat => (c * (Nat.unpair p).1, (Nat.unpair p).2)) :=
      Computable.pair
        (Primrec.nat_mul.to_comp.comp (Computable.const c) (Computable.fst.comp Primrec.unpair.to_comp))
        (Computable.snd.comp Primrec.unpair.to_comp)
    exact primrec_encodeOptPrefix.to_comp.comp ((computable_iterConcat hcompV).comp hck)
  refine ⟨T, hTcomp, fun A hA k => ?_⟩
  apply inOpen_iterConcat_of_all_shifts V (c * k) A
  intro m
  have hnotS : shiftSeq m A ∉ S := hA m
  have hinU : InOpen U (shiftSeq m A) := not_not.mp ((hSdef _).not.mp hnotS)
  exact (inOpen_makePrefixFree_iff U _).mpr hinU

/-! ## Section 2: Flagship Theorem 1 (Book–Lutz–Wagner 1994 Probability vs. Randomness) -/

/-- **Flagship Theorem 1a (`blw94_prob_one_iff_contains_random`):**
For every finite-variation invariant effective `Σ⁰_2` oracle class `𝒞`, `μ(𝒞) = 1`
(`HasFullMeasure 𝒞`) **if and only if** `𝒞` contains an algorithmically random oracle `R`. -/
theorem blw94_prob_one_iff_contains_random {𝒞 : Set Seq}
    (hfv : ClosedUnderFiniteVariations 𝒞)
    (hSig : IsEffectiveSigma02 𝒞) :
    HasFullMeasure 𝒞 ↔ ∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞 := by
  constructor
  · intro hFull
    obtain ⟨R, hR𝒞, hRnot⟩ := exists_mem_inter_of_hasFullMeasure hFull hasMeasureZero_nonRandom
    exact ⟨R, not_not.mp hRnot, hR𝒞⟩
  · rintro ⟨R, hR, hR𝒞⟩
    obtain ⟨S, hPi, rfl⟩ := hSig
    obtain ⟨e, hRe⟩ := Set.mem_iUnion.mp hR𝒞
    have hpos : ¬ HasMeasureZero (S e) := by
      intro h0
      obtain ⟨T, hTcomp, hTcov⟩ := (effectivePi01_hasMeasureZero_iff_effective (hPi e)).mp h0
      exact hR T hTcomp (hTcov R hRe)
    obtain ⟨U, _, hSdef⟩ := hPi e
    have hsub : ∀ A, ¬ InOpen U A → A ∈ ⋃ i, S i := fun A hA =>
      Set.mem_iUnion.mpr ⟨e, (hSdef A).mpr hA⟩
    have hposU : ¬ HasMeasureZero {A : Seq | ¬ InOpen U A} := by
      intro h0; apply hpos
      exact hasMeasureZero_mono (fun A hA => (hSdef A).mp hA) h0
    exact hasFullMeasure_of_closed_subset_not_null hfv hsub hposU

/-- **Flagship Theorem 1b (`blw94_prob_one_iff_all_random`):**
When a finite-variation invariant effective `Σ⁰_2` oracle class `𝒞` is also closed under prefix
shifts (`ClosedUnderPrefixShifts 𝒞`), `μ(𝒞) = 1` **iff** `𝒞` contains some random oracle **iff**
`𝒞` contains **every** algorithmically random oracle! -/
theorem blw94_prob_one_iff_all_random {𝒞 : Set Seq}
    (hfv : ClosedUnderFiniteVariations 𝒞)
    (hsh : ClosedUnderPrefixShifts 𝒞)
    (hSig : IsEffectiveSigma02 𝒞) :
    (HasFullMeasure 𝒞 ↔ ∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞) ∧
    (HasFullMeasure 𝒞 ↔ ∀ R : Seq, IsRandomOracle R → R ∈ 𝒞) := by
  have h1 := blw94_prob_one_iff_contains_random hfv hSig
  refine ⟨h1, ?_⟩
  constructor
  · intro hFull R hR
    obtain ⟨R₀, hR₀, hR₀𝒞⟩ := h1.mp hFull
    obtain ⟨S, hPi, hEq⟩ := hSig
    rw [hEq] at hR₀𝒞 ⊢
    obtain ⟨e, hR₀e⟩ := Set.mem_iUnion.mp hR₀𝒞
    have hpos : ¬ HasMeasureZero (S e) := by
      intro h0
      obtain ⟨T, hTcomp, hTcov⟩ := (effectivePi01_hasMeasureZero_iff_effective (hPi e)).mp h0
      exact hR₀ T hTcomp (hTcov R₀ hR₀e)
    obtain ⟨T, hTcomp, hTcov⟩ := kucera_shift_null_effective (hPi e) hpos
    have hnot : ¬ (∀ m : Nat, shiftSeq m R ∉ S e) := fun hall =>
      hR T hTcomp (hTcov R hall)
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    have hmem : shiftSeq m R ∈ 𝒞 := by rw [hEq]; exact Set.mem_iUnion.mpr ⟨e, hm⟩
    have hRmem : R ∈ 𝒞 := hsh m R hmem
    rwa [hEq] at hRmem
  · intro hall
    obtain ⟨R, hR⟩ := exists_random_oracle
    exact h1.mpr ⟨R, hR, hall R hR⟩

/-! ## Section 3: Rational Chernoff Amplification & Exact Lazy Oracle Simulation -/

/-- Exact rational error-rate fraction for a Boolean predicate on `m`-bit strings. -/
def failFrac (m : Nat) (pred : Word → Bool) : ℚ :=
  (countTrueWords m pred : ℚ) / (2 ^ m : ℚ)

/-- Exact splitting of `allWordsOfLen (r + s)` into `r`-bit prefixes and `s`-bit suffixes. -/
theorem allWordsOfLen_add_eq_flatMap (r s : Nat) :
    allWordsOfLen (r + s) =
      (allWordsOfLen r).flatMap (fun u => (allWordsOfLen s).map (fun v => u ++ v)) := by
  induction r generalizing s with
  | zero =>
    simp [allWordsOfLen]
  | succ r ih =>
    have hadd : r + 1 + s = (r + s) + 1 := by omega
    rw [hadd]
    simp only [allWordsOfLen, List.flatMap_append, List.flatMap_map]
    rw [ih s]
    simp only [List.map_flatMap, List.map_map, Function.comp_def, List.cons_append]

/-- Weighted sum over `allWordsOfLen (r + s)` factors cleanly into nested sums over
`allWordsOfLen r` and `allWordsOfLen s`. -/
theorem sum_allWordsOfLen_add (r s : Nat) (f : Word → ℚ) :
    ((allWordsOfLen (r + s)).map f).sum =
      ((allWordsOfLen r).map (fun u => ((allWordsOfLen s).map (fun v => f (u ++ v))).sum)).sum := by
  rw [allWordsOfLen_add_eq_flatMap]
  have haux : ∀ (l : List Word),
      ((l.flatMap (fun u => (allWordsOfLen s).map (fun v => u ++ v))).map f).sum =
        (l.map (fun u => ((allWordsOfLen s).map (fun v => f (u ++ v))).sum)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih, List.map_map, Function.comp_def]
  exact haux (allWordsOfLen r)

/-- For `u.length = r`, `(u ++ v).take r = u` and `(u ++ v).drop r = v`. -/
theorem take_drop_append_exact {r : Nat} {u v : Word} (hu : u.length = r) :
    (u ++ v).take r = u ∧ (u ++ v).drop r = v := by
  subst hu
  exact ⟨List.take_left, List.drop_left⟩

/-- Exact moment-generating identity for `t` independent `r`-bit trials:
`∑_{bs ∈ {0,1}^{t*r}} 2^{countFail(bs)} = (2^r + countFail_1)^t` where `countFail_1` is the
number of failing `r`-bit strings. -/
theorem sum_two_pow_countChunkTrue (pred : Word → Bool) (r t : Nat) :
    ((allWordsOfLen (t * r)).map (fun bs => (2 : ℚ) ^ countChunkTrue pred r t bs)).sum =
      ((2 ^ r : ℚ) + (countTrueWords r pred : ℚ)) ^ t := by
  induction t with
  | zero =>
    simp [allWordsOfLen, countChunkTrue]
  | succ t ih =>
    have hmul : (t + 1) * r = r + t * r := by ring
    rw [hmul, sum_allWordsOfLen_add]
    have hinner : ∀ u ∈ allWordsOfLen r,
        ((allWordsOfLen (t * r)).map
          (fun v => (2 : ℚ) ^ countChunkTrue pred r (t + 1) (u ++ v))).sum =
        ((2 : ℚ) ^ (if pred u then 1 else 0)) *
          ((2 ^ r : ℚ) + (countTrueWords r pred : ℚ)) ^ t := by
      intro u hu
      have huL : u.length = r := (mem_allWordsOfLen_iff r u).mp hu
      have hmap : (allWordsOfLen (t * r)).map
          (fun v => (2 : ℚ) ^ countChunkTrue pred r (t + 1) (u ++ v)) =
          (allWordsOfLen (t * r)).map
            (fun v => (2 : ℚ) ^ (if pred u then 1 else 0) *
              (2 : ℚ) ^ countChunkTrue pred r t v) := by
        refine List.map_congr_left fun v _ => ?_
        simp only [countChunkTrue, (take_drop_append_exact huL).1,
          (take_drop_append_exact huL).2, pow_add]
      rw [hmap]
      have hmul_sum : ∀ (l : List Word) (c : ℚ) (g : Word → ℚ),
          (l.map (fun v => c * g v)).sum = c * (l.map g).sum := by
        intro l c g; induction l with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, mul_add]
      rw [hmul_sum, ih]
    have houter : ((allWordsOfLen r).map
        (fun u => ((allWordsOfLen (t * r)).map
          (fun v => (2 : ℚ) ^ countChunkTrue pred r (t + 1) (u ++ v))).sum)).sum =
        ((allWordsOfLen r).map
          (fun u => ((2 : ℚ) ^ (if pred u then 1 else 0)) *
            ((2 ^ r : ℚ) + (countTrueWords r pred : ℚ)) ^ t)).sum := by
      congr 1; exact List.map_congr_left hinner
    rw [houter]
    have hfactor : ∀ (l : List Word) (c : ℚ) (g : Word → ℚ),
        (l.map (fun u => g u * c)).sum = (l.map g).sum * c := by
      intro l c g; induction l with
      | nil => simp
      | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, add_mul]
    rw [hfactor]
    have hbase : ((allWordsOfLen r).map (fun u => (2 : ℚ) ^ (if pred u then 1 else 0))).sum =
        (2 ^ r : ℚ) + (countTrueWords r pred : ℚ) := by
      have haux : ∀ l : List Word,
          (l.map (fun u => (2 : ℚ) ^ (if pred u then 1 else 0))).sum =
            (l.length : ℚ) + ((l.filter pred).length : ℚ) := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, iha]
          cases pred a <;> simp <;> ring
      rw [haux, allWordsOfLen_length]
      unfold countTrueWords
      push_cast; rfl
    rw [hbase, pow_succ']

/-- Exact rational Chernoff majority bound: if `pred` is true on at most `1 / 3` of `r`-bit strings
(`3 * countTrueWords r pred ≤ 2 ^ r`), then over `t` independent `r`-bit trials, the fraction of
`t * r`-bit strings with `2 * countChunkTrue pred r t bs ≥ t` is at most `(4 / 3) ^ t / (2 ^ (t / 2))`
— cleanly packaged as `countTrueWords (t * r) (fun bs => decide (t ≤ 2 * countChunkTrue pred r t bs))`
times `9 ^ k ≤ 2 ^ (2 * k * r) * 8 ^ k` for `t = 2 * k`. -/
theorem chernoff_majority_even (pred : Word → Bool) (r k : Nat)
    (hfail : 3 * countTrueWords r pred ≤ 2 ^ r) :
    (countTrueWords (2 * k * r)
      (fun bs => decide (2 * k ≤ 2 * countChunkTrue pred r (2 * k) bs)) : ℚ) /
        (2 ^ (2 * k * r) : ℚ) ≤ ((8 : ℚ) / 9) ^ k := by
  have hmom := sum_two_pow_countChunkTrue pred r (2 * k)
  have hbase_le : (2 ^ r : ℚ) + (countTrueWords r pred : ℚ) ≤ ((4 : ℚ) / 3) * (2 ^ r : ℚ) := by
    have hq : (3 : ℚ) * (countTrueWords r pred : ℚ) ≤ (2 ^ r : ℚ) := by exact_mod_cast hfail
    linarith
  have hmom_le : ((allWordsOfLen (2 * k * r)).map
      (fun bs => (2 : ℚ) ^ countChunkTrue pred r (2 * k) bs)).sum ≤
      (((4 : ℚ) / 3) * (2 ^ r : ℚ)) ^ (2 * k) := by
    rw [hmom]
    exact pow_le_pow_left₀ (by positivity) hbase_le (2 * k)
  have hmarkov : (2 ^ k : ℚ) *
      (countTrueWords (2 * k * r)
        (fun bs => decide (2 * k ≤ 2 * countChunkTrue pred r (2 * k) bs)) : ℚ) ≤
      ((allWordsOfLen (2 * k * r)).map
        (fun bs => (2 : ℚ) ^ countChunkTrue pred r (2 * k) bs)).sum := by
    unfold countTrueWords
    have haux : ∀ l : List Word,
        (2 ^ k : ℚ) * ((l.filter (fun bs => decide (2 * k ≤ 2 * countChunkTrue pred r (2 * k) bs))).length : ℚ) ≤
          (l.map (fun bs => (2 : ℚ) ^ countChunkTrue pred r (2 * k) bs)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hge : 2 * k ≤ 2 * countChunkTrue pred r (2 * k) a
        · simp only [hge, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have hpow : (2 ^ k : ℚ) ≤ (2 : ℚ) ^ countChunkTrue pred r (2 * k) a := by
            have hk : k ≤ countChunkTrue pred r (2 * k) a := by omega
            exact pow_le_pow_right₀ (by norm_num) hk
          linarith
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hnn : (0 : ℚ) ≤ (2 : ℚ) ^ countChunkTrue pred r (2 * k) a := by positivity
          linarith
    exact haux (allWordsOfLen (2 * k * r))
  have hcomb := le_trans hmarkov hmom_le
  have hpow_rhs : (((4 : ℚ) / 3) * (2 ^ r : ℚ)) ^ (2 * k) =
      (2 ^ k : ℚ) * ((8 : ℚ) / 9) ^ k * (2 ^ (2 * k * r) : ℚ) := by
    rw [mul_pow, pow_mul ((4 : ℚ) / 3) 2 k, show ((4 : ℚ) / 3) ^ 2 = (16 : ℚ) / 9 by norm_num]
    have h16 : ((16 : ℚ) / 9) ^ k = (2 : ℚ) ^ k * ((8 : ℚ) / 9) ^ k := by
      rw [← mul_pow]; congr 1; norm_num
    rw [h16, ← pow_mul, show r * (2 * k) = 2 * k * r by ring]
  rw [hpow_rhs] at hcomb
  have hpos1 : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have hpos2 : (0 : ℚ) < (2 ^ (2 * k * r) : ℚ) := by positivity
  rw [div_le_iff₀ hpos2]
  have hcancel : (countTrueWords (2 * k * r)
      (fun bs => decide (2 * k ≤ 2 * countChunkTrue pred r (2 * k) bs)) : ℚ) ≤
      ((8 : ℚ) / 9) ^ k * (2 ^ (2 * k * r) : ℚ) := by
    nlinarith
  exact hcancel

/-- Key numerical contraction: `(8 / 9) ^ 6 < 1 / 2`. -/
theorem eight_ninths_pow_six_le_half : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by
  norm_num

/-- **Constructive `BPP` Amplification (`inBPP_amplify_exp`):**
Every `L ∈ BPP` has an amplified `WordProg` `B'` with polynomial coin bound `r'` whose error
probability on every input `x` is at most `1 / 2 ^ (2 * |x| + 2)` — summable over all `x : Word`
to at most `1`! -/
theorem inBPP_amplify_exp {L : Lang} (hL : InBPP L) :
    ∃ (B' : WordProg) (r' : PolyBound), ∀ x : Word,
      (countTrueWords (r'.eval x.length) (fun r => decide (B'.accepts (pairWord x r) ≠ L x)) : ℚ) /
        (2 ^ (r'.eval x.length) : ℚ) ≤ (1 : ℚ) / (2 ^ (2 * x.length + 2) : ℚ) := by
  obtain ⟨B, rB, hB⟩ := hL
  let tBound : PolyBound := PolyBound.linear 24
  let r' : PolyBound := tBound.mul rB
  let B' : WordProg := WordProg.majTrials B tBound rB
  refine ⟨B', r', fun x => ?_⟩
  have hrEq : r'.eval x.length = 2 * (12 * (x.length + 1)) * rB.eval x.length := by
    change (tBound.mul rB).eval x.length = _
    rw [PolyBound.eval_mul]
    simp only [tBound, PolyBound.linear, PolyBound.eval]
    ring
  have htEq : tBound.eval x.length = 2 * (12 * (x.length + 1)) := by
    simp only [tBound, PolyBound.linear, PolyBound.eval]; ring
  let errPred : Word → Bool := fun chunk => decide (B.accepts (pairWord x chunk) ≠ L x)
  have herr_le : 3 * countTrueWords (rB.eval x.length) errPred ≤ 2 ^ (rB.eval x.length) := by
    have hok := hB x
    have hsum : countTrueWords (rB.eval x.length) (fun r => decide (B.accepts (pairWord x r) = L x)) +
        countTrueWords (rB.eval x.length) errPred = 2 ^ (rB.eval x.length) := by
      unfold countTrueWords errPred
      have hpart : ∀ l : List Word,
          (l.filter (fun r => decide (B.accepts (pairWord x r) = L x))).length +
          (l.filter (fun r => decide (B.accepts (pairWord x r) ≠ L x))).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons r rs ih =>
          simp only [List.filter_cons]
          by_cases h : B.accepts (pairWord x r) = L x
          · have h1 : decide (B.accepts (pairWord x r) = L x) = true := decide_eq_true h
            have h2 : decide (B.accepts (pairWord x r) ≠ L x) = false := decide_eq_false (not_not.mpr h)
            rw [h1, h2]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · have h1 : decide (B.accepts (pairWord x r) = L x) = false := decide_eq_false h
            have h2 : decide (B.accepts (pairWord x r) ≠ L x) = true := decide_eq_true h
            rw [h1, h2]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
      rw [hpart, allWordsOfLen_length]
    omega
  have hchern := chernoff_majority_even errPred (rB.eval x.length) (12 * (x.length + 1)) herr_le
  have hsub : countTrueWords (2 * (12 * (x.length + 1)) * rB.eval x.length)
        (fun r => decide (B'.accepts (pairWord x r) ≠ L x)) ≤
      countTrueWords (2 * (12 * (x.length + 1)) * rB.eval x.length)
        (fun bs => decide (2 * (12 * (x.length + 1)) ≤
          2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs)) := by
    unfold countTrueWords
    have hle_list : ∀ l : List Word,
        (l.filter (fun r => decide (B'.accepts (pairWord x r) ≠ L x))).length ≤
        (l.filter (fun bs => decide (2 * (12 * (x.length + 1)) ≤
          2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs))).length := by
      intro l; induction l with
      | nil => exact le_refl 0
      | cons bs rest ih =>
        simp only [List.filter_cons]
        have himp : B'.accepts (pairWord x bs) ≠ L x →
            2 * (12 * (x.length + 1)) ≤
              2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs := by
          intro hne
          have hB' : B'.accepts (pairWord x bs) =
              decide (tBound.eval x.length ≤
                2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (tBound.eval x.length) bs) := by
            simp [B', WordProg.accepts, WordProg.eval, unpairWord_pairWord]
          rw [hB', htEq] at hne
          have hchunk_sum : ∀ (t : Nat) (s : Word),
              countChunkTrue (fun chunk => B.accepts (pairWord x chunk)) (rB.eval x.length) t s +
              countChunkTrue (fun chunk => !B.accepts (pairWord x chunk)) (rB.eval x.length) t s = t := by
            intro t; induction t with
            | zero => intro _; rfl
            | succ t iht =>
              intro s; simp only [countChunkTrue]
              have h1 := iht (s.drop (rB.eval x.length))
              have hbit : (if B.accepts (pairWord x (s.take (rB.eval x.length))) = true then 1 else 0) +
                  (if (!B.accepts (pairWord x (s.take (rB.eval x.length)))) = true then 1 else 0) = 1 := by
                cases B.accepts (pairWord x (s.take (rB.eval x.length))) <;> rfl
              omega
          cases hLx : L x with
          | true =>
            have hfalse : decide (2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs) = false := by
              rw [hLx] at hne; exact Bool.eq_false_iff.mpr hne
            have hlt : 2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                (rB.eval x.length) (2 * (12 * (x.length + 1))) bs < 2 * (12 * (x.length + 1)) := by
              simpa [decide_eq_false_iff_not] using hfalse
            have herr_eq : countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs =
                countChunkTrue (fun chunk => !B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs := by
              have hpeq : errPred = fun chunk => !B.accepts (pairWord x chunk) := by
                funext chunk; dsimp only [errPred]; rw [hLx]
                cases B.accepts (pairWord x chunk) <;> rfl
              rw [hpeq]
            have hs := hchunk_sum (2 * (12 * (x.length + 1))) bs
            omega
          | false =>
            have htrue : decide (2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs) = true := by
              rw [hLx] at hne
              cases h : decide (2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs)
              · exact absurd h hne
              · rfl
            have hge : 2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs :=
              of_decide_eq_true htrue
            have herr_eq : countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs =
                countChunkTrue (fun chunk => B.accepts (pairWord x chunk))
                  (rB.eval x.length) (2 * (12 * (x.length + 1))) bs := by
              have hpeq : errPred = fun chunk => B.accepts (pairWord x chunk) := by
                funext chunk; dsimp only [errPred]; rw [hLx]
                cases B.accepts (pairWord x chunk) <;> rfl
              rw [hpeq]
            omega
        by_cases h1 : B'.accepts (pairWord x bs) ≠ L x
        · have h2 := himp h1
          have hd1 : decide (B'.accepts (pairWord x bs) ≠ L x) = true := decide_eq_true h1
          have hd2 : decide (2 * (12 * (x.length + 1)) ≤
              2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs) = true :=
            decide_eq_true h2
          rw [hd1, hd2]
          simp only [↓reduceIte, List.length_cons]
          omega
        · have hd1 : decide (B'.accepts (pairWord x bs) ≠ L x) = false := decide_eq_false h1
          rw [hd1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : 2 * (12 * (x.length + 1)) ≤
              2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs
          · have hd2 : decide (2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs) = true :=
              decide_eq_true h2
            rw [hd2]; simp only [↓reduceIte, List.length_cons]; omega
          · have hd2 : decide (2 * (12 * (x.length + 1)) ≤
                2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs) = false :=
              decide_eq_false h2
            rw [hd2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hle_list _
  have hstep1 : (countTrueWords (r'.eval x.length) (fun r => decide (B'.accepts (pairWord x r) ≠ L x)) : ℚ) /
      (2 ^ (r'.eval x.length) : ℚ) ≤ ((8 : ℚ) / 9) ^ (12 * (x.length + 1)) := by
    rw [hrEq]
    calc (countTrueWords (2 * (12 * (x.length + 1)) * rB.eval x.length)
            (fun r => decide (B'.accepts (pairWord x r) ≠ L x)) : ℚ) /
            (2 ^ (2 * (12 * (x.length + 1)) * rB.eval x.length) : ℚ)
        ≤ (countTrueWords (2 * (12 * (x.length + 1)) * rB.eval x.length)
            (fun bs => decide (2 * (12 * (x.length + 1)) ≤
              2 * countChunkTrue errPred (rB.eval x.length) (2 * (12 * (x.length + 1))) bs)) : ℚ) /
            (2 ^ (2 * (12 * (x.length + 1)) * rB.eval x.length) : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsub) (by positivity)
      _ ≤ ((8 : ℚ) / 9) ^ (12 * (x.length + 1)) := hchern
  have hstep2 : ((8 : ℚ) / 9) ^ (12 * (x.length + 1)) ≤ (1 : ℚ) / (2 ^ (2 * x.length + 2) : ℚ) := by
    have hmul : 12 * (x.length + 1) = 6 * (2 * x.length + 2) := by omega
    rw [hmul, pow_mul]
    calc (((8 : ℚ) / 9) ^ 6) ^ (2 * x.length + 2)
        ≤ ((1 : ℚ) / 2) ^ (2 * x.length + 2) :=
          pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half _
      _ = (1 : ℚ) / (2 ^ (2 * x.length + 2) : ℚ) := by rw [one_div_pow]
  exact le_trans hstep1 hstep2

/-! ### Exact Cylinder Counting & `BPP ⊆ P^R` (for Every Random Oracle `R`) -/

/-- Checks whether a finite prefix `w` agrees with a partial bit specification `spec` at every
position `< w.length`. -/
def matchesSpec (spec : Nat → Option Bool) (w : Prefix) : Bool :=
  (List.range w.length).all fun i =>
    match spec i with
    | none => true
    | some b => decide (w.getD i false = b)

/-- Recursive decomposition of `matchesSpec` on `b :: v`. -/
theorem matchesSpec_cons (spec : Nat → Option Bool) (b : Bool) (v : Prefix) :
    matchesSpec spec (b :: v) =
      ((match spec 0 with | none => true | some b0 => decide (b = b0)) &&
        matchesSpec (fun i => spec (i + 1)) v) := by
  unfold matchesSpec
  rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
  rfl

/-- Exact cylinder count for partial bit specifications: among all `2 ^ M` prefixes of length `M`,
the number matching `spec` times `2 ^ (# specified positions < M)` equals `2 ^ M`. -/
theorem count_matchesSpec (M : Nat) (spec : Nat → Option Bool) :
    ((allWordsOfLen M).filter (matchesSpec spec)).length *
        2 ^ ((Finset.range M).filter (fun i => (spec i).isSome)).card =
      2 ^ M := by
  induction M generalizing spec with
  | zero =>
    simp [allWordsOfLen, matchesSpec]
  | succ M ih =>
    let spec' : Nat → Option Bool := fun i => spec (i + 1)
    have hcard : ((Finset.range (M + 1)).filter (fun i => (spec i).isSome)).card =
        (if (spec 0).isSome then 1 else 0) +
          ((Finset.range M).filter (fun i => (spec' i).isSome)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      dsimp only [spec']
      omega
    have hlen : ((allWordsOfLen (M + 1)).filter (matchesSpec spec)).length =
        ((allWordsOfLen M).filter (fun v => matchesSpec spec (false :: v))).length +
        ((allWordsOfLen M).filter (fun v => matchesSpec spec (true :: v))).length := by
      simp only [allWordsOfLen, List.filter_append, List.length_append, List.filter_map,
        List.length_map, Function.comp_def]
    rw [hlen, hcard]
    have hih := ih spec'
    cases h0 : spec 0 with
    | none =>
      have hF : (fun v => matchesSpec spec (false :: v)) = matchesSpec spec' := by
        funext v; simp [matchesSpec_cons, h0, spec']
      have hT : (fun v => matchesSpec spec (true :: v)) = matchesSpec spec' := by
        funext v; simp [matchesSpec_cons, h0, spec']
      rw [hF, hT]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.pow_succ]
      rw [Nat.add_mul, hih]; omega
    | some b0 =>
      cases b0 with
      | false =>
        have hF : (fun v => matchesSpec spec (false :: v)) = matchesSpec spec' := by
          funext v; simp [matchesSpec_cons, h0, spec']
        have hT : (fun v => matchesSpec spec (true :: v)) = fun _ => false := by
          funext v; simp [matchesSpec_cons, h0]
        rw [hF, hT]
        have hfilt0 : ((allWordsOfLen M).filter (fun _ => false)).length = 0 := by
          induction allWordsOfLen M <;> simp [*]
        rw [hfilt0, Nat.add_zero]
        simp only [Option.isSome_some, ↓reduceIte, Nat.add_comm 1, Nat.pow_succ]
        rw [← Nat.mul_assoc, hih]
      | true =>
        have hF : (fun v => matchesSpec spec (false :: v)) = fun _ => false := by
          funext v; simp [matchesSpec_cons, h0]
        have hT : (fun v => matchesSpec spec (true :: v)) = matchesSpec spec' := by
          funext v; simp [matchesSpec_cons, h0, spec']
        rw [hF, hT]
        have hfilt0 : ((allWordsOfLen M).filter (fun _ => false)).length = 0 := by
          induction allWordsOfLen M <;> simp [*]
        rw [hfilt0, Nat.zero_add]
        simp only [Option.isSome_some, ↓reduceIte, Nat.add_comm 1, Nat.pow_succ]
        rw [← Nat.mul_assoc, hih]

/-- Oracle machine compiling a coin-fed `WordProg` `B` (using `rBound(|x|)` coins) into an
`OracleWordProg` that reads fresh oracle bits at addresses `pairWord x (natToWord j)` for
`j = 0, ..., rBound(|x|) - 1`. -/
def oracleOfCoinProg (B : WordProg) (rBound : PolyBound) : OracleWordProg where
  queryBound := rBound
  queryLen := (PolyBound.linear 2).add rBound
  initState := .const (pairWord [] [])
  makeQuery := .queryAddrFromState
  stepState := .appendBitIncCounter
  finishOut := .runOnCollectedBits B

/-- Exact coin-tape extraction trace of `oracleOfCoinProg B rBound`. -/
theorem oracleOfCoinProg_eval (B : WordProg) (rBound : PolyBound) (O : Seq) (x : Word) :
    (oracleOfCoinProg B rBound).eval O x =
      B.eval (pairWord x ((List.range (rBound.eval x.length)).map
        (fun j => oracleAt O (pairWord x (natToWord j))))) := by
  let qLen := ((PolyBound.linear 2).add rBound).eval x.length
  have hqLen_ge : ∀ j < rBound.eval x.length, (pairWord x (natToWord j)).length ≤ qLen := by
    intro j hj
    have h1 : (natToWord j).length ≤ j := natToWord_length_le j
    have h2 := (PolyBound.linear 2).le_add rBound x.length
    have hlin : (PolyBound.linear 2).eval x.length = 2 * x.length + 2 := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    simp only [pairWord_length]
    change _ ≤ ((PolyBound.linear 2).add rBound).eval x.length
    omega
  have hloop : ∀ (k j₀ : Nat) (bits : Word), j₀ + k ≤ rBound.eval x.length →
      oracleLoop qLen WordProg.queryAddrFromState.eval WordProg.appendBitIncCounter.eval
        O x k (pairWord (natToWord j₀) bits) =
      pairWord (natToWord (j₀ + k))
        (bits ++ (List.range k).map (fun t => oracleAt O (pairWord x (natToWord (j₀ + t))))) := by
    intro k; induction k with
    | zero => intro j₀ bits _; simp [oracleLoop]
    | succ k ih =>
      intro j₀ bits hle
      simp only [oracleLoop]
      have hj₀ : j₀ < rBound.eval x.length := by omega
      have hmq : (WordProg.queryAddrFromState.eval
          (pairWord x (pairWord (natToWord j₀) bits))).take qLen = pairWord x (natToWord j₀) := by
        simp only [WordProg.eval, unpairWord_pairWord]
        exact List.take_of_length_le (hqLen_ge j₀ hj₀)
      rw [hmq]
      have hstep : WordProg.appendBitIncCounter.eval
          (pairWord x (pairWord (pairWord (natToWord j₀) bits)
            [oracleAt O (pairWord x (natToWord j₀))])) =
          pairWord (natToWord (j₀ + 1)) (bits ++ [oracleAt O (pairWord x (natToWord j₀))]) := by
        simp [WordProg.eval, unpairWord_pairWord, wordToNat_natToWord]
      rw [hstep, ih (j₀ + 1) _ (by omega)]
      have hadd : j₀ + 1 + k = j₀ + (k + 1) := by omega
      rw [hadd, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.append_assoc, List.singleton_append]
      congr 2; congr 1; congr 1
      funext t; congr 2; congr 1; omega
  unfold OracleWordProg.eval oracleOfCoinProg
  dsimp only
  simp only [WordProg.eval, unpairWord_pairWord]
  have hloop0 := hloop (rBound.eval x.length) 0 [] (by omega)
  simp only [natToWord, Nat.zero_add, List.nil_append] at hloop0
  change B.eval (pairWord x (unpairWord (oracleLoop qLen WordProg.queryAddrFromState.eval
    WordProg.appendBitIncCounter.eval O x (rBound.eval x.length) (pairWord [] []))).2) = _
  rw [hloop0, unpairWord_pairWord]

/-- All prefixes `w` of length `2 ^ (M.queryLen(|x|) + 1)` on which `M` disagrees with `b` on `x`. -/
def badWordsFor (M : OracleWordProg) (x : Word) (b : Bool) : List Prefix :=
  (allWordsOfLen (2 ^ (M.queryLen.eval x.length + 1))).filter
    (fun w => decide (M.accepts (ofPrefix w) x ≠ b))

/-- `Primrec₂` for `badWordsFor M`. -/
theorem primrec_badWordsFor (M : OracleWordProg) : Primrec₂ (badWordsFor M) := by
  have hlen : Primrec (fun xb : Word × Bool => 2 ^ (M.queryLen.eval xb.1.length + 1)) :=
    primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.succ.comp ((primrec_polyBound_eval M.queryLen).comp
        (Primrec.list_length.comp Primrec.fst)))
  have hwords : Primrec (fun xb : Word × Bool =>
      allWordsOfLen (2 ^ (M.queryLen.eval xb.1.length + 1))) :=
    primrec_allWordsOfLen.comp hlen
  have hacc : Primrec (fun q : (Word × Bool) × Prefix => M.accepts (ofPrefix q.2) q.1.1) :=
    (primrec_oracleWordProg_accepts_prefix M).comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hpred : PrimrecPred (fun q : (Word × Bool) × Prefix => M.accepts (ofPrefix q.2) q.1.1 ≠ q.1.2) :=
    PrimrecPred.not (Primrec.eq.comp hacc (Primrec.snd.comp Primrec.fst))
  refine Primrec₂.mk ((Primrec.listFilterMap hwords
    (Primrec₂.mk (f := fun (xb : Word × Bool) (w : Prefix) =>
      if M.accepts (ofPrefix w) xb.1 ≠ xb.2 then some w else none)
      (Primrec.ite hpred (Primrec.option_some.comp Primrec.snd) (Primrec.const none)))).of_eq
      fun xb => ?_)
  unfold badWordsFor
  induction allWordsOfLen (2 ^ (M.queryLen.eval xb.1.length + 1)) with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : M.accepts (ofPrefix w) xb.1 ≠ xb.2
    · have hd : decide (M.accepts (ofPrefix w) xb.1 ≠ xb.2) = true := decide_eq_true h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), hd, ite_eq_left_of_eq_true _ _ (eq_true rfl), ih]
    · have hd : decide (M.accepts (ofPrefix w) xb.1 ≠ xb.2) = false := decide_eq_false h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), hd,
        ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ih]

/-- Exact cylinder measure of `badWordsFor (oracleOfCoinProg B rBound) x b` equals the exact coin
disagreement fraction of `B` on `x`. -/
theorem badWordsFor_oracleOfCoinProg_measure (B : WordProg) (rBound : PolyBound) (x : Word) (b : Bool) :
    ((badWordsFor (oracleOfCoinProg B rBound) x b).map cylMeasure).sum =
      (countTrueWords (rBound.eval x.length) (fun r => decide (B.accepts (pairWord x r) ≠ b)) : ℚ) /
        (2 ^ (rBound.eval x.length) : ℚ) := by
  let M := oracleOfCoinProg B rBound
  let L := 2 ^ (M.queryLen.eval x.length + 1)
  let m := rBound.eval x.length
  let extract : Prefix → Word := fun w =>
    (List.range m).map (fun j => w.getD (wordToNat (pairWord x (natToWord j))) false)
  have hidx_lt : ∀ j < m, wordToNat (pairWord x (natToWord j)) < L := by
    intro j hj
    have h1 : (natToWord j).length ≤ j := natToWord_length_le j
    have h2 := (PolyBound.linear 2).le_add rBound x.length
    have hlin : (PolyBound.linear 2).eval x.length = 2 * x.length + 2 := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hlen : (pairWord x (natToWord j)).length ≤ M.queryLen.eval x.length := by
      simp only [M, oracleOfCoinProg, pairWord_length]
      omega
    have hpow := wordToNat_lt_two_pow (pairWord x (natToWord j))
    have hmono : 2 ^ ((pairWord x (natToWord j)).length + 1) ≤ L :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hlen)
    omega
  have haddr_inj : Function.Injective (fun j : Nat => wordToNat (pairWord x (natToWord j))) := by
    intro j₁ j₂ h
    have h1 := wordToNat_injective h
    have h2 := (pairWord_injective h1).2
    exact natToWord_injective h2
  have hfiber : ∀ r ∈ allWordsOfLen m,
      ((allWordsOfLen L).filter (fun w => decide (extract w = r))).length * 2 ^ m = 2 ^ L := by
    intro r hr
    have hrL : r.length = m := (mem_allWordsOfLen_iff m r).mp hr
    let addr : Nat → Nat := fun j => wordToNat (pairWord x (natToWord j))
    let spec : Nat → Option Bool := fun i =>
      match (List.range m).find? (fun j => addr j == i) with
      | none => none
      | some j => r[j]?
    have hspec_addr : ∀ j (hj : j < m), spec (addr j) = some (r[j]'(by omega)) := by
      intro j hj
      have hfind : (List.range m).find? (fun t => addr t == addr j) = some j := by
        cases hf : (List.range m).find? (fun t => addr t == addr j) with
        | none =>
          exfalso
          have hno := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
          simp at hno
        | some t =>
          have ht := List.find?_some hf
          simp only [beq_iff_eq] at ht
          have heq : t = j := haddr_inj ht
          subst heq; rfl
      have hjr : j < r.length := by omega
      simp only [spec, hfind]
      exact List.getElem?_eq_getElem hjr
    have hspec_some : ∀ i, (spec i).isSome = true ↔ ∃ j < m, addr j = i := by
      intro i
      unfold spec
      cases hf : (List.range m).find? (fun t => addr t == i) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j hj heq
        have hno := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
        simp [heq] at hno
      | some t =>
        have htMem : t ∈ List.range m := List.mem_of_find?_eq_some hf
        have htLt : t < m := List.mem_range.mp htMem
        have htEq : addr t = i := by
          have hs := List.find?_some hf
          exact beq_iff_eq.mp hs
        have htr : t < r.length := by omega
        dsimp only
        rw [List.getElem?_eq_getElem htr]
        exact ⟨fun _ => ⟨t, htLt, htEq⟩, fun _ => rfl⟩
    have hmatch : ∀ w ∈ allWordsOfLen L,
        decide (extract w = r) = matchesSpec spec w := by
      intro w hw
      have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp hw
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, matchesSpec, List.all_eq_true, List.mem_range, hwL]
      constructor
      · intro heq i _
        cases hsi : spec i with
        | none => rfl
        | some b =>
          have his : (spec i).isSome = true := by simp [hsi]
          obtain ⟨j, hj, rfl⟩ := (hspec_some i).mp his
          rw [hspec_addr j hj] at hsi
          have hb : b = r[j]'(by omega) := (Option.some.inj hsi).symm
          subst hb
          simp only [decide_eq_true_eq]
          have hget := congrArg (fun l : Word => l.getD j false) heq
          have hjr : j < r.length := by omega
          have hje : j < (extract w).length := by simp [extract, hj]
          have hlhs : (extract w).getD j false = w.getD (addr j) false := by
            rw [List.getD, List.getElem?_eq_getElem hje, Option.getD_some]
            simp only [extract, addr, List.getElem_map, List.getElem_range]
          have hrhs : r.getD j false = r[j]'hjr := by
            simp only [List.getD, List.getElem?_eq_getElem hjr, Option.getD_some]
          rw [hlhs, hrhs] at hget
          exact hget
      · intro hall
        apply List.ext_getElem (by simp [extract, hrL])
        intro j hj1 hj2
        have hj : j < m := by simp [extract] at hj1; exact hj1
        have hltL : addr j < L := hidx_lt j hj
        have h1 := hall (addr j) hltL
        rw [hspec_addr j hj] at h1
        simp only [decide_eq_true_eq] at h1
        simpa [extract, addr] using h1
    have hfilt_eq : (allWordsOfLen L).filter (fun w => decide (extract w = r)) =
        (allWordsOfLen L).filter (matchesSpec spec) :=
      List.filter_congr hmatch
    have hset_eq : (Finset.range L).filter (fun i => (spec i).isSome) =
        (Finset.range m).image addr := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hspec_some]
      constructor
      · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨hidx_lt j hj, j, hj, rfl⟩
    have hcard : ((Finset.range L).filter (fun i => (spec i).isSome)).card = m := by
      rw [hset_eq, Finset.card_image_of_injective _ haddr_inj, Finset.card_range]
    rw [hfilt_eq, ← hcard]
    exact count_matchesSpec L spec
  have hbad_eq : badWordsFor M x b =
      (allWordsOfLen L).filter (fun w => decide (B.accepts (pairWord x (extract w)) ≠ b)) := by
    unfold badWordsFor
    refine List.filter_congr fun w _ => ?_
    have hev : M.accepts (ofPrefix w) x = B.accepts (pairWord x (extract w)) := by
      unfold OracleWordProg.accepts WordProg.accepts
      rw [oracleOfCoinProg_eval]
      rfl
    rw [hev]
  have hsum_fib : (badWordsFor M x b).length * 2 ^ m =
      countTrueWords m (fun r => decide (B.accepts (pairWord x r) ≠ b)) * 2 ^ L := by
    rw [hbad_eq]
    have hpart : ∀ (l : List Prefix), (∀ w ∈ l, extract w ∈ allWordsOfLen m) →
        (l.filter (fun w => decide (B.accepts (pairWord x (extract w)) ≠ b))).length =
        (((allWordsOfLen m).filter (fun r => decide (B.accepts (pairWord x r) ≠ b))).map
          (fun r => (l.filter (fun w => decide (extract w = r))).length)).sum := by
      intro l hl
      have hsum_nodup : ∀ (rs : List Word), rs.Nodup →
          ∀ (w : Prefix), w ∈ l →
            (if decide (extract w ∈ rs) then 1 else 0) =
            (rs.map (fun r => if decide (extract w = r) then 1 else 0)).sum := by
        intro rs hnd w _
        induction rs with
        | nil => simp
        | cons r0 rs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          by_cases heq : extract w = r0
          · subst heq
            have h0 : (rs.map (fun r => if decide (extract w = r) then 1 else 0)).sum = 0 := by
              have haux : ∀ s : List Word, extract w ∉ s →
                  (s.map (fun r => if decide (extract w = r) then 1 else 0)).sum = 0 := by
                intro s hs; induction s with
                | nil => rfl
                | cons a as iha =>
                  have hne : extract w ≠ a := fun h => hs (h ▸ List.mem_cons_self)
                  simp only [List.map_cons, List.sum_cons, hne, decide_false, Bool.false_eq_true,
                    ↓reduceIte, Nat.zero_add]
                  exact iha (fun hm => hs (List.mem_cons_of_mem _ hm))
              exact haux rs hnot
            rw [h0]
            simp
          · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, false_or, Nat.zero_add]
            exact ih hnd'
      have hswap : ∀ (rs : List Word) (xs : List Prefix),
          (rs.map (fun r => (xs.filter (fun w => decide (extract w = r))).length)).sum =
          (xs.map (fun w => (rs.map (fun r => if decide (extract w = r) then 1 else 0)).sum)).sum := by
        intro rs xs
        induction xs with
        | nil =>
          simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
          induction rs <;> simp [*]
        | cons w ws ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
          clear ih
          induction rs with
          | nil => simp
          | cons r0 rs ihr =>
            simp only [List.map_cons, List.sum_cons]
            by_cases h : extract w = r0
            · have hd : decide (extract w = r0) = true := decide_eq_true h
              rw [hd]; simp only [↓reduceIte, List.length_cons]; omega
            · have hd : decide (extract w = r0) = false := decide_eq_false h
              rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      let badR := (allWordsOfLen m).filter (fun r => decide (B.accepts (pairWord x r) ≠ b))
      have hndR : badR.Nodup := (allWordsOfLen_nodup m).filter _
      rw [hswap badR l]
      have hlen_sum : ∀ xs : List Prefix, (∀ w ∈ xs, extract w ∈ allWordsOfLen m) →
          (xs.filter (fun w => decide (B.accepts (pairWord x (extract w)) ≠ b))).length =
          (xs.map (fun w => if decide (extract w ∈ badR) then 1 else 0)).sum := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          have hwM : extract w ∈ allWordsOfLen m := hxs w List.mem_cons_self
          have hmem : extract w ∈ badR ↔ B.accepts (pairWord x (extract w)) ≠ b := by
            simp [badR, hwM]
          have ih' := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          by_cases h : B.accepts (pairWord x (extract w)) ≠ b
          · have hm : extract w ∈ badR := hmem.mpr h
            have hd1 : decide (B.accepts (pairWord x (extract w)) ≠ b) = true := decide_eq_true h
            have hd2 : decide (extract w ∈ badR) = true := decide_eq_true hm
            rw [hd1, hd2]; simp only [↓reduceIte, List.length_cons, ih']; omega
          · have hm : extract w ∉ badR := fun hc => h (hmem.mp hc)
            have hd1 : decide (B.accepts (pairWord x (extract w)) ≠ b) = false := decide_eq_false h
            have hd2 : decide (extract w ∈ badR) = false := decide_eq_false hm
            rw [hd1, hd2]; simp only [Bool.false_eq_true, ↓reduceIte, ih']; omega
      rw [hlen_sum l hl]
      congr 1
      exact List.map_congr_left fun w hw => hsum_nodup badR hndR w hw
    have hexM : ∀ w ∈ allWordsOfLen L, extract w ∈ allWordsOfLen m := fun w _ =>
      (mem_allWordsOfLen_iff m _).mpr (by simp [extract])
    rw [hpart (allWordsOfLen L) hexM]
    let badR := (allWordsOfLen m).filter (fun r => decide (B.accepts (pairWord x r) ≠ b))
    have hmul_sum : ∀ rs : List Word, (∀ r ∈ rs, r ∈ allWordsOfLen m) →
        (rs.map (fun r => ((allWordsOfLen L).filter (fun w => decide (extract w = r))).length)).sum *
          2 ^ m = rs.length * 2 ^ L := by
      intro rs hrs; induction rs with
      | nil => simp
      | cons r0 rs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
        rw [hfiber r0 (hrs r0 List.mem_cons_self),
          ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))]
        ring
    exact hmul_sum badR (fun r hr => List.mem_of_mem_filter hr)
  have hmeas_bad : ((badWordsFor M x b).map cylMeasure).sum =
      ((badWordsFor M x b).length : ℚ) / (2 ^ L : ℚ) := by
    have haux : ∀ l : List Prefix, (∀ w ∈ l, w.length = L) →
        (l.map cylMeasure).sum = (l.length : ℚ) / (2 ^ L : ℚ) := by
      intro l hl; induction l with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
        unfold cylMeasure
        rw [hl w List.mem_cons_self, add_div]; ring
    exact haux (badWordsFor M x b) (fun w hw =>
      (mem_allWordsOfLen_iff L w).mp (List.mem_of_mem_filter hw))
  rw [hmeas_bad]
  have hq : ((badWordsFor M x b).length : ℚ) * (2 ^ m : ℚ) =
      (countTrueWords m (fun r => decide (B.accepts (pairWord x r) ≠ b)) : ℚ) * (2 ^ L : ℚ) := by
    exact_mod_cast hsum_fib
  have hposL : (2 : ℚ) ^ L ≠ 0 := by positivity
  have hposM : (2 : ℚ) ^ m ≠ 0 := by positivity
  rw [div_eq_div_iff hposL hposM]
  exact hq

/-- Helper: `Computable` for `List.map f` when `f : Word → Bool` is `Computable`. -/
theorem computable_list_map_bool {f : Word → Bool} (hf : Computable f) :
    Computable (fun l : List Word => l.map f) := by
  have hcode : Computable (fun l : List Word =>
      Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
        (fun i acc => acc ++ [f (l.getD i [])]) l.length) := by
    have hget : Computable (fun q : List Word × Nat × List Bool => q.1.getD q.2.1 []) :=
      (Primrec.list_getD ([] : Word)).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hstep : Computable (fun q : List Word × Nat × List Bool =>
        q.2.2 ++ [f (q.1.getD q.2.1 [])]) :=
      Primrec.list_append.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (hf.comp hget) (Computable.const ([] : List Bool)))
    exact @Computable.nat_rec (List Word) (List Bool) _ _
      List.length (fun _ => ([] : List Bool))
      (fun l p => p.2 ++ [f (l.getD p.1 [])])
      Primrec.list_length.to_comp (Computable.const ([] : List Bool)) (Computable.to₂ hstep)
  refine hcode.of_eq fun l => ?_
  have hgen : ∀ k ≤ l.length,
      Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
        (fun i acc => acc ++ [f (l.getD i [])]) k = (l.take k).map f := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      dsimp only
      rw [ih (Nat.le_of_succ_le hk)]
      have hlt : k < l.length := by omega
      have hget : l.getD k [] = l[k]'hlt := by simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      have htake : l.take (k + 1) = l.take k ++ [l[k]'hlt] := List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.map_singleton]
  simpa [List.take_length] using hgen l.length (le_refl _)

/-- Helper: flattens all error prefixes of `M` against `L` across all words of exact length `len`. -/
def errSliceList (M : OracleWordProg) (L : Lang) (len : Nat) : List Prefix :=
  (allWordsOfLen len).flatMap (fun x => badWordsFor M x (L x))

/-- `Computable` for `errSliceList M L` whenever `IsComputableLang L`. -/
theorem computable_errSliceList (M : OracleWordProg) {L : Lang} (hL : IsComputableLang L) :
    Computable (errSliceList M L) := by
  have hpair : Computable (fun len : Nat =>
      (allWordsOfLen len).zip ((allWordsOfLen len).map L)) := by
    have hzip : Primrec₂ (List.zip (α := Word) (β := Bool)) := by
      have hrec : Primrec (fun p : List Word × List Bool =>
          Nat.rec (motive := fun _ => List (Word × Bool)) ([] : List (Word × Bool))
            (fun i acc =>
              match p.1[i]?, p.2[i]? with
              | some a, some b => acc ++ [(a, b)]
              | _, _ => acc) p.1.length) := by
        have hstep : Primrec (fun q : (List Word × List Bool) × Nat × List (Word × Bool) =>
            match q.1.1[q.2.1]?, q.1.2[q.2.1]? with
            | some a, some b => q.2.2 ++ [(a, b)]
            | _, _ => q.2.2) := by
          have ho1 : Primrec (fun q : (List Word × List Bool) × Nat × List (Word × Bool) => q.1.1[q.2.1]?) :=
            Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
          have hinner : Primrec₂ (fun (q : (List Word × List Bool) × Nat × List (Word × Bool)) (a : Word) =>
              Option.casesOn (motive := fun _ => List (Word × Bool)) q.1.2[q.2.1]? q.2.2
                (fun b => q.2.2 ++ [(a, b)])) := by
            refine Primrec₂.mk ?_
            have ho2 : Primrec (fun r : ((List Word × List Bool) × Nat × List (Word × Bool)) × Word =>
                r.1.1.2[r.1.2.1]?) :=
              Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            have hcons : Primrec₂ (fun (r : ((List Word × List Bool) × Nat × List (Word × Bool)) × Word)
                (b : Bool) => r.1.2.2 ++ [(r.2, b)]) :=
              Primrec₂.mk (Primrec.list_append.comp
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.list_cons.comp
                  (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
                  (Primrec.const ([] : List (Word × Bool)))))
            exact Primrec.option_casesOn ho2
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hcons
          exact (Primrec.option_casesOn ho1 (Primrec.snd.comp Primrec.snd) hinner).of_eq fun q => by
            cases q.1.1[q.2.1]? <;> cases q.1.2[q.2.1]? <;> rfl
        have hiter : Primrec (fun p : List Word × List Bool =>
            Nat.iterate (fun s : Nat × List (Word × Bool) =>
              (s.1 + 1, match p.1[s.1]?, p.2[s.1]? with
                | some a, some b => s.2 ++ [(a, b)]
                | _, _ => s.2))
              p.1.length (0, ([] : List (Word × Bool)))) :=
          Primrec.nat_iterate (Primrec.list_length.comp Primrec.fst)
            (Primrec.const (0, ([] : List (Word × Bool))))
            (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) hstep)
        refine (Primrec.snd.comp hiter).of_eq fun p => ?_
        have hiter_eq : ∀ k : Nat,
            Nat.iterate (fun s : Nat × List (Word × Bool) =>
              (s.1 + 1, match p.1[s.1]?, p.2[s.1]? with
                | some a, some b => s.2 ++ [(a, b)]
                | _, _ => s.2)) k (0, ([] : List (Word × Bool))) =
            (k, Nat.rec (motive := fun _ => List (Word × Bool)) ([] : List (Word × Bool))
              (fun i acc =>
                match p.1[i]?, p.2[i]? with
                | some a, some b => acc ++ [(a, b)]
                | _, _ => acc) k) := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]
        exact congrArg Prod.snd (hiter_eq p.1.length)
      refine Primrec₂.mk (hrec.of_eq fun p => ?_)
      rcases p with ⟨xs, ys⟩
      have hgen : ∀ k ≤ xs.length,
          Nat.rec (motive := fun _ => List (Word × Bool)) ([] : List (Word × Bool))
            (fun i acc =>
              match xs[i]?, ys[i]? with
              | some a, some b => acc ++ [(a, b)]
              | _, _ => acc) k = (xs.take k).zip (ys.take k) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          dsimp only
          rw [ih (Nat.le_of_succ_le hk)]
          have hkx : k < xs.length := by omega
          rw [List.getElem?_eq_getElem hkx]
          by_cases hky : k < ys.length
          · rw [List.getElem?_eq_getElem hky, List.take_succ_eq_append_getElem hkx,
              List.take_succ_eq_append_getElem hky, List.zip_append (by simp; omega)]
            simp
          · have hge : ys.length ≤ k := Nat.le_of_not_lt hky
            rw [List.getElem?_eq_none hge, List.take_of_length_le hge,
              List.take_of_length_le (by omega : ys.length ≤ k + 1),
              List.take_succ_eq_append_getElem hkx]
            have hzip_drop : ∀ (u : List Word) (a : Word) (v : List Bool),
                v.length ≤ u.length → (u ++ [a]).zip v = u.zip v := by
              intro u a v huv
              induction u generalizing v with
              | nil =>
                have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by
                  have h0 : v.length ≤ 0 := huv; omega)
                subst hv0; rfl
              | cons u0 us ihu =>
                cases v with
                | nil => rfl
                | cons v0 vs =>
                  simp only [List.cons_append, List.zip_cons_cons]
                  congr 1; exact ihu vs (by simp only [List.length_cons] at huv; omega)
            have hlen_le : ys.length ≤ (xs.take k).length := by
              rw [List.length_take]; omega
            exact (hzip_drop (xs.take k) _ ys hlen_le).symm
      have h1 := hgen xs.length (le_refl _)
      rw [List.take_length] at h1
      rw [h1]
      have hzip_take : ∀ (u : List Word) (v : List Bool), u.zip (v.take u.length) = u.zip v := by
        intro u; induction u with
        | nil => intro _; simp
        | cons u0 us ihu =>
          intro v; cases v with
          | nil => rfl
          | cons v0 vs => simp [ihu]
      exact hzip_take xs ys
    exact hzip.to_comp.comp primrec_allWordsOfLen.to_comp
      ((computable_list_map_bool hL).comp primrec_allWordsOfLen.to_comp)
  have hflat : Primrec (fun l : List (Word × Bool) =>
      l.flatMap (fun xb => badWordsFor M xb.1 xb.2)) := by
    have hfold : Primrec (fun l : List (Word × Bool) =>
        l.foldl (fun acc xb => acc ++ badWordsFor M xb.1 xb.2) ([] : List Prefix)) :=
      Primrec.list_foldl (α := List (Word × Bool)) (β := Word × Bool) (σ := List Prefix)
        (f := id) (g := fun _ => []) (h := fun _ ax => ax.1 ++ badWordsFor M ax.2.1 ax.2.2)
        Primrec.id (Primrec.const [])
        (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
          ((primrec_badWordsFor M).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    refine hfold.of_eq fun l => ?_
    have haux : ∀ (xs : List (Word × Bool)) (acc : List Prefix),
        xs.foldl (fun a xb => a ++ badWordsFor M xb.1 xb.2) acc =
        acc ++ xs.flatMap (fun xb => badWordsFor M xb.1 xb.2) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons xb rest ih => intro acc; simp [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
    simpa using haux l []
  refine (hflat.to_comp.comp hpair).of_eq fun len => ?_
  have hzip_map : ∀ xs : List Word,
      (xs.zip (xs.map L)).flatMap (fun xb => badWordsFor M xb.1 xb.2) =
      xs.flatMap (fun x => badWordsFor M x (L x)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih]
  exact hzip_map (allWordsOfLen len)

/-- **Borel–Cantelli `BPP ⊆ P^R` Theorem (`inBPP_subset_oracleInP_of_random`):**
Every `BPP` language is decided in deterministic polynomial time `P^R` relative to **every**
algorithmically random oracle `R`. -/
theorem inBPP_subset_oracleInP_of_random {L : Lang} (hL : InBPP L) {R : Seq}
    (hR : IsRandomOracle R) : OracleInP R L := by
  obtain ⟨B', r', herr⟩ := inBPP_amplify_exp hL
  let M := oracleOfCoinProg B' r'
  have hslice_meas : ∀ len : Nat,
      ((errSliceList M L len).map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ (len + 1) : ℚ) := by
    intro len
    unfold errSliceList
    have hflat_sum : ∀ xs : List Word,
        ((xs.flatMap (fun x => badWordsFor M x (L x))).map cylMeasure).sum =
        (xs.map (fun x => ((badWordsFor M x (L x)).map cylMeasure).sum)).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih]
    rw [hflat_sum]
    have hterm : ∀ x ∈ allWordsOfLen len,
        ((badWordsFor M x (L x)).map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ (2 * len + 2) : ℚ) := by
      intro x hx
      have hxL : x.length = len := (mem_allWordsOfLen_iff len x).mp hx
      rw [badWordsFor_oracleOfCoinProg_measure, ← hxL]
      exact herr x
    have hsum_le : ∀ (xs : List Word) (c : ℚ), (∀ x ∈ xs, ((badWordsFor M x (L x)).map cylMeasure).sum ≤ c) →
        (xs.map (fun x => ((badWordsFor M x (L x)).map cylMeasure).sum)).sum ≤ (xs.length : ℚ) * c := by
      intro xs c hle; induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have h1 := hle x List.mem_cons_self
        have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        linarith
    have h1 := hsum_le (allWordsOfLen len) ((1 : ℚ) / (2 ^ (2 * len + 2) : ℚ)) hterm
    rw [allWordsOfLen_length] at h1
    have h2 : ((2 ^ len : Nat) : ℚ) * ((1 : ℚ) / (2 ^ (2 * len + 2) : ℚ)) ≤
        (1 : ℚ) / (2 ^ (len + 1) : ℚ) := by
      push_cast
      have hpow : (2 : ℚ) ^ (2 * len + 2) = (2 : ℚ) ^ len * (2 : ℚ) ^ (len + 1) * 2 := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hne1 : (2 : ℚ) ^ len ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ (len + 1) ≠ 0 := by positivity
      rw [hpow]; field_simp [hne1, hne2]; norm_num
    exact le_trans h1 h2
  let T : MartinLofTest :=
    { cover := fun k => interleaveTests (fun e i => (errSliceList M L (k + e))[i]?)
      bound := fun k N =>
        partialMeasure_interleave_le (fun e i => (errSliceList M L (k + e))[i]?) k
          (fun e M' => le_trans (partialMeasure_list_le _ M') (hslice_meas (k + e))) N }
  have hTcomp : IsComputableMLTest T := by
    have hLcomp : IsComputableLang L := inBPP_isComputableLang hL
    have hsliceComp : Computable (errSliceList M L) := computable_errSliceList M hLcomp
    refine isComputableMLTest_of_computable T ?_
    have hcov : Computable (fun p : Nat =>
        let l := errSliceList M L ((Nat.unpair p).1 + (Nat.unpair (Nat.unpair p).2).1)
        l[(Nat.unpair (Nat.unpair p).2).2]?) :=
      Primrec.list_getElem?.to_comp.comp
        (hsliceComp.comp (Primrec.nat_add.to_comp.comp
          (Computable.fst.comp Primrec.unpair.to_comp)
          (Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp)))))
        (Computable.snd.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp)))
    exact primrec_encodeOptPrefix.to_comp.comp hcov
  have hpass : ¬ FailsTest T R := hR T hTcomp
  unfold FailsTest at hpass
  push Not at hpass
  obtain ⟨k₀, hk₀⟩ := hpass
  have hgood_ge : ∀ x : Word, k₀ ≤ x.length → M.accepts R x = L x := by
    intro x hge
    by_contra hne
    let qL := 2 ^ (M.queryLen.eval x.length + 1)
    let w := takeSeq R qL
    have hw_acc : M.accepts (ofPrefix w) x = M.accepts R x := by
      unfold OracleWordProg.accepts
      congr 1
      refine M.eval_congr_prefix (ofPrefix w) R x fun i hi => ?_
      have hi' : i < w.length := by rw [takeSeq_length]; exact hi
      have hmem : R i = w[i]'hi' := mem_cyl_takeSeq R qL i hi'
      simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hmem.symm
    have hw_bad : w ∈ badWordsFor M x (L x) := by
      unfold badWordsFor
      refine List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff qL w).mpr (takeSeq_length R qL), ?_⟩
      simp [hw_acc, hne]
    have hw_slice : w ∈ errSliceList M L (k₀ + (x.length - k₀)) := by
      have hlen : k₀ + (x.length - k₀) = x.length := by omega
      rw [hlen]
      exact List.mem_flatMap.mpr ⟨x, (mem_allWordsOfLen_iff x.length x).mpr rfl, hw_bad⟩
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hw_slice
    apply hk₀
    refine ⟨Nat.pair (x.length - k₀) idx, w, ?_, mem_cyl_takeSeq R qL⟩
    simp [T, interleaveTests, List.getElem?_eq_getElem hidx, hEq]
  let smallWords : List Word := (List.range k₀).flatMap allWordsOfLen
  let tbl : List (Word × Bool) := smallWords.map (fun x => (x, L x))
  have htbl_lookup : ∀ x : Word, tbl.lookup x = if x.length < k₀ then some (L x) else none := by
    intro x
    have haux : ∀ (ws : List Word),
        (ws.map (fun y => (y, L y))).lookup x = if x ∈ ws then some (L x) else none := by
      intro ws; induction ws with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.lookup, List.mem_cons]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hbeq : (x == y) = false := beq_false_of_ne hxy
          simp [hbeq, hxy, ih]
    rw [haux smallWords]
    have hmem : x ∈ smallWords ↔ x.length < k₀ := by
      simp only [smallWords, List.mem_flatMap, List.mem_range, mem_allWordsOfLen_iff]
      constructor
      · rintro ⟨l, hl, hxl⟩; omega
      · intro hlt; exact ⟨x.length, hlt, rfl⟩
    by_cases hlt : x.length < k₀
    · simp [hlt, hmem.mpr hlt]
    · have hnot : x ∉ smallWords := fun hc => hlt (hmem.mp hc)
      simp [hlt, hnot]
  refine ⟨overrideOracleProg tbl M, fun x => ?_⟩
  rw [overrideOracleProg_accepts, htbl_lookup]
  by_cases hlt : x.length < k₀
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    exact hgood_ge x (Nat.le_of_not_lt hlt)

/-- **Inclusion `BPP ⊆ ALMOST(P)` (`inBPP_subset_almostP`):**
Every `BPP` language is decided in `P^O` for measure-1 many oracles `O`. -/
theorem inBPP_subset_almostP {L : Lang} (hL : InBPP L) :
    HasFullMeasure {O : Seq | OracleInP O L} :=
  hasFullMeasure_mono (fun _ hR => inBPP_subset_oracleInP_of_random hL hR) hasFullMeasure_random

/-! ### Exact Lazy Oracle Simulation (`ALMOST(P) ⊆ BPP`) -/

/-- A query cache is consistent with oracle `O` if every cached pair `(idx, b)` satisfies
`O idx = b`. -/
def CacheConsistent (O : Seq) (cache : List (Nat × Bool)) : Prop :=
  ∀ idx b, cacheLookup idx cache = some b → O idx = b

/-- Helper: updates a partial bit specification `spec` at one fresh position `idx ↦ b`. -/
def specUpdate (spec : Nat → Option Bool) (idx : Nat) (b : Bool) : Nat → Option Bool :=
  fun i => if i = idx then some b else spec i

/-- `cacheLookup` returns `some b` on the newly inserted head key `idx`. -/
@[simp] theorem cacheLookup_cons_self (idx : Nat) (b : Bool) (cache : List (Nat × Bool)) :
    cacheLookup idx ((idx, b) :: cache) = some b := by
  simp [cacheLookup]

/-- `cacheLookup` skips the head entry when `idx ≠ k`. -/
theorem cacheLookup_cons_ne {idx k : Nat} (hne : idx ≠ k) (b : Bool)
    (cache : List (Nat × Bool)) :
    cacheLookup idx ((k, b) :: cache) = cacheLookup idx cache := by
  simp [cacheLookup, hne]

/-- Exact characterization of `matchesSpec spec w = true`: for every `i < w.length` with
`spec i = some b`, `w.getD i false = b`. -/
theorem matchesSpec_iff (spec : Nat → Option Bool) (w : Prefix) :
    matchesSpec spec w = true ↔
      ∀ i < w.length, ∀ b, spec i = some b → w.getD i false = b := by
  unfold matchesSpec
  rw [List.all_eq_true]
  constructor
  · intro h i hi b hsi
    have hi' := h i (List.mem_range.mpr hi)
    rw [hsi] at hi'
    exact of_decide_eq_true hi'
  · intro h i hi
    have hi' := List.mem_range.mp hi
    cases hsi : spec i with
    | none => rfl
    | some b => exact decide_eq_true (h i hi' b hsi)

/-- Updating `spec` at an unspecified coordinate `idx < w.length` splits `matchesSpec` cleanly
by the bit `w.getD idx false`. -/
theorem matchesSpec_specUpdate {spec : Nat → Option Bool} {idx : Nat} {w : Prefix}
    (hidx : idx < w.length) (hnone : spec idx = none) (b : Bool) :
    matchesSpec (specUpdate spec idx b) w =
      (matchesSpec spec w && decide (w.getD idx false = b)) := by
  apply Bool.eq_iff_iff.mpr
  rw [matchesSpec_iff, Bool.and_eq_true, matchesSpec_iff, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi b' hsi => ?_, h idx hidx b (by simp [specUpdate])⟩
    have hne : i ≠ idx := by intro heq; subst heq; rw [hnone] at hsi; cases hsi
    exact h i hi b' (by simp [specUpdate, hne, hsi])
  · rintro ⟨hm, hbit⟩ i hi b' hsi
    by_cases heq : i = idx
    · subst heq
      simp [specUpdate] at hsi
      rw [← hsi]; exact hbit
    · simp [specUpdate, heq] at hsi
      exact hm i hi b' hsi

/-- Updating `spec` at an unspecified coordinate `idx < L` increases the specified-coordinate
cardinality in `Finset.range L` by exactly `1`. -/
theorem card_specUpdate {L idx : Nat} {spec : Nat → Option Bool}
    (hidx : idx < L) (hnone : spec idx = none) (b : Bool) :
    ((Finset.range L).filter (fun i => (specUpdate spec idx b i).isSome)).card =
      ((Finset.range L).filter (fun i => (spec i).isSome)).card + 1 := by
  have hmem : idx ∉ (Finset.range L).filter (fun i => (spec i).isSome) := by
    simp [hnone]
  have hset : (Finset.range L).filter (fun i => (specUpdate spec idx b i).isSome) =
      insert idx ((Finset.range L).filter (fun i => (spec i).isSome)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    by_cases heq : i = idx
    · subst heq; simp [specUpdate, hidx]
    · simp [specUpdate, heq]
  rw [hset, Finset.card_insert_of_notMem hmem]

/-- Helper: partitioning a filtered list by a Boolean key `g`. -/
theorem length_filter_split_bool {α : Type*} (l : List α) (f g : α → Bool) :
    (l.filter f).length =
      (l.filter (fun a => f a && !g a)).length + (l.filter (fun a => f a && g a)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hf : f a <;> cases hg : g a <;> simp [hf, hg, ih] <;> omega

/-- One-step reduction of `lazySimLoop` when the queried index lies inside the fixed prefix `p`. -/
theorem lazySimLoop_cons_of_lt (qLen : Nat) (makeQ stepS : Word → Word) (p : Prefix) (x : Word)
    (k : Nat) (st : Word) (cache : List (Nat × Bool)) (b : Bool) (rest : Word)
    (hi : wordToNat ((makeQ (pairWord x st)).take qLen) < p.length) :
    lazySimLoop qLen makeQ stepS p x (k + 1) st cache (b :: rest) =
      lazySimLoop qLen makeQ stepS p x k
        (stepS (pairWord x (pairWord st [p[wordToNat ((makeQ (pairWord x st)).take qLen)]])))
        cache rest := by
  simp only [lazySimLoop, List.tail_cons, hi, ↓reduceDIte]

/-- One-step reduction of `lazySimLoop` when the queried index is outside `p` and already cached. -/
theorem lazySimLoop_cons_of_some (qLen : Nat) (makeQ stepS : Word → Word) (p : Prefix) (x : Word)
    (k : Nat) (st : Word) (cache : List (Nat × Bool)) (c b : Bool) (rest : Word)
    (hi : ¬ wordToNat ((makeQ (pairWord x st)).take qLen) < p.length)
    (hcl : cacheLookup (wordToNat ((makeQ (pairWord x st)).take qLen)) cache = some b) :
    lazySimLoop qLen makeQ stepS p x (k + 1) st cache (c :: rest) =
      lazySimLoop qLen makeQ stepS p x k
        (stepS (pairWord x (pairWord st [b]))) cache rest := by
  simp only [lazySimLoop, List.tail_cons, hi, ↓reduceDIte, hcl]

/-- One-step reduction of `lazySimLoop` when the queried index is outside `p` and uncached. -/
theorem lazySimLoop_cons_of_none (qLen : Nat) (makeQ stepS : Word → Word) (p : Prefix) (x : Word)
    (k : Nat) (st : Word) (cache : List (Nat × Bool)) (c : Bool) (rest : Word)
    (hi : ¬ wordToNat ((makeQ (pairWord x st)).take qLen) < p.length)
    (hcl : cacheLookup (wordToNat ((makeQ (pairWord x st)).take qLen)) cache = none) :
    lazySimLoop qLen makeQ stepS p x (k + 1) st cache (c :: rest) =
      lazySimLoop qLen makeQ stepS p x k
        (stepS (pairWord x (pairWord st [c])))
        ((wordToNat ((makeQ (pairWord x st)).take qLen), c) :: cache) rest := by
  simp only [lazySimLoop, List.headD_cons, List.tail_cons, hi, ↓reduceDIte, hcl]

/-- Exact coin-to-cylinder correspondence for `lazySimLoop`:
Given a prefix `p` of length `≤ L`, a query bound `2 ^ (qLen + 1) ≤ L`, and a partial specification
`spec` matching `p` on `< p.length` and `cache` on `≥ p.length`, the number of `k`-bit coin strings
`coins` for which `pred (lazySimLoop ... k st cache coins)` holds, times `2 ^ L`, equals the number
of `L`-bit extensions `w` matching `spec` for which `pred (oracleLoop ... (ofPrefix w) x k st)`
holds, times `2 ^ (k + #(specified coords of spec < L))`. -/
theorem lazySimLoop_count_exact (qLen L : Nat) (makeQ stepS : Word → Word) (p : Prefix) (x : Word)
    (_hL_p : p.length ≤ L) (hL_q : 2 ^ (qLen + 1) ≤ L) (pred : Word → Bool) :
    ∀ (k : Nat) (st : Word) (cache : List (Nat × Bool)) (spec : Nat → Option Bool),
      (∀ (i : Nat) (hi : i < p.length), spec i = some p[i]) →
      (∀ i, p.length ≤ i → spec i = cacheLookup i cache) →
      ((allWordsOfLen k).filter
          (fun coins => pred (lazySimLoop qLen makeQ stepS p x k st cache coins))).length *
          2 ^ L =
        ((allWordsOfLen L).filter
          (fun w => matchesSpec spec w &&
            pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k st))).length *
          2 ^ (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card) := by
  intro k
  induction k with
  | zero =>
    intro st cache spec _ _
    simp only [lazySimLoop, oracleLoop, Nat.zero_add]
    cases hp : pred st with
    | false =>
      have h1 : ((allWordsOfLen 0).filter (fun _ => false)).length = 0 := by
        simp [allWordsOfLen]
      have h2 : ((allWordsOfLen L).filter (fun w => matchesSpec spec w && false)).length = 0 := by
        simp only [Bool.and_false]
        induction allWordsOfLen L <;> simp [*]
      rw [h1, h2]; simp
    | true =>
      have h1 : ((allWordsOfLen 0).filter (fun _ => true)).length = 1 := by
        simp [allWordsOfLen]
      have h2 : ((allWordsOfLen L).filter (fun w => matchesSpec spec w && true)).length =
          ((allWordsOfLen L).filter (matchesSpec spec)).length := by
        simp only [Bool.and_true]
      rw [h1, h2, Nat.one_mul]
      exact (count_matchesSpec L spec).symm
  | succ k ih =>
    intro st cache spec hsp hsc
    set q := (makeQ (pairWord x st)).take qLen
    set idx := wordToNat q
    have hqLen : q.length ≤ qLen := List.length_take_le _ _
    have hidxLt : idx < L := by
      have h1 := wordToNat_lt_two_pow q
      have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (qLen + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hqLen)
      omega
    have hA_split :
        ((allWordsOfLen (k + 1)).filter
          (fun coins => pred (lazySimLoop qLen makeQ stepS p x (k + 1) st cache coins))).length =
        ((allWordsOfLen k).filter
          (fun rest =>
            pred (lazySimLoop qLen makeQ stepS p x (k + 1) st cache (false :: rest)))).length +
        ((allWordsOfLen k).filter
          (fun rest =>
            pred (lazySimLoop qLen makeQ stepS p x (k + 1) st cache (true :: rest)))).length := by
      simp only [allWordsOfLen, List.filter_append, List.length_append, List.filter_map,
        List.length_map, Function.comp_def]
    by_cases hi : idx < p.length
    · set st' := stepS (pairWord x (pairWord st [p[idx]]))
      have hLstep : ∀ b rest,
          lazySimLoop qLen makeQ stepS p x (k + 1) st cache (b :: rest) =
          lazySimLoop qLen makeQ stepS p x k st' cache rest := fun b rest =>
        lazySimLoop_cons_of_lt qLen makeQ stepS p x k st cache b rest hi
      have hA_eq :
          ((allWordsOfLen (k + 1)).filter
            (fun coins => pred (lazySimLoop qLen makeQ stepS p x (k + 1) st cache coins))).length =
          2 * ((allWordsOfLen k).filter
            (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length := by
        rw [hA_split]
        simp only [hLstep]
        rw [Nat.two_mul]
      have hB_eq :
          ((allWordsOfLen L).filter
            (fun w => matchesSpec spec w &&
              pred (oracleLoop qLen makeQ stepS (ofPrefix w) x (k + 1) st))).length =
          ((allWordsOfLen L).filter
            (fun w => matchesSpec spec w &&
              pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k st'))).length := by
        congr 1
        refine List.filter_congr fun w hw => ?_
        have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp hw
        cases hm : matchesSpec spec w with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          have hbit : w.getD idx false = p[idx] :=
            (matchesSpec_iff spec w).mp hm idx (by omega) p[idx] (hsp idx hi)
          have hans : oracleAt (ofPrefix w) q = p[idx] := by
            simp only [oracleAt, ofPrefix, idx]; exact hbit
          simp only [oracleLoop, q, hans, st']
      rw [hA_eq, hB_eq]
      have hih := ih st' cache spec hsp hsc
      have hpow : 2 ^ (k + 1 + ((Finset.range L).filter (fun i => (spec i).isSome)).card) =
          2 * 2 ^ (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card) := by
        have hadd : k + 1 + ((Finset.range L).filter (fun i => (spec i).isSome)).card =
            (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card) + 1 := by omega
        rw [hadd, Nat.pow_succ]; ring
      rw [hpow]
      calc 2 * ((allWordsOfLen k).filter
              (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length *
              2 ^ L
          = 2 * (((allWordsOfLen k).filter
              (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length *
              2 ^ L) := by ring
        _ = 2 * (((allWordsOfLen L).filter
              (fun w => matchesSpec spec w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k st'))).length *
              2 ^ (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card)) := by rw [hih]
        _ = _ := by ring
    · have hge : p.length ≤ idx := Nat.le_of_not_lt hi
      cases hcl : cacheLookup idx cache with
      | some b =>
        set st' := stepS (pairWord x (pairWord st [b]))
        have hLstep : ∀ c rest,
            lazySimLoop qLen makeQ stepS p x (k + 1) st cache (c :: rest) =
            lazySimLoop qLen makeQ stepS p x k st' cache rest := fun c rest =>
          lazySimLoop_cons_of_some qLen makeQ stepS p x k st cache c b rest hi hcl
        have hA_eq :
            ((allWordsOfLen (k + 1)).filter
              (fun coins => pred (lazySimLoop qLen makeQ stepS p x (k + 1) st cache coins))).length =
            2 * ((allWordsOfLen k).filter
              (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length := by
          rw [hA_split]; simp only [hLstep]; rw [Nat.two_mul]
        have hB_eq :
            ((allWordsOfLen L).filter
              (fun w => matchesSpec spec w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x (k + 1) st))).length =
            ((allWordsOfLen L).filter
              (fun w => matchesSpec spec w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k st'))).length := by
          congr 1
          refine List.filter_congr fun w hw => ?_
          have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp hw
          cases hm : matchesSpec spec w with
          | false => rfl
          | true =>
            simp only [Bool.true_and]
            have hspecIdx : spec idx = some b := by rw [hsc idx hge, hcl]
            have hbit : w.getD idx false = b :=
              (matchesSpec_iff spec w).mp hm idx (by omega) b hspecIdx
            have hans : oracleAt (ofPrefix w) q = b := by
              simp only [oracleAt, ofPrefix]; exact hbit
            simp only [oracleLoop, q, hans, st']
        rw [hA_eq, hB_eq]
        have hih := ih st' cache spec hsp hsc
        have hpow : 2 ^ (k + 1 + ((Finset.range L).filter (fun i => (spec i).isSome)).card) =
            2 * 2 ^ (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card) := by
          have hadd : k + 1 + ((Finset.range L).filter (fun i => (spec i).isSome)).card =
              (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card) + 1 := by omega
          rw [hadd, Nat.pow_succ]; ring
        rw [hpow]
        calc 2 * ((allWordsOfLen k).filter
                (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length *
                2 ^ L
            = 2 * (((allWordsOfLen k).filter
                (fun rest => pred (lazySimLoop qLen makeQ stepS p x k st' cache rest))).length *
                2 ^ L) := by ring
          _ = 2 * (((allWordsOfLen L).filter
                (fun w => matchesSpec spec w &&
                  pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k st'))).length *
                2 ^ (k + ((Finset.range L).filter (fun i => (spec i).isSome)).card)) := by rw [hih]
          _ = _ := by ring
      | none =>
        set stF := stepS (pairWord x (pairWord st [false]))
        set stT := stepS (pairWord x (pairWord st [true]))
        set specF := specUpdate spec idx false
        set specT := specUpdate spec idx true
        have hspecNone : spec idx = none := by rw [hsc idx hge, hcl]
        have hLstep : ∀ c rest,
            lazySimLoop qLen makeQ stepS p x (k + 1) st cache (c :: rest) =
            lazySimLoop qLen makeQ stepS p x k
              (stepS (pairWord x (pairWord st [c]))) ((idx, c) :: cache) rest := fun c rest =>
          lazySimLoop_cons_of_none qLen makeQ stepS p x k st cache c rest hi hcl
        have hsp' : ∀ b (i : Nat) (hi' : i < p.length), specUpdate spec idx b i = some p[i] := by
          intro b i hi'
          have hne : i ≠ idx := by omega
          simp [specUpdate, hne, hsp i hi']
        have hsc' : ∀ b i, p.length ≤ i →
            specUpdate spec idx b i = cacheLookup i ((idx, b) :: cache) := by
          intro b i hi'
          by_cases heq : i = idx
          · subst heq; simp [specUpdate]
          · simp [specUpdate, heq, cacheLookup_cons_ne heq, hsc i hi']
        have hihF := ih stF ((idx, false) :: cache) specF (hsp' false) (hsc' false)
        have hihT := ih stT ((idx, true) :: cache) specT (hsp' true) (hsc' true)
        have hcardF := card_specUpdate hidxLt hspecNone false
        have hcardT := card_specUpdate hidxLt hspecNone true
        have hB_split :
            ((allWordsOfLen L).filter
              (fun w => matchesSpec spec w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x (k + 1) st))).length =
            ((allWordsOfLen L).filter
              (fun w => matchesSpec specF w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k stF))).length +
            ((allWordsOfLen L).filter
              (fun w => matchesSpec specT w &&
                pred (oracleLoop qLen makeQ stepS (ofPrefix w) x k stT))).length := by
          rw [length_filter_split_bool (allWordsOfLen L)
            (fun w => matchesSpec spec w &&
              pred (oracleLoop qLen makeQ stepS (ofPrefix w) x (k + 1) st))
            (fun w => w.getD idx false)]
          congr 1
          · congr 1
            refine List.filter_congr fun w hw => ?_
            have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp hw
            rw [matchesSpec_specUpdate (by omega) hspecNone false]
            cases hm : matchesSpec spec w with
            | false => simp
            | true =>
              cases hb : w.getD idx false with
              | true => simp
              | false =>
                have hans : oracleAt (ofPrefix w) q = false := by
                  simp only [oracleAt, ofPrefix]; exact hb
                simp only [Bool.true_and, Bool.not_false, Bool.and_true, decide_true,
                  oracleLoop, q, hans, stF]
          · congr 1
            refine List.filter_congr fun w hw => ?_
            have hwL : w.length = L := (mem_allWordsOfLen_iff L w).mp hw
            rw [matchesSpec_specUpdate (by omega) hspecNone true]
            cases hm : matchesSpec spec w with
            | false => simp
            | true =>
              cases hb : w.getD idx false with
              | false => simp
              | true =>
                have hans : oracleAt (ofPrefix w) q = true := by
                  simp only [oracleAt, ofPrefix]; exact hb
                simp only [Bool.true_and, Bool.and_true, decide_true, oracleLoop, q, hans, stT]
        rw [hA_split, hB_split]
        simp only [hLstep]
        rw [Nat.add_mul, hihF, hihT, hcardF, hcardT]
        have hadd : k + (((Finset.range L).filter (fun i => (spec i).isSome)).card + 1) =
            k + 1 + ((Finset.range L).filter (fun i => (spec i).isSome)).card := by omega
        rw [hadd, ← Nat.add_mul]

/-- Exact coin-to-cylinder correspondence for `WordProg.lazySim` on an `OracleWordProg` `M` and
fixed prefix `p`: among `2 ^ qBound(|x|)` coins and `2 ^ (L - |p|)` oracle prefixes extending `p`
of length `L ≥ max |p| (2 ^ (qLen(|x|) + 1))`, the acceptance rates coincide identically! -/
theorem lazySim_accepts_count_exact (M : OracleWordProg) (p : Prefix) (x : Word) (b : Bool)
    (L : Nat) (hL_p : p.length ≤ L) (hL_q : 2 ^ (M.queryLen.eval x.length + 1) ≤ L) :
    let B : WordProg :=
      .lazySim M.queryBound M.queryLen M.initState M.makeQuery M.stepState M.finishOut p
    let specP : Nat → Option Bool := fun i => p[i]?
    countTrueWords (M.queryBound.eval x.length) (fun coins => decide (B.accepts (pairWord x coins) = b)) *
        2 ^ L =
      ((allWordsOfLen L).filter
        (fun w => matchesSpec specP w && decide (M.accepts (ofPrefix w) x = b))).length *
        2 ^ (M.queryBound.eval x.length + p.length) := by
  intro B specP
  have hsp : ∀ (i : Nat) (hi : i < p.length), specP i = some p[i] := fun i hi =>
    List.getElem?_eq_getElem hi
  have hsc : ∀ i, p.length ≤ i → specP i = cacheLookup i [] := fun i hi => by
    simp [specP, cacheLookup, List.getElem?_eq_none hi]
  have hcard : ((Finset.range L).filter (fun i => (specP i).isSome)).card = p.length := by
    have hset : (Finset.range L).filter (fun i => (specP i).isSome) = Finset.range p.length := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, specP]
      constructor
      · rintro ⟨_, hsome⟩
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome
        simp at hsome
      · intro hi
        refine ⟨lt_of_lt_of_le hi hL_p, ?_⟩
        rw [List.getElem?_eq_getElem hi]; rfl
    rw [hset, Finset.card_range]
  have hmain := lazySimLoop_count_exact (M.queryLen.eval x.length) L
    M.makeQuery.eval M.stepState.eval p x hL_p hL_q
    (fun stF => decide ((M.finishOut.eval (pairWord x stF)).headD false = b))
    (M.queryBound.eval x.length) (M.initState.eval x) [] specP hsp hsc
  rw [hcard] at hmain
  have hLhs :
      countTrueWords (M.queryBound.eval x.length)
        (fun coins => decide (B.accepts (pairWord x coins) = b)) =
      ((allWordsOfLen (M.queryBound.eval x.length)).filter
        (fun coins => decide ((M.finishOut.eval (pairWord x
          (lazySimLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval p x
            (M.queryBound.eval x.length) (M.initState.eval x) [] coins))).headD false = b))).length := by
    unfold countTrueWords
    congr 1
    refine List.filter_congr fun coins _ => ?_
    simp [B, WordProg.accepts, WordProg.eval, unpairWord_pairWord]
  rw [hLhs]
  exact hmain

end PNP.BLW94
