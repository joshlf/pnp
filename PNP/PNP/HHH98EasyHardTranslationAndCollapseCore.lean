/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.HHH98QueryHierAndPHModelCore

/-!
# Hemaspaandra–Hemaspaandra–Hempel (1998) Easy–Hard Translation & Downward Collapse

This module formalizes the core downward translation and polynomial-hierarchy collapse theorems of
Edith Hemaspaandra, Lane A. Hemaspaandra, and Harald Hempel (1998), *"A Downward Collapse within
the Polynomial Hierarchy"*, *SIAM Journal on Computing* **28**(2):383–393, 1998
(`doi:10.1137/s0097539796306474`; STACS '97, LNCS 1200, pp. 319–328,
`doi:10.1007/bfb0023469`).

## Main Results

1. **Beigel–Wagner Parallel-to-Difference Partition (`inPSigmaKParallel_iff_pPartition_diffHier`):**
   For every level `k` and query count `m ≥ 1`,
   `P^{Σ_k^P[m]}_{||} = DIFF_m(Σ_k^P) ⊕_P co-DIFF_m(Σ_k^P)`, and hence
   `P^{Σ_k^P[m]}_{||} ⊆ DIFF_{m+1}(Σ_k^P) ∩ co-DIFF_{m+1}(Σ_k^P)` and
   `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||} ↔ DIFF_2(Σ_k^P) ⊆ P^{Σ_k^P[1]}`.
2. **Kadin Easy–Hard String Dichotomy & Advice Collapse (`hhh98_easy_hard_string_dichotomy`,
   `diff2_eq_codiff2_implies_piP_in_sigmaP_advice`, `piP_in_sigmaP_advice_implies_ph_collapse`):**
   Under `DIFF_2(Σ_k^P) = co-DIFF_2(Σ_k^P)`, every `Σ_k^P` language splits at each length `n` into
   an easy-string case (no hard strings exist) or a hard-string advice case (`y_hard`), yielding
   `Π_k^P ⊆ Σ_k^P / poly` and Yap's upward collapse `PH = Σ_{k+2}^P` (at `k = 1`, Kadin's
   `PH = Σ_3^P`).
3. **Flagship Theorem 1 — HHH98 Downward Collapse from `1` vs `2` Queries at `k ≥ 3`
   (`hhh98_downward_translation_from_1_vs_2_queries`, `hhh98_easy_hard_downward_collapse`,
   `hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k`):**
   For every `k ≥ 3`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}` (in particular `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}`
   or `DIFF_2(Σ_k^P) ⊆ P^{Σ_k^P[1]}`) collapses the hierarchy strictly *downward* to
   `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`.
4. **Flagship Theorem 2 — General `m`-vs-`m+1` Parallel Queries & `DIFF_m(Σ_k^P)` Downward Collapse
   (`diff_hier_sym_implies_bh_collapse`, `hhh98_diff_hier_downward_collapse`):**
   For every `k ≥ 3` and `m ≥ 1`, `P^{Σ_k^P[m]}_{||} = P^{Σ_k^P[m+1]}_{||}` implies
   `DIFF_m(Σ_k^P) = co-DIFF_m(Σ_k^P) = P^{Σ_k^P[m]}_{||}` and collapses every level `r` of
   `DIFF_r(Σ_k^P)` and `P^{Σ_k^P[r]}_{||}` downward into `DIFF_m(Σ_k^P)` (specializing at `m = 1`
   to `Σ_k^P = Π_k^P = PH = DIFF_1(Σ_k^P)`).
-/

namespace PNP.HHH98

/-! ## Section 1: Finite Boolean Combinators & Beigel–Wagner Partition of `P^{Σ_k^P[m]}_{||}` -/

/-- Tagged disjoint union of a finite list of languages indexed by `(fstWord z).length`. -/
def taggedUnionList (Ls : List (Word → Bool)) (z : Word) : Bool :=
  (Ls.getD (fstWord z).length (fun _ => false)) (sndWord z)

/-- The tagged disjoint union of any finite list of `Σ_k^P` languages lies in `Σ_k^P`. -/
theorem inSigmaP_taggedUnionList {k : Nat} (Ls : List (Word → Bool))
    (hLs : ∀ A ∈ Ls, InSigmaP k A) : InSigmaP k (taggedUnionList Ls) := by
  have haux : ∀ (offset : Nat) (Ms : List (Word → Bool)),
      (∀ A ∈ Ms, InSigmaP k A) →
      InSigmaP k (fun z =>
        if (fstWord z).length < offset then false
        else (Ms.getD ((fstWord z).length - offset) (fun _ => false)) (sndWord z)) := by
    intro offset Ms
    induction Ms generalizing offset with
    | nil =>
        intro _
        refine inSigmaP_of_eq (inSigmaP_const k false) fun z => ?_
        split <;> rfl
    | cons A tl ih =>
        intro hMs
        have hA := hMs A (List.mem_cons_self ..)
        have htl := ih (offset + 1) (fun B hB => hMs B (List.mem_cons_of_mem _ hB))
        let atOff : Word → Bool := fun z => decide ((fstWord z).length = offset)
        have hatOff : InP atOff :=
          inP_of_eq (inP_sameLen PolyWordProg.id.fstW
            (PolyWordProg.const (List.replicate offset false))) fun z => by simp [atOff]
        have hhead : InSigmaP k (fun z => atOff z && A (sndWord z)) :=
          inSigmaP_and (inP_subset_inSigmaP hatOff)
            (inSigmaP_of_polyReduces hA ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
        refine inSigmaP_of_eq (inSigmaP_or hhead htl) fun z => ?_
        by_cases hlt : (fstWord z).length < offset
        · have hne : (fstWord z).length ≠ offset := by omega
          have hlt2 : (fstWord z).length < offset + 1 := by omega
          simp [atOff, hne, hlt, hlt2]
        · by_cases heq : (fstWord z).length = offset
          · simp [atOff, heq]
          · have hlt2 : ¬((fstWord z).length < offset + 1) := by omega
            have hsub : (fstWord z).length - offset = ((fstWord z).length - (offset + 1)) + 1 := by
              omega
            simp [atOff, heq, hlt, hlt2, hsub]
  refine inSigmaP_of_eq (haux 0 Ls hLs) fun z => ?_
  simp [taggedUnionList]

/-- Finite conjunction over a list of languages. -/
def allLangList : List (Word → Bool) → Word → Bool
  | [], _ => true
  | A :: As, x => A x && allLangList As x

/-- Finite disjunction over a list of languages. -/
def anyLangList : List (Word → Bool) → Word → Bool
  | [], _ => false
  | A :: As, x => A x || anyLangList As x

/-- `allLangList Ls x = true` iff every language in `Ls` accepts `x`. -/
theorem allLangList_eq_true (Ls : List (Word → Bool)) (x : Word) :
    allLangList Ls x = true ↔ ∀ A ∈ Ls, A x = true := by
  induction Ls with
  | nil => simp [allLangList]
  | cons A As ih =>
      simp only [allLangList, Bool.and_eq_true, ih, List.mem_cons]
      constructor
      · rintro ⟨hA, hAs⟩ B (rfl | hB)
        · exact hA
        · exact hAs B hB
      · intro h
        exact ⟨h A (Or.inl rfl), fun B hB => h B (Or.inr hB)⟩

/-- `anyLangList Ls x = true` iff some language in `Ls` accepts `x`. -/
theorem anyLangList_eq_true (Ls : List (Word → Bool)) (x : Word) :
    anyLangList Ls x = true ↔ ∃ A ∈ Ls, A x = true := by
  induction Ls with
  | nil => simp [anyLangList]
  | cons A As ih =>
      simp only [anyLangList, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (hA | ⟨B, hB, hBx⟩)
        · exact ⟨A, Or.inl rfl, hA⟩
        · exact ⟨B, Or.inr hB, hBx⟩
      · rintro ⟨B, rfl | hB, hBx⟩
        · exact Or.inl hBx
        · exact Or.inr ⟨B, hB, hBx⟩

/-- Finite conjunction of `Σ_k^P` languages remains in `Σ_k^P`. -/
theorem inSigmaP_allLangList {k : Nat} (Ls : List (Word → Bool))
    (hLs : ∀ A ∈ Ls, InSigmaP k A) : InSigmaP k (allLangList Ls) := by
  induction Ls with
  | nil => exact inSigmaP_const k true
  | cons A As ih =>
      exact inSigmaP_and (hLs A (List.mem_cons_self ..))
        (ih fun B hB => hLs B (List.mem_cons_of_mem _ hB))

/-- Finite disjunction of `Σ_k^P` languages remains in `Σ_k^P`. -/
theorem inSigmaP_anyLangList {k : Nat} (Ls : List (Word → Bool))
    (hLs : ∀ A ∈ Ls, InSigmaP k A) : InSigmaP k (anyLangList Ls) := by
  induction Ls with
  | nil => exact inSigmaP_const k false
  | cons A As ih =>
      exact inSigmaP_or (hLs A (List.mem_cons_self ..))
        (ih fun B hB => hLs B (List.mem_cons_of_mem _ hB))

/-- `InCoDiffHier k m` extensional congruence. -/
theorem inCoDiffHier_of_eq {k m : Nat} {L₁ L₂ : Word → Bool}
    (h : InCoDiffHier k m L₁) (heq : ∀ x, L₁ x = L₂ x) : InCoDiffHier k m L₂ :=
  inDiffHier_of_eq h fun x => congrArg (!·) (heq x)

/-- Complement duality `InCoDiffHier k m (!L) ↔ InDiffHier k m L`. -/
theorem inCoDiffHier_compl_iff (k m : Nat) (L : Word → Bool) :
    InCoDiffHier k m (fun x => !L x) ↔ InDiffHier k m L := by
  unfold InCoDiffHier
  have h : (fun x => !!L x) = L := funext fun x => Bool.not_not (L x)
  rw [h]

/-- `InDiffHier k m` is closed under polynomial-time many-one reductions. -/
theorem inDiffHier_of_polyReduces {k m : Nat} {L₁ L₂ : Word → Bool}
    (h₂ : InDiffHier k m L₂) (hred : PolyReduces L₁ L₂) : InDiffHier k m L₁ := by
  rcases h₂ with ⟨Ls, hlen, hmem, hspec⟩
  rcases hred with ⟨f, hf⟩
  refine ⟨Ls.map (fun A x => A (f.run x)), by simp [hlen], ?_, fun x => ?_⟩
  · intro B hB
    rw [List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    exact inSigmaP_of_polyReduces (hmem A hA) ⟨f, fun _ => rfl⟩
  · rw [hf x, hspec (f.run x)]
    clear hlen hmem hspec hf
    induction Ls with
    | nil => rfl
    | cons A tl ih => simp [diffChain, ih]

/-- `InCoDiffHier k m` is closed under polynomial-time many-one reductions. -/
theorem inCoDiffHier_of_polyReduces {k m : Nat} {L₁ L₂ : Word → Bool}
    (h₂ : InCoDiffHier k m L₂) (hred : PolyReduces L₁ L₂) : InCoDiffHier k m L₁ := by
  rcases hred with ⟨f, hf⟩
  exact inDiffHier_of_polyReduces h₂ ⟨f, fun x => congrArg (!·) (hf x)⟩

/-- `InCoDiffHier k m ⊆ InPSigmaKParallel k m`. -/
theorem inCoDiffHier_subset_parallel {k m : Nat} {L : Word → Bool}
    (h : InCoDiffHier k m L) : InPSigmaKParallel k m L :=
  inPSigmaKParallel_of_eq (inPSigmaKParallel_compl (inDiffHier_subset_parallel h))
    (fun x => Bool.not_not (L x))

/-- `InCoDiffHier k 1 L ↔ InPiP k L`. -/
theorem inCoDiffHier_one_iff (k : Nat) (L : Word → Bool) :
    InCoDiffHier k 1 L ↔ InPiP k L :=
  inDiffHier_one_iff k (fun x => !L x)

/-- `InDiffHier k m ⊆ InCoDiffHier k (m + 1)` via prefixing the constant `true` language. -/
theorem inDiffHier_subset_coDiffHier_succ {k m : Nat} {L : Word → Bool}
    (h : InDiffHier k m L) : InCoDiffHier k (m + 1) L := by
  rcases h with ⟨Ls, hlen, hmem, hspec⟩
  refine ⟨(fun _ => true) :: Ls, by simp [hlen], ?_, fun x => ?_⟩
  · intro A hA
    simp only [List.mem_cons] at hA
    rcases hA with rfl | h1
    · exact inSigmaP_const k true
    · exact hmem A h1
  · simp [diffChain, hspec x]

/-- `InCoDiffHier k m ⊆ InDiffHier k (m + 1)` via prefixing the constant `true` language. -/
theorem inCoDiffHier_subset_diffHier_succ {k m : Nat} {L : Word → Bool}
    (h : InCoDiffHier k m L) : InDiffHier k (m + 1) L :=
  (inCoDiffHier_compl_iff k (m + 1) L).mp
    (inCoDiffHier_of_eq (inDiffHier_subset_coDiffHier_succ h) (fun _ => rfl))

/-- `P`-partition into a `DIFF_m(Σ_k^P)` branch and a `co-DIFF_m(Σ_k^P)` branch. -/
def InPPartitionDiffHier (k m : Nat) (L : Word → Bool) : Prop :=
  ∃ (sel S T : Word → Bool),
    InP sel ∧ InDiffHier k m S ∧ InCoDiffHier k m T ∧
    ∀ x : Word, L x = if sel x then S x else T x

/-- At `m = 1`, `InPPartitionDiffHier k 1` coincides with `InPPartitionSigmaPi k`. -/
theorem inPPartitionDiffHier_one_iff (k : Nat) (L : Word → Bool) :
    InPPartitionDiffHier k 1 L ↔ InPPartitionSigmaPi k L := by
  constructor
  · rintro ⟨sel, S, T, hsel, hS, hT, hspec⟩
    exact ⟨sel, S, T, hsel, (inDiffHier_one_iff k S).mp hS, (inCoDiffHier_one_iff k T).mp hT, hspec⟩
  · rintro ⟨sel, S, T, hsel, hS, hT, hspec⟩
    exact ⟨sel, S, T, hsel, (inDiffHier_one_iff k S).mpr hS, (inCoDiffHier_one_iff k T).mpr hT, hspec⟩

/-- All `2^m` bit-vectors of length `m`, enumerated as `List (Fin m → Bool)`. -/
def allBitVecs : (m : Nat) → List (Fin m → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      (allBitVecs m).map (fun v i => Fin.cases false v i) ++
      (allBitVecs m).map (fun v i => Fin.cases true v i)

/-- Every function `v : Fin m → Bool` appears in `allBitVecs m`. -/
theorem mem_allBitVecs : ∀ (m : Nat) (v : Fin m → Bool), v ∈ allBitVecs m
  | 0, v => by
      simp only [allBitVecs, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | m + 1, v => by
      let tail : Fin m → Bool := fun j => v j.succ
      have htail : tail ∈ allBitVecs m := mem_allBitVecs m tail
      have heq : v = fun i => Fin.cases (v 0) tail i := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      rw [heq]
      cases hv0 : v 0 with
      | false =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, htail, rfl⟩)
      | true =>
          exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, htail, rfl⟩)

/-- Canonical list of indices `Fin m` in increasing order. -/
def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (finList m).map Fin.succ

/-- Every `i : Fin m` belongs to `finList m`. -/
theorem mem_finList : ∀ (m : Nat) (i : Fin m), i ∈ finList m
  | 0, i => Fin.elim0 i
  | m + 1, i => by
      refine Fin.cases ?_ ?_ i
      · exact List.mem_cons_self ..
      · intro j
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList m j, rfl⟩)

/-- Hamming weight of a Boolean vector `v : Fin m → Bool`. -/
def bitWeight : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, v => (if v 0 then 1 else 0) + bitWeight (fun j : Fin m => v j.succ)

/-- Pointwise domination `u ≤ v` on `Fin m → Bool`. -/
def bitLe {m : Nat} (u v : Fin m → Bool) : Prop :=
  ∀ i : Fin m, u i = true → v i = true

/-- If `u ≤ v` pointwise, then `bitWeight u ≤ bitWeight v`. -/
theorem bitWeight_le_of_bitLe : ∀ {m : Nat} {u v : Fin m → Bool},
    bitLe u v → bitWeight u ≤ bitWeight v
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, u, v, hle => by
      have hsub := bitWeight_le_of_bitLe (u := fun j : Fin m => u j.succ)
        (v := fun j : Fin m => v j.succ) (fun j hj => hle j.succ hj)
      have h0 : (if u 0 then 1 else 0) ≤ (if v 0 then 1 else 0) := by
        cases hu : u 0 with
        | false => simp
        | true =>
            have hv : v 0 = true := hle 0 hu
            simp [hv]
      simp only [bitWeight]
      omega

/-- If `u ≤ v` pointwise and `bitWeight u = bitWeight v`, then `u = v`. -/
theorem eq_of_bitLe_of_bitWeight_eq : ∀ {m : Nat} {u v : Fin m → Bool},
    bitLe u v → bitWeight u = bitWeight v → u = v
  | 0, _, _, _, _ => by funext i; exact Fin.elim0 i
  | m + 1, u, v, hle, hweq => by
      have hsubLe : bitWeight (fun j : Fin m => u j.succ) ≤
          bitWeight (fun j : Fin m => v j.succ) :=
        bitWeight_le_of_bitLe (fun j hj => hle j.succ hj)
      have h0Le : (if u 0 then 1 else 0) ≤ (if v 0 then 1 else 0) := by
        cases hu : u 0 with
        | false => simp
        | true => simp [hle 0 hu]
      simp only [bitWeight] at hweq
      have h0Eq : (if u 0 then 1 else 0) = (if v 0 then 1 else 0) := by omega
      have htailEq : bitWeight (fun j : Fin m => u j.succ) =
          bitWeight (fun j : Fin m => v j.succ) := by omega
      have h0 : u 0 = v 0 := by
        cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at h0Eq ⊢
      have htail : (fun j : Fin m => u j.succ) = (fun j : Fin m => v j.succ) :=
        eq_of_bitLe_of_bitWeight_eq (fun j hj => hle j.succ hj) htailEq
      funext i
      refine Fin.cases h0 ?_ i
      intro j
      exact congrFun htail j

/-- `bitWeight u = 0` iff `u` is identically `false`. -/
theorem bitWeight_eq_zero_iff : ∀ {m : Nat} (u : Fin m → Bool),
    bitWeight u = 0 ↔ ∀ i : Fin m, u i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, u => by
      simp only [bitWeight]
      constructor
      · intro h i
        have h0 : (if u 0 then 1 else 0) = 0 := by omega
        have htail : bitWeight (fun j : Fin m => u j.succ) = 0 := by omega
        have hu0 : u 0 = false := by cases hu : u 0 <;> simp [hu] at h0 ⊢
        refine Fin.cases hu0 ?_ i
        intro j
        exact (bitWeight_eq_zero_iff (fun k : Fin m => u k.succ)).mp htail j
      · intro hall
        have hu0 : u 0 = false := hall 0
        have htail : bitWeight (fun j : Fin m => u j.succ) = 0 :=
          (bitWeight_eq_zero_iff _).mpr fun j => hall j.succ
        simp [hu0, htail]

/-- For a fixed `ParallelQueryProg m`, oracle `A ∈ Σ_k^P`, threshold `s`, and target output bit
`target`, the Beigel–Wagner level predicate checks whether some subset `u : Fin m → Bool` of
weight `≥ s` has all `1`-bits answered `true` by `A` and yields post-processor output `target`. -/
def bwLevelLang {m : Nat} (M : ParallelQueryProg m) (A : Word → Bool)
    (s : Nat) (target : Bool) : Word → Bool :=
  anyLangList ((allBitVecs m).map fun u x =>
    decide (s ≤ bitWeight u) &&
    allLangList ((finList m).map fun i y => !u i || A ((M.queries i).run y)) x &&
    decide (wordToBool ((M.post u).run x) = target))

/-- Specification of `bwLevelLang`: accepts `x` iff there exists `u ≤ trueVec` of weight `≥ s`
whose post-processor output on `x` equals `target`. -/
theorem bwLevelLang_eq_true {m : Nat} (M : ParallelQueryProg m) (A : Word → Bool)
    (s : Nat) (target : Bool) (x : Word) :
    bwLevelLang M A s target x = true ↔
      ∃ u : Fin m → Bool,
        s ≤ bitWeight u ∧
        bitLe u (fun i => A ((M.queries i).run x)) ∧
        wordToBool ((M.post u).run x) = target := by
  unfold bwLevelLang
  rw [anyLangList_eq_true]
  constructor
  · rintro ⟨B, hB, hBx⟩
    rw [List.mem_map] at hB
    rcases hB with ⟨u, _, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBx
    refine ⟨u, hBx.1.1, ?_, hBx.2⟩
    intro i hui
    have hall := (allLangList_eq_true _ x).mp hBx.1.2
    have hi := hall (fun y => !u i || A ((M.queries i).run y))
      (List.mem_map.mpr ⟨i, mem_finList m i, rfl⟩)
    simp [hui] at hi
    exact hi
  · rintro ⟨u, hsu, hle, hpost⟩
    refine ⟨_, List.mem_map.mpr ⟨u, mem_allBitVecs m u, rfl⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hsu, (allLangList_eq_true _ x).mpr ?_⟩, hpost⟩
    intro C hC
    rw [List.mem_map] at hC
    rcases hC with ⟨i, _, rfl⟩
    cases hui : u i with
    | false => simp
    | true => simp [hle i hui]

/-- Every `bwLevelLang M A s target` belongs to `Σ_k^P` whenever `A ∈ Σ_k^P`. -/
theorem inSigmaP_bwLevelLang {k m : Nat} (M : ParallelQueryProg m) {A : Word → Bool}
    (hA : InSigmaP k A) (s : Nat) (target : Bool) :
    InSigmaP k (bwLevelLang M A s target) := by
  refine inSigmaP_anyLangList _ fun B hB => ?_
  rw [List.mem_map] at hB
  rcases hB with ⟨u, _, rfl⟩
  have h1 : InSigmaP k (fun _ : Word => decide (s ≤ bitWeight u)) :=
    inSigmaP_const k (decide (s ≤ bitWeight u))
  have h2 : InSigmaP k (allLangList ((finList m).map fun i y => !u i || A ((M.queries i).run y))) := by
    refine inSigmaP_allLangList _ fun C hC => ?_
    rw [List.mem_map] at hC
    rcases hC with ⟨i, _, rfl⟩
    exact inSigmaP_or (inSigmaP_const k (!u i))
      (inSigmaP_of_polyReduces hA ⟨M.queries i, fun _ => rfl⟩)
  have h3 : InSigmaP k (fun x => decide (wordToBool ((M.post u).run x) = target)) := by
    refine inP_subset_inSigmaP ?_
    cases target with
    | true =>
        exact inP_of_eq ⟨M.post u, fun _ => rfl⟩ fun x => by cases wordToBool ((M.post u).run x) <;> rfl
    | false =>
        exact inP_of_eq (inP_not ⟨M.post u, fun _ => rfl⟩) fun x => by
          cases wordToBool ((M.post u).run x) <;> rfl
  exact inSigmaP_and (inSigmaP_and h1 h2) h3

/-- Builds the alternating Beigel–Wagner chain `[A_s, A_{s+1}, ..., A_{s+n-1}]` where `A_j` checks
weight `≥ j` with target bit `wantTrue` flipped at every step. -/
def bwChain {m : Nat} (M : ParallelQueryProg m) (A : Word → Bool) :
    Nat → Nat → Bool → List (Word → Bool)
  | 0, _, _ => []
  | n + 1, s, wantTrue => bwLevelLang M A s wantTrue :: bwChain M A n (s + 1) (!wantTrue)

/-- Exact length of `bwChain M A n s wantTrue`. -/
@[simp] theorem bwChain_length {m : Nat} (M : ParallelQueryProg m) (A : Word → Bool)
    (n s : Nat) (wantTrue : Bool) : (bwChain M A n s wantTrue).length = n := by
  induction n generalizing s wantTrue with
  | zero => rfl
  | succ n ih => simp [bwChain, ih]

/-- Every member of `bwChain M A n s wantTrue` lies in `Σ_k^P`. -/
theorem bwChain_mem_inSigmaP {k m : Nat} (M : ParallelQueryProg m) {A : Word → Bool}
    (hA : InSigmaP k A) (n s : Nat) (wantTrue : Bool) :
    ∀ B ∈ bwChain M A n s wantTrue, InSigmaP k B := by
  induction n generalizing s wantTrue with
  | zero => intro B hB; simp [bwChain] at hB
  | succ n ih =>
      intro B hB
      simp only [bwChain, List.mem_cons] at hB
      rcases hB with rfl | htl
      · exact inSigmaP_bwLevelLang M hA s wantTrue
      · exact ih (s + 1) (!wantTrue) B htl

/-- Evaluates an alternating nested difference over a `Fin n → Bool` bit vector. -/
private def evalBits : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, w => w 0 && !evalBits (fun j => w j.succ)

/-- `evalBits` over `[Ms[0] x, ..., Ms[n-1] x]` equals `diffChain Ms x`. -/
private theorem evalBits_list (Ms : List (Word → Bool)) (x : Word) :
    evalBits (fun i : Fin Ms.length => Ms[i.val] x) = diffChain Ms x := by
  induction Ms with
  | nil => rfl
  | cons B tl ih =>
      simp only [evalBits, diffChain]
      exact congrArg (fun b => B x && !b) ih

/-- Key Beigel–Wagner induction: when `v := fun i => A ((M.queries i).run x)` satisfies
`bitWeight v < s + n`, the nested difference chain `diffChain (bwChain M A n s wantTrue) x`
evaluates to `M.eval A x == wantTrue` whenever `s ≤ bitWeight v`, and to `false` when `s > bitWeight v`
(and at `s = 1`, agrees with `M.eval A x` whenever `M.post (fun _ => false)` outputs `false`!). -/
theorem diffChain_bwChain_eval {m : Nat} (M : ParallelQueryProg m) (A : Word → Bool) (x : Word) :
    ∀ (n s : Nat) (wantTrue : Bool),
      bitWeight (fun i => A ((M.queries i).run x)) < s + n →
      (s ≤ bitWeight (fun i => A ((M.queries i).run x)) →
        diffChain (bwChain M A n s wantTrue) x = (M.eval A x == wantTrue)) ∧
      (bitWeight (fun i => A ((M.queries i).run x)) < s →
        diffChain (bwChain M A n s wantTrue) x = false) := by
  intro n
  induction n with
  | zero =>
      intro s wantTrue hlt
      exact ⟨fun hle => absurd hle (by omega), fun _ => rfl⟩
  | succ n ih =>
      intro s wantTrue hlt
      have hsub := ih (s + 1) (!wantTrue) (by omega)
      constructor
      · intro hle
        simp only [bwChain, diffChain]
        by_cases heq : bitWeight (fun i => A ((M.queries i).run x)) = s
        · have htailFalse : diffChain (bwChain M A n (s + 1) (!wantTrue)) x = false :=
            hsub.2 (by omega)
          rw [htailFalse]
          simp only [Bool.not_false, Bool.and_true]
          cases hM : (M.eval A x == wantTrue) with
          | true =>
              rw [bwLevelLang_eq_true]
              refine ⟨fun i => A ((M.queries i).run x), by omega, fun _ h => h, ?_⟩
              simp only [ParallelQueryProg.eval] at hM
              exact beq_iff_eq.mp hM
          | false =>
              cases hbw : bwLevelLang M A s wantTrue x with
              | false => rfl
              | true =>
                  obtain ⟨u, hsu, hule, hupost⟩ := (bwLevelLang_eq_true M A s wantTrue x).mp hbw
                  have huw : bitWeight u ≤ bitWeight (fun i => A ((M.queries i).run x)) :=
                    bitWeight_le_of_bitLe hule
                  have huveq : u = (fun i => A ((M.queries i).run x)) :=
                    eq_of_bitLe_of_bitWeight_eq hule (by omega)
                  subst huveq
                  simp only [ParallelQueryProg.eval, hupost, beq_self_eq_true] at hM
                  cases hM
        · have hgt : s + 1 ≤ bitWeight (fun i => A ((M.queries i).run x)) := by omega
          have htail := hsub.1 hgt
          rw [htail]
          cases hM : (M.eval A x == wantTrue) with
          | true =>
              have hne : (M.eval A x == !wantTrue) = false := by
                cases h1 : M.eval A x <;> cases wantTrue <;> simp [h1] at hM ⊢
              rw [hne]
              simp only [Bool.not_false, Bool.and_true]
              rw [bwLevelLang_eq_true]
              refine ⟨fun i => A ((M.queries i).run x), hle, fun _ h => h, ?_⟩
              simp only [ParallelQueryProg.eval] at hM
              exact beq_iff_eq.mp hM
          | false =>
              have hne : (M.eval A x == !wantTrue) = true := by
                cases h1 : M.eval A x <;> cases wantTrue <;> simp [h1] at hM ⊢
              rw [hne]
              simp
      · intro hgt
        simp only [bwChain, diffChain]
        have hheadFalse : bwLevelLang M A s wantTrue x = false := by
          cases hbw : bwLevelLang M A s wantTrue x with
          | false => rfl
          | true =>
              obtain ⟨u, hsu, hule, _⟩ := (bwLevelLang_eq_true M A s wantTrue x).mp hbw
              have huw : bitWeight u ≤ bitWeight (fun i => A ((M.queries i).run x)) :=
                bitWeight_le_of_bitLe hule
              omega
        simp [hheadFalse]

/-- Upper bound: `bitWeight v ≤ m` for every `v : Fin m → Bool`. -/
theorem bitWeight_le : ∀ {m : Nat} (v : Fin m → Bool), bitWeight v ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, v => by
      have ih := bitWeight_le (fun j : Fin m => v j.succ)
      simp only [bitWeight]
      cases v 0 <;> simp <;> omega

/-- **Beigel–Wagner Exact Partition Theorem (`inPSigmaKParallel_iff_pPartition_diffHier`):**
For every `k : Nat` and `m ≥ 1`, `L ∈ P^{Σ_k^P[m]}_{||}` iff `L ∈ DIFF_m(Σ_k^P) ⊕_P co-DIFF_m(Σ_k^P)`. -/
theorem inPSigmaKParallel_iff_pPartition_diffHier {k m : Nat} (hm : 1 ≤ m) (L : Word → Bool) :
    InPSigmaKParallel k m L ↔ InPPartitionDiffHier k m L := by
  constructor
  · rintro ⟨A, hA, M, hM⟩
    let zeroPost : Word → Bool := fun x => wordToBool ((M.post (fun _ => false)).run x)
    let sel : Word → Bool := fun x => !zeroPost x
    have hsel : InP sel := inP_not ⟨M.post (fun _ => false), fun _ => rfl⟩
    let S : Word → Bool := diffChain (bwChain M A m 1 true)
    let Mneg : ParallelQueryProg m := ⟨M.queries, fun v => (M.post v).notBit⟩
    let Tneg : Word → Bool := diffChain (bwChain Mneg A m 1 true)
    let T : Word → Bool := fun x => !Tneg x
    have hS : InDiffHier k m S :=
      ⟨bwChain M A m 1 true, bwChain_length M A m 1 true,
       bwChain_mem_inSigmaP M hA m 1 true, fun _ => rfl⟩
    have hT : InCoDiffHier k m T := by
      refine inDiffHier_of_eq
        ⟨bwChain Mneg A m 1 true, bwChain_length Mneg A m 1 true,
         bwChain_mem_inSigmaP Mneg hA m 1 true, fun _ => rfl⟩ fun x => ?_
      simp [T, Tneg]
    refine ⟨sel, S, T, hsel, hS, hT, fun x => ?_⟩
    rw [← hM x]
    have hbw : bitWeight (fun i => A ((M.queries i).run x)) < 1 + m := by
      have := bitWeight_le (fun i => A ((M.queries i).run x)); omega
    have hbwNeg : bitWeight (fun i => A ((Mneg.queries i).run x)) < 1 + m := hbw
    cases hz : zeroPost x with
    | false =>
        simp only [sel, hz, Bool.not_false, ↓reduceIte, S]
        by_cases hv0 : bitWeight (fun i => A ((M.queries i).run x)) = 0
        · have hvFalse : (fun i => A ((M.queries i).run x)) = fun _ => false :=
            funext ((bitWeight_eq_zero_iff _).mp hv0)
          have hchain : diffChain (bwChain M A m 1 true) x = false :=
            (diffChain_bwChain_eval M A x m 1 true hbw).2 (by omega)
          rw [hchain]
          simp only [ParallelQueryProg.eval, hvFalse]
          exact hz
        · have hchain := (diffChain_bwChain_eval M A x m 1 true hbw).1 (by omega)
          rw [hchain]
          cases M.eval A x <;> rfl
    | true =>
        simp only [sel, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, T, Tneg]
        have hMnegEval : Mneg.eval A x = !M.eval A x := by
          simp [Mneg, ParallelQueryProg.eval]
        by_cases hv0 : bitWeight (fun i => A ((M.queries i).run x)) = 0
        · have hvFalse : (fun i => A ((M.queries i).run x)) = fun _ => false :=
            funext ((bitWeight_eq_zero_iff _).mp hv0)
          have hchain : diffChain (bwChain Mneg A m 1 true) x = false :=
            (diffChain_bwChain_eval Mneg A x m 1 true hbwNeg).2 (by simpa [Mneg] using hv0)
          rw [hchain]
          simp only [Bool.not_false]
          simp only [ParallelQueryProg.eval, hvFalse]
          exact hz
        · have hchain := (diffChain_bwChain_eval Mneg A x m 1 true hbwNeg).1
            (by change 1 ≤ bitWeight (fun i => A ((M.queries i).run x)); omega)
          rw [hchain, hMnegEval]
          cases M.eval A x <;> rfl
  · rintro ⟨sel, S, T, ⟨pSel, hpSel⟩, hS, hT, hspec⟩
    rcases hS with ⟨Ls, hLsLen, hLsMem, hLsSpec⟩
    rcases hT with ⟨Rs, hRsLen, hRsMem, hRsSpec⟩
    -- Build one tagged `Σ_k^P` oracle containing `Ls` at tags `0..m-1` and `Rs` at tags `m..2m-1`.
    let A : Word → Bool := taggedUnionList (Ls ++ Rs)
    have hA : InSigmaP k A := inSigmaP_taggedUnionList (Ls ++ Rs) fun B hB => by
      rw [List.mem_append] at hB
      exact hB.elim (hLsMem B) (hRsMem B)
    let queries : Fin m → PolyWordProg := fun i =>
      PolyWordProg.iteBit pSel
        ((PolyWordProg.const (List.replicate i.val false)).pairW PolyWordProg.id)
        ((PolyWordProg.const (List.replicate (m + i.val) false)).pairW PolyWordProg.id)
    let post : (Fin m → Bool) → PolyWordProg := fun v =>
      PolyWordProg.iteBit pSel
        (PolyWordProg.const (boolToWord (evalBits v)))
        (PolyWordProg.const (boolToWord (!evalBits v)))
    refine ⟨A, hA, ⟨queries, post⟩, fun x => ?_⟩
    rw [hspec x]
    simp only [ParallelQueryProg.eval, post, PolyWordProg.run_iteBit, hpSel x]
    cases hsel : sel x with
    | true =>
        simp only [↓reduceIte, PolyWordProg.run_const, wordToBool_boolToWord]
        rw [hLsSpec x]
        have hvec : (fun i : Fin m => A ((queries i).run x)) =
            (fun i : Fin m => (Ls[i.val]'(by omega)) x) := by
          funext i
          simp only [queries, PolyWordProg.run_iteBit, hpSel x, hsel, ↓reduceIte,
            PolyWordProg.run_pairW, PolyWordProg.run_const, PolyWordProg.run_id, A,
            taggedUnionList, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
          have hlt : i.val < (Ls ++ Rs).length := by simp [hLsLen]; omega
          have hltL : i.val < Ls.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [List.getElem_append_left hltL]
        rw [hvec]
        subst hLsLen
        exact evalBits_list Ls x
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PolyWordProg.run_const, wordToBool_boolToWord]
        have hTx : (!T x) = diffChain Rs x := hRsSpec x
        have hvec : (fun i : Fin m => A ((queries i).run x)) =
            (fun i : Fin m => (Rs[i.val]'(by omega)) x) := by
          funext i
          simp only [queries, PolyWordProg.run_iteBit, hpSel x, hsel, Bool.false_eq_true,
            ↓reduceIte, PolyWordProg.run_pairW, PolyWordProg.run_const, PolyWordProg.run_id, A,
            taggedUnionList, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
          have hlt : m + i.val < (Ls ++ Rs).length := by simp [hLsLen, hRsLen]
          have hgeL : ¬(m + i.val < Ls.length) := by omega
          have hsub : m + i.val - Ls.length = i.val := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [List.getElem_append_right (Nat.le_of_not_lt hgeL), hsub]
        rw [hvec]
        have hR : evalBits (fun i : Fin m => (Rs[i.val]'(by omega)) x) = diffChain Rs x := by
          subst hRsLen
          exact evalBits_list Rs x
        rw [hR, ← hTx, Bool.not_not]

/-- Helper: gating every language in a `diffChain` by a predicate `p` multiplies `diffChain` by `p`. -/
theorem diffChain_map_and (p : Word → Bool) (Ls : List (Word → Bool)) (x : Word) :
    diffChain (Ls.map fun A y => p y && A y) x = (p x && diffChain Ls x) := by
  induction Ls with
  | nil => simp [diffChain]
  | cons A tl ih =>
      simp only [List.map_cons, diffChain, ih]
      cases p x <;> cases A x <;> cases diffChain tl x <;> rfl

/-- Helper: `InDiffHier k m` is closed under intersecting with an `InP` predicate. -/
theorem inDiffHier_and_inP {k m : Nat} {P L : Word → Bool}
    (hP : InP P) (hL : InDiffHier k m L) : InDiffHier k m (fun x => P x && L x) := by
  rcases hL with ⟨Ls, hlen, hmem, hspec⟩
  refine ⟨Ls.map fun A x => P x && A x, by simp [hlen], ?_, fun x => ?_⟩
  · intro B hB
    rw [List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    exact inSigmaP_and (inP_subset_inSigmaP hP) (hmem A hA)
  · dsimp only
    rw [diffChain_map_and, hspec x]

/-- Helper: `InDiffHier k m` is closed under disjoint `P`-partition (`if sel then S₁ else S₂`)
when both branches lie in `InDiffHier k m`. -/
theorem inDiffHier_pPartition_same {k m : Nat} {sel S₁ S₂ : Word → Bool}
    (hsel : InP sel) (h₁ : InDiffHier k m S₁) (h₂ : InDiffHier k m S₂) :
    InDiffHier k m (fun x => if sel x then S₁ x else S₂ x) := by
  rcases h₁ with ⟨Ls₁, hlen₁, hmem₁, hspec₁⟩
  rcases h₂ with ⟨Ls₂, hlen₂, hmem₂, hspec₂⟩
  have hzip : ∀ (As Bs : List (Word → Bool)), As.length = Bs.length →
      (∀ A ∈ As, InSigmaP k A) → (∀ B ∈ Bs, InSigmaP k B) →
      ∃ Cs : List (Word → Bool), Cs.length = As.length ∧ (∀ C ∈ Cs, InSigmaP k C) ∧
        ∀ x : Word, diffChain Cs x = if sel x then diffChain As x else diffChain Bs x := by
    intro As
    induction As with
    | nil =>
        intro Bs hlen _ _
        cases Bs with
        | nil => exact ⟨[], rfl, fun _ h => by simp at h, fun x => by simp [diffChain]⟩
        | cons _ _ => simp at hlen
    | cons A tlA ih =>
        intro Bs hlen hAs hBs
        cases Bs with
        | nil => simp at hlen
        | cons B tlB =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            obtain ⟨Cs, hClen, hCmem, hCspec⟩ := ih tlB hlen
              (fun X hX => hAs X (List.mem_cons_of_mem _ hX))
              (fun X hX => hBs X (List.mem_cons_of_mem _ hX))
            let H : Word → Bool := fun x => (sel x && A x) || (!sel x && B x)
            have hH : InSigmaP k H :=
              inSigmaP_or
                (inSigmaP_and (inP_subset_inSigmaP hsel) (hAs A (List.mem_cons_self ..)))
                (inSigmaP_and (inP_subset_inSigmaP (inP_not hsel)) (hBs B (List.mem_cons_self ..)))
            refine ⟨H :: Cs, by simp [hClen], ?_, fun x => ?_⟩
            · intro C hC
              simp only [List.mem_cons] at hC
              rcases hC with rfl | h1
              · exact hH
              · exact hCmem C h1
            · simp only [diffChain, hCspec x, H]
              cases sel x <;> simp
  obtain ⟨Cs, hClen, hCmem, hCspec⟩ := hzip Ls₁ Ls₂ (by omega) hmem₁ hmem₂
  refine ⟨Cs, by omega, hCmem, fun x => ?_⟩
  dsimp only
  rw [hCspec x, hspec₁ x, hspec₂ x]

/-- Every `P^{Σ_k^P[m]}_{||}` language (`m ≥ 1`) lies in `DIFF_{m+1}(Σ_k^P) ∩ co-DIFF_{m+1}(Σ_k^P)`. -/
theorem inPSigmaKParallel_subset_diffHier_succ {k m : Nat} (hm : 1 ≤ m) {L : Word → Bool}
    (h : InPSigmaKParallel k m L) :
    InDiffHier k (m + 1) L ∧ InCoDiffHier k (m + 1) L := by
  have hdiff : ∀ {M : Word → Bool}, InPSigmaKParallel k m M → InDiffHier k (m + 1) M := by
    intro M hM
    obtain ⟨sel, S, T, hsel, hS, hT, hspec⟩ :=
      (inPSigmaKParallel_iff_pPartition_diffHier hm M).mp hM
    exact inDiffHier_of_eq
      (inDiffHier_pPartition_same hsel
        (inDiffHier_mono (Nat.le_succ m) hS)
        (inCoDiffHier_subset_diffHier_succ hT))
      (fun x => (hspec x).symm)
  exact ⟨hdiff h, hdiff (inPSigmaKParallel_compl h)⟩

/-- Exact equivalence `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||} ↔ DIFF_2(Σ_k^P) ⊆ P^{Σ_k^P[1]}`. -/
theorem inPSigmaKBounded1_eq_parallel2_iff_diff2_subset (k : Nat) :
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 2 L) ↔
    (∀ L : Word → Bool, InDiffHier k 2 L → InPSigmaKBounded k 1 L) := by
  constructor
  · intro heq L hL
    exact (heq L).mpr (inDiffHier_subset_parallel hL)
  · intro hdiff L
    constructor
    · exact inPSigmaKBounded1_subset_parallel2
    · intro hpar
      obtain ⟨sel, S, T, hsel, hS, hT, hspec⟩ :=
        (inPSigmaKParallel_iff_pPartition_diffHier (by omega : 1 ≤ 2) L).mp hpar
      have hS1 : InPSigmaKBounded k 1 S := hdiff S hS
      have hT1 : InPSigmaKBounded k 1 T :=
        inPSigmaKBounded_of_eq (inPSigmaKBounded_compl (hdiff (fun x => !T x) hT))
          (fun x => Bool.not_not (T x))
      obtain ⟨selS, S₁, T₁, hselS, hS₁, hT₁, hspecS⟩ :=
        (inPSigmaKBounded1_iff_pPartition k S).mp hS1
      obtain ⟨selT, S₂, T₂, hselT, hS₂, hT₂, hspecT⟩ :=
        (inPSigmaKBounded1_iff_pPartition k T).mp hT1
      refine (inPSigmaKBounded1_iff_pPartition k L).mpr ?_
      let sel' : Word → Bool := fun x => (sel x && selS x) || (!sel x && selT x)
      let S' : Word → Bool := fun x => (sel x && S₁ x) || (!sel x && S₂ x)
      let T' : Word → Bool := fun x => (sel x && T₁ x) || (!sel x && T₂ x)
      have hsel' : InP sel' :=
        inP_or (inP_and hsel hselS) (inP_and (inP_not hsel) hselT)
      have hS' : InSigmaP k S' :=
        inSigmaP_or (inSigmaP_and (inP_subset_inSigmaP hsel) hS₁)
          (inSigmaP_and (inP_subset_inSigmaP (inP_not hsel)) hS₂)
      have hT' : InPiP k T' :=
        inPiP_or (inPiP_and (inP_subset_inPiP hsel) hT₁)
          (inPiP_and (inP_subset_inPiP (inP_not hsel)) hT₂)
      refine ⟨sel', S', T', hsel', hS', hT', fun x => ?_⟩
      rw [hspec x, hspecS x, hspecT x]
      simp only [sel', S', T']
      cases sel x <;> cases selS x <;> cases selT x <;> simp

/-- For any two languages `A, B ∈ Σ_k^P`, `xor A B` lies in `P^{Σ_k^P[2]}_{||}`. -/
theorem inPSigmaKParallel2_xor_sigmaP {k : Nat} {A B : Word → Bool}
    (hA : InSigmaP k A) (hB : InSigmaP k B) :
    InPSigmaKParallel k 2 (fun x => xor (A x) (B x)) := by
  let U : Word → Bool := taggedUnionList [A, B]
  have hU : InSigmaP k U := inSigmaP_taggedUnionList [A, B] fun C hC => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> assumption
  let queries : Fin 2 → PolyWordProg := fun i =>
    if i.val = 0 then (PolyWordProg.const []).pairW PolyWordProg.id
    else (PolyWordProg.const [false]).pairW PolyWordProg.id
  let post : (Fin 2 → Bool) → PolyWordProg := fun v =>
    PolyWordProg.const (boolToWord (xor (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)))
  refine ⟨U, hU, ⟨queries, post⟩, fun x => ?_⟩
  simp only [ParallelQueryProg.eval, post, PolyWordProg.run_const, wordToBool_boolToWord,
    queries, U, taggedUnionList, ↓reduceIte, PolyWordProg.run_pairW, PolyWordProg.run_id,
    fstWord_pairWord, sndWord_pairWord, List.length_nil]
  rfl

/-- Combining a `Σ_k^P` language `A` with a `DIFF_m(Σ_k^P)` language `B` via `xor` lies in
`P^{Σ_k^P[m+1]}_{||}`. -/
theorem inPSigmaKParallel_succ_xor_diffHier {k m : Nat} {A B : Word → Bool}
    (hA : InSigmaP k A) (hB : InDiffHier k m B) :
    InPSigmaKParallel k (m + 1) (fun x => xor (A x) (B x)) := by
  rcases hB with ⟨Ls, hlen, hmem, hspec⟩
  let U : Word → Bool := taggedUnionList (A :: Ls)
  have hU : InSigmaP k U := inSigmaP_taggedUnionList (A :: Ls) fun C hC => by
    simp only [List.mem_cons] at hC
    rcases hC with rfl | h1
    · exact hA
    · exact hmem C h1
  let queries : Fin (m + 1) → PolyWordProg := fun i =>
    (PolyWordProg.const (List.replicate i.val false)).pairW PolyWordProg.id
  let post : (Fin (m + 1) → Bool) → PolyWordProg := fun v =>
    PolyWordProg.const (boolToWord (xor (v 0) (evalBits (fun j : Fin m => v j.succ))))
  refine ⟨U, hU, ⟨queries, post⟩, fun x => ?_⟩
  simp only [ParallelQueryProg.eval, post, PolyWordProg.run_const, wordToBool_boolToWord]
  have h0 : U ((queries 0).run x) = A x := by
    simp [queries, U, taggedUnionList]
  have htail : (fun j : Fin m => U ((queries j.succ).run x)) =
      (fun j : Fin m => (Ls[j.val]'(by omega)) x) := by
    funext j
    simp only [queries, Fin.val_succ, PolyWordProg.run_pairW, PolyWordProg.run_const,
      PolyWordProg.run_id, U, taggedUnionList, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate]
    have hlt : j.val + 1 < (A :: Ls).length := by simp [hlen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  rw [h0, htail, hspec x]
  have hL : evalBits (fun j : Fin m => (Ls[j.val]'(by omega)) x) = diffChain Ls x := by
    subst hlen
    exact evalBits_list Ls x
  rw [hL]

/-! ## Section 2: Kadin Easy–Hard String Dichotomy, Non-Uniform Advice `Σ_k^P / poly`, & Yap's Theorem -/

/-- Non-uniform polynomial-advice class `Σ_k^P / poly`: for each input length `n`, an advice word
`a n` of polynomial length `≤ c * (n + 1)^d` lets a `Σ_k^P` predicate decide `L` on `{0,1}^n`. -/
def InSigmaPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (c d : Nat) (a : Nat → Word),
    InSigmaP k V ∧
    (∀ n : Nat, (a n).length ≤ c * (n + 1) ^ d) ∧
    (∀ x : Word, L x = V (pairWord x (a x.length)))

/-- Non-uniform polynomial-advice class `Π_k^P / poly`. -/
def InPiPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  InSigmaPAdvice k (fun x => !L x)

/-- Canonical `DIFF_2(Σ_k^P)` pair language `L_pair(A)(⟨x, y⟩) := A(x) ∧ ¬A(y)`. -/
def pairDiffLang (A : Word → Bool) (z : Word) : Bool :=
  A (fstWord z) && !A (sndWord z)

/-- For every `A ∈ Σ_k^P`, `pairDiffLang A ∈ DIFF_2(Σ_k^P)`. -/
theorem inDiffHier2_pairDiffLang {k : Nat} {A : Word → Bool} (hA : InSigmaP k A) :
    InDiffHier k 2 (pairDiffLang A) :=
  (inDiffHier_two_iff k _).mpr
    ⟨fun z => A (fstWord z), fun z => A (sndWord z),
     inSigmaP_of_polyReduces hA ⟨PolyWordProg.id.fstW, fun _ => rfl⟩,
     inSigmaP_of_polyReduces hA ⟨PolyWordProg.id.sndW, fun _ => rfl⟩,
     fun _ => rfl⟩

/-- Kadin easy-string predicate relative to a `co-DIFF_2(Σ_k^P)` witness `V ∈ Σ_k^P` for
`pairDiffLang A`: `y` is *easy* at length `n` if some `x` of length `n` triggers `V ⟨x, y⟩`. -/
def IsEasyString (V : Word → Bool) (n : Nat) (y : Word) : Prop :=
  ∃ x : Word, x.length = n ∧ V (pairWord x y) = true

/-- Kadin hard-string predicate: `y ∉ A` is *hard* at length `n` if `y` is not easy at length `n`. -/
def IsHardString (A V : Word → Bool) (n : Nat) (y : Word) : Prop :=
  y.length = n ∧ A y = false ∧ ¬IsEasyString V n y

/-- Predicate stating that some easy string (or no hard string) governs length `n`. -/
def EasyStringExists (V : Word → Bool) (n : Nat) : Prop :=
  ∃ y : Word, y.length = n ∧ IsEasyString V n y

/-- **Kadin / HHH98 Easy–Hard String Dichotomy (`hhh98_easy_hard_string_dichotomy`):**
Suppose `pairDiffLang A` admits a `co-DIFF_2(Σ_k^P)` representation `U || V` with `U ∈ Π_k^P` and
`V ∈ Σ_k^P` (equivalently `!(pairDiffLang A) = !U && !V ∈ DIFF_2(Σ_k^P)`). Then at every length
`n : Nat`:
1. Every easy string `y` satisfies `A y = false` (soundness of the easy-string witness);
2. Either there exists a hard string `y_hard` of length `n`, in which case `A x = false ↔ U ⟨x, y_hard⟩ = false`
   for ALL `x` of length `n` (so `y_hard` is a single `n`-bit advice string deciding `!A` in `Σ_k^P`!),
   OR no hard string of length `n` exists, in which case `A x = false ↔ IsEasyString V n x` for ALL
   `x` of length `n` (deciding `!A` directly in `Σ_k^P` with empty advice!). -/
theorem hhh98_easy_hard_string_dichotomy {A U V : Word → Bool}
    (hrep : ∀ z : Word, pairDiffLang A z = (U z || V z))
    (n : Nat) :
    (∀ y : Word, IsEasyString V n y → A y = false) ∧
    ((∃ yHard : Word, IsHardString A V n yHard ∧
        ∀ x : Word, x.length = n → (A x = false ↔ U (pairWord x yHard) = false)) ∨
     (∀ x : Word, x.length = n → (A x = false ↔ IsEasyString V n x))) := by
  have hsound : ∀ y : Word, IsEasyString V n y → A y = false := by
    rintro y ⟨x, _, hV⟩
    have h := hrep (pairWord x y)
    simp only [pairDiffLang, fstWord_pairWord, sndWord_pairWord, hV, Bool.or_true] at h
    cases hAy : A y with
    | false => rfl
    | true => simp [hAy] at h
  refine ⟨hsound, ?_⟩
  by_cases hhard : ∃ yHard : Word, IsHardString A V n yHard
  · left
    rcases hhard with ⟨yHard, hlen, hAy, hnotEasy⟩
    refine ⟨yHard, ⟨hlen, hAy, hnotEasy⟩, fun x hx => ?_⟩
    have h := hrep (pairWord x yHard)
    have hVfalse : V (pairWord x yHard) = false := by
      cases hV : V (pairWord x yHard) with
      | false => rfl
      | true => exact absurd ⟨x, hx, hV⟩ hnotEasy
    simp only [pairDiffLang, fstWord_pairWord, sndWord_pairWord, hAy, Bool.not_false,
      Bool.and_true, hVfalse, Bool.or_false] at h
    rw [h]
  · right
    intro x hx
    constructor
    · intro hAx
      exact Classical.byContradiction fun hne => hhard ⟨x, hx, hAx, hne⟩
    · exact hsound x

/-- Under `DIFF_2(Σ_k^P) = co-DIFF_2(Σ_k^P)` (for any `k ≥ 1`), every `Π_k^P` language lies in
`Σ_k^P / poly`: `DIFF_2(Σ_k^P) = co-DIFF_2(Σ_k^P) → Π_k^P ⊆ Σ_k^P / poly`. -/
theorem diff2_eq_codiff2_implies_piP_in_sigmaP_advice {k : Nat} (hk : 1 ≤ k)
    (heq : ∀ L : Word → Bool, InDiffHier k 2 L → InCoDiffHier k 2 L) :
    ∀ L : Word → Bool, InPiP k L → InSigmaPAdvice k L := by
  intro L hL
  let A : Word → Bool := fun x => !L x
  have hA : InSigmaP k A := hL
  have hpairCo : InCoDiffHier k 2 (pairDiffLang A) := heq _ (inDiffHier2_pairDiffLang hA)
  obtain ⟨L₁, L₂, hL₁, hL₂, hspec⟩ := (inDiffHier_two_iff k _).mp hpairCo
  -- `!(pairDiffLang A z) = L₁ z && !L₂ z`, so `pairDiffLang A z = !L₁ z || L₂ z` with
  -- `U := !L₁ ∈ Π_k^P` and `V := L₂ ∈ Σ_k^P`.
  let U : Word → Bool := fun z => !L₁ z
  let V : Word → Bool := L₂
  have hrep : ∀ z : Word, pairDiffLang A z = (U z || V z) := by
    intro z
    have hz : (!pairDiffLang A z) = (L₁ z && !L₂ z) := hspec z
    simp only [U, V]
    cases h0 : pairDiffLang A z <;> cases h1 : L₁ z <;> cases h2 : L₂ z <;> simp [h0, h1, h2] at hz ⊢
  -- Advice encoding: `a n = true :: yHard` (length `n + 1`) if a hard string exists at length `n`,
  -- or `a n = [false]` (length `1`) if no hard string exists at length `n`.
  let advice : Nat → Word := fun n =>
    open Classical in
    if h : ∃ yHard : Word, IsHardString A V n yHard then
      true :: Classical.choose h
    else
      [false]
  have hadvLen : ∀ n : Nat, (advice n).length ≤ 1 * (n + 1) ^ 1 := by
    intro n
    dsimp only [advice]
    split
    · rename_i h
      have hlen := (Classical.choose_spec h).1
      simp [hlen]
    · simp
  -- Define `EasyPred(x) := ∃ w (|w| = |x|), V (pairWord w x)` in `Σ_k^P` (`k ≥ 1`).
  let EasyPred : Word → Bool := fun x =>
    open Classical in decide (IsEasyString V x.length x)
  have hEasySigma : InSigmaP k EasyPred := by
    let chk : Word → Bool := fun z =>
      decide ((sndWord z).length = (fstWord z).length) && V (pairWord (sndWord z) (fstWord z))
    have hchk : InSigmaP k chk :=
      inSigmaP_and
        (inP_subset_inSigmaP (inP_sameLen PolyWordProg.id.sndW PolyWordProg.id.fstW))
        (inSigmaP_of_polyReduces hL₂
          ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)
    refine inSigmaP_exists_poly (c := 1) (d := 1) hk hchk fun x => ?_
    have hlhs : EasyPred x = true ↔ IsEasyString V x.length x := by
      dsimp only [EasyPred]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [hlhs]
    simp only [IsEasyString, chk, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwlen, hVw⟩
      exact ⟨w, by simp [hwlen], hwlen, hVw⟩
    · rintro ⟨w, _, hwlen, hVw⟩
      exact ⟨w, hwlen, hVw⟩
  -- Combined verifier `W (pairWord x adv)`:
  -- if `head adv = true`, test `!U (pairWord x adv.tail) = L₁ (pairWord x adv.tail)`;
  -- otherwise test `EasyPred x`.
  let W : Word → Bool := fun z =>
    (wordToBool (sndWord z) && L₁ (pairWord (fstWord z) (sndWord z).tail)) ||
    (!wordToBool (sndWord z) && EasyPred (fstWord z))
  have hW : InSigmaP k W :=
    inSigmaP_or
      (inSigmaP_and (inP_subset_inSigmaP ⟨PolyWordProg.id.sndW.headBit, fun _ => rfl⟩)
        (inSigmaP_of_polyReduces hL₁
          ⟨PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.tailWord, fun _ => rfl⟩))
      (inSigmaP_and (inP_subset_inSigmaP (inP_not ⟨PolyWordProg.id.sndW.headBit, fun _ => rfl⟩))
        (inSigmaP_of_polyReduces hEasySigma ⟨PolyWordProg.id.fstW, fun _ => rfl⟩))
  refine ⟨W, 1, 1, advice, hW, hadvLen, fun x => ?_⟩
  have hdich := hhh98_easy_hard_string_dichotomy hrep x.length
  dsimp only [advice]
  split
  · rename_i h
    let yHard := Classical.choose h
    have hySpec : IsHardString A V x.length yHard := Classical.choose_spec h
    simp only [W, fstWord_pairWord, sndWord_pairWord, wordToBool, List.headD_cons, List.tail_cons,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    have hrepPair := hrep (pairWord x yHard)
    have hVfalse : V (pairWord x yHard) = false := by
      cases hV : V (pairWord x yHard) with
      | false => rfl
      | true => exact absurd ⟨x, rfl, hV⟩ hySpec.2.2
    simp only [pairDiffLang, fstWord_pairWord, sndWord_pairWord, hySpec.2.1, Bool.not_false,
      Bool.and_true, hVfalse, Bool.or_false, U, A] at hrepPair
    cases hLx : L x <;> cases hL1 : L₁ (pairWord x yHard) <;> simp_all
  · rename_i hno
    simp only [W, fstWord_pairWord, sndWord_pairWord, wordToBool, List.headD_cons,
      Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, EasyPred]
    have hiff : A x = false ↔ IsEasyString V x.length x := by
      rcases hdich.2 with ⟨yH, hyH, _⟩ | hall
      · exact absurd ⟨yH, hyH⟩ hno
      · exact hall x rfl
    cases hLx : L x with
    | true =>
        have hAx : A x = false := by simp [A, hLx]
        simp [hiff.mp hAx]
    | false =>
        have hAx : A x = true := by simp [A, hLx]
        have hnot : ¬IsEasyString V x.length x := fun he => by
          have := hiff.mpr he
          simp [hAx] at this
        simp [hnot]

/-- Helper: polynomial length bound for `(pairWord x u).length + 1` given `|u| ≤ c₁(|x|+1)^d₁`. -/
private theorem pairWord_succ_poly_bound {c₁ d₁ : Nat} (x u : Word)
    (hu : u.length ≤ c₁ * (x.length + 1) ^ d₁) :
    (pairWord x u).length + 1 ≤ (2 + c₁ + 3) * (x.length + 1) ^ max d₁ 1 := by
  have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hx : x.length ≤ (x.length + 1) ^ max d₁ 1 := by
    have h1 := pow_le_pow_right_one hN (Nat.le_max_right d₁ 1)
    simp only [Nat.pow_one] at h1
    omega
  have hu' : u.length ≤ c₁ * (x.length + 1) ^ max d₁ 1 :=
    Nat.le_trans hu (Nat.mul_le_mul_left c₁ (pow_le_pow_right_one hN (Nat.le_max_left d₁ 1)))
  have h1 : 1 ≤ (x.length + 1) ^ max d₁ 1 := Nat.one_le_pow _ _ hN
  have hmul : (2 + c₁ + 3) * (x.length + 1) ^ max d₁ 1 =
      2 * (x.length + 1) ^ max d₁ 1 + c₁ * (x.length + 1) ^ max d₁ 1 +
      3 * (x.length + 1) ^ max d₁ 1 := by
    simp only [Nat.add_mul]
  rw [pairWord_length, hmul]
  omega

/-- Helper: polynomial length bound for `pairWord (pairWord x u) v` given polynomial bounds on
`u` and `v`. -/
private theorem pairWord_nested_poly_bound {c₁ d₁ c₂ d₂ : Nat} (x u v : Word)
    (hu : u.length ≤ c₁ * (x.length + 1) ^ d₁)
    (hv : v.length ≤ c₂ * ((pairWord x u).length + 1) ^ d₂) :
    let cU := 2 + c₁ + 3
    let dU := max d₁ 1
    let cV := c₂ * cU ^ d₂
    let dV := dU * d₂
    (pairWord (pairWord x u) v).length ≤ (2 * cU + cV + 2) * (x.length + 1) ^ max dU dV := by
  dsimp only
  have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hxu := pairWord_succ_poly_bound x u hu
  have hpow := Nat.pow_le_pow_left hxu d₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hv1 : v.length ≤ (c₂ * (2 + c₁ + 3) ^ d₂) * (x.length + 1) ^ (max d₁ 1 * d₂) := by
    calc
      v.length ≤ c₂ * ((pairWord x u).length + 1) ^ d₂ := hv
      _ ≤ c₂ * ((2 + c₁ + 3) ^ d₂ * (x.length + 1) ^ (max d₁ 1 * d₂)) := Nat.mul_le_mul_left c₂ hpow
      _ = (c₂ * (2 + c₁ + 3) ^ d₂) * (x.length + 1) ^ (max d₁ 1 * d₂) := by rw [Nat.mul_assoc]
  have hD1 : (pairWord x u).length + 1 ≤
      (2 + c₁ + 3) * (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) :=
    Nat.le_trans hxu (Nat.mul_le_mul_left _ (pow_le_pow_right_one hN (Nat.le_max_left ..)))
  have hD2 : v.length ≤
      (c₂ * (2 + c₁ + 3) ^ d₂) * (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) :=
    Nat.le_trans hv1 (Nat.mul_le_mul_left _ (pow_le_pow_right_one hN (Nat.le_max_right ..)))
  have h1 : 1 ≤ (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) := Nat.one_le_pow _ _ hN
  have hmul : (2 * (2 + c₁ + 3) + c₂ * (2 + c₁ + 3) ^ d₂ + 2) *
      (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) =
      2 * ((2 + c₁ + 3) * (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂)) +
      (c₂ * (2 + c₁ + 3) ^ d₂) * (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) +
      2 * (x.length + 1) ^ max (max d₁ 1) (max d₁ 1 * d₂) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [pairWord_length, hmul]
  omega

/-- **Yap's Theorem at Arbitrary Level `k ≥ 1` (`piP_in_sigmaP_advice_implies_ph_collapse`):**
If `Π_k^P ⊆ Σ_k^P / poly`, then `Σ_{k+2}^P = Π_{k+2}^P` and therefore `PH = Σ_{k+2}^P`!
In particular, at `k = 1`, `co-NP ⊆ NP / poly → PH = Σ_3^P` (Kadin 1988 / Yap 1983). -/
theorem piP_in_sigmaP_advice_implies_ph_collapse {k : Nat} (hk : 1 ≤ k)
    (hadv : ∀ L : Word → Bool, InPiP k L → InSigmaPAdvice k L) :
    (∀ L : Word → Bool, InSigmaP (k + 2) L ↔ InPiP (k + 2) L) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP (k + 2) L) := by
  have hpi_to_sigma : ∀ L : Word → Bool, InPiP (k + 2) L → InSigmaP (k + 2) L := by
    intro L hL
    -- `L ∈ Π_{k+2}^P`: `L x = true ↔ ∀ u (|u| ≤ c₁(|x|+1)^d₁), M (pairWord x u) = true`
    -- with `M ∈ Σ_{k+1}^P`, i.e. `M z = true ↔ ∃ v (|v| ≤ c₂(|z|+1)^d₂), Q (pairWord z v) = true`
    -- with `Q ∈ Π_k^P`.
    obtain ⟨M, c₁, d₁, hM, hLspec⟩ := (inPiP_succ_iff (k + 1) L).mp hL
    obtain ⟨Q, c₂, d₂, hQ, hMspec⟩ := hM
    -- Apply advice assumption `hadv` to `Q ∈ Π_k^P`: obtain `V ∈ Σ_k^P` and advice `a : Nat → Word`.
    obtain ⟨V, cA, dA, a, hV, haLen, hQadv⟩ := hadv Q hQ
    -- Compute polynomial upper bound `cMax * (|x|+1)^dMax` on `|pairWord (pairWord x u) v|`.
    let cU := 2 + c₁ + 3
    let dU := max d₁ 1
    let cVlen := c₂ * cU ^ d₂
    let dVlen := dU * d₂
    let cMax := 2 * cU + cVlen + 2
    let dMax := max dU dVlen
    have hz_bound : ∀ (x u v : Word),
        u.length ≤ c₁ * (x.length + 1) ^ d₁ →
        v.length ≤ c₂ * ((pairWord x u).length + 1) ^ d₂ →
        (pairWord (pairWord x u) v).length ≤ cMax * (x.length + 1) ^ dMax :=
      fun x u v hu hv => pairWord_nested_poly_bound x u v hu hv
    -- Bundle advice for ALL lengths `0..B` where `B := cMax * (x.length + 1) ^ dMax` into one
    -- encoded list `advList = encodeWordList [a 0, a 1, ..., a B]`.
    -- Bound on each `|(a i)|` for `i ≤ B`:
    -- `cA * (B + 1)^dA ≤ cA * (cMax + 1)^dA * (x.length + 1)^(dMax * dA)`.
    let cA1 := cA * (cMax + 1) ^ dA
    let dA1 := dMax * dA
    have ha_entry : ∀ (x : Word) (i : Nat), i ≤ cMax * (x.length + 1) ^ dMax →
        (a i).length ≤ cA1 * (x.length + 1) ^ dA1 := by
      intro x i hi
      have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h1 : 1 ≤ (x.length + 1) ^ dMax := Nat.one_le_pow dMax _ hN
      have hstep : i + 1 ≤ (cMax + 1) * (x.length + 1) ^ dMax := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      have hpow := Nat.pow_le_pow_left hstep dA
      rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
      calc
        (a i).length ≤ cA * (i + 1) ^ dA := haLen i
        _ ≤ cA * ((cMax + 1) ^ dA * (x.length + 1) ^ dA1) := Nat.mul_le_mul_left cA hpow
        _ = cA1 * (x.length + 1) ^ dA1 := by rw [Nat.mul_assoc]
    -- Total length of `encodeWordList ((List.range (B + 1)).map a)` is at most
    -- `(B + 1) * (2 * cA1 * (x.length + 1)^dA1 + 2) ≤ cList * (x.length + 1)^dList`.
    let cList := (cMax + 1) * (2 * cA1 + 2)
    let dList := dMax + dA1
    have hlist_len : ∀ x : Word,
        (encodeWordList ((List.range (cMax * (x.length + 1) ^ dMax + 1)).map a)).length ≤
          cList * (x.length + 1) ^ dList := by
      intro x
      have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h1B : 1 ≤ (x.length + 1) ^ dMax := Nat.one_le_pow dMax _ hN
      have h1A : 1 ≤ (x.length + 1) ^ dA1 := Nat.one_le_pow dA1 _ hN
      have hlen1 := encodeWordList_length_le
        ((List.range (cMax * (x.length + 1) ^ dMax + 1)).map a)
        (cA1 * (x.length + 1) ^ dA1) fun w hw => by
          rw [List.mem_map] at hw
          rcases hw with ⟨i, hi, rfl⟩
          rw [List.mem_range] at hi
          exact ha_entry x i (by omega)
      simp only [List.length_map, List.length_range] at hlen1
      have hB1 : cMax * (x.length + 1) ^ dMax + 1 ≤ (cMax + 1) * (x.length + 1) ^ dMax := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      have h2B : 2 * (cA1 * (x.length + 1) ^ dA1) + 2 ≤ (2 * cA1 + 2) * (x.length + 1) ^ dA1 := by
        simp only [Nat.add_mul, Nat.mul_assoc]; omega
      calc
        (encodeWordList ((List.range (cMax * (x.length + 1) ^ dMax + 1)).map a)).length
            ≤ (cMax * (x.length + 1) ^ dMax + 1) * (2 * (cA1 * (x.length + 1) ^ dA1) + 2) := hlen1
        _ ≤ ((cMax + 1) * (x.length + 1) ^ dMax) * ((2 * cA1 + 2) * (x.length + 1) ^ dA1) :=
            Nat.mul_le_mul hB1 h2B
        _ = cList * (x.length + 1) ^ dList := poly_mul_eq ..
    -- Now guess the advice bundle `L_adv` (`∃ L_adv` at outer `Σ_{k+2}^P` level!), and verify in
    -- `Π_{k+1}^P` TWO conditions (both `∀` over `Σ_k^P`, hence in `Π_{k+1}^P`):
    -- (1) Soundness of `L_adv` on all `z` of length `≤ B`:
    --     `∀ z (|z| ≤ B), V (pairWord z (nthItemAux |z| L_adv)) = true → Q z = true`
    --     Note: `!V (...) || Q z` is `(Π_k^P || Π_k^P) = Π_k^P`? Wait: `V ∈ Σ_k^P`, so `!V ∈ Π_k^P`,
    --     and `Q ∈ Π_k^P`! Thus `!V (...) || Q z ∈ Π_k^P` — so `∀ z, (!V || Q)` is `Π_k^P`
    --     (by `inPiP_forall_poly` for `k ≥ 1`!), hence `⊆ Π_{k+1}^P`!
    -- (2) Simulation of `L` using `V` and `L_adv`:
    --     `∀ u (|u| ≤ c₁(|x|+1)^d₁), ∃ v (|v| ≤ c₂(|pairWord x u|+1)^d₂),
    --        V (pairWord (pairWord (pairWord x u) v) (nthItemAux |pairWord (pairWord x u) v| L_adv))`
    --     Since `V ∈ Σ_k^P` and `k ≥ 1`, `∃ v, V (...)` is STILL `Σ_k^P` (`inSigmaP_exists_poly`),
    --     so `∀ u, ∃ v, V (...)` is `Π_{k+1}^P` (`inPiP_succ_of_forall_sigmaP`)!
    -- Combining (1) and (2) gives a `Π_{k+1}^P` body, so `∃ L_adv, (1) ∧ (2)` is `Σ_{k+2}^P`!!
    let SimV : Word → Bool := fun z =>
      -- `z = pairWord (pairWord x adv) u`
      open Classical in
      decide (∃ v : Word, v.length ≤ c₂ * ((pairWord (fstWord (fstWord z)) (sndWord z)).length + 1) ^ d₂ ∧
        V (pairWord (pairWord (pairWord (fstWord (fstWord z)) (sndWord z)) v)
          (nthItemAux (pairWord (pairWord (fstWord (fstWord z)) (sndWord z)) v).length
            (sndWord (fstWord z)))) = true)
    have hSimV_sigma : InSigmaP k SimV := by
      let body : Word → Bool := fun p =>
        -- `p = pairWord z v`, `z = pairWord (pairWord x adv) u`
        let x := fstWord (fstWord (fstWord p))
        let adv := sndWord (fstWord (fstWord p))
        let u := sndWord (fstWord p)
        let v := sndWord p
        let xu := pairWord x u
        let xuv := pairWord xu v
        decide (v.length ≤ c₂ * (xu.length + 1) ^ d₂) &&
          V (pairWord xuv (nthItemAux xuv.length adv))
      have hbody : InSigmaP k body := by
        let pX : PolyWordProg := PolyWordProg.id.fstW.fstW.fstW
        let pAdv : PolyWordProg := PolyWordProg.id.fstW.fstW.sndW
        let pU : PolyWordProg := PolyWordProg.id.fstW.sndW
        let pV : PolyWordProg := PolyWordProg.id.sndW
        let pXU : PolyWordProg := pX.pairW pU
        let pXUV : PolyWordProg := pXU.pairW pV
        have hlenP : InP (fun p => decide ((pV.run p).length ≤ c₂ * ((pXU.run p).length + 1) ^ d₂)) :=
          inP_of_eq (inP_leLen pV ((PolyWordProg.polyPad c₂ d₂).comp pXU)) fun p => by simp
        have hVP : InSigmaP k (fun p => V (pairWord (pXUV.run p) (nthItemAux (pXUV.run p).length (pAdv.run p)))) :=
          inSigmaP_of_polyReduces hV ⟨pXUV.pairW (pXUV.nthItem pAdv), fun _ => rfl⟩
        exact inSigmaP_and (inP_subset_inSigmaP hlenP) hVP
      -- Bound `|v|` in terms of `|z|`: `|pairWord x u| ≤ 2|x| + |u| + 2 ≤ 2|z| + |z| + 2 ≤ 3(|z|+1)`,
      -- so `c₂ * (|pairWord x u| + 1)^d₂ ≤ c₂ * 4^d₂ * (|z| + 1)^d₂`.
      refine inSigmaP_exists_poly (c := c₂ * 4 ^ d₂) (d := d₂) hk hbody fun z => ?_
      simp only [SimV, decide_eq_true_eq, body, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨v, hv, hVv⟩
        refine ⟨v, ?_, hv, hVv⟩
        have h1 : (fstWord (fstWord z)).length ≤ z.length :=
          Nat.le_trans (fstWord_length_le _) (fstWord_length_le _)
        have h2 : (sndWord z).length ≤ z.length := sndWord_length_le z
        have hstep : (pairWord (fstWord (fstWord z)) (sndWord z)).length + 1 ≤ 4 * (z.length + 1) := by
          simp only [pairWord_length]; omega
        have hpow := Nat.pow_le_pow_left hstep d₂
        rw [Nat.mul_pow] at hpow
        calc
          v.length ≤ c₂ * ((pairWord (fstWord (fstWord z)) (sndWord z)).length + 1) ^ d₂ := hv
          _ ≤ c₂ * (4 ^ d₂ * (z.length + 1) ^ d₂) := Nat.mul_le_mul_left c₂ hpow
          _ = c₂ * 4 ^ d₂ * (z.length + 1) ^ d₂ := by rw [Nat.mul_assoc]
      · rintro ⟨v, _, hv, hVv⟩
        exact ⟨v, hv, hVv⟩
    let SoundAdv : Word → Bool := fun p =>
      -- `p = pairWord x adv`
      open Classical in
      decide (∀ w : Word, w.length ≤ cMax * ((fstWord p).length + 1) ^ dMax →
        (!V (pairWord w (nthItemAux w.length (sndWord p))) || Q w) = true)
    have hSoundPi : InPiP k SoundAdv := by
      let inner : Word → Bool := fun q =>
        -- `q = pairWord p w`, `p = pairWord x adv`
        !decide ((sndWord q).length ≤ cMax * ((fstWord (fstWord q)).length + 1) ^ dMax) ||
        (!V (pairWord (sndWord q) (nthItemAux (sndWord q).length (sndWord (fstWord q)))) ||
         Q (sndWord q))
      have hinner : InPiP k inner := by
        let pX : PolyWordProg := PolyWordProg.id.fstW.fstW
        let pAdv : PolyWordProg := PolyWordProg.id.fstW.sndW
        let pW : PolyWordProg := PolyWordProg.id.sndW
        have hlenCheck : InP (fun q => !decide ((pW.run q).length ≤ cMax * ((pX.run q).length + 1) ^ dMax)) :=
          inP_not (inP_of_eq (inP_leLen pW ((PolyWordProg.polyPad cMax dMax).comp pX)) fun q => by simp)
        have hnotV : InPiP k (fun q => !V (pairWord (pW.run q) (nthItemAux (pW.run q).length (pAdv.run q)))) :=
          (inPiP_compl_iff k _).mpr
            (inSigmaP_of_polyReduces hV ⟨pW.pairW (pW.nthItem pAdv), fun _ => rfl⟩)
        have hQw : InPiP k (fun q => Q (pW.run q)) :=
          inPiP_of_polyReduces hQ ⟨pW, fun _ => rfl⟩
        exact inPiP_or (inP_subset_inPiP hlenCheck) (inPiP_or hnotV hQw)
      refine inPiP_forall_poly (c := cMax) (d := dMax) hk hinner fun p => ?_
      simp only [SoundAdv, decide_eq_true_eq, inner, fstWord_pairWord, sndWord_pairWord,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hall w hw
        by_cases hle : w.length ≤ cMax * ((fstWord p).length + 1) ^ dMax
        · exact Or.inr (by simpa [Bool.or_eq_true] using hall w hle)
        · exact Or.inl hle
      · intro hall w hw
        have hlenp : w.length ≤ cMax * (p.length + 1) ^ dMax :=
          Nat.le_trans hw (Nat.mul_le_mul_left cMax
            (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le p)) dMax))
        rcases hall w hlenp with hbad | hok
        · exact absurd hw hbad
        · simpa [Bool.or_eq_true] using hok
    let SimAllU : Word → Bool := fun p =>
      open Classical in
      decide (∀ u : Word, u.length ≤ c₁ * ((fstWord p).length + 1) ^ d₁ → SimV (pairWord p u) = true)
    have hSimAllPi : InPiP (k + 1) SimAllU := by
      let bodyU : Word → Bool := fun q =>
        !decide ((sndWord q).length ≤ c₁ * ((fstWord (fstWord q)).length + 1) ^ d₁) || SimV q
      have hbodyU : InSigmaP k bodyU :=
        inSigmaP_or
          (inP_subset_inSigmaP (inP_not (inP_of_eq
            (inP_leLen PolyWordProg.id.sndW
              ((PolyWordProg.polyPad c₁ d₁).comp PolyWordProg.id.fstW.fstW))
            fun q => by simp)))
          hSimV_sigma
      refine inPiP_succ_of_forall_sigmaP (c := c₁) (d := d₁) hbodyU fun p => ?_
      simp only [SimAllU, decide_eq_true_eq, bodyU, fstWord_pairWord, sndWord_pairWord,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hall u hu
        by_cases hle : u.length ≤ c₁ * ((fstWord p).length + 1) ^ d₁
        · exact Or.inr (hall u hle)
        · exact Or.inl hle
      · intro hall u hu
        have hlenp : u.length ≤ c₁ * (p.length + 1) ^ d₁ :=
          Nat.le_trans hu (Nat.mul_le_mul_left c₁
            (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le p)) d₁))
        rcases hall u hlenp with hbad | hok
        · exact absurd hu hbad
        · exact hok
    -- Combine `SoundAdv && SimAllU ∈ Π_{k+1}^P` and existentially quantify `adv` to obtain `Σ_{k+2}^P`.
    refine inSigmaP_succ_of_exists_piP (c := cList) (d := dList)
      (inPiP_and (inPiP_subset_inPiP_succ hSoundPi) hSimAllPi) fun x => ?_
    rw [hLspec x]
    constructor
    · intro hall
      let adv := encodeWordList ((List.range (cMax * (x.length + 1) ^ dMax + 1)).map a)
      refine ⟨adv, hlist_len x, ?_⟩
      simp only [Bool.and_eq_true, SoundAdv, SimAllU, decide_eq_true_eq, fstWord_pairWord,
        sndWord_pairWord]
      have hnth : ∀ w : Word, w.length ≤ cMax * (x.length + 1) ^ dMax →
          nthItemAux w.length adv = a w.length := by
        intro w hw
        dsimp only [adv]
        rw [nthItemAux_encodeWordList]
        have hlt : w.length < ((List.range (cMax * (x.length + 1) ^ dMax + 1)).map a).length := by
          simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp
      constructor
      · intro w hw
        rw [hnth w hw, ← hQadv w]
        cases Q w <;> rfl
      · intro u hu
        obtain ⟨v, hv, hQv⟩ := (hMspec (pairWord x u)).mp (hall u hu)
        simp only [SimV, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord]
        refine ⟨v, hv, ?_⟩
        rw [hnth (pairWord (pairWord x u) v) (hz_bound x u v hu hv), ← hQadv]
        exact hQv
    · rintro ⟨adv, _, hboth⟩
      simp only [Bool.and_eq_true, SoundAdv, SimAllU, decide_eq_true_eq, fstWord_pairWord,
        sndWord_pairWord] at hboth
      intro u hu
      have hsim := hboth.2 u hu
      simp only [SimV, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hsim
      rcases hsim with ⟨v, hv, hVv⟩
      have hsnd := hboth.1 (pairWord (pairWord x u) v) (hz_bound x u v hu hv)
      rw [hVv] at hsnd
      simp only [Bool.not_true, Bool.false_or] at hsnd
      exact (hMspec (pairWord x u)).mpr ⟨v, hv, hsnd⟩
  have hsym : ∀ L : Word → Bool, InSigmaP (k + 2) L ↔ InPiP (k + 2) L := by
    intro L
    constructor
    · intro hL
      exact hpi_to_sigma (fun x => !L x) ((inPiP_compl_iff (k + 2) L).mpr hL)
    · exact hpi_to_sigma L
  exact ⟨hsym, sigmaP_eq_piP_implies_ph_collapse (by omega) hsym⟩

/-! ## Section 3: Flagship Theorem 1 — HHH98 Downward Collapse at `k ≥ 3` (`1` vs `2` Queries) -/

/-- Auxiliary polynomial bound for decomposing a `Π_k^P` language (`k ≥ 3`) into two outer
quantifiers `∀ u₁ ∃ u₂` over a `Π_{k-2}^P` matrix `Q`. -/
private theorem piP_two_level_decomp {k : Nat} (hk : 3 ≤ k) {L : Word → Bool} (hL : InPiP k L) :
    ∃ (Q : Word → Bool) (c₁ d₁ c₂ d₂ cM dM : Nat),
      InPiP (k - 2) Q ∧
      (∀ (y u₁ u₂ : Word),
        u₁.length ≤ c₁ * (y.length + 1) ^ d₁ →
        u₂.length ≤ c₂ * ((pairWord y u₁).length + 1) ^ d₂ →
        (pairWord (pairWord y u₁) u₂).length ≤ cM * (y.length + 1) ^ dM) ∧
      (∀ y : Word, L y = true ↔
        ∀ u₁ : Word, u₁.length ≤ c₁ * (y.length + 1) ^ d₁ →
          ∃ u₂ : Word, u₂.length ≤ c₂ * ((pairWord y u₁).length + 1) ^ d₂ ∧
            Q (pairWord (pairWord y u₁) u₂) = true) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨M, c₁, d₁, hM, hLspec⟩ := (inPiP_succ_iff (k' + 2) L).mp hL
  obtain ⟨Q, c₂, d₂, hQ, hMspec⟩ := hM
  let cU := 2 + c₁ + 3
  let dU := max d₁ 1
  let cV := c₂ * cU ^ d₂
  let dV := dU * d₂
  let cM := 2 * cU + cV + 2
  let dM := max dU dV
  refine ⟨Q, c₁, d₁, c₂, d₂, cM, dM, ?_, fun y u₁ u₂ hu₁ hu₂ => pairWord_nested_poly_bound y u₁ u₂ hu₁ hu₂, fun y => ?_⟩
  · have hsub : k' + 3 - 2 = k' + 1 := by omega
    rw [hsub]
    exact hQ
  · rw [hLspec y]
    constructor
    · intro hall u₁ hu₁
      exact (hMspec (pairWord y u₁)).mp (hall u₁ hu₁)
    · intro hall u₁ hu₁
      exact (hMspec (pairWord y u₁)).mpr (hall u₁ hu₁)

/-- **Flagship Theorem 1 (HHH98 Downward Translation from `1` vs `2` Queries at `k ≥ 3` —
`hhh98_downward_translation_from_1_vs_2_queries`):**
Suppose `k ≥ 3` and `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}`. Then EVERY `L ∈ Π_k^P` lies in `Σ_k^P`!

**Proof Idea (Hemaspaandra–Hemaspaandra–Hempel 1998):**
Decompose `L ∈ Π_k^P` as `L(y) ↔ ∀ u₁ ∃ u₂, Q(⟨⟨y, u₁⟩, u₂⟩)` with `Q ∈ Π_{k-2}^P` and
`A := !Q ∈ Σ_{k-2}^P ⊆ Σ_k^P`. The pair XOR language `X(⟨x, y⟩) := xor (A x) (L y)` lies in
`P^{Σ_k^P[2]}_{||} = P^{Σ_k^P[1]} = Σ_k^P ⊕_P Π_k^P`, giving a `P`-selector `sel` and branches
`S ∈ Σ_k^P`, `T ∈ Π_k^P`. Now `L(y)` holds iff one of three `Σ_k^P` branches holds:
1. `Branch₁(y)`: `∃ x` (`|x| ≤ m(|y|)`) with `Q(x) ∧ sel(x, y) ∧ S(x, y)` (`∈ Σ_k^P`),
2. `Branch₂(y)`: `∃ x` (`|x| ≤ m(|y|)`) with `A(x) ∧ !sel(x, y) ∧ !T(x, y)` (`∈ Σ_k^P`),
3. `Branch₃(y)`: `sel(·, y)` agrees with `A` on all `|x| ≤ m(|y|)` (`∈ Π_{k-1}^P ⊆ Σ_k^P`), AND
   `∀ u₁ ∃ u₂, !sel(⟨⟨y, u₁⟩, u₂⟩, y)` (`∈ Π_2^P ⊆ Σ_k^P` strictly because **`k ≥ 3`**!). -/
theorem hhh98_downward_translation_from_1_vs_2_queries {k : Nat} (hk : 3 ≤ k)
    (heq : ∀ M : Word → Bool, InPSigmaKBounded k 1 M ↔ InPSigmaKParallel k 2 M)
    {L : Word → Bool} (hL : InPiP k L) :
    InSigmaP k L := by
  obtain ⟨Q, c₁, d₁, c₂, d₂, cM, dM, hQ, hbound, hLspec⟩ := piP_two_level_decomp hk hL
  let A : Word → Bool := fun x => !Q x
  have hA_low : InSigmaP (k - 2) A := hQ
  have hA_k : InSigmaP k A := inSigmaP_mono (by omega) hA_low
  have hL_not : InSigmaP k (fun y => !L y) := hL
  -- `X (pairWord x y) := xor (A x) (!L y)` lies in `P^{Σ_k^P[2]}_{||}`!
  let X : Word → Bool := fun z => xor (A (fstWord z)) (!L (sndWord z))
  have hXpar : InPSigmaKParallel k 2 X :=
    inPSigmaKParallel2_xor_sigmaP
      (inSigmaP_of_polyReduces hA_k ⟨PolyWordProg.id.fstW, fun _ => rfl⟩)
      (inSigmaP_of_polyReduces hL_not ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
  -- Collapse `X` into `P^{Σ_k^P[1]} = Σ_k^P ⊕_P Π_k^P`.
  obtain ⟨sel, S, T, hsel, hS, hT, hXspec⟩ :=
    (inPSigmaKBounded1_iff_pPartition k X).mp ((heq X).mpr hXpar)
  -- Branch 1: `∃ x (|x| ≤ m(|y|)), Q x ∧ sel (pairWord x y) ∧ !S (pairWord x y)`?
  -- Carefully check the XOR truth table!
  -- `X (pairWord x y) = xor (A x) (!L y)`:
  --   - When `Q x = true`, `A x = false`, so `X (pairWord x y) = !L y`.
  --     Thus if `sel (pairWord x y) = true`, then `S (pairWord x y) = !L y`!
  --     WAIT: `!S` is `Π_k^P`, not `Σ_k^P`! So instead take `X' := xor (A x) (L y) = !X`!
  -- Let's use `X' (pairWord x y) := !X (pairWord x y) = xor (A x) (L y)` (still in `P^{Σ_k^P[2]}_{||}`!):
  --   - When `Q x = true` (`A x = false`): `X'(x, y) = L y`!
  --     If `sel'(x, y) = true`: `S'(x, y) = L y` (`S' ∈ Σ_k^P`!).
  --   - When `A x = true`: `X'(x, y) = !L y`!
  --     If `sel'(x, y) = false`: `!T'(x, y) = L y` (`!T' ∈ Σ_k^P`!).
  --   - If neither witness exists on `|x| ≤ m(|y|)` AND `L y = true`, then for EVERY `|x| ≤ m(|y|)`:
  --     if `Q x = true` (`A x = false`), we cannot have `sel'(x, y) = true` (since then `S' = L y = true`
  --     would trigger Branch 1!), so `sel'(x, y) = false = A x`!
  --     if `A x = true`, we cannot have `sel'(x, y) = false` (since then `!T' = L y = true`
  --     would trigger Branch 2!), so `sel'(x, y) = true = A x`!
  --     Therefore `∀ x (|x| ≤ m(|y|)), sel'(x, y) = A x` (`Agree(y)`), AND `!sel'(x, y) = Q x`!
  let X' : Word → Bool := fun z => !X z
  have hX'par : InPSigmaKParallel k 2 X' := inPSigmaKParallel_compl hXpar
  obtain ⟨sel', S', T', hsel', hS', hT', hX'spec⟩ :=
    (inPSigmaKBounded1_iff_pPartition k X').mp ((heq X').mpr hX'par)
  have hX'val : ∀ x y : Word,
      xor (A x) (L y) = if sel' (pairWord x y) then S' (pairWord x y) else T' (pairWord x y) := by
    intro x y
    have hx := hX'spec (pairWord x y)
    simp only [X', X, fstWord_pairWord, sndWord_pairWord] at hx
    rw [← hx]
    cases A x <;> cases L y <;> rfl
  -- Branch 1: `∃ x (|x| ≤ cM * (|y|+1)^dM), Q x ∧ sel' (pairWord x y) ∧ S' (pairWord x y)`.
  let B1 : Word → Bool := fun y =>
    open Classical in
    decide (∃ x : Word, x.length ≤ cM * (y.length + 1) ^ dM ∧
      Q x = true ∧ sel' (pairWord x y) = true ∧ S' (pairWord x y) = true)
  have hB1 : InSigmaP k B1 := by
    let body1 : Word → Bool := fun z =>
      -- `z = pairWord y x`
      Q (sndWord z) && sel' (pairWord (sndWord z) (fstWord z)) && S' (pairWord (sndWord z) (fstWord z))
    have hbody1 : InSigmaP k body1 :=
      inSigmaP_and
        (inSigmaP_and
          (inSigmaP_of_polyReduces (inPiP_subset_inSigmaP_of_lt (by omega) hQ)
            ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
          (inP_subset_inSigmaP (inP_of_polyReduces hsel'
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)))
        (inSigmaP_of_polyReduces hS'
          ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)
    refine inSigmaP_exists_poly (c := cM) (d := dM) (by omega) hbody1 fun y => ?_
    simp only [B1, decide_eq_true_eq, body1, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]
    constructor
    · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, hx, ⟨h1, h2⟩, h3⟩; exact ⟨x, hx, h1, h2, h3⟩
  -- Branch 2: `∃ x (|x| ≤ cM * (|y|+1)^dM), A x ∧ !sel' (pairWord x y) ∧ !T' (pairWord x y)`.
  let B2 : Word → Bool := fun y =>
    open Classical in
    decide (∃ x : Word, x.length ≤ cM * (y.length + 1) ^ dM ∧
      A x = true ∧ sel' (pairWord x y) = false ∧ T' (pairWord x y) = false)
  have hB2 : InSigmaP k B2 := by
    let body2 : Word → Bool := fun z =>
      A (sndWord z) && !sel' (pairWord (sndWord z) (fstWord z)) && !T' (pairWord (sndWord z) (fstWord z))
    have hbody2 : InSigmaP k body2 :=
      inSigmaP_and
        (inSigmaP_and
          (inSigmaP_of_polyReduces hA_k ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
          (inP_subset_inSigmaP (inP_not (inP_of_polyReduces hsel'
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩))))
        (inSigmaP_of_polyReduces hT'
          ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)
    refine inSigmaP_exists_poly (c := cM) (d := dM) (by omega) hbody2 fun y => ?_
    simp only [B2, decide_eq_true_eq, body2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, hx, ⟨h1, h2⟩, h3⟩; exact ⟨x, hx, h1, h2, h3⟩
  -- Branch 3a (`Agree`): `∀ x (|x| ≤ cM * (|y|+1)^dM), sel' (pairWord x y) = A x`.
  -- Split into `Agree1 := ∀ x, !sel'(x,y) || A x` (`Π_{k-1}^P ⊆ Σ_k^P`) and
  -- `Agree2 := ∀ x, sel'(x,y) || Q x` (`Π_{k-2}^P ⊆ Σ_k^P` since `k - 2 ≥ 1`).
  let Agree1 : Word → Bool := fun y =>
    open Classical in
    decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
      (!sel' (pairWord x y) || A x) = true)
  have hAgree1 : InSigmaP k Agree1 := by
    have hpi : InPiP (k - 1) Agree1 := by
      have hsucc : k - 1 = (k - 2) + 1 := by omega
      rw [hsucc]
      let inner : Word → Bool := fun z =>
        !sel' (pairWord (sndWord z) (fstWord z)) || A (sndWord z)
      have hinner : InSigmaP (k - 2) inner :=
        inSigmaP_or
          (inP_subset_inSigmaP (inP_not (inP_of_polyReduces hsel'
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)))
          (inSigmaP_of_polyReduces hA_low ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
      refine inPiP_succ_of_forall_sigmaP (c := cM) (d := dM) hinner fun y => ?_
      simp [Agree1, inner]
    exact inPiP_subset_inSigmaP_of_lt (by omega) hpi
  let Agree2 : Word → Bool := fun y =>
    open Classical in
    decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
      (sel' (pairWord x y) || Q x) = true)
  have hAgree2 : InSigmaP k Agree2 := by
    have hpi : InPiP (k - 2) Agree2 := by
      let inner : Word → Bool := fun z =>
        sel' (pairWord (sndWord z) (fstWord z)) || Q (sndWord z)
      have hinner : InPiP (k - 2) inner :=
        inPiP_or
          (inP_subset_inPiP (inP_of_polyReduces hsel'
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩))
          (inPiP_of_polyReduces hQ ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
      refine inPiP_forall_poly (c := cM) (d := dM) (by omega) hinner fun y => ?_
      simp [Agree2, inner]
    exact inPiP_subset_inSigmaP_of_lt (by omega) hpi
  -- Branch 3b (`SimL`): `∀ u₁ (|u₁| ≤ c₁(|y|+1)^d₁), ∃ u₂ (|u₂| ≤ c₂(|pairWord y u₁|+1)^d₂),
  --   !sel' (pairWord (pairWord (pairWord y u₁) u₂) y) = true`.
  -- This is strictly `Π_2^P`, hence fits inside `Σ_k^P` BECAUSE `k ≥ 3` (`2 < k`)!
  let SimInner : Word → Bool := fun z =>
    -- `z = pairWord y u₁`
    open Classical in
    decide (∃ u₂ : Word, u₂.length ≤ c₂ * (z.length + 1) ^ d₂ ∧
      !sel' (pairWord (pairWord z u₂) (fstWord z)) = true)
  have hSimInner : InSigmaP 1 SimInner := by
    let pBody : Word → Bool := fun q =>
      !sel' (pairWord (pairWord (fstWord q) (sndWord q)) (fstWord (fstWord q)))
    have hpBody : InP pBody :=
      inP_not (inP_of_polyReduces hsel'
        ⟨(PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW).pairW PolyWordProg.id.fstW.fstW,
         fun _ => rfl⟩)
    refine inSigmaP_succ_of_exists_piP (c := c₂) (d := d₂) (inP_subset_inPiP hpBody) fun z => ?_
    simp [SimInner, pBody]
  let SimL : Word → Bool := fun y =>
    open Classical in
    decide (∀ u₁ : Word, u₁.length ≤ c₁ * (y.length + 1) ^ d₁ → SimInner (pairWord y u₁) = true)
  have hSimLPi2 : InPiP 2 SimL :=
    inPiP_succ_of_forall_sigmaP (c := c₁) (d := d₁) hSimInner fun y => by simp [SimL]
  have hSimL : InSigmaP k SimL := inPiP_subset_inSigmaP_of_lt (by omega) hSimLPi2
  -- Combine all three branches into one `Σ_k^P` predicate and verify exact extensional equality with `L`.
  let L' : Word → Bool := fun y => B1 y || B2 y || (Agree1 y && Agree2 y && SimL y)
  have hL' : InSigmaP k L' :=
    inSigmaP_or (inSigmaP_or hB1 hB2) (inSigmaP_and (inSigmaP_and hAgree1 hAgree2) hSimL)
  refine inSigmaP_of_eq hL' fun y => ?_
  -- Soundness (`L' y = true → L y = true`) and Completeness (`L y = true → L' y = true`).
  have hiff : L' y = true ↔ L y = true := by
    constructor
    · intro hLy'
      simp only [L', Bool.or_eq_true, Bool.and_eq_true] at hLy'
      rcases hLy' with (h1 | h2) | ⟨⟨ha1, ha2⟩, hsim⟩
      · -- Branch 1 soundness
        simp only [B1, decide_eq_true_eq] at h1
        rcases h1 with ⟨x, _, hQx, hselx, hSx⟩
        have hv := hX'val x y
        simp only [A, hQx, Bool.not_true, Bool.false_bne, hselx, ↓reduceIte, hSx] at hv
        exact hv
      · -- Branch 2 soundness
        simp only [B2, decide_eq_true_eq] at h2
        rcases h2 with ⟨x, _, hAx, hselx, hTx⟩
        have hv := hX'val x y
        simp only [hAx, Bool.true_bne, hselx, Bool.false_eq_true, ↓reduceIte, hTx] at hv
        cases hLy : L y <;> simp_all
      · -- Branch 3 soundness: `Agree1 ∧ Agree2` implies `!sel'(x, y) = Q x` for all `|x| ≤ m(|y|)`.
        simp only [Agree1, Agree2, SimL, decide_eq_true_eq] at ha1 ha2 hsim
        refine (hLspec y).mpr fun u₁ hu₁ => ?_
        have hsi := hsim u₁ hu₁
        simp only [SimInner, decide_eq_true_eq, fstWord_pairWord] at hsi
        rcases hsi with ⟨u₂, hu₂, hns⟩
        refine ⟨u₂, hu₂, ?_⟩
        have hlen := hbound y u₁ u₂ hu₁ hu₂
        have h2 := ha2 (pairWord (pairWord y u₁) u₂) hlen
        have hsf : sel' (pairWord (pairWord (pairWord y u₁) u₂) y) = false := by
          cases hs : sel' (pairWord (pairWord (pairWord y u₁) u₂) y) <;> simp [hs] at hns ⊢
        rw [hsf] at h2
        simpa using h2
    · intro hLy
      simp only [L', Bool.or_eq_true, Bool.and_eq_true]
      by_cases h1 : B1 y = true
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : B2 y = true
        · exact Or.inl (Or.inr h2)
        · right
          -- Neither Branch 1 nor Branch 2 fired, while `L y = true`: hence `sel'(x, y) = A x`
          -- on every `x` with `|x| ≤ cM * (|y|+1)^dM`!
          have hagree : ∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
              sel' (pairWord x y) = A x := by
            intro x hx
            cases hQx : Q x with
            | true =>
                have hAx : A x = false := by simp [A, hQx]
                rw [hAx]
                cases hselx : sel' (pairWord x y) with
                | false => rfl
                | true =>
                    have hv := hX'val x y
                    simp only [hAx, hLy, hselx, ↓reduceIte] at hv
                    have hSx : S' (pairWord x y) = true := hv.symm
                    exact absurd (by simp [B1]; exact ⟨x, hx, hQx, hselx, hSx⟩) h1
            | false =>
                have hAx : A x = true := by simp [A, hQx]
                rw [hAx]
                cases hselx : sel' (pairWord x y) with
                | true => rfl
                | false =>
                    have hv := hX'val x y
                    simp only [hAx, hLy, hselx, Bool.false_eq_true, ↓reduceIte] at hv
                    have hTx : T' (pairWord x y) = false := hv.symm
                    exact absurd (by simp [B2]; exact ⟨x, hx, hAx, hselx, hTx⟩) h2
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [Agree1, decide_eq_true_eq]
            intro x hx
            rw [hagree x hx]
            cases A x <;> rfl
          · simp only [Agree2, decide_eq_true_eq]
            intro x hx
            rw [hagree x hx]
            simp only [A]
            cases Q x <;> rfl
          · simp only [SimL, decide_eq_true_eq]
            intro u₁ hu₁
            obtain ⟨u₂, hu₂, hQu⟩ := (hLspec y).mp hLy u₁ hu₁
            simp only [SimInner, decide_eq_true_eq, fstWord_pairWord]
            refine ⟨u₂, hu₂, ?_⟩
            rw [hagree (pairWord (pairWord y u₁) u₂) (hbound y u₁ u₂ hu₁ hu₂)]
            simp [A, hQu]
  cases h1 : L' y <;> cases h2 : L y <;> simp_all

/-- **HHH98 Easy–Hard Downward Collapse (`hhh98_easy_hard_downward_collapse`):**
For every `k ≥ 3`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}` (equivalently `DIFF_2(Σ_k^P) ⊆ P^{Σ_k^P[1]}`)
collapses the Polynomial Hierarchy strictly downward to `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`. -/
theorem hhh98_easy_hard_downward_collapse {k : Nat} (hk : 3 ≤ k)
    (heq : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 2 L) :
    (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L) := by
  have hsym : ∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L := by
    intro L
    constructor
    · intro hL
      exact hhh98_downward_translation_from_1_vs_2_queries hk heq
        ((inPiP_compl_iff k L).mpr hL)
    · exact hhh98_downward_translation_from_1_vs_2_queries hk heq
  have hph : ∀ L : Word → Bool, InPH L ↔ InSigmaP k L :=
    sigmaP_eq_piP_implies_ph_collapse (by omega) hsym
  have hq1 : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L := by
    intro L
    constructor
    · intro hL
      obtain ⟨sel, S, T, hsel, hS, hT, hspec⟩ := (inPSigmaKBounded1_iff_pPartition k L).mp hL
      have hTs : InSigmaP k T := (hsym T).mpr hT
      refine inSigmaP_of_eq
        (inSigmaP_or (inSigmaP_and (inP_subset_inSigmaP hsel) hS)
          (inSigmaP_and (inP_subset_inSigmaP (inP_not hsel)) hTs)) fun x => ?_
      rw [hspec x]
      cases sel x <;> simp
    · exact inSigmaP_subset_pSigmaKBounded1
  exact ⟨hsym, hph, hq1⟩

/-- **Flagship Corollary (`hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k`):**
For every `k ≥ 3`, adaptive `1`-vs-`2` query collapse `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` implies
`P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}` and therefore collapses `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`! -/
theorem hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k {k : Nat} (hk : 3 ≤ k)
    (heq : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) :
    (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L) := by
  have hpar : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 2 L := fun L =>
    ⟨inPSigmaKBounded1_subset_parallel2, fun h => (heq L).mpr (inPSigmaKParallel_subset_bounded h)⟩
  exact hhh98_easy_hard_downward_collapse hk hpar

/-! ## Section 4: Flagship Theorem 2 — General `DIFF_m(Σ_k^P)` & `m`-vs-`m+1` Parallel Downward Collapse -/

/-- Canonical little-endian natural-number value of a binary word. -/
def wordVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordVal bs

/-- `wordVal x < 2 ^ x.length`. -/
theorem wordVal_lt_two_pow : ∀ x : Word, wordVal x < 2 ^ x.length
  | [] => by simp [wordVal]
  | b :: bs => by
      have ih := wordVal_lt_two_pow bs
      simp only [wordVal, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `wordVal` is injective on words of equal length. -/
theorem wordVal_inj_of_length_eq : ∀ {x y : Word},
    x.length = y.length → wordVal x = wordVal y → x = y
  | [], [], _, _ => rfl
  | a :: xs, b :: ys, hlen, hval => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [wordVal] at hval
      have hab : a = b := by cases a <;> cases b <;> simp at hval ⊢ <;> omega
      subst hab
      have hsub : wordVal xs = wordVal ys := by cases a <;> simp at hval <;> omega
      rw [wordVal_inj_of_length_eq hlen hsub]

/-- Injective shortlex-like well-ordering key `wordKey x := 2^|x| + wordVal x`. -/
def wordKey (x : Word) : Nat := 2 ^ x.length + wordVal x

/-- `wordKey` is strictly injective across ALL binary words. -/
theorem wordKey_injective {x y : Word} (h : wordKey x = wordKey y) : x = y := by
  have hlen : x.length = y.length := by
    have hx := wordVal_lt_two_pow x
    have hy := wordVal_lt_two_pow y
    by_cases hlt : x.length < y.length
    · have hp : 2 ^ (x.length + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) hlt
      simp only [wordKey, Nat.pow_succ] at h hp; omega
    · by_cases hgt : y.length < x.length
      · have hp : 2 ^ (y.length + 1) ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hgt
        simp only [wordKey, Nat.pow_succ] at h hp; omega
      · omega
  simp only [wordKey, hlen, Nat.add_left_cancel_iff] at h
  exact wordVal_inj_of_length_eq hlen h

/-- Strict well-order on binary words induced by `wordKey`. -/
def wordLt (x y : Word) : Bool := decide (wordKey x < wordKey y)

/-- Equal-length characterization of `wordVal x < wordVal y`: there is a highest differing bit
position `i < |x|` where `x.drop (i + 1) = y.drop (i + 1)`, `x[i] = false`, and `y[i] = true`. -/
theorem wordVal_lt_iff_drop : ∀ {x y : Word}, x.length = y.length →
    (wordVal x < wordVal y ↔
      ∃ i : Nat, i < x.length ∧
        x.drop (i + 1) = y.drop (i + 1) ∧
        wordToBool (x.drop i) = false ∧
        wordToBool (y.drop i) = true)
  | [], [], _ => by simp [wordVal]
  | a :: xs, b :: ys, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ih := wordVal_lt_iff_drop hlen
      constructor
      · intro hlt
        simp only [wordVal] at hlt
        by_cases htail : wordVal xs < wordVal ys
        · obtain ⟨i, hi, hdrop, hxi, hyi⟩ := ih.mp htail
          exact ⟨i + 1, Nat.succ_lt_succ hi, hdrop, hxi, hyi⟩
        · have heq : wordVal xs = wordVal ys := by cases a <;> cases b <;> simp at hlt ⊢ <;> omega
          have hxs : xs = ys := wordVal_inj_of_length_eq hlen heq
          have ha : a = false := by cases a <;> cases b <;> simp [heq] at hlt ⊢ <;> omega
          have hb : b = true := by cases a <;> cases b <;> simp [heq] at hlt ⊢ <;> omega
          exact ⟨0, Nat.zero_lt_succ _, by simp [hxs], by simp [wordToBool, ha], by simp [wordToBool, hb]⟩
      · rintro ⟨i, hi, hdrop, hxi, hyi⟩
        cases i with
        | zero =>
            simp only [List.drop_succ_cons, List.drop_zero] at hdrop
            simp only [List.drop_zero, wordToBool, List.headD_cons] at hxi hyi
            simp [wordVal, hdrop, hxi, hyi]
        | succ j =>
            simp only [List.drop_succ_cons] at hdrop hxi hyi
            have htail : wordVal xs < wordVal ys :=
              ih.mpr ⟨j, Nat.lt_of_succ_lt_succ hi, hdrop, hxi, hyi⟩
            simp only [wordVal]
            cases a <;> cases b <;> simp <;> omega

/-- Exact length + highest-differing-bit characterization of `wordLt x y`. -/
theorem wordLt_iff (x y : Word) :
    wordLt x y = true ↔
      x.length < y.length ∨
      (x.length = y.length ∧
        ∃ i : Nat, i < x.length ∧
          x.drop (i + 1) = y.drop (i + 1) ∧
          wordToBool (x.drop i) = false ∧
          wordToBool (y.drop i) = true) := by
  rw [wordLt, decide_eq_true_eq, wordKey, wordKey]
  have hx := wordVal_lt_two_pow x
  have hy := wordVal_lt_two_pow y
  by_cases hlt : x.length < y.length
  · have hp : 2 ^ (x.length + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.pow_succ, Nat.mul_two] at hp
    constructor
    · intro _; exact Or.inl hlt
    · intro _; omega
  · by_cases heq : x.length = y.length
    · have hpow : 2 ^ x.length = 2 ^ y.length := congrArg (2 ^ ·) heq
      constructor
      · intro h
        have hv : wordVal x < wordVal y := by omega
        exact Or.inr ⟨heq, (wordVal_lt_iff_drop heq).mp hv⟩
      · rintro (hbad | ⟨_, hw⟩)
        · omega
        · have hv : wordVal x < wordVal y := (wordVal_lt_iff_drop heq).mpr hw
          omega
    · have hgt : y.length < x.length := by omega
      have hp : 2 ^ (y.length + 1) ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ, Nat.mul_two] at hp
      constructor
      · intro h; omega
      · rintro (h1 | ⟨h2, _⟩) <;> omega

/-- `wordLt` on paired words lies in `Σ_1^P` (via guessing the unary index `i`). -/
theorem wordLt_inSigmaP1 : InSigmaP 1 (fun z => wordLt (fstWord z) (sndWord z)) := by
  let pX : PolyWordProg := PolyWordProg.id.fstW.fstW
  let pY : PolyWordProg := PolyWordProg.id.fstW.sndW
  let pU : PolyWordProg := PolyWordProg.id.sndW
  let pU1 : PolyWordProg := pU.consBit false
  -- `V (pairWord z u)` checks either `|x| < |y|` or `|x| = |y| ∧ |u| < |x|` and highest differing bit at `|u|`.
  let ltLenP : Word → Bool := fun q => decide ((pX.run q).length + 1 ≤ (pY.run q).length)
  have hltLen : InP ltLenP :=
    inP_of_eq (inP_leLen (pX.consBit false) pY) fun q => by
      dsimp only [ltLenP]
      exact decide_eq_decide.mpr (by simp [PolyWordProg.run_consBit])
  let eqLenP : Word → Bool := fun q => decide ((pX.run q).length = (pY.run q).length)
  have heqLen : InP eqLenP := inP_sameLen pX pY
  let uLtP : Word → Bool := fun q => decide ((pU.run q).length + 1 ≤ (pX.run q).length)
  have huLt : InP uLtP :=
    inP_of_eq (inP_leLen pU1 pX) fun q => by
      dsimp only [uLtP, pU1]
      exact decide_eq_decide.mpr (by simp [PolyWordProg.run_consBit])
  let dropEqP : Word → Bool := fun q =>
    decide ((pX.run q).drop ((pU.run q).length + 1) = (pY.run q).drop ((pU.run q).length + 1))
  have hdropEq : InP dropEqP :=
    inP_of_eq (inP_eqWord (pU1.dropLen pX) (pU1.dropLen pY)) fun q => by
      dsimp only [dropEqP, pU1]
      exact decide_eq_decide.mpr (by simp [PolyWordProg.run_dropLen, PolyWordProg.run_consBit])
  let bitXP : Word → Bool := fun q => !wordToBool ((pX.run q).drop (pU.run q).length)
  have hbitX : InP bitXP :=
    inP_not ⟨(pU.dropLen pX).headBit, fun _ => rfl⟩
  let bitYP : Word → Bool := fun q => wordToBool ((pY.run q).drop (pU.run q).length)
  have hbitY : InP bitYP := ⟨(pU.dropLen pY).headBit, fun _ => rfl⟩
  let V : Word → Bool := fun q =>
    ltLenP q || (eqLenP q && uLtP q && dropEqP q && bitXP q && bitYP q)
  have hV : InP V :=
    inP_or hltLen (inP_and (inP_and (inP_and (inP_and heqLen huLt) hdropEq) hbitX) hbitY)
  refine inSigmaP_succ_of_exists_piP (c := 1) (d := 1) (inP_subset_inPiP hV) fun z => ?_
  rw [wordLt_iff]
  simp only [V, ltLenP, eqLenP, uLtP, dropEqP, bitXP, bitYP, pX, pY, pU,
    PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
    fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro (hlt | ⟨heq, i, hi, hdrop, hxi, hyi⟩)
    · exact ⟨[], by simp, Or.inl (by omega)⟩
    · refine ⟨List.replicate i false, ?_, Or.inr ?_⟩
      · have := fstWord_length_le z; simp; omega
      · refine ⟨⟨⟨⟨heq, by simp; omega⟩, by simp [hdrop]⟩, by simp [hxi]⟩, by simp [hyi]⟩
  · rintro ⟨u, _, hlt | ⟨⟨⟨⟨heq, hu⟩, hdrop⟩, hxi⟩, hyi⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨heq, u.length, by omega, hdrop, hxi, hyi⟩

/-- `wordLt` on paired words also lies in `Π_1^P` (by totality: `¬wordLt x y ↔ x = y ∨ wordLt y x`). -/
theorem wordLt_inPiP1 : InPiP 1 (fun z => wordLt (fstWord z) (sndWord z)) := by
  have hnot : ∀ z : Word,
      (!wordLt (fstWord z) (sndWord z)) =
        (decide (fstWord z = sndWord z) || wordLt (sndWord z) (fstWord z)) := by
    intro z
    simp only [wordLt]
    cases h1 : decide (wordKey (fstWord z) < wordKey (sndWord z)) with
    | true =>
        simp only [decide_eq_true_eq] at h1
        have hne : fstWord z ≠ sndWord z := fun h => by rw [h] at h1; exact Nat.lt_irrefl _ h1
        have h2 : ¬(wordKey (sndWord z) < wordKey (fstWord z)) := by omega
        simp [hne, h2]
    | false =>
        simp only [decide_eq_false_iff_not] at h1
        by_cases heq : wordKey (fstWord z) = wordKey (sndWord z)
        · simp [wordKey_injective heq]
        · have hgt : wordKey (sndWord z) < wordKey (fstWord z) := by omega
          simp [hgt]
  refine inSigmaP_of_eq
    (inSigmaP_or (inP_subset_inSigmaP (inP_eqWord PolyWordProg.id.fstW PolyWordProg.id.sndW))
      (inSigmaP_of_polyReduces wordLt_inSigmaP1
        ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩))
    fun z => by
      simp only [PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_pairW,
        PolyWordProg.run_id, fstWord_pairWord, sndWord_pairWord]
      exact (hnot z).symm

/-- Well-ordering principle on binary words: any nonempty predicate `P : Word → Prop` has a unique
`wordKey`-minimum element. -/
theorem exists_unique_min_word {P : Word → Prop} (hex : ∃ x : Word, P x) :
    ∃ x : Word, P x ∧ (∀ x' : Word, wordLt x' x = true → ¬P x') ∧
      (∀ y : Word, P y → (∀ x' : Word, wordLt x' y = true → ¬P x') → y = x) := by
  have hwf : ∀ n : Nat, (∃ x : Word, P x ∧ wordKey x = n) →
      ∃ x : Word, P x ∧ ∀ x' : Word, wordLt x' x = true → ¬P x' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        rintro ⟨x, hxP, hxK⟩
        by_cases hlt : ∃ x' : Word, wordLt x' x = true ∧ P x'
        · rcases hlt with ⟨x', hlt', hx'P⟩
          simp only [wordLt, decide_eq_true_eq] at hlt'
          exact ih (wordKey x') (by rw [← hxK]; exact hlt') ⟨x', hx'P, rfl⟩
        · exact ⟨x, hxP, fun x' hlt' hx'P => hlt ⟨x', hlt', hx'P⟩⟩
  rcases hex with ⟨x0, hx0⟩
  obtain ⟨xMin, hxP, hmin⟩ := hwf (wordKey x0) ⟨x0, hx0, rfl⟩
  refine ⟨xMin, hxP, hmin, fun y hyP hyMin => ?_⟩
  by_cases h1 : wordKey y < wordKey xMin
  · exact absurd hyP (hmin y (by simp [wordLt, h1]))
  · by_cases h2 : wordKey xMin < wordKey y
    · exact absurd hxP (hyMin xMin (by simp [wordLt, h2]))
    · exact wordKey_injective (by omega)

/-- Commutation of `diffChain` with an existential quantifier over a UNIQUE witness `U y x`:
if `U y` holds for a unique `x*`, then `diffChain Ls (pairWord x* y)` equals
`diffChain (Ls.map fun D y => ∃ x, U y x ∧ D (pairWord x y)) y`! -/
theorem diffChain_exists_unique {U : Word → Word → Prop}
    {y xStar : Word} (hUx : U y xStar) (huniq : ∀ x : Word, U y x → x = xStar)
    (Ls : List (Word → Bool)) :
    diffChain (Ls.map fun D w =>
      open Classical in decide (∃ x : Word, U w x ∧ D (pairWord x w) = true)) y =
    diffChain Ls (pairWord xStar y) := by
  induction Ls with
  | nil => rfl
  | cons D tl ih =>
      simp only [List.map_cons, diffChain, ih]
      have hhead : (open Classical in decide (∃ x : Word, U y x ∧ D (pairWord x y) = true)) =
          D (pairWord xStar y) := by
        cases hD : D (pairWord xStar y) with
        | true =>
            simp only [decide_eq_true_eq]
            exact ⟨xStar, hUx, hD⟩
        | false =>
            simp only [decide_eq_false_iff_not]
            rintro ⟨x, hUx', hDx⟩
            rw [huniq x hUx'] at hDx
            simp [hD] at hDx
      rw [hhead]

/-- When `U y` has NO witness `x`, the gated `diffChain` evaluates to `false`. -/
theorem diffChain_exists_none {U : Word → Word → Prop} {y : Word}
    (hnone : ∀ x : Word, ¬U y x) (Ls : List (Word → Bool)) :
    diffChain (Ls.map fun D w =>
      open Classical in decide (∃ x : Word, U w x ∧ D (pairWord x w) = true)) y = false := by
  cases Ls with
  | nil => rfl
  | cons D tl =>
      simp only [List.map_cons, diffChain]
      have hhead : (open Classical in decide (∃ x : Word, U y x ∧ D (pairWord x y) = true)) = false := by
        simp only [decide_eq_false_iff_not]
        rintro ⟨x, hUx, _⟩
        exact hnone x hUx
      simp [hhead]

/-- Disjoint union of two `diffChain`s of equal length whose components are pairwise disjoint
(`∀ i, ¬(A_i x ∧ B_i x)`) equals the OR of the two `diffChain`s. -/
theorem diffChain_zip_or_of_disjoint :
    ∀ (As Bs : List (Word → Bool)) (x : Word),
      As.length = Bs.length →
      ((∀ A ∈ As, A x = false) ∨ (∀ B ∈ Bs, B x = false)) →
      diffChain (List.zipWith (fun A B w => A w || B w) As Bs) x =
        (diffChain As x || diffChain Bs x)
  | [], [], _, _, _ => rfl
  | A :: As, B :: Bs, x, hlen, hdisj => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, diffChain]
      rcases hdisj with hA0 | hB0
      · have hAx : A x = false := hA0 A (List.mem_cons_self ..)
        have htl := diffChain_zip_or_of_disjoint As Bs x hlen
          (Or.inl fun C hC => hA0 C (List.mem_cons_of_mem _ hC))
        rw [htl, hAx]
        have hAsFalse : diffChain As x = false := by
          cases As with
          | nil => rfl
          | cons C _ => simp [diffChain, hA0 C (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
        simp [hAsFalse]
      · have hBx : B x = false := hB0 B (List.mem_cons_self ..)
        have htl := diffChain_zip_or_of_disjoint As Bs x hlen
          (Or.inr fun C hC => hB0 C (List.mem_cons_of_mem _ hC))
        rw [htl, hBx]
        have hBsFalse : diffChain Bs x = false := by
          cases Bs with
          | nil => rfl
          | cons C _ => simp [diffChain, hB0 C (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
        simp [hBsFalse]

/-- **Boolean Hierarchy Collapse from Symmetry (`diff_hier_sym_implies_bh_collapse`):**
For every `k : Nat` and `m ≥ 1`, if `DIFF_m(Σ_k^P) = co-DIFF_m(Σ_k^P)`, then EVERY level `r` of
the Boolean difference hierarchy `DIFF_r(Σ_k^P)` and EVERY bounded parallel query class
`P^{Σ_k^P[r]}_{||}` collapses into `DIFF_m(Σ_k^P)`! -/
theorem diff_hier_sym_implies_bh_collapse {k m : Nat} (_hm : 1 ≤ m)
    (hsym : ∀ L : Word → Bool, InDiffHier k m L ↔ InCoDiffHier k m L) :
    (∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k m L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InPSigmaKParallel k r L → InDiffHier k m L) := by
  have hdiff_step : ∀ {L : Word → Bool}, InDiffHier k (m + 1) L → InDiffHier k m L := by
    intro L hL
    rcases hL with ⟨Ls, hlen, hmem, hspec⟩
    cases Ls with
    | nil => simp at hlen
    | cons A tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        -- `L x = A x && !diffChain tl x`, where `B x := diffChain tl x ∈ DIFF_m(Σ_k^P)`.
        -- By `hsym`, `!B ∈ DIFF_m(Σ_k^P)`! Write `!B = diffChain Rs` with `Rs.length = m`.
        -- Then `L x = A x && diffChain Rs x = diffChain (Rs.map (fun R x => A x && R x)) x`!
        let B : Word → Bool := diffChain tl
        have hB : InDiffHier k m B :=
          ⟨tl, hlen, fun C hC => hmem C (List.mem_cons_of_mem _ hC), fun _ => rfl⟩
        have hnotB : InDiffHier k m (fun x => !B x) := (hsym B).mp hB
        rcases hnotB with ⟨Rs, hRlen, hRmem, hRspec⟩
        have hA : InSigmaP k A := hmem A (List.mem_cons_self ..)
        refine ⟨Rs.map (fun R x => A x && R x), by simp [hRlen], ?_, fun x => ?_⟩
        · intro C hC
          rw [List.mem_map] at hC
          rcases hC with ⟨R, hR, rfl⟩
          exact inSigmaP_and hA (hRmem R hR)
        · rw [diffChain_map_and, ← hRspec x, hspec x]
          rfl
  have hdiff_all : ∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k m L := by
    intro r
    induction r with
    | zero => intro L hL; exact inDiffHier_mono (Nat.zero_le m) hL
    | succ r ih =>
        intro L hL
        by_cases hr : r + 1 ≤ m
        · exact inDiffHier_mono hr hL
        · -- `L = A && !B` with `B ∈ DIFF_r ⊆ DIFF_m` by IH, hence `L ∈ DIFF_{m+1} ⊆ DIFF_m`!
          rcases hL with ⟨Ls, hlen, hmem, hspec⟩
          cases Ls with
          | nil => simp at hlen
          | cons A tl =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hB : InDiffHier k m (diffChain tl) :=
                ih (diffChain tl) ⟨tl, hlen, fun C hC => hmem C (List.mem_cons_of_mem _ hC), fun _ => rfl⟩
              rcases hB with ⟨Ms, hMlen, hMmem, hMspec⟩
              refine hdiff_step ⟨A :: Ms, by simp [hMlen], ?_, fun x => ?_⟩
              · intro C hC
                simp only [List.mem_cons] at hC
                rcases hC with rfl | h1
                · exact hmem C (List.mem_cons_self ..)
                · exact hMmem C h1
              · rw [hspec x]
                simp only [diffChain]
                rw [hMspec x]
  refine ⟨hdiff_all, fun r L hL => ?_⟩
  cases r with
  | zero =>
      have h1 : InPSigmaKParallel k 1 L := inPSigmaKParallel_mono (Nat.zero_le 1) hL
      exact hdiff_all 2 L (inPSigmaKParallel_subset_diffHier_succ (Nat.le_refl 1) h1).1
  | succ r =>
      exact hdiff_all (r + 2) L (inPSigmaKParallel_subset_diffHier_succ (Nat.succ_le_succ (Nat.zero_le r)) hL).1

/-- Helper: decomposing a list of `m` `Σ_k^P` languages (`k ≥ 3`) into a single tagged `Π_{k-2}^P`
oracle `Q` plus uniform polynomial bounds `c₁, d₁, c₂, d₂, cM, dM` so that for every index `i < m`,
`!(Ls[i] y) ↔ ∀ u₁ (|u₁| ≤ c₁(|y|+1)^d₁), ∃ u₂ (|u₂| ≤ c₂(|pairWord y u₁|+1)^d₂),
  Q (pairWord (List.replicate i false) (pairWord (pairWord y u₁) u₂))`! -/
private theorem list_sigmaP_two_level_decomp {k : Nat} (hk : 3 ≤ k)
    (Ls : List (Word → Bool)) (hLs : ∀ A ∈ Ls, InSigmaP k A) :
    ∃ (Q : Word → Bool) (c₁ d₁ c₂ d₂ cM dM : Nat),
      InPiP (k - 2) Q ∧
      (∀ (i : Nat) (y u₁ u₂ : Word), i < Ls.length →
        u₁.length ≤ c₁ * (y.length + 1) ^ d₁ →
        u₂.length ≤ c₂ * ((pairWord y u₁).length + 1) ^ d₂ →
        (pairWord (List.replicate i false) (pairWord (pairWord y u₁) u₂)).length ≤
          cM * (y.length + 1) ^ dM) ∧
      (∀ (i : Nat) (hi : i < Ls.length) (y : Word),
        (!Ls[i] y) = true ↔
          ∀ u₁ : Word, u₁.length ≤ c₁ * (y.length + 1) ^ d₁ →
            ∃ u₂ : Word, u₂.length ≤ c₂ * ((pairWord y u₁).length + 1) ^ d₂ ∧
              Q (pairWord (List.replicate i false) (pairWord (pairWord y u₁) u₂)) = true) := by
  -- Use `taggedUnionList Ls ∈ Σ_k^P`, so `L_all z := !taggedUnionList Ls z ∈ Π_k^P`!
  let U : Word → Bool := taggedUnionList Ls
  have hU : InSigmaP k U := inSigmaP_taggedUnionList Ls hLs
  have hUpi : InPiP k (fun z => !U z) := (inPiP_compl_iff k U).mpr hU
  obtain ⟨Q0, c₁', d₁', c₂', d₂', cM', dM', hQ0, hbound0, hspec0⟩ := piP_two_level_decomp hk hUpi
  -- Wrap `Q` to re-associate `pairWord tag (pairWord (pairWord y u₁) u₂)` ->
  -- `pairWord (pairWord (pairWord tag y) u₁) u₂`!
  let pTag : PolyWordProg := PolyWordProg.id.fstW
  let pY : PolyWordProg := PolyWordProg.id.sndW.fstW.fstW
  let pU1 : PolyWordProg := PolyWordProg.id.sndW.fstW.sndW
  let pU2 : PolyWordProg := PolyWordProg.id.sndW.sndW
  let reassoc : PolyWordProg := ((pTag.pairW pY).pairW pU1).pairW pU2
  let Q : Word → Bool := fun z => Q0 (reassoc.run z)
  have hQ : InPiP (k - 2) Q := inPiP_of_polyReduces hQ0 ⟨reassoc, fun _ => rfl⟩
  -- For `i < Ls.length`, `|(pairWord (replicate i false) y)| = 2*i + |y| + 2 ≤ (2*Ls.length + 3) * (|y|+1)`.
  let K := 2 * Ls.length + 3
  let c₁ := c₁' * K ^ d₁'
  let d₁ := d₁'
  -- Bound `|(pairWord (pairWord tag y) u₁)| + 1 ≤ (4*Ls.length + 5) * (|(pairWord y u₁)| + 1)`.
  let K2 := 4 * Ls.length + 5
  let c₂ := c₂' * K2 ^ d₂'
  let d₂ := d₂'
  -- Adjust `Q` with explicit original-length checks so any valid `(u₁, u₂)` matches `hspec0`!
  -- Specifically, `u₁` satisfies `|u₁| ≤ c₁' * (|pairWord tag y| + 1)^d₁'` iff `chk1` holds,
  -- and `u₂` satisfies `|u₂| ≤ c₂' * (|pairWord (pairWord tag y) u₁| + 1)^d₂'` iff `chk2` holds.
  -- Formula: `∀ u₁ ≤ c₁(|y|+1)^d₁, ∃ u₂ ≤ c₂(|pairWord y u₁|+1)^d₂, (!chk1 || (chk2 && Q0 ...))`!
  let chk1 : Word → Bool := fun z =>
    decide ((pU1.run z).length ≤ c₁' * ((pairWord (pTag.run z) (pY.run z)).length + 1) ^ d₁')
  have hchk1 : InP chk1 :=
    inP_of_eq (inP_leLen pU1 ((PolyWordProg.polyPad c₁' d₁').comp (pTag.pairW pY))) fun z => by
      simp [chk1]
  let chk2 : Word → Bool := fun z =>
    decide ((pU2.run z).length ≤ c₂' * ((pairWord (pairWord (pTag.run z) (pY.run z)) (pU1.run z)).length + 1) ^ d₂')
  have hchk2 : InP chk2 :=
    inP_of_eq (inP_leLen pU2 ((PolyWordProg.polyPad c₂' d₂').comp ((pTag.pairW pY).pairW pU1))) fun z => by
      simp [chk2]
  let Q' : Word → Bool := fun z => !chk1 z || (chk2 z && Q z)
  have hQ' : InPiP (k - 2) Q' :=
    inPiP_or (inP_subset_inPiP (inP_not hchk1)) (inPiP_and (inP_subset_inPiP hchk2) hQ)
  -- Compute uniform polynomial bound `cM, dM` on `|pairWord (replicate i false) (pairWord (pairWord y u₁) u₂)|`.
  let cU := 2 + c₁ + 3
  let dU := max d₁ 1
  let cV := c₂ * cU ^ d₂
  let dV := dU * d₂
  let cInner := 2 * cU + cV + 2
  let dM := max dU dV
  let cM := 2 * Ls.length + cInner + 2
  refine ⟨Q', c₁, d₁, c₂, d₂, cM, dM, hQ', ?_, ?_⟩
  · intro i y u₁ u₂ hi hu₁ hu₂
    have hN : 1 ≤ y.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h1 : 1 ≤ (y.length + 1) ^ dM := Nat.one_le_pow dM _ hN
    have hinner : (pairWord (pairWord y u₁) u₂).length ≤ cInner * (y.length + 1) ^ dM :=
      pairWord_nested_poly_bound y u₁ u₂ hu₁ hu₂
    have h2L : 2 * Ls.length ≤ (2 * Ls.length) * (y.length + 1) ^ dM :=
      Nat.le_mul_of_pos_right _ h1
    have hmul : cM * (y.length + 1) ^ dM =
        (2 * Ls.length) * (y.length + 1) ^ dM + cInner * (y.length + 1) ^ dM +
        2 * (y.length + 1) ^ dM := by
      simp only [cM, Nat.add_mul]
    rw [pairWord_length, List.length_replicate, hmul]
    omega
  · intro i hi y
    let tag := List.replicate i false
    have hUval : U (pairWord tag y) = Ls[i] y := by
      simp only [U, taggedUnionList, fstWord_pairWord, sndWord_pairWord, tag, List.length_replicate]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    have hs := hspec0 (pairWord tag y)
    rw [hUval] at hs
    rw [hs]
    have htag_len : (pairWord tag y).length + 1 ≤ K * (y.length + 1) := by
      have hL : Ls.length ≤ Ls.length * (y.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmul : K * (y.length + 1) = 2 * (Ls.length * (y.length + 1)) + 3 * (y.length + 1) := by
        simp only [K, Nat.add_mul, Nat.mul_assoc]
      rw [pairWord_length, List.length_replicate, hmul]
      omega
    have hbound1 : c₁' * ((pairWord tag y).length + 1) ^ d₁' ≤ c₁ * (y.length + 1) ^ d₁ := by
      have hpow := Nat.pow_le_pow_left htag_len d₁'
      rw [Nat.mul_pow] at hpow
      calc
        c₁' * ((pairWord tag y).length + 1) ^ d₁'
            ≤ c₁' * (K ^ d₁' * (y.length + 1) ^ d₁') := Nat.mul_le_mul_left c₁' hpow
        _ = c₁ * (y.length + 1) ^ d₁ := by rw [Nat.mul_assoc]
    have hbound2 : ∀ u₁ : Word,
        c₂' * ((pairWord (pairWord tag y) u₁).length + 1) ^ d₂' ≤
          c₂ * ((pairWord y u₁).length + 1) ^ d₂ := by
      intro u₁
      have hstep : (pairWord (pairWord tag y) u₁).length + 1 ≤ K2 * ((pairWord y u₁).length + 1) := by
        have hL : Ls.length ≤ Ls.length * ((pairWord y u₁).length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hmul : K2 * ((pairWord y u₁).length + 1) =
            4 * (Ls.length * ((pairWord y u₁).length + 1)) + 5 * ((pairWord y u₁).length + 1) := by
          simp only [K2, Nat.add_mul, Nat.mul_assoc]
        have hlen1 : (pairWord (pairWord tag y) u₁).length =
            2 * (2 * i + y.length + 2) + u₁.length + 2 := by
          simp [pairWord_length, tag]
        have hlen2 : (pairWord y u₁).length = 2 * y.length + u₁.length + 2 := pairWord_length y u₁
        omega
      have hpow := Nat.pow_le_pow_left hstep d₂'
      rw [Nat.mul_pow] at hpow
      calc
        c₂' * ((pairWord (pairWord tag y) u₁).length + 1) ^ d₂'
            ≤ c₂' * (K2 ^ d₂' * ((pairWord y u₁).length + 1) ^ d₂') := Nat.mul_le_mul_left c₂' hpow
        _ = c₂ * ((pairWord y u₁).length + 1) ^ d₂ := by rw [Nat.mul_assoc]
    constructor
    · intro hall u₁ hu₁
      by_cases h1 : u₁.length ≤ c₁' * ((pairWord tag y).length + 1) ^ d₁'
      · obtain ⟨u₂, hu₂, hQ0u⟩ := hall u₁ h1
        refine ⟨u₂, Nat.le_trans hu₂ (hbound2 u₁), ?_⟩
        simp only [Q', chk1, chk2, Q, reassoc, pTag, pY, pU1, pU2,
          PolyWordProg.run_pairW, PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
          fstWord_pairWord, sndWord_pairWord]
        have hd1 : decide (u₁.length ≤ c₁' * ((pairWord (List.replicate i false) y).length + 1) ^ d₁') = true :=
          decide_eq_true h1
        have hd2 : decide (u₂.length ≤
            c₂' * ((pairWord (pairWord (List.replicate i false) y) u₁).length + 1) ^ d₂') = true :=
          decide_eq_true hu₂
        rw [hd1, hd2, hQ0u]
        rfl
      · refine ⟨[], Nat.zero_le _, ?_⟩
        simp only [Q', chk1, pTag, pY, pU1,
          PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
          fstWord_pairWord, sndWord_pairWord]
        have hd1 : decide (u₁.length ≤ c₁' * ((pairWord (List.replicate i false) y).length + 1) ^ d₁') = false :=
          decide_eq_false h1
        rw [hd1]
        rfl
    · intro hall u₁ hu₁
      obtain ⟨u₂, _, hQ'u⟩ := hall u₁ (Nat.le_trans hu₁ hbound1)
      simp only [Q', chk1, chk2, Q, reassoc, pTag, pY, pU1, pU2,
        PolyWordProg.run_pairW, PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
        fstWord_pairWord, sndWord_pairWord] at hQ'u
      have hd1 : decide (u₁.length ≤ c₁' * ((pairWord tag y).length + 1) ^ d₁') = true :=
        decide_eq_true hu₁
      simp only [tag] at hd1
      rw [hd1] at hQ'u
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hQ'u
      exact ⟨u₂, hQ'u.1, hQ'u.2⟩

/-- Helper predicate: `x` is a bounded mismatch between `A := !Q` and `sel (pairWord x y)`. -/
private def hhhMismatch (Q sel : Word → Bool) (cM dM : Nat) (y x : Word) : Prop :=
  x.length ≤ cM * (y.length + 1) ^ dM ∧ (!Q x) ≠ sel (pairWord x y)

/-- Helper predicate: `x` is the `wordKey`-minimal mismatch for `y`. -/
private def hhhMinMismatch (Q sel : Word → Bool) (cM dM : Nat) (y x : Word) : Prop :=
  hhhMismatch Q sel cM dM y x ∧
  ∀ x' : Word, x'.length ≤ cM * (y.length + 1) ^ dM →
    wordLt x' x = true → (!Q x') = sel (pairWord x' y)

-- Boolean indicator of `hhhMinMismatch Q sel cM dM (sndWord z) (fstWord z)`.
private noncomputable def hhhMinMismatchB (Q sel : Word → Bool) (cM dM : Nat) (z : Word) : Bool :=
  open Classical in decide (hhhMinMismatch Q sel cM dM (sndWord z) (fstWord z))

/-- Helper: `NoPrev1` universal check for `hhhMinMismatch` lies in `InSigmaP k` when `k ≥ 3`. -/
private theorem hhhNoPrev1_inSigmaP {k : Nat} (hk : 3 ≤ k) {Q sel : Word → Bool}
    (hQ : InPiP (k - 2) Q) (hsel : InP sel) (cM dM : Nat) :
    InSigmaP k (fun z => open Classical in
      decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || !sel (pairWord x' (sndWord z)) || !Q x') = true)) := by
  have hpi : InPiP (k - 1) (fun z => open Classical in
      decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || !sel (pairWord x' (sndWord z)) || !Q x') = true)) := by
    have hsucc : k - 1 = (k - 2) + 1 := by omega
    rw [hsucc]
    let pZ : PolyWordProg := PolyWordProg.id.fstW
    let pX' : PolyWordProg := PolyWordProg.id.sndW
    let inner : Word → Bool := fun q =>
      !decide ((pX'.run q).length ≤ cM * ((pZ.sndW.run q).length + 1) ^ dM) ||
      (!wordLt (pX'.run q) (pZ.fstW.run q) ||
       !sel (pairWord (pX'.run q) (pZ.sndW.run q)) || !Q (pX'.run q))
    have hnotLtS : InSigmaP (k - 2) (fun q => !wordLt (pX'.run q) (pZ.fstW.run q)) :=
      inSigmaP_mono (by omega)
        (inSigmaP_of_polyReduces wordLt_inPiP1 ⟨pX'.pairW pZ.fstW, fun q => by simp⟩)
    have hinner : InSigmaP (k - 2) inner :=
      inSigmaP_or
        (inP_subset_inSigmaP (inP_not (inP_of_eq
          (inP_leLen pX' ((PolyWordProg.polyPad cM dM).comp pZ.sndW)) fun q => by
            exact decide_eq_decide.mpr (by simp))))
        (inSigmaP_or
          (inSigmaP_or hnotLtS
            (inP_subset_inSigmaP (inP_not (inP_of_polyReduces hsel
              ⟨pX'.pairW pZ.sndW, fun _ => rfl⟩))))
          (inSigmaP_of_polyReduces hQ ⟨pX', fun _ => rfl⟩))
    refine inPiP_succ_of_forall_sigmaP (c := cM) (d := dM) hinner fun z => ?_
    simp only [decide_eq_true_eq, inner, pZ, pX',
      PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
      fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hall x' hx'
      by_cases hle : x'.length ≤ cM * ((sndWord z).length + 1) ^ dM
      · exact Or.inr (by simpa [Bool.or_eq_true] using hall x' hle)
      · exact Or.inl hle
    · intro hall x' hx'
      have hlenz : x'.length ≤ cM * (z.length + 1) ^ dM :=
        Nat.le_trans hx' (Nat.mul_le_mul_left cM
          (Nat.pow_le_pow_left (Nat.succ_le_succ (sndWord_length_le z)) dM))
      rcases hall x' hlenz with hbad | hok
      · exact absurd hx' hbad
      · simpa [Bool.or_eq_true] using hok
  exact inPiP_subset_inSigmaP_of_lt (by omega) hpi

/-- Helper: `NoPrev2` universal check for `hhhMinMismatch` lies in `InSigmaP k` when `k ≥ 3`. -/
private theorem hhhNoPrev2_inSigmaP {k : Nat} (hk : 3 ≤ k) {Q sel : Word → Bool}
    (hQ : InPiP (k - 2) Q) (hsel : InP sel) (cM dM : Nat) :
    InSigmaP k (fun z => open Classical in
      decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || sel (pairWord x' (sndWord z)) || Q x') = true)) := by
  have hpi : InPiP (k - 2) (fun z => open Classical in
      decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || sel (pairWord x' (sndWord z)) || Q x') = true)) := by
    let pZ : PolyWordProg := PolyWordProg.id.fstW
    let pX' : PolyWordProg := PolyWordProg.id.sndW
    let inner : Word → Bool := fun q =>
      !decide ((pX'.run q).length ≤ cM * ((pZ.sndW.run q).length + 1) ^ dM) ||
      (!wordLt (pX'.run q) (pZ.fstW.run q) ||
       sel (pairWord (pX'.run q) (pZ.sndW.run q)) || Q (pX'.run q))
    have hnotLtP : InPiP (k - 2) (fun q => !wordLt (pX'.run q) (pZ.fstW.run q)) :=
      inPiP_mono (by omega)
        ((inPiP_compl_iff 1 _).mpr
          (inSigmaP_of_polyReduces wordLt_inSigmaP1 ⟨pX'.pairW pZ.fstW, fun q => by simp⟩))
    have hinner : InPiP (k - 2) inner :=
      inPiP_or
        (inP_subset_inPiP (inP_not (inP_of_eq
          (inP_leLen pX' ((PolyWordProg.polyPad cM dM).comp pZ.sndW)) fun q => by
            exact decide_eq_decide.mpr (by simp))))
        (inPiP_or
          (inPiP_or hnotLtP
            (inP_subset_inPiP (inP_of_polyReduces hsel
              ⟨pX'.pairW pZ.sndW, fun _ => rfl⟩)))
          (inPiP_of_polyReduces hQ ⟨pX', fun _ => rfl⟩))
    refine inPiP_forall_poly (c := cM) (d := dM) (by omega) hinner fun z => ?_
    simp only [decide_eq_true_eq, inner, pZ, pX',
      PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
      fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hall x' hx'
      by_cases hle : x'.length ≤ cM * ((sndWord z).length + 1) ^ dM
      · exact Or.inr (by simpa [Bool.or_eq_true] using hall x' hle)
      · exact Or.inl hle
    · intro hall x' hx'
      have hlenz : x'.length ≤ cM * (z.length + 1) ^ dM :=
        Nat.le_trans hx' (Nat.mul_le_mul_left cM
          (Nat.pow_le_pow_left (Nat.succ_le_succ (sndWord_length_le z)) dM))
      rcases hall x' hlenz with hbad | hok
      · exact absurd hx' hbad
      · simpa [Bool.or_eq_true] using hok
  exact inPiP_subset_inSigmaP_of_lt (by omega) hpi

/-- Helper: `hhhMinMismatchB Q sel cM dM` belongs to `InSigmaP k` whenever `k ≥ 3`. -/
private theorem hhhMinMismatchB_inSigmaP {k : Nat} (hk : 3 ≤ k) {Q sel : Word → Bool}
    (hQ : InPiP (k - 2) Q) (hsel : InP sel) (cM dM : Nat) :
    InSigmaP k (hhhMinMismatchB Q sel cM dM) := by
  let pX : PolyWordProg := PolyWordProg.id.fstW
  let pY : PolyWordProg := PolyWordProg.id.sndW
  let lenOk : Word → Bool := fun z => decide ((pX.run z).length ≤ cM * ((pY.run z).length + 1) ^ dM)
  have hlenOk : InP lenOk :=
    inP_of_eq (inP_leLen pX ((PolyWordProg.polyPad cM dM).comp pY)) fun z => by
      dsimp only [lenOk]
      exact decide_eq_decide.mpr (by simp)
  have hselPair : InP (fun z => sel (pairWord (fstWord z) (sndWord z))) :=
    inP_of_polyReduces hsel ⟨pX.pairW pY, fun _ => rfl⟩
  let neqSel : Word → Bool := fun z =>
    (!Q (fstWord z) && !sel (pairWord (fstWord z) (sndWord z))) ||
    (Q (fstWord z) && sel (pairWord (fstWord z) (sndWord z)))
  have hneqSel : InSigmaP k neqSel :=
    inSigmaP_or
      (inSigmaP_and (inSigmaP_of_polyReduces (inSigmaP_mono (by omega) hQ) ⟨pX, fun _ => rfl⟩)
        (inP_subset_inSigmaP (inP_not hselPair)))
      (inSigmaP_and
        (inSigmaP_of_polyReduces (inPiP_subset_inSigmaP_of_lt (by omega) hQ) ⟨pX, fun _ => rfl⟩)
        (inP_subset_inSigmaP hselPair))
  have hNoPrev1 := hhhNoPrev1_inSigmaP hk hQ hsel cM dM
  have hNoPrev2 := hhhNoPrev2_inSigmaP hk hQ hsel cM dM
  refine inSigmaP_of_eq
    (inSigmaP_and (inSigmaP_and (inP_subset_inSigmaP hlenOk) hneqSel)
      (inSigmaP_and hNoPrev1 hNoPrev2)) fun z => ?_
  have hiff :
      ((lenOk z && neqSel z) &&
        ((open Classical in decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
          (!wordLt x' (fstWord z) || !sel (pairWord x' (sndWord z)) || !Q x') = true)) &&
         (open Classical in decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
          (!wordLt x' (fstWord z) || sel (pairWord x' (sndWord z)) || Q x') = true)))) = true ↔
      hhhMinMismatchB Q sel cM dM z = true := by
    have hrhs : hhhMinMismatchB Q sel cM dM z = true ↔
        hhhMinMismatch Q sel cM dM (sndWord z) (fstWord z) := by
      dsimp only [hhhMinMismatchB]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [hrhs]
    simp only [Bool.and_eq_true, lenOk, neqSel, hhhMinMismatch, hhhMismatch,
      pX, pY, PolyWordProg.run_fstW, PolyWordProg.run_sndW, PolyWordProg.run_id,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨hlen, hneq⟩, ⟨hn1, hn2⟩⟩
      refine ⟨⟨of_decide_eq_true hlen, ?_⟩, fun x' hx' hlt => ?_⟩
      · rcases hneq with ⟨hQ0, hs0⟩ | ⟨hQ1, hs1⟩
        · rw [hQ0, hs0]; decide
        · rw [hQ1, hs1]; decide
      · have h1 := hn1 x' hx'
        have h2 := hn2 x' hx'
        rw [hlt] at h1 h2
        cases hsel' : sel (pairWord x' (sndWord z)) with
        | true =>
            rw [hsel'] at h1
            have hQf : Q x' = false := by simp at h1; exact h1
            simp [hQf]
        | false =>
            rw [hsel'] at h2
            have hQt : Q x' = true := by simp at h2; exact h2
            simp [hQt]
    · rintro ⟨⟨hlen, hneq⟩, hmin⟩
      refine ⟨⟨decide_eq_true hlen, ?_⟩, ⟨?_, ?_⟩⟩
      · cases hQ1 : Q (fstWord z) with
        | false =>
            left
            refine ⟨rfl, ?_⟩
            cases hs : sel (pairWord (fstWord z) (sndWord z)) with
            | false => rfl
            | true => exact absurd (by simp [hQ1, hs]) hneq
        | true =>
            right
            refine ⟨rfl, ?_⟩
            cases hs : sel (pairWord (fstWord z) (sndWord z)) with
            | true => rfl
            | false => exact absurd (by simp [hQ1, hs]) hneq
      · intro x' hx'
        cases hlt : wordLt x' (fstWord z) with
        | false => simp
        | true =>
            have heq' := hmin x' hx' hlt
            rw [← heq']
            cases Q x' <;> simp
      · intro x' hx'
        cases hlt : wordLt x' (fstWord z) with
        | false => simp
        | true =>
            have heq' := hmin x' hx' hlt
            rw [← heq']
            cases Q x' <;> simp
  cases h1 : ((lenOk z && neqSel z) &&
      ((open Classical in decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || !sel (pairWord x' (sndWord z)) || !Q x') = true)) &&
       (open Classical in decide (∀ x' : Word, x'.length ≤ cM * ((sndWord z).length + 1) ^ dM →
        (!wordLt x' (fstWord z) || sel (pairWord x' (sndWord z)) || Q x') = true)))) <;>
    cases h2 : hhhMinMismatchB Q sel cM dM z <;> simp_all

-- Helper: agreement indicator `Agree Q sel cM dM y` checking `∀ |x| ≤ B, sel(x, y) = !Q x`.
private noncomputable def hhhAgree (Q sel : Word → Bool) (cM dM : Nat) (y : Word) : Bool :=
  (open Classical in decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
    (!sel (pairWord x y) || !Q x) = true)) &&
  (open Classical in decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
    (sel (pairWord x y) || Q x) = true))

/-- Specification of `hhhAgree`. -/
private theorem hhhAgree_eq_true (Q sel : Word → Bool) (cM dM : Nat) (y : Word) :
    hhhAgree Q sel cM dM y = true ↔
      ∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM → sel (pairWord x y) = !Q x := by
  simp only [hhhAgree, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    have ha := h1 x hx
    have hb := h2 x hx
    cases hs : sel (pairWord x y) <;> cases hq : Q x <;> simp [hs, hq] at ha hb ⊢
  · intro hall
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hall x hx]; cases Q x <;> rfl
    · rw [hall x hx]; cases Q x <;> rfl

/-- `hhhAgree Q sel cM dM` lies in `InSigmaP k` whenever `k ≥ 3`, `Q ∈ Π_{k-2}^P`, and `sel ∈ InP`. -/
private theorem hhhAgree_inSigmaP {k : Nat} (hk : 3 ≤ k) {Q sel : Word → Bool}
    (hQ : InPiP (k - 2) Q) (hsel : InP sel) (cM dM : Nat) :
    InSigmaP k (hhhAgree Q sel cM dM) := by
  have h1 : InSigmaP k (fun y => open Classical in
      decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
        (!sel (pairWord x y) || !Q x) = true)) := by
    have hpi : InPiP (k - 1) (fun y => open Classical in
        decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
          (!sel (pairWord x y) || !Q x) = true)) := by
      have hsucc : k - 1 = (k - 2) + 1 := by omega
      rw [hsucc]
      let inner : Word → Bool := fun z => !sel (pairWord (sndWord z) (fstWord z)) || !Q (sndWord z)
      have hinner : InSigmaP (k - 2) inner :=
        inSigmaP_or
          (inP_subset_inSigmaP (inP_not (inP_of_polyReduces hsel
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩)))
          (inSigmaP_of_polyReduces hQ ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
      refine inPiP_succ_of_forall_sigmaP (c := cM) (d := dM) hinner fun y => ?_
      simp [inner]
    exact inPiP_subset_inSigmaP_of_lt (by omega) hpi
  have h2 : InSigmaP k (fun y => open Classical in
      decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
        (sel (pairWord x y) || Q x) = true)) := by
    have hpi : InPiP (k - 2) (fun y => open Classical in
        decide (∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
          (sel (pairWord x y) || Q x) = true)) := by
      let inner : Word → Bool := fun z => sel (pairWord (sndWord z) (fstWord z)) || Q (sndWord z)
      have hinner : InPiP (k - 2) inner :=
        inPiP_or
          (inP_subset_inPiP (inP_of_polyReduces hsel
            ⟨PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW, fun _ => rfl⟩))
          (inPiP_of_polyReduces hQ ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
      refine inPiP_forall_poly (c := cM) (d := dM) (by omega) hinner fun y => ?_
      simp [inner]
    exact inPiP_subset_inSigmaP_of_lt (by omega) hpi
  exact inSigmaP_and h1 h2

-- Helper: simulated `Π_2^P` component predicate using `!sel` in place of `Q`.
private noncomputable def hhhSimNotAt (sel : Word → Bool) (c₁ d₁ c₂ d₂ i : Nat) (y : Word) : Bool :=
  open Classical in
  decide (∀ u₁ : Word, u₁.length ≤ c₁ * (y.length + 1) ^ d₁ →
    ∃ u₂ : Word, u₂.length ≤ c₂ * ((pairWord y u₁).length + 1) ^ d₂ ∧
      !sel (pairWord (pairWord (List.replicate i false) (pairWord (pairWord y u₁) u₂)) y) = true)

/-- `hhhSimNotAt` lies in `InPiP 2` for every `i`. -/
private theorem hhhSimNotAt_inPiP2 {sel : Word → Bool} (hsel : InP sel) (c₁ d₁ c₂ d₂ i : Nat) :
    InPiP 2 (hhhSimNotAt sel c₁ d₁ c₂ d₂ i) := by
  let SimInner : Word → Bool := fun z =>
    open Classical in
    decide (∃ u₂ : Word, u₂.length ≤ c₂ * (z.length + 1) ^ d₂ ∧
      !sel (pairWord (pairWord (List.replicate i false) (pairWord z u₂)) (fstWord z)) = true)
  have hSimInner : InSigmaP 1 SimInner := by
    let pBody : Word → Bool := fun q =>
      !sel (pairWord (pairWord (List.replicate i false)
        (pairWord (fstWord q) (sndWord q))) (fstWord (fstWord q)))
    have hpBody : InP pBody :=
      inP_not (inP_of_polyReduces hsel
        ⟨((PolyWordProg.const (List.replicate i false)).pairW
          (PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW)).pairW PolyWordProg.id.fstW.fstW,
         fun _ => rfl⟩)
    refine inSigmaP_succ_of_exists_piP (c := c₂) (d := d₂) (inP_subset_inPiP hpBody) fun z => ?_
    simp [SimInner, pBody]
  refine inPiP_succ_of_forall_sigmaP (c := c₁) (d := d₁) hSimInner fun y => ?_
  simp [hhhSimNotAt, SimInner]

/-- Helper: `diffChain` and its negation over a list of `Σ_k^P ∩ Π_k^P` languages both lie in `Σ_k^P`. -/
private theorem diffChain_inSigmaP_of_both {k : Nat} (Ms : List (Word → Bool))
    (hMs : ∀ M ∈ Ms, InSigmaP k M ∧ InPiP k M) :
    InSigmaP k (diffChain Ms) ∧ InSigmaP k (fun y => !diffChain Ms y) := by
  induction Ms with
  | nil => exact ⟨inSigmaP_const k false, inSigmaP_const k true⟩
  | cons M tl ih =>
      have hM := hMs M (List.mem_cons_self ..)
      have htl := ih fun B hB => hMs B (List.mem_cons_of_mem _ hB)
      constructor
      · exact inSigmaP_and hM.1 htl.2
      · refine inSigmaP_of_eq (inSigmaP_or hM.2 htl.1) fun y => ?_
        simp only [diffChain]
        cases M y <;> cases diffChain tl y <;> rfl

-- Helper: gating a language `D` by a unique-witness predicate `U` via classical `decide`.
private noncomputable def gateWitness (U : Word → Word → Prop) (D : Word → Bool) (y : Word) : Bool :=
  open Classical in decide (∃ x : Word, U y x ∧ D (pairWord x y) = true)

/-- Helper: `zipWith (||)` preserves membership in `InSigmaP k`. -/
private theorem zipWith_or_inSigmaP {k : Nat} :
    ∀ (As Bs : List (Word → Bool)),
      (∀ A ∈ As, InSigmaP k A) → (∀ B ∈ Bs, InSigmaP k B) →
      ∀ C ∈ List.zipWith (fun a b y => a y || b y) As Bs, InSigmaP k C
  | [], _, _, _, _, hC => by simp at hC
  | a :: as, bs, hAs, hBs, C, hC => by
      cases bs with
      | nil => simp at hC
      | cons b bs =>
          simp only [List.zipWith_cons_cons, List.mem_cons] at hC
          rcases hC with rfl | htl
          · exact inSigmaP_or (hAs a (List.mem_cons_self ..)) (hBs b (List.mem_cons_self ..))
          · exact zipWith_or_inSigmaP as bs
              (fun X hX => hAs X (List.mem_cons_of_mem _ hX))
              (fun X hX => hBs X (List.mem_cons_of_mem _ hX)) C htl

/-- Helper: `zipWith (||)` preserves being identically `false` at `y`. -/
private theorem zipWith_or_false_at (y : Word) :
    ∀ (As Bs : List (Word → Bool)),
      (∀ A ∈ As, A y = false) → (∀ B ∈ Bs, B y = false) →
      ∀ C ∈ List.zipWith (fun a b w => a w || b w) As Bs, C y = false
  | [], _, _, _, _, hC => by simp at hC
  | a :: as, bs, hAs, hBs, C, hC => by
      cases bs with
      | nil => simp at hC
      | cons b bs =>
          simp only [List.zipWith_cons_cons, List.mem_cons] at hC
          rcases hC with rfl | htl
          · simp [hAs a (List.mem_cons_self ..), hBs b (List.mem_cons_self ..)]
          · exact zipWith_or_false_at y as bs
              (fun X hX => hAs X (List.mem_cons_of_mem _ hX))
              (fun X hX => hBs X (List.mem_cons_of_mem _ hX)) C htl

/-- Helper: pointwise equality of two lists of languages at `y` implies equal `diffChain` at `y`. -/
private theorem diffChain_congr_at (y : Word) :
    ∀ (As Bs : List (Word → Bool)) (hlen : As.length = Bs.length),
      (∀ j : Nat, (hj : j < As.length) → (As[j]) y = (Bs[j]'(by omega)) y) →
      diffChain As y = diffChain Bs y
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hall => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 : a y = b y := hall 0 (Nat.zero_lt_succ _)
      have htl := diffChain_congr_at y as bs hlen fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
      simp [diffChain, h0, htl]

/-- **Flagship Theorem 2 (General `m`-vs-`m+1` Parallel Query & `DIFF_m(Σ_k^P)` Downward Collapse —
`hhh98_diff_hier_downward_collapse`):**
For EVERY level `k ≥ 3` and query count `m ≥ 1`, if `P^{Σ_k^P[m]}_{||} = P^{Σ_k^P[m+1]}_{||}`, then:
1. **`DIFF_m(Σ_k^P) = co-DIFF_m(Σ_k^P)`** (exact downward collapse from `m+1` queries to `DIFF_m`!);
2. **Complete Boolean Hierarchy Collapse:** `∀ r, DIFF_r(Σ_k^P) ⊆ DIFF_m(Σ_k^P)` and
   `∀ r, P^{Σ_k^P[r]}_{||} ⊆ DIFF_m(Σ_k^P) = P^{Σ_k^P[m]}_{||}`;
3. **Specialization at `m = 1`:** `Σ_k^P = Π_k^P = PH = DIFF_1(Σ_k^P)`. -/
theorem hhh98_diff_hier_downward_collapse {k m : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (heq : ∀ L : Word → Bool, InPSigmaKParallel k m L ↔ InPSigmaKParallel k (m + 1) L) :
    (∀ L : Word → Bool, InDiffHier k m L ↔ InCoDiffHier k m L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k m L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InPSigmaKParallel k r L → InDiffHier k m L) := by
  have hco_to_diff : ∀ L : Word → Bool, InCoDiffHier k m L → InDiffHier k m L := by
    intro L hL
    rcases hL with ⟨Ls, hLsLen, hLsMem, hLsSpec⟩
    obtain ⟨Q, c₁, d₁, c₂, d₂, cM, dM, hQ, hbound, hQspec⟩ :=
      list_sigmaP_two_level_decomp hk Ls hLsMem
    let A : Word → Bool := fun x => !Q x
    have hA_k : InSigmaP k A := inSigmaP_mono (by omega) hQ
    let X : Word → Bool := fun z => xor (A (fstWord z)) (!L (sndWord z))
    have hXpar : InPSigmaKParallel k (m + 1) X :=
      inPSigmaKParallel_succ_xor_diffHier
        (inSigmaP_of_polyReduces hA_k ⟨PolyWordProg.id.fstW, fun _ => rfl⟩)
        (inDiffHier_of_polyReduces ⟨Ls, hLsLen, hLsMem, hLsSpec⟩
          ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
    let X' : Word → Bool := fun z => !X z
    have hX'par : InPSigmaKParallel k m X' := (heq X').mpr (inPSigmaKParallel_compl hXpar)
    obtain ⟨sel, S, T, hsel, hS, hT, hX'spec⟩ :=
      (inPSigmaKParallel_iff_pPartition_diffHier hm X').mp hX'par
    have hX'val : ∀ x y : Word,
        xor (A x) (L y) = if sel (pairWord x y) then S (pairWord x y) else T (pairWord x y) := by
      intro x y
      have hx := hX'spec (pairWord x y)
      simp only [X', X, fstWord_pairWord, sndWord_pairWord] at hx
      rw [← hx]
      cases A x <;> cases L y <;> rfl
    rcases hS with ⟨Ss, hSlen, hSmem, hSspec⟩
    rcases hT with ⟨Ts, hTlen, hTmem, hTspec⟩
    have hMinSigma : InSigmaP k (hhhMinMismatchB Q sel cM dM) :=
      hhhMinMismatchB_inSigmaP hk hQ hsel cM dM
    have hAgreeSigma : InSigmaP k (hhhAgree Q sel cM dM) :=
      hhhAgree_inSigmaP hk hQ hsel cM dM
    let SimList : List (Word → Bool) :=
      (List.range m).map (fun i y => !hhhSimNotAt sel c₁ d₁ c₂ d₂ i y)
    have hSimListBoth : ∀ M ∈ SimList, InSigmaP k M ∧ InPiP k M := by
      intro M hM
      rw [List.mem_map] at hM
      rcases hM with ⟨i, _, rfl⟩
      have hsig2 : InSigmaP 2 (fun y => !hhhSimNotAt sel c₁ d₁ c₂ d₂ i y) :=
        hhhSimNotAt_inPiP2 hsel c₁ d₁ c₂ d₂ i
      exact ⟨inSigmaP_mono (by omega) hsig2, inSigmaP_subset_inPiP_of_lt (by omega) hsig2⟩
    let SimL : Word → Bool := fun y => !diffChain SimList y
    have hSimLSigma : InSigmaP k SimL := (diffChain_inSigmaP_of_both SimList hSimListBoth).2
    have hSimL_eq : ∀ y : Word, hhhAgree Q sel cM dM y = true → SimL y = L y := by
      intro y hAg
      have hag := (hhhAgree_eq_true Q sel cM dM y).mp hAg
      have hcomp : ∀ i : Nat, (hi : i < m) →
          (!hhhSimNotAt sel c₁ d₁ c₂ d₂ i y) = (Ls[i]'(by omega)) y := by
        intro i hi
        have hQs := hQspec i (by omega) y
        have hSimIff : hhhSimNotAt sel c₁ d₁ c₂ d₂ i y = true ↔ (!(Ls[i]'(by omega)) y) = true := by
          rw [hQs]
          simp only [hhhSimNotAt, decide_eq_true_eq]
          constructor
          · intro hall u₁ hu₁
            obtain ⟨u₂, hu₂, hns⟩ := hall u₁ hu₁
            refine ⟨u₂, hu₂, ?_⟩
            have hlen := hbound i y u₁ u₂ (by omega) hu₁ hu₂
            rw [hag _ hlen] at hns
            simpa using hns
          · intro hall u₁ hu₁
            obtain ⟨u₂, hu₂, hQu⟩ := hall u₁ hu₁
            refine ⟨u₂, hu₂, ?_⟩
            have hlen := hbound i y u₁ u₂ (by omega) hu₁ hu₂
            rw [hag _ hlen]
            simp [hQu]
        cases hs : hhhSimNotAt sel c₁ d₁ c₂ d₂ i y <;> cases hl : (Ls[i]'(by omega)) y <;> simp_all
      have hchainEq : diffChain SimList y = diffChain Ls y := by
        refine diffChain_congr_at y SimList Ls (by simp [SimList, hLsLen]) fun j hj => ?_
        simp only [SimList, List.length_map, List.length_range] at hj
        simp only [SimList, List.getElem_map, List.getElem_range]
        exact hcomp j hj
      have hLy := hLsSpec y
      simp only [SimL, hchainEq, ← hLy, Bool.not_not]
    -- Build the three mutually exclusive `m`-element `Σ_k^P` lists `Fs0`, `Fs1`, `Fs2`.
    let AgreeSim : Word → Bool := fun y => hhhAgree Q sel cM dM y && SimL y
    let Fs0 : List (Word → Bool) := AgreeSim :: List.replicate (m - 1) (fun _ => false)
    have hFs0Len : Fs0.length = m := by simp [Fs0]; omega
    have hFs0Mem : ∀ F ∈ Fs0, InSigmaP k F := by
      intro F hF
      simp only [Fs0, List.mem_cons, List.mem_replicate] at hF
      rcases hF with rfl | ⟨_, rfl⟩
      · exact inSigmaP_and hAgreeSigma hSimLSigma
      · exact inSigmaP_const k false
    have hFs0Eval : ∀ y : Word, diffChain Fs0 y = AgreeSim y := by
      intro y
      have hrepF : ∀ n : Nat, diffChain (List.replicate n (fun _ => false)) y = false := by
        intro n; cases n with | zero => rfl | succ n => simp [List.replicate, diffChain]
      simp [Fs0, diffChain, hrepF]
    let U1 (y x : Word) : Prop := hhhMinMismatch Q sel cM dM y x ∧ sel (pairWord x y) = true
    let U2 (y x : Word) : Prop := hhhMinMismatch Q sel cM dM y x ∧ sel (pairWord x y) = false
    let Fs1 : List (Word → Bool) := Ss.map (gateWitness U1)
    let Fs2 : List (Word → Bool) := Ts.map (gateWitness U2)
    have hFs1Len : Fs1.length = m := by simp [Fs1, hSlen]
    have hFs2Len : Fs2.length = m := by simp [Fs2, hTlen]
    let hswap : PolyWordProg := PolyWordProg.id.sndW.pairW PolyWordProg.id.fstW
    have hFs1Mem : ∀ F ∈ Fs1, InSigmaP k F := by
      intro F hF
      rw [List.mem_map] at hF
      rcases hF with ⟨D, hD, rfl⟩
      let body : Word → Bool := fun z =>
        hhhMinMismatchB Q sel cM dM (pairWord (sndWord z) (fstWord z)) &&
          sel (pairWord (sndWord z) (fstWord z)) &&
          D (pairWord (sndWord z) (fstWord z))
      have hbody : InSigmaP k body :=
        inSigmaP_and
          (inSigmaP_and
            (inSigmaP_of_polyReduces hMinSigma ⟨hswap, fun _ => rfl⟩)
            (inP_subset_inSigmaP (inP_of_polyReduces hsel ⟨hswap, fun _ => rfl⟩)))
          (inSigmaP_of_polyReduces (hSmem D hD) ⟨hswap, fun _ => rfl⟩)
      refine inSigmaP_exists_poly (c := cM) (d := dM) (by omega) hbody fun y => ?_
      simp only [gateWitness, decide_eq_true_eq, U1, body, hhhMinMismatchB,
        fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]
      constructor
      · rintro ⟨x, ⟨hmin, hselx⟩, hDx⟩; exact ⟨x, hmin.1.1, ⟨hmin, hselx⟩, hDx⟩
      · rintro ⟨x, _, ⟨hmin, hselx⟩, hDx⟩; exact ⟨x, ⟨hmin, hselx⟩, hDx⟩
    have hFs2Mem : ∀ F ∈ Fs2, InSigmaP k F := by
      intro F hF
      rw [List.mem_map] at hF
      rcases hF with ⟨D, hD, rfl⟩
      let body : Word → Bool := fun z =>
        hhhMinMismatchB Q sel cM dM (pairWord (sndWord z) (fstWord z)) &&
          !sel (pairWord (sndWord z) (fstWord z)) &&
          D (pairWord (sndWord z) (fstWord z))
      have hbody : InSigmaP k body :=
        inSigmaP_and
          (inSigmaP_and
            (inSigmaP_of_polyReduces hMinSigma ⟨hswap, fun _ => rfl⟩)
            (inP_subset_inSigmaP (inP_not (inP_of_polyReduces hsel ⟨hswap, fun _ => rfl⟩))))
          (inSigmaP_of_polyReduces (hTmem D hD) ⟨hswap, fun _ => rfl⟩)
      refine inSigmaP_exists_poly (c := cM) (d := dM) (by omega) hbody fun y => ?_
      simp only [gateWitness, decide_eq_true_eq, U2, body, hhhMinMismatchB,
        fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨x, ⟨hmin, hselx⟩, hDx⟩; exact ⟨x, hmin.1.1, ⟨hmin, hselx⟩, hDx⟩
      · rintro ⟨x, _, ⟨hmin, hselx⟩, hDx⟩; exact ⟨x, ⟨hmin, hselx⟩, hDx⟩
    let Fs12 : List (Word → Bool) := List.zipWith (fun a b y => a y || b y) Fs1 Fs2
    let Fs : List (Word → Bool) := List.zipWith (fun a b y => a y || b y) Fs0 Fs12
    have hFs12Len : Fs12.length = m := by simp [Fs12, hFs1Len, hFs2Len]
    have hFsLen : Fs.length = m := by simp [Fs, hFs0Len, hFs12Len]
    have hFs12Mem : ∀ F ∈ Fs12, InSigmaP k F := zipWith_or_inSigmaP Fs1 Fs2 hFs1Mem hFs2Mem
    have hFsMem : ∀ F ∈ Fs, InSigmaP k F := zipWith_or_inSigmaP Fs0 Fs12 hFs0Mem hFs12Mem
    refine ⟨Fs, hFsLen, hFsMem, fun y => ?_⟩
    cases hAg : hhhAgree Q sel cM dM y with
    | true =>
        have hnoMismatch : ∀ x : Word, ¬hhhMinMismatch Q sel cM dM y x := fun x hmin =>
          hmin.1.2 ((hhhAgree_eq_true Q sel cM dM y).mp hAg x hmin.1.1).symm
        have hFs1Zero : ∀ F ∈ Fs1, F y = false := by
          intro F hF
          rw [List.mem_map] at hF
          rcases hF with ⟨D, _, rfl⟩
          simp only [gateWitness, decide_eq_false_iff_not]
          rintro ⟨x, ⟨hmin, _⟩, _⟩; exact hnoMismatch x hmin
        have hFs2Zero : ∀ F ∈ Fs2, F y = false := by
          intro F hF
          rw [List.mem_map] at hF
          rcases hF with ⟨D, _, rfl⟩
          simp only [gateWitness, decide_eq_false_iff_not]
          rintro ⟨x, ⟨hmin, _⟩, _⟩; exact hnoMismatch x hmin
        have hFs12Zero : ∀ F ∈ Fs12, F y = false :=
          zipWith_or_false_at y Fs1 Fs2 hFs1Zero hFs2Zero
        have hFs12Eval : diffChain Fs12 y = false := by
          cases hF : Fs12 with
          | nil => rfl
          | cons C _ =>
              have hC0 : C y = false := hFs12Zero C (by rw [hF]; exact List.mem_cons_self ..)
              simp [diffChain, hC0]
        rw [diffChain_zip_or_of_disjoint Fs0 Fs12 y (by omega) (Or.inr hFs12Zero)]
        rw [hFs0Eval y, hFs12Eval, Bool.or_false]
        simp only [AgreeSim, hAg, Bool.true_and]
        exact (hSimL_eq y hAg).symm
    | false =>
        have hexMis : ∃ x : Word, hhhMismatch Q sel cM dM y x :=
          Classical.byContradiction fun hno => by
            have hall : ∀ x : Word, x.length ≤ cM * (y.length + 1) ^ dM →
                sel (pairWord x y) = !Q x := fun x hx =>
              Classical.byContradiction fun hne => hno ⟨x, hx, fun heq => hne heq.symm⟩
            have hAgT : hhhAgree Q sel cM dM y = true := (hhhAgree_eq_true Q sel cM dM y).mpr hall
            simp [hAg] at hAgT
        obtain ⟨xStar, hMisStar, hMinStar, hUniqStar⟩ := exists_unique_min_word hexMis
        have hIsMinStar : hhhMinMismatch Q sel cM dM y xStar :=
          ⟨hMisStar, fun x' hx' hlt =>
            Classical.byContradiction fun hne => hMinStar x' hlt ⟨hx', hne⟩⟩
        have hIsMinUniq : ∀ x : Word, hhhMinMismatch Q sel cM dM y x → x = xStar := by
          intro x ⟨hmx, hminx⟩
          exact hUniqStar x hmx fun x' hlt hmx' => hmx'.2 (hminx x' hmx'.1 hlt)
        have hFs0Zero : ∀ F ∈ Fs0, F y = false := by
          intro F hF
          simp only [Fs0, List.mem_cons, List.mem_replicate] at hF
          rcases hF with rfl | ⟨_, rfl⟩
          · simp [AgreeSim, hAg]
          · rfl
        have hFs0EvalF : diffChain Fs0 y = false := by
          rw [hFs0Eval y]; simp [AgreeSim, hAg]
        rw [diffChain_zip_or_of_disjoint Fs0 Fs12 y (by omega) (Or.inl hFs0Zero)]
        rw [hFs0EvalF, Bool.false_or]
        cases hselStar : sel (pairWord xStar y) with
        | true =>
            have hU1Star : U1 y xStar := ⟨hIsMinStar, hselStar⟩
            have hU1Uniq : ∀ x : Word, U1 y x → x = xStar := fun x h => hIsMinUniq x h.1
            have hU2None : ∀ x : Word, ¬U2 y x := by
              rintro x ⟨hmin, hselx⟩
              rw [hIsMinUniq x hmin, hselStar] at hselx
              cases hselx
            have hFs2Zero : ∀ F ∈ Fs2, F y = false := by
              intro F hF
              rw [List.mem_map] at hF
              rcases hF with ⟨D, _, rfl⟩
              simp only [gateWitness, decide_eq_false_iff_not]
              rintro ⟨x, hU2x, _⟩; exact hU2None x hU2x
            rw [diffChain_zip_or_of_disjoint Fs1 Fs2 y (by omega) (Or.inr hFs2Zero)]
            have h2none : diffChain Fs2 y = false := diffChain_exists_none hU2None Ts
            have h1uniq : diffChain Fs1 y = diffChain Ss (pairWord xStar y) :=
              diffChain_exists_unique hU1Star hU1Uniq Ss
            rw [h2none, Bool.or_false, h1uniq, ← hSspec (pairWord xStar y)]
            have hv := hX'val xStar y
            have hAFalse : A xStar = false := by
              cases hAx : A xStar with
              | false => rfl
              | true =>
                  have hne := hMisStar.2
                  simp only [A] at hAx
                  rw [hAx, hselStar] at hne
                  exact absurd rfl hne
            simp only [hAFalse, Bool.false_bne, hselStar, ↓reduceIte] at hv
            exact hv
        | false =>
            have hU2Star : U2 y xStar := ⟨hIsMinStar, hselStar⟩
            have hU2Uniq : ∀ x : Word, U2 y x → x = xStar := fun x h => hIsMinUniq x h.1
            have hU1None : ∀ x : Word, ¬U1 y x := by
              rintro x ⟨hmin, hselx⟩
              rw [hIsMinUniq x hmin, hselStar] at hselx
              cases hselx
            have hFs1Zero : ∀ F ∈ Fs1, F y = false := by
              intro F hF
              rw [List.mem_map] at hF
              rcases hF with ⟨D, _, rfl⟩
              simp only [gateWitness, decide_eq_false_iff_not]
              rintro ⟨x, hU1x, _⟩; exact hU1None x hU1x
            rw [diffChain_zip_or_of_disjoint Fs1 Fs2 y (by omega) (Or.inl hFs1Zero)]
            have h1none : diffChain Fs1 y = false := diffChain_exists_none hU1None Ss
            have h2uniq : diffChain Fs2 y = diffChain Ts (pairWord xStar y) :=
              diffChain_exists_unique hU2Star hU2Uniq Ts
            rw [h1none, Bool.false_or, h2uniq]
            have hTval : (!T (pairWord xStar y)) = diffChain Ts (pairWord xStar y) :=
              hTspec (pairWord xStar y)
            rw [← hTval]
            have hv := hX'val xStar y
            have hATrue : A xStar = true := by
              cases hAx : A xStar with
              | true => rfl
              | false =>
                  have hne := hMisStar.2
                  simp only [A] at hAx
                  rw [hAx, hselStar] at hne
                  exact absurd rfl hne
            simp only [hATrue, Bool.true_bne, hselStar, Bool.false_eq_true, ↓reduceIte] at hv
            rw [← hv, Bool.not_not]
  have hsym : ∀ L : Word → Bool, InDiffHier k m L ↔ InCoDiffHier k m L := fun L =>
    ⟨fun h => (inCoDiffHier_compl_iff k m (fun x => !L x)).mp
       (inCoDiffHier_of_eq (hco_to_diff (fun x => !L x)
         ((inCoDiffHier_compl_iff k m L).mpr h)) (fun x => (Bool.not_not (L x)).symm)),
     hco_to_diff L⟩
  have hbh := diff_hier_sym_implies_bh_collapse hm hsym
  exact ⟨hsym, hbh.1, hbh.2⟩

end PNP.HHH98
