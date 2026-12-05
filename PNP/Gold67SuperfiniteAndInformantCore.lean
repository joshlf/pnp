/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gold67InductiveInferenceCore
import PNP.FiniteAutomata
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic

/-!
# Gold (1967) Superfinite Non-Identifiability and Informant Identification-by-Enumeration

This module formalizes the two central theorems of E. Mark Gold, *"Language identification in the
limit"*, *Information and Control* 10(5):447–474 (May 1967), `doi:10.1016/s0019-9958(67)91165-5`,
together with their strict text-versus-informant separation:

1. **Gold's Superfinite Non-Identifiability Theorem (`gold67_superfinite_not_txtex`, Theorem I.8):**
   Using the Blum–Blum Locking Sequence Lemma (`gold67_locking_sequence_exists`), no learner `M`
   — not even an arbitrary non-computable function `List (Option α) → ℕ` — can `TxtEx`-identify any
   family containing a limit point (`HasLimitPoint`), including any ascending chain with its union
   (`HasAscendingChainWithUnion`) and any superfinite family (`IsSuperfinite`).
2. **Regular Languages Fail `TxtEx` (`gold67_reg_not_txtex`):**
   We construct an explicit computable enumeration `regDecFamily : DecFamily (List Bool)` covering
   precisely all `DFA`-recognizable (`Language.IsRegular`) languages over `Bool`, prove it is
   superfinite using `PNP.FiniteAutomata.list_language_regular` and a one-state universal `DFA`,
   and deduce `¬ TxtEx regDecFamily.toLangFamily`.
3. **Gold's Identification-by-Enumeration From Informant (`gold67_indexed_decidable_infex`,
   Theorem I.4):**
   For every indexed decidable family `F : DecFamily α`, the explicit computable learner
   `enumInfLearner F` (outputting the least consistent index up to prefix length) identifies every
   language in `F` on every valid informant, proving `IndexedDecidable ⊆ InfEx`.
4. **Strict Separation `TxtEx ⊊ InfEx` (`gold67_txtex_strictly_below_infex`):**
   Witnessed unconditionally both by `FIN ∪ {univ}` (`finUnionUnivNat`) and by `REG`
   (`regDecFamily`).
-/

namespace PNP.Gold67SuperfiniteAndInformantCore

open PNP.Gold67InductiveInferenceCore

/-! ## Section 1: Limit Points, Ascending Chains, and Superfinite Families -/

/-- A family `F` has a *limit point* if it contains some language `L` admitting a positive text
such that every finite subset `S ⊆ L` is contained in a strictly smaller language `L' ∈ F`. -/
def HasLimitPoint {α : Type} (F : LangFamily α) : Prop :=
  ∃ L : Set α, F.Contains L ∧ (∃ T : TextData α, IsTextFor L T) ∧
    ∀ S : Set α, S.Finite → S ⊆ L → ∃ L' : Set α, F.Contains L' ∧ S ⊆ L' ∧ L' ⊂ L

/-- A family `F` contains an *ascending chain with its union* if there is a strictly increasing
chain `L₀ ⊂ L₁ ⊂ ...` in `F` whose union `⋃ k, L_k` also lies in `F` and admits a text. -/
def HasAscendingChainWithUnion {α : Type} (F : LangFamily α) : Prop :=
  ∃ chain : ℕ → Set α,
    (∀ k : ℕ, F.Contains (chain k)) ∧
    (∀ k : ℕ, chain k ⊂ chain (k + 1)) ∧
    F.Contains (⋃ k : ℕ, chain k) ∧
    (∃ T : TextData α, IsTextFor (⋃ k : ℕ, chain k) T)

/-- A family `F` is *superfinite* if it contains every finite subset of `α` together with at least
one infinite language `L` admitting a positive text. -/
def IsSuperfinite {α : Type} (F : LangFamily α) : Prop :=
  (∀ S : Set α, S.Finite → F.Contains S) ∧
    ∃ L : Set α, F.Contains L ∧ L.Infinite ∧ (∃ T : TextData α, IsTextFor L T)

private theorem chain_mono {α : Type} {chain : ℕ → Set α}
    (hstep : ∀ k : ℕ, chain k ⊂ chain (k + 1)) {j k : ℕ} (h : j ≤ k) :
    chain j ⊆ chain k := by
  induction h with
  | refl => exact Set.Subset.refl _
  | step _ ih => exact ih.trans (hstep _).1

/-- Every family containing an ascending chain together with its union has a limit point. -/
theorem hasAscendingChainWithUnion_implies_hasLimitPoint {α : Type} {F : LangFamily α}
    (h : HasAscendingChainWithUnion F) : HasLimitPoint F := by
  classical
  rcases h with ⟨chain, hmem, hstep, hunion, hText⟩
  refine ⟨⋃ k : ℕ, chain k, hunion, hText, fun S hSfin hSsub => ?_⟩
  let SF : Finset α := hSfin.toFinset
  have hex : ∀ x ∈ SF, ∃ k : ℕ, x ∈ chain k := by
    intro x hx
    have hxU : x ∈ ⋃ k : ℕ, chain k := hSsub (hSfin.mem_toFinset.mp hx)
    exact Set.mem_iUnion.mp hxU
  let idx : α → ℕ := fun x => if hx : x ∈ SF then Classical.choose (hex x hx) else 0
  let N : ℕ := SF.sup idx
  refine ⟨chain N, hmem N, ?_, ?_⟩
  · intro x hx
    have hxSF : x ∈ SF := hSfin.mem_toFinset.mpr hx
    have hle : idx x ≤ N := Finset.le_sup hxSF
    have hx_in : x ∈ chain (idx x) := by
      simpa [idx, hxSF] using Classical.choose_spec (hex x hxSF)
    exact chain_mono hstep hle hx_in
  · refine ⟨Set.subset_iUnion chain N, ?_⟩
    intro hrev
    have hsub : chain (N + 1) ⊆ chain N := (Set.subset_iUnion chain (N + 1)).trans hrev
    exact (hstep N).2 hsub

/-- Every superfinite family has a limit point (witnessed by its infinite language). -/
theorem isSuperfinite_implies_hasLimitPoint {α : Type} {F : LangFamily α}
    (h : IsSuperfinite F) : HasLimitPoint F := by
  rcases h with ⟨hfin, L, hLmem, hLinf, hLtext⟩
  refine ⟨L, hLmem, hLtext, fun S hSfin hSsub => ?_⟩
  refine ⟨S, hfin S hSfin, Set.Subset.refl S, hSsub, ?_⟩
  intro hLsub
  exact hLinf (hSfin.subset hLsub)

/-! ## Section 2: Flagship Theorem 1 — Gold's Superfinite Non-Identifiability Theorem -/

/-- **Limit-Point Impossibility (`gold67_limit_point_not_txtex`):**
No learner `M` (computable or non-computable) can `TxtEx`-identify a family with a limit point. -/
theorem gold67_limit_point_not_txtex {α : Type} {F : LangFamily α}
    (h : HasLimitPoint F) : ¬ TxtEx F := by
  rintro ⟨M, hM⟩
  rcases h with ⟨L, ⟨i, hi⟩, ⟨T₀, hT₀⟩, hlim⟩
  have hIdL : IdentifiesText M F L := hi ▸ hM i
  obtain ⟨σ, hσ_sub, hσ_eq, hσ_lock⟩ :=
    gold67_locking_sequence_exists M F L ⟨T₀, hT₀⟩ hIdL
  obtain ⟨L', ⟨j, hj⟩, hσ_L', hL'_ss⟩ := hlim (listContent σ) (listContent_finite σ) hσ_sub
  let T' : TextData α := prependSeq σ (restrictText L' T₀)
  have hT'_valid : IsTextFor L' T' :=
    isTextFor_prependSeq (isTextFor_restrictText hT₀ hL'_ss.1) hσ_L'
  rcases (hj ▸ hM j) T' hT'_valid with ⟨e, he, N, hN⟩
  let n : ℕ := max N σ.length
  have hpref : prefixList T' n = σ ++ prefixList (restrictText L' T₀) (n - σ.length) :=
    prefixList_prependSeq_ge σ (restrictText L' T₀) (le_max_right N σ.length)
  have htail_sub : listContent (prefixList (restrictText L' T₀) (n - σ.length)) ⊆ L :=
    (listContent_prefixList_subset (isTextFor_restrictText hT₀ hL'_ss.1) _).trans hL'_ss.1
  have hMn : M (prefixList T' n) = e := hN n (le_max_left N σ.length)
  have hMlock : M (prefixList T' n) = M σ := by
    rw [hpref]
    exact hσ_lock _ htail_sub
  have he_eq : e = M σ := hMn.symm.trans hMlock
  have hL'_eq_L : L' = L := by
    rw [← he, he_eq, hσ_eq]
  exact hL'_ss.2 (by rw [hL'_eq_L])

/-- **Flagship Theorem 1 — Gold's Superfinite Non-Identifiability Theorem
(`gold67_superfinite_not_txtex`, Gold 1967 Theorem I.8):**
No learner — not even an arbitrary non-computable function — can identify any superfinite family
in the limit from positive text alone. -/
theorem gold67_superfinite_not_txtex {α : Type} {F : LangFamily α}
    (h : IsSuperfinite F) : ¬ TxtEx F :=
  gold67_limit_point_not_txtex (isSuperfinite_implies_hasLimitPoint h)

/-- **Ascending-Chain Non-Identifiability (`gold67_ascending_chain_not_txtex`):**
No family containing a strictly ascending chain together with its union is `TxtEx`-identifiable. -/
theorem gold67_ascending_chain_not_txtex {α : Type} {F : LangFamily α}
    (h : HasAscendingChainWithUnion F) : ¬ TxtEx F :=
  gold67_limit_point_not_txtex (hasAscendingChainWithUnion_implies_hasLimitPoint h)

/-- The canonical minimal superfinite family `FIN ∪ {ℕ}` over `ℕ`: index `0` is `Set.univ`, and
index `i + 1` is `finFamilyNat i`. -/
def finUnionUnivNat : DecFamily ℕ
  | 0, _ => true
  | i + 1, x => finFamilyNat i x

/-- `finUnionUnivNat` is superfinite. -/
theorem finUnionUnivNat_isSuperfinite : IsSuperfinite finUnionUnivNat.toLangFamily := by
  refine ⟨fun S hS => ?_, Set.univ, ⟨0, ?_⟩, Set.infinite_univ, exists_text_for_countable _⟩
  · rcases finFamilyNat_contains_finite hS with ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    simpa [DecFamily.toLangFamily, finUnionUnivNat] using hi
  · ext x
    simp [finUnionUnivNat]

/-- **`FIN ∪ {ℕ} ∉ TxtEx` (`gold67_fin_union_univ_not_txtex`):** Adding even a single infinite
language (`Set.univ`) to `FIN` destroys positive-text learnability completely. -/
theorem gold67_fin_union_univ_not_txtex : ¬ TxtEx finUnionUnivNat.toLangFamily :=
  gold67_superfinite_not_txtex finUnionUnivNat_isSuperfinite

/-! ## Section 3: Flagship Theorem 2 — Identification-by-Enumeration From Informant -/

/-- Decidable check that hypothesis `i` in `F` agrees with every labeled pair `(x, b)` in prefix
`σ`. -/
def consistentWithInf {α : Type} (F : DecFamily α) (i : ℕ) (σ : List (α × Bool)) : Bool :=
  σ.all fun p => F i p.1 == p.2

/-- Spec for `consistentWithInf`: returns `true` iff every `(x, b) ∈ σ` satisfies `F i x = b`. -/
theorem consistentWithInf_eq_true {α : Type} (F : DecFamily α) (i : ℕ) (σ : List (α × Bool)) :
    consistentWithInf F i σ = true ↔ ∀ p ∈ σ, F i p.1 = p.2 := by
  simp [consistentWithInf]

/-- Bounded linear search for the least consistent index in `[i, i + k)`. -/
def findFirstConsistent {α : Type} (F : DecFamily α) (σ : List (α × Bool)) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, k + 1 => if consistentWithInf F i σ then i else findFirstConsistent F σ (i + 1) k

private theorem findFirstConsistent_eq {α : Type} (F : DecFamily α) (σ : List (α × Bool))
    {e : ℕ} (he : consistentWithInf F e σ = true) :
    ∀ (k i : ℕ), i ≤ e → e < i + k →
      (∀ j : ℕ, i ≤ j → j < e → consistentWithInf F j σ = false) →
      findFirstConsistent F σ i k = e := by
  intro k
  induction k with
  | zero =>
      intro i hle hlt _
      omega
  | succ k ih =>
      intro i hle hlt hbad
      unfold findFirstConsistent
      by_cases hie : i = e
      · subst hie
        simp [he]
      · have hlt_ie : i < e := by omega
        have hfalse : consistentWithInf F i σ = false := hbad i (le_refl i) hlt_ie
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) (by omega) (by omega) (fun j hj1 hj2 => hbad j (by omega) hj2)

/-- **Gold's Identification-by-Enumeration Learner (`enumInfLearner`, Gold 1967 Theorem I.4):**
Computably searches `0, 1, ..., σ.length` and outputs the least index consistent with all labeled
examples in `σ` (or `0` if none is consistent within that bound). -/
def enumInfLearner {α : Type} (F : DecFamily α) : Learner (α × Bool) :=
  fun σ => findFirstConsistent F σ 0 (σ.length + 1)

/-- **Identification-by-Enumeration Convergence (`gold67_enumInfLearner_identifies`):**
For every indexed decidable family `F`, `enumInfLearner F` identifies every `F.toLangFamily i` on
every valid informant, converging to the least index `e` representing `F.toLangFamily i`. -/
theorem gold67_enumInfLearner_identifies {α : Type} (F : DecFamily α) :
    ∀ i : ℕ, IdentifiesInf (enumInfLearner F) F.toLangFamily (F.toLangFamily i) := by
  classical
  intro i I hI
  have hex : ∃ j : ℕ, F.toLangFamily j = F.toLangFamily i := ⟨i, rfl⟩
  let e : ℕ := Nat.find hex
  have he_eq : F.toLangFamily e = F.toLangFamily i := Nat.find_spec hex
  have hdiff : ∀ j < e, ∃ n : ℕ, F j (I n).1 ≠ (I n).2 := by
    intro j hj
    have hne : F.toLangFamily j ≠ F.toLangFamily i := Nat.find_min hex hj
    have hnot : ¬ (∀ x : α, F j x = F i x) := by
      intro hall
      apply hne
      ext x
      simp [DecFamily.mem_toLangFamily, hall x]
    push Not at hnot
    rcases hnot with ⟨x, hx⟩
    rcases hI.1 x with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hIn : (I n).2 = F i x := by
      have hiff : (I n).2 = true ↔ F i x = true := by
        rw [hI.2 n, hn, DecFamily.mem_toLangFamily]
      cases h1 : (I n).2 <;> cases h2 : F i x <;> simp_all
    rw [hn, hIn]
    exact hx
  let refTime : ℕ → ℕ := fun j =>
    if hj : j < e then Classical.choose (hdiff j hj) else 0
  let N : ℕ := max e (((Finset.range e).sup refTime) + 1)
  refine ⟨e, he_eq, N, fun n hn => ?_⟩
  have he_cons : consistentWithInf F e (prefixList I n) = true := by
    rw [consistentWithInf_eq_true]
    intro p hp
    rw [mem_prefixList] at hp
    rcases hp with ⟨k, _, rfl⟩
    have hiff : F e (I k).1 = true ↔ (I k).2 = true := by
      rw [hI.2 k, ← he_eq, DecFamily.mem_toLangFamily]
    cases h1 : F e (I k).1 <;> cases h2 : (I k).2 <;> simp_all
  have hj_bad : ∀ j : ℕ, 0 ≤ j → j < e → consistentWithInf F j (prefixList I n) = false := by
    intro j _ hj
    have hlt_n : refTime j < n := by
      have hmem : j ∈ Finset.range e := Finset.mem_range.mpr hj
      have hle : refTime j ≤ (Finset.range e).sup refTime := Finset.le_sup hmem
      omega
    have hne_ref : F j (I (refTime j)).1 ≠ (I (refTime j)).2 := by
      simpa [refTime, hj] using Classical.choose_spec (hdiff j hj)
    have hmem_pref : I (refTime j) ∈ prefixList I n :=
      mem_prefixList.mpr ⟨refTime j, hlt_n, rfl⟩
    cases hc : consistentWithInf F j (prefixList I n) with
    | false => rfl
    | true =>
        exact False.elim (hne_ref ((consistentWithInf_eq_true F j _).mp hc _ hmem_pref))
  unfold enumInfLearner
  rw [prefixList_length]
  exact findFirstConsistent_eq F (prefixList I n) he_cons (n + 1) 0 (Nat.zero_le e) (by omega) hj_bad

/-- **Flagship Theorem 2 — Gold's Identification-by-Enumeration Theorem
(`gold67_indexed_decidable_infex`, Gold 1967 Theorem I.4):**
Every indexed family of decidable languages is identifiable in the limit from two-sided
informants. -/
theorem gold67_indexed_decidable_infex {α : Type} (F : DecFamily α) :
    InfEx F.toLangFamily :=
  ⟨enumInfLearner F, gold67_enumInfLearner_identifies F⟩

/-! ## Section 4: Computable Enumeration of `REG` and Regular-Language Separation -/

/-- Decodes a base-`m` encoded transition table `code` into a function `Fin m → Fin m`. -/
def decodeFinFun (m code : ℕ) (hm : 0 < m) (s : Fin m) : Fin m :=
  ⟨(code / m ^ s.val) % m, Nat.mod_lt _ hm⟩

/-- Encodes a finite table `g : ℕ → ℕ` of length `k` in base `m`. -/
def encodeFinFunAux (m : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => g 0 + m * encodeFinFunAux m (fun i => g (i + 1)) k

private theorem decode_encodeFinFunAux (m : ℕ) (hm : 0 < m) :
    ∀ (i k : ℕ) (g : ℕ → ℕ), i < k → (∀ j < k, g j < m) →
      (encodeFinFunAux m g k / m ^ i) % m = g i := by
  intro i
  induction i with
  | zero =>
      intro k g hik hbd
      cases k with
      | zero => omega
      | succ k =>
          simp only [encodeFinFunAux, pow_zero, Nat.div_one]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hbd 0 (Nat.zero_lt_succ k))]
  | succ i ih =>
      intro k g hik hbd
      cases k with
      | zero => omega
      | succ k =>
          simp only [encodeFinFunAux]
          have hpow : m ^ (i + 1) = m * m ^ i := by
            rw [pow_succ, Nat.mul_comm]
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hdiv : (g 0 + m * encodeFinFunAux m (fun t => g (t + 1)) k) / m =
              encodeFinFunAux m (fun t => g (t + 1)) k := by
            rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hbd 0 (Nat.zero_lt_succ k)), zero_add]
          rw [hdiv]
          exact ih k (fun t => g (t + 1)) (by omega) (fun j hj => hbd (j + 1) (by omega))

/-- Decodes a natural-number code `c` into a concrete `DFA Bool (Fin (n + 1))` with start state
`0`. -/
def decodeDFA (c : ℕ) : DFA Bool (Fin ((Nat.unpair c).1 + 1)) :=
  let n := (Nat.unpair c).1
  let r1 := (Nat.unpair c).2
  let fCode := (Nat.unpair r1).1
  let r2 := (Nat.unpair r1).2
  let tCode := (Nat.unpair r2).1
  let accMask := (Nat.unpair r2).2
  { step := fun s b =>
      if b then decodeFinFun (n + 1) tCode (Nat.zero_lt_succ n) s
      else decodeFinFun (n + 1) fCode (Nat.zero_lt_succ n) s
    start := ⟨0, Nat.zero_lt_succ n⟩
    accept := {s | accMask.testBit s.val = true} }

/-- Computable Boolean decider running `decodeDFA c` on an input bitstring `w : List Bool`. -/
def regDecFamily : DecFamily (List Bool) :=
  fun c w =>
    let r1 := (Nat.unpair c).2
    let r2 := (Nat.unpair r1).2
    let accMask := (Nat.unpair r2).2
    accMask.testBit ((decodeDFA c).eval w).val

/-- `regDecFamily.toLangFamily c` equals the language accepted by `decodeDFA c`. -/
theorem regDecFamily_eq_accepts (c : ℕ) :
    regDecFamily.toLangFamily c = (decodeDFA c).accepts := by
  ext w
  rfl

/-- Every language in `regDecFamily` is regular (`Language.IsRegular`). -/
theorem regDecFamily_isRegular (c : ℕ) :
    Language.IsRegular (regDecFamily.toLangFamily c) :=
  ⟨Fin ((Nat.unpair c).1 + 1), inferInstance, decodeDFA c, (regDecFamily_eq_accepts c).symm⟩

private theorem dfa_evalFrom_equiv {α σ τ : Type} (M : DFA α σ) (e : σ ≃ τ)
    (s : σ) (w : List α) :
    let M' : DFA α τ :=
      { step := fun t a => e (M.step (e.symm t) a)
        start := e M.start
        accept := e.symm ⁻¹' M.accept }
    M'.evalFrom (e s) w = e (M.evalFrom s w) := by
  intro M'
  induction w generalizing s with
  | nil => rfl
  | cons a as ih =>
      simp only [DFA.evalFrom_cons]
      have hstep : M'.step (e s) a = e (M.step s a) := by
        simp [M']
      rw [hstep, ih]

/-- Every regular language over `Bool` occurs in `regDecFamily.toLangFamily`. -/
theorem regDecFamily_contains_regular {L : Language Bool} (hL : Language.IsRegular L) :
    regDecFamily.toLangFamily.Contains L := by
  classical
  rcases hL with ⟨σ, hfin, M, hM⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let e₀ : σ ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let e : σ ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ M.start) ⟨0, Nat.zero_lt_succ n⟩)
  have he_start : e M.start = ⟨0, Nat.zero_lt_succ n⟩ := by
    simp [e]
  let fFun : ℕ → ℕ := fun i =>
    if h : i < n + 1 then (e (M.step (e.symm ⟨i, h⟩) false)).val else 0
  let tFun : ℕ → ℕ := fun i =>
    if h : i < n + 1 then (e (M.step (e.symm ⟨i, h⟩) true)).val else 0
  let fCode : ℕ := encodeFinFunAux (n + 1) fFun (n + 1)
  let tCode : ℕ := encodeFinFunAux (n + 1) tFun (n + 1)
  let accList : List (Option ℕ) :=
    ((List.finRange (n + 1)).filter fun s => decide (e.symm s ∈ M.accept)).map
      fun s => some s.val
  let accMask : ℕ := bitmaskOfPrefix accList
  let c : ℕ := Nat.pair n (Nat.pair fCode (Nat.pair tCode accMask))
  refine ⟨c, ?_⟩
  rw [regDecFamily_eq_accepts, ← hM]
  have hunp1 : (Nat.unpair c).1 = n := by simp [c]
  have hunp2 : (Nat.unpair (Nat.unpair c).2).1 = fCode := by simp [c]
  have hunp3 : (Nat.unpair (Nat.unpair (Nat.unpair c).2).2).1 = tCode := by simp [c]
  have hunp4 : (Nat.unpair (Nat.unpair (Nat.unpair c).2).2).2 = accMask := by simp [c]
  let M' : DFA Bool (Fin (n + 1)) :=
    { step := fun t a => e (M.step (e.symm t) a)
      start := e M.start
      accept := e.symm ⁻¹' M.accept }
  have hM'_eq : ∀ w : List Bool, w ∈ M'.accepts ↔ w ∈ M.accepts := by
    intro w
    change M'.evalFrom (e M.start) w ∈ e.symm ⁻¹' M.accept ↔ M.evalFrom M.start w ∈ M.accept
    rw [dfa_evalFrom_equiv M e M.start w]
    simp
  have hdec_eq : ∀ w : List Bool, w ∈ (decodeDFA c).accepts ↔ w ∈ M'.accepts := by
    have hstep_f : ∀ s : Fin (n + 1),
        decodeFinFun (n + 1) fCode (Nat.zero_lt_succ n) s = e (M.step (e.symm s) false) := by
      intro s
      apply Fin.ext
      change (fCode / (n + 1) ^ s.val) % (n + 1) = _
      have hbd : ∀ j < n + 1, fFun j < n + 1 := by
        intro j hj
        simp only [fFun, hj, ↓reduceDIte]
        exact (e (M.step (e.symm ⟨j, hj⟩) false)).isLt
      rw [decode_encodeFinFunAux (n + 1) (Nat.zero_lt_succ n) s.val (n + 1) fFun s.isLt hbd]
      simp [fFun, s.isLt]
    have hstep_t : ∀ s : Fin (n + 1),
        decodeFinFun (n + 1) tCode (Nat.zero_lt_succ n) s = e (M.step (e.symm s) true) := by
      intro s
      apply Fin.ext
      change (tCode / (n + 1) ^ s.val) % (n + 1) = _
      have hbd : ∀ j < n + 1, tFun j < n + 1 := by
        intro j hj
        simp only [tFun, hj, ↓reduceDIte]
        exact (e (M.step (e.symm ⟨j, hj⟩) true)).isLt
      rw [decode_encodeFinFunAux (n + 1) (Nat.zero_lt_succ n) s.val (n + 1) tFun s.isLt hbd]
      simp [tFun, s.isLt]
    have hacc : ∀ s : Fin (n + 1), accMask.testBit s.val = true ↔ e.symm s ∈ M.accept := by
      intro s
      rw [testBit_bitmaskOfPrefix]
      simp only [mem_listContent, accList, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, Option.some.injEq]
      constructor
      · rintro ⟨t, ht, hts⟩
        have : t = s := Fin.ext hts
        rwa [← this]
      · intro hs
        exact ⟨s, hs, rfl⟩
    have hunp1' : n + 1 = (Nat.unpair c).1 + 1 := congrArg Nat.succ hunp1.symm
    have hdfa_eq : ∀ (s : Fin (n + 1)) (w : List Bool),
        ((decodeDFA c).evalFrom (Fin.cast hunp1' s) w).val = (M'.evalFrom s w).val := by
      intro s w
      induction w generalizing s with
      | nil => rfl
      | cons a as ih =>
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
          have hst : (decodeDFA c).step (Fin.cast hunp1' s) a =
              Fin.cast hunp1' (M'.step s a) := by
            apply Fin.ext
            cases a with
            | false =>
                simp only [decodeDFA, Bool.false_eq_true, ↓reduceIte, hunp2, M', Fin.val_cast]
                have hcast :
                    (decodeFinFun ((Nat.unpair c).1 + 1) fCode
                      (Nat.zero_lt_succ (Nat.unpair c).1) (Fin.cast hunp1' s)).val =
                    (decodeFinFun (n + 1) fCode (Nat.zero_lt_succ n) s).val := by
                  simp [decodeFinFun, hunp1]
                rw [hcast, hstep_f]
            | true =>
                simp only [decodeDFA, ↓reduceIte, hunp3, M', Fin.val_cast]
                have hcast :
                    (decodeFinFun ((Nat.unpair c).1 + 1) tCode
                      (Nat.zero_lt_succ (Nat.unpair c).1) (Fin.cast hunp1' s)).val =
                    (decodeFinFun (n + 1) tCode (Nat.zero_lt_succ n) s).val := by
                  simp [decodeFinFun, hunp1]
                rw [hcast, hstep_t]
          rw [hst]
          exact ih (M'.step s a)
    intro w
    change (Nat.unpair (Nat.unpair (Nat.unpair c).2).2).2.testBit
        ((decodeDFA c).evalFrom (decodeDFA c).start w).val = true ↔
      M'.evalFrom M'.start w ∈ M'.accept
    rw [hunp4]
    have hstart : (decodeDFA c).start = Fin.cast hunp1' M'.start := by
      apply Fin.ext
      simp [decodeDFA, M', he_start]
    rw [hstart, hdfa_eq M'.start w, hacc (M'.evalFrom M'.start w)]
    rfl
  ext w
  exact (hdec_eq w).trans (hM'_eq w)

/-- Exact characterization: `regDecFamily` contains precisely the `DFA`-regular languages over
`Bool`. -/
theorem regDecFamily_iff_isRegular (L : Language Bool) :
    Language.IsRegular L ↔ regDecFamily.toLangFamily.Contains L :=
  ⟨regDecFamily_contains_regular, fun ⟨c, hc⟩ => hc ▸ regDecFamily_isRegular c⟩

/-- The one-state universal `DFA` over `Bool`, accepting every bitstring. -/
def univBoolDFA : DFA Bool Unit where
  step := fun _ _ => ()
  start := ()
  accept := Set.univ

/-- `univBoolDFA` accepts every `w : List Bool`. -/
theorem univBoolDFA_accepts : univBoolDFA.accepts = Set.univ := by
  ext w
  change univBoolDFA.eval w ∈ Set.univ ↔ True
  simp

/-- `Set.univ : Language Bool` is regular, witnessed by `univBoolDFA`. -/
theorem univ_language_regular : Language.IsRegular (Set.univ : Language Bool) :=
  ⟨Unit, inferInstance, univBoolDFA, univBoolDFA_accepts⟩

/-- Every finite set of bitstrings is regular, via `PNP.FiniteAutomata.list_language_regular`. -/
theorem finite_bitstring_language_regular {S : Set (List Bool)} (hS : S.Finite) :
    Language.IsRegular S := by
  have heq : S = {w : List Bool | w ∈ hS.toFinset.toList} := by
    ext w
    simp
  rw [heq]
  exact PNP.FiniteAutomata.list_language_regular hS.toFinset.toList

/-- The set `Set.univ : Set (List Bool)` is infinite (witnessed by `List.replicate n true`). -/
theorem univ_list_bool_infinite : (Set.univ : Set (List Bool)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate n true) ?_ ?_
  · intro m n h
    have hlen := congrArg List.length h
    simpa using hlen
  · intro n
    trivial

/-- The regular languages `regDecFamily` form a superfinite family over `List Bool`. -/
theorem regDecFamily_isSuperfinite : IsSuperfinite regDecFamily.toLangFamily := by
  refine ⟨fun S hS => regDecFamily_contains_regular (finite_bitstring_language_regular hS),
    Set.univ, regDecFamily_contains_regular univ_language_regular, univ_list_bool_infinite,
    exists_text_for_countable _⟩

/-- **Regular Languages Fail `TxtEx` (`gold67_reg_not_txtex`):**
`REG` (the indexed family of all `DFA`-recognizable languages over `List Bool`) cannot be
identified in the limit from positive text alone, even non-computably. -/
theorem gold67_reg_not_txtex : ¬ TxtEx regDecFamily.toLangFamily :=
  gold67_superfinite_not_txtex regDecFamily_isSuperfinite

/-- **Regular Languages Are `InfEx`-Learnable (`gold67_reg_in_infex`):**
Because `regDecFamily` is an indexed decidable family, `enumInfLearner regDecFamily` identifies
every regular language in the limit from any informant. -/
theorem gold67_reg_in_infex : InfEx regDecFamily.toLangFamily :=
  gold67_indexed_decidable_infex regDecFamily

/-- Any family `F : LangFamily (List Bool)` containing every regular language fails `TxtEx`. -/
theorem gold67_any_reg_superset_not_txtex {F : LangFamily (List Bool)}
    (hreg : ∀ L : Language Bool, Language.IsRegular L → F.Contains L) :
    ¬ TxtEx F := by
  intro hTxt
  apply gold67_reg_not_txtex
  exact txtEx_of_subfamily (fun c => hreg _ (regDecFamily_isRegular c)) hTxt

/-! ## Section 5: Flagship Theorem 3 — Strict Text-vs.-Informant Separation -/

/-- **Flagship Theorem 3 — Strict Separation `TxtEx ⊊ InfEx`
(`gold67_txtex_strictly_below_infex`):**
Informant learning strictly subsumes positive-text learning:
1. Every `TxtEx`-learnable family is `InfEx`-learnable (`TxtEx ⊆ InfEx`).
2. `FIN ∪ {ℕ}` (`finUnionUnivNat`) lies in `InfEx \ TxtEx`.
3. `REG` (`regDecFamily`, exact enumeration of `Language.IsRegular` over `Bool`) lies in
   `InfEx \ TxtEx`. -/
theorem gold67_txtex_strictly_below_infex :
    (∀ (α : Type) (F : LangFamily α), TxtEx F → InfEx F) ∧
    (InfEx finUnionUnivNat.toLangFamily ∧ ¬ TxtEx finUnionUnivNat.toLangFamily) ∧
    ((∀ L : Language Bool, Language.IsRegular L ↔ regDecFamily.toLangFamily.Contains L) ∧
      InfEx regDecFamily.toLangFamily ∧ ¬ TxtEx regDecFamily.toLangFamily) :=
  ⟨fun _ _ h => gold67_txtex_implies_infex h,
   ⟨gold67_indexed_decidable_infex finUnionUnivNat, gold67_fin_union_univ_not_txtex⟩,
   ⟨regDecFamily_iff_isRegular, gold67_reg_in_infex, gold67_reg_not_txtex⟩⟩

end PNP.Gold67SuperfiniteAndInformantCore
