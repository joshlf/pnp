/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.MF71AutomataSuccinctnessCore
import PNP.GHS19DeBruijnFactorEulerCore

/-!
# State Complexity of Uniform-Length Languages

This module formalizes Theorem 6 and the two sharpness examples of Section 3 of D. Gabric,
Š. Holub, and J. Shallit, *Maximal state complexity and generalized de Bruijn words*, Information
and Computation 284 (2022), article 104689, `doi:10.1016/j.ic.2021.104689` (author version
`doi:10.48550/arXiv.1903.05442`).

The state complexity `sc(L)` of a regular language is the number of states of its minimal complete
deterministic automaton, that is, the number of distinct left quotients of `L`. For a language `L`
of `m` words of length `N` over a `k`-letter alphabet, with `r = ⌊log_k m⌋` and
`v = 1 + k + ⋯ + k^r`, the paper proves `sc(L) ≤ 2v + m (N - 2r - 1) + 1` whenever `N ≥ 3r + 1`,
and characterizes equality when `N > 3r + 1`.

## Main Definitions and Theorems

1. **State complexity (`stateComplexity`, `stateComplexity_le_dfaSize`,
   `exists_dfa_card_eq_stateComplexity`, `stateComplexity_isLeast`):** the number of left quotients
   is the least number of states of a deterministic automaton for the language, measured by
   `dfaSize` of the Meyer–Fischer succinctness module and bounded below by its Myhill–Nerode
   theorem.
2. **Level decomposition (`quotF`, `levelSet`, `qcount`, `stateComplexity_uniform`):** the left
   quotients of a uniform language of length `N` are the dead state together with the nonempty
   quotients by prefixes of each length `0 ≤ j ≤ N`, so `sc(L) = 1 + ∑_j q_j`.
3. **Counting lemmas (`qcount_le_takeCount`, `qcount_le_pow_add`, `qcount_eq_dropCount`,
   `qcount_eq_takeCount`):** `q_j` is at most the number of length-`j` prefixes; at most
   `k^{N-j} + (m - π_j)`, because every non-singleton quotient is paid for by words sharing a
   prefix; and it equals the number of suffixes (prefixes) of the complementary length as soon as
   prefixes (suffixes) determine the words of `L`.
4. **Theorem 6 (`ghs19_uniform_lang_state_complexity_bound`, `ghs19_uniform_lang_max_iff`):** the
   upper bound for `N ≥ 3r + 1` and the characterization of equality for `N > 3r + 1` by
   `σ_r = π_r = k^r` and `σ_{r+1} = π_{r+1} = m`.
5. **Kernel-computable state complexity (`wordCode`, `scOfCodes`, `scOfCodes_eq`):** encoding the
   words in base `k`, the left quotients of a uniform language are the nonzero digits, in base
   `2^{k^{N-j}}`, of a single characteristic bitmap, which makes `sc(L)` computable by definitional
   unfolding.
6. **Sharpness (`ghs19_fig3_state_complexity`, `ghs19_fig4_state_complexity`):** the six-word
   languages of Figures 3 and 4 show that the bound fails for `N = 3r` and that the
   characterization of equality fails for `N = 3r + 1`.
-/

namespace PNP.GHS19UniformLangStateCompCore

open PNP.GHS19DeBruijnFactorEulerCore
open PNP.MF71AutomataSuccinctnessCore (dfaSize)

/-! ## Section 1: State Complexity and Minimal Deterministic Automata -/

section StateComplexity

variable {α : Type}

/-- The state complexity `sc(L)` of a language: the number of its distinct left quotients (zero if
there are infinitely many). For a regular language this is the number of states of the minimal
complete deterministic automaton, see `stateComplexity_isLeast`. -/
noncomputable def stateComplexity (L : Language α) : ℕ :=
  (Set.range L.leftQuotient).ncard

/-- Every deterministic automaton accepting `L` has at least `sc(L)` states. The words leading to
distinct left quotients are pairwise distinguishable, so this is the Myhill–Nerode lower bound of
the Meyer–Fischer succinctness module. -/
theorem stateComplexity_le_dfaSize {Q : Type} [Fintype Q] {L : Language α} (D : DFA α Q)
    (hD : D.accepts = L) : stateComplexity L ≤ dfaSize D := by
  classical
  have hfin : (Set.range L.leftQuotient).Finite :=
    Language.IsRegular.finite_range_leftQuotient ⟨Q, inferInstance, D, hD⟩
  have : Fintype (Set.range L.leftQuotient) := hfin.fintype
  have hw : ∀ i : Set.range L.leftQuotient, ∃ x, L.leftQuotient x = i.1 := fun i => i.2
  choose w hw using hw
  have hbound := PNP.MF71AutomataSuccinctnessCore.myhill_nerode_dfa_card_lower_bound L D hD w
    (by
      intro i j hij
      have hne : L.leftQuotient (w i) ≠ L.leftQuotient (w j) := by
        rw [hw, hw]
        exact fun h => hij (Subtype.ext h)
      by_contra hcon
      apply hne
      ext z
      have hz := not_exists.mp hcon z
      simp only [Language.mem_leftQuotient]
      tauto)
  rwa [stateComplexity, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- If `L` has finitely many left quotients, the automaton of left quotients accepts `L` with
exactly `sc(L)` states. -/
theorem exists_dfa_card_eq_stateComplexity (L : Language α)
    (hfin : (Set.range L.leftQuotient).Finite) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), D.accepts = L ∧ dfaSize D = stateComplexity L := by
  have : Fintype (Set.range L.leftQuotient) := hfin.fintype
  refine ⟨Set.range L.leftQuotient, inferInstance, L.toDFA, L.accepts_toDFA, ?_⟩
  rw [dfaSize, stateComplexity, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- For a language with finitely many left quotients, `sc(L)` is the least number of states of a
deterministic automaton accepting `L`. -/
theorem stateComplexity_isLeast (L : Language α) (hfin : (Set.range L.leftQuotient).Finite) :
    IsLeast { n | ∃ (Q : Type) (_ : Fintype Q) (D : DFA α Q), D.accepts = L ∧ dfaSize D = n }
      (stateComplexity L) := by
  refine ⟨exists_dfa_card_eq_stateComplexity L hfin, ?_⟩
  rintro n ⟨Q, _, D, hD, rfl⟩
  exact stateComplexity_le_dfaSize D hD

end StateComplexity

/-! ## Section 2: Left Quotients of a Finite Uniform-Length Language -/

section Quotients

variable {α : Type} [DecidableEq α]

/-- The language of a finite set of words. -/
def langOf (L : Finset (List α)) : Language α :=
  { w | w ∈ L }

/-- The left quotient `p⁻¹L = { s | p s ∈ L }` of a finite language, as a finite set. -/
def quotF (L : Finset (List α)) (p : List α) : Finset (List α) :=
  (L.filter fun w => p <+: w).image (List.drop p.length)

/-- Membership in the finite left quotient. -/
theorem mem_quotF {L : Finset (List α)} {p s : List α} : s ∈ quotF L p ↔ p ++ s ∈ L := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hwL, hpw⟩ := Finset.mem_filter.mp hw
    rwa [List.prefix_iff_eq_append.mp hpw]
  · intro h
    exact Finset.mem_image.mpr
      ⟨p ++ s, Finset.mem_filter.mpr ⟨h, List.prefix_append p s⟩, by simp⟩

/-- The left quotient of the language of `L` is the language of the finite left quotient. -/
theorem leftQuotient_langOf (L : Finset (List α)) (p : List α) :
    (langOf L).leftQuotient p = langOf (quotF L p) := by
  ext s
  simp only [Language.mem_leftQuotient]
  exact mem_quotF.symm

omit [DecidableEq α] in
/-- Distinct finite sets of words have distinct languages. -/
theorem langOf_injective : Function.Injective (langOf : Finset (List α) → Language α) := by
  intro A B h
  ext w
  exact Set.ext_iff.mp h w

/-- The state complexity of a finite language is the number of its distinct finite quotients. -/
theorem stateComplexity_langOf (L : Finset (List α)) :
    stateComplexity (langOf L) = (Set.range (quotF L)).ncard := by
  have h : Set.range (langOf L).leftQuotient = langOf '' Set.range (quotF L) := by
    ext Q
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, leftQuotient_langOf]
  rw [stateComplexity, h, Set.ncard_image_of_injective _ langOf_injective]

/-- The set of distinct left quotients of `L` by the length-`j` prefixes of its words: the states
at depth `j` of the minimal automaton, not counting the dead state. -/
def levelSet (L : Finset (List α)) (j : ℕ) : Finset (Finset (List α)) :=
  (L.image (List.take j)).image (quotF L)

/-- The number `q_j` of states at depth `j` of the minimal automaton of a uniform language. -/
def qcount (L : Finset (List α)) (j : ℕ) : ℕ :=
  (levelSet L j).card

/-- The remainder of a word of `L` after its length-`j` prefix lies in the quotient by that
prefix. -/
theorem drop_mem_quotF_take {L : Finset (List α)} {w : List α} (hw : w ∈ L) (j : ℕ) :
    List.drop j w ∈ quotF L (List.take j w) :=
  mem_quotF.mpr (by rwa [List.take_append_drop])

/-- Every state at depth `j` is a nonempty set of words. -/
theorem nonempty_of_mem_levelSet {L : Finset (List α)} {j : ℕ} {Q : Finset (List α)}
    (hQ : Q ∈ levelSet L j) : Q.Nonempty := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨_, drop_mem_quotF_take hw j⟩

/-- The words of a state at depth `j ≤ N` of a uniform language of length `N` have length
`N - j`. -/
theorem length_of_mem_levelSet {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) {Q : Finset (List α)} (hQ : Q ∈ levelSet L j) {s : List α} (hs : s ∈ Q) :
    s.length = N - j := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  have h1 := hL _ (mem_quotF.mp hs)
  have h2 := hL w hw
  simp only [List.length_append, List.length_take] at h1
  omega

/-- The left quotients of a uniform language of length `N` are the empty set (the dead state) and
the states at the depths `0 ≤ j ≤ N`. -/
theorem range_quotF [Nonempty α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) :
    Set.range (quotF L) =
      ↑(insert (∅ : Finset (List α)) ((Finset.range (N + 1)).biUnion (levelSet L))) := by
  ext Q
  rw [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, rfl⟩
    rcases Finset.eq_empty_or_nonempty (quotF L p) with h | ⟨s, hs⟩
    · exact Or.inl h
    · right
      have hps := mem_quotF.mp hs
      have hlen := hL _ hps
      rw [List.length_append] at hlen
      refine ⟨p.length, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_image.mpr ⟨p ++ s, hps, by simp⟩, rfl⟩
  · rintro (rfl | ⟨j, -, hQ⟩)
    · obtain ⟨a⟩ := ‹Nonempty α›
      refine ⟨List.replicate (N + 1) a, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have hlen := hL _ (mem_quotF.mp hs)
      simp only [List.length_append, List.length_replicate] at hlen
      omega
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hQ
      exact ⟨p, rfl⟩

/-- **Level decomposition of the minimal automaton.** For a uniform language of length `N` over a
nonempty alphabet, `sc(L) = 1 + ∑_{j=0}^{N} q_j`: one dead state plus the states at each depth. -/
theorem stateComplexity_uniform [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) :
    stateComplexity (langOf L) = 1 + ∑ j ∈ Finset.range (N + 1), qcount L j := by
  have hnot : (∅ : Finset (List α)) ∉ (Finset.range (N + 1)).biUnion (levelSet L) := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    exact (nonempty_of_mem_levelSet hj).ne_empty rfl
  have hdisj : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint (levelSet L) := by
    intro j hj j' hj' hjj'
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    obtain ⟨s, hs⟩ := nonempty_of_mem_levelSet hQ
    rw [Finset.mem_coe, Finset.mem_range] at hj hj'
    have h1 := length_of_mem_levelSet hL (by omega) hQ hs
    have h2 := length_of_mem_levelSet hL (by omega) hQ' hs
    omega
  rw [stateComplexity_langOf, range_quotF hL, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj, Nat.add_comm]
  rfl

/-- A uniform language over a nonempty alphabet has finitely many left quotients; in particular it
is regular and `stateComplexity_isLeast` applies to it. -/
theorem finite_range_leftQuotient_uniform [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) : (Set.range (langOf L).leftQuotient).Finite := by
  have h : Set.range (langOf L).leftQuotient = langOf '' Set.range (quotF L) := by
    ext Q
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, leftQuotient_langOf]
  rw [h, range_quotF hL]
  exact (Finset.finite_toSet _).image _

/-- For a word `w` of a uniform language and `j ≤ N`, the quotient by the length-`j` prefix of `w`
consists of the remainders of the words of `L` sharing that prefix. -/
theorem quotF_take_eq {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ} (hj : j ≤ N)
    {w : List α} (hw : w ∈ L) :
    quotF L (List.take j w) =
      (L.filter fun v => List.take j v = List.take j w).image (List.drop j) := by
  have hlen : (List.take j w).length = j := by simp [hL w hw, hj]
  unfold quotF
  rw [hlen]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [List.prefix_iff_eq_take, hlen]
  exact eq_comm

/-- The sizes of the quotients by the length-`j` prefixes add up to the number of words. -/
theorem sum_card_quotF {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) : ∑ p ∈ L.image (List.take j), (quotF L p).card = L.card := by
  rw [Finset.card_eq_sum_card_image (List.take j) L]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  rw [quotF_take_eq hL hj hw, Finset.card_image_of_injOn]
  intro v hv v' hv' h
  rw [Finset.mem_coe, Finset.mem_filter] at hv hv'
  have h' : List.drop j v = List.drop j v' := h
  rw [← List.take_append_drop j v, ← List.take_append_drop j v', hv.2, hv'.2, h']

/-- Every quotient by a prefix of a word of `L` is nonempty. -/
theorem one_le_card_quotF {L : Finset (List α)} {j : ℕ} {p : List α}
    (hp : p ∈ L.image (List.take j)) : 1 ≤ (quotF L p).card := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.card_pos.mpr ⟨_, drop_mem_quotF_take hw j⟩

/-- The total excess of the quotients at depth `j` over singletons is the number `m - π_j` of
words of `L` that are not determined by their length-`j` prefix. -/
theorem sum_card_quotF_sub_one {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) :
    ∑ p ∈ L.image (List.take j), ((quotF L p).card - 1) = L.card - takeCount L j := by
  have h1 := sum_card_quotF hL hj
  have h2 : ∑ p ∈ L.image (List.take j), ((quotF L p).card - 1) + (L.image (List.take j)).card =
      ∑ p ∈ L.image (List.take j), (quotF L p).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (one_le_card_quotF hp)
  unfold takeCount
  omega

/-- There are at most as many states at depth `j` as length-`j` prefixes. -/
theorem qcount_le_takeCount (L : Finset (List α)) (j : ℕ) : qcount L j ≤ takeCount L j :=
  Finset.card_image_le

/-- **The trade-off between the late levels and the middle levels.** At depth `j ≤ N` there are
at most `k^{N-j}` singleton states, and every other state is the quotient of a prefix shared by
several words of `L`, so `q_j ≤ k^{N-j} + (m - π_j)`. Two distinct states sharing a still shorter
prefix only make the right-hand side larger. -/
theorem qcount_le_pow_add [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N)
    {j : ℕ} (hj : j ≤ N) :
    qcount L j ≤ Fintype.card α ^ (N - j) + (L.card - takeCount L j) := by
  classical
  have h1 : ((levelSet L j).filter fun Q => Q.card = 1).card ≤ Fintype.card α ^ (N - j) := by
    rw [← card_wordsOfLen]
    have hsub : ((levelSet L j).filter fun Q => Q.card = 1) ⊆
        (wordsOfLen α (N - j)).image fun s => ({s} : Finset (List α)) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.mp hQ
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hQ2
      exact Finset.mem_image.mpr ⟨s, mem_wordsOfLen.mpr
        (length_of_mem_levelSet hL hj hQ1 (Finset.mem_singleton_self s)), rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : ((levelSet L j).filter fun Q => ¬Q.card = 1).card ≤ L.card - takeCount L j := by
    rw [← sum_card_quotF_sub_one hL hj]
    have hsub : ((levelSet L j).filter fun Q => ¬Q.card = 1) ⊆
        ((L.image (List.take j)).filter fun p => ¬(quotF L p).card = 1).image (quotF L) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.mp hQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ1
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hQ2⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun p hp => ?_
    have := one_le_card_quotF hp
    split_ifs with h <;> omega
  have h3 := Finset.card_filter_add_card_filter_not (s := levelSet L j)
    (p := fun Q => Q.card = 1)
  unfold qcount
  omega

/-- If the length-`j` prefixes determine the words of `L`, then every state at depth `j` is a
singleton and `q_j` is the number of distinct remainders, that is, of suffixes of length
`N - j`. -/
theorem qcount_eq_dropCount {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) (h : takeCount L j = L.card) : qcount L j = dropCount L j := by
  have hone : ∀ p ∈ L.image (List.take j), (quotF L p).card = 1 := by
    intro p hp
    have hsum := sum_card_quotF_sub_one hL hj
    rw [h, Nat.sub_self, Finset.sum_eq_zero_iff] at hsum
    have h1 := hsum p hp
    have h2 := one_le_card_quotF hp
    omega
  have hlev : levelSet L j =
      (L.image (List.drop j)).image fun s => ({s} : Finset (List α)) := by
    unfold levelSet
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun w hw => ?_
    simp only [Function.comp_apply]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hone _ (Finset.mem_image_of_mem _ hw))
    have hmem : List.drop j w ∈ quotF L (List.take j w) := drop_mem_quotF_take hw j
    rw [hs] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  rw [qcount, hlev, Finset.card_image_of_injective _ Finset.singleton_injective]
  rfl

/-- If the suffixes of length `N - j` determine the words of `L`, then distinct length-`j`
prefixes have disjoint, hence distinct, quotients and `q_j` is the number of length-`j`
prefixes. -/
theorem qcount_eq_takeCount {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) (h : dropCount L j = L.card) : qcount L j = takeCount L j := by
  have hinj : Set.InjOn (List.drop j) (↑L : Set (List α)) := Finset.card_image_iff.mp h
  unfold qcount levelSet takeCount
  apply Finset.card_image_of_injOn
  intro p hp p' hp' hpp'
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp')
  have hmem : List.drop j w ∈ quotF L (List.take j w') := hpp' ▸ drop_mem_quotF_take hw j
  have hv : List.take j w' ++ List.drop j w ∈ L := mem_quotF.mp hmem
  have hlen : (List.take j w').length = j := by simp [hL w' hw', hj]
  have hvw : List.take j w' ++ List.drop j w = w := hinj hv hw (List.drop_left' hlen)
  have htake : List.take j (List.take j w' ++ List.drop j w) = List.take j w' :=
    List.take_left' hlen
  rw [hvw] at htake
  exact htake

/-- Taking prefixes of the full length does not identify any words. -/
theorem takeCount_self {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) :
    takeCount L N = L.card := by
  have himg : L.image (List.take N) = L.image id :=
    Finset.image_congr fun w hw => List.take_of_length_le (hL w hw).le
  unfold takeCount
  rw [himg, Finset.image_id]

/-- Deleting all `N` letters leaves only the empty word. -/
theorem dropCount_self {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) (hne : L.Nonempty) :
    dropCount L N = 1 := by
  have himg : L.image (List.drop N) = L.image fun _ => ([] : List α) :=
    Finset.image_congr fun w hw => List.drop_of_length_le (hL w hw).le
  unfold dropCount
  rw [himg]
  obtain ⟨w, hw⟩ := hne
  exact Finset.card_eq_one.mpr ⟨[], Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, fun s hs => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
      rfl⟩⟩

end Quotients

/-! ## Section 3: Theorem 6 -/

section Theorem6

variable {α : Type} [DecidableEq α]

/-- The number `v = 1 + k + k^2 + ⋯ + k^r` of words of length at most `r`. -/
def geomV (k r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), k ^ i

/-- Reading the geometric sum from the top: `v = (k^r + k^{r-1} + ⋯ + k) + 1`. -/
theorem geomV_eq_reflect (k r : ℕ) : geomV k r = ∑ j ∈ Finset.range r, k ^ (r - j) + 1 := by
  unfold geomV
  rw [Finset.sum_range_succ', pow_zero, ← Finset.sum_range_reflect (fun i => k ^ (i + 1)) r]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  congr 1
  omega

/-- The upper bound `2v + m (N - 2r - 1) + 1` of Theorem 6 for a language of `m` words of length
`N` over `k` letters, where `r = ⌊log_k m⌋` and `v = 1 + k + ⋯ + k^r`. -/
def uniformBound (k N m : ℕ) : ℕ :=
  2 * geomV k (Nat.log k m) + m * (N - 2 * Nat.log k m - 1) + 1

/-- Splitting the depths `0, …, N` into the low depths `0, …, r`, the middle depths
`r + 1, …, N - r - 1`, the high depths `N - r, …, N - 1`, and the final depth `N`. -/
theorem sum_range_split {N r : ℕ} (hN : 2 * r + 1 ≤ N) (q : ℕ → ℕ) :
    ∑ j ∈ Finset.range (N + 1), q j =
      ∑ j ∈ Finset.range (r + 1), q j + ∑ j ∈ Finset.range (N - 2 * r - 1), q (r + 1 + j) +
        ∑ j ∈ Finset.range r, q (N - r + j) + q N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * r + 1 + M := ⟨N - (2 * r + 1), by omega⟩
  have e1 : 2 * r + 1 + M = r + 1 + M + r := by ring
  have e2 : 2 * r + 1 + M - 2 * r - 1 = M := by omega
  rw [Finset.sum_range_succ, e2]
  congr 1
  conv_lhs => rw [e1]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  omega

/-- A low depth `j` has at most `k^j` states. -/
theorem qcount_low_le [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) {j : ℕ}
    (hj : j ≤ N) : qcount L j ≤ Fintype.card α ^ j :=
  (qcount_le_takeCount L j).trans (takeCount_le_pow hL hj)

/-- A middle depth `j ≤ i` has at most `π_i` states. -/
theorem qcount_mid_le (L : Finset (List α)) {i j : ℕ} (hij : j ≤ i) :
    qcount L j ≤ takeCount L i :=
  (qcount_le_takeCount L j).trans (takeCount_mono L hij)

/-- A high depth `j ≥ i` has at most `k^{N-j} + (m - π_i)` states. -/
theorem qcount_high_le [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    qcount L j ≤ Fintype.card α ^ (N - j) + (L.card - takeCount L i) := by
  have h1 := qcount_le_pow_add hL hj
  have h2 := takeCount_mono L hij
  omega

/-- The final depth `N` has at most one state. -/
theorem qcount_last_le [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) :
    qcount L N ≤ 1 := by
  have h1 := qcount_le_pow_add hL (le_refl N)
  rw [takeCount_self hL, Nat.sub_self, pow_zero] at h1
  omega

/-- **Theorem 6, upper bound with defect.** Let `L` be uniform of length `N` and `3r + 1 ≤ N`.
With `d = m - π_{N-r-1}` the number of words not determined by their prefix of length `N - r - 1`,
`sc(L) + d (N - 3r - 1) ≤ 2v + m (N - 2r - 1) + 1`. The low depths contribute at most `v` states,
each of the `N - 2r - 1` middle depths at most `m - d`, the high depth `N - ℓ` at most `k^ℓ + d`,
and the final depth and the dead state one each. -/
theorem stateComplexity_add_defect_le [Fintype α] [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) {r : ℕ} (hN : 3 * r + 1 ≤ N) :
    stateComplexity (langOf L) + (L.card - takeCount L (N - r - 1)) * (N - 3 * r - 1) ≤
      2 * geomV (Fintype.card α) r + L.card * (N - 2 * r - 1) + 1 := by
  have hA : ∑ j ∈ Finset.range (r + 1), qcount L j ≤ geomV (Fintype.card α) r :=
    Finset.sum_le_sum fun j hj => qcount_low_le hL (by
      have := Finset.mem_range.mp hj
      omega)
  have hM : ∑ j ∈ Finset.range (N - 2 * r - 1), qcount L (r + 1 + j) ≤
      ∑ _j ∈ Finset.range (N - 2 * r - 1), takeCount L (N - r - 1) :=
    Finset.sum_le_sum fun j hj => qcount_mid_le L (by
      have := Finset.mem_range.mp hj
      omega)
  have hT : ∑ j ∈ Finset.range r, qcount L (N - r + j) ≤
      ∑ j ∈ Finset.range r,
        (Fintype.card α ^ (r - j) + (L.card - takeCount L (N - r - 1))) :=
    Finset.sum_le_sum fun j hj => by
      have hjr := Finset.mem_range.mp hj
      have h := qcount_high_le hL (i := N - r - 1) (j := N - r + j) (by omega) (by omega)
      rwa [show N - (N - r + j) = r - j by omega] at h
  have hlast := qcount_last_le hL
  have htc := takeCount_le_card L (N - r - 1)
  have hv := geomV_eq_reflect (Fintype.card α) r
  rw [stateComplexity_uniform hL, sum_range_split (by omega : 2 * r + 1 ≤ N)]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hM
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hT
  obtain ⟨e, he⟩ : ∃ e, N - 2 * r - 1 = r + e := ⟨N - 3 * r - 1, by omega⟩
  have he' : N - 3 * r - 1 = e := by omega
  rw [he] at hM ⊢
  rw [he']
  generalize hd : L.card - takeCount L (N - r - 1) = d at hT ⊢
  have hcard : L.card = takeCount L (N - r - 1) + d := by omega
  rw [hcard]
  nlinarith [hA, hM, hT, hlast, hv]

/-- **Theorem 6 (upper bound).** Let `Σ` be an alphabet of cardinality `k ≥ 2`, let `L ⊆ Σ^N` have
`m` words, and let `r = ⌊log_k m⌋` and `v = 1 + k + ⋯ + k^r`. If `N ≥ 3r + 1`, then
`sc(L) ≤ 2v + m (N - 2r - 1) + 1`. (For the empty language the convention `⌊log_k 0⌋ = 0` keeps the
statement true, so no nonemptiness hypothesis is needed here.) -/
theorem ghs19_uniform_lang_state_complexity_bound [Fintype α] (hk : 2 ≤ Fintype.card α)
    {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N)
    (hN : 3 * Nat.log (Fintype.card α) L.card + 1 ≤ N) :
    stateComplexity (langOf L) ≤ uniformBound (Fintype.card α) N L.card := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact (Nat.le_add_right _ _).trans (stateComplexity_add_defect_le hL hN)

/-- **Theorem 6 (sufficiency of the two conditions).** Let `L` be a nonempty uniform language of
length `N ≥ 2r + 1`. If every word of length `r` is both a prefix and a suffix of `L`
(`σ_r = π_r = k^r`) and the prefixes and the suffixes of length `r + 1` determine the words of `L`
(`σ_{r+1} = π_{r+1} = m`), then `sc(L) = 2v + m (N - 2r - 1) + 1` exactly. -/
theorem stateComplexity_eq_of_saturated [Fintype α] [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) (hne : L.Nonempty) {r : ℕ} (hN : 2 * r + 1 ≤ N)
    (ha1 : dropCount L (N - r) = Fintype.card α ^ r)
    (ha2 : takeCount L r = Fintype.card α ^ r)
    (hb1 : dropCount L (N - (r + 1)) = L.card) (hb2 : takeCount L (r + 1) = L.card) :
    stateComplexity (langOf L) =
      2 * geomV (Fintype.card α) r + L.card * (N - 2 * r - 1) + 1 := by
  have hdrop : ∀ j, j ≤ N - (r + 1) → dropCount L j = L.card := fun j hj =>
    le_antisymm (dropCount_le_card L j) (hb1 ▸ dropCount_anti L hj)
  have htake : ∀ j, r + 1 ≤ j → takeCount L j = L.card := fun j hj =>
    le_antisymm (takeCount_le_card L j) (hb2 ▸ takeCount_mono L hj)
  have hA : ∑ j ∈ Finset.range (r + 1), qcount L j = geomV (Fintype.card α) r := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ r := by
      have := Finset.mem_range.mp hj
      omega
    rw [qcount_eq_takeCount hL (by omega) (hdrop j (by omega)),
      takeCount_eq_pow_of_le hL (by omega) ha2 hj']
  have hM : ∑ j ∈ Finset.range (N - 2 * r - 1), qcount L (r + 1 + j) =
      (N - 2 * r - 1) * L.card := by
    rw [Finset.sum_congr rfl (g := fun _ => L.card), Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    intro j hj
    have := Finset.mem_range.mp hj
    rw [qcount_eq_takeCount hL (by omega) (hdrop _ (by omega)), htake _ (by omega)]
  have hT : ∑ j ∈ Finset.range r, qcount L (N - r + j) =
      ∑ j ∈ Finset.range r, Fintype.card α ^ (r - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [qcount_eq_dropCount hL (by omega) (htake _ (by omega)),
      show N - r + j = N - (r - j) by omega,
      dropCount_eq_pow_of_le hL (by omega) ha1 (by omega)]
  have hlast : qcount L N = 1 := by
    rw [qcount_eq_dropCount hL le_rfl (takeCount_self hL), dropCount_self hL hne]
  have hv := geomV_eq_reflect (Fintype.card α) r
  rw [stateComplexity_uniform hL, sum_range_split hN, hA, hM, hT, hlast, Nat.mul_comm L.card]
  generalize (N - 2 * r - 1) * L.card = X
  omega

/-- **Theorem 6 (necessity of the two conditions).** Let `L` be a nonempty uniform language of
length `N > 3r + 1` attaining `sc(L) = 2v + m (N - 2r - 1) + 1`. Then `σ_r = π_r = k^r` and
`σ_{r+1} = π_{r+1} = m`. The defect `d` vanishes, so all words are determined by their prefix of
length `N - r - 1`; every depth then has the maximal number of states, and at depth `N - r - 1`
the `m` distinct singleton states exhibit `m` distinct suffixes of length `r + 1`. -/
theorem saturated_of_stateComplexity_eq [Fintype α] [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) (hne : L.Nonempty) {r : ℕ} (hN : 3 * r + 1 < N)
    (h : stateComplexity (langOf L) =
      2 * geomV (Fintype.card α) r + L.card * (N - 2 * r - 1) + 1) :
    (dropCount L (N - r) = Fintype.card α ^ r ∧ takeCount L r = Fintype.card α ^ r) ∧
      (dropCount L (N - (r + 1)) = L.card ∧ takeCount L (r + 1) = L.card) := by
  have hdef := stateComplexity_add_defect_le hL (r := r) (by omega)
  have htc := takeCount_le_card L (N - r - 1)
  have hd0 : takeCount L (N - r - 1) = L.card := by
    by_contra hne'
    have hpos : 0 < (L.card - takeCount L (N - r - 1)) * (N - 3 * r - 1) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have htake : ∀ j, N - r - 1 ≤ j → takeCount L j = L.card := fun j hj =>
    le_antisymm (takeCount_le_card L j) (hd0 ▸ takeCount_mono L hj)
  -- the termwise bounds, with the defect equal to zero
  have hAle : ∀ j ∈ Finset.range (r + 1), qcount L j ≤ Fintype.card α ^ j := fun j hj =>
    qcount_low_le hL (by
      have := Finset.mem_range.mp hj
      omega)
  have hMle : ∀ j ∈ Finset.range (N - 2 * r - 1), qcount L (r + 1 + j) ≤ L.card := fun j hj =>
    hd0 ▸ qcount_mid_le L (by
      have := Finset.mem_range.mp hj
      omega)
  have hTle : ∀ j ∈ Finset.range r, qcount L (N - r + j) ≤ Fintype.card α ^ (r - j) :=
    fun j hj => by
      have hjr := Finset.mem_range.mp hj
      have h1 := qcount_high_le hL (i := N - r - 1) (j := N - r + j) (by omega) (by omega)
      rw [show N - (N - r + j) = r - j by omega, hd0, Nat.sub_self, Nat.add_zero] at h1
      exact h1
  have hlast := qcount_last_le hL
  have hA := Finset.sum_le_sum hAle
  have hM := Finset.sum_le_sum hMle
  have hT := Finset.sum_le_sum hTle
  have hv := geomV_eq_reflect (Fintype.card α) r
  rw [stateComplexity_uniform hL, sum_range_split (by omega : 2 * r + 1 ≤ N)] at h
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hM
  have hgeom : geomV (Fintype.card α) r = ∑ j ∈ Finset.range (r + 1), Fintype.card α ^ j := rfl
  rw [Nat.mul_comm L.card] at h
  have hAeq : ∑ j ∈ Finset.range (r + 1), qcount L j =
      ∑ j ∈ Finset.range (r + 1), Fintype.card α ^ j := by
    generalize (N - 2 * r - 1) * L.card = X at h hM
    omega
  have hMeq : ∑ j ∈ Finset.range (N - 2 * r - 1), qcount L (r + 1 + j) =
      ∑ _j ∈ Finset.range (N - 2 * r - 1), L.card := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize (N - 2 * r - 1) * L.card = X at h hM ⊢
    omega
  have hTeq : ∑ j ∈ Finset.range r, qcount L (N - r + j) =
      ∑ j ∈ Finset.range r, Fintype.card α ^ (r - j) := by
    generalize (N - 2 * r - 1) * L.card = X at h hM
    omega
  have hAt := (Finset.sum_eq_sum_iff_of_le hAle).mp hAeq
  have hMt := (Finset.sum_eq_sum_iff_of_le hMle).mp hMeq
  have hTt := (Finset.sum_eq_sum_iff_of_le hTle).mp hTeq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, Nat.sub_zero, pow_zero]
      exact dropCount_self hL hne
    · have h1 := hTt 0 (Finset.mem_range.mpr hrpos)
      rw [Nat.add_zero, Nat.sub_zero, qcount_eq_dropCount hL (by omega) (htake _ (by omega))] at h1
      exact h1
  · have h1 := hAt r (Finset.mem_range.mpr (by omega))
    exact le_antisymm (takeCount_le_pow hL (by omega)) (h1 ▸ qcount_le_takeCount L r)
  · have h1 := hMt (N - 2 * r - 2) (Finset.mem_range.mpr (by omega))
    rw [show r + 1 + (N - 2 * r - 2) = N - (r + 1) by omega,
      qcount_eq_dropCount hL (by omega) (htake _ (by omega))] at h1
    exact h1
  · have h1 := hMt 0 (Finset.mem_range.mpr (by omega))
    rw [Nat.add_zero] at h1
    exact le_antisymm (takeCount_le_card L _) (h1 ▸ qcount_le_takeCount L (r + 1))

/-- **Theorem 6 (characterization of equality).** Let `Σ` be an alphabet of cardinality `k ≥ 2`,
let `L ⊆ Σ^N` be nonempty with `m` words, and let `r = ⌊log_k m⌋`. If `N > 3r + 1`, then
`sc(L) = 2v + m (N - 2r - 1) + 1` if and only if (a) `σ_r(L) = π_r(L) = k^r` and
(b) `σ_{r+1}(L) = π_{r+1}(L) = m`. Here `σ_i(L)` is the number `dropCount L (N - i)` of suffixes of
length `i` and `π_i(L)` is the number `takeCount L i` of prefixes of length `i`. -/
theorem ghs19_uniform_lang_max_iff [Fintype α] (hk : 2 ≤ Fintype.card α)
    {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) (hne : L.Nonempty)
    (hN : 3 * Nat.log (Fintype.card α) L.card + 1 < N) :
    stateComplexity (langOf L) = uniformBound (Fintype.card α) N L.card ↔
      (dropCount L (N - Nat.log (Fintype.card α) L.card) =
          Fintype.card α ^ Nat.log (Fintype.card α) L.card ∧
        takeCount L (Nat.log (Fintype.card α) L.card) =
          Fintype.card α ^ Nat.log (Fintype.card α) L.card) ∧
      (dropCount L (N - (Nat.log (Fintype.card α) L.card + 1)) = L.card ∧
        takeCount L (Nat.log (Fintype.card α) L.card + 1) = L.card) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact ⟨saturated_of_stateComplexity_eq hL hne hN, fun ⟨⟨a1, a2⟩, b1, b2⟩ =>
    stateComplexity_eq_of_saturated hL hne (by omega) a1 a2 b1 b2⟩

end Theorem6

/-! ## Section 4: Kernel-Computable State Complexity -/

section Codes

/-- The big-endian base-`k` code of a word over the alphabet `{0, …, k-1}`: the first letter is the
most significant digit. -/
def wordCode (k : ℕ) : List (Fin k) → ℕ
  | [] => 0
  | a :: w => a.val * k ^ w.length + wordCode k w

/-- The code of a word of length `n` is below `k^n`. -/
theorem wordCode_lt (k : ℕ) (w : List (Fin k)) : wordCode k w < k ^ w.length := by
  induction w with
  | nil => simp [wordCode]
  | cons a w ih =>
    simp only [wordCode, List.length_cons, pow_succ]
    have ha := a.isLt
    calc a.val * k ^ w.length + wordCode k w < a.val * k ^ w.length + k ^ w.length := by omega
      _ = (a.val + 1) * k ^ w.length := by ring
      _ ≤ k * k ^ w.length := Nat.mul_le_mul_right _ ha
      _ = k ^ w.length * k := Nat.mul_comm _ _

/-- The code of a concatenation: the prefix supplies the high digits. -/
theorem wordCode_append (k : ℕ) (u v : List (Fin k)) :
    wordCode k (u ++ v) = wordCode k u * k ^ v.length + wordCode k v := by
  induction u with
  | nil => simp [wordCode]
  | cons a u ih =>
    simp only [List.cons_append, wordCode, List.length_append, ih, pow_add]
    ring

/-- Words of equal length with equal codes are equal. -/
theorem wordCode_inj (k : ℕ) {u v : List (Fin k)} (hlen : u.length = v.length)
    (h : wordCode k u = wordCode k v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      simp only [wordCode, hlen'] at h
      have hu := wordCode_lt k u
      have hv := wordCode_lt k v
      rw [hlen'] at hu
      have hK : 0 < k ^ v.length := by omega
      have hab : a.val = b.val := by
        have h1 := congrArg (fun n => n / k ^ v.length) h
        simp only [Nat.mul_comm _ (k ^ v.length), Nat.mul_add_div hK, Nat.div_eq_of_lt hu,
          Nat.div_eq_of_lt hv, Nat.add_zero] at h1
        exact h1
      have huv : wordCode k u = wordCode k v := by
        rw [hab] at h
        omega
      rw [Fin.ext hab, ih hlen' huv]

/-- Dividing the code of a word of length `N` by `k^{N-j}` gives the code of its length-`j`
prefix. -/
theorem wordCode_div (k : ℕ) {w : List (Fin k)} {N : ℕ} (hw : w.length = N) (j : ℕ) :
    wordCode k w / k ^ (N - j) = wordCode k (w.take j) := by
  have h := wordCode_append k (w.take j) (w.drop j)
  rw [List.take_append_drop, List.length_drop, hw] at h
  have hlt := wordCode_lt k (w.drop j)
  rw [List.length_drop, hw] at hlt
  have hK : 0 < k ^ (N - j) := by omega
  rw [h, Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- Reducing the code of a word of length `N` modulo `k^{N-j}` gives the code of what remains
after its length-`j` prefix. -/
theorem wordCode_mod (k : ℕ) {w : List (Fin k)} {N : ℕ} (hw : w.length = N) (j : ℕ) :
    wordCode k w % k ^ (N - j) = wordCode k (w.drop j) := by
  have h := wordCode_append k (w.take j) (w.drop j)
  rw [List.take_append_drop, List.length_drop, hw] at h
  have hlt := wordCode_lt k (w.drop j)
  rw [List.length_drop, hw] at hlt
  rw [h, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The characteristic bitmap of a list of codes: the bitwise disjunction of the powers `2^c`. The
definition uses the primitive recursor so that it unfolds efficiently in the kernel. -/
noncomputable def bitmapOf (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun y _ ih => Nat.lor (Nat.pow 2 y) ih) l

/-- Bit `b` of the characteristic bitmap is set exactly when `b` is one of the codes. -/
theorem testBit_bitmapOf (l : List ℕ) (b : ℕ) : (bitmapOf l).testBit b = true ↔ b ∈ l := by
  induction l with
  | nil => simp [bitmapOf]
  | cons y t ih =>
    have hcons : bitmapOf (y :: t) = 2 ^ y ||| bitmapOf t := rfl
    rw [hcons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq]
    exact or_congr_left eq_comm

/-- Kernel-friendly membership test for natural numbers. -/
noncomputable def anyEqNat (x : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => or (Nat.beq x y) ih) l

/-- `anyEqNat` decides membership. -/
theorem anyEqNat_eq_true {x : ℕ} {l : List ℕ} : anyEqNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [anyEqNat]
  | cons y t ih =>
    have hcons : anyEqNat x (y :: t) = (Nat.beq x y || anyEqNat x t) := rfl
    have hb : Nat.beq x y = true ↔ x = y :=
      ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩
    rw [hcons, Bool.or_eq_true, ih, hb, List.mem_cons]

/-- Kernel-friendly count of the distinct entries of a list of natural numbers. -/
noncomputable def distinctCount (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x t ih => cond (anyEqNat x t) ih (Nat.succ ih)) l

/-- `distinctCount` is the cardinality of the set of entries. -/
theorem distinctCount_eq (l : List ℕ) : distinctCount l = l.toFinset.card := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hcons : distinctCount (x :: t) =
        cond (anyEqNat x t) (distinctCount t) (Nat.succ (distinctCount t)) := rfl
    rw [hcons, List.toFinset_cons, ih]
    by_cases hx : x ∈ t
    · rw [anyEqNat_eq_true.mpr hx, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)]
      rfl
    · have hfalse : anyEqNat x t = false := by
        rw [← Bool.not_eq_true]
        exact fun h => hx (anyEqNat_eq_true.mp h)
      rw [hfalse, Finset.card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp h))]
      rfl

/-- The row of the bitmap `M`, cut into rows of width `W`, that contains bit `x`. -/
noncomputable def rowAt (M W x : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight M (Nat.mul (Nat.div x W) W)) (Nat.pow 2 W)

/-- The bits of a row are the bits of the bitmap at the corresponding offsets. -/
theorem testBit_rowAt (M W x i : ℕ) :
    (rowAt M W x).testBit i = (decide (i < W) && M.testBit (x / W * W + i)) := by
  have h : rowAt M W x = (M >>> (x / W * W)) % 2 ^ W := rfl
  rw [h, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- The rows containing the given codes. -/
noncomputable def rowsAt (M W : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => rowAt M W x :: ih) l

/-- `rowsAt` maps `rowAt` over the list. -/
theorem rowsAt_eq_map (M W : ℕ) (l : List ℕ) : rowsAt M W l = l.map (rowAt M W) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hcons : rowsAt M W (x :: t) = rowAt M W x :: rowsAt M W t := rfl
    rw [hcons, ih, List.map_cons]

/-- Entrywise quotient by `W`. -/
noncomputable def divAll (W : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => Nat.div x W :: ih) l

/-- `divAll` maps division by `W` over the list. -/
theorem divAll_eq_map (W : ℕ) (l : List ℕ) : divAll W l = l.map fun x => x / W := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hcons : divAll W (x :: t) = x / W :: divAll W t := rfl
    rw [hcons, ih, List.map_cons]

/-- Entrywise remainder modulo `W`. -/
noncomputable def modAll (W : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => Nat.mod x W :: ih) l

/-- `modAll` maps reduction modulo `W` over the list. -/
theorem modAll_eq_map (W : ℕ) (l : List ℕ) : modAll W l = l.map fun x => x % W := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hcons : modAll W (x :: t) = x % W :: modAll W t := rfl
    rw [hcons, ih, List.map_cons]

/-- The number of states at depth `j`, computed from the codes `cs` of the words and their
characteristic bitmap `M`: the number of distinct rows of width `k^{N-j}` containing a code. -/
noncomputable def qLevelCode (k N M : ℕ) (cs : List ℕ) (j : ℕ) : ℕ :=
  distinctCount (rowsAt M (Nat.pow k (N - j)) cs)

/-- The total number of states at the depths `0, …, n`, computed from the codes. -/
noncomputable def scSumCode (k N M : ℕ) (cs : List ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (qLevelCode k N M cs 0)
    (fun j ih => Nat.add (qLevelCode k N M cs (Nat.succ j)) ih) n

/-- `scSumCode` is the sum of the per-depth counts. -/
theorem scSumCode_eq (k N M : ℕ) (cs : List ℕ) (n : ℕ) :
    scSumCode k N M cs n = ∑ j ∈ Finset.range (n + 1), qLevelCode k N M cs j := by
  induction n with
  | zero =>
    have h0 : scSumCode k N M cs 0 = qLevelCode k N M cs 0 := rfl
    rw [h0, Finset.sum_range_one]
  | succ n ih =>
    have hsucc : scSumCode k N M cs (n + 1) =
        qLevelCode k N M cs (n + 1) + scSumCode k N M cs n := rfl
    rw [hsucc, ih, Finset.sum_range_succ _ (n + 1), Nat.add_comm]

/-- The state complexity of the uniform language of length `N` over `k` letters whose words have
the codes `cs`, computed by arithmetic on natural numbers only. -/
noncomputable def scOfCodes (k N : ℕ) (cs : List ℕ) : ℕ :=
  Nat.succ (scSumCode k N (bitmapOf cs) cs N)

/-- The set of entries of a mapped list is the image of the set of entries. -/
theorem toFinset_map_list {β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : β → γ)
    (l : List β) : (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

/-- Two maps that identify the same pairs of points of a finite set have images of the same
cardinality. -/
theorem card_image_eq_of_iff {ι β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset ι)
    (f : ι → β) (g : ι → γ) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  have h1 : (s.image fun a => (f a, g a)).card = (s.image f).card := by
    rw [← Finset.card_image_of_injOn (f := Prod.fst) (s := s.image fun a => (f a, g a)),
      Finset.image_image]
    · rfl
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact Prod.ext hxy ((h a ha b hb).mp hxy)
  have h2 : (s.image fun a => (f a, g a)).card = (s.image g).card := by
    rw [← Finset.card_image_of_injOn (f := Prod.snd) (s := s.image fun a => (f a, g a)),
      Finset.image_image]
    · rfl
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact Prod.ext ((h a ha b hb).mpr hxy) hxy
  rw [← h1, h2]

variable {k N : ℕ}

/-- The row of the characteristic bitmap containing the code of a word `w` of the language is the
characteristic bitmap of the left quotient by the length-`j` prefix of `w`. -/
theorem testBit_rowAt_wordCode {ws : List (List (Fin k))} (hws : ∀ w ∈ ws, w.length = N)
    {w : List (Fin k)} (hw : w ∈ ws) (j i : ℕ) :
    (rowAt (bitmapOf (ws.map (wordCode k))) (k ^ (N - j)) (wordCode k w)).testBit i = true ↔
      ∃ s ∈ quotF ws.toFinset (w.take j), wordCode k s = i := by
  rw [testBit_rowAt, Bool.and_eq_true, decide_eq_true_eq, testBit_bitmapOf, List.mem_map,
    wordCode_div k (hws w hw) j]
  constructor
  · rintro ⟨hi, z, hz, hzc⟩
    have hzlen := hws z hz
    have hK : 0 < k ^ (N - j) := by omega
    have h1 : wordCode k (z.take j) = wordCode k (w.take j) := by
      rw [← wordCode_div k hzlen j, hzc, Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hi,
        Nat.add_zero]
    have h2 : wordCode k (z.drop j) = i := by
      rw [← wordCode_mod k hzlen j, hzc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have h3 : z.take j = w.take j :=
      wordCode_inj k (by simp [hzlen, hws w hw]) h1
    refine ⟨z.drop j, mem_quotF.mpr ?_, h2⟩
    rw [← h3, List.take_append_drop]
    exact List.mem_toFinset.mpr hz
  · rintro ⟨s, hs, rfl⟩
    have hz := List.mem_toFinset.mp (mem_quotF.mp hs)
    have hzlen := hws _ hz
    have hslen : s.length = N - j ∨ N ≤ j := by
      rw [List.length_append, List.length_take, hws w hw] at hzlen
      omega
    have hslen' : s.length = N - j := by
      rcases hslen with h | h
      · exact h
      · rw [List.length_append, List.length_take, hws w hw] at hzlen
        omega
    refine ⟨hslen' ▸ wordCode_lt k s, w.take j ++ s, hz, ?_⟩
    rw [wordCode_append, hslen']

/-- Two words of the language lie in the same row of the characteristic bitmap exactly when their
length-`j` prefixes have the same left quotient. -/
theorem rowAt_wordCode_eq_iff {ws : List (List (Fin k))} (hws : ∀ w ∈ ws, w.length = N)
    {j : ℕ} (hj : j ≤ N) {w w' : List (Fin k)} (hw : w ∈ ws) (hw' : w' ∈ ws) :
    rowAt (bitmapOf (ws.map (wordCode k))) (k ^ (N - j)) (wordCode k w) =
        rowAt (bitmapOf (ws.map (wordCode k))) (k ^ (N - j)) (wordCode k w') ↔
      quotF ws.toFinset (w.take j) = quotF ws.toFinset (w'.take j) := by
  have hlen : ∀ {v s : List (Fin k)}, v ∈ ws → s ∈ quotF ws.toFinset (v.take j) →
      s.length = N - j := by
    intro v s hv hs
    have hz := hws _ (List.mem_toFinset.mp (mem_quotF.mp hs))
    rw [List.length_append, List.length_take, hws v hv] at hz
    omega
  constructor
  · intro h
    have hbits : ∀ i, (∃ s ∈ quotF ws.toFinset (w.take j), wordCode k s = i) ↔
        ∃ s ∈ quotF ws.toFinset (w'.take j), wordCode k s = i := fun i => by
      rw [← testBit_rowAt_wordCode hws hw, ← testBit_rowAt_wordCode hws hw', h]
    ext s
    constructor
    · intro hs
      obtain ⟨s', hs', hc⟩ := (hbits (wordCode k s)).mp ⟨s, hs, rfl⟩
      rwa [← wordCode_inj k ((hlen hw' hs').trans (hlen hw hs).symm) hc]
    · intro hs
      obtain ⟨s', hs', hc⟩ := (hbits (wordCode k s)).mpr ⟨s, hs, rfl⟩
      rwa [← wordCode_inj k ((hlen hw hs').trans (hlen hw' hs).symm) hc]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, testBit_rowAt_wordCode hws hw, testBit_rowAt_wordCode hws hw', h]

/-- The per-depth count computed from the codes is the number `q_j` of states at depth `j`. -/
theorem qLevelCode_eq_qcount {ws : List (List (Fin k))} (hws : ∀ w ∈ ws, w.length = N)
    {j : ℕ} (hj : j ≤ N) :
    qLevelCode k N (bitmapOf (ws.map (wordCode k))) (ws.map (wordCode k)) j =
      qcount ws.toFinset j := by
  have h1 : qLevelCode k N (bitmapOf (ws.map (wordCode k))) (ws.map (wordCode k)) j =
      (ws.toFinset.image fun w =>
        rowAt (bitmapOf (ws.map (wordCode k))) (k ^ (N - j)) (wordCode k w)).card := by
    have hq : qLevelCode k N (bitmapOf (ws.map (wordCode k))) (ws.map (wordCode k)) j =
        distinctCount (rowsAt (bitmapOf (ws.map (wordCode k))) (k ^ (N - j))
          (ws.map (wordCode k))) := rfl
    rw [hq, distinctCount_eq, rowsAt_eq_map, List.map_map, toFinset_map_list]
    rfl
  have h2 : qcount ws.toFinset j =
      (ws.toFinset.image fun w => quotF ws.toFinset (w.take j)).card := by
    unfold qcount levelSet
    rw [Finset.image_image]
    rfl
  rw [h1, h2]
  exact card_image_eq_of_iff _ _ _ fun a ha b hb =>
    rowAt_wordCode_eq_iff hws hj (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

/-- **Kernel-computable state complexity.** For a list `ws` of words of length `N` over the
alphabet `{0, …, k-1}`, `scOfCodes` applied to the codes of the words is the state complexity of
the language `{w | w ∈ ws}`. -/
theorem scOfCodes_eq (hk : 0 < k) {ws : List (List (Fin k))} (hws : ∀ w ∈ ws, w.length = N) :
    scOfCodes k N (ws.map (wordCode k)) = stateComplexity (langOf ws.toFinset) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hL : IsUniform ws.toFinset N := fun w hw => hws w (List.mem_toFinset.mp hw)
  have hsc : scOfCodes k N (ws.map (wordCode k)) =
      scSumCode k N (bitmapOf (ws.map (wordCode k))) (ws.map (wordCode k)) N + 1 := rfl
  rw [hsc, scSumCode_eq, stateComplexity_uniform hL, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact qLevelCode_eq_qcount hws (by
    have := Finset.mem_range.mp hj
    omega)

/-- The number of length-`i` prefixes, computed from the codes. -/
theorem distinctCount_divAll_eq_takeCount {ws : List (List (Fin k))}
    (hws : ∀ w ∈ ws, w.length = N) (i : ℕ) :
    distinctCount (divAll (k ^ (N - i)) (ws.map (wordCode k))) = takeCount ws.toFinset i := by
  rw [distinctCount_eq, divAll_eq_map, List.map_map, toFinset_map_list]
  have himg : ws.toFinset.image ((fun x => x / k ^ (N - i)) ∘ wordCode k) =
      (ws.toFinset.image (List.take i)).image (wordCode k) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun w hw => ?_
    exact wordCode_div k (hws w (List.mem_toFinset.mp hw)) i
  rw [himg, Finset.card_image_of_injOn]
  · rfl
  · intro u hu v hv huv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    refine wordCode_inj k ?_ huv
    simp [hws w (List.mem_toFinset.mp hw), hws w' (List.mem_toFinset.mp hw')]

/-- The number of suffixes of length `N - j`, computed from the codes. -/
theorem distinctCount_modAll_eq_dropCount {ws : List (List (Fin k))}
    (hws : ∀ w ∈ ws, w.length = N) (j : ℕ) :
    distinctCount (modAll (k ^ (N - j)) (ws.map (wordCode k))) = dropCount ws.toFinset j := by
  rw [distinctCount_eq, modAll_eq_map, List.map_map, toFinset_map_list]
  have himg : ws.toFinset.image ((fun x => x % k ^ (N - j)) ∘ wordCode k) =
      (ws.toFinset.image (List.drop j)).image (wordCode k) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun w hw => ?_
    exact wordCode_mod k (hws w (List.mem_toFinset.mp hw)) j
  rw [himg, Finset.card_image_of_injOn]
  · rfl
  · intro u hu v hv huv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    refine wordCode_inj k ?_ huv
    simp [hws w (List.mem_toFinset.mp hw), hws w' (List.mem_toFinset.mp hw')]

end Codes

/-! ## Section 5: Sharpness Examples (Figures 3 and 4) -/

section Sharpness

/-- The six binary words of length `6` of Figure 3:
`000000, 000001, 010000, 100010, 110101, 111011`. -/
def fig3Words : List (List (Fin 2)) :=
  [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0],
    [1, 1, 0, 1, 0, 1], [1, 1, 1, 0, 1, 1]]

/-- The six binary words of length `7` of Figure 4:
`0000000, 0000001, 0100000, 1000010, 1100101, 1110011`. -/
def fig4Words : List (List (Fin 2)) :=
  [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0],
    [1, 1, 0, 0, 1, 0, 1], [1, 1, 1, 0, 0, 1, 1]]

/-- `⌊log_2 6⌋ = 2`. -/
theorem log_two_six : Nat.log 2 6 = 2 :=
  Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

/-- **Figure 3 (the hypothesis `N ≥ 3r + 1` is optimal).** The language
`L = {000000, 000001, 010000, 100010, 110101, 111011}` has `m = 6` words of length `N = 6 = 3r`
with `r = ⌊log_2 6⌋ = 2`, and its state complexity is `22`, exceeding the value
`2v + m (N - 2r - 1) + 1 = 21` of the bound of Theorem 6. -/
theorem ghs19_fig3_state_complexity :
    IsUniform fig3Words.toFinset 6 ∧ fig3Words.toFinset.card = 6 ∧ Nat.log 2 6 = 2 ∧
      uniformBound 2 6 6 = 21 ∧ stateComplexity (langOf fig3Words.toFinset) = 22 := by
  have hlen : ∀ w ∈ fig3Words, w.length = 6 := by decide
  refine ⟨fun w hw => hlen w (List.mem_toFinset.mp hw), ?_, log_two_six, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (by decide)]
    rfl
  · rw [uniformBound, log_two_six]
    decide
  · rw [← scOfCodes_eq (by norm_num) hlen]
    decide +kernel

/-- **Figure 4 (the characterization of equality needs `N > 3r + 1`).** The language
`L' = {0000000, 0000001, 0100000, 1000010, 1100101, 1110011}` has `m = 6` words of length
`N = 7 = 3r + 1` with `r = 2`. Its state complexity `27` attains the bound
`2v + m (N - 2r - 1) + 1 = 27` of Theorem 6, although `π_{r+1}(L') = σ_{r+1}(L') = 5 = m - 1`, so
condition (b) of the characterization fails. -/
theorem ghs19_fig4_state_complexity :
    IsUniform fig4Words.toFinset 7 ∧ fig4Words.toFinset.card = 6 ∧
      uniformBound 2 7 6 = 27 ∧ stateComplexity (langOf fig4Words.toFinset) = 27 ∧
      takeCount fig4Words.toFinset 3 = 5 ∧ dropCount fig4Words.toFinset (7 - 3) = 5 := by
  have hlen : ∀ w ∈ fig4Words, w.length = 7 := by decide
  refine ⟨fun w hw => hlen w (List.mem_toFinset.mp hw), ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (by decide)]
    rfl
  · rw [uniformBound, log_two_six]
    decide
  · rw [← scOfCodes_eq (by norm_num) hlen]
    decide +kernel
  · rw [← distinctCount_divAll_eq_takeCount (k := 2) (N := 7) hlen 3]
    decide +kernel
  · rw [← distinctCount_modAll_eq_dropCount (k := 2) (N := 7) hlen (7 - 3)]
    decide +kernel

end Sharpness

end PNP.GHS19UniformLangStateCompCore
