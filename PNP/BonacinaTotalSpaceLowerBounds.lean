/-
Copyright (c) 2026 PNP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.ResolutionBlackboardSpaceCore
import PNP.GalesiPudlakThapenCPSpace

/-!
# Bonacina–Galesi–Thapen Quadratic Total-Space Lower Bounds for Resolution

Proves the unconditional quadratic total-space lower bound for Blackboard Resolution
refutations of the propositional pigeonhole principle `phpCNF n` (Bonacina–Galesi–Thapen,
*FOCS 2014* / *SICOMP* 45(5):1894–1909, 2016; Bonacina, *ICALP* 2016):

1. **Sharp Quadratic Total Space (`php_resSpace_totalSpace_sharp_lb`):** for every `n ≥ 6`
   and every `π : ResSpaceProof (phpCNF n)`, `n ^ 2 / 4 ≤ resTotalSpace π`.
2. **Configurational Total Space (`php_totalSpace_quadratic_lb`):** for every `n ≥ 8` and
   every weakening-free `π : ResConfigProof (phpCNF n)`, `n ^ 2 / 64 ≤ π.totalSpace`
   (and `n ^ 2 / 4 ≤ π.totalSpace` for `n ≥ 6`), lifted via `resConfig_toResSpace_preserves`.
3. **Cross-System Space Dichotomy (`cp_const_line_space_vs_res_quadratic_total_space`):**
   Cutting Planes refutes `phpCNF n` in polynomial length and constant `≤ 4` line space
   (`GalesiPudlakThapenCPSpace.cp_php_poly_length_log_space`), whereas every Blackboard
   Resolution refutation requires `Ω(n²)` total literal space.

Credit: prior propositional resolution clause-space formalizations include `cslib-frontier`
(`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
-/

namespace PNP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiPudlakThapenCPSpace

namespace BonacinaTotalSpaceLowerBounds

/-! ## Section 1: Partial and Full Pigeonhole Matchings -/

/-- A finite set of `(pigeon, hole)` pairs is a partial matching if no two distinct
pairs share a pigeon or share a hole. -/
def IsPMatching (n : Nat) (M : Finset (Fin (n + 1) × Fin n)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂

/-- The set of matched pigeons (domain) of a finite edge set `M`. -/
def pDom (n : Nat) (M : Finset (Fin (n + 1) × Fin n)) : Finset (Fin (n + 1)) :=
  M.image Prod.fst

/-- The set of matched holes (range) of a finite edge set `M`. -/
def pRan (n : Nat) (M : Finset (Fin (n + 1) × Fin n)) : Finset (Fin n) :=
  M.image Prod.snd

/-- A full matching matches `n` distinct pigeons bijectively onto all `n` holes. -/
def IsFullMatching (n : Nat) (σ : Finset (Fin (n + 1) × Fin n)) : Prop :=
  IsPMatching n σ ∧ σ.card = n

/-- Total Boolean assignment induced by a matching `σ`: `x_{i, j}` is `true` iff `(i, j) ∈ σ`. -/
def matchAssign (n : Nat) (σ : Finset (Fin (n + 1) × Fin n)) : Assignment ((n + 1) * n) :=
  fun v => decide (decodePhpVar n v ∈ σ)

/-- Every subset of a partial matching is a partial matching. -/
theorem isPMatching_subset {n : Nat} {M₁ M₂ : Finset (Fin (n + 1) × Fin n)}
    (hsub : M₁ ⊆ M₂) (hM : IsPMatching n M₂) : IsPMatching n M₁ :=
  fun e₁ h₁ e₂ h₂ h => hM e₁ (hsub h₁) e₂ (hsub h₂) h

/-- The empty set of edges is a partial matching. -/
theorem isPMatching_empty (n : Nat) : IsPMatching n ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- Domain cardinality equals edge cardinality for a partial matching. -/
theorem card_pDom_eq {n : Nat} {M : Finset (Fin (n + 1) × Fin n)} (hM : IsPMatching n M) :
    (pDom n M).card = M.card :=
  Finset.card_image_of_injOn (fun e₁ h₁ e₂ h₂ heq => hM e₁ h₁ e₂ h₂ (Or.inl heq))

/-- Range cardinality equals edge cardinality for a partial matching. -/
theorem card_pRan_eq {n : Nat} {M : Finset (Fin (n + 1) × Fin n)} (hM : IsPMatching n M) :
    (pRan n M).card = M.card :=
  Finset.card_image_of_injOn (fun e₁ h₁ e₂ h₂ heq => hM e₁ h₁ e₂ h₂ (Or.inr heq))

/-- Every partial matching on `Fin (n + 1) × Fin n` has at most `n` edges. -/
theorem isPMatching_card_le {n : Nat} {M : Finset (Fin (n + 1) × Fin n)} (hM : IsPMatching n M) :
    M.card ≤ n := by
  calc M.card = (pRan n M).card := (card_pRan_eq hM).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Inserting an edge `(i, j)` with unmatched endpoints preserves `IsPMatching`. -/
theorem isPMatching_insert {n : Nat} {M : Finset (Fin (n + 1) × Fin n)} (hM : IsPMatching n M)
    {i : Fin (n + 1)} {j : Fin n} (hi : i ∉ pDom n M) (hj : j ∉ pRan n M) :
    IsPMatching n (insert (i, j) M) := by
  intro e₁ h₁ e₂ h₂ h
  rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂'
  · rfl
  · exfalso
    rcases h with h1 | h2
    · exact hi (Finset.mem_image.mpr ⟨e₂, h₂', h1.symm⟩)
    · exact hj (Finset.mem_image.mpr ⟨e₂, h₂', h2.symm⟩)
  · exfalso
    rcases h with h1 | h2
    · exact hi (Finset.mem_image.mpr ⟨e₁, h₁', h1⟩)
    · exact hj (Finset.mem_image.mpr ⟨e₁, h₁', h2⟩)
  · exact hM e₁ h₁' e₂ h₂' h

/-- Every partial matching extends to a full matching of size `n`. -/
theorem isPMatching_extend_full {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsPMatching n M) : ∃ σ, IsFullMatching n σ ∧ M ⊆ σ := by
  have haux : ∀ k, ∀ M : Finset (Fin (n + 1) × Fin n),
      IsPMatching n M → n - M.card = k → ∃ σ, IsFullMatching n σ ∧ M ⊆ σ := by
    intro k
    induction k with
    | zero =>
        intro M hM h0
        have hle := isPMatching_card_le hM
        exact ⟨M, ⟨hM, by omega⟩, Finset.Subset.rfl⟩
    | succ k ih =>
        intro M hM hk
        have hlt : M.card < n := by omega
        have hdom_lt : (pDom n M).card < (Finset.univ : Finset (Fin (n + 1))).card := by
          rw [card_pDom_eq hM]; simp; omega
        have hran_lt : (pRan n M).card < (Finset.univ : Finset (Fin n)).card := by
          rw [card_pRan_eq hM]; simp; omega
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hdom_lt
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hran_lt
        have hnot : (i, j) ∉ M := fun hm => hi (Finset.mem_image.mpr ⟨(i, j), hm, rfl⟩)
        have hM' := isPMatching_insert hM hi hj
        have hcard : (insert (i, j) M).card = M.card + 1 := Finset.card_insert_of_notMem hnot
        obtain ⟨σ, hσ, hsub⟩ := ih (insert (i, j) M) hM' (by omega)
        exact ⟨σ, hσ, Finset.Subset.trans (Finset.subset_insert _ _) hsub⟩
  exact haux (n - M.card) M hM rfl

/-- In a full matching of size `n`, every hole `j : Fin n` is matched to some pigeon. -/
theorem fullMatching_hole_matched {n : Nat} {σ : Finset (Fin (n + 1) × Fin n)}
    (hσ : IsFullMatching n σ) (j : Fin n) : ∃ i : Fin (n + 1), (i, j) ∈ σ := by
  have hcard : (pRan n σ).card = (Finset.univ : Finset (Fin n)).card := by
    rw [card_pRan_eq hσ.1, hσ.2]; simp
  have heq : pRan n σ = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
  have hj : j ∈ pRan n σ := by rw [heq]; exact Finset.mem_univ j
  obtain ⟨⟨i, j'⟩, hmem, hEq⟩ := Finset.mem_image.mp hj
  dsimp only at hEq; subst hEq; exact ⟨i, hmem⟩

/-- `decodePhpVar n (phpVar n i j) = (i, j)`. -/
@[simp] theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_decodePhpVar n (phpVar n i j)
  obtain ⟨h1, h2⟩ := phpVar_inj h
  exact Prod.ext h1 h2

/-- Evaluating `matchAssign n σ` at `phpVar n i j` tests membership `(i, j) ∈ σ`. -/
@[simp] theorem matchAssign_phpVar (n : Nat) (σ : Finset (Fin (n + 1) × Fin n))
    (i : Fin (n + 1)) (j : Fin n) :
    matchAssign n σ (phpVar n i j) = decide ((i, j) ∈ σ) := by
  simp [matchAssign]

/-! ## Section 2: Strong Matching Falsification, Shrinking, and Width-Jump -/

/-- A partial matching `M` strongly falsifies a clause `c` if every full matching
extending `M` evaluates `c` to `false`. -/
def matchFalsifies (n : Nat) (M : Finset (Fin (n + 1) × Fin n))
    (c : Clause ((n + 1) * n)) : Prop :=
  ∀ σ, IsFullMatching n σ → M ⊆ σ → Clause.eval c (matchAssign n σ) = false

/-- A partial matching `M` literally satisfies a clause `c` if some literal `l ∈ c`
evaluates to `true` under every full matching extending `M`. -/
def matchSatLit (n : Nat) (M : Finset (Fin (n + 1) × Fin n))
    (c : Clause ((n + 1) * n)) : Prop :=
  ∃ l ∈ c, ∀ σ, IsFullMatching n σ → M ⊆ σ → l.eval (matchAssign n σ) = true

/-- Strong falsification is monotone under matching extension. -/
theorem matchFalsifies_mono {n : Nat} {M₁ M₂ : Finset (Fin (n + 1) × Fin n)}
    {c : Clause ((n + 1) * n)} (hsub : M₁ ⊆ M₂) (hf : matchFalsifies n M₁ c) :
    matchFalsifies n M₂ c :=
  fun σ hσ h2 => hf σ hσ (Finset.Subset.trans hsub h2)

/-- Literal satisfaction is monotone under matching extension. -/
theorem matchSatLit_mono {n : Nat} {M₁ M₂ : Finset (Fin (n + 1) × Fin n)}
    {c : Clause ((n + 1) * n)} (hsub : M₁ ⊆ M₂) (hs : matchSatLit n M₁ c) :
    matchSatLit n M₂ c := by
  obtain ⟨l, hl, hsat⟩ := hs
  exact ⟨l, hl, fun σ hσ h2 => hsat σ hσ (Finset.Subset.trans hsub h2)⟩

/-- Literal satisfaction implies semantic satisfaction over all full matching extensions. -/
theorem matchSatLit_eval_true {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    {c : Clause ((n + 1) * n)} (hs : matchSatLit n M c)
    {σ : Finset (Fin (n + 1) × Fin n)} (hσ : IsFullMatching n σ) (hsub : M ⊆ σ) :
    Clause.eval c (matchAssign n σ) = true := by
  obtain ⟨l, hl, hsat⟩ := hs
  rw [Clause.eval, List.any_eq_true]
  exact ⟨l, hl, hsat σ hσ hsub⟩

/-- A literal satisfied by a full matching `σ` is already literally forced by a single
edge `e ∈ σ`. -/
theorem single_edge_forces_lit_of_full {n : Nat} {σ : Finset (Fin (n + 1) × Fin n)}
    (hσ : IsFullMatching n σ) {l : Lit ((n + 1) * n)}
    (hl : l.eval (matchAssign n σ) = true) :
    ∃ e ∈ σ, ∀ σ', IsFullMatching n σ' → e ∈ σ' → l.eval (matchAssign n σ') = true := by
  rcases l with ⟨v, pos⟩
  let p := decodePhpVar n v
  have hpv : phpVar n p.1 p.2 = v := phpVar_decodePhpVar n v
  cases pos with
  | true =>
      have hmem : p ∈ σ := by
        simpa [Lit.eval, matchAssign, p] using hl
      refine ⟨p, hmem, fun σ' _ hp' => ?_⟩
      simpa [Lit.eval, matchAssign, p] using hp'
  | false =>
      have hnot : p ∉ σ := by
        simpa [Lit.eval, matchAssign, p] using hl
      obtain ⟨i', hi'⟩ := fullMatching_hole_matched hσ p.2
      have hne : i' ≠ p.1 := fun heq => hnot (by
        have hpeq : (i', p.2) = p := Prod.ext heq rfl
        rwa [← hpeq])
      refine ⟨(i', p.2), hi', fun σ' hσ' hmem' => ?_⟩
      have hnot' : p ∉ σ' := fun hp' =>
        hne (congrArg Prod.fst (hσ'.1 (i', p.2) hmem' p hp' (Or.inr rfl)))
      simpa [Lit.eval, matchAssign, p] using hnot'

/-- If a full matching `σ` satisfies `c`, a single edge `e ∈ σ` literally satisfies `c`. -/
theorem matchSatLit_single_edge_of_full {n : Nat} {σ : Finset (Fin (n + 1) × Fin n)}
    (hσ : IsFullMatching n σ) {c : Clause ((n + 1) * n)}
    (heval : Clause.eval c (matchAssign n σ) = true) :
    ∃ e ∈ σ, matchSatLit n {e} c := by
  rw [Clause.eval, List.any_eq_true] at heval
  obtain ⟨l, hl, hlt⟩ := heval
  obtain ⟨e, he, hforce⟩ := single_edge_forces_lit_of_full hσ hlt
  exact ⟨e, he, l, hl, fun σ' hσ' hsub => hforce σ' hσ' (hsub (Finset.mem_singleton_self e))⟩

/-- If a partial matching `M` literally satisfies `c`, then a single edge `e ∈ M`
already literally satisfies `c`. -/
theorem matchSatLit_extract_edge {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsPMatching n M) {c : Clause ((n + 1) * n)} (hs : matchSatLit n M c) :
    ∃ e ∈ M, matchSatLit n {e} c := by
  obtain ⟨l, hl, hsat⟩ := hs
  rcases l with ⟨v, pos⟩
  let p := decodePhpVar n v
  cases pos with
  | true =>
      have hmem : p ∈ M := by
        by_contra hnot
        by_cases hhit : p.1 ∈ pDom n M ∨ p.2 ∈ pRan n M
        · obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
          have hps : p ∉ σ := by
            intro hpσ
            rcases hhit with h1 | h2
            · obtain ⟨e, he, he1⟩ := Finset.mem_image.mp h1
              exact hnot (hσ.1 e (hsub he) p hpσ (Or.inl he1) ▸ he)
            · obtain ⟨e, he, he2⟩ := Finset.mem_image.mp h2
              exact hnot (hσ.1 e (hsub he) p hpσ (Or.inr he2) ▸ he)
          have ht := hsat σ hσ hsub
          simp [Lit.eval, matchAssign, p, hps] at ht
        · push Not at hhit
          have hMle := isPMatching_card_le hM
          have hMlt : M.card < n := by
            by_contra hge
            have hfull : IsFullMatching n M := ⟨hM, by omega⟩
            obtain ⟨i', hi'⟩ := fullMatching_hole_matched hfull p.2
            exact hhit.2 (Finset.mem_image.mpr ⟨(i', p.2), hi', rfl⟩)
          have hdom_lt : (insert p.1 (pDom n M)).card < (Finset.univ : Finset (Fin (n + 1))).card := by
            rw [Finset.card_insert_of_notMem hhit.1, card_pDom_eq hM]; simp; omega
          obtain ⟨i', _, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card hdom_lt
          have hi'_ne : i' ≠ p.1 := fun heq => hi' (Finset.mem_insert.mpr (Or.inl heq))
          have hi'_dom : i' ∉ pDom n M := fun hm => hi' (Finset.mem_insert.mpr (Or.inr hm))
          have hM' := isPMatching_insert hM hi'_dom hhit.2
          obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM'
          have hps : p ∉ σ := fun hpσ =>
            hi'_ne (congrArg Prod.fst (hσ.1 (i', p.2) (hsub (Finset.mem_insert_self _ _))
              p hpσ (Or.inr rfl)))
          have ht := hsat σ hσ (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
          simp [Lit.eval, matchAssign, p, hps] at ht
      refine ⟨p, hmem, ⟨v, true⟩, hl, fun σ hσ hsub => ?_⟩
      have hpσ : p ∈ σ := hsub (Finset.mem_singleton_self p)
      simp [Lit.eval, matchAssign, p, hpσ]
  | false =>
      have hnot : p ∉ M := by
        intro hpM
        obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
        have ht := hsat σ hσ hsub
        simp [Lit.eval, matchAssign, p, hsub hpM] at ht
      have hhit : p.1 ∈ pDom n M ∨ p.2 ∈ pRan n M := by
        by_contra hno
        push Not at hno
        have hM' := isPMatching_insert hM hno.1 hno.2
        obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM'
        have ht := hsat σ hσ (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
        simp [Lit.eval, matchAssign, p, hsub (Finset.mem_insert_self _ _)] at ht
      rcases hhit with h1 | h2
      · obtain ⟨e, he, he1⟩ := Finset.mem_image.mp h1
        have hne : e ≠ p := fun heq => hnot (heq ▸ he)
        refine ⟨e, he, ⟨v, false⟩, hl, fun σ hσ hsub => ?_⟩
        have hpσ : p ∉ σ := fun hp =>
          hne (hσ.1 e (hsub (Finset.mem_singleton_self e)) p hp (Or.inl he1))
        simp [Lit.eval, matchAssign, p, hpσ]
      · obtain ⟨e, he, he2⟩ := Finset.mem_image.mp h2
        have hne : e ≠ p := fun heq => hnot (heq ▸ he)
        refine ⟨e, he, ⟨v, false⟩, hl, fun σ hσ hsub => ?_⟩
        have hpσ : p ∉ σ := fun hp =>
          hne (hσ.1 e (hsub (Finset.mem_singleton_self e)) p hp (Or.inr he2))
        simp [Lit.eval, matchAssign, p, hpσ]

private theorem mem_clauseSet_iff {n : Nat} (c : Clause n) (l : Lit n) :
    l ∈ clauseSet c ↔ l ∈ c :=
  List.mem_toFinset

/-- **Falsification Shrinking Lemma:** if a partial matching `M` of size `≤ n - 1`
strongly falsifies a clause `c`, then a sub-matching `M' ⊆ M` of size at most
`(clauseSet c).card` already strongly falsifies `c`. -/
theorem matchFalsifies_shrink {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsPMatching n M) (_hcard : M.card ≤ n - 1) {c : Clause ((n + 1) * n)}
    (hf : matchFalsifies n M c) :
    ∃ M' ⊆ M, M'.card ≤ (clauseSet c).card ∧ matchFalsifies n M' c := by
  classical
  have hlit : ∀ l ∈ clauseSet c,
      ∃ e ∈ M, ∀ σ, IsFullMatching n σ → e ∈ σ → l.eval (matchAssign n σ) = false := by
    intro l hl
    have hl_mem : l ∈ c := (mem_clauseSet_iff c l).mp hl
    have hlf : ∀ σ, IsFullMatching n σ → M ⊆ σ → l.eval (matchAssign n σ) = false := by
      intro σ hσ hsub
      have hc := hf σ hσ hsub
      rw [Clause.eval, List.any_eq_false] at hc
      have := hc l hl_mem
      cases he : l.eval (matchAssign n σ)
      · rfl
      · exact absurd he this
    rcases l with ⟨v, sg⟩
    have hsat_neg : matchSatLit n M [⟨v, !sg⟩] := by
      refine ⟨⟨v, !sg⟩, List.mem_cons_self, fun σ hσ hsub => ?_⟩
      have h0 := hlf σ hσ hsub
      cases sg <;> cases ha : matchAssign n σ v <;> simp [Lit.eval, ha] at h0 ⊢
    obtain ⟨e, heM, l', hl', hsat'⟩ := matchSatLit_extract_edge hM hsat_neg
    simp only [List.mem_singleton] at hl'
    subst hl'
    refine ⟨e, heM, fun σ hσ heσ => ?_⟩
    have h1 := hsat' σ hσ (Finset.singleton_subset_iff.mpr heσ)
    cases sg <;> cases ha : matchAssign n σ v <;> simp [Lit.eval, ha] at h1 ⊢
  by_cases hemp : clauseSet c = ∅
  · refine ⟨∅, Finset.empty_subset M, by simp, fun σ hσ _ => ?_⟩
    rw [Clause.eval, List.any_eq_false]
    intro l hl
    exact absurd ((mem_clauseSet_iff c l).mpr hl) (by rw [hemp]; exact Finset.notMem_empty l)
  · obtain ⟨l0, hl0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨e0, _, _⟩ := hlit l0 hl0
    let pick : Lit ((n + 1) * n) → Fin (n + 1) × Fin n :=
      fun l => if hl : l ∈ clauseSet c then Classical.choose (hlit l hl) else e0
    let M' := (clauseSet c).image pick
    refine ⟨M', ?_, Finset.card_image_le, ?_⟩
    · intro e he
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
      simp only [pick, hl, ↓reduceDIte]
      exact (Classical.choose_spec (hlit l hl)).1
    · intro σ hσ hsub
      rw [Clause.eval, List.any_eq_false]
      intro l hl
      have hlS : l ∈ clauseSet c := (mem_clauseSet_iff c l).mpr hl
      have hpick_mem : pick l ∈ σ := hsub (Finset.mem_image.mpr ⟨l, hlS, rfl⟩)
      simp only [pick, hlS, ↓reduceDIte] at hpick_mem
      have h0 := (Classical.choose_spec (hlit l hlS)).2 σ hσ hpick_mem
      simp [h0]

/-- A clause belongs to `inMatchW n k` if no partial matching of size `≤ k` strongly
falsifies it. -/
def inMatchW (n k : Nat) (c : Clause ((n + 1) * n)) : Prop :=
  ∀ M, IsPMatching n M → M.card ≤ k → ¬ matchFalsifies n M c

/-- `inMatchW n k` is antitone in `k`. -/
theorem inMatchW_mono {n k₁ k₂ : Nat} {c : Clause ((n + 1) * n)}
    (hle : k₁ ≤ k₂) (h : inMatchW n k₂ c) : inMatchW n k₁ c :=
  fun M hM hc => h M hM (le_trans hc hle)

/-- **Width-Jump Theorem:** if a clause has at most `k` distinct literals (`k ≤ n - 1`)
and belongs to `inMatchW n k`, then it belongs to `inMatchW n (n - 1)`. -/
theorem inMatchW_width_jump {n k : Nat} {c : Clause ((n + 1) * n)}
    (_hk : k ≤ n - 1) (hw : (clauseSet c).card ≤ k) (h : inMatchW n k c) :
    inMatchW n (n - 1) c := by
  intro M hM hcard hf
  obtain ⟨M', hsub, hcard', hf'⟩ := matchFalsifies_shrink hM hcard hf
  exact h M' (isPMatching_subset hsub hM) (le_trans hcard' hw) hf'

/-- Weakening preserves `inMatchW`. -/
theorem inMatchW_weaken {n k : Nat} {c₀ c : Clause ((n + 1) * n)}
    (hsub : ∀ l ∈ c₀, l ∈ c) (h : inMatchW n k c₀) : inMatchW n k c := by
  intro M hM hcard hf
  apply h M hM hcard
  intro σ hσ hMσ
  have hc := hf σ hσ hMσ
  rw [Clause.eval, List.any_eq_false] at hc ⊢
  intro l hl
  exact hc l (hsub l hl)

/-- Every axiom of `phpCNF n` (`n ≥ 1`) belongs to `inMatchW n (n - 1)`. -/
theorem inMatchW_phpCNF {n : Nat} (hn : 1 ≤ n) {c : Clause ((n + 1) * n)} (hc : c ∈ phpCNF n) :
    inMatchW n (n - 1) c := by
  intro M hM hcard hf
  simp only [phpCNF, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, hlt, j, rfl⟩
  · have htot : ∃ σ, IsFullMatching n σ ∧ M ⊆ σ ∧ i ∈ pDom n σ := by
      by_cases hi : i ∈ pDom n M
      · obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨σ, hσ, hsub, Finset.mem_image.mpr ⟨e, hsub he, rfl⟩⟩
      · have hran_lt : (pRan n M).card < (Finset.univ : Finset (Fin n)).card := by
          rw [card_pRan_eq hM]; simp; omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hran_lt
        have hM' := isPMatching_insert hM hi hj
        obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM'
        exact ⟨σ, hσ, Finset.Subset.trans (Finset.subset_insert _ _) hsub,
          Finset.mem_image.mpr ⟨(i, j), hsub (Finset.mem_insert_self _ _), rfl⟩⟩
    obtain ⟨σ, hσ, hsub, hi⟩ := htot
    obtain ⟨⟨i', j⟩, hmem, hi_eq⟩ := Finset.mem_image.mp hi
    dsimp only at hi_eq; subst hi_eq
    have hev := hf σ hσ hsub
    rw [Clause.eval, List.any_eq_false] at hev
    have hmem_c : ⟨phpVar n i' j, true⟩ ∈ phpTotalityClause n i' :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hbad := hev _ hmem_c
    simp [Lit.eval, hmem] at hbad
  · obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
    have hev := hf σ hσ hsub
    have hne : i₁ ≠ i₂ := fun heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    have hnot : ¬ ((i₁, j) ∈ σ ∧ (i₂, j) ∈ σ) := fun ⟨h1, h2⟩ =>
      hne (congrArg Prod.fst (hσ.1 (i₁, j) h1 (i₂, j) h2 (Or.inr rfl)))
    by_cases h1 : (i₁, j) ∈ σ <;> by_cases h2 : (i₂, j) ∈ σ
    · exact hnot ⟨h1, h2⟩
    · simp [phpInjectivityClause, Clause.eval, Lit.eval, h2] at hev
    · simp [phpInjectivityClause, Clause.eval, Lit.eval, h1] at hev
    · simp [phpInjectivityClause, Clause.eval, Lit.eval, h1] at hev

/-- Resolving two clauses in `inMatchW n (n - 1)` (`n ≥ 2`) yields a clause in `inMatchW n (n - 2)`. -/
theorem inMatchW_resolve {n : Nat} (hn : 2 ≤ n) {cL cR c : Clause ((n + 1) * n)} (v : Fin ((n + 1) * n))
    (hL : inMatchW n (n - 1) cL) (hR : inMatchW n (n - 1) cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    inMatchW n (n - 2) c := by
  intro M hM hcard hf
  let p := decodePhpVar n v
  have hpv : phpVar n p.1 p.2 = v := phpVar_decodePhpVar n v
  by_cases hpM : p ∈ M
  · apply hR M hM (by omega)
    intro σ hσ hsub
    have hc := hf σ hσ hsub
    rw [Clause.eval, List.any_eq_false] at hc ⊢
    intro l hl
    rcases hsubR l hl with rfl | hl'
    · simp [Lit.eval, matchAssign, p, hsub hpM]
    · exact hc l hl'
  · by_cases hhit : p.1 ∈ pDom n M ∨ p.2 ∈ pRan n M
    · apply hL M hM (by omega)
      intro σ hσ hsub
      have hc := hf σ hσ hsub
      rw [Clause.eval, List.any_eq_false] at hc ⊢
      intro l hl
      rcases hsubL l hl with rfl | hl'
      · have hnot : p ∉ σ := by
          intro hpσ
          rcases hhit with h1 | h2
          · obtain ⟨e, he, he1⟩ := Finset.mem_image.mp h1
            exact hpM (hσ.1 e (hsub he) p hpσ (Or.inl he1) ▸ he)
          · obtain ⟨e, he, he2⟩ := Finset.mem_image.mp h2
            exact hpM (hσ.1 e (hsub he) p hpσ (Or.inr he2) ▸ he)
        simp [Lit.eval, matchAssign, p, hnot]
      · exact hc l hl'
    · push Not at hhit
      have hM' := isPMatching_insert hM hhit.1 hhit.2
      have hcard' : (insert p M).card ≤ n - 1 := by
        have := Finset.card_insert_le p M; omega
      apply hR (insert p M) hM' hcard'
      intro σ hσ hsub
      have hc := hf σ hσ (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      rw [Clause.eval, List.any_eq_false] at hc ⊢
      intro l hl
      rcases hsubR l hl with rfl | hl'
      · simp [Lit.eval, matchAssign, p, hsub (Finset.mem_insert_self _ _)]
      · exact hc l hl'

/-! ## Section 3: Quadratic Total-Space Lower Bound on `phpCNF n` -/

/-- Set of distinct wide clause-sets (`card > r`) currently in blackboard configuration `cfg`. -/
def bigClauses (n r : Nat) (cfg : List (Clause ((n + 1) * n))) :
    Finset (Finset (Lit ((n + 1) * n))) :=
  (cfg.map clauseSet).toFinset.filter (fun s => r < s.card)

/-- A partial matching `M` literally satisfies a clause-set `s` if some literal `l ∈ s`
is forced `true` by every full matching extending `M`. -/
def matchSatSet (n : Nat) (M : Finset (Fin (n + 1) × Fin n))
    (s : Finset (Lit ((n + 1) * n))) : Prop :=
  ∃ l ∈ s, ∀ σ, IsFullMatching n σ → M ⊆ σ → l.eval (matchAssign n σ) = true

private theorem matchSatSet_clauseSet_iff {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    {c : Clause ((n + 1) * n)} :
    matchSatSet n M (clauseSet c) ↔ matchSatLit n M c := by
  constructor
  · rintro ⟨l, hl, h⟩; exact ⟨l, (mem_clauseSet_iff c l).mp hl, h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨l, (mem_clauseSet_iff c l).mpr hl, h⟩

private theorem matchSatSet_mono {n : Nat} {M₁ M₂ : Finset (Fin (n + 1) × Fin n)}
    {s : Finset (Lit ((n + 1) * n))} (hsub : M₁ ⊆ M₂) (hs : matchSatSet n M₁ s) :
    matchSatSet n M₂ s := by
  obtain ⟨l, hl, h⟩ := hs
  exact ⟨l, hl, fun σ hσ h2 => h σ hσ (Finset.Subset.trans hsub h2)⟩

private theorem matchSatSet_extract_edge {n : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsPMatching n M) {s : Finset (Lit ((n + 1) * n))} (hs : matchSatSet n M s) :
    ∃ e ∈ M, matchSatSet n {e} s := by
  obtain ⟨l, hl, h⟩ := hs
  have h1 : matchSatLit n M [l] := ⟨l, List.mem_cons_self, h⟩
  obtain ⟨e, heM, l', hl', h'⟩ := matchSatLit_extract_edge hM h1
  simp only [List.mem_singleton] at hl'; subst hl'
  exact ⟨e, heM, l', hl, h'⟩

private theorem bigClauses_card_lt {n r s : Nat} {cfg : List (Clause ((n + 1) * n))}
    (htot : cfgResTotalSpace cfg < s * (r + 1)) :
    (bigClauses n r cfg).card < s := by
  have hle : (bigClauses n r cfg).card * (r + 1) ≤ cfgResTotalSpace cfg := by
    calc (bigClauses n r cfg).card * (r + 1)
        = ∑ _ ∈ bigClauses n r cfg, (r + 1) := by simp
      _ ≤ ∑ cl ∈ bigClauses n r cfg, cl.card := by
          apply Finset.sum_le_sum
          intro cl hcl
          have := (Finset.mem_filter.mp hcl).2
          omega
      _ ≤ ∑ cl ∈ (cfg.map clauseSet).toFinset, cl.card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = cfgResTotalSpace cfg := rfl
  have hlt : (bigClauses n r cfg).card * (r + 1) < s * (r + 1) := lt_of_le_of_lt hle htot
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem bigClauses_append_single {n r : Nat} (cfg : List (Clause ((n + 1) * n)))
    (c : Clause ((n + 1) * n)) :
    bigClauses n r (cfg ++ [c]) =
      if r < (clauseSet c).card then insert (clauseSet c) (bigClauses n r cfg)
      else bigClauses n r cfg := by
  ext s
  split_ifs with hr
  · simp only [bigClauses, List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_filter, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨hmem | rfl, hcard⟩
      · exact Or.inr ⟨hmem, hcard⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hmem, hcard⟩)
      · exact ⟨Or.inr rfl, hr⟩
      · exact ⟨Or.inl hmem, hcard⟩
  · simp only [bigClauses, List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_filter, Finset.mem_union,
      Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨hmem | rfl, hcard⟩
      · exact ⟨hmem, hcard⟩
      · omega
    · rintro ⟨hmem, hcard⟩
      exact ⟨Or.inl hmem, hcard⟩

private theorem bigClauses_subset_of_mem {n r : Nat} {cfg₁ cfg₂ : List (Clause ((n + 1) * n))}
    (hsub : ∀ c ∈ cfg₁, c ∈ cfg₂) :
    bigClauses n r cfg₁ ⊆ bigClauses n r cfg₂ := by
  intro s hs
  simp only [bigClauses, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hs ⊢
  obtain ⟨⟨c, hc, rfl⟩, hcard⟩ := hs
  exact ⟨⟨c, hsub c hc, rfl⟩, hcard⟩

private theorem resSpaceRun_take_succ {n : Nat} (steps : List (ResSpaceStep n))
    {t : Nat} (ht : t < steps.length) :
    resSpaceRun [] (steps.take (t + 1)) = (steps[t]).next (resSpaceRun [] (steps.take t)) := by
  rw [List.take_succ_eq_append_getElem ht, resSpaceRun_append]
  rfl

private theorem resSpaceValid_at_take {n : Nat} {cnf : CNF n} {steps : List (ResSpaceStep n)}
    (hval : resSpaceValid cnf [] steps = true) {t : Nat} (ht : t < steps.length) :
    (steps[t]).isValid cnf (resSpaceRun [] (steps.take t)) = true := by
  have hsplit : steps = steps.take t ++ steps[t] :: steps.drop (t + 1) := by
    have h1 := List.take_append_drop t steps
    have h2 : steps.drop t = steps[t] :: steps.drop (t + 1) := List.drop_eq_getElem_cons ht
    rw [h2] at h1; exact h1.symm
  rw [hsplit, resSpaceValid_append] at hval
  simp only [resSpaceValid, Bool.and_eq_true] at hval
  exact hval.2.1

private theorem resSpaceRun_take_mem_trace {n : Nat} (steps : List (ResSpaceStep n))
    (t : Nat) :
    resSpaceRun [] (steps.take t) ∈ resSpaceTrace [] steps := by
  have haux : ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)) (k : Nat),
      resSpaceRun cfg (ss.take k) ∈ resSpaceTrace cfg ss := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro k; simp [resSpaceRun, resSpaceTrace]
    | cons s ss ih =>
        intro k
        cases k with
        | zero => simp [resSpaceRun, resSpaceTrace]
        | succ k' =>
            simp only [List.take_succ_cons, resSpaceRun, resSpaceTrace]
            exact List.mem_cons_of_mem _ (ih (s.next cfg) k')
  exact haux [] steps t

private theorem matchSatLit_of_big_mem {n r : Nat} {M : Finset (Fin (n + 1) × Fin n)}
    {cfg : List (Clause ((n + 1) * n))}
    (hbig : ∀ s ∈ bigClauses n r cfg, matchSatSet n M s)
    {c : Clause ((n + 1) * n)} (hc : c ∈ cfg) (hr : r < (clauseSet c).card) :
    matchSatLit n M c := by
  apply matchSatSet_clauseSet_iff.mp
  apply hbig (clauseSet c)
  simp only [bigClauses, Finset.mem_filter, List.mem_toFinset, List.mem_map]
  exact ⟨⟨c, hc, rfl⟩, hr⟩

private theorem resolve_not_matchFalsifies {n r : Nat} (hn : 2 ≤ n)
    {M : Finset (Fin (n + 1) × Fin n)} (hM : IsPMatching n M) (hMle : M.card ≤ n - 2)
    {cfg : List (Clause ((n + 1) * n))}
    (hbig : ∀ s ∈ bigClauses n r cfg, matchSatSet n M s)
    (hsmall : ∀ c ∈ cfg, (clauseSet c).card ≤ r → inMatchW n (n - 1) c)
    {cL cR c : Clause ((n + 1) * n)} (hcL : cL ∈ cfg) (hcR : cR ∈ cfg)
    (v : Fin ((n + 1) * n))
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    ¬ matchFalsifies n M c := by
  intro hf
  by_cases hLb : r < (clauseSet cL).card <;> by_cases hRb : r < (clauseSet cR).card
  · have hsatL := matchSatLit_of_big_mem hbig hcL hLb
    have hsatR := matchSatLit_of_big_mem hbig hcR hRb
    obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
    have heL := matchSatLit_eval_true hsatL hσ hsub
    have heR := matchSatLit_eval_true hsatR hσ hsub
    have heC := hf σ hσ hsub
    rw [Clause.eval, List.any_eq_false] at heC
    rw [Clause.eval, List.any_eq_true] at heL heR
    obtain ⟨lL, hlL, hLt⟩ := heL
    obtain ⟨lR, hlR, hRt⟩ := heR
    rcases hsubL lL hlL with rfl | hlLc
    · rcases hsubR lR hlR with rfl | hlRc
      · simp [Lit.eval] at hLt hRt; rw [hLt] at hRt; cases hRt
      · exact absurd hRt (heC lR hlRc)
    · exact absurd hLt (heC lL hlLc)
  · have hsatL := matchSatLit_of_big_mem hbig hcL hLb
    have hsmR := hsmall cR hcR (by omega)
    apply hsmR M hM (by omega)
    intro σ hσ hsub
    have heL := matchSatLit_eval_true hsatL hσ hsub
    have heC := hf σ hσ hsub
    rw [Clause.eval, List.any_eq_false] at heC
    rw [Clause.eval, List.any_eq_true] at heL
    obtain ⟨lL, hlL, hLt⟩ := heL
    have hvtrue : matchAssign n σ v = true := by
      rcases hsubL lL hlL with rfl | hlLc
      · simpa [Lit.eval] using hLt
      · exact absurd hLt (heC lL hlLc)
    rw [Clause.eval, List.any_eq_false]
    intro l hl
    rcases hsubR l hl with rfl | hlc
    · simp [Lit.eval, hvtrue]
    · exact heC l hlc
  · have hsmL := hsmall cL hcL (by omega)
    have hsatR := matchSatLit_of_big_mem hbig hcR hRb
    apply hsmL M hM (by omega)
    intro σ hσ hsub
    have heR := matchSatLit_eval_true hsatR hσ hsub
    have heC := hf σ hσ hsub
    rw [Clause.eval, List.any_eq_false] at heC
    rw [Clause.eval, List.any_eq_true] at heR
    obtain ⟨lR, hlR, hRt⟩ := heR
    have hvfalse : matchAssign n σ v = false := by
      rcases hsubR lR hlR with rfl | hlRc
      · simpa [Lit.eval] using hRt
      · exact absurd hRt (heC lR hlRc)
    rw [Clause.eval, List.any_eq_false]
    intro l hl
    rcases hsubL l hl with rfl | hlc
    · simp [Lit.eval, hvfalse]
    · exact heC l hlc
  · have hsmL := hsmall cL hcL (by omega)
    have hsmR := hsmall cR hcR (by omega)
    exact inMatchW_resolve hn v hsmL hsmR hsubL hsubR M hM hMle hf

private theorem extend_one_clause {n r : Nat}
    {M ρ : Finset (Fin (n + 1) × Fin n)} {cfg : List (Clause ((n + 1) * n))}
    (hM : IsPMatching n M) (hρ : ρ ⊆ M)
    (hcard : M.card ≤ ρ.card + (bigClauses n r cfg).card)
    (hbig : ∀ s ∈ bigClauses n r cfg, matchSatSet n M s)
    {c : Clause ((n + 1) * n)} (hnf : ¬ matchFalsifies n M c) :
    ∃ M', IsPMatching n M' ∧ ρ ⊆ M' ∧
      M'.card ≤ ρ.card + (bigClauses n r (cfg ++ [c])).card ∧
      ∀ s ∈ bigClauses n r (cfg ++ [c]), matchSatSet n M' s := by
  by_cases hhr : r < (clauseSet c).card
  · by_cases hmem : clauseSet c ∈ bigClauses n r cfg
    · refine ⟨M, hM, hρ, ?_, ?_⟩
      · simp only [bigClauses_append_single, hhr, ↓reduceIte, Finset.insert_eq_of_mem hmem]
        exact hcard
      · simp only [bigClauses_append_single, hhr, ↓reduceIte, Finset.insert_eq_of_mem hmem]
        exact hbig
    · have hex : ∃ σ, IsFullMatching n σ ∧ M ⊆ σ ∧ Clause.eval c (matchAssign n σ) = true := by
        by_contra hno; push Not at hno
        apply hnf; intro σ hσ hsub
        cases he : Clause.eval c (matchAssign n σ)
        · rfl
        · exact absurd he (hno σ hσ hsub)
      obtain ⟨σ, hσ, hMσ, heval⟩ := hex
      obtain ⟨e, heσ, hsat⟩ := matchSatLit_single_edge_of_full hσ heval
      let M' := insert e M
      have hM'σ : M' ⊆ σ := Finset.insert_subset heσ hMσ
      refine ⟨M', isPMatching_subset hM'σ hσ.1,
        Finset.Subset.trans hρ (Finset.subset_insert _ _), ?_, ?_⟩
      · simp only [bigClauses_append_single, hhr, ↓reduceIte, Finset.card_insert_of_notMem hmem]
        have := Finset.card_insert_le e M; dsimp only [M']; omega
      · intro s hs
        simp only [bigClauses_append_single, hhr, ↓reduceIte] at hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact matchSatSet_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e M))
            (matchSatSet_clauseSet_iff.mpr hsat)
        · exact matchSatSet_mono (Finset.subset_insert e M) (hbig s hs')
  · refine ⟨M, hM, hρ, ?_, ?_⟩
    · simp only [bigClauses_append_single, hhr, ↓reduceIte]; exact hcard
    · simp only [bigClauses_append_single, hhr, ↓reduceIte]; exact hbig

/-- **Sharp Quadratic Total-Space Lower Bound for `ResSpaceProof (phpCNF n)`:**
for every `n : Nat` and every Blackboard Resolution refutation `π : ResSpaceProof (phpCNF n)`,
`n ^ 2 / 4 ≤ resTotalSpace π`. -/
theorem php_resSpace_totalSpace_sharp_lb (n : Nat) (π : ResSpaceProof (phpCNF n)) :
    n ^ 2 / 4 ≤ resTotalSpace π := by
  by_cases hn2 : n < 2
  · have h0 : n ^ 2 / 4 = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> decide
    rw [h0]; exact Nat.zero_le _
  · have hn : 2 ≤ n := by omega
    let r : Nat := (n - 1) / 2
    let s : Nat := n / 2
    have hrs : r + s = n - 1 := by dsimp only [r, s]; omega
    have hs_pos : 1 ≤ s := by dsimp only [s]; omega
    have hsr_ge : n ^ 2 / 4 ≤ s * (r + 1) := by
      dsimp only [r, s]
      have hdiv := Nat.div_add_mod n 2
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hq : n = 2 * (n / 2) := by omega
        have hr_eq : (n - 1) / 2 + 1 = n / 2 := by omega
        rw [hr_eq]
        have hsq : n ^ 2 = 4 * ((n / 2) * (n / 2)) := by
          calc n ^ 2 = n * n := Nat.pow_two n
            _ = (2 * (n / 2)) * (2 * (n / 2)) := by rw [← hq]
            _ = 4 * ((n / 2) * (n / 2)) := by ring
        rw [hsq, Nat.mul_div_right _ (by omega)]
      · have hq : n = 2 * (n / 2) + 1 := by omega
        have hr_eq : (n - 1) / 2 + 1 = n / 2 + 1 := by omega
        rw [hr_eq]
        have hsq : n ^ 2 = 4 * ((n / 2) * (n / 2 + 1)) + 1 := by
          calc n ^ 2 = n * n := Nat.pow_two n
            _ = (2 * (n / 2) + 1) * (2 * (n / 2) + 1) := by rw [← hq]
            _ = 4 * ((n / 2) * (n / 2 + 1)) + 1 := by ring
        rw [hsq]
        have : (4 * ((n / 2) * (n / 2 + 1)) + 1) / 4 = (n / 2) * (n / 2 + 1) := by omega
        omega
    by_contra hlt_tot
    have htot_lt : resTotalSpace π < s * (r + 1) := by omega
    let cfgAt : Nat → List (Clause ((n + 1) * n)) := fun t => resSpaceRun [] (π.steps.take t)
    have hbig_lt : ∀ t, (bigClauses n r (cfgAt t)).card < s := fun t =>
      bigClauses_card_lt (lt_of_le_of_lt
        (cfgResTotalSpace_le_resTotalSpace π (resSpaceRun_take_mem_trace π.steps t)) htot_lt)
    have hbad_ex : ∃ t, t ≤ π.steps.length ∧
        ∃ c ∈ cfgAt t, (clauseSet c).card ≤ r ∧ ¬ inMatchW n r c := by
      refine ⟨π.steps.length, le_rfl, [], ?_, by simp [clauseSet], ?_⟩
      · simpa [cfgAt] using π.derives_nil
      · intro hW
        exact hW ∅ (isPMatching_empty n) (by simp) (fun σ _ _ => rfl)
    classical
    let tStar := Nat.find hbad_ex
    obtain ⟨htStar_le, cStar, hcStar_mem, hcStar_small, hcStar_bad⟩ := Nat.find_spec hbad_ex
    have htStar_pos : 1 ≤ tStar := by
      by_contra h0
      have hz : tStar = 0 := by omega
      have h0mem : cStar ∈ cfgAt 0 := by
        have htmp : cStar ∈ cfgAt tStar := hcStar_mem
        rwa [hz] at htmp
      simp [cfgAt, resSpaceRun] at h0mem
    have hprev_small : ∀ t < tStar, ∀ c ∈ cfgAt t, (clauseSet c).card ≤ r →
        inMatchW n (n - 1) c := by
      intro t ht c hc hcr
      have hWr : inMatchW n r c := by
        by_contra hnot
        exact Nat.find_min hbad_ex ht ⟨by omega, c, hc, hcr, hnot⟩
      exact inMatchW_width_jump (by omega) hcr hWr
    have hρ_ex : ∃ ρ, IsPMatching n ρ ∧ ρ.card ≤ r ∧ matchFalsifies n ρ cStar := by
      by_contra hno; push Not at hno
      exact hcStar_bad hno
    obtain ⟨ρ, hρ_match, hρ_card, hρ_fals⟩ := hρ_ex
    have hinv : ∀ t, t < tStar →
        ∃ M, IsPMatching n M ∧ ρ ⊆ M ∧
          M.card ≤ ρ.card + (bigClauses n r (cfgAt t)).card ∧
          ∀ cl ∈ bigClauses n r (cfgAt t), matchSatSet n M cl := by
      intro t
      induction t with
      | zero =>
          intro _
          refine ⟨ρ, hρ_match, Finset.Subset.rfl, by simp, fun cl hcl => ?_⟩
          simp [cfgAt, resSpaceRun, bigClauses] at hcl
      | succ t ih =>
          intro ht1
          obtain ⟨M, hM, hρM, hMcard, hMbig⟩ := ih (by omega)
          have hMle : M.card ≤ n - 2 := by
            have := hbig_lt t; omega
          have ht_len : t < π.steps.length := by omega
          have hnext : cfgAt (t + 1) = (π.steps[t]).next (cfgAt t) :=
            resSpaceRun_take_succ π.steps ht_len
          have hval := resSpaceValid_at_take π.valid ht_len
          rw [hnext]
          let xs := cfgAt t
          have hxs : resSpaceRun [] (π.steps.take t) = xs := rfl
          cases hst : π.steps[t] with
          | axiomClause c =>
              rw [hst] at hval
              have hc_mem : c ∈ phpCNF n := of_decide_eq_true hval
              have hnf : ¬ matchFalsifies n M c := inMatchW_phpCNF (by omega) hc_mem M hM (by omega)
              exact extend_one_clause hM hρM hMcard hMbig hnf
          | weaken idx c =>
              rw [hst, hxs] at hval
              simp only [ResSpaceStep.isValid] at hval
              cases hget : xs[idx]? with
              | none => rw [hget] at hval; cases hval
              | some c0 =>
                  rw [hget] at hval
                  have hc0_mem : c0 ∈ cfgAt t := List.mem_of_getElem? hget
                  have hsub0 : ∀ l ∈ c0, l ∈ c := by
                    intro l hl
                    have := List.all_eq_true.mp hval l hl
                    exact of_decide_eq_true this
                  have hnf : ¬ matchFalsifies n M c := by
                    intro hf
                    have hf0 : matchFalsifies n M c0 := fun σ hσ hsub => by
                      have hc := hf σ hσ hsub
                      rw [Clause.eval, List.any_eq_false] at hc ⊢
                      intro l hl; exact hc l (hsub0 l hl)
                    by_cases h0b : r < (clauseSet c0).card
                    · obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
                      have ht0 := matchSatLit_eval_true (matchSatLit_of_big_mem hMbig hc0_mem h0b) hσ hsub
                      have hf0' := hf0 σ hσ hsub
                      rw [ht0] at hf0'; cases hf0'
                    · exact hprev_small t (by omega) c0 hc0_mem (by omega) M hM (by omega) hf0
                  exact extend_one_clause hM hρM hMcard hMbig hnf
          | resolve v iL iR c =>
              rw [hst, hxs] at hval
              simp only [ResSpaceStep.isValid] at hval
              cases hgL : xs[iL]? with
              | none => rw [hgL] at hval; cases hval
              | some cL =>
                  cases hgR : xs[iR]? with
                  | none => rw [hgL, hgR] at hval; cases hval
                  | some cR =>
                      rw [hgL, hgR] at hval
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hval
                      have hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c := fun l hl => hval.1.2 l hl
                      have hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c := fun l hl => hval.2 l hl
                      have hnf := resolve_not_matchFalsifies hn hM hMle hMbig
                        (hprev_small t (by omega)) (List.mem_of_getElem? hgL)
                        (List.mem_of_getElem? hgR) v hsubL hsubR
                      exact extend_one_clause hM hρM hMcard hMbig hnf
          | erase keep =>
              rw [hst] at hval
              simp only [ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true] at hval
              have hsub_cfg : ∀ c ∈ ResSpaceStep.next (cfgAt t) (.erase keep), c ∈ cfgAt t := by
                intro c hc
                simp only [ResSpaceStep.next, List.mem_map] at hc
                obtain ⟨i, hi, rfl⟩ := hc
                have hi_lt : i < (cfgAt t).length := hval.2 i hi
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
                exact List.getElem_mem hi_lt
              have hbig_sub := bigClauses_subset_of_mem (r := r) hsub_cfg
              let B := bigClauses n r (ResSpaceStep.next (cfgAt t) (.erase keep))
              have hpick : ∀ cl ∈ B, ∃ e ∈ M, matchSatSet n {e} cl :=
                fun cl hcl => matchSatSet_extract_edge hM (hMbig cl (hbig_sub hcl))
              by_cases hBe : B = ∅
              · refine ⟨ρ, hρ_match, Finset.Subset.rfl, by simp, fun cl hcl => ?_⟩
                change cl ∈ B at hcl; rw [hBe] at hcl; exact absurd hcl (Finset.notMem_empty cl)
              · obtain ⟨cl0, hcl0⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
                obtain ⟨e0, _, _⟩ := hpick cl0 hcl0
                let pick : Finset (Lit ((n + 1) * n)) → Fin (n + 1) × Fin n :=
                  fun cl => if h : cl ∈ B then Classical.choose (hpick cl h) else e0
                let M' := ρ ∪ B.image pick
                have hM'M : M' ⊆ M := by
                  refine Finset.union_subset hρM ?_
                  intro e he
                  obtain ⟨cl, hcl, rfl⟩ := Finset.mem_image.mp he
                  simp only [pick, hcl, ↓reduceDIte]
                  exact (Classical.choose_spec (hpick cl hcl)).1
                refine ⟨M', isPMatching_subset hM'M hM, Finset.subset_union_left, ?_, ?_⟩
                · exact le_trans (Finset.card_union_le _ _)
                    (Nat.add_le_add_left Finset.card_image_le ρ.card)
                · intro cl hcl
                  change cl ∈ B at hcl
                  have hmem' : pick cl ∈ M' :=
                    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨cl, hcl, rfl⟩)
                  simp only [pick, hcl, ↓reduceDIte] at hmem'
                  exact matchSatSet_mono (Finset.singleton_subset_iff.mpr hmem')
                    (Classical.choose_spec (hpick cl hcl)).2
    obtain ⟨M, hM, hρM, hMcard, hMbig⟩ := hinv (tStar - 1) (by omega)
    have hMle : M.card ≤ n - 2 := by
      have := hbig_lt (tStar - 1); omega
    have hM_fals : matchFalsifies n M cStar := matchFalsifies_mono hρM hρ_fals
    have ht_len : tStar - 1 < π.steps.length := by omega
    have hnext : cfgAt tStar = (π.steps[tStar - 1]).next (cfgAt (tStar - 1)) := by
      have h1 := resSpaceRun_take_succ π.steps ht_len
      rwa [Nat.sub_add_cancel htStar_pos] at h1
    have hval := resSpaceValid_at_take π.valid ht_len
    rw [hnext] at hcStar_mem
    have hcStar_not_prev : cStar ∉ cfgAt (tStar - 1) := fun hprev =>
      hcStar_bad (inMatchW_mono (by omega) (hprev_small (tStar - 1) (by omega) cStar hprev hcStar_small))
    let xsPrev := cfgAt (tStar - 1)
    have hxsPrev : resSpaceRun [] (π.steps.take (tStar - 1)) = xsPrev := rfl
    cases hst : π.steps[tStar - 1] with
    | axiomClause c =>
        rw [hst] at hval hcStar_mem
        simp only [ResSpaceStep.next, List.mem_append, List.mem_singleton] at hcStar_mem
        rcases hcStar_mem with hprev | rfl
        · exact hcStar_not_prev hprev
        · exact inMatchW_phpCNF (by omega) (of_decide_eq_true hval) M hM (by omega) hM_fals
    | weaken idx c =>
        rw [hst, hxsPrev] at hval
        rw [hst] at hcStar_mem
        simp only [ResSpaceStep.next, List.mem_append, List.mem_singleton] at hcStar_mem
        rcases hcStar_mem with hprev | rfl
        · exact hcStar_not_prev hprev
        · simp only [ResSpaceStep.isValid] at hval
          cases hget : xsPrev[idx]? with
          | none => rw [hget] at hval; cases hval
          | some c0 =>
              rw [hget] at hval
              have hc0_mem : c0 ∈ cfgAt (tStar - 1) := List.mem_of_getElem? hget
              have hsub0 : ∀ l ∈ c0, l ∈ cStar := fun l hl =>
                of_decide_eq_true (List.all_eq_true.mp hval l hl)
              have hf0 : matchFalsifies n M c0 := fun σ hσ hsub => by
                have hc := hM_fals σ hσ hsub
                rw [Clause.eval, List.any_eq_false] at hc ⊢
                intro l hl; exact hc l (hsub0 l hl)
              by_cases h0b : r < (clauseSet c0).card
              · obtain ⟨σ, hσ, hsub⟩ := isPMatching_extend_full hM
                have ht0 := matchSatLit_eval_true (matchSatLit_of_big_mem hMbig hc0_mem h0b) hσ hsub
                have hf0' := hf0 σ hσ hsub
                rw [ht0] at hf0'; cases hf0'
              · exact hprev_small (tStar - 1) (by omega) c0 hc0_mem (by omega) M hM (by omega) hf0
    | resolve v iL iR c =>
        rw [hst, hxsPrev] at hval
        rw [hst] at hcStar_mem
        simp only [ResSpaceStep.next, List.mem_append, List.mem_singleton] at hcStar_mem
        rcases hcStar_mem with hprev | rfl
        · exact hcStar_not_prev hprev
        · simp only [ResSpaceStep.isValid] at hval
          cases hgL : xsPrev[iL]? with
          | none => rw [hgL] at hval; cases hval
          | some cL =>
              cases hgR : xsPrev[iR]? with
              | none => rw [hgL, hgR] at hval; cases hval
              | some cR =>
                  rw [hgL, hgR] at hval
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hval
                  exact resolve_not_matchFalsifies hn hM hMle hMbig
                    (hprev_small (tStar - 1) (by omega)) (List.mem_of_getElem? hgL)
                    (List.mem_of_getElem? hgR) v (fun l hl => hval.1.2 l hl)
                    (fun l hl => hval.2 l hl) hM_fals
    | erase keep =>
        rw [hst] at hval hcStar_mem
        simp only [ResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hval
        simp only [ResSpaceStep.next, List.mem_map] at hcStar_mem
        obtain ⟨i, hi, rfl⟩ := hcStar_mem
        have hi_lt : i < (cfgAt (tStar - 1)).length := hval.2 i hi
        apply hcStar_not_prev
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
        exact List.getElem_mem hi_lt

/-- **Quadratic Total-Space Lower Bound on `ResSpaceProof (phpCNF n)` (`n² / 64` form):**
for every `n : Nat` and `π : ResSpaceProof (phpCNF n)`, `n ^ 2 / 64 ≤ resTotalSpace π`. -/
theorem php_resSpace_totalSpace_quadratic_lb (n : Nat) (π : ResSpaceProof (phpCNF n)) :
    n ^ 2 / 64 ≤ resTotalSpace π :=
  le_trans (Nat.div_le_div_left (by omega : 4 ≤ 64) (by omega))
    (php_resSpace_totalSpace_sharp_lb n π)

/-- **Sharp Quadratic Total-Space Lower Bound on `ResConfigProof (phpCNF n)`:**
for every `n : Nat` and every weakening-free `π : ResConfigProof (phpCNF n)`,
`n ^ 2 / 4 ≤ π.totalSpace`. -/
theorem php_totalSpace_sharp_lb (n : Nat) (π : ResConfigProof (phpCNF n)) :
    n ^ 2 / 4 ≤ π.totalSpace := by
  have h := php_resSpace_totalSpace_sharp_lb n π.toResSpace
  rwa [(resConfig_toResSpace_preserves π).2.2] at h

/-- **Bonacina–Galesi–Thapen Quadratic Total-Space Lower Bound (`php_totalSpace_quadratic_lb`):**
for every `n ≥ 8` and every `π : ResConfigProof (phpCNF n)`, `n ^ 2 / 64 ≤ π.totalSpace`. -/
theorem php_totalSpace_quadratic_lb (n : Nat) (_hn : 8 ≤ n) (π : ResConfigProof (phpCNF n)) :
    n ^ 2 / 64 ≤ π.totalSpace :=
  le_trans (Nat.div_le_div_left (by omega : 4 ≤ 64) (by omega))
    (php_totalSpace_sharp_lb n π)

/-! ## Section 4: Cross-System Separation (Constant CP Line Space vs. Quadratic Resolution Total Space) -/

/-- **Constant-Space Cutting Planes vs. Quadratic Total-Space Resolution on `phpCNF n`:**
for every `n : Nat`, Cutting Planes refutes `phpCNF n` in polynomial length
(`≤ 12 * (n + 1) ^ 3 + 20`), linear coefficients (`≤ n + 1`), and constant line space `≤ 4`,
whereas every Blackboard Resolution refutation (both `ResSpaceProof` and `ResConfigProof`)
requires quadratic total literal space `≥ n ^ 2 / 4` (hence `≥ n ^ 2 / 64`). -/
theorem cp_const_line_space_vs_res_quadratic_total_space (n : Nat) :
    (∃ π_cp : CPSpaceProof (phpCNF n),
      π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
      cpLineSpace π_cp ≤ 4 ∧
      cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
    (∀ π_res : ResSpaceProof (phpCNF n), n ^ 2 / 4 ≤ resTotalSpace π_res) ∧
    (∀ π_cfg : ResConfigProof (phpCNF n), n ^ 2 / 4 ≤ π_cfg.totalSpace) := by
  let cp := cp_php_poly_length_log_space n
  exact ⟨⟨cp.1, cp.2.1, cp.2.2.2.1, cp.2.2.2.2⟩,
    php_resSpace_totalSpace_sharp_lb n,
    php_totalSpace_sharp_lb n⟩

end BonacinaTotalSpaceLowerBounds
end PNP

