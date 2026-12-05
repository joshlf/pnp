/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rice53IndexSetAndRecursionCore

/-!
# Rice's Theorem and the `RE` vs. `co-RE` Index-Set Dichotomy (Rice 1953)

This module formalizes Rice's Theorem and the sharp many-one reductions characterizing
non-RE and non-co-RE extensional index sets from H. G. Rice, *Classes of recursively
enumerable sets and their decision problems*, Transactions of the American Mathematical
Society 74(2):358–366 (March 1953), `doi:10.1090/s0002-9947-1953-0053041-6`.

## Relation to Prior Mathlib Results

Mathlib's `Mathlib.Computability.Halting` (Mario Carneiro) already proves the basic
uncomputability form of Rice's theorem (`ComputablePred.rice` and `ComputablePred.rice₂`)
via Kleene's second recursion theorem on `Nat.Partrec.Code`. Here we prove BOTH:

1. **Sharp many-one reduction proofs** (`K ≤_m IndexSet 𝒜` when `∅ ∉ 𝒜`, and
   `Kᶜ ≤_m IndexSet 𝒜` when `∅ ∈ 𝒜`, and the analogous reductions for `FnIndexSet ℱ`
   relative to the everywhere-divergent function `fun _ => Part.none`), which yield the
   stronger `RE` / `co-RE` non-membership obstructions needed for Rice–Shapiro; and
2. **Short Kleene fixed-point proofs** (`rice53_rices_theorem_sets_via_kleene` and
   `rice53_rices_theorem_fns_via_kleene`) directly on `ℕ`-indexed `W` and `phi`.

## Main Results

- `K_red_IndexSet_of_empty_not_mem`, `K_compl_red_IndexSet_of_empty_mem`: sharp reductions
  from `K` and `Kᶜ` into nontrivial `IndexSet 𝒜`.
- `rice53_rices_theorem_sets`, `rice53_rices_theorem_sets_via_kleene`: Rice's Theorem for
  extensional index sets of RE sets (`¬ ComputablePred (IndexSet 𝒜)`).
- `rice53_rices_theorem_fns`, `rice53_rices_theorem_fns_via_kleene`: Rice's Theorem for
  extensional index sets of partial recursive functions (`¬ ComputablePred (FnIndexSet ℱ)`).
- `rice53_nonempty_in_re_not_core`: `NONEMPTY := { e | (W e).Nonempty }` is `RE` yet not
  `co-RE` (hence not computable).
- `rice53_empty_in_core_not_re`: `EMPTY := { e | W e = ∅ }` is `co-RE` yet not `RE` (hence
  not computable).
-/

namespace PNP.Rice53

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Sharp Many-One Reductions and Rice's Theorem for RE Sets -/

/-- **Sharp `K`-reduction for `∅ ∉ 𝒜`:** If `∅ ∉ 𝒜` and some RE set `W e₁` belongs to `𝒜`,
then the diagonal halting set `K` many-one reduces to `IndexSet 𝒜`. -/
theorem K_red_IndexSet_of_empty_not_mem {𝒜 : Set (Set ℕ)}
    (hEmpty : (∅ : Set ℕ) ∉ 𝒜) (hWitness : ∃ e₁ : ℕ, W e₁ ∈ 𝒜) :
    ManyOneRed K (IndexSet 𝒜) := by
  obtain ⟨e₁, he₁⟩ := hWitness
  have hg : Partrec₂ (fun x y : ℕ => (phi x x).bind fun _ => phi e₁ y) :=
    (partrec₂_phi.comp Computable.fst Computable.fst).bind
      (partrec₂_phi.comp (Computable.const e₁) (Computable.snd.comp Computable.fst)).to₂
  obtain ⟨s, hsComp, hsEval⟩ := smn hg
  refine ⟨s, hsComp, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have hW : W (s x) = W e₁ := by
      ext y
      simp only [W, Set.mem_ofPred_eq, hsEval, Part.bind_dom]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hx, hy⟩⟩
    simp only [IndexSet, Set.mem_ofPred_eq, hW]
    exact ⟨fun _ => he₁, fun _ => hx⟩
  · have hW : W (s x) = ∅ := by
      ext y
      simp only [W, Set.mem_ofPred_eq, hsEval, Part.bind_dom, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hdom, _⟩
      exact hx hdom
    simp only [IndexSet, Set.mem_ofPred_eq, hW]
    exact ⟨fun h => absurd h hx, fun h => absurd h hEmpty⟩

/-- **Sharp `Kᶜ`-reduction for `∅ ∈ 𝒜`:** If `∅ ∈ 𝒜` and some RE set `W e₂` does not belong
to `𝒜`, then `Kᶜ` many-one reduces to `IndexSet 𝒜`. -/
theorem K_compl_red_IndexSet_of_empty_mem {𝒜 : Set (Set ℕ)}
    (hEmpty : (∅ : Set ℕ) ∈ 𝒜) (hWitness : ∃ e₂ : ℕ, W e₂ ∉ 𝒜) :
    ManyOneRed Kᶜ (IndexSet 𝒜) := by
  have hred : ManyOneRed K (IndexSet 𝒜ᶜ) :=
    K_red_IndexSet_of_empty_not_mem (by simpa using hEmpty) (by simpa using hWitness)
  simpa [IndexSet_compl] using hred.compl

/-- If `∅ ∉ 𝒜` and `𝒜` contains an RE set, then `IndexSet 𝒜` is NOT co-RE. -/
theorem IndexSet_not_core_of_empty_not_mem {𝒜 : Set (Set ℕ)}
    (hEmpty : (∅ : Set ℕ) ∉ 𝒜) (hWitness : ∃ e₁ : ℕ, W e₁ ∈ 𝒜) :
    ¬ REPred (IndexSet 𝒜)ᶜ :=
  not_core_of_K_red (K_red_IndexSet_of_empty_not_mem hEmpty hWitness)

/-- If `∅ ∈ 𝒜` and `𝒜` omits an RE set, then `IndexSet 𝒜` is NOT RE. -/
theorem IndexSet_not_re_of_empty_mem {𝒜 : Set (Set ℕ)}
    (hEmpty : (∅ : Set ℕ) ∈ 𝒜) (hWitness : ∃ e₂ : ℕ, W e₂ ∉ 𝒜) :
    ¬ REPred (IndexSet 𝒜) :=
  not_re_of_K_compl_red (K_compl_red_IndexSet_of_empty_mem hEmpty hWitness)

/-- **Flagship Theorem 1a — Rice's Theorem for RE Sets (Direct Many-One Reduction Proof):**
For every nontrivial family `𝒜` of RE sets (`(∃ e₁, W e₁ ∈ 𝒜) ∧ (∃ e₂, W e₂ ∉ 𝒜)`), its
extensional index set `IndexSet 𝒜` is not computable. -/
theorem rice53_rices_theorem_sets {𝒜 : Set (Set ℕ)}
    (hNontriv : (∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) :
    ¬ ComputablePred (IndexSet 𝒜) := by
  by_cases hEmpty : (∅ : Set ℕ) ∈ 𝒜
  · exact not_computable_of_K_compl_red (K_compl_red_IndexSet_of_empty_mem hEmpty hNontriv.2)
  · exact not_computable_of_K_red (K_red_IndexSet_of_empty_not_mem hEmpty hNontriv.1)

/-- **Rice's Theorem for RE Sets (5-Line Kleene Fixed-Point Proof):** Independent proof of
`¬ ComputablePred (IndexSet 𝒜)` directly from `kleene_fixed_point_W`. -/
theorem rice53_rices_theorem_sets_via_kleene {𝒜 : Set (Set ℕ)}
    (hNontriv : (∃ e₁ : ℕ, W e₁ ∈ 𝒜) ∧ (∃ e₂ : ℕ, W e₂ ∉ 𝒜)) :
    ¬ ComputablePred (IndexSet 𝒜) := by
  rintro hComp
  obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hNontriv
  obtain ⟨d, hdComp, hdEq⟩ := ComputablePred.computable_iff.mp hComp
  have hf : Computable (fun e : ℕ => cond (d e) e₂ e₁) :=
    Computable.cond hdComp (Computable.const e₂) (Computable.const e₁)
  obtain ⟨e, he⟩ := kleene_fixed_point_W hf
  have hmem : e ∈ IndexSet 𝒜 ↔ d e = true := by
    have := congrFun hdEq e
    exact of_eq this
  cases hde : d e
  · have hnot : W e ∉ 𝒜 := by
      intro hW
      have := hmem.mp hW
      rw [hde] at this
      exact Bool.false_ne_true this
    have hfe : W (cond (d e) e₂ e₁) = W e₁ := by simp [hde]
    exact hnot (he ▸ hfe ▸ he₁)
  · have hyes : W e ∈ 𝒜 := hmem.mpr hde
    have hfe : W (cond (d e) e₂ e₁) = W e₂ := by simp [hde]
    exact he₂ (hfe ▸ he ▸ hyes)

/-- Complete decidability characterization of `IndexSet 𝒜`: it is computable iff `𝒜` is
trivial on the class of RE sets. -/
theorem computablePred_IndexSet_iff (𝒜 : Set (Set ℕ)) :
    ComputablePred (IndexSet 𝒜) ↔ (∀ e : ℕ, W e ∉ 𝒜) ∨ (∀ e : ℕ, W e ∈ 𝒜) := by
  constructor
  · intro hComp
    by_contra h
    push Not at h
    exact rice53_rices_theorem_sets h hComp
  · rintro (hNone | hAll)
    · refine ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, ?_⟩
      funext e
      exact propext ⟨fun h => absurd h (hNone e), fun h => absurd h Bool.false_ne_true⟩
    · refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
      funext e
      exact propext ⟨fun _ => rfl, fun _ => hAll e⟩

/-! ## Section 2: Sharp Many-One Reductions and Rice's Theorem for Partial Functions -/

/-- The everywhere-divergent partial function `⊥ : ℕ →. ℕ`. -/
def botFn : ℕ →. ℕ :=
  fun _ => Part.none

/-- **Sharp `K`-reduction for `botFn ∉ ℱ`:** If `botFn ∉ ℱ` and some partial recursive
function `phi e₁` belongs to `ℱ`, then `K ≤_m FnIndexSet ℱ`. -/
theorem K_red_FnIndexSet_of_none_not_mem {ℱ : Set (ℕ →. ℕ)}
    (hBot : botFn ∉ ℱ) (hWitness : ∃ e₁ : ℕ, phi e₁ ∈ ℱ) :
    ManyOneRed K (FnIndexSet ℱ) := by
  obtain ⟨e₁, he₁⟩ := hWitness
  have hg : Partrec₂ (fun x y : ℕ => (phi x x).bind fun _ => phi e₁ y) :=
    (partrec₂_phi.comp Computable.fst Computable.fst).bind
      (partrec₂_phi.comp (Computable.const e₁) (Computable.snd.comp Computable.fst)).to₂
  obtain ⟨s, hsComp, hsEval⟩ := smn hg
  refine ⟨s, hsComp, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have hphi : phi (s x) = phi e₁ := by
      funext y
      rw [hsEval]
      exact Part.ext fun z => by
        simp only [Part.mem_bind_iff]
        exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨(phi x x).get hx, Part.get_mem hx, hz⟩⟩
    simp only [FnIndexSet, Set.mem_ofPred_eq, hphi]
    exact ⟨fun _ => he₁, fun _ => hx⟩
  · have hphi : phi (s x) = botFn := by
      funext y
      rw [hsEval]
      exact Part.ext fun z => by
        refine ⟨?_, fun h => False.elim h.fst⟩
        rw [Part.mem_bind_iff]
        rintro ⟨a, ha, _⟩
        exact False.elim (hx (Part.dom_iff_mem.mpr ⟨a, ha⟩))
    simp only [FnIndexSet, Set.mem_ofPred_eq, hphi]
    exact ⟨fun h => absurd h hx, fun h => absurd h hBot⟩

/-- **Sharp `Kᶜ`-reduction for `botFn ∈ ℱ`:** If `botFn ∈ ℱ` and some partial recursive
function `phi e₂` does not belong to `ℱ`, then `Kᶜ ≤_m FnIndexSet ℱ`. -/
theorem K_compl_red_FnIndexSet_of_none_mem {ℱ : Set (ℕ →. ℕ)}
    (hBot : botFn ∈ ℱ) (hWitness : ∃ e₂ : ℕ, phi e₂ ∉ ℱ) :
    ManyOneRed Kᶜ (FnIndexSet ℱ) := by
  have hred : ManyOneRed K (FnIndexSet ℱᶜ) :=
    K_red_FnIndexSet_of_none_not_mem (by simpa using hBot) (by simpa using hWitness)
  simpa [FnIndexSet_compl] using hred.compl

/-- **Flagship Theorem 1b — Rice's Theorem for Partial Functions (Direct Reduction Proof):**
For every nontrivial family `ℱ` of partial recursive functions
(`(∃ e₁, phi e₁ ∈ ℱ) ∧ (∃ e₂, phi e₂ ∉ ℱ)`), `FnIndexSet ℱ` is not computable. -/
theorem rice53_rices_theorem_fns {ℱ : Set (ℕ →. ℕ)}
    (hNontriv : (∃ e₁ : ℕ, phi e₁ ∈ ℱ) ∧ (∃ e₂ : ℕ, phi e₂ ∉ ℱ)) :
    ¬ ComputablePred (FnIndexSet ℱ) := by
  by_cases hBot : botFn ∈ ℱ
  · exact not_computable_of_K_compl_red (K_compl_red_FnIndexSet_of_none_mem hBot hNontriv.2)
  · exact not_computable_of_K_red (K_red_FnIndexSet_of_none_not_mem hBot hNontriv.1)

/-- **Rice's Theorem for Partial Functions (5-Line Kleene Fixed-Point Proof):** Independent
proof of `¬ ComputablePred (FnIndexSet ℱ)` from `kleene_fixed_point`. -/
theorem rice53_rices_theorem_fns_via_kleene {ℱ : Set (ℕ →. ℕ)}
    (hNontriv : (∃ e₁ : ℕ, phi e₁ ∈ ℱ) ∧ (∃ e₂ : ℕ, phi e₂ ∉ ℱ)) :
    ¬ ComputablePred (FnIndexSet ℱ) := by
  rintro hComp
  obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hNontriv
  obtain ⟨d, hdComp, hdEq⟩ := ComputablePred.computable_iff.mp hComp
  have hf : Computable (fun e : ℕ => cond (d e) e₂ e₁) :=
    Computable.cond hdComp (Computable.const e₂) (Computable.const e₁)
  obtain ⟨e, he⟩ := kleene_fixed_point hf
  have hmem : e ∈ FnIndexSet ℱ ↔ d e = true := by
    have := congrFun hdEq e
    exact of_eq this
  cases hde : d e
  · have hnot : phi e ∉ ℱ := by
      intro hF
      have := hmem.mp hF
      rw [hde] at this
      exact Bool.false_ne_true this
    have hfe : phi (cond (d e) e₂ e₁) = phi e₁ := by simp [hde]
    exact hnot (he ▸ hfe ▸ he₁)
  · have hyes : phi e ∈ ℱ := hmem.mpr hde
    have hfe : phi (cond (d e) e₂ e₁) = phi e₂ := by simp [hde]
    exact he₂ (hfe ▸ he ▸ hyes)

/-- Complete decidability characterization of `FnIndexSet ℱ`: it is computable iff `ℱ` is
trivial on the class of partial recursive functions. -/
theorem computablePred_FnIndexSet_iff (ℱ : Set (ℕ →. ℕ)) :
    ComputablePred (FnIndexSet ℱ) ↔ (∀ e : ℕ, phi e ∉ ℱ) ∨ (∀ e : ℕ, phi e ∈ ℱ) := by
  constructor
  · intro hComp
    by_contra h
    push Not at h
    exact rice53_rices_theorem_fns h hComp
  · rintro (hNone | hAll)
    · refine ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, ?_⟩
      funext e
      exact propext ⟨fun h => absurd h (hNone e), fun h => absurd h Bool.false_ne_true⟩
    · refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
      funext e
      exact propext ⟨fun _ => rfl, fun _ => hAll e⟩

/-! ## Section 3: Strict `RE` vs. `co-RE` Index-Set Dichotomy (`NONEMPTY` and `EMPTY`) -/

/-- The index set of nonempty RE sets: `NONEMPTY := { e : ℕ | (W e).Nonempty }`. -/
def NONEMPTY : Set ℕ :=
  { e : ℕ | (W e).Nonempty }

/-- The index set of the empty RE set: `EMPTY := { e : ℕ | W e = ∅ }`. -/
def EMPTY : Set ℕ :=
  { e : ℕ | W e = ∅ }

/-- `NONEMPTY` is an extensional index set. -/
theorem NONEMPTY_eq_IndexSet : NONEMPTY = IndexSet { L : Set ℕ | L.Nonempty } :=
  rfl

/-- `EMPTY` is an extensional index set. -/
theorem EMPTY_eq_IndexSet : EMPTY = IndexSet { (∅ : Set ℕ) } :=
  rfl

/-- `EMPTY` is the exact complement of `NONEMPTY`. -/
theorem EMPTY_eq_NONEMPTY_compl : EMPTY = NONEMPTYᶜ := by
  ext e
  simp [EMPTY, NONEMPTY, Set.not_nonempty_iff_eq_empty]

/-- `NONEMPTY` is the exact complement of `EMPTY`. -/
theorem NONEMPTY_eq_EMPTY_compl : NONEMPTY = EMPTYᶜ := by
  ext e
  simp [EMPTY, NONEMPTY, Set.nonempty_iff_ne_empty]

/-- `NONEMPTY` is recursively enumerable (`REPred NONEMPTY`), witnessed by dovetailing over
pairs `(k, x)` and checking `(phiN k e x).isSome`. -/
theorem NONEMPTY_isRE : REPred NONEMPTY := by
  have hStep : Primrec₂ (fun e p : ℕ => (phiN p.unpair.1 e p.unpair.2).isSome) :=
    Primrec.option_isSome.comp <|
      primrec_phiN.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  let f : ℕ → ℕ →. Bool := fun e p => Part.some (phiN p.unpair.1 e p.unpair.2).isSome
  have hSearch : Partrec (fun e : ℕ => Nat.rfind (f e)) :=
    Partrec.rfind hStep.to_comp.partrec
  refine hSearch.dom_re.of_eq fun e => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨p, hp, _⟩
    have hstage : p.unpair.2 ∈ WStage p.unpair.1 e := by
      simpa [f, WStage, Part.mem_some_iff] using hp
    exact ⟨p.unpair.2, WStage_subset_W p.unpair.1 e hstage⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e x).mp hx
    refine ⟨Nat.pair k x, ?_, fun _ => trivial⟩
    simpa [f, WStage, Nat.unpair_pair] using hk

/-- `W (encode Code.zero) = Set.univ`, giving a concrete total witness whose domain is
nonempty. -/
theorem W_encode_zero : W (encode Code.zero) = Set.univ := by
  ext x
  simp [W, Code.eval, pure, PFun.pure]

/-- **Strict `RE \ co-RE` Dichotomy (`NONEMPTY`):** `NONEMPTY` is recursively enumerable,
not `co-RE`, and not computable. -/
theorem rice53_nonempty_in_re_not_core :
    REPred NONEMPTY ∧ ¬ REPred NONEMPTYᶜ ∧ ¬ ComputablePred NONEMPTY := by
  have hNotCore : ¬ REPred NONEMPTYᶜ := by
    rw [NONEMPTY_eq_IndexSet]
    apply IndexSet_not_core_of_empty_not_mem
    · simp
    · exact ⟨encode Code.zero, by rw [W_encode_zero]; exact Set.univ_nonempty⟩
  have hNotComp : ¬ ComputablePred NONEMPTY := fun h => hNotCore h.not.to_re
  exact ⟨NONEMPTY_isRE, hNotCore, hNotComp⟩

/-- **Strict `co-RE \ RE` Dichotomy (`EMPTY`):** `EMPTY` is `co-RE` (`REPred EMPTYᶜ`),
not `RE`, and not computable. -/
theorem rice53_empty_in_core_not_re :
    REPred EMPTYᶜ ∧ ¬ REPred EMPTY ∧ ¬ ComputablePred EMPTY := by
  have hCoRE : REPred EMPTYᶜ :=
    NONEMPTY_isRE.of_eq fun e => by
      change e ∈ NONEMPTY ↔ e ∈ EMPTYᶜ
      simp [EMPTY, NONEMPTY, Set.nonempty_iff_ne_empty]
  have hNotRE : ¬ REPred EMPTY := by
    intro hRE
    exact rice53_nonempty_in_re_not_core.2.1 <| hRE.of_eq fun e => by
      change e ∈ EMPTY ↔ e ∈ NONEMPTYᶜ
      simp [EMPTY, NONEMPTY, Set.not_nonempty_iff_eq_empty]
  have hNotComp : ¬ ComputablePred EMPTY := fun h => hNotRE h.to_re
  exact ⟨hCoRE, hNotRE, hNotComp⟩

end PNP.Rice53
