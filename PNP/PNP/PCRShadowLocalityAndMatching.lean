/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Hall.Basic
import PNP.GalesiKolodziejczykThapenPCRSpace

/-!
# Shadow-Configuration Locality, `(s, 2)`-Online Matchings, & Linear `PCR` Monomial Space

Formalizes the Alekhnovich–Ben-Sasson–Razborov–Wigderson (*SICOMP* 2002), Bonacina–Galesi
(*J. ACM* 2015), and Filmus–Lauria–Mikša–Nordström–Vinyals (*Theory of Computing*, Dec 2025) framework
for linear `PCR` monomial-space lower bounds over EVERY field `[Field F]`:

1. **Hall 2-Matching & Expander Online Matchings (`FLMNV25 Lemma 3.8 & Theorem 3.3`):**
   - `exists_two_matching_of_hall`: Hall's Marriage Theorem (`Mathlib.Combinatorics.Hall.Basic`)
     yields a vertex-disjoint 2-matching whenever `|N(A)| ≥ 2 * |A|`.
   - `OnlineMatching cnf s r`, `IsBipartiteExpander cnf s r delta`, and
     `bipartite_expander_has_online_matching`: any `(2 * s, r + delta)`-bipartite expander admits a
     `(delta * s, r)`-online matching (via submodular balance `Bal_L(X) = Ass_L(X) - Lia_L(X)`).
2. **Shadow Configurations & Locality (`FLMNV25 §3`):**
   - `ShadowConfig cnf L` (`D = Q ∧ M` over pairwise variable-disjoint `2`-subclauses),
     `ShadowConfig.satisfiable`, and `shadow_locality_lemma` (`|M'| ≤ 2 * cfgPCRMonomialSpace P`).
   - `pcr_online_matching_monomial_space_lb`: any `CNF n` whose clause-variable incidence graph
     admits an `(s, 2)`-online matching requires `s / 8 < pcrMonomialSpace π` over every `[Field F]`.
   - `pcr_bipartite_expander_monomial_space_lb`: `(2 * s, 2 + delta)`-bipartite expanders (`1 ≤ delta`)
     require `(delta * s) / 8 < pcrMonomialSpace π` over every `[Field F]`.
3. **Pigeonhole Principle Linear Monomial Space (`ABRW02 Theorem 4.3 / BG15 Theorem 4.2`):**
   - `pcr_php_linear_monomial_space_lb`: over EVERY field `[Field F]`, every `PCRSpaceProof F (phpCNF n)`
     requires `n / 4 < pcrMonomialSpace π` (`Ω(n)` monomial space).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PCRShadowLocalityAndMatching

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace

/-! ## Section 1: Hall `2`-Matching & Expander-to-Online-Matching (`FLMNV25 Lemma 3.8 & Thm 3.3`) -/

/-- **Hall `2`-Matching Theorem (`ABRW02 / BG15 Lemma 2.4 / FLMNV25 Lemma 3.8`):**
If every `A : Finset U` satisfies `2 * A.card ≤ (A.biUnion N).card`, then there exist injective
maps `f₁ f₂ : U → V` with disjoint ranges such that `f₁ u ∈ N u` and `f₂ u ∈ N u` for all `u`. -/
theorem exists_two_matching_of_hall {U V : Type} [DecidableEq U] [DecidableEq V]
    (N : U → Finset V) (hhall : ∀ A : Finset U, 2 * A.card ≤ (A.biUnion N).card) :
    ∃ f₁ f₂ : U → V,
      Function.Injective f₁ ∧ Function.Injective f₂ ∧
      (∀ u₁ u₂, f₁ u₁ ≠ f₂ u₂) ∧
      ∀ u, f₁ u ∈ N u ∧ f₂ u ∈ N u := by
  classical
  let t : U × Bool → Finset V := fun p => N p.1
  have hcond : ∀ S : Finset (U × Bool), S.card ≤ (S.biUnion t).card := by
    intro S
    let A := S.image Prod.fst
    have hsub : S ⊆ A ×ˢ (Finset.univ : Finset Bool) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    have hcard : S.card ≤ 2 * A.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm] at h1
      exact h1
    have hbi : S.biUnion t = A.biUnion N := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, t, A]
      constructor
      · rintro ⟨⟨u, b⟩, hp, hv⟩
        exact ⟨u, ⟨⟨u, b⟩, hp, rfl⟩, hv⟩
      · rintro ⟨u, ⟨p, hp, rfl⟩, hv⟩
        exact ⟨p, hp, hv⟩
    rw [hbi]
    exact le_trans hcard (hhall A)
  obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  refine ⟨fun u => f (u, false), fun u => f (u, true), ?_, ?_, ?_, fun u => ⟨?_, ?_⟩⟩
  · intro u₁ u₂ heq
    have h := hinj heq
    exact congrArg Prod.fst h
  · intro u₁ u₂ heq
    have h := hinj heq
    exact congrArg Prod.fst h
  · intro u₁ u₂ heq
    have h := hinj heq
    cases congrArg Prod.snd h
  · exact hmem (u, false)
  · exact hmem (u, true)

/-- Bounded-subset `2`-matching on `U₂ : Finset U` into `V₂ : Finset V`. -/
theorem exists_two_matching_on_finset {U V : Type} [DecidableEq U] [DecidableEq V]
    (U₂ : Finset U) (V₂ : Finset V) (N : U → Finset V)
    (hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion N) ∩ V₂).card) :
    ∃ f₁ f₂ : { u : U // u ∈ U₂ } → V,
      Function.Injective f₁ ∧ Function.Injective f₂ ∧
      (∀ u₁ u₂, f₁ u₁ ≠ f₂ u₂) ∧
      ∀ u, f₁ u ∈ N u.1 ∩ V₂ ∧ f₂ u ∈ N u.1 ∩ V₂ := by
  classical
  let N' : { u : U // u ∈ U₂ } → Finset V := fun u => N u.1 ∩ V₂
  refine exists_two_matching_of_hall N' fun A => ?_
  let A_up : Finset U := A.image Subtype.val
  have hsub : A_up ⊆ U₂ := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨u', _, rfl⟩ := hu
    exact u'.2
  have hcard : A_up.card = A.card := by
    apply Finset.card_image_of_injective
    exact Subtype.val_injective
  have hbi : A.biUnion N' = (A_up.biUnion N) ∩ V₂ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image, N', A_up]
    constructor
    · rintro ⟨u, hu, hv1, hv2⟩
      exact ⟨⟨u.1, ⟨u, hu, rfl⟩, hv1⟩, hv2⟩
    · rintro ⟨⟨u, ⟨u', hu', rfl⟩, hv1⟩, hv2⟩
      exact ⟨u', hu', hv1, hv2⟩
  rw [hbi, ← hcard]
  exact hhall A_up hsub

/-- Variables occurring in clause `c : Clause n`. -/
def clauseVarFinset {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Membership in `clauseVarFinset c`. -/
theorem mem_clauseVarFinset_iff {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVarFinset c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVarFinset, List.mem_toFinset, List.mem_map]

/-- An `(s, r)`-online matching family on the clause-variable incidence graph of `cnf`
(`FLMNV25 Definition 3.1`). Edges are `(ci, v) : Fin cnf.length × Fin n`. -/
structure OnlineMatching {n : Nat} (cnf : CNF n) (s r : Nat) where
  mem : Finset (Fin cnf.length × Fin n) → Prop
  valid_edge : ∀ {L e}, mem L → e ∈ L → e.2 ∈ clauseVarFinset (cnf[e.1])
  deg_U : ∀ {L} (ci : Fin cnf.length), mem L → (L.filter (fun e => e.1 = ci)).card ≤ r
  deg_V : ∀ {L} (v : Fin n), mem L → (L.filter (fun e => e.2 = v)).card ≤ 1
  empty_mem : mem ∅
  sub_closed : ∀ {L L'}, mem L → L' ⊆ L → mem L'
  extend : ∀ {L}, mem L → L.card < s → ∀ ci : Fin cnf.length,
    (L.filter (fun e => e.1 = ci)).card < r →
    ∃ v : Fin n, v ∈ clauseVarFinset (cnf[ci]) ∧ (∀ e ∈ L, e.2 ≠ v) ∧ mem (insert (ci, v) L)

/-- `(s_max, delta_exp)`-bipartite expander property on the clause-variable incidence graph
of `cnf` (`FLMNV25 Definition 2.3`). -/
def IsBipartiteExpander {n : Nat} (cnf : CNF n) (s_max delta_exp : Nat) : Prop :=
  ∀ A : Finset (Fin cnf.length), A.card ≤ s_max →
    delta_exp * A.card ≤ (A.biUnion (fun ci => clauseVarFinset (cnf[ci]))).card

/-- Helper: variables matched on the right by `L`. -/
private def matchedRightVars {n m : Nat} (L : Finset (Fin m × Fin n)) : Finset (Fin n) :=
  L.image Prod.snd

/-- Assets of `X ⊆ Fin cnf.length` relative to matching `L`: idle neighbor variables. -/
private def idleNeighbors {n : Nat} (cnf : CNF n) (L : Finset (Fin cnf.length × Fin n))
    (X : Finset (Fin cnf.length)) : Finset (Fin n) :=
  (X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \ matchedRightVars L

/-- Liabilities of `X` relative to `L`: `r * |X| - |{(ci, v) ∈ L : ci ∈ X}|` as `Int`. -/
private def expLia {n m : Nat} (r : Nat) (L : Finset (Fin m × Fin n))
    (X : Finset (Fin m)) : Int :=
  (r : Int) * (X.card : Int) - ((L.filter (fun e => e.1 ∈ X)).card : Int)

/-- Balance `Ass_L(X) - Lia_L(X)` as `Int` (`FLMNV25 Appendix A`). -/
private def expBal {n : Nat} (cnf : CNF n) (r : Nat) (L : Finset (Fin cnf.length × Fin n))
    (X : Finset (Fin cnf.length)) : Int :=
  ((idleNeighbors cnf L X).card : Int) - expLia r L X

/-- Submodularity of `idleNeighbors.card` (`Ass_L(X ∪ Y) + Ass_L(X ∩ Y) ≤ Ass_L(X) + Ass_L(Y)`). -/
private theorem card_idleNeighbors_submodular {n : Nat} (cnf : CNF n)
    (L : Finset (Fin cnf.length × Fin n)) (X Y : Finset (Fin cnf.length)) :
    (idleNeighbors cnf L (X ∪ Y)).card + (idleNeighbors cnf L (X ∩ Y)).card ≤
      (idleNeighbors cnf L X).card + (idleNeighbors cnf L Y).card := by
  classical
  have hunion : idleNeighbors cnf L (X ∪ Y) =
      idleNeighbors cnf L X ∪ idleNeighbors cnf L Y := by
    ext v
    simp only [idleNeighbors, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨a, ha | ha, hv⟩, hm⟩
      · exact Or.inl ⟨⟨a, ha, hv⟩, hm⟩
      · exact Or.inr ⟨⟨a, ha, hv⟩, hm⟩
    · rintro (⟨⟨a, ha, hv⟩, hm⟩ | ⟨⟨a, ha, hv⟩, hm⟩)
      · exact ⟨⟨a, Or.inl ha, hv⟩, hm⟩
      · exact ⟨⟨a, Or.inr ha, hv⟩, hm⟩
  have hinter : idleNeighbors cnf L (X ∩ Y) ⊆
      idleNeighbors cnf L X ∩ idleNeighbors cnf L Y := by
    intro v hv
    simp only [idleNeighbors, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter] at hv ⊢
    rcases hv with ⟨⟨ci, ⟨hciX, hciY⟩, hvc⟩, hnm⟩
    exact ⟨⟨⟨ci, hciX, hvc⟩, hnm⟩, ⟨⟨ci, hciY, hvc⟩, hnm⟩⟩
  have h1 := Finset.card_le_card hinter
  have h2 := Finset.card_union_add_card_inter (idleNeighbors cnf L X) (idleNeighbors cnf L Y)
  rw [hunion]
  omega

/-- Modularity of `(L.filter (·.1 ∈ _)).card`. -/
private theorem card_filter_fst_modular {n m : Nat} (L : Finset (Fin m × Fin n))
    (X Y : Finset (Fin m)) :
    (L.filter (fun e => e.1 ∈ X ∪ Y)).card + (L.filter (fun e => e.1 ∈ X ∩ Y)).card =
      (L.filter (fun e => e.1 ∈ X)).card + (L.filter (fun e => e.1 ∈ Y)).card := by
  classical
  have hu : L.filter (fun e => e.1 ∈ X ∪ Y) =
      L.filter (fun e => e.1 ∈ X) ∪ L.filter (fun e => e.1 ∈ Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hi : L.filter (fun e => e.1 ∈ X ∩ Y) =
      L.filter (fun e => e.1 ∈ X) ∩ L.filter (fun e => e.1 ∈ Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [hu, hi]
  exact Finset.card_union_add_card_inter _ _

/-- Submodularity of `expBal cnf r L`. -/
private theorem expBal_submodular {n : Nat} (cnf : CNF n) (r : Nat)
    (L : Finset (Fin cnf.length × Fin n)) (X Y : Finset (Fin cnf.length)) :
    expBal cnf r L (X ∪ Y) + expBal cnf r L (X ∩ Y) ≤
      expBal cnf r L X + expBal cnf r L Y := by
  dsimp only [expBal, expLia]
  have hass := card_idleNeighbors_submodular cnf L X Y
  have hmod := card_filter_fst_modular L X Y
  have hxy := Finset.card_union_add_card_inter X Y
  have hrxy : (r : Int) * ((X ∪ Y).card : Int) + (r : Int) * ((X ∩ Y).card : Int) =
      (r : Int) * (X.card : Int) + (r : Int) * (Y.card : Int) := by
    have hxy' : ((X ∪ Y).card : Int) + ((X ∩ Y).card : Int) = (X.card : Int) + (Y.card : Int) := by
      exact_mod_cast hxy
    rw [← Int.mul_add, hxy', Int.mul_add]
  omega

/-- Single-edge deletion balance identity (`FLMNV25 Claim A.5`). -/
private theorem expBal_erase_edge {n : Nat} (cnf : CNF n) (r : Nat)
    {L : Finset (Fin cnf.length × Fin n)} (hdegV : ∀ v, (L.filter (fun e => e.2 = v)).card ≤ 1)
    {e : Fin cnf.length × Fin n} (he : e ∈ L) (hvalid : e.2 ∈ clauseVarFinset (cnf[e.1]))
    (X : Finset (Fin cnf.length)) :
    expBal cnf r (L.erase e) X =
      expBal cnf r L X + (if e.1 ∉ X ∧ e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
        then (1 : Int) else 0) := by
  classical
  let K := L.erase e
  have hmatched : matchedRightVars L = insert e.2 (matchedRightVars K) := by
    ext v
    simp only [matchedRightVars, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, K]
    constructor
    · rintro ⟨e', he', rfl⟩
      by_cases heq : e' = e
      · subst heq; exact Or.inl rfl
      · exact Or.inr ⟨e', ⟨heq, he'⟩, rfl⟩
    · rintro (rfl | ⟨e', ⟨_, he'⟩, rfl⟩)
      · exact ⟨e, he, rfl⟩
      · exact ⟨e', he', rfl⟩
  have hnin_matched : e.2 ∉ matchedRightVars K := by
    intro hmem
    simp only [matchedRightVars, Finset.mem_image, Finset.mem_erase, K] at hmem
    obtain ⟨e', ⟨hne, he'⟩, he2⟩ := hmem
    have hsub : ({e, e'} : Finset _) ⊆ L.filter (fun x => x.2 = e.2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he, rfl⟩
      · exact Finset.mem_filter.mpr ⟨he', he2⟩
    have hcard2 : 2 ≤ (L.filter (fun x => x.2 = e.2)).card := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm] at hle
      exact hle
    have hle1 := hdegV e.2
    omega
  let N_X := X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
  have hass : (idleNeighbors cnf K X).card =
      (idleNeighbors cnf L X).card + (if e.2 ∈ N_X then 1 else 0) := by
    dsimp only [idleNeighbors, N_X]
    rw [hmatched]
    by_cases hv : e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
    · have hpart : insert e.2 ((X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \
          insert e.2 (matchedRightVars K)) =
          (X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \ matchedRightVars K := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hv, hnin_matched⟩
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          by_cases hve : v = e.2
          · exact Or.inl hve
          · exact Or.inr ⟨h1, fun h => by rcases h with rfl | h' <;> tauto⟩
      have hnin_lhs : e.2 ∉ (X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \
          insert e.2 (matchedRightVars K) := by
        simp [Finset.mem_sdiff]
      have hc := Finset.card_insert_of_notMem hnin_lhs
      rw [hpart] at hc
      simp only [hv, ↓reduceIte]
      omega
    · have heq : (X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \ matchedRightVars K =
          (X.biUnion (fun ci => clauseVarFinset (cnf[ci]))) \ insert e.2 (matchedRightVars K) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rintro (rfl | h3)
          · exact hv h1
          · exact h2 h3
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
      simp only [hv, ↓reduceIte, heq, Nat.add_zero]
  have hlia : (K.filter (fun x => x.1 ∈ X)).card + (if e.1 ∈ X then 1 else 0) =
      (L.filter (fun x => x.1 ∈ X)).card := by
    by_cases hu : e.1 ∈ X
    · have hpart : L.filter (fun x => x.1 ∈ X) = insert e (K.filter (fun x => x.1 ∈ X)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, K]
        constructor
        · rintro ⟨hxL, hxX⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨⟨hxe, hxL⟩, hxX⟩
        · rintro (rfl | ⟨⟨_, hxL⟩, hxX⟩)
          · exact ⟨he, hu⟩
          · exact ⟨hxL, hxX⟩
      have hnin : e ∉ K.filter (fun x => x.1 ∈ X) := by
        simp [K]
      rw [hpart, Finset.card_insert_of_notMem hnin]
      simp only [hu, ↓reduceIte]
    · have heq : K.filter (fun x => x.1 ∈ X) = L.filter (fun x => x.1 ∈ X) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, K]
        constructor
        · rintro ⟨⟨_, hxL⟩, hxX⟩; exact ⟨hxL, hxX⟩
        · rintro ⟨hxL, hxX⟩
          refine ⟨⟨?_, hxL⟩, hxX⟩
          rintro rfl
          exact hu hxX
      rw [heq]
      simp only [hu, ↓reduceIte, Nat.add_zero]
  dsimp only [expBal, expLia]
  have hass' : (idleNeighbors cnf (L.erase e) X).card =
      (idleNeighbors cnf L X).card + (if e.2 ∈ N_X then 1 else 0) := hass
  have hlia' : ((L.erase e).filter (fun x => x.1 ∈ X)).card + (if e.1 ∈ X then 1 else 0) =
      (L.filter (fun x => x.1 ∈ X)).card := hlia
  have h_imp : e.1 ∈ X → e.2 ∈ N_X := fun h => Finset.mem_biUnion.mpr ⟨e.1, h, hvalid⟩
  by_cases hu : e.1 ∈ X <;> by_cases hv : e.2 ∈ N_X
  · have ha1 : (if e.2 ∈ N_X then (1 : Nat) else 0) = 1 := ite_eq_left_iff.mpr fun h => False.elim (h hv)
    have hb1 : (if e.1 ∈ X then (1 : Nat) else 0) = 1 := ite_eq_left_iff.mpr fun h => False.elim (h hu)
    have hc0 : (if e.1 ∉ X ∧ e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
        then (1 : Int) else 0) = 0 := ite_eq_right_iff.mpr fun h => False.elim (h.1 hu)
    rw [ha1] at hass'; rw [hb1] at hlia'; rw [hc0]
    omega
  · exact False.elim (hv (h_imp hu))
  · have ha1 : (if e.2 ∈ N_X then (1 : Nat) else 0) = 1 := ite_eq_left_iff.mpr fun h => False.elim (h hv)
    have hb0 : (if e.1 ∈ X then (1 : Nat) else 0) = 0 := ite_eq_right_iff.mpr fun h => False.elim (hu h)
    have hv' : e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci])) := hv
    have hc1 : (if e.1 ∉ X ∧ e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
        then (1 : Int) else 0) = 1 := ite_eq_left_iff.mpr fun h => False.elim (h ⟨hu, hv'⟩)
    rw [ha1] at hass'; rw [hb0] at hlia'; rw [hc1]
    omega
  · have ha0 : (if e.2 ∈ N_X then (1 : Nat) else 0) = 0 := ite_eq_right_iff.mpr fun h => False.elim (hv h)
    have hb0 : (if e.1 ∈ X then (1 : Nat) else 0) = 0 := ite_eq_right_iff.mpr fun h => False.elim (hu h)
    have hv' : e.2 ∉ X.biUnion (fun ci => clauseVarFinset (cnf[ci])) := hv
    have hc0 : (if e.1 ∉ X ∧ e.2 ∈ X.biUnion (fun ci => clauseVarFinset (cnf[ci]))
        then (1 : Int) else 0) = 0 := ite_eq_right_iff.mpr fun h => False.elim (hv' h.2)
    rw [ha0] at hass'; rw [hb0] at hlia'; rw [hc0]
    omega

/-- **Bipartite Expander → Online Matching (`FLMNV25 Theorem 3.3 / Appendix A.1`):**
Any `(2 * s, r + delta)`-bipartite expander (`1 ≤ r`, `1 ≤ delta`) admits a `(delta * s, r)`-online
matching on its clause-variable incidence graph. -/
theorem bipartite_expander_has_online_matching {n : Nat} (cnf : CNF n) (s r delta : Nat)
    (_hr : 1 ≤ r) (_hdelta : 1 ≤ delta)
    (hexp : IsBipartiteExpander cnf (2 * s) (r + delta)) :
    Nonempty (OnlineMatching cnf (delta * s) r) := by
  classical
  let pred : Finset (Fin cnf.length × Fin n) → Prop := fun L =>
    (∀ e ∈ L, e.2 ∈ clauseVarFinset (cnf[e.1])) ∧
    (∀ ci, (L.filter (fun e => e.1 = ci)).card ≤ r) ∧
    (∀ v, (L.filter (fun e => e.2 = v)).card ≤ 1) ∧
    (∀ X : Finset (Fin cnf.length), X.card ≤ s → 0 ≤ expBal cnf r L X)
  refine ⟨{
    mem := pred
    valid_edge := fun hL he => hL.1 _ he
    deg_U := fun ci hL => hL.2.1 ci
    deg_V := fun v hL => hL.2.2.1 v
    empty_mem := by
      refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ => by simp,
        fun _ => by simp, fun X hX => ?_⟩
      dsimp only [expBal, expLia, idleNeighbors, matchedRightVars]
      simp only [Finset.image_empty, Finset.sdiff_empty, Finset.filter_empty, Finset.card_empty,
        CharP.cast_eq_zero, sub_zero]
      have he := hexp X (by omega)
      have hr_le : r * X.card ≤ (r + delta) * X.card := Nat.mul_le_mul_right _ (by omega)
      have htot : r * X.card ≤ (X.biUnion fun ci => clauseVarFinset cnf[ci]).card := le_trans hr_le he
      exact_mod_cast (Int.sub_nonneg_of_le (Int.ofNat_le.mpr htot))
    sub_closed := by
      intro L L' ⟨hv, hdu, hdv, hbal⟩ hsub
      have erase_one : ∀ (K : Finset _) (hK : pred K) (e : Fin cnf.length × Fin n),
          e ∈ K → pred (K.erase e) := by
        intro K hK e heK
        refine ⟨fun x hx => hK.1 x (Finset.erase_subset _ _ hx),
          fun ci => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
            (hK.2.1 ci),
          fun v => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
            (hK.2.2.1 v),
          fun X hX => ?_⟩
        rw [expBal_erase_edge cnf r hK.2.2.1 heK (hK.1 e heK) X]
        have h0 := hK.2.2.2 X hX
        split_ifs <;> omega
      have hdiff : ∀ (m : Nat) (D : Finset _), D.card = m → D ⊆ L → pred (L \ D) := by
        intro m
        induction m with
        | zero =>
            intro D hD _
            rw [Finset.card_eq_zero.mp hD, Finset.sdiff_empty]
            exact ⟨hv, hdu, hdv, hbal⟩
        | succ m ih =>
            intro D hD hDL
            have hne : D.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨e, he⟩ := hne
            have hD' : (D.erase e).card = m := by rw [Finset.card_erase_of_mem he, hD]; omega
            have ihK := ih (D.erase e) hD' (Finset.Subset.trans (Finset.erase_subset _ _) hDL)
            have heK : e ∈ L \ D.erase e := Finset.mem_sdiff.mpr ⟨hDL he, Finset.notMem_erase e D⟩
            have heq : L \ D = (L \ D.erase e).erase e := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨hxL, hxD⟩
                exact ⟨fun hxe => hxD (hxe ▸ he), hxL, fun h => hxD h.2⟩
              · rintro ⟨hxe, hxL, hxDe⟩
                exact ⟨hxL, fun hxD => hxDe ⟨hxe, hxD⟩⟩
            rw [heq]
            exact erase_one (L \ D.erase e) ihK e heK
      have heq : L' = L \ (L \ L') := by
        ext x; simp only [Finset.mem_sdiff]
        exact ⟨fun hx => ⟨hsub hx, fun h => h.2 hx⟩, fun hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩⟩
      rw [heq]
      exact hdiff (L \ L').card (L \ L') rfl Finset.sdiff_subset
    extend := by
      intro L ⟨hvL, hduL, hdvL, hbalL⟩ hcardL ci hci_deg
      let N_idle := idleNeighbors cnf L ({ci})
      have hcard_N_pos : N_idle.Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty] at hmt
        have hci_bal := hbalL ({ci}) (by
          rw [Finset.card_singleton]
          by_contra hs0
          have hs0' : s = 0 := by omega
          rw [hs0', Nat.mul_zero] at hcardL
          omega)
        have hmt' : idleNeighbors cnf L {ci} = ∅ := hmt
        dsimp only [expBal, expLia] at hci_bal
        rw [hmt', Finset.card_empty] at hci_bal
        have hflt_card : (L.filter (fun e => e.1 ∈ ({ci} : Finset _))).card =
            (L.filter (fun e => e.1 = ci)).card := by
          congr 1; ext e; simp
        rw [Finset.card_singleton, hflt_card] at hci_bal
        omega
      by_contra hno
      have hno_v : ∀ v ∈ N_idle, ¬ pred (insert (ci, v) L) := by
        intro v hv hpred
        have hmem_v : v ∈ clauseVarFinset (cnf[ci]) := by
          simp only [N_idle, idleNeighbors, Finset.mem_sdiff, Finset.singleton_biUnion] at hv
          exact hv.1
        have hnin_v : ∀ e ∈ L, e.2 ≠ v := by
          intro e he heq
          simp only [N_idle, idleNeighbors, Finset.mem_sdiff, matchedRightVars, Finset.mem_image] at hv
          exact hv.2 ⟨e, he, heq⟩
        exact hno ⟨v, hmem_v, hnin_v, hpred⟩
      -- Every v ∈ N_idle has a critical X_v ⊆ Fin cnf.length (|X_v| ≤ s) with ci ∉ X_v and v ∈ N(X_v)
      have hcrit : ∀ v ∈ N_idle, ∃ X : Finset (Fin cnf.length),
          X.card ≤ s ∧ expBal cnf r L X = 0 ∧ ci ∉ X ∧
          v ∈ X.biUnion (fun c' => clauseVarFinset (cnf[c'])) := by
        intro v hv
        have hmem_v : v ∈ clauseVarFinset (cnf[ci]) := by
          simp only [N_idle, idleNeighbors, Finset.mem_sdiff, Finset.singleton_biUnion] at hv
          exact hv.1
        have hnin_L : (ci, v) ∉ L := by
          intro hin
          simp only [N_idle, idleNeighbors, Finset.mem_sdiff, matchedRightVars, Finset.mem_image] at hv
          exact hv.2 ⟨(ci, v), hin, rfl⟩
        have hdv' : ∀ w, ((insert (ci, v) L).filter (fun e => e.2 = w)).card ≤ 1 := by
          intro w
          by_cases hwv : w = v
          · have heq : (insert (ci, v) L).filter (fun e => e.2 = w) = {(ci, v)} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | heL, h2⟩
                · rfl
                · exfalso
                  simp only [N_idle, idleNeighbors, Finset.mem_sdiff, matchedRightVars, Finset.mem_image] at hv
                  exact hv.2 ⟨e, heL, h2.trans hwv⟩
              · rintro rfl; exact ⟨Or.inl rfl, hwv.symm⟩
            rw [heq, Finset.card_singleton]
          · have heq : (insert (ci, v) L).filter (fun e => e.2 = w) = L.filter (fun e => e.2 = w) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | heL, h2⟩
                · exact False.elim (hwv h2.symm)
                · exact ⟨heL, h2⟩
              · rintro ⟨heL, h2⟩; exact ⟨Or.inr heL, h2⟩
            rw [heq]; exact hdvL w
        have hfail_bal : ¬ ∀ X : Finset (Fin cnf.length), X.card ≤ s → 0 ≤ expBal cnf r (insert (ci, v) L) X := by
          intro hbal'
          apply hno_v v hv
          refine ⟨fun e he => ?_, fun c' => ?_, hdv', hbal'⟩
          · rcases Finset.mem_insert.mp he with rfl | heL
            · exact hmem_v
            · exact hvL e heL
          · by_cases hcc : c' = ci
            · subst hcc
              rw [Finset.filter_insert]
              simp only [↓reduceIte,
                Finset.card_insert_of_notMem (fun h => hnin_L (Finset.mem_filter.mp h).1)]
              exact hci_deg
            · have heq : (insert (ci, v) L).filter (fun e => e.1 = c') = L.filter (fun e => e.1 = c') := by
                ext e; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | h1, h2⟩; exact False.elim (hcc h2.symm); exact ⟨h1, h2⟩
                · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
              rw [heq]; exact hduL c'
        push Not at hfail_bal
        obtain ⟨X, hXs, hXneg⟩ := hfail_bal
        have hX0 := hbalL X hXs
        have her := expBal_erase_edge cnf r hdv' (Finset.mem_insert_self _ _) hmem_v X
        rw [Finset.erase_insert hnin_L] at her
        dsimp only at her
        split_ifs at her with hc
        · exact ⟨X, hXs, by omega, hc.1, hc.2⟩
        · omega
      -- Claim A.2: any critical X with |X| ≤ 2 * s satisfies |X| < s
      have hcrit_lt_s : ∀ X : Finset (Fin cnf.length), X.card ≤ 2 * s → expBal cnf r L X = 0 →
          X.card < s := by
        intro X hX2s hXbal
        have h_ass : ((r : Int) + (delta : Int)) * (X.card : Int) - (L.card : Int) ≤
            (idleNeighbors cnf L X).card := by
          have hex := hexp X hX2s
          have hm : (matchedRightVars L).card ≤ L.card := Finset.card_image_le
          have hsdiff : (X.biUnion (fun c' => clauseVarFinset (cnf[c']))).card - (matchedRightVars L).card ≤
              (idleNeighbors cnf L X).card := by
            dsimp only [idleNeighbors]
            have hle := Finset.card_sdiff_add_card_inter (X.biUnion (fun c' => clauseVarFinset (cnf[c'])))
              (matchedRightVars L)
            have hint : ((X.biUnion (fun c' => clauseVarFinset (cnf[c']))) ∩ matchedRightVars L).card ≤
                (matchedRightVars L).card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hhex' : ((r + delta : Nat) : Int) * (X.card : Int) ≤
              ((X.biUnion (fun c' => clauseVarFinset (cnf[c']))).card : Int) := by
            have := Int.ofNat_le.mpr hex
            push_cast at this
            exact this
          have hcast : ((r + delta : Nat) : Int) * (X.card : Int) =
              ((r : Int) + (delta : Int)) * (X.card : Int) := by push_cast; ring
          rw [hcast] at hhex'
          have hsdiff' : ((X.biUnion (fun c' => clauseVarFinset (cnf[c']))).card : Int) -
              ((matchedRightVars L).card : Int) ≤ ((idleNeighbors cnf L X).card : Int) := by
            have h1 := Int.ofNat_le.mpr hsdiff
            omega
          omega
        have h_lia : expLia r L X ≤ (r : Int) * (X.card : Int) := by
          dsimp only [expLia]; omega
        dsimp only [expBal] at hXbal
        have hL_lt : (L.card : Int) < (delta : Int) * (s : Int) := by
          exact_mod_cast hcardL
        nlinarith
      -- Inductive union of critical sets over N_idle stays critical of size < s
      have hunion_crit : ∀ (vs : List (Fin n)), (∀ v ∈ vs, v ∈ N_idle) →
          ∃ X : Finset (Fin cnf.length), X.card < s ∧ expBal cnf r L X = 0 ∧ ci ∉ X ∧
            ∀ v ∈ vs, v ∈ X.biUnion (fun c' => clauseVarFinset (cnf[c'])) := by
        intro vs
        induction vs with
        | nil =>
            intro _
            refine ⟨∅, ?_, ?_, by simp, fun _ h => by cases h⟩
            · rw [Finset.card_empty]
              by_contra hs0
              have : s = 0 := by omega
              rw [this, Nat.mul_zero] at hcardL
              omega
            · simp [expBal, expLia, idleNeighbors]
        | cons v vs ih =>
            intro hvs
            obtain ⟨X, hXs, hXbal, hXci, hXcov⟩ := ih fun w hw => hvs w (List.mem_cons_of_mem v hw)
            obtain ⟨Y, hYs, hYbal, hYci, hYcov⟩ := hcrit v (hvs v List.mem_cons_self)
            have hXY_le : (X ∪ Y).card ≤ 2 * s := by
              have hu := Finset.card_union_le X Y
              omega
            have hinter_le : (X ∩ Y).card ≤ s := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
            have hinter_bal := hbalL (X ∩ Y) hinter_le
            have hsubmod := expBal_submodular cnf r L X Y
            have hunion_bal_le : expBal cnf r L (X ∪ Y) ≤ 0 := by omega
            have hunion_lt : ∀ (Z : Finset (Fin cnf.length)), Z.card ≤ 2 * s → expBal cnf r L Z ≤ 0 →
                Z.card < s ∧ expBal cnf r L Z = 0 := by
              intro Z hZ2s hZle
              by_cases hZs : Z.card ≤ s
              · have hge := hbalL Z hZs
                have heq : expBal cnf r L Z = 0 := by omega
                exact ⟨hcrit_lt_s Z hZ2s heq, heq⟩
              · exfalso
                have h_ass : ((r : Int) + (delta : Int)) * (Z.card : Int) - (L.card : Int) ≤
                    (idleNeighbors cnf L Z).card := by
                  have hex := hexp Z hZ2s
                  have hm : (matchedRightVars L).card ≤ L.card := Finset.card_image_le
                  have hsdiff : (Z.biUnion (fun c' => clauseVarFinset (cnf[c']))).card - (matchedRightVars L).card ≤
                      (idleNeighbors cnf L Z).card := by
                    dsimp only [idleNeighbors]
                    have hle := Finset.card_sdiff_add_card_inter (Z.biUnion (fun c' => clauseVarFinset (cnf[c'])))
                      (matchedRightVars L)
                    have hint : ((Z.biUnion (fun c' => clauseVarFinset (cnf[c']))) ∩ matchedRightVars L).card ≤
                        (matchedRightVars L).card := Finset.card_le_card Finset.inter_subset_right
                    omega
                  have hhex' : ((r + delta : Nat) : Int) * (Z.card : Int) ≤
                      ((Z.biUnion (fun c' => clauseVarFinset (cnf[c']))).card : Int) := by
                    have := Int.ofNat_le.mpr hex
                    push_cast at this
                    exact this
                  have hcast : ((r + delta : Nat) : Int) * (Z.card : Int) =
                      ((r : Int) + (delta : Int)) * (Z.card : Int) := by push_cast; ring
                  rw [hcast] at hhex'
                  have hsdiff' : ((Z.biUnion (fun c' => clauseVarFinset (cnf[c']))).card : Int) -
                      ((matchedRightVars L).card : Int) ≤ ((idleNeighbors cnf L Z).card : Int) := by
                    have h1 := Int.ofNat_le.mpr hsdiff
                    omega
                  omega
                have h_lia : expLia r L Z ≤ (r : Int) * (Z.card : Int) := by dsimp only [expLia]; omega
                dsimp only [expBal] at hZle
                have hL_lt : (L.card : Int) < (delta : Int) * (s : Int) := by exact_mod_cast hcardL
                have hZ_ge_s : (s : Int) ≤ (Z.card : Int) := by omega
                nlinarith
            obtain ⟨hXY_lt, hXY_bal⟩ := hunion_lt (X ∪ Y) hXY_le hunion_bal_le
            refine ⟨X ∪ Y, hXY_lt, hXY_bal, ?_, fun w hw => ?_⟩
            · simp [Finset.mem_union, hXci, hYci]
            · rcases List.mem_cons.mp hw with rfl | hwm
              · exact Finset.mem_biUnion.mpr (by
                  obtain ⟨c', hc', hwc'⟩ := Finset.mem_biUnion.mp hYcov
                  exact ⟨c', Finset.mem_union_right X hc', hwc'⟩)
              · exact Finset.mem_biUnion.mpr (by
                  obtain ⟨c', hc', hwc'⟩ := Finset.mem_biUnion.mp (hXcov w hwm)
                  exact ⟨c', Finset.mem_union_left Y hc', hwc'⟩)
      obtain ⟨X, hX_lt, hXbal, hXci, hXcov⟩ := hunion_crit N_idle.toList fun v hv => Finset.mem_toList.mp hv
      let X' := insert ci X
      have hX'_le : X'.card ≤ s := by
        rw [Finset.card_insert_of_notMem hXci]; omega
      have hX'_bal := hbalL X' hX'_le
      have h_ass_eq : (idleNeighbors cnf L X').card = (idleNeighbors cnf L X).card := by
        congr 1
        ext v
        simp only [idleNeighbors, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, X']
        constructor
        · rintro ⟨⟨c', rfl | hc', hvc'⟩, hnm⟩
          · have hv_idle : v ∈ N_idle := by
              simp only [N_idle, idleNeighbors, Finset.mem_sdiff, Finset.singleton_biUnion]
              exact ⟨hvc', hnm⟩
            exact ⟨Finset.mem_biUnion.mp (hXcov v (Finset.mem_toList.mpr hv_idle)), hnm⟩
          · exact ⟨⟨c', hc', hvc'⟩, hnm⟩
        · rintro ⟨⟨c', hc', hvc'⟩, hnm⟩
          exact ⟨⟨c', Or.inr hc', hvc'⟩, hnm⟩
      have h_lia_gt : expLia r L X < expLia r L X' := by
        dsimp only [expLia, X']
        rw [Finset.card_insert_of_notMem hXci]
        have hflt_part : (L.filter (fun e => e.1 ∈ insert ci X)).card =
            (L.filter (fun e => e.1 = ci)).card + (L.filter (fun e => e.1 ∈ X)).card := by
          have hu : L.filter (fun e => e.1 ∈ insert ci X) =
              L.filter (fun e => e.1 = ci) ∪ L.filter (fun e => e.1 ∈ X) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]; tauto
          have hdisj : Disjoint (L.filter (fun e => e.1 = ci)) (L.filter (fun e => e.1 ∈ X)) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [Finset.mem_filter] at he1 he2
            exact hXci (he1.2 ▸ he2.2)
          rw [hu, Finset.card_union_of_disjoint hdisj]
        have hr_mul : (r : Int) * ((X.card + 1 : Nat) : Int) = (r : Int) * (X.card : Int) + (r : Int) := by
          push_cast; ring
        rw [hflt_part]
        omega
      dsimp only [expBal] at hXbal hX'_bal
      omega
  }⟩


/-! ## Section 2: Shadow Configurations, Locality Lemma, & Online-Matching LB (`FLMNV25 §3`) -/

/-- Twin-pair positive variable `x_v` (`v.val < n`) in `Fin (2 * n)`. -/
def posTwinVar {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨v.val, by have := v.isLt; omega⟩

/-- Twin-pair negative variable `x̄_v` (`n ≤ n + v.val`) in `Fin (2 * n)`. -/
def negTwinVar {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨n + v.val, by have := v.isLt; omega⟩

/-- Underlying base Boolean variable in `Fin n` of a twin-literal index `w : Fin (2 * n)`. -/
def twinVarBase {n : Nat} (w : Fin (2 * n)) : Fin n :=
  if hw : w.val < n then ⟨w.val, hw⟩ else ⟨w.val - n, by omega⟩

/-- `twinVarBase` maps `pcrTwinLitVar l` back to `l.var`. -/
@[simp] theorem twinVarBase_pcrTwinLitVar {n : Nat} (l : Lit n) :
    twinVarBase (pcrTwinLitVar l) = l.var := by
  dsimp only [pcrTwinLitVar, twinVarBase]
  by_cases hs : l.sign = true
  · have hnot : ¬ n + l.var.val < n := by omega
    simp only [hs, ↓reduceIte, hnot, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)
  · have hlt : l.var.val < n := l.var.isLt
    simp only [hs, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]

/-- Boolean literal `l : Lit n` satisfied precisely when `pcrBoolAssign F a w = 0`. -/
def litForTwinVar {n : Nat} (w : Fin (2 * n)) : Lit n :=
  if hw : w.val < n then ⟨⟨w.val, hw⟩, false⟩
  else ⟨⟨w.val - n, by omega⟩, true⟩

/-- `(litForTwinVar w).var` equals `twinVarBase w`. -/
@[simp] theorem litForTwinVar_var {n : Nat} (w : Fin (2 * n)) :
    (litForTwinVar w).var = twinVarBase w := by
  dsimp only [litForTwinVar, twinVarBase]
  split_ifs <;> rfl

/-- When `(litForTwinVar w).eval a = true`, `pcrBoolAssign F a w = 0` over any `[CommRing F]`. -/
theorem pcrBoolAssign_eq_zero_of_litForTwinVar {F : Type} [CommRing F] {n : Nat}
    {a : Assignment n} {w : Fin (2 * n)} (hl : (litForTwinVar w).eval a = true) :
    pcrBoolAssign F a w = 0 := by
  dsimp only [litForTwinVar, Lit.eval, pcrBoolAssign] at hl ⊢
  by_cases hw : w.val < n
  · simp only [hw, ↓reduceDIte] at hl ⊢
    cases ha : a ⟨w.val, hw⟩ <;> simp_all
  · simp only [hw, ↓reduceDIte] at hl ⊢
    cases ha : a ⟨w.val - n, by omega⟩ <;> simp_all

/-- Set of base variables `Fin n` mentioned by a monomial exponent `e : Fin (2 * n) →₀ Nat`. -/
noncomputable def monoBaseVars {n : Nat} (e : Fin (2 * n) →₀ Nat) : Finset (Fin n) :=
  by
    classical
    exact e.support.image twinVarBase

/-- If some `w ∈ e.support` evaluates to `0` under `pcrBoolAssign F a`, then `e` evaluates to `0`. -/
theorem eval_monomial_zero_of_mem_support {F : Type} [CommRing F] {n : Nat}
    (e : Fin (2 * n) →₀ Nat) (a : Assignment n) {w : Fin (2 * n)}
    (hw : w ∈ e.support) (hz : pcrBoolAssign F a w = 0) :
    (Finsupp.prod e fun v k => (pcrBoolAssign F a v) ^ k) = 0 := by
  have hk_pos : 0 < e w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
  have hpow : (pcrBoolAssign F a w) ^ (e w) = 0 := by rw [hz]; exact zero_pow (Nat.ne_of_gt hk_pos)
  exact Finset.prod_eq_zero hw hpow

/-- Collect all distinct monomial exponent vectors occurring across a `PCR` configuration `cfg`. -/
noncomputable def cfgAllMonos {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) : Finset (Fin m →₀ Nat) :=
  by
    classical
    exact cfg.foldr (fun p acc => pcrPolyMonomials p ∪ acc) ∅

/-- Membership characterization for `cfgAllMonos cfg`. -/
theorem mem_cfgAllMonos_iff {F : Type} [CommRing F] {m : Nat}
    {cfg : List (SparsePoly F m)} {e : Fin m →₀ Nat} :
    e ∈ cfgAllMonos cfg ↔ ∃ p ∈ cfg, e ∈ pcrPolyMonomials p := by
  classical
  dsimp only [cfgAllMonos]
  induction cfg with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, he⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, he⟩
      · rintro ⟨q, rfl | hq, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨q, hq, he⟩

/-- Number of distinct monomials in `cfg` never exceeds `cfgPCRMonomialSpace cfg`. -/
theorem card_cfgAllMonos_le_cfgPCRMonomialSpace {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) :
    (cfgAllMonos cfg).card ≤ cfgPCRMonomialSpace cfg := by
  classical
  dsimp only [cfgAllMonos, cfgPCRMonomialSpace]
  induction cfg with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)

/-- Evaluating `sparsePolyToMvPoly p` under `pcrBoolAssign F a` as a sum over `pcrPolyMonomials p`. -/
theorem eval_sparsePolyToMvPoly_eq_sum {F : Type} [CommRing F] {m : Nat}
    (p : SparsePoly F m) (x : Fin m → F) :
    SparsePoly.evalHom (RingHom.id F) p x =
      ∑ e ∈ pcrPolyMonomials p, (sparsePolyToMvPoly p).coeff e * (Finsupp.prod e fun v k => x v ^ k) := by
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F) p x]
  dsimp only [pcrPolyMonomials]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  simp

/-- Any polynomial `p` all of whose monomials vanish under `a` evaluates to `0` under `a`. -/
theorem eval_zero_of_monomials_zero {F : Type} [CommRing F] {n : Nat}
    (p : SparsePoly F (2 * n)) (a : Assignment n)
    (h : ∀ e ∈ pcrPolyMonomials p, (Finsupp.prod e fun v k => (pcrBoolAssign F a v) ^ k) = 0) :
    SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0 := by
  rw [eval_sparsePolyToMvPoly_eq_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [h e he, mul_zero]

/-- Two assignments that agree on `monoBaseVars e` evaluate `e` identically under `pcrBoolAssign F`. -/
theorem eval_monomial_eq_of_agree_on_baseVars {F : Type} [CommRing F] {n : Nat}
    (e : Fin (2 * n) →₀ Nat) {a b : Assignment n}
    (h : ∀ v ∈ monoBaseVars e, a v = b v) :
    (Finsupp.prod e fun v k => (pcrBoolAssign F a v) ^ k) =
      (Finsupp.prod e fun v k => (pcrBoolAssign F b v) ^ k) := by
  classical
  dsimp only [Finsupp.prod]
  apply Finset.prod_congr rfl
  intro w hw
  have hbase : twinVarBase w ∈ monoBaseVars e := Finset.mem_image_of_mem _ hw
  have hab := h (twinVarBase w) hbase
  dsimp only [pcrBoolAssign, twinVarBase] at hab ⊢
  by_cases hwn : w.val < n
  · simp only [hwn, ↓reduceDIte] at hab ⊢
    rw [hab]
  · simp only [hwn, ↓reduceDIte] at hab ⊢
    rw [hab]

/-- Appending `pcrClausePoly F c` adds `1` distinct monomial over any `[Field F]`. -/
theorem card_pcrPolyMonomials_axiomClause {F : Type} [Field F] {n : Nat}
    (c : Clause n) {p : SparsePoly F (2 * n)}
    (hp : sparsePolyToMvPoly p = sparsePolyToMvPoly (pcrClausePoly F c)) :
    (pcrPolyMonomials p).card = 1 := by
  classical
  dsimp only [pcrPolyMonomials]
  rw [hp, sparsePolyToMvPoly_pcrClausePoly]
  have hm : ∀ c' : Clause n, ∃ e : Fin (2 * n) →₀ Nat,
      (c'.map fun l => (MvPolynomial.X (pcrTwinLitVar l) : MvPolynomial (Fin (2 * n)) F)).prod =
        MvPolynomial.monomial e (1 : F) := by
    intro c'
    induction c' with
    | nil => exact ⟨0, by simp [MvPolynomial.monomial_zero']⟩
    | cons l ls ih =>
        obtain ⟨e, he⟩ := ih
        refine ⟨Finsupp.single (pcrTwinLitVar l) 1 + e, ?_⟩
        rw [List.map_cons, List.prod_cons, he, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  obtain ⟨e, he⟩ := hm c
  rw [he, MvPolynomial.support_monomial]
  simp

/-- One matched `4`-variable, `3`-clause block `(Q₁, Q₂, M)` of an `FLMNV25` shadow configuration:
`q₁_l₁ ∨ q₁_l₂` is a `2`-subclause of `cnf[ci₁]`, `q₂_l₁ ∨ q₂_l₂` is a `2`-subclause of `cnf[ci₂]`,
and `m_l₁ ∨ m_l₂` pairs one variable from `{q₁_l₁, q₁_l₂}` with one from `{q₂_l₁, q₂_l₂}`. -/
structure ShadowBlock {n : Nat} (cnf : CNF n) where
  ci₁ : Fin cnf.length
  q₁_l₁ : Lit n
  q₁_l₂ : Lit n
  q₁_l₁_mem : q₁_l₁ ∈ cnf[ci₁]
  q₁_l₂_mem : q₁_l₂ ∈ cnf[ci₁]
  q₁_disj : q₁_l₁.var ≠ q₁_l₂.var
  ci₂ : Fin cnf.length
  q₂_l₁ : Lit n
  q₂_l₂ : Lit n
  q₂_l₁_mem : q₂_l₁ ∈ cnf[ci₂]
  q₂_l₂_mem : q₂_l₂ ∈ cnf[ci₂]
  q₂_disj : q₂_l₁.var ≠ q₂_l₂.var
  m_l₁ : Lit n
  m_l₂ : Lit n
  m_var₁ : m_l₁.var = q₁_l₁.var ∨ m_l₁.var = q₁_l₂.var
  m_var₂ : m_l₂.var = q₂_l₁.var ∨ m_l₂.var = q₂_l₂.var

/-- The four variable incidences matched into `OnlineMatching` by a single `ShadowBlock`. -/
def ShadowBlock.edges {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) :
    Finset (Fin cnf.length × Fin n) :=
  {(B.ci₁, B.q₁_l₁.var), (B.ci₁, B.q₁_l₂.var), (B.ci₂, B.q₂_l₁.var), (B.ci₂, B.q₂_l₂.var)}

/-- Left axiom `2`-subclause of `B`. -/
def ShadowBlock.q₁ {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Clause n :=
  [B.q₁_l₁, B.q₁_l₂]

/-- Right axiom `2`-subclause of `B`. -/
def ShadowBlock.q₂ {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Clause n :=
  [B.q₂_l₁, B.q₂_l₂]

/-- Derived `2`-clause `M`-component of `B`. -/
def ShadowBlock.m {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Clause n :=
  [B.m_l₁, B.m_l₂]

/-- The `4` variables appearing in `B`. -/
def ShadowBlock.vars {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Finset (Fin n) :=
  {B.q₁_l₁.var, B.q₁_l₂.var, B.q₂_l₁.var, B.q₂_l₂.var}

/-- The `2` variables of `B.q₁`. -/
def ShadowBlock.q₁Vars {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Finset (Fin n) :=
  {B.q₁_l₁.var, B.q₁_l₂.var}

/-- The `2` variables of `B.q₂`. -/
def ShadowBlock.q₂Vars {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) : Finset (Fin n) :=
  {B.q₂_l₁.var, B.q₂_l₂.var}

/-- Evaluation of a `ShadowBlock`: `B.q₁ ∧ B.q₂ ∧ B.m` under `a`. -/
def ShadowBlock.eval {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) (a : Assignment n) : Bool :=
  B.q₁.eval a && B.q₂.eval a && B.m.eval a

/-- Half-block selector (`false` = `q₁`, `true` = `q₂`) used during `ShadowConfig` compression. -/
private def ShadowBlock.halfVars {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) (side : Bool) :
    Finset (Fin n) :=
  if side then B.q₂Vars else B.q₁Vars

/-- Half-block evaluation (`q₁` or `q₂`) under `a`. -/
private def ShadowBlock.evalHalf {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf) (side : Bool)
    (a : Assignment n) : Bool :=
  if side then B.q₂.eval a else B.q₁.eval a

/-- List-indexed `FLMNV25` shadow configuration (`D = Q ∧ M`) whose blocks use pairwise disjoint
halves (all `4 * blocks.length` variables pairwise distinct) and whose matching edges stay inside `L_mem`. -/
structure ShadowConfig {n : Nat} (cnf : CNF n) (s : Nat) (OM : OnlineMatching cnf s 2) where
  blocks : List (ShadowBlock cnf)
  disjoint_q₁_q₂ : ∀ B ∈ blocks, Disjoint B.q₁Vars B.q₂Vars
  disjoint_blocks : blocks.Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars)
  in_matching : OM.mem (blocks.foldr (fun B acc => B.edges ∪ acc) ∅)

/-- All edges in `D`. -/
def ShadowConfig.edgeFinset {n : Nat} {cnf : CNF n} {s : Nat} {OM : OnlineMatching cnf s 2}
    (D : ShadowConfig cnf s OM) : Finset (Fin cnf.length × Fin n) :=
  D.blocks.foldr (fun B acc => B.edges ∪ acc) ∅

/-- All variables appearing in `D`. -/
def ShadowConfig.vars {n : Nat} {cnf : CNF n} {s : Nat} {OM : OnlineMatching cnf s 2}
    (D : ShadowConfig cnf s OM) : Finset (Fin n) :=
  D.blocks.foldr (fun B acc => B.vars ∪ acc) ∅

/-- Total number of edges in `D.edgeFinset` is `4 * D.blocks.length`. -/
theorem ShadowConfig.card_edgeFinset {n : Nat} {cnf : CNF n} {s : Nat}
    {OM : OnlineMatching cnf s 2} (D : ShadowConfig cnf s OM) :
    D.edgeFinset.card = 4 * D.blocks.length := by
  classical
  have hvars_disj : ∀ (B₁ B₂ : ShadowBlock cnf), Disjoint B₁.vars B₂.vars →
      Disjoint B₁.edges B₂.edges := by
    intro B₁ B₂ hdisj
    rw [Finset.disjoint_left]
    intro ⟨ci, v⟩ h1 h2
    have hv1 : v ∈ B₁.vars := by
      simp only [ShadowBlock.edges, Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h | h | h <;> cases h <;> tauto
    have hv2 : v ∈ B₂.vars := by
      simp only [ShadowBlock.edges, Finset.mem_insert, Finset.mem_singleton] at h2
      simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton]
      rcases h2 with h | h | h | h <;> cases h <;> tauto
    exact (Finset.disjoint_left.mp hdisj hv1) hv2
  have hblock_card : ∀ B ∈ D.blocks, B.edges.card = 4 := by
    intro B hB
    have hd := D.disjoint_q₁_q₂ B hB
    have hv12 : B.q₁_l₁.var ≠ B.q₁_l₂.var := B.q₁_disj
    have hv34 : B.q₂_l₁.var ≠ B.q₂_l₂.var := B.q₂_disj
    have hneq : ∀ v ∈ B.q₁Vars, ∀ w ∈ B.q₂Vars, v ≠ w := fun v hv w hw heq =>
      (Finset.disjoint_left.mp hd hv) (heq ▸ hw)
    have h13 : B.q₁_l₁.var ≠ B.q₂_l₁.var := hneq _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have h14 : B.q₁_l₁.var ≠ B.q₂_l₂.var := hneq _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have h23 : B.q₁_l₂.var ≠ B.q₂_l₁.var := hneq _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have h24 : B.q₁_l₂.var ≠ B.q₂_l₂.var := hneq _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    dsimp only [ShadowBlock.edges]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]; exact fun h => hv34 h.2
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (h | h)
      · exact h23 h.2
      · exact h24 h.2
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (h | h | h)
      · exact hv12 h.2
      · exact h13 h.2
      · exact h14 h.2
  have hrec : ∀ (bs : List (ShadowBlock cnf)),
      (∀ B ∈ bs, B.edges.card = 4) →
      bs.Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars) →
      (bs.foldr (fun (B : ShadowBlock cnf) acc => B.edges ∪ acc) ∅).card = 4 * bs.length := by
    intro bs
    induction bs with
    | nil => intro _ _; simp
    | cons B bs ih =>
        intro hc hpw
        rw [List.pairwise_cons] at hpw
        have hdisj : Disjoint B.edges (bs.foldr (fun (B' : ShadowBlock cnf) acc => B'.edges ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro e heB heTail
          have hex : ∃ B' ∈ bs, e ∈ B'.edges := by
            clear hpw ih hc heB
            induction bs with
            | nil => simp at heTail
            | cons B0 bs0 ih0 =>
                simp only [List.foldr_cons, Finset.mem_union] at heTail
                rcases heTail with h0 | htail
                · exact ⟨B0, List.mem_cons_self, h0⟩
                · obtain ⟨B', hB', he'⟩ := ih0 htail
                  exact ⟨B', List.mem_cons_of_mem _ hB', he'⟩
          obtain ⟨B', hB', he'⟩ := hex
          exact (Finset.disjoint_left.mp (hvars_disj B B' (hpw.1 B' hB')) heB) he'
        rw [List.foldr_cons, Finset.card_union_of_disjoint hdisj, hc B List.mem_cons_self,
          ih (fun B' hB' => hc B' (List.mem_cons_of_mem _ hB')) hpw.2, List.length_cons]
        omega
  exact hrec D.blocks hblock_card D.disjoint_blocks

/-- Assignment `a` satisfies a `ShadowConfig D` when it satisfies every block `B.eval a = true`. -/
def ShadowConfig.satisfies {n : Nat} {cnf : CNF n} {s : Nat} {OM : OnlineMatching cnf s 2}
    (D : ShadowConfig cnf s OM) (a : Assignment n) : Prop :=
  ∀ B ∈ D.blocks, B.eval a = true

/-- `ShadowConfig D` semantically implies `PCR` configuration `cfg` over `[CommRing F]`. -/
def ShadowConfig.implies {F : Type} [CommRing F] {n : Nat} {cnf : CNF n} {s : Nat}
    {OM : OnlineMatching cnf s 2} (D : ShadowConfig cnf s OM)
    (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ a : Assignment n, D.satisfies a →
    ∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0

/-- Helper: flipping two disjoint literal variables in an assignment preserves everything else. -/
private def patchVars {n : Nat} (a : Assignment n) (entries : List (Fin n × Bool)) : Assignment n :=
  entries.foldr (fun (kv : Fin n × Bool) f v => if v = kv.1 then kv.2 else f v) a

private theorem patchVars_eq_self_of_not_mem {n : Nat} (a : Assignment n)
    (entries : List (Fin n × Bool)) {v : Fin n} (hv : ∀ kv ∈ entries, kv.1 ≠ v) :
    patchVars a entries v = a v := by
  induction entries with
  | nil => rfl
  | cons kv kvs ih =>
      dsimp only [patchVars, List.foldr_cons]
      have hne : v ≠ kv.1 := (hv kv List.mem_cons_self).symm
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
      exact ih (fun k hk => hv k (List.mem_cons_of_mem _ hk))

private theorem patchVars_head {n : Nat} (a : Assignment n) (k : Fin n) (b : Bool)
    (entries : List (Fin n × Bool)) :
    patchVars a ((k, b) :: entries) k = b := by
  dsimp only [patchVars, List.foldr_cons]
  rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]

private theorem patchVars_eq_of_mem_nodup {n : Nat} (a : Assignment n)
    (entries : List (Fin n × Bool)) (hnd : (entries.map Prod.fst).Nodup)
    {k : Fin n} {b : Bool} (hm : (k, b) ∈ entries) :
    patchVars a entries k = b := by
  induction entries with
  | nil => cases hm
  | cons kv kvs ih =>
      obtain ⟨hkv_nin, hkvs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact patchVars_head a _ _ _
      · dsimp only [patchVars, List.foldr_cons]
        have hne : k ≠ kv.1 := fun heq =>
          hkv_nin (List.mem_map.mpr ⟨(k, b), hmem, heq⟩)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
        exact ih hkvs_nd hmem

/-- Satisfying literals on a pairwise-distinct block `[B]` inside `patchVars` satisfies `B.eval`. -/
private theorem block_patch_entries_spec {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf)
    (hdisj : Disjoint B.q₁Vars B.q₂Vars) :
    ∃ entries : List (Fin n × Bool),
      (∀ kv ∈ entries, kv.1 ∈ B.vars) ∧
      (entries.map Prod.fst).Nodup ∧
      ∀ a : Assignment n, B.eval (patchVars a entries) = true := by
  classical
  have h12 : B.q₁_l₁.var ≠ B.q₁_l₂.var := B.q₁_disj
  have h1_disj : ∀ v ∈ B.q₁Vars, ∀ w ∈ B.q₂Vars, v ≠ w := fun v hv w hw heq =>
    (Finset.disjoint_left.mp hdisj hv) (heq ▸ hw)
  rcases B.m_var₁ with hm1 | hm1
  · -- `m_l₁` is on `q₁_l₁.var`; pick `q₁_l₂` to satisfy `q₁`, and `q₂_l₁` to satisfy `q₂`
    have hne1 : B.m_l₁.var ≠ B.q₁_l₂.var := hm1.symm ▸ h12
    have hne2 : B.m_l₁.var ≠ B.q₂_l₁.var :=
      hm1.symm ▸ h1_disj _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have hne3 : B.q₁_l₂.var ≠ B.q₂_l₁.var :=
      h1_disj _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have hnd' : ([B.m_l₁.var, B.q₁_l₂.var, B.q₂_l₁.var] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨fun h => by rcases h with h | h; exact hne1 h; exact hne2 h, hne3⟩
    refine ⟨[(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₂.var, B.q₁_l₂.sign), (B.q₂_l₁.var, B.q₂_l₁.sign)],
      ?_, ?_, fun a => ?_⟩
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        simp [ShadowBlock.vars, hm1]
    · simp only [List.map_cons, List.map_nil]
      exact hnd'
    · have hm : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₂.var, B.q₁_l₂.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.m_l₁.var = B.m_l₁.sign :=
        patchVars_head a _ _ _
      have hq1 : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₂.var, B.q₁_l₂.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.q₁_l₂.var = B.q₁_l₂.sign :=
        patchVars_eq_of_mem_nodup a _ (by simpa using hnd') (by simp)
      have hq2 : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₂.var, B.q₁_l₂.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.q₂_l₁.var = B.q₂_l₁.sign :=
        patchVars_eq_of_mem_nodup a _ (by simpa using hnd') (by simp)
      simp only [ShadowBlock.eval, ShadowBlock.q₁, ShadowBlock.q₂, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨⟨Or.inr ?_, Or.inl ?_⟩, Or.inl ?_⟩
      · simp [Lit.eval, hq1]
      · simp [Lit.eval, hq2]
      · simp [Lit.eval, hm]
  · -- `m_l₁` is on `q₁_l₂.var`; pick `q₁_l₁` to satisfy `q₁`, and `q₂_l₁` to satisfy `q₂`
    have hne1 : B.m_l₁.var ≠ B.q₁_l₁.var := hm1.symm ▸ h12.symm
    have hne2 : B.m_l₁.var ≠ B.q₂_l₁.var :=
      hm1.symm ▸ h1_disj _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have hne3 : B.q₁_l₁.var ≠ B.q₂_l₁.var :=
      h1_disj _ (by simp [ShadowBlock.q₁Vars]) _ (by simp [ShadowBlock.q₂Vars])
    have hnd' : ([B.m_l₁.var, B.q₁_l₁.var, B.q₂_l₁.var] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨fun h => by rcases h with h | h; exact hne1 h; exact hne2 h, hne3⟩
    refine ⟨[(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₁.var, B.q₁_l₁.sign), (B.q₂_l₁.var, B.q₂_l₁.sign)],
      ?_, ?_, fun a => ?_⟩
    · intro kv hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        simp [ShadowBlock.vars, hm1]
    · simp only [List.map_cons, List.map_nil]
      exact hnd'
    · have hm : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₁.var, B.q₁_l₁.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.m_l₁.var = B.m_l₁.sign :=
        patchVars_head a _ _ _
      have hq1 : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₁.var, B.q₁_l₁.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.q₁_l₁.var = B.q₁_l₁.sign :=
        patchVars_eq_of_mem_nodup a _ (by simpa using hnd') (by simp)
      have hq2 : patchVars a [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₁.var, B.q₁_l₁.sign),
          (B.q₂_l₁.var, B.q₂_l₁.sign)] B.q₂_l₁.var = B.q₂_l₁.sign :=
        patchVars_eq_of_mem_nodup a _ (by simpa using hnd') (by simp)
      simp only [ShadowBlock.eval, ShadowBlock.q₁, ShadowBlock.q₂, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨⟨Or.inl ?_, Or.inl ?_⟩, Or.inl ?_⟩
      · simp [Lit.eval, hq1]
      · simp [Lit.eval, hq2]
      · simp [Lit.eval, hm]

/-- `B.eval` only reads variables in `B.vars`. -/
private theorem block_eval_congr {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf)
    {a b : Assignment n} (h : ∀ v ∈ B.vars, a v = b v) :
    B.eval a = B.eval b := by
  have hmem : ∀ (l : Lit n), l.var ∈ B.vars → l.eval a = l.eval b := fun l hl => by
    dsimp only [Lit.eval]; rw [h l.var hl]
  have hm1 : B.m_l₁.var ∈ B.vars := by
    rcases B.m_var₁ with h1 | h1 <;> simp [ShadowBlock.vars, h1]
  have hm2 : B.m_l₂.var ∈ B.vars := by
    rcases B.m_var₂ with h2 | h2 <;> simp [ShadowBlock.vars, h2]
  simp only [ShadowBlock.eval, ShadowBlock.q₁, ShadowBlock.q₂, ShadowBlock.m, Clause.eval,
    List.any_cons, List.any_nil, Bool.or_false]
  rw [hmem B.q₁_l₁ (by simp [ShadowBlock.vars]), hmem B.q₁_l₂ (by simp [ShadowBlock.vars]),
    hmem B.q₂_l₁ (by simp [ShadowBlock.vars]), hmem B.q₂_l₂ (by simp [ShadowBlock.vars]),
    hmem B.m_l₁ hm1, hmem B.m_l₂ hm2]

/-- Every `ShadowConfig` is satisfiable (`FLMNV25` invariant (a)). -/
theorem ShadowConfig.satisfiable {n : Nat} {cnf : CNF n} {s : Nat}
    {OM : OnlineMatching cnf s 2} (D : ShadowConfig cnf s OM) :
    ∃ a : Assignment n, D.satisfies a := by
  have hgen : ∀ (bs : List (ShadowBlock cnf)),
      (∀ B ∈ bs, Disjoint B.q₁Vars B.q₂Vars) →
      bs.Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars) →
      ∀ base : Assignment n,
        ∃ a : Assignment n, (∀ v, (∀ B ∈ bs, v ∉ B.vars) → a v = base v) ∧
          ∀ B ∈ bs, B.eval a = true := by
    intro bs
    induction bs with
    | nil =>
        intro _ _ base
        exact ⟨base, fun _ _ => rfl, fun _ h => by cases h⟩
    | cons B bs ih =>
        intro hdisj hpw base
        rw [List.pairwise_cons] at hpw
        obtain ⟨entries, hvars, _, heval⟩ := block_patch_entries_spec B (hdisj B List.mem_cons_self)
        obtain ⟨a_tail, hagree_tail, hsat_tail⟩ := ih
          (fun B' hB' => hdisj B' (List.mem_cons_of_mem _ hB')) hpw.2 (patchVars base entries)
        refine ⟨a_tail, fun v hv => ?_, fun B' hB' => ?_⟩
        · have hvB : v ∉ B.vars := hv B List.mem_cons_self
          have hvTail : ∀ B' ∈ bs, v ∉ B'.vars := fun B' hB' => hv B' (List.mem_cons_of_mem _ hB')
          rw [hagree_tail v hvTail]
          exact patchVars_eq_self_of_not_mem base entries fun kv hkv => fun heq => hvB (heq ▸ hvars kv hkv)
        · rcases List.mem_cons.mp hB' with hBeq | hB'_tail
          · rw [hBeq]
            have hB_agree : ∀ v ∈ B.vars, a_tail v = patchVars base entries v := by
              intro v hvB
              apply hagree_tail v
              intro B'' hB'' hmem
              exact (Finset.disjoint_left.mp (hpw.1 B'' hB'') hvB) hmem
            rw [block_eval_congr B hB_agree]
            exact heval base
          · exact hsat_tail B' hB'_tail
  obtain ⟨a, _, ha⟩ := hgen D.blocks D.disjoint_q₁_q₂ D.disjoint_blocks (fun _ => false)
  exact ⟨a, ha⟩

/-- Satisfying `B` on its remaining `q`-side (`!side`) when the `side`-side (`B.evalHalf side a`) already holds. -/
private theorem patch_dropped_half {n : Nat} {cnf : CNF n} (B : ShadowBlock cnf)
    (hdisj : Disjoint B.q₁Vars B.q₂Vars) (side : Bool) (a : Assignment n)
    (hside : B.evalHalf side a = true) :
    ∃ entries : List (Fin n × Bool),
      (∀ kv ∈ entries, kv.1 ∈ B.halfVars (!side)) ∧
      B.eval (patchVars a entries) = true := by
  classical
  have h1_disj : ∀ v ∈ B.q₁Vars, ∀ w ∈ B.q₂Vars, v ≠ w := fun v hv w hw heq =>
    (Finset.disjoint_left.mp hdisj hv) (heq ▸ hw)
  cases side
  · -- `side = false`: `B.q₁.eval a = true` already holds; patch only `B.q₂Vars`
    have hq1_true : B.q₁.eval a = true := hside
    rcases B.m_var₂ with hm2 | hm2
    · let entries := [(B.m_l₂.var, B.m_l₂.sign), (B.q₂_l₂.var, B.q₂_l₂.sign)]
      have hvars : ∀ kv ∈ entries, kv.1 ∈ B.halfVars (!false) := by
        intro kv hkv
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [ShadowBlock.halfVars, ShadowBlock.q₂Vars, hm2]
      refine ⟨entries, hvars, ?_⟩
      have hnd : (entries.map Prod.fst).Nodup := by
        simp only [entries, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, hm2]
        exact B.q₂_disj
      have hm : patchVars a entries B.m_l₂.var = B.m_l₂.sign := patchVars_head a _ _ _
      have hq2 : patchVars a entries B.q₂_l₂.var = B.q₂_l₂.sign :=
        patchVars_eq_of_mem_nodup a entries hnd (by simp [entries])
      have hq1_agree : B.q₁.eval (patchVars a entries) = B.q₁.eval a := by
        have h11 : patchVars a entries B.q₁_l₁.var = a B.q₁_l₁.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            h1_disj B.q₁_l₁.var (by simp [ShadowBlock.q₁Vars]) kv.1 (hvars kv hkv) heq.symm
        have h12 : patchVars a entries B.q₁_l₂.var = a B.q₁_l₂.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            h1_disj B.q₁_l₂.var (by simp [ShadowBlock.q₁Vars]) kv.1 (hvars kv hkv) heq.symm
        simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, h11, h12]
      simp only [ShadowBlock.eval, hq1_agree, hq1_true, ShadowBlock.q₂, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true, true_and]
      exact ⟨Or.inr (by simp [Lit.eval, hq2]), Or.inr (by simp [Lit.eval, hm])⟩
    · let entries := [(B.m_l₂.var, B.m_l₂.sign), (B.q₂_l₁.var, B.q₂_l₁.sign)]
      have hvars : ∀ kv ∈ entries, kv.1 ∈ B.halfVars (!false) := by
        intro kv hkv
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [ShadowBlock.halfVars, ShadowBlock.q₂Vars, hm2]
      refine ⟨entries, hvars, ?_⟩
      have hnd : (entries.map Prod.fst).Nodup := by
        simp only [entries, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, hm2]
        exact B.q₂_disj.symm
      have hm : patchVars a entries B.m_l₂.var = B.m_l₂.sign := patchVars_head a _ _ _
      have hq2 : patchVars a entries B.q₂_l₁.var = B.q₂_l₁.sign :=
        patchVars_eq_of_mem_nodup a entries hnd (by simp [entries])
      have hq1_agree : B.q₁.eval (patchVars a entries) = B.q₁.eval a := by
        have h11 : patchVars a entries B.q₁_l₁.var = a B.q₁_l₁.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            h1_disj B.q₁_l₁.var (by simp [ShadowBlock.q₁Vars]) kv.1 (hvars kv hkv) heq.symm
        have h12 : patchVars a entries B.q₁_l₂.var = a B.q₁_l₂.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            h1_disj B.q₁_l₂.var (by simp [ShadowBlock.q₁Vars]) kv.1 (hvars kv hkv) heq.symm
        simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, h11, h12]
      simp only [ShadowBlock.eval, hq1_agree, hq1_true, ShadowBlock.q₂, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true, true_and]
      exact ⟨Or.inl (by simp [Lit.eval, hq2]), Or.inr (by simp [Lit.eval, hm])⟩
  · -- `side = true`: `B.q₂.eval a = true` already holds; patch only `B.q₁Vars`
    have hq2_true : B.q₂.eval a = true := hside
    rcases B.m_var₁ with hm1 | hm1
    · let entries := [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₂.var, B.q₁_l₂.sign)]
      have hvars : ∀ kv ∈ entries, kv.1 ∈ B.halfVars (!true) := by
        intro kv hkv
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [ShadowBlock.halfVars, ShadowBlock.q₁Vars, hm1]
      refine ⟨entries, hvars, ?_⟩
      have hnd : (entries.map Prod.fst).Nodup := by
        simp only [entries, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, hm1]
        exact B.q₁_disj
      have hm : patchVars a entries B.m_l₁.var = B.m_l₁.sign := patchVars_head a _ _ _
      have hq1 : patchVars a entries B.q₁_l₂.var = B.q₁_l₂.sign :=
        patchVars_eq_of_mem_nodup a entries hnd (by simp [entries])
      have hq2_agree : B.q₂.eval (patchVars a entries) = B.q₂.eval a := by
        have h21 : patchVars a entries B.q₂_l₁.var = a B.q₂_l₁.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            (h1_disj kv.1 (hvars kv hkv) B.q₂_l₁.var (by simp [ShadowBlock.q₂Vars])) heq
        have h22 : patchVars a entries B.q₂_l₂.var = a B.q₂_l₂.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            (h1_disj kv.1 (hvars kv hkv) B.q₂_l₂.var (by simp [ShadowBlock.q₂Vars])) heq
        simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, h21, h22]
      simp only [ShadowBlock.eval, hq2_agree, hq2_true, ShadowBlock.q₁, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨⟨Or.inr (by simp [Lit.eval, hq1]), trivial⟩, Or.inl (by simp [Lit.eval, hm])⟩
    · let entries := [(B.m_l₁.var, B.m_l₁.sign), (B.q₁_l₁.var, B.q₁_l₁.sign)]
      have hvars : ∀ kv ∈ entries, kv.1 ∈ B.halfVars (!true) := by
        intro kv hkv
        simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp [ShadowBlock.halfVars, ShadowBlock.q₁Vars, hm1]
      refine ⟨entries, hvars, ?_⟩
      have hnd : (entries.map Prod.fst).Nodup := by
        simp only [entries, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true, hm1]
        exact B.q₁_disj.symm
      have hm : patchVars a entries B.m_l₁.var = B.m_l₁.sign := patchVars_head a _ _ _
      have hq1 : patchVars a entries B.q₁_l₁.var = B.q₁_l₁.sign :=
        patchVars_eq_of_mem_nodup a entries hnd (by simp [entries])
      have hq2_agree : B.q₂.eval (patchVars a entries) = B.q₂.eval a := by
        have h21 : patchVars a entries B.q₂_l₁.var = a B.q₂_l₁.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            (h1_disj kv.1 (hvars kv hkv) B.q₂_l₁.var (by simp [ShadowBlock.q₂Vars])) heq
        have h22 : patchVars a entries B.q₂_l₂.var = a B.q₂_l₂.var :=
          patchVars_eq_self_of_not_mem a entries fun kv hkv heq =>
            (h1_disj kv.1 (hvars kv hkv) B.q₂_l₂.var (by simp [ShadowBlock.q₂Vars])) heq
        simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Lit.eval, h21, h22]
      simp only [ShadowBlock.eval, hq2_agree, hq2_true, ShadowBlock.q₁, ShadowBlock.m,
        Clause.eval_cons, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨⟨Or.inl (by simp [Lit.eval, hq1]), trivial⟩, Or.inl (by simp [Lit.eval, hm])⟩

/-- Helper: extract a half-axiom `(ci, l₁, l₂, ...)` from a `ShadowBlock` and Boolean side (`false = q₁, true = q₂`). -/
private def ShadowBlock.halfBlock {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf) (s₁ : Bool)
    (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) : ShadowBlock cnf :=
  match s₁, s₂ with
  | false, false =>
      { ci₁ := B₁.ci₁, q₁_l₁ := B₁.q₁_l₁, q₁_l₂ := B₁.q₁_l₂
        q₁_l₁_mem := B₁.q₁_l₁_mem, q₁_l₂_mem := B₁.q₁_l₂_mem, q₁_disj := B₁.q₁_disj
        ci₂ := B₂.ci₁, q₂_l₁ := B₂.q₁_l₁, q₂_l₂ := B₂.q₁_l₂
        q₂_l₁_mem := B₂.q₁_l₁_mem, q₂_l₂_mem := B₂.q₁_l₂_mem, q₂_disj := B₂.q₁_disj
        m_l₁ := ml₁, m_l₂ := ml₂
        m_var₁ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₁Vars] using hm₁
        m_var₂ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₁Vars] using hm₂ }
  | false, true =>
      { ci₁ := B₁.ci₁, q₁_l₁ := B₁.q₁_l₁, q₁_l₂ := B₁.q₁_l₂
        q₁_l₁_mem := B₁.q₁_l₁_mem, q₁_l₂_mem := B₁.q₁_l₂_mem, q₁_disj := B₁.q₁_disj
        ci₂ := B₂.ci₂, q₂_l₁ := B₂.q₂_l₁, q₂_l₂ := B₂.q₂_l₂
        q₂_l₁_mem := B₂.q₂_l₁_mem, q₂_l₂_mem := B₂.q₂_l₂_mem, q₂_disj := B₂.q₂_disj
        m_l₁ := ml₁, m_l₂ := ml₂
        m_var₁ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₁Vars] using hm₁
        m_var₂ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₂Vars] using hm₂ }
  | true, false =>
      { ci₁ := B₁.ci₂, q₁_l₁ := B₁.q₂_l₁, q₁_l₂ := B₁.q₂_l₂
        q₁_l₁_mem := B₁.q₂_l₁_mem, q₁_l₂_mem := B₁.q₂_l₂_mem, q₁_disj := B₁.q₂_disj
        ci₂ := B₂.ci₁, q₂_l₁ := B₂.q₁_l₁, q₂_l₂ := B₂.q₁_l₂
        q₂_l₁_mem := B₂.q₁_l₁_mem, q₂_l₂_mem := B₂.q₁_l₂_mem, q₂_disj := B₂.q₁_disj
        m_l₁ := ml₁, m_l₂ := ml₂
        m_var₁ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₂Vars] using hm₁
        m_var₂ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₁Vars] using hm₂ }
  | true, true =>
      { ci₁ := B₁.ci₂, q₁_l₁ := B₁.q₂_l₁, q₁_l₂ := B₁.q₂_l₂
        q₁_l₁_mem := B₁.q₂_l₁_mem, q₁_l₂_mem := B₁.q₂_l₂_mem, q₁_disj := B₁.q₂_disj
        ci₂ := B₂.ci₂, q₂_l₁ := B₂.q₂_l₁, q₂_l₂ := B₂.q₂_l₂
        q₂_l₁_mem := B₂.q₂_l₁_mem, q₂_l₂_mem := B₂.q₂_l₂_mem, q₂_disj := B₂.q₂_disj
        m_l₁ := ml₁, m_l₂ := ml₂
        m_var₁ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₂Vars] using hm₁
        m_var₂ := by simpa [ShadowBlock.halfVars, ShadowBlock.q₂Vars] using hm₂ }

private theorem ShadowBlock.halfBlock_q₁Vars {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf)
    (s₁ : Bool) (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) :
    (ShadowBlock.halfBlock B₁ s₁ B₂ s₂ ml₁ ml₂ hm₁ hm₂).q₁Vars = B₁.halfVars s₁ := by
  cases s₁ <;> cases s₂ <;> rfl

private theorem ShadowBlock.halfBlock_q₂Vars {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf)
    (s₁ : Bool) (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) :
    (ShadowBlock.halfBlock B₁ s₁ B₂ s₂ ml₁ ml₂ hm₁ hm₂).q₂Vars = B₂.halfVars s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

private theorem ShadowBlock.halfBlock_vars {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf)
    (s₁ : Bool) (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) :
    (ShadowBlock.halfBlock B₁ s₁ B₂ s₂ ml₁ ml₂ hm₁ hm₂).vars =
      B₁.halfVars s₁ ∪ B₂.halfVars s₂ := by
  cases s₁ <;> cases s₂ <;>
    simp only [ShadowBlock.halfBlock, ShadowBlock.vars, ShadowBlock.halfVars,
      ShadowBlock.q₁Vars, ShadowBlock.q₂Vars, Bool.false_eq_true, ↓reduceIte] <;>
    ext v <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto

private theorem ShadowBlock.halfBlock_edges_sub {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf)
    (s₁ : Bool) (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) :
    (ShadowBlock.halfBlock B₁ s₁ B₂ s₂ ml₁ ml₂ hm₁ hm₂).edges ⊆ B₁.edges ∪ B₂.edges := by
  cases s₁ <;> cases s₂ <;>
    simp only [ShadowBlock.halfBlock, ShadowBlock.edges] <;>
    intro e he <;>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;>
    rcases he with rfl | rfl | rfl | rfl <;> tauto

private theorem ShadowBlock.halfBlock_eval_imp {n : Nat} {cnf : CNF n} (B₁ : ShadowBlock cnf)
    (s₁ : Bool) (B₂ : ShadowBlock cnf) (s₂ : Bool) (ml₁ ml₂ : Lit n)
    (hm₁ : ml₁.var ∈ B₁.halfVars s₁) (hm₂ : ml₂.var ∈ B₂.halfVars s₂) (a : Assignment n)
    (hev : (ShadowBlock.halfBlock B₁ s₁ B₂ s₂ ml₁ ml₂ hm₁ hm₂).eval a = true) :
    B₁.evalHalf s₁ a = true ∧ B₂.evalHalf s₂ a = true ∧
      (ml₁.eval a = true ∨ ml₂.eval a = true) := by
  cases s₁ <;> cases s₂ <;>
    simp only [ShadowBlock.halfBlock, ShadowBlock.eval, ShadowBlock.evalHalf,
      ShadowBlock.q₁, ShadowBlock.q₂, ShadowBlock.m, Clause.eval, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hev ⊢ <;>
    tauto

/-- **Shadow-Configuration Locality Lemma (`FLMNV25 Lemma 3.6`):**
If `D` implies `cfg`, then there exists a compressed `D'` using a subset of `D`'s edges
(`D'.edgeFinset ⊆ D.edgeFinset`, hence `OM.mem D'.edgeFinset`) that still implies `cfg` and
satisfies `D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg`. -/
theorem shadow_locality_lemma {F : Type} [CommRing F] {n : Nat} {cnf : CNF n} {s : Nat}
    {OM : OnlineMatching cnf s 2} (D : ShadowConfig cnf s OM)
    (cfg : List (SparsePoly F (2 * n))) (himp : D.implies cfg) :
    ∃ D' : ShadowConfig cnf s OM,
      D'.edgeFinset ⊆ D.edgeFinset ∧
      D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg ∧
      D'.implies cfg := by
  classical
  let U : Finset (Fin (2 * n) →₀ Nat) := cfgAllMonos cfg
  let monoNb : (Fin (2 * n) →₀ Nat) → Finset (Fin D.blocks.length) := fun e =>
    Finset.univ.filter fun bi => ∃ v ∈ monoBaseVars e, v ∈ (D.blocks[bi]).vars
  let cands : Finset (Finset (Fin (2 * n) →₀ Nat)) :=
    U.powerset.filter fun A => (A.biUnion monoNb).card ≤ 2 * A.card
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁_mem).1
  have hU₁_deg : (U₁.biUnion monoNb).card ≤ 2 * U₁.card := (Finset.mem_filter.mp hU₁_mem).2
  let U₂ : Finset (Fin (2 * n) →₀ Nat) := U \ U₁
  let M₁ : Finset (Fin D.blocks.length) := U₁.biUnion monoNb
  let M₂ : Finset (Fin D.blocks.length) := Finset.univ \ M₁
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion monoNb) ∩ M₂).card := by
    intro A hAU₂
    by_cases hAne : A = ∅
    · subst hAne; simp
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
      have hdisj_U : Disjoint U₁ A := by
        rw [Finset.disjoint_right]
        intro x hxA hxU₁
        exact (Finset.mem_sdiff.mp (hAU₂ hxA)).2 hxU₁
      have hsub_union : U₁ ∪ A ⊆ U := Finset.union_subset hU₁_sub (Finset.Subset.trans hAU₂ Finset.sdiff_subset)
      have hcard_lt : U₁.card < (U₁ ∪ A).card := by
        rw [Finset.card_union_of_disjoint hdisj_U]
        exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hA_ne)
      have hnin_cands : U₁ ∪ A ∉ cands := fun hin =>
        Nat.not_lt.mpr (hU₁_max (U₁ ∪ A) hin) hcard_lt
      have hgt : 2 * (U₁ ∪ A).card < ((U₁ ∪ A).biUnion monoNb).card := by
        by_contra hle
        apply hnin_cands
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_union, Nat.le_of_not_lt hle⟩
      have hunion_bi : (U₁ ∪ A).biUnion monoNb ⊆ M₁ ∪ (A.biUnion monoNb ∩ M₂) := by
        intro bi hbi
        rcases Finset.mem_biUnion.mp hbi with ⟨e, he, hbi_e⟩
        rcases Finset.mem_union.mp he with he1 | heA
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he1, hbi_e⟩)
        · by_cases hM1 : bi ∈ M₁
          · exact Finset.mem_union_left _ hM1
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e, heA, hbi_e⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hM1⟩⟩)
      have hle_bi := le_trans (Finset.card_le_card hunion_bi) (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hdisj_U] at hgt
      change 2 * (U₁.card + A.card) < ((U₁ ∪ A).biUnion monoNb).card at hgt
      change ((U₁ ∪ A).biUnion monoNb).card ≤ M₁.card + ((A.biUnion monoNb) ∩ M₂).card at hle_bi
      have hM₁_le : M₁.card ≤ 2 * U₁.card := hU₁_deg
      omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ :=
    exists_two_matching_on_finset U₂ M₂ monoNb hhall
  -- Pick witness twin literal `w₁, w₂` and side `s₁, s₂` for each `e ∈ U₂`
  let pickTwin : ∀ (e : { x // x ∈ U₂ }) (bi : Fin D.blocks.length), bi ∈ monoNb e.1 →
      { w : Fin (2 * n) // w ∈ e.1.support ∧ twinVarBase w ∈ (D.blocks[bi]).vars } := fun e bi hbi =>
    let hex : ∃ w : Fin (2 * n), w ∈ e.1.support ∧ twinVarBase w ∈ (D.blocks[bi]).vars := by
      have hv := (Finset.mem_filter.mp hbi).2
      rcases hv with ⟨v, hv_mono, hv_blk⟩
      rw [monoBaseVars, Finset.mem_image] at hv_mono
      obtain ⟨w, hw_sup, rfl⟩ := hv_mono
      exact ⟨w, hw_sup, hv_blk⟩
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let w₁Of (e : { x // x ∈ U₂ }) := pickTwin e (f₁ e) (Finset.mem_inter.mp (hf_mem e).1).1
  let w₂Of (e : { x // x ∈ U₂ }) := pickTwin e (f₂ e) (Finset.mem_inter.mp (hf_mem e).2).1
  let s₁Of (e : { x // x ∈ U₂ }) : Bool :=
    !decide (twinVarBase (w₁Of e).1 ∈ (D.blocks[f₁ e]).q₁Vars)
  let s₂Of (e : { x // x ∈ U₂ }) : Bool :=
    !decide (twinVarBase (w₂Of e).1 ∈ (D.blocks[f₂ e]).q₁Vars)
  have hs₁_mem : ∀ e, (litForTwinVar (w₁Of e).1).var ∈ (D.blocks[f₁ e]).halfVars (s₁Of e) := by
    intro e
    rw [litForTwinVar_var]
    have hv := (w₁Of e).2.2
    by_cases hq1 : twinVarBase (w₁Of e).1 ∈ (D.blocks[f₁ e]).q₁Vars
    · have hs : s₁Of e = false := by
        dsimp only [s₁Of]; simp only [hq1, decide_true, Bool.not_true]
      rw [hs, ShadowBlock.halfVars]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hq1
    · have hs : s₁Of e = true := by
        dsimp only [s₁Of]; simp only [hq1, decide_false, Bool.not_false]
      rw [hs, ShadowBlock.halfVars]
      simp only [↓reduceIte]
      simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [ShadowBlock.q₁Vars, Finset.mem_insert, Finset.mem_singleton] at hq1
      simp only [ShadowBlock.q₂Vars, Finset.mem_insert, Finset.mem_singleton]
      tauto
  have hs₂_mem : ∀ e, (litForTwinVar (w₂Of e).1).var ∈ (D.blocks[f₂ e]).halfVars (s₂Of e) := by
    intro e
    rw [litForTwinVar_var]
    have hv := (w₂Of e).2.2
    by_cases hq1 : twinVarBase (w₂Of e).1 ∈ (D.blocks[f₂ e]).q₁Vars
    · have hs : s₂Of e = false := by
        dsimp only [s₂Of]; simp only [hq1, decide_true, Bool.not_true]
      rw [hs, ShadowBlock.halfVars]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hq1
    · have hs : s₂Of e = true := by
        dsimp only [s₂Of]; simp only [hq1, decide_false, Bool.not_false]
      rw [hs, ShadowBlock.halfVars]
      simp only [↓reduceIte]
      simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [ShadowBlock.q₁Vars, Finset.mem_insert, Finset.mem_singleton] at hq1
      simp only [ShadowBlock.q₂Vars, Finset.mem_insert, Finset.mem_singleton]
      tauto
  let newBlock (e : { x // x ∈ U₂ }) : ShadowBlock cnf :=
    ShadowBlock.halfBlock (D.blocks[f₁ e]) (s₁Of e) (D.blocks[f₂ e]) (s₂Of e)
      (litForTwinVar (w₁Of e).1) (litForTwinVar (w₂Of e).1) (hs₁_mem e) (hs₂_mem e)
  let blocks₁ : List (ShadowBlock cnf) := M₁.toList.map fun bi => D.blocks[bi]
  let blocks₂ : List (ShadowBlock cnf) := U₂.attach.toList.map newBlock
  have hblocks_pw : (blocks₁ ++ blocks₂).Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars) := by
    have hD_pw_idx : ∀ i j : Fin D.blocks.length, i ≠ j →
        Disjoint (D.blocks[i]).vars (D.blocks[j]).vars := by
      intro i j hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp D.disjoint_blocks i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp D.disjoint_blocks j.val i.val j.isLt i.isLt hgt).symm
    have hhalf_sub : ∀ (B : ShadowBlock cnf) (side : Bool), B.halfVars side ⊆ B.vars := by
      intro B side v hv
      cases side <;> simp only [ShadowBlock.halfVars, ShadowBlock.q₁Vars, ShadowBlock.q₂Vars,
        ShadowBlock.vars, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hv ⊢ <;> tauto
    have h1 : blocks₁.Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars) := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {i j} hne => hD_pw_idx i j hne) (Finset.nodup_toList M₁)
    have h2 : blocks₂.Pairwise (fun B₁ B₂ => Disjoint B₁.vars B₂.vars) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp (fun {e₁ e₂} hne => ?_) (Finset.nodup_toList U₂.attach)
      rw [ShadowBlock.halfBlock_vars, ShadowBlock.halfBlock_vars]
      have hd11 : Disjoint ((D.blocks[f₁ e₁]).vars) ((D.blocks[f₁ e₂]).vars) :=
        hD_pw_idx _ _ (fun h => hne (hf₁_inj h))
      have hd12 : Disjoint ((D.blocks[f₁ e₁]).vars) ((D.blocks[f₂ e₂]).vars) :=
        hD_pw_idx _ _ (hf_disj e₁ e₂)
      have hd21 : Disjoint ((D.blocks[f₂ e₁]).vars) ((D.blocks[f₁ e₂]).vars) :=
        hD_pw_idx _ _ (fun h => hf_disj e₂ e₁ h.symm)
      have hd22 : Disjoint ((D.blocks[f₂ e₁]).vars) ((D.blocks[f₂ e₂]).vars) :=
        hD_pw_idx _ _ (fun h => hne (hf₂_inj h))
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hd11.mono (hhalf_sub _ _) (hhalf_sub _ _), hd12.mono (hhalf_sub _ _) (hhalf_sub _ _)⟩,
         Finset.disjoint_union_right.mpr
          ⟨hd21.mono (hhalf_sub _ _) (hhalf_sub _ _), hd22.mono (hhalf_sub _ _) (hhalf_sub _ _)⟩⟩
    rw [List.pairwise_append]
    refine ⟨h1, h2, fun B₁ hB₁ B₂ hB₂ => ?_⟩
    rw [List.mem_map] at hB₁ hB₂
    obtain ⟨i, hiM₁, rfl⟩ := hB₁
    obtain ⟨e, _, rfl⟩ := hB₂
    rw [ShadowBlock.halfBlock_vars]
    have hi1 : i ≠ f₁ e :=
      fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (heq ▸ Finset.mem_toList.mp hiM₁)
    have hi2 : i ≠ f₂ e :=
      fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (heq ▸ Finset.mem_toList.mp hiM₁)
    exact Finset.disjoint_union_right.mpr
      ⟨(hD_pw_idx i (f₁ e) hi1).mono_right (hhalf_sub _ _),
       (hD_pw_idx i (f₂ e) hi2).mono_right (hhalf_sub _ _)⟩
  have hblocks_disj_q : ∀ B ∈ blocks₁ ++ blocks₂, Disjoint B.q₁Vars B.q₂Vars := by
    intro B hB
    rcases List.mem_append.mp hB with hB1 | hB2
    · rw [List.mem_map] at hB1
      obtain ⟨i, _, rfl⟩ := hB1
      exact D.disjoint_q₁_q₂ (D.blocks[i]) (List.getElem_mem i.isLt)
    · rw [List.mem_map] at hB2
      obtain ⟨e, _, rfl⟩ := hB2
      rw [ShadowBlock.halfBlock_q₁Vars, ShadowBlock.halfBlock_q₂Vars]
      have hne : f₁ e ≠ f₂ e := hf_disj e e
      have hD_pw_idx : Disjoint (D.blocks[f₁ e]).vars (D.blocks[f₂ e]).vars := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact List.pairwise_iff_getElem.mp D.disjoint_blocks (f₁ e).val (f₂ e).val
            (f₁ e).isLt (f₂ e).isLt hlt
        · exact (List.pairwise_iff_getElem.mp D.disjoint_blocks (f₂ e).val (f₁ e).val
            (f₂ e).isLt (f₁ e).isLt hgt).symm
      have hhalf_sub : ∀ (B : ShadowBlock cnf) (side : Bool), B.halfVars side ⊆ B.vars := by
        intro B side v hv
        cases side <;> simp only [ShadowBlock.halfVars, ShadowBlock.q₁Vars, ShadowBlock.q₂Vars,
          ShadowBlock.vars, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hv ⊢ <;> tauto
      exact hD_pw_idx.mono (hhalf_sub _ _) (hhalf_sub _ _)
  have hedges_sub : ((blocks₁ ++ blocks₂).foldr (fun B acc => B.edges ∪ acc) ∅) ⊆ D.edgeFinset := by
    have hfold_sub : ∀ (bs : List (ShadowBlock cnf)) e,
        e ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, e ∈ B.edges := by
      intro bs e
      induction bs with
      | nil => simp
      | cons B bs ih =>
          simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
          constructor
          · rintro (h | ⟨B', hB', he⟩); exact ⟨B, Or.inl rfl, h⟩; exact ⟨B', Or.inr hB', he⟩
          · rintro ⟨B', rfl | hB', he⟩; exact Or.inl he; exact Or.inr ⟨B', hB', he⟩
    intro x hx
    rw [hfold_sub] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    change x ∈ D.blocks.foldr (fun B acc => B.edges ∪ acc) ∅
    rw [hfold_sub]
    rcases List.mem_append.mp hB with hB1 | hB2
    · rw [List.mem_map] at hB1
      obtain ⟨i, _, rfl⟩ := hB1
      exact ⟨D.blocks[i], List.getElem_mem i.isLt, hxB⟩
    · rw [List.mem_map] at hB2
      obtain ⟨e, _, rfl⟩ := hB2
      rcases Finset.mem_union.mp (ShadowBlock.halfBlock_edges_sub _ _ _ _ _ _ _ _ hxB) with h1 | h2
      · exact ⟨D.blocks[f₁ e], List.getElem_mem (f₁ e).isLt, h1⟩
      · exact ⟨D.blocks[f₂ e], List.getElem_mem (f₂ e).isLt, h2⟩
  let D' : ShadowConfig cnf s OM :=
    { blocks := blocks₁ ++ blocks₂
      disjoint_q₁_q₂ := hblocks_disj_q
      disjoint_blocks := hblocks_pw
      in_matching := OM.sub_closed D.in_matching hedges_sub }
  refine ⟨D', hedges_sub, ?_, ?_⟩
  · have hlen : D'.blocks.length = M₁.card + U₂.card := by
      dsimp only [D', blocks₁, blocks₂]
      rw [List.length_append, List.length_map, List.length_map, Finset.length_toList,
        Finset.length_toList, Finset.card_attach]
    have hM₁_le : M₁.card ≤ 2 * U₁.card := hU₁_deg
    have hcard_U' : U₁.card + U₂.card = (cfgAllMonos cfg).card := by
      dsimp only [U₂]; rw [← Finset.card_sdiff_add_card_inter U U₁, Finset.inter_eq_right.mpr hU₁_sub]; ring
    have hU_mono := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
    omega
  · -- Prove `D'.implies cfg`
    intro a ha p hp
    have hD_idx_disj : ∀ (i j : Fin D.blocks.length) v,
        v ∈ (D.blocks[i]).vars → v ∈ (D.blocks[j]).vars → i = j := by
      intro i j v hi hj
      by_contra hne
      have hdisj : Disjoint (D.blocks[i]).vars (D.blocks[j]).vars := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact List.pairwise_iff_getElem.mp D.disjoint_blocks i.val j.val i.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp D.disjoint_blocks j.val i.val j.isLt i.isLt hgt).symm
      exact (Finset.disjoint_left.mp hdisj hi) hj
    -- Construct local patched assignment for each block index `bi : Fin D.blocks.length`
    have hblockAssign : ∀ bi : Fin D.blocks.length,
        ∃ b : Assignment n,
          (D.blocks[bi]).eval b = true ∧
          (bi ∈ M₁ → b = a) ∧
          (∀ e : {x // x ∈ U₂}, f₁ e = bi → ∀ v ∈ (D.blocks[bi]).halfVars (s₁Of e), b v = a v) ∧
          (∀ e : {x // x ∈ U₂}, f₂ e = bi → ∀ v ∈ (D.blocks[bi]).halfVars (s₂Of e), b v = a v) := by
      intro bi
      by_cases hM1 : bi ∈ M₁
      · have hB_in : D.blocks[bi] ∈ D'.blocks :=
          List.mem_append_left _ (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr hM1, rfl⟩)
        refine ⟨a, ha _ hB_in, fun _ => rfl, fun e he => ?_, fun e he => ?_⟩
        · exfalso; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (he ▸ hM1)
        · exfalso; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (he ▸ hM1)
      · by_cases hf1_ex : ∃ e : {x // x ∈ U₂}, f₁ e = bi
        · obtain ⟨e, he⟩ := hf1_ex
          have hBe_in : newBlock e ∈ D'.blocks :=
            List.mem_append_right _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
          have hhalf0 := (ShadowBlock.halfBlock_eval_imp _ _ _ _ _ _ _ _ a (ha _ hBe_in)).1
          have hblk_eq : D.blocks[f₁ e] = D.blocks[bi] :=
            congrArg (fun (k : Fin D.blocks.length) => D.blocks[k]) he
          have hhalf : (D.blocks[bi]).evalHalf (s₁Of e) a = true := hblk_eq ▸ hhalf0
          obtain ⟨entries, hvars_ent, heval_ent⟩ :=
            patch_dropped_half (D.blocks[bi]) (D.disjoint_q₁_q₂ _ (List.getElem_mem bi.isLt))
              (s₁Of e) a hhalf
          refine ⟨patchVars a entries, heval_ent, fun h => False.elim (hM1 h), fun e' he' v hv => ?_,
            fun e' he' => False.elim (hf_disj e e' (he.trans he'.symm))⟩
          rcases hf₁_inj (he'.trans he.symm) with rfl
          apply patchVars_eq_self_of_not_mem a entries
          intro kv hkv hveq
          have hdisj_sides := D.disjoint_q₁_q₂ (D.blocks[bi]) (List.getElem_mem bi.isLt)
          have h1 := hvars_ent kv hkv
          cases hside : s₁Of e' <;> rw [hside] at hv h1
          · exact (Finset.disjoint_left.mp hdisj_sides hv) (hveq ▸ h1)
          · exact (Finset.disjoint_right.mp hdisj_sides hv) (hveq ▸ h1)
        · by_cases hf2_ex : ∃ e : {x // x ∈ U₂}, f₂ e = bi
          · obtain ⟨e, he⟩ := hf2_ex
            have hBe_in : newBlock e ∈ D'.blocks :=
              List.mem_append_right _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
            have hhalf0 := (ShadowBlock.halfBlock_eval_imp _ _ _ _ _ _ _ _ a (ha _ hBe_in)).2.1
            have hblk_eq : D.blocks[f₂ e] = D.blocks[bi] :=
              congrArg (fun (k : Fin D.blocks.length) => D.blocks[k]) he
            have hhalf : (D.blocks[bi]).evalHalf (s₂Of e) a = true := hblk_eq ▸ hhalf0
            obtain ⟨entries, hvars_ent, heval_ent⟩ :=
              patch_dropped_half (D.blocks[bi]) (D.disjoint_q₁_q₂ _ (List.getElem_mem bi.isLt))
                (s₂Of e) a hhalf
            refine ⟨patchVars a entries, heval_ent, fun h => False.elim (hM1 h),
              fun e' he' => False.elim (hf1_ex ⟨e', he'⟩), fun e' he' v hv => ?_⟩
            rcases hf₂_inj (he'.trans he.symm) with rfl
            apply patchVars_eq_self_of_not_mem a entries
            intro kv hkv hveq
            have hdisj_sides := D.disjoint_q₁_q₂ (D.blocks[bi]) (List.getElem_mem bi.isLt)
            have h1 := hvars_ent kv hkv
            cases hside : s₂Of e' <;> rw [hside] at hv h1
            · exact (Finset.disjoint_left.mp hdisj_sides hv) (hveq ▸ h1)
            · exact (Finset.disjoint_right.mp hdisj_sides hv) (hveq ▸ h1)
          · obtain ⟨entries, _, _, heval_ent⟩ :=
              block_patch_entries_spec (D.blocks[bi]) (D.disjoint_q₁_q₂ _ (List.getElem_mem bi.isLt))
            exact ⟨patchVars a entries, heval_ent a, fun h => False.elim (hM1 h),
              fun e he => False.elim (hf1_ex ⟨e, he⟩), fun e he => False.elim (hf2_ex ⟨e, he⟩)⟩
    let blkA (bi : Fin D.blocks.length) : Assignment n := Classical.choose (hblockAssign bi)
    have hblkA_spec (bi : Fin D.blocks.length) := Classical.choose_spec (hblockAssign bi)
    let β : Assignment n := fun v =>
      if hv : ∃ bi : Fin D.blocks.length, v ∈ (D.blocks[bi]).vars then
        blkA (Classical.choose hv) v
      else a v
    have hβ_blk : ∀ bi : Fin D.blocks.length, ∀ v ∈ (D.blocks[bi]).vars, β v = blkA bi v := by
      intro bi v hv
      have hex : ∃ bj : Fin D.blocks.length, v ∈ (D.blocks[bj]).vars := ⟨bi, hv⟩
      dsimp only [β]
      simp only [hex, ↓reduceDIte]
      exact congrArg (fun j => blkA j v) (hD_idx_disj (Classical.choose hex) bi v
        (Classical.choose_spec hex) hv)
    have hβ_sat_D : D.satisfies β := by
      intro B hB
      rw [List.mem_iff_getElem] at hB
      obtain ⟨idx, hlt, rfl⟩ := hB
      have hcongr := block_eval_congr (D.blocks[idx]) (hβ_blk ⟨idx, hlt⟩)
      rw [hcongr]
      exact (hblkA_spec ⟨idx, hlt⟩).1
    have hβ_p := himp β hβ_sat_D p hp
    rw [eval_sparsePolyToMvPoly_eq_sum] at hβ_p ⊢
    rw [← hβ_p]
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
    by_cases heU₁ : e ∈ U₁
    · apply eval_monomial_eq_of_agree_on_baseVars
      intro v hv_mono
      by_cases hex : ∃ bi : Fin D.blocks.length, v ∈ (D.blocks[bi]).vars
      · obtain ⟨bi, hvbi⟩ := hex
        have hbi_M₁ : bi ∈ M₁ :=
          Finset.mem_biUnion.mpr ⟨e, heU₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_mono, hvbi⟩⟩
        have hb : blkA bi = a := (hblkA_spec bi).2.1 hbi_M₁
        rw [hβ_blk bi v hvbi, hb]
      · dsimp only [β]
        exact (dite_eq_right_iff.mpr (fun h => False.elim (hex h))).symm
    · have heU₂ : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨heU, heU₁⟩
      let eSub : {x // x ∈ U₂} := ⟨e, heU₂⟩
      have hBe_in : newBlock eSub ∈ D'.blocks :=
        List.mem_append_right _ (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      have hml := (ShadowBlock.halfBlock_eval_imp _ _ _ _ _ _ _ _ a (ha _ hBe_in)).2.2
      rcases hml with hm1 | hm2
      · have hzero_a : pcrBoolAssign F a (w₁Of eSub).1 = 0 := pcrBoolAssign_eq_zero_of_litForTwinVar hm1
        have hv_mem : twinVarBase (w₁Of eSub).1 ∈ (D.blocks[f₁ eSub]).halfVars (s₁Of eSub) := by
          have hv0 := hs₁_mem eSub
          rw [litForTwinVar_var] at hv0
          exact hv0
        have hv_blk : twinVarBase (w₁Of eSub).1 ∈ (D.blocks[f₁ eSub]).vars := (w₁Of eSub).2.2
        have hagree_w : β (twinVarBase (w₁Of eSub).1) = a (twinVarBase (w₁Of eSub).1) := by
          rw [hβ_blk (f₁ eSub) _ hv_blk]
          exact (hblkA_spec (f₁ eSub)).2.2.1 eSub rfl _ hv_mem
        have hm1_β : (litForTwinVar (w₁Of eSub).1).eval β = true := by
          dsimp only [Lit.eval] at hm1 ⊢
          rw [litForTwinVar_var] at hm1 ⊢
          rw [hagree_w]
          exact hm1
        have hzero_β : pcrBoolAssign F β (w₁Of eSub).1 = 0 := pcrBoolAssign_eq_zero_of_litForTwinVar hm1_β
        rw [eval_monomial_zero_of_mem_support e a (w₁Of eSub).2.1 hzero_a,
          eval_monomial_zero_of_mem_support e β (w₁Of eSub).2.1 hzero_β]
      · have hzero_a : pcrBoolAssign F a (w₂Of eSub).1 = 0 := pcrBoolAssign_eq_zero_of_litForTwinVar hm2
        have hv_mem : twinVarBase (w₂Of eSub).1 ∈ (D.blocks[f₂ eSub]).halfVars (s₂Of eSub) := by
          have hv0 := hs₂_mem eSub
          rw [litForTwinVar_var] at hv0
          exact hv0
        have hv_blk : twinVarBase (w₂Of eSub).1 ∈ (D.blocks[f₂ eSub]).vars := (w₂Of eSub).2.2
        have hagree_w : β (twinVarBase (w₂Of eSub).1) = a (twinVarBase (w₂Of eSub).1) := by
          rw [hβ_blk (f₂ eSub) _ hv_blk]
          exact (hblkA_spec (f₂ eSub)).2.2.2 eSub rfl _ hv_mem
        have hm2_β : (litForTwinVar (w₂Of eSub).1).eval β = true := by
          dsimp only [Lit.eval] at hm2 ⊢
          rw [litForTwinVar_var] at hm2 ⊢
          rw [hagree_w]
          exact hm2
        have hzero_β : pcrBoolAssign F β (w₂Of eSub).1 = 0 := pcrBoolAssign_eq_zero_of_litForTwinVar hm2_β
        rw [eval_monomial_zero_of_mem_support e a (w₂Of eSub).2.1 hzero_a,
          eval_monomial_zero_of_mem_support e β (w₂Of eSub).2.1 hzero_β]

/-- Any `PCRSpaceProof F cnf` over `[Field F]` has `1 ≤ pcrMonomialSpace π`. -/
theorem one_le_pcrMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) :
    1 ≤ pcrMonomialSpace π := by
  obtain ⟨p, hpMem, hpOne⟩ := π.derives_one
  have hne : sparsePolyToMvPoly p ≠ 0 := by
    rw [hpOne]; exact one_ne_zero
  have hsup : (pcrPolyMonomials p).Nonempty := MvPolynomial.support_nonempty.mpr hne
  have hcard : 1 ≤ (pcrPolyMonomials p).card := Finset.card_pos.mpr hsup
  have hcfg : 1 ≤ cfgPCRMonomialSpace (pcrSpaceRun [] π.steps) := by
    dsimp only [cfgPCRMonomialSpace]
    exact le_trans hcard (List.le_sum_of_mem (List.mem_map.mpr ⟨p, hpMem, rfl⟩))
  have hmem : pcrSpaceRun [] π.steps ∈ pcrSpaceTrace [] π.steps := by
    clear hcard hcfg hsup hne hpOne hpMem
    suffices h : ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)),
        pcrSpaceRun cfg ss ∈ pcrSpaceTrace cfg ss from h [] π.steps
    intro cfg ss
    induction ss generalizing cfg with
    | nil => exact List.mem_cons_self
    | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))
  exact le_trans hcfg (cfgPCRMonomialSpace_le_pcrMonomialSpace π hmem)

/-- Helper: extend an online matching twice on clause `ci` (`deg < 2`) to build a fresh `2`-literal
subclause disjoint from `L.image Prod.snd`. -/
private theorem onlineMatching_pick_two_lits {n : Nat} {cnf : CNF n} {s : Nat}
    (OM : OnlineMatching cnf s 2) {L : Finset (Fin cnf.length × Fin n)} (hL : OM.mem L)
    (hcard : L.card + 2 ≤ s) (ci : Fin cnf.length)
    (hdeg0 : (L.filter (fun e => e.1 = ci)).card = 0) :
    ∃ l₁ l₂ : Lit n, l₁ ∈ cnf[ci] ∧ l₂ ∈ cnf[ci] ∧ l₁.var ≠ l₂.var ∧
      (∀ e ∈ L, e.2 ≠ l₁.var) ∧ (∀ e ∈ L, e.2 ≠ l₂.var) ∧
      OM.mem (insert (ci, l₂.var) (insert (ci, l₁.var) L)) ∧
      (insert (ci, l₂.var) (insert (ci, l₁.var) L)).card = L.card + 2 := by
  obtain ⟨v₁, hv₁_mem, hv₁_fresh, hL₁⟩ := OM.extend hL (by omega) ci (by omega)
  have hnin₁ : (ci, v₁) ∉ L := fun h => hv₁_fresh (ci, v₁) h rfl
  let L₁ := insert (ci, v₁) L
  have hL₁_card : L₁.card = L.card + 1 := Finset.card_insert_of_notMem hnin₁
  have hdeg₁ : (L₁.filter (fun e => e.1 = ci)).card = 1 := by
    rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
      Finset.card_insert_of_notMem (fun h => hnin₁ (Finset.mem_filter.mp h).1), hdeg0]
  obtain ⟨v₂, hv₂_mem, hv₂_fresh, hL₂⟩ := OM.extend hL₁ (hL₁_card ▸ by omega) ci (hdeg₁ ▸ by decide)
  have hv₁₂ : v₁ ≠ v₂ := fun heq => hv₂_fresh (ci, v₁) (Finset.mem_insert_self _ _) heq
  have hv₂_L : ∀ e ∈ L, e.2 ≠ v₂ := fun e he => hv₂_fresh e (Finset.mem_insert_of_mem he)
  have hnin₂ : (ci, v₂) ∉ L₁ := fun h => hv₂_fresh (ci, v₂) h rfl
  obtain ⟨l₁, hl₁_mem, rfl⟩ := (mem_clauseVarFinset_iff).mp hv₁_mem
  obtain ⟨l₂, hl₂_mem, rfl⟩ := (mem_clauseVarFinset_iff).mp hv₂_mem
  refine ⟨l₁, l₂, hl₁_mem, hl₂_mem, hv₁₂, hv₁_fresh, hv₂_L, hL₂, ?_⟩
  rw [Finset.card_insert_of_notMem hnin₂, hL₁_card]

/-- **Online-Matching → Linear `PCR` Monomial-Space Lower Bound (`FLMNV25 Theorem 3.2` / `ABRW02`):**
If the clause-variable incidence graph of `cnf` admits an `(s, 2)`-online matching, then over EVERY
field `[Field F]`, every `PCRSpaceProof F cnf` requires `s / 8 < pcrMonomialSpace π`. -/
theorem pcr_online_matching_monomial_space_lb {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {s : Nat} (OM : OnlineMatching cnf s 2) (π : PCRSpaceProof F cnf) :
    s / 8 < pcrMonomialSpace π := by
  classical
  have hunsat : cnf.Unsatisfiable := pcrSpace_sound π
  by_contra hle
  have hs_le : pcrMonomialSpace π ≤ s / 8 := Nat.le_of_not_lt hle
  have h8 : 8 * pcrMonomialSpace π ≤ s := by omega
  have hge1 : 1 ≤ pcrMonomialSpace π := one_le_pcrMonomialSpace π
  have hstep_inv : ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n))
      (D : ShadowConfig cnf s OM),
      pcrSpaceValid cnf cfg ss →
      (∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π) →
      D.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg →
      D.implies cfg →
      ∃ D' : ShadowConfig cnf s OM,
        D'.implies (pcrSpaceRun cfg ss) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil =>
        intro D _ _ _ himp
        exact ⟨D, himp⟩
    | cons st rest ih =>
        intro D hvalid htrace hDlen hDimp
        rw [pcrSpaceValid] at hvalid
        have hcfg_le : cfgPCRMonomialSpace cfg ≤ pcrMonomialSpace π :=
          htrace cfg List.mem_cons_self
        have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ pcrMonomialSpace π := by
          apply htrace
          apply List.mem_cons_of_mem
          clear htrace hvalid hDlen hDimp ih
          cases rest <;> simp [pcrSpaceTrace]
        have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest,
            cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
          fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        have step_append_preserve : ∀ (pNew : SparsePoly F (2 * n)),
            st.next cfg = cfg ++ [pNew] →
            (∀ a, D.satisfies a → SparsePoly.evalHom (RingHom.id F) pNew (pcrBoolAssign F a) = 0) →
            ∃ D' : ShadowConfig cnf s OM, D'.implies (pcrSpaceRun (st.next cfg) rest) := by
          intro pNew hnext_eq hpNew
          rw [hnext_eq]
          rw [hnext_eq] at hvalid htrace_rest
          apply ih (cfg ++ [pNew]) D hvalid.2 htrace_rest
          · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [pNew]) := by
              simp [cfgPCRMonomialSpace, List.map_append]
            exact le_trans hDlen (Nat.mul_le_mul_left 2 hmon)
          · intro a ha q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hDimp a ha q h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpNew a ha
        cases st with
        | zeroStep =>
            apply step_append_preserve [] rfl
            intro _ _
            rfl
        | boolStep v p =>
            apply step_append_preserve p rfl
            intro a _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_sq_sub a v
        | twinStep v p =>
            apply step_append_preserve p rfl
            intro a _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_twin a v
        | linCombStep c₁ c₂ i j p =>
            apply step_append_preserve p rfl
            intro a ha
            obtain ⟨hi, hj, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
            rw [hDimp a ha _ (List.getElem_mem hi), hDimp a ha _ (List.getElem_mem hj),
              mul_zero, mul_zero, add_zero]
        | mulVarStep v i p =>
            apply step_append_preserve p rfl
            intro a ha
            obtain ⟨hi, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
            rw [hDimp a ha _ (List.getElem_mem hi), mul_zero]
        | erase keep =>
            have himp_next : D.implies (keep.map fun i => cfg.getD i []) := by
              intro a ha p hp
              exact hDimp a ha p (mem_map_getD_of_lt hvalid.1.2 hp)
            obtain ⟨D', _, hD'len, hD'imp⟩ := shadow_locality_lemma D _ himp_next
            exact ih _ D' hvalid.2 htrace_rest hD'len hD'imp
        | axiomClause c p =>
            obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
            obtain ⟨D₀, _, hD₀len, hD₀imp⟩ := shadow_locality_lemma D cfg hDimp
            change cfgPCRMonomialSpace (cfg ++ [p]) ≤ pcrMonomialSpace π at hnext_le
            by_cases hsat_c : ∀ a : Assignment n, D₀.satisfies a → c.eval a = true
            · refine ih (cfg ++ [p]) D₀ hvalid.2 htrace_rest ?_ ?_
              · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [p]) := by
                  simp [cfgPCRMonomialSpace, List.map_append]
                exact le_trans hD₀len (Nat.mul_le_mul_left 2 hmon)
              · intro a ha q hq
                rcases List.mem_append.mp hq with h1 | h2
                · exact hD₀imp a ha q h1
                · rw [List.mem_singleton] at h2; subst h2
                  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                    eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hsat_c a ha]
                  rfl
            · push Not at hsat_c
              obtain ⟨a₀, ha₀_sat, ha₀_false⟩ := hsat_c
              have hc_false : c.eval a₀ = false := Bool.eq_false_iff.mpr ha₀_false
              have hp_card : (pcrPolyMonomials p).card = 1 := card_pcrPolyMonomials_axiomClause c hp_eq
              have hcfg_add : cfgPCRMonomialSpace cfg + 1 ≤ cfgPCRMonomialSpace (cfg ++ [p]) := by
                simp only [cfgPCRMonomialSpace, List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton]
                omega
              have hcfg_lt : cfgPCRMonomialSpace cfg + 1 ≤ pcrMonomialSpace π :=
                le_trans hcfg_add hnext_le
              have hD₀_edge_eq : D₀.edgeFinset.card = 4 * D₀.blocks.length := D₀.card_edgeFinset
              have hL₀_card : D₀.edgeFinset.card + 8 ≤ s := by omega
              have hL₀_fit : D₀.edgeFinset.card + 2 ≤ s := by omega
              obtain ⟨ci₁_idx, hci₁_lt, hci₁_eq⟩ := List.mem_iff_getElem.mp hc_mem
              let ci₁ : Fin cnf.length := ⟨ci₁_idx, hci₁_lt⟩
              -- No edge of `D₀` can be incident to `ci₁` since `D₀.satisfies a₀` and `c.eval a₀ = false`
              have hci₁_deg0 : (D₀.edgeFinset.filter (fun e => e.1 = ci₁)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro ⟨ci', v⟩ he hcieq
                dsimp only at hcieq
                subst hcieq
                have hex_B : ∃ B ∈ D₀.blocks, (ci₁, v) ∈ B.edges := by
                  have hfold : ∀ (bs : List (ShadowBlock cnf)) e,
                      e ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, e ∈ B.edges := by
                    intro bs e
                    induction bs with
                    | nil => simp
                    | cons B bs ihb =>
                        simp only [List.foldr_cons, Finset.mem_union, ihb, List.mem_cons]
                        constructor
                        · rintro (h | ⟨B', hB', he'⟩); exact ⟨B, Or.inl rfl, h⟩; exact ⟨B', Or.inr hB', he'⟩
                        · rintro ⟨B', rfl | hB', he'⟩; exact Or.inl he'; exact Or.inr ⟨B', hB', he'⟩
                  exact (hfold D₀.blocks (ci₁, v)).mp he
                obtain ⟨B, hB, heB⟩ := hex_B
                have hB_sat := ha₀_sat B hB
                simp only [ShadowBlock.edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at heB
                rcases heB with ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩
                · have hq1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).1
                  simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil,
                    Bool.or_false, Bool.or_eq_true] at hq1
                  have hc_eq : c = cnf[B.ci₁] := by
                    rw [← hci₁_eq]
                    exact congrArg (fun (k : Fin cnf.length) => cnf[k]) hci_eq
                  rcases hq1 with h1 | h2
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₁_l₁_mem, h1⟩)
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₁_l₂_mem, h2⟩)
                · have hq1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).1
                  simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil,
                    Bool.or_false, Bool.or_eq_true] at hq1
                  have hc_eq : c = cnf[B.ci₁] := by
                    rw [← hci₁_eq]
                    exact congrArg (fun (k : Fin cnf.length) => cnf[k]) hci_eq
                  rcases hq1 with h1 | h2
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₁_l₁_mem, h1⟩)
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₁_l₂_mem, h2⟩)
                · have hq2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).2
                  simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil,
                    Bool.or_false, Bool.or_eq_true] at hq2
                  have hc_eq : c = cnf[B.ci₂] := by
                    rw [← hci₁_eq]
                    exact congrArg (fun (k : Fin cnf.length) => cnf[k]) hci_eq
                  rcases hq2 with h1 | h2
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₂_l₁_mem, h1⟩)
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₂_l₂_mem, h2⟩)
                · have hq2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).2
                  simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil,
                    Bool.or_false, Bool.or_eq_true] at hq2
                  have hc_eq : c = cnf[B.ci₂] := by
                    rw [← hci₁_eq]
                    exact congrArg (fun (k : Fin cnf.length) => cnf[k]) hci_eq
                  rcases hq2 with h1 | h2
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₂_l₁_mem, h1⟩)
                  · exact Bool.false_ne_true (hc_false ▸ (Clause.eval_eq_true_iff c a₀).mpr
                      ⟨_, hc_eq ▸ B.q₂_l₂_mem, h2⟩)
              obtain ⟨l₁, l₁', hl₁, hl₁', hne₁, hfr₁, hfr₁', hL₁, hL₁_card⟩ :=
                onlineMatching_pick_two_lits OM D₀.in_matching hL₀_fit ci₁ hci₁_deg0
              let L₁ := insert (ci₁, l₁'.var) (insert (ci₁, l₁.var) D₀.edgeFinset)
              -- Extend `a₀` on `{l₁.var, l₁'.var}` so `D₀` AND `l₁ ∨ l₁'` (hence `c`) hold
              let a₁ : Assignment n := patchVars a₀ [(l₁.var, l₁.sign)]
              have ha₁_D₀ : D₀.satisfies a₁ := by
                intro B hB
                have hagree : ∀ v ∈ B.vars, a₁ v = a₀ v := by
                  intro v hv
                  apply patchVars_eq_self_of_not_mem
                  intro kv hkv heq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
                  subst hkv
                  have hv_edge : ∃ ci', (ci', v) ∈ D₀.edgeFinset := by
                    have hsearch : ∀ (bs : List (ShadowBlock cnf)) (Bx : ShadowBlock cnf),
                        Bx ∈ bs → ∀ w ∈ Bx.vars,
                        ∃ ci', (ci', w) ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ := by
                      intro bs Bx hBx' w hw
                      induction bs with
                      | nil => cases hBx'
                      | cons B0 bs0 ih0 =>
                          rcases List.mem_cons.mp hBx' with hBxeq | htail
                          · rw [hBxeq] at hw
                            simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton] at hw
                            rcases hw with rfl | rfl | rfl | rfl
                            · exact ⟨B0.ci₁, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                            · exact ⟨B0.ci₁, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                            · exact ⟨B0.ci₂, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                            · exact ⟨B0.ci₂, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                          · obtain ⟨ci', hci'⟩ := ih0 htail
                            exact ⟨ci', Finset.mem_union_right _ hci'⟩
                    exact hsearch D₀.blocks B hB v hv
                  obtain ⟨ci', hci'⟩ := hv_edge
                  exact hfr₁ (ci', v) hci' heq.symm
                rw [block_eval_congr B hagree]
                exact ha₀_sat B hB
              have ha₁_l₁ : l₁.eval a₁ = true := by
                dsimp only [Lit.eval, a₁]
                rw [patchVars_head]
                simp
              have ha₁_c : cnf[ci₁].eval a₁ = true :=
                (Clause.eval_eq_true_iff _ a₁).mpr ⟨l₁, (by simpa [ci₁, hci₁_eq] using hl₁), ha₁_l₁⟩
              have hcnf_false : cnf.eval a₁ = false := hunsat a₁
              have hex_c₂ : ∃ ci₂ : Fin cnf.length, cnf[ci₂].eval a₁ = false := by
                by_contra hall
                push Not at hall
                have hsat_all : cnf.eval a₁ = true := by
                  rw [CNF.eval_eq_true_iff]
                  intro c' hc'
                  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc'
                  exact Bool.eq_true_of_not_eq_false (hall ⟨idx, hlt⟩)
                exact Bool.false_ne_true (hcnf_false.symm.trans hsat_all)
              obtain ⟨ci₂, hci₂_false⟩ := hex_c₂
              have hci₂_deg0 : (L₁.filter (fun e => e.1 = ci₂)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro ⟨ci', v⟩ he hcieq
                dsimp only at hcieq
                subst hcieq
                simp only [L₁, Finset.mem_insert, Prod.mk.injEq] at he
                rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | he₀
                · exact Bool.false_ne_true (hci₂_false.symm.trans ha₁_c)
                · exact Bool.false_ne_true (hci₂_false.symm.trans ha₁_c)
                · have hex_B : ∃ B ∈ D₀.blocks, (ci', v) ∈ B.edges := by
                    have hfold : ∀ (bs : List (ShadowBlock cnf)) e,
                        e ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, e ∈ B.edges := by
                      intro bs e
                      induction bs with
                      | nil => simp
                      | cons B bs ihb =>
                          simp only [List.foldr_cons, Finset.mem_union, ihb, List.mem_cons]
                          constructor
                          · rintro (h | ⟨B', hB', he'⟩); exact ⟨B, Or.inl rfl, h⟩; exact ⟨B', Or.inr hB', he'⟩
                          · rintro ⟨B', rfl | hB', he'⟩; exact Or.inl he'; exact Or.inr ⟨B', hB', he'⟩
                    exact (hfold D₀.blocks (ci', v)).mp he₀
                  obtain ⟨B, hB, heB⟩ := hex_B
                  have hB_sat := ha₁_D₀ B hB
                  simp only [ShadowBlock.edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at heB
                  rcases heB with ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩ | ⟨hci_eq, _⟩
                  · have hq1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).1
                    simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil,
                      Bool.or_false, Bool.or_eq_true] at hq1
                    rcases hq1 with h1 | h2
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₁_l₁, (hci_eq ▸ B.q₁_l₁_mem), h1⟩))
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₁_l₂, (hci_eq ▸ B.q₁_l₂_mem), h2⟩))
                  · have hq1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).1
                    simp only [ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil,
                      Bool.or_false, Bool.or_eq_true] at hq1
                    rcases hq1 with h1 | h2
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₁_l₁, (hci_eq ▸ B.q₁_l₁_mem), h1⟩))
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₁_l₂, (hci_eq ▸ B.q₁_l₂_mem), h2⟩))
                  · have hq2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).2
                    simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil,
                      Bool.or_false, Bool.or_eq_true] at hq2
                    rcases hq2 with h1 | h2
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₂_l₁, (hci_eq ▸ B.q₂_l₁_mem), h1⟩))
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₂_l₂, (hci_eq ▸ B.q₂_l₂_mem), h2⟩))
                  · have hq2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hB_sat).1).2
                    simp only [ShadowBlock.q₂, Clause.eval, List.any_cons, List.any_nil,
                      Bool.or_false, Bool.or_eq_true] at hq2
                    rcases hq2 with h1 | h2
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₂_l₁, (hci_eq ▸ B.q₂_l₁_mem), h1⟩))
                    · exact Bool.false_ne_true (hci₂_false.symm.trans ((Clause.eval_eq_true_iff _ a₁).mpr
                        ⟨B.q₂_l₂, (hci_eq ▸ B.q₂_l₂_mem), h2⟩))
              have hL₁_fit : L₁.card + 2 ≤ s := by
                have hL₁c : L₁.card = D₀.edgeFinset.card + 2 := hL₁_card
                omega
              obtain ⟨l₂, l₂', hl₂, hl₂', hne₂, hfr₂, hfr₂', hL₂, _⟩ :=
                onlineMatching_pick_two_lits OM hL₁ hL₁_fit ci₂ hci₂_deg0
              let B_new : ShadowBlock cnf :=
                { ci₁ := ci₁, q₁_l₁ := l₁, q₁_l₂ := l₁'
                  q₁_l₁_mem := by simpa [ci₁, hci₁_eq] using hl₁
                  q₁_l₂_mem := by simpa [ci₁, hci₁_eq] using hl₁'
                  q₁_disj := hne₁
                  ci₂ := ci₂, q₂_l₁ := l₂, q₂_l₂ := l₂'
                  q₂_l₁_mem := hl₂, q₂_l₂_mem := hl₂', q₂_disj := hne₂
                  m_l₁ := l₁, m_l₂ := l₂, m_var₁ := Or.inl rfl, m_var₂ := Or.inl rfl }
              have hB_new_disj_q : Disjoint B_new.q₁Vars B_new.q₂Vars := by
                rw [Finset.disjoint_left]
                intro v hv1 hv2
                simp only [B_new, ShadowBlock.q₁Vars, Finset.mem_insert, Finset.mem_singleton] at hv1
                simp only [B_new, ShadowBlock.q₂Vars, Finset.mem_insert, Finset.mem_singleton] at hv2
                rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
                · exact hfr₂ (ci₁, l₁.var) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h2
                · exact hfr₂' (ci₁, l₁.var) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h2
                · exact hfr₂ (ci₁, l₁'.var) (Finset.mem_insert_self _ _) h2
                · exact hfr₂' (ci₁, l₁'.var) (Finset.mem_insert_self _ _) h2
              have hdisj_D₀_new : ∀ B ∈ D₀.blocks, Disjoint B.vars B_new.vars := by
                intro B hB
                rw [Finset.disjoint_left]
                intro v hvB hvNew
                have hv_edge : ∃ ci', (ci', v) ∈ D₀.edgeFinset := by
                  clear hL₂ hB_new_disj_q
                  change ∃ ci', (ci', v) ∈ D₀.blocks.foldr (fun B acc => B.edges ∪ acc) ∅
                  suffices h : ∀ (bs : List (ShadowBlock cnf)), B ∈ bs →
                      ∃ ci', (ci', v) ∈ bs.foldr (fun (B' : ShadowBlock cnf) acc => B'.edges ∪ acc) ∅ from
                    h D₀.blocks hB
                  intro bs hB'
                  induction bs with
                  | nil => cases hB'
                  | cons B0 bs0 ih0 =>
                      rcases List.mem_cons.mp hB' with hBeq | htail
                      · rw [hBeq] at hvB
                        simp only [ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton] at hvB
                        rcases hvB with rfl | rfl | rfl | rfl
                        · exact ⟨B0.ci₁, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                        · exact ⟨B0.ci₁, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                        · exact ⟨B0.ci₂, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                        · exact ⟨B0.ci₂, Finset.mem_union_left _ (by simp [ShadowBlock.edges])⟩
                      · obtain ⟨ci', hci'⟩ := ih0 htail
                        exact ⟨ci', Finset.mem_union_right _ hci'⟩
                obtain ⟨ci', hci'⟩ := hv_edge
                simp only [B_new, ShadowBlock.vars, Finset.mem_insert, Finset.mem_singleton] at hvNew
                rcases hvNew with rfl | rfl | rfl | rfl
                · exact hfr₁ (ci', l₁.var) hci' rfl
                · exact hfr₁' (ci', l₁'.var) hci' rfl
                · exact hfr₂ (ci', l₂.var) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hci')) rfl
                · exact hfr₂' (ci', l₂'.var) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hci')) rfl
              have h_fold_eq : (D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅ =
                  insert (ci₂, l₂'.var) (insert (ci₂, l₂.var) L₁) := by
                have happend : ∀ (bs : List (ShadowBlock cnf)),
                    (bs ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅ =
                      bs.foldr (fun B acc => B.edges ∪ acc) ∅ ∪ B_new.edges := by
                  intro bs
                  induction bs with
                  | nil => simp
                  | cons B0 bs0 ih0 => simp [ih0, Finset.union_assoc]
                rw [happend D₀.blocks]
                ext e
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, B_new,
                  ShadowBlock.edges, L₁]
                tauto
              let D₁ : ShadowConfig cnf s OM :=
                { blocks := D₀.blocks ++ [B_new]
                  disjoint_q₁_q₂ := fun B hB => by
                    rcases List.mem_append.mp hB with h1 | h2
                    · exact D₀.disjoint_q₁_q₂ B h1
                    · rw [List.mem_singleton] at h2; subst h2; exact hB_new_disj_q
                  disjoint_blocks := by
                    rw [List.pairwise_append]
                    exact ⟨D₀.disjoint_blocks, List.pairwise_singleton _ _, fun B hB B' hB' => by
                      rw [List.mem_singleton] at hB'; subst hB'; exact hdisj_D₀_new B hB⟩
                  in_matching := h_fold_eq ▸ hL₂ }
              refine ih (cfg ++ [p]) D₁ hvalid.2 htrace_rest ?_ ?_
              · dsimp only [cfgPCRMonomialSpace] at hD₀len ⊢
                simp only [D₁, List.length_append, List.length_singleton,
                  List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
                rw [hp_card]
                omega
              · intro a ha q hq
                rcases List.mem_append.mp hq with h1 | h2
                · exact hD₀imp a (fun B hB => ha B (List.mem_append_left _ hB)) q h1
                · rw [List.mem_singleton] at h2; subst h2
                  have ha_Bnew : B_new.eval a = true := ha B_new (List.mem_append_right _ List.mem_cons_self)
                  have hq1_true : B_new.q₁.eval a = true :=
                    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha_Bnew).1).1
                  have hc_true : c.eval a = true := by
                    rw [Clause.eval_eq_true_iff]
                    simp only [B_new, ShadowBlock.q₁, Clause.eval, List.any_cons, List.any_nil,
                      Bool.or_false, Bool.or_eq_true] at hq1_true
                    rcases hq1_true with h | h
                    · exact ⟨l₁, (by simpa [ci₁, hci₁_eq] using hl₁), h⟩
                    · exact ⟨l₁', (by simpa [ci₁, hci₁_eq] using hl₁'), h⟩
                  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                    eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hc_true]
                  rfl
  let D_init : ShadowConfig cnf s OM :=
    { blocks := []
      disjoint_q₁_q₂ := fun _ h => by cases h
      disjoint_blocks := List.Pairwise.nil
      in_matching := OM.empty_mem }
  have htrace_all : ∀ m ∈ pcrSpaceTrace [] π.steps, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
    fun m hm => cfgPCRMonomialSpace_le_pcrMonomialSpace π hm
  obtain ⟨D_end, hD_end_imp⟩ :=
    hstep_inv [] π.steps D_init π.valid htrace_all (by simp [D_init]) (fun _ _ _ h => by cases h)
  obtain ⟨a_end, ha_end⟩ := D_end.satisfiable
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hD_end_imp a_end ha_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
  exact one_ne_zero hev

/-- **Bipartite Expander → Linear `PCR` Monomial-Space Lower Bound (`FLMNV25 Corollary 3.4`):**
Every `(2 * s, 2 + delta)`-bipartite expander (`1 ≤ delta`) requires `(delta * s) / 8 < pcrMonomialSpace π`
over EVERY field `[Field F]`. -/
theorem pcr_bipartite_expander_monomial_space_lb {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {s delta : Nat} (hdelta : 1 ≤ delta)
    (hexp : IsBipartiteExpander cnf (2 * s) (2 + delta)) (π : PCRSpaceProof F cnf) :
    (delta * s) / 8 < pcrMonomialSpace π := by
  obtain ⟨OM⟩ := bipartite_expander_has_online_matching cnf s 2 delta (by decide) hdelta hexp
  exact pcr_online_matching_monomial_space_lb OM π


/-! ## Section 3: Pigeonhole Principle Linear `PCR` Monomial-Space LB (`ABRW02 Thm 4.3 / BG15 Thm 4.2`) -/

/-- Inverse of `phpVar`: `decodePhpVar n (phpVar n i j) = (i, j)`. -/
@[simp] theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ m =>
      dsimp only [decodePhpVar, phpVar]
      have hdiv : (i.val * (m + 1) + j.val) / (m + 1) = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos m),
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * (m + 1) + j.val) % (m + 1) = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      ext <;> simp [hdiv, hmod]

/-- Every clause in `phpCNF n` is either a totality clause or a distinct-pigeon injectivity clause. -/
theorem mem_phpCNF_cases {n : Nat} {c : Clause ((n + 1) * n)} (hc : c ∈ phpCNF n) :
    (∃ i : Fin (n + 1), c = phpTotalityClause n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ ∃ j : Fin n, c = phpInjectivityClause n i₁ i₂ j) := by
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · rw [List.mem_map] at htot
    obtain ⟨i, _, rfl⟩ := htot
    exact Or.inl ⟨i, rfl⟩
  · rw [List.mem_flatMap] at hinj
    obtain ⟨i₁, _, hinj₂⟩ := hinj
    rw [List.mem_flatMap] at hinj₂
    obtain ⟨i₂, hi₂_mem, hinj_j⟩ := hinj₂
    rw [List.mem_filter] at hi₂_mem
    have hne : i₁ ≠ i₂ := by
      have hlt : i₁.val < i₂.val := of_decide_eq_true hi₂_mem.2
      exact fun heq => Nat.lt_irrefl i₁.val (heq ▸ hlt)
    rw [List.mem_map] at hinj_j
    obtain ⟨j, _, rfl⟩ := hinj_j
    exact Or.inr ⟨i₁, i₂, hne, j, rfl⟩

/-- Partial hole-to-pigeon map `hmap : Fin n → Option (Fin (n + 1))` compiled to a total
Boolean assignment on `(n + 1) * n` variables. -/
def phpHoleAssign {n : Nat} (hmap : Fin n → Option (Fin (n + 1))) : Assignment ((n + 1) * n) :=
  fun v => decide (hmap (decodePhpVar n v).2 = some (decodePhpVar n v).1)

/-- Evaluating `phpHoleAssign hmap` on `phpVar n i j`. -/
@[simp] theorem phpHoleAssign_phpVar {n : Nat} (hmap : Fin n → Option (Fin (n + 1)))
    (i : Fin (n + 1)) (j : Fin n) :
    phpHoleAssign hmap (phpVar n i j) = decide (hmap j = some i) := by
  dsimp only [phpHoleAssign]
  rw [decodePhpVar_phpVar]

/-- Every `phpInjectivityClause` automatically evaluates to `true` under `phpHoleAssign hmap`. -/
theorem eval_phpInjectivityClause_phpHoleAssign {n : Nat}
    (hmap : Fin n → Option (Fin (n + 1))) {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) (j : Fin n) :
    (phpInjectivityClause n i₁ i₂ j).eval (phpHoleAssign hmap) = true := by
  simp only [phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Lit.eval, phpHoleAssign_phpVar]
  cases h : hmap j with
  | none => simp
  | some p =>
      by_cases hp1 : p = i₁
      · subst hp1; simp [hne]
      · simp [hp1]

/-- `phpTotalityClause n i` holds under `phpHoleAssign hmap` whenever some hole `j` maps to `some i`. -/
theorem eval_phpTotalityClause_phpHoleAssign {n : Nat}
    (hmap : Fin n → Option (Fin (n + 1))) {i : Fin (n + 1)} {j : Fin n}
    (hj : hmap j = some i) :
    (phpTotalityClause n i).eval (phpHoleAssign hmap) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨phpVar n i j, true⟩, ?_, ?_⟩
  · dsimp only [phpTotalityClause]
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · simp [Lit.eval, phpHoleAssign_phpVar, hj]

/-- Hole index `j : Fin n` referenced by twin variable `w : Fin (2 * ((n + 1) * n))`. -/
def phpTwinHole {n : Nat} (w : Fin (2 * ((n + 1) * n))) : Fin n :=
  (decodePhpVar n (twinVarBase w)).2

/-- Pigeon index `i : Fin (n + 1)` referenced by twin variable `w`. -/
def phpTwinPigeon {n : Nat} (w : Fin (2 * ((n + 1) * n))) : Fin (n + 1) :=
  (decodePhpVar n (twinVarBase w)).1

/-- Set of hole assignments `O(w) ⊆ Fin (n + 1)` on hole `phpTwinHole w` forcing `w` to vanish. -/
def phpTwinVanish {n : Nat} (w : Fin (2 * ((n + 1) * n))) : Finset (Fin (n + 1)) :=
  if w.val < (n + 1) * n then Finset.univ.erase (phpTwinPigeon w)
  else {phpTwinPigeon w}

/-- For `1 ≤ n`, every twin variable has at least one pigeon choice in its hole that annihilates `w`. -/
theorem phpTwinVanish_nonempty {n : Nat} (hn : 1 ≤ n) (w : Fin (2 * ((n + 1) * n))) :
    (phpTwinVanish w).Nonempty := by
  dsimp only [phpTwinVanish]
  by_cases hw : w.val < (n + 1) * n
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hw))]
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hw h))]
    exact Finset.singleton_nonempty _

/-- When `hmap (phpTwinHole w) = some p` with `p ∈ phpTwinVanish w`, `w` evaluates to `0`. -/
theorem pcrBoolAssign_phpHoleAssign_zero {F : Type} [CommRing F] {n : Nat}
    {hmap : Fin n → Option (Fin (n + 1))} {w : Fin (2 * ((n + 1) * n))} {p : Fin (n + 1)}
    (hm : hmap (phpTwinHole w) = some p) (hp : p ∈ phpTwinVanish w) :
    pcrBoolAssign F (phpHoleAssign hmap) w = 0 := by
  dsimp only [phpTwinVanish] at hp
  dsimp only [pcrBoolAssign]
  by_cases hw : w.val < (n + 1) * n
  · simp only [hw, ↓reduceDIte]
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hw)), Finset.mem_erase] at hp
    have hbase : twinVarBase w = ⟨w.val, hw⟩ := by
      dsimp only [twinVarBase]; simp [hw]
    have hneq : p ≠ phpTwinPigeon w := hp.1
    have hfl : phpHoleAssign hmap ⟨w.val, hw⟩ = false := by
      dsimp only [phpHoleAssign]
      have hj : (decodePhpVar n ⟨w.val, hw⟩).2 = phpTwinHole w := by
        dsimp only [phpTwinHole]; rw [hbase]
      have hi : (decodePhpVar n ⟨w.val, hw⟩).1 = phpTwinPigeon w := by
        dsimp only [phpTwinPigeon]; rw [hbase]
      rw [hj, hi, hm]
      exact decide_eq_false (fun heq => hneq (Option.some.inj heq))
    rw [hfl]; simp
  · simp only [hw, ↓reduceDIte]
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hw h)), Finset.mem_singleton] at hp
    have hbase : twinVarBase w = ⟨w.val - (n + 1) * n, by omega⟩ := by
      dsimp only [twinVarBase]; simp [hw]
    have htr : phpHoleAssign hmap ⟨w.val - (n + 1) * n, by omega⟩ = true := by
      dsimp only [phpHoleAssign]
      have hj : (decodePhpVar n ⟨w.val - (n + 1) * n, by omega⟩).2 = phpTwinHole w := by
        dsimp only [phpTwinHole]; rw [hbase]
      have hi : (decodePhpVar n ⟨w.val - (n + 1) * n, by omega⟩).1 = phpTwinPigeon w := by
        dsimp only [phpTwinPigeon]; rw [hbase]
      rw [hj, hi, hm, hp]
      exact decide_eq_true rfl
    rw [htr]; simp

/-- Agreement of two hole maps on all holes mentioned by monomial `e` gives equal monomial values. -/
theorem eval_monomial_phpHoleAssign_eq_of_agree {F : Type} [CommRing F] {n : Nat}
    (e : Fin (2 * ((n + 1) * n)) →₀ Nat) {hmap₁ hmap₂ : Fin n → Option (Fin (n + 1))}
    (h : ∀ w ∈ e.support, hmap₁ (phpTwinHole w) = hmap₂ (phpTwinHole w)) :
    (Finsupp.prod e fun v k => (pcrBoolAssign F (phpHoleAssign hmap₁) v) ^ k) =
      (Finsupp.prod e fun v k => (pcrBoolAssign F (phpHoleAssign hmap₂) v) ^ k) := by
  classical
  dsimp only [Finsupp.prod]
  apply Finset.prod_congr rfl
  intro w hw
  have hag := h w hw
  dsimp only [phpTwinHole] at hag
  dsimp only [pcrBoolAssign, phpHoleAssign]
  by_cases hwn : w.val < (n + 1) * n
  · have hbase : twinVarBase w = ⟨w.val, hwn⟩ := by
      dsimp only [twinVarBase]; simp [hwn]
    rw [hbase] at hag
    simp only [hwn, ↓reduceDIte, hag]
    rfl
  · have hbase : twinVarBase w = ⟨w.val - (n + 1) * n, by omega⟩ := by
      dsimp only [twinVarBase]; simp [hwn]
    rw [hbase] at hag
    simp only [hwn, ↓reduceDIte, hag]
    rfl

/-- One `2`-merge block (`BG15 §3`) over two distinct holes `(j₁, j₂)` with nonempty vanishing sets `(O₁, O₂)`. -/
structure PHPBlock (n : Nat) where
  j₁ : Fin n
  j₂ : Fin n
  hne : j₁ ≠ j₂
  O₁ : Finset (Fin (n + 1))
  O₂ : Finset (Fin (n + 1))
  O₁_ne : O₁.Nonempty
  O₂_ne : O₂.Nonempty

/-- The pair of distinct holes `{B.j₁, B.j₂}` owned by `B`. -/
def PHPBlock.holes {n : Nat} (B : PHPBlock n) : Finset (Fin n) :=
  {B.j₁, B.j₂}

/-- Half-block hole selector (`false = j₁, true = j₂`). -/
private def PHPBlock.holeAt {n : Nat} (B : PHPBlock n) (side : Bool) : Fin n :=
  if side then B.j₂ else B.j₁

/-- Membership characterization for `B.holes`. -/
private theorem PHPBlock.mem_holes_iff {n : Nat} (B : PHPBlock n) (j : Fin n) :
    j ∈ B.holes ↔ j = B.j₁ ∨ j = B.j₂ := by
  simp [PHPBlock.holes]

/-- A `PHPBlock` is satisfied by `hmap` iff both holes assign pigeons `(p₁, p₂)` with `p₁ ∈ O₁ ∨ p₂ ∈ O₂`. -/
def PHPBlock.sat {n : Nat} (B : PHPBlock n) (hmap : Fin n → Option (Fin (n + 1))) : Prop :=
  ∃ p₁ p₂ : Fin (n + 1), hmap B.j₁ = some p₁ ∧ hmap B.j₂ = some p₂ ∧ (p₁ ∈ B.O₁ ∨ p₂ ∈ B.O₂)

/-- `2`-merge family on `Fin n` (`BG15 §3`): disjoint union of `PHPBlock`s over pairwise disjoint hole pairs. -/
structure PHP2Merge (n : Nat) where
  blocks : List (PHPBlock n)
  disjoint_blocks : blocks.Pairwise (fun B₁ B₂ => Disjoint B₁.holes B₂.holes)

/-- Union of all holes covered by `Z : PHP2Merge n`. -/
def PHP2Merge.holes {n : Nat} (Z : PHP2Merge n) : Finset (Fin n) :=
  Z.blocks.foldr (fun B acc => B.holes ∪ acc) ∅

/-- Total hole count of `Z` equals `2 * Z.blocks.length`. -/
theorem PHP2Merge.card_holes {n : Nat} (Z : PHP2Merge n) :
    Z.holes.card = 2 * Z.blocks.length := by
  classical
  have hrec : ∀ (bs : List (PHPBlock n)),
      bs.Pairwise (fun B₁ B₂ => Disjoint B₁.holes B₂.holes) →
      (bs.foldr (fun (B : PHPBlock n) acc => B.holes ∪ acc) ∅).card = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => intro _; simp
    | cons B bs ih =>
        intro hpw
        rw [List.pairwise_cons] at hpw
        have hdisj : Disjoint B.holes (bs.foldr (fun (B' : PHPBlock n) acc => B'.holes ∪ acc) ∅) := by
          rw [Finset.disjoint_left]
          intro j hjB hjTail
          have hex : ∃ B' ∈ bs, j ∈ B'.holes := by
            clear hpw ih hjB
            induction bs with
            | nil => simp at hjTail
            | cons B0 bs0 ih0 =>
                simp only [List.foldr_cons, Finset.mem_union] at hjTail
                rcases hjTail with h0 | htail
                · exact ⟨B0, List.mem_cons_self, h0⟩
                · obtain ⟨B', hB', hj'⟩ := ih0 htail
                  exact ⟨B', List.mem_cons_of_mem _ hB', hj'⟩
          obtain ⟨B', hB', hj'⟩ := hex
          exact (Finset.disjoint_left.mp (hpw.1 B' hB') hjB) hj'
        have hBcard : B.holes.card = 2 := by
          dsimp only [PHPBlock.holes]
          rw [Finset.card_pair B.hne]
        rw [List.foldr_cons, Finset.card_union_of_disjoint hdisj, hBcard, ih hpw.2, List.length_cons]
        omega
  exact hrec Z.blocks Z.disjoint_blocks

/-- Semantic satisfaction of a `PHP2Merge n` by a hole assignment `hmap`. -/
def PHP2Merge.satisfies {n : Nat} (Z : PHP2Merge n) (hmap : Fin n → Option (Fin (n + 1))) : Prop :=
  ∀ B ∈ Z.blocks, B.sat hmap

/-- Implication from `Z : PHP2Merge n` to a `PCR` configuration `cfg`. -/
def PHP2Merge.implies {F : Type} [CommRing F] {n : Nat} (Z : PHP2Merge n)
    (cfg : List (SparsePoly F (2 * ((n + 1) * n)))) : Prop :=
  ∀ hmap : Fin n → Option (Fin (n + 1)), Z.satisfies hmap →
    ∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F (phpHoleAssign hmap)) = 0

/-- Every `PHP2Merge n` is satisfiable (`BG15` consistency). -/
theorem PHP2Merge.satisfiable {n : Nat} (Z : PHP2Merge n) :
    ∃ hmap : Fin n → Option (Fin (n + 1)), Z.satisfies hmap := by
  classical
  have hdisj_idx : ∀ (i j : Fin Z.blocks.length) h,
      h ∈ (Z.blocks[i]).holes → h ∈ (Z.blocks[j]).holes → i = j := by
    intro i j h hi hj
    by_contra hne
    have hdisj : Disjoint (Z.blocks[i]).holes (Z.blocks[j]).holes := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp Z.disjoint_blocks i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp Z.disjoint_blocks j.val i.val j.isLt i.isLt hgt).symm
    exact (Finset.disjoint_left.mp hdisj hi) hj
  let hmap : Fin n → Option (Fin (n + 1)) := fun h =>
    if hex : ∃ bi : Fin Z.blocks.length, h ∈ (Z.blocks[bi]).holes then
      let B := Z.blocks[Classical.choose hex]
      if h = B.j₁ then some (Classical.choose B.O₁_ne) else some (Classical.choose B.O₂_ne)
    else none
  refine ⟨hmap, fun B hB => ?_⟩
  rw [List.mem_iff_getElem] at hB
  obtain ⟨idx, hlt, rfl⟩ := hB
  let bi : Fin Z.blocks.length := ⟨idx, hlt⟩
  let Bx := Z.blocks[bi]
  have hj1_ex : ∃ bj : Fin Z.blocks.length, Bx.j₁ ∈ (Z.blocks[bj]).holes :=
    ⟨bi, (Bx.mem_holes_iff _).mpr (Or.inl rfl)⟩
  have hj2_ex : ∃ bj : Fin Z.blocks.length, Bx.j₂ ∈ (Z.blocks[bj]).holes :=
    ⟨bi, (Bx.mem_holes_iff _).mpr (Or.inr rfl)⟩
  have hj1_eq : hmap Bx.j₁ = some (Classical.choose Bx.O₁_ne) := by
    dsimp only [hmap]
    simp only [hj1_ex, ↓reduceDIte]
    have hch : Classical.choose hj1_ex = bi :=
      hdisj_idx (Classical.choose hj1_ex) bi Bx.j₁ (Classical.choose_spec hj1_ex)
        ((Bx.mem_holes_iff _).mpr (Or.inl rfl))
    have hrew : ∀ k : Fin Z.blocks.length, k = bi →
        (if Bx.j₁ = (Z.blocks[k]).j₁ then some (Classical.choose (Z.blocks[k]).O₁_ne)
          else some (Classical.choose (Z.blocks[k]).O₂_ne)) =
        some (Classical.choose Bx.O₁_ne) := by
      rintro k rfl; simp [Bx]
    exact hrew _ hch
  have hj2_eq : hmap Bx.j₂ = some (Classical.choose Bx.O₂_ne) := by
    dsimp only [hmap]
    simp only [hj2_ex, ↓reduceDIte]
    have hch : Classical.choose hj2_ex = bi :=
      hdisj_idx (Classical.choose hj2_ex) bi Bx.j₂ (Classical.choose_spec hj2_ex)
        ((Bx.mem_holes_iff _).mpr (Or.inr rfl))
    have hrew : ∀ k : Fin Z.blocks.length, k = bi →
        (if Bx.j₂ = (Z.blocks[k]).j₁ then some (Classical.choose (Z.blocks[k]).O₁_ne)
          else some (Classical.choose (Z.blocks[k]).O₂_ne)) =
        some (Classical.choose Bx.O₂_ne) := by
      rintro k rfl
      exact ite_eq_right_iff.mpr fun h => absurd h Bx.hne.symm
    exact hrew _ hch
  exact ⟨Classical.choose Bx.O₁_ne, Classical.choose Bx.O₂_ne, hj1_eq, hj2_eq,
    Or.inl (Classical.choose_spec Bx.O₁_ne)⟩

/-- **BG15 Locality Lemma for `PHP2Merge` (`BG15 Lemma 3.3`):**
For `1 ≤ n`, if `Z : PHP2Merge n` implies `cfg`, then there exists a compressed `2`-merge `Z'`
satisfying `Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg` and `Z'.implies cfg`. -/
theorem bg_php_locality_lemma {F : Type} [CommRing F] {n : Nat} (hn : 1 ≤ n)
    (Z : PHP2Merge n) (cfg : List (SparsePoly F (2 * ((n + 1) * n)))) (himp : Z.implies cfg) :
    ∃ Z' : PHP2Merge n,
      Z'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg ∧
      Z'.implies cfg := by
  classical
  let U : Finset (Fin (2 * ((n + 1) * n)) →₀ Nat) := cfgAllMonos cfg
  let monoNb : (Fin (2 * ((n + 1) * n)) →₀ Nat) → Finset (Fin Z.blocks.length) := fun e =>
    Finset.univ.filter fun bi => ∃ w ∈ e.support, phpTwinHole w ∈ (Z.blocks[bi]).holes
  let cands : Finset (Finset (Fin (2 * ((n + 1) * n)) →₀ Nat)) :=
    U.powerset.filter fun A => (A.biUnion monoNb).card ≤ 2 * A.card
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, by simp⟩⟩
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁_mem).1
  have hU₁_deg : (U₁.biUnion monoNb).card ≤ 2 * U₁.card := (Finset.mem_filter.mp hU₁_mem).2
  let U₂ := U \ U₁
  let M₁ := U₁.biUnion monoNb
  let M₂ := Finset.univ \ M₁
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion monoNb) ∩ M₂).card := by
    intro A hAU₂
    by_cases hAne : A = ∅
    · subst hAne; simp
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne
      have hdisj_U : Disjoint U₁ A := by
        rw [Finset.disjoint_right]
        intro x hxA hxU₁
        exact (Finset.mem_sdiff.mp (hAU₂ hxA)).2 hxU₁
      have hsub_union : U₁ ∪ A ⊆ U :=
        Finset.union_subset hU₁_sub (Finset.Subset.trans hAU₂ Finset.sdiff_subset)
      have hcard_lt : U₁.card < (U₁ ∪ A).card := by
        rw [Finset.card_union_of_disjoint hdisj_U]
        exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hA_ne)
      have hnin_cands : U₁ ∪ A ∉ cands := fun hin =>
        Nat.not_lt.mpr (hU₁_max (U₁ ∪ A) hin) hcard_lt
      have hgt : 2 * (U₁ ∪ A).card < ((U₁ ∪ A).biUnion monoNb).card := by
        by_contra hle
        apply hnin_cands
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_union, Nat.le_of_not_lt hle⟩
      have hunion_bi : (U₁ ∪ A).biUnion monoNb ⊆ M₁ ∪ (A.biUnion monoNb ∩ M₂) := by
        intro bi hbi
        rcases Finset.mem_biUnion.mp hbi with ⟨e, he, hbi_e⟩
        rcases Finset.mem_union.mp he with he1 | heA
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he1, hbi_e⟩)
        · by_cases hM1 : bi ∈ M₁
          · exact Finset.mem_union_left _ hM1
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e, heA, hbi_e⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hM1⟩⟩)
      have hle_bi := le_trans (Finset.card_le_card hunion_bi) (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hdisj_U] at hgt
      change 2 * (U₁.card + A.card) < ((U₁ ∪ A).biUnion monoNb).card at hgt
      change ((U₁ ∪ A).biUnion monoNb).card ≤ M₁.card + ((A.biUnion monoNb) ∩ M₂).card at hle_bi
      have hM₁_le : M₁.card ≤ 2 * U₁.card := hU₁_deg
      omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ :=
    exists_two_matching_on_finset U₂ M₂ monoNb hhall
  let pickTwin : ∀ (e : { x // x ∈ U₂ }) (bi : Fin Z.blocks.length), bi ∈ monoNb e.1 →
      { w : Fin (2 * ((n + 1) * n)) // w ∈ e.1.support ∧ phpTwinHole w ∈ (Z.blocks[bi]).holes } :=
    fun e bi hbi =>
      let hex : ∃ w, w ∈ e.1.support ∧ phpTwinHole w ∈ (Z.blocks[bi]).holes :=
        (Finset.mem_filter.mp hbi).2
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let w₁Of (e : { x // x ∈ U₂ }) := pickTwin e (f₁ e) (Finset.mem_inter.mp (hf_mem e).1).1
  let w₂Of (e : { x // x ∈ U₂ }) := pickTwin e (f₂ e) (Finset.mem_inter.mp (hf_mem e).2).1
  have hZ_idx_disj : ∀ (i j : Fin Z.blocks.length) h,
      h ∈ (Z.blocks[i]).holes → h ∈ (Z.blocks[j]).holes → i = j := by
    intro i j h hi hj
    by_contra hne
    have hdisj : Disjoint (Z.blocks[i]).holes (Z.blocks[j]).holes := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp Z.disjoint_blocks i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp Z.disjoint_blocks j.val i.val j.isLt i.isLt hgt).symm
    exact (Finset.disjoint_left.mp hdisj hi) hj
  let newBlock (e : { x // x ∈ U₂ }) : PHPBlock n :=
    { j₁ := phpTwinHole (w₁Of e).1
      j₂ := phpTwinHole (w₂Of e).1
      hne := fun heq =>
        hf_disj e e (hZ_idx_disj (f₁ e) (f₂ e) (phpTwinHole (w₁Of e).1)
          (w₁Of e).2.2 (heq ▸ (w₂Of e).2.2))
      O₁ := phpTwinVanish (w₁Of e).1
      O₂ := phpTwinVanish (w₂Of e).1
      O₁_ne := phpTwinVanish_nonempty hn _
      O₂_ne := phpTwinVanish_nonempty hn _ }
  let blocks₁ : List (PHPBlock n) := M₁.toList.map fun bi => Z.blocks[bi]
  let blocks₂ : List (PHPBlock n) := U₂.attach.toList.map newBlock
  have hblocks_pw : (blocks₁ ++ blocks₂).Pairwise (fun B₁ B₂ => Disjoint B₁.holes B₂.holes) := by
    have hZ_pw_idx : ∀ i j : Fin Z.blocks.length, i ≠ j →
        Disjoint (Z.blocks[i]).holes (Z.blocks[j]).holes := by
      intro i j hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp Z.disjoint_blocks i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp Z.disjoint_blocks j.val i.val j.isLt i.isLt hgt).symm
    have hnew_sub : ∀ (e : { x // x ∈ U₂ }),
        (newBlock e).holes ⊆ (Z.blocks[f₁ e]).holes ∪ (Z.blocks[f₂ e]).holes := by
      intro e h hh
      simp only [newBlock, PHPBlock.holes, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact Finset.mem_union_left _ (w₁Of e).2.2
      · exact Finset.mem_union_right _ (w₂Of e).2.2
    have h1 : blocks₁.Pairwise (fun B₁ B₂ => Disjoint B₁.holes B₂.holes) := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {i j} hne => hZ_pw_idx i j hne) (Finset.nodup_toList M₁)
    have h2 : blocks₂.Pairwise (fun B₁ B₂ => Disjoint B₁.holes B₂.holes) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp (fun {e₁ e₂} hne => ?_) (Finset.nodup_toList U₂.attach)
      have hdisjU : Disjoint ((Z.blocks[f₁ e₁]).holes ∪ (Z.blocks[f₂ e₁]).holes)
          ((Z.blocks[f₁ e₂]).holes ∪ (Z.blocks[f₂ e₂]).holes) := by
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hZ_pw_idx _ _ (fun h => hne (hf₁_inj h)), hZ_pw_idx _ _ (hf_disj e₁ e₂)⟩,
           Finset.disjoint_union_right.mpr
            ⟨hZ_pw_idx _ _ (fun h => hf_disj e₂ e₁ h.symm), hZ_pw_idx _ _ (fun h => hne (hf₂_inj h))⟩⟩
      exact hdisjU.mono (hnew_sub e₁) (hnew_sub e₂)
    rw [List.pairwise_append]
    refine ⟨h1, h2, fun B₁ hB₁ B₂ hB₂ => ?_⟩
    rw [List.mem_map] at hB₁ hB₂
    obtain ⟨i, hiM₁, rfl⟩ := hB₁
    obtain ⟨e, _, rfl⟩ := hB₂
    have hi1 : i ≠ f₁ e :=
      fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (heq ▸ Finset.mem_toList.mp hiM₁)
    have hi2 : i ≠ f₂ e :=
      fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (heq ▸ Finset.mem_toList.mp hiM₁)
    exact (Finset.disjoint_union_right.mpr ⟨hZ_pw_idx i (f₁ e) hi1, hZ_pw_idx i (f₂ e) hi2⟩).mono_right
      (hnew_sub e)
  let Z' : PHP2Merge n := { blocks := blocks₁ ++ blocks₂, disjoint_blocks := hblocks_pw }
  refine ⟨Z', ?_, ?_⟩
  · have hlen : Z'.blocks.length = M₁.card + U₂.card := by
      dsimp only [Z', blocks₁, blocks₂]
      rw [List.length_append, List.length_map, List.length_map, Finset.length_toList,
        Finset.length_toList, Finset.card_attach]
    have hM₁_le : M₁.card ≤ 2 * U₁.card := hU₁_deg
    have hcard_U' : U₁.card + U₂.card = (cfgAllMonos cfg).card := by
      dsimp only [U₂]; rw [← Finset.card_sdiff_add_card_inter U U₁, Finset.inter_eq_right.mpr hU₁_sub]; ring
    have hU_mono := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
    omega
  · intro hmap hZ'_sat p hp
    -- Complete each dropped hole inside `M₂` while preserving `M₁`, outside `Z.holes`, and matched holes
    have hholeExtend : ∀ bi : Fin Z.blocks.length,
        ∃ loc : Fin n → Option (Fin (n + 1)),
          (Z.blocks[bi]).sat loc ∧
          (bi ∈ M₁ → loc = hmap) ∧
          (∀ e : {x // x ∈ U₂}, f₁ e = bi → loc (phpTwinHole (w₁Of e).1) = hmap (phpTwinHole (w₁Of e).1)) ∧
          (∀ e : {x // x ∈ U₂}, f₂ e = bi → loc (phpTwinHole (w₂Of e).1) = hmap (phpTwinHole (w₂Of e).1)) := by
      intro bi
      let Bx := Z.blocks[bi]
      by_cases hM1 : bi ∈ M₁
      · have hB_in : Bx ∈ Z'.blocks :=
          List.mem_append_left _ (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr hM1, rfl⟩)
        refine ⟨hmap, hZ'_sat _ hB_in, fun _ => rfl, fun e he => ?_, fun e he => ?_⟩
        · exfalso; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).1).2).2 (he ▸ hM1)
        · exfalso; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem e).2).2).2 (he ▸ hM1)
      · by_cases hf1_ex : ∃ e : {x // x ∈ U₂}, f₁ e = bi
        · obtain ⟨e, he⟩ := hf1_ex
          have hBe_in : newBlock e ∈ Z'.blocks :=
            List.mem_append_right _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
          obtain ⟨p₁, p₂, hp₁, _, _⟩ := hZ'_sat _ hBe_in
          have hp₁_tw : hmap (phpTwinHole (w₁Of e).1) = some p₁ := hp₁
          have hw₁_mem : phpTwinHole (w₁Of e).1 ∈ Bx.holes := he ▸ (w₁Of e).2.2
          rw [Bx.mem_holes_iff] at hw₁_mem
          rcases hw₁_mem with hw1_j1 | hw1_j2
          · let loc : Fin n → Option (Fin (n + 1)) := fun h =>
              if h = Bx.j₁ then hmap Bx.j₁ else some (Classical.choose Bx.O₂_ne)
            have hsat : Bx.sat loc := by
              refine ⟨p₁, Classical.choose Bx.O₂_ne, ?_, ?_, Or.inr (Classical.choose_spec Bx.O₂_ne)⟩
              · simp [loc, ← hw1_j1, hp₁_tw]
              · simp [loc, Bx.hne.symm]
            refine ⟨loc, hsat, fun h => False.elim (hM1 h), fun e' he' => ?_,
              fun e' he' => False.elim (hf_disj e e' (he.trans he'.symm))⟩
            rcases hf₁_inj (he'.trans he.symm) with rfl
            simp [loc, hw1_j1]
          · let loc : Fin n → Option (Fin (n + 1)) := fun h =>
              if h = Bx.j₂ then hmap Bx.j₂ else some (Classical.choose Bx.O₁_ne)
            have hsat : Bx.sat loc := by
              refine ⟨Classical.choose Bx.O₁_ne, p₁, ?_, ?_, Or.inl (Classical.choose_spec Bx.O₁_ne)⟩
              · simp [loc, Bx.hne]
              · simp [loc, ← hw1_j2, hp₁_tw]
            refine ⟨loc, hsat, fun h => False.elim (hM1 h), fun e' he' => ?_,
              fun e' he' => False.elim (hf_disj e e' (he.trans he'.symm))⟩
            rcases hf₁_inj (he'.trans he.symm) with rfl
            simp [loc, hw1_j2]
        · by_cases hf2_ex : ∃ e : {x // x ∈ U₂}, f₂ e = bi
          · obtain ⟨e, he⟩ := hf2_ex
            have hBe_in : newBlock e ∈ Z'.blocks :=
              List.mem_append_right _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
            obtain ⟨p₁, p₂, _, hp₂, _⟩ := hZ'_sat _ hBe_in
            have hp₂_tw : hmap (phpTwinHole (w₂Of e).1) = some p₂ := hp₂
            have hw₂_mem : phpTwinHole (w₂Of e).1 ∈ Bx.holes := he ▸ (w₂Of e).2.2
            rw [Bx.mem_holes_iff] at hw₂_mem
            rcases hw₂_mem with hw2_j1 | hw2_j2
            · let loc : Fin n → Option (Fin (n + 1)) := fun h =>
                if h = Bx.j₁ then hmap Bx.j₁ else some (Classical.choose Bx.O₂_ne)
              have hsat : Bx.sat loc := by
                refine ⟨p₂, Classical.choose Bx.O₂_ne, ?_, ?_, Or.inr (Classical.choose_spec Bx.O₂_ne)⟩
                · simp [loc, ← hw2_j1, hp₂_tw]
                · simp [loc, Bx.hne.symm]
              refine ⟨loc, hsat, fun h => False.elim (hM1 h),
                fun e' he' => False.elim (hf1_ex ⟨e', he'⟩), fun e' he' => ?_⟩
              rcases hf₂_inj (he'.trans he.symm) with rfl
              simp [loc, hw2_j1]
            · let loc : Fin n → Option (Fin (n + 1)) := fun h =>
                if h = Bx.j₂ then hmap Bx.j₂ else some (Classical.choose Bx.O₁_ne)
              have hsat : Bx.sat loc := by
                refine ⟨Classical.choose Bx.O₁_ne, p₂, ?_, ?_, Or.inl (Classical.choose_spec Bx.O₁_ne)⟩
                · simp [loc, Bx.hne]
                · simp [loc, ← hw2_j2, hp₂_tw]
              refine ⟨loc, hsat, fun h => False.elim (hM1 h),
                fun e' he' => False.elim (hf1_ex ⟨e', he'⟩), fun e' he' => ?_⟩
              rcases hf₂_inj (he'.trans he.symm) with rfl
              simp [loc, hw2_j2]
          · let loc : Fin n → Option (Fin (n + 1)) := fun h =>
              if h = Bx.j₁ then some (Classical.choose Bx.O₁_ne) else some (Classical.choose Bx.O₂_ne)
            have hsat : Bx.sat loc :=
              ⟨Classical.choose Bx.O₁_ne, Classical.choose Bx.O₂_ne, by simp [loc],
                by simp [loc, Bx.hne.symm], Or.inl (Classical.choose_spec Bx.O₁_ne)⟩
            exact ⟨loc, hsat, fun h => False.elim (hM1 h),
              fun e he => False.elim (hf1_ex ⟨e, he⟩), fun e he => False.elim (hf2_ex ⟨e, he⟩)⟩
    let blkMap (bi : Fin Z.blocks.length) := Classical.choose (hholeExtend bi)
    have hblkMap_spec (bi : Fin Z.blocks.length) := Classical.choose_spec (hholeExtend bi)
    let hmap' : Fin n → Option (Fin (n + 1)) := fun h =>
      if hh : ∃ bi : Fin Z.blocks.length, h ∈ (Z.blocks[bi]).holes then
        blkMap (Classical.choose hh) h
      else hmap h
    have hhmap'_blk : ∀ bi : Fin Z.blocks.length, ∀ h ∈ (Z.blocks[bi]).holes,
        hmap' h = blkMap bi h := by
      intro bi h hh
      have hex : ∃ bj : Fin Z.blocks.length, h ∈ (Z.blocks[bj]).holes := ⟨bi, hh⟩
      dsimp only [hmap']
      simp only [hex, ↓reduceDIte]
      exact congrArg (fun j => blkMap j h) (hZ_idx_disj (Classical.choose hex) bi h
        (Classical.choose_spec hex) hh)
    have hZ_sat' : Z.satisfies hmap' := by
      intro B hB
      rw [List.mem_iff_getElem] at hB
      obtain ⟨idx, hlt, rfl⟩ := hB
      let bi : Fin Z.blocks.length := ⟨idx, hlt⟩
      obtain ⟨p₁, p₂, hp₁, hp₂, hor⟩ := (hblkMap_spec bi).1
      refine ⟨p₁, p₂, ?_, ?_, hor⟩
      · change hmap' (Z.blocks[bi]).j₁ = some p₁
        rw [hhmap'_blk bi _ ((Z.blocks[bi]).mem_holes_iff _ |>.mpr (Or.inl rfl))]; exact hp₁
      · change hmap' (Z.blocks[bi]).j₂ = some p₂
        rw [hhmap'_blk bi _ ((Z.blocks[bi]).mem_holes_iff _ |>.mpr (Or.inr rfl))]; exact hp₂
    have hβ_p := himp hmap' hZ_sat' p hp
    rw [eval_sparsePolyToMvPoly_eq_sum] at hβ_p ⊢
    rw [← hβ_p]
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
    by_cases heU₁ : e ∈ U₁
    · apply eval_monomial_phpHoleAssign_eq_of_agree
      intro w hw
      by_cases hex : ∃ bi : Fin Z.blocks.length, phpTwinHole w ∈ (Z.blocks[bi]).holes
      · obtain ⟨bi, hbi⟩ := hex
        have hbi_M₁ : bi ∈ M₁ :=
          Finset.mem_biUnion.mpr ⟨e, heU₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hbi⟩⟩
        have hb : blkMap bi = hmap := (hblkMap_spec bi).2.1 hbi_M₁
        rw [hhmap'_blk bi _ hbi, hb]
      · dsimp only [hmap']
        exact (dite_eq_right_iff.mpr (fun h => False.elim (hex h))).symm
    · have heU₂ : e ∈ U₂ := Finset.mem_sdiff.mpr ⟨heU, heU₁⟩
      let eSub : {x // x ∈ U₂} := ⟨e, heU₂⟩
      have hBe_in : newBlock eSub ∈ Z'.blocks :=
        List.mem_append_right _ (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      obtain ⟨p₁, p₂, hp₁, hp₂, hp_or⟩ := hZ'_sat _ hBe_in
      rcases hp_or with hp1 | hp2
      · have hzero_h : pcrBoolAssign F (phpHoleAssign hmap) (w₁Of eSub).1 = 0 :=
          pcrBoolAssign_phpHoleAssign_zero hp₁ hp1
        have hblk1 : blkMap (f₁ eSub) (phpTwinHole (w₁Of eSub).1) =
            hmap (phpTwinHole (w₁Of eSub).1) := (hblkMap_spec (f₁ eSub)).2.2.1 eSub rfl
        have hp₁' : hmap' (phpTwinHole (w₁Of eSub).1) = some p₁ := by
          rw [hhmap'_blk (f₁ eSub) _ (w₁Of eSub).2.2, hblk1]
          exact hp₁
        have hzero_h' : pcrBoolAssign F (phpHoleAssign hmap') (w₁Of eSub).1 = 0 :=
          pcrBoolAssign_phpHoleAssign_zero hp₁' hp1
        rw [eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2.1 hzero_h,
          eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2.1 hzero_h']
      · have hzero_h : pcrBoolAssign F (phpHoleAssign hmap) (w₂Of eSub).1 = 0 :=
          pcrBoolAssign_phpHoleAssign_zero hp₂ hp2
        have hblk2 : blkMap (f₂ eSub) (phpTwinHole (w₂Of eSub).1) =
            hmap (phpTwinHole (w₂Of eSub).1) := (hblkMap_spec (f₂ eSub)).2.2.2 eSub rfl
        have hp₂' : hmap' (phpTwinHole (w₂Of eSub).1) = some p₂ := by
          rw [hhmap'_blk (f₂ eSub) _ (w₂Of eSub).2.2, hblk2]
          exact hp₂
        have hzero_h' : pcrBoolAssign F (phpHoleAssign hmap') (w₂Of eSub).1 = 0 :=
          pcrBoolAssign_phpHoleAssign_zero hp₂' hp2
        rw [eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2.1 hzero_h,
          eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2.1 hzero_h']

/-- **Pigeonhole Principle Linear `PCR` Monomial-Space Lower Bound (`ABRW02 Thm 4.3` / `BG15 Thm 4.2`):**
Over EVERY field `[Field F]`, every `PCRSpaceProof F (phpCNF n)` requires `n / 4 < pcrMonomialSpace π`. -/
theorem pcr_php_linear_monomial_space_lb {F : Type} [Field F] (n : Nat)
    (π : PCRSpaceProof F (phpCNF n)) :
    n / 4 < pcrMonomialSpace π := by
  classical
  have hge1 : 1 ≤ pcrMonomialSpace π := one_le_pcrMonomialSpace π
  by_cases hn4 : n < 4
  · have hz : n / 4 = 0 := Nat.div_eq_of_lt hn4
    omega
  have hn_ge4 : 4 ≤ n := Nat.le_of_not_lt hn4
  have hn1 : 1 ≤ n := by omega
  by_contra hle
  have hn_le : pcrMonomialSpace π ≤ n / 4 := Nat.le_of_not_lt hle
  have h4 : 4 * pcrMonomialSpace π ≤ n := by omega
  have hstep_inv : ∀ (cfg : List (SparsePoly F (2 * ((n + 1) * n))))
      (ss : List (PCRSpaceStep F ((n + 1) * n))) (Z : PHP2Merge n),
      pcrSpaceValid (phpCNF n) cfg ss →
      (∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π) →
      Z.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg →
      Z.implies cfg →
      ∃ Z' : PHP2Merge n, Z'.implies (pcrSpaceRun cfg ss) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil =>
        intro Z _ _ _ himp
        exact ⟨Z, himp⟩
    | cons st rest ih =>
        intro Z hvalid htrace hZlen hZimp
        rw [pcrSpaceValid] at hvalid
        have hcfg_le : cfgPCRMonomialSpace cfg ≤ pcrMonomialSpace π :=
          htrace cfg List.mem_cons_self
        have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ pcrMonomialSpace π := by
          apply htrace
          apply List.mem_cons_of_mem
          clear htrace hvalid hZlen hZimp ih
          cases rest <;> simp [pcrSpaceTrace]
        have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest,
            cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
          fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        have step_append_preserve : ∀ (pNew : SparsePoly F (2 * ((n + 1) * n))),
            st.next cfg = cfg ++ [pNew] →
            (∀ hmap, Z.satisfies hmap →
              SparsePoly.evalHom (RingHom.id F) pNew (pcrBoolAssign F (phpHoleAssign hmap)) = 0) →
            ∃ Z' : PHP2Merge n, Z'.implies (pcrSpaceRun (st.next cfg) rest) := by
          intro pNew hnext_eq hpNew
          rw [hnext_eq]
          rw [hnext_eq] at hvalid htrace_rest
          apply ih (cfg ++ [pNew]) Z hvalid.2 htrace_rest
          · have hmon : cfgPCRMonomialSpace cfg ≤ cfgPCRMonomialSpace (cfg ++ [pNew]) := by
              simp [cfgPCRMonomialSpace, List.map_append]
            exact le_trans hZlen (Nat.mul_le_mul_left 2 hmon)
          · intro hmap hsat q hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hZimp hmap hsat q h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpNew hmap hsat
        cases st with
        | zeroStep =>
            apply step_append_preserve [] rfl
            intro _ _; rfl
        | boolStep v p =>
            apply step_append_preserve p rfl
            intro hmap _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_sq_sub _ v
        | twinStep v p =>
            apply step_append_preserve p rfl
            intro hmap _
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hvalid.1]
            simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']
            exact pcrBoolAssign_twin _ v
        | linCombStep c₁ c₂ i j p =>
            apply step_append_preserve p rfl
            intro hmap hsat
            obtain ⟨hi, hj, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
            rw [hZimp hmap hsat _ (List.getElem_mem hi), hZimp hmap hsat _ (List.getElem_mem hj),
              mul_zero, mul_zero, add_zero]
        | mulVarStep v i p =>
            apply step_append_preserve p rfl
            intro hmap hsat
            obtain ⟨hi, hp⟩ := hvalid.1
            rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
            simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
            rw [hZimp hmap hsat _ (List.getElem_mem hi), mul_zero]
        | erase keep =>
            have himp_next : Z.implies (keep.map fun i => cfg.getD i []) := by
              intro hmap hsat p hp
              exact hZimp hmap hsat p (mem_map_getD_of_lt hvalid.1.2 hp)
            obtain ⟨Z', hZ'len, hZ'imp⟩ := bg_php_locality_lemma hn1 Z _ himp_next
            exact ih _ Z' hvalid.2 htrace_rest hZ'len hZ'imp
        | axiomClause c p =>
            obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
            rcases mem_phpCNF_cases hc_mem with ⟨i, rfl⟩ | ⟨i₁, i₂, hne, j, rfl⟩
            · -- Totality clause `phpTotalityClause n i`: compress `Z` and add two unused holes
              obtain ⟨Z₀, hZ₀len, hZ₀imp⟩ := bg_php_locality_lemma hn1 Z cfg hZimp
              change cfgPCRMonomialSpace (cfg ++ [p]) ≤ pcrMonomialSpace π at hnext_le
              have hp_card : (pcrPolyMonomials p).card = 1 :=
                card_pcrPolyMonomials_axiomClause (phpTotalityClause n i) hp_eq
              have hcfg_add : cfgPCRMonomialSpace cfg + 1 ≤ cfgPCRMonomialSpace (cfg ++ [p]) := by
                simp only [cfgPCRMonomialSpace, List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton]
                omega
              have hcfg_lt : cfgPCRMonomialSpace cfg + 1 ≤ pcrMonomialSpace π :=
                le_trans hcfg_add hnext_le
              have hholes_card : Z₀.holes.card = 2 * Z₀.blocks.length := Z₀.card_holes
              have hfree_card : 2 ≤ (Finset.univ \ Z₀.holes).card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Z₀.holes).card)
              let B_new : PHPBlock n :=
                { j₁ := j₁, j₂ := j₂, hne := hj12, O₁ := {i}, O₂ := {i},
                  O₁_ne := Finset.singleton_nonempty i, O₂_ne := Finset.singleton_nonempty i }
              have hdisj_new : ∀ B ∈ Z₀.blocks, Disjoint B.holes B_new.holes := by
                intro B hB
                rw [Finset.disjoint_right]
                intro j hjNew hjB
                have hj_in_Z : j ∈ Z₀.holes := by
                  change j ∈ Z₀.blocks.foldr (fun (B' : PHPBlock n) acc => B'.holes ∪ acc) ∅
                  suffices h : ∀ (bs : List (PHPBlock n)), B ∈ bs →
                      j ∈ bs.foldr (fun (B' : PHPBlock n) acc => B'.holes ∪ acc) ∅ from
                    h Z₀.blocks hB
                  intro bs hB'
                  induction bs with
                  | nil => cases hB'
                  | cons B0 bs0 ih0 =>
                      rcases List.mem_cons.mp hB' with rfl | htail
                      · exact Finset.mem_union_left _ hjB
                      · exact Finset.mem_union_right _ (ih0 htail)
                simp only [B_new, PHPBlock.holes, Finset.mem_insert, Finset.mem_singleton] at hjNew
                rcases hjNew with rfl | rfl
                · exact (Finset.mem_sdiff.mp hj₁).2 hj_in_Z
                · exact (Finset.mem_sdiff.mp hj₂).2 hj_in_Z
              let Z₁ : PHP2Merge n :=
                { blocks := Z₀.blocks ++ [B_new]
                  disjoint_blocks := by
                    rw [List.pairwise_append]
                    exact ⟨Z₀.disjoint_blocks, List.pairwise_singleton _ _, fun B hB B' hB' => by
                      rw [List.mem_singleton] at hB'; subst hB'; exact hdisj_new B hB⟩ }
              refine ih (cfg ++ [p]) Z₁ hvalid.2 htrace_rest ?_ ?_
              · dsimp only [cfgPCRMonomialSpace] at hZ₀len ⊢
                simp only [Z₁, List.length_append, List.length_singleton,
                  List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
                rw [hp_card]
                omega
              · intro hmap hsat q hq
                rcases List.mem_append.mp hq with h1 | h2
                · exact hZ₀imp hmap (fun B hB => hsat B (List.mem_append_left _ hB)) q h1
                · rw [List.mem_singleton] at h2; subst h2
                  obtain ⟨p₁, p₂, hp₁, hp₂, hor⟩ := hsat B_new (List.mem_append_right _ List.mem_cons_self)
                  have heval_tot : (phpTotalityClause n i).eval (phpHoleAssign hmap) = true := by
                    rcases hor with hmem1 | hmem2
                    · rw [Finset.mem_singleton] at hmem1
                      exact eval_phpTotalityClause_phpHoleAssign hmap (hmem1 ▸ hp₁)
                    · rw [Finset.mem_singleton] at hmem2
                      exact eval_phpTotalityClause_phpHoleAssign hmap (hmem2 ▸ hp₂)
                  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                    eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, heval_tot]
                  rfl
            · -- Injectivity clause `phpInjectivityClause n i₁ i₂ j`: holds for EVERY `hmap`
              apply step_append_preserve p rfl
              intro hmap _
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly,
                eval_phpInjectivityClause_phpHoleAssign hmap hne j]
              rfl
  let Z_init : PHP2Merge n := { blocks := [], disjoint_blocks := List.Pairwise.nil }
  have htrace_all : ∀ m ∈ pcrSpaceTrace [] π.steps, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π :=
    fun m hm => cfgPCRMonomialSpace_le_pcrMonomialSpace π hm
  obtain ⟨Z_end, hZ_end_imp⟩ :=
    hstep_inv [] π.steps Z_init π.valid htrace_all (by simp [Z_init]) (fun _ _ _ h => by cases h)
  obtain ⟨hmap_end, hsat_end⟩ := Z_end.satisfiable
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hZ_end_imp hmap_end hsat_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
  exact one_ne_zero hev

end PNP.PCRShadowLocalityAndMatching
