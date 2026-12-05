/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rogers58PaddingAndTranslationCore
import Mathlib.Computability.Primrec.List

/-!
# Rogers (`1958`) Isomorphism Theorem & Sharpness Counterexamples

Formalizes the main isomorphism theorem of Hartley Rogers Jr., *"Gödel numberings of partial
recursive functions"*, *Journal of Symbolic Logic* 23(3):331–341 (1958)
(`doi:10.2307/2964292`), together with sharp non-acceptable numbering witnesses and
kernel-verified concrete traces.

## Main Results

- **Effective Cantor–Schröder–Bernstein Back-and-Forth Bijection** (`lookupFst`, `lookupSnd`,
  `chaseFwd`, `stageList`, `csbMap`, `csbInv`, `effective_cantor_schroeder_bernstein`):
  explicit kernel-executable bounded-fuel back-and-forth construction proving
  `InjBiTranslatable φ ψ ↔ NumIso φ ψ` for arbitrary numberings `φ, ψ`.
- **Flagship Theorem 1 — Rogers' Isomorphism Theorem (`rogers58_isomorphism_theorem`,
  `rogers58_isomorphism_theorem_bijective`, `rogers58_acceptable_iff_numIso_std`):**
  any two acceptable programming systems `φ` and `ψ` are recursively isomorphic
  (`∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧ ∀ e, φ e = ψ (h e)`), and a numbering is
  acceptable if and only if it is recursively isomorphic to Mathlib's canonical
  `Nat.Partrec.Code` numbering `stdNum`.
- **Flagship Theorem 2 — Sharpness & Non-Acceptable Numberings (`rogers58_sharpness_and_separations`):**
  - `nonCompNum`: covers all partial computable functions with every `nonCompNum e` partial
    computable, yet fails `HasUniversalEval` (and acceptability).
  - `constNum`: satisfies `HasUniversalEval` and `HasSmn` (plus infinite padding), yet fails
    `CoversPartrec` (and acceptability).
  - `noSmnNum`: satisfies `HasUniversalEval` and injectivity, yet fails `HasSmn` (and
    acceptability).
  - `uniquePartrecNum`: a one-one numbering covering all partial computable functions with
    multiplicity strictly `1`, failing the Padding Lemma and acceptability.
  - `singleConstNum` vs. `dup0ConstNum` vs. `infPad0ConstNum`: three mutually computably
    translatable (`BiTranslatable`) computable numberings lying in three pairwise distinct
    recursive isomorphism classes (multiplicity `1`, `2`, and `∞` on `const 0`), sharply
    separating `BiTranslatable` from `InjBiTranslatable` and `NumIso` outside the acceptable
    regime.
- **Kernel-Verified Concrete Witnesses** (`concrete_stdCodePad_strictMono_witness`,
  `concrete_csb_backAndForth_witness`): finite-prefix `decide`/`rfl` verifications of code
  padding monotonicity and multi-step back-and-forth chain chasing.
-/

namespace PNP.Rogers58

open Denumerable Encodable

/-! ## Section 1: Finite Partial Bijection Lookups & Bounded-Fuel Chain Chasing -/

/-- Looks up the right partner of `x` in an association list `L : List (ℕ × ℕ)`. -/
def lookupFst (L : List (ℕ × ℕ)) (x : ℕ) : Option ℕ :=
  List.lookup x L

/-- Looks up the left partner of `y` in an association list `L : List (ℕ × ℕ)` by swapping pairs. -/
def lookupSnd (L : List (ℕ × ℕ)) (y : ℕ) : Option ℕ :=
  List.lookup y (L.map Prod.swap)

/-- If `lookupFst L x = some y`, then `(x, y) ∈ L`. -/
theorem lookupFst_mem : ∀ {L : List (ℕ × ℕ)} {x y : ℕ}, lookupFst L x = some y → (x, y) ∈ L
  | [], _, _, h => by simp [lookupFst] at h
  | (a, b) :: rest, x, y, h => by
    dsimp only [lookupFst, List.lookup] at h
    by_cases hxa : (x == a) = true
    · rw [hxa] at h
      have hxeqa : x = a := beq_iff_eq.mp hxa
      injection h with hby
      subst hxeqa
      subst hby
      exact List.mem_cons_self
    · have hfalse : (x == a) = false := Bool.eq_false_iff.mpr hxa
      rw [hfalse] at h
      exact List.mem_cons_of_mem _ (lookupFst_mem h)

/-- `lookupFst L x = none` if and only if `x ∉ L.map Prod.fst`. -/
theorem lookupFst_eq_none_iff : ∀ {L : List (ℕ × ℕ)} {x : ℕ},
    lookupFst L x = none ↔ x ∉ L.map Prod.fst
  | [], _ => by simp [lookupFst]
  | (a, b) :: rest, x => by
    dsimp only [lookupFst, List.lookup]
    by_cases hxa : x = a
    · subst hxa
      simp
    · have hfalse : (x == a) = false := beq_false_of_ne hxa
      rw [hfalse]
      simpa [hxa, lookupFst] using (lookupFst_eq_none_iff (L := rest) (x := x))

/-- In a list with nodup first coordinates, two pairs sharing a first coordinate share their
second coordinate. -/
theorem pair_eq_of_fst_nodup : ∀ {L : List (ℕ × ℕ)} {x y₁ y₂ : ℕ},
    (L.map Prod.fst).Nodup → (x, y₁) ∈ L → (x, y₂) ∈ L → y₁ = y₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (a, b) :: rest, x, y₁, y₂, hnd, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1eq | h1rest <;>
      rcases List.mem_cons.mp h2 with h2eq | h2rest
    · cases h1eq
      cases h2eq
      rfl
    · cases h1eq
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(a, y₂), h2rest, rfl⟩))
    · cases h2eq
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(a, y₁), h1rest, rfl⟩))
    · exact pair_eq_of_fst_nodup hnd.2 h1rest h2rest

/-- In a list with nodup second coordinates, two pairs sharing a second coordinate share their
first coordinate. -/
theorem pair_eq_of_snd_nodup {L : List (ℕ × ℕ)} {x₁ x₂ y : ℕ}
    (hnd : (L.map Prod.snd).Nodup) (h1 : (x₁, y) ∈ L) (h2 : (x₂, y) ∈ L) : x₁ = x₂ := by
  have hnd' : ((L.map Prod.swap).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnd
  have h1' : (y, x₁) ∈ L.map Prod.swap := List.mem_map.mpr ⟨(x₁, y), h1, rfl⟩
  have h2' : (y, x₂) ∈ L.map Prod.swap := List.mem_map.mpr ⟨(x₂, y), h2, rfl⟩
  exact pair_eq_of_fst_nodup hnd' h1' h2'

/-- If `(L.map Prod.fst).Nodup` and `(x, y) ∈ L`, then `lookupFst L x = some y`. -/
theorem lookupFst_eq_some_of_mem {L : List (ℕ × ℕ)} {x y : ℕ}
    (hnd : (L.map Prod.fst).Nodup) (hmem : (x, y) ∈ L) : lookupFst L x = some y := by
  cases h : lookupFst L x with
  | none =>
    have hnot := lookupFst_eq_none_iff.mp h
    exact False.elim (hnot (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩))
  | some y' =>
    have hmem' := lookupFst_mem h
    rw [pair_eq_of_fst_nodup hnd hmem' hmem]

/-- If `lookupSnd L y = some x`, then `(x, y) ∈ L`. -/
theorem lookupSnd_mem {L : List (ℕ × ℕ)} {x y : ℕ} (h : lookupSnd L y = some x) : (x, y) ∈ L := by
  have hswap : (y, x) ∈ L.map Prod.swap := lookupFst_mem (L := L.map Prod.swap) h
  rcases List.mem_map.mp hswap with ⟨⟨a, b⟩, hab, heq⟩
  cases heq
  exact hab

/-- `lookupSnd L y = none` if and only if `y ∉ L.map Prod.snd`. -/
theorem lookupSnd_eq_none_iff {L : List (ℕ × ℕ)} {y : ℕ} :
    lookupSnd L y = none ↔ y ∉ L.map Prod.snd := by
  rw [lookupSnd, show List.lookup y (L.map Prod.swap) = lookupFst (L.map Prod.swap) y from rfl,
    lookupFst_eq_none_iff]
  simp [List.map_map, Function.comp_def]

/-- If `(L.map Prod.snd).Nodup` and `(x, y) ∈ L`, then `lookupSnd L y = some x`. -/
theorem lookupSnd_eq_some_of_mem {L : List (ℕ × ℕ)} {x y : ℕ}
    (hnd : (L.map Prod.snd).Nodup) (hmem : (x, y) ∈ L) : lookupSnd L y = some x := by
  have hnd' : ((L.map Prod.swap).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnd
  exact lookupFst_eq_some_of_mem hnd' (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩)

/-- `lookupFst` is computable (in fact primitive recursive via `Primrec.listLookup`). -/
theorem computable₂_lookupFst : Computable₂ lookupFst :=
  (Primrec.listLookup (α := ℕ) (β := ℕ)).to_comp.comp Computable.snd Computable.fst

/-- `List.map Prod.swap` on `List (ℕ × ℕ)` is primitive recursive (hence computable). -/
theorem computable_map_swap : Computable (fun L : List (ℕ × ℕ) => L.map Prod.swap) := by
  have hswap : Primrec (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => Prod.swap p.2) :=
    (Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_map Primrec.id hswap.to₂).to_comp

/-- `lookupSnd` is computable. -/
theorem computable₂_lookupSnd : Computable₂ lookupSnd :=
  (Primrec.listLookup (α := ℕ) (β := ℕ)).to_comp.comp Computable.snd
    (computable_map_swap.comp Computable.fst)

/-- One step of forward alternating-chain chasing along an injective compiler `f` against an
existing partial bijection `L`. -/
def chaseStep (f : ℕ → ℕ) (L : List (ℕ × ℕ)) : Option ℕ × ℕ → Option ℕ × ℕ
  | (some y, x) => (some y, x)
  | (none, x) =>
    match lookupSnd L (f x) with
    | none => (some (f x), x)
    | some x' => (none, x')

/-- Iterates `chaseStep f L` for `k` steps starting from `(none, x)`. -/
def chaseState (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none, x)
  | k + 1 => chaseStep f L (chaseState f L x k)

/-- Bounded-fuel forward chain-chasing: runs `chaseState f L x` for `L.length` steps, guaranteed
by pigeonhole to escape `L.map Prod.snd` whenever `x ∉ L.map Prod.fst` and `f` is injective. -/
def chaseFwd (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match chaseState f L x L.length with
  | (some y, _) => y
  | (none, x') => f x'

/-- Auxiliary chain sequence tracing the left-hand nodes visited while `lookupSnd L (f ·)` hits
entries of `L`. -/
def chainX (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => (lookupSnd L (f (chainX f L x k))).getD (chainX f L x k)

/-- After `k` steps, `chaseState f L x k` has either terminated at an unmatched `y ∉ L.map Prod.snd`
reached along the chain from `x`, or remains active at `chainX f L x k` with every prior step
matched in `L`. -/
theorem chaseState_trichotomy (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    ∀ k : ℕ,
      (∃ y x' : ℕ, chaseState f L x k = (some y, x') ∧
        y ∉ L.map Prod.snd ∧
        ∃ j < k, y = f (chainX f L x j) ∧
          ∀ i < j, (chainX f L x (i + 1), f (chainX f L x i)) ∈ L) ∨
      (chaseState f L x k = (none, chainX f L x k) ∧
        ∀ i < k, (chainX f L x (i + 1), f (chainX f L x i)) ∈ L)
  | 0 => Or.inr ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | k + 1 => by
    rcases chaseState_trichotomy f L x k with
      ⟨y, x', hst, hnot, j, hjk, hy, hchain⟩ | ⟨hst, hchain⟩
    · left
      refine ⟨y, x', ?_, hnot, j, Nat.lt_succ_of_lt hjk, hy, hchain⟩
      simp [chaseState, hst, chaseStep]
    · dsimp only [chaseState]
      rw [hst]
      dsimp only [chaseStep]
      cases hl : lookupSnd L (f (chainX f L x k)) with
      | none =>
        left
        refine ⟨f (chainX f L x k), chainX f L x k, rfl,
          lookupSnd_eq_none_iff.mp hl, k, Nat.lt_succ_self k, rfl, hchain⟩
      | some x' =>
        right
        have hstep : chainX f L x (k + 1) = x' := by simp [chainX, hl]
        refine ⟨by rw [hstep], fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
        · exact hchain i hik
        · rw [hstep]
          exact lookupSnd_mem hl

/-- All nodes visited along an active chain starting outside `L.map Prod.fst` are pairwise
distinct. -/
theorem chainX_ne_of_lt {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hf : Function.Injective f) (hnd : (L.map Prod.fst).Nodup) (hx : x ∉ L.map Prod.fst) :
    ∀ {k i j : ℕ},
      (∀ m < k, (chainX f L x (m + 1), f (chainX f L x m)) ∈ L) →
      i < j → j ≤ k → chainX f L x i ≠ chainX f L x j
  | _, 0, j, hchain, hij, hjk => by
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hij).elim
    | succ j' =>
      have hmem : (chainX f L x (j' + 1), f (chainX f L x j')) ∈ L :=
        hchain j' (Nat.lt_of_succ_le hjk)
      intro heq
      have hxin : x ∈ L.map Prod.fst :=
        List.mem_map.mpr ⟨(chainX f L x (j' + 1), f (chainX f L x j')), hmem, heq.symm⟩
      exact hx hxin
  | k, i + 1, j, hchain, hij, hjk => by
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j' =>
      intro heq
      have hi_mem : (chainX f L x (i + 1), f (chainX f L x i)) ∈ L :=
        hchain i (lt_of_lt_of_le (Nat.lt_of_succ_lt_succ hij) (Nat.le_of_succ_le hjk))
      have hj_mem : (chainX f L x (j' + 1), f (chainX f L x j')) ∈ L :=
        hchain j' (Nat.lt_of_succ_le hjk)
      rw [heq] at hi_mem
      have hfeq : f (chainX f L x i) = f (chainX f L x j') :=
        pair_eq_of_fst_nodup hnd hi_mem hj_mem
      have hxeq : chainX f L x i = chainX f L x j' := hf hfeq
      exact chainX_ne_of_lt hf hnd hx hchain (Nat.lt_of_succ_lt_succ hij)
        (Nat.le_of_succ_le hjk) hxeq

/-- By finite pigeonhole, an active chain of length `L.length` cannot land back inside
`L.map Prod.snd` at step `L.length`. -/
theorem chainX_not_mem_at_length {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hf : Function.Injective f) (hnd : (L.map Prod.fst).Nodup) (hx : x ∉ L.map Prod.fst)
    (hchain : ∀ m < L.length, (chainX f L x (m + 1), f (chainX f L x m)) ∈ L) :
    f (chainX f L x L.length) ∉ L.map Prod.snd := by
  intro hmem_last
  let S : Finset ℕ := Finset.range (L.length + 1)
  let T : Finset ℕ := (L.map Prod.snd).toFinset
  have hsub : S.image (fun i => f (chainX f L x i)) ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi' : i ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine List.mem_toFinset.mpr ?_
    rcases Nat.lt_or_eq_of_le hi' with hilt | rfl
    · exact List.mem_map.mpr ⟨(chainX f L x (i + 1), f (chainX f L x i)), hchain i hilt, rfl⟩
    · exact hmem_last
  have hinj : Set.InjOn (fun i => f (chainX f L x i)) S := by
    intro i hi j hj heq
    dsimp only at heq
    have hi' : i ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hxeq : chainX f L x i = chainX f L x j := hf heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim (chainX_ne_of_lt hf hnd hx hchain hij hj' hxeq)
    · rfl
    · exact False.elim (chainX_ne_of_lt hf hnd hx hchain hji hi' hxeq.symm)
  have hcard : L.length + 1 ≤ L.length := by
    calc
      L.length + 1 = S.card := (Finset.card_range (L.length + 1)).symm
      _ = (S.image (fun i => f (chainX f L x i))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ ≤ (L.map Prod.snd).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  omega

/-- Every node along a matched chain computes the exact same partial function `φ x`. -/
theorem chainX_sem {φ ψ : Numbering} {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hL : ∀ p ∈ L, φ p.1 = ψ p.2) (hfsem : ∀ a : ℕ, φ a = ψ (f a)) :
    ∀ {k : ℕ},
      (∀ m < k, (chainX f L x (m + 1), f (chainX f L x m)) ∈ L) →
      φ (chainX f L x k) = φ x
  | 0, _ => rfl
  | k + 1, hchain => by
    have hstep : φ (chainX f L x (k + 1)) = ψ (f (chainX f L x k)) :=
      hL _ (hchain k (Nat.lt_succ_self k))
    have hprev : φ (chainX f L x k) = φ x :=
      chainX_sem hL hfsem fun m hm => hchain m (Nat.lt_succ_of_lt hm)
    exact hstep.trans ((hfsem (chainX f L x k)).symm.trans hprev)

/-- **Correctness of Bounded-Fuel Chain Chasing (`chaseFwd_spec`):**
Given a partial bijection `L` preserving `φ`/`ψ`, an injective translation `f : φ ≤_1 ψ`, and an
unmatched `x ∉ L.map Prod.fst`, `chaseFwd f L x` returns a fresh `y ∉ L.map Prod.snd` with
`φ x = ψ y`. -/
theorem chaseFwd_spec {φ ψ : Numbering} {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hf : Function.Injective f) (hnd : (L.map Prod.fst).Nodup)
    (hx : x ∉ L.map Prod.fst) (hL : ∀ p ∈ L, φ p.1 = ψ p.2)
    (hfsem : ∀ a : ℕ, φ a = ψ (f a)) :
    chaseFwd f L x ∉ L.map Prod.snd ∧ φ x = ψ (chaseFwd f L x) := by
  dsimp only [chaseFwd]
  rcases chaseState_trichotomy f L x L.length with
    ⟨y, x', hst, hnot, j, _, rfl, hchain⟩ | ⟨hst, hchain⟩
  · rw [hst]
    refine ⟨hnot, ?_⟩
    exact (chainX_sem hL hfsem hchain).symm.trans (hfsem (chainX f L x j))
  · rw [hst]
    refine ⟨chainX_not_mem_at_length hf hnd hx hchain, ?_⟩
    exact (chainX_sem hL hfsem hchain).symm.trans (hfsem (chainX f L x L.length))

/-- `chaseStep f` is computable whenever `f` is computable. -/
theorem computable_chaseStep {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : List (ℕ × ℕ) × (Option ℕ × ℕ) => chaseStep f p.1 p.2) := by
  have hfx : Computable (fun p : List (ℕ × ℕ) × (Option ℕ × ℕ) => f p.2.2) :=
    hf.comp (Computable.snd.comp Computable.snd)
  have hlookup : Computable (fun p : List (ℕ × ℕ) × (Option ℕ × ℕ) =>
      lookupSnd p.1 (f p.2.2)) :=
    computable₂_lookupSnd.comp Computable.fst hfx
  have hnone_br := Computable.option_casesOn hlookup
    ((Computable.option_some.comp hfx).pair (Computable.snd.comp Computable.snd))
    ((Computable.const none).pair Computable.snd).to₂
  have hoc := Computable.option_casesOn (Computable.fst.comp Computable.snd) hnone_br
    ((Computable.option_some.comp Computable.snd).pair
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  refine hoc.of_eq fun ⟨L, ⟨o, x⟩⟩ => ?_
  cases o with
  | some y => rfl
  | none =>
    dsimp only [chaseStep]
    cases lookupSnd L (f x) <;> rfl

/-- `chaseState f` is computable whenever `f` is computable. -/
theorem computable_chaseState {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => chaseState f q.1.1 q.1.2 q.2) := by
  have hbase : Computable (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => ((none : Option ℕ), q.1.2)) :=
    (Computable.const none).pair (Computable.snd.comp Computable.fst)
  have hstep : Computable₂ (fun (q : (List (ℕ × ℕ) × ℕ) × ℕ) (kih : ℕ × (Option ℕ × ℕ)) =>
      chaseStep f q.1.1 kih.2) :=
    ((computable_chaseStep hf).comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd))).to₂
  have hrec := Computable.nat_rec Computable.snd hbase hstep
  refine hrec.of_eq fun ⟨⟨L, x⟩, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [chaseState] at ih ⊢
    rw [ih]

/-- `chaseFwd f` is computable whenever `f` is computable. -/
theorem computable_chaseFwd {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (chaseFwd f) := by
  have hst : Computable (fun p : List (ℕ × ℕ) × ℕ => chaseState f p.1 p.2 p.1.length) :=
    (computable_chaseState hf).comp (Computable.id.pair (Computable.list_length.comp Computable.fst))
  have hoc := Computable.option_casesOn (Computable.fst.comp hst)
    (hf.comp (Computable.snd.comp hst)) Computable.snd.to₂
  refine hoc.of_eq fun ⟨L, x⟩ => ?_
  dsimp only [chaseFwd]
  cases chaseState f L x L.length with
  | mk o x' => cases o <;> rfl

/-! ## Section 2: Effective Back-and-Forth Stage Construction & Effective Cantor–Schröder–Bernstein -/

/-- One back-and-forth stage `n`: ensures `n` is covered on the left (via `chaseFwd f`) and then
ensures `n` is covered on the right (via `chaseFwd g` on the swapped association list). -/
def stageStep (f g : ℕ → ℕ) (L : List (ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ) :=
  let L₁ :=
    match lookupFst L n with
    | some _ => L
    | none => (n, chaseFwd f L n) :: L
  match lookupSnd L₁ n with
  | some _ => L₁
  | none => (chaseFwd g (L₁.map Prod.swap) n, n) :: L₁

/-- The cumulative finite partial bijection built after `n` back-and-forth stages. -/
def stageList (f g : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => stageStep f g (stageList f g n) n

/-- Forward map of the effective Cantor–Schröder–Bernstein bijection. -/
def csbMap (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (lookupFst (stageList f g (x + 1)) x).getD 0

/-- Inverse map of the effective Cantor–Schröder–Bernstein bijection. -/
def csbInv (f g : ℕ → ℕ) (y : ℕ) : ℕ :=
  (lookupSnd (stageList f g (y + 1)) y).getD 0

/-- Stage invariant maintained by `stageList f g n`: nodup domain and codomain, semantic
preservation `φ p.1 = ψ p.2`, and complete coverage of `{0, ..., n - 1}` on both sides. -/
def StageInv (φ ψ : Numbering) (L : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  (L.map Prod.fst).Nodup ∧
  (L.map Prod.snd).Nodup ∧
  (∀ p ∈ L, φ p.1 = ψ p.2) ∧
  (∀ k < n, k ∈ L.map Prod.fst) ∧
  (∀ k < n, k ∈ L.map Prod.snd)

/-- Every entry of `L` remains an entry of `stageStep f g L n`. -/
theorem mem_stageStep_of_mem (f g : ℕ → ℕ) (L : List (ℕ × ℕ)) (n : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ L) : p ∈ stageStep f g L n := by
  dsimp only [stageStep]
  have h1 : p ∈ match lookupFst L n with | some _ => L | none => (n, chaseFwd f L n) :: L := by
    cases lookupFst L n
    · exact List.mem_cons_of_mem _ hp
    · exact hp
  generalize hL₁ :
    (match lookupFst L n with | some _ => L | none => (n, chaseFwd f L n) :: L) = L₁ at h1 ⊢
  cases lookupSnd L₁ n
  · exact List.mem_cons_of_mem _ h1
  · exact h1

/-- `stageStep f g L n` preserves `StageInv` and advances coverage from `n` to `n + 1`. -/
theorem stageStep_preserves_inv {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y))
    {L : List (ℕ × ℕ)} {n : ℕ} (hinv : StageInv φ ψ L n) :
    StageInv φ ψ (stageStep f g L n) (n + 1) := by
  rcases hinv with ⟨hnd1, hnd2, hsem, hcov1, hcov2⟩
  dsimp only [stageStep]
  have hL₁ :
      let L₁ := match lookupFst L n with | some _ => L | none => (n, chaseFwd f L n) :: L
      (L₁.map Prod.fst).Nodup ∧ (L₁.map Prod.snd).Nodup ∧
      (∀ p ∈ L₁, φ p.1 = ψ p.2) ∧
      (∀ k < n + 1, k ∈ L₁.map Prod.fst) ∧
      (∀ k < n, k ∈ L₁.map Prod.snd) := by
    cases hl : lookupFst L n with
    | some y =>
      refine ⟨hnd1, hnd2, hsem, ?_, hcov2⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
      · exact hcov1 k hkn
      · exact List.mem_map.mpr ⟨(k, y), lookupFst_mem hl, rfl⟩
    | none =>
      have hn_not : n ∉ L.map Prod.fst := lookupFst_eq_none_iff.mp hl
      have hch := chaseFwd_spec hf hnd1 hn_not hsem hfsem
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hnd1, hn_not]
      · simp [hnd2, hch.1]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hch.2
        · exact hsem p hp'
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
        · exact List.mem_cons_of_mem _ (hcov1 k hkn)
        · exact List.mem_cons_self
      · intro k hk
        exact List.mem_cons_of_mem _ (hcov2 k hk)
  generalize hL₁def :
    (match lookupFst L n with | some _ => L | none => (n, chaseFwd f L n) :: L) = L₁ at hL₁ ⊢
  rcases hL₁ with ⟨h1nd1, h1nd2, h1sem, h1cov1, h1cov2⟩
  cases hr : lookupSnd L₁ n with
  | some x =>
    refine ⟨h1nd1, h1nd2, h1sem, h1cov1, ?_⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
    · exact h1cov2 k hkn
    · exact List.mem_map.mpr ⟨(x, k), lookupSnd_mem hr, rfl⟩
  | none =>
    have hn_not : n ∉ L₁.map Prod.snd := lookupSnd_eq_none_iff.mp hr
    have hsw_nd : ((L₁.map Prod.swap).map Prod.fst).Nodup := by
      simpa [List.map_map, Function.comp_def] using h1nd2
    have hsw_not : n ∉ (L₁.map Prod.swap).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hn_not
    have hsw_sem : ∀ p ∈ L₁.map Prod.swap, ψ p.1 = φ p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact (h1sem q hq).symm
    have hch := chaseFwd_spec (φ := ψ) (ψ := φ) hg hsw_nd hsw_not hsw_sem hgsem
    have hch_not : chaseFwd g (L₁.map Prod.swap) n ∉ L₁.map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hch.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [h1nd1, hch_not]
    · simp [h1nd2, hn_not]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hch.2.symm
      · exact h1sem p hp'
    · intro k hk
      exact List.mem_cons_of_mem _ (h1cov1 k hk)
    · intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
      · exact List.mem_cons_of_mem _ (h1cov2 k hkn)
      · exact List.mem_cons_self

/-- `stageList f g n` satisfies `StageInv φ ψ (stageList f g n) n` for every `n`. -/
theorem stageList_inv {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) :
    ∀ n : ℕ, StageInv φ ψ (stageList f g n) n
  | 0 => ⟨List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h),
      (fun _ h => (Nat.not_lt_zero _ h).elim), (fun _ h => (Nat.not_lt_zero _ h).elim)⟩
  | n + 1 => stageStep_preserves_inv hf hg hfsem hgsem (stageList_inv hf hg hfsem hgsem n)

/-- `stageList f g` is monotone under list inclusion: pairs matched by stage `m` stay matched at
every later stage `n ≥ m`. -/
theorem stageList_mono (f g : ℕ → ℕ) :
    ∀ {m n : ℕ}, m ≤ n → ∀ p ∈ stageList f g m, p ∈ stageList f g n := by
  intro m n hmn
  induction hmn with
  | refl => intro p hp; exact hp
  | @step k _ ih =>
    intro p hp
    exact mem_stageStep_of_mem f g (stageList f g k) k (ih p hp)

/-- `(x, csbMap f g x)` is present in `stageList f g (x + 1)`. -/
theorem csbMap_mem_stageList {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) (x : ℕ) :
    (x, csbMap f g x) ∈ stageList f g (x + 1) := by
  rcases stageList_inv hf hg hfsem hgsem (x + 1) with ⟨hnd1, _, _, hcov1, _⟩
  rcases List.mem_map.mp (hcov1 x (Nat.lt_succ_self x)) with ⟨⟨a, b⟩, hab, hax⟩
  dsimp only at hax
  subst hax
  have hlook : lookupFst (stageList f g (a + 1)) a = some b :=
    lookupFst_eq_some_of_mem hnd1 hab
  have hval : csbMap f g a = b := by simp [csbMap, hlook]
  rwa [hval]

/-- `(csbInv f g y, y)` is present in `stageList f g (y + 1)`. -/
theorem csbInv_mem_stageList {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) (y : ℕ) :
    (csbInv f g y, y) ∈ stageList f g (y + 1) := by
  rcases stageList_inv hf hg hfsem hgsem (y + 1) with ⟨_, hnd2, _, _, hcov2⟩
  rcases List.mem_map.mp (hcov2 y (Nat.lt_succ_self y)) with ⟨⟨a, b⟩, hab, hby⟩
  dsimp only at hby
  subst hby
  have hlook : lookupSnd (stageList f g (b + 1)) b = some a :=
    lookupSnd_eq_some_of_mem hnd2 hab
  have hval : csbInv f g b = a := by simp [csbInv, hlook]
  rwa [hval]

/-- `csbInv f g` is a left inverse of `csbMap f g`. -/
theorem csbMap_left_inv {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) (x : ℕ) :
    csbInv f g (csbMap f g x) = x := by
  let y := csbMap f g x
  let m := max (x + 1) (y + 1)
  have h1 : (x, y) ∈ stageList f g m :=
    stageList_mono f g (le_max_left _ _) _ (csbMap_mem_stageList hf hg hfsem hgsem x)
  have h2 : (csbInv f g y, y) ∈ stageList f g m :=
    stageList_mono f g (le_max_right _ _) _ (csbInv_mem_stageList hf hg hfsem hgsem y)
  have hnd2 := (stageList_inv hf hg hfsem hgsem m).2.1
  exact pair_eq_of_snd_nodup hnd2 h2 h1

/-- `csbInv f g` is a right inverse of `csbMap f g`. -/
theorem csbMap_right_inv {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) (y : ℕ) :
    csbMap f g (csbInv f g y) = y := by
  let x := csbInv f g y
  let m := max (x + 1) (y + 1)
  have h1 : (x, csbMap f g x) ∈ stageList f g m :=
    stageList_mono f g (le_max_left _ _) _ (csbMap_mem_stageList hf hg hfsem hgsem x)
  have h2 : (x, y) ∈ stageList f g m :=
    stageList_mono f g (le_max_right _ _) _ (csbInv_mem_stageList hf hg hfsem hgsem y)
  have hnd1 := (stageList_inv hf hg hfsem hgsem m).1
  exact pair_eq_of_fst_nodup hnd1 h1 h2

/-- `csbMap f g` preserves numbering semantics: `φ x = ψ (csbMap f g x)` for all `x`. -/
theorem csbMap_preserves_sem {φ ψ : Numbering} {f g : ℕ → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsem : ∀ x : ℕ, φ x = ψ (f x)) (hgsem : ∀ y : ℕ, ψ y = φ (g y)) (x : ℕ) :
    φ x = ψ (csbMap f g x) :=
  (stageList_inv hf hg hfsem hgsem (x + 1)).2.2.1 _ (csbMap_mem_stageList hf hg hfsem hgsem x)

/-- `stageStep f g` is computable whenever `f` and `g` are computable. -/
theorem computable₂_stageStep {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable₂ (stageStep f g) := by
  have hL₁ : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      match lookupFst p.1 p.2 with
      | some _ => p.1
      | none => (p.2, chaseFwd f p.1 p.2) :: p.1) := by
    have hch : Computable (fun p : List (ℕ × ℕ) × ℕ => chaseFwd f p.1 p.2) :=
      computable_chaseFwd hf
    have hcons : Computable (fun p : List (ℕ × ℕ) × ℕ => (p.2, chaseFwd f p.1 p.2) :: p.1) :=
      Computable.list_cons.comp (Computable.snd.pair hch) Computable.fst
    have hoc := Computable.option_casesOn computable₂_lookupFst hcons
      (Computable.fst.comp Computable.fst).to₂
    refine hoc.of_eq fun ⟨L, n⟩ => ?_
    cases lookupFst L n <;> rfl
  have hch2 : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      chaseFwd g ((match lookupFst p.1 p.2 with
        | some _ => p.1
        | none => (p.2, chaseFwd f p.1 p.2) :: p.1).map Prod.swap) p.2) :=
    (computable_chaseFwd hg).comp (computable_map_swap.comp hL₁) Computable.snd
  have hcons2 : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      (chaseFwd g ((match lookupFst p.1 p.2 with
        | some _ => p.1
        | none => (p.2, chaseFwd f p.1 p.2) :: p.1).map Prod.swap) p.2, p.2) ::
        (match lookupFst p.1 p.2 with
          | some _ => p.1
          | none => (p.2, chaseFwd f p.1 p.2) :: p.1)) :=
    Computable.list_cons.comp (hch2.pair Computable.snd) hL₁
  have hoc2 := Computable.option_casesOn
    (computable₂_lookupSnd.comp hL₁ Computable.snd) hcons2
    (hL₁.comp Computable.fst).to₂
  refine hoc2.of_eq fun ⟨L, n⟩ => ?_
  dsimp only [stageStep]
  generalize (match lookupFst L n with | some _ => L | none => (n, chaseFwd f L n) :: L) = L₁
  cases lookupSnd L₁ n <;> rfl

/-- `stageList f g` is computable whenever `f` and `g` are computable. -/
theorem computable_stageList {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (stageList f g) := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const ([] : List (ℕ × ℕ)))
    ((computable₂_stageStep hf hg).comp
      (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id, stageList] at ih ⊢
    rw [ih]

/-- `csbMap f g` is computable whenever `f` and `g` are computable. -/
theorem computable_csbMap {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (csbMap f g) := by
  have hlook : Computable (fun x : ℕ => lookupFst (stageList f g (x + 1)) x) :=
    computable₂_lookupFst.comp ((computable_stageList hf hg).comp Computable.succ) Computable.id
  exact Computable.option_getD hlook (Computable.const 0)

/-- `csbInv f g` is computable whenever `f` and `g` are computable. -/
theorem computable_csbInv {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (csbInv f g) := by
  have hlook : Computable (fun y : ℕ => lookupSnd (stageList f g (y + 1)) y) :=
    computable₂_lookupSnd.comp ((computable_stageList hf hg).comp Computable.succ) Computable.id
  exact Computable.option_getD hlook (Computable.const 0)

/-- **Effective Cantor–Schröder–Bernstein Theorem for Numberings (`effective_cantor_schroeder_bernstein`):**
Two numberings `φ` and `ψ` are recursively isomorphic if and only if they have mutual injective
(`1–1`) computable translations. -/
theorem effective_cantor_schroeder_bernstein (φ ψ : Numbering) :
    InjBiTranslatable φ ψ ↔ NumIso φ ψ := by
  constructor
  · rintro ⟨⟨f, hf_comp, hf_inj, hfsem⟩, ⟨g, hg_comp, hg_inj, hgsem⟩⟩
    let e : ℕ ≃ ℕ :=
      ⟨csbMap f g, csbInv f g,
        csbMap_left_inv hf_inj hg_inj hfsem hgsem,
        csbMap_right_inv hf_inj hg_inj hfsem hgsem⟩
    exact ⟨e, computable_csbMap hf_comp hg_comp, computable_csbInv hf_comp hg_comp,
      csbMap_preserves_sem hf_inj hg_inj hfsem hgsem⟩
  · exact NumIso.toInjBiTranslatable

/-! ## Section 3: Flagship Theorem 1 — Rogers' Isomorphism Theorem (1958) -/

/-- **Flagship Theorem 1 — Rogers' Isomorphism Theorem (`rogers58_isomorphism_theorem`):**
Any two acceptable programming systems (Gödel numberings) `φ` and `ψ` are recursively
isomorphic (`NumIso φ ψ`). -/
theorem rogers58_isomorphism_theorem {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) : NumIso φ ψ :=
  (effective_cantor_schroeder_bernstein φ ψ).mp (rogers58_acceptable_injBiTranslatable hφ hψ)

/-- **Rogers' Isomorphism Theorem (Explicit Bijection Form):**
For any two acceptable programming systems `φ` and `ψ`, there exists a computable bijection
`h : ℕ → ℕ` such that `φ e = ψ (h e)` for all `e`. -/
theorem rogers58_isomorphism_theorem_bijective {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) :
    ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧ ∀ e : ℕ, φ e = ψ (h e) :=
  numIso_iff_computable_bijective.mp (rogers58_isomorphism_theorem hφ hψ)

/-- **Complete Isomorphism Characterization of Acceptable Numberings:**
A numbering `φ` is acceptable if and only if `φ` is recursively isomorphic to Mathlib's
canonical `Nat.Partrec.Code` numbering `stdNum`. -/
theorem rogers58_acceptable_iff_numIso_std (φ : Numbering) :
    AcceptableNumbering φ ↔ NumIso φ stdNum := by
  constructor
  · intro hφ
    exact rogers58_isomorphism_theorem hφ stdNum_acceptable
  · intro hiso
    exact acceptable_of_numIso stdNum_acceptable hiso.symm

/-! ## Section 4: Flagship Theorem 2 — Sharpness & Non-Acceptable Numberings -/

/-- **Non-Acceptable Witness 1 (`nonCompNum`):** Interleaves a diagonal-halting indicator
(at even indices `2 * k`) with all of `stdNum` (at odd indices `2 * k + 1`). Every individual
function `nonCompNum e` is partial computable and `CoversPartrec nonCompNum` holds, yet
`HasUniversalEval nonCompNum` fails. -/
noncomputable def nonCompNum (e : ℕ) : ℕ →. ℕ :=
  if e % 2 = 0 then
    @ite _ (stdNum (e / 2) (e / 2)).Dom (Classical.propDecidable _)
      (fun _ => Part.some 1) (fun _ => Part.some 0)
  else
    stdNum (e / 2)

/-- Every function enumerated by `nonCompNum` is unary partial computable. -/
theorem nonCompNum_each_partrec (e : ℕ) : Partrec (nonCompNum e) := by
  dsimp only [nonCompNum]
  by_cases hev : e % 2 = 0
  · simp only [hev, ↓reduceIte]
    by_cases hdom : (stdNum (e / 2) (e / 2)).Dom
    · simp only [hdom, ↓reduceIte]
      exact (Computable.const 1).partrec
    · simp only [hdom, ↓reduceIte]
      exact (Computable.const 0).partrec
  · simp only [hev, ↓reduceIte]
    exact stdNum_hasUniversalEval.comp (Computable.const (e / 2)) Computable.id

/-- `nonCompNum` covers every unary partial computable function (at odd indices). -/
theorem nonCompNum_coversPartrec : CoversPartrec nonCompNum := by
  intro f hf
  rcases stdNum_coversPartrec f hf with ⟨k, hk⟩
  refine ⟨2 * k + 1, ?_⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [nonCompNum, hdiv, hk]

/-- `nonCompNum` fails `HasUniversalEval` because evaluating even indices at `0` would decide the
diagonal halting problem for `stdNum`. -/
theorem nonCompNum_not_hasUniversalEval : ¬ HasUniversalEval nonCompNum := by
  intro heval
  let hpart : ℕ →. ℕ := fun k => nonCompNum (2 * k) 0
  have hp : Partrec hpart :=
    heval.comp (Primrec.nat_double.to_comp.of_eq fun k => by omega) (Computable.const 0)
  let htot : ℕ → ℕ := fun k => @ite _ (stdNum k k).Dom (Classical.propDecidable _) 1 0
  have hcomp : Computable htot := by
    refine hp.of_eq_tot fun k => ?_
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    dsimp only [hpart, nonCompNum, htot]
    simp only [hev, ↓reduceIte, hdiv]
    by_cases hdom : (stdNum k k).Dom <;> simp [hdom]
  have hpred : ComputablePred fun k => (stdNum k k).Dom := by
    have heq1 : Computable (fun k : ℕ => decide (htot k = 1)) :=
      ((Primrec.eq (α := ℕ)).computablePred.decide.comp
        (hcomp.pair (Computable.const 1))).of_eq fun _ => rfl
    refine ComputablePred.computable_iff.mpr ⟨fun k => decide (htot k = 1), heq1, ?_⟩
    funext k
    refine propext ?_
    dsimp only [htot]
    by_cases h : (stdNum k k).Dom <;> simp [h]
  exact rogers58_diag_halting_undecidable stdNum_acceptable hpred

/-- `nonCompNum` is not an acceptable numbering (showing `HasUniversalEval` is indispensable). -/
theorem nonCompNum_not_acceptable : ¬ AcceptableNumbering nonCompNum :=
  fun h => nonCompNum_not_hasUniversalEval h.universal_eval

/-- **Non-Acceptable Witness 2 (`constNum`):** Enumerates all constant functions with built-in
redundant pairing (`e.unpair.1`). Satisfies `HasUniversalEval` and `HasSmn`, yet fails
`CoversPartrec`. -/
def constNum : Numbering :=
  fun e _ => Part.some e.unpair.1

/-- `constNum` has a universal partial computable evaluator. -/
theorem constNum_hasUniversalEval : HasUniversalEval constNum :=
  ((Computable.fst.comp Computable.unpair).comp Computable.fst).partrec

/-- `constNum` satisfies `HasSmn` trivially (`s e a := e`). -/
theorem constNum_hasSmn : HasSmn constNum :=
  ⟨fun e _ => e, Computable.fst, fun _ _ _ => rfl⟩

/-- `constNum` fails `CoversPartrec` because the successor function is not constant. -/
theorem constNum_not_coversPartrec : ¬ CoversPartrec constNum := by
  intro hcov
  rcases hcov (fun x => Part.some (x + 1)) Computable.succ.partrec with ⟨e, he⟩
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h0' : e.unpair.1 = 1 := Part.some_inj.mp h0
  have h1' : e.unpair.1 = 2 := Part.some_inj.mp h1
  omega

/-- `constNum` is not an acceptable numbering (showing `CoversPartrec` is indispensable). -/
theorem constNum_not_acceptable : ¬ AcceptableNumbering constNum :=
  fun h => constNum_not_coversPartrec h.covers_partrec

/-- **Non-Acceptable Witness 3 (`noSmnNum`):** Enumerates `x ↦ e + x`. Satisfies
`HasUniversalEval` and injectivity (multiplicity `1`), yet fails `HasSmn`. -/
def noSmnNum : Numbering :=
  fun e x => Part.some (e + x)

/-- `noSmnNum` has a universal partial computable evaluator. -/
theorem noSmnNum_hasUniversalEval : HasUniversalEval noSmnNum :=
  Primrec.nat_add.to_comp.partrec

/-- `noSmnNum` is injective: every function in its range has multiplicity `1`. -/
theorem noSmnNum_injective : Function.Injective noSmnNum := by
  intro e₁ e₂ h
  have h0 := congrFun h 0
  simpa [noSmnNum] using h0

/-- `noSmnNum` fails `HasSmn` because `Nat.pair 0 2 = 4 ≠ 2`. -/
theorem noSmnNum_not_hasSmn : ¬ HasSmn noSmnNum := by
  rintro ⟨s, _, hseq⟩
  have h0 : s 0 0 + 0 = 0 + Nat.pair 0 0 := Part.some_inj.mp (hseq 0 0 0)
  have h2 : s 0 0 + 2 = 0 + Nat.pair 0 2 := Part.some_inj.mp (hseq 0 0 2)
  have hp0 : Nat.pair 0 0 = 0 := by decide
  have hp2 : Nat.pair 0 2 = 4 := by decide
  omega

/-- `noSmnNum` is not an acceptable numbering (showing `HasSmn` is indispensable). -/
theorem noSmnNum_not_acceptable : ¬ AcceptableNumbering noSmnNum :=
  fun h => noSmnNum_not_hasSmn h.has_smn

/-- Predicate asserting that `e` is the smallest index in `stdNum` for the partial function
`stdNum e`. -/
def IsMinimalStdIndex (e : ℕ) : Prop :=
  ∀ j < e, stdNum j ≠ stdNum e

/-- There are arbitrarily large minimal `stdNum` indices (since all constant functions are
distinct). -/
theorem exists_minimalStdIndex_gt (b : ℕ) : ∃ e : ℕ, b < e ∧ IsMinimalStdIndex e := by
  classical
  have hconst_idx : ∀ k : ℕ, ∃ e : ℕ, stdNum e = fun _ => Part.some k :=
    fun k => stdNum_coversPartrec (fun _ => Part.some k) (Computable.const k).partrec
  let m : ℕ → ℕ := fun k => Nat.find (hconst_idx k)
  have hm_spec : ∀ k : ℕ, stdNum (m k) = fun _ => Part.some k :=
    fun k => Nat.find_spec (hconst_idx k)
  have hm_min : ∀ k : ℕ, IsMinimalStdIndex (m k) := by
    intro k j hj hjeq
    exact Nat.find_min (hconst_idx k) hj (hjeq.trans (hm_spec k))
  by_contra hnone
  push Not at hnone
  let S : Finset ℕ := Finset.range (b + 2)
  let T : Finset ℕ := Finset.range (b + 1)
  have hsub : S.image m ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    by_contra hnot
    have hgt : b < m k := by
      have hge : b + 1 ≤ m k := Nat.not_lt.mp (by simpa [T] using hnot)
      omega
    exact hnone (m k) hgt (hm_min k)
  have hinj : Set.InjOn m S := by
    intro k₁ _ k₂ _ heq
    have h1 := congrFun (hm_spec k₁) 0
    have h2 := congrFun (hm_spec k₂) 0
    rw [heq] at h1
    exact Part.some_inj.mp (h1.symm.trans h2)
  have hcard : b + 2 ≤ b + 1 := by
    calc
      b + 2 = S.card := (Finset.card_range (b + 2)).symm
      _ = (S.image m).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = b + 1 := Finset.card_range (b + 1)
  omega

/-- Strictly increasing enumeration of all minimal `stdNum` indices. -/
noncomputable def nthMinimalStdIndex : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    @Nat.find (fun e => nthMinimalStdIndex n < e ∧ IsMinimalStdIndex e)
      (Classical.decPred _) (exists_minimalStdIndex_gt (nthMinimalStdIndex n))

/-- `nthMinimalStdIndex` is strictly increasing. -/
theorem nthMinimalStdIndex_strictMono : StrictMono nthMinimalStdIndex := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp only [nthMinimalStdIndex]
  exact (@Nat.find_spec (fun e => nthMinimalStdIndex n < e ∧ IsMinimalStdIndex e)
    (Classical.decPred _) (exists_minimalStdIndex_gt (nthMinimalStdIndex n))).1

/-- Every value of `nthMinimalStdIndex` is a minimal `stdNum` index. -/
theorem nthMinimalStdIndex_isMinimal : ∀ n : ℕ, IsMinimalStdIndex (nthMinimalStdIndex n)
  | 0 => fun _ h => (Nat.not_lt_zero _ h).elim
  | n + 1 =>
    (@Nat.find_spec (fun e => nthMinimalStdIndex n < e ∧ IsMinimalStdIndex e)
      (Classical.decPred _) (exists_minimalStdIndex_gt (nthMinimalStdIndex n))).2

/-- Every minimal `stdNum` index appears in the range of `nthMinimalStdIndex`. -/
theorem exists_nthMinimalStdIndex_eq {e : ℕ} (he : IsMinimalStdIndex e) :
    ∃ n : ℕ, nthMinimalStdIndex n = e := by
  have hge : ∃ n : ℕ, e ≤ nthMinimalStdIndex n :=
    ⟨e, nthMinimalStdIndex_strictMono.id_le e⟩
  classical
  have hn₀_ge : e ≤ nthMinimalStdIndex (Nat.find hge) := Nat.find_spec hge
  cases hn0 : Nat.find hge with
  | zero =>
    rw [hn0] at hn₀_ge
    have he0 : e = 0 := Nat.eq_zero_of_le_zero hn₀_ge
    exact ⟨0, he0.symm⟩
  | succ k =>
    rw [hn0] at hn₀_ge
    have hk_lt : nthMinimalStdIndex k < e := by
      have hlt : k < Nat.find hge := by omega
      exact Nat.lt_of_not_ge (Nat.find_min hge hlt)
    have hle : nthMinimalStdIndex (k + 1) ≤ e := by
      dsimp only [nthMinimalStdIndex]
      exact @Nat.find_min' (fun e' => nthMinimalStdIndex k < e' ∧ IsMinimalStdIndex e')
        (Classical.decPred _) (exists_minimalStdIndex_gt (nthMinimalStdIndex k)) e ⟨hk_lt, he⟩
    exact ⟨k + 1, le_antisymm hle hn₀_ge⟩

/-- **Non-Acceptable Witness 4 (`uniquePartrecNum`):** A one-one (Friedberg-style) numbering of
ALL unary partial computable functions, where every partial computable function has multiplicity
strictly `1`. Fails Rogers' Padding Lemma and hence fails acceptability. -/
noncomputable def uniquePartrecNum : Numbering :=
  fun n => stdNum (nthMinimalStdIndex n)

/-- Every function enumerated by `uniquePartrecNum` is partial computable. -/
theorem uniquePartrecNum_each_partrec (n : ℕ) : Partrec (uniquePartrecNum n) :=
  stdNum_hasUniversalEval.comp (Computable.const (nthMinimalStdIndex n)) Computable.id

/-- `uniquePartrecNum` covers every unary partial computable function. -/
theorem uniquePartrecNum_coversPartrec : CoversPartrec uniquePartrecNum := by
  intro f hf
  classical
  have hex := stdNum_coversPartrec f hf
  let e := Nat.find hex
  have he_spec : stdNum e = f := Nat.find_spec hex
  have he_min : IsMinimalStdIndex e := fun j hj hjeq =>
    Nat.find_min hex hj (hjeq.trans he_spec)
  rcases exists_nthMinimalStdIndex_eq he_min with ⟨n, hn⟩
  exact ⟨n, by simp [uniquePartrecNum, hn, he_spec]⟩

/-- `uniquePartrecNum` is injective: every partial computable function has a unique index. -/
theorem uniquePartrecNum_injective : Function.Injective uniquePartrecNum := by
  intro n₁ n₂ h
  have h1 := nthMinimalStdIndex_isMinimal n₁
  have h2 := nthMinimalStdIndex_isMinimal n₂
  have heq : nthMinimalStdIndex n₁ = nthMinimalStdIndex n₂ := by
    rcases lt_trichotomy (nthMinimalStdIndex n₁) (nthMinimalStdIndex n₂) with hlt | heq | hgt
    · exact False.elim (h2 _ hlt h)
    · exact heq
    · exact False.elim (h1 _ hgt h.symm)
  exact nthMinimalStdIndex_strictMono.injective heq

/-- `uniquePartrecNum` is not acceptable because it violates Rogers' Padding Lemma (index fibers
are singletons rather than infinite). -/
theorem uniquePartrecNum_not_acceptable : ¬ AcceptableNumbering uniquePartrecNum := by
  intro hacc
  rcases rogers58_padding_lemma hacc with ⟨pad, _, hmono, _, hsem⟩
  have hne : pad 0 0 ≠ pad 0 1 := (hmono 0).injective.ne (by decide)
  have heq : uniquePartrecNum (pad 0 0) = uniquePartrecNum (pad 0 1) :=
    (hsem 0 0).trans (hsem 0 1).symm
  exact hne (uniquePartrecNum_injective heq)

/-- **Strict Separation Family 1 (`singleConstNum`):** Multiplicity-`1` computable numbering of
all constant functions (`e ↦ const e`). -/
def singleConstNum : Numbering :=
  fun e _ => Part.some e

/-- **Strict Separation Family 2 (`dup0ConstNum`):** Computable numbering repeating ONLY
`const 0` twice (at `0` and `1`) and every `const (k + 1)` once (at `k + 2`). -/
def dup0ConstNum : Numbering :=
  fun e _ => Part.some (e - 1)

/-- **Strict Separation Family 3 (`infPad0ConstNum`):** Computable numbering repeating
`const 0` infinitely often (at all even indices) and every `const (k + 1)` once (at `2 * k + 1`). -/
def infPad0ConstNum : Numbering :=
  fun e _ => if e % 2 = 0 then Part.some 0 else Part.some (e / 2 + 1)

/-- `singleConstNum` has a universal partial computable evaluator. -/
theorem singleConstNum_hasUniversalEval : HasUniversalEval singleConstNum :=
  Computable.fst.partrec

/-- `dup0ConstNum` has a universal partial computable evaluator. -/
theorem dup0ConstNum_hasUniversalEval : HasUniversalEval dup0ConstNum :=
  (Computable.pred.comp Computable.fst).partrec

/-- `infPad0ConstNum` has a universal partial computable evaluator. -/
theorem infPad0ConstNum_hasUniversalEval : HasUniversalEval infPad0ConstNum := by
  have hbodd : Computable (fun p : ℕ × ℕ => p.1.bodd) :=
    Computable.nat_bodd.comp Computable.fst
  have hdiv2 : Computable (fun p : ℕ × ℕ => p.1.div2 + 1) :=
    Computable.succ.comp (Computable.nat_div2.comp Computable.fst)
  have hfn : Computable (fun p : ℕ × ℕ => if p.1 % 2 = 0 then 0 else p.1 / 2 + 1) := by
    refine (Computable.cond hbodd hdiv2 (Computable.const 0)).of_eq fun ⟨e, _⟩ => ?_
    have hbit : e.bodd.toNat + 2 * e.div2 = e := Nat.bodd_add_div2 e
    cases hb : e.bodd with
    | false =>
      simp only [hb, Bool.toNat_false, zero_add] at hbit
      have hmod : e % 2 = 0 := by omega
      simp [hmod]
    | true =>
      simp only [hb, Bool.toNat_true] at hbit
      have hmod : e % 2 ≠ 0 := by omega
      have hdiv : e.div2 = e / 2 := by omega
      simp [hmod, hdiv]
  refine hfn.partrec.of_eq fun ⟨e, _⟩ => ?_
  change Part.some (if e % 2 = 0 then 0 else e / 2 + 1) = infPad0ConstNum e _
  dsimp only [infPad0ConstNum]
  split_ifs <;> rfl

/-- `singleConstNum` and `dup0ConstNum` are mutually computably translatable, and
`singleConstNum` even translates injectively into `dup0ConstNum`. -/
theorem singleConstNum_biTranslatable_dup0ConstNum :
    InjTranslatable singleConstNum dup0ConstNum ∧ Translatable dup0ConstNum singleConstNum := by
  refine ⟨⟨fun e => e + 1, Computable.succ, Nat.succ_injective, fun e => ?_⟩,
    ⟨fun e => e - 1, Computable.pred, fun e => ?_⟩⟩
  · funext x
    simp [singleConstNum, dup0ConstNum]
  · funext x
    simp [singleConstNum, dup0ConstNum]

/-- `dup0ConstNum` cannot injectively translate into `singleConstNum` (indices `0` and `1` collide
onto the unique index `0` of `const 0`), so `¬ NumIso singleConstNum dup0ConstNum`. -/
theorem dup0ConstNum_not_injTranslatable_singleConstNum :
    ¬ InjTranslatable dup0ConstNum singleConstNum := by
  rintro ⟨t, _, hinj, ht⟩
  have h0 : t 0 = 0 := Part.some_inj.mp (congrFun (ht 0) 0).symm
  have h1 : t 1 = 0 := Part.some_inj.mp (congrFun (ht 1) 0).symm
  have h01 : (0 : ℕ) = 1 := hinj (h0.trans h1.symm)
  omega

/-- `dup0ConstNum` and `infPad0ConstNum` are mutually computably translatable. -/
theorem dup0ConstNum_biTranslatable_infPad0ConstNum :
    BiTranslatable dup0ConstNum infPad0ConstNum := by
  refine ⟨⟨fun e => match e with | 0 => 0 | 1 => 2 | k + 2 => 2 * k + 1, ?_, fun e => ?_⟩,
    ⟨fun e => if e % 2 = 0 then 0 else e / 2 + 2, ?_, fun e => ?_⟩⟩
  · have h2k1 : Computable₂ (fun (_ : ℕ × ℕ) (k : ℕ) => 2 * k + 1) :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1)).to_comp
    have hcases := Computable.nat_casesOn (α := ℕ) Computable.id (Computable.const 0)
      (Computable.nat_casesOn (α := ℕ × ℕ) Computable.snd (Computable.const 2) h2k1).to₂
    refine hcases.of_eq fun e => ?_
    rcases e with _ | _ | k <;> rfl
  · funext x
    rcases e with _ | _ | k
    · simp [dup0ConstNum, infPad0ConstNum]
    · simp [dup0ConstNum, infPad0ConstNum]
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [dup0ConstNum, infPad0ConstNum, hdiv]
  · have hbodd : Computable (fun e : ℕ => e.bodd) := Computable.nat_bodd
    have hodd_br : Computable (fun e : ℕ => e.div2 + 2) :=
      Computable.succ.comp (Computable.succ.comp Computable.nat_div2)
    refine (Computable.cond hbodd hodd_br (Computable.const 0)).of_eq fun e => ?_
    have hbit : e.bodd.toNat + 2 * e.div2 = e := Nat.bodd_add_div2 e
    cases hb : e.bodd with
    | false =>
      simp only [hb, Bool.toNat_false, zero_add] at hbit
      have hmod : e % 2 = 0 := by omega
      simp [hmod]
    | true =>
      simp only [hb, Bool.toNat_true] at hbit
      have hmod : e % 2 ≠ 0 := by omega
      have hdiv : e.div2 = e / 2 := by omega
      simp [hmod, hdiv]
  · funext x
    by_cases hmod : e % 2 = 0
    · simp [dup0ConstNum, infPad0ConstNum, hmod]
    · simp [dup0ConstNum, infPad0ConstNum, hmod]

/-- `infPad0ConstNum` cannot injectively translate into `dup0ConstNum` because `const 0` has
indices `0, 2, 4` in `infPad0ConstNum` but only `{0, 1}` in `dup0ConstNum`. -/
theorem infPad0ConstNum_not_injTranslatable_dup0ConstNum :
    ¬ InjTranslatable infPad0ConstNum dup0ConstNum := by
  rintro ⟨t, _, hinj, ht⟩
  have hle : ∀ k : ℕ, t (2 * k) ≤ 1 := by
    intro k
    have hev : (2 * k) % 2 = 0 := by omega
    have h0 : (0 : ℕ) = t (2 * k) - 1 := by
      have := congrFun (ht (2 * k)) 0
      simpa [infPad0ConstNum, dup0ConstNum, hev] using this
    omega
  have h0 : t 0 ≤ 1 := hle 0
  have h1 : t 2 ≤ 1 := hle 1
  have h2 : t 4 ≤ 1 := hle 2
  have hne01 : t 0 ≠ t 2 := hinj.ne (by decide)
  have hne02 : t 0 ≠ t 4 := hinj.ne (by decide)
  have hne12 : t 2 ≠ t 4 := hinj.ne (by decide)
  omega

/-- **Flagship Theorem 2 — Sharpness & Non-Acceptable Numberings (`rogers58_sharpness_and_separations`):**
Synthesizes the indispensability of all three acceptability axioms (`HasUniversalEval`,
`CoversPartrec`, `HasSmn`), the failure of acceptability for one-one numberings of all partial
computable functions (`uniquePartrecNum`), and the strict separation of `BiTranslatable` from
`InjBiTranslatable` and `NumIso` across three mutually translatable computable numberings
(`singleConstNum`, `dup0ConstNum`, `infPad0ConstNum`). -/
theorem rogers58_sharpness_and_separations :
    (CoversPartrec nonCompNum ∧ ¬ HasUniversalEval nonCompNum ∧ ¬ AcceptableNumbering nonCompNum) ∧
    (HasUniversalEval constNum ∧ HasSmn constNum ∧ ¬ CoversPartrec constNum ∧
      ¬ AcceptableNumbering constNum) ∧
    (HasUniversalEval noSmnNum ∧ Function.Injective noSmnNum ∧ ¬ HasSmn noSmnNum ∧
      ¬ AcceptableNumbering noSmnNum) ∧
    (CoversPartrec uniquePartrecNum ∧ Function.Injective uniquePartrecNum ∧
      ¬ AcceptableNumbering uniquePartrecNum) ∧
    (BiTranslatable singleConstNum dup0ConstNum ∧ ¬ NumIso singleConstNum dup0ConstNum) ∧
    (BiTranslatable dup0ConstNum infPad0ConstNum ∧ ¬ NumIso dup0ConstNum infPad0ConstNum) ∧
    (BiTranslatable singleConstNum infPad0ConstNum ∧ ¬ NumIso singleConstNum infPad0ConstNum) := by
  have hbi12 : BiTranslatable singleConstNum dup0ConstNum :=
    ⟨singleConstNum_biTranslatable_dup0ConstNum.1.toTranslatable,
      singleConstNum_biTranslatable_dup0ConstNum.2⟩
  have hbi23 : BiTranslatable dup0ConstNum infPad0ConstNum :=
    dup0ConstNum_biTranslatable_infPad0ConstNum
  have hbi13 : BiTranslatable singleConstNum infPad0ConstNum := hbi12.trans hbi23
  refine ⟨⟨nonCompNum_coversPartrec, nonCompNum_not_hasUniversalEval, nonCompNum_not_acceptable⟩,
    ⟨constNum_hasUniversalEval, constNum_hasSmn, constNum_not_coversPartrec,
      constNum_not_acceptable⟩,
    ⟨noSmnNum_hasUniversalEval, noSmnNum_injective, noSmnNum_not_hasSmn,
      noSmnNum_not_acceptable⟩,
    ⟨uniquePartrecNum_coversPartrec, uniquePartrecNum_injective,
      uniquePartrecNum_not_acceptable⟩,
    ⟨hbi12, fun h => dup0ConstNum_not_injTranslatable_singleConstNum h.toInjBiTranslatable.2⟩,
    ⟨hbi23, fun h => infPad0ConstNum_not_injTranslatable_dup0ConstNum h.toInjBiTranslatable.2⟩,
    ⟨hbi13, fun h => infPad0ConstNum_not_injTranslatable_dup0ConstNum
      (h.toInjBiTranslatable.2.trans singleConstNum_biTranslatable_dup0ConstNum.1)⟩⟩

/-! ## Section 5: Kernel-Verified Concrete Witnesses (`rfl` / `decide`) -/

/-- Kernel-verified concrete monotonicity witness for syntactic code padding `stdCodePad` on
`Nat.Partrec.Code.zero`: strictly increasing Gödel numbers across `k = 0, 1, 2, 3`. -/
theorem concrete_stdCodePad_strictMono_witness :
    Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 0) <
      Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 1) ∧
    Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 1) <
      Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 2) ∧
    Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 2) <
      Nat.Partrec.Code.encodeCode (stdCodePad Nat.Partrec.Code.zero 3) := by
  decide

/-- Kernel-verified concrete witness of the effective Cantor–Schröder–Bernstein back-and-forth
bijection on crossing injections `f x = x + 1` and `g y = y + 2`, checking explicit finite-prefix
values and exact round-trip invertibility `csbInv f g (csbMap f g k) = k` for `k ∈ {0, 1, 2, 3}`. -/
theorem concrete_csb_backAndForth_witness :
    let f : ℕ → ℕ := fun x => x + 1
    let g : ℕ → ℕ := fun y => y + 2
    csbInv f g (csbMap f g 0) = 0 ∧
    csbInv f g (csbMap f g 1) = 1 ∧
    csbInv f g (csbMap f g 2) = 2 ∧
    csbInv f g (csbMap f g 3) = 3 ∧
    csbMap f g (csbInv f g 0) = 0 ∧
    csbMap f g (csbInv f g 1) = 1 ∧
    csbMap f g (csbInv f g 2) = 2 ∧
    csbMap f g (csbInv f g 3) = 3 ∧
    csbMap f g 0 = 1 ∧ csbMap f g 2 = 0 ∧ csbMap f g 1 = 2 := by
  decide

end PNP.Rogers58
