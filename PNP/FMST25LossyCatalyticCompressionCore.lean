/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BKLS16CatalyticNondetAndHierarchyCore

/-!
# Lossy Catalytic Compression (`FMST '25`): `LCSPACE[s, c, e] = CSPACE[Θ(s + e log c), Θ(c)]`

This module formalizes the lossy catalytic compression theorem of Marten Folkertsma, Ian Mertz,
Florian Speelman, and Quinten Tupker, *Fully Characterizing Lossy Catalytic Computation*, *ITCS 2025*
(`doi:10.4230/LIPIcs.ITCS.2025.50`). Complementary Lean 4 machine definitions for basic catalytic
space appear in `https://github.com/cslib-community/cslib-frontier` (`CatalyticSpace.lean`,
`InPlaceArithmeticCoding.lean`) and are credited without duplication.

## Main Components

1. **Lossy Catalytic Machines & Complexity Classes (`Section 1`):**
   - Defines deterministic catalytic machines `DetCatMachine s c Inp` and halting Hamming-error
     correctness `DecidesLossyOn M e n L` requiring every halting execution on initial tape `τ`
     to halt in an accepting/rejecting absorbing state with `hammingDist σ_halt τ ≤ e`.
   - Defines `InLCSPACE sFn cFn eFn L`, lossless `InCSPACE sFn cFn L`, and non-catalytic
     `InDetSpace sFn L`, together with `detCat_to_bitCatND` and `cspace_to_inCNL` connecting
     lossless logspace catalytic machines directly into `BKLS16`'s `InCNL`.
2. **Forward Simulation `LCSPACE[s, c, e] ⊆ CSPACE[s + Θ(e log c), c]` (`Section 2`):**
   - Uses Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to pick a prime
     `c < p ≤ 2 * c` and stores the `2 * e` Vandermonde moment syndromes over `ZMod p` cleanly.
   - Proves exact injectivity on Hamming balls of radius `e` (`vanderSyndrome_inj_on_ball`) via
     explicit coefficient-list polynomials (`polyFromRoots`) with no `Field` assumption needed.
   - Constructs `recoverOriginalTape` and `lossyToLosslessMachine`, proving
     `fmst25_lcspace_subset_cspace` (`s' = s + 2 * e * Nat.clog 2 (2 * c + 1) + 4`).
3. **Reverse Simulation `CSPACE[s + e * r, c₀] ⊆ LCSPACE[s + 2, c₀ + e * (2^r - 1), e]` (`Section 3`):**
   - Uses `e` blocks of the `[2^r - 1, 2^r - 1 - r, 3]` perfect binary Hamming code
     (`hammingSyndrome`, `hammingDecode`, `errVec`), proving XOR-linearity, `hammingSyndrome`
     recovery of arbitrary `r`-bit target payloads, and ball-center invariance under updates
     (`hammingDecode_xor_errVec`).
   - Proves `fmst25_cspace_subset_lcspace` and `fmst25_dspace_subset_lcspace`: saving `e * r` clean
     bits costs at most `1` bit flip per block on halt (`≤ e` total Hamming distortion).
4. **Super-Constant Collapse Guard & Concrete `c = 8` Overflow Control (`Section 4`):**
   - Proves `fmst25_small_error_lcspace_subset_zpp` (`LCSPACE[O(log n), poly(n), e]` collapses to
     `CNL ⊆ ZPP` whenever `e * log c = O(log n)`) and `fmst25_superconstant_error_collapse_guard`
     (any `CNL`/`ZPP` simulation of `LCSPACE[2, e * (2^r - 1), e]` places `DSPACE(e * r)` in
     `ZPP`).
   - Certifies the `c = 8` witness via kernel `decide`: `e = 1, 2, 3` balls have cardinalities
     `9, 37, 93` (`4, 6, 7` clean bits), while overflowing `4` clean bits at `e' = 2` creates a
     weight-`2` shell of size `28 > 9` and guarantees collisions (`37 > 16`), exhibited explicitly
     on the `[8, 4, 4]` extended Hamming code (`c8_extHamming_overflow_collision`).
-/

namespace PNP.FMST25LossyCatalyticCompressionCore

open scoped BigOperators
open PNP.BKLS16CatalyticNondetAndHierarchyCore

/-! ## Section 1: Lossy Catalytic Machines, Hamming Distance & Classes -/

/-- Hamming distance between two `c`-bit catalytic tapes. -/
def hammingDist {c : Nat} (a b : Fin c → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin c => a i ≠ b i).card

/-- Hamming distance from a tape to itself is `0`. -/
theorem hammingDist_self {c : Nat} (a : Fin c → Bool) : hammingDist a a = 0 := by
  simp [hammingDist]

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {c : Nat} (a b : Fin c → Bool) :
    hammingDist a b = hammingDist b a := by
  simp only [hammingDist]
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance is `0` iff the two tapes are equal. -/
theorem hammingDist_eq_zero_iff {c : Nat} {a b : Fin c → Bool} :
    hammingDist a b = 0 ↔ a = b := by
  simp only [hammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left, not_not, funext_iff]

/-- Hamming distance is bounded above by the tape width `c`. -/
theorem hammingDist_le_width {c : Nat} (a b : Fin c → Bool) :
    hammingDist a b ≤ c := by
  calc
    hammingDist a b ≤ (Finset.univ : Finset (Fin c)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = c := Fintype.card_fin c

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {c : Nat} (a b d : Fin c → Bool) :
    hammingDist a d ≤ hammingDist a b + hammingDist b d := by
  have hsub :
      (Finset.univ.filter fun i : Fin c => a i ≠ d i) ⊆
        (Finset.univ.filter fun i : Fin c => a i ≠ b i) ∪
          (Finset.univ.filter fun i : Fin c => b i ≠ d i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hab : a i = b i
    · right; exact fun hbd => hi (hab.trans hbd)
    · left; exact hab
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- A deterministic catalytic machine with `s` clean bits and `c` catalytic bits. -/
structure DetCatMachine (s c : Nat) (Inp : Type) where
  -- Deterministic one-step transition on `(clean, catalytic)`.
  step : Inp → Fin (2 ^ s) × (Fin c → Bool) → Fin (2 ^ s) × (Fin c → Bool)
  -- Initial clean state.
  start : Fin (2 ^ s)
  -- Halting predicate on clean states.
  halted : Fin (2 ^ s) → Bool
  -- Acceptance predicate on halting clean states.
  accept : Fin (2 ^ s) → Bool

/-- Deterministic `t`-step execution trace starting from configuration `cfg`. -/
def detRun {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp) (x : Inp) :
    Nat → Fin (2 ^ s) × (Fin c → Bool) → Fin (2 ^ s) × (Fin c → Bool)
  | 0, cfg => cfg
  | t + 1, cfg => detRun M x t (M.step x cfg)

/-- Step addition identity for `detRun`. -/
theorem detRun_add {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp) (x : Inp)
    (a b : Nat) (cfg : Fin (2 ^ s) × (Fin c → Bool)) :
    detRun M x (a + b) cfg = detRun M x b (detRun M x a cfg) := by
  induction a generalizing cfg with
  | zero => simp [detRun]
  | succ a ih =>
    rw [Nat.add_right_comm, Nat.add_assoc]
    change detRun M x (a + b) (M.step x cfg) = _
    rw [ih (M.step x cfg)]
    rfl

/-- Appending one transition step at the end of `detRun`. -/
theorem detRun_succ_right {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp) (x : Inp)
    (t : Nat) (cfg : Fin (2 ^ s) × (Fin c → Bool)) :
    detRun M x (t + 1) cfg = M.step x (detRun M x t cfg) := by
  rw [detRun_add]
  rfl

/-- Absorbing property for halting clean states. -/
def DetAbsorbing {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp) (x : Inp) : Prop :=
  ∀ cfg : Fin (2 ^ s) × (Fin c → Bool), M.halted cfg.1 = true → M.step x cfg = cfg

/-- Once halted, an absorbing deterministic catalytic machine remains at that configuration. -/
theorem detRun_halted_const {s c : Nat} {Inp : Type} {M : DetCatMachine s c Inp} {x : Inp}
    (habs : DetAbsorbing M x) {cfg : Fin (2 ^ s) × (Fin c → Bool)} {t t' : Nat}
    (ht : M.halted (detRun M x t cfg).1 = true) (hle : t ≤ t') :
    detRun M x t' cfg = detRun M x t cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [detRun_add]
  induction d with
  | zero => simp [detRun]
  | succ d ih =>
    rw [detRun_succ_right, ih, habs _ ht]

/-- Existence of a minimal halting step when any halting step exists. -/
private theorem detRun_first_halt {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp)
    (x : Inp) (cfg : Fin (2 ^ s) × (Fin c → Bool)) (t : Nat)
    (ht : M.halted (detRun M x t cfg).1 = true) :
    ∃ t₀ ≤ t, M.halted (detRun M x t₀ cfg).1 = true ∧
      ∀ j < t₀, M.halted (detRun M x j cfg).1 = false := by
  have hgen : ∀ k ≤ t, M.halted (detRun M x k cfg).1 = true →
      ∃ t₀ ≤ k, M.halted (detRun M x t₀ cfg).1 = true ∧
        ∀ j < t₀, M.halted (detRun M x j cfg).1 = false := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro _ hk
      by_cases hex : ∃ j < k, M.halted (detRun M x j cfg).1 = true
      · obtain ⟨j, hjk, hjh⟩ := hex
        obtain ⟨t₀, ht₀_le, ht₀_h, ht₀_min⟩ := ih j hjk (by omega) hjh
        exact ⟨t₀, le_trans ht₀_le (le_of_lt hjk), ht₀_h, ht₀_min⟩
      · refine ⟨k, Nat.le_refl k, hk, fun j hj => ?_⟩
        by_contra hnt
        exact hex ⟨j, hj, Bool.eq_true_of_not_eq_false hnt⟩
  exact hgen t (Nat.le_refl t) ht

/-- Lossy catalytic decision on length-`n` words with maximum halting Hamming distortion `e`:
for every initial tape `τ`, computation reaches a halting configuration whose tape differs from
`τ` in at most `e` bits and whose acceptance agrees with `L x`. -/
def DecidesLossyOn {s c : Nat} (M : DetCatMachine s c Word) (e n : Nat) (L : Lang) : Prop :=
  ∀ x : Word, x.length = n →
    DetAbsorbing M x ∧
    ∀ τ : Fin c → Bool, ∃ t : Nat,
      let res := detRun M x t (M.start, τ)
      M.halted res.1 = true ∧
      hammingDist res.2 τ ≤ e ∧
      (M.accept res.1 = true ↔ L x)

/-- Lossy catalytic space `LCSPACE[s(n), c(n), e(n)]`. -/
def InLCSPACE (sFn cFn eFn : Nat → Nat) (L : Lang) : Prop :=
  ∀ n : Nat, ∃ M : DetCatMachine (sFn n) (cFn n) Word, DecidesLossyOn M (eFn n) n L

/-- Exact (lossless) catalytic space `CSPACE[s(n), c(n)] := LCSPACE[s(n), c(n), 0]`. -/
def InCSPACE (sFn cFn : Nat → Nat) (L : Lang) : Prop :=
  InLCSPACE sFn cFn (fun _ => 0) L

/-- Non-catalytic deterministic space `DSPACE[s(n)] := CSPACE[s(n), 0]`. -/
def InDetSpace (sFn : Nat → Nat) (L : Lang) : Prop :=
  InCSPACE sFn (fun _ => 0) L

/-- Zero-error specialization: `LCSPACE[s, c, 0] = CSPACE[s, c]`. -/
theorem fmst25_lcspace_zero_eq_cspace (sFn cFn : Nat → Nat) (L : Lang) :
    InLCSPACE sFn cFn (fun _ => 0) L ↔ InCSPACE sFn cFn L :=
  Iff.rfl

/-- Convert a deterministic catalytic machine into a `BitCatNDMachine` by halting on `M.halted`. -/
def detCatToBitCatND {s c : Nat} {Inp : Type} (M : DetCatMachine s c Inp) :
    BitCatNDMachine s c Inp where
  step x cfg := if M.halted cfg.1 then [] else [M.step x cfg]
  start := M.start
  halted := M.halted
  accept := M.accept

private theorem detCatToBitCatND_reachStep {s c : Nat} {Inp : Type}
    (M : DetCatMachine s c Inp) (x : Inp) (τ : Fin c → Bool) :
    ∀ k u, ReachStep (detCatToBitCatND M) x k (M.start, τ) u →
      u = detRun M x k (M.start, τ) ∧
      ∀ j < k, M.halted (detRun M x j (M.start, τ)).1 = false := by
  intro k
  induction k with
  | zero =>
    intro u h
    cases h
    exact ⟨rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    intro u h
    cases h with
    | @step _ _ v _ hkv hvw =>
      obtain ⟨rfl, hprev⟩ := ih v hkv
      simp only [detCatToBitCatND] at hvw
      by_cases hh : M.halted (detRun M x k (M.start, τ)).1 = true
      · simp [hh] at hvw
      · have hhf : M.halted (detRun M x k (M.start, τ)).1 = false :=
          Bool.eq_false_iff.mpr hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hvw
        refine ⟨hvw.trans (detRun_succ_right M x k _).symm, fun j hj => ?_⟩
        by_cases hjk : j < k
        · exact hprev j hjk
        · have hjeq : j = k := by omega
          rw [hjeq]; exact hhf

private theorem detRun_to_reachStep {s c : Nat} {Inp : Type}
    (M : DetCatMachine s c Inp) (x : Inp) (τ : Fin c → Bool) :
    ∀ k, (∀ j < k, M.halted (detRun M x j (M.start, τ)).1 = false) →
      ReachStep (detCatToBitCatND M) x k (M.start, τ) (detRun M x k (M.start, τ)) := by
  intro k
  induction k with
  | zero => intro _; exact ReachStep.refl _
  | succ k ih =>
    intro hnh
    have hk_reach := ih fun j hj => hnh j (lt_trans hj (Nat.lt_succ_self k))
    have hnhk := hnh k (Nat.lt_succ_self k)
    have hstep : detRun M x (k + 1) (M.start, τ) ∈
        (detCatToBitCatND M).step x (detRun M x k (M.start, τ)) := by
      simp [detCatToBitCatND, hnhk, detRun_succ_right]
    exact ReachStep.step hk_reach hstep

/-- Exact lossless `BitCatNDMachine` embedding: `DecidesLossyOn M 0 n L` implies all four
`RestoresOnHalt`, `CanReachHalt`, completeness, and soundness obligations on length-`n` words. -/
theorem detCat_to_bitCatND_decides {s c n : Nat} (M : DetCatMachine s c Word) (L : Lang)
    (hdec : DecidesLossyOn M 0 n L) :
    ∀ x : Word, x.length = n →
      RestoresOnHalt (detCatToBitCatND M) x ∧
      CanReachHalt (detCatToBitCatND M) x ∧
      (L x → ∀ τ : Fin c → Bool,
        ∃ q, (detCatToBitCatND M).halted q = true ∧
          (detCatToBitCatND M).accept q = true ∧
          Reach (detCatToBitCatND M) x ((detCatToBitCatND M).start, τ) (q, τ)) ∧
      (¬ L x → ∀ (τ : Fin c → Bool) q τ',
        (detCatToBitCatND M).halted q = true →
        Reach (detCatToBitCatND M) x ((detCatToBitCatND M).start, τ) (q, τ') →
        (detCatToBitCatND M).accept q = false) := by
  intro x hx
  obtain ⟨habs, hrun⟩ := hdec x hx
  have hfirst : ∀ τ : Fin c → Bool, ∃ t₀ : Nat,
      let res := detRun M x t₀ (M.start, τ)
      M.halted res.1 = true ∧
      (∀ j < t₀, M.halted (detRun M x j (M.start, τ)).1 = false) ∧
      res.2 = τ ∧
      (M.accept res.1 = true ↔ L x) := by
    intro τ
    obtain ⟨t, ht_h, ht_d, ht_a⟩ := hrun τ
    obtain ⟨t₀, ht₀_le, ht₀_h, ht₀_min⟩ := detRun_first_halt M x (M.start, τ) t ht_h
    have heq : detRun M x t (M.start, τ) = detRun M x t₀ (M.start, τ) :=
      detRun_halted_const habs ht₀_h ht₀_le
    rw [heq] at ht_d ht_a
    have hrest : (detRun M x t₀ (M.start, τ)).2 = τ :=
      hammingDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht_d)
    exact ⟨t₀, ht₀_h, ht₀_min, hrest, ht_a⟩
  have hunique : ∀ (τ : Fin c → Bool) (k : Nat) (q : Fin (2 ^ s)) (σ : Fin c → Bool),
      M.halted q = true →
      ReachStep (detCatToBitCatND M) x k (M.start, τ) (q, σ) →
      σ = τ ∧ (M.accept q = true ↔ L x) := by
    intro τ k q σ hq hstep
    obtain ⟨heq_u, hprev⟩ := detCatToBitCatND_reachStep M x τ k (q, σ) hstep
    obtain ⟨t₀, ht₀_h, ht₀_min, ht₀_r, ht₀_a⟩ := hfirst τ
    have hkt : k = t₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ht₀_min k hlt
        rw [← heq_u] at this
        simp [hq] at this
      · have := hprev t₀ hgt
        simp [ht₀_h] at this
    rw [hkt] at heq_u
    have hqeq : q = (detRun M x t₀ (M.start, τ)).1 := congrArg Prod.fst heq_u
    have hσeq : σ = (detRun M x t₀ (M.start, τ)).2 := congrArg Prod.snd heq_u
    exact ⟨hσeq.trans ht₀_r, by rw [hqeq]; exact ht₀_a⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ q τ' hq ⟨k, hstep⟩
    exact (hunique τ k q τ' hq hstep).1
  · intro τ u ⟨k, hstep⟩
    obtain ⟨rfl, hprev⟩ := detCatToBitCatND_reachStep M x τ k u hstep
    obtain ⟨t₀, ht₀_h, ht₀_min, _, _⟩ := hfirst τ
    have hkt₀ : k ≤ t₀ := by
      by_contra hgt
      have := hprev t₀ (Nat.lt_of_not_ge hgt)
      simp [ht₀_h] at this
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkt₀
    let res := detRun M x t₀ (M.start, τ)
    refine ⟨res.1, res.2, ht₀_h, d, ?_⟩
    have hd_reach : ∀ r, r ≤ d →
        ReachStep (detCatToBitCatND M) x r (detRun M x k (M.start, τ))
          (detRun M x (k + r) (M.start, τ)) := by
      intro r hr
      induction r with
      | zero => simp; exact ReachStep.refl _
      | succ r ih =>
        have hrle : r ≤ d := Nat.le_of_succ_le hr
        have hlt : k + r < t₀ := by omega
        have hnh : M.halted (detRun M x (k + r) (M.start, τ)).1 = false := ht₀_min _ hlt
        have hstep1 : detRun M x (k + (r + 1)) (M.start, τ) ∈
            (detCatToBitCatND M).step x (detRun M x (k + r) (M.start, τ)) := by
          rw [← Nat.add_assoc, detRun_succ_right]
          simp [detCatToBitCatND, hnh]
        exact ReachStep.step (ih hrle) hstep1
    have hf := hd_reach d (Nat.le_refl d)
    rwa [← hd] at hf
  · intro hlx τ
    obtain ⟨t₀, ht₀_h, ht₀_min, ht₀_r, ht₀_a⟩ := hfirst τ
    let res := detRun M x t₀ (M.start, τ)
    refine ⟨res.1, ht₀_h, ht₀_a.mpr hlx, t₀, ?_⟩
    have hr := detRun_to_reachStep M x τ t₀ ht₀_min
    have hpair : res = (res.1, τ) := Prod.ext rfl ht₀_r
    rwa [← hpair]
  · intro hnlx τ q τ' hq ⟨k, hstep⟩
    have hacc := (hunique τ k q τ' hq hstep).2
    exact Bool.eq_false_iff.mpr (fun ht => hnlx (hacc.mp ht))

/-- Polynomial-space lossless `CSPACE` embeds into `BKLS16`'s `InCNL`. -/
theorem cspace_to_inCNL {sFn cFn : Nat → Nat} {L : Lang} (K : Nat)
    (hs : ∀ n, sFn n ≤ K * Nat.clog 2 (n + 2)) (hc : ∀ n, cFn n ≤ (n + 2) ^ K)
    (hC : InCSPACE sFn cFn L) : InCNL L := by
  refine ⟨K, fun n => ?_⟩
  obtain ⟨M, hdec⟩ := hC n
  exact ⟨sFn n, cFn n, detCatToBitCatND M, hs n, hc n, detCat_to_bitCatND_decides M L hdec⟩

/-! ## Section 2: Forward Direction — Vandermonde Algebraic Syndrome (`LCSPACE ⊆ CSPACE`) -/

section VandermondeSyndrome

private theorem zmod_mul_eq_zero {p : Nat} [Fact p.Prime] {a b : ZMod p} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  have ha : a.val < p := ZMod.val_lt a
  have hb : b.val < p := ZMod.val_lt b
  have hcast : ((a.val * b.val : Nat) : ZMod p) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using h
  rw [ZMod.natCast_eq_zero_iff] at hcast
  rcases (Fact.out : Nat.Prime p).dvd_mul.mp hcast with hpa | hpb
  · left
    have ha0 : a.val = 0 := by
      by_contra hnz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hpa
      omega
    rw [← ZMod.natCast_zmod_val a, ha0]
    simp
  · right
    have hb0 : b.val = 0 := by
      by_contra hnz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hpb
      omega
    rw [← ZMod.natCast_zmod_val b, hb0]
    simp

private theorem zmod_natCast_sub_ne_zero {p c : Nat} [Fact p.Prime] {i j : Fin c}
    (hcp : c < p) (hne : i ≠ j) :
    (((i.val + 1 : Nat) : ZMod p) - ((j.val + 1 : Nat) : ZMod p)) ≠ 0 := by
  intro hsub
  have heq : ((i.val + 1 : Nat) : ZMod p) = ((j.val + 1 : Nat) : ZMod p) := sub_eq_zero.mp hsub
  have hval := congrArg ZMod.val heq
  have hi : i.val + 1 < p := by have := i.isLt; omega
  have hj : j.val + 1 < p := by have := j.isLt; omega
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
  exact hne (Fin.ext (by omega))

private theorem zmod_one_ne_zero {p : Nat} [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  intro h1
  have hv := congrArg ZMod.val h1
  have h1c : (1 : ZMod p) = ((1 : Nat) : ZMod p) := by simp
  rw [h1c, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private theorem zmod_neg_one_ne_zero {p : Nat} [Fact p.Prime] : (-1 : ZMod p) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero (neg_eq_zero.mp h)

/-- `k`-th Vandermonde power moment of catalytic tape `τ` over `ZMod p`. -/
def vanderSyndrome (p M : Nat) {c : Nat} (τ : Fin c → Bool) : Fin M → ZMod p :=
  fun k => ∑ i : Fin c, (if τ i then (1 : ZMod p) else 0) * ((i.val + 1 : Nat) : ZMod p) ^ k.val

private def boolSign (p : Nat) (b : Bool) : ZMod p :=
  if b then 1 else 0

private theorem boolSign_diff_eq_zero {p : Nat} {a b : Bool} (h : a = b) :
    boolSign p a - boolSign p b = 0 := by
  subst h; ring

private theorem boolSign_diff_ne_zero {p : Nat} [Fact p.Prime] {a b : Bool} (h : a ≠ b) :
    boolSign p a - boolSign p b ≠ 0 := by
  cases a <;> cases b
  · exact False.elim (h rfl)
  · simp [boolSign]
  · simp [boolSign]
  · exact False.elim (h rfl)

private def evalPoly {p : Nat} (coeffs : List (ZMod p)) (x : ZMod p) : ZMod p :=
  match coeffs with
  | [] => 0
  | a :: as => a + x * evalPoly as x

private def addPoly {p : Nat} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], qs => qs
  | ps, [] => ps
  | a :: ps, b :: qs => (a + b) :: addPoly ps qs

private def mulLinear {p : Nat} (r : ZMod p) (ps : List (ZMod p)) : List (ZMod p) :=
  addPoly (0 :: ps) (ps.map fun a => (-r) * a)

private def polyFromRoots {p : Nat} : List (ZMod p) → List (ZMod p)
  | [] => [1]
  | r :: rs => mulLinear r (polyFromRoots rs)

private theorem addPoly_length_le {p : Nat} (ps qs : List (ZMod p)) :
    (addPoly ps qs).length ≤ max ps.length qs.length := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp [addPoly]
  | cons a ps ih =>
    cases qs with
    | nil => simp [addPoly]
    | cons b qs =>
      simp only [addPoly, List.length_cons]
      have := ih qs
      omega

private theorem polyFromRoots_length_le {p : Nat} (rs : List (ZMod p)) :
    (polyFromRoots rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp [polyFromRoots]
  | cons r rs ih =>
    simp only [polyFromRoots, mulLinear, List.length_cons]
    have hadd := addPoly_length_le (0 :: polyFromRoots rs) ((polyFromRoots rs).map fun a => (-r) * a)
    simp only [List.length_cons, List.length_map] at hadd
    omega

private theorem evalPoly_addPoly {p : Nat} (ps qs : List (ZMod p)) (x : ZMod p) :
    evalPoly (addPoly ps qs) x = evalPoly ps x + evalPoly qs x := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp [addPoly, evalPoly]
  | cons a ps ih =>
    cases qs with
    | nil => simp [addPoly, evalPoly]
    | cons b qs =>
      simp only [addPoly, evalPoly, ih]
      ring

private theorem evalPoly_map_mul {p : Nat} (c : ZMod p) (ps : List (ZMod p)) (x : ZMod p) :
    evalPoly (ps.map fun a => c * a) x = c * evalPoly ps x := by
  induction ps with
  | nil => simp [evalPoly]
  | cons a ps ih =>
    simp only [List.map_cons, evalPoly, ih]
    ring

private theorem evalPoly_polyFromRoots {p : Nat} (rs : List (ZMod p)) (x : ZMod p) :
    evalPoly (polyFromRoots rs) x = (rs.map fun r => x - r).prod := by
  induction rs with
  | nil => simp [polyFromRoots, evalPoly]
  | cons r rs ih =>
    simp only [polyFromRoots, mulLinear, evalPoly_addPoly, evalPoly, evalPoly_map_mul,
      List.map_cons, List.prod_cons, ih]
    ring

private theorem list_prod_ne_zero {p : Nat} [Fact p.Prime] {xs : List (ZMod p)}
    (hx : ∀ x ∈ xs, x ≠ 0) : xs.prod ≠ 0 := by
  induction xs with
  | nil => rw [List.prod_nil]; exact zmod_one_ne_zero
  | cons x xs ih =>
    intro hzero
    rw [List.prod_cons] at hzero
    rcases zmod_mul_eq_zero hzero with h1 | h2
    · exact hx x (by simp) h1
    · exact ih (fun y hy => hx y (by simp [hy])) h2

private theorem sum_evalPoly {p c : Nat} (f pts : Fin c → ZMod p) (coeffs : List (ZMod p)) :
    ∑ i : Fin c, f i * evalPoly coeffs (pts i) =
      ∑ k ∈ Finset.range coeffs.length,
        coeffs.getD k 0 * (∑ i : Fin c, f i * (pts i) ^ k) := by
  induction coeffs generalizing f with
  | nil => simp [evalPoly]
  | cons a as ih =>
    simp only [evalPoly, mul_add, Finset.sum_add_distrib, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    have hsplit : (∑ i : Fin c, f i * a) = a * ∑ i : Fin c, f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hrest :
        (∑ i : Fin c, f i * (pts i * evalPoly as (pts i))) =
          ∑ k ∈ Finset.range as.length,
            as.getD k 0 * (∑ i : Fin c, f i * (pts i) ^ (k + 1)) := by
      have h1 :
          (∑ i : Fin c, f i * (pts i * evalPoly as (pts i))) =
            ∑ i : Fin c, (f i * pts i) * evalPoly as (pts i) := by
        refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [h1, ih (fun i => f i * pts i)]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_succ']
    rw [hsplit, hrest, add_comm]

/-- **Vandermonde Ball Injectivity (`FMST '25`):**
For any prime `p > c` and anchor tape `σ`, the `2 * e` Vandermonde moment map over `ZMod p` is
injective on the Hamming ball `{τ | hammingDist σ τ ≤ e}`. -/
theorem vanderSyndrome_inj_on_ball {p c e : Nat} [Fact p.Prime] (hcp : c < p)
    {σ τ₁ τ₂ : Fin c → Bool} (h1 : hammingDist σ τ₁ ≤ e) (h2 : hammingDist σ τ₂ ≤ e)
    (hs : vanderSyndrome p (2 * e) τ₁ = vanderSyndrome p (2 * e) τ₂) :
    τ₁ = τ₂ := by
  classical
  let D : Finset (Fin c) := Finset.univ.filter fun i => τ₁ i ≠ τ₂ i
  by_cases hne : D.Nonempty
  · exfalso
    obtain ⟨i₀, hi₀⟩ := hne
    have hD_card : D.card ≤ 2 * e := by
      have hsub : D = Finset.univ.filter fun i => τ₁ i ≠ τ₂ i := rfl
      change hammingDist τ₁ τ₂ ≤ 2 * e
      calc
        hammingDist τ₁ τ₂ ≤ hammingDist τ₁ σ + hammingDist σ τ₂ :=
          hammingDist_triangle τ₁ σ τ₂
        _ = hammingDist σ τ₁ + hammingDist σ τ₂ := by rw [hammingDist_comm τ₁ σ]
        _ ≤ e + e := Nat.add_le_add h1 h2
        _ = 2 * e := by omega
    let pt : Fin c → ZMod p := fun i => ((i.val + 1 : Nat) : ZMod p)
    let diff : Fin c → ZMod p := fun i => boolSign p (τ₁ i) - boolSign p (τ₂ i)
    let rs : List (ZMod p) := (D.erase i₀).toList.map pt
    let poly := polyFromRoots rs
    have hrs_len : rs.length ≤ D.card - 1 := by
      rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem hi₀]
    have hpoly_len : poly.length ≤ 2 * e := by
      have hp := polyFromRoots_length_le rs
      have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      change (polyFromRoots rs).length ≤ 2 * e
      omega
    have hmoments_zero : ∀ k ∈ Finset.range poly.length,
        ∑ i : Fin c, diff i * (pt i) ^ k = 0 := by
      intro k hk
      have hk_lt : k < 2 * e := lt_of_lt_of_le (Finset.mem_range.mp hk) hpoly_len
      have hks : vanderSyndrome p (2 * e) τ₁ ⟨k, hk_lt⟩ =
          vanderSyndrome p (2 * e) τ₂ ⟨k, hk_lt⟩ := congrFun hs ⟨k, hk_lt⟩
      have hsub :
          (∑ i : Fin c, diff i * (pt i) ^ k) =
            vanderSyndrome p (2 * e) τ₁ ⟨k, hk_lt⟩ - vanderSyndrome p (2 * e) τ₂ ⟨k, hk_lt⟩ := by
        simp only [vanderSyndrome, diff, boolSign, pt, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsub, hks, sub_self]
    have hsum_zero : ∑ i : Fin c, diff i * evalPoly poly (pt i) = 0 := by
      rw [sum_evalPoly]
      exact Finset.sum_eq_zero fun k hk => by rw [hmoments_zero k hk, mul_zero]
    have hterm_zero : ∀ i : Fin c, i ≠ i₀ → diff i * evalPoly poly (pt i) = 0 := by
      intro i hii₀
      by_cases hiD : i ∈ D
      · have hi_erase : i ∈ D.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hiD⟩
        have hmem_rs : pt i ∈ rs :=
          List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi_erase, rfl⟩
        have hzero_in : (0 : ZMod p) ∈ rs.map (fun r => pt i - r) :=
          List.mem_map.mpr ⟨pt i, hmem_rs, sub_self _⟩
        rw [show evalPoly poly (pt i) = (rs.map fun r => pt i - r).prod from
          evalPoly_polyFromRoots rs (pt i), List.prod_eq_zero hzero_in, mul_zero]
      · have heq : τ₁ i = τ₂ i := by
          by_contra hne_i
          exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
        rw [show diff i = 0 from boolSign_diff_eq_zero heq, zero_mul]
    have hsingle : diff i₀ * evalPoly poly (pt i₀) = 0 := by
      rw [← hsum_zero]
      symm
      exact Finset.sum_eq_single i₀ (fun i _ hii₀ => hterm_zero i hii₀)
        (fun h => False.elim (h (Finset.mem_univ i₀)))
    have hdiff_ne : diff i₀ ≠ 0 :=
      boolSign_diff_ne_zero (Finset.mem_filter.mp hi₀).2
    have hprod_ne : evalPoly poly (pt i₀) ≠ 0 := by
      rw [evalPoly_polyFromRoots]
      refine list_prod_ne_zero fun z hz => ?_
      rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
      exact zmod_natCast_sub_ne_zero hcp hj_ne.symm
    rcases zmod_mul_eq_zero hsingle with h1z | h2z
    · exact hdiff_ne h1z
    · exact hprod_ne h2z
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    exact funext fun i => by_contra fun h => hne (Finset.mem_univ i) h

/-- Constructive bit-tape decoding from a natural number `< 2 ^ c`. -/
def wordOfNat (c m : Nat) : Fin c → Bool :=
  fun i => Nat.testBit m i.val

/-- Constructive bit-tape encoding into a natural number `< 2 ^ c`. -/
def natOfWord : {c : Nat} → (Fin c → Bool) → Nat
  | 0, _ => 0
  | c + 1, τ =>
    (if τ 0 then 1 else 0) + 2 * natOfWord (fun i : Fin c => τ i.succ)

private theorem natOfWord_lt : ∀ {c : Nat} (τ : Fin c → Bool), natOfWord τ < 2 ^ c
  | 0, _ => by simp [natOfWord]
  | c + 1, τ => by
    have ih := natOfWord_lt (fun i : Fin c => τ i.succ)
    simp only [natOfWord, pow_succ']
    split_ifs <;> omega

private theorem testBit_natOfWord :
    ∀ {c : Nat} (τ : Fin c → Bool) (i : Fin c),
      Nat.testBit (natOfWord τ) i.val = τ i
  | 0, _, i => Fin.elim0 i
  | c + 1, τ, i => by
    cases i using Fin.cases with
    | zero =>
      simp only [natOfWord, Fin.val_zero, Nat.testBit_zero]
      cases τ 0 <;> simp
    | succ j =>
      simp only [natOfWord, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if τ 0 then 1 else 0) + 2 * natOfWord (fun k : Fin c => τ k.succ)) / 2 =
          natOfWord (fun k : Fin c => τ k.succ) := by
        split_ifs
        · omega
        · simp
      rw [hdiv, testBit_natOfWord]

private theorem wordOfNat_natOfWord {c : Nat} (τ : Fin c → Bool) :
    wordOfNat c (natOfWord τ) = τ :=
  funext fun i => testBit_natOfWord τ i

private def searchBallTape (p c e : Nat) (σ : Fin c → Bool) (synd : Fin (2 * e) → ZMod p) :
    Nat → Fin c → Bool
  | 0 => σ
  | m + 1 =>
    let cand := wordOfNat c m
    if hammingDist σ cand ≤ e ∧ vanderSyndrome p (2 * e) cand = synd then cand
    else searchBallTape p c e σ synd m

/-- Constructive syndrome recovery function searching over the catalytic space `Fin (2 ^ c)` for
the unique tape in `{τ' | hammingDist σ τ' ≤ e}` matching the saved Vandermonde syndrome. -/
def recoverOriginalTape (p c e : Nat) (σ : Fin c → Bool) (synd : Fin (2 * e) → ZMod p) :
    Fin c → Bool :=
  searchBallTape p c e σ synd (2 ^ c)

private theorem searchBallTape_eq {p c e : Nat} [Fact p.Prime] (hcp : c < p)
    (σ τ : Fin c → Bool) (hdist : hammingDist σ τ ≤ e) :
    ∀ M m, m < M → wordOfNat c m = τ →
      searchBallTape p c e σ (vanderSyndrome p (2 * e) τ) M = τ := by
  intro M
  induction M with
  | zero => intro m hm; omega
  | succ M ih =>
    intro m hm hwm
    simp only [searchBallTape]
    by_cases hcond :
        hammingDist σ (wordOfNat c M) ≤ e ∧
          vanderSyndrome p (2 * e) (wordOfNat c M) = vanderSyndrome p (2 * e) τ
    · rw [ite_eq_left hcond]
      exact vanderSyndrome_inj_on_ball hcp hcond.1 hdist hcond.2
    · rw [ite_eq_right hcond]
      have hm_ne : m ≠ M := by
        intro hEq
        subst hEq
        rw [hwm] at hcond
        exact hcond ⟨hdist, rfl⟩
      exact ih m (by omega) hwm

/-- **Exact Recovery Soundness:** Whenever `τ` lies within Hamming distance `e` of `σ` and
`p > c` is prime, `recoverOriginalTape` recovers `τ` identically. -/
theorem recoverOriginalTape_eq_of_ball {p c e : Nat} [Fact p.Prime] (hcp : c < p)
    {σ τ : Fin c → Bool} (hdist : hammingDist σ τ ≤ e) :
    recoverOriginalTape p c e σ (vanderSyndrome p (2 * e) τ) = τ :=
  searchBallTape_eq hcp σ τ hdist (2 ^ c) (natOfWord τ)
    (natOfWord_lt τ) (wordOfNat_natOfWord τ)

/-- Clean state phases of the lossless syndrome-storing simulator. -/
private inductive LosslessPhase (s p e : Nat) : Type where
  | init
  | run (q : Fin (2 ^ s)) (synd : Fin (2 * e) → ZMod p)
  | done (acc : Bool)
  deriving DecidableEq

private def losslessPhaseEquiv (s p e : Nat) :
    LosslessPhase s p e ≃ Unit ⊕ (Fin (2 ^ s) × (Fin (2 * e) → ZMod p)) ⊕ Bool where
  toFun
    | .init => Sum.inl ()
    | .run q synd => Sum.inr (Sum.inl (q, synd))
    | .done b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (q, synd)) => .run q synd
    | Sum.inr (Sum.inr b) => .done b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | _ <;> rfl

@[instance_reducible]
private noncomputable def losslessPhaseFintype (s p e : Nat) [NeZero p] :
    Fintype (LosslessPhase s p e) :=
  Fintype.ofEquiv _ (losslessPhaseEquiv s p e).symm

private theorem card_losslessPhase (s p e : Nat) [NeZero p] :
    @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) =
      3 + 2 ^ s * p ^ (2 * e) := by
  let _ := losslessPhaseFintype s p e
  rw [Fintype.card_congr (losslessPhaseEquiv s p e), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    ZMod.card p, Fintype.card_bool]
  ring

private noncomputable def losslessStateEnc {s p e s' : Nat} [NeZero p]
    (hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s')
    (st : LosslessPhase s p e) : Fin (2 ^ s') :=
  letI := losslessPhaseFintype s p e
  ⟨(Fintype.equivFin (LosslessPhase s p e) st).val,
    Nat.lt_of_lt_of_le (Fintype.equivFin (LosslessPhase s p e) st).isLt hcard⟩

private noncomputable def losslessStateDec {s p e s' : Nat} [NeZero p]
    (b : Fin (2 ^ s')) : Option (LosslessPhase s p e) :=
  letI := losslessPhaseFintype s p e
  if h : b.val < Fintype.card (LosslessPhase s p e) then
    some ((Fintype.equivFin (LosslessPhase s p e)).symm ⟨b.val, h⟩)
  else none

private theorem losslessStateDec_enc {s p e s' : Nat} [NeZero p]
    (hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s')
    (st : LosslessPhase s p e) :
    losslessStateDec (losslessStateEnc hcard st) = some st := by
  let _ := losslessPhaseFintype s p e
  have hlt : (losslessStateEnc hcard st).val < Fintype.card (LosslessPhase s p e) :=
    (Fintype.equivFin (LosslessPhase s p e) st).isLt
  simp only [losslessStateDec, dite_eq_left hlt]
  congr 1
  apply (Fintype.equivFin (LosslessPhase s p e)).injective
  exact Fin.ext (by simp [losslessStateEnc])

private theorem losslessStateDec_some_eq {s p e s' : Nat} [NeZero p]
    (hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s')
    {b : Fin (2 ^ s')} {st : LosslessPhase s p e}
    (h : losslessStateDec b = some st) :
    losslessStateEnc hcard st = b := by
  let _ := losslessPhaseFintype s p e
  dsimp only [losslessStateDec] at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  subst h
  ext
  simp [losslessStateEnc]

/-- Constructive lossless `DetCatMachine` simulating a lossy machine `M` by storing the `2 * e`
Vandermonde moments over `ZMod p` in `s'` clean bits and recovering the tape on halt. -/
noncomputable def lossyToLosslessMachine {s c : Nat} (p e s' : Nat) [NeZero p]
    (hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s')
    (M : DetCatMachine s c Word) : DetCatMachine s' c Word where
  step x cfg :=
    match losslessStateDec (s := s) (p := p) (e := e) cfg.1 with
    | some .init =>
      (losslessStateEnc hcard (.run M.start (vanderSyndrome p (2 * e) cfg.2)), cfg.2)
    | some (.run q synd) =>
      if M.halted q then
        (losslessStateEnc hcard (.done (M.accept q)), recoverOriginalTape p c e cfg.2 synd)
      else
        let nxt := M.step x (q, cfg.2)
        (losslessStateEnc hcard (.run nxt.1 synd), nxt.2)
    | some (.done acc) =>
      (losslessStateEnc hcard (.done acc), cfg.2)
    | none => cfg
  start := losslessStateEnc hcard .init
  halted b :=
    match losslessStateDec (s := s) (p := p) (e := e) b with
    | some (.done _) => true
    | _ => false
  accept b :=
    match losslessStateDec (s := s) (p := p) (e := e) b with
    | some (.done acc) => acc
    | _ => false

private theorem lossyToLosslessMachine_simulates {s c p e s' : Nat} [Fact p.Prime] (_ : c < p)
    (hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s')
    (M : DetCatMachine s c Word) (x : Word) (τ : Fin c → Bool) :
    ∀ k, (∀ j < k, M.halted (detRun M x j (M.start, τ)).1 = false) →
      detRun (lossyToLosslessMachine p e s' hcard M) x (k + 1)
          ((lossyToLosslessMachine p e s' hcard M).start, τ) =
        (losslessStateEnc hcard
          (.run (detRun M x k (M.start, τ)).1 (vanderSyndrome p (2 * e) τ)),
          (detRun M x k (M.start, τ)).2) := by
  let S := lossyToLosslessMachine p e s' hcard M
  intro k
  induction k with
  | zero =>
    intro _
    simp only [detRun]
    dsimp only [S, lossyToLosslessMachine]
    rw [losslessStateDec_enc]
  | succ k ih =>
    intro hnh
    have hk := ih fun j hj => hnh j (lt_trans hj (Nat.lt_succ_self k))
    have hnhk := hnh k (Nat.lt_succ_self k)
    rw [detRun_succ_right (M := S), hk]
    dsimp only [S, lossyToLosslessMachine]
    rw [losslessStateDec_enc]
    simp only [hnhk, Bool.false_eq_true, ↓reduceIte, detRun_succ_right]

/-- **Forward Lossy Compression Theorem (`FMST '25`):**
`LCSPACE[s, c, e] ⊆ CSPACE[s + 2 * e * ⌈log₂(2c + 1)⌉ + 4, c]`. Every halting error budget `e`
can be traded for `Θ(e log c)` clean bits via Vandermonde algebraic syndrome recovery. -/
theorem fmst25_lcspace_subset_cspace (sFn cFn eFn : Nat → Nat) (L : Lang)
    (hL : InLCSPACE sFn cFn eFn L) :
    InCSPACE (fun n => sFn n + 2 * eFn n * Nat.clog 2 (2 * cFn n + 1) + 4) cFn L := by
  intro n
  obtain ⟨M, hdec⟩ := hL n
  let s := sFn n
  let c := cFn n
  let e := eFn n
  let s' := s + 2 * e * Nat.clog 2 (2 * c + 1) + 4
  by_cases hc0 : c = 0
  · let padEnc : Fin (2 ^ s) → Fin (2 ^ s') := fun q =>
      ⟨q.val, lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by omega) (by dsimp [s']; omega))⟩
    let M' : DetCatMachine s' c Word :=
      { step := fun x cfg =>
          if hq : cfg.1.val < 2 ^ s then
            let nxt := M.step x (⟨cfg.1.val, hq⟩, cfg.2)
            (padEnc nxt.1, nxt.2)
          else cfg
        start := padEnc M.start
        halted := fun b => if hq : b.val < 2 ^ s then M.halted ⟨b.val, hq⟩ else true
        accept := fun b => if hq : b.val < 2 ^ s then M.accept ⟨b.val, hq⟩ else false }
    have hrun' : ∀ x t (q : Fin (2 ^ s)) (σ : Fin c → Bool),
        detRun M' x t (padEnc q, σ) =
          (padEnc (detRun M x t (q, σ)).1, (detRun M x t (q, σ)).2) := by
      intro x t
      induction t with
      | zero => intro q σ; simp [detRun]
      | succ t ih =>
        intro q σ
        simp only [detRun, M', padEnc, Fin.isLt, ↓reduceDIte]
        exact ih _ _
    refine ⟨M', fun x hx => ?_⟩
    obtain ⟨habs, hτ⟩ := hdec x hx
    refine ⟨?_, ?_⟩
    · rintro ⟨b, σ⟩ hbh
      by_cases hb : b.val < 2 ^ s
      · simp only [M', hb, ↓reduceDIte] at hbh ⊢
        have hs := habs (⟨b.val, hb⟩, σ) hbh
        ext i
        · simp [padEnc, hs]
        · exact congrFun (congrArg Prod.snd hs) i
      · simp [M', hb]
    · intro τ
      obtain ⟨t, ht_h, _, ht_a⟩ := hτ τ
      refine ⟨t, ?_⟩
      rw [hrun']
      have hhalt' : M'.halted (padEnc (detRun M x t (M.start, τ)).1) = true := by
        simpa [M', padEnc, Fin.isLt] using ht_h
      have hacc' : M'.accept (padEnc (detRun M x t (M.start, τ)).1) = true ↔ L x := by
        simpa [M', padEnc, Fin.isLt] using ht_a
      have hdist0 : hammingDist (detRun M x t (M.start, τ)).2 τ = 0 :=
        Nat.eq_zero_of_le_zero (by
          calc
            hammingDist (detRun M x t (M.start, τ)).2 τ ≤ c := hammingDist_le_width _ _
            _ = 0 := hc0)
      exact ⟨hhalt', by dsimp only; omega, hacc'⟩
  · obtain ⟨p, hp, hcp, hp2c⟩ := Nat.exists_prime_lt_and_le_two_mul c hc0
    have : Fact p.Prime := ⟨hp⟩
    have hcard : @Fintype.card (LosslessPhase s p e) (losslessPhaseFintype s p e) ≤ 2 ^ s' := by
      rw [card_losslessPhase]
      have hp_pow : p ≤ 2 ^ Nat.clog 2 (2 * c + 1) :=
        le_trans (by omega) (Nat.le_pow_clog (by omega) (2 * c + 1))
      have hp2e : p ^ (2 * e) ≤ 2 ^ (2 * e * Nat.clog 2 (2 * c + 1)) := by
        calc
          p ^ (2 * e) ≤ (2 ^ Nat.clog 2 (2 * c + 1)) ^ (2 * e) := Nat.pow_le_pow_left hp_pow _
          _ = 2 ^ (2 * e * Nat.clog 2 (2 * c + 1)) := by rw [← pow_mul, mul_comm]
      have h1 : 1 ≤ 2 ^ s * 2 ^ (2 * e * Nat.clog 2 (2 * c + 1)) :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      calc
        3 + 2 ^ s * p ^ (2 * e)
            ≤ 3 + 2 ^ s * 2 ^ (2 * e * Nat.clog 2 (2 * c + 1)) := by gcongr
        _ ≤ 4 * (2 ^ s * 2 ^ (2 * e * Nat.clog 2 (2 * c + 1))) := by omega
        _ ≤ 16 * (2 ^ s * 2 ^ (2 * e * Nat.clog 2 (2 * c + 1))) := by omega
        _ = 2 ^ (s + 2 * e * Nat.clog 2 (2 * c + 1) + 4) := by
          simp only [pow_add]
          ring
    let S := lossyToLosslessMachine p e s' hcard M
    refine ⟨S, fun x hx => ?_⟩
    obtain ⟨habs, hτ⟩ := hdec x hx
    refine ⟨?_, ?_⟩
    · rintro ⟨b, σ⟩ hbh
      dsimp only [S, lossyToLosslessMachine] at hbh ⊢
      cases hdecb : losslessStateDec (s := s) (p := p) (e := e) b with
      | none => simp [hdecb] at hbh
      | some ph =>
        rw [hdecb] at hbh
        cases ph with
        | init => simp at hbh
        | run _ _ => simp at hbh
        | done acc => exact Prod.ext (losslessStateDec_some_eq hcard hdecb) rfl
    · intro τ
      obtain ⟨t, ht_h, ht_d, ht_a⟩ := hτ τ
      obtain ⟨t₀, ht₀_le, ht₀_h, ht₀_min⟩ := detRun_first_halt M x (M.start, τ) t ht_h
      have heq_t : detRun M x t (M.start, τ) = detRun M x t₀ (M.start, τ) :=
        detRun_halted_const habs ht₀_h ht₀_le
      rw [heq_t] at ht_d ht_a
      have hsim := lossyToLosslessMachine_simulates hcp hcard M x τ t₀ ht₀_min
      refine ⟨t₀ + 2, ?_⟩
      rw [detRun_succ_right (M := S), hsim]
      dsimp only [S, lossyToLosslessMachine]
      rw [losslessStateDec_enc]
      simp only [ht₀_h, ↓reduceIte]
      have hrec : recoverOriginalTape p c e (detRun M x t₀ (M.start, τ)).2
          (vanderSyndrome p (2 * e) τ) = τ :=
        recoverOriginalTape_eq_of_ball hcp ht_d
      rw [hrec]
      refine ⟨?_, ?_, ?_⟩
      · simp [losslessStateDec_enc]
      · simp [hammingDist_self]
      · simpa [losslessStateDec_enc] using ht_a

end VandermondeSyndrome

/-! ## Section 3: Reverse Direction — `[2^r - 1, 2^r - 1 - r, 3]` Perfect Hamming Gadget -/

section HammingBlockEncoding

private def xorFin : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => Bool.xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin (fun i : Fin m => f i.castSucc))

private theorem xorFin_false : ∀ {m : Nat}, xorFin (fun _ : Fin m => false) = false
  | 0 => rfl
  | m + 1 => by simp [xorFin, xorFin_false]

private theorem xorFin_xor : ∀ {m : Nat} (f g : Fin m → Bool),
    xorFin (fun i => Bool.xor (f i) (g i)) = Bool.xor (xorFin f) (xorFin g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [xorFin, xorFin_xor]
    cases f ⟨m, Nat.lt_succ_self m⟩ <;> cases g ⟨m, Nat.lt_succ_self m⟩ <;>
      cases xorFin (fun i : Fin m => f i.castSucc) <;>
      cases xorFin (fun i : Fin m => g i.castSucc) <;> rfl

private theorem xorFin_single : ∀ {m : Nat} (j₀ : Fin m) (b : Bool),
    xorFin (fun j => if j = j₀ then b else false) = b
  | 0, j₀, _ => Fin.elim0 j₀
  | m + 1, j₀, b => by
    simp only [xorFin]
    by_cases hm : j₀.val = m
    · have hj₀ : j₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
      subst hj₀
      have hrest : (fun i : Fin m =>
          if i.castSucc = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) then b else false) =
          (fun _ => false) := by
        ext i
        have hne : i.castSucc ≠ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := by
          intro h; have := congrArg Fin.val h; exact absurd this (Nat.ne_of_lt i.isLt)
        simp [hne]
      rw [ite_eq_left rfl, hrest, xorFin_false, Bool.xor_false]
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j₀ := by
        intro h; exact hm (congrArg Fin.val h).symm
      have hj₀_lt : j₀.val < m := by have := j₀.isLt; omega
      let j₀' : Fin m := ⟨j₀.val, hj₀_lt⟩
      have hrest : (fun i : Fin m => if i.castSucc = j₀ then b else false) =
          (fun i : Fin m => if i = j₀' then b else false) := by
        ext i
        congr 1
        exact propext ⟨fun h => Fin.ext (by simpa [j₀'] using congrArg Fin.val h),
          fun h => Fin.ext (by simpa [j₀'] using congrArg Fin.val h)⟩
      rw [ite_eq_right hne, Bool.false_xor, hrest]
      exact xorFin_single j₀' b

/-- Binary weight encoding `Fin r → Bool` as a natural number `< 2 ^ r` (LSB first). -/
def natOfBits : {r : Nat} → (Fin r → Bool) → Nat
  | 0, _ => 0
  | r + 1, s => (if s 0 then 1 else 0) + 2 * natOfBits (fun i : Fin r => s i.succ)

private theorem natOfBits_lt : ∀ {r : Nat} (s : Fin r → Bool), natOfBits s < 2 ^ r
  | 0, _ => by simp [natOfBits]
  | r + 1, s => by
    have ih := natOfBits_lt (fun i : Fin r => s i.succ)
    simp only [natOfBits, pow_succ']
    split_ifs <;> omega

private theorem testBit_natOfBits :
    ∀ {r : Nat} (s : Fin r → Bool) (k : Fin r),
      Nat.testBit (natOfBits s) k.val = s k
  | 0, _, k => Fin.elim0 k
  | r + 1, s, k => by
    cases k using Fin.cases with
    | zero =>
      simp only [natOfBits, Fin.val_zero, Nat.testBit_zero]
      cases s 0 <;> simp
    | succ j =>
      simp only [natOfBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if s 0 then 1 else 0) + 2 * natOfBits (fun i : Fin r => s i.succ)) / 2 =
          natOfBits (fun i : Fin r => s i.succ) := by
        split_ifs
        · omega
        · simp
      rw [hdiv, testBit_natOfBits]

/-- Bitwise XOR of two equal-length Boolean vectors. -/
def xorVec {m : Nat} (a b : Fin m → Bool) : Fin m → Bool :=
  fun i => Bool.xor (a i) (b i)

private theorem xorVec_self {m : Nat} (a : Fin m → Bool) : xorVec a a = fun _ => false :=
  funext fun i => by simp [xorVec]

private theorem xorVec_assoc {m : Nat} (a b c : Fin m → Bool) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) :=
  funext fun i => Bool.xor_assoc (a i) (b i) (c i)

private theorem xorVec_xorVec_right {m : Nat} (a b : Fin m → Bool) :
    xorVec (xorVec a b) b = a := by
  rw [xorVec_assoc, xorVec_self]
  exact funext fun i => Bool.xor_false (a i)

/-- Perfect `[2^r - 1, 2^r - 1 - r, 3]` binary Hamming syndrome map. -/
def hammingSyndrome (r : Nat) (v : Fin (2 ^ r - 1) → Bool) : Fin r → Bool :=
  fun k => xorFin (fun j : Fin (2 ^ r - 1) => v j && Nat.testBit (j.val + 1) k.val)

/-- Single-bit error pattern corresponding to syndrome `s : Fin r → Bool`. -/
def errVec (r : Nat) (s : Fin r → Bool) : Fin (2 ^ r - 1) → Bool :=
  fun j => decide (j.val + 1 = natOfBits s)

/-- Nearest-codeword Hamming decoder shifting `v` by `errVec r (hammingSyndrome r v)`. -/
def hammingDecode (r : Nat) (v : Fin (2 ^ r - 1) → Bool) : Fin (2 ^ r - 1) → Bool :=
  xorVec v (errVec r (hammingSyndrome r v))

private theorem hammingSyndrome_xorVec (r : Nat) (u v : Fin (2 ^ r - 1) → Bool) :
    hammingSyndrome r (xorVec u v) = xorVec (hammingSyndrome r u) (hammingSyndrome r v) := by
  ext k
  simp only [hammingSyndrome, xorVec]
  have hfn : (fun j : Fin (2 ^ r - 1) => Bool.xor (u j) (v j) && Nat.testBit (j.val + 1) k.val) =
      fun j => Bool.xor (u j && Nat.testBit (j.val + 1) k.val)
        (v j && Nat.testBit (j.val + 1) k.val) := by
    ext j
    cases u j <;> cases v j <;> cases Nat.testBit (j.val + 1) k.val <;> rfl
  rw [hfn, xorFin_xor]

private theorem hammingSyndrome_errVec (r : Nat) (s : Fin r → Bool) :
    hammingSyndrome r (errVec r s) = s := by
  ext k
  simp only [hammingSyndrome, errVec]
  by_cases hs0 : natOfBits s = 0
  · have hzero : (fun j : Fin (2 ^ r - 1) =>
        decide (j.val + 1 = natOfBits s) && Nat.testBit (j.val + 1) k.val) = fun _ => false := by
      ext j
      simp [hs0]
    rw [hzero, xorFin_false, ← testBit_natOfBits s k, hs0]
    simp
  · have hlt : natOfBits s - 1 < 2 ^ r - 1 := by have := natOfBits_lt s; omega
    let j₀ : Fin (2 ^ r - 1) := ⟨natOfBits s - 1, hlt⟩
    have hfun : (fun j : Fin (2 ^ r - 1) =>
        decide (j.val + 1 = natOfBits s) && Nat.testBit (j.val + 1) k.val) =
        fun j => if j = j₀ then Nat.testBit (natOfBits s) k.val else false := by
      ext j
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hjv : j₀.val + 1 = natOfBits s := by simp [j₀]; omega
        simp [hjv]
      · have hjne : j.val + 1 ≠ natOfBits s := by
          intro h; exact hjj₀ (Fin.ext (by simp [j₀]; omega))
        simp [hjj₀, hjne]
    rw [hfun, xorFin_single, testBit_natOfBits]

private theorem hammingSyndrome_hammingDecode (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    hammingSyndrome r (hammingDecode r v) = fun _ => false := by
  rw [hammingDecode, hammingSyndrome_xorVec, hammingSyndrome_errVec, xorVec_self]

private theorem hammingDist_xorVec_errVec_le_one (r : Nat) (v : Fin (2 ^ r - 1) → Bool)
    (s : Fin r → Bool) :
    hammingDist (xorVec v (errVec r s)) v ≤ 1 := by
  by_cases hs0 : natOfBits s = 0
  · have herr : errVec r s = fun _ => false := funext fun j => by simp [errVec, hs0]
    have hxv : xorVec v (errVec r s) = v := funext fun j => by
      simp [xorVec, herr]
    rw [hxv, hammingDist_self]
    exact Nat.zero_le 1
  · have hlt : natOfBits s - 1 < 2 ^ r - 1 := by have := natOfBits_lt s; omega
    let j₀ : Fin (2 ^ r - 1) := ⟨natOfBits s - 1, hlt⟩
    have hsub :
        (Finset.univ.filter fun j : Fin (2 ^ r - 1) =>
          xorVec v (errVec r s) j ≠ v j) ⊆ {j₀} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjv : j.val + 1 = natOfBits s := by
        by_contra hne
        simp [xorVec, errVec, hne] at hj
      exact Finset.mem_singleton.mpr (Fin.ext (by simp [j₀]; omega))
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Distance from any block `v` to its nearest Hamming codeword `hammingDecode r v` is `≤ 1`. -/
theorem hammingDist_hammingDecode_le_one (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    hammingDist (hammingDecode r v) v ≤ 1 :=
  hammingDist_xorVec_errVec_le_one r v (hammingSyndrome r v)

/-- **Ball-Center Invariance (`FMST '25`):**
Replacing the syndrome of `hammingDecode r v` by any target payload `s : Fin r → Bool` sets
`hammingSyndrome` to `s` while preserving `hammingDecode` identically. -/
theorem hammingDecode_xor_errVec (r : Nat) (v : Fin (2 ^ r - 1) → Bool) (s : Fin r → Bool) :
    let w := xorVec (hammingDecode r v) (errVec r s)
    hammingSyndrome r w = s ∧ hammingDecode r w = hammingDecode r v := by
  dsimp only
  have hsyn : hammingSyndrome r (xorVec (hammingDecode r v) (errVec r s)) = s := by
    rw [hammingSyndrome_xorVec, hammingSyndrome_hammingDecode, hammingSyndrome_errVec]
    exact funext fun k => Bool.false_xor (s k)
  refine ⟨hsyn, ?_⟩
  rw [hammingDecode, hsyn, xorVec_xorVec_right]

private noncomputable def splitCleanEquiv (s e r : Nat) :
    Fin (2 ^ (s + e * r)) ≃ Fin (2 ^ s) × (Fin e → Fin r → Bool) := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    mul_comm e r, pow_add]

private def splitCatBase {c e B : Nat} (σ : Fin (c + e * B) → Bool) : Fin c → Bool :=
  fun i => σ ⟨i.val, by omega⟩

private def splitCatBlocks {c e B : Nat} (σ : Fin (c + e * B) → Bool) :
    Fin e → Fin B → Bool :=
  fun b j => σ ⟨c + b.val * B + j.val, by
    have hb := b.isLt
    have hj := j.isLt
    have hmul : b.val * B + j.val < e * B := by
      calc
        b.val * B + j.val < b.val * B + B := by omega
        _ = (b.val + 1) * B := by ring
        _ ≤ e * B := Nat.mul_le_mul_right B (by omega)
    omega⟩

private def joinCat {c e B : Nat} (σ_c : Fin c → Bool) (σ_b : Fin e → Fin B → Bool) :
    Fin (c + e * B) → Bool :=
  fun k =>
    if hk : k.val < c then σ_c ⟨k.val, hk⟩
    else if hB : B = 0 then false
    else
      let off := k.val - c
      have hlt_e : off / B < e := by
        have hklt := k.isLt
        exact Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hB) |>.mpr (by omega)
      σ_b ⟨off / B, hlt_e⟩ ⟨off % B, Nat.mod_lt _ (Nat.pos_of_ne_zero hB)⟩

private theorem splitCatBase_joinCat {c e B : Nat} (σ_c : Fin c → Bool)
    (σ_b : Fin e → Fin B → Bool) :
    splitCatBase (joinCat σ_c σ_b) = σ_c := by
  ext i
  simp [splitCatBase, joinCat, i.isLt]

private theorem splitCatBlocks_joinCat {c e B : Nat} (σ_c : Fin c → Bool)
    (σ_b : Fin e → Fin B → Bool) :
    splitCatBlocks (joinCat σ_c σ_b) = σ_b := by
  ext b j
  have hB : B ≠ 0 := by intro h; rw [h] at j; exact Fin.elim0 j
  have hge : ¬ (c + b.val * B + j.val < c) := by omega
  have hsub_eq : c + b.val * B + j.val - c = j.val + B * b.val := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    ring
  have hdiv : (c + b.val * B + j.val - c) / B = b.val := by
    rw [hsub_eq, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB), Nat.div_eq_of_lt j.isLt,
      zero_add]
  have hmod : (c + b.val * B + j.val - c) % B = j.val := by
    rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [splitCatBlocks, joinCat, dite_eq_right hge, hB, ↓reduceDIte]
  exact congrArg₂ σ_b (Fin.ext hdiv) (Fin.ext hmod)

private theorem joinCat_split {c e B : Nat} (σ : Fin (c + e * B) → Bool) :
    joinCat (splitCatBase σ) (splitCatBlocks σ) = σ := by
  ext k
  by_cases hk : k.val < c
  · simp [joinCat, splitCatBase, hk]
  · have hB : B ≠ 0 := by
      intro h0
      subst h0
      have hklt : k.val < c := by have hk' := k.isLt; simp only [Nat.mul_zero, Nat.add_zero] at hk'; exact hk'
      exact hk hklt
    simp only [joinCat, dite_eq_right hk, hB, ↓reduceDIte, splitCatBlocks]
    congr 1
    exact Fin.ext (by
      dsimp only
      have hdm := Nat.div_add_mod (k.val - c) B
      rw [mul_comm B] at hdm
      omega)

private theorem hammingDist_joinCat_le {c e B : Nat}
    (σ₁ σ₂ : Fin c → Bool) (b₁ b₂ : Fin e → Fin B → Bool) :
    hammingDist (joinCat σ₁ b₁) (joinCat σ₂ b₂) ≤
      hammingDist σ₁ σ₂ + ∑ blk : Fin e, hammingDist (b₁ blk) (b₂ blk) := by
  classical
  let diffBase : Finset (Fin (c + e * B)) :=
    Finset.univ.filter fun k => k.val < c ∧ joinCat σ₁ b₁ k ≠ joinCat σ₂ b₂ k
  let diffBlk : Fin e → Finset (Fin (c + e * B)) := fun blk =>
    Finset.univ.filter fun k =>
      c ≤ k.val ∧ (k.val - c) / B = blk.val ∧ joinCat σ₁ b₁ k ≠ joinCat σ₂ b₂ k
  have hsub :
      (Finset.univ.filter fun k : Fin (c + e * B) => joinCat σ₁ b₁ k ≠ joinCat σ₂ b₂ k) ⊆
        diffBase ∪ Finset.univ.biUnion diffBlk := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, diffBase, diffBlk] at hk ⊢
    by_cases hkc : k.val < c
    · exact Or.inl ⟨hkc, hk⟩
    · right
      have hB0 : 0 < B := by
        by_contra hle
        have hB : B = 0 := by omega
        subst hB
        have hklt : k.val < c := by have hk' := k.isLt; simp only [Nat.mul_zero, Nat.add_zero] at hk'; exact hk'
        exact hkc hklt
      have hdiv_lt : (k.val - c) / B < e :=
        (Nat.div_lt_iff_lt_mul hB0).mpr (by have := k.isLt; omega)
      exact ⟨⟨(k.val - c) / B, hdiv_lt⟩, by omega, rfl, hk⟩
  have hbase_le : diffBase.card ≤ hammingDist σ₁ σ₂ := by
    let emb : Fin c → Fin (c + e * B) := fun i => ⟨i.val, by omega⟩
    have hsub_b : diffBase ⊆ (Finset.univ.filter fun i : Fin c => σ₁ i ≠ σ₂ i).image emb := by
      intro k hk
      simp only [diffBase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        at hk ⊢
      refine ⟨⟨k.val, hk.1⟩, ?_, Fin.ext rfl⟩
      simpa [joinCat, hk.1] using hk.2
    exact le_trans (Finset.card_le_card hsub_b) Finset.card_image_le
  have hblk_le : ∀ blk : Fin e, (diffBlk blk).card ≤ hammingDist (b₁ blk) (b₂ blk) := by
    intro blk
    by_cases hB : B = 0
    · have hempty : diffBlk blk = ∅ := by
        ext k
        simp only [diffBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hge _ _
        subst hB
        have hklt : k.val < c := by have hk' := k.isLt; simp only [Nat.mul_zero, Nat.add_zero] at hk'; exact hk'
        omega
      simp [hempty]
    · have hB0 : 0 < B := Nat.pos_of_ne_zero hB
      let emb : Fin B → Fin (c + e * B) := fun j => ⟨c + blk.val * B + j.val, by
        have hb := blk.isLt
        have hj := j.isLt
        have hmul : blk.val * B + j.val < e * B := by
          calc
            blk.val * B + j.val < blk.val * B + B := by omega
            _ = (blk.val + 1) * B := by ring
            _ ≤ e * B := Nat.mul_le_mul_right B hb
        omega⟩
      have hsub_blk : diffBlk blk ⊆
          (Finset.univ.filter fun j : Fin B => b₁ blk j ≠ b₂ blk j).image emb := by
        intro k hk
        simp only [diffBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          emb] at hk ⊢
        obtain ⟨hge, hdiv, hne⟩ := hk
        have hnc : ¬ (k.val < c) := by omega
        have hdiv_lt : (k.val - c) / B < e := (Nat.div_lt_iff_lt_mul hB0).mpr (by have := k.isLt; omega)
        have hblk_eq : (⟨(k.val - c) / B, hdiv_lt⟩ : Fin e) = blk := Fin.ext hdiv
        let j : Fin B := ⟨(k.val - c) % B, Nat.mod_lt _ hB0⟩
        refine ⟨j, ?_, Fin.ext ?_⟩
        · simp only [joinCat, dite_eq_right hnc, hB, ↓reduceDIte] at hne
          rwa [← hblk_eq]
        · have hdm := Nat.div_add_mod (k.val - c) B
          rw [mul_comm B, hdiv] at hdm
          dsimp [j]
          omega
      exact le_trans (Finset.card_le_card hsub_blk) Finset.card_image_le
  calc
    hammingDist (joinCat σ₁ b₁) (joinCat σ₂ b₂)
        ≤ (diffBase ∪ Finset.univ.biUnion diffBlk).card := Finset.card_le_card hsub
    _ ≤ diffBase.card + (Finset.univ.biUnion diffBlk).card := Finset.card_union_le _ _
    _ ≤ diffBase.card + ∑ blk : Fin e, (diffBlk blk).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ hammingDist σ₁ σ₂ + ∑ blk : Fin e, hammingDist (b₁ blk) (b₂ blk) :=
        Nat.add_le_add hbase_le (Finset.sum_le_sum fun blk _ => hblk_le blk)

private inductive LossyRevPhase (s : Nat) : Type where
  | init
  | run (q_s : Fin (2 ^ s))
  | done (acc : Bool)
  deriving DecidableEq

private def lossyRevPhaseEquiv (s : Nat) :
    LossyRevPhase s ≃ Unit ⊕ Fin (2 ^ s) ⊕ Bool where
  toFun
    | .init => Sum.inl ()
    | .run q => Sum.inr (Sum.inl q)
    | .done b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl q) => .run q
    | Sum.inr (Sum.inr b) => .done b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

@[instance_reducible]
private def lossyRevPhaseFintype (s : Nat) : Fintype (LossyRevPhase s) :=
  Fintype.ofEquiv _ (lossyRevPhaseEquiv s).symm

private theorem card_lossyRevPhase (s : Nat) :
    @Fintype.card (LossyRevPhase s) (lossyRevPhaseFintype s) ≤ 2 ^ (s + 2) := by
  let _ := lossyRevPhaseFintype s
  rw [Fintype.card_congr (lossyRevPhaseEquiv s), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega)
  calc
    1 + (2 ^ s + 2) = 3 + 2 ^ s := by omega
    _ ≤ 4 * 2 ^ s := by omega
    _ = 2 ^ (s + 2) := by rw [pow_add]; ring

private noncomputable def revStateEnc {s : Nat} (st : LossyRevPhase s) : Fin (2 ^ (s + 2)) :=
  letI := lossyRevPhaseFintype s
  ⟨(Fintype.equivFin (LossyRevPhase s) st).val,
    Nat.lt_of_lt_of_le (Fintype.equivFin (LossyRevPhase s) st).isLt (card_lossyRevPhase s)⟩

private noncomputable def revStateDec {s : Nat} (b : Fin (2 ^ (s + 2))) :
    Option (LossyRevPhase s) :=
  letI := lossyRevPhaseFintype s
  if h : b.val < Fintype.card (LossyRevPhase s) then
    some ((Fintype.equivFin (LossyRevPhase s)).symm ⟨b.val, h⟩)
  else none

private theorem revStateDec_enc {s : Nat} (st : LossyRevPhase s) :
    revStateDec (revStateEnc st) = some st := by
  let _ := lossyRevPhaseFintype s
  have hlt : (revStateEnc st).val < Fintype.card (LossyRevPhase s) :=
    (Fintype.equivFin (LossyRevPhase s) st).isLt
  simp only [revStateDec, dite_eq_left hlt]
  congr 1
  apply (Fintype.equivFin (LossyRevPhase s)).injective
  exact Fin.ext (by simp [revStateEnc])

private theorem revStateDec_some_eq {s : Nat} {b : Fin (2 ^ (s + 2))} {st : LossyRevPhase s}
    (h : revStateDec b = some st) :
    revStateEnc st = b := by
  let _ := lossyRevPhaseFintype s
  dsimp only [revStateDec] at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  subst h
  ext
  simp [revStateEnc]

/-- Constructive lossy simulator compressing `e * r` clean bits into `e` perfect Hamming blocks
of width `2 ^ r - 1` each, incurring at most `1` bit flip per block upon halting. -/
noncomputable def cspaceToLossyMachine {s c e r : Nat}
    (M : DetCatMachine (s + e * r) c Word) :
    DetCatMachine (s + 2) (c + e * (2 ^ r - 1)) Word where
  step x cfg :=
    let σ_c := splitCatBase cfg.2
    let σ_b := splitCatBlocks cfg.2
    match revStateDec (s := s) cfg.1 with
    | some .init =>
      let initPair := splitCleanEquiv s e r M.start
      let blks' : Fin e → Fin (2 ^ r - 1) → Bool := fun blk =>
        xorVec (hammingDecode r (σ_b blk)) (errVec r (initPair.2 blk))
      (revStateEnc (.run initPair.1), joinCat σ_c blks')
    | some (.run q_s) =>
      let q_w : Fin e → Fin r → Bool := fun blk => hammingSyndrome r (σ_b blk)
      let qM := (splitCleanEquiv s e r).symm (q_s, q_w)
      if M.halted qM then
        let blks' : Fin e → Fin (2 ^ r - 1) → Bool := fun blk => hammingDecode r (σ_b blk)
        (revStateEnc (.done (M.accept qM)), joinCat σ_c blks')
      else
        let nxt := M.step x (qM, σ_c)
        let nxtPair := splitCleanEquiv s e r nxt.1
        let blks' : Fin e → Fin (2 ^ r - 1) → Bool := fun blk =>
          xorVec (hammingDecode r (σ_b blk)) (errVec r (nxtPair.2 blk))
        (revStateEnc (.run nxtPair.1), joinCat nxt.2 blks')
    | some (.done acc) =>
      (revStateEnc (.done acc), cfg.2)
    | none => cfg
  start := revStateEnc .init
  halted b :=
    match revStateDec (s := s) b with
    | some (.done _) => true
    | _ => false
  accept b :=
    match revStateDec (s := s) b with
    | some (.done acc) => acc
    | _ => false

private theorem cspaceToLossyMachine_simulates {s c e r : Nat}
    (M : DetCatMachine (s + e * r) c Word) (x : Word)
    (τ : Fin (c + e * (2 ^ r - 1)) → Bool) :
    let L := cspaceToLossyMachine M
    let τ_c := splitCatBase τ
    let c₀ : Fin e → Fin (2 ^ r - 1) → Bool := fun blk => hammingDecode r (splitCatBlocks τ blk)
    ∀ k, (∀ j < k, M.halted (detRun M x j (M.start, τ_c)).1 = false) →
      let cfgM := detRun M x k (M.start, τ_c)
      let pair := splitCleanEquiv s e r cfgM.1
      detRun L x (k + 1) (L.start, τ) =
        (revStateEnc (.run pair.1),
          joinCat cfgM.2 (fun blk => xorVec (c₀ blk) (errVec r (pair.2 blk)))) := by
  intro L τ_c c₀ k
  induction k with
  | zero =>
    intro _
    simp only [detRun, L, cspaceToLossyMachine, revStateDec_enc]
    rfl
  | succ k ih =>
    intro hnh
    have hk := ih fun j hj => hnh j (lt_trans hj (Nat.lt_succ_self k))
    have hnhk := hnh k (Nat.lt_succ_self k)
    rw [detRun_succ_right (M := L), hk]
    dsimp only [L, cspaceToLossyMachine]
    rw [revStateDec_enc, splitCatBase_joinCat, splitCatBlocks_joinCat]
    have hq_w : (fun blk => hammingSyndrome r
        (xorVec (c₀ blk) (errVec r ((splitCleanEquiv s e r (detRun M x k (M.start, τ_c)).1).2 blk)))) =
        (splitCleanEquiv s e r (detRun M x k (M.start, τ_c)).1).2 := by
      funext blk
      dsimp only [c₀]
      exact (hammingDecode_xor_errVec r (splitCatBlocks τ blk) _).1
    have hqM : (splitCleanEquiv s e r).symm
        ((splitCleanEquiv s e r (detRun M x k (M.start, τ_c)).1).1,
          fun blk => hammingSyndrome r
            (xorVec (c₀ blk) (errVec r
              ((splitCleanEquiv s e r (detRun M x k (M.start, τ_c)).1).2 blk)))) =
        (detRun M x k (M.start, τ_c)).1 := by
      rw [hq_w, Prod.mk.eta, Equiv.symm_apply_apply]
    simp only [hqM, hnhk, Bool.false_eq_true, ↓reduceIte]
    have hdec_eq : (∀ blk, hammingDecode r
        (xorVec (c₀ blk) (errVec r
          ((splitCleanEquiv s e r (detRun M x k (M.start, τ_c)).1).2 blk))) = c₀ blk) := by
      intro blk
      dsimp only [c₀]
      exact (hammingDecode_xor_errVec r (splitCatBlocks τ blk) _).2
    simp only [hdec_eq]
    rw [detRun_succ_right]

private theorem cspaceToLossyMachine_halt_step {s c e r : Nat}
    (M : DetCatMachine (s + e * r) c Word) (x : Word)
    (qM : Fin (2 ^ (s + e * r))) (σ_c : Fin c → Bool) (σ_b : Fin e → Fin (2 ^ r - 1) → Bool)
    (hq : M.halted qM = true) :
    let pair := splitCleanEquiv s e r qM
    (cspaceToLossyMachine M).step x
      (revStateEnc (.run pair.1),
        joinCat σ_c (fun blk => xorVec (hammingDecode r (σ_b blk)) (errVec r (pair.2 blk)))) =
      (revStateEnc (.done (M.accept qM)), joinCat σ_c (fun blk => hammingDecode r (σ_b blk))) := by
  intro pair
  dsimp only [cspaceToLossyMachine]
  rw [revStateDec_enc, splitCatBase_joinCat, splitCatBlocks_joinCat]
  have hq_w : (fun blk => hammingSyndrome r
      (xorVec (hammingDecode r (σ_b blk)) (errVec r (pair.2 blk)))) = pair.2 := by
    funext blk
    exact (hammingDecode_xor_errVec r (σ_b blk) _).1
  have hqM : (splitCleanEquiv s e r).symm
      (pair.1, fun blk => hammingSyndrome r
        (xorVec (hammingDecode r (σ_b blk)) (errVec r (pair.2 blk)))) = qM := by
    rw [hq_w, Prod.mk.eta, Equiv.symm_apply_apply]
  have hdec_eq : (fun blk => hammingDecode r
      (xorVec (hammingDecode r (σ_b blk)) (errVec r (pair.2 blk)))) =
      fun blk => hammingDecode r (σ_b blk) := by
    funext blk
    exact (hammingDecode_xor_errVec r (σ_b blk) _).2
  simp only [hqM, hq, ↓reduceIte, hdec_eq]

/-- **Reverse Lossy Compression Theorem (`FMST '25`):**
`CSPACE[s + e * r, c₀] ⊆ LCSPACE[s + 2, c₀ + e * (2^r - 1), e]`, compressing `e * r` clean bits
into `e` `[2^r - 1, 2^r - 1 - r, 3]` Hamming blocks while losing at most `1` bit per block (`≤ e`
total Hamming distortion) on halt. -/
theorem fmst25_cspace_subset_lcspace (sFn cFn eFn rFn : Nat → Nat) (L : Lang)
    (hC : InCSPACE (fun n => sFn n + eFn n * rFn n) cFn L) :
    InLCSPACE (fun n => sFn n + 2) (fun n => cFn n + eFn n * (2 ^ rFn n - 1)) eFn L := by
  intro n
  obtain ⟨M, hdec⟩ := hC n
  let Sim := cspaceToLossyMachine (s := sFn n) (c := cFn n) (e := eFn n) (r := rFn n) M
  refine ⟨Sim, fun x hx => ?_⟩
  obtain ⟨habs, hτ⟩ := hdec x hx
  refine ⟨?_, ?_⟩
  · rintro ⟨b, σ⟩ hbh
    dsimp only [Sim, cspaceToLossyMachine] at hbh ⊢
    cases hdecb : revStateDec (s := sFn n) b with
    | none => simp [hdecb] at hbh
    | some ph =>
      rw [hdecb] at hbh
      cases ph with
      | init => simp at hbh
      | run _ => simp at hbh
      | done acc => exact Prod.ext (revStateDec_some_eq hdecb) rfl
  · intro τ
    let τ_c := splitCatBase τ
    let τ_b := splitCatBlocks τ
    let c₀ : Fin (eFn n) → Fin (2 ^ rFn n - 1) → Bool := fun blk => hammingDecode (rFn n) (τ_b blk)
    obtain ⟨t, ht_h, ht_d, ht_a⟩ := hτ τ_c
    obtain ⟨t₀, ht₀_le, ht₀_h, ht₀_min⟩ := detRun_first_halt M x (M.start, τ_c) t ht_h
    have heq_t : detRun M x t (M.start, τ_c) = detRun M x t₀ (M.start, τ_c) :=
      detRun_halted_const habs ht₀_h ht₀_le
    rw [heq_t] at ht_d ht_a
    have hrest_c : (detRun M x t₀ (M.start, τ_c)).2 = τ_c :=
      hammingDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht_d)
    have hsim := cspaceToLossyMachine_simulates M x τ t₀ ht₀_min
    refine ⟨t₀ + 2, ?_⟩
    dsimp only [Sim]
    rw [detRun_succ_right (M := cspaceToLossyMachine M)]
    have hsim' : detRun (cspaceToLossyMachine M) x (t₀ + 1) ((cspaceToLossyMachine M).start, τ) =
        (revStateEnc (.run (splitCleanEquiv (sFn n) (eFn n) (rFn n)
            (detRun M x t₀ (M.start, τ_c)).1).1),
          joinCat (detRun M x t₀ (M.start, τ_c)).2
            (fun blk => xorVec (hammingDecode (rFn n) (τ_b blk)) (errVec (rFn n)
              ((splitCleanEquiv (sFn n) (eFn n) (rFn n)
                (detRun M x t₀ (M.start, τ_c)).1).2 blk)))) := hsim
    rw [hsim', cspaceToLossyMachine_halt_step M x (detRun M x t₀ (M.start, τ_c)).1
      (detRun M x t₀ (M.start, τ_c)).2 τ_b ht₀_h]
    refine ⟨?_, ?_, ?_⟩
    · simp only [cspaceToLossyMachine, revStateDec_enc]
    · rw [hrest_c]
      calc
        hammingDist (joinCat τ_c (fun blk => hammingDecode (rFn n) (τ_b blk))) τ
            = hammingDist (joinCat τ_c (fun blk => hammingDecode (rFn n) (τ_b blk)))
                (joinCat τ_c τ_b) := by
              congr 1; exact (joinCat_split τ).symm
        _ ≤ hammingDist τ_c τ_c +
              ∑ blk : Fin (eFn n), hammingDist (hammingDecode (rFn n) (τ_b blk)) (τ_b blk) :=
            hammingDist_joinCat_le _ _ _ _
        _ = ∑ blk : Fin (eFn n), hammingDist (hammingDecode (rFn n) (τ_b blk)) (τ_b blk) := by
            rw [hammingDist_self, zero_add]
        _ ≤ ∑ _blk : Fin (eFn n), 1 :=
            Finset.sum_le_sum fun blk _ =>
              hammingDist_hammingDecode_le_one (rFn n) (τ_b blk)
        _ = eFn n := by simp
    · simpa only [cspaceToLossyMachine, revStateDec_enc] using ht_a

/-- Specialization to pure deterministic space (`c₀ = 0`):
`DSPACE[s + e * r] ⊆ LCSPACE[s + 2, e * (2^r - 1), e]`. -/
theorem fmst25_dspace_subset_lcspace (sFn eFn rFn : Nat → Nat) (L : Lang)
    (hD : InDetSpace (fun n => sFn n + eFn n * rFn n) L) :
    InLCSPACE (fun n => sFn n + 2) (fun n => eFn n * (2 ^ rFn n - 1)) eFn L := by
  have h := fmst25_cspace_subset_lcspace sFn (fun _ => 0) eFn rFn L hD
  rw [show (fun n => (0 : Nat) + eFn n * (2 ^ rFn n - 1)) =
      (fun n => eFn n * (2 ^ rFn n - 1)) from funext fun _ => Nat.zero_add _] at h
  exact h

end HammingBlockEncoding

/-! ## Section 4: Super-Constant Collapse Guard & Concrete `c = 8` Overflow Control -/

section CollapseGuardsAndWitnesses

/-- **Small-Error Lossy-to-`ZPP` Inclusion (`FMST '25` + `BKLS '16`):**
When `s + e log c = O(log n)` and `c = poly(n)`, `LCSPACE[s, c, e] ⊆ CNL ⊆ ZPP`. -/
theorem fmst25_small_error_lcspace_subset_zpp {sFn cFn eFn : Nat → Nat} {L : Lang}
    (K : Nat)
    (hs : ∀ n, sFn n + 2 * eFn n * Nat.clog 2 (2 * cFn n + 1) + 4 ≤ K * Nat.clog 2 (n + 2))
    (hc : ∀ n, cFn n ≤ (n + 2) ^ K)
    (hL : InLCSPACE sFn cFn eFn L) :
    InCNL L ∧ InZPP L := by
  have hC := fmst25_lcspace_subset_cspace sFn cFn eFn L hL
  have hCNL : InCNL L := cspace_to_inCNL K hs hc hC
  exact ⟨hCNL, bkls16_cnl_subset_zpp hCNL⟩

/-- **Super-Constant Error Collapse Guard (`FMST '25`):**
If every language in `LCSPACE[2, e(n) * (2^r(n) - 1), e(n)]` could be collapsed into `CNL`
(for example via an unrestricted error-recovery assumption when `e(n) = ω(1)`), then ALL of
`DSPACE(e(n) * r(n))` would collapse into `ZPP` (`DSPACE(e log n) ⊆ ZPP` for `r = log n`). -/
theorem fmst25_superconstant_error_collapse_guard (eFn rFn : Nat → Nat)
    (hCollapse : ∀ L : Lang,
      InLCSPACE (fun _ => 2) (fun n => eFn n * (2 ^ rFn n - 1)) eFn L → InCNL L) :
    ∀ L : Lang, InDetSpace (fun n => eFn n * rFn n) L → InZPP L := by
  intro L hD
  have hLC : InLCSPACE (fun _ => 2) (fun n => eFn n * (2 ^ rFn n - 1)) eFn L := by
    have h := fmst25_dspace_subset_lcspace (fun _ => 0) eFn rFn L (by simpa using hD)
    simpa using h
  exact bkls16_cnl_subset_zpp (hCollapse L hLC)

/-! ### Concrete `c = 8` Syndrome Counting & Overflow Witness -/

/-- Decode a natural number `< 256` into an `8`-bit catalytic tape. -/
def word8OfFin (m : Fin 256) : Fin 8 → Bool :=
  wordOfNat 8 m.val

/-- Encode an `8`-bit catalytic tape into `Fin 256`. -/
def finOfWord8 (σ : Fin 8 → Bool) : Fin 256 :=
  ⟨natOfWord σ, by simpa using natOfWord_lt σ⟩

private theorem word8OfFin_finOfWord8 (σ : Fin 8 → Bool) :
    word8OfFin (finOfWord8 σ) = σ :=
  wordOfNat_natOfWord σ

private theorem finOfWord8_word8OfFin (m : Fin 256) :
    finOfWord8 (word8OfFin m) = m := by
  have hnat : ∀ (c x : Nat), x < 2 ^ c → natOfWord (wordOfNat c x) = x := by
    intro c
    induction c with
    | zero => intro x hx; simp [natOfWord]; omega
    | succ c ih =>
      intro x hx
      simp only [natOfWord, wordOfNat, Fin.val_zero, Nat.testBit_zero, Fin.val_succ,
        Nat.testBit_succ]
      have hdiv : x / 2 < 2 ^ c := by rw [pow_succ'] at hx; omega
      have hih := ih (x / 2) hdiv
      have hsub : (fun i : Fin c => Nat.testBit (x / 2) i.val) = wordOfNat c (x / 2) := rfl
      rw [hsub, hih]
      by_cases hm : x % 2 = 1 <;> simp [hm] <;> omega
  exact Fin.ext (hnat 8 m.val m.isLt)

/-- Concrete equivalence `Fin 256 ≃ (Fin 8 → Bool)` for fast kernel enumeration at `c = 8`. -/
private def word8Equiv : Fin 256 ≃ (Fin 8 → Bool) where
  toFun := word8OfFin
  invFun := finOfWord8
  left_inv := finOfWord8_word8OfFin
  right_inv := word8OfFin_finOfWord8

/-- All-zero `8`-bit anchor tape. -/
def zero8 : Fin 8 → Bool := fun _ => false

/-- Bitwise Hamming weight of `m : Fin 256` computed cleanly in `Nat`. -/
private def weight256 (m : Fin 256) : Nat :=
  (Finset.univ.filter fun i : Fin 8 => Nat.testBit m.val i.val).card

private theorem hammingDist_word8OfFin_zero8 (m : Fin 256) :
    hammingDist (word8OfFin m) zero8 = weight256 m := by
  simp only [hammingDist, word8OfFin, wordOfNat, zero8, weight256]
  congr 1
  ext i
  cases Nat.testBit m.val i.val <;> simp

private theorem card_ball8_eq_card_fin256 (e : Nat) :
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 ≤ e).card =
      (Finset.univ.filter fun m : Fin 256 => weight256 m ≤ e).card := by
  symm
  refine Finset.card_bij (fun m _ => word8OfFin m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rwa [hammingDist_word8OfFin_zero8]
  · intro m₁ _ m₂ _ h
    exact word8Equiv.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨finOfWord8 σ, ?_, word8OfFin_finOfWord8 σ⟩
    rwa [← hammingDist_word8OfFin_zero8, word8OfFin_finOfWord8]

private theorem card_shell8_eq_card_fin256 (w : Nat) :
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 = w).card =
      (Finset.univ.filter fun m : Fin 256 => weight256 m = w).card := by
  symm
  refine Finset.card_bij (fun m _ => word8OfFin m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rwa [hammingDist_word8OfFin_zero8]
  · intro m₁ _ m₂ _ h
    exact word8Equiv.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨finOfWord8 σ, ?_, word8OfFin_finOfWord8 σ⟩
    rwa [← hammingDist_word8OfFin_zero8, word8OfFin_finOfWord8]

/-- **`c = 8` Ball-Size Spectrum (`e = 1, 2, 3 → 9, 37, 93` requiring `4, 6, 7` clean bits):**
Certifies the exact Hamming ball sizes (`9 = 1+8`, `37 = 1+8+28`, `93 = 1+8+28+56`),
required clean bits `Nat.clog 2 |B| = 4, 6, 7`, and exact weight-`2` shell size `28 > 9`. -/
theorem c8_ball_cardinalities_and_bits :
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 ≤ 1).card = 9 ∧
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 ≤ 2).card = 37 ∧
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 ≤ 3).card = 93 ∧
    (Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 = 2).card = 28 ∧
    Nat.clog 2 9 = 4 ∧ Nat.clog 2 37 = 6 ∧ Nat.clog 2 93 = 7 := by
  rw [card_ball8_eq_card_fin256 1, card_ball8_eq_card_fin256 2,
    card_ball8_eq_card_fin256 3, card_shell8_eq_card_fin256 2]
  decide

/-- Explicit `[8, 4, 4]` extended Hamming `4`-bit syndrome (3 Hamming parity bits on `0..6` plus
overall `8`-bit parity check). -/
def extHammingSyndrome8 (σ : Fin 8 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => xorFin (fun j : Fin 7 => σ j.castSucc && Nat.testBit (j.val + 1) 0)
  | ⟨1, _⟩ => xorFin (fun j : Fin 7 => σ j.castSucc && Nat.testBit (j.val + 1) 1)
  | ⟨2, _⟩ => xorFin (fun j : Fin 7 => σ j.castSucc && Nat.testBit (j.val + 1) 2)
  | ⟨3, _⟩ => xorFin σ

private def popcount8 (x : Nat) : Nat :=
  (if Nat.testBit x 0 then 1 else 0) + (if Nat.testBit x 1 then 1 else 0) +
  (if Nat.testBit x 2 then 1 else 0) + (if Nat.testBit x 3 then 1 else 0) +
  (if Nat.testBit x 4 then 1 else 0) + (if Nat.testBit x 5 then 1 else 0) +
  (if Nat.testBit x 6 then 1 else 0) + (if Nat.testBit x 7 then 1 else 0)

private theorem weight256_eq_popcount8 (m : Fin 256) : weight256 m = popcount8 m.val := by
  simp only [weight256, popcount8, Finset.card_filter, Fin.sum_univ_eight]
  rw [show ((0 : Fin 8) : Nat) = 0 from rfl, show ((1 : Fin 8) : Nat) = 1 from rfl,
    show ((2 : Fin 8) : Nat) = 2 from rfl, show ((3 : Fin 8) : Nat) = 3 from rfl,
    show ((4 : Fin 8) : Nat) = 4 from rfl, show ((5 : Fin 8) : Nat) = 5 from rfl,
    show ((6 : Fin 8) : Nat) = 6 from rfl, show ((7 : Fin 8) : Nat) = 7 from rfl]

private def ball1List8 : List (Fin 256) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩,
   ⟨16, by omega⟩, ⟨32, by omega⟩, ⟨64, by omega⟩, ⟨128, by omega⟩]

private def synd4ofFin (m : Fin 256) : Bool × Bool × Bool × Bool :=
  (extHammingSyndrome8 (word8OfFin m) 0, extHammingSyndrome8 (word8OfFin m) 1,
   extHammingSyndrome8 (word8OfFin m) 2, extHammingSyndrome8 (word8OfFin m) 3)

private theorem nodup_pairwise_ne {α β : Type} (l : List α) (f : α → β)
    (hn : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    intro a ha b hb hfab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hfab.symm⟩ hn.1
    · exact absurd ⟨a, ha', hfab⟩ hn.1
    · exact ih hn.2 a ha' b hb' hfab

/-- Exact `e = 1` recovery on `c = 8`: `extHammingSyndrome8` is injective across all `9` tapes in
the radius-`1` Hamming ball around `zero8`. -/
theorem c8_extHamming_inj_on_e1 :
    ∀ m₁ m₂ : Fin 256, weight256 m₁ ≤ 1 → weight256 m₂ ≤ 1 →
      extHammingSyndrome8 (word8OfFin m₁) = extHammingSyndrome8 (word8OfFin m₂) →
      m₁ = m₂ := by
  have hmem_hi : ∀ a b : Fin 16,
      popcount8 (16 * a.val + b.val) ≤ 1 →
        (⟨16 * a.val + b.val, by omega⟩ : Fin 256) ∈ ball1List8 := by decide
  have hnodup : (ball1List8.map synd4ofFin).Nodup := by decide
  have huniq := nodup_pairwise_ne ball1List8 synd4ofFin hnodup
  intro m₁ m₂ h1 h2 heq
  rw [weight256_eq_popcount8] at h1 h2
  have hmem : ∀ m : Fin 256, popcount8 m.val ≤ 1 → m ∈ ball1List8 := fun m hm => by
    have hsplit : 16 * (m.val / 16) + m.val % 16 = m.val := Nat.div_add_mod m.val 16
    have hm' := hmem_hi ⟨m.val / 16, by omega⟩ ⟨m.val % 16, by omega⟩ (by simpa [hsplit] using hm)
    have hfeq : (⟨16 * (⟨m.val / 16, by omega⟩ : Fin 16).val +
        (⟨m.val % 16, by omega⟩ : Fin 16).val, by omega⟩ : Fin 256) = m := Fin.ext hsplit
    rwa [hfeq] at hm'
  exact huniq m₁ (hmem m₁ h1) m₂ (hmem m₂ h2) (by
    simp only [synd4ofFin, congrFun heq 0, congrFun heq 1, congrFun heq 2, congrFun heq 3])

/-- **Universal Syndrome Overflow Negative Control (`c = 8`, `4` clean bits, `e' = 2`):**
Because `|B_8(2)| = 37 > 16 = 2^4` (driven by the `28`-element weight-`2` shell exceeding `9`),
*every* `4`-bit syndrome compression map `f : (Fin 8 → Bool) → Fin 16` collides on two distinct
tapes within Hamming distance `2` of `zero8`. -/
theorem c8_four_bit_syndrome_overflow (f : (Fin 8 → Bool) → Fin 16) :
    ∃ σ₁ σ₂ : Fin 8 → Bool,
      hammingDist σ₁ zero8 ≤ 2 ∧ hammingDist σ₂ zero8 ≤ 2 ∧
      σ₁ ≠ σ₂ ∧ f σ₁ = f σ₂ := by
  let B2 := Finset.univ.filter fun σ : Fin 8 → Bool => hammingDist σ zero8 ≤ 2
  have hlt : (Finset.univ : Finset (Fin 16)).card < B2.card := by
    rw [Finset.card_univ, Fintype.card_fin, c8_ball_cardinalities_and_bits.2.1]
    omega
  obtain ⟨σ₁, h1, σ₂, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => Finset.mem_univ _)
  exact ⟨σ₁, σ₂, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hne, heq⟩

/-- **Explicit `[8, 4, 4]` Syndrome Collision Witness at Distance `e' = 2`:**
The two distinct weight-`2` tapes `0b00000011` (`{0, 1}`) and `0b01001000` (`{3, 6}`) both lie
within Hamming distance `2` of `zero8` yet share the exact same `4`-bit `extHammingSyndrome8`. -/
theorem c8_extHamming_overflow_collision :
    let σ₁ : Fin 8 → Bool := word8OfFin ⟨3, by omega⟩
    let σ₂ : Fin 8 → Bool := word8OfFin ⟨72, by omega⟩
    hammingDist σ₁ zero8 = 2 ∧ hammingDist σ₂ zero8 = 2 ∧
    σ₁ ≠ σ₂ ∧ extHammingSyndrome8 σ₁ = extHammingSyndrome8 σ₂ := by
  have h1 : weight256 ⟨3, by omega⟩ = 2 := by decide
  have h2 : weight256 ⟨72, by omega⟩ = 2 := by decide
  have hne : (⟨3, by omega⟩ : Fin 256) ≠ ⟨72, by omega⟩ := by decide
  have hs0 : extHammingSyndrome8 (word8OfFin ⟨3, by omega⟩) 0 =
      extHammingSyndrome8 (word8OfFin ⟨72, by omega⟩) 0 := by decide
  have hs1 : extHammingSyndrome8 (word8OfFin ⟨3, by omega⟩) 1 =
      extHammingSyndrome8 (word8OfFin ⟨72, by omega⟩) 1 := by decide
  have hs2 : extHammingSyndrome8 (word8OfFin ⟨3, by omega⟩) 2 =
      extHammingSyndrome8 (word8OfFin ⟨72, by omega⟩) 2 := by decide
  have hs3 : extHammingSyndrome8 (word8OfFin ⟨3, by omega⟩) 3 =
      extHammingSyndrome8 (word8OfFin ⟨72, by omega⟩) 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hammingDist_word8OfFin_zero8] using h1
  · simpa [hammingDist_word8OfFin_zero8] using h2
  · intro h; exact hne (word8Equiv.injective h)
  · ext k
    fin_cases k
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3

end CollapseGuardsAndWitnesses

end PNP.FMST25LossyCatalyticCompressionCore
