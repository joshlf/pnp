/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.AKS87ExpanderWalkHittingCore
import PNP.HZ18ROBPProgressSetCore

/-!
# Hoza–Zuckerman (`2018`/`2020`) Hitter-Composed Optimal `ε`-HSG Theorem

This module formalizes the hitter-composed hitting set generator (Section 2: Claim 2.2 and
Theorem 2.3) of William M. Hoza and David Zuckerman (*Simple Optimal Hitting Sets for Small-Success
RL*, *FOCS* 2018, `doi:10.1109/focs.2018.00015`; *SIAM Journal on Computing* 49(4):811–820, 2020,
`doi:10.1137/19m1268707`), parameterized cleanly over an abstract `(1 / r²)`-PRG and an abstract
`(θ, δ)`-hitter (Goldreich 2011, `doi:10.1007/978-3-642-22670-0_24`; Bellare–Goldreich–Goldwasser
1993, `doi:10.1007/BF01275487`) together with explicit verified adapters to the repository's live
PRG and spectral-expander modules.

## Main Contents

1. **Abstract `ε`-HSG, `(θ, δ)`-Hitter, & Subprogram Fooling (`Section 1`):**
   - `IsHSG`, `IsHitter`, width/error monotonicity (`robpFools_width_mono`, `robpFools_eps_mono`),
     and `robpFools_subprogram` showing that any `γ`-PRG for width-`W` length-`r` ROBPs fools every
     shifted/truncated `(i, v) → Λ` transition within `γ`.
2. **Hitter-Composed Generator & Claim 2.2 (`Section 2`):**
   - Concrete seed representation `HZSeed X Y r tMax`, exact Equation (2.3) concatenation generator
     `hzGen`, and **Claim 2.2 (`hz18_claim2_2_hsg_correct`)**: composing any `(1 / r²)`-PRG with any
     `(1 / r², 1 / (2 W r))`-hitter yields an `ε`-HSG for width-`W`, length-`r` ROBPs (`r > 4`)
     whenever `1 < ε · (r / 4)^tMax`.
3. **Bit-Level Seed Encoding & Generic Theorem 2.3 (`Section 3`):**
   - Surjective binary decoder `decodeHZSeed` packing `HZSeed (Fin ℓ → Bool) (Fin d → Bool) r tMax`
     into `hzSeedBits ℓ d r tMax = ℓ + Nat.clog 2 tMax + tMax * (Nat.clog 2 r + d)` bits, proving
     `hz18_bitGen_isHSG` and the exact seed-length upper bound `O(m + log(w r / ε))`
     (Equations (2.11)–(2.12)).
4. **Live Endpoint Adapters (`Section 4`):**
   - **Expander-Walk Hitter Adapters (`AKS87ExpanderWalkHittingCore`):**
     direct adapter from `aks87_expander_walk_hitting` and zero-hypothesis `aks87_cube_walk_hitting`
     to `IsHitter`, plus the two-stage Bellare–Goldreich–Goldwasser (`1993`) pairwise-independent +
     expander-walk hitter (`kWise_zero_prob_le` + `aks87_expander_walk_hitting`) achieving
     `ℓ = O(m + log(1/δ))` and `d = O(log(1/θ) + log log(1/δ))` on any constant-degree spectral
     expander.
   - **Large-`r` (`r = w`) Endpoint (`Nisan '92`, `doi:10.1007/BF01305237`):**
     unconditional adapter from `NisanZuckermanRLVsSpacePRG.nisanPRG_explicit_param` yielding an
     `ε`-HSG with seed length `O(log(w r) log r + log(1 / ε))` (`O(log² r + log(1 / ε))` at
     `r = w`).
   - **Optimal Small-`r` (`r ≤ polylog w`) Endpoint (`Nisan–Zuckerman '96`,
     `doi:10.1006/jcss.1996.0004`):** unconditional adapter from
     `NisanZuckermanRLVsSpacePRG.nzPRG_poly_stretch` (and direct adapter from
     `NisanZuckermanBlockSourcePRG.nzBlockAlgRecycling_fools_robp`) yielding the optimal
     `O(log w + log(1 / ε))` seed length (`O(log w)` at `ε = 1 / w`).
   - **Intermediate-`r` Armoni Interpolation (`Armoni '98`, `doi:10.1007/3-540-49543-6_5`):**
     parameterized Theorem 2.3 Equation (2.10) bound
     `O(log(w r) log r / max{1, log log w - log log r} + log(1 / ε))`.
-/

set_option autoImplicit false

namespace PNP.HZ18HitterComposedHSGTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.AKS87ExpanderWalkHittingCore
open PNP.HZ18ROBPProgressSetCore

/-! ## Section 1: Abstract `ε`-HSG, `(θ, δ)`-Hitter, & Subprogram Fooling -/

section Interfaces

/-- **Hitting Set Generator (`IsHSG`):** `G : Seed → (Fin r → Bool)` is an `ε`-HSG for width-`W`,
length-`r` standard-order ROBPs if every such ROBP with uniform acceptance probability `≥ ε`
accepts `G s` for at least one seed `s : Seed` (Hoza–Zuckerman Equation (1.2)). -/
def IsHSG {Seed : Type} [Fintype Seed] (W r : Nat) (G : Seed → (Fin r → Bool)) (ε : ℚ) : Prop :=
  ∀ M : ROBP W r, ε ≤ robpProb M (unifDist (Fin r → Bool)) →
    ∃ s : Seed, robpEval M (G s) = true

/-- **`(θ, δ)`-Hitter (`IsHitter`):** `Hit : X → Y → Z` hits every event `E : Z → Bool` of uniform
density `≥ θ` with probability at least `1 - δ` over uniform `x : X` (Hoza–Zuckerman
Equations (2.1)–(2.2)). -/
def IsHitter {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z] [Nonempty Z]
    (Hit : X → Y → Z) (θ δ : ℚ) : Prop :=
  ∀ E : Z → Bool, θ ≤ probEvent (unifDist Z) E →
    1 - δ ≤ probEvent (unifDist X) (fun x => decide (∃ y : Y, E (Hit x y) = true))

/-- Monotonicity of `IsHSG` in the threshold `ε`: an `ε₁`-HSG is also an `ε₂`-HSG for `ε₁ ≤ ε₂`. -/
theorem isHSG_mono_eps {Seed : Type} [Fintype Seed] {W r : Nat}
    {G : Seed → (Fin r → Bool)} {ε₁ ε₂ : ℚ} (hG : IsHSG W r G ε₁) (hle : ε₁ ≤ ε₂) :
    IsHSG W r G ε₂ :=
  fun M hM => hG M (le_trans hle hM)

/-- Monotonicity of `IsHSG` under prefix truncation: truncating a length-`r` `ε`-HSG to length
`r' ≤ r` yields an `ε`-HSG for width-`W`, length-`r'` ROBPs. -/
theorem isHSG_takePrefix {Seed : Type} [Fintype Seed] {W r' r : Nat} (hrr : r' ≤ r)
    {G : Seed → (Fin r → Bool)} {ε : ℚ} (hG : IsHSG W r G ε) :
    IsHSG W r' (fun s => takePrefixBits hrr (G s)) ε := by
  intro M' hM'
  let M : ROBP W r :=
    { start := M'.start
      step := fun i w b => if hi : i.1 < r' then M'.step ⟨i.1, hi⟩ w b else w
      acc := M'.acc }
  have hrun_le : ∀ (t : Nat) (ht : t ≤ r') (x : Fin r → Bool),
      robpRunFrom M M.start 0 t (by omega)
          (fun i : Fin t => x ⟨i.1, lt_of_lt_of_le i.isLt (le_trans ht hrr)⟩) =
        robpRunFrom M' M'.start 0 t (by omega)
          (fun i : Fin t => x ⟨i.1, lt_of_lt_of_le i.isLt (le_trans ht hrr)⟩) := by
    intro t ht x
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [robpRunFrom, M]
        have htL : t < r' := ht
        simp only [Nat.zero_add, htL, ↓reduceDIte]
        rw [ih (Nat.le_of_lt ht)]
  have hrun_ge : ∀ (d : Nat) (hd : r' + d ≤ r) (x : Fin r → Bool),
      robpRunFrom M M.start 0 (r' + d) (by omega)
          (fun i : Fin (r' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt hd⟩) =
        robpRunFrom M' M'.start 0 r' (by omega) (takePrefixBits hrr x) := by
    intro d hd x
    induction d with
    | zero =>
        rw [robpRunFrom_congr_len M M.start 0 (Nat.add_zero r')]
        exact hrun_le r' le_rfl x
    | succ d ih =>
        dsimp only [robpRunFrom]
        have hstep : M.step ⟨0 + (r' + d), by omega⟩
            (robpRunFrom M M.start 0 (r' + d) (by omega)
              (fun i : Fin (r' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩))
            (x ⟨r' + d, by omega⟩) =
            robpRunFrom M M.start 0 (r' + d) (by omega)
              (fun i : Fin (r' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩) := by
          dsimp only [M]
          have hnot : ¬ (r' + d < r') := by omega
          simp [hnot]
        exact hstep.trans (ih (by omega))
  have heval : ∀ x : Fin r → Bool, robpEval M x = robpEval M' (takePrefixBits hrr x) := by
    intro x
    unfold robpEval
    have hsplit : r = r' + (r - r') := by omega
    rw [robpRunFrom_congr_len M M.start 0 hsplit]
    exact congrArg M'.acc (hrun_ge (r - r') (by omega) x)
  have hprob : robpProb M (unifDist (Fin r → Bool)) = robpProb M' (unifDist (Fin r' → Bool)) := by
    unfold robpProb
    have h1 : probEvent (unifDist (Fin r → Bool)) (robpEval M) =
        probEvent (unifDist (Fin r → Bool)) (fun x => robpEval M' (takePrefixBits hrr x)) := by
      congr 1; funext x; exact heval x
    rw [h1, ← probEvent_mapDist, mapDist_takePrefixBits_unif hrr]
  obtain ⟨s, hs⟩ := hG M (hprob.symm ▸ hM')
  exact ⟨s, (heval (G s)).symm.trans hs⟩

/-- Error monotonicity of `robpFools`. -/
theorem robpFools_mono_eps {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W L : Nat} {G : Seed → (Fin L → Bool)} {ε₁ ε₂ : ℚ}
    (hG : robpFools W L G ε₁) (hle : ε₁ ≤ ε₂) :
    robpFools W L G ε₂ :=
  fun M => le_trans (hG M) hle

/-- Width monotonicity of `robpFools`: a PRG fooling width-`W₂` ROBPs also fools width-`W₁` ROBPs
for every `W₁ ≤ W₂`. -/
theorem robpFools_width_mono {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W₁ W₂ L : Nat} (hW : W₁ ≤ W₂) {G : Seed → (Fin L → Bool)} {ε : ℚ}
    (hG : robpFools W₂ L G ε) :
    robpFools W₁ L G ε := by
  intro M₁
  let M₂ : ROBP W₂ L :=
    { start := ⟨M₁.start.1, lt_of_lt_of_le M₁.start.isLt hW⟩
      step := fun i s b =>
        if hs : s.1 < W₁ then
          let s' := M₁.step i ⟨s.1, hs⟩ b
          ⟨s'.1, lt_of_lt_of_le s'.isLt hW⟩
        else s
      acc := fun s => if hs : s.1 < W₁ then M₁.acc ⟨s.1, hs⟩ else false }
  have hrun : ∀ (m : Nat) (hm : 0 + m ≤ L) (bits : Fin m → Bool),
      robpRunFrom M₂ M₂.start 0 m hm bits =
        ⟨(robpRunFrom M₁ M₁.start 0 m hm bits).1,
          lt_of_lt_of_le (robpRunFrom M₁ M₁.start 0 m hm bits).isLt hW⟩ := by
    intro m hm bits
    induction m with
    | zero => rfl
    | succ m ih =>
        dsimp only [robpRunFrom]
        rw [ih (by omega)]
        dsimp only [M₂]
        have hlt : (robpRunFrom M₁ M₁.start 0 m (by omega)
            (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 < W₁ :=
          (robpRunFrom M₁ M₁.start 0 m (by omega) _).isLt
        simp [hlt]
  have heval : ∀ x : Fin L → Bool, robpEval M₂ x = robpEval M₁ x := by
    intro x
    unfold robpEval
    rw [hrun L (by omega) x]
    dsimp only [M₂]
    have hlt := (robpRunFrom M₁ M₁.start 0 L (by omega) x).isLt
    simp [hlt]
  have hprob : ∀ D : NisanZuckermanExtractorCore.Dist (Fin L → Bool),
      robpProb M₂ D = robpProb M₁ D := by
    intro D
    unfold robpProb
    congr 1; funext x; exact heval x
  simpa only [hprob] using hG M₂

/-- **Subprogram Fooling Lemma (`robpFools_subprogram`):**
if `BaseGen : Z → (Fin r → Bool)` `γ`-fools every width-`W`, length-`r` ROBP, then for every
`M : ROBP W r`, every starting vertex `(i, v)` with `i + h ≤ r`, and every target set
`Λ ⊆ Fin W`, the probability that `BaseGen(U_Z)|_h` drives `M` from `(i, v)` into `Λ` lies within
`γ` of `reachSetProb M i (i + h) _ _ v Λ`. -/
theorem robpFools_subprogram {Z : Type} [Fintype Z] [Nonempty Z]
    {W r : Nat} {BaseGen : Z → (Fin r → Bool)} {γ : ℚ}
    (hBase : robpFools W r BaseGen γ)
    (M : ROBP W r) (i h : Nat) (hih : i + h ≤ r) (v : Fin W) (Λ : Finset (Fin W)) :
    |probEvent (unifDist Z)
        (fun z => decide (robpRunFrom M v i h hih (takePrefixBits (by omega) (BaseGen z)) ∈ Λ)) -
      reachSetProb M i (i + h) (by omega) hih v Λ| ≤ γ := by
  let M' : ROBP W r :=
    { start := v
      step := fun k s b => if hk : k.1 < h then M.step ⟨i + k.1, by omega⟩ s b else s
      acc := fun s => decide (s ∈ Λ) }
  have hrun_le : ∀ (t : Nat) (ht : t ≤ h) (x : Fin r → Bool),
      robpRunFrom M' v 0 t (by omega) (fun k : Fin t => x ⟨k.1, by omega⟩) =
        robpRunFrom M v i t (by omega) (fun k : Fin t => x ⟨k.1, by omega⟩) := by
    intro t ht x
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [robpRunFrom, M']
        have ht' : t < h := ht
        simp only [Nat.zero_add, ht', ↓reduceDIte]
        rw [ih (Nat.le_of_lt ht)]
  have hrun_ge : ∀ (d : Nat) (hd : h + d ≤ r) (x : Fin r → Bool),
      robpRunFrom M' v 0 (h + d) (by omega) (fun k : Fin (h + d) => x ⟨k.1, by omega⟩) =
        robpRunFrom M v i h hih (takePrefixBits (by omega) x) := by
    intro d hd x
    induction d with
    | zero =>
        rw [robpRunFrom_congr_len M' v 0 (Nat.add_zero h)]
        exact hrun_le h le_rfl x
    | succ d ih =>
        dsimp only [robpRunFrom]
        have hstep : M'.step ⟨0 + (h + d), by omega⟩
            (robpRunFrom M' v 0 (h + d) (by omega) (fun k : Fin (h + d) => x ⟨k.1, by omega⟩))
            (x ⟨h + d, by omega⟩) =
            robpRunFrom M' v 0 (h + d) (by omega) (fun k : Fin (h + d) => x ⟨k.1, by omega⟩) := by
          dsimp only [M']
          have hnot : ¬ (h + d < h) := by omega
          simp [hnot]
        exact hstep.trans (ih (by omega))
  have heval : ∀ x : Fin r → Bool,
      robpEval M' x = decide (robpRunFrom M v i h hih (takePrefixBits (by omega) x) ∈ Λ) := by
    intro x
    unfold robpEval
    have hsplit : r = h + (r - h) := by omega
    rw [robpRunFrom_congr_len M' v 0 hsplit]
    exact congrArg M'.acc (hrun_ge (r - h) (by omega) x)
  have hgen_eq : robpProb M' (mapDist BaseGen (unifDist Z)) =
      probEvent (unifDist Z)
        (fun z => decide (robpRunFrom M v i h hih (takePrefixBits (by omega) (BaseGen z)) ∈ Λ)) := by
    unfold robpProb
    rw [probEvent_mapDist]
    congr 1; funext z; exact heval (BaseGen z)
  have hunif_eq : robpProb M' (unifDist (Fin r → Bool)) =
      reachSetProb M i (i + h) (by omega) hih v Λ := by
    unfold robpProb
    rw [reachSetProb_eq_probEvent]
    have h1 : probEvent (unifDist (Fin r → Bool)) (robpEval M') =
        probEvent (unifDist (Fin r → Bool))
          (fun x => decide (robpRunFrom M v i h hih (takePrefixBits (by omega) x) ∈ Λ)) := by
      congr 1; funext x; exact heval x
    rw [h1,
      ← probEvent_mapDist (takePrefixBits (by omega : h ≤ r)) (unifDist (Fin r → Bool))
        (fun bits => decide (robpRunFrom M v i h hih bits ∈ Λ)),
      mapDist_takePrefixBits_unif]
    have hsub : i + h - i = h := by omega
    let eSub : (Fin h → Bool) ≃ (Fin (i + h - i) → Bool) :=
      Equiv.piCongrLeft' (fun _ => Bool) (finCongr hsub.symm)
    unfold probEvent
    have hsum := Fintype.sum_bijective eSub eSub.bijective
      (fun bits : Fin h → Bool =>
        if decide (robpRunFrom M v i (i + h - i) (by omega) (eSub bits) ∈ Λ) = true then
          (unifDist (Fin (i + h - i) → Bool)).p (eSub bits)
        else 0)
      (fun bits : Fin (i + h - i) → Bool =>
        if decide (robpRunFrom M v i (i + h - i) (by omega) bits ∈ Λ) = true then
          (unifDist (Fin (i + h - i) → Bool)).p bits
        else 0)
      (fun _ => rfl)
    rw [← hsum]
    have hcard : Fintype.card (Fin (i + h - i) → Bool) = Fintype.card (Fin h → Bool) := by
      simp [hsub]
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hrun : robpRunFrom M v i (i + h - i) (by omega) (eSub bits) =
        robpRunFrom M v i h hih bits := by
      rw [robpRunFrom_congr_len M v i hsub]
      congr 1
    rw [hrun]
    simp only [unifDist_apply, hcard]
  have hfool := hBase M'
  rw [hgen_eq, hunif_eq] at hfool
  exact hfool

end Interfaces

/-! ## Section 2: Hitter-Composed Generator (`Eq. 2.3`) & Claim 2.2 -/

section Claim22

/-- Concrete seed structure for the Hoza–Zuckerman hitter-composed generator `hzGen`
(Equation (2.3)): an outer hitter seed `x : X`, active chunk count `tIdx : Fin tMax` (representing
`t = tIdx.1 + 1 ∈ {1, ..., tMax}`), chunk lengths `lens k` (representing `r_k = (lens k).1 + 1`),
and inner hitter seeds `ys k : Y`. -/
structure HZSeed (X Y : Type) (r tMax : Nat) : Type where
  -- Outer seed `x ∈ {0, 1}^ℓ` fed to the hitter.
  x : X
  -- Zero-indexed chunk count `tIdx ∈ {0, ..., tMax - 1}` representing `t = tIdx + 1` chunks.
  tIdx : Fin tMax
  -- Per-chunk length indices `lens k ∈ {0, ..., r - 1}` representing `r_k = lens k + 1` bits.
  lens : Fin tMax → Fin r
  -- Per-chunk inner hitter seeds `y_1, ..., y_{tMax} ∈ {0, 1}^d`.
  ys : Fin tMax → Y

/-- `Fintype` equivalence flattening `HZSeed X Y r tMax` into a canonical product type. -/
def hzSeedEquiv (X Y : Type) (r tMax : Nat) :
    HZSeed X Y r tMax ≃ X × Fin tMax × (Fin tMax → Fin r) × (Fin tMax → Y) where
  toFun s := (s.x, s.tIdx, s.lens, s.ys)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance for `HZSeed X Y r tMax`. -/
instance instFintypeHZSeed {X Y : Type} [Fintype X] [Fintype Y] (r tMax : Nat) :
    Fintype (HZSeed X Y r tMax) :=
  Fintype.ofEquiv _ (hzSeedEquiv X Y r tMax).symm

/-- Exact cardinality of `HZSeed X Y r tMax`: `|X| * tMax * r^tMax * |Y|^tMax`. -/
theorem card_hzSeed {X Y : Type} [Fintype X] [Fintype Y] (r tMax : Nat) :
    Fintype.card (HZSeed X Y r tMax) =
      Fintype.card X * tMax * r ^ tMax * Fintype.card Y ^ tMax := by
  rw [Fintype.card_congr (hzSeedEquiv X Y r tMax)]
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- Convert a list of chunk bitstrings into their flat concatenation `List Bool`. -/
def concatChunks : List (List Bool) → List Bool
  | [] => []
  | c :: cs => c ++ concatChunks cs

/-- The first `k` chunks extracted from a seed `s : HZSeed X Y r tMax` via `BaseGen` and `Hit`. -/
def hzChunkList {X Y Z : Type} {r tMax : Nat}
    (BaseGen : Z → (Fin r → Bool)) (Hit : X → Y → Z)
    (s : HZSeed X Y r tMax) : (k : Nat) → k ≤ tMax → List Bool
  | 0, _ => []
  | k + 1, hk =>
      let prev := hzChunkList BaseGen Hit s k (by omega)
      let len_k := (s.lens ⟨k, by omega⟩).1 + 1
      let bits_k : List Bool :=
        List.ofFn (takePrefixBits (show len_k ≤ r by omega)
          (BaseGen (Hit s.x (s.ys ⟨k, by omega⟩))))
      prev ++ bits_k

/-- **Hoza–Zuckerman Hitter-Composed Generator (`hzGen`, Equation (2.3)):**
outputs the concatenation `BaseGen(Hit(x, y_1))|_{r_1} ∘ ⋯ ∘ BaseGen(Hit(x, y_t))|_{r_t}`
truncated/padded to length `r` (exact concatenation whenever `r_1 + ⋯ + r_t = r`). -/
def hzGen {X Y Z : Type} {r tMax : Nat}
    (BaseGen : Z → (Fin r → Bool)) (Hit : X → Y → Z)
    (s : HZSeed X Y r tMax) : Fin r → Bool :=
  let raw := hzChunkList BaseGen Hit s (s.tIdx.1 + 1) (by omega)
  fun j => raw.getD j.1 false

/-- Running an ROBP on a `List Bool` prefix `l₁ ++ l₂` of lengths `a` and `b` equals running on
`l₁` followed by `l₂`. -/
theorem robpRunFrom_list_append {W r : Nat} (M : ROBP W r) (v : Fin W) (k : Nat)
    (l₁ l₂ : List Bool) (hk : k + (l₁.length + l₂.length) ≤ r) :
    robpRunFrom M v k (l₁.length + l₂.length) hk
        (fun t => (l₁ ++ l₂).getD t.1 false) =
      robpRunFrom M
        (robpRunFrom M v k l₁.length (by omega) (fun t => l₁.getD t.1 false))
        (k + l₁.length) l₂.length (by omega) (fun t => l₂.getD t.1 false) := by
  rw [robpRunFrom_add]
  have h1 : (splitAddBits (a := l₁.length) (b := l₂.length)
      (fun t => (l₁ ++ l₂).getD t.1 false)).1 = fun t => l₁.getD t.1 false := by
    funext t
    simp only [splitAddBits, List.getD_eq_getElem?_getD, List.getElem?_append_left t.isLt]
  have h2 : (splitAddBits (a := l₁.length) (b := l₂.length)
      (fun t => (l₁ ++ l₂).getD t.1 false)).2 = fun t => l₂.getD t.1 false := by
    funext t
    simp only [splitAddBits, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right l₁.length t.1), Nat.add_sub_cancel_left]
  rw [h1, h2]

/-- Reading `List.ofFn f` via `getD · false` recovers `f` identically. -/
theorem getD_ofFn_eq {m : Nat} (f : Fin m → Bool) :
    (fun t : Fin m => (List.ofFn f).getD t.1 false) = f := by
  funext t
  simp [List.getD_eq_getElem?_getD, t.isLt]

/-- **Union Bound for Hitter Good Outer Seed (`exists_universal_hitter_seed`):**
given any `(1 / r², δ)`-hitter `Hit : X → Y → Z` with `W * r * δ < 1` (in particular
`δ ≤ 1 / (2 * W * r)` with `0 < W`, `0 < r`) and events `E : Fin r × Fin W → Z → Bool` each of
density `≥ 1 / r²`, there exists a single outer seed `xStar : X` that simultaneously hits every
`E (i, v)`. -/
theorem exists_universal_hitter_seed {X Y Z : Type}
    [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z] [Nonempty Z]
    {W r : Nat} {Hit : X → Y → Z} {θ δ : ℚ}
    (hHit : IsHitter Hit θ δ)
    (hdelta : (W : ℚ) * (r : ℚ) * δ < 1)
    (E : Fin r × Fin W → Z → Bool)
    (hE : ∀ p : Fin r × Fin W, θ ≤ probEvent (unifDist Z) (E p)) :
    ∃ xStar : X, ∀ p : Fin r × Fin W, ∃ y : Y, E p (Hit xStar y) = true := by
  classical
  let bad : Fin r × Fin W → X → Bool := fun p x =>
    !(decide (∃ y : Y, E p (Hit x y) = true))
  have hbad_le : ∀ p : Fin r × Fin W, probEvent (unifDist X) (bad p) ≤ δ := by
    intro p
    dsimp only [bad]
    rw [probEvent_compl]
    have hh := hHit (E p) (hE p)
    linarith
  let anyBad : X → Bool := fun x => decide (∃ p : Fin r × Fin W, bad p x = true)
  have hunion : probEvent (unifDist X) anyBad ≤ ∑ p : Fin r × Fin W, probEvent (unifDist X) (bad p) := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    cases hA : anyBad x with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact (unifDist X).nonneg x
          · exact le_rfl
    | true =>
        simp only [↓reduceIte]
        have hex : ∃ p : Fin r × Fin W, bad p x = true := by
          simpa [anyBad] using hA
        obtain ⟨p₀, hp₀⟩ := hex
        have hterm : (unifDist X).p x = (if bad p₀ x = true then (unifDist X).p x else 0) := by
          simp [hp₀]
        calc
          (unifDist X).p x = (if bad p₀ x = true then (unifDist X).p x else 0) := hterm
          _ ≤ ∑ p : Fin r × Fin W, if bad p x = true then (unifDist X).p x else 0 :=
                Finset.single_le_sum
                  (f := fun p : Fin r × Fin W => if bad p x = true then (unifDist X).p x else 0)
                  (fun p _ => by split_ifs; exact (unifDist X).nonneg x; exact le_rfl)
                  (Finset.mem_univ p₀)
  have hsum_lt : probEvent (unifDist X) anyBad < 1 := by
    calc
      probEvent (unifDist X) anyBad
          ≤ ∑ p : Fin r × Fin W, probEvent (unifDist X) (bad p) := hunion
      _ ≤ ∑ _p : Fin r × Fin W, δ := Finset.sum_le_sum fun p _ => hbad_le p
      _ = (W : ℚ) * (r : ℚ) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
      _ < 1 := hdelta
  have hex_good : ∃ x : X, anyBad x = false := by
    by_contra hall
    push Not at hall
    have hall_true : ∀ x : X, anyBad x = true := fun x => Bool.eq_true_of_not_eq_false (hall x)
    have hone : probEvent (unifDist X) anyBad = 1 := by
      unfold probEvent
      simp only [hall_true, ↓reduceIte]
      exact (unifDist X).sum_one
    linarith
  obtain ⟨xStar, hxStar⟩ := hex_good
  refine ⟨xStar, fun p => ?_⟩
  by_contra hno
  have hbadp : bad p xStar = true := by
    dsimp only [bad]
    simp [hno]
  have hany : anyBad xStar = true := by
    simp only [anyBad, decide_eq_true_eq]
    exact ⟨p, hbadp⟩
  rw [hxStar] at hany
  exact Bool.false_ne_true hany

private theorem list_ofFn_takePrefixBits_congr {r a b : Nat} (hab : a = b)
    (ha : a ≤ r) (hb : b ≤ r) {x y : Fin r → Bool} (hxy : x = y) :
    List.ofFn (takePrefixBits ha x) = List.ofFn (takePrefixBits hb y) := by
  subst hab
  subst hxy
  rfl

private structure ProgressChoice {W r : Nat} (M : ROBP W r) (p : Fin r × Fin W) where
  h : Nat
  hh : 1 ≤ h
  hih : p.1.1 + h ≤ r
  Λ : Finset (Fin W)
  hreach : 2 / (r : ℚ) ^ 2 ≤ reachSetProb M p.1.1 (p.1.1 + h) (by omega) hih p.2 Λ
  hprog : (p.1.1 + h = r ∧ Λ = acceptSet M) ∨
    ∀ u ∈ Λ, acceptProbFrom M p.1.1 (Nat.le_of_lt p.1.isLt) p.2 * ((r : ℚ) / 4) ≤
      acceptProbFrom M (p.1.1 + h) hih u

/-- **Hoza–Zuckerman Claim 2.2 (Correctness of the Hitter-Composed `ε`-HSG):**
assume `4 < r`, `0 < W`, `0 < ε`, `1 ≤ tMax`, and `1 < ε · (r / 4)^tMax`.
If `BaseGen : Z → (Fin r → Bool)` is a `(1 / r²)`-PRG for width-`W`, length-`r` ROBPs and
`Hit : X → Y → Z` is a `(1 / r², 1 / (2 W r))`-hitter, then `hzGen BaseGen Hit` is an `ε`-HSG for
width-`W`, length-`r` ROBPs. -/
theorem hz18_claim2_2_hsg_correct {X Y Z : Type}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    {W r tMax : Nat} (hW : 0 < W) (hr : 4 < r) (htMax : 1 ≤ tMax)
    {ε : ℚ} (hε : 0 < ε) (htBound : (1 : ℚ) < ε * ((r : ℚ) / 4) ^ tMax)
    {BaseGen : Z → (Fin r → Bool)}
    (hBase : robpFools W r BaseGen (1 / (r : ℚ) ^ 2))
    {Hit : X → Y → Z}
    (hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))) :
    IsHSG W r (hzGen (tMax := tMax) BaseGen Hit) ε := by
  intro M hM
  classical
  -- Step 1: Choose Lemma 2.1 progress data `(h(i, v), Λ(i, v))` for every non-final `(i, v)`.
  let progData : (p : Fin r × Fin W) → ProgressChoice M p := fun p =>
    let hlem := hz18_lemma2_1_progress_set M hr p.1.1 p.1.isLt p.2
    let h := Classical.choose hlem
    let hh1 := Classical.choose_spec hlem
    let hh := Classical.choose hh1
    let hh2 := Classical.choose_spec hh1
    let hih := Classical.choose hh2
    let hh3 := Classical.choose_spec hh2
    let Λ := Classical.choose hh3
    let hspec := Classical.choose_spec hh3
    ⟨h, hh, hih, Λ, hspec.2.1, hspec.2.2.1⟩
  let hStep (p : Fin r × Fin W) : Nat := (progData p).h
  let ΛSet (p : Fin r × Fin W) : Finset (Fin W) := (progData p).Λ
  have hhStep_ge1 : ∀ p, 1 ≤ hStep p := fun p => (progData p).hh
  have hhStep_le : ∀ p, p.1.1 + hStep p ≤ r := fun p => (progData p).hih
  -- Step 2: Define the hitting event `E p` for each `(i, v) : Fin r × Fin W` and verify density ≥ 1/r².
  let E : Fin r × Fin W → Z → Bool := fun p z =>
    decide (robpRunFrom M p.2 p.1.1 (hStep p) (hhStep_le p)
      (takePrefixBits (show hStep p ≤ r by have := hhStep_le p; omega) (BaseGen z)) ∈ ΛSet p)
  have hE_dense : ∀ p : Fin r × Fin W, 1 / (r : ℚ) ^ 2 ≤ probEvent (unifDist Z) (E p) := by
    intro p
    have hf := robpFools_subprogram hBase M p.1.1 (hStep p) (hhStep_le p) p.2 (ΛSet p)
    have hreach : 2 / (r : ℚ) ^ 2 ≤
        reachSetProb M p.1.1 (p.1.1 + hStep p) (by omega) (hhStep_le p) p.2 (ΛSet p) :=
      (progData p).hreach
    have hdiff := (abs_le.mp hf).1
    have hsub : 2 / (r : ℚ) ^ 2 - 1 / (r : ℚ) ^ 2 = 1 / (r : ℚ) ^ 2 := by ring
    dsimp only [E]
    linarith
  have hdelta_lt : (W : ℚ) * (r : ℚ) * (1 / (2 * (W : ℚ) * (r : ℚ))) < 1 := by
    have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hWrne : (W : ℚ) * (r : ℚ) ≠ 0 := ne_of_gt (mul_pos hWpos hrpos)
    have heq : (W : ℚ) * (r : ℚ) * (1 / (2 * (W : ℚ) * (r : ℚ))) = 1 / 2 := by
      field_simp [hWrne]
    linarith
  obtain ⟨xStar, hxStar⟩ := exists_universal_hitter_seed hHit hdelta_lt E hE_dense
  let yChoice (p : Fin r × Fin W) : Y := Classical.choose (hxStar p)
  have hyChoice_spec : ∀ p : Fin r × Fin W,
      robpRunFrom M p.2 p.1.1 (hStep p) (hhStep_le p)
        (takePrefixBits (show hStep p ≤ r by have := hhStep_le p; omega)
          (BaseGen (Hit xStar (yChoice p)))) ∈ ΛSet p := by
    intro p
    have hs := Classical.choose_spec (hxStar p)
    simpa only [E, yChoice, decide_eq_true_eq] using hs
  -- Step 3: Inductively build chunk trajectories from `(0, M.start)` until hitting `acceptSet M`.
  have hbuild : ∀ (k : Nat) (hkMax : k < tMax),
      ∃ (layer : Nat) (hlayer : layer ≤ r) (v : Fin W) (t : Nat) (ht_pos : 1 ≤ t) (ht_le : t ≤ k + 1)
        (lens : Fin tMax → Fin r) (ys : Fin tMax → Y),
        let raw := hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ t (by omega)
        raw.length = layer ∧
        robpRunFrom M M.start 0 layer (by omega) (fun j => raw.getD j.1 false) = v ∧
        ((layer = r ∧ v ∈ acceptSet M) ∨
          (t = k + 1 ∧ layer < r ∧ ε * ((r : ℚ) / 4) ^ t ≤ acceptProbFrom M layer hlayer v)) := by
    intro k hkMax
    induction k with
    | zero =>
        -- Take step 1 from `(0, M.start)` using `progData (⟨0, _⟩, M.start)`.
        let p₀ : Fin r × Fin W := (⟨0, by omega⟩, M.start)
        have hlen0_pos : 1 ≤ hStep p₀ := hhStep_ge1 p₀
        have hlen0_le : hStep p₀ ≤ r := by have := hhStep_le p₀; omega
        let lens : Fin tMax → Fin r := fun _ => ⟨hStep p₀ - 1, by omega⟩
        let ys : Fin tMax → Y := fun _ => yChoice p₀
        let raw := hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ 1 (by omega)
        have hraw_eq : raw = List.ofFn (takePrefixBits hlen0_le (BaseGen (Hit xStar (yChoice p₀)))) := by
          dsimp only [raw, hzChunkList]
          rw [List.nil_append]
          exact list_ofFn_takePrefixBits_congr (by dsimp only [lens]; omega) _ _
            (by dsimp only [ys])
        have hraw_len : raw.length = hStep p₀ := by rw [hraw_eq, List.length_ofFn]
        let v₁ := robpRunFrom M M.start 0 (hStep p₀) (hhStep_le p₀)
          (takePrefixBits hlen0_le (BaseGen (Hit xStar (yChoice p₀))))
        have hv₁_mem : v₁ ∈ ΛSet p₀ := hyChoice_spec p₀
        have hrun1 : robpRunFrom M M.start 0 (hStep p₀) (by omega)
            (fun j => raw.getD j.1 false) = v₁ := by
          dsimp only [v₁]
          congr 1
          rw [hraw_eq]
          exact getD_ofFn_eq _
        refine ⟨hStep p₀, hlen0_le, v₁, 1, le_rfl, le_rfl, lens, ys, hraw_len, hrun1, ?_⟩
        rcases (progData p₀).hprog with ⟨hir, hΛ⟩ | hband
        · refine Or.inl ⟨by simpa [p₀] using hir, ?_⟩
          rwa [← hΛ]
        · have hprob1 : ε * ((r : ℚ) / 4) ^ 1 ≤ acceptProbFrom M (hStep p₀) hlen0_le v₁ := by
            have hb := hband v₁ hv₁_mem
            have h0 : acceptProbFrom M 0 (Nat.zero_le r) M.start =
                robpProb M (unifDist (Fin r → Bool)) := acceptProbFrom_zero_eq_robpProb M
            have hcast : acceptProbFrom M (0 + hStep p₀) (hhStep_le p₀) v₁ =
                acceptProbFrom M (hStep p₀) hlen0_le v₁ :=
              acceptProbFrom_congr M (Nat.zero_add _) _ v₁
            rw [hcast] at hb
            have hge0 : (0 : ℚ) ≤ (r : ℚ) / 4 := by positivity
            calc
              ε * ((r : ℚ) / 4) ^ 1 = ε * ((r : ℚ) / 4) := by ring
              _ ≤ acceptProbFrom M 0 (Nat.zero_le r) M.start * ((r : ℚ) / 4) :=
                    mul_le_mul_of_nonneg_right (h0.symm ▸ hM) hge0
              _ ≤ acceptProbFrom M (hStep p₀) hlen0_le v₁ := hb
          by_cases hfull : hStep p₀ = r
          · refine Or.inl ⟨hfull, ?_⟩
            have hfin := acceptProbFrom_congr M hfull hlen0_le v₁
            rw [acceptProbFrom_final] at hfin
            have hpos : (0 : ℚ) < ε * ((r : ℚ) / 4) ^ 1 := by positivity
            have hacc_true : M.acc v₁ = true := by
              by_contra hfalse
              have hf : M.acc v₁ = false := Bool.eq_false_iff.mpr hfalse
              rw [hf] at hfin
              simp only [Bool.false_eq_true, ↓reduceIte] at hfin
              linarith
            exact (mem_acceptSet M v₁).mpr hacc_true
          · exact Or.inr ⟨rfl, by omega, hprob1⟩
    | succ k ih =>
        obtain ⟨layer, hlayer, v, t, ht_pos, ht_le, lens, ys, hraw_len, hrun, hstate⟩ :=
          ih (by omega)
        rcases hstate with ⟨hlyr_r, hv_acc⟩ | ⟨ht_eq, hlyr_lt, hprob_ge⟩
        · -- Already reached `acceptSet M` at layer `r`: keep same trajectory.
          exact ⟨layer, hlayer, v, t, ht_pos, by omega, lens, ys, hraw_len, hrun,
            Or.inl ⟨hlyr_r, hv_acc⟩⟩
        · -- Not yet at layer `r` and `t = k + 1 < tMax`: extend by one Lemma 2.1 step.
          have htt : t < tMax := by omega
          let p : Fin r × Fin W := (⟨layer, hlyr_lt⟩, v)
          have hlen_pos : 1 ≤ hStep p := hhStep_ge1 p
          have hlen_le : layer + hStep p ≤ r := hhStep_le p
          let lens' : Fin tMax → Fin r := fun j =>
            if j.1 = t then ⟨hStep p - 1, by omega⟩ else lens j
          let ys' : Fin tMax → Y := fun j =>
            if j.1 = t then yChoice p else ys j
          have hprefix_eq : ∀ (m : Nat) (hm : m ≤ t),
              hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens', ys'⟩ m (by omega) =
                hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ m (by omega) := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
                dsimp only [hzChunkList]
                rw [ihm (by omega)]
                have hne : m ≠ t := by omega
                have hl : lens' ⟨m, by omega⟩ = lens ⟨m, by omega⟩ := by
                  dsimp only [lens']; simp [hne]
                have hy : ys' ⟨m, by omega⟩ = ys ⟨m, by omega⟩ := by
                  dsimp only [ys']; simp [hne]
                congr 1
                exact list_ofFn_takePrefixBits_congr (by rw [hl]) _ _ (by rw [hy])
          let prevRaw := hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ t (by omega)
          let chunk : List Bool :=
            List.ofFn (takePrefixBits (show hStep p ≤ r by omega)
              (BaseGen (Hit xStar (yChoice p))))
          have hnew_raw :
              hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens', ys'⟩ (t + 1) (by omega) =
                prevRaw ++ chunk := by
            dsimp only [hzChunkList, prevRaw, chunk]
            rw [hprefix_eq t le_rfl]
            congr 1
            have hl : (lens' ⟨t, htt⟩).1 + 1 = hStep p := by
              dsimp only [lens']; simp; omega
            have hy : ys' ⟨t, htt⟩ = yChoice p := by
              dsimp only [ys']; simp
            exact list_ofFn_takePrefixBits_congr hl _ _ (by rw [hy])
          have hnew_len : (prevRaw ++ chunk).length = layer + hStep p := by
            rw [List.length_append, hraw_len, List.length_ofFn]
          let v' := robpRunFrom M v layer (hStep p) hlen_le
            (takePrefixBits (show hStep p ≤ r by omega) (BaseGen (Hit xStar (yChoice p))))
          have hv'_mem : v' ∈ ΛSet p := hyChoice_spec p
          have hnew_run :
              robpRunFrom M M.start 0 (layer + hStep p) (by omega)
                  (fun j => (prevRaw ++ chunk).getD j.1 false) = v' := by
            have hlen_c : layer + hStep p = prevRaw.length + chunk.length := by
              rw [hraw_len, List.length_ofFn]
            rw [robpRunFrom_congr_len M M.start 0 hlen_c,
              robpRunFrom_list_append M M.start 0 prevRaw chunk (by omega)]
            have h1 : robpRunFrom M M.start 0 prevRaw.length (by omega)
                (fun j => prevRaw.getD j.1 false) = v := by
              rw [robpRunFrom_congr_len M M.start 0 hraw_len]
              exact hrun
            rw [h1]
            have h0layer : 0 + prevRaw.length = layer := by rw [Nat.zero_add, hraw_len]
            have hchunk_len : chunk.length = hStep p := List.length_ofFn
            rw [robpRunFrom_congr_start M v h0layer,
              robpRunFrom_congr_len M v layer hchunk_len]
            dsimp only [v', chunk]
            congr 1
            exact getD_ofFn_eq _
          refine ⟨layer + hStep p, hlen_le, v', t + 1, by omega, by omega, lens', ys', ?_, ?_, ?_⟩
          · rw [hnew_raw]; exact hnew_len
          · rw [hnew_raw]; exact hnew_run
          · rcases (progData p).hprog with ⟨hir, hΛ⟩ | hband
            · refine Or.inl ⟨hir, ?_⟩
              rwa [← hΛ]
            · have hprob' : ε * ((r : ℚ) / 4) ^ (t + 1) ≤
                  acceptProbFrom M (layer + hStep p) hlen_le v' := by
                have hb := hband v' hv'_mem
                have hge0 : (0 : ℚ) ≤ (r : ℚ) / 4 := by positivity
                calc
                  ε * ((r : ℚ) / 4) ^ (t + 1)
                      = (ε * ((r : ℚ) / 4) ^ t) * ((r : ℚ) / 4) := by ring
                  _ ≤ acceptProbFrom M layer hlayer v * ((r : ℚ) / 4) :=
                        mul_le_mul_of_nonneg_right hprob_ge hge0
                  _ ≤ acceptProbFrom M (layer + hStep p) hlen_le v' := hb
              by_cases hfull : layer + hStep p = r
              · refine Or.inl ⟨hfull, ?_⟩
                have hfin := acceptProbFrom_congr M hfull hlen_le v'
                rw [acceptProbFrom_final] at hfin
                have hpos : (0 : ℚ) < ε * ((r : ℚ) / 4) ^ (t + 1) := by positivity
                have hacc_true : M.acc v' = true := by
                  by_contra hfalse
                  have hf : M.acc v' = false := Bool.eq_false_iff.mpr hfalse
                  rw [hf] at hfin
                  simp only [Bool.false_eq_true, ↓reduceIte] at hfin
                  linarith
                exact (mem_acceptSet M v').mpr hacc_true
              · exact Or.inr ⟨by omega, by omega, hprob'⟩
  -- Step 4: Evaluate `hbuild (tMax - 1)`: the non-accepting branch gives `t = tMax` and
  -- `acceptProbFrom ≤ 1 < ε * (r / 4)^tMax`, contradiction; thus the accepting branch holds!
  obtain ⟨layer, hlayer, v, t, ht_pos, ht_le, lens, ys, hraw_len, hrun, hstate⟩ :=
    hbuild (tMax - 1) (by omega)
  rcases hstate with ⟨hlyr_r, hv_acc⟩ | ⟨ht_eq, _, hprob_ge⟩
  · let seed : HZSeed X Y r tMax := ⟨xStar, ⟨t - 1, by omega⟩, lens, ys⟩
    refine ⟨seed, ?_⟩
    unfold robpEval hzGen
    have ht_succ : seed.tIdx.1 + 1 = t := by dsimp only [seed]; omega
    have hchunk_irrel : ∀ (m : Nat) (hm : m ≤ tMax) (idx₁ idx₂ : Fin tMax),
        hzChunkList BaseGen Hit ⟨xStar, idx₁, lens, ys⟩ m hm =
          hzChunkList BaseGen Hit ⟨xStar, idx₂, lens, ys⟩ m hm := by
      intro m hm idx₁ idx₂
      induction m with
      | zero => rfl
      | succ m ihm =>
          dsimp only [hzChunkList]
          rw [ihm (by omega)]
    have hraw_eq : hzChunkList BaseGen Hit seed (seed.tIdx.1 + 1) (by omega) =
        hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ t (by omega) := by
      have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂) (h1 : m₁ ≤ tMax),
          hzChunkList BaseGen Hit seed m₁ h1 = hzChunkList BaseGen Hit seed m₂ (hm ▸ h1) := by
        intro m₁ m₂ hm h1; subst hm; rfl
      rw [hcast (seed.tIdx.1 + 1) t ht_succ]
      exact hchunk_irrel t (by omega) seed.tIdx ⟨0, htMax⟩
    simp_rw [hraw_eq]
    have hrun_r : robpRunFrom M M.start 0 r (by omega)
        (fun j => (hzChunkList BaseGen Hit ⟨xStar, ⟨0, htMax⟩, lens, ys⟩ t (by omega)).getD j.1 false) = v := by
      rw [robpRunFrom_congr_len M M.start 0 hlyr_r.symm]
      exact hrun
    rw [hrun_r]
    exact (mem_acceptSet M v).mp hv_acc
  · exfalso
    have ht_eq' : t = tMax := by omega
    rw [ht_eq'] at hprob_ge
    have hle1 := acceptProbFrom_le_one M layer hlayer v
    linarith

end Claim22

/-! ## Section 3: Bit-Level Seed Encoding & Generic Theorem 2.3 -/

section BitEncoding

/-- Decode a `k`-bit vector `b : Fin k → Bool` into a natural number `∑_{i < k} b_i · 2^i`. -/
def bitsToNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, b =>
      bitsToNat (fun i : Fin k => b ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) +
        if b ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0

/-- Encode a natural number `m` into its `k` least significant bits. -/
def natToBits (k m : Nat) : Fin k → Bool :=
  fun i => m.testBit i.1

/-- `bitsToNat (natToBits k m) = m % 2 ^ k` for all `k` and `m`. -/
theorem bitsToNat_natToBits (k m : Nat) : bitsToNat (natToBits k m) = m % 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ k ih =>
      dsimp only [bitsToNat]
      have hsub : (fun i : Fin k => natToBits (k + 1) m ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          natToBits k m := rfl
      rw [hsub, ih]
      have htest : natToBits (k + 1) m ⟨k, Nat.lt_succ_self k⟩ = decide ((m / 2 ^ k) % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      have hdiv : 2 ^ k * (m / 2 ^ k) + m % 2 ^ k = m := Nat.div_add_mod m (2 ^ k)
      have hdiv2 : 2 * (m / 2 ^ k / 2) + (m / 2 ^ k) % 2 = m / 2 ^ k :=
        Nat.div_add_mod (m / 2 ^ k) 2
      have hrem1 : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 2))
      have hrem2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hsplit : m = 2 ^ (k + 1) * (m / 2 ^ k / 2) +
          (m % 2 ^ k + (m / 2 ^ k) % 2 * 2 ^ k) := by
        calc m = 2 ^ k * (m / 2 ^ k) + m % 2 ^ k := hdiv.symm
          _ = 2 ^ k * (2 * (m / 2 ^ k / 2) + (m / 2 ^ k) % 2) + m % 2 ^ k := by rw [hdiv2]
          _ = 2 ^ (k + 1) * (m / 2 ^ k / 2) + (m % 2 ^ k + (m / 2 ^ k) % 2 * 2 ^ k) := by
                rw [hpow]; ring
      have hbound : m % 2 ^ k + (m / 2 ^ k) % 2 * 2 ^ k < 2 ^ (k + 1) := by
        rw [hpow]
        have h01 : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0]; omega
        · rw [h1]; omega
      have hmod : m % 2 ^ (k + 1) = m % 2 ^ k + (m / 2 ^ k) % 2 * 2 ^ k := by
        conv_lhs => rw [hsplit]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
      rw [hmod]
      simp only [htest]
      have h01 : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]

/-- Decode `Nat.clog 2 n` bits into `Fin n` (`0 < n`) via modular reduction. -/
def decodeFin {n : Nat} (hn : 0 < n) (b : Fin (Nat.clog 2 n) → Bool) : Fin n :=
  ⟨bitsToNat b % n, Nat.mod_lt _ hn⟩

/-- `decodeFin` is surjective onto `Fin n` for every `0 < n`. -/
theorem decodeFin_surj {n : Nat} (hn : 0 < n) (x : Fin n) :
    ∃ b : Fin (Nat.clog 2 n) → Bool, decodeFin hn b = x := by
  refine ⟨natToBits (Nat.clog 2 n) x.1, ?_⟩
  apply Fin.ext
  dsimp only [decodeFin]
  rw [bitsToNat_natToBits]
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hlt : x.1 < 2 ^ Nat.clog 2 n := lt_of_lt_of_le x.isLt hpow
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt x.isLt]

/-- Total flat bit-seed length of `hzBitGen` for outer seed length `ℓ`, inner seed length `d`,
ROBP length `r`, and chunk bound `tMax`:
`ℓ + ⌈log₂ tMax⌉ + tMax * (⌈log₂ r⌉ + d)` (matching Hoza–Zuckerman Equation (2.11)). -/
def hzSeedBits (ℓ d r tMax : Nat) : Nat :=
  ℓ + Nat.clog 2 tMax + tMax * (Nat.clog 2 r + d)

/-- Decode a flat bitstring of length `hzSeedBits ℓ d r tMax` into a structured
`HZSeed (Fin ℓ → Bool) (Fin d → Bool) r tMax`. -/
def decodeHZSeed {ℓ d r tMax : Nat} (hr : 0 < r) (htMax : 0 < tMax)
    (seed : Fin (hzSeedBits ℓ d r tMax) → Bool) :
    HZSeed (Fin ℓ → Bool) (Fin d → Bool) r tMax where
  x i := seed ⟨i.1, by unfold hzSeedBits; omega⟩
  tIdx := decodeFin htMax fun i => seed ⟨ℓ + i.1, by unfold hzSeedBits; omega⟩
  lens k :=
    decodeFin hr fun i =>
      seed ⟨ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + i.1, by
        unfold hzSeedBits
        have hmul : (k.1 + 1) * (Nat.clog 2 r + d) ≤ tMax * (Nat.clog 2 r + d) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
        have hadd : (k.1 + 1) * (Nat.clog 2 r + d) =
            k.1 * (Nat.clog 2 r + d) + (Nat.clog 2 r + d) := Nat.succ_mul _ _
        omega⟩
  ys k j :=
    seed ⟨ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + Nat.clog 2 r + j.1, by
      unfold hzSeedBits
      have hmul : (k.1 + 1) * (Nat.clog 2 r + d) ≤ tMax * (Nat.clog 2 r + d) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
      have hadd : (k.1 + 1) * (Nat.clog 2 r + d) =
          k.1 * (Nat.clog 2 r + d) + (Nat.clog 2 r + d) := Nat.succ_mul _ _
      omega⟩

/-- `decodeHZSeed` is surjective onto all structured seeds `HZSeed (Fin ℓ → Bool) (Fin d → Bool) r tMax`. -/
theorem decodeHZSeed_surjective {ℓ d r tMax : Nat} (hr : 0 < r) (htMax : 0 < tMax)
    (s : HZSeed (Fin ℓ → Bool) (Fin d → Bool) r tMax) :
    ∃ seed : Fin (hzSeedBits ℓ d r tMax) → Bool, decodeHZSeed hr htMax seed = s := by
  let bT : Fin (Nat.clog 2 tMax) → Bool := natToBits (Nat.clog 2 tMax) s.tIdx.1
  let bL : Fin tMax → Fin (Nat.clog 2 r) → Bool := fun k => natToBits (Nat.clog 2 r) (s.lens k).1
  let block : Nat := Nat.clog 2 r + d
  let pref : Nat := ℓ + Nat.clog 2 tMax
  let seed : Fin (hzSeedBits ℓ d r tMax) → Bool := fun idx =>
    if h1 : idx.1 < ℓ then
      s.x ⟨idx.1, h1⟩
    else if h2 : idx.1 < pref then
      bT ⟨idx.1 - ℓ, by dsimp only [pref] at h2; omega⟩
    else if hblock : 0 < block then
      let off := idx.1 - pref
      let q := off / block
      let rem := off % block
      if hq : q < tMax then
        if hrem : rem < Nat.clog 2 r then
          bL ⟨q, hq⟩ ⟨rem, hrem⟩
        else
          s.ys ⟨q, hq⟩ ⟨rem - Nat.clog 2 r, by
            have hmod : rem < block := Nat.mod_lt off hblock
            dsimp only [block] at hmod
            omega⟩
      else false
    else false
  refine ⟨seed, ?_⟩
  cases s with
  | mk sx stIdx slens sys =>
    have hx_eq : (decodeHZSeed hr htMax seed).x = sx := by
      funext i
      dsimp only [decodeHZSeed, seed]
      simp [i.isLt]
    have ht_eq : (decodeHZSeed hr htMax seed).tIdx = stIdx := by
      dsimp only [decodeHZSeed]
      have hb : (fun i : Fin (Nat.clog 2 tMax) => seed ⟨ℓ + i.1, by unfold hzSeedBits; omega⟩) =
          bT := by
        funext i
        dsimp only [seed, pref]
        have h1 : ¬ (ℓ + i.1 < ℓ) := by omega
        have h2 : ℓ + i.1 < ℓ + Nat.clog 2 tMax := by have := i.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      rw [hb]
      apply Fin.ext
      dsimp only [decodeFin, bT]
      rw [bitsToNat_natToBits]
      have hpow : tMax ≤ 2 ^ Nat.clog 2 tMax := Nat.le_pow_clog (by decide : 1 < 2) tMax
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le stIdx.isLt hpow), Nat.mod_eq_of_lt stIdx.isLt]
    have hl_eq : (decodeHZSeed hr htMax seed).lens = slens := by
      funext k
      dsimp only [decodeHZSeed]
      have hb : (fun i : Fin (Nat.clog 2 r) =>
          seed ⟨ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + i.1, by
            unfold hzSeedBits
            have hmul : (k.1 + 1) * (Nat.clog 2 r + d) ≤ tMax * (Nat.clog 2 r + d) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
            have hadd : (k.1 + 1) * (Nat.clog 2 r + d) =
                k.1 * (Nat.clog 2 r + d) + (Nat.clog 2 r + d) := Nat.succ_mul _ _
            have hi := i.isLt
            omega⟩) = bL k := by
        funext i
        have hi := i.isLt
        have hblock_pos : 0 < block := by dsimp only [block]; omega
        dsimp only [seed, pref]
        have h1 : ¬ (ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + i.1 < ℓ) := by omega
        have h2 : ¬ (ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + i.1 <
            ℓ + Nat.clog 2 tMax) := by omega
        simp only [h1, h2, hblock_pos, ↓reduceDIte]
        have hoff : ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + i.1 -
            (ℓ + Nat.clog 2 tMax) = k.1 * block + i.1 := by dsimp only [block]; omega
        have hq : (k.1 * block + i.1) / block = k.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hblock_pos,
            Nat.div_eq_of_lt (lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)), add_zero]
        have hrem : (k.1 * block + i.1) % block = i.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))]
        simp only [hoff, hq, hrem, k.isLt, i.isLt, ↓reduceDIte]
      rw [hb]
      apply Fin.ext
      dsimp only [decodeFin, bL]
      rw [bitsToNat_natToBits]
      have hpow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide : 1 < 2) r
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (slens k).isLt hpow), Nat.mod_eq_of_lt (slens k).isLt]
    have hy_eq : (decodeHZSeed hr htMax seed).ys = sys := by
      funext k j
      have hj := j.isLt
      have hblock_pos : 0 < block := by dsimp only [block]; omega
      dsimp only [decodeHZSeed, seed, pref]
      have h1 : ¬ (ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + Nat.clog 2 r + j.1 < ℓ) := by
        omega
      have h2 : ¬ (ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + Nat.clog 2 r + j.1 <
          ℓ + Nat.clog 2 tMax) := by omega
      simp only [h1, h2, hblock_pos, ↓reduceDIte]
      have hoff : ℓ + Nat.clog 2 tMax + k.1 * (Nat.clog 2 r + d) + Nat.clog 2 r + j.1 -
          (ℓ + Nat.clog 2 tMax) = k.1 * block + (Nat.clog 2 r + j.1) := by
        dsimp only [block]; omega
      have hlt_blk : Nat.clog 2 r + j.1 < block := by dsimp only [block]; omega
      have hq : (k.1 * block + (Nat.clog 2 r + j.1)) / block = k.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hblock_pos, Nat.div_eq_of_lt hlt_blk, add_zero]
      have hrem : (k.1 * block + (Nat.clog 2 r + j.1)) % block = Nat.clog 2 r + j.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_blk]
      have hnot_rem : ¬ (Nat.clog 2 r + j.1 < Nat.clog 2 r) := by omega
      simp only [hoff, hq, hrem, k.isLt, hnot_rem, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    calc
      decodeHZSeed hr htMax seed
          = ⟨(decodeHZSeed hr htMax seed).x, (decodeHZSeed hr htMax seed).tIdx,
              (decodeHZSeed hr htMax seed).lens, (decodeHZSeed hr htMax seed).ys⟩ := rfl
      _ = ⟨sx, stIdx, slens, sys⟩ := by rw [hx_eq, ht_eq, hl_eq, hy_eq]

/-- Flat bit-level Hoza–Zuckerman hitting set generator mapping `hzSeedBits ℓ d r tMax` uniform
bits to an `r`-bit string. -/
def hzBitGen {Z : Type} {ℓ d r tMax : Nat} (hr : 0 < r) (htMax : 0 < tMax)
    (BaseGen : Z → (Fin r → Bool)) (Hit : (Fin ℓ → Bool) → (Fin d → Bool) → Z)
    (seed : Fin (hzSeedBits ℓ d r tMax) → Bool) : Fin r → Bool :=
  hzGen BaseGen Hit (decodeHZSeed hr htMax seed)

/-- **Flat Bit-Level Claim 2.2 (`hz18_bitGen_isHSG`):**
under the hypotheses of Claim 2.2 on bit-domain hitters `Hit : (Fin ℓ → Bool) → (Fin d → Bool) → Z`,
the flat bit-level generator `hzBitGen` on `hzSeedBits ℓ d r tMax` bits is an `ε`-HSG for
width-`W`, length-`r` ROBPs. -/
theorem hz18_bitGen_isHSG {Z : Type} [Fintype Z] [Nonempty Z]
    {W r ℓ d tMax : Nat} (hW : 0 < W) (hr : 4 < r) (htMax : 1 ≤ tMax)
    {ε : ℚ} (hε : 0 < ε) (htBound : (1 : ℚ) < ε * ((r : ℚ) / 4) ^ tMax)
    {BaseGen : Z → (Fin r → Bool)}
    (hBase : robpFools W r BaseGen (1 / (r : ℚ) ^ 2))
    {Hit : (Fin ℓ → Bool) → (Fin d → Bool) → Z}
    (hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))) :
    IsHSG W r (hzBitGen (show 0 < r by omega) (show 0 < tMax by omega) BaseGen Hit) ε := by
  intro M hM
  obtain ⟨s, hs⟩ := hz18_claim2_2_hsg_correct hW hr htMax hε htBound hBase hHit M hM
  obtain ⟨seed, hseed⟩ := decodeHZSeed_surjective (by omega : 0 < r) (by omega : 0 < tMax) s
  exact ⟨seed, by unfold hzBitGen; rw [hseed]; exact hs⟩

/-- Canonical chunk-count bound `tMax = ⌈log₂(1/ε)⌉ / max 1 ⌊log₂(r/4)⌋ + 1` for `ε = 1 / invEps`. -/
def hzStepBound (r invEps : Nat) : Nat :=
  Nat.clog 2 invEps / max 1 (Nat.log2 (r / 4)) + 1

/-- `hzStepBound r invEps ≥ 1` for all `r` and `invEps`. -/
theorem hzStepBound_pos (r invEps : Nat) : 1 ≤ hzStepBound r invEps :=
  Nat.le_add_left 1 _

/-- Auxiliary lower bound `2 ^ Nat.log2 m ≤ m` for `0 < m`. -/
theorem two_pow_log2_le {m : Nat} (hm : 0 < m) : 2 ^ Nat.log2 m ≤ m := by
  exact (Nat.le_log2 (Nat.ne_of_gt hm)).mp le_rfl

/-- Auxiliary lower bound `1 ≤ Nat.log2 m` for `2 ≤ m`. -/
theorem one_le_log2_of_two_le {m : Nat} (hm : 2 ≤ m) : 1 ≤ Nat.log2 m := by
  exact (Nat.le_log2 (by omega)).mpr (by simpa using hm)

/-- Auxiliary upper bound `Nat.clog 2 r ≤ 4 * Nat.log2 (r / 4)` for every `8 ≤ r`. -/
theorem clog_le_four_mul_log2_div_four {r : Nat} (hr : 8 ≤ r) :
    Nat.clog 2 r ≤ 4 * Nat.log2 (r / 4) := by
  have hr4 : 2 ≤ r / 4 := by omega
  have hqpos : 1 ≤ Nat.log2 (r / 4) := one_le_log2_of_two_le hr4
  have hlt : r / 4 < 2 ^ (Nat.log2 (r / 4) + 1) := by
    have h := (Nat.log2_lt (by omega : r / 4 ≠ 0)).mp (Nat.lt_succ_self (Nat.log2 (r / 4)))
    exact h
  have hr_le : r ≤ 2 ^ (Nat.log2 (r / 4) + 3) := by
    have hpow : 2 ^ (Nat.log2 (r / 4) + 3) = 4 * 2 ^ (Nat.log2 (r / 4) + 1) := by
      rw [show Nat.log2 (r / 4) + 3 = (Nat.log2 (r / 4) + 1) + 2 by omega, pow_add]
      ring
    omega
  have hclog : Nat.clog 2 r ≤ Nat.log2 (r / 4) + 3 := Nat.clog_le_of_le_pow hr_le
  omega

/-- **Exact Geometric Termination Bound for `hzStepBound` (`hzStepBound_exceeds_invEps`):**
for every `8 ≤ r` and `1 ≤ invEps`, `1 < (1 / invEps) · (r / 4)^(hzStepBound r invEps)`. -/
theorem hzStepBound_exceeds_invEps {r invEps : Nat} (hr : 8 ≤ r) (hinv : 1 ≤ invEps) :
    (1 : ℚ) < (1 / (invEps : ℚ)) * ((r : ℚ) / 4) ^ (hzStepBound r invEps) := by
  set k := Nat.clog 2 invEps
  set q := Nat.log2 (r / 4)
  have hqpos : 1 ≤ q := one_le_log2_of_two_le (by omega : 2 ≤ r / 4)
  have hmax : max 1 q = q := Nat.max_eq_right hqpos
  have ht_eq : hzStepBound r invEps = k / q + 1 := by
    unfold hzStepBound
    simp [k, q, hmax]
  have hlt_exp : k < q * (hzStepBound r invEps) := by
    rw [ht_eq, Nat.mul_add, Nat.mul_one]
    have hdm : q * (k / q) + k % q = k := Nat.div_add_mod k q
    have hmod : k % q < q := Nat.mod_lt k (by omega)
    omega
  have hinv_le : invEps ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) invEps
  have h2lt : 2 ^ k < 2 ^ (q * hzStepBound r invEps) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp
  have h2q_le : (2 : ℚ) ^ q ≤ (r : ℚ) / 4 := by
    have hnat : 2 ^ q ≤ r / 4 := two_pow_log2_le (by omega : 0 < r / 4)
    have hmul : 4 * (2 ^ q) ≤ r := by omega
    have hqcast : (4 : ℚ) * (2 : ℚ) ^ q ≤ (r : ℚ) := by exact_mod_cast hmul
    linarith
  have hinv_lt_pow : (invEps : ℚ) < ((r : ℚ) / 4) ^ (hzStepBound r invEps) := by
    have hnat_lt : (invEps : ℚ) < (2 : ℚ) ^ (q * hzStepBound r invEps) := by
      exact_mod_cast lt_of_le_of_lt hinv_le h2lt
    have hpow_le : (2 : ℚ) ^ (q * hzStepBound r invEps) ≤ ((r : ℚ) / 4) ^ (hzStepBound r invEps) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2q_le _
    exact lt_of_lt_of_le hnat_lt hpow_le
  have hinv_pos : (0 : ℚ) < (invEps : ℚ) := by exact_mod_cast hinv
  rw [one_div_mul_eq_div, one_lt_div hinv_pos]
  exact hinv_lt_pow

/-- Auxiliary upper bound `Nat.clog 2 n ≤ n` for every natural number `n`. -/
theorem clog_two_le_self (n : Nat) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)

/-- **Generic Hoza–Zuckerman Seed-Length Bound (`hzSeedBits_generic_le`, Equations (2.11)–(2.12)):**
for `8 ≤ r`, `1 ≤ invEps`, and any inner seed length `d ≤ C_d * Nat.clog 2 r`,
`hzSeedBits ℓ d r (hzStepBound r invEps) ≤ ℓ + (4 * C_d + 5) * Nat.clog 2 invEps + (C_d + 1) * Nat.clog 2 r + 1`,
i.e., `O(ℓ + log r + log(1/ε)) = O(m + log(w r / ε))` whenever `ℓ = O(m + log(w r))`. -/
theorem hzSeedBits_generic_le {r invEps ℓ d C_d : Nat} (hr : 8 ≤ r)
    (hd : d ≤ C_d * Nat.clog 2 r) :
    hzSeedBits ℓ d r (hzStepBound r invEps) ≤
      ℓ + (4 * C_d + 5) * Nat.clog 2 invEps + (C_d + 1) * Nat.clog 2 r + 1 := by
  set k := Nat.clog 2 invEps
  set q := Nat.log2 (r / 4)
  have hqpos : 1 ≤ q := one_le_log2_of_two_le (by omega : 2 ≤ r / 4)
  have hmax : max 1 q = q := Nat.max_eq_right hqpos
  have ht_eq : hzStepBound r invEps = k / q + 1 := by
    unfold hzStepBound; simp [k, q, hmax]
  have hclog_r : Nat.clog 2 r ≤ 4 * q := clog_le_four_mul_log2_div_four hr
  have hclog_t : Nat.clog 2 (hzStepBound r invEps) ≤ hzStepBound r invEps :=
    clog_two_le_self _
  have ht_le_k1 : hzStepBound r invEps ≤ k + 1 := by
    rw [ht_eq]
    have hdiv : k / q ≤ k := Nat.div_le_self k q
    omega
  have hmul_q : (k / q) * q ≤ k := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le k q
  have hterm1 : (k / q) * Nat.clog 2 r ≤ 4 * k := by
    calc (k / q) * Nat.clog 2 r ≤ (k / q) * (4 * q) := Nat.mul_le_mul_left _ hclog_r
      _ = 4 * ((k / q) * q) := by ring
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 hmul_q
  have hterm2 : (k / q) * d ≤ 4 * C_d * k := by
    calc (k / q) * d ≤ (k / q) * (C_d * Nat.clog 2 r) := Nat.mul_le_mul_left _ hd
      _ = C_d * ((k / q) * Nat.clog 2 r) := by ring
      _ ≤ C_d * (4 * k) := Nat.mul_le_mul_left C_d hterm1
      _ = 4 * C_d * k := by ring
  unfold hzSeedBits
  have hsplit : hzStepBound r invEps * (Nat.clog 2 r + d) =
      (k / q) * Nat.clog 2 r + (k / q) * d + Nat.clog 2 r + d := by
    rw [ht_eq]; ring
  rw [hsplit]
  have hrhs : ℓ + (4 * C_d + 5) * k + (C_d + 1) * Nat.clog 2 r + 1 =
      ℓ + (k + 1) + (4 * k) + (4 * C_d * k) + Nat.clog 2 r + C_d * Nat.clog 2 r := by ring
  omega

/-- **Generic Black-Box Theorem 2.3 (`hz18_generic_hsg_theorem`):**
combines `hz18_bitGen_isHSG`, `hzStepBound_exceeds_invEps`, and `hzSeedBits_generic_le` for any
abstract `(1 / r²)`-PRG and `(1 / r², 1 / (2 W r))`-hitter (`r ≥ 8`). -/
theorem hz18_generic_hsg_theorem {Z : Type} [Fintype Z] [Nonempty Z]
    {W r ℓ d invEps C_d : Nat} (hW : 0 < W) (hr : 8 ≤ r) (hinv : 1 ≤ invEps)
    (hd : d ≤ C_d * Nat.clog 2 r)
    {BaseGen : Z → (Fin r → Bool)}
    (hBase : robpFools W r BaseGen (1 / (r : ℚ) ^ 2))
    {Hit : (Fin ℓ → Bool) → (Fin d → Bool) → Z}
    (hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))) :
    hzSeedBits ℓ d r (hzStepBound r invEps) ≤
      ℓ + (4 * C_d + 5) * Nat.clog 2 invEps + (C_d + 1) * Nat.clog 2 r + 1 ∧
    IsHSG W r
      (hzBitGen (by omega) (hzStepBound_pos r invEps) BaseGen Hit)
      (1 / (invEps : ℚ)) := by
  refine ⟨hzSeedBits_generic_le hr hd, ?_⟩
  exact hz18_bitGen_isHSG hW (by omega) (hzStepBound_pos r invEps) (by positivity)
    (hzStepBound_exceeds_invEps hr hinv) hBase hHit

end BitEncoding

/-! ## Section 4: Live Endpoint Adapters (`AKS87`, `Nisan '92`, `Nisan–Zuckerman '96`, & `Armoni`) -/

section LiveAdapters

/-- Bridge between rational `probEvent (unifDist α) E` and real `AKS87ExpanderWalkHittingCore.avg`. -/
theorem probEvent_unif_cast_eq_avg {α : Type} [Fintype α] [Nonempty α] (E : α → Bool) :
    ((probEvent (unifDist α) E : ℚ) : ℝ) = avg (fun x => if E x = true then (1 : ℝ) else 0) := by
  unfold probEvent avg
  push_cast
  simp only [unifDist_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **Adapter 1A — Spectral Expander Walk to `IsHitter` (`expanderWalkHitter_isHitter`):**
any `n`-step random walk on a `lam`-spectral expander `G : LabelledGraph V L` (`lam ≤ 1`) is a
`(θ, δ)`-hitter whenever `(1 - θ) · ((1 - θ) + lam · θ)^n ≤ δ`. -/
theorem expanderWalkHitter_isHitter {V L : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype L] [Nonempty L]
    {G : LabelledGraph V L} {lam : ℝ} (hG : IsSpectral G lam) (hlam1 : lam ≤ 1) (n : Nat)
    {θ δ : ℚ} (hθ1 : θ ≤ 1)
    (hbound : (1 - (θ : ℝ)) * ((1 - (θ : ℝ)) + lam * (θ : ℝ)) ^ n ≤ (δ : ℝ)) :
    IsHitter (fun (p : V × (Fin n → L)) (i : Fin (n + 1)) => walkPath G n p.1 p.2 i) θ δ := by
  intro E hE
  let B : Finset V := Finset.univ.filter (fun v => E v = false)
  have hdens_eq : density B = 1 - ((probEvent (unifDist V) E : ℚ) : ℝ) := by
    have hcomp : probEvent (unifDist V) (fun v => !E v) = 1 - probEvent (unifDist V) E :=
      probEvent_compl (unifDist V) E
    have h1 : density B = ((probEvent (unifDist V) (fun v => !E v) : ℚ) : ℝ) := by
      rw [probEvent_unif_cast_eq_avg]
      unfold density avg ind
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hfilt : (Finset.univ.filter fun x : V => (!E x) = true) = B := by
        ext v
        simp [B]
      rw [hfilt]
    rw [h1, hcomp]
    push_cast
    ring
  have hdens_le : density B ≤ 1 - (θ : ℝ) := by
    rw [hdens_eq]
    have hEq : (θ : ℝ) ≤ ((probEvent (unifDist V) E : ℚ) : ℝ) := by exact_mod_cast hE
    linarith
  have hwalk := (aks87_expander_walk_hitting hG hlam1 n B).1
  have hmiss_eq :
      ((probEvent (unifDist (V × (Fin n → L)))
        (fun p => !(decide (∃ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = true))) : ℚ) : ℝ) =
      walkProb G n (fun _ => B) := by
    rw [probEvent_unif_cast_eq_avg]
    unfold walkProb
    congr 1
    funext p
    have hind : ∀ i : Fin (n + 1),
        ind B (walkPath G n p.1 p.2 i) = if E (walkPath G n p.1 p.2 i) = false then 1 else 0 := by
      intro i; simp [ind, B]
    simp_rw [hind]
    rw [Finset.prod_boole]
    by_cases hall : ∀ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = false
    · simp [hall]
    · have hex : ∃ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = true := by
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact ⟨i, Bool.eq_true_of_not_eq_false hi⟩
      simp [hall, hex]
  have hmono : density B * (density B + lam * (1 - density B)) ^ n ≤
      (1 - (θ : ℝ)) * ((1 - (θ : ℝ)) + lam * (θ : ℝ)) ^ n := by
    have hd0 : 0 ≤ density B := density_nonneg B
    have h1θ0 : 0 ≤ 1 - (θ : ℝ) := by
      have : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
      linarith
    have hbase_le : density B + lam * (1 - density B) ≤ (1 - (θ : ℝ)) + lam * (θ : ℝ) := by
      have hlam0 : 0 ≤ lam := hG.1
      nlinarith
    have hbase0 : 0 ≤ density B + lam * (1 - density B) := by
      have hlam0 : 0 ≤ lam := hG.1
      have hd1 : density B ≤ 1 := density_le_one B
      nlinarith
    exact mul_le_mul hdens_le (pow_le_pow_left₀ hbase0 hbase_le n) (pow_nonneg hbase0 n) h1θ0
  have hmiss_le :
      ((probEvent (unifDist (V × (Fin n → L)))
        (fun p => !(decide (∃ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = true))) : ℚ) : ℝ) ≤
      (δ : ℝ) := by
    rw [hmiss_eq]
    exact le_trans (le_trans hwalk hmono) hbound
  have hmiss_q : probEvent (unifDist (V × (Fin n → L)))
      (fun p => !(decide (∃ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = true))) ≤ δ := by
    exact_mod_cast hmiss_le
  rw [probEvent_compl] at hmiss_q
  have hge : 1 - δ ≤
      probEvent (unifDist (V × (Fin n → L)))
        (fun p => decide (∃ i : Fin (n + 1), E (walkPath G n p.1 p.2 i) = true)) := by
    linarith
  refine le_trans hge (le_of_eq ?_)
  unfold probEvent
  refine Finset.sum_congr rfl fun p _ => by simp

/-- Equivalence between `Fin m → Bool` and `AKS87ExpanderWalkHittingCore.Cube m = Fin m → ZMod 2`. -/
def boolVecEquivCube (m : Nat) : (Fin m → Bool) ≃ Cube m where
  toFun f i := if f i then 1 else 0
  invFun c i := decide (c i = 1)
  left_inv f := by
    funext i
    dsimp only
    by_cases h : f i = true <;> simp [h]
  right_inv c := by
    funext i
    dsimp only
    rcases zmod2_cases (c i) with h | h <;> simp [h]

/-- **Adapter 1B — Unconditional Zero-Hypothesis `AKS87` Cube-Walk Hitter
(`aks87CubeWalkHitter_isHitter`):**
instantiates `AKS87ExpanderWalkHittingCore.aks87_cube_walk_hitting` directly as a verified
`IsHitter` targeting `Fin m → Bool`, using `m + 2 * n * (⌊log₂ m⌋ + 1 + s)` random bits. -/
theorem aks87CubeWalkHitter_isHitter (m s n : Nat) {θ δ : ℚ} (hθ1 : θ ≤ 1)
    (hbound : (1 - (θ : ℝ)) * ((1 - (θ : ℝ)) + (1 / (2 : ℝ) ^ s) * (θ : ℝ)) ^ n ≤ (δ : ℝ)) :
    IsHitter
      (fun (p : Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s)))
           (i : Fin (n + 1)) =>
        (boolVecEquivCube m).symm (walkPath (cubeExpander m (labelBits m s)) n p.1 p.2 i))
      θ δ ∧
    Fintype.card (Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s))) =
      2 ^ (m + 2 * labelBits m s * n) := by
  obtain ⟨hG, hcard⟩ := cubeExpander_small_lambda m s
  have hcard_walk :
      Fintype.card (Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s))) =
        2 ^ (m + 2 * labelBits m s * n) := by
    rw [card_walk_space, card_cube, hcard, ← pow_mul, ← pow_add]
  refine ⟨?_, hcard_walk⟩
  intro E hE
  let E_cube : Cube m → Bool := fun c => E ((boolVecEquivCube m).symm c)
  have hE_cube : θ ≤ probEvent (unifDist (Cube m)) E_cube := by
    have heq : probEvent (unifDist (Cube m)) E_cube = probEvent (unifDist (Fin m → Bool)) E := by
      unfold probEvent E_cube
      have hbij := (boolVecEquivCube m).symm.bijective
      have hsum := Fintype.sum_bijective (boolVecEquivCube m).symm hbij
        (fun c : Cube m => if E ((boolVecEquivCube m).symm c) = true then
          (unifDist (Cube m)).p c else 0)
        (fun b : Fin m → Bool => if E b = true then (unifDist (Fin m → Bool)).p b else 0)
        (fun c => by
          have hc : Fintype.card (Cube m) = Fintype.card (Fin m → Bool) :=
            Fintype.card_congr (boolVecEquivCube m).symm
          simp [unifDist_apply, hc])
      exact hsum
    rwa [heq]
  exact expanderWalkHitter_isHitter hG (one_div_two_pow_le_one s) n hθ1 hbound E_cube hE_cube

/-- **Adapter 1C — Two-Stage Bellare–Goldreich–Goldwasser (`1993`) Optimal Hitter
(`bggTwoStageHitter_isHitter`):**
composes pairwise-independent subsampling (`NisanZuckermanExtractorCore.kWise_zero_prob_le` with
`r = 1`, amplifying density `θ → 1 / 2` in `t` samples with `2 ≤ t * θ²`) with an `n`-step walk on
any `1/4`-spectral expander on `Fin 2 → ZMod p` (`AKS87ExpanderWalkHittingCore`, amplifying
`1 / 2 → 1 - δ` whenever `(1 / 2) * (5 / 8)^n ≤ δ`), yielding an explicit `(θ, δ)`-hitter with
outer seed space `(Fin 2 → ZMod p) × (Fin n → L)` (`O(log p + n log |L|) = O(m + log(1/δ))` bits
for constant-degree expanders) and inner seed space `Fin (n + 1) × Fin t`
(`O(log(1/θ) + log log(1/δ))` bits). -/
theorem bggTwoStageHitter_isHitter {p t n : Nat} [Fact p.Prime] {L : Type}
    [Fintype L] [Nonempty L]
    (ht : t ≤ p) (htpos : 1 ≤ t)
    {G : LabelledGraph (Fin 2 → ZMod p) L} (hG : IsSpectral G (1 / 4))
    {θ δ : ℚ} (hθpos : 0 < θ) (htθ : 2 ≤ (t : ℚ) * θ ^ 2)
    (hδ : ((1 : ℝ) / 2) * ((5 : ℝ) / 8) ^ n ≤ (δ : ℝ)) :
    IsHitter
      (fun (x : (Fin 2 → ZMod p) × (Fin n → L)) (y : Fin (n + 1) × Fin t) =>
        polyEvalZMod (walkPath G n x.1 x.2 y.1) (y.2.1 : ZMod p))
      θ δ := by
  intro E hE
  -- Stage 1: define the pairwise-amplified event `E₁` on `Fin 2 → ZMod p` with density ≥ 1 / 2.
  let E₁ : (Fin 2 → ZMod p) → Bool := fun a =>
    decide (∃ u : Fin t, E (polyEvalZMod a (u.1 : ZMod p)) = true)
  have hμpos : 0 < probEvent (unifDist (ZMod p)) E := lt_of_lt_of_le hθpos hE
  have hmiss₁ : probEvent (unifDist (Fin 2 → ZMod p)) (fun a => !E₁ a) ≤ 1 / 2 := by
    have hk := kWise_zero_prob_le (p := p) (r := 1) (t := t) le_rfl ht htpos E hμpos
    have hbool : (fun a : Fin 2 → ZMod p => !E₁ a) =
        fun a => decide (∀ u : Fin t, E (polyEvalZMod a (u.1 : ZMod p)) = false) := by
      funext a
      dsimp only [E₁]
      by_cases hex : ∃ u : Fin t, E (polyEvalZMod a (u.1 : ZMod p)) = true
      · have hnot : ¬ ∀ u : Fin t, E (polyEvalZMod a (u.1 : ZMod p)) = false := by
          intro hall; obtain ⟨u, hu⟩ := hex; rw [hall u] at hu; exact Bool.false_ne_true hu
        simp [hex, hnot]
      · have hall : ∀ u : Fin t, E (polyEvalZMod a (u.1 : ZMod p)) = false := by
          intro u; exact Bool.eq_false_iff.mpr fun h => hex ⟨u, h⟩
        simp [hall]
    have h2r : (Fin (2 * 1) → ZMod p) = (Fin 2 → ZMod p) := rfl
    rw [hbool]
    have hle_half : ((t : ℚ) ^ 1 * (1 : ℚ) ^ (2 * 1)) /
        ((t : ℚ) * probEvent (unifDist (ZMod p)) E) ^ (2 * 1) ≤ 1 / 2 := by
      have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
      have hden_pos : (0 : ℚ) < ((t : ℚ) * probEvent (unifDist (ZMod p)) E) ^ 2 := by positivity
      have hsq : θ ^ 2 ≤ (probEvent (unifDist (ZMod p)) E) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hθpos) hE 2
      have h2t : 2 * (t : ℚ) ≤ ((t : ℚ) * probEvent (unifDist (ZMod p)) E) ^ 2 := by
        have h1 : 2 * (t : ℚ) ≤ (t : ℚ) ^ 2 * θ ^ 2 := by nlinarith
        nlinarith
      rw [show 2 * 1 = 2 by rfl, pow_one, one_pow, mul_one, div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    exact le_trans hk hle_half
  have hE₁_ge : (1 : ℚ) / 2 ≤ probEvent (unifDist (Fin 2 → ZMod p)) E₁ := by
    rw [probEvent_compl] at hmiss₁
    linarith
  -- Stage 2: apply `expanderWalkHitter_isHitter` with `θ = 1 / 2`, `lam = 1 / 4`.
  have hbound₂ : (1 - ((1 / 2 : ℚ) : ℝ)) *
      ((1 - ((1 / 2 : ℚ) : ℝ)) + (1 / 4 : ℝ) * ((1 / 2 : ℚ) : ℝ)) ^ n ≤ (δ : ℝ) := by
    have h58 : (1 - ((1 / 2 : ℚ) : ℝ)) *
        ((1 - ((1 / 2 : ℚ) : ℝ)) + (1 / 4 : ℝ) * ((1 / 2 : ℚ) : ℝ)) ^ n =
        ((1 : ℝ) / 2) * ((5 : ℝ) / 8) ^ n := by
      norm_num
    rwa [h58]
  have hstage2 := expanderWalkHitter_isHitter hG (by norm_num : (1 : ℝ) / 4 ≤ 1) n
    (by norm_num : (1 : ℚ) / 2 ≤ 1) hbound₂ E₁ hE₁_ge
  refine le_trans hstage2 (probEvent_mono _ fun x hx => ?_)
  simp only [decide_eq_true_eq] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  have hi' : ∃ u : Fin t, E (polyEvalZMod (walkPath G n x.1 x.2 i) (u.1 : ZMod p)) = true := by
    simpa [E₁] using hi
  obtain ⟨u, hu⟩ := hi'
  exact ⟨(i, u), hu⟩

/-- **Adapter 2 — Live Nisan (`1992`) PRG as a `(1 / r²)`-PRG (`nisanPRG_as_invSq_prg`):**
instantiates `NisanZuckermanRLVsSpacePRG.nisanPRG_explicit_param` at `S = Nat.clog 2 W`,
`d = Nat.clog 2 r`, and `e = 2 * Nat.clog 2 r` to obtain an unconditional `(1 / r²)`-PRG for
width-`W`, length-`r` ROBPs with seed length `(7 * ⌈log₂ W⌉ + 9 * ⌈log₂ r⌉ + 8) * (1 + 3 * ⌈log₂ r⌉)`. -/
theorem nisanPRG_as_invSq_prg (W r : Nat) (hr : 1 ≤ r) :
    let S := Nat.clog 2 W
    let d := Nat.clog 2 r
    let k := 7 * S + 3 * d + 3 * (2 * d) + 8
    let G : (Fin (nisanSeedLen k d) → Bool) → (Fin r → Bool) := fun seed =>
      takePrefixBits (Nat.le_pow_clog (by decide : 1 < 2) r)
        (takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
          (nisanPRG k d seed))
    nisanSeedLen k d = (7 * S + 9 * d + 8) * (1 + 3 * d) ∧
    robpFools W r G (1 / (r : ℚ) ^ 2) := by
  intro S d k G
  obtain ⟨hlen, hfool⟩ := nisanPRG_explicit_param S d (2 * d)
  refine ⟨by rw [hlen]; ring, ?_⟩
  have hf_w := robpFools_width_mono (Nat.le_pow_clog (by decide : 1 < 2) W) hfool
  have hf_r := robpFools_takePrefix (Nat.le_pow_clog (by decide : 1 < 2) r) hf_w
  refine robpFools_mono_eps hf_r ?_
  have hr_le : (r : ℚ) ≤ (2 : ℚ) ^ d := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) r
  have hr_sq : (r : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * d) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
  have hr_pos : (0 : ℚ) < (r : ℚ) ^ 2 := by
    have : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    positivity
  exact one_div_le_one_div_of_le hr_pos hr_sq

/-- **Theorem 2.3 Large-`r` (`r = w`) Unconditional Endpoint (`hz18_nisan_endpoint_hsg`):**
plugging live Nisan (`1992`) (`nisanPRG_as_invSq_prg`) into `hz18_generic_hsg_theorem` with any
`(1 / r², 1 / (2 W r))`-hitter (`ℓ ≤ C_H * (m + log W + log r)`, `d ≤ C_H * log r`) gives an
`ε`-HSG for width-`W`, length-`r` ROBPs (`r ≥ 8`) with seed length
`O(log(W r) log r + log(1 / ε))`, and `O(log² r + log(1 / ε))` when `r = W`. -/
theorem hz18_nisan_endpoint_hsg {W r ℓ d invEps C_H : Nat}
    (hW : 0 < W) (hr : 8 ≤ r) (hinv : 1 ≤ invEps)
    (hℓ : ℓ ≤ C_H *
      (nisanSeedLen (7 * Nat.clog 2 W + 3 * Nat.clog 2 r + 3 * (2 * Nat.clog 2 r) + 8)
          (Nat.clog 2 r) +
        Nat.clog 2 W + Nat.clog 2 r))
    (hd : d ≤ C_H * Nat.clog 2 r)
    {Hit : (Fin ℓ → Bool) → (Fin d → Bool) →
      (Fin (nisanSeedLen (7 * Nat.clog 2 W + 3 * Nat.clog 2 r + 3 * (2 * Nat.clog 2 r) + 8)
        (Nat.clog 2 r)) → Bool)}
    (hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))) :
    let k := 7 * Nat.clog 2 W + 3 * Nat.clog 2 r + 3 * (2 * Nat.clog 2 r) + 8
    let BaseGen : (Fin (nisanSeedLen k (Nat.clog 2 r)) → Bool) → (Fin r → Bool) := fun seed =>
      takePrefixBits (Nat.le_pow_clog (by decide : 1 < 2) r)
        (takePrefixBits (Nat.le_mul_of_pos_right (2 ^ Nat.clog 2 r) (by omega : 0 < k))
          (nisanPRG k (Nat.clog 2 r) seed))
    hzSeedBits ℓ d r (hzStepBound r invEps) ≤
      C_H * ((7 * Nat.clog 2 W + 9 * Nat.clog 2 r + 8) * (1 + 3 * Nat.clog 2 r) +
        Nat.clog 2 W + Nat.clog 2 r) +
      (4 * C_H + 5) * Nat.clog 2 invEps + (C_H + 1) * Nat.clog 2 r + 1 ∧
    IsHSG W r
      (hzBitGen (by omega) (hzStepBound_pos r invEps) BaseGen Hit)
      (1 / (invEps : ℚ)) := by
  intro k BaseGen
  obtain ⟨hlen, hBase⟩ := nisanPRG_as_invSq_prg W r (by omega)
  have hgen := hz18_generic_hsg_theorem hW hr hinv hd hBase hHit
  refine ⟨?_, hgen.2⟩
  have hℓ' : ℓ ≤ C_H * ((7 * Nat.clog 2 W + 9 * Nat.clog 2 r + 8) * (1 + 3 * Nat.clog 2 r) +
      Nat.clog 2 W + Nat.clog 2 r) := by
    rwa [hlen] at hℓ
  omega

/-- **Adapter 3A — Live Nisan–Zuckerman (`1996`) PRG as an Optimal `O(log w)`-Seed `(1 / r²)`-PRG
(`nzPRG_as_invSq_prg`):**
for every `k ≥ 1`, there exist constants `C, S₀ ≥ 1` such that for all `S ≥ max S₀ 8`, truncating
`NisanZuckermanRLVsSpacePRG.nzPRG (2 * k) S` to length `r = S ^ k` gives an unconditional
`(1 / r²)`-PRG for width-`2 ^ S`, length-`S ^ k` ROBPs with seed length `≤ C * S = O(log w)`. -/
theorem nzPRG_as_invSq_prg (k : Nat) (hk : 1 ≤ k) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (S : Nat) (hS : max S₀ 8 ≤ S),
      nzPRGSeedLen (2 * k) S ≤ C * S ∧
      robpFools (2 ^ S) (S ^ k)
        (fun seed => takePrefixBits
          (Nat.pow_le_pow_right (by have := le_trans (le_max_right S₀ 8) hS; omega : 1 ≤ S)
            (by omega : k ≤ 2 * k))
          (nzPRG (2 * k) S seed))
        (1 / ((S ^ k : Nat) : ℚ) ^ 2) := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch (2 * k) (by omega)
  refine ⟨C, S₀, hC, hS0, fun S hS => ?_⟩
  obtain ⟨hsd, hfool⟩ := hnz S (le_trans (le_max_left _ _) hS)
  have hS1 : 1 ≤ S := by have := le_trans (le_max_right S₀ 8) hS; omega
  refine ⟨hsd, ?_⟩
  have hpref := robpFools_takePrefix
    (Nat.pow_le_pow_right hS1 (by omega : k ≤ 2 * k)) hfool
  refine robpFools_mono_eps hpref ?_
  have heq : (S : ℚ) ^ (2 * k) = ((S ^ k : Nat) : ℚ) ^ 2 := by
    push_cast
    rw [mul_comm, pow_mul]
  rw [heq]

/-- **Theorem 2.3 Optimal Small-`r` (`r ≤ polylog w`) Endpoint (`hz18_nz_optimal_polylog_hsg`):**
for every polynomial degree `k ≥ 1` and hitter constant `C_H`, there exist constants `C, S₀ ≥ 1`
such that for every `S ≥ max S₀ 8` (width `w = 2 ^ S`, length `r = S ^ k = (log w) ^ k`) and every
`1 ≤ invEps`, plugging live Nisan–Zuckerman (`1996`) (`nzPRG_as_invSq_prg`) into `hzBitGen` with
any `(1 / r², 1 / (2 w r))`-hitter (`ℓ ≤ C_H * (m + S + log r)`, `d ≤ C_H * log r`) yields an
`ε`-HSG (`ε = 1 / invEps`) with **optimal seed length `O(log w + log(1 / ε))`** — and specifically
**`O(log w)`** at `invEps = 2 ^ S` (`ε = 1 / w`), resolving Reingold's `r ≤ polylog w` problem. -/
theorem hz18_nz_optimal_polylog_hsg (k C_H : Nat) (hk : 1 ≤ k) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (S invEps ℓ d : Nat) (hS : max S₀ 8 ≤ S), 1 ≤ invEps →
      ℓ ≤ C_H * (nzPRGSeedLen (2 * k) S + S + Nat.clog 2 (S ^ k)) →
      d ≤ C_H * Nat.clog 2 (S ^ k) →
      ∀ (Hit : (Fin ℓ → Bool) → (Fin d → Bool) → (Fin (nzPRGSeedLen (2 * k) S) → Bool)),
        IsHitter Hit (1 / ((S ^ k : Nat) : ℚ) ^ 2)
          (1 / (2 * ((2 ^ S : Nat) : ℚ) * ((S ^ k : Nat) : ℚ))) →
        hzSeedBits ℓ d (S ^ k) (hzStepBound (S ^ k) invEps) ≤
          (C_H * (C + k + 1) + k * (C_H + 1) + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps ∧
        IsHSG (2 ^ S) (S ^ k)
          (hzBitGen
            (Nat.pow_pos (by have := le_trans (le_max_right S₀ 8) hS; omega : 0 < S))
            (hzStepBound_pos (S ^ k) invEps)
            (fun seed => takePrefixBits
              (Nat.pow_le_pow_right (by have := le_trans (le_max_right S₀ 8) hS; omega : 1 ≤ S)
                (by omega : k ≤ 2 * k))
              (nzPRG (2 * k) S seed))
            Hit)
          (1 / (invEps : ℚ)) := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_as_invSq_prg k hk
  refine ⟨C, S₀, hC, hS0, fun S invEps ℓ d hS hinv hℓ hd Hit hHit => ?_⟩
  obtain ⟨hsd, hBase⟩ := hnz S hS
  have hS8 : 8 ≤ S := le_trans (le_max_right _ _) hS
  have hr8 : 8 ≤ S ^ k := le_trans hS8 (Nat.le_self_pow (by omega : k ≠ 0) S)
  have hgen := hz18_generic_hsg_theorem (Nat.pow_pos (by decide : 0 < 2)) hr8 hinv hd hBase hHit
  refine ⟨?_, hgen.2⟩
  have hclog_pow : Nat.clog 2 (S ^ k) ≤ k * S := by
    have hpow : S ^ k ≤ 2 ^ (k * S) := by
      calc S ^ k ≤ (2 ^ S) ^ k := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) k
        _ = 2 ^ (S * k) := (Nat.pow_mul 2 S k).symm
        _ = 2 ^ (k * S) := by rw [Nat.mul_comm]
    exact Nat.clog_le_of_le_pow hpow
  have hℓ_le : ℓ ≤ C_H * (C + k + 1) * S := by
    calc ℓ ≤ C_H * (nzPRGSeedLen (2 * k) S + S + Nat.clog 2 (S ^ k)) := hℓ
      _ ≤ C_H * (C * S + S + k * S) :=
            Nat.mul_le_mul_left C_H (by omega)
      _ = C_H * (C + k + 1) * S := by ring
  have hcr_le : (C_H + 1) * Nat.clog 2 (S ^ k) ≤ k * (C_H + 1) * S := by
    calc (C_H + 1) * Nat.clog 2 (S ^ k) ≤ (C_H + 1) * (k * S) := Nat.mul_le_mul_left _ hclog_pow
      _ = k * (C_H + 1) * S := by ring
  have h1S : 1 ≤ S := by omega
  have htot := hgen.1
  have hrhs_eq : (C_H * (C + k + 1) + k * (C_H + 1) + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps =
      C_H * (C + k + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps + k * (C_H + 1) * S + S := by ring
  omega

/-- **Adapter 3B — Direct Live `NisanZuckermanBlockSourcePRG.nzBlockAlgRecycling_fools_robp`
Adapter (`hz18_nzBlockAlgRecycling_adapter`):**
wires `nzBlockAlgRecycling_fools_robp` directly into `hz18_claim2_2_hsg_correct` whenever its
block-recycling error bound is at most `1 / (K * (r * m₀))²`. -/
theorem hz18_nzBlockAlgRecycling_adapter {X Y : Type}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {p rMom r t m₀ kMin kSub W K L tMax : Nat} [Fact p.Prime]
    (hrm : 1 ≤ rMom) (ht : t ≤ p) (htpos : 1 ≤ t) (hm₀ : 8 * m₀ ≤ t) (hL : 1 ≤ L)
    (h58 : 5 * (t * p) ≤ 8 * kSub) (hkMargin : kSub + r * t ≤ kMin)
    {γ δ₁ δ₂ ε : ℚ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (hδ₁0 : 0 < δ₁) (hδ₂0 : 0 < δ₂)
    (hWpow : (W : ℚ) * (2 : ℚ) ^ kMin ≤ (2 : ℚ) ^ (t * p) * δ₁)
    (hδ₂pow : ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂)
    (hηhalf : dyadicRho ^ L ≤ 1 / 2)
    (hW : 0 < W) (hLen : 4 < K * (r * m₀)) (htMax : 1 ≤ tMax)
    (hε : 0 < ε) (htBound : (1 : ℚ) < ε * (((K * (r * m₀) : Nat) : ℚ) / 4) ^ tMax)
    (herr : (K : ℚ) * (δ₁ + (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂) ≤
      1 / ((K * (r * m₀) : Nat) : ℚ) ^ 2)
    {Hit : X → Y → (Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r)}
    (hHit : IsHitter Hit
      (1 / ((K * (r * m₀) : Nat) : ℚ) ^ 2)
      (1 / (2 * (W : ℚ) * ((K * (r * m₀) : Nat) : ℚ)))) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    IsHSG W (K * (r * m₀))
      (hzGen (tMax := tMax)
        (fun xys => joinMulBits (fun j : Fin K => joinMulBits (nzBlockExtAlg hp xys.1 (xys.2 j))))
        Hit)
      ε := by
  intro hp
  have hBase0 := nzBlockAlgRecycling_fools_robp (K := K) hrm ht htpos hm₀ hL h58 hkMargin
    hγ0 hγhalf hδ₁0 hδ₂0 hWpow hδ₂pow hηhalf
  have hBase := robpFools_mono_eps hBase0 herr
  exact hz18_claim2_2_hsg_correct hW hLen htMax hε htBound hBase hHit

/-- **Adapter 4 — Parameterized Armoni (`1998`) / Theorem 2.3 Full Interpolation
(`hz18_thm2_3_armoni_interpolation`, Equation (2.10)):**
given any `(1 / r²)`-PRG `BaseGen : (Fin m → Bool) → (Fin r → Bool)` satisfying Armoni's
interpolating seed bound `m ≤ C_A * ((log W + log r) * log r / max 1 (log log W - log log r) + log W + log r)`
and any `(1 / r², 1 / (2 W r))`-hitter with `ℓ ≤ C_H * (m + log W + log r)` and `d ≤ C_H * log r`,
`hzBitGen` is an `ε`-HSG (`ε = 1 / invEps`) with seed length
`O((log W + log r) * log r / max 1 (log log W - log log r) + log W + log r + log(1 / ε))`. -/
theorem hz18_thm2_3_armoni_interpolation
    {W r m ℓ d invEps C_A C_H : Nat}
    (hW : 0 < W) (hr : 8 ≤ r) (hinv : 1 ≤ invEps)
    (hm : m ≤ C_A *
      (((Nat.clog 2 W + Nat.clog 2 r) * Nat.clog 2 r) /
          max 1 (Nat.log2 (Nat.clog 2 W) - Nat.log2 (Nat.clog 2 r)) +
        Nat.clog 2 W + Nat.clog 2 r))
    (hℓ : ℓ ≤ C_H * (m + Nat.clog 2 W + Nat.clog 2 r))
    (hd : d ≤ C_H * Nat.clog 2 r)
    {BaseGen : (Fin m → Bool) → (Fin r → Bool)}
    (hBase : robpFools W r BaseGen (1 / (r : ℚ) ^ 2))
    {Hit : (Fin ℓ → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))) :
    hzSeedBits ℓ d r (hzStepBound r invEps) ≤
      C_H * C_A *
        (((Nat.clog 2 W + Nat.clog 2 r) * Nat.clog 2 r) /
            max 1 (Nat.log2 (Nat.clog 2 W) - Nat.log2 (Nat.clog 2 r))) +
      (C_H * (C_A + 1)) * Nat.clog 2 W +
      (C_H * (C_A + 2) + 1) * Nat.clog 2 r +
      (4 * C_H + 5) * Nat.clog 2 invEps + 1 ∧
    IsHSG W r
      (hzBitGen (by omega) (hzStepBound_pos r invEps) BaseGen Hit)
      (1 / (invEps : ℚ)) := by
  have hgen := hz18_generic_hsg_theorem hW hr hinv hd hBase hHit
  refine ⟨?_, hgen.2⟩
  set interp := ((Nat.clog 2 W + Nat.clog 2 r) * Nat.clog 2 r) /
      max 1 (Nat.log2 (Nat.clog 2 W) - Nat.log2 (Nat.clog 2 r))
  have hℓ_le : ℓ ≤ C_H * C_A * interp + C_H * (C_A + 1) * Nat.clog 2 W +
      C_H * (C_A + 1) * Nat.clog 2 r := by
    calc ℓ ≤ C_H * (m + Nat.clog 2 W + Nat.clog 2 r) := hℓ
      _ ≤ C_H * (C_A * (interp + Nat.clog 2 W + Nat.clog 2 r) + Nat.clog 2 W + Nat.clog 2 r) :=
            Nat.mul_le_mul_left C_H (by omega)
      _ = C_H * C_A * interp + C_H * (C_A + 1) * Nat.clog 2 W +
            C_H * (C_A + 1) * Nat.clog 2 r := by ring
  have htot := hgen.1
  have hrhs : (C_H * (C_A + 2) + 1) * Nat.clog 2 r =
      C_H * (C_A + 1) * Nat.clog 2 r + (C_H + 1) * Nat.clog 2 r := by ring
  omega

end LiveAdapters

end PNP.HZ18HitterComposedHSGTheorem
