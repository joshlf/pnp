/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Catalytic Communication Complexity & `𝔽₂`-Rank Characterization (`PSW '25`, §1–3, App. A–B)

This module formalizes the foundational catalytic communication model, elementary protocols,
one-way reductions, inline Harper vertex-isoperimetry, and the `𝔽₂`-rank characterization of
three-round, one-clean-bit catalytic communication from Edward Pyne, Nathan S. Sheffield, and
William Wang, *Catalytic Communication*, *ITCS 2025* (LIPIcs Vol. 325, pp. 79:1–79:24,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.79`) and *ECCC* TR24-188
(`https://eccc.weizmann.ac.il/report/2024/188/`).

## Main Contents

1. **Combinatorial Catalytic Blackboard Model (`Definitions 1–6`):**
   - `CatProtocol X Y r s c` models an `r`-round protocol with `s` clean bits and `c` catalytic bits
     where every initial catalytic tape `τ : Fin c → Bool` is restored identically after `r`
     rounds (`Computes`, `HasCatProtocol`, `ccCat`).
   - Standard functions `ipFn` (`IP_n`), `eqFn` (`EQ_n`), `indFn` (`IND_n`), and the `𝔽₂`
     communication matrix rank `f2Rank`.
2. **Baseline Protocols & One-Way Reductions (`Propositions 1–3`, `Lemmas 1, 2, 6`):**
   - `prop1_one_round_useless` & `prop1_two_round_useless`: 1-round and 2-round protocols reduce
     to `0` catalytic bits.
   - `prop2_three_round_upper_bound`: `CC_{3,1}(f) ≤ 2^{min(nₐ, n_b)}`.
   - `prop3_ip_protocol`: `CC_{3,1}(IP_n) ≤ n`.
   - `lemma1_cc31_le_f2Rank`: `CC_{3,1}(f) ≤ rk_{𝔽₂}(f)`.
   - `lemma6_sometimes_one_way` (`[F-PSW25-3]`): repairs the proof's `1/(s+1)` typo to the exact
     `1/(2^s + 1)` good-pair fraction (at most `2^s/(2^s + 1)` bad pairs).
   - `lemma2_mostly_one_way`: for left-injective `f` and `s = 1`, at most `2^{c+1}` bad pairs and
     distinct `β_out(τ, 0) ≠ β_out(τ, 1)`.
3. **Inline Simplicial-Compression Harper Vertex-Isoperimetric Theorem:**
   - Defines the simplicial order `simpLT` on `Fin r → Bool`, proves closed 1-balls preserve
     initial segments (`isInitSeg_closedBall`), and proves `harper_vertex_isoperimetry` via
     coordinate-wise compression.
4. **Repaired `Claim 2`, `Claim 3`, & `Theorem 1` (`[F-PSW25-2]`):**
   - Formalizes the explicit counterexample refuting Footnote 3 monotonicity at `r = 5, s = 6 → 7`
     (`footnote3_monotone_refuted_r5`) and the L558 dropped-`ℓ` refutation at `r = 1000, ℓ = 47`.
   - Proves the repaired Claim 2 (`repaired_claim2_expansion`) via bipartite layer double-counting
     and the mediant inequality `(r - 2ℓ - 1) / (2(ℓ + 1))`, proving the sharp threshold
     `r₀ = 110` (`threshold_109_fails_110_passes` and `binom_r_div22_gt_pow`).
   - Proves `thm1_cc31_f2Rank_char` (`rk(f) ≤ 6 * c` for `110 ≤ rk(f)` and `rk(f) ≤ 6 * c + 109`
     unconditionally) and the bidirectional separation between `IP_n` and `EQ_n` (`rk(EQ_n) = 2^n`).
-/

set_option autoImplicit false

namespace PNP.PSW25CatalyticCommAndF2RankCore

open scoped BigOperators
open Finset

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Combinatorial Catalytic Communication Model (`Definitions 1–6`) -/

/-- A combinatorial `r`-round, `s`-clean, `c`-catalytic communication protocol between Alice
(holding `x : X`) and Bob (holding `y : Y`). Round `k : Fin r` is played by Alice when `k.val` is
even and by Bob when `k.val` is odd; afterwards Bob announces the answer when `r` is odd and Alice
announces the answer when `r` is even. -/
structure CatProtocol (X Y : Type*) (r s c : ℕ) where
  -- Alice's transition function at even round indices `k`.
  aliceStep : Fin r → X → (Fin c → Bool) × (Fin s → Bool) → (Fin c → Bool) × (Fin s → Bool)
  -- Bob's transition function at odd round indices `k`.
  bobStep : Fin r → Y → (Fin c → Bool) × (Fin s → Bool) → (Fin c → Bool) × (Fin s → Bool)
  -- Alice's final output function (used when `r` is even).
  aliceOut : X → (Fin c → Bool) × (Fin s → Bool) → Bool
  -- Bob's final output function (used when `r` is odd).
  bobOut : Y → (Fin c → Bool) × (Fin s → Bool) → Bool

namespace CatProtocol

/-- Single round execution on blackboard state `st`. -/
def runStep {X Y : Type*} {r s c : ℕ} (P : CatProtocol X Y r s c) (x : X) (y : Y)
    (k : Fin r) (st : (Fin c → Bool) × (Fin s → Bool)) : (Fin c → Bool) × (Fin s → Bool) :=
  if k.val % 2 = 0 then P.aliceStep k x st else P.bobStep k y st

/-- Blackboard state after executing all `r` rounds from initial state `(τ, 0^s)`. -/
def runRounds {X Y : Type*} {r s c : ℕ} (P : CatProtocol X Y r s c) (x : X) (y : Y)
    (τ : Fin c → Bool) : (Fin c → Bool) × (Fin s → Bool) :=
  (List.finRange r).foldl (fun st k => P.runStep x y k st) (τ, fun _ => false)

/-- Output bit produced by `P` on inputs `(x, y)` and initial catalytic tape `τ`. -/
def eval {X Y : Type*} {r s c : ℕ} (P : CatProtocol X Y r s c) (x : X) (y : Y)
    (τ : Fin c → Bool) : Bool :=
  let st := P.runRounds x y τ
  if r % 2 = 0 then P.aliceOut x st else P.bobOut y st

/-- `P` validly computes `f` if it restores every initial catalytic tape `τ` after `r` rounds and
outputs `f x y` for every `(x, y, τ)`. -/
def Computes {X Y : Type*} {r s c : ℕ} (P : CatProtocol X Y r s c) (f : X → Y → Bool) : Prop :=
  ∀ x y τ, (P.runRounds x y τ).1 = τ ∧ P.eval x y τ = f x y

private theorem runRounds_one {X Y : Type*} {s c : ℕ} (P : CatProtocol X Y 1 s c)
    (x : X) (y : Y) (τ : Fin c → Bool) :
    P.runRounds x y τ = P.aliceStep 0 x (τ, fun _ => false) := by
  simp [runRounds, List.finRange_succ, List.finRange_zero, runStep]

private theorem runRounds_two {X Y : Type*} {s c : ℕ} (P : CatProtocol X Y 2 s c)
    (x : X) (y : Y) (τ : Fin c → Bool) :
    P.runRounds x y τ = P.bobStep 1 y (P.aliceStep 0 x (τ, fun _ => false)) := by
  simp [runRounds, List.finRange_succ, List.finRange_zero, runStep]

private theorem runRounds_three {X Y : Type*} {s c : ℕ} (P : CatProtocol X Y 3 s c)
    (x : X) (y : Y) (τ : Fin c → Bool) :
    P.runRounds x y τ =
      P.aliceStep 2 x (P.bobStep 1 y (P.aliceStep 0 x (τ, fun _ => false))) := by
  simp [runRounds, List.finRange_succ, List.finRange_zero, runStep]

end CatProtocol

/-- Existence of a valid `r`-round, `s`-clean, `c`-catalytic protocol computing `f`. -/
def HasCatProtocol {X Y : Type*} (f : X → Y → Bool) (r s c : ℕ) : Prop :=
  ∃ P : CatProtocol X Y r s c, P.Computes f

/-- The `r`-round, `s`-clean catalytic communication complexity `CC_{r,s}(f)` when achievable. -/
noncomputable def ccCat {X Y : Type*} (f : X → Y → Bool) (r s : ℕ) : ℕ :=
  open Classical in
  if h : ∃ c, HasCatProtocol f r s c then Nat.find h else 0

/-- Lower bound bridge: if every valid `c`-bit protocol satisfies `bound ≤ c` and at least one
valid protocol exists, then `bound ≤ ccCat f r s`. -/
theorem le_ccCat_of_forall {X Y : Type*} (f : X → Y → Bool) (r s bound : ℕ)
    (hex : ∃ c, HasCatProtocol f r s c) (hlb : ∀ c, HasCatProtocol f r s c → bound ≤ c) :
    bound ≤ ccCat f r s := by
  classical
  unfold ccCat
  split_ifs
  exact hlb _ (Nat.find_spec ‹_›)

/-- Upper bound bridge: any witness `HasCatProtocol f r s c` implies `ccCat f r s ≤ c`. -/
theorem ccCat_le_of_has {X Y : Type*} (f : X → Y → Bool) (r s c : ℕ)
    (h : HasCatProtocol f r s c) : ccCat f r s ≤ c := by
  classical
  unfold ccCat
  split_ifs
  · exact Nat.find_min' ‹_› h
  · exact Nat.zero_le c

/-- `BitStr n` is the `n`-bit Boolean vector type `Fin n → Bool`. -/
abbrev BitStr (n : ℕ) := Fin n → Bool

private theorem card_bitStr (n : ℕ) : Fintype.card (BitStr n) = 2 ^ n := by
  simp [BitStr]

private theorem card_biUnion_eq {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (h : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (t a₁) (t a₂)) :
    (s.biUnion t).card = ∑ a ∈ s, (t a).card :=
  Finset.card_biUnion fun a₁ ha₁ a₂ ha₂ hne => h a₁ ha₁ a₂ ha₂ hne

private theorem card_fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) : ∑ b : β, (Finset.univ.filter fun a => g a = b).card = Fintype.card α :=
  (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _).symm.trans (by simp)

private theorem card_prod_filter_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : α → β → Prop) [DecidablePred (fun p : α × β => P p.1 p.2)]
    [∀ x, DecidablePred (P x)] :
    (Finset.univ.filter fun p : α × β => P p.1 p.2).card =
      ∑ x : α, (Finset.univ.filter fun τ : β => P x τ).card := by
  have hun : (Finset.univ.filter fun p : α × β => P p.1 p.2) =
      (Finset.univ : Finset α).biUnion fun x =>
        (Finset.univ.filter fun τ : β => P x τ).image (fun τ => (x, τ)) := by
    ext ⟨x, τ⟩; simp
  rw [hun, card_biUnion_eq]
  · refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ fun _ _ h =>
      congrArg Prod.snd h
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨x, τ⟩ hm₁ hm₂ => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_image.mp hm₁
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hm₂
    exact hne (congrArg Prod.fst (h1.trans h2.symm))

/-- `IP_n`: inner product modulo `2` over `𝔽₂^n` (`Definition 3`). -/
def ipFn (n : ℕ) (x y : BitStr n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i && y i)) false

/-- `EQ_n`: equality of `n`-bit strings (`Definition 4`). -/
def eqFn (n : ℕ) (x y : BitStr n) : Bool :=
  decide (x = y)

/-- `IND_n`: indexing function `IND_n(x, y) = y x` (`Definition 5`). -/
def indFn (n : ℕ) (x : BitStr n) (y : BitStr n → Bool) : Bool :=
  y x

/-- Left-injectivity of a two-party Boolean function (`Section 2`). -/
def LeftInjective {X Y : Type*} (f : X → Y → Bool) : Prop :=
  ∀ x₁ x₂ : X, (∀ y : Y, f x₁ y = f x₂ y) → x₁ = x₂

/-- Communication matrix of `f : X → Y → Bool` over `𝔽₂ = ZMod 2` (`Definition 6`). -/
def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y (ZMod 2) :=
  fun x y => if f x y then 1 else 0

/-- `𝔽₂`-rank of the communication matrix of `f` (`Definition 6`). -/
noncomputable def f2Rank {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) : ℕ :=
  (commMatrix f).rank

/-! ## Section 2: `Propositions 1–3`, `Lemma 1`, `Lemma 6`, & `Lemma 2` -/

/-- Monotonicity of catalytic protocols in the catalytic bit budget `c ≤ c'`. -/
theorem hasCatProtocol_mono_c {X Y : Type*} {f : X → Y → Bool} {r s c c' : ℕ}
    (hle : c ≤ c') (h : HasCatProtocol f r s c) : HasCatProtocol f r s c' := by
  obtain ⟨P, hP⟩ := h
  let proj : BitStr c' → BitStr c := fun τ i => τ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  let patch : BitStr c' → BitStr c → BitStr c' :=
    fun τ₀ σ j => if hj : j.val < c then σ ⟨j.val, hj⟩ else τ₀ j
  have hproj_patch : ∀ τ₀ σ, proj (patch τ₀ σ) = σ := fun τ₀ σ => by
    funext i; simp [proj, patch, i.isLt]
  have hpatch_proj : ∀ τ, patch τ (proj τ) = τ := fun τ => by
    funext j; by_cases hj : j.val < c <;> simp [patch, proj, hj]
  let P' : CatProtocol X Y r s c' := {
    aliceStep := fun k x ⟨τ', ω⟩ =>
      let res := P.aliceStep k x (proj τ', ω); (patch τ' res.1, res.2)
    bobStep := fun k y ⟨τ', ω⟩ =>
      let res := P.bobStep k y (proj τ', ω); (patch τ' res.1, res.2)
    aliceOut := fun x ⟨τ', ω⟩ => P.aliceOut x (proj τ', ω)
    bobOut := fun y ⟨τ', ω⟩ => P.bobOut y (proj τ', ω) }
  refine ⟨P', ?_⟩
  intro x y τ'
  have hinv : ∀ (l : List (Fin r)) (st : BitStr c × BitStr s) (τ₀ : BitStr c'),
      l.foldl (fun s' k => P'.runStep x y k s') (patch τ₀ st.1, st.2) =
        (let fin := l.foldl (fun s' k => P.runStep x y k s') st; (patch τ₀ fin.1, fin.2)) := by
    intro l; induction l with
    | nil => intro st τ₀; rfl
    | cons k ks ih =>
        intro st τ₀
        simp only [List.foldl_cons, CatProtocol.runStep, P']
        by_cases hk : k.val % 2 = 0
        · simp only [hk, ↓reduceIte, hproj_patch]
          have hpp : patch (patch τ₀ st.1) (P.aliceStep k x st).1 =
              patch τ₀ (P.aliceStep k x st).1 := by
            funext j; by_cases hj : j.val < c <;> simp [patch, hj]
          rw [hpp]; exact ih (P.aliceStep k x st) τ₀
        · simp only [hk, ↓reduceIte, hproj_patch]
          have hpp : patch (patch τ₀ st.1) (P.bobStep k y st).1 =
              patch τ₀ (P.bobStep k y st).1 := by
            funext j; by_cases hj : j.val < c <;> simp [patch, hj]
          rw [hpp]; exact ih (P.bobStep k y st) τ₀
  have hrun := hinv (List.finRange r) (proj τ', fun _ => false) τ'
  rw [hpatch_proj] at hrun
  change P'.runRounds x y τ' = (patch τ' (P.runRounds x y (proj τ')).1,
    (P.runRounds x y (proj τ')).2) at hrun
  obtain ⟨hr, he⟩ := hP x y (proj τ')
  refine ⟨by rw [hrun]; dsimp only; rw [hr, hpatch_proj], ?_⟩
  simp only [CatProtocol.eval, P', hrun, hproj_patch]
  exact he

/-- **Proposition 1 (`r = 1`):** Any 1-round catalytic protocol reduces to `0` catalytic bits. -/
theorem prop1_one_round_useless {X Y : Type*} {f : X → Y → Bool} {s c : ℕ}
    (h : HasCatProtocol f 1 s c) : HasCatProtocol f 1 s 0 := by
  obtain ⟨P, hP⟩ := h
  let τ₀ : BitStr c := fun _ => false
  let P' : CatProtocol X Y 1 s 0 := {
    aliceStep := fun k x ⟨τ', _⟩ => (τ', (P.aliceStep k x (τ₀, fun _ => false)).2)
    bobStep := fun _ _ st => st
    aliceOut := fun _ _ => false
    bobOut := fun y ⟨_, ω⟩ => P.bobOut y (τ₀, ω) }
  refine ⟨P', ?_⟩
  intro x y τ'
  obtain ⟨hreset, hout⟩ := hP x y τ₀
  rw [CatProtocol.runRounds_one] at hreset
  have hω : P.aliceStep 0 x (τ₀, fun _ => false) =
      (τ₀, (P.aliceStep 0 x (τ₀, fun _ => false)).2) := Prod.ext hreset rfl
  refine ⟨by rw [CatProtocol.runRounds_one], ?_⟩
  simp only [CatProtocol.eval, CatProtocol.runRounds_one, P', Nat.one_mod, Nat.one_ne_zero,
    ↓reduceIte]
  rw [← hω]
  simpa [CatProtocol.eval, CatProtocol.runRounds_one] using hout

private theorem exists_small_fiber_of_two_rounds {X Y : Type*} [Nonempty Y]
    {s c : ℕ} (P : CatProtocol X Y 2 s c) :
    ∃ τ_star : BitStr c,
      (Finset.univ.filter fun m : BitStr c × BitStr s =>
        (P.bobStep 1 (Classical.arbitrary Y) m).1 = τ_star).card ≤ 2 ^ s := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  let g : BitStr c × BitStr s → BitStr c := fun m => (P.bobStep 1 y₀ m).1
  have hsum : ∑ τ : BitStr c, (Finset.univ.filter fun m => g m = τ).card = 2 ^ (c + s) := by
    rw [card_fiber_sum g, Fintype.card_prod, card_bitStr, card_bitStr, pow_add]
  by_contra hgt
  push Not at hgt
  have hlt : 2 ^ (c + s) < ∑ τ : BitStr c, (Finset.univ.filter fun m => g m = τ).card := by
    have hge : ∑ _τ : BitStr c, (2 ^ s + 1) ≤
        ∑ τ : BitStr c, (Finset.univ.filter fun m => g m = τ).card :=
      Finset.sum_le_sum fun τ _ => hgt τ
    have hc : (Finset.univ : Finset (BitStr c)).card = 2 ^ c := by rw [Finset.card_univ, card_bitStr]
    rw [Finset.sum_const, smul_eq_mul, hc, mul_add, mul_one, ← pow_add] at hge
    have hpos : 0 < 2 ^ c := pow_pos (by decide) c
    omega
  omega

/-- **Proposition 1 (`r = 2`):** Any 2-round catalytic protocol (with nonempty `Y`) reduces to `0`
catalytic bits with the same clean-space budget `s`. -/
theorem prop1_two_round_useless {X Y : Type*} [Nonempty Y] {f : X → Y → Bool} {s c : ℕ}
    (h : HasCatProtocol f 2 s c) : HasCatProtocol f 2 s 0 := by
  classical
  obtain ⟨P, hP⟩ := h
  obtain ⟨τ_star, hfiber⟩ := exists_small_fiber_of_two_rounds P
  let y₀ : Y := Classical.arbitrary Y
  let S_star : Finset (BitStr c × BitStr s) :=
    Finset.univ.filter fun m => (P.bobStep 1 y₀ m).1 = τ_star
  have hcard_le : Fintype.card S_star ≤ 2 ^ s := by rw [Fintype.card_coe]; exact hfiber
  let eS := Fintype.equivFin S_star
  let eW := Fintype.equivFinOfCardEq (card_bitStr s)
  let enc (m : S_star) : BitStr s := eW.symm (Fin.castLE hcard_le (eS m))
  have henc_inj : Function.Injective enc := fun a b hab =>
    eS.injective (Fin.castLE_injective hcard_le (eW.symm.injective hab))
  let dec : BitStr s → BitStr c × BitStr s := fun ω =>
    if hex : ∃ m : S_star, enc m = ω then (Classical.choose hex).1 else (τ_star, fun _ => false)
  have hdec_enc : ∀ m : S_star, dec (enc m) = m.1 := fun m => by
    dsimp only [dec]; split_ifs with hex
    · exact congrArg Subtype.val (henc_inj (Classical.choose_spec hex))
    · exact absurd ⟨m, rfl⟩ hex
  let P' : CatProtocol X Y 2 s 0 := {
    aliceStep := fun _ x ⟨τ', ω⟩ =>
      if hm : P.aliceStep 0 x (τ_star, fun _ => false) ∈ S_star then
        (τ', enc ⟨P.aliceStep 0 x (τ_star, fun _ => false), hm⟩)
      else (τ', ω)
    bobStep := fun _ y ⟨τ', ω⟩ => (τ', (P.bobStep 1 y (dec ω)).2)
    aliceOut := fun x ⟨_, ω⟩ => P.aliceOut x (τ_star, ω)
    bobOut := fun _ _ => false }
  refine ⟨P', ?_⟩
  intro x y τ'
  have hm : P.aliceStep 0 x (τ_star, fun _ => false) ∈ S_star := by
    simp only [S_star, Finset.mem_filter, Finset.mem_univ, true_and]
    have hres := (hP x y₀ τ_star).1
    rwa [CatProtocol.runRounds_two] at hres
  have hdec_m := hdec_enc ⟨P.aliceStep 0 x (τ_star, fun _ => false), hm⟩
  obtain ⟨hreset, hout⟩ := hP x y τ_star
  rw [CatProtocol.runRounds_two] at hreset
  have hst : P.bobStep 1 y (P.aliceStep 0 x (τ_star, fun _ => false)) =
      (τ_star, (P.bobStep 1 y (P.aliceStep 0 x (τ_star, fun _ => false))).2) :=
    Prod.ext hreset rfl
  refine ⟨by rw [CatProtocol.runRounds_two]; dsimp only [P']; (split_ifs; rfl), ?_⟩
  dsimp only [CatProtocol.eval]
  rw [CatProtocol.runRounds_two]
  dsimp only [P']
  simp only [Nat.mod_self, ↓reduceIte]
  split_ifs
  dsimp only at hdec_m ⊢; rw [hdec_m, ← hst]
  simpa [CatProtocol.eval, CatProtocol.runRounds_two] using hout

/-- Bitwise XOR of two `BitStr n`. -/
def bitXor {n : ℕ} (a b : BitStr n) : BitStr n := fun i => xor (a i) (b i)

/-- Bitwise XOR cancels itself: `(a ⊕ b) ⊕ b = a`. -/
@[simp] theorem bitXor_cancel_right {n : ℕ} (a b : BitStr n) : bitXor (bitXor a b) b = a := by
  funext i; unfold bitXor; cases a i <;> cases b i <;> rfl

/-- `ipFn` distributes over `bitXor` on the left. -/
theorem ipFn_bitXor_left {n : ℕ} (a b y : BitStr n) :
    ipFn n (bitXor a b) y = xor (ipFn n a y) (ipFn n b y) := by
  unfold ipFn bitXor
  have hfold : ∀ (l : List (Fin n)) (acc₁ acc₂ : Bool),
      l.foldl (fun acc i => xor acc (xor (a i) (b i) && y i)) (xor acc₁ acc₂) =
      xor (l.foldl (fun acc i => xor acc (a i && y i)) acc₁)
          (l.foldl (fun acc i => xor acc (b i && y i)) acc₂) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i is ih =>
        intro acc₁ acc₂; simp only [List.foldl_cons]
        have hstep : xor (xor acc₁ acc₂) (xor (a i) (b i) && y i) =
            xor (xor acc₁ (a i && y i)) (xor acc₂ (b i && y i)) := by
          cases acc₁ <;> cases acc₂ <;> cases a i <;> cases b i <;> cases y i <;> rfl
        rw [hstep, ih]
  exact hfold (List.finRange n) false false

/-- **Proposition 3 (`CC_{3,1}(IP_n) ≤ n`):** Inner product over `𝔽₂^n` has a 3-round,
1-clean-bit catalytic protocol using `n` catalytic bits. -/
theorem prop3_ip_protocol (n : ℕ) : HasCatProtocol (ipFn n) 3 1 n := by
  refine ⟨{
    aliceStep := fun _ x ⟨τ, ω⟩ => (bitXor τ x, ω)
    bobStep := fun _ y ⟨τ, _⟩ => (τ, fun _ => ipFn n τ y)
    aliceOut := fun _ _ => false
    bobOut := fun y ⟨τ, ω⟩ => xor (ω 0) (ipFn n τ y) }, ?_⟩
  intro x y τ
  rw [CatProtocol.runRounds_three]
  refine ⟨by simp, ?_⟩
  simp only [CatProtocol.eval, CatProtocol.runRounds_three]
  change xor (ipFn n (bitXor τ x) y) (ipFn n (bitXor (bitXor τ x) x) y) = ipFn n x y
  rw [bitXor_cancel_right, ipFn_bitXor_left]
  cases ipFn n τ y <;> cases ipFn n x y <;> rfl

/-- Canonical equivalence between `BitStr n` and `Fin (2 ^ n)`. -/
noncomputable def bitStrEquivFin (n : ℕ) : BitStr n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (card_bitStr n)

/-- **Proposition 2 (`CC_{3,1}(f) ≤ 2^{min(nₐ, n_b)}`):** Every Boolean function on `nₐ × n_b` bits
has a 3-round, 1-clean catalytic protocol using `2^{min nₐ n_b}` catalytic bits. -/
theorem prop2_three_round_upper_bound (n_a n_b : ℕ) (f : BitStr n_a → BitStr n_b → Bool) :
    HasCatProtocol f 3 1 (2 ^ min n_a n_b) := by
  by_cases hle : n_a ≤ n_b
  · rw [min_eq_left hle]
    let e := bitStrEquivFin n_a
    let delta (x : BitStr n_a) : BitStr (2 ^ n_a) := fun j => decide (j = e x)
    let colIP (y : BitStr n_b) (τ : BitStr (2 ^ n_a)) : Bool :=
      ipFn (2 ^ n_a) τ (fun j => f (e.symm j) y)
    have hip_delta : ∀ x y, ipFn (2 ^ n_a) (delta x) (fun j => f (e.symm j) y) = f x y := by
      intro x y
      unfold ipFn
      have hsum : ∀ (l : List (Fin (2 ^ n_a))) (acc : Bool), l.Nodup →
          l.foldl (fun a j => xor a (delta x j && f (e.symm j) y)) acc =
            if e x ∈ l then xor acc (f x y) else acc := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons j js ih =>
            intro acc hnd
            have hnd' := List.nodup_cons.mp hnd
            simp only [List.foldl_cons, List.mem_cons]
            by_cases hj : j = e x
            · subst hj
              have hstep : (delta x (e x) && f (e.symm (e x)) y) = f x y := by simp [delta]
              rw [hstep, ih _ hnd'.2]
              simp [hnd'.1]
            · have hstep : (delta x j && f (e.symm j) y) = false := by simp [delta, hj]
              rw [hstep, Bool.xor_false, ih _ hnd'.2]
              simp [Ne.symm hj]
      simpa using hsum (List.finRange (2 ^ n_a)) false (List.nodup_finRange _)
    refine ⟨{
      aliceStep := fun _ x ⟨τ, ω⟩ => (bitXor τ (delta x), ω)
      bobStep := fun _ y ⟨τ, _⟩ => (τ, fun _ => colIP y τ)
      aliceOut := fun _ _ => false
      bobOut := fun y ⟨τ, ω⟩ => xor (ω 0) (colIP y τ) }, ?_⟩
    intro x y τ
    rw [CatProtocol.runRounds_three]
    refine ⟨by simp, ?_⟩
    simp only [CatProtocol.eval, CatProtocol.runRounds_three]
    change xor (colIP y (bitXor τ (delta x))) (colIP y (bitXor (bitXor τ (delta x)) (delta x))) = f x y
    rw [bitXor_cancel_right]
    simp only [colIP, ipFn_bitXor_left, hip_delta]
    cases ipFn (2 ^ n_a) τ (fun j => f (e.symm j) y) <;> cases f x y <;> rfl
  · have hlt : n_b < n_a := Nat.lt_of_not_le hle
    rw [min_eq_right hlt.le]
    let e := bitStrEquivFin n_b
    let xorRow (x : BitStr n_a) (τ : BitStr (2 ^ n_b)) : BitStr (2 ^ n_b) :=
      fun j => xor (τ j) (f x (e.symm j))
    have hself : ∀ x τ, xorRow x (xorRow x τ) = τ := fun x τ => by funext j; simp [xorRow]
    refine ⟨{
      aliceStep := fun _ x ⟨τ, ω⟩ => (xorRow x τ, ω)
      bobStep := fun _ y ⟨τ, _⟩ => (τ, fun _ => τ (e y))
      aliceOut := fun _ _ => false
      bobOut := fun y ⟨τ, ω⟩ => xor (ω 0) (τ (e y)) }, ?_⟩
    intro x y τ
    rw [CatProtocol.runRounds_three]
    refine ⟨by simp [hself], ?_⟩
    simp only [CatProtocol.eval, CatProtocol.runRounds_three]
    change xor (xorRow x τ (e y)) (xorRow x (xorRow x τ) (e y)) = f x y
    rw [hself]
    simp only [xorRow, Equiv.symm_apply_apply]
    cases τ (e y) <;> cases f x y <;> rfl

/-- Helper converting a `ZMod 2` value back to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
private theorem zmod2_bool_roundtrip (z : ZMod 2) :
    (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
  by_cases hz : z = 1
  · simp [hz]
  · have hlt := ZMod.val_lt z
    have hne : z.val ≠ 1 := fun h => hz (by rw [← ZMod.natCast_zmod_val z, h]; simp)
    have hz0 : z = 0 := by rw [← ZMod.natCast_zmod_val z, show z.val = 0 by omega]; simp
    simp [hz0]

/-- **Lemma 1 (`CC_{3,1}(f) ≤ rk_{𝔽₂}(f)`):** Any function `f : X → Y → Bool` on finite types
has a 3-round, 1-clean catalytic protocol using `f2Rank f` catalytic bits. -/
theorem lemma1_cc31_le_f2Rank {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) : HasCatProtocol f 3 1 (f2Rank f) := by
  classical
  let M : Matrix X Y (ZMod 2) := commMatrix f
  let Mrow : X → (Y → ZMod 2) := fun x => M x
  let rowSpace := Submodule.span (ZMod 2) (Set.range Mrow)
  have hrank : Module.finrank (ZMod 2) rowSpace = f2Rank f := by
    unfold f2Rank
    rw [← Matrix.rank_transpose M, Matrix.rank_eq_finrank_span_cols]
    rfl
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range Mrow)
  have hb_fin : Finite b := Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range Mrow) hb_sub)
  let _instF : Fintype b := @Fintype.ofFinite b hb_fin
  let eIdx : b ≃ Fin (Fintype.card b) := Fintype.equivFin b
  have hb_card : Fintype.card b = f2Rank f := by
    calc Fintype.card b
        = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Subtype.val : b → Y → ZMod 2))) :=
          (finrank_span_eq_card hb_ind).symm
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (b : Set (Y → ZMod 2))) :=
          congrArg (fun S : Set (Y → ZMod 2) => Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S))
            (by ext w; simp)
      _ = Module.finrank (ZMod 2) rowSpace := by rw [hb_span]
      _ = f2Rank f := hrank
  let r := f2Rank f
  let idx : Fin r → b := fun i => eIdx.symm (Fin.cast hb_card.symm i)
  let v : Fin r → (Y → ZMod 2) := fun i => (idx i).1
  have hv_ind : LinearIndependent (ZMod 2) v :=
    hb_ind.comp idx (eIdx.symm.injective.comp (Fin.cast_injective _))
  have hv_span : Submodule.span (ZMod 2) (Set.range v) = rowSpace := by
    dsimp only [rowSpace]
    rw [← hb_span]; congr 1; ext w; simp only [Set.mem_range, v, idx]
    constructor
    · rintro ⟨i, rfl⟩; exact (eIdx.symm (Fin.cast hb_card.symm i)).2
    · intro hw; refine ⟨Fin.cast hb_card (eIdx ⟨w, hw⟩), ?_⟩
      simp
  let B := Module.Basis.span hv_ind
  let coeff (x : X) (i : Fin r) : Bool :=
    have hx : Mrow x ∈ Submodule.span (ZMod 2) (Set.range v) := by
      rw [hv_span]; exact Submodule.subset_span ⟨x, rfl⟩
    decide (B.repr ⟨Mrow x, hx⟩ i = 1)
  have hcoeff_sum : ∀ x y, (∑ i : Fin r, (if coeff x i then (1 : ZMod 2) else 0) * v i y) =
      M x y := by
    intro x y
    have hx : Mrow x ∈ Submodule.span (ZMod 2) (Set.range v) := by
      rw [hv_span]; exact Submodule.subset_span ⟨x, rfl⟩
    have hval := congrFun (congrArg Subtype.val (B.sum_repr ⟨Mrow x, hx⟩)) y
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, B, Module.Basis.span_apply] at hval
    change (∑ i : Fin r, (if coeff x i then (1 : ZMod 2) else 0) * v i y) = Mrow x y
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp only [coeff]; exact zmod2_bool_roundtrip _
  let evalLin : BitStr r → Y → Bool :=
    fun τ y => decide ((∑ i : Fin r, (if τ i then (1 : ZMod 2) else 0) * v i y) = 1)
  have heval_xor : ∀ x y τ, evalLin (bitXor τ (coeff x)) y = xor (evalLin τ y) (f x y) := by
    intro x y τ
    have hsum : (∑ i : Fin r, (if bitXor τ (coeff x) i then (1 : ZMod 2) else 0) * v i y) =
        (∑ i : Fin r, (if τ i then (1 : ZMod 2) else 0) * v i y) + M x y := by
      rw [← hcoeff_sum x y, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hti : τ i with _ | _ <;> rcases hci : coeff x i with _ | _ <;>
        simp [bitXor, hti, hci, CharTwo.add_self_eq_zero]
    simp only [evalLin, hsum]
    have hz12 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
      have hlt := ZMod.val_lt a
      have ha := ZMod.natCast_zmod_val a
      have hval : a.val = 0 ∨ a.val = 1 := by omega
      rcases hval with h0 | h1
      · left; rw [← ha, h0]; simp
      · right; rw [← ha, h1]; simp
    rcases hz12 (∑ i : Fin r, (if τ i then (1 : ZMod 2) else 0) * v i y) with ha | ha <;>
      cases hf : f x y
    · rw [ha]; simp [M, commMatrix, hf]
    · rw [ha]; simp [M, commMatrix, hf]
    · rw [ha]; simp [M, commMatrix, hf]
    · rw [ha]; simp [M, commMatrix, hf]
  refine ⟨{
    aliceStep := fun _ x ⟨τ, ω⟩ => (bitXor τ (coeff x), ω)
    bobStep := fun _ y ⟨τ, _⟩ => (τ, fun _ => evalLin τ y)
    aliceOut := fun _ _ => false
    bobOut := fun y ⟨τ, ω⟩ => xor (ω 0) (evalLin τ y) }, ?_⟩
  intro x y τ
  rw [CatProtocol.runRounds_three]
  refine ⟨by simp, ?_⟩
  simp only [CatProtocol.eval, CatProtocol.runRounds_three]
  change xor (evalLin (bitXor τ (coeff x)) y) (evalLin (bitXor (bitXor τ (coeff x)) (coeff x)) y) =
    f x y
  rw [bitXor_cancel_right, heval_xor]
  cases evalLin τ y <;> cases f x y <;> rfl

/-- A sometimes-one-way catalytic protocol (`Lemma 6`) with `bad ≤ 2^s / (2^s + 1)` fraction of
all `(x, τ)` pairs. -/
structure SometimesOneWayProtocol (X Y : Type*) (s c : ℕ) where
  -- Alice's injective encoding into `c + s * (2^s + 1)` bits.
  alpha : X → BitStr c → BitStr (c + s * (2 ^ s + 1))
  -- Injectivity of `alpha x` for every `x`.
  alpha_inj : ∀ x, Function.Injective (alpha x)
  -- Bob's remembered `s`-bit string from Alice's message.
  betaRem : Y → BitStr (c + s * (2 ^ s + 1)) → BitStr s
  -- Bob's output function taking `(τ, ω)`.
  betaOut : Y → BitStr c → BitStr s → Bool

/-- Bad pair `(x, τ)` in a `SometimesOneWayProtocol`: some `y` fails to compute `f x y`. -/
def SometimesOneWayProtocol.IsBad {X Y : Type*} {s c : ℕ}
    (Q : SometimesOneWayProtocol X Y s c) (f : X → Y → Bool) (x : X) (τ : BitStr c) : Prop :=
  ∃ y : Y, Q.betaOut y τ (Q.betaRem y (Q.alpha x τ)) ≠ f x y

private theorem cat_reach_disjoint {X Y : Type*} [Fintype Y] {f : X → Y → Bool} {s c : ℕ}
    (P : CatProtocol X Y 3 s c) (hP : P.Computes f) (x : X) :
    ∀ τ₁ τ₂ : BitStr c, τ₁ ≠ τ₂ →
      Disjoint (Finset.univ.filter fun γ' => ∃ y : Y, P.bobStep 1 y (P.aliceStep 0 x (τ₁, fun _ => false)) = γ')
               (Finset.univ.filter fun γ' => ∃ y : Y, P.bobStep 1 y (P.aliceStep 0 x (τ₂, fun _ => false)) = γ') := by
  intro τ₁ τ₂ hne
  refine Finset.disjoint_left.mpr fun γ' hm₁ hm₂ => ?_
  obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp hm₁).2
  obtain ⟨y₂, hy₂⟩ := (Finset.mem_filter.mp hm₂).2
  have h1 := (hP x y₁ τ₁).1
  have h2 := (hP x y₂ τ₂).1
  rw [CatProtocol.runRounds_three, hy₁] at h1
  rw [CatProtocol.runRounds_three, hy₂] at h2
  exact hne (h1.symm.trans h2)

/-- **Lemma 6 (`[F-PSW25-3]` `1/(2^s + 1)` fix):** Any 3-round, `s`-clean, `c`-catalytic protocol
computing `f` yields a `SometimesOneWayProtocol` with at most `2^s / (2^s + 1)` fraction of bad
pairs `(x, τ)` (equivalently, `(2^s + 1) * |Bad| ≤ 2^s * |X| * 2^c`, correcting the proof's
`1/(s+1)` typo to `1/(2^s+1)`). -/
theorem lemma6_sometimes_one_way {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y]
    {f : X → Y → Bool} {s c : ℕ} (h : HasCatProtocol f 3 s c) :
    ∃ Q : SometimesOneWayProtocol X Y s c,
      open Classical in
      (2 ^ s + 1) * (Finset.univ.filter fun p : X × BitStr c =>
        Q.IsBad f p.1 p.2).card ≤ 2 ^ s * (Fintype.card X * 2 ^ c) := by
  classical
  obtain ⟨P, hP⟩ := h
  let reach (γ : BitStr c × BitStr s) : Finset (BitStr c × BitStr s) :=
    Finset.univ.filter fun γ' => ∃ y : Y, P.bobStep 1 y γ = γ'
  let talk (γ : BitStr c × BitStr s) : ℕ := (reach γ).card
  have hsum_talk : ∀ x : X,
      ∑ τ : BitStr c, talk (P.aliceStep 0 x (τ, fun _ => false)) ≤ 2 ^ (c + s) := by
    intro x
    rw [← card_biUnion_eq Finset.univ _ (fun τ₁ _ τ₂ _ hne => cat_reach_disjoint P hP x τ₁ τ₂ hne)]
    calc (Finset.univ.biUnion fun τ => reach (P.aliceStep 0 x (τ, fun _ => false))).card
        ≤ (Finset.univ : Finset (BitStr c × BitStr s)).card := Finset.card_le_univ _
      _ = 2 ^ (c + s) := by rw [Finset.card_univ, Fintype.card_prod, card_bitStr, card_bitStr, pow_add]
  have ha1_inj : ∀ x : X, Function.Injective (fun τ => P.aliceStep 0 x (τ, fun _ => false)) := by
    intro x τ₁ τ₂ heq
    dsimp only at heq
    let y₀ := Classical.arbitrary Y
    have h1 := (hP x y₀ τ₁).1
    have h2 := (hP x y₀ τ₂).1
    rw [CatProtocol.runRounds_three, heq] at h1
    rw [CatProtocol.runRounds_three] at h2
    exact h1.symm.trans h2
  let encDomain : (BitStr c × BitStr s) × (Fin (2 ^ s) → BitStr s) ≃ BitStr (c + s * (2 ^ s + 1)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring)
  let eReach (γ : BitStr c × BitStr s) : reach γ ≃ Fin (talk γ) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (reach γ))
  let pack (x : X) (τ : BitStr c) : BitStr (c + s * (2 ^ s + 1)) :=
    let γ := P.aliceStep 0 x (τ, fun _ => false)
    let tbl : Fin (2 ^ s) → BitStr s := fun i =>
      if hle : talk γ ≤ 2 ^ s then
        if hex : ∃ v : reach γ, Fin.castLE hle (eReach γ v) = i then
          (P.aliceStep 2 x (Classical.choose hex).1).2
        else fun _ => false
      else fun _ => false
    encDomain (γ, tbl)
  let unpackRem (y : Y) (msg : BitStr (c + s * (2 ^ s + 1))) : BitStr s :=
    let (γ, tbl) := encDomain.symm msg
    if hle : talk γ ≤ 2 ^ s then
      let v : reach γ := ⟨P.bobStep 1 y γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩⟩
      tbl (Fin.castLE hle (eReach γ v))
    else fun _ => false
  let Q : SometimesOneWayProtocol X Y s c := {
    alpha := pack
    alpha_inj := fun x τ₁ τ₂ heq => ha1_inj x (congrArg Prod.fst (encDomain.injective heq))
    betaRem := unpackRem
    betaOut := fun y τ ω => P.bobOut y (τ, ω) }
  refine ⟨Q, ?_⟩
  have hgood_of_le : ∀ x τ, talk (P.aliceStep 0 x (τ, fun _ => false)) ≤ 2 ^ s → ¬ Q.IsBad f x τ := by
    intro x τ hle ⟨y, hy⟩
    apply hy
    let γ := P.aliceStep 0 x (τ, fun _ => false)
    let v : reach γ := ⟨P.bobStep 1 y γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩⟩
    let i := Fin.castLE hle (eReach γ v)
    have hex : ∃ v' : reach γ, Fin.castLE hle (eReach γ v') = i := ⟨v, rfl⟩
    have hv_eq : Classical.choose hex = v :=
      (eReach γ).injective (Fin.castLE_injective hle (Classical.choose_spec hex))
    have hrem : Q.betaRem y (Q.alpha x τ) = (P.aliceStep 2 x (P.bobStep 1 y γ)).2 := by
      dsimp only [Q, unpackRem, pack]
      rw [Equiv.symm_apply_apply]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hle), dite_eq_left_of_eq_true (eq_true hle),
        dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg (fun v' : reach γ => (P.aliceStep 2 x v'.1).2) hv_eq
    rw [hrem]
    dsimp only [Q]
    obtain ⟨hr, he⟩ := hP x y τ
    rw [CatProtocol.runRounds_three] at hr
    have hst : P.aliceStep 2 x (P.bobStep 1 y γ) =
        (τ, (P.aliceStep 2 x (P.bobStep 1 y γ)).2) := Prod.ext hr rfl
    have he' : P.bobOut y (P.aliceStep 2 x (P.bobStep 1 y γ)) = f x y := by
      simpa [CatProtocol.eval, CatProtocol.runRounds_three, γ] using he
    rw [← hst]; exact he'
  have hbad_x : ∀ x : X,
      (2 ^ s + 1) * (Finset.univ.filter fun τ : BitStr c => Q.IsBad f x τ).card ≤ 2 ^ s * 2 ^ c := by
    intro x
    let B := Finset.univ.filter fun τ : BitStr c => Q.IsBad f x τ
    let G := Finset.univ.filter fun τ : BitStr c => ¬ Q.IsBad f x τ
    have hdisj : Disjoint B G :=
      Finset.disjoint_left.mpr fun τ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : B ∪ G = Finset.univ := by ext τ; simp [B, G, em]
    have hcard : B.card + G.card = 2 ^ c := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, card_bitStr]
    have hB_talk : ∀ τ ∈ B, 2 ^ s + 1 ≤ talk (P.aliceStep 0 x (τ, fun _ => false)) := fun τ hτ => by
      by_contra hlt; exact hgood_of_le x τ (by omega) (Finset.mem_filter.mp hτ).2
    have hG_talk : ∀ τ ∈ G, 1 ≤ talk (P.aliceStep 0 x (τ, fun _ => false)) := fun τ _ =>
      Finset.card_pos.mpr ⟨P.bobStep 1 (Classical.arbitrary Y) _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.arbitrary Y, rfl⟩⟩
    have hsum_split : (2 ^ s + 1) * B.card + G.card ≤ 2 ^ (c + s) := by
      calc (2 ^ s + 1) * B.card + G.card
          = (∑ _τ ∈ B, (2 ^ s + 1)) + (∑ _τ ∈ G, 1) := by simp [smul_eq_mul, mul_comm]
        _ ≤ (∑ τ ∈ B, talk (P.aliceStep 0 x (τ, fun _ => false))) +
            (∑ τ ∈ G, talk (P.aliceStep 0 x (τ, fun _ => false))) :=
              Nat.add_le_add (Finset.sum_le_sum hB_talk) (Finset.sum_le_sum hG_talk)
        _ = ∑ τ ∈ B ∪ G, talk (P.aliceStep 0 x (τ, fun _ => false)) := (Finset.sum_union hdisj).symm
        _ = ∑ τ : BitStr c, talk (P.aliceStep 0 x (τ, fun _ => false)) := by rw [hun]
        _ ≤ 2 ^ (c + s) := hsum_talk x
    rw [pow_add, mul_comm (2 ^ c) (2 ^ s)] at hsum_split
    have hB_le : B.card ≤ 2 ^ c := by omega
    nlinarith
  rw [card_prod_filter_eq (fun x τ => Q.IsBad f x τ), Finset.mul_sum]
  calc ∑ x : X, (2 ^ s + 1) * (Finset.univ.filter fun τ => Q.IsBad f x τ).card
      ≤ ∑ _x : X, 2 ^ s * 2 ^ c := Finset.sum_le_sum fun x _ => hbad_x x
    _ = 2 ^ s * (Fintype.card X * 2 ^ c) := by simp [smul_eq_mul]; ring

/-- A mostly-one-way catalytic protocol (`Lemma 2`) for left-injective `f` and `s = 1`. -/
structure MostlyOneWayProtocol (X Y : Type*) (c : ℕ) where
  -- Alice's injective encoding into `c + 3` bits.
  alpha : X → BitStr c → BitStr (c + 3)
  -- Injectivity of `alpha x` for every `x`.
  alpha_inj : ∀ x, Function.Injective (alpha x)
  -- Bob's remembered 1-bit function.
  betaRem : Y → BitStr (c + 3) → Bool
  -- Bob's output bit function taking `(τ, b)`.
  betaOut : Y → BitStr c → Bool → Bool
  -- Non-degeneracy: `betaOut y τ false ≠ betaOut y τ true` for all `y, τ`.
  betaOut_ne : ∀ y τ, betaOut y τ false ≠ betaOut y τ true

/-- Bad pair `(x, τ)` in a `MostlyOneWayProtocol`. -/
def MostlyOneWayProtocol.IsBad {X Y : Type*} {c : ℕ}
    (Q : MostlyOneWayProtocol X Y c) (f : X → Y → Bool) (x : X) (τ : BitStr c) : Prop :=
  ∃ y : Y, Q.betaOut y τ (Q.betaRem y (Q.alpha x τ)) ≠ f x y

/-- **Lemma 2 (`mostly-one-way-catalytic`):** Every left-injective function `f : X → Y → Bool`
with `CC_{3,1}(f) ≤ c` has a `MostlyOneWayProtocol` with at most `2^{c+1}` bad pairs `(x, τ)`. -/
theorem lemma2_mostly_one_way {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y]
    {f : X → Y → Bool} (hl : LeftInjective f) {c : ℕ} (h : HasCatProtocol f 3 1 c) :
    ∃ Q : MostlyOneWayProtocol X Y c,
      open Classical in
      (Finset.univ.filter fun p : X × BitStr c => Q.IsBad f p.1 p.2).card ≤ 2 ^ (c + 1) := by
  classical
  obtain ⟨P, hP⟩ := h
  let reach (γ : BitStr c × BitStr 1) : Finset (BitStr c × BitStr 1) :=
    Finset.univ.filter fun γ' => ∃ y : Y, P.bobStep 1 y γ = γ'
  let talk (γ : BitStr c × BitStr 1) : ℕ := (reach γ).card
  have hsum_talk : ∀ x : X,
      ∑ τ : BitStr c, talk (P.aliceStep 0 x (τ, fun _ => false)) ≤ 2 ^ (c + 1) := by
    intro x
    rw [← card_biUnion_eq Finset.univ _ (fun τ₁ _ τ₂ _ hne => cat_reach_disjoint P hP x τ₁ τ₂ hne)]
    calc (Finset.univ.biUnion fun τ => reach (P.aliceStep 0 x (τ, fun _ => false))).card
        ≤ (Finset.univ : Finset (BitStr c × BitStr 1)).card := Finset.card_le_univ _
      _ = 2 ^ (c + 1) := by rw [Finset.card_univ, Fintype.card_prod, card_bitStr, card_bitStr, pow_add]
  have ha1_inj : ∀ x : X, Function.Injective (fun τ => P.aliceStep 0 x (τ, fun _ => false)) := by
    intro x τ₁ τ₂ heq
    dsimp only at heq
    let y₀ := Classical.arbitrary Y
    have h1 := (hP x y₀ τ₁).1
    have h2 := (hP x y₀ τ₂).1
    rw [CatProtocol.runRounds_three, heq] at h1
    rw [CatProtocol.runRounds_three] at h2
    exact h1.symm.trans h2
  let encEquiv : (BitStr c × BitStr 1) × (Fin 2 → Bool) ≃ BitStr (c + 3) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_add, ← pow_add])
  let eReach (γ : BitStr c × BitStr 1) : reach γ ≃ Fin (talk γ) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (reach γ))
  let pack (x : X) (τ : BitStr c) : BitStr (c + 3) :=
    let γ := P.aliceStep 0 x (τ, fun _ => false)
    let tbl : Fin 2 → Bool := fun i =>
      if hle : talk γ ≤ 2 then
        if hex : ∃ v : reach γ, Fin.castLE hle (eReach γ v) = i then
          (P.aliceStep 2 x (Classical.choose hex).1).2 0
        else false
      else false
    encEquiv (γ, tbl)
  let rawRem (y : Y) (msg : BitStr (c + 3)) : Bool :=
    let (γ, tbl) := encEquiv.symm msg
    if hle : talk γ ≤ 2 then
      let v : reach γ := ⟨P.bobStep 1 y γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩⟩
      tbl (Fin.castLE hle (eReach γ v))
    else false
  let isColConst (y : Y) : Prop := ∀ x₁ x₂ : X, f x₁ y = f x₂ y
  let betaRem (y : Y) (msg : BitStr (c + 3)) : Bool :=
    if isColConst y then (if hX : ∃ x : X, True then f hX.choose y else false) else rawRem y msg
  let betaOut (y : Y) (τ : BitStr c) (b : Bool) : Bool :=
    if isColConst y then b else P.bobOut y (τ, fun _ => b)
  have hbetaOut_ne : ∀ y τ, betaOut y τ false ≠ betaOut y τ true := fun y τ => by
    by_cases hconst : isColConst y
    · simp [betaOut, hconst]
    · simp only [betaOut, hconst, ↓reduceIte]
      have hnc : ∃ x₁ x₂ : X, f x₁ y ≠ f x₂ y := by
        by_contra hall; push Not at hall; exact hconst hall
      obtain ⟨x₁, x₂, hne⟩ := hnc
      let b₁ := (P.aliceStep 2 x₁ (P.bobStep 1 y (P.aliceStep 0 x₁ (τ, fun _ => false)))).2 0
      let b₂ := (P.aliceStep 2 x₂ (P.bobStep 1 y (P.aliceStep 0 x₂ (τ, fun _ => false)))).2 0
      have he₁ : P.bobOut y (τ, fun _ => b₁) = f x₁ y := by
        obtain ⟨hr, he⟩ := hP x₁ y τ
        rw [CatProtocol.runRounds_three] at hr
        have hst : P.aliceStep 2 x₁ (P.bobStep 1 y (P.aliceStep 0 x₁ (τ, fun _ => false))) =
            (τ, fun _ => b₁) := Prod.ext hr (funext fun i => by fin_cases i; rfl)
        simpa [CatProtocol.eval, CatProtocol.runRounds_three, hst] using he
      have he₂ : P.bobOut y (τ, fun _ => b₂) = f x₂ y := by
        obtain ⟨hr, he⟩ := hP x₂ y τ
        rw [CatProtocol.runRounds_three] at hr
        have hst : P.aliceStep 2 x₂ (P.bobStep 1 y (P.aliceStep 0 x₂ (τ, fun _ => false))) =
            (τ, fun _ => b₂) := Prod.ext hr (funext fun i => by fin_cases i; rfl)
        simpa [CatProtocol.eval, CatProtocol.runRounds_three, hst] using he
      cases hb₁ : b₁ <;> cases hb₂ : b₂ <;> simp_all
      exact fun h => hne h.symm
  let Q : MostlyOneWayProtocol X Y c := {
    alpha := pack
    alpha_inj := fun x τ₁ τ₂ heq => ha1_inj x (congrArg Prod.fst (encEquiv.injective heq))
    betaRem := betaRem
    betaOut := betaOut
    betaOut_ne := hbetaOut_ne }
  refine ⟨Q, ?_⟩
  have hbad_talk : ∀ x τ, Q.IsBad f x τ → 3 ≤ talk (P.aliceStep 0 x (τ, fun _ => false)) := by
    intro x τ ⟨y, hy⟩
    by_contra hlt
    have hle : talk (P.aliceStep 0 x (τ, fun _ => false)) ≤ 2 := by omega
    apply hy
    by_cases hconst : isColConst y
    · simp only [Q, betaOut, betaRem, hconst, ↓reduceIte]
      split_ifs with hX
      · exact hconst hX.choose x
      · exact absurd ⟨x, trivial⟩ hX
    · simp only [Q, betaOut, betaRem, hconst, ↓reduceIte]
      let γ := P.aliceStep 0 x (τ, fun _ => false)
      let v : reach γ := ⟨P.bobStep 1 y γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩⟩
      let i := Fin.castLE hle (eReach γ v)
      have hex : ∃ v' : reach γ, Fin.castLE hle (eReach γ v') = i := ⟨v, rfl⟩
      have hv_eq : Classical.choose hex = v :=
        (eReach γ).injective (Fin.castLE_injective hle (Classical.choose_spec hex))
      have hrem : rawRem y (pack x τ) = (P.aliceStep 2 x (P.bobStep 1 y γ)).2 0 := by
        dsimp only [rawRem, pack]
        rw [Equiv.symm_apply_apply]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hle), dite_eq_left_of_eq_true (eq_true hle),
          dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg (fun v' : reach γ => (P.aliceStep 2 x v'.1).2 0) hv_eq
      rw [hrem]
      obtain ⟨hr, he⟩ := hP x y τ
      rw [CatProtocol.runRounds_three] at hr
      have hst : P.aliceStep 2 x (P.bobStep 1 y γ) =
          (τ, fun _ => (P.aliceStep 2 x (P.bobStep 1 y γ)).2 0) :=
        Prod.ext hr (funext fun j => by fin_cases j; rfl)
      have he' : P.bobOut y (P.aliceStep 2 x (P.bobStep 1 y γ)) = f x y := by
        simpa [CatProtocol.eval, CatProtocol.runRounds_three, γ] using he
      rw [← hst]; exact he'
  let Choiceless := Finset.univ.filter fun p : X × BitStr c =>
    talk (P.aliceStep 0 p.1 (p.2, fun _ => false)) = 1
  have hchoiceless_le : Choiceless.card ≤ 2 ^ (c + 1) := by
    by_contra hgt; push Not at hgt
    let fiber (τ : BitStr c) := Choiceless.filter fun p => p.2 = τ
    have hsum_fib : ∑ τ : BitStr c, (fiber τ).card = Choiceless.card := by
      rw [← card_biUnion_eq Finset.univ _ (fun τ₁ _ τ₂ _ hne =>
        Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext p; simp [fiber]
    have hex_tau : ∃ τ : BitStr c, 3 ≤ (fiber τ).card := by
      by_contra hle2; push Not at hle2
      have hle_sum : Choiceless.card ≤ ∑ _τ : BitStr c, 2 := by
        rw [← hsum_fib]; exact Finset.sum_le_sum fun τ _ => Nat.le_of_lt_succ (hle2 τ)
      have hcpow : (∑ _τ : BitStr c, 2) = 2 ^ (c + 1) := by
        rw [Finset.sum_const, Finset.card_univ, card_bitStr, smul_eq_mul, pow_add, pow_one, mul_comm]
      omega
    obtain ⟨τ, hfib3⟩ := hex_tau
    let bitOf (p : X × BitStr c) : Bool :=
      (P.aliceStep 2 p.1 (P.bobStep 1 (Classical.arbitrary Y)
        (P.aliceStep 0 p.1 (p.2, fun _ => false)))).2 0
    have hex_pair : ∃ p₁ ∈ fiber τ, ∃ p₂ ∈ fiber τ, p₁ ≠ p₂ ∧ bitOf p₁ = bitOf p₂ := by
      let f0 := (fiber τ).filter fun p => bitOf p = false
      let f1 := (fiber τ).filter fun p => bitOf p = true
      have hdisj : Disjoint f0 f1 := Finset.disjoint_left.mpr fun p h1 h2 => by
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [hb1] at hb2; cases hb2
      have hun : f0 ∪ f1 = fiber τ := by
        ext p; simp only [f0, f1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hbf : bitOf p = false
          · left; exact ⟨h, hbf⟩
          · right; exact ⟨h, Bool.eq_true_of_not_eq_false hbf⟩
      have hsum_f := Finset.card_union_of_disjoint hdisj
      rw [hun] at hsum_f
      by_cases h0 : 2 ≤ f0.card
      · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f0.card)
        exact ⟨p₁, (Finset.mem_filter.mp hp₁).1, p₂, (Finset.mem_filter.mp hp₂).1, hne,
          (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm⟩
      · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < f1.card)
        exact ⟨p₁, (Finset.mem_filter.mp hp₁).1, p₂, (Finset.mem_filter.mp hp₂).1, hne,
          (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hbit⟩ := hex_pair
    have hτ₁ : p₁.2 = τ := (Finset.mem_filter.mp hp₁).2
    have hτ₂ : p₂.2 = τ := (Finset.mem_filter.mp hp₂).2
    have htalk₁ : talk (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false)) = 1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have htalk₂ : talk (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false)) = 1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    have hx_ne : p₁.1 ≠ p₂.1 := fun hx => hne (Prod.ext hx (hτ₁.trans hτ₂.symm))
    have hconst_bob : ∀ y : Y,
        P.bobStep 1 y (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false)) =
          P.bobStep 1 (Classical.arbitrary Y) (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false)) ∧
        P.bobStep 1 y (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false)) =
          P.bobStep 1 (Classical.arbitrary Y) (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false)) := by
      intro y
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp htalk₁
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp htalk₂
      have m1y : P.bobStep 1 y (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false)) ∈ ({a₁} : Finset _) := by
        rw [← ha₁]; simp [reach]
      have m10 : P.bobStep 1 (Classical.arbitrary Y) (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false)) ∈
          ({a₁} : Finset _) := by rw [← ha₁]; simp [reach]
      have m2y : P.bobStep 1 y (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false)) ∈ ({a₂} : Finset _) := by
        rw [← ha₂]; simp [reach]
      have m20 : P.bobStep 1 (Classical.arbitrary Y) (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false)) ∈
          ({a₂} : Finset _) := by rw [← ha₂]; simp [reach]
      simp only [Finset.mem_singleton] at m1y m10 m2y m20
      exact ⟨m1y.trans m10.symm, m2y.trans m20.symm⟩
    have hf_eq : ∀ y : Y, f p₁.1 y = f p₂.1 y := fun y => by
      obtain ⟨hr₁, he₁⟩ := hP p₁.1 y p₁.2
      obtain ⟨hr₂, he₂⟩ := hP p₂.1 y p₂.2
      rw [CatProtocol.runRounds_three] at hr₁ hr₂
      have hst₁ : P.aliceStep 2 p₁.1 (P.bobStep 1 y (P.aliceStep 0 p₁.1 (p₁.2, fun _ => false))) =
          (τ, fun _ => bitOf p₁) :=
        Prod.ext (hr₁.trans hτ₁) (funext fun i => by fin_cases i; rw [(hconst_bob y).1]; rfl)
      have hst₂ : P.aliceStep 2 p₂.1 (P.bobStep 1 y (P.aliceStep 0 p₂.1 (p₂.2, fun _ => false))) =
          (τ, fun _ => bitOf p₂) :=
        Prod.ext (hr₂.trans hτ₂) (funext fun i => by fin_cases i; rw [(hconst_bob y).2]; rfl)
      have he₁' : P.bobOut y (τ, fun _ => bitOf p₁) = f p₁.1 y := by
        simpa [CatProtocol.eval, CatProtocol.runRounds_three, hst₁] using he₁
      have he₂' : P.bobOut y (τ, fun _ => bitOf p₂) = f p₂.1 y := by
        simpa [CatProtocol.eval, CatProtocol.runRounds_three, hst₂] using he₂
      rw [← he₁', ← he₂', hbit]
    exact hx_ne (hl p₁.1 p₂.1 hf_eq)
  have hbad_le_choice_x : ∀ x : X,
      (Finset.univ.filter fun τ : BitStr c => Q.IsBad f x τ).card ≤
      (Finset.univ.filter fun τ : BitStr c =>
        talk (P.aliceStep 0 x (τ, fun _ => false)) = 1).card := by
    intro x
    let B := Finset.univ.filter fun τ : BitStr c => Q.IsBad f x τ
    let C := Finset.univ.filter fun τ : BitStr c => talk (P.aliceStep 0 x (τ, fun _ => false)) = 1
    let M := Finset.univ.filter fun τ : BitStr c =>
      ¬ Q.IsBad f x τ ∧ talk (P.aliceStep 0 x (τ, fun _ => false)) ≠ 1
    have hBC : Disjoint B C := Finset.disjoint_left.mpr fun τ hB hC => by
      have := hbad_talk x τ (Finset.mem_filter.mp hB).2
      have := (Finset.mem_filter.mp hC).2
      omega
    have hBM : Disjoint B M := Finset.disjoint_left.mpr fun τ hB hM =>
      (Finset.mem_filter.mp hM).2.1 (Finset.mem_filter.mp hB).2
    have hCM : Disjoint C M := Finset.disjoint_left.mpr fun τ hC hM =>
      (Finset.mem_filter.mp hM).2.2 (Finset.mem_filter.mp hC).2
    have hun : B ∪ C ∪ M = Finset.univ := by ext τ; simp [B, C, M]; tauto
    have hcard : B.card + C.card + M.card = 2 ^ c := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBM, hCM⟩)
      have h2 := Finset.card_union_of_disjoint hBC
      rw [hun, Finset.card_univ, card_bitStr] at h1; omega
    have hM_ge2 : ∀ τ ∈ M, 2 ≤ talk (P.aliceStep 0 x (τ, fun _ => false)) := fun τ hM => by
      have h1 : 1 ≤ talk (P.aliceStep 0 x (τ, fun _ => false)) :=
        Finset.card_pos.mpr ⟨P.bobStep 1 (Classical.arbitrary Y) _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.arbitrary Y, rfl⟩⟩
      have hne := (Finset.mem_filter.mp hM).2.2
      omega
    have hsum_lb : 3 * B.card + C.card + 2 * M.card ≤ 2 ^ (c + 1) := by
      calc 3 * B.card + C.card + 2 * M.card
          = (∑ _τ ∈ B, 3) + (∑ _τ ∈ C, 1) + (∑ _τ ∈ M, 2) := by simp [smul_eq_mul, mul_comm]
        _ ≤ (∑ τ ∈ B, talk (P.aliceStep 0 x (τ, fun _ => false))) +
            (∑ τ ∈ C, talk (P.aliceStep 0 x (τ, fun _ => false))) +
            (∑ τ ∈ M, talk (P.aliceStep 0 x (τ, fun _ => false))) :=
              Nat.add_le_add (Nat.add_le_add
                (Finset.sum_le_sum fun τ hτ => hbad_talk x τ (Finset.mem_filter.mp hτ).2)
                (Finset.sum_le_sum fun τ hτ => (Finset.mem_filter.mp hτ).2.symm.le))
                (Finset.sum_le_sum hM_ge2)
        _ = ∑ τ ∈ B ∪ C ∪ M, talk (P.aliceStep 0 x (τ, fun _ => false)) := by
              rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBM, hCM⟩), Finset.sum_union hBC]
        _ = ∑ τ : BitStr c, talk (P.aliceStep 0 x (τ, fun _ => false)) := by rw [hun]
        _ ≤ 2 ^ (c + 1) := hsum_talk x
    rw [pow_succ, mul_comm (2 ^ c) 2] at hsum_lb
    change B.card ≤ C.card
    omega
  calc (Finset.univ.filter fun p : X × BitStr c => Q.IsBad f p.1 p.2).card
      = ∑ x : X, (Finset.univ.filter fun τ => Q.IsBad f x τ).card :=
        card_prod_filter_eq (fun x τ => Q.IsBad f x τ)
    _ ≤ ∑ x : X, (Finset.univ.filter fun τ =>
          talk (P.aliceStep 0 x (τ, fun _ => false)) = 1).card :=
        Finset.sum_le_sum fun x _ => hbad_le_choice_x x
    _ = Choiceless.card :=
        (card_prod_filter_eq (fun x τ => talk (P.aliceStep 0 x (τ, fun _ => false)) = 1)).symm
    _ ≤ 2 ^ (c + 1) := hchoiceless_le

/-! ## Section 3: Inline Simplicial-Compression Harper Vertex-Isoperimetry -/

/-- Hamming weight of a Boolean vector `x : BitStr r`. -/
def hammingWeight {r : ℕ} (x : BitStr r) : ℕ :=
  (Finset.univ.filter fun i : Fin r => x i = true).card

/-- Hamming distance between `x, y : BitStr r`. -/
def hammingDist {r : ℕ} (x y : BitStr r) : ℕ :=
  (Finset.univ.filter fun i : Fin r => x i ≠ y i).card

/-- Closed 1-ball around `S` in the `r`-cube. -/
def closedBall {r : ℕ} (S : Finset (BitStr r)) : Finset (BitStr r) :=
  Finset.univ.filter fun y => ∃ x ∈ S, hammingDist x y ≤ 1

/-- Open Hamming neighborhood `N(S)` of `S` in the `r`-cube (`hammingDist x y = 1`). -/
def openNeighbors {r : ℕ} (S : Finset (BitStr r)) : Finset (BitStr r) :=
  Finset.univ.filter fun y => ∃ x ∈ S, hammingDist x y = 1

/-- Exterior vertex boundary `N(S) \ S = closedBall S \ S`. -/
def extBoundary {r : ℕ} (S : Finset (BitStr r)) : Finset (BitStr r) :=
  closedBall S \ S

/-- Simplicial order `x <_{simp} y` on `BitStr r`: smaller Hamming weight first, breaking ties by
having `true` before `false` at the smallest differing coordinate. -/
def simpLT {r : ℕ} (x y : BitStr r) : Prop :=
  hammingWeight x < hammingWeight y ∨
    (hammingWeight x = hammingWeight y ∧
      ∃ j : Fin r, (∀ i < j, x i = y i) ∧ x j = true ∧ y j = false)

instance instDecidableSimpLT {r : ℕ} (x y : BitStr r) : Decidable (simpLT x y) := by
  unfold simpLT; infer_instance

/-- Hamming weight is at most `r`. -/
theorem hammingWeight_le {r : ℕ} (x : BitStr r) : hammingWeight x ≤ r :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)

/-- Hamming weight is `0` iff `x` is all-`false`. -/
theorem hammingWeight_eq_zero_iff {r : ℕ} (x : BitStr r) :
    hammingWeight x = 0 ↔ x = fun _ => false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- `hammingDist x y = 0 ↔ x = y`. -/
theorem hammingDist_eq_zero_iff {r : ℕ} (x y : BitStr r) :
    hammingDist x y = 0 ↔ x = y := by
  simp only [hammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- Symmetry of `hammingDist`. -/
theorem hammingDist_comm {r : ℕ} (x y : BitStr r) : hammingDist x y = hammingDist y x := by
  unfold hammingDist; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ne_comm

/-- Flipping coordinate `i` yields Hamming distance `1` whenever `x i ≠ b`. -/
theorem hammingDist_update_ne {r : ℕ} (x : BitStr r) (i : Fin r) (b : Bool) (h : x i ≠ b) :
    hammingDist x (Function.update x i b) = 1 := by
  have hfilt : (Finset.univ.filter fun j : Fin r => x j ≠ Function.update x i b j) = {i} := by
    ext j; by_cases hj : j = i <;> simp [hj, h]
  rw [hammingDist, hfilt, Finset.card_singleton]

private theorem hammingDist_one_elim {r : ℕ} {x y : BitStr r} (h : hammingDist x y = 1) :
    ∃ i : Fin r, x i ≠ y i ∧ ∀ t : Fin r, t ≠ i → x t = y t := by
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h
  refine ⟨i, ?_, fun t ht => ?_⟩
  · have : i ∈ Finset.univ.filter (fun t : Fin r => x t ≠ y t) := by rw [hi_eq]; simp
    exact (Finset.mem_filter.mp this).2
  · by_contra hne
    have : t ∈ Finset.univ.filter (fun u : Fin r => x u ≠ y u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hi_eq, Finset.mem_singleton] at this
    exact ht this

/-- Flipping `true` to `false` at `i` decreases Hamming weight by `1`. -/
theorem hammingWeight_update_false {r : ℕ} (x : BitStr r) (i : Fin r) (h : x i = true) :
    hammingWeight (Function.update x i false) + 1 = hammingWeight x := by
  have hsub : Finset.univ.filter (fun j : Fin r => Function.update x i false j = true) =
      (Finset.univ.filter fun j : Fin r => x j = true) \ {i} := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have himem : i ∈ Finset.univ.filter (fun j : Fin r => x j = true) := by simp [h]
  rw [hammingWeight, hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr himem),
    Finset.card_singleton]
  have hpos : 0 < (Finset.univ.filter fun j : Fin r => x j = true).card :=
    Finset.card_pos.mpr ⟨i, himem⟩
  unfold hammingWeight; omega

/-- Flipping `false` to `true` at `i` increases Hamming weight by `1`. -/
theorem hammingWeight_update_true {r : ℕ} (x : BitStr r) (i : Fin r) (h : x i = false) :
    hammingWeight (Function.update x i true) = hammingWeight x + 1 := by
  have hsub : Finset.univ.filter (fun j : Fin r => Function.update x i true j = true) =
      insert i (Finset.univ.filter fun j : Fin r => x j = true) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hinot : i ∉ Finset.univ.filter (fun j : Fin r => x j = true) := by simp [h]
  rw [hammingWeight, hsub, Finset.card_insert_of_notMem hinot]; rfl

private theorem hammingDist_one_wt_diff {r : ℕ} {x y : BitStr r} (h : hammingDist x y = 1)
    (hwt : hammingWeight x ≤ hammingWeight y) :
    ∃ i : Fin r, x i = false ∧ y i = true ∧ (∀ t, t ≠ i → x t = y t) ∧
      hammingWeight y = hammingWeight x + 1 := by
  obtain ⟨i, hne, hagr⟩ := hammingDist_one_elim h
  cases hxi : x i <;> cases hyi : y i
  · exact absurd (hxi.trans hyi.symm) hne
  · have hyu : y = Function.update x i true := by
      funext t; by_cases ht : t = i
      · subst ht; simp [hyi]
      · simp [Function.update_of_ne ht, (hagr t ht).symm]
    exact ⟨i, hxi, hyi, hagr, by rw [hyu]; exact hammingWeight_update_true x i hxi⟩
  · have hyu : y = Function.update x i false := by
      funext t; by_cases ht : t = i
      · subst ht; simp [hyi]
      · simp [Function.update_of_ne ht, (hagr t ht).symm]
    have := hammingWeight_update_false x i hxi
    rw [← hyu] at this; omega
  · exact absurd (hxi.trans hyi.symm) hne

/-- `simpLT` is irreflexive. -/
theorem simpLT_irrefl {r : ℕ} (x : BitStr r) : ¬ simpLT x x := by
  rintro (h | ⟨_, j, _, ht, hf⟩)
  · exact Nat.lt_irrefl _ h
  · rw [ht] at hf; cases hf

/-- `simpLT` is transitive. -/
theorem simpLT_trans {r : ℕ} {x y z : BitStr r} (hxy : simpLT x y) (hyz : simpLT y z) :
    simpLT x z := by
  rcases hxy with hwx | ⟨hwxy, j₁, hj₁, hx₁, hy₁⟩
  · rcases hyz with hwy | ⟨hwyz, _⟩
    · exact Or.inl (lt_trans hwx hwy)
    · exact Or.inl (hwyz ▸ hwx)
  · rcases hyz with hwy | ⟨hwyz, j₂, hj₂, hy₂, hz₂⟩
    · exact Or.inl (hwxy.symm ▸ hwy)
    · right
      refine ⟨hwxy.trans hwyz, min j₁ j₂, fun i hi =>
        (hj₁ i (lt_of_lt_of_le hi (min_le_left _ _))).trans
          (hj₂ i (lt_of_lt_of_le hi (min_le_right _ _))), ?_, ?_⟩
      · rcases le_total j₁ j₂ with hle | hle
        · rw [min_eq_left hle]; exact hx₁
        · rw [min_eq_right hle]
          by_cases heq : j₂ = j₁
          · rw [heq]; exact hx₁
          · rw [hj₁ j₂ (lt_of_le_of_ne hle heq)]; exact hy₂
      · rcases le_total j₁ j₂ with hle | hle
        · rw [min_eq_left hle]
          by_cases heq : j₁ = j₂
          · rw [heq]; exact hz₂
          · rw [← hj₂ j₁ (lt_of_le_of_ne hle heq)]; exact hy₁
        · rw [min_eq_right hle]; exact hz₂

/-- `simpLT` satisfies trichotomy. -/
theorem simpLT_trichotomy {r : ℕ} (x y : BitStr r) : simpLT x y ∨ x = y ∨ simpLT y x := by
  rcases lt_trichotomy (hammingWeight x) (hammingWeight y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · have hex : ∃ j : Fin r, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      let S := Finset.univ.filter fun j : Fin r => x j ≠ y j
      have hSne : S.Nonempty := ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
      let j := S.min' hSne
      have hj_ne : x j ≠ y j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hagree : ∀ i < j, x i = y i := fun i hi => by
        by_contra hne
        exact Nat.not_lt.mpr (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hi
      cases hxj : x j <;> cases hyj : y j
      · exact absurd (hxj.trans hyj.symm) hj_ne
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, j, fun i hi => (hagree i hi).symm, hyj, hxj⟩))
      · exact Or.inl (Or.inr ⟨heq, j, hagree, hxj, hyj⟩)
      · exact absurd (hxj.trans hyj.symm) hj_ne
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Simplicial rank of `x : BitStr r`: number of elements strictly before `x` in `simpLT`. -/
def simpRank {r : ℕ} (x : BitStr r) : ℕ :=
  (Finset.univ.filter fun u : BitStr r => simpLT u x).card

/-- `simpLT x y` implies `simpRank x < simpRank y`. -/
theorem simpRank_lt_of_simpLT {r : ℕ} {x y : BitStr r} (h : simpLT x y) :
    simpRank x < simpRank y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpLT_trans (Finset.mem_filter.mp hu).2 h⟩)
    |>.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp [simpLT_irrefl]⟩)

/-- `simpRank` is injective. -/
theorem simpRank_injective {r : ℕ} : Function.Injective (@simpRank r) := by
  intro x y heq
  rcases simpLT_trichotomy x y with h | rfl | h
  · exact absurd heq (Nat.ne_of_lt (simpRank_lt_of_simpLT h))
  · rfl
  · exact absurd heq.symm (Nat.ne_of_lt (simpRank_lt_of_simpLT h))

/-- Initial segment of size `min k (2^r)` in the simplicial order on `BitStr r`. -/
def initSeg (r k : ℕ) : Finset (BitStr r) :=
  Finset.univ.filter fun x => simpRank x < k

/-- Exact cardinality of `initSeg r k`: `min k (2^r)`. -/
theorem card_initSeg (r k : ℕ) : (initSeg r k).card = min k (2 ^ r) := by
  have hlt2 : ∀ y : BitStr r, simpRank y < 2 ^ r := fun y => by
    calc simpRank y < (Finset.univ : Finset (BitStr r)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
            |>.mpr ⟨y, Finset.mem_univ y, by simp [simpLT_irrefl]⟩)
      _ = 2 ^ r := card_bitStr r
  have hsurj : Finset.univ.image (@simpRank r) = Finset.range (2 ^ r) := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_range.mpr (hlt2 y)
    · rw [Finset.card_range, Finset.card_image_of_injective _ simpRank_injective,
        Finset.card_univ, card_bitStr]
  have himage : (initSeg r k).map ⟨simpRank, simpRank_injective⟩ = Finset.range (min k (2 ^ r)) := by
    ext n
    simp only [initSeg, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, hlt2 x⟩
    · rintro ⟨hnk, hn2⟩
      have hnmem : n ∈ Finset.univ.image (@simpRank r) := hsurj ▸ Finset.mem_range.mpr hn2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hnmem
      exact ⟨x, hnk, rfl⟩
  rw [← Finset.card_map ⟨simpRank, simpRank_injective⟩, himage, Finset.card_range]

/-- Predicate characterizing initial segments of `simpLT`. -/
def IsInitSeg {r : ℕ} (I : Finset (BitStr r)) : Prop :=
  ∀ x y : BitStr r, y ∈ I → simpLT x y → x ∈ I

/-- `initSeg r k` is an initial segment. -/
theorem isInitSeg_initSeg (r k : ℕ) : IsInitSeg (initSeg r k) := fun x y hy hlt => by
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact lt_trans (simpRank_lt_of_simpLT hlt) hy

/-- Any initial segment equals `initSeg r I.card`. -/
theorem eq_initSeg_of_isInitSeg {r : ℕ} {I : Finset (BitStr r)} (hI : IsInitSeg I) :
    I = initSeg r I.card := by
  have hsub : I ⊆ initSeg r I.card := fun y hy => by
    dsimp only [initSeg]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    unfold simpRank
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (fun u hu => hI u y hy (Finset.mem_filter.mp hu).2) |>.mpr
      ⟨y, hy, by simp [simpLT_irrefl]⟩)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [card_initSeg, min_eq_left ((Finset.card_le_univ I).trans_eq (card_bitStr r))]

/-- **Key Lemma:** The closed 1-ball around an initial segment of `simpLT` is again an initial
segment of `simpLT`. -/
theorem isInitSeg_closedBall {r : ℕ} {I : Finset (BitStr r)} (hI : IsInitSeg I) :
    IsInitSeg (closedBall I) := by
  intro z y hy hzy
  simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨x, hxI, hdist⟩ := hy
  by_cases hyI : y ∈ I
  · exact ⟨z, hI z y hyI hzy, (hammingDist_eq_zero_iff z z).mpr rfl ▸ Nat.zero_le _⟩
  have hne : x ≠ y := fun h => hyI (h ▸ hxI)
  have hd1 : hammingDist x y = 1 := by
    have hpos : 0 < hammingDist x y := by
      by_contra h0
      have hz : hammingDist x y = 0 := by omega
      exact hne ((hammingDist_eq_zero_iff x y).mp hz)
    omega
  have hxy : simpLT x y := by
    rcases simpLT_trichotomy x y with h | h | h
    · exact h
    · exact absurd h hne
    · exact absurd (hI y x hxI h) hyI
  have hwt_xy : hammingWeight x ≤ hammingWeight y := by rcases hxy with h | ⟨h, _⟩ <;> omega
  obtain ⟨i, hxi, hyi, hagr, hwt_yx⟩ := hammingDist_one_wt_diff hd1 hwt_xy
  have hwt_zy : hammingWeight z ≤ hammingWeight y := by rcases hzy with h | ⟨h, _⟩ <;> omega
  rcases Nat.eq_or_lt_of_le hwt_zy with hw_eq | hw_lt
  · rcases hzy with hlt | ⟨_, j, hj_agree, hzj, hyj⟩
    · exact absurd hw_eq (ne_of_lt hlt)
    have hji : j ≠ i := fun h => by subst h; rw [hyj] at hyi; cases hyi
    rcases lt_or_gt_of_ne hji.symm with hij | hij
    · have hzi : z i = true := by rw [hj_agree i hij]; exact hyi
      let z' := Function.update z i false
      have hz'x : simpLT z' x := by
        have hwt_z' : hammingWeight z' = hammingWeight x := by
          have huf := hammingWeight_update_false z i hzi
          change hammingWeight z' + 1 = hammingWeight z at huf
          omega
        refine Or.inr ⟨hwt_z', j, fun t ht => ?_, ?_, ?_⟩
        · by_cases hti : t = i
          · subst hti; simp [z', hxi]
          · simp only [z', Function.update_of_ne hti]; exact (hj_agree t ht).trans (hagr t hti).symm
        · simp [z', Function.update_of_ne hji, hzj]
        · rw [hagr j hji]; exact hyj
      exact ⟨z', hI z' x hxI hz'x,
        by rw [hammingDist_comm]; exact (hammingDist_update_ne z i false (by simp [hzi])).le⟩
    · by_cases hex_m : ∃ m : Fin r, j < m ∧ z m = true
      · obtain ⟨m, hjm, hzm⟩ := hex_m
        let z' := Function.update z m false
        have hz'x : simpLT z' x := by
          have hwt_z' : hammingWeight z' = hammingWeight x := by
            have huf := hammingWeight_update_false z m hzm
            change hammingWeight z' + 1 = hammingWeight z at huf
            omega
          refine Or.inr ⟨hwt_z', j, fun t ht => ?_, ?_, ?_⟩
          · have htm : t ≠ m := Fin.ne_of_lt (lt_trans ht hjm)
            have hti : t ≠ i := Fin.ne_of_lt (lt_trans ht hij)
            simp only [z', Function.update_of_ne htm]; exact (hj_agree t ht).trans (hagr t hti).symm
          · simp [z', Function.update_of_ne (Fin.ne_of_lt hjm), hzj]
          · rw [hagr j (Fin.ne_of_lt hij)]; exact hyj
        exact ⟨z', hI z' x hxI hz'x,
          by rw [hammingDist_comm]; exact (hammingDist_update_ne z m false (by simp [hzm])).le⟩
      · push Not at hex_m
        have hz_zero_above : ∀ t : Fin r, j < t → z t = false :=
          fun t ht => Bool.eq_false_iff.mpr (hex_m t ht)
        have hpart_wt : ∀ w : BitStr r, hammingWeight w =
            (Finset.univ.filter fun t : Fin r => t < j ∧ w t = true).card +
            (if w j = true then 1 else 0) +
            (Finset.univ.filter fun t : Fin r => j < t ∧ w t = true).card := fun w => by
          let A := Finset.univ.filter fun t : Fin r => t < j ∧ w t = true
          let B := Finset.univ.filter fun t : Fin r => t = j ∧ w t = true
          let C := Finset.univ.filter fun t : Fin r => j < t ∧ w t = true
          have hAB : Disjoint A B := Finset.disjoint_left.mpr fun t h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
          have hAC : Disjoint A C := Finset.disjoint_left.mpr fun t h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
          have hBC : Disjoint B C := Finset.disjoint_left.mpr fun t h1 h2 => by
            have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
          have hun : A ∪ B ∪ C = Finset.univ.filter fun t : Fin r => w t = true := by
            ext t; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
            · intro h; rcases lt_trichotomy t j with hlt | heq | hgt
              · exact Or.inl (Or.inl ⟨hlt, h⟩)
              · exact Or.inl (Or.inr ⟨heq, h⟩)
              · exact Or.inr ⟨hgt, h⟩
          have hBcard : B.card = if w j = true then 1 else 0 := by
            by_cases hwj : w j = true
            · have : B = {j} := by
                ext t; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hwj⟩⟩
              rw [this, Finset.card_singleton]; simp [hwj]
            · have : B = ∅ := by
                ext t; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                rintro ⟨rfl, hwt⟩; exact hwj hwt
              rw [this, Finset.card_empty]; simp [hwj]
          unfold hammingWeight
          rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
            Finset.card_union_of_disjoint hAB, hBcard]
        have hz_lt_count : (Finset.univ.filter fun t : Fin r => t < j ∧ z t = true).card =
            (Finset.univ.filter fun t : Fin r => t < j ∧ y t = true).card := by
          congr 1; ext t; constructor
          · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact ⟨h.1, (hj_agree t h.1) ▸ h.2⟩
          · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact ⟨h.1, (hj_agree t h.1).symm ▸ h.2⟩
        have hz_above_card : (Finset.univ.filter fun t : Fin r => j < t ∧ z t = true).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ⟨ht, hzt⟩ => by
            rw [hz_zero_above t ht] at hzt; cases hzt)
        have hy_above_card : (Finset.univ.filter fun t : Fin r => j < t ∧ y t = true).card = 1 := by
          have hz_eq := hpart_wt z; have hy_eq := hpart_wt y
          rw [hz_lt_count, hz_above_card, hzj] at hz_eq
          rw [hyj] at hy_eq
          simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hz_eq hy_eq; omega
        have hy_above_eq : Finset.univ.filter (fun t : Fin r => j < t ∧ y t = true) = {i} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hyi⟩, fun t ht => by
              by_contra hti
              have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ht,
                Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hyi⟩)⟩)
              rw [Finset.card_insert_of_notMem (by simp [hti]), Finset.card_singleton,
                hy_above_card] at hc; omega⟩
        have hz_eq_upd : z = Function.update x j true := by
          funext t; rcases lt_trichotomy t j with hlt | rfl | hgt
          · rw [Function.update_of_ne (Fin.ne_of_lt hlt), hj_agree t hlt,
              hagr t (Fin.ne_of_lt (lt_trans hlt hij))]
          · simp [hzj]
          · rw [Function.update_of_ne (Fin.ne_of_gt hgt), hz_zero_above t hgt]; symm
            by_cases hti : t = i
            · subst hti; exact hxi
            · rw [hagr t hti]
              by_contra hyt
              have hmem : t ∈ Finset.univ.filter (fun u : Fin r => j < u ∧ y u = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Bool.eq_true_of_not_eq_false hyt⟩
              rw [hy_above_eq, Finset.mem_singleton] at hmem; exact hti hmem
        refine ⟨x, hxI, ?_⟩
        rw [hz_eq_upd]
        exact (hammingDist_update_ne x j true (by rw [hagr j (Fin.ne_of_lt hij), hyj]; simp)).le
  · by_cases hwz0 : hammingWeight z = 0
    · have hz0 : z = fun _ => false := (hammingWeight_eq_zero_iff z).mp hwz0
      by_cases hwx0 : hammingWeight x = 0
      · exact ⟨x, hxI, by rw [(hammingWeight_eq_zero_iff x).mp hwx0, hz0,
          (hammingDist_eq_zero_iff _ _).mpr rfl]; exact Nat.zero_le _⟩
      · exact ⟨z, hI z x hxI (Or.inl (by omega)),
          (hammingDist_eq_zero_iff z z).mpr rfl ▸ Nat.zero_le _⟩
    · obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hwz0)
      have hzm : z m = true := (Finset.mem_filter.mp hm).2
      let z' := Function.update z m false
      have hwt_z' : hammingWeight z' < hammingWeight x := by
        have huf := hammingWeight_update_false z m hzm
        change hammingWeight z' + 1 = hammingWeight z at huf
        omega
      exact ⟨z', hI z' x hxI (Or.inl hwt_z'),
        by rw [hammingDist_comm]; exact (hammingDist_update_ne z m false (by simp [hzm])).le⟩

private abbrev insBit {r : ℕ} (i : Fin (r + 1)) (b : Bool) (u : BitStr r) : BitStr (r + 1) :=
  Fin.insertNth (α := fun _ => Bool) i b u

private theorem insertNth_removeNth_eq {r : ℕ} (i : Fin (r + 1)) (x : BitStr (r + 1)) :
    insBit i (x i) (i.removeNth x) = x := by
  funext t; by_cases ht : t = i
  · subst ht; simp [insBit]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht; simp [insBit, Fin.removeNth_apply]

private theorem simpLT_insertNth {r : ℕ} (i : Fin (r + 1)) (b : Bool) {u v : BitStr r}
    (h : simpLT u v) : simpLT (insBit i b u) (insBit i b v) := by
  have hwt_ins : ∀ w : BitStr r,
      hammingWeight (insBit i b w) = hammingWeight w + if b = true then 1 else 0 := fun w => by
    have hpart : (Finset.univ.filter fun t : Fin (r + 1) => insBit i b w t = true) =
        ((Finset.univ.filter fun k : Fin r => w k = true).map
          ⟨i.succAbove, i.succAbove_right_injective⟩) ∪
          (if b = true then {i} else ∅) := by
      ext t; by_cases ht : t = i
      · rw [ht]; simp only [insBit, Fin.insertNth_apply_same, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hb; right; simp [hb]
        · rintro (⟨k, _, hk⟩ | hbi)
          · exact absurd hk (Fin.succAbove_ne i k)
          · by_cases hb : b = true <;> simp_all
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht
        simp only [insBit, Fin.insertNth_apply_succAbove, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        by_cases hb : b = true <;> simp [hb, Fin.succAbove_ne i k]
    have hdisj : Disjoint ((Finset.univ.filter fun k : Fin r => w k = true).map
        ⟨i.succAbove, i.succAbove_right_injective⟩) (if b = true then ({i} : Finset _) else ∅) :=
      Finset.disjoint_left.mpr fun t hm₁ hm₂ => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hm₁
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte, Finset.mem_singleton] at hm₂; exact Fin.succAbove_ne i k hm₂
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm₂; simp at hm₂
    unfold hammingWeight
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hb : b = true <;> simp [hb]
  rcases h with hlt | ⟨heq, j, hj, huj, hvj⟩
  · left; rw [hwt_ins, hwt_ins]; omega
  · right; refine ⟨by rw [hwt_ins, hwt_ins, heq], i.succAbove j, fun t ht => ?_,
      by simp [insBit, huj], by simp [insBit, hvj]⟩
    by_cases hti : t = i
    · rw [hti]; simp [insBit]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hti
      simp only [insBit, Fin.insertNth_apply_succAbove]
      exact hj k ((Fin.succAbove_lt_succAbove_iff (p := i)).mp ht)

/-- **Harper's Vertex-Isoperimetric Theorem (Inline Simplicial Compression):**
For every `r : ℕ` and every subset `S ⊆ BitStr r`, the closed 1-ball around `S` is at least as
large as the closed 1-ball around the simplicial initial segment `initSeg r S.card`. -/
theorem harper_vertex_isoperimetry :
    ∀ (r : ℕ) (S : Finset (BitStr r)),
      (closedBall (initSeg r S.card)).card ≤ (closedBall S).card := by
  intro r; induction r with
  | zero =>
      intro S
      have hc : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (card_bitStr 0)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        rw [h0, hS0]
        simp [initSeg, closedBall]
      · rw [h1, Finset.eq_univ_of_card S (by simp [h1]),
          Finset.eq_univ_of_card (initSeg 0 1) (by rw [card_initSeg]; simp)]
  | succ r ih =>
      intro S
      let slice (i : Fin (r + 1)) (b : Bool) (T : Finset (BitStr (r + 1))) : Finset (BitStr r) :=
        (T.filter fun x => x i = b).image (Fin.removeNth i)
      let unslice (i : Fin (r + 1)) (b : Bool) (U : Finset (BitStr r)) :
          Finset (BitStr (r + 1)) :=
        U.image (insBit i b)
      have hunslice_inj : ∀ (i : Fin (r + 1)) (b : Bool),
          Function.Injective (insBit i b) :=
        fun i b u v h => funext fun k => by simpa [insBit] using congrFun h (i.succAbove k)
      have hunslice_card : ∀ i b U, (unslice i b U).card = U.card :=
        fun i b U => Finset.card_image_of_injective U (hunslice_inj i b)
      have hslice_mem : ∀ i b T u, u ∈ slice i b T ↔ insBit i b u ∈ T := fun i b T u => by
        simp only [slice, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hxT, hxi⟩, rfl⟩
          have h' := insertNth_removeNth_eq i x; rw [hxi] at h'; rwa [h']
        · intro hxT; refine ⟨insBit i b u, ⟨hxT, by simp [insBit]⟩,
            funext fun k => by simp [insBit, Fin.removeNth_apply]⟩
      have hT_split : ∀ i T, T = unslice i false (slice i false T) ∪ unslice i true (slice i true T) := by
        intro i T; ext x; simp only [Finset.mem_union, unslice, Finset.mem_image]
        constructor
        · intro hx; cases hxi : x i
          · left; exact ⟨i.removeNth x, (hslice_mem i false T _).mpr
              (by have h' := insertNth_removeNth_eq i x; rw [hxi] at h'; rwa [h']),
              by have h' := insertNth_removeNth_eq i x; rw [hxi] at h'; exact h'⟩
          · right; exact ⟨i.removeNth x, (hslice_mem i true T _).mpr
              (by have h' := insertNth_removeNth_eq i x; rw [hxi] at h'; rwa [h']),
              by have h' := insertNth_removeNth_eq i x; rw [hxi] at h'; exact h'⟩
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · exact (hslice_mem i false T u).mp hu
          · exact (hslice_mem i true T u).mp hu
      have hunslice_disj : ∀ i U₀ U₁, Disjoint (unslice i false U₀) (unslice i true U₁) := by
        intro i U₀ U₁; refine Finset.disjoint_left.mpr fun x h0 h1 => ?_
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h0
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h1
        have hxi0 := congrFun hu i; have hxi1 := congrFun hv i
        simp only [insBit, Fin.insertNth_apply_same] at hxi0 hxi1
        rw [← hxi0] at hxi1; cases hxi1
      have hT_card : ∀ i T, T.card = (slice i false T).card + (slice i true T).card := fun i T => by
        conv_lhs => rw [hT_split i T]
        rw [Finset.card_union_of_disjoint (hunslice_disj i _ _), hunslice_card, hunslice_card]
      have hdist_same : ∀ (i : Fin (r + 1)) (b : Bool) (u v : BitStr r),
          hammingDist (insBit i b u) (insBit i b v) = hammingDist u v := fun i b u v => by
        unfold hammingDist
        have hmap : (Finset.univ.filter fun t : Fin (r + 1) =>
            insBit i b u t ≠ insBit i b v t) =
            (Finset.univ.filter fun k : Fin r => u k ≠ v k).map
              ⟨i.succAbove, i.succAbove_right_injective⟩ := by
          ext t; by_cases ht : t = i
          · rw [ht]; simp [insBit]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht; simp [insBit]
        rw [hmap, Finset.card_map]
      have hdist_opp : ∀ (i : Fin (r + 1)) (b : Bool) (u v : BitStr r),
          hammingDist (insBit i b u) (insBit i (!b) v) = hammingDist u v + 1 := fun i b u v => by
        unfold hammingDist
        have hpart : (Finset.univ.filter fun t : Fin (r + 1) =>
            insBit i b u t ≠ insBit i (!b) v t) =
            insert i ((Finset.univ.filter fun k : Fin r => u k ≠ v k).map
              ⟨i.succAbove, i.succAbove_right_injective⟩) := by
          ext t; by_cases ht : t = i
          · rw [ht]; simp [insBit]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht; simp [insBit, Fin.succAbove_ne i k]
        rw [hpart, Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne i]), Finset.card_map]
      have hball_slice : ∀ i b T,
          slice i b (closedBall T) = closedBall (slice i b T) ∪ slice i (!b) T := fun i b T => by
        ext v; rw [hslice_mem, Finset.mem_union, hslice_mem]
        simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hxT, hdist⟩
          by_cases hxb : x i = b
          · have hxe := insertNth_removeNth_eq i x; rw [hxb] at hxe
            left; refine ⟨i.removeNth x, (hslice_mem i b T _).mpr (by rwa [hxe]), ?_⟩
            rw [← hdist_same i b, hxe]; exact hdist
          · have hx_opp : x i = !b := by cases h1 : x i <;> cases b <;> simp_all
            have hxe := insertNth_removeNth_eq i x; rw [hx_opp] at hxe
            have hdist' : hammingDist (i.removeNth x) v + 1 ≤ 1 := by
              have h1 := hdist_opp i (!b) (i.removeNth x) v
              rw [Bool.not_not, hxe] at h1; omega
            have hv_eq : i.removeNth x = v := (hammingDist_eq_zero_iff _ _).mp (by omega)
            right; rw [← hv_eq]; rwa [hxe]
        · rintro (⟨u, hu, hdist⟩ | hv_opp)
          · exact ⟨insBit i b u, (hslice_mem i b T u).mp hu, by rwa [hdist_same]⟩
          · exact ⟨insBit i (!b) v, hv_opp, by
              have hd1 := hdist_opp i (!b) v v
              rw [Bool.not_not, (hammingDist_eq_zero_iff v v).mpr rfl] at hd1
              exact hd1.le⟩
      let compress (i : Fin (r + 1)) (T : Finset (BitStr (r + 1))) : Finset (BitStr (r + 1)) :=
        unslice i false (initSeg r (slice i false T).card) ∪
        unslice i true (initSeg r (slice i true T).card)
      have hcomp_card : ∀ i T, (compress i T).card = T.card := fun i T => by
        rw [Finset.card_union_of_disjoint (hunslice_disj i _ _), hunslice_card, hunslice_card,
          card_initSeg, card_initSeg, min_eq_left (Finset.card_le_univ _ |>.trans_eq (card_bitStr r)),
          min_eq_left (Finset.card_le_univ _ |>.trans_eq (card_bitStr r)), ← hT_card i T]
      have hcomp_slices : ∀ i T b, slice i b (compress i T) = initSeg r (slice i b T).card := by
        intro i T b; ext u; rw [hslice_mem]
        simp only [compress, Finset.mem_union, unslice, Finset.mem_image]
        constructor
        · rintro (⟨v, hv, heq⟩ | ⟨v, hv, heq⟩) <;>
            · have hbi := congrFun heq i; simp only [insBit, Fin.insertNth_apply_same] at hbi
              subst hbi; rwa [← hunslice_inj i _ heq]
        · intro hu; cases b <;> [left; right] <;> exact ⟨u, hu, rfl⟩
      have hcomp_ball : ∀ i T, (closedBall (compress i T)).card ≤ (closedBall T).card := by
        intro i T
        let I₀ := initSeg r (slice i false T).card
        let I₁ := initSeg r (slice i true T).card
        have htot_union : ∀ A B : Finset (BitStr r), IsInitSeg A → IsInitSeg B →
            (A ∪ B).card = max A.card B.card := fun A B hA hB => by
          conv_lhs => rw [eq_initSeg_of_isInitSeg hA, eq_initSeg_of_isInitSeg hB]
          rcases le_total A.card B.card with hle | hle
          · have hsub : initSeg r A.card ⊆ initSeg r B.card := fun x hx => by
              simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
            rw [Finset.union_eq_right.mpr hsub, max_eq_right hle, card_initSeg,
              min_eq_left (Finset.card_le_univ B |>.trans_eq (card_bitStr r))]
          · have hsub : initSeg r B.card ⊆ initSeg r A.card := fun x hx => by
              simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
            rw [Finset.union_eq_left.mpr hsub, max_eq_left hle, card_initSeg,
              min_eq_left (Finset.card_le_univ A |>.trans_eq (card_bitStr r))]
        have h0_le : (slice i false (closedBall (compress i T))).card ≤
            (slice i false (closedBall T)).card := by
          rw [hball_slice i false (compress i T), hball_slice i false T, Bool.not_false,
            hcomp_slices i T false, hcomp_slices i T true,
            htot_union (closedBall I₀) I₁ (isInitSeg_closedBall (isInitSeg_initSeg r _))
              (isInitSeg_initSeg r _)]
          exact max_le (le_trans (ih _) (Finset.card_le_card Finset.subset_union_left))
            (le_trans (by rw [card_initSeg]; exact min_le_left _ _)
              (Finset.card_le_card Finset.subset_union_right))
        have h1_le : (slice i true (closedBall (compress i T))).card ≤
            (slice i true (closedBall T)).card := by
          rw [hball_slice i true (compress i T), hball_slice i true T, Bool.not_true,
            hcomp_slices i T true, hcomp_slices i T false,
            htot_union (closedBall I₁) I₀ (isInitSeg_closedBall (isInitSeg_initSeg r _))
              (isInitSeg_initSeg r _)]
          exact max_le (le_trans (ih _) (Finset.card_le_card Finset.subset_union_left))
            (le_trans (by rw [card_initSeg]; exact min_le_left _ _)
              (Finset.card_le_card Finset.subset_union_right))
        rw [hT_card i (closedBall (compress i T)), hT_card i (closedBall T)]
        exact Nat.add_le_add h0_le h1_le
      let pot (T : Finset (BitStr (r + 1))) : ℕ := ∑ x ∈ T, simpRank x
      have hpot_init : ∀ i b (U : Finset (BitStr r)), U ≠ initSeg r U.card →
          (unslice i b (initSeg r U.card)).sum simpRank < (unslice i b U).sum simpRank := by
        intro i b U hne
        let I := initSeg r U.card
        have hcard_eq : I.card = U.card := by
          rw [card_initSeg, min_eq_left (Finset.card_le_univ U |>.trans_eq (card_bitStr r))]
        have hIU : (I \ U).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hne (Finset.eq_of_subset_of_card_le hem hcard_eq.symm.le).symm
        have hUI : (U \ I).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hne (Finset.eq_of_subset_of_card_le hem hcard_eq.le)
        have hcard_diff : (I \ U).card = (U \ I).card := by
          have := Finset.card_sdiff_add_card_inter I U
          have := Finset.card_sdiff_add_card_inter U I
          rw [Finset.inter_comm] at this; omega
        let M_max := (I \ U).sup' hIU fun a => simpRank (insBit i b a)
        let m_min := (U \ I).inf' hUI fun c => simpRank (insBit i b c)
        obtain ⟨a₀, ha₀, hMa⟩ := Finset.exists_mem_eq_sup' hIU (fun a => simpRank (insBit i b a))
        obtain ⟨c₀, hc₀, hmc⟩ := Finset.exists_mem_eq_inf' hUI (fun c => simpRank (insBit i b c))
        have hM_lt_m : M_max < m_min := by
          dsimp only [M_max, m_min]
          rw [hMa, hmc]
          refine simpRank_lt_of_simpLT (simpLT_insertNth i b ?_)
          have haI := (Finset.mem_sdiff.mp ha₀).1
          have hcI := (Finset.mem_sdiff.mp hc₀).2
          simp only [I, initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at haI hcI
          rcases simpLT_trichotomy a₀ c₀ with h | rfl | h
          · exact h
          · exact absurd haI hcI
          · exact absurd (lt_trans (simpRank_lt_of_simpLT h) haI) hcI
        have hsum_IU : (I \ U).sum (fun a => simpRank (insBit i b a)) <
            (U \ I).sum (fun c => simpRank (insBit i b c)) := by
          calc (I \ U).sum (fun a => simpRank (insBit i b a))
              ≤ (I \ U).card * M_max := by
                calc _ ≤ ∑ _a ∈ I \ U, M_max := Finset.sum_le_sum fun a ha =>
                      Finset.le_sup' (fun x => simpRank (insBit i b x)) ha
                  _ = _ := by simp [smul_eq_mul]
            _ < (U \ I).card * m_min := by
                rw [hcard_diff]; exact Nat.mul_lt_mul_of_pos_left hM_lt_m (Finset.card_pos.mpr hUI)
            _ ≤ (U \ I).sum (fun c => simpRank (insBit i b c)) := by
                calc _ = ∑ _c ∈ U \ I, m_min := by simp [smul_eq_mul]
                  _ ≤ _ := Finset.sum_le_sum fun c hc =>
                      Finset.inf'_le (fun x => simpRank (insBit i b x)) hc
        have hsplit : ∀ A : Finset (BitStr r),
            (unslice i b A).sum simpRank = A.sum fun a => simpRank (insBit i b a) :=
          fun A => Finset.sum_image fun x _ y _ h => hunslice_inj i b h
        have hpart1 : (I \ U) ∪ (I ∩ U) = I := Finset.sdiff_union_inter I U
        have hpart2 : (U \ I) ∪ (U ∩ I) = U := Finset.sdiff_union_inter U I
        have hs1 : I.sum (fun a => simpRank (insBit i b a)) =
            (I \ U).sum (fun a => simpRank (insBit i b a)) +
              (I ∩ U).sum (fun a => simpRank (insBit i b a)) := by
          conv_lhs => rw [← hpart1]
          exact Finset.sum_union (Finset.disjoint_sdiff_inter (s := I) (t := U))
        have hs2 : U.sum (fun a => simpRank (insBit i b a)) =
            (U \ I).sum (fun a => simpRank (insBit i b a)) +
              (U ∩ I).sum (fun a => simpRank (insBit i b a)) := by
          conv_lhs => rw [← hpart2]
          exact Finset.sum_union (Finset.disjoint_sdiff_inter (s := U) (t := I))
        rw [hsplit I, hsplit U, hs1, hs2, Finset.inter_comm U I]
        omega
      let Cands : Finset (Finset (BitStr (r + 1))) :=
        Finset.univ.filter fun T => T.card = S.card ∧ (closedBall T).card ≤ (closedBall S).card
      obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image Cands pot
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, le_rfl⟩⟩
      have hT_c : T.card = S.card := (Finset.mem_filter.mp hT_mem).2.1
      have hT_b : (closedBall T).card ≤ (closedBall S).card := (Finset.mem_filter.mp hT_mem).2.2
      have hT_slices : ∀ i b, IsInitSeg (slice i b T) := fun i b => by
        by_contra hnot
        have hne : slice i b T ≠ initSeg r (slice i b T).card :=
          fun heq => hnot (heq ▸ isInitSeg_initSeg r _)
        have hmin := hT_min (compress i T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hcomp_card i T).trans hT_c, le_trans (hcomp_ball i T) hT_b⟩)
        have hpot_eq : ∀ T' : Finset (BitStr (r + 1)),
            pot T' = (unslice i false (slice i false T')).sum simpRank +
              (unslice i true (slice i true T')).sum simpRank := fun T' => by
          conv_lhs => unfold pot; rw [hT_split i T']
          exact Finset.sum_union (hunslice_disj i _ _)
        have hother_le : ∀ b', (unslice i b' (initSeg r (slice i b' T).card)).sum simpRank ≤
            (unslice i b' (slice i b' T)).sum simpRank := fun b' => by
          by_cases he : slice i b' T = initSeg r (slice i b' T).card
          · rw [← he]
          · exact (hpot_init i b' (slice i b' T) he).le
        rw [hpot_eq (compress i T), hpot_eq T, hcomp_slices i T false, hcomp_slices i T true] at hmin
        cases b
        · have := hpot_init i false (slice i false T) hne; have := hother_le true; omega
        · have := hpot_init i true (slice i true T) hne; have := hother_le false; omega
      by_cases hT_init : IsInitSeg T
      · rw [eq_initSeg_of_isInitSeg hT_init, hT_c] at hT_b; exact hT_b
      · unfold IsInitSeg at hT_init; push Not at hT_init
        obtain ⟨x₀, y₀, hy₀T, hx₀y₀, hx₀nT⟩ := hT_init
        have hcomp_pair : ∀ x y : BitStr (r + 1), x ∉ T → y ∈ T → simpLT x y →
            ∀ i : Fin (r + 1), y i = !(x i) := by
          intro x y hxT hyT hxy i; by_contra hne
          have hxi_eq : x i = y i := by cases hx : x i <;> cases hy : y i <;> simp_all
          have hx_not_sl : i.removeNth x ∉ slice i (x i) T := fun hm =>
            hxT (insertNth_removeNth_eq i x ▸ (hslice_mem i (x i) T _).mp hm)
          have hy_sl : i.removeNth y ∈ slice i (x i) T := (hslice_mem i (x i) T _).mpr
            (by have h' := insertNth_removeNth_eq i y; rw [← hxi_eq] at h'; rwa [h'])
          have hlt_sl : simpLT (i.removeNth x) (i.removeNth y) := by
            by_contra hnot
            rcases simpLT_trichotomy (i.removeNth x) (i.removeNth y) with h | heq | h
            · exact hnot h
            · have hinj : x = y := funext fun t => by
                by_cases ht : t = i
                · subst ht; exact hxi_eq
                · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ht
                  simpa [Fin.removeNth_apply] using congrFun heq k
              exact hxT (hinj ▸ hyT)
            · have hrev := simpLT_insertNth i (x i) h
              have hy_eq := insertNth_removeNth_eq i y
              rw [← hxi_eq] at hy_eq
              rw [insertNth_removeNth_eq i x, hy_eq] at hrev
              exact simpLT_irrefl x (simpLT_trans hxy hrev)
          exact hx_not_sl (hT_slices i (x i) _ _ hy_sl hlt_sl)
        have hy₀_not : y₀ = fun i => !(x₀ i) := funext (hcomp_pair x₀ y₀ hx₀nT hy₀T hx₀y₀)
        have hT_char : ∀ z : BitStr (r + 1), z ∈ T ↔ simpLT z x₀ ∨ z = y₀ := fun z => by
          constructor
          · intro hzT
            by_cases hzy : z = y₀; · exact Or.inr hzy
            rcases simpLT_trichotomy z x₀ with h | rfl | h
            · exact Or.inl h
            · exact absurd hzT hx₀nT
            · exact Or.inr ((funext (hcomp_pair x₀ z hx₀nT hzT h)).trans hy₀_not.symm)
          · rintro (hz | rfl)
            · by_contra hznT
              have heq := funext (hcomp_pair z y₀ hznT hy₀T (simpLT_trans hz hx₀y₀))
              have hz_eq : z = x₀ := funext fun i => by
                have h1 := congrFun heq i; have h2 := congrFun hy₀_not i
                rw [h2] at h1
                rcases hzi : z i with _ | _ <;> rcases hxi : x₀ i with _ | _ <;> simp_all
              exact simpLT_irrefl z (hz_eq ▸ hz)
            · exact hy₀T
        have hT_card_eq : T.card = simpRank x₀ + 1 := by
          have hT_eq : T = insert y₀ (initSeg (r + 1) (simpRank x₀)) := by
            ext z; rw [hT_char z, Finset.mem_insert, or_comm (a := simpLT z x₀)]
            apply or_congr_right
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨simpRank_lt_of_simpLT, fun hlt => by
              rcases simpLT_trichotomy z x₀ with h | rfl | h
              · exact h
              · exact absurd hlt (Nat.lt_irrefl _)
              · exact absurd (lt_trans hlt (simpRank_lt_of_simpLT h)) (Nat.lt_irrefl _)⟩
          have hy₀_not_mem : y₀ ∉ initSeg (r + 1) (simpRank x₀) := by
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.not_lt.mpr (simpRank_lt_of_simpLT hx₀y₀).le
          have hle_rk : simpRank x₀ ≤ 2 ^ (r + 1) :=
            (Finset.card_filter_le _ _).trans_eq (card_bitStr (r + 1))
          rw [hT_eq, Finset.card_insert_of_notMem hy₀_not_mem, card_initSeg, min_eq_left hle_rk]
        have hno_between : ∀ z, ¬(simpLT x₀ z ∧ simpLT z y₀) := fun z ⟨h1, h2⟩ => by
          by_cases hzT : z ∈ T
          · rcases (hT_char z).mp hzT with h | rfl
            · exact simpLT_irrefl z (simpLT_trans h h1)
            · exact simpLT_irrefl z h2
          · have heq := funext (hcomp_pair z y₀ hzT hy₀T h2)
            have hz_eq : z = x₀ := funext fun i => by
              have hA := congrFun heq i; have hB := congrFun hy₀_not i
              rw [hB] at hA
              rcases hzi : z i with _ | _ <;> rcases hxi : x₀ i with _ | _ <;> simp_all
            exact simpLT_irrefl z (hz_eq ▸ h1)
        let I₀ := initSeg (r + 1) (simpRank x₀)
        let I := initSeg (r + 1) T.card
        have hI_eq : I = insert x₀ I₀ := by
          ext z; simp only [I, I₀, hT_card_eq, initSeg, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hlt; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact Or.inr h
            · exact Or.inl (simpRank_injective h)
          · rintro (rfl | hlt); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt hlt
        have hsub_I₀_T : I₀ ⊆ T := fun z hz => (hT_char z).mpr (Or.inl (by
          simp only [I₀, initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases simpLT_trichotomy z x₀ with h | rfl | h
          · exact h
          · exact absurd hz (Nat.lt_irrefl _)
          · exact absurd (lt_trans hz (simpRank_lt_of_simpLT h)) (Nat.lt_irrefl _)))
        have hball_I₀_sub_T : closedBall I₀ ⊆ closedBall T := fun z hz => by
          obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hsub_I₀_T hu, hd⟩
        have hwt_sum : hammingWeight x₀ + hammingWeight y₀ = r + 1 := by
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin (r + 1) => x₀ i = true)
              (Finset.univ.filter fun i : Fin (r + 1) => y₀ i = true) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              have := (Finset.mem_filter.mp h1).2
              have := (Finset.mem_filter.mp h2).2
              rw [hy₀_not] at this; simp_all
          have hun : (Finset.univ.filter fun i : Fin (r + 1) => x₀ i = true) ∪
              (Finset.univ.filter fun i : Fin (r + 1) => y₀ i = true) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              hy₀_not]; cases x₀ i <;> simp
          unfold hammingWeight
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        -- Helper: `closedBall I = closedBall I₀` whenever every weight-`(wt x₀ + 1)` neighbor lies in `closedBall I₀`.
        have hball_I_of_step : (1 ≤ hammingWeight x₀) →
            (∀ z : BitStr (r + 1), hammingDist x₀ z = 1 → hammingWeight z = hammingWeight x₀ + 1 →
              z ∈ closedBall I₀) → (closedBall I).card ≤ (closedBall T).card := by
          intro hk1 hstep_hi
          have hball_eq : closedBall I = closedBall I₀ := by
            apply Finset.eq_of_subset_of_card_le _ (Finset.card_le_card fun z hz => by
              obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hz).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hI_eq ▸ Finset.mem_insert_of_mem hu, hd⟩)
            intro z hz
            obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hz).2
            rw [hI_eq, Finset.mem_insert] at hu
            rcases hu with hux | huI₀
            · rw [hux] at hd
              by_cases hzx : z = x₀
              · rw [hzx]
                obtain ⟨m, hm⟩ := Finset.card_pos.mp hk1
                have hxm := (Finset.mem_filter.mp hm).2
                let u' := Function.update x₀ m false
                have hu' : simpLT u' x₀ := Or.inl (by
                  have huf := hammingWeight_update_false x₀ m hxm
                  change hammingWeight u' + 1 = hammingWeight x₀ at huf; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpRank_lt_of_simpLT hu'⟩,
                  by rw [hammingDist_comm]; exact (hammingDist_update_ne x₀ m false (by simp [hxm])).le⟩
              · have hd1 : hammingDist x₀ z = 1 := by
                  have := (hammingDist_eq_zero_iff x₀ z).not.mpr (Ne.symm hzx); omega
                rcases Nat.lt_trichotomy (hammingWeight z) (hammingWeight x₀) with hlt | heq | hgt
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpRank_lt_of_simpLT (Or.inl hlt)⟩,
                    (hammingDist_eq_zero_iff z z).mpr rfl ▸ Nat.zero_le _⟩
                · obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < hammingWeight z)
                  have hzm := (Finset.mem_filter.mp hm).2
                  let u' := Function.update z m false
                  have hu' : simpLT u' x₀ := Or.inl (by
                    have huf := hammingWeight_update_false z m hzm
                    change hammingWeight u' + 1 = hammingWeight z at huf; omega)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u',
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpRank_lt_of_simpLT hu'⟩,
                    by rw [hammingDist_comm]; exact (hammingDist_update_ne z m false (by simp [hzm])).le⟩
                · obtain ⟨_, _, _, _, hwt_z⟩ := hammingDist_one_wt_diff hd1 hgt.le
                  exact hstep_hi z hd1 hwt_z
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huI₀, hd⟩
          rw [hball_eq]; exact Finset.card_le_card hball_I₀_sub_T
        rcases Nat.lt_or_eq_of_le (show hammingWeight x₀ ≤ hammingWeight y₀ by
            rcases hx₀y₀ with h | ⟨h, _⟩ <;> omega) with hwt_lt | hwt_eq
        · have hwt_succ : hammingWeight y₀ = hammingWeight x₀ + 1 := by
            by_contra hne
            have hex_f : ∃ i : Fin (r + 1), x₀ i = false := by
              by_contra hall; push Not at hall
              have hwt1 : hammingWeight x₀ = r + 1 := by
                unfold hammingWeight
                have : (Finset.univ.filter fun i : Fin (r + 1) => x₀ i = true) = Finset.univ := by
                  ext i; simp [Bool.eq_true_of_not_eq_false (hall i)]
                rw [this, Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨i, hxi⟩ := hex_f
            have := hammingWeight_update_true x₀ i hxi
            exact hno_between (Function.update x₀ i true) ⟨Or.inl (by omega), Or.inl (by omega)⟩
          cases hx0 : hammingWeight x₀ with
          | zero =>
              have hr0 : r = 0 := by omega
              have hball_I : closedBall I = Finset.univ := by
                ext z; simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                refine ⟨x₀, hI_eq ▸ Finset.mem_insert_self _ _, ?_⟩
                calc hammingDist x₀ z ≤ r + 1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
                  _ = 1 := by omega
              have hball_T0 : closedBall T = Finset.univ := by
                ext z; simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                refine ⟨y₀, hy₀T, ?_⟩
                calc hammingDist y₀ z ≤ r + 1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
                  _ = 1 := by omega
              rw [← hT_c]
              calc (closedBall I).card
                  ≤ (Finset.univ : Finset (BitStr (r + 1))).card := by
                    simpa [Finset.card_univ] using Finset.card_le_univ (closedBall I)
                _ = (closedBall T).card := by rw [hball_T0]
                _ ≤ (closedBall S).card := hT_b
          | succ k_m =>
              rw [← hT_c]
              refine le_trans (hball_I_of_step (by omega) fun z hd1 hwt_z => ?_) hT_b
              have hwt_z2 : 2 ≤ hammingWeight z := by omega
              obtain ⟨m₁, hm₁, m₂, hm₂, hm_ne⟩ := Finset.one_lt_card.mp hwt_z2
              have hzm₁ := (Finset.mem_filter.mp hm₁).2
              have hzm₂ := (Finset.mem_filter.mp hm₂).2
              have hex_m : ∃ m : Fin (r + 1), z m = true ∧ Function.update z m false ≠ x₀ := by
                by_cases he1 : Function.update z m₁ false = x₀
                · refine ⟨m₂, hzm₂, fun he2 => ?_⟩
                  have h1 := congrFun (he1.trans he2.symm) m₁
                  simp [Function.update_of_ne hm_ne, hzm₁] at h1
                · exact ⟨m₁, hzm₁, he1⟩
              obtain ⟨m, hzm, hne_x⟩ := hex_m
              let u' := Function.update z m false
              have hwt_u' : hammingWeight u' = hammingWeight x₀ := by
                have huf := hammingWeight_update_false z m hzm
                change hammingWeight u' + 1 = hammingWeight z at huf; omega
              have hu'lt : simpLT u' x₀ := by
                rcases simpLT_trichotomy u' x₀ with h | heq | h
                · exact h
                · exact absurd heq hne_x
                · exact absurd ⟨h, Or.inl (by omega)⟩ (hno_between u')
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u',
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpRank_lt_of_simpLT hu'lt⟩,
                by rw [hammingDist_comm]; exact (hammingDist_update_ne z m false (by simp [hzm])).le⟩
        · have hk_pos : 0 < r + 1 := Nat.succ_pos r
          have hx₀_0 : x₀ ⟨0, hk_pos⟩ = true := by
            rcases hx₀y₀ with h | ⟨_, j, hj, hxj, hyj⟩
            · exact absurd h (by omega)
            · by_cases hj0 : j = ⟨0, hk_pos⟩
              · subst hj0; exact hxj
              · have h0lt : (⟨0, hk_pos⟩ : Fin (r + 1)) < j :=
                  Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h)))
                have hxy0 := hj ⟨0, hk_pos⟩ h0lt
                have hyn0 := congrFun hy₀_not ⟨0, hk_pos⟩
                rw [hxy0] at hyn0; cases y₀ ⟨0, hk_pos⟩ <;> simp_all
          by_cases hk1 : hammingWeight x₀ = 1
          · have hr1 : r = 1 := by omega
            have hball_T : closedBall T = Finset.univ := by
              ext z; simp only [closedBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              by_cases hzx : z = fun _ => false
              · subst hzx
                exact ⟨fun _ => false, (hT_char _).mpr (Or.inl (Or.inl (by
                  rw [(hammingWeight_eq_zero_iff _).mpr rfl]; omega))),
                  by rw [(hammingDist_eq_zero_iff _ _).mpr rfl]; omega⟩
              · have hwt_zp : 0 < hammingWeight z :=
                  Nat.pos_of_ne_zero (fun h => hzx ((hammingWeight_eq_zero_iff z).mp h))
                have hwt_zle2 : hammingWeight z ≤ 2 := (hammingWeight_le z).trans (by omega)
                rcases Nat.eq_or_lt_of_le hwt_zle2 with h2 | hlt2
                · have hz1 : ∀ i, z i = true := by
                    by_contra hnot; push Not at hnot; obtain ⟨i0, hi0⟩ := hnot
                    have hc := Finset.card_le_card (show Finset.univ.filter (fun i => z i = true) ⊆
                        Finset.univ \ {i0} from fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                          fun h => by
                            rw [Finset.mem_singleton] at h; subst h
                            exact hi0 (Finset.mem_filter.mp hi).2⟩)
                    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ _)),
                      Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
                    unfold hammingWeight at h2; omega
                  have hfilt : (Finset.univ.filter fun i : Fin (r + 1) => y₀ i ≠ z i) ⊆ {⟨0, hk_pos⟩} := by
                    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
                    have h01 : i.val = 0 ∨ i.val = 1 := by omega
                    rcases h01 with h0 | h1
                    · exact Fin.ext h0
                    · have hx1 : x₀ i = false := by
                        by_contra hxt
                        have hsub_pair : insert i ({⟨0, hk_pos⟩} : Finset (Fin (r + 1))) ⊆
                            Finset.univ.filter (fun t => x₀ t = true) := by
                          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hxt⟩,
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_0⟩⟩
                        have hc := Finset.card_le_card hsub_pair
                        rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, h1]),
                          Finset.card_singleton] at hc
                        unfold hammingWeight at hk1; omega
                      have hy1 : y₀ i = true := by have := congrFun hy₀_not i; simp [hx1] at this; exact this
                      rw [hy1, hz1 i] at hi; exact absurd rfl hi
                  exact ⟨y₀, hy₀T, (Finset.card_le_card hfilt).trans_eq (Finset.card_singleton _)⟩
                · have hzero_mem : (fun _ => false : BitStr (r + 1)) ∈ T :=
                    (hT_char _).mpr (Or.inl (Or.inl (by rw [(hammingWeight_eq_zero_iff _).mpr rfl]; omega)))
                  have hd1 : hammingDist (fun _ => false) z = 1 := by
                    unfold hammingDist
                    have h2 : (Finset.univ.filter fun t : Fin (r + 1) => false ≠ z t) =
                        Finset.univ.filter fun t => z t = true := by ext t; cases z t <;> simp
                    rw [h2]
                    unfold hammingWeight at hwt_zp hlt2
                    omega
                  exact ⟨fun _ => false, hzero_mem, hd1.le⟩
            rw [← hT_c]
            calc (closedBall I).card
                ≤ (Finset.univ : Finset (BitStr (r + 1))).card := by
                  simpa [Finset.card_univ] using Finset.card_le_univ (closedBall I)
              _ = (closedBall T).card := by rw [hball_T]
              _ ≤ (closedBall S).card := hT_b
          · have hk2 : 2 ≤ hammingWeight x₀ := by
              have hk0 : hammingWeight x₀ ≠ 0 := fun h0 => by rw [h0] at hwt_eq; omega
              omega
            rw [← hT_c]
            refine le_trans (hball_I_of_step (by omega) fun z hd1 hwt_z => ?_) hT_b
            obtain ⟨i', _, hi'z, hagr', _⟩ := hammingDist_one_wt_diff hd1 (by omega)
            have hz0 : z ⟨0, hk_pos⟩ = true := by
              by_cases hi0 : i' = ⟨0, hk_pos⟩
              · rw [← hi0]; exact hi'z
              · rw [← hagr' ⟨0, hk_pos⟩ (Ne.symm hi0), hx₀_0]
            have hwt_sub : 2 ≤ (Finset.univ.filter fun t : Fin (r + 1) =>
                t ≠ ⟨0, hk_pos⟩ ∧ z t = true).card := by
              have hsub_eq : (Finset.univ.filter fun t : Fin (r + 1) => z t = true) =
                  insert ⟨0, hk_pos⟩ (Finset.univ.filter fun t : Fin (r + 1) =>
                    t ≠ ⟨0, hk_pos⟩ ∧ z t = true) := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                exact ⟨fun ht => by by_cases h0 : t = ⟨0, hk_pos⟩; exact Or.inl h0; exact Or.inr ⟨h0, ht⟩,
                  by rintro (rfl | ⟨_, ht⟩); exact hz0; exact ht⟩
              have hcard := congrArg Finset.card hsub_eq
              rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_filter.mp h).2.1 rfl)] at hcard
              unfold hammingWeight at hwt_z hk2; omega
            obtain ⟨m₁, hm₁, m₂, hm₂, hm_ne⟩ := Finset.one_lt_card.mp hwt_sub
            have hm₁_ne : m₁ ≠ ⟨0, hk_pos⟩ := (Finset.mem_filter.mp hm₁).2.1
            have hzm₁ := (Finset.mem_filter.mp hm₁).2.2
            have hm₂_ne : m₂ ≠ ⟨0, hk_pos⟩ := (Finset.mem_filter.mp hm₂).2.1
            have hzm₂ := (Finset.mem_filter.mp hm₂).2.2
            have hex_m : ∃ m : Fin (r + 1), m ≠ ⟨0, hk_pos⟩ ∧ z m = true ∧
                Function.update z m false ≠ x₀ := by
              by_cases he1 : Function.update z m₁ false = x₀
              · refine ⟨m₂, hm₂_ne, hzm₂, fun he2 => ?_⟩
                have h1 := congrFun (he1.trans he2.symm) m₁
                simp [Function.update_of_ne hm_ne, hzm₁] at h1
              · exact ⟨m₁, hm₁_ne, hzm₁, he1⟩
            obtain ⟨m, hm0, hzm, hne_x⟩ := hex_m
            let u' := Function.update z m false
            have hwt_u' : hammingWeight u' = hammingWeight x₀ := by
              have huf := hammingWeight_update_false z m hzm
              change hammingWeight u' + 1 = hammingWeight z at huf; omega
            have hu'0 : u' ⟨0, hk_pos⟩ = true := by
              rw [show u' ⟨0, hk_pos⟩ = z ⟨0, hk_pos⟩ from Function.update_of_ne (Ne.symm hm0) _ _]
              exact hz0
            have hu'lt : simpLT u' x₀ := by
              rcases simpLT_trichotomy u' x₀ with h | heq | h
              · exact h
              · exact absurd heq hne_x
              · have huy : simpLT u' y₀ := Or.inr ⟨hwt_u'.trans hwt_eq, ⟨0, hk_pos⟩,
                  fun t ht => absurd (show t.val < 0 from ht) (Nat.not_lt_zero _), hu'0,
                  by have := congrFun hy₀_not ⟨0, hk_pos⟩; rw [hx₀_0] at this; exact this⟩
                exact absurd ⟨h, huy⟩ (hno_between u')
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpRank_lt_of_simpLT hu'lt⟩,
              by rw [hammingDist_comm]; exact (hammingDist_update_ne z m false (by simp [hzm])).le⟩

/-! ## Section 4: Repaired `Claim 2` (`r₀ = 110`), `Claim 3`, & `Theorem 1` (`[F-PSW25-2]`) -/

/-- Exact layer `ℓ` of Hamming weight-`ℓ` vectors in `BitStr r`. -/
def hammingLayer (r ℓ : ℕ) : Finset (BitStr r) :=
  Finset.univ.filter fun x => hammingWeight x = ℓ

/-- Equivalence between `hammingLayer r ℓ` and `ℓ`-element subsets of `Fin r`, proving
`(hammingLayer r ℓ).card = Nat.choose r ℓ`. -/
theorem card_hammingLayer (r ℓ : ℕ) : (hammingLayer r ℓ).card = Nat.choose r ℓ := by
  let toSub : BitStr r → Finset (Fin r) := fun x => Finset.univ.filter fun i => x i = true
  let ofSub : Finset (Fin r) → BitStr r := fun A i => decide (i ∈ A)
  have hbij : (hammingLayer r ℓ).image toSub = Finset.powersetCard ℓ Finset.univ := by
    ext A; simp only [Finset.mem_image, hammingLayer, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨x, hwx, rfl⟩; exact hwx
    · intro hcard; refine ⟨ofSub A, ?_, by ext i; simp [toSub, ofSub]⟩
      unfold hammingWeight
      have : (Finset.univ.filter fun i => ofSub A i = true) = A := by ext i; simp [ofSub]
      rw [this]; exact hcard
  have hinj : Function.Injective toSub := fun x y heq => funext fun i => by
    have hi := Finset.ext_iff.mp heq i
    simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  rw [← Finset.card_image_of_injective (hammingLayer r ℓ) hinj, hbij,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bipartite layer double-counting between `hammingLayer r ℓ` and `hammingLayer r (ℓ + 1)` (`ℓ < r`):
every `A ⊆ hammingLayer r ℓ` has upper shadow `openNeighbors A ∩ hammingLayer r (ℓ+1)`
satisfying `(ℓ + 1) * |upperShadow A| ≥ (r - ℓ) * |A|`. -/
theorem bipartite_layer_double_counting {r ℓ : ℕ} (hℓ : ℓ < r) (A : Finset (BitStr r))
    (hA : A ⊆ hammingLayer r ℓ) :
    (r - ℓ) * A.card ≤ (ℓ + 1) * (openNeighbors A ∩ hammingLayer r (ℓ + 1)).card := by
  let B := openNeighbors A ∩ hammingLayer r (ℓ + 1)
  let E := (A ×ˢ B).filter fun p => hammingDist p.1 p.2 = 1
  have hfromA : (r - ℓ) * A.card ≤ E.card := by
    have hE_eq : E.card = ∑ u ∈ A, (B.filter fun v => hammingDist u v = 1).card := by
      have hun : E = A.biUnion fun u => (B.filter fun v => hammingDist u v = 1).image
          (fun v => (u, v)) := by ext ⟨u, v⟩; simp [E]; tauto
      rw [hun, card_biUnion_eq A _ (fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => by
        obtain ⟨_, _, e1⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, e2⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst (e1.trans e2.symm)))]
      exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ fun _ _ h =>
        congrArg Prod.snd h
    rw [hE_eq, mul_comm]
    have hdeg : ∀ u ∈ A, r - ℓ ≤ (B.filter fun v => hammingDist u v = 1).card := fun u hu => by
      have hwu : hammingWeight u = ℓ := (Finset.mem_filter.mp (hA hu)).2
      let Z := Finset.univ.filter fun i : Fin r => u i = false
      have hZcard : Z.card = r - ℓ := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin r => u i = true) Z :=
          Finset.disjoint_left.mpr fun (i : Fin r) h1 h2 => by
            have ha := (Finset.mem_filter.mp h1).2
            have hb : u i = false := (Finset.mem_filter.mp h2).2
            rw [ha] at hb; cases hb
        have hun : (Finset.univ.filter fun i : Fin r => u i = true) ∪ Z = Finset.univ := by
          ext i; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; cases u i <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at hsum; unfold hammingWeight at hwu; omega
      let f : Fin r → BitStr r := fun i => Function.update u i true
      have hf_inj : ∀ i ∈ Z, ∀ j ∈ Z, f i = f j → i = j := fun i hi j hj heq => by
        have hui := (Finset.mem_filter.mp hi).2; by_contra hne
        have h1 := congrFun heq i; simp [f, Function.update_of_ne hne, hui] at h1
      have hf_sub : Z.image f ⊆ B.filter fun v => hammingDist u v = 1 := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hui := (Finset.mem_filter.mp hi).2
        have hd1 := hammingDist_update_ne u i true (by simp [hui])
        have hw1 : hammingWeight (f i) = ℓ + 1 := by rw [← hwu]; exact hammingWeight_update_true u i hui
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, u, hu, hd1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩, hd1⟩
      calc r - ℓ = Z.card := hZcard.symm
        _ = (Z.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ _ := Finset.card_le_card hf_sub
    calc A.card * (r - ℓ) = ∑ _u ∈ A, (r - ℓ) := by simp [smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hdeg
  have hfromB : E.card ≤ (ℓ + 1) * B.card := by
    have hE_eq : E.card = ∑ v ∈ B, (A.filter fun u => hammingDist u v = 1).card := by
      have hun : E = B.biUnion fun v => (A.filter fun u => hammingDist u v = 1).image
          (fun u => (u, v)) := by ext ⟨u, v⟩; simp [E]; tauto
      rw [hun, card_biUnion_eq B _ (fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => by
        obtain ⟨_, _, e1⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, e2⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.snd (e1.trans e2.symm)))]
      exact Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ fun _ _ h =>
        congrArg Prod.fst h
    rw [hE_eq, mul_comm]
    have hdeg : ∀ v ∈ B, (A.filter fun u => hammingDist u v = 1).card ≤ ℓ + 1 := fun v hv => by
      have hwv : hammingWeight v = ℓ + 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      let O := Finset.univ.filter fun i : Fin r => v i = true
      let g : Fin r → BitStr r := fun i => Function.update v i false
      have hg_sub : A.filter (fun u => hammingDist u v = 1) ⊆ O.image g := fun u hu => by
        have hd1 := (Finset.mem_filter.mp hu).2
        have hwu : hammingWeight u = ℓ := (Finset.mem_filter.mp (hA (Finset.mem_filter.mp hu).1)).2
        obtain ⟨i, hui, hvi, hagr, _⟩ := hammingDist_one_wt_diff hd1 (by rw [hwu, hwv]; omega)
        have hu_eq : u = g i := funext fun t => by
          by_cases ht : t = i
          · subst ht; simp [g, hui]
          · simp [g, Function.update_of_ne ht, (hagr t ht).symm]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, hu_eq.symm⟩
      calc (A.filter fun u => hammingDist u v = 1).card
          ≤ (O.image g).card := Finset.card_le_card hg_sub
        _ ≤ O.card := Finset.card_image_le
        _ = ℓ + 1 := hwv
    calc ∑ v ∈ B, (A.filter fun u => hammingDist u v = 1).card
        ≤ ∑ _v ∈ B, (ℓ + 1) := Finset.sum_le_sum hdeg
      _ = B.card * (ℓ + 1) := by simp [smul_eq_mul]
  exact le_trans hfromA hfromB

/-- **`[F-PSW25-2]` Explicit Refutation 1 (Claim 2 Footnote 3):** In `Q_5` (`r = 5`), the
minimum exterior boundary-to-volume ratio across size-`6` subsets is `10 / 6 = 5 / 3`, which is
strictly *less* than the minimum across size-`7` subsets (`12 / 7`), refuting Claim 2 Footnote 3's
claimed nonincreasing monotonicity (`5/3 < 12/7`, and Hamming-ball open ratio `8/3 < 19/7`). -/
theorem footnote3_monotone_refuted_r5 :
    (extBoundary (initSeg 5 6)).card * 7 < (extBoundary (initSeg 5 7)).card * 6 ∧
    (∀ S : Finset (BitStr 5), S.card = 7 →
      (extBoundary (initSeg 5 6)).card * 7 < (extBoundary S).card * 6) ∧
    (openNeighbors (initSeg 5 6)).card * 7 < (openNeighbors (initSeg 5 7)).card * 6 := by
  have h_ext6 : (extBoundary (initSeg 5 6)).card = 10 := by decide
  have h_ext7 : (extBoundary (initSeg 5 7)).card = 12 := by decide
  have h_open6 : (openNeighbors (initSeg 5 6)).card = 16 := by decide
  have h_open7 : (openNeighbors (initSeg 5 7)).card = 19 := by decide
  refine ⟨by omega, ?_, by omega⟩
  intro S hS
  have hharp := harper_vertex_isoperimetry 5 S
  rw [hS] at hharp
  have hsubI : initSeg 5 7 ⊆ closedBall (initSeg 5 7) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, (hammingDist_eq_zero_iff x x).mpr rfl ▸ Nat.zero_le _⟩
  have hsubS : S ⊆ closedBall S := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, (hammingDist_eq_zero_iff x x).mpr rfl ▸ Nat.zero_le _⟩
  have hextI : (extBoundary (initSeg 5 7)).card = (closedBall (initSeg 5 7)).card - 7 := by
    unfold extBoundary; rw [Finset.card_sdiff_of_subset hsubI, card_initSeg]; decide
  have hextS : (extBoundary S).card = (closedBall S).card - 7 := by
    unfold extBoundary; rw [Finset.card_sdiff_of_subset hsubS, hS]
  omega

/-- **`[F-PSW25-2]` Explicit Refutation 2 (L558 dropped `-ℓ`):** At `r = 1000, ℓ = 47`,
`(r - ℓ) / (2 * (ℓ + 1)) = 953 / 96 ≤ 10`, yet `47 < 50 = (r - 19) / 20`. -/
theorem claim2_l558_dropped_l_refuted :
    (1000 - 47 : ℕ) ≤ 10 * (2 * (47 + 1)) ∧ 47 < (1000 - 19) / 20 := by
  decide

private theorem choose_succ_mul_eq (r k : ℕ) :
    Nat.choose r (k + 1) * (k + 1) = Nat.choose r k * (r - k) :=
  Nat.choose_succ_right_eq r k

/-- Elementary binomial lower bound for `r ≥ 110`: `2 ^ (r / 6) < Nat.choose r (r / 22 - 1)`,
together with failure at `r = 109` (`sharp threshold r₀ = 110`). -/
theorem threshold_109_fails_110_passes :
    Nat.choose 109 (109 / 22 - 1) ≤ 2 ^ (109 / 6) ∧
    2 ^ (110 / 6) < Nat.choose 110 (110 / 22 - 1) := by
  decide

/-- For every `r ≥ 110`, `2 ^ (r / 6) < Nat.choose r (r / 22 - 1)` by step-22 induction. -/
theorem binom_r_div22_gt_pow :
    ∀ r : ℕ, 110 ≤ r → 2 ^ (r / 6) < Nat.choose r (r / 22 - 1) := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
      by_cases hbase : r < 132
      · have hk4 : r / 22 - 1 = 4 := by omega
        have hdiv6 : r / 6 ≤ 21 := by omega
        rw [hk4]
        have hpow_le : 2 ^ (r / 6) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) hdiv6
        have hchoose_ge : Nat.choose 110 4 ≤ Nat.choose r 4 := Nat.choose_le_choose 4 hr
        have h110 : 2 ^ 21 < Nat.choose 110 4 := by decide
        omega
      · have hih := ih (r - 22) (by omega) (by omega)
        set r0 := r - 22
        set k0 := r0 / 22 - 1
        have hk_eq : r / 22 - 1 = k0 + 1 := by omega
        have hsucc : Nat.choose (r0 + 1) (k0 + 1) * (k0 + 1) = (r0 + 1) * Nat.choose r0 k0 :=
          (Nat.add_one_mul_choose_eq r0 k0).symm
        have hge16 : 16 * Nat.choose r0 k0 ≤ Nat.choose (r0 + 1) (k0 + 1) := by
          have hr_gt : 16 * (k0 + 1) ≤ r0 + 1 := by omega
          have hmul : 16 * Nat.choose r0 k0 * (k0 + 1) ≤
              Nat.choose (r0 + 1) (k0 + 1) * (k0 + 1) := by
            rw [hsucc]
            calc 16 * Nat.choose r0 k0 * (k0 + 1) = (16 * (k0 + 1)) * Nat.choose r0 k0 := by ring
              _ ≤ (r0 + 1) * Nat.choose r0 k0 := Nat.mul_le_mul_right _ hr_gt
          exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k0)
        have hmono : Nat.choose (r0 + 1) (k0 + 1) ≤ Nat.choose r (k0 + 1) :=
          Nat.choose_le_choose (k0 + 1) (by omega)
        have hpow_step : 2 ^ (r / 6) ≤ 16 * 2 ^ (r0 / 6) := by
          calc 2 ^ (r / 6) ≤ 2 ^ (r0 / 6 + 4) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 16 * 2 ^ (r0 / 6) := by rw [pow_add]; ring
        rw [hk_eq]; omega

/-- **Repaired Claim 2 (`[F-PSW25-2]`):** For any `r ≥ 110` and any nonempty `S ⊆ BitStr r` with
`S.card ≤ 2 ^ (r / 6)`, `10 * S.card < (openNeighbors S).card`. Proved via Harper's
isoperimetric theorem, bipartite layer double-counting, and the mediant inequality
`(r - 2ℓ - 1) / (2 * (ℓ + 1)) > 10`. -/
theorem repaired_claim2_expansion {r : ℕ} (hr : 110 ≤ r) (S : Finset (BitStr r))
    (hne : S.Nonempty) (hle : S.card ≤ 2 ^ (r / 6)) :
    10 * S.card < (openNeighbors S).card := by
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hne
  let I := initSeg r S.card
  have hI_card : I.card = S.card := by
    rw [card_initSeg, min_eq_left (Finset.card_le_univ S |>.trans_eq (card_bitStr r))]
  have hsub_ext : (extBoundary I).card ≤ (openNeighbors S).card := by
    have hI_sub : I ⊆ closedBall I := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, (hammingDist_eq_zero_iff x x).mpr rfl ▸ Nat.zero_le _⟩
    have hS_sub : S ⊆ closedBall S := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, (hammingDist_eq_zero_iff x x).mpr rfl ▸ Nat.zero_le _⟩
    have hharp : (closedBall I).card ≤ (closedBall S).card := harper_vertex_isoperimetry r S
    have hleI : I.card ≤ (closedBall I).card := Finset.card_le_card hI_sub
    have hleS : S.card ≤ (closedBall S).card := Finset.card_le_card hS_sub
    have hext_I : (extBoundary I).card = (closedBall I).card - I.card := Finset.card_sdiff_of_subset hI_sub
    have hext_S : (extBoundary S).card = (closedBall S).card - S.card := Finset.card_sdiff_of_subset hS_sub
    have hext_le : (extBoundary I).card ≤ (extBoundary S).card := by omega
    have hext_sub_open : extBoundary S ⊆ openNeighbors S := fun y hy => by
      simp only [extBoundary, Finset.mem_sdiff, closedBall, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy
      obtain ⟨⟨x, hxS, hd⟩, hynS⟩ := hy
      have hd1 : hammingDist x y = 1 := by
        have hpos : 0 < hammingDist x y := by
          by_contra h0
          have hz : hammingDist x y = 0 := by omega
          exact hynS (((hammingDist_eq_zero_iff x y).mp hz) ▸ hxS)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, hd1⟩
    exact le_trans hext_le (Finset.card_le_card hext_sub_open)
  suffices hgoal : 10 * I.card < (extBoundary I).card by omega
  by_cases h1 : S.card = 1
  · have hI1 : I = {fun _ => false} := by
      have hcard1 : I.card = 1 := hI_card.trans h1
      have h0mem : (fun _ => false : BitStr r) ∈ I := by
        simp only [I, initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
        have hrank0 : simpRank (fun _ : Fin r => false) = 0 := by
          unfold simpRank; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ hlt; rcases hlt with h | ⟨h, j, _, hut, _⟩
          · rw [(hammingWeight_eq_zero_iff _).mpr rfl] at h; omega
          · rw [(hammingWeight_eq_zero_iff _).mpr rfl] at h
            rw [(hammingWeight_eq_zero_iff u).mp h] at hut; cases hut
        rw [hrank0]; omega
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h0mem, fun z hz => by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        rw [hw, Finset.mem_singleton] at hz h0mem; exact hz.trans h0mem.symm⟩
    have hlayer1_sub : hammingLayer r 1 ⊆ extBoundary I := fun v hv => by
      have hwv : hammingWeight v = 1 := (Finset.mem_filter.mp hv).2
      have hv_ne0 : v ≠ fun _ => false := fun h => by
        rw [h, (hammingWeight_eq_zero_iff _).mpr rfl] at hwv; cases hwv
      have hd1 : hammingDist (fun _ => false) v = 1 := by
        unfold hammingDist
        have heq : (Finset.univ.filter fun t : Fin r => false ≠ v t) =
            Finset.univ.filter fun t => v t = true := by ext t; cases v t <;> simp
        rw [heq]; exact hwv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => false,
        by simp [hI1], hd1.le⟩, by simp [hI1, hv_ne0]⟩
    have hle_ext := Finset.card_le_card hlayer1_sub
    rw [card_hammingLayer, Nat.choose_one_right] at hle_ext
    rw [hI_card, h1]; omega
  · have hS2 : 2 ≤ S.card := by omega
    let prefSum (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), Nat.choose r i
    have hex_l : ∃ k, S.card ≤ prefSum k := ⟨r, by
      have : prefSum r = 2 ^ r := by unfold prefSum; rw [Nat.sum_range_choose]
      rw [this]; exact (Finset.card_le_univ S).trans_eq (card_bitStr r)⟩
    let ℓ := Nat.find hex_l
    have hℓ_spec : S.card ≤ prefSum ℓ := Nat.find_spec hex_l
    have hℓ_pos : 1 ≤ ℓ := by
      by_contra h0; have hl0 : ℓ = 0 := by omega
      have hp0 : prefSum 0 = 1 := by simp [prefSum]
      rw [hl0, hp0] at hℓ_spec; omega
    have hℓ_prev : prefSum (ℓ - 1) < S.card := by
      by_contra hle_prev
      exact Nat.find_min hex_l (by omega : ℓ - 1 < ℓ) (Nat.le_of_not_lt hle_prev)
    have hℓ_crit : ℓ < r / 22 := by
      by_contra hge
      have hc_ge : Nat.choose r (r / 22 - 1) ≤ prefSum (ℓ - 1) := by
        unfold prefSum
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow_lt := binom_r_div22_gt_pow r hr
      omega
    have hℓ_lt_r : ℓ < r := by omega
    let L_lt := Finset.univ.filter fun x : BitStr r => hammingWeight x < ℓ
    let L_eq := hammingLayer r ℓ
    let A := I ∩ L_eq
    have hL_lt_card : L_lt.card = prefSum (ℓ - 1) := by
      have hun : L_lt = (Finset.range ℓ).biUnion (hammingLayer r) := by
        ext x; simp only [L_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, hammingLayer]
        exact ⟨fun h => ⟨hammingWeight x, h, rfl⟩, fun ⟨i, hi, hw⟩ => hw ▸ hi⟩
      rw [hun, card_biUnion_eq _ _ (fun i _ j _ hne => Finset.disjoint_left.mpr fun x h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
      unfold prefSum; rw [show ℓ - 1 + 1 = ℓ by omega]
      exact Finset.sum_congr rfl fun i _ => card_hammingLayer r i
    have hL_lt_sub_I : L_lt ⊆ I := fun x hx => by
      by_contra hnot
      have hx_ge : S.card ≤ simpRank x := by simpa [I, initSeg] using hnot
      have hIx : I ⊆ L_lt := fun z hz => by
        have hz_lt : simpRank z < S.card := by simpa [I, initSeg] using hz
        have hzx : simpLT z x := by
          rcases simpLT_trichotomy z x with h | rfl | h
          · exact h
          · exact absurd hz hnot
          · exact absurd (lt_trans (simpRank_lt_of_simpLT h) hz_lt) (Nat.not_lt.mpr hx_ge)
        have hwz : hammingWeight z ≤ hammingWeight x := by rcases hzx with h | ⟨h, _⟩ <;> omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hwz (Finset.mem_filter.mp hx).2⟩
      have hc := Finset.card_le_card hIx; rw [hI_card, hL_lt_card] at hc; omega
    have hI_split : I = L_lt ∪ A := by
      ext x; simp only [Finset.mem_union, L_lt, A, Finset.mem_inter, L_eq, hammingLayer,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; by_cases hwx : hammingWeight x < ℓ
        · exact Or.inl hwx
        · right; refine ⟨hx, ?_⟩; by_contra hne_l
          have hsub_le : (Finset.univ.filter fun u : BitStr r => hammingWeight u ≤ ℓ) ⊆ I :=
            fun u hu => isInitSeg_initSeg r _ u x hx (Or.inl (by
              have := (Finset.mem_filter.mp hu).2; omega))
          have hcard_le_sum : (Finset.univ.filter fun u : BitStr r => hammingWeight u ≤ ℓ).card =
              prefSum ℓ := by
            have hun : (Finset.univ.filter fun u : BitStr r => hammingWeight u ≤ ℓ) =
                (Finset.range (ℓ + 1)).biUnion (hammingLayer r) := by
              ext u; simp [hammingLayer]
            rw [hun, card_biUnion_eq _ _ (fun i _ j _ hne => Finset.disjoint_left.mpr fun u h1 h2 => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
            exact Finset.sum_congr rfl fun i _ => card_hammingLayer r i
          have hlt_strict := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_le |>.mpr
            ⟨x, hx, by simp; omega⟩)
          rw [hcard_le_sum, hI_card] at hlt_strict; omega
      · rintro (hx | ⟨hx, _⟩)
        · exact hL_lt_sub_I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        · exact hx
    have hdisj_LA : Disjoint L_lt A := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hw1 := (Finset.mem_filter.mp h1).2
      have hw2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have hI_sum : I.card = L_lt.card + A.card := by
      conv_lhs => rw [hI_split]; exact Finset.card_union_of_disjoint hdisj_LA
    let U := openNeighbors A ∩ hammingLayer r (ℓ + 1)
    have hLeq_sub_ext : L_eq \ A ⊆ extBoundary I := fun y hy => by
      simp only [Finset.mem_sdiff, L_eq, hammingLayer, Finset.mem_filter, Finset.mem_univ,
        true_and, A, Finset.mem_inter] at hy
      obtain ⟨hw_y, hny_I⟩ := hy
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < hammingWeight y)
      have hym := (Finset.mem_filter.mp hm).2
      let u := Function.update y m false
      have hwu : hammingWeight u < ℓ := by
        have huf := hammingWeight_update_false y m hym
        change hammingWeight u + 1 = hammingWeight y at huf
        omega
      have huI := hL_lt_sub_I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩)
      have hd1 : hammingDist u y = 1 := by
        rw [hammingDist_comm]; exact hammingDist_update_ne y m false (by simp [hym])
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huI, hd1.le⟩,
        fun h => hny_I ⟨h, hw_y⟩⟩
    have hU_sub_ext : U ⊆ extBoundary I := fun v hv => by
      simp only [U, Finset.mem_inter, openNeighbors, hammingLayer, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      obtain ⟨⟨u, huA, hd1⟩, hwv⟩ := hv
      have hvnI : v ∉ I := fun hvI => by
        rw [hI_split, Finset.mem_union] at hvI
        rcases hvI with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, u, (Finset.mem_inter.mp huA).1, hd1.le⟩, hvnI⟩
    have hdisj_Leq_U : Disjoint (L_eq \ A) U := Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have hext_lb : (L_eq \ A).card + U.card ≤ (extBoundary I).card := by
      rw [← Finset.card_union_of_disjoint hdisj_Leq_U]
      exact Finset.card_le_card (Finset.union_subset hLeq_sub_ext hU_sub_ext)
    have hA_sub_Leq : A ⊆ L_eq := Finset.inter_subset_right
    have hLeq_diff : (L_eq \ A).card = L_eq.card - A.card := Finset.card_sdiff_of_subset hA_sub_Leq
    have hA_le_Leq : A.card ≤ L_eq.card := Finset.card_le_card hA_sub_Leq
    have hdc := bipartite_layer_double_counting hℓ_lt_r A hA_sub_Leq
    have hK_le_2Cprev : L_lt.card ≤ 2 * Nat.choose r (ℓ - 1) := by
      rw [hL_lt_card]; unfold prefSum; rw [show ℓ - 1 + 1 = ℓ by omega]
      have hgeom : ∀ k : ℕ, 3 * k ≤ r →
          ∑ i ∈ Finset.range (k + 1), Nat.choose r i ≤ 2 * Nat.choose r k := fun k hk3 => by
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Finset.sum_range_succ]; have hih := ihk (by omega)
            have hratio : 2 * Nat.choose r k ≤ Nat.choose r (k + 1) := by
              have hmul : 2 * Nat.choose r k * (k + 1) ≤ Nat.choose r (k + 1) * (k + 1) := by
                rw [choose_succ_mul_eq r k]
                calc 2 * Nat.choose r k * (k + 1) = Nat.choose r k * (2 * (k + 1)) := by ring
                  _ ≤ Nat.choose r k * (r - k) := Nat.mul_le_mul_left _ (by omega)
              exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
            omega
      have := hgeom (ℓ - 1) (by omega); rwa [show ℓ - 1 + 1 = ℓ by omega] at this
    have hC_gt_10K : 10 * L_lt.card < L_eq.card := by
      have hsucc : Nat.choose r ℓ * ℓ = Nat.choose r (ℓ - 1) * (r - (ℓ - 1)) := by
        have h := choose_succ_mul_eq r (ℓ - 1); rwa [show ℓ - 1 + 1 = ℓ by omega] at h
      have hC_eq : L_eq.card = Nat.choose r ℓ := card_hammingLayer r ℓ
      have hmul : 10 * L_lt.card * ℓ < L_eq.card * ℓ := by
        rw [hC_eq, hsucc]
        calc 10 * L_lt.card * ℓ ≤ 10 * (2 * Nat.choose r (ℓ - 1)) * ℓ := by nlinarith
          _ = Nat.choose r (ℓ - 1) * (20 * ℓ) := by ring
          _ < Nat.choose r (ℓ - 1) * (r - (ℓ - 1)) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hkey : 10 * (ℓ + 1) * (L_lt.card + A.card) <
        (ℓ + 1) * (L_eq.card - A.card) + (r - ℓ) * A.card := by
      have h1 : 10 * (ℓ + 1) * L_lt.card < (ℓ + 1) * L_eq.card := by
        calc 10 * (ℓ + 1) * L_lt.card = (ℓ + 1) * (10 * L_lt.card) := by ring
          _ < (ℓ + 1) * L_eq.card := Nat.mul_lt_mul_of_pos_left hC_gt_10K (Nat.succ_pos ℓ)
      have h2 : (ℓ + 1) * L_eq.card + A.card * (r - 2 * ℓ - 1) =
          (ℓ + 1) * (L_eq.card - A.card) + (r - ℓ) * A.card := by
        have hsub : L_eq.card = (L_eq.card - A.card) + A.card := (Nat.sub_add_cancel hA_le_Leq).symm
        have hrl : r - ℓ = (ℓ + 1) + (r - 2 * ℓ - 1) := by omega
        conv_lhs => rw [hsub]
        rw [hrl]; ring
      have h3 : 10 * (ℓ + 1) * A.card ≤ A.card * (r - 2 * ℓ - 1) := by
        calc 10 * (ℓ + 1) * A.card = A.card * (10 * (ℓ + 1)) := by ring
          _ ≤ A.card * (r - 2 * ℓ - 1) := Nat.mul_le_mul_left _ (by omega)
      calc 10 * (ℓ + 1) * (L_lt.card + A.card)
          = 10 * (ℓ + 1) * L_lt.card + 10 * (ℓ + 1) * A.card := by ring
        _ < (ℓ + 1) * L_eq.card + A.card * (r - 2 * ℓ - 1) := Nat.add_lt_add_of_lt_of_le h1 h3
        _ = (ℓ + 1) * (L_eq.card - A.card) + (r - ℓ) * A.card := h2
    have hext_mul : (ℓ + 1) * (10 * I.card) < (ℓ + 1) * (extBoundary I).card := by
      calc (ℓ + 1) * (10 * I.card) = 10 * (ℓ + 1) * (L_lt.card + A.card) := by rw [hI_sum]; ring
        _ < (ℓ + 1) * (L_eq.card - A.card) + (r - ℓ) * A.card := hkey
        _ ≤ (ℓ + 1) * (L_eq.card - A.card) + (ℓ + 1) * U.card := Nat.add_le_add_left hdc _
        _ = (ℓ + 1) * ((L_eq \ A).card + U.card) := by rw [← hLeq_diff, mul_add]
        _ ≤ (ℓ + 1) * (extBoundary I).card := Nat.mul_le_mul_left _ hext_lb
    exact Nat.lt_of_mul_lt_mul_left hext_mul

/-- **`[F-PSW25-2]` Claim 3 (Blue/Red Order Repaired):**
If a pebbling `(blue, red)` on `BitStr r` satisfies `blue v ≤ red (bitXor v eᵢ)` for every
canonical basis vector `eᵢ`, then peeling one blue pebble from every blue-occupied vertex and
one red pebble from every red-occupied vertex preserves the invariant. -/
theorem claim3_peeling_invariant {r : ℕ} (blue red : BitStr r → ℕ)
    (hinv : ∀ (v : BitStr r) (i : Fin r), blue v ≤ red (bitXor v (fun j => decide (j = i)))) :
    ∀ (v : BitStr r) (i : Fin r),
      (blue v - 1) ≤ (red (bitXor v (fun j => decide (j = i))) - 1) :=
  fun v i => Nat.sub_le_sub_right (hinv v i) 1

/-- **Theorem 1 (`CC_{3,1}(f) ≥ rk_{𝔽₂}(f) / 6` for `110 ≤ rk_{𝔽₂}(f)`):**
For any `f : X → Y → Bool` on finite types (`Nonempty Y`) with `110 ≤ f2Rank f`, any valid
3-round, 1-clean catalytic protocol requires `f2Rank f ≤ 6 * c`. -/
theorem thm1_lower_bound {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → Y → Bool) {c : ℕ} (hc : HasCatProtocol f 3 1 c) (hrk : 110 ≤ f2Rank f) :
    f2Rank f ≤ 6 * c := by
  classical
  by_contra hlt; have hc_lt : 6 * c < f2Rank f := Nat.lt_of_not_le hlt
  let rowOf : X → (Y → Bool) := fun x y => f x y
  let X' := { g : Y → Bool // g ∈ Set.range rowOf }
  let f' : X' → Y → Bool := fun x' y => x'.1 y
  have hf'_li : LeftInjective f' := fun x₁ x₂ h => Subtype.ext (funext h)
  have hc' : HasCatProtocol f' 3 1 c := by
    obtain ⟨P, hP⟩ := hc
    let rep : X' → X := fun x' => Classical.choose x'.2
    have hrep : ∀ x' y, f (rep x') y = f' x' y := fun x' y => congrFun (Classical.choose_spec x'.2) y
    let P' : CatProtocol X' Y 3 1 c := {
      aliceStep := fun k x' st => P.aliceStep k (rep x') st
      bobStep := P.bobStep
      aliceOut := fun x' st => P.aliceOut (rep x') st
      bobOut := P.bobOut }
    refine ⟨P', fun x' y τ => ?_⟩
    have hrun_eq : P'.runRounds x' y τ = P.runRounds (rep x') y τ := by
      simp [CatProtocol.runRounds_three, P']
    obtain ⟨hr, he⟩ := hP (rep x') y τ
    refine ⟨hrun_eq.symm ▸ hr, ?_⟩
    simp only [CatProtocol.eval, P', hrun_eq, ← hrep x' y]
    exact he
  have hrk_eq : f2Rank f' = f2Rank f := by
    unfold f2Rank
    rw [← Matrix.rank_transpose (commMatrix f'), ← Matrix.rank_transpose (commMatrix f)]
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    have hrng : Set.range (Matrix.transpose (commMatrix f')).col =
        Set.range (Matrix.transpose (commMatrix f)).col := by
      ext w; simp only [Set.mem_range]
      constructor
      · rintro ⟨x', rfl⟩
        refine ⟨Classical.choose x'.2, funext fun y => ?_⟩
        change (if rowOf (Classical.choose x'.2) y then (1 : ZMod 2) else 0) = if f' x' y then 1 else 0
        rw [congrFun (Classical.choose_spec x'.2) y]
      · rintro ⟨x, rfl⟩; exact ⟨⟨rowOf x, x, rfl⟩, rfl⟩
    rw [hrng]
  have hrk' : 110 ≤ f2Rank f' := hrk_eq.symm ▸ hrk
  have hc_lt' : 6 * c < f2Rank f' := hrk_eq.symm ▸ hc_lt
  obtain ⟨Q, hbad⟩ := lemma2_mostly_one_way hf'_li hc'
  let M' : Matrix X' Y (ZMod 2) := commMatrix f'
  let M'row : X' → (Y → ZMod 2) := fun x => M' x
  have hrank' : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M'row)) = f2Rank f' := by
    unfold f2Rank; rw [← Matrix.rank_transpose M', Matrix.rank_eq_finrank_span_cols]; rfl
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range M'row)
  have hb_fin : Finite b := Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range M'row) hb_sub)
  let _instF' : Fintype b := @Fintype.ofFinite b hb_fin
  let eIdx : b ≃ Fin (Fintype.card b) := Fintype.equivFin b
  have hb_card : Fintype.card b = f2Rank f' := by
    calc Fintype.card b
        = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Subtype.val : b → Y → ZMod 2))) :=
          (finrank_span_eq_card hb_ind).symm
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (b : Set (Y → ZMod 2))) :=
          congrArg (fun S : Set (Y → ZMod 2) => Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S))
            (by ext w; simp)
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M'row)) := by rw [hb_span]
      _ = f2Rank f' := hrank'
  let r := f2Rank f'
  let idx : Fin r → b := fun i => eIdx.symm (Fin.cast hb_card.symm i)
  let basisRow : Fin r → (Y → ZMod 2) := fun i => (idx i).1
  have hbasis_ind : LinearIndependent (ZMod 2) basisRow :=
    hb_ind.comp idx (eIdx.symm.injective.comp (Fin.cast_injective _))
  let xOfBasis (i : Fin r) : X' :=
    Classical.choose ((hb_sub (idx i).2) : basisRow i ∈ Set.range M'row)
  have hxOfBasis_eq : ∀ i, M'row (xOfBasis i) = basisRow i := fun i =>
    Classical.choose_spec (hb_sub (idx i).2)
  let toZ2 : (Y → Bool) → (Y → ZMod 2) := fun g y => if g y then 1 else 0
  let ofZ2 : (Y → ZMod 2) → (Y → Bool) := fun v y => decide (v y = 1)
  have htoZ2_xor : ∀ g₁ g₂ : Y → Bool, toZ2 (fun y => xor (g₁ y) (g₂ y)) = toZ2 g₁ + toZ2 g₂ := by
    intro g₁ g₂; funext y
    rcases hg1 : g₁ y with _ | _ <;> rcases hg2 : g₂ y with _ | _ <;> simp [toZ2, hg1, hg2]
    decide
  have hofZ2_toZ2 : ∀ g : Y → Bool, ofZ2 (toZ2 g) = g := fun g => by
    funext y; cases h : g y <;> simp [toZ2, ofZ2, h]
  have htoZ2_ofZ2 : ∀ v : Y → ZMod 2, toZ2 (ofZ2 v) = v := fun v => by
    funext y; simp only [toZ2, ofZ2]; exact zmod2_bool_roundtrip (v y)
  have htoZ2_inj : Function.Injective toZ2 := fun g₁ g₂ h => by
    have := congrArg ofZ2 h; rwa [hofZ2_toZ2, hofZ2_toZ2] at this
  let embedVec (z : Y → Bool) (u : BitStr r) : Y → Bool :=
    ofZ2 (toZ2 z + ∑ i : Fin r, (if u i then (1 : ZMod 2) else 0) • basisRow i)
  have hembed_inj : ∀ z, Function.Injective (embedVec z) := fun z u₁ u₂ heq => by
    have h1 := congrArg toZ2 heq; rw [htoZ2_ofZ2, htoZ2_ofZ2] at h1
    have hsum0 : (∑ i : Fin r,
        ((if u₁ i then (1 : ZMod 2) else 0) - if u₂ i then 1 else 0) • basisRow i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, add_left_cancel h1, sub_self]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp hbasis_ind) _ hsum0
    funext i; have hi := hcoeff0 i; cases hu1 : u₁ i <;> cases hu2 : u₂ i <;> simp_all
  have hembed_flip : ∀ z u (i : Fin r),
      embedVec z (bitXor u (fun j => decide (j = i))) =
        fun y => xor (embedVec z u y) (f' (xOfBasis i) y) := fun z u i => by
    apply htoZ2_inj; rw [htoZ2_xor, htoZ2_ofZ2, htoZ2_ofZ2]
    have hrow : toZ2 (fun y => f' (xOfBasis i) y) = basisRow i := by rw [← hxOfBasis_eq i]; rfl
    rw [hrow, add_assoc]; congr 1
    have hterm : ∀ j : Fin r,
        (if bitXor u (fun k => decide (k = i)) j then (1 : ZMod 2) else 0) • basisRow j =
        (if u j then (1 : ZMod 2) else 0) • basisRow j + (if j = i then basisRow i else 0) := by
      intro j; by_cases hji : j = i
      · subst hji; rcases huj : u j with _ | _ <;> simp [bitXor, huj]
        funext y; simp [CharTwo.add_self_eq_zero]
      · simp [bitXor, hji]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
  let uPt (γ : BitStr (c + 3)) : Y → Bool := fun y => Q.betaRem y γ
  let vPt (τ : BitStr c) : Y → Bool := fun y => Q.betaOut y τ false
  let wPt (p : X' × BitStr c) : Y → Bool := fun y => xor (f' p.1 y) (Q.betaOut y p.2 false)
  let Bad := Finset.univ.filter fun p : X' × BitStr c => Q.IsBad f' p.1 p.2
  let blueAll (g : Y → Bool) : ℕ := (Finset.univ.filter fun τ : BitStr c => vPt τ = g).card
  let redAll (g : Y → Bool) : ℕ :=
    (Finset.univ.filter fun γ : BitStr (c + 3) => uPt γ = g).card +
    (Bad.filter fun p => wPt p = g).card
  have hsum_blue : ∑ g : Y → Bool, blueAll g = 2 ^ c := by
    rw [card_fiber_sum vPt, card_bitStr]
  have hsum_red : ∑ g : Y → Bool, redAll g ≤ 10 * 2 ^ c := by
    have hW : ∑ g : Y → Bool, (Bad.filter fun p => wPt p = g).card = Bad.card := by
      rw [← card_biUnion_eq Finset.univ _ (fun g₁ _ g₂ _ hne =>
        Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext p; simp
    simp only [redAll, Finset.sum_add_distrib, card_fiber_sum uPt, card_bitStr, hW]
    rw [show 2 ^ (c + 3) = 8 * 2 ^ c by rw [pow_add]; ring]
    rw [show 2 ^ (c + 1) = 2 * 2 ^ c by rw [pow_add]; ring] at hbad
    change Bad.card ≤ 2 * 2 ^ c at hbad
    omega
  have hclaim1 : ∀ (g : Y → Bool) (x : X'),
      blueAll g ≤ redAll (fun y => xor (g y) (f' x y)) := fun g x => by
    let B_g := Finset.univ.filter fun τ : BitStr c => vPt τ = g
    let B_bad := B_g.filter fun τ => Q.IsBad f' x τ
    let B_good := B_g.filter fun τ => ¬ Q.IsBad f' x τ
    have hdisj : Disjoint B_bad B_good := Finset.disjoint_left.mpr fun τ h1 h2 => by
      simp only [B_bad, B_good, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hcard_split : B_bad.card + B_good.card = blueAll g := by
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext τ
      simp only [B_bad, B_good, Finset.mem_union, Finset.mem_filter, B_g, Finset.mem_univ,
        true_and]
      exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
        fun h => by by_cases hb : Q.IsBad f' x τ; exact Or.inl ⟨h, hb⟩; exact Or.inr ⟨h, hb⟩⟩
    have hbad_le : B_bad.card ≤ (Bad.filter fun p => wPt p = fun y => xor (g y) (f' x y)).card := by
      let fPair : BitStr c ↪ X' × BitStr c := ⟨fun τ => (x, τ), fun _ _ h => (Prod.ext_iff.mp h).2⟩
      rw [← Finset.card_map fPair]
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.mp hp
      have hτg := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hτ).2⟩, ?_⟩
      change wPt (x, τ) = fun y => xor (g y) (f' x y)
      exact funext fun y => by simp [wPt, ← hτg, vPt, Bool.xor_comm]
    have hgood_le : B_good.card ≤
        (Finset.univ.filter fun γ : BitStr (c + 3) => uPt γ = fun y => xor (g y) (f' x y)).card := by
      rw [← Finset.card_map ⟨fun τ => Q.alpha x τ, Q.alpha_inj x⟩]
      refine Finset.card_le_card fun γ hγ => ?_
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.mp hγ
      have hτg := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
      have hτgood := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun y => ?_⟩
      have hcomp : Q.betaOut y τ (Q.betaRem y (Q.alpha x τ)) = f' x y := by
        by_contra hne; exact hτgood ⟨y, hne⟩
      have hne_out := Q.betaOut_ne y τ
      have hτg_y : Q.betaOut y τ false = g y := congrFun hτg y
      cases hrem : Q.betaRem y (Q.alpha x τ) <;> cases hfx : f' x y <;> cases hg : g y <;>
        simp_all [uPt]
    exact le_trans (by rw [← hcard_split, add_comm]) (Nat.add_le_add hgood_le hbad_le)
  let subSpan := Submodule.span (ZMod 2) (Set.range basisRow)
  let cosetRep (g : Y → Bool) : Finset (Y → Bool) :=
    Finset.univ.filter fun h => toZ2 h - toZ2 g ∈ subSpan
  have heq_coset : ∀ g₁ g₂, g₁ ∈ cosetRep g₂ → cosetRep g₁ = cosetRep g₂ := fun g₁ g₂ hm => by
    have h12 := (Finset.mem_filter.mp hm).2
    ext h; simp only [cosetRep, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 => by
      rw [show toZ2 h - toZ2 g₂ = (toZ2 h - toZ2 g₁) + (toZ2 g₁ - toZ2 g₂) by abel]
      exact subSpan.add_mem h1 h12,
      fun h2 => by
      rw [show toZ2 h - toZ2 g₁ = (toZ2 h - toZ2 g₂) - (toZ2 g₁ - toZ2 g₂) by abel]
      exact subSpan.sub_mem h2 h12⟩
  let allCosets : Finset (Finset (Y → Bool)) := Finset.univ.image cosetRep
  have hcoset_part : allCosets.biUnion id = Finset.univ := by
    ext g; simp only [Finset.mem_biUnion, allCosets, Finset.mem_image, Finset.mem_univ, id_eq,
      true_and, iff_true]
    exact ⟨cosetRep g, ⟨g, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [subSpan.zero_mem]⟩⟩
  have hcoset_disj : (allCosets : Set (Finset (Y → Bool))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    exact Finset.disjoint_left.mpr fun h hm₁ hm₂ => hne ((heq_coset h g₁ hm₁).symm.trans (heq_coset h g₂ hm₂))
  have hsum_blue_cosets : ∑ C ∈ allCosets, ∑ g ∈ C, blueAll g = 2 ^ c := by
    change ∑ C ∈ allCosets, ∑ g ∈ id C, blueAll g = 2 ^ c
    rw [← Finset.sum_biUnion hcoset_disj, hcoset_part]; exact hsum_blue
  have hsum_red_cosets : ∑ C ∈ allCosets, ∑ g ∈ C, redAll g ≤ 10 * 2 ^ c := by
    change ∑ C ∈ allCosets, ∑ g ∈ id C, redAll g ≤ 10 * 2 ^ c
    rw [← Finset.sum_biUnion hcoset_disj, hcoset_part]; exact hsum_red
  have hex_coset : ∃ C₀ ∈ allCosets,
      0 < (∑ g ∈ C₀, blueAll g) ∧ (∑ g ∈ C₀, redAll g) ≤ 10 * (∑ g ∈ C₀, blueAll g) := by
    by_contra hnone; push Not at hnone
    have hex_pos : ∃ C ∈ allCosets, 0 < ∑ g ∈ C, blueAll g := by
      by_contra hno; push Not at hno
      have h0 : ∑ C ∈ allCosets, ∑ g ∈ C, blueAll g = 0 :=
        Finset.sum_eq_zero fun C hC => by have := hno C hC; omega
      rw [hsum_blue_cosets] at h0; exact (pow_pos (by decide : 0 < 2) c).ne' h0
    obtain ⟨Cpos, hCpos_mem, hCpos_gt⟩ := hex_pos
    have hstrict : 10 * 2 ^ c < ∑ C ∈ allCosets, ∑ g ∈ C, redAll g := by
      rw [← hsum_blue_cosets, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun C hC => ?_) ⟨Cpos, hCpos_mem, hnone Cpos hCpos_mem hCpos_gt⟩
      by_cases hp : 0 < ∑ g ∈ C, blueAll g
      · exact (hnone C hC hp).le
      · have h0 : ∑ g ∈ C, blueAll g = 0 := by omega
        rw [h0]; simp
    omega
  obtain ⟨C₀, hC₀_mem, hC₀_pos, hC₀_ratio⟩ := hex_coset
  obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hC₀_mem
  have hembed_bij : (Finset.univ : Finset (BitStr r)).image (embedVec z₀) = cosetRep z₀ := by
    ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, cosetRep, Finset.mem_filter]
    constructor
    · rintro ⟨u, rfl⟩; rw [htoZ2_ofZ2, add_sub_cancel_left]
      exact Submodule.sum_mem subSpan fun i _ => Submodule.smul_mem subSpan _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hg
      let B := Module.Basis.span hbasis_ind
      let u : BitStr r := fun i => decide (B.repr ⟨toZ2 g - toZ2 z₀, hg⟩ i = 1)
      refine ⟨u, htoZ2_inj ?_⟩
      rw [htoZ2_ofZ2]
      have hv := congrArg Subtype.val (B.sum_repr ⟨toZ2 g - toZ2 z₀, hg⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul, B, Module.Basis.span_apply] at hv
      have hrepr' : (∑ i : Fin r, (if u i then (1 : ZMod 2) else 0) • basisRow i) =
          toZ2 g - toZ2 z₀ := by
        rw [← hv]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; dsimp only [u]; exact zmod2_bool_roundtrip _
      rw [hrepr']; abel
  let blue (u : BitStr r) : ℕ := blueAll (embedVec z₀ u)
  let red (u : BitStr r) : ℕ := redAll (embedVec z₀ u)
  have hblue_sum : ∑ u : BitStr r, blue u = ∑ g ∈ cosetRep z₀, blueAll g := by
    rw [← hembed_bij, Finset.sum_image (fun u _ v _ h => hembed_inj z₀ h)]
  have hred_sum : ∑ u : BitStr r, red u = ∑ g ∈ cosetRep z₀, redAll g := by
    rw [← hembed_bij, Finset.sum_image (fun u _ v _ h => hembed_inj z₀ h)]
  have hinv_cube : ∀ (u : BitStr r) (i : Fin r),
      blue u ≤ red (bitXor u (fun j => decide (j = i))) := fun u i => by
    simp only [blue, red, hembed_flip]; exact hclaim1 (embedVec z₀ u) (xOfBasis i)
  have hpeel_step : ∀ (b r_p : BitStr r → ℕ),
      (∀ u i, b u ≤ r_p (bitXor u (fun j => decide (j = i)))) →
      0 < (∑ u : BitStr r, b u) → (∑ u : BitStr r, b u) ≤ 2 ^ c →
      10 * (Finset.univ.filter fun u => 0 < b u).card <
        (Finset.univ.filter fun u => 0 < r_p u).card := fun b r_p hbi hpos hle_c => by
    let S := Finset.univ.filter fun u : BitStr r => 0 < b u
    have hSne : S.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h0 : ∑ u : BitStr r, b u = 0 := Finset.sum_eq_zero fun u _ => by
        by_contra hnz
        have : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz⟩
        rw [hem] at this; cases this
      omega
    have hS_le_pow : S.card ≤ 2 ^ (r / 6) := by
      have hS_le_sum : S.card ≤ ∑ u : BitStr r, b u := by
        calc S.card = ∑ _u ∈ S, 1 := by simp
          _ ≤ ∑ u ∈ S, b u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2pow : 2 ^ c ≤ 2 ^ (r / 6) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hopen_sub : openNeighbors S ⊆ Finset.univ.filter fun u => 0 < r_p u := fun w hw => by
      obtain ⟨u, huS, hd1⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨i, hne_i, hagr⟩ := hammingDist_one_elim hd1
      have hw_eq : w = bitXor u (fun j => decide (j = i)) := funext fun t => by
        by_cases ht : t = i
        · subst ht; cases hut : u t <;> cases hwt : w t <;> simp_all [bitXor]
        · simp [bitXor, ht, hagr t ht]
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hw_eq]
      exact lt_of_lt_of_le (Finset.mem_filter.mp huS).2 (hbi u i)
    exact lt_of_lt_of_le (repaired_claim2_expansion hrk' S hSne hS_le_pow)
      (Finset.card_le_card hopen_sub)
  have hpeel_all : ∀ n : ℕ, ∀ (b r_p : BitStr r → ℕ),
      (∑ u : BitStr r, b u) = n → 0 < n → n ≤ 2 ^ c →
      (∀ u i, b u ≤ r_p (bitXor u (fun j => decide (j = i)))) →
      10 * (∑ u : BitStr r, b u) < ∑ u : BitStr r, r_p u := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro b r_p hn hpos hle_c hbi
        have hstep := hpeel_step b r_p hbi (hn ▸ hpos) (hn ▸ hle_c)
        let b' : BitStr r → ℕ := fun u => b u - 1
        let r' : BitStr r → ℕ := fun u => r_p u - 1
        let S_b := Finset.univ.filter fun u : BitStr r => 0 < b u
        let S_r := Finset.univ.filter fun u : BitStr r => 0 < r_p u
        have hb_eq : ∑ u : BitStr r, b u = ∑ u : BitStr r, b' u + S_b.card := by
          have ht : ∀ u : BitStr r, b u = b' u + if 0 < b u then 1 else 0 := fun u => by
            dsimp [b']; split_ifs <;> omega
          calc ∑ u : BitStr r, b u
              = ∑ u : BitStr r, (b' u + if 0 < b u then 1 else 0) :=
                Finset.sum_congr rfl fun u _ => ht u
            _ = ∑ u : BitStr r, b' u + ∑ u : BitStr r, (if 0 < b u then 1 else 0) :=
                Finset.sum_add_distrib
            _ = ∑ u : BitStr r, b' u + S_b.card := by
                congr 1; exact (Finset.card_filter (fun u : BitStr r => 0 < b u) Finset.univ).symm
        have hr_eq : ∑ u : BitStr r, r_p u = ∑ u : BitStr r, r' u + S_r.card := by
          have ht : ∀ u : BitStr r, r_p u = r' u + if 0 < r_p u then 1 else 0 := fun u => by
            dsimp [r']; split_ifs <;> omega
          calc ∑ u : BitStr r, r_p u
              = ∑ u : BitStr r, (r' u + if 0 < r_p u then 1 else 0) :=
                Finset.sum_congr rfl fun u _ => ht u
            _ = ∑ u : BitStr r, r' u + ∑ u : BitStr r, (if 0 < r_p u then 1 else 0) :=
                Finset.sum_add_distrib
            _ = ∑ u : BitStr r, r' u + S_r.card := by
                congr 1; exact (Finset.card_filter (fun u : BitStr r => 0 < r_p u) Finset.univ).symm
        have hS_b_pos : 0 < S_b.card := by
          by_contra h0
          have hc0 : S_b.card = 0 := by omega
          rw [hc0, add_zero] at hb_eq
          have hsum0 : ∑ u : BitStr r, b' u = 0 := Finset.sum_eq_zero fun u _ => by
            have : u ∉ S_b := by rw [Finset.card_eq_zero.mp hc0]; exact Finset.notMem_empty _
            simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
            dsimp only [b']; omega
          omega
        change 10 * S_b.card < S_r.card at hstep
        by_cases hb'_0 : ∑ u : BitStr r, b' u = 0
        · rw [hb_eq, hb'_0, zero_add, hr_eq]; omega
        · have hb'_pos : 0 < ∑ u : BitStr r, b' u := Nat.pos_of_ne_zero hb'_0
          have hih := ih (∑ u : BitStr r, b' u) (by omega) b' r' rfl hb'_pos (by omega)
            (claim3_peeling_invariant b r_p hbi)
          rw [hb_eq, hr_eq]; omega
  have hsum_blue_le : ∑ u : BitStr r, blue u ≤ 2 ^ c := by
    rw [hblue_sum, ← hsum_blue_cosets]
    exact Finset.single_le_sum (fun C _ => Nat.zero_le (∑ g ∈ C, blueAll g)) hC₀_mem
  have hcontra := hpeel_all (∑ u : BitStr r, blue u) blue red rfl
    (hblue_sum ▸ hC₀_pos) hsum_blue_le hinv_cube
  rw [hblue_sum, hred_sum] at hcontra; omega

/-- **Unconditional `Theorem 1` (`CC_{3,1}(f)` Upper & Lower Bounds):**
For every `f : X → Y → Bool` on finite types (`Nonempty Y`):
1. `CC_{3,1}(f) ≤ rk_{𝔽₂}(f)` (`lemma1_cc31_le_f2Rank`).
2. `rk_{𝔽₂}(f) ≤ 6 * c + 109` unconditionally for every `f`.
3. `rk_{𝔽₂}(f) ≤ 6 * c` whenever `110 ≤ rk_{𝔽₂}(f)`. -/
theorem thm1_cc31_f2Rank_char {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → Y → Bool) :
    HasCatProtocol f 3 1 (f2Rank f) ∧
    (∀ c, HasCatProtocol f 3 1 c → f2Rank f ≤ 6 * c + 109) ∧
    (110 ≤ f2Rank f → ∀ c, HasCatProtocol f 3 1 c → f2Rank f ≤ 6 * c) := by
  refine ⟨lemma1_cc31_le_f2Rank f, ?_, fun hrk c hc => thm1_lower_bound f hc hrk⟩
  intro c hc; by_cases hrk : 110 ≤ f2Rank f
  · exact le_trans (thm1_lower_bound f hc hrk) (Nat.le_add_right _ _)
  · omega

/-- Exact `𝔽₂`-rank of `EQ_n`: `rk_{𝔽₂}(EQ_n) = 2 ^ n` (identity communication matrix). -/
theorem f2Rank_eqFn (n : ℕ) : f2Rank (eqFn n) = 2 ^ n := by
  unfold f2Rank
  have hM : commMatrix (eqFn n) = (1 : Matrix (BitStr n) (BitStr n) (ZMod 2)) := by
    ext x y; by_cases h : x = y <;> simp [commMatrix, eqFn, Matrix.one_apply, h]
  rw [hM, Matrix.rank_one, card_bitStr]

/-- Maximal separation between `IP_n` and `EQ_n` in 3-round, 1-clean catalytic communication:
`CC_{3,1}(IP_n) ≤ n`, whereas `CC_{3,1}(EQ_n) ≥ 2^n / 6` for `n ≥ 7` (and `2^n ≤ 6 * c + 109`
for all `n`). -/
theorem separation_ip_vs_eq (n : ℕ) :
    HasCatProtocol (ipFn n) 3 1 n ∧
    (∀ c, HasCatProtocol (eqFn n) 3 1 c → 2 ^ n ≤ 6 * c + 109) ∧
    (7 ≤ n → ∀ c, HasCatProtocol (eqFn n) 3 1 c → 2 ^ n ≤ 6 * c) := by
  refine ⟨prop3_ip_protocol n, ?_, ?_⟩
  · intro c hc; have h := (thm1_cc31_f2Rank_char (eqFn n)).2.1 c hc; rwa [f2Rank_eqFn] at h
  · intro hn c hc
    have hpow : 110 ≤ 2 ^ n :=
      le_trans (by decide : 110 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hn)
    have h := (thm1_cc31_f2Rank_char (eqFn n)).2.2 (by rwa [f2Rank_eqFn]) c hc
    rwa [f2Rank_eqFn] at h

end PNP.PSW25CatalyticCommAndF2RankCore
