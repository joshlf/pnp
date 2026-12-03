/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKLMUniformityAndHittingCore
import PNP.DeterministicQueryLiftingCore

/-!
# Deterministic Query-to-Communication Simulation for Arbitrary Pseudorandom Gadgets

This module proves a deterministic simulation (lifting) theorem in the framework of
Chattopadhyay, Koucký, Loff, and Mukhopadhyay (*Comput. Complex.* 28(4):617–659, 2019): one
abstract theorem, stated for **every** square gadget `g : X → X → Bool` with two-sided Fourier
pseudorandomness `HasFourierPR g L`, is instantiated to two unrelated gadget families.

1. **Lifted problems and the trivial upper bound.** `liftedRelG g S` is the composed search
   problem `S ∘ g^n`. Encoding Alice's block with `⌈log₂ |X|⌉` bits and letting Bob answer with
   the gadget value gives `D^{cc}(S ∘ g^n) ≤ D^{dt}(S) · (⌈log₂ |X|⌉ + 1)`
   (`cklm_trivial_upper_bound`).
2. **Parameters (`CKLMParams`).** Spectral constant `L`, per-block density `D`, accuracy `E`,
   and per-query gain `Q` with `L E² 2^{n+1} ≤ D²`, `8n ≤ E`, `Q ≥ 1`, and `8 D Q ≤ |X|`.
3. **Simulation invariant (`SimInv`) and restoration cascade (`cascade`).** The decision tree
   maintains a rectangle `R × O` that is blockwise dense on the free coordinates, realizes the
   queried bits on the fixed ones, and carries multiplicative deficiency factors. When a side
   loses density it passes to its good half (`good_filter`), fixes a maximally violated block
   set `I` at a good point, queries `z_I` from the oracle, and the other side passes to the
   consistent slice (`good_hits`); then the roles swap. Each query of `|I|` coordinates
   multiplies the potential by at most `Q^{-|I|}`.
4. **Top-down simulator (`simulate`).** Each protocol bit moves to the larger half (factor `2`
   in deficiency, absorbed into `4^{cost}`); at a leaf, `cklm_pseudorandom_hitting` shows the
   rectangle realizes every completion of the queried bits, so the leaf's answer is correct.
5. **Main theorem (`cklm_deterministic_lifting`).** A cost-`c` protocol for `S ∘ g^n` yields a
   decision tree `T` for `S` with `Q^{depth(T)} ≤ 4^c`; with `Q ≥ 2^q` this is
   `q · D^{dt}(S) ≤ 2 · D^{cc}(S ∘ g^n)` (`cklm_lifting_bits`).
6. **Two instantiations of the single abstract theorem.**
   * `IP_b`: for `8n ≤ 2^m` and `b ≥ 2n + 4m + 16`,
     `D^{dt}(S) · b ≤ 8 · D^{cc}(S ∘ IP_b^n)`, and `D^{cc}(S ∘ IP_b^n) = Θ(D^{dt}(S) · b)`
     (`ip_cklm_lifting`, `ip_cklm_two_sided`).
   * The Paley gadget over `ZMod p`: whenever `p ≥ 2^{2q + 2m + n + 11}` and `8n ≤ 2^m`,
     `q · D^{dt}(S) ≤ 2 · D^{cc}(S ∘ Paley_p^n)` (`paley_cklm_lifting_of_large_prime`).

**Scope.** The hitting theorem of the uniformity module works at logarithmic block length. The
simulation proved here needs the per-gadget condition `L E² 2^{n+1} ≤ D²`, i.e. linear block
length (`b = Θ(n)` for `IP_b`, `log₂ p = Θ(n)` for Paley): after a restoration step the sliced
side may carry density slack up to `2^{|I|+1}`, and the good-filter bound absorbs that slack only
when `log₂(D² / (L E²)) > n`. The logarithmic-length simulation of the paper rests on its
thickness and hitting-rectangle-distribution argument, which is not formalized here. Only
deterministic lifting is treated.

## References

- Arkadev Chattopadhyay, Michal Koucký, Bruno Loff, and Sagnik Mukhopadhyay (2019),
  *Simulation theorems via pseudo-random properties*, *Computational Complexity* 28(4):617–659,
  `doi:10.1007/s00037-019-00190-7`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2450, `doi:10.1137/16M1059369`.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, *Combinatorica*
  19(3):403–435.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CKLMSimulationLiftingTheorem

open Finset
open PNP.CKLMPseudorandomGadgetCore
open PNP.CKLMUniformityAndHittingCore
open PNP.DeterministicQueryLiftingCore

/-! ## Section 1: Lifted problems and the trivial simulation upper bound -/

section Lift

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The composed search problem `S ∘ g^n`: `a` is a valid answer on `(x, y)` iff it is valid for
`S` on `g^n(x, y)`. -/
def liftedRelG {α : Type} (g : X → X → Bool) (R : (Fin n → Bool) → α → Prop) :
    (Fin n → X) → (Fin n → X) → α → Prop :=
  fun x y a => R (liftG g x y) a

/-- The composed function `f ∘ g^n`. -/
def liftedFnG {α : Type} (g : X → X → Bool) (f : (Fin n → Bool) → α) :
    (Fin n → X) → (Fin n → X) → α :=
  fun x y => f (liftG g x y)

/-- Alice announces the bits `js` of the encoding of her block `i`, recording them in `acc`; the
continuation receives the recorded bit string. -/
def sendEnc {α : Type} {w : ℕ} (enc : X → Fin w → Bool) (i : Fin n) :
    List (Fin w) → (Fin w → Bool) →
      ((Fin w → Bool) → DetCommProtocol (Fin n → X) (Fin n → X) α) →
        DetCommProtocol (Fin n → X) (Fin n → X) α
  | [], acc, k => k acc
  | j :: js, acc, k =>
      .alice (fun x => enc (x i) j) (sendEnc enc i js (Function.update acc j false) k)
        (sendEnc enc i js (Function.update acc j true) k)

/-- Executing `sendEnc` hands the continuation the announced bits of the encoded block. -/
theorem sendEnc_eval {α : Type} {w : ℕ} (enc : X → Fin w → Bool) (i : Fin n) :
    ∀ (js : List (Fin w)) (acc : Fin w → Bool)
      (k : (Fin w → Bool) → DetCommProtocol (Fin n → X) (Fin n → X) α) (x y : Fin n → X),
      (sendEnc enc i js acc k).eval x y =
        (k (fun j => if j ∈ js then enc (x i) j else acc j)).eval x y
  | [], acc, k, x, y => by simp [sendEnc]
  | j :: js, acc, k, x, y => by
    have hstep : (sendEnc enc i (j :: js) acc k).eval x y =
        (sendEnc enc i js (Function.update acc j (enc (x i) j)) k).eval x y := by
      simp only [sendEnc, DetCommProtocol.eval]
      cases h : enc (x i) j <;> simp
    rw [hstep, sendEnc_eval enc i js]
    congr 2
    funext j'
    by_cases hj : j' ∈ js
    · simp [hj]
    · by_cases hjj : j' = j
      · subst hjj
        simp [hj]
      · simp [hj, hjj, Function.update]

/-- Announcing the bits `js` costs `|js|` bits on top of the continuation. -/
theorem sendEnc_ccCost {α : Type} {w : ℕ} (enc : X → Fin w → Bool) (i : Fin n) (C : ℕ) :
    ∀ (js : List (Fin w)) (acc : Fin w → Bool)
      (k : (Fin w → Bool) → DetCommProtocol (Fin n → X) (Fin n → X) α),
      (∀ v, (k v).ccCost ≤ C) → (sendEnc enc i js acc k).ccCost ≤ js.length + C
  | [], acc, k, hk => by simpa [sendEnc] using hk acc
  | j :: js, acc, k, hk => by
    simp only [sendEnc, DetCommProtocol.ccCost, List.length_cons]
    have h0 := sendEnc_ccCost enc i C js (Function.update acc j false) k hk
    have h1 := sendEnc_ccCost enc i C js (Function.update acc j true) k hk
    omega

/-- Bob's answer bit after receiving an encoded block `v`: the gadget value `g(x', y)` for the
(unique, by injectivity) `x'` encoded by `v`. -/
def decodeBit {w : ℕ} (g : X → X → Bool) (enc : X → Fin w → Bool) (v : Fin w → Bool) (y : X) :
    Bool :=
  decide (∃ x', enc x' = v ∧ g x' y = true)

/-- With an injective encoding, Bob's decoded bit is the gadget value. -/
theorem decodeBit_enc {w : ℕ} (g : X → X → Bool) (enc : X → Fin w → Bool)
    (henc : Function.Injective enc) (x y : X) : decodeBit g enc (enc x) y = g x y := by
  unfold decodeBit
  cases hg : g x y
  · rw [decide_eq_false_iff_not]
    rintro ⟨x', hx', hg'⟩
    rw [henc hx', hg] at hg'
    exact Bool.noConfusion hg'
  · rw [decide_eq_true_iff]
    exact ⟨x, rfl, hg⟩

/-- The trivial simulation protocol: for every query `i` of the decision tree, Alice sends the
encoding of her block `x_i` and Bob answers with the gadget value `g(x_i, y_i)`. -/
def protoOfDTG {α : Type} {w : ℕ} (g : X → X → Bool) (enc : X → Fin w → Bool) :
    QueryDT n α → DetCommProtocol (Fin n → X) (Fin n → X) α
  | .leaf a => .leaf a
  | .branch i k =>
      sendEnc enc i (List.finRange w) (fun _ => false)
        (fun v => .bob (fun y => decodeBit g enc v (y i)) (protoOfDTG g enc (k false))
          (protoOfDTG g enc (k true)))

/-- The simulation protocol computes the decision tree on the composed input `g^n(x, y)`. -/
theorem protoOfDTG_eval {α : Type} {w : ℕ} (g : X → X → Bool) (enc : X → Fin w → Bool)
    (henc : Function.Injective enc) :
    ∀ (t : QueryDT n α) (x y : Fin n → X), (protoOfDTG g enc t).eval x y = t.eval (liftG g x y)
  | .leaf a, x, y => rfl
  | .branch i k, x, y => by
    simp only [protoOfDTG]
    rw [sendEnc_eval]
    have hv : (fun j => if j ∈ List.finRange w then enc (x i) j else false) = enc (x i) := by
      funext j
      simp
    rw [hv]
    simp only [DetCommProtocol.eval, PNP.QueryTFNP.QueryDT.eval, liftG, decodeBit_enc g enc henc]
    rcases Bool.eq_false_or_eq_true (g (x i) (y i)) with h | h
    · simp only [h, ite_true]
      exact protoOfDTG_eval g enc henc (k true) x y
    · simp only [h, Bool.false_eq_true, ite_false]
      exact protoOfDTG_eval g enc henc (k false) x y

/-- The simulation protocol communicates at most `w + 1` bits per decision-tree query. -/
theorem protoOfDTG_ccCost {α : Type} {w : ℕ} (g : X → X → Bool) (enc : X → Fin w → Bool) :
    ∀ t : QueryDT n α, (protoOfDTG g enc t).ccCost ≤ dtDepth t * (w + 1)
  | .leaf a => by simp [protoOfDTG, DetCommProtocol.ccCost]
  | .branch i k => by
    simp only [protoOfDTG, dtDepth]
    have h0 := protoOfDTG_ccCost g enc (k false)
    have h1 := protoOfDTG_ccCost g enc (k true)
    have hC : ∀ v : Fin w → Bool,
        (DetCommProtocol.bob (fun y : Fin n → X => decodeBit g enc v (y i))
          (protoOfDTG g enc (k false)) (protoOfDTG g enc (k true))).ccCost ≤
            max (dtDepth (k false)) (dtDepth (k true)) * (w + 1) + 1 := by
      intro v
      simp only [DetCommProtocol.ccCost]
      have hm0 : dtDepth (k false) * (w + 1) ≤
          max (dtDepth (k false)) (dtDepth (k true)) * (w + 1) :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have hm1 : dtDepth (k true) * (w + 1) ≤
          max (dtDepth (k false)) (dtDepth (k true)) * (w + 1) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      omega
    have := sendEnc_ccCost enc i _ (List.finRange w) (fun _ => false) _ hC
    rw [List.length_finRange] at this
    calc _ ≤ w + (max (dtDepth (k false)) (dtDepth (k true)) * (w + 1) + 1) := this
      _ = (max (dtDepth (k false)) (dtDepth (k true)) + 1) * (w + 1) := by ring

/-- Every finite type has an injective binary encoding of length `⌈log₂ |X|⌉`. -/
theorem exists_encoding :
    ∃ enc : X → Fin (Nat.clog 2 (Fintype.card X)) → Bool, Function.Injective enc := by
  have h : Fintype.card X ≤ Fintype.card (Fin (Nat.clog 2 (Fintype.card X)) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e, e.injective⟩

/-- **Trivial simulation upper bound.**
`D^{cc}(S ∘ g^n) ≤ D^{dt}(S) · (⌈log₂ |X|⌉ + 1)` for every gadget and every search problem. -/
theorem cklm_trivial_upper_bound {α : Type} (g : X → X → Bool) (R : (Fin n → Bool) → α → Prop)
    (d : ℕ) (h : HasRelDTDepth R d) :
    HasRelCCCost (liftedRelG g R) (d * (Nat.clog 2 (Fintype.card X) + 1)) := by
  obtain ⟨enc, henc⟩ := exists_encoding (X := X)
  obtain ⟨t, hdep, hsolve⟩ := h
  refine ⟨protoOfDTG g enc t, ?_, ?_⟩
  · exact (protoOfDTG_ccCost g enc t).trans (Nat.mul_le_mul_right _ hdep)
  · intro x y
    show R (liftG g x y) ((protoOfDTG g enc t).eval x y)
    rw [protoOfDTG_eval g enc henc]
    exact hsolve _

end Lift

/-! ## Section 2: Decision trees correct below a partial assignment -/

section Trees

variable {n : ℕ}

/-- The decision tree `T` answers the search problem `Rel` correctly on every input `z` that agrees
with `ρ` outside the free coordinates `J`. -/
def CorrectOn {α : Type} (Rel : (Fin n → Bool) → α → Prop) (T : QueryDT n α)
    (ρ : Fin n → Bool) (J : Finset (Fin n)) : Prop :=
  ∀ z : Fin n → Bool, (∀ i ∉ J, z i = ρ i) → Rel z (T.eval z)

/-- **Querying a block of coordinates (multiplicative form).** If for every filling `τ` of the
coordinates `I` there is a tree correct below `τ` on `J \ I` with `Q^{depth} ≤ W`, then querying
`I` one coordinate at a time yields a tree correct below `ρ` on `J` with
`Q^{depth} ≤ Q^{|I|} W` (for `Q ≥ 1`). -/
theorem query_block {α : Type} (Rel : (Fin n → Bool) → α → Prop) (Q : ℝ) (hQ : 1 ≤ Q) (W : ℝ) :
    ∀ (I J : Finset (Fin n)) (ρ : Fin n → Bool), I ⊆ J →
      (∀ τ : Fin n → Bool, (∀ i ∉ I, τ i = ρ i) →
        ∃ T : QueryDT n α, CorrectOn Rel T τ (J \ I) ∧ Q ^ dtDepth T ≤ W) →
      ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ Q ^ dtDepth T ≤ Q ^ I.card * W := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro J ρ _ h
    obtain ⟨T, hT, hd⟩ := h ρ (fun _ _ => rfl)
    refine ⟨T, ?_, by simpa using hd⟩
    simpa using hT
  | insert a I₀ ha ih =>
    intro J ρ hIJ h
    have hT : ∀ v : Bool, ∃ T : QueryDT n α,
        CorrectOn Rel T (Function.update ρ a v) (J.erase a) ∧
          Q ^ dtDepth T ≤ Q ^ I₀.card * W := by
      intro v
      apply ih (J.erase a) (Function.update ρ a v)
      · intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hi), hIJ (Finset.mem_insert_of_mem hi)⟩
      · intro τ hτ
        obtain ⟨T, hT, hd⟩ := h τ (fun i hi => by
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a I₀)
          have hiI : i ∉ I₀ := fun h => hi (Finset.mem_insert_of_mem h)
          rw [hτ i hiI, Function.update_of_ne hia])
        refine ⟨T, ?_, hd⟩
        have hJ : J.erase a \ I₀ = J \ insert a I₀ := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          tauto
        rw [hJ]
        exact hT
    choose T hT hd using hT
    refine ⟨.branch a T, ?_, ?_⟩
    · intro z hz
      show Rel z ((T (z a)).eval z)
      apply hT (z a) z
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp
      · rw [Function.update_of_ne hia]
        exact hz i (fun h => hi (Finset.mem_erase.mpr ⟨hia, h⟩))
    · simp only [dtDepth]
      rw [Finset.card_insert_of_notMem ha, pow_succ, pow_succ]
      have h0 := hd false
      have h1 := hd true
      have hQ0 : (0 : ℝ) ≤ Q := by linarith
      rcases le_total (dtDepth (T false)) (dtDepth (T true)) with hle | hle
      · rw [max_eq_right hle]
        exact mul_le_mul_of_nonneg_right h1 hQ0 |>.trans (by ring_nf; exact le_refl _)
      · rw [max_eq_left hle]
        exact mul_le_mul_of_nonneg_right h0 hQ0 |>.trans (by ring_nf; exact le_refl _)

end Trees

/-! ## Section 3: Parameters and the simulation invariant -/

section Sim

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {n : ℕ}

/-- **Simulation parameters** for a square gadget `g` on `n` coordinates: two-sided Fourier
pseudorandomness with constant `L`, per-block density `D`, accuracy `E`, and per-query gain `Q`,
subject to `L E² 2^{n+1} ≤ D²` (good filter with slack up to `2^{n+1}`), `8n ≤ E`, `Q ≥ 1`, and
`8 D Q ≤ |X|` (each fixed block gains a factor `|X| / (2D) ≥ 4Q`). -/
structure CKLMParams (g : X → X → Bool) (n : ℕ) (L : ℝ) (D E : ℕ) (Q : ℝ) : Prop where
  fourier : HasFourierPR g L
  L_nonneg : 0 ≤ L
  D_pos : 0 < D
  E_pos : 0 < E
  par : L * (E : ℝ) ^ 2 * 2 ^ (n + 1) ≤ (D : ℝ) ^ 2
  E_ge : 8 * n ≤ E
  Q_ge : 1 ≤ Q
  gain : 8 * (D : ℝ) * Q ≤ Fintype.card X

/-- Simulation parameters are symmetric under transposing the gadget. -/
theorem CKLMParams.flip {g : X → X → Bool} {L : ℝ} {D E : ℕ} {Q : ℝ}
    (h : CKLMParams g n L D E Q) : CKLMParams (flip g) n L D E Q :=
  { h with fourier := h.fourier.flip }

/-- The density condition with no slack, implied by the parameters. -/
theorem CKLMParams.par_one {g : X → X → Bool} {L : ℝ} {D E : ℕ} {Q : ℝ}
    (h : CKLMParams g n L D E Q) : L * (E : ℝ) ^ 2 * ((1 : ℕ) * (1 : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have h0 : 0 ≤ L * (E : ℝ) ^ 2 := mul_nonneg h.L_nonneg (by positivity)
  push_cast
  nlinarith [h.par]

/-- The per-block density is at most the block domain size. -/
theorem CKLMParams.D_le {g : X → X → Bool} {L : ℝ} {D E : ℕ} {Q : ℝ}
    (h : CKLMParams g n L D E Q) : D ≤ Fintype.card X := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have : (D : ℝ) ≤ Fintype.card X := by nlinarith [h.gain, h.Q_ge]
  exact_mod_cast this

/-- The simulation invariant for a rectangle `R × O` (one side `R` possibly carrying density
slack `cR`, the other side `O` exactly dense):
* both sides are nonempty and blockwise `D`-dense on the free coordinates `J`;
* every pair of the rectangle realizes the partial assignment `ρ` outside `J`;
* each side is fixed outside its own ambient set (`UR`, `UO`), which contains `J`;
* the deficiency factors `ΔR`, `ΔO` bound the size loss: `|X|^{|U|} ≤ |side| · Δ`. -/
structure SimInv (g : X → X → Bool) (D cR : ℕ) (R O : Finset (Fin n → X))
    (J UR UO : Finset (Fin n)) (ρ : Fin n → Bool) (ΔR ΔO : ℝ) : Prop where
  Rne : R.Nonempty
  One : O.Nonempty
  Rdense : DenseOn J D cR R
  Odense : DenseOn J D 1 O
  cons : ∀ x ∈ R, ∀ y ∈ O, ∀ i ∉ J, g (x i) (y i) = ρ i
  JR : J ⊆ UR
  JO : J ⊆ UO
  agR : AgreeOutside UR R
  agO : AgreeOutside UO O
  szR : (Fintype.card X : ℝ) ^ UR.card ≤ R.card * ΔR
  szO : (Fintype.card X : ℝ) ^ UO.card ≤ O.card * ΔO

/-- Exactly dense invariants are symmetric: swap the sides and transpose the gadget. -/
theorem SimInv.swap {g : X → X → Bool} {D : ℕ} {R O : Finset (Fin n → X)}
    {J UR UO : Finset (Fin n)} {ρ : Fin n → Bool} {ΔR ΔO : ℝ}
    (h : SimInv g D 1 R O J UR UO ρ ΔR ΔO) : SimInv (flip g) D 1 O R J UO UR ρ ΔO ΔR where
  Rne := h.One
  One := h.Rne
  Rdense := h.Odense
  Odense := h.Rdense
  cons := fun y hy x hx i hi => h.cons x hx y hy i hi
  JR := h.JO
  JO := h.JR
  agR := h.agO
  agO := h.agR
  szR := h.szO
  szO := h.szR

/-- The deficiency factors of an invariant are at least `1`. -/
theorem SimInv.one_le {g : X → X → Bool} {D cR : ℕ} {R O : Finset (Fin n → X)}
    {J UR UO : Finset (Fin n)} {ρ : Fin n → Bool} {ΔR ΔO : ℝ}
    (h : SimInv g D cR R O J UR UO ρ ΔR ΔO) : 1 ≤ ΔR ∧ 1 ≤ ΔO :=
  ⟨one_le_deficiency h.Rne h.agR h.szR, one_le_deficiency h.One h.agO h.szO⟩

/-- **Deficiency accounting for one restoration step.** Passing to the good part `Rg` (at least
half of `R`) and then to a heavy fiber on `I` gives the deficiency factor
`2 ΔR (D / |X|)^{|I|}` on the remaining ambient set `UR \ I`. -/
theorem restore_deficit {D : ℕ} {R Rg : Finset (Fin n → X)} {I UR : Finset (Fin n)} {ΔR : ℝ}
    (x₀ : Fin n → X) (hIU : I ⊆ UR) (hsz : (Fintype.card X : ℝ) ^ UR.card ≤ R.card * ΔR)
    (hΔ : 0 ≤ ΔR) (hRg : R.card ≤ 2 * Rg.card) (hheavy : Rg.card < fibc I Rg x₀ * D ^ I.card) :
    (Fintype.card X : ℝ) ^ (UR \ I).card ≤
      (fiberOn I Rg x₀).card * (2 * ΔR * ((D : ℝ) / Fintype.card X) ^ I.card) := by
  have hNpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hNI : (0 : ℝ) < (Fintype.card X : ℝ) ^ I.card := by positivity
  have hsplit := pow_card_split (Fintype.card X : ℝ) hIU
  have hRgR : (R.card : ℝ) ≤ 2 * Rg.card := by exact_mod_cast hRg
  have hheavyR : (Rg.card : ℝ) ≤ (fiberOn I Rg x₀).card * (D : ℝ) ^ I.card := by
    exact_mod_cast hheavy.le
  have h1 : (Fintype.card X : ℝ) ^ (UR \ I).card * (Fintype.card X : ℝ) ^ I.card ≤
      ((fiberOn I Rg x₀).card * (2 * ΔR * ((D : ℝ) / Fintype.card X) ^ I.card)) *
        (Fintype.card X : ℝ) ^ I.card := by
    rw [← hsplit]
    calc (Fintype.card X : ℝ) ^ UR.card ≤ R.card * ΔR := hsz
      _ ≤ (2 * Rg.card) * ΔR := mul_le_mul_of_nonneg_right hRgR hΔ
      _ ≤ (2 * ((fiberOn I Rg x₀).card * (D : ℝ) ^ I.card)) * ΔR := by gcongr
      _ = _ := by rw [div_pow]; field_simp
  exact le_of_mul_le_mul_right h1 hNI

/-- The per-query gain inequality `4 (2 Q D / |X|)^s ≤ 1` for `s ≥ 1`. -/
theorem gain_pow_le {D : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (hgain : 8 * (D : ℝ) * Q ≤ Fintype.card X)
    (s : ℕ) (hs : 1 ≤ s) : 4 * (2 * Q * ((D : ℝ) / Fintype.card X)) ^ s ≤ 1 := by
  have hNpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  set t : ℝ := 2 * Q * ((D : ℝ) / Fintype.card X) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ≤ 1 / 4 := by
    rw [ht, mul_div_assoc', div_le_iff₀ hNpos]
    nlinarith
  have hts : t ^ s ≤ t := pow_le_of_le_one ht0 (by linarith) (by omega)
  linarith

/-! ## Section 4: The restoration cascade -/

/-- **Restoration cascade.** Start from a rectangle whose side `R` has slack `1 ≤ cR ≤ 2^{n+1}`
and whose side `O` is exactly dense. Repeatedly (i) pass to the good half of the side being
restored, (ii) if it is still not dense, fix its maximally violated block set `I`, query `z_I`,
and filter the other side to the pairs consistent with `z_I`, then swap roles (transposing the
gadget). Every query of `|I|` coordinates multiplies the potential `Δ_R Δ_O` by at most
`Q^{-|I|}`, so whenever settled rectangles can be finished with `Q^{depth} ≤ Δ_R' Δ_O' W`, the
cascade finishes with `Q^{depth} ≤ 2 Δ_R Δ_O W`. -/
theorem cascade {α : Type} (Rel : (Fin n → Bool) → α → Prop) (L : ℝ) (D E : ℕ) (Q Wt : ℝ)
    (hWt : 0 ≤ Wt) :
    ∀ (k : ℕ) (g : X → X → Bool), CKLMParams g n L D E Q →
      ∀ (cR : ℕ) (R O : Finset (Fin n → X)) (J UR UO : Finset (Fin n)) (ρ : Fin n → Bool)
        (ΔR ΔO : ℝ), J.card ≤ k → 1 ≤ cR → cR ≤ 2 ^ (n + 1) →
        SimInv g D cR R O J UR UO ρ ΔR ΔO →
        (∀ (R' O' : Finset (Fin n → X)) (J' UR' UO' : Finset (Fin n)) (ρ' : Fin n → Bool)
            (ΔR' ΔO' : ℝ), R' ⊆ R → O' ⊆ O → SimInv g D 1 R' O' J' UR' UO' ρ' ΔR' ΔO' →
            ∃ T : QueryDT n α, CorrectOn Rel T ρ' J' ∧ Q ^ dtDepth T ≤ ΔR' * ΔO' * Wt) →
        ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ Q ^ dtDepth T ≤ 2 * (ΔR * ΔO) * Wt := by
  intro k
  induction k with
  | zero =>
    intro g hP cR R O J UR UO ρ ΔR ΔO hJ hcR1 _ hinv hcont
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJe
    have hRd : DenseOn (∅ : Finset (Fin n)) D 1 R := denseOn_empty_coords D 1 le_rfl R
    have hset : SimInv g D 1 R O ∅ UR UO ρ ΔR ΔO := { hinv with Rdense := hRd }
    obtain ⟨T, hT, hd⟩ := hcont R O ∅ UR UO ρ ΔR ΔO subset_rfl subset_rfl hset
    obtain ⟨h1, h2⟩ := hinv.one_le
    refine ⟨T, hT, hd.trans ?_⟩
    have : 0 ≤ ΔR * ΔO * Wt := by positivity
    linarith
  | succ k ih =>
    intro g hP cR R O J UR UO ρ ΔR ΔO hJ hcR1 hcR hinv hcont
    obtain ⟨hΔR, hΔO⟩ := hinv.one_le
    have hJn : J.card ≤ n := by
      have := Finset.card_le_univ J
      simpa using this
    have hparR : L * (E : ℝ) ^ 2 * cR ≤ (D : ℝ) ^ 2 := by
      have hc : (cR : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast hcR
      have h0 : 0 ≤ L * (E : ℝ) ^ 2 := mul_nonneg hP.L_nonneg (by positivity)
      calc L * (E : ℝ) ^ 2 * cR ≤ L * (E : ℝ) ^ 2 * 2 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hc h0
        _ ≤ _ := hP.par
    have hm : 8 * J.card ≤ E := le_trans (by omega) hP.E_ge
    have hgood := good_filter g hP.fourier.1 hP.L_nonneg J O R D E cR hP.D_pos hP.E_pos hcR1
      hinv.Rdense hinv.Odense hinv.One hparR hm
    set Rg := goodPart g J O R with hRgdef
    have hRgR : Rg ⊆ R := goodPart_subset g J O R
    have hRgne : Rg.Nonempty := by
      rw [← Finset.card_pos]
      have := hinv.Rne.card_pos
      omega
    rcases max_violation J D Rg hRgne with hdense | ⟨I, hIJ, hIne, x₀, hx₀, hheavy, hR'dense⟩
    · -- The good part is already exactly dense: the rectangle is settled.
      have hset : SimInv g D 1 Rg O J UR UO ρ (2 * ΔR) ΔO :=
        { Rne := hRgne
          One := hinv.One
          Rdense := hdense
          Odense := hinv.Odense
          cons := fun x hx y hy i hi => hinv.cons x (hRgR hx) y hy i hi
          JR := hinv.JR
          JO := hinv.JO
          agR := agreeOutside_subset hinv.agR hRgR
          agO := hinv.agO
          szR := by
            have hRg2 : (R.card : ℝ) ≤ 2 * Rg.card := by exact_mod_cast hgood
            calc (Fintype.card X : ℝ) ^ UR.card ≤ R.card * ΔR := hinv.szR
              _ ≤ (2 * Rg.card) * ΔR := mul_le_mul_of_nonneg_right hRg2 (by linarith)
              _ = Rg.card * (2 * ΔR) := by ring
          szO := hinv.szO }
      obtain ⟨T, hT, hd⟩ := hcont Rg O J UR UO ρ (2 * ΔR) ΔO hRgR subset_rfl hset
      exact ⟨T, hT, by linarith⟩
    · -- Fix the maximally violated block set `I`, query it, and recurse with roles swapped.
      set s := I.card with hs
      have hs1 : 1 ≤ s := Finset.card_pos.mpr hIne
      have hsn : s ≤ n := by
        have := Finset.card_le_univ I
        simpa using this
      have hIU : I ⊆ UR := hIJ.trans hinv.JR
      set F := fiberOn I Rg x₀ with hF
      have hagF : AgreeOutside (UR \ I) F :=
        agreeOutside_fiberOn (agreeOutside_subset hinv.agR hRgR) x₀
      set ΔR' : ℝ := 2 * ΔR * ((D : ℝ) / Fintype.card X) ^ s with hΔR'
      have hszR' : (Fintype.card X : ℝ) ^ (UR \ I).card ≤ F.card * ΔR' :=
        restore_deficit x₀ hIU hinv.szR (by linarith) hgood hheavy
      have hJI : (J \ I).card ≤ k := by
        rw [Finset.card_sdiff_of_subset hIJ]
        omega
      have hx₀F : x₀ ∈ F := self_mem_fiberOn I hx₀
      have hgoodx : 2 * goodSum g J O x₀ ≤ O.card := (Finset.mem_filter.mp hx₀).2
      have hW : ∀ τ : Fin n → Bool, (∀ i ∉ I, τ i = ρ i) →
          ∃ T : QueryDT n α, CorrectOn Rel T τ (J \ I) ∧
            Q ^ dtDepth T ≤ 2 * ((ΔO * 2 ^ (s + 1)) * ΔR') * Wt := by
        intro τ hτ
        set O' := sliceOn g I τ O x₀ with hO'
        have hhit : O.card ≤ 2 ^ (s + 1) * O'.card := good_hits g J I hIJ O x₀ hgoodx τ
        have hO'sub : O' ⊆ O := sliceOn_subset g I τ O x₀
        have hO'ne : O'.Nonempty := by
          rw [← Finset.card_pos]
          have h1 := hinv.One.card_pos
          by_contra h0
          have : O'.card = 0 := by omega
          rw [this, mul_zero] at hhit
          omega
        have hnew : SimInv (flip g) D (2 ^ (s + 1)) O' F (J \ I) UO (UR \ I) τ
            (ΔO * 2 ^ (s + 1)) ΔR' :=
          { Rne := hO'ne
            One := ⟨x₀, hx₀F⟩
            Rdense := by
              have h := denseOn_of_subset
                (denseOn_anti (J' := J \ I) hinv.Odense Finset.sdiff_subset) hO'sub hhit
              simpa using h
            Odense := hR'dense
            cons := by
              intro y hy x hx i hi
              show g (x i) (y i) = τ i
              have hxRg : x ∈ Rg := fiberOn_subset I Rg x₀ hx
              have hxI : ∀ j ∈ I, x j = x₀ j := ((mem_fiberOn I Rg x₀ x).mp hx).2
              by_cases hiI : i ∈ I
              · rw [hxI i hiI]
                exact ((mem_sliceOn g I τ O x₀ y).mp hy).2 i hiI
              · have hiJ : i ∉ J := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiI⟩)
                rw [hinv.cons x (hRgR hxRg) y (hO'sub hy) i hiJ, hτ i hiI]
            JR := Finset.sdiff_subset.trans hinv.JO
            JO := Finset.sdiff_subset_sdiff hinv.JR le_rfl
            agR := agreeOutside_subset hinv.agO hO'sub
            agO := hagF
            szR := by
              have hhitR : (O.card : ℝ) ≤ 2 ^ (s + 1) * O'.card := by exact_mod_cast hhit
              calc (Fintype.card X : ℝ) ^ UO.card ≤ O.card * ΔO := hinv.szO
                _ ≤ (2 ^ (s + 1) * O'.card) * ΔO := mul_le_mul_of_nonneg_right hhitR (by linarith)
                _ = O'.card * (ΔO * 2 ^ (s + 1)) := by ring
            szO := hszR' }
        have hcont' : ∀ (O'' R'' : Finset (Fin n → X)) (J'' UO'' UR'' : Finset (Fin n))
            (ρ'' : Fin n → Bool) (ΔO'' ΔR'' : ℝ), O'' ⊆ O' → R'' ⊆ F →
            SimInv (flip g) D 1 O'' R'' J'' UO'' UR'' ρ'' ΔO'' ΔR'' →
            ∃ T : QueryDT n α, CorrectOn Rel T ρ'' J'' ∧ Q ^ dtDepth T ≤ ΔO'' * ΔR'' * Wt := by
          intro O'' R'' J'' UO'' UR'' ρ'' ΔO'' ΔR'' hO'' hR'' hinv''
          obtain ⟨T, hT, hd⟩ := hcont R'' O'' J'' UR'' UO'' ρ'' ΔR'' ΔO''
            ((hR''.trans (fiberOn_subset I Rg x₀)).trans hRgR) (hO''.trans hO'sub) hinv''.swap
          exact ⟨T, hT, by rw [mul_comm ΔO'' ΔR'']; exact hd⟩
        have hslack : 2 ^ (s + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact ih (flip g) hP.flip (2 ^ (s + 1)) O' F (J \ I) UO (UR \ I) τ (ΔO * 2 ^ (s + 1)) ΔR'
          hJI Nat.one_le_two_pow hslack hnew hcont'
      obtain ⟨T, hT, hd⟩ := query_block Rel Q hP.Q_ge _ I J ρ hIJ hW
      refine ⟨T, hT, hd.trans ?_⟩
      have hQ0 : 0 ≤ Q := by linarith [hP.Q_ge]
      have hg := gain_pow_le hQ0 hP.gain s hs1
      have hpot : 0 ≤ 2 * (ΔR * ΔO) * Wt := by positivity
      calc Q ^ I.card * (2 * ((ΔO * 2 ^ (s + 1)) * ΔR') * Wt)
          = (4 * (2 * Q * ((D : ℝ) / Fintype.card X)) ^ s) * (2 * (ΔR * ΔO) * Wt) := by
            rw [← hs, hΔR', mul_pow, mul_pow, pow_succ]
            ring
        _ ≤ 1 * (2 * (ΔR * ΔO) * Wt) := mul_le_mul_of_nonneg_right hg hpot
        _ = 2 * (ΔR * ΔO) * Wt := one_mul _

/-! ## Section 5: Simulating a protocol -/

/-- **Top-down protocol simulation (`cklmSimulate`).** If a protocol `P` solves the lifted search
problem on a settled rectangle `A × B` below `ρ`, there is a decision tree correct below `ρ` on
the free coordinates with `Q^{depth} ≤ Δ_A Δ_B 4^{cost(P)}`. -/
theorem simulate {α : Type} (Rel : (Fin n → Bool) → α → Prop) (g : X → X → Bool) (L : ℝ)
    (D E : ℕ) (Q : ℝ) (hprm : CKLMParams g n L D E Q) :
    ∀ (P : DetCommProtocol (Fin n → X) (Fin n → X) α) (A B : Finset (Fin n → X))
      (J UA UB : Finset (Fin n)) (ρ : Fin n → Bool) (ΔA ΔB : ℝ),
      SimInv g D 1 A B J UA UB ρ ΔA ΔB →
      (∀ x ∈ A, ∀ y ∈ B, Rel (liftG g x y) (P.eval x y)) →
      ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ Q ^ dtDepth T ≤ ΔA * ΔB * 4 ^ P.ccCost
  | .leaf o, A, B, J, UA, UB, ρ, ΔA, ΔB, hinv, hP => by
    obtain ⟨hΔA, hΔB⟩ := hinv.one_le
    refine ⟨.leaf o, ?_, ?_⟩
    · intro z hz
      have hJn : J.card ≤ n := by
        have := Finset.card_le_univ J
        simpa using this
      obtain ⟨x, hx, y, hy, hxy⟩ := (cklm_pseudorandom_hitting g hprm.fourier.1 hprm.L_nonneg J
        A B D E 1 1 hprm.D_pos hprm.E_pos le_rfl le_rfl hinv.Rdense hinv.Odense hprm.par_one
        (by have := hprm.E_ge; omega) hinv.Rne hinv.One).1 z
      have hlift : liftG g x y = z := by
        funext i
        by_cases hi : i ∈ J
        · exact hxy i hi
        · rw [liftG, hinv.cons x hx y hy i hi, hz i hi]
      have := hP x hx y hy
      rw [hlift] at this
      exact this
    · simp only [dtDepth, pow_zero, DetCommProtocol.ccCost, mul_one]
      nlinarith
  | .alice f l r, A, B, J, UA, UB, ρ, ΔA, ΔB, hinv, hP => by
    obtain ⟨hΔA, hΔB⟩ := hinv.one_le
    have hsplit : (A.filter fun x => f x = true).card + (A.filter fun x => ¬ f x = true).card =
        A.card := Finset.card_filter_add_card_filter_not _
    have hcost : max l.ccCost r.ccCost + 1 = (DetCommProtocol.alice f l r).ccCost := rfl
    have h2n : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have key : ∀ (b : Bool) (sub : DetCommProtocol (Fin n → X) (Fin n → X) α),
        (∀ x, (f x = true ↔ b = true) → (DetCommProtocol.alice f l r).eval x = sub.eval x) →
        (∀ (R' O' : Finset (Fin n → X)) (J' UR' UO' : Finset (Fin n)) (ρ' : Fin n → Bool)
            (ΔR' ΔO' : ℝ), SimInv g D 1 R' O' J' UR' UO' ρ' ΔR' ΔO' →
            (∀ x ∈ R', ∀ y ∈ O', Rel (liftG g x y) (sub.eval x y)) →
            ∃ T : QueryDT n α, CorrectOn Rel T ρ' J' ∧ Q ^ dtDepth T ≤ ΔR' * ΔO' * 4 ^ sub.ccCost) →
        sub.ccCost ≤ max l.ccCost r.ccCost →
        A.card ≤ 2 * (A.filter fun x => (f x = true ↔ b = true)).card →
        ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧
          Q ^ dtDepth T ≤ ΔA * ΔB * 4 ^ (DetCommProtocol.alice f l r).ccCost := by
      intro b sub hsub hsim hsubc hbig
      set Ac := A.filter fun x => (f x = true ↔ b = true) with hAc
      have hAcA : Ac ⊆ A := Finset.filter_subset _ _
      have hinv2 : SimInv g D 2 Ac B J UA UB ρ (2 * ΔA) ΔB :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.Rne.card_pos
            omega
          One := hinv.One
          Rdense := by simpa using denseOn_of_subset hinv.Rdense hAcA hbig
          Odense := hinv.Odense
          cons := fun x hx y hy i hi => hinv.cons x (hAcA hx) y hy i hi
          JR := hinv.JR
          JO := hinv.JO
          agR := agreeOutside_subset hinv.agR hAcA
          agO := hinv.agO
          szR := by
            have hb2 : (A.card : ℝ) ≤ 2 * Ac.card := by exact_mod_cast hbig
            calc (Fintype.card X : ℝ) ^ UA.card ≤ A.card * ΔA := hinv.szR
              _ ≤ (2 * Ac.card) * ΔA := mul_le_mul_of_nonneg_right hb2 (by linarith)
              _ = Ac.card * (2 * ΔA) := by ring
          szO := hinv.szO }
      obtain ⟨T, hT, hd⟩ := cascade Rel L D E Q (4 ^ sub.ccCost) (by positivity) J.card g hprm
        2 Ac B J UA UB ρ (2 * ΔA) ΔB le_rfl (by norm_num) h2n hinv2
        (fun R' O' J' UR' UO' ρ' ΔR' ΔO' hR' hO' hinv' => by
          refine hsim R' O' J' UR' UO' ρ' ΔR' ΔO' hinv' ?_
          intro x hx y hy
          have hxA := hR' hx
          have hfx : (f x = true ↔ b = true) := (Finset.mem_filter.mp hxA).2
          have := hP x (hAcA hxA) y (hO' hy)
          rw [hsub x hfx] at this
          exact this)
      refine ⟨T, hT, hd.trans ?_⟩
      have h4 : (4 : ℝ) ^ sub.ccCost * 4 ≤ 4 ^ (DetCommProtocol.alice f l r).ccCost := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by rw [← hcost]; omega)
      have hp : 0 ≤ ΔA * ΔB := by positivity
      nlinarith
    by_cases hbig : A.card ≤ 2 * (A.filter fun x => f x = true).card
    · refine key true r (fun x hx => ?_) (fun R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2 =>
        simulate Rel g L D E Q hprm r R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2)
        (le_max_right _ _) (by simpa using hbig)
      funext y
      have : f x = true := by simpa using hx
      simp [DetCommProtocol.eval, this]
    · refine key false l (fun x hx => ?_) (fun R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2 =>
        simulate Rel g L D E Q hprm l R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2)
        (le_max_left _ _) ?_
      · funext y
        have : f x = false := by simpa using hx
        simp [DetCommProtocol.eval, this]
      · have : (A.filter fun x => (f x = true ↔ false = true)) =
            (A.filter fun x => ¬ f x = true) := by
          ext x
          simp
        rw [this]
        omega
  | .bob gb l r, A, B, J, UA, UB, ρ, ΔA, ΔB, hinv, hP => by
    obtain ⟨hΔA, hΔB⟩ := hinv.one_le
    have hsplit : (B.filter fun y => gb y = true).card + (B.filter fun y => ¬ gb y = true).card =
        B.card := Finset.card_filter_add_card_filter_not _
    have hcost : max l.ccCost r.ccCost + 1 = (DetCommProtocol.bob gb l r).ccCost := rfl
    have h2n : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsw := hinv.swap
    have key : ∀ (b : Bool) (sub : DetCommProtocol (Fin n → X) (Fin n → X) α),
        (∀ x y, (gb y = true ↔ b = true) → (DetCommProtocol.bob gb l r).eval x y = sub.eval x y) →
        (∀ (R' O' : Finset (Fin n → X)) (J' UR' UO' : Finset (Fin n)) (ρ' : Fin n → Bool)
            (ΔR' ΔO' : ℝ), SimInv g D 1 R' O' J' UR' UO' ρ' ΔR' ΔO' →
            (∀ x ∈ R', ∀ y ∈ O', Rel (liftG g x y) (sub.eval x y)) →
            ∃ T : QueryDT n α, CorrectOn Rel T ρ' J' ∧ Q ^ dtDepth T ≤ ΔR' * ΔO' * 4 ^ sub.ccCost) →
        sub.ccCost ≤ max l.ccCost r.ccCost →
        B.card ≤ 2 * (B.filter fun y => (gb y = true ↔ b = true)).card →
        ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧
          Q ^ dtDepth T ≤ ΔA * ΔB * 4 ^ (DetCommProtocol.bob gb l r).ccCost := by
      intro b sub hsub hsim hsubc hbig
      set Bc := B.filter fun y => (gb y = true ↔ b = true) with hBc
      have hBcB : Bc ⊆ B := Finset.filter_subset _ _
      have hinv2 : SimInv (flip g) D 2 Bc A J UB UA ρ (2 * ΔB) ΔA :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.One.card_pos
            omega
          One := hinv.Rne
          Rdense := by simpa using denseOn_of_subset hinv.Odense hBcB hbig
          Odense := hinv.Rdense
          cons := fun y hy x hx i hi => hsw.cons y (hBcB hy) x hx i hi
          JR := hinv.JO
          JO := hinv.JR
          agR := agreeOutside_subset hinv.agO hBcB
          agO := hinv.agR
          szR := by
            have hb2 : (B.card : ℝ) ≤ 2 * Bc.card := by exact_mod_cast hbig
            calc (Fintype.card X : ℝ) ^ UB.card ≤ B.card * ΔB := hinv.szO
              _ ≤ (2 * Bc.card) * ΔB := mul_le_mul_of_nonneg_right hb2 (by linarith)
              _ = Bc.card * (2 * ΔB) := by ring
          szO := hinv.szR }
      obtain ⟨T, hT, hd⟩ := cascade Rel L D E Q (4 ^ sub.ccCost) (by positivity) J.card (flip g)
        hprm.flip 2 Bc A J UB UA ρ (2 * ΔB) ΔA le_rfl (by norm_num) h2n hinv2
        (fun R' O' J' UR' UO' ρ' ΔR' ΔO' hR' hO' hinv' => by
          obtain ⟨T, hT, hd⟩ := hsim O' R' J' UO' UR' ρ' ΔO' ΔR'
            hinv'.swap (by
              intro x hx y hy
              have hyB := hR' hy
              have hgy : (gb y = true ↔ b = true) := (Finset.mem_filter.mp hyB).2
              have := hP x (hO' hx) y (hBcB hyB)
              rw [hsub x y hgy] at this
              exact this)
          exact ⟨T, hT, by rw [mul_comm ΔR' ΔO']; exact hd⟩)
      refine ⟨T, hT, hd.trans ?_⟩
      have h4 : (4 : ℝ) ^ sub.ccCost * 4 ≤ 4 ^ (DetCommProtocol.bob gb l r).ccCost := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by rw [← hcost]; omega)
      have hp : 0 ≤ ΔA * ΔB := by positivity
      nlinarith
    by_cases hbig : B.card ≤ 2 * (B.filter fun y => gb y = true).card
    · refine key true r (fun x y hy => ?_) (fun R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2 =>
        simulate Rel g L D E Q hprm r R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2)
        (le_max_right _ _) (by simpa using hbig)
      have : gb y = true := by simpa using hy
      simp [DetCommProtocol.eval, this]
    · refine key false l (fun x y hy => ?_) (fun R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2 =>
        simulate Rel g L D E Q hprm l R' O' J' UR' UO' ρ' ΔR' ΔO' h1 h2)
        (le_max_left _ _) ?_
      · have : gb y = false := by simpa using hy
        simp [DetCommProtocol.eval, this]
      · have : (B.filter fun y => (gb y = true ↔ false = true)) =
            (B.filter fun y => ¬ gb y = true) := by
          ext y
          simp
        rw [this]
        omega

/-! ## Section 6: The root rectangle and the main lifting theorem -/

/-- The full cube `X^n` has `|X|^n` points. -/
theorem card_univ_cube : (univ : Finset (Fin n → X)).card = Fintype.card X ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- The root rectangle `X^n × X^n` with every coordinate free satisfies the simulation invariant
with unit deficiency factors, provided `D ≤ |X|`. -/
theorem root_inv (g : X → X → Bool) (D : ℕ) (hDX : D ≤ Fintype.card X) :
    SimInv g D 1 (univ : Finset (Fin n → X)) univ univ univ univ (fun _ => false) 1 1 := by
  have hdense : DenseOn (univ : Finset (Fin n)) D 1 (univ : Finset (Fin n → X)) := by
    intro S _ x _
    have hfib : fibc S (univ : Finset (Fin n → X)) x = Fintype.card X ^ (n - S.card) :=
      card_agreeClass S x
    have hSn : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa using this
    rw [hfib, one_mul, card_univ_cube]
    calc Fintype.card X ^ (n - S.card) * D ^ S.card
        ≤ Fintype.card X ^ (n - S.card) * Fintype.card X ^ S.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDX _)
      _ = Fintype.card X ^ n := by rw [← pow_add, Nat.sub_add_cancel hSn]
  have hne : (univ : Finset (Fin n → X)).Nonempty := Finset.univ_nonempty
  have hsz : (Fintype.card X : ℝ) ^ (univ : Finset (Fin n)).card ≤
      (univ : Finset (Fin n → X)).card * 1 := by
    rw [card_univ_cube, Finset.card_univ, Fintype.card_fin, mul_one]
    push_cast
    exact le_refl _
  exact
    { Rne := hne
      One := hne
      Rdense := hdense
      Odense := hdense
      cons := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      JR := subset_rfl
      JO := subset_rfl
      agR := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      agO := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      szR := hsz
      szO := hsz }

/-- **CKLM deterministic lifting theorem for an arbitrary pseudorandom gadget
(`cklm_deterministic_lifting`).** Let `g : X → X → Bool` satisfy the simulation parameters
`CKLMParams g n L D E Q` (two-sided spectral bound `L`, `L E² 2^{n+1} ≤ D²`, `8n ≤ E`,
`8 D Q ≤ |X|`). If the composed search problem `S ∘ g^n` has a deterministic protocol of cost
`c`, then `S` has a decision tree `T` with `Q^{depth(T)} ≤ 4^c`. -/
theorem cklm_deterministic_lifting {α : Type} (Rel : (Fin n → Bool) → α → Prop)
    (g : X → X → Bool) (L : ℝ) (D E : ℕ) (Q : ℝ) (hprm : CKLMParams g n L D E Q) (c : ℕ)
    (h : HasRelCCCost (liftedRelG g Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ Q ^ dtDepth T ≤ 4 ^ c := by
  obtain ⟨P, hcost, hsolve⟩ := h
  obtain ⟨T, hT, hd⟩ := simulate Rel g L D E Q hprm P univ univ univ univ univ (fun _ => false)
    1 1 (root_inv g D hprm.D_le) (fun x _ y _ => hsolve x y)
  refine ⟨T, fun z => hT z (fun i hi => absurd (Finset.mem_univ i) hi), ?_⟩
  calc Q ^ dtDepth T ≤ 1 * 1 * 4 ^ P.ccCost := hd
    _ = 4 ^ P.ccCost := by ring
    _ ≤ 4 ^ c := pow_le_pow_right₀ (by norm_num) hcost

/-- **Lifting in bits (`cklm_lifting_bits`).** If additionally `2^q ≤ Q`, then every cost-`c`
protocol for `S ∘ g^n` yields a decision tree for `S` with `q · depth ≤ 2c`, i.e.
`D^{dt}(S) · q ≤ 2 · D^{cc}(S ∘ g^n)`. -/
theorem cklm_lifting_bits {α : Type} (Rel : (Fin n → Bool) → α → Prop) (g : X → X → Bool)
    (L : ℝ) (D E : ℕ) (Q : ℝ) (hprm : CKLMParams g n L D E Q) (q : ℕ) (hq : (2 : ℝ) ^ q ≤ Q)
    (c : ℕ) (h : HasRelCCCost (liftedRelG g Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ q * dtDepth T ≤ 2 * c := by
  obtain ⟨T, hT, hd⟩ := cklm_deterministic_lifting Rel g L D E Q hprm c h
  refine ⟨T, hT, ?_⟩
  have h1 : (2 : ℝ) ^ (q * dtDepth T) ≤ 2 ^ (2 * c) := by
    calc (2 : ℝ) ^ (q * dtDepth T) = ((2 : ℝ) ^ q) ^ dtDepth T := by rw [pow_mul]
      _ ≤ Q ^ dtDepth T := pow_le_pow_left₀ (by positivity) hq _
      _ ≤ 4 ^ c := hd
      _ = 2 ^ (2 * c) := by rw [pow_mul]; norm_num
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1

/-- **Two-sided form.** Under the simulation parameters with `2^q ≤ Q`:
`D^{cc}(S ∘ g^n) ≤ D^{dt}(S) · (⌈log₂ |X|⌉ + 1)` and `q · D^{dt}(S) ≤ 2 · D^{cc}(S ∘ g^n)`. -/
theorem cklm_lifting_two_sided {α : Type} (Rel : (Fin n → Bool) → α → Prop) (g : X → X → Bool)
    (L : ℝ) (D E : ℕ) (Q : ℝ) (hprm : CKLMParams g n L D E Q) (q : ℕ) (hq : (2 : ℝ) ^ q ≤ Q) :
    (∀ t, HasRelDTDepth Rel t →
      HasRelCCCost (liftedRelG g Rel) (t * (Nat.clog 2 (Fintype.card X) + 1))) ∧
    (∀ c, HasRelCCCost (liftedRelG g Rel) c →
      ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ q * dtDepth T ≤ 2 * c) :=
  ⟨fun t ht => cklm_trivial_upper_bound g Rel t ht,
    fun c hc => cklm_lifting_bits Rel g L D E Q hprm q hq c hc⟩

end Sim

/-! ## Section 7: Instantiation to the inner-product gadget `IP_b` -/

section IP

variable {n : ℕ}

/-- **Simulation parameters for `IP_b`.** With `L = 2^b`, `D = 2^d`, `E = 2^m`, `Q = 2^q`, the
parameters hold whenever `8n ≤ 2^m`, `b + 2m + n + 1 ≤ 2d`, and `q + d + 3 ≤ b`. -/
theorem ip_cklm_params (b d m q : ℕ) (hm : 8 * n ≤ 2 ^ m) (hpar : b + 2 * m + n + 1 ≤ 2 * d)
    (hq : q + d + 3 ≤ b) :
    CKLMParams (ipGadget b) n ((2 : ℝ) ^ b) (2 ^ d) (2 ^ m) ((2 : ℝ) ^ q) where
  fourier := ip_hasFourierPR b
  L_nonneg := by positivity
  D_pos := by positivity
  E_pos := by positivity
  par := by
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  E_ge := hm
  Q_ge := one_le_pow₀ (by norm_num)
  gain := by
    rw [card_block]
    push_cast
    have h : (8 : ℝ) * 2 ^ d * 2 ^ q = 2 ^ (3 + d + q) := by
      rw [pow_add, pow_add]
      norm_num
    rw [h]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Deterministic lifting with `IP_b` (`ip_cklm_lifting`).** If `8n ≤ 2^m` and
`b ≥ 2n + 4m + 16`, then every cost-`c` protocol for `S ∘ IP_b^n` yields a decision tree for `S`
with `b · depth ≤ 8c`, i.e. `D^{dt}(S) · b ≤ 8 · D^{cc}(S ∘ IP_b^n)`. -/
theorem ip_cklm_lifting {α : Type} (Rel : (Fin n → Bool) → α → Prop) (b m c : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedRelG (ipGadget b) Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ b * dtDepth T ≤ 8 * c := by
  obtain ⟨d, hd⟩ : ∃ d, d = (b + 2 * m + n + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = b - d - 3 := ⟨_, rfl⟩
  have hprm := ip_cklm_params (n := n) b d m q hm (by omega) (by omega)
  obtain ⟨T, hT, hdT⟩ := cklm_lifting_bits Rel (ipGadget b) _ _ _ _ hprm q le_rfl c h
  refine ⟨T, hT, ?_⟩
  have h4 : b ≤ 4 * q := by omega
  calc b * dtDepth T ≤ 4 * q * dtDepth T := Nat.mul_le_mul_right _ h4
    _ = 4 * (q * dtDepth T) := by ring
    _ ≤ 4 * (2 * c) := Nat.mul_le_mul_left _ hdT
    _ = 8 * c := by ring

/-- **Tightness for `IP_b` (`ip_cklm_two_sided`).** For `8n ≤ 2^m` and `b ≥ 2n + 4m + 16`,
`D^{cc}(S ∘ IP_b^n) = Θ(D^{dt}(S) · b)`: a depth-`t` decision tree gives a protocol of cost
`t (b + 1)`, and a cost-`c` protocol gives a decision tree of depth `t` with `t b ≤ 8c`. -/
theorem ip_cklm_two_sided {α : Type} (Rel : (Fin n → Bool) → α → Prop) (b m : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b) :
    (∀ t, HasRelDTDepth Rel t → HasRelCCCost (liftedRelG (ipGadget b) Rel) (t * (b + 1))) ∧
    (∀ c, HasRelCCCost (liftedRelG (ipGadget b) Rel) c →
      ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ b * dtDepth T ≤ 8 * c) := by
  refine ⟨fun t ht => ?_, fun c hc => ip_cklm_lifting Rel b m c hm hb hc⟩
  have h := cklm_trivial_upper_bound (ipGadget b) Rel t ht
  rwa [card_block, Nat.clog_pow 2 b (by norm_num)] at h

end IP

/-! ## Section 8: Instantiation to the Paley gadget over `ZMod p` -/

section Paley

variable {n : ℕ} (p : ℕ) [Fact p.Prime]

/-- **Simulation parameters for the Paley gadget.** With `L = 4p`, `E = 2^m`, `Q = 2^q`, any
density `D > 0` with `4p (2^m)² 2^{n+1} ≤ D²` and `8 D 2^q ≤ p` works (and `8n ≤ 2^m`). -/
theorem paley_cklm_params (hp2 : p ≠ 2) (D m q : ℕ) (hm : 8 * n ≤ 2 ^ m) (hD : 0 < D)
    (hpar : 4 * p * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ D ^ 2) (hgain : 8 * D * 2 ^ q ≤ p) :
    CKLMParams (paleyGadget p) n (4 * (p : ℝ)) D (2 ^ m) ((2 : ℝ) ^ q) where
  fourier := paley_hasFourierPR p hp2
  L_nonneg := by positivity
  D_pos := hD
  E_pos := by positivity
  par := by exact_mod_cast hpar
  E_ge := hm
  Q_ge := one_le_pow₀ (by norm_num)
  gain := by
    rw [ZMod.card]
    exact_mod_cast hgain

/-- **Choice of density for a large prime.** If `p ≥ 2^{2q + 2m + n + 11}`, the density
`D = ⌊p / (8 · 2^q)⌋` satisfies both Paley parameter inequalities. -/
theorem paley_params_exist (q m : ℕ) (hp : 2 ^ (2 * q + 2 * m + n + 11) ≤ p) :
    ∃ D : ℕ, 0 < D ∧ 4 * p * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ D ^ 2 ∧ 8 * D * 2 ^ q ≤ p := by
  set K := 8 * 2 ^ q with hK
  have hKpos : 0 < K := by positivity
  refine ⟨p / K, ?_, ?_, ?_⟩
  · have h2K : 2 * K ≤ p := by
      refine le_trans ?_ hp
      rw [hK, show 2 * (8 * 2 ^ q) = 2 ^ (q + 4) by ring]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : p < K * (p / K + 1) := Nat.lt_mul_div_succ p hKpos
    rcases Nat.eq_zero_or_pos (p / K) with h0 | h0
    · rw [h0] at hlt
      omega
    · exact h0
  · have h2K : 2 * K ≤ p := by
      refine le_trans ?_ hp
      rw [hK, show 2 * (8 * 2 ^ q) = 2 ^ (q + 4) by ring]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : p < K * (p / K + 1) := Nat.lt_mul_div_succ p hKpos
    have hmul : p ≤ 2 * (K * (p / K)) := by
      have : K * (p / K + 1) = K * (p / K) + K := by ring
      omega
    have hsq : p * p ≤ (2 * K) ^ 2 * (p / K) ^ 2 := by
      have := Nat.mul_le_mul hmul hmul
      calc p * p ≤ 2 * (K * (p / K)) * (2 * (K * (p / K))) := this
        _ = (2 * K) ^ 2 * (p / K) ^ 2 := by ring
    have hpp : p * 2 ^ (2 * q + 2 * m + n + 11) ≤ p * p := Nat.mul_le_mul_left _ hp
    have heq : p * 2 ^ (2 * q + 2 * m + n + 11) = (2 * K) ^ 2 * (4 * p * (2 ^ m) ^ 2 * 2 ^ (n + 1)) := by
      rw [hK]
      ring
    have hfin : (2 * K) ^ 2 * (4 * p * (2 ^ m) ^ 2 * 2 ^ (n + 1)) ≤ (2 * K) ^ 2 * (p / K) ^ 2 := by
      rw [← heq]
      exact hpp.trans hsq
    exact Nat.le_of_mul_le_mul_left hfin (by positivity)
  · have := Nat.div_mul_le_self p K
    calc 8 * (p / K) * 2 ^ q = p / K * K := by rw [hK]; ring
      _ ≤ p := this

/-- **Deterministic lifting with the Paley gadget (`paley_cklm_lifting_of_large_prime`).** For
every odd prime `p ≥ 2^{2q + 2m + n + 11}` with `8n ≤ 2^m`, every cost-`c` protocol for
`S ∘ Paley_p^n` yields a decision tree for `S` with `q · depth ≤ 2c`. This is the same abstract
theorem `cklm_deterministic_lifting` as for `IP_b`, instantiated through the Jacobi-sum spectral
bound `RowBound (paleyGadget p) (4p)`. -/
theorem paley_cklm_lifting_of_large_prime {α : Type} (hp2 : p ≠ 2)
    (Rel : (Fin n → Bool) → α → Prop) (q m c : ℕ) (hm : 8 * n ≤ 2 ^ m)
    (hp : 2 ^ (2 * q + 2 * m + n + 11) ≤ p)
    (h : HasRelCCCost (liftedRelG (paleyGadget p) Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ q * dtDepth T ≤ 2 * c := by
  obtain ⟨D, hD, hpar, hgain⟩ := paley_params_exist (n := n) p q m hp
  have hprm := paley_cklm_params (n := n) p hp2 D m q hm hD hpar hgain
  exact cklm_lifting_bits Rel (paleyGadget p) _ _ _ _ hprm q le_rfl c h

end Paley

end PNP.CKLMSimulationLiftingTheorem
