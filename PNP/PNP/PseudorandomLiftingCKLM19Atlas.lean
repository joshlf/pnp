/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKLMSimulationLiftingTheorem
import PNP.GPWQueryToCommLiftingTheorem
import PNP.CriticalBlockSensitivityCore

/-!
# Atlas: Simulation Theorems via Pseudorandom Properties (Chattopadhyay–Koucký–Loff–Mukhopadhyay)

This capstone module bundles the formalization of the gadget-generic deterministic lifting
framework of Chattopadhyay, Koucký, Loff, and Mukhopadhyay (*Comput. Complex.* 28(4):617–659,
2019) and connects it to the published lifting and block-sensitivity modules.

1. **Abstract pseudorandom gadgets** (`PNP.CKLMPseudorandomGadgetCore`): discrepancy, hitting,
   spectral row bounds, and blockwise uniformity/hitting predicates for an arbitrary gadget.
2. **Two pseudorandom families and one counterexample:** `IP_b` (`L = 2^b`, `disc ≤ 2^{-b/2}`),
   the Paley gadget over `ZMod p` (`L = 4p`, `disc² ≤ 4/p`), and the equality gadget `EQ_b`,
   which misses an output on a `1/2 × 1/2` rectangle and has discrepancy at least `1/4`.
3. **Gadget-independent engine** (`PNP.CKLMUniformityAndHittingCore`): tensorized spectral
   bounds, density restoration with the fixed-coordinate bound, two-sided alternating
   restoration, and the abstract hitting / near-uniformity theorem.
4. **Universal deterministic lifting** (`PNP.CKLMSimulationLiftingTheorem`): one theorem for every
   gadget satisfying `CKLMParams`, instantiated to `IP_b` and to the Paley gadget.
5. **Bridges proved here.**
   * *Necessity of pseudorandomness:* for the dictator gadget `g(x, y) = x`, the parity
     (Tseitin dipole) search problem has decision-tree depth `k` but its composition has a
     one-bit protocol (`dictator_lifting_fails`).
   * *Critical block sensitivity:* lifted communication bounds critical block sensitivity,
     `q · cbs(S) ≤ 2 · D^{cc}(S ∘ g^n)` (`cklm_cbs_bound`); for the Tseitin dipole composed with
     `IP_b` this gives `b · k ≤ 8 · D^{cc}` (`ip_tseitin_dipole_lower_bound`).
   * *Comparison with the indexing gadget:* the same search problem satisfies both the
     Göös–Pitassi–Watson bound for `Ind_m` and the bound for `IP_b`
     (`gpw_and_cklm_common_cbs_bound`).

## Scope caveats

- **Block length.** The hitting theorem (`cklm_pseudorandom_hitting`) holds at logarithmic block
  length: for `IP_b` with min-entropy rate `3/4`, `b ≥ 4 ⌈log₂(4|I|)⌉` suffices. The simulation
  theorem as formalized requires linear block length (`b ≥ 2n + 4m + 16` for `IP_b`,
  `log₂ p ≥ 2q + 2m + n + 11` for Paley), because the restoration step absorbs density slack up
  to `2^{n+1}` through the condition `L E² 2^{n+1} ≤ D²`. The logarithmic block length of the
  paper's simulation (via thickness and hitting rectangle-distributions) is not formalized.
- **Deterministic only.** Randomized lifting is not treated.
- **Constants.** The `IP_b` statement is `D^{dt}(S) · b ≤ 8 · D^{cc}(S ∘ IP_b^n)` with the
  matching upper bound `D^{cc} ≤ D^{dt} · (b + 1)`; discrepancy constants are
  `disc(IP_b)² ≤ 2^{-b}` and `disc(Paley_p)² ≤ 4/p`. The abstract theorem is stated with
  explicit parameters `(L, D, E, Q)` rather than asymptotically.
- **Square gadgets.** The simulation theorem is stated for gadgets on `X × X`; the predicates
  and the engine are stated for general `X × Y`.

## References

- Arkadev Chattopadhyay, Michal Koucký, Bruno Loff, and Sagnik Mukhopadhyay (2019),
  *Simulation theorems via pseudo-random properties*, *Computational Complexity* 28(4):617–659,
  `doi:10.1007/s00037-019-00190-7`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2450, `doi:10.1137/16M1059369`.
- Mika Göös and Toniann Pitassi (2018), *Communication lower bounds via critical block
  sensitivity*, *SIAM J. Comput.* 47(5):1778–1806, `doi:10.1137/16M1082007`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PseudorandomLiftingCKLM19Atlas

open Finset
open PNP.CKLMPseudorandomGadgetCore
open PNP.CKLMUniformityAndHittingCore
open PNP.CKLMSimulationLiftingTheorem
open PNP.DeterministicQueryLiftingCore
open PNP.CriticalBlockSensitivityCore

/-! ## Section 1: Necessity of pseudorandomness — the dictator gadget -/

section Dictator

/-- The **dictator gadget** `g(x, y) = x`: Alice alone determines the output. -/
def dictGadget (x _y : Bool) : Bool := x

/-- The composed dictator gadget returns Alice's input unchanged. -/
theorem liftG_dict {n : ℕ} (x y : Fin n → Bool) : liftG dictGadget x y = x := rfl

/-- The dictator gadget is not hitting at density `1/2 × 1`: on `{false} × Bool` it never
outputs `true`. -/
theorem dict_not_hasHitting : ¬ HasHitting dictGadget (1 / 2) 1 := by
  intro h
  have hA : (1 / 2 : ℝ) * Fintype.card Bool ≤ ({false} : Finset Bool).card := by
    simp
  have hB : (1 : ℝ) * Fintype.card Bool ≤ (univ : Finset Bool).card := by
    simp
  obtain ⟨x, hx, y, _, hxy⟩ := h {false} univ hA hB true
  rw [Finset.mem_singleton] at hx
  subst hx
  exact Bool.noConfusion hxy

/-- The dictator gadget has discrepancy at least `1/2`. -/
theorem dict_gadgetDisc_ge : 1 / 2 ≤ gadgetDisc dictGadget := by
  have h := abs_rectCorr_le_gadgetDisc dictGadget ({false} : Finset Bool) univ
  have hc : rectCorr dictGadget ({false} : Finset Bool) univ = 2 := by
    rw [rectCorr_of_const dictGadget {false} univ false (fun x hx _ _ => by
      rw [Finset.mem_singleton] at hx; subst hx; rfl)]
    simp [sgn]
  rw [hc] at h
  simp only [Fintype.card_bool] at h
  norm_num at h
  linarith

/-- The Tseitin dipole search problem on `k` edges (equivalently, computing the parity of `k`
bits) has a one-bit protocol after composition with the dictator gadget: Alice announces the
violated vertex. -/
theorem dict_dipole_cc (k : ℕ) :
    HasRelCCCost (liftedRelG dictGadget (tseitinDipole k).tseitinSearch) 1 := by
  refine ⟨.alice (fun x => decide (totalParity x = 1)) (.leaf false) (.leaf true), ?_, ?_⟩
  · simp [DetCommProtocol.ccCost]
  · intro x y
    show (tseitinDipole k).tseitinSearch (liftG dictGadget x y) _
    rw [liftG_dict]
    show (tseitinDipole k).Violated x _
    rw [tseitinDipole_violated_iff]
    by_cases h : totalParity x = 1
    · simp [DetCommProtocol.eval, h]
    · simp [DetCommProtocol.eval, h]

/-- The Tseitin dipole search problem has decision-tree depth at least `k` (critical block
sensitivity `k`). -/
theorem dipole_dt_lower (k d : ℕ) (h : HasRelDTDepth (tseitinDipole k).tseitinSearch d) :
    k ≤ d := by
  have := cbs_le_of_hasRelDTDepth h
  rwa [tseitinDipole_cbs] at this

/-- **Lifting fails without pseudorandomness.** For the dictator gadget, the Tseitin dipole
(parity) search problem on `k` variables needs decision-tree depth `k`, yet its composition has
deterministic communication complexity at most `1`. Any multiplicative lifting bound
`D^{dt}(S) · gap ≤ C · D^{cc}(S ∘ g^n)` must therefore fail for `g = dict` once `k > C / gap`. -/
theorem dictator_lifting_fails (k : ℕ) :
    HasRelCCCost (liftedRelG dictGadget (tseitinDipole k).tseitinSearch) 1 ∧
      ∀ d, HasRelDTDepth (tseitinDipole k).tseitinSearch d → k ≤ d :=
  ⟨dict_dipole_cc k, dipole_dt_lower k⟩

end Dictator

/-! ## Section 2: Lifting critical block sensitivity -/

section CBS

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {n : ℕ}

/-- **Lifted communication bounds critical block sensitivity (`cklm_cbs_bound`).** Under the
simulation parameters with `2^q ≤ Q`, every cost-`c` protocol for `S ∘ g^n` satisfies
`q · cbs(S) ≤ 2c`. -/
theorem cklm_cbs_bound {α : Type} (Rel : (Fin n → Bool) → α → Prop) (g : X → X → Bool)
    (L : ℝ) (D E : ℕ) (Q : ℝ) (hprm : CKLMParams g n L D E Q) (q : ℕ) (hq : (2 : ℝ) ^ q ≤ Q)
    (c : ℕ) (h : HasRelCCCost (liftedRelG g Rel) c) : q * cbs Rel ≤ 2 * c := by
  obtain ⟨T, hT, hd⟩ := cklm_lifting_bits Rel g L D E Q hprm q hq c h
  have hcbs : cbs Rel ≤ dtDepth T := cbs_le_of_hasRelDTDepth ⟨T, le_rfl, hT⟩
  exact (Nat.mul_le_mul_left q hcbs).trans hd

/-- **`IP_b` critical-block-sensitivity bound.** For `8n ≤ 2^m` and `b ≥ 2n + 4m + 16`,
`b · cbs(S) ≤ 8 · D^{cc}(S ∘ IP_b^n)`. -/
theorem ip_cbs_bound {α : Type} (Rel : (Fin n → Bool) → α → Prop) (b m c : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedRelG (ipGadget b) Rel) c) : b * cbs Rel ≤ 8 * c := by
  obtain ⟨T, hT, hd⟩ := ip_cklm_lifting Rel b m c hm hb h
  have hcbs : cbs Rel ≤ dtDepth T := cbs_le_of_hasRelDTDepth ⟨T, le_rfl, hT⟩
  exact (Nat.mul_le_mul_left b hcbs).trans hd

/-- **Tseitin dipole lifted with `IP_b`.** For `8k ≤ 2^m` and `b ≥ 2k + 4m + 16`, every protocol
for the dipole (parity) search problem composed with `IP_b^k` sends at least `b k / 8` bits. -/
theorem ip_tseitin_dipole_lower_bound (k b m c : ℕ) (hm : 8 * k ≤ 2 ^ m)
    (hb : 2 * k + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedRelG (ipGadget b) (tseitinDipole k).tseitinSearch) c) :
    b * k ≤ 8 * c := by
  have := ip_cbs_bound (tseitinDipole k).tseitinSearch b m c hm hb h
  rwa [tseitinDipole_cbs] at this

/-- **Tseitin dipole lifted with the Paley gadget.** For an odd prime `p ≥ 2^{2q + 2m + k + 11}`
with `8k ≤ 2^m`, every protocol for the dipole search problem composed with `Paley_p^k` sends at
least `q k / 2` bits. -/
theorem paley_tseitin_dipole_lower_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k q m c : ℕ)
    (hm : 8 * k ≤ 2 ^ m) (hp : 2 ^ (2 * q + 2 * m + k + 11) ≤ p)
    (h : HasRelCCCost (liftedRelG (paleyGadget p) (tseitinDipole k).tseitinSearch) c) :
    q * k ≤ 2 * c := by
  obtain ⟨T, hT, hd⟩ := paley_cklm_lifting_of_large_prime p hp2 _ q m c hm hp h
  have hk : k ≤ dtDepth T := dipole_dt_lower k (dtDepth T) ⟨T, le_rfl, hT⟩
  exact (Nat.mul_le_mul_left q hk).trans hd

end CBS

/-! ## Section 3: Comparison with the Göös–Pitassi–Watson indexing gadget -/

section GPW

/-- **Indexing versus inner product on the same search problem.** For a search problem `S` on
`n ≥ 1` bits, the Göös–Pitassi–Watson theorem for `Ind_{M^5}` (`256 n ≤ M`) and the
gadget-generic theorem for `IP_b` (`8n ≤ 2^m`, `b ≥ 2n + 4m + 16`) give the common
critical-block-sensitivity lower bounds `cbs(S) · log₂ M ≤ 2 c₁` and `b · cbs(S) ≤ 8 c₂`. The
indexing gadget has polynomial size, `Ind_{M^5}` with `M = Θ(n)`, while the inner-product
gadget is handled here at linear block length. -/
theorem gpw_and_cklm_common_cbs_bound {n : ℕ} {α : Type} (Rel : (Fin n → Bool) → α → Prop)
    (M b m c₁ c₂ : ℕ) (hn : 1 ≤ n) (hM : 256 * n ≤ M) (hm : 8 * n ≤ 2 ^ m)
    (hb : 2 * n + 4 * m + 16 ≤ b) (h₁ : HasRelCCCost (liftedRel Rel (M ^ 5)) c₁)
    (h₂ : HasRelCCCost (liftedRelG (ipGadget b) Rel) c₂) :
    cbs Rel * Nat.log 2 M ≤ 2 * c₁ ∧ b * cbs Rel ≤ 8 * c₂ := by
  refine ⟨?_, ip_cbs_bound Rel b m c₂ hm hb h₂⟩
  obtain ⟨d, hdt, hd, _⟩ := PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel hn hM h₁
  exact (Nat.mul_le_mul_right _ (cbs_le_of_hasRelDTDepth hdt)).trans hd

/-- **Both gadgets lift the Tseitin dipole.** With `Ind_{M^5}` the dipole needs
`k log₂ M ≤ 2 c₁` bits; with `IP_b` it needs `b k ≤ 8 c₂` bits. -/
theorem gpw_and_cklm_tseitin_dipole (k M b m c₁ c₂ : ℕ) (hk : 1 ≤ k) (hM : 256 * k ≤ M)
    (hm : 8 * k ≤ 2 ^ m) (hb : 2 * k + 4 * m + 16 ≤ b)
    (h₁ : HasRelCCCost (liftedRel (tseitinDipole k).tseitinSearch (M ^ 5)) c₁)
    (h₂ : HasRelCCCost (liftedRelG (ipGadget b) (tseitinDipole k).tseitinSearch) c₂) :
    k * Nat.log 2 M ≤ 2 * c₁ ∧ b * k ≤ 8 * c₂ := by
  have h := gpw_and_cklm_common_cbs_bound _ M b m c₁ c₂ hk hM hm hb h₁ h₂
  rwa [tseitinDipole_cbs] at h

end GPW

/-! ## Section 4: The capstone atlas -/

/-- **CKLM (2019) pseudorandom-lifting atlas.** A single statement collecting the pillars:
1. `IP_b` is spectrally pseudorandom with `L = 2^b` and `disc(IP_b)² ≤ 2^{-b}`;
2. the Paley gadget is spectrally pseudorandom with `L = 4p` and `disc² ≤ 4/p`;
3. `EQ_b` is not `(1/2, 1/2)`-hitting and has `disc(EQ_b) ≥ 1/4`;
4. any spectral bound `L` yields blockwise hitting (`L E² ≤ D²`, `4k ≤ E`);
5. any gadget meeting `CKLMParams` with `2^q ≤ Q` lifts: `q · D^{dt}(S) ≤ 2 · D^{cc}(S ∘ g^n)`;
6. the dictator gadget breaks lifting for the Tseitin dipole. -/
theorem cklm_pseudorandom_lifting_atlas :
    (∀ b : ℕ, RowBound (ipGadget b) ((2 : ℝ) ^ b) ∧
      gadgetDisc (ipGadget b) ^ 2 ≤ ((2 : ℝ) ^ b)⁻¹) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → RowBound (paleyGadget p) (4 * p) ∧
      gadgetDisc (paleyGadget p) ^ 2 ≤ 4 / p) ∧
    (∀ b : ℕ, 1 ≤ b → ¬ HasHitting (eqGadget b) (1 / 2) (1 / 2) ∧
      1 / 4 ≤ gadgetDisc (eqGadget b)) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (g : X → X → Bool) (L : ℝ)
      (D E k : ℕ), RowBound g L → 0 ≤ L → 0 < D → 0 < E → L * (E : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 →
        4 * k ≤ E → HasBlockHitting g D k) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (n : ℕ) (α : Type)
      (Rel : (Fin n → Bool) → α → Prop) (g : X → X → Bool) (L : ℝ) (D E : ℕ) (Q : ℝ) (q c : ℕ),
        CKLMParams g n L D E Q → (2 : ℝ) ^ q ≤ Q → HasRelCCCost (liftedRelG g Rel) c →
        ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ q * dtDepth T ≤ 2 * c) ∧
    (∀ k : ℕ, HasRelCCCost (liftedRelG dictGadget (tseitinDipole k).tseitinSearch) 1 ∧
      ∀ d, HasRelDTDepth (tseitinDipole k).tseitinSearch d → k ≤ d) :=
  ⟨fun b => ⟨ip_rowBound b, ip_gadgetDisc_sq_le b⟩,
    fun p _ hp2 => ⟨paley_rowBound p hp2, paley_gadgetDisc_sq_le p hp2⟩,
    fun b hb => ⟨eq_not_hasHitting b hb, eq_gadgetDisc_ge b hb⟩,
    fun _ _ _ _ g _ D E k hg hL hD hE hpar hk =>
      hasBlockHitting_of_rowBound g hg hL D E k hD hE hpar hk,
    fun _ _ _ _ _ _ Rel g L D E Q q c hprm hq h => cklm_lifting_bits Rel g L D E Q hprm q hq c h,
    dictator_lifting_fails⟩

end PNP.PseudorandomLiftingCKLM19Atlas
