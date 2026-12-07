/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPRSModularCountingNSBasisCore
import PNP.BIKPPNullstellensatzDesignLB
import PNP.BIKPPAllPrimeAlgebraicIncomparability
import PNP.CompositeModulusPolynomialCore
import Mathlib.Data.Nat.Choose.Lucas

/-!
# BIKPRS (1996) Cross-Modulus `d`-Designs, Composite Cluster Pullback, & Prime-Field Incomparability

This module constructs explicit BIKPRS / BIKPP cross-modulus `d`-designs and proves unconditional
Nullstellensatz (`NS_F`) and Polynomial Calculus (`PC_F`) degree lower bounds together with
prime-field and characteristic-`0` incomparability results following Buss, Impagliazzo, Krajíček,
Pudlák, Razborov, & Sgall (*Computational Complexity* 6(3):256–298, 1996,
`doi:10.1007/BF01294258`), Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (*STOC* 1994 / *Proc. LMS*
73(1):1–26, 1996), and Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* 62(2):267–289, 2001):

1. **Symmetry-Reduced `d`-Designs & Exact Lucas Congruence Criterion (`Section 1`):**
   - Defines `SymmetricModQDesign F q N d` (scalars `w : Nat → F`, `w 0 = 1`, satisfying
     `C(N - q·k - 1, q - 1) · w (k + 1) = w k`), proves the exact necessary-and-sufficient
     criterion `symmetricModQDesign_iff_choose_ne_zero`, and lifts any symmetric design to a
     `ModQDesign N q d F` (`modQDesign_of_symmetric`).
   - Uses Lucas's theorem (`Mathlib.Data.Nat.Choose.Lucas`) to prove base-`p` digit-dominance
     non-vanishing (`lucas_choose_ne_zero_zmod`) and explicit characteristic-`p` symmetric designs
     (`lucas_symmetric_modQDesign`), plus the sharp characteristic-`0` linear design
     `charZero_modQDesign` (`d = N / q` for EVERY `q ≥ 2`, prime or composite).
2. **Composite-Modulus Cluster Pullback (`Count_b(M) → Count_{a·b}(a·M)`) (`Section 2`):**
   - Groups `Fin (a * M)` into `M` clusters of size `a`, constructing the degree-non-increasing
     algebra homomorphism `clusterPullbackHom F a b M` mapping vertex cover, overlap, and Boolean
     axioms of `Count_{a·b}(a·M)` directly into `Count_b(M)`.
   - Pulls back BOTH `ModQDesign M b d F` to `ModQDesign (a * M) (a * b) d F`
     (`clusterPullbackModQDesign`) and `PCProof F (countQPolySystem F (a * b) (a * M))` to
     `PCProof F (countQPolySystem F b M)` with `π'.deg ≤ π.deg` (`clusterPullback_pcProof`).
3. **Unconditional Cross-Modulus `d`-Designs & Degree Lower Bounds (`Section 3`):**
   - Constructs `bikprs_cross_modulus_modQDesign` and proves `bikprs_ns_countQ_degree_lb`:
     - For distinct primes `p ≠ q` over any `[Field F] [CharP F p]`: linear `Ω(N / q²)` degree
       lower bound (`((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2 < π.deg`) in `NS_F` and `PC_F`.
     - Over any `[Field F] [CharZero F]` (including `ℚ`) and ANY `q ≥ 2`, `q ≤ N`: sharp linear
       `N / q < π.deg` lower bound.
     - For composite `q = a * r` (`1 ≤ a`, `r` prime, `(r : F) ≠ 0`, `N = a * M`, `¬ (r ∣ M)`):
       linear `Ω(N / (a · r²))` degree lower bound in both `NS_F` and `PC_F` (even when
       `char(F) ∣ a`, e.g., `Count_6(6m + 3)` over `𝔽_3`!).
4. **Prime-Field Incomparability & `NS_ℚ` Non-Simulation (`Section 4`):**
   - Proves direct `Count_p` vs. `Count_q` exact degree-`1` vs. linear `Ω(N / q²)` (and `N / p`
     over `ℚ`) separations (`bikprs_ns_countP_vs_countQ_degree_sep`).
   - Proves unconditional polynomial-size CNF non-simulation `ns_rat_cannot_p_simulate_ns_fp`
     (`NS_ℚ`, `PC_ℚ`, `PCR_ℚ` do NOT `p`-simulate `NS_{𝔽_p}`, `PC_{𝔽_p}`, `PCR_{𝔽_p}`) alongside
     all-prime pairwise incomparability `bikprs_prime_field_ns_incomparable`
     (`NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`).

## Prior Art & Attribution

Constructively builds on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`, and the
published modules `PNP.BIKPPNullstellensatzDesignCore`, `PNP.BIKPPNullstellensatzDesignLB`,
`PNP.BIKPPAllPrimeAlgebraicIncomparability`, `PNP.CompositeModulusPolynomialCore`, and
`PNP.BIKPRSModularCountingNSBasisCore`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIKPRSCrossModulusDesignLowerBound

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC
  (PIncomparable exp_lb_of_pSimulates not_pSimulates_of_poly_and_exp)
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.BIKPPNullstellensatzDesignLB
open PNP.BIKPPAllPrimeAlgebraicIncomparability
open PNP.BIKPRSModularCountingNSBasisCore

/-! ## Section 1: Symmetry-Reduced `d`-Designs & Exact Lucas Congruence Criterion -/

/-- **Symmetry-Reduced BIKPRS `d`-Design (`SymmetricModQDesign F q N d`):**
a sequence of scalar weights `w : Nat → F` assigning weight `w |M|` to every partial `q`-matching
`M` of `K_N^{(q)}`, satisfying normalization `w 0 = 1` and the exact BIKPRS/BIKPP binomial
telescoping recurrence `C(N - q·k - 1, q - 1) · w (k + 1) = w k` for all `k < d`. -/
structure SymmetricModQDesign (F : Type) [Field F] (q N d : Nat) where
  -- Scalar weight on partial `q`-matchings of cardinality `k`.
  w : Nat → F
  -- Normalization `w 0 = 1`.
  w_zero : w 0 = 1
  -- Exact binomial extension recurrence for `k < d`.
  w_recurrence : ∀ k : Nat, k < d →
    ((Nat.choose (N - q * k - 1) (q - 1) : Nat) : F) * w (k + 1) = w k

/-- Every `SymmetricModQDesign F q N d` (`1 ≤ q`) canonically induces a `MatchingDesign F q N d`. -/
noncomputable def SymmetricModQDesign.toMatchingDesign {F : Type} [Field F] {q N d : Nat}
    (hq : 1 ≤ q) (S : SymmetricModQDesign F q N d) : MatchingDesign F q N d where
  weight := fun M => if IsPartialQMatching q N M then S.w M.card else 0
  weight_empty := by
    have hem : IsPartialQMatching q N ∅ := fun _ h => absurd h (Finset.notMem_empty _)
    simp [hem, S.w_zero]
  weight_nonmatching := fun M hnm => by simp [hnm]
  weight_extend := fun M hM hlt v hv => by
    let extSet := Finset.univ.filter fun e : Fin (combLists q N).length =>
      v ∈ combEdgeSet q N e ∧ ∀ e' ∈ M, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')
    have hterm : ∀ e ∈ extSet,
        (if IsPartialQMatching q N (insert e M) then S.w (insert e M).card else 0) =
          S.w (M.card + 1) := by
      intro e he
      have ⟨hve, hdisj⟩ := (Finset.mem_filter.mp he).2
      have he_nM : e ∉ M := fun h => hv e h hve
      have hM' : IsPartialQMatching q N (insert e M) := by
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact hdisj e₂ h2
        · exact (hdisj e₁ h1).symm
        · exact hM e₁ h1 e₂ h2 hne
      simp only [hM', ↓reduceIte, Finset.card_insert_of_notMem he_nM]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_disjoint_extensions hq M hM v hv]
    simp only [hM, ↓reduceIte]
    exact S.w_recurrence M.card hlt

/-- Every `SymmetricModQDesign F q N d` (`1 ≤ q ≤ N`) yields a `ModQDesign N q d F`. -/
noncomputable def modQDesign_of_symmetric {F : Type} [Field F] {q N d : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) (S : SymmetricModQDesign F q N d) :
    ModQDesign N q d F :=
  BIKPPDesign.toModQSpecDesign (bikppDesign_of_matchingDesign hq hqN (S.toMatchingDesign hq))

/-- Construct an explicit `SymmetricModQDesign F q N d` whenever all binomial extension counts
`C(N - q·k - 1, q - 1)` (`k < d`) are nonzero in `F`. -/
noncomputable def symmetricModQDesign_of_choose_ne_zero (F : Type) [Field F] {q N d : Nat}
    (hnz : ∀ k : Nat, k < d → ((Nat.choose (N - q * k - 1) (q - 1) : Nat) : F) ≠ 0) :
    SymmetricModQDesign F q N d where
  w := symBIKPPWeight F q N
  w_zero := rfl
  w_recurrence := fun k hk => by
    dsimp only [symBIKPPWeight]
    rw [← mul_assoc, mul_comm ((Nat.choose (N - q * k - 1) (q - 1) : Nat) : F),
      mul_assoc, mul_inv_cancel₀ (hnz k hk), mul_one]

/-- **Exact Characterization of Symmetric `d`-Designs (`symmetricModQDesign_iff_choose_ne_zero`):**
a `SymmetricModQDesign F q N d` exists over a field `F` if and only if
`C(N - q·k - 1, q - 1) ≠ 0` in `F` for every `k < d`. -/
theorem symmetricModQDesign_iff_choose_ne_zero (F : Type) [Field F] (q N d : Nat) :
    Nonempty (SymmetricModQDesign F q N d) ↔
      ∀ k : Nat, k < d → ((Nat.choose (N - q * k - 1) (q - 1) : Nat) : F) ≠ 0 := by
  constructor
  · rintro ⟨S⟩
    have hw_nz : ∀ k ≤ d, S.w k ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; rw [S.w_zero]; exact one_ne_zero
      | succ k ih =>
          intro hk h0
          have hrec := S.w_recurrence k (by omega)
          rw [h0, mul_zero] at hrec
          exact ih (by omega) hrec.symm
    intro k hk h0
    have hrec := S.w_recurrence k hk
    rw [h0, zero_mul] at hrec
    exact hw_nz k (le_of_lt hk) hrec.symm
  · intro hnz
    exact ⟨symmetricModQDesign_of_choose_ne_zero F hnz⟩

/-- **Lucas's Theorem Non-Vanishing for Small `r < p` (`lucas_choose_ne_zero_of_lt_prime`):**
for any prime `p` and `r < p`, `C(m, r) ≢ 0 (mod p)` if and only if `r ≤ m % p`. -/
theorem lucas_choose_ne_zero_of_lt_prime {p m r : Nat} [Fact p.Prime] (hr : r < p) :
    ((Nat.choose m r : Nat) : ZMod p) ≠ 0 ↔ r ≤ m % p := by
  have hp : p.Prime := Fact.out
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := r)
  have hcast : ((Nat.choose m r : Nat) : ZMod p) =
      ((Nat.choose (m % p) (r % p) : Nat) : ZMod p) *
      ((Nat.choose (m / p) (r / p) : Nat) : ZMod p) := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hlucas
  rw [hcast, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.choose_zero_right, Nat.cast_one,
    mul_one]
  constructor
  · intro hne
    by_contra hlt
    have h0 : Nat.choose (m % p) r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
    rw [h0, Nat.cast_zero] at hne
    exact hne rfl
  · intro hle h0
    have hdvd : p ∣ Nat.choose (m % p) r := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    have hfac_dvd : p ∣ (m % p).factorial := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hlt_p : m % p < p := Nat.mod_lt m hp.pos
    have hnot : ∀ k : Nat, k < p → ¬ (p ∣ k.factorial) := by
      intro k
      induction k with
      | zero =>
          intro _ hd
          have hle1 : p ≤ 1 := Nat.le_of_dvd (by decide) hd
          have hp2 := hp.two_le
          omega
      | succ k ih =>
          intro hlt hd
          rw [Nat.factorial_succ] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · have hle_k : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h1
            omega
          · exact ih (by omega) h2
    exact hnot (m % p) hlt_p hfac_dvd

/-- **Explicit Lucas-Congruence Symmetric `ModQDesign` over `ZMod p` (`lucas_symmetric_modQDesign`):**
for any prime `p`, modulus `2 ≤ q ≤ p`, and degree `d`, whenever `q - 1 ≤ (N - q·k - 1) % p` for
all `k < d` (and `q ≤ N`), Lucas's theorem yields an explicit symmetric `ModQDesign N q d (ZMod p)`
forcing `d < π.deg` for every `AlgNSRefutation (ZMod p)` of `Count_q(N)`. -/
noncomputable def lucas_symmetric_modQDesign {p q N d : Nat} [Fact p.Prime]
    (hq : 1 ≤ q) (hqN : q ≤ N) (hqp : q ≤ p)
    (hdig : ∀ k : Nat, k < d → q - 1 ≤ (N - q * k - 1) % p) :
    ModQDesign N q d (ZMod p) :=
  modQDesign_of_symmetric hq hqN <|
    symmetricModQDesign_of_choose_ne_zero (ZMod p) fun k hk =>
      (lucas_choose_ne_zero_of_lt_prime (p := p) (by omega : q - 1 < p)).mpr (hdig k hk)

/-- **Explicit Characteristic-`0` Symmetric `ModQDesign N q (N / q) F` (`charZero_modQDesign`):**
over ANY `[Field F] [CharZero F]` and ANY `1 ≤ q ≤ N` (prime or composite), `Count_q(N)` admits an
explicit symmetric `ModQDesign N q (N / q) F` of linear degree `N / q`. -/
noncomputable def charZero_modQDesign (F : Type) [Field F] [CharZero F]
    {q N : Nat} (hq : 1 ≤ q) (hqN : q ≤ N) : ModQDesign N q (N / q) F :=
  BIKPPDesign.toModQSpecDesign
    (bikppDesign_of_matchingDesign hq hqN (charZeroSymmetricMatchingDesign F hq))

/-! ## Section 2: Composite-Modulus Cluster Pullback (`Count_b(M) → Count_{a·b}(a·M)`) -/

/-- Cluster index `v ↦ v / a` projecting `Fin (a * M)` onto `Fin M` (`1 ≤ a`). -/
def clusterOf {a M : Nat} (ha : 1 ≤ a) (v : Fin (a * M)) : Fin M :=
  ⟨v.val / a, (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mpr
    (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm a M))⟩

/-- Lift a `b`-hyperedge `e` of `K_M^{(b)}` to the `(a * b)`-element vertex set obtained by
replacing every super-vertex `u ∈ e` by its size-`a` cluster `{v : Fin (a * M) | v / a = u}`. -/
def clusterLiftSet {a b M : Nat} (ha : 1 ≤ a) (e : Fin (combLists b M).length) :
    Finset (Fin (a * M)) :=
  Finset.univ.filter fun v : Fin (a * M) => clusterOf ha v ∈ combEdgeSet b M e

/-- Membership characterization for `clusterLiftSet ha e`. -/
theorem mem_clusterLiftSet_iff {a b M : Nat} (ha : 1 ≤ a) (e : Fin (combLists b M).length)
    (v : Fin (a * M)) : v ∈ clusterLiftSet ha e ↔ clusterOf ha v ∈ combEdgeSet b M e := by
  simp [clusterLiftSet]

/-- Every lifted cluster hyperedge `clusterLiftSet ha e` has exact cardinality `a * b`. -/
theorem clusterLiftSet_card {a b M : Nat} (ha : 1 ≤ a) (e : Fin (combLists b M).length) :
    (clusterLiftSet ha e).card = a * b := by
  have ha0 : 0 < a := by omega
  let prodSet : Finset (Fin M × Fin a) := (combEdgeSet b M e) ×ˢ (Finset.univ : Finset (Fin a))
  have hbij : (clusterLiftSet ha e).card = prodSet.card := by
    refine Finset.card_bij
      (fun v _ => (clusterOf ha v, ⟨v.val % a, Nat.mod_lt v.val ha0⟩)) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ heq
      have hdiv : v₁.val / a = v₂.val / a := congrArg (fun p => p.1.val) heq
      have hmod : v₁.val % a = v₂.val % a := congrArg (fun p => p.2.val) heq
      apply Fin.ext
      have h1 := Nat.div_add_mod v₁.val a
      have h2 := Nat.div_add_mod v₂.val a
      rw [hdiv] at h1
      omega
    · rintro ⟨u, r⟩ hp
      have hu : u ∈ combEdgeSet b M e := (Finset.mem_product.mp hp).1
      have hlt : a * u.val + r.val < a * M := by
        have hu1 : u.val + 1 ≤ M := u.isLt
        have hm : a * (u.val + 1) ≤ a * M := Nat.mul_le_mul_left a hu1
        have hr : r.val < a := r.isLt
        nlinarith
      refine ⟨⟨a * u.val + r.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hc : clusterOf ha ⟨a * u.val + r.val, hlt⟩ = u := by
          apply Fin.ext; dsimp only [clusterOf]
          rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        rwa [hc]
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only [clusterOf]
          rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [hbij, Finset.card_product, combEdgeSet_card, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

/-- Canonical hyperedge index of `clusterLiftSet ha e` inside `K_{a·M}^{(a·b)}`. -/
noncomputable def clusterLiftEdge {a b M : Nat} (ha : 1 ≤ a) (e : Fin (combLists b M).length) :
    Fin (combLists (a * b) (a * M)).length :=
  (existsUnique_combEdgeSet (a * b) (a * M) (clusterLiftSet ha e) (clusterLiftSet_card ha e)).choose

/-- Vertex set of `clusterLiftEdge ha e` equals `clusterLiftSet ha e`. -/
theorem combEdgeSet_clusterLiftEdge {a b M : Nat} (ha : 1 ≤ a) (e : Fin (combLists b M).length) :
    combEdgeSet (a * b) (a * M) (clusterLiftEdge ha e) = clusterLiftSet ha e :=
  (existsUnique_combEdgeSet (a * b) (a * M) (clusterLiftSet ha e)
    (clusterLiftSet_card ha e)).choose_spec.1

/-- `clusterLiftEdge ha` is injective: distinct `b`-edges lift to distinct `(a * b)`-edges. -/
theorem clusterLiftEdge_injective {a b M : Nat} (ha : 1 ≤ a) :
    Function.Injective (clusterLiftEdge (b := b) (M := M) ha) := by
  intro e₁ e₂ heq
  have hset : clusterLiftSet ha e₁ = clusterLiftSet ha e₂ := by
    rw [← combEdgeSet_clusterLiftEdge ha e₁, ← combEdgeSet_clusterLiftEdge ha e₂, heq]
  have he_set : combEdgeSet b M e₁ = combEdgeSet b M e₂ := by
    ext u
    have hlt : a * u.val < a * M := Nat.mul_lt_mul_of_pos_left u.isLt (by omega)
    let v : Fin (a * M) := ⟨a * u.val, hlt⟩
    have hv_cl : clusterOf ha v = u := by
      apply Fin.ext; dsimp only [clusterOf, v]
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < a)]
    have hmem := Finset.ext_iff.mp hset v
    simp only [clusterLiftSet, Finset.mem_filter, Finset.mem_univ, true_and, hv_cl] at hmem
    exact hmem
  exact combEdgeSet_injective b M he_set

/-- Partial inverse of `clusterLiftEdge`: returns `some e` iff `f = clusterLiftEdge ha e`. -/
noncomputable def clusterUnliftEdge {a b M : Nat} (ha : 1 ≤ a)
    (f : Fin (combLists (a * b) (a * M)).length) : Option (Fin (combLists b M).length) :=
  if h : ∃ e : Fin (combLists b M).length, clusterLiftEdge ha e = f then some h.choose else none

/-- `clusterUnliftEdge` inverts `clusterLiftEdge`. -/
@[simp] theorem clusterUnliftEdge_lift {a b M : Nat} (ha : 1 ≤ a)
    (e : Fin (combLists b M).length) :
    clusterUnliftEdge ha (clusterLiftEdge ha e) = some e := by
  dsimp only [clusterUnliftEdge]
  have hex : ∃ e' : Fin (combLists b M).length, clusterLiftEdge ha e' = clusterLiftEdge ha e :=
    ⟨e, rfl⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact clusterLiftEdge_injective ha hex.choose_spec

/-- If `clusterUnliftEdge ha f = some e`, then `f = clusterLiftEdge ha e`. -/
theorem clusterLiftEdge_eq_of_unlift {a b M : Nat} (ha : 1 ≤ a)
    {f : Fin (combLists (a * b) (a * M)).length} {e : Fin (combLists b M).length}
    (h : clusterUnliftEdge ha f = some e) : clusterLiftEdge ha e = f := by
  dsimp only [clusterUnliftEdge] at h
  split_ifs at h with hex
  injection h with heq
  rw [← heq]
  exact hex.choose_spec

/-- Variable substitution image for the composite cluster pullback homomorphism: sends each lifted
edge variable `clusterLiftEdge ha e` to `X e`, and every non-lifted edge variable to `0`. -/
noncomputable def clusterPullbackVar (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    (f : Fin (combLists (a * b) (a * M)).length) :
    MvPolynomial (Fin (combLists b M).length) F :=
  match clusterUnliftEdge ha f with
  | some e => MvPolynomial.X e
  | none => 0

/-- **Composite Cluster Pullback Homomorphism (`clusterPullbackHom F ha`):**
the `F`-algebra homomorphism `MvPolynomial (Fin E_{a·b, a·M}) F →ₐ[F] MvPolynomial (Fin E_{b, M}) F`
restricting `Count_{a·b}(a·M)` to cluster-aligned hyperedges of `Count_b(M)`. -/
noncomputable def clusterPullbackHom (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a) :
    MvPolynomial (Fin (combLists (a * b) (a * M)).length) F →ₐ[F]
      MvPolynomial (Fin (combLists b M).length) F :=
  MvPolynomial.aeval (clusterPullbackVar F (b := b) (M := M) ha)

private theorem polyDeg_finset_sum_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyDeg (∑ i ∈ s, f i) ≤ s.sup (fun i => polyDeg (f i)) := by
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sup_insert]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

/-- `clusterPullbackHom` never increases polynomial total degree. -/
theorem polyDeg_clusterPullbackHom_le (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    (P : MvPolynomial (Fin (combLists (a * b) (a * M)).length) F) :
    polyDeg (clusterPullbackHom F (b := b) (M := M) ha P) ≤ polyDeg P := by
  have hsum_eq : clusterPullbackHom F (b := b) (M := M) ha P =
      ∑ μ ∈ P.support,
        clusterPullbackHom F (b := b) (M := M) ha (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
  rw [hsum_eq]
  refine le_trans (polyDeg_finset_sum_le _ _) (Finset.sup_le fun μ hμ => ?_)
  have hmono : clusterPullbackHom F (b := b) (M := M) ha (MvPolynomial.monomial μ (P.coeff μ)) =
      MvPolynomial.C (P.coeff μ) *
        ∏ i ∈ μ.support, (clusterPullbackVar F (b := b) (M := M) ha i) ^ (μ i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    dsimp only [clusterPullbackHom]
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
      mul_one, map_pow, MvPolynomial.aeval_X]
  rw [hmono]
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff μ))
    (∏ i ∈ μ.support, (clusterPullbackVar F (b := b) (M := M) ha i) ^ (μ i))
  have h2 := MvPolynomial.totalDegree_finsetProd μ.support
    (fun i => (clusterPullbackVar F (b := b) (M := M) ha i) ^ (μ i))
  have h3 : (∑ i ∈ μ.support,
      ((clusterPullbackVar F (b := b) (M := M) ha i) ^ (μ i)).totalDegree) ≤
      ∑ i ∈ μ.support, μ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpow := MvPolynomial.totalDegree_pow
      (clusterPullbackVar F (b := b) (M := M) ha i) (μ i)
    have hvar : (clusterPullbackVar F (b := b) (M := M) ha i).totalDegree ≤ 1 := by
      dsimp only [clusterPullbackVar]
      cases clusterUnliftEdge ha i with
      | none => simp
      | some e => exact polyDeg_X_le (R := F) e
    calc ((clusterPullbackVar F (b := b) (M := M) ha i) ^ (μ i)).totalDegree
        ≤ μ i * (clusterPullbackVar F (b := b) (M := M) ha i).totalDegree := hpow
      _ ≤ μ i * 1 := Nat.mul_le_mul_left _ hvar
      _ = μ i := Nat.mul_one _
  have h4 : (∑ i ∈ μ.support, μ i) ≤ polyDeg P :=
    Finset.le_sup (f := fun s : Fin (combLists (a * b) (a * M)).length →₀ Nat =>
      s.sum fun _ e => e) hμ
  dsimp only [polyDeg] at h1 h2 h3 h4 ⊢
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  omega

/-- Vertex-cover pullback identity: `clusterPullbackHom` sends the vertex cover polynomial of any
`v : Fin (a * M)` in `Count_{a·b}(a·M)` identically to the vertex cover polynomial of its cluster
`clusterOf ha v : Fin M` in `Count_b(M)`. -/
theorem clusterPullbackHom_vertexCountPoly (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    (v : Fin (a * M)) :
    clusterPullbackHom F (b := b) (M := M) ha
      (vertexCountPoly F (completeCountSpec (a * b) (a * M)) v) =
    vertexCountPoly F (completeCountSpec b M) (clusterOf ha v) := by
  dsimp only [vertexCountPoly, completeCountSpec]
  rw [map_sub, map_sum, map_one]
  congr 1
  have hX : ∀ f : Fin (combLists (a * b) (a * M)).length,
      clusterPullbackHom F (b := b) (M := M) ha (MvPolynomial.X f) =
        clusterPullbackVar F (b := b) (M := M) ha f := fun f => by
    simp [clusterPullbackHom]
  rw [Finset.sum_congr rfl fun f _ => hX f]
  let imgSet : Finset (Fin (combLists (a * b) (a * M)).length) :=
    (completeInc b M (clusterOf ha v)).toFinset.image (clusterLiftEdge ha)
  have hsub : imgSet ⊆ (completeInc (a * b) (a * M) v).toFinset := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    have hu : clusterOf ha v ∈ combEdgeSet b M e :=
      (mem_completeInc_iff b M (clusterOf ha v) e).mp (List.mem_toFinset.mp he)
    refine List.mem_toFinset.mpr ((mem_completeInc_iff (a * b) (a * M) v _).mpr ?_)
    rw [combEdgeSet_clusterLiftEdge]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun e₁ _ e₂ _ h => clusterLiftEdge_injective ha h]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [clusterPullbackVar]
  · intro f hf hnot
    dsimp only [clusterPullbackVar]
    cases hu : clusterUnliftEdge ha f with
    | none => rfl
    | some e =>
        exfalso
        have hf_eq := clusterLiftEdge_eq_of_unlift ha hu
        have hv_in : v ∈ combEdgeSet (a * b) (a * M) f :=
          (mem_completeInc_iff (a * b) (a * M) v f).mp (List.mem_toFinset.mp hf)
        rw [← hf_eq, combEdgeSet_clusterLiftEdge] at hv_in
        have hcl : clusterOf ha v ∈ combEdgeSet b M e := (Finset.mem_filter.mp hv_in).2
        have he_inc : e ∈ (completeInc b M (clusterOf ha v)).toFinset :=
          List.mem_toFinset.mpr ((mem_completeInc_iff b M (clusterOf ha v) e).mpr hcl)
        exact hnot (Finset.mem_image.mpr ⟨e, he_inc, hf_eq⟩)

/-- Every axiom polynomial of `Count_{a·b}(a·M)` pulls back under `clusterPullbackHom` to either
`0` or an axiom polynomial of `Count_b(M)`. -/
theorem clusterPullbackHom_axiom_mem (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    {f : MvPolynomial (Fin (combLists (a * b) (a * M)).length) F}
    (hf : f ∈ countQPolySystem F (a * b) (a * M)) :
    clusterPullbackHom F (b := b) (M := M) ha f = 0 ∨
      clusterPullbackHom F (b := b) (M := M) ha f ∈ countQPolySystem F b M := by
  dsimp only [countQPolySystem, countCompletePolySystem, countPolySystem] at hf
  rcases List.mem_append.mp hf with hv | hov
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    right
    rw [clusterPullbackHom_vertexCountPoly F ha v]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange (clusterOf ha v)))
  · obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hov
    dsimp only [overlapPairPolys, completeCountSpec] at hfv
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfv
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      let f₁ := (completeInc (a * b) (a * M) v).get i
      let f₂ := (completeInc (a * b) (a * M) v).get j
      have hne_f : f₁ ≠ f₂ := by
        intro heq
        have hnd : (completeInc (a * b) (a * M) v).Nodup := (List.nodup_finRange _).filter _
        have := (List.Nodup.get_inj_iff hnd).mp heq
        omega
      have hmap : clusterPullbackHom F (b := b) (M := M) ha
            (MvPolynomial.X f₁ * MvPolynomial.X f₂) =
          clusterPullbackVar F ha f₁ * clusterPullbackVar F ha f₂ := by
        simp [clusterPullbackHom]
      rw [hmap]
      dsimp only [clusterPullbackVar]
      cases hu1 : clusterUnliftEdge ha f₁ with
      | none => exact Or.inl (zero_mul _)
      | some e₁ =>
          cases hu2 : clusterUnliftEdge ha f₂ with
          | none => exact Or.inl (mul_zero _)
          | some e₂ =>
              right
              have hne_e : e₁ ≠ e₂ := fun heq => hne_f <| by
                rw [← clusterLiftEdge_eq_of_unlift ha hu1,
                  ← clusterLiftEdge_eq_of_unlift ha hu2, heq]
              have hv1 : v ∈ combEdgeSet (a * b) (a * M) f₁ :=
                (mem_completeInc_iff (a * b) (a * M) v f₁).mp (List.get_mem _ i)
              have hv2 : v ∈ combEdgeSet (a * b) (a * M) f₂ :=
                (mem_completeInc_iff (a * b) (a * M) v f₂).mp (List.get_mem _ j)
              rw [← clusterLiftEdge_eq_of_unlift ha hu1, combEdgeSet_clusterLiftEdge] at hv1
              rw [← clusterLiftEdge_eq_of_unlift ha hu2, combEdgeSet_clusterLiftEdge] at hv2
              have he1_inc : e₁ ∈ completeInc b M (clusterOf ha v) :=
                (mem_completeInc_iff b M (clusterOf ha v) e₁).mpr
                  ((mem_clusterLiftSet_iff ha e₁ v).mp hv1)
              have he2_inc : e₂ ∈ completeInc b M (clusterOf ha v) :=
                (mem_completeInc_iff b M (clusterOf ha v) e₂).mpr
                  ((mem_clusterLiftSet_iff ha e₂ v).mp hv2)
              obtain ⟨i', hi', hget1⟩ := List.mem_iff_getElem.mp he1_inc
              obtain ⟨j', hj', hget2⟩ := List.mem_iff_getElem.mp he2_inc
              have hij' : i' ≠ j' := fun h => hne_e (by rw [← hget1, ← hget2]; congr 1)
              have hmem_pair : ∀ (p q : Fin (completeInc b M (clusterOf ha v)).length),
                  p.val < q.val →
                  MvPolynomial.X ((completeInc b M (clusterOf ha v)).get p) *
                    MvPolynomial.X ((completeInc b M (clusterOf ha v)).get q) ∈
                    countQPolySystem F b M := fun p q hpq => by
                refine List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨clusterOf ha v, List.mem_finRange _, ?_⟩)
                dsimp only [overlapPairPolys, completeCountSpec]
                exact List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
                  List.mem_filterMap.mpr ⟨q, List.mem_finRange q, by simp [hpq]⟩⟩
              rcases Nat.lt_or_gt_of_ne hij' with hlt | hgt
              · have hmem := hmem_pair ⟨i', hi'⟩ ⟨j', hj'⟩ hlt
                simpa [List.get_eq_getElem, hget1, hget2] using hmem
              · have hmem := hmem_pair ⟨j', hj'⟩ ⟨i', hi'⟩ hgt
                rw [mul_comm]
                simpa [List.get_eq_getElem, hget1, hget2] using hmem
    · simp [hij] at hj

/-- **Composite Cluster Pullback of `ModQDesign` (`clusterPullbackModQDesign`):**
for ANY `a ≥ 1`, `b ≥ 1`, `M`, `d`, and `[Field F]`, pulling back any `ModQDesign M b d F` along
`clusterPullbackHom F ha` produces an explicit `ModQDesign (a * M) (a * b) d F` of the SAME
degree `d`. -/
noncomputable def clusterPullbackModQDesign {F : Type} [Field F] {a b M d : Nat} (ha : 1 ≤ a)
    (D : ModQDesign M b d F) : ModQDesign (a * M) (a * b) d F where
  eval :=
    let Φ : MvPolynomial (Fin (completeCountSpec (a * b) (a * M)).numE) F →ₐ[F]
        MvPolynomial (Fin (completeCountSpec b M).numE) F :=
      clusterPullbackHom F (b := b) (M := M) ha
    D.eval.comp Φ.toLinearMap
  eval_one_ne_zero := by
    let Φ : MvPolynomial (Fin (completeCountSpec (a * b) (a * M)).numE) F →ₐ[F]
        MvPolynomial (Fin (completeCountSpec b M).numE) F :=
      clusterPullbackHom F (b := b) (M := M) ha
    change D.eval (Φ 1) ≠ 0
    rw [map_one]
    exact D.eval_one_ne_zero
  eval_axiom_mul := fun P f hf hdeg => by
    let Φ : MvPolynomial (Fin (completeCountSpec (a * b) (a * M)).numE) F →ₐ[F]
        MvPolynomial (Fin (completeCountSpec b M).numE) F :=
      clusterPullbackHom F (b := b) (M := M) ha
    change D.eval (Φ (P * f)) = 0
    rw [map_mul]
    rcases clusterPullbackHom_axiom_mem F ha hf with h0 | hmem
    · change Φ f = 0 at h0
      rw [h0, mul_zero, map_zero]
    · have hP : polyDeg (Φ P) ≤ polyDeg P := polyDeg_clusterPullbackHom_le F ha P
      have hf' : polyDeg (Φ f) ≤ polyDeg f := polyDeg_clusterPullbackHom_le F ha f
      exact D.eval_axiom_mul (Φ P) (Φ f) hmem (by omega)
  eval_bool_mul := fun P f hdeg => by
    let Φ : MvPolynomial (Fin (completeCountSpec (a * b) (a * M)).numE) F →ₐ[F]
        MvPolynomial (Fin (completeCountSpec b M).numE) F :=
      clusterPullbackHom F (b := b) (M := M) ha
    change D.eval (Φ (P * (MvPolynomial.X f ^ 2 - MvPolynomial.X f))) = 0
    rw [map_mul, map_sub, map_pow]
    have hX : Φ (MvPolynomial.X f) =
        (clusterPullbackVar F (b := b) (M := M) ha f :
          MvPolynomial (Fin (completeCountSpec b M).numE) F) :=
      MvPolynomial.aeval_X (clusterPullbackVar F (b := b) (M := M) ha) f
    rw [hX]
    dsimp only [clusterPullbackVar]
    cases clusterUnliftEdge ha f with
    | none =>
        change D.eval (Φ P * ((0 : MvPolynomial (Fin (completeCountSpec b M).numE) F) ^ 2 - 0)) = 0
        have hz : Φ P * ((0 : MvPolynomial (Fin (completeCountSpec b M).numE) F) ^ 2 - 0) = 0 := by
          ring
        rw [hz, map_zero]
    | some e =>
        have hP : polyDeg (Φ P) ≤ polyDeg P := polyDeg_clusterPullbackHom_le F ha P
        exact D.eval_bool_mul (Φ P) e (by omega)

-- Single-step compiler for pulling a `PCProof` of `Count_{a·b}(a·M)` back to `Count_b(M)`.
private noncomputable def clusterPullbackPCStep (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a) :
    PCStep F (combLists (a * b) (a * M)).length → PCStep F (combLists b M).length
  | .axiomStep j =>
      let sysBig := countQPolySystem F (a * b) (a * M)
      let sysSmall := countQPolySystem F b M
      if hj : j < sysBig.length then
        let img := clusterPullbackHom F (b := b) (M := M) ha sysBig[j]
        if hm : ∃ k : Fin sysSmall.length, sysSmall[k.val] = img then
          .axiomStep hm.choose.val
        else .lincomb 0 0 0 0
      else .lincomb 0 0 0 0
  | .boolStep f =>
      match clusterUnliftEdge ha f with
      | some e => .boolStep e
      | none => .lincomb 0 0 0 0
  | .lincomb c₁ i₁ c₂ i₂ => .lincomb c₁ i₁ c₂ i₂
  | .mulVar idx f =>
      match clusterUnliftEdge ha f with
      | some e => .mulVar idx e
      | none => .lincomb 0 0 0 0

private theorem list_getD_map_hom {α β : Type} (f : α → β) (z₁ : α) (z₂ : β) (hz : f z₁ = z₂) :
    ∀ (l : List α) (i : Nat), (l.map f).getD i z₂ = f (l.getD i z₁)
  | [], _ => by simp [hz]
  | _ :: _, 0 => by simp
  | _ :: xs, i + 1 => by
      simp only [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa [List.getD_eq_getElem?_getD] using list_getD_map_hom f z₁ z₂ hz xs i

private theorem clusterPullbackPCStep_eval (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    (acc : List (MvPolynomial (Fin (combLists (a * b) (a * M)).length) F))
    (s : PCStep F (combLists (a * b) (a * M)).length) :
    pcEvalStep (countQPolySystem F b M) (acc.map (clusterPullbackHom F ha))
      (clusterPullbackPCStep F ha s) =
    clusterPullbackHom F ha (pcEvalStep (countQPolySystem F (a * b) (a * M)) acc s) := by
  let Φ := clusterPullbackHom F (b := b) (M := M) ha
  cases s with
  | axiomStep j =>
      let sysBig := countQPolySystem F (a * b) (a * M)
      let sysSmall := countQPolySystem F b M
      change pcEvalStep sysSmall (acc.map Φ)
        (if hj : j < sysBig.length then
          if hm : ∃ k : Fin sysSmall.length, sysSmall[k.val] = Φ sysBig[j] then
            .axiomStep hm.choose.val
          else .lincomb 0 0 0 0
        else .lincomb 0 0 0 0) = Φ (sysBig.getD j 0)
      split_ifs with hj hm
      · dsimp only [pcEvalStep]
        have hget1 : sysSmall.getD hm.choose.val 0 = sysSmall[hm.choose.val]'hm.choose.isLt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm.choose.isLt, Option.getD_some]
        have hget2 : sysBig.getD j 0 = sysBig[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        rw [hget1, hget2]
        exact hm.choose_spec
      · dsimp only [pcEvalStep]
        rw [zero_smul, add_zero]
        have hget2 : sysBig.getD j 0 = sysBig[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        rw [hget2]
        rcases clusterPullbackHom_axiom_mem F ha (List.getElem_mem hj) with h0 | hmem
        · exact h0.symm
        · exfalso
          obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
          exact hm ⟨⟨k, hk⟩, hkeq⟩
      · dsimp only [pcEvalStep]
        rw [zero_smul, add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none, map_zero]
  | boolStep f =>
      dsimp only [clusterPullbackPCStep, pcEvalStep]
      have hX : Φ (MvPolynomial.X f) = clusterPullbackVar F ha f := by simp [Φ, clusterPullbackHom]
      rw [map_sub, map_pow, hX]
      dsimp only [clusterPullbackVar]
      cases clusterUnliftEdge ha f with
      | none => simp [pcEvalStep]
      | some e => simp [pcEvalStep]
  | lincomb c₁ i₁ c₂ i₂ =>
      dsimp only [clusterPullbackPCStep, pcEvalStep]
      rw [list_getD_map_hom Φ 0 0 (map_zero Φ), list_getD_map_hom Φ 0 0 (map_zero Φ),
        map_add, map_smul, map_smul]
  | mulVar idx f =>
      dsimp only [clusterPullbackPCStep, pcEvalStep]
      have hX : Φ (MvPolynomial.X f) = clusterPullbackVar F ha f := by simp [Φ, clusterPullbackHom]
      rw [map_mul, hX]
      dsimp only [clusterPullbackVar]
      cases clusterUnliftEdge ha f with
      | none => simp [pcEvalStep]
      | some e =>
          simp only [pcEvalStep]
          rw [list_getD_map_hom Φ 0 0 (map_zero Φ)]

private theorem pcLinesAux_clusterPullback (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a) :
    ∀ (steps : List (PCStep F (combLists (a * b) (a * M)).length))
      (acc : List (MvPolynomial (Fin (combLists (a * b) (a * M)).length) F)),
      pcLinesAux (countQPolySystem F b M) (acc.map (clusterPullbackHom F ha))
        (steps.map (clusterPullbackPCStep F ha)) =
      (pcLinesAux (countQPolySystem F (a * b) (a * M)) acc steps).map (clusterPullbackHom F ha)
  | [], _ => rfl
  | s :: ss, acc => by
      simp only [List.map_cons, pcLinesAux]
      rw [clusterPullbackPCStep_eval F ha acc s, ← List.map_singleton, ← List.map_append]
      exact pcLinesAux_clusterPullback F ha ss (acc ++ [pcEvalStep _ acc s])

private theorem foldl_max_le_of_pointwise {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) :
    ∀ (l : List α) (a b : Nat), a ≤ b → (l.map f).foldl max a ≤ (l.map g).foldl max b
  | [], _, _, hab => hab
  | x :: xs, a, b, hab => by
      simp only [List.map_cons, List.foldl_cons]
      exact foldl_max_le_of_pointwise f g hfg xs (max a (f x)) (max b (g x))
        (max_le_max hab (hfg x))

/-- **Degree-Preserving Composite Cluster Pullback of Polynomial Calculus (`clusterPullback_pcProof`):**
every `PCProof F` of `Count_{a·b}(a·M)` (`1 ≤ a`) compiles step-for-step into a `PCProof F` of
`Count_b(M)` with `π'.deg ≤ π.deg` and identical step count. -/
noncomputable def clusterPullback_pcProof (F : Type) [CommRing F] {a b M : Nat} (ha : 1 ≤ a)
    (π : PCProof F (countQPolySystem F (a * b) (a * M))) :
    { π' : PCProof F (countQPolySystem F b M) //
      π'.deg ≤ π.deg ∧ π'.steps.length = π.steps.length } := by
  let Φ := clusterPullbackHom F (b := b) (M := M) ha
  have hlines : pcLines (countQPolySystem F b M) (π.steps.map (clusterPullbackPCStep F ha)) =
      (pcLines (countQPolySystem F (a * b) (a * M)) π.steps).map Φ := by
    simpa [pcLines] using pcLinesAux_clusterPullback F ha π.steps []
  refine ⟨{
    steps := π.steps.map (clusterPullbackPCStep F ha)
    last_one := by
      rw [hlines, List.getLast?_map, π.last_one]
      simp [Φ]
  }, ?_, by simp⟩
  dsimp only [PCProof.deg]
  rw [hlines, List.map_map]
  exact foldl_max_le_of_pointwise (fun p => polyDeg (Φ p)) polyDeg
    (polyDeg_clusterPullbackHom_le F ha) _ 0 0 (Nat.le_refl 0)

/-! ## Section 3: Unconditional Cross-Modulus `d`-Designs & `bikprs_ns_countQ_degree_lb` -/

/-- **Explicit BIKPRS Cross-Modulus `ModQDesign` Construction (`bikprs_cross_modulus_modQDesign`):**
constructs explicit high-degree `ModQDesign` functionals across all three non-dividing regimes:
1. Prime `q`, any `[Field F]` with `(q : F) ≠ 0`, `¬ (q ∣ N)`, `35 * 30804 * q ^ 2 ≤ N`:
   degree `((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2` (`= Ω(N / q²)`).
2. Composite `q = a * r` (`1 ≤ a`, `r` prime, `(r : F) ≠ 0`), `N = a * M`, `¬ (r ∣ M)`,
   `35 * 30804 * r ^ 2 ≤ M`: degree `((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2` (`= Ω(N / (a·r²))`).
3. Characteristic `0` (`[Field F] [CharZero F]`), any `q ≥ 1`, `q ≤ N`: sharp linear degree `N / q`. -/
theorem bikprs_cross_modulus_modQDesign :
    (∀ (F : Type) [Field F] {q N : Nat} [Fact q.Prime],
      (q : F) ≠ 0 → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      Nonempty (ModQDesign N q (((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2) F)) ∧
    (∀ (F : Type) [Field F] {a r M : Nat} [Fact r.Prime],
      1 ≤ a → (r : F) ≠ 0 → ¬ (r ∣ M) → 35 * 30804 * r ^ 2 ≤ M →
      Nonempty (ModQDesign (a * M) (a * r) (((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2) F)) ∧
    (∀ (F : Type) [Field F] [CharZero F] {q N : Nat},
      1 ≤ q → q ≤ N → Nonempty (ModQDesign N q (N / q) F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ q N _ hqF hndiv hN
    obtain ⟨D⟩ := bikpp_count_q_design_all_fields F hqF hndiv hN
    exact ⟨BIKPPDesign.toModQSpecDesign D⟩
  · intro F _ a r M _ ha hrF hndiv hM
    obtain ⟨D⟩ := bikpp_count_q_design_all_fields F hrF hndiv hM
    exact ⟨clusterPullbackModQDesign ha (BIKPPDesign.toModQSpecDesign D)⟩
  · intro F _ _ q N hq hqN
    exact ⟨charZero_modQDesign F hq hqN⟩

/-- **BIKPRS Unconditional Cross-Prime & Char-`0` Nullstellensatz Degree Lower Bound
(`bikprs_ns_countQ_degree_lb`):**
1. **Distinct primes (`CharP F p`, `p ≠ q`, `q` prime):** for every `N ≥ 35 * 30804 * q ^ 2` with
   `¬ (q ∣ N)`, EVERY `AlgNSRefutation F` and EVERY `PCProof F` of `Count_q(N)` requires linear
   degree `> ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2`.
2. **Characteristic `0` (`[CharZero F]`, any `q ≥ 2`, `q ≤ N`):** EVERY `AlgNSRefutation F` of
   `Count_q(N)` requires sharp linear degree `> N / q`.
3. **Composite modulus (`q = a * r`, `1 ≤ a`, `r` prime, `(r : F) ≠ 0`, `N = a * M`, `¬ (r ∣ M)`,
   `35 * 30804 * r ^ 2 ≤ M`):** EVERY `AlgNSRefutation F` and EVERY `PCProof F` of `Count_{a·r}(a·M)`
   requires linear degree `> ((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2` (even when `char(F) ∣ a`). -/
theorem bikprs_ns_countQ_degree_lb :
    (∀ (F : Type) [Field F] {p q N : Nat} [Fact p.Prime] [Fact q.Prime] [CharP F p],
      p ≠ q → ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (ModQDesign N q d F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg) ∧
      (∀ π : PCProof F (countQPolySystem F q N), d < π.deg)) ∧
    (∀ (F : Type) [Field F] [CharZero F] {q N : Nat},
      2 ≤ q → q ≤ N →
      Nonempty (ModQDesign N q (N / q) F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F q N), N / q < π.deg)) ∧
    (∀ (F : Type) [Field F] {a r M : Nat} [Fact r.Prime],
      1 ≤ a → (r : F) ≠ 0 → ¬ (r ∣ M) → 35 * 30804 * r ^ 2 ≤ M →
      let d := ((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2
      Nonempty (ModQDesign (a * M) (a * r) d F) ∧
      (∀ π : AlgNSRefutation F (countQPolySystem F (a * r) (a * M)), d < π.deg) ∧
      (∀ π : PCProof F (countQPolySystem F (a * r) (a * M)), d < π.deg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ p q N _ _ _ hne hndiv hN
    have hqF : (q : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp h0
      exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp hdvd)
    have hbg := bgip_bikpp_count_q_linear_lb_all_fields F hqF hndiv hN
    exact ⟨⟨BIKPPDesign.toModQSpecDesign hbg.1.some⟩, hbg.2.1, hbg.2.2⟩
  · intro F _ _ q N hq hqN
    have hq1 : 1 ≤ q := by omega
    let D := charZero_modQDesign F hq1 hqN
    exact ⟨⟨D⟩, fun π => modQDesign_ns_degree_gt D π⟩
  · intro F _ a r M _ ha hrF hndiv hM
    have hbg := bgip_bikpp_count_q_linear_lb_all_fields F hrF hndiv hM
    let D : ModQDesign (a * M) (a * r) (((M / (35 * r ^ 2)) / 604 / 3) / 8 - 2) F :=
      clusterPullbackModQDesign ha (BIKPPDesign.toModQSpecDesign hbg.1.some)
    refine ⟨⟨D⟩, fun π => modQDesign_ns_degree_gt D π, fun π => ?_⟩
    obtain ⟨π', hdeg_le, _⟩ := clusterPullback_pcProof F ha π
    exact lt_of_lt_of_le (hbg.2.2 π') hdeg_le

/-! ## Section 4: Unconditional Prime-Field Incomparability & `NS_ℚ` Non-Simulation -/

/-- **Unconditional `Count_p` vs. `Count_q` Degree-`1` vs. Unbounded Linear Degree Separation
(`bikprs_ns_countP_vs_countQ_degree_sep`):**
for all distinct primes `p ≠ q` and every degree threshold `D : Nat`:
1. There exists `N` (`¬ (p ∣ N)`) such that `Count_p(N)` has an exact degree-`1` refutation in
   `NS_{𝔽_p}` while EVERY refutation in `NS_{𝔽_q}`, `PC_{𝔽_q}`, and `NS_ℚ` has degree `> D`.
2. Symmetrically, there exists `N` (`¬ (q ∣ N)`) such that `Count_q(N)` has an exact degree-`1`
   refutation in `NS_{𝔽_q}` while EVERY refutation in `NS_{𝔽_p}`, `PC_{𝔽_p}`, and `NS_ℚ` has
   degree `> D`. -/
theorem bikprs_ns_countP_vs_countQ_degree_sep (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (D : Nat) :
    (∃ N : Nat, ¬ (p ∣ N) ∧
      (∃ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) p N), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod q) (countQPolySystem (ZMod q) p N), D < π.deg) ∧
      (∀ π : PCProof (ZMod q) (countQPolySystem (ZMod q) p N), D < π.deg) ∧
      (∀ π : AlgNSRefutation ℚ (countQPolySystem ℚ p N), D < π.deg)) ∧
    (∃ N : Nat, ¬ (q ∣ N) ∧
      (∃ π : AlgNSRefutation (ZMod q) (countQPolySystem (ZMod q) q N), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) q N), D < π.deg) ∧
      (∀ π : PCProof (ZMod p) (countQPolySystem (ZMod p) q N), D < π.deg) ∧
      (∀ π : AlgNSRefutation ℚ (countQPolySystem ℚ q N), D < π.deg)) := by
  have hdir : ∀ (r s : Nat) [Fact r.Prime] [Fact s.Prime], r ≠ s →
      ∃ N : Nat, ¬ (r ∣ N) ∧
        (∃ π : AlgNSRefutation (ZMod r) (countQPolySystem (ZMod r) r N), π.deg = 1) ∧
        (∀ π : AlgNSRefutation (ZMod s) (countQPolySystem (ZMod s) r N), D < π.deg) ∧
        (∀ π : PCProof (ZMod s) (countQPolySystem (ZMod s) r N), D < π.deg) ∧
        (∀ π : AlgNSRefutation ℚ (countQPolySystem ℚ r N), D < π.deg) := by
    intro r s _ _ hrs
    have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
    let K := (D + 3) * 8 * 3 * 604 * 35 * r ^ 2 + 35 * 30804 * r ^ 2
    let N := r * K + 1
    have hndiv : ¬ (r ∣ N) := by
      intro hdvd
      have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r K)).mp hdvd
      have hle : r ≤ 1 := Nat.le_of_dvd (by decide) h1
      omega
    have hK_le_rK : K ≤ r * K := Nat.le_mul_of_pos_left K (by omega : 0 < r)
    have hrN : r ≤ N := by
      have hK_pos : 1 ≤ K := by dsimp only [K]; nlinarith
      dsimp only [N]; nlinarith
    have hN_big : 35 * 30804 * r ^ 2 ≤ N := by
      have h1 : 35 * 30804 * r ^ 2 ≤ K := by dsimp only [K]; omega
      dsimp only [N]; omega
    have hD_le : D ≤ ((N / (35 * r ^ 2)) / 604 / 3) / 8 - 2 := by
      have hr2_pos : 0 < 35 * r ^ 2 := by positivity
      have h1 : (D + 3) * 8 * 3 * 604 * (35 * r ^ 2) ≤ N := by
        have hassoc : (D + 3) * 8 * 3 * 604 * (35 * r ^ 2) =
            (D + 3) * 8 * 3 * 604 * 35 * r ^ 2 := (Nat.mul_assoc _ 35 (r ^ 2)).symm
        have hstep : (D + 3) * 8 * 3 * 604 * (35 * r ^ 2) ≤ K := by
          rw [hassoc]; exact Nat.le_add_right _ _
        exact le_trans hstep (le_trans hK_le_rK (Nat.le_succ _))
      have h2 : (D + 3) * 8 * 3 * 604 ≤ N / (35 * r ^ 2) :=
        (Nat.le_div_iff_mul_le hr2_pos).mpr h1
      omega
    have hD_rat : D ≤ N / r := by
      have hr0 : 0 < r := by omega
      have h1 : r * D ≤ N := by
        have hDK : D ≤ K := by
          have hr2_pos : 1 ≤ r ^ 2 := by nlinarith
          have hassoc : (D + 3) * (8 * (3 * (604 * (35 * r ^ 2)))) =
              (D + 3) * 8 * 3 * 604 * 35 * r ^ 2 := by
            simp only [Nat.mul_assoc]
          have h1 : (D + 3) * (8 * (3 * (604 * (35 * r ^ 2)))) ≤ K := by
            rw [hassoc]; exact Nat.le_add_right _ _
          have h2 : 1 ≤ 8 * (3 * (604 * (35 * r ^ 2))) := by nlinarith
          have h3 : D + 3 ≤ (D + 3) * (8 * (3 * (604 * (35 * r ^ 2)))) :=
            Nat.le_mul_of_pos_right _ h2
          exact le_trans (by omega : D ≤ D + 3) (le_trans h3 h1)
        have hrDK : r * D ≤ r * K := Nat.mul_le_mul_left r hDK
        exact le_trans hrDK (Nat.le_succ _)
      exact (Nat.le_div_iff_mul_le hr0).mpr (by rw [Nat.mul_comm]; exact h1)
    have hlb := bikprs_ns_countQ_degree_lb.1 (ZMod s) (p := s) (q := r) (N := N)
      hrs.symm hndiv hN_big
    have hrat := bikprs_ns_countQ_degree_lb.2.1 ℚ (q := r) (N := N) hr2 hrN
    obtain ⟨hdeg1, _⟩ := ns_countP_exact_deg_one_over_charP (ZMod r) (by omega) hrN hndiv
    refine ⟨N, hndiv, hdeg1,
      fun π => lt_of_le_of_lt hD_le (hlb.2.1 π),
      fun π => lt_of_le_of_lt hD_le (hlb.2.2 π),
      fun π => lt_of_le_of_lt hD_rat (hrat.2 π)⟩
  exact ⟨hdir p q hne, hdir q p hne.symm⟩

/-- **Unconditional Non-Simulation of `NS_{𝔽_p}` by Characteristic-`0` `NS_ℚ` / `PC_ℚ` / `PCR_ℚ`
(`ns_rat_cannot_p_simulate_ns_fp`):**
for EVERY prime `p`, neither `NS_ℚ`, `PC_ℚ`, nor `PCR_ℚ` polynomially simulates `NS_{𝔽_p}`,
`PC_{𝔽_p}`, or `PCR_{𝔽_p}` respectively (witnessed by `expanderModQCNF p n`), complementing the
exact degree-`1` vs. linear `> N / p` separation on `Count_p(N)`. -/
theorem ns_rat_cannot_p_simulate_ns_fp (p : Nat) [Fact p.Prime] :
    ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod p)) ∧
    ¬ PSimulates (pcCNFSystem ℚ) (pcCNFSystem (ZMod p)) ∧
    ¬ PSimulates (pcrCNFSystem ℚ) (pcrCNFSystem (ZMod p)) := by
  have hp_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨C_s, hns_s⟩ := expanderModQCNF_zmodq_algNS_poly p
  obtain ⟨C_lb, hC_lb, hexp_pcr⟩ := expanderModQCNF_pcr_exp_lb p ℚ hp_rat
  let C_v := p
  let C_sz := 3 * p ^ 8 * (8 * p + 1) + 4
  have hV : ∀ n, (p - 1) * n ≤ C_v * (n + 2) := fun n => by
    dsimp only [C_v]; have : p - 1 ≤ p := Nat.sub_le p 1; nlinarith
  have hcs : ∀ n, cnfSize (expanderModQCNF p n) ≤ C_sz * (n + 2) :=
    fun n => (expanderModQCNF_props p n).2
  have hns_s' : ∀ n, ∃ π : (algNSCNFSystem (ZMod p)).Proof (expanderModQCNF p n),
      (algNSCNFSystem (ZMod p)).size π ≤ C_s * (n + 2) ^ 2 := fun n => by
    obtain ⟨π, hπ⟩ := hns_s n; exact ⟨π, hπ⟩
  have hpc_poly : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcCNFSystem (ZMod p)).Proof (expanderModQCNF p n),
        (pcCNFSystem (ZMod p)).size π ≤ C * (n + 2) ^ d := by
    obtain ⟨c, k, hsim⟩ := pc_p_simulates_algNS (ZMod p)
    let A := C_s + C_sz + C_v + 1
    refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
    obtain ⟨p0, hp0⟩ := hns_s' n
    obtain ⟨p1, hp1⟩ := hsim p0
    refine ⟨p1, le_trans hp1 ?_⟩
    have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    have hZ : (algNSCNFSystem (ZMod p)).size p0 + cnfSize (expanderModQCNF p n) + (p - 1) * n + 2 ≤
        A * (n + 2) ^ 2 := by
      have h1' := hcs n; have h2' := hV n
      have h1s : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
      dsimp only [A]; nlinarith
    calc c * ((algNSCNFSystem (ZMod p)).size p0 + cnfSize (expanderModQCNF p n) +
            (p - 1) * n + 2) ^ k
        ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (c * A ^ k) * (n + 2) ^ (max 1 (2 * k)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpcr_poly : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcrCNFSystem (ZMod p)).Proof (expanderModQCNF p n),
        (pcrCNFSystem (ZMod p)).size π ≤ C * (n + 2) ^ d := by
    obtain ⟨c, k, hsim⟩ := pcr_p_simulates_algNS (ZMod p)
    let A := C_s + C_sz + C_v + 1
    refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
    obtain ⟨p0, hp0⟩ := hns_s' n
    obtain ⟨p1, hp1⟩ := hsim p0
    refine ⟨p1, le_trans hp1 ?_⟩
    have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    have hZ : (algNSCNFSystem (ZMod p)).size p0 + cnfSize (expanderModQCNF p n) + (p - 1) * n + 2 ≤
        A * (n + 2) ^ 2 := by
      have h1' := hcs n; have h2' := hV n
      have h1s : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
      dsimp only [A]; nlinarith
    calc c * ((algNSCNFSystem (ZMod p)).size p0 + cnfSize (expanderModQCNF p n) +
            (p - 1) * n + 2) ^ k
        ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (c * A ^ k) * (n + 2) ^ (max 1 (2 * k)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hexp_pcr_sz : ∀ n, C_lb ≤ n → ∀ π : (pcrCNFSystem ℚ).Proof (expanderModQCNF p n),
      2 ^ (n / C_lb) ≤ (pcrCNFSystem ℚ).size π :=
    fun n hn π => ((hexp_pcr n hn).1 π).2
  obtain ⟨C_pc_lb, hC_pc_lb, hexp_pc_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc ℚ)
    (fun n => (p - 1) * n) (fun n => expanderModQCNF p n) hC_lb hV hcs hexp_pcr_sz
  obtain ⟨C_ns_lb, hC_ns_lb, hexp_ns_sz⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS ℚ)
    (fun n => (p - 1) * n) (fun n => expanderModQCNF p n) hC_lb hV hcs hexp_pcr_sz
  obtain ⟨Cpc, dpc, hdpc, hpc_ub⟩ := hpc_poly
  obtain ⟨Cpcr, dpcr, hdpcr, hpcr_ub⟩ := hpcr_poly
  refine ⟨?_, ?_, ?_⟩
  · exact not_pSimulates_of_poly_and_exp (fun n => (p - 1) * n) (fun n => expanderModQCNF p n)
      (by decide : 1 ≤ 2) hC_ns_lb hV hcs hns_s' hexp_ns_sz
  · exact not_pSimulates_of_poly_and_exp (fun n => (p - 1) * n) (fun n => expanderModQCNF p n)
      hdpc hC_pc_lb hV hcs hpc_ub hexp_pc_sz
  · exact not_pSimulates_of_poly_and_exp (fun n => (p - 1) * n) (fun n => expanderModQCNF p n)
      hdpcr hC_lb hV hcs hpcr_ub hexp_pcr_sz

/-- **Unconditional Prime-Field & Characteristic-`0` Algebraic Incomparability Bundle
(`bikprs_prime_field_ns_incomparable`):**
for all distinct primes `p ≠ q`, `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`,
`PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`, `NS_ℚ` does not `p`-simulate `NS_{𝔽_p}` (nor `NS_{𝔽_q}`), and
`Count_p(N)` vs. `Count_q(N)` separates `NS_{𝔽_p}`, `NS_{𝔽_q}`, and `NS_ℚ` by degree `1` vs.
arbitrary degree `> D`. -/
theorem bikprs_prime_field_ns_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
    PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
    PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) ∧
    ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod p)) ∧
    ¬ PSimulates (algNSCNFSystem ℚ) (algNSCNFSystem (ZMod q)) ∧
    (∀ D : Nat,
      (∃ N : Nat, ¬ (p ∣ N) ∧
        (∃ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) p N), π.deg = 1) ∧
        (∀ π : AlgNSRefutation (ZMod q) (countQPolySystem (ZMod q) p N), D < π.deg) ∧
        (∀ π : PCProof (ZMod q) (countQPolySystem (ZMod q) p N), D < π.deg) ∧
        (∀ π : AlgNSRefutation ℚ (countQPolySystem ℚ p N), D < π.deg)) ∧
      (∃ N : Nat, ¬ (q ∣ N) ∧
        (∃ π : AlgNSRefutation (ZMod q) (countQPolySystem (ZMod q) q N), π.deg = 1) ∧
        (∀ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) q N), D < π.deg) ∧
        (∀ π : PCProof (ZMod p) (countQPolySystem (ZMod p) q N), D < π.deg) ∧
        (∀ π : AlgNSRefutation ℚ (countQPolySystem ℚ q N), D < π.deg))) := by
  have hall := all_prime_algebraic_incomparability p q hne
  exact ⟨hall.1, hall.2.1, hall.2.2,
    (ns_rat_cannot_p_simulate_ns_fp p).1,
    (ns_rat_cannot_p_simulate_ns_fp q).1,
    bikprs_ns_countP_vs_countQ_degree_sep p q hne⟩

end PNP.BIKPRSCrossModulusDesignLowerBound
