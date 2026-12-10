/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommunicationComplexityClassesCore
import PNP.GPWBlockMinEntropyDensityRestore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Bernstein Inequality and `γ`-Subcube-Like Protocol Compression

This module formalizes the binary `γ`-subcube-like compression machinery and adaptive Bernstein
inequality of Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (2025),
*Searching for Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized Communication*,
ECCC Report TR25-096 (`https://eccc.weizmann.ac.il/report/2025/096/`),
`https://doi.org/10.48550/arXiv.2507.12124`:

1. **Min-Entropy, `γ`-Spread, and `(I, γ)`-Structured Variables (Section 1):**
   - Formalizes `subcubeSlice`, `IsFixedOn`, `IsSpread`, `IsStructured`, and `SubcubeNode` over
     arbitrary finite variable index types `VX, VY`, together with a direct equivalence bridge
     (`blockMinEntropyDense_iff_isSpread_two`) to
     `PNP.GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense` at binary alphabet `m = 2` and
     rational spread `γ = p / q`.
2. **Binary Greedy Density-Restoring Partition (`Lemma 15`, Section 2):**
   - Constructs `densityRestoringPartition` for any nonempty Boolean subset `X` and `0 < γ < 1`,
     proving pairwise disjointness, full coverage, `(I₀ ∪ K, γ)`-structure, the tail min-entropy
     bound `|P_j| ≥ tail_j · 2^{-γ |K_j|}`, and the finite telescoping tail-probability bound
     `Pr[p^{≥ j} ≤ t] ≤ t`.
3. **Algorithm 2 Conversion, Deficiency `D_∞`, `Fact 18`, and `Claims 19–20` (Section 3):**
   - Pads any `DetCommProtocol` to uniform depth `d'` (`padDetCommProtocol`, handling small `d < 5`
     without modifying outputs), builds the unpruned subcube-like conversion tree `alg2Build`, and
     proves `Fact 18` (`D_∞(v) ≤ D_∞(u) - (1 - γ) n_k + h_k`), `Claim 19`
     (`codim ≤ h / (1 - γ)` at every prefix depth), and `Claim 20` with the repaired factor
     `q_v^b · min(1, 2^{-x - 1} / q_v^b)` and explicit `q_v^b = 0` empty-branch guard.
4. **Adaptive Bernstein Inequality and `Lemma 17` Compression (Section 4):**
   - Proves `adaptive_bernstein_bound` (`Lemma 21`) over finite probability spaces via finite-support
     Abel summation (including the `+1` constant term in `E[e^{λ a_k}] ≤ 1 + λ/(ζ - λ) =
     ζ/(ζ - λ)` without improper integrals), and prunes `alg2Build` at codimension
     `< 7 d' / (1 - γ)` to establish `Lemma 17` (`general_to_subcube`) with error at most
     `exp (-d')`.

## References

- Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (2025), *Searching for
  Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized Communication*, ECCC Report
  TR25-096 (`https://eccc.weizmann.ac.il/report/2025/096/`),
  `https://doi.org/10.48550/arXiv.2507.12124`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `https://doi.org/10.1137/16M1082007`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RSSY25AdaptiveBernsteinAndSubcubeCore

open scoped BigOperators Classical
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.GPWBlockMinEntropyDensityRestore (BlockMinEntropyDense)

/-! ## Section 1: `γ`-Spread, `(I, γ)`-Structured Variables, and GPW Bridge -/

section SpreadAndStructured

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Subset of `X : Finset (V → Bool)` agreeing with pattern `β` on all coordinates in `K`. -/
noncomputable def subcubeSlice (X : Finset (V → Bool)) (K : Finset V) (β : V → Bool) :
    Finset (V → Bool) :=
  X.filter (fun x => ∀ v ∈ K, x v = β v)

/-- Membership characterization for `subcubeSlice`. -/
theorem mem_subcubeSlice_iff (X : Finset (V → Bool)) (K : Finset V) (β x : V → Bool) :
    x ∈ subcubeSlice X K β ↔ x ∈ X ∧ ∀ v ∈ K, x v = β v := by
  simp [subcubeSlice]

/-- `X` is fixed on coordinate set `I` if all `x ∈ X` share the same values on `I`. -/
def IsFixedOn (X : Finset (V → Bool)) (I : Finset V) : Prop :=
  ∃ a : V → Bool, ∀ x ∈ X, ∀ v ∈ I, x v = a v

/-- `X` is `γ`-spread on coordinate domain `U` if every slice on `K ⊆ U` has size at most
`|X| · 2 ^ (-γ · |K|)`. -/
def IsSpread (γ : ℝ) (X : Finset (V → Bool)) (U : Finset V) : Prop :=
  ∀ K : Finset V, K ⊆ U → ∀ β : V → Bool,
    ((subcubeSlice X K β).card : ℝ) ≤ (X.card : ℝ) * (2 : ℝ) ^ (-γ * (K.card : ℝ))

/-- `X` is `(I, γ)`-structured if `X` is nonempty, constant on `I`, and `γ`-spread on
`Finset.univ \ I`. -/
def IsStructured (γ : ℝ) (X : Finset (V → Bool)) (I : Finset V) : Prop :=
  X.Nonempty ∧ IsFixedOn X I ∧ IsSpread γ X (Finset.univ \ I)

/-- `IsFixedOn` passes to subsets and unions of disjointly fixed sets. -/
theorem isFixedOn_subset {X Y : Finset (V → Bool)} {I : Finset V}
    (hXY : Y ⊆ X) (hfix : IsFixedOn X I) : IsFixedOn Y I := by
  rcases hfix with ⟨a, ha⟩
  exact ⟨a, fun y hy v hv => ha y (hXY hy) v hv⟩

/-- Combining `IsFixedOn X I` with agreement with `β` on `K` gives `IsFixedOn (subcubeSlice X K β) (I ∪ K)`. -/
theorem isFixedOn_subcubeSlice_union {X : Finset (V → Bool)} {I K : Finset V} {β : V → Bool}
    (hfix : IsFixedOn X I) :
    IsFixedOn (subcubeSlice X K β) (I ∪ K) := by
  rcases hfix with ⟨a, ha⟩
  refine ⟨fun v => if v ∈ K then β v else a v, fun x hx v hv => ?_⟩
  rw [mem_subcubeSlice_iff] at hx
  by_cases hvK : v ∈ K
  · simp [hvK, hx.2 v hvK]
  · have hvI : v ∈ I := (Finset.mem_union.mp hv).resolve_right hvK
    simp [hvK, ha x hx.1 v hvI]

/-- Any `X` fixed on `I` injects into `(Finset.univ \ I) → Bool`, so `|X| ≤ 2 ^ (|V| - |I|)`. -/
theorem card_le_two_pow_sub_of_isFixedOn {X : Finset (V → Bool)} {I : Finset V}
    (hfix : IsFixedOn X I) :
    X.card ≤ 2 ^ (Fintype.card V - I.card) := by
  rcases hfix with ⟨a, ha⟩
  let Free := Finset.univ \ I
  let proj : (V → Bool) → ({v : V // v ∈ Free} → Bool) := fun x v => x v.1
  have hinj : Set.InjOn proj (X : Set (V → Bool)) := by
    intro x hx y hy hxy
    funext v
    by_cases hv : v ∈ I
    · rw [ha x hx v hv, ha y hy v hv]
    · have hvF : v ∈ Free := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      exact congrFun hxy ⟨v, hvF⟩
  have hle : X.card ≤ Fintype.card ({v : V // v ∈ Free} → Bool) := by
    calc X.card = (X.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({v : V // v ∈ Free} → Bool)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({v : V // v ∈ Free} → Bool) := Finset.card_univ
  have hfree : Fintype.card ({v : V // v ∈ Free} → Bool) = 2 ^ Free.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hcardF : Free.card = Fintype.card V - I.card := by
    dsimp only [Free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  rwa [hfree, hcardF] at hle

/-- Real log bound for a fixed set: `Real.logb 2 |X| ≤ |V| - |I|`. -/
theorem logb_card_le_of_isFixedOn {X : Finset (V → Bool)} {I : Finset V}
    (hX : X.Nonempty) (hfix : IsFixedOn X I) :
    Real.logb 2 (X.card : ℝ) ≤ (Fintype.card V : ℝ) - (I.card : ℝ) := by
  have hI_le : I.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ I)
  have hnat := card_le_two_pow_sub_of_isFixedOn hfix
  have hpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hr : (X.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card V - I.card) := by exact_mod_cast hnat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hr
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hsub : ((Fintype.card V - I.card : Nat) : ℝ) = (Fintype.card V : ℝ) - (I.card : ℝ) := by
    rw [Nat.cast_sub hI_le]
  linarith

/-- Any `IsStructured γ X I` set satisfies the spread bound on any `S ⊆ Finset.univ \ I`, giving
`|subcubeSlice X S β| ≤ |X| · 2 ^ (-γ · |S|)`. -/
theorem isStructured_slice_card_le {γ : ℝ} {X : Finset (V → Bool)} {I S : Finset V}
    (hstr : IsStructured γ X I) (hS : Disjoint S I) (β : V → Bool) :
    ((subcubeSlice X S β).card : ℝ) ≤ (X.card : ℝ) * (2 : ℝ) ^ (-γ * (S.card : ℝ)) := by
  have hSU : S ⊆ Finset.univ \ I := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hS hv⟩
  exact hstr.2.2 S hSU β

/-- The full space `Finset.univ : Finset (V → Bool)` is `(∅, γ)`-structured for every `γ ≤ 1`. -/
theorem univ_isStructured {γ : ℝ} (hγ : γ ≤ 1) :
    IsStructured γ (Finset.univ : Finset (V → Bool)) ∅ := by
  refine ⟨⟨fun _ => false, Finset.mem_univ _⟩, ⟨fun _ => false, fun _ _ _ h => by cases h⟩, ?_⟩
  intro K _ β
  let Free := Finset.univ \ K
  let e : {x : V → Bool // ∀ v ∈ K, x v = β v} ≃ ({v : V // v ∈ Free} → Bool) :=
    { toFun := fun x v => x.1 v.1
      invFun := fun f =>
        ⟨fun v => if h : v ∈ K then β v else f ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩,
         fun v hv => by simp [hv]⟩
      left_inv := fun x => by
        ext v
        by_cases hv : v ∈ K
        · simp [hv, x.2 v hv]
        · simp [hv]
      right_inv := fun f => by
        ext v
        have hv : v.1 ∉ K := (Finset.mem_sdiff.mp v.2).2
        simp [hv] }
  have hcard_slice : (subcubeSlice (Finset.univ : Finset (V → Bool)) K β).card =
      2 ^ (Fintype.card V - K.card) := by
    have h1 : (subcubeSlice (Finset.univ : Finset (V → Bool)) K β).card =
        Fintype.card {x : V → Bool // ∀ v ∈ K, x v = β v} := by
      rw [subcubeSlice, Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    dsimp only [Free]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
  have hcard_univ : (Finset.univ : Finset (V → Bool)).card = 2 ^ Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hK_le : K.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ K)
  have hpow_nat : (subcubeSlice (Finset.univ : Finset (V → Bool)) K β).card * 2 ^ K.card =
      (Finset.univ : Finset (V → Bool)).card := by
    rw [hcard_slice, hcard_univ, ← pow_add, Nat.sub_add_cancel hK_le]
  have hr : ((subcubeSlice (Finset.univ : Finset (V → Bool)) K β).card : ℝ) * (2 : ℝ) ^ K.card =
      ((Finset.univ : Finset (V → Bool)).card : ℝ) := by
    exact_mod_cast hpow_nat
  have hdiv : ((subcubeSlice (Finset.univ : Finset (V → Bool)) K β).card : ℝ) =
      ((Finset.univ : Finset (V → Bool)).card : ℝ) * (2 : ℝ) ^ (-(K.card : ℝ)) := by
    rw [← hr, mul_assoc, ← Real.rpow_natCast (2 : ℝ) K.card,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hdiv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) K.card]

end SpreadAndStructured

section GPWBridge

open PNP.TreeCPDensityCore (XDom xAgree)

/-- Convert a binary GPW `XDom N 2` (`Fin N → Fin 2`) vector into a Boolean vector `Fin N → Bool`. -/
def xDomTwoToBool {N : Nat} (x : XDom N 2) : Fin N → Bool :=
  fun v => decide (x v = 1)

/-- Convert a Boolean vector `Fin N → Bool` into a binary GPW `XDom N 2` (`Fin N → Fin 2`) vector. -/
def boolToXDomTwo {N : Nat} (x : Fin N → Bool) : XDom N 2 :=
  fun v => if x v then 1 else 0

/-- Round-trip inverse `boolToXDomTwo (xDomTwoToBool x) = x`. -/
theorem boolToXDomTwo_xDomTwoToBool {N : Nat} (x : XDom N 2) :
    boolToXDomTwo (xDomTwoToBool x) = x := by
  funext v
  by_cases h : x v = 1
  · simp [boolToXDomTwo, xDomTwoToBool, h]
  · have hv0 : x v = 0 := by
      apply Fin.ext
      have hlt : (x v).val < 2 := (x v).isLt
      have hne : (x v).val ≠ 1 := fun hv => h (Fin.ext hv)
      omega
    simp [boolToXDomTwo, xDomTwoToBool, h, hv0]

/-- Round-trip inverse `xDomTwoToBool (boolToXDomTwo x) = x`. -/
theorem xDomTwoToBool_boolToXDomTwo {N : Nat} (x : Fin N → Bool) :
    xDomTwoToBool (boolToXDomTwo x) = x := by
  funext v
  cases h : x v <;> simp [boolToXDomTwo, xDomTwoToBool, h]

/-- Injection `xDomTwoToBool` is injective. -/
theorem xDomTwoToBool_injective {N : Nat} : Function.Injective (@xDomTwoToBool N) := by
  intro x y h
  have h1 := congrArg boolToXDomTwo h
  rwa [boolToXDomTwo_xDomTwoToBool, boolToXDomTwo_xDomTwoToBool] at h1

private theorem xAgree_iff_forall_eq {N : Nat} (K : List (Fin N)) (β x : XDom N 2) :
    xAgree K β x = true ↔ ∀ v ∈ K.toFinset, xDomTwoToBool x v = xDomTwoToBool β v := by
  simp only [xAgree, List.all_eq_true, beq_iff_eq, List.mem_toFinset]
  constructor
  · intro h v hv
    have hv' := h v hv
    simp [xDomTwoToBool, hv']
  · intro h v hv
    have hv' := h v hv
    by_cases hx : x v = 1
    · have hb : β v = 1 := by simp [xDomTwoToBool, hx] at hv'; exact hv'
      rw [hx, hb]
    · have hb : β v ≠ 1 := by simp [xDomTwoToBool, hx] at hv'; exact hv'
      apply Fin.ext
      have h1 : (x v).val < 2 := (x v).isLt
      have h2 : (β v).val < 2 := (β v).isLt
      have hn1 : (x v).val ≠ 1 := fun h0 => hx (Fin.ext h0)
      have hn2 : (β v).val ≠ 1 := fun h0 => hb (Fin.ext h0)
      omega

/-- Exact equivalence between GPW's `BlockMinEntropyDense p q A J` at binary alphabet `m = 2`
and `IsSpread ((p : ℝ) / q)` on `(A.map xDomTwoToBool).toFinset` over `J.toFinset`. -/
theorem blockMinEntropyDense_iff_isSpread_two {N p q : Nat} (hq : 0 < q)
    (A : List (XDom N 2)) (hAnd : A.Nodup) (J : List (Fin N)) :
    BlockMinEntropyDense p q A J ↔
      IsSpread ((p : ℝ) / (q : ℝ)) (A.map xDomTwoToBool).toFinset J.toFinset := by
  have hcardA : (A.map xDomTwoToBool).toFinset.card = A.length := by
    rw [List.toFinset_card_of_nodup (hAnd.map xDomTwoToBool_injective), List.length_map]
  have hcard_filt : ∀ (K : List (Fin N)) (β : XDom N 2),
      (A.filter (xAgree K β)).length =
      (subcubeSlice (A.map xDomTwoToBool).toFinset K.toFinset (xDomTwoToBool β)).card := by
    intro K β
    have hnd_f : ((A.filter (xAgree K β)).map xDomTwoToBool).Nodup :=
      (hAnd.filter _).map xDomTwoToBool_injective
    rw [← List.length_map (f := xDomTwoToBool), ← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext z
    simp only [subcubeSlice, List.mem_toFinset, List.mem_map, List.mem_filter,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxA, hxag⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, fun v hv => (xAgree_iff_forall_eq K β x).mp hxag v (List.mem_toFinset.mpr hv)⟩
    · rintro ⟨⟨x, hxA, rfl⟩, hzag⟩
      exact ⟨x, ⟨hxA, (xAgree_iff_forall_eq K β x).mpr (fun v hv => hzag v (List.mem_toFinset.mp hv))⟩, rfl⟩
  have hpow_equiv : ∀ (c a k : Nat),
      c ^ q * 2 ^ (p * k) ≤ a ^ q ↔
      (c : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)) * (k : ℝ)) := by
    intro c a k
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ)) := by positivity
    have hpow_iff : c ^ q * 2 ^ (p * k) ≤ a ^ q ↔
        ((c : ℝ) ^ q * ((2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ))) ^ q) ≤ (a : ℝ) ^ q := by
      have h2pk : (2 : ℝ) ^ (p * k) = ((2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ))) ^ q := by
        rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        have hexp : ((p : ℝ) / (q : ℝ)) * (k : ℝ) * (q : ℝ) = ((p * k : Nat) : ℝ) := by
          push_cast; field_simp [hqne]
        rw [hexp, Real.rpow_natCast]
      constructor
      · intro h
        have hr : ((c ^ q * 2 ^ (p * k) : Nat) : ℝ) ≤ ((a ^ q : Nat) : ℝ) := by exact_mod_cast h
        push_cast at hr
        rwa [h2pk] at hr
      · intro h
        rw [← h2pk] at h
        have hr : (c : ℝ) ^ q * (2 : ℝ) ^ (p * k) ≤ (a : ℝ) ^ q := h
        exact_mod_cast hr
    rw [hpow_iff, ← mul_pow]
    have hr_iff : ((c : ℝ) * (2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ))) ^ q ≤ (a : ℝ) ^ q ↔
        (c : ℝ) * (2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ)) ≤ (a : ℝ) :=
      pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg a) (Nat.ne_of_gt hq)
    rw [hr_iff]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)) * (k : ℝ)))
      have hc2 : (2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ)) *
          (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)) * (k : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_mul, add_neg_cancel, Real.rpow_zero]
      rwa [mul_assoc, hc2, mul_one] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h (le_of_lt h2pos)
      have hc2 : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)) * (k : ℝ)) *
          (2 : ℝ) ^ (((p : ℝ) / (q : ℝ)) * (k : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_mul, neg_add_cancel, Real.rpow_zero]
      rwa [mul_assoc, hc2, mul_one] at hmul
  constructor
  · intro hB K hKJ β
    by_cases hKe : K = ∅
    · subst hKe
      simp only [subcubeSlice, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true, Finset.card_empty, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one,
        le_refl]
    · have hKL : K.toList ≠ [] := by
        intro hnil
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hKe
        have hmem : v ∈ K.toList := K.mem_toList.mpr hv
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      have hKL_nd : K.toList.Nodup := K.nodup_toList
      have hKL_sub : ∀ v ∈ K.toList, v ∈ J := fun v hv =>
        List.mem_toFinset.mp (hKJ (K.mem_toList.mp hv))
      have hKL_toFinset : K.toList.toFinset = K := by ext v; simp
      have hKL_len : K.toList.length = K.card := K.length_toList
      have hB' := hB K.toList hKL hKL_nd hKL_sub (boolToXDomTwo β)
      rw [hcard_filt K.toList (boolToXDomTwo β), hKL_toFinset, xDomTwoToBool_boolToXDomTwo,
        hKL_len] at hB'
      rw [hcardA]
      exact (hpow_equiv _ A.length K.card).mp hB'
  · intro hS K hKne hKnd hKsub β
    have hK_toFinset : K.toFinset ⊆ J.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hKsub v (List.mem_toFinset.mp hv))
    have hS' := hS K.toFinset hK_toFinset (xDomTwoToBool β)
    rw [hcardA, ← hcard_filt K β, List.toFinset_card_of_nodup hKnd] at hS'
    exact (hpow_equiv _ A.length K.length).mpr hS'

end GPWBridge

/-! ## Section 2: Greedy Binary Density-Restoring Partition (`Lemma 15`) -/

section DensityRestoringPartition

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A single piece produced by the binary greedy density-restoring partition: nonempty subset
`elems ⊆ X` together with the newly fixed coordinate set `K`. -/
structure CarvedSubcube (V : Type) where
  -- Nonempty subset of Boolean vectors forming this piece.
  elems : Finset (V → Bool)
  -- Newly fixed coordinates outside the ambient fixed set.
  K : Finset V

/- Finite candidate set of `(K, β)` pairs witnessing a violation of `γ`-spread of `R` on `U`. -/
private noncomputable def nonSpreadCands (γ : ℝ) (U : Finset V) (R : Finset (V → Bool)) :
    Finset (Finset V × (V → Bool)) :=
  (U.powerset ×ˢ R).filter (fun p =>
    (R.card : ℝ) * (2 : ℝ) ^ (-γ * (p.1.card : ℝ)) < ((subcubeSlice R p.1 p.2).card : ℝ))

private theorem nonSpreadCands_nonempty_of_not_isSpread {γ : ℝ} {U : Finset V}
    {R : Finset (V → Bool)} (hnot : ¬ IsSpread γ R U) :
    (nonSpreadCands γ U R).Nonempty := by
  unfold IsSpread at hnot
  push Not at hnot
  rcases hnot with ⟨K, hKU, β, hlt⟩
  have hpos_card : 0 < (subcubeSlice R K β).card := by
    have hnn : 0 ≤ (R.card : ℝ) * (2 : ℝ) ^ (-γ * (K.card : ℝ)) := by positivity
    exact_mod_cast lt_of_le_of_lt hnn hlt
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos_card
  have hx₀_mem := (mem_subcubeSlice_iff R K β x₀).mp hx₀
  have hslice_eq : subcubeSlice R K x₀ = subcubeSlice R K β := by
    ext x
    simp only [mem_subcubeSlice_iff]
    constructor
    · rintro ⟨hxR, hx⟩
      exact ⟨hxR, fun v hv => (hx v hv).trans (hx₀_mem.2 v hv)⟩
    · rintro ⟨hxR, hx⟩
      exact ⟨hxR, fun v hv => (hx v hv).trans (hx₀_mem.2 v hv).symm⟩
  refine ⟨(K, x₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hKU,
    hx₀_mem.1⟩, ?_⟩⟩
  rwa [hslice_eq]

private theorem densityCarveStep_exists {γ : ℝ} {U : Finset V} {R : Finset (V → Bool)}
    (hnot : ¬ IsSpread γ R U) :
    ∃ K : Finset V, ∃ P : Finset (V → Bool),
      P.Nonempty ∧ P ⊆ R ∧ K ⊆ U ∧ IsFixedOn P K ∧ IsSpread γ P (U \ K) ∧
      (R.card : ℝ) * (2 : ℝ) ^ (-γ * (K.card : ℝ)) < (P.card : ℝ) := by
  have hne := nonSpreadCands_nonempty_of_not_isSpread hnot
  obtain ⟨best, hbest_mem, hbest_max⟩ :=
    Finset.exists_max_image (nonSpreadCands γ U R) (fun p => p.1.card) hne
  rcases Finset.mem_filter.mp hbest_mem with ⟨hbest_prod, hbest_gt⟩
  rcases Finset.mem_product.mp hbest_prod with ⟨hK_pow, _⟩
  have hKU : best.1 ⊆ U := Finset.mem_powerset.mp hK_pow
  let K := best.1
  let P := subcubeSlice R K best.2
  have hP_pos : 0 < P.card := by
    have hnn : 0 ≤ (R.card : ℝ) * (2 : ℝ) ^ (-γ * (K.card : ℝ)) := by positivity
    exact_mod_cast lt_of_le_of_lt hnn hbest_gt
  have hP_ne : P.Nonempty := Finset.card_pos.mp hP_pos
  have hPR : P ⊆ R := Finset.filter_subset _ _
  have hP_fix : IsFixedOn P K :=
    ⟨best.2, fun x hx => (mem_subcubeSlice_iff R K best.2 x).mp hx |>.2⟩
  have hP_spread : IsSpread γ P (U \ K) := by
    by_contra hsp
    unfold IsSpread at hsp
    push Not at hsp
    rcases hsp with ⟨K', hK'sub, β', hlt'⟩
    have hK'ne : K'.Nonempty := by
      by_contra hK'e
      rw [Finset.not_nonempty_iff_eq_empty] at hK'e
      subst hK'e
      have hslice_all : subcubeSlice P ∅ β' = P := by ext x; simp [subcubeSlice]
      rw [hslice_all] at hlt'
      simp at hlt'
    have hP'_pos : 0 < (subcubeSlice P K' β').card := by
      have hnn : 0 ≤ (P.card : ℝ) * (2 : ℝ) ^ (-γ * (K'.card : ℝ)) := by positivity
      exact_mod_cast lt_of_le_of_lt hnn hlt'
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hP'_pos
    have hx₀_mem := (mem_subcubeSlice_iff P K' β' x₀).mp hx₀
    have hx₀_P := (mem_subcubeSlice_iff R K best.2 x₀).mp hx₀_mem.1
    have hslice_comb : subcubeSlice P K' β' = subcubeSlice R (K ∪ K') x₀ := by
      ext x
      simp only [mem_subcubeSlice_iff, Finset.mem_union]
      constructor
      · rintro ⟨hxP, hxK'⟩
        have hxP' := (mem_subcubeSlice_iff R K best.2 x).mp hxP
        refine ⟨hxP'.1, fun v hv => ?_⟩
        rcases hv with hvK | hvK'
        · exact (hxP'.2 v hvK).trans (hx₀_P.2 v hvK).symm
        · exact (hxK' v hvK').trans (hx₀_mem.2 v hvK').symm
      · rintro ⟨hxR, hxKK'⟩
        refine ⟨(mem_subcubeSlice_iff R K best.2 x).mpr
          ⟨hxR, fun v hvK => (hxKK' v (Or.inl hvK)).trans (hx₀_P.2 v hvK)⟩,
          fun v hvK' => (hxKK' v (Or.inr hvK')).trans (hx₀_mem.2 v hvK')⟩
    have hdisj : Disjoint K K' := by
      rw [Finset.disjoint_right]
      intro v hvK'
      exact (Finset.mem_sdiff.mp (hK'sub hvK')).2
    have hcard_union : (K ∪ K').card = K.card + K'.card := Finset.card_union_of_disjoint hdisj
    have hcomb_gt : (R.card : ℝ) * (2 : ℝ) ^ (-γ * ((K ∪ K').card : ℝ)) <
        ((subcubeSlice R (K ∪ K') x₀).card : ℝ) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ * (K'.card : ℝ)) := by positivity
      have hexp_eq : (2 : ℝ) ^ (-γ * ((K ∪ K').card : ℝ)) =
          (2 : ℝ) ^ (-γ * (K.card : ℝ)) * (2 : ℝ) ^ (-γ * (K'.card : ℝ)) := by
        rw [hcard_union, Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (R.card : ℝ) * (2 : ℝ) ^ (-γ * ((K ∪ K').card : ℝ))
          = ((R.card : ℝ) * (2 : ℝ) ^ (-γ * (K.card : ℝ))) * (2 : ℝ) ^ (-γ * (K'.card : ℝ)) := by
            rw [hexp_eq, mul_assoc]
        _ < (P.card : ℝ) * (2 : ℝ) ^ (-γ * (K'.card : ℝ)) :=
            mul_lt_mul_of_pos_right hbest_gt h2pos
        _ < ((subcubeSlice P K' β').card : ℝ) := hlt'
        _ = ((subcubeSlice R (K ∪ K') x₀).card : ℝ) := by rw [hslice_comb]
    have hKK'_sub : K ∪ K' ⊆ U := Finset.union_subset hKU (Finset.Subset.trans hK'sub Finset.sdiff_subset)
    have hcand : (K ∪ K', x₀) ∈ nonSpreadCands γ U R :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hKK'_sub, hx₀_P.1⟩,
        hcomb_gt⟩
    have hle_max := hbest_max (K ∪ K', x₀) hcand
    have hpos_K' : 0 < K'.card := hK'ne.card_pos
    dsimp only at hle_max
    rw [hcard_union] at hle_max
    dsimp only [K] at hle_max
    omega
  exact ⟨K, P, hP_ne, hPR, hKU, hP_fix, hP_spread, hbest_gt⟩

private noncomputable def densityCarveStep {γ : ℝ} {U : Finset V} {R : Finset (V → Bool)}
    (hnot : ¬ IsSpread γ R U) : Finset V × Finset (V → Bool) :=
  (Classical.choose (densityCarveStep_exists hnot),
   Classical.choose (Classical.choose_spec (densityCarveStep_exists hnot)))

private theorem densityCarveStep_spec {γ : ℝ} {U : Finset V} {R : Finset (V → Bool)}
    (hnot : ¬ IsSpread γ R U) :
    let step := densityCarveStep hnot
    step.2.Nonempty ∧ step.2 ⊆ R ∧ step.1 ⊆ U ∧ IsFixedOn step.2 step.1 ∧
    IsSpread γ step.2 (U \ step.1) ∧
    (R.card : ℝ) * (2 : ℝ) ^ (-γ * (step.1.card : ℝ)) < (step.2.card : ℝ) ∧
    (R \ step.2).card < R.card := by
  have hspec := Classical.choose_spec (Classical.choose_spec (densityCarveStep_exists hnot))
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
  obtain ⟨x, hx⟩ := hspec.1
  exact ⟨x, hspec.2.1 hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩

/-- Computable/classical greedy density-restoring partition (`Lemma 15`) of `R` over unfixed
coordinate domain `U`. -/
noncomputable def densityRestoringPartitionAux (γ : ℝ) (U : Finset V) (R : Finset (V → Bool)) :
    List (CarvedSubcube V) :=
  if _hR : R.Nonempty then
    if hsp : IsSpread γ R U then [⟨R, ∅⟩]
    else
      let step := densityCarveStep hsp
      ⟨step.2, step.1⟩ :: densityRestoringPartitionAux γ U (R \ step.2)
  else []
termination_by R.card
decreasing_by
  exact (densityCarveStep_spec hsp).2.2.2.2.2.2

/-- **Density-Restoring Partition (`Lemma 15`)** of a nonempty `(I₀, ·)`-fixed subset `X` with
parameter `γ ∈ (0, 1)`: returns a nonempty list of pairwise-disjoint `(I₀ ∪ p.K, γ)`-structured
pieces covering `X` and satisfying the tail min-entropy bound
`|p.elems| ≥ tail_j · 2 ^ (-γ · |p.K|)`. -/
noncomputable def densityRestoringPartition (γ : ℝ) (I₀ : Finset V) (X : Finset (V → Bool)) :
    List (CarvedSubcube V) :=
  densityRestoringPartitionAux γ (Finset.univ \ I₀) X

private theorem densityRestoringPartitionAux_ne_nil {γ : ℝ} {U : Finset V}
    {R : Finset (V → Bool)} (hR : R.Nonempty) :
    densityRestoringPartitionAux γ U R ≠ [] := by
  unfold densityRestoringPartitionAux
  simp only [hR, ↓reduceDIte]
  split_ifs <;> simp

private theorem densityRestoringPartitionAux_piece_spec {γ : ℝ} {U : Finset V} :
    ∀ (k : Nat) (R : Finset (V → Bool)), R.card ≤ k →
      ∀ p ∈ densityRestoringPartitionAux γ U R,
        p.elems.Nonempty ∧ p.elems ⊆ R ∧ p.K ⊆ U ∧ IsFixedOn p.elems p.K ∧
        IsSpread γ p.elems (U \ p.K)
  | 0, R, hk, p, hp => by
      have hRe : ¬ R.Nonempty := by
        intro ⟨x, hx⟩
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      unfold densityRestoringPartitionAux at hp
      simp only [hRe, ↓reduceDIte] at hp
      cases hp
  | k + 1, R, hk, p, hp => by
      unfold densityRestoringPartitionAux at hp
      by_cases hR : R.Nonempty
      · simp only [hR, ↓reduceDIte] at hp
        by_cases hsp : IsSpread γ R U
        · simp only [hsp, ↓reduceDIte] at hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨hR, Finset.Subset.refl _, Finset.empty_subset _,
            ⟨fun _ => false, fun _ _ _ h => by cases h⟩, ?_⟩
          simpa using hsp
        · simp only [hsp, ↓reduceDIte] at hp
          have hstep := densityCarveStep_spec hsp
          rcases List.mem_cons.mp hp with rfl | htail
          · exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩
          · have hlt : (R \ (densityCarveStep hsp).2).card ≤ k := by
              have := hstep.2.2.2.2.2.2
              omega
            have ih := densityRestoringPartitionAux_piece_spec k (R \ (densityCarveStep hsp).2)
              hlt p htail
            exact ⟨ih.1, Finset.Subset.trans ih.2.1 Finset.sdiff_subset, ih.2.2⟩
      · simp only [hR, ↓reduceDIte] at hp
        cases hp

private theorem densityRestoringPartitionAux_cover_disj_sum {γ : ℝ} {U : Finset V} :
    ∀ (k : Nat) (R : Finset (V → Bool)), R.card ≤ k →
      (∀ x, x ∈ R ↔ ∃ p ∈ densityRestoringPartitionAux γ U R, x ∈ p.elems) ∧
      (densityRestoringPartitionAux γ U R).Pairwise (fun a b => Disjoint a.elems b.elems) ∧
      ((densityRestoringPartitionAux γ U R).map (fun p => p.elems.card)).sum = R.card
  | 0, R, hk => by
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      subst hR0
      unfold densityRestoringPartitionAux
      simp only [Finset.not_nonempty_empty, ↓reduceDIte]
      exact ⟨fun x => by simp, List.Pairwise.nil, rfl⟩
  | k + 1, R, hk => by
      unfold densityRestoringPartitionAux
      by_cases hR : R.Nonempty
      · simp only [hR, ↓reduceDIte]
        by_cases hsp : IsSpread γ R U
        · simp only [hsp, ↓reduceDIte]
          exact ⟨fun x => by simp, List.pairwise_singleton _ _, by simp⟩
        · simp only [hsp, ↓reduceDIte]
          have hstep := densityCarveStep_spec hsp
          have hlt : (R \ (densityCarveStep hsp).2).card ≤ k := by
            have := hstep.2.2.2.2.2.2
            omega
          obtain ⟨hcov_t, hpw_t, hsum_t⟩ :=
            densityRestoringPartitionAux_cover_disj_sum k (R \ (densityCarveStep hsp).2) hlt
          refine ⟨?_, ?_, ?_⟩
          · intro x
            simp only [List.mem_cons, exists_eq_or_imp]
            constructor
            · intro hx
              by_cases hxP : x ∈ (densityCarveStep hsp).2
              · exact Or.inl hxP
              · exact Or.inr ((hcov_t x).mp (Finset.mem_sdiff.mpr ⟨hx, hxP⟩))
            · rintro (hxP | hxT)
              · exact hstep.2.1 hxP
              · exact (Finset.mem_sdiff.mp ((hcov_t x).mpr hxT)).1
          · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw_t⟩
            rw [Finset.disjoint_left]
            intro x hxP hxb
            have hxS : x ∈ R \ (densityCarveStep hsp).2 := (hcov_t x).mpr ⟨b, hb, hxb⟩
            exact (Finset.mem_sdiff.mp hxS).2 hxP
          · simp only [List.map_cons, List.sum_cons, hsum_t]
            have hsd : (R \ (densityCarveStep hsp).2).card + (densityCarveStep hsp).2.card = R.card := by
              rw [Finset.card_sdiff_of_subset hstep.2.1, Nat.sub_add_cancel (Finset.card_le_card hstep.2.1)]
            omega
      · simp only [hR, ↓reduceDIte]
        rw [Finset.not_nonempty_iff_eq_empty] at hR
        subst hR
        exact ⟨fun x => by simp, List.Pairwise.nil, rfl⟩

private theorem densityRestoringPartitionAux_tail_bound {γ : ℝ} {U : Finset V} :
    ∀ (k : Nat) (R : Finset (V → Bool)), R.card ≤ k →
      ∀ (idx : Nat) (hidx : idx < (densityRestoringPartitionAux γ U R).length),
        let ps := densityRestoringPartitionAux γ U R
        let tailCard : Nat := ((ps.drop idx).map (fun p => p.elems.card)).sum
        0 < tailCard ∧
        (tailCard : ℝ) * (2 : ℝ) ^ (-γ * ((ps[idx]'hidx).K.card : ℝ)) ≤
          ((ps[idx]'hidx).elems.card : ℝ)
  | 0, R, hk, idx, hidx => by
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      subst hR0
      unfold densityRestoringPartitionAux at hidx
      simp only [Finset.not_nonempty_empty, ↓reduceDIte] at hidx
      cases hidx
  | k + 1, R, hk, idx, hidx => by
      dsimp only
      by_cases hR : R.Nonempty
      · have hps_eq : densityRestoringPartitionAux γ U R =
            if hsp : IsSpread γ R U then [⟨R, ∅⟩]
            else let step := densityCarveStep hsp
                 ⟨step.2, step.1⟩ :: densityRestoringPartitionAux γ U (R \ step.2) := by
          conv_lhs => unfold densityRestoringPartitionAux
          simp only [hR, ↓reduceDIte]
        by_cases hsp : IsSpread γ R U
        · have hps : densityRestoringPartitionAux γ U R = [⟨R, ∅⟩] := by
            rw [hps_eq]; simp only [hsp, ↓reduceDIte]
          have hidx' : idx < ([⟨R, ∅⟩] : List (CarvedSubcube V)).length := hps ▸ hidx
          have hidx0 : idx = 0 := by simpa using hidx'
          subst hidx0
          simp only [hps, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, List.getElem_cons_zero, Finset.card_empty, Nat.cast_zero,
            mul_zero, Real.rpow_zero, mul_one, le_refl, and_true]
          exact hR.card_pos
        · have hps : densityRestoringPartitionAux γ U R =
              ⟨(densityCarveStep hsp).2, (densityCarveStep hsp).1⟩ ::
                densityRestoringPartitionAux γ U (R \ (densityCarveStep hsp).2) := by
            rw [hps_eq]; simp only [hsp, ↓reduceDIte]
          have hstep := densityCarveStep_spec hsp
          have hlt : (R \ (densityCarveStep hsp).2).card ≤ k := by
            have := hstep.2.2.2.2.2.2
            omega
          obtain ⟨_, _, hsum_t⟩ :=
            densityRestoringPartitionAux_cover_disj_sum k (R \ (densityCarveStep hsp).2) hlt
          cases idx with
          | zero =>
              have htot : (densityCarveStep hsp).2.card +
                  ((densityRestoringPartitionAux γ U (R \ (densityCarveStep hsp).2)).map
                    (fun p => p.elems.card)).sum = R.card := by
                rw [hsum_t, Finset.card_sdiff_of_subset hstep.2.1]
                have := Finset.card_le_card hstep.2.1
                omega
              simp only [hps, List.drop_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]
              rw [htot]
              exact ⟨hR.card_pos, le_of_lt hstep.2.2.2.2.2.1⟩
          | succ idx' =>
              have hidx' : idx' <
                  (densityRestoringPartitionAux γ U (R \ (densityCarveStep hsp).2)).length := by
                rw [hps, List.length_cons] at hidx
                omega
              have ih := densityRestoringPartitionAux_tail_bound k
                (R \ (densityCarveStep hsp).2) hlt idx' hidx'
              simpa only [hps, List.drop_succ_cons, List.getElem_cons_succ] using ih
      · unfold densityRestoringPartitionAux at hidx
        simp only [hR, ↓reduceDIte] at hidx
        cases hidx

/-- **Complete Specification of `densityRestoringPartition` (`Lemma 15`):**
For any `0 < γ < 1`, `I₀ : Finset V`, and `X` fixed on `I₀`, `pieces := densityRestoringPartition γ I₀ X`
satisfies:
1. `pieces ≠ []`;
2. every piece `p ∈ pieces` has `Disjoint p.K I₀`, `p.elems ⊆ X`, and `IsStructured γ p.elems (I₀ ∪ p.K)`;
3. `pieces` partitions `X` into pairwise disjoint pieces with `∑ p, |p.elems| = |X|`;
4. for every index `idx < pieces.length`, letting `tailCard := ∑_{j ≥ idx} |pieces[j].elems|`,
   `0 < tailCard` and `tailCard · 2 ^ (-γ · |pieces[idx].K|) ≤ |pieces[idx].elems|`, equivalently
   `log₂ |pieces[idx].elems| ≥ log₂ |X| - γ · |pieces[idx].K| - log₂ (|X| / tailCard)`. -/
theorem densityRestoringPartition_spec {γ : ℝ} (I₀ : Finset V) {X : Finset (V → Bool)}
    (hX : X.Nonempty) (hfix : IsFixedOn X I₀) :
    let pieces := densityRestoringPartition γ I₀ X
    pieces ≠ [] ∧
    (∀ p ∈ pieces, Disjoint p.K I₀ ∧ p.elems ⊆ X ∧ IsStructured γ p.elems (I₀ ∪ p.K)) ∧
    (∀ x, x ∈ X ↔ ∃ p ∈ pieces, x ∈ p.elems) ∧
    pieces.Pairwise (fun a b => Disjoint a.elems b.elems) ∧
    (pieces.map (fun p => p.elems.card)).sum = X.card ∧
    (∀ (idx : Nat) (hidx : idx < pieces.length),
      let tailCard : Nat := ((pieces.drop idx).map (fun p => p.elems.card)).sum
      0 < tailCard ∧
      (tailCard : ℝ) * (2 : ℝ) ^ (-γ * ((pieces[idx]'hidx).K.card : ℝ)) ≤
        ((pieces[idx]'hidx).elems.card : ℝ) ∧
      Real.logb 2 ((pieces[idx]'hidx).elems.card : ℝ) ≥
        Real.logb 2 (X.card : ℝ) - γ * ((pieces[idx]'hidx).K.card : ℝ) -
          Real.logb 2 ((X.card : ℝ) / (tailCard : ℝ))) := by
  intro pieces
  have hne : pieces ≠ [] := densityRestoringPartitionAux_ne_nil hX
  have hpc := densityRestoringPartitionAux_piece_spec (γ := γ) (U := Finset.univ \ I₀) X.card X (le_refl _)
  have hcd := densityRestoringPartitionAux_cover_disj_sum (γ := γ) (U := Finset.univ \ I₀) X.card X (le_refl _)
  have htb := densityRestoringPartitionAux_tail_bound (γ := γ) (U := Finset.univ \ I₀) X.card X (le_refl _)
  refine ⟨hne, fun p hp => ?_, hcd.1, hcd.2.1, hcd.2.2, fun idx hidx => ?_⟩
  · obtain ⟨hp_ne, hp_sub, hp_U, hp_fix, hp_sp⟩ := hpc p hp
    have hdisj : Disjoint p.K I₀ := by
      rw [Finset.disjoint_right]
      intro v hvI hvK
      exact (Finset.mem_sdiff.mp (hp_U hvK)).2 hvI
    have hfix_un : IsFixedOn p.elems (I₀ ∪ p.K) := by
      rcases isFixedOn_subset hp_sub hfix with ⟨a, ha⟩
      rcases hp_fix with ⟨b, hb⟩
      refine ⟨fun v => if v ∈ p.K then b v else a v, fun x hx v hv => ?_⟩
      by_cases hvK : v ∈ p.K
      · simp [hvK, hb x hx v hvK]
      · have hvI : v ∈ I₀ := (Finset.mem_union.mp hv).resolve_right hvK
        simp [hvK, ha x hx v hvI]
    have hdiff : Finset.univ \ (I₀ ∪ p.K) = (Finset.univ \ I₀) \ p.K := by
      ext v; simp [Finset.mem_sdiff, Finset.mem_union, not_or]
    refine ⟨hdisj, hp_sub, hp_ne, hfix_un, ?_⟩
    rwa [hdiff]
  · obtain ⟨ht_pos, hle_tail⟩ := htb idx hidx
    refine ⟨ht_pos, hle_tail, ?_⟩
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
    have ht_r_pos : (0 : ℝ) < ((((pieces.drop idx).map (fun p => p.elems.card)).sum : Nat) : ℝ) :=
      Nat.cast_pos.mpr ht_pos
    have hp_ne := (hpc (pieces[idx]'hidx) (List.getElem_mem hidx)).1
    have hp_pos : (0 : ℝ) < ((pieces[idx]'hidx).elems.card : ℝ) := Nat.cast_pos.mpr hp_ne.card_pos
    have hmul_pos : (0 : ℝ) < ((((pieces.drop idx).map (fun p => p.elems.card)).sum : Nat) : ℝ) *
        (2 : ℝ) ^ (-γ * ((pieces[idx]'hidx).K.card : ℝ)) := by positivity
    have hle_tail' : ((((pieces.drop idx).map (fun p => p.elems.card)).sum : Nat) : ℝ) *
        (2 : ℝ) ^ (-γ * ((pieces[idx]'hidx).K.card : ℝ)) ≤ ((pieces[idx]'hidx).elems.card : ℝ) :=
      hle_tail
    have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmul_pos hle_tail'
    rw [Real.logb_mul (ne_of_gt ht_r_pos) (by positivity),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog1
    rw [Real.logb_div (ne_of_gt hX_pos) (ne_of_gt ht_r_pos)]
    linarith

private theorem sum_fin_list_cast :
    ∀ ls : List Nat, (∑ idx : Fin ls.length, (ls[idx.1] : ℝ)) = (ls.sum : ℝ)
  | [] => by simp
  | a :: as => by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ,
        List.sum_cons, Nat.cast_add]
      rw [sum_fin_list_cast as]

/-- **6-Line Suffix-Sum Telescoping Bound** used in `Claim 20`:
Given any list `ls : List Nat`, the sum of `ls[idx]` over indices whose suffix sum
`(ls.drop idx).sum` is at most `thresh` never exceeds `thresh` (`0 ≤ thresh`). -/
theorem sum_filter_suffixSum_le {thresh : ℝ} (hth : 0 ≤ thresh) :
    ∀ ls : List Nat,
      (∑ idx : Fin ls.length,
        if (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh then (ls[idx.1] : ℝ) else 0) ≤ thresh
  | [] => by simpa using hth
  | a :: as => by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.drop_zero, List.sum_cons, List.getElem_cons_zero, List.drop_succ_cons,
        List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
      by_cases htop : ((a + as.sum : Nat) : ℝ) ≤ thresh
      · have hrest : ∀ idx : Fin as.length, (((as.drop idx.1).sum : Nat) : ℝ) ≤ thresh := by
          intro idx
          have hsub : (as.drop idx.1).sum ≤ as.sum := by
            have hsum_as : (as.take idx.1).sum + (as.drop idx.1).sum = as.sum := by
              rw [← List.sum_append, List.take_append_drop]
            omega
          have hr : (((as.drop idx.1).sum : Nat) : ℝ) ≤ ((a + as.sum : Nat) : ℝ) := by
            exact_mod_cast (Nat.le_trans hsub (Nat.le_add_left _ _))
          exact le_trans hr htop
        have hsum_rest :
            (∑ idx : Fin as.length,
              if (((as.drop idx.1).sum : Nat) : ℝ) ≤ thresh then (as[idx.1] : ℝ) else 0) =
            (as.sum : ℝ) := by
          have hcongr : ∀ idx : Fin as.length,
              (if (((as.drop idx.1).sum : Nat) : ℝ) ≤ thresh then (as[idx.1] : ℝ) else 0) =
              (as[idx.1] : ℝ) := fun idx => by simp only [hrest idx, ↓reduceIte]
          rw [Finset.sum_congr rfl (fun idx _ => hcongr idx), sum_fin_list_cast as]
        simp only [htop, ↓reduceIte, hsum_rest]
        rw [Nat.cast_add] at htop
        exact htop
      · simp only [htop, ↓reduceIte, zero_add]
        exact sum_filter_suffixSum_le hth as

end DensityRestoringPartition

/-! ## Section 3: Subcube-Like Protocol Trees, Padding, `Fact 18`, and `Claims 19–20` -/

section SubcubeProtocolTree

/-- Pruned `γ`-subcube-like protocol tree over `(VX → Bool) × (VY → Bool)` with outputs in `α`. -/
inductive SubcubeNode (VX VY α : Type) where
  | leaf (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
         (I : Finset VX) (J : Finset VY) (out : α)
  | branch (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
           (I : Finset VX) (J : Finset VY) (aliceMoved : Bool)
           (children : List (SubcubeNode VX VY α))

/-- Alice's active set `X_v` at a `SubcubeNode`. -/
def SubcubeNode.X {VX VY α : Type} : SubcubeNode VX VY α → Finset (VX → Bool)
  | .leaf X _ _ _ _ => X
  | .branch X _ _ _ _ _ => X

/-- Bob's active set `Y_v` at a `SubcubeNode`. -/
def SubcubeNode.Y {VX VY α : Type} : SubcubeNode VX VY α → Finset (VY → Bool)
  | .leaf _ Y _ _ _ => Y
  | .branch _ Y _ _ _ _ => Y

/-- Alice's fixed coordinate set `fix(X_v)` at a `SubcubeNode`. -/
def SubcubeNode.I {VX VY α : Type} : SubcubeNode VX VY α → Finset VX
  | .leaf _ _ I _ _ => I
  | .branch _ _ I _ _ _ => I

/-- Bob's fixed coordinate set `fix(Y_v)` at a `SubcubeNode`. -/
def SubcubeNode.J {VX VY α : Type} : SubcubeNode VX VY α → Finset VY
  | .leaf _ _ _ J _ => J
  | .branch _ _ _ J _ _ => J

/-- Codimension `|fix(X_v)| + |fix(Y_v)|` of a `SubcubeNode`. -/
def SubcubeNode.codim {VX VY α : Type} (t : SubcubeNode VX VY α) : Nat :=
  t.I.card + t.J.card

/-- All input pairs `(x, y)` reaching some unpruned leaf of `t : SubcubeNode VX VY α`. -/
noncomputable def SubcubeNode.coveredPairs {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    SubcubeNode VX VY α → Finset ((VX → Bool) × (VY → Bool))
  | .leaf X Y _ _ _ => X ×ˢ Y
  | .branch _ _ _ _ _ children =>
      children.foldr (fun w acc => w.coveredPairs ∪ acc) ∅

/-- Membership characterization for `SubcubeNode.coveredPairs`. -/
theorem SubcubeNode.mem_coveredPairs_branch {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY)
    (aliceMoved : Bool) (children : List (SubcubeNode VX VY α))
    (p : (VX → Bool) × (VY → Bool)) :
    p ∈ (SubcubeNode.branch X Y I J aliceMoved children).coveredPairs ↔
      ∃ w ∈ children, p ∈ w.coveredPairs := by
  induction children with
  | nil => simp [SubcubeNode.coveredPairs]
  | cons c cs ih =>
      simp only [SubcubeNode.coveredPairs, List.foldr_cons, Finset.mem_union, List.mem_cons,
        exists_eq_or_imp] at ih ⊢
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih.mp h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih.mpr h)

/-- Validity invariant for a pruned `γ`-subcube-like protocol tree of codimension at most `C`:
every node is `γ`-subcube-like of codimension `≤ C`, child rectangles are pairwise disjoint
subsets preserving the idle player's side and growing `fix`, and every leaf matches `Π`. -/
inductive IsValidSubcubeTree {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ C : ℝ) : SubcubeNode VX VY α → Prop where
  | leaf {X Y I J out} :
      IsStructured γ X I → IsStructured γ Y J →
      (I.card + J.card : ℝ) ≤ C →
      IsValidSubcubeTree γ C (.leaf X Y I J out)
  | branch {X Y I J aliceMoved children} :
      IsStructured γ X I → IsStructured γ Y J →
      (I.card + J.card : ℝ) ≤ C →
      (∀ w ∈ children, IsValidSubcubeTree γ C w) →
      (∀ w ∈ children, w.X ⊆ X ∧ w.Y ⊆ Y ∧ I ⊆ w.I ∧ J ⊆ w.J) →
      (∀ w ∈ children, if aliceMoved then w.Y = Y ∧ w.J = J else w.X = X ∧ w.I = I) →
      children.Pairwise (fun w₁ w₂ => Disjoint (w₁.X ×ˢ w₁.Y) (w₂.X ×ˢ w₂.Y)) →
      IsValidSubcubeTree γ C (.branch X Y I J aliceMoved children)

/-- Leaf soundness against deterministic protocol `prot`: every `(x, y)` at any leaf evaluates
`prot.eval x y` to that leaf's label `out`. -/
def SubcubeLeafAgrees {VX VY α : Type} (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    SubcubeNode VX VY α → Prop
  | .leaf X Y _ _ out => ∀ x ∈ X, ∀ y ∈ Y, prot.eval x y = out
  | .branch _ _ _ _ _ children => ∀ w ∈ children, SubcubeLeafAgrees prot w

/-- Any valid `SubcubeNode` satisfies `IsStructured` and `(codim : ℝ) ≤ C` at its root. -/
theorem IsValidSubcubeTree.root_props {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {γ C : ℝ} {t : SubcubeNode VX VY α}
    (hv : IsValidSubcubeTree γ C t) :
    IsStructured γ t.X t.I ∧ IsStructured γ t.Y t.J ∧ (t.codim : ℝ) ≤ C := by
  cases hv with
  | leaf hX hY hC => exact ⟨hX, hY, by simpa [SubcubeNode.codim, SubcubeNode.I, SubcubeNode.J] using hC⟩
  | branch hX hY hC _ _ _ _ =>
      exact ⟨hX, hY, by simpa [SubcubeNode.codim, SubcubeNode.I, SubcubeNode.J] using hC⟩

/-- Any pair `p ∈ t.coveredPairs` inside a valid `SubcubeNode` belongs to `t.X ×ˢ t.Y`. -/
theorem IsValidSubcubeTree.coveredPairs_subset {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {γ C : ℝ} {t : SubcubeNode VX VY α}
    (hv : IsValidSubcubeTree γ C t) : t.coveredPairs ⊆ t.X ×ˢ t.Y := by
  induction hv with
  | leaf _ _ _ => simp [SubcubeNode.coveredPairs, SubcubeNode.X, SubcubeNode.Y]
  | branch _ _ _ _ hsub _ _ ih =>
      intro p hp
      rw [SubcubeNode.mem_coveredPairs_branch] at hp
      rcases hp with ⟨w, hw, hpw⟩
      have hpw_w := ih w hw hpw
      rcases Finset.mem_product.mp hpw_w with ⟨hpx, hpy⟩
      have hws := hsub w hw
      exact Finset.mem_product.mpr ⟨hws.1 hpx, hws.2.1 hpy⟩

/-- Pad a `DetCommProtocol` to uniform depth `d` on all paths (`d' = max d 5` avoids small-`d`
`exp(-d)` degradation without modifying evaluation). -/
def padDetCommProtocol {X Y α : Type} : Nat → DetCommProtocol X Y α → DetCommProtocol X Y α
  | 0, π => π
  | d + 1, .leaf a =>
      .alice (fun _ => true) (padDetCommProtocol d (.leaf a)) (padDetCommProtocol d (.leaf a))
  | d + 1, .alice f l r => .alice f (padDetCommProtocol d l) (padDetCommProtocol d r)
  | d + 1, .bob g l r => .bob g (padDetCommProtocol d l) (padDetCommProtocol d r)

/-- Padding preserves evaluation identically on every input pair `(x, y)`. -/
theorem padDetCommProtocol_eval {X Y α : Type} :
    ∀ (d : Nat) (π : DetCommProtocol X Y α) (x : X) (y : Y),
      (padDetCommProtocol d π).eval x y = π.eval x y
  | 0, _, _, _ => rfl
  | d + 1, .leaf a, x, y => by
      dsimp only [padDetCommProtocol, DetCommProtocol.eval]
      simp [padDetCommProtocol_eval d (.leaf a) x y]
      rfl
  | d + 1, .alice f l r, x, y => by
      dsimp only [padDetCommProtocol, DetCommProtocol.eval]
      cases f x <;> simp [padDetCommProtocol_eval d]
  | d + 1, .bob g l r, x, y => by
      dsimp only [padDetCommProtocol, DetCommProtocol.eval]
      cases g y <;> simp [padDetCommProtocol_eval d]

/-- Predicate asserting that every root-to-leaf path in `π` has exact length `d`. -/
def isUniformDepth {X Y α : Type} : Nat → DetCommProtocol X Y α → Prop
  | 0, .leaf _ => True
  | 0, .alice _ _ _ => False
  | 0, .bob _ _ _ => False
  | _d + 1, .leaf _ => False
  | d + 1, .alice _ l r => isUniformDepth d l ∧ isUniformDepth d r
  | d + 1, .bob _ l r => isUniformDepth d l ∧ isUniformDepth d r

/-- If `π.ccCost ≤ d`, then `padDetCommProtocol d π` has uniform depth `d`. -/
theorem padDetCommProtocol_isUniformDepth {X Y α : Type} :
    ∀ (d : Nat) (π : DetCommProtocol X Y α), π.ccCost ≤ d → isUniformDepth d (padDetCommProtocol d π)
  | 0, .leaf _, _ => trivial
  | 0, .alice _ _ _, h => by simp [DetCommProtocol.ccCost] at h
  | 0, .bob _ _ _, h => by simp [DetCommProtocol.ccCost] at h
  | d + 1, .leaf a, _ =>
      ⟨padDetCommProtocol_isUniformDepth d (.leaf a) (Nat.zero_le d),
       padDetCommProtocol_isUniformDepth d (.leaf a) (Nat.zero_le d)⟩
  | d + 1, .alice _ l r, h => by
      simp only [DetCommProtocol.ccCost] at h
      exact ⟨padDetCommProtocol_isUniformDepth d l (by omega),
        padDetCommProtocol_isUniformDepth d r (by omega)⟩
  | d + 1, .bob _ l r, h => by
      simp only [DetCommProtocol.ccCost] at h
      exact ⟨padDetCommProtocol_isUniformDepth d l (by omega),
        padDetCommProtocol_isUniformDepth d r (by omega)⟩

/-- Unpruned Algorithm 2 tree storing the suffix-tail cardinality `tailCard` on each child edge
for exact `h_k` accounting and `Claim 20`. -/
private inductive Alg2Node (VX VY α : Type) where
  | leaf (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
         (I : Finset VX) (J : Finset VY) (out : α)
  | branch (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
           (I : Finset VX) (J : Finset VY) (aliceMoved : Bool)
           (leftChildren rightChildren : List (Alg2Node VX VY α × Nat))

private def Alg2Node.X {VX VY α : Type} : Alg2Node VX VY α → Finset (VX → Bool)
  | .leaf X _ _ _ _ => X
  | .branch X _ _ _ _ _ _ => X

private def Alg2Node.Y {VX VY α : Type} : Alg2Node VX VY α → Finset (VY → Bool)
  | .leaf _ Y _ _ _ => Y
  | .branch _ Y _ _ _ _ _ => Y

private def Alg2Node.I {VX VY α : Type} : Alg2Node VX VY α → Finset VX
  | .leaf _ _ I _ _ => I
  | .branch _ _ I _ _ _ _ => I

private def Alg2Node.J {VX VY α : Type} : Alg2Node VX VY α → Finset VY
  | .leaf _ _ _ J _ => J
  | .branch _ _ _ J _ _ _ => J

private def Alg2Node.codim {VX VY α : Type} (t : Alg2Node VX VY α) : Nat :=
  t.I.card + t.J.card

private noncomputable def alg2ChildrenFrom {V VX VY α : Type} [Fintype V] [DecidableEq V]
    (γ : ℝ) (I₀ : Finset V) (Sb : Finset (V → Bool))
    (mk : Finset (V → Bool) → Finset V → Alg2Node VX VY α) :
    List (Alg2Node VX VY α × Nat) :=
  if Sb.Nonempty then
    let ps := densityRestoringPartition γ I₀ Sb
    (List.finRange ps.length).map fun idx =>
      let p := ps[idx.1]'idx.isLt
      let tailCard := ((ps.drop idx.1).map (fun q => q.elems.card)).sum
      (mk p.elems (I₀ ∪ p.K), tailCard)
  else []

private noncomputable def alg2Build {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    DetCommProtocol (VX → Bool) (VY → Bool) α →
      Finset (VX → Bool) → Finset (VY → Bool) → Finset VX → Finset VY → Alg2Node VX VY α
  | .leaf out, X, Y, I, J => .leaf X Y I J out
  | .alice f l r, X, Y, I, J =>
      let X0 := X.filter (fun x => !f x)
      let X1 := X.filter (fun x => f x)
      let lc := if X0.Nonempty then
          let ps := densityRestoringPartition γ I X0
          (List.finRange ps.length).map fun idx =>
            let p := ps[idx.1]'idx.isLt
            let tailCard := ((ps.drop idx.1).map (fun q => q.elems.card)).sum
            (alg2Build γ l p.elems Y (I ∪ p.K) J, tailCard)
        else []
      let rc := if X1.Nonempty then
          let ps := densityRestoringPartition γ I X1
          (List.finRange ps.length).map fun idx =>
            let p := ps[idx.1]'idx.isLt
            let tailCard := ((ps.drop idx.1).map (fun q => q.elems.card)).sum
            (alg2Build γ r p.elems Y (I ∪ p.K) J, tailCard)
        else []
      .branch X Y I J true lc rc
  | .bob g l r, X, Y, I, J =>
      let Y0 := Y.filter (fun y => !g y)
      let Y1 := Y.filter (fun y => g y)
      let lc := if Y0.Nonempty then
          let ps := densityRestoringPartition γ J Y0
          (List.finRange ps.length).map fun idx =>
            let p := ps[idx.1]'idx.isLt
            let tailCard := ((ps.drop idx.1).map (fun q => q.elems.card)).sum
            (alg2Build γ l X p.elems I (J ∪ p.K), tailCard)
        else []
      let rc := if Y1.Nonempty then
          let ps := densityRestoringPartition γ J Y1
          (List.finRange ps.length).map fun idx =>
            let p := ps[idx.1]'idx.isLt
            let tailCard := ((ps.drop idx.1).map (fun q => q.elems.card)).sum
            (alg2Build γ r X p.elems I (J ∪ p.K), tailCard)
        else []
      .branch X Y I J false lc rc

private theorem alg2Build_alice_eq {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ)
    (f : (VX → Bool) → Bool) (l r : DetCommProtocol (VX → Bool) (VY → Bool) α)
    (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY) :
    alg2Build γ (.alice f l r) X Y I J =
      .branch X Y I J true
        (alg2ChildrenFrom γ I (X.filter (fun x => !f x)) (fun elems I' => alg2Build γ l elems Y I' J))
        (alg2ChildrenFrom γ I (X.filter (fun x => f x)) (fun elems I' => alg2Build γ r elems Y I' J)) :=
  rfl

private theorem alg2Build_bob_eq {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ)
    (g : (VY → Bool) → Bool) (l r : DetCommProtocol (VX → Bool) (VY → Bool) α)
    (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY) :
    alg2Build γ (.bob g l r) X Y I J =
      .branch X Y I J false
        (alg2ChildrenFrom γ J (Y.filter (fun y => !g y)) (fun elems J' => alg2Build γ l X elems I J'))
        (alg2ChildrenFrom γ J (Y.filter (fun y => g y)) (fun elems J' => alg2Build γ r X elems I J')) :=
  rfl

private noncomputable def Alg2Node.deficiency {VX VY α : Type} [Fintype VX] [Fintype VY]
    (t : Alg2Node VX VY α) : ℝ :=
  ((Fintype.card VX : ℝ) - (t.I.card : ℝ) - Real.logb 2 (t.X.card : ℝ)) +
  ((Fintype.card VY : ℝ) - (t.J.card : ℝ) - Real.logb 2 (t.Y.card : ℝ))

private theorem alg2Build_univ_deficiency {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) (π : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    (alg2Build γ π (Finset.univ : Finset (VX → Bool)) (Finset.univ : Finset (VY → Bool)) ∅ ∅).deficiency = 0 := by
  have hX : (alg2Build γ π Finset.univ Finset.univ ∅ ∅).X = Finset.univ := by
    cases π <;> rfl
  have hY : (alg2Build γ π Finset.univ Finset.univ ∅ ∅).Y = Finset.univ := by
    cases π <;> rfl
  have hI : (alg2Build γ π Finset.univ Finset.univ ∅ ∅).I = ∅ := by
    cases π <;> rfl
  have hJ : (alg2Build γ π Finset.univ Finset.univ ∅ ∅).J = ∅ := by
    cases π <;> rfl
  dsimp only [Alg2Node.deficiency]
  rw [hX, hY, hI, hJ]
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private noncomputable def alg2StepChildIdx {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool)) : Option (Nat × Alg2Node VX VY α × Nat) :=
  match t with
  | .leaf _ _ _ _ _ => none
  | .branch _ _ _ _ _ lc rc =>
      let all := lc ++ rc
      (List.finRange all.length).findSome? fun idx =>
        let entry := all[idx.1]'idx.isLt
        if p.1 ∈ entry.1.X ∧ p.2 ∈ entry.1.Y then some (idx.1, entry.1, entry.2) else none

private noncomputable def alg2NodeAt {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    Nat → Alg2Node VX VY α → (VX → Bool) × (VY → Bool) → Alg2Node VX VY α
  | 0, t, _ => t
  | k + 1, t, p =>
      match alg2StepChildIdx t p with
      | some (_, c, _) => alg2NodeAt k c p
      | none => t

private noncomputable def alg2PathAt {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    Nat → Alg2Node VX VY α → (VX → Bool) × (VY → Bool) → List Nat
  | 0, _, _ => []
  | k + 1, t, p =>
      match alg2StepChildIdx t p with
      | some (idx, c, _) => idx :: alg2PathAt k c p
      | none => []

private noncomputable def alg2HStep {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    Nat → Alg2Node VX VY α → (VX → Bool) × (VY → Bool) → ℝ
  | 0, t, p =>
      match t with
      | .leaf _ _ _ _ _ => 0
      | .branch X Y _ _ aliceMoved _ _ =>
          match alg2StepChildIdx t p with
          | some (_, _, tailCard) =>
              if aliceMoved then Real.logb 2 ((X.card : ℝ) / (tailCard : ℝ))
              else Real.logb 2 ((Y.card : ℝ) / (tailCard : ℝ))
          | none => 0
  | k + 1, t, p =>
      match alg2StepChildIdx t p with
      | some (_, c, _) => alg2HStep k c p
      | none => 0

private def Alg2Node.HasStructure {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) : Nat → Alg2Node VX VY α → Prop
  | 0, .leaf X Y I J _ => IsStructured γ X I ∧ IsStructured γ Y J
  | 0, .branch _ _ _ _ _ _ _ => False
  | _d + 1, .leaf _ _ _ _ _ => False
  | d + 1, .branch X Y I J aliceMoved lc rc =>
      IsStructured γ X I ∧ IsStructured γ Y J ∧
      (∀ e ∈ lc ++ rc, e.1.HasStructure γ d) ∧
      (∀ e ∈ lc ++ rc, e.1.X ⊆ X ∧ e.1.Y ⊆ Y ∧ I ⊆ e.1.I ∧ J ⊆ e.1.J) ∧
      (∀ e ∈ lc ++ rc, if aliceMoved then e.1.Y = Y ∧ e.1.J = J else e.1.X = X ∧ e.1.I = I) ∧
      (lc ++ rc).Pairwise (fun e₁ e₂ => Disjoint (e₁.1.X ×ˢ e₁.1.Y) (e₂.1.X ×ˢ e₂.1.Y)) ∧
      (∀ p ∈ X ×ˢ Y, ∃ e ∈ lc ++ rc, p ∈ e.1.X ×ˢ e.1.Y) ∧
      (∀ e ∈ lc ++ rc, 0 < e.2 ∧
        if aliceMoved then
          e.2 ≤ X.card ∧
          (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.I.card - I.card : Nat) : ℝ)) ≤ (e.1.X.card : ℝ)
        else
          e.2 ≤ Y.card ∧
          (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.J.card - J.card : Nat) : ℝ)) ≤ (e.1.Y.card : ℝ)) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        if aliceMoved then
          ((X.filter (fun x => ∃ e ∈ lc ++ rc, x ∈ e.1.X ∧
            1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
              (2 : ℝ) ^ (-τ) * (X.card : ℝ)
        else
          ((Y.filter (fun y => ∃ e ∈ lc ++ rc, y ∈ e.1.Y ∧
            1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
              (2 : ℝ) ^ (-τ) * (Y.card : ℝ))

private theorem alg2Build_props {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    ∀ (d : Nat) (π : DetCommProtocol (VX → Bool) (VY → Bool) α)
      (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY),
      isUniformDepth d π → IsStructured γ X I → IsStructured γ Y J →
      let t := alg2Build γ π X Y I J
      t.X = X ∧ t.Y = Y ∧ t.I = I ∧ t.J = J ∧ t.HasStructure γ d := by
  intro d
  induction d with
  | zero =>
      intro π X Y I J hdep hX hY
      cases π with
      | leaf out => exact ⟨rfl, rfl, rfl, rfl, ⟨hX, hY⟩⟩
      | alice _ _ _ => cases hdep
      | bob _ _ _ => cases hdep
  | succ d ih =>
      intro π X Y I J hdep hX hY
      cases π with
      | leaf _ => cases hdep
      | alice f l r =>
          rcases hdep with ⟨hdl, hdr⟩
          rw [alg2Build_alice_eq]
          dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J, Alg2Node.HasStructure]
          refine ⟨rfl, rfl, rfl, rfl, hX, hY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- child HasStructure
            intro e he
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (X.filter (fun x => !f x)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                exact (ih l _ Y (I ∪ _) J hdl hps.2.2 hY).2.2.2.2
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (X.filter (fun x => f x)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                exact (ih r _ Y (I ∪ _) J hdr hps.2.2 hY).2.2.2.2
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- subset monotonicity
            intro e he
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (X.filter (fun x => !f x)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l _ Y (I ∪ _) J hdl hps.2.2 hY
                dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J] at hrec
                dsimp only
                rw [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1]
                exact ⟨Finset.Subset.trans hps.2.1 (Finset.filter_subset _ _),
                  Finset.Subset.refl _, Finset.subset_union_left, Finset.Subset.refl _⟩
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (X.filter (fun x => f x)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r _ Y (I ∪ _) J hdr hps.2.2 hY
                dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J] at hrec
                dsimp only
                rw [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1]
                exact ⟨Finset.Subset.trans hps.2.1 (Finset.filter_subset _ _),
                  Finset.Subset.refl _, Finset.subset_union_left, Finset.Subset.refl _⟩
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- idle player preserved
            intro e he
            simp only [↓reduceIte]
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (X.filter (fun x => !f x)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l _ Y (I ∪ _) J hdl hps.2.2 hY
                exact ⟨hrec.2.1, hrec.2.2.2.1⟩
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (X.filter (fun x => f x)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r _ Y (I ∪ _) J hdr hps.2.2 hY
                exact ⟨hrec.2.1, hrec.2.2.2.1⟩
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- subset monotonicity / pairwise disjointness
            have hpw_side : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Xb : Finset (VX → Bool)) (hsub : isUniformDepth d subP)
                (hXb_sub : Xb ⊆ X),
                (alg2ChildrenFrom γ I Xb (fun elems I' => alg2Build γ subP elems Y I' J)).Pairwise
                  (fun e₁ e₂ => Disjoint (e₁.1.X ×ˢ e₁.1.Y) (e₂.1.X ×ˢ e₂.1.Y)) := by
              intro subP Xb hsub hXb_sub
              dsimp only [alg2ChildrenFrom]
              by_cases hXb : Xb.Nonempty
              · simp only [hXb, ↓reduceIte]
                have hspec := densityRestoringPartition_spec (γ := γ) I hXb
                  (isFixedOn_subset hXb_sub hX.2.1)
                have hpw := hspec.2.2.2.1
                let ps := densityRestoringPartition γ I Xb
                have hpw_idx : (List.finRange ps.length).Pairwise (fun i j : Fin ps.length =>
                    Disjoint (ps[i.1]'i.isLt).elems (ps[j.1]'j.isLt).elems) := by
                  rw [List.pairwise_iff_getElem]
                  intro i j hi hj hij
                  have hi' : i < ps.length := by simpa using hi
                  have hj' : j < ps.length := by simpa using hj
                  have hij' : i < j := hij
                  simp only [List.getElem_finRange]
                  exact (List.pairwise_iff_getElem.mp hpw) i j hi' hj' hij'
                rw [List.pairwise_map]
                refine hpw_idx.imp ?_
                intro i j hdisj
                have hpsi := hspec.2.1 _ (List.getElem_mem i.isLt)
                have hpsj := hspec.2.1 _ (List.getElem_mem j.isLt)
                have hreci := ih subP _ Y (I ∪ _) J hsub hpsi.2.2 hY
                have hrecj := ih subP _ Y (I ∪ _) J hsub hpsj.2.2 hY
                dsimp only
                rw [hreci.1, hrecj.1]
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
              · simp only [hXb, ↓reduceIte, List.Pairwise.nil]
            refine List.pairwise_append.mpr ⟨hpw_side l _ hdl (Finset.filter_subset _ _),
              hpw_side r _ hdr (Finset.filter_subset _ _), fun e₁ he₁ e₂ he₂ => ?_⟩
            have he1_f : ∀ x ∈ e₁.1.X, f x = false := by
              dsimp only [alg2ChildrenFrom] at he₁
              by_cases h0 : (X.filter (fun x => !f x)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he₁
                rcases he₁ with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l _ Y (I ∪ _) J hdl hps.2.2 hY
                intro x hx
                rw [hrec.1] at hx
                have := (Finset.mem_filter.mp (hps.2.1 hx)).2
                simpa using this
              · simp only [h0, ↓reduceIte] at he₁; cases he₁
            have he2_t : ∀ x ∈ e₂.1.X, f x = true := by
              dsimp only [alg2ChildrenFrom] at he₂
              by_cases h1 : (X.filter (fun x => f x)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he₂
                rcases he₂ with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) I h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r _ Y (I ∪ _) J hdr hps.2.2 hY
                intro x hx
                rw [hrec.1] at hx
                exact (Finset.mem_filter.mp (hps.2.1 hx)).2
              · simp only [h1, ↓reduceIte] at he₂; cases he₂
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            have hfalse := he1_f p.1 (Finset.mem_product.mp hp1).1
            have htrue := he2_t p.1 (Finset.mem_product.mp hp2).1
            rw [hfalse] at htrue; cases htrue
          · -- full cover of X × Y
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨hxX, hyY⟩
            by_cases hfx : f p.1 = true
            · have h1ne : (X.filter (fun x => f x)).Nonempty :=
                ⟨p.1, Finset.mem_filter.mpr ⟨hxX, hfx⟩⟩
              have hspec := densityRestoringPartition_spec (γ := γ) I h1ne
                (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
              obtain ⟨q, hqm, hxp⟩ := (hspec.2.2.1 p.1).mp (Finset.mem_filter.mpr ⟨hxX, hfx⟩)
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqm
              have hrec := ih r _ Y (I ∪ _) J hdr (hspec.2.1 _ hqm).2.2 hY
              let ps := densityRestoringPartition γ I (X.filter (fun x => f x))
              have hmem : ∃ e ∈ alg2ChildrenFrom γ I (X.filter (fun x => f x))
                  (fun elems I' => alg2Build γ r elems Y I' J),
                  e.1 = alg2Build γ r ps[idx].elems Y (I ∪ ps[idx].K) J := by
                dsimp only [alg2ChildrenFrom]
                simp only [h1ne, ↓reduceIte]
                exact ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, rfl⟩
              rcases hmem with ⟨e, he_mem, he_eq⟩
              refine ⟨e, List.mem_append_right _ he_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
              · rw [he_eq]; dsimp only [Alg2Node.X] at hrec; rwa [hrec.1]
              · rw [he_eq]; dsimp only [Alg2Node.Y] at hrec; rwa [hrec.2.1]
            · have hfx' : f p.1 = false := Bool.eq_false_iff.mpr hfx
              have h0ne : (X.filter (fun x => !f x)).Nonempty :=
                ⟨p.1, Finset.mem_filter.mpr ⟨hxX, by simp [hfx']⟩⟩
              have hspec := densityRestoringPartition_spec (γ := γ) I h0ne
                (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
              obtain ⟨q, hqm, hxp⟩ := (hspec.2.2.1 p.1).mp (Finset.mem_filter.mpr ⟨hxX, by simp [hfx']⟩)
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqm
              have hrec := ih l _ Y (I ∪ _) J hdl (hspec.2.1 _ hqm).2.2 hY
              let ps := densityRestoringPartition γ I (X.filter (fun x => !f x))
              have hmem : ∃ e ∈ alg2ChildrenFrom γ I (X.filter (fun x => !f x))
                  (fun elems I' => alg2Build γ l elems Y I' J),
                  e.1 = alg2Build γ l ps[idx].elems Y (I ∪ ps[idx].K) J := by
                dsimp only [alg2ChildrenFrom]
                simp only [h0ne, ↓reduceIte]
                exact ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, rfl⟩
              rcases hmem with ⟨e, he_mem, he_eq⟩
              refine ⟨e, List.mem_append_left _ he_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
              · rw [he_eq]; dsimp only [Alg2Node.X] at hrec; rwa [hrec.1]
              · rw [he_eq]; dsimp only [Alg2Node.Y] at hrec; rwa [hrec.2.1]
          · -- tail bound per edge
            intro e he
            simp only [↓reduceIte]
            have hside : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Xb : Finset (VX → Bool)) (hsub : isUniformDepth d subP)
                (hXb_sub : Xb ⊆ X),
                e ∈ alg2ChildrenFrom γ I Xb (fun elems I' => alg2Build γ subP elems Y I' J) →
                0 < e.2 ∧ e.2 ≤ X.card ∧
                (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.I.card - I.card : Nat) : ℝ)) ≤ (e.1.X.card : ℝ) := by
              intro subP Xb hsub hXb_sub he_mem
              dsimp only [alg2ChildrenFrom] at he_mem
              by_cases hXb : Xb.Nonempty
              · simp only [hXb, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he_mem
                rcases he_mem with ⟨idx, rfl⟩
                let ps := densityRestoringPartition γ I Xb
                have hspec := densityRestoringPartition_spec (γ := γ) I hXb
                  (isFixedOn_subset hXb_sub hX.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have htb := hspec.2.2.2.2.2 idx.1 idx.isLt
                have hrec := ih subP _ Y (I ∪ _) J hsub hps.2.2 hY
                dsimp only
                rw [hrec.1, hrec.2.2.1]
                have hcard_tail_le :
                    ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum ≤ X.card := by
                  have hsum_drop : ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum ≤
                      (ps.map (fun q => q.elems.card)).sum := by
                    have hsum_eq :
                        ((List.take idx.1 ps).map (fun q => q.elems.card)).sum +
                        ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum =
                        (ps.map (fun q => q.elems.card)).sum := by
                      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
                    omega
                  dsimp only [ps] at hsum_drop
                  rw [hspec.2.2.2.2.1] at hsum_drop
                  exact le_trans hsum_drop (Finset.card_le_card hXb_sub)
                have hcard_union : (I ∪ (ps[idx.1]'idx.isLt).K).card - I.card =
                    (ps[idx.1]'idx.isLt).K.card := by
                  dsimp only [ps]
                  rw [Finset.card_union_of_disjoint hps.1.symm]
                  omega
                rw [hcard_union]
                dsimp only [ps] at htb ⊢
                exact ⟨htb.1, hcard_tail_le, htb.2.1⟩
              · simp only [hXb, ↓reduceIte] at he_mem; cases he_mem
            rw [List.mem_append] at he
            rcases he with he | he
            · exact hside l _ hdl (Finset.filter_subset _ _) he
            · exact hside r _ hdr (Finset.filter_subset _ _) he
          · -- Claim 20 tail bound on X
            intro τ hτ
            simp only [↓reduceIte]
            let X0 := X.filter (fun x => !f x)
            let X1 := X.filter (fun x => f x)
            have hhalf_bound : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Xb : Finset (VX → Bool)) (hsub : isUniformDepth d subP)
                (hXb_sub : Xb ⊆ X),
                ((Xb.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I Xb
                    (fun elems I' => alg2Build γ subP elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                (2 : ℝ) ^ (-τ - 1) * (X.card : ℝ) := by
              intro subP Xb hsub hXb_sub
              by_cases hXb : Xb.Nonempty
              · have hspec := densityRestoringPartition_spec (γ := γ) I hXb
                  (isFixedOn_subset hXb_sub hX.2.1)
                let ps := densityRestoringPartition γ I Xb
                let ls := ps.map (fun q => q.elems.card)
                let thresh : ℝ := (2 : ℝ) ^ (-τ - 1) * (X.card : ℝ)
                have hthresh_nn : 0 ≤ thresh := by positivity
                have hsum_ls := sum_filter_suffixSum_le hthresh_nn ls
                have hfilt_sub :
                    Xb.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I Xb
                        (fun elems I' => alg2Build γ subP elems Y I' J),
                      x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ))) ⊆
                    (Finset.univ.filter (fun idx : Fin ps.length =>
                      (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh)).biUnion
                        (fun idx => (ps[idx.1]'idx.isLt).elems) := by
                  intro x hx
                  rcases Finset.mem_filter.mp hx with ⟨hxXb, e, he_mem, hxe, hlog⟩
                  dsimp only [alg2ChildrenFrom] at he_mem
                  simp only [hXb, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he_mem
                  rcases he_mem with ⟨idx, rfl⟩
                  have hps_idx := hspec.2.1 _ (List.getElem_mem idx.isLt)
                  have hrec := ih subP _ Y (I ∪ _) J hsub hps_idx.2.2 hY
                  dsimp only at hxe hlog
                  rw [hrec.1] at hxe
                  have htail_pos : 0 < ((ls.drop idx.1).sum) := by
                    simpa [ls, List.map_drop] using (hspec.2.2.2.2.2 idx.1 idx.isLt).1
                  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.1.card_pos
                  have htail_r_pos : (0 : ℝ) < ((ls.drop idx.1).sum : ℝ) := Nat.cast_pos.mpr htail_pos
                  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
                  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
                    (div_pos hX_pos (by simpa [ls, List.map_drop] using htail_r_pos))] at hrpow
                  have hle_th : (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh := by
                    have h1 : (2 : ℝ) ^ (1 + τ) * (((ls.drop idx.1).sum : Nat) : ℝ) ≤ (X.card : ℝ) := by
                      have hdiv : (2 : ℝ) ^ (1 + τ) ≤ (X.card : ℝ) / (((ls.drop idx.1).sum : Nat) : ℝ) := by
                        simpa [ls, List.map_drop] using hrpow
                      exact (le_div_iff₀ htail_r_pos).mp hdiv
                    have hmul := mul_le_mul_of_nonneg_left h1
                      (by positivity : 0 ≤ (2 : ℝ) ^ (-τ - 1))
                    have h2pow : (2 : ℝ) ^ (-τ - 1) * (2 : ℝ) ^ (1 + τ) = 1 := by
                      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                      have : (-τ - 1) + (1 + τ) = 0 := by ring
                      rw [this, Real.rpow_zero]
                    rw [← mul_assoc, h2pow, one_mul] at hmul
                    exact hmul
                  refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_th⟩, hxe⟩
                have hcard_le_sum :
                    ((Xb.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I Xb
                        (fun elems I' => alg2Build γ subP elems Y I' J),
                      x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                    ∑ idx : Fin ls.length,
                      if (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh then (ls[idx.1] : ℝ) else 0 := by
                  have hnat :
                      (Xb.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I Xb
                          (fun elems I' => alg2Build γ subP elems Y I' J),
                        x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card ≤
                      ∑ idx ∈ Finset.univ.filter (fun idx : Fin ps.length =>
                        (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh), (ps[idx.1]'idx.isLt).elems.card :=
                    le_trans (Finset.card_le_card hfilt_sub) Finset.card_biUnion_le
                  have hr :
                      ((Xb.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I Xb
                          (fun elems I' => alg2Build γ subP elems Y I' J),
                        x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                      ∑ idx ∈ Finset.univ.filter (fun idx : Fin ps.length =>
                        (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh),
                        ((ps[idx.1]'idx.isLt).elems.card : ℝ) := by
                    exact_mod_cast hnat
                  rw [Finset.sum_filter] at hr
                  refine le_trans hr (le_of_eq ?_)
                  have hlen_eq : ps.length = ls.length := (List.length_map _).symm
                  refine Finset.sum_bij (fun idx _ => ⟨idx.1, hlen_eq ▸ idx.isLt⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                    (fun j _ => ⟨⟨j.1, hlen_eq.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun idx _ => ?_)
                  simp [ls]
                exact le_trans hcard_le_sum hsum_ls
              · have hXe : Xb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXb
                subst hXe
                simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
                positivity
            have hsub_union :
                X.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X0
                    (fun elems I' => alg2Build γ l elems Y I' J) ++
                  alg2ChildrenFrom γ I X1 (fun elems I' => alg2Build γ r elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ))) ⊆
                X0.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X0
                    (fun elems I' => alg2Build γ l elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ))) ∪
                X1.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X1
                    (fun elems I' => alg2Build γ r elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ))) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxX, e, he_mem, hxe, hlog⟩
              rw [List.mem_append] at he_mem
              rcases he_mem with he0 | he1
              · have hxX0 : x ∈ X0 := by
                  dsimp only [alg2ChildrenFrom] at he0
                  by_cases h0 : X0.Nonempty
                  · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he0
                    rcases he0 with ⟨idx, rfl⟩
                    have hspec := densityRestoringPartition_spec (γ := γ) I h0
                      (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                    have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                    have hrec := ih l _ Y (I ∪ _) J hdl hps.2.2 hY
                    dsimp only at hxe
                    rw [hrec.1] at hxe
                    exact hps.2.1 hxe
                  · simp only [h0, ↓reduceIte] at he0; cases he0
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX0, e, he0, hxe, hlog⟩)
              · have hxX1 : x ∈ X1 := by
                  dsimp only [alg2ChildrenFrom] at he1
                  by_cases h1 : X1.Nonempty
                  · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he1
                    rcases he1 with ⟨idx, rfl⟩
                    have hspec := densityRestoringPartition_spec (γ := γ) I h1
                      (isFixedOn_subset (Finset.filter_subset _ _) hX.2.1)
                    have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                    have hrec := ih r _ Y (I ∪ _) J hdr hps.2.2 hY
                    dsimp only at hxe
                    rw [hrec.1] at hxe
                    exact hps.2.1 hxe
                  · simp only [h1, ↓reduceIte] at he1; cases he1
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxX1, e, he1, hxe, hlog⟩)
            have h0 := hhalf_bound l X0 hdl (Finset.filter_subset _ _)
            have h1 := hhalf_bound r X1 hdr (Finset.filter_subset _ _)
            have hun :
                ((X.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X0
                    (fun elems I' => alg2Build γ l elems Y I' J) ++
                  alg2ChildrenFrom γ I X1 (fun elems I' => alg2Build γ r elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                ((X0.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X0
                    (fun elems I' => alg2Build γ l elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) +
                ((X1.filter (fun x => ∃ e ∈ alg2ChildrenFrom γ I X1
                    (fun elems I' => alg2Build γ r elems Y I' J),
                  x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
            have hpow2 : (2 : ℝ) ^ (-τ - 1) * (X.card : ℝ) + (2 : ℝ) ^ (-τ - 1) * (X.card : ℝ) =
                (2 : ℝ) ^ (-τ) * (X.card : ℝ) := by
              have hsplit : (2 : ℝ) ^ (-τ) = 2 * (2 : ℝ) ^ (-τ - 1) := by
                have h21 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                conv_lhs => rw [show (-τ : ℝ) = 1 + (-τ - 1) by ring,
                  Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← h21]
              rw [hsplit]
              ring
            dsimp only [Alg2Node.X, X0, X1] at h0 h1 hun
            linarith
      | bob g l r =>
          rcases hdep with ⟨hdl, hdr⟩
          rw [alg2Build_bob_eq]
          dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J, Alg2Node.HasStructure]
          refine ⟨rfl, rfl, rfl, rfl, hX, hY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- child HasStructure
            intro e he
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (Y.filter (fun y => !g y)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                exact (ih l X _ I (J ∪ _) hdl hX hps.2.2).2.2.2.2
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (Y.filter (fun y => g y)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                exact (ih r X _ I (J ∪ _) hdr hX hps.2.2).2.2.2.2
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- subset monotonicity
            intro e he
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (Y.filter (fun y => !g y)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l X _ I (J ∪ _) hdl hX hps.2.2
                dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J] at hrec
                dsimp only
                rw [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1]
                exact ⟨Finset.Subset.refl _, Finset.Subset.trans hps.2.1 (Finset.filter_subset _ _),
                  Finset.Subset.refl _, Finset.subset_union_left⟩
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (Y.filter (fun y => g y)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r X _ I (J ∪ _) hdr hX hps.2.2
                dsimp only [Alg2Node.X, Alg2Node.Y, Alg2Node.I, Alg2Node.J] at hrec
                dsimp only
                rw [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1]
                exact ⟨Finset.Subset.refl _, Finset.Subset.trans hps.2.1 (Finset.filter_subset _ _),
                  Finset.Subset.refl _, Finset.subset_union_left⟩
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- idle player preserved
            intro e he
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.mem_append] at he
            rcases he with he | he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h0 : (Y.filter (fun y => !g y)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l X _ I (J ∪ _) hdl hX hps.2.2
                exact ⟨hrec.1, hrec.2.2.1⟩
              · simp only [h0, ↓reduceIte] at he; cases he
            · dsimp only [alg2ChildrenFrom] at he
              by_cases h1 : (Y.filter (fun y => g y)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
                rcases he with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r X _ I (J ∪ _) hdr hX hps.2.2
                exact ⟨hrec.1, hrec.2.2.1⟩
              · simp only [h1, ↓reduceIte] at he; cases he
          · -- pairwise disjointness
            have hpw_side : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Yb : Finset (VY → Bool)) (hsub : isUniformDepth d subP)
                (hYb_sub : Yb ⊆ Y),
                (alg2ChildrenFrom γ J Yb (fun elems J' => alg2Build γ subP X elems I J')).Pairwise
                  (fun e₁ e₂ => Disjoint (e₁.1.X ×ˢ e₁.1.Y) (e₂.1.X ×ˢ e₂.1.Y)) := by
              intro subP Yb hsub hYb_sub
              dsimp only [alg2ChildrenFrom]
              by_cases hYb : Yb.Nonempty
              · simp only [hYb, ↓reduceIte]
                have hspec := densityRestoringPartition_spec (γ := γ) J hYb
                  (isFixedOn_subset hYb_sub hY.2.1)
                have hpw := hspec.2.2.2.1
                let ps := densityRestoringPartition γ J Yb
                have hpw_idx : (List.finRange ps.length).Pairwise (fun i j : Fin ps.length =>
                    Disjoint (ps[i.1]'i.isLt).elems (ps[j.1]'j.isLt).elems) := by
                  rw [List.pairwise_iff_getElem]
                  intro i j hi hj hij
                  have hi' : i < ps.length := by simpa using hi
                  have hj' : j < ps.length := by simpa using hj
                  simp only [List.getElem_finRange]
                  exact (List.pairwise_iff_getElem.mp hpw) i j hi' hj' hij
                rw [List.pairwise_map]
                refine hpw_idx.imp ?_
                intro i j hdisj
                have hpsi := hspec.2.1 _ (List.getElem_mem i.isLt)
                have hpsj := hspec.2.1 _ (List.getElem_mem j.isLt)
                have hreci := ih subP X _ I (J ∪ _) hsub hX hpsi.2.2
                have hrecj := ih subP X _ I (J ∪ _) hsub hX hpsj.2.2
                dsimp only
                rw [hreci.2.1, hrecj.2.1]
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
              · simp only [hYb, ↓reduceIte, List.Pairwise.nil]
            refine List.pairwise_append.mpr ⟨hpw_side l _ hdl (Finset.filter_subset _ _),
              hpw_side r _ hdr (Finset.filter_subset _ _), fun e₁ he₁ e₂ he₂ => ?_⟩
            have he1_f : ∀ y ∈ e₁.1.Y, g y = false := by
              dsimp only [alg2ChildrenFrom] at he₁
              by_cases h0 : (Y.filter (fun y => !g y)).Nonempty
              · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he₁
                rcases he₁ with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h0
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih l X _ I (J ∪ _) hdl hX hps.2.2
                intro y hy
                rw [hrec.2.1] at hy
                have := (Finset.mem_filter.mp (hps.2.1 hy)).2
                simpa using this
              · simp only [h0, ↓reduceIte] at he₁; cases he₁
            have he2_t : ∀ y ∈ e₂.1.Y, g y = true := by
              dsimp only [alg2ChildrenFrom] at he₂
              by_cases h1 : (Y.filter (fun y => g y)).Nonempty
              · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he₂
                rcases he₂ with ⟨idx, rfl⟩
                have hspec := densityRestoringPartition_spec (γ := γ) J h1
                  (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have hrec := ih r X _ I (J ∪ _) hdr hX hps.2.2
                intro y hy
                rw [hrec.2.1] at hy
                exact (Finset.mem_filter.mp (hps.2.1 hy)).2
              · simp only [h1, ↓reduceIte] at he₂; cases he₂
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            have hfalse := he1_f p.2 (Finset.mem_product.mp hp1).2
            have htrue := he2_t p.2 (Finset.mem_product.mp hp2).2
            rw [hfalse] at htrue; cases htrue
          · -- full cover of X × Y
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨hxX, hyY⟩
            by_cases hgy : g p.2 = true
            · have h1ne : (Y.filter (fun y => g y)).Nonempty :=
                ⟨p.2, Finset.mem_filter.mpr ⟨hyY, hgy⟩⟩
              have hspec := densityRestoringPartition_spec (γ := γ) J h1ne
                (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
              obtain ⟨q, hqm, hyp⟩ := (hspec.2.2.1 p.2).mp (Finset.mem_filter.mpr ⟨hyY, hgy⟩)
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqm
              have hrec := ih r X _ I (J ∪ _) hdr hX (hspec.2.1 _ hqm).2.2
              let ps := densityRestoringPartition γ J (Y.filter (fun y => g y))
              have hmem : ∃ e ∈ alg2ChildrenFrom γ J (Y.filter (fun y => g y))
                  (fun elems J' => alg2Build γ r X elems I J'),
                  e.1 = alg2Build γ r X ps[idx].elems I (J ∪ ps[idx].K) := by
                dsimp only [alg2ChildrenFrom]
                simp only [h1ne, ↓reduceIte]
                exact ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, rfl⟩
              rcases hmem with ⟨e, he_mem, he_eq⟩
              refine ⟨e, List.mem_append_right _ he_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
              · rw [he_eq]; dsimp only [Alg2Node.X] at hrec; rwa [hrec.1]
              · rw [he_eq]; dsimp only [Alg2Node.Y] at hrec; rwa [hrec.2.1]
            · have hgy' : g p.2 = false := Bool.eq_false_iff.mpr hgy
              have h0ne : (Y.filter (fun y => !g y)).Nonempty :=
                ⟨p.2, Finset.mem_filter.mpr ⟨hyY, by simp [hgy']⟩⟩
              have hspec := densityRestoringPartition_spec (γ := γ) J h0ne
                (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
              obtain ⟨q, hqm, hyp⟩ := (hspec.2.2.1 p.2).mp (Finset.mem_filter.mpr ⟨hyY, by simp [hgy']⟩)
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hqm
              have hrec := ih l X _ I (J ∪ _) hdl hX (hspec.2.1 _ hqm).2.2
              let ps := densityRestoringPartition γ J (Y.filter (fun y => !g y))
              have hmem : ∃ e ∈ alg2ChildrenFrom γ J (Y.filter (fun y => !g y))
                  (fun elems J' => alg2Build γ l X elems I J'),
                  e.1 = alg2Build γ l X ps[idx].elems I (J ∪ ps[idx].K) := by
                dsimp only [alg2ChildrenFrom]
                simp only [h0ne, ↓reduceIte]
                exact ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, rfl⟩
              rcases hmem with ⟨e, he_mem, he_eq⟩
              refine ⟨e, List.mem_append_left _ he_mem, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
              · rw [he_eq]; dsimp only [Alg2Node.X] at hrec; rwa [hrec.1]
              · rw [he_eq]; dsimp only [Alg2Node.Y] at hrec; rwa [hrec.2.1]
          · -- tail bound per edge
            intro e he
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hside : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Yb : Finset (VY → Bool)) (hsub : isUniformDepth d subP)
                (hYb_sub : Yb ⊆ Y),
                e ∈ alg2ChildrenFrom γ J Yb (fun elems J' => alg2Build γ subP X elems I J') →
                0 < e.2 ∧ e.2 ≤ Y.card ∧
                (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.J.card - J.card : Nat) : ℝ)) ≤ (e.1.Y.card : ℝ) := by
              intro subP Yb hsub hYb_sub he_mem
              dsimp only [alg2ChildrenFrom] at he_mem
              by_cases hYb : Yb.Nonempty
              · simp only [hYb, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he_mem
                rcases he_mem with ⟨idx, rfl⟩
                let ps := densityRestoringPartition γ J Yb
                have hspec := densityRestoringPartition_spec (γ := γ) J hYb
                  (isFixedOn_subset hYb_sub hY.2.1)
                have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                have htb := hspec.2.2.2.2.2 idx.1 idx.isLt
                have hrec := ih subP X _ I (J ∪ _) hsub hX hps.2.2
                dsimp only
                rw [hrec.2.1, hrec.2.2.2.1]
                have hcard_tail_le :
                    ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum ≤ Y.card := by
                  have hsum_drop : ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum ≤
                      (ps.map (fun q => q.elems.card)).sum := by
                    have hsum_eq :
                        ((List.take idx.1 ps).map (fun q => q.elems.card)).sum +
                        ((List.drop idx.1 ps).map (fun q => q.elems.card)).sum =
                        (ps.map (fun q => q.elems.card)).sum := by
                      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
                    omega
                  dsimp only [ps] at hsum_drop
                  rw [hspec.2.2.2.2.1] at hsum_drop
                  exact le_trans hsum_drop (Finset.card_le_card hYb_sub)
                have hcard_union : (J ∪ (ps[idx.1]'idx.isLt).K).card - J.card =
                    (ps[idx.1]'idx.isLt).K.card := by
                  dsimp only [ps]
                  rw [Finset.card_union_of_disjoint hps.1.symm]
                  omega
                rw [hcard_union]
                dsimp only [ps] at htb ⊢
                exact ⟨htb.1, hcard_tail_le, htb.2.1⟩
              · simp only [hYb, ↓reduceIte] at he_mem; cases he_mem
            rw [List.mem_append] at he
            rcases he with he | he
            · exact hside l _ hdl (Finset.filter_subset _ _) he
            · exact hside r _ hdr (Finset.filter_subset _ _) he
          · -- Claim 20 tail bound on Y
            intro τ hτ
            simp only [Bool.false_eq_true, ↓reduceIte]
            let Y0 := Y.filter (fun y => !g y)
            let Y1 := Y.filter (fun y => g y)
            have hhalf_bound : ∀ (subP : DetCommProtocol (VX → Bool) (VY → Bool) α)
                (Yb : Finset (VY → Bool)) (hsub : isUniformDepth d subP)
                (hYb_sub : Yb ⊆ Y),
                ((Yb.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Yb
                    (fun elems J' => alg2Build γ subP X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                (2 : ℝ) ^ (-τ - 1) * (Y.card : ℝ) := by
              intro subP Yb hsub hYb_sub
              by_cases hYb : Yb.Nonempty
              · have hspec := densityRestoringPartition_spec (γ := γ) J hYb
                  (isFixedOn_subset hYb_sub hY.2.1)
                let ps := densityRestoringPartition γ J Yb
                let ls := ps.map (fun q => q.elems.card)
                let thresh : ℝ := (2 : ℝ) ^ (-τ - 1) * (Y.card : ℝ)
                have hthresh_nn : 0 ≤ thresh := by positivity
                have hsum_ls := sum_filter_suffixSum_le hthresh_nn ls
                have hfilt_sub :
                    Yb.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Yb
                        (fun elems J' => alg2Build γ subP X elems I J'),
                      y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ))) ⊆
                    (Finset.univ.filter (fun idx : Fin ps.length =>
                      (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh)).biUnion
                        (fun idx => (ps[idx.1]'idx.isLt).elems) := by
                  intro y hy
                  rcases Finset.mem_filter.mp hy with ⟨hyYb, e, he_mem, hye, hlog⟩
                  dsimp only [alg2ChildrenFrom] at he_mem
                  simp only [hYb, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he_mem
                  rcases he_mem with ⟨idx, rfl⟩
                  have hps_idx := hspec.2.1 _ (List.getElem_mem idx.isLt)
                  have hrec := ih subP X _ I (J ∪ _) hsub hX hps_idx.2.2
                  dsimp only at hye hlog
                  rw [hrec.2.1] at hye
                  have htail_pos : 0 < ((ls.drop idx.1).sum) := by
                    simpa [ls, List.map_drop] using (hspec.2.2.2.2.2 idx.1 idx.isLt).1
                  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.1.card_pos
                  have htail_r_pos : (0 : ℝ) < ((ls.drop idx.1).sum : ℝ) := Nat.cast_pos.mpr htail_pos
                  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
                  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
                    (div_pos hY_pos (by simpa [ls, List.map_drop] using htail_r_pos))] at hrpow
                  have hle_th : (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh := by
                    have h1 : (2 : ℝ) ^ (1 + τ) * (((ls.drop idx.1).sum : Nat) : ℝ) ≤ (Y.card : ℝ) := by
                      have hdiv : (2 : ℝ) ^ (1 + τ) ≤ (Y.card : ℝ) / (((ls.drop idx.1).sum : Nat) : ℝ) := by
                        simpa [ls, List.map_drop] using hrpow
                      exact (le_div_iff₀ htail_r_pos).mp hdiv
                    have hmul := mul_le_mul_of_nonneg_left h1
                      (by positivity : 0 ≤ (2 : ℝ) ^ (-τ - 1))
                    have h2pow : (2 : ℝ) ^ (-τ - 1) * (2 : ℝ) ^ (1 + τ) = 1 := by
                      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                      have : (-τ - 1) + (1 + τ) = 0 := by ring
                      rw [this, Real.rpow_zero]
                    rw [← mul_assoc, h2pow, one_mul] at hmul
                    exact hmul
                  refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_th⟩, hye⟩
                have hcard_le_sum :
                    ((Yb.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Yb
                        (fun elems J' => alg2Build γ subP X elems I J'),
                      y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                    ∑ idx : Fin ls.length,
                      if (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh then (ls[idx.1] : ℝ) else 0 := by
                  have hnat :
                      (Yb.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Yb
                          (fun elems J' => alg2Build γ subP X elems I J'),
                        y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card ≤
                      ∑ idx ∈ Finset.univ.filter (fun idx : Fin ps.length =>
                        (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh), (ps[idx.1]'idx.isLt).elems.card :=
                    le_trans (Finset.card_le_card hfilt_sub) Finset.card_biUnion_le
                  have hr :
                      ((Yb.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Yb
                          (fun elems J' => alg2Build γ subP X elems I J'),
                        y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                      ∑ idx ∈ Finset.univ.filter (fun idx : Fin ps.length =>
                        (((ls.drop idx.1).sum : Nat) : ℝ) ≤ thresh),
                        ((ps[idx.1]'idx.isLt).elems.card : ℝ) := by
                    exact_mod_cast hnat
                  rw [Finset.sum_filter] at hr
                  refine le_trans hr (le_of_eq ?_)
                  have hlen_eq : ps.length = ls.length := (List.length_map _).symm
                  refine Finset.sum_bij (fun idx _ => ⟨idx.1, hlen_eq ▸ idx.isLt⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                    (fun j _ => ⟨⟨j.1, hlen_eq.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                    (fun idx _ => ?_)
                  simp [ls]
                exact le_trans hcard_le_sum hsum_ls
              · have hYe : Yb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYb
                subst hYe
                simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
                positivity
            have hsub_union :
                Y.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y0
                    (fun elems J' => alg2Build γ l X elems I J') ++
                  alg2ChildrenFrom γ J Y1 (fun elems J' => alg2Build γ r X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ))) ⊆
                Y0.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y0
                    (fun elems J' => alg2Build γ l X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ))) ∪
                Y1.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y1
                    (fun elems J' => alg2Build γ r X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ))) := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyY, e, he_mem, hye, hlog⟩
              rw [List.mem_append] at he_mem
              rcases he_mem with he0 | he1
              · have hyY0 : y ∈ Y0 := by
                  dsimp only [alg2ChildrenFrom] at he0
                  by_cases h0 : Y0.Nonempty
                  · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he0
                    rcases he0 with ⟨idx, rfl⟩
                    have hspec := densityRestoringPartition_spec (γ := γ) J h0
                      (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                    have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                    have hrec := ih l X _ I (J ∪ _) hdl hX hps.2.2
                    dsimp only at hye
                    rw [hrec.2.1] at hye
                    exact hps.2.1 hye
                  · simp only [h0, ↓reduceIte] at he0; cases he0
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyY0, e, he0, hye, hlog⟩)
              · have hyY1 : y ∈ Y1 := by
                  dsimp only [alg2ChildrenFrom] at he1
                  by_cases h1 : Y1.Nonempty
                  · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he1
                    rcases he1 with ⟨idx, rfl⟩
                    have hspec := densityRestoringPartition_spec (γ := γ) J h1
                      (isFixedOn_subset (Finset.filter_subset _ _) hY.2.1)
                    have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
                    have hrec := ih r X _ I (J ∪ _) hdr hX hps.2.2
                    dsimp only at hye
                    rw [hrec.2.1] at hye
                    exact hps.2.1 hye
                  · simp only [h1, ↓reduceIte] at he1; cases he1
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyY1, e, he1, hye, hlog⟩)
            have h0 := hhalf_bound l Y0 hdl (Finset.filter_subset _ _)
            have h1 := hhalf_bound r Y1 hdr (Finset.filter_subset _ _)
            have hun :
                ((Y.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y0
                    (fun elems J' => alg2Build γ l X elems I J') ++
                  alg2ChildrenFrom γ J Y1 (fun elems J' => alg2Build γ r X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) ≤
                ((Y0.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y0
                    (fun elems J' => alg2Build γ l X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) +
                ((Y1.filter (fun y => ∃ e ∈ alg2ChildrenFrom γ J Y1
                    (fun elems J' => alg2Build γ r X elems I J'),
                  y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))).card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
            have hpow2 : (2 : ℝ) ^ (-τ - 1) * (Y.card : ℝ) + (2 : ℝ) ^ (-τ - 1) * (Y.card : ℝ) =
                (2 : ℝ) ^ (-τ) * (Y.card : ℝ) := by
              have hsplit : (2 : ℝ) ^ (-τ) = 2 * (2 : ℝ) ^ (-τ - 1) := by
                have h21 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                conv_lhs => rw [show (-τ : ℝ) = 1 + (-τ - 1) by ring,
                  Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← h21]
              rw [hsplit]
              ring
            dsimp only [Alg2Node.Y, Y0, Y1] at h0 h1 hun
            linarith

mutual
private def Alg2Node.LeavesAgree {VX VY α : Type}
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) : Alg2Node VX VY α → Prop
  | .leaf X Y _ _ out => ∀ x ∈ X, ∀ y ∈ Y, prot.eval x y = out
  | .branch _ _ _ _ _ lc rc =>
      Alg2Node.leavesAgreeList prot lc ∧ Alg2Node.leavesAgreeList prot rc

private def Alg2Node.leavesAgreeList {VX VY α : Type}
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    List (Alg2Node VX VY α × Nat) → Prop
  | [] => True
  | e :: es => e.1.LeavesAgree prot ∧ Alg2Node.leavesAgreeList prot es
end

private theorem alg2Node_leavesAgreeList_iff {VX VY α : Type}
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    ∀ L : List (Alg2Node VX VY α × Nat),
      Alg2Node.leavesAgreeList prot L ↔ ∀ e ∈ L, e.1.LeavesAgree prot
  | [] => by simp [Alg2Node.leavesAgreeList]
  | e :: es => by
      simp [Alg2Node.leavesAgreeList, alg2Node_leavesAgreeList_iff prot es]

private theorem alg2Build_leavesAgree_on {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    ∀ (π prot : DetCommProtocol (VX → Bool) (VY → Bool) α)
      (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY),
      IsFixedOn X I → IsFixedOn Y J →
      (∀ x ∈ X, ∀ y ∈ Y, prot.eval x y = π.eval x y) →
      (alg2Build γ π X Y I J).LeavesAgree prot
  | .leaf out, prot, X, Y, I, J, _, _, hag => by
      dsimp only [alg2Build, Alg2Node.LeavesAgree]
      intro x hx y hy
      exact hag x hx y hy
  | .alice f l r, prot, X, Y, I, J, hfixX, hfixY, hag => by
      rw [alg2Build_alice_eq]
      dsimp only [Alg2Node.LeavesAgree]
      rw [alg2Node_leavesAgreeList_iff, alg2Node_leavesAgreeList_iff]
      constructor
      · intro e he
        dsimp only [alg2ChildrenFrom] at he
        by_cases h0 : (X.filter (fun x => !f x)).Nonempty
        · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
          rcases he with ⟨idx, rfl⟩
          let ps := densityRestoringPartition γ I (X.filter (fun x => !f x))
          have hspec := densityRestoringPartition_spec (γ := γ) I h0
            (isFixedOn_subset (Finset.filter_subset _ _) hfixX)
          have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
          have hfx0 : ∀ x ∈ ps[idx.1].elems, x ∈ X ∧ f x = false := by
            intro x hx
            have hx_sub := Finset.mem_filter.mp (hps.2.1 hx)
            exact ⟨hx_sub.1, by simpa using hx_sub.2⟩
          exact alg2Build_leavesAgree_on γ l prot _ Y _ J hps.2.2.2.1 hfixY (fun x hx y hy => by
            have hxf := hfx0 x hx
            rw [hag x hxf.1 y hy]
            dsimp only [DetCommProtocol.eval]
            simp [hxf.2])
        · simp only [h0, ↓reduceIte] at he; cases he
      · intro e he
        dsimp only [alg2ChildrenFrom] at he
        by_cases h1 : (X.filter (fun x => f x)).Nonempty
        · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
          rcases he with ⟨idx, rfl⟩
          let ps := densityRestoringPartition γ I (X.filter (fun x => f x))
          have hspec := densityRestoringPartition_spec (γ := γ) I h1
            (isFixedOn_subset (Finset.filter_subset _ _) hfixX)
          have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
          have hfx1 : ∀ x ∈ ps[idx.1].elems, x ∈ X ∧ f x = true := by
            intro x hx
            exact Finset.mem_filter.mp (hps.2.1 hx)
          exact alg2Build_leavesAgree_on γ r prot _ Y _ J hps.2.2.2.1 hfixY (fun x hx y hy => by
            have hxf := hfx1 x hx
            rw [hag x hxf.1 y hy]
            dsimp only [DetCommProtocol.eval]
            simp [hxf.2])
        · simp only [h1, ↓reduceIte] at he; cases he
  | .bob g l r, prot, X, Y, I, J, hfixX, hfixY, hag => by
      rw [alg2Build_bob_eq]
      dsimp only [Alg2Node.LeavesAgree]
      rw [alg2Node_leavesAgreeList_iff, alg2Node_leavesAgreeList_iff]
      constructor
      · intro e he
        dsimp only [alg2ChildrenFrom] at he
        by_cases h0 : (Y.filter (fun y => !g y)).Nonempty
        · simp only [h0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
          rcases he with ⟨idx, rfl⟩
          let ps := densityRestoringPartition γ J (Y.filter (fun y => !g y))
          have hspec := densityRestoringPartition_spec (γ := γ) J h0
            (isFixedOn_subset (Finset.filter_subset _ _) hfixY)
          have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
          have hgy0 : ∀ y ∈ ps[idx.1].elems, y ∈ Y ∧ g y = false := by
            intro y hy
            have hy_sub := Finset.mem_filter.mp (hps.2.1 hy)
            exact ⟨hy_sub.1, by simpa using hy_sub.2⟩
          exact alg2Build_leavesAgree_on γ l prot X _ I _ hfixX hps.2.2.2.1 (fun x hx y hy => by
            have hyg := hgy0 y hy
            rw [hag x hx y hyg.1]
            dsimp only [DetCommProtocol.eval]
            simp [hyg.2])
        · simp only [h0, ↓reduceIte] at he; cases he
      · intro e he
        dsimp only [alg2ChildrenFrom] at he
        by_cases h1 : (Y.filter (fun y => g y)).Nonempty
        · simp only [h1, ↓reduceIte, List.mem_map, List.mem_finRange, true_and] at he
          rcases he with ⟨idx, rfl⟩
          let ps := densityRestoringPartition γ J (Y.filter (fun y => g y))
          have hspec := densityRestoringPartition_spec (γ := γ) J h1
            (isFixedOn_subset (Finset.filter_subset _ _) hfixY)
          have hps := hspec.2.1 _ (List.getElem_mem idx.isLt)
          have hgy1 : ∀ y ∈ ps[idx.1].elems, y ∈ Y ∧ g y = true := by
            intro y hy
            exact Finset.mem_filter.mp (hps.2.1 hy)
          exact alg2Build_leavesAgree_on γ r prot X _ I _ hfixX hps.2.2.2.1 (fun x hx y hy => by
            have hyg := hgy1 y hy
            rw [hag x hx y hyg.1]
            dsimp only [DetCommProtocol.eval]
            simp [hyg.2])
        · simp only [h1, ↓reduceIte] at he; cases he

private theorem alg2Build_leavesAgree {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ)
    (π : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    (alg2Build γ π Finset.univ Finset.univ ∅ ∅).LeavesAgree π :=
  alg2Build_leavesAgree_on γ π π Finset.univ Finset.univ ∅ ∅
    ⟨fun _ => false, fun _ _ _ h => by cases h⟩
    ⟨fun _ => false, fun _ _ _ h => by cases h⟩
    (fun _ _ _ _ => rfl)

private theorem findSome?_eq_none_of_mem {β σ : Type} {f : β → Option σ} :
    ∀ {L : List β}, L.findSome? f = none → ∀ x ∈ L, f x = none
  | [], _, _, h => by cases h
  | y :: ys, h, x, hx => by
      simp only [List.findSome?] at h
      cases hfy : f y with
      | some a => rw [hfy] at h; cases h
      | none =>
          rw [hfy] at h
          rcases List.mem_cons.mp hx with rfl | hxs
          · exact hfy
          · exact findSome?_eq_none_of_mem h x hxs

private theorem findSome?_eq_some_spec {β σ : Type} {f : β → Option σ} :
    ∀ {L : List β} {a : σ}, L.findSome? f = some a → ∃ x ∈ L, f x = some a
  | [], _, h => by cases h
  | y :: ys, a, h => by
      simp only [List.findSome?] at h
      cases hfy : f y with
      | some b =>
          rw [hfy] at h
          cases h
          exact ⟨y, List.mem_cons_self, hfy⟩
      | none =>
          rw [hfy] at h
          obtain ⟨x, hx, hfx⟩ := findSome?_eq_some_spec h
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem alg2StepChildIdx_some_spec {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {γ : ℝ} {d : Nat}
    {X : Finset (VX → Bool)} {Y : Finset (VY → Bool)} {I : Finset VX} {J : Finset VY}
    {aliceMoved : Bool} {lc rc : List (Alg2Node VX VY α × Nat)}
    (hs : (Alg2Node.branch X Y I J aliceMoved lc rc).HasStructure γ (d + 1))
    {p : (VX → Bool) × (VY → Bool)} (hp : p ∈ X ×ˢ Y) :
    ∃ (idx : Nat) (hidx : idx < (lc ++ rc).length),
      let all := lc ++ rc
      alg2StepChildIdx (.branch X Y I J aliceMoved lc rc) p =
        some (idx, (all[idx]'hidx).1, (all[idx]'hidx).2) ∧
      p ∈ (all[idx]'hidx).1.X ×ˢ (all[idx]'hidx).1.Y ∧
      (∀ (j : Nat) (hj : j < all.length),
        p ∈ (all[j]'hj).1.X ×ˢ (all[j]'hj).1.Y → j = idx) := by
  let all := lc ++ rc
  have hcov := hs.2.2.2.2.2.2.1 p hp
  have hpw := hs.2.2.2.2.2.1
  have hnotnone : alg2StepChildIdx (.branch X Y I J aliceMoved lc rc) p ≠ none := by
    intro hnone
    dsimp only [alg2StepChildIdx] at hnone
    rcases hcov with ⟨e, he_mem, hpe⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
    have hnone_mem := findSome?_eq_none_of_mem hnone ⟨idx, hidx⟩ (List.mem_finRange _)
    dsimp only at hnone_mem
    have hpxy : p.1 ∈ all[idx].1.X ∧ p.2 ∈ all[idx].1.Y := Finset.mem_product.mp hpe
    simp [all, hpxy] at hnone_mem
  cases hstep : alg2StepChildIdx (.branch X Y I J aliceMoved lc rc) p with
  | none => exact absurd hstep hnotnone
  | some res =>
      dsimp only [alg2StepChildIdx] at hstep
      obtain ⟨idx, _, hfx⟩ := findSome?_eq_some_spec hstep
      dsimp only [all] at hfx ⊢
      split_ifs at hfx with hpxy
      · simp only [Option.some.injEq] at hfx
        subst hfx
        refine ⟨idx.1, idx.isLt, rfl, Finset.mem_product.mpr hpxy, fun j hj hpe' => ?_⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have hdisj := List.pairwise_iff_getElem.mp hpw j idx.1 hj idx.isLt hlt
          exact Finset.disjoint_left.mp hdisj hpe' (Finset.mem_product.mpr hpxy)
        · have hdisj := List.pairwise_iff_getElem.mp hpw idx.1 j idx.isLt hj hlt
          exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mpr hpxy) hpe'

private theorem alg2NodeAt_succ_step {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    ∀ (k : Nat) (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool)),
      alg2NodeAt (k + 1) t p =
        match alg2StepChildIdx (alg2NodeAt k t p) p with
        | some (_, c, _) => c
        | none => alg2NodeAt k t p
  | 0, t, p => rfl
  | k + 1, t, p => by
      dsimp only [alg2NodeAt]
      cases h : alg2StepChildIdx t p with
      | none =>
          have hidle : ∀ m, alg2NodeAt m t p = t := fun m =>
            Nat.recOn m rfl (fun _ _ => by dsimp only [alg2NodeAt]; rw [h])
          dsimp only
          try rw [hidle k]
          rw [h]
      | some res => exact alg2NodeAt_succ_step k res.2.1 p

private theorem alg2HStep_eq_zero_alg2NodeAt {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] :
    ∀ (k : Nat) (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool)),
      alg2HStep k t p = alg2HStep 0 (alg2NodeAt k t p) p
  | 0, _, _ => rfl
  | k + 1, t, p => by
      dsimp only [alg2HStep, alg2NodeAt]
      cases h : alg2StepChildIdx t p with
      | none =>
          dsimp only
          cases t with
          | leaf _ _ _ _ _ => rfl
          | branch _ _ _ _ _ _ _ => simp [alg2HStep, h]
      | some res => exact alg2HStep_eq_zero_alg2NodeAt k res.2.1 p

private theorem alg2NodeAt_props {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    ∀ (d k : Nat), k ≤ d → ∀ (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool)),
      t.HasStructure γ d → p ∈ t.X ×ˢ t.Y →
      let u := alg2NodeAt k t p
      u.HasStructure γ (d - k) ∧ p ∈ u.X ×ˢ u.Y ∧ 0 ≤ u.deficiency := by
  intro d k
  induction k generalizing d with
  | zero =>
      intro _ t p ht hp
      dsimp only [alg2NodeAt, Nat.sub_zero]
      have hroot : IsStructured γ t.X t.I ∧ IsStructured γ t.Y t.J := by
        cases d with
        | zero =>
            cases t with
            | leaf => exact ht
            | branch => cases ht
        | succ _ =>
            cases t with
            | leaf => cases ht
            | branch => exact ⟨ht.1, ht.2.1⟩
      have hX_le := logb_card_le_of_isFixedOn hroot.1.1 hroot.1.2.1
      have hY_le := logb_card_le_of_isFixedOn hroot.2.1 hroot.2.2.1
      refine ⟨ht, hp, ?_⟩
      dsimp only [Alg2Node.deficiency]
      linarith
  | succ k ih =>
      intro hk t p ht hp
      cases d with
      | zero => omega
      | succ d =>
          cases t with
          | leaf => cases ht
          | branch X Y I J aliceMoved lc rc =>
              obtain ⟨idx, hidx, hstep, hpc, _⟩ := alg2StepChildIdx_some_spec ht hp
              dsimp only [alg2NodeAt]
              rw [hstep]
              dsimp only
              have hc_hs := ht.2.2.1 _ (List.getElem_mem hidx)
              have hk' : k ≤ d := Nat.succ_le_succ_iff.mp hk
              simpa [Nat.succ_sub_succ] using ih d hk' _ p hc_hs hpc

private theorem alg2Deficiency_step {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ)
    {d k : Nat} (hk : k < d) (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool))
    (ht : t.HasStructure γ d) (hp : p ∈ t.X ×ˢ t.Y) :
    let u := alg2NodeAt k t p
    let v := alg2NodeAt (k + 1) t p
    0 ≤ alg2HStep k t p ∧
    v.deficiency + (1 - γ) * ((v.I.card : ℝ) + (v.J.card : ℝ)) ≤
      u.deficiency + (1 - γ) * ((u.I.card : ℝ) + (u.J.card : ℝ)) + alg2HStep k t p := by
  have hu := alg2NodeAt_props γ d k (Nat.le_of_lt hk) t p ht hp
  have hk_rem : d - k = (d - k - 1) + 1 := by omega
  have hu_hs : (alg2NodeAt k t p).HasStructure γ ((d - k - 1) + 1) := by
    rw [← hk_rem]
    exact hu.1
  have hv_eq := alg2NodeAt_succ_step k t p
  have hh_eq := alg2HStep_eq_zero_alg2NodeAt k t p
  cases hu_con : alg2NodeAt k t p with
  | leaf => rw [hu_con] at hu_hs; cases hu_hs
  | branch X Y I J aliceMoved lc rc =>
      rw [hu_con] at hu hu_hs hv_eq hh_eq
      have hpu : p ∈ X ×ˢ Y := hu.2.1
      obtain ⟨idx, hidx, hstep, hpc, _⟩ := alg2StepChildIdx_some_spec hu_hs hpu
      let all := lc ++ rc
      let e := all[idx]'hidx
      have hv_con : alg2NodeAt (k + 1) t p = e.1 := by
        rw [hv_eq, hstep]
      have he_mem : e ∈ lc ++ rc := List.getElem_mem hidx
      have he_sub := hu_hs.2.2.2.1 e he_mem
      have he_idle := hu_hs.2.2.2.2.1 e he_mem
      have he_tail := hu_hs.2.2.2.2.2.2.2.1 e he_mem
      have hc_hs : e.1.HasStructure γ (d - k - 1) := hu_hs.2.2.1 e he_mem
      have hc_str : IsStructured γ e.1.X e.1.I ∧ IsStructured γ e.1.Y e.1.J := by
        cases hm : d - k - 1 with
        | zero =>
            rw [hm] at hc_hs
            cases hce : e.1 with
            | leaf => rw [hce] at hc_hs; exact hc_hs
            | branch => rw [hce] at hc_hs; cases hc_hs
        | succ _ =>
            rw [hm] at hc_hs
            cases hce : e.1 with
            | leaf => rw [hce] at hc_hs; cases hc_hs
            | branch => rw [hce] at hc_hs; exact ⟨hc_hs.1, hc_hs.2.1⟩
      have hc_Xpos : (0 : ℝ) < (e.1.X.card : ℝ) := Nat.cast_pos.mpr hc_str.1.1.card_pos
      have hc_Ypos : (0 : ℝ) < (e.1.Y.card : ℝ) := Nat.cast_pos.mpr hc_str.2.1.card_pos
      have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hu_hs.1.1.card_pos
      have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hu_hs.2.1.1.card_pos
      have htc_pos : (0 : ℝ) < (e.2 : ℝ) := Nat.cast_pos.mpr he_tail.1
      rw [hv_con, hh_eq]
      cases hmov : aliceMoved <;> simp only [hmov, Bool.false_eq_true, ↓reduceIte] at he_idle he_tail
      · rw [hmov] at hstep
        have hh_val : alg2HStep 0 (.branch X Y I J false lc rc) p =
            Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)) := by
          dsimp only [alg2HStep, e, all]
          rw [hstep]
          simp
        rw [hh_val]
        have hratio_ge1 : (1 : ℝ) ≤ (Y.card : ℝ) / (e.2 : ℝ) :=
          (one_le_div htc_pos).mpr (by exact_mod_cast he_tail.2.1)
        have hh_nn : 0 ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)) :=
          Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hratio_ge1
        have htail_log : Real.logb 2 (e.2 : ℝ) - γ * ((e.1.J.card - J.card : Nat) : ℝ) ≤
            Real.logb 2 (e.1.Y.card : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity : (0 : ℝ) < (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.J.card - J.card : Nat) : ℝ)))
            he_tail.2.2
          rw [Real.logb_mul (ne_of_gt htc_pos) (by positivity),
            Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
          linarith
        have hJ_sub : ((e.1.J.card - J.card : Nat) : ℝ) = (e.1.J.card : ℝ) - (J.card : ℝ) := by
          rw [Nat.cast_sub (Finset.card_le_card he_sub.2.2.2)]
        have hlog_div : Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)) =
            Real.logb 2 (Y.card : ℝ) - Real.logb 2 (e.2 : ℝ) :=
          Real.logb_div (ne_of_gt hY_pos) (ne_of_gt htc_pos)
        refine ⟨hh_nn, ?_⟩
        have hexp : γ * ((e.1.J.card : ℝ) - (J.card : ℝ)) =
            γ * (e.1.J.card : ℝ) - γ * (J.card : ℝ) := by ring
        have hmul1 : (1 - γ) * ((I.card : ℝ) + (e.1.J.card : ℝ)) =
            (I.card : ℝ) + (e.1.J.card : ℝ) - γ * (I.card : ℝ) - γ * (e.1.J.card : ℝ) := by ring
        have hmul2 : (1 - γ) * ((I.card : ℝ) + (J.card : ℝ)) =
            (I.card : ℝ) + (J.card : ℝ) - γ * (I.card : ℝ) - γ * (J.card : ℝ) := by ring
        dsimp only [Alg2Node.deficiency]
        rw [he_idle.1, he_idle.2, hlog_div]
        rw [show (Alg2Node.branch X Y I J false lc rc).X = X from rfl,
          show (Alg2Node.branch X Y I J false lc rc).Y = Y from rfl,
          show (Alg2Node.branch X Y I J false lc rc).I = I from rfl,
          show (Alg2Node.branch X Y I J false lc rc).J = J from rfl]
        rw [hmul1, hmul2]
        rw [hJ_sub] at htail_log
        rw [hexp] at htail_log
        linarith
      · rw [hmov] at hstep
        have hh_val : alg2HStep 0 (.branch X Y I J true lc rc) p =
            Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)) := by
          dsimp only [alg2HStep, e, all]
          rw [hstep]
          simp
        rw [hh_val]
        have hratio_ge1 : (1 : ℝ) ≤ (X.card : ℝ) / (e.2 : ℝ) :=
          (one_le_div htc_pos).mpr (by exact_mod_cast he_tail.2.1)
        have hh_nn : 0 ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)) :=
          Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hratio_ge1
        have htail_log : Real.logb 2 (e.2 : ℝ) - γ * ((e.1.I.card - I.card : Nat) : ℝ) ≤
            Real.logb 2 (e.1.X.card : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
            (by positivity : (0 : ℝ) < (e.2 : ℝ) * (2 : ℝ) ^ (-γ * ((e.1.I.card - I.card : Nat) : ℝ)))
            he_tail.2.2
          rw [Real.logb_mul (ne_of_gt htc_pos) (by positivity),
            Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
          linarith
        have hI_sub : ((e.1.I.card - I.card : Nat) : ℝ) = (e.1.I.card : ℝ) - (I.card : ℝ) := by
          rw [Nat.cast_sub (Finset.card_le_card he_sub.2.2.1)]
        have hlog_div : Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)) =
            Real.logb 2 (X.card : ℝ) - Real.logb 2 (e.2 : ℝ) :=
          Real.logb_div (ne_of_gt hX_pos) (ne_of_gt htc_pos)
        refine ⟨hh_nn, ?_⟩
        have hexp : γ * ((e.1.I.card : ℝ) - (I.card : ℝ)) =
            γ * (e.1.I.card : ℝ) - γ * (I.card : ℝ) := by ring
        have hmul1 : (1 - γ) * ((e.1.I.card : ℝ) + (J.card : ℝ)) =
            (e.1.I.card : ℝ) + (J.card : ℝ) - γ * (e.1.I.card : ℝ) - γ * (J.card : ℝ) := by ring
        have hmul2 : (1 - γ) * ((I.card : ℝ) + (J.card : ℝ)) =
            (I.card : ℝ) + (J.card : ℝ) - γ * (I.card : ℝ) - γ * (J.card : ℝ) := by ring
        dsimp only [Alg2Node.deficiency]
        rw [he_idle.1, he_idle.2, hlog_div]
        rw [show (Alg2Node.branch X Y I J true lc rc).X = X from rfl,
          show (Alg2Node.branch X Y I J true lc rc).Y = Y from rfl,
          show (Alg2Node.branch X Y I J true lc rc).I = I from rfl,
          show (Alg2Node.branch X Y I J true lc rc).J = J from rfl]
        rw [hmul1, hmul2]
        rw [hI_sub] at htail_log
        rw [hexp] at htail_log
        linarith

private theorem alg2Path_codim_le {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {γ : ℝ} (hγ1 : γ ≤ 1) {d : Nat}
    (π : DetCommProtocol (VX → Bool) (VY → Bool) α) (hdep : isUniformDepth d π)
    (p : (VX → Bool) × (VY → Bool)) (k : Nat) (hk : k ≤ d) :
    let t₀ := alg2Build γ π Finset.univ Finset.univ ∅ ∅
    let uk := alg2NodeAt k t₀ p
    (1 - γ) * ((uk.I.card : ℝ) + (uk.J.card : ℝ)) ≤
      ∑ j ∈ Finset.range d, alg2HStep j t₀ p := by
  let t₀ := alg2Build γ π Finset.univ Finset.univ ∅ ∅
  have ht0 := alg2Build_props γ d π Finset.univ Finset.univ ∅ ∅ hdep
    (univ_isStructured hγ1) (univ_isStructured hγ1)
  have hp0 : p ∈ t₀.X ×ˢ t₀.Y := by
    rw [ht0.1, ht0.2.1]
    exact Finset.mem_univ p
  have hprefix : ∀ m ≤ d,
      (alg2NodeAt m t₀ p).deficiency +
        (1 - γ) * (((alg2NodeAt m t₀ p).I.card : ℝ) + ((alg2NodeAt m t₀ p).J.card : ℝ)) ≤
      ∑ j ∈ Finset.range m, alg2HStep j t₀ p := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp only [alg2NodeAt]
        rw [Finset.range_zero, Finset.sum_empty, alg2Build_univ_deficiency γ π,
          ht0.2.2.1, ht0.2.2.2.1]
        simp
    | succ m ih =>
        intro hm
        have hstep := alg2Deficiency_step γ (Nat.lt_of_succ_le hm) t₀ p ht0.2.2.2.2 hp0
        have ihm := ih (Nat.le_of_succ_le hm)
        rw [Finset.sum_range_succ]
        linarith [hstep.2, ihm]
  have hkd := hprefix k hk
  have hdef_nn := (alg2NodeAt_props γ d k hk t₀ p ht0.2.2.2.2 hp0).2.2
  have hsum_le : ∑ j ∈ Finset.range k, alg2HStep j t₀ p ≤
      ∑ j ∈ Finset.range d, alg2HStep j t₀ p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    intro j hj _
    exact (alg2Deficiency_step γ (Finset.mem_range.mp hj) t₀ p ht0.2.2.2.2 hp0).1
  linarith

private theorem alg2PathAt_fiber_spec {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    ∀ (k d_rem : Nat), k ≤ d_rem → ∀ (t : Alg2Node VX VY α) (path : List Nat),
      t.HasStructure γ d_rem →
      let F := (t.X ×ˢ t.Y).filter (fun p => alg2PathAt k t p = path)
      F.Nonempty →
      ∃ u : Alg2Node VX VY α, u.HasStructure γ (d_rem - k) ∧
        F = u.X ×ˢ u.Y ∧ (∀ p ∈ F, alg2NodeAt k t p = u) := by
  intro k
  induction k with
  | zero =>
      intro d_rem _ t path ht F hne
      obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_path : path = [] := ((Finset.mem_filter.mp hp₀).2).symm
      subst hp₀_path
      refine ⟨t, ht, ?_, fun _ _ => rfl⟩
      dsimp only [F]
      ext p
      simp [alg2PathAt]
  | succ k ih =>
      intro d_rem hk t path ht F hne
      cases d_rem with
      | zero => omega
      | succ m =>
          cases t with
          | leaf => cases ht
          | branch X Y I J aliceMoved lc rc =>
              obtain ⟨p₀, hp₀⟩ := hne
              rcases Finset.mem_filter.mp hp₀ with ⟨hp₀_xy, hp₀_eq⟩
              obtain ⟨idx, hidx, hstep₀, hpc₀, _⟩ := alg2StepChildIdx_some_spec ht hp₀_xy
              let all := lc ++ rc
              let e := all[idx]'hidx
              have hpath_eq : path = idx :: alg2PathAt k e.1 p₀ := by
                rw [← hp₀_eq]
                dsimp only [alg2PathAt]
                rw [hstep₀]
              let rest := alg2PathAt k e.1 p₀
              have hF_eq : ((Alg2Node.branch X Y I J aliceMoved lc rc).X ×ˢ
                    (Alg2Node.branch X Y I J aliceMoved lc rc).Y).filter
                    (fun p => alg2PathAt (k + 1) (.branch X Y I J aliceMoved lc rc) p = path) =
                  (e.1.X ×ˢ e.1.Y).filter (fun p => alg2PathAt k e.1 p = rest) := by
                ext p
                simp only [Finset.mem_filter, Alg2Node.X, Alg2Node.Y, hpath_eq]
                constructor
                · rintro ⟨hpxy, hpat⟩
                  obtain ⟨j, hj, hstep_p, hpc_p, _⟩ := alg2StepChildIdx_some_spec ht hpxy
                  dsimp only [alg2PathAt] at hpat
                  rw [hstep_p] at hpat
                  simp only [List.cons.injEq] at hpat
                  rcases hpat with ⟨hj_eq, hrest⟩
                  subst hj_eq
                  exact ⟨hpc_p, hrest⟩
                · rintro ⟨hp_e, hrest⟩
                  have he_sub := ht.2.2.2.1 e (List.getElem_mem hidx)
                  have hp_xy : p ∈ X ×ˢ Y :=
                    Finset.mem_product.mpr
                      ⟨he_sub.1 (Finset.mem_product.mp hp_e).1,
                       he_sub.2.1 (Finset.mem_product.mp hp_e).2⟩
                  obtain ⟨j, hj, hstep_p, _, hunique⟩ := alg2StepChildIdx_some_spec ht hp_xy
                  have hj_eq : idx = j := hunique idx hidx hp_e
                  subst hj_eq
                  refine ⟨hp_xy, ?_⟩
                  dsimp only [alg2PathAt]
                  rw [hstep_p]
                  dsimp only
                  rw [hrest]
              have hne' : ((e.1.X ×ˢ e.1.Y).filter (fun p => alg2PathAt k e.1 p = rest)).Nonempty :=
                ⟨p₀, Finset.mem_filter.mpr ⟨hpc₀, rfl⟩⟩
              have hc_hs : e.1.HasStructure γ m := ht.2.2.1 e (List.getElem_mem hidx)
              obtain ⟨u, hu_hs, hu_eq, hu_at⟩ :=
                ih m (Nat.succ_le_succ_iff.mp hk) e.1 rest hc_hs hne'
              refine ⟨u, by simpa [Nat.succ_sub_succ] using hu_hs, hF_eq.trans hu_eq, fun p hp => ?_⟩
              dsimp only [F] at hp
              rw [hF_eq] at hp
              have hp_e := (Finset.mem_filter.mp hp).1
              have he_sub := ht.2.2.2.1 e (List.getElem_mem hidx)
              have hp_xy : p ∈ X ×ˢ Y :=
                Finset.mem_product.mpr
                  ⟨he_sub.1 (Finset.mem_product.mp hp_e).1,
                   he_sub.2.1 (Finset.mem_product.mp hp_e).2⟩
              obtain ⟨j, hj, hstep_p, _, hunique⟩ := alg2StepChildIdx_some_spec ht hp_xy
              have hj_eq : idx = j := hunique idx hidx hp_e
              subst hj_eq
              have hnode : alg2NodeAt (k + 1) (.branch X Y I J aliceMoved lc rc) p =
                  alg2NodeAt k e.1 p := by
                dsimp only [alg2NodeAt]
                rw [hstep_p]
              rw [hnode]
              exact hu_at p hp

private theorem alg2PathAt_prefix_and_hstep {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ) :
    ∀ (k d_rem : Nat), k < d_rem → ∀ (t : Alg2Node VX VY α)
      (p₁ p₂ : (VX → Bool) × (VY → Bool)),
      t.HasStructure γ d_rem → p₁ ∈ t.X ×ˢ t.Y → p₂ ∈ t.X ×ˢ t.Y →
      alg2PathAt (k + 1) t p₁ = alg2PathAt (k + 1) t p₂ →
      alg2PathAt k t p₁ = alg2PathAt k t p₂ ∧ alg2HStep k t p₁ = alg2HStep k t p₂ := by
  intro k
  induction k with
  | zero =>
      intro d_rem hk t p₁ p₂ ht hp₁ hp₂ heq
      cases d_rem with
      | zero => omega
      | succ m =>
          cases t with
          | leaf => cases ht
          | branch X Y I J aliceMoved lc rc =>
              obtain ⟨i₁, h₁, hs₁, _, _⟩ := alg2StepChildIdx_some_spec ht hp₁
              obtain ⟨i₂, h₂, hs₂, _, _⟩ := alg2StepChildIdx_some_spec ht hp₂
              dsimp only [alg2PathAt] at heq
              rw [hs₁, hs₂] at heq
              simp only [List.cons.injEq, and_true] at heq
              subst heq
              refine ⟨rfl, ?_⟩
              dsimp only [alg2HStep]
              rw [hs₁, hs₂]
  | succ k ih =>
      intro d_rem hk t p₁ p₂ ht hp₁ hp₂ heq
      cases d_rem with
      | zero => omega
      | succ m =>
          cases t with
          | leaf => cases ht
          | branch X Y I J aliceMoved lc rc =>
              obtain ⟨i₁, h₁, hs₁, hpc₁, _⟩ := alg2StepChildIdx_some_spec ht hp₁
              obtain ⟨i₂, h₂, hs₂, hpc₂, _⟩ := alg2StepChildIdx_some_spec ht hp₂
              dsimp only [alg2PathAt] at heq
              rw [hs₁, hs₂] at heq
              simp only [List.cons.injEq] at heq
              rcases heq with ⟨hi_eq, hrest⟩
              subst hi_eq
              have hc_hs := ht.2.2.1 _ (List.getElem_mem h₁)
              have hih := ih m (Nat.succ_lt_succ_iff.mp hk) _ p₁ p₂
                hc_hs hpc₁ hpc₂ hrest
              constructor
              · dsimp only [alg2PathAt]
                rw [hs₁, hs₂]
                exact congrArg (i₁ :: ·) hih.1
              · dsimp only [alg2HStep]
                rw [hs₁, hs₂]
                exact hih.2

private theorem alg2PathAt_claim20 {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {γ : ℝ} (hγ1 : γ ≤ 1) {d : Nat}
    (π : DetCommProtocol (VX → Bool) (VY → Bool) α) (hdep : isUniformDepth d π) :
    let t₀ := alg2Build γ π Finset.univ Finset.univ ∅ ∅
    ∀ k < d, ∀ path : List Nat,
      let F := (Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
        (fun p => alg2PathAt k t₀ p = path)
      F.Nonempty →
      ∀ τ : ℝ, 0 ≤ τ →
        ((F.filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card : ℝ) ≤
          (2 : ℝ) ^ (-τ) * (F.card : ℝ) := by
  intro t₀ k hk path F hne τ hτ
  have ht0 := alg2Build_props γ d π Finset.univ Finset.univ ∅ ∅ hdep
    (univ_isStructured hγ1) (univ_isStructured hγ1)
  have hF_eq : F = (t₀.X ×ˢ t₀.Y).filter (fun p => alg2PathAt k t₀ p = path) := by
    dsimp only [F]
    rw [ht0.1, ht0.2.1]
    ext p
    simp
  rw [hF_eq] at hne ⊢
  obtain ⟨u, hu_hs, hu_eq, hu_at⟩ :=
    alg2PathAt_fiber_spec γ k d (Nat.le_of_lt hk) t₀ path ht0.2.2.2.2 hne
  have hd_rem : d - k = (d - k - 1) + 1 := by omega
  have hu_hs1 : u.HasStructure γ ((d - k - 1) + 1) := by rwa [← hd_rem]
  cases hu_con : u with
  | leaf =>
      exfalso
      rw [hu_con] at hu_hs1
      exact hu_hs1
  | branch X Y I J aliceMoved lc rc =>
      rw [hu_con] at hu_hs1
      dsimp only [Alg2Node.HasStructure] at hu_hs1
      rw [hu_eq, hu_con]
      dsimp only [Alg2Node.X, Alg2Node.Y]
      have hcard_prod : ((X ×ˢ Y).card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
      let all := lc ++ rc
      cases hmov : aliceMoved
      · have hclaim20 := hu_hs1.2.2.2.2.2.2.2.2 τ hτ
        simp only [hmov, Bool.false_eq_true, ↓reduceIte] at hclaim20
        let badY := Y.filter (fun y => ∃ e ∈ lc ++ rc,
          y ∈ e.1.Y ∧ 1 + τ ≤ Real.logb 2 ((Y.card : ℝ) / (e.2 : ℝ)))
        have hsub : ((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)) ⊆ X ×ˢ badY := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_xy, hp_log⟩
          have hpF : p ∈ (t₀.X ×ˢ t₀.Y).filter (fun p => alg2PathAt k t₀ p = path) := by
            rw [hu_eq, hu_con]; exact hp_xy
          have hu_p : alg2NodeAt k t₀ p = .branch X Y I J aliceMoved lc rc := by
            rw [hu_at p hpF, hu_con]
          rw [alg2HStep_eq_zero_alg2NodeAt, hu_p] at hp_log
          obtain ⟨idx, hidx, hstep_p, hpc_p, _⟩ := alg2StepChildIdx_some_spec hu_hs1 hp_xy
          dsimp only [alg2HStep] at hp_log
          rw [hstep_p, hmov] at hp_log
          simp only [Bool.false_eq_true, ↓reduceIte] at hp_log
          have hp_rc := Finset.mem_product.mp hp_xy
          have hpc_rc := Finset.mem_product.mp hpc_p
          exact Finset.mem_product.mpr ⟨hp_rc.1, Finset.mem_filter.mpr ⟨hp_rc.2,
            ⟨all[idx]'hidx, List.getElem_mem hidx, hpc_rc.2, hp_log⟩⟩⟩
        have hle_prod : (((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card : ℝ) ≤
            (X.card : ℝ) * (badY.card : ℝ) := by
          have hnat : ((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card ≤
              X.card * badY.card := by
            calc ((X ×ˢ Y).filter _).card ≤ (X ×ˢ badY).card := Finset.card_le_card hsub
              _ = X.card * badY.card := Finset.card_product X badY
          exact_mod_cast hnat
        calc (((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card : ℝ)
            ≤ (X.card : ℝ) * (badY.card : ℝ) := hle_prod
          _ ≤ (X.card : ℝ) * ((2 : ℝ) ^ (-τ) * (Y.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hclaim20 (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (-τ) * ((X ×ˢ Y).card : ℝ) := by rw [hcard_prod]; ring
      · have hclaim20 := hu_hs1.2.2.2.2.2.2.2.2 τ hτ
        simp only [hmov, ↓reduceIte] at hclaim20
        let badX := X.filter (fun x => ∃ e ∈ lc ++ rc,
          x ∈ e.1.X ∧ 1 + τ ≤ Real.logb 2 ((X.card : ℝ) / (e.2 : ℝ)))
        have hsub : ((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)) ⊆ badX ×ˢ Y := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_xy, hp_log⟩
          have hpF : p ∈ (t₀.X ×ˢ t₀.Y).filter (fun p => alg2PathAt k t₀ p = path) := by
            rw [hu_eq, hu_con]; exact hp_xy
          have hu_p : alg2NodeAt k t₀ p = .branch X Y I J aliceMoved lc rc := by
            rw [hu_at p hpF, hu_con]
          rw [alg2HStep_eq_zero_alg2NodeAt, hu_p] at hp_log
          obtain ⟨idx, hidx, hstep_p, hpc_p, _⟩ := alg2StepChildIdx_some_spec hu_hs1 hp_xy
          dsimp only [alg2HStep] at hp_log
          rw [hstep_p, hmov] at hp_log
          simp only [↓reduceIte] at hp_log
          have hp_rc := Finset.mem_product.mp hp_xy
          have hpc_rc := Finset.mem_product.mp hpc_p
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp_rc.1,
            ⟨all[idx]'hidx, List.getElem_mem hidx, hpc_rc.1, hp_log⟩⟩, hp_rc.2⟩
        have hle_prod : (((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card : ℝ) ≤
            (badX.card : ℝ) * (Y.card : ℝ) := by
          have hnat : ((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card ≤
              badX.card * Y.card := by
            calc ((X ×ˢ Y).filter _).card ≤ (badX ×ˢ Y).card := Finset.card_le_card hsub
              _ = badX.card * Y.card := Finset.card_product badX Y
          exact_mod_cast hnat
        calc (((X ×ˢ Y).filter (fun p => 1 + τ ≤ alg2HStep k t₀ p)).card : ℝ)
            ≤ (badX.card : ℝ) * (Y.card : ℝ) := hle_prod
          _ ≤ ((2 : ℝ) ^ (-τ) * (X.card : ℝ)) * (Y.card : ℝ) :=
            mul_le_mul_of_nonneg_right hclaim20 (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (-τ) * ((X ×ˢ Y).card : ℝ) := by rw [hcard_prod]; ring

end SubcubeProtocolTree

/-! ## Section 4: Adaptive Bernstein (`Lemma 21`) and General-to-Subcube Conversion (`Lemma 17`) -/

section AdaptiveBernsteinAndGeneralToSubcube

private theorem abel_step_exp {lam zeta a b : ℝ}
    (hlam : 0 < lam) (hlt : lam < zeta) (_hab : a ≤ b) :
    (Real.exp (lam * b) - Real.exp (lam * a)) * Real.exp (-zeta * b) ≤
      (lam / (zeta - lam)) *
        (Real.exp (-(zeta - lam) * a) - Real.exp (-(zeta - lam) * b)) := by
  let mu := zeta - lam
  let delta := b - a
  have hmu : 0 < mu := sub_pos.mpr hlt
  have h1 : 1 - Real.exp (-lam * delta) ≤ lam * delta := by
    have hle := Real.add_one_le_exp (-lam * delta)
    linarith
  have h2 : lam * delta ≤ (lam / mu) * (Real.exp (mu * delta) - 1) := by
    have hle := Real.add_one_le_exp (mu * delta)
    have h3 : mu * delta ≤ Real.exp (mu * delta) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (div_pos hlam hmu).le
    have hsimp : (lam / mu) * (mu * delta) = lam * delta := by
      have hmune : mu ≠ 0 := ne_of_gt hmu
      field_simp [hmune]
    linarith
  have hcomb : 1 - Real.exp (-lam * delta) ≤ (lam / mu) * (Real.exp (mu * delta) - 1) :=
    le_trans h1 h2
  have hmul_exp := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-mu * b)).le
  have hL : (Real.exp (lam * b) - Real.exp (lam * a)) * Real.exp (-zeta * b) =
      Real.exp (-mu * b) * (1 - Real.exp (-lam * delta)) := by
    have e1 : Real.exp (-mu * b) * Real.exp (-lam * delta) =
        Real.exp (lam * a) * Real.exp (-zeta * b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [mu, delta]
      ring
    have e2 : Real.exp (-mu * b) = Real.exp (lam * b) * Real.exp (-zeta * b) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [mu]
      ring
    rw [sub_mul, mul_sub, ← e1, ← e2, mul_one]
  have hR : (lam / mu) * (Real.exp (-mu * a) - Real.exp (-mu * b)) =
      Real.exp (-mu * b) * ((lam / mu) * (Real.exp (mu * delta) - 1)) := by
    have e3 : Real.exp (-mu * b) * Real.exp (mu * delta) = Real.exp (-mu * a) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [delta]
      ring
    rw [← e3]
    ring
  rw [← hL, ← hR] at hmul_exp
  exact hmul_exp

private def abelPairs (a : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | y :: ys => (a, y) :: abelPairs y ys

private theorem abelPairs_ordered :
    ∀ (ys : List ℝ) (a : ℝ), ys.Pairwise (· ≤ ·) → (∀ y ∈ ys, a ≤ y) →
      ∀ pr ∈ abelPairs a ys, pr.1 ≤ pr.2 ∧ 0 ≤ pr.2 - pr.1 ∧ a ≤ pr.1 ∧ a ≤ pr.2
  | [], _, _, _, _, h => by cases h
  | y :: ys, a, hsort, hge, pr, hpr => by
      simp only [abelPairs, List.mem_cons] at hpr
      have hay : a ≤ y := hge y List.mem_cons_self
      have hsort_tail : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
      have hge_tail : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.mp hsort).1
      rcases hpr with rfl | hrest
      · exact ⟨hay, sub_nonneg.mpr hay, le_refl a, hay⟩
      · have ih := abelPairs_ordered ys y hsort_tail hge_tail pr hrest
        exact ⟨ih.1, ih.2.1, le_trans hay ih.2.2.1, le_trans hay ih.2.2.2⟩

private theorem abelPairs_mem_snd {a : ℝ} :
    ∀ {ys : List ℝ} {pr : ℝ × ℝ}, pr ∈ abelPairs a ys → pr.2 ∈ ys
  | [], _, h => by cases h
  | _ :: ys, pr, h => by
      simp only [abelPairs, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (abelPairs_mem_snd hr)

private theorem abelPairs_sum_exp_eq (lam : ℝ) :
    ∀ (ys : List ℝ) (a x : ℝ), ys.Pairwise (· ≤ ·) → ys.Nodup → x ∈ ys →
      Real.exp (lam * a) +
        ((abelPairs a ys).map (fun pr =>
          if pr.2 ≤ x then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum =
      Real.exp (lam * x)
  | [], _, _, _, _, hx => by cases hx
  | y :: ys, a, x, hsort, hnd, hx => by
      simp only [abelPairs, List.map_cons, List.sum_cons]
      have hsort_tail : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
      have hge_tail : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.mp hsort).1
      have hnd_cons := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · have hzero : ((abelPairs x ys).map (fun pr =>
            if pr.2 ≤ x then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          simp only [List.mem_map] at hv
          rcases hv with ⟨pr, hpr, rfl⟩
          have hmem2 : pr.2 ∈ ys := abelPairs_mem_snd hpr
          have hle_xz : x ≤ pr.2 := hge_tail pr.2 hmem2
          have hne_xz : pr.2 ≠ x := fun h => hnd_cons.1 (h ▸ hmem2)
          have hnot : ¬ (pr.2 ≤ x) := fun h => hne_xz (le_antisymm h hle_xz)
          simp [hnot]
        simp [hzero]
      · have hyx : y ≤ x := hge_tail x hx_tail
        have ih := abelPairs_sum_exp_eq lam ys y x hsort_tail hnd_cons.2 hx_tail
        simp only [hyx, ↓reduceIte]
        linarith

private theorem abelPairs_telescope_le (mu : ℝ) :
    ∀ (ys : List ℝ) (a : ℝ),
      ((abelPairs a ys).map (fun pr => Real.exp (-mu * pr.1) - Real.exp (-mu * pr.2))).sum ≤
        Real.exp (-mu * a)
  | [], a => by
      simp only [abelPairs, List.map_nil, List.sum_nil]
      exact (Real.exp_pos (-mu * a)).le
  | y :: ys, a => by
      simp only [abelPairs, List.map_cons, List.sum_cons]
      have ih := abelPairs_telescope_le mu ys y
      linarith

private theorem sum_finset_list_abel {Ω : Type} (H : Finset Ω) (g : Ω → ℝ)
    (c : ℝ × ℝ → ℝ) :
    ∀ (L : List (ℝ × ℝ)),
      ∑ ω ∈ H, (L.map (fun pr => if pr.2 ≤ g ω then c pr else 0)).sum =
        (L.map (fun pr => c pr * ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ))).sum
  | [] => by simp
  | pr :: L => by
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hterm : ∑ ω ∈ H, (if pr.2 ≤ g ω then c pr else 0) =
          c pr * ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      rw [hterm, sum_finset_list_abel H g c L]

private theorem exp_moment_le_of_exp_tail {Ω : Type} [DecidableEq Ω]
    (H : Finset Ω) (g : Ω → ℝ) {lam zeta : ℝ}
    (hlam : 0 < lam) (hlt : lam < zeta)
    (htail : ∀ τ : ℝ, 0 ≤ τ → ((H.filter (fun ω => τ ≤ g ω)).card : ℝ) ≤
      Real.exp (-zeta * τ) * (H.card : ℝ)) :
    ∑ ω ∈ H, Real.exp (lam * g ω) ≤ (zeta / (zeta - lam)) * (H.card : ℝ) := by
  let posSet := (H.image g).filter (fun y => 0 < y)
  let posVals : List ℝ := posSet.sort (· ≤ ·)
  let ps := abelPairs 0 posVals
  have hsort : posVals.Pairwise (· ≤ ·) := Finset.pairwise_sort posSet (· ≤ ·)
  have hnd : posVals.Nodup := Finset.sort_nodup posSet (· ≤ ·)
  have hpos_ge : ∀ y ∈ posVals, (0 : ℝ) ≤ y := by
    intro y hy
    have hmem : y ∈ posSet := (Finset.mem_sort (· ≤ ·)).mp hy
    exact le_of_lt (Finset.mem_filter.mp hmem).2
  have hpt : ∀ ω ∈ H,
      Real.exp (lam * g ω) ≤
        1 + (ps.map (fun pr =>
          if pr.2 ≤ g ω then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum := by
    intro ω hω
    by_cases hg : 0 < g ω
    · have hmem : g ω ∈ posVals :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hω, hg⟩)
      have heq := abelPairs_sum_exp_eq lam posVals 0 (g ω) hsort hnd hmem
      simp only [mul_zero, Real.exp_zero] at heq
      exact le_of_eq heq.symm
    · have hle0 : g ω ≤ 0 := not_lt.mp hg
      have hexp_le1 : Real.exp (lam * g ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le hle0)
      have hsum_nn : 0 ≤ (ps.map (fun pr =>
          if pr.2 ≤ g ω then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum := by
        apply List.sum_nonneg
        intro v hv
        simp only [List.mem_map] at hv
        rcases hv with ⟨pr, hpr, rfl⟩
        split_ifs
        · have hord := (abelPairs_ordered posVals 0 hsort hpos_ge pr hpr).1
          exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hord hlam.le))
        · exact le_refl 0
      linarith
  have hsum_pt : ∑ ω ∈ H, Real.exp (lam * g ω) ≤
      (H.card : ℝ) +
        (ps.map (fun pr =>
          (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) *
            ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ))).sum := by
    calc ∑ ω ∈ H, Real.exp (lam * g ω)
        ≤ ∑ ω ∈ H, (1 + (ps.map (fun pr =>
            if pr.2 ≤ g ω then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum) :=
          Finset.sum_le_sum hpt
      _ = (H.card : ℝ) + ∑ ω ∈ H, (ps.map (fun pr =>
            if pr.2 ≤ g ω then Real.exp (lam * pr.2) - Real.exp (lam * pr.1) else 0)).sum := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (H.card : ℝ) + (ps.map (fun pr =>
            (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) *
              ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ))).sum := by
          rw [sum_finset_list_abel]
  have htail_list :
      (ps.map (fun pr =>
        (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) *
          ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ))).sum ≤
      ((ps.map (fun pr =>
        (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) * Real.exp (-zeta * pr.2))).sum) *
        (H.card : ℝ) := by
    have hmul_list : ∀ L : List (ℝ × ℝ), (∀ pr ∈ L, pr.1 ≤ pr.2 ∧ 0 ≤ pr.2) →
        (L.map (fun pr =>
          (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) *
            ((H.filter (fun ω => pr.2 ≤ g ω)).card : ℝ))).sum ≤
        (L.map (fun pr =>
          (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) * Real.exp (-zeta * pr.2))).sum *
          (H.card : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons pr rest ihL =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have hp := hL pr List.mem_cons_self
          have hdiff_nn : 0 ≤ Real.exp (lam * pr.2) - Real.exp (lam * pr.1) :=
            sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1 hlam.le))
          have ht1 := mul_le_mul_of_nonneg_left (htail pr.2 hp.2) hdiff_nn
          have ht2 := ihL (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          linarith
    exact hmul_list ps (fun pr hpr =>
      let ho := abelPairs_ordered posVals 0 hsort hpos_ge pr hpr
      ⟨ho.1, ho.2.2.2⟩)
  have habel_list :
      (ps.map (fun pr =>
        (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) * Real.exp (-zeta * pr.2))).sum ≤
      lam / (zeta - lam) := by
    have hstep_sum :
        (ps.map (fun pr =>
          (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) * Real.exp (-zeta * pr.2))).sum ≤
        (ps.map (fun pr =>
          (lam / (zeta - lam)) *
            (Real.exp (-(zeta - lam) * pr.1) - Real.exp (-(zeta - lam) * pr.2)))).sum := by
      have hlist_le : ∀ L : List (ℝ × ℝ), (∀ pr ∈ L, pr.1 ≤ pr.2) →
          (L.map (fun pr =>
            (Real.exp (lam * pr.2) - Real.exp (lam * pr.1)) * Real.exp (-zeta * pr.2))).sum ≤
          (L.map (fun pr =>
            (lam / (zeta - lam)) *
              (Real.exp (-(zeta - lam) * pr.1) - Real.exp (-(zeta - lam) * pr.2)))).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons pr rest ihL =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := abel_step_exp hlam hlt (hL pr List.mem_cons_self)
            have h2 := ihL (fun q hq => hL q (List.mem_cons_of_mem _ hq))
            linarith
      exact hlist_le ps (fun pr hpr => (abelPairs_ordered posVals 0 hsort hpos_ge pr hpr).1)
    have hpull :
        (ps.map (fun pr =>
          (lam / (zeta - lam)) *
            (Real.exp (-(zeta - lam) * pr.1) - Real.exp (-(zeta - lam) * pr.2)))).sum =
        (lam / (zeta - lam)) *
          (ps.map (fun pr =>
            Real.exp (-(zeta - lam) * pr.1) - Real.exp (-(zeta - lam) * pr.2))).sum := by
      clear hstep_sum
      induction ps with
      | nil => simp
      | cons pr rest ihL =>
          simp only [List.map_cons, List.sum_cons, ihL]
          ring
    have htel := abelPairs_telescope_le (zeta - lam) posVals 0
    simp only [mul_zero, Real.exp_zero] at htel
    have hcoeff_nn : 0 ≤ lam / (zeta - lam) := (div_pos hlam (sub_pos.mpr hlt)).le
    have hmul_tel := mul_le_mul_of_nonneg_left htel hcoeff_nn
    rw [mul_one] at hmul_tel
    linarith
  have hcomb : (H.card : ℝ) + (lam / (zeta - lam)) * (H.card : ℝ) =
      (zeta / (zeta - lam)) * (H.card : ℝ) := by
    have hzne : zeta - lam ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    field_simp [hzne]
    ring
  nlinarith [Nat.cast_nonneg (α := ℝ) H.card]

/-- Adaptive Bernstein inequality (`Lemma 21` of RSSY25): if `h 0, ..., h (d-1)` form an
adapted sequence relative to filtration signatures `hist` whose conditional one-sided tail
at every `τ ≥ 0` satisfies `Pr[h_k ≥ τ | hist_k = w] ≤ exp (-ζ * τ)`, then
`Pr[∑_{k < d} h_k ≥ (4 / ζ) * d] ≤ exp (-d)`. -/
theorem adaptive_bernstein_bound {Ω β : Type} [DecidableEq Ω] [DecidableEq β]
    (H₀ : Finset Ω) (d : Nat) (h : Nat → Ω → ℝ) (hist : Nat → Ω → β) {zeta : ℝ}
    (hzeta : 0 < zeta)
    (href : ∀ k < d, ∀ ω₁ ∈ H₀, ∀ ω₂ ∈ H₀,
      hist (k + 1) ω₁ = hist (k + 1) ω₂ → hist k ω₁ = hist k ω₂ ∧ h k ω₁ = h k ω₂)
    (htail : ∀ k < d, ∀ w ∈ H₀.image (hist k), ∀ τ : ℝ, 0 ≤ τ →
      (((H₀.filter (fun ω => hist k ω = w)).filter (fun ω => τ ≤ h k ω)).card : ℝ) ≤
        Real.exp (-zeta * τ) * ((H₀.filter (fun ω => hist k ω = w)).card : ℝ)) :
    ((H₀.filter (fun ω => (4 / zeta) * (d : ℝ) ≤ ∑ j ∈ Finset.range d, h j ω)).card : ℝ) ≤
      Real.exp (-(d : ℝ)) * (H₀.card : ℝ) := by
  have href_down : ∀ {m k : Nat} (hm : m ≤ k) (hk : k ≤ d) {ω₁ ω₂ : Ω},
      ω₁ ∈ H₀ → ω₂ ∈ H₀ → hist k ω₁ = hist k ω₂ → hist m ω₁ = hist m ω₂ := by
    intro m k hm hk ω₁ ω₂ hω₁ hω₂ heq
    induction k with
    | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0; exact heq
    | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact heq
        · have hle : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hm hmk)
          exact ih hle (Nat.le_of_succ_le hk)
            (href k (Nat.lt_of_succ_le hk) ω₁ hω₁ ω₂ hω₂ heq).1
  have hconst_prefix : ∀ k ≤ d, ∀ ω₁ ∈ H₀, ∀ ω₂ ∈ H₀,
      hist k ω₁ = hist k ω₂ →
      ∑ j ∈ Finset.range k, h j ω₁ = ∑ j ∈ Finset.range k, h j ω₂ := by
    intro k hk ω₁ hω₁ ω₂ hω₂ heq
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have heq_succ := href_down (Nat.succ_le_of_lt hj_lt) hk hω₁ hω₂ heq
    exact (href j (lt_of_lt_of_le hj_lt hk) ω₁ hω₁ ω₂ hω₂ heq_succ).2
  have hmom : ∀ k ≤ d,
      ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) ≤
        (2 : ℝ) ^ k * (H₀.card : ℝ) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, pow_zero, one_mul, le_refl]
    | succ k ih =>
        intro hk
        have hlt_d : k < d := Nat.lt_of_succ_le hk
        have hfib1 :
            ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω) =
              ∑ w ∈ H₀.image (hist k),
                ∑ ω ∈ H₀.filter (fun ω => hist k ω = w),
                  Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun ω hω => Finset.mem_image_of_mem (hist k) hω)
            (fun ω => Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω))).symm
        have hfib2 :
            ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) =
              ∑ w ∈ H₀.image (hist k),
                ∑ ω ∈ H₀.filter (fun ω => hist k ω = w),
                  Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun ω hω => Finset.mem_image_of_mem (hist k) hω)
            (fun ω => Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω))).symm
        have hstep_sum :
            ∑ w ∈ H₀.image (hist k),
              ∑ ω ∈ H₀.filter (fun ω => hist k ω = w),
                Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω) ≤
            2 * ∑ w ∈ H₀.image (hist k),
              ∑ ω ∈ H₀.filter (fun ω => hist k ω = w),
                Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨ω₀, hω₀, hw0⟩ := Finset.mem_image.mp hw
          let Fw := H₀.filter (fun ω => hist k ω = w)
          let c := Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω₀)
          have hsplit_Fw :
              ∑ ω ∈ Fw, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω) =
                c * ∑ ω ∈ Fw, Real.exp ((zeta / 2) * h k ω) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ω hω
            have hω_rc := Finset.mem_filter.mp hω
            have hpref := hconst_prefix k (Nat.le_of_lt hlt_d) ω hω_rc.1 ω₀ hω₀ (hω_rc.2.trans hw0.symm)
            rw [Finset.sum_range_succ, mul_add, Real.exp_add, hpref]
          have hmom_Fw := exp_moment_le_of_exp_tail Fw (fun ω => h k ω)
            (half_pos hzeta) (half_lt_self hzeta) (htail k hlt_d w hw)
          have hfrac : zeta / (zeta - zeta / 2) = 2 := by
            have hne : zeta ≠ 0 := ne_of_gt hzeta
            field_simp [hne]
            ring
          rw [hfrac] at hmom_Fw
          have hconst_Fw :
              ∑ ω ∈ Fw, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) =
                c * (Fw.card : ℝ) := by
            have hcongr :
                ∑ ω ∈ Fw, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) =
                  ∑ _ ∈ Fw, c := by
              apply Finset.sum_congr rfl
              intro ω hω
              have hω_rc := Finset.mem_filter.mp hω
              rw [hconst_prefix k (Nat.le_of_lt hlt_d) ω hω_rc.1 ω₀ hω₀ (hω_rc.2.trans hw0.symm)]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hc_nn : 0 ≤ c := (Real.exp_pos _).le
          calc ∑ ω ∈ Fw, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω)
              = c * ∑ ω ∈ Fw, Real.exp ((zeta / 2) * h k ω) := hsplit_Fw
            _ ≤ c * (2 * (Fw.card : ℝ)) := mul_le_mul_of_nonneg_left hmom_Fw hc_nn
            _ = 2 * (c * (Fw.card : ℝ)) := by ring
            _ = 2 * ∑ ω ∈ Fw, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) := by
                rw [hconst_Fw]
        calc ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range (k + 1), h j ω)
            = _ := hfib1
          _ ≤ 2 * ∑ w ∈ H₀.image (hist k),
                ∑ ω ∈ H₀.filter (fun ω => hist k ω = w),
                  Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) := hstep_sum
          _ = 2 * ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range k, h j ω) := by
              rw [← hfib2]
          _ ≤ 2 * ((2 : ℝ) ^ k * (H₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hlt_d)) (by norm_num)
          _ = (2 : ℝ) ^ (k + 1) * (H₀.card : ℝ) := by rw [pow_succ']; ring
  let bad := H₀.filter (fun ω => (4 / zeta) * (d : ℝ) ≤ ∑ j ∈ Finset.range d, h j ω)
  have hmarkov1 :
      (bad.card : ℝ) * Real.exp (2 * (d : ℝ)) ≤
        ∑ ω ∈ bad, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range d, h j ω) := by
    have hsum_le :
        ∑ _ ∈ bad, Real.exp (2 * (d : ℝ)) ≤
          ∑ ω ∈ bad, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range d, h j ω) := by
      apply Finset.sum_le_sum
      intro ω hω
      apply Real.exp_le_exp.mpr
      have hbad := (Finset.mem_filter.mp hω).2
      have hmul := mul_le_mul_of_nonneg_left hbad (half_pos hzeta).le
      have hsimp : (zeta / 2) * ((4 / zeta) * (d : ℝ)) = 2 * (d : ℝ) := by
        have hzne : zeta ≠ 0 := ne_of_gt hzeta
        field_simp [hzne]
        ring
      linarith
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
  have hmarkov2 :
      ∑ ω ∈ bad, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range d, h j ω) ≤
        ∑ ω ∈ H₀, Real.exp ((zeta / 2) * ∑ j ∈ Finset.range d, h j ω) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => (Real.exp_pos _).le)
  have hmom_d := hmom d (le_refl d)
  have h2_le_exp : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) h2e d
      _ = Real.exp ((d : ℝ) * 1) := (Real.exp_nat_mul 1 d).symm
      _ = Real.exp (d : ℝ) := by rw [mul_one]
  have hcomb : (bad.card : ℝ) * Real.exp (2 * (d : ℝ)) ≤
      Real.exp (d : ℝ) * (H₀.card : ℝ) := by
    calc (bad.card : ℝ) * Real.exp (2 * (d : ℝ))
        ≤ (2 : ℝ) ^ d * (H₀.card : ℝ) := le_trans hmarkov1 (le_trans hmarkov2 hmom_d)
      _ ≤ Real.exp (d : ℝ) * (H₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le_exp (Nat.cast_nonneg _)
  have hmul_inv := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(2 * (d : ℝ)))).le
  have hL_cancel :
      (bad.card : ℝ) * Real.exp (2 * (d : ℝ)) * Real.exp (-(2 * (d : ℝ))) = (bad.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hR_cancel :
      Real.exp (d : ℝ) * (H₀.card : ℝ) * Real.exp (-(2 * (d : ℝ))) =
        Real.exp (-(d : ℝ)) * (H₀.card : ℝ) := by
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hL_cancel, hR_cancel] at hmul_inv
  exact hmul_inv

private noncomputable def pruneAlg2 {VX VY α : Type}
    (bound : ℝ) : Nat → Alg2Node VX VY α → SubcubeNode VX VY α
  | 0, .leaf X Y I J out => .leaf X Y I J out
  | 0, .branch X Y I J aliceMoved _ _ => .branch X Y I J aliceMoved []
  | _ + 1, .leaf X Y I J out => .leaf X Y I J out
  | d + 1, .branch X Y I J aliceMoved lc rc =>
      let kept := (lc ++ rc).filter (fun e => decide ((e.1.I.card + e.1.J.card : ℝ) ≤ bound))
      .branch X Y I J aliceMoved (kept.map (fun e => pruneAlg2 bound d e.1))

private theorem pruneAlg2_root_fields {VX VY α : Type} (bound : ℝ) (d : Nat)
    (t : Alg2Node VX VY α) :
    (pruneAlg2 bound d t).X = t.X ∧ (pruneAlg2 bound d t).Y = t.Y ∧
    (pruneAlg2 bound d t).I = t.I ∧ (pruneAlg2 bound d t).J = t.J := by
  cases d <;> cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pruneAlg2_valid {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ bound : ℝ) :
    ∀ (d : Nat) (t : Alg2Node VX VY α),
      t.HasStructure γ d → (t.I.card + t.J.card : ℝ) ≤ bound →
      IsValidSubcubeTree γ bound (pruneAlg2 bound d t)
  | 0, .leaf X Y I J out, hs, hbd => IsValidSubcubeTree.leaf hs.1 hs.2 hbd
  | 0, .branch _ _ _ _ _ _ _, hs, _ => by cases hs
  | _ + 1, .leaf _ _ _ _ _, hs, _ => by cases hs
  | d + 1, .branch X Y I J aliceMoved lc rc, hs, hbd => by
      dsimp only [pruneAlg2]
      dsimp only [Alg2Node.HasStructure] at hs
      refine IsValidSubcubeTree.branch hs.1 hs.2.1 hbd ?_ ?_ ?_ ?_
      · intro w hw
        simp only [List.mem_map, List.mem_filter] at hw
        rcases hw with ⟨e, ⟨he_mem, he_bd⟩, rfl⟩
        have he_bd' : (e.1.I.card + e.1.J.card : ℝ) ≤ bound := of_decide_eq_true he_bd
        exact pruneAlg2_valid γ bound d e.1 (hs.2.2.1 e he_mem) he_bd'
      · intro w hw
        simp only [List.mem_map, List.mem_filter] at hw
        rcases hw with ⟨e, ⟨he_mem, _⟩, rfl⟩
        have hf := pruneAlg2_root_fields bound d e.1
        rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
        exact hs.2.2.2.1 e he_mem
      · intro w hw
        simp only [List.mem_map, List.mem_filter] at hw
        rcases hw with ⟨e, ⟨he_mem, _⟩, rfl⟩
        have hf := pruneAlg2_root_fields bound d e.1
        have hi := hs.2.2.2.2.1 e he_mem
        cases aliceMoved
        · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
          rwa [hf.1, hf.2.2.1]
        · simp only [↓reduceIte] at hi ⊢
          rwa [hf.2.1, hf.2.2.2]
      · have hfilt := hs.2.2.2.2.2.1.filter
          (fun e => decide ((e.1.I.card + e.1.J.card : ℝ) ≤ bound))
        rw [List.pairwise_map]
        refine hfilt.imp (fun {e₁ e₂} hdisj => ?_)
        have h1 := pruneAlg2_root_fields bound d e₁.1
        have h2 := pruneAlg2_root_fields bound d e₂.1
        rwa [h1.1, h1.2.1, h2.1, h2.2.1]

private theorem pruneAlg2_leavesAgree {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ : ℝ)
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) (bound : ℝ) :
    ∀ (d : Nat) (t : Alg2Node VX VY α), t.HasStructure γ d → t.LeavesAgree prot →
      SubcubeLeafAgrees prot (pruneAlg2 bound d t)
  | 0, .leaf _ _ _ _ _, _, hag => by
      rw [pruneAlg2, SubcubeLeafAgrees]
      dsimp only [Alg2Node.LeavesAgree] at hag
      exact hag
  | 0, .branch _ _ _ _ _ _ _, hs, _ => by cases hs
  | _ + 1, .leaf _ _ _ _ _, hs, _ => by cases hs
  | d + 1, .branch _ _ _ _ _ lc rc, hs, hag => by
      rw [pruneAlg2, SubcubeLeafAgrees]
      dsimp only [Alg2Node.HasStructure] at hs
      dsimp only [Alg2Node.LeavesAgree] at hag
      rw [alg2Node_leavesAgreeList_iff, alg2Node_leavesAgreeList_iff] at hag
      intro w hw
      simp only [List.mem_map, List.mem_filter] at hw
      rcases hw with ⟨e, ⟨he_mem, _⟩, rfl⟩
      rcases List.mem_append.mp he_mem with h1 | h2
      · exact pruneAlg2_leavesAgree γ prot bound d e.1 (hs.2.2.1 e he_mem) (hag.1 e h1)
      · exact pruneAlg2_leavesAgree γ prot bound d e.1 (hs.2.2.1 e he_mem) (hag.2 e h2)

private theorem mem_pruneAlg2_coveredPairs {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (γ bound : ℝ) :
    ∀ (d : Nat) (t : Alg2Node VX VY α) (p : (VX → Bool) × (VY → Bool)),
      t.HasStructure γ d → p ∈ t.X ×ˢ t.Y →
      (∀ k ≤ d, ((alg2NodeAt k t p).I.card : ℝ) + ((alg2NodeAt k t p).J.card : ℝ) ≤ bound) →
      p ∈ (pruneAlg2 bound d t).coveredPairs
  | 0, .leaf X Y I J out, p, _, hp, _ => by
      rw [pruneAlg2, SubcubeNode.coveredPairs]
      dsimp only [Alg2Node.X, Alg2Node.Y] at hp
      exact hp
  | 0, .branch _ _ _ _ _ _ _, _, hs, _, _ => by cases hs
  | _ + 1, .leaf _ _ _ _ _, _, hs, _, _ => by cases hs
  | d + 1, .branch X Y I J aliceMoved lc rc, p, hs, hp, hbd => by
      obtain ⟨idx, hidx, hstep, hpc, _⟩ := alg2StepChildIdx_some_spec hs hp
      let all := lc ++ rc
      let e := all[idx]'hidx
      have h1_bd : (e.1.I.card : ℝ) + (e.1.J.card : ℝ) ≤ bound := by
        have h1 := hbd 1 (Nat.succ_le_succ (Nat.zero_le d))
        have hnode1 : alg2NodeAt 1 (.branch X Y I J aliceMoved lc rc) p = e.1 := by
          dsimp only [alg2NodeAt]
          rw [hstep]
        rwa [hnode1] at h1
      have hk_child : ∀ k ≤ d,
          ((alg2NodeAt k e.1 p).I.card : ℝ) + ((alg2NodeAt k e.1 p).J.card : ℝ) ≤ bound := by
        intro k hk
        have hk1 := hbd (k + 1) (Nat.succ_le_succ hk)
        have hnodek : alg2NodeAt (k + 1) (.branch X Y I J aliceMoved lc rc) p =
            alg2NodeAt k e.1 p := by
          dsimp only [alg2NodeAt]
          rw [hstep]
        rwa [hnodek] at hk1
      have hc_cov := mem_pruneAlg2_coveredPairs γ bound d e.1 p
        (hs.2.2.1 e (List.getElem_mem hidx)) hpc hk_child
      dsimp only [pruneAlg2]
      rw [SubcubeNode.mem_coveredPairs_branch]
      refine ⟨pruneAlg2 bound d e.1, ?_, hc_cov⟩
      simp only [List.mem_map, List.mem_filter]
      exact ⟨e, ⟨List.getElem_mem hidx, decide_eq_true h1_bd⟩, rfl⟩

/-- Main subcube-like conversion theorem (`Lemma 17` of RSSY25): any deterministic
communication protocol `prot` of cost at most `d` over `(VX → Bool) × (VY → Bool)` yields a
pruned `γ`-subcube-like tree `t` of codimension at most `7 * d / (1 - γ)` whose leaves agree
with `prot` and whose uncovered input fraction is at most `Real.exp (-d)`. -/
theorem general_to_subcube {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] (prot : DetCommProtocol (VX → Bool) (VY → Bool) α)
    {d : Nat} (hcost : prot.ccCost ≤ d) {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ t : SubcubeNode VX VY α,
      IsValidSubcubeTree γ (7 * (d : ℝ) / (1 - γ)) t ∧
      SubcubeLeafAgrees prot t ∧
      t.X = Finset.univ ∧
      t.Y = Finset.univ ∧
      t.I = ∅ ∧
      t.J = ∅ ∧
      (((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
        (fun p => p ∉ t.coveredPairs)).card : ℝ) ≤
        Real.exp (-(d : ℝ)) *
          ((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).card : ℝ) := by
  let π := padDetCommProtocol d prot
  have hdep : isUniformDepth d π := padDetCommProtocol_isUniformDepth d prot hcost
  let t₀ := alg2Build γ π Finset.univ Finset.univ ∅ ∅
  have ht0 := alg2Build_props γ d π Finset.univ Finset.univ ∅ ∅ hdep
    (univ_isStructured (le_of_lt hγ1)) (univ_isStructured (le_of_lt hγ1))
  have hag0 : t₀.LeavesAgree prot := by
    exact alg2Build_leavesAgree_on γ π prot Finset.univ Finset.univ ∅ ∅
      ⟨fun _ => false, fun _ _ _ h => by cases h⟩
      ⟨fun _ => false, fun _ _ _ h => by cases h⟩
      (fun x _ y _ => (padDetCommProtocol_eval d prot x y).symm)
  let bound : ℝ := 7 * (d : ℝ) / (1 - γ)
  let t := pruneAlg2 bound d t₀
  have hbd_root : (t₀.I.card + t₀.J.card : ℝ) ≤ bound := by
    rw [ht0.2.2.1, ht0.2.2.2.1]
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (sub_pos.mpr hγ1).le
  have hvalid : IsValidSubcubeTree γ bound t :=
    pruneAlg2_valid γ bound d t₀ ht0.2.2.2.2 hbd_root
  have hagree : SubcubeLeafAgrees prot t :=
    pruneAlg2_leavesAgree γ prot bound d t₀ ht0.2.2.2.2 hag0
  have hroot := pruneAlg2_root_fields bound d t₀
  refine ⟨t, hvalid, hagree, hroot.1.trans ht0.1, hroot.2.1.trans ht0.2.1,
    hroot.2.2.1.trans ht0.2.2.1, hroot.2.2.2.trans ht0.2.2.2.1, ?_⟩
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  let H₀ : Finset ((VX → Bool) × (VY → Bool)) := Finset.univ
  have hbern := adaptive_bernstein_bound H₀ d
    (fun k p => alg2HStep k t₀ p - 1) (fun k p => alg2PathAt k t₀ p)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (fun k hk p₁ _ p₂ _ heq => by
      have hp₁ : p₁ ∈ t₀.X ×ˢ t₀.Y := by rw [ht0.1, ht0.2.1]; exact Finset.mem_univ p₁
      have hp₂ : p₂ ∈ t₀.X ×ˢ t₀.Y := by rw [ht0.1, ht0.2.1]; exact Finset.mem_univ p₂
      have hpr := alg2PathAt_prefix_and_hstep γ k d hk t₀ p₁ p₂ ht0.2.2.2.2 hp₁ hp₂ heq
      exact ⟨hpr.1, congrArg (· - 1) hpr.2⟩)
    (fun k hk w hw τ hτ => by
      have hne : (H₀.filter (fun p => alg2PathAt k t₀ p = w)).Nonempty := by
        obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp hw
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpw⟩⟩
      have hc20 := alg2PathAt_claim20 (le_of_lt hγ1) π hdep k hk w hne τ hτ
      have hpow_exp : (2 : ℝ) ^ (-τ) = Real.exp (-Real.log 2 * τ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hfilt_eq :
          (H₀.filter (fun p => alg2PathAt k t₀ p = w)).filter (fun p => τ ≤ alg2HStep k t₀ p - 1) =
          (H₀.filter (fun p => alg2PathAt k t₀ p = w)).filter
            (fun p => 1 + τ ≤ alg2HStep k t₀ p) := by
        ext p
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      rw [hfilt_eq, ← hpow_exp]
      exact hc20)
  have hlog2_lb : (2 : ℝ) / 3 < Real.log 2 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 < 8 := by
      have h2eq : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2eq, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlog_lt := Real.log_lt_log (Real.exp_pos 2) he2
    rw [Real.log_exp] at hlog_lt
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) := by norm_num
    rw [h8, Real.log_pow] at hlog_lt
    norm_num at hlog_lt
    linarith
  have hbad_sub :
      H₀.filter (fun p => p ∉ t.coveredPairs) ⊆
      H₀.filter (fun p => (4 / Real.log 2) * (d : ℝ) ≤
        ∑ j ∈ Finset.range d, (alg2HStep j t₀ p - 1)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpH, hpnot⟩
    have hp0 : p ∈ t₀.X ×ˢ t₀.Y := by rw [ht0.1, ht0.2.1]; exact Finset.mem_univ p
    have hnot_all : ¬ ∀ k ≤ d,
        ((alg2NodeAt k t₀ p).I.card : ℝ) + ((alg2NodeAt k t₀ p).J.card : ℝ) ≤ bound := by
      intro hall
      exact hpnot (mem_pruneAlg2_coveredPairs γ bound d t₀ p ht0.2.2.2.2 hp0 hall)
    push Not at hnot_all
    obtain ⟨k, hk, hgt⟩ := hnot_all
    have hmul_lt : 7 * (d : ℝ) <
        (1 - γ) * (((alg2NodeAt k t₀ p).I.card : ℝ) + ((alg2NodeAt k t₀ p).J.card : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left hgt h1mγ
      dsimp only [bound] at h1
      rwa [mul_div_cancel₀ _ (ne_of_gt h1mγ)] at h1
    have hcod := alg2Path_codim_le (le_of_lt hγ1) π hdep p k hk
    have hsum_h : 7 * (d : ℝ) ≤ ∑ j ∈ Finset.range d, alg2HStep j t₀ p :=
      le_trans (le_of_lt hmul_lt) hcod
    have hsum_sub :
        ∑ j ∈ Finset.range d, (alg2HStep j t₀ p - 1) =
          (∑ j ∈ Finset.range d, alg2HStep j t₀ p) - (d : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h4_le_6 : (4 / Real.log 2) * (d : ℝ) ≤ 6 * (d : ℝ) := by
      have hdiv : 4 / Real.log 2 ≤ 6 := by
        have hpos : 0 < Real.log 2 := by linarith
        exact (div_le_iff₀ hpos).mpr (by linarith)
      exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg d)
    exact Finset.mem_filter.mpr ⟨hpH, by linarith⟩
  have hcard_le : ((H₀.filter (fun p => p ∉ t.coveredPairs)).card : ℝ) ≤
      ((H₀.filter (fun p => (4 / Real.log 2) * (d : ℝ) ≤
        ∑ j ∈ Finset.range d, (alg2HStep j t₀ p - 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hbad_sub
  exact le_trans hcard_le hbern

end AdaptiveBernsteinAndGeneralToSubcube

