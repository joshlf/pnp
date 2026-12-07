/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CPS06StampVarietiesAndWreathCore
import PNP.FiniteMonoidsNC1BT88Atlas

/-!
# `QLDA` Decidability, `FO²[reg]`, Neutral-Letter Collapse, & Choice-Free Witnesses (`CP '22`)

This module formalizes the Cadilhac–Paperman characterization and decidability framework for
regular languages in wire-linear `AC⁰` (*Acta Informatica* 59(4):401–426, 2022,
`doi:10.1007/s00236-022-00432-2`), together with the exact algebraic separation between the
stable-semigroup `QLDA` criterion and the faulty monoid-idempotent variant, the neutral-letter
collapse (`DA ∩ NL`), an unconditional `InPureAC0 kB2Word` proof via `BrandtB2Monoid`, and five
choice-free `decide` witnesses:

1. **Exact `QLDA` Specification, Faulty Monoid Contrast, & `NL` Collapse (`Section 1`):**
   - Defines **`InQLDAStamp μ := InLDA (StableSemigroup μ)`**, i.e.,
     `∀ e ∈ E(S(μ)), e · S(μ) · e ∈ DA`, quantified strictly over idempotents of the syntactic
     stable semigroup `S(μ) = μ(Σ^s)`.
   - Proves the elementary regular-is-idempotent equivalence (`inQLDAStamp_iff_regularIsIdem`),
     unconditional decidability (`decidableInQLDAStamp`), and aperiodicity of `S(μ)`
     (`inQLDAStamp_implies_stable_aperiodic`).
   - Contrasts `InQLDAStamp μ` against the faulty monoid-idempotent variant
     `FaultyMonoidQLDA μ := InLDA (ReachableMonoid μ)` (which includes `e = 1_M` and therefore
     collapses to `InDA (ReachableMonoid μ)` by `faultyMonoidQLDA_iff_inDA_reachable`).
   - Proves **`hasNeutralLetter_qlda_iff_da`**: whenever `HasNeutralLetter μ` (`∃ a, μ.gen a = 1`),
     `InQLDAStamp μ ↔ InDA (ReachableMonoid μ)` (the exact `DA ∩ NL` collapse of Koucký–Pudlák–Thérien).
2. **Certified Choice-Free `QLDA` & Reachable Non-`DA` Checkers (`Section 2`):**
   - Implements list-based executable stable-semigroup certification `checkQLDACert` and reachable
     regular-non-idempotent search `checkReachNonDA`, proving soundness and completeness
     (`checkQLDACert_some_iff`, `checkReachNonDA_sound`).
3. **Concrete Benchmark DFAs, 5 Choice-Free `decide` Witnesses, & `kB2Word ∈ InPureAC0` (`Section 3`):**
   - Constructs concrete `FinDFA`s for `D_1^{(2)}` (`dfa_d1_2`), `R_1^{(3)}` (`dfa_r1_3`),
     `D_1^{(3)}` (`dfa_d1_3`), `K = (c* a c* b c*)*` (`dfa_kB2`), and `PARITY` (`dfa_parity`),
     proving semantic agreement with `d1_2_word`, `r1_3_word`, `d1_3_word`, and `parityWord`.
   - Verifies via choice-free kernel `decide`:
     - `D_1^{(2)} ∈ QLDA` while `¬ FaultyMonoidQLDA` (`witness_d1_2_qlda_vs_faultyMonoid`),
     - `R_1^{(3)} ∈ QLDA` (period-3 `S(μ)`) while `¬ FaultyMonoidQLDA` (`witness_r1_3_qlda_vs_faultyMonoid`),
     - `D_1^{(3)} ∉ QLDA` (`witness_d1_3_not_qlda`),
     - `K ∉ QLDA` (`witness_kB2_not_qlda`, with `HasNeutralLetter`),
     - `PARITY ∉ QLDA` (`witness_parity_not_qlda`, with `HasNeutralLetter`).
   - Proves **`kB2Word_in_pure_ac0 : InPureAC0 kB2Word`** unconditionally via a length-`n`
     `MonoidProgram` over `WreathProd U2Elem BrandtB2Monoid` and `polyMonoidComputes_inPureAC0_of_aperiodic`,
     yielding `kpt05_wlac0_strict_subset_pure_ac0` (`WLAC⁰ ⊊ AC⁰` under `KPTWireEliminationPrinciple`).
4. **`FO²[reg]` Syntax/Semantics & `CP '22` Characterization Principle (`Section 4`):**
   - Formalizes two-variable first-order logic with regular monadic prefix predicates `FO2RegFormula`
     and `InFO2Reg`, and packages `CP22CharacterizationPrinciple` (`WLAC⁰ ∩ Reg = FO²[reg] = QLDA`)
     with proved corollaries for `D_1^{(2)}`, `R_1^{(3)}`, `D_1^{(3)}`, and decidability.
-/

namespace PNP.CP22QLDADecidabilityAndWitnessCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.BT88MonoidProgramCore (MonoidInstr MonoidProgram PolyMonoidComputes WreathProd)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U2Elem InPureAC0 aperiodic_u2 aperiodic_wreath
  polyMonoidComputes_inPureAC0_of_aperiodic)
open PNP.KPT05WireLinearAC0LowerBoundCore (InWLAC0 d1_2_word d1_3_word r1_3_word kB2Word
  KPTWireEliminationPrinciple kpt05_wlac0_strict_subset_pure_ac0_of)
open PNP.CPS06StampVarietiesAndWreathCore (spow idemPow idemPow_idem idemPow_unique
  LocalSubsemigroup InDA RegularIsIdem IsAperiodicSemigroup InLDA inDA_iff_regularIsIdem
  inDA_of_divides inDA_implies_inLDA BrandtB2 BrandtB2Monoid aperiodic_brandtB2Monoid
  MonoidStamp StampRecognizes HasNeutralLetter FinsetProd finsetMul mem_finsetMul stampGenFinset
  mem_spow_stampGenFinset stableFinset stableExp mem_stableFinset_iff stableFinset_mul_self
  stableFinset_unique StableSemigroup hasNeutralLetter_eval_mem_stableFinset
  hasNeutralLetter_surj_eq_univ TransMonoid FinDFA dfaStamp dfaStamp_eval_apply)

/-! ## Section 1: Exact `QLDA`, Faulty Monoid Contrast, `NL` Collapse, & Decidability -/

/-- **Exact `QLDA` Stamp Criterion (`InQLDAStamp`):**
A finite monoid stamp `μ : α* → M` belongs to **`QLDA`** iff its stable semigroup `S(μ) = μ(Σ^s)`
lies in `LDA`, i.e., `∀ e ∈ E(S(μ)), e · S(μ) · e ∈ DA`. -/
def InQLDAStamp {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) : Prop :=
  InLDA (StableSemigroup μ)

/-- `QLDA` membership for a finite deterministic automaton `FinDFA α Q`. -/
def InQLDADFA {α : Type} {Q : Nat} [Fintype α] (M : FinDFA α Q) : Prop :=
  InQLDAStamp (dfaStamp M)

/-- **Elementary Regular-Is-Idempotent Characterization of `QLDA` (`inQLDAStamp_iff_regularIsIdem`):**
`InQLDAStamp μ` holds iff for every idempotent `e ∈ S(μ)` and every `x ∈ e · S(μ) · e`, if `x` has
a local pseudoinverse `y ∈ e · S(μ) · e` (`x * y * x = x`), then `x * x = x`. -/
theorem inQLDAStamp_iff_regularIsIdem {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] (μ : MonoidStamp α M) :
    InQLDAStamp μ ↔
      ∀ e ∈ stableFinset μ, e * e = e →
      ∀ x ∈ stableFinset μ, e * x = x → x * e = x →
      ∀ y ∈ stableFinset μ, e * y = y → y * e = y →
        x * y * x = x → x * x = x := by
  constructor
  · intro hQ e he hed x hx hex hxe y hy hey hye hxyx
    let e' : StableSemigroup μ := ⟨e, he⟩
    have hDA := hQ e' (Subtype.ext hed)
    have hR := inDA_iff_regularIsIdem.mp hDA
    let x' : LocalSubsemigroup (StableSemigroup μ) e' :=
      ⟨⟨x, hx⟩, Subtype.ext hex, Subtype.ext hxe⟩
    let y' : LocalSubsemigroup (StableSemigroup μ) e' :=
      ⟨⟨y, hy⟩, Subtype.ext hey, Subtype.ext hye⟩
    have hreg : x' * y' * x' = x' := Subtype.ext (Subtype.ext hxyx)
    exact congrArg (fun z => z.1.1) (hR x' ⟨y', hreg⟩)
  · intro h e he
    rw [inDA_iff_regularIsIdem]
    rintro ⟨⟨x, hx⟩, hex, hxe⟩ ⟨⟨⟨y, hy⟩, hey, hye⟩, hxyx⟩
    apply Subtype.ext; apply Subtype.ext
    exact h e.1 e.2 (congrArg Subtype.val he) x hx (congrArg Subtype.val hex)
      (congrArg Subtype.val hxe) y hy (congrArg Subtype.val hey)
      (congrArg Subtype.val hye) (congrArg (fun z => z.1.1) hxyx)

/-- **Unconditional Decidability of `InQLDAStamp μ` (`CP '22`):**
Membership of any finite monoid stamp in `QLDA` is decidable. -/
instance decidableInQLDAStamp {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) : Decidable (InQLDAStamp μ) :=
  decidable_of_iff _ (inQLDAStamp_iff_regularIsIdem μ).symm

/-- **Unconditional Decidability of `InQLDADFA M` (`CP '22`):**
Membership of any finite `FinDFA α Q` in `QLDA` is decidable. -/
instance decidableInQLDADFA {α : Type} {Q : Nat} [Fintype α] (M : FinDFA α Q) :
    Decidable (InQLDADFA M) :=
  decidableInQLDAStamp (dfaStamp M)

/-- Every `QLDA` stamp has an aperiodic stable semigroup `S(μ)` (`x^ω * x = x^ω` in `S(μ)`). -/
theorem inQLDAStamp_implies_stable_aperiodic {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hQ : InQLDAStamp μ) :
    IsAperiodicSemigroup (StableSemigroup μ) := by
  intro x
  let e : StableSemigroup μ := idemPow x
  have he : e * e = e := idemPow_idem x
  have hDA := hQ e he
  have hR := inDA_iff_regularIsIdem.mp hDA
  have h1 : e * (e * x) = e * x := by rw [← mul_assoc, he]
  have hxe : x * e = e * x := by
    dsimp only [e, idemPow]; rw [CPS06StampVarietiesAndWreathCore.mul_spow_self]; rfl
  have h2 : (e * x) * e = e * x := by rw [mul_assoc, hxe, ← mul_assoc, he]
  let z : LocalSubsemigroup (StableSemigroup μ) e := ⟨e * x, h1, h2⟩
  have hpos := CPS06StampVarietiesAndWreathCore.idemExp_pos (StableSemigroup μ)
  have hz_reg : ∃ y : LocalSubsemigroup (StableSemigroup μ) e, z * y * z = z := by
    by_cases hω : CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ) = 1
    · refine ⟨⟨e, he, he⟩, Subtype.ext ?_⟩
      change (e * x) * e * (e * x) = e * x
      have hex : e = x := by dsimp only [e, idemPow]; rw [hω]; rfl
      have hxx : x * x = x := by simpa [hex] using he
      rw [hex, hxx, hxx, hxx]
    · let k := CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ) - 2
      let y0 : StableSemigroup μ := e * spow x k * e
      have hy1 : e * y0 = y0 := by dsimp only [y0]; rw [← mul_assoc, ← mul_assoc, he]
      have hy2 : y0 * e = y0 := by dsimp only [y0]; rw [mul_assoc, he]
      refine ⟨⟨y0, hy1, hy2⟩, Subtype.ext ?_⟩
      change (e * x) * (e * spow x k * e) * (e * x) = e * x
      have hxk : x * spow x k = e := by
        rw [CPS06StampVarietiesAndWreathCore.mul_spow_self,
          show k + 1 = CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ) - 1 from by omega]
        rfl
      calc (e * x) * (e * spow x k * e) * (e * x)
          = e * ((x * e) * spow x k) * (e * (e * x)) := by simp [mul_assoc]
        _ = e * (e * (x * spow x k)) * (e * x) := by rw [hxe, mul_assoc e x, ← mul_assoc e e, he, h1]
        _ = e * (e * e) * (e * x) := by rw [hxk]
        _ = e * x := by rw [he, he, ← mul_assoc, he]
  have hz_id : (e * x) * (e * x) = e * x := congrArg Subtype.val (hR z hz_reg)
  have hz_pow : e * x = spow x (CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ)) := by
    dsimp only [e, idemPow]
    have hsucc : CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ) =
        (CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ) - 1) + 1 := by omega
    conv_rhs => rw [hsucc]
    rfl
  exact idemPow_unique ⟨CPS06StampVarietiesAndWreathCore.idemExp (StableSemigroup μ), hz_pow.symm⟩ hz_id

/-- The reachable syntactic submonoid `M(μ) = μ(α*) ⊆ M` of a stamp `μ : α* → M`. -/
def ReachableMonoid {α M : Type*} [Monoid M] (μ : MonoidStamp α M) : Type _ :=
  { m : M // ∃ w : List α, μ.eval w = m }

/-- Monoid instance on `ReachableMonoid μ`. -/
instance {α M : Type*} [Monoid M] (μ : MonoidStamp α M) : Monoid (ReachableMonoid μ) where
  one := ⟨1, ⟨[], rfl⟩⟩
  mul a b := ⟨a.1 * b.1, by
    obtain ⟨u, hu⟩ := a.2; obtain ⟨v, hv⟩ := b.2
    exact ⟨u ++ v, by rw [MonoidStamp.eval_append, hu, hv]⟩⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)

/-- DecidableEq instance on `ReachableMonoid μ`. -/
instance {α M : Type*} [Monoid M] [DecidableEq M] (μ : MonoidStamp α M) :
    DecidableEq (ReachableMonoid μ) :=
  inferInstanceAs (DecidableEq { m : M // ∃ w : List α, μ.eval w = m })

/- Classical `Fintype` instance on `ReachableMonoid μ` when `M` is finite. -/
noncomputable instance {α M : Type*} [Monoid M] [Fintype M] (μ : MonoidStamp α M) :
    Fintype (ReachableMonoid μ) :=
  letI := Classical.propDecidable
  Subtype.fintype (fun m => ∃ w : List α, μ.eval w = m)

/-- **Faulty Monoid-Idempotent Variant (`FaultyMonoidQLDA`):**
Quantifying over idempotents `e ∈ E(M(μ))` of the full reachable monoid (including `e = 1_M`)
rather than strictly over `E(S(μ))` collapses `QLDA` down to `M(μ) ∈ DA`, falsely rejecting
`D_1^{(2)}` and `R_1^{(3)}`. -/
def FaultyMonoidQLDA {α M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) : Prop :=
  InLDA (ReachableMonoid μ)

/-- **Collapse of the Faulty Monoid Variant (`faultyMonoidQLDA_iff_inDA_reachable`):**
`∀ e ∈ E(M(μ)), e · M(μ) · e ∈ DA` is logically equivalent to `M(μ) ∈ DA` because `1 ∈ E(M(μ))`. -/
theorem faultyMonoidQLDA_iff_inDA_reachable {α M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) :
    FaultyMonoidQLDA μ ↔ InDA (ReachableMonoid μ) := by
  constructor
  · intro hF
    have h1 : (1 : ReachableMonoid μ) * 1 = 1 := one_mul 1
    have hDA := hF 1 h1
    apply inDA_of_divides ?_ hDA
    exact ⟨{
      carrier := fun _ => True
      mul_mem := fun _ _ => trivial
      hom := fun a => a.1.1
      map_mul := fun _ _ => rfl
      surj := fun m => ⟨⟨⟨m, one_mul m, mul_one m⟩, trivial⟩, rfl⟩ }⟩
  · exact inDA_implies_inLDA

/-- `FaultyMonoidQLDA μ` is strictly stronger than `InQLDAStamp μ`: every stamp with `M(μ) ∈ DA`
automatically satisfies `InQLDAStamp μ`. -/
theorem faultyMonoidQLDA_implies_inQLDAStamp {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hF : FaultyMonoidQLDA μ) :
    InQLDAStamp μ := by
  have hDA : InDA (ReachableMonoid μ) := (faultyMonoidQLDA_iff_inDA_reachable μ).mp hF
  have hR := inDA_iff_regularIsIdem.mp hDA
  rw [inQLDAStamp_iff_regularIsIdem]
  intro e _ _ x hx _ _ y hy _ _ hxyx
  obtain ⟨wx, _, hwx⟩ := (mem_stableFinset_iff μ x).mp hx
  obtain ⟨wy, _, hwy⟩ := (mem_stableFinset_iff μ y).mp hy
  have hid := hR ⟨x, ⟨wx, hwx⟩⟩ ⟨⟨y, ⟨wy, hwy⟩⟩, Subtype.ext hxyx⟩
  exact congrArg Subtype.val hid

/-- **Neutral-Letter Collapse (`DA ∩ NL`, `hasNeutralLetter_qlda_iff_da`):**
Whenever `μ` has a neutral letter (`HasNeutralLetter μ`), `1 ∈ S(μ)` and `S(μ) = M(μ)`, so
`InQLDAStamp μ ↔ FaultyMonoidQLDA μ ↔ InDA (ReachableMonoid μ)`. -/
theorem hasNeutralLetter_qlda_iff_da {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hNL : HasNeutralLetter μ) :
    InQLDAStamp μ ↔ InDA (ReachableMonoid μ) := by
  constructor
  · intro hQ
    rw [inDA_iff_regularIsIdem]
    rintro ⟨x, ⟨wx, rfl⟩⟩ ⟨⟨y, ⟨wy, rfl⟩⟩, hxyx⟩
    apply Subtype.ext
    have h1 : (1 : M) ∈ stableFinset μ :=
      CPS06StampVarietiesAndWreathCore.hasNeutralLetter_one_mem_stableFinset hNL
    have hx : μ.eval wx ∈ stableFinset μ := hasNeutralLetter_eval_mem_stableFinset hNL wx
    have hy : μ.eval wy ∈ stableFinset μ := hasNeutralLetter_eval_mem_stableFinset hNL wy
    exact (inQLDAStamp_iff_regularIsIdem μ).mp hQ 1 h1 (one_mul 1) _ hx (one_mul _) (mul_one _)
      _ hy (one_mul _) (mul_one _) (congrArg Subtype.val hxyx)
  · intro hDA
    exact faultyMonoidQLDA_implies_inQLDAStamp ((faultyMonoidQLDA_iff_inDA_reachable μ).mpr hDA)

/-- **Surjective Neutral-Letter Collapse (`hasNeutralLetter_surj_qlda_iff_da`):**
For any surjective stamp `μ : α* → M` with a neutral letter, `InQLDAStamp μ ↔ InDA M`. -/
theorem hasNeutralLetter_surj_qlda_iff_da {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hsurj : μ.Surjective) (hNL : HasNeutralLetter μ) :
    InQLDAStamp μ ↔ InDA M := by
  have huniv := hasNeutralLetter_surj_eq_univ hsurj hNL
  rw [inQLDAStamp_iff_regularIsIdem, inDA_iff_regularIsIdem]
  constructor
  · intro hQ x ⟨y, hxyx⟩
    exact hQ 1 (by rw [huniv]; exact Finset.mem_univ 1) (one_mul 1)
      x (by rw [huniv]; exact Finset.mem_univ x) (one_mul x) (mul_one x)
      y (by rw [huniv]; exact Finset.mem_univ y) (one_mul y) (mul_one y) hxyx
  · intro hR _ _ _ x _ _ _ y _ _ _ hxyx
    exact hR x ⟨y, hxyx⟩

/-! ## Section 2: Certified Choice-Free Executable `QLDA` & Non-`DA` Checkers -/

/-- Deduplicated pointwise product of two lists in a monoid. -/
def cp22ListMul {M : Type*} [Mul M] [DecidableEq M] (A B : List M) : List M :=
  (A.flatMap fun a => B.map fun b => a * b).eraseDups

/-- Membership characterization of `cp22ListMul`. -/
theorem mem_cp22ListMul {M : Type*} [Mul M] [DecidableEq M] {A B : List M} {x : M} :
    x ∈ cp22ListMul A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp [cp22ListMul, List.mem_eraseDups, List.mem_flatMap, List.mem_map]

/-- Positive list power `cp22ListPow L k` computing deduplicated `L ^ (k + 1)`. -/
def cp22ListPow {M : Type*} [Mul M] [DecidableEq M] (L : List M) : Nat → List M
  | 0 => L.eraseDups
  | k + 1 => cp22ListMul (cp22ListPow L k) L

/-- Boolean set-equality test between two lists with `DecidableEq`. -/
def cp22SetEq {M : Type*} [DecidableEq M] (A B : List M) : Bool :=
  A.all (fun x => decide (x ∈ B)) && B.all (fun x => decide (x ∈ A))

/-- Exact specification of `cp22SetEq`. -/
theorem cp22SetEq_iff {M : Type*} [DecidableEq M] (A B : List M) :
    cp22SetEq A B = true ↔ ∀ x : M, x ∈ A ↔ x ∈ B := by
  simp only [cp22SetEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩

/-- Executable `LDA` regular-is-idempotent check on a list carrier `S : List M`. -/
def cp22CheckLocalDA {M : Type*} [Mul M] [DecidableEq M] (S : List M) : Bool :=
  S.all fun e =>
    !(decide (e * e = e)) ||
    S.all fun x =>
      !(decide (e * x = x ∧ x * e = x)) ||
      S.all fun y =>
        !(decide ((e * y = y ∧ y * e = y) ∧ x * y * x = x)) ||
        decide (x * x = x)

/-- Exact specification of `cp22CheckLocalDA`. -/
theorem cp22CheckLocalDA_iff {M : Type*} [Mul M] [DecidableEq M] (S : List M) :
    cp22CheckLocalDA S = true ↔
      ∀ e ∈ S, e * e = e →
      ∀ x ∈ S, e * x = x → x * e = x →
      ∀ y ∈ S, e * y = y → y * e = y →
        x * y * x = x → x * x = x := by
  simp only [cp22CheckLocalDA, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h e he hed x hx hex hxe y hy hey hye hxyx
    rcases h e he with hne | hx'
    · exact absurd hed hne
    · rcases hx' x hx with hnx | hy'
      · exact absurd ⟨hex, hxe⟩ hnx
      · rcases hy' y hy with hny | hxx
        · exact absurd ⟨⟨hey, hye⟩, hxyx⟩ hny
        · exact hxx
  · intro h e he
    by_cases hed : e * e = e
    · right; intro x hx
      by_cases hxe : e * x = x ∧ x * e = x
      · right; intro y hy
        by_cases hye : (e * y = y ∧ y * e = y) ∧ x * y * x = x
        · right; exact h e he hed x hx hxe.1 hxe.2 y hy hye.1.1 hye.1.2 hye.2
        · left; exact hye
      · left; exact hxe
    · left; exact hed

/-- **Self-Certifying Executable `QLDA` Checker (`checkQLDACert`):**
Given alphabet enumeration `alpha`, a `FinDFA α Q`, and candidate stability exponent `s ≥ 1`,
computes `L_s = (μ(α¹))^s`, certifies `L_s · L_s = L_s`, and if certified returns
`some (cp22CheckLocalDA L_s)`; returns `none` if `s = 0` or `L_s` has not stabilized. -/
def checkQLDACert {α : Type} {Q : Nat} (alpha : List α) (M : FinDFA α Q) (s : Nat) : Option Bool :=
  if s = 0 then none
  else
    let L1 := (alpha.map (dfaStamp M).gen).eraseDups
    let Ls := cp22ListPow L1 (s - 1)
    if cp22SetEq (cp22ListMul Ls Ls) Ls then some (cp22CheckLocalDA Ls) else none

private theorem cp22_mem_listPow_iff {α : Type} {Q : Nat} [Fintype α]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (M : FinDFA α Q) :
    ∀ (k : Nat) (m : TransMonoid Q),
      m ∈ cp22ListPow ((alpha.map (dfaStamp M).gen).eraseDups) k ↔
        m ∈ (spow (stampGenFinset (dfaStamp M)) k).carrier
  | 0, m => by
      simp only [cp22ListPow, List.mem_eraseDups, List.mem_map, spow, stampGenFinset,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, halpha a, h⟩⟩
  | k + 1, m => by
      change m ∈ cp22ListMul (cp22ListPow _ k) _ ↔
        m ∈ finsetMul (spow (stampGenFinset (dfaStamp M)) k).carrier (stampGenFinset (dfaStamp M)).carrier
      rw [mem_cp22ListMul, mem_finsetMul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [List.mem_eraseDups, List.mem_map] at hb
        obtain ⟨c, _, rfl⟩ := hb
        exact ⟨a, (cp22_mem_listPow_iff alpha halpha M k a).mp ha, (dfaStamp M).gen c,
          Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
        refine ⟨a, (cp22_mem_listPow_iff alpha halpha M k a).mpr ha, (dfaStamp M).gen c, ?_, rfl⟩
        rw [List.mem_eraseDups, List.mem_map]; exact ⟨c, halpha c, rfl⟩

/-- **Soundness & Completeness of `checkQLDACert` (`checkQLDACert_some_iff`):**
Whenever `alpha` enumerates `α` and `checkQLDACert alpha M s = some b`, `b = true` holds if and
only if `InQLDADFA M` (`∀ e ∈ E(S(μ)), e · S(μ) · e ∈ DA`). -/
theorem checkQLDACert_some_iff {α : Type} {Q : Nat} [Fintype α]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha) (M : FinDFA α Q) (s : Nat) (b : Bool)
    (hcert : checkQLDACert alpha M s = some b) :
    b = true ↔ InQLDADFA M := by
  dsimp only [checkQLDACert] at hcert
  by_cases hs0 : s = 0
  · simp [hs0] at hcert
  · simp only [hs0, ↓reduceIte] at hcert
    let L1 := (alpha.map (dfaStamp M).gen).eraseDups
    let Ls := cp22ListPow L1 (s - 1)
    change (if cp22SetEq (cp22ListMul Ls Ls) Ls then some (cp22CheckLocalDA Ls) else none) = some b at hcert
    cases hst : cp22SetEq (cp22ListMul Ls Ls) Ls with
    | false => simp [hst] at hcert
    | true =>
        simp only [hst, ↓reduceIte, Option.some.injEq] at hcert
        have hid_set := (cp22SetEq_iff _ _).mp hst
        have hpow_idem : spow (stampGenFinset (dfaStamp M)) (s - 1) *
            spow (stampGenFinset (dfaStamp M)) (s - 1) =
            spow (stampGenFinset (dfaStamp M)) (s - 1) := by
          apply congrArg FinsetProd.mk; apply Finset.ext; intro m
          rw [mem_finsetMul, ← cp22_mem_listPow_iff alpha halpha M (s - 1) m, ← hid_set m, mem_cp22ListMul]
          constructor
          · rintro ⟨u, hu, v, hv, rfl⟩
            exact ⟨u, (cp22_mem_listPow_iff alpha halpha M (s - 1) u).mpr hu,
              v, (cp22_mem_listPow_iff alpha halpha M (s - 1) v).mpr hv, rfl⟩
          · rintro ⟨u, hu, v, hv, rfl⟩
            exact ⟨u, (cp22_mem_listPow_iff alpha halpha M (s - 1) u).mp hu,
              v, (cp22_mem_listPow_iff alpha halpha M (s - 1) v).mp hv, rfl⟩
        have hS_eq : ∀ m, m ∈ Ls ↔ m ∈ stableFinset (dfaStamp M) := fun m => by
          rw [cp22_mem_listPow_iff alpha halpha M (s - 1) m,
            ← stableFinset_unique (dfaStamp M) (by omega) hpow_idem]
        rw [← hcert, cp22CheckLocalDA_iff, InQLDADFA, inQLDAStamp_iff_regularIsIdem]
        constructor
        · intro h e he hed x hx hex hxe y hy hey hye hxyx
          exact h e ((hS_eq e).mpr he) hed x ((hS_eq x).mpr hx) hex hxe y ((hS_eq y).mpr hy) hey hye hxyx
        · intro h e he hed x hx hex hxe y hy hey hye hxyx
          exact h e ((hS_eq e).mp he) hed x ((hS_eq x).mp hx) hex hxe y ((hS_eq y).mp hy) hey hye hxyx

/-- Bounded-depth breadth-first exploration of elements of `ReachableMonoid (dfaStamp M)`. -/
def dfaReachIter {α : Type} {Q : Nat} (alpha : List α) (M : FinDFA α Q) :
    Nat → List (TransMonoid Q)
  | 0 => [1]
  | steps + 1 =>
      let prev := dfaReachIter alpha M steps
      let L1 := (alpha.map (dfaStamp M).gen).eraseDups
      (prev ++ cp22ListMul prev L1).eraseDups

/-- Every element emitted by `dfaReachIter` is genuinely reachable by a finite word. -/
theorem mem_dfaReachIter_reachable {α : Type} {Q : Nat} (alpha : List α) (M : FinDFA α Q) :
    ∀ (steps : Nat) (m : TransMonoid Q),
      m ∈ dfaReachIter alpha M steps → ∃ w : List α, (dfaStamp M).eval w = m
  | 0, m, hm => by
      simp only [dfaReachIter, List.mem_singleton] at hm; exact ⟨[], hm.symm⟩
  | steps + 1, m, hm => by
      simp only [dfaReachIter, List.mem_eraseDups, List.mem_append] at hm
      rcases hm with hprev | hmul
      · exact mem_dfaReachIter_reachable alpha M steps m hprev
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_cp22ListMul.mp hmul
        obtain ⟨wu, rfl⟩ := mem_dfaReachIter_reachable alpha M steps u hu
        rw [List.mem_eraseDups, List.mem_map] at hv
        obtain ⟨a, _, rfl⟩ := hv
        exact ⟨wu ++ [a], by rw [MonoidStamp.eval_append, MonoidStamp.eval_singleton]⟩

/-- Executable search for a reachable regular non-idempotent counterexample `x * y * x = x ∧ x * x ≠ x`,
refuting `FaultyMonoidQLDA (dfaStamp M)`. -/
def checkReachNonDA {α : Type} {Q : Nat} (alpha : List α) (M : FinDFA α Q) (steps : Nat) : Bool :=
  let R := dfaReachIter alpha M steps
  R.any fun x => R.any fun y => decide (x * y * x = x ∧ x * x ≠ x)

/-- Soundness of `checkReachNonDA`: finding a reachable witness refutes `FaultyMonoidQLDA`. -/
theorem checkReachNonDA_sound {α : Type} {Q : Nat} (alpha : List α) (M : FinDFA α Q) (steps : Nat)
    (h : checkReachNonDA alpha M steps = true) :
    ¬ FaultyMonoidQLDA (dfaStamp M) := by
  dsimp only [checkReachNonDA] at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hy⟩ := h
  rw [List.any_eq_true] at hy
  obtain ⟨y, hy, hcond⟩ := hy
  obtain ⟨hxyx, hxx⟩ := of_decide_eq_true hcond
  obtain ⟨wx, rfl⟩ := mem_dfaReachIter_reachable alpha M steps x hx
  obtain ⟨wy, rfl⟩ := mem_dfaReachIter_reachable alpha M steps y hy
  intro hF
  have hR := inDA_iff_regularIsIdem.mp ((faultyMonoidQLDA_iff_inDA_reachable (dfaStamp M)).mp hF)
  have hid := hR ⟨(dfaStamp M).eval wx, ⟨wx, rfl⟩⟩ ⟨⟨(dfaStamp M).eval wy, ⟨wy, rfl⟩⟩, Subtype.ext hxyx⟩
  exact hxx (congrArg Subtype.val hid)

/-! ## Section 3: Benchmark DFAs, 5 Choice-Free `decide` Witnesses, & `kB2Word ∈ InPureAC0` -/

/-- Minimal 4-state DFA for `D_1^{(2)} = ε ∪ a(ab + ba)*b` (`0,1,2` = height, `3` = sink). -/
def dfa_d1_2 : FinDFA Bool 4 where
  step q b :=
    match q.val, b with
    | 0, false => 1 | 1, false => 2 | _, false => 3
    | 1, true => 0  | 2, true => 1  | _, true => 3
  start := 0
  accept q := decide (q = 0)

/-- Minimal 5-state DFA for `R_1^{(3)}` (`false ↦ +1`, `true ↦ -2` inside `{0,1,2,3}`, `4` = sink). -/
def dfa_r1_3 : FinDFA Bool 5 where
  step q b :=
    match q.val, b with
    | 0, false => 1 | 1, false => 2 | 2, false => 3 | _, false => 4
    | 2, true => 0  | 3, true => 1  | _, true => 4
  start := 0
  accept q := decide (q = 0)

/-- Minimal 5-state DFA for `D_1^{(3)}` (`false ↦ +1`, `true ↦ -1` inside `{0,1,2,3}`, `4` = sink). -/
def dfa_d1_3 : FinDFA Bool 5 where
  step q b :=
    match q.val, b with
    | 0, false => 1 | 1, false => 2 | 2, false => 3 | _, false => 4
    | 1, true => 0  | 2, true => 1  | 3, true => 2  | _, true => 4
  start := 0
  accept q := decide (q = 0)

/-- Minimal 3-state DFA for the neutral-letter Brandt language `K = (c* a c* b c*)*` over
`Fin 3` (`0 = c` neutral, `1 = a`, `2 = b`; states `0 = even`, `1 = odd`, `2 = sink`). -/
def dfa_kB2 : FinDFA (Fin 3) 3 where
  step q a :=
    match q.val, a.val with
    | _, 0 => q
    | 0, 1 => 1 | _, 1 => 2
    | 1, 2 => 0 | _, 2 => 2
    | _, _ => 2
  start := 0
  accept q := decide (q = 0)

/-- Minimal 2-state DFA for `PARITY` over `Bool` (`false` neutral, `true` flips parity). -/
def dfa_parity : FinDFA Bool 2 where
  step q b := if b then ⟨1 - q.val, by omega⟩ else q
  start := 0
  accept q := decide (q = 1)

private theorem cp22_d1_2_run_from1 : ∀ (w : Word),
    (w.length % 2 = 1 →
      (dfa_d1_2.runFrom 1 w == 0) =
        (w.getD (w.length - 1) false &&
          (List.range ((w.length - 1) / 2)).all fun j =>
            w.getD (2 * j) false != w.getD (2 * j + 1) false)) ∧
    (w.length % 2 = 0 → dfa_d1_2.runFrom 1 w ≠ 0)
  | [] => ⟨fun h => by simp at h, fun _ => by decide⟩
  | [b] => ⟨fun _ => by cases b <;> rfl, fun h => by simp at h⟩
  | b₁ :: b₂ :: rest => by
      have ih := cp22_d1_2_run_from1 rest
      have hstep : dfa_d1_2.runFrom 1 (b₁ :: b₂ :: rest) =
          if b₁ != b₂ then dfa_d1_2.runFrom 1 rest else dfa_d1_2.runFrom 3 rest := by
        cases b₁ <;> cases b₂ <;> rfl
      have hsink : ∀ u : Word, dfa_d1_2.runFrom 3 u = 3 := fun u => by
        induction u with | nil => rfl | cons b u ihu => cases b <;> exact ihu
      constructor
      · intro hodd
        have hrodd : rest.length % 2 = 1 := by simp at hodd; omega
        rw [hstep]
        have hlen_sub : ((b₁ :: b₂ :: rest).length - 1) / 2 = (rest.length - 1) / 2 + 1 := by
          simp; omega
        have hlast : (b₁ :: b₂ :: rest).getD ((b₁ :: b₂ :: rest).length - 1) false =
            rest.getD (rest.length - 1) false := by
          have hrpos : 1 ≤ rest.length := by omega
          simp only [List.length_cons, show rest.length + 1 + 1 - 1 = (rest.length - 1) + 2 from by omega]
          rfl
        have hrange_all :
            (List.range ((rest.length - 1) / 2 + 1)).all (fun j =>
              (b₁ :: b₂ :: rest).getD (2 * j) false != (b₁ :: b₂ :: rest).getD (2 * j + 1) false) =
            ((b₁ != b₂) && (List.range ((rest.length - 1) / 2)).all (fun j =>
              rest.getD (2 * j) false != rest.getD (2 * j + 1) false)) := by
          rw [List.range_succ_eq_map, List.all_cons, List.all_map]
          rfl
        rw [hlen_sub, hlast, hrange_all]
        cases hne : (b₁ != b₂)
        · simp only [Bool.false_eq_true, ↓reduceIte, hsink, Bool.false_and, Bool.and_false]; rfl
        · simp only [↓reduceIte, Bool.true_and]; exact ih.1 hrodd
      · intro hev
        have hrev : rest.length % 2 = 0 := by simp at hev; omega
        rw [hstep]
        cases hne : (b₁ != b₂)
        · simp only [Bool.false_eq_true, ↓reduceIte, hsink]; decide
        · simp only [↓reduceIte]; exact ih.2 hrev

/-- Exact semantic agreement between `dfa_d1_2` and `KPT05WireLinearAC0LowerBoundCore.d1_2_word`. -/
theorem dfa_d1_2_eval_eq (w : Word) : dfa_d1_2.eval w = d1_2_word w := by
  cases w with
  | nil => rfl
  | cons b₀ rest =>
      have hsink : ∀ u : Word, dfa_d1_2.runFrom 3 u = 3 := fun u => by
        induction u with | nil => rfl | cons b u ihu => cases b <;> exact ihu
      cases b₀ with
      | true =>
          change decide (dfa_d1_2.runFrom 3 rest = 0) = d1_2_word (true :: rest)
          rw [hsink]; dsimp only [d1_2_word]
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.getD_cons_zero, Bool.not_true, Bool.false_and]
          split_ifs <;> rfl
      | false =>
          change decide (dfa_d1_2.runFrom 1 rest = 0) = d1_2_word (false :: rest)
          dsimp only [d1_2_word]
          by_cases hodd : (false :: rest).length % 2 = 1
          · have hrev : rest.length % 2 = 0 := by simp at hodd; omega
            have hne := (cp22_d1_2_run_from1 rest).2 hrev
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show (rest.length + 1) % 2 = 1 from by omega]
            exact decide_eq_false hne
          · have hrodd : rest.length % 2 = 1 := by simp at hodd; omega
            have h1 := (cp22_d1_2_run_from1 rest).1 hrodd
            have hlast : (false :: rest).getD rest.length false = rest.getD (rest.length - 1) false := by
              cases rest with | nil => simp at hrodd | cons c cs => rfl
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              show ¬((rest.length + 1) % 2 = 1) from by omega, List.getD_cons_zero, Bool.not_false,
              Bool.true_and, Nat.add_sub_cancel]
            rw [hlast, show (rest.length + 1 - 2) / 2 = (rest.length - 1) / 2 from by omega]
            have hdec : decide (dfa_d1_2.runFrom 1 rest = 0) = (dfa_d1_2.runFrom 1 rest == 0) := rfl
            rw [hdec, h1]; rfl

private def cp22_opt4ToFin5 : Option (Fin 4) → Fin 5
  | some q => ⟨q.val, by omega⟩
  | none => 4

/-- Exact semantic agreement between `dfa_r1_3` and `KPT05WireLinearAC0LowerBoundCore.r1_3_word`. -/
theorem dfa_r1_3_eval_eq (w : Word) : dfa_r1_3.eval w = r1_3_word w := by
  let stepOpt : Option (Fin 4) → Bool → Option (Fin 4)
    | none, _ => none
    | some 0, false => some 1 | some 1, false => some 2 | some 2, false => some 3 | some 3, false => none
    | some 0, true => none | some 1, true => none | some 2, true => some 0 | some 3, true => some 1
  have hsim : ∀ (u : Word) (st : Option (Fin 4)),
      dfa_r1_3.runFrom (cp22_opt4ToFin5 st) u = cp22_opt4ToFin5 (u.foldl stepOpt st) := fun u => by
    induction u with
    | nil => intro _; rfl
    | cons b u ih =>
        intro st
        have hstep : dfa_r1_3.step (cp22_opt4ToFin5 st) b = cp22_opt4ToFin5 (stepOpt st b) := by
          cases st with
          | none => cases b <;> rfl
          | some q => fin_cases q <;> cases b <;> rfl
        change dfa_r1_3.runFrom (dfa_r1_3.step (cp22_opt4ToFin5 st) b) u = _
        rw [hstep]; exact ih (stepOpt st b)
  change dfa_r1_3.accept (dfa_r1_3.runFrom (cp22_opt4ToFin5 (some 0)) w) = (w.foldl stepOpt (some 0) == some 0)
  rw [hsim w (some 0)]
  cases h : w.foldl stepOpt (some 0) with
  | none => rfl
  | some q => fin_cases q <;> rfl

/-- Exact semantic agreement between `dfa_d1_3` and `KPT05WireLinearAC0LowerBoundCore.d1_3_word`. -/
theorem dfa_d1_3_eval_eq (w : Word) : dfa_d1_3.eval w = d1_3_word w := by
  let stepOpt : Option (Fin 4) → Bool → Option (Fin 4)
    | none, _ => none
    | some 0, false => some 1 | some 1, false => some 2 | some 2, false => some 3 | some 3, false => none
    | some 0, true => none | some 1, true => some 0 | some 2, true => some 1 | some 3, true => some 2
  have hsim : ∀ (u : Word) (st : Option (Fin 4)),
      dfa_d1_3.runFrom (cp22_opt4ToFin5 st) u = cp22_opt4ToFin5 (u.foldl stepOpt st) := fun u => by
    induction u with
    | nil => intro _; rfl
    | cons b u ih =>
        intro st
        have hstep : dfa_d1_3.step (cp22_opt4ToFin5 st) b = cp22_opt4ToFin5 (stepOpt st b) := by
          cases st with
          | none => cases b <;> rfl
          | some q => fin_cases q <;> cases b <;> rfl
        change dfa_d1_3.runFrom (dfa_d1_3.step (cp22_opt4ToFin5 st) b) u = _
        rw [hstep]; exact ih (stepOpt st b)
  change dfa_d1_3.accept (dfa_d1_3.runFrom (cp22_opt4ToFin5 (some 0)) w) = (w.foldl stepOpt (some 0) == some 0)
  rw [hsim w (some 0)]
  cases h : w.foldl stepOpt (some 0) with
  | none => rfl
  | some q => fin_cases q <;> rfl

/-- Exact semantic agreement between `dfa_parity` and `AC0ParityLowerBound.parityWord`. -/
theorem dfa_parity_eval_eq (w : Word) : dfa_parity.eval w = parityWord w := by
  have hsim : ∀ (u : Word) (acc : Bool),
      dfa_parity.accept (dfa_parity.runFrom (if acc then 1 else 0) u) = u.foldl xor acc := fun u => by
    induction u with
    | nil => intro acc; cases acc <;> rfl
    | cons b u ih =>
        intro acc
        have hstep : dfa_parity.step (if acc then 1 else 0) b = if xor acc b then 1 else 0 := by
          cases acc <;> cases b <;> rfl
        change dfa_parity.accept (dfa_parity.runFrom (dfa_parity.step (if acc then 1 else 0) b) u) = _
        rw [hstep]; exact ih (xor acc b)
  change dfa_parity.accept (dfa_parity.runFrom (if false then 1 else 0) w) = w.foldl xor false
  exact hsim w false

/-- `dfa_kB2` possesses the neutral letter `0 : Fin 3` (`c`), placing `K` in `NL`. -/
theorem dfa_kB2_hasNeutralLetter : HasNeutralLetter (dfaStamp dfa_kB2) :=
  ⟨0, TransMonoid.ext (funext fun q => by fin_cases q <;> rfl)⟩

/-- `dfa_parity` possesses the neutral letter `false`, placing `PARITY` in `NL`. -/
theorem dfa_parity_hasNeutralLetter : HasNeutralLetter (dfaStamp dfa_parity) :=
  ⟨false, TransMonoid.ext (funext fun q => by fin_cases q <;> rfl)⟩

/-- **Choice-Free `decide` Witness 1 (`D_1^{(2)} ∈ QLDA` vs. Faulty Monoid Variant):**
Kernel-verifies both `checkQLDACert [false, true] dfa_d1_2 4 = some true` (`D_1^{(2)} ∈ QLDA`)
and `checkReachNonDA [false, true] dfa_d1_2 2 = true` (`D_1^{(2)}` fails the faulty monoid-idempotent
variant `∀ e ∈ E(M), e · M · e ∈ DA`). -/
theorem witness_d1_2_qlda_vs_faultyMonoid :
    checkQLDACert [false, true] dfa_d1_2 4 = some true ∧
    checkReachNonDA [false, true] dfa_d1_2 2 = true := by
  decide

/-- **Choice-Free `decide` Witness 2 (`R_1^{(3)} ∈ QLDA` vs. Faulty Monoid Variant):**
Kernel-verifies the period-3 stable-semigroup witness `R_1^{(3)} ∈ QLDA` while refuting the faulty
monoid-idempotent variant. -/
theorem witness_r1_3_qlda_vs_faultyMonoid :
    checkQLDACert [false, true] dfa_r1_3 6 = some true ∧
    checkReachNonDA [false, true] dfa_r1_3 2 = true := by
  decide

/-- **Choice-Free `decide` Witness 3 (`D_1^{(3)} ∉ QLDA`):**
Kernel-verifies that height-3 Dyck-1 `D_1^{(3)}` fails `QLDA` (`S(μ)` contains an idempotent
whose local subsemigroup embeds `B₂`). -/
theorem witness_d1_3_not_qlda :
    checkQLDACert [false, true] dfa_d1_3 6 = some false := by
  decide

/-- **Choice-Free `decide` Witness 4 (`K ∉ QLDA`):**
Kernel-verifies that the neutral-letter Brandt language `K = (c* a c* b c*)*` fails `QLDA`. -/
theorem witness_kB2_not_qlda :
    checkQLDACert [0, 1, 2] dfa_kB2 2 = some false := by
  decide

/-- **Choice-Free `decide` Witness 5 (`PARITY ∉ QLDA`):**
Kernel-verifies that `PARITY` fails `QLDA`. -/
theorem witness_parity_not_qlda :
    checkQLDACert [false, true] dfa_parity 1 = some false := by
  decide

/-- Lifted algebraic separation for `D_1^{(2)}`: `InQLDADFA dfa_d1_2 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_d1_2)`. -/
theorem d1_2_in_qlda_and_not_faultyMonoid :
    InQLDADFA dfa_d1_2 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_d1_2) :=
  ⟨(checkQLDACert_some_iff [false, true] (fun b => by cases b <;> simp) dfa_d1_2 4 true
      witness_d1_2_qlda_vs_faultyMonoid.1).mp rfl,
   checkReachNonDA_sound [false, true] dfa_d1_2 2 witness_d1_2_qlda_vs_faultyMonoid.2⟩

/-- Lifted algebraic separation for `R_1^{(3)}`: `InQLDADFA dfa_r1_3 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_r1_3)`. -/
theorem r1_3_in_qlda_and_not_faultyMonoid :
    InQLDADFA dfa_r1_3 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_r1_3) :=
  ⟨(checkQLDACert_some_iff [false, true] (fun b => by cases b <;> simp) dfa_r1_3 6 true
      witness_r1_3_qlda_vs_faultyMonoid.1).mp rfl,
   checkReachNonDA_sound [false, true] dfa_r1_3 2 witness_r1_3_qlda_vs_faultyMonoid.2⟩

/-- Lifted algebraic refutation: `D_1^{(3)} ∉ QLDA`. -/
theorem d1_3_not_in_qlda : ¬ InQLDADFA dfa_d1_3 := fun h => by
  have hf := (checkQLDACert_some_iff [false, true] (fun b => by cases b <;> simp) dfa_d1_3 6 false
    witness_d1_3_not_qlda).mpr h
  cases hf

/-- Lifted algebraic refutation: `K ∉ QLDA`. -/
theorem kB2_not_in_qlda : ¬ InQLDADFA dfa_kB2 := fun h => by
  have hf := (checkQLDACert_some_iff [0, 1, 2] (fun a => by fin_cases a <;> simp) dfa_kB2 2 false
    witness_kB2_not_qlda).mpr h
  cases hf

/-- Lifted algebraic refutation: `PARITY ∉ QLDA`. -/
theorem parity_not_in_qlda : ¬ InQLDADFA dfa_parity := fun h => by
  have hf := (checkQLDACert_some_iff [false, true] (fun b => by cases b <;> simp) dfa_parity 1 false
    witness_parity_not_qlda).mpr h
  cases hf

/-- Explicit 2-instruction block gadget over the aperiodic monoid `WreathProd U2Elem BrandtB2Monoid`
decoding bits `(2*j, 2*j + 1)` into `none` (`00`), `some .e12` (`01`), `some .e21` (`10`), or
`some .zero` (`11`). -/
def kB2PairInstrs (n j : Nat) (h0 : 2 * j < n) (h1 : 2 * j + 1 < n) :
    List (MonoidInstr (WreathProd U2Elem BrandtB2Monoid) n) :=
  [ { varIdx? := some ⟨2 * j, h0⟩
      onFalse := ⟨U2Elem.a, fun _ => none⟩
      onTrue  := ⟨U2Elem.b, fun _ => none⟩ },
    { varIdx? := some ⟨2 * j + 1, h1⟩
      onFalse := ⟨U2Elem.id, fun t => match t with | .a => none | .b => some .e21 | .id => none⟩
      onTrue  := ⟨U2Elem.id, fun t => match t with | .a => some .e12 | .b => some .zero | .id => none⟩ } ]

/-- Non-uniform length-`≤ n + 1` branching program over `WreathProd U2Elem BrandtB2Monoid`
computing `kB2Word` on length-`n` inputs. -/
def kB2MonoidProgram (n : Nat) : MonoidProgram (WreathProd U2Elem BrandtB2Monoid) n :=
  if hodd : n % 2 = 1 then
    { instrs := [{ varIdx? := none, onFalse := ⟨U2Elem.id, fun _ => some .zero⟩,
                   onTrue := ⟨U2Elem.id, fun _ => some .zero⟩ }]
      accept := fun _ => false }
  else
    { instrs := ((List.range (n / 2)).attach.map fun ⟨j, hj⟩ =>
        kB2PairInstrs n j (by have := List.mem_range.mp hj; omega) (by have := List.mem_range.mp hj; omega)).flatten
      accept := fun p => match p.base U2Elem.id with | none | some .e11 => true | _ => false }

private def cp22_b2State : BrandtB2Monoid → Option Bool
  | none => some false
  | some .e11 => some false
  | some .e12 => some true
  | _ => none

private def cp22_pairElem : Bool → Bool → BrandtB2Monoid
  | false, false => none
  | false, true  => some .e12
  | true, false  => some .e21
  | true, true   => some .zero

private theorem cp22_b2State_mul (m : BrandtB2Monoid) (b₀ b₁ : Bool) :
    cp22_b2State (m * cp22_pairElem b₀ b₁) =
      match cp22_b2State m with
      | none => none
      | some st => match (b₀, b₁), st with
          | (false, false), _ => some st
          | (false, true), false => some true
          | (true, false), true => some false
          | _, _ => none := by
  cases m with
  | none => cases b₀ <;> cases b₁ <;> rfl
  | some e => cases e <;> cases b₀ <;> cases b₁ <;> rfl

private theorem cp22_kB2Word_go_eq (m : BrandtB2Monoid) :
    ∀ (u : Word),
      (u.length % 2 = 0 →
        kB2Word.go (cp22_b2State m) u =
          match m * (List.range (u.length / 2)).foldl (fun acc j =>
              acc * cp22_pairElem (lookup u (2 * j)) (lookup u (2 * j + 1))) 1 with
          | none | some .e11 => true
          | _ => false)
  | [] => fun _ => by cases m with | none => rfl | some e => cases e <;> rfl
  | [_] => fun h => by simp at h
  | b₀ :: b₁ :: rest => fun hev => by
      have hrev : rest.length % 2 = 0 := by simp at hev; omega
      have hfold_shift : ∀ (k : Nat) (init : BrandtB2Monoid),
          (List.range (k + 1)).foldl (fun acc j =>
              acc * cp22_pairElem (lookup (b₀ :: b₁ :: rest) (2 * j)) (lookup (b₀ :: b₁ :: rest) (2 * j + 1))) init =
          (List.range k).foldl (fun acc j =>
              acc * cp22_pairElem (lookup rest (2 * j)) (lookup rest (2 * j + 1))) (init * cp22_pairElem b₀ b₁) := by
        intro k init
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have h0 : lookup (b₀ :: b₁ :: rest) 0 = b₀ := rfl
        have h1 : lookup (b₀ :: b₁ :: rest) 1 = b₁ := rfl
        rw [Nat.mul_zero, h0, h1]; rfl
      have hfold_mul : ∀ (xs : List Nat) (a b : BrandtB2Monoid) (f : Nat → BrandtB2Monoid),
          xs.foldl (fun acc j => acc * f j) (a * b) = a * xs.foldl (fun acc j => acc * f j) b := by
        intro xs; induction xs with
        | nil => intro _ _ _; rfl
        | cons j xs ih => intro a b f; simp only [List.foldl_cons, mul_assoc]; exact ih a (b * f j) f
      have hstep_go : kB2Word.go (cp22_b2State m) (b₀ :: b₁ :: rest) =
          kB2Word.go (cp22_b2State (m * cp22_pairElem b₀ b₁)) rest := by
        rw [cp22_b2State_mul]
        cases hst : cp22_b2State m with
        | none => simp [kB2Word.go]
        | some st => cases b₀ <;> cases b₁ <;> cases st <;> rfl
      rw [hstep_go, cp22_kB2Word_go_eq (m * cp22_pairElem b₀ b₁) rest hrev]
      have hlen : (b₀ :: b₁ :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
      rw [hlen, hfold_shift, one_mul]
      have hmul1 : (List.range (rest.length / 2)).foldl (fun acc j =>
            acc * cp22_pairElem (lookup rest (2 * j)) (lookup rest (2 * j + 1))) (cp22_pairElem b₀ b₁) =
          cp22_pairElem b₀ b₁ * (List.range (rest.length / 2)).foldl (fun acc j =>
            acc * cp22_pairElem (lookup rest (2 * j)) (lookup rest (2 * j + 1))) 1 := by
        simpa [mul_one] using hfold_mul (List.range (rest.length / 2)) (cp22_pairElem b₀ b₁) 1
          (fun j => cp22_pairElem (lookup rest (2 * j)) (lookup rest (2 * j + 1)))
      rw [hmul1, ← mul_assoc]

private theorem cp22_kB2Word_go_odd : ∀ (st : Option Bool) (u : Word),
    u.length % 2 = 1 → kB2Word.go st u = false
  | _, [], h => by simp at h
  | none, [_], _ => rfl
  | some _, [_], _ => rfl
  | none, _ :: _ :: _, _ => rfl
  | some st, b₀ :: b₁ :: rest, h => cp22_kB2Word_go_odd _ rest (by simp at h; omega)

/-- `kB2Word` is computed by linear-length programs over the aperiodic monoid
`WreathProd U2Elem BrandtB2Monoid`. -/
theorem kB2Word_polyMonoidComputes :
    PolyMonoidComputes (WreathProd U2Elem BrandtB2Monoid) kB2Word := by
  refine ⟨1, 1, kB2MonoidProgram, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [kB2MonoidProgram]
    split_ifs with hodd
    · simp
    · have hlen : (((List.range (n / 2)).attach.map fun ⟨j, hj⟩ =>
          kB2PairInstrs n j (by have := List.mem_range.mp hj; omega)
            (by have := List.mem_range.mp hj; omega)).flatten).length = 2 * (n / 2) := by
        rw [List.length_flatten, List.map_map]
        have hconst : (List.range (n / 2)).attach.map
            (List.length ∘ fun ⟨j, hj⟩ => kB2PairInstrs n j (by have := List.mem_range.mp hj; omega)
              (by have := List.mem_range.mp hj; omega)) = List.replicate (n / 2) 2 := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2; simp [kB2PairInstrs]
        rw [hconst, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      rw [hlen]; simp only [Nat.one_mul, Nat.pow_one]; omega
  · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    dsimp only [MonoidProgram.eval, MonoidProgram.evalProd, kB2MonoidProgram]
    split_ifs with hodd
    · exact (cp22_kB2Word_go_odd (some false) x (hxlen ▸ hodd)).symm
    · have hev : x.length % 2 = 0 := by omega
      let evalI : MonoidInstr (WreathProd U2Elem BrandtB2Monoid) n → WreathProd U2Elem BrandtB2Monoid :=
        fun ins => ins.eval x
      have hpair_eval : ∀ (j : Nat) (h0 : 2 * j < n) (h1 : 2 * j + 1 < n) (q : U2Elem),
          ((kB2PairInstrs n j h0 h1).map evalI).prod.base q =
            cp22_pairElem (lookup x (2 * j)) (lookup x (2 * j + 1)) := fun j h0 h1 q => by
        dsimp only [kB2PairInstrs, evalI, MonoidInstr.eval]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        cases lookup x (2 * j) <;> cases lookup x (2 * j + 1) <;> cases q <;> rfl
      have hprod_base : ∀ (js : List { j : Nat // j ∈ List.range (n / 2) }) (q : U2Elem),
          (((js.map fun ⟨j, hj⟩ => kB2PairInstrs n j (by have := List.mem_range.mp hj; omega)
              (by have := List.mem_range.mp hj; omega)).flatten).map evalI).prod.base q =
            (js.map Subtype.val).foldl (fun acc j =>
              acc * cp22_pairElem (lookup x (2 * j)) (lookup x (2 * j + 1))) 1 := by
        intro js; induction js with
        | nil => intro _; rfl
        | cons p js ih =>
            intro q
            rcases p with ⟨j, hj⟩
            have h0 : 2 * j < n := by have := List.mem_range.mp hj; omega
            have h1 : 2 * j + 1 < n := by have := List.mem_range.mp hj; omega
            change (((kB2PairInstrs n j h0 h1 ++ _).map evalI).prod).base q = _
            rw [List.map_append, List.prod_append]
            change ((kB2PairInstrs n j h0 h1).map evalI).prod.base q *
                (((js.map _).flatten).map evalI).prod.base
                  (q * ((kB2PairInstrs n j h0 h1).map evalI).prod.top) = _
            rw [hpair_eval j h0 h1 q, ih]
            have hfold_mul : ∀ (xs : List Nat) (a b : BrandtB2Monoid) (f : Nat → BrandtB2Monoid),
                xs.foldl (fun acc i => acc * f i) (a * b) = a * xs.foldl (fun acc i => acc * f i) b := by
              intro xs; induction xs with
              | nil => intro _ _ _; rfl
              | cons i xs ihx => intro a b f; simp only [List.foldl_cons, mul_assoc]; exact ihx a (b * f i) f
            simp only [List.map_cons, List.foldl_cons, one_mul]
            simpa [mul_one] using
              (hfold_mul (js.map Subtype.val) (cp22_pairElem (lookup x (2 * j)) (lookup x (2 * j + 1))) 1
                (fun i => cp22_pairElem (lookup x (2 * i)) (lookup x (2 * i + 1)))).symm
      change (match (((((List.range (n / 2)).attach.map _).flatten).map evalI).prod).base U2Elem.id with
        | none | some .e11 => true | _ => false) = kB2Word x
      rw [hprod_base, show (List.range (n / 2)).attach.map Subtype.val = List.range (n / 2) from by simp]
      have hgo := cp22_kB2Word_go_eq (1 : BrandtB2Monoid) x hev
      rw [one_mul, hxlen] at hgo
      exact hgo.symm

/-- **Unconditional `K ∈ AC⁰` (`kB2Word_in_pure_ac0`):**
By Barrington–Thérien (`polyMonoidComputes_inPureAC0_of_aperiodic`) applied to the aperiodic
monoid `WreathProd U2Elem BrandtB2Monoid`, `kB2Word` lies in pure `AC⁰`. -/
theorem kB2Word_in_pure_ac0 : InPureAC0 kB2Word :=
  polyMonoidComputes_inPureAC0_of_aperiodic
    (aperiodic_wreath aperiodic_u2 aperiodic_brandtB2Monoid)
    kB2Word_polyMonoidComputes

/-- **Strict Separation `WLAC⁰ ⊊ AC⁰` (`kpt05_wlac0_strict_subset_pure_ac0`):**
Under `KPTWireEliminationPrinciple`, `WLAC⁰` is strictly contained in pure `AC⁰`, witnessed
explicitly by `kB2Word ∈ InPureAC0 \ InWLAC0`. -/
theorem kpt05_wlac0_strict_subset_pure_ac0 (hKPT : KPTWireEliminationPrinciple) :
    (∀ L : Word → Bool, InWLAC0 L → InPureAC0 L) ∧
    ∃ L : Word → Bool, InPureAC0 L ∧ ¬ InWLAC0 L :=
  kpt05_wlac0_strict_subset_pure_ac0_of hKPT kB2Word_in_pure_ac0

/-! ## Section 4: `FO²[reg]` Syntax/Semantics & `CP '22` Characterization Principle -/

/-- Two-variable first-order logic `FO²[reg]` over finite alphabet `α` with order (`<`), equality
(`=`), modular position predicates (`modPos`), and arbitrary regular monadic prefix predicates
(`regPrefix Q M v`). Variables are indexed by `Bool` (`false = x`, `true = y`). -/
inductive FO2RegFormula (α : Type) : Type
  | letter (a : α) (v : Bool) : FO2RegFormula α
  | lt (v₁ v₂ : Bool) : FO2RegFormula α
  | eq (v₁ v₂ : Bool) : FO2RegFormula α
  | modPos (r m : Nat) (v : Bool) : FO2RegFormula α
  | regPrefix (Q : Nat) (M : FinDFA α Q) (v : Bool) : FO2RegFormula α
  | neg (φ : FO2RegFormula α) : FO2RegFormula α
  | conj (φ ψ : FO2RegFormula α) : FO2RegFormula α
  | disj (φ ψ : FO2RegFormula α) : FO2RegFormula α
  | existsVar (v : Bool) (φ : FO2RegFormula α) : FO2RegFormula α

/-- Evaluates an `FO2RegFormula α` on word `w : List α` under variable assignment `(px, py)`. -/
def FO2RegFormula.eval {α : Type} [DecidableEq α] (w : List α) :
    FO2RegFormula α → Nat → Nat → Bool
  | .letter a v, px, py =>
      let p := if v then py else px
      match w[p]? with | some c => decide (c = a) | none => false
  | .lt v₁ v₂, px, py => decide ((if v₁ then py else px) < (if v₂ then py else px))
  | .eq v₁ v₂, px, py => decide ((if v₁ then py else px) = (if v₂ then py else px))
  | .modPos r m v, px, py =>
      let p := if v then py else px
      if m = 0 then false else decide (p % m = r % m)
  | .regPrefix _ M v, px, py =>
      let p := if v then py else px
      M.eval (w.take p)
  | .neg φ, px, py => !(φ.eval w px py)
  | .conj φ ψ, px, py => φ.eval w px py && ψ.eval w px py
  | .disj φ ψ, px, py => φ.eval w px py || ψ.eval w px py
  | .existsVar v φ, px, py =>
      (List.range w.length).any fun p => if v then φ.eval w px p else φ.eval w p py

/-- Sentence evaluation of an `FO2RegFormula α` on `w` (evaluating at `(0, 0)`). -/
def FO2RegFormula.evalSentence {α : Type} [DecidableEq α] (φ : FO2RegFormula α) (w : List α) : Bool :=
  φ.eval w 0 0

/-- A language `L : List α → Bool` is `FO²[reg]`-definable (`InFO2Reg L`). -/
def InFO2Reg {α : Type} [DecidableEq α] (L : List α → Bool) : Prop :=
  ∃ φ : FO2RegFormula α, ∀ w : List α, φ.evalSentence w = L w

/-- **Cadilhac–Paperman (`2022`) Three-Way Characterization Principle (`WLAC⁰ ∩ Reg = FO²[reg] = QLDA`):**
Packages the main theorem of Cadilhac & Paperman (*Acta Informatica* 59(4):401–426, 2022,
`doi:10.1007/s00236-022-00432-2`): for every finite binary DFA `M : FinDFA Bool Q`,
`InWLAC0 M.eval ↔ InQLDADFA M` and `InFO2Reg M.eval ↔ InQLDADFA M`. -/
def CP22CharacterizationPrinciple : Prop :=
  ∀ (Q : Nat) (M : FinDFA Bool Q),
    (InWLAC0 M.eval ↔ InQLDADFA M) ∧ (InFO2Reg M.eval ↔ InQLDADFA M)

/-- Under `CP22CharacterizationPrinciple`, `WLAC⁰ ∩ Reg = FO²[reg]` for all binary `FinDFA`s. -/
theorem cp22_wlac0_reg_eq_fo2reg (hCP : CP22CharacterizationPrinciple)
    {Q : Nat} (M : FinDFA Bool Q) : InWLAC0 M.eval ↔ InFO2Reg M.eval :=
  (hCP Q M).1.trans (hCP Q M).2.symm

/-- Under `CP22CharacterizationPrinciple`, `D_1^{(2)} ∈ FO²[reg]`. -/
theorem cp22_d1_2_in_fo2reg (hCP : CP22CharacterizationPrinciple) : InFO2Reg d1_2_word := by
  have h := (hCP 4 dfa_d1_2).2.mpr d1_2_in_qlda_and_not_faultyMonoid.1
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun w => (hφ w).trans (dfa_d1_2_eval_eq w)⟩

/-- Under `CP22CharacterizationPrinciple`, `R_1^{(3)} ∈ WLAC⁰ ∩ FO²[reg]`. -/
theorem cp22_r1_3_in_wlac0_and_fo2reg (hCP : CP22CharacterizationPrinciple) :
    InWLAC0 r1_3_word ∧ InFO2Reg r1_3_word := by
  have ⟨hW, hF⟩ := hCP 5 dfa_r1_3
  have hQ := r1_3_in_qlda_and_not_faultyMonoid.1
  have hEq : dfa_r1_3.eval = r1_3_word := funext dfa_r1_3_eval_eq
  rw [hEq] at hW hF
  exact ⟨hW.mpr hQ, hF.mpr hQ⟩

/-- Under `CP22CharacterizationPrinciple`, `D_1^{(3)} ∉ WLAC⁰` and `D_1^{(3)} ∉ FO²[reg]`. -/
theorem cp22_d1_3_not_in_wlac0_or_fo2reg (hCP : CP22CharacterizationPrinciple) :
    ¬ InWLAC0 d1_3_word ∧ ¬ InFO2Reg d1_3_word := by
  have ⟨hW, hF⟩ := hCP 5 dfa_d1_3
  have hEq : dfa_d1_3.eval = d1_3_word := funext dfa_d1_3_eval_eq
  rw [hEq] at hW hF
  exact ⟨fun h => d1_3_not_in_qlda (hW.mp h), fun h => d1_3_not_in_qlda (hF.mp h)⟩

/-- **Decidability of `WLAC⁰ ∩ Reg` and `FO²[reg]` (`cp22_wlac0_reg_decidable`):**
Under `CP22CharacterizationPrinciple`, membership of any binary `FinDFA` in `WLAC⁰` and `FO²[reg]`
is decidable via `decidableInQLDADFA`. -/
def cp22_wlac0_reg_decidable (hCP : CP22CharacterizationPrinciple)
    {Q : Nat} (M : FinDFA Bool Q) : Decidable (InWLAC0 M.eval) × Decidable (InFO2Reg M.eval) :=
  (decidable_of_iff (InQLDADFA M) (hCP Q M).1.symm,
   decidable_of_iff (InQLDADFA M) (hCP Q M).2.symm)

end PNP.CP22QLDADecidabilityAndWitnessCore
