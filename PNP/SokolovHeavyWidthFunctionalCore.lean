/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ABSRWGeneratorTautologyCore
import PNP.DAGResolutionWidthSize

/-!
# Sokolov (CCC 2022) Heavy Width and Functional Encoding Core (`PRG_{G,f,b}`)

Formalizes the functional encoding `PRG_{G,f,b}` of Nisan–Wigderson pseudorandom generators
with all local extension variables `y_g` (`Vars(g) ⊆ Vars_i`), normal restrictions `ρ^y`,
bag-based functional forms (`Lemma 12`), `(δ, k)`-balanced predicates (including explicit
`Parity` and `IP` bounds plus finite `Lemma 30` / `A.4` existence), `η`-heavy width `hw^η`,
and the `3 · 2^{3εΔ}` heavy-bit monotonicity and randomized killing step from Dmitry Sokolov,
*"Pseudorandom Generators, Resolution and Heavy Width"* (*CCC 2022*, LIPIcs Vol. 234,
pp. 15:1–15:22, `https://doi.org/10.4230/LIPIcs.CCC.2022.15`; ECCC Report TR21-076 Rev #1).

## Main Components

1. **Partial Assignments, Normal Restrictions, & Locality (`Section 1`):**
   - Defines `PartialAssign n`, `PartialAssign.supp`, `PartialAssign.Extends`,
     `PartialAssign.Agrees`, `PartialAssign.apply`, `restrictFn`, `varsOf G i`, and
     `DependsOnlyOn G g i`.
   - Proves exact restriction composition (`restrictFn_of_extends`) and locality preservation.

2. **`(δ, k)`-Balanced Predicates, Explicit Witnesses, & Finite Existence (`Section 2`):**
   - Defines `IsBalancedPred f δ k` over `ℚ`, proving balance monotonicity, XOR-flip
     invariance (`Remark 16`), and `IsKImmunePred` conversion.
   - Proves `xorPred_isBalanced` (`Parity` is `(1/2, d - 1)`-balanced for `d ≥ 1`),
     `innerProdPred_isBalanced` (`IP` is `(1/4, k - 1)`-balanced sharply, failing at `k`), and
     finite `Lemma 30` / `A.4` existence (`exists_balanced_pred_finite` for `d ≥ 256`).

3. **Functional Encoding `PRG_{G,f,b}`, Proof Restriction, & `Remark 10` (`Section 3`):**
   - Indexes all local Boolean functions `LocalFn G` finitely and constructs
     `prgCNF G f b : CNF (localVarCard G)` over shared local extension variables `y_g`, proving
     `prgCNF_unsat_iff` (`Remark 10`: unsatisfiable iff `b ∉ range(NW_{G, f})`).
   - Defines `prgCNFRestricted G f b L_ρ ρ` and proves `restrict_prgDAGResProof`: any
     `DAGResProof (prgCNF G f b)` restricts under a satisfied partial assignment `ρ` to a valid
     `DAGResProof (prgCNFRestricted G f b L_ρ ρ)` of size `≤ π.size`.

4. **Bag-Based `FunctionalForm`, `Lemma 12`, & `η`-Heavy Width (`Section 4`):**
   - Defines `FunctionalForm G C` with explicit multi-bag sharing (`Remark 11` / `Remark 13`),
     `FunctionalForm.bagFn`, `FunctionalForm.restrict`, and `Lemma 12`
     (`functionalForm_restrict_bagFn`).
   - Defines `IsHeavyBit`, `heavySet`, `heavyWidth`, and `HasProofHeavyWidth`.

5. **Heavy-Bit Monotonicity (`3 · 2^{3εΔ}`) & Killing Step (`Section 5`):**
   - Proves `heavy_bit_ratio_le_under_extension` and `isHeavyBit_pullback_of_extends`: under
     `(1/4, k_max)`-balance and `≤ k_max` assigned neighbors, `γ^3`-heaviness after `ρ₂` implies
     `γ^6 / 3`-heaviness before `ρ₁`, while `killing_step_heavy_clause` bounds the killing
     fraction for any `(γ^6 / 3)`-heavy bit.

## References

- Dmitry Sokolov (2022), *"Pseudorandom Generators, Resolution and Heavy Width"*,
  *37th Computational Complexity Conference (CCC 2022)*, LIPIcs Vol. 234, pp. 15:1–15:22,
  `https://doi.org/10.4230/LIPIcs.CCC.2022.15` (ECCC TR21-076 Rev #1).
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `https://doi.org/10.1137/S0097539701389944`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SokolovHeavyWidthFunctionalCore

open scoped BigOperators Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
  (dedupLits mem_dedupLits nodup_dedupLits length_dedupLits_le DAGResStep DAGResProof
    dagStepsValid)
open PNP.ABSRWGenerator (allTuples mem_allTuples_iff choose_mul_self_pow_le)
open PNP.ABSRWGeneratorTautologyCore
  (BipartiteGenGraph nwRowEval nwEval InNWRange IsKImmunePred xorPred xorPred_fullSensitive)

/-! ## Section 1: Partial Assignments, Normal Restrictions, and Locality -/

/-- Partial Boolean assignment `Vars → {0, 1, ∗}` over `n` seed variables. -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- Empty partial assignment leaving all `n` coordinates unassigned. -/
def PartialAssign.empty (n : Nat) : PartialAssign n := fun _ => none

/-- Support `supp(ρ)` of assigned coordinates in a partial assignment `ρ`. -/
noncomputable def PartialAssign.supp {n : Nat} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (ρ v).isSome

/-- Number of assigned coordinates `|ρ| = |supp(ρ)|`. -/
noncomputable def PartialAssign.size {n : Nat} (ρ : PartialAssign n) : Nat :=
  ρ.supp.card

/-- Membership characterization for `ρ.supp`. -/
@[simp] theorem PartialAssign.mem_supp {n : Nat} (ρ : PartialAssign n) (v : Fin n) :
    v ∈ ρ.supp ↔ (ρ v).isSome = true := by
  simp [PartialAssign.supp]

/-- `v ∉ ρ.supp` iff `ρ v = none`. -/
theorem PartialAssign.not_mem_supp_iff {n : Nat} (ρ : PartialAssign n) (v : Fin n) :
    v ∉ ρ.supp ↔ ρ v = none := by
  rw [PartialAssign.mem_supp]
  cases ρ v <;> simp

/-- Partial assignment `σ` extends `ρ` (`σ ⊇ ρ`) when every coordinate assigned by `ρ` takes the
same value in `σ`. -/
def PartialAssign.Extends {n : Nat} (σ ρ : PartialAssign n) : Prop :=
  ∀ v b, ρ v = some b → σ v = some b

/-- Reflexivity of `PartialAssign.Extends`. -/
theorem PartialAssign.extends_refl {n : Nat} (ρ : PartialAssign n) : ρ.Extends ρ :=
  fun _ _ h => h

/-- Transitivity of `PartialAssign.Extends`. -/
theorem PartialAssign.extends_trans {n : Nat} {ρ₃ ρ₂ ρ₁ : PartialAssign n}
    (h₃₂ : ρ₃.Extends ρ₂) (h₂₁ : ρ₂.Extends ρ₁) : ρ₃.Extends ρ₁ :=
  fun v b h => h₃₂ v b (h₂₁ v b h)

/-- Support monotonicity under `Extends`. -/
theorem PartialAssign.supp_subset_of_extends {n : Nat} {σ ρ : PartialAssign n}
    (h : σ.Extends ρ) : ρ.supp ⊆ σ.supp := by
  intro v hv
  rw [PartialAssign.mem_supp] at hv ⊢
  cases hrv : ρ v with
  | none => rw [hrv] at hv; cases hv
  | some b => rw [h v b hrv]; rfl

/-- Size monotonicity under `Extends`. -/
theorem PartialAssign.size_le_of_extends {n : Nat} {σ ρ : PartialAssign n}
    (h : σ.Extends ρ) : ρ.size ≤ σ.size :=
  Finset.card_le_card (PartialAssign.supp_subset_of_extends h)

/-- Total assignment `x` agrees with partial assignment `ρ` on `supp(ρ)`. -/
def PartialAssign.Agrees {n : Nat} (ρ : PartialAssign n) (x : Assignment n) : Prop :=
  ∀ v b, ρ v = some b → x v = b

/-- Agreement transfers downward along `Extends`. -/
theorem PartialAssign.agrees_of_extends {n : Nat} {σ ρ : PartialAssign n}
    {x : Assignment n} (hExt : σ.Extends ρ) (hσ : σ.Agrees x) : ρ.Agrees x :=
  fun v b hr => hσ v b (hExt v b hr)

/-- Total extension `ρ.apply x` obtained by keeping `ρ` on `supp(ρ)` and filling remaining
coordinates from `x`. -/
def PartialAssign.apply {n : Nat} (ρ : PartialAssign n) (x : Assignment n) : Assignment n :=
  fun v => (ρ v).getD (x v)

/-- `ρ.apply x` agrees with `ρ`. -/
theorem PartialAssign.apply_agrees {n : Nat} (ρ : PartialAssign n) (x : Assignment n) :
    ρ.Agrees (ρ.apply x) := by
  intro v b h
  simp [PartialAssign.apply, h]

/-- If `x` already agrees with `ρ`, then `ρ.apply x = x`. -/
theorem PartialAssign.apply_eq_self {n : Nat} {ρ : PartialAssign n} {x : Assignment n}
    (h : ρ.Agrees x) : ρ.apply x = x := by
  funext v
  dsimp only [PartialAssign.apply]
  cases hrv : ρ v with
  | none => rfl
  | some b => exact (h v b hrv).symm

/-- If `σ` extends `ρ`, then `ρ.apply (σ.apply x) = σ.apply x`. -/
theorem PartialAssign.apply_extends_cancel {n : Nat} {σ ρ : PartialAssign n}
    (h : σ.Extends ρ) (x : Assignment n) : ρ.apply (σ.apply x) = σ.apply x :=
  PartialAssign.apply_eq_self (PartialAssign.agrees_of_extends h (σ.apply_agrees x))

/-- Restriction `ρ|_S` of a partial assignment `ρ` to a coordinate subset `S`. -/
def PartialAssign.restrictOn {n : Nat} (ρ : PartialAssign n) (S : Finset (Fin n)) :
    PartialAssign n :=
  fun v => if v ∈ S then ρ v else none

/-- `ρ` extends `ρ.restrictOn S`. -/
theorem PartialAssign.extends_restrictOn {n : Nat} (ρ : PartialAssign n) (S : Finset (Fin n)) :
    ρ.Extends (ρ.restrictOn S) := by
  intro v b h
  dsimp only [PartialAssign.restrictOn] at h
  split_ifs at h with hv
  exact h

/-- Support of `ρ.restrictOn S` equals `ρ.supp ∩ S`. -/
theorem PartialAssign.supp_restrictOn {n : Nat} (ρ : PartialAssign n) (S : Finset (Fin n)) :
    (ρ.restrictOn S).supp = ρ.supp ∩ S := by
  ext v
  simp only [PartialAssign.mem_supp, PartialAssign.restrictOn, Finset.mem_inter]
  by_cases hv : v ∈ S <;> simp [hv]

/-- Restriction `g|_ρ` of a Boolean function `g : Assignment n → Bool` under partial assignment
`ρ`. -/
def restrictFn {n : Nat} (ρ : PartialAssign n) (g : Assignment n → Bool) :
    Assignment n → Bool :=
  fun x => g (ρ.apply x)

/-- Restricting by `PartialAssign.empty` leaves `g` unchanged. -/
@[simp] theorem restrictFn_empty {n : Nat} (g : Assignment n → Bool) :
    restrictFn (PartialAssign.empty n) g = g :=
  rfl

/-- Iterated restriction along an extending partial assignment `σ ⊇ ρ` collapses to `g|_σ`. -/
theorem restrictFn_of_extends {n : Nat} {σ ρ : PartialAssign n} (h : σ.Extends ρ)
    (g : Assignment n → Bool) :
    restrictFn σ (restrictFn ρ g) = restrictFn σ g := by
  funext x
  dsimp only [restrictFn]
  rw [PartialAssign.apply_extends_cancel h x]

/-- Seed neighborhood `Vars_i = N_G(i)` of output bit `i : Fin m` in graph `G`. -/
noncomputable def varsOf {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) :
    Finset (Fin n) :=
  Finset.univ.image (G.nbr i)

/-- Membership in `varsOf G i`. -/
theorem mem_varsOf {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) (v : Fin n) :
    v ∈ varsOf G i ↔ ∃ p : Fin d, G.nbr i p = v := by
  simp [varsOf]

/-- Every output vertex `i` has `|varsOf G i| = d`. -/
theorem card_varsOf {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) :
    (varsOf G i).card = d := by
  rw [varsOf, Finset.card_image_of_injective _ (G.nbr_inj i), Finset.card_univ, Fintype.card_fin]

/-- Neighborhood `N_G(S)` of a set `S ⊆ Fin m` of output bits. -/
noncomputable def varsUnion {m n d : Nat} (G : BipartiteGenGraph m n d) (S : Finset (Fin m)) :
    Finset (Fin n) :=
  S.biUnion (varsOf G)

/-- Membership in `varsUnion G S`. -/
theorem mem_varsUnion {m n d : Nat} (G : BipartiteGenGraph m n d) (S : Finset (Fin m))
    (v : Fin n) : v ∈ varsUnion G S ↔ ∃ i ∈ S, v ∈ varsOf G i := by
  simp [varsUnion]

/-- Cardinality upper bound `|N_G(S)| ≤ d * |S|`. -/
theorem card_varsUnion_le {m n d : Nat} (G : BipartiteGenGraph m n d) (S : Finset (Fin m)) :
    (varsUnion G S).card ≤ d * S.card := by
  calc (varsUnion G S).card ≤ S.card * d :=
        Finset.card_biUnion_le_card_mul S (varsOf G) d (fun i _ => (card_varsOf G i).le)
    _ = d * S.card := Nat.mul_comm _ _

/-- A Boolean function `g : Assignment n → Bool` depends only on `Vars_i` (`varsOf G i`) when
any two total assignments agreeing on `varsOf G i` yield the same output. -/
def DependsOnlyOn {m n d : Nat} (G : BipartiteGenGraph m n d) (g : Assignment n → Bool)
    (i : Fin m) : Prop :=
  ∀ x y : Assignment n, (∀ v ∈ varsOf G i, x v = y v) → g x = g y

/-- Locality is preserved under arbitrary partial restrictions `ρ`. -/
theorem dependsOnlyOn_restrictFn {m n d : Nat} (G : BipartiteGenGraph m n d)
    {g : Assignment n → Bool} {i : Fin m} (hg : DependsOnlyOn G g i) (ρ : PartialAssign n) :
    DependsOnlyOn G (restrictFn ρ g) i := by
  intro x y hxy
  apply hg
  intro v hv
  dsimp only [PartialAssign.apply]
  cases ρ v with
  | none => exact hxy v hv
  | some _ => rfl

/-- Constant functions depend on `Vars_i` for every `i`. -/
theorem dependsOnlyOn_const {m n d : Nat} (G : BipartiteGenGraph m n d) (b : Bool)
    (i : Fin m) : DependsOnlyOn G (fun _ => b) i :=
  fun _ _ _ => rfl

/-- Any coordinate projection `x ↦ x v` with `v ∈ varsOf G i` depends only on `Vars_i`. -/
theorem dependsOnlyOn_var {m n d : Nat} (G : BipartiteGenGraph m n d) {i : Fin m} {v : Fin n}
    (hv : v ∈ varsOf G i) : DependsOnlyOn G (fun x => x v) i :=
  fun _ _ hxy => hxy v hv

/-- `nwRowEval G f · i` depends only on `varsOf G i`. -/
theorem dependsOnlyOn_nwRowEval {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (i : Fin m) :
    DependsOnlyOn G (fun x => nwRowEval G f x i) i := by
  intro x y hxy
  dsimp only [nwRowEval]
  congr 1
  funext p
  exact hxy (G.nbr i p) ((mem_varsOf G i _).mpr ⟨p, rfl⟩)

/-- Lifting a local input tuple `z : Fin d → Bool` at output index `i` to a global seed
assignment agreeing with `z` on `G.nbr i`. -/
noncomputable def localToGlobal {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (z : Fin d → Bool) : Assignment n :=
  fun v => if h : ∃ p : Fin d, G.nbr i p = v then z (Classical.choose h) else false

/-- `localToGlobal G i z` matches `z` on every neighbor `G.nbr i p`. -/
theorem localToGlobal_nbr {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (z : Fin d → Bool) (p : Fin d) : localToGlobal G i z (G.nbr i p) = z p := by
  have hex : ∃ q : Fin d, G.nbr i q = G.nbr i p := ⟨p, rfl⟩
  dsimp only [localToGlobal]
  simp only [hex, ↓reduceDIte]
  rw [G.nbr_inj i (Classical.choose_spec hex)]

/-- For any global assignment `x`, projecting onto `varsOf G i` and lifting back agrees with `x`
on `varsOf G i`. -/
theorem localToGlobal_proj_eq_on_varsOf {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (x : Assignment n) :
    ∀ v ∈ varsOf G i, localToGlobal G i (fun p => x (G.nbr i p)) v = x v := by
  intro v hv
  obtain ⟨p, hp⟩ := (mem_varsOf G i v).mp hv
  subst hp
  exact localToGlobal_nbr G i (fun q => x (G.nbr i q)) p

/-- Any local function `g` depending on `varsOf G i` evaluates identically on `x` and on
`localToGlobal G i (fun p => x (G.nbr i p))`. -/
theorem dependsOnlyOn_eval_localToGlobal {m n d : Nat} (G : BipartiteGenGraph m n d)
    {g : Assignment n → Bool} {i : Fin m} (hg : DependsOnlyOn G g i) (x : Assignment n) :
    g x = g (localToGlobal G i (fun p => x (G.nbr i p))) :=
  hg x _ (fun v hv => (localToGlobal_proj_eq_on_varsOf G i x v hv).symm)

/-! ## Section 2: `(δ, k)`-Balanced Predicates, `Parity`, `IP`, and Finite `Lemma 30` -/

/-- Exact count of Boolean `d`-tuples agreeing with a partial assignment `ρ : PartialAssign d`. -/
theorem card_agrees_eq {d : Nat} (ρ : PartialAssign d) :
    (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v).card = 2 ^ (d - ρ.size) := by
  let S : Type := { v : Fin d → Bool // ρ.Agrees v }
  let T : Type := { p : Fin d // p ∉ ρ.supp } → Bool
  let toFun : S → T := fun v p => v.1 p.1
  let invFun : T → S := fun u =>
    ⟨fun p => if hp : p ∈ ρ.supp then (ρ p).get ((ρ.mem_supp p).mp hp) else u ⟨p, hp⟩, by
      intro p b hpb
      have hp : p ∈ ρ.supp := (ρ.mem_supp p).mpr (by simp [hpb])
      simp [hp, hpb]⟩
  have e : S ≃ T := {
    toFun := toFun
    invFun := invFun
    left_inv := by
      intro ⟨v, hv⟩
      ext p
      dsimp only [toFun, invFun]
      by_cases hp : p ∈ ρ.supp
      · simp only [hp, ↓reduceDIte]
        rcases Option.isSome_iff_exists.mp ((ρ.mem_supp p).mp hp) with ⟨b, hrv⟩
        simp only [hrv, Option.get_some]
        exact (hv p b hrv).symm
      · simp only [hp, ↓reduceDIte]
    right_inv := by
      intro u
      funext ⟨p, hp⟩
      dsimp only [toFun, invFun]
      simp only [hp, ↓reduceDIte]
  }
  have hcardS : (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v).card =
      Fintype.card S := by
    rw [Fintype.card_subtype]
  have hcardT : Fintype.card T = 2 ^ (d - ρ.size) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
    change 2 ^ (d - Fintype.card { x // x ∈ ρ.supp }) = 2 ^ (d - ρ.supp.card)
    rw [Fintype.card_coe]
  rw [hcardS, Fintype.card_congr e, hcardT]

/-- **Balanced Boolean Predicate (`IsBalancedPred f δ k`, Definition 3):**
`f : (Fin d → Bool) → Bool` is `(δ, k)`-balanced iff under every partial assignment `ρ` fixing
at most `k` coordinates and for each target bit `t : Bool`, at least a `δ`-fraction of the
`2 ^ (d - |ρ|)` agreeing tuples satisfy `f v = t`. -/
def IsBalancedPred {d : Nat} (f : (Fin d → Bool) → Bool) (δ : ℚ) (k : Nat) : Prop :=
  ∀ (ρ : PartialAssign d), ρ.size ≤ k → ∀ t : Bool,
    δ * (2 ^ (d - ρ.size) : ℚ) ≤
      ((Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = t).card : ℚ)

/-- Monotonicity of `IsBalancedPred` in both `δ` and `k`. -/
theorem IsBalancedPred.mono {d : Nat} {f : (Fin d → Bool) → Bool} {δ₁ δ₂ : ℚ} {k₁ k₂ : Nat}
    (hδ : δ₁ ≤ δ₂) (hk : k₁ ≤ k₂) (hf : IsBalancedPred f δ₂ k₂) :
    IsBalancedPred f δ₁ k₁ := by
  intro ρ hρ t
  refine le_trans ?_ (hf ρ (le_trans hρ hk) t)
  exact mul_le_mul_of_nonneg_right hδ (by positivity)

/-- `Remark 16`: XORing `f` with a constant bit `b` preserves `(δ, k)`-balance. -/
theorem IsBalancedPred.xor_const {d : Nat} {f : (Fin d → Bool) → Bool} {δ : ℚ} {k : Nat}
    (hf : IsBalancedPred f δ k) (b : Bool) :
    IsBalancedPred (fun v => xor (f v) b) δ k := by
  intro ρ hρ t
  have heq : (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ xor (f v) b = t) =
      (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = xor t b) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases f v <;> cases b <;> cases t <;> simp
  rw [heq]
  exact hf ρ hρ (xor t b)

/-- Upper bound on the opposite preimage: for a `(δ, k)`-balanced function `f`, the number of
agreeing tuples with `f v = t` is at most `(1 - δ) * 2 ^ (d - |ρ|)`. -/
theorem IsBalancedPred.card_le {d : Nat} {f : (Fin d → Bool) → Bool} {δ : ℚ} {k : Nat}
    (hf : IsBalancedPred f δ k) {ρ : PartialAssign d} (hρ : ρ.size ≤ k) (t : Bool) :
    ((Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = t).card : ℚ) ≤
      (1 - δ) * (2 ^ (d - ρ.size) : ℚ) := by
  let A := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v
  let A0 := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = t
  let A1 := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = !t
  have hpart : A0.card + A1.card = A.card := by
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      have e0 := (Finset.mem_filter.mp h0).2.2
      have e1 := (Finset.mem_filter.mp h1).2.2
      rw [e0] at e1
      cases t <;> cases e1
    have hun : A0 ∪ A1 = A := by
      ext v
      simp only [A0, A1, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        cases hfv : f v <;> cases ht : t <;> simp [hfv, ht, ha]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hAc : (A.card : ℚ) = (2 ^ (d - ρ.size) : ℚ) := by
    exact_mod_cast card_agrees_eq ρ
  have h1 : δ * (2 ^ (d - ρ.size) : ℚ) ≤ (A1.card : ℚ) := hf ρ hρ (!t)
  have hsum : (A0.card : ℚ) + (A1.card : ℚ) = (2 ^ (d - ρ.size) : ℚ) := by
    have hq : (A0.card : ℚ) + (A1.card : ℚ) = (A.card : ℚ) := by exact_mod_cast hpart
    rw [hq, hAc]
  linarith

/-- Any `(δ, k)`-balanced function with `0 < δ` is `(k + 1)`-immune (`IsKImmunePred`). -/
theorem IsBalancedPred.toKImmunePred {d : Nat} {f : (Fin d → Bool) → Bool} {δ : ℚ} {k : Nat}
    (hδ : 0 < δ) (hf : IsBalancedPred f δ k) : IsKImmunePred f (k + 1) := by
  intro S hS ρ0 t
  let ρ : PartialAssign d := fun p => if p ∈ S then some (ρ0 p) else none
  have hsupp : ρ.supp = S := by
    ext p
    simp [ρ, PartialAssign.mem_supp]
  have hsize : ρ.size ≤ k := by
    change ρ.supp.card ≤ k
    rw [hsupp]
    omega
  have hpos : (0 : ℚ) < δ * (2 ^ (d - ρ.size) : ℚ) := by positivity
  have hcard := lt_of_lt_of_le hpos (hf ρ hsize t)
  have hcard_pos : 0 < (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = t).card := by
    exact_mod_cast hcard
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hagr, hfv⟩ := (Finset.mem_filter.mp hv).2
  refine ⟨v, fun p hp => ?_, hfv⟩
  apply hagr p (ρ0 p)
  simp [ρ, hp]

/-- **Witness 1 (`Parity`):** for every `1 ≤ d`, `xorPred d` is `(1/2, d - 1)`-balanced. -/
theorem xorPred_isBalanced (d : Nat) (hd : 1 ≤ d) :
    IsBalancedPred (xorPred d) (1 / 2 : ℚ) (d - 1) := by
  intro ρ hρ t
  have hlt : ρ.supp.card < d := by
    change ρ.supp.card ≤ d - 1 at hρ
    omega
  have hex : ∃ p₀ : Fin d, p₀ ∉ ρ.supp := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ ρ.supp := fun p _ => hall p
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨p₀, hp₀⟩ := hex
  have hp₀_none : ρ p₀ = none := (ρ.not_mem_supp_iff p₀).mp hp₀
  let A0 := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ xorPred d v = t
  let A1 := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ xorPred d v = !t
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun v => Function.update v p₀ (!v p₀)
  have hflip_invol : ∀ v, flip (flip v) = v := by
    intro v
    funext q
    by_cases hqp : q = p₀
    · subst hqp; simp [flip]
    · simp [flip, hqp]
  have hflip_agrees : ∀ v, ρ.Agrees v → ρ.Agrees (flip v) := by
    intro v hv q b hqb
    have hne : q ≠ p₀ := fun h => by subst h; rw [hqb] at hp₀_none; cases hp₀_none
    simp [flip, hne, hv q b hqb]
  have hflip_eq : A0.card = A1.card := by
    refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hagr, heq⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_agrees v hagr, ?_⟩
      dsimp only [flip]
      rw [xorPred_fullSensitive d p₀ v, heq]
    · intro v₁ _ v₂ _ heq
      have h := congrArg flip heq
      simpa [hflip_invol] using h
    · intro w hw
      obtain ⟨hagr, heq⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_agrees w hagr, ?_⟩,
        hflip_invol w⟩
      dsimp only [flip]
      rw [xorPred_fullSensitive d p₀ w, heq]
      cases t <;> rfl
  have hpart : A0.card + A1.card = (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v).card := by
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      have e0 := (Finset.mem_filter.mp h0).2.2
      have e1 := (Finset.mem_filter.mp h1).2.2
      rw [e0] at e1
      cases t <;> cases e1
    have hun : A0 ∪ A1 = Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v := by
      ext v
      simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha; cases hfv : xorPred d v <;> cases ht : t <;> simp [hfv, ht, ha]
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  rw [card_agrees_eq ρ, ← hflip_eq] at hpart
  have hq : (2 : ℚ) * (A0.card : ℚ) = (2 ^ (d - ρ.size) : ℚ) := by
    exact_mod_cast (show 2 * A0.card = 2 ^ (d - ρ.size) by omega)
  linarith

/-- Inner product predicate `IP(x₀, y₀, ..., x_{k-1}, y_{k-1}) = ⨁_{i < k} (x_i ∧ y_i)` on `2 * k`
Boolean inputs. -/
def innerProdPred (k : Nat) (v : Fin (2 * k) → Bool) : Bool :=
  (List.finRange k).foldl
    (fun acc i => xor acc (v ⟨2 * i.val, by omega⟩ && v ⟨2 * i.val + 1, by omega⟩)) false

private theorem foldl_xor_ip_init {k : Nat} (f : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      l.foldl (fun acc i => xor acc (f i)) init =
        xor init (l.foldl (fun acc i => xor acc (f i)) false) := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a as ih =>
      intro init
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

private theorem innerProdPred_flip_pair {k : Nat} (i₀ : Fin k) (v : Fin (2 * k) → Bool)
    (h0 : v ⟨2 * i₀.val, by omega⟩ = false) (_h1 : v ⟨2 * i₀.val + 1, by omega⟩ = false) :
    let v' := Function.update (Function.update v ⟨2 * i₀.val, by omega⟩ true)
      ⟨2 * i₀.val + 1, by omega⟩ true
    innerProdPred k v' = !(innerProdPred k v) := by
  intro v'
  let p0 : Fin (2 * k) := ⟨2 * i₀.val, by omega⟩
  let p1 : Fin (2 * k) := ⟨2 * i₀.val + 1, by omega⟩
  let f : Fin k → Bool := fun i => v ⟨2 * i.val, by omega⟩ && v ⟨2 * i.val + 1, by omega⟩
  let f' : Fin k → Bool := fun i => v' ⟨2 * i.val, by omega⟩ && v' ⟨2 * i.val + 1, by omega⟩
  have hf_eq : ∀ i : Fin k, i ≠ i₀ → f' i = f i := by
    intro i hne
    have hne00 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ p0 := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [p0] at this; omega))
    have hne01 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ p1 := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [p1] at this; omega))
    have hne10 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ p0 := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [p0] at this; omega))
    have hne11 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ p1 := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [p1] at this; omega))
    dsimp only [f', f, v']
    rw [Function.update_of_ne hne01, Function.update_of_ne hne00,
      Function.update_of_ne hne11, Function.update_of_ne hne10]
  have hf_i0 : f i₀ = false := by
    dsimp only [f]
    rw [h0]; rfl
  have hf'_i0 : f' i₀ = true := by
    dsimp only [f', v']
    have hp01 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have hp0_eq : (⟨2 * i₀.val, by omega⟩ : Fin (2 * k)) = p0 := rfl
    have hp1_eq : (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * k)) = p1 := rfl
    have hv'0 : Function.update (Function.update v p0 true) p1 true p0 = true := by
      rw [Function.update_of_ne hp01, Function.update_self]
    have hv'1 : Function.update (Function.update v p0 true) p1 true p1 = true := by
      rw [Function.update_self]
    show (Function.update (Function.update v p0 true) p1 true p0 &&
      Function.update (Function.update v p0 true) p1 true p1) = true
    rw [hv'0, hv'1]; rfl
  have hgen : ∀ l : List (Fin k), l.Nodup → i₀ ∈ l →
      l.foldl (fun acc i => xor acc (f' i)) false =
        !(l.foldl (fun acc i => xor acc (f i)) false) := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_ip_init f', foldl_xor_ip_init f]
        rcases List.mem_cons.mp hmem with rfl | hmas
        · have hrest_gen : ∀ l : List (Fin k), i₀ ∉ l →
              l.foldl (fun acc i => xor acc (f' i)) false =
                l.foldl (fun acc i => xor acc (f i)) false := by
            intro l hnin
            induction l with
            | nil => rfl
            | cons b bs ihb =>
                have hb_ne : b ≠ i₀ := fun h => hnin (h ▸ List.mem_cons_self)
                simp only [List.foldl_cons, Bool.false_xor]
                rw [foldl_xor_ip_init f', foldl_xor_ip_init f,
                  hf_eq b hb_ne, ihb (fun hm => hnin (List.mem_cons_of_mem _ hm))]
          have hrest := hrest_gen as ha_nin
          rw [hrest, hf'_i0, hf_i0]
          cases as.foldl (fun acc i => xor acc (f i)) false <;> rfl
        · have ha_ne : a ≠ i₀ := fun h => ha_nin (h ▸ hmas)
          rw [hf_eq a ha_ne, ih has_nd hmas]
          cases f a <;> cases as.foldl (fun acc i => xor acc (f i)) false <;> rfl
  exact hgen (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i₀)

/-- **Witness 2 (`IP`):** for every `1 ≤ k`, `innerProdPred k` on `2 * k` bits is
`(1/4, k - 1)`-balanced. -/
theorem innerProdPred_isBalanced (k : Nat) (hk : 1 ≤ k) :
    IsBalancedPred (innerProdPred k) (1 / 4 : ℚ) (k - 1) := by
  intro ρ hρ t
  have hlt : ρ.supp.card < k := by
    change ρ.supp.card ≤ k - 1 at hρ
    omega
  have hex : ∃ i₀ : Fin k,
      (⟨2 * i₀.val, by omega⟩ : Fin (2 * k)) ∉ ρ.supp ∧
      (⟨2 * i₀.val + 1, by omega⟩ : Fin (2 * k)) ∉ ρ.supp := by
    by_contra hall
    push Not at hall
    let bad : Fin k → Fin (2 * k) := fun i =>
      if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ ρ.supp
      then ⟨2 * i.val, by omega⟩ else ⟨2 * i.val + 1, by omega⟩
    have hinj : Function.Injective bad := by
      intro i₁ i₂ heq
      have hval := congrArg Fin.val heq
      dsimp only [bad] at hval
      by_cases h1 : (⟨2 * i₁.val, by omega⟩ : Fin (2 * k)) ∈ ρ.supp <;>
        by_cases h2 : (⟨2 * i₂.val, by omega⟩ : Fin (2 * k)) ∈ ρ.supp <;>
        simp only [h1, h2, ↓reduceIte] at hval <;>
        exact Fin.ext (by omega)
    have hmem : ∀ i : Fin k, bad i ∈ ρ.supp := by
      intro i
      dsimp only [bad]
      split_ifs with h1
      · exact h1
      · exact hall i h1
    have hsub : Finset.univ.image bad ⊆ ρ.supp := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hmem i
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i₀, hp0_nin, hp1_nin⟩ := hex
  let p0 : Fin (2 * k) := ⟨2 * i₀.val, by omega⟩
  let p1 : Fin (2 * k) := ⟨2 * i₀.val + 1, by omega⟩
  have hp01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hp0_none : ρ p0 = none := (ρ.not_mem_supp_iff p0).mp hp0_nin
  have hp1_none : ρ p1 = none := (ρ.not_mem_supp_iff p1).mp hp1_nin
  let ρ' : PartialAssign (2 * k) := fun p =>
    if p = p0 ∨ p = p1 then some false else ρ p
  have hρ'_supp : ρ'.supp = insert p0 (insert p1 ρ.supp) := by
    ext p
    simp only [PartialAssign.mem_supp, ρ', Finset.mem_insert]
    by_cases h0 : p = p0 <;> by_cases h1 : p = p1 <;> simp [h0, h1]
  have hρ'_size : ρ'.size = ρ.size + 2 := by
    change ρ'.supp.card = ρ.supp.card + 2
    have hp0_ins : p0 ∉ insert p1 ρ.supp := by
      rw [Finset.mem_insert]
      push Not
      exact ⟨hp01, hp0_nin⟩
    rw [hρ'_supp, Finset.card_insert_of_notMem hp0_ins, Finset.card_insert_of_notMem hp1_nin]
  have hS0_card : (Finset.univ.filter fun v : Fin (2 * k) → Bool => ρ'.Agrees v).card =
      2 ^ (2 * k - (ρ.size + 2)) := by
    rw [card_agrees_eq ρ', hρ'_size]
  have hle_2k : ρ.size + 2 ≤ 2 * k := by
    change ρ.supp.card ≤ k - 1 at hρ
    change ρ.supp.card + 2 ≤ 2 * k
    omega
  let A := Finset.univ.filter fun v : Fin (2 * k) → Bool => ρ.Agrees v ∧ innerProdPred k v = t
  let S0 := Finset.univ.filter fun v : Fin (2 * k) → Bool => ρ'.Agrees v
  let mapFn : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool) := fun v =>
    if innerProdPred k v = t then v
    else Function.update (Function.update v p0 true) p1 true
  have hS0_vals : ∀ v ∈ S0, v p0 = false ∧ v p1 = false ∧ ρ.Agrees v := by
    intro v hv
    have hagr := (Finset.mem_filter.mp hv).2
    refine ⟨hagr p0 false (by simp [ρ']), hagr p1 false (by simp [ρ']), fun q b hqb => ?_⟩
    have hne0 : q ≠ p0 := fun h => by subst h; rw [hqb] at hp0_none; cases hp0_none
    have hne1 : q ≠ p1 := fun h => by subst h; rw [hqb] at hp1_none; cases hp1_none
    exact hagr q b (by simp [ρ', hne0, hne1, hqb])
  have hmap_le : S0.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn mapFn ?_ ?_
    · intro v hv
      obtain ⟨hv0, hv1, hagr⟩ := hS0_vals v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [mapFn]
      split_ifs with heq
      · exact ⟨hagr, heq⟩
      · constructor
        · intro q b hqb
          have hne0 : q ≠ p0 := fun h => by subst h; rw [hqb] at hp0_none; cases hp0_none
          have hne1 : q ≠ p1 := fun h => by subst h; rw [hqb] at hp1_none; cases hp1_none
          rw [Function.update_of_ne hne1, Function.update_of_ne hne0]
          exact hagr q b hqb
        · rw [innerProdPred_flip_pair i₀ v hv0 hv1]
          cases hfv : innerProdPred k v <;> cases ht : t <;> simp_all
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨hv10, hv11, _⟩ := hS0_vals v₁ hv₁
      obtain ⟨hv20, hv21, _⟩ := hS0_vals v₂ hv₂
      have hp0_eq : mapFn v₁ p0 = mapFn v₂ p0 := congrFun heq p0
      dsimp only [mapFn] at heq hp0_eq
      split_ifs at heq hp0_eq with h1 h2
      · exact heq
      · have htrue : Function.update (Function.update v₂ p0 true) p1 true p0 = true := by
          rw [Function.update_of_ne hp01, Function.update_self]
        rw [hv10, htrue] at hp0_eq
        cases hp0_eq
      · have htrue : Function.update (Function.update v₁ p0 true) p1 true p0 = true := by
          rw [Function.update_of_ne hp01, Function.update_self]
        rw [htrue, hv20] at hp0_eq
        cases hp0_eq
      · funext q
        by_cases hq0 : q = p0
        · subst hq0; rw [hv10, hv20]
        · by_cases hq1 : q = p1
          · subst hq1; rw [hv11, hv21]
          · have hq := congrFun heq q
            simpa [hq0, hq1] using hq
  have hpow : 4 * 2 ^ (2 * k - (ρ.size + 2)) = 2 ^ (2 * k - ρ.size) := by
    have hsplit : 2 * k - ρ.size = (2 * k - (ρ.size + 2)) + 2 := by omega
    rw [hsplit, Nat.pow_add]
    ring
  have hnat : 2 ^ (2 * k - ρ.size) ≤ 4 * A.card := by
    calc 2 ^ (2 * k - ρ.size) = 4 * 2 ^ (2 * k - (ρ.size + 2)) := hpow.symm
      _ = 4 * S0.card := by rw [← hS0_card]
      _ ≤ 4 * A.card := Nat.mul_le_mul_left 4 hmap_le
  have hrat : (2 ^ (2 * k - ρ.size) : ℚ) ≤ 4 * (A.card : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- Sharpness of `(1/4, k - 1)`-balance for `IP`: fixing all `k` left variables to `false`
forces `innerProdPred k ≡ false`, refuting `(δ, k)`-balance for every `0 < δ`. -/
theorem innerProdPred_not_balanced_at_half (k : Nat) (δ : ℚ) (hδ : 0 < δ) :
    ¬ IsBalancedPred (innerProdPred k) δ k := by
  intro hbal
  let ρ : PartialAssign (2 * k) := fun p => if p.val % 2 = 0 then some false else none
  have hsupp_sub :
      ρ.supp ⊆ Finset.univ.image (fun i : Fin k => (⟨2 * i.val, by omega⟩ : Fin (2 * k))) := by
    intro p hp
    rw [PartialAssign.mem_supp] at hp
    dsimp only [ρ] at hp
    split_ifs at hp with hev
    · have hp_lt : p.val < 2 * k := p.isLt
      exact Finset.mem_image.mpr
        ⟨⟨p.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · cases hp
  have hsize : ρ.size ≤ k := by
    change ρ.supp.card ≤ k
    calc ρ.supp.card ≤ (Finset.univ.image fun i : Fin k =>
            (⟨2 * i.val, by omega⟩ : Fin (2 * k))).card := Finset.card_le_card hsupp_sub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  have hzero : (Finset.univ.filter fun v : Fin (2 * k) → Bool =>
      ρ.Agrees v ∧ innerProdPred k v = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hpair
    have hagr := hpair.1
    have hv_even : ∀ i : Fin k, v ⟨2 * i.val, by omega⟩ = false := by
      intro i
      apply hagr ⟨2 * i.val, by omega⟩ false
      simp [ρ]
    have hfalse : ∀ l : List (Fin k),
        l.foldl (fun acc i => xor acc (v ⟨2 * i.val, by omega⟩ &&
          v ⟨2 * i.val + 1, by omega⟩)) false = false := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.foldl_cons, hv_even a, Bool.false_and, Bool.xor_false]
          exact ih
    have htv := hpair.2
    dsimp only [innerProdPred] at htv
    rw [hfalse (List.finRange k)] at htv
    cases htv
  have hpos : (0 : ℚ) < δ * (2 ^ (2 * k - ρ.size) : ℚ) := by positivity
  have hle := hbal ρ hsize true
  rw [hzero] at hle
  norm_num at hle
  linarith

private theorem choose_mul_sub_eq_choose_succ_mul (M i : Nat) :
    Nat.choose M i * (M - i) = Nat.choose M (i + 1) * (i + 1) := by
  induction M generalizing i with
  | zero =>
      cases i with
      | zero => simp [Nat.choose]
      | succ i' => simp [Nat.choose]
  | succ M' ihM =>
      cases i with
      | zero => simp [Nat.choose]; omega
      | succ i' =>
          by_cases hle : i' + 1 ≤ M'
          · have h1 := PNP.ABSRWGenerator.choose_succ_mul_succ M' (i' + 1)
            have h2 := PNP.ABSRWGenerator.choose_succ_mul_succ M' i'
            have hc := Nat.choose_succ_succ M' i'
            have hsub : M' + 1 - (i' + 1) = M' - i' := by omega
            rw [hsub]
            have ih1 := ihM (i' + 1)
            have ih0 := ihM i'
            have hc2 := Nat.choose_succ_succ M' (i' + 1)
            have hsub2 : M' - (i' + 1) + 1 = M' - i' := by omega
            nlinarith
          · rcases eq_or_lt_of_le (by omega : M' ≤ i') with rfl | hgt
            · have hz : Nat.choose (M' + 1) (M' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              rw [hz, Nat.sub_self]
              simp
            · have hz1 : Nat.choose (M' + 1) (i' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hz2 : Nat.choose (M' + 1) (i' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              rw [hz1, hz2]
              simp

private theorem choose_tail_sum_le (M q : Nat) (hq : 4 * q ≤ M) :
    ((List.range (q + 1)).map (fun i => Nat.choose M i)).sum ≤ 2 * Nat.choose M q := by
  have hstep : ∀ i : Nat, i < q → 3 * Nat.choose M i ≤ Nat.choose M (i + 1) := by
    intro i hi
    have hrel := choose_mul_sub_eq_choose_succ_mul M i
    have h3i : 3 * (i + 1) ≤ M - i := by omega
    have hmul1 : 3 * (i + 1) * Nat.choose M i ≤ (M - i) * Nat.choose M i :=
      Nat.mul_le_mul_right _ h3i
    have hmul2 : (M - i) * Nat.choose M i = Nat.choose M (i + 1) * (i + 1) := by
      rw [Nat.mul_comm, hrel]
    rw [hmul2] at hmul1
    have hmul3 : (3 * Nat.choose M i) * (i + 1) ≤ Nat.choose M (i + 1) * (i + 1) := by
      calc (3 * Nat.choose M i) * (i + 1) = 3 * (i + 1) * Nat.choose M i := by ring
        _ ≤ Nat.choose M (i + 1) * (i + 1) := hmul1
    exact Nat.le_of_mul_le_mul_right hmul3 (Nat.succ_pos i)
  have hgen : ∀ k : Nat, k ≤ q →
      2 * ((List.range (k + 1)).map (fun i => Nat.choose M i)).sum ≤ 3 * Nat.choose M k := by
    intro k hk
    induction k with
    | zero => simp [List.range_succ, Nat.choose]
    | succ k ih =>
        have hk_le : k ≤ q := by omega
        have hk_lt : k < q := by omega
        have ih' := ih hk_le
        have hst := hstep k hk_lt
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        omega
  have hq_le := hgen q (le_refl q)
  omega

private theorem choose_quarter_le_thirteen_pow (M q : Nat) (hM : 40 ≤ M) (hq : q = M / 4) :
    Nat.choose M q ≤ 13 ^ q := by
  have hq10 : 10 ≤ q := by omega
  have h3M : 3 * M ≤ 13 * q := by omega
  have hbase := choose_mul_self_pow_le M q
  have h1 : Nat.choose M q * q ^ q ≤ (13 * q) ^ q :=
    le_trans hbase (Nat.pow_le_pow_left h3M q)
  rw [Nat.mul_pow] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))

private theorem sixteen_pow_ge_two_pow_quarter_mul_thirteen_pow (q : Nat) :
    2 ^ (q / 4) * 13 ^ q ≤ 16 ^ q := by
  have h4 : 2 * 13 ^ 4 ≤ 16 ^ 4 := by decide
  have hr : ∃ m r : Nat, q = 4 * m + r ∧ r < 4 :=
    ⟨q / 4, q % 4, (Nat.div_add_mod q 4).symm, Nat.mod_lt q (by decide)⟩
  obtain ⟨m, r, hq, hr_lt⟩ := hr
  have hdiv : q / 4 = m := by rw [hq]; omega
  rw [hdiv, hq, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have hm : 2 ^ m * (13 ^ 4) ^ m ≤ (16 ^ 4) ^ m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h4 m
  have hrp : 13 ^ r ≤ 16 ^ r := Nat.pow_le_pow_left (by decide) r
  calc 2 ^ m * ((13 ^ 4) ^ m * 13 ^ r) = (2 ^ m * (13 ^ 4) ^ m) * 13 ^ r := by ring
    _ ≤ (16 ^ 4) ^ m * 16 ^ r := Nat.mul_le_mul hm hrp

private theorem two_mul_sq_succ_le_pow (k : Nat) (hk : 16 ≤ k) :
    2 * (k + 1) ^ 2 + 2 ≤ 2 ^ (k - 4) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hk with heq | hgt
      · have h16 : k + 1 = 16 := by omega
        rw [h16]; decide
      · have hk16 : 16 ≤ k := by omega
        have ih' := ih hk16
        have hpow : k + 1 - 4 = (k - 4) + 1 := by omega
        calc 2 * (k + 1 + 1) ^ 2 + 2
            ≤ 2 * (2 * (k + 1) ^ 2 + 2) := by nlinarith
          _ ≤ 2 * 2 ^ (k - 4) := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (k + 1 - 4) := by
            rw [hpow, Nat.pow_succ 2 (k - 4), Nat.mul_comm]

/-- **Finite `Lemma 30` / `Lemma A.4` Existence (`exists_balanced_pred_finite`):**
For every `d ≥ 256`, there exists a Boolean predicate `f : (Fin d → Bool) → Bool` which is
`(1/4, d - Nat.sqrt d)`-balanced (proved via pure `Nat` finite binomial counting over all
`2 ^ 2 ^ d` predicates and all `3 ^ d` partial assignments). -/
theorem exists_balanced_pred_finite (d : Nat) (hd : 256 ≤ d) :
    ∃ f : (Fin d → Bool) → Bool, IsBalancedPred f (1 / 4 : ℚ) (d - Nat.sqrt d) := by
  let F := (Fin d → Bool) → Bool
  let kMax := d - Nat.sqrt d
  let badPred : PartialAssign d → Bool → F → Bool := fun ρ b f =>
    decide ((Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = b).card <
      (2 ^ (d - ρ.size) + 3) / 4)
  let smallRhos : Finset (PartialAssign d) := Finset.univ.filter fun ρ => ρ.size ≤ kMax
  let badAll : Finset F :=
    (smallRhos ×ˢ (Finset.univ : Finset Bool)).biUnion fun p =>
      Finset.univ.filter fun f : F => badPred p.1 p.2 f = true
  have hperPair : ∀ ρ ∈ smallRhos, ∀ b : Bool,
      (Finset.univ.filter fun f : F => badPred ρ b f = true).card ≤
        2 ^ (2 ^ d - 2 ^ (d - ρ.size)) *
          (2 * Nat.choose (2 ^ (d - ρ.size)) (2 ^ (d - ρ.size) / 4)) := by
    intro ρ hρ b
    let S : Finset (Fin d → Bool) := Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v
    have hS : S.card = 2 ^ (d - ρ.size) := card_agrees_eq ρ
    let M := S.card
    have hM_le : M ≤ 2 ^ d := by
      simpa [M] using Finset.card_filter_le (Finset.univ : Finset (Fin d → Bool)) _
    have hsqrt_le : Nat.sqrt d ≤ d := Nat.sqrt_le_self d
    have hM_ge : 2 ^ (Nat.sqrt d) ≤ M := by
      have hsz : ρ.size ≤ d - Nat.sqrt d := (Finset.mem_filter.mp hρ).2
      dsimp only [M]
      rw [hS]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht16 : 16 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
    have hM40 : 40 ≤ M := by
      have h216 : 2 ^ 16 ≤ 2 ^ Nat.sqrt d := Nat.pow_le_pow_right (by decide) ht16
      have h65536 : 40 ≤ 2 ^ 16 := by decide
      omega
    let q := M / 4
    have hbad_lt_eq : ∀ f : F, badPred ρ b f = true →
        (S.filter fun v => f v = b).card ≤ q := by
      intro f hbp
      dsimp only [badPred, S] at hbp
      have hfilt : (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = b) =
          (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v).filter fun v => f v = b := by
        ext v; simp [and_assoc]
      rw [hfilt, decide_eq_true_eq, ← hS] at hbp
      change (S.filter fun v => f v = b).card < (S.card + 3) / 4 at hbp
      change (S.filter fun v => f v = b).card ≤ S.card / 4
      omega
    let levelSet (i : Nat) : Finset F :=
      Finset.univ.filter fun f : F => (S.filter fun v => f v = b).card = i
    have hsub_union : (Finset.univ.filter fun f : F => badPred ρ b f = true) ⊆
        (Finset.range (q + 1)).biUnion levelSet := by
      intro f hf
      have hle := hbad_lt_eq f (Finset.mem_filter.mp hf).2
      exact Finset.mem_biUnion.mpr ⟨(S.filter fun v => f v = b).card,
        Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hlevel_card : ∀ i : Nat,
        (levelSet i).card = 2 ^ (2 ^ d - M) * Nat.choose M i := by
      intro i
      let T : Type := (S.powersetCard i) × (({ v : Fin d → Bool // v ∉ S }) → Bool)
      let e : { f : F // f ∈ levelSet i } ≃ T := {
        toFun := fun ⟨f, hf⟩ =>
          ⟨⟨S.filter fun v => f v = b, Finset.mem_powersetCard.mpr
            ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hf).2⟩⟩,
            fun v => f v.1⟩
        invFun := fun ⟨⟨A, hA⟩, g⟩ =>
          ⟨fun v => if hv : v ∈ S then (if v ∈ A then b else !b) else g ⟨v, hv⟩, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hfeq : (S.filter fun v => (if hv : v ∈ S then (if v ∈ A then b else !b) else
                g ⟨v, hv⟩) = b) = A := by
              ext v
              simp only [Finset.mem_filter]
              by_cases hv : v ∈ S
              · simp only [hv, ↓reduceDIte]
                by_cases hva : v ∈ A
                · simp [hva, (Finset.mem_powersetCard.mp hA).1 hva]
                · simp [hva]
              · exact ⟨fun h => False.elim (hv h.1),
                  fun ha => False.elim (hv ((Finset.mem_powersetCard.mp hA).1 ha))⟩
            rw [hfeq]
            exact (Finset.mem_powersetCard.mp hA).2⟩
        left_inv := by
          intro ⟨f, _⟩
          ext v
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte, Finset.mem_filter]
            by_cases hfb : f v = b
            · simp [hv, hfb]
            · have hnot : f v ≠ b := hfb
              simp only [Finset.mem_univ, true_and] at *
              simp only [hv, hnot, and_false, ↓reduceIte]
              cases hfv : f v <;> cases hb : b <;> simp_all
          · simp [hv]
        right_inv := by
          intro ⟨⟨A, hA⟩, g⟩
          dsimp only
          refine Prod.ext (Subtype.ext ?_) ?_
          · ext v
            simp only [Finset.mem_filter]
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceDIte]
              by_cases hva : v ∈ A
              · simp [hva, (Finset.mem_powersetCard.mp hA).1 hva]
              · simp [hva]
            · exact ⟨fun h => False.elim (hv h.1),
                fun ha => False.elim (hv ((Finset.mem_powersetCard.mp hA).1 ha))⟩
          · funext ⟨v, hv⟩
            simp [hv]
      }
      have hc1 : (levelSet i).card = Fintype.card { f : F // f ∈ levelSet i } :=
        (Fintype.card_coe (levelSet i)).symm
      have hc2 : Fintype.card T = Nat.choose M i * 2 ^ (2 ^ d - M) := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
        change Nat.choose M i * 2 ^ (Fintype.card (Fin d → Bool) - Fintype.card { x // x ∈ S }) =
          Nat.choose M i * 2 ^ (2 ^ d - M)
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hc1, Fintype.card_congr e, hc2, Nat.mul_comm]
    have hsum_le : (Finset.univ.filter fun f : F => badPred ρ b f = true).card ≤
        ((List.range (q + 1)).map fun i => 2 ^ (2 ^ d - M) * Nat.choose M i).sum := by
      refine le_trans (Finset.card_le_card hsub_union) ?_
      refine le_trans Finset.card_biUnion_le ?_
      have hsum_eq : (∑ i ∈ Finset.range (q + 1), (levelSet i).card) =
          ((List.range (q + 1)).map fun i => 2 ^ (2 ^ d - M) * Nat.choose M i).sum := by
        have hlist : ∀ n : Nat, (∑ i ∈ Finset.range n, (levelSet i).card) =
            ((List.range n).map fun i => 2 ^ (2 ^ d - M) * Nat.choose M i).sum := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
              rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton, ihn, hlevel_card]
        exact hlist (q + 1)
      exact le_of_eq hsum_eq
    have hpull : ((List.range (q + 1)).map fun i => 2 ^ (2 ^ d - M) * Nat.choose M i).sum =
        2 ^ (2 ^ d - M) * ((List.range (q + 1)).map fun i => Nat.choose M i).sum := by
      clear hsum_le hsub_union
      induction List.range (q + 1) with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.mul_add]
    rw [hpull] at hsum_le
    have htail := choose_tail_sum_le M q (Nat.mul_div_le M 4)
    have hfin := le_trans hsum_le (Nat.mul_le_mul_left (2 ^ (2 ^ d - M)) htail)
    simpa [M, q, hS] using hfin
  have hbad_lt : badAll.card < Fintype.card F := by
    have hF_card : Fintype.card F = 2 ^ (2 ^ d) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hF_card]
    have hpair_bound : ∀ p ∈ smallRhos ×ˢ (Finset.univ : Finset Bool),
        (Finset.univ.filter fun f : F => badPred p.1 p.2 f = true).card * (2 * 3 ^ d) <
          2 ^ (2 ^ d) := by
      intro p hp
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
      have hsz : p.1.size ≤ d - Nat.sqrt d := (Finset.mem_filter.mp hp1).2
      let M := 2 ^ (d - p.1.size)
      let q := M / 4
      have ht16 : 16 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
      have hsqrt_le : Nat.sqrt d ≤ d := Nat.sqrt_le_self d
      have hM_ge : 2 ^ (Nat.sqrt d) ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
      have hM_le : M ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.sub_le d p.1.size)
      have hM40 : 40 ≤ M := by
        have h216 : 2 ^ 16 ≤ 2 ^ Nat.sqrt d := Nat.pow_le_pow_right (by decide) ht16
        have h65536 : 40 ≤ 2 ^ 16 := by decide
        omega
      have h1 := hperPair p.1 hp1 p.2
      have h13 : Nat.choose M q ≤ 13 ^ q := choose_quarter_le_thirteen_pow M q hM40 rfl
      have hq_exp : 2 * d + 2 < q / 4 := by
        have hlt_sq : d < (Nat.sqrt d + 1) ^ 2 := by
          simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt d
        have h2d : 2 * d + 2 < 2 * (Nat.sqrt d + 1) ^ 2 + 2 := by omega
        have hpow_le : 2 ^ (Nat.sqrt d - 4) ≤ q / 4 := by
          have h16 : 16 * 2 ^ (Nat.sqrt d - 4) = 2 ^ (Nat.sqrt d) := by
            have heq : 4 + (Nat.sqrt d - 4) = Nat.sqrt d := by omega
            calc 16 * 2 ^ (Nat.sqrt d - 4) = 2 ^ 4 * 2 ^ (Nat.sqrt d - 4) := by norm_num
              _ = 2 ^ (4 + (Nat.sqrt d - 4)) := (Nat.pow_add 2 4 _).symm
              _ = 2 ^ Nat.sqrt d := by rw [heq]
          have hdiv : q / 4 = M / 16 := by dsimp only [q]; omega
          rw [hdiv]
          have h16M : 16 * 2 ^ (Nat.sqrt d - 4) ≤ M := by rw [h16]; exact hM_ge
          exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by simpa [Nat.mul_comm] using h16M)
        exact lt_of_lt_of_le (lt_of_lt_of_le h2d (two_mul_sq_succ_le_pow (Nat.sqrt d) ht16)) hpow_le
      have hpow_cmp : 4 * 3 ^ d < 2 ^ (q / 4) := by
        have h34 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
        have h42 : 4 ^ d = 2 ^ (2 * d) := by
          rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
        have h22 : 4 * 3 ^ d ≤ 2 ^ (2 * d + 2) := by
          calc 4 * 3 ^ d ≤ 4 * 4 ^ d := Nat.mul_le_mul_left 4 h34
            _ = 2 ^ 2 * 2 ^ (2 * d) := by rw [h42]; rfl
            _ = 2 ^ (2 * d + 2) := by rw [← Nat.pow_add]; ring_nf
        exact lt_of_le_of_lt h22 (Nat.pow_lt_pow_right (by decide) hq_exp)
      have h16M : 16 ^ q ≤ 2 ^ M := by
        rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsplitM : 2 ^ (2 ^ d - M) * 2 ^ M = 2 ^ (2 ^ d) := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hM_le]
      have h13_pos : 0 < 13 ^ q := Nat.pow_pos (by decide)
      have hstrict : 4 * 3 ^ d * 13 ^ q < 16 ^ q :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpow_cmp h13_pos)
          (sixteen_pow_ge_two_pow_quarter_mul_thirteen_pow q)
      have hstrict2 : 2 ^ (2 ^ d - M) * (4 * 3 ^ d * 13 ^ q) < 2 ^ (2 ^ d) := by
        calc 2 ^ (2 ^ d - M) * (4 * 3 ^ d * 13 ^ q)
            < 2 ^ (2 ^ d - M) * 16 ^ q :=
              Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide))
          _ ≤ 2 ^ (2 ^ d - M) * 2 ^ M := Nat.mul_le_mul_left _ h16M
          _ = 2 ^ (2 ^ d) := hsplitM
      have hmul_le : (Finset.univ.filter fun f : F => badPred p.1 p.2 f = true).card * (2 * 3 ^ d) ≤
          2 ^ (2 ^ d - M) * (4 * 3 ^ d * 13 ^ q) := by
        have hle2 := Nat.mul_le_mul_left (2 ^ (2 ^ d - M)) (Nat.mul_le_mul_left 2 h13)
        have h2 := le_trans h1 hle2
        calc (Finset.univ.filter fun f : F => badPred p.1 p.2 f = true).card * (2 * 3 ^ d)
            ≤ (2 ^ (2 ^ d - M) * (2 * 13 ^ q)) * (2 * 3 ^ d) :=
              Nat.mul_le_mul_right _ h2
          _ = 2 ^ (2 ^ d - M) * (4 * 3 ^ d * 13 ^ q) := by ring
      exact lt_of_le_of_lt hmul_le hstrict2
    have hprod_le : (smallRhos ×ˢ (Finset.univ : Finset Bool)).card ≤ 2 * 3 ^ d := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have hrhos : smallRhos.card ≤ 3 ^ d := by
        calc smallRhos.card ≤ Fintype.card (PartialAssign d) := Finset.card_le_univ _
          _ = 3 ^ d := by rw [Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
      omega
    have hprod_ne : (smallRhos ×ˢ (Finset.univ : Finset Bool)).Nonempty := by
      refine ⟨(PartialAssign.empty d, false), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsz0 : (PartialAssign.empty d).size = 0 := by
        dsimp only [PartialAssign.size, PartialAssign.supp]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hp
        simp [PartialAssign.empty] at hp
      rw [hsz0]
      exact Nat.zero_le _
    have hsum_mul : badAll.card * (2 * 3 ^ d) < (2 * 3 ^ d) * 2 ^ (2 ^ d) := by
      have h1 : badAll.card ≤
          ∑ p ∈ smallRhos ×ˢ (Finset.univ : Finset Bool),
            (Finset.univ.filter fun f : F => badPred p.1 p.2 f = true).card :=
        Finset.card_biUnion_le
      have h2 := Nat.mul_le_mul_right (2 * 3 ^ d) h1
      rw [Finset.sum_mul] at h2
      have h3 : (∑ p ∈ smallRhos ×ˢ (Finset.univ : Finset Bool),
          (Finset.univ.filter fun f : F => badPred p.1 p.2 f = true).card * (2 * 3 ^ d)) <
          ∑ _p ∈ smallRhos ×ˢ (Finset.univ : Finset Bool), 2 ^ (2 ^ d) :=
        Finset.sum_lt_sum_of_nonempty hprod_ne hpair_bound
      rw [Finset.sum_const, smul_eq_mul] at h3
      have h4 : (smallRhos ×ˢ (Finset.univ : Finset Bool)).card * 2 ^ (2 ^ d) ≤
          (2 * 3 ^ d) * 2 ^ (2 ^ d) :=
        Nat.mul_le_mul_right _ hprod_le
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 h4)
    have hpos3 : 0 < 2 * 3 ^ d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2 * 3 ^ d)] at hsum_mul
    exact Nat.lt_of_mul_lt_mul_right hsum_mul
  have hdiff_ne : (Finset.univ \ badAll : Finset F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hsub : (Finset.univ : Finset F) ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hem
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨f, hf⟩ := hdiff_ne
  have hf_not_bad : f ∉ badAll := (Finset.mem_sdiff.mp hf).2
  refine ⟨f, fun ρ hρ b => ?_⟩
  have hmem_prod : (ρ, b) ∈ smallRhos ×ˢ (Finset.univ : Finset Bool) :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, Finset.mem_univ _⟩
  have hnot_filt : f ∉ Finset.univ.filter (fun g : F => badPred ρ b g = true) := by
    intro hmem
    exact hf_not_bad (Finset.mem_biUnion.mpr ⟨(ρ, b), hmem_prod, hmem⟩)
  have hbp : badPred ρ b f = false := by
    by_contra hne
    have ht : badPred ρ b f = true := Bool.eq_true_of_not_eq_false hne
    exact hnot_filt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have hge_nat : (2 ^ (d - ρ.size) + 3) / 4 ≤
      (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = b).card := by
    dsimp only [badPred] at hbp
    rw [decide_eq_false_iff_not] at hbp
    omega
  have hge_q : ((2 ^ (d - ρ.size) : ℚ)) ≤
      4 * ((Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = b).card : ℚ) := by
    have hnat : 2 ^ (d - ρ.size) ≤
        4 * (Finset.univ.filter fun v : Fin d → Bool => ρ.Agrees v ∧ f v = b).card := by omega
    exact_mod_cast hnat
  linarith

/-! ## Section 3: Functional Encoding `PRG_{G,f,b}`, Proof Restriction, and `Remark 10` -/

/-- Type of all local Boolean functions over `G`: functions `g : Assignment n → Bool` depending
only on `varsOf G i` for some output vertex `i : Fin m`. -/
abbrev LocalFn {m n d : Nat} (G : BipartiteGenGraph m n d) : Type :=
  { g : Assignment n → Bool // ∃ i : Fin m, DependsOnlyOn G g i }

/-- Canonical equivalence indexing all local Boolean functions `LocalFn G` by `Fin N`. -/
noncomputable def localVarEquiv {m n d : Nat} (G : BipartiteGenGraph m n d) :
    LocalFn G ≃ Fin (Fintype.card (LocalFn G)) :=
  Fintype.equivFin (LocalFn G)

/-- Total number of local extension variables `y_g` in `PRG_{G,f,b}`. -/
noncomputable def localVarCard {m n d : Nat} (G : BipartiteGenGraph m n d) : Nat :=
  Fintype.card (LocalFn G)

/-- Recover the underlying Boolean function `g : Assignment n → Bool` of variable `v`. -/
noncomputable def varToFn {m n d : Nat} (G : BipartiteGenGraph m n d)
    (v : Fin (localVarCard G)) : Assignment n → Bool :=
  ((localVarEquiv G).symm v).1

/-- Every indexed local variable `v : Fin (localVarCard G)` depends on `varsOf G i` for some
output vertex `i`. -/
theorem varToFn_local {m n d : Nat} (G : BipartiteGenGraph m n d) (v : Fin (localVarCard G)) :
    ∃ i : Fin m, DependsOnlyOn G (varToFn G v) i :=
  ((localVarEquiv G).symm v).2

/-- Encode any local Boolean function `g` with locality witness `hg` into its variable index
`Fin (localVarCard G)`. -/
noncomputable def fnToVar {m n d : Nat} (G : BipartiteGenGraph m n d)
    (g : Assignment n → Bool) (hg : ∃ i : Fin m, DependsOnlyOn G g i) :
    Fin (localVarCard G) :=
  localVarEquiv G ⟨g, hg⟩

/-- Round-trip: `varToFn G (fnToVar G g hg) = g`. -/
@[simp] theorem varToFn_fnToVar {m n d : Nat} (G : BipartiteGenGraph m n d)
    (g : Assignment n → Bool) (hg : ∃ i : Fin m, DependsOnlyOn G g i) :
    varToFn G (fnToVar G g hg) = g := by
  dsimp only [varToFn, fnToVar]
  exact congrArg Subtype.val ((localVarEquiv G).symm_apply_apply ⟨g, hg⟩)

/-- Normal total assignment `x^y` assigning `y_g ↦ g(x)` for every local function `g`. -/
noncomputable def normalAssign {m n d : Nat} (G : BipartiteGenGraph m n d)
    (x : Assignment n) : Assignment (localVarCard G) :=
  fun v => varToFn G v x

/-- Evaluate a literal `l = y_g^c` under normal assignment `x^y`: true iff `g(x) = c`. -/
@[simp] theorem lit_eval_normalAssign {m n d : Nat} (G : BipartiteGenGraph m n d)
    (x : Assignment n) (l : Lit (localVarCard G)) :
    l.eval (normalAssign G x) = (varToFn G l.var x == l.sign) := rfl

/-- Constant evaluation of literal `l = y_g^c` under partial `x`-assignment `ρ`:
returns `some true` iff `g|_ρ ≡ c`, `some false` iff `g|_ρ ≡ !c`, and `none` when `g|_ρ` is
non-constant. -/
noncomputable def litEvalConstUnder {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (l : Lit (localVarCard G)) : Option Bool :=
  if ∀ x : Assignment n, restrictFn ρ (varToFn G l.var) x = l.sign then some true
  else if ∀ x : Assignment n, restrictFn ρ (varToFn G l.var) x = !l.sign then some false
  else none

/-- Predicate asserting that literal `l` is constantly satisfied (`some true`) by `ρ^y`. -/
noncomputable def clauseIsKilledBy {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) : Bool :=
  c.any fun l => decide (litEvalConstUnder G ρ l = some true)

/-- `clauseIsKilledBy G ρ c = true` iff some literal `l ∈ c` evaluates to `l.sign` on all `ρ.apply x`. -/
theorem clauseIsKilledBy_eq_true_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) :
    clauseIsKilledBy G ρ c = true ↔
      ∃ l ∈ c, ∀ x : Assignment n, restrictFn ρ (varToFn G l.var) x = l.sign := by
  simp only [clauseIsKilledBy, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hconst⟩
    refine ⟨l, hl, ?_⟩
    dsimp only [litEvalConstUnder] at hconst
    split_ifs at hconst with h1 h2
    · exact h1
    · cases hconst
  · rintro ⟨l, hl, hall⟩
    refine ⟨l, hl, ?_⟩
    dsimp only [litEvalConstUnder]
    simp [hall]

/-- `clauseIsKilledBy G ρ c = false` (Sokolov's `c|_{ρ^y} ≢ 1`) means every literal `l ∈ c`
has at least one falsifying extension `ρ.apply x`. -/
theorem clauseIsKilledBy_eq_false_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) :
    clauseIsKilledBy G ρ c = false ↔
      ∀ l ∈ c, ∃ x : Assignment n, restrictFn ρ (varToFn G l.var) x ≠ l.sign := by
  rw [Bool.eq_false_iff, ne_eq, clauseIsKilledBy_eq_true_iff]
  push Not
  rfl

/-- Applying `litEvalConstUnder` to `substLit` preserves `false` constant evaluations. -/
theorem litEvalConstUnder_eq_false_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (l : Lit (localVarCard G)) :
    litEvalConstUnder G ρ l = some false ↔
      ∀ x : Assignment n, restrictFn ρ (varToFn G l.var) x = !l.sign := by
  dsimp only [litEvalConstUnder]
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h'
      have e1 := h1 (fun _ => false)
      have e2 := h' (fun _ => false)
      rw [e1] at e2
      cases hls : l.sign <;> rw [hls] at e2 <;> cases e2
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), fun h => False.elim (h2 h)⟩

/-- If `σ.Extends ρ` and `c` is not killed by `σ`, then `c` is not killed by `ρ`. -/
theorem clauseIsKilledBy_eq_false_of_extends {m n d : Nat} (G : BipartiteGenGraph m n d)
    {σ ρ : PartialAssign n} (hExt : σ.Extends ρ) {c : Clause (localVarCard G)}
    (hc : clauseIsKilledBy G σ c = false) :
    clauseIsKilledBy G ρ c = false := by
  rw [clauseIsKilledBy_eq_false_iff] at hc ⊢
  intro l hl
  obtain ⟨x, hx⟩ := hc l hl
  refine ⟨σ.apply x, fun heq => hx ?_⟩
  dsimp only [restrictFn] at heq ⊢
  rw [PartialAssign.apply_extends_cancel hExt x] at heq
  exact heq

/-- Substitute partial `x`-assignment `ρ` into literal `l = y_g^c`, producing `y_{g|_ρ}^c`. -/
noncomputable def substLit {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (l : Lit (localVarCard G)) : Lit (localVarCard G) :=
  ⟨fnToVar G (restrictFn ρ (varToFn G l.var)) (by
    obtain ⟨i, hi⟩ := varToFn_local G l.var
    exact ⟨i, dependsOnlyOn_restrictFn G hi ρ⟩), l.sign⟩

/-- Apply normal restriction `ρ^y` to a surviving clause `c`: drop literals that evaluate
constantly to `false` under `ρ`, replace each remaining literal `y_g^c` with `y_{g|_ρ}^c`, and
deduplicate. -/
noncomputable def substClause {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) : Clause (localVarCard G) :=
  dedupLits ((c.filter fun l => decide (litEvalConstUnder G ρ l ≠ some false)).map (substLit G ρ))

/-- `substClause G ρ c` is always duplicate-free. -/
theorem substClause_nodup {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) :
    (substClause G ρ c).Nodup :=
  nodup_dedupLits _

/-- `substClause G ρ c` never exceeds `c.length`. -/
theorem substClause_length_le {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) :
    (substClause G ρ c).length ≤ c.length := by
  dsimp only [substClause]
  exact le_trans (length_dedupLits_le _)
    (by rw [List.length_map]; exact List.length_filter_le _ _)

/-- Membership characterization for `substClause G ρ c`. -/
theorem mem_substClause_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) (c : Clause (localVarCard G)) (l' : Lit (localVarCard G)) :
    l' ∈ substClause G ρ c ↔
      ∃ l ∈ c, litEvalConstUnder G ρ l ≠ some false ∧ substLit G ρ l = l' := by
  dsimp only [substClause]
  rw [mem_dedupLits, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hlc, hne⟩ := List.mem_filter.mp hl
    exact ⟨l, hlc, of_decide_eq_true hne, rfl⟩
  · rintro ⟨l, hlc, hne, rfl⟩
    exact ⟨l, List.mem_filter.mpr ⟨hlc, decide_eq_true hne⟩, rfl⟩

/-- `substClause G ρ [] = []`. -/
@[simp] theorem substClause_nil {m n d : Nat} (G : BipartiteGenGraph m n d)
    (ρ : PartialAssign n) : substClause G ρ [] = [] := by
  simp [substClause, dedupLits]

/-- Normal evaluation invariance: on any `x` agreeing with `ρ`, `substClause G ρ c` evaluates
identically to `c` under `normalAssign G x` whenever `clauseIsKilledBy G ρ c = false`. -/
theorem eval_substClause_normalAssign {m n d : Nat} (G : BipartiteGenGraph m n d)
    {ρ : PartialAssign n} {c : Clause (localVarCard G)} {x : Assignment n}
    (hagr : ρ.Agrees x) (_hk : clauseIsKilledBy G ρ c = false) :
    Clause.eval (substClause G ρ c) (normalAssign G x) = Clause.eval c (normalAssign G x) := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff,
    PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l', hl', hev⟩
    obtain ⟨l, hl, _, rfl⟩ := (mem_substClause_iff G ρ c l').mp hl'
    refine ⟨l, hl, ?_⟩
    dsimp only [Lit.eval, normalAssign, substLit] at hev ⊢
    rw [varToFn_fnToVar] at hev
    dsimp only [restrictFn] at hev
    rw [PartialAssign.apply_eq_self hagr] at hev
    exact hev
  · rintro ⟨l, hl, hev⟩
    have hnf : litEvalConstUnder G ρ l ≠ some false := by
      intro hbad
      have hff := (litEvalConstUnder_eq_false_iff G ρ l).mp hbad x
      dsimp only [restrictFn] at hff
      rw [PartialAssign.apply_eq_self hagr] at hff
      dsimp only [Lit.eval, normalAssign] at hev
      rw [hff] at hev
      cases hls : l.sign <;> rw [hls] at hev <;> cases hev
    refine ⟨substLit G ρ l, (mem_substClause_iff G ρ c _).mpr ⟨l, hl, hnf, rfl⟩, ?_⟩
    dsimp only [Lit.eval, normalAssign, substLit] at hev ⊢
    rw [varToFn_fnToVar]
    dsimp only [restrictFn]
    rw [PartialAssign.apply_eq_self hagr]
    exact hev

/-- Canonical duplicate-free list of all literals over `N` variables. -/
def allLits (N : Nat) : List (Lit N) :=
  (List.finRange N).flatMap fun v => [⟨v, false⟩, ⟨v, true⟩]

/-- Every literal `l : Lit N` belongs to `allLits N`. -/
theorem mem_allLits {N : Nat} (l : Lit N) : l ∈ allLits N := by
  refine List.mem_flatMap.mpr ⟨l.var, List.mem_finRange _, ?_⟩
  rcases l with ⟨v, (_ | _)⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- All literals over `localVarCard G` whose underlying function depends only on `varsOf G i`. -/
noncomputable def localLitsOn {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) :
    List (Lit (localVarCard G)) :=
  (allLits (localVarCard G)).filter fun l => decide (DependsOnlyOn G (varToFn G l.var) i)

/-- **Axiom Condition for `PRG_{G,f,b}` on Output Row `i`:**
clause `c` is duplicate-free of length `≤ 2 ^ 2 ^ d`, every literal in `c` depends only on
`varsOf G i`, and any `x` satisfying `f_i(x|_{N(i)}) = b_i` satisfies `c` under `normalAssign G x`. -/
def IsPRGAxiomForRow {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (i : Fin m) (c : Clause (localVarCard G)) : Prop :=
  c.Nodup ∧ c.length ≤ 2 ^ (2 ^ d) ∧
    (∀ l ∈ c, DependsOnlyOn G (varToFn G l.var) i) ∧
    (∀ x : Assignment n, nwRowEval G f x i = b i → Clause.eval c (normalAssign G x) = true)

/-- **Axiom Condition for `PRG_{G,f,b}`:** `c` is a valid axiom for at least one row `i : Fin m`. -/
def IsPRGAxiom {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (c : Clause (localVarCard G)) : Prop :=
  ∃ i : Fin m, IsPRGAxiomForRow G f b i c

/-- **Full Functional Encoding `PRG_{G,f,b}` (`prgCNF G f b`):**
propositional CNF over all `m · 2^{2^Δ}` local extension variables `y_g`. -/
noncomputable def prgCNF {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    CNF (localVarCard G) :=
  (List.finRange m).flatMap fun i =>
    ((List.range (2 ^ (2 ^ d) + 1)).flatMap fun len => allTuples (localLitsOn G i) len).filter
      fun c => decide (IsPRGAxiomForRow G f b i c)

/-- Exact membership characterization of `prgCNF G f b`. -/
theorem mem_prgCNF_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (c : Clause (localVarCard G)) :
    c ∈ prgCNF G f b ↔ IsPRGAxiom G f b c := by
  dsimp only [prgCNF, IsPRGAxiom]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hci⟩
    exact ⟨i, of_decide_eq_true (List.mem_filter.mp hci).2⟩
  · rintro ⟨i, hax⟩
    refine ⟨i, List.mem_finRange i, List.mem_filter.mpr ⟨?_, decide_eq_true hax⟩⟩
    refine List.mem_flatMap.mpr ⟨c.length, List.mem_range.mpr (Nat.lt_succ_of_le hax.2.1), ?_⟩
    rw [mem_allTuples_iff]
    refine ⟨rfl, fun l hl => ?_⟩
    exact List.mem_filter.mpr ⟨mem_allLits l, decide_eq_true (hax.2.2.1 l hl)⟩

private theorem d_le_two_pow_two_pow (d : Nat) : d ≤ 2 ^ (2 ^ d) := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d < 2 ^ (2 ^ d) := Nat.lt_two_pow_self
  omega

/-- **`Remark 10` (`prgCNF_unsat_iff`):** `PRG_{G,f,b}` is unsatisfiable iff `b ∉ range(NW_{G, f})`. -/
theorem prgCNF_unsat_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    (prgCNF G f b).Unsatisfiable ↔ ¬ InNWRange G f b := by
  constructor
  · rintro hunsat ⟨x, hx⟩
    have hsat : (prgCNF G f b).eval (normalAssign G x) = true := by
      rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨i, hax⟩ := (mem_prgCNF_iff G f b c).mp hc
      exact hax.2.2.2 x (congrFun hx i)
    have hfl := hunsat (normalAssign G x)
    rw [hsat] at hfl
    cases hfl
  · intro hnot α
    cases hev : (prgCNF G f b).eval α with
    | false => rfl
    | true =>
        exfalso
        rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff] at hev
        let x : Assignment n := fun v =>
          if hv : ∃ i : Fin m, v ∈ varsOf G i
          then α (fnToVar G (fun z => z v)
            ⟨Classical.choose hv, dependsOnlyOn_var G (Classical.choose_spec hv)⟩)
          else false
        have hx_eq : ∀ i : Fin m, ∀ p : Fin d,
            x (G.nbr i p) = α (fnToVar G (fun z => z (G.nbr i p))
              ⟨i, dependsOnlyOn_var G ((mem_varsOf G i _).mpr ⟨p, rfl⟩)⟩) := by
          intro i p
          have hex : ∃ j : Fin m, G.nbr i p ∈ varsOf G j :=
            ⟨i, (mem_varsOf G i _).mpr ⟨p, rfl⟩⟩
          dsimp only [x]
          simp only [hex, ↓reduceDIte]
        apply hnot
        refine ⟨x, funext fun i => ?_⟩
        by_contra hne
        let a : Fin d → Bool := fun p => x (G.nbr i p)
        let c : Clause (localVarCard G) := (List.finRange d).map fun p =>
          ⟨fnToVar G (fun z => z (G.nbr i p))
            ⟨i, dependsOnlyOn_var G ((mem_varsOf G i _).mpr ⟨p, rfl⟩)⟩, !(a p)⟩
        have hc_nodup : c.Nodup := by
          dsimp only [c]
          refine (List.nodup_finRange d).map ?_
          intro p₁ p₂ heq
          have hveq : fnToVar G (fun z => z (G.nbr i p₁)) _ =
              fnToVar G (fun z => z (G.nbr i p₂)) _ := congrArg Lit.var heq
          have hfeq := congrArg (varToFn G) hveq
          rw [varToFn_fnToVar, varToFn_fnToVar] at hfeq
          have hbool : (fun z : Assignment n => z (G.nbr i p₁))
              (fun w => decide (w = G.nbr i p₁)) =
              (fun z : Assignment n => z (G.nbr i p₂))
              (fun w => decide (w = G.nbr i p₁)) := congrFun hfeq _
          dsimp only at hbool
          have hdec : decide (G.nbr i p₁ = G.nbr i p₁) = true := decide_eq_true rfl
          rw [hdec] at hbool
          exact G.nbr_inj i (of_decide_eq_true hbool.symm).symm
        have hc_len : c.length ≤ 2 ^ (2 ^ d) := by
          dsimp only [c]
          rw [List.length_map, List.length_finRange]
          exact d_le_two_pow_two_pow d
        have hc_loc : ∀ l ∈ c, DependsOnlyOn G (varToFn G l.var) i := by
          intro l hl
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
          dsimp only
          rw [varToFn_fnToVar]
          exact dependsOnlyOn_var G ((mem_varsOf G i _).mpr ⟨p, rfl⟩)
        have hc_ent : ∀ z : Assignment n, nwRowEval G f z i = b i →
            Clause.eval c (normalAssign G z) = true := by
          intro z hz
          rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
          have hdiff : ∃ p : Fin d, z (G.nbr i p) ≠ a p := by
            by_contra hall
            push Not at hall
            have heq : (fun p => z (G.nbr i p)) = a := funext hall
            have hrow : nwRowEval G f z i = nwRowEval G f x i := by
              dsimp only [nwRowEval]; rw [heq]
            exact hne (hrow.symm.trans hz)
          obtain ⟨p, hp⟩ := hdiff
          refine ⟨⟨fnToVar G (fun w => w (G.nbr i p)) _, !(a p)⟩,
            List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, ?_⟩
          dsimp only [Lit.eval, normalAssign]
          rw [varToFn_fnToVar]
          cases hzp : z (G.nbr i p) <;> cases hap : a p <;> simp_all
        have hcin : c ∈ prgCNF G f b :=
          (mem_prgCNF_iff G f b c).mpr ⟨i, hc_nodup, hc_len, hc_loc, hc_ent⟩
        have hc_sat := hev c hcin
        rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff] at hc_sat
        obtain ⟨l, hl, hevl⟩ := hc_sat
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
        have hxp := hx_eq i p
        dsimp only [Lit.eval, a] at hevl
        rw [← hxp] at hevl
        cases hxval : x (G.nbr i p) <;> rw [hxval] at hevl <;> cases hevl

/-- **Restricted Functional Encoding `PRG_{G,f,b}|_{ρ^y}` (`prgCNFRestricted G f b L_ρ ρ`):**
all local axioms over alive output rows `i ∉ L_ρ` entailed by `f_i = b_i` on extensions agreeing
with `ρ`. -/
noncomputable def prgCNFRestricted {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (L_ρ : Finset (Fin m)) (ρ : PartialAssign n) : CNF (localVarCard G) :=
  (List.finRange m).flatMap fun i =>
    ((List.range (2 ^ (2 ^ d) + 1)).flatMap fun len => allTuples (localLitsOn G i) len).filter
      fun c => decide (i ∉ L_ρ ∧ c.Nodup ∧ c.length ≤ 2 ^ (2 ^ d) ∧
        (∀ l ∈ c, DependsOnlyOn G (varToFn G l.var) i) ∧
        (∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i →
          Clause.eval c (normalAssign G x) = true))

/-- Membership characterization of `prgCNFRestricted G f b L_ρ ρ`. -/
theorem mem_prgCNFRestricted_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (L_ρ : Finset (Fin m)) (ρ : PartialAssign n) (c : Clause (localVarCard G)) :
    c ∈ prgCNFRestricted G f b L_ρ ρ ↔
      ∃ i : Fin m, i ∉ L_ρ ∧ c.Nodup ∧ c.length ≤ 2 ^ (2 ^ d) ∧
        (∀ l ∈ c, DependsOnlyOn G (varToFn G l.var) i) ∧
        (∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i →
          Clause.eval c (normalAssign G x) = true) := by
  dsimp only [prgCNFRestricted]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hci⟩
    exact ⟨i, of_decide_eq_true (List.mem_filter.mp hci).2⟩
  · rintro ⟨i, hi, hnd, hlen, hloc, hent⟩
    refine ⟨i, List.mem_finRange i, List.mem_filter.mpr
      ⟨?_, decide_eq_true ⟨hi, hnd, hlen, hloc, hent⟩⟩⟩
    refine List.mem_flatMap.mpr ⟨c.length, List.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
    rw [mem_allTuples_iff]
    refine ⟨rfl, fun l hl => ?_⟩
    exact List.mem_filter.mpr ⟨mem_allLits l, decide_eq_true (hloc l hl)⟩

/-- Satisfaction invariance for surviving axioms under normal restriction `ρ^y`. -/
theorem substClause_axiom_mem_restricted {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (L_ρ : Finset (Fin m)) (ρ : PartialAssign n)
    (hSat : ∀ i ∈ L_ρ, varsOf G i ⊆ ρ.supp ∧
      ∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i)
    {c : Clause (localVarCard G)} (hc : c ∈ prgCNF G f b)
    (hk : clauseIsKilledBy G ρ c = false) :
    substClause G ρ c ∈ prgCNFRestricted G f b L_ρ ρ := by
  obtain ⟨i, hc_nd, hc_len, hc_loc, hc_ent⟩ := (mem_prgCNF_iff G f b c).mp hc
  have hi_not : i ∉ L_ρ := by
    intro hi
    obtain ⟨hsub, hrow⟩ := hSat i hi
    let x₀ : Assignment n := ρ.apply (fun _ => false)
    have hx₀ : nwRowEval G f x₀ i = b i := hrow x₀ (ρ.apply_agrees _)
    have hev := hc_ent x₀ hx₀
    rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff] at hev
    obtain ⟨l, hl, hevl⟩ := hev
    have hkill : ∀ y : Assignment n, restrictFn ρ (varToFn G l.var) y = l.sign := by
      intro y
      have hloc_l := hc_loc l hl
      have hagree : ∀ v ∈ varsOf G i, ρ.apply y v = x₀ v := by
        intro v hv
        have hv_supp := hsub hv
        rw [PartialAssign.mem_supp] at hv_supp
        cases hrv : ρ v with
        | none => rw [hrv] at hv_supp; cases hv_supp
        | some bit => simp [PartialAssign.apply, x₀, hrv]
      dsimp only [restrictFn]
      rw [hloc_l (ρ.apply y) x₀ hagree]
      dsimp only [Lit.eval, normalAssign] at hevl
      cases heq : varToFn G l.var x₀ <;> cases hls : l.sign <;> simp_all
    have hk_true : clauseIsKilledBy G ρ c = true :=
      (clauseIsKilledBy_eq_true_iff G ρ c).mpr ⟨l, hl, hkill⟩
    rw [hk] at hk_true
    cases hk_true
  rw [mem_prgCNFRestricted_iff]
  refine ⟨i, hi_not, substClause_nodup G ρ c, le_trans (substClause_length_le G ρ c) hc_len,
    ?_, ?_⟩
  · intro l' hl'
    obtain ⟨l, hl, _, rfl⟩ := (mem_substClause_iff G ρ c l').mp hl'
    dsimp only [substLit]
    rw [varToFn_fnToVar]
    exact dependsOnlyOn_restrictFn G (hc_loc l hl) ρ
  · intro x hagr hrow
    rw [eval_substClause_normalAssign G hagr hk]
    exact hc_ent x hrow

/-- **Normal Proof Restriction (`restrict_prgDAGResProof`):**
Any `DAGResProof (prgCNF G f b)` restricts under a partial assignment `ρ` satisfying `L_ρ` to a
valid `DAGResProof (prgCNFRestricted G f b L_ρ ρ)` of size `≤ π.size`, where every derived clause
is `substClause G ρ s.clause` for some surviving step `s ∈ π.steps`. -/
theorem restrict_prgDAGResProof {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (L_ρ : Finset (Fin m)) (ρ : PartialAssign n)
    (hSat : ∀ i ∈ L_ρ, varsOf G i ⊆ ρ.supp ∧
      ∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i)
    (π : DAGResProof (prgCNF G f b)) :
    ∃ π' : DAGResProof (prgCNFRestricted G f b L_ρ ρ),
      π'.size ≤ π.size ∧
      ∀ s' ∈ π'.steps, ∃ s ∈ π.steps,
        clauseIsKilledBy G ρ s.clause = false ∧ s'.clause = substClause G ρ s.clause := by
  let cnf := prgCNF G f b
  let cnf' := prgCNFRestricted G f b L_ρ ρ
  have hbuild : ∀ (rem : List (DAGResStep (localVarCard G)))
      (prev : List (Clause (localVarCard G)))
      (prev' : List (Clause (localVarCard G)))
      (idxMap : Nat → Option Nat),
      dagStepsValid cnf prev rem = true →
      (∀ idx c, prev[idx]? = some c → clauseIsKilledBy G ρ c = false →
        ∃ idx', idxMap idx = some idx' ∧ prev'[idx']? = some (substClause G ρ c)) →
      (∀ idx c, prev[idx]? = some c → clauseIsKilledBy G ρ c = true → idxMap idx = none) →
      ∀ (hne : rem ≠ []), clauseIsKilledBy G ρ (rem.getLast hne).clause = false →
        ∃ (rem' : List (DAGResStep (localVarCard G))) (hne' : rem' ≠ []),
          dagStepsValid cnf' prev' rem' = true ∧
          rem'.length ≤ rem.length ∧
          (rem'.getLast hne').clause = substClause G ρ (rem.getLast hne).clause ∧
          ∀ s' ∈ rem', ∃ s ∈ rem,
            clauseIsKilledBy G ρ s.clause = false ∧ s'.clause = substClause G ρ s.clause := by
    intro rem
    induction rem with
    | nil =>
        intro _ _ _ _ _ _ hne
        exact False.elim (hne rfl)
    | cons s ss ih =>
        intro prev prev' idxMap hval hmap_ok hmap_kill _ hlast_alive
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hs_val, hss_val⟩ := hval
        let N := prev.length
        let N' := prev'.length
        let prev₁ := prev ++ [s.clause]
        by_cases hk_s : clauseIsKilledBy G ρ s.clause = true
        · have hss_ne : ss ≠ [] := by
            intro hnil
            subst hnil
            simp only [List.getLast_singleton] at hlast_alive
            rw [hk_s] at hlast_alive
            cases hlast_alive
          have hlast_ss : clauseIsKilledBy G ρ (ss.getLast hss_ne).clause = false := by
            simpa [List.getLast_cons hss_ne] using hlast_alive
          let idxMap' : Nat → Option Nat := fun j => if j = N then none else idxMap j
          have hmap_ok' : ∀ idx c, prev₁[idx]? = some c →
              clauseIsKilledBy G ρ c = false →
              ∃ idx', idxMap' idx = some idx' ∧ prev'[idx']? = some (substClause G ρ c) := by
            intro idx c hget hka
            by_cases hidx : idx = N
            · subst hidx
              have hsc : c = s.clause := by
                have hget' : prev₁[prev.length]? = some s.clause := by simp [prev₁]
                rw [hget] at hget'
                exact Option.some.inj hget'
              rw [hsc, hk_s] at hka
              cases hka
            · have hlt : idx < prev.length := by
                have hlt' := (List.getElem?_eq_some_iff.mp hget).1
                dsimp only [prev₁] at hlt'
                rw [List.length_append, List.length_singleton] at hlt'
                omega
              have hget_prev : prev[idx]? = some c := by
                dsimp only [prev₁] at hget
                rwa [List.getElem?_append_left hlt] at hget
              obtain ⟨idx', him, hp'⟩ := hmap_ok idx c hget_prev hka
              exact ⟨idx', by simp [idxMap', hidx, him], hp'⟩
          have hmap_kill' : ∀ idx c, prev₁[idx]? = some c →
              clauseIsKilledBy G ρ c = true → idxMap' idx = none := by
            intro idx c hget hkt
            by_cases hidx : idx = N
            · simp [idxMap', hidx]
            · have hlt : idx < prev.length := by
                have hlt' := (List.getElem?_eq_some_iff.mp hget).1
                dsimp only [prev₁] at hlt'
                rw [List.length_append, List.length_singleton] at hlt'
                omega
              have hget_prev : prev[idx]? = some c := by
                dsimp only [prev₁] at hget
                rwa [List.getElem?_append_left hlt] at hget
              simpa [idxMap', hidx] using hmap_kill idx c hget_prev hkt
          obtain ⟨rem', hrem'_ne, hrem'_val, hrem'_len, hrem'_last, hrem'_mem⟩ :=
            ih prev₁ prev' idxMap' hss_val hmap_ok' hmap_kill' hss_ne hlast_ss
          refine ⟨rem', hrem'_ne, hrem'_val, by simp [hrem'_len]; omega, ?_, ?_⟩
          · simpa [List.getLast_cons hss_ne] using hrem'_last
          · intro s' hs'
            obtain ⟨t, ht_mem, ht_k, ht_eq⟩ := hrem'_mem s' hs'
            exact ⟨t, List.mem_cons_of_mem s ht_mem, ht_k, ht_eq⟩
        · have hk_s_false : clauseIsKilledBy G ρ s.clause = false :=
            Bool.eq_false_iff.mpr hk_s
          have hs'_exists : ∃ s' : DAGResStep (localVarCard G),
              s'.isValid cnf' prev' = true ∧ s'.clause = substClause G ρ s.clause := by
            cases s with
            | axiomClause c =>
                refine ⟨.axiomClause (substClause G ρ c), ?_, rfl⟩
                dsimp only [DAGResStep.isValid]
                exact decide_eq_true
                  (substClause_axiom_mem_restricted G f b L_ρ ρ hSat
                    (of_decide_eq_true hs_val) hk_s_false)
            | weaken idx c =>
                change clauseIsKilledBy G ρ c = false at hk_s_false
                dsimp only [DAGResStep.isValid] at hs_val
                rcases hget : prev[idx]? with _ | c₀
                · rw [hget] at hs_val; cases hs_val
                · rw [hget] at hs_val
                  have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                    of_decide_eq_true (List.all_eq_true.mp hs_val l hl)
                  have hk₀ : clauseIsKilledBy G ρ c₀ = false := by
                    by_contra hne
                    have ht : clauseIsKilledBy G ρ c₀ = true := Bool.eq_true_of_not_eq_false hne
                    obtain ⟨l, hl, hall⟩ := (clauseIsKilledBy_eq_true_iff G ρ c₀).mp ht
                    have hk_c := (clauseIsKilledBy_eq_true_iff G ρ c).mpr ⟨l, hsub l hl, hall⟩
                    rw [hk_s_false] at hk_c
                    cases hk_c
                  obtain ⟨idx', _, hget'⟩ := hmap_ok idx c₀ hget hk₀
                  refine ⟨.weaken idx' (substClause G ρ c), ?_, rfl⟩
                  dsimp only [DAGResStep.isValid]
                  rw [hget', List.all_eq_true]
                  intro l' hl'
                  obtain ⟨l, hl, hnf, rfl⟩ := (mem_substClause_iff G ρ c₀ l').mp hl'
                  exact decide_eq_true
                    ((mem_substClause_iff G ρ c _).mpr ⟨l, hsub l hl, hnf, rfl⟩)
            | resolve v iL iR c =>
                change clauseIsKilledBy G ρ c = false at hk_s_false
                dsimp only [DAGResStep.isValid] at hs_val
                rcases hL : prev[iL]? with _ | cL
                · rw [hL] at hs_val; cases hs_val
                · rcases hR : prev[iR]? with _ | cR
                  · rw [hL, hR] at hs_val; cases hs_val
                  · rw [hL, hR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hs_val
                    have hkill_L_only : clauseIsKilledBy G ρ cL = true →
                        ∀ x : Assignment n, restrictFn ρ (varToFn G v) x = true := by
                      intro hkL
                      obtain ⟨l, hl, hall⟩ := (clauseIsKilledBy_eq_true_iff G ρ cL).mp hkL
                      rcases hsubL l hl with rfl | hinc
                      · exact hall
                      · exfalso
                        have hk_c := (clauseIsKilledBy_eq_true_iff G ρ c).mpr ⟨l, hinc, hall⟩
                        rw [hk_s_false] at hk_c
                        cases hk_c
                    have hkill_R_only : clauseIsKilledBy G ρ cR = true →
                        ∀ x : Assignment n, restrictFn ρ (varToFn G v) x = false := by
                      intro hkR
                      obtain ⟨l, hl, hall⟩ := (clauseIsKilledBy_eq_true_iff G ρ cR).mp hkR
                      rcases hsubR l hl with rfl | hinc
                      · exact hall
                      · exfalso
                        have hk_c := (clauseIsKilledBy_eq_true_iff G ρ c).mpr ⟨l, hinc, hall⟩
                        rw [hk_s_false] at hk_c
                        cases hk_c
                    cases hkL : clauseIsKilledBy G ρ cL <;> cases hkR : clauseIsKilledBy G ρ cR
                    · obtain ⟨iL', _, hgetL'⟩ := hmap_ok iL cL hL hkL
                      obtain ⟨iR', _, hgetR'⟩ := hmap_ok iR cR hR hkR
                      have hv_loc := varToFn_local G v
                      let v' := fnToVar G (restrictFn ρ (varToFn G v)) ⟨hv_loc.choose,
                        dependsOnlyOn_restrictFn G hv_loc.choose_spec ρ⟩
                      have hnf_T : litEvalConstUnder G ρ ⟨v, true⟩ ≠ some false := by
                        intro hbad
                        have hff := (litEvalConstUnder_eq_false_iff G ρ ⟨v, true⟩).mp hbad
                        have hkR_true : clauseIsKilledBy G ρ cR = true :=
                          (clauseIsKilledBy_eq_true_iff G ρ cR).mpr ⟨⟨v, false⟩, hvR, hff⟩
                        rw [hkR] at hkR_true
                        cases hkR_true
                      have hnf_F : litEvalConstUnder G ρ ⟨v, false⟩ ≠ some false := by
                        intro hbad
                        have hff := (litEvalConstUnder_eq_false_iff G ρ ⟨v, false⟩).mp hbad
                        have hkL_true : clauseIsKilledBy G ρ cL = true :=
                          (clauseIsKilledBy_eq_true_iff G ρ cL).mpr ⟨⟨v, true⟩, hvL, hff⟩
                        rw [hkL] at hkL_true
                        cases hkL_true
                      have heqvT : substLit G ρ ⟨v, true⟩ = ⟨v', true⟩ := rfl
                      have heqvF : substLit G ρ ⟨v, false⟩ = ⟨v', false⟩ := rfl
                      refine ⟨.resolve v' iL' iR' (substClause G ρ c), ?_, rfl⟩
                      dsimp only [DAGResStep.isValid]
                      rw [hgetL', hgetR']
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true]
                      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                      · exact (mem_substClause_iff G ρ cL _).mpr ⟨⟨v, true⟩, hvL, hnf_T, heqvT⟩
                      · exact (mem_substClause_iff G ρ cR _).mpr ⟨⟨v, false⟩, hvR, hnf_F, heqvF⟩
                      · intro l' hl'
                        obtain ⟨l, hl, hnf, rfl⟩ := (mem_substClause_iff G ρ cL l').mp hl'
                        rcases hsubL l hl with rfl | hinc
                        · exact Or.inl heqvT
                        · exact Or.inr ((mem_substClause_iff G ρ c _).mpr ⟨l, hinc, hnf, rfl⟩)
                      · intro l' hl'
                        obtain ⟨l, hl, hnf, rfl⟩ := (mem_substClause_iff G ρ cR l').mp hl'
                        rcases hsubR l hl with rfl | hinc
                        · exact Or.inl heqvF
                        · exact Or.inr ((mem_substClause_iff G ρ c _).mpr ⟨l, hinc, hnf, rfl⟩)
                    · obtain ⟨iL', _, hgetL'⟩ := hmap_ok iL cL hL hkL
                      have hf := hkill_R_only hkR
                      have hft : litEvalConstUnder G ρ ⟨v, true⟩ = some false :=
                        (litEvalConstUnder_eq_false_iff G ρ ⟨v, true⟩).mpr hf
                      refine ⟨.weaken iL' (substClause G ρ c), ?_, rfl⟩
                      dsimp only [DAGResStep.isValid]
                      rw [hgetL', List.all_eq_true]
                      intro l' hl'
                      obtain ⟨l, hl, hnf, rfl⟩ := (mem_substClause_iff G ρ cL l').mp hl'
                      rcases hsubL l hl with rfl | hinc
                      · exact False.elim (hnf hft)
                      · exact decide_eq_true
                          ((mem_substClause_iff G ρ c _).mpr ⟨l, hinc, hnf, rfl⟩)
                    · obtain ⟨iR', _, hgetR'⟩ := hmap_ok iR cR hR hkR
                      have ht := hkill_L_only hkL
                      have hff : litEvalConstUnder G ρ ⟨v, false⟩ = some false :=
                        (litEvalConstUnder_eq_false_iff G ρ ⟨v, false⟩).mpr ht
                      refine ⟨.weaken iR' (substClause G ρ c), ?_, rfl⟩
                      dsimp only [DAGResStep.isValid]
                      rw [hgetR', List.all_eq_true]
                      intro l' hl'
                      obtain ⟨l, hl, hnf, rfl⟩ := (mem_substClause_iff G ρ cR l').mp hl'
                      rcases hsubR l hl with rfl | hinc
                      · exact False.elim (hnf hff)
                      · exact decide_eq_true
                          ((mem_substClause_iff G ρ c _).mpr ⟨l, hinc, hnf, rfl⟩)
                    · exfalso
                      have ht := hkill_L_only hkL (fun _ => false)
                      have hf := hkill_R_only hkR (fun _ => false)
                      rw [ht] at hf
                      cases hf
          obtain ⟨s', hs'_val, hs'_eq⟩ := hs'_exists
          by_cases hss_nil : ss = []
          · subst hss_nil
            refine ⟨[s'], List.cons_ne_nil _ _, ?_, le_refl 1, ?_, ?_⟩
            · simp [dagStepsValid, hs'_val]
            · simp [hs'_eq]
            · intro t ht
              rw [List.mem_singleton] at ht
              subst ht
              exact ⟨s, List.mem_cons_self, hk_s_false, hs'_eq⟩
          · have hlast_ss : clauseIsKilledBy G ρ (ss.getLast hss_nil).clause = false := by
              simpa [List.getLast_cons hss_nil] using hlast_alive
            let prev₁' := prev' ++ [s'.clause]
            let idxMap' : Nat → Option Nat := fun j => if j = N then some N' else idxMap j
            have hmap_ok' : ∀ idx c, prev₁[idx]? = some c →
                clauseIsKilledBy G ρ c = false →
                ∃ idx', idxMap' idx = some idx' ∧
                  prev₁'[idx']? = some (substClause G ρ c) := by
              intro idx c hget hka
              by_cases hidx : idx = N
              · subst hidx
                have hsc : c = s.clause := by
                  have hget' : prev₁[prev.length]? = some s.clause := by simp [prev₁]
                  rw [hget] at hget'
                  exact Option.some.inj hget'
                refine ⟨N', by simp [idxMap'], ?_⟩
                simp [prev₁', N', hs'_eq, hsc]
              · have hlt : idx < prev.length := by
                  have hlt' := (List.getElem?_eq_some_iff.mp hget).1
                  dsimp only [prev₁] at hlt'
                  rw [List.length_append, List.length_singleton] at hlt'
                  omega
                have hget_prev : prev[idx]? = some c := by
                  dsimp only [prev₁] at hget
                  rwa [List.getElem?_append_left hlt] at hget
                obtain ⟨idx', him, hp'⟩ := hmap_ok idx c hget_prev hka
                have hlt' : idx' < prev'.length := (List.getElem?_eq_some_iff.mp hp').1
                refine ⟨idx', by simp [idxMap', hidx, him], ?_⟩
                dsimp only [prev₁']
                rwa [List.getElem?_append_left hlt']
            have hmap_kill' : ∀ idx c, prev₁[idx]? = some c →
                clauseIsKilledBy G ρ c = true → idxMap' idx = none := by
              intro idx c hget hkt
              by_cases hidx : idx = N
              · subst hidx
                have hsc : c = s.clause := by
                  have hget' : prev₁[prev.length]? = some s.clause := by simp [prev₁]
                  rw [hget] at hget'
                  exact Option.some.inj hget'
                rw [hsc, hk_s_false] at hkt
                cases hkt
              · have hlt : idx < prev.length := by
                  have hlt' := (List.getElem?_eq_some_iff.mp hget).1
                  dsimp only [prev₁] at hlt'
                  rw [List.length_append, List.length_singleton] at hlt'
                  omega
                have hget_prev : prev[idx]? = some c := by
                  dsimp only [prev₁] at hget
                  rwa [List.getElem?_append_left hlt] at hget
                simpa [idxMap', hidx] using hmap_kill idx c hget_prev hkt
            obtain ⟨rem', hrem'_ne, hrem'_val, hrem'_len, hrem'_last, hrem'_mem⟩ :=
              ih prev₁ prev₁' idxMap' hss_val hmap_ok' hmap_kill'
                hss_nil hlast_ss
            refine ⟨s' :: rem', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
            · simp only [dagStepsValid, Bool.and_eq_true]
              exact ⟨hs'_val, hrem'_val⟩
            · simp only [List.length_cons]
              omega
            · simpa [List.getLast_cons hrem'_ne, List.getLast_cons hss_nil] using hrem'_last
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht_rem
              · exact ⟨s, List.mem_cons_self, hk_s_false, hs'_eq⟩
              · obtain ⟨u, hu_mem, hu_k, hu_eq⟩ := hrem'_mem t ht_rem
                exact ⟨u, List.mem_cons_of_mem s hu_mem, hu_k, hu_eq⟩
  have hlast_false : clauseIsKilledBy G ρ (π.steps.getLast π.nonempty).clause = false := by
    rw [π.last_nil]
    simp [clauseIsKilledBy]
  obtain ⟨steps', hne', hval', hlen', hlast', hmem'⟩ :=
    hbuild π.steps [] [] (fun _ => none) π.valid
      (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) π.nonempty hlast_false
  have hlast_nil' : (steps'.getLast hne').clause = [] := by
    rw [hlast', π.last_nil, substClause_nil]
  exact ⟨⟨steps', hval', hne', hlast_nil'⟩, hlen', hmem'⟩

/-! ## Section 4: Bag-Based `FunctionalForm`, `Lemma 12`, and `η`-Heavy Width -/

/-- **Bag-Based Functional Form (`FunctionalForm G C`, Section 3.1.1):**
assigns each literal `l ∈ C` to one or more bags `bag i` (`Vars(l) ⊆ varsOf G i`), directly
supporting shared-variable bags (`Remark 11` / `Remark 13`). -/
structure FunctionalForm {m n d : Nat} (G : BipartiteGenGraph m n d)
    (C : Clause (localVarCard G)) where
  -- Bag of literals assigned to output vertex `i : Fin m`.
  bag : Fin m → Finset (Lit (localVarCard G))
  -- Every literal in `bag i` belongs to clause `C`.
  bag_sub_clause : ∀ i l, l ∈ bag i → l ∈ C
  -- Every literal in `bag i` depends only on `varsOf G i`.
  bag_local : ∀ i l, l ∈ bag i → DependsOnlyOn G (varToFn G l.var) i
  -- Every literal in `C` is covered by at least one bag.
  clause_covered : ∀ l ∈ C, ∃ i : Fin m, l ∈ bag i

/-- Every clause `C : Clause (localVarCard G)` admits at least one `FunctionalForm G C`
(choosing an arbitrary locality witness for each literal). -/
noncomputable def FunctionalForm.canonical {m n d : Nat} (G : BipartiteGenGraph m n d)
    (C : Clause (localVarCard G)) : FunctionalForm G C where
  bag i := C.toFinset.filter fun l => (varToFn_local G l.var).choose = i
  bag_sub_clause _ l hl := List.mem_toFinset.mp (Finset.mem_filter.mp hl).1
  bag_local i l hl := by
    have hch : (varToFn_local G l.var).choose = i := (Finset.mem_filter.mp hl).2
    rw [← hch]
    exact (varToFn_local G l.var).choose_spec
  clause_covered l hl :=
    ⟨(varToFn_local G l.var).choose,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl, rfl⟩⟩

/-- The per-bag disjunction `h_i(x) := ⋁_{y_g^c ∈ B_i} (1 ⊕ c ⊕ g(x))`, evaluating to `true`
iff some literal `l ∈ bag i` evaluates to `true` under `normalAssign G x`. -/
noncomputable def FunctionalForm.bagFn {m n d : Nat} {G : BipartiteGenGraph m n d}
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m)
    (x : Assignment n) : Bool :=
  decide (∃ l ∈ F.bag i, varToFn G l.var x = l.sign)

/-- `F.bagFn i` depends only on `varsOf G i`. -/
theorem FunctionalForm.bagFn_dependsOnlyOn {m n d : Nat} {G : BipartiteGenGraph m n d}
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m) :
    DependsOnlyOn G (F.bagFn i) i := by
  intro x y hxy
  dsimp only [FunctionalForm.bagFn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨l, hl, heq⟩
  · refine ⟨l, hl, ?_⟩
    rw [← F.bag_local i l hl x y hxy]
    exact heq
  · refine ⟨l, hl, ?_⟩
    rw [F.bag_local i l hl x y hxy]
    exact heq

/-- Restricting a functional form `F` by a normal partial assignment `ρ^y` (`Lemma 12`). -/
noncomputable def FunctionalForm.restrict {m n d : Nat} {G : BipartiteGenGraph m n d}
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (ρ : PartialAssign n) :
    FunctionalForm G (substClause G ρ C) where
  bag i := ((F.bag i).filter fun l => litEvalConstUnder G ρ l ≠ some false).image (substLit G ρ)
  bag_sub_clause i l' hl' := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨hlb, hnf⟩ := Finset.mem_filter.mp hl
    exact (mem_substClause_iff G ρ C _).mpr ⟨l, F.bag_sub_clause i l hlb, hnf, rfl⟩
  bag_local i l' hl' := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨hlb, _⟩ := Finset.mem_filter.mp hl
    dsimp only [substLit]
    rw [varToFn_fnToVar]
    exact dependsOnlyOn_restrictFn G (F.bag_local i l hlb) ρ
  clause_covered l' hl' := by
    obtain ⟨l, hlC, hnf, rfl⟩ := (mem_substClause_iff G ρ C l').mp hl'
    obtain ⟨i, hi⟩ := F.clause_covered l hlC
    exact ⟨i, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hi, hnf⟩, rfl⟩⟩

/-- **`Lemma 12` (`functionalForm_restrict_bagFn`):** restricting the functional form `F` by `ρ`
yields `F.restrict ρ`, whose bag functions are literally `(h_i)|_ρ`. -/
theorem functionalForm_restrict_bagFn {m n d : Nat} {G : BipartiteGenGraph m n d}
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (ρ : PartialAssign n)
    (i : Fin m) (x : Assignment n) :
    (F.restrict ρ).bagFn i x = F.bagFn i (ρ.apply x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [FunctionalForm.bagFn, decide_eq_true_eq]
  constructor
  · rintro ⟨l', hl', hev⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨hlb, _⟩ := Finset.mem_filter.mp hl
    dsimp only [substLit] at hev
    rw [varToFn_fnToVar] at hev
    exact ⟨l, hlb, hev⟩
  · rintro ⟨l, hlb, hev⟩
    have hnf : litEvalConstUnder G ρ l ≠ some false := by
      intro hbad
      have hff := (litEvalConstUnder_eq_false_iff G ρ l).mp hbad x
      dsimp only [restrictFn] at hff
      rw [hff] at hev
      cases hls : l.sign <;> rw [hls] at hev <;> cases hev
    refine ⟨substLit G ρ l,
      Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlb, hnf⟩, rfl⟩, ?_⟩
    dsimp only [substLit]
    rw [varToFn_fnToVar]
    exact hev

/-- Local input tuple `z : Fin d → Bool` agrees with partial `x`-assignment `ρ` on `G.nbr i`. -/
def LocalAgrees {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (ρ : PartialAssign n) (z : Fin d → Bool) : Prop :=
  ∀ p : Fin d, ∀ bit : Bool, ρ (G.nbr i p) = some bit → z p = bit

/-- Induced partial assignment on `Fin d` corresponding to `ρ` restricted to the `d` neighbors
`G.nbr i`. -/
def pullPartial {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (ρ : PartialAssign n) : PartialAssign d :=
  fun p => ρ (G.nbr i p)

/-- `LocalAgrees G i ρ z` coincides with `(pullPartial G i ρ).Agrees z`. -/
theorem localAgrees_iff_pullPartial {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (ρ : PartialAssign n) (z : Fin d → Bool) :
    LocalAgrees G i ρ z ↔ (pullPartial G i ρ).Agrees z := Iff.rfl

/-- Exact size of `pullPartial G i ρ`: equals `(ρ.supp ∩ varsOf G i).card`. -/
theorem pullPartial_size_eq {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (ρ : PartialAssign n) :
    (pullPartial G i ρ).size = (ρ.supp ∩ varsOf G i).card := by
  change (pullPartial G i ρ).supp.card = (ρ.supp ∩ varsOf G i).card
  have himg : (pullPartial G i ρ).supp.image (G.nbr i) = ρ.supp ∩ varsOf G i := by
    ext v
    simp only [Finset.mem_image, PartialAssign.mem_supp, pullPartial, Finset.mem_inter,
      mem_varsOf]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p, rfl⟩
    · rintro ⟨hv, p, rfl⟩
      exact ⟨p, hv, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (G.nbr_inj i)]

/-- `LocalAgrees` transfers downward under `PartialAssign.Extends`. -/
theorem localAgrees_of_extends {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    {σ ρ : PartialAssign n} (hExt : σ.Extends ρ) {z : Fin d → Bool}
    (hz : LocalAgrees G i σ z) : LocalAgrees G i ρ z :=
  fun p bit h => hz p bit (hExt _ bit h)

/-- If `LocalAgrees G i ρ z` holds, then `ρ.apply (localToGlobal G i z)` agrees with
`localToGlobal G i z` on `varsOf G i`. -/
theorem apply_localToGlobal_eq_on_varsOf {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    {ρ : PartialAssign n} {z : Fin d → Bool} (hz : LocalAgrees G i ρ z) :
    ∀ v ∈ varsOf G i, ρ.apply (localToGlobal G i z) v = localToGlobal G i z v := by
  intro v hv
  obtain ⟨p, rfl⟩ := (mem_varsOf G i v).mp hv
  dsimp only [PartialAssign.apply]
  cases hrv : ρ (G.nbr i p) with
  | none => rfl
  | some bit => rw [localToGlobal_nbr, hz p bit hrv]; rfl

/-- Number of local inputs `z : Fin d → Bool` agreeing with `ρ` on `varsOf G i` and satisfying
`f i z = b i`. -/
noncomputable def preimageCount {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    (i : Fin m) : Nat :=
  (Finset.univ.filter fun z : Fin d → Bool => LocalAgrees G i ρ z ∧ f i z = b i).card

/-- Number of local inputs `z : Fin d → Bool` agreeing with `ρ` on `varsOf G i`, satisfying
`f i z = b i`, and triggering `F.bagFn i (localToGlobal G i z) = true`. -/
noncomputable def heavyHitCount {m n d : Nat} {G : BipartiteGenGraph m n d}
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m) : Nat :=
  (Finset.univ.filter fun z : Fin d → Bool =>
    LocalAgrees G i ρ z ∧ f i z = b i ∧ F.bagFn i (localToGlobal G i z) = true).card

/-- `heavyHitCount` never exceeds `preimageCount`. -/
theorem heavyHitCount_le_preimageCount {m n d : Nat} {G : BipartiteGenGraph m n d}
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m) :
    heavyHitCount f b ρ F i ≤ preimageCount G f b ρ i := by
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨hz.1, hz.2.1⟩

/-- Under `σ ⊇ ρ`, both `preimageCount` and `heavyHitCount` are antitone. -/
theorem heavyHitCount_le_of_extends {m n d : Nat} {G : BipartiteGenGraph m n d}
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) {σ ρ : PartialAssign n}
    (hExt : σ.Extends ρ) {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m) :
    heavyHitCount f b σ F i ≤ heavyHitCount f b ρ F i := by
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨localAgrees_of_extends G i hExt hz.1, hz.2⟩

/-- **Heavy Output Bit (`IsHeavyBit`, Definition 17):**
output `i : Fin m` is `η`-heavy in `F` relative to `PRG_{G,f,b}|_{ρ^y}` iff there is at least
one heavy hit (`0 < heavyHitCount`) and `η * |(f_i|_ρ)^{-1}(b_i)| ≤ |h_i^{-1}(1) ∩ (f_i|_ρ)^{-1}(b_i)|`.
Requiring `0 < heavyHitCount` rules out vacuous `0 ≤ 0` heaviness when `preimageCount = 0`. -/
def IsHeavyBit {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (η : ℚ) (i : Fin m) : Prop :=
  0 < heavyHitCount f b ρ F i ∧
    η * (preimageCount G f b ρ i : ℚ) ≤ (heavyHitCount f b ρ F i : ℚ)

/-- Monotonicity of `IsHeavyBit` in the threshold `η`. -/
theorem IsHeavyBit.of_le {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ρ : PartialAssign n}
    {C : Clause (localVarCard G)} {F : FunctionalForm G C} {η₁ η₂ : ℚ} {i : Fin m}
    (hle : η₁ ≤ η₂) (h : IsHeavyBit G f b ρ F η₂ i) : IsHeavyBit G f b ρ F η₁ i :=
  ⟨h.1, le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) h.2⟩

/-- Set of `η`-heavy output bits of functional form `F` relative to `PRG_{G,f,b}|_{ρ^y}`. -/
noncomputable def heavySet {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (η : ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => IsHeavyBit G f b ρ F η i

/-- **`η`-Heavy Width `hw^η(F)` (`heavyWidth`):** cardinality of `heavySet G f b ρ F η`. -/
noncomputable def heavyWidth {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (η : ℚ) : Nat :=
  (heavySet G f b ρ F η).card

/-- `Lemma 12` invariance for `heavyHitCount`: replacing `F` by `F.restrict ρ` leaves
`heavyHitCount f b ρ` unchanged. -/
theorem heavyHitCount_restrict {m n d : Nat} {G : BipartiteGenGraph m n d}
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (i : Fin m) :
    heavyHitCount f b ρ (F.restrict ρ) i = heavyHitCount f b ρ F i := by
  dsimp only [heavyHitCount]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hz, hfz, hbag⟩ <;> refine ⟨hz, hfz, ?_⟩
  · rw [functionalForm_restrict_bagFn] at hbag
    rwa [F.bagFn_dependsOnlyOn i _ _ (apply_localToGlobal_eq_on_varsOf G i hz)] at hbag
  · rw [functionalForm_restrict_bagFn]
    rwa [F.bagFn_dependsOnlyOn i _ _ (apply_localToGlobal_eq_on_varsOf G i hz)]

/-- `Lemma 12` invariance for `heavyWidth`: `heavyWidth G f b ρ (F.restrict ρ) η = heavyWidth G f b ρ F η`. -/
theorem heavyWidth_restrict {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) (η : ℚ) :
    heavyWidth G f b ρ (F.restrict ρ) η = heavyWidth G f b ρ F η := by
  dsimp only [heavyWidth, heavySet, IsHeavyBit]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, heavyHitCount_restrict]

/-- Any surviving clause `C` (`clauseIsKilledBy G ρ C = false`) has `heavyHitCount = 0` at every
output bit `i` whose neighborhood `varsOf G i` is completely assigned by `ρ`. -/
theorem heavyHitCount_eq_zero_of_varsOf_subset {m n d : Nat} {G : BipartiteGenGraph m n d}
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) {ρ : PartialAssign n}
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) {i : Fin m}
    (hsub : varsOf G i ⊆ ρ.supp) (hk : clauseIsKilledBy G ρ C = false) :
    heavyHitCount f b ρ F i = 0 := by
  dsimp only [heavyHitCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨hz, _, hbag⟩
  dsimp only [FunctionalForm.bagFn] at hbag
  rw [decide_eq_true_eq] at hbag
  obtain ⟨l, hl_bag, hev⟩ := hbag
  have hloc := F.bag_local i l hl_bag
  have hall : ∀ x : Assignment n, restrictFn ρ (varToFn G l.var) x = l.sign := by
    intro x
    have hagree : ∀ v ∈ varsOf G i, ρ.apply x v = localToGlobal G i z v := by
      intro v hv
      obtain ⟨p, rfl⟩ := (mem_varsOf G i v).mp hv
      have hp_supp := hsub hv
      rw [PartialAssign.mem_supp] at hp_supp
      cases hrv : ρ (G.nbr i p) with
      | none => rw [hrv] at hp_supp; cases hp_supp
      | some bit =>
          simp only [PartialAssign.apply, hrv, Option.getD_some]
          rw [localToGlobal_nbr, hz p bit hrv]
    dsimp only [restrictFn]
    rw [hloc (ρ.apply x) (localToGlobal G i z) hagree, hev]
  have hk_true : clauseIsKilledBy G ρ C = true :=
    (clauseIsKilledBy_eq_true_iff G ρ C).mpr ⟨l, F.bag_sub_clause i l hl_bag, hall⟩
  rw [hk] at hk_true
  cases hk_true

/-- Consequently, no output bit `i` with `varsOf G i ⊆ ρ.supp` can be `η`-heavy in a surviving
clause `C`. -/
theorem not_isHeavyBit_of_varsOf_subset {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ρ : PartialAssign n}
    {C : Clause (localVarCard G)} {F : FunctionalForm G C} {η : ℚ} {i : Fin m}
    (hsub : varsOf G i ⊆ ρ.supp) (hk : clauseIsKilledBy G ρ C = false) :
    ¬ IsHeavyBit G f b ρ F η i := by
  intro h
  have hz := heavyHitCount_eq_zero_of_varsOf_subset f b F hsub hk
  have hpos := h.1
  omega

/-- **Heavy Width of a Resolution Proof (`HasProofHeavyWidth`, Definition 19):**
proof `π` has `η`-heavy width at most `w` over `PRG_{G,f,b}|_{ρ^y}` iff every step `s ∈ π.steps`
admits a functional form `F` with `heavyWidth G f b ρ F η ≤ w`. -/
def HasProofHeavyWidth {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {cnf : CNF (localVarCard G)} (π : DAGResProof cnf) (η : ℚ) (w : Nat) : Prop :=
  ∀ s ∈ π.steps, ∃ F : FunctionalForm G s.clause, heavyWidth G f b ρ F η ≤ w

/-! ## Section 5: Heavy-Bit Monotonicity (`3 · 2^{3εΔ}`) and Killing Step -/

/-- Under `(1/4, k_max)`-balance, if `ρ` assigns at most `k_max` neighbors of `i`, then
`2 ^ (d - k_max) / 4 ≤ preimageCount G f b ρ i`. -/
theorem preimageCount_ge_of_balanced {m n d kMax : Nat} (G : BipartiteGenGraph m n d)
    {f : Fin m → (Fin d → Bool) → Bool} (b : Fin m → Bool) {i : Fin m}
    (hbal : IsBalancedPred (f i) (1 / 4 : ℚ) kMax)
    {ρ : PartialAssign n} (hsz : (ρ.supp ∩ varsOf G i).card ≤ kMax) :
    (1 / 4 : ℚ) * (2 ^ (d - kMax) : ℚ) ≤ (preimageCount G f b ρ i : ℚ) := by
  have h1 := hbal (pullPartial G i ρ) (by rw [pullPartial_size_eq G i ρ]; exact hsz) (b i)
  have hpow : (2 ^ (d - kMax) : ℚ) ≤ (2 ^ (d - (pullPartial G i ρ).size) : ℚ) := by
    rw [pullPartial_size_eq G i ρ]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hsz d)
  have hle : (1 / 4 : ℚ) * (2 ^ (d - kMax) : ℚ) ≤
      (1 / 4 : ℚ) * (2 ^ (d - (pullPartial G i ρ).size) : ℚ) :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  exact le_trans hle h1

/-- Under `(1/4, k_max)`-balance, `preimageCount G f b ρ i ≤ (3 / 4) * 2 ^ d` for any `ρ`. -/
theorem preimageCount_le_of_balanced {m n d kMax : Nat} (G : BipartiteGenGraph m n d)
    {f : Fin m → (Fin d → Bool) → Bool} (b : Fin m → Bool) {i : Fin m}
    (hbal : IsBalancedPred (f i) (1 / 4 : ℚ) kMax)
    (ρ : PartialAssign n) :
    (preimageCount G f b ρ i : ℚ) ≤ (3 / 4 : ℚ) * (2 ^ d : ℚ) := by
  have hsub : preimageCount G f b ρ i ≤ preimageCount G f b (PartialAssign.empty n) i := by
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨fun _ _ h => by simp [PartialAssign.empty] at h, hz.2⟩
  have hq_sub : (preimageCount G f b ρ i : ℚ) ≤
      (preimageCount G f b (PartialAssign.empty n) i : ℚ) := by exact_mod_cast hsub
  have hempty_sz : (pullPartial G i (PartialAssign.empty n)).size = 0 := by
    rw [pullPartial_size_eq]
    have hsupp : (PartialAssign.empty n).supp = ∅ := by
      ext v; simp [PartialAssign.empty]
    simp [hsupp]
  have hle := hbal.card_le (ρ := pullPartial G i (PartialAssign.empty n))
    (by rw [hempty_sz]; exact Nat.zero_le _) (b i)
  rw [hempty_sz, Nat.sub_zero] at hle
  have hnorm : (1 - (1 / 4 : ℚ)) * (2 ^ d : ℚ) = (3 / 4 : ℚ) * (2 ^ d : ℚ) := by ring
  rw [hnorm] at hle
  exact le_trans hq_sub hle

/-- **Exact `3 · 2^{k_max}` Heavy-Bit Ratio Bound (`Theorem 23`, lines 1043–1103):**
whenever `ρ₂` extends `ρ₁`, `ρ₂` assigns at most `k_max` neighbors of `i`, and `f_i` is
`(1/4, k_max)`-balanced, the heavy-hit probability under `ρ₂` is at most `3 · 2^{k_max}` times
the heavy-hit probability under `ρ₁` (stated cross-multiplied without division). -/
theorem heavy_bit_ratio_le_under_extension {m n d kMax : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    {ρ₁ ρ₂ : PartialAssign n} (hExt : ρ₂.Extends ρ₁)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) {i : Fin m}
    (hkd : kMax ≤ d)
    (hbal : IsBalancedPred (f i) (1 / 4 : ℚ) kMax)
    (hsz₂ : (ρ₂.supp ∩ varsOf G i).card ≤ kMax) :
    (heavyHitCount f b ρ₂ F i : ℚ) * (preimageCount G f b ρ₁ i : ℚ) ≤
      3 * (2 ^ kMax : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) * (preimageCount G f b ρ₂ i : ℚ) := by
  have hh_le : (heavyHitCount f b ρ₂ F i : ℚ) ≤ (heavyHitCount f b ρ₁ F i : ℚ) := by
    exact_mod_cast heavyHitCount_le_of_extends f b hExt F i
  have hp1_le : (preimageCount G f b ρ₁ i : ℚ) ≤ (3 / 4 : ℚ) * (2 ^ d : ℚ) :=
    preimageCount_le_of_balanced G b hbal ρ₁
  have hp2_ge : (1 / 4 : ℚ) * (2 ^ (d - kMax) : ℚ) ≤ (preimageCount G f b ρ₂ i : ℚ) :=
    preimageCount_ge_of_balanced G b hbal hsz₂
  have hsplit : (2 ^ d : ℚ) = (2 ^ kMax : ℚ) * (2 ^ (d - kMax) : ℚ) := by
    exact_mod_cast (show 2 ^ d = 2 ^ kMax * 2 ^ (d - kMax) by
      rw [← Nat.pow_add, Nat.add_sub_of_le hkd])
  have h3_eq : (3 / 4 : ℚ) * (2 ^ d : ℚ) =
      3 * (2 ^ kMax : ℚ) * ((1 / 4 : ℚ) * (2 ^ (d - kMax) : ℚ)) := by
    rw [hsplit]; ring
  have hh₁_nn : (0 : ℚ) ≤ (heavyHitCount f b ρ₁ F i : ℚ) := Nat.cast_nonneg _
  have hp₁_nn : (0 : ℚ) ≤ (preimageCount G f b ρ₁ i : ℚ) := Nat.cast_nonneg _
  have h2k_nn : (0 : ℚ) ≤ (2 ^ kMax : ℚ) := pow_nonneg (by norm_num) _
  have h3mul_nn : (0 : ℚ) ≤ 3 * (2 ^ kMax : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) :=
    mul_nonneg (mul_nonneg (by norm_num) h2k_nn) hh₁_nn
  calc (heavyHitCount f b ρ₂ F i : ℚ) * (preimageCount G f b ρ₁ i : ℚ)
      ≤ (heavyHitCount f b ρ₁ F i : ℚ) * ((3 / 4 : ℚ) * (2 ^ d : ℚ)) :=
        mul_le_mul hh_le hp1_le hp₁_nn hh₁_nn
    _ = 3 * (2 ^ kMax : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) *
          ((1 / 4 : ℚ) * (2 ^ (d - kMax) : ℚ)) := by rw [h3_eq]; ring
    _ ≤ 3 * (2 ^ kMax : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) *
          (preimageCount G f b ρ₂ i : ℚ) :=
        mul_le_mul_of_nonneg_left hp2_ge h3mul_nn

/-- **Heavy-Bit Pullback (`isHeavyBit_pullback_of_extends`):**
under `(1/4, 3 * s)`-balance with `3 * s ≤ d` and `γ = 1 / 2 ^ s`, if output bit `i` is
`γ^3`-heavy at `ρ₂` (`ρ₂.Extends ρ₁` and `|(supp ρ₂ ∩ varsOf G i)| ≤ 3 * s`), then `i` is
already `(γ^6 / 3)`-heavy at `ρ₁`. -/
theorem isHeavyBit_pullback_of_extends {m n d s : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    {ρ₁ ρ₂ : PartialAssign n} (hExt : ρ₂.Extends ρ₁)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C) {i : Fin m}
    (hsd : 3 * s ≤ d)
    (hbal : IsBalancedPred (f i) (1 / 4 : ℚ) (3 * s))
    (hsz₂ : (ρ₂.supp ∩ varsOf G i).card ≤ 3 * s)
    (hh₂ : IsHeavyBit G f b ρ₂ F (((1 / 2 ^ s : ℚ)) ^ 3) i) :
    IsHeavyBit G f b ρ₁ F ((((1 / 2 ^ s : ℚ)) ^ 6) / 3) i := by
  have hh₁_pos : 0 < heavyHitCount f b ρ₁ F i :=
    lt_of_lt_of_le hh₂.1 (heavyHitCount_le_of_extends f b hExt F i)
  refine ⟨hh₁_pos, ?_⟩
  have h2s_pos : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
  have hp2_pos_nat : 0 < preimageCount G f b ρ₂ i :=
    lt_of_lt_of_le hh₂.1 (heavyHitCount_le_preimageCount f b ρ₂ F i)
  have hp2_pos : (0 : ℚ) < (preimageCount G f b ρ₂ i : ℚ) := by exact_mod_cast hp2_pos_nat
  have hratio := heavy_bit_ratio_le_under_extension G f b hExt F hsd hbal hsz₂
  have h2_ge : ((1 / 2 ^ s : ℚ) ^ 3) * (preimageCount G f b ρ₂ i : ℚ) ≤
      (heavyHitCount f b ρ₂ F i : ℚ) := hh₂.2
  have hmul : ((1 / 2 ^ s : ℚ) ^ 3) * (preimageCount G f b ρ₂ i : ℚ) *
      (preimageCount G f b ρ₁ i : ℚ) ≤
      3 * (2 ^ (3 * s) : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) *
        (preimageCount G f b ρ₂ i : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right h2_ge (by positivity)) hratio
  have hpow3s : (2 ^ (3 * s) : ℚ) = (2 ^ s : ℚ) ^ 3 := by
    rw [← pow_mul]; ring_nf
  have hcancel : ((1 / 2 ^ s : ℚ) ^ 3) * (preimageCount G f b ρ₁ i : ℚ) ≤
      3 * (2 ^ (3 * s) : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ) := by
    nlinarith [hp2_pos]
  have hdiv_eq : ((1 / 2 ^ s : ℚ) ^ 6 / 3) * (3 * (2 ^ (3 * s) : ℚ)) = (1 / 2 ^ s : ℚ) ^ 3 := by
    rw [hpow3s]
    field_simp
  have hfin := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℚ) ≤ 1 / (3 * (2 ^ (3 * s) : ℚ)))
  have h32s_pos : (0 : ℚ) < 3 * (2 ^ (3 * s) : ℚ) := by positivity
  calc (((1 / 2 ^ s : ℚ) ^ 6) / 3) * (preimageCount G f b ρ₁ i : ℚ)
      = (1 / (3 * (2 ^ (3 * s) : ℚ))) * (((1 / 2 ^ s : ℚ) ^ 3) * (preimageCount G f b ρ₁ i : ℚ)) := by
          rw [hpow3s]; field_simp
    _ ≤ (1 / (3 * (2 ^ (3 * s) : ℚ))) *
          (3 * (2 ^ (3 * s) : ℚ) * (heavyHitCount f b ρ₁ F i : ℚ)) := hfin
    _ = (heavyHitCount f b ρ₁ F i : ℚ) := by field_simp

/-- Extending partial assignment `ρ` on `varsOf G i \ ρ.supp` by a local tuple `z : Fin d → Bool`
agreeing with `ρ` on `varsOf G i`. -/
noncomputable def extendWithLocal {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    (ρ : PartialAssign n) (z : Fin d → Bool) : PartialAssign n :=
  fun v => if v ∈ varsOf G i then some (localToGlobal G i z v) else ρ v

/-- Whenever `LocalAgrees G i ρ z`, `extendWithLocal G i ρ z` extends `ρ`. -/
theorem extendWithLocal_extends {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m)
    {ρ : PartialAssign n} {z : Fin d → Bool} (hz : LocalAgrees G i ρ z) :
    (extendWithLocal G i ρ z).Extends ρ := by
  intro v bit hrv
  dsimp only [extendWithLocal]
  split_ifs with hv
  · obtain ⟨p, rfl⟩ := (mem_varsOf G i v).mp hv
    rw [localToGlobal_nbr, hz p bit hrv]
  · exact hrv

/-- **Randomized Killing Step (`killing_step_heavy_clause`):**
if `F.bagFn i (localToGlobal G i z) = true` for a local completion `z` with `LocalAgrees G i ρ z`,
then `extendWithLocal G i ρ z` kills `C` (`clauseIsKilledBy G (extendWithLocal G i ρ z) C = true`). -/
theorem killing_step_heavy_clause {m n d : Nat} (G : BipartiteGenGraph m n d)
    {ρ : PartialAssign n} {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    {i : Fin m} {z : Fin d → Bool} (_hz : LocalAgrees G i ρ z)
    (hbag : F.bagFn i (localToGlobal G i z) = true) :
    clauseIsKilledBy G (extendWithLocal G i ρ z) C = true := by
  dsimp only [FunctionalForm.bagFn] at hbag
  rw [decide_eq_true_eq] at hbag
  obtain ⟨l, hl_bag, hev⟩ := hbag
  rw [clauseIsKilledBy_eq_true_iff]
  refine ⟨l, F.bag_sub_clause i l hl_bag, fun x => ?_⟩
  have hagree : ∀ v ∈ varsOf G i,
      (extendWithLocal G i ρ z).apply x v = localToGlobal G i z v := by
    intro v hv
    simp [PartialAssign.apply, extendWithLocal, hv]
  dsimp only [restrictFn]
  rw [F.bag_local i l hl_bag _ _ hagree, hev]

end PNP.SokolovHeavyWidthFunctionalCore
