/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25NonAssocAlgebraCore
import PNP.MRS25HomogenizationCore
import PNP.MRS25CommutativePITReductionCore
import PNP.MRS25WhiteBoxAndClockedPITCore
import PNP.KS01IsolatingWeightCore
import PNP.AFSSV16InterleavingAndReadKPIT
import PNP.RazShpilkaDeterministicNCPIT
import PNP.SchwartzZippelAndPITCore

/-!
# Black-Box Deterministic PIT Theorems (`MRS25`)

This module formalizes the deterministic black-box PIT portion of Mukhopadhyay, Ramya, and
Shastri (*APPROX/RANDOM 2025*, `https://arxiv.org/abs/2509.11349`,
`10.4230/LIPIcs.APPROX/RANDOM.2025.56`, ECCC `TR25-061`
`https://eccc.weizmann.ac.il/report/2025/061/`), downstream of `PNP.MRS25NonAssocAlgebraCore`,
`PNP.MRS25HomogenizationCore`, `PNP.MRS25CommutativePITReductionCore`, and
`PNP.MRS25WhiteBoxAndClockedPITCore` (white-box `Theorem 3` lives in
`PNP.MRS25WhiteBoxAndClockedPITCore`; the `Type 0` clocked `GF(2)` decider `mrs25GF2PITLang`
lives in `PNP.MRS25ClockedGF2PITCore`):

1. **Basis-Isolating Weight Assignment (`Definition 7`, `Theorem 22`, `Claim 23`, `Lemma 24`):**
   - Defines `IsGateBasisIsolatingWeight` on constant-free unambiguous circuits
     `Ψ : AssocDAGCircuit F m` and proves `Lemma 24` (`substWeights wt Ψ.toMvPoly ≠ 0 ↔
     Ψ.toMvPoly ≠ 0`) over every `[Field F]`.
   - Constructs `1`-indexed `(m * d * s)^{O(Δ + 1)}` basis-isolating weights via `KS01` geometric
     isolation and `[MRS25-E2]`-corrected depth-by-depth greedy bases (`Claim 23` & `Theorem 22`).
2. **Deterministic Black-Box Hitting Sets (`Theorems 5, 4, 15`, `[MRS25-E1/E3]`, Cold-P2):**
   - Constructs black-box hitting sets of cardinality `(n * d * s)^{O(Δ + 1)}` over `[Field F]`
     under the explicit Cold-P2 field-size hypothesis `D_max < S.card` (zero field extensions):
     `Theorem 5` (unambiguous associative), `Theorem 4` (commutative nonassociative, `(2 : F) ≠ 0`,
     unknown degree + `0`-probe), and `Theorem 15` (noncommutative nonassociative over all fields).
-/

set_option autoImplicit false

namespace PNP.MRS25BlackBoxAndWhiteBoxPITTheorem

open scoped BigOperators
open PNP.MRS25WhiteBoxAndClockedPITCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.MRS25NonAssocAlgebraCore
open PNP.MRS25HomogenizationCore
open PNP.MRS25CommutativePITReductionCore
open PNP.KS01IsolatingWeightCore
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.RazShpilkaDeterministicNCPIT
open PNP.SchwartzZippelPIT

/-! ## Section 1: Basis-Isolating Weight Assignment (`Definition 7`, `Theorem 22`, `Claim 23`, `Lemma 24`) -/

/-- Monomial weight of a commutative parse tree `u : CommTree (Fin m)` under weight `wt`. -/
noncomputable def treeMonomWeight {m : Nat} (wt : Fin m → Nat) (u : CommTree (Fin m)) : Nat :=
  monomialWeight wt (commTreeMonom u)

/-- Gate-indexed coefficient vector `gateMonomVec Ψ (commTreeMonom u) : Fin Ψ.size → F`. -/
noncomputable def treeGateVec {F : Type} [CommSemiring F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (u : CommTree (Fin m)) : Fin Ψ.size → F :=
  gateMonomVec Ψ (commTreeMonom u)

/-- **`MRS25 Definition 7` (`IsGateBasisIsolatingWeight`):**
A weight function `wt : Fin m → Nat` is basis-isolating for `Ψ : AssocDAGCircuit F m` (witnessed
by `S ⊆ Ψ.allParseTrees.image commTreeMonom`) if `gateMonomVec Ψ` on `S` is `F`-linearly
independent, `wt` isolates all pairs in `S`, and every monomial `α ∉ S` lies in the `F`-span of
strictly lighter monomials in `S`. -/
def IsGateBasisIsolatingWeight (F : Type) [Field F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (wt : Fin m → Nat) (S : Finset (Fin m →₀ Nat)) : Prop :=
  S ⊆ Ψ.allParseTrees.image commTreeMonom ∧
  LinearIndependent F (fun α : S => gateMonomVec Ψ α.val) ∧
  IsIsolatingWeight wt S ∧
  ∀ α : Fin m →₀ Nat, α ∉ S →
    gateMonomVec Ψ α ∈ Submodule.span F (Set.image (gateMonomVec Ψ)
      ((S.filter fun β => monomialWeight wt β < monomialWeight wt α) : Set (Fin m →₀ Nat)))

/-- Any basis-isolating witness set `S` for `Ψ : AssocDAGCircuit F m` has `S.card ≤ Ψ.size`. -/
theorem isGateBasisIsolatingWeight_card_le {F : Type} [Field F] {m : Nat}
    {Ψ : AssocDAGCircuit F m} {wt : Fin m → Nat} {S : Finset (Fin m →₀ Nat)}
    (h : IsGateBasisIsolatingWeight F Ψ wt S) : S.card ≤ Ψ.size := by
  have hle := h.2.1.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
    Module.finrank_self, smul_eq_mul, mul_one] at hle
  exact hle

/-- **`MRS25 Lemma 24` (`lemma24_basis_isolating_nonzero_iff`):**
For any well-formed, constant-free `Ψ : AssocDAGCircuit F m` over any `[Field F]`, if `wt` is
basis-isolating for `Ψ`, then `substWeights wt Ψ.toMvPoly ≠ 0 ↔ Ψ.toMvPoly ≠ 0`. -/
theorem lemma24_basis_isolating_nonzero_iff {F : Type} [Field F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true)
    {wt : Fin m → Nat} {S : Finset (Fin m →₀ Nat)}
    (hbi : IsGateBasisIsolatingWeight F Ψ wt S) :
    substWeights wt Ψ.toMvPoly ≠ 0 ↔ Ψ.toMvPoly ≠ 0 := by
  classical
  constructor
  · intro hsub h0
    apply hsub
    dsimp only [substWeights]
    rw [h0, map_zero]
  · intro hne
    have hout : Ψ.out < Ψ.gates.length :=
      decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
    let outIdx : Fin Ψ.size := ⟨Ψ.out, hout⟩
    let φ : (Fin Ψ.size → F) →ₗ[F] F :=
      { toFun := fun v => v outIdx
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcoeff : ∀ α : Fin m →₀ Nat, Ψ.toMvPoly.coeff α = φ (gateMonomVec Ψ α) :=
      fun _ => rfl
    have hsupp_ne : Ψ.toMvPoly.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := Finset.exists_min_image Ψ.toMvPoly.support
      (monomialWeight wt) hsupp_ne
    have hmin_in_S : ∀ α ∈ Ψ.toMvPoly.support,
        monomialWeight wt α = monomialWeight wt α₀ → α ∈ S := by
      intro α hα_mem hα_wt
      by_contra hnotS
      have hspan := hbi.2.2.2 α hnotS
      have hker : gateMonomVec Ψ α ∈ LinearMap.ker φ := by
        refine (Submodule.span_le.mpr ?_) hspan
        rintro _ ⟨β, hβ_mem, rfl⟩
        have hβ_lt : monomialWeight wt β < monomialWeight wt α₀ := by
          have hlt := (Finset.mem_filter.mp hβ_mem).2
          omega
        have hβ_not : β ∉ Ψ.toMvPoly.support := fun hmem =>
          not_le_of_gt hβ_lt (hα₀_min β hmem)
        change φ (gateMonomVec Ψ β) = 0
        rw [← hcoeff β]
        exact MvPolynomial.notMem_support_iff.mp hβ_not
      rw [LinearMap.mem_ker, ← hcoeff α] at hker
      exact MvPolynomial.mem_support_iff.mp hα_mem hker
    have hα₀_S : α₀ ∈ S := hmin_in_S α₀ hα₀_mem rfl
    refine substWeights_ne_zero_of_hasIsolatedMonomial ⟨α₀, hα₀_mem, fun β hβ hne_β heq => ?_⟩
    have hβ_S : β ∈ S := hmin_in_S β hβ heq
    exact hne_β (hbi.2.2.1 β hβ_S α₀ hα₀_S heq)

private theorem assocGate_valid_idx {F : Type} {m : Nat}
    (gs : List (AssocGate F m)) (hwf : assocGatesValid 0 gs = true)
    {v : Nat} (hv : v < gs.length) : (gs[v]'hv).valid v = true := by
  have hgen : ∀ (l : List (AssocGate F m)) (idx k : Nat) (hk : k < l.length),
      assocGatesValid idx l = true → (l[k]'hk).valid (idx + k) = true := by
    intro l; induction l with
    | nil => intro _ _ hk _; simp at hk
    | cons g rest ih' =>
        intro idx k hk hl
        cases k with
        | zero => simp only [assocGatesValid, Bool.and_eq_true] at hl; simpa using hl.1
        | succ k' =>
            simp only [assocGatesValid, Bool.and_eq_true] at hl
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
              ih' (idx + 1) k' (Nat.lt_of_succ_lt_succ hk) hl.2
  simpa using hgen gs 0 v hv hwf

private theorem parseTrees_node_children {F : Type} {m : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) :
    ∀ {v : Nat}, v < Ψ.size → ∀ {L R : CommTree (Fin m)},
      commTreeNode L R ∈ Ψ.gateParseTrees v → L ∈ Ψ.allParseTrees ∧ R ∈ Ψ.allParseTrees := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv L R hmem
      have hgate := Ψ.gateParseTrees_gate hwf ⟨v, hv⟩
      change Ψ.gateParseTrees v = _ at hgate
      rw [hgate] at hmem
      have hval := assocGate_valid_idx Ψ.gates (Bool.and_eq_true _ _ |>.mp hwf).1 hv
      cases hg : Ψ.gates[v]'hv with
      | zero => rw [hg] at hmem; simp at hmem
      | const _ => rw [hg] at hmem; simp at hmem
      | var i =>
          rw [hg] at hmem; rw [Finset.mem_singleton] at hmem
          exact False.elim (commTreeNode_ne_leaf L R i hmem)
      | smul _ a =>
          rw [hg] at hmem hval
          simp only [AssocGate.valid, decide_eq_true_eq] at hval
          exact ih a hval (Nat.lt_trans hval hv) hmem
      | add a b =>
          rw [hg] at hmem hval
          simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          rcases Finset.mem_union.mp hmem with ha | hb
          · exact ih a hval.1 (Nat.lt_trans hval.1 hv) ha
          · exact ih b hval.2 (Nat.lt_trans hval.2 hv) hb
      | mul a b =>
          rw [hg] at hmem hval
          simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          rcases Finset.mem_image.mp hmem with ⟨⟨u₁, u₂⟩, hab, heq⟩
          rcases Finset.mem_product.mp hab with ⟨hu₁, hu₂⟩
          have ha_mem : ∀ u ∈ Ψ.gateParseTrees a, u ∈ Ψ.allParseTrees := fun u hu =>
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_trans hval.1 hv), hu⟩
          have hb_mem : ∀ u ∈ Ψ.gateParseTrees b, u ∈ Ψ.allParseTrees := fun u hu =>
            Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr (Nat.lt_trans hval.2 hv), hu⟩
          rcases commTreeNode_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha_mem u₁ hu₁, hb_mem u₂ hu₂⟩
          · exact ⟨hb_mem u₂ hu₂, ha_mem u₁ hu₁⟩

private theorem parseTrees_node_children_all {F : Type} {m : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) {L R : CommTree (Fin m)}
    (hmem : commTreeNode L R ∈ Ψ.allParseTrees) :
    L ∈ Ψ.allParseTrees ∧ R ∈ Ψ.allParseTrees := by
  rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, huv⟩
  exact parseTrees_node_children Ψ hwf (Finset.mem_range.mp hv) huv

private theorem finset_sum_square_split {α F : Type} [AddCommMonoid F] [DecidableEq α]
    (S : Finset α) (key : α → Nat) (hinj : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b)
    (g : α → α → F) :
    (∑ e ∈ S, ∑ f ∈ S, g e f) =
      (∑ e ∈ S, g e e) +
      (∑ e ∈ S, ∑ f ∈ S, if key e < key f then g e f + g f e else 0) := by
  classical
  have hpart : ∀ e ∈ S, ∀ f ∈ S, g e f =
      (if e = f then g e e else 0) + (if key e < key f then g e f else 0) +
      (if key f < key e then g e f else 0) := by
    intro e he f hf
    by_cases heq : e = f
    · subst heq; simp
    · have hne : key e ≠ key f := fun h => heq (hinj e he f hf h)
      rcases lt_trichotomy (key e) (key f) with h1 | h2 | h3
      · have hnot : ¬ key f < key e := not_lt.mpr (le_of_lt h1)
        simp [heq, h1, hnot]
      · exact absurd h2 hne
      · have hnot : ¬ key e < key f := not_lt.mpr (le_of_lt h3)
        simp [heq, hnot, h3]
  have hpart_sum : (∑ e ∈ S, ∑ f ∈ S, g e f) =
      ∑ e ∈ S, ∑ f ∈ S,
        ((if e = f then g e e else 0) + (if key e < key f then g e f else 0) +
          (if key f < key e then g e f else 0)) :=
    Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => hpart e he f hf
  have h1 : (∑ e ∈ S, ∑ f ∈ S, g e f) =
      (∑ e ∈ S, g e e) +
      (∑ e ∈ S, ∑ f ∈ S, if key e < key f then g e f else 0) +
      (∑ e ∈ S, ∑ f ∈ S, if key f < key e then g e f else 0) := by
    rw [hpart_sum]
    have hsplit : (∑ e ∈ S, ∑ f ∈ S,
        ((if e = f then g e e else 0) + (if key e < key f then g e f else 0) +
          (if key f < key e then g e f else 0))) =
        (∑ e ∈ S, ∑ f ∈ S, if e = f then g e e else 0) +
        (∑ e ∈ S, ∑ f ∈ S, if key e < key f then g e f else 0) +
        (∑ e ∈ S, ∑ f ∈ S, if key f < key e then g e f else 0) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit]
    congr 2
    refine Finset.sum_congr rfl fun e he => ?_
    exact Finset.sum_ite_eq S e (fun _ => g e e) |>.trans (by simp [he])
  rw [h1]
  have hswap : (∑ e ∈ S, ∑ f ∈ S, if key f < key e then g e f else 0) =
      (∑ e ∈ S, ∑ f ∈ S, if key e < key f then g f e else 0) := by
    rw [Finset.sum_comm]
  rw [hswap, add_assoc]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

private theorem foldl_treeGateVec_init {F : Type} [CommSemiring F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (xs : List (CommTree (Fin m) × F)) (b : Fin Ψ.size → F) :
    xs.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) b =
      b + xs.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) 0 := by
  induction xs generalizing b with
  | nil => simp
  | cons p rs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (b + p.2 • treeGateVec Ψ p.1), ih (p.2 • treeGateVec Ψ p.1), add_assoc]

private theorem foldl_treeGateVec_smul {F : Type} [CommSemiring F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (a : F) (xs : List (CommTree (Fin m) × F))
    (b : Fin Ψ.size → F) :
    a • xs.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) b =
      (xs.map fun p => (p.1, a * p.2)).foldl
        (fun acc p => acc + p.2 • treeGateVec Ψ p.1) (a • b) := by
  induction xs generalizing b with
  | nil => simp
  | cons p rs ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih (b + p.2 • treeGateVec Ψ p.1), smul_add, smul_smul]

private theorem span_to_foldl_list {F : Type} [Field F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (T : Finset (CommTree (Fin m))) (w : Fin Ψ.size → F)
    (hw : w ∈ Submodule.span F (Set.image (treeGateVec Ψ) (T : Set (CommTree (Fin m))))) :
    ∃ xs : List (CommTree (Fin m) × F),
      (∀ p ∈ xs, p.1 ∈ T) ∧ w = xs.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
      rcases hx with ⟨u, hu, rfl⟩
      exact ⟨[(u, 1)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hu,
        by simp⟩
  | zero => exact ⟨[], fun _ h => by simp at h, rfl⟩
  | add x y _ _ ihx ihy =>
      rcases ihx with ⟨xs1, h1, rfl⟩; rcases ihy with ⟨xs2, h2, rfl⟩
      refine ⟨xs1 ++ xs2, fun p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p), ?_⟩
      rw [List.foldl_append, foldl_treeGateVec_init Ψ xs2 (xs1.foldl _ 0)]
  | smul a x _ ihx =>
      rcases ihx with ⟨xs, h1, rfl⟩
      refine ⟨xs.map (fun p => (p.1, a * p.2)), fun p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact h1 q hq, ?_⟩
      simpa using foldl_treeGateVec_smul Ψ a xs 0

-- `[MRS25-E2]` multiplication-gate span step across ALL `[Field F]` (including `ZMod 2`).
private theorem span_of_mul_tree {F : Type} [Field F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) (huna : Ψ.IsUnambiguous)
    {wt : Fin m → Nat} {L R : CommTree (Fin m)} (hLR : commTreeNode L R ∈ Ψ.allParseTrees)
    {M_L M_R : Finset (CommTree (Fin m))}
    (hML : M_L ⊆ Ψ.allParseTrees) (hMR : M_R ⊆ Ψ.allParseTrees)
    (hML_eq : L = R → M_R = M_L)
    (hisoL : ∀ e₁ ∈ M_L, ∀ e₂ ∈ M_L, treeMonomWeight wt e₁ = treeMonomWeight wt e₂ → e₁ = e₂)
    (hL_span : treeGateVec Ψ L ∈ Submodule.span F (Set.image (treeGateVec Ψ)
      (M_L : Set (CommTree (Fin m)))))
    (hR_span : treeGateVec Ψ R ∈ Submodule.span F (Set.image (treeGateVec Ψ)
      (M_R : Set (CommTree (Fin m))))) :
    treeGateVec Ψ (commTreeNode L R) ∈ Submodule.span F (Set.image (treeGateVec Ψ)
      ((((M_L ×ˢ M_R).image fun p => commTreeNode p.1 p.2).filter fun u => u ∈ Ψ.allParseTrees :
        Finset (CommTree (Fin m))) : Set (CommTree (Fin m)))) := by
  classical
  let T_out : Finset (CommTree (Fin m)) :=
    ((M_L ×ˢ M_R).image fun p => commTreeNode p.1 p.2).filter fun u => u ∈ Ψ.allParseTrees
  have span_to_finset : ∀ (S : Finset (CommTree (Fin m))) (w : Fin Ψ.size → F),
      w ∈ Submodule.span F (Set.image (treeGateVec Ψ) (S : Set (CommTree (Fin m)))) →
      ∃ c : CommTree (Fin m) → F, w = ∑ e ∈ S, c e • treeGateVec Ψ e := by
    intro S w hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨e, he, rfl⟩
        have hsum : (∑ y ∈ S, (if y = e then (1 : F) else 0) • treeGateVec Ψ y) =
            treeGateVec Ψ e := by
          simp only [ite_smul, one_smul, zero_smul]
          rw [Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · exact absurd he hmem
        exact ⟨fun y => if y = e then 1 else 0, hsum.symm⟩
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
        rcases ih1 with ⟨c1, rfl⟩; rcases ih2 with ⟨c2, rfl⟩
        exact ⟨fun y => c1 y + c2 y, by simp [Finset.sum_add_distrib, add_smul]⟩
    | smul a _ _ ih =>
        rcases ih with ⟨c, rfl⟩
        exact ⟨fun y => a * c y, by simp [Finset.smul_sum, mul_smul]⟩
  have hLR_mem : L ∈ Ψ.allParseTrees ∧ R ∈ Ψ.allParseTrees :=
    parseTrees_node_children_all Ψ hwf hLR
  have hmul_zero : ∀ (v : Fin Ψ.size) {a b : Nat} (hv : Ψ.gates[v.val]'v.isLt = .mul a b)
      {x y : CommTree (Fin m)} (hx : x ∈ Ψ.allParseTrees) (hy : y ∈ Ψ.allParseTrees)
      (hnot : commTreeNode x y ∉ Ψ.allParseTrees),
      (Ψ.evalGateMv a).coeff (commTreeMonom x) * (Ψ.evalGateMv b).coeff (commTreeMonom y) = 0 := by
    intro v a b hv x y hx hy hnot
    by_contra hnz
    have hnz1 : (Ψ.evalGateMv a).coeff (commTreeMonom x) ≠ 0 := fun h => hnz (by simp [h])
    have hnz2 : (Ψ.evalGateMv b).coeff (commTreeMonom y) ≠ 0 := fun h => hnz (by simp [h])
    obtain ⟨x', hx', hmx⟩ := evalGateMv_support_subset_parseTrees Ψ huna.1 a _
      (MvPolynomial.mem_support_iff.mpr hnz1)
    obtain ⟨y', hy', hmy⟩ := evalGateMv_support_subset_parseTrees Ψ huna.1 b _
      (MvPolynomial.mem_support_iff.mpr hnz2)
    have hnode_v : commTreeNode x' y' ∈ Ψ.gateParseTrees v.val := by
      rw [Ψ.gateParseTrees_gate hwf v, hv]
      exact Finset.mem_image.mpr ⟨(x', y'), Finset.mem_product.mpr ⟨hx', hy'⟩, rfl⟩
    have hnode_all : commTreeNode x' y' ∈ Ψ.allParseTrees :=
      Finset.mem_biUnion.mpr ⟨v.val, Finset.mem_range.mpr v.isLt, hnode_v⟩
    have hxy := parseTrees_node_children_all Ψ hwf hnode_all
    have hxeq : x = x' := huna.2 x hx x' hxy.1 hmx.symm
    have hyeq : y = y' := huna.2 y hy y' hxy.2 hmy.symm
    subst hxeq; subst hyeq
    exact hnot hnode_all
  have hmul_pair : ∀ (v : Fin Ψ.size) {a b : Nat} (hv : Ψ.gates[v.val]'v.isLt = .mul a b)
      {u₁ u₂ : CommTree (Fin m)} (hu₁ : u₁ ∈ Ψ.allParseTrees) (hu₂ : u₂ ∈ Ψ.allParseTrees),
      (Ψ.evalGateMv a).coeff (commTreeMonom u₁) * (Ψ.evalGateMv b).coeff (commTreeMonom u₂) +
      (Ψ.evalGateMv a).coeff (commTreeMonom u₂) * (Ψ.evalGateMv b).coeff (commTreeMonom u₁) =
        if commTreeNode u₁ u₂ ∈ Ψ.allParseTrees then
          (if u₁ = u₂ then (2 : F) else 1) * treeGateVec Ψ (commTreeNode u₁ u₂) v
        else 0 := by
    intro v a b hv u₁ u₂ hu₁ hu₂
    by_cases hmem : commTreeNode u₁ u₂ ∈ Ψ.allParseTrees
    · have hem := (evalMul_coeff_unambiguous Ψ hwf huna v hv).2 u₁ u₂ hmem
      dsimp only at hem
      rw [← commTreeMonom_node] at hem
      change treeGateVec Ψ (commTreeNode u₁ u₂) v = _ at hem
      simp only [hmem, ↓reduceIte]
      by_cases heq : u₁ = u₂
      · subst heq; simp only [↓reduceIte] at hem ⊢; rw [hem]; ring
      · have hmne : commTreeMonom u₁ ≠ commTreeMonom u₂ := fun h => heq (huna.2 u₁ hu₁ u₂ hu₂ h)
        simp only [heq, hmne, ↓reduceIte, one_mul] at hem ⊢; exact hem.symm
    · have hnot2 : commTreeNode u₂ u₁ ∉ Ψ.allParseTrees := by
        rw [commTreeNode_comm]; exact hmem
      simp only [hmem, ↓reduceIte, hmul_zero v hv hu₁ hu₂ hmem,
        hmul_zero v hv hu₂ hu₁ hnot2, add_zero]
  have hdeg_var : ∀ (i : Fin m) {u₁ u₂ : CommTree (Fin m)},
      (MvPolynomial.X i : MvPolynomial (Fin m) F).coeff
        (commTreeMonom (commTreeNode u₁ u₂)) = 0 := by
    intro i u₁ u₂
    by_contra hne
    have hsupp : commTreeMonom (commTreeNode u₁ u₂) ∈
        (MvPolynomial.X i : MvPolynomial (Fin m) F).support :=
      MvPolynomial.mem_support_iff.mpr hne
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hsupp
    have hsum := congrArg (fun f : Fin m →₀ Nat => ∑ j : Fin m, f j) hsupp
    simp only [commTreeMonom_node, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
      commTreeMonom_sum_eq_deg, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hsum
    have := commTree_one_le_deg u₁; have := commTree_one_le_deg u₂; omega
  have hlinear_inv : ∀ (g : Nat) (hg : g < Ψ.size) (w : Fin Ψ.size → F),
      (∀ (v : Nat) (hv : v < Ψ.size) {a b : Nat} (_hv_mul : Ψ.gates[v]'hv = .mul a b),
        v ≤ g → w ⟨v, hv⟩ = treeGateVec Ψ (commTreeNode L R) ⟨v, hv⟩) →
      (∃ (xs : List (CommTree (Fin m) × F)),
        (∀ p ∈ xs, p.1 ∈ T_out) ∧
        w = xs.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) 0) →
      w ⟨g, hg⟩ = treeGateVec Ψ (commTreeNode L R) ⟨g, hg⟩ := by
    intro g; induction g using Nat.strongRecOn with
    | ind g ih =>
        intro hg w hmul hrepr
        have hgate := Ψ.evalGateMv_gate hwf ⟨g, hg⟩
        have hval := assocGate_valid_idx Ψ.gates (Bool.and_eq_true _ _ |>.mp hwf).1 hg
        rcases hrepr with ⟨xs, hxs_mem, hw_eq⟩
        have hfold_eval : ∀ (u : Nat) (hu : u < Ψ.size) (l : List (CommTree (Fin m) × F))
            (init : Fin Ψ.size → F),
            (l.foldl (fun acc p => acc + p.2 • treeGateVec Ψ p.1) init) ⟨u, hu⟩ =
              init ⟨u, hu⟩ + (l.map fun p => p.2 * treeGateVec Ψ p.1 ⟨u, hu⟩).sum := by
          intro u hu l init
          induction l generalizing init with
          | nil => simp
          | cons p rest ihr =>
              simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [ihr _]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hw_eval : ∀ (u : Nat) (hu : u < Ψ.size),
            w ⟨u, hu⟩ = (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨u, hu⟩).sum := fun u hu => by
          have hf := hfold_eval u hu xs 0
          rw [← hw_eq] at hf; simpa using hf
        cases hgg : Ψ.gates[g]'hg with
        | zero =>
            have hz : ∀ p ∈ xs, treeGateVec Ψ p.1 ⟨g, hg⟩ = 0 := fun p _ => by
              simp [treeGateVec, gateMonomVec, hgate, hgg]
            rw [hw_eval g hg, List.sum_eq_zero (fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; simp [hz p hp])]
            simp [treeGateVec, gateMonomVec, hgate, hgg]
        | const c => exact absurd hgg (huna.1 (Ψ.gates[g]'hg) (List.getElem_mem hg) c)
        | var i =>
            have hnod : ∀ p ∈ xs, treeGateVec Ψ p.1 ⟨g, hg⟩ = 0 := fun p hp => by
              rcases Finset.mem_image.mp (Finset.mem_filter.mp (hxs_mem p hp)).1 with ⟨⟨e, f⟩, _, heq⟩
              simp only [treeGateVec, gateMonomVec, hgate, hgg]
              change (MvPolynomial.X i : MvPolynomial (Fin m) F).coeff (commTreeMonom p.1) = 0
              rw [← heq]; exact hdeg_var i
            rw [hw_eval g hg, List.sum_eq_zero (fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; simp [hnod p hp])]
            simp only [treeGateVec, gateMonomVec, hgate, hgg]
            exact (hdeg_var i).symm
        | smul c a =>
            rw [hgg] at hval; simp only [AssocGate.valid, decide_eq_true_eq] at hval
            have ha_lt := Nat.lt_trans hval hg
            have iha := ih a hval ha_lt w
              (fun v hv _ _ hvm hle => hmul v hv hvm (hle.trans (le_of_lt hval))) ⟨xs, hxs_mem, hw_eq⟩
            have hev_a : ∀ t : CommTree (Fin m),
                treeGateVec Ψ t ⟨g, hg⟩ = c * treeGateVec Ψ t ⟨a, ha_lt⟩ := by
              intro t
              dsimp only [treeGateVec, gateMonomVec]
              rw [hgate, hgg, MvPolynomial.coeff_smul, smul_eq_mul]
            rw [hw_eval g hg]
            have hmap : (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨g, hg⟩).sum =
                c * (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨a, ha_lt⟩).sum := by
              clear iha hw_eval hxs_mem hw_eq
              induction xs with
              | nil => simp
              | cons p rest ihr' =>
                  simp only [List.map_cons, List.sum_cons, hev_a p.1]; rw [ihr']; ring
            rw [hmap, ← hw_eval a ha_lt, iha, hev_a (commTreeNode L R)]
        | add a b =>
            rw [hgg] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            have ha_lt := Nat.lt_trans hval.1 hg
            have hb_lt := Nat.lt_trans hval.2 hg
            have iha := ih a hval.1 ha_lt w
              (fun v hv _ _ hvm hle => hmul v hv hvm (hle.trans (le_of_lt hval.1))) ⟨xs, hxs_mem, hw_eq⟩
            have ihb := ih b hval.2 hb_lt w
              (fun v hv _ _ hvm hle => hmul v hv hvm (hle.trans (le_of_lt hval.2))) ⟨xs, hxs_mem, hw_eq⟩
            have hev_add : ∀ t : CommTree (Fin m),
                treeGateVec Ψ t ⟨g, hg⟩ = treeGateVec Ψ t ⟨a, ha_lt⟩ + treeGateVec Ψ t ⟨b, hb_lt⟩ := by
              intro t
              dsimp only [treeGateVec, gateMonomVec]
              rw [hgate, hgg]
              rfl
            have hmap : (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨g, hg⟩).sum =
                (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨a, ha_lt⟩).sum +
                (xs.map fun p => p.2 * treeGateVec Ψ p.1 ⟨b, hb_lt⟩).sum := by
              clear iha ihb hw_eval hxs_mem hw_eq
              induction xs with
              | nil => simp
              | cons p rest ihr' =>
                  simp only [List.map_cons, List.sum_cons, hev_add p.1]; rw [ihr']; ring
            rw [hw_eval g hg, hmap, ← hw_eval a ha_lt, ← hw_eval b hb_lt, iha, ihb,
              hev_add (commTreeNode L R)]
        | mul a b => exact hmul g hg hgg (le_refl g)
  by_cases hLR_eq : L = R
  · subst hLR_eq
    have hMR_eq : M_R = M_L := hML_eq rfl
    rw [hMR_eq] at hR_span hMR
    have hT_out_eq : T_out =
        ((M_L ×ˢ M_L).image fun p => commTreeNode p.1 p.2).filter fun u => u ∈ Ψ.allParseTrees := by
      simp [T_out, hMR_eq]
    obtain ⟨α, hα⟩ := span_to_finset M_L (treeGateVec Ψ L) hL_span
    let f_diag : CommTree (Fin m) → F := fun e =>
      if commTreeNode e e ∈ Ψ.allParseTrees then α e * α e else 0
    let f_off : CommTree (Fin m) → CommTree (Fin m) → F := fun e f =>
      if treeMonomWeight wt e < treeMonomWeight wt f ∧ commTreeNode e f ∈ Ψ.allParseTrees then
        α e * α f else 0
    let w : Fin Ψ.size → F :=
      (∑ e ∈ M_L, f_diag e • treeGateVec Ψ (commTreeNode e e)) +
      (∑ e ∈ M_L, ∑ f ∈ M_L, f_off e f • treeGateVec Ψ (commTreeNode e f))
    have hw_span : w ∈ Submodule.span F (Set.image (treeGateVec Ψ)
        (T_out : Set (CommTree (Fin m)))) := by
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun e he => ?_)
        (Submodule.sum_mem _ fun e he => Submodule.sum_mem _ fun f hf => ?_)
      · by_cases hm : commTreeNode e e ∈ Ψ.allParseTrees
        · simp only [f_diag, hm, ↓reduceIte]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨commTreeNode e e, hT_out_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(e, e), Finset.mem_product.mpr ⟨he, he⟩, rfl⟩, hm⟩, rfl⟩)
        · simp only [f_diag, hm, ↓reduceIte, zero_smul]; exact Submodule.zero_mem _
      · by_cases hm : treeMonomWeight wt e < treeMonomWeight wt f ∧ commTreeNode e f ∈ Ψ.allParseTrees
        · simp only [f_off, hm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨commTreeNode e f, hT_out_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(e, f), Finset.mem_product.mpr ⟨he, hf⟩, rfl⟩, hm.2⟩, rfl⟩)
        · dsimp only [f_off]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hm), zero_smul]
          exact Submodule.zero_mem _
    have hmul_eq : ∀ (v : Nat) (hv : v < Ψ.size) {a b : Nat} (hv_mul : Ψ.gates[v]'hv = .mul a b),
        w ⟨v, hv⟩ = treeGateVec Ψ (commTreeNode L L) ⟨v, hv⟩ := by
      intro v hv a b hv_mul
      have hval := assocGate_valid_idx Ψ.gates (Bool.and_eq_true _ _ |>.mp hwf).1 hv
      rw [hv_mul] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have ha_lt := Nat.lt_trans hval.1 hv; have hb_lt := Nat.lt_trans hval.2 hv
      have hLL := (evalMul_coeff_unambiguous Ψ hwf huna ⟨v, hv⟩ hv_mul).2 L L hLR
      dsimp only at hLL
      rw [← commTreeMonom_node] at hLL
      simp only [↓reduceIte] at hLL
      have ha_ev : (Ψ.evalGateMv a).coeff (commTreeMonom L) =
          ∑ e ∈ M_L, α e * (Ψ.evalGateMv a).coeff (commTreeMonom e) := by
        have := congrFun hα ⟨a, ha_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have hb_ev : (Ψ.evalGateMv b).coeff (commTreeMonom L) =
          ∑ f ∈ M_L, α f * (Ψ.evalGateMv b).coeff (commTreeMonom f) := by
        have := congrFun hα ⟨b, hb_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have hprod : (Ψ.evalGateMv a).coeff (commTreeMonom L) * (Ψ.evalGateMv b).coeff (commTreeMonom L) =
          ∑ e ∈ M_L, ∑ f ∈ M_L,
            (α e * α f) * ((Ψ.evalGateMv a).coeff (commTreeMonom e) *
              (Ψ.evalGateMv b).coeff (commTreeMonom f)) := by
        rw [ha_ev, hb_ev, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
      rw [show treeGateVec Ψ (commTreeNode L L) ⟨v, hv⟩ = _ from hLL, hprod,
        finset_sum_square_split M_L (treeMonomWeight wt) hisoL]
      dsimp only [w]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun e he => ?_
        by_cases hm : commTreeNode e e ∈ Ψ.allParseTrees
        · have hee := (evalMul_coeff_unambiguous Ψ hwf huna ⟨v, hv⟩ hv_mul).2 e e hm
          dsimp only at hee
          rw [← commTreeMonom_node] at hee
          simp only [↓reduceIte] at hee
          simp only [f_diag, hm, ↓reduceIte]
          change _ * (Ψ.evalGateMv v).coeff (commTreeMonom (commTreeNode e e)) = _
          rw [hee]
        · simp only [f_diag, hm, ↓reduceIte, zero_mul]
          rw [hmul_zero ⟨v, hv⟩ hv_mul (hML he) (hML he) hm, mul_zero]
      · refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
        by_cases hlt : treeMonomWeight wt e < treeMonomWeight wt f
        · have hne : e ≠ f := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          have hpair := hmul_pair ⟨v, hv⟩ hv_mul (hML he) (hML hf)
          simp only [hne, ↓reduceIte, one_mul] at hpair
          have hswap : α f * α e = α e * α f := mul_comm _ _
          by_cases hm : commTreeNode e f ∈ Ψ.allParseTrees
          · simp only [f_off, hlt, hm, and_self, ↓reduceIte] at hpair ⊢
            rw [hswap, ← mul_add, hpair]
          · simp only [f_off, hlt, hm, and_false, ↓reduceIte, zero_mul] at hpair ⊢
            rw [hswap, ← mul_add, hpair, mul_zero]
        · simp only [f_off, hlt, false_and, ↓reduceIte, zero_mul]
    have hall_eq : w = treeGateVec Ψ (commTreeNode L L) := by
      ext v
      exact hlinear_inv v.val v.isLt w (fun _ hv _ _ hm _ => hmul_eq _ hv hm)
        (span_to_foldl_list Ψ T_out w hw_span)
    exact hall_eq ▸ hw_span
  · obtain ⟨α, hα⟩ := span_to_finset M_L (treeGateVec Ψ L) hL_span
    obtain ⟨β, hβ⟩ := span_to_finset M_R (treeGateVec Ψ R) hR_span
    let c_ef : CommTree (Fin m) → CommTree (Fin m) → F := fun e f =>
      if commTreeNode e f ∈ Ψ.allParseTrees then α e * β f * (if e = f then 2 else 1) else 0
    let w : Fin Ψ.size → F :=
      ∑ e ∈ M_L, ∑ f ∈ M_R, c_ef e f • treeGateVec Ψ (commTreeNode e f)
    have hw_span : w ∈ Submodule.span F (Set.image (treeGateVec Ψ)
        (T_out : Set (CommTree (Fin m)))) :=
      Submodule.sum_mem _ fun e he => Submodule.sum_mem _ fun f hf => by
        by_cases hm : commTreeNode e f ∈ Ψ.allParseTrees
        · simp only [c_ef, hm, ↓reduceIte]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨commTreeNode e f, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨(e, f), Finset.mem_product.mpr ⟨he, hf⟩, rfl⟩, hm⟩, rfl⟩)
        · simp only [c_ef, hm, ↓reduceIte, zero_smul]; exact Submodule.zero_mem _
    have hmul_eq : ∀ (v : Nat) (hv : v < Ψ.size) {a b : Nat} (hv_mul : Ψ.gates[v]'hv = .mul a b),
        w ⟨v, hv⟩ = treeGateVec Ψ (commTreeNode L R) ⟨v, hv⟩ := by
      intro v hv a b hv_mul
      have hval := assocGate_valid_idx Ψ.gates (Bool.and_eq_true _ _ |>.mp hwf).1 hv
      rw [hv_mul] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have ha_lt := Nat.lt_trans hval.1 hv; have hb_lt := Nat.lt_trans hval.2 hv
      have hLRe := hmul_pair ⟨v, hv⟩ hv_mul hLR_mem.1 hLR_mem.2
      simp only [hLR, hLR_eq, ↓reduceIte, one_mul] at hLRe
      have ha_L : (Ψ.evalGateMv a).coeff (commTreeMonom L) =
          ∑ e ∈ M_L, α e * (Ψ.evalGateMv a).coeff (commTreeMonom e) := by
        have := congrFun hα ⟨a, ha_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have hb_R : (Ψ.evalGateMv b).coeff (commTreeMonom R) =
          ∑ f ∈ M_R, β f * (Ψ.evalGateMv b).coeff (commTreeMonom f) := by
        have := congrFun hβ ⟨b, hb_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have ha_R : (Ψ.evalGateMv a).coeff (commTreeMonom R) =
          ∑ f ∈ M_R, β f * (Ψ.evalGateMv a).coeff (commTreeMonom f) := by
        have := congrFun hβ ⟨a, ha_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have hb_L : (Ψ.evalGateMv b).coeff (commTreeMonom L) =
          ∑ e ∈ M_L, α e * (Ψ.evalGateMv b).coeff (commTreeMonom e) := by
        have := congrFun hα ⟨b, hb_lt⟩; simpa [treeGateVec, gateMonomVec] using this
      have hprod : (Ψ.evalGateMv a).coeff (commTreeMonom L) * (Ψ.evalGateMv b).coeff (commTreeMonom R) +
          (Ψ.evalGateMv a).coeff (commTreeMonom R) * (Ψ.evalGateMv b).coeff (commTreeMonom L) =
          ∑ e ∈ M_L, ∑ f ∈ M_R, (α e * β f) *
            ((Ψ.evalGateMv a).coeff (commTreeMonom e) * (Ψ.evalGateMv b).coeff (commTreeMonom f) +
             (Ψ.evalGateMv a).coeff (commTreeMonom f) * (Ψ.evalGateMv b).coeff (commTreeMonom e)) := by
        rw [ha_L, hb_R, ha_R, hb_L, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := M_R) (t := M_L), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [← hLRe, hprod]
      dsimp only [w]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
      rw [hmul_pair ⟨v, hv⟩ hv_mul (hML he) (hMR hf)]
      by_cases hm : commTreeNode e f ∈ Ψ.allParseTrees
      · simp only [c_ef, hm, ↓reduceIte]; ring
      · simp only [c_ef, hm, ↓reduceIte, zero_mul, mul_zero]
    have hall_eq : w = treeGateVec Ψ (commTreeNode L R) := by
      ext v
      exact hlinear_inv v.val v.isLt w (fun _ hv _ _ hm _ => hmul_eq _ hv hm)
        (span_to_foldl_list Ψ T_out w hw_span)
    exact hall_eq ▸ hw_span

private theorem greedy_tree_basis_on_isolated {F : Type} [Field F] {m : Nat}
    (Ψ : AssocDAGCircuit F m) (wt : Fin m → Nat) (T : Finset (CommTree (Fin m)))
    (hT : T ⊆ Ψ.allParseTrees)
    (hiso : ∀ u ∈ T, ∀ v ∈ T, treeMonomWeight wt u = treeMonomWeight wt v → u = v) :
    ∃ S : Finset (CommTree (Fin m)), S ⊆ T ∧ S ⊆ Ψ.allParseTrees ∧
      LinearIndependent F (fun u : S => treeGateVec Ψ u.val) ∧ S.card ≤ Ψ.size ∧
      (∀ u ∈ S, ∀ v ∈ S, treeMonomWeight wt u = treeMonomWeight wt v → u = v) ∧
      (∀ u ∈ T, u ∉ S →
        treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
          ((S.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set (CommTree (Fin m))))) := by
  classical
  let S : Finset (CommTree (Fin m)) := T.filter fun u =>
    treeGateVec Ψ u ∉ Submodule.span F (Set.image (treeGateVec Ψ)
      ((T.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set (CommTree (Fin m))))
  have hST : S ⊆ T := Finset.filter_subset _ T
  have hS_iso : ∀ u ∈ S, ∀ v ∈ S, treeMonomWeight wt u = treeMonomWeight wt v → u = v :=
    fun u hu v hv => hiso u (hST hu) v (hST hv)
  have hS_indep : LinearIndependent F (fun u : S => treeGateVec Ψ u.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let U : Finset S := Finset.univ.filter fun u : S => c u ≠ 0
    have hU_ne : U.Nonempty := by
      obtain ⟨u, hu⟩ := hne; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    obtain ⟨u₀, hu₀_U, hu₀_max⟩ := Finset.exists_max_image U (fun u : S => treeMonomWeight wt u.val) hU_ne
    have hc0 : c u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_U).2
    have hsum_U : ∑ u ∈ U, c u • treeGateVec Ψ u.val = 0 := by
      rw [← hc]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_
      have : c u = 0 := by by_contra hnz; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [this]
    have hsplit : c u₀ • treeGateVec Ψ u₀.val + ∑ u ∈ U.erase u₀, c u • treeGateVec Ψ u.val = 0 := by
      rw [Finset.add_sum_erase U (fun u => c u • treeGateVec Ψ u.val) hu₀_U]; exact hsum_U
    have hrew : treeGateVec Ψ u₀.val = ∑ u ∈ U.erase u₀, (-(c u₀)⁻¹ * c u) • treeGateVec Ψ u.val := by
      have h1 := eq_neg_of_add_eq_zero_left hsplit
      calc treeGateVec Ψ u₀.val = (c u₀)⁻¹ • (c u₀ • treeGateVec Ψ u₀.val) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c u₀)⁻¹ • (- ∑ u ∈ U.erase u₀, c u • treeGateVec Ψ u.val) := by rw [h1]
        _ = ∑ u ∈ U.erase u₀, (-(c u₀)⁻¹ * c u) • treeGateVec Ψ u.val := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun u _ => by rw [smul_smul, ← neg_smul, neg_mul]
    have hmem_span : treeGateVec Ψ u₀.val ∈ Submodule.span F (Set.image (treeGateVec Ψ)
        ((T.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u₀.val) : Set _)) := by
      rw [hrew]
      refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hne_u := (Finset.mem_erase.mp hu).1
      have hle := hu₀_max u (Finset.mem_erase.mp hu).2
      have hne_w : treeMonomWeight wt u.val ≠ treeMonomWeight wt u₀.val := fun heq =>
        hne_u (Subtype.ext (hS_iso u.val u.2 u₀.val u₀.2 heq))
      exact ⟨u.val, Finset.mem_filter.mpr ⟨hST u.2, lt_of_le_of_ne hle hne_w⟩, rfl⟩
    exact (Finset.mem_filter.mp u₀.2).2 hmem_span
  have hS_card : S.card ≤ Ψ.size := by
    have hle := hS_indep.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one] at hle
    exact hle
  have hT_span : ∀ (w : Nat) (u : CommTree (Fin m)), u ∈ T → treeMonomWeight wt u ≤ w →
      treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
        ((S.filter fun v => treeMonomWeight wt v ≤ treeMonomWeight wt u) : Set _)) ∧
      (u ∉ S → treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
        ((S.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set _))) := by
    intro w; induction w with
    | zero =>
        intro u hu hw0
        have h0 : treeMonomWeight wt u = 0 := Nat.eq_zero_of_le_zero hw0
        have hlt_emp : T.filter (fun v => treeMonomWeight wt v < treeMonomWeight wt u) = ∅ := by
          ext v; simp [h0]
        by_cases huS : u ∈ S
        · exact ⟨Submodule.subset_span ⟨u, Finset.mem_filter.mpr ⟨huS, le_refl _⟩, rfl⟩, fun h => absurd huS h⟩
        · have hmem0 : treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
              ((T.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set _)) := by
            by_contra hnot; exact huS (Finset.mem_filter.mpr ⟨hu, hnot⟩)
          rw [hlt_emp, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem0
          exact ⟨hmem0 ▸ Submodule.zero_mem _, fun _ => hmem0 ▸ Submodule.zero_mem _⟩
    | succ w ih =>
        intro u hu hle
        by_cases huS : u ∈ S
        · exact ⟨Submodule.subset_span ⟨u, Finset.mem_filter.mpr ⟨huS, le_refl _⟩, rfl⟩, fun h => absurd huS h⟩
        · have hmemT : treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
              ((T.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set _)) := by
            by_contra hnot; exact huS (Finset.mem_filter.mpr ⟨hu, hnot⟩)
          have hstrict : treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
              ((S.filter fun v => treeMonomWeight wt v < treeMonomWeight wt u) : Set _)) := by
            refine (Submodule.span_le.mpr ?_) hmemT
            rintro _ ⟨v, hv, rfl⟩
            have hvT := (Finset.mem_filter.mp hv).1
            have hv_lt := (Finset.mem_filter.mp hv).2
            refine Submodule.span_mono ?_ (ih v hvT (by omega)).1
            rintro _ ⟨η, hη, rfl⟩
            exact ⟨η, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hη).1,
              lt_of_le_of_lt (Finset.mem_filter.mp hη).2 hv_lt⟩, rfl⟩
          refine ⟨Submodule.span_mono ?_ hstrict, fun _ => hstrict⟩
          rintro _ ⟨η, hη, rfl⟩
          exact ⟨η, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hη).1,
            le_of_lt (Finset.mem_filter.mp hη).2⟩, rfl⟩
  exact ⟨S, hST, Finset.Subset.trans hST hT, hS_indep, hS_card, hS_iso,
    fun u hu => (hT_span (treeMonomWeight wt u) u hu (le_refl _)).2⟩

/-- Candidate-set cardinality bound `s^2 * (Δ + 1)` for `Claim 23` / `Theorem 22`. -/
def mrs25CandK (s Δ : Nat) : Nat :=
  s * s * (Δ + 1)

/-- Explicit `KS01` prime `p = ksPrimeAbove (max d ((m - 1) * (s^2 * (Δ + 1))^2))` used across all
`Δ + 1` stages of `Claim 23`. -/
def mrs25BaseP (m d s Δ : Nat) : Nat :=
  ksPrimeAbove (max d ((m - 1) * (mrs25CandK s Δ) ^ 2))

/-- Explicit `B`-adic base `(d + 1) * max m (mrs25BaseP m d s Δ) + 1` guaranteeing strict order
preservation across stages `0 .. Δ + 1`. -/
def mrs25BaseB (m d s Δ : Nat) : Nat :=
  (d + 1) * max m (mrs25BaseP m d s Δ) + 1

/-- Explicit `geomWeight` search count `(m - 1) * (s^2 * (Δ + 1))^2 + 1` per stage. -/
def mrs25TupleBoundN (m s Δ : Nat) : Nat :=
  (m - 1) * (mrs25CandK s Δ) ^ 2 + 1

/-- Recursive prefix weight vector from `1`-indexed leaf weights `i ↦ i.val + 1` and `j` stages of
`geomWeight m (ks r) p` (`mrs25PrefixWeight`). -/
def mrs25PrefixWeight (m d s Δ : Nat) (ks : Nat → Nat) : Nat → Fin m → Nat
  | 0, i => i.val + 1
  | j + 1, i => mrs25BaseB m d s Δ * mrs25PrefixWeight m d s Δ ks j i +
      geomWeight m (ks j) (mrs25BaseP m d s Δ) i

/-- Full `Δ + 1`-stage tuple weight vector `mrs25TupleWeight m d s Δ ks : Fin m → Nat`. -/
def mrs25TupleWeight (m d s Δ : Nat) (ks : Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ)) : Fin m → Nat :=
  mrs25PrefixWeight m d s Δ (fun j => if h : j < Δ + 1 then (ks ⟨j, h⟩).val else 0) (Δ + 1)

/-- Every coordinate of `mrs25PrefixWeight` is strictly positive (`[MRS25-E4]`) and bounded by
`B ^ (t + 1) ≤ (m * d * s)^{O(t + 1)}`. -/
theorem mrs25PrefixWeight_bounds (m d s Δ : Nat) (ks : Nat → Nat) :
    ∀ t (i : Fin m), 1 ≤ mrs25PrefixWeight m d s Δ ks t i ∧
      mrs25PrefixWeight m d s Δ ks t i < mrs25BaseB m d s Δ ^ (t + 1) := by
  intro t
  induction t with
  | zero =>
      intro i
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      change mrs25PrefixWeight m d s Δ ks 0 i < mrs25BaseB m d s Δ ^ 1
      rw [pow_one]
      dsimp only [mrs25PrefixWeight, mrs25BaseB]
      have him : i.val + 1 ≤ m := i.isLt
      have hm_le : m ≤ (d + 1) * max m (mrs25BaseP m d s Δ) :=
        le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
      exact Nat.lt_of_le_of_lt him (Nat.lt_succ_of_le hm_le)
  | succ t ih =>
      intro i
      obtain ⟨hlo, hhi⟩ := ih i
      let B := mrs25BaseB m d s Δ
      let p := mrs25BaseP m d s Δ
      have hp_pos : 0 < p := (ksPrimeAbove_prime _).pos
      have hgeom : geomWeight m (ks t) p i < p := Nat.mod_lt _ hp_pos
      have hpB : p ≤ B := by
        dsimp only [B, p, mrs25BaseB]
        exact le_trans (le_trans (le_max_right m _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)))
          (Nat.le_succ _)
      have hB1 : 1 ≤ B := by dsimp only [B, mrs25BaseB]; omega
      refine ⟨?_, ?_⟩
      · change 1 ≤ B * mrs25PrefixWeight m d s Δ ks t i + geomWeight m (ks t) p i
        have := Nat.mul_le_mul hB1 hlo
        omega
      · change B * mrs25PrefixWeight m d s Δ ks t i + geomWeight m (ks t) p i < B ^ (t + 2)
        have h1 : mrs25PrefixWeight m d s Δ ks t i + 1 ≤ B ^ (t + 1) := hhi
        have h2 : B * mrs25PrefixWeight m d s Δ ks t i + B ≤ B ^ (t + 2) := by
          rw [pow_succ']
          calc B * mrs25PrefixWeight m d s Δ ks t i + B
              = B * (mrs25PrefixWeight m d s Δ ks t i + 1) := by ring
            _ ≤ B * B ^ (t + 1) := Nat.mul_le_mul_left B h1
        have hgp : geomWeight m (ks t) p i < B := lt_of_lt_of_le hgeom hpB
        omega

private theorem monomialWeight_step_add {m : Nat} (B : Nat) (w₁ w₂ : Fin m → Nat) (α : Fin m →₀ Nat) :
    monomialWeight (fun i => B * w₁ i + w₂ i) α = B * monomialWeight w₁ α + monomialWeight w₂ α := by
  simp only [monomialWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem treeMonomWeight_node {m : Nat} (wt : Fin m → Nat) (L R : CommTree (Fin m)) :
    treeMonomWeight wt (commTreeNode L R) = treeMonomWeight wt L + treeMonomWeight wt R := by
  simp only [treeMonomWeight, commTreeMonom_node, monomialWeight, Finsupp.coe_add, Pi.add_apply,
    Nat.add_mul, Finset.sum_add_distrib]

private theorem mrs25PrefixWeight_step_lt {m d s Δ : Nat} (ks : Nat → Nat)
    {j : Nat} {α β : Fin m →₀ Nat}
    (hdegα : ∑ i : Fin m, α i ≤ d) (_hdegβ : ∑ i : Fin m, β i ≤ d) :
    (monomialWeight (mrs25PrefixWeight m d s Δ ks j) α <
      monomialWeight (mrs25PrefixWeight m d s Δ ks j) β →
      monomialWeight (mrs25PrefixWeight m d s Δ ks (j + 1)) α <
      monomialWeight (mrs25PrefixWeight m d s Δ ks (j + 1)) β) := by
  intro hlt
  let B := mrs25BaseB m d s Δ
  let p := mrs25BaseP m d s Δ
  have hp_pos : 0 < p := (ksPrimeAbove_prime _).pos
  have hbound : ∀ (γ : Fin m →₀ Nat), ∑ i : Fin m, γ i ≤ d →
      monomialWeight (geomWeight m (ks j) p) γ < B := by
    intro γ hg
    have hsum : monomialWeight (geomWeight m (ks j) p) γ ≤ d * p := by
      calc monomialWeight (geomWeight m (ks j) p) γ
          = ∑ i : Fin m, γ i * geomWeight m (ks j) p i := rfl
        _ ≤ ∑ i : Fin m, γ i * p := Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (le_of_lt (Nat.mod_lt _ hp_pos))
        _ = (∑ i : Fin m, γ i) * p := (Finset.sum_mul _ _ _).symm
        _ ≤ d * p := Nat.mul_le_mul_right p hg
    have hp_le : p ≤ max m p := le_max_right m p
    have hdp : d * p < (d + 1) * max m p + 1 := by
      have : d * p ≤ d * max m p := Nat.mul_le_mul_left d hp_le
      have : d * max m p ≤ (d + 1) * max m p := Nat.mul_le_mul_right _ (Nat.le_succ d)
      omega
    exact lt_of_le_of_lt hsum hdp
  have h1 : monomialWeight (mrs25PrefixWeight m d s Δ ks (j + 1)) α =
      B * monomialWeight (mrs25PrefixWeight m d s Δ ks j) α +
      monomialWeight (geomWeight m (ks j) p) α := by
    exact monomialWeight_step_add B _ _ α
  have h2 : monomialWeight (mrs25PrefixWeight m d s Δ ks (j + 1)) β =
      B * monomialWeight (mrs25PrefixWeight m d s Δ ks j) β +
      monomialWeight (geomWeight m (ks j) p) β := by
    exact monomialWeight_step_add B _ _ β
  have hα_lt := hbound α hdegα
  have hmult : B * (monomialWeight (mrs25PrefixWeight m d s Δ ks j) α + 1) ≤
      B * monomialWeight (mrs25PrefixWeight m d s Δ ks j) β := Nat.mul_le_mul_left B hlt
  rw [Nat.mul_add, Nat.mul_one] at hmult
  omega

private theorem mrs25PrefixWeight_mono_lt {m d s Δ : Nat} (ks : Nat → Nat)
    {j t : Nat} (hjt : j ≤ t) {α β : Fin m →₀ Nat}
    (hdegα : ∑ i : Fin m, α i ≤ d) (hdegβ : ∑ i : Fin m, β i ≤ d)
    (hlt : monomialWeight (mrs25PrefixWeight m d s Δ ks j) α <
      monomialWeight (mrs25PrefixWeight m d s Δ ks j) β) :
    monomialWeight (mrs25PrefixWeight m d s Δ ks t) α <
      monomialWeight (mrs25PrefixWeight m d s Δ ks t) β := by
  induction t with
  | zero => have hj0 := Nat.le_zero.mp hjt; subst hj0; exact hlt
  | succ t ih =>
      rcases Nat.le_succ_iff.mp hjt with hj | rfl
      · exact mrs25PrefixWeight_step_lt ks hdegα hdegβ (ih hj)
      · exact hlt

private theorem mrs25PrefixWeight_isolates_step {m d s Δ : Nat} (ks : Nat → Nat)
    {j : Nat} {M : Finset (Fin m →₀ Nat)}
    (hdeg : ∀ α ∈ M, ∑ i : Fin m, α i ≤ d)
    (hiso : IsIsolatingWeight (geomWeight m (ks j) (mrs25BaseP m d s Δ)) M) :
    IsIsolatingWeight (mrs25PrefixWeight m d s Δ ks (j + 1)) M := by
  let B := mrs25BaseB m d s Δ
  let p := mrs25BaseP m d s Δ
  have hp_pos : 0 < p := (ksPrimeAbove_prime _).pos
  have hltB : ∀ α ∈ M, monomialWeight (geomWeight m (ks j) p) α < B := fun α hα => by
    have hsum : monomialWeight (geomWeight m (ks j) p) α ≤ d * p := by
      calc monomialWeight (geomWeight m (ks j) p) α
          = ∑ i : Fin m, α i * geomWeight m (ks j) p i := rfl
        _ ≤ ∑ i : Fin m, α i * p := Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (le_of_lt (Nat.mod_lt _ hp_pos))
        _ = (∑ i : Fin m, α i) * p := (Finset.sum_mul _ _ _).symm
        _ ≤ d * p := Nat.mul_le_mul_right p (hdeg α hα)
    have hdp : d * p < (d + 1) * max m p + 1 := by
      have : d * p ≤ d * max m p := Nat.mul_le_mul_left d (le_max_right m p)
      have : d * max m p ≤ (d + 1) * max m p := Nat.mul_le_mul_right _ (Nat.le_succ d)
      omega
    exact lt_of_le_of_lt hsum hdp
  intro α hα β hβ heq
  rw [show mrs25PrefixWeight m d s Δ ks (j + 1) =
    fun i => B * mrs25PrefixWeight m d s Δ ks j i + geomWeight m (ks j) p i from rfl,
    monomialWeight_step_add, monomialWeight_step_add] at heq
  have hmod : monomialWeight (geomWeight m (ks j) p) α =
      monomialWeight (geomWeight m (ks j) p) β := by
    have h1 := hltB α hα; have h2 := hltB β hβ
    have hm1 := congrArg (· % B) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm1
    exact hm1
  exact hiso α hα β hβ hmod

/-- **`MRS25 Claim 23 & Theorem 22` (`theorem22_basis_isolating_weight_bounds`):**
Generalized form of Theorem 22 over arbitrary size/depth upper bounds `s ≥ Ψ.size` and
`Δ ≥ Ψ.maxProdDepth`: yields a fixed-domain tuple `ks : Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ)`
whose weight assignment `wt := mrs25TupleWeight m d s Δ ks` is basis-isolating for `Ψ`, bounded by
`(mrs25BaseB m d s Δ) ^ (Δ + 2)`, and preserves nonzeroness under univariate weight substitution. -/
theorem theorem22_basis_isolating_weight_bounds {F : Type} [Field F] {m d s Δ : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) (huna : Ψ.IsUnambiguous)
    (hs : Ψ.size ≤ s) (hΔ : Ψ.maxProdDepth ≤ Δ)
    (hdeg : ∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) :
    ∃ (ks : Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ))
      (S : Finset (Fin m →₀ Nat)),
      let wt := mrs25TupleWeight m d s Δ ks
      IsGateBasisIsolatingWeight F Ψ wt S ∧ S.card ≤ Ψ.size ∧
      (∀ i : Fin m, 1 ≤ wt i ∧ wt i < mrs25BaseB m d s Δ ^ (Δ + 2)) ∧
      (substWeights wt Ψ.toMvPoly ≠ 0 ↔ Ψ.toMvPoly ≠ 0) := by
  classical
  let K := mrs25CandK s Δ
  let p := mrs25BaseP m d s Δ
  let N := mrs25TupleBoundN m s Δ
  have hp_prime : p.Prime := ksPrimeAbove_prime _
  have hp_d : d < p := lt_of_le_of_lt (le_max_left _ _) (lt_ksPrimeAbove _)
  have hp_mK2 : (m - 1) * K ^ 2 < p := lt_of_le_of_lt (le_max_right _ _) (lt_ksPrimeAbove _)
  have htree_sum : ∀ u ∈ Ψ.allParseTrees, ∑ i : Fin m, commTreeMonom u i ≤ d := fun u hu => by
    rw [commTreeMonom_sum_eq_deg]; exact hdeg u hu
  have htree_indiv : ∀ T : Finset (CommTree (Fin m)), T ⊆ Ψ.allParseTrees →
      ∀ α ∈ T.image commTreeMonom, ∀ i : Fin m, α i ≤ d := by
    intro T hT α hα i
    rcases Finset.mem_image.mp hα with ⟨u, hu, rfl⟩
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (htree_sum u (hT hu))
  have isolate_from_ks01 : ∀ T : Finset (CommTree (Fin m)), T ⊆ Ψ.allParseTrees → T.card ≤ K →
      ∃ k < N, ∀ u ∈ T, ∀ v ∈ T,
        monomialWeight (geomWeight m k p) (commTreeMonom u) =
          monomialWeight (geomWeight m k p) (commTreeMonom v) → u = v := by
    intro T hT hcard
    have hcard_img : (T.image commTreeMonom).card ≤ K := le_trans Finset.card_image_le hcard
    obtain ⟨k, hk, hiso⟩ := ks01_geom_all_pairs_isolation hp_prime hp_d hp_mK2 hcard_img
      (htree_indiv T hT)
    refine ⟨k, hk, fun u hu v hv heq => huna.2 u (hT hu) v (hT hv)
      (hiso _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv) heq)⟩
  -- Inductive layer invariant up to depth `j ≤ Δ`.
  have hstage : ∀ j : Nat, j ≤ Δ →
      ∃ (ks : Nat → Nat) (M : Nat → Finset (CommTree (Fin m))),
        (∀ r ≤ j, M r ⊆ Ψ.allParseTrees ∧ (∀ u ∈ M r, commTreeProdDepth u = r) ∧ (M r).card ≤ s) ∧
        (∀ r ≤ j, ∀ u ∈ M r, ∀ v ∈ M r,
          treeMonomWeight (mrs25PrefixWeight m d s Δ ks r) u =
            treeMonomWeight (mrs25PrefixWeight m d s Δ ks r) v → u = v) ∧
        (∀ r ≤ j, ∀ u ∈ Ψ.allParseTrees, commTreeProdDepth u = r → u ∉ M r →
          treeGateVec Ψ u ∈ Submodule.span F (Set.image (treeGateVec Ψ)
            (((M r).filter fun v =>
              treeMonomWeight (mrs25PrefixWeight m d s Δ ks r) v <
                treeMonomWeight (mrs25PrefixWeight m d s Δ ks r) u) : Set _))) ∧
        (∀ r, r < j → ks r < N) := by
    intro j
    induction j with
    | zero =>
        intro _
        let T₀ : Finset (CommTree (Fin m)) := Ψ.allParseTrees.filter fun u => commTreeProdDepth u = 0
        have hT₀ : T₀ ⊆ Ψ.allParseTrees := Finset.filter_subset _ _
        have hT₀_iso : ∀ u ∈ T₀, ∀ v ∈ T₀,
            treeMonomWeight (mrs25PrefixWeight m d s Δ (fun _ => 0) 0) u =
              treeMonomWeight (mrs25PrefixWeight m d s Δ (fun _ => 0) 0) v → u = v := by
          intro u hu v hv heq
          have hu_dep : commTreeProdDepth u = 0 := (Finset.mem_filter.mp hu).2
          have hv_dep : commTreeProdDepth v = 0 := (Finset.mem_filter.mp hv).2
          have leaf_of_dep0 : ∀ w : CommTree (Fin m), commTreeProdDepth w = 0 →
              ∃ i : Fin m, w = commTreeLeaf i := by
            intro w hw
            refine Quotient.inductionOn w (fun t ht => ?_) hw
            cases t with
            | leaf i => exact ⟨i, rfl⟩
            | node l r =>
                change treeProdDepth (l.node r) = 0 at ht
                simp [treeProdDepth] at ht
          obtain ⟨i₁, rfl⟩ := leaf_of_dep0 u hu_dep
          obtain ⟨i₂, rfl⟩ := leaf_of_dep0 v hv_dep
          simp only [treeMonomWeight, mrs25PrefixWeight, commTreeMonom_leaf, monomialWeight,
            Finsupp.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            one_mul, Nat.add_right_cancel_iff, Fin.val_inj] at heq
          exact congrArg commTreeLeaf heq
        obtain ⟨M₀, hM₀_T, hM₀_all, _, hM₀_card, hM₀_iso, hM₀_span⟩ :=
          greedy_tree_basis_on_isolated Ψ (mrs25PrefixWeight m d s Δ (fun _ => 0) 0) T₀ hT₀ hT₀_iso
        refine ⟨fun _ => 0, fun _ => M₀, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · intro r hr; have hr0 := Nat.le_zero.mp hr; subst hr0
          exact ⟨hM₀_all, fun u hu => (Finset.mem_filter.mp (hM₀_T hu)).2, le_trans hM₀_card hs⟩
        · intro r hr; have hr0 := Nat.le_zero.mp hr; subst hr0; exact hM₀_iso
        · intro r hr u hu hdu hu_not; have hr0 := Nat.le_zero.mp hr; subst hr0
          exact hM₀_span u (Finset.mem_filter.mpr ⟨hu, hdu⟩) hu_not
    | succ j ih =>
        intro hj
        obtain ⟨ks_prev, M_prev, hM_info, hM_iso, hM_span, hks_lt⟩ := ih (Nat.le_of_succ_le hj)
        let C_next : Finset (CommTree (Fin m)) :=
          ((M_prev j ×ˢ ((Finset.range (j + 1)).biUnion M_prev)).image fun p => commTreeNode p.1 p.2).filter
            fun u => u ∈ Ψ.allParseTrees ∧ commTreeProdDepth u = j + 1
        have hC_sub : C_next ⊆ Ψ.allParseTrees := fun u hu => (Finset.mem_filter.mp hu).2.1
        have hC_card : C_next.card ≤ K := by
          have hs_pos : 1 ≤ s := by
            have hout : Ψ.out < Ψ.gates.length := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
            exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hout)) hs
          have h1 : C_next.card ≤ (M_prev j ×ˢ ((Finset.range (j + 1)).biUnion M_prev)).card :=
            le_trans (Finset.card_filter_le _ _) Finset.card_image_le
          have h2 : ((Finset.range (j + 1)).biUnion M_prev).card ≤ (j + 1) * s := by
            calc ((Finset.range (j + 1)).biUnion M_prev).card
                ≤ ∑ r ∈ Finset.range (j + 1), (M_prev r).card := Finset.card_biUnion_le
              _ ≤ ∑ _r ∈ Finset.range (j + 1), s :=
                  Finset.sum_le_sum fun r hr => (hM_info r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).2.2
              _ = (j + 1) * s := by simp
          rw [Finset.card_product] at h1
          have h3 : (M_prev j).card * ((j + 1) * s) ≤ s * ((Δ + 1) * s) :=
            Nat.mul_le_mul (hM_info j (le_refl j)).2.2 (Nat.mul_le_mul (by omega) (le_refl s))
          have h4 : s * ((Δ + 1) * s) = K := by dsimp only [K, mrs25CandK]; ring
          exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_trans h3 (le_of_eq h4)))
        obtain ⟨k_new, hk_new, hiso_C⟩ := isolate_from_ks01 C_next hC_sub hC_card
        let ks_next : Nat → Nat := fun r => if r = j then k_new else ks_prev r
        have hpref_prev : ∀ r ≤ j, mrs25PrefixWeight m d s Δ ks_next r = mrs25PrefixWeight m d s Δ ks_prev r := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r' ihr =>
              have hr'_lt : r' < j := by omega
              have hne : r' ≠ j := ne_of_lt hr'_lt
              simp only [mrs25PrefixWeight, ihr (Nat.le_of_succ_le hr), ks_next, hne, ↓reduceIte]
        have hpref_j1 : mrs25PrefixWeight m d s Δ ks_next (j + 1) =
            fun i => mrs25BaseB m d s Δ * mrs25PrefixWeight m d s Δ ks_prev j i + geomWeight m k_new p i := by
          funext i
          dsimp only [mrs25PrefixWeight, p]
          rw [hpref_prev j (le_refl j)]
          simp only [ks_next, ↓reduceIte]
        have hiso_next_C : ∀ u ∈ C_next, ∀ v ∈ C_next,
            treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) u =
              treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) v → u = v := by
          intro u hu v hv heq
          have hiso_img : IsIsolatingWeight (geomWeight m k_new p) (C_next.image commTreeMonom) := by
            intro α hα β hβ heq'
            rcases Finset.mem_image.mp hα with ⟨u', hu', rfl⟩
            rcases Finset.mem_image.mp hβ with ⟨v', hv', rfl⟩
            exact congrArg commTreeMonom (hiso_C u' hu' v' hv' heq')
          have h1 := mrs25PrefixWeight_isolates_step (m := m) (d := d) (s := s) (Δ := Δ) (j := j) ks_next
            (fun α hα => by rcases Finset.mem_image.mp hα with ⟨u', hu', rfl⟩; exact htree_sum u' (hC_sub hu'))
            (by simpa only [ks_next, ↓reduceIte, p] using hiso_img)
          exact huna.2 u (hC_sub hu) v (hC_sub hv) (h1 _ (Finset.mem_image_of_mem _ hu) _
            (Finset.mem_image_of_mem _ hv) heq)
        obtain ⟨M_new, hM_new_C, hM_new_all, _, hM_new_card, hM_new_iso, hM_new_span⟩ :=
          greedy_tree_basis_on_isolated Ψ (mrs25PrefixWeight m d s Δ ks_next (j + 1)) C_next hC_sub hiso_next_C
        let M_next : Nat → Finset (CommTree (Fin m)) := fun r => if r = j + 1 then M_new else M_prev r
        refine ⟨ks_next, M_next, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases Nat.le_succ_iff.mp hr with hrj | rfl
          · have hne : r ≠ j + 1 := by omega
            simp only [M_next, hne, ↓reduceIte]; exact hM_info r hrj
          · simp only [M_next, ↓reduceIte]
            exact ⟨hM_new_all, fun u hu => (Finset.mem_filter.mp (hM_new_C hu)).2.2,
              le_trans hM_new_card hs⟩
        · intro r hr
          rcases Nat.le_succ_iff.mp hr with hrj | rfl
          · have hne : r ≠ j + 1 := by omega
            simp only [M_next, hne, ↓reduceIte, hpref_prev r hrj]; exact hM_iso r hrj
          · simp only [M_next, ↓reduceIte]; exact hM_new_iso
        · intro r hr u hu hdu hu_not
          rcases Nat.le_succ_iff.mp hr with hrj | rfl
          · have hne : r ≠ j + 1 := by omega
            simp only [M_next, hne, ↓reduceIte, hpref_prev r hrj] at hu_not ⊢
            exact hM_span r hrj u hu hdu hu_not
          · simp only [M_next, ↓reduceIte] at hu_not ⊢
            by_cases huC : u ∈ C_next
            · refine Submodule.span_mono ?_ (hM_new_span u huC hu_not)
              rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
            · -- Decompose `u = commTreeNode L R` (`L` at depth `j`, `R` at depth `r' ≤ j`),
              -- then expand via `span_of_mul_tree`.
              have hnode : ∃ L R : CommTree (Fin m),
                  u = commTreeNode L R ∧ commTreeProdDepth L = j ∧ commTreeProdDepth R ≤ j := by
                refine Quotient.inductionOn u (fun t ht => ?_) hdu
                cases t with
                | leaf i =>
                    change treeProdDepth (.leaf i) = j + 1 at ht
                    simp [treeProdDepth] at ht
                | node l r =>
                    let L := Quotient.mk (commTreeSetoid (Fin m)) l
                    let R := Quotient.mk (commTreeSetoid (Fin m)) r
                    have hcm : (Quotient.mk (commTreeSetoid (Fin m)) (l.node r) :
                        CommTree (Fin m)) = commTreeNode L R := rfl
                    rw [hcm, commTreeProdDepth_node] at ht
                    by_cases hl : commTreeProdDepth L = j
                    · exact ⟨L, R, rfl, hl, by omega⟩
                    · exact ⟨R, L, (commTreeNode_comm R L).symm, by omega, by omega⟩
              obtain ⟨L, R, rfl, hdL, hdR⟩ := hnode
              obtain ⟨hL_all, hR_all⟩ := parseTrees_node_children_all Ψ hwf hu
              let r' := commTreeProdDepth R
              let ML : Finset (CommTree (Fin m)) :=
                if L ∈ M_prev j then {L}
                else (M_prev j).filter fun e =>
                  treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) e <
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) L
              let MR : Finset (CommTree (Fin m)) :=
                if R ∈ M_prev r' then {R}
                else (M_prev r').filter fun f =>
                  treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev r') f <
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev r') R
              have hML_sub_M : ML ⊆ M_prev j := by
                by_cases hLM : L ∈ M_prev j
                · simp [ML, hLM]
                · simp only [ML, hLM, ↓reduceIte]; exact Finset.filter_subset _ _
              have hMR_sub_M : MR ⊆ M_prev r' := by
                by_cases hRM : R ∈ M_prev r'
                · simp [MR, hRM]
                · simp only [MR, hRM, ↓reduceIte]; exact Finset.filter_subset _ _
              have hL_span : treeGateVec Ψ L ∈ Submodule.span F (Set.image (treeGateVec Ψ)
                  (ML : Set (CommTree (Fin m)))) := by
                by_cases hLM : L ∈ M_prev j
                · simp only [ML, hLM, ↓reduceIte]
                  exact Submodule.subset_span ⟨L, Finset.mem_singleton_self L, rfl⟩
                · simp only [ML, hLM, ↓reduceIte]
                  exact hM_span j (le_refl j) L hL_all hdL hLM
              have hR_span : treeGateVec Ψ R ∈ Submodule.span F (Set.image (treeGateVec Ψ)
                  (MR : Set (CommTree (Fin m)))) := by
                by_cases hRM : R ∈ M_prev r'
                · simp only [MR, hRM, ↓reduceIte]
                  exact Submodule.subset_span ⟨R, Finset.mem_singleton_self R, rfl⟩
                · simp only [MR, hRM, ↓reduceIte]
                  exact hM_span r' hdR R hR_all rfl hRM
              have hML_all : ML ⊆ Ψ.allParseTrees :=
                Finset.Subset.trans hML_sub_M (hM_info j (le_refl j)).1
              have hMR_all : MR ⊆ Ψ.allParseTrees :=
                Finset.Subset.trans hMR_sub_M (hM_info r' hdR).1
              have hLR_eq_M : L = R → MR = ML := by
                intro hLR_eq
                have hrr : r' = j := by dsimp only [r']; rw [← hLR_eq, hdL]
                ext f
                simp only [ML, MR, hrr, hLR_eq]
              have hiso_ML : ∀ e₁ ∈ ML, ∀ e₂ ∈ ML,
                  treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) e₁ =
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) e₂ → e₁ = e₂ :=
                fun e₁ he₁ e₂ he₂ => hM_iso j (le_refl j) e₁ (hML_sub_M he₁) e₂ (hML_sub_M he₂)
              have hmul_sp := span_of_mul_tree Ψ hwf huna hu hML_all hMR_all hLR_eq_M hiso_ML hL_span hR_span
              have hnot_both : ¬ (L ∈ M_prev j ∧ R ∈ M_prev r') := by
                rintro ⟨hLM, hRM⟩
                exact huC <| Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(L, R),
                  Finset.mem_product.mpr ⟨hLM,
                    Finset.mem_biUnion.mpr ⟨r', Finset.mem_range.mpr (by omega), hRM⟩⟩, rfl⟩,
                  hu, hdu⟩
              have hsub_C : (((ML ×ˢ MR).image fun p => commTreeNode p.1 p.2).filter fun w => w ∈ Ψ.allParseTrees) ⊆
                  C_next.filter (fun w => treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) w <
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) (commTreeNode L R)) := by
                intro w hw
                rw [Finset.mem_filter] at hw
                rcases Finset.mem_image.mp hw.1 with ⟨⟨e, f⟩, hef, rfl⟩
                rcases Finset.mem_product.mp hef with ⟨heML, hfMR⟩
                have heM := hML_sub_M heML
                have hfM := hMR_sub_M hfMR
                have he_dep := (hM_info j (le_refl j)).2.1 e heM
                have hf_dep := (hM_info r' hdR).2.1 f hfM
                have hwef_dep : commTreeProdDepth (commTreeNode e f) = j + 1 := by
                  rw [commTreeProdDepth_node, he_dep, hf_dep]; omega
                have hwef_C : commTreeNode e f ∈ C_next :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(e, f), Finset.mem_product.mpr ⟨heM,
                    Finset.mem_biUnion.mpr ⟨r', Finset.mem_range.mpr (by omega), hfM⟩⟩, rfl⟩, hw.2, hwef_dep⟩
                have hlt_j : treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) (commTreeNode e f) <
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) (commTreeNode L R) := by
                  rw [treeMonomWeight_node, treeMonomWeight_node]
                  have hf_le : ∀ (hRM : R ∉ M_prev r'),
                      treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) f <
                        treeMonomWeight (mrs25PrefixWeight m d s Δ ks_prev j) R := fun hRM => by
                    simp only [MR, hRM, ↓reduceIte, Finset.mem_filter] at hfMR
                    exact mrs25PrefixWeight_mono_lt ks_prev hdR
                      (htree_sum f ((hM_info r' hdR).1 hfM)) (htree_sum R hR_all) hfMR.2
                  by_cases hLM : L ∈ M_prev j
                  · have hRM : R ∉ M_prev r' := fun hR => hnot_both ⟨hLM, hR⟩
                    simp only [ML, hLM, ↓reduceIte, Finset.mem_singleton] at heML
                    subst heML
                    exact Nat.add_lt_add_left (hf_le hRM) _
                  · simp only [ML, hLM, ↓reduceIte, Finset.mem_filter] at heML
                    by_cases hRM : R ∈ M_prev r'
                    · simp only [MR, hRM, ↓reduceIte, Finset.mem_singleton] at hfMR
                      subst hfMR
                      exact Nat.add_lt_add_right heML.2 _
                    · exact Nat.add_lt_add heML.2 (hf_le hRM)
                exact Finset.mem_filter.mpr ⟨hwef_C, mrs25PrefixWeight_step_lt ks_next
                  (htree_sum (commTreeNode e f) hw.2) (htree_sum (commTreeNode L R) hu)
                  (by rw [hpref_prev j (le_refl j)]; exact hlt_j)⟩
              have hC_filt_sub : ∀ w ∈ C_next.filter (fun w =>
                  treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) w <
                    treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) (commTreeNode L R)),
                  treeGateVec Ψ w ∈ Submodule.span F (Set.image (treeGateVec Ψ)
                    ((M_new.filter fun v =>
                      treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) v <
                        treeMonomWeight (mrs25PrefixWeight m d s Δ ks_next (j + 1)) (commTreeNode L R)) :
                      Set (CommTree (Fin m)))) := by
                intro w hw
                rw [Finset.mem_filter] at hw
                by_cases hwM : w ∈ M_new
                · exact Submodule.subset_span ⟨w, Finset.mem_filter.mpr ⟨hwM, hw.2⟩, rfl⟩
                · refine Submodule.span_mono ?_ (hM_new_span w hw.1 hwM)
                  rintro _ ⟨v, hv, rfl⟩
                  rw [Finset.mem_coe, Finset.mem_filter] at hv
                  exact ⟨v, Finset.mem_filter.mpr ⟨hv.1, lt_trans hv.2 hw.2⟩, rfl⟩
              refine (Submodule.span_le.mpr ?_) hmul_sp
              rintro _ ⟨w, hw, rfl⟩
              exact hC_filt_sub w (hsub_C hw)
        · intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrj | rfl
          · simp only [ks_next, ne_of_lt hrj, ↓reduceIte]; exact hks_lt r hrj
          · simp only [ks_next, ↓reduceIte]; exact hk_new
  obtain ⟨ks_Δ, M_Δ, hM_info, hM_iso, hM_span, hks_lt⟩ := hstage Δ (le_refl Δ)
  let U : Finset (CommTree (Fin m)) := (Finset.range (Δ + 1)).biUnion M_Δ
  have hU_all : U ⊆ Ψ.allParseTrees := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨r, hr, hur⟩
    exact (hM_info r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).1 hur
  have hU_card : U.card ≤ K := by
    have hs_pos : 1 ≤ s := by
      have hout : Ψ.out < Ψ.gates.length := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
      exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hout)) hs
    calc U.card
        ≤ ∑ r ∈ Finset.range (Δ + 1), (M_Δ r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range (Δ + 1), s :=
          Finset.sum_le_sum fun r hr => (hM_info r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).2.2
      _ = (Δ + 1) * s := by simp
      _ ≤ s * s * (Δ + 1) := by
          have : (Δ + 1) * s ≤ (Δ + 1) * (s * s) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right s hs_pos)
          linarith
      _ = K := rfl
  obtain ⟨k_fin, hk_fin, hiso_U⟩ := isolate_from_ks01 U hU_all hU_card
  let ks_fn : Fin (Δ + 1) → Fin N := fun j =>
    if h : j.val < Δ then ⟨ks_Δ j.val, hks_lt j.val h⟩
    else ⟨k_fin, hk_fin⟩
  let ks_nat : Nat → Nat := fun r => if h : r < Δ + 1 then (ks_fn ⟨r, h⟩).val else 0
  have hks_nat_lt : ∀ r < Δ, ks_nat r = ks_Δ r := fun r hr => by
    have hr1 : r < Δ + 1 := Nat.lt_succ_of_lt hr
    simp only [ks_nat, hr1, ↓reduceDIte, ks_fn, hr]
  have hks_nat_last : ks_nat Δ = k_fin := by
    have hr1 : Δ < Δ + 1 := Nat.lt_succ_self Δ
    have hnot : ¬ Δ < Δ := lt_irrefl Δ
    simp only [ks_nat, hr1, ↓reduceDIte, ks_fn, hnot]
  let wt : Fin m → Nat := mrs25TupleWeight m d s Δ ks_fn
  have hwt_eq : wt = mrs25PrefixWeight m d s Δ ks_nat (Δ + 1) := rfl
  have hpref_Δ : ∀ r ≤ Δ, mrs25PrefixWeight m d s Δ ks_nat r = mrs25PrefixWeight m d s Δ ks_Δ r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r' ihr =>
        have hr' : r' < Δ := by omega
        simp only [mrs25PrefixWeight, ihr (le_of_lt hr'), hks_nat_lt r' hr']
  have hiso_U_wt : ∀ u ∈ U, ∀ v ∈ U, treeMonomWeight wt u = treeMonomWeight wt v → u = v := by
    intro u hu v hv heq
    have hiso_img : IsIsolatingWeight (geomWeight m k_fin p) (U.image commTreeMonom) := by
      intro α hα β hβ heq'
      rcases Finset.mem_image.mp hα with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hβ with ⟨v', hv', rfl⟩
      exact congrArg commTreeMonom (hiso_U u' hu' v' hv' heq')
    have h1 := mrs25PrefixWeight_isolates_step (m := m) (d := d) (s := s) (Δ := Δ) (j := Δ) ks_nat
      (fun α hα => by rcases Finset.mem_image.mp hα with ⟨u', hu', rfl⟩; exact htree_sum u' (hU_all hu'))
      (by rw [hks_nat_last]; exact hiso_img)
    exact huna.2 u (hU_all hu) v (hU_all hv)
      (h1 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv) heq)
  obtain ⟨M_fin, hM_fin_U, hM_fin_all, hM_fin_indep, hM_fin_card, _, hM_fin_span⟩ :=
    greedy_tree_basis_on_isolated Ψ wt U hU_all hiso_U_wt
  let S : Finset (Fin m →₀ Nat) := M_fin.image commTreeMonom
  have hS_sub : S ⊆ Ψ.allParseTrees.image commTreeMonom := Finset.image_subset_image hM_fin_all
  have hS_inj : ∀ u ∈ M_fin, ∀ v ∈ M_fin, commTreeMonom u = commTreeMonom v → u = v :=
    fun u hu v hv => huna.2 u (hM_fin_all hu) v (hM_fin_all hv)
  have hS_indep : LinearIndependent F (fun α : S => gateMonomVec Ψ α.val) := by
    let e : M_fin ≃ S :=
      { toFun := fun u => ⟨commTreeMonom u.val, Finset.mem_image_of_mem _ u.2⟩
        invFun := fun α =>
          ⟨Classical.choose (Finset.mem_image.mp α.2),
            (Classical.choose_spec (Finset.mem_image.mp α.2)).1⟩
        left_inv := fun u => by
          apply Subtype.ext
          have hsp := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem commTreeMonom u.2))
          exact hS_inj _ hsp.1 _ u.2 hsp.2
        right_inv := fun α => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp α.2)).2 }
    have hcomp : (fun u : M_fin => treeGateVec Ψ u.val) = (fun α : S => gateMonomVec Ψ α.val) ∘ e := by
      funext u; rfl
    rw [hcomp] at hM_fin_indep
    exact (linearIndependent_equiv e).mp hM_fin_indep
  have hS_iso : IsIsolatingWeight wt S := by
    intro α hα β hβ heq
    rcases Finset.mem_image.mp hα with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨v, hv, rfl⟩
    exact congrArg commTreeMonom (hiso_U_wt u (hM_fin_U hu) v (hM_fin_U hv) heq)
  have hS_span : ∀ α : Fin m →₀ Nat, α ∉ S →
      gateMonomVec Ψ α ∈ Submodule.span F (Set.image (gateMonomVec Ψ)
        ((S.filter fun β => monomialWeight wt β < monomialWeight wt α) : Set (Fin m →₀ Nat))) := by
    intro α hnotS
    by_cases hα_pt : α ∈ Ψ.allParseTrees.image commTreeMonom
    · rcases Finset.mem_image.mp hα_pt with ⟨u, hu_all, rfl⟩
      have hu_not_M : u ∉ M_fin := fun huM => hnotS (Finset.mem_image_of_mem _ huM)
      have hlift_M : ∀ v ∈ M_fin, treeMonomWeight wt v < treeMonomWeight wt u →
          gateMonomVec Ψ (commTreeMonom v) ∈ Submodule.span F (Set.image (gateMonomVec Ψ)
            ((S.filter fun β => monomialWeight wt β < monomialWeight wt (commTreeMonom u)) : Set _)) := by
        intro v hvM hvlt
        exact Submodule.subset_span ⟨commTreeMonom v, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hvM, hvlt⟩, rfl⟩
      have hU_to_S : ∀ z ∈ U, treeMonomWeight wt z < treeMonomWeight wt u →
          treeGateVec Ψ z ∈ Submodule.span F (Set.image (gateMonomVec Ψ)
            ((S.filter fun β => monomialWeight wt β < monomialWeight wt (commTreeMonom u)) : Set _)) := by
        intro z hzU hzlt
        by_cases hzM : z ∈ M_fin
        · exact hlift_M z hzM hzlt
        · refine (Submodule.span_le.mpr ?_) (hM_fin_span z hzU hzM)
          rintro _ ⟨v, hv, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          exact hlift_M v hv.1 (lt_trans hv.2 hzlt)
      by_cases huU : u ∈ U
      · refine (Submodule.span_le.mpr ?_) (hM_fin_span u huU hu_not_M)
        rintro _ ⟨v, hv, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hv
        exact hlift_M v hv.1 hv.2
      · let r := commTreeProdDepth u
        have hrΔ : r ≤ Δ := le_trans (commTreeProdDepth_le_maxProdDepth Ψ hu_all) hΔ
        have hu_not_Mr : u ∉ M_Δ r := fun huMr =>
          huU (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), huMr⟩)
        have hsp_r := hM_span r hrΔ u hu_all rfl hu_not_Mr
        refine (Submodule.span_le.mpr ?_) hsp_r
        rintro _ ⟨z, hz, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hz
        have hz_all : z ∈ Ψ.allParseTrees := (hM_info r hrΔ).1 hz.1
        have hzU : z ∈ U := Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), hz.1⟩
        have hz_lt_wt : treeMonomWeight wt z < treeMonomWeight wt u := by
          have hz_lt_nat : monomialWeight (mrs25PrefixWeight m d s Δ ks_nat r) (commTreeMonom z) <
              monomialWeight (mrs25PrefixWeight m d s Δ ks_nat r) (commTreeMonom u) := by
            rw [hpref_Δ r hrΔ]; exact hz.2
          exact mrs25PrefixWeight_mono_lt ks_nat (Nat.le_succ_of_le hrΔ)
            (htree_sum z hz_all) (htree_sum u hu_all) hz_lt_nat
        exact hU_to_S z hzU hz_lt_wt
    · have hzero : gateMonomVec Ψ α = 0 := by
        ext v
        by_contra hnz
        obtain ⟨u, hu_v, rfl⟩ := evalGateMv_support_subset_parseTrees Ψ huna.1 v.val α
          (MvPolynomial.mem_support_iff.mpr hnz)
        have hu_all : u ∈ Ψ.allParseTrees :=
          Finset.mem_biUnion.mpr ⟨v.val, Finset.mem_range.mpr v.isLt, hu_v⟩
        exact hα_pt (Finset.mem_image_of_mem _ hu_all)
      rw [hzero]; exact Submodule.zero_mem _
  have hbi : IsGateBasisIsolatingWeight F Ψ wt S := ⟨hS_sub, hS_indep, hS_iso, hS_span⟩
  refine ⟨ks_fn, S, hbi, isGateBasisIsolatingWeight_card_le hbi, ?_,
    lemma24_basis_isolating_nonzero_iff Ψ hwf hbi⟩
  intro i
  exact mrs25PrefixWeight_bounds m d s Δ _ (Δ + 1) i

/-- **`MRS25 Claim 23 & Theorem 22` (`theorem22_basis_isolating_weight`):**
For every well-formed constant-free unambiguous `Ψ : AssocDAGCircuit F m` of size `s := Ψ.size`,
product depth `Δ := Ψ.maxProdDepth`, and parse-tree degree `≤ d`, there exists a tuple `ks : Fin (Δ + 1)
→ Fin (mrs25TupleBoundN m s Δ)` such that `wt := mrs25TupleWeight m d s Δ ks` is basis-isolating
for `Ψ`, `∀ i, 1 ≤ wt i ∧ wt i < (mrs25BaseB m d s Δ) ^ (Δ + 2)` (`(m * d * s)^{O(Δ + 1)}`), and
if `Ψ.toMvPoly ≠ 0` then `substWeights wt Ψ.toMvPoly ≠ 0`. -/
theorem theorem22_basis_isolating_weight {F : Type} [Field F] {m d : Nat}
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) (huna : Ψ.IsUnambiguous)
    (hdeg : ∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) :
    ∃ (ks : Fin (Ψ.maxProdDepth + 1) → Fin (mrs25TupleBoundN m Ψ.size Ψ.maxProdDepth))
      (S : Finset (Fin m →₀ Nat)),
      let wt := mrs25TupleWeight m d Ψ.size Ψ.maxProdDepth ks
      IsGateBasisIsolatingWeight F Ψ wt S ∧ S.card ≤ Ψ.size ∧
      (∀ i : Fin m, 1 ≤ wt i ∧
        wt i < mrs25BaseB m d Ψ.size Ψ.maxProdDepth ^ (Ψ.maxProdDepth + 2)) ∧
      (substWeights wt Ψ.toMvPoly ≠ 0 ↔ Ψ.toMvPoly ≠ 0) :=
  theorem22_basis_isolating_weight_bounds Ψ hwf huna (le_refl Ψ.size) (le_refl Ψ.maxProdDepth) hdeg

/-! ## Section 2: Deterministic Black-Box Hitting Sets (`Theorems 5, 4, 15`, `[MRS25-E1/E3]`, Cold-P2) -/

/-- Univariate Cold-P2 degree cap for unambiguous associative circuits (`Theorem 5`):
`d * B(m, d, s, Δ)^{Δ + 2}` (`(m * d * s)^{O(Δ + 1)}`). -/
def mrs25UnambigMaxDeg (m d s Δ : Nat) : Nat :=
  d * mrs25BaseB m d s Δ ^ (Δ + 2)

/-- Explicit `(m * d * s)^{O(Δ + 1)}`-size black-box hitting set over `[Field F]` using any finite
subset `S : Finset F` satisfying the Cold-P2 bound `mrs25UnambigMaxDeg m d s Δ < S.card`. -/
def blackBoxUnambiguousHS (m d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) : Finset (Fin m → F) :=
  ((Finset.univ : Finset (Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ))) ×ˢ S).image
    fun p i => p.2 ^ mrs25TupleWeight m d s Δ p.1 i

/-- Cardinality bound for `blackBoxUnambiguousHS`: at most `(mrs25TupleBoundN m s Δ) ^ (Δ + 1) * S.card`. -/
theorem card_blackBoxUnambiguousHS_le (m d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) :
    (blackBoxUnambiguousHS m d s Δ S).card ≤ (mrs25TupleBoundN m s Δ) ^ (Δ + 1) * S.card := by
  calc (blackBoxUnambiguousHS m d s Δ S).card
      ≤ ((Finset.univ : Finset (Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ))) ×ˢ S).card :=
        Finset.card_image_le
    _ = (Finset.univ : Finset (Fin (Δ + 1) → Fin (mrs25TupleBoundN m s Δ))).card * S.card :=
        Finset.card_product _ _
    _ = (mrs25TupleBoundN m s Δ) ^ (Δ + 1) * S.card := by
        simp [Fintype.card_pi, Fintype.card_fin]

/-- **`MRS25 Theorem 5` (`theorem5_unambiguous_blackbox_pit`, Cold-P2 finite-field):**
Over **every** field `[Field F]` (`[DecidableEq F]`) and finite evaluation subset `S : Finset F`
with `mrs25UnambigMaxDeg m d s Δ < S.card` (no field extensions!), `blackBoxUnambiguousHS m d s Δ S`
hits every nonzero well-formed constant-free unambiguous `Ψ : AssocDAGCircuit F m` with
`Ψ.size ≤ s`, `Ψ.maxProdDepth ≤ Δ`, and parse-tree degree `≤ d`. -/
theorem theorem5_unambiguous_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    {m d s Δ : Nat} (S : Finset F) (hS : mrs25UnambigMaxDeg m d s Δ < S.card)
    (Ψ : AssocDAGCircuit F m) (hwf : Ψ.WellFormed = true) (huna : Ψ.IsUnambiguous)
    (hs : Ψ.size ≤ s) (hΔ : Ψ.maxProdDepth ≤ Δ)
    (hdeg : ∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) :
    Ψ.toMvPoly ≠ 0 ↔ ∃ x ∈ blackBoxUnambiguousHS m d s Δ S, Ψ.evalIn x ≠ 0 := by
  constructor
  · intro hne
    obtain ⟨ks, _, _, _, hwt_bd, hsub⟩ :=
      theorem22_basis_isolating_weight_bounds Ψ hwf huna hs hΔ hdeg
    let wt := mrs25TupleWeight m d s Δ ks
    have hP_sub : substWeights wt Ψ.toMvPoly ≠ 0 := hsub.mpr hne
    have hbd_wt : ∀ α ∈ Ψ.toMvPoly.support, monomialWeight wt α ≤ mrs25UnambigMaxDeg m d s Δ := by
      intro α hα
      obtain ⟨u, hu_out, rfl⟩ := evalGateMv_support_subset_parseTrees Ψ huna.1 Ψ.out α hα
      have hout : Ψ.out < Ψ.size := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
      have hu_all : u ∈ Ψ.allParseTrees :=
        Finset.mem_biUnion.mpr ⟨Ψ.out, Finset.mem_range.mpr hout, hu_out⟩
      have hsum_le : ∑ i : Fin m, commTreeMonom u i ≤ d := by
        rw [commTreeMonom_sum_eq_deg]; exact hdeg u hu_all
      exact monomialWeight_le_of_sum_le hsum_le (fun i => le_of_lt (hwt_bd i).2)
    have hnat_deg : (substWeights wt Ψ.toMvPoly).natDegree ≤ mrs25UnambigMaxDeg m d s Δ :=
      natDegree_substWeights_le hbd_wt
    have hroots : (S.filter fun α => (substWeights wt Ψ.toMvPoly).eval α = 0).card < S.card :=
      lt_of_le_of_lt (le_trans (card_filter_poly_eval_zero_le _ hP_sub S) hnat_deg) hS
    have hdiff_ne : (S \ S.filter fun α => (substWeights wt Ψ.toMvPoly).eval α = 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hcard_le := Finset.card_le_card hempty
      omega
    obtain ⟨α, hα⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hα
    have hα_eval : (substWeights wt Ψ.toMvPoly).eval α ≠ 0 := hα.2 hα.1
    refine ⟨fun i => α ^ wt i, Finset.mem_image.mpr
      ⟨(ks, α), Finset.mem_product.mpr ⟨Finset.mem_univ _, hα.1⟩, rfl⟩, ?_⟩
    rw [← Ψ.eval_toMvPoly, ← eval_substWeights]
    exact hα_eval
  · rintro ⟨x, _, hnz⟩ h0
    apply hnz
    rw [← Ψ.eval_toMvPoly, h0, map_zero]

/-- Infinite-field corollary of `Theorem 5` (`theorem5_unambiguous_blackbox_pit_infinite`):
automatically extracts `S : Finset F` of cardinality `mrs25UnambigMaxDeg m d s Δ + 1` via
`Infinite.exists_subset_card_eq` whenever `[Infinite F]`. -/
theorem theorem5_unambiguous_blackbox_pit_infinite {F : Type} [Field F] [DecidableEq F]
    [Infinite F] (m d s Δ : Nat) :
    ∃ H : Finset (Fin m → F),
      H.card ≤ (mrs25TupleBoundN m s Δ) ^ (Δ + 1) * (mrs25UnambigMaxDeg m d s Δ + 1) ∧
      ∀ (Ψ : AssocDAGCircuit F m), Ψ.WellFormed = true → Ψ.IsUnambiguous →
        Ψ.size ≤ s → Ψ.maxProdDepth ≤ Δ → (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) →
        (Ψ.toMvPoly ≠ 0 ↔ ∃ x ∈ H, Ψ.evalIn x ≠ 0) := by
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq F (mrs25UnambigMaxDeg m d s Δ + 1)
  refine ⟨blackBoxUnambiguousHS m d s Δ S, ?_, fun Ψ hwf huna hs hΔ hdeg =>
    theorem5_unambiguous_blackbox_pit S (by omega) Ψ hwf huna hs hΔ hdeg⟩
  rw [← hS_card]
  exact card_blackBoxUnambiguousHS_le m d s Δ S

/-- Algebra wrapper equipping `CElem F d` with genuine commutative nonassociative operations
(`0, 1 := cOne, +, *, smul`) for black-box circuit evaluation `NonAssocArithCircuit.evalIn`. -/
@[ext]
structure CdAlg (F : Type) (d : Nat) where
  val : CElem F d

instance instZeroCdAlg {F : Type} [Zero F] {d : Nat} : Zero (CdAlg F d) := ⟨⟨(0, 0)⟩⟩
instance instOneCdAlg {F : Type} [Zero F] [One F] {d : Nat} : One (CdAlg F d) := ⟨⟨cOne⟩⟩
instance instAddCdAlg {F : Type} [Add F] {d : Nat} : Add (CdAlg F d) :=
  ⟨fun x y => ⟨(fun i j k => x.val.1 i j k + y.val.1 i j k, x.val.2 + y.val.2)⟩⟩
instance instMulCdAlg {F : Type} [Semiring F] {d : Nat} : Mul (CdAlg F d) :=
  ⟨fun x y => ⟨cMul x.val y.val⟩⟩
instance instSMulCdAlg {F : Type} [Mul F] {d : Nat} : SMul F (CdAlg F d) :=
  ⟨fun c x => ⟨(fun i j k => c * x.val.1 i j k, c * x.val.2)⟩⟩

/-- Algebra wrapper equipping `AElem F d` with genuine noncommutative nonassociative operations
(`0, 1 := aOne, +, *, smul`) for black-box circuit evaluation `NonAssocArithCircuit.evalIn`. -/
@[ext]
structure AdAlg (F : Type) (d : Nat) where
  val : AElem F d

instance instZeroAdAlg {F : Type} [Zero F] {d : Nat} : Zero (AdAlg F d) := ⟨⟨(0, 0)⟩⟩
instance instOneAdAlg {F : Type} [Zero F] [One F] {d : Nat} : One (AdAlg F d) := ⟨⟨aOne⟩⟩
instance instAddAdAlg {F : Type} [Add F] {d : Nat} : Add (AdAlg F d) :=
  ⟨fun x y => ⟨(fun i j k => x.val.1 i j k + y.val.1 i j k, x.val.2 + y.val.2)⟩⟩
instance instMulAdAlg {F : Type} [Semiring F] {d : Nat} : Mul (AdAlg F d) :=
  ⟨fun x y => ⟨aMul x.val y.val⟩⟩
instance instSMulAdAlg {F : Type} [Mul F] {d : Nat} : SMul F (AdAlg F d) :=
  ⟨fun c x => ⟨(fun i j k => c * x.val.1 i j k, c * x.val.2)⟩⟩

instance instAddCommMonoidCdAlg {F : Type} [AddCommMonoid F] {d : Nat} :
    AddCommMonoid (CdAlg F d) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by
    ext i j k
    · exact _root_.add_assoc (a.val.1 i j k) (b.val.1 i j k) (c.val.1 i j k)
    · exact _root_.add_assoc a.val.2 b.val.2 c.val.2
  zero_add a := by
    ext i j k
    · exact _root_.zero_add (a.val.1 i j k)
    · exact _root_.zero_add a.val.2
  add_zero a := by
    ext i j k
    · exact _root_.add_zero (a.val.1 i j k)
    · exact _root_.add_zero a.val.2
  add_comm a b := by
    ext i j k
    · exact _root_.add_comm (a.val.1 i j k) (b.val.1 i j k)
    · exact _root_.add_comm a.val.2 b.val.2
  nsmul := nsmulRec

instance instAddCommMonoidAdAlg {F : Type} [AddCommMonoid F] {d : Nat} :
    AddCommMonoid (AdAlg F d) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by
    ext i j k
    · exact _root_.add_assoc (a.val.1 i j k) (b.val.1 i j k) (c.val.1 i j k)
    · exact _root_.add_assoc a.val.2 b.val.2 c.val.2
  zero_add a := by
    ext i j k
    · exact _root_.zero_add (a.val.1 i j k)
    · exact _root_.zero_add a.val.2
  add_zero a := by
    ext i j k
    · exact _root_.add_zero (a.val.1 i j k)
    · exact _root_.add_zero a.val.2
  add_comm a b := by
    ext i j k
    · exact _root_.add_comm (a.val.1 i j k) (b.val.1 i j k)
    · exact _root_.add_comm a.val.2 b.val.2
  nsmul := nsmulRec

/-- Constructive decidable equality on `CdAlg F d`. -/
instance instDecidableEqCdAlg {F : Type} [DecidableEq F] {d : Nat} : DecidableEq (CdAlg F d) :=
  fun a b => decidable_of_iff (a.val.1 = b.val.1 ∧ a.val.2 = b.val.2)
    ⟨fun ⟨h1, h2⟩ => CdAlg.ext (Prod.ext h1 h2),
     fun h => ⟨congrArg (fun x => x.val.1) h, congrArg (fun x => x.val.2) h⟩⟩

/-- Constructive decidable equality on `AdAlg F d`. -/
instance instDecidableEqAdAlg {F : Type} [DecidableEq F] {d : Nat} : DecidableEq (AdAlg F d) :=
  fun a b => decidable_of_iff (a.val.1 = b.val.1 ∧ a.val.2 = b.val.2)
    ⟨fun ⟨h1, h2⟩ => AdAlg.ext (Prod.ext h1 h2),
     fun h => ⟨congrArg (fun x => x.val.1) h, congrArg (fun x => x.val.2) h⟩⟩

private lemma cdAlg_val_zero {F : Type} [Zero F] {d : Nat} :
    (0 : CdAlg F d).val = (0, 0) := rfl

private lemma cdAlg_val_one {F : Type} [Zero F] [One F] {d : Nat} :
    (1 : CdAlg F d).val = cOne := rfl

private lemma cdAlg_val_add {F : Type} [AddCommMonoid F] {d : Nat} (x y : CdAlg F d) :
    (x + y).val = (fun i j k => x.val.1 i j k + y.val.1 i j k, x.val.2 + y.val.2) := rfl

private lemma cdAlg_val_smul {F : Type} [Mul F] {d : Nat} (c : F) (x : CdAlg F d) :
    (c • x).val = (fun i j k => c * x.val.1 i j k, c * x.val.2) := rfl

private lemma adAlg_val_zero {F : Type} [Zero F] {d : Nat} :
    (0 : AdAlg F d).val = (0, 0) := rfl

private lemma adAlg_val_one {F : Type} [Zero F] [One F] {d : Nat} :
    (1 : AdAlg F d).val = aOne := rfl

private lemma adAlg_val_add {F : Type} [AddCommMonoid F] {d : Nat} (x y : AdAlg F d) :
    (x + y).val = (fun i j k => x.val.1 i j k + y.val.1 i j k, x.val.2 + y.val.2) := rfl

private lemma adAlg_val_smul {F : Type} [Mul F] {d : Nat} (c : F) (x : AdAlg F d) :
    (c • x).val = (fun i j k => c * x.val.1 i j k, c * x.val.2) := rfl

private lemma cdAlg_smul_add {F : Type} [Semiring F] {d : Nat} (c : F) (x y : CdAlg F d) :
    c • (x + y) = c • x + c • y := by
  ext i j k
  · exact _root_.mul_add c (x.val.1 i j k) (y.val.1 i j k)
  · exact _root_.mul_add c x.val.2 y.val.2

private lemma cdAlg_add_smul {F : Type} [Semiring F] {d : Nat} (c₁ c₂ : F) (x : CdAlg F d) :
    (c₁ + c₂) • x = c₁ • x + c₂ • x := by
  ext i j k
  · exact _root_.add_mul c₁ c₂ (x.val.1 i j k)
  · exact _root_.add_mul c₁ c₂ x.val.2

private lemma cdAlg_smul_smul {F : Type} [Semiring F] {d : Nat} (c₁ c₂ : F) (x : CdAlg F d) :
    (c₁ * c₂) • x = c₁ • (c₂ • x) := by
  ext i j k
  · exact _root_.mul_assoc c₁ c₂ (x.val.1 i j k)
  · exact _root_.mul_assoc c₁ c₂ x.val.2

private lemma cdAlg_one_smul {F : Type} [Semiring F] {d : Nat} (x : CdAlg F d) :
    (1 : F) • x = x := by
  ext i j k
  · exact _root_.one_mul (x.val.1 i j k)
  · exact _root_.one_mul x.val.2

private lemma cdAlg_zero_smul {F : Type} [Semiring F] {d : Nat} (x : CdAlg F d) :
    (0 : F) • x = 0 := by
  ext i j k
  · exact zero_mul (x.val.1 i j k)
  · exact zero_mul x.val.2

private lemma cdAlg_smul_zero {F : Type} [Semiring F] {d : Nat} (c : F) :
    c • (0 : CdAlg F d) = 0 := by
  ext i j k
  · exact mul_zero c
  · exact mul_zero c

private lemma cdAlg_mul_add_left {F : Type} [CommSemiring F] {d : Nat} (x₁ x₂ y : CdAlg F d) :
    (x₁ + x₂) * y = x₁ * y + x₂ * y := by
  ext i j k
  · show cPrimeMul (fun i j k => x₁.val.1 i j k + x₂.val.1 i j k) y.val.1 i j k +
        (x₁.val.2 + x₂.val.2) * y.val.1 i j k +
        y.val.2 * (x₁.val.1 i j k + x₂.val.1 i j k) =
      (cPrimeMul x₁.val.1 y.val.1 i j k + x₁.val.2 * y.val.1 i j k + y.val.2 * x₁.val.1 i j k) +
      (cPrimeMul x₂.val.1 y.val.1 i j k + x₂.val.2 * y.val.1 i j k + y.val.2 * x₂.val.1 i j k)
    simp only [cPrimeMul, aPrimeMul]
    split_ifs
    · simp only [add_mul, mul_add, Finset.sum_add_distrib]; ring
    · ring
  · show (x₁.val.2 + x₂.val.2) * y.val.2 = x₁.val.2 * y.val.2 + x₂.val.2 * y.val.2
    ring

private lemma cdAlg_mul_add_right {F : Type} [CommSemiring F] {d : Nat} (x y₁ y₂ : CdAlg F d) :
    x * (y₁ + y₂) = x * y₁ + x * y₂ := by
  have hm : ∀ a b : CdAlg F d, a * b = b * a := fun a b => CdAlg.ext (cMul_comm a.val b.val)
  rw [hm, cdAlg_mul_add_left, hm y₁ x, hm y₂ x]

private lemma cdAlg_mul_smul_left {F : Type} [CommSemiring F] {d : Nat} (c : F) (x y : CdAlg F d) :
    (c • x) * y = c • (x * y) := by
  ext i j k
  · show cPrimeMul (fun i j k => c * x.val.1 i j k) y.val.1 i j k +
        (c * x.val.2) * y.val.1 i j k + y.val.2 * (c * x.val.1 i j k) =
      c * (cPrimeMul x.val.1 y.val.1 i j k + x.val.2 * y.val.1 i j k + y.val.2 * x.val.1 i j k)
    simp only [cPrimeMul, aPrimeMul]
    split_ifs
    · simp only [mul_assoc, mul_left_comm, ← Finset.mul_sum]; ring
    · ring
  · show (c * x.val.2) * y.val.2 = c * (x.val.2 * y.val.2)
    ring

private lemma cdAlg_mul_smul_right {F : Type} [CommSemiring F] {d : Nat} (c : F) (x y : CdAlg F d) :
    x * (c • y) = c • (x * y) := by
  have hm : ∀ a b : CdAlg F d, a * b = b * a := fun a b => CdAlg.ext (cMul_comm a.val b.val)
  rw [hm, cdAlg_mul_smul_left, hm y x]

private lemma cdAlg_mul_zero_left {F : Type} [CommSemiring F] {d : Nat} (y : CdAlg F d) :
    (0 : CdAlg F d) * y = 0 := by
  simpa [cdAlg_zero_smul] using cdAlg_mul_smul_left (0 : F) 0 y

private lemma cdAlg_mul_zero_right {F : Type} [CommSemiring F] {d : Nat} (x : CdAlg F d) :
    x * (0 : CdAlg F d) = 0 := by
  simpa [cdAlg_zero_smul] using cdAlg_mul_smul_right (0 : F) x 0

private lemma cdAlg_mul_sum_left {ι F : Type} [CommSemiring F] {d : Nat}
    (s : Finset ι) (f : ι → CdAlg F d) (y : CdAlg F d) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cdAlg_mul_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cdAlg_mul_add_left, ih]

private lemma cdAlg_mul_sum_right {ι F : Type} [CommSemiring F] {d : Nat}
    (x : CdAlg F d) (s : Finset ι) (f : ι → CdAlg F d) :
    x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cdAlg_mul_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cdAlg_mul_add_right, ih]

private lemma cdAlg_smul_sum {ι F : Type} [Semiring F] {d : Nat}
    (c : F) (s : Finset ι) (f : ι → CdAlg F d) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cdAlg_smul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cdAlg_smul_add, ih]

private noncomputable def evalCdAlg {F : Type} [CommSemiring F] {n d : Nat}
    (p : CommNonAssocPoly F n) (x : Fin n → CElem F d) : CdAlg F d :=
  p.1 • (1 : CdAlg F d) + p.2.sum fun u c => c • CdAlg.mk (evalCdComm x u)

private lemma evalCdAlg_val {F : Type} [CommSemiring F] {n d : Nat}
    (p : CommNonAssocPoly F n) (x : Fin n → CElem F d) :
    (evalCdAlg p x).val = evalPolyInCd (RingHom.id F) p x := by
  classical
  have hs1 : ∀ (s : Finset (CommTree (Fin n))) (g : CommTree (Fin n) → CdAlg F d),
      (∑ u ∈ s, g u).val =
      (fun i j k => ∑ u ∈ s, (g u).val.1 i j k, ∑ u ∈ s, (g u).val.2) := fun s g => by
    induction s using Finset.induction_on with
    | empty => ext <;> simp [cdAlg_val_zero]
    | insert u s hu ih =>
        rw [Finset.sum_insert hu]
        ext i j k
        · simp [cdAlg_val_add, Finset.sum_insert hu,
            congrFun (congrFun (congrFun (congrArg Prod.fst ih) i) j) k]
        · simp [cdAlg_val_add, Finset.sum_insert hu, congrArg Prod.snd ih]
  unfold evalCdAlg evalPolyInCd
  have h1 := hs1 p.2.support (fun u => p.2 u • CdAlg.mk (evalCdComm x u))
  ext i j k
  · have hf := congrFun (congrFun (congrFun (congrArg Prod.fst h1) i) j) k
    dsimp only at hf
    rw [cdAlg_val_add, cdAlg_val_smul, cdAlg_val_one]
    dsimp only [Finsupp.sum] at hf ⊢
    rw [hf]
    simp [cOne, cdAlg_val_smul]
  · have hs := congrArg Prod.snd h1
    dsimp only at hs
    rw [cdAlg_val_add, cdAlg_val_smul, cdAlg_val_one]
    dsimp only [Finsupp.sum] at hs ⊢
    rw [hs]
    simp [cOne, cdAlg_val_smul]

private lemma evalCdAlg_const {F : Type} [CommSemiring F] {n d : Nat}
    (c : F) (x : Fin n → CElem F d) :
    evalCdAlg (CommNonAssocPoly.const c) x = c • (1 : CdAlg F d) := by
  simp [evalCdAlg, CommNonAssocPoly.const]

private lemma evalCdAlg_var {F : Type} [CommSemiring F] {n d : Nat}
    (i : Fin n) (x : Fin n → CElem F d) :
    evalCdAlg (CommNonAssocPoly.var i) x = CdAlg.mk (x i) := by
  simp [evalCdAlg, CommNonAssocPoly.var, cdAlg_zero_smul, evalCdComm, commTreeLeaf, evalCdTree,
    cdAlg_one_smul]

private lemma evalCdAlg_add {F : Type} [CommSemiring F] {n d : Nat}
    (p₁ p₂ : CommNonAssocPoly F n) (x : Fin n → CElem F d) :
    evalCdAlg (CommNonAssocPoly.add p₁ p₂) x = evalCdAlg p₁ x + evalCdAlg p₂ x := by
  classical
  unfold evalCdAlg CommNonAssocPoly.add
  dsimp only
  rw [Finsupp.sum_add_index' (fun _ => cdAlg_zero_smul _) (fun _ _ _ => cdAlg_add_smul _ _ _)]
  rw [cdAlg_add_smul]; abel

private lemma evalCdAlg_smul {F : Type} [CommSemiring F] {n d : Nat}
    (c : F) (p : CommNonAssocPoly F n) (x : Fin n → CElem F d) :
    evalCdAlg (CommNonAssocPoly.smul c p) x = c • evalCdAlg p x := by
  classical
  unfold evalCdAlg CommNonAssocPoly.smul
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ => cdAlg_zero_smul _)]
  dsimp only [Finsupp.sum]
  rw [cdAlg_smul_add, cdAlg_smul_smul, cdAlg_smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [smul_eq_mul, cdAlg_smul_smul]

private lemma evalCdAlg_mul {F : Type} [CommSemiring F] {n d : Nat}
    (p₁ p₂ : CommNonAssocPoly F n) (x : Fin n → CElem F d) :
    evalCdAlg (CommNonAssocPoly.mul p₁ p₂) x = evalCdAlg p₁ x * evalCdAlg p₂ x := by
  classical
  have hmc : evalCdAlg (0, mulNonConstComm p₁.2 p₂.2) x =
      (p₁.2.sum fun u c => c • CdAlg.mk (evalCdComm x u)) *
      (p₂.2.sum fun u c => c • CdAlg.mk (evalCdComm x u)) := by
    unfold evalCdAlg mulNonConstComm
    dsimp only
    rw [cdAlg_zero_smul, zero_add]
    have hrow : ∀ (u₁ : CommTree (Fin n)) (c₁ : F),
        (p₂.2.sum fun u₂ c₂ => Finsupp.single (commTreeNode u₁ u₂) (c₁ * c₂)).sum
          (fun u c => c • CdAlg.mk (evalCdComm x u)) =
        (c₁ • CdAlg.mk (evalCdComm x u₁)) *
          (p₂.2.sum fun u₂ c₂ => c₂ • CdAlg.mk (evalCdComm x u₂)) := fun u₁ c₁ => by
      rw [Finsupp.sum_sum_index (fun _ => cdAlg_zero_smul _) (fun _ _ _ => cdAlg_add_smul _ _ _)]
      have hs : ∀ u₂ : CommTree (Fin n),
          (Finsupp.single (commTreeNode u₁ u₂) (c₁ * p₂.2 u₂)).sum
            (fun u c => c • CdAlg.mk (evalCdComm x u)) =
          (c₁ • CdAlg.mk (evalCdComm x u₁)) * (p₂.2 u₂ • CdAlg.mk (evalCdComm x u₂)) := by
        intro u₂
        rw [Finsupp.sum_single_index (cdAlg_zero_smul _), cdAlg_mul_smul_left,
          cdAlg_mul_smul_right, ← cdAlg_smul_smul]
        have hnd : CdAlg.mk (evalCdComm x (commTreeNode u₁ u₂)) =
            CdAlg.mk (evalCdComm x u₁) * CdAlg.mk (evalCdComm x u₂) := by
          refine Quotient.inductionOn₂ u₁ u₂ fun _ _ => rfl
        rw [hnd]
      have hcongr : p₂.2.sum (fun u₂ c₂ =>
            (Finsupp.single (commTreeNode u₁ u₂) (c₁ * c₂)).sum
              (fun u c => c • CdAlg.mk (evalCdComm x u))) =
          p₂.2.sum (fun u₂ c₂ =>
            (c₁ • CdAlg.mk (evalCdComm x u₁)) * (c₂ • CdAlg.mk (evalCdComm x u₂))) :=
        Finset.sum_congr rfl fun u₂ _ => hs u₂
      rw [hcongr]
      dsimp only [Finsupp.sum]
      rw [cdAlg_mul_sum_right]
    rw [Finsupp.sum_sum_index (fun _ => cdAlg_zero_smul _) (fun _ _ _ => cdAlg_add_smul _ _ _)]
    dsimp only [Finsupp.sum]
    rw [cdAlg_mul_sum_left]
    exact Finset.sum_congr rfl fun u₁ _ => hrow u₁ (p₁.2 u₁)
  have hdec : CommNonAssocPoly.mul p₁ p₂ =
      CommNonAssocPoly.add
        (CommNonAssocPoly.add (CommNonAssocPoly.const (p₁.1 * p₂.1))
          (CommNonAssocPoly.smul p₁.1 (0, p₂.2)))
        (CommNonAssocPoly.add (CommNonAssocPoly.smul p₂.1 (0, p₁.2))
          (0, mulNonConstComm p₁.2 p₂.2)) := by
    ext1
    · simp [CommNonAssocPoly.mul, CommNonAssocPoly.add, CommNonAssocPoly.smul, CommNonAssocPoly.const]
    · simp [CommNonAssocPoly.mul, CommNonAssocPoly.add, CommNonAssocPoly.smul, CommNonAssocPoly.const]
      abel
  rw [hdec, evalCdAlg_add, evalCdAlg_add, evalCdAlg_add, evalCdAlg_const,
    evalCdAlg_smul, evalCdAlg_smul, hmc]
  have hp1_0 : evalCdAlg (0, p₁.2) x = p₁.2.sum fun u c => c • CdAlg.mk (evalCdComm x u) := by
    simp [evalCdAlg, cdAlg_zero_smul]
  have hp2_0 : evalCdAlg (0, p₂.2) x = p₂.2.sum fun u c => c • CdAlg.mk (evalCdComm x u) := by
    simp [evalCdAlg, cdAlg_zero_smul]
  rw [hp1_0, hp2_0]
  unfold evalCdAlg
  rw [cdAlg_mul_add_left, cdAlg_mul_add_right, cdAlg_mul_add_right,
    cdAlg_mul_smul_left, cdAlg_mul_smul_right, cdAlg_mul_smul_left, cdAlg_mul_smul_right]
  have h11 : (1 : CdAlg F d) * 1 = 1 := CdAlg.ext (cMul_one cOne)
  have h1s : ∀ a : CdAlg F d, (1 : CdAlg F d) * a = a := fun a => CdAlg.ext (one_cMul a.val)
  have hs1 : ∀ a : CdAlg F d, a * (1 : CdAlg F d) = a := fun a => CdAlg.ext (cMul_one a.val)
  rw [h11, h1s, hs1, ← cdAlg_smul_smul]

/-- Bridge between black-box evaluation `C.evalIn` in `CdAlg F d` and symbolic
`evalPolyInCd (RingHom.id F) C.evalComm x`. -/
theorem evalIn_cdAlg_eq_evalPolyInCd {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (x : Fin n → CElem F d) :
    (C.evalIn (fun i => CdAlg.mk (x i))).val = evalPolyInCd (RingHom.id F) C.evalComm x := by
  have hgen : ∀ (gs : List (NonAssocGate F n)) (vals : List (CommNonAssocPoly F n)),
      evalNonAssocGatesIn (fun i => CdAlg.mk (x i)) (vals.map fun p => evalCdAlg p x) gs =
      (evalCommGates vals gs).map fun p => evalCdAlg p x := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        simp only [evalNonAssocGatesIn, evalCommGates]
        have hget : ∀ k, (vals.map fun p => evalCdAlg p x).getD k 0 =
            evalCdAlg (vals.getD k (CommNonAssocPoly.const 0)) x := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[k]? with
          | none => simp [evalCdAlg_const, cdAlg_zero_smul]
          | some _ => rfl
        cases g with
        | const c =>
            dsimp only
            rw [← evalCdAlg_const c x]
            have happ : (vals.map fun p => evalCdAlg p x) ++
                  [evalCdAlg (CommNonAssocPoly.const c) x] =
                (vals ++ [CommNonAssocPoly.const c]).map fun p => evalCdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | var i =>
            dsimp only
            rw [← evalCdAlg_var i x]
            have happ : (vals.map fun p => evalCdAlg p x) ++
                  [evalCdAlg (CommNonAssocPoly.var i) x] =
                (vals ++ [CommNonAssocPoly.var i]).map fun p => evalCdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | linComb c₁ a c₂ b =>
            dsimp only
            have hlin : c₁ • (vals.map fun p => evalCdAlg p x).getD a 0 +
                c₂ • (vals.map fun p => evalCdAlg p x).getD b 0 =
                evalCdAlg (CommNonAssocPoly.add
                  (CommNonAssocPoly.smul c₁ (vals.getD a (CommNonAssocPoly.const 0)))
                  (CommNonAssocPoly.smul c₂ (vals.getD b (CommNonAssocPoly.const 0)))) x := by
              rw [evalCdAlg_add, evalCdAlg_smul, evalCdAlg_smul, hget a, hget b]
            let r := CommNonAssocPoly.add
              (CommNonAssocPoly.smul c₁ (vals.getD a (CommNonAssocPoly.const 0)))
              (CommNonAssocPoly.smul c₂ (vals.getD b (CommNonAssocPoly.const 0)))
            rw [hlin]
            have happ : (vals.map fun p => evalCdAlg p x) ++ [evalCdAlg r x] =
                (vals ++ [r]).map fun p => evalCdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | mul a b =>
            dsimp only
            have hmul : (vals.map fun p => evalCdAlg p x).getD a 0 *
                (vals.map fun p => evalCdAlg p x).getD b 0 =
                evalCdAlg (CommNonAssocPoly.mul
                  (vals.getD a (CommNonAssocPoly.const 0))
                  (vals.getD b (CommNonAssocPoly.const 0))) x := by
              rw [evalCdAlg_mul, hget a, hget b]
            let r := CommNonAssocPoly.mul
              (vals.getD a (CommNonAssocPoly.const 0))
              (vals.getD b (CommNonAssocPoly.const 0))
            rw [hmul]
            have happ : (vals.map fun p => evalCdAlg p x) ++ [evalCdAlg r x] =
                (vals ++ [r]).map fun p => evalCdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
  have h := hgen C.gates []
  simp only [List.map_nil] at h
  unfold NonAssocArithCircuit.evalIn NonAssocArithCircuit.evalComm
  rw [h, ← evalCdAlg_val]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let gs := evalCommGates [] C.gates
  cases gs[C.out]? with
  | none => simp [cdAlg_val_zero, evalCdAlg_const, cdAlg_zero_smul]
  | some _ => rfl

private lemma adAlg_smul_add {F : Type} [Semiring F] {d : Nat} (c : F) (x y : AdAlg F d) :
    c • (x + y) = c • x + c • y := by
  ext i j k
  · exact _root_.mul_add c (x.val.1 i j k) (y.val.1 i j k)
  · exact _root_.mul_add c x.val.2 y.val.2

private lemma adAlg_add_smul {F : Type} [Semiring F] {d : Nat} (c₁ c₂ : F) (x : AdAlg F d) :
    (c₁ + c₂) • x = c₁ • x + c₂ • x := by
  ext i j k
  · exact _root_.add_mul c₁ c₂ (x.val.1 i j k)
  · exact _root_.add_mul c₁ c₂ x.val.2

private lemma adAlg_smul_smul {F : Type} [Semiring F] {d : Nat} (c₁ c₂ : F) (x : AdAlg F d) :
    (c₁ * c₂) • x = c₁ • (c₂ • x) := by
  ext i j k
  · exact _root_.mul_assoc c₁ c₂ (x.val.1 i j k)
  · exact _root_.mul_assoc c₁ c₂ x.val.2

private lemma adAlg_one_smul {F : Type} [Semiring F] {d : Nat} (x : AdAlg F d) :
    (1 : F) • x = x := by
  ext i j k
  · exact _root_.one_mul (x.val.1 i j k)
  · exact _root_.one_mul x.val.2

private lemma adAlg_zero_smul {F : Type} [Semiring F] {d : Nat} (x : AdAlg F d) :
    (0 : F) • x = 0 := by
  ext i j k
  · exact zero_mul (x.val.1 i j k)
  · exact zero_mul x.val.2

private lemma adAlg_smul_zero {F : Type} [Semiring F] {d : Nat} (c : F) :
    c • (0 : AdAlg F d) = 0 := by
  ext i j k
  · exact mul_zero c
  · exact mul_zero c

private lemma adAlg_mul_add_left {F : Type} [CommSemiring F] {d : Nat} (x₁ x₂ y : AdAlg F d) :
    (x₁ + x₂) * y = x₁ * y + x₂ * y := by
  ext i j k
  · show aPrimeMul (fun i j k => x₁.val.1 i j k + x₂.val.1 i j k) y.val.1 i j k +
        (x₁.val.2 + x₂.val.2) * y.val.1 i j k +
        y.val.2 * (x₁.val.1 i j k + x₂.val.1 i j k) =
      (aPrimeMul x₁.val.1 y.val.1 i j k + x₁.val.2 * y.val.1 i j k + y.val.2 * x₁.val.1 i j k) +
      (aPrimeMul x₂.val.1 y.val.1 i j k + x₂.val.2 * y.val.1 i j k + y.val.2 * x₂.val.1 i j k)
    simp only [aPrimeMul]
    split_ifs
    · simp only [add_mul, Finset.sum_add_distrib]; ring
    · ring
  · show (x₁.val.2 + x₂.val.2) * y.val.2 = x₁.val.2 * y.val.2 + x₂.val.2 * y.val.2
    ring

private lemma adAlg_mul_add_right {F : Type} [CommSemiring F] {d : Nat} (x y₁ y₂ : AdAlg F d) :
    x * (y₁ + y₂) = x * y₁ + x * y₂ := by
  ext i j k
  · show aPrimeMul x.val.1 (fun i j k => y₁.val.1 i j k + y₂.val.1 i j k) i j k +
        x.val.2 * (y₁.val.1 i j k + y₂.val.1 i j k) +
        (y₁.val.2 + y₂.val.2) * x.val.1 i j k =
      (aPrimeMul x.val.1 y₁.val.1 i j k + x.val.2 * y₁.val.1 i j k + y₁.val.2 * x.val.1 i j k) +
      (aPrimeMul x.val.1 y₂.val.1 i j k + x.val.2 * y₂.val.1 i j k + y₂.val.2 * x.val.1 i j k)
    simp only [aPrimeMul]
    split_ifs
    · simp only [mul_add, Finset.sum_add_distrib]; ring
    · ring
  · show x.val.2 * (y₁.val.2 + y₂.val.2) = x.val.2 * y₁.val.2 + x.val.2 * y₂.val.2
    ring

private lemma adAlg_mul_smul_left {F : Type} [CommSemiring F] {d : Nat} (c : F) (x y : AdAlg F d) :
    (c • x) * y = c • (x * y) := by
  ext i j k
  · show aPrimeMul (fun i j k => c * x.val.1 i j k) y.val.1 i j k +
        (c * x.val.2) * y.val.1 i j k + y.val.2 * (c * x.val.1 i j k) =
      c * (aPrimeMul x.val.1 y.val.1 i j k + x.val.2 * y.val.1 i j k + y.val.2 * x.val.1 i j k)
    simp only [aPrimeMul]
    split_ifs
    · simp only [mul_assoc, ← Finset.mul_sum]; ring
    · ring
  · show (c * x.val.2) * y.val.2 = c * (x.val.2 * y.val.2)
    ring

private lemma adAlg_mul_smul_right {F : Type} [CommSemiring F] {d : Nat} (c : F) (x y : AdAlg F d) :
    x * (c • y) = c • (x * y) := by
  ext i j k
  · show aPrimeMul x.val.1 (fun i j k => c * y.val.1 i j k) i j k +
        x.val.2 * (c * y.val.1 i j k) + (c * y.val.2) * x.val.1 i j k =
      c * (aPrimeMul x.val.1 y.val.1 i j k + x.val.2 * y.val.1 i j k + y.val.2 * x.val.1 i j k)
    simp only [aPrimeMul]
    split_ifs
    · simp only [mul_left_comm, ← Finset.mul_sum]; ring
    · ring
  · show x.val.2 * (c * y.val.2) = c * (x.val.2 * y.val.2)
    ring

private lemma adAlg_mul_sum_left {ι F : Type} [CommSemiring F] {d : Nat}
    (s : Finset ι) (f : ι → AdAlg F d) (y : AdAlg F d) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [show (0 : AdAlg F d) * y = 0 from by
        simpa [adAlg_zero_smul] using adAlg_mul_smul_left (0 : F) 0 y]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, adAlg_mul_add_left, ih]

private lemma adAlg_mul_sum_right {ι F : Type} [CommSemiring F] {d : Nat}
    (x : AdAlg F d) (s : Finset ι) (f : ι → AdAlg F d) :
    x * (∑ i ∈ s, f i) = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [show x * (0 : AdAlg F d) = 0 from by
        simpa [adAlg_zero_smul] using adAlg_mul_smul_right (0 : F) x 0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, adAlg_mul_add_right, ih]

private lemma adAlg_smul_sum {ι F : Type} [Semiring F] {d : Nat}
    (c : F) (s : Finset ι) (f : ι → AdAlg F d) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adAlg_smul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, adAlg_smul_add, ih]

private noncomputable def evalAdAlg {F : Type} [CommSemiring F] {n d : Nat}
    (p : NonAssocPoly F n) (x : Fin n → AElem F d) : AdAlg F d :=
  p.1 • (1 : AdAlg F d) + p.2.sum fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t)

private lemma evalAdAlg_val {F : Type} [CommSemiring F] {n d : Nat}
    (p : NonAssocPoly F n) (x : Fin n → AElem F d) :
    (evalAdAlg p x).val = evalPolyInAd (RingHom.id F) p x := by
  classical
  have hs1 : ∀ (s : Finset (LabelTree (Fin n))) (g : LabelTree (Fin n) → AdAlg F d),
      (∑ u ∈ s, g u).val =
      (fun i j k => ∑ u ∈ s, (g u).val.1 i j k, ∑ u ∈ s, (g u).val.2) := fun s g => by
    induction s using Finset.induction_on with
    | empty => ext <;> simp [adAlg_val_zero]
    | insert u s hu ih =>
        rw [Finset.sum_insert hu]
        ext i j k
        · simp [adAlg_val_add, Finset.sum_insert hu,
            congrFun (congrFun (congrFun (congrArg Prod.fst ih) i) j) k]
        · simp [adAlg_val_add, Finset.sum_insert hu, congrArg Prod.snd ih]
  unfold evalAdAlg evalPolyInAd
  have h1 := hs1 p.2.support (fun t => p.2 t • AdAlg.mk (evalPolyInAd.evalTree x t))
  ext i j k
  · have hf := congrFun (congrFun (congrFun (congrArg Prod.fst h1) i) j) k
    dsimp only at hf
    rw [adAlg_val_add, adAlg_val_smul, adAlg_val_one]
    dsimp only [Finsupp.sum] at hf ⊢
    rw [hf]
    simp [aOne, adAlg_val_smul]
  · have hs := congrArg Prod.snd h1
    dsimp only at hs
    rw [adAlg_val_add, adAlg_val_smul, adAlg_val_one]
    dsimp only [Finsupp.sum] at hs ⊢
    rw [hs]
    simp [aOne, adAlg_val_smul]

private lemma evalAdAlg_const {F : Type} [CommSemiring F] {n d : Nat}
    (c : F) (x : Fin n → AElem F d) :
    evalAdAlg (NonAssocPoly.const c) x = c • (1 : AdAlg F d) := by
  simp [evalAdAlg, NonAssocPoly.const]

private lemma evalAdAlg_var {F : Type} [CommSemiring F] {n d : Nat}
    (i : Fin n) (x : Fin n → AElem F d) :
    evalAdAlg (NonAssocPoly.var i) x = AdAlg.mk (x i) := by
  simp [evalAdAlg, NonAssocPoly.var, adAlg_zero_smul, evalPolyInAd.evalTree, adAlg_one_smul]

private lemma evalAdAlg_add {F : Type} [CommSemiring F] {n d : Nat}
    (p₁ p₂ : NonAssocPoly F n) (x : Fin n → AElem F d) :
    evalAdAlg (NonAssocPoly.add p₁ p₂) x = evalAdAlg p₁ x + evalAdAlg p₂ x := by
  classical
  unfold evalAdAlg NonAssocPoly.add
  dsimp only
  rw [Finsupp.sum_add_index' (fun _ => adAlg_zero_smul _) (fun _ _ _ => adAlg_add_smul _ _ _)]
  rw [adAlg_add_smul]; abel

private lemma evalAdAlg_smul {F : Type} [CommSemiring F] {n d : Nat}
    (c : F) (p : NonAssocPoly F n) (x : Fin n → AElem F d) :
    evalAdAlg (NonAssocPoly.smul c p) x = c • evalAdAlg p x := by
  classical
  unfold evalAdAlg NonAssocPoly.smul
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ => adAlg_zero_smul _)]
  dsimp only [Finsupp.sum]
  rw [adAlg_smul_add, adAlg_smul_smul, adAlg_smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
  rw [smul_eq_mul, adAlg_smul_smul]

private lemma evalAdAlg_mul {F : Type} [CommSemiring F] {n d : Nat}
    (p₁ p₂ : NonAssocPoly F n) (x : Fin n → AElem F d) :
    evalAdAlg (NonAssocPoly.mul p₁ p₂) x = evalAdAlg p₁ x * evalAdAlg p₂ x := by
  classical
  have hmc : evalAdAlg (0, mulNonConst p₁.2 p₂.2) x =
      (p₁.2.sum fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t)) *
      (p₂.2.sum fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t)) := by
    unfold evalAdAlg mulNonConst
    dsimp only
    rw [adAlg_zero_smul, zero_add]
    have hrow : ∀ (t₁ : LabelTree (Fin n)) (c₁ : F),
        (p₂.2.sum fun t₂ c₂ => Finsupp.single (LabelTree.node t₁ t₂) (c₁ * c₂)).sum
          (fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t)) =
        (c₁ • AdAlg.mk (evalPolyInAd.evalTree x t₁)) *
          (p₂.2.sum fun t₂ c₂ => c₂ • AdAlg.mk (evalPolyInAd.evalTree x t₂)) := fun t₁ c₁ => by
      rw [Finsupp.sum_sum_index (fun _ => adAlg_zero_smul _) (fun _ _ _ => adAlg_add_smul _ _ _)]
      have hs : ∀ t₂ : LabelTree (Fin n),
          (Finsupp.single (LabelTree.node t₁ t₂) (c₁ * p₂.2 t₂)).sum
            (fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t)) =
          (c₁ • AdAlg.mk (evalPolyInAd.evalTree x t₁)) *
            (p₂.2 t₂ • AdAlg.mk (evalPolyInAd.evalTree x t₂)) := fun t₂ => by
        rw [Finsupp.sum_single_index (adAlg_zero_smul _), adAlg_mul_smul_left,
          adAlg_mul_smul_right, ← adAlg_smul_smul]
        rfl
      have hcongr : p₂.2.sum (fun t₂ c₂ =>
            (Finsupp.single (LabelTree.node t₁ t₂) (c₁ * c₂)).sum
              (fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t))) =
          p₂.2.sum (fun t₂ c₂ =>
            (c₁ • AdAlg.mk (evalPolyInAd.evalTree x t₁)) *
              (c₂ • AdAlg.mk (evalPolyInAd.evalTree x t₂))) :=
        Finset.sum_congr rfl fun t₂ _ => hs t₂
      rw [hcongr]
      dsimp only [Finsupp.sum]
      rw [adAlg_mul_sum_right]
    rw [Finsupp.sum_sum_index (fun _ => adAlg_zero_smul _) (fun _ _ _ => adAlg_add_smul _ _ _)]
    dsimp only [Finsupp.sum]
    rw [adAlg_mul_sum_left]
    exact Finset.sum_congr rfl fun t₁ _ => hrow t₁ (p₁.2 t₁)
  have hdec : NonAssocPoly.mul p₁ p₂ =
      NonAssocPoly.add
        (NonAssocPoly.add (NonAssocPoly.const (p₁.1 * p₂.1))
          (NonAssocPoly.smul p₁.1 (0, p₂.2)))
        (NonAssocPoly.add (NonAssocPoly.smul p₂.1 (0, p₁.2))
          (0, mulNonConst p₁.2 p₂.2)) := by
    ext1
    · simp [NonAssocPoly.mul, NonAssocPoly.add, NonAssocPoly.smul, NonAssocPoly.const]
    · simp [NonAssocPoly.mul, NonAssocPoly.add, NonAssocPoly.smul, NonAssocPoly.const]
      abel
  rw [hdec, evalAdAlg_add, evalAdAlg_add, evalAdAlg_add, evalAdAlg_const,
    evalAdAlg_smul, evalAdAlg_smul, hmc]
  have hp1_0 : evalAdAlg (0, p₁.2) x = p₁.2.sum fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t) := by
    simp [evalAdAlg, adAlg_zero_smul]
  have hp2_0 : evalAdAlg (0, p₂.2) x = p₂.2.sum fun t c => c • AdAlg.mk (evalPolyInAd.evalTree x t) := by
    simp [evalAdAlg, adAlg_zero_smul]
  rw [hp1_0, hp2_0]
  unfold evalAdAlg
  rw [adAlg_mul_add_left, adAlg_mul_add_right, adAlg_mul_add_right,
    adAlg_mul_smul_left, adAlg_mul_smul_right, adAlg_mul_smul_left, adAlg_mul_smul_right]
  have h11 : (1 : AdAlg F d) * 1 = 1 := AdAlg.ext (aMul_one aOne)
  have h1s : ∀ a : AdAlg F d, (1 : AdAlg F d) * a = a := fun a => AdAlg.ext (one_aMul a.val)
  have hs1 : ∀ a : AdAlg F d, a * (1 : AdAlg F d) = a := fun a => AdAlg.ext (aMul_one a.val)
  rw [h11, h1s, hs1, ← adAlg_smul_smul]

/-- Bridge between black-box evaluation `C.evalIn` in `AdAlg F d` and symbolic
`evalPolyInAd (RingHom.id F) C.evalNonComm x`. -/
theorem evalIn_adAlg_eq_evalPolyInAd {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (x : Fin n → AElem F d) :
    (C.evalIn (fun i => AdAlg.mk (x i))).val = evalPolyInAd (RingHom.id F) C.evalNonComm x := by
  have hgen : ∀ (gs : List (NonAssocGate F n)) (vals : List (NonAssocPoly F n)),
      evalNonAssocGatesIn (fun i => AdAlg.mk (x i)) (vals.map fun p => evalAdAlg p x) gs =
      (evalNonCommGates vals gs).map fun p => evalAdAlg p x := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        simp only [evalNonAssocGatesIn, evalNonCommGates]
        have hget : ∀ k, (vals.map fun p => evalAdAlg p x).getD k 0 =
            evalAdAlg (vals.getD k (NonAssocPoly.const 0)) x := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[k]? with
          | none => simp [evalAdAlg_const, adAlg_zero_smul]
          | some _ => rfl
        cases g with
        | const c =>
            dsimp only
            rw [← evalAdAlg_const c x]
            have happ : (vals.map fun p => evalAdAlg p x) ++
                  [evalAdAlg (NonAssocPoly.const c) x] =
                (vals ++ [NonAssocPoly.const c]).map fun p => evalAdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | var i =>
            dsimp only
            rw [← evalAdAlg_var i x]
            have happ : (vals.map fun p => evalAdAlg p x) ++
                  [evalAdAlg (NonAssocPoly.var i) x] =
                (vals ++ [NonAssocPoly.var i]).map fun p => evalAdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | linComb c₁ a c₂ b =>
            dsimp only
            have hlin : c₁ • (vals.map fun p => evalAdAlg p x).getD a 0 +
                c₂ • (vals.map fun p => evalAdAlg p x).getD b 0 =
                evalAdAlg (NonAssocPoly.add
                  (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
                  (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))) x := by
              rw [evalAdAlg_add, evalAdAlg_smul, evalAdAlg_smul, hget a, hget b]
            let r := NonAssocPoly.add
              (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
              (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))
            rw [hlin]
            have happ : (vals.map fun p => evalAdAlg p x) ++ [evalAdAlg r x] =
                (vals ++ [r]).map fun p => evalAdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
        | mul a b =>
            dsimp only
            have hmul : (vals.map fun p => evalAdAlg p x).getD a 0 *
                (vals.map fun p => evalAdAlg p x).getD b 0 =
                evalAdAlg (NonAssocPoly.mul
                  (vals.getD a (NonAssocPoly.const 0))
                  (vals.getD b (NonAssocPoly.const 0))) x := by
              rw [evalAdAlg_mul, hget a, hget b]
            let r := NonAssocPoly.mul
              (vals.getD a (NonAssocPoly.const 0))
              (vals.getD b (NonAssocPoly.const 0))
            rw [hmul]
            have happ : (vals.map fun p => evalAdAlg p x) ++ [evalAdAlg r x] =
                (vals ++ [r]).map fun p => evalAdAlg p x := by
              rw [List.map_append, List.map_singleton]
            rw [happ]; exact ih _
  have h := hgen C.gates []
  simp only [List.map_nil] at h
  unfold NonAssocArithCircuit.evalIn NonAssocArithCircuit.evalNonComm
  rw [h, ← evalAdAlg_val]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let gs := evalNonCommGates [] C.gates
  cases gs[C.out]? with
  | none => simp [adAlg_val_zero, evalAdAlg_const, adAlg_zero_smul]
  | some _ => rfl

/-- Cold-P2 univariate degree cap `D_max` for nonassociative black-box PIT (`Theorems 4 & 15`):
`mrs25UnambigMaxDeg (n * d * d) d (3 * d^4 * s + 1) Δ` (`(n * d * s)^{O(Δ + 1)}`). -/
def mrs25NonAssocMaxDeg (n d s Δ : Nat) : Nat :=
  mrs25UnambigMaxDeg (n * d * d) d (3 * d ^ 4 * s + 1) Δ

/-- Explicit `(n * d * s)^{O(Δ + 1)}` black-box hitting set inside `(CdAlg F d)^n` (containing
the `0`-probe for constant-term isolation under `[MRS25-E3]`). -/
noncomputable def commNonAssocBlackBoxHS (n d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) : Finset (Fin n → CdAlg F d) :=
  insert (fun _ => 0)
    ((blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).image fun z i =>
      CdAlg.mk (zPointEval F n d z i))

/-- Cardinality bound for `commNonAssocBlackBoxHS`: at most
`1 + (mrs25TupleBoundN (n * d * d) (3 * d^4 * s + 1) Δ) ^ (Δ + 1) * S.card`. -/
theorem card_commNonAssocBlackBoxHS_le (n d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) :
    (commNonAssocBlackBoxHS n d s Δ S).card ≤
      1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card := by
  calc (commNonAssocBlackBoxHS n d s Δ S).card
      ≤ ((blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).image fun z i =>
          CdAlg.mk (zPointEval F n d z i)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card + 1 :=
        Nat.add_le_add_right (card_blackBoxUnambiguousHS_le _ _ _ _ S) 1
    _ = _ := by omega

/-- **`MRS25 Theorem 4` (`theorem4_comm_nonassoc_blackbox_pit`, guarded `[MRS25-E1]`, `[MRS25-E3]`, Cold-P2):**
Over **any** field `[Field F]` satisfying **`(2 : F) ≠ 0`** and finite subset `S : Finset F` with
`mrs25NonAssocMaxDeg n d s Δ < S.card` (zero field extensions!), `commNonAssocBlackBoxHS n d s Δ S`
hits every nonzero well-formed commutative nonassociative circuit `C` of size `≤ s`, max product
depth `≤ Δ`, and unknown total degree `≤ d`. -/
theorem theorem4_comm_nonassoc_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n d s Δ : Nat} (S : Finset F) (hS : mrs25NonAssocMaxDeg n d s Δ < S.card)
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (hs : C.size ≤ s) (hΔ : C.maxProdDepth ≤ Δ) (hdeg : C.evalComm.HasDegreeLe d) :
    C.evalComm ≠ (0, 0) ↔ ∃ x ∈ commNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0 := by
  constructor
  · intro hne
    rcases (setMultilinearComm_unknownDeg_nonzero_iff h2 C hwf hdeg).mp hne with h0 | ⟨kdeg, hk⟩
    · refine ⟨fun _ => 0, Finset.mem_insert_self _ _, fun hz => h0 ?_⟩
      have hev := congrArg CdAlg.val hz
      rw [show (fun _ : Fin n => (0 : CdAlg F d)) = fun i => CdAlg.mk ((0 : A'Elem F d), (0 : F)) from rfl,
        evalIn_cdAlg_eq_evalPolyInCd] at hev
      exact hev
    · have hl17 := lemma17_setMultilinearComm_correct h2 C hwf kdeg
      have hpb := setMultilinearOfMode_parseTree_bounds true C hwf kdeg
      have hs' : (setMultilinearComm C kdeg).size ≤ 3 * d ^ 4 * s + 1 :=
        le_trans hl17.2.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) 1)
      have hΔ' : (setMultilinearComm C kdeg).maxProdDepth ≤ Δ := le_trans hl17.2.2.2.2.1 hΔ
      obtain ⟨z, hz_mem, hz_nz⟩ := (theorem5_unambiguous_blackbox_pit S hS
        (setMultilinearComm C kdeg) hl17.1 hl17.2.2.1 hs' hΔ'
        (fun u hu => (hpb.1 u hu).1)).mp hk
      refine ⟨fun i => CdAlg.mk (zPointEval F n d z i),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz_mem), fun h0 => hz_nz ?_⟩
      rw [← (setMultilinearComm C kdeg).eval_toMvPoly, evalSetMultilinearComm_eq_evalPolyInCd_entry C hwf kdeg z]
      have hval := congrArg (fun a : CdAlg F d => a.val.1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩ ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) h0
      rw [evalIn_cdAlg_eq_evalPolyInCd] at hval
      exact hval
  · rintro ⟨x, _, hnz⟩ h0
    apply hnz
    ext1
    have h1 := evalIn_cdAlg_eq_evalPolyInCd C (fun i => (x i).val)
    have hx : (fun i => CdAlg.mk (x i).val) = x := by funext i; cases x i; rfl
    rw [hx] at h1
    rw [h1, h0]
    simp [evalPolyInCd, cdAlg_val_zero]
    rfl

/-- Infinite-field corollary of `Theorem 4` (`[Infinite F]` with `(2 : F) ≠ 0`). -/
theorem theorem4_comm_nonassoc_blackbox_pit_infinite {F : Type} [Field F] [DecidableEq F]
    [Infinite F] (h2 : (2 : F) ≠ 0) (n d s Δ : Nat) :
    ∃ H : Finset (Fin n → CdAlg F d),
      H.card ≤ 1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) *
        (mrs25NonAssocMaxDeg n d s Δ + 1) ∧
      ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
        C.maxProdDepth ≤ Δ → C.evalComm.HasDegreeLe d →
        (C.evalComm ≠ (0, 0) ↔ ∃ x ∈ H, C.evalIn x ≠ 0) := by
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq F (mrs25NonAssocMaxDeg n d s Δ + 1)
  refine ⟨commNonAssocBlackBoxHS n d s Δ S, ?_, fun C hwf hs hΔ hdeg =>
    theorem4_comm_nonassoc_blackbox_pit h2 S (by omega) C hwf hs hΔ hdeg⟩
  rw [← hS_card]
  exact card_commNonAssocBlackBoxHS_le n d s Δ S

/-- Explicit `(n * d * s)^{O(Δ + 1)}` black-box hitting set inside `(AdAlg F d)^n` over **every**
field `[Field F]` (including `ZMod 2`), containing the `0`-probe for constant-term isolation. -/
noncomputable def nonCommNonAssocBlackBoxHS (n d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) : Finset (Fin n → AdAlg F d) :=
  insert (fun _ => 0)
    ((blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).image fun z i =>
      AdAlg.mk (zPointEval F n d z i))

/-- Cardinality bound for `nonCommNonAssocBlackBoxHS`: at most
`1 + (mrs25TupleBoundN (n * d * d) (3 * d^4 * s + 1) Δ) ^ (Δ + 1) * S.card`. -/
theorem card_nonCommNonAssocBlackBoxHS_le (n d s Δ : Nat) {F : Type} [Field F] [DecidableEq F]
    (S : Finset F) :
    (nonCommNonAssocBlackBoxHS n d s Δ S).card ≤
      1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card := by
  calc (nonCommNonAssocBlackBoxHS n d s Δ S).card
      ≤ ((blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).image fun z i =>
          AdAlg.mk (zPointEval F n d z i)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (blackBoxUnambiguousHS (n * d * d) d (3 * d ^ 4 * s + 1) Δ S).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card + 1 :=
        Nat.add_le_add_right (card_blackBoxUnambiguousHS_le _ _ _ _ S) 1
    _ = _ := by omega

/-- **`MRS25 Theorem 15` (`theorem15_noncomm_blackbox_pit`, all fields incl. `ZMod 2`, Cold-P2):**
Over **every** field `[Field F]` (NO characteristic restriction!) and finite subset `S : Finset F`
with `mrs25NonAssocMaxDeg n d s Δ < S.card`, `nonCommNonAssocBlackBoxHS n d s Δ S` hits every
nonzero well-formed noncommutative nonassociative circuit `C` of size `≤ s`, max product depth
`≤ Δ`, and unknown total degree `≤ d`. -/
theorem theorem15_noncomm_blackbox_pit {F : Type} [Field F] [DecidableEq F]
    {n d s Δ : Nat} (S : Finset F) (hS : mrs25NonAssocMaxDeg n d s Δ < S.card)
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (hs : C.size ≤ s) (hΔ : C.maxProdDepth ≤ Δ) (hdeg : C.evalNonComm.HasDegreeLe d) :
    C.evalNonComm ≠ (0, 0) ↔ ∃ x ∈ nonCommNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0 := by
  constructor
  · intro hne
    rcases (setMultilinearNonComm_unknownDeg_nonzero_iff C hwf hdeg).mp hne with h0 | ⟨kdeg, hk⟩
    · refine ⟨fun _ => 0, Finset.mem_insert_self _ _, fun hz => h0 ?_⟩
      have hev := congrArg AdAlg.val hz
      rw [show (fun _ : Fin n => (0 : AdAlg F d)) = fun i => AdAlg.mk ((0 : A'Elem F d), (0 : F)) from rfl,
        evalIn_adAlg_eq_evalPolyInAd] at hev
      exact hev
    · have hl20 := lemma20_setMultilinearNonComm_correct C hwf kdeg
      have hpb := setMultilinearOfMode_parseTree_bounds false C hwf kdeg
      have hs' : (setMultilinearNonComm C kdeg).size ≤ 3 * d ^ 4 * s + 1 :=
        le_trans hl20.2.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) 1)
      have hΔ' : (setMultilinearNonComm C kdeg).maxProdDepth ≤ Δ := le_trans hl20.2.2.2.2.1 hΔ
      obtain ⟨z, hz_mem, hz_nz⟩ := (theorem5_unambiguous_blackbox_pit S hS
        (setMultilinearNonComm C kdeg) hl20.1 hl20.2.2.1 hs' hΔ'
        (fun u hu => (hpb.1 u hu).1)).mp hk
      refine ⟨fun i => AdAlg.mk (zPointEval F n d z i),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz_mem), fun h0 => hz_nz ?_⟩
      rw [← (setMultilinearNonComm C kdeg).eval_toMvPoly, evalSetMultilinearNonComm_eq_evalPolyInAd_entry C hwf kdeg z]
      have hval := congrArg (fun a : AdAlg F d => a.val.1 ⟨0, Nat.zero_lt_succ d⟩
        ⟨kdeg.val + 1, Nat.lt_succ_of_le kdeg.isLt⟩ ⟨0, Nat.zero_lt_of_lt kdeg.isLt⟩) h0
      rw [evalIn_adAlg_eq_evalPolyInAd] at hval
      exact hval
  · rintro ⟨x, _, hnz⟩ h0
    apply hnz
    ext1
    have h1 := evalIn_adAlg_eq_evalPolyInAd C (fun i => (x i).val)
    have hx : (fun i => AdAlg.mk (x i).val) = x := by funext i; cases x i; rfl
    rw [hx] at h1
    rw [h1, h0]
    simp [evalPolyInAd, adAlg_val_zero]
    rfl

/-- Infinite-field corollary of `Theorem 15` (unconditional characteristic over `[Infinite F]`). -/
theorem theorem15_noncomm_blackbox_pit_infinite {F : Type} [Field F] [DecidableEq F]
    [Infinite F] (n d s Δ : Nat) :
    ∃ H : Finset (Fin n → AdAlg F d),
      H.card ≤ 1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) *
        (mrs25NonAssocMaxDeg n d s Δ + 1) ∧
      ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
        C.maxProdDepth ≤ Δ → C.evalNonComm.HasDegreeLe d →
        (C.evalNonComm ≠ (0, 0) ↔ ∃ x ∈ H, C.evalIn x ≠ 0) := by
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq F (mrs25NonAssocMaxDeg n d s Δ + 1)
  refine ⟨nonCommNonAssocBlackBoxHS n d s Δ S, ?_, fun C hwf hs hΔ hdeg =>
    theorem15_noncomm_blackbox_pit S (by omega) C hwf hs hΔ hdeg⟩
  rw [← hS_card]
  exact card_nonCommNonAssocBlackBoxHS_le n d s Δ S

end PNP.MRS25BlackBoxAndWhiteBoxPITTheorem
