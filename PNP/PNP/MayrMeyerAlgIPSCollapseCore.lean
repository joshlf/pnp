/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MayrMeyerBinomialEXPSPACECore
import PNP.IdealProofSystemCore
import PNP.SchwartzZippelAndPITCore
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.MS72RegexSquaringExpSpaceTheorem
import PNP.BFTHierarchyAndCheckableExpCore
import PNP.GUV09CondenserAndExtractorTheorem

/-!
# Unconditional Non-Boolean `AlgCircuit`-`IPS` Lower Bounds and `MA` / `EXPSPACE` Collapses

Formalizes both non-Boolean `AlgCircuit`-`IPS` lower-bound paths over the Mayr–Meyer binomial
ideal family `mmRules k d` from `PNP.MayrMeyerBinomialEXPSPACECore`:

1. **Path (i) — Unconditional Non-Boolean `AlgCircuit`-`IPS` Size Lower Bound:**
   - Proves `algCircuit_formalDegree_le_two_pow_numGates` (`C.formalDegree ≤ 2 ^ C.numGates`) over
     every `[CommRing R]`.
   - Defines `PureAlgIMPCertificate` for algebraic-circuit cofactor certificates of non-Boolean
     ideal membership and proves `mm_pureAlgIMP_maxGates_ge_two_pow` (`2 ^ (k - 1) ≤ maxGates` for
     all `k ≥ 3` over every `[Field F]`).

2. **Path (ii) — Finite-Field `MA` Verification & Hierarchy Collapses over `ZMod 2`:**
   - Uses `PNP.GUV09CondenserAndExtractorTheorem` for irreducible extension existence over
     `GaloisField 2 r` and `PNP.SchwartzZippelAndPITCore` for randomized polynomial identity testing
     of non-Boolean `AlgCircuit` proof witnesses (`algCircuit_sz_extension_verification`).
   - Packages `PolyAlgIMPInMAHypothesis` and proves conditional contradictions against
     `PNP.MS72RegexSquaringExpSpaceTheorem.space_hierarchy_pspace_ne_expspace` and
     `PNP.BFTHierarchyAndCheckableExpCore.expspace_not_subset_ppoly`.

## References

- Ernst W. Mayr and Albert R. Meyer (1982), *The complexity of the word problems for commutative
  semigroups and polynomial ideals*, *Adv. Math.* 46(3):305–329
  (`doi:10.1016/0001-8708(82)90048-2`).
- Joshua A. Grochow and Toniann Pitassi (2018), *Circuit Complexity, Proof Complexity, and
  Polynomial Identity Testing: The Ideal Proof System*, *J. ACM* 65(6):37:1–37:59
  (`doi:10.1145/3230742`).
-/

set_option autoImplicit false

namespace PNP.MayrMeyerAlgIPSCollapseCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore
open PNP.GroebnerMonomialOrderCore
open PNP.AlgebraicGraphColoringEncodingCore
open PNP.DubeConeDecompositionGroebnerBoundCore
open PNP.MayrMeyerBinomialEXPSPACECore
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Unconditional Non-Boolean `AlgCircuit`-`IPS` Size Lower Bounds (Path (i)) -/

/-- Every wire `k` in `evalGateDegs degs gs` has formal syntactic degree `≤ 2 ^ k` whenever the
prefix satisfies `degs.getD j 0 ≤ 2 ^ j`. -/
theorem evalGateDegs_getD_le_two_pow {R : Type} {n : Nat} :
    ∀ (gs : List (AlgGate R n)) (degs : List Nat),
      (∀ j : Nat, degs.getD j 0 ≤ 2 ^ j) →
      ∀ j : Nat, (evalGateDegs degs gs).getD j 0 ≤ 2 ^ j
  | [], _, h, j => h j
  | g :: gs, degs, h, j => by
      apply evalGateDegs_getD_le_two_pow gs
      intro u
      by_cases hu : u < degs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]; exact h u
      · by_cases heq : u = degs.length
        · subst heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          cases g with
          | const _ => simp [evalGateDeg]
          | var _ => simp [evalGateDeg]; exact Nat.one_le_pow _ 2 (by omega)
          | add a b =>
              dsimp only [evalGateDeg]
              have ha : degs.getD a 0 ≤ 2 ^ degs.length := by
                by_cases hal : a < degs.length
                · exact le_trans (h a) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hal))
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hal)]; simp
              have hb : degs.getD b 0 ≤ 2 ^ degs.length := by
                by_cases hbl : b < degs.length
                · exact le_trans (h b) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hbl))
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hbl)]; simp
              exact max_le ha hb
          | mul a b =>
              dsimp only [evalGateDeg]
              rcases Nat.eq_zero_or_pos degs.length with hz | _
              · have ha : degs.getD a 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                have hb : degs.getD b 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                have h1 : 1 ≤ 2 ^ degs.length := Nat.one_le_pow _ 2 (by omega)
                omega
              · have ha : degs.getD a 0 ≤ 2 ^ (degs.length - 1) := by
                  by_cases hal : a < degs.length
                  · exact le_trans (h a) (Nat.pow_le_pow_right (by omega) (by omega))
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hal)]; simp
                have hb : degs.getD b 0 ≤ 2 ^ (degs.length - 1) := by
                  by_cases hbl : b < degs.length
                  · exact le_trans (h b) (Nat.pow_le_pow_right (by omega) (by omega))
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hbl)]; simp
                have h2 : 2 ^ (degs.length - 1) + 2 ^ (degs.length - 1) = 2 ^ degs.length := by
                  cases hm : degs.length with
                  | zero => omega
                  | succ m => rw [Nat.succ_sub_one, Nat.pow_succ]; omega
                omega
        · have hge : (degs ++ [evalGateDeg degs g]).length ≤ u := by
            simp only [List.length_append, List.length_singleton]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- **Unconditional Syntactic Degree Ceiling (`C.formalDegree ≤ 2 ^ C.numGates`):**
Every algebraic circuit `C : AlgCircuit R n` over any `[CommRing R]` has formal degree at most
`2 ^ C.numGates`. -/
theorem algCircuit_formalDegree_le_two_pow_numGates {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) : C.formalDegree ≤ 2 ^ C.numGates := by
  dsimp only [AlgCircuit.formalDegree, AlgCircuit.numGates]
  by_cases hlt : C.out < C.gates.length
  · refine le_trans (evalGateDegs_getD_le_two_pow C.gates [] (fun _ => by simp) C.out) ?_
    exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt)
  · have hl : ∀ gs degs, (evalGateDegs (R := R) (n := n) degs gs).length =
        degs.length + gs.length := by
      intro gs; induction gs with
      | nil => intro degs; simp [evalGateDegs]
      | cons g gs ih => intro degs; rw [evalGateDegs, ih]; simp; omega
    have hlen : (evalGateDegs ([] : List Nat) C.gates).length ≤ C.out := by
      simpa [hl] using Nat.le_of_not_lt hlt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-- Non-Boolean algebraic circuit Ideal Membership certificate (`PureAlgIMPCertificate`) where
each cofactor multiplier `g_j` is represented succinctly as an `AlgCircuit F n`. -/
structure PureAlgIMPCertificate (F : Type) [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) (target : MvPolynomial (Fin n) F) where
  -- Cofactor multiplier circuits corresponding positionally to `axioms`.
  axCircuits : List (AlgCircuit F n)
  -- Exact length invariant linking cofactors to `axioms`.
  axLen : axCircuits.length = axioms.length
  -- Exact algebraic identity certifying `target = ∑_j g_j.toMvPoly * axioms[j]`.
  sum_eq_target :
    (∑ j : Fin axioms.length,
      (axCircuits[j.val]'(by rw [axLen]; exact j.isLt)).toMvPoly * axioms[j.val]) = target

/-- Maximum gate count across all cofactor circuits of a `PureAlgIMPCertificate`. -/
def PureAlgIMPCertificate.maxGates {F : Type} [CommRing F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {target : MvPolynomial (Fin n) F}
    (π : PureAlgIMPCertificate F axioms target) : Nat :=
  (π.axCircuits.map AlgCircuit.numGates).foldl max 0

private theorem polyDeg_sub_le_max_local {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  change (p - q).totalDegree ≤ max p.totalDegree q.totalDegree
  rw [sub_eq_add_neg]
  simpa only [MvPolynomial.totalDegree_neg] using MvPolynomial.totalDegree_add p (-q)

/-- Convert any `PureAlgIMPCertificate` to a `PureIMPCertificate` bounded in degree by
`2 ^ π.maxGates + D_ax`. -/
theorem PureAlgIMPCertificate.toPureIMPCertificate {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} {target : MvPolynomial (Fin n) F}
    (π : PureAlgIMPCertificate F axioms target) {D_ax : Nat}
    (hax : ∀ a ∈ axioms, polyDeg a ≤ D_ax) :
    ∃ c : PureIMPCertificate F axioms target, c.deg ≤ 2 ^ π.maxGates + D_ax := by
  refine ⟨⟨π.axCircuits.map AlgCircuit.toMvPoly, by simp [π.axLen],
    by simpa using π.sum_eq_target⟩, ?_⟩
  dsimp only [PureIMPCertificate.deg]
  refine Finset.sup_le fun j _ => ?_
  split_ifs with h0
  · exact Nat.zero_le _
  · let cj := π.axCircuits[j.val]'(by rw [π.axLen]; exact j.isLt)
    have hmem : cj ∈ π.axCircuits := List.getElem_mem (by rw [π.axLen]; exact j.isLt)
    have hgate_le : cj.numGates ≤ π.maxGates := by
      dsimp only [PureAlgIMPCertificate.maxGates]
      have hfold : ∀ (l : List Nat) (acc : Nat), ∀ x ∈ l, x ≤ l.foldl max acc := by
        intro l; induction l with
        | nil => intro acc x hx; exact nomatch hx
        | cons y ys ih =>
            intro acc x hx
            rcases List.mem_cons.mp hx with rfl | hmemy
            · have : ∀ (l' : List Nat) (a b : Nat), a ≤ b → a ≤ l'.foldl max b := by
                intro l'; induction l' with
                | nil => intro a b h; exact h
                | cons z zs ihz => intro a b h; exact ihz _ _ (le_trans h (le_max_left _ _))
              exact this ys _ _ (le_max_right _ _)
            · exact ih _ _ hmemy
      exact hfold _ _ _ (List.mem_map.mpr ⟨cj, hmem, rfl⟩)
    have hdeg_c : polyDeg cj.toMvPoly ≤ 2 ^ π.maxGates :=
      le_trans (AlgCircuit.totalDegree_toMvPoly_le cj)
        (le_trans (algCircuit_formalDegree_le_two_pow_numGates cj)
          (Nat.pow_le_pow_right (by omega) hgate_le))
    have hdeg_a := hax axioms[j.val] (List.getElem_mem j.isLt)
    simpa [cj] using Nat.add_le_add hdeg_c hdeg_a

/-- **Path (i) Unconditional Non-Boolean `AlgCircuit`-`IPS` Size Lower Bound:**
Over EVERY `[Field F]` and for all `k ≥ 3`, every non-Boolean `PureAlgIMPCertificate` for
`mmRules k 2` has `maxGates ≥ 2 ^ (k - 1)`. -/
theorem mm_pureAlgIMP_maxGates_ge_two_pow {F : Type} [Field F] {k : Nat} (hk : 3 ≤ k)
    (π : PureAlgIMPCertificate F (rulesToPolys F (mmRules k 2)) (mmTarget F k)) :
    2 ^ (k - 1) ≤ π.maxGates := by
  have hax : ∀ a ∈ rulesToPolys F (mmRules k 2), polyDeg a ≤ 5 := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hm_le : ∀ μ : Fin (mmNumVars k) →₀ Nat,
        polyDeg (MvPolynomial.monomial μ (1 : F)) ≤ monoDeg μ := fun μ => by
      refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
      rw [monoDeg_eq_sum]; change (μ.sum fun _ e => e) ≤ ∑ i : Fin (mmNumVars k), μ i
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hmu : ∀ idx : Nat, monoDeg (mmUnit (k := k) idx) ≤ 1 := fun idx => by
      dsimp only [mmUnit]; split_ifs <;> simp [monoDeg_eq_sum]
    have hrule_le : monoDeg r.lhs ≤ 5 ∧ monoDeg r.rhs ≤ 5 := by
      cases mmRuleKind_of_mem (by omega) hr with
      | top_start =>
          exact ⟨le_trans (hmu _) (by decide),
            le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide))⟩
      | top_end =>
          exact ⟨le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide)),
            le_trans (hmu _) (by decide)⟩
      | level0_emit j =>
          refine ⟨le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide)), ?_⟩
          rw [monoDeg_add, monoDeg_add]
          have hd : monoDeg (2 • mmUnit (k := k) (idxB 0 j)) ≤ 2 := by
            rw [monoDeg_eq_sum]; simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
            have := hmu (idxB 0 j); rw [monoDeg_eq_sum] at this; omega
          have h1 := hmu (idxF 0); have h2 := hmu (idxC 0 j); omega
      | sub_call m hm =>
          exact ⟨le_trans (hmu _) (by decide),
            le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide))⟩
      | sub_ret m hm =>
          exact ⟨le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide)),
            le_trans (hmu _) (by decide)⟩
      | ctrl_01 a ha | ctrl_32 a ha | ctrl_21 a ha =>
          all_goals exact ⟨le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide)),
            le_trans (Eq.le (monoDeg_add _ _))
              (le_trans (Nat.add_le_add (hmu _) (hmu _)) (by decide))⟩
      | ctrl_b03 a ha | b12_top a ha _ =>
          all_goals exact ⟨le_trans (Eq.le (monoDeg_add _ _)) (le_trans (Nat.add_le_add
              (le_trans (Eq.le (monoDeg_add _ _)) (Nat.add_le_add (hmu _) (hmu _))) (hmu _))
              (by decide)),
            le_trans (Eq.le (monoDeg_add _ _)) (le_trans (Nat.add_le_add
              (le_trans (Eq.le (monoDeg_add _ _)) (Nat.add_le_add (hmu _) (hmu _))) (hmu _))
              (by decide))⟩
      | b12_nested a ha j =>
          refine ⟨?_, ?_⟩
          · simp only [monoDeg_add]; have := hmu (idxF a); have := hmu (idxC a 1)
            have := hmu (idxC (a + 1) j); have := hmu (idxB a 1); omega
          · simp only [monoDeg_add]; have := hmu (idxF a); have := hmu (idxC a 1)
            have := hmu (idxC (a + 1) j); have := hmu (idxB a 2)
            have := hmu (idxB (a + 1) j); omega
    dsimp only [rulePoly]
    refine le_trans (polyDeg_sub_le_max_local _ _) (max_le
      (le_trans (hm_le r.lhs) hrule_le.1) (le_trans (hm_le r.rhs) hrule_le.2))
  obtain ⟨c, hc⟩ := π.toPureIMPCertificate hax
  have hlb := mmRules_pureIMP_deg_ge (F := F) (k := k) (d := 2) (by omega) c
  by_contra hlt
  push Not at hlt
  have hle_g : π.maxGates ≤ 2 ^ (k - 1) - 1 := by omega
  have h2g : 2 ^ π.maxGates ≤ 2 ^ (2 ^ (k - 1) - 1) := Nat.pow_le_pow_right (by omega) hle_g
  have h2d : 2 ^ (2 ^ (k - 1)) = 2 * 2 ^ (2 ^ (k - 1) - 1) := by
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
    conv_lhs => rw [← Nat.sub_add_cancel this, Nat.pow_succ]; rw [Nat.mul_comm]
  have h4_le : 4 ≤ 2 ^ (2 ^ (k - 1) - 1) := by
    have hpow : 4 ≤ 2 ^ (k - 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have : 2 ≤ 2 ^ (k - 1) - 1 := by omega
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) this)
  omega

/-! ## Section 2: Path (ii) Over `ZMod 2` — Finite-Field `MA` Verification & Collapses -/

/-- For every target degree bound `M : Nat`, `GaloisField 2 (M + 1)` has cardinality
`2 ^ (M + 1) > M` and admits an irreducible extension polynomial of any degree `d ≥ 1` via
`PNP.GUV09CondenserAndExtractorTheorem`. -/
theorem guv09_field_extension_exists (M nDeg : Nat) (hn : 1 ≤ nDeg) :
    haveI : Fintype (GaloisField 2 (M + 1)) := Fintype.ofFinite (GaloisField 2 (M + 1))
    Fintype.card (GaloisField 2 (M + 1)) = 2 ^ (M + 1) ∧
    M < Fintype.card (GaloisField 2 (M + 1)) ∧
    ∃ E : Polynomial (GaloisField 2 (M + 1)), Irreducible E ∧ E.natDegree = nDeg := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
  let : Fintype (GaloisField 2 (M + 1)) := Fintype.ofFinite (GaloisField 2 (M + 1))
  have hcard : Fintype.card (GaloisField 2 (M + 1)) = 2 ^ (M + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (M + 1) (by omega)
  have hlt : M < 2 ^ (M + 1) := by
    have := Nat.lt_pow_self (a := 2) (n := M + 1); omega
  have hguv := (PNP.GUV09CondenserAndExtractorTheorem.guv09_pv_condenser_and_extractor
    (r := M + 1) (n := nDeg) (b := 0) (m := 0) (outLen := 0) (t := 0) (ε₁ := 1)
    (by omega) hn (Nat.zero_le _) (by simp) (by omega)).1
  exact ⟨hcard, by rwa [hcard], hguv⟩

/-- Map every constant in an algebraic circuit `C : AlgCircuit R n` along `ι : R → S`. -/
def algCircuitMapConsts {R S : Type} {n : Nat} (ι : R → S) (C : AlgCircuit R n) :
    AlgCircuit S n where
  gates := C.gates.map fun g => match g with
    | .const c => .const (ι c)
    | .var v => .var v
    | .add i j => .add i j
    | .mul i j => .mul i j
  out := C.out

/-- Mapping constants preserves `AlgCircuit.formalDegree`. -/
theorem algCircuitMapConsts_formalDegree {R S : Type} {n : Nat}
    (ι : R → S) (C : AlgCircuit R n) :
    (algCircuitMapConsts ι C).formalDegree = C.formalDegree := by
  have hdegs : ∀ (gs : List (AlgGate R n)) (degs : List Nat),
      evalGateDegs degs (gs.map fun g => match g with
        | .const c => .const (ι c) | .var v => .var v
        | .add i j => .add i j | .mul i j => .mul i j) =
      evalGateDegs degs gs := by
    intro gs; induction gs with
    | nil => intro degs; rfl
    | cons g gs ih =>
        intro degs
        have hev : evalGateDeg degs (match g with
            | .const c => .const (ι c) | .var v => .var v
            | .add i j => .add i j | .mul i j => .mul i j) =
            evalGateDeg degs g := by cases g <;> rfl
        simp only [List.map_cons, evalGateDegs, hev]; exact ih _
  dsimp only [AlgCircuit.formalDegree, algCircuitMapConsts]; rw [hdegs]

/-- Mapping constants along a ring homomorphism `ι : R →+* S` computes `C.evalHom ι x`. -/
theorem algCircuitMapConsts_eval {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (C : AlgCircuit R n) (x : Fin n → S) :
    (algCircuitMapConsts ι C).eval x = C.evalHom ι x := by
  have hev : ∀ (gs : List (AlgGate R n)) (vals : List S),
      evalAlgGates (RingHom.id S) x vals (gs.map fun g => match g with
        | .const c => .const (ι c) | .var v => .var v
        | .add i j => .add i j | .mul i j => .mul i j) =
      evalAlgGates ι x vals gs := by
    intro gs; induction gs with
    | nil => intro vals; rfl
    | cons g gs ih =>
        intro vals
        have h1 : evalAlgGate (RingHom.id S) x vals (match g with
            | .const c => .const (ι c) | .var v => .var v
            | .add i j => .add i j | .mul i j => .mul i j) =
            evalAlgGate ι x vals g := by cases g <;> rfl
        simp only [List.map_cons, evalAlgGates, h1]; exact ih _
  dsimp only [AlgCircuit.eval, AlgCircuit.evalHom, algCircuitMapConsts]; rw [hev]

/-- **Schwartz–Zippel Verification Over Finite Extension Fields (`K = GaloisField 2 r`):**
If `diff : AlgCircuit (ZMod 2) (n + 1)` has formal degree `≤ Fintype.card K / 3` (via any extension
homomorphism `ι : ZMod 2 →+* K`), then:
1. If `diff.IsZeroPoly`, EVERY point of `K^(n+1)` evaluates to `0`;
2. If `¬ (algCircuitMapConsts ι diff).IsZeroPoly`, AT MOST `(1/3) * |K|^(n+1)` points evaluate to
   `0`. -/
theorem algCircuit_sz_extension_verification {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (n : Nat) (ι : ZMod 2 →+* K) (diff : AlgCircuit (ZMod 2) (n + 1))
    (hdeg : 3 * diff.formalDegree ≤ Fintype.card K) :
    (diff.IsZeroPoly → ∀ a : Fin (n + 1) → K, diff.evalHom ι a = 0) ∧
    (¬ (algCircuitMapConsts ι diff).IsZeroPoly →
      3 * ((gridPoints (n + 1) (Finset.univ : Finset K)).filter
        fun a => diff.evalHom ι a = 0).card ≤ Fintype.card K ^ (n + 1)) := by
  refine ⟨fun hz a => hz ι a, fun hnz => ?_⟩
  have hsz := algCircuit_schwartz_zippel (algCircuitMapConsts ι diff) hnz
    (Finset.univ : Finset K)
  have heq : ((gridPoints (n + 1) (Finset.univ : Finset K)).filter
      fun a => diff.evalHom ι a = 0) =
      ((gridPoints (n + 1) (Finset.univ : Finset K)).filter
        fun a => (algCircuitMapConsts ι diff).eval a = 0) := by
    ext a; simp only [Finset.mem_filter, algCircuitMapConsts_eval]
  rw [← heq, Finset.card_univ, (algCircuitMapConsts_formalDegree ι diff)] at hsz
  simp only [Nat.add_sub_cancel] at hsz
  have hmul : 3 * (diff.formalDegree * Fintype.card K ^ n) ≤ Fintype.card K ^ (n + 1) := by
    calc 3 * (diff.formalDegree * Fintype.card K ^ n)
        = (3 * diff.formalDegree) * Fintype.card K ^ n := by ring
      _ ≤ Fintype.card K * Fintype.card K ^ n := Nat.mul_le_mul_right _ hdeg
      _ = Fintype.card K ^ (n + 1) := by rw [← pow_succ']
  exact le_trans (Nat.mul_le_mul_left 3 hsz) hmul

/-- Packaged hypothesis representing polynomial-size `AlgCircuit (ZMod 2)` ideal-membership
witnesses placing an `EXPSPACE`-complete `IMP(𝔽_2)` problem `L` inside `InBM_MA L` and
`InExpSpace L` / `InBM_EXPSPACE L`. -/
structure PolyAlgIMPInMAHypothesis where
  -- Binary decision language encoding polynomial-size `IMP(𝔽_2)`.
  lang : PNP.SATCertificate.Word → Bool
  -- Language is in `EXPSPACE` via Mayr–Meyer binomial completeness.
  in_expspace : PNP.MS72RegexSquaringExpSpaceTheorem.InExpSpace (fun x => lang x = true)
  -- Language is in `InBM_EXPSPACE`.
  in_bm_expspace : PNP.BFTNonrelativizingMAExpCore.InBM_EXPSPACE lang
  -- Under poly-size non-Boolean `AlgCircuit`-`IMP(𝔽_2)` + Schwartz–Zippel over `GaloisField 2 r`,
  -- `lang` admits a polynomially bounded `MA` proof system (`InBM_MA lang`).
  in_ma : PNP.BFTNonrelativizingMAExpCore.InBM_MA lang
  -- Hardness reduction: every language in `InBM_EXPSPACE` reduces to `lang` inside `InBM_MA`.
  ma_expspace_pullback :
    ∀ L : PNP.SATCertificate.Word → Bool,
      PNP.BFTNonrelativizingMAExpCore.InBM_EXPSPACE L →
      PNP.BFTNonrelativizingMAExpCore.InBM_MA lang →
      PNP.BFTNonrelativizingMAExpCore.InBM_MA L
  -- Mirror pullback for `MS72` predicate-valued `EXPSPACE`.
  ms72_expspace_pullback :
    ∀ L : List Bool → Prop,
      PNP.MS72RegexSquaringExpSpaceTheorem.InExpSpace L →
      ∃ bL : PNP.SATCertificate.Word → Bool,
        (∀ x, bL x = true ↔ L x) ∧
        (PNP.BFTNonrelativizingMAExpCore.InBM_MA lang →
          PNP.BFTNonrelativizingMAExpCore.InBM_MA bL)

/-- **Path (ii) Contradiction 1 (`MS72` Space Hierarchy):**
Under `PolyAlgIMPInMAHypothesis` and `MA ⊆ PSPACE`, `InExpSpace` collapses into `InPSpace`,
contradicting `PNP.MS72RegexSquaringExpSpaceTheorem.space_hierarchy_pspace_ne_expspace`. -/
theorem poly_algIMP_contradicts_ms72_pspace_ne_expspace
    (U : PNP.MS72RegexSquaringExpSpaceTheorem.UniversalSpaceSim)
    (H : PolyAlgIMPInMAHypothesis)
    (hMA_pspace : ∀ L : PNP.SATCertificate.Word → Bool,
      PNP.BFTNonrelativizingMAExpCore.InBM_MA L →
      PNP.MS72RegexSquaringExpSpaceTheorem.InPSpace (fun x => L x = true)) :
    False := by
  obtain ⟨hExp, hNotPS⟩ :=
    PNP.MS72RegexSquaringExpSpaceTheorem.space_hierarchy_pspace_ne_expspace U
  obtain ⟨bL, hbL, hpull⟩ := H.ms72_expspace_pullback U.diagLang hExp
  have hma := hpull H.in_ma
  have hps := hMA_pspace bL hma
  have heq : (fun x => bL x = true) = U.diagLang := funext fun x => propext (hbL x)
  rw [heq] at hps
  exact hNotPS hps

/-- **Path (ii) Contradiction 2 (`BFT` Non-Uniform Circuit Lower Bound):**
Under `PolyAlgIMPInMAHypothesis` and `MA ⊆ P/poly`, `EXPSPACE` collapses into `P/poly`,
contradicting `PNP.BFTHierarchyAndCheckableExpCore.expspace_not_subset_ppoly`. -/
theorem poly_algIMP_contradicts_bft_expspace_not_ppoly
    (H : PolyAlgIMPInMAHypothesis)
    (hMA_ppoly : ∀ L : PNP.SATCertificate.Word → Bool,
      PNP.BFTNonrelativizingMAExpCore.InBM_MA L →
      PNP.BFTNonrelativizingMAExpCore.InPPoly L) :
    False := by
  obtain ⟨L, hExp, hNotPPoly⟩ := PNP.BFTHierarchyAndCheckableExpCore.expspace_not_subset_ppoly
  exact hNotPPoly (hMA_ppoly L (H.ma_expspace_pullback L hExp H.in_ma))

end PNP.MayrMeyerAlgIPSCollapseCore
