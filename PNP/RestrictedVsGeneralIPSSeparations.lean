/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SubsetSumROABPIPSLowerBound
import PNP.IdealProofSystemSimulations
import PNP.RazborovPCPHPLowerBound
import PNP.FPHPROABPIPSUpperBound

/-!
# Strict Separations Between Restricted and General `IPS_LIN` Proof Systems

This module establishes the unconditional three-tier algebraic proof hierarchy over `ℚ`:
1. **Exponential Separations Between General `IPS_LIN` and Restricted `IPS_LIN` (`Sections 1–2`):**
   Constructs polynomial-size straight-line `LinearIPSProof ℚ` refutations for both
   `pairInnerProdAxiom ℚ m` (`O((m + 2)^3)` size) and `subsetSumUnivAxiom ℚ n` (`O((n + 2)^6)` size).
   Combined with the evaluation-dimension exponential lower bounds from `PNP.SubsetSumROABPIPSLowerBound`,
   this yields unconditional strict `p`-dominance (`⊊_p`) of `linearIPSCircuitSystem ℚ` over:
   - `roabpIPSLinCircuitSystem ℚ` (`ROABP-IPS_LIN`),
   - `fixedOrderROABPIPSCircuitSystem ℚ`,
   - `depth3SPSIPSLinCircuitSystem ℚ d` (for every fixed product-degree bound `d`), and
   - `multilinearSPSIPSLinCircuitSystem ℚ` (multilinear `ΣΠΣ-IPS_LIN`).
2. **Polynomial-Size `ROABP-IPS_LIN` Refutations of `FPHP_n^{n+1}` (`NS, PC ⊊_p ROABP-IPS_LIN`, `Section 3`):**
   Uses the explicit `O(n^12)`-size fixed-order (`colMajorOrder`) `ROABP-IPS_LIN` refutations of
   `linFphpAxioms ℚ (n + 1) n` from `PNP.FPHPROABPIPSUpperBound` (with `O(n^3)` axiom circuit size)
   together with the Razborov-style `2^(n / 8)` `NS` size and `PC` monomial-count lower bounds to
   prove `NS_ℚ ⊊_p FixedOrder-ROABP-IPS_LIN_ℚ`, `NS_ℚ ⊊_p ROABP-IPS_LIN_ℚ`,
   `¬ (PC_ℚ ≥_p FixedOrder-ROABP-IPS_LIN_ℚ)`, `¬ (PC_ℚ ≥_p ROABP-IPS_LIN_ℚ)`, and
   `PC_ℚ ⊊_p IPS_LIN_ℚ`, packaged in `fstw_restricted_ips_hierarchy_atlas`.

## Literature Context
Following Forbes, Shpilka, Tzameret, and Wigderson (*CCC 2016* / *Theory of Computing* 17(10), 2021,
`ECCC TR16-098`), this completes the unconditional separation ladder `NS_ℚ, PC_ℚ ⊊_p ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`
and `ΣΠΣ-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`.
-/

namespace PNP.RestrictedVsGeneralIPSSeparations

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.RazborovPCPHPLowerBound
open PNP.ROABPAndEvalDimension
open PNP.FunctionalLowerBoundMethodIPS
open PNP.FPHPROABPIPSUpperBound
open PNP.SubsetSumROABPIPSLowerBound

/-! ## Section 1: Polynomial-Size General `IPS_LIN` Refutations of Subset-Sum Instances -/

section GeneralIPSLinSubsetSum

/-- Helper ring identity for Boolean idempotency of a two-variable product `a * b`. -/
private theorem bool_prod_two_idemp {S : Type} [CommRing S] (a b : S) :
    (a * b) ^ 2 - a * b = b ^ 2 * (a ^ 2 - a) + a * (b ^ 2 - b) := by
  ring

/-- Helper ring identity for Boolean idempotency of a three-variable product `z * a * b`. -/
private theorem bool_prod_three_idemp {S : Type} [CommRing S] (z a b : S) :
    (z * a * b) ^ 2 - z * a * b =
      (a * b) ^ 2 * (z ^ 2 - z) + z * (b ^ 2 * (a ^ 2 - a) + a * (b ^ 2 - b)) := by
  ring

/-- Falling factorial `P(T, r) = ∏_{k < r} (T - k)` in any commutative ring `S`. -/
private def fallingPoly {S : Type} [CommRing S] (T : S) : Nat → S
  | 0 => 1
  | r + 1 => fallingPoly T r * (T - (r : S))

/-- Shifted falling factorial `Q(u, r) = ∏_{1 ≤ k ≤ r} (u - k)` in any commutative ring `S`. -/
private def shiftedFallingPoly {S : Type} [CommRing S] (u : S) : Nat → S
  | 0 => 1
  | r + 1 => shiftedFallingPoly u r * (u - ((r + 1 : Nat) : S))

private theorem fallingPoly_add_one {S : Type} [CommRing S] (T : S) :
    ∀ k : Nat, fallingPoly (T + 1) (k + 1) = (T + 1) * fallingPoly T k
  | 0 => by simp [fallingPoly]
  | k + 1 => by
      have ih := fallingPoly_add_one T k
      rw [fallingPoly, ih, fallingPoly]
      have hcast : ((k + 1 : Nat) : S) = (k : S) + 1 := by push_cast; ring
      rw [hcast]
      ring

private theorem shiftedFallingPoly_one_add {S : Type} [CommRing S] (T : S) :
    ∀ r : Nat, shiftedFallingPoly (1 + T) r = fallingPoly T r
  | 0 => rfl
  | r + 1 => by
      simp only [shiftedFallingPoly, fallingPoly, shiftedFallingPoly_one_add T r]
      have hcast : ((r + 1 : Nat) : S) = (r : S) + 1 := by push_cast; ring
      rw [hcast]
      congr 1
      ring

private theorem shiftedFallingPoly_zero_eq {S : Type} [CommRing S] :
    ∀ r : Nat, shiftedFallingPoly (0 : S) r =
      (if r = 0 then (1 : S) else ((-1 : S) ^ r * (r.factorial : S)))
  | 0 => by simp [shiftedFallingPoly]
  | r + 1 => by
      rw [shiftedFallingPoly, shiftedFallingPoly_zero_eq r]
      cases r with
      | zero =>
          simp [pow_one, Nat.factorial_one]
      | succ r' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, zero_sub]
          rw [pow_succ, Nat.cast_succ]
          ring

private theorem shiftedFallingPoly_diff_step {S : Type} [CommRing S] (u : S) (r : Nat) :
    shiftedFallingPoly (0 : S) (r + 1) - shiftedFallingPoly u (r + 1) =
      (-((r + 1 : Nat) : S)) * (shiftedFallingPoly (0 : S) r - shiftedFallingPoly u r) -
        shiftedFallingPoly u r * u := by
  simp only [shiftedFallingPoly]
  ring

private theorem scale_neg_one_pow_factorial (m : Nat) :
    (((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : Nat) : ℚ)) : ℚ) *
      ((-1 : ℚ) ^ (m + 1) * ratInvPos (m + 1).factorial (Nat.factorial_pos (m + 1))) = 1 := by
  have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  have hinv := ratInvPos_mul_natCast (m + 1).factorial (Nat.factorial_pos (m + 1))
  calc ((-1 : ℚ) ^ (m + 1) * (((m + 1).factorial : Nat) : ℚ)) *
        ((-1 : ℚ) ^ (m + 1) * ratInvPos (m + 1).factorial (Nat.factorial_pos (m + 1)))
      = ((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1)) *
          (ratInvPos (m + 1).factorial (Nat.factorial_pos (m + 1)) *
            (((m + 1).factorial : Nat) : ℚ)) := by ring
    _ = 1 * 1 := by rw [hsq, hinv]
    _ = 1 := mul_one 1

private theorem ipsAxiomSub_base_x {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (axioms : List (AlgCircuit R N)) (ι : R →+* S) (x : Fin N → S) (u : Fin N) :
    (ipsAxiomSub R axioms ⟨u.val, by omega⟩).evalHom ι x = x u := by
  dsimp only [ipsAxiomSub]
  simp only [u.isLt, ↓reduceDIte, AlgCircuit.evalHom_var]

private theorem ipsAxiomSub_y_eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (axioms : List (AlgCircuit R N)) (ι : R →+* S) (x : Fin N → S) (j : Fin axioms.length) :
    (ipsAxiomSub R axioms ⟨N + j.val, by omega⟩).evalHom ι x =
      (axioms[j.val]'j.isLt).evalHom ι x := by
  dsimp only [ipsAxiomSub]
  have hnotN : ¬(N + j.val < N) := by omega
  have hy : N + j.val < N + axioms.length := by have := j.isLt; omega
  simp only [hnotN, ↓reduceDIte, hy]
  have hsub : N + j.val - N = j.val := by omega
  simp only [hsub]

private theorem ipsAxiomSub_z_eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (axioms : List (AlgCircuit R N)) (ι : R →+* S) (x : Fin N → S) (u : Fin N) :
    (ipsAxiomSub R axioms ⟨N + axioms.length + u.val, by omega⟩).evalHom ι x =
      x u ^ 2 - x u := by
  dsimp only [ipsAxiomSub]
  have h1 : ¬(N + axioms.length + u.val < N) := by omega
  have h2 : ¬(N + axioms.length + u.val < N + axioms.length) := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hsub : N + axioms.length + u.val - (N + axioms.length) = u.val := by omega
  simp [hsub]

private theorem seeded_three_le_sep {R : Type} [CommRing R] {n : Nat} {b : AlgBuilder R n}
    (hs : b.Seeded) : 3 ≤ b.gates.length := by
  obtain ⟨w, h⟩ := hs
  have hlen := congrArg List.length h
  rw [List.length_append, (AlgBuilder.init_seeded R n).2] at hlen
  omega

/-- Precondition on a builder holding the `N` base input variables `x_0 .. x_{N-1}` on wires `3 .. 3+N-1`. -/
private def BaseXWires {R : Type} [CommRing R] (N M : Nat) (b : AlgBuilder R (N + M + N)) : Prop :=
  b.Seeded ∧
  3 + N ≤ b.gates.length ∧
  ∀ u : Fin N, PureInX b (3 + u.val) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (a : Fin (N + M + N) → S),
      b.evalWire ι a (3 + u.val) = a ⟨u.val, by omega⟩)

private theorem baseXWires_mono {R : Type} [CommRing R] {N M : Nat}
    {b₁ b₂ : AlgBuilder R (N + M + N)} (hp : b₁.IsPrefix b₂) (hb : BaseXWires N M b₁) :
    BaseXWires N M b₂ := by
  have h3 := hb.2.1
  refine ⟨hb.1.mono hp, le_trans h3 hp.length_le, fun u => ?_⟩
  have := u.isLt
  have hu_lt : 3 + u.val < b₁.gates.length := by omega
  refine ⟨pureInX_mono hp hu_lt (hb.2.2 u).1, fun ι a => ?_⟩
  rw [hp.evalWire_eq hu_lt, (hb.2.2 u).2 ι a]

private theorem initIPSBuilder_baseXWires (R : Type) [CommRing R] (N M : Nat) :
    BaseXWires N M (initIPSBuilder R N M) := by
  have hinit := initIPSBuilder_spec R N M
  refine ⟨hinit.1, by rw [hinit.2.1], fun u => ⟨(hinit.2.2.1 u).1, fun ι a => ?_⟩⟩
  exact hinit.2.2.2 ι a u

/-- Specification that `ws : List (Nat × Nat)` holds `(PureInX s_k, LinearInYZ (s_k^2 - s_k))`
wire pairs in `b` matching item list `items` evaluated via `itemVal`. -/
private def ItemWiresSpec {α : Type} {R : Type} [CommRing R] (N : Nat) (axioms : List (AlgCircuit R N))
    (b : AlgBuilder R (N + axioms.length + N)) (ws : List (Nat × Nat))
    (items : List α) (itemVal : {S : Type} → [CommRing S] → (Fin N → S) → α → S) : Prop :=
  ws.length = items.length ∧
  ∀ (k : Nat) (hk : k < ws.length) (hk' : k < items.length),
    ws[k].1 < b.gates.length ∧
    PureInX b ws[k].1 ∧
    ws[k].2 < b.gates.length ∧
    LinearInYZ b ws[k].2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
      let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      let v := itemVal x (items[k]'hk')
      b.evalWire ι xyz_ax ws[k].1 = v ∧
      b.evalWire ι xyz_ax ws[k].2 = v ^ 2 - v

private theorem itemWiresSpec_mono {α : Type} {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} {b₁ b₂ : AlgBuilder R (N + axioms.length + N)}
    {ws : List (Nat × Nat)} {items : List α}
    {itemVal : {S : Type} → [CommRing S] → (Fin N → S) → α → S}
    (hp : b₁.IsPrefix b₂) (ht : ItemWiresSpec N axioms b₁ ws items itemVal) :
    ItemWiresSpec N axioms b₂ ws items itemVal := by
  refine ⟨ht.1, fun k hlt hlt' => ?_⟩
  obtain ⟨h1, h2, h3, h4, hev⟩ := ht.2 k hlt hlt'
  refine ⟨lt_of_lt_of_le h1 hp.length_le, pureInX_mono hp h1 h2,
    lt_of_lt_of_le h3 hp.length_le, linearInYZ_mono hp h3 h4, fun ι x => ?_⟩
  dsimp only
  rw [hp.evalWire_eq h1, hp.evalWire_eq h3]
  exact hev ι x

/-- Emit `s = x_u * x_v` (`PureInX`) and `d = s^2 - s` (`LinearInYZ`) from base variables `u, v`. -/
private def emitPairTerm {R : Type} [CommRing R] (N M : Nat) (b : AlgBuilder R (N + M + N))
    (u v : Fin N) : AlgBuilder R (N + M + N) × Nat × Nat :=
  let wu := 3 + u.val
  let wv := 3 + v.val
  let r_s := b.emitMul wu wv
  let r_zu := r_s.1.emitVar ⟨N + M + u.val, by omega⟩
  let r_zv := r_zu.1.emitVar ⟨N + M + v.val, by omega⟩
  let r_v2 := r_zv.1.emitMul wv wv
  let r_t1 := r_v2.1.emitMul r_v2.2 r_zu.2
  let r_t2 := r_t1.1.emitMul wu r_zv.2
  let r_d := r_t2.1.emitAdd r_t1.2 r_t2.2
  (r_d.1, r_s.2, r_d.2)

private theorem emitPairTerm_spec {R : Type} [CommRing R] (N : Nat)
    (axioms : List (AlgCircuit R N))
    {b : AlgBuilder R (N + axioms.length + N)} (hb : BaseXWires N axioms.length b)
    (u v : Fin N) :
    let M := axioms.length
    let res := emitPairTerm N M b u v
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 7 ∧
    res.2.1 < res.1.gates.length ∧
    PureInX res.1 res.2.1 ∧
    res.2.2 < res.1.gates.length ∧
    LinearInYZ res.1 res.2.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
      let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      res.1.evalWire ι xyz_ax res.2.1 = x u * x v ∧
      res.1.evalWire ι xyz_ax res.2.2 = (x u * x v) ^ 2 - x u * x v := by
  intro M res
  have h3N := hb.2.1
  have := u.isLt
  have := v.isLt
  let wu := 3 + u.val
  let wv := 3 + v.val
  have hwu_lt : wu < b.gates.length := by dsimp [wu]; omega
  have hwv_lt : wv < b.gates.length := by dsimp [wv]; omega
  have hwu_pure : PureInX b wu := (hb.2.2 u).1
  have hwv_pure : PureInX b wv := (hb.2.2 v).1
  let r_s := b.emitMul wu wv
  let r_zu := r_s.1.emitVar ⟨N + M + u.val, by omega⟩
  let r_zv := r_zu.1.emitVar ⟨N + M + v.val, by omega⟩
  let r_v2 := r_zv.1.emitMul wv wv
  let r_t1 := r_v2.1.emitMul r_v2.2 r_zu.2
  let r_t2 := r_t1.1.emitMul wu r_zv.2
  let r_d := r_t2.1.emitAdd r_t1.2 r_t2.2
  have p_s := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).1
  have p_zu := (r_s.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).1
  have p_zv := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).1
  have p_v2 := (r_zv.1.emitMul_spec wv wv (RingHom.id R) (fun _ => 0)).1
  have p_t1 := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).1
  have p_t2 := (r_t1.1.emitMul_spec wu r_zv.2 (RingHom.id R) (fun _ => 0)).1
  have p_d := (r_t2.1.emitAdd_spec r_t1.2 r_t2.2 (RingHom.id R) (fun _ => 0)).1
  have hp_all : b.IsPrefix r_d.1 :=
    p_s.trans (p_zu.trans (p_zv.trans (p_v2.trans (p_t1.trans (p_t2.trans p_d)))))
  have hs_lt := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).2.2.1
  have hzu_lt := (r_s.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.2.1
  have hzv_lt := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.2.1
  have ht1_lt := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hd_lt := (r_t2.1.emitAdd_spec r_t1.2 r_t2.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hs_pure : PureInX r_s.1 r_s.2 := pureInX_emitMul hwu_pure hwv_pure
  have p_s_d : r_s.1.IsPrefix r_d.1 := p_zu.trans (p_zv.trans (p_v2.trans (p_t1.trans (p_t2.trans p_d))))
  have p_b_zv : b.IsPrefix r_zv.1 := p_s.trans (p_zu.trans p_zv)
  have p_b_t1 : b.IsPrefix r_t1.1 := p_b_zv.trans (p_v2.trans p_t1)
  have hzu_lin : LinearInYZ r_zu.1 r_zu.2 := linearInYZ_emitVarZ r_s.1 u
  have hzv_lin : LinearInYZ r_zv.1 r_zv.2 := linearInYZ_emitVarZ r_zu.1 v
  have hv2_pure : PureInX r_v2.1 r_v2.2 :=
    pureInX_emitMul (pureInX_mono p_b_zv hwv_lt hwv_pure) (pureInX_mono p_b_zv hwv_lt hwv_pure)
  have ht1_lin : LinearInYZ r_t1.1 r_t1.2 :=
    linearInYZ_emitMul_pure_left hv2_pure (linearInYZ_mono (p_zv.trans p_v2) hzu_lt hzu_lin)
  have ht2_lin : LinearInYZ r_t2.1 r_t2.2 :=
    linearInYZ_emitMul_pure_left (pureInX_mono p_b_t1 hwu_lt hwu_pure)
      (linearInYZ_mono (p_v2.trans p_t1) hzv_lt hzv_lin)
  have hd_lin : LinearInYZ r_d.1 r_d.2 :=
    linearInYZ_emitAdd (linearInYZ_mono p_t2 ht1_lt ht1_lin) ht2_lin
  refine ⟨hp_all, ?_, lt_of_lt_of_le hs_lt p_s_d.length_le, pureInX_mono p_s_d hs_lt hs_pure,
    hd_lt, hd_lin, fun ι x => ?_⟩
  · change r_d.1.gates.length = b.gates.length + 7
    have l_s := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).2.1
    have l_zu := (r_s.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.1
    have l_zv := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.1
    have l_v2 := (r_zv.1.emitMul_spec wv wv (RingHom.id R) (fun _ => 0)).2.1
    have l_t1 := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).2.1
    have l_t2 := (r_t1.1.emitMul_spec wu r_zv.2 (RingHom.id R) (fun _ => 0)).2.1
    have l_d := (r_t2.1.emitAdd_spec r_t1.2 r_t2.2 (RingHom.id R) (fun _ => 0)).2.1
    change (r_t2.1.emitAdd r_t1.2 r_t2.2).1.gates.length = _
    rw [l_d, l_t2, l_t1, l_v2, l_zv, l_zu, l_s]
  · intro xyz_ax
    have ev_wu : ∀ b' : AlgBuilder R (N + M + N), b.IsPrefix b' →
        b'.evalWire ι xyz_ax wu = x u := fun b' hp' => by
      rw [hp'.evalWire_eq hwu_lt, (hb.2.2 u).2 ι xyz_ax]
      exact ipsAxiomSub_base_x axioms ι x u
    have ev_wv : ∀ b' : AlgBuilder R (N + M + N), b.IsPrefix b' →
        b'.evalWire ι xyz_ax wv = x v := fun b' hp' => by
      rw [hp'.evalWire_eq hwv_lt, (hb.2.2 v).2 ι xyz_ax]
      exact ipsAxiomSub_base_x axioms ι x v
    have ev_s : r_s.1.evalWire ι xyz_ax r_s.2 = x u * x v := by
      rw [(b.emitMul_spec wu wv ι xyz_ax).2.2.2.1,
        ev_wu b (AlgBuilder.IsPrefix.refl b), ev_wv b (AlgBuilder.IsPrefix.refl b)]
    have ev_zu : r_zu.1.evalWire ι xyz_ax r_zu.2 = x u ^ 2 - x u := by
      rw [(r_s.1.emitVar_spec ⟨N + M + u.val, by omega⟩ ι xyz_ax).2.2.2.1]
      exact ipsAxiomSub_z_eval axioms ι x u
    have ev_zv : r_zv.1.evalWire ι xyz_ax r_zv.2 = x v ^ 2 - x v := by
      rw [(r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ ι xyz_ax).2.2.2.1]
      exact ipsAxiomSub_z_eval axioms ι x v
    have ev_v2 : r_v2.1.evalWire ι xyz_ax r_v2.2 = x v ^ 2 := by
      rw [(r_zv.1.emitMul_spec wv wv ι xyz_ax).2.2.2.1, ev_wv r_zv.1 p_b_zv]; ring
    have ev_t1 : r_t1.1.evalWire ι xyz_ax r_t1.2 = x v ^ 2 * (x u ^ 2 - x u) := by
      rw [(r_v2.1.emitMul_spec r_v2.2 r_zu.2 ι xyz_ax).2.2.2.1, ev_v2,
        (p_zv.trans p_v2).evalWire_eq hzu_lt, ev_zu]
    have ev_t2 : r_t2.1.evalWire ι xyz_ax r_t2.2 = x u * (x v ^ 2 - x v) := by
      rw [(r_t1.1.emitMul_spec wu r_zv.2 ι xyz_ax).2.2.2.1, ev_wu r_t1.1 p_b_t1,
        (p_v2.trans p_t1).evalWire_eq hzv_lt, ev_zv]
    refine ⟨?_, ?_⟩
    · change r_d.1.evalWire ι xyz_ax r_s.2 = _
      rw [p_s_d.evalWire_eq hs_lt, ev_s]
    · change r_d.1.evalWire ι xyz_ax r_d.2 = _
      rw [(r_t2.1.emitAdd_spec r_t1.2 r_t2.2 ι xyz_ax).2.2.2.1, p_t2.evalWire_eq ht1_lt,
        ev_t1, ev_t2]
      exact (bool_prod_two_idemp (x u) (x v)).symm

/-- Emit `s = x_w * x_u * x_v` (`PureInX`) and `d = s^2 - s` (`LinearInYZ`) from base variables. -/
private def emitTripleTerm {R : Type} [CommRing R] (N M : Nat) (b : AlgBuilder R (N + M + N))
    (w u v : Fin N) : AlgBuilder R (N + M + N) × Nat × Nat :=
  let ww := 3 + w.val
  let wu := 3 + u.val
  let wv := 3 + v.val
  let r_uv := b.emitMul wu wv
  let r_s := r_uv.1.emitMul ww r_uv.2
  let r_zw := r_s.1.emitVar ⟨N + M + w.val, by omega⟩
  let r_zu := r_zw.1.emitVar ⟨N + M + u.val, by omega⟩
  let r_zv := r_zu.1.emitVar ⟨N + M + v.val, by omega⟩
  let r_uv2 := r_zv.1.emitMul r_uv.2 r_uv.2
  let r_part1 := r_uv2.1.emitMul r_uv2.2 r_zw.2
  let r_v2 := r_part1.1.emitMul wv wv
  let r_au := r_v2.1.emitMul r_v2.2 r_zu.2
  let r_av := r_au.1.emitMul wu r_zv.2
  let r_pab := r_av.1.emitAdd r_au.2 r_av.2
  let r_part2 := r_pab.1.emitMul ww r_pab.2
  let r_d := r_part2.1.emitAdd r_part1.2 r_part2.2
  (r_d.1, r_s.2, r_d.2)

private theorem emitTripleTerm_spec {R : Type} [CommRing R] (N : Nat)
    (axioms : List (AlgCircuit R N))
    {b : AlgBuilder R (N + axioms.length + N)} (hb : BaseXWires N axioms.length b)
    (w u v : Fin N) :
    let M := axioms.length
    let res := emitTripleTerm N M b w u v
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 13 ∧
    res.2.1 < res.1.gates.length ∧
    PureInX res.1 res.2.1 ∧
    res.2.2 < res.1.gates.length ∧
    LinearInYZ res.1 res.2.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
      let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      res.1.evalWire ι xyz_ax res.2.1 = x w * x u * x v ∧
      res.1.evalWire ι xyz_ax res.2.2 = (x w * x u * x v) ^ 2 - x w * x u * x v := by
  intro M res
  have h3N := hb.2.1
  have := w.isLt
  have := u.isLt
  have := v.isLt
  let ww := 3 + w.val
  let wu := 3 + u.val
  let wv := 3 + v.val
  have hww_lt : ww < b.gates.length := by dsimp [ww]; omega
  have hwu_lt : wu < b.gates.length := by dsimp [wu]; omega
  have hwv_lt : wv < b.gates.length := by dsimp [wv]; omega
  have hww_pure : PureInX b ww := (hb.2.2 w).1
  have hwu_pure : PureInX b wu := (hb.2.2 u).1
  have hwv_pure : PureInX b wv := (hb.2.2 v).1
  let r_uv := b.emitMul wu wv
  let r_s := r_uv.1.emitMul ww r_uv.2
  let r_zw := r_s.1.emitVar ⟨N + M + w.val, by omega⟩
  let r_zu := r_zw.1.emitVar ⟨N + M + u.val, by omega⟩
  let r_zv := r_zu.1.emitVar ⟨N + M + v.val, by omega⟩
  let r_uv2 := r_zv.1.emitMul r_uv.2 r_uv.2
  let r_part1 := r_uv2.1.emitMul r_uv2.2 r_zw.2
  let r_v2 := r_part1.1.emitMul wv wv
  let r_au := r_v2.1.emitMul r_v2.2 r_zu.2
  let r_av := r_au.1.emitMul wu r_zv.2
  let r_pab := r_av.1.emitAdd r_au.2 r_av.2
  let r_part2 := r_pab.1.emitMul ww r_pab.2
  let r_d := r_part2.1.emitAdd r_part1.2 r_part2.2
  have p_uv := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).1
  have p_s := (r_uv.1.emitMul_spec ww r_uv.2 (RingHom.id R) (fun _ => 0)).1
  have p_zw := (r_s.1.emitVar_spec ⟨N + M + w.val, by omega⟩ (RingHom.id R) (fun _ => 0)).1
  have p_zu := (r_zw.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).1
  have p_zv := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).1
  have p_uv2 := (r_zv.1.emitMul_spec r_uv.2 r_uv.2 (RingHom.id R) (fun _ => 0)).1
  have p_p1 := (r_uv2.1.emitMul_spec r_uv2.2 r_zw.2 (RingHom.id R) (fun _ => 0)).1
  have p_v2 := (r_part1.1.emitMul_spec wv wv (RingHom.id R) (fun _ => 0)).1
  have p_au := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).1
  have p_av := (r_au.1.emitMul_spec wu r_zv.2 (RingHom.id R) (fun _ => 0)).1
  have p_pab := (r_av.1.emitAdd_spec r_au.2 r_av.2 (RingHom.id R) (fun _ => 0)).1
  have p_p2 := (r_pab.1.emitMul_spec ww r_pab.2 (RingHom.id R) (fun _ => 0)).1
  have p_d := (r_part2.1.emitAdd_spec r_part1.2 r_part2.2 (RingHom.id R) (fun _ => 0)).1
  have hp_b_s : b.IsPrefix r_s.1 := p_uv.trans p_s
  have hp_b_zv : b.IsPrefix r_zv.1 := hp_b_s.trans (p_zw.trans (p_zu.trans p_zv))
  have hp_b_p1 : b.IsPrefix r_part1.1 := hp_b_zv.trans (p_uv2.trans p_p1)
  have hp_b_au : b.IsPrefix r_au.1 := hp_b_p1.trans (p_v2.trans p_au)
  have hp_b_pab : b.IsPrefix r_pab.1 := hp_b_au.trans (p_av.trans p_pab)
  have hp_all : b.IsPrefix r_d.1 := hp_b_pab.trans (p_p2.trans p_d)
  have huv_lt := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).2.2.1
  have hs_lt := (r_uv.1.emitMul_spec ww r_uv.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hzw_lt := (r_s.1.emitVar_spec ⟨N + M + w.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.2.1
  have hzu_lt := (r_zw.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.2.1
  have hzv_lt := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.2.1
  have hp1_lt := (r_uv2.1.emitMul_spec r_uv2.2 r_zw.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hau_lt := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hd_lt := (r_part2.1.emitAdd_spec r_part1.2 r_part2.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hp_uv_zv : r_uv.1.IsPrefix r_zv.1 := p_s.trans (p_zw.trans (p_zu.trans p_zv))
  have hp_s_d : r_s.1.IsPrefix r_d.1 :=
    p_zw.trans (p_zu.trans (p_zv.trans (p_uv2.trans (p_p1.trans (p_v2.trans
      (p_au.trans (p_av.trans (p_pab.trans (p_p2.trans p_d)))))))))
  have huv_pure : PureInX r_uv.1 r_uv.2 := pureInX_emitMul hwu_pure hwv_pure
  have hs_pure : PureInX r_s.1 r_s.2 :=
    pureInX_emitMul (pureInX_mono p_uv hww_lt hww_pure) huv_pure
  have hzw_lin : LinearInYZ r_zw.1 r_zw.2 := linearInYZ_emitVarZ r_s.1 w
  have hzu_lin : LinearInYZ r_zu.1 r_zu.2 := linearInYZ_emitVarZ r_zw.1 u
  have hzv_lin : LinearInYZ r_zv.1 r_zv.2 := linearInYZ_emitVarZ r_zu.1 v
  have huv2_pure : PureInX r_uv2.1 r_uv2.2 :=
    pureInX_emitMul (pureInX_mono hp_uv_zv huv_lt huv_pure) (pureInX_mono hp_uv_zv huv_lt huv_pure)
  have hp1_lin : LinearInYZ r_part1.1 r_part1.2 :=
    linearInYZ_emitMul_pure_left huv2_pure
      (linearInYZ_mono (p_zu.trans (p_zv.trans p_uv2)) hzw_lt hzw_lin)
  have hv2_pure : PureInX r_v2.1 r_v2.2 :=
    pureInX_emitMul (pureInX_mono hp_b_p1 hwv_lt hwv_pure) (pureInX_mono hp_b_p1 hwv_lt hwv_pure)
  have hau_lin : LinearInYZ r_au.1 r_au.2 :=
    linearInYZ_emitMul_pure_left hv2_pure
      (linearInYZ_mono (p_zv.trans (p_uv2.trans (p_p1.trans p_v2))) hzu_lt hzu_lin)
  have hav_lin : LinearInYZ r_av.1 r_av.2 :=
    linearInYZ_emitMul_pure_left (pureInX_mono hp_b_au hwu_lt hwu_pure)
      (linearInYZ_mono (p_uv2.trans (p_p1.trans (p_v2.trans p_au))) hzv_lt hzv_lin)
  have hpab_lin : LinearInYZ r_pab.1 r_pab.2 :=
    linearInYZ_emitAdd (linearInYZ_mono p_av hau_lt hau_lin) hav_lin
  have hp2_lin : LinearInYZ r_part2.1 r_part2.2 :=
    linearInYZ_emitMul_pure_left (pureInX_mono hp_b_pab hww_lt hww_pure) hpab_lin
  have hd_lin : LinearInYZ r_d.1 r_d.2 :=
    linearInYZ_emitAdd
      (linearInYZ_mono (p_v2.trans (p_au.trans (p_av.trans (p_pab.trans p_p2)))) hp1_lt hp1_lin)
      hp2_lin
  refine ⟨hp_all, ?_, lt_of_lt_of_le hs_lt hp_s_d.length_le, pureInX_mono hp_s_d hs_lt hs_pure,
    hd_lt, hd_lin, fun ι x => ?_⟩
  · change r_d.1.gates.length = b.gates.length + 13
    have l1 := (b.emitMul_spec wu wv (RingHom.id R) (fun _ => 0)).2.1
    have l2 := (r_uv.1.emitMul_spec ww r_uv.2 (RingHom.id R) (fun _ => 0)).2.1
    have l3 := (r_s.1.emitVar_spec ⟨N + M + w.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.1
    have l4 := (r_zw.1.emitVar_spec ⟨N + M + u.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.1
    have l5 := (r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)).2.1
    have l6 := (r_zv.1.emitMul_spec r_uv.2 r_uv.2 (RingHom.id R) (fun _ => 0)).2.1
    have l7 := (r_uv2.1.emitMul_spec r_uv2.2 r_zw.2 (RingHom.id R) (fun _ => 0)).2.1
    have l8 := (r_part1.1.emitMul_spec wv wv (RingHom.id R) (fun _ => 0)).2.1
    have l9 := (r_v2.1.emitMul_spec r_v2.2 r_zu.2 (RingHom.id R) (fun _ => 0)).2.1
    have l10 := (r_au.1.emitMul_spec wu r_zv.2 (RingHom.id R) (fun _ => 0)).2.1
    have l11 := (r_av.1.emitAdd_spec r_au.2 r_av.2 (RingHom.id R) (fun _ => 0)).2.1
    have l12 := (r_pab.1.emitMul_spec ww r_pab.2 (RingHom.id R) (fun _ => 0)).2.1
    have l13 := (r_part2.1.emitAdd_spec r_part1.2 r_part2.2 (RingHom.id R) (fun _ => 0)).2.1
    change (r_part2.1.emitAdd r_part1.2 r_part2.2).1.gates.length = _
    rw [l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  · intro xyz_ax
    have ev_ww : ∀ b' : AlgBuilder R (N + M + N), b.IsPrefix b' →
        b'.evalWire ι xyz_ax ww = x w := fun b' hp' => by
      rw [hp'.evalWire_eq hww_lt, (hb.2.2 w).2 ι xyz_ax]
      exact ipsAxiomSub_base_x axioms ι x w
    have ev_wu : ∀ b' : AlgBuilder R (N + M + N), b.IsPrefix b' →
        b'.evalWire ι xyz_ax wu = x u := fun b' hp' => by
      rw [hp'.evalWire_eq hwu_lt, (hb.2.2 u).2 ι xyz_ax]
      exact ipsAxiomSub_base_x axioms ι x u
    have ev_wv : ∀ b' : AlgBuilder R (N + M + N), b.IsPrefix b' →
        b'.evalWire ι xyz_ax wv = x v := fun b' hp' => by
      rw [hp'.evalWire_eq hwv_lt, (hb.2.2 v).2 ι xyz_ax]
      exact ipsAxiomSub_base_x axioms ι x v
    have ev_uv : r_uv.1.evalWire ι xyz_ax r_uv.2 = x u * x v := by
      rw [(b.emitMul_spec wu wv ι xyz_ax).2.2.2.1,
        ev_wu b (AlgBuilder.IsPrefix.refl b), ev_wv b (AlgBuilder.IsPrefix.refl b)]
    have ev_s : r_s.1.evalWire ι xyz_ax r_s.2 = x w * x u * x v := by
      rw [(r_uv.1.emitMul_spec ww r_uv.2 ι xyz_ax).2.2.2.1, ev_ww r_uv.1 p_uv, ev_uv]; ring
    have ev_zw : r_zw.1.evalWire ι xyz_ax r_zw.2 = x w ^ 2 - x w := by
      rw [(r_s.1.emitVar_spec ⟨N + M + w.val, by omega⟩ ι xyz_ax).2.2.2.1]
      exact ipsAxiomSub_z_eval axioms ι x w
    have ev_zu : r_zu.1.evalWire ι xyz_ax r_zu.2 = x u ^ 2 - x u := by
      rw [(r_zw.1.emitVar_spec ⟨N + M + u.val, by omega⟩ ι xyz_ax).2.2.2.1]
      exact ipsAxiomSub_z_eval axioms ι x u
    have ev_zv : r_zv.1.evalWire ι xyz_ax r_zv.2 = x v ^ 2 - x v := by
      rw [(r_zu.1.emitVar_spec ⟨N + M + v.val, by omega⟩ ι xyz_ax).2.2.2.1]
      exact ipsAxiomSub_z_eval axioms ι x v
    have ev_uv2 : r_uv2.1.evalWire ι xyz_ax r_uv2.2 = (x u * x v) ^ 2 := by
      rw [(r_zv.1.emitMul_spec r_uv.2 r_uv.2 ι xyz_ax).2.2.2.1, hp_uv_zv.evalWire_eq huv_lt, ev_uv]
      ring
    have ev_p1 : r_part1.1.evalWire ι xyz_ax r_part1.2 = (x u * x v) ^ 2 * (x w ^ 2 - x w) := by
      rw [(r_uv2.1.emitMul_spec r_uv2.2 r_zw.2 ι xyz_ax).2.2.2.1, ev_uv2,
        (p_zu.trans (p_zv.trans p_uv2)).evalWire_eq hzw_lt, ev_zw]
    have ev_v2 : r_v2.1.evalWire ι xyz_ax r_v2.2 = x v ^ 2 := by
      rw [(r_part1.1.emitMul_spec wv wv ι xyz_ax).2.2.2.1, ev_wv r_part1.1 hp_b_p1]; ring
    have ev_au : r_au.1.evalWire ι xyz_ax r_au.2 = x v ^ 2 * (x u ^ 2 - x u) := by
      rw [(r_v2.1.emitMul_spec r_v2.2 r_zu.2 ι xyz_ax).2.2.2.1, ev_v2,
        (p_zv.trans (p_uv2.trans (p_p1.trans p_v2))).evalWire_eq hzu_lt, ev_zu]
    have ev_av : r_av.1.evalWire ι xyz_ax r_av.2 = x u * (x v ^ 2 - x v) := by
      rw [(r_au.1.emitMul_spec wu r_zv.2 ι xyz_ax).2.2.2.1, ev_wu r_au.1 hp_b_au,
        (p_uv2.trans (p_p1.trans (p_v2.trans p_au))).evalWire_eq hzv_lt, ev_zv]
    have ev_pab : r_pab.1.evalWire ι xyz_ax r_pab.2 =
        x v ^ 2 * (x u ^ 2 - x u) + x u * (x v ^ 2 - x v) := by
      rw [(r_av.1.emitAdd_spec r_au.2 r_av.2 ι xyz_ax).2.2.2.1, p_av.evalWire_eq hau_lt, ev_au, ev_av]
    have ev_p2 : r_part2.1.evalWire ι xyz_ax r_part2.2 =
        x w * (x v ^ 2 * (x u ^ 2 - x u) + x u * (x v ^ 2 - x v)) := by
      rw [(r_pab.1.emitMul_spec ww r_pab.2 ι xyz_ax).2.2.2.1, ev_ww r_pab.1 hp_b_pab, ev_pab]
    refine ⟨?_, ?_⟩
    · change r_d.1.evalWire ι xyz_ax r_s.2 = _
      rw [hp_s_d.evalWire_eq hs_lt, ev_s]
    · change r_d.1.evalWire ι xyz_ax r_d.2 = _
      rw [(r_part2.1.emitAdd_spec r_part1.2 r_part2.2 ι xyz_ax).2.2.2.1,
        (p_v2.trans (p_au.trans (p_av.trans (p_pab.trans p_p2)))).evalWire_eq hp1_lt, ev_p1, ev_p2]
      exact (bool_prod_three_idemp (x w) (x u) (x v)).symm

/-- Emit a list of two-variable Boolean product wires `(s_k, d_k)` for `pairs`. -/
private def emitPairTermList {R : Type} [CommRing R] (N M : Nat) (b : AlgBuilder R (N + M + N)) :
    List (Fin N × Fin N) → AlgBuilder R (N + M + N) × List (Nat × Nat)
  | [] => (b, [])
  | (u, v) :: ps =>
      let r := emitPairTerm N M b u v
      let rest := emitPairTermList N M r.1 ps
      (rest.1, (r.2.1, r.2.2) :: rest.2)

private theorem emitPairTermList_spec {R : Type} [CommRing R] (N : Nat)
    (axioms : List (AlgCircuit R N)) (ps : List (Fin N × Fin N)) :
    ∀ {b : AlgBuilder R (N + axioms.length + N)},
      BaseXWires N axioms.length b →
      let res := emitPairTermList N axioms.length b ps
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 7 * ps.length ∧
      ItemWiresSpec N axioms res.1 res.2 ps (fun x p => x p.1 * x p.2) := by
  induction ps with
  | nil =>
      intro b _
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitPairTermList], rfl, fun k hk _ => ?_⟩
      simp [emitPairTermList] at hk
  | cons p ps ih =>
      intro b hb
      dsimp only [emitPairTermList]
      have r_spec := emitPairTerm_spec N axioms hb p.1 p.2
      let r := emitPairTerm N axioms.length b p.1 p.2
      have hb_r : BaseXWires N axioms.length r.1 := baseXWires_mono r_spec.1 hb
      have ih_spec := ih hb_r
      let rest := emitPairTermList N axioms.length r.1 ps
      refine ⟨r_spec.1.trans ih_spec.1, ?_, ?_, fun k hlt hlt' => ?_⟩
      · change rest.1.gates.length = b.gates.length + 7 * (ps.length + 1)
        rw [ih_spec.2.1, r_spec.2.1]; ring
      · change ((r.2.1, r.2.2) :: rest.2).length = (p :: ps).length
        simp only [List.length_cons]
        exact congrArg Nat.succ ih_spec.2.2.1
      · cases k with
        | zero =>
            simp only [List.getElem_cons_zero]
            have h1 : r.2.1 < r.1.gates.length := r_spec.2.2.1
            have h2 : PureInX r.1 r.2.1 := r_spec.2.2.2.1
            have h3 : r.2.2 < r.1.gates.length := r_spec.2.2.2.2.1
            have h4 : LinearInYZ r.1 r.2.2 := r_spec.2.2.2.2.2.1
            refine ⟨lt_of_lt_of_le h1 ih_spec.1.length_le, pureInX_mono ih_spec.1 h1 h2,
              lt_of_lt_of_le h3 ih_spec.1.length_le, linearInYZ_mono ih_spec.1 h3 h4,
              fun ι x => ?_⟩
            have hev := r_spec.2.2.2.2.2.2 ι x
            rw [ih_spec.1.evalWire_eq h1, ih_spec.1.evalWire_eq h3]
            exact hev
        | succ k' =>
            simp only [List.getElem_cons_succ]
            exact ih_spec.2.2.2 k' (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hlt')

/-- Emit a list of three-variable Boolean product wires `(s_k, d_k)` for `triples`. -/
private def emitTripleTermList {R : Type} [CommRing R] (N M : Nat) (b : AlgBuilder R (N + M + N)) :
    List (Fin N × Fin N × Fin N) → AlgBuilder R (N + M + N) × List (Nat × Nat)
  | [] => (b, [])
  | (w, u, v) :: ts =>
      let r := emitTripleTerm N M b w u v
      let rest := emitTripleTermList N M r.1 ts
      (rest.1, (r.2.1, r.2.2) :: rest.2)

private theorem emitTripleTermList_spec {R : Type} [CommRing R] (N : Nat)
    (axioms : List (AlgCircuit R N)) (ts : List (Fin N × Fin N × Fin N)) :
    ∀ {b : AlgBuilder R (N + axioms.length + N)},
      BaseXWires N axioms.length b →
      let res := emitTripleTermList N axioms.length b ts
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 13 * ts.length ∧
      ItemWiresSpec N axioms res.1 res.2 ts (fun x t => x t.1 * x t.2.1 * x t.2.2) := by
  induction ts with
  | nil =>
      intro b _
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitTripleTermList], rfl, fun k hk _ => ?_⟩
      simp [emitTripleTermList] at hk
  | cons t ts ih =>
      intro b hb
      dsimp only [emitTripleTermList]
      have r_spec := emitTripleTerm_spec N axioms hb t.1 t.2.1 t.2.2
      let r := emitTripleTerm N axioms.length b t.1 t.2.1 t.2.2
      have hb_r : BaseXWires N axioms.length r.1 := baseXWires_mono r_spec.1 hb
      have ih_spec := ih hb_r
      let rest := emitTripleTermList N axioms.length r.1 ts
      refine ⟨r_spec.1.trans ih_spec.1, ?_, ?_, fun k hlt hlt' => ?_⟩
      · change rest.1.gates.length = b.gates.length + 13 * (ts.length + 1)
        rw [ih_spec.2.1, r_spec.2.1]; ring
      · change ((r.2.1, r.2.2) :: rest.2).length = (t :: ts).length
        simp only [List.length_cons]
        exact congrArg Nat.succ ih_spec.2.2.1
      · cases k with
        | zero =>
            simp only [List.getElem_cons_zero]
            have h1 : r.2.1 < r.1.gates.length := r_spec.2.2.1
            have h2 : PureInX r.1 r.2.1 := r_spec.2.2.2.1
            have h3 : r.2.2 < r.1.gates.length := r_spec.2.2.2.2.1
            have h4 : LinearInYZ r.1 r.2.2 := r_spec.2.2.2.2.2.1
            refine ⟨lt_of_lt_of_le h1 ih_spec.1.length_le, pureInX_mono ih_spec.1 h1 h2,
              lt_of_lt_of_le h3 ih_spec.1.length_le, linearInYZ_mono ih_spec.1 h3 h4,
              fun ι x => ?_⟩
            have hev := r_spec.2.2.2.2.2.2 ι x
            rw [ih_spec.1.evalWire_eq h1, ih_spec.1.evalWire_eq h3]
            exact hev
        | succ k' =>
            simp only [List.getElem_cons_succ]
            exact ih_spec.2.2.2 k' (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hlt')

/-- Emit `wX * (wY - c)` (`4` gates, `PureInX`). -/
private def emitDiffConstMul {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wX wY : Nat) (c : R) :
    AlgBuilder R (N + M + N) × Nat :=
  let rc := b.emitConst c
  let rd := rc.1.emitSub wY rc.2
  rd.1.emitMul wX rd.2

private theorem emitDiffConstMul_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b : AlgBuilder R (N + M + N)} (hs : b.Seeded) {wX wY : Nat} (c : R)
    (hwX_lt : wX < b.gates.length) (hwX_p : PureInX b wX)
    (hwY_lt : wY < b.gates.length) (hwY_p : PureInX b wY) :
    let res := emitDiffConstMul b wX wY c
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 4 ∧
    res.2 < res.1.gates.length ∧
    PureInX res.1 res.2 ∧
    res.1.evalWire ι xyz res.2 = b.evalWire ι xyz wX * (b.evalWire ι xyz wY - ι c) := by
  let rc := b.emitConst c
  let rd := rc.1.emitSub wY rc.2
  let rm := rd.1.emitMul wX rd.2
  have sc := b.emitConst_spec c ι xyz
  have sd := rc.1.emitSub_spec (hs.mono sc.1) (lt_of_lt_of_le hwY_lt sc.1.length_le) rc.2 ι xyz
  have sm := rd.1.emitMul_spec wX rd.2 ι xyz
  have hp_bd : b.IsPrefix rd.1 := sc.1.trans sd.1
  have hc_p : PureInX rc.1 rc.2 := pureInX_emitConst b c
  have hd_p : PureInX rd.1 rd.2 :=
    pureInX_emitSub (hs.mono sc.1) (lt_of_lt_of_le hwY_lt sc.1.length_le)
      (pureInX_mono sc.1 hwY_lt hwY_p) hc_p
  have hm_p : PureInX rm.1 rm.2 := pureInX_emitMul (pureInX_mono hp_bd hwX_lt hwX_p) hd_p
  refine ⟨hp_bd.trans sm.1, ?_, sm.2.2.1, hm_p, ?_⟩
  · change rm.1.gates.length = b.gates.length + 4
    have l1 := sc.2.1
    have l2 := sd.2.1
    have l3 := sm.2.1
    change (rd.1.emitMul wX rd.2).1.gates.length = _
    rw [l3, l2, l1]
  · change rm.1.evalWire ι xyz rm.2 = _
    rw [sm.2.2.2.1, hp_bd.evalWire_eq hwX_lt, sd.2.2.2.1, sc.1.evalWire_eq hwY_lt, sc.2.2.2.1]

/-- Helper step computing `(A', C') = (wA * (T - r), wC * (T + 1 - r))` (`9` gates). -/
private def emitQuotPairStep {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wT wA wC : Nat) (r : R) :
    AlgBuilder R (N + M + N) × Nat × Nat :=
  let s1 := emitDiffConstMul b wA wT r
  let s2 := s1.1.emitAdd wT 1
  let s3 := emitDiffConstMul s2.1 wC s2.2 r
  (s3.1, s1.2, s3.2)

private theorem emitQuotPairStep_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b : AlgBuilder R (N + M + N)} (hs : b.Seeded)
    {wT wA wC : Nat} (r : R)
    (hwT_lt : wT < b.gates.length) (hwT_p : PureInX b wT)
    (hwA_lt : wA < b.gates.length) (hwA_p : PureInX b wA)
    (hwC_lt : wC < b.gates.length) (hwC_p : PureInX b wC) :
    let res := emitQuotPairStep b wT wA wC r
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 9 ∧
    res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
    res.2.2 < res.1.gates.length ∧ PureInX res.1 res.2.2 ∧
    res.1.evalWire ι xyz res.2.1 = b.evalWire ι xyz wA * (b.evalWire ι xyz wT - ι r) ∧
    res.1.evalWire ι xyz res.2.2 = b.evalWire ι xyz wC * (b.evalWire ι xyz wT + 1 - ι r) := by
  dsimp only [emitQuotPairStep]
  have h3 := seeded_three_le_sep hs
  have sp1 := emitDiffConstMul_spec ι xyz hs r hwA_lt hwA_p hwT_lt hwT_p
  let s1 := emitDiffConstMul b wA wT r
  have sp2 := s1.1.emitAdd_spec wT 1 ι xyz
  let s2 := s1.1.emitAdd wT 1
  have p_b_2 : b.IsPrefix s2.1 := sp1.1.trans sp2.1
  have hs2 : s2.1.Seeded := hs.mono p_b_2
  have sp3 := emitDiffConstMul_spec ι xyz hs2 r
    (lt_of_lt_of_le hwC_lt p_b_2.length_le) (pureInX_mono p_b_2 hwC_lt hwC_p)
    sp2.2.2.1 (pureInX_emitAdd (pureInX_mono sp1.1 hwT_lt hwT_p)
      (pureInX_mono sp1.1 (by omega) (pureInX_const012 hs).2.1))
  let s3 := emitDiffConstMul s2.1 wC s2.2 r
  have p_1_3 : s1.1.IsPrefix s3.1 := sp2.1.trans sp3.1
  refine ⟨p_b_2.trans sp3.1, ?_,
    lt_of_lt_of_le sp1.2.2.1 p_1_3.length_le, pureInX_mono p_1_3 sp1.2.2.1 sp1.2.2.2.1,
    sp3.2.2.1, sp3.2.2.2.1, ?_, ?_⟩
  · change (emitDiffConstMul s2.1 wC s2.2 r).1.gates.length = b.gates.length + 9
    have l1 := sp1.2.1; have l2 := sp2.2.1; have l3 := sp3.2.1
    change (emitDiffConstMul s2.1 wC s2.2 r).1.gates.length = b.gates.length + 9
    rw [l3, l2, l1]
  · change s3.1.evalWire ι xyz s1.2 = _
    rw [p_1_3.evalWire_eq sp1.2.2.1, sp1.2.2.2.2]
  · change s3.1.evalWire ι xyz s3.2 = _
    rw [sp3.2.2.2.2, p_b_2.evalWire_eq hwC_lt, sp2.2.2.2.1,
      sp1.1.evalWire_eq hwT_lt, ((hs.mono sp1.1).base_wires ι xyz).2.2.1]

/-- One step advancing `(wA, wC, wQ)` in `emitFallingQuot` (`17` gates). -/
private def emitFallingQuotStep {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wT ws wA wC wQ : Nat) (r : R) :
    AlgBuilder R (N + M + N) × Nat × Nat × Nat :=
  let sp := emitQuotPairStep b wT wA wC r
  let s4 := sp.1.emitSub wC wA
  let s5 := s4.1.emitAdd wT ws
  let s6 := emitDiffConstMul s5.1 wQ s5.2 r
  let s7 := s6.1.emitAdd s4.2 s6.2
  (s7.1, sp.2.1, sp.2.2, s7.2)

private theorem emitFallingQuotStep_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b : AlgBuilder R (N + M + N)} (hs : b.Seeded)
    {wT ws wA wC wQ : Nat} (r : R)
    (hwT_lt : wT < b.gates.length) (hwT_p : PureInX b wT)
    (hws_lt : ws < b.gates.length) (hws_p : PureInX b ws)
    (hwA_lt : wA < b.gates.length) (hwA_p : PureInX b wA)
    (hwC_lt : wC < b.gates.length) (hwC_p : PureInX b wC)
    (hwQ_lt : wQ < b.gates.length) (hwQ_p : PureInX b wQ) :
    let res := emitFallingQuotStep b wT ws wA wC wQ r
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 17 ∧
    res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
    res.2.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.2.1 ∧
    res.2.2.2 < res.1.gates.length ∧ PureInX res.1 res.2.2.2 ∧
    res.1.evalWire ι xyz res.2.1 = b.evalWire ι xyz wA * (b.evalWire ι xyz wT - ι r) ∧
    res.1.evalWire ι xyz res.2.2.1 = b.evalWire ι xyz wC * (b.evalWire ι xyz wT + 1 - ι r) ∧
    res.1.evalWire ι xyz res.2.2.2 =
      (b.evalWire ι xyz wC - b.evalWire ι xyz wA) +
        b.evalWire ι xyz wQ * (b.evalWire ι xyz wT + b.evalWire ι xyz ws - ι r) := by
  dsimp only [emitFallingQuotStep]
  have hsp := emitQuotPairStep_spec ι xyz hs r hwT_lt hwT_p hwA_lt hwA_p hwC_lt hwC_p
  let sp := emitQuotPairStep b wT wA wC r
  have hs_p : sp.1.Seeded := hs.mono hsp.1
  have sp4 := sp.1.emitSub_spec hs_p (lt_of_lt_of_le hwC_lt hsp.1.length_le) wA ι xyz
  let s4 := sp.1.emitSub wC wA
  have p_b_4 : b.IsPrefix s4.1 := hsp.1.trans sp4.1
  have hs4 : s4.1.Seeded := hs_p.mono sp4.1
  have sp5 := s4.1.emitAdd_spec wT ws ι xyz
  let s5 := s4.1.emitAdd wT ws
  have p_b_5 : b.IsPrefix s5.1 := p_b_4.trans sp5.1
  have sp6 := emitDiffConstMul_spec ι xyz (hs4.mono sp5.1) r
    (lt_of_lt_of_le hwQ_lt p_b_5.length_le) (pureInX_mono p_b_5 hwQ_lt hwQ_p)
    sp5.2.2.1 (pureInX_emitAdd (pureInX_mono p_b_4 hwT_lt hwT_p) (pureInX_mono p_b_4 hws_lt hws_p))
  let s6 := emitDiffConstMul s5.1 wQ s5.2 r
  have sp7 := s6.1.emitAdd_spec s4.2 s6.2 ι xyz
  let s7 := s6.1.emitAdd s4.2 s6.2
  have p_sp_7 : sp.1.IsPrefix s7.1 := sp4.1.trans (sp5.1.trans (sp6.1.trans sp7.1))
  have hs4_p : PureInX s4.1 s4.2 :=
    pureInX_emitSub hs_p (lt_of_lt_of_le hwC_lt hsp.1.length_le)
      (pureInX_mono hsp.1 hwC_lt hwC_p) (pureInX_mono hsp.1 hwA_lt hwA_p)
  have hs7_p : PureInX s7.1 s7.2 :=
    pureInX_emitAdd (pureInX_mono (sp5.1.trans sp6.1) sp4.2.2.1 hs4_p) sp6.2.2.2.1
  refine ⟨p_b_5.trans (sp6.1.trans sp7.1), ?_,
    lt_of_lt_of_le hsp.2.2.1 p_sp_7.length_le, pureInX_mono p_sp_7 hsp.2.2.1 hsp.2.2.2.1,
    lt_of_lt_of_le hsp.2.2.2.2.1 p_sp_7.length_le, pureInX_mono p_sp_7 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1,
    sp7.2.2.1, hs7_p, ?_, ?_, ?_⟩
  · change (s6.1.emitAdd s4.2 s6.2).1.gates.length = b.gates.length + 17
    have l0 := hsp.2.1; have l4 := sp4.2.1; have l5 := sp5.2.1; have l6 := sp6.2.1; have l7 := sp7.2.1
    rw [l7, l6, l5, l4, l0]
  · change s7.1.evalWire ι xyz sp.2.1 = _
    rw [p_sp_7.evalWire_eq hsp.2.2.1, hsp.2.2.2.2.2.2.1]
  · change s7.1.evalWire ι xyz sp.2.2 = _
    rw [p_sp_7.evalWire_eq hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2]
  · change s7.1.evalWire ι xyz s7.2 = _
    rw [sp7.2.2.2.1, (sp5.1.trans sp6.1).evalWire_eq sp4.2.2.1, sp4.2.2.2.1,
      hsp.1.evalWire_eq hwC_lt, hsp.1.evalWire_eq hwA_lt, sp6.2.2.2.2, p_b_5.evalWire_eq hwQ_lt,
      sp5.2.2.2.1, p_b_4.evalWire_eq hwT_lt, p_b_4.evalWire_eq hws_lt]

/-- Emit `PureInX` quotient wire `Q_k(T, s)` satisfying
`fallingPoly (T + s) k = (1 - s) * fallingPoly T k + s * fallingPoly (T + 1) k + Q_k * (s^2 - s)`. -/
private def emitFallingQuot {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wT ws : Nat) :
    Nat → AlgBuilder R (N + M + N) × Nat × Nat × Nat
  | 0 => (b, 1, 1, 0)
  | r + 1 =>
      let prev := emitFallingQuot b wT ws r
      emitFallingQuotStep prev.1 wT ws prev.2.1 prev.2.2.1 prev.2.2.2 (r : R)

private theorem emitFallingQuot_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {wT ws : Nat} (T s : S) :
    ∀ (k : Nat) {b : AlgBuilder R (N + M + N)},
      b.Seeded → wT < b.gates.length → ws < b.gates.length →
      PureInX b wT → PureInX b ws →
      b.evalWire ι xyz wT = T → b.evalWire ι xyz ws = s →
      let res := emitFallingQuot b wT ws k
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 17 * k ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.2.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.2.1 ∧
      res.2.2.2 < res.1.gates.length ∧ PureInX res.1 res.2.2.2 ∧
      res.1.evalWire ι xyz res.2.1 = fallingPoly T k ∧
      res.1.evalWire ι xyz res.2.2.1 = fallingPoly (T + 1) k ∧
      fallingPoly (T + s) k =
        (1 - s) * fallingPoly T k + s * fallingPoly (T + 1) k +
          res.1.evalWire ι xyz res.2.2.2 * (s ^ 2 - s) := by
  intro k
  induction k with
  | zero =>
      intro b hs _ _ _ _ _ _
      dsimp only [emitFallingQuot]
      have h3 := seeded_three_le_sep hs
      have hp012 := pureInX_const012 hs
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, by omega, hp012.2.1,
        by omega, hp012.2.1, by omega, hp012.1, ?_, ?_, ?_⟩
      · exact (hs.base_wires ι xyz).2.2.1
      · exact (hs.base_wires ι xyz).2.2.1
      · rw [(hs.base_wires ι xyz).2.1]
        simp only [fallingPoly]
        ring
  | succ r ih =>
      intro b hs hwT_lt hws_lt hwT_p hws_p hwT_ev hws_ev
      have hprev := ih hs hwT_lt hws_lt hwT_p hws_p hwT_ev hws_ev
      obtain ⟨hp0, hlen0, hwA_lt, hwA_p, hwC_lt, hwC_p, hwQ_lt, hwQ_p,
        hwA_ev, hwC_ev, hquot_ev⟩ := hprev
      let prev := emitFallingQuot b wT ws r
      let b1 := prev.1
      have hs1 : b1.Seeded := hs.mono hp0
      have hwT_1 : wT < b1.gates.length := lt_of_lt_of_le hwT_lt hp0.length_le
      have hws_1 : ws < b1.gates.length := lt_of_lt_of_le hws_lt hp0.length_le
      have hwT_p1 : PureInX b1 wT := pureInX_mono hp0 hwT_lt hwT_p
      have hws_p1 : PureInX b1 ws := pureInX_mono hp0 hws_lt hws_p
      have hst := emitFallingQuotStep_spec ι xyz hs1 (r : R)
        hwT_1 hwT_p1 hws_1 hws_p1 hwA_lt hwA_p hwC_lt hwC_p hwQ_lt hwQ_p
      dsimp only [emitFallingQuot]
      refine ⟨hp0.trans hst.1, ?_, hst.2.2.1, hst.2.2.2.1,
        hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · change (emitFallingQuotStep b1 wT ws prev.2.1 prev.2.2.1 prev.2.2.2 (r : R)).1.gates.length ≤
          b.gates.length + 17 * (r + 1)
        have hl : (emitFallingQuotStep b1 wT ws prev.2.1 prev.2.2.1 prev.2.2.2 (r : R)).1.gates.length =
            b1.gates.length + 17 := hst.2.1
        rw [hl]
        have hl0 : b1.gates.length ≤ b.gates.length + 17 * r := hlen0
        omega
      · rw [hst.2.2.2.2.2.2.2.2.1, hwA_ev, hp0.evalWire_eq hwT_lt, hwT_ev, map_natCast]
        rfl
      · rw [hst.2.2.2.2.2.2.2.2.2.1, hwC_ev, hp0.evalWire_eq hwT_lt, hwT_ev, map_natCast]
        rfl
      · rw [hst.2.2.2.2.2.2.2.2.2.2, hwC_ev, hwA_ev, hp0.evalWire_eq hwT_lt, hwT_ev,
          hp0.evalWire_eq hws_lt, hws_ev, map_natCast, fallingPoly, hquot_ev, fallingPoly, fallingPoly]
        ring

/-- Emit linear factor `(wT - (t+1)) + (t+2) * ws` (`5` gates, `PureInX`). -/
private def emitLinStepCoef {R : Type} [CommRing R] {N M : Nat}
    (b1 : AlgBuilder R (N + M + N)) (wT t ws : Nat) :
    AlgBuilder R (N + M + N) × Nat :=
  let r_t1 := b1.emitConst ((t + 1 : Nat) : R)
  let r_Tmt1 := r_t1.1.emitSub wT r_t1.2
  let r_t2 := r_Tmt1.1.emitConst ((t + 2 : Nat) : R)
  let r_t2s := r_t2.1.emitMul r_t2.2 ws
  r_t2s.1.emitAdd r_Tmt1.2 r_t2s.2

private theorem emitLinStepCoef_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b1 : AlgBuilder R (N + M + N)} (hs1 : b1.Seeded) {wT t ws : Nat}
    (hwT : wT < b1.gates.length) (hwT_p : PureInX b1 wT)
    (hws : ws < b1.gates.length) (hws_p : PureInX b1 ws) :
    let res := emitLinStepCoef b1 wT t ws
    b1.IsPrefix res.1 ∧
    res.1.gates.length = b1.gates.length + 6 ∧
    res.2 < res.1.gates.length ∧
    PureInX res.1 res.2 ∧
    res.1.evalWire ι xyz res.2 =
      (b1.evalWire ι xyz wT - ((t + 1 : Nat) : S)) +
        ((t + 2 : Nat) : S) * b1.evalWire ι xyz ws := by
  dsimp only [emitLinStepCoef]
  have s_t1 := b1.emitConst_spec ((t + 1 : Nat) : R) ι xyz
  let r_t1 := b1.emitConst ((t + 1 : Nat) : R)
  have s_Tmt1 := r_t1.1.emitSub_spec (hs1.mono s_t1.1)
    (lt_of_lt_of_le hwT s_t1.1.length_le) r_t1.2 ι xyz
  let r_Tmt1 := r_t1.1.emitSub wT r_t1.2
  have s_t2 := r_Tmt1.1.emitConst_spec ((t + 2 : Nat) : R) ι xyz
  let r_t2 := r_Tmt1.1.emitConst ((t + 2 : Nat) : R)
  have s_t2s := r_t2.1.emitMul_spec r_t2.2 ws ι xyz
  let r_t2s := r_t2.1.emitMul r_t2.2 ws
  have s_coef := r_t2s.1.emitAdd_spec r_Tmt1.2 r_t2s.2 ι xyz
  have p_b1_t2 : b1.IsPrefix r_t2.1 := s_t1.1.trans (s_Tmt1.1.trans s_t2.1)
  have p_b1_t2s : b1.IsPrefix r_t2s.1 := p_b1_t2.trans s_t2s.1
  have hTmt1_p : PureInX r_Tmt1.1 r_Tmt1.2 :=
    pureInX_emitSub (hs1.mono s_t1.1) (lt_of_lt_of_le hwT s_t1.1.length_le)
      (pureInX_mono s_t1.1 hwT hwT_p) (pureInX_emitConst b1 _)
  have ht2s_p : PureInX r_t2s.1 r_t2s.2 :=
    pureInX_emitMul (pureInX_emitConst r_Tmt1.1 _) (pureInX_mono p_b1_t2 hws hws_p)
  have hcoef_p : PureInX (r_t2s.1.emitAdd r_Tmt1.2 r_t2s.2).1 (r_t2s.1.emitAdd r_Tmt1.2 r_t2s.2).2 :=
    pureInX_emitAdd (pureInX_mono (s_t2.1.trans s_t2s.1) s_Tmt1.2.2.1 hTmt1_p) ht2s_p
  refine ⟨p_b1_t2s.trans s_coef.1, ?_, s_coef.2.2.1, hcoef_p, ?_⟩
  · have l1 := s_t1.2.1; have l2 := s_Tmt1.2.1; have l3 := s_t2.2.1
    have l4 := s_t2s.2.1; have l5 := s_coef.2.1
    rw [l5, l4, l3, l2, l1]
  · rw [s_coef.2.2.2.1, (s_t2.1.trans s_t2s.1).evalWire_eq s_Tmt1.2.2.1, s_Tmt1.2.2.2.1,
      s_t1.1.evalWire_eq hwT, s_t1.2.2.2.1, s_t2s.2.2.2.1, s_t2.2.2.2.1,
      p_b1_t2.evalWire_eq hws, map_natCast, map_natCast]

/-- Tail combinator for `emitFallingAddStep` (`10` gates). -/
private def emitFallingAddTail {R : Type} [CommRing R] {N M : Nat}
    (b1 : AlgBuilder R (N + M + N)) (wT wF wQ t ws wd : Nat) :
    AlgBuilder R (N + M + N) × Nat × Nat :=
  let rc := emitLinStepCoef b1 wT t ws
  let r_p1 := rc.1.emitMul rc.2 wF
  let r_p2 := r_p1.1.emitMul wQ wd
  let r_F' := r_p2.1.emitAdd r_p1.2 r_p2.2
  let r_T' := r_F'.1.emitAdd wT ws
  (r_T'.1, r_T'.2, r_F'.2)

private theorem emitFallingAddTail_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b1 : AlgBuilder R (N + M + N)} (hs1 : b1.Seeded)
    {wT wF wQ t ws wd : Nat} (T s : S)
    (hwT_1 : wT < b1.gates.length) (hwT_p1 : PureInX b1 wT) (hwT_ev : b1.evalWire ι xyz wT = T)
    (hwF_1 : wF < b1.gates.length) (hwF_l1 : LinearInYZ b1 wF)
    (hwF_ev : b1.evalWire ι xyz wF = fallingPoly T (t + 1))
    (hwQ_lt : wQ < b1.gates.length) (hwQ_p : PureInX b1 wQ)
    (hws_1 : ws < b1.gates.length) (hws_p1 : PureInX b1 ws) (hws_ev : b1.evalWire ι xyz ws = s)
    (hwd_1 : wd < b1.gates.length) (hwd_l1 : LinearInYZ b1 wd) (hwd_ev : b1.evalWire ι xyz wd = s ^ 2 - s)
    (hquot_eq : fallingPoly (T + s) (t + 2) =
      (1 - s) * fallingPoly T (t + 2) + s * fallingPoly (T + 1) (t + 2) +
        b1.evalWire ι xyz wQ * (s ^ 2 - s)) :
    let res := emitFallingAddTail b1 wT wF wQ t ws wd
    b1.IsPrefix res.1 ∧
    res.1.gates.length = b1.gates.length + 10 ∧
    res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
    res.1.evalWire ι xyz res.2.1 = T + s ∧
    res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
    res.1.evalWire ι xyz res.2.2 = fallingPoly (T + s) (t + 2) := by
  dsimp only [emitFallingAddTail]
  have hrc := emitLinStepCoef_spec ι xyz hs1 (t := t) hwT_1 hwT_p1 hws_1 hws_p1
  let rc := emitLinStepCoef b1 wT t ws
  have s_p1 := rc.1.emitMul_spec rc.2 wF ι xyz
  let r_p1 := rc.1.emitMul rc.2 wF
  have s_p2 := r_p1.1.emitMul_spec wQ wd ι xyz
  let r_p2 := r_p1.1.emitMul wQ wd
  have s_F' := r_p2.1.emitAdd_spec r_p1.2 r_p2.2 ι xyz
  let r_F' := r_p2.1.emitAdd r_p1.2 r_p2.2
  have s_T' := r_F'.1.emitAdd_spec wT ws ι xyz
  let r_T' := r_F'.1.emitAdd wT ws
  have p_b1_p1 : b1.IsPrefix r_p1.1 := hrc.1.trans s_p1.1
  have p_b1_F' : b1.IsPrefix r_F'.1 := p_b1_p1.trans (s_p2.1.trans s_F'.1)
  have hp1_l : LinearInYZ r_p1.1 r_p1.2 :=
    linearInYZ_emitMul_pure_left hrc.2.2.2.1 (linearInYZ_mono hrc.1 hwF_1 hwF_l1)
  have hp2_l : LinearInYZ r_p2.1 r_p2.2 :=
    linearInYZ_emitMul_pure_left (pureInX_mono p_b1_p1 hwQ_lt hwQ_p)
      (linearInYZ_mono p_b1_p1 hwd_1 hwd_l1)
  have hF'_l : LinearInYZ r_F'.1 r_F'.2 :=
    linearInYZ_emitAdd (linearInYZ_mono s_p2.1 s_p1.2.2.1 hp1_l) hp2_l
  have hT'_p : PureInX r_T'.1 r_T'.2 :=
    pureInX_emitAdd (pureInX_mono p_b1_F' hwT_1 hwT_p1) (pureInX_mono p_b1_F' hws_1 hws_p1)
  have ev_p1 : r_p1.1.evalWire ι xyz r_p1.2 =
      ((T - ((t + 1 : Nat) : S)) + ((t + 2 : Nat) : S) * s) * fallingPoly T (t + 1) := by
    rw [s_p1.2.2.2.1, hrc.2.2.2.2, hwT_ev, hws_ev, hrc.1.evalWire_eq hwF_1, hwF_ev]
  have ev_p2 : r_p2.1.evalWire ι xyz r_p2.2 = b1.evalWire ι xyz wQ * (s ^ 2 - s) := by
    rw [s_p2.2.2.2.1, p_b1_p1.evalWire_eq hwQ_lt, p_b1_p1.evalWire_eq hwd_1, hwd_ev]
  have ev_F' : r_F'.1.evalWire ι xyz r_F'.2 = fallingPoly (T + s) (t + 2) := by
    have hf : fallingPoly T (t + 2) = fallingPoly T (t + 1) * (T - ((t + 1 : Nat) : S)) := rfl
    rw [s_F'.2.2.2.1, s_p2.1.evalWire_eq s_p1.2.2.1, ev_p1, ev_p2, hquot_eq,
      hf, fallingPoly_add_one T (t + 1),
      show ((t + 2 : Nat) : S) = (t : S) + 2 from by push_cast; ring,
      show ((t + 1 : Nat) : S) = (t : S) + 1 from by push_cast; ring]
    ring
  have ev_T' : r_T'.1.evalWire ι xyz r_T'.2 = T + s := by
    rw [s_T'.2.2.2.1, p_b1_F'.evalWire_eq hwT_1, hwT_ev, p_b1_F'.evalWire_eq hws_1, hws_ev]
  refine ⟨p_b1_F'.trans s_T'.1, ?_, s_T'.2.2.1, hT'_p, ev_T',
    lt_of_lt_of_le s_F'.2.2.1 s_T'.1.length_le, linearInYZ_mono s_T'.1 s_F'.2.2.1 hF'_l, ?_⟩
  · change (r_F'.1.emitAdd wT ws).1.gates.length = b1.gates.length + 10
    have l0 := hrc.2.1; have l6 := s_p1.2.1; have l7 := s_p2.2.1
    have l8 := s_F'.2.1; have l9 := s_T'.2.1
    rw [l9, l8, l7, l6, l0]
  · change (r_F'.1.emitAdd wT ws).1.evalWire ι xyz r_F'.2 = _
    rw [s_T'.1.evalWire_eq s_F'.2.2.1, ev_F']

/-- One term addition step advancing `(T, fallingPoly T (t + 1))` to `(T + s, fallingPoly (T + s) (t + 2))`. -/
private def emitFallingAddStep {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wT wF t ws wd : Nat) :
    AlgBuilder R (N + M + N) × Nat × Nat :=
  let rq := emitFallingQuot b wT ws (t + 2)
  emitFallingAddTail rq.1 wT wF rq.2.2.2 t ws wd

private theorem emitFallingAddStep_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (ι : R →+* S) (xyz : Fin (N + M + N) → S)
    {b : AlgBuilder R (N + M + N)} (hs : b.Seeded)
    {wT wF t ws wd : Nat} (T s : S)
    (hwT_lt : wT < b.gates.length) (hwT_p : PureInX b wT) (hwT_ev : b.evalWire ι xyz wT = T)
    (hwF_lt : wF < b.gates.length) (hwF_l : LinearInYZ b wF)
    (hwF_ev : b.evalWire ι xyz wF = fallingPoly T (t + 1))
    (hws_lt : ws < b.gates.length) (hws_p : PureInX b ws) (hws_ev : b.evalWire ι xyz ws = s)
    (hwd_lt : wd < b.gates.length) (hwd_l : LinearInYZ b wd)
    (hwd_ev : b.evalWire ι xyz wd = s ^ 2 - s) :
    let res := emitFallingAddStep b wT wF t ws wd
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 17 * (t + 2) + 10 ∧
    res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
    res.1.evalWire ι xyz res.2.1 = T + s ∧
    res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
    res.1.evalWire ι xyz res.2.2 = fallingPoly (T + s) (t + 2) := by
  dsimp only [emitFallingAddStep]
  have hq := emitFallingQuot_spec ι xyz T s (t + 2) hs hwT_lt hws_lt hwT_p hws_p hwT_ev hws_ev
  obtain ⟨hp0, hlen0, _, _, _, _, hwQ_lt, hwQ_p, _, _, hquot_eq⟩ := hq
  let rq := emitFallingQuot b wT ws (t + 2)
  have ht := emitFallingAddTail_spec ι xyz (hs.mono hp0) T s
    (lt_of_lt_of_le hwT_lt hp0.length_le) (pureInX_mono hp0 hwT_lt hwT_p)
    ((hp0.evalWire_eq hwT_lt ι xyz).trans hwT_ev)
    (lt_of_lt_of_le hwF_lt hp0.length_le) (linearInYZ_mono hp0 hwF_lt hwF_l)
    ((hp0.evalWire_eq hwF_lt ι xyz).trans hwF_ev)
    hwQ_lt hwQ_p
    (lt_of_lt_of_le hws_lt hp0.length_le) (pureInX_mono hp0 hws_lt hws_p)
    ((hp0.evalWire_eq hws_lt ι xyz).trans hws_ev)
    (lt_of_lt_of_le hwd_lt hp0.length_le) (linearInYZ_mono hp0 hwd_lt hwd_l)
    ((hp0.evalWire_eq hwd_lt ι xyz).trans hwd_ev)
    hquot_eq
  refine ⟨hp0.trans ht.1, ?_, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2⟩
  have hlt1 : (emitFallingAddTail rq.1 wT wF rq.2.2.2 t ws wd).1.gates.length =
      rq.1.gates.length + 10 := ht.2.1
  change (emitFallingAddTail rq.1 wT wF rq.2.2.2 t ws wd).1.gates.length ≤ _
  rw [hlt1]
  exact Nat.add_le_add_right hlen0 10

/-- Fold `emitFallingAddStep` over all `(ws, wd)` pairs matched to `items`. -/
private def emitFallingTermsAux {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wT wF t : Nat) :
    List (Nat × Nat) → AlgBuilder R (N + M + N) × Nat × Nat
  | [] => (b, wT, wF)
  | (ws, wd) :: rest =>
      let step := emitFallingAddStep b wT wF t ws wd
      emitFallingTermsAux step.1 step.2.1 step.2.2 (t + 1) rest

private theorem emitFallingTermsAux_spec {α : Type} {R : Type} [CommRing R] {N : Nat}
    (axioms : List (AlgCircuit R N))
    (itemVal : {S : Type} → [CommRing S] → (Fin N → S) → α → S) :
    ∀ (ws : List (Nat × Nat)) (items : List α)
      {b : AlgBuilder R (N + axioms.length + N)} {wT wF t : Nat},
      b.Seeded →
      ItemWiresSpec N axioms b ws items itemVal →
      wT < b.gates.length → PureInX b wT →
      wF < b.gates.length → LinearInYZ b wF →
      (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
        b.evalWire ι xyz_ax wF = fallingPoly (b.evalWire ι xyz_ax wT) (t + 1)) →
      let res := emitFallingTermsAux b wT wF t ws
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ws.length * (17 * (t + ws.length + 1) + 10) ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
        let T_prev := b.evalWire ι xyz_ax wT
        let T_add := (items.map (itemVal x)).sum
        res.1.evalWire ι xyz_ax res.2.1 = T_prev + T_add ∧
        res.1.evalWire ι xyz_ax res.2.2 = fallingPoly (T_prev + T_add) (t + ws.length + 1) := by
  intro ws
  induction ws with
  | nil =>
      intro items b wT wF t hs ht hwT_lt hwT_p hwF_lt hwF_l hinv
      have hempty : items = [] := by
        have := ht.1
        cases items <;> simp_all
      subst hempty
      dsimp only [emitFallingTermsAux, List.length_nil, List.map_nil, List.sum_nil,
        Nat.add_zero, Nat.zero_mul]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, hwT_lt, hwT_p, hwF_lt, hwF_l,
        fun ι x => ⟨by simp, by simpa using hinv ι x⟩⟩
  | cons p rest ih =>
      intro items b wT wF t hs ht hwT_lt hwT_p hwF_lt hwF_l hinv
      cases items with
      | nil =>
          exfalso
          have := ht.1
          simp at this
      | cons it items' =>
          have h0 := ht.2 0 (by simp) (by simp)
          obtain ⟨hp_ws_lt, hp_ws_p, hp_wd_lt, hp_wd_l, hp_ev⟩ := h0
          dsimp only [emitFallingTermsAux]
          have hstep_gen : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
              let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
              let step := emitFallingAddStep b wT wF t p.1 p.2
              b.IsPrefix step.1 ∧
              step.1.gates.length ≤ b.gates.length + 17 * (t + 2) + 10 ∧
              step.2.1 < step.1.gates.length ∧ PureInX step.1 step.2.1 ∧
              step.1.evalWire ι xyz_ax step.2.1 = b.evalWire ι xyz_ax wT + itemVal x it ∧
              step.2.2 < step.1.gates.length ∧ LinearInYZ step.1 step.2.2 ∧
              step.1.evalWire ι xyz_ax step.2.2 =
                fallingPoly (b.evalWire ι xyz_ax wT + itemVal x it) (t + 2) := by
            intro S _ ι x xyz_ax
            exact emitFallingAddStep_spec ι xyz_ax hs (b.evalWire ι xyz_ax wT) (itemVal x it)
              hwT_lt hwT_p rfl hwF_lt hwF_l (hinv ι x)
              hp_ws_lt hp_ws_p (hp_ev ι x).1 hp_wd_lt hp_wd_l (hp_ev ι x).2
          have h0g := hstep_gen (RingHom.id R) (fun _ => 0)
          let step := emitFallingAddStep b wT wF t p.1 p.2
          have hs_step : step.1.Seeded := hs.mono h0g.1
          have ht_tail_b : ItemWiresSpec N axioms b rest items' itemVal := by
            refine ⟨by have := ht.1; simp_all, fun k hk hk' => ?_⟩
            rcases ht.2 (k + 1) (by simp only [List.length_cons]; omega)
              (by simp only [List.length_cons]; omega) with ⟨h1, h2, h3, h4, hev⟩
            exact ⟨h1, h2, h3, h4, fun ι x => hev ι x⟩
          have ht_tail : ItemWiresSpec N axioms step.1 rest items' itemVal :=
            itemWiresSpec_mono h0g.1 ht_tail_b
          have ih_spec := ih items' hs_step ht_tail h0g.2.2.1 h0g.2.2.2.1 h0g.2.2.2.2.2.1
            h0g.2.2.2.2.2.2.1 (fun ι x => by
              have hsg := hstep_gen ι x
              exact hsg.2.2.2.2.2.2.2.trans (by rw [hsg.2.2.2.2.1]))
          refine ⟨h0g.1.trans ih_spec.1, ?_, ih_spec.2.2.1, ih_spec.2.2.2.1,
            ih_spec.2.2.2.2.1, ih_spec.2.2.2.2.2.1, fun ι x => ?_⟩
          · have l_step := h0g.2.1
            have l_ih := ih_spec.2.1
            have hmul_le : 17 * (t + 2) + 10 + rest.length * (17 * (t + 1 + rest.length + 1) + 10) ≤
                (rest.length + 1) * (17 * (t + (rest.length + 1) + 1) + 10) := by
              have h1 : 17 * (t + 2) + 10 ≤ 17 * (t + (rest.length + 1) + 1) + 10 := by omega
              have h2 : t + 1 + rest.length + 1 = t + (rest.length + 1) + 1 := by omega
              rw [h2]
              have hsm := Nat.succ_mul rest.length (17 * (t + (rest.length + 1) + 1) + 10)
              rw [hsm, Nat.add_comm (rest.length * _)]
              exact Nat.add_le_add_right h1 _
            change (emitFallingTermsAux step.1 step.2.1 step.2.2 (t + 1) rest).1.gates.length ≤
              b.gates.length + (p :: rest).length * (17 * (t + (p :: rest).length + 1) + 10)
            simp only [List.length_cons]
            calc (emitFallingTermsAux step.1 step.2.1 step.2.2 (t + 1) rest).1.gates.length
                ≤ step.1.gates.length + rest.length * (17 * (t + 1 + rest.length + 1) + 10) := l_ih
              _ ≤ (b.gates.length + 17 * (t + 2) + 10) +
                    rest.length * (17 * (t + 1 + rest.length + 1) + 10) :=
                  Nat.add_le_add_right l_step _
              _ = b.gates.length + (17 * (t + 2) + 10 +
                    rest.length * (17 * (t + 1 + rest.length + 1) + 10)) := by ring
              _ ≤ b.gates.length + (rest.length + 1) * (17 * (t + (rest.length + 1) + 1) + 10) :=
                  Nat.add_le_add_left hmul_le _
          · have hsg := hstep_gen ι x
            obtain ⟨he1, he2⟩ := ih_spec.2.2.2.2.2.2 ι x
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            rw [he1, he2, hsg.2.2.2.2.1]
            refine ⟨by ring, ?_⟩
            congr 1
            · ring
            · omega

/-- Emit shifted falling-factorial telescope `(wQ_r, wD_r)` where `wD_r` is `LinearInYZ`
evaluating to `shiftedFallingPoly 0 r - shiftedFallingPoly (1 + T) r` using axiom `0` (`y_0 = 1 + T`). -/
private def emitZeroDiffTelescope {R : Type} [CommRing R] {N M : Nat}
    (b : AlgBuilder R (N + M + N)) (wy wT : Nat) :
    Nat → AlgBuilder R (N + M + N) × Nat × Nat
  | 0 => (b, 1, 0)
  | r + 1 =>
      let prev := emitZeroDiffTelescope b wy wT r
      let b1 := prev.1
      let wQ := prev.2.1
      let wD := prev.2.2
      let r_neg := b1.emitConst (-((r + 1 : Nat) : R))
      let r_t1 := r_neg.1.emitMul r_neg.2 wD
      let r_t2 := r_t1.1.emitMul wQ wy
      let r_D' := r_t2.1.emitSub r_t1.2 r_t2.2
      let r_r := r_D'.1.emitConst (r : R)
      let r_Tmr := r_r.1.emitSub wT r_r.2
      let r_Q' := r_Tmr.1.emitMul wQ r_Tmr.2
      (r_Q'.1, r_Q'.2, r_D'.2)

private theorem emitZeroDiffTelescope_spec {R : Type} [CommRing R] {N : Nat}
    (axioms : List (AlgCircuit R N))
    {b : AlgBuilder R (N + axioms.length + N)} (hs : b.Seeded)
    {wy wT : Nat}
    (hwy_lt : wy < b.gates.length) (hwy_l : LinearInYZ b wy)
    (hwT_lt : wT < b.gates.length) (hwT_p : PureInX b wT)
    (hwy_ax : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
      let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      b.evalWire ι xyz_ax wy = 1 + b.evalWire ι xyz_ax wT) :
    ∀ k : Nat,
      let res := emitZeroDiffTelescope b wy wT k
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 9 * k ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        let xyz_ax := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
        let T := b.evalWire ι xyz_ax wT
        res.1.evalWire ι xyz_ax res.2.1 = shiftedFallingPoly (1 + T) k ∧
        res.1.evalWire ι xyz_ax res.2.2 =
          shiftedFallingPoly (0 : S) k - shiftedFallingPoly (1 + T) k
  | 0 => by
      dsimp only [emitZeroDiffTelescope]
      have h3 := seeded_three_le_sep hs
      have hp := pureInX_const012 hs
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, by omega, hp.2.1,
        by omega, linearInYZ_zero hs, fun ι x => ?_⟩
      rw [(hs.base_wires ι _).2.2.1, (hs.base_wires ι _).2.1]
      simp [shiftedFallingPoly]
  | r + 1 => by
      have hprev := emitZeroDiffTelescope_spec axioms hs hwy_lt hwy_l hwT_lt hwT_p hwy_ax r
      obtain ⟨hp0, hlen0, hwQ_lt, hwQ_p, hwD_lt, hwD_l, hev0⟩ := hprev
      let prev := emitZeroDiffTelescope b wy wT r
      let b1 := prev.1
      let wQ := prev.2.1
      let wD := prev.2.2
      have hs1 : b1.Seeded := hs.mono hp0
      have hwy_1 : wy < b1.gates.length := lt_of_lt_of_le hwy_lt hp0.length_le
      have hwT_1 : wT < b1.gates.length := lt_of_lt_of_le hwT_lt hp0.length_le
      have hwy_l1 : LinearInYZ b1 wy := linearInYZ_mono hp0 hwy_lt hwy_l
      have hwT_p1 : PureInX b1 wT := pureInX_mono hp0 hwT_lt hwT_p
      let r_neg := b1.emitConst (-((r + 1 : Nat) : R))
      let r_t1 := r_neg.1.emitMul r_neg.2 wD
      let r_t2 := r_t1.1.emitMul wQ wy
      let r_D' := r_t2.1.emitSub r_t1.2 r_t2.2
      let r_r := r_D'.1.emitConst (r : R)
      let r_Tmr := r_r.1.emitSub wT r_r.2
      let r_Q' := r_Tmr.1.emitMul wQ r_Tmr.2
      have p_neg := (b1.emitConst_spec (-((r + 1 : Nat) : R)) (RingHom.id R) (fun _ => 0)).1
      have p_t1 := (r_neg.1.emitMul_spec r_neg.2 wD (RingHom.id R) (fun _ => 0)).1
      have p_t2 := (r_t1.1.emitMul_spec wQ wy (RingHom.id R) (fun _ => 0)).1
      have p_D' := (r_t2.1.emitSub_spec (hs1.mono (p_neg.trans (p_t1.trans p_t2)))
        (lt_of_lt_of_le (r_neg.1.emitMul_spec r_neg.2 wD (RingHom.id R) (fun _ => 0)).2.2.1 p_t2.length_le)
        r_t2.2 (RingHom.id R) (fun _ => 0)).1
      have p_r := (r_D'.1.emitConst_spec (r : R) (RingHom.id R) (fun _ => 0)).1
      have p_Tmr := (r_r.1.emitSub_spec (hs1.mono (p_neg.trans (p_t1.trans (p_t2.trans (p_D'.trans p_r)))))
        (lt_of_lt_of_le hwT_1 (p_neg.trans (p_t1.trans (p_t2.trans (p_D'.trans p_r)))).length_le)
        r_r.2 (RingHom.id R) (fun _ => 0)).1
      have p_Q' := (r_Tmr.1.emitMul_spec wQ r_Tmr.2 (RingHom.id R) (fun _ => 0)).1
      have p_b1_t1 : b1.IsPrefix r_t1.1 := p_neg.trans p_t1
      have p_b1_t2 : b1.IsPrefix r_t2.1 := p_b1_t1.trans p_t2
      have p_b1_D' : b1.IsPrefix r_D'.1 := p_b1_t2.trans p_D'
      have p_b1_r : b1.IsPrefix r_r.1 := p_b1_D'.trans p_r
      have p_b1_Tmr : b1.IsPrefix r_Tmr.1 := p_b1_r.trans p_Tmr
      have p_b1_Q' : b1.IsPrefix r_Q'.1 := p_b1_Tmr.trans p_Q'
      have p_D'_Q' : r_D'.1.IsPrefix r_Q'.1 := p_r.trans (p_Tmr.trans p_Q')
      have ht1_lt := (r_neg.1.emitMul_spec r_neg.2 wD (RingHom.id R) (fun _ => 0)).2.2.1
      have hD'_lt := (r_t2.1.emitSub_spec (hs1.mono p_b1_t2)
        (lt_of_lt_of_le ht1_lt p_t2.length_le) r_t2.2 (RingHom.id R) (fun _ => 0)).2.2.1
      have hQ'_lt := (r_Tmr.1.emitMul_spec wQ r_Tmr.2 (RingHom.id R) (fun _ => 0)).2.2.1
      have ht1_l : LinearInYZ r_t1.1 r_t1.2 :=
        linearInYZ_emitMul_pure_left (pureInX_emitConst b1 _) (linearInYZ_mono p_neg hwD_lt hwD_l)
      have ht2_l : LinearInYZ r_t2.1 r_t2.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono p_b1_t1 hwQ_lt hwQ_p)
          (linearInYZ_mono p_b1_t1 hwy_1 hwy_l1)
      have hD'_l : LinearInYZ r_D'.1 r_D'.2 :=
        linearInYZ_emitSub (hs1.mono p_b1_t2) (lt_of_lt_of_le ht1_lt p_t2.length_le)
          (linearInYZ_mono p_t2 ht1_lt ht1_l) ht2_l
      have hTmr_p : PureInX r_Tmr.1 r_Tmr.2 :=
        pureInX_emitSub (hs1.mono p_b1_r) (lt_of_lt_of_le hwT_1 p_b1_r.length_le)
          (pureInX_mono p_b1_r hwT_1 hwT_p1) (pureInX_emitConst r_D'.1 (r : R))
      have hQ'_p : PureInX r_Q'.1 r_Q'.2 :=
        pureInX_emitMul (pureInX_mono p_b1_Tmr hwQ_lt hwQ_p) hTmr_p
      refine ⟨hp0.trans p_b1_Q', ?_, hQ'_lt, hQ'_p, lt_of_lt_of_le hD'_lt p_D'_Q'.length_le,
        linearInYZ_mono p_D'_Q' hD'_lt hD'_l, fun {S} _ ι x => ?_⟩
      · have l1 := (b1.emitConst_spec (-((r + 1 : Nat) : R)) (RingHom.id R) (fun _ => 0)).2.1
        have l2 := (r_neg.1.emitMul_spec r_neg.2 wD (RingHom.id R) (fun _ => 0)).2.1
        have l3 := (r_t1.1.emitMul_spec wQ wy (RingHom.id R) (fun _ => 0)).2.1
        have l4 := (r_t2.1.emitSub_spec (hs1.mono p_b1_t2)
          (lt_of_lt_of_le ht1_lt p_t2.length_le) r_t2.2 (RingHom.id R) (fun _ => 0)).2.1
        have l5 := (r_D'.1.emitConst_spec (r : R) (RingHom.id R) (fun _ => 0)).2.1
        have l6 := (r_r.1.emitSub_spec (hs1.mono p_b1_r)
          (lt_of_lt_of_le hwT_1 p_b1_r.length_le) r_r.2 (RingHom.id R) (fun _ => 0)).2.1
        have l7 := (r_Tmr.1.emitMul_spec wQ r_Tmr.2 (RingHom.id R) (fun _ => 0)).2.1
        change (r_Tmr.1.emitMul wQ r_Tmr.2).1.gates.length = b.gates.length + 9 * (r + 1)
        rw [l7, l6, l5, l4, l3, l2, l1]
        have hl0 : b1.gates.length = b.gates.length + 9 * r := hlen0
        omega
      · intro xyz_ax T
        obtain ⟨hq_ev, hd_ev⟩ := hev0 ι x
        have ev_t1 : r_t1.1.evalWire ι xyz_ax r_t1.2 =
            (-((r + 1 : Nat) : S)) * (shiftedFallingPoly (0 : S) r - shiftedFallingPoly (1 + T) r) := by
          rw [(r_neg.1.emitMul_spec r_neg.2 wD ι xyz_ax).2.2.2.1,
            (b1.emitConst_spec (-((r + 1 : Nat) : R)) ι xyz_ax).2.2.2.1, map_neg, map_natCast,
            p_neg.evalWire_eq hwD_lt, hd_ev]
        have ev_t2 : r_t2.1.evalWire ι xyz_ax r_t2.2 =
            shiftedFallingPoly (1 + T) r * (1 + T) := by
          rw [(r_t1.1.emitMul_spec wQ wy ι xyz_ax).2.2.2.1, p_b1_t1.evalWire_eq hwQ_lt, hq_ev,
            p_b1_t1.evalWire_eq hwy_1, hp0.evalWire_eq hwy_lt, hwy_ax ι x]
        have ev_D' : r_D'.1.evalWire ι xyz_ax r_D'.2 =
            shiftedFallingPoly (0 : S) (r + 1) - shiftedFallingPoly (1 + T) (r + 1) := by
          rw [(r_t2.1.emitSub_spec (hs1.mono p_b1_t2)
              (lt_of_lt_of_le ht1_lt p_t2.length_le) r_t2.2 ι xyz_ax).2.2.2.1,
            p_t2.evalWire_eq ht1_lt, ev_t1, ev_t2]
          exact (shiftedFallingPoly_diff_step (1 + T) r).symm
        have ev_Tmr : r_Tmr.1.evalWire ι xyz_ax r_Tmr.2 = T - (r : S) := by
          rw [(r_r.1.emitSub_spec (hs1.mono p_b1_r) (lt_of_lt_of_le hwT_1 p_b1_r.length_le)
              r_r.2 ι xyz_ax).2.2.2.1,
            p_b1_r.evalWire_eq hwT_1, hp0.evalWire_eq hwT_lt,
            (r_D'.1.emitConst_spec (r : R) ι xyz_ax).2.2.2.1, map_natCast]
        have ev_Q' : r_Q'.1.evalWire ι xyz_ax r_Q'.2 = shiftedFallingPoly (1 + T) (r + 1) := by
          rw [(r_Tmr.1.emitMul_spec wQ r_Tmr.2 ι xyz_ax).2.2.2.1,
            p_b1_Tmr.evalWire_eq hwQ_lt, hq_ev, ev_Tmr, shiftedFallingPoly_one_add,
            shiftedFallingPoly_one_add, fallingPoly]
        refine ⟨ev_Q', ?_⟩
        change r_Q'.1.evalWire ι xyz_ax r_D'.2 = _
        rw [p_D'_Q'.evalWire_eq hD'_lt, ev_D']

/-- Core generic assembly: given `items`, a builder `b₁` emitting `(ws, ds)` matching `items`,
and axiom `0` equal to `1 + ∑_{a ∈ items} itemVal x a`, produce an explicit `LinearIPSProof ℚ [ax]`. -/
private def buildSumLinearIPS {α : Type} {N : Nat} (ax : AlgCircuit ℚ N) (items : List α)
    (itemVal : {S : Type} → [CommRing S] → (Fin N → S) → α → S)
    (b₁ : AlgBuilder ℚ (N + [ax].length + N)) (ws : List (Nat × Nat))
    (hs₁ : b₁.Seeded) (ht₁ : ItemWiresSpec N [ax] b₁ ws items itemVal)
    (hax : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S),
      ax.evalHom ι x = 1 + (items.map (itemVal x)).sum) :
    { π : LinearIPSProof ℚ [ax] //
      π.size ≤ (1 + N) * (b₁.gates.length + ws.length * (17 * (ws.length + 1) + 10) +
        9 * (ws.length + 1) + 3 * N + 9) + 1 } :=
  let r_fall := emitFallingTermsAux b₁ 0 0 0 ws
  let b₂ := r_fall.1
  let wT := r_fall.2.1
  let wW := r_fall.2.2
  let r_wy := b₂.emitVar ⟨N + 0, by simp⟩
  let r_tel := emitZeroDiffTelescope r_wy.1 r_wy.2 wT (ws.length + 1)
  let r_sum := r_tel.1.emitAdd r_tel.2.2 wW
  let c : ℚ := (-1 : ℚ) ^ (ws.length + 1) *
    ratInvPos (ws.length + 1).factorial (Nat.factorial_pos (ws.length + 1))
  let r_c := r_sum.1.emitConst c
  let r_one := r_c.1.emitMul r_c.2 r_sum.2
  have h3_1 : 3 ≤ b₁.gates.length := seeded_three_le_sep hs₁
  have hp0 : PureInX b₁ 0 ∧ PureInX b₁ 1 ∧ PureInX b₁ 2 := pureInX_const012 hs₁
  have hfall := emitFallingTermsAux_spec [ax] itemVal ws items hs₁ ht₁
    (by omega) hp0.1 (by omega) (linearInYZ_zero hs₁)
    (fun {S} _ ι x => by
      dsimp only
      rw [(hs₁.base_wires ι _).2.1]
      simp [fallingPoly])
  have hp_b1_b2 : b₁.IsPrefix b₂ := hfall.1
  have hs₂ : b₂.Seeded := hs₁.mono hp_b1_b2
  have s_wy := b₂.emitVar_spec ⟨N + 0, by simp⟩ (RingHom.id ℚ) (fun _ => 0)
  have hwy_lin : LinearInYZ r_wy.1 r_wy.2 := linearInYZ_emitVarY b₂ ⟨0, by simp⟩
  have hwT_wy_lt : wT < r_wy.1.gates.length := lt_of_lt_of_le hfall.2.2.1 s_wy.1.length_le
  have hwT_wy_p : PureInX r_wy.1 wT := pureInX_mono s_wy.1 hfall.2.2.1 hfall.2.2.2.1
  have hwy_ax : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S),
      let xyz_ax := fun idx => (ipsAxiomSub ℚ [ax] idx).evalHom ι x
      r_wy.1.evalWire ι xyz_ax r_wy.2 = 1 + r_wy.1.evalWire ι xyz_ax wT := by
    intro S _ ι x xyz_ax
    have hevT := (hfall.2.2.2.2.2.2 ι x).1
    rw [(hs₁.base_wires ι xyz_ax).2.1, zero_add] at hevT
    dsimp only [r_wy]
    have hy0 : xyz_ax ⟨N + 0, by simp⟩ =
        (ipsAxiomSub ℚ [ax] ⟨N + (⟨0, by simp⟩ : Fin [ax].length).1, by simp⟩).evalHom ι x := rfl
    rw [(b₂.emitVar_spec ⟨N + 0, by simp⟩ ι xyz_ax).2.2.2.1, hy0,
      ipsAxiomSub_y_eval [ax] ι x ⟨0, by simp⟩,
      s_wy.1.evalWire_eq hfall.2.2.1, hevT]
    exact hax ι x
  have htel := emitZeroDiffTelescope_spec [ax] (hs₂.mono s_wy.1)
    s_wy.2.2.1 hwy_lin hwT_wy_lt hwT_wy_p hwy_ax (ws.length + 1)
  let hp_b2_tel : b₂.IsPrefix r_tel.1 := s_wy.1.trans htel.1
  have hsum_s := r_tel.1.emitAdd_spec r_tel.2.2 wW (RingHom.id ℚ) (fun _ => 0)
  have hc_s := r_sum.1.emitConst_spec c (RingHom.id ℚ) (fun _ => 0)
  have hone_s := r_c.1.emitMul_spec r_c.2 r_sum.2 (RingHom.id ℚ) (fun _ => 0)
  have hwW_tel_l : LinearInYZ r_tel.1 wW :=
    linearInYZ_mono hp_b2_tel hfall.2.2.2.2.1 hfall.2.2.2.2.2.1
  have hsum_l : LinearInYZ r_sum.1 r_sum.2 := linearInYZ_emitAdd htel.2.2.2.2.2.1 hwW_tel_l
  have hone_l : LinearInYZ r_one.1 r_one.2 :=
    linearInYZ_emitMul_pure_left (pureInX_emitConst r_sum.1 c)
      (linearInYZ_mono hc_s.1 hsum_s.2.2.1 hsum_l)
  have hone_ev : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S),
      r_one.1.evalWire ι (fun idx => (ipsAxiomSub ℚ [ax] idx).evalHom ι x) r_one.2 = 1 :=
    fun {S} _ ι x => by
      let xyz_ax := fun idx => (ipsAxiomSub ℚ [ax] idx).evalHom ι x
      have hT_ev := (hfall.2.2.2.2.2.2 ι x).1
      have hW_ev := (hfall.2.2.2.2.2.2 ι x).2
      rw [(hs₁.base_wires ι xyz_ax).2.1, zero_add] at hT_ev hW_ev
      have htel_ev := htel.2.2.2.2.2.2 ι x
      dsimp only [xyz_ax, r_wy] at htel_ev
      change r_tel.1.evalWire ι xyz_ax r_tel.2.1 = _ ∧
        r_tel.1.evalWire ι xyz_ax r_tel.2.2 = _ at htel_ev
      rw [s_wy.1.evalWire_eq hfall.2.2.1, hT_ev] at htel_ev
      have hsum_ev : r_sum.1.evalWire ι xyz_ax r_sum.2 =
          (-1 : S) ^ (ws.length + 1) * (((ws.length + 1).factorial : Nat) : S) := by
        have hzadd : 0 + ws.length + 1 = ws.length + 1 := by omega
        dsimp only [r_sum]
        rw [(r_tel.1.emitAdd_spec r_tel.2.2 wW ι xyz_ax).2.2.2.1,
          htel_ev.2, hp_b2_tel.evalWire_eq hfall.2.2.2.2.1, hW_ev, hzadd,
          ← shiftedFallingPoly_one_add, sub_add_cancel, shiftedFallingPoly_zero_eq]
        simp
      dsimp only [r_one, r_c]
      rw [(r_c.1.emitMul_spec r_c.2 r_sum.2 ι xyz_ax).2.2.2.1,
        (r_sum.1.emitConst_spec c ι xyz_ax).2.2.2.1,
        hc_s.1.evalWire_eq hsum_s.2.2.1, hsum_ev]
      have hq : ι c * ((-1 : S) ^ (ws.length + 1) * (((ws.length + 1).factorial : Nat) : S)) =
          ι (c * ((-1 : ℚ) ^ (ws.length + 1) * (((ws.length + 1).factorial : Nat) : ℚ))) := by
        simp [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [hq]
      have h1 : c * ((-1 : ℚ) ^ (ws.length + 1) * (((ws.length + 1).factorial : Nat) : ℚ)) = 1 := by
        dsimp only [c]
        rw [mul_comm]
        exact scale_neg_one_pow_factorial ws.length
      rw [h1, map_one]
  let ex := extractIPSAndLinearIPS [ax] r_one.1 r_one.2 hone_l hone_ev
  ⟨ex.2, by
    have hbounds := extractIPSAndLinearIPS_size_bounds [ax] r_one.1 r_one.2 hone_l hone_ev
    have hb2_len : b₂.gates.length ≤
        b₁.gates.length + ws.length * (17 * (ws.length + 1) + 10) := by
      simpa [Nat.zero_add] using hfall.2.1
    have hlen_one : r_one.1.gates.length ≤
        b₁.gates.length + ws.length * (17 * (ws.length + 1) + 10) + 9 * (ws.length + 1) + 4 := by
      dsimp only [r_one, r_c, r_sum, r_tel, r_wy]
      rw [hone_s.2.1, hc_s.2.1, hsum_s.2.1, htel.2.1, s_wy.2.1]
      omega
    have hbd : ex.2.size ≤
        ([ax].length + N) * (r_one.1.gates.length + 3 * N + [ax].length + 4) + 1 := hbounds.2
    have hadd_le : r_one.1.gates.length + 3 * N + [ax].length + 4 ≤
        b₁.gates.length + ws.length * (17 * (ws.length + 1) + 10) +
          9 * (ws.length + 1) + 3 * N + 9 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have hl1 : ([ax].length + N) = 1 + N := by simp only [List.length_cons, List.length_nil]
    rw [hl1] at hbd
    exact le_trans hbd (Nat.add_le_add_right (Nat.mul_le_mul_left (1 + N) hadd_le) 1)⟩

private theorem list_map_finRange_sum_eq {S : Type} [CommSemiring S] :
    ∀ (m : Nat) (f : Fin m → S), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.finRange_succ_last, List.map_append, List.sum_append, Fin.sum_univ_castSucc,
        List.map_map, List.map_singleton, List.sum_singleton, list_map_finRange_sum_eq]
      rfl

/-- Polynomial-size straight-line `LinearIPSProof ℚ` refuting `[pairInnerProdAxiom ℚ m]` in size
at most `200 * (m + 2) ^ 3`. -/
theorem general_ips_lin_pairInnerProd_poly_ub (m : Nat) :
    ∃ π : LinearIPSProof ℚ [pairInnerProdAxiom ℚ m], π.size ≤ 200 * (m + 2) ^ 3 := by
  let N := 2 * m
  let ax := pairInnerProdAxiom ℚ m
  let items : List (Fin m) := List.finRange m
  let pairs : List (Fin N × Fin N) :=
    items.map fun i => (⟨i.val, by omega⟩, ⟨m + i.val, by omega⟩)
  let b₀ := initIPSBuilder ℚ N ([ax].length)
  have hb₀ : BaseXWires N ([ax].length) b₀ := initIPSBuilder_baseXWires ℚ N ([ax].length)
  let r_ps := emitPairTermList N ([ax].length) b₀ pairs
  have hp_spec := emitPairTermList_spec N [ax] pairs hb₀
  have hs₁ : r_ps.1.Seeded := hb₀.1.mono hp_spec.1
  let itemVal : {S : Type} → [CommRing S] → (Fin N → S) → Fin m → S :=
    fun x i => x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩
  have ht₁ : ItemWiresSpec N [ax] r_ps.1 r_ps.2 items itemVal := by
    refine ⟨by rw [hp_spec.2.2.1]; simp [pairs], fun k hk hk_it => ?_⟩
    obtain ⟨h1, h2, h3, h4, hev⟩ := hp_spec.2.2.2 k hk (by simp only [pairs, List.length_map]; exact hk_it)
    refine ⟨h1, h2, h3, h4, fun ι x => ?_⟩
    rcases hev ι x with ⟨hke1, hke2⟩
    have hget : pairs[k]'(by simp only [pairs, List.length_map]; exact hk_it) =
        (⟨(items[k]'hk_it).val, by omega⟩, ⟨m + (items[k]'hk_it).val, by omega⟩) := by
      simp [pairs]
    rw [hget] at hke1 hke2
    exact ⟨hke1, hke2⟩
  have hax : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S),
      ax.evalHom ι x = 1 + (items.map (itemVal x)).sum := fun ι x => by
    dsimp only [ax, items, itemVal]
    rw [pairInnerProdAxiom_evalHom, list_map_finRange_sum_eq]
  obtain ⟨π, hsz⟩ := buildSumLinearIPS ax items itemVal r_ps.1 r_ps.2 hs₁ ht₁ hax
  refine ⟨π, le_trans hsz ?_⟩
  have hlen_ws : r_ps.2.length = m := by
    rw [hp_spec.2.2.1]
    simp [pairs, items]
  have hlen_b0 : b₀.gates.length = 3 + N := (initIPSBuilder_spec ℚ N [ax].length).2.1
  have hlen_b1 : r_ps.1.gates.length = 3 + 2 * m + 7 * m := by
    rw [hp_spec.2.1, hlen_b0]
    simp only [pairs, items, List.length_map, List.length_finRange, N]
  rw [hlen_ws, hlen_b1]
  have h1 : 3 + 2 * m + 7 * m + m * (17 * (m + 1) + 10) + 9 * (m + 1) + 3 * (2 * m) + 9 =
      17 * m ^ 2 + 51 * m + 21 := by ring
  rw [h1]
  let M := m + 2
  have hb1 : 1 + N ≤ 2 * M := by dsimp only [N, M]; omega
  have hb2 : 17 * m ^ 2 + 51 * m + 21 ≤ 60 * M ^ 2 := by
    dsimp only [M]
    nlinarith
  have hm3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by dsimp only [M]; omega)
  calc (1 + N) * (17 * m ^ 2 + 51 * m + 21) + 1
      ≤ (2 * M) * (60 * M ^ 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hb1 hb2) 1
    _ = 120 * M ^ 3 + 1 := by ring
    _ ≤ 200 * M ^ 3 := by omega

private theorem strictPairs_length_le_sq (n : Nat) : (strictPairs n).length ≤ n * n := by
  have hsum : ∀ (xs : List (Fin n)) (f : Fin n → Nat),
      (∀ i ∈ xs, f i ≤ n) → (xs.map f).sum ≤ xs.length * n := by
    intro xs f hf
    induction xs with
    | nil => simp
    | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hy := hf y List.mem_cons_self
        have htl := ih (fun i hi => hf i (List.mem_cons_of_mem y hi))
        omega
  unfold strictPairs
  rw [List.length_flatMap]
  refine le_trans (hsum (List.finRange n) _ fun i _ => ?_) (by simp)
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- Polynomial-size straight-line `LinearIPSProof ℚ` refuting `[subsetSumUnivAxiom ℚ n]` in size
at most `1000 * (n + 2) ^ 6`. -/
theorem general_ips_lin_subsetSumUniv_poly_ub (n : Nat) :
    ∃ π : LinearIPSProof ℚ [subsetSumUnivAxiom ℚ n], π.size ≤ 1000 * (n + 2) ^ 6 := by
  let N := n + n * n
  let ax := subsetSumUnivAxiom ℚ n
  let items : List (Fin n × Fin n) := strictPairs n
  let triples : List (Fin N × Fin N × Fin N) :=
    items.map fun p =>
      (⟨(pairZVar p).val, by dsimp [N]; exact (pairZVar p).isLt⟩,
       ⟨p.1.val, by dsimp [N]; omega⟩,
       ⟨p.2.val, by dsimp [N]; omega⟩)
  let b₀ := initIPSBuilder ℚ N ([ax].length)
  have hb₀ : BaseXWires N ([ax].length) b₀ := initIPSBuilder_baseXWires ℚ N ([ax].length)
  let r_ts := emitTripleTermList N ([ax].length) b₀ triples
  have ht_spec := emitTripleTermList_spec N [ax] triples hb₀
  have hs₁ : r_ts.1.Seeded := hb₀.1.mono ht_spec.1
  let itemVal : {S : Type} → [CommRing S] → (Fin N → S) → (Fin n × Fin n) → S :=
    fun x p => x ⟨(pairZVar p).val, (pairZVar p).isLt⟩ *
      x ⟨p.1.val, by omega⟩ * x ⟨p.2.val, by omega⟩
  have ht₁ : ItemWiresSpec N [ax] r_ts.1 r_ts.2 items itemVal := by
    refine ⟨by rw [ht_spec.2.2.1]; simp [triples], fun k hk hk_it => ?_⟩
    obtain ⟨h1, h2, h3, h4, hev⟩ := ht_spec.2.2.2 k hk (by simp only [triples, List.length_map]; exact hk_it)
    refine ⟨h1, h2, h3, h4, fun ι x => ?_⟩
    rcases hev ι x with ⟨hke1, hke2⟩
    have hget : triples[k]'(by simp only [triples, List.length_map]; exact hk_it) =
        (⟨(pairZVar (items[k]'hk_it)).val, (pairZVar (items[k]'hk_it)).isLt⟩,
         ⟨(items[k]'hk_it).1.val, by omega⟩,
         ⟨(items[k]'hk_it).2.val, by omega⟩) := by
      simp [triples]
    rw [hget] at hke1 hke2
    exact ⟨hke1, hke2⟩
  have hax : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin N → S),
      ax.evalHom ι x = 1 + (items.map (itemVal x)).sum := fun ι x => by
    dsimp only [ax]
    rw [subsetSumUnivAxiom_evalHom]
  obtain ⟨π, hsz⟩ := buildSumLinearIPS ax items itemVal r_ts.1 r_ts.2 hs₁ ht₁ hax
  refine ⟨π, le_trans hsz ?_⟩
  have hM : r_ts.2.length ≤ n * n := by
    rw [ht_spec.2.2.1]
    simp only [triples, items, List.length_map]
    exact strictPairs_length_le_sq n
  have hlen_b0 : b₀.gates.length = 3 + N := (initIPSBuilder_spec ℚ N [ax].length).2.1
  have hlen_b1 : r_ts.1.gates.length = 3 + N + 13 * r_ts.2.length := by
    rw [ht_spec.2.1, hlen_b0, ht_spec.2.2.1]
  rw [hlen_b1]
  let P := n + 2
  have hN_le : N ≤ P ^ 2 := by dsimp only [N, P]; nlinarith
  have hM_le : r_ts.2.length ≤ P ^ 2 := le_trans hM (by dsimp only [P]; nlinarith)
  have h1 : 1 + N ≤ 2 * P ^ 2 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P (by dsimp only [P]; omega)
    omega
  have h2 : 3 + N + 13 * r_ts.2.length +
      r_ts.2.length * (17 * (r_ts.2.length + 1) + 10) + 9 * (r_ts.2.length + 1) +
      3 * N + 9 ≤ 100 * P ^ 4 := by
    have hP1 : 2 ≤ P := by dsimp only [P]; omega
    have hP2 : 4 ≤ P ^ 2 := by dsimp only [P]; nlinarith
    have hsq : r_ts.2.length * (17 * (r_ts.2.length + 1) + 10) ≤ 27 * P ^ 4 := by
      have ha : 17 * (r_ts.2.length + 1) + 10 ≤ 27 * P ^ 2 := by nlinarith
      calc r_ts.2.length * (17 * (r_ts.2.length + 1) + 10)
          ≤ P ^ 2 * (27 * P ^ 2) := Nat.mul_le_mul hM_le ha
        _ = 27 * P ^ 4 := by ring
    nlinarith
  have hP6 : 1 ≤ P ^ 6 := Nat.one_le_pow 6 P (by dsimp only [P]; omega)
  calc (1 + N) * (3 + N + 13 * r_ts.2.length +
        r_ts.2.length * (17 * (r_ts.2.length + 1) + 10) + 9 * (r_ts.2.length + 1) + 3 * N + 9) + 1
      ≤ (2 * P ^ 2) * (100 * P ^ 4) + 1 := Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
    _ = 200 * P ^ 6 + 1 := by ring
    _ ≤ 1000 * P ^ 6 := by omega

end GeneralIPSLinSubsetSum

/-! ## Section 2: Strict Separations `ROABP-IPS_LIN`, `ΣΠΣ-IPS_LIN` ⊊_p `IPS_LIN` -/

section RestrictedVsGeneralSeparations

private theorem nat_sq_le_two_pow : ∀ x : Nat, 4 ≤ x → x ^ 2 ≤ 2 ^ x
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | x + 5, _ => by
      have ih := nat_sq_le_two_pow (x + 4) (by omega)
      have hlin : (x + 5) ^ 2 ≤ 2 * (x + 4) ^ 2 := by nlinarith
      calc (x + 5) ^ 2 ≤ 2 * (x + 4) ^ 2 := hlin
        _ ≤ 2 * 2 ^ (x + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 4) * 2 := by ring
        _ = 2 ^ (x + 5) := (Nat.pow_succ 2 (x + 4)).symm

private theorem exists_two_pow_gt_mul_pow (C A B k : Nat) :
    ∃ m : Nat, C * (A * m + B) ^ k < 2 ^ m := by
  let K := (A + B + 1) ^ k * C + 1
  let s := max 4 (K + k + 2)
  let m := s * (k + 1)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hsK : K + k + 2 ≤ s := le_max_right _ _
  have hsq : s ^ 2 ≤ 2 ^ s := nat_sq_le_two_pow s hs4
  have hK_lt : K < 2 ^ s := by
    have h1 : K < s := by omega
    have h2 : s ≤ s ^ 2 := by nlinarith
    exact lt_of_lt_of_le h1 (le_trans h2 hsq)
  have hm_le : m + 1 ≤ 2 ^ s := by
    have h1 : s * (k + 1) + 1 ≤ s * (k + 2) := by
      have : 1 ≤ s := by omega
      nlinarith
    have h2 : s * (k + 2) ≤ s ^ 2 := by
      have : k + 2 ≤ s := by omega
      nlinarith
    exact le_trans h1 (le_trans h2 hsq)
  have hAB : A * m + B ≤ (A + B + 1) * (m + 1) := by nlinarith
  have hpow : (A * m + B) ^ k ≤ (A + B + 1) ^ k * (m + 1) ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hAB k
  have hpow_m : (m + 1) ^ k ≤ (2 ^ s) ^ k := Nat.pow_le_pow_left hm_le k
  have hpos : 0 < (2 ^ s) ^ k := pow_pos (pow_pos (by omega) s) k
  refine ⟨m, ?_⟩
  calc C * (A * m + B) ^ k
      ≤ C * ((A + B + 1) ^ k * (m + 1) ^ k) := Nat.mul_le_mul_left C hpow
    _ = ((A + B + 1) ^ k * C) * (m + 1) ^ k := by ring
    _ < K * (m + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right (by dsimp only [K]; omega) (pow_pos (Nat.succ_pos m) k)
    _ < 2 ^ s * (2 ^ s) ^ k := by
        calc K * (m + 1) ^ k
            ≤ K * (2 ^ s) ^ k := Nat.mul_le_mul_left K hpow_m
          _ < 2 ^ s * (2 ^ s) ^ k := Nat.mul_lt_mul_of_pos_right hK_lt hpos
    _ = (2 ^ s) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ m := by rw [← pow_mul]

/-- General `IPS_LIN` strictly `p`-dominates per-multiplier-order `ROABP-IPS_LIN` over `ℚ`:
`ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`. -/
theorem roabp_ips_lin_strictly_p_dominated_by_ips_lin :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) := by
  refine ⟨ips_lin_circuit_p_simulates_roabp_ips_lin ℚ, ?_⟩
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm⟩ := exists_two_pow_gt_mul_pow ((c + 1) * 1010 ^ k) 2 2 (6 * k)
  let n := 2 * m
  obtain ⟨π, hπ_ub⟩ := general_ips_lin_subsetSumUniv_poly_ub n
  obtain ⟨π', hπ'_sz⟩ := hsim (axioms := [subsetSumUnivAxiom ℚ n]) π
  have hlb := subsetSumUniv_roabp_ips_exp_lb n π'
  have hax_sz := subsetSumUnivAxiom_size_le ℚ n
  have hbase : π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum + (n + n * n) + 2 ≤
      1010 * (n + 2) ^ 6 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hP2 : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
    have hax' : (subsetSumUnivAxiom ℚ n).size + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 6 := by
      have : 4 * (n * n) + n + 6 + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 2 := by nlinarith
      have : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hub : π'.size ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
    calc π'.size
        ≤ c * (π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum +
            (n + n * n) + 2) ^ k := hπ'_sz
      _ ≤ c * (1010 * (n + 2) ^ 6) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * 1010 ^ k * (n + 2) ^ (6 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
          have : c * 1010 ^ k ≤ (c + 1) * 1010 ^ k := Nat.mul_le_mul_right _ (Nat.le_succ c)
          exact Nat.mul_le_mul_right _ this
  have hhalf : n / 2 = m := by dsimp [n]; omega
  rw [hhalf] at hlb
  have hfinal : 2 ^ m ≤ (c + 1) * 1010 ^ k * (2 * m + 2) ^ (6 * k) := le_trans hlb hub
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hfinal hm)

/-- General `IPS_LIN` strictly `p`-dominates fixed-order `ROABP-IPS_LIN` over `ℚ`. -/
theorem fixedOrder_roabp_ips_lin_strictly_p_dominated_by_ips_lin :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) := by
  refine ⟨ips_lin_circuit_p_simulates_fixedOrder_roabp_ips_lin ℚ, ?_⟩
  intro hsim
  exact roabp_ips_lin_strictly_p_dominated_by_ips_lin.2
    (pSimulatesCircuit_trans (roabp_ips_lin_circuit_p_simulates_fixedOrder ℚ) hsim)

/-- General `IPS_LIN` strictly `p`-dominates product-degree-`d` `ΣΠΣ-IPS_LIN` over `ℚ`
for every fixed degree bound `d`. -/
theorem depth3_sps_ips_lin_strictly_p_dominated_by_ips_lin (d : Nat) :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (depth3SPSIPSLinCircuitSystem ℚ d) := by
  refine ⟨ips_lin_circuit_p_simulates_depth3_d ℚ d, ?_⟩
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm⟩ := exists_two_pow_gt_mul_pow ((c + 1) * 1010 ^ k * 2 ^ d) 2 2 (6 * k)
  let n := 2 * m
  obtain ⟨π, hπ_ub⟩ := general_ips_lin_subsetSumUniv_poly_ub n
  obtain ⟨π', hπ'_sz⟩ := hsim (axioms := [subsetSumUnivAxiom ℚ n]) π
  have hlb := subsetSumUniv_depth3_ips_exp_lb n d π'.1 (π'.2.1 ⟨0, by simp⟩)
  have hax_sz := subsetSumUnivAxiom_size_le ℚ n
  have hbase : π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum + (n + n * n) + 2 ≤
      1010 * (n + 2) ^ 6 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hax' : (subsetSumUnivAxiom ℚ n).size + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 6 := by
      have : 4 * (n * n) + n + 6 + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 2 := by nlinarith
      have : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hub : π'.1.size ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
    calc π'.1.size
        ≤ c * (π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum +
            (n + n * n) + 2) ^ k := hπ'_sz
      _ ≤ c * (1010 * (n + 2) ^ 6) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * 1010 ^ k * (n + 2) ^ (6 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
          have : c * 1010 ^ k ≤ (c + 1) * 1010 ^ k := Nat.mul_le_mul_right _ (Nat.le_succ c)
          exact Nat.mul_le_mul_right _ this
  have hhalf : n / 2 = m := by dsimp [n]; omega
  rw [hhalf] at hlb
  have hfinal : 2 ^ m ≤ ((c + 1) * 1010 ^ k * 2 ^ d) * (2 * m + 2) ^ (6 * k) := by
    calc 2 ^ m ≤ π'.1.size * 2 ^ d := hlb
      _ ≤ ((c + 1) * 1010 ^ k * (n + 2) ^ (6 * k)) * 2 ^ d := Nat.mul_le_mul_right _ hub
      _ = ((c + 1) * 1010 ^ k * 2 ^ d) * (2 * m + 2) ^ (6 * k) := by dsimp [n]; ring
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hfinal hm)

/-- General `IPS_LIN` strictly `p`-dominates unbounded-degree multilinear `ΣΠΣ-IPS_LIN` over `ℚ`. -/
theorem multilinear_sps_ips_lin_strictly_p_dominated_by_ips_lin :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (multilinearSPSIPSLinCircuitSystem ℚ) := by
  refine ⟨ips_lin_circuit_p_simulates_multilinear_sps ℚ, ?_⟩
  rintro ⟨c, k, hsim⟩
  obtain ⟨m₀, hm₀⟩ := exists_two_pow_gt_mul_pow ((c + 1) * 1010 ^ k) 10 32 (6 * k)
  let m := m₀ + 3
  let n := 10 * m
  have hn30 : 30 ≤ n := by dsimp [n, m]; omega
  obtain ⟨π, hπ_ub⟩ := general_ips_lin_subsetSumUniv_poly_ub n
  obtain ⟨π', hπ'_sz⟩ := hsim (axioms := [subsetSumUnivAxiom ℚ n]) π
  have hlb := subsetSumUniv_multilinear_sps_ips_exp_lb n hn30 π'.1 π'.2
  have hax_sz := subsetSumUnivAxiom_size_le ℚ n
  have hbase : π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum + (n + n * n) + 2 ≤
      1010 * (n + 2) ^ 6 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hax' : (subsetSumUnivAxiom ℚ n).size + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 6 := by
      have : 4 * (n * n) + n + 6 + (n + n * n) + 2 ≤ 10 * (n + 2) ^ 2 := by nlinarith
      have : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hub : π'.1.size ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
    calc π'.1.size
        ≤ c * (π.size + ([subsetSumUnivAxiom ℚ n].map AlgCircuit.size).sum +
            (n + n * n) + 2) ^ k := hπ'_sz
      _ ≤ c * (1010 * (n + 2) ^ 6) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * 1010 ^ k * (n + 2) ^ (6 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c + 1) * 1010 ^ k * (n + 2) ^ (6 * k) := by
          have : c * 1010 ^ k ≤ (c + 1) * 1010 ^ k := Nat.mul_le_mul_right _ (Nat.le_succ c)
          exact Nat.mul_le_mul_right _ this
  -- Actually shift m₀ directly using 2^(n/10 - 1) >= 2^m₀ by setting n = 10 * (m₀ + 3) gives n/10 - 1 = m₀ + 2 >= m₀!
  -- Wait: if m = m₀ + 3, 10 * m₀ + 32 = n + 2, so C * (n + 2)^(6k) < 2^m₀ <= 2^(m₀ + 2) = 2^(n/10 - 1)!
  have hsub : n / 10 - 1 = m₀ + 2 := by dsimp [n, m]; omega
  have hpow_ge : 2 ^ m₀ ≤ 2 ^ (n / 10 - 1) := by
    rw [hsub]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hfinal : 2 ^ m₀ ≤ (c + 1) * 1010 ^ k * (10 * m₀ + 32) ^ (6 * k) := by
    have hn_eq : n + 2 = 10 * m₀ + 32 := by dsimp [n, m]; ring
    rw [← hn_eq]
    exact le_trans hpow_ge (le_trans hlb hub)
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hfinal hm₀)

end RestrictedVsGeneralSeparations

/-! ## Section 3: Strict `FPHP_n^{n+1}` Separations (`NS, PC ⊊_p ROABP-IPS_LIN`) and Unified Atlas -/

section FPHPAndHierarchySeparations

/-- Polynomial Calculus (`PCProof R axioms`) packaged as a `CircuitProofSystem R`. -/
def pcCircuitSystem (R : Type) [CommRing R] [Nontrivial R] : CircuitProofSystem R where
  Proof axioms := PCProof R axioms
  size π := π.size
  sound π x hbool := pcProof_sound π x hbool

private theorem algCircuit_list_length_le_sum_size {R : Type} {n : Nat} :
    ∀ (axioms : List (AlgCircuit R n)), axioms.length ≤ (axioms.map AlgCircuit.size).sum
  | [] => by simp
  | a :: xs => by
      have ha : 1 ≤ a.size := by unfold AlgCircuit.size; omega
      have ih := algCircuit_list_length_le_sum_size xs
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- General `IPS_LIN` (`linearIPSCircuitSystem R`) polynomially simulates dynamic Polynomial Calculus
(`pcCircuitSystem R`) via `pc_to_ips_and_linearIPS` (`O((size + |axioms| + n + 2)^2)`). -/
theorem ips_lin_circuit_p_simulates_pc (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (linearIPSCircuitSystem R) (pcCircuitSystem R) := by
  refine ⟨6, 2, fun {n axioms} π => ?_⟩
  refine ⟨(pc_to_ips_and_linearIPS π).2, ?_⟩
  have hsz : (pc_to_ips_and_linearIPS π).2.size ≤ 6 * (π.size + axioms.length + n + 2) ^ 2 :=
    pc_to_linearIPS_size_le π
  have hlen : axioms.length ≤ (axioms.map AlgCircuit.size).sum :=
    algCircuit_list_length_le_sum_size axioms
  have hbase : π.size + axioms.length + n + 2 ≤
      π.size + (axioms.map AlgCircuit.size).sum + n + 2 := by omega
  exact le_trans hsz (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hbase 2))

private theorem linFphp_base_size_le (n : Nat) :
    (linFphp_fixedOrder_roabp_ips_lin_poly_ub n).1.size +
      ((linFphpAxioms ℚ (n + 1) n).map AlgCircuit.size).sum + (n + 1) * n + 2 ≤
      60 * (n + 2) ^ 12 := by
  have hπ := (linFphp_fixedOrder_roabp_ips_lin_poly_ub n).2
  have hax := linFphpAxioms_size_sum_le ℚ n
  have hpow3 : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (n + 1) * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hpow2 : (n + 2) ^ 2 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem linFphp_non_sim_of_exp_lb (S : CircuitProofSystem ℚ)
    (hlb : ∀ (n : Nat) (π' : S.Proof (linFphpAxioms ℚ (n + 1) n)), 2 ^ (n / 8) ≤ S.size π') :
    ¬ PSimulatesCircuit S (fixedOrderROABPIPSCircuitSystem ℚ) := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm⟩ := exists_two_pow_gt_mul_pow ((c + 1) * 60 ^ k) 8 2 (12 * k)
  let n := 8 * m
  let π := (linFphp_fixedOrder_roabp_ips_lin_poly_ub n).1
  obtain ⟨π', hπ'_sz⟩ := hsim (axioms := linFphpAxioms ℚ (n + 1) n) π
  have hlb_m : 2 ^ m ≤ S.size π' := by
    have hsub : n / 8 = m := by dsimp [n]; omega
    rw [← hsub]
    exact hlb n π'
  have hbase := linFphp_base_size_le n
  have hub : S.size π' ≤ (c + 1) * 60 ^ k * (n + 2) ^ (12 * k) := by
    calc S.size π'
        ≤ c * (π.size + ((linFphpAxioms ℚ (n + 1) n).map AlgCircuit.size).sum +
            (n + 1) * n + 2) ^ k := hπ'_sz
      _ ≤ c * (60 * (n + 2) ^ 12) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * 60 ^ k * (n + 2) ^ (12 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c + 1) * 60 ^ k * (n + 2) ^ (12 * k) := by
          have : c * 60 ^ k ≤ (c + 1) * 60 ^ k := Nat.mul_le_mul_right _ (Nat.le_succ c)
          exact Nat.mul_le_mul_right _ this
  have hfinal : 2 ^ m ≤ (c + 1) * 60 ^ k * (8 * m + 2) ^ (12 * k) :=
    le_trans hlb_m hub
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hfinal hm)

/-- **Unconditional Strict Separation `NS_ℚ ⊊_p FixedOrder-ROABP-IPS_LIN_ℚ`:**
Fixed-order (`colMajorOrder`) `ROABP-IPS_LIN` polynomially simulates Nullstellensatz, while `NS`
requires exponential (`2^(n / 8)`) size on `linFphpAxioms ℚ (n + 1) n`. -/
theorem ns_strictly_p_dominated_by_fixedOrder_roabp_ips_lin :
    StrictlyPDominatesCircuit (fixedOrderROABPIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) :=
  ⟨fixedOrder_roabp_ips_lin_circuit_p_simulates_ns ℚ,
   linFphp_non_sim_of_exp_lb (nsCircuitSystem ℚ) (fun n π' => linFphp_ns_exp_lb ℚ n π')⟩

/-- **Unconditional Strict Separation `NS_ℚ ⊊_p ROABP-IPS_LIN_ℚ`.** -/
theorem ns_strictly_p_dominated_by_roabp_ips_lin :
    StrictlyPDominatesCircuit (roabpIPSLinCircuitSystem ℚ) (nsCircuitSystem ℚ) := by
  refine ⟨roabp_ips_lin_circuit_p_simulates_ns ℚ, fun hsim => ?_⟩
  exact ns_strictly_p_dominated_by_fixedOrder_roabp_ips_lin.2
    (pSimulatesCircuit_trans hsim (roabp_ips_lin_circuit_p_simulates_fixedOrder ℚ))

/-- **Unconditional Inability of `PC_ℚ` to Simulate `FixedOrder-ROABP-IPS_LIN_ℚ`:**
Polynomial Calculus cannot polynomially simulate fixed-order `ROABP-IPS_LIN`, because
`PCProof` requires `≥ 2^(n / 8)` distinct monomials (hence syntactic size) on
`linFphpAxioms ℚ (n + 1) n`, whereas `linFphp_fixedOrder_roabp_ips_lin_poly_ub` achieves `≤ 40 * (n + 2)^12`. -/
theorem pc_cannot_p_simulate_fixedOrder_roabp_ips_lin :
    ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) :=
  linFphp_non_sim_of_exp_lb (pcCircuitSystem ℚ)
    (fun n π' => le_trans (linFphp_pc_exp_lb ℚ n π') π'.monomialCount_le_size)

/-- **Unconditional Inability of `PC_ℚ` to Simulate `ROABP-IPS_LIN_ℚ`.** -/
theorem pc_cannot_p_simulate_roabp_ips_lin :
    ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) := fun hsim =>
  pc_cannot_p_simulate_fixedOrder_roabp_ips_lin
    (pSimulatesCircuit_trans hsim (roabp_ips_lin_circuit_p_simulates_fixedOrder ℚ))

/-- **Unconditional Strict Separation `PC_ℚ ⊊_p IPS_LIN_ℚ`:**
General `IPS_LIN` simulates `PC` (`ips_lin_circuit_p_simulates_pc`), whereas `PC` cannot simulate
even fixed-order `ROABP-IPS_LIN` (`pc_cannot_p_simulate_fixedOrder_roabp_ips_lin`), let alone
general `IPS_LIN`. -/
theorem pc_strictly_p_dominated_by_ips_lin :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (pcCircuitSystem ℚ) := by
  refine ⟨ips_lin_circuit_p_simulates_pc ℚ, fun hsim => ?_⟩
  exact pc_cannot_p_simulate_fixedOrder_roabp_ips_lin
    (pSimulatesCircuit_trans hsim (ips_lin_circuit_p_simulates_fixedOrder_roabp_ips_lin ℚ))

/-- **Unconditional Strict Separation `NS_ℚ ⊊_p IPS_LIN_ℚ`.** -/
theorem ns_strictly_p_dominated_by_ips_lin :
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) := by
  refine ⟨pSimulatesCircuit_trans (ips_lin_circuit_p_simulates_roabp_ips_lin ℚ)
    (roabp_ips_lin_circuit_p_simulates_ns ℚ), fun hsim => ?_⟩
  exact ns_strictly_p_dominated_by_fixedOrder_roabp_ips_lin.2
    (pSimulatesCircuit_trans hsim (ips_lin_circuit_p_simulates_fixedOrder_roabp_ips_lin ℚ))

/-- **Complete Forbes–Shpilka–Tzameret–Wigderson Restricted `IPS_LIN` Hierarchy Atlas (`ℚ`):**
Unconditionally proves the full three-tier strict separation structure atop `AlgCircuit`:
1. `NS_ℚ ⊊_p FixedOrder-ROABP-IPS_LIN_ℚ` and `NS_ℚ ⊊_p ROABP-IPS_LIN_ℚ` (`FPHP_n^{n+1}`);
2. `¬ (PC_ℚ ≥_p FixedOrder-ROABP-IPS_LIN_ℚ)` and `¬ (PC_ℚ ≥_p ROABP-IPS_LIN_ℚ)` (`FPHP_n^{n+1}`);
3. `PC_ℚ ⊊_p IPS_LIN_ℚ` and `NS_ℚ ⊊_p IPS_LIN_ℚ`;
4. `FixedOrder-ROABP-IPS_LIN_ℚ ⊆_p ROABP-IPS_LIN_ℚ`;
5. `FixedOrder-ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ` and `ROABP-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ` (`Subset-Sum`);
6. `Depth3-ΣΠΣ-IPS_LIN_ℚ(d) ⊊_p IPS_LIN_ℚ` (for all fixed `d`) and
   `Multilinear-ΣΠΣ-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`. -/
theorem fstw_restricted_ips_hierarchy_atlas :
    StrictlyPDominatesCircuit (fixedOrderROABPIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
    StrictlyPDominatesCircuit (roabpIPSLinCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
    ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
    ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (pcCircuitSystem ℚ) ∧
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
    PSimulatesCircuit (roabpIPSLinCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
    (∀ d : Nat,
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (depth3SPSIPSLinCircuitSystem ℚ d)) ∧
    StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (multilinearSPSIPSLinCircuitSystem ℚ) :=
  ⟨ns_strictly_p_dominated_by_fixedOrder_roabp_ips_lin,
   ns_strictly_p_dominated_by_roabp_ips_lin,
   pc_cannot_p_simulate_fixedOrder_roabp_ips_lin,
   pc_cannot_p_simulate_roabp_ips_lin,
   pc_strictly_p_dominated_by_ips_lin,
   ns_strictly_p_dominated_by_ips_lin,
   roabp_ips_lin_circuit_p_simulates_fixedOrder ℚ,
   fixedOrder_roabp_ips_lin_strictly_p_dominated_by_ips_lin,
   roabp_ips_lin_strictly_p_dominated_by_ips_lin,
   depth3_sps_ips_lin_strictly_p_dominated_by_ips_lin,
   multilinear_sps_ips_lin_strictly_p_dominated_by_ips_lin⟩

end FPHPAndHierarchySeparations

end PNP.RestrictedVsGeneralIPSSeparations
