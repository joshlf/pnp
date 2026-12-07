/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Ring.Rat

/-!
# Grochow–Pitassi Ideal Proof System (`IPS`): `PHP_n`, `Tseitin`, Separations, & `EF` Simulation

This module builds on `PNP.IdealProofSystemCore` to establish the explicit algebraic refutations,
unconditional exponential separations, and Extended Frege (`EF`) / Hilbert `FregeProof` simulation
theorems of Joshua A. Grochow and Toniann Pitassi (*Circuit Complexity, Proof Complexity, and
Polynomial Identity Testing: The Ideal Proof System*, J. ACM 65(6), Article 37, 2018):

1. **Polynomial-Size `IPS` & `IPS_LIN` Refutations of `PHP_n` and `Tseitin`, with Unconditional
   Exponential Separations (`Section 1`):**
   - Constructs an explicit `O(n^3)`-gate `IPSProof Rat` (and companion polynomial-size
     `LinearIPSProof Rat`) refutation of `phpCNF n` via truncated first-hole indicators,
     column-idempotence reductions, and falling-factorial telescoping (`ips_proves_php_poly_size`,
     `linearIPS_proves_php_poly_size`).
   - Constructs an explicit `O(|V|)`-size `NSProof (ZMod 2)`, `LinearIPSProof (ZMod 2)`, and
     `IPSProof (ZMod 2)` refutation of odd-charge bounded-degree Tseitin formulas
     (`gridTseitinCNF m hm`) (`ips_proves_gridTseitin_poly_size`).
   - Proves unconditional non-simulation of `ipsCNFSystem` by `treeResSystem`, `dagResSystem`, and
     depth-`d` `ac0PKFregeSystem d` (via `PNP.AC0FregePHPLowerBound`).

2. **Grochow–Pitassi Polynomial-Size `IPS` Simulation of `FregeProof` & Extended Frege (`EF`)
   (`Section 2`):**
   - Develops reusable `PureWire`, `LinWire`, and `BoolWire` algebraic DAG builder combinators
     tracking `PureInX` wires, `LinearInYZ` ideal-membership wires, and Booleanity defect pairs
     `(v, v^2 - v)`.
   - Compiles Extended Frege derivations (`ExtendedFregeTFNPWitnessing.EFDeriv` / `EFProof`) and
     Hilbert `FregeProof` over `{var, ⊥, →}` into `IPSProof R` (`O(|π|_sym + n)` gates) and
     `LinearIPSProof R` over any commutative ring `R`, wiring acyclic extension variables directly
     as shared DAG gates (`ips_simulates_efProof_poly`, `ips_p_simulates_ef`,
     `ips_p_simulates_frege`).
-/

namespace PNP.IdealProofSystem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP

/-! ## Section 1: Polynomial-Size `IPS` Refutations of `PHP_n` & `Tseitin`, and Separations -/

/-! ### Part 1A: General Size Bounds for `extractIPSAndLinearIPS` & Choice-Free `Rat` Reciprocals -/

private theorem seeded_three_le {R : Type} [CommRing R] {n : Nat} {b : AlgBuilder R n}
    (hs : b.Seeded) : 3 ≤ b.gates.length :=
  (hs.base_wires (RingHom.id R) (fun _ => (0 : R))).1

private theorem list_getD_append_left {α : Type} {xs ys : List α} {d : α} {k : Nat}
    (hk : k < xs.length) : (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_append_singleton_self {α : Type} {xs : List α} {x d : α} :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]; rfl

private theorem list_sum_le_const_mul {α : Type} (xs : List α) (B : Nat) (f : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * B) B]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private theorem list_sum_add_fn {S : Type} [CommSemiring S] {α : Type}
    (xs : List α) (f g : α → S) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem cnf_length_le_cnfSize {n : Nat} :
    ∀ cs : CNF n, cs.length ≤ cnfSize cs
  | [] => Nat.zero_le _
  | _ :: tl => by
      simp only [List.length_cons, cnfSize]
      have := cnf_length_le_cnfSize tl
      omega

private theorem list_sum_sub_fn {S : Type} [CommRing S] {α : Type}
    (xs : List α) (f g : α → S) :
    (xs.map fun a => f a - g a).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sub_zero]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem list_mul_sum_fn {S : Type} [CommSemiring S] {α : Type}
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private theorem list_sum_swap {S : Type} [CommSemiring S] {α β : Type}
    (xs : List α) (ys : List β) (f : α → β → S) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      apply List.sum_eq_zero
      intro u hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← list_sum_add_fn]

private theorem numGates_unitYCircuitSub (R : Type) [Zero R] [One R] {n m : Nat}
    (j : Fin m) (idx : Fin (n + m + n)) :
    (unitYCircuitSub R (n := n) j idx).numGates = 1 := by
  unfold unitYCircuitSub
  by_cases hx : idx.val < n
  · simp only [hx, ↓reduceDIte, AlgCircuit.var, AlgCircuit.numGates, List.length_singleton]
  · simp only [hx, ↓reduceDIte]
    by_cases heq : idx.val = n + j.val <;>
      simp only [heq, ↓reduceIte, AlgCircuit.const, AlgCircuit.numGates, List.length_singleton]

private theorem numGates_unitZCircuitSub (R : Type) [Zero R] [One R] {n m : Nat}
    (i : Fin n) (idx : Fin (n + m + n)) :
    (unitZCircuitSub R (n := n) (m := m) i idx).numGates = 1 := by
  unfold unitZCircuitSub
  by_cases hx : idx.val < n
  · simp only [hx, ↓reduceDIte, AlgCircuit.var, AlgCircuit.numGates, List.length_singleton]
  · simp only [hx, ↓reduceDIte]
    by_cases heq : idx.val = n + m + i.val <;>
      simp only [heq, ↓reduceIte, AlgCircuit.const, AlgCircuit.numGates, List.length_singleton]

/-- General syntactic size bounds for `extractIPSAndLinearIPS`: the `IPSProof` has exact size
`b.gates.length + 1`, and the extracted `LinearIPSProof` has size bounded quadratically in
`axioms.length + n` and `b.gates.length`. -/
theorem extractIPSAndLinearIPS_size_bounds {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (b : AlgBuilder R (n + axioms.length + n)) (w : Nat)
    (hlin : LinearInYZ b w)
    (hone : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      b.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x) w = 1) :
    (extractIPSAndLinearIPS axioms b w hlin hone).1.size = b.gates.length + 1 ∧
    (extractIPSAndLinearIPS axioms b w hlin hone).2.size ≤
      (axioms.length + n) * (b.gates.length + 3 * n + axioms.length + 4) + 1 := by
  refine ⟨rfl, ?_⟩
  unfold extractIPSAndLinearIPS LinearIPSProof.size
  dsimp only
  let B := b.gates.length + 3 * n + axioms.length + 3
  have hunitY : ∀ j : Fin axioms.length,
      ((b.toCircuit w).subst (unitYCircuitSub R (n := n) j)).numGates ≤ B := fun j => by
    rw [AlgCircuit.numGates_subst]
    have hsum : sumSubNumGates (unitYCircuitSub R (n := n) j) ≤ 2 * n + axioms.length := by
      unfold sumSubNumGates
      have h1 := list_sum_le_const_mul (List.finRange (n + axioms.length + n)) 1
        (fun idx => (unitYCircuitSub R (n := n) j idx).numGates)
        (fun idx _ => Nat.le_of_eq (numGates_unitYCircuitSub R j idx))
      rw [List.length_finRange] at h1
      omega
    unfold AlgBuilder.toCircuit AlgCircuit.numGates
    dsimp only [B]
    omega
  have hunitZ : ∀ i : Fin n,
      ((b.toCircuit w).subst (unitZCircuitSub R (n := n) (m := axioms.length) i)).numGates ≤ B :=
      fun i => by
    rw [AlgCircuit.numGates_subst]
    have hsum : sumSubNumGates (unitZCircuitSub R (n := n) (m := axioms.length) i) ≤
        2 * n + axioms.length := by
      unfold sumSubNumGates
      have h1 := list_sum_le_const_mul (List.finRange (n + axioms.length + n)) 1
        (fun idx => (unitZCircuitSub R (n := n) (m := axioms.length) i idx).numGates)
        (fun idx _ => Nat.le_of_eq (numGates_unitZCircuitSub R i idx))
      rw [List.length_finRange] at h1
      omega
    unfold AlgBuilder.toCircuit AlgCircuit.numGates
    dsimp only [B]
    omega
  have hA : (((List.finRange axioms.length).map fun j =>
      (b.toCircuit w).subst (unitYCircuitSub R (n := n) j)).map AlgCircuit.numGates).sum ≤
      axioms.length * B := by
    rw [List.map_map]
    have h := list_sum_le_const_mul (List.finRange axioms.length) B _
      (fun j _ => hunitY j)
    rwa [List.length_finRange] at h
  have hZ : sumSubNumGates (fun i : Fin n =>
      (b.toCircuit w).subst (unitZCircuitSub R (n := n) (m := axioms.length) i)) ≤ n * B := by
    unfold sumSubNumGates
    have h := list_sum_le_const_mul (List.finRange n) B _ (fun i _ => hunitZ i)
    rwa [List.length_finRange] at h
  have hcomb : axioms.length * B + n * B + axioms.length + n + 1 =
      (axioms.length + n) * (B + 1) + 1 := by ring
  have hB1 : B + 1 = b.gates.length + 3 * n + axioms.length + 4 := by
    dsimp only [B]
  rw [hB1] at hcomb
  dsimp only [B] at hA hZ hcomb
  omega

/-- Rational reciprocal `1 / d` of a positive natural number `d > 0`. -/
def ratInvPos (d : Nat) (hd : 0 < d) : Rat where
  num := 1
  den := d
  den_nz := Nat.ne_of_gt hd
  reduced := Nat.coprime_one_left d

/-- Identity `(1 / d : Rat) * (d : Rat) = 1` for `d > 0`. -/
theorem ratInvPos_mul_natCast (d : Nat) (hd : 0 < d) :
    ratInvPos d hd * (d : Rat) = 1 := by
  apply Rat.ext
  · rw [Rat.num_mul]
    dsimp only [ratInvPos]
    simp only [Rat.num_natCast, Rat.den_natCast, one_mul, mul_one, Int.natAbs_natCast, Nat.gcd_self]
    exact Int.ediv_self (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd))
  · rw [Rat.den_mul]
    dsimp only [ratInvPos]
    simp only [Rat.num_natCast, Rat.den_natCast, one_mul, mul_one, Int.natAbs_natCast, Nat.gcd_self]
    exact Nat.div_self hd

private def findIdxEqVal {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else findIdxEqVal x ys + 1

private theorem findIdxEqVal_mem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α), x ∈ xs →
      ∃ (hj : findIdxEqVal x xs < xs.length), xs[findIdxEqVal x xs]'hj = x
  | [], _, h => nomatch h
  | y :: ys, x, h => by
      dsimp only [findIdxEqVal]
      by_cases hyx : y = x
      · subst hyx
        exact ⟨by simp only [↓reduceIte, List.length_cons, Nat.zero_lt_succ],
          by simp only [↓reduceIte, List.getElem_cons_zero]⟩
      · simp only [hyx, ↓reduceIte]
        have htl : x ∈ ys := (List.mem_cons.mp h).resolve_left (fun hxy => hyx hxy.symm)
        obtain ⟨hj, hget⟩ := findIdxEqVal_mem ys x htl
        exact ⟨Nat.succ_lt_succ hj, hget⟩

/-- Emit the `y_j` placeholder wire corresponding to clause `c ∈ cnf` inside an `IPS` builder. -/
def emitCNFClauseY (R : Type) [CommRing R] {n : Nat} (cnf : CNF n)
    (b : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n)) (c : Clause n) :
    AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × Nat :=
  let j := findIdxEqVal c cnf
  if hj : j < (cnfToPolySystem R cnf).length then
    b.emitVar ⟨n + j, by omega⟩
  else
    (b, 0)

/-- Specification of `emitCNFClauseY`: adds at most `1` gate, satisfies `LinearInYZ`, and evaluates
to `(clauseToCircuit R c).evalHom ι x` under `ipsAxiomSub`. -/
theorem emitCNFClauseY_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (cnf : CNF n) (c : Clause n) (hc : c ∈ cnf)
    (b : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n))
    (ι : R →+* S) (x : Fin n → S) :
    let axioms := cnfToPolySystem R cnf
    let xyz_ax : Fin (n + axioms.length + n) → S :=
      fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
    let res := emitCNFClauseY R cnf b c
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 1 ∧
    res.2 < res.1.gates.length ∧
    LinearInYZ res.1 res.2 ∧
    res.1.evalWire ι xyz_ax res.2 = (clauseToCircuit R c).evalHom ι x := by
  intro axioms xyz_ax res
  obtain ⟨hj, hget⟩ := findIdxEqVal_mem cnf c hc
  let j := findIdxEqVal c cnf
  have hj_ax : j < (cnfToPolySystem R cnf).length := by
    unfold cnfToPolySystem; rw [List.length_map]; exact hj
  have hnb : n + j < n + axioms.length + n := by
    change n + j < n + (cnfToPolySystem R cnf).length + n; omega
  dsimp only [res, emitCNFClauseY]
  simp only [j, hj_ax, ↓reduceDIte]
  have hv := b.emitVar_spec ⟨n + j, hnb⟩ ι xyz_ax
  refine ⟨hv.1, by rw [hv.2.1], hv.2.2.1, linearInYZ_emitVarY b ⟨j, hj_ax⟩, ?_⟩
  rw [hv.2.2.2.1]
  dsimp only [xyz_ax, ipsAxiomSub]
  have hnx : ¬ (n + j < n) := by omega
  have hny : n + j < n + axioms.length := Nat.add_lt_add_left hj_ax n
  simp only [hnx, hny, ↓reduceDIte, Nat.add_sub_cancel_left]
  unfold axioms cnfToPolySystem
  simp only [List.getElem_map, j, hget]

/-! ### Part 1B: Explicit `O(n^3)`-Gate `IPS` & `IPS_LIN` Refutation of `PHP_n` over `Rat` -/

private abbrev phpAxioms (n : Nat) : List (AlgCircuit Rat ((n + 1) * n)) :=
  cnfToPolySystem Rat (phpCNF n)

private abbrev PHPBuilder (n : Nat) : Type :=
  AlgBuilder Rat (((n + 1) * n) + (phpAxioms n).length + ((n + 1) * n))

private structure HoleEntry where
  wP : Nat := 0
  wy : Nat := 0
  wby : Nat := 0

private def defaultHoleEntry : HoleEntry := ⟨0, 0, 0⟩

private def phpRowIndVal {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (x : Fin ((n + 1) * n) → S) : Nat → S
  | 0 => 1
  | k + 1 =>
      if hk : k < n then phpRowIndVal n i x k * (1 - x (phpVar n i ⟨k, hk⟩))
      else phpRowIndVal n i x k

private def phpFirstHoleVal {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (x : Fin ((n + 1) * n) → S) (j : Fin n) : S :=
  phpRowIndVal n i x j.val * x (phpVar n i j)

private def phpFirstHoleAtNat {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (x : Fin ((n + 1) * n) → S) (j : Nat) : S :=
  if hj : j < n then phpFirstHoleVal n i x ⟨j, hj⟩ else 0

private theorem finRange_map_eq_range_map {α : Type} {n : Nat}
    (f : Fin n → α) (g : Nat → α) (h : ∀ j (hj : j < n), f ⟨j, hj⟩ = g j) :
    (List.finRange n).map f = (List.range n).map g := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_range]
  · intro j hj1 _
    have hjn : j < n :=
      Nat.lt_of_lt_of_eq hj1 (by simp only [List.length_map, List.length_finRange])
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.cast_mk]
    exact h j hjn

private theorem phpFirstHole_sum_eq_one_sub {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (x : Fin ((n + 1) * n) → S) :
    ((List.finRange n).map fun j => phpFirstHoleVal n i x j).sum =
      1 - phpRowIndVal n i x n := by
  have haux : ∀ k : Nat, k ≤ n →
      (((List.range k).map (phpFirstHoleAtNat n i x)).sum) = 1 - phpRowIndVal n i x k := by
    intro k
    induction k with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.sum_nil, phpRowIndVal, sub_self]
    | succ k ih =>
        intro hk
        have hk_lt : k < n := hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (Nat.le_of_lt hk_lt)]
        simp only [List.map_singleton, List.sum_singleton, phpFirstHoleAtNat, phpFirstHoleVal,
          phpRowIndVal, hk_lt, ↓reduceDIte]
        ring
  rw [finRange_map_eq_range_map _ (phpFirstHoleAtNat n i x) (fun j hj => by
      simp only [phpFirstHoleAtNat, hj, ↓reduceDIte]),
    haux n (Nat.le_refl n)]

private theorem phpRowIndVal_eq_totality {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    phpRowIndVal n i x n = (clauseToCircuit Rat (phpTotalityClause n i)).evalHom ι x := by
  rw [evalHom_clauseToCircuit]
  let fac (j : Nat) : S := if hj : j < n then 1 - x (phpVar n i ⟨j, hj⟩) else 1
  have haux : ∀ k : Nat, k ≤ n → phpRowIndVal n i x k = ((List.range k).map fac).prod := by
    intro k
    induction k with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.prod_nil, phpRowIndVal]
    | succ k ih =>
        intro hk
        have hk_lt : k < n := hk
        rw [List.range_succ, List.map_append, List.prod_append, ← ih (Nat.le_of_lt hk_lt)]
        simp only [List.map_singleton, List.prod_singleton, phpRowIndVal, fac, hk_lt, ↓reduceDIte]
  rw [haux n (Nat.le_refl n)]
  unfold phpTotalityClause
  rw [List.map_map]
  congr 1
  exact (finRange_map_eq_range_map _ fac fun j hj => by
    simp only [Function.comp_def, ↓reduceIte, fac, hj, ↓reduceDIte]).symm

private def emitPigeonRow (n : Nat) (i : Fin (n + 1)) (b₀ : PHPBuilder n) :
    Nat → PHPBuilder n × Nat × Nat × List HoleEntry
  | 0 => (b₀, 1, 0, [])
  | k + 1 =>
      let prev := emitPigeonRow n i b₀ k
      let b := prev.1
      let wP := prev.2.1
      let wBP := prev.2.2.1
      let es := prev.2.2.2
      if hk : k < n then
        let v := phpVar n i ⟨k, hk⟩
        let wx := 3 + v.val
        let s_z := b.emitVar ⟨(n + 1) * n + (phpAxioms n).length + v.val,
          by have := v.isLt; omega⟩
        let s_Pz := s_z.1.emitMul wP s_z.2
        let s_x2 := s_Pz.1.emitMul wx wx
        let s_x2BP := s_x2.1.emitMul s_x2.2 wBP
        let s_by := s_x2BP.1.emitAdd s_x2BP.2 s_Pz.2
        let s_y := s_by.1.emitMul wP wx
        let s_1mx := s_y.1.emitOneSub wx
        let s_1mx2 := s_1mx.1.emitMul s_1mx.2 s_1mx.2
        let s_tBP := s_1mx2.1.emitMul s_1mx2.2 wBP
        let s_BP' := s_tBP.1.emitAdd s_tBP.2 s_Pz.2
        let s_P' := s_BP'.1.emitSub wP s_y.2
        (s_P'.1, s_P'.2, s_BP'.2, es ++ [⟨wP, s_y.2, s_by.2⟩])
      else
        prev

private structure HoleEntryValid {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1)) (j : Fin n)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) (b : PHPBuilder n) (e : HoleEntry) : Prop where
  wP_lt : e.wP < b.gates.length
  wP_pure : PureInX b e.wP
  wP_ev : b.evalWire ι (fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x) e.wP =
    phpRowIndVal n i x j.val
  wy_lt : e.wy < b.gates.length
  wy_pure : PureInX b e.wy
  wy_ev : b.evalWire ι (fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x) e.wy =
    phpFirstHoleVal n i x j
  wby_lt : e.wby < b.gates.length
  wby_lin : LinearInYZ b e.wby
  wby_ev : b.evalWire ι (fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x) e.wby =
    (phpFirstHoleVal n i x j) ^ 2 - phpFirstHoleVal n i x j

private theorem holeEntryValid_mono {S : Type} [CommRing S] {n : Nat} {i : Fin (n + 1)} {j : Fin n}
    {ι : Rat →+* S} {x : Fin ((n + 1) * n) → S} {b₁ b₂ : PHPBuilder n} {e : HoleEntry}
    (hp : b₁.IsPrefix b₂) (h : HoleEntryValid n i j ι x b₁ e) :
    HoleEntryValid n i j ι x b₂ e where
  wP_lt := Nat.lt_of_lt_of_le h.wP_lt hp.length_le
  wP_pure := pureInX_mono hp h.wP_lt h.wP_pure
  wP_ev := (hp.evalWire_eq h.wP_lt ι _).trans h.wP_ev
  wy_lt := Nat.lt_of_lt_of_le h.wy_lt hp.length_le
  wy_pure := pureInX_mono hp h.wy_lt h.wy_pure
  wy_ev := (hp.evalWire_eq h.wy_lt ι _).trans h.wy_ev
  wby_lt := Nat.lt_of_lt_of_le h.wby_lt hp.length_le
  wby_lin := linearInYZ_mono hp h.wby_lt h.wby_lin
  wby_ev := (hp.evalWire_eq h.wby_lt ι _).trans h.wby_ev

private theorem eval_phpZVar {S : Type} [CommRing S] (n : Nat) (ι : Rat →+* S)
    (x : Fin ((n + 1) * n) → S) (v : Fin ((n + 1) * n)) :
    (ipsAxiomSub Rat (phpAxioms n)
      ⟨(n + 1) * n + (phpAxioms n).length + v.val,
        Nat.add_lt_add_left v.isLt _⟩).evalHom ι x = x v ^ 2 - x v := by
  dsimp only [ipsAxiomSub]
  have h1 : ¬ ((n + 1) * n + (phpAxioms n).length + v.val < (n + 1) * n) :=
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h2 : ¬ ((n + 1) * n + (phpAxioms n).length + v.val <
      (n + 1) * n + (phpAxioms n).length) :=
    Nat.not_lt_of_ge (Nat.le_add_right _ _)
  simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, evalHom_boolAxiomCircuit]

private theorem pigeonRow_alg_step {S : Type} [CommRing S] (p xv : S) :
    (xv * xv) * (p ^ 2 - p) + p * (xv ^ 2 - xv) = (p * xv) ^ 2 - p * xv ∧
    (1 - xv) * (1 - xv) * (p ^ 2 - p) + p * (xv ^ 2 - xv) =
      (p * (1 - xv)) ^ 2 - p * (1 - xv) ∧
    p - p * xv = p * (1 - xv) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem emitPigeonRow_spec {S : Type} [CommRing S] (n : Nat) (i : Fin (n + 1))
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let N := (n + 1) * n
    let M := (phpAxioms n).length
    let xyz_ax : Fin (N + M + N) → S := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (k : Nat) (hk : k ≤ n) {b₀ : PHPBuilder n}
      (hs₀ : b₀.Seeded) (h3N : 3 + N ≤ b₀.gates.length)
      (hpure_base : ∀ u : Fin N, PureInX b₀ (3 + u.val) ∧
        (∀ xyz, b₀.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩)),
      let r := emitPigeonRow n i b₀ k
      b₀.IsPrefix r.1 ∧
      r.1.gates.length ≤ b₀.gates.length + 13 * k ∧
      r.2.1 < r.1.gates.length ∧ PureInX r.1 r.2.1 ∧
      r.1.evalWire ι xyz_ax r.2.1 = phpRowIndVal n i x k ∧
      r.2.2.1 < r.1.gates.length ∧ LinearInYZ r.1 r.2.2.1 ∧
      r.1.evalWire ι xyz_ax r.2.2.1 = (phpRowIndVal n i x k) ^ 2 - phpRowIndVal n i x k ∧
      r.2.2.2.length = k ∧
      (∀ (j : Nat) (hj : j < k),
        HoleEntryValid n i ⟨j, Nat.lt_of_lt_of_le hj hk⟩ ι x r.1
          (r.2.2.2.getD j defaultHoleEntry)) := by
  intro N M xyz_ax k
  induction k with
  | zero =>
      intro _ b₀ hs₀ h3N _
      have h3 := seeded_three_le hs₀
      dsimp only [emitPigeonRow, phpRowIndVal]
      refine ⟨AlgBuilder.IsPrefix.refl b₀, Nat.le_refl _,
        Nat.lt_of_lt_of_le (by decide) h3, (pureInX_const012 hs₀).2.1,
        (hs₀.base_wires ι xyz_ax).2.2.1, Nat.zero_lt_of_lt h3, linearInYZ_zero hs₀, ?_, rfl,
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      rw [(hs₀.base_wires ι xyz_ax).2.1]; ring
  | succ k ih =>
      intro hk b₀ hs₀ h3N hpure_base
      have hk_lt : k < n := hk
      obtain ⟨hp₀, hprev_len, hwP_lt, hwP_pure, hwP_ev,
        hwBP_lt, hwBP_lin, hwBP_ev, hlen_es, hprev_holes⟩ :=
        ih (Nat.le_of_lt hk_lt) hs₀ h3N hpure_base
      let prev := emitPigeonRow n i b₀ k
      have hs : prev.1.Seeded := hs₀.mono hp₀
      let v := phpVar n i ⟨k, hk_lt⟩
      let wx := 3 + v.val
      have hwx_lt₀ : wx < b₀.gates.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt 3) h3N
      have hwx_lt : wx < prev.1.gates.length := Nat.lt_of_lt_of_le hwx_lt₀ hp₀.length_le
      have hwx_pure : PureInX prev.1 wx := pureInX_mono hp₀ hwx_lt₀ (hpure_base v).1
      have hwx_ev : prev.1.evalWire ι xyz_ax wx = x v := by
        rw [hp₀.evalWire_eq hwx_lt₀, (hpure_base v).2 xyz_ax]
        dsimp only [xyz_ax, ipsAxiomSub]
        simp only [N, v.isLt, ↓reduceDIte, AlgCircuit.evalHom_var]
      let wP := prev.2.1
      let wBP := prev.2.2.1
      dsimp only [emitPigeonRow]
      simp only [hk_lt, ↓reduceDIte]
      let s_z := prev.1.emitVar ⟨N + M + v.val,
        Nat.add_lt_add_left v.isLt (N + M)⟩
      have hsz := prev.1.emitVar_spec
        ⟨N + M + v.val, Nat.add_lt_add_left v.isLt (N + M)⟩ ι xyz_ax
      have hsz_lin : LinearInYZ s_z.1 s_z.2 := linearInYZ_emitVarZ prev.1 v
      have hsz_ev : s_z.1.evalWire ι xyz_ax s_z.2 = x v ^ 2 - x v := by
        rw [hsz.2.2.2.1]; exact eval_phpZVar n ι x v
      let s_Pz := s_z.1.emitMul wP s_z.2
      have hsPz := s_z.1.emitMul_spec wP s_z.2 ι xyz_ax
      have hsPz_lin : LinearInYZ s_Pz.1 s_Pz.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono hsz.1 hwP_lt hwP_pure) hsz_lin
      let s_x2 := s_Pz.1.emitMul wx wx
      have hsx2 := s_Pz.1.emitMul_spec wx wx ι xyz_ax
      have hp_z_Pz : prev.1.IsPrefix s_Pz.1 := hsz.1.trans hsPz.1
      have hsx2_pure : PureInX s_x2.1 s_x2.2 :=
        pureInX_emitMul (pureInX_mono hp_z_Pz hwx_lt hwx_pure)
          (pureInX_mono hp_z_Pz hwx_lt hwx_pure)
      let s_x2BP := s_x2.1.emitMul s_x2.2 wBP
      have hsx2BP := s_x2.1.emitMul_spec s_x2.2 wBP ι xyz_ax
      have hp_z_x2 : prev.1.IsPrefix s_x2.1 := hp_z_Pz.trans hsx2.1
      have hsx2BP_lin : LinearInYZ s_x2BP.1 s_x2BP.2 :=
        linearInYZ_emitMul_pure_left hsx2_pure (linearInYZ_mono hp_z_x2 hwBP_lt hwBP_lin)
      let s_by := s_x2BP.1.emitAdd s_x2BP.2 s_Pz.2
      have hsby := s_x2BP.1.emitAdd_spec s_x2BP.2 s_Pz.2 ι xyz_ax
      have hsby_lin : LinearInYZ s_by.1 s_by.2 :=
        linearInYZ_emitAdd hsx2BP_lin
          (linearInYZ_mono (hsx2.1.trans hsx2BP.1) hsPz.2.2.1 hsPz_lin)
      let s_y := s_by.1.emitMul wP wx
      have hsy := s_by.1.emitMul_spec wP wx ι xyz_ax
      have hp_z_by : prev.1.IsPrefix s_by.1 := hp_z_x2.trans (hsx2BP.1.trans hsby.1)
      have hsy_pure : PureInX s_y.1 s_y.2 :=
        pureInX_emitMul (pureInX_mono hp_z_by hwP_lt hwP_pure)
          (pureInX_mono hp_z_by hwx_lt hwx_pure)
      have hp_z_y : prev.1.IsPrefix s_y.1 := hp_z_by.trans hsy.1
      let s_1mx := s_y.1.emitOneSub wx
      have hs1mx := s_y.1.emitOneSub_spec (hs.mono hp_z_y) wx ι xyz_ax
      have hs1mx_pure : PureInX s_1mx.1 s_1mx.2 :=
        pureInX_emitOneSub (hs.mono hp_z_y) (pureInX_mono hp_z_y hwx_lt hwx_pure)
      let s_1mx2 := s_1mx.1.emitMul s_1mx.2 s_1mx.2
      have hs1mx2 := s_1mx.1.emitMul_spec s_1mx.2 s_1mx.2 ι xyz_ax
      have hs1mx2_pure : PureInX s_1mx2.1 s_1mx2.2 := pureInX_emitMul hs1mx_pure hs1mx_pure
      let s_tBP := s_1mx2.1.emitMul s_1mx2.2 wBP
      have hstBP := s_1mx2.1.emitMul_spec s_1mx2.2 wBP ι xyz_ax
      have hp_z_1mx2 : prev.1.IsPrefix s_1mx2.1 := hp_z_y.trans (hs1mx.1.trans hs1mx2.1)
      have hstBP_lin : LinearInYZ s_tBP.1 s_tBP.2 :=
        linearInYZ_emitMul_pure_left hs1mx2_pure (linearInYZ_mono hp_z_1mx2 hwBP_lt hwBP_lin)
      let s_BP' := s_tBP.1.emitAdd s_tBP.2 s_Pz.2
      have hsBP' := s_tBP.1.emitAdd_spec s_tBP.2 s_Pz.2 ι xyz_ax
      have hp_Pz_tBP : s_Pz.1.IsPrefix s_tBP.1 :=
        hsx2.1.trans (hsx2BP.1.trans (hsby.1.trans (hsy.1.trans
          (hs1mx.1.trans (hs1mx2.1.trans hstBP.1)))))
      have hsBP'_lin : LinearInYZ s_BP'.1 s_BP'.2 :=
        linearInYZ_emitAdd hstBP_lin (linearInYZ_mono hp_Pz_tBP hsPz.2.2.1 hsPz_lin)
      have hp_z_BP' : prev.1.IsPrefix s_BP'.1 := hp_z_1mx2.trans (hstBP.1.trans hsBP'.1)
      let s_P' := s_BP'.1.emitSub wP s_y.2
      have hsP' := s_BP'.1.emitSub_spec (hs.mono hp_z_BP')
        (Nat.lt_of_lt_of_le hwP_lt hp_z_BP'.length_le) s_y.2 ι xyz_ax
      have hp_y_BP' : s_y.1.IsPrefix s_BP'.1 :=
        hs1mx.1.trans (hs1mx2.1.trans (hstBP.1.trans hsBP'.1))
      have hsP'_pure : PureInX s_P'.1 s_P'.2 :=
        pureInX_emitSub (hs.mono hp_z_BP') (Nat.lt_of_lt_of_le hwP_lt hp_z_BP'.length_le)
          (pureInX_mono hp_z_BP' hwP_lt hwP_pure)
          (pureInX_mono hp_y_BP' hsy.2.2.1 hsy_pure)
      have hp_step : prev.1.IsPrefix s_P'.1 := hp_z_BP'.trans hsP'.1
      have hPz_ev : s_Pz.1.evalWire ι xyz_ax s_Pz.2 = phpRowIndVal n i x k * (x v ^ 2 - x v) := by
        rw [hsPz.2.2.2.1, hsz.1.evalWire_eq hwP_lt, hwP_ev, hsz_ev]
      have hby_ev : s_by.1.evalWire ι xyz_ax s_by.2 =
          (phpFirstHoleVal n i x ⟨k, hk_lt⟩) ^ 2 - phpFirstHoleVal n i x ⟨k, hk_lt⟩ := by
        rw [hsby.2.2.2.1, (hsx2.1.trans hsx2BP.1).evalWire_eq hsPz.2.2.1, hPz_ev,
          hsx2BP.2.2.2.1, hsx2.2.2.2.1, hp_z_Pz.evalWire_eq hwx_lt, hwx_ev,
          hp_z_x2.evalWire_eq hwBP_lt, hwBP_ev]
        exact (pigeonRow_alg_step (phpRowIndVal n i x k) (x v)).1
      have hy_ev : s_y.1.evalWire ι xyz_ax s_y.2 = phpFirstHoleVal n i x ⟨k, hk_lt⟩ := by
        rw [hsy.2.2.2.1, hp_z_by.evalWire_eq hwP_lt, hwP_ev, hp_z_by.evalWire_eq hwx_lt, hwx_ev]
        rfl
      have hBP'_ev : s_BP'.1.evalWire ι xyz_ax s_BP'.2 =
          (phpRowIndVal n i x (k + 1)) ^ 2 - phpRowIndVal n i x (k + 1) := by
        rw [hsBP'.2.2.2.1, hp_Pz_tBP.evalWire_eq hsPz.2.2.1, hPz_ev,
          hstBP.2.2.2.1, hp_z_1mx2.evalWire_eq hwBP_lt, hwBP_ev,
          hs1mx2.2.2.2.1, hs1mx.2.2.2.1, hp_z_y.evalWire_eq hwx_lt, hwx_ev]
        simp only [phpRowIndVal, hk_lt, ↓reduceDIte]
        exact (pigeonRow_alg_step (phpRowIndVal n i x k) (x v)).2.1
      have hP'_ev : s_P'.1.evalWire ι xyz_ax s_P'.2 = phpRowIndVal n i x (k + 1) := by
        rw [hsP'.2.2.2.1, hp_z_BP'.evalWire_eq hwP_lt, hwP_ev,
          hp_y_BP'.evalWire_eq hsy.2.2.1, hy_ev]
        simp only [phpRowIndVal, hk_lt, ↓reduceDIte, phpFirstHoleVal]
        exact (pigeonRow_alg_step (phpRowIndVal n i x k) (x v)).2.2
      have hlen_step : s_P'.1.gates.length = prev.1.gates.length + 13 := by
        change (s_BP'.1.emitSub wP s_y.2).1.gates.length = _
        rw [hsP'.2.1, hsBP'.2.1, hstBP.2.1, hs1mx2.2.1, hs1mx.2.1, hsy.2.1, hsby.2.1,
          hsx2BP.2.1, hsx2.2.1, hsPz.2.1, hsz.2.1]
      have hBP'_lt_P' : s_BP'.2 < s_P'.1.gates.length :=
        Nat.lt_of_lt_of_le hsBP'.2.2.1 hsP'.1.length_le
      refine ⟨hp₀.trans hp_step, ?_, hsP'.2.2.1, hsP'_pure, hP'_ev,
        hBP'_lt_P', linearInYZ_mono hsP'.1 hsBP'.2.2.1 hsBP'_lin,
        (hsP'.1.evalWire_eq hsBP'.2.2.1 ι xyz_ax).trans hBP'_ev,
        ?_, ?_⟩
      · change s_P'.1.gates.length ≤ b₀.gates.length + 13 * (k + 1)
        rw [hlen_step, Nat.mul_succ, ← Nat.add_assoc]
        exact Nat.add_le_add_right hprev_len 13
      · change (prev.2.2.2 ++ [HoleEntry.mk wP s_y.2 s_by.2]).length = k + 1
        rw [List.length_append, List.length_singleton, hlen_es]
      · intro j hj
        have hp_by_P' : s_by.1.IsPrefix s_P'.1 :=
          hsy.1.trans (hs1mx.1.trans (hs1mx2.1.trans (hstBP.1.trans (hsBP'.1.trans hsP'.1))))
        have hp_y_P' : s_y.1.IsPrefix s_P'.1 := hp_y_BP'.trans hsP'.1
        by_cases hjk : j < k
        · have hge : (prev.2.2.2 ++ [HoleEntry.mk wP s_y.2 s_by.2]).getD j defaultHoleEntry =
              prev.2.2.2.getD j defaultHoleEntry :=
            list_getD_append_left (hlen_es ▸ hjk)
          change HoleEntryValid n i ⟨j, Nat.lt_of_lt_of_le hj hk⟩ ι x s_P'.1
            ((prev.2.2.2 ++ [HoleEntry.mk wP s_y.2 s_by.2]).getD j defaultHoleEntry)
          rw [hge]
          exact holeEntryValid_mono hp_step (hprev_holes j hjk)
        · have hjeq : j = k := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.not_lt.mp hjk)
          subst hjeq
          have hge : (prev.2.2.2 ++ [HoleEntry.mk wP s_y.2 s_by.2]).getD j defaultHoleEntry =
              HoleEntry.mk wP s_y.2 s_by.2 :=
            hlen_es ▸ list_getD_append_singleton_self
          change HoleEntryValid n i ⟨j, hk_lt⟩ ι x s_P'.1
            ((prev.2.2.2 ++ [HoleEntry.mk wP s_y.2 s_by.2]).getD j defaultHoleEntry)
          rw [hge]
          exact
            { wP_lt := Nat.lt_of_lt_of_le hwP_lt hp_step.length_le
              wP_pure := pureInX_mono hp_step hwP_lt hwP_pure
              wP_ev := (hp_step.evalWire_eq hwP_lt ι xyz_ax).trans hwP_ev
              wy_lt := Nat.lt_of_lt_of_le hsy.2.2.1 hp_y_P'.length_le
              wy_pure := pureInX_mono hp_y_P' hsy.2.2.1 hsy_pure
              wy_ev := (hp_y_P'.evalWire_eq hsy.2.2.1 ι xyz_ax).trans hy_ev
              wby_lt := Nat.lt_of_lt_of_le hsby.2.2.1 hp_by_P'.length_le
              wby_lin := linearInYZ_mono hp_by_P' hsby.2.2.1 hsby_lin
              wby_ev := (hp_by_P'.evalWire_eq hsby.2.2.1 ι xyz_ax).trans hby_ev }

private def emitAllPigeonRows (n : Nat) (b : PHPBuilder n) :
    List (Fin (n + 1)) → PHPBuilder n × List (Fin (n + 1) × List HoleEntry)
  | [] => (b, [])
  | i :: is =>
      let r := emitPigeonRow n i b n
      let rest := emitAllPigeonRows n r.1 is
      (rest.1, (i, r.2.2.2) :: rest.2)

private theorem emitAllPigeonRows_spec {S : Type} [CommRing S] (n : Nat)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let N := (n + 1) * n
    ∀ (pigs : List (Fin (n + 1))) {b : PHPBuilder n},
      b.Seeded → 3 + N ≤ b.gates.length →
      (∀ u : Fin N, PureInX b (3 + u.val) ∧
        (∀ xyz, b.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩)) →
      let res := emitAllPigeonRows n b pigs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + pigs.length * (13 * n) ∧
      res.2.map Prod.fst = pigs ∧
      (∀ pair ∈ res.2, pair.2.length = n ∧
        ∀ j : Fin n, HoleEntryValid n pair.1 j ι x res.1
          (pair.2.getD j.val defaultHoleEntry)) := by
  intro N pigs
  induction pigs with
  | nil =>
      intro b _ _ _
      dsimp only [emitAllPigeonRows]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, rfl, fun _ h => by cases h⟩
  | cons i is ih =>
      intro b hs h3N hpure_base
      have hr := emitPigeonRow_spec n i ι x n (Nat.le_refl n) hs h3N hpure_base
      let r := emitPigeonRow n i b n
      have hrest := ih (hs.mono hr.1) (Nat.le_trans h3N hr.1.length_le)
        (fun u => ⟨pureInX_mono hr.1 (by have := u.isLt; omega) (hpure_base u).1,
          fun xyz => (hr.1.evalWire_eq (by have := u.isLt; omega) ι xyz).trans
            ((hpure_base u).2 xyz)⟩)
      dsimp only [emitAllPigeonRows]
      refine ⟨hr.1.trans hrest.1, ?_, by simp [hrest.2.2.1], ?_⟩
      · have h1 : r.1.gates.length ≤ b.gates.length + 13 * n := hr.2.1
        have h2 : (emitAllPigeonRows n r.1 is).1.gates.length ≤
            r.1.gates.length + is.length * (13 * n) := hrest.2.1
        have hm : (i :: is).length * (13 * n) = is.length * (13 * n) + 13 * n := by
          simp only [List.length_cons]; ring
        change (emitAllPigeonRows n r.1 is).1.gates.length ≤ _
        rw [hm]; omega
      · intro pair hpair
        rcases List.mem_cons.mp hpair with rfl | hmem
        · refine ⟨hr.2.2.2.2.2.2.2.2.1, fun j => ?_⟩
          exact holeEntryValid_mono hrest.1 (hr.2.2.2.2.2.2.2.2.2 j.val j.isLt)
        · exact hrest.2.2.2 pair hmem

private def emitInjCrossTerms (n : Nat) (j : Fin n) (i₂ : Fin (n + 1)) (wP₂ : Nat)
    (b : PHPBuilder n) : List (Fin (n + 1) × HoleEntry) → PHPBuilder n × List Nat
  | [] => (b, [])
  | (i₁, e₁) :: rest =>
      let s_pp := b.emitMul e₁.wP wP₂
      let s_y := emitCNFClauseY Rat (phpCNF n) s_pp.1 (phpInjectivityClause n i₁ i₂ j)
      let s_t := s_y.1.emitMul s_pp.2 s_y.2
      let tl := emitInjCrossTerms n j i₂ wP₂ s_t.1 rest
      (tl.1, s_t.2 :: tl.2)

private theorem emitInjCrossTerms_spec {S : Type} [CommRing S] (n : Nat) (j : Fin n)
    (i₂ : Fin (n + 1)) (wP₂ : Nat) (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (prevPigs : List (Fin (n + 1) × HoleEntry)) {b : PHPBuilder n},
      b.Seeded → wP₂ < b.gates.length → PureInX b wP₂ →
      b.evalWire ι xyz_ax wP₂ = phpRowIndVal n i₂ x j.val →
      (∀ p ∈ prevPigs, p.1.val < i₂.val ∧ HoleEntryValid n p.1 j ι x b p.2) →
      let res := emitInjCrossTerms n j i₂ wP₂ b prevPigs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * prevPigs.length ∧
      res.2.length = prevPigs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ w ∈ res.2, LinearInYZ res.1 w) ∧
      (res.2.map (res.1.evalWire ι xyz_ax)).sum =
        ((prevPigs.map fun p => phpFirstHoleVal n p.1 x j).sum) * phpFirstHoleVal n i₂ x j := by
  intro xyz_ax prevPigs
  induction prevPigs with
  | nil =>
      intro b _ _ _ _ _
      dsimp only [emitInjCrossTerms]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, rfl,
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.map_nil, List.sum_nil, zero_mul]⟩
  | cons p rest ih =>
      rcases p with ⟨i₁, e₁⟩
      intro b hs hwP₂_lt hwP₂_pure hwP₂_ev hprev
      have hp1 := hprev (i₁, e₁) List.mem_cons_self
      have hlt12 : i₁.val < i₂.val := hp1.1
      have he1 := hp1.2
      dsimp only [emitInjCrossTerms]
      let s_pp := b.emitMul e₁.wP wP₂
      have hspp := b.emitMul_spec e₁.wP wP₂ ι xyz_ax
      have hspp_pure : PureInX s_pp.1 s_pp.2 := pureInX_emitMul he1.wP_pure hwP₂_pure
      let s_y := emitCNFClauseY Rat (phpCNF n) s_pp.1 (phpInjectivityClause n i₁ i₂ j)
      have hsy := emitCNFClauseY_spec (phpCNF n) (phpInjectivityClause n i₁ i₂ j)
        (phpInjectivityClause_mem_phpCNF hlt12 j) s_pp.1 ι x
      let s_t := s_y.1.emitMul s_pp.2 s_y.2
      have hst := s_y.1.emitMul_spec s_pp.2 s_y.2 ι xyz_ax
      have hst_lin : LinearInYZ s_t.1 s_t.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono hsy.1 hspp.2.2.1 hspp_pure) hsy.2.2.2.1
      have hp_step : b.IsPrefix s_t.1 := hspp.1.trans (hsy.1.trans hst.1)
      have hst_ev : s_t.1.evalWire ι xyz_ax s_t.2 =
          phpFirstHoleVal n i₁ x j * phpFirstHoleVal n i₂ x j := by
        rw [hst.2.2.2.1, hsy.1.evalWire_eq hspp.2.2.1, hspp.2.2.2.1, he1.wP_ev, hwP₂_ev,
          hsy.2.2.2.2, evalHom_clauseToCircuit]
        simp only [phpInjectivityClause, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, Bool.false_eq_true, ↓reduceIte, phpFirstHoleVal]
        ring
      have hih := ih (hs.mono hp_step) (Nat.lt_of_lt_of_le hwP₂_lt hp_step.length_le)
        (pureInX_mono hp_step hwP₂_lt hwP₂_pure)
        ((hp_step.evalWire_eq hwP₂_lt ι xyz_ax).trans hwP₂_ev)
        (fun q hq =>
          let hq0 := hprev q (List.mem_cons_of_mem _ hq)
          ⟨hq0.1, holeEntryValid_mono hp_step hq0.2⟩)
      refine ⟨hp_step.trans hih.1, ?_, ?_, ?_, ?_, ?_⟩
      · change (emitInjCrossTerms n j i₂ wP₂ s_t.1 rest).1.gates.length ≤
          b.gates.length + 3 * ((i₁, e₁) :: rest).length
        have hl1 : s_y.1.gates.length ≤ s_pp.1.gates.length + 1 := hsy.2.1
        have hl2 : (emitInjCrossTerms n j i₂ wP₂ s_t.1 rest).1.gates.length ≤
            s_t.1.gates.length + 3 * rest.length := hih.2.1
        have hst_l : s_t.1.gates.length = s_y.1.gates.length + 1 := hst.2.1
        have hspp_l : s_pp.1.gates.length = b.gates.length + 1 := hspp.2.1
        have h3r : 3 * (rest.length + 1) = 3 * rest.length + 3 := by ring
        simp only [List.length_cons]; omega
      · exact congrArg (· + 1) hih.2.2.1
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hst.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hr
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact linearInYZ_mono hih.1 hst.2.2.1 hst_lin
        · exact hih.2.2.2.2.1 w hr
      · rw [List.map_cons, List.sum_cons, hih.1.evalWire_eq hst.2.2.1, hst_ev,
          hih.2.2.2.2.2, List.map_cons, List.sum_cons, add_mul]

private def emitColAccum (n : Nat) (j : Fin n) (b : PHPBuilder n)
    (prevPigs : List (Fin (n + 1) × HoleEntry)) (wS wD : Nat) :
    List (Fin (n + 1) × HoleEntry) → PHPBuilder n × Nat × Nat
  | [] => (b, wS, wD)
  | (i₂, e₂) :: rem =>
      let s_cr := emitInjCrossTerms n j i₂ e₂.wP b prevPigs
      let s_csum := s_cr.1.emitSum s_cr.2
      let s_2c := s_csum.1.emitAdd s_csum.2 s_csum.2
      let s_d1 := s_2c.1.emitAdd wD e₂.wby
      let s_D' := s_d1.1.emitAdd s_d1.2 s_2c.2
      let s_S' := s_D'.1.emitAdd wS e₂.wy
      emitColAccum n j s_S'.1 (prevPigs ++ [(i₂, e₂)]) s_S'.2 s_D'.2 rem

private theorem colAccum_step_alg {S : Type} [CommRing S] (a b : S) :
    (a ^ 2 - a) + (b ^ 2 - b) + (a * b + a * b) = (a + b) ^ 2 - (a + b) := by ring

private theorem emitColAccum_spec {S : Type} [CommRing S] (n : Nat) (j : Fin n)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (rem prevPigs : List (Fin (n + 1) × HoleEntry)) {b : PHPBuilder n} {wS wD : Nat},
      b.Seeded →
      wS < b.gates.length → PureInX b wS →
      b.evalWire ι xyz_ax wS = (prevPigs.map fun p => phpFirstHoleVal n p.1 x j).sum →
      wD < b.gates.length → LinearInYZ b wD →
      b.evalWire ι xyz_ax wD =
        ((prevPigs.map fun p => phpFirstHoleVal n p.1 x j).sum) ^ 2 -
          (prevPigs.map fun p => phpFirstHoleVal n p.1 x j).sum →
      (∀ p ∈ prevPigs, HoleEntryValid n p.1 j ι x b p.2) →
      (∀ q ∈ rem, HoleEntryValid n q.1 j ι x b q.2) →
      ((∀ p ∈ prevPigs, ∀ q ∈ rem, p.1.val < q.1.val) ∧
        List.Pairwise (fun q₁ q₂ => q₁.1.val < q₂.1.val) rem) →
      let res := emitColAccum n j b prevPigs wS wD rem
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤
        b.gates.length + rem.length * (4 * (prevPigs.length + rem.length) + 5) ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.1.evalWire ι xyz_ax res.2.1 =
        (((prevPigs ++ rem).map fun p => phpFirstHoleVal n p.1 x j).sum) ∧
      res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
      res.1.evalWire ι xyz_ax res.2.2 =
        (((prevPigs ++ rem).map fun p => phpFirstHoleVal n p.1 x j).sum) ^ 2 -
          (((prevPigs ++ rem).map fun p => phpFirstHoleVal n p.1 x j).sum) := by
  intro xyz_ax rem
  induction rem with
  | nil =>
      intro prevPigs b wS wD _ hwS_lt hwS_pure hwS_ev hwD_lt hwD_lin hwD_ev _ _ _
      dsimp only [emitColAccum]
      rw [List.append_nil]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hwS_lt, hwS_pure, hwS_ev,
        hwD_lt, hwD_lin, hwD_ev⟩
  | cons q rem ih =>
      rcases q with ⟨i₂, e₂⟩
      intro prevPigs b wS wD hs hwS_lt hwS_pure hwS_ev hwD_lt hwD_lin hwD_ev hprev_ok hrem_ok hord
      have he2 := hrem_ok (i₂, e₂) List.mem_cons_self
      have hpw_cons := List.pairwise_cons.mp hord.2
      dsimp only [emitColAccum]
      let s_cr := emitInjCrossTerms n j i₂ e₂.wP b prevPigs
      have hscr := emitInjCrossTerms_spec n j i₂ e₂.wP ι x prevPigs hs
        he2.wP_lt he2.wP_pure he2.wP_ev
        (fun p hp => ⟨hord.1 p hp (i₂, e₂) List.mem_cons_self, hprev_ok p hp⟩)
      have hs_cr : s_cr.1.Seeded := hs.mono hscr.1
      let s_csum := s_cr.1.emitSum s_cr.2
      have hscsum := s_cr.1.emitSum_spec s_cr.2 hs_cr hscr.2.2.2.1 ι xyz_ax
      have hscsum_lin : LinearInYZ s_csum.1 s_csum.2 :=
        linearInYZ_emitSum hs_cr s_cr.2 hscr.2.2.2.1 hscr.2.2.2.2.1
      let s_2c := s_csum.1.emitAdd s_csum.2 s_csum.2
      have hs2c := s_csum.1.emitAdd_spec s_csum.2 s_csum.2 ι xyz_ax
      have hs2c_lin : LinearInYZ s_2c.1 s_2c.2 := linearInYZ_emitAdd hscsum_lin hscsum_lin
      have hp_b_2c : b.IsPrefix s_2c.1 := hscr.1.trans (hscsum.1.trans hs2c.1)
      let s_d1 := s_2c.1.emitAdd wD e₂.wby
      have hsd1 := s_2c.1.emitAdd_spec wD e₂.wby ι xyz_ax
      have hsd1_lin : LinearInYZ s_d1.1 s_d1.2 :=
        linearInYZ_emitAdd (linearInYZ_mono hp_b_2c hwD_lt hwD_lin)
          (linearInYZ_mono hp_b_2c he2.wby_lt he2.wby_lin)
      let s_D' := s_d1.1.emitAdd s_d1.2 s_2c.2
      have hsD' := s_d1.1.emitAdd_spec s_d1.2 s_2c.2 ι xyz_ax
      have hsD'_lin : LinearInYZ s_D'.1 s_D'.2 :=
        linearInYZ_emitAdd hsd1_lin (linearInYZ_mono hsd1.1 hs2c.2.2.1 hs2c_lin)
      have hp_b_D' : b.IsPrefix s_D'.1 := hp_b_2c.trans (hsd1.1.trans hsD'.1)
      let s_S' := s_D'.1.emitAdd wS e₂.wy
      have hsS' := s_D'.1.emitAdd_spec wS e₂.wy ι xyz_ax
      have hsS'_pure : PureInX s_S'.1 s_S'.2 :=
        pureInX_emitAdd (pureInX_mono hp_b_D' hwS_lt hwS_pure)
          (pureInX_mono hp_b_D' he2.wy_lt he2.wy_pure)
      have hp_step : b.IsPrefix s_S'.1 := hp_b_D'.trans hsS'.1
      have hS'_ev : s_S'.1.evalWire ι xyz_ax s_S'.2 =
          (((prevPigs ++ [(i₂, e₂)]).map fun p => phpFirstHoleVal n p.1 x j).sum) := by
        rw [hsS'.2.2.2.1, hp_b_D'.evalWire_eq hwS_lt, hwS_ev,
          hp_b_D'.evalWire_eq he2.wy_lt, he2.wy_ev,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hD'_ev : s_S'.1.evalWire ι xyz_ax s_D'.2 =
          (((prevPigs ++ [(i₂, e₂)]).map fun p => phpFirstHoleVal n p.1 x j).sum) ^ 2 -
            (((prevPigs ++ [(i₂, e₂)]).map fun p => phpFirstHoleVal n p.1 x j).sum) := by
        rw [hsS'.1.evalWire_eq hsD'.2.2.1, hsD'.2.2.2.1, hsd1.2.2.2.1,
          hp_b_2c.evalWire_eq hwD_lt, hwD_ev, hp_b_2c.evalWire_eq he2.wby_lt,
          he2.wby_ev, hsd1.1.evalWire_eq hs2c.2.2.1, hs2c.2.2.2.1,
          hscsum.2.2.2.1, hscr.2.2.2.2.2,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact colAccum_step_alg _ _
      have hlen_step : s_S'.1.gates.length ≤ b.gates.length + 4 * prevPigs.length + 5 := by
        have hl1 : s_cr.1.gates.length ≤ b.gates.length + 3 * prevPigs.length := hscr.2.1
        have hl2 : s_csum.1.gates.length = s_cr.1.gates.length + prevPigs.length := by
          rw [hscsum.2.1, hscr.2.2.1]
        have hl3 : s_S'.1.gates.length = s_csum.1.gates.length + 4 := by
          change (s_D'.1.emitAdd wS e₂.wy).1.gates.length = _
          rw [hsS'.2.1, hsD'.2.1, hsd1.2.1, hs2c.2.1]
        omega
      have hih := ih (prevPigs ++ [(i₂, e₂)]) (hs.mono hp_step)
        hsS'.2.2.1 hsS'_pure hS'_ev
        (Nat.lt_of_lt_of_le hsD'.2.2.1 hsS'.1.length_le)
        (linearInYZ_mono hsS'.1 hsD'.2.2.1 hsD'_lin) hD'_ev
        (fun p hp => by
          rcases List.mem_append.mp hp with hp0 | hp1
          · exact holeEntryValid_mono hp_step (hprev_ok p hp0)
          · obtain rfl := List.mem_singleton.mp hp1
            exact holeEntryValid_mono hp_step he2)
        (fun q hq => holeEntryValid_mono hp_step (hrem_ok q (List.mem_cons_of_mem _ hq)))
        ⟨fun p hp q hq => by
          rcases List.mem_append.mp hp with hp0 | hp1
          · exact hord.1 p hp0 q (List.mem_cons_of_mem _ hq)
          · obtain rfl := List.mem_singleton.mp hp1
            exact hpw_cons.1 q hq,
         hpw_cons.2⟩
      have happ_assoc : prevPigs ++ [(i₂, e₂)] ++ rem = prevPigs ++ ((i₂, e₂) :: rem) := by
        simp [List.append_assoc]
      rw [happ_assoc] at hih
      refine ⟨hp_step.trans hih.1, ?_, hih.2.2⟩
      have hl_ih : (emitColAccum n j s_S'.1 (prevPigs ++ [(i₂, e₂)]) s_S'.2 s_D'.2 rem).1.gates.length ≤
          s_S'.1.gates.length + rem.length * (4 * (prevPigs.length + 1 + rem.length) + 5) := by
        simpa only [List.length_append, List.length_singleton] using hih.2.1
      change (emitColAccum n j s_S'.1 (prevPigs ++ [(i₂, e₂)]) s_S'.2 s_D'.2 rem).1.gates.length ≤
        b.gates.length + ((i₂, e₂) :: rem).length *
          (4 * (prevPigs.length + ((i₂, e₂) :: rem).length) + 5)
      simp only [List.length_cons]
      have hbound : 4 * prevPigs.length + 5 +
          rem.length * (4 * (prevPigs.length + 1 + rem.length) + 5) ≤
          (rem.length + 1) * (4 * (prevPigs.length + (rem.length + 1)) + 5) := by
        have heq : (rem.length + 1) * (4 * (prevPigs.length + (rem.length + 1)) + 5) =
            rem.length * (4 * (prevPigs.length + 1 + rem.length) + 5) +
            4 * prevPigs.length + 4 * rem.length + 9 := by ring
        omega
      omega

private def emitModIdemp (n : Nat) (wT wS wD : Nat) (b : PHPBuilder n) :
    List Nat → PHPBuilder n × Nat × Nat × Nat
  | [] => (b, 1, 0, 0)
  | r :: rs =>
      let prev := emitModIdemp n wT wS wD b rs
      let b₁ := prev.1
      let wu := prev.2.1
      let wv := prev.2.2.1
      let we := prev.2.2.2
      let s_r := b₁.emitConst (r : Rat)
      let s_A := s_r.1.emitSub wT s_r.2
      let s_A1 := s_A.1.emitAdd s_A.2 1
      let s_AS := s_A1.1.emitAdd s_A.2 wS
      let s_u' := s_AS.1.emitMul wu s_A.2
      let s_vA1 := s_u'.1.emitMul wv s_A1.2
      let s_v' := s_vA1.1.emitAdd wu s_vA1.2
      let s_vD := s_v'.1.emitMul wv wD
      let s_ASe := s_vD.1.emitMul s_AS.2 we
      let s_e' := s_ASe.1.emitAdd s_vD.2 s_ASe.2
      (s_e'.1, s_u'.2, s_v'.2, s_e'.2)

private theorem modIdemp_step_alg₁ {S : Type} [CommRing S] (t r u v : S) :
    u * (t - r) + (u + v * (t - r + 1)) = (t - r + 1) * (u + v) := by ring

private theorem modIdemp_step_alg₂ {S : Type} [CommRing S] (t r sv u v e : S) :
    u * (t - r) + (u + v * (t - r + 1)) * sv + (v * (sv ^ 2 - sv) + (t - r + sv) * e) =
      (t - r + sv) * (u + v * sv + e) := by ring

private theorem emitModIdemp_spec {S : Type} [CommRing S] (n : Nat)
    (wT wS wD : Nat) (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (rs : List Nat) {b : PHPBuilder n}, b.Seeded →
      wT < b.gates.length → PureInX b wT →
      wS < b.gates.length → PureInX b wS →
      wD < b.gates.length → LinearInYZ b wD →
      b.evalWire ι xyz_ax wD = (b.evalWire ι xyz_ax wS) ^ 2 - b.evalWire ι xyz_ax wS →
      let res := emitModIdemp n wT wS wD b rs
      let T := b.evalWire ι xyz_ax wT
      let Sv := b.evalWire ι xyz_ax wS
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 11 * rs.length ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.2.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.2.1 ∧
      res.2.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2.2 ∧
      res.1.evalWire ι xyz_ax res.2.1 = (rs.map (fun r : Nat => T - Nat.cast r)).prod ∧
      res.1.evalWire ι xyz_ax res.2.1 + res.1.evalWire ι xyz_ax res.2.2.1 =
        (rs.map (fun r : Nat => T - Nat.cast r + 1)).prod ∧
      res.1.evalWire ι xyz_ax res.2.1 + res.1.evalWire ι xyz_ax res.2.2.1 * Sv +
        res.1.evalWire ι xyz_ax res.2.2.2 =
        (rs.map (fun r : Nat => T - Nat.cast r + Sv)).prod := by
  intro xyz_ax rs
  induction rs with
  | nil =>
      intro b hs _ _ _ _ _ _ _
      have h3 := seeded_three_le hs
      dsimp only [emitModIdemp]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega,
        (pureInX_const012 hs).2.1, by omega, (pureInX_const012 hs).1,
        by omega, linearInYZ_zero hs, ?_, ?_, ?_⟩
      · simp only [List.map_nil, List.prod_nil, (hs.base_wires ι xyz_ax).2.2.1]
      · simp only [List.map_nil, List.prod_nil, (hs.base_wires ι xyz_ax).2.2.1,
          (hs.base_wires ι xyz_ax).2.1, add_zero]
      · simp only [List.map_nil, List.prod_nil, (hs.base_wires ι xyz_ax).2.2.1,
          (hs.base_wires ι xyz_ax).2.1, zero_mul, add_zero]
  | cons r rs ih =>
      intro b hs hwT_lt hwT_pure hwS_lt hwS_pure hwD_lt hwD_lin hwD_ev
      have hprev := ih hs hwT_lt hwT_pure hwS_lt hwS_pure hwD_lt hwD_lin hwD_ev
      let prev := emitModIdemp n wT wS wD b rs
      have hp₀ : b.IsPrefix prev.1 := hprev.1
      have hs₁ : prev.1.Seeded := hs.mono hp₀
      let wu := prev.2.1
      let wv := prev.2.2.1
      let we := prev.2.2.2
      have hwu_lt : wu < prev.1.gates.length := hprev.2.2.1
      have hwu_pure : PureInX prev.1 wu := hprev.2.2.2.1
      have hwv_lt : wv < prev.1.gates.length := hprev.2.2.2.2.1
      have hwv_pure : PureInX prev.1 wv := hprev.2.2.2.2.2.1
      have hwe_lt : we < prev.1.gates.length := hprev.2.2.2.2.2.2.1
      have hwe_lin : LinearInYZ prev.1 we := hprev.2.2.2.2.2.2.2.1
      dsimp only [emitModIdemp]
      let s_r := prev.1.emitConst (r : Rat)
      have hsr := prev.1.emitConst_spec (r : Rat) ι xyz_ax
      have hsr_pure : PureInX s_r.1 s_r.2 := pureInX_emitConst prev.1 (r : Rat)
      let s_A := s_r.1.emitSub wT s_r.2
      have hwT_sr : wT < s_r.1.gates.length :=
        Nat.lt_of_lt_of_le hwT_lt (hp₀.trans hsr.1).length_le
      have hsA := s_r.1.emitSub_spec (hs₁.mono hsr.1) hwT_sr s_r.2 ι xyz_ax
      have hsA_pure : PureInX s_A.1 s_A.2 :=
        pureInX_emitSub (hs₁.mono hsr.1) hwT_sr
          (pureInX_mono (hp₀.trans hsr.1) hwT_lt hwT_pure) hsr_pure
      let s_A1 := s_A.1.emitAdd s_A.2 1
      have hsA1 := s_A.1.emitAdd_spec s_A.2 1 ι xyz_ax
      have hsA1_pure : PureInX s_A1.1 s_A1.2 :=
        pureInX_emitAdd hsA_pure (pureInX_const012 (hs₁.mono (hsr.1.trans hsA.1))).2.1
      let s_AS := s_A1.1.emitAdd s_A.2 wS
      have hsAS := s_A1.1.emitAdd_spec s_A.2 wS ι xyz_ax
      have hp_p_A1 : prev.1.IsPrefix s_A1.1 := hsr.1.trans (hsA.1.trans hsA1.1)
      have hsAS_pure : PureInX s_AS.1 s_AS.2 :=
        pureInX_emitAdd (pureInX_mono hsA1.1 hsA.2.2.1 hsA_pure)
          (pureInX_mono (hp₀.trans hp_p_A1) hwS_lt hwS_pure)
      have hp_p_AS : prev.1.IsPrefix s_AS.1 := hp_p_A1.trans hsAS.1
      let s_u' := s_AS.1.emitMul wu s_A.2
      have hsu' := s_AS.1.emitMul_spec wu s_A.2 ι xyz_ax
      have hsu'_pure : PureInX s_u'.1 s_u'.2 :=
        pureInX_emitMul (pureInX_mono hp_p_AS hwu_lt hwu_pure)
          (pureInX_mono (hsA1.1.trans hsAS.1) hsA.2.2.1 hsA_pure)
      let s_vA1 := s_u'.1.emitMul wv s_A1.2
      have hsvA1 := s_u'.1.emitMul_spec wv s_A1.2 ι xyz_ax
      have hsvA1_pure : PureInX s_vA1.1 s_vA1.2 :=
        pureInX_emitMul (pureInX_mono (hp_p_AS.trans hsu'.1) hwv_lt hwv_pure)
          (pureInX_mono (hsAS.1.trans hsu'.1) hsA1.2.2.1 hsA1_pure)
      let s_v' := s_vA1.1.emitAdd wu s_vA1.2
      have hsv' := s_vA1.1.emitAdd_spec wu s_vA1.2 ι xyz_ax
      have hp_p_vA1 : prev.1.IsPrefix s_vA1.1 := hp_p_AS.trans (hsu'.1.trans hsvA1.1)
      have hsv'_pure : PureInX s_v'.1 s_v'.2 :=
        pureInX_emitAdd (pureInX_mono hp_p_vA1 hwu_lt hwu_pure) hsvA1_pure
      have hp_p_v' : prev.1.IsPrefix s_v'.1 := hp_p_vA1.trans hsv'.1
      let s_vD := s_v'.1.emitMul wv wD
      have hsvD := s_v'.1.emitMul_spec wv wD ι xyz_ax
      have hsvD_lin : LinearInYZ s_vD.1 s_vD.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono hp_p_v' hwv_lt hwv_pure)
          (linearInYZ_mono (hp₀.trans hp_p_v') hwD_lt hwD_lin)
      let s_ASe := s_vD.1.emitMul s_AS.2 we
      have hsASe := s_vD.1.emitMul_spec s_AS.2 we ι xyz_ax
      have hp_AS_vD : s_AS.1.IsPrefix s_vD.1 :=
        hsu'.1.trans (hsvA1.1.trans (hsv'.1.trans hsvD.1))
      have hsASe_lin : LinearInYZ s_ASe.1 s_ASe.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono hp_AS_vD hsAS.2.2.1 hsAS_pure)
          (linearInYZ_mono (hp_p_v'.trans hsvD.1) hwe_lt hwe_lin)
      let s_e' := s_ASe.1.emitAdd s_vD.2 s_ASe.2
      have hse' := s_ASe.1.emitAdd_spec s_vD.2 s_ASe.2 ι xyz_ax
      have hse'_lin : LinearInYZ s_e'.1 s_e'.2 :=
        linearInYZ_emitAdd (linearInYZ_mono hsASe.1 hsvD.2.2.1 hsvD_lin) hsASe_lin
      have hp_step : prev.1.IsPrefix s_e'.1 :=
        hp_p_v'.trans (hsvD.1.trans (hsASe.1.trans hse'.1))
      have hp_u'_e' : s_u'.1.IsPrefix s_e'.1 :=
        hsvA1.1.trans (hsv'.1.trans (hsvD.1.trans (hsASe.1.trans hse'.1)))
      have hp_v'_e' : s_v'.1.IsPrefix s_e'.1 :=
        hsvD.1.trans (hsASe.1.trans hse'.1)
      let T := b.evalWire ι xyz_ax wT
      let Sv := b.evalWire ι xyz_ax wS
      have hA_ev : s_A.1.evalWire ι xyz_ax s_A.2 = T - Nat.cast r := by
        rw [hsA.2.2.2.1, (hp₀.trans hsr.1).evalWire_eq hwT_lt, hsr.2.2.2.1, map_natCast]
      have hA1_ev : s_A1.1.evalWire ι xyz_ax s_A1.2 = T - Nat.cast r + 1 := by
        rw [hsA1.2.2.2.1, hA_ev, ((hs₁.mono (hsr.1.trans hsA.1)).base_wires ι xyz_ax).2.2.1]
      have hAS_ev : s_AS.1.evalWire ι xyz_ax s_AS.2 = T - Nat.cast r + Sv := by
        rw [hsAS.2.2.2.1, hsA1.1.evalWire_eq hsA.2.2.1, hA_ev,
          (hp₀.trans hp_p_A1).evalWire_eq hwS_lt]
      have hu'_ev : s_e'.1.evalWire ι xyz_ax s_u'.2 =
          prev.1.evalWire ι xyz_ax wu * (T - Nat.cast r) := by
        rw [hp_u'_e'.evalWire_eq hsu'.2.2.1, hsu'.2.2.2.1, hp_p_AS.evalWire_eq hwu_lt,
          (hsA1.1.trans hsAS.1).evalWire_eq hsA.2.2.1, hA_ev]
      have hv'_ev : s_e'.1.evalWire ι xyz_ax s_v'.2 =
          prev.1.evalWire ι xyz_ax wu + prev.1.evalWire ι xyz_ax wv * (T - Nat.cast r + 1) := by
        rw [hp_v'_e'.evalWire_eq hsv'.2.2.1, hsv'.2.2.2.1, hp_p_vA1.evalWire_eq hwu_lt,
          hsvA1.2.2.2.1, (hp_p_AS.trans hsu'.1).evalWire_eq hwv_lt,
          (hsAS.1.trans hsu'.1).evalWire_eq hsA1.2.2.1, hA1_ev]
      have he'_ev : s_e'.1.evalWire ι xyz_ax s_e'.2 =
          prev.1.evalWire ι xyz_ax wv * (Sv ^ 2 - Sv) +
            (T - Nat.cast r + Sv) * prev.1.evalWire ι xyz_ax we := by
        rw [hse'.2.2.2.1, hsASe.1.evalWire_eq hsvD.2.2.1, hsvD.2.2.2.1,
          hp_p_v'.evalWire_eq hwv_lt, (hp₀.trans hp_p_v').evalWire_eq hwD_lt, hwD_ev,
          hsASe.2.2.2.1, hp_AS_vD.evalWire_eq hsAS.2.2.1, hAS_ev,
          (hp_p_v'.trans hsvD.1).evalWire_eq hwe_lt]
      have hlen_step : s_e'.1.gates.length ≤ prev.1.gates.length + 11 := by
        change (s_ASe.1.emitAdd s_vD.2 s_ASe.2).1.gates.length ≤ _
        rw [hse'.2.1, hsASe.2.1, hsvD.2.1, hsv'.2.1, hsvA1.2.1, hsu'.2.1, hsAS.2.1,
          hsA1.2.1, hsA.2.1, hsr.2.1]
      have hpl : prev.1.gates.length ≤ b.gates.length + 11 * rs.length := hprev.2.1
      refine ⟨hp₀.trans hp_step, ?_,
        Nat.lt_of_lt_of_le hsu'.2.2.1 hp_u'_e'.length_le,
        pureInX_mono hp_u'_e' hsu'.2.2.1 hsu'_pure,
        Nat.lt_of_lt_of_le hsv'.2.2.1 hp_v'_e'.length_le,
        pureInX_mono hp_v'_e' hsv'.2.2.1 hsv'_pure,
        hse'.2.2.1, hse'_lin, ?_, ?_, ?_⟩
      · change s_e'.1.gates.length ≤ b.gates.length + 11 * (r :: rs).length
        simp only [List.length_cons]; omega
      · change s_e'.1.evalWire ι xyz_ax s_u'.2 = ((r :: rs).map (fun r : Nat => T - Nat.cast r)).prod
        rw [hu'_ev, hprev.2.2.2.2.2.2.2.2.1, List.map_cons, List.prod_cons, mul_comm]
      · change s_e'.1.evalWire ι xyz_ax s_u'.2 + s_e'.1.evalWire ι xyz_ax s_v'.2 =
          ((r :: rs).map (fun r : Nat => T - Nat.cast r + 1)).prod
        rw [hu'_ev, hv'_ev, List.map_cons, List.prod_cons, ← hprev.2.2.2.2.2.2.2.2.2.1]
        exact modIdemp_step_alg₁ T (Nat.cast r) _ _
      · change s_e'.1.evalWire ι xyz_ax s_u'.2 + s_e'.1.evalWire ι xyz_ax s_v'.2 * Sv +
          s_e'.1.evalWire ι xyz_ax s_e'.2 =
          ((r :: rs).map (fun r : Nat => T - Nat.cast r + Sv)).prod
        rw [hu'_ev, hv'_ev, he'_ev, List.map_cons, List.prod_cons,
          ← hprev.2.2.2.2.2.2.2.2.2.2]
        exact modIdemp_step_alg₂ T (Nat.cast r) Sv _ _ _

private def fallingFactVal {S : Type} [CommRing S] (t : S) (k : Nat) : S :=
  ((List.range (k + 1)).map (fun r : Nat => t - Nat.cast r)).prod

private theorem fallingFactVal_zero {S : Type} [CommRing S] (t : S) :
    fallingFactVal t 0 = t := by
  simp [fallingFactVal]

private theorem fallingFactVal_succ {S : Type} [CommRing S] (t : S) (k : Nat) :
    fallingFactVal t (k + 1) = fallingFactVal t k * (t - Nat.cast (k + 1)) := by
  unfold fallingFactVal
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

private theorem fallingFactVal_shift_one {S : Type} [CommRing S] (t : S) :
    ∀ k : Nat,
      ((List.range (k + 2)).map (fun r : Nat => t - Nat.cast r + 1)).prod =
        (t + 1) * fallingFactVal t k
  | 0 => by
      have hr2 : List.range 2 = [0, 1] := rfl
      rw [hr2, fallingFactVal_zero]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Nat.cast_zero, Nat.cast_one]
      ring
  | k + 1 => by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, List.range_succ, List.map_append,
        List.prod_append, fallingFactVal_shift_one t k, fallingFactVal_succ]
      simp only [List.map_singleton, List.prod_singleton, Nat.cast_add, Nat.cast_one]
      ring

private theorem fallingFactVal_at_succ_eq_factorial {S : Type} [CommRing S] :
    ∀ n : Nat, fallingFactVal (Nat.cast (n + 1) : S) n = Nat.cast (Nat.factorial (n + 1))
  | 0 => by simp [fallingFactVal]
  | n + 1 => by
      have hshift : fallingFactVal (Nat.cast (n + 1 + 1) : S) (n + 1) =
          (((List.range (n + 2)).map (fun r : Nat => (Nat.cast (n + 1) : S) - Nat.cast r + 1)).prod) := by
        unfold fallingFactVal
        apply congrArg List.prod
        apply List.map_congr_left
        intro r _
        push_cast
        ring
      rw [hshift, fallingFactVal_shift_one, fallingFactVal_at_succ_eq_factorial n,
        Nat.factorial_succ (n + 1)]
      push_cast
      ring

private def emitFallingColumns (n : Nat) (k : Nat) (wT wW : Nat) (b : PHPBuilder n) :
    List (Nat × Nat) → PHPBuilder n × Nat × Nat
  | [] => (b, wT, wW)
  | (wS, wD) :: rest =>
      let m := emitModIdemp n wT wS wD b (List.range (k + 2))
      let s_k1 := m.1.emitConst ((k + 1 : Nat) : Rat)
      let s_Tk1 := s_k1.1.emitSub wT s_k1.2
      let s_k2 := s_Tk1.1.emitConst ((k + 2 : Nat) : Rat)
      let s_k2S := s_k2.1.emitMul s_k2.2 wS
      let s_coef := s_k2S.1.emitAdd s_Tk1.2 s_k2S.2
      let s_cW := s_coef.1.emitMul s_coef.2 wW
      let s_W' := s_cW.1.emitAdd s_cW.2 m.2.2.2
      let s_T' := s_W'.1.emitAdd wT wS
      emitFallingColumns n (k + 1) s_T'.2 s_W'.2 s_T'.1 rest

private theorem falling_mid_eq {S : Type} [CommRing S] (u v t f : S) (k : Nat)
    (hu : u = f * (t - Nat.cast (k + 1))) (huv : u + v = (t + 1) * f) :
    v = (Nat.cast (k + 2) : S) * f := by
  have h1 : v = (u + v) - u := by ring
  rw [h1, huv, hu]; push_cast; ring

private theorem fallingFactVal_add {S : Type} [CommRing S] (t s : S) (k : Nat) :
    ((List.range (k + 2)).map (fun r : Nat => t - Nat.cast r + s)).prod =
      fallingFactVal (t + s) (k + 1) := by
  unfold fallingFactVal
  apply congrArg List.prod; apply List.map_congr_left; intro r _; ring

private theorem falling_step_alg {S : Type} [CommRing S]
    (t sv f mu mv me ff' : S) (k : Nat)
    (hmu : mu = f * (t - Nat.cast (k + 1)))
    (hmv : mv = (Nat.cast (k + 2) : S) * f)
    (hsum : mu + mv * sv + me = ff') :
    (t - Nat.cast (k + 1) + Nat.cast (k + 2) * sv) * f + me = ff' := by
  rw [← hsum, hmu, hmv]; ring

private theorem emitFallingColumns_spec {S : Type} [CommRing S] (n : Nat)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (cols : List (Nat × Nat)) (k : Nat) {b : PHPBuilder n} {wT wW : Nat},
      b.Seeded →
      wT < b.gates.length → PureInX b wT →
      wW < b.gates.length → LinearInYZ b wW →
      b.evalWire ι xyz_ax wW = fallingFactVal (b.evalWire ι xyz_ax wT) k →
      (∀ sd ∈ cols,
        sd.1 < b.gates.length ∧ PureInX b sd.1 ∧
        sd.2 < b.gates.length ∧ LinearInYZ b sd.2 ∧
        b.evalWire ι xyz_ax sd.2 = (b.evalWire ι xyz_ax sd.1) ^ 2 - b.evalWire ι xyz_ax sd.1) →
      let res := emitFallingColumns n k wT wW b cols
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤
        b.gates.length + cols.length * (11 * (k + cols.length + 2) + 9) ∧
      res.2.1 < res.1.gates.length ∧ PureInX res.1 res.2.1 ∧
      res.1.evalWire ι xyz_ax res.2.1 =
        b.evalWire ι xyz_ax wT + (cols.map fun sd => b.evalWire ι xyz_ax sd.1).sum ∧
      res.2.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2.2 ∧
      res.1.evalWire ι xyz_ax res.2.2 =
        fallingFactVal (res.1.evalWire ι xyz_ax res.2.1) (k + cols.length) := by
  intro xyz_ax cols
  induction cols with
  | nil =>
      intro k b wT wW _ hwT_lt hwT_pure hwW_lt hwW_lin hwW_ev _
      dsimp only [emitFallingColumns]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hwT_lt, hwT_pure,
        by simp only [List.map_nil, List.sum_nil, add_zero],
        hwW_lt, hwW_lin, by simpa only [List.length_nil, Nat.add_zero] using hwW_ev⟩
  | cons sd rest ih =>
      rcases sd with ⟨wS, wD⟩
      intro k b wT wW hs hwT_lt hwT_pure hwW_lt hwW_lin hwW_ev hcols
      have hsd := hcols (wS, wD) List.mem_cons_self
      dsimp only [emitFallingColumns]
      let m := emitModIdemp n wT wS wD b (List.range (k + 2))
      have hm := emitModIdemp_spec n wT wS wD ι x (List.range (k + 2)) hs
        hwT_lt hwT_pure hsd.1 hsd.2.1 hsd.2.2.1 hsd.2.2.2.1 hsd.2.2.2.2
      have hs_m : m.1.Seeded := hs.mono hm.1
      let s_k1 := m.1.emitConst ((k + 1 : Nat) : Rat)
      have hsk1 := m.1.emitConst_spec ((k + 1 : Nat) : Rat) ι xyz_ax
      have hsk1_pure : PureInX s_k1.1 s_k1.2 := pureInX_emitConst m.1 _
      have hwT_sk1 : wT < s_k1.1.gates.length :=
        Nat.lt_of_lt_of_le hwT_lt (hm.1.trans hsk1.1).length_le
      let s_Tk1 := s_k1.1.emitSub wT s_k1.2
      have hsTk1 := s_k1.1.emitSub_spec (hs_m.mono hsk1.1) hwT_sk1 s_k1.2 ι xyz_ax
      have hsTk1_pure : PureInX s_Tk1.1 s_Tk1.2 :=
        pureInX_emitSub (hs_m.mono hsk1.1) hwT_sk1
          (pureInX_mono (hm.1.trans hsk1.1) hwT_lt hwT_pure) hsk1_pure
      let s_k2 := s_Tk1.1.emitConst ((k + 2 : Nat) : Rat)
      have hsk2 := s_Tk1.1.emitConst_spec ((k + 2 : Nat) : Rat) ι xyz_ax
      have hsk2_pure : PureInX s_k2.1 s_k2.2 := pureInX_emitConst s_Tk1.1 _
      let s_k2S := s_k2.1.emitMul s_k2.2 wS
      have hsk2S := s_k2.1.emitMul_spec s_k2.2 wS ι xyz_ax
      have hp_b_k2 : b.IsPrefix s_k2.1 := hm.1.trans (hsk1.1.trans (hsTk1.1.trans hsk2.1))
      have hsk2S_pure : PureInX s_k2S.1 s_k2S.2 :=
        pureInX_emitMul hsk2_pure (pureInX_mono hp_b_k2 hsd.1 hsd.2.1)
      let s_coef := s_k2S.1.emitAdd s_Tk1.2 s_k2S.2
      have hscoef := s_k2S.1.emitAdd_spec s_Tk1.2 s_k2S.2 ι xyz_ax
      have hscoef_pure : PureInX s_coef.1 s_coef.2 :=
        pureInX_emitAdd (pureInX_mono (hsk2.1.trans hsk2S.1) hsTk1.2.2.1 hsTk1_pure) hsk2S_pure
      have hp_b_coef : b.IsPrefix s_coef.1 := hp_b_k2.trans (hsk2S.1.trans hscoef.1)
      let s_cW := s_coef.1.emitMul s_coef.2 wW
      have hscW := s_coef.1.emitMul_spec s_coef.2 wW ι xyz_ax
      have hscW_lin : LinearInYZ s_cW.1 s_cW.2 :=
        linearInYZ_emitMul_pure_left hscoef_pure (linearInYZ_mono hp_b_coef hwW_lt hwW_lin)
      let s_W' := s_cW.1.emitAdd s_cW.2 m.2.2.2
      have hsW' := s_cW.1.emitAdd_spec s_cW.2 m.2.2.2 ι xyz_ax
      have hp_m_cW : m.1.IsPrefix s_cW.1 :=
        hsk1.1.trans (hsTk1.1.trans (hsk2.1.trans (hsk2S.1.trans (hscoef.1.trans hscW.1))))
      have hsW'_lin : LinearInYZ s_W'.1 s_W'.2 :=
        linearInYZ_emitAdd hscW_lin (linearInYZ_mono hp_m_cW hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1)
      have hp_b_W' : b.IsPrefix s_W'.1 := hp_b_coef.trans (hscW.1.trans hsW'.1)
      let s_T' := s_W'.1.emitAdd wT wS
      have hsT' := s_W'.1.emitAdd_spec wT wS ι xyz_ax
      have hsT'_pure : PureInX s_T'.1 s_T'.2 :=
        pureInX_emitAdd (pureInX_mono hp_b_W' hwT_lt hwT_pure)
          (pureInX_mono hp_b_W' hsd.1 hsd.2.1)
      have hp_step : b.IsPrefix s_T'.1 := hp_b_W'.trans hsT'.1
      let T := b.evalWire ι xyz_ax wT
      let Sv := b.evalWire ι xyz_ax wS
      have hT'_ev : s_T'.1.evalWire ι xyz_ax s_T'.2 = T + Sv := by
        rw [hsT'.2.2.2.1, hp_b_W'.evalWire_eq hwT_lt, hp_b_W'.evalWire_eq hsd.1]
      have hu_eq : m.1.evalWire ι xyz_ax m.2.1 =
          fallingFactVal T k * (T - Nat.cast (k + 1)) := by
        rw [hm.2.2.2.2.2.2.2.2.1, ← fallingFactVal_succ]; rfl
      have huv_eq : m.1.evalWire ι xyz_ax m.2.1 + m.1.evalWire ι xyz_ax m.2.2.1 =
          (T + 1) * fallingFactVal T k := by
        rw [hm.2.2.2.2.2.2.2.2.2.1, fallingFactVal_shift_one]
      have hv_eq : m.1.evalWire ι xyz_ax m.2.2.1 =
          (Nat.cast (k + 2) : S) * fallingFactVal T k :=
        falling_mid_eq _ _ T (fallingFactVal T k) k hu_eq huv_eq
      have hW'_ev : s_T'.1.evalWire ι xyz_ax s_W'.2 = fallingFactVal (T + Sv) (k + 1) := by
        rw [hsT'.1.evalWire_eq hsW'.2.2.1, hsW'.2.2.2.1, hscW.2.2.2.1,
          hp_b_coef.evalWire_eq hwW_lt, hwW_ev, hp_m_cW.evalWire_eq hm.2.2.2.2.2.2.1,
          hscoef.2.2.2.1, (hsk2.1.trans hsk2S.1).evalWire_eq hsTk1.2.2.1, hsTk1.2.2.2.1,
          (hm.1.trans hsk1.1).evalWire_eq hwT_lt, hsk1.2.2.2.1,
          hsk2S.2.2.2.1, hsk2.2.2.2.1, hp_b_k2.evalWire_eq hsd.1, map_natCast, map_natCast]
        exact falling_step_alg T Sv (fallingFactVal T k)
          (m.1.evalWire ι xyz_ax m.2.1) (m.1.evalWire ι xyz_ax m.2.2.1)
          (m.1.evalWire ι xyz_ax m.2.2.2) (fallingFactVal (T + Sv) (k + 1)) k
          hu_eq hv_eq (hm.2.2.2.2.2.2.2.2.2.2.trans (fallingFactVal_add T Sv k))
      have hlen_step : s_T'.1.gates.length ≤ b.gates.length + 11 * (k + 2) + 9 := by
        have hml : m.1.gates.length ≤ b.gates.length + 11 * (List.range (k + 2)).length := hm.2.1
        rw [List.length_range] at hml
        have hsl : s_T'.1.gates.length ≤ m.1.gates.length + 9 := by
          change (s_W'.1.emitAdd wT wS).1.gates.length ≤ _
          rw [hsT'.2.1, hsW'.2.1, hscW.2.1, hscoef.2.1, hsk2S.2.1, hsk2.2.1,
            hsTk1.2.1, hsk1.2.1]
        omega
      have hih := ih (k + 1) (hs.mono hp_step)
        hsT'.2.2.1 hsT'_pure
        (Nat.lt_of_lt_of_le hsW'.2.2.1 hsT'.1.length_le)
        (linearInYZ_mono hsT'.1 hsW'.2.2.1 hsW'_lin)
        (by rw [hT'_ev]; exact hW'_ev)
        (fun sd' hsd' =>
          let h0 := hcols sd' (List.mem_cons_of_mem _ hsd')
          ⟨Nat.lt_of_lt_of_le h0.1 hp_step.length_le,
           pureInX_mono hp_step h0.1 h0.2.1,
           Nat.lt_of_lt_of_le h0.2.2.1 hp_step.length_le,
           linearInYZ_mono hp_step h0.2.2.1 h0.2.2.2.1,
           by rw [hp_step.evalWire_eq h0.2.2.1, hp_step.evalWire_eq h0.1]; exact h0.2.2.2.2⟩)
      refine ⟨hp_step.trans hih.1, ?_, hih.2.2.1, hih.2.2.2.1, ?_,
        hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, ?_⟩
      · have hlih : (emitFallingColumns n (k + 1) s_T'.2 s_W'.2 s_T'.1 rest).1.gates.length ≤
            s_T'.1.gates.length + rest.length * (11 * (k + 1 + rest.length + 2) + 9) := hih.2.1
        change (emitFallingColumns n (k + 1) s_T'.2 s_W'.2 s_T'.1 rest).1.gates.length ≤
          b.gates.length + ((wS, wD) :: rest).length *
            (11 * (k + ((wS, wD) :: rest).length + 2) + 9)
        simp only [List.length_cons]
        have hbnd : 11 * (k + 2) + 9 + rest.length * (11 * (k + 1 + rest.length + 2) + 9) ≤
            (rest.length + 1) * (11 * (k + (rest.length + 1) + 2) + 9) := by
          have heq : (rest.length + 1) * (11 * (k + (rest.length + 1) + 2) + 9) =
              rest.length * (11 * (k + 1 + rest.length + 2) + 9) +
              11 * (k + 2) + 11 * rest.length + 20 := by ring
          omega
        omega
      · rw [hih.2.2.2.2.1, hT'_ev, List.map_cons, List.sum_cons]
        have hmap_eq : (rest.map fun sd => s_T'.1.evalWire ι xyz_ax sd.1) =
            (rest.map fun sd => b.evalWire ι xyz_ax sd.1) := by
          apply List.map_congr_left; intro sd' hsd'
          exact hp_step.evalWire_eq (hcols sd' (List.mem_cons_of_mem _ hsd')).1 ι xyz_ax
        rw [hmap_eq]; ring
      · rw [hih.2.2.2.2.2.2.2, show k + 1 + rest.length = k + ((wS, wD) :: rest).length by
          rw [List.length_cons]; omega]

private def emitProdDiffTelescope (n : Nat) (A : Nat) (wT wU : Nat) (b : PHPBuilder n) :
    List Nat → PHPBuilder n × Nat × Nat
  | [] => (b, 0, 1)
  | r :: rs =>
      let prev := emitProdDiffTelescope n A wT wU b rs
      let b₁ := prev.1
      let wDel := prev.2.1
      let wPi := prev.2.2
      let s_Ar := b₁.emitConst (((A : Int) - (r : Int) : Int) : Rat)
      let s_t1 := s_Ar.1.emitMul s_Ar.2 wDel
      let s_t2 := s_t1.1.emitMul wPi wU
      let s_Del' := s_t2.1.emitAdd s_t1.2 s_t2.2
      let s_r := s_Del'.1.emitConst (r : Rat)
      let s_Tr := s_r.1.emitSub wT s_r.2
      let s_Pi' := s_Tr.1.emitMul wPi s_Tr.2
      (s_Pi'.1, s_Del'.2, s_Pi'.2)

private theorem telescope_step_alg {S : Type} [CommRing S] (a r t pa pt : S) :
    (a - r) * (pa - pt) + pt * (a - t) = (a - r) * pa - (t - r) * pt := by ring

private theorem emitProdDiffTelescope_spec {S : Type} [CommRing S] (n : Nat) (A : Nat)
    (wT wU : Nat) (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (rs : List Nat) {b : PHPBuilder n}, b.Seeded →
      wT < b.gates.length → PureInX b wT →
      wU < b.gates.length → LinearInYZ b wU →
      b.evalWire ι xyz_ax wU = (Nat.cast A : S) - b.evalWire ι xyz_ax wT →
      let res := emitProdDiffTelescope n A wT wU b rs
      let T := b.evalWire ι xyz_ax wT
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 8 * rs.length ∧
      res.2.1 < res.1.gates.length ∧ LinearInYZ res.1 res.2.1 ∧
      res.2.2 < res.1.gates.length ∧ PureInX res.1 res.2.2 ∧
      res.1.evalWire ι xyz_ax res.2.2 = (rs.map (fun r : Nat => T - Nat.cast r)).prod ∧
      res.1.evalWire ι xyz_ax res.2.1 =
        (rs.map (fun r : Nat => (Nat.cast A : S) - Nat.cast r)).prod -
          (rs.map (fun r : Nat => T - Nat.cast r)).prod := by
  intro xyz_ax rs
  induction rs with
  | nil =>
      intro b hs _ _ _ _ _
      have h3 := seeded_three_le hs
      dsimp only [emitProdDiffTelescope]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega,
        linearInYZ_zero hs, by omega, (pureInX_const012 hs).2.1, ?_, ?_⟩
      · simp only [List.map_nil, List.prod_nil, (hs.base_wires ι xyz_ax).2.2.1]
      · simp only [List.map_nil, List.prod_nil, (hs.base_wires ι xyz_ax).2.1, sub_self]
  | cons r rs ih =>
      intro b hs hwT_lt hwT_pure hwU_lt hwU_lin hwU_ev
      have hprev := ih hs hwT_lt hwT_pure hwU_lt hwU_lin hwU_ev
      let prev := emitProdDiffTelescope n A wT wU b rs
      have hp₀ : b.IsPrefix prev.1 := hprev.1
      have hs₁ : prev.1.Seeded := hs.mono hp₀
      let wDel := prev.2.1
      let wPi := prev.2.2
      dsimp only [emitProdDiffTelescope]
      let cAr : Rat := (((A : Int) - (r : Int) : Int) : Rat)
      let s_Ar := prev.1.emitConst cAr
      have hsAr := prev.1.emitConst_spec cAr ι xyz_ax
      have hsAr_pure : PureInX s_Ar.1 s_Ar.2 := pureInX_emitConst prev.1 cAr
      let s_t1 := s_Ar.1.emitMul s_Ar.2 wDel
      have hst1 := s_Ar.1.emitMul_spec s_Ar.2 wDel ι xyz_ax
      have hst1_lin : LinearInYZ s_t1.1 s_t1.2 :=
        linearInYZ_emitMul_pure_left hsAr_pure
          (linearInYZ_mono hsAr.1 hprev.2.2.1 hprev.2.2.2.1)
      let s_t2 := s_t1.1.emitMul wPi wU
      have hst2 := s_t1.1.emitMul_spec wPi wU ι xyz_ax
      have hp_p_t1 : prev.1.IsPrefix s_t1.1 := hsAr.1.trans hst1.1
      have hst2_lin : LinearInYZ s_t2.1 s_t2.2 :=
        linearInYZ_emitMul_pure_left
          (pureInX_mono hp_p_t1 hprev.2.2.2.2.1 hprev.2.2.2.2.2.1)
          (linearInYZ_mono (hp₀.trans hp_p_t1) hwU_lt hwU_lin)
      let s_Del' := s_t2.1.emitAdd s_t1.2 s_t2.2
      have hsDel' := s_t2.1.emitAdd_spec s_t1.2 s_t2.2 ι xyz_ax
      have hsDel'_lin : LinearInYZ s_Del'.1 s_Del'.2 :=
        linearInYZ_emitAdd (linearInYZ_mono hst2.1 hst1.2.2.1 hst1_lin) hst2_lin
      have hp_p_Del' : prev.1.IsPrefix s_Del'.1 := hp_p_t1.trans (hst2.1.trans hsDel'.1)
      let s_r := s_Del'.1.emitConst (r : Rat)
      have hsr := s_Del'.1.emitConst_spec (r : Rat) ι xyz_ax
      have hsr_pure : PureInX s_r.1 s_r.2 := pureInX_emitConst s_Del'.1 (r : Rat)
      have hwT_sr : wT < s_r.1.gates.length :=
        Nat.lt_of_lt_of_le hwT_lt (hp₀.trans (hp_p_Del'.trans hsr.1)).length_le
      let s_Tr := s_r.1.emitSub wT s_r.2
      have hsTr := s_r.1.emitSub_spec (hs₁.mono (hp_p_Del'.trans hsr.1)) hwT_sr s_r.2 ι xyz_ax
      have hsTr_pure : PureInX s_Tr.1 s_Tr.2 :=
        pureInX_emitSub (hs₁.mono (hp_p_Del'.trans hsr.1)) hwT_sr
          (pureInX_mono (hp₀.trans (hp_p_Del'.trans hsr.1)) hwT_lt hwT_pure) hsr_pure
      let s_Pi' := s_Tr.1.emitMul wPi s_Tr.2
      have hsPi' := s_Tr.1.emitMul_spec wPi s_Tr.2 ι xyz_ax
      have hp_p_Tr : prev.1.IsPrefix s_Tr.1 := hp_p_Del'.trans (hsr.1.trans hsTr.1)
      have hsPi'_pure : PureInX s_Pi'.1 s_Pi'.2 :=
        pureInX_emitMul (pureInX_mono hp_p_Tr hprev.2.2.2.2.1 hprev.2.2.2.2.2.1) hsTr_pure
      have hp_Del'_Pi' : s_Del'.1.IsPrefix s_Pi'.1 := hsr.1.trans (hsTr.1.trans hsPi'.1)
      have hp_step : prev.1.IsPrefix s_Pi'.1 := hp_p_Tr.trans hsPi'.1
      have hcAr_ev : ι cAr = (Nat.cast A : S) - Nat.cast r := by
        dsimp only [cAr]; simp only [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast]
      have hpl : prev.1.gates.length ≤ b.gates.length + 8 * rs.length := hprev.2.1
      have hsl : s_Pi'.1.gates.length ≤ prev.1.gates.length + 8 := by
        change (s_Tr.1.emitMul wPi s_Tr.2).1.gates.length ≤ _
        rw [hsPi'.2.1, hsTr.2.1, hsr.2.1, hsDel'.2.1, hst2.2.1, hst1.2.1, hsAr.2.1]
      let T := b.evalWire ι xyz_ax wT
      refine ⟨hp₀.trans hp_step, ?_,
        Nat.lt_of_lt_of_le hsDel'.2.2.1 hp_Del'_Pi'.length_le,
        linearInYZ_mono hp_Del'_Pi' hsDel'.2.2.1 hsDel'_lin,
        hsPi'.2.2.1, hsPi'_pure, ?_, ?_⟩
      · change s_Pi'.1.gates.length ≤ b.gates.length + 8 * (r :: rs).length
        simp only [List.length_cons]; omega
      · change s_Pi'.1.evalWire ι xyz_ax s_Pi'.2 =
          ((r :: rs).map (fun r : Nat => T - Nat.cast r)).prod
        rw [hsPi'.2.2.2.1, hp_p_Tr.evalWire_eq hprev.2.2.2.2.1, hprev.2.2.2.2.2.2.1,
          hsTr.2.2.2.1, (hp₀.trans (hp_p_Del'.trans hsr.1)).evalWire_eq hwT_lt,
          hsr.2.2.2.1, map_natCast, List.map_cons, List.prod_cons, mul_comm]
      · change s_Pi'.1.evalWire ι xyz_ax s_Del'.2 =
          ((r :: rs).map (fun r : Nat => (Nat.cast A : S) - Nat.cast r)).prod -
            ((r :: rs).map (fun r : Nat => T - Nat.cast r)).prod
        rw [hp_Del'_Pi'.evalWire_eq hsDel'.2.2.1, hsDel'.2.2.2.1,
          hst2.1.evalWire_eq hst1.2.2.1, hst1.2.2.2.1, hsAr.2.2.2.1, hcAr_ev,
          hsAr.1.evalWire_eq hprev.2.2.1, hprev.2.2.2.2.2.2.2,
          hst2.2.2.2.1, hp_p_t1.evalWire_eq hprev.2.2.2.2.1, hprev.2.2.2.2.2.2.1,
          (hp₀.trans hp_p_t1).evalWire_eq hwU_lt, hwU_ev,
          List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        exact telescope_step_alg _ _ _ _ _

private def emitAllColumns (n : Nat) (rows : List (Fin (n + 1) × List HoleEntry))
    (b : PHPBuilder n) : List (Fin n) → PHPBuilder n × List (Nat × Nat)
  | [] => (b, [])
  | j :: js =>
      let colEntries := rows.map fun (i, es) => (i, es.getD j.val defaultHoleEntry)
      let s_col := emitColAccum n j b [] 0 0 colEntries
      let rest := emitAllColumns n rows s_col.1 js
      (rest.1, (s_col.2.1, s_col.2.2) :: rest.2)

private theorem pairwise_lt_of_map_finRange {α : Type} {m : Nat} (f : α → Fin m)
    (xs : List α) (hmap : xs.map f = List.finRange m) :
    List.Pairwise (fun a b => (f a).val < (f b).val) xs := by
  have hfr : List.Pairwise (fun u v : Fin m => u.val < v.val) (List.finRange m) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hpq => by
      simpa only [List.getElem_finRange, Fin.val_cast] using hpq
  rw [← hmap, List.pairwise_map] at hfr
  exact hfr

private theorem emitAllColumns_spec {S : Type} [CommRing S] (n : Nat)
    (rows : List (Fin (n + 1) × List HoleEntry))
    (hrows_fst : rows.map Prod.fst = List.finRange (n + 1))
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (js : List (Fin n)) {b : PHPBuilder n}, b.Seeded →
      (∀ pair ∈ rows, pair.2.length = n ∧
        ∀ j : Fin n, HoleEntryValid n pair.1 j ι x b (pair.2.getD j.val defaultHoleEntry)) →
      let res := emitAllColumns n rows b js
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + js.length * ((n + 1) * (4 * (n + 1) + 5)) ∧
      res.2.length = js.length ∧
      (res.2.map fun sd => res.1.evalWire ι xyz_ax sd.1) =
        (js.map fun j => ((List.finRange (n + 1)).map fun i => phpFirstHoleVal n i x j).sum) ∧
      (∀ sd ∈ res.2,
        sd.1 < res.1.gates.length ∧ PureInX res.1 sd.1 ∧
        sd.2 < res.1.gates.length ∧ LinearInYZ res.1 sd.2 ∧
        res.1.evalWire ι xyz_ax sd.2 = (res.1.evalWire ι xyz_ax sd.1) ^ 2 -
          res.1.evalWire ι xyz_ax sd.1) := by
  intro xyz_ax js
  have hrows_len : rows.length = n + 1 := by
    simpa only [List.length_map, List.length_finRange] using congrArg List.length hrows_fst
  induction js with
  | nil =>
      intro b _ _
      dsimp only [emitAllColumns]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, rfl, rfl,
        fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons j js ih =>
      intro b hs hrows_ok
      have h3 := seeded_three_le hs
      dsimp only [emitAllColumns]
      let colEntries := rows.map fun (i, es) => (i, es.getD j.val defaultHoleEntry)
      have hce_fst : colEntries.map Prod.fst = List.finRange (n + 1) := by
        calc colEntries.map Prod.fst = rows.map Prod.fst := by
              simp only [colEntries, List.map_map, Function.comp_def]
          _ = List.finRange (n + 1) := hrows_fst
      have hce_pw : List.Pairwise (fun q₁ q₂ => q₁.1.val < q₂.1.val) colEntries :=
        pairwise_lt_of_map_finRange Prod.fst colEntries hce_fst
      have hcol := emitColAccum_spec n j ι x colEntries [] hs
        (Nat.zero_lt_of_lt h3) (pureInX_const012 hs).1
        (by rw [(hs.base_wires ι xyz_ax).2.1]; rfl)
        (Nat.lt_of_lt_of_le (by decide) h3) (linearInYZ_zero hs)
        (by rw [(hs.base_wires ι xyz_ax).2.1]; simp only [List.map_nil, List.sum_nil]; ring)
        (fun _ h => False.elim (List.not_mem_nil h))
        (fun q hq => by
          obtain ⟨⟨i, es⟩, hmem, rfl⟩ := List.mem_map.mp hq
          exact (hrows_ok (i, es) hmem).2 j)
        ⟨fun _ h _ _ => False.elim (List.not_mem_nil h), hce_pw⟩
      obtain ⟨hcol_p, hcol_len, hS_lt, hS_pure, hS_ev, hD_lt, hD_lin, hD_ev⟩ := hcol
      let s_col := emitColAccum n j b [] 0 0 colEntries
      have hih := ih (hs.mono hcol_p) (fun pair hpair =>
        let hp0 := hrows_ok pair hpair
        ⟨hp0.1, fun j' => holeEntryValid_mono hcol_p (hp0.2 j')⟩)
      refine ⟨hcol_p.trans hih.1, ?_, ?_, ?_, ?_⟩
      · have hce_len : colEntries.length = n + 1 := by
          simp only [colEntries, List.length_map, hrows_len]
        have hl1 : s_col.1.gates.length ≤ b.gates.length + (n + 1) * (4 * (n + 1) + 5) := by
          simpa only [List.length_nil, Nat.zero_add, hce_len] using hcol_len
        have hl2 : (emitAllColumns n rows s_col.1 js).1.gates.length ≤
            s_col.1.gates.length + js.length * ((n + 1) * (4 * (n + 1) + 5)) := hih.2.1
        have hm : (j :: js).length * ((n + 1) * (4 * (n + 1) + 5)) =
            js.length * ((n + 1) * (4 * (n + 1) + 5)) + (n + 1) * (4 * (n + 1) + 5) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        change (emitAllColumns n rows s_col.1 js).1.gates.length ≤ _
        rw [hm]; omega
      · exact congrArg (· + 1) hih.2.2.1
      · rw [List.map_cons, hih.1.evalWire_eq hS_lt, hS_ev, List.nil_append,
          hih.2.2.2.1, List.map_cons]
        congr 1
        conv_rhs => rw [← hce_fst, List.map_map]
        rfl
      · intro sd hsd
        rcases List.mem_cons.mp hsd with rfl | hr
        · exact ⟨Nat.lt_of_lt_of_le hS_lt hih.1.length_le,
            pureInX_mono hih.1 hS_lt hS_pure,
            Nat.lt_of_lt_of_le hD_lt hih.1.length_le,
            linearInYZ_mono hih.1 hD_lt hD_lin,
            by rw [hih.1.evalWire_eq hD_lt, hih.1.evalWire_eq hS_lt, hD_ev, hS_ev]⟩
        · exact hih.2.2.2.2 sd hr

private def emitTotalityWires (n : Nat) (b : PHPBuilder n) :
    List (Fin (n + 1)) → PHPBuilder n × List Nat
  | [] => (b, [])
  | i :: is =>
      let s := emitCNFClauseY Rat (phpCNF n) b (phpTotalityClause n i)
      let rest := emitTotalityWires n s.1 is
      (rest.1, s.2 :: rest.2)

private theorem emitTotalityWires_spec {S : Type} [CommRing S] (n : Nat)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    ∀ (is : List (Fin (n + 1))) (b : PHPBuilder n),
      let res := emitTotalityWires n b is
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + is.length ∧
      res.2.length = is.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ w ∈ res.2, LinearInYZ res.1 w) ∧
      (res.2.map (res.1.evalWire ι xyz_ax)).sum =
        (is.map fun i => phpRowIndVal n i x n).sum := by
  intro xyz_ax is
  induction is with
  | nil =>
      intro b
      dsimp only [emitTotalityWires]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, rfl,
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.map_nil, List.sum_nil]⟩
  | cons i is ih =>
      intro b
      dsimp only [emitTotalityWires]
      have hs := emitCNFClauseY_spec (phpCNF n) (phpTotalityClause n i)
        (phpTotalityClause_mem_phpCNF n i) b ι x
      let s := emitCNFClauseY Rat (phpCNF n) b (phpTotalityClause n i)
      have hih := ih s.1
      refine ⟨hs.1.trans hih.1, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : s.1.gates.length ≤ b.gates.length + 1 := hs.2.1
        have h2 : (emitTotalityWires n s.1 is).1.gates.length ≤ s.1.gates.length + is.length :=
          hih.2.1
        change (emitTotalityWires n s.1 is).1.gates.length ≤ b.gates.length + (i :: is).length
        simp only [List.length_cons]; omega
      · change (s.2 :: (emitTotalityWires n s.1 is).2).length = (i :: is).length
        simp only [List.length_cons, hih.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hs.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hr
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact linearInYZ_mono hih.1 hs.2.2.1 hs.2.2.2.1
        · exact hih.2.2.2.2.1 w hr
      · rw [List.map_cons, List.sum_cons, hih.1.evalWire_eq hs.2.2.1, hs.2.2.2.2,
          ← phpRowIndVal_eq_totality n i ι x, hih.2.2.2.2.2, List.map_cons, List.sum_cons]

private def buildPHPIPSBuilder (n : Nat) : PHPBuilder n × Nat :=
  let b₀ := initIPSBuilder Rat ((n + 1) * n) (phpAxioms n).length
  let s_rows := emitAllPigeonRows n b₀ (List.finRange (n + 1))
  let s_cols := emitAllColumns n s_rows.2 s_rows.1 (List.finRange n)
  let s_fall := emitFallingColumns n 0 0 0 s_cols.1 s_cols.2
  let s_tots := emitTotalityWires n s_fall.1 (List.finRange (n + 1))
  let s_U := s_tots.1.emitSum s_tots.2
  let s_tel := emitProdDiffTelescope n (n + 1) s_fall.2.1 s_U.2 s_U.1 (List.range (n + 1))
  let s_fact := s_tel.1.emitAdd s_fall.2.2 s_tel.2.1
  let s_inv := s_fact.1.emitConst (ratInvPos (Nat.factorial (n + 1)) (Nat.factorial_pos (n + 1)))
  let s_out := s_inv.1.emitMul s_inv.2 s_fact.2
  (s_out.1, s_out.2)

private theorem php_gate_bound_arith (n : Nat) :
    3 + (n + 1) * n + (n + 1) * (13 * n) + n * ((n + 1) * (4 * (n + 1) + 5)) +
      n * (11 * (0 + n + 2) + 9) + (n + 1) + (n + 1) + 8 * (n + 1) + 3 ≤
      48 * (n + 2) ^ 3 := by
  have lhs_eq : 3 + (n + 1) * n + (n + 1) * (13 * n) + n * ((n + 1) * (4 * (n + 1) + 5)) +
      n * (11 * (0 + n + 2) + 9) + (n + 1) + (n + 1) + 8 * (n + 1) + 3 =
      4 * (n * n * n) + 38 * (n * n) + 64 * n + 16 := by ring
  have rhs_eq : 48 * (n + 2) ^ 3 = 48 * (n * n * n) + 288 * (n * n) + 576 * n + 384 := by ring
  omega

private theorem buildPHPIPSBuilder_spec {S : Type} [CommRing S] (n : Nat)
    (ι : Rat →+* S) (x : Fin ((n + 1) * n) → S) :
    let xyz_ax := fun idx => (ipsAxiomSub Rat (phpAxioms n) idx).evalHom ι x
    let out := buildPHPIPSBuilder n
    out.1.gates.length ≤ 48 * (n + 2) ^ 3 ∧
    LinearInYZ out.1 out.2 ∧
    out.1.evalWire ι xyz_ax out.2 = 1 := by
  intro xyz_ax out
  let N := (n + 1) * n
  have hb₀ := initIPSBuilder_spec Rat N (phpAxioms n).length
  let b₀ := initIPSBuilder Rat N (phpAxioms n).length
  have hs₀ : b₀.Seeded := hb₀.1
  have hrows := emitAllPigeonRows_spec n ι x (List.finRange (n + 1)) hs₀
    (by rw [hb₀.2.1]) (fun u => ⟨(hb₀.2.2.1 u).1, fun xyz => hb₀.2.2.2 ι xyz u⟩)
  let s_rows := emitAllPigeonRows n b₀ (List.finRange (n + 1))
  have hs_rows : s_rows.1.Seeded := hs₀.mono hrows.1
  have hcols := emitAllColumns_spec n s_rows.2 hrows.2.2.1 ι x (List.finRange n) hs_rows hrows.2.2.2
  let s_cols := emitAllColumns n s_rows.2 s_rows.1 (List.finRange n)
  have hs_cols : s_cols.1.Seeded := hs_rows.mono hcols.1
  have h3_cols := seeded_three_le hs_cols
  have hfall := emitFallingColumns_spec n ι x s_cols.2 0 hs_cols
    (by omega) (pureInX_const012 hs_cols).1
    (by omega) (linearInYZ_zero hs_cols)
    (by rw [(hs_cols.base_wires ι xyz_ax).2.1, fallingFactVal_zero])
    hcols.2.2.2.2
  let s_fall := emitFallingColumns n 0 0 0 s_cols.1 s_cols.2
  have hs_fall : s_fall.1.Seeded := hs_cols.mono hfall.1
  have htots := emitTotalityWires_spec n ι x (List.finRange (n + 1)) s_fall.1
  let s_tots := emitTotalityWires n s_fall.1 (List.finRange (n + 1))
  have hs_tots : s_tots.1.Seeded := hs_fall.mono htots.1
  let s_U := s_tots.1.emitSum s_tots.2
  have hsU := s_tots.1.emitSum_spec s_tots.2 hs_tots htots.2.2.2.1 ι xyz_ax
  have hsU_lin : LinearInYZ s_U.1 s_U.2 :=
    linearInYZ_emitSum hs_tots s_tots.2 htots.2.2.2.1 htots.2.2.2.2.1
  have hs_U_seed : s_U.1.Seeded := hs_tots.mono hsU.1
  have hp_fall_U : s_fall.1.IsPrefix s_U.1 := htots.1.trans hsU.1
  have hTn_eq : s_U.1.evalWire ι xyz_ax s_fall.2.1 =
      (Nat.cast (n + 1) : S) - s_U.1.evalWire ι xyz_ax s_U.2 := by
    rw [hp_fall_U.evalWire_eq hfall.2.2.1, hfall.2.2.2.2.1,
      (hs_cols.base_wires ι xyz_ax).2.1, zero_add]
    have hmap_cols : (s_cols.2.map fun sd => s_cols.1.evalWire ι xyz_ax sd.1).sum =
        (((List.finRange n).map fun j =>
          ((List.finRange (n + 1)).map fun i => phpFirstHoleVal n i x j).sum).sum) :=
      congrArg List.sum hcols.2.2.2.1
    rw [hmap_cols, list_sum_swap]
    have hrow_telescopes : (((List.finRange (n + 1)).map fun i =>
        ((List.finRange n).map fun j => phpFirstHoleVal n i x j).sum).sum) =
        (Nat.cast (n + 1) : S) -
          ((List.finRange (n + 1)).map fun i => phpRowIndVal n i x n).sum := by
      have hcongr : ((List.finRange (n + 1)).map fun i =>
          ((List.finRange n).map fun j => phpFirstHoleVal n i x j).sum) =
          ((List.finRange (n + 1)).map fun i => (1 : S) - phpRowIndVal n i x n) := by
        apply List.map_congr_left; intro i _; exact phpFirstHole_sum_eq_one_sub n i x
      rw [hcongr, list_sum_sub_fn]
      congr 1
      have hlen : ((List.finRange (n + 1)).map fun _ => (1 : S)) = List.replicate (n + 1) (1 : S) :=
        List.ext_getElem
          (by simp only [List.length_map, List.length_finRange, List.length_replicate])
          (fun _ _ _ => by simp only [List.getElem_map, List.getElem_replicate])
      rw [hlen, List.sum_replicate, nsmul_one]
    rw [hrow_telescopes, hsU.2.2.2.1, htots.2.2.2.2.2]
  have hU_ev : s_U.1.evalWire ι xyz_ax s_U.2 =
      (Nat.cast (n + 1) : S) - s_U.1.evalWire ι xyz_ax s_fall.2.1 := by
    rw [hTn_eq]; ring
  have htel := emitProdDiffTelescope_spec n (n + 1) s_fall.2.1 s_U.2 ι x (List.range (n + 1))
    hs_U_seed (Nat.lt_of_lt_of_le hfall.2.2.1 hp_fall_U.length_le)
    (pureInX_mono hp_fall_U hfall.2.2.1 hfall.2.2.2.1)
    hsU.2.2.1 hsU_lin hU_ev
  let s_tel := emitProdDiffTelescope n (n + 1) s_fall.2.1 s_U.2 s_U.1 (List.range (n + 1))
  have hp_fall_tel : s_fall.1.IsPrefix s_tel.1 := hp_fall_U.trans htel.1
  let s_fact := s_tel.1.emitAdd s_fall.2.2 s_tel.2.1
  have hsfact := s_tel.1.emitAdd_spec s_fall.2.2 s_tel.2.1 ι xyz_ax
  have hsfact_lin : LinearInYZ s_fact.1 s_fact.2 :=
    linearInYZ_emitAdd (linearInYZ_mono hp_fall_tel hfall.2.2.2.2.2.1 hfall.2.2.2.2.2.2.1)
      htel.2.2.2.1
  let cInv := ratInvPos (Nat.factorial (n + 1)) (Nat.factorial_pos (n + 1))
  let s_inv := s_fact.1.emitConst cInv
  have hsinv := s_fact.1.emitConst_spec cInv ι xyz_ax
  have hsinv_pure : PureInX s_inv.1 s_inv.2 := pureInX_emitConst s_fact.1 cInv
  let s_out := s_inv.1.emitMul s_inv.2 s_fact.2
  have hsout := s_inv.1.emitMul_spec s_inv.2 s_fact.2 ι xyz_ax
  have hsout_lin : LinearInYZ s_out.1 s_out.2 :=
    linearInYZ_emitMul_pure_left hsinv_pure (linearInYZ_mono hsinv.1 hsfact.2.2.1 hsfact_lin)
  have hout_eq : out = (s_out.1, s_out.2) := rfl
  rw [hout_eq]
  dsimp only
  refine ⟨?_, hsout_lin, ?_⟩
  · have hl0 := hb₀.2.1
    have hl1 := hrows.2.1; have hl2 := hcols.2.1; have hl3 := hfall.2.1
    have hl4 := htots.2.1; have hl5 := hsU.2.1; have hl6 := htel.2.1
    rw [List.length_finRange] at hl1 hl2 hl4
    rw [hcols.2.2.1, List.length_finRange] at hl3
    rw [htots.2.2.1, List.length_finRange] at hl5
    rw [List.length_range] at hl6
    have hl7 : s_out.1.gates.length = s_tel.1.gates.length + 3 := by
      change (s_inv.1.emitMul s_inv.2 s_fact.2).1.gates.length = _
      rw [hsout.2.1, hsinv.2.1, hsfact.2.1]
    have hpoly := php_gate_bound_arith n
    dsimp only [b₀, s_rows, s_cols, s_fall, s_tots, s_U, s_tel, s_out] at *
    omega
  · rw [hsout.2.2.2.1, hsinv.2.2.2.1, hsinv.1.evalWire_eq hsfact.2.2.1, hsfact.2.2.2.1,
      hp_fall_tel.evalWire_eq hfall.2.2.2.2.2.1, hfall.2.2.2.2.2.2.2,
      hcols.2.2.1, List.length_finRange, Nat.zero_add,
      htel.2.2.2.2.2.2.2, hp_fall_U.evalWire_eq hfall.2.2.1]
    have hff_eq : fallingFactVal (s_fall.1.evalWire ι xyz_ax s_fall.2.1) n +
        (((List.range (n + 1)).map (fun r : Nat => (Nat.cast (n + 1) : S) - Nat.cast r)).prod -
          ((List.range (n + 1)).map (fun r : Nat =>
            s_fall.1.evalWire ι xyz_ax s_fall.2.1 - Nat.cast r)).prod) =
        Nat.cast (Nat.factorial (n + 1)) := by
      change fallingFactVal (s_fall.1.evalWire ι xyz_ax s_fall.2.1) n +
          (fallingFactVal (Nat.cast (n + 1) : S) n -
            fallingFactVal (s_fall.1.evalWire ι xyz_ax s_fall.2.1) n) = _
      rw [fallingFactVal_at_succ_eq_factorial n, add_sub_cancel]
    rw [hff_eq, ← map_natCast ι, ← map_mul, ratInvPos_mul_natCast, map_one]

/-- Explicit `O(n^3)`-gate `IPSProof Rat` and companion polynomial-size `LinearIPSProof Rat`
refutations of `phpCNF n`. -/
def php_ips_and_linearIPS (n : Nat) :
    IPSProof Rat (cnfToPolySystem Rat (phpCNF n)) ×
      LinearIPSProof Rat (cnfToPolySystem Rat (phpCNF n)) :=
  let out := buildPHPIPSBuilder n
  extractIPSAndLinearIPS (phpAxioms n) out.1 out.2
    (buildPHPIPSBuilder_spec (S := Rat) n (RingHom.id Rat) (fun _ => 0)).2.1
    (fun ι x => (buildPHPIPSBuilder_spec n ι x).2.2)

/-- **Polynomial-Size `IPS` Refutation of the Pigeonhole Principle (`ips_proves_php_poly_size`):**
For every `n : Nat`, `phpCNF n` admits an explicit `IPSProof Rat` of algebraic circuit size at most
`49 * (n + 2) ^ 3` (`O(n^3)` gates). -/
theorem ips_proves_php_poly_size (n : Nat) :
    ∃ π : IPSProof Rat (cnfToPolySystem Rat (phpCNF n)),
      π.size ≤ 49 * (n + 2) ^ 3 := by
  refine ⟨(php_ips_and_linearIPS n).1, ?_⟩
  unfold php_ips_and_linearIPS; dsimp only
  have hspec := buildPHPIPSBuilder_spec (S := Rat) n (RingHom.id Rat) (fun _ => 0)
  have hsz := (extractIPSAndLinearIPS_size_bounds (phpAxioms n)
    (buildPHPIPSBuilder n).1 (buildPHPIPSBuilder n).2 hspec.2.1
    (fun ι x => (buildPHPIPSBuilder_spec n ι x).2.2)).1
  have hb := hspec.1
  have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
  omega

private theorem php_lin_bound_arith (n g ax : Nat)
    (hg : g ≤ 48 * (n + 2) ^ 3) (hax : ax ≤ 4 * (n + 2) ^ 3) :
    (ax + (n + 1) * n) * (g + 3 * ((n + 1) * n) + ax + 4) + 1 ≤ 512 * (n + 2) ^ 6 := by
  let Z := n + 2
  have hZ1 : 1 ≤ Z := by omega
  have hZ23 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ1 (by decide)
  have hnZ3 : (n + 1) * n ≤ Z ^ 3 := by
    have := Nat.mul_le_mul (by dsimp only [Z]; omega : n + 1 ≤ Z) (by dsimp only [Z]; omega : n ≤ Z)
    rw [← Nat.pow_two] at this; exact this.trans hZ23
  have h4Z3 : 4 ≤ Z ^ 3 :=
    (Nat.pow_le_pow_left (by dsimp only [Z]; omega : 2 ≤ Z) 2).trans hZ23
  have hsum1 : ax + (n + 1) * n ≤ 5 * Z ^ 3 := by dsimp only [Z] at *; omega
  have hsum2 : g + 3 * ((n + 1) * n) + ax + 4 ≤ 56 * Z ^ 3 := by dsimp only [Z] at *; omega
  have hprod := Nat.mul_le_mul hsum1 hsum2
  have h1Z6 : 1 ≤ Z ^ 6 := Nat.one_le_pow 6 Z hZ1
  have hr : 5 * Z ^ 3 * (56 * Z ^ 3) = 280 * Z ^ 6 := by ring
  rw [hr] at hprod; dsimp only [Z] at *; omega

/-- **Polynomial-Size `IPS_LIN` Refutation of `PHP_n` (`linearIPS_proves_php_poly_size`):**
For every `n : Nat`, `phpCNF n` admits an explicit `LinearIPSProof Rat` of size at most
`512 * (n + 2) ^ 6`. -/
theorem linearIPS_proves_php_poly_size (n : Nat) :
    ∃ π : LinearIPSProof Rat (cnfToPolySystem Rat (phpCNF n)),
      π.size ≤ 512 * (n + 2) ^ 6 := by
  refine ⟨(php_ips_and_linearIPS n).2, ?_⟩
  unfold php_ips_and_linearIPS; dsimp only
  have hspec := buildPHPIPSBuilder_spec (S := Rat) n (RingHom.id Rat) (fun _ => 0)
  have hsz := (extractIPSAndLinearIPS_size_bounds (phpAxioms n)
    (buildPHPIPSBuilder n).1 (buildPHPIPSBuilder n).2 hspec.2.1
    (fun ι x => (buildPHPIPSBuilder_spec n ι x).2.2)).2
  have hax_len : (phpAxioms n).length ≤ 4 * (n + 2) ^ 3 := by
    unfold phpAxioms cnfToPolySystem; rw [List.length_map]
    exact Nat.le_trans (cnf_length_le_cnfSize (phpCNF n)) (cnfSize_phpCNF_le n)
  exact Nat.le_trans hsz (php_lin_bound_arith n _ _ hspec.1 hax_len)

/-! ### Part 1C: Degree-0 `NS` / `IPS_LIN` / `IPS` Refutations of Odd-Charge `Tseitin` over `ZMod 2` -/

private theorem zmod2_add_self {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (a : S) :
    a + a = 0 := by
  have h2 : (1 : S) + 1 = 0 := by
    rw [← map_one ι, ← map_add]
    have h2z : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2z, map_zero]
  calc a + a = (1 + 1) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private theorem zmod2_one_sub {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (a : S) :
    1 - a = 1 + a := by
  have h := zmod2_add_self ι a
  calc 1 - a = 1 - a + (a + a) := by rw [h, add_zero]
    _ = 1 + a := by ring

private theorem sum_parityClausesAux_zmod2 {S : Type} [CommRing S] {n : Nat}
    (ι : ZMod 2 →+* S) (x : Fin n → S) :
    ∀ (vs : List (Fin n)) (target : Bool),
      (((parityClausesAux vs target).map fun c =>
        (clauseToCircuit (ZMod 2) c).evalHom ι x).sum) =
        (if target then 1 else 0) + (vs.map x).sum
  | [], target => by
      cases target <;>
        simp only [parityClausesAux, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
          evalHom_clauseToCircuit, List.prod_nil, add_zero, Bool.false_eq_true, ↓reduceIte]
  | v :: vs, target => by
      simp only [parityClausesAux, List.map_append, List.sum_append, List.map_map]
      have h1 : (((parityClausesAux vs (!target)).map
          ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘ fun c => ⟨v, false⟩ :: c)).sum) =
          x v * (((parityClausesAux vs (!target)).map fun c =>
            (clauseToCircuit (ZMod 2) c).evalHom ι x).sum) := by
        rw [list_mul_sum_fn]
        apply congrArg List.sum; apply List.map_congr_left; intro c _
        simp only [Function.comp_def, evalHom_clauseToCircuit, List.map_cons, List.prod_cons,
          Bool.false_eq_true, ↓reduceIte]
      have h2 : (((parityClausesAux vs target).map
          ((fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x) ∘ fun c => ⟨v, true⟩ :: c)).sum) =
          (1 + x v) * (((parityClausesAux vs target).map fun c =>
            (clauseToCircuit (ZMod 2) c).evalHom ι x).sum) := by
        rw [list_mul_sum_fn]
        apply congrArg List.sum; apply List.map_congr_left; intro c _
        simp only [Function.comp_def, evalHom_clauseToCircuit, List.map_cons, List.prod_cons,
          ↓reduceIte, zmod2_one_sub ι (x v)]
      rw [h1, h2, sum_parityClausesAux_zmod2 ι x vs (!target),
        sum_parityClausesAux_zmod2 ι x vs target, List.map_cons, List.sum_cons]
      let r := (vs.map x).sum
      change x v * ((if !target then 1 else 0) + r) +
        (1 + x v) * ((if target then 1 else 0) + r) =
        (if target then 1 else 0) + (x v + r)
      have hdup := zmod2_add_self ι (x v * r)
      cases target
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
        calc x v * (1 + r) + (1 + x v) * r
            = (x v + r) + (x v * r + x v * r) := by ring
          _ = x v + r := by rw [hdup, add_zero]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        calc x v * r + (1 + x v) * (1 + r)
            = 1 + (x v + r) + (x v * r + x v * r) := by ring
          _ = 1 + (x v + r) := by rw [hdup, add_zero]

private theorem sum_finRange_two_hits_zmod2 {S : Type} [CommRing S] {V : Nat}
    (ι : ZMod 2 →+* S) (u₁ u₂ : Fin V) (hne : u₁ ≠ u₂) (val : S) :
    (((List.finRange V).map fun v => if u₁ = v || u₂ = v then val else 0).sum) = 0 := by
  have hsplit : ((List.finRange V).map fun v => if u₁ = v || u₂ = v then val else 0) =
      ((List.finRange V).map fun v =>
        (if v = u₁ then val else 0) + (if v = u₂ then val else 0)) := by
    apply List.map_congr_left; intro v _
    by_cases h1 : v = u₁
    · subst h1
      have h2 : ¬ (u₂ = v) := fun h => hne h.symm
      simp only [hne, h2, Bool.or_false, decide_true, decide_false, ↓reduceIte, add_zero]
    · by_cases h2 : v = u₂
      · subst h2
        have h1' : ¬ (u₁ = v) := fun h => h1 h.symm
        simp only [h1, h1', Bool.false_or, decide_true, decide_false, ↓reduceIte, zero_add]
      · have h1' : ¬ (u₁ = v) := fun h => h1 h.symm
        have h2' : ¬ (u₂ = v) := fun h => h2 h.symm
        simp only [h1, h2, h1', h2', Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte,
          add_zero]
  have hsingle : ∀ u : Fin V,
      ((List.finRange V).map fun v => if v = u then val else 0).sum = val := by
    intro u
    have hgen : ∀ (xs : List (Fin V)), xs.Nodup →
        (xs.map fun v => if v = u then val else 0).sum = if u ∈ xs then val else 0 := by
      intro xs
      induction xs with
      | nil => intro _; simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
      | cons w ws ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, ih hnd.2]
          by_cases hwu : w = u
          · subst hwu
            simp only [↓reduceIte, hnd.1, List.mem_cons, true_or, add_zero]
          · have hne' : u ≠ w := fun h => hwu h.symm
            simp only [hwu, ↓reduceIte, List.mem_cons, hne', false_or, zero_add]
    rw [hgen (List.finRange V) (List.nodup_finRange V)]
    simp only [List.mem_finRange, ↓reduceIte]
  rw [hsplit, list_sum_add_fn, hsingle u₁, hsingle u₂, zmod2_add_self ι val]

private theorem sum_xorList_zmod2 {S : Type} [CommRing S] {α : Type}
    (ι : ZMod 2 →+* S) (f : α → Bool) :
    ∀ (xs : List α),
      (xs.map fun a => if f a then (1 : S) else 0).sum =
        if DAGResolutionWidthSize.xorList f xs then 1 else 0
  | [] => rfl
  | x :: xs => by
      rw [List.map_cons, List.sum_cons, sum_xorList_zmod2 ι f xs, DAGResolutionWidthSize.xorList]
      have h11 := zmod2_add_self ι (1 : S)
      cases f x <;> cases DAGResolutionWidthSize.xorList f xs <;>
        simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, h11]

/-- Explicit degree-`0` Hilbert Nullstellensatz refutation (`NSProof (ZMod 2)`) of any odd-charge
Tseitin formula `tseitinCNF G charge`: every clause multiplier is the constant polynomial `1` and
every Boolean-axiom multiplier is `0`. -/
def tseitin_ns_refutation_zmod2 (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) :
    NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (tseitinCNF G charge)) where
  axPolys := List.replicate (cnfToPolySystem (ZMod 2) (tseitinCNF G charge)).length [(1, [])]
  axLen := List.length_replicate
  boolPolys := fun _ => []
  sum_eq_one := fun {S} [CommRing S] ι x => by
    let cnf := tseitinCNF G charge
    let axioms := cnfToPolySystem (ZMod 2) cnf
    have hbool : (((List.finRange G.numE).map fun i =>
        SparsePoly.evalHom ι ([] : SparsePoly (ZMod 2) G.numE) x * (x i ^ 2 - x i)).sum) = 0 := by
      apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      simp only [SparsePoly.evalHom, List.map_nil, List.sum_nil, zero_mul]
    rw [hbool, add_zero]
    let rep : List (SparsePoly (ZMod 2) G.numE) :=
      List.replicate axioms.length ([(1, [])] : SparsePoly (ZMod 2) G.numE)
    have hax_eq : (((List.finRange axioms.length).map fun j =>
        SparsePoly.evalHom ι
          (rep[j.val]'(by dsimp only [rep]; rw [List.length_replicate]; exact j.isLt)) x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum) =
        ((cnf.map fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x).sum) := by
      have hmap : ((List.finRange axioms.length).map fun j =>
          SparsePoly.evalHom ι
            (rep[j.val]'(by dsimp only [rep]; rw [List.length_replicate]; exact j.isLt)) x *
            (axioms[j.val]'j.isLt).evalHom ι x) =
          axioms.map (fun C => C.evalHom ι x) := by
        apply List.ext_getElem
        · simp only [List.length_map, List.length_finRange]
        · intro j hj1 _
          simp only [rep, List.getElem_map, List.getElem_finRange, List.getElem_replicate,
            Fin.val_cast, SparsePoly.evalHom, List.map_singleton, List.map_nil, List.prod_nil,
            List.sum_singleton, map_one, one_mul]
      rw [hmap]
      unfold axioms cnfToPolySystem
      rw [List.map_map]; rfl
    rw [hax_eq]
    unfold cnf tseitinCNF
    have hflat_sum : ∀ {α β : Type} (xs : List α) (g : α → List β) (h : β → S),
        ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
      intro α β xs g h
      induction xs with
      | nil => rfl
      | cons a as ih => rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih]
    rw [hflat_sum]
    have hvert : (((List.finRange G.numV).map fun v =>
        ((parityClausesAux (incEdges G v) (charge v)).map fun c =>
          (clauseToCircuit (ZMod 2) c).evalHom ι x).sum)) =
        (((List.finRange G.numV).map fun v =>
          (if charge v then (1 : S) else 0) + ((incEdges G v).map x).sum)) := by
      apply List.map_congr_left; intro v _; exact sum_parityClausesAux_zmod2 ι x _ _
    rw [hvert, list_sum_add_fn]
    have hch : (((List.finRange G.numV).map fun v => if charge v then (1 : S) else 0).sum) = 1 := by
      rw [sum_xorList_zmod2 ι charge (List.finRange G.numV)]
      unfold totalCharge at hodd
      rw [hodd]; rfl
    have hedges : (((List.finRange G.numV).map fun v => ((incEdges G v).map x).sum).sum) = 0 := by
      have hfilter_sum : ∀ (v : Fin G.numV),
          ((incEdges G v).map x).sum =
            (((List.finRange G.numE).map fun e =>
              if (G.endpoints e).1 = v || (G.endpoints e).2 = v then x e else 0).sum) := by
        intro v
        unfold incEdges
        have hf : ∀ (es : List (Fin G.numE)) (p : Fin G.numE → Bool),
            ((es.filter p).map x).sum =
              (es.map fun e => if p e then x e else 0).sum := by
          intro es p
          induction es with
          | nil => rfl
          | cons e es ih =>
              rw [List.filter_cons, List.map_cons, List.sum_cons]
              cases hp : p e
              · simp only [Bool.false_eq_true, ↓reduceIte, ih, zero_add]
              · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
        rw [hf]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        by_cases hc : ((G.endpoints e).1 = v || (G.endpoints e).2 = v) = true
        · simp only [hc, decide_true, ↓reduceIte]
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcongr : (((List.finRange G.numV).map fun v => ((incEdges G v).map x).sum)) =
          (((List.finRange G.numV).map fun v =>
            ((List.finRange G.numE).map fun e =>
              if (G.endpoints e).1 = v || (G.endpoints e).2 = v then x e else 0).sum)) := by
        apply List.map_congr_left; intro v _; exact hfilter_sum v
      rw [hcongr, list_sum_swap]
      apply List.sum_eq_zero
      intro u hu
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
      exact sum_finRange_two_hits_zmod2 ι (G.endpoints e).1 (G.endpoints e).2
        (G.no_self_loop e) (x e)
    rw [hch, hedges, add_zero]

private theorem parityClausesAux_length_le_pow2 {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], target => by
      cases target
      · simp only [parityClausesAux, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_le]
      · simp only [parityClausesAux, ↓reduceIte, List.length_singleton, List.length_nil,
          Nat.pow_zero, Nat.le_refl]
  | v :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ]
      have h1 := parityClausesAux_length_le_pow2 vs (!target)
      have h2 := parityClausesAux_length_le_pow2 vs target
      omega

private theorem gridTseitin_clause_and_cnfSize_le (m : Nat) (hm : 2 ≤ m) :
    (gridTseitinCNF m hm).length ≤ 256 * m ^ 4 ∧
    cnfSize (gridTseitinCNF m hm) ≤ 2304 * m ^ 4 ∧
    (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  have hnumE : (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
    dsimp only [grid4Graph, grid4NumE]
    calc 4 * (m * (m * (m * (m - 1))))
        = 4 * m ^ 3 * (m - 1) := by ring
      _ ≤ 4 * m ^ 3 * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
      _ = 4 * m ^ 4 := by ring
  have hcl_len : ∀ c ∈ gridTseitinCNF m hm, c.length ≤ 8 := by
    intro c hc
    unfold gridTseitinCNF tseitinCNF at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨v, _, hcv⟩ := hc
    have haux : ∀ (vs : List (Fin (grid4Graph m hm).numE)) (t : Bool)
        (d : Clause (grid4Graph m hm).numE),
        d ∈ parityClausesAux vs t → d.length ≤ vs.length := by
      intro vs
      induction vs with
      | nil =>
          intro t d hd
          cases t with
          | false => exact False.elim (List.not_mem_nil hd)
          | true => simp only [parityClausesAux, ↓reduceIte, List.mem_singleton] at hd; subst hd; rfl
      | cons u us ih =>
          intro t d hd
          simp only [parityClausesAux, List.mem_append, List.mem_map] at hd
          rcases hd with ⟨d₀, hd₀, rfl⟩ | ⟨d₀, hd₀, rfl⟩
          · exact Nat.succ_le_succ (ih (!t) d₀ hd₀)
          · exact Nat.succ_le_succ (ih t d₀ hd₀)
    exact Nat.le_trans (haux _ _ c hcv) (grid4_maxDeg_le_8 m hm v)
  have hlen : (gridTseitinCNF m hm).length ≤ 256 * m ^ 4 := by
    unfold gridTseitinCNF tseitinCNF
    have hfl := length_flatMap_le
      (fun v => parityClausesAux (incEdges (grid4Graph m hm) v) (grid4OddCharge m hm v))
      256 (List.finRange (grid4Graph m hm).numV) (fun v _ => by
        have hp := parityClausesAux_length_le_pow2 (incEdges (grid4Graph m hm) v)
          (grid4OddCharge m hm v)
        have hd := grid4_maxDeg_le_8 m hm v
        have h28 : 2 ^ (incEdges (grid4Graph m hm) v).length ≤ 2 ^ 8 :=
          Nat.pow_le_pow_right (by decide) hd
        omega)
    have hV_len : (List.finRange (grid4Graph m hm).numV).length = m ^ 4 := List.length_finRange
    rw [hV_len] at hfl
    omega
  have hsz : cnfSize (gridTseitinCNF m hm) ≤ 2304 * m ^ 4 := by
    have hc := cnfSize_le 9 (gridTseitinCNF m hm) (fun c hc => by have := hcl_len c hc; omega)
    omega
  exact ⟨hlen, hsz, hnumE⟩

/-- **Polynomial-Size `NS` / `IPS_LIN` / `IPS` Refutations of `gridTseitinCNF` over `ZMod 2`
(`ips_proves_gridTseitin_poly_size`):**
On the 4D grid `grid4Graph m hm` (`m ≥ 2`), `gridTseitinCNF m hm` has explicit `NSProof (ZMod 2)`,
`LinearIPSProof (ZMod 2)`, and `IPSProof (ZMod 2)` refutations of size at most `2 ^ 20 * m ^ 8`. -/
theorem ips_proves_gridTseitin_poly_size (m : Nat) (hm : 2 ≤ m) :
    (∃ πN : NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (gridTseitinCNF m hm)),
      πN.size ≤ 2048 * m ^ 4) ∧
    (∃ πL : LinearIPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (gridTseitinCNF m hm)),
      πL.size ≤ 2 ^ 20 * m ^ 8) ∧
    (∃ πI : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (gridTseitinCNF m hm)),
      πI.size ≤ 2 ^ 20 * m ^ 8) := by
  obtain ⟨hlen, _, hnumE⟩ := gridTseitin_clause_and_cnfSize_le m hm
  let πN := tseitin_ns_refutation_zmod2 (grid4Graph m hm) (grid4OddCharge m hm)
    (grid4OddCharge_total m hm)
  let M := (cnfToPolySystem (ZMod 2) (gridTseitinCNF m hm)).length
  have hM : M ≤ 256 * m ^ 4 := by
    dsimp only [M]; unfold cnfToPolySystem; rw [List.length_map]; exact hlen
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hN_sz : πN.size ≤ 2048 * m ^ 4 := by
    change (((List.replicate M
        ([(1, [])] : SparsePoly (ZMod 2) (grid4Graph m hm).numE)).map
          SparsePoly.symbolSize).sum) +
      (((List.finRange (grid4Graph m hm).numE).map fun _ =>
        SparsePoly.symbolSize ([] : SparsePoly (ZMod 2) (grid4Graph m hm).numE)).sum) +
      M + (grid4Graph m hm).numE + 1 ≤ 2048 * m ^ 4
    have h1 : (((List.replicate M
        ([(1, [])] : SparsePoly (ZMod 2) (grid4Graph m hm).numE)).map
          SparsePoly.symbolSize).sum) ≤ 3 * M := by
      have hc := list_sum_le_const_mul
        (List.replicate M ([(1, [])] : SparsePoly (ZMod 2) (grid4Graph m hm).numE))
        3 SparsePoly.symbolSize (fun p hp => by
          rw [List.mem_replicate] at hp
          rcases hp with ⟨_, rfl⟩
          simp only [SparsePoly.symbolSize, List.map_singleton, List.sum_singleton, List.length_nil]
          decide)
      rw [List.length_replicate] at hc; omega
    have h2 : (((List.finRange (grid4Graph m hm).numE).map fun _ =>
        SparsePoly.symbolSize ([] : SparsePoly (ZMod 2) (grid4Graph m hm).numE)).sum) ≤
        (grid4Graph m hm).numE := by
      have hc := list_sum_le_const_mul (List.finRange (grid4Graph m hm).numE) 1
        (fun _ => SparsePoly.symbolSize ([] : SparsePoly (ZMod 2) (grid4Graph m hm).numE))
        (fun _ _ => by simp only [SparsePoly.symbolSize, List.map_nil, List.sum_nil, Nat.zero_le])
      rw [List.length_finRange] at hc; omega
    omega
  obtain ⟨πL, πI, hL, hI⟩ := ips_p_simulates_ns πN
  have hnumE4 : (grid4Graph m hm).numE + 4 ≤ 5 * m ^ 4 := by omega
  have h20 : 20 * ((grid4Graph m hm).numE + 4) * πN.size ≤ 2 ^ 20 * m ^ 8 := by
    calc 20 * ((grid4Graph m hm).numE + 4) * πN.size
        ≤ 20 * (5 * m ^ 4) * (2048 * m ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 hnumE4) hN_sz
      _ = 204800 * m ^ 8 := by ring
      _ ≤ 2 ^ 20 * m ^ 8 := Nat.mul_le_mul_right _ (by decide)
  have hL_le_20 : πL.size ≤ 20 * ((grid4Graph m hm).numE + 4) * πN.size :=
    hL.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 20)))
  exact ⟨⟨πN, hN_sz⟩, ⟨πL, hL_le_20.trans h20⟩, ⟨πI, hI.trans h20⟩⟩

/-! ### Part 1D: Unconditional Exponential Separations over `TreeRes`, `DAGRes`, & `AC⁰`-Frege -/

private theorem php_not_p_simulated (S T : CNFProofSystem) (B e : Nat)
    (hup : ∀ n : Nat, ∃ π : T.Proof (phpCNF n),
      T.size π + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ B * (n + 2) ^ e)
    (hlb : ∀ c k : Nat, ∃ n : Nat, ∀ π : S.Proof (phpCNF n),
      c * B ^ k * (n + 2) ^ (e * k) < S.size π) :
    ¬ PSimulates S T := by
  intro ⟨c, k, hsim⟩
  obtain ⟨n, hn⟩ := hlb c k
  obtain ⟨πT, hπT⟩ := hup n
  obtain ⟨πS, hπS⟩ := hsim πT
  have hpow : c * (T.size πT + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k ≤
      c * B ^ k * (n + 2) ^ (e * k) := by
    calc c * (T.size πT + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k
        ≤ c * (B * (n + 2) ^ e) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hπT k)
      _ = c * B ^ k * (n + 2) ^ (e * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  have := hn πS
  omega

private theorem php_var_le_cube (n : Nat) : (n + 1) * n + 2 ≤ 3 * (n + 2) ^ 3 := by
  have hr : 3 * (n + 2) ^ 3 = 3 * (n * n * n) + 18 * (n * n) + 36 * n + 24 := by ring
  have hl : (n + 1) * n + 2 = n * n + n + 2 := by ring
  omega

private theorem php_ips_total_le (n : Nat) :
    ∃ π : (ipsCNFSystem Rat).Proof (phpCNF n),
      (ipsCNFSystem Rat).size π + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 56 * (n + 2) ^ 3 := by
  obtain ⟨πI, hπI⟩ := ips_proves_php_poly_size n
  have hcs := cnfSize_phpCNF_le n
  have hn3 := php_var_le_cube n
  exact ⟨πI, by dsimp only [ipsCNFSystem]; omega⟩

private theorem php_lin_total_le (n : Nat) :
    ∃ π : (linearIPSCNFSystem Rat).Proof (phpCNF n),
      (linearIPSCNFSystem Rat).size π + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 520 * (n + 2) ^ 6 := by
  obtain ⟨πL, hπL⟩ := linearIPS_proves_php_poly_size n
  have hcs := cnfSize_phpCNF_le n
  have hn3 := php_var_le_cube n
  have hZ := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by decide : 3 ≤ 6)
  exact ⟨πL, by dsimp only [linearIPSCNFSystem]; omega⟩

/-- **Unconditional Non-Simulation of `IPS Rat` and `IPS_LIN Rat` by Tree Resolution:**
`treeResSystem` cannot `p`-simulate `ipsCNFSystem Rat` or `linearIPSCNFSystem Rat`, witnessed by
the `O(n^3)` `IPS` refutations vs. `2 ^ n` tree-resolution lower bound on `phpCNF n`. -/
theorem treeRes_cannot_p_simulate_ips_rat :
    ¬ PSimulates treeResSystem (ipsCNFSystem Rat) ∧
    ¬ PSimulates treeResSystem (linearIPSCNFSystem Rat) :=
  let hlb (B e c k : Nat) : ∃ n : Nat, ∀ π : treeResSystem.Proof (phpCNF n),
      c * B ^ k * (n + 2) ^ (e * k) < treeResSystem.size π := by
    obtain ⟨n, _, hn⟩ := exp_dominates_poly (e * k) (c * B ^ k)
    exact ⟨n, fun π => lt_of_lt_of_le hn
      (php_tree_resolution_exp_lower_bound n π.tree π.valid π.root_nil).2.2⟩
  ⟨php_not_p_simulated _ _ 56 3 php_ips_total_le (hlb 56 3),
   php_not_p_simulated _ _ 520 6 php_lin_total_le (hlb 520 6)⟩

private theorem gridTseitin_arith_bound (r c k sz csz ne : Nat)
    (hsz : sz ≤ 2 ^ 20 * (64 * (r + 2)) ^ 8)
    (hcsz : csz ≤ 2304 * (64 * (r + 2)) ^ 4)
    (hne : ne ≤ 4 * (64 * (r + 2)) ^ 4) :
    c * (sz + csz + ne + 2) ^ k ≤ c * (2 ^ 21 * 64 ^ 8) ^ k * (r + 2) ^ (8 * k) ∧
    2 ^ r ≤ 2 ^ ((64 * (r + 2)) ^ 2 / 4096) := by
  let m := 64 * (r + 2)
  have hm : 2 ≤ m := by dsimp only [m]; omega
  have hm4_m8 : m ^ 4 ≤ m ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm8_pos : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m (by omega)
  have hbase : sz + csz + ne + 2 ≤ 2 ^ 21 * m ^ 8 := by
    have hconst : 2 ^ 20 + 2304 + 4 + 2 ≤ 2 ^ 21 := by decide
    have h1 := Nat.mul_le_mul_left 2304 hm4_m8
    have h2 := Nat.mul_le_mul_left 4 hm4_m8
    change sz ≤ 2 ^ 20 * m ^ 8 at hsz
    change csz ≤ 2304 * m ^ 4 at hcsz
    change ne ≤ 4 * m ^ 4 at hne
    calc sz + csz + ne + 2
        ≤ 2 ^ 20 * m ^ 8 + 2304 * m ^ 8 + 4 * m ^ 8 + 2 * m ^ 8 := by omega
      _ = (2 ^ 20 + 2304 + 4 + 2) * m ^ 8 := by ring
      _ ≤ 2 ^ 21 * m ^ 8 := Nat.mul_le_mul_right _ hconst
  have hm8_eq : m ^ 8 = 64 ^ 8 * (r + 2) ^ 8 := by dsimp only [m]; rw [Nat.mul_pow]
  refine ⟨?_, ?_⟩
  · calc c * (sz + csz + ne + 2) ^ k
        ≤ c * (2 ^ 21 * m ^ 8) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * (2 ^ 21 * 64 ^ 8 * (r + 2) ^ 8) ^ k := by rw [hm8_eq, ← Nat.mul_assoc]
      _ = c * (2 ^ 21 * 64 ^ 8) ^ k * (r + 2) ^ (8 * k) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  · apply Nat.pow_le_pow_right (by decide)
    have hm2 : m ^ 2 = 4096 * (r + 2) ^ 2 := by dsimp only [m]; ring
    change r ≤ m ^ 2 / 4096
    rw [hm2, Nat.mul_div_cancel_left _ (by decide)]
    have hsq : (r + 2) ^ 2 = r * r + 4 * r + 4 := by ring
    omega

/-- **Unconditional Non-Simulation of `NS`, `IPS_LIN`, and `IPS` over `ZMod 2` by `DAGRes`:**
General `dagResSystem` cannot `p`-simulate `nsCNFSystem (ZMod 2)`, `linearIPSCNFSystem (ZMod 2)`,
or `ipsCNFSystem (ZMod 2)`, witnessed unconditionally by `gridTseitinCNF m hm` (`2 ^ (m^2 / 4096)`
lower bound vs. `O(m^8)` algebraic refutations, `100%` `[propext, Quot.sound]`). -/
theorem dagRes_cannot_p_simulate_ips_zmod2 :
    ¬ PSimulates dagResSystem (nsCNFSystem (ZMod 2)) ∧
    ¬ PSimulates dagResSystem (linearIPSCNFSystem (ZMod 2)) ∧
    ¬ PSimulates dagResSystem (ipsCNFSystem (ZMod 2)) := by
  have hnot : ∀ (S : CNFProofSystem),
      (∀ (m : Nat) (hm : 2 ≤ m),
        ∃ π : S.Proof (gridTseitinCNF m hm), S.size π ≤ 2 ^ 20 * m ^ 8) →
      ¬ PSimulates dagResSystem S := by
    intro S hpoly ⟨c, k, hsim⟩
    obtain ⟨r, _, hr_exp⟩ := exp_dominates_poly (8 * k) (c * (2 ^ 21 * 64 ^ 8) ^ k)
    let m := 64 * (r + 2)
    have hm : 2 ≤ m := by dsimp only [m]; omega
    obtain ⟨πS, hπS⟩ := hpoly m hm
    obtain ⟨_, hcsz, hnumE⟩ := gridTseitin_clause_and_cnfSize_le m hm
    obtain ⟨πD, hπD⟩ := hsim πS
    obtain ⟨hup, hpow2⟩ := gridTseitin_arith_bound r c k _ _ _ hπS hcsz hnumE
    have hlb := gridTseitin_dag_resolution_lower_bound m hm πD
    exact absurd hlb (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hπD hup)
      (Nat.lt_of_lt_of_le hr_exp hpow2)))
  refine ⟨hnot _ (fun m hm => ?_), hnot _ (fun m hm => (ips_proves_gridTseitin_poly_size m hm).2.1),
    hnot _ (fun m hm => (ips_proves_gridTseitin_poly_size m hm).2.2)⟩
  obtain ⟨πN, hπN⟩ := (ips_proves_gridTseitin_poly_size m hm).1
  refine ⟨πN, ?_⟩
  have hm4_m8 : m ^ 4 ≤ m ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  calc πN.size ≤ 2048 * m ^ 4 := hπN
    _ ≤ 2 ^ 20 * m ^ 4 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2 ^ 20 * m ^ 8 := Nat.mul_le_mul_left _ hm4_m8

/-- **Unconditional Non-Simulation of `IPS Rat` and `IPS_LIN Rat` by Bounded-Depth `AC⁰`-Frege:**
For every alternation depth `d : Nat`, `ac0PKFregeSystem d` cannot `p`-simulate `ipsCNFSystem Rat`
or `linearIPSCNFSystem Rat`, combining our `O(n^3)` `IPS` refutation of `phpCNF n` with the
exponential `AC⁰`-Frege lower bound of `PNP.AC0FregePHPLowerBound`. -/
theorem ac0Frege_cannot_p_simulate_ips_rat (d : Nat) :
    ¬ PSimulates (ac0PKFregeSystem d) (ipsCNFSystem Rat) ∧
    ¬ PSimulates (ac0PKFregeSystem d) (linearIPSCNFSystem Rat) :=
  ⟨php_not_p_simulated _ _ 56 3 php_ips_total_le (fun c k => by
    obtain ⟨n, _, hn⟩ := PNP.AC0FregePHPLowerBound.ac0_frege_php_superpoly_lower_bound
      d (3 * k) (c * 56 ^ k)
    exact ⟨n, hn⟩),
   php_not_p_simulated _ _ 520 6 php_lin_total_le (fun c k => by
    obtain ⟨n, _, hn⟩ := PNP.AC0FregePHPLowerBound.ac0_frege_php_superpoly_lower_bound
      d (6 * k) (c * 520 ^ k)
    exact ⟨n, hn⟩)⟩

/-! ## Section 2: Grochow–Pitassi Polynomial-Size `IPS` Simulation of `FregeProof` & `EF` -/

/-! ### Part 2A: `BoolWire` Combinators for Algebraic Proof Compilation -/

/-- Shorthand for an `IPS` circuit builder `AlgBuilder R (n + axioms.length + n)`. -/
abbrev IPSBld (R : Type) {n : Nat} (axioms : List (AlgCircuit R n)) : Type :=
  AlgBuilder R (n + axioms.length + n)

/-- Pointwise evaluation of `ipsAxiomSub R axioms` in any `R`-algebra `S` at input `x`. -/
def ipsEvalAx {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S)
    (idx : Fin (n + axioms.length + n)) : S :=
  (ipsAxiomSub R axioms idx).evalHom ι x

/-- Invariant certifying that wire `w` of `b` is in-bounds, `PureInX` (independent of `y, z`), and
evaluates to `val` at `ipsEvalAx axioms ι x`. -/
structure PureWire {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S)
    (b : IPSBld R axioms) (w : Nat) (val : S) : Prop where
  lt : w < b.gates.length
  pure : PureInX b w
  ev : b.evalWire ι (ipsEvalAx axioms ι x) w = val

/-- Invariant certifying that wire `w` of `b` is in-bounds, `LinearInYZ` (homogeneous linear in
`(y, z)`), and evaluates to `val` at `ipsEvalAx axioms ι x`. -/
structure LinWire {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S)
    (b : IPSBld R axioms) (w : Nat) (val : S) : Prop where
  lt : w < b.gates.length
  lin : LinearInYZ b w
  ev : b.evalWire ι (ipsEvalAx axioms ι x) w = val

/-- Dual-wire invariant certifying that `dw.1` is a `PureWire` for `val` and `dw.2` is a `LinWire`
for its Booleanity defect `val ^ 2 - val`. -/
structure BoolWire {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S)
    (b : IPSBld R axioms) (dw : Nat × Nat) (val : S) : Prop where
  fP : PureWire axioms ι x b dw.1 val
  bL : LinWire axioms ι x b dw.2 (val ^ 2 - val)

/-- Monotonicity of `PureWire` along `AlgBuilder.IsPrefix`. -/
theorem PureWire.mono {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b₁ b₂ : IPSBld R axioms} {w : Nat} {val : S}
    (hp : b₁.IsPrefix b₂) (h : PureWire axioms ι x b₁ w val) :
    PureWire axioms ι x b₂ w val :=
  ⟨Nat.lt_of_lt_of_le h.lt hp.length_le, pureInX_mono hp h.lt h.pure,
    (hp.evalWire_eq h.lt ι _).trans h.ev⟩

/-- Monotonicity of `LinWire` along `AlgBuilder.IsPrefix`. -/
theorem LinWire.mono {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b₁ b₂ : IPSBld R axioms} {w : Nat} {val : S}
    (hp : b₁.IsPrefix b₂) (h : LinWire axioms ι x b₁ w val) :
    LinWire axioms ι x b₂ w val :=
  ⟨Nat.lt_of_lt_of_le h.lt hp.length_le, linearInYZ_mono hp h.lt h.lin,
    (hp.evalWire_eq h.lt ι _).trans h.ev⟩

/-- Monotonicity of `BoolWire` along `AlgBuilder.IsPrefix`. -/
theorem BoolWire.mono {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b₁ b₂ : IPSBld R axioms} {dw : Nat × Nat} {val : S}
    (hp : b₁.IsPrefix b₂) (h : BoolWire axioms ι x b₁ dw val) :
    BoolWire axioms ι x b₂ dw val :=
  ⟨h.fP.mono hp, h.bL.mono hp⟩

/-- Seeded wire `0` is a `PureWire` for `0`. -/
theorem pureZero_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) : PureWire axioms ι x b 0 0 :=
  ⟨by have := seeded_three_le hs; omega, (pureInX_const012 hs).1, (hs.base_wires ι _).2.1⟩

/-- Seeded wire `1` is a `PureWire` for `1`. -/
theorem pureOne_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) : PureWire axioms ι x b 1 1 :=
  ⟨by have := seeded_three_le hs; omega, (pureInX_const012 hs).2.1, (hs.base_wires ι _).2.2.1⟩

/-- Seeded wire `0` is a `LinWire` for `0`. -/
theorem linZero_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) : LinWire axioms ι x b 0 0 :=
  ⟨by have := seeded_three_le hs; omega, linearInYZ_zero hs, (hs.base_wires ι _).2.1⟩

/-- Seeded wire pair `(0, 0)` is a `BoolWire` for falsity `0` (truth `true`). -/
theorem dwTrue_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) : BoolWire axioms ι x b (0, 0) 0 :=
  ⟨pureZero_spec hs, ⟨by have := seeded_three_le hs; omega, linearInYZ_zero hs,
    by rw [(hs.base_wires ι _).2.1]; ring⟩⟩

/-- Seeded wire pair `(1, 0)` is a `BoolWire` for falsity `1` (truth `false`). -/
theorem dwFalse_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) : BoolWire axioms ι x b (1, 0) 1 :=
  ⟨pureOne_spec hs, ⟨by have := seeded_three_le hs; omega, linearInYZ_zero hs,
    by rw [(hs.base_wires ι _).2.1]; ring⟩⟩

/-- Emit `1 - w` for a `PureWire` in `2` gates. -/
def pureOneSub {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (w : Nat) : IPSBld R axioms × Nat :=
  b.emitOneSub w

/-- Specification of `pureOneSub`. -/
theorem pureOneSub_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) {w : Nat} {v : S}
    (hw : PureWire axioms ι x b w v) :
    let res := pureOneSub b w
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 2 ∧
    PureWire axioms ι x res.1 res.2 (1 - v) := by
  dsimp only [pureOneSub]
  have ho := b.emitOneSub_spec hs w ι (ipsEvalAx axioms ι x)
  exact ⟨ho.1, ho.2.1, ⟨ho.2.2.1, pureInX_emitOneSub hs hw.pure, by rw [ho.2.2.2.1, hw.ev]⟩⟩

/-- Emit `w₁ * w₂` for two `PureWire`s in `1` gate. -/
def pureMul {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (w₁ w₂ : Nat) : IPSBld R axioms × Nat :=
  b.emitMul w₁ w₂

/-- Specification of `pureMul`. -/
theorem pureMul_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} {w₁ w₂ : Nat} {v₁ v₂ : S}
    (h₁ : PureWire axioms ι x b w₁ v₁) (h₂ : PureWire axioms ι x b w₂ v₂) :
    let res := pureMul b w₁ w₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    PureWire axioms ι x res.1 res.2 (v₁ * v₂) := by
  dsimp only [pureMul]
  have hm := b.emitMul_spec w₁ w₂ ι (ipsEvalAx axioms ι x)
  exact ⟨hm.1, hm.2.1, ⟨hm.2.2.1, pureInX_emitMul h₁.pure h₂.pure,
    by rw [hm.2.2.2.1, h₁.ev, h₂.ev]⟩⟩

/-- Emit `-w` for a `LinWire` in `1` gate. -/
def linNeg {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (w : Nat) : IPSBld R axioms × Nat :=
  b.emitNeg w

/-- Specification of `linNeg`. -/
theorem linNeg_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) {w : Nat} {v : S}
    (hw : LinWire axioms ι x b w v) :
    let res := linNeg b w
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    LinWire axioms ι x res.1 res.2 (-v) := by
  dsimp only [linNeg]
  have hn := b.emitNeg_spec hs w ι (ipsEvalAx axioms ι x)
  exact ⟨hn.1, hn.2.1, ⟨hn.2.2.1, linearInYZ_emitNeg hs hw.lin, by rw [hn.2.2.2.1, hw.ev]⟩⟩

/-- Emit `w₁ + w₂` for two `LinWire`s in `1` gate. -/
def linAdd {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (w₁ w₂ : Nat) : IPSBld R axioms × Nat :=
  b.emitAdd w₁ w₂

/-- Specification of `linAdd`. -/
theorem linAdd_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} {w₁ w₂ : Nat} {v₁ v₂ : S}
    (h₁ : LinWire axioms ι x b w₁ v₁) (h₂ : LinWire axioms ι x b w₂ v₂) :
    let res := linAdd b w₁ w₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    LinWire axioms ι x res.1 res.2 (v₁ + v₂) := by
  dsimp only [linAdd]
  have ha := b.emitAdd_spec w₁ w₂ ι (ipsEvalAx axioms ι x)
  exact ⟨ha.1, ha.2.1, ⟨ha.2.2.1, linearInYZ_emitAdd h₁.lin h₂.lin,
    by rw [ha.2.2.2.1, h₁.ev, h₂.ev]⟩⟩

/-- Emit `wP * wL` (`PureWire` times `LinWire`) in `1` gate. -/
def linMulPure {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (wP wL : Nat) : IPSBld R axioms × Nat :=
  b.emitMul wP wL

/-- Specification of `linMulPure`. -/
theorem linMulPure_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} {wP wL : Nat} {p l : S}
    (hP : PureWire axioms ι x b wP p) (hL : LinWire axioms ι x b wL l) :
    let res := linMulPure b wP wL
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    LinWire axioms ι x res.1 res.2 (p * l) := by
  dsimp only [linMulPure]
  have hm := b.emitMul_spec wP wL ι (ipsEvalAx axioms ι x)
  exact ⟨hm.1, hm.2.1, ⟨hm.2.2.1, linearInYZ_emitMul_pure_left hP.pure hL.lin,
    by rw [hm.2.2.2.1, hP.ev, hL.ev]⟩⟩

/-- Negate a `BoolWire` (`v ↦ 1 - v`) in `2` gates, reusing the exact same Booleanity wire `dw.2`
via `(1 - v)^2 - (1 - v) = v^2 - v`. -/
def dwNot {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (dw : Nat × Nat) : IPSBld R axioms × (Nat × Nat) :=
  let s := pureOneSub b dw.1
  (s.1, (s.2, dw.2))

/-- Specification of `dwNot`. -/
theorem dwNot_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) {dw : Nat × Nat} {v : S}
    (hdw : BoolWire axioms ι x b dw v) :
    let res := dwNot b dw
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 2 ∧
    BoolWire axioms ι x res.1 res.2 (1 - v) := by
  dsimp only [dwNot]
  have ho := pureOneSub_spec hs hdw.fP
  have hbL := hdw.bL.mono ho.1
  refine ⟨ho.1, ho.2.1, ⟨ho.2.2, ⟨hbL.lt, hbL.lin, ?_⟩⟩⟩
  rw [hbL.ev]; ring

/-- Multiply two `BoolWire`s (`(v₁, v₂) ↦ v₁ * v₂`) in `5` gates via
`(v₁ * v₂)^2 - v₁ * v₂ = v₁^2 * (v₂^2 - v₂) + v₂ * (v₁^2 - v₁)`. -/
def dwMul {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (dw₁ dw₂ : Nat × Nat) : IPSBld R axioms × (Nat × Nat) :=
  let s1 := pureMul b dw₁.1 dw₂.1
  let s2 := pureMul s1.1 dw₁.1 dw₁.1
  let s3 := linMulPure s2.1 s2.2 dw₂.2
  let s4 := linMulPure s3.1 dw₂.1 dw₁.2
  let s5 := linAdd s4.1 s3.2 s4.2
  (s5.1, (s1.2, s5.2))

/-- Specification of `dwMul`. -/
theorem dwMul_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} {dw₁ dw₂ : Nat × Nat} {v₁ v₂ : S}
    (h₁ : BoolWire axioms ι x b dw₁ v₁) (h₂ : BoolWire axioms ι x b dw₂ v₂) :
    let res := dwMul b dw₁ dw₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 5 ∧
    BoolWire axioms ι x res.1 res.2 (v₁ * v₂) := by
  dsimp only [dwMul]
  have hs1 := pureMul_spec h₁.fP h₂.fP
  have hs2 := pureMul_spec (h₁.fP.mono hs1.1) (h₁.fP.mono hs1.1)
  have hp12 := hs1.1.trans hs2.1
  have hs3 := linMulPure_spec hs2.2.2 (h₂.bL.mono hp12)
  have hp13 := hp12.trans hs3.1
  have hs4 := linMulPure_spec (h₂.fP.mono hp13) (h₁.bL.mono hp13)
  have hs5 := linAdd_spec (hs3.2.2.mono hs4.1) hs4.2.2
  have hp25 := hs2.1.trans (hs3.1.trans (hs4.1.trans hs5.1))
  refine ⟨hs1.1.trans hp25, ?_, ⟨hs1.2.2.mono hp25, ⟨hs5.2.2.lt, hs5.2.2.lin, ?_⟩⟩⟩
  · rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]
  · rw [hs5.2.2.ev]; ring

/-- Emit implication falsity `(1 - v₁) * v₂` for two `BoolWire`s in `7` gates. -/
def dwImpFalse {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (dw₁ dw₂ : Nat × Nat) : IPSBld R axioms × (Nat × Nat) :=
  let s1 := dwNot b dw₁
  dwMul s1.1 s1.2 dw₂

/-- Specification of `dwImpFalse`. -/
theorem dwImpFalse_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    {b : IPSBld R axioms} (hs : b.Seeded) {dw₁ dw₂ : Nat × Nat} {v₁ v₂ : S}
    (h₁ : BoolWire axioms ι x b dw₁ v₁) (h₂ : BoolWire axioms ι x b dw₂ v₂) :
    let res := dwImpFalse b dw₁ dw₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 7 ∧
    BoolWire axioms ι x res.1 res.2 ((1 - v₁) * v₂) := by
  have hs1 := dwNot_spec hs h₁
  have hs2 := dwMul_spec hs1.2.2 (h₂.mono hs1.1)
  refine ⟨hs1.1.trans hs2.1, ?_, hs2.2.2⟩
  change (dwMul _ _ _).1.gates.length = _
  rw [hs2.2.1, hs1.2.1]

private def emitBaseBoolList {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (b : IPSBld R axioms) :
    List (Fin n) → IPSBld R axioms × List (Nat × Nat)
  | [] => (b, [])
  | i :: is =>
      let s_f := pureOneSub b (3 + i.val)
      let s_z := s_f.1.emitVar ⟨n + axioms.length + i.val, by omega⟩
      let tl := emitBaseBoolList axioms s_z.1 is
      (tl.1, (s_f.2, s_z.2) :: tl.2)

/-- Initialize a seeded `IPS` builder together with `n` base-variable `BoolWire`s `(1 - x_i, z_i)`
in `3 + 4 * n` gates. -/
def initBaseBoolBuilder (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) : IPSBld R axioms × List (Nat × Nat) :=
  emitBaseBoolList axioms (initIPSBuilder R n axioms.length) (List.finRange n)

/-- Specification of `initBaseBoolBuilder`. -/
theorem initBaseBoolBuilder_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S) :
    let res := initBaseBoolBuilder R axioms
    res.1.Seeded ∧
    res.1.gates.length = 3 + 4 * n ∧
    res.2.length = n ∧
    ∀ i : Fin n, BoolWire axioms ι x res.1 (res.2.getD i.val (1, 0)) (1 - x i) := by
  have hb₀ := initIPSBuilder_spec R n axioms.length
  let b₀ := initIPSBuilder R n axioms.length
  have haux : ∀ (us : List (Fin n)) {b : IPSBld R axioms} (hs : b.Seeded)
      (h3n : 3 + n ≤ b.gates.length)
      (hbase : ∀ u : Fin n, PureWire axioms ι x b (3 + u.val) (x u)),
      let r := emitBaseBoolList axioms b us
      b.IsPrefix r.1 ∧
      r.1.gates.length = b.gates.length + 3 * us.length ∧
      r.2.length = us.length ∧
      ∀ (k : Nat) (hk : k < us.length),
        BoolWire axioms ι x r.1 (r.2.getD k (1, 0)) (1 - x (us[k]'hk)) := by
    intro us
    induction us with
    | nil =>
        intro b _ _ _
        exact ⟨AlgBuilder.IsPrefix.refl b, by simp [emitBaseBoolList], rfl,
          fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    | cons i is ih =>
        intro b hs h3n hbase
        dsimp only [emitBaseBoolList]
        have hf := pureOneSub_spec hs (hbase i)
        let s_f := pureOneSub b (3 + i.val)
        let zIdx : Fin (n + axioms.length + n) := ⟨n + axioms.length + i.val, by omega⟩
        have hz := s_f.1.emitVar_spec zIdx ι (ipsEvalAx axioms ι x)
        let s_z := s_f.1.emitVar zIdx
        have hz_lin : LinWire axioms ι x s_z.1 s_z.2 ((1 - x i) ^ 2 - (1 - x i)) := by
          refine ⟨hz.2.2.1, linearInYZ_emitVarZ s_f.1 i, ?_⟩
          rw [hz.2.2.2.1]
          dsimp only [ipsEvalAx, ipsAxiomSub, zIdx]
          have h1 : ¬ (n + axioms.length + i.val < n) := by omega
          have h2 : ¬ (n + axioms.length + i.val < n + axioms.length) := by omega
          simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
          rw [evalHom_boolAxiomCircuit]; ring
        have hdw_i : BoolWire axioms ι x s_z.1 (s_f.2, s_z.2) (1 - x i) :=
          ⟨hf.2.2.mono hz.1, hz_lin⟩
        have hp_step := hf.1.trans hz.1
        have htl := ih (hs.mono hp_step) (Nat.le_trans h3n hp_step.length_le)
          (fun u => (hbase u).mono hp_step)
        refine ⟨hp_step.trans htl.1, ?_, congrArg (· + 1) htl.2.2.1, ?_⟩
        · change (emitBaseBoolList axioms s_z.1 is).1.gates.length = _
          rw [htl.2.1, hz.2.1, hf.2.1, List.length_cons]; ring
        · intro k hk
          cases k with
          | zero =>
              rw [List.getD_eq_getElem?_getD, List.getElem?_cons_zero]
              exact hdw_i.mono htl.1
          | succ k' =>
              have hk' : k' < is.length := Nat.lt_of_succ_lt_succ hk
              rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              exact htl.2.2.2 k' hk'
  have hbase₀ : ∀ u : Fin n, PureWire axioms ι x b₀ (3 + u.val) (x u) := fun u => by
    refine ⟨by rw [hb₀.2.1]; exact Nat.add_lt_add_left u.isLt 3, (hb₀.2.2.1 u).1, ?_⟩
    rw [hb₀.2.2.2 ι (ipsEvalAx axioms ι x) u]
    dsimp only [ipsEvalAx, ipsAxiomSub]
    simp only [u.isLt, ↓reduceDIte, AlgCircuit.evalHom_var]
  have hr := haux (List.finRange n) hb₀.1 (by rw [hb₀.2.1]) hbase₀
  dsimp only [initBaseBoolBuilder]
  refine ⟨hb₀.1.mono hr.1, ?_, by rw [hr.2.2.1, List.length_finRange], fun i => ?_⟩
  · rw [hr.2.1, hb₀.2.1, List.length_finRange]; ring
  · have hbw := hr.2.2.2 i.val (by rw [List.length_finRange]; exact i.isLt)
    rwa [List.getElem_finRange] at hbw

/-! ### Part 2B: Polynomial-Size `IPS` Simulation of Extended Frege (`EF`) & `FregeProof` -/

/-- AST symbol size of an implicational `FregeFormula N` (`var` and `falsum` count as `1`). -/
def fregeFormSize {N : Nat} : FregeFormula N → Nat
  | .var _ | .falsum => 1
  | .imp φ ψ => 1 + fregeFormSize φ + fregeFormSize ψ

/-- Every `FregeFormula` has positive `fregeFormSize`. -/
theorem fregeFormSize_pos {N : Nat} : ∀ φ : FregeFormula N, 1 ≤ fregeFormSize φ
  | .var _ | .falsum => Nat.le_refl 1
  | .imp _ _ => by dsimp only [fregeFormSize]; omega

/-- Total symbol size of an Extended Frege derivation `EFDeriv hyps goal`: sum of extension-formula
symbol sizes, derived-line symbol sizes along `efRun`, plus `π.size + 1`. -/
def efDerivSymbolSize {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : EFDeriv hyps goal) : Nat :=
  (π.extDefs.map fregeFormSize).sum +
    ((efRun π.extDefs [] π.steps).map fregeFormSize).sum + π.size + 1

/-- Total symbol size of a Hilbert `FregeProof cnf`: sum of derived-line symbol sizes plus `π.size + 1`. -/
def fregeProofSymbolSize {n : Nat} {cnf : CNF n} (π : FregeProof cnf) : Nat :=
  efDerivSymbolSize (fregeToEF π)

/-- Extended Frege (`EFProof`) equipped with total formula symbol size `efDerivSymbolSize`,
packaged as a `CNFProofSystem`. -/
def efSymbolSystem : CNFProofSystem where
  Proof := EFProof
  size := efDerivSymbolSize
  sound := ef_sound

/-- Hilbert `FregeProof` equipped with total formula symbol size `fregeProofSymbolSize`,
packaged as a `CNFProofSystem`. -/
def fregeSymbolSystem : CNFProofSystem where
  Proof := FregeProof
  size := fregeProofSymbolSize
  sound := fregeSystem.sound

private def fregeFalseVal {S : Type} [CommRing S] {N : Nat} (v : Fin N → S) :
    FregeFormula N → S
  | .var u => v u
  | .falsum => 1
  | .imp φ ψ => (1 - fregeFalseVal v φ) * fregeFalseVal v ψ

private theorem fregeFalseVal_congr_lt {S : Type} [CommRing S] {N : Nat}
    {v₁ v₂ : Fin N → S} {bound : Nat} (hagree : ∀ u : Fin N, u.val < bound → v₁ u = v₂ u) :
    ∀ (φ : FregeFormula N), formulaUsesVarsLt bound φ = true →
      fregeFalseVal v₁ φ = fregeFalseVal v₂ φ
  | .var u, h => hagree u (of_decide_eq_true h)
  | .falsum, _ => rfl
  | .imp φ ψ, h => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at h
      simp only [fregeFalseVal, fregeFalseVal_congr_lt hagree φ h.1,
        fregeFalseVal_congr_lt hagree ψ h.2]

private theorem fregeFalseVal_lift {S : Type} [CommRing S] {n m : Nat}
    (vBase : Fin n → S) (vExt : Fin (n + m) → S)
    (hagree : ∀ i : Fin n, vExt (Fin.castAdd m i) = vBase i) :
    ∀ φ : FregeFormula n, fregeFalseVal vExt (liftFormula m φ) = fregeFalseVal vBase φ
  | .var i => hagree i
  | .falsum => rfl
  | .imp φ ψ => by
      simp only [liftFormula, fregeFalseVal,
        fregeFalseVal_lift vBase vExt hagree φ, fregeFalseVal_lift vBase vExt hagree ψ]

private theorem fregeFalseVal_clauseToFrege {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ c : Clause n,
      fregeFalseVal (fun i => 1 - x i) (clauseToFrege c) = (clauseToCircuit R c).evalHom ι x
  | [] => by simp only [clauseToFrege, fregeFalseVal, evalHom_clauseToCircuit, List.map_nil, List.prod_nil]
  | l :: ls => by
      rw [evalHom_clauseToCircuit]
      simp only [clauseToFrege, fregeFalseVal, FregeFormula.neg, litToFrege,
        List.map_cons, List.prod_cons]
      rw [fregeFalseVal_clauseToFrege (R := R) ι x ls, ← evalHom_clauseToCircuit (R := R)]
      cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, fregeFalseVal] <;> ring

private def emitFregeFormFalse {R : Type} {n N : Nat} {axioms : List (AlgCircuit R n)}
    (dwVars : Fin N → Nat × Nat) (b : IPSBld R axioms) :
    FregeFormula N → IPSBld R axioms × (Nat × Nat)
  | .var u => (b, dwVars u)
  | .falsum => (b, (1, 0))
  | .imp φ ψ =>
      let s1 := emitFregeFormFalse dwVars b φ
      let s2 := emitFregeFormFalse dwVars s1.1 ψ
      dwImpFalse s2.1 s1.2 s2.2

private theorem emitFregeFormFalse_spec {R S : Type} [CommRing R] [CommRing S] {n N : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwVars : Fin N → Nat × Nat) (v : Fin N → S) :
    ∀ (φ : FregeFormula N) {b : IPSBld R axioms}, b.Seeded →
      (∀ u : Fin N, u.val < N → BoolWire axioms ι x b (dwVars u) (v u)) →
      let res := emitFregeFormFalse dwVars b φ
      b.IsPrefix res.1 ∧
      res.1.gates.length + 7 ≤ b.gates.length + 7 * fregeFormSize φ ∧
      BoolWire axioms ι x res.1 res.2 (fregeFalseVal v φ)
  | .var u, b, _, hvars =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitFregeFormFalse, fregeFormSize]; omega, hvars u u.isLt⟩
  | .falsum, b, hs, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitFregeFormFalse, fregeFormSize]; omega, dwFalse_spec hs⟩
  | .imp φ ψ, b, hs, hvars => by
      dsimp only [emitFregeFormFalse, fregeFormSize, fregeFalseVal]
      have hs1 := emitFregeFormFalse_spec dwVars v φ hs hvars
      have hs2 := emitFregeFormFalse_spec dwVars v ψ (hs.mono hs1.1)
        (fun u hu => (hvars u hu).mono hs1.1)
      have himp := dwImpFalse_spec (hs.mono (hs1.1.trans hs2.1))
        (hs1.2.2.mono hs2.1) hs2.2.2
      refine ⟨hs1.1.trans (hs2.1.trans himp.1), ?_, himp.2.2⟩
      have hl1 := hs1.2.1
      have hl2 := hs2.2.1
      have hl3 := himp.2.1
      omega

private theorem emitFregeFormFalse_spec_lt {R S : Type} [CommRing R] [CommRing S] {n N : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwVars : Fin N → Nat × Nat) (v : Fin N → S) (bound : Nat) :
    ∀ (φ : FregeFormula N), formulaUsesVarsLt bound φ = true →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ u : Fin N, u.val < bound → BoolWire axioms ι x b (dwVars u) (v u)) →
      let res := emitFregeFormFalse dwVars b φ
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 7 * fregeFormSize φ ∧
      BoolWire axioms ι x res.1 res.2 (fregeFalseVal v φ)
  | .var u, hlt, b, _, hvars =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitFregeFormFalse, fregeFormSize]; omega,
        hvars u (of_decide_eq_true hlt)⟩
  | .falsum, _, b, hs, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitFregeFormFalse, fregeFormSize]; omega,
        dwFalse_spec hs⟩
  | .imp φ ψ, hlt, b, hs, hvars => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at hlt
      dsimp only [emitFregeFormFalse, fregeFormSize, fregeFalseVal]
      have hs1 := emitFregeFormFalse_spec_lt dwVars v bound φ hlt.1 hs hvars
      have hs2 := emitFregeFormFalse_spec_lt dwVars v bound ψ hlt.2 (hs.mono hs1.1)
        (fun u hu => (hvars u hu).mono hs1.1)
      have himp := dwImpFalse_spec (hs.mono (hs1.1.trans hs2.1))
        (hs1.2.2.mono hs2.1) hs2.2.2
      refine ⟨hs1.1.trans (hs2.1.trans himp.1), ?_, himp.2.2⟩
      have hl1 := hs1.2.1
      have hl2 := hs2.2.1
      have hl3 := himp.2.1
      omega

private def efExtValSeq {S : Type} [CommRing S] {N : Nat} (acc : List S) :
    List (FregeFormula N) → List S
  | [] => acc
  | ψ :: rest =>
      let vCur : Fin N → S := fun u => acc.getD u.val 1
      efExtValSeq (acc ++ [fregeFalseVal vCur ψ]) rest

private theorem efExtValSeq_length {S : Type} [CommRing S] {N : Nat}
    (acc : List S) (defs : List (FregeFormula N)) :
    (efExtValSeq acc defs).length = acc.length + defs.length := by
  induction defs generalizing acc with
  | nil => rfl
  | cons ψ rest ih =>
      rw [efExtValSeq, ih, List.length_append, List.length_singleton, List.length_cons,
        Nat.add_assoc, Nat.add_comm 1]

private theorem efExtValSeq_prefix {S : Type} [CommRing S] {N : Nat}
    (acc : List S) (defs : List (FregeFormula N)) (k : Nat) (hk : k < acc.length) :
    (efExtValSeq acc defs).getD k 1 = acc.getD k 1 := by
  induction defs generalizing acc with
  | nil => rfl
  | cons ψ rest ih =>
      rw [efExtValSeq, ih _ (Nat.lt_of_lt_of_le hk (by rw [List.length_append]; exact Nat.le_add_right _ _))]
      exact list_getD_append_left hk

private def emitEFExtDefs {R : Type} {n m : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) (dwAcc : List (Nat × Nat)) :
    List (FregeFormula (n + m)) → IPSBld R axioms × List (Nat × Nat)
  | [] => (b, dwAcc)
  | ψ :: rest =>
      let s := emitFregeFormFalse (fun u => dwAcc.getD u.val (1, 0)) b ψ
      emitEFExtDefs s.1 (dwAcc ++ [s.2]) rest

private theorem emitEFExtDefs_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S} :
    ∀ (defs : List (FregeFormula (n + m))) (idx : Nat)
      (dwAcc : List (Nat × Nat)) (vAcc : List S) {b : IPSBld R axioms},
      b.Seeded → dwAcc.length = n + idx → vAcc.length = n + idx →
      extDefsValid n m idx defs = true →
      (∀ k < n + idx, BoolWire axioms ι x b (dwAcc.getD k (1, 0)) (vAcc.getD k 1)) →
      let res := emitEFExtDefs b dwAcc defs
      let vFinal : Fin (n + m) → S := fun u => (efExtValSeq vAcc defs).getD u.val 1
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 7 * (defs.map fregeFormSize).sum ∧
      res.2.length = n + idx + defs.length ∧
      (∀ k < n + idx + defs.length,
        BoolWire axioms ι x res.1 (res.2.getD k (1, 0)) ((efExtValSeq vAcc defs).getD k 1)) ∧
      (∀ j < defs.length,
        (efExtValSeq vAcc defs).getD (n + idx + j) 1 =
          fregeFalseVal vFinal (defs.getD j .falsum)) := by
  intro defs
  induction defs with
  | nil =>
      intro idx dwAcc vAcc b _ hlen_dw _ _ hacc
      dsimp only [emitEFExtDefs, efExtValSeq]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, hlen_dw, hacc,
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | cons ψ rest ih =>
      intro idx dwAcc vAcc b hs hlen_dw hlen_v hval hacc
      simp only [extDefsValid, Bool.and_eq_true] at hval
      dsimp only [emitEFExtDefs, efExtValSeq]
      let vCur : Fin (n + m) → S := fun u => vAcc.getD u.val 1
      have hsψ := emitFregeFormFalse_spec_lt
        (fun u : Fin (n + m) => dwAcc.getD u.val (1, 0)) vCur (n + idx) ψ hval.1 hs
        (fun u hu => hacc u.val hu)
      let s := emitFregeFormFalse (fun u => dwAcc.getD u.val (1, 0)) b ψ
      let dwAcc' := dwAcc ++ [s.2]
      let vAcc' := vAcc ++ [fregeFalseVal vCur ψ]
      have hacc' : ∀ k < n + (idx + 1),
          BoolWire axioms ι x s.1 (dwAcc'.getD k (1, 0)) (vAcc'.getD k 1) := by
        intro k hk
        by_cases hk_lt : k < n + idx
        · rw [list_getD_append_left (hlen_dw ▸ hk_lt), list_getD_append_left (hlen_v ▸ hk_lt)]
          exact (hacc k hk_lt).mono hsψ.1
        · have hkeq : k = n + idx := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hk_lt)
          subst hkeq
          rw [show dwAcc'.getD (n + idx) (1, 0) = s.2 from
              hlen_dw ▸ list_getD_append_singleton_self,
            show vAcc'.getD (n + idx) 1 = fregeFalseVal vCur ψ from
              hlen_v ▸ list_getD_append_singleton_self]
          exact hsψ.2.2
      have hih := ih (idx + 1) dwAcc' vAcc' (hs.mono hsψ.1)
        (by rw [List.length_append, List.length_singleton, hlen_dw, Nat.add_assoc])
        (by rw [List.length_append, List.length_singleton, hlen_v, Nat.add_assoc])
        hval.2 hacc'
      refine ⟨hsψ.1.trans hih.1, ?_,
        by have hlen_ih := hih.2.2.1; dsimp only [dwAcc', s] at hlen_ih; simp only [List.length_cons]; omega,
        fun k hk => hih.2.2.2.1 k (by simp only [List.length_cons] at hk; omega), ?_⟩
      · have hl1 := hsψ.2.1
        have hl2 := hih.2.1
        dsimp only [dwAcc', s] at hl2
        simp only [List.map_cons, List.sum_cons]; omega
      · intro j hj
        cases j with
        | zero =>
            have hpref := efExtValSeq_prefix vAcc' rest (n + idx)
              (by rw [List.length_append, List.length_singleton, hlen_v]; omega)
            have hv0 : vAcc'.getD (n + idx) 1 = fregeFalseVal vCur ψ :=
              hlen_v ▸ list_getD_append_singleton_self
            simp only [Nat.add_zero, List.getD_cons_zero]
            exact hpref.trans (hv0.trans (fregeFalseVal_congr_lt (v₁ := vCur)
              (v₂ := fun u => (efExtValSeq vAcc' rest).getD u.val 1) (fun u hu => by
                have hu_v : u.val < vAcc.length := hlen_v ▸ hu
                have hu_lt : u.val < vAcc'.length :=
                  Nat.lt_of_lt_of_le hu_v (by rw [List.length_append]; exact Nat.le_add_right _ _)
                have h1 := efExtValSeq_prefix vAcc' rest u.val hu_lt
                have h2 : vAcc'.getD u.val 1 = vAcc.getD u.val 1 := list_getD_append_left hu_v
                exact (h1.trans h2).symm)
              ψ hval.1))
        | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have heq_idx : n + idx + (j' + 1) = n + (idx + 1) + j' := by omega
            rw [heq_idx, List.getD_cons_succ]
            exact hih.2.2.2.2 j' hj'

private def findClauseForFrege {n : Nat} : CNF n → FregeFormula n → Clause n
  | [], _ => []
  | c :: cs, φ => if clauseToFrege c = φ then c else findClauseForFrege cs φ

private theorem findClauseForFrege_spec {n : Nat} :
    ∀ {cnf : CNF n} {φ : FregeFormula n}, φ ∈ cnf.map clauseToFrege →
      findClauseForFrege cnf φ ∈ cnf ∧ clauseToFrege (findClauseForFrege cnf φ) = φ
  | [], _, h => nomatch h
  | c :: cs, φ, h => by
      dsimp only [findClauseForFrege]
      by_cases heq : clauseToFrege c = φ
      · simp only [heq, ↓reduceIte, and_true]
        exact List.mem_cons_self
      · simp only [heq, ↓reduceIte]
        have htl : φ ∈ cs.map clauseToFrege := by
          rcases List.mem_cons.mp h with hhd | hmem
          · exact False.elim (heq hhd.symm)
          · exact hmem
        obtain ⟨hm, hcf⟩ := findClauseForFrege_spec htl
        exact ⟨List.mem_cons_of_mem c hm, hcf⟩

private def emitEFStep {R : Type} [CommRing R] {n m : Nat} (cnf : CNF n)
    (_extDefs : List (FregeFormula (n + m))) (dwVars : Fin (n + m) → Nat × Nat)
    (prev : List (FregeFormula (n + m))) (prevWires : List Nat)
    (b : IPSBld R (cnfToPolySystem R cnf)) :
    EFStep n m → IPSBld R (cnfToPolySystem R cnf) × Nat
  | .hyp φ => emitCNFClauseY R cnf b (findClauseForFrege cnf φ)
  | .extFwd i | .extBwd i =>
      if h : i < m then linNeg b (dwVars ⟨n + i, Nat.add_lt_add_left h n⟩).2 else (b, 0)
  | .axK φ ψ =>
      let sφ := emitFregeFormFalse dwVars b φ
      let sψ := emitFregeFormFalse dwVars sφ.1 ψ
      let s1mb := pureOneSub sψ.1 sψ.2.1
      let sprod := linMulPure s1mb.1 s1mb.2 sφ.2.2
      linNeg sprod.1 sprod.2
  | .axDN φ =>
      let sφ := emitFregeFormFalse dwVars b φ
      linNeg sφ.1 sφ.2.2
  | .axS φ ψ χ =>
      let sφ := emitFregeFormFalse dwVars b φ
      let sψ := emitFregeFormFalse dwVars sφ.1 ψ
      let sχ := emitFregeFormFalse dwVars sψ.1 χ
      let sψχ := dwImpFalse sχ.1 sψ.2 sχ.2
      let sU := dwImpFalse sψχ.1 sφ.2 sψχ.2
      let snegBU := linNeg sU.1 sU.2.2
      let s1mU := pureOneSub snegBU.1 sU.2.1
      let sbc := pureMul s1mU.1 sψ.2.1 sχ.2.1
      let s1mUbc := pureMul sbc.1 s1mU.2 sbc.2
      let sterm2 := linMulPure s1mUbc.1 s1mUbc.2 sφ.2.2
      let sneg2 := linNeg sterm2.1 sterm2.2
      linAdd sneg2.1 snegBU.2 sneg2.2
  | .mp i j =>
      match prev.getD j .falsum with
      | .imp _ ψ =>
          let sψ := emitFregeFormFalse dwVars b ψ
          let sm := linMulPure sψ.1 sψ.2.1 (prevWires.getD i 0)
          linAdd sm.1 (prevWires.getD j 0) sm.2
      | _ => (b, 0)

private theorem emitEFStep_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) (_hextLen : extDefs.length = m)
    (dwVars : Fin (n + m) → Nat × Nat) (ι : R →+* S) (x : Fin n → S)
    (vExt : Fin (n + m) → S)
    (hvBase : ∀ i : Fin n, vExt (Fin.castAdd m i) = 1 - x i)
    (hvExt : ∀ k : Fin m, vExt ⟨n + k.val, by omega⟩ = fregeFalseVal vExt (extDefs.getD k.val .falsum))
    (prev : List (FregeFormula (n + m))) (prevWires : List Nat)
    {b : IPSBld R (cnfToPolySystem R cnf)} (hs : b.Seeded)
    (hdw : ∀ u : Fin (n + m), BoolWire (cnfToPolySystem R cnf) ι x b (dwVars u) (vExt u))
    (_hpw_len : prevWires.length = prev.length)
    (hpw : ∀ idx < prev.length,
      LinWire (cnfToPolySystem R cnf) ι x b (prevWires.getD idx 0)
        (fregeFalseVal vExt (prev.getD idx .falsum)))
    (step : EFStep n m) (hval : step.isValid (cnf.map clauseToFrege) extDefs prev = true) :
    let res := emitEFStep cnf extDefs dwVars prev prevWires b step
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 9 * fregeFormSize (step.formula extDefs prev) ∧
    LinWire (cnfToPolySystem R cnf) ι x res.1 res.2
      (fregeFalseVal vExt (step.formula extDefs prev)) := by
  let axioms := cnfToPolySystem R cnf
  cases step with
  | hyp φ =>
      have hmem : φ ∈ cnf.map clauseToFrege := of_decide_eq_true hval
      obtain ⟨hc_mem, hc_eq⟩ := findClauseForFrege_spec hmem
      have hy := emitCNFClauseY_spec cnf (findClauseForFrege cnf φ) hc_mem b ι x
      have hpos := fregeFormSize_pos (liftFormula m φ)
      dsimp only [emitEFStep, EFStep.formula]
      refine ⟨hy.1, by have := hy.2.1; omega, ⟨hy.2.2.1, hy.2.2.2.1, ?_⟩⟩
      unfold ipsEvalAx
      rw [hy.2.2.2.2, ← fregeFalseVal_clauseToFrege (R := R) ι x, hc_eq,
        ← fregeFalseVal_lift (fun i => 1 - x i) vExt hvBase φ]
  | extFwd i | extBwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true] at hval
      have him : i < m := of_decide_eq_true hval.1
      dsimp only [emitEFStep, EFStep.formula]
      simp only [him, ↓reduceDIte]
      have hn := linNeg_spec hs (hdw ⟨n + i, Nat.add_lt_add_left him n⟩).bL
      have hpos := fregeFormSize_pos (extDefs.getD i .falsum)
      refine ⟨hn.1, by rw [hn.2.1]; dsimp only [fregeFormSize]; omega,
        ⟨hn.2.2.lt, hn.2.2.lin, ?_⟩⟩
      rw [hn.2.2.ev]; dsimp only [fregeFalseVal]
      have hve := hvExt ⟨i, him⟩
      dsimp only at hve; rw [← hve]; ring
  | axK φ ψ =>
      dsimp only [emitEFStep, EFStep.formula]
      have hsφ := emitFregeFormFalse_spec dwVars vExt φ hs (fun u _ => hdw u)
      have hsψ := emitFregeFormFalse_spec dwVars vExt ψ (hs.mono hsφ.1)
        (fun u _ => (hdw u).mono hsφ.1)
      have hp1 := hsφ.1.trans hsψ.1
      have hs1mb := pureOneSub_spec (hs.mono hp1) hsψ.2.2.fP
      have hsprod := linMulPure_spec hs1mb.2.2 ((hsφ.2.2.bL.mono hsψ.1).mono hs1mb.1)
      have hp2 := hp1.trans (hs1mb.1.trans hsprod.1)
      have hsn := linNeg_spec (hs.mono hp2) hsprod.2.2
      refine ⟨hp2.trans hsn.1, ?_, ⟨hsn.2.2.lt, hsn.2.2.lin, ?_⟩⟩
      · have := fregeFormSize_pos φ; have := fregeFormSize_pos ψ
        have := hsφ.2.1; have := hsψ.2.1; have := hs1mb.2.1; have := hsprod.2.1; have := hsn.2.1
        dsimp only [fregeFormSize]; omega
      · rw [hsn.2.2.ev]; dsimp only [fregeFalseVal]; ring
  | axDN φ =>
      dsimp only [emitEFStep, EFStep.formula]
      have hsφ := emitFregeFormFalse_spec dwVars vExt φ hs (fun u _ => hdw u)
      have hsn := linNeg_spec (hs.mono hsφ.1) hsφ.2.2.bL
      refine ⟨hsφ.1.trans hsn.1, ?_, ⟨hsn.2.2.lt, hsn.2.2.lin, ?_⟩⟩
      · have := fregeFormSize_pos φ; have := hsφ.2.1; have := hsn.2.1
        dsimp only [fregeFormSize, FregeFormula.neg]; omega
      · rw [hsn.2.2.ev]; dsimp only [fregeFalseVal, FregeFormula.neg]; ring
  | axS φ ψ χ =>
      dsimp only [emitEFStep, EFStep.formula]
      have hsφ := emitFregeFormFalse_spec dwVars vExt φ hs (fun u _ => hdw u)
      have hsψ := emitFregeFormFalse_spec dwVars vExt ψ (hs.mono hsφ.1)
        (fun u _ => (hdw u).mono hsφ.1)
      have hp1 := hsφ.1.trans hsψ.1
      have hsχ := emitFregeFormFalse_spec dwVars vExt χ (hs.mono hp1)
        (fun u _ => (hdw u).mono hp1)
      have hp2 := hp1.trans hsχ.1
      have hsψχ := dwImpFalse_spec (hs.mono hp2) (hsψ.2.2.mono hsχ.1) hsχ.2.2
      have hp3 := hp2.trans hsψχ.1
      have hsU := dwImpFalse_spec (hs.mono hp3)
        ((hsφ.2.2.mono (hsψ.1.trans hsχ.1)).mono hsψχ.1) hsψχ.2.2
      have hp4 := hp3.trans hsU.1
      have hsnegBU := linNeg_spec (hs.mono hp4) hsU.2.2.bL
      have hp5 := hp4.trans hsnegBU.1
      have hs1mU := pureOneSub_spec (hs.mono hp5) (hsU.2.2.fP.mono hsnegBU.1)
      have hp6 := hp5.trans hs1mU.1
      have hp_ψ_6 := hsχ.1.trans (hsψχ.1.trans (hsU.1.trans (hsnegBU.1.trans hs1mU.1)))
      have hp_χ_6 := hsψχ.1.trans (hsU.1.trans (hsnegBU.1.trans hs1mU.1))
      have hsbc := pureMul_spec (hsψ.2.2.fP.mono hp_ψ_6) (hsχ.2.2.fP.mono hp_χ_6)
      have hp7 := hp6.trans hsbc.1
      have hs1mUbc := pureMul_spec (hs1mU.2.2.mono hsbc.1) hsbc.2.2
      have hp8 := hp7.trans hs1mUbc.1
      have hp_φ_8 := hsψ.1.trans (hp_ψ_6.trans (hsbc.1.trans hs1mUbc.1))
      have hsterm2 := linMulPure_spec hs1mUbc.2.2 (hsφ.2.2.bL.mono hp_φ_8)
      have hp9 := hp8.trans hsterm2.1
      have hsneg2 := linNeg_spec (hs.mono hp9) hsterm2.2.2
      have hp_nBU_n2 := hs1mU.1.trans (hsbc.1.trans (hs1mUbc.1.trans (hsterm2.1.trans hsneg2.1)))
      have hsadd := linAdd_spec (hsnegBU.2.2.mono hp_nBU_n2) hsneg2.2.2
      refine ⟨hp9.trans (hsneg2.1.trans hsadd.1), ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
      · have := fregeFormSize_pos φ; have := fregeFormSize_pos ψ; have := fregeFormSize_pos χ
        have := hsφ.2.1; have := hsψ.2.1; have := hsχ.2.1; have := hsψχ.2.1
        have := hsU.2.1; have := hsnegBU.2.1; have := hs1mU.2.1; have := hsbc.2.1
        have := hs1mUbc.2.1; have := hsterm2.2.1; have := hsneg2.2.1; have := hsadd.2.1
        dsimp only [fregeFormSize]; omega
      · rw [hsadd.2.2.ev]; dsimp only [fregeFalseVal]; ring
  | mp i j =>
      simp only [EFStep.isValid, Bool.and_eq_true] at hval
      have hi : i < prev.length := of_decide_eq_true hval.1.1
      have hj : j < prev.length := of_decide_eq_true hval.1.2
      dsimp only [emitEFStep, EFStep.formula]
      cases hgetj : prev.getD j .falsum with
      | var _ => rw [hgetj] at hval; cases hval.2
      | falsum => rw [hgetj] at hval; cases hval.2
      | imp φ ψ =>
          rw [hgetj] at hval
          have hgeti : prev.getD i .falsum = φ := of_decide_eq_true hval.2
          dsimp only
          have hsψ := emitFregeFormFalse_spec dwVars vExt ψ hs (fun u _ => hdw u)
          have hLi := (hpw i hi).mono hsψ.1
          rw [hgeti] at hLi
          have hsm := linMulPure_spec hsψ.2.2.fP hLi
          have hLj := ((hpw j hj).mono hsψ.1).mono hsm.1
          rw [hgetj] at hLj
          have hsadd := linAdd_spec hLj hsm.2.2
          refine ⟨hsψ.1.trans (hsm.1.trans hsadd.1), ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
          · have := fregeFormSize_pos ψ; have := hsψ.2.1; have := hsm.2.1; have := hsadd.2.1; omega
          · rw [hsadd.2.2.ev]; dsimp only [fregeFalseVal]; ring

private def emitEFSteps {R : Type} [CommRing R] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (dwVars : Fin (n + m) → Nat × Nat)
    (prev : List (FregeFormula (n + m))) (prevWires : List Nat)
    (b : IPSBld R (cnfToPolySystem R cnf)) :
    List (EFStep n m) → IPSBld R (cnfToPolySystem R cnf) × List Nat
  | [] => (b, prevWires)
  | s :: ss =>
      let stepOut := emitEFStep cnf extDefs dwVars prev prevWires b s
      emitEFSteps cnf extDefs dwVars (prev ++ [s.formula extDefs prev])
        (prevWires ++ [stepOut.2]) stepOut.1 ss

private theorem emitEFSteps_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) (hextLen : extDefs.length = m)
    (dwVars : Fin (n + m) → Nat × Nat) (ι : R →+* S) (x : Fin n → S)
    (vExt : Fin (n + m) → S)
    (hvBase : ∀ i : Fin n, vExt (Fin.castAdd m i) = 1 - x i)
    (hvExt : ∀ k : Fin m, vExt ⟨n + k.val, by omega⟩ = fregeFalseVal vExt (extDefs.getD k.val .falsum)) :
    ∀ (ss : List (EFStep n m)) (prev : List (FregeFormula (n + m))) (prevWires : List Nat)
      {b : IPSBld R (cnfToPolySystem R cnf)}, b.Seeded →
      (∀ u : Fin (n + m), BoolWire (cnfToPolySystem R cnf) ι x b (dwVars u) (vExt u)) →
      prevWires.length = prev.length →
      (∀ idx < prev.length,
        LinWire (cnfToPolySystem R cnf) ι x b (prevWires.getD idx 0)
          (fregeFalseVal vExt (prev.getD idx .falsum))) →
      efStepsValid (cnf.map clauseToFrege) extDefs prev ss = true →
      let res := emitEFSteps cnf extDefs dwVars prev prevWires b ss
      b.IsPrefix res.1 ∧
      res.1.gates.length + 9 * (prev.map fregeFormSize).sum ≤
        b.gates.length + 9 * ((efRun extDefs prev ss).map fregeFormSize).sum ∧
      res.2.length = (efRun extDefs prev ss).length ∧
      ∀ idx < (efRun extDefs prev ss).length,
        LinWire (cnfToPolySystem R cnf) ι x res.1 (res.2.getD idx 0)
          (fregeFalseVal vExt ((efRun extDefs prev ss).getD idx .falsum)) := by
  intro ss
  induction ss with
  | nil =>
      intro prev prevWires b _ _ hpw_len hpw _
      dsimp only [emitEFSteps, efRun]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, hpw_len, hpw⟩
  | cons s rest ih =>
      intro prev prevWires b hs hdw hpw_len hpw hval
      simp only [efStepsValid, Bool.and_eq_true] at hval
      dsimp only [emitEFSteps, efRun]
      have hstep := emitEFStep_spec cnf extDefs hextLen dwVars ι x vExt hvBase hvExt
        prev prevWires hs hdw hpw_len hpw s hval.1
      let stepOut := emitEFStep cnf extDefs dwVars prev prevWires b s
      let θ := s.formula extDefs prev
      have hpw' : ∀ idx < (prev ++ [θ]).length,
          LinWire (cnfToPolySystem R cnf) ι x stepOut.1 ((prevWires ++ [stepOut.2]).getD idx 0)
            (fregeFalseVal vExt ((prev ++ [θ]).getD idx .falsum)) := by
        intro idx hidx
        by_cases hlt : idx < prev.length
        · rw [list_getD_append_left (hpw_len ▸ hlt), list_getD_append_left hlt]
          exact (hpw idx hlt).mono hstep.1
        · have heq : idx = prev.length := by
            rw [List.length_append, List.length_singleton] at hidx
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp hidx) (Nat.not_lt.mp hlt)
          subst heq
          rw [show (prevWires ++ [stepOut.2]).getD prev.length 0 = stepOut.2 from
              hpw_len ▸ list_getD_append_singleton_self,
            show (prev ++ [θ]).getD prev.length .falsum = θ from
              list_getD_append_singleton_self]
          exact hstep.2.2
      have hih := ih (prev ++ [θ]) (prevWires ++ [stepOut.2]) (hs.mono hstep.1)
        (fun u => (hdw u).mono hstep.1)
        (by simp only [List.length_append, List.length_singleton, hpw_len])
        hpw' hval.2
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      have hl1 := hstep.2.1
      have hl2 := hih.2.1
      have hsum_app : ((prev ++ [θ]).map fregeFormSize).sum =
          (prev.map fregeFormSize).sum + fregeFormSize θ := by
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [hsum_app] at hl2
      dsimp only [θ, stepOut] at *
      omega

private def compileEFProofBuilder (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) : IPSBld R (cnfToPolySystem R cnf) × Nat :=
  let base := initBaseBoolBuilder R (cnfToPolySystem R cnf)
  let ext := emitEFExtDefs base.1 base.2 π.extDefs
  let stepsOut := emitEFSteps cnf π.extDefs (fun u => ext.2.getD u.val (1, 0)) [] [] ext.1 π.steps
  (stepsOut.1, stepsOut.2.getD (π.steps.length - 1) 0)

private theorem compileEFProofBuilder_spec (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) :
    let out := compileEFProofBuilder R π
    out.1.gates.length ≤ 9 * efDerivSymbolSize π + 4 * n + 3 ∧
    LinearInYZ out.1 out.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      out.1.evalWire ι (ipsEvalAx (cnfToPolySystem R cnf) ι x) out.2 = 1 := by
  have hspec : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let out := compileEFProofBuilder R π
      out.1.gates.length ≤ 9 * efDerivSymbolSize π + 4 * n + 3 ∧
      LinearInYZ out.1 out.2 ∧
      out.1.evalWire ι (ipsEvalAx (cnfToPolySystem R cnf) ι x) out.2 = 1 := by
    intro S _ ι x
    dsimp only [compileEFProofBuilder]
    let axioms := cnfToPolySystem R cnf
    have hbase := initBaseBoolBuilder_spec axioms ι x
    let base := initBaseBoolBuilder R axioms
    let vAcc₀ : List S := (List.finRange n).map fun i => 1 - x i
    have hvAcc₀_len : vAcc₀.length = n + 0 := by
      simp only [vAcc₀, List.length_map, List.length_finRange, Nat.add_zero]
    have hacc₀ : ∀ k < n + 0,
        BoolWire axioms ι x base.1 (base.2.getD k (1, 0)) (vAcc₀.getD k 1) := by
      intro k hk
      have hk' : k < n := hk
      have hget : vAcc₀.getD k 1 = 1 - x ⟨k, hk'⟩ := by
        dsimp only [vAcc₀]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_finRange]; exact hk'),
          Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
      rw [hget]
      exact hbase.2.2.2 ⟨k, hk'⟩
    have hext := emitEFExtDefs_spec (m := π.extCount) (axioms := axioms) (ι := ι) (x := x)
      π.extDefs 0 base.2 vAcc₀ hbase.1 (by rw [hbase.2.2.1]; omega) hvAcc₀_len π.extValid hacc₀
    let ext := emitEFExtDefs base.1 base.2 π.extDefs
    let vExt : Fin (n + π.extCount) → S := fun u => (efExtValSeq vAcc₀ π.extDefs).getD u.val 1
    have hvBase : ∀ i : Fin n, vExt (Fin.castAdd π.extCount i) = 1 - x i := by
      intro i
      dsimp only [vExt, Fin.val_castAdd]
      rw [efExtValSeq_prefix vAcc₀ π.extDefs i.val (by
        simp only [vAcc₀, List.length_map, List.length_finRange]; exact i.isLt)]
      dsimp only [vAcc₀]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_finRange]; exact i.isLt),
        Option.getD_some, List.getElem_map, List.getElem_finRange]
      rfl
    have hvExt : ∀ k : Fin π.extCount,
        vExt ⟨n + k.val, by omega⟩ = fregeFalseVal vExt (π.extDefs.getD k.val .falsum) := by
      intro k
      simpa only [Nat.add_zero] using hext.2.2.2.2 k.val (by rw [π.extLen]; exact k.isLt)
    have hdw_ext : ∀ u : Fin (n + π.extCount),
        BoolWire axioms ι x ext.1 (ext.2.getD u.val (1, 0)) (vExt u) := by
      intro u
      exact hext.2.2.2.1 u.val (by rw [π.extLen]; have := u.isLt; omega)
    have hsteps := emitEFSteps_spec cnf π.extDefs π.extLen
      (fun u => ext.2.getD u.val (1, 0)) ι x vExt hvBase hvExt
      π.steps [] [] (hbase.1.mono hext.1) hdw_ext rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
    let stepsOut := emitEFSteps cnf π.extDefs (fun u => ext.2.getD u.val (1, 0))
      [] [] ext.1 π.steps
    have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hrun_len : (efRun π.extDefs [] π.steps).length = π.steps.length := by
      rw [efRun_length, List.length_nil, Nat.zero_add]
    have hlast_lt : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by omega
    have hlast_wire := hsteps.2.2.2 (π.steps.length - 1) hlast_lt
    rw [π.last_eq] at hlast_wire
    have hbot : fregeFalseVal vExt (liftFormula π.extCount .falsum) = 1 := rfl
    rw [hbot] at hlast_wire
    refine ⟨?_, hlast_wire.lin, hlast_wire.ev⟩
    have hl0 := hbase.2.1
    have hl1 := hext.2.1
    have hl2 := hsteps.2.1
    simp only [List.map_nil, List.sum_nil] at hl2
    dsimp only [efDerivSymbolSize, base, ext, stepsOut, axioms] at *
    omega
  have h0 := hspec (RingHom.id R) (fun _ => 0)
  exact ⟨h0.1, h0.2.1, fun ι x => (hspec ι x).2.2⟩

/-- Explicit compilation of any Extended Frege refutation `π : EFProof cnf` into both an
`IPSProof R` (`O(|π|_sym + n)` gates) and a `LinearIPSProof R` over any commutative ring `R`. -/
def efProofToIPSAndLinearIPS (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) :
    IPSProof R (cnfToPolySystem R cnf) × LinearIPSProof R (cnfToPolySystem R cnf) :=
  let out := compileEFProofBuilder R π
  let hs := compileEFProofBuilder_spec R π
  extractIPSAndLinearIPS (cnfToPolySystem R cnf) out.1 out.2 hs.2.1 hs.2.2

/-- **Grochow–Pitassi (2018) Explicit Linear-Gate `IPS` Compilation of Extended Frege:**
Over **every** commutative ring `R`, any `π : EFProof cnf` compiles to an `IPSProof R` of circuit
size at most `9 * efDerivSymbolSize π + 4 * n + 4` and a polynomial-size `LinearIPSProof R`. -/
theorem ips_simulates_efProof_poly (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) :
    (∃ πI : IPSProof R (cnfToPolySystem R cnf),
      πI.size ≤ 9 * efDerivSymbolSize π + 4 * n + 4) ∧
    (∃ πL : LinearIPSProof R (cnfToPolySystem R cnf),
      πL.size ≤ 16 * (efDerivSymbolSize π + cnfSize cnf + n + 2) ^ 2) := by
  let pair := efProofToIPSAndLinearIPS R π
  have hs := compileEFProofBuilder_spec R π
  have hbnd := extractIPSAndLinearIPS_size_bounds (cnfToPolySystem R cnf)
    (compileEFProofBuilder R π).1 (compileEFProofBuilder R π).2 hs.2.1 hs.2.2
  have hax_len : (cnfToPolySystem R cnf).length ≤ cnfSize cnf := by
    unfold cnfToPolySystem; rw [List.length_map]
    exact cnf_length_le_cnfSize cnf
  constructor
  · refine ⟨pair.1, ?_⟩
    dsimp only [pair, efProofToIPSAndLinearIPS]
    have h1 := hbnd.1; have h2 := hs.1
    omega
  · refine ⟨pair.2, ?_⟩
    dsimp only [pair, efProofToIPSAndLinearIPS]
    let Z := efDerivSymbolSize π + cnfSize cnf + n + 2
    have hA : (cnfToPolySystem R cnf).length + n ≤ Z := by dsimp only [Z]; omega
    have hB : (compileEFProofBuilder R π).1.gates.length + 3 * n +
        (cnfToPolySystem R cnf).length + 4 ≤ 10 * Z := by
      have := hs.1; dsimp only [Z]; omega
    have hmul := Nat.mul_le_mul hA hB
    have hZ1 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by dsimp only [Z]; omega)
    have hr : Z * (10 * Z) = 10 * Z ^ 2 := by ring
    rw [hr] at hmul
    have hL := hbnd.2
    dsimp only [Z] at *
    omega

/-- **Grochow–Pitassi Theorem 1A (`IPS` and `IPS_LIN` `p`-Simulate Extended Frege):**
Over every nontrivial commutative ring `R`, both `ipsCNFSystem R` and `linearIPSCNFSystem R`
`p`-simulate `efSymbolSystem`. -/
theorem ips_p_simulates_ef (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) efSymbolSystem ∧
    PSimulates (linearIPSCNFSystem R) efSymbolSystem := by
  constructor
  · refine ⟨9, 1, fun {n cnf} π => ?_⟩
    obtain ⟨⟨πI, hπI⟩, _⟩ := ips_simulates_efProof_poly R π
    refine ⟨πI, ?_⟩
    dsimp only [ipsCNFSystem, efSymbolSystem]
    rw [Nat.pow_one]; omega
  · refine ⟨16, 2, fun {n cnf} π => ?_⟩
    obtain ⟨_, ⟨πL, hπL⟩⟩ := ips_simulates_efProof_poly R π
    exact ⟨πL, hπL⟩

/-- **Grochow–Pitassi Corollary (`IPS` and `IPS_LIN` `p`-Simulate Hilbert `FregeProof`):**
Over every nontrivial commutative ring `R`, both `ipsCNFSystem R` and `linearIPSCNFSystem R`
`p`-simulate `fregeSymbolSystem` via `fregeToEF`. -/
theorem ips_p_simulates_frege (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) fregeSymbolSystem ∧
    PSimulates (linearIPSCNFSystem R) fregeSymbolSystem := by
  constructor
  · refine ⟨9, 1, fun {n cnf} π => ?_⟩
    obtain ⟨⟨πI, hπI⟩, _⟩ := ips_simulates_efProof_poly R (fregeToEF π)
    refine ⟨πI, ?_⟩
    dsimp only [ipsCNFSystem, fregeSymbolSystem, fregeProofSymbolSize]
    rw [Nat.pow_one]; omega
  · refine ⟨16, 2, fun {n cnf} π => ?_⟩
    obtain ⟨_, ⟨πL, hπL⟩⟩ := ips_simulates_efProof_poly R (fregeToEF π)
    exact ⟨πL, hπL⟩

end PNP.IdealProofSystem
