/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.AlgebraicNaturalProofsBarrier
import PNP.JerrumSnirMonotoneSeparations
import PNP.IdealProofSystemAndValiant

/-!
# Raz's Multilinear Circuit vs. Formula Separation & Algebraic Complexity Atlas

This module completes the formalization of Ran Raz's multilinear lower-bound and separation program
atop `PNP.RazPermanentDeterminantMultilinearLB`, uniting it with Valiant's `VP`/`VNP` framework
(`PNP.IdealProofSystemAndValiant`), monotone algebraic separations (`PNP.JerrumSnirMonotoneSeparations`),
and the algebraic natural proofs barrier (`PNP.AlgebraicNaturalProofsBarrier`):

1. **`ArithDAG` ↔ `IdealProofSystem.AlgCircuit` Bridge & Multilinear Complexity Classes (`Section 1`):**
   - Translates `PNP.AlgebraicNaturalProofsCore.ArithDAG` into `PNP.IdealProofSystem.AlgCircuit`
     (`arithDAGToAlgCircuit`) while preserving `size`, `formalDegree`, and universal `evalHom` /
     `toMvPoly` semantics identically.
   - Defines polynomial-size syntactic multilinear formula (`InMultilinearFormulaPoly`) and
     syntactic multilinear circuit (`InMultilinearCircuitPoly`) complexity classes over any
     commutative ring `F`, proving the unconditional chain
     `InMultilinearFormulaPoly F ⊆ InMultilinearCircuitPoly F ⊆ IdealProofSystem.InVP F`.
   - Defines the formal Determinant family `detFamily F` (`detFamily_inVP` via Bird's division-free
     `birdDetDAG` and `detFamily_not_inMultilinearFormulaPoly` via
     `raz_det_multilinear_formula_superpoly_lb`), and links `IdealProofSystem.permanentFamily F` to
     `permPoly F n` to deduce `perm_in_vnp_not_in_multilinear_formula_poly`.

2. **Raz's (2006) Non-Crossing Interval-Matching Witness & `O(m^3)` Syntactic Multilinear Circuit
   (`Section 2`):**
   - Following Ran Raz (*Separation of Multilinear Circuit and Formula Size*, FOCS 2004 / Theory of
     Computing 2(1), 121–135, 2006), defines the unambiguous non-crossing interval-matching witness
     polynomial `razWitnessPoly F m` (`razWitnessFamily F`) on `2 * m` primary variables `X_i` and
     `4 * m * m` edge-selector variables `W_{a, b}` via the unambiguous grammar recurrence
     `P(L + 1, lo) = ∑_{j ≤ L} W_{lo, k} · (X_{lo} · X_k + 1) · P(j, lo + 1) · P(L - j, k + 1)`
     where `k = lo + 2 * j + 1`. Because each non-crossing matching has a unique leftmost-endpoint
     parse, every matching enters with exact coefficient `1` over **every** commutative semiring
     (including characteristic `2`).
   - Compiles `razWitnessPoly F m` via bottom-up dynamic programming over interval half-lengths
     `L = 0, …, m` into an explicit well-formed syntactic multilinear circuit `razWitnessCirc F m`
     of size `≤ 20 * m ^ 3 + 3` (`razWitnessCirc_spec`), proving
     `razWitnessFamily_inMultilinearCircuitPoly`.

3. **Balanced Non-Crossing Matching Decomposition & `m^{Ω(log m)}` Multilinear Formula Lower Bound
   (`Section 3`):**
   - Proves by discrete intermediate-value first-return analysis (`exists_balanced_ncm_split`,
     `exists_balanced_ncm_matching`) that for **every** balanced bipartition `(Y, Z)` of
     `Fin (2 * m)`, there exists a non-crossing perfect matching `M` pairing every `y ∈ Y` with a
     unique `z ∈ Z`. Under the `{0, 1}` selector assignment indicating `M`, `razWitnessPoly F m`
     specializes identically to `pairedProdPoly y z 1`, achieving exact full partial-derivative
     matrix rank `2 ^ m` over **every** field `F`.
   - Applies `exists_unbalanced_balanced_partition` from `PNP.RazPermanentDeterminantMultilinearLB`
     to prove an unconditional `m^{Ω(log m)}` (`razWitnessPoly_multilinear_formula_n_pow_log_n`) and
     super-polynomial (`razWitnessFamily_not_inMultilinearFormulaPoly`) multilinear formula lower
     bound over every `[Field F]`.

4. **Strict Separations & Unified Algebraic Complexity Atlas (`Section 4`):**
   - Proves **`multilinear_formula_strictly_below_multilinear_circuit`**
     (`MultilinearFormula_poly ⊊ MultilinearCircuit_poly`, Raz 2006) and
     **`multilinear_formula_strictly_below_vp`** (`MultilinearFormula_poly ⊊ VP`, witnessed by
     both `detFamily F` and `razWitnessFamily F`) over every field `F`.
   - Unites Raz (2004/2009, 2006), Valiant's `Permanent ∈ VNP`, Jerrum–Snir's `mVP ⊊ mVNP` and
     `mVP ⊊ VP`, and the Forbes–Shpilka–Volk / GKSS algebraic natural proofs barrier in
     **`raz_multilinear_and_algebraic_separations_atlas`**.

In relation to prior formalizations, `cslib-frontier` formalizes constant-depth set-multilinear
lower bounds for iterated matrix multiplication (`SetMultilinearLowerBound.lean`, Limaye–Srinivasan–
Tavenas 2021) and Valiant's permanent projection (`Permanent/Formula.lean`); this development
formalizes unbounded-depth syntactic multilinear formula lower bounds for Permanent and Determinant
and the super-polynomial separation `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP` over
arbitrary fields.
-/

namespace PNP.MultilinearCircuitVsFormulaAtlas

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.RazPermanentDeterminantMultilinearLB

/-! ## Section 1: `ArithDAG` ↔ `AlgCircuit` Bridge & Multilinear Complexity Classes -/

/-- Translate a single `ArithGate F n` from `AlgebraicNaturalProofsCore` into the structurally
identical `IdealProofSystem.AlgGate F n`. -/
def arithGateToAlgGate {F : Type} {n : Nat} :
    ArithGate F n → PNP.IdealProofSystem.AlgGate F n
  | .const c => .const c
  | .var i => .var i
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Translate an `ArithDAG F n` into an `IdealProofSystem.AlgCircuit F n` preserving topology,
syntactic formal degree, and universal ring evaluation. -/
def arithDAGToAlgCircuit {F : Type} {n : Nat} (C : ArithDAG F n) :
    PNP.IdealProofSystem.AlgCircuit F n where
  gates := C.gates.map arithGateToAlgGate
  out := C.output

/-- Size relationship `(arithDAGToAlgCircuit C).size = C.size + 1`. -/
theorem arithDAGToAlgCircuit_size {F : Type} {n : Nat} (C : ArithDAG F n) :
    (arithDAGToAlgCircuit C).size = C.size + 1 := by
  simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.size, ArithDAG.size]

private theorem evalGateDegs_map_arithGateToAlgGate {F : Type} {n : Nat} :
    ∀ (gs : List (ArithGate F n)) (degs : List Nat),
      PNP.IdealProofSystem.evalGateDegs degs (gs.map arithGateToAlgGate) =
        gs.foldl (fun d g => d ++ [g.degStep d]) degs
  | [], _ => rfl
  | g :: gs, degs => by
      have hg : PNP.IdealProofSystem.evalGateDeg degs (arithGateToAlgGate g) = g.degStep degs := by
        cases g <;> rfl
      simp only [List.map_cons, PNP.IdealProofSystem.evalGateDegs, List.foldl_cons, hg]
      exact evalGateDegs_map_arithGateToAlgGate gs _

/-- `arithDAGToAlgCircuit` preserves syntactic formal degree identically. -/
theorem arithDAGToAlgCircuit_formalDegree {F : Type} {n : Nat} (C : ArithDAG F n) :
    (arithDAGToAlgCircuit C).formalDegree = C.degree := by
  unfold PNP.IdealProofSystem.AlgCircuit.formalDegree ArithDAG.degree ArithDAG.degWires
    arithDAGToAlgCircuit
  rw [evalGateDegs_map_arithGateToAlgGate]

private theorem evalAlgGates_map_arithGateToAlgGate {F S : Type} [CommRing F] [CommRing S]
    {n : Nat} (ι : F →+* S) (x : Fin n → S) :
    ∀ (gs : List (ArithGate F n)) (vals : List S),
      PNP.IdealProofSystem.evalAlgGates ι x vals (gs.map arithGateToAlgGate) =
        gs.foldl (fun vs g => vs ++ [g.evalStep ι x vs]) vals
  | [], _ => rfl
  | g :: gs, vals => by
      have hg : PNP.IdealProofSystem.evalAlgGate ι x vals (arithGateToAlgGate g) =
          g.evalStep ι x vals := by
        cases g <;> rfl
      simp only [List.map_cons, PNP.IdealProofSystem.evalAlgGates, List.foldl_cons, hg]
      exact evalAlgGates_map_arithGateToAlgGate ι x gs _

/-- `arithDAGToAlgCircuit` preserves universal `R`-algebra evaluation identically. -/
theorem arithDAGToAlgCircuit_evalHom {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (C : ArithDAG F n) (x : Fin n → S) :
    (arithDAGToAlgCircuit C).evalHom ι x = C.evalRing ι x := by
  unfold PNP.IdealProofSystem.AlgCircuit.evalHom ArithDAG.evalRing ArithDAG.evalWires
    arithDAGToAlgCircuit
  rw [evalAlgGates_map_arithGateToAlgGate]

/-- `arithDAGToAlgCircuit` preserves formal `MvPolynomial` semantics identically. -/
theorem arithDAGToAlgCircuit_toMvPoly {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n) :
    (arithDAGToAlgCircuit C).toMvPoly = C.toMvPoly :=
  arithDAGToAlgCircuit_evalHom MvPolynomial.C C MvPolynomial.X

/-- **Polynomial-Size Syntactic Multilinear Formulas (`InMultilinearFormulaPoly F P`):**
`P` has polynomially many variables and is computed at every `n` by a syntactic multilinear
formula of size at most `cs * (n + 2) ^ ks`. -/
def InMultilinearFormulaPoly (F : Type) [CommRing F]
    (P : PNP.IdealProofSystem.PolyFamily F) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (Φ : (n : Nat) → MultilinearFormula F (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (Φ n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (Φ n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X)

/-- **Polynomial-Size Syntactic Multilinear Circuits (`InMultilinearCircuitPoly F P`):**
`P` has polynomially many variables and is computed at every `n` by a syntactic multilinear
arithmetic DAG circuit of size at most `cs * (n + 2) ^ ks`. -/
def InMultilinearCircuitPoly (F : Type) [CommRing F]
    (P : PNP.IdealProofSystem.PolyFamily F) : Prop :=
  PNP.IdealProofSystem.IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → MultilinearCirc F (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X)

/-- **Inclusion `MultilinearFormula_poly ⊆ MultilinearCircuit_poly`:**
Every polynomial family computed by polynomial-size syntactic multilinear formulas is computed by
polynomial-size syntactic multilinear circuits over any commutative ring `F`. -/
theorem inMultilinearFormulaPoly_subset_inMultilinearCircuitPoly {F : Type} [CommRing F]
    {P : PNP.IdealProofSystem.PolyFamily F} (h : InMultilinearFormulaPoly F P) :
    InMultilinearCircuitPoly F P := by
  obtain ⟨hv, Φ, cs, ks, hsz, hcomp⟩ := h
  refine ⟨hv, fun n => (Φ n).toMultilinearCirc, 2 * cs, ks, fun n => ?_, fun n => ?_⟩
  · have hsp := (Φ n).toMultilinearCirc_spec
    calc (Φ n).toMultilinearCirc.size
        ≤ 2 * (Φ n).size := hsp.1
      _ ≤ 2 * (cs * (n + 2) ^ ks) := Nat.mul_le_mul_left 2 (hsz n)
      _ = 2 * cs * (n + 2) ^ ks := by ring
  · rw [(Φ n).toMultilinearCirc_spec.2.1, hcomp n]

/-- **Inclusion `MultilinearCircuit_poly ⊆ VP`:**
Every polynomial family computed by polynomial-size syntactic multilinear circuits belongs to
Valiant's class `VP` (since syntactic multilinearity bounds formal degree by `numVars n`). -/
theorem inMultilinearCircuitPoly_subset_inVP {F : Type} [CommRing F]
    {P : PNP.IdealProofSystem.PolyFamily F} (h : InMultilinearCircuitPoly F P) :
    PNP.IdealProofSystem.InVP F P := by
  obtain ⟨⟨cv, kv, hvb⟩, C, cs, ks, hsz, hcomp⟩ := h
  refine ⟨⟨cv, kv, hvb⟩, fun n => arithDAGToAlgCircuit (C n).dag, cs + 1, ks, cv, kv,
    fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [arithDAGToAlgCircuit_size]
    have hpow : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow ks (n + 2) (by omega)
    have h1 := hsz n
    change (C n).size + 1 ≤ (cs + 1) * (n + 2) ^ ks
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [arithDAGToAlgCircuit_formalDegree]
    exact ((C n).degree_le_numVars).trans (hvb n)
  · rw [PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq, arithDAGToAlgCircuit_toMvPoly]
    exact hcomp n

/-- **The `n × n` Determinant Polynomial Family (`detFamily F`):**
Yoneda-natural polynomial family evaluating `det(X_{i, j})` over `n * n` matrix variables. -/
def detFamily (F : Type) [CommRing F] : PNP.IdealProofSystem.PolyFamily F where
  numVars n := n * n
  evalHom := fun _ n X => (Matrix.of fun i j : Fin n => X (flatMatIdx i j)).det
  map_evalHom := fun _ φ n X => by
    rw [RingHom.map_det]
    congr 1

/-- The canonical formal `MvPolynomial` of `detFamily F` at index `n` is `detPoly F n`. -/
theorem detFamily_toMvPoly (F : Type) [CommRing F] (n : Nat) :
    (detFamily F).evalHom MvPolynomial.C n MvPolynomial.X = detPoly F n :=
  rfl

/-- **`Det ∈ VP` (`detFamily_inVP`):** over every commutative ring `F`, `detFamily F` belongs to
Valiant's class `VP`, witnessed by Bird's division-free determinant circuit `birdDetDAG F n`. -/
theorem detFamily_inVP (F : Type) [CommRing F] :
    PNP.IdealProofSystem.InVP F (detFamily F) := by
  refine ⟨⟨1, 2, fun n => by
      dsimp only [detFamily]
      have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    fun n => arithDAGToAlgCircuit (birdDetDAG F n), 12, 4, 1, 1,
    fun n => ?_, fun n => ?_, fun n => ?_⟩
  · dsimp only [detFamily]
    have hsp := birdDetDAG_spec F n
    rw [arithDAGToAlgCircuit_size]
    have h1 : (birdDetDAG F n).size ≤ 4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2 := hsp.2.1
    have hpoly : 4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 3 ≤ 12 * (n + 2) ^ 4 := by
      have hexp : 12 * (n + 2) ^ 4 =
          12 * n ^ 4 + 96 * n ^ 3 + 288 * n ^ 2 + 384 * n + 192 := by ring
      omega
    omega
  · dsimp only [detFamily]
    have hsp := birdDetDAG_spec F n
    rw [arithDAGToAlgCircuit_formalDegree]
    have h1 : (birdDetDAG F n).degree ≤ n := hsp.2.2.1
    rw [Nat.one_mul, Nat.pow_one]
    omega
  · dsimp only
    rw [PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq, detFamily_toMvPoly]
    dsimp only [detFamily]
    rw [arithDAGToAlgCircuit_toMvPoly]
    exact birdDetDAG_computes_detPoly F n

/-- **`Det ∉ MultilinearFormula_poly` (`detFamily_not_inMultilinearFormulaPoly`):**
Over every field `F`, `detFamily F` is not computed by polynomial-size syntactic multilinear
formulas. -/
theorem detFamily_not_inMultilinearFormulaPoly (F : Type) [Field F] :
    ¬ InMultilinearFormulaPoly F (detFamily F) := by
  rintro ⟨_, Φ, cs, ks, hsz, hcomp⟩
  obtain ⟨n₀, hlb⟩ := raz_det_multilinear_formula_superpoly_lb F cs ks
  have hgt := hlb n₀ (Nat.le_refl _) (Φ n₀) (hcomp n₀)
  exact Nat.not_le_of_lt hgt (hsz n₀)

/-- `IdealProofSystem.permanentFamily F` evaluates in `MvPolynomial (Fin (n * n)) F` to the exact
same formal polynomial as `permPoly F n`. -/
theorem permanentFamily_toMvPoly_eq_permPoly (F : Type) [CommRing F] (n : Nat) :
    (PNP.IdealProofSystem.permanentFamily F).evalHom MvPolynomial.C n MvPolynomial.X =
      permPoly F n := by
  classical
  change ((PNP.IdealProofSystem.allPermFns n).map fun σ =>
      ((List.finRange n).map fun i =>
        (MvPolynomial.X (PNP.IdealProofSystem.matEntryIdx n i (σ i)) :
          MvPolynomial (Fin (n * n)) F)).prod).sum = permPoly F n
  unfold permPoly
  have hnd : (PNP.IdealProofSystem.allPermFns n).Nodup :=
    (PNP.IdealProofSystem.mem_allPermFns_iff_bijective (n := n) id).2
  have hlist : ((PNP.IdealProofSystem.allPermFns n).map fun σ =>
      ((List.finRange n).map fun i =>
        (MvPolynomial.X (PNP.IdealProofSystem.matEntryIdx n i (σ i)) :
          MvPolynomial (Fin (n * n)) F)).prod).sum =
      ∑ σ ∈ (PNP.IdealProofSystem.allPermFns n).toFinset,
        ((List.finRange n).map fun i =>
          (MvPolynomial.X (PNP.IdealProofSystem.matEntryIdx n i (σ i)) :
            MvPolynomial (Fin (n * n)) F)).prod := by
    rw [List.sum_toFinset _ hnd]
  rw [hlist]
  refine Finset.sum_bij
    (fun (σ : Fin n → Fin n) (hσ : σ ∈ (PNP.IdealProofSystem.allPermFns n).toFinset) =>
      Equiv.ofBijective σ ((PNP.IdealProofSystem.mem_allPermFns_iff_bijective σ).1.mp
        (List.mem_toFinset.mp hσ)))
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ _ σ₂ _ h => by
      funext i
      exact congrArg (fun e : Equiv.Perm (Fin n) => e i) h)
    (fun π _ => ⟨π.toFun, List.mem_toFinset.mpr
      ((PNP.IdealProofSystem.mem_allPermFns_iff_bijective π.toFun).1.mpr π.bijective), by
        ext i; rfl⟩)
    (fun σ hσ => ?_)
  have hprod : ((List.finRange n).map fun i =>
      (MvPolynomial.X (PNP.IdealProofSystem.matEntryIdx n i (σ i)) :
        MvPolynomial (Fin (n * n)) F)).prod =
      ∏ i : Fin n, MvPolynomial.X (flatMatIdx i (σ i)) := by
    have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
      ext i; simp
    rw [← hfin, ← List.prod_toFinset _ (List.nodup_finRange n)]
    rfl
  exact hprod

/-- **`Perm ∉ MultilinearFormula_poly` (`permanentFamily_not_inMultilinearFormulaPoly`):**
Over every field `F`, `IdealProofSystem.permanentFamily F` is not computed by polynomial-size
syntactic multilinear formulas. -/
theorem permanentFamily_not_inMultilinearFormulaPoly (F : Type) [Field F] :
    ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F) := by
  rintro ⟨_, Φ, cs, ks, hsz, hcomp⟩
  obtain ⟨n₀, hlb⟩ := raz_perm_multilinear_formula_superpoly_lb F cs ks
  have hgt := hlb n₀ (Nat.le_refl _) (Φ n₀)
    ((hcomp n₀).trans (permanentFamily_toMvPoly_eq_permPoly F n₀))
  exact Nat.not_le_of_lt hgt (hsz n₀)

/-- **`Perm ∈ VNP \ MultilinearFormula_poly` (`perm_in_vnp_not_in_multilinear_formula_poly`):**
Combines Valiant's `permanent_in_vnp` with Raz's super-polynomial multilinear formula lower bound
over every field `F`. -/
theorem perm_in_vnp_not_in_multilinear_formula_poly (F : Type) [Field F] :
    PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
    ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F) :=
  ⟨PNP.IdealProofSystem.permanent_in_vnp F, permanentFamily_not_inMultilinearFormulaPoly F⟩

/-! ## Section 2: Raz (2006) Witness Polynomial & `O(m^3)` Syntactic Multilinear Circuit -/

/-- Total variable count `2 * m + 4 * m * m` of the Raz (2006) non-crossing interval-matching
witness polynomial at half-size `m`: `2 * m` primary variables `X_i` plus `(2 * m) ^ 2` edge
selector variables `W_{a, b}`. -/
def razVars (m : Nat) : Nat :=
  2 * m + 4 * m * m

/-- Primary variable index `X_i` (`i : Fin (2 * m)`) inside `Fin (razVars m)`. -/
def razXIdx (m : Nat) (i : Fin (2 * m)) : Fin (razVars m) :=
  ⟨i.val, by dsimp only [razVars]; omega⟩

/-- Edge-selector variable index `W_{a, b}` (`a, b : Fin (2 * m)`) inside `Fin (razVars m)`. -/
def razWIdx (m : Nat) (a b : Fin (2 * m)) : Fin (razVars m) :=
  ⟨2 * m + a.val * (2 * m) + b.val, by
    dsimp only [razVars]
    have ha := a.isLt
    have hb := b.isLt
    have hmul : (a.val + 1) * (2 * m) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul_right (2 * m) ha
    have h4 : (2 * m) * (2 * m) = 4 * m * m := by ring
    have hexp : (a.val + 1) * (2 * m) = a.val * (2 * m) + 2 * m := by ring
    omega⟩

/-- Partial inverse to `razXIdx m`: returns `some i` on the first `2 * m` primary variables and
`none` on all selector variables `W_{a, b}`. -/
def razXInv (m : Nat) (v : Fin (razVars m)) : Option (Fin (2 * m)) :=
  if h : v.val < 2 * m then some ⟨v.val, h⟩ else none

/-- Left-inverse property `razXInv m (razXIdx m i) = some i`. -/
theorem razXInv_razXIdx (m : Nat) (i : Fin (2 * m)) :
    razXInv m (razXIdx m i) = some i := by
  unfold razXInv razXIdx
  simp [i.isLt]

/-- Right-inverse property `razXInv m v = some i → razXIdx m i = v`. -/
theorem razXIdx_of_razXInv_some (m : Nat) (v : Fin (razVars m)) (i : Fin (2 * m))
    (h : razXInv m v = some i) : razXIdx m i = v := by
  unfold razXInv at h
  split_ifs at h with hv
  · have hi : i = ⟨v.val, hv⟩ := (Option.some.inj h).symm
    subst hi
    exact Fin.ext rfl

/-- `razXIdx m i` is never equal to `razWIdx m a b`. -/
theorem razXIdx_ne_razWIdx (m : Nat) (i a b : Fin (2 * m)) :
    razXIdx m i ≠ razWIdx m a b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [razXIdx, razWIdx] at hv
  have hi := i.isLt
  omega

/-- `razWIdx m` is injective in its pair of endpoints `(a, b)`. -/
theorem razWIdx_injective (m : Nat) {a₁ b₁ a₂ b₂ : Fin (2 * m)}
    (h : razWIdx m a₁ b₁ = razWIdx m a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp only [razWIdx] at hv
  have h1 : a₁.val * (2 * m) + b₁.val = a₂.val * (2 * m) + b₂.val := by omega
  have hpos : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le a₁.val) a₁.isLt
  have hdiv : a₁.val = a₂.val := by
    have q1 := congrArg (· / (2 * m)) h1
    rw [Nat.mul_comm a₁.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt b₁.isLt, Nat.add_zero,
      Nat.mul_comm a₂.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt b₂.isLt, Nat.add_zero] at q1
    exact q1
  exact ⟨Fin.ext hdiv, Fin.ext (by rw [hdiv] at h1; omega)⟩

/-- Computable universal evaluator of the Raz (2006) unambiguous non-crossing interval-matching
polynomial `P(L, lo)` on the interval `[lo, lo + 2 * L - 1]` in any commutative semiring `S`. -/
def intervalPolyEval {S : Type} [CommSemiring S] (m : Nat) (x : Fin (razVars m) → S) :
    (L : Nat) → (lo : Nat) → S
  | 0, _ => 1
  | L + 1, lo =>
      ((List.finRange (L + 1)).map fun j : Fin (L + 1) =>
        if h : lo + 2 * j.val + 1 < 2 * m then
          x (razWIdx m ⟨lo, by omega⟩ ⟨lo + 2 * j.val + 1, h⟩) *
            (x (razXIdx m ⟨lo, by omega⟩) * x (razXIdx m ⟨lo + 2 * j.val + 1, h⟩) + 1) *
            intervalPolyEval m x j.val (lo + 1) *
            intervalPolyEval m x (L - j.val) (lo + 2 * j.val + 2)
        else 0).sum
termination_by L => L

private theorem map_list_sum {S T : Type} [CommSemiring S] [CommSemiring T] (φ : S →+* T)
    {α : Type} (xs : List α) (f : α → S) :
    φ (xs.map f).sum = (xs.map fun a => φ (f a)).sum := by
  induction xs with
  | nil => exact map_zero φ
  | cons a as ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

/-- Ring homomorphisms commute with `intervalPolyEval`. -/
theorem map_intervalPolyEval {S T : Type} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) (m : Nat) (x : Fin (razVars m) → S) :
    ∀ (L lo : Nat),
      φ (intervalPolyEval m x L lo) = intervalPolyEval m (fun v => φ (x v)) L lo := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro lo
      cases L with
      | zero =>
          simp only [intervalPolyEval, map_one]
      | succ L' =>
          rw [intervalPolyEval, intervalPolyEval, map_list_sum]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          split_ifs with h
          · simp only [map_mul, map_add, map_one]
            rw [ih j.val j.isLt (lo + 1), ih (L' - j.val) (by omega) (lo + 2 * j.val + 2)]
          · exact map_zero φ

/-- Formal polynomial `intervalPoly F m L lo ∈ MvPolynomial (Fin (razVars m)) F`. -/
noncomputable def intervalPoly (F : Type) [CommSemiring F] (m L lo : Nat) :
    MvPolynomial (Fin (razVars m)) F :=
  intervalPolyEval m MvPolynomial.X L lo

/-- **Raz (2006) Witness Polynomial `razWitnessPoly F m`:**
Unambiguous non-crossing perfect-matching polynomial on `2 * m` primary variables `X_i` and
`4 * m * m` edge-selector variables `W_{a, b}`. -/
noncomputable def razWitnessPoly (F : Type) [CommSemiring F] (m : Nat) :
    MvPolynomial (Fin (razVars m)) F :=
  intervalPoly F m m 0

/-- **Raz (2006) Witness Polynomial Family (`razWitnessFamily F`):**
Yoneda-natural `IdealProofSystem.PolyFamily F` whose `m`-th polynomial is `razWitnessPoly F m`. -/
def razWitnessFamily (F : Type) [CommRing F] : PNP.IdealProofSystem.PolyFamily F where
  numVars := razVars
  evalHom := fun _ m x => intervalPolyEval m x m 0
  map_evalHom := fun _ φ m x => map_intervalPolyEval φ m x m 0

/-- The canonical formal `MvPolynomial` of `razWitnessFamily F` at `m` is `razWitnessPoly F m`. -/
theorem razWitnessFamily_toMvPoly (F : Type) [CommRing F] (m : Nat) :
    (razWitnessFamily F).evalHom MvPolynomial.C m MvPolynomial.X = razWitnessPoly F m :=
  rfl

/-- Allowed syntactic variable set of the interval `[lo, lo + 2 * L - 1]`: primary variables `X_i`
with `lo ≤ i < lo + 2 * L` and selector variables `W_{a, b}` with `lo ≤ a < b < lo + 2 * L`. -/
def intervalVarSet (m L lo : Nat) : Finset (Fin (razVars m)) :=
  Finset.univ.filter fun v : Fin (razVars m) =>
    (∃ i : Fin (2 * m), v = razXIdx m i ∧ lo ≤ i.val ∧ i.val < lo + 2 * L) ∨
    (∃ a b : Fin (2 * m), v = razWIdx m a b ∧ lo ≤ a.val ∧ a.val < b.val ∧ b.val < lo + 2 * L)

private theorem intervalVarSet_mono {m L₁ L₂ lo₁ lo₂ : Nat}
    (hlo : lo₂ ≤ lo₁) (hhi : lo₁ + 2 * L₁ ≤ lo₂ + 2 * L₂) :
    intervalVarSet m L₁ lo₁ ⊆ intervalVarSet m L₂ lo₂ := by
  intro v hv
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨i, rfl, h1, h2⟩ | ⟨a, b, rfl, h1, h2, h3⟩
  · exact Or.inl ⟨i, rfl, by omega, by omega⟩
  · exact Or.inr ⟨a, b, rfl, by omega, h2, by omega⟩

private theorem intervalVarSet_disjoint {m L₁ L₂ lo₁ lo₂ : Nat}
    (hsep : lo₁ + 2 * L₁ ≤ lo₂) :
    Disjoint (intervalVarSet m L₁ lo₁) (intervalVarSet m L₂ lo₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨i₁, rfl, _, hi₁⟩ | ⟨a₁, b₁, rfl, _, _, hb₁⟩
  · rcases h2 with ⟨i₂, heq, hi₂, _⟩ | ⟨a₂, b₂, heq, _, _, _⟩
    · have hv := congrArg Fin.val heq; dsimp only [razXIdx] at hv; omega
    · exact razXIdx_ne_razWIdx m i₁ a₂ b₂ heq
  · rcases h2 with ⟨i₂, heq, _, _⟩ | ⟨a₂, b₂, heq, ha₂, _, _⟩
    · exact razXIdx_ne_razWIdx m i₂ a₁ b₁ heq.symm
    · obtain ⟨rfl, rfl⟩ := razWIdx_injective m heq; omega

private theorem razXIdx_mem_intervalVarSet {m L lo : Nat} (i : Fin (2 * m))
    (hlo : lo ≤ i.val) (hhi : i.val < lo + 2 * L) :
    razXIdx m i ∈ intervalVarSet m L lo := by
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl ⟨i, rfl, hlo, hhi⟩

private theorem razWIdx_mem_intervalVarSet {m L lo : Nat} (a b : Fin (2 * m))
    (hlo : lo ≤ a.val) (hab : a.val < b.val) (hhi : b.val < lo + 2 * L) :
    razWIdx m a b ∈ intervalVarSet m L lo := by
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨a, b, rfl, hlo, hab, hhi⟩

private theorem razXIdx_notMem_intervalVarSet_of_out {m L lo : Nat} (i : Fin (2 * m))
    (hout : i.val < lo ∨ lo + 2 * L ≤ i.val) :
    razXIdx m i ∉ intervalVarSet m L lo := by
  intro hm
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases hm with ⟨i', heq, h1, h2⟩ | ⟨a, b, heq, _, _, _⟩
  · have hv := congrArg Fin.val heq; dsimp only [razXIdx] at hv; omega
  · exact razXIdx_ne_razWIdx m i a b heq

private theorem razWIdx_notMem_intervalVarSet_of_out {m L lo : Nat} (a b : Fin (2 * m))
    (hout : a.val < lo ∨ lo + 2 * L ≤ b.val) :
    razWIdx m a b ∉ intervalVarSet m L lo := by
  intro hm
  simp only [intervalVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rcases hm with ⟨i', heq, _, _⟩ | ⟨a', b', heq, h1, _, h3⟩
  · exact razXIdx_ne_razWIdx m i' a b heq.symm
  · obtain ⟨rfl, rfl⟩ := razWIdx_injective m heq; omega

/-! ### Bottom-Up Multilinear DAG Builder Helpers -/

private def ValidMLGates {F : Type} {n : Nat} (gs : List (ArithGate F n)) : Prop :=
  ArithDAG.gatesValidFrom 0 gs = true ∧
  ∀ idx (h : idx < gs.length), match gs[idx] with
    | .mul u v =>
        Disjoint ((arithDAGVarsWires gs).getD u ∅) ((arithDAGVarsWires gs).getD v ∅)
    | _ => True

private theorem ml_foldl_snoc_len {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β),
      (xs.foldl (fun ys x => ys ++ [step ys x]) acc).length = acc.length + xs.length
  | [], _ => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, ml_foldl_snoc_len, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem ml_foldl_snoc_getD_prefix {α β : Type} (step : List β → α → β) (d : β) :
    ∀ (xs : List α) (acc : List β) (i : Nat),
      i < acc.length →
      (xs.foldl (fun ys x => ys ++ [step ys x]) acc).getD i d = acc.getD i d
  | [], _, _, _ => rfl
  | x :: xs, acc, i, hi => by
      simp only [List.foldl_cons]
      have hi' : i < (acc ++ [step acc x]).length := by simp; omega
      rw [ml_foldl_snoc_getD_prefix step d xs (acc ++ [step acc x]) i hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ml_gatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (base : Nat) (gs₁ gs₂ : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom base gs₁ &&
          ArithDAG.gatesValidFrom (base + gs₁.length) gs₂)
  | _, [], _ => by simp [ArithDAG.gatesValidFrom]
  | base, g :: gs₁, gs₂ => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom, List.length_cons]
      rw [ml_gatesValidFrom_append (base + 1) gs₁ gs₂, Bool.and_assoc]
      have heq : base + 1 + gs₁.length = base + (gs₁.length + 1) := by omega
      rw [heq]

private theorem ml_gatesValidFrom_getElem {F : Type} {n : Nat} :
    ∀ (base : Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base gs = true →
      ∀ idx (h : idx < gs.length), gs[idx].valid (base + idx) = true
  | _, [], _, _, h => nomatch h
  | base, g :: gs, hval, 0, _ => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      simpa using hval.1
  | base, g :: gs, hval, idx + 1, h => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      have ih := ml_gatesValidFrom_getElem (base + 1) gs hval.2 idx (Nat.lt_of_succ_lt_succ h)
      have heq : base + 1 + idx = base + (idx + 1) := by omega
      simpa [heq] using ih

private theorem ml_varsWires_prefix_getD {F : Type} {n : Nat}
    (gs ext : List (ArithGate F n)) (i : Nat) (hi : i < gs.length) :
    (arithDAGVarsWires (gs ++ ext)).getD i ∅ = (arithDAGVarsWires gs).getD i ∅ := by
  unfold arithDAGVarsWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarsStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarsWires] using arithDAGVarsWires_length gs
  exact ml_foldl_snoc_getD_prefix (arithGateVarsStep (F := F) (n := n)) ∅ ext _ i (by omega)

private theorem ml_varsWires_snoc_last {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (arithDAGVarsWires (gs ++ [g])).getD gs.length ∅ =
      arithGateVarsStep (arithDAGVarsWires gs) g := by
  unfold arithDAGVarsWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarsStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarsWires] using arithDAGVarsWires_length gs
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem ml_evalWires_prefix_getD {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs ext : List (ArithGate F n)) (i : Nat) (hi : i < gs.length) :
    (ArithDAG.evalWires φ x (gs ++ ext)).getD i 0 = (ArithDAG.evalWires φ x gs).getD i 0 := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vs g => vs ++ [g.evalStep φ x vs]) []).length = gs.length := by
    simpa using ml_foldl_snoc_len (fun vs g => ArithGate.evalStep φ x vs g) gs []
  exact ml_foldl_snoc_getD_prefix (fun vs g => ArithGate.evalStep φ x vs g) 0 ext _ i (by omega)

private theorem ml_evalWires_snoc_last {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (ArithDAG.evalWires φ x (gs ++ [g])).getD gs.length 0 =
      g.evalStep φ x (ArithDAG.evalWires φ x gs) := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vs g => vs ++ [g.evalStep φ x vs]) []).length = gs.length := by
    simpa using ml_foldl_snoc_len (fun vs g => ArithGate.evalStep φ x vs g) gs []
  simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private abbrev GateDisjointAt {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    ArithGate F n → Prop
  | .mul u v => Disjoint ((arithDAGVarsWires gs).getD u ∅) ((arithDAGVarsWires gs).getD v ∅)
  | _ => True

private theorem validMLGates_snoc {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) (hval : ValidMLGates gs)
    (hg : g.valid gs.length = true) (hdisj : GateDisjointAt gs g) :
    ValidMLGates (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · rw [ml_gatesValidFrom_append, hval.1]
    simp [ArithDAG.gatesValidFrom, hg]
  · intro idx hidx
    by_cases hlt : idx < gs.length
    · rw [List.getElem_append_left hlt]
      have hd := hval.2 idx hlt
      cases hgi : gs[idx] with
      | const _ | var _ | add _ _ => trivial
      | mul u v =>
          rw [hgi] at hd
          dsimp only
          have hv : (ArithGate.mul u v : ArithGate F n).valid idx = true := by
            have := ml_gatesValidFrom_getElem 0 gs hval.1 idx hlt
            simpa [hgi] using this
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
          rw [ml_varsWires_prefix_getD gs [g] u (Nat.lt_trans hv.1 hlt),
            ml_varsWires_prefix_getD gs [g] v (Nat.lt_trans hv.2 hlt)]
          exact hd
    · have heq : idx = gs.length := by simp at hidx; omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      cases hg_eq : g with
      | const _ | var _ | add _ _ => trivial
      | mul u v =>
          rw [hg_eq] at hg hdisj
          dsimp only [GateDisjointAt] at hdisj
          dsimp only
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
          rw [ml_varsWires_prefix_getD gs [.mul u v] u hg.1,
            ml_varsWires_prefix_getD gs [.mul u v] v hg.2]
          exact hdisj

private def emitMLGate {F : Type} {n : Nat} (gs : List (ArithGate F n)) (g : ArithGate F n) :
    List (ArithGate F n) × Nat :=
  (gs ++ [g], gs.length)

/-- Emit the `9`-gate summand for one split index `j` of interval `(L' + 1, lo)` and add it to
`accW`. -/
private def emitRazOneTerm {F : Type} [CommSemiring F] (m : Nat)
    (wire : Nat → Nat → Nat) (wireOne : Nat) (L' lo : Nat) (j : Fin (L' + 1))
    (hlo : lo + 2 * (L' + 1) ≤ 2 * m)
    (gs : List (ArithGate F (razVars m))) (accW : Nat) :
    List (ArithGate F (razVars m)) × Nat :=
  let a : Fin (2 * m) := ⟨lo, by omega⟩
  let b : Fin (2 * m) := ⟨lo + 2 * j.val + 1, by omega⟩
  let (gs1, wW) := emitMLGate gs (.var (razWIdx m a b))
  let (gs2, wX1) := emitMLGate gs1 (.var (razXIdx m a))
  let (gs3, wX2) := emitMLGate gs2 (.var (razXIdx m b))
  let (gs4, wXX) := emitMLGate gs3 (.mul wX1 wX2)
  let (gs5, wXX1) := emitMLGate gs4 (.add wXX wireOne)
  let (gs6, wHead) := emitMLGate gs5 (.mul wW wXX1)
  let (gs7, wIn) := emitMLGate gs6 (.mul wHead (wire j.val (lo + 1)))
  let (gs8, wTerm) := emitMLGate gs7 (.mul wIn (wire (L' - j.val) (lo + 2 * j.val + 2)))
  emitMLGate gs8 (.add accW wTerm)

private theorem emitRazOneTerm_spec {F : Type} [CommSemiring F] (m : Nat)
    (wire : Nat → Nat → Nat) (wireOne : Nat) (L' lo : Nat) (j : Fin (L' + 1))
    (hlo : lo + 2 * (L' + 1) ≤ 2 * m)
    (gs : List (ArithGate F (razVars m))) (accW : Nat)
    (hval : ValidMLGates gs)
    (hOne : wireOne < gs.length ∧ (arithDAGVarsWires gs).getD wireOne ∅ = ∅ ∧
      ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
        (ArithDAG.evalWires φ x gs).getD wireOne 0 = 1)
    (hAcc : accW < gs.length ∧
      (arithDAGVarsWires gs).getD accW ∅ ⊆ intervalVarSet m (L' + 1) lo)
    (hIn : wire j.val (lo + 1) < gs.length ∧
      (arithDAGVarsWires gs).getD (wire j.val (lo + 1)) ∅ ⊆ intervalVarSet m j.val (lo + 1) ∧
      ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
        (ArithDAG.evalWires φ x gs).getD (wire j.val (lo + 1)) 0 =
          intervalPolyEval m x j.val (lo + 1))
    (hRt : wire (L' - j.val) (lo + 2 * j.val + 2) < gs.length ∧
      (arithDAGVarsWires gs).getD (wire (L' - j.val) (lo + 2 * j.val + 2)) ∅ ⊆
        intervalVarSet m (L' - j.val) (lo + 2 * j.val + 2) ∧
      ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
        (ArithDAG.evalWires φ x gs).getD (wire (L' - j.val) (lo + 2 * j.val + 2)) 0 =
          intervalPolyEval m x (L' - j.val) (lo + 2 * j.val + 2)) :
    let res := emitRazOneTerm m wire wireOne L' lo j hlo gs accW
    ∃ ext : List (ArithGate F (razVars m)),
      res.1 = gs ++ ext ∧
      ext.length = 9 ∧
      res.2 < res.1.length ∧
      ValidMLGates res.1 ∧
      (arithDAGVarsWires res.1).getD res.2 ∅ ⊆ intervalVarSet m (L' + 1) lo ∧
      ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
        (ArithDAG.evalWires φ x res.1).getD res.2 0 =
          (ArithDAG.evalWires φ x gs).getD accW 0 +
            x (razWIdx m ⟨lo, by omega⟩ ⟨lo + 2 * j.val + 1, by omega⟩) *
              (x (razXIdx m ⟨lo, by omega⟩) * x (razXIdx m ⟨lo + 2 * j.val + 1, by omega⟩) + 1) *
              intervalPolyEval m x j.val (lo + 1) *
              intervalPolyEval m x (L' - j.val) (lo + 2 * j.val + 2) := by
  let a : Fin (2 * m) := ⟨lo, by omega⟩
  let b : Fin (2 * m) := ⟨lo + 2 * j.val + 1, by omega⟩
  let wInIdx := wire j.val (lo + 1)
  let wRtIdx := wire (L' - j.val) (lo + 2 * j.val + 2)
  let g1 : ArithGate F (razVars m) := .var (razWIdx m a b)
  let g2 : ArithGate F (razVars m) := .var (razXIdx m a)
  let g3 : ArithGate F (razVars m) := .var (razXIdx m b)
  let wW := gs.length
  let wX1 := gs.length + 1
  let wX2 := gs.length + 2
  let wXX := gs.length + 3
  let wXX1 := gs.length + 4
  let wHead := gs.length + 5
  let wIn := gs.length + 6
  let wTerm := gs.length + 7
  let gs1 := gs ++ [g1]
  let gs2 := gs1 ++ [g2]
  let gs3 := gs2 ++ [g3]
  let gs4 := gs3 ++ [.mul wX1 wX2]
  let gs5 := gs4 ++ [.add wXX wireOne]
  let gs6 := gs5 ++ [.mul wW wXX1]
  let gs7 := gs6 ++ [.mul wHead wInIdx]
  let gs8 := gs7 ++ [.mul wIn wRtIdx]
  let gs9 := gs8 ++ [.add accW wTerm]
  have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
  have hlen2 : gs2.length = gs.length + 2 := by simp [gs2, hlen1]
  have hlen3 : gs3.length = gs.length + 3 := by simp [gs3, hlen2]
  have hlen4 : gs4.length = gs.length + 4 := by simp [gs4, hlen3]
  have hlen5 : gs5.length = gs.length + 5 := by simp [gs5, hlen4]
  have hlen6 : gs6.length = gs.length + 6 := by simp [gs6, hlen5]
  have hlen7 : gs7.length = gs.length + 7 := by simp [gs7, hlen6]
  have hlen8 : gs8.length = gs.length + 8 := by simp [gs8, hlen7]
  have hlen9 : gs9.length = gs.length + 9 := by simp [gs9, hlen8]
  have hv1 : ValidMLGates gs1 := validMLGates_snoc gs g1 hval rfl trivial
  have hv2 : ValidMLGates gs2 := validMLGates_snoc gs1 g2 hv1 rfl trivial
  have hv3 : ValidMLGates gs3 := validMLGates_snoc gs2 g3 hv2 rfl trivial
  have hvar_wW1 : (arithDAGVarsWires gs1).getD wW ∅ = {razWIdx m a b} := by
    change (arithDAGVarsWires (gs ++ [g1])).getD gs.length ∅ = _
    rw [ml_varsWires_snoc_last]; rfl
  have hvar_wX1_2 : (arithDAGVarsWires gs2).getD wX1 ∅ = {razXIdx m a} := by
    have h := ml_varsWires_snoc_last gs1 g2
    rw [hlen1] at h
    exact h
  have hvar_wX2_3 : (arithDAGVarsWires gs3).getD wX2 ∅ = {razXIdx m b} := by
    have h := ml_varsWires_snoc_last gs2 g3
    rw [hlen2] at h
    exact h
  have hvar_wX1_3 : (arithDAGVarsWires gs3).getD wX1 ∅ = {razXIdx m a} := by
    rw [ml_varsWires_prefix_getD gs2 [g3] wX1 (by omega), hvar_wX1_2]
  have hne_ab : razXIdx m a ≠ razXIdx m b := by
    intro h; have hv := congrArg Fin.val h; dsimp only [razXIdx, a, b] at hv; omega
  have hv4 : ValidMLGates gs4 :=
    validMLGates_snoc gs3 (.mul wX1 wX2) hv3
      (by simp [ArithGate.valid, hlen3, wX1, wX2])
      (by dsimp only [GateDisjointAt]; rw [hvar_wX1_3, hvar_wX2_3]; exact Finset.disjoint_singleton.mpr hne_ab)
  have hvar_wXX_4 : (arithDAGVarsWires gs4).getD wXX ∅ = {razXIdx m a, razXIdx m b} := by
    have h := ml_varsWires_snoc_last gs3 (.mul wX1 wX2)
    rw [hlen3] at h
    change (arithDAGVarsWires gs4).getD wXX ∅ = _
    rw [h]
    simp only [arithGateVarsStep, hvar_wX1_3, hvar_wX2_3, Finset.singleton_union]
  have hvar_one_4 : (arithDAGVarsWires gs4).getD wireOne ∅ = ∅ := by
    have hpre : gs4 = gs ++ [g1, g2, g3, .mul wX1 wX2] := by simp [gs4, gs3, gs2, gs1]
    rw [hpre, ml_varsWires_prefix_getD gs _ wireOne hOne.1, hOne.2.1]
  have hv5 : ValidMLGates gs5 :=
    validMLGates_snoc gs4 (.add wXX wireOne) hv4
      (by simp [ArithGate.valid, hlen4, wXX]; omega) trivial
  have hvar_wXX1_5 : (arithDAGVarsWires gs5).getD wXX1 ∅ = {razXIdx m a, razXIdx m b} := by
    have h := ml_varsWires_snoc_last gs4 (.add wXX wireOne)
    rw [hlen4] at h
    change (arithDAGVarsWires gs5).getD wXX1 ∅ = _
    rw [h]
    simp only [arithGateVarsStep, hvar_wXX_4, hvar_one_4, Finset.union_empty]
  have hvar_wW_5 : (arithDAGVarsWires gs5).getD wW ∅ = {razWIdx m a b} := by
    have hpre : gs5 = gs1 ++ [g2, g3, .mul wX1 wX2, .add wXX wireOne] := by
      simp [gs5, gs4, gs3, gs2]
    rw [hpre, ml_varsWires_prefix_getD gs1 _ wW (by omega), hvar_wW1]
  have hv6 : ValidMLGates gs6 :=
    validMLGates_snoc gs5 (.mul wW wXX1) hv5
      (by simp [ArithGate.valid, hlen5, wW, wXX1])
      (by
        dsimp only [GateDisjointAt]
        rw [hvar_wW_5, hvar_wXX1_5, Finset.disjoint_singleton_left]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(razXIdx_ne_razWIdx m a a b).symm, (razXIdx_ne_razWIdx m b a b).symm⟩)
  have hvar_wHead_6 : (arithDAGVarsWires gs6).getD wHead ∅ =
      {razWIdx m a b, razXIdx m a, razXIdx m b} := by
    have h := ml_varsWires_snoc_last gs5 (.mul wW wXX1)
    rw [hlen5] at h
    change (arithDAGVarsWires gs6).getD wHead ∅ = _
    rw [h]
    simp only [arithGateVarsStep, hvar_wW_5, hvar_wXX1_5, Finset.singleton_union]
  have hvar_wInIdx_6 : (arithDAGVarsWires gs6).getD wInIdx ∅ ⊆ intervalVarSet m j.val (lo + 1) := by
    have hpre : gs6 = gs ++ [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1] := by
      simp [gs6, gs5, gs4, gs3, gs2, gs1]
    rw [hpre, ml_varsWires_prefix_getD gs _ wInIdx hIn.1]
    exact hIn.2.1
  have hdisj_head_in : Disjoint ({razWIdx m a b, razXIdx m a, razXIdx m b} : Finset (Fin (razVars m)))
      (intervalVarSet m j.val (lo + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact razWIdx_notMem_intervalVarSet_of_out a b (Or.inl (by dsimp [a]; omega))
    · exact razXIdx_notMem_intervalVarSet_of_out a (Or.inl (by dsimp [a]; omega))
    · exact razXIdx_notMem_intervalVarSet_of_out b (Or.inr (by dsimp [b]; omega))
  have hv7 : ValidMLGates gs7 :=
    validMLGates_snoc gs6 (.mul wHead wInIdx) hv6
      (by simp [ArithGate.valid, hlen6, wHead]; omega)
      (by
        dsimp only [GateDisjointAt]
        rw [hvar_wHead_6]
        exact Finset.disjoint_of_subset_right hvar_wInIdx_6 hdisj_head_in)
  have hvar_wIn_7 : (arithDAGVarsWires gs7).getD wIn ∅ ⊆
      ({razWIdx m a b, razXIdx m a, razXIdx m b} : Finset (Fin (razVars m))) ∪
        intervalVarSet m j.val (lo + 1) := by
    have h := ml_varsWires_snoc_last gs6 (.mul wHead wInIdx)
    rw [hlen6] at h
    change (arithDAGVarsWires gs7).getD wIn ∅ ⊆ _
    rw [h]
    simp only [arithGateVarsStep, hvar_wHead_6]
    exact Finset.union_subset_union_right hvar_wInIdx_6
  have hvar_wRtIdx_7 : (arithDAGVarsWires gs7).getD wRtIdx ∅ ⊆
      intervalVarSet m (L' - j.val) (lo + 2 * j.val + 2) := by
    have hpre : gs7 = gs ++
        [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1, .mul wHead wInIdx] := by
      simp [gs7, gs6, gs5, gs4, gs3, gs2, gs1]
    rw [hpre, ml_varsWires_prefix_getD gs _ wRtIdx hRt.1]
    exact hRt.2.1
  have hdisj_head_rt : Disjoint ({razWIdx m a b, razXIdx m a, razXIdx m b} : Finset (Fin (razVars m)))
      (intervalVarSet m (L' - j.val) (lo + 2 * j.val + 2)) := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact razWIdx_notMem_intervalVarSet_of_out a b (Or.inl (by dsimp [a]; omega))
    · exact razXIdx_notMem_intervalVarSet_of_out a (Or.inl (by dsimp [a]; omega))
    · exact razXIdx_notMem_intervalVarSet_of_out b (Or.inl (by dsimp [b]; omega))
  have hdisj_in_rt : Disjoint (intervalVarSet m j.val (lo + 1))
      (intervalVarSet m (L' - j.val) (lo + 2 * j.val + 2)) :=
    intervalVarSet_disjoint (by omega)
  have hv8 : ValidMLGates gs8 :=
    validMLGates_snoc gs7 (.mul wIn wRtIdx) hv7
      (by simp [ArithGate.valid, hlen7, wIn]; omega)
      (Finset.disjoint_of_subset_left hvar_wIn_7
        (Finset.disjoint_of_subset_right hvar_wRtIdx_7
          (Finset.disjoint_union_left.mpr ⟨hdisj_head_rt, hdisj_in_rt⟩)))
  have hhead_sub : ({razWIdx m a b, razXIdx m a, razXIdx m b} : Finset (Fin (razVars m))) ⊆
      intervalVarSet m (L' + 1) lo := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact razWIdx_mem_intervalVarSet a b (by dsimp [a]; omega) (by dsimp [a, b]; omega)
        (by dsimp [b]; omega)
    · exact razXIdx_mem_intervalVarSet a (by dsimp [a]; omega) (by dsimp [a]; omega)
    · exact razXIdx_mem_intervalVarSet b (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hin_sub : intervalVarSet m j.val (lo + 1) ⊆ intervalVarSet m (L' + 1) lo :=
    intervalVarSet_mono (by omega) (by omega)
  have hrt_sub : intervalVarSet m (L' - j.val) (lo + 2 * j.val + 2) ⊆
      intervalVarSet m (L' + 1) lo :=
    intervalVarSet_mono (by omega) (by omega)
  have hvar_wTerm_8 : (arithDAGVarsWires gs8).getD wTerm ∅ ⊆ intervalVarSet m (L' + 1) lo := by
    have := ml_varsWires_snoc_last gs7 (.mul wIn wRtIdx)
    rw [hlen7] at this
    change (arithDAGVarsWires gs8).getD wTerm ∅ ⊆ _
    rw [this]
    simp only [arithGateVarsStep]
    exact Finset.union_subset (hvar_wIn_7.trans (Finset.union_subset hhead_sub hin_sub))
      (hvar_wRtIdx_7.trans hrt_sub)
  have hvar_acc_8 : (arithDAGVarsWires gs8).getD accW ∅ ⊆ intervalVarSet m (L' + 1) lo := by
    have hpre : gs8 = gs ++
        [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1, .mul wHead wInIdx,
          .mul wIn wRtIdx] := by
      simp [gs8, gs7, gs6, gs5, gs4, gs3, gs2, gs1]
    rw [hpre, ml_varsWires_prefix_getD gs _ accW hAcc.1]
    exact hAcc.2
  have hv9 : ValidMLGates gs9 :=
    validMLGates_snoc gs8 (.add accW wTerm) hv8
      (by simp [ArithGate.valid, hlen8, wTerm]; omega) trivial
  have hres_eq : emitRazOneTerm m wire wireOne L' lo j hlo gs accW = (gs9, gs.length + 8) := by
    simp only [emitRazOneTerm, emitMLGate, gs9, gs8, gs7, gs6, gs5, gs4, gs3, gs2, gs1,
      wW, wX1, wX2, wXX, wXX1, wHead, wIn, wTerm, wInIdx, wRtIdx, g1, g2, g3, a, b,
      List.length_append, List.length_singleton]
  rw [hres_eq]
  refine ⟨[g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1, .mul wHead wInIdx,
      .mul wIn wRtIdx, .add accW wTerm],
    by simp [gs9, gs8, gs7, gs6, gs5, gs4, gs3, gs2, gs1], rfl, by dsimp; omega, hv9, ?_, ?_⟩
  · have := ml_varsWires_snoc_last gs8 (.add accW wTerm)
    rw [hlen8] at this
    change (arithDAGVarsWires gs9).getD (gs.length + 8) ∅ ⊆ _
    rw [this]
    simp only [arithGateVarsStep]
    exact Finset.union_subset hvar_acc_8 hvar_wTerm_8
  · intro R _ φ x
    have he1 : (ArithDAG.evalWires φ x gs1).getD wW 0 = x (razWIdx m a b) := by
      change (ArithDAG.evalWires φ x (gs ++ [g1])).getD gs.length 0 = _
      rw [ml_evalWires_snoc_last]; rfl
    have he2 : (ArithDAG.evalWires φ x gs2).getD wX1 0 = x (razXIdx m a) := by
      have h := ml_evalWires_snoc_last φ x gs1 g2
      rw [hlen1] at h
      exact h
    have he3_x2 : (ArithDAG.evalWires φ x gs3).getD wX2 0 = x (razXIdx m b) := by
      have h := ml_evalWires_snoc_last φ x gs2 g3
      rw [hlen2] at h
      exact h
    have he3_x1 : (ArithDAG.evalWires φ x gs3).getD wX1 0 = x (razXIdx m a) := by
      rw [ml_evalWires_prefix_getD φ x gs2 [g3] wX1 (by omega), he2]
    have he4_xx : (ArithDAG.evalWires φ x gs4).getD wXX 0 = x (razXIdx m a) * x (razXIdx m b) := by
      have h := ml_evalWires_snoc_last φ x gs3 (.mul wX1 wX2)
      rw [hlen3] at h
      change (ArithDAG.evalWires φ x gs4).getD wXX 0 = _
      rw [h]
      simp only [ArithGate.evalStep, he3_x1, he3_x2]
    have he4_one : (ArithDAG.evalWires φ x gs4).getD wireOne 0 = 1 := by
      have hpre : gs4 = gs ++ [g1, g2, g3, .mul wX1 wX2] := by simp [gs4, gs3, gs2, gs1]
      rw [hpre, ml_evalWires_prefix_getD φ x gs _ wireOne hOne.1, hOne.2.2 φ x]
    have he5_xx1 : (ArithDAG.evalWires φ x gs5).getD wXX1 0 =
        x (razXIdx m a) * x (razXIdx m b) + 1 := by
      have h := ml_evalWires_snoc_last φ x gs4 (.add wXX wireOne)
      rw [hlen4] at h
      change (ArithDAG.evalWires φ x gs5).getD wXX1 0 = _
      rw [h]
      simp only [ArithGate.evalStep, he4_xx, he4_one]
    have he5_w : (ArithDAG.evalWires φ x gs5).getD wW 0 = x (razWIdx m a b) := by
      have hpre : gs5 = gs1 ++ [g2, g3, .mul wX1 wX2, .add wXX wireOne] := by
        simp [gs5, gs4, gs3, gs2]
      rw [hpre, ml_evalWires_prefix_getD φ x gs1 _ wW (by omega), he1]
    have he6_hd : (ArithDAG.evalWires φ x gs6).getD wHead 0 =
        x (razWIdx m a b) * (x (razXIdx m a) * x (razXIdx m b) + 1) := by
      have h := ml_evalWires_snoc_last φ x gs5 (.mul wW wXX1)
      rw [hlen5] at h
      change (ArithDAG.evalWires φ x gs6).getD wHead 0 = _
      rw [h]
      simp only [ArithGate.evalStep, he5_w, he5_xx1]
    have he6_in : (ArithDAG.evalWires φ x gs6).getD wInIdx 0 = intervalPolyEval m x j.val (lo + 1) := by
      have hpre : gs6 = gs ++ [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1] := by
        simp [gs6, gs5, gs4, gs3, gs2, gs1]
      rw [hpre, ml_evalWires_prefix_getD φ x gs _ wInIdx hIn.1, hIn.2.2 φ x]
    have he7_in : (ArithDAG.evalWires φ x gs7).getD wIn 0 =
        x (razWIdx m a b) * (x (razXIdx m a) * x (razXIdx m b) + 1) *
          intervalPolyEval m x j.val (lo + 1) := by
      have h := ml_evalWires_snoc_last φ x gs6 (.mul wHead wInIdx)
      rw [hlen6] at h
      change (ArithDAG.evalWires φ x gs7).getD wIn 0 = _
      rw [h]
      simp only [ArithGate.evalStep, he6_hd, he6_in]
    have he7_rt : (ArithDAG.evalWires φ x gs7).getD wRtIdx 0 =
        intervalPolyEval m x (L' - j.val) (lo + 2 * j.val + 2) := by
      have hpre : gs7 = gs ++
          [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1, .mul wHead wInIdx] := by
        simp [gs7, gs6, gs5, gs4, gs3, gs2, gs1]
      rw [hpre, ml_evalWires_prefix_getD φ x gs _ wRtIdx hRt.1, hRt.2.2 φ x]
    have he8_term : (ArithDAG.evalWires φ x gs8).getD wTerm 0 =
        x (razWIdx m a b) * (x (razXIdx m a) * x (razXIdx m b) + 1) *
          intervalPolyEval m x j.val (lo + 1) *
          intervalPolyEval m x (L' - j.val) (lo + 2 * j.val + 2) := by
      have h := ml_evalWires_snoc_last φ x gs7 (.mul wIn wRtIdx)
      rw [hlen7] at h
      change (ArithDAG.evalWires φ x gs8).getD wTerm 0 = _
      rw [h]
      simp only [ArithGate.evalStep, he7_in, he7_rt]
    have he8_acc : (ArithDAG.evalWires φ x gs8).getD accW 0 =
        (ArithDAG.evalWires φ x gs).getD accW 0 := by
      have hpre : gs8 = gs ++
          [g1, g2, g3, .mul wX1 wX2, .add wXX wireOne, .mul wW wXX1, .mul wHead wInIdx,
            .mul wIn wRtIdx] := by
        simp [gs8, gs7, gs6, gs5, gs4, gs3, gs2, gs1]
      rw [hpre, ml_evalWires_prefix_getD φ x gs _ accW hAcc.1]
    have he9 := ml_evalWires_snoc_last φ x gs8 (.add accW wTerm)
    rw [hlen8] at he9
    change (ArithDAG.evalWires φ x gs9).getD (gs.length + 8) 0 = _
    rw [he9]
    simp only [ArithGate.evalStep, he8_acc, he8_term, a, b]

/-- Accumulate the sum over a list `js : List (Fin (L' + 1))` of split terms for `(L' + 1, lo)`. -/
private def emitRazTerms {F : Type} [CommSemiring F] (m : Nat)
    (wire : Nat → Nat → Nat) (wireOne : Nat) (L' lo : Nat)
    (hlo : lo + 2 * (L' + 1) ≤ 2 * m) :
    List (Fin (L' + 1)) → List (ArithGate F (razVars m)) → Nat →
      List (ArithGate F (razVars m)) × Nat
  | [], gs, accW => (gs, accW)
  | j :: js, gs, accW =>
      let (gs1, acc1) := emitRazOneTerm m wire wireOne L' lo j hlo gs accW
      emitRazTerms m wire wireOne L' lo hlo js gs1 acc1

private theorem emitRazTerms_spec {F : Type} [CommSemiring F] (m : Nat)
    (wire : Nat → Nat → Nat) (wireOne : Nat) (L' lo : Nat)
    (hlo : lo + 2 * (L' + 1) ≤ 2 * m) :
    ∀ (js : List (Fin (L' + 1))) (gs : List (ArithGate F (razVars m))) (accW : Nat),
      ValidMLGates gs →
      (wireOne < gs.length ∧ (arithDAGVarsWires gs).getD wireOne ∅ = ∅ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x gs).getD wireOne 0 = 1) →
      (accW < gs.length ∧
        (arithDAGVarsWires gs).getD accW ∅ ⊆ intervalVarSet m (L' + 1) lo) →
      (∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
        wire L₀ lo₀ < gs.length ∧
        (arithDAGVarsWires gs).getD (wire L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x gs).getD (wire L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀) →
      let res := emitRazTerms m wire wireOne L' lo hlo js gs accW
      ∃ ext : List (ArithGate F (razVars m)),
        res.1 = gs ++ ext ∧
        ext.length = 9 * js.length ∧
        res.2 < res.1.length ∧
        ValidMLGates res.1 ∧
        (arithDAGVarsWires res.1).getD res.2 ∅ ⊆ intervalVarSet m (L' + 1) lo ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x res.1).getD res.2 0 =
            (ArithDAG.evalWires φ x gs).getD accW 0 +
              (js.map fun j : Fin (L' + 1) =>
                if h : lo + 2 * j.val + 1 < 2 * m then
                  x (razWIdx m ⟨lo, by omega⟩ ⟨lo + 2 * j.val + 1, h⟩) *
                    (x (razXIdx m ⟨lo, by omega⟩) * x (razXIdx m ⟨lo + 2 * j.val + 1, h⟩) + 1) *
                    intervalPolyEval m x j.val (lo + 1) *
                    intervalPolyEval m x (L' - j.val) (lo + 2 * j.val + 2)
                else 0).sum
  | [], gs, accW, hval, _, hAcc, _ =>
      ⟨[], by simp [emitRazTerms], rfl, hAcc.1, hval, hAcc.2, fun _ _ => by simp [emitRazTerms]⟩
  | j :: js, gs, accW, hval, hOne, hAcc, hPrev => by
      have hjIn := hPrev j.val (lo + 1) (by omega) (by omega)
      have hjRt := hPrev (L' - j.val) (lo + 2 * j.val + 2) (by omega) (by omega)
      obtain ⟨ext1, heq1, hlen1, hacc1, hval1, hvar1, hev1⟩ :=
        emitRazOneTerm_spec m wire wireOne L' lo j hlo gs accW hval hOne hAcc hjIn hjRt
      set gs1 := (emitRazOneTerm m wire wireOne L' lo j hlo gs accW).1
      set acc1 := (emitRazOneTerm m wire wireOne L' lo j hlo gs accW).2
      have hOne1 : wireOne < gs1.length ∧ (arithDAGVarsWires gs1).getD wireOne ∅ = ∅ ∧
          ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
            (ArithDAG.evalWires φ x gs1).getD wireOne 0 = 1 :=
        ⟨by rw [heq1, List.length_append]; omega,
         by rw [heq1, ml_varsWires_prefix_getD gs ext1 wireOne hOne.1, hOne.2.1],
         fun φ x => by rw [heq1, ml_evalWires_prefix_getD φ x gs ext1 wireOne hOne.1, hOne.2.2]⟩
      have hPrev1 : ∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
          wire L₀ lo₀ < gs1.length ∧
          (arithDAGVarsWires gs1).getD (wire L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
          ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
            (ArithDAG.evalWires φ x gs1).getD (wire L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀ := by
        intro L₀ lo₀ hL₀ hlo₀
        have hp := hPrev L₀ lo₀ hL₀ hlo₀
        exact ⟨by rw [heq1, List.length_append]; omega,
          by rw [heq1, ml_varsWires_prefix_getD gs ext1 _ hp.1]; exact hp.2.1,
          fun φ x => by rw [heq1, ml_evalWires_prefix_getD φ x gs ext1 _ hp.1]; exact hp.2.2 φ x⟩
      obtain ⟨ext2, heq2, hlen2, hout2, hval2, hvar2, hev2⟩ :=
        emitRazTerms_spec m wire wireOne L' lo hlo js gs1 acc1 hval1 hOne1 ⟨hacc1, hvar1⟩ hPrev1
      refine ⟨ext1 ++ ext2, ?_, ?_, hout2, hval2, hvar2, ?_⟩
      · change (emitRazTerms m wire wireOne L' lo hlo js gs1 acc1).1 = gs ++ (ext1 ++ ext2)
        rw [heq2, heq1, List.append_assoc]
      · simp [hlen1, hlen2]; omega
      · intro R _ φ x
        change (ArithDAG.evalWires φ x (emitRazTerms m wire wireOne L' lo hlo js gs1 acc1).1).getD
          (emitRazTerms m wire wireOne L' lo hlo js gs1 acc1).2 0 = _
        rw [hev2 φ x, hev1 φ x]
        have hjlt : lo + 2 * j.val + 1 < 2 * m := by omega
        simp only [List.map_cons, List.sum_cons, hjlt, ↓reduceDIte]
        rw [add_assoc]

/-- Emit all interval wires of half-length `L' + 1` for start positions `lo ∈ los`. -/
private def emitRazLevel {F : Type} [CommSemiring F] (m : Nat)
    (wireOne : Nat) (L' : Nat) :
    List Nat → List (ArithGate F (razVars m)) → (Nat → Nat → Nat) →
      List (ArithGate F (razVars m)) × (Nat → Nat → Nat)
  | [], gs, wire => (gs, wire)
  | lo :: los, gs, wire =>
      if hlo : lo + 2 * (L' + 1) ≤ 2 * m then
        let (gs0, acc0) := emitMLGate gs (.const 0)
        let (gs1, outW) :=
          emitRazTerms m wire wireOne L' lo hlo (List.finRange (L' + 1)) gs0 acc0
        let wire1 := fun L'' lo'' => if L'' = L' + 1 ∧ lo'' = lo then outW else wire L'' lo''
        emitRazLevel m wireOne L' los gs1 wire1
      else
        emitRazLevel m wireOne L' los gs wire

private theorem emitRazLevel_spec {F : Type} [CommSemiring F] (m : Nat)
    (wireOne : Nat) (L' : Nat) :
    ∀ (los : List Nat) (gs : List (ArithGate F (razVars m))) (wire : Nat → Nat → Nat),
      ValidMLGates gs →
      (wireOne < gs.length ∧ (arithDAGVarsWires gs).getD wireOne ∅ = ∅ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x gs).getD wireOne 0 = 1) →
      (∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
        wire L₀ lo₀ < gs.length ∧
        (arithDAGVarsWires gs).getD (wire L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x gs).getD (wire L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀) →
      (∀ lo₀, lo₀ + 2 * (L' + 1) ≤ 2 * m → lo₀ ∉ los →
        (wire (L' + 1) lo₀ < gs.length ∧
          (arithDAGVarsWires gs).getD (wire (L' + 1) lo₀) ∅ ⊆ intervalVarSet m (L' + 1) lo₀ ∧
          ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
            (ArithDAG.evalWires φ x gs).getD (wire (L' + 1) lo₀) 0 =
              intervalPolyEval m x (L' + 1) lo₀) ∨ True) →
      let res := emitRazLevel m wireOne L' los gs wire
      ∃ ext : List (ArithGate F (razVars m)),
        res.1 = gs ++ ext ∧
        ext.length ≤ los.length * (9 * (L' + 1) + 1) ∧
        ValidMLGates res.1 ∧
        (∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
          res.2 L₀ lo₀ = wire L₀ lo₀) ∧
        (∀ lo₀, lo₀ ∈ los → lo₀ + 2 * (L' + 1) ≤ 2 * m →
          res.2 (L' + 1) lo₀ < res.1.length ∧
          (arithDAGVarsWires res.1).getD (res.2 (L' + 1) lo₀) ∅ ⊆
            intervalVarSet m (L' + 1) lo₀ ∧
          ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
            (ArithDAG.evalWires φ x res.1).getD (res.2 (L' + 1) lo₀) 0 =
              intervalPolyEval m x (L' + 1) lo₀) := by
  intro los
  induction los with
  | nil =>
      intro gs wire hval _ _ _
      exact ⟨[], by simp [emitRazLevel], by simp, hval, fun _ _ _ _ => rfl, fun _ h => nomatch h⟩
  | cons lo los ih =>
      intro gs wire hval hOne hPrev _
      by_cases hlo : lo + 2 * (L' + 1) ≤ 2 * m
      · set gs0 := gs ++ [.const (0 : F)]
        set acc0 := gs.length
        have hval0 : ValidMLGates gs0 := validMLGates_snoc gs (.const 0) hval rfl trivial
        have hOne0 : wireOne < gs0.length ∧ (arithDAGVarsWires gs0).getD wireOne ∅ = ∅ ∧
            ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
              (ArithDAG.evalWires φ x gs0).getD wireOne 0 = 1 :=
          ⟨by simp [gs0]; omega,
           by rw [ml_varsWires_prefix_getD gs [.const 0] wireOne hOne.1, hOne.2.1],
           fun φ x => by rw [ml_evalWires_prefix_getD φ x gs [.const 0] wireOne hOne.1, hOne.2.2]⟩
        have hAcc0 : acc0 < gs0.length ∧
            (arithDAGVarsWires gs0).getD acc0 ∅ ⊆ intervalVarSet m (L' + 1) lo := by
          refine ⟨by simp [gs0, acc0], ?_⟩
          have hv := ml_varsWires_snoc_last gs (.const (0 : F))
          change (arithDAGVarsWires gs0).getD acc0 ∅ ⊆ _
          rw [hv]; simp [arithGateVarsStep]
        have hPrev0 : ∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
            wire L₀ lo₀ < gs0.length ∧
            (arithDAGVarsWires gs0).getD (wire L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
            ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
              (ArithDAG.evalWires φ x gs0).getD (wire L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀ := by
          intro L₀ lo₀ hL₀ hlo₀
          have hp := hPrev L₀ lo₀ hL₀ hlo₀
          exact ⟨by simp [gs0]; omega,
            by rw [ml_varsWires_prefix_getD gs [.const 0] _ hp.1]; exact hp.2.1,
            fun φ x => by rw [ml_evalWires_prefix_getD φ x gs [.const 0] _ hp.1]; exact hp.2.2 φ x⟩
        obtain ⟨ext1, heq1, hlen1, hout1, hval1, hvar1, hev1⟩ :=
          emitRazTerms_spec m wire wireOne L' lo hlo (List.finRange (L' + 1)) gs0 acc0
            hval0 hOne0 hAcc0 hPrev0
        set gs1 := (emitRazTerms m wire wireOne L' lo hlo (List.finRange (L' + 1)) gs0 acc0).1
        set outW := (emitRazTerms m wire wireOne L' lo hlo (List.finRange (L' + 1)) gs0 acc0).2
        let wire1 := fun L'' lo'' => if L'' = L' + 1 ∧ lo'' = lo then outW else wire L'' lo''
        have hgs1_eq : gs1 = gs ++ (.const 0 :: ext1) := by
          rw [heq1]; simp [gs0]
        have hOne1 : wireOne < gs1.length ∧ (arithDAGVarsWires gs1).getD wireOne ∅ = ∅ ∧
            ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
              (ArithDAG.evalWires φ x gs1).getD wireOne 0 = 1 :=
          ⟨by rw [hgs1_eq, List.length_append]; omega,
           by rw [hgs1_eq, ml_varsWires_prefix_getD gs _ wireOne hOne.1, hOne.2.1],
           fun φ x => by rw [hgs1_eq, ml_evalWires_prefix_getD φ x gs _ wireOne hOne.1, hOne.2.2]⟩
        have hPrev1 : ∀ L₀ lo₀, L₀ ≤ L' → lo₀ + 2 * L₀ ≤ 2 * m →
            wire1 L₀ lo₀ < gs1.length ∧
            (arithDAGVarsWires gs1).getD (wire1 L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
            ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
              (ArithDAG.evalWires φ x gs1).getD (wire1 L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀ := by
          intro L₀ lo₀ hL₀ hlo₀
          have hne : ¬ (L₀ = L' + 1 ∧ lo₀ = lo) := fun h => by omega
          have hw1 : wire1 L₀ lo₀ = wire L₀ lo₀ := by simp [wire1, hne]
          have hp := hPrev L₀ lo₀ hL₀ hlo₀
          rw [hw1]
          exact ⟨by rw [hgs1_eq, List.length_append]; omega,
            by rw [hgs1_eq, ml_varsWires_prefix_getD gs _ _ hp.1]; exact hp.2.1,
            fun φ x => by rw [hgs1_eq, ml_evalWires_prefix_getD φ x gs _ _ hp.1]; exact hp.2.2 φ x⟩
        obtain ⟨ext2, heq2, hlen2, hval2, hpres2, hnew2⟩ :=
          ih gs1 wire1 hval1 hOne1 hPrev1 (fun _ _ _ => Or.inr trivial)
        have hres_eq : emitRazLevel m wireOne L' (lo :: los) gs wire =
            emitRazLevel m wireOne L' los gs1 wire1 := by
          simp only [emitRazLevel, hlo, ↓reduceDIte, emitMLGate, gs1, outW, wire1, gs0, acc0]
        rw [hres_eq]
        refine ⟨(.const 0 :: ext1) ++ ext2, ?_, ?_, hval2, ?_, ?_⟩
        · rw [heq2, hgs1_eq, List.append_assoc]
        · simp only [List.length_append, List.length_cons, List.length_finRange] at hlen1 hlen2 ⊢
          have hmul : (los.length + 1) * (9 * (L' + 1) + 1) =
              los.length * (9 * (L' + 1) + 1) + (9 * (L' + 1) + 1) := by ring
          omega
        · intro L₀ lo₀ hL₀ hlo₀
          have hne : ¬ (L₀ = L' + 1 ∧ lo₀ = lo) := fun h => by omega
          rw [hpres2 L₀ lo₀ hL₀ hlo₀]
          simp [wire1, hne]
        · intro lo₀ hmem hlo₀
          by_cases htl : lo₀ ∈ los
          · exact hnew2 lo₀ htl hlo₀
          · have heq_lo : lo₀ = lo := (List.mem_cons.mp hmem).resolve_right htl
            subst lo₀
            have hkeep : ∀ (ls : List Nat) (g : List (ArithGate F (razVars m))) (w : Nat → Nat → Nat),
                lo ∉ ls → (emitRazLevel m wireOne L' ls g w).2 (L' + 1) lo = w (L' + 1) lo := by
              intro ls
              induction ls with
              | nil => intro _ _ _; rfl
              | cons a as iha =>
                  intro g w hnot
                  have hne : lo ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
                  have hna : lo ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
                  unfold emitRazLevel
                  split_ifs with ha
                  · rw [iha _ _ hna]; simp [hne]
                  · exact iha _ _ hna
            rw [hkeep los gs1 wire1 htl]
            have hw1_self : wire1 (L' + 1) lo = outW := by simp [wire1]
            rw [hw1_self]
            refine ⟨by rw [heq2, List.length_append]; omega,
              by rw [heq2, ml_varsWires_prefix_getD gs1 ext2 outW hout1]; exact hvar1,
              fun φ x => ?_⟩
            rw [heq2, ml_evalWires_prefix_getD φ x gs1 ext2 outW hout1, hev1 φ x]
            have he0 : (ArithDAG.evalWires φ x gs0).getD acc0 0 = 0 := by
              have h := ml_evalWires_snoc_last φ x gs (.const (0 : F))
              change (ArithDAG.evalWires φ x gs0).getD acc0 0 = _
              rw [h]; simp [ArithGate.evalStep]
            rw [he0, zero_add]
            rw [intervalPolyEval]
      · have hres_eq : emitRazLevel m wireOne L' (lo :: los) gs wire =
            emitRazLevel m wireOne L' los gs wire := by
          simp only [emitRazLevel, hlo, ↓reduceDIte]
        rw [hres_eq]
        obtain ⟨ext2, heq2, hlen2, hval2, hpres2, hnew2⟩ :=
          ih gs wire hval hOne hPrev (fun _ _ _ => Or.inr trivial)
        refine ⟨ext2, heq2, ?_, hval2, hpres2, fun lo₀ hmem hlo₀ => ?_⟩
        · simp only [List.length_cons]
          have hmul : (los.length + 1) * (9 * (L' + 1) + 1) =
              los.length * (9 * (L' + 1) + 1) + (9 * (L' + 1) + 1) := by ring
          omega
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd hlo₀ hlo
          · exact hnew2 lo₀ htl hlo₀

/-- Bottom-up DP builder constructing all interval wires for half-lengths `0, 1, …, L`. -/
private def emitRazLevels {F : Type} [CommSemiring F] (m : Nat) :
    Nat → List (ArithGate F (razVars m)) × (Nat → Nat → Nat)
  | 0 => ([.const 1], fun _ _ => 0)
  | L + 1 =>
      let (gs, wire) := emitRazLevels m L
      emitRazLevel m 0 L (List.range (2 * m + 1 - 2 * (L + 1))) gs wire

private theorem emitRazLevels_spec {F : Type} [CommSemiring F] (m : Nat) :
    ∀ L : Nat,
      let res := emitRazLevels (F := F) m L
      ValidMLGates res.1 ∧
      res.1.length ≤ 1 + L * (2 * m * (9 * L + 1)) ∧
      (0 < res.1.length ∧ (arithDAGVarsWires res.1).getD 0 ∅ = ∅ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x res.1).getD 0 0 = 1) ∧
      ∀ L₀ lo₀, L₀ ≤ L → lo₀ + 2 * L₀ ≤ 2 * m →
        res.2 L₀ lo₀ < res.1.length ∧
        (arithDAGVarsWires res.1).getD (res.2 L₀ lo₀) ∅ ⊆ intervalVarSet m L₀ lo₀ ∧
        ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin (razVars m) → R),
          (ArithDAG.evalWires φ x res.1).getD (res.2 L₀ lo₀) 0 = intervalPolyEval m x L₀ lo₀
  | 0 => by
      refine ⟨validMLGates_snoc [] (.const 1) ⟨rfl, fun _ h => nomatch h⟩ rfl trivial,
        by simp [emitRazLevels], ?_, ?_⟩
      · refine ⟨by simp [emitRazLevels],
          by simp [emitRazLevels, arithDAGVarsWires, arithGateVarsStep],
          fun φ x => by simp [emitRazLevels, ArithDAG.evalWires, ArithGate.evalStep]⟩
      · intro L₀ lo₀ hL₀ _
        have h0 : L₀ = 0 := by omega
        subst h0
        refine ⟨by simp [emitRazLevels],
          by simp [emitRazLevels, arithDAGVarsWires, arithGateVarsStep],
          fun φ x => by simp [emitRazLevels, ArithDAG.evalWires, ArithGate.evalStep, intervalPolyEval]⟩
  | L + 1 => by
      obtain ⟨hval, hlen, hOne, hPrev⟩ := emitRazLevels_spec (F := F) m L
      set gs := (emitRazLevels (F := F) m L).1
      set wire := (emitRazLevels (F := F) m L).2
      obtain ⟨ext, heq, hext_len, hval', hpres, hnew⟩ :=
        emitRazLevel_spec m 0 L (List.range (2 * m + 1 - 2 * (L + 1))) gs wire
          hval hOne hPrev (fun _ _ _ => Or.inr trivial)
      have hstep_eq : emitRazLevels (F := F) m (L + 1) =
          emitRazLevel m 0 L (List.range (2 * m + 1 - 2 * (L + 1))) gs wire := rfl
      rw [hstep_eq]
      refine ⟨hval', ?_, ?_, ?_⟩
      · rw [heq, List.length_append]
        rw [List.length_range] at hext_len
        have h1 : (2 * m + 1 - 2 * (L + 1)) * (9 * (L + 1) + 1) ≤
            2 * m * (9 * (L + 1) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : L * (2 * m * (9 * L + 1)) ≤ L * (2 * m * (9 * (L + 1) + 1)) :=
          Nat.mul_le_mul_left L (Nat.mul_le_mul_left (2 * m) (by omega))
        have h3 : (L + 1) * (2 * m * (9 * (L + 1) + 1)) =
            L * (2 * m * (9 * (L + 1) + 1)) + 2 * m * (9 * (L + 1) + 1) := by ring
        omega
      · exact ⟨by rw [heq, List.length_append]; omega,
          by rw [heq, ml_varsWires_prefix_getD gs ext 0 hOne.1, hOne.2.1],
          fun φ x => by rw [heq, ml_evalWires_prefix_getD φ x gs ext 0 hOne.1, hOne.2.2 φ x]⟩
      · intro L₀ lo₀ hL₀ hlo₀
        by_cases hle : L₀ ≤ L
        · have hp := hPrev L₀ lo₀ hle hlo₀
          rw [hpres L₀ lo₀ hle hlo₀]
          exact ⟨by rw [heq, List.length_append]; omega,
            by rw [heq, ml_varsWires_prefix_getD gs ext _ hp.1]; exact hp.2.1,
            fun φ x => by rw [heq, ml_evalWires_prefix_getD φ x gs ext _ hp.1]; exact hp.2.2 φ x⟩
        · have heqL : L₀ = L + 1 := by omega
          subst heqL
          exact hnew lo₀ (List.mem_range.mpr (by omega)) hlo₀

/-- **Explicit `O(m^3)` Syntactic Multilinear Circuit for `razWitnessPoly F m` (`razWitnessCirc`):**
Bottom-up dynamic programming DAG computing `intervalPoly F m m 0` while enforcing disjoint
syntactic variable sets at every multiplication gate. -/
def razWitnessCirc (F : Type) [CommSemiring F] (m : Nat) : MultilinearCirc F (razVars m) :=
  let res := emitRazLevels (F := F) m m
  have hsp := emitRazLevels_spec (F := F) m m
  { dag := ⟨res.1, res.2 m 0⟩
    multilinear := ⟨⟨hsp.1.1, (hsp.2.2.2 m 0 (Nat.le_refl m) (by omega)).1⟩, hsp.1.2⟩ }

/-- **Specification of `razWitnessCirc F m`:** size `≤ 20 * m ^ 3 + 3` and exact polynomial equality
`(razWitnessCirc F m).toMvPoly = razWitnessPoly F m` over every commutative semiring `F`. -/
theorem razWitnessCirc_spec (F : Type) [CommSemiring F] (m : Nat) :
    (razWitnessCirc F m).size ≤ 20 * m ^ 3 + 3 ∧
    (razWitnessCirc F m).toMvPoly = razWitnessPoly F m := by
  have hsp := emitRazLevels_spec (F := F) m m
  refine ⟨?_, ?_⟩
  · change (emitRazLevels (F := F) m m).1.length ≤ 20 * m ^ 3 + 3
    have h1 := hsp.2.1
    have h2 : m * (2 * m * (9 * m + 1)) = 18 * m ^ 3 + 2 * m ^ 2 := by ring
    have h3 : m ^ 2 ≤ m ^ 3 + 1 := by
      cases m with
      | zero => simp
      | succ k =>
          have : (k + 1) ^ 2 * 1 ≤ (k + 1) ^ 2 * (k + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hpow : (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 := by ring
          omega
    omega
  · exact (hsp.2.2.2 m 0 (Nat.le_refl m) (by omega)).2.2 MvPolynomial.C MvPolynomial.X

/-- **`razWitnessFamily F ∈ MultilinearCircuit_poly` (`razWitnessFamily_inMultilinearCircuitPoly`):**
Over every commutative ring `F`, `razWitnessFamily F` is computed by polynomial-size (`O(m^3)`)
syntactic multilinear arithmetic circuits. -/
theorem razWitnessFamily_inMultilinearCircuitPoly (F : Type) [CommRing F] :
    InMultilinearCircuitPoly F (razWitnessFamily F) := by
  refine ⟨⟨5, 2, fun m => by
      dsimp only [razWitnessFamily, razVars]
      have hsq : 5 * (m + 2) ^ 2 = 5 * (m * m) + 20 * m + 20 := by ring
      have h4 : 4 * m * m = 4 * (m * m) := by ring
      omega⟩,
    fun m => razWitnessCirc F m, 20, 3, fun m => ?_, fun m => ?_⟩
  · dsimp only [razWitnessFamily]
    have h1 := (razWitnessCirc_spec F m).1
    have hcube : 20 * (m + 2) ^ 3 = 20 * m ^ 3 + 120 * m ^ 2 + 240 * m + 160 := by ring
    exact h1.trans (by omega)
  · exact (razWitnessCirc_spec F m).2

/-! ## Section 3: Balanced Non-Crossing Matchings & `m^{Ω(log m)}` Multilinear Formula Lower Bound -/

/-- Number of indices `t ∈ [lo, lo + len - 1]` lying in `Y ⊆ Fin (2 * m)`. -/
private def countY {m : Nat} (Y : Finset (Fin (2 * m))) (lo len : Nat) : Nat :=
  ((List.range len).filter fun t =>
    if h : lo + t < 2 * m then decide (⟨lo + t, h⟩ ∈ Y) else false).length

private theorem countY_zero {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat) :
    countY Y lo 0 = 0 := rfl

private theorem countY_succ {m : Nat} (Y : Finset (Fin (2 * m))) (lo len : Nat)
    (hlt : lo + len < 2 * m) :
    countY Y lo (len + 1) =
      countY Y lo len + if (⟨lo + len, hlt⟩ : Fin (2 * m)) ∈ Y then 1 else 0 := by
  unfold countY
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, hlt, ↓reduceDIte]
  by_cases hm : (⟨lo + len, hlt⟩ : Fin (2 * m)) ∈ Y <;> simp [hm]

private theorem countY_add {m : Nat} (Y : Finset (Fin (2 * m))) (lo a b : Nat)
    (hlt : lo + a + b ≤ 2 * m) :
    countY Y lo (a + b) = countY Y lo a + countY Y (lo + a) b := by
  induction b with
  | zero => simp [countY_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, countY_succ Y lo (a + b) (by omega),
        countY_succ Y (lo + a) b (by omega), ih (by omega), Nat.add_assoc]
      congr 2
      have hfin : (⟨lo + (a + b), by omega⟩ : Fin (2 * m)) = ⟨lo + a + b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hfin]

private theorem countY_full {m : Nat} (Y : Finset (Fin (2 * m))) :
    countY Y 0 (2 * m) = Y.card := by
  unfold countY
  have hbij : ((List.range (2 * m)).filter fun t =>
      if h : 0 + t < 2 * m then decide (⟨0 + t, h⟩ ∈ Y) else false).length =
      (Finset.univ.filter fun i : Fin (2 * m) => i ∈ Y).card := by
    have hnd : ((List.range (2 * m)).filter fun t =>
        if h : 0 + t < 2 * m then decide (⟨0 + t, h⟩ ∈ Y) else false).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun t ht => ⟨t, (List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp ht)).1)⟩)
      (fun t ht => ?_) (fun a _ b _ h => congrArg Fin.val h) (fun i hi => ?_)
    · have hf := (List.mem_filter.mp (List.mem_toFinset.mp ht)).2
      have hlt : t < 2 * m := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
      have h0 : 0 + t < 2 * m := by omega
      simp only [h0, ↓reduceDIte, decide_eq_true_eq] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfin : (⟨t, hlt⟩ : Fin (2 * m)) = ⟨0 + t, h0⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hf
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr i.isLt, ?_⟩), Fin.ext rfl⟩
      have h0 : 0 + i.val < 2 * m := by omega
      simp only [h0, ↓reduceDIte, decide_eq_true_eq]
      have hfin : (⟨0 + i.val, h0⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hi
  rw [hbij]
  congr 1
  ext i; simp

/-- Signed prefix discrepancy `2 * countY Y lo t - t` on `[lo, lo + t - 1]`. -/
private def prefixBal {m : Nat} (Y : Finset (Fin (2 * m))) (lo t : Nat) : Int :=
  2 * (countY Y lo t : Int) - (t : Int)

private theorem prefixBal_step {m : Nat} (Y : Finset (Fin (2 * m))) (lo t : Nat)
    (hlt : lo + t < 2 * m) :
    prefixBal Y lo (t + 1) =
      prefixBal Y lo t + if (⟨lo + t, hlt⟩ : Fin (2 * m)) ∈ Y then 1 else -1 := by
  unfold prefixBal
  rw [countY_succ Y lo t hlt]
  by_cases hm : (⟨lo + t, hlt⟩ : Fin (2 * m)) ∈ Y <;> simp [hm] <;> omega

private theorem prefixBal_pos_of_nonzero {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat)
    (hlo : lo < 2 * m) (hstart : (⟨lo, hlo⟩ : Fin (2 * m)) ∈ Y) :
    ∀ k : Nat, 1 ≤ k → lo + k ≤ 2 * m →
      (∀ t : Nat, 1 ≤ t → t ≤ k → prefixBal Y lo t ≠ 0) →
      0 < prefixBal Y lo k := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hle hnz
      cases k with
      | zero =>
          have hstep := prefixBal_step Y lo 0 (by omega)
          have h0 : prefixBal Y lo 0 = 0 := by simp [prefixBal, countY_zero]
          have hfin : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = ⟨lo, hlo⟩ := Fin.ext (Nat.add_zero lo)
          rw [hstep, h0, hfin, ite_eq_left hstart]; omega
      | succ k' =>
          have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hnz t ht1 (by omega))
          have hstep := prefixBal_step Y lo (k' + 1) (by omega)
          have hne := hnz (k' + 2) (by omega) (Nat.le_refl _)
          by_cases hm : (⟨lo + (k' + 1), by omega⟩ : Fin (2 * m)) ∈ Y
          · rw [hstep, ite_eq_left hm]; omega
          · rw [hstep, ite_eq_right hm] at hne ⊢; omega

private theorem prefixBal_neg_of_nonzero {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat)
    (hlo : lo < 2 * m) (hstart : (⟨lo, hlo⟩ : Fin (2 * m)) ∉ Y) :
    ∀ k : Nat, 1 ≤ k → lo + k ≤ 2 * m →
      (∀ t : Nat, 1 ≤ t → t ≤ k → prefixBal Y lo t ≠ 0) →
      prefixBal Y lo k < 0 := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hle hnz
      cases k with
      | zero =>
          have hstep := prefixBal_step Y lo 0 (by omega)
          have h0 : prefixBal Y lo 0 = 0 := by simp [prefixBal, countY_zero]
          have hfin : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = ⟨lo, hlo⟩ := Fin.ext (Nat.add_zero lo)
          rw [hstep, h0, hfin, ite_eq_right hstart]; omega
      | succ k' =>
          have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hnz t ht1 (by omega))
          have hstep := prefixBal_step Y lo (k' + 1) (by omega)
          have hne := hnz (k' + 2) (by omega) (Nat.le_refl _)
          by_cases hm : (⟨lo + (k' + 1), by omega⟩ : Fin (2 * m)) ∈ Y
          · rw [hstep, ite_eq_left hm] at hne ⊢; omega
          · rw [hstep, ite_eq_right hm]; omega

/-- **First-Zero Balanced Interval Split Lemma (`exists_balanced_ncm_split`):**
Every nonempty balanced interval `[lo, lo + 2 * (L + 1) - 1]` contains a split `j : Fin (L + 1)`
such that `lo` and `lo + 2 * j + 1` have opposite membership in `Y` (one in `Y`, one in `Z`) and
both sub-intervals `[lo + 1, lo + 2 * j]` and `[lo + 2 * j + 2, lo + 2 * (L + 1) - 1]` are
balanced. -/
private theorem exists_balanced_ncm_split {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (_hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    {L lo : Nat} (hlo : lo + 2 * (L + 1) ≤ 2 * m)
    (hbal : countY Y lo (2 * (L + 1)) = L + 1) :
    ∃ j : Fin (L + 1),
      let a : Fin (2 * m) := ⟨lo, by omega⟩
      let b : Fin (2 * m) := ⟨lo + 2 * j.val + 1, by omega⟩
      ((a ∈ Y ∧ b ∈ Z) ∨ (a ∈ Z ∧ b ∈ Y)) ∧
      countY Y (lo + 1) (2 * j.val) = j.val ∧
      countY Y (lo + 2 * j.val + 2) (2 * (L - j.val)) = L - j.val := by
  classical
  have hex : ∃ t : Nat, 1 ≤ t ∧ t ≤ 2 * (L + 1) ∧ prefixBal Y lo t = 0 :=
    ⟨2 * (L + 1), by omega, Nat.le_refl _, by unfold prefixBal; rw [hbal]; omega⟩
  let t₀ := Nat.find hex
  have hspec : 1 ≤ t₀ ∧ t₀ ≤ 2 * (L + 1) ∧ prefixBal Y lo t₀ = 0 := Nat.find_spec hex
  obtain ⟨ht1, htle, ht0⟩ := hspec
  have hmin : ∀ t : Nat, 1 ≤ t → t < t₀ → prefixBal Y lo t ≠ 0 := by
    intro t ht1' hlt hzero
    exact Nat.find_min hex hlt ⟨ht1', by omega, hzero⟩
  have heven : 2 * countY Y lo t₀ = t₀ := by unfold prefixBal at ht0; omega
  have hpos_c : 1 ≤ countY Y lo t₀ := by omega
  let jv := countY Y lo t₀ - 1
  have ht0_eq : t₀ = 2 * jv + 2 := by omega
  have hj_lt : jv < L + 1 := by omega
  have hc_t0 : countY Y lo (2 * jv + 2) = jv + 1 := by
    rw [← ht0_eq]; omega
  let a : Fin (2 * m) := ⟨lo, by omega⟩
  let b : Fin (2 * m) := ⟨lo + 2 * jv + 1, by omega⟩
  have hstep : 0 = prefixBal Y lo (2 * jv + 1) + if b ∈ Y then 1 else -1 := by
    have hs := prefixBal_step Y lo (2 * jv + 1) (by omega)
    have hfin_b : (⟨lo + (2 * jv + 1), by omega⟩ : Fin (2 * m)) = b := Fin.ext (by dsimp [b]; omega)
    rw [show 2 * jv + 1 + 1 = t₀ by omega, ht0, hfin_b] at hs
    exact hs
  have hopp : (a ∈ Y ∧ b ∉ Y) ∨ (a ∉ Y ∧ b ∈ Y) := by
    by_cases ha : a ∈ Y
    · have hpos := prefixBal_pos_of_nonzero Y lo (by omega) ha (2 * jv + 1) (by omega) (by omega)
        (fun t ht1' ht2' => hmin t ht1' (by omega))
      have hb : b ∉ Y := fun hb => by rw [ite_eq_left hb] at hstep; omega
      exact Or.inl ⟨ha, hb⟩
    · have hneg := prefixBal_neg_of_nonzero Y lo (by omega) ha (2 * jv + 1) (by omega) (by omega)
        (fun t ht1' ht2' => hmin t ht1' (by omega))
      have hb : b ∈ Y := by by_contra hb; rw [ite_eq_right hb] at hstep; omega
      exact Or.inr ⟨ha, hb⟩
  refine ⟨⟨jv, hj_lt⟩, ?_, ?_, ?_⟩
  · rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hbZ : b ∈ Z := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ b)).resolve_left hb
      exact Or.inl ⟨ha, hbZ⟩
    · have haZ : a ∈ Z := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ a)).resolve_left ha
      exact Or.inr ⟨haZ, hb⟩
  · dsimp only
    have hsplit1 := countY_add Y lo 1 (2 * jv + 1) (by omega)
    have hsplit2 := countY_add Y (lo + 1) (2 * jv) 1 (by omega)
    rw [show 1 + (2 * jv + 1) = 2 * jv + 2 by omega, hc_t0, hsplit2] at hsplit1
    have hc1 : countY Y lo 1 = if a ∈ Y then 1 else 0 := by
      have h := countY_succ Y lo 0 (by omega)
      rw [countY_zero] at h
      have hfin : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = a := Fin.ext (Nat.add_zero lo)
      rw [hfin] at h; exact h.trans (Nat.zero_add _)
    have hc2 : countY Y (lo + 1 + 2 * jv) 1 = if b ∈ Y then 1 else 0 := by
      have h := countY_succ Y (lo + 1 + 2 * jv) 0 (by omega)
      rw [countY_zero] at h
      have hfin : (⟨lo + 1 + 2 * jv + 0, by omega⟩ : Fin (2 * m)) = b := Fin.ext (by dsimp [b]; omega)
      rw [hfin] at h; exact h.trans (Nat.zero_add _)
    rw [hc1, hc2] at hsplit1
    rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ite_eq_left ha, ite_eq_right hb] at hsplit1; omega
    · rw [ite_eq_right ha, ite_eq_left hb] at hsplit1; omega
  · dsimp only
    have hsplit := countY_add Y lo (2 * jv + 2) (2 * (L - jv)) (by omega)
    rw [show 2 * jv + 2 + 2 * (L - jv) = 2 * (L + 1) by omega, hbal, hc_t0] at hsplit
    rw [show lo + 2 * jv + 2 = lo + (2 * jv + 2) by omega]
    omega

private theorem list_sum_eq_single_fin {S : Type} [CommSemiring S] {k : Nat}
    (j₀ : Fin k) (f : Fin k → S) (hzero : ∀ j : Fin k, j ≠ j₀ → f j = 0) :
    ((List.finRange k).map f).sum = f j₀ := by
  have hgen : ∀ (xs : List (Fin k)), xs.Nodup → j₀ ∈ xs → (xs.map f).sum = f j₀ := by
    intro xs
    induction xs with
    | nil => intro _ hm; nomatch hm
    | cons a as ih =>
        intro hnd hm
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        by_cases ha : a = j₀
        · subst ha
          have hrest : (as.map f).sum = 0 := by
            have hnot : a ∉ as := hnd.1
            clear ih hm hnd
            induction as with
            | nil => simp
            | cons b bs ihb =>
                have hba : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
                rw [List.map_cons, List.sum_cons, hzero b hba, zero_add]
                exact ihb (fun h => hnot (List.mem_cons_of_mem b h))
          rw [hrest, add_zero]
        · have htl : j₀ ∈ as := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
          rw [hzero a ha, zero_add, ih hnd.2 htl]
  exact hgen (List.finRange k) (List.nodup_finRange k) (List.mem_finRange j₀)

/-- Substitution map sending primary variables `X_i` to `MvPolynomial.X i` and selector variables
`W_{a, b}` to constants `MvPolynomial.C (σ (razWIdx m a b))`. -/
noncomputable def razSubst (F : Type) [CommSemiring F] (m : Nat)
    (σ : Fin (razVars m) → F) (v : Fin (razVars m)) : MvPolynomial (Fin (2 * m)) F :=
  match razXInv m v with
  | some j => MvPolynomial.X j
  | none => MvPolynomial.C (σ v)

private theorem razSubst_razXIdx (F : Type) [CommSemiring F] (m : Nat)
    (σ : Fin (razVars m) → F) (i : Fin (2 * m)) :
    razSubst F m σ (razXIdx m i) = MvPolynomial.X i := by
  unfold razSubst; rw [razXInv_razXIdx]

private theorem razSubst_razWIdx (F : Type) [CommSemiring F] (m : Nat)
    (σ : Fin (razVars m) → F) (a b : Fin (2 * m)) :
    razSubst F m σ (razWIdx m a b) = MvPolynomial.C (σ (razWIdx m a b)) := by
  unfold razSubst razXInv razWIdx
  have hge : ¬ (2 * m + a.val * (2 * m) + b.val < 2 * m) := by omega
  simp [hge]

/-- **Recursive Balanced Non-Crossing Matching Existence & Exact Evaluation
(`exists_balanced_ncm_matching`):**
For any balanced interval `[lo, lo + 2 * L - 1]`, there exists a list of `L` pairwise-disjoint
non-crossing opposite-color edges `es` inside `[lo, lo + 2 * L - 1]` such that under ANY selector
assignment `σ` agreeing with `es` on `[lo, lo + 2 * L - 1]`, `intervalPolyEval` collapses to the
exact product `∏_{(a, b) ∈ es} (X_a * X_b + 1)`. -/
private theorem exists_balanced_ncm_matching {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ) :
    ∀ (L lo : Nat), lo + 2 * L ≤ 2 * m → countY Y lo (2 * L) = L →
      ∃ es : List (Fin (2 * m) × Fin (2 * m)),
        es.length = L ∧
        (∀ e ∈ es, lo ≤ e.1.val ∧ e.1.val < e.2.val ∧ e.2.val < lo + 2 * L) ∧
        (∀ e ∈ es, (e.1 ∈ Y ∧ e.2 ∈ Z) ∨ (e.1 ∈ Z ∧ e.2 ∈ Y)) ∧
        (es.map Prod.fst ++ es.map Prod.snd).Nodup ∧
        ∀ (F : Type) [CommSemiring F] (σ : Fin (razVars m) → F),
          (∀ a b : Fin (2 * m), lo ≤ a.val → a.val < b.val → b.val < lo + 2 * L →
            σ (razWIdx m a b) = if (a, b) ∈ es then 1 else 0) →
          intervalPolyEval m (razSubst F m σ) L lo =
            (es.map fun e => MvPolynomial.X e.1 * MvPolynomial.X e.2 + 1).prod := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro lo hlo hbal
      cases L with
      | zero =>
          refine ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), by simp, ?_⟩
          intro F _ σ _; simp [intervalPolyEval]
      | succ L' =>
          obtain ⟨j, hcol, hbal1, hbal2⟩ := exists_balanced_ncm_split hdisj hcov hlo hbal
          let a₀ : Fin (2 * m) := ⟨lo, by omega⟩
          let b₀ : Fin (2 * m) := ⟨lo + 2 * j.val + 1, by omega⟩
          obtain ⟨es1, hlen1, hrng1, hcol1, hnd1, hev1⟩ :=
            ih j.val j.isLt (lo + 1) (by omega) hbal1
          obtain ⟨es2, hlen2, hrng2, hcol2, hnd2, hev2⟩ :=
            ih (L' - j.val) (by omega) (lo + 2 * j.val + 2) (by omega) hbal2
          let es := (a₀, b₀) :: (es1 ++ es2)
          have hmem_range : ∀ x ∈ es1.map Prod.fst ++ es1.map Prod.snd,
              lo + 1 ≤ x.val ∧ x.val < lo + 2 * j.val + 1 := by
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
              have hr := hrng1 e he; omega
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
              have hr := hrng1 e he; omega
          have hmem_range2 : ∀ x ∈ es2.map Prod.fst ++ es2.map Prod.snd,
              lo + 2 * j.val + 2 ≤ x.val ∧ x.val < lo + 2 * (L' + 1) := by
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
              have hr := hrng2 e he; omega
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
              have hr := hrng2 e he; omega
          have hnd_all : (es.map Prod.fst ++ es.map Prod.snd).Nodup := by
            have hperm : (es.map Prod.fst ++ es.map Prod.snd).Perm
                (a₀ :: b₀ :: ((es1.map Prod.fst ++ es1.map Prod.snd) ++
                  (es2.map Prod.fst ++ es2.map Prod.snd))) := by
              simp only [es, List.map_cons, List.map_append, List.cons_append]
              refine List.Perm.cons a₀ ?_
              have h1 : (es1.map Prod.fst ++ es2.map Prod.fst ++
                  (b₀ :: (es1.map Prod.snd ++ es2.map Prod.snd))).Perm
                  (b₀ :: ((es1.map Prod.fst ++ es2.map Prod.fst) ++
                    (es1.map Prod.snd ++ es2.map Prod.snd))) :=
                List.perm_middle
              refine h1.trans (List.Perm.cons b₀ ?_)
              have h2 : (es2.map Prod.fst ++ es1.map Prod.snd).Perm
                  (es1.map Prod.snd ++ es2.map Prod.fst) := List.perm_append_comm
              have ha1 : (es1.map Prod.fst ++ es2.map Prod.fst) ++
                  (es1.map Prod.snd ++ es2.map Prod.snd) =
                  (es1.map Prod.fst ++ (es2.map Prod.fst ++ es1.map Prod.snd)) ++
                    es2.map Prod.snd := by simp [List.append_assoc]
              have ha2 : (es1.map Prod.fst ++ (es1.map Prod.snd ++ es2.map Prod.fst)) ++
                  es2.map Prod.snd =
                  (es1.map Prod.fst ++ es1.map Prod.snd) ++
                    (es2.map Prod.fst ++ es2.map Prod.snd) := by simp [List.append_assoc]
              exact (List.Perm.of_eq ha1).trans
                (((List.Perm.append_left _ h2).append_right _).trans (List.Perm.of_eq ha2))
            rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons, List.nodup_append]
            refine ⟨?_, ?_, hnd1, hnd2, ?_⟩
            · intro hm
              rcases List.mem_cons.mp hm with heq | hm'
              · have hv := congrArg Fin.val heq; dsimp [a₀, b₀] at hv; omega
              · rcases List.mem_append.mp hm' with h1 | h2
                · have hr := hmem_range a₀ h1; dsimp [a₀] at hr; omega
                · have hr := hmem_range2 a₀ h2; dsimp [a₀] at hr; omega
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · have hr := hmem_range b₀ h1; dsimp [b₀] at hr; omega
              · have hr := hmem_range2 b₀ h2; dsimp [b₀] at hr; omega
            · intro x hx1 y hx2 hxy
              subst hxy
              have r1 := hmem_range x hx1
              have r2 := hmem_range2 x hx2
              omega
          refine ⟨es, by simp [es, hlen1, hlen2]; omega, ?_, ?_, hnd_all, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · dsimp only [a₀, b₀]; omega
            · rcases List.mem_append.mp he' with h1 | h2
              · have hr := hrng1 e h1; omega
              · have hr := hrng2 e h2; omega
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hcol
            · rcases List.mem_append.mp he' with h1 | h2
              · exact hcol1 e h1
              · exact hcol2 e h2
          · intro F _ σ hσ
            rw [intervalPolyEval]
            rw [list_sum_eq_single_fin j]
            · have hlt : lo + 2 * j.val + 1 < 2 * m := by omega
              simp only [hlt, ↓reduceDIte]
              rw [razSubst_razWIdx, razSubst_razXIdx, razSubst_razXIdx]
              have hw1 : σ (razWIdx m ⟨lo, by omega⟩ ⟨lo + 2 * j.val + 1, hlt⟩) = 1 := by
                rw [hσ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have hmem : ((⟨lo, by omega⟩ : Fin (2 * m)),
                    (⟨lo + 2 * j.val + 1, hlt⟩ : Fin (2 * m))) ∈ es := List.mem_cons_self
                simp [hmem]
              have hσ1 : ∀ a b : Fin (2 * m), lo + 1 ≤ a.val → a.val < b.val →
                  b.val < lo + 1 + 2 * j.val →
                  σ (razWIdx m a b) = if (a, b) ∈ es1 then 1 else 0 := by
                intro a b ha hab hb
                rw [hσ a b (by omega) hab (by omega)]
                have hiff : (a, b) ∈ es ↔ (a, b) ∈ es1 := by
                  simp only [es, List.mem_cons, List.mem_append]
                  constructor
                  · rintro (heq | h1 | h2)
                    · have hv := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) heq
                      dsimp [a₀] at hv; omega
                    · exact h1
                    · have hr := hrng2 (a, b) h2; dsimp at hr; omega
                  · intro h1; exact Or.inr (Or.inl h1)
                simp [hiff]
              have hσ2 : ∀ a b : Fin (2 * m), lo + 2 * j.val + 2 ≤ a.val → a.val < b.val →
                  b.val < lo + 2 * j.val + 2 + 2 * (L' - j.val) →
                  σ (razWIdx m a b) = if (a, b) ∈ es2 then 1 else 0 := by
                intro a b ha hab hb
                rw [hσ a b (by omega) hab (by omega)]
                have hiff : (a, b) ∈ es ↔ (a, b) ∈ es2 := by
                  simp only [es, List.mem_cons, List.mem_append]
                  constructor
                  · rintro (heq | h1 | h2)
                    · have hv := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) heq
                      dsimp [a₀] at hv; omega
                    · have hr := hrng1 (a, b) h1; dsimp at hr; omega
                    · exact h2
                  · intro h2; exact Or.inr (Or.inr h2)
                simp [hiff]
              rw [hw1, map_one, one_mul, hev1 F σ hσ1, hev2 F σ hσ2]
              simp only [es, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
                mul_assoc, a₀, b₀]
            · intro j' hj'
              have hlt' : lo + 2 * j'.val + 1 < 2 * m := by omega
              simp only [hlt', ↓reduceDIte]
              rw [razSubst_razWIdx]
              have hnot : ((⟨lo, by omega⟩ : Fin (2 * m)),
                  (⟨lo + 2 * j'.val + 1, hlt'⟩ : Fin (2 * m))) ∉ es := by
                simp only [es, List.mem_cons, List.mem_append, not_or]
                refine ⟨?_, ?_, ?_⟩
                · intro heq
                  have hv := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.2.val) heq
                  dsimp [b₀] at hv
                  exact hj' (Fin.ext (by omega))
                · intro h1; have hr := hrng1 _ h1; dsimp at hr; omega
                · intro h2; have hr := hrng2 _ h2; dsimp at hr; omega
              rw [hσ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ite_eq_right hnot,
                map_zero, zero_mul, zero_mul, zero_mul]

/-- **Full-Rank Balanced-Partition Substitution for `razWitnessPoly`
(`exists_razWitness_fullRank_assign`):**
For every field `F`, every `m : Nat`, and every balanced bipartition `(Y, Z)` of `Fin (2 * m)`,
there exists a `{0, 1}` assignment `σ : Fin (razVars m) → F` under which `razWitnessPoly F m`
specializes to a polynomial of exact partial-derivative matrix rank `2 ^ m`. -/
theorem exists_razWitness_fullRank_assign {F : Type} [Field F] {m : Nat}
    {Y Z : Finset (Fin (2 * m))} (hdisj : Disjoint Y Z) (hcov : Y ∪ Z = Finset.univ)
    (hY : Y.card = m) (hZ : Z.card = m) :
    ∃ σ : Fin (razVars m) → F,
      (partMatrix Y Z (MvPolynomial.eval₂ MvPolynomial.C (razSubst F m σ)
        (razWitnessPoly F m))).rank = 2 ^ m := by
  classical
  have hbal : countY Y 0 (2 * m) = m := (countY_full Y).trans hY
  obtain ⟨es, hlen, hrng, hcol, hnd, hev⟩ :=
    exists_balanced_ncm_matching hdisj hcov m 0 (by omega) hbal
  let σ : Fin (razVars m) → F := fun v =>
    if ∃ a b : Fin (2 * m), v = razWIdx m a b ∧ (a, b) ∈ es then 1 else 0
  refine ⟨σ, ?_⟩
  have hσ_agree : ∀ a b : Fin (2 * m), 0 ≤ a.val → a.val < b.val → b.val < 0 + 2 * m →
      σ (razWIdx m a b) = if (a, b) ∈ es then 1 else 0 := by
    intro a b _ _ _
    dsimp only [σ]
    have hiff : (∃ a' b' : Fin (2 * m), razWIdx m a b = razWIdx m a' b' ∧ (a', b') ∈ es) ↔
        (a, b) ∈ es := by
      constructor
      · rintro ⟨a', b', heq, hm⟩
        obtain ⟨rfl, rfl⟩ := razWIdx_injective m heq
        exact hm
      · intro hm; exact ⟨a, b, rfl, hm⟩
    by_cases hm : (a, b) ∈ es
    · simp only [hm, hiff, ↓reduceIte]
    · simp only [hm, hiff, ↓reduceIte]
  have heval_eq : MvPolynomial.eval₂ MvPolynomial.C (razSubst F m σ) (razWitnessPoly F m) =
      (es.map fun e => MvPolynomial.X e.1 * MvPolynomial.X e.2 + 1).prod := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C (razSubst F m σ))
      (intervalPolyEval m MvPolynomial.X m 0) = _
    rw [map_intervalPolyEval]
    have hfn : (fun v => (MvPolynomial.eval₂Hom MvPolynomial.C (razSubst F m σ))
        (MvPolynomial.X v)) = razSubst F m σ := by
      funext v; simp [MvPolynomial.eval₂Hom_X']
    rw [hfn]
    exact hev F σ hσ_agree
  let y : Fin m → Fin (2 * m) := fun k =>
    let e := es[k.val]'(by omega)
    if e.1 ∈ Y then e.1 else e.2
  let z : Fin m → Fin (2 * m) := fun k =>
    let e := es[k.val]'(by omega)
    if e.1 ∈ Y then e.2 else e.1
  have hy_mem : ∀ k : Fin m, y k ∈ Y := by
    intro k
    dsimp only [y]
    have hc := hcol (es[k.val]'(by omega)) (List.getElem_mem (by omega))
    split_ifs with h1
    · exact h1
    · rcases hc with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact absurd h1' h1
      · exact h2'
  have hz_mem : ∀ k : Fin m, z k ∈ Z := by
    intro k
    dsimp only [z]
    have hc := hcol (es[k.val]'(by omega)) (List.getElem_mem (by omega))
    split_ifs with h1
    · rcases hc with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact h2'
      · exact absurd h1 (Finset.disjoint_right.mp hdisj h1')
    · rcases hc with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact absurd h1' h1
      · exact h1'
  have hnd_get : ∀ {i j : Nat} (hi : i < es.length) (hj : j < es.length),
      (es[i].1 = es[j].1 → i = j) ∧
      (es[i].2 = es[j].2 → i = j) ∧
      (es[i].1 ≠ es[j].2) := by
    intro i j hi hj
    rw [List.nodup_append] at hnd
    have hnd1 : (es.map Prod.fst).Nodup := hnd.1
    have hnd2 : (es.map Prod.snd).Nodup := hnd.2.1
    have hdisj12 := hnd.2.2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · let l1 := es.map Prod.fst
      have hi' : i < l1.length := by simp [l1, hi]
      have hj' : j < l1.length := by simp [l1, hj]
      have hget : l1[i]'hi' = l1[j]'hj' := by simpa [l1] using h
      exact (List.Nodup.getElem_inj_iff hnd1).mp hget
    · let l2 := es.map Prod.snd
      have hi' : i < l2.length := by simp [l2, hi]
      have hj' : j < l2.length := by simp [l2, hj]
      have hget : l2[i]'hi' = l2[j]'hj' := by simpa [l2] using h
      exact (List.Nodup.getElem_inj_iff hnd2).mp hget
    · exact hdisj12 es[i].1 (List.mem_map.mpr ⟨es[i], List.getElem_mem hi, rfl⟩)
        es[i].1 (List.mem_map.mpr ⟨es[j], List.getElem_mem hj, h.symm⟩) rfl
  have hy_inj : Function.Injective y := by
    intro k₁ k₂ h
    dsimp only [y] at h
    have hg := hnd_get (i := k₁.val) (j := k₂.val) (by omega) (by omega)
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (hg.1 h)
    · exact absurd h hg.2.2
    · exact absurd h.symm (hnd_get (i := k₂.val) (j := k₁.val) (by omega) (by omega)).2.2
    · exact Fin.ext (hg.2.1 h)
  have hz_inj : Function.Injective z := by
    intro k₁ k₂ h
    dsimp only [z] at h
    have hg := hnd_get (i := k₁.val) (j := k₂.val) (by omega) (by omega)
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (hg.2.1 h)
    · exact absurd h.symm (hnd_get (i := k₂.val) (j := k₁.val) (by omega) (by omega)).2.2
    · exact absurd h hg.2.2
    · exact Fin.ext (hg.1 h)
  have hY_img : Finset.univ.image y = Y := by
    refine Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hy_mem k) ?_
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin, hY]
  have hZ_img : Finset.univ.image z = Z := by
    refine Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hz_mem k) ?_
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin, hZ]
  have hprod_eq : (es.map fun e => (MvPolynomial.X e.1 * MvPolynomial.X e.2 + 1 :
      MvPolynomial (Fin (2 * m)) F)).prod = pairedProdPoly y z (1 : F) := by
    unfold pairedProdPoly
    have hfin : (List.finRange m).map (fun k : Fin m => es[k.val]'(by omega)) = es := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp
    conv_lhs => rw [← hfin, List.map_map]
    have hnd_fr := List.nodup_finRange m
    have hto : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
      ext k; simp
    rw [← hto, ← List.prod_toFinset _ hnd_fr]
    apply congrArg List.prod
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_def, y, z]
    split_ifs <;> simp [mul_comm]
  rw [heval_eq, hprod_eq]
  exact pairedProd_partMatrix_rank_eq hdisj hy_inj hz_inj hY_img hZ_img (one_ne_zero (α := F))

private theorem map_eval_project_razWitness {F : Type} [CommSemiring F] {m : Nat}
    (σ : Fin (razVars m) → F) (Φ : MultilinearFormula F (razVars m))
    (hΦ : Φ.toMvPoly = razWitnessPoly F m) :
    MvPolynomial.map (MvPolynomial.eval σ)
      (Φ.project (razXIdx m) (razXInv m) (razXInv_razXIdx m)
        (razXIdx_of_razXInv_some m)).toMvPoly =
      MvPolynomial.eval₂ MvPolynomial.C (razSubst F m σ) (razWitnessPoly F m) := by
  change MvPolynomial.map (MvPolynomial.eval σ) (Φ.raw.project (razXInv m)).toMvPoly = _
  rw [RawMLFormula.map_eval_project_toMvPoly]
  have hΦ' : Φ.raw.toMvPoly = razWitnessPoly F m := hΦ
  rw [hΦ']
  congr 1
  funext v
  unfold razSubst
  cases razXInv m v <;> rfl

/-- **Explicit Raz (2006) Multilinear Formula Lower Bound for `razWitnessPoly F m`:**
Over every field `F` and every `m` with `4 ≤ qParam m`, every syntactic multilinear formula
computing `razWitnessPoly F m` satisfies
`(qParam m) ^ (rParam m) ≤ Φ.size * 4 ^ (rParam m) * (2 * m + 1)`. -/
theorem razWitnessPoly_multilinear_formula_lb_explicit {F : Type} [Field F] {m : Nat}
    (hq : 4 ≤ qParam m) (Φ : MultilinearFormula F (razVars m))
    (hΦ : Φ.toMvPoly = razWitnessPoly F m) :
    (qParam m) ^ (rParam m) ≤ Φ.size * 4 ^ (rParam m) * (2 * m + 1) := by
  by_contra hlt
  have hsmall : Φ.size * 4 ^ (rParam m) * (2 * m + 1) < (qParam m) ^ (rParam m) :=
    Nat.lt_of_not_ge hlt
  let Φproj :=
    Φ.project (razXIdx m) (razXInv m) (razXInv_razXIdx m) (razXIdx_of_razXInv_some m)
  have hsz : Φproj.size = Φ.size := MultilinearFormula.project_size _ _ _ _ Φ
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hrank_lt⟩ :=
    exists_unbalanced_balanced_partition hq Φproj (hsz.symm ▸ hsmall)
  obtain ⟨σ, hfull⟩ := exists_razWitness_fullRank_assign (F := F) hdisj hcov hY hZ
  have hlow := hrank_lt F (MvPolynomial.eval σ)
  have hmap_eq := map_eval_project_razWitness σ Φ hΦ
  rw [hmap_eq, hfull] at hlow
  exact Nat.lt_irrefl _ hlow

private theorem four_le_qParam_of_ge {m : Nat} (hm : razThreshold ≤ 2 * m) :
    4 ≤ qParam m := by
  by_contra hlt
  have h1 : qParam m + 1 ≤ 4 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have h2 : m < (qParam m + 1) ^ 8 := lt_qParam_succ_pow_eight m
  have h3 : (qParam m + 1) ^ 8 ≤ 4 ^ 8 := Nat.pow_le_pow_left h1 8
  have h4 : 2 * m < 2 * 4 ^ 8 := by omega
  have h5 : 2 * 4 ^ 8 < razThreshold := by
    have ha : 2 * 4 ^ 8 < 2 ^ 18 := by decide
    have hb : 2 ^ 18 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 18 ≤ 256)
    have hc : 2 ^ 256 ≤ (2 ^ 256) ^ 8 := Nat.le_self_pow (by decide : 8 ≠ 0) (2 ^ 256)
    exact ha.trans_le (hb.trans hc)
  exact Nat.not_le_of_lt (h4.trans h5) hm

/-- **Raz (2006) `m^{Ω(log m)}` Multilinear Formula Lower Bound (`razWitnessPoly_multilinear_formula_n_pow_log_n`):**
Over every field `F` and every `m ≥ razThreshold`, every syntactic multilinear formula computing
`razWitnessPoly F m` has size at least `m ^ (Nat.log 2 m / 256)`. -/
theorem razWitnessPoly_multilinear_formula_n_pow_log_n {F : Type} [Field F] {m : Nat}
    (hm : razThreshold ≤ m) (Φ : MultilinearFormula F (razVars m))
    (hΦ : Φ.toMvPoly = razWitnessPoly F m) :
    m ^ (Nat.log 2 m / 256) ≤ Φ.size := by
  have h2m : razThreshold ≤ 2 * m := hm.trans (by omega)
  have hexp := razWitnessPoly_multilinear_formula_lb_explicit (four_le_qParam_of_ge h2m) Φ hΦ
  have hhalf : (2 * m) / 2 = m := Nat.mul_div_right m (by decide : 0 < 2)
  have hlb2 := n_pow_log_n_of_explicit_raz_lb (n := 2 * m) (S := Φ.size) h2m (by simpa [hhalf] using hexp)
  have hmono1 : m ^ (Nat.log 2 m / 256) ≤ (2 * m) ^ (Nat.log 2 m / 256) :=
    Nat.pow_le_pow_left (by omega) _
  have hmono2 : (2 * m) ^ (Nat.log 2 m / 256) ≤ (2 * m) ^ (Nat.log 2 (2 * m) / 256) := by
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (by omega)
    have hpos : 0 < 2 * m := by
      have : 1 ≤ razThreshold := by
        unfold razThreshold
        exact Nat.one_le_pow 8 _ (Nat.pow_pos (by decide : 0 < 2))
      omega
    exact Nat.pow_le_pow_right hpos (Nat.div_le_div_right hlog)
  exact (hmono1.trans hmono2).trans hlb2

/-- **`razWitnessFamily F ∉ MultilinearFormula_poly` (`razWitnessFamily_not_inMultilinearFormulaPoly`):**
Over every field `F`, no polynomial-size family of syntactic multilinear formulas computes
`razWitnessFamily F`. -/
theorem razWitnessFamily_not_inMultilinearFormulaPoly (F : Type) [Field F] :
    ¬ InMultilinearFormulaPoly F (razWitnessFamily F) := by
  rintro ⟨_, Φ, cs, ks, hsz, hcomp⟩
  obtain ⟨m₀, hm₀, hgt⟩ := superpoly_of_n_pow_log_n cs ks
  have hlb := razWitnessPoly_multilinear_formula_n_pow_log_n hm₀ (Φ m₀) (hcomp m₀)
  exact Nat.not_le_of_lt ((hgt m₀ (Nat.le_refl _)).trans_le hlb) (hsz m₀)

/-! ## Section 4: Raz (2006) Strict Separations & Grand Algebraic Complexity Atlas -/

/-- **Ran Raz (FOCS 2004 / Theory of Computing 2006) Strict Separation
`MultilinearFormula_poly ⊊ MultilinearCircuit_poly`:**
Over every field `F`, every polynomial-size syntactic multilinear formula family is simulated by
polynomial-size syntactic multilinear circuits, whereas `razWitnessFamily F` has `O(m^3)`-size
syntactic multilinear circuits (`razWitnessCirc`) yet requires `m^{Ω(log m)}` syntactic multilinear
formula size. -/
theorem multilinear_formula_strictly_below_multilinear_circuit (F : Type) [Field F] :
    (∀ P : PNP.IdealProofSystem.PolyFamily F,
      InMultilinearFormulaPoly F P → InMultilinearCircuitPoly F P) ∧
    (∃ P : PNP.IdealProofSystem.PolyFamily F,
      InMultilinearCircuitPoly F P ∧ ¬ InMultilinearFormulaPoly F P) :=
  ⟨fun _ => inMultilinearFormulaPoly_subset_inMultilinearCircuitPoly,
    razWitnessFamily F,
    razWitnessFamily_inMultilinearCircuitPoly F,
    razWitnessFamily_not_inMultilinearFormulaPoly F⟩

/-- **Strict Separation `MultilinearFormula_poly ⊊ VP` (`multilinear_formula_strictly_below_vp`):**
Over every field `F`, `InMultilinearFormulaPoly F ⊆ IdealProofSystem.InVP F`, while BOTH the
`n × n` Determinant (`detFamily F`, via Bird's division-free circuit `birdDetDAG`) and Raz's
non-crossing interval-matching witness (`razWitnessFamily F`, via `razWitnessCirc`) lie in
`VP \ MultilinearFormula_poly`. -/
theorem multilinear_formula_strictly_below_vp (F : Type) [Field F] :
    (∀ P : PNP.IdealProofSystem.PolyFamily F,
      InMultilinearFormulaPoly F P → PNP.IdealProofSystem.InVP F P) ∧
    (PNP.IdealProofSystem.InVP F (detFamily F) ∧
      ¬ InMultilinearFormulaPoly F (detFamily F)) ∧
    (PNP.IdealProofSystem.InVP F (razWitnessFamily F) ∧
      ¬ InMultilinearFormulaPoly F (razWitnessFamily F)) :=
  ⟨fun _ h => inMultilinearCircuitPoly_subset_inVP
      (inMultilinearFormulaPoly_subset_inMultilinearCircuitPoly h),
    ⟨detFamily_inVP F, detFamily_not_inMultilinearFormulaPoly F⟩,
    ⟨inMultilinearCircuitPoly_subset_inVP (razWitnessFamily_inMultilinearCircuitPoly F),
      razWitnessFamily_not_inMultilinearFormulaPoly F⟩⟩

/-- **Grand Multilinear & Algebraic Complexity Separations Atlas
(`raz_multilinear_and_algebraic_separations_atlas`):**
Unifies all major unconditional algebraic circuit separations and barriers across the library:
1. **Raz (2004/2009) Unconditional `n^{Ω(log n)}` Multilinear Formula Lower Bounds:**
   Over every field `F` and `n ≥ razThreshold`, every syntactic multilinear formula computing
   `permPoly F n` or `detPoly F n` has size at least `n ^ (Nat.log 2 n / 256)`.
2. **Raz (2006) Strict Multilinear Hierarchy `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`:**
   Over every field `F`, `razWitnessFamily F` separates `MultilinearFormula_poly` from
   `MultilinearCircuit_poly` (`O(m^3)` circuit vs. `m^{Ω(log m)}` formula), while `detFamily F ∈ VP`
   and `permanentFamily F ∈ VNP` both lie outside `MultilinearFormula_poly`.
3. **Jerrum–Snir (1982) & Valiant (1980) Monotone Algebraic Separations (`mVP ⊊ mVNP`, `mVP ⊊ VP`):**
   Monotone algebraic circuits require exponential size for both `permFamily` and
   `arborescenceFamily`, separating `mVP` strictly below both `mVNP` and general `VP`.
4. **Forbes–Shpilka–Volk / GKSS Algebraic Natural Proofs Barrier:**
   While partial-derivative matrix rank yields unconditional lower bounds against restricted
   algebraic models (set-multilinear, homogeneous depth-3, and unbounded-depth syntactic multilinear
   formulas), algebraic natural proofs over general polynomial-size circuits are equivalent to the
   absence of universal hitting sets and ruled out by succinct hitting sets. -/
theorem raz_multilinear_and_algebraic_separations_atlas :
    -- Pillar I: Raz (2004/2009) unconditional `n^{Ω(log n)}` multilinear formula bounds for Perm & Det
    (∀ (F : Type) [Field F] (n : Nat), razThreshold ≤ n →
      (∀ Φ : MultilinearFormula F (n * n), Φ.toMvPoly = permPoly F n →
        n ^ (Nat.log 2 n / 256) ≤ Φ.size) ∧
      (∀ Φ : MultilinearFormula F (n * n), Φ.toMvPoly = detPoly F n →
        n ^ (Nat.log 2 n / 256) ≤ Φ.size)) ∧
    -- Pillar II: Raz (2006) `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP` + Det/Perm
    (∀ (F : Type) [Field F],
      ((∀ P : PNP.IdealProofSystem.PolyFamily F,
          InMultilinearFormulaPoly F P → InMultilinearCircuitPoly F P) ∧
        (∀ P : PNP.IdealProofSystem.PolyFamily F,
          InMultilinearCircuitPoly F P → PNP.IdealProofSystem.InVP F P) ∧
        (InMultilinearCircuitPoly F (razWitnessFamily F) ∧
          ¬ InMultilinearFormulaPoly F (razWitnessFamily F)) ∧
        (PNP.IdealProofSystem.InVP F (detFamily F) ∧
          ¬ InMultilinearFormulaPoly F (detFamily F)) ∧
        (PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
          ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F)))) ∧
    -- Pillar III: Jerrum–Snir / Valiant Monotone Algebraic Separations (`mVP ⊊ mVNP`, `mVP ⊊ VP`)
    (((∀ P : PNP.MonotoneAlgebraicCore.PolyFamily,
          PNP.MonotoneAlgebraicCore.InMVP P → PNP.MonotoneAlgebraicCore.InMVNP P) ∧
        ∃ P : PNP.MonotoneAlgebraicCore.PolyFamily,
          P.IsMonotone ∧ PNP.MonotoneAlgebraicCore.InMVNP P ∧
          ¬ PNP.MonotoneAlgebraicCore.InMVP P) ∧
      ((∀ P : PNP.MonotoneAlgebraicCore.PolyFamily,
          PNP.MonotoneAlgebraicCore.InMVP P → PNP.MonotoneAlgebraicCore.InVP P) ∧
        ∃ P : PNP.MonotoneAlgebraicCore.PolyFamily,
          P.IsMonotone ∧ PNP.MonotoneAlgebraicCore.InVP P ∧
          ¬ PNP.MonotoneAlgebraicCore.InMVP P)) ∧
    -- Pillar IV: Algebraic Natural Proofs Barrier & Win–Win Dichotomy
    ((∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d
          (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat)
          (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ n hn
    exact ⟨fun Φ hΦ => raz_perm_multilinear_formula_n_pow_log_n hn Φ hΦ,
      fun Φ hΦ => raz_det_multilinear_formula_n_pow_log_n hn Φ hΦ⟩
  · intro F _
    exact ⟨fun _ => inMultilinearFormulaPoly_subset_inMultilinearCircuitPoly,
      fun _ => inMultilinearCircuitPoly_subset_inVP,
      ⟨razWitnessFamily_inMultilinearCircuitPoly F,
        razWitnessFamily_not_inMultilinearFormulaPoly F⟩,
      ⟨detFamily_inVP F, detFamily_not_inMultilinearFormulaPoly F⟩,
      perm_in_vnp_not_in_multilinear_formula_poly F⟩
  · exact ⟨PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_mvnp,
      PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_vp⟩
  · have hbar := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
    exact ⟨hbar.2.2.2.2.1, hbar.2.2.2.2.2.1⟩

end PNP.MultilinearCircuitVsFormulaAtlas
