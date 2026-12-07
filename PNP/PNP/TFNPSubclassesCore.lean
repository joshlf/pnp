import PNP.KPTStudentTeacherAndT12PLS

/-!
# Syntactic `TFNP` Subclass Lattice (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`)

This module is Part 1 of the Papadimitriou (1994) and Buss–Johnson (2012) syntactic `TFNP`
subclass lattice and bounded-arithmetic witnessing suite
(`PNP.TFNPSubclassesCore` → `PNP.TFNPBoundedArithLattice`).

## Contents

1. **Section 1 — Pure `PV₁` Domain Terms, `BinaryMachine` Bridge, & Choice-Free Combinatorics:**
   - Constructs `twoPowTerm` (`2 ^ |a|`), `twoPow2Term` (`2 ^ (2 * |a|)`), and `ones2LenTerm`
     (`2 ^ (2 * |a|) - 1`), and lifts every pure `PV1Term` to a clocked polynomial-time
     `BinaryMachine` transducer (`pv1Term_to_bmPolyTimeFn`).
   - Proves choice-free finite-list combinatorial foundations (`nodup_length_le_of_subset`,
     `list_filter_bijection_length`, `list_filter_partition_length`,
     `exists_collision_of_range_lt`) over `List Nat` without `Classical.choice`.
2. **Section 2 — Uniform `PV₁` Total `NP` Search Problems, Many-One (`≤_m`), & Turing (`≤_T`) Reductions:**
   - Defines `PV1SearchProblem ctx`, `ManyOneReduces P Q` (`≤_m`, compiling to `BMPolyTimeFn`),
     Cobham oracle programs `SearchOraclePV1`, `TuringReduces P Q` (`≤_T`, reflexive & transitive,
     with polynomial query bounds), and relational adaptive `k`-round `OracleQueryTree` /
     `BoundedTuringReduces P Q` (Buss–Johnson 2012).
3. **Section 3 — All Six Canonical Syntactic `TFNP` Complete Problems & Choice-Free Totality:**
   - **`PLS`** (`PV1PLSInstance`, bridged directly from `PNP.T12PLSCore`),
   - **`PPAD`** (`PV1EndOfLineInstance`, `endOfLine_total`),
   - **`PPA`** (`PV1LonelyInstance`, `lonely_total`),
   - **`PPP`** (`PV1PigeonInstance`, `pigeon_total`),
   - **`PWPP`** (`PV1WeakPigeonInstance`, `weakPigeon_total`, plus `PV1RWPHPInstance` bridging
     to `PV1BoundedArithmetic` retraction weak pigeonhole),
   - **`CLS` / `EOPL`** (`PV1CLSInstance`, `eopl_total`).
4. **Section 4 — Complete Syntactic Inclusion Lattice & Unified `TFNPPrinciple` Dispatch:**
   - Constructive `PV₁` many-one reductions `pwpp_reduces_to_ppp`, `ppad_reduces_to_ppa`,
     `ppad_reduces_to_ppp`, `eopl_reduces_to_ppad`, `eopl_reduces_to_pls`, and
     `rwphp_reduces_to_pwpp`.
   - Unified `TFNPPrinciple` / `AxInstance` packaging with substitution, arity-`1` parameter
     packing, and tagged disjoint union (`AxInstance.disjointUnion`) supporting the bounded-arithmetic
     witnessing theorems in `PNP.TFNPBoundedArithLattice`.

## Scope Note

All search problems, totality proofs, and reductions are formalized constructively over pure
Cobham `PV₁` syntax (`[propext, Quot.sound]`, zero `Classical.choice`). No unrelativized
complexity separation (`FP ≠ PLS`, `PPAD ≠ PPA`, `P ≠ NP`) is claimed.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TFNPBoundedArithLattice

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Pure `PV₁` Domain Terms, `BinaryMachine` Bridge, & Choice-Free Combinatorics -/

/-- Pure `PV₁` term `2 ^ |a|` built from `shlPV1(a, 1)`. -/
def twoPowTerm {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b ctx :=
  .app shlPV1 (vec2 a oneTerm)

/-- Pure `PV₁` term `2 ^ (2 * |a|)` built from `shlPV1(a, 2 ^ |a|)`. -/
def twoPow2Term {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b ctx :=
  .app shlPV1 (vec2 a (twoPowTerm a))

/-- Pure `PV₁` term `2 ^ (2 * |a|) - 1` encoding the `[0, 2^(2|a|))` domain upper bound. -/
def ones2LenTerm {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b ctx :=
  predTerm (twoPow2Term a)

/-- Evaluation of `twoPowTerm`: `evalTerm α ρ (twoPowTerm a) = 2 ^ bitLen (evalTerm α ρ a)`. -/
@[simp] theorem evalTerm_twoPowTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term b ctx) :
    evalTerm α ρ (twoPowTerm a) = 2 ^ bitLen (evalTerm α ρ a) := by
  simp only [twoPowTerm, evalTerm, evalPV1_shlPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero, evalTerm_oneTerm, Nat.one_mul]

/-- Evaluation of `twoPow2Term`: `evalTerm α ρ (twoPow2Term a) = 2 ^ (2 * bitLen (evalTerm α ρ a))`. -/
@[simp] theorem evalTerm_twoPow2Term (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term b ctx) :
    evalTerm α ρ (twoPow2Term a) = 2 ^ (2 * bitLen (evalTerm α ρ a)) := by
  simp only [twoPow2Term, evalTerm, evalPV1_shlPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero, evalTerm_twoPowTerm, ← Nat.pow_add, Nat.two_mul]

/-- Evaluation of `ones2LenTerm`: `2 ^ (2 * |a|) - 1`. -/
@[simp] theorem evalTerm_ones2LenTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term b ctx) :
    evalTerm α ρ (ones2LenTerm a) = 2 ^ (2 * bitLen (evalTerm α ρ a)) - 1 := by
  simp only [ones2LenTerm, evalTerm_predTerm, evalTerm_twoPow2Term]

/-- Every pure `PV₁` term `t : PV1Term false k` compiles to a clocked polynomial-time
`BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem pv1Term_to_bmPolyTimeFn {k : Nat} (t : PV1Term false k) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) t)) := by
  have hfun : (fun w => natToBits (evalTermPure (decodeNatVec w) t)) =
      (fun w => natToBits (evalPV1Pure t.toFunc (decodeNatVec w))) := by
    funext w; rw [evalTermPure, ← evalPV1_termToFunc defaultOracleFamily]; rfl
  rw [hfun]; exact pv1_to_bmPolyTimeFn t.toFunc

/-- Pure-evaluation form of `evalTerm_zeroTerm`. -/
@[simp] theorem evalTermPure_zeroTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ zeroTerm = 0 := rfl

/-- Pure-evaluation form of `evalTerm_oneTerm`. -/
@[simp] theorem evalTermPure_oneTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ oneTerm = 1 := rfl

/-- Pure-evaluation form of `evalTerm_var`. -/
@[simp] theorem evalTermPure_var {ctx : Nat} (ρ : Fin ctx → Nat) (i : Fin ctx) :
    evalTermPure ρ (PV1Term.var i) = ρ i := rfl

/-- Pure-evaluation form of `evalPV1_termToFunc`. -/
@[simp] theorem evalPV1Pure_toFunc {ctx : Nat} (t : PV1Term false ctx) (ρ : Fin ctx → Nat) :
    evalPV1Pure t.toFunc ρ = evalTermPure ρ t :=
  evalPV1_termToFunc defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_minTerm`. -/
@[simp] theorem evalTermPure_minTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (minTerm t₁ t₂) = Nat.min (evalTermPure ρ t₁) (evalTermPure ρ t₂) :=
  PV1BoundedArithmetic.evalTerm_minTerm defaultOracleFamily ρ t₁ t₂

/-- Pure-evaluation form of `evalTerm_s0Term`. -/
@[simp] theorem evalTermPure_s0Term {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (s0Term t) = 2 * evalTermPure ρ t :=
  evalTerm_s0Term defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_s1Term`. -/
@[simp] theorem evalTermPure_s1Term {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (s1Term t) = 2 * evalTermPure ρ t + 1 :=
  evalTerm_s1Term defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_halfTerm`. -/
@[simp] theorem evalTermPure_halfTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (halfTerm t) = evalTermPure ρ t / 2 :=
  evalTerm_halfTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_succTerm`. -/
@[simp] theorem evalTermPure_succTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  evalTerm_succTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_predTerm`. -/
@[simp] theorem evalTermPure_predTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (predTerm t) = evalTermPure ρ t - 1 :=
  evalTerm_predTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_pairTerm`. -/
@[simp] theorem evalTermPure_pairTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (pairTerm t₁ t₂) = pairNat (evalTermPure ρ t₁) (evalTermPure ρ t₂) :=
  evalTerm_pairTerm defaultOracleFamily ρ t₁ t₂

/-- Pure-evaluation form of `evalTerm_fstTerm`. -/
@[simp] theorem evalTermPure_fstTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (fstTerm t) = fstNat (evalTermPure ρ t) :=
  evalTerm_fstTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_sndTerm`. -/
@[simp] theorem evalTermPure_sndTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (sndTerm t) = sndNat (evalTermPure ρ t) :=
  evalTerm_sndTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_onesLenTerm`. -/
@[simp] theorem evalTermPure_onesLenTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (onesLenTerm t) = onesWord (bitLen (evalTermPure ρ t)) :=
  evalTerm_onesLenTerm defaultOracleFamily ρ t

/-- Pure-evaluation form of `evalTerm_ones2LenTerm`. -/
@[simp] theorem evalTermPure_ones2LenTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (ones2LenTerm t) = 2 ^ (2 * bitLen (evalTermPure ρ t)) - 1 :=
  evalTerm_ones2LenTerm defaultOracleFamily ρ t

/-- Evaluation of substituting a single term `u` into slot `0` in-place on `PV1Term`. -/
theorem evalTermPure_substZeroInPlace {ctx : Nat} (ρ : Fin ctx → Nat) (v : Nat)
    (u t : PV1Term false (ctx + 1)) :
    evalTermPure (consEnv v ρ) (t.subst (substZeroInPlace u)) =
      evalTermPure (consEnv (evalTermPure (consEnv v ρ) u) ρ) t := by
  rw [evalTermPure_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Evaluation of substituting a single term `u` into slot `0` in-place on `PV1SharpFormula`. -/
theorem evalSharp_substZeroInPlace {ctx : Nat} (ρ : Fin ctx → Nat) (v : Nat)
    (u : PV1Term false (ctx + 1)) (φ : PV1SharpFormula (ctx + 1)) :
    evalSharp (consEnv v ρ) (φ.subst (substZeroInPlace u)) =
      evalSharp (consEnv (evalTermPure (consEnv v ρ) u) ρ) φ := by
  rw [evalSharp_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Evaluation of substituting a closed parameter-context term `u` for variable `0` in `PV1SharpFormula`. -/
theorem evalSharp_substOne {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx)
    (φ : PV1SharpFormula (ctx + 1)) :
    evalSharp ρ (φ.subst (substOne u)) = evalSharp (consEnv (evalTermPure ρ u) ρ) φ := by
  rw [evalSharp_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-! ### Choice-Free Finite Combinatorics on `List Nat` -/

/-- Removing an element `a` from a list `L` decreases its length by `1` when `a ∈ L`. -/
private theorem length_erase_of_mem {a : Nat} : ∀ {L : List Nat}, a ∈ L →
    (L.erase a).length + 1 = L.length
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.erase]
      by_cases hxa : x == a
      · simp only [hxa, ↓reduceIte, List.length_cons]
      · simp only [hxa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hne : x ≠ a := fun heq => hxa (by subst heq; exact beq_self_eq_true x)
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hne
        · have ih := length_erase_of_mem hxs; omega

/-- Any element `b ≠ a` in `L` remains in `L.erase a`. -/
private theorem mem_erase_of_ne {a b : Nat} (hne : b ≠ a) : ∀ {L : List Nat}, b ∈ L → b ∈ L.erase a
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.erase]
      by_cases hxa : x == a
      · simp only [hxa, ↓reduceIte]
        have hx : x = a := eq_of_beq hxa
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd hx hne
        · exact hxs
      · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (mem_erase_of_ne hne hxs)

/-- **Choice-Free Finite Pigeonhole Inequality (`nodup_length_le_of_subset`):**
If `L₁` has no duplicates and every element of `L₁` appears in `L₂`, then `L₁.length ≤ L₂.length`. -/
theorem nodup_length_le_of_subset : ∀ {L₁ L₂ : List Nat},
    L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, L₂, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have ha : a ∈ L₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ xs, x ∈ L₂.erase a := fun x hx =>
        mem_erase_of_ne (by intro heq; subst heq; exact hnd.1 hx)
          (hsub x (List.mem_cons_of_mem a hx))
      have hih := nodup_length_le_of_subset hnd.2 hsub'
      have her := length_erase_of_mem ha
      simp only [List.length_cons]
      omega

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem nodup_map_of_inj {f : Nat → Nat} : ∀ {L : List Nat},
    L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj hnd.2 (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      have hax : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hfx
      exact hnd.1 (hax ▸ hx)

/-- Filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter_nat {P : Nat → Bool} : ∀ {L : List Nat}, L.Nodup → (L.filter P).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases hP : P a with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using nodup_filter_nat hnd.2
      | true =>
          simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_nat hnd.2⟩

/-- **Choice-Free Finite Bijection Cardinality Principle (`list_filter_bijection_length`):**
If `L` is `Nodup` and `(f, g)` forms a bijection between `L.filter P` and `L.filter Q`, then
`(L.filter P).length = (L.filter Q).length`. -/
theorem list_filter_bijection_length {L : List Nat} (hnd : L.Nodup)
    (P Q : Nat → Bool) (f g : Nat → Nat)
    (hfg : ∀ x ∈ L, P x = true → f x ∈ L ∧ Q (f x) = true ∧ g (f x) = x)
    (hgf : ∀ y ∈ L, Q y = true → g y ∈ L ∧ P (g y) = true ∧ f (g y) = y) :
    (L.filter P).length = (L.filter Q).length := by
  have hle1 : (L.filter P).length ≤ (L.filter Q).length := by
    have hmap_nd : ((L.filter P).map f).Nodup :=
      nodup_map_of_inj (nodup_filter_nat hnd) fun x hx y hy hxy => by
        have hx' := List.mem_filter.mp hx
        have hy' := List.mem_filter.mp hy
        have hgx := (hfg x hx'.1 hx'.2).2.2
        have hgy := (hfg y hy'.1 hy'.2).2.2
        rw [← hgx, ← hgy, hxy]
    have hsub : ∀ z ∈ (L.filter P).map f, z ∈ L.filter Q := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx' := List.mem_filter.mp hx
      have h := hfg x hx'.1 hx'.2
      exact List.mem_filter.mpr ⟨h.1, h.2.1⟩
    simpa only [List.length_map] using nodup_length_le_of_subset hmap_nd hsub
  have hle2 : (L.filter Q).length ≤ (L.filter P).length := by
    have hmap_nd : ((L.filter Q).map g).Nodup :=
      nodup_map_of_inj (nodup_filter_nat hnd) fun x hx y hy hxy => by
        have hx' := List.mem_filter.mp hx
        have hy' := List.mem_filter.mp hy
        have hfx := (hgf x hx'.1 hx'.2).2.2
        have hfy := (hgf y hy'.1 hy'.2).2.2
        rw [← hfx, ← hfy, hxy]
    have hsub : ∀ z ∈ (L.filter Q).map g, z ∈ L.filter P := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      have hy' := List.mem_filter.mp hy
      have h := hgf y hy'.1 hy'.2
      exact List.mem_filter.mpr ⟨h.1, h.2.1⟩
    simpa only [List.length_map] using nodup_length_le_of_subset hmap_nd hsub
  omega

/-- Partition identity: `(L.filter P).length + (L.filter (!P ·)).length = L.length`. -/
theorem list_filter_partition_length (P : Nat → Bool) : ∀ L : List Nat,
    (L.filter P).length + (L.filter (fun x => !P x)).length = L.length
  | [] => rfl
  | a :: xs => by
      have ih := list_filter_partition_length P xs
      simp only [List.filter_cons, List.length_cons]
      cases P a <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

/-- Disjoint union length for two mutually exclusive Boolean filters. -/
theorem list_filter_disjoint_add (P Q : Nat → Bool)
    (hdisj : ∀ x, P x = true → Q x = false) : ∀ L : List Nat,
    (L.filter (fun x => P x || Q x)).length = (L.filter P).length + (L.filter Q).length
  | [] => rfl
  | a :: xs => by
      have ih := list_filter_disjoint_add P Q hdisj xs
      simp only [List.filter_cons]
      cases hP : P a with
      | true =>
          have hQ : Q a = false := hdisj a hP
          simp only [hQ, Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      | false =>
          cases hQ : Q a <;>
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- If a filtered list has positive length, constructively extract an element satisfying `P`. -/
theorem exists_mem_of_filter_length_pos {L : List Nat} {P : Nat → Bool}
    (h : 0 < (L.filter P).length) : ∃ x ∈ L, P x = true := by
  cases hf : L.filter P with
  | nil => rw [hf] at h; cases h
  | cons x xs =>
      have hmem : x ∈ L.filter P := by rw [hf]; exact List.mem_cons_self
      exact ⟨x, (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2⟩

/-- Pointwise equal predicates produce identical filtered lists. -/
theorem list_filter_congr_mem {P Q : Nat → Bool} : ∀ {L : List Nat},
    (∀ x ∈ L, P x = Q x) → L.filter P = L.filter Q
  | [], _ => rfl
  | a :: xs, h => by
      simp only [List.filter_cons, h a List.mem_cons_self]
      have ih := list_filter_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))
      cases Q a <;> simp [ih]

/-- `List.range (n + 1)` splits at `0` into `0 :: (List.range n).map (· + 1)`. -/
theorem list_range_succ_eq (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      calc List.range (k + 1 + 1)
          = List.range (k + 1) ++ [k + 1] := List.range_succ
        _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
        _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := List.cons_append
        _ = 0 :: (List.range (k + 1)).map (· + 1) := by
            rw [List.range_succ, List.map_append, List.map_singleton]

/-- Every element in `(List.range n).map (· + 1)` is nonzero and `≤ n`. -/
theorem mem_range_map_succ {n x : Nat} (h : x ∈ (List.range n).map (· + 1)) :
    x ≠ 0 ∧ x ≤ n := by
  rcases List.mem_map.mp h with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk; omega

/-- Constructive collision search: if `f` is not injective on a `Nodup` list `L` (witnessed by
`¬ (L.map f).Nodup`), constructively extract `u ∈ L`, `v ∈ L` with `u ≠ v ∧ f u = f v`. -/
private theorem exists_collision_of_not_nodup_map {f : Nat → Nat} : ∀ {L : List Nat},
    L.Nodup → ¬ (L.map f).Nodup → ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ f u = f v
  | [], _, h => False.elim (h List.nodup_nil)
  | a :: xs, hnd, h => by
      rw [List.nodup_cons] at hnd
      cases hfind : xs.find? (fun y => f y == f a) with
      | some b =>
          have hb : b ∈ xs := List.mem_of_find?_eq_some hfind
          have hfb : f b = f a := eq_of_beq (by simpa using List.find?_some hfind)
          have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
          exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem a hb, hne, hfb.symm⟩
      | none =>
          have hnot : f a ∉ xs.map f := by
            intro hm
            rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
            have hnone := List.find?_eq_none.mp hfind b hb
            exact hnone (by rw [hfb]; exact beq_self_eq_true _)
          have hxs : ¬ (xs.map f).Nodup := fun hndxs =>
            h (by simp only [List.map_cons, List.nodup_cons]; exact ⟨hnot, hndxs⟩)
          obtain ⟨u, hu, v, hv, hne, hfeq⟩ := exists_collision_of_not_nodup_map hnd.2 hxs
          exact ⟨u, List.mem_cons_of_mem a hu, v, List.mem_cons_of_mem a hv, hne, hfeq⟩

/-- **Choice-Free Finite Pigeonhole Collision (`exists_collision_of_range_lt`):**
If `f` maps `[0, n)` into `[0, m)` with `m < n`, constructively produces `u < n`, `v < n` with
`u ≠ v ∧ f u = f v`. -/
theorem exists_collision_of_range_lt {f : Nat → Nat} {n m : Nat}
    (hlt : m < n) (hrange : ∀ u < n, f u < m) :
    ∃ u < n, ∃ v < n, u ≠ v ∧ f u = f v := by
  have hnot : ¬ ((List.range n).map f).Nodup := by
    intro hnd
    have hsub : ∀ z ∈ (List.range n).map f, z ∈ List.range m := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
      exact List.mem_range.mpr (hrange u (List.mem_range.mp hu))
    have hle := nodup_length_le_of_subset hnd hsub
    simp only [List.length_map, List.length_range] at hle
    omega
  obtain ⟨u, hu, v, hv, hne, heq⟩ :=
    exists_collision_of_not_nodup_map (List.nodup_range (n := n)) hnot
  exact ⟨u, List.mem_range.mp hu, v, List.mem_range.mp hv, hne, heq⟩

/-! ## Section 2: Uniform `PV₁` Total `NP` Search Problems, Many-One (`≤_m`), & Turing (`≤_T`) Reductions -/

/-- Uniform `PV₁`-encoded total `NP` search problem (`TFNP`) in parameter context `ctx`:
- `ver : PV1Func false (ctx + 1)` checks candidate witness `y` (slot `0`) against input `ρ`,
- `witBound : PV1Term false ctx` bounds valid witnesses polynomially in input bit-length,
- `total` asserts that every input `ρ` admits a valid witness `y ≤ witBound(ρ)`. -/
structure PV1SearchProblem (ctx : Nat) where
  -- Pure Cobham `PV₁` witness verifier returning `1` iff `(y, ρ)` is a valid witness pair.
  ver : PV1Func false (ctx + 1)
  -- Pure `PV₁` polynomial witness upper bound in parameter context `ctx`.
  witBound : PV1Term false ctx
  -- Semantic totality: every input admits a bounded witness accepted by `ver`.
  total : ∀ ρ : Fin ctx → Nat,
    ∃ y ≤ evalTermPure ρ witBound, evalPV1Pure ver (consEnv y ρ) = 1

/-- Solution predicate for a `PV1SearchProblem`: `y ≤ witBound(ρ)` and `ver(y, ρ) = 1`. -/
def PV1SearchProblem.IsSolution {ctx : Nat} (P : PV1SearchProblem ctx) (ρ : Fin ctx → Nat)
    (y : Nat) : Prop :=
  y ≤ evalTermPure ρ P.witBound ∧ evalPV1Pure P.ver (consEnv y ρ) = 1

/-- Sharply bounded solution-checker formula `ver(y, ρ) = 1` in context `ctx + 1`. -/
def PV1SearchProblem.verForm {ctx : Nat} (P : PV1SearchProblem ctx) : PV1SharpFormula (ctx + 1) :=
  .eq (.app P.ver PV1Term.var) oneTerm

/-- Canonical `Σᵇ₁` totality sentence `∃ y ≤ P.witBound, P.ver(y, ρ) = 1`. -/
def PV1SearchProblem.toSigma1b {ctx : Nat} (P : PV1SearchProblem ctx) : Sigma1bFormula ctx :=
  .bEx P.witBound (.sharp P.verForm)

/-- `P.toSigma1b` holds semantically iff `∃ y, P.IsSolution ρ y`. -/
theorem PV1SearchProblem.eval_toSigma1b_iff {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) :
    evalSigma1b ρ P.toSigma1b ↔ ∃ y : Nat, P.IsSolution ρ y := by
  simp only [PV1SearchProblem.toSigma1b, PV1SearchProblem.verForm, PV1SearchProblem.IsSolution,
    evalSigma1b, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm, evalPV1Pure]
  constructor
  · rintro ⟨y, hy, hv⟩
    exact ⟨y, hy, of_decide_eq_true hv⟩
  · rintro ⟨y, hy, hv⟩
    exact ⟨y, hy, decide_eq_true hv⟩

/-- Both verifier and witness bound of every `PV1SearchProblem` compile to clocked `BinaryMachine`
polynomial-time transducers (`BMPolyTimeFn`). -/
theorem PV1SearchProblem.compiles_to_bm {ctx : Nat} (P : PV1SearchProblem ctx) :
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure P.ver (decodeNatVec w))) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.witBound)) :=
  ⟨pv1_to_bmPolyTimeFn P.ver, pv1Term_to_bmPolyTimeFn P.witBound⟩

/-- **Polynomial-Time Many-One Reduction (`ManyOneReduces P Q`, `P ≤_m Q`):**
Consists of pure Cobham `PV₁` functions `instMap` (mapping inputs of `P` to inputs of `Q`) and
`witMap` (mapping any valid witness of `Q` at `instMap(ρ)` plus `ρ` back to a valid witness of `P`). -/
structure ManyOneReduces {ctxP ctxQ : Nat} (P : PV1SearchProblem ctxP) (Q : PV1SearchProblem ctxQ) where
  -- Pure `PV₁` instance-mapping functions `f_i : PV1Func false ctxP`.
  instMap : Fin ctxQ → PV1Func false ctxP
  -- Pure `PV₁` witness-recovery function `g : PV1Func false (ctxP + 1)` (`slot 0 = z`, tail `= ρ`).
  witMap : PV1Func false (ctxP + 1)
  -- Soundness: every valid `Q`-witness at `instMap(ρ)` maps to a valid `P`-witness at `ρ`.
  sound : ∀ (ρ : Fin ctxP → Nat) (z : Nat),
    Q.IsSolution (fun i => evalPV1Pure (instMap i) ρ) z →
    P.IsSolution ρ (evalPV1Pure witMap (consEnv z ρ))

/-- Reflexivity of polynomial-time many-one reductions (`P ≤_m P`). -/
def ManyOneReduces.refl {ctx : Nat} (P : PV1SearchProblem ctx) : ManyOneReduces P P where
  instMap i := .proj i
  witMap := .proj 0
  sound _ _ hz := hz

/-- Transitivity of polynomial-time many-one reductions (`P ≤_m Q → Q ≤_m R → P ≤_m R`). -/
def ManyOneReduces.trans {ctxP ctxQ ctxR : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ} {R : PV1SearchProblem ctxR}
    (r₁ : ManyOneReduces P Q) (r₂ : ManyOneReduces Q R) : ManyOneReduces P R where
  instMap i := .comp (r₂.instMap i) r₁.instMap
  witMap :=
    let liftedInst : Fin ctxQ → PV1Func false (ctxP + 1) :=
      fun j => .comp (r₁.instMap j) (fun k => .proj k.succ)
    let midWit : PV1Func false (ctxP + 1) :=
      .comp r₂.witMap (Fin.cases (.proj 0) liftedInst)
    .comp r₁.witMap (Fin.cases midWit (fun k => .proj k.succ))
  sound ρ z hz := by
    have hR : R.IsSolution
        (fun i => evalPV1Pure (r₂.instMap i) (fun j => evalPV1Pure (r₁.instMap j) ρ)) z := by
      simpa only [evalPV1Pure, evalPV1] using hz
    have hQ := r₂.sound (fun j => evalPV1Pure (r₁.instMap j) ρ) z hR
    have hmid : evalPV1Pure
        (.comp r₂.witMap (Fin.cases (.proj 0) (fun j => .comp (r₁.instMap j) (fun k => .proj k.succ))))
        (consEnv z ρ) =
        evalPV1Pure r₂.witMap (consEnv z (fun j => evalPV1Pure (r₁.instMap j) ρ)) := by
      simp only [evalPV1Pure, evalPV1]
      congr 1; funext i; cases i using Fin.cases <;> rfl
    have hfinal : evalPV1Pure
        (.comp r₁.witMap (Fin.cases
          (.comp r₂.witMap (Fin.cases (.proj 0) (fun j => .comp (r₁.instMap j) (fun k => .proj k.succ))))
          (fun k => .proj k.succ))) (consEnv z ρ) =
        evalPV1Pure r₁.witMap
          (consEnv (evalPV1Pure r₂.witMap (consEnv z (fun j => evalPV1Pure (r₁.instMap j) ρ))) ρ) := by
      simp only [evalPV1Pure, evalPV1]
      congr 1; funext i; cases i using Fin.cases with
      | zero => exact hmid
      | succ k => rfl
    rw [hfinal]
    exact r₁.sound ρ _ hQ

/-- Every component (`instMap`, `witMap`) of a `ManyOneReduces` compiles to a clocked polynomial-time
`BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem ManyOneReduces.compiles_to_bm {ctxP ctxQ : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ} (r : ManyOneReduces P Q) :
    (∀ i : Fin ctxQ, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (r.instMap i) (decodeNatVec w)))) ∧
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure r.witMap (decodeNatVec w))) :=
  ⟨fun i => pv1_to_bmPolyTimeFn (r.instMap i), pv1_to_bmPolyTimeFn r.witMap⟩

/-- Cobham `PV₁` oracle function algebra `SearchOraclePV1 qArity k`: extends pure `PV₁` with
adaptive oracle queries `query : SearchOraclePV1 qArity qArity`, formalizing polynomial-time
oracle Turing reductions (`FP^Q`, Buss–Johnson 2012 `≤_T`). -/
inductive SearchOraclePV1 (qArity : Nat) : Nat → Type
  | zero (k : Nat) : SearchOraclePV1 qArity k
  | proj {k : Nat} (i : Fin k) : SearchOraclePV1 qArity k
  | s0 : SearchOraclePV1 qArity 1
  | s1 : SearchOraclePV1 qArity 1
  | half : SearchOraclePV1 qArity 1
  | smash : SearchOraclePV1 qArity 2
  | cond : SearchOraclePV1 qArity 3
  | eqB : SearchOraclePV1 qArity 2
  | leB : SearchOraclePV1 qArity 2
  | query : SearchOraclePV1 qArity qArity
  | comp {m k : Nat} (g : SearchOraclePV1 qArity m)
      (hs : Fin m → SearchOraclePV1 qArity k) : SearchOraclePV1 qArity k
  | lrn {k : Nat} (base : SearchOraclePV1 qArity k)
      (step0 step1 : SearchOraclePV1 qArity (k + 2))
      (bound : SearchOraclePV1 qArity (k + 1)) : SearchOraclePV1 qArity (k + 1)

/-- Evaluate a `SearchOraclePV1` program against a total search-problem oracle `O`. -/
def evalSearchOracle {qArity : Nat} (O : (Fin qArity → Nat) → Nat) :
    {k : Nat} → SearchOraclePV1 qArity k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .proj i, xs => xs i
  | _, .s0, xs => 2 * xs 0
  | _, .s1, xs => 2 * xs 0 + 1
  | _, .half, xs => xs 0 / 2
  | _, .smash, xs => smash (xs 0) (xs 1)
  | _, .cond, xs => if xs 0 = 0 then xs 2 else xs 1
  | _, .eqB, xs => if xs 0 = xs 1 then 1 else 0
  | _, .leB, xs => if xs 0 ≤ xs 1 then 1 else 0
  | _, .query, xs => O xs
  | _, .comp g hs, xs => evalSearchOracle O g (fun j => evalSearchOracle O (hs j) xs)
  | _, .lrn base step0 step1 bound, xs =>
      evalLRN
        (evalSearchOracle O base (tailEnv xs))
        (fun cur prev => evalSearchOracle O step0 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalSearchOracle O step1 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalSearchOracle O bound (consEnv cur (tailEnv xs)))
        (xs 0)

/-- Lift any pure `PV1Func false k` into `SearchOraclePV1 qArity k` (making zero oracle queries). -/
def SearchOraclePV1.ofPV1 {qArity : Nat} : {k : Nat} → PV1Func false k → SearchOraclePV1 qArity k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp (.ofPV1 g) (fun j => .ofPV1 (hs j))
  | _, .lrn b st0 st1 bd => .lrn (.ofPV1 b) (.ofPV1 st0) (.ofPV1 st1) (.ofPV1 bd)
  | _, .oracleF hb => nomatch hb
  | _, .oracleG hb => nomatch hb

/-- Lifted pure `PV₁` functions evaluate identically under every oracle `O`. -/
theorem evalSearchOracle_ofPV1 {qArity : Nat} (O : (Fin qArity → Nat) → Nat) :
    ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      evalSearchOracle O (SearchOraclePV1.ofPV1 f) xs = evalPV1Pure f xs
  | _, .zero _, _ => rfl
  | _, .proj _, _ => rfl
  | _, .s0, _ => rfl
  | _, .s1, _ => rfl
  | _, .half, _ => rfl
  | _, .smash, _ => rfl
  | _, .cond, _ => rfl
  | _, .eqB, _ => rfl
  | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [SearchOraclePV1.ofPV1, evalSearchOracle, evalPV1Pure, evalPV1]
      have harg : (fun j => evalSearchOracle O (SearchOraclePV1.ofPV1 (hs j)) xs) =
          (fun j => evalPV1 defaultOracleFamily (hs j) xs) :=
        funext fun j => evalSearchOracle_ofPV1 O (hs j) xs
      rw [harg, evalSearchOracle_ofPV1 O g]
      rfl
  | _, .lrn b st0 st1 bd, xs => by
      simp only [SearchOraclePV1.ofPV1, evalSearchOracle, evalPV1Pure, evalPV1]
      have hb := evalSearchOracle_ofPV1 O b (tailEnv xs)
      have hs0 : (fun cur prev => evalSearchOracle O (SearchOraclePV1.ofPV1 st0)
          (consEnv cur (consEnv prev (tailEnv xs)))) =
          (fun cur prev => evalPV1 defaultOracleFamily st0
            (consEnv cur (consEnv prev (tailEnv xs)))) := by
        funext cur prev; exact evalSearchOracle_ofPV1 O st0 _
      have hs1 : (fun cur prev => evalSearchOracle O (SearchOraclePV1.ofPV1 st1)
          (consEnv cur (consEnv prev (tailEnv xs)))) =
          (fun cur prev => evalPV1 defaultOracleFamily st1
            (consEnv cur (consEnv prev (tailEnv xs)))) := by
        funext cur prev; exact evalSearchOracle_ofPV1 O st1 _
      have hbd : (fun cur => evalSearchOracle O (SearchOraclePV1.ofPV1 bd)
          (consEnv cur (tailEnv xs))) =
          (fun cur => evalPV1 defaultOracleFamily bd (consEnv cur (tailEnv xs))) := by
        funext cur; exact evalSearchOracle_ofPV1 O bd _
      rw [hb, hs0, hs1, hbd]; rfl
  | _, .oracleF hb, _ => nomatch hb
  | _, .oracleG hb, _ => nomatch hb

/-- Syntactic oracle inlining: replaces every `.query` call in `M₁` with oracle program `M₂`,
implementing composition of polynomial-time oracle Turing reductions. -/
def SearchOraclePV1.inline {qArity rArity : Nat} :
    {k : Nat} → SearchOraclePV1 qArity k → SearchOraclePV1 rArity qArity → SearchOraclePV1 rArity k
  | _, .zero k, _ => .zero k
  | _, .proj i, _ => .proj i
  | _, .s0, _ => .s0
  | _, .s1, _ => .s1
  | _, .half, _ => .half
  | _, .smash, _ => .smash
  | _, .cond, _ => .cond
  | _, .eqB, _ => .eqB
  | _, .leB, _ => .leB
  | _, .query, M₂ => M₂
  | _, .comp g hs, M₂ => .comp (g.inline M₂) (fun j => (hs j).inline M₂)
  | _, .lrn b st0 st1 bd, M₂ => .lrn (b.inline M₂) (st0.inline M₂) (st1.inline M₂) (bd.inline M₂)

/-- Semantic soundness of oracle inlining: `inline M₁ M₂` under `O` equals `M₁` under `eval O M₂`. -/
theorem evalSearchOracle_inline {qArity rArity : Nat}
    (O : (Fin rArity → Nat) → Nat) (M₂ : SearchOraclePV1 rArity qArity) :
    ∀ {k : Nat} (M₁ : SearchOraclePV1 qArity k) (xs : Fin k → Nat),
      evalSearchOracle O (M₁.inline M₂) xs =
        evalSearchOracle (fun q => evalSearchOracle O M₂ q) M₁ xs
  | _, .zero _, _ => rfl
  | _, .proj _, _ => rfl
  | _, .s0, _ => rfl
  | _, .s1, _ => rfl
  | _, .half, _ => rfl
  | _, .smash, _ => rfl
  | _, .cond, _ => rfl
  | _, .eqB, _ => rfl
  | _, .leB, _ => rfl
  | _, .query, _ => rfl
  | _, .comp g hs, xs => by
      simp only [SearchOraclePV1.inline, evalSearchOracle]
      have harg : (fun j => evalSearchOracle O ((hs j).inline M₂) xs) =
          (fun j => evalSearchOracle (fun q => evalSearchOracle O M₂ q) (hs j) xs) :=
        funext fun j => evalSearchOracle_inline O M₂ (hs j) xs
      rw [harg, evalSearchOracle_inline O M₂ g]
  | _, .lrn b st0 st1 bd, xs => by
      simp only [SearchOraclePV1.inline, evalSearchOracle]
      have hb := evalSearchOracle_inline O M₂ b (tailEnv xs)
      have hs0 : (fun cur prev => evalSearchOracle O (st0.inline M₂)
          (consEnv cur (consEnv prev (tailEnv xs)))) =
          (fun cur prev => evalSearchOracle (fun q => evalSearchOracle O M₂ q) st0
            (consEnv cur (consEnv prev (tailEnv xs)))) := by
        funext cur prev; exact evalSearchOracle_inline O M₂ st0 _
      have hs1 : (fun cur prev => evalSearchOracle O (st1.inline M₂)
          (consEnv cur (consEnv prev (tailEnv xs)))) =
          (fun cur prev => evalSearchOracle (fun q => evalSearchOracle O M₂ q) st1
            (consEnv cur (consEnv prev (tailEnv xs)))) := by
        funext cur prev; exact evalSearchOracle_inline O M₂ st1 _
      have hbd : (fun cur => evalSearchOracle O (bd.inline M₂)
          (consEnv cur (tailEnv xs))) =
          (fun cur => evalSearchOracle (fun q => evalSearchOracle O M₂ q) bd
            (consEnv cur (tailEnv xs))) := by
        funext cur; exact evalSearchOracle_inline O M₂ bd _
      rw [hb, hs0, hs1, hbd]

/-- **Polynomial-Time Turing Reduction (`TuringReduces P Q`, `P ≤_T Q`, Buss–Johnson 2012):**
A Cobham `SearchOraclePV1` oracle program `prog` that solves `P` whenever its oracle `O` is any
total solver for `Q`. -/
structure TuringReduces {ctxP ctxQ : Nat} (P : PV1SearchProblem ctxP) (Q : PV1SearchProblem ctxQ) where
  -- Adaptive `PV₁` oracle program querying `Q`.
  prog : SearchOraclePV1 ctxQ ctxP
  -- Soundness against every total solver `O` of `Q`.
  sound : ∀ (O : (Fin ctxQ → Nat) → Nat),
    (∀ x : Fin ctxQ → Nat, Q.IsSolution x (O x)) →
    ∀ ρ : Fin ctxP → Nat, P.IsSolution ρ (evalSearchOracle O prog ρ)

/-- Reflexivity of polynomial-time Turing reductions (`P ≤_T P`). -/
def TuringReduces.refl {ctx : Nat} (P : PV1SearchProblem ctx) : TuringReduces P P where
  prog := .query
  sound _ hO ρ := hO ρ

/-- Transitivity of polynomial-time Turing reductions (`P ≤_T Q → Q ≤_T R → P ≤_T R`). -/
def TuringReduces.trans {ctxP ctxQ ctxR : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ} {R : PV1SearchProblem ctxR}
    (r₁ : TuringReduces P Q) (r₂ : TuringReduces Q R) : TuringReduces P R where
  prog := r₁.prog.inline r₂.prog
  sound O hO ρ := by
    rw [evalSearchOracle_inline O r₂.prog r₁.prog ρ]
    exact r₁.sound (fun q => evalSearchOracle O r₂.prog q) (fun q => r₂.sound O hO q) ρ

/-- Every polynomial-time many-one reduction embeds directly into a polynomial-time Turing reduction. -/
def ManyOneReduces.toTuring {ctxP ctxQ : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ}
    (r : ManyOneReduces P Q) : TuringReduces P Q where
  prog :=
    .comp (.ofPV1 r.witMap)
      (Fin.cases (.comp .query (fun i => .ofPV1 (r.instMap i))) (fun j => .proj j))
  sound O hO ρ := by
    simp only [evalSearchOracle]
    have hq : evalSearchOracle O (.comp .query (fun i => .ofPV1 (r.instMap i))) ρ =
        O (fun i => evalPV1Pure (r.instMap i) ρ) := by
      simp only [evalSearchOracle]
      congr 1; funext i; exact evalSearchOracle_ofPV1 O (r.instMap i) ρ
    have harg : (fun i : Fin (ctxP + 1) =>
        evalSearchOracle O
          (Fin.cases (.comp .query (fun j => .ofPV1 (r.instMap j))) (fun j => .proj j) i) ρ) =
        consEnv (O (fun j => evalPV1Pure (r.instMap j) ρ)) ρ := by
      funext i; cases i using Fin.cases with
      | zero => exact hq
      | succ j => rfl
    rw [harg, evalSearchOracle_ofPV1]
    exact r.sound ρ _ (hO _)

/-- Finite adaptive `PV₁` oracle query tree (`OracleQueryTree ctxQ ctx`) for constant-round
relational Turing reductions (`≤_T^{O(1)}`, Buss–Johnson 2012): at each internal node, either
branches on a sharply bounded `PV₁` predicate or issues a `PV₁` query tuple `q` to `Q` and binds
the returned witness as variable `0`. -/
inductive OracleQueryTree (ctxQ : Nat) : Nat → Type
  | leaf {ctx : Nat} (out : PV1Term false ctx) : OracleQueryTree ctxQ ctx
  | branch {ctx : Nat} (c : PV1SharpFormula ctx)
      (t e : OracleQueryTree ctxQ ctx) : OracleQueryTree ctxQ ctx
  | ask {ctx : Nat} (q : Fin ctxQ → PV1Term false ctx)
      (cont : OracleQueryTree ctxQ (ctx + 1)) : OracleQueryTree ctxQ ctx

/-- Query depth (maximum number of oracle calls along any path) of an `OracleQueryTree`. -/
def OracleQueryTree.depth {ctxQ : Nat} : {ctx : Nat} → OracleQueryTree ctxQ ctx → Nat
  | _, .leaf _ => 0
  | _, .branch _ t e => Nat.max t.depth e.depth
  | _, .ask _ cont => cont.depth + 1

/-- Relational operational semantics of `OracleQueryTree` against search problem `Q`: `y` is a
possible output if there exists a path whose every oracle answer `a` satisfies `Q.IsSolution`. -/
inductive OracleQueryTree.RelEval {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    {ctx : Nat} → OracleQueryTree ctxQ ctx → (Fin ctx → Nat) → Nat → Prop
  | leaf {ctx : Nat} (out : PV1Term false ctx) (ρ : Fin ctx → Nat) :
      RelEval Q (.leaf out) ρ (evalTermPure ρ out)
  | branchTrue {ctx : Nat} {c : PV1SharpFormula ctx} {t e : OracleQueryTree ctxQ ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = true → RelEval Q t ρ y → RelEval Q (.branch c t e) ρ y
  | branchFalse {ctx : Nat} {c : PV1SharpFormula ctx} {t e : OracleQueryTree ctxQ ctx}
      {ρ : Fin ctx → Nat} {y : Nat} :
      evalSharp ρ c = false → RelEval Q e ρ y → RelEval Q (.branch c t e) ρ y
  | ask {ctx : Nat} {q : Fin ctxQ → PV1Term false ctx} {cont : OracleQueryTree ctxQ (ctx + 1)}
      {ρ : Fin ctx → Nat} {a y : Nat} :
      Q.IsSolution (fun i => evalTermPure ρ (q i)) a →
      RelEval Q cont (consEnv a ρ) y →
      RelEval Q (.ask q cont) ρ y

/-- Compile an `OracleQueryTree` directly into a `SearchOraclePV1` program. -/
def OracleQueryTree.toSearchOracle {ctxQ : Nat} :
    {ctx : Nat} → OracleQueryTree ctxQ ctx → SearchOraclePV1 ctxQ ctx
  | _, .leaf out => .ofPV1 out.toFunc
  | _, .branch c t e =>
      .comp .cond (vec3 (.ofPV1 c.toFunc) t.toSearchOracle e.toSearchOracle)
  | _, .ask q cont =>
      .comp cont.toSearchOracle
        (Fin.cases (.comp .query (fun i => .ofPV1 (q i).toFunc)) (fun j => .proj j))

/-- Every functional oracle execution of `T.toSearchOracle` is a valid relational execution in `RelEval`. -/
theorem OracleQueryTree.toSearchOracle_relEval {ctxQ : Nat} (Q : PV1SearchProblem ctxQ)
    (O : (Fin ctxQ → Nat) → Nat) (hO : ∀ x, Q.IsSolution x (O x)) :
    ∀ {ctx : Nat} (T : OracleQueryTree ctxQ ctx) (ρ : Fin ctx → Nat),
      T.RelEval Q ρ (evalSearchOracle O T.toSearchOracle ρ)
  | _, .leaf out, ρ => by
      simp only [OracleQueryTree.toSearchOracle, evalSearchOracle_ofPV1]
      have h : evalPV1Pure out.toFunc ρ = evalTermPure ρ out :=
        evalPV1_termToFunc defaultOracleFamily ρ out
      rw [h]; exact .leaf out ρ
  | _, .branch c t e, ρ => by
      simp only [OracleQueryTree.toSearchOracle, evalSearchOracle]
      have hc : evalSearchOracle O (vec3 (.ofPV1 c.toFunc) t.toSearchOracle e.toSearchOracle 0) ρ =
          if evalSharp ρ c = true then 1 else 0 := by
        simp only [vec3, Fin.val_zero, ↓reduceIte, evalSearchOracle_ofPV1]
        exact evalPV1_sharpToFunc ρ c
      rw [hc]
      cases hcv : evalSharp ρ c with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, vec3, Fin.val_one]
          exact .branchTrue hcv (toSearchOracle_relEval Q O hO t ρ)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, vec3, Fin.val_two, Nat.reduceEqDiff]
          exact .branchFalse hcv (toSearchOracle_relEval Q O hO e ρ)
  | _, .ask q cont, ρ => by
      simp only [OracleQueryTree.toSearchOracle, evalSearchOracle]
      have hq : evalSearchOracle O (.comp .query (fun i => .ofPV1 (q i).toFunc)) ρ =
          O (fun i => evalTermPure ρ (q i)) := by
        simp only [evalSearchOracle]
        congr 1; funext i
        rw [evalSearchOracle_ofPV1]
        exact evalPV1_termToFunc defaultOracleFamily ρ (q i)
      have harg : (fun i => evalSearchOracle O
          (Fin.cases (.comp .query (fun j => .ofPV1 (q j).toFunc)) (fun j => .proj j) i) ρ) =
          consEnv (O (fun i => evalTermPure ρ (q i))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => exact hq
        | succ j => rfl
      rw [harg]
      exact .ask (hO _) (toSearchOracle_relEval Q O hO cont _)

/-- Rename free variables inside an `OracleQueryTree`. -/
def OracleQueryTree.rename {ctxQ : Nat} :
    {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → Fin ctx₂) → OracleQueryTree ctxQ ctx₁ → OracleQueryTree ctxQ ctx₂
  | _, _, r, .leaf out => .leaf (out.rename r)
  | _, _, r, .branch c t e => .branch (c.rename r) (t.rename r) (e.rename r)
  | _, _, r, .ask q cont => .ask (fun i => (q i).rename r) (cont.rename (liftRen r))

/-- Renaming commutes with `RelEval`. -/
theorem OracleQueryTree.relEval_rename {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (T : OracleQueryTree ctxQ ctx₁)
      (ρ : Fin ctx₂ → Nat) (y : Nat),
      (T.rename r).RelEval Q ρ y → T.RelEval Q (fun i => ρ (r i)) y
  | _, _, r, .leaf out, ρ, y, h => by
      cases h
      rw [evalTermPure_rename]
      exact .leaf out _
  | _, _, r, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          rw [evalSharp_rename] at hc
          exact .branchTrue hc (relEval_rename Q r t ρ y ht)
      | branchFalse hc he =>
          rw [evalSharp_rename] at hc
          exact .branchFalse hc (relEval_rename Q r e ρ y he)
  | _, _, r, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          rename_i a
          have hq : (fun i => evalTermPure ρ ((q i).rename r)) =
              (fun i => evalTermPure (fun j => ρ (r j)) (q i)) := by
            funext i; exact evalTermPure_rename r ρ (q i)
          rw [hq] at ha
          have hc := relEval_rename Q (liftRen r) cont (consEnv a ρ) y hcont
          have henv : (fun i => consEnv a ρ (liftRen r i)) = consEnv a (fun j => ρ (r j)) := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at hc
          exact .ask ha hc

/-- Substitute `PV₁` terms for free variables inside an `OracleQueryTree`. -/
def OracleQueryTree.subst {ctxQ : Nat} :
    {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → PV1Term false ctx₂) →
    OracleQueryTree ctxQ ctx₁ → OracleQueryTree ctxQ ctx₂
  | _, _, σ, .leaf out => .leaf (out.subst σ)
  | _, _, σ, .branch c t e => .branch (c.subst σ) (t.subst σ) (e.subst σ)
  | _, _, σ, .ask q cont => .ask (fun i => (q i).subst σ) (cont.subst (liftSubst σ))

/-- Term substitution commutes with `RelEval`. -/
theorem OracleQueryTree.relEval_subst {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (T : OracleQueryTree ctxQ ctx₁)
      (ρ : Fin ctx₂ → Nat) (y : Nat),
      (T.subst σ).RelEval Q ρ y → T.RelEval Q (fun i => evalTermPure ρ (σ i)) y
  | _, _, σ, .leaf out, ρ, y, h => by
      cases h
      rw [evalTermPure_subst]
      exact .leaf out _
  | _, _, σ, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          rw [evalSharp_subst] at hc
          exact .branchTrue hc (relEval_subst Q σ t ρ y ht)
      | branchFalse hc he =>
          rw [evalSharp_subst] at hc
          exact .branchFalse hc (relEval_subst Q σ e ρ y he)
  | _, _, σ, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          rename_i a
          have hq : (fun i => evalTermPure ρ ((q i).subst σ)) =
              (fun i => evalTermPure (fun j => evalTermPure ρ (σ j)) (q i)) := by
            funext i; exact evalTermPure_subst σ ρ (q i)
          rw [hq] at ha
          have hc := relEval_subst Q (liftSubst σ) cont (consEnv a ρ) y hcont
          have henv : (fun i => evalTermPure (consEnv a ρ) (liftSubst σ i)) =
              consEnv a (fun j => evalTermPure ρ (σ j)) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j => exact evalTermPure_weaken a ρ (σ j)
          rw [henv] at hc
          exact .ask ha hc

/-- Post-compose every leaf output of an `OracleQueryTree` with a `PV₁` term `f` (slot `0 = leaf`). -/
def OracleQueryTree.mapOut {ctxQ : Nat} :
    {ctx : Nat} → PV1Term false (ctx + 1) → OracleQueryTree ctxQ ctx → OracleQueryTree ctxQ ctx
  | _, f, .leaf out => .leaf (f.subst (substOne out))
  | _, f, .branch c t e => .branch c (t.mapOut f) (e.mapOut f)
  | _, f, .ask q cont =>
      .ask q (cont.mapOut (f.rename (Fin.cases 0 (fun i => i.succ.succ))))

/-- Semantic specification of `OracleQueryTree.mapOut`. -/
theorem OracleQueryTree.relEval_mapOut {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    ∀ {ctx : Nat} (f : PV1Term false (ctx + 1)) (T : OracleQueryTree ctxQ ctx)
      (ρ : Fin ctx → Nat) (y : Nat),
      (T.mapOut f).RelEval Q ρ y →
      ∃ z : Nat, T.RelEval Q ρ z ∧ y = evalTermPure (consEnv z ρ) f
  | _, f, .leaf out, ρ, y, h => by
      cases h
      refine ⟨evalTermPure ρ out, .leaf out ρ, ?_⟩
      exact evalTermPure_substOne ρ out f
  | _, f, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          obtain ⟨z, hz, rfl⟩ := relEval_mapOut Q f t ρ y ht
          exact ⟨z, .branchTrue hc hz, rfl⟩
      | branchFalse hc he =>
          obtain ⟨z, hz, rfl⟩ := relEval_mapOut Q f e ρ y he
          exact ⟨z, .branchFalse hc hz, rfl⟩
  | _, f, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          obtain ⟨z, hz, rfl⟩ :=
            relEval_mapOut Q (f.rename (Fin.cases 0 (fun i => i.succ.succ))) cont (consEnv _ ρ) y hcont
          refine ⟨z, .ask ha hz, ?_⟩
          rw [evalTermPure_rename]
          congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Sequential grafting (`bind`) of two `OracleQueryTree`s: runs `T₁`, binds its leaf result as
variable `0`, and continues with `T₂`. -/
def OracleQueryTree.bind {ctxQ : Nat} :
    {ctx : Nat} → OracleQueryTree ctxQ ctx → OracleQueryTree ctxQ (ctx + 1) →
    OracleQueryTree ctxQ ctx
  | _, .leaf out, T₂ => T₂.subst (substOne out)
  | _, .branch c t e, T₂ => .branch c (t.bind T₂) (e.bind T₂)
  | _, .ask q cont, T₂ =>
      .ask q (cont.bind (T₂.rename (Fin.cases 0 (fun i => i.succ.succ))))

/-- Semantic specification of sequential grafting `OracleQueryTree.bind`. -/
theorem OracleQueryTree.relEval_bind {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    ∀ {ctx : Nat} (T₁ : OracleQueryTree ctxQ ctx) (T₂ : OracleQueryTree ctxQ (ctx + 1))
      (ρ : Fin ctx → Nat) (y : Nat),
      (T₁.bind T₂).RelEval Q ρ y →
      ∃ z : Nat, T₁.RelEval Q ρ z ∧ T₂.RelEval Q (consEnv z ρ) y
  | _, .leaf out, T₂, ρ, y, h => by
      have hsub := relEval_subst Q (substOne out) T₂ ρ y h
      have henv : (fun i => evalTermPure ρ (substOne out i)) = consEnv (evalTermPure ρ out) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv] at hsub
      exact ⟨evalTermPure ρ out, .leaf out ρ, hsub⟩
  | _, .branch c t e, T₂, ρ, y, h => by
      cases h with
      | branchTrue hc ht =>
          obtain ⟨z, hz, h2⟩ := relEval_bind Q t T₂ ρ y ht
          exact ⟨z, .branchTrue hc hz, h2⟩
      | branchFalse hc he =>
          obtain ⟨z, hz, h2⟩ := relEval_bind Q e T₂ ρ y he
          exact ⟨z, .branchFalse hc hz, h2⟩
  | _, .ask q cont, T₂, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          rename_i a
          obtain ⟨z, hz, h2⟩ :=
            relEval_bind Q cont (T₂.rename (Fin.cases 0 (fun i => i.succ.succ))) (consEnv a ρ) y hcont
          have h2' := relEval_rename Q (Fin.cases 0 (fun i => i.succ.succ)) T₂ (consEnv z (consEnv a ρ)) y h2
          have henv : (fun i => consEnv z (consEnv a ρ) (Fin.cases 0 (fun j => j.succ.succ) i)) =
              consEnv z ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at h2'
          exact ⟨z, .ask ha hz, h2'⟩

/-- **Bounded-Round Relational Turing Reduction (`BoundedTuringReduces P Q`, Buss–Johnson 2012):**
A constant-round adaptive `PV₁` query tree `tree` whose every relational execution against `Q`
returns a valid witness for `P`. -/
structure BoundedTuringReduces {ctxP ctxQ : Nat}
    (P : PV1SearchProblem ctxP) (Q : PV1SearchProblem ctxQ) where
  -- Adaptive `PV₁` oracle query tree.
  tree : OracleQueryTree ctxQ ctxP
  -- Relational soundness: every execution path receiving valid `Q`-witnesses solves `P`.
  sound : ∀ (ρ : Fin ctxP → Nat) (y : Nat), tree.RelEval Q ρ y → P.IsSolution ρ y

/-- Every `BoundedTuringReduces` compiles directly into a `TuringReduces` (`SearchOraclePV1`). -/
def BoundedTuringReduces.toTuring {ctxP ctxQ : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ}
    (r : BoundedTuringReduces P Q) : TuringReduces P Q where
  prog := r.tree.toSearchOracle
  sound O hO ρ := r.sound ρ _ (r.tree.toSearchOracle_relEval Q O hO ρ)

/-- Every `ManyOneReduces` embeds as a depth-`1` `BoundedTuringReduces`. -/
def ManyOneReduces.toBoundedTuring {ctxP ctxQ : Nat}
    {P : PV1SearchProblem ctxP} {Q : PV1SearchProblem ctxQ}
    (r : ManyOneReduces P Q) : BoundedTuringReduces P Q where
  tree := .ask (fun i => .app (r.instMap i) PV1Term.var) (.leaf (.app r.witMap PV1Term.var))
  sound ρ y h := by
    cases h with
    | ask ha hl =>
        cases hl
        have hq : (fun i => evalTermPure ρ (.app (r.instMap i) PV1Term.var)) =
            (fun i => evalPV1Pure (r.instMap i) ρ) := by
          funext i; rfl
        rw [hq] at ha
        exact r.sound ρ _ ha

/-- Reflexivity of `BoundedTuringReduces`. -/
def BoundedTuringReduces.refl {ctx : Nat} (P : PV1SearchProblem ctx) : BoundedTuringReduces P P :=
  (ManyOneReduces.refl P).toBoundedTuring

/-! ## Section 3: All Six Canonical Syntactic `TFNP` Complete Problems & Choice-Free Totality -/

/-! ### 3.1 `PLS` (`PV1PLSInstance`, bridged directly from `PNP.T12PLSCore`) -/

/-- Package any `PV1PLSInstance` from `PNP.T12PLSCore` as a uniform `PV1SearchProblem`. -/
def plsToSearchProblem {ctx : Nat} (P : PV1PLSInstance ctx) : PV1SearchProblem ctx where
  ver := P.isLocalOptForm.toFunc
  witBound := P.bound
  total ρ := by
    obtain ⟨s, hs, hopt⟩ := pls_has_local_opt P ρ
    refine ⟨s, hs, ?_⟩
    rw [evalPV1_sharpToFunc (consEnv s ρ) P.isLocalOptForm]
    have hsh : evalSharp (consEnv s ρ) P.isLocalOptForm = true := by
      simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq, P.eval_nextCost]
      exact hopt
    rw [hsh]; rfl

/-- `(plsToSearchProblem P).IsSolution ρ s` is equivalent to `P.IsLocalOpt ρ s`. -/
theorem plsToSearchProblem_isSolution_iff {ctx : Nat} (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    (plsToSearchProblem P).IsSolution ρ s ↔ P.IsLocalOpt ρ s := by
  simp only [PV1SearchProblem.IsSolution, plsToSearchProblem, PV1PLSInstance.IsLocalOpt,
    evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hs, hv⟩
    refine ⟨hs, ?_⟩
    cases h : evalSharp (consEnv s ρ) P.isLocalOptForm with
    | false => rw [h] at hv; cases hv
    | true =>
        simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq,
          P.eval_nextCost] at h
        exact h
  · rintro ⟨hs, hopt⟩
    refine ⟨hs, ?_⟩
    have h : evalSharp (consEnv s ρ) P.isLocalOptForm = true := by
      simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq, P.eval_nextCost]
      exact hopt
    rw [h]; rfl

/-! ### 3.2 `PPAD` (`EndOfLine`, Papadimitriou 1994) -/

/-- Syntactic `PV₁`-encoded `EndOfLine` (`PPAD`) instance in parameter context `ctx`:
directed graph of in-degree and out-degree `≤ 1` on `[0, bound(ρ)]` (e.g., `bound = onesLen(a)`
for `[0, 2^n)`), with feasibility-capped `pred` and `succ` pointers. -/
structure PV1EndOfLineInstance (ctx : Nat) where
  -- Polynomial upper bound `B(ρ)` on vertices `[0, B(ρ)]`.
  bound : PV1Term false ctx
  -- Raw predecessor pointer term (slot `0` is vertex `u`).
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term (slot `0` is vertex `u`).
  succRaw : PV1Term false (ctx + 1)

/-- Feasibility-capped predecessor pointer `min(predRaw(u, ρ), bound(ρ))`. -/
def PV1EndOfLineInstance.pred {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.predRaw (I.bound.rename Fin.succ)

/-- Feasibility-capped successor pointer `min(succRaw(u, ρ), bound(ρ))`. -/
def PV1EndOfLineInstance.succ {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.succRaw (I.bound.rename Fin.succ)

/-- `pred` always lands in `[0, bound(ρ)]`. -/
theorem PV1EndOfLineInstance.eval_pred_le {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.pred ≤ evalTermPure ρ I.bound := by
  simp only [PV1EndOfLineInstance.pred, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- `succ` always lands in `[0, bound(ρ)]`. -/
theorem PV1EndOfLineInstance.eval_succ_le {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.succ ≤ evalTermPure ρ I.bound := by
  simp only [PV1EndOfLineInstance.succ, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Sharply bounded predicate `HasOut(u)`: `succ(u) ≠ u ∧ pred(succ(u)) = u`. -/
def PV1EndOfLineInstance.hasOutForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .conj (.neg (.eq I.succ (.var 0))) (.eq (I.pred.subst (substZeroInPlace I.succ)) (.var 0))

/-- Sharply bounded predicate `HasIn(u)`: `pred(u) ≠ u ∧ succ(pred(u)) = u`. -/
def PV1EndOfLineInstance.hasInForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .conj (.neg (.eq I.pred (.var 0))) (.eq (I.succ.subst (substZeroInPlace I.pred)) (.var 0))

/-- Semantic `HasOut` predicate at vertex `u`. -/
def PV1EndOfLineInstance.HasOut {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  let v := evalTermPure (consEnv u ρ) I.succ
  v ≠ u ∧ evalTermPure (consEnv v ρ) I.pred = u

/-- Semantic `HasIn` predicate at vertex `u`. -/
def PV1EndOfLineInstance.HasIn {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  let v := evalTermPure (consEnv u ρ) I.pred
  v ≠ u ∧ evalTermPure (consEnv v ρ) I.succ = u

/-- Evaluation of `hasOutForm` matches `HasOut`. -/
theorem PV1EndOfLineInstance.eval_hasOutForm_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.hasOutForm = true ↔ I.HasOut ρ u := by
  simp only [PV1EndOfLineInstance.hasOutForm, PV1EndOfLineInstance.HasOut, evalSharp,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]

/-- Evaluation of `hasInForm` matches `HasIn`. -/
theorem PV1EndOfLineInstance.eval_hasInForm_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.hasInForm = true ↔ I.HasIn ρ u := by
  simp only [PV1EndOfLineInstance.hasInForm, PV1EndOfLineInstance.HasIn, evalSharp,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]

/-- Sharply bounded `EndOfLine` solution predicate at vertex `u` (slot `0`):
either `u = 0` and `0` is not an unbalanced source (`¬ HasOut 0 ∨ HasIn 0`), OR `u ≠ 0` is a
sink (`HasIn u ∧ ¬ HasOut u`) or a second source (`HasOut u ∧ ¬ HasIn u`). -/
def PV1EndOfLineInstance.isSolutionForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .disj
    (.conj (.eq (.var 0) zeroTerm) (.disj (.neg I.hasOutForm) I.hasInForm))
    (.conj (.neg (.eq (.var 0) zeroTerm))
      (.disj (.conj I.hasInForm (.neg I.hasOutForm)) (.conj I.hasOutForm (.neg I.hasInForm))))

/-- Semantic `EndOfLine` solution predicate at vertex `u`. -/
def PV1EndOfLineInstance.IsSolution {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧
  ((u = 0 ∧ (¬ I.HasOut ρ 0 ∨ I.HasIn ρ 0)) ∨
   (u ≠ 0 ∧ ((I.HasIn ρ u ∧ ¬ I.HasOut ρ u) ∨ (I.HasOut ρ u ∧ ¬ I.HasIn ρ u))))

/-- `Σᵇ₁` totality sentence `∃ u ≤ I.bound, IsEndOfLineSol(u)`. -/
def PV1EndOfLineInstance.totalityFormula {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.bound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the witness condition of `IsSolution` holds. -/
theorem PV1EndOfLineInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔
      (u = 0 ∧ (¬ I.HasOut ρ 0 ∨ I.HasIn ρ 0)) ∨
      (u ≠ 0 ∧ ((I.HasIn ρ u ∧ ¬ I.HasOut ρ u) ∨ (I.HasOut ρ u ∧ ¬ I.HasIn ρ u))) := by
  simp only [PV1EndOfLineInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne]
  simp only [decide_eq_true_eq, I.eval_hasOutForm_iff, I.eval_hasInForm_iff]
  simp only [evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
  constructor
  · rintro (⟨rfl, h0⟩ | ⟨hne, h⟩)
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr ⟨hne, h⟩
  · rintro (⟨rfl, h0⟩ | ⟨hne, h⟩)
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr ⟨hne, h⟩

/-- **Choice-Free `PPAD` / `EndOfLine` Totality (`endOfLine_total`, `[propext, Quot.sound]`):**
Every `PV1EndOfLineInstance` admits a valid solution `u ≤ I.bound(ρ)` on every input `ρ`, proved
constructively via the finite edge bijection `HasOut ↔ HasIn` on `List.range (B + 1)`. -/
theorem endOfLine_total {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  let B := evalTermPure ρ I.bound
  let P : Nat → Bool := fun u => evalSharp (consEnv u ρ) I.hasOutForm
  let Q : Nat → Bool := fun u => evalSharp (consEnv u ρ) I.hasInForm
  by_cases h0 : P 0 = true ∧ Q 0 = false
  · let L := List.range (B + 1)
    have hbij : (L.filter P).length = (L.filter Q).length := by
      refine list_filter_bijection_length (List.nodup_range) P Q
        (fun u => evalTermPure (consEnv u ρ) I.succ)
        (fun u => evalTermPure (consEnv u ρ) I.pred) ?_ ?_
      · intro x _ hPx
        have hout : I.HasOut ρ x := (I.eval_hasOutForm_iff ρ x).mp hPx
        have hle : evalTermPure (consEnv x ρ) I.succ ≤ B := I.eval_succ_le ρ x
        refine ⟨List.mem_range.mpr (by omega), ?_, hout.2⟩
        rw [I.eval_hasInForm_iff]
        exact ⟨by rw [hout.2]; exact hout.1.symm, by rw [hout.2]⟩
      · intro y _ hQy
        have hin : I.HasIn ρ y := (I.eval_hasInForm_iff ρ y).mp hQy
        have hle : evalTermPure (consEnv y ρ) I.pred ≤ B := I.eval_pred_le ρ y
        refine ⟨List.mem_range.mpr (by omega), ?_, hin.2⟩
        rw [I.eval_hasOutForm_iff]
        exact ⟨by rw [hin.2]; exact hin.1.symm, by rw [hin.2]⟩
    let L' := (List.range B).map (· + 1)
    have hL : L = 0 :: L' := list_range_succ_eq B
    have hdiff : 0 < (L'.filter (fun u => P u != Q u)).length := by
      by_cases hpos : 0 < (L'.filter (fun u => P u != Q u)).length
      · exact hpos
      · exfalso
        have hzero : L'.filter (fun u => P u != Q u) = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        have heqPQ : ∀ u ∈ L', P u = Q u := by
          intro u hu
          cases hPu : P u <;> cases hQu : Q u <;> try rfl
          · have hm : u ∈ L'.filter (fun u => P u != Q u) :=
              List.mem_filter.mpr ⟨hu, by simp [hPu, hQu]⟩
            rw [hzero] at hm; cases hm
          · have hm : u ∈ L'.filter (fun u => P u != Q u) :=
              List.mem_filter.mpr ⟨hu, by simp [hPu, hQu]⟩
            rw [hzero] at hm; cases hm
        have hfilt : L'.filter P = L'.filter Q := list_filter_congr_mem heqPQ
        rw [hL, List.filter_cons, List.filter_cons, h0.1, h0.2] at hbij
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, hfilt] at hbij
        omega
    obtain ⟨u, huL', hneq⟩ := exists_mem_of_filter_length_pos hdiff
    obtain ⟨hne0, huB⟩ := mem_range_map_succ huL'
    refine ⟨u, huB, Or.inr ⟨hne0, ?_⟩⟩
    cases hPu : P u <;> cases hQu : Q u
    · simp [hPu, hQu] at hneq
    · left
      exact ⟨(I.eval_hasInForm_iff ρ u).mp hQu,
        fun h => by dsimp only [P] at hPu; rw [(I.eval_hasOutForm_iff ρ u).mpr h] at hPu; cases hPu⟩
    · right
      exact ⟨(I.eval_hasOutForm_iff ρ u).mp hPu,
        fun h => by dsimp only [Q] at hQu; rw [(I.eval_hasInForm_iff ρ u).mpr h] at hQu; cases hQu⟩
    · simp [hPu, hQu] at hneq
  · refine ⟨0, Nat.zero_le _, Or.inl ⟨rfl, ?_⟩⟩
    cases hP0 : P 0 with
    | false =>
        left; intro h; dsimp only [P] at hP0
        rw [(I.eval_hasOutForm_iff ρ 0).mpr h] at hP0; cases hP0
    | true =>
        cases hQ0 : Q 0 with
        | true => right; exact (I.eval_hasInForm_iff ρ 0).mp hQ0
        | false => exact absurd ⟨hP0, hQ0⟩ h0

/-- Package any `PV1EndOfLineInstance` as a uniform `PV1SearchProblem`. -/
def PV1EndOfLineInstance.toSearchProblem {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.bound
  total ρ := by
    obtain ⟨u, huB, hsol⟩ := endOfLine_total I ρ
    refine ⟨u, huB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ u).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ u` is equivalent to `I.IsSolution ρ u`. -/
theorem PV1EndOfLineInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u := by
  simp only [PV1SearchProblem.IsSolution, PV1EndOfLineInstance.toSearchProblem,
    PV1EndOfLineInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hu, hv⟩
    cases h : evalSharp (consEnv u ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hu, (I.eval_isSolutionForm_iff ρ u).mp h⟩
  · rintro ⟨hu, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ u).mpr hsol]; exact ⟨hu, rfl⟩

/-! ### 3.3 `PPA` (`Lonely` / `Leaf`, Papadimitriou 1994) -/

/-- Syntactic `PV₁`-encoded `Lonely` (`PPA`) instance in parameter context `ctx`:
undirected matching `mate` on the even-cardinality domain `[0, 2 * halfBound(ρ) + 1]`
(cardinality `2 * halfBound(ρ) + 2`; when `halfBound = onesLen(a)`, domain is `[0, 2^(|a|+1))`). -/
structure PV1LonelyInstance (ctx : Nat) where
  -- Half-size parameter `H(ρ)`; vertex set is `[0, 2 * H(ρ) + 1]` of even size `2 * (H + 1)`.
  halfBound : PV1Term false ctx
  -- Raw involution/mate pointer term (slot `0` is vertex `u`).
  mateRaw : PV1Term false (ctx + 1)

/-- Vertex upper bound `2 * halfBound(ρ) + 1` (guarantees even domain size `2 * halfBound + 2`). -/
def PV1LonelyInstance.bound {ctx : Nat} (I : PV1LonelyInstance ctx) : PV1Term false ctx :=
  s1Term I.halfBound

/-- Feasibility-capped mate pointer `min(mateRaw(u, ρ), bound(ρ))`. -/
def PV1LonelyInstance.mate {ctx : Nat} (I : PV1LonelyInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.mateRaw (I.bound.rename Fin.succ)

/-- `mate` always lands in `[0, bound(ρ)]`. -/
theorem PV1LonelyInstance.eval_mate_le {ctx : Nat} (I : PV1LonelyInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.mate ≤ evalTermPure ρ I.bound := by
  simp only [PV1LonelyInstance.mate, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Sharply bounded predicate `IsMatched(u)`: `mate(u) ≠ u ∧ mate(mate(u)) = u`. -/
def PV1LonelyInstance.isMatchedForm {ctx : Nat} (I : PV1LonelyInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .conj (.neg (.eq I.mate (.var 0))) (.eq (I.mate.subst (substZeroInPlace I.mate)) (.var 0))

/-- Semantic `IsMatched` predicate at vertex `u`. -/
def PV1LonelyInstance.IsMatched {ctx : Nat} (I : PV1LonelyInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  let v := evalTermPure (consEnv u ρ) I.mate
  v ≠ u ∧ evalTermPure (consEnv v ρ) I.mate = u

/-- Evaluation of `isMatchedForm` matches `IsMatched`. -/
theorem PV1LonelyInstance.eval_isMatchedForm_iff {ctx : Nat} (I : PV1LonelyInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isMatchedForm = true ↔ I.IsMatched ρ u := by
  simp only [PV1LonelyInstance.isMatchedForm, PV1LonelyInstance.IsMatched, evalSharp,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]

/-- Sharply bounded `Lonely` solution predicate: either `u = 0` and `0` is matched, or `u ≠ 0`
and `u` is lonely (`¬ IsMatched u`). -/
def PV1LonelyInstance.isSolutionForm {ctx : Nat} (I : PV1LonelyInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .disj
    (.conj (.eq (.var 0) zeroTerm) I.isMatchedForm)
    (.conj (.neg (.eq (.var 0) zeroTerm)) (.neg I.isMatchedForm))

/-- Semantic `Lonely` solution predicate at vertex `u`. -/
def PV1LonelyInstance.IsSolution {ctx : Nat} (I : PV1LonelyInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧
  ((u = 0 ∧ I.IsMatched ρ 0) ∨ (u ≠ 0 ∧ ¬ I.IsMatched ρ u))

/-- `Σᵇ₁` totality sentence `∃ u ≤ I.bound, IsLonelySol(u)`. -/
def PV1LonelyInstance.totalityFormula {ctx : Nat} (I : PV1LonelyInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.bound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the witness condition of `IsSolution` holds. -/
theorem PV1LonelyInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1LonelyInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔
      (u = 0 ∧ I.IsMatched ρ 0) ∨ (u ≠ 0 ∧ ¬ I.IsMatched ρ u) := by
  simp only [PV1LonelyInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne]
  simp only [decide_eq_true_eq, I.eval_isMatchedForm_iff]
  simp only [evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
  constructor
  · rintro (⟨rfl, hm⟩ | ⟨hne, hnm⟩)
    · exact Or.inl ⟨rfl, hm⟩
    · exact Or.inr ⟨hne, hnm⟩
  · rintro (⟨rfl, hm⟩ | ⟨hne, hnm⟩)
    · exact Or.inl ⟨rfl, hm⟩
    · exact Or.inr ⟨hne, hnm⟩

/-- **Choice-Free `PPA` / `Lonely` Totality (`lonely_total`, `[propext, Quot.sound]`):**
Every `PV1LonelyInstance` admits a valid solution `u ≤ 2 * H + 1` on every input `ρ`, proved
constructively via even-cardinality pairing of matched vertices. -/
theorem lonely_total {ctx : Nat} (I : PV1LonelyInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  let H := evalTermPure ρ I.halfBound
  have hB : evalTermPure ρ I.bound = 2 * H + 1 := evalTermPure_s1Term ρ I.halfBound
  let M : Nat → Bool := fun u => evalSharp (consEnv u ρ) I.isMatchedForm
  cases hM0 : M 0 with
  | true =>
      exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, (I.eval_isMatchedForm_iff ρ 0).mp hM0⟩⟩
  | false =>
      let L := List.range (2 * H + 2)
      let P : Nat → Bool := fun u => M u && decide (u < evalTermPure (consEnv u ρ) I.mate)
      let Q : Nat → Bool := fun u => M u && decide (evalTermPure (consEnv u ρ) I.mate < u)
      have hPQ : (L.filter P).length = (L.filter Q).length := by
        refine list_filter_bijection_length (List.nodup_range) P Q
          (fun u => evalTermPure (consEnv u ρ) I.mate)
          (fun u => evalTermPure (consEnv u ρ) I.mate) ?_ ?_
        · intro x _ hPx
          simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hPx
          have hmx : I.IsMatched ρ x := (I.eval_isMatchedForm_iff ρ x).mp hPx.1
          have hle : evalTermPure (consEnv x ρ) I.mate ≤ 2 * H + 1 := by
            rw [← hB]; exact I.eval_mate_le ρ x
          refine ⟨List.mem_range.mpr (by omega), ?_, hmx.2⟩
          simp only [Q, Bool.and_eq_true, decide_eq_true_eq, hmx.2]
          refine ⟨(I.eval_isMatchedForm_iff ρ _).mpr ⟨by rw [hmx.2]; exact hmx.1.symm, by rw [hmx.2]⟩,
            hPx.2⟩
        · intro y _ hQy
          simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hQy
          have hmy : I.IsMatched ρ y := (I.eval_isMatchedForm_iff ρ y).mp hQy.1
          have hle : evalTermPure (consEnv y ρ) I.mate ≤ 2 * H + 1 := by
            rw [← hB]; exact I.eval_mate_le ρ y
          refine ⟨List.mem_range.mpr (by omega), ?_, hmy.2⟩
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, hmy.2]
          refine ⟨(I.eval_isMatchedForm_iff ρ _).mpr ⟨by rw [hmy.2]; exact hmy.1.symm, by rw [hmy.2]⟩,
            hQy.2⟩
      have hdisj : ∀ x, P x = true → Q x = false := by
        intro x hPx
        simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hPx
        simp only [Q, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; omega
      have hMeq : L.filter M = L.filter (fun x => P x || Q x) := by
        refine list_filter_congr_mem fun x _ => ?_
        cases hMx : M x with
        | false => simp [P, Q, hMx]
        | true =>
            have hmx : I.IsMatched ρ x := (I.eval_isMatchedForm_iff ρ x).mp hMx
            have hne : evalTermPure (consEnv x ρ) I.mate ≠ x := hmx.1
            simp only [P, Q, hMx, Bool.true_and]
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · simp [hlt]
            · simp [hgt]
      have hMeven : (L.filter M).length = 2 * (L.filter P).length := by
        rw [hMeq, list_filter_disjoint_add P Q hdisj L, hPQ]; omega
      have hpart := list_filter_partition_length M L
      have hLlen : L.length = 2 * H + 2 := List.length_range
      let L' := (List.range (2 * H + 1)).map (· + 1)
      have hLsplit : L = 0 :: L' := list_range_succ_eq (2 * H + 1)
      have hL'pos : 0 < (L'.filter (fun x => !M x)).length := by
        have h1 : (L.filter (fun x => !M x)).length = 1 + (L'.filter (fun x => !M x)).length := by
          rw [hLsplit, List.filter_cons, hM0]; simp [List.length_cons]; omega
        omega
      obtain ⟨u, huL', hnu⟩ := exists_mem_of_filter_length_pos hL'pos
      obtain ⟨hne0, huB⟩ := mem_range_map_succ huL'
      refine ⟨u, by rw [hB]; exact huB, Or.inr ⟨hne0, fun hm => ?_⟩⟩
      have hMt : M u = true := (I.eval_isMatchedForm_iff ρ u).mpr hm
      rw [hMt] at hnu; cases hnu

/-- Package any `PV1LonelyInstance` as a uniform `PV1SearchProblem`. -/
def PV1LonelyInstance.toSearchProblem {ctx : Nat} (I : PV1LonelyInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.bound
  total ρ := by
    obtain ⟨u, huB, hsol⟩ := lonely_total I ρ
    refine ⟨u, huB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ u).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ u` is equivalent to `I.IsSolution ρ u`. -/
theorem PV1LonelyInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1LonelyInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u := by
  simp only [PV1SearchProblem.IsSolution, PV1LonelyInstance.toSearchProblem,
    PV1LonelyInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hu, hv⟩
    cases h : evalSharp (consEnv u ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hu, (I.eval_isSolutionForm_iff ρ u).mp h⟩
  · rintro ⟨hu, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ u).mpr hsol]; exact ⟨hu, rfl⟩

/-! ### 3.4 `PPP` (`Pigeon`, Papadimitriou 1994) -/

/-- Syntactic `PV₁`-encoded `Pigeon` (`PPP`) instance in parameter context `ctx`:
a function `fn : [0, bound(ρ)] → [0, bound(ρ)]` seeking either a zero preimage `fn(u) = 0` or a
collision `u ≠ v ∧ fn(u) = fn(v)`. -/
structure PV1PigeonInstance (ctx : Nat) where
  -- Polynomial domain/codomain upper bound `B(ρ)` (e.g., `onesLen(a)` for `[0, 2^n)`).
  bound : PV1Term false ctx
  -- Raw function term `fRaw(u, ρ)` (slot `0` is `u`).
  fRaw : PV1Term false (ctx + 1)

/-- Feasibility-capped function `fn(u, ρ) = min(fRaw(u, ρ), bound(ρ))`. -/
def PV1PigeonInstance.fn {ctx : Nat} (I : PV1PigeonInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.fRaw (I.bound.rename Fin.succ)

/-- `fn` always lands in `[0, bound(ρ)]`. -/
theorem PV1PigeonInstance.eval_fn_le {ctx : Nat} (I : PV1PigeonInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.fn ≤ evalTermPure ρ I.bound := by
  simp only [PV1PigeonInstance.fn, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Polynomial witness bound `pairBoundTerm bound bound` for paired witnesses `w = ⟨u, v⟩`. -/
def PV1PigeonInstance.witBound {ctx : Nat} (I : PV1PigeonInstance ctx) : PV1Term false ctx :=
  pairBoundTerm I.bound I.bound

/-- Sharply bounded `Pigeon` solution predicate on paired witness `w = ⟨u, v⟩` (slot `0`). -/
def PV1PigeonInstance.isSolutionForm {ctx : Nat} (I : PV1PigeonInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let u := fstTerm (.var 0)
  let v := sndTerm (.var 0)
  let B := I.bound.rename Fin.succ
  let fu := I.fn.subst (substZeroInPlace u)
  let fv := I.fn.subst (substZeroInPlace v)
  .conj (.le u B)
    (.disj (.eq fu zeroTerm)
      (.conj (.le v B) (.conj (.neg (.eq u v)) (.eq fu fv))))

/-- Semantic `Pigeon` solution predicate on paired witness `w = ⟨u, v⟩`. -/
def PV1PigeonInstance.IsSolution {ctx : Nat} (I : PV1PigeonInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  w ≤ evalTermPure ρ I.witBound ∧
  let u := fstNat w
  let v := sndNat w
  let B := evalTermPure ρ I.bound
  u ≤ B ∧
  (evalTermPure (consEnv u ρ) I.fn = 0 ∨
   (v ≤ B ∧ u ≠ v ∧ evalTermPure (consEnv u ρ) I.fn = evalTermPure (consEnv v ρ) I.fn))

/-- `Σᵇ₁` totality sentence `∃ w ≤ I.witBound, IsPigeonSol(w)`. -/
def PV1PigeonInstance.totalityFormula {ctx : Nat} (I : PV1PigeonInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.witBound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the witness condition of `IsSolution` holds. -/
theorem PV1PigeonInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1PigeonInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔
      fstNat w ≤ evalTermPure ρ I.bound ∧
      (evalTermPure (consEnv (fstNat w) ρ) I.fn = 0 ∨
       (sndNat w ≤ evalTermPure ρ I.bound ∧ fstNat w ≠ sndNat w ∧
        evalTermPure (consEnv (fstNat w) ρ) I.fn = evalTermPure (consEnv (sndNat w) ρ) I.fn)) := by
  simp only [PV1PigeonInstance.isSolutionForm, evalSharp, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, evalTermPure_substZeroInPlace,
    evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, evalTermPure_weaken,
    evalTermPure_zeroTerm, consEnv_zero]

/-- **Choice-Free `PPP` / `Pigeon` Totality (`pigeon_total`, `[propext, Quot.sound]`):**
Every `PV1PigeonInstance` admits a valid witness `w = ⟨u, v⟩ ≤ witBound(ρ)` on every input `ρ`,
proved constructively via `exists_collision_of_range_lt`. -/
theorem pigeon_total {ctx : Nat} (I : PV1PigeonInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w := by
  let B := evalTermPure ρ I.bound
  let f : Nat → Nat := fun u => evalTermPure (consEnv u ρ) I.fn
  let L := List.range (B + 1)
  cases hfind : L.find? (fun u => f u == 0) with
  | some u =>
      have hu : u < B + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hfu : f u = 0 := eq_of_beq (by simpa using List.find?_some hfind)
      refine ⟨pairNat u 0, ?_, ?_⟩
      · exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.bound I.bound
          (by dsimp only [B, evalTermPure] at hu; omega) (Nat.zero_le _)
      · simp only [fstNat_pairNat, sndNat_pairNat]
        exact ⟨by omega, Or.inl hfu⟩
  | none =>
      have hnz : ∀ u < B + 1, 1 ≤ f u := by
        intro u hu
        have hn := List.find?_eq_none.mp hfind u (List.mem_range.mpr hu)
        by_contra h0
        have hfz : f u = 0 := by omega
        exact hn (by rw [hfz]; exact beq_self_eq_true 0)
      have hrange : ∀ u < B + 1, f u - 1 < B := by
        intro u hu
        have hle := I.eval_fn_le ρ u
        have hpos := hnz u hu
        dsimp only [f, B] at hle hpos ⊢
        omega
      obtain ⟨u, hu, v, hv, hne, hfeq⟩ :=
        exists_collision_of_range_lt (f := fun u => f u - 1) (n := B + 1) (m := B)
          (Nat.lt_succ_self B) hrange
      have hu1 := hnz u hu
      have hv1 := hnz v hv
      have hfeq' : f u = f v := by omega
      refine ⟨pairNat u v, ?_, ?_⟩
      · exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.bound I.bound
          (by dsimp only [B, evalTermPure] at hu; omega)
          (by dsimp only [B, evalTermPure] at hv; omega)
      · simp only [fstNat_pairNat, sndNat_pairNat]
        exact ⟨by omega, Or.inr ⟨by omega, hne, hfeq'⟩⟩

/-- Package any `PV1PigeonInstance` as a uniform `PV1SearchProblem`. -/
def PV1PigeonInstance.toSearchProblem {ctx : Nat} (I : PV1PigeonInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨w, hwB, hsol⟩ := pigeon_total I ρ
    refine ⟨w, hwB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ w).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ w` is equivalent to `I.IsSolution ρ w`. -/
theorem PV1PigeonInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1PigeonInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ I.IsSolution ρ w := by
  simp only [PV1SearchProblem.IsSolution, PV1PigeonInstance.toSearchProblem,
    PV1PigeonInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hw, hv⟩
    cases h : evalSharp (consEnv w ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hw, (I.eval_isSolutionForm_iff ρ w).mp h⟩
  · rintro ⟨hw, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ w).mpr hsol]; exact ⟨hw, rfl⟩

/-! ### 3.5 `PWPP` (`WeakPigeon`, Jeřábek / Buss–Johnson 2012) & `rwPHP` Bridge -/

/-- Syntactic `PV₁`-encoded `WeakPigeon` (`PWPP`) instance in parameter context `ctx`:
for `M = |lenParam(ρ)| + 1 ≥ 1`, a function `fn : [0, 2^(2M)) → [0, 2^M)` seeking a collision
`u ≠ v ∧ fn(u) = fn(v)`. -/
structure PV1WeakPigeonInstance (ctx : Nat) where
  -- Length parameter `a(ρ)`; sets `M = |s1(a(ρ))| = |a(ρ)| + 1 ≥ 1`.
  lenParam : PV1Term false ctx
  -- Raw function term `fRaw(u, ρ)` (slot `0` is `u`).
  fRaw : PV1Term false (ctx + 1)

/-- Codomain upper bound `2^M - 1` (`M = |lenParam| + 1 ≥ 1`). -/
def PV1WeakPigeonInstance.codBound {ctx : Nat} (I : PV1WeakPigeonInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term I.lenParam)

/-- Domain upper bound `2^(2M) - 1` (`M = |lenParam| + 1 ≥ 1`). -/
def PV1WeakPigeonInstance.domBound {ctx : Nat} (I : PV1WeakPigeonInstance ctx) : PV1Term false ctx :=
  ones2LenTerm (s1Term I.lenParam)

/-- Feasibility-capped function `fn(u, ρ) = min(fRaw(u, ρ), codBound(ρ))`. -/
def PV1WeakPigeonInstance.fn {ctx : Nat} (I : PV1WeakPigeonInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.fRaw (I.codBound.rename Fin.succ)

/-- `fn` always lands in `[0, codBound(ρ)]`. -/
theorem PV1WeakPigeonInstance.eval_fn_le {ctx : Nat} (I : PV1WeakPigeonInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.fn ≤ evalTermPure ρ I.codBound := by
  simp only [PV1WeakPigeonInstance.fn, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Key strict gap `codBound(ρ) + 1 ≤ domBound(ρ)` (since `2^M ≥ 2` implies `2^M ≤ 2^(2M) - 1`). -/
theorem PV1WeakPigeonInstance.codBound_succ_le_domBound {ctx : Nat} (I : PV1WeakPigeonInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalTermPure ρ I.codBound + 1 ≤ evalTermPure ρ I.domBound := by
  simp only [PV1WeakPigeonInstance.codBound, PV1WeakPigeonInstance.domBound,
    evalTermPure_onesLenTerm, evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1, onesWord]
  set k := bitLen (evalTermPure ρ I.lenParam)
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (2 * (k + 1)) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [Nat.two_mul, Nat.pow_add]
  have h3 : 2 * 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h1
  omega

/-- Polynomial witness bound `pairBoundTerm domBound domBound` for collision pairs `w = ⟨u, v⟩`. -/
def PV1WeakPigeonInstance.witBound {ctx : Nat} (I : PV1WeakPigeonInstance ctx) : PV1Term false ctx :=
  pairBoundTerm I.domBound I.domBound

/-- Sharply bounded `WeakPigeon` collision predicate on paired witness `w = ⟨u, v⟩` (slot `0`). -/
def PV1WeakPigeonInstance.isSolutionForm {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let u := fstTerm (.var 0)
  let v := sndTerm (.var 0)
  let D := I.domBound.rename Fin.succ
  let fu := I.fn.subst (substZeroInPlace u)
  let fv := I.fn.subst (substZeroInPlace v)
  .conj (.le u D) (.conj (.le v D) (.conj (.neg (.eq u v)) (.eq fu fv)))

/-- Semantic `WeakPigeon` collision predicate on paired witness `w = ⟨u, v⟩`. -/
def PV1WeakPigeonInstance.IsSolution {ctx : Nat} (I : PV1WeakPigeonInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  w ≤ evalTermPure ρ I.witBound ∧
  let u := fstNat w
  let v := sndNat w
  let D := evalTermPure ρ I.domBound
  u ≤ D ∧ v ≤ D ∧ u ≠ v ∧
    evalTermPure (consEnv u ρ) I.fn = evalTermPure (consEnv v ρ) I.fn

/-- `Σᵇ₁` totality sentence `∃ w ≤ I.witBound, IsWeakPigeonSol(w)`. -/
def PV1WeakPigeonInstance.totalityFormula {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.witBound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the collision condition of `IsSolution` holds. -/
theorem PV1WeakPigeonInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1WeakPigeonInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔
      fstNat w ≤ evalTermPure ρ I.domBound ∧ sndNat w ≤ evalTermPure ρ I.domBound ∧
      fstNat w ≠ sndNat w ∧
      evalTermPure (consEnv (fstNat w) ρ) I.fn = evalTermPure (consEnv (sndNat w) ρ) I.fn := by
  simp only [PV1WeakPigeonInstance.isSolutionForm, evalSharp, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, evalTermPure_substZeroInPlace,
    evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, evalTermPure_weaken, consEnv_zero]

/-- **Choice-Free `PWPP` / `WeakPigeon` Totality (`weakPigeon_total`, `[propext, Quot.sound]`):**
Every `PV1WeakPigeonInstance` admits a collision `u ≠ v ∧ fn(u) = fn(v)` on `[0, 2^(2M))`. -/
theorem weakPigeon_total {ctx : Nat} (I : PV1WeakPigeonInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w := by
  let D := evalTermPure ρ I.domBound
  let C := evalTermPure ρ I.codBound
  have hgap : C + 1 < D + 1 := Nat.lt_succ_of_le (I.codBound_succ_le_domBound ρ)
  obtain ⟨u, hu, v, hv, hne, hfeq⟩ :=
    exists_collision_of_range_lt (f := fun u => evalTermPure (consEnv u ρ) I.fn)
      (n := D + 1) (m := C + 1) hgap (fun u _ => Nat.lt_succ_of_le (I.eval_fn_le ρ u))
  refine ⟨pairNat u v,
    pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.domBound I.domBound
      (by dsimp only [D, evalTermPure] at hu; omega)
      (by dsimp only [D, evalTermPure] at hv; omega),
    ?_⟩
  simp only [fstNat_pairNat, sndNat_pairNat]
  exact ⟨by omega, by omega, hne, hfeq⟩

/-- Package any `PV1WeakPigeonInstance` as a uniform `PV1SearchProblem`. -/
def PV1WeakPigeonInstance.toSearchProblem {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨w, hwB, hsol⟩ := weakPigeon_total I ρ
    refine ⟨w, hwB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ w).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ w` is equivalent to `I.IsSolution ρ w`. -/
theorem PV1WeakPigeonInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1WeakPigeonInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ I.IsSolution ρ w := by
  simp only [PV1SearchProblem.IsSolution, PV1WeakPigeonInstance.toSearchProblem,
    PV1WeakPigeonInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hw, hv⟩
    cases h : evalSharp (consEnv w ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hw, (I.eval_isSolutionForm_iff ρ w).mp h⟩
  · rintro ⟨hw, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ w).mpr hsol]; exact ⟨hw, rfl⟩

/-- Syntactic `PV₁`-encoded Retraction Weak Pigeonhole (`rwPHP`) instance connecting `PWPP`
directly to Jeřábek's `APC₁` (`PNP.PV1BoundedArithmetic`): given `f : [0, 2^M) → [0, 2^(2M))` and
`g : [0, 2^(2M)) → [0, 2^M)`, find `y < 2^(2M)` with `f(g(y)) ≠ y`. -/
structure PV1RWPHPInstance (ctx : Nat) where
  -- Length parameter `a(ρ)` setting `M = |a(ρ)| + 1 ≥ 1`.
  lenParam : PV1Term false ctx
  -- Raw section map `fRaw : [0, 2^M) → [0, 2^(2M))`.
  fRaw : PV1Term false (ctx + 1)
  -- Raw retraction map `gRaw : [0, 2^(2M)) → [0, 2^M)`.
  gRaw : PV1Term false (ctx + 1)

/-- Domain bound `2^(2M) - 1` of a `PV1RWPHPInstance`. -/
def PV1RWPHPInstance.domBound {ctx : Nat} (I : PV1RWPHPInstance ctx) : PV1Term false ctx :=
  ones2LenTerm (s1Term I.lenParam)

/-- Codomain bound `2^M - 1` of a `PV1RWPHPInstance`. -/
def PV1RWPHPInstance.codBound {ctx : Nat} (I : PV1RWPHPInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term I.lenParam)

/-- Feasibility-capped `g(y) = min(gRaw(y), 2^M - 1)`. -/
def PV1RWPHPInstance.gFn {ctx : Nat} (I : PV1RWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.gRaw (I.codBound.rename Fin.succ)

/-- Feasibility-capped `f(x) = min(fRaw(x), 2^(2M) - 1)`. -/
def PV1RWPHPInstance.fFn {ctx : Nat} (I : PV1RWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.fRaw (I.domBound.rename Fin.succ)

/-- Sharply bounded `rwPHP` solution predicate `f(g(y)) ≠ y`. -/
def PV1RWPHPInstance.isSolutionForm {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .neg (.eq (I.fFn.subst (substZeroInPlace I.gFn)) (.var 0))

/-- Semantic `rwPHP` solution predicate. -/
def PV1RWPHPInstance.IsSolution {ctx : Nat} (I : PV1RWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (y : Nat) : Prop :=
  y ≤ evalTermPure ρ I.domBound ∧
  evalTermPure (consEnv (evalTermPure (consEnv y ρ) I.gFn) ρ) I.fFn ≠ y

/-- Underlying `WeakPigeon` instance for `gFn` of a `PV1RWPHPInstance`. -/
def PV1RWPHPInstance.toWeakPigeon {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    PV1WeakPigeonInstance ctx where
  lenParam := I.lenParam
  fRaw := I.gRaw

/-- Choice-free totality of `PV1RWPHPInstance` via collision of `gFn`. -/
theorem rwphp_pv1_total {ctx : Nat} (I : PV1RWPHPInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ y : Nat, I.IsSolution ρ y := by
  obtain ⟨w, _, huD, hvD, hne, hgeq⟩ := weakPigeon_total I.toWeakPigeon ρ
  let u := fstNat w
  let v := sndNat w
  have hg : evalTermPure (consEnv u ρ) I.gFn = evalTermPure (consEnv v ρ) I.gFn := hgeq
  by_cases h1 : evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.gFn) ρ) I.fFn = u
  · refine ⟨v, hvD, fun h2 => hne ?_⟩
    show u = v
    rw [← h1, ← h2, hg]
  · exact ⟨u, huD, h1⟩

/-- Package any `PV1RWPHPInstance` as a uniform `PV1SearchProblem`. -/
def PV1RWPHPInstance.toSearchProblem {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.domBound
  total ρ := by
    obtain ⟨y, hyD, hneq⟩ := rwphp_pv1_total I ρ
    refine ⟨y, hyD, ?_⟩
    rw [evalPV1_sharpToFunc]
    have hsh : evalSharp (consEnv y ρ) I.isSolutionForm = true := by
      simp only [PV1RWPHPInstance.isSolutionForm, evalSharp, Bool.not_eq_true',
        decide_eq_false_iff_not, evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]
      exact hneq
    rw [hsh]; rfl

/-! ### 3.6 `CLS` / `EOPL` (`EndOfPotentialLine`, `PPAD ∩ PLS`) -/

/-- Syntactic `PV₁`-encoded `EndOfPotentialLine` (`EOPL` / `CLS`) instance in parameter context `ctx`:
a directed degree-`≤ 1` line `(pred, succ)` on `[0, bound(ρ)]` equipped with an increasing potential
function `pot(u, ρ)`. -/
structure PV1CLSInstance (ctx : Nat) where
  -- Polynomial upper bound `B(ρ)` on vertices `[0, B(ρ)]`.
  bound : PV1Term false ctx
  -- Raw predecessor pointer term (slot `0` is `u`).
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term (slot `0` is `u`).
  succRaw : PV1Term false (ctx + 1)
  -- Potential function `pot(u, ρ)` intended to strictly increase along directed edges.
  pot : PV1Term false (ctx + 1)

/-- Feasibility-capped predecessor pointer `min(predRaw(u, ρ), bound(ρ))`. -/
def PV1CLSInstance.pred {ctx : Nat} (I : PV1CLSInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.predRaw (I.bound.rename Fin.succ)

/-- Feasibility-capped successor pointer `min(succRaw(u, ρ), bound(ρ))`. -/
def PV1CLSInstance.succ {ctx : Nat} (I : PV1CLSInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.succRaw (I.bound.rename Fin.succ)

/-- `pred` always lands in `[0, bound(ρ)]`. -/
theorem PV1CLSInstance.eval_pred_le {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.pred ≤ evalTermPure ρ I.bound := by
  simp only [PV1CLSInstance.pred, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- `succ` always lands in `[0, bound(ρ)]`. -/
theorem PV1CLSInstance.eval_succ_le {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.succ ≤ evalTermPure ρ I.bound := by
  simp only [PV1CLSInstance.succ, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Sharply bounded predicate `HasOut(u)`: `succ(u) ≠ u ∧ pred(succ(u)) = u`. -/
def PV1CLSInstance.hasOutForm {ctx : Nat} (I : PV1CLSInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.neg (.eq I.succ (.var 0))) (.eq (I.pred.subst (substZeroInPlace I.succ)) (.var 0))

/-- Sharply bounded predicate `HasIn(u)`: `pred(u) ≠ u ∧ succ(pred(u)) = u`. -/
def PV1CLSInstance.hasInForm {ctx : Nat} (I : PV1CLSInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.neg (.eq I.pred (.var 0))) (.eq (I.succ.subst (substZeroInPlace I.pred)) (.var 0))

/-- Semantic `HasOut` predicate for `PV1CLSInstance`. -/
def PV1CLSInstance.HasOut {ctx : Nat} (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  let v := evalTermPure (consEnv u ρ) I.succ
  v ≠ u ∧ evalTermPure (consEnv v ρ) I.pred = u

/-- Semantic `HasIn` predicate for `PV1CLSInstance`. -/
def PV1CLSInstance.HasIn {ctx : Nat} (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  let v := evalTermPure (consEnv u ρ) I.pred
  v ≠ u ∧ evalTermPure (consEnv v ρ) I.succ = u

/-- Evaluation of `PV1CLSInstance.hasOutForm` matches `HasOut`. -/
theorem PV1CLSInstance.eval_hasOutForm_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.hasOutForm = true ↔ I.HasOut ρ u := by
  simp only [PV1CLSInstance.hasOutForm, PV1CLSInstance.HasOut, evalSharp,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]

/-- Evaluation of `PV1CLSInstance.hasInForm` matches `HasIn`. -/
theorem PV1CLSInstance.eval_hasInForm_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.hasInForm = true ↔ I.HasIn ρ u := by
  simp only [PV1CLSInstance.hasInForm, PV1CLSInstance.HasIn, evalSharp,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]

/-- Sharply bounded predicate expressing potential violation `HasOut(u) ∧ pot(succ(u)) ≤ pot(u)`. -/
def PV1CLSInstance.potViolationForm {ctx : Nat} (I : PV1CLSInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .conj I.hasOutForm (.le (I.pot.subst (substZeroInPlace I.succ)) I.pot)

/-- Semantic potential violation predicate at vertex `u`. -/
def PV1CLSInstance.PotViolation {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  I.HasOut ρ u ∧
  evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.succ) ρ) I.pot ≤
    evalTermPure (consEnv u ρ) I.pot

/-- Evaluation of `potViolationForm` matches `PotViolation`. -/
theorem PV1CLSInstance.eval_potViolationForm_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.potViolationForm = true ↔ I.PotViolation ρ u := by
  simp only [PV1CLSInstance.potViolationForm, PV1CLSInstance.PotViolation, evalSharp,
    Bool.and_eq_true, decide_eq_true_eq, evalTermPure_substZeroInPlace, I.eval_hasOutForm_iff]

/-- Sharply bounded `EOPL` (`CLS`) solution predicate at vertex `u` (slot `0`):
(0) `u = 0` is not a proper source, OR
(1) `u ≠ 0` is a sink (`HasIn u ∧ ¬ HasOut u`), OR
(2) `u` witnesses a potential violation (`HasOut u ∧ pot(succ(u)) ≤ pot(u)`), OR
(3) `u ≠ 0` is a second source (`HasOut u ∧ ¬ HasIn u`). -/
def PV1CLSInstance.isSolutionForm {ctx : Nat} (I : PV1CLSInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .disj
    (.conj (.eq (.var 0) zeroTerm) (.disj (.neg I.hasOutForm) I.hasInForm))
    (.disj I.potViolationForm
      (.conj (.neg (.eq (.var 0) zeroTerm))
        (.disj (.conj I.hasInForm (.neg I.hasOutForm)) (.conj I.hasOutForm (.neg I.hasInForm)))))

/-- Semantic `EOPL` (`CLS`) solution predicate at vertex `u`. -/
def PV1CLSInstance.IsSolution {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧
  ((u = 0 ∧ (¬ I.HasOut ρ 0 ∨ I.HasIn ρ 0)) ∨
   I.PotViolation ρ u ∨
   (u ≠ 0 ∧ ((I.HasIn ρ u ∧ ¬ I.HasOut ρ u) ∨ (I.HasOut ρ u ∧ ¬ I.HasIn ρ u))))

/-- `Σᵇ₁` totality sentence `∃ u ≤ I.bound, IsEOPLSol(u)`. -/
def PV1CLSInstance.totalityFormula {ctx : Nat} (I : PV1CLSInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.bound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the witness condition of `IsSolution` holds. -/
theorem PV1CLSInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔
      (u = 0 ∧ (¬ I.HasOut ρ 0 ∨ I.HasIn ρ 0)) ∨
      I.PotViolation ρ u ∨
      (u ≠ 0 ∧ ((I.HasIn ρ u ∧ ¬ I.HasOut ρ u) ∨ (I.HasOut ρ u ∧ ¬ I.HasIn ρ u))) := by
  simp only [PV1CLSInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne]
  simp only [decide_eq_true_eq, I.eval_hasOutForm_iff, I.eval_hasInForm_iff,
    I.eval_potViolationForm_iff]
  simp only [evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
  constructor
  · rintro (⟨rfl, h0⟩ | hp | ⟨hne, h⟩)
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨hne, h⟩)
  · rintro (⟨rfl, h0⟩ | hp | ⟨hne, h⟩)
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨hne, h⟩)

/-- Underlying pruned `EndOfLine` instance of a `PV1CLSInstance`: keeps only edges along which `pot`
strictly increases (`pot(u) < pot(succ(u))`). -/
def PV1CLSInstance.toEndOfLine {ctx : Nat} (I : PV1CLSInstance ctx) :
    PV1EndOfLineInstance ctx where
  bound := I.bound
  predRaw :=
    let potPred := I.pot.subst (substZeroInPlace I.pred)
    let keepIn : PV1SharpFormula (ctx + 1) :=
      .conj I.hasInForm (.le (succTerm potPred) I.pot)
    condSharp keepIn I.pred (.var 0)
  succRaw :=
    let potSucc := I.pot.subst (substZeroInPlace I.succ)
    let keepOut : PV1SharpFormula (ctx + 1) :=
      .conj I.hasOutForm (.le (succTerm I.pot) potSucc)
    condSharp keepOut I.succ (.var 0)

/-- Characterization of `HasOut` on the pruned `EndOfLine` graph `I.toEndOfLine`. -/
theorem PV1CLSInstance.toEndOfLine_hasOut_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) (hu : u ≤ evalTermPure ρ I.bound) :
    I.toEndOfLine.HasOut ρ u ↔
      I.HasOut ρ u ∧
      evalTermPure (consEnv u ρ) I.pot <
        evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.succ) ρ) I.pot := by
  have hsucc : evalTermPure (consEnv u ρ) I.toEndOfLine.succ =
      if evalSharp (consEnv u ρ) (.conj I.hasOutForm
          (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true
      then evalTermPure (consEnv u ρ) I.succ else u := by
    simp only [PV1EndOfLineInstance.succ, PV1CLSInstance.toEndOfLine, evalTermPure_minTerm,
      evalTermPure_weaken, evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
    split
    · exact Nat.min_eq_left (I.eval_succ_le ρ u)
    · exact Nat.min_eq_left hu
  have hpredAt : ∀ v ≤ evalTermPure ρ I.bound,
      evalTermPure (consEnv v ρ) I.toEndOfLine.pred =
        if evalSharp (consEnv v ρ) (.conj I.hasInForm
            (.le (succTerm (I.pot.subst (substZeroInPlace I.pred))) I.pot)) = true
        then evalTermPure (consEnv v ρ) I.pred else v := by
    intro v hv
    simp only [PV1EndOfLineInstance.pred, PV1CLSInstance.toEndOfLine, evalTermPure_minTerm,
      evalTermPure_weaken, evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
    split
    · exact Nat.min_eq_left (I.eval_pred_le ρ v)
    · exact Nat.min_eq_left hv
  simp only [PV1EndOfLineInstance.HasOut, hsucc]
  constructor
  · intro ⟨hne, _⟩
    by_cases hc : evalSharp (consEnv u ρ) (.conj I.hasOutForm
        (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true
    · simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasOutForm_iff] at hc
      exact ⟨hc.1, by omega⟩
    · simp only [hc, ↓reduceIte] at hne
      exact absurd rfl hne
  · rintro ⟨hout, hlt⟩
    have hc : evalSharp (consEnv u ρ) (.conj I.hasOutForm
        (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasOutForm_iff]
      exact ⟨hout, by omega⟩
    simp only [hc, ↓reduceIte]
    refine ⟨hout.1, ?_⟩
    let v := evalTermPure (consEnv u ρ) I.succ
    have hv : v ≤ evalTermPure ρ I.bound := I.eval_succ_le ρ u
    rw [hpredAt v hv]
    have hcin : evalSharp (consEnv v ρ) (.conj I.hasInForm
        (.le (succTerm (I.pot.subst (substZeroInPlace I.pred))) I.pot)) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasInForm_iff]
      refine ⟨⟨by rw [hout.2]; exact hout.1.symm, by rw [hout.2]⟩, ?_⟩
      dsimp only [v]; rw [hout.2]; omega
    simp only [hcin, ↓reduceIte]
    exact hout.2

/-- Characterization of `HasIn` on the pruned `EndOfLine` graph `I.toEndOfLine`. -/
theorem PV1CLSInstance.toEndOfLine_hasIn_iff {ctx : Nat} (I : PV1CLSInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) (hu : u ≤ evalTermPure ρ I.bound) :
    I.toEndOfLine.HasIn ρ u ↔
      I.HasIn ρ u ∧
      evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.pot <
        evalTermPure (consEnv u ρ) I.pot := by
  have hpred : evalTermPure (consEnv u ρ) I.toEndOfLine.pred =
      if evalSharp (consEnv u ρ) (.conj I.hasInForm
          (.le (succTerm (I.pot.subst (substZeroInPlace I.pred))) I.pot)) = true
      then evalTermPure (consEnv u ρ) I.pred else u := by
    simp only [PV1EndOfLineInstance.pred, PV1CLSInstance.toEndOfLine, evalTermPure_minTerm,
      evalTermPure_weaken, evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
    split
    · exact Nat.min_eq_left (I.eval_pred_le ρ u)
    · exact Nat.min_eq_left hu
  have hsuccAt : ∀ v ≤ evalTermPure ρ I.bound,
      evalTermPure (consEnv v ρ) I.toEndOfLine.succ =
        if evalSharp (consEnv v ρ) (.conj I.hasOutForm
            (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true
        then evalTermPure (consEnv v ρ) I.succ else v := by
    intro v hv
    simp only [PV1EndOfLineInstance.succ, PV1CLSInstance.toEndOfLine, evalTermPure_minTerm,
      evalTermPure_weaken, evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
    split
    · exact Nat.min_eq_left (I.eval_succ_le ρ v)
    · exact Nat.min_eq_left hv
  simp only [PV1EndOfLineInstance.HasIn, hpred]
  constructor
  · intro ⟨hne, _⟩
    by_cases hc : evalSharp (consEnv u ρ) (.conj I.hasInForm
        (.le (succTerm (I.pot.subst (substZeroInPlace I.pred))) I.pot)) = true
    · simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasInForm_iff] at hc
      exact ⟨hc.1, by omega⟩
    · simp only [hc, ↓reduceIte] at hne
      exact absurd rfl hne
  · rintro ⟨hin, hlt⟩
    have hc : evalSharp (consEnv u ρ) (.conj I.hasInForm
        (.le (succTerm (I.pot.subst (substZeroInPlace I.pred))) I.pot)) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasInForm_iff]
      exact ⟨hin, by omega⟩
    simp only [hc, ↓reduceIte]
    refine ⟨hin.1, ?_⟩
    let v := evalTermPure (consEnv u ρ) I.pred
    have hv : v ≤ evalTermPure ρ I.bound := I.eval_pred_le ρ u
    rw [hsuccAt v hv]
    have hcout : evalSharp (consEnv v ρ) (.conj I.hasOutForm
        (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
        evalTermPure_substZeroInPlace, I.eval_hasOutForm_iff]
      refine ⟨⟨by rw [hin.2]; exact hin.1.symm, by rw [hin.2]⟩, ?_⟩
      dsimp only [v]; rw [hin.2]; omega
    simp only [hcout, ↓reduceIte]
    exact hin.2

/-- **Choice-Free `CLS` / `EOPL` Totality (`eopl_total`, `[propext, Quot.sound]`):**
Every `PV1CLSInstance` admits a valid `EOPL` solution `u ≤ I.bound(ρ)` on every input `ρ`. -/
theorem eopl_total {ctx : Nat} (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  obtain ⟨u, huB, hsol⟩ := endOfLine_total I.toEndOfLine ρ
  have houtIff := I.toEndOfLine_hasOut_iff ρ u huB
  have hinIff := I.toEndOfLine_hasIn_iff ρ u huB
  rcases hsol with ⟨rfl, hnotOut | hin0⟩ | ⟨hne, ⟨hin, hnotOut⟩ | ⟨hout, hnotIn⟩⟩
  · cases hO0 : evalSharp (consEnv 0 ρ) I.hasOutForm with
    | true =>
      have ho : I.HasOut ρ 0 := (I.eval_hasOutForm_iff ρ 0).mp hO0
      refine ⟨0, huB, Or.inr (Or.inl ⟨ho, ?_⟩)⟩
      exact Nat.le_of_not_lt fun hlt => hnotOut (houtIff.mpr ⟨ho, hlt⟩)
    | false =>
      exact ⟨0, huB, Or.inl ⟨rfl, Or.inl fun ho => by
        rw [(I.eval_hasOutForm_iff ρ 0).mpr ho] at hO0; cases hO0⟩⟩
  · exact ⟨0, huB, Or.inl ⟨rfl, Or.inr (hinIff.mp hin0).1⟩⟩
  · have hin' := (hinIff.mp hin).1
    cases hOu : evalSharp (consEnv u ρ) I.hasOutForm with
    | true =>
      have ho : I.HasOut ρ u := (I.eval_hasOutForm_iff ρ u).mp hOu
      refine ⟨u, huB, Or.inr (Or.inl ⟨ho, ?_⟩)⟩
      exact Nat.le_of_not_lt fun hlt => hnotOut (houtIff.mpr ⟨ho, hlt⟩)
    | false =>
      exact ⟨u, huB, Or.inr (Or.inr ⟨hne, Or.inl ⟨hin', fun ho => by
        rw [(I.eval_hasOutForm_iff ρ u).mpr ho] at hOu; cases hOu⟩⟩)⟩
  · have hout' := (houtIff.mp hout).1
    cases hIu : evalSharp (consEnv u ρ) I.hasInForm with
    | true =>
      have hi : I.HasIn ρ u := (I.eval_hasInForm_iff ρ u).mp hIu
      let v := evalTermPure (consEnv u ρ) I.pred
      have hvB : v ≤ evalTermPure ρ I.bound := I.eval_pred_le ρ u
      have hvOut : I.HasOut ρ v := ⟨by rw [hi.2]; exact hi.1.symm, by rw [hi.2]⟩
      refine ⟨v, hvB, Or.inr (Or.inl ⟨hvOut, ?_⟩)⟩
      dsimp only [v]; rw [hi.2]
      exact Nat.le_of_not_lt fun hlt => hnotIn (hinIff.mpr ⟨hi, hlt⟩)
    | false =>
      exact ⟨u, huB, Or.inr (Or.inr ⟨hne, Or.inr ⟨hout', fun hi => by
        rw [(I.eval_hasInForm_iff ρ u).mpr hi] at hIu; cases hIu⟩⟩)⟩

/-- Package any `PV1CLSInstance` as a uniform `PV1SearchProblem`. -/
def PV1CLSInstance.toSearchProblem {ctx : Nat} (I : PV1CLSInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.bound
  total ρ := by
    obtain ⟨u, huB, hsol⟩ := eopl_total I ρ
    refine ⟨u, huB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ u).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ u` is equivalent to `I.IsSolution ρ u`. -/
theorem PV1CLSInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u := by
  simp only [PV1SearchProblem.IsSolution, PV1CLSInstance.toSearchProblem,
    PV1CLSInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hu, hv⟩
    cases h : evalSharp (consEnv u ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hu, (I.eval_isSolutionForm_iff ρ u).mp h⟩
  · rintro ⟨hu, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ u).mpr hsol]; exact ⟨hu, rfl⟩

/-! ## Section 4: Complete Syntactic Inclusion Lattice (`ManyOneReduces` with Explicit `PV₁` Reductions) -/

/-! ### 4.1 `PWPP ≤_m PPP` (`pwpp_reduces_to_ppp`) & `rwPHP ≤_m PWPP` (`rwphp_reduces_to_pwpp`) -/

/-- `Pigeon` instance simulating `WeakPigeon` via `g(u) = f(u) + 1 ∈ [1, 2^(2M) - 1]`. -/
def PV1WeakPigeonInstance.toPigeon {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    PV1PigeonInstance ctx where
  bound := I.domBound
  fRaw := succTerm I.fn

/-- **Syntactic Inclusion 1 (`pwpp_reduces_to_ppp`, `PWPP ⊆ PPP`):**
Every `PV1WeakPigeonInstance` many-one reduces in `PV₁` to its `PV1PigeonInstance` `I.toPigeon`. -/
def pwpp_reduces_to_ppp {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toPigeon.toSearchProblem_isSolution_iff] at hw
    rw [I.toSearchProblem_isSolution_iff]
    show I.IsSolution ρ w
    have hfn : ∀ x, evalTermPure (consEnv x ρ) I.toPigeon.fn =
        evalTermPure (consEnv x ρ) I.fn + 1 := fun x => by
      simp only [PV1PigeonInstance.fn, PV1WeakPigeonInstance.toPigeon, evalTermPure_minTerm,
        evalTermPure_succTerm, evalTermPure_weaken]
      exact Nat.min_eq_left (Nat.le_trans (Nat.add_le_add_right (I.eval_fn_le ρ x) 1)
        (I.codBound_succ_le_domBound ρ))
    rcases hw with ⟨hwB, huD, h0 | ⟨hvD, hne, hfeq⟩⟩
    · rw [hfn] at h0; omega
    · rw [hfn, hfn] at hfeq
      exact ⟨hwB, huD, hvD, hne, by omega⟩

/-- **Bridge to `APC₁` / `rwPHP` (`rwphp_reduces_to_pwpp`):**
Every `PV1RWPHPInstance` many-one reduces in `PV₁` to `WeakPigeon` (`PWPP`). -/
def rwphp_reduces_to_pwpp {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toWeakPigeon.toSearchProblem where
  instMap i := .proj i
  witMap :=
    let u := fstTerm (.var 0)
    let v := sndTerm (.var 0)
    let fgu := I.fFn.subst (substZeroInPlace (I.gFn.subst (substZeroInPlace u)))
    (condSharp (.eq fgu u) v u).toFunc
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toWeakPigeon.toSearchProblem_isSolution_iff] at hw
    rcases hw with ⟨_, huD, hvD, hne, hgeq⟩
    let u := fstNat w
    let v := sndNat w
    have hval : evalPV1Pure
        (condSharp (.eq (I.fFn.subst (substZeroInPlace (I.gFn.subst (substZeroInPlace (fstTerm (.var 0))))))
          (fstTerm (.var 0))) (sndTerm (.var 0)) (fstTerm (.var 0))).toFunc (consEnv w ρ) =
        if evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.gFn) ρ) I.fFn = u then v else u := by
      rw [evalPV1Pure_toFunc]
      simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_substZeroInPlace,
        evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, u, v]
    simp only [PV1SearchProblem.IsSolution, PV1RWPHPInstance.toSearchProblem, evalPV1_sharpToFunc,
      hval]
    by_cases h1 : evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.gFn) ρ) I.fFn = u
    · simp only [h1, ↓reduceIte]
      refine ⟨hvD, ?_⟩
      have hne2 : evalTermPure (consEnv (evalTermPure (consEnv v ρ) I.gFn) ρ) I.fFn ≠ v := by
        intro h2
        apply hne
        show u = v
        rw [← h1, ← h2]
        exact congrArg (fun t => evalTermPure (consEnv t ρ) I.fFn) hgeq
      have hsh : evalSharp (consEnv v ρ) I.isSolutionForm = true := by
        simp only [PV1RWPHPInstance.isSolutionForm, evalSharp, Bool.not_eq_true',
          evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]
        simp only [decide_eq_false_iff_not]
        exact hne2
      rw [hsh]; rfl
    · simp only [h1, ↓reduceIte]
      refine ⟨huD, ?_⟩
      have hsh : evalSharp (consEnv u ρ) I.isSolutionForm = true := by
        simp only [PV1RWPHPInstance.isSolutionForm, evalSharp, Bool.not_eq_true',
          evalTermPure_substZeroInPlace, evalTermPure_var, consEnv_zero]
        simp only [decide_eq_false_iff_not]
        exact h1
      rw [hsh]; rfl

/-! ### 4.2 `PPAD ≤_m PPA` (`ppad_reduces_to_ppa`) -/

/-- Papadimitriou (1994) vertex-doubling `Lonely` instance for an `EndOfLine` instance `I`:
each vertex `v ∈ [0, B]` splits into `2v` (`in`-port) and `2v + 1` (`out`-port).
- `mate(2v) = if hasIn v then 2 * pred(v) + 1 else if v = 0 then 0 else 2v + 1`
- `mate(2v + 1) = if hasOut v then 2 * succ(v) else if v = 0 then 1 else 2v`. -/
def PV1EndOfLineInstance.toLonely {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1LonelyInstance ctx where
  halfBound := I.bound
  mateRaw :=
    let v := halfTerm (.var 0)
    let isEven : PV1SharpFormula (ctx + 1) := .eq (s0Term v) (.var 0)
    let hasInV := I.hasInForm.subst (substZeroInPlace v)
    let hasOutV := I.hasOutForm.subst (substZeroInPlace v)
    let predV := I.pred.subst (substZeroInPlace v)
    let succV := I.succ.subst (substZeroInPlace v)
    condSharp isEven
      (condSharp hasInV (s1Term predV) (condSharp (.eq v zeroTerm) zeroTerm (s1Term v)))
      (condSharp hasOutV (s0Term succV) (condSharp (.eq v zeroTerm) oneTerm (s0Term v)))

/-- Exact evaluation of `I.toLonely.mate` on an even vertex `2v` (`v ≤ B`). -/
private theorem toLonely_mate_even {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) (hv : v ≤ evalTermPure ρ I.bound) :
    evalTermPure (consEnv (2 * v) ρ) I.toLonely.mate =
      if evalSharp (consEnv v ρ) I.hasInForm = true then
        2 * evalTermPure (consEnv v ρ) I.pred + 1
      else if v = 0 then 0 else 2 * v + 1 := by
  have hdiv : 2 * v / 2 = v := Nat.mul_div_right v Nat.zero_lt_two
  simp only [PV1LonelyInstance.mate, PV1LonelyInstance.bound, PV1EndOfLineInstance.toLonely,
    evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_s1Term, evalTermPure_condSharp,
    evalSharp, decide_eq_true_eq, evalTermPure_s0Term, evalTermPure_halfTerm, evalTermPure_var,
    evalTermPure_zeroTerm, evalTermPure_substZeroInPlace, consEnv_zero, hdiv, ↓reduceIte,
    evalSharp_substZeroInPlace]
  cases h : evalSharp (consEnv v ρ) I.hasInForm with
  | true =>
      simp only [↓reduceIte]
      have hle := I.eval_pred_le ρ v
      exact Nat.min_eq_left (by omega)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> exact Nat.min_eq_left (by omega)

/-- Exact evaluation of `I.toLonely.mate` on an odd vertex `2v + 1` (`v ≤ B`). -/
private theorem toLonely_mate_odd {ctx : Nat} (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (v : Nat) (hv : v ≤ evalTermPure ρ I.bound) :
    evalTermPure (consEnv (2 * v + 1) ρ) I.toLonely.mate =
      if evalSharp (consEnv v ρ) I.hasOutForm = true then
        2 * evalTermPure (consEnv v ρ) I.succ
      else if v = 0 then 1 else 2 * v := by
  have hdiv : (2 * v + 1) / 2 = v := by omega
  have hne : 2 * v ≠ 2 * v + 1 := by omega
  simp only [PV1LonelyInstance.mate, PV1LonelyInstance.bound, PV1EndOfLineInstance.toLonely,
    evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_s1Term, evalTermPure_condSharp,
    evalSharp, decide_eq_true_eq, evalTermPure_s0Term, evalTermPure_halfTerm, evalTermPure_var,
    evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_substZeroInPlace, consEnv_zero,
    hdiv, hne, decide_false, Bool.false_eq_true, ↓reduceIte, evalSharp_substZeroInPlace]
  cases h : evalSharp (consEnv v ρ) I.hasOutForm with
  | true =>
      simp only [↓reduceIte]
      have hle := I.eval_succ_le ρ v
      exact Nat.min_eq_left (by omega)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> exact Nat.min_eq_left (by omega)

/-- **Syntactic Inclusion 2 (`ppad_reduces_to_ppa`, `PPAD ⊆ PPA`):**
Every `PV1EndOfLineInstance` many-one reduces in `PV₁` to its vertex-doubled `PV1LonelyInstance`
`I.toLonely`, forgetting edge orientations so every directed source/sink becomes an undirected
lonely vertex. -/
def ppad_reduces_to_ppa {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toLonely.toSearchProblem where
  instMap i := .proj i
  witMap :=
    let badZero : PV1SharpFormula (ctx + 1) :=
      .disj (.neg (I.hasOutForm.subst (substZeroInPlace zeroTerm)))
        (I.hasInForm.subst (substZeroInPlace zeroTerm))
    (condSharp badZero zeroTerm (halfTerm (.var 0))).toFunc
  sound ρ u hu := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toLonely.toSearchProblem_isSolution_iff] at hu
    rw [I.toSearchProblem_isSolution_iff]
    have hwit : evalPV1Pure
        (condSharp (.disj (.neg (I.hasOutForm.subst (substZeroInPlace zeroTerm)))
          (I.hasInForm.subst (substZeroInPlace zeroTerm))) zeroTerm (halfTerm (.var 0))).toFunc
        (consEnv u ρ) =
        if (!evalSharp (consEnv 0 ρ) I.hasOutForm || evalSharp (consEnv 0 ρ) I.hasInForm) = true
        then 0 else u / 2 := by
      rw [evalPV1Pure_toFunc]
      simp only [evalTermPure_condSharp, evalSharp, evalSharp_substZeroInPlace,
        evalTermPure_zeroTerm, evalTermPure_halfTerm, evalTermPure_var, consEnv_zero]
    rw [hwit]
    cases h0 : (!evalSharp (consEnv 0 ρ) I.hasOutForm || evalSharp (consEnv 0 ρ) I.hasInForm) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨Nat.zero_le _, Or.inl ⟨rfl, ?_⟩⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h0
      rcases h0 with hOut | hIn
      · exact Or.inl fun h => hOut ((I.eval_hasOutForm_iff ρ 0).mpr h)
      · exact Or.inr ((I.eval_hasInForm_iff ρ 0).mp hIn)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOut0 : evalSharp (consEnv 0 ρ) I.hasOutForm = true := by
        cases h : evalSharp (consEnv 0 ρ) I.hasOutForm <;> simp_all
      have hIn0 : evalSharp (consEnv 0 ρ) I.hasInForm = false := by
        cases h : evalSharp (consEnv 0 ρ) I.hasInForm <;> simp_all
      rcases hu with ⟨huB, ⟨rfl, hM0⟩ | ⟨hne0, hNotM⟩⟩
      · -- `u = 0` cannot be matched when `¬ HasIn 0`
        exfalso
        have hm0 : evalTermPure (consEnv 0 ρ) I.toLonely.mate = 0 := by
          have := toLonely_mate_even I ρ 0 (Nat.zero_le _)
          simpa only [Nat.mul_zero, hIn0, Bool.false_eq_true, ↓reduceIte] using this
        exact hM0.1 hm0
      · -- `u ≠ 0` and `u` is lonely; let `v = u / 2`
        have hvB : u / 2 ≤ evalTermPure ρ I.bound := by
          simp only [PV1LonelyInstance.bound, PV1EndOfLineInstance.toLonely, evalTermPure_s1Term] at huB
          omega
        set v := u / 2
        refine ⟨hvB, ?_⟩
        by_cases hv0 : v = 0
        · -- Then `u = 1 = 2 * 0 + 1`, which is matched with `2 * succ(0)`!
          exfalso
          have hu1 : u = 1 := by omega
          subst hu1
          have hm1 : evalTermPure (consEnv 1 ρ) I.toLonely.mate =
              2 * evalTermPure (consEnv 0 ρ) I.succ := by
            have := toLonely_mate_odd I ρ 0 (Nat.zero_le _)
            simpa only [Nat.mul_zero, Nat.zero_add, hOut0, ↓reduceIte] using this
          have hout0' : I.HasOut ρ 0 := (I.eval_hasOutForm_iff ρ 0).mp hOut0
          let w := evalTermPure (consEnv 0 ρ) I.succ
          have hwIn : evalSharp (consEnv w ρ) I.hasInForm = true :=
            (I.eval_hasInForm_iff ρ w).mpr ⟨by rw [hout0'.2]; exact hout0'.1.symm, by rw [hout0'.2]⟩
          have hmw : evalTermPure (consEnv (2 * w) ρ) I.toLonely.mate = 1 := by
            rw [toLonely_mate_even I ρ w (I.eval_succ_le ρ 0), hwIn]
            simp only [↓reduceIte]; dsimp only [w]; rw [hout0'.2]
          exact hNotM ⟨by rw [hm1]; omega, by rw [hm1]; exact hmw⟩
        · -- `v ≠ 0`: check parity of `u`
          refine Or.inr ⟨hv0, ?_⟩
          by_cases heven : u % 2 = 0
          · have huv : u = 2 * v := by omega
            rw [huv] at hNotM
            cases hIv : evalSharp (consEnv v ρ) I.hasInForm with
            | true =>
                -- If `HasIn v`, then `2v` is matched with `2 * pred(v) + 1`, contradicting `hNotM`
                exfalso
                have hinV : I.HasIn ρ v := (I.eval_hasInForm_iff ρ v).mp hIv
                let p := evalTermPure (consEnv v ρ) I.pred
                have hpOut : evalSharp (consEnv p ρ) I.hasOutForm = true :=
                  (I.eval_hasOutForm_iff ρ p).mpr ⟨by rw [hinV.2]; exact hinV.1.symm, by rw [hinV.2]⟩
                have hm2v : evalTermPure (consEnv (2 * v) ρ) I.toLonely.mate = 2 * p + 1 := by
                  rw [toLonely_mate_even I ρ v hvB, hIv]; rfl
                have hmp : evalTermPure (consEnv (2 * p + 1) ρ) I.toLonely.mate = 2 * v := by
                  rw [toLonely_mate_odd I ρ p (I.eval_pred_le ρ v), hpOut]
                  simp only [↓reduceIte]; dsimp only [p]; rw [hinV.2]
                exact hNotM ⟨by rw [hm2v]; omega, by rw [hm2v]; exact hmp⟩
            | false =>
                -- `¬ HasIn v`; if `¬ HasOut v`, then `2v` and `2v+1` match each other!
                cases hOv : evalSharp (consEnv v ρ) I.hasOutForm with
                | false =>
                    exfalso
                    have hm2v : evalTermPure (consEnv (2 * v) ρ) I.toLonely.mate = 2 * v + 1 := by
                      rw [toLonely_mate_even I ρ v hvB, hIv]
                      simp only [Bool.false_eq_true, ↓reduceIte, hv0]
                    have hm2v1 : evalTermPure (consEnv (2 * v + 1) ρ) I.toLonely.mate = 2 * v := by
                      rw [toLonely_mate_odd I ρ v hvB, hOv]
                      simp only [Bool.false_eq_true, ↓reduceIte, hv0]
                    exact hNotM ⟨by rw [hm2v]; omega, by rw [hm2v]; exact hm2v1⟩
                | true =>
                    right
                    exact ⟨(I.eval_hasOutForm_iff ρ v).mp hOv,
                      fun h => by rw [(I.eval_hasInForm_iff ρ v).mpr h] at hIv; cases hIv⟩
          · have huv : u = 2 * v + 1 := by omega
            rw [huv] at hNotM
            cases hOv : evalSharp (consEnv v ρ) I.hasOutForm with
            | true =>
                -- If `HasOut v`, `2v + 1` is matched with `2 * succ(v)`, contradicting `hNotM`
                exfalso
                have houtV : I.HasOut ρ v := (I.eval_hasOutForm_iff ρ v).mp hOv
                let s := evalTermPure (consEnv v ρ) I.succ
                have hsIn : evalSharp (consEnv s ρ) I.hasInForm = true :=
                  (I.eval_hasInForm_iff ρ s).mpr ⟨by rw [houtV.2]; exact houtV.1.symm, by rw [houtV.2]⟩
                have hm2v1 : evalTermPure (consEnv (2 * v + 1) ρ) I.toLonely.mate = 2 * s := by
                  rw [toLonely_mate_odd I ρ v hvB, hOv]; rfl
                have hms : evalTermPure (consEnv (2 * s) ρ) I.toLonely.mate = 2 * v + 1 := by
                  rw [toLonely_mate_even I ρ s (I.eval_succ_le ρ v), hsIn]
                  simp only [↓reduceIte]; dsimp only [s]; rw [houtV.2]
                exact hNotM ⟨by rw [hm2v1]; omega, by rw [hm2v1]; exact hms⟩
            | false =>
                cases hIv : evalSharp (consEnv v ρ) I.hasInForm with
                | false =>
                    exfalso
                    have hm2v1 : evalTermPure (consEnv (2 * v + 1) ρ) I.toLonely.mate = 2 * v := by
                      rw [toLonely_mate_odd I ρ v hvB, hOv]
                      simp only [Bool.false_eq_true, ↓reduceIte, hv0]
                    have hm2v : evalTermPure (consEnv (2 * v) ρ) I.toLonely.mate = 2 * v + 1 := by
                      rw [toLonely_mate_even I ρ v hvB, hIv]
                      simp only [Bool.false_eq_true, ↓reduceIte, hv0]
                    exact hNotM ⟨by rw [hm2v1]; omega, by rw [hm2v1]; exact hm2v⟩
                | true =>
                    left
                    exact ⟨(I.eval_hasInForm_iff ρ v).mp hIv,
                      fun h => by rw [(I.eval_hasOutForm_iff ρ v).mpr h] at hOv; cases hOv⟩

/-! ### 4.3 `PPAD ≤_m PPP` (`ppad_reduces_to_ppp`) -/

/-- `Pigeon` instance simulating `EndOfLine` via `f(u) = if HasOut(u) then succ(u) else u`:
when `0` is a proper source, `f` never hits `0`, and any collision `f(u) = f(v)` identifies a sink! -/
def PV1EndOfLineInstance.toPigeon {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1PigeonInstance ctx where
  bound := I.bound
  fRaw := condSharp I.hasOutForm I.succ (.var 0)

/-- **Syntactic Inclusion 3 (`ppad_reduces_to_ppp`, `PPAD ⊆ PPP`):**
Every `PV1EndOfLineInstance` many-one reduces in `PV₁` to its `PV1PigeonInstance` `I.toPigeon`. -/
def ppad_reduces_to_ppp {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem where
  instMap i := .proj i
  witMap :=
    let u := fstTerm (.var 0)
    let v := sndTerm (.var 0)
    let badZero : PV1SharpFormula (ctx + 1) :=
      .disj (.neg (I.hasOutForm.subst (substZeroInPlace zeroTerm)))
        (I.hasInForm.subst (substZeroInPlace zeroTerm))
    let hasOutU := I.hasOutForm.subst (substZeroInPlace u)
    (condSharp badZero zeroTerm (condSharp hasOutU v u)).toFunc
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toPigeon.toSearchProblem_isSolution_iff] at hw
    rw [I.toSearchProblem_isSolution_iff]
    let u := fstNat w
    let v := sndNat w
    have hwit : evalPV1Pure
        (condSharp (.disj (.neg (I.hasOutForm.subst (substZeroInPlace zeroTerm)))
          (I.hasInForm.subst (substZeroInPlace zeroTerm))) zeroTerm
          (condSharp (I.hasOutForm.subst (substZeroInPlace (fstTerm (.var 0))))
            (sndTerm (.var 0)) (fstTerm (.var 0)))).toFunc (consEnv w ρ) =
        if (!evalSharp (consEnv 0 ρ) I.hasOutForm || evalSharp (consEnv 0 ρ) I.hasInForm) = true
        then 0
        else if evalSharp (consEnv u ρ) I.hasOutForm = true then v else u := by
      rw [evalPV1Pure_toFunc]
      simp only [evalTermPure_condSharp, evalSharp, evalSharp_substZeroInPlace,
        evalTermPure_zeroTerm, evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var,
        consEnv_zero, u, v]
    rw [hwit]
    cases h0 : (!evalSharp (consEnv 0 ρ) I.hasOutForm || evalSharp (consEnv 0 ρ) I.hasInForm) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨Nat.zero_le _, Or.inl ⟨rfl, ?_⟩⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h0
      rcases h0 with hOut | hIn
      · exact Or.inl fun h => hOut ((I.eval_hasOutForm_iff ρ 0).mpr h)
      · exact Or.inr ((I.eval_hasInForm_iff ρ 0).mp hIn)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOut0 : I.HasOut ρ 0 := (I.eval_hasOutForm_iff ρ 0).mp (by
        cases h : evalSharp (consEnv 0 ρ) I.hasOutForm <;> simp_all)
      have hNotIn0 : ¬ I.HasIn ρ 0 := fun hi => by
        have ht := (I.eval_hasInForm_iff ρ 0).mpr hi; simp_all
      have hfn : ∀ x ≤ evalTermPure ρ I.bound,
          evalTermPure (consEnv x ρ) I.toPigeon.fn =
            if evalSharp (consEnv x ρ) I.hasOutForm = true then
              evalTermPure (consEnv x ρ) I.succ
            else x := fun x hx => by
        simp only [PV1PigeonInstance.fn, PV1EndOfLineInstance.toPigeon, evalTermPure_minTerm,
          evalTermPure_weaken, evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
        split
        · exact Nat.min_eq_left (I.eval_succ_le ρ x)
        · exact Nat.min_eq_left hx
      rcases hw with ⟨_, huB, hf0 | ⟨hvB, hne, hfeq⟩⟩
      · -- `fn(u) = 0` is impossible when `HasOut 0 ∧ ¬ HasIn 0`
        exfalso
        rw [hfn u huB] at hf0
        cases hOu : evalSharp (consEnv u ρ) I.hasOutForm with
        | true =>
            simp only [hOu, ↓reduceIte] at hf0
            have houtU : I.HasOut ρ u := (I.eval_hasOutForm_iff ρ u).mp hOu
            have hIn0' : I.HasIn ρ 0 := by
              refine ⟨?_, ?_⟩
              · rw [← hf0, houtU.2]; exact houtU.1.symm
              · rw [← hf0, houtU.2]
            exact hNotIn0 hIn0'
        | false =>
            simp only [hOu, Bool.false_eq_true, ↓reduceIte] at hf0
            have ht := (I.eval_hasOutForm_iff ρ 0).mpr hOut0
            rw [← hf0] at ht; rw [ht] at hOu; cases hOu
      · -- Collision `u ≠ v ∧ fn(u) = fn(v)`: one has `HasOut`, the other is a sink!
        rw [hfn u huB, hfn v hvB] at hfeq
        cases hOu : evalSharp (consEnv u ρ) I.hasOutForm with
        | true =>
            simp only [hOu, ↓reduceIte] at hfeq ⊢
            have houtU : I.HasOut ρ u := (I.eval_hasOutForm_iff ρ u).mp hOu
            cases hOv : evalSharp (consEnv v ρ) I.hasOutForm with
            | true =>
                exfalso
                simp only [hOv, ↓reduceIte] at hfeq
                have houtV : I.HasOut ρ v := (I.eval_hasOutForm_iff ρ v).mp hOv
                have heq : u = v := by rw [← houtU.2, hfeq, houtV.2]
                exact hne heq
            | false =>
                simp only [hOv, Bool.false_eq_true, ↓reduceIte] at hfeq
                have hvNe0 : v ≠ 0 := fun h0v => by
                  have ht := (I.eval_hasOutForm_iff ρ 0).mpr hOut0
                  rw [← h0v] at ht; rw [ht] at hOv; cases hOv
                have hInV : I.HasIn ρ v := by
                  refine ⟨?_, ?_⟩
                  · rw [← hfeq, houtU.2]; exact houtU.1.symm
                  · rw [← hfeq, houtU.2]
                have hNotOutV : ¬ I.HasOut ρ v := fun h => by
                  rw [(I.eval_hasOutForm_iff ρ v).mpr h] at hOv; cases hOv
                exact ⟨hvB, Or.inr ⟨hvNe0, Or.inl ⟨hInV, hNotOutV⟩⟩⟩
        | false =>
            simp only [hOu, Bool.false_eq_true, ↓reduceIte] at hfeq ⊢
            cases hOv : evalSharp (consEnv v ρ) I.hasOutForm with
            | false =>
                simp only [hOv, Bool.false_eq_true, ↓reduceIte] at hfeq
                exact absurd hfeq hne
            | true =>
                simp only [hOv, ↓reduceIte] at hfeq
                have houtV : I.HasOut ρ v := (I.eval_hasOutForm_iff ρ v).mp hOv
                have huNe0 : u ≠ 0 := fun h0u => by
                  have ht := (I.eval_hasOutForm_iff ρ 0).mpr hOut0
                  rw [← h0u] at ht; rw [ht] at hOu; cases hOu
                have hInU : I.HasIn ρ u := by
                  refine ⟨?_, ?_⟩
                  · rw [hfeq, houtV.2]; exact houtV.1.symm
                  · rw [hfeq, houtV.2]
                have hNotOutU : ¬ I.HasOut ρ u := fun h => by
                  rw [(I.eval_hasOutForm_iff ρ u).mpr h] at hOu; cases hOu
                exact ⟨huB, Or.inr ⟨huNe0, Or.inl ⟨hInU, hNotOutU⟩⟩⟩

/-! ### 4.4 `CLS` / `EOPL ≤_m PPAD` (`eopl_reduces_to_ppad`) & `CLS` / `EOPL ≤_m PLS` (`eopl_reduces_to_pls`) -/

/-- **Syntactic Inclusion 4 (`eopl_reduces_to_ppad`, `CLS / EOPL ⊆ PPAD`):**
Every `PV1CLSInstance` many-one reduces in `PV₁` to its pruned `PV1EndOfLineInstance` `I.toEndOfLine`. -/
def eopl_reduces_to_ppad {ctx : Nat} (I : PV1CLSInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toEndOfLine.toSearchProblem where
  instMap i := .proj i
  witMap :=
    let potPred := I.pot.subst (substZeroInPlace I.pred)
    let predPotViol : PV1SharpFormula (ctx + 1) :=
      .conj (.neg (.eq (.var 0) zeroTerm))
        (.conj I.hasOutForm (.conj I.hasInForm (.le I.pot potPred)))
    (condSharp predPotViol I.pred (.var 0)).toFunc
  sound ρ u hu := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toEndOfLine.toSearchProblem_isSolution_iff] at hu
    rw [I.toSearchProblem_isSolution_iff]
    rcases hu with ⟨huB, hsol⟩
    let predPotViol : PV1SharpFormula (ctx + 1) :=
      .conj (.neg (.eq (.var 0) zeroTerm))
        (.conj I.hasOutForm (.conj I.hasInForm
          (.le I.pot (I.pot.subst (substZeroInPlace I.pred)))))
    have hcond_iff : evalSharp (consEnv u ρ) predPotViol = true ↔
        u ≠ 0 ∧ I.HasOut ρ u ∧ I.HasIn ρ u ∧
          evalTermPure (consEnv u ρ) I.pot ≤
            evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.pot := by
      simp only [predPotViol, evalSharp, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, I.eval_hasOutForm_iff, I.eval_hasInForm_iff]
      simp only [evalTermPure_var, evalTermPure_zeroTerm, evalTermPure_substZeroInPlace,
        consEnv_zero]
    have hwit : evalPV1Pure (condSharp predPotViol I.pred (.var 0)).toFunc (consEnv u ρ) =
        if evalSharp (consEnv u ρ) predPotViol = true then evalTermPure (consEnv u ρ) I.pred
        else u := by
      rw [evalPV1Pure_toFunc]
      simp only [evalTermPure_condSharp, evalTermPure_var, consEnv_zero]
    rw [hwit]
    cases hc : evalSharp (consEnv u ρ) predPotViol with
    | true =>
      simp only [↓reduceIte]
      have hcond := hcond_iff.mp hc
      let v := evalTermPure (consEnv u ρ) I.pred
      have hvB : v ≤ evalTermPure ρ I.bound := I.eval_pred_le ρ u
      have hin := hcond.2.2.1
      have hvOut : I.HasOut ρ v := ⟨by rw [hin.2]; exact hin.1.symm, by rw [hin.2]⟩
      refine ⟨hvB, Or.inr (Or.inl ⟨hvOut, ?_⟩)⟩
      rw [hin.2]; exact hcond.2.2.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcond : ¬ (u ≠ 0 ∧ I.HasOut ρ u ∧ I.HasIn ρ u ∧
          evalTermPure (consEnv u ρ) I.pot ≤
            evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.pot) := fun h => by
        rw [hcond_iff.mpr h] at hc; cases hc
      have houtIff := I.toEndOfLine_hasOut_iff ρ u huB
      have hinIff := I.toEndOfLine_hasIn_iff ρ u huB
      rcases hsol with ⟨rfl, hnotOut | hin0⟩ | ⟨hne, ⟨hin, hnotOut⟩ | ⟨hout, hnotIn⟩⟩
      · cases hO0 : evalSharp (consEnv 0 ρ) I.hasOutForm with
        | true =>
          have ho : I.HasOut ρ 0 := (I.eval_hasOutForm_iff ρ 0).mp hO0
          refine ⟨huB, Or.inr (Or.inl ⟨ho, ?_⟩)⟩
          exact Nat.le_of_not_lt fun hlt => hnotOut (houtIff.mpr ⟨ho, hlt⟩)
        | false =>
          exact ⟨huB, Or.inl ⟨rfl, Or.inl fun ho => by
            rw [(I.eval_hasOutForm_iff ρ 0).mpr ho] at hO0; cases hO0⟩⟩
      · exact ⟨huB, Or.inl ⟨rfl, Or.inr (hinIff.mp hin0).1⟩⟩
      · have hin' := (hinIff.mp hin).1
        cases hOu : evalSharp (consEnv u ρ) I.hasOutForm with
        | true =>
          have ho : I.HasOut ρ u := (I.eval_hasOutForm_iff ρ u).mp hOu
          refine ⟨huB, Or.inr (Or.inl ⟨ho, ?_⟩)⟩
          exact Nat.le_of_not_lt fun hlt => hnotOut (houtIff.mpr ⟨ho, hlt⟩)
        | false =>
          exact ⟨huB, Or.inr (Or.inr ⟨hne, Or.inl ⟨hin', fun ho => by
            rw [(I.eval_hasOutForm_iff ρ u).mpr ho] at hOu; cases hOu⟩⟩)⟩
      · have hout' := (houtIff.mp hout).1
        cases hIu : evalSharp (consEnv u ρ) I.hasInForm with
        | true =>
          exfalso
          have hi : I.HasIn ρ u := (I.eval_hasInForm_iff ρ u).mp hIu
          have hle : evalTermPure (consEnv u ρ) I.pot ≤
              evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.pot :=
            Nat.le_of_not_lt fun hlt => hnotIn (hinIff.mpr ⟨hi, hlt⟩)
          exact hcond ⟨hne, hout', hi, hle⟩
        | false =>
          exact ⟨huB, Or.inr (Or.inr ⟨hne, Or.inr ⟨hout', fun hi => by
            rw [(I.eval_hasInForm_iff ρ u).mpr hi] at hIu; cases hIu⟩⟩)⟩

/-- `PV1PLSInstance` simulating a `PV1CLSInstance`:
active vertices (`u = 0 ∨ HasIn u ∨ HasOut u`) get inverted potential cost
`bitNotLen(C_max, pot(u)) ≤ 2^|C_max| - 1`, while isolated vertices get strictly higher cost
`2^|C_max|` with neighbor `0`, so every local optimum is a genuine `EOPL` solution! -/
def PV1CLSInstance.toPLS {ctx : Nat} (I : PV1CLSInstance ctx) : PV1PLSInstance ctx where
  bound := I.bound
  initRaw := zeroTerm
  cost :=
    let cMax := (termUpperBound I.bound I.pot).rename Fin.succ
    let isActive : PV1SharpFormula (ctx + 1) :=
      .disj (.eq (.var 0) zeroTerm) (.disj I.hasInForm I.hasOutForm)
    condSharp isActive (bitNotLenTerm cMax I.pot) (succTerm (onesLenTerm cMax))
  nextRaw :=
    let isActive : PV1SharpFormula (ctx + 1) :=
      .disj (.eq (.var 0) zeroTerm) (.disj I.hasInForm I.hasOutForm)
    let potSucc := I.pot.subst (substZeroInPlace I.succ)
    let canAdvance : PV1SharpFormula (ctx + 1) :=
      .conj I.hasOutForm (.le (succTerm I.pot) potSucc)
    condSharp isActive (condSharp canAdvance I.succ (.var 0)) zeroTerm
  proj := .var 0

/-- **Syntactic Inclusion 5 (`eopl_reduces_to_pls`, `CLS / EOPL ⊆ PLS`):**
Every `PV1CLSInstance` many-one reduces in `PV₁` to its `PV1PLSInstance` `I.toPLS`.
Combined with `eopl_reduces_to_ppad`, this establishes `CLS / EOPL ⊆ PPAD ∩ PLS` constructively. -/
def eopl_reduces_to_pls {ctx : Nat} (I : PV1CLSInstance ctx) :
    ManyOneReduces I.toSearchProblem (plsToSearchProblem I.toPLS) where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ s hs := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, plsToSearchProblem_isSolution_iff] at hs
    rw [I.toSearchProblem_isSolution_iff]
    show I.IsSolution ρ s
    rcases hs with ⟨hsB, hopt⟩
    let cMaxVal := evalTermPure ρ (termUpperBound I.bound I.pot)
    let W := onesWord (bitLen cMaxVal)
    have hcMax_le : ∀ v ≤ evalTermPure ρ I.bound, evalTermPure (consEnv v ρ) I.pot ≤ cMaxVal :=
      fun v hv => evalTermPure_le_termUpperBound ρ I.bound I.pot hv
    have hcMax_le_W : cMaxVal ≤ W := by
      have hlt := lt_two_pow_bitLen cMaxVal
      dsimp only [W, onesWord]; omega
    let isActForm : PV1SharpFormula (ctx + 1) :=
      .disj (.eq (.var 0) zeroTerm) (.disj I.hasInForm I.hasOutForm)
    have hisAct_iff : ∀ v, evalSharp (consEnv v ρ) isActForm = true ↔
        v = 0 ∨ I.HasIn ρ v ∨ I.HasOut ρ v := fun v => by
      simp only [isActForm, evalSharp, Bool.or_eq_true, decide_eq_true_eq,
        I.eval_hasInForm_iff, I.eval_hasOutForm_iff]
      simp only [evalTermPure, evalTerm_var, evalTerm_zeroTerm, consEnv_zero]
    have hcostActive : ∀ v ≤ evalTermPure ρ I.bound,
        (v = 0 ∨ I.HasIn ρ v ∨ I.HasOut ρ v) →
        evalTermPure (consEnv v ρ) I.toPLS.cost = W - evalTermPure (consEnv v ρ) I.pot := by
      intro v hv hact
      have ha : evalSharp (consEnv v ρ) isActForm = true := (hisAct_iff v).mpr hact
      dsimp only [isActForm] at ha
      simp only [PV1CLSInstance.toPLS, evalTermPure_condSharp, ha, ↓reduceIte]
      have hle : evalTermPure (consEnv v ρ) I.pot ≤
          evalTermPure (consEnv v ρ) ((termUpperBound I.bound I.pot).rename Fin.succ) := by
        rw [evalTermPure_weaken]; exact hcMax_le v hv
      have hbn := evalTerm_bitNotLenTerm defaultOracleFamily (consEnv v ρ)
        ((termUpperBound I.bound I.pot).rename Fin.succ) I.pot hle
      simpa only [evalTermPure, evalTerm_weaken, cMaxVal, W] using hbn
    have hcostIso : ∀ v, evalSharp (consEnv v ρ) isActForm = false →
        evalTermPure (consEnv v ρ) I.toPLS.cost = W + 1 := by
      intro v ha
      dsimp only [isActForm] at ha
      simp only [PV1CLSInstance.toPLS, evalTermPure_condSharp, ha, Bool.false_eq_true, ↓reduceIte,
        evalTermPure_succTerm, evalTermPure_onesLenTerm, evalTermPure_weaken, cMaxVal, W]
    have hstepNoBetter : ∀ v ≤ evalTermPure ρ I.bound,
        (v = 0 ∨ I.HasIn ρ v ∨ I.HasOut ρ v) →
        I.HasOut ρ v →
        evalTermPure (consEnv v ρ) I.toPLS.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv v ρ) I.toPLS.next) ρ) I.toPLS.cost →
        evalTermPure (consEnv (evalTermPure (consEnv v ρ) I.succ) ρ) I.pot ≤
          evalTermPure (consEnv v ρ) I.pot := by
      intro v hvB hvAct hvOut hloc
      exact Nat.le_of_not_lt fun hlt => by
        have h1 : evalSharp (consEnv v ρ) isActForm = true := (hisAct_iff v).mpr hvAct
        dsimp only [isActForm] at h1
        have h2 : evalSharp (consEnv v ρ) (.conj I.hasOutForm
            (.le (succTerm I.pot) (I.pot.subst (substZeroInPlace I.succ)))) = true := by
          simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_succTerm,
            evalTermPure_substZeroInPlace, I.eval_hasOutForm_iff]
          exact ⟨hvOut, by omega⟩
        have hnextV : evalTermPure (consEnv v ρ) I.toPLS.next = evalTermPure (consEnv v ρ) I.succ := by
          simp only [PV1PLSInstance.next, PV1CLSInstance.toPLS, evalTermPure_minTerm,
            evalTermPure_weaken, evalTermPure_condSharp, h1, h2, ↓reduceIte]
          exact Nat.min_eq_left (I.eval_succ_le ρ v)
        let w := evalTermPure (consEnv v ρ) I.succ
        have hwIn : I.HasIn ρ w := ⟨by rw [hvOut.2]; exact hvOut.1.symm, by rw [hvOut.2]⟩
        have hcv := hcostActive v hvB hvAct
        have hcw := hcostActive w (I.eval_succ_le ρ v) (Or.inr (Or.inl hwIn))
        rw [hnextV, hcv, hcw] at hloc
        have hleW := Nat.le_trans (hcMax_le w (I.eval_succ_le ρ v)) hcMax_le_W
        dsimp only [w] at hleW hloc
        omega
    cases hAct : evalSharp (consEnv s ρ) isActForm with
    | true =>
      refine ⟨hsB, ?_⟩
      rcases (hisAct_iff s).mp hAct with rfl | hin | hout
      · cases hO0 : evalSharp (consEnv 0 ρ) I.hasOutForm with
        | true =>
          have ho : I.HasOut ρ 0 := (I.eval_hasOutForm_iff ρ 0).mp hO0
          exact Or.inr (Or.inl ⟨ho, hstepNoBetter 0 hsB (Or.inl rfl) ho hopt⟩)
        | false =>
          exact Or.inl ⟨rfl, Or.inl fun ho => by
            rw [(I.eval_hasOutForm_iff ρ 0).mpr ho] at hO0; cases hO0⟩
      · by_cases hs0 : s = 0
        · subst hs0; exact Or.inl ⟨rfl, Or.inr hin⟩
        · cases hOs : evalSharp (consEnv s ρ) I.hasOutForm with
          | true =>
            have ho : I.HasOut ρ s := (I.eval_hasOutForm_iff ρ s).mp hOs
            exact Or.inr (Or.inl ⟨ho, hstepNoBetter s hsB (Or.inr (Or.inl hin)) ho hopt⟩)
          | false =>
            exact Or.inr (Or.inr ⟨hs0, Or.inl ⟨hin, fun ho => by
              rw [(I.eval_hasOutForm_iff ρ s).mpr ho] at hOs; cases hOs⟩⟩)
      · exact Or.inr (Or.inl ⟨hout, hstepNoBetter s hsB (Or.inr (Or.inr hout)) hout hopt⟩)
    | false =>
      exfalso
      have hAct' : evalSharp (consEnv s ρ)
          (.disj (.eq (.var 0) zeroTerm) (.disj I.hasInForm I.hasOutForm)) = false := hAct
      have hnext0 : evalTermPure (consEnv s ρ) I.toPLS.next = 0 := by
        simp only [PV1PLSInstance.next, PV1CLSInstance.toPLS, evalTermPure_minTerm,
          evalTermPure_weaken, evalTermPure_condSharp, hAct', Bool.false_eq_true, ↓reduceIte,
          evalTermPure_zeroTerm]
        exact Nat.min_eq_left (Nat.zero_le _)
      have hcs := hcostIso s hAct
      have hc0 := hcostActive 0 (Nat.zero_le _) (Or.inl rfl)
      rw [hnext0, hcs, hc0] at hopt
      omega

/-! ### 4.5 Unified `TFNPPrinciple` & `AxInstance` Dispatch (For Bounded-Arithmetic Witnessing) -/

/-- Canonical syntactic `TFNP` combinatorial principles indexing both the subclass lattice and
the bounded-arithmetic theories `PV₁ + Ax` in `PNP.TFNPBoundedArithLattice`. -/
inductive TFNPPrinciple : Type
  | none
  | pls
  | eol
  | lonely
  | php
  | wphp
  | eopl
  deriving DecidableEq, Repr

/-- Parameterized syntactic instance type for each `TFNPPrinciple` in context `ctx`. -/
abbrev AxInstance : TFNPPrinciple → Nat → Type
  | .none, _ => PUnit
  | .pls, ctx => PV1PLSInstance ctx
  | .eol, ctx => PV1EndOfLineInstance ctx
  | .lonely, ctx => PV1LonelyInstance ctx
  | .php, ctx => PV1PigeonInstance ctx
  | .wphp, ctx => PV1WeakPigeonInstance ctx
  | .eopl, ctx => PV1CLSInstance ctx

/-- Trivial zero-query `PV1SearchProblem` (used for `TFNPPrinciple.none`). -/
def trivialSearchProblem (ctx : Nat) : PV1SearchProblem ctx where
  ver := oneFunc (ctx + 1)
  witBound := zeroTerm
  total _ := ⟨0, Nat.le_refl 0, rfl⟩

/-- Convert any `AxInstance ax ctx` into its uniform `PV1SearchProblem ctx`. -/
def AxInstance.toSearchProblem : {ax : TFNPPrinciple} → {ctx : Nat} →
    AxInstance ax ctx → PV1SearchProblem ctx
  | .none, ctx, _ => trivialSearchProblem ctx
  | .pls, _, P => plsToSearchProblem P
  | .eol, _, I => PV1EndOfLineInstance.toSearchProblem I
  | .lonely, _, I => PV1LonelyInstance.toSearchProblem I
  | .php, _, I => PV1PigeonInstance.toSearchProblem I
  | .wphp, _, I => PV1WeakPigeonInstance.toSearchProblem I
  | .eopl, _, I => PV1CLSInstance.toSearchProblem I

/-- Canonical `Σᵇ₁` totality formula `∃ y ≤ witBound, isSol(y)` for any `AxInstance ax ctx`. -/
def AxInstance.totalityFormula : {ax : TFNPPrinciple} → {ctx : Nat} →
    AxInstance ax ctx → Sigma1bFormula ctx
  | .none, _, _ => .bEx zeroTerm (.sharp .top)
  | .pls, _, P => PV1PLSInstance.totalityFormula P
  | .eol, _, I => PV1EndOfLineInstance.totalityFormula I
  | .lonely, _, I => PV1LonelyInstance.totalityFormula I
  | .php, _, I => PV1PigeonInstance.totalityFormula I
  | .wphp, _, I => PV1WeakPigeonInstance.totalityFormula I
  | .eopl, _, I => PV1CLSInstance.totalityFormula I

/-- Witness upper-bound term of an `AxInstance`. -/
def AxInstance.witBound : {ax : TFNPPrinciple} → {ctx : Nat} →
    AxInstance ax ctx → PV1Term false ctx
  | .none, _, _ => zeroTerm
  | .pls, _, P => P.bound
  | .eol, _, I => I.bound
  | .lonely, _, I => I.bound
  | .php, _, I => PV1PigeonInstance.witBound I
  | .wphp, _, I => PV1WeakPigeonInstance.witBound I
  | .eopl, _, I => I.bound

/-- Sharply bounded solution-checking formula of an `AxInstance`. -/
def AxInstance.solForm : {ax : TFNPPrinciple} → {ctx : Nat} →
    AxInstance ax ctx → PV1SharpFormula (ctx + 1)
  | .none, _, _ => .top
  | .pls, _, P => P.isLocalOptForm
  | .eol, _, I => I.isSolutionForm
  | .lonely, _, I => I.isSolutionForm
  | .php, _, I => I.isSolutionForm
  | .wphp, _, I => I.isSolutionForm
  | .eopl, _, I => I.isSolutionForm

/-- `AxInstance.totalityFormula` is identically `.bEx I.witBound (.sharp I.solForm)`. -/
theorem AxInstance.totalityFormula_eq {ax : TFNPPrinciple} {ctx : Nat} (I : AxInstance ax ctx) :
    I.totalityFormula = .bEx I.witBound (.sharp I.solForm) := by
  cases ax <;> rfl

/-- Semantic equivalence: `I.toSearchProblem.IsSolution ρ y` holds iff `y ≤ I.witBound(ρ)` and
`evalSharp (consEnv y ρ) I.solForm = true`. -/
theorem AxInstance.isSolution_iff_sharp {ax : TFNPPrinciple} {ctx : Nat} (I : AxInstance ax ctx)
    (ρ : Fin ctx → Nat) (y : Nat) :
    I.toSearchProblem.IsSolution ρ y ↔
      y ≤ evalTermPure ρ I.witBound ∧ evalSharp (consEnv y ρ) I.solForm = true := by
  cases ax with
  | none =>
      simp only [AxInstance.toSearchProblem, AxInstance.witBound, AxInstance.solForm,
        trivialSearchProblem, PV1SearchProblem.IsSolution, evalPV1Pure, evalPV1_oneFunc,
        evalSharp, and_true]
  | pls | eol | lonely | php | wphp | eopl =>
      simp only [AxInstance.toSearchProblem, AxInstance.witBound, AxInstance.solForm,
        plsToSearchProblem, PV1EndOfLineInstance.toSearchProblem,
        PV1LonelyInstance.toSearchProblem, PV1PigeonInstance.toSearchProblem,
        PV1WeakPigeonInstance.toSearchProblem, PV1CLSInstance.toSearchProblem,
        PV1SearchProblem.IsSolution, evalPV1_sharpToFunc]
      constructor
      · rintro ⟨hy, hv⟩
        cases h : evalSharp (consEnv y ρ) _ with
        | false => rw [h] at hv; cases hv
        | true => exact ⟨hy, rfl⟩
      · rintro ⟨hy, hs⟩
        rw [hs]; exact ⟨hy, rfl⟩

/-- Parameter substitution into any `AxInstance ax ctx₁` along `σ : Fin ctx₁ → PV1Term false ctx₂`. -/
def AxInstance.subst : {ax : TFNPPrinciple} → {ctx₁ ctx₂ : Nat} →
    (Fin ctx₁ → PV1Term false ctx₂) → AxInstance ax ctx₁ → AxInstance ax ctx₂
  | .none, _, _, _, _ => PUnit.unit
  | .pls, _, _, σ, P =>
      ⟨P.bound.subst σ, P.initRaw.subst σ, P.cost.subst (liftSubst σ),
       P.nextRaw.subst (liftSubst σ), P.proj.subst (liftSubst σ)⟩
  | .eol, _, _, σ, I =>
      ⟨I.bound.subst σ, I.predRaw.subst (liftSubst σ), I.succRaw.subst (liftSubst σ)⟩
  | .lonely, _, _, σ, I =>
      ⟨I.halfBound.subst σ, I.mateRaw.subst (liftSubst σ)⟩
  | .php, _, _, σ, I =>
      ⟨I.bound.subst σ, I.fRaw.subst (liftSubst σ)⟩
  | .wphp, _, _, σ, I =>
      ⟨I.lenParam.subst σ, I.fRaw.subst (liftSubst σ)⟩
  | .eopl, _, _, σ, I =>
      ⟨I.bound.subst σ, I.predRaw.subst (liftSubst σ), I.succRaw.subst (liftSubst σ),
       I.pot.subst (liftSubst σ)⟩

/-- Helper: `evalTermPure` on `minTerm` commutes with parameter substitution. -/
private theorem evalTermPure_subst_min {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) (raw : PV1Term false (ctx₁ + 1)) (bd : PV1Term false ctx₁) :
    evalTermPure (consEnv y ρ) (minTerm (raw.subst (liftSubst σ)) ((bd.subst σ).rename Fin.succ)) =
      evalTermPure (consEnv y (fun i => evalTermPure ρ (σ i)))
        (minTerm raw (bd.rename Fin.succ)) := by
  simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
  congr 1; congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalTermPure_weaken y ρ (σ j)

/-- Helper: `pairBoundTerm` evaluation depends only on the evaluated values of its two arguments. -/
private theorem evalTermPure_pairBoundTerm_congr {ctx₁ ctx₂ : Nat}
    {ρ₁ : Fin ctx₁ → Nat} {ρ₂ : Fin ctx₂ → Nat}
    {a₁ b₁ : PV1Term false ctx₁} {a₂ b₂ : PV1Term false ctx₂}
    (ha : evalTermPure ρ₁ a₁ = evalTermPure ρ₂ a₂)
    (hb : evalTermPure ρ₁ b₁ = evalTermPure ρ₂ b₂) :
    evalTermPure ρ₁ (pairBoundTerm a₁ b₁) = evalTermPure ρ₂ (pairBoundTerm a₂ b₂) := by
  simp only [pairBoundTerm, evalTermPure, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]
  have hm : evalPV1 defaultOracleFamily (max2Func (b := false))
      (fun j : Fin 2 => evalTerm defaultOracleFamily ρ₁ (vec2 a₁ b₁ j)) =
      evalPV1 defaultOracleFamily (max2Func (b := false))
      (fun j : Fin 2 => evalTerm defaultOracleFamily ρ₂ (vec2 a₂ b₂ j)) := by
    congr 1; funext j; fin_cases j <;> simp only [vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero]
    · exact ha
    · exact hb
  refine congrArg₂ smash ?_ ?_
  · congr 1; funext j; exact Fin.elim0 j
  · simp only [evalTerm_s1Term, evalTerm, hm]

/-- Substituting parameters into an `AxInstance` commutes with `IsSolution`. -/
theorem AxInstance.subst_isSolution_iff {ax : TFNPPrinciple} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (I : AxInstance ax ctx₁)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (I.subst σ).toSearchProblem.IsSolution ρ y ↔
      I.toSearchProblem.IsSolution (fun i => evalTermPure ρ (σ i)) y := by
  let ρ' : Fin ctx₁ → Nat := fun i => evalTermPure ρ (σ i)
  have hlift : ∀ (v : Nat) (t : PV1Term false (ctx₁ + 1)),
      evalTermPure (consEnv v ρ) (t.subst (liftSubst σ)) = evalTermPure (consEnv v ρ') t := by
    intro v t; rw [evalTermPure_subst]
    congr 1; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => exact evalTermPure_weaken v ρ (σ j)
  cases ax with
  | none =>
      simp only [AxInstance.subst, AxInstance.toSearchProblem, trivialSearchProblem,
        PV1SearchProblem.IsSolution, evalTermPure_zeroTerm, evalPV1Pure, evalPV1_oneFunc]
  | pls =>
      simp only [AxInstance.toSearchProblem]
      rw [plsToSearchProblem_isSolution_iff, plsToSearchProblem_isSolution_iff]
      simp only [AxInstance.subst, PV1PLSInstance.IsLocalOpt]
      have hbd : evalTermPure ρ (I.bound.subst σ) = evalTermPure ρ' I.bound :=
        evalTermPure_subst σ ρ I.bound
      have hnext : evalTermPure (consEnv y ρ)
          (minTerm (I.nextRaw.subst (liftSubst σ)) ((I.bound.subst σ).rename Fin.succ)) =
          evalTermPure (consEnv y ρ') I.next := evalTermPure_subst_min σ ρ y I.nextRaw I.bound
      simp only [PV1PLSInstance.next] at hnext ⊢
      rw [hbd, hlift y I.cost, hnext, hlift _ I.cost]
  | eol =>
      simp only [AxInstance.toSearchProblem]
      rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff,
        PV1EndOfLineInstance.toSearchProblem_isSolution_iff]
      have hbd : evalTermPure ρ (AxInstance.subst (ax := .eol) σ I).bound =
          evalTermPure ρ' I.bound := evalTermPure_subst σ ρ I.bound
      have hpred : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .eol) σ I).pred =
          evalTermPure (consEnv v ρ') I.pred := fun v => evalTermPure_subst_min σ ρ v I.predRaw I.bound
      have hsucc : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .eol) σ I).succ =
          evalTermPure (consEnv v ρ') I.succ := fun v => evalTermPure_subst_min σ ρ v I.succRaw I.bound
      have hOut : ∀ v, (AxInstance.subst (ax := .eol) σ I).HasOut ρ v ↔ I.HasOut ρ' v := fun v => by
        simp only [PV1EndOfLineInstance.HasOut, hsucc, hpred]
      have hIn : ∀ v, (AxInstance.subst (ax := .eol) σ I).HasIn ρ v ↔ I.HasIn ρ' v := fun v => by
        simp only [PV1EndOfLineInstance.HasIn, hsucc, hpred]
      simp only [PV1EndOfLineInstance.IsSolution, hbd, hOut, hIn, ρ']
  | lonely =>
      simp only [AxInstance.toSearchProblem]
      rw [PV1LonelyInstance.toSearchProblem_isSolution_iff,
        PV1LonelyInstance.toSearchProblem_isSolution_iff]
      have hbd : evalTermPure ρ (AxInstance.subst (ax := .lonely) σ I).bound =
          evalTermPure ρ' I.bound := by
        simp only [PV1LonelyInstance.bound, AxInstance.subst, evalTermPure_s1Term, evalTermPure_subst, ρ']
      have hmate : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .lonely) σ I).mate =
          evalTermPure (consEnv v ρ') I.mate := fun v => by
        simp only [PV1LonelyInstance.mate, evalTermPure_minTerm, evalTermPure_weaken, hbd]
        simp only [AxInstance.subst, hlift]
      have hM : ∀ v, (AxInstance.subst (ax := .lonely) σ I).IsMatched ρ v ↔ I.IsMatched ρ' v :=
        fun v => by simp only [PV1LonelyInstance.IsMatched, hmate]
      simp only [PV1LonelyInstance.IsSolution, hbd, hM, ρ']
  | php =>
      simp only [AxInstance.toSearchProblem]
      rw [PV1PigeonInstance.toSearchProblem_isSolution_iff,
        PV1PigeonInstance.toSearchProblem_isSolution_iff]
      have hbd : evalTermPure ρ (AxInstance.subst (ax := .php) σ I).bound =
          evalTermPure ρ' I.bound := evalTermPure_subst σ ρ I.bound
      have hwbd : evalTermPure ρ (PV1PigeonInstance.witBound (AxInstance.subst (ax := .php) σ I)) =
          evalTermPure ρ' (PV1PigeonInstance.witBound I) :=
        evalTermPure_pairBoundTerm_congr hbd hbd
      have hfn : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .php) σ I).fn =
          evalTermPure (consEnv v ρ') I.fn := fun v => evalTermPure_subst_min σ ρ v I.fRaw I.bound
      simp only [PV1PigeonInstance.IsSolution, hwbd, hbd, hfn, ρ']
  | wphp =>
      simp only [AxInstance.toSearchProblem]
      rw [PV1WeakPigeonInstance.toSearchProblem_isSolution_iff,
        PV1WeakPigeonInstance.toSearchProblem_isSolution_iff]
      have hcod : evalTermPure ρ (AxInstance.subst (ax := .wphp) σ I).codBound =
          evalTermPure ρ' I.codBound := by
        simp only [PV1WeakPigeonInstance.codBound, AxInstance.subst, evalTermPure_onesLenTerm,
          evalTermPure_s1Term, evalTermPure_subst, ρ']
      have hdom : evalTermPure ρ (AxInstance.subst (ax := .wphp) σ I).domBound =
          evalTermPure ρ' I.domBound := by
        simp only [PV1WeakPigeonInstance.domBound, AxInstance.subst, evalTermPure_ones2LenTerm,
          evalTermPure_s1Term, evalTermPure_subst, ρ']
      have hwbd : evalTermPure ρ (PV1WeakPigeonInstance.witBound (AxInstance.subst (ax := .wphp) σ I)) =
          evalTermPure ρ' (PV1WeakPigeonInstance.witBound I) :=
        evalTermPure_pairBoundTerm_congr hdom hdom
      have hfn : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .wphp) σ I).fn =
          evalTermPure (consEnv v ρ') I.fn := fun v => by
        simp only [PV1WeakPigeonInstance.fn, evalTermPure_minTerm, evalTermPure_weaken, hcod]
        simp only [AxInstance.subst, hlift]
      simp only [PV1WeakPigeonInstance.IsSolution, hwbd, hdom, hfn, ρ']
  | eopl =>
      simp only [AxInstance.toSearchProblem]
      rw [PV1CLSInstance.toSearchProblem_isSolution_iff,
        PV1CLSInstance.toSearchProblem_isSolution_iff]
      have hbd : evalTermPure ρ (AxInstance.subst (ax := .eopl) σ I).bound =
          evalTermPure ρ' I.bound := evalTermPure_subst σ ρ I.bound
      have hpred : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .eopl) σ I).pred =
          evalTermPure (consEnv v ρ') I.pred := fun v => evalTermPure_subst_min σ ρ v I.predRaw I.bound
      have hsucc : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .eopl) σ I).succ =
          evalTermPure (consEnv v ρ') I.succ := fun v => evalTermPure_subst_min σ ρ v I.succRaw I.bound
      have hOut : ∀ v, (AxInstance.subst (ax := .eopl) σ I).HasOut ρ v ↔ I.HasOut ρ' v := fun v => by
        simp only [PV1CLSInstance.HasOut, hsucc, hpred]
      have hIn : ∀ v, (AxInstance.subst (ax := .eopl) σ I).HasIn ρ v ↔ I.HasIn ρ' v := fun v => by
        simp only [PV1CLSInstance.HasIn, hsucc, hpred]
      have hPot : ∀ v, evalTermPure (consEnv v ρ) (AxInstance.subst (ax := .eopl) σ I).pot =
          evalTermPure (consEnv v ρ') I.pot := fun v => hlift v I.pot
      have hViol : ∀ v, (AxInstance.subst (ax := .eopl) σ I).PotViolation ρ v ↔ I.PotViolation ρ' v :=
        fun v => by simp only [PV1CLSInstance.PotViolation, hOut, hsucc, hPot]
      simp only [PV1CLSInstance.IsSolution, hbd, hOut, hIn, hViol, ρ']

/-- Encode a vector of `ctx` natural-number terms into a single `PV₁` term via right-nested pairing. -/
def packTermVec {ctx' : Nat} : {ctx : Nat} → (Fin ctx → PV1Term false ctx') → PV1Term false ctx'
  | 0, _ => zeroTerm
  | _ + 1, ts => pairTerm (ts 0) (packTermVec (fun i => ts i.succ))

/-- Unpack the `i`-th component of a right-nested paired `PV₁` term `t`. -/
def unpackTermAt {ctx' : Nat} : {ctx : Nat} → PV1Term false ctx' → Fin ctx → PV1Term false ctx'
  | _ + 1, t, i =>
      Fin.cases (fstTerm t) (fun j => unpackTermAt (sndTerm t) j) i

/-- Unpacking a packed term vector recovers each component exactly. -/
theorem evalTermPure_unpackTermAt_packTermVec :
    ∀ {ctx ctx' : Nat} (ts : Fin ctx → PV1Term false ctx') (ρ : Fin ctx' → Nat) (i : Fin ctx),
      evalTermPure ρ (unpackTermAt (packTermVec ts) i) = evalTermPure ρ (ts i)
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, _, ts, ρ, i => by
      cases i using Fin.cases with
      | zero =>
          simp only [unpackTermAt, packTermVec, Fin.cases_zero, evalTermPure_fstTerm,
            evalTermPure_pairTerm, fstNat_pairNat]
      | succ j =>
          simp only [unpackTermAt, packTermVec, Fin.cases_succ]
          have hgen : ∀ {k : Nat} (t₁ t₂ : PV1Term false _) (u : Fin k),
              evalTermPure ρ t₁ = evalTermPure ρ t₂ →
              evalTermPure ρ (unpackTermAt t₁ u) = evalTermPure ρ (unpackTermAt t₂ u) := by
            intro k t₁ t₂ u heq
            induction k generalizing t₁ t₂ with
            | zero => exact Fin.elim0 u
            | succ m ih =>
                cases u using Fin.cases with
                | zero =>
                    simp only [unpackTermAt, Fin.cases_zero, evalTermPure_fstTerm, heq]
                | succ r =>
                    simp only [unpackTermAt, Fin.cases_succ]
                    exact ih (sndTerm t₁) (sndTerm t₂) r (by simp [evalTermPure_sndTerm, heq])
          have hpairSnd :
              evalTermPure ρ (sndTerm (pairTerm (ts 0) (packTermVec fun i => ts i.succ))) =
                evalTermPure ρ (packTermVec fun i => ts i.succ) := by
            simp only [evalTermPure_sndTerm, evalTermPure_pairTerm, sndNat_pairNat]
          rw [hgen _ _ j hpairSnd]
          exact evalTermPure_unpackTermAt_packTermVec (fun i => ts i.succ) ρ j

/-- Pack any `ctx`-parameter `AxInstance ax ctx` into an equivalent unary (`ctx = 1`) `AxInstance ax 1`
whose single parameter encodes the `ctx`-tuple via right-nested `pairNat`. -/
def AxInstance.packArity1 {ax : TFNPPrinciple} {ctx : Nat} (I : AxInstance ax ctx) :
    AxInstance ax 1 :=
  I.subst (unpackTermAt (.var 0))

/-- Packing an `AxInstance` to arity `1` preserves `IsSolution` on packed inputs. -/
theorem AxInstance.packArity1_isSolution_iff {ax : TFNPPrinciple} {ctx : Nat}
    (I : AxInstance ax ctx) (ρ : Fin ctx → Nat) (y : Nat) :
    I.packArity1.toSearchProblem.IsSolution
      (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) y ↔
      I.toSearchProblem.IsSolution ρ y := by
  dsimp only [AxInstance.packArity1]
  rw [AxInstance.subst_isSolution_iff]
  have henv : (fun i : Fin ctx =>
      evalTermPure (fun _ : Fin 1 => evalTermPure ρ (packTermVec PV1Term.var))
        (unpackTermAt (.var 0) i)) = ρ := by
    funext i
    have h1 : ∀ {k : Nat} (t : PV1Term false ctx) (u : Fin k),
        evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) (unpackTermAt (.var 0) u) =
          evalTermPure ρ (unpackTermAt t u) := by
      intro k t u
      induction k generalizing t with
      | zero => exact Fin.elim0 u
      | succ m ih =>
          cases u using Fin.cases with
          | zero =>
              simp only [unpackTermAt, Fin.cases_zero, evalTermPure_fstTerm, evalTermPure_var]
          | succ r =>
              simp only [unpackTermAt, Fin.cases_succ]
              have hstep : ∀ {k' : Nat} (a b : PV1Term false 1) (u' : Fin k'),
                  evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) a =
                  evalTermPure (fun _ : Fin 1 => evalTermPure ρ (sndTerm t)) b →
                  evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) (unpackTermAt a u') =
                  evalTermPure (fun _ : Fin 1 => evalTermPure ρ (sndTerm t)) (unpackTermAt b u') := by
                intro k' a b u' heq
                induction k' generalizing a b with
                | zero => exact Fin.elim0 u'
                | succ m' ih' =>
                    cases u' using Fin.cases with
                    | zero =>
                        simp only [unpackTermAt, Fin.cases_zero, evalTermPure_fstTerm, heq]
                    | succ r' =>
                        simp only [unpackTermAt, Fin.cases_succ]
                        exact ih' (sndTerm a) (sndTerm b) r'
                          (by simp only [evalTermPure_sndTerm, heq])
              rw [hstep (sndTerm (.var 0)) (.var 0) r
                (by simp only [evalTermPure_sndTerm, evalTermPure_var])]
              exact ih (sndTerm t) r
    rw [h1 (packTermVec PV1Term.var) i, evalTermPure_unpackTermAt_packTermVec]
    rfl
  rw [henv]

/-- Tagged disjoint union of two arity-`1` `AxInstance`s: dispatches on `fst(x) = 0` to `I₁(snd(x))`
and otherwise to `I₂(snd(x))`. Enables bundling arbitrarily many `Ax` calls in a `PV₁ + Ax` proof
into a SINGLE `AxInstance ax 1`! -/
def AxInstance.disjointUnion : {ax : TFNPPrinciple} →
    AxInstance ax 1 → AxInstance ax 1 → AxInstance ax 1
  | .none, _, _ => PUnit.unit
  | .pls, P₁, P₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (P₁.bound.subst s1) (P₂.bound.subst s1),
       condSharp isLeft1 (P₁.initRaw.subst s1) (P₂.initRaw.subst s1),
       condSharp isLeft2 (P₁.cost.subst s2) (P₂.cost.subst s2),
       condSharp isLeft2 (P₁.nextRaw.subst s2) (P₂.nextRaw.subst s2),
       condSharp isLeft2 (P₁.proj.subst s2) (P₂.proj.subst s2)⟩
  | .eol, I₁, I₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (I₁.bound.subst s1) (I₂.bound.subst s1),
       condSharp isLeft2 (I₁.predRaw.subst s2) (I₂.predRaw.subst s2),
       condSharp isLeft2 (I₁.succRaw.subst s2) (I₂.succRaw.subst s2)⟩
  | .lonely, I₁, I₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (I₁.halfBound.subst s1) (I₂.halfBound.subst s1),
       condSharp isLeft2 (I₁.mateRaw.subst s2) (I₂.mateRaw.subst s2)⟩
  | .php, I₁, I₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (I₁.bound.subst s1) (I₂.bound.subst s1),
       condSharp isLeft2 (I₁.fRaw.subst s2) (I₂.fRaw.subst s2)⟩
  | .wphp, I₁, I₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (I₁.lenParam.subst s1) (I₂.lenParam.subst s1),
       condSharp isLeft2 (I₁.fRaw.subst s2) (I₂.fRaw.subst s2)⟩
  | .eopl, I₁, I₂ =>
      let isLeft1 : PV1SharpFormula 1 := .eq (fstTerm (.var 0)) zeroTerm
      let isLeft2 : PV1SharpFormula 2 := .eq (fstTerm (.var 1)) zeroTerm
      let s1 : Fin 1 → PV1Term false 1 := fun _ => sndTerm (.var 0)
      let s2 : Fin 2 → PV1Term false 2 := Fin.cases (.var 0) (fun _ => sndTerm (.var 1))
      ⟨condSharp isLeft1 (I₁.bound.subst s1) (I₂.bound.subst s1),
       condSharp isLeft2 (I₁.predRaw.subst s2) (I₂.predRaw.subst s2),
       condSharp isLeft2 (I₁.succRaw.subst s2) (I₂.succRaw.subst s2),
       condSharp isLeft2 (I₁.pot.subst s2) (I₂.pot.subst s2)⟩

/-- Helper for evaluating `disjointUnion` terms at tag `0` or tag `1`. -/
private theorem eval_disjoint1 (tag x : Nat) (t₁ t₂ : PV1Term false 1) :
    evalTermPure (fun _ : Fin 1 => pairNat tag x)
      (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
        (t₁.subst (fun _ => sndTerm (.var 0))) (t₂.subst (fun _ => sndTerm (.var 0)))) =
      if tag = 0 then evalTermPure (fun _ => x) t₁ else evalTermPure (fun _ => x) t₂ := by
  simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
    evalTermPure_var, evalTermPure_zeroTerm, fstNat_pairNat]
  split <;>
  · rw [evalTermPure_subst]
    congr 1; funext i
    simp only [evalTermPure_sndTerm, evalTermPure_var, sndNat_pairNat]

/-- Helper for evaluating binary `disjointUnion` terms at tag `0` or tag `1`. -/
private theorem eval_disjoint2 (tag x v : Nat) (t₁ t₂ : PV1Term false 2) :
    evalTermPure (consEnv v (fun _ : Fin 1 => pairNat tag x))
      (condSharp (.eq (fstTerm (.var 1)) zeroTerm)
        (t₁.subst (Fin.cases (.var 0) (fun _ => sndTerm (.var 1))))
        (t₂.subst (Fin.cases (.var 0) (fun _ => sndTerm (.var 1))))) =
      if tag = 0 then evalTermPure (consEnv v (fun _ => x)) t₁
      else evalTermPure (consEnv v (fun _ => x)) t₂ := by
  have h1 : consEnv v (fun _ : Fin 1 => pairNat tag x) 1 = pairNat tag x := rfl
  simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
    evalTermPure_var, evalTermPure_zeroTerm, h1, fstNat_pairNat]
  split <;>
  · rw [evalTermPure_subst]
    congr 1; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        simp only [Fin.cases_succ, evalTermPure_sndTerm, evalTermPure_var, h1, sndNat_pairNat]
        rfl

/-- Unified tag-dispatch projection of `AxInstance.disjointUnion` at `pairNat tag x`. -/
private theorem AxInstance.disjointUnion_tag_iff {ax : TFNPPrinciple}
    (I₁ I₂ : AxInstance ax 1) (tag x y : Nat) :
    (AxInstance.disjointUnion I₁ I₂).toSearchProblem.IsSolution (fun _ => pairNat tag x) y ↔
      (if tag = 0 then I₁ else I₂).toSearchProblem.IsSolution (fun _ => x) y := by
  let J := if tag = 0 then I₁ else I₂
  show (AxInstance.disjointUnion I₁ I₂).toSearchProblem.IsSolution (fun _ => pairNat tag x) y ↔
    J.toSearchProblem.IsSolution (fun _ => x) y
  by_cases htag : tag = 0 <;>
  · cases ax with
    | none =>
        simp only [AxInstance.disjointUnion, AxInstance.toSearchProblem, trivialSearchProblem,
          PV1SearchProblem.IsSolution, evalTermPure_zeroTerm, evalPV1Pure, evalPV1_oneFunc]
    | pls =>
        simp only [AxInstance.toSearchProblem]
        rw [plsToSearchProblem_isSolution_iff, plsToSearchProblem_isSolution_iff]
        have hbd : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .pls) I₁ I₂).bound =
            evalTermPure (fun _ => x) J.bound := by
          simp only [AxInstance.disjointUnion, eval_disjoint1, J, htag, ↓reduceIte]
        have hcost : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .pls) I₁ I₂).cost =
            evalTermPure (consEnv v (fun _ => x)) J.cost := fun v => by
          simp only [AxInstance.disjointUnion, eval_disjoint2, J, htag, ↓reduceIte]
        have hnext : evalTermPure (consEnv y (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .pls) I₁ I₂).next =
            evalTermPure (consEnv y (fun _ => x)) J.next := by
          simp only [PV1PLSInstance.next, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        simp only [PV1PLSInstance.IsLocalOpt, hbd, hcost, hnext]
    | eol =>
        simp only [AxInstance.toSearchProblem]
        rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff,
          PV1EndOfLineInstance.toSearchProblem_isSolution_iff]
        have hbd : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .eol) I₁ I₂).bound =
            evalTermPure (fun _ => x) J.bound := by
          simp only [AxInstance.disjointUnion, eval_disjoint1, J, htag, ↓reduceIte]
        have hpred : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .eol) I₁ I₂).pred =
            evalTermPure (consEnv v (fun _ => x)) J.pred := fun v => by
          simp only [PV1EndOfLineInstance.pred, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        have hsucc : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .eol) I₁ I₂).succ =
            evalTermPure (consEnv v (fun _ => x)) J.succ := fun v => by
          simp only [PV1EndOfLineInstance.succ, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        have hOut : ∀ v, (AxInstance.disjointUnion (ax := .eol) I₁ I₂).HasOut (fun _ => pairNat tag x) v ↔
            J.HasOut (fun _ => x) v := fun v => by
          simp only [PV1EndOfLineInstance.HasOut, hsucc, hpred]
        have hIn : ∀ v, (AxInstance.disjointUnion (ax := .eol) I₁ I₂).HasIn (fun _ => pairNat tag x) v ↔
            J.HasIn (fun _ => x) v := fun v => by
          simp only [PV1EndOfLineInstance.HasIn, hsucc, hpred]
        simp only [PV1EndOfLineInstance.IsSolution, hbd, hOut, hIn]
    | lonely =>
        simp only [AxInstance.toSearchProblem]
        rw [PV1LonelyInstance.toSearchProblem_isSolution_iff,
          PV1LonelyInstance.toSearchProblem_isSolution_iff]
        have hbd : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .lonely) I₁ I₂).bound =
            evalTermPure (fun _ => x) J.bound := by
          simp only [PV1LonelyInstance.bound, AxInstance.disjointUnion, evalTermPure_s1Term,
            eval_disjoint1, J, htag, ↓reduceIte]
        have hmate : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .lonely) I₁ I₂).mate =
            evalTermPure (consEnv v (fun _ => x)) J.mate := fun v => by
          simp only [PV1LonelyInstance.mate, evalTermPure_minTerm, evalTermPure_weaken, hbd]
          simp only [AxInstance.disjointUnion, eval_disjoint2, J, htag, ↓reduceIte]
        have hM : ∀ v, (AxInstance.disjointUnion (ax := .lonely) I₁ I₂).IsMatched
            (fun _ => pairNat tag x) v ↔
            J.IsMatched (fun _ => x) v := fun v => by
          simp only [PV1LonelyInstance.IsMatched, hmate]
        simp only [PV1LonelyInstance.IsSolution, hbd, hM]
    | php =>
        simp only [AxInstance.toSearchProblem]
        rw [PV1PigeonInstance.toSearchProblem_isSolution_iff,
          PV1PigeonInstance.toSearchProblem_isSolution_iff]
        have hbd : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .php) I₁ I₂).bound =
            evalTermPure (fun _ => x) J.bound := by
          simp only [AxInstance.disjointUnion, eval_disjoint1, J, htag, ↓reduceIte]
        have hwbd : evalTermPure (fun _ => pairNat tag x)
            (PV1PigeonInstance.witBound (AxInstance.disjointUnion (ax := .php) I₁ I₂)) =
            evalTermPure (fun _ => x) (PV1PigeonInstance.witBound J) :=
          evalTermPure_pairBoundTerm_congr hbd hbd
        have hfn : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .php) I₁ I₂).fn =
            evalTermPure (consEnv v (fun _ => x)) J.fn := fun v => by
          simp only [PV1PigeonInstance.fn, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        simp only [PV1PigeonInstance.IsSolution, hwbd, hbd, hfn]
    | wphp =>
        simp only [AxInstance.toSearchProblem]
        rw [PV1WeakPigeonInstance.toSearchProblem_isSolution_iff,
          PV1WeakPigeonInstance.toSearchProblem_isSolution_iff]
        have hlp : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .wphp) I₁ I₂).lenParam =
            evalTermPure (fun _ => x) J.lenParam := by
          simp only [AxInstance.disjointUnion, eval_disjoint1, J, htag, ↓reduceIte]
        have hcod : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .wphp) I₁ I₂).codBound =
            evalTermPure (fun _ => x) J.codBound := by
          simp only [PV1WeakPigeonInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term, hlp]
        have hdom : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .wphp) I₁ I₂).domBound =
            evalTermPure (fun _ => x) J.domBound := by
          simp only [PV1WeakPigeonInstance.domBound, evalTermPure_ones2LenTerm, evalTermPure_s1Term, hlp]
        have hwbd : evalTermPure (fun _ => pairNat tag x)
            (PV1WeakPigeonInstance.witBound (AxInstance.disjointUnion (ax := .wphp) I₁ I₂)) =
            evalTermPure (fun _ => x) (PV1WeakPigeonInstance.witBound J) :=
          evalTermPure_pairBoundTerm_congr hdom hdom
        have hfn : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .wphp) I₁ I₂).fn =
            evalTermPure (consEnv v (fun _ => x)) J.fn := fun v => by
          simp only [PV1WeakPigeonInstance.fn, evalTermPure_minTerm, evalTermPure_weaken, hcod]
          simp only [AxInstance.disjointUnion, eval_disjoint2, J, htag, ↓reduceIte]
        simp only [PV1WeakPigeonInstance.IsSolution, hwbd, hdom, hfn]
    | eopl =>
        simp only [AxInstance.toSearchProblem]
        rw [PV1CLSInstance.toSearchProblem_isSolution_iff,
          PV1CLSInstance.toSearchProblem_isSolution_iff]
        have hbd : evalTermPure (fun _ => pairNat tag x)
            (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).bound =
            evalTermPure (fun _ => x) J.bound := by
          simp only [AxInstance.disjointUnion, eval_disjoint1, J, htag, ↓reduceIte]
        have hpred : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).pred =
            evalTermPure (consEnv v (fun _ => x)) J.pred := fun v => by
          simp only [PV1CLSInstance.pred, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        have hsucc : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).succ =
            evalTermPure (consEnv v (fun _ => x)) J.succ := fun v => by
          simp only [PV1CLSInstance.succ, AxInstance.disjointUnion, evalTermPure_minTerm,
            evalTermPure_weaken, eval_disjoint1, eval_disjoint2, J, htag, ↓reduceIte]
        have hpot : ∀ v, evalTermPure (consEnv v (fun _ => pairNat tag x))
            (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).pot =
            evalTermPure (consEnv v (fun _ => x)) J.pot := fun v => by
          simp only [AxInstance.disjointUnion, eval_disjoint2, J, htag, ↓reduceIte]
        have hOut : ∀ v, (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).HasOut (fun _ => pairNat tag x) v ↔
            J.HasOut (fun _ => x) v := fun v => by
          simp only [PV1CLSInstance.HasOut, hsucc, hpred]
        have hIn : ∀ v, (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).HasIn (fun _ => pairNat tag x) v ↔
            J.HasIn (fun _ => x) v := fun v => by
          simp only [PV1CLSInstance.HasIn, hsucc, hpred]
        have hViol : ∀ v, (AxInstance.disjointUnion (ax := .eopl) I₁ I₂).PotViolation
            (fun _ => pairNat tag x) v ↔
            J.PotViolation (fun _ => x) v := fun v => by
          simp only [PV1CLSInstance.PotViolation, hOut, hsucc, hpot]
        simp only [PV1CLSInstance.IsSolution, hbd, hOut, hIn, hViol]

/-- Left projection of `AxInstance.disjointUnion` at `pairNat 0 x` matches `I₁` at `x`. -/
theorem AxInstance.disjointUnion_left_iff {ax : TFNPPrinciple}
    (I₁ I₂ : AxInstance ax 1) (x y : Nat) :
    (AxInstance.disjointUnion I₁ I₂).toSearchProblem.IsSolution (fun _ => pairNat 0 x) y ↔
      I₁.toSearchProblem.IsSolution (fun _ => x) y := by
  simpa only [↓reduceIte] using AxInstance.disjointUnion_tag_iff I₁ I₂ 0 x y

/-- Right projection of `AxInstance.disjointUnion` at `pairNat 1 x` matches `I₂` at `x`. -/
theorem AxInstance.disjointUnion_right_iff {ax : TFNPPrinciple}
    (I₁ I₂ : AxInstance ax 1) (x y : Nat) :
    (AxInstance.disjointUnion I₁ I₂).toSearchProblem.IsSolution (fun _ => pairNat 1 x) y ↔
      I₂.toSearchProblem.IsSolution (fun _ => x) y := by
  simpa only [Nat.one_ne_zero, ↓reduceIte] using AxInstance.disjointUnion_tag_iff I₁ I₂ 1 x y

/-- Tag every query of an arity-`1` `OracleQueryTree` with `tagTerm` (`zeroTerm` for left,
`oneTerm` for right) so it runs against `AxInstance.disjointUnion I₁ I₂`. -/
def OracleQueryTree.tagQueries (tagTerm : PV1Term false 0) :
    {ctx : Nat} → OracleQueryTree 1 ctx → OracleQueryTree 1 ctx
  | _, .leaf out => .leaf out
  | _, .branch c t e => .branch c (t.tagQueries tagTerm) (e.tagQueries tagTerm)
  | _, .ask q cont =>
      .ask (fun _ => pairTerm (tagTerm.rename Fin.elim0) (q 0)) (cont.tagQueries tagTerm)

/-- Semantic soundness of `tagQueries zeroTerm` into the left component of `disjointUnion`. -/
theorem OracleQueryTree.relEval_tagLeft {ax : TFNPPrinciple} (I₁ I₂ : AxInstance ax 1) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ρ : Fin ctx → Nat) (y : Nat),
      (T.tagQueries zeroTerm).RelEval (AxInstance.disjointUnion I₁ I₂).toSearchProblem ρ y →
      T.RelEval I₁.toSearchProblem ρ y
  | _, .leaf out, _, _, h => by cases h; exact .leaf out _
  | _, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (relEval_tagLeft I₁ I₂ t ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (relEval_tagLeft I₁ I₂ e ρ y he)
  | _, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          have hpair : (fun _ : Fin 1 =>
              evalTermPure ρ (pairTerm (zeroTerm.rename Fin.elim0) (q 0))) =
              (fun _ => pairNat 0 (evalTermPure ρ (q 0))) := by
            funext i; simp only [evalTermPure_pairTerm, evalTermPure_rename, evalTermPure_zeroTerm]
          rw [hpair, AxInstance.disjointUnion_left_iff] at ha
          have hq : (fun i : Fin 1 => evalTermPure ρ (q i)) = (fun _ => evalTermPure ρ (q 0)) := by
            funext i; fin_cases i; rfl
          rw [← hq] at ha
          exact .ask ha (relEval_tagLeft I₁ I₂ cont _ y hcont)

/-- Semantic soundness of `tagQueries oneTerm` into the right component of `disjointUnion`. -/
theorem OracleQueryTree.relEval_tagRight {ax : TFNPPrinciple} (I₁ I₂ : AxInstance ax 1) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ρ : Fin ctx → Nat) (y : Nat),
      (T.tagQueries oneTerm).RelEval (AxInstance.disjointUnion I₁ I₂).toSearchProblem ρ y →
      T.RelEval I₂.toSearchProblem ρ y
  | _, .leaf out, _, _, h => by cases h; exact .leaf out _
  | _, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (relEval_tagRight I₁ I₂ t ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (relEval_tagRight I₁ I₂ e ρ y he)
  | _, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          have hpair : (fun _ : Fin 1 =>
              evalTermPure ρ (pairTerm (oneTerm.rename Fin.elim0) (q 0))) =
              (fun _ => pairNat 1 (evalTermPure ρ (q 0))) := by
            funext i; simp only [evalTermPure_pairTerm, evalTermPure_rename, evalTermPure_oneTerm]
          rw [hpair, AxInstance.disjointUnion_right_iff] at ha
          have hq : (fun i : Fin 1 => evalTermPure ρ (q i)) = (fun _ => evalTermPure ρ (q 0)) := by
            funext i; fin_cases i; rfl
          rw [← hq] at ha
          exact .ask ha (relEval_tagRight I₁ I₂ cont _ y hcont)

/-- Canonical default arity-`1` `AxInstance` for each `TFNPPrinciple` (used for 0-query leaves). -/
def AxInstance.default1 : (ax : TFNPPrinciple) → AxInstance ax 1
  | .none => PUnit.unit
  | .pls => ⟨zeroTerm, zeroTerm, zeroTerm, zeroTerm, zeroTerm⟩
  | .eol => ⟨zeroTerm, zeroTerm, zeroTerm⟩
  | .lonely => ⟨zeroTerm, zeroTerm⟩
  | .php => ⟨zeroTerm, zeroTerm⟩
  | .wphp => ⟨zeroTerm, zeroTerm⟩
  | .eopl => ⟨zeroTerm, zeroTerm, zeroTerm, zeroTerm⟩

/-- **Syntactic `TFNP` Subclass Inclusion Lattice Synthesis (`tfnp_syntactic_inclusion_lattice`):**
Bundles all six choice-free totality theorems (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`/`EOPL`)
and all constructive `PV₁` many-one reductions (`PWPP ⊆ PPP`, `rwPHP ⊆ PWPP`, `PPAD ⊆ PPA`,
`PPAD ⊆ PPP`, `CLS/EOPL ⊆ PPAD`, `CLS/EOPL ⊆ PLS`), together with clocked `BinaryMachine`
compilation (`BMPolyTimeFn`) and `TuringReduces` liftings. -/
theorem tfnp_syntactic_inclusion_lattice :
    -- (1) Choice-free totality of all six canonical syntactic TFNP complete problems
    ((∀ {ctx : Nat} (P : PV1PLSInstance ctx) (ρ : Fin ctx → Nat), ∃ s, P.IsLocalOpt ρ s) ∧
     (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat), ∃ u, I.IsSolution ρ u) ∧
     (∀ {ctx : Nat} (I : PV1LonelyInstance ctx) (ρ : Fin ctx → Nat), ∃ u, I.IsSolution ρ u) ∧
     (∀ {ctx : Nat} (I : PV1PigeonInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
     (∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
     (∀ {ctx : Nat} (I : PV1CLSInstance ctx) (ρ : Fin ctx → Nat), ∃ u, I.IsSolution ρ u)) ∧
    -- (2) Complete constructive `PV₁` many-one inclusion lattice (compiling to `BMPolyTimeFn`)
    ((∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1RWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toWeakPigeon.toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toLonely.toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1CLSInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toEndOfLine.toSearchProblem) ∧
        Nonempty (ManyOneReduces I.toSearchProblem (plsToSearchProblem I.toPLS)))) :=
  ⟨⟨pls_has_local_opt, endOfLine_total, lonely_total, pigeon_total, weakPigeon_total, eopl_total⟩,
   ⟨fun I => ⟨pwpp_reduces_to_ppp I⟩,
    fun I => ⟨rwphp_reduces_to_pwpp I⟩,
    fun I => ⟨ppad_reduces_to_ppa I⟩,
    fun I => ⟨ppad_reduces_to_ppp I⟩,
    fun I => ⟨⟨eopl_reduces_to_ppad I⟩, ⟨eopl_reduces_to_pls I⟩⟩⟩⟩

end PNP.TFNPBoundedArithLattice
