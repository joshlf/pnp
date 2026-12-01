/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeHierarchy
import PNP.TC0FregeSimulations

/-!
# Composite-Modulus `AC⁰[m]`-Frege, `V⁰[m]`, Divisibility `p`-Simulations, and `TC⁰`-Frege Containment

This module extends the constant-depth modular proof-complexity and bounded-arithmetic theory of
`PNP.ModularFregeCore`, `PNP.ModularFregeSeparations`, `PNP.ModularFregeHierarchy`, and
`PNP.TC0FregeSimulations` to arbitrary composite moduli `m ≥ 2` (in particular `m = 6 = 2 · 3`),
contrasting prime-modulus incomparability (`AC⁰[2] ⋈ AC⁰[3]`, `V⁰[2] ⋈ V⁰[3]`) with composite-modulus
domination and threshold containment.

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `cslib-community/cslib-frontier`
(`Logics/Propositional/Frege.lean`, `Logics/Propositional/ParitySystem/Tseitin.lean`,
`Circuit/Boolean/Smolensky*`) and `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`).
This file proves unconditional divisibility simulations `AC⁰[k]-Frege ≤_p AC⁰[m]-Frege` and
`V⁰[k] ⊆ V⁰[m]` for every `k ∣ m`, strict circuit and bounded-arithmetic domination
`AC⁰[p], AC⁰[q] ⊊ AC⁰[p·q]` and `V⁰[p], V⁰[q] ⊊ V⁰[p·q]` for distinct primes `p ≠ q`, strict
propositional separation `AC⁰-Frege ⊊_p AC⁰[6]-Frege`, simultaneous polynomial refutation of
`MOD_2` and `MOD_3` Tseitin/Partition contradictions in `AC⁰[6]-Frege`, and universal constant-depth
threshold simulation `AC⁰[m]-Frege ≤_p TC⁰-Frege` for every modulus `m ≥ 1`.

## Proof-Complexity Boundary Note

Unconditional superpolynomial proof-size lower bounds for `AC⁰[p]`-Frege (`p` prime) remain a
major open problem in proof complexity; accordingly, between prime `AC⁰[p]-Frege` and composite
`AC⁰[p·q]-Frege` we establish unconditionally:
1. `AC⁰[p]-Frege ≤_p AC⁰[p·q]-Frege` and `AC⁰[q]-Frege ≤_p AC⁰[p·q]-Frege`,
2. Strict circuit domination `AC⁰[p] ⊊ AC⁰[p·q]` and `AC⁰[q] ⊊ AC⁰[p·q]`,
3. Strict bounded-arithmetic domination `V⁰[p] ⊊ V⁰[p·q]` and `V⁰[q] ⊊ V⁰[p·q]`,
4. Exponential `AC⁰[p]`-interpolant lower bounds against `MOD_q` vs. depth-`2` `AC⁰[p·q]` circuits,
5. Unconditional strict propositional domination `DAGRes ⊊_p AC⁰-Frege ⊊_p AC⁰[6]-Frege` and
   universal threshold containment `∀ m ≥ 1, AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`.
-/

set_option maxHeartbeats 400000

namespace PNP.CompositeModularFregeAndV0m

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeRefutations
open PNP.ModularFregeSeparations
open PNP.ModularFregeHierarchy
open PNP.FregeTreeAndLogDepth
open PNP.TC0Frege

private theorem mem_swap2 {α : Type} {a b x : α} (h : x ∈ [a, b]) : x ∈ [b, a] := by
  rcases List.mem_cons.mp h with rfl | h'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [List.mem_singleton.mp h']; exact List.mem_cons_self

/-! ## Section 1: Composite-Modulus Soundness & Circuit Divisibility Translation (`k ∣ m`) -/

/-- **Unconditional Choice-Free Soundness of Composite-Modulus `AC⁰[m]`-Frege (`ac0ModM_sound`):**
for any modulus `m ≥ 1` (prime or composite, e.g. `m = 6` or `m = 30`), every derivation in
`AC0ModPFregeDerivation m hm cnf d target` is semantically sound. -/
theorem ac0ModM_sound {m : Nat} {hm : 0 < m} {n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent m n} (π : AC0ModPFregeDerivation m hm cnf d target) :
    ∀ a : Fin n → Bool, cnf.eval a = true → target.eval a = true :=
  ac0ModPFrege_sound π

/-- Unconditional refutation soundness for composite-modulus `AC⁰[m]`-Frege. -/
theorem ac0ModM_refutation_sound {m : Nat} {hm : 0 < m} {n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0ModPFregeRefutation m hm cnf d) : cnf.Unsatisfiable :=
  ac0ModPFrege_refutation_sound π

/-- Lift a residue `r : Fin k` and quotient offset `t : Fin q` to `r + t * k : Fin (k * q)`. -/
def liftModKResidue {k q : Nat} (r : Fin k) (t : Fin q) : Fin (k * q) :=
  ⟨r.val + t.val * k, by
    have h1 : t.val + 1 ≤ q := t.isLt
    have h2 : (t.val + 1) * k ≤ q * k := Nat.mul_le_mul_right k h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q k] at h2
    omega⟩

/-- Arithmetic characterization of modular divisibility: for `0 < k`, `0 < q`, `r < k`,
`c % k = r ↔ ∃ t : Fin q, c % (k * q) = r + t * k`. -/
theorem mod_k_iff_exists_mod_mul {k q : Nat} (hk : 0 < k) (hq : 0 < q) (r : Fin k) (c : Nat) :
    c % k = r.val ↔ ∃ t : Fin q, c % (k * q) = (liftModKResidue r t).val := by
  have hm : 0 < k * q := Nat.mul_pos hk hq
  constructor
  · intro hmod
    let u := c % (k * q)
    have hu_lt : u < k * q := Nat.mod_lt c hm
    let tval := u / k
    have ht_lt : tval < q := by
      dsimp only [tval]; rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm]
      exact hu_lt
    refine ⟨⟨tval, ht_lt⟩, ?_⟩
    dsimp only [liftModKResidue, tval]
    have hrem : u % k = r.val := by
      dsimp only [u]; rw [Nat.mod_mul_right_mod, hmod]
    have hdm := Nat.div_add_mod u k
    rw [hrem, Nat.mul_comm] at hdm; omega
  · rintro ⟨t, ht⟩
    have h1 : c % k = (c % (k * q)) % k := (Nat.mod_mul_right_mod c k q).symm
    rw [h1, ht]
    dsimp only [liftModKResidue]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Disjunct list of `modKInModMGate r fs`. -/
def modKDisjuncts {k q n : Nat} (r : Fin k) (fs : List (AC0ModPFormula (k * q) n)) :
    List (AC0ModPFormula (k * q) n) :=
  (List.finRange q).map fun t => .modPGate (liftModKResidue r t) fs

/-- Express a `MOD_{k, r}` gate over `fs` as a `q`-way disjunction of `MOD_{k·q, r + t·k}` gates. -/
def modKInModMGate {k q n : Nat} (r : Fin k) (fs : List (AC0ModPFormula (k * q) n)) :
    AC0ModPFormula (k * q) n :=
  .bigOr (modKDisjuncts r fs)

mutual
  /-- Compile any `AC0ModPFormula k n` into a semantically identical `AC0ModPFormula (k * q) n`
  by expanding each `MOD_{k, r}` gate into a `q`-way disjunction of `MOD_{k·q, r + t·k}` gates. -/
  def translateModKToModM {k q n : Nat} : AC0ModPFormula k n → AC0ModPFormula (k * q) n
    | .var i => .var i
    | .const b => .const b
    | .neg φ => .neg (translateModKToModM φ)
    | .bigOr fs => .bigOr (translateModKToModMList fs)
    | .bigAnd fs => .bigAnd (translateModKToModMList fs)
    | .modPGate r fs => modKInModMGate r (translateModKToModMList fs)

  /-- List-level companion to `translateModKToModM`. -/
  def translateModKToModMList {k q n : Nat} :
      List (AC0ModPFormula k n) → List (AC0ModPFormula (k * q) n)
    | [] => []
    | φ :: fs => translateModKToModM φ :: translateModKToModMList fs
end

/-- `translateModKToModMList` equals `List.map translateModKToModM`. -/
theorem translateModKToModMList_eq_map {k q n : Nat} :
    ∀ fs : List (AC0ModPFormula k n),
      translateModKToModMList (q := q) fs = fs.map translateModKToModM
  | [] => rfl
  | φ :: fs => by
      simp only [translateModKToModMList, List.map_cons, translateModKToModMList_eq_map fs]

/-- Semantic evaluation of `modKInModMGate r fs` checks `countP % k = r.val`. -/
theorem modKInModMGate_eval {k q n : Nat} (hk : 0 < k) (hq : 0 < q) (r : Fin k)
    (fs : List (AC0ModPFormula (k * q) n)) (a : Fin n → Bool) :
    (modKInModMGate r fs).eval a = decide (fs.countP (fun c => c.eval a) % k = r.val) := by
  dsimp only [modKInModMGate, AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListAny_eq]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_iff, mod_k_iff_exists_mod_mul hk hq r]
  constructor
  · rintro ⟨φ, hφ, htrue⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hφ
    dsimp only [AC0ModPCircuit.eval] at htrue; rw [AC0ModPCircuit.evalListCount_eq, decide_eq_true_iff] at htrue
    exact ⟨t, htrue⟩
  · rintro ⟨t, ht⟩
    refine ⟨.modPGate (liftModKResidue r t) fs,
      List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩
    dsimp only [AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListCount_eq, decide_eq_true_iff]
    exact ht

mutual
  /-- Exact semantic preservation of `translateModKToModM`. -/
  theorem translateModKToModM_eval {k q n : Nat} (hk : 0 < k) (hq : 0 < q) (a : Fin n → Bool) :
      ∀ φ : AC0ModPFormula k n, (translateModKToModM (q := q) φ).eval a = φ.eval a
    | .var _ | .const _ => rfl
    | .neg φ => by
        dsimp only [translateModKToModM, AC0ModPCircuit.eval]; rw [translateModKToModM_eval hk hq a φ]
    | .bigOr fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListAny_eq, AC0ModPCircuit.evalListAny_eq,
          translateModKToModMList_eq_map, List.any_map]
        exact translateModKToModM_any_eq hk hq a fs
    | .bigAnd fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListAll_eq, AC0ModPCircuit.evalListAll_eq,
          translateModKToModMList_eq_map, List.all_map]
        exact translateModKToModM_all_eq hk hq a fs
    | .modPGate r fs => by
        dsimp only [translateModKToModM]; rw [modKInModMGate_eval hk hq r _ a]
        dsimp only [AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListCount_eq, translateModKToModMList_eq_map, List.countP_map]
        congr 1
        rw [translateModKToModM_count_eq hk hq a fs]

  private theorem translateModKToModM_any_eq {k q n : Nat} (hk : 0 < k) (hq : 0 < q)
      (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula k n),
        fs.any ((fun c => c.eval a) ∘ translateModKToModM (q := q)) = fs.any (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.any_cons, Function.comp_apply, translateModKToModM_eval hk hq a φ,
          translateModKToModM_any_eq hk hq a fs]

  private theorem translateModKToModM_all_eq {k q n : Nat} (hk : 0 < k) (hq : 0 < q)
      (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula k n),
        fs.all ((fun c => c.eval a) ∘ translateModKToModM (q := q)) = fs.all (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.all_cons, Function.comp_apply, translateModKToModM_eval hk hq a φ,
          translateModKToModM_all_eq hk hq a fs]

  private theorem translateModKToModM_count_eq {k q n : Nat} (hk : 0 < k) (hq : 0 < q)
      (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula k n),
        fs.countP ((fun c => c.eval a) ∘ translateModKToModM (q := q)) =
          fs.countP (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.countP_cons, Function.comp_apply, translateModKToModM_eval hk hq a φ,
          translateModKToModM_count_eq hk hq a fs]
end

/-- Exact depth bound of `modKInModMGate r fs`: `≤ 2 + listMaxDepth fs`. -/
theorem modKInModMGate_depth_le {k q n : Nat} (r : Fin k)
    (fs : List (AC0ModPFormula (k * q) n)) :
    (modKInModMGate r fs).depth ≤ 2 + AC0ModPCircuit.depth.listMaxDepth fs := by
  dsimp only [modKInModMGate, modKDisjuncts, AC0ModPCircuit.depth]
  have hmax : AC0ModPCircuit.depth.listMaxDepth
      ((List.finRange q).map fun t => AC0ModPCircuit.modPGate (liftModKResidue r t) fs) ≤
      1 + AC0ModPCircuit.depth.listMaxDepth fs :=
    AC0ModPCircuit.listMaxDepth_le _ _ fun φ hφ => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hφ
      exact Nat.le_refl _
  omega

/-- Exact size of `modKInModMGate r fs`: `1 + q * (1 + listSumSize fs)`. -/
theorem modKInModMGate_size {k q n : Nat} (r : Fin k)
    (fs : List (AC0ModPFormula (k * q) n)) :
    (modKInModMGate r fs).size = 1 + q * (1 + AC0ModPCircuit.size.listSumSize fs) := by
  dsimp only [modKInModMGate, modKDisjuncts, AC0ModPCircuit.size]
  have hsum : ∀ l : List (Fin q),
      AC0ModPCircuit.size.listSumSize (l.map fun t => AC0ModPCircuit.modPGate (liftModKResidue r t) fs) =
        l.length * (1 + AC0ModPCircuit.size.listSumSize fs) := by
    intro l; induction l with
    | nil => simp [AC0ModPCircuit.size.listSumSize]
    | cons _ ls ih =>
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  rw [hsum, List.length_finRange]

mutual
  /-- Depth bound for `translateModKToModM`: `(translateModKToModM φ).depth ≤ 2 * φ.depth`. -/
  theorem translateModKToModM_depth_le {k q n : Nat} :
      ∀ φ : AC0ModPFormula k n, (translateModKToModM (q := q) φ).depth ≤ 2 * φ.depth
    | .var _ | .const _ => Nat.zero_le 0
    | .neg φ => translateModKToModM_depth_le φ
    | .bigOr fs | .bigAnd fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.depth]
        have h := translateModKToModM_maxDepth_le (q := q) fs; omega
    | .modPGate r fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.depth]
        have h1 := modKInModMGate_depth_le r (translateModKToModMList (q := q) fs)
        have h2 := translateModKToModM_maxDepth_le (q := q) fs; omega

  /-- List max-depth bound for `translateModKToModMList`. -/
  theorem translateModKToModM_maxDepth_le {k q n : Nat} :
      ∀ fs : List (AC0ModPFormula k n),
        AC0ModPCircuit.depth.listMaxDepth (translateModKToModMList (q := q) fs) ≤
          2 * AC0ModPCircuit.depth.listMaxDepth fs
    | [] => Nat.zero_le 0
    | φ :: fs => by
        dsimp only [translateModKToModMList, AC0ModPCircuit.depth.listMaxDepth]
        have h1 := translateModKToModM_depth_le (q := q) φ
        have h2 := translateModKToModM_maxDepth_le (q := q) fs; omega
end

mutual
  /-- Polynomial-in-`S` (linear for fixed `q, d`) size bound:
  `(translateModKToModM φ).size ≤ (2 * q + 1) ^ φ.depth * φ.size`. -/
  theorem translateModKToModM_size_le {k q n : Nat} :
      ∀ φ : AC0ModPFormula k n,
        (translateModKToModM (q := q) φ).size ≤ (2 * q + 1) ^ φ.depth * φ.size
    | .var _ | .const _ => by simp [translateModKToModM, AC0ModPCircuit.size, AC0ModPCircuit.depth]
    | .neg φ => by
        dsimp only [translateModKToModM, AC0ModPCircuit.size, AC0ModPCircuit.depth]
        have h := translateModKToModM_size_le (q := q) φ
        have hpos : 1 ≤ (2 * q + 1) ^ φ.depth := Nat.pow_pos (by omega)
        rw [Nat.mul_add, Nat.mul_one]; omega
    | .bigOr fs | .bigAnd fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.size, AC0ModPCircuit.depth]
        have hsum := translateModKToModM_sumSize_le (q := q) fs
        have hpos : 1 ≤ (2 * q + 1) ^ (1 + AC0ModPCircuit.depth.listMaxDepth fs) :=
          Nat.pow_pos (by omega)
        have hpow : (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs ≤
            (2 * q + 1) ^ (1 + AC0ModPCircuit.depth.listMaxDepth fs) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hmul := Nat.mul_le_mul_right (AC0ModPCircuit.size.listSumSize fs) hpow
        rw [Nat.mul_add, Nat.mul_one]; omega
    | .modPGate r fs => by
        dsimp only [translateModKToModM, AC0ModPCircuit.size, AC0ModPCircuit.depth]; rw [modKInModMGate_size]
        have hsum := translateModKToModM_sumSize_le (q := q) fs
        have hbase : 1 ≤ (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs := Nat.pow_pos (by omega)
        have hpow : (2 * q + 1) ^ (1 + AC0ModPCircuit.depth.listMaxDepth fs) =
            (2 * q + 1) * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs := by
          rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_add, Nat.mul_one]
        have h1 : 1 + q ≤ (2 * q + 1) * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs := by
          have : (2 * q + 1) * 1 ≤ (2 * q + 1) * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs :=
            Nat.mul_le_mul_left _ hbase
          omega
        have h2 : q * AC0ModPCircuit.size.listSumSize (translateModKToModMList (q := q) fs) ≤
            (2 * q + 1) * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs *
              AC0ModPCircuit.size.listSumSize fs := by
          calc q * AC0ModPCircuit.size.listSumSize (translateModKToModMList (q := q) fs)
              ≤ q * ((2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs *
                  AC0ModPCircuit.size.listSumSize fs) := Nat.mul_le_mul_left q hsum
            _ = (q * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs) *
                  AC0ModPCircuit.size.listSumSize fs := (Nat.mul_assoc _ _ _).symm
            _ ≤ ((2 * q + 1) * (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs) *
                  AC0ModPCircuit.size.listSumSize fs :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        rw [Nat.mul_add, Nat.mul_one]; omega

  /-- List sum-size bound for `translateModKToModMList`. -/
  theorem translateModKToModM_sumSize_le {k q n : Nat} :
      ∀ fs : List (AC0ModPFormula k n),
        AC0ModPCircuit.size.listSumSize (translateModKToModMList (q := q) fs) ≤
          (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs * AC0ModPCircuit.size.listSumSize fs
    | [] => by simp [translateModKToModMList, AC0ModPCircuit.size.listSumSize]
    | φ :: fs => by
        dsimp only [translateModKToModMList, AC0ModPCircuit.size.listSumSize,
          AC0ModPCircuit.depth.listMaxDepth]
        have h1 := translateModKToModM_size_le (q := q) φ
        have h2 := translateModKToModM_sumSize_le (q := q) fs
        have hp1 : (2 * q + 1) ^ φ.depth ≤
            (2 * q + 1) ^ max φ.depth (AC0ModPCircuit.depth.listMaxDepth fs) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hp2 : (2 * q + 1) ^ AC0ModPCircuit.depth.listMaxDepth fs ≤
            (2 * q + 1) ^ max φ.depth (AC0ModPCircuit.depth.listMaxDepth fs) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        have hm1 := Nat.le_trans h1 (Nat.mul_le_mul_right φ.size hp1)
        have hm2 := Nat.le_trans h2 (Nat.mul_le_mul_right _ hp2)
        rw [Nat.mul_add]; omega
end

/-- `translateModKToModM` maps CNF clauses identically to `clauseToAC0ModP`. -/
theorem translateModKToModM_clause {k q n : Nat} (c : Clause n) :
    translateModKToModM (k := k) (q := q) (clauseToAC0ModP c) = clauseToAC0ModP c := by
  dsimp only [clauseToAC0ModP, translateModKToModM]; rw [translateModKToModMList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_apply, litToAC0ModP]
  cases l.sign <;> rfl

/-- **Circuit Divisibility Simulation (`ac0ModM_circuit_simulates_divisor`):**
whenever `k ∣ m` (`0 < k`, `0 < m`), every `AC⁰[k]` circuit of depth `≤ d` and size `≤ S` compiles
to a semantically identical `AC⁰[m]` circuit of depth `≤ 2 * d` and size `≤ (2 * (m / k) + 1)^d * S`. -/
theorem ac0ModM_circuit_simulates_divisor {k m n d S : Nat} (hk : 0 < k) (hm : 0 < m)
    (hdiv : k ∣ m) (C : AC0ModPCircuit k n) (hd : C.depth ≤ d) (hs : C.size ≤ S) :
    ∃ C' : AC0ModPCircuit m n,
      C'.depth ≤ 2 * d ∧
      C'.size ≤ (2 * (m / k) + 1) ^ d * S ∧
      ∀ a : Fin n → Bool, C'.eval a = C.eval a := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : 0 < q := by cases q with | zero => simp at hm | succ _ => exact Nat.succ_pos _
  have hdiv_eq : k * q / k = q := Nat.mul_div_right q hk
  rw [hdiv_eq]
  refine ⟨translateModKToModM (q := q) C, ?_, ?_, fun a => translateModKToModM_eval hk hq a C⟩
  · have h := translateModKToModM_depth_le (q := q) C; omega
  · have h1 := translateModKToModM_size_le (q := q) C
    have h2 : (2 * q + 1) ^ C.depth ≤ (2 * q + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 hs)

/-- **`AC⁰[m]` Computes `MOD_k` at Depth `2` and Linear Size Whenever `k ∣ m`:** -/
theorem ac0ModM_computes_modK {k m : Nat} (hk : 0 < k) (hm : 0 < m) (hdiv : k ∣ m) (n : Nat) :
    ∃ C : AC0ModPCircuit m n,
      C.depth ≤ 2 ∧
      C.size ≤ (2 * (m / k) + 1) * (n + 1) ∧
      ∀ x : Fin n → Bool, C.eval x = modQFin k n x := by
  obtain ⟨C, hd, hs, hev⟩ := ac0ModM_circuit_simulates_divisor hk hm hdiv
    (modQGateFormula k n hk) (Nat.le_of_eq (modQGateFormula_depth k n hk))
    (Nat.le_of_eq (modQGateFormula_size k n hk))
  refine ⟨C, hd, by simpa using hs, fun x => ?_⟩
  rw [hev x, ac0ModQ_formula_computes_modQFin k n hk x]

/-- **Unconditional Strict Circuit Domination `AC⁰[p] ⊊ AC⁰[p·q]` and `AC⁰[q] ⊊ AC⁰[p·q]`:**
for distinct primes `p ≠ q`, `AC⁰[p·q]` simulates all `AC⁰[p]` and `AC⁰[q]` circuits and computes
both `MOD_p` and `MOD_q` in depth `2` and linear size, whereas neither `AC⁰[p]` nor `AC⁰[q]` can
compute the other prime's modular gate in constant depth and polynomial size. -/
theorem ac0ModP_strictly_below_ac0ModPQ_circuits (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∀ (n d S : Nat) (C : AC0ModPCircuit p n), C.depth ≤ d → C.size ≤ S →
      ∃ C' : AC0ModPCircuit (p * q) n,
        C'.depth ≤ 2 * d ∧ C'.size ≤ (2 * q + 1) ^ d * S ∧ ∀ x, C'.eval x = C.eval x) ∧
    (∀ (n d S : Nat) (C : AC0ModPCircuit q n), C.depth ≤ d → C.size ≤ S →
      ∃ C' : AC0ModPCircuit (p * q) n,
        C'.depth ≤ 2 * d ∧ C'.size ≤ (2 * p + 1) ^ d * S ∧ ∀ x, C'.eval x = C.eval x) ∧
    (∀ n, ∃ C : AC0ModPCircuit (p * q) n, C.depth ≤ 2 ∧ C.size ≤ (2 * p + 1) * (n + 1) ∧
      ∀ x, C.eval x = modQFin q n x) ∧
    (∀ n, ∃ C : AC0ModPCircuit (p * q) n, C.depth ≤ 2 ∧ C.size ≤ (2 * q + 1) * (n + 1) ∧
      ∀ x, C.eval x = modQFin p n x) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
    (∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit q n),
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
      ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin p n x) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  refine ⟨fun n d S C hd hs => ?_, fun n d S C hd hs => ?_, fun n => ?_, fun n => ?_,
    fun d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
    fun d k C hd hs => modQ_not_in_ac0ModP hp hne.symm d k C hd hs⟩
  · have h := ac0ModM_circuit_simulates_divisor hp.pos hpq (dvd_mul_right p q) C hd hs
    rwa [Nat.mul_div_right q hp.pos] at h
  · have h := ac0ModM_circuit_simulates_divisor hq.pos hpq (dvd_mul_left q p) C hd hs
    rwa [Nat.mul_div_cancel p hq.pos] at h
  · have h := ac0ModM_computes_modK hq.pos hpq (dvd_mul_left q p) n
    rwa [Nat.mul_div_cancel p hq.pos] at h
  · have h := ac0ModM_computes_modK hp.pos hpq (dvd_mul_right p q) n
    rwa [Nat.mul_div_right q hp.pos] at h

/-! ## Section 2: Constructive Divisibility `p`-Simulation `AC⁰[k]-Frege ≤_p AC⁰[m]-Frege` -/

private theorem ac0ModPRun_eq_append_map {m n : Nat} (hm : 0 < m) :
    ∀ (prev : List (AC0ModPSequent m n)) (ss : List (AC0ModPFregeStep m n)),
      ac0ModPRun hm prev ss = prev ++ ss.map (AC0ModPFregeStep.sequent hm)
  | prev, [] => by simp [ac0ModPRun]
  | prev, s :: ss => by
      simp only [ac0ModPRun, List.map_cons, ac0ModPRun_eq_append_map hm (prev ++ [s.sequent hm]) ss,
        List.append_assoc, List.singleton_append]

private theorem ac0ModPRun_nil_eq_map {m n : Nat} (hm : 0 < m)
    (ss : List (AC0ModPFregeStep m n)) :
    ac0ModPRun hm [] ss = ss.map (AC0ModPFregeStep.sequent hm) := by
  simpa using ac0ModPRun_eq_append_map hm [] ss

private theorem ac0ModPStepsValid_append {m n : Nat} (hm : 0 < m) (cnf : CNF n) :
    ∀ (prev : List (AC0ModPSequent m n)) (a b : List (AC0ModPFregeStep m n)),
      ac0ModPStepsValid hm cnf prev (a ++ b) =
        (ac0ModPStepsValid hm cnf prev a && ac0ModPStepsValid hm cnf (ac0ModPRun hm prev a) b)
  | _, [], _ => by simp [ac0ModPStepsValid, ac0ModPRun]
  | prev, s :: a, b => by
      simp only [List.cons_append, ac0ModPStepsValid, ac0ModPRun,
        ac0ModPStepsValid_append hm cnf (prev ++ [s.sequent hm]) a b, Bool.and_assoc]

private def ModPDerivesL {m n : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (d w : Nat)
    (Ss : List (AC0ModPSequent m n)) (k : Nat) : Prop :=
  ∀ pre : List (AC0ModPFregeStep m n), ac0ModPStepsValid hm cnf [] pre = true →
    (∀ A ∈ avail, A ∈ pre.map (AC0ModPFregeStep.sequent hm)) →
    ∃ ext : List (AC0ModPFregeStep m n),
      ac0ModPStepsValid hm cnf [] (pre ++ ext) = true ∧ ext.length ≤ k ∧
      (∀ s ∈ ext, (s.sequent hm).depth ≤ d ∧ (s.sequent hm).size ≤ w) ∧
      ∀ S ∈ Ss, S ∈ (pre ++ ext).map (AC0ModPFregeStep.sequent hm)

private abbrev ModPDerives {m n : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (d w : Nat)
    (S : AC0ModPSequent m n) (k : Nat) : Prop :=
  ModPDerivesL hm cnf avail d w [S] k

private theorem modPDerivesL_nil {m n : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (d w : Nat) :
    ModPDerivesL hm cnf avail d w [] 0 := by
  intro pre hpre _
  refine ⟨[], by simpa using hpre, Nat.le_refl 0, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem modPDerivesL_cons {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k₁ k₂ : Nat}
    {S : AC0ModPSequent m n} {Ss : List (AC0ModPSequent m n)}
    (h₁ : ModPDerives hm cnf avail d w S k₁)
    (h₂ : ModPDerivesL hm cnf avail d w Ss k₂) :
    ModPDerivesL hm cnf avail d w (S :: Ss) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨ext₁, hv₁, hl₁, hs₁, hm₁⟩ := h₁ pre hpre hav
  have hav₁ : ∀ A ∈ avail, A ∈ (pre ++ ext₁).map (AC0ModPFregeStep.sequent hm) := fun A hA => by
    rw [List.map_append]; exact List.mem_append_left _ (hav A hA)
  obtain ⟨ext₂, hv₂, hl₂, hs₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav₁
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], by rw [List.length_append]; omega,
    fun s hs => by
      rcases List.mem_append.mp hs with h | h
      · exact hs₁ s h
      · exact hs₂ s h,
    fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · rw [← List.append_assoc, List.map_append]
        exact List.mem_append_left _ (hm₁ _ List.mem_cons_self)
      · rw [← List.append_assoc]; exact hm₂ T hT'⟩

private theorem modPDerivesL_step {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k : Nat} {Ss : List (AC0ModPSequent m n)}
    (S : AC0ModPSequent m n) (h : ModPDerivesL hm cnf avail d w Ss k)
    (hstep : ∀ tr : List (AC0ModPSequent m n), (∀ T ∈ Ss, T ∈ tr) →
      ∃ s : AC0ModPFregeStep m n, s.isValid hm cnf tr = true ∧ s.sequent hm = S)
    (hd : S.depth ≤ d) (hw : S.size ≤ w) :
    ModPDerives hm cnf avail d w S (k + 1) := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hs, hm'⟩ := h pre hpre hav
  obtain ⟨s, hsv, hseq⟩ := hstep _ hm'
  refine ⟨ext ++ [s], ?_, by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · rw [← List.append_assoc, ac0ModPStepsValid_append, hv, Bool.true_and, ac0ModPRun_nil_eq_map]
    simp only [ac0ModPStepsValid, hsv, Bool.and_self]
  · intro t ht
    rcases List.mem_append.mp ht with h' | h'
    · exact hs t h'
    · rw [List.mem_singleton.mp h', hseq]; exact ⟨hd, hw⟩
  · intro T hT
    rw [List.mem_singleton.mp hT, ← List.append_assoc, List.map_append, List.map_singleton, hseq]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem modPDerives_of_step {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w : Nat} (s : AC0ModPFregeStep m n)
    (hval : ∀ tr : List (AC0ModPSequent m n), s.isValid hm cnf tr = true)
    (hd : (s.sequent hm).depth ≤ d) (hw : (s.sequent hm).size ≤ w) :
    ModPDerives hm cnf avail d w (s.sequent hm) 1 :=
  modPDerivesL_step (s.sequent hm) (modPDerivesL_nil hm cnf avail d w)
    (fun tr _ => ⟨s, hval tr, rfl⟩) hd hw

private theorem modPDerives_struct {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k : Nat} {S : AC0ModPSequent m n}
    {Γ' Δ' : List (AC0ModPFormula m n)} (h : ModPDerives hm cnf avail d w S k)
    (hL : ∀ φ ∈ S.lhs, φ ∈ Γ') (hR : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hd : (AC0ModPSequent.mk Γ' Δ').depth ≤ d) (hw : (AC0ModPSequent.mk Γ' Δ').size ≤ w) :
    ModPDerives hm cnf avail d w ⟨Γ', Δ'⟩ (k + 1) := by
  refine modPDerivesL_step ⟨Γ', Δ'⟩ h (fun tr htr => ?_) hd hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr S (List.mem_singleton.mpr rfl))
  refine ⟨.struct i Γ' Δ', ?_, rfl⟩
  dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]; rw [hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hL, hR⟩

private theorem modPDerives_cut {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k₁ k₂ : Nat}
    (φ : AC0ModPFormula m n) {Γ Δ : List (AC0ModPFormula m n)}
    (h₁ : ModPDerives hm cnf avail d w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : ModPDerives hm cnf avail d w ⟨φ :: Γ, Δ⟩ k₂)
    (hd : (AC0ModPSequent.mk Γ Δ).depth ≤ d) (hw : (AC0ModPSequent.mk Γ Δ).size ≤ w) :
    ModPDerives hm cnf avail d w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  refine modPDerivesL_step ⟨Γ, Δ⟩ (modPDerivesL_cons h₁ h₂) (fun tr htr => ?_) hd hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem
    (htr _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨.cut i j φ Γ Δ, ?_, rfl⟩
  dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]; rw [hi, hj]
  simp

private theorem modPDerives_orR_idx {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k : Nat} {idx : Nat}
    {fs Γ Δ : List (AC0ModPFormula m n)} (hidx : idx < fs.length)
    (h : ModPDerives hm cnf avail d w ⟨Γ, fs.getD idx (.const false) :: Δ⟩ k)
    (hd : (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).depth ≤ d)
    (hw : (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).size ≤ w) :
    ModPDerives hm cnf avail d w ⟨Γ, .bigOr fs :: Δ⟩ (k + 1) := by
  refine modPDerivesL_step ⟨Γ, .bigOr fs :: Δ⟩ h (fun tr htr => ?_) hd hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.orR i idx fs Γ Δ, ?_, rfl⟩
  dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]; simp only [hi, decide_eq_true hidx, Bool.true_and, decide_true]

private theorem modPDerives_orR_mem {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k : Nat} {g : AC0ModPFormula m n}
    {fs Γ Δ : List (AC0ModPFormula m n)} (hg : g ∈ fs)
    (h : ModPDerives hm cnf avail d w ⟨Γ, g :: Δ⟩ k)
    (hd : (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).depth ≤ d)
    (hw : (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).size ≤ w) :
    ModPDerives hm cnf avail d w ⟨Γ, .bigOr fs :: Δ⟩ (k + 1) := by
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hg
  have hget : fs.getD idx (.const false) = g := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, heq]
  exact modPDerives_orR_idx hlt (by rwa [hget]) hd hw

private theorem exists_modP_orL_idxs {m n : Nat} (tr : List (AC0ModPSequent m n))
    (Γ Δ : List (AC0ModPFormula m n)) :
    ∀ fs : List (AC0ModPFormula m n),
      (∀ f ∈ fs, (AC0ModPSequent.mk (f :: Γ) Δ) ∈ tr) →
      ∃ ks : List Nat, ks.length = fs.length ∧
        ∀ p ∈ ks.zip fs, ac0ModPGet tr p.1 = some ⟨p.2 :: Γ, Δ⟩
  | [], _ => ⟨[], rfl, fun _ hp => by cases hp⟩
  | f :: fs, h => by
      obtain ⟨ks, hl, ha⟩ :=
        exists_modP_orL_idxs tr Γ Δ fs fun g hg => h g (List.mem_cons_of_mem _ hg)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (h f List.mem_cons_self)
      refine ⟨i :: ks, by simp [hl], fun p hp => ?_⟩
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hi
      · exact ha p hp'

private theorem modPDerivesL_of_forall {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w B : Nat}
    {α : Type} (l : List α) (S : α → AC0ModPSequent m n)
    (h : ∀ x ∈ l, ModPDerives hm cnf avail d w (S x) B) :
    ModPDerivesL hm cnf avail d w (l.map S) (l.length * B) := by
  induction l with
  | nil => simpa using modPDerivesL_nil hm cnf avail d w
  | cons a l ih =>
      simp only [List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hc := modPDerivesL_cons h1 h2
      rw [Nat.add_comm B (l.length * B)] at hc; exact hc

private theorem modPDerives_orL_all {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w B : Nat}
    (fs Γ Δ : List (AC0ModPFormula m n))
    (h : ∀ f ∈ fs, ModPDerives hm cnf avail d w ⟨f :: Γ, Δ⟩ B)
    (hd : (AC0ModPSequent.mk (.bigOr fs :: Γ) Δ).depth ≤ d)
    (hw : (AC0ModPSequent.mk (.bigOr fs :: Γ) Δ).size ≤ w) :
    ModPDerives hm cnf avail d w ⟨.bigOr fs :: Γ, Δ⟩ (fs.length * B + 1) := by
  refine modPDerivesL_step ⟨.bigOr fs :: Γ, Δ⟩
    (modPDerivesL_of_forall fs (fun f => ⟨f :: Γ, Δ⟩) h) (fun tr htr => ?_) hd hw
  obtain ⟨ks, hlen, hall⟩ := exists_modP_orL_idxs tr Γ Δ fs fun f hf =>
    htr ⟨f :: Γ, Δ⟩ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  refine ⟨.orL ks fs Γ Δ, ?_, rfl⟩
  dsimp only [AC0ModPFregeStep.isValid]; rw [decide_eq_true hlen, Bool.true_and, List.all_eq_true]
  intro p hp; exact decide_eq_true (hall p hp)

private theorem modPDerives_steps_le {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w k₁ k₂ : Nat} {S : AC0ModPSequent m n}
    (h : ModPDerives hm cnf avail d w S k₁) (hk : k₁ ≤ k₂) :
    ModPDerives hm cnf avail d w S k₂ := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hs, hm'⟩ := h pre hpre hav
  exact ⟨ext, hv, Nat.le_trans hl hk, hs, hm'⟩

private theorem modPDerives_toRefutation {m n : Nat} {hm : 0 < m} {cnf : CNF n} {d w k : Nat}
    (h : ModPDerives hm cnf [] d w ⟨[], []⟩ k) (hw : 1 ≤ w) :
    ∃ π : AC0ModPFregeRefutation m hm cnf d, π.symbolSize ≤ (k + 1) * w + 1 := by
  obtain ⟨ext, hv, hl, hs, hmem⟩ := h [] rfl (fun _ ha => by cases ha)
  simp only [List.nil_append] at hv hmem
  have h0 : (⟨[], []⟩ : AC0ModPSequent m n) ∈ ext.map (AC0ModPFregeStep.sequent hm) :=
    hmem _ (List.mem_singleton.mpr rfl)
  obtain ⟨idx, hidx⟩ := List.getElem?_of_mem h0
  let finStep : AC0ModPFregeStep m n := .struct idx [] []
  have hfin_val : finStep.isValid hm cnf (ac0ModPRun hm [] ext) = true := by
    dsimp only [finStep, AC0ModPFregeStep.isValid, ac0ModPGet]; rw [ac0ModPRun_nil_eq_map, hidx]
    simp
  let steps := ext ++ [finStep]
  have hvalid : ac0ModPStepsValid hm cnf [] steps = true := by
    rw [ac0ModPStepsValid_append, hv, Bool.true_and]; simp only [ac0ModPStepsValid, hfin_val, Bool.and_self]
  have hlast : (ac0ModPRun hm [] steps).getD (steps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ :=
    ac0ModPRun_getD_last hm finStep ext
  have hall_ds : ∀ S ∈ ac0ModPRun hm [] steps, S.depth ≤ d ∧ S.size ≤ w := by
    rw [ac0ModPRun_nil_eq_map]
    intro S hS
    obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp hs_mem with h1 | h2
    · exact hs s h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨Nat.zero_le d, by simpa [finStep, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
        AC0ModPCircuit.size.listSumSize] using hw⟩
  have hfold_max : ∀ (l : List (AC0ModPSequent m n)) (acc : Nat),
      acc ≤ d → (∀ S ∈ l, S.depth ≤ d) → l.foldl (fun a S => max a S.depth) acc ≤ d := by
    intro l; induction l with
    | nil => intro acc ha _; exact ha
    | cons S ss ih =>
        intro acc ha hall; exact ih _ (Nat.max_le.mpr ⟨ha, hall S List.mem_cons_self⟩)
          fun T hT => hall T (List.mem_cons_of_mem _ hT)
  have hfold_sum : ∀ (l : List (AC0ModPSequent m n)) (acc : Nat),
      (∀ S ∈ l, S.size ≤ w) → l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * w := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons S ss ih =>
        intro acc hall; have h1 := hall S List.mem_cons_self
        have h2 := ih (acc + S.size) fun T hT => hall T (List.mem_cons_of_mem _ hT)
        simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢; omega
  let π : AC0ModPFregeRefutation m hm cnf d :=
    { steps := steps
      valid := hvalid
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_eq := hlast
      depth_le := hfold_max _ 0 (Nat.zero_le d) fun S hS => (hall_ds S hS).1 }
  refine ⟨π, ?_⟩
  dsimp only [AC0ModPFregeDerivation.symbolSize, π]
  have hsz := hfold_sum (ac0ModPRun hm [] steps) 0 fun S hS => (hall_ds S hS).2
  rw [ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at hsz
  have hslen : steps.length ≤ k + 1 := by
    simp only [steps, List.length_append, List.length_singleton]; omega
  have hmul := Nat.mul_le_mul_right w hslen; omega

/-- Bijective quotient-offset map for `prevMod` across `k ∣ k * q`. -/
private def prevQuot {k q : Nat} (hq : 0 < q) (r : Fin k) (t : Fin q) : Fin q :=
  if r.val = 0 then prevMod hq t else t

private def nextQuot {k q : Nat} (hq : 0 < q) (r : Fin k) (t : Fin q) : Fin q :=
  if r.val = 0 then nextMod hq t else t

private theorem prevMod_liftModKResidue {k q : Nat} (hk : 0 < k) (hq : 0 < q)
    (r : Fin k) (t : Fin q) :
    prevMod (Nat.mul_pos hk hq) (liftModKResidue r t) =
      liftModKResidue (prevMod hk r) (prevQuot hq r t) := by
  apply Fin.ext
  dsimp only [prevMod, liftModKResidue, prevQuot]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte, Nat.zero_add]
    have hpm : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hpm]
    by_cases ht0 : t.val = 0
    · simp only [ht0, Nat.zero_mul, Nat.zero_add]
      have hqt : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hqt, Nat.mod_eq_of_lt (by have := Nat.mul_pos hk hq; omega)]
      have hmul : (q - 1) * k + k = q * k := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : k ≤ q * k := Nat.le_mul_of_pos_left k hq; omega
      rw [Nat.mul_comm k q]; omega
    · have hpos : 1 ≤ t.val := by omega
      have hlt_tq : t.val - 1 < q := by omega
      have hqt : (t.val + q - 1) % q = t.val - 1 := by
        have heq : t.val + q - 1 = (t.val - 1) + q := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_tq]
      rw [hqt]
      have h1 : t.val * k = (t.val - 1) * k + k := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : k ≤ t.val * k := Nat.le_mul_of_pos_left k hpos; omega
      have hlt_m : k - 1 + (t.val - 1) * k < k * q := by
        have hle : t.val * k ≤ q * k := Nat.mul_le_mul_right k (Nat.le_of_lt t.isLt)
        rw [Nat.mul_comm k q]; omega
      have heq2 : t.val * k + k * q - 1 = (k - 1 + (t.val - 1) * k) + k * q := by omega
      rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_m]
  · simp only [hr0, ↓reduceIte]
    have hr_pos : 1 ≤ r.val := by omega
    have hr_lt : r.val - 1 < k := by omega
    have hrm : (r.val + k - 1) % k = r.val - 1 := by
      have heq : r.val + k - 1 = (r.val - 1) + k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    rw [hrm]
    have hlt_m : r.val - 1 + t.val * k < k * q := by
      have h := (liftModKResidue r t).isLt
      dsimp only [liftModKResidue] at h; omega
    have heq2 : r.val + t.val * k + k * q - 1 = (r.val - 1 + t.val * k) + k * q := by omega
    rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_m]

private theorem prevQuot_nextQuot {k q : Nat} (hq : 0 < q) (r : Fin k) (t : Fin q) :
    prevQuot hq r (nextQuot hq r t) = t := by
  apply Fin.ext
  dsimp only [prevQuot, nextQuot]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte, prevMod, nextMod]
    have h1 : (t.val + 1) % q + q - 1 = (t.val + 1) % q + (q - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : t.val + 1 + (q - 1) = t.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  · simp [hr0]

/-- Translate an `AC0ModPSequent k n` into an `AC0ModPSequent (k * q) n`. -/
def translateSeqModKToModM {k q n : Nat} (S : AC0ModPSequent k n) : AC0ModPSequent (k * q) n :=
  ⟨S.lhs.map translateModKToModM, S.rhs.map translateModKToModM⟩

/-- Depth bound for `translateSeqModKToModM`. -/
theorem translateSeqModKToModM_depth_le {k q n : Nat} (S : AC0ModPSequent k n) :
    (translateSeqModKToModM (q := q) S).depth ≤ 2 * S.depth := by
  dsimp only [translateSeqModKToModM, AC0ModPSequent.depth]
  rw [← translateModKToModMList_eq_map, ← translateModKToModMList_eq_map]
  have h1 := translateModKToModM_maxDepth_le (q := q) S.lhs
  have h2 := translateModKToModM_maxDepth_le (q := q) S.rhs; omega

/-- Size bound for `translateSeqModKToModM` at depth `≤ d`. -/
theorem translateSeqModKToModM_size_le {k q n d : Nat} (S : AC0ModPSequent k n)
    (hd : S.depth ≤ d) :
    (translateSeqModKToModM (q := q) S).size ≤ (2 * q + 1) ^ d * S.size := by
  dsimp only [translateSeqModKToModM, AC0ModPSequent.size]
  rw [← translateModKToModMList_eq_map, ← translateModKToModMList_eq_map]
  have hdL : AC0ModPCircuit.depth.listMaxDepth S.lhs ≤ d := by
    dsimp only [AC0ModPSequent.depth] at hd; omega
  have hdR : AC0ModPCircuit.depth.listMaxDepth S.rhs ≤ d := by
    dsimp only [AC0ModPSequent.depth] at hd; omega
  have h1 := Nat.le_trans (translateModKToModM_sumSize_le (q := q) S.lhs)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdL))
  have h2 := Nat.le_trans (translateModKToModM_sumSize_le (q := q) S.rhs)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdR))
  have hpos : 1 ≤ (2 * q + 1) ^ d := Nat.pow_pos (by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

private theorem getD_map_lt_modP {α β : Type} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (idx : Nat), idx < xs.length → (xs.map f).getD idx db = f (xs.getD idx da)
  | [], _, h => by cases h
  | _ :: _, 0, _ => rfl
  | _ :: xs, idx + 1, h => getD_map_lt_modP f da db xs idx (Nat.lt_of_succ_lt_succ h)

private theorem modPDerives_avail {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w : Nat} {S : AC0ModPSequent m n}
    (hS : S ∈ avail) : ModPDerives hm cnf avail d w S 0 := by
  intro pre hpre hav
  refine ⟨[], by simpa using hpre, Nat.le_refl 0, (fun _ h => by cases h), fun T hT => ?_⟩
  rw [List.mem_singleton.mp hT, List.append_nil]; exact hav S hS

private theorem modPDerivesL_of_avail {m n : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {d w : Nat} {Ss : List (AC0ModPSequent m n)}
    (hSs : ∀ S ∈ Ss, S ∈ avail) : ModPDerivesL hm cnf avail d w Ss 0 := by
  intro pre hpre hav
  refine ⟨[], by simpa using hpre, Nat.le_refl 0, (fun _ h => by cases h), fun T hT => ?_⟩
  rw [List.append_nil]; exact hav T (hSs T hT)

private theorem modKDisjuncts_listSumSize {k q n : Nat} (r : Fin k)
    (fs : List (AC0ModPFormula (k * q) n)) :
    AC0ModPCircuit.size.listSumSize (modKDisjuncts r fs) =
      q * (1 + AC0ModPCircuit.size.listSumSize fs) := by
  have h := modKInModMGate_size r fs
  dsimp only [modKInModMGate, AC0ModPCircuit.size] at h; omega

private theorem modKDisjuncts_listMaxDepth_le {k q n : Nat} (r : Fin k)
    (fs : List (AC0ModPFormula (k * q) n)) :
    AC0ModPCircuit.depth.listMaxDepth (modKDisjuncts r fs) ≤
      1 + AC0ModPCircuit.depth.listMaxDepth fs := by
  have h := modKInModMGate_depth_le r fs
  dsimp only [modKInModMGate, AC0ModPCircuit.depth] at h; omega

private theorem size_translateModKToModM_modPGate {k q n : Nat} (r : Fin k)
    (fs : List (AC0ModPFormula k n)) :
    (translateModKToModM (q := q) (.modPGate r fs)).size =
      1 + q * (1 + AC0ModPCircuit.size.listSumSize (fs.map (translateModKToModM (q := q)))) := by
  simp only [translateModKToModM, translateModKToModMList_eq_map, modKInModMGate_size]

private theorem sim_modPExhaust_aux {k q n : Nat} (hk : 0 < k) (hq : 0 < q)
    (cnf : CNF n) (avail : List (AC0ModPSequent (k * q) n)) (d w : Nat)
    (fs' : List (AC0ModPFormula (k * q) n))
    (hd : 2 + AC0ModPCircuit.depth.listMaxDepth fs' ≤ d)
    (hw : (2 * k * q + 4) * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) + 8 ≤ w) :
    let allG : List (AC0ModPFormula (k * q) n) :=
      (List.finRange k).map fun r => modKInModMGate r fs'
    ∀ (us : List (Fin (k * q))),
      us.length ≤ k * q →
      ModPDerives (Nat.mul_pos hk hq) cnf avail d w
        ⟨[], us.map (fun u => .modPGate u fs') ++ allG⟩ (4 * (k * q - us.length) + 2) →
      ModPDerives (Nat.mul_pos hk hq) cnf avail d w ⟨[], allG⟩ (4 * (k * q) + 2) := by
  intro allG us; have hm := Nat.mul_pos hk hq
  have hG_sz : ∀ r : Fin k, (modKInModMGate r fs').size =
      1 + q * (1 + AC0ModPCircuit.size.listSumSize fs') := fun r => modKInModMGate_size r fs'
  let Gsz := 1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')
  have h1G_sz : 1 + AC0ModPCircuit.size.listSumSize fs' ≤ Gsz := by
    dsimp only [Gsz]
    have := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq; omega
  have hallG_sz : AC0ModPCircuit.size.listSumSize allG = k * Gsz := by
    have haux : ∀ l : List (Fin k),
        AC0ModPCircuit.size.listSumSize (l.map fun r => modKInModMGate r fs') = l.length * Gsz := by
      intro l; induction l with
      | nil => simp [AC0ModPCircuit.size.listSumSize]
      | cons r rs ih =>
          simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, hG_sz, ih, List.length_cons,
            Nat.add_mul, Nat.one_mul]
          dsimp only [Gsz]; omega
    dsimp only [allG]; rw [haux, List.length_finRange]
  have hgates_sz : ∀ l : List (Fin (k * q)),
      AC0ModPCircuit.size.listSumSize (l.map fun u => AC0ModPCircuit.modPGate u fs') =
        l.length * (1 + AC0ModPCircuit.size.listSumSize fs') := by
    intro l; induction l with
    | nil => simp [AC0ModPCircuit.size.listSumSize]
    | cons _ ls ih =>
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have hallG_dp : AC0ModPCircuit.depth.listMaxDepth allG ≤ d :=
    AC0ModPCircuit.listMaxDepth_le _ _ fun φ hφ => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hφ
      exact Nat.le_trans (modKInModMGate_depth_le r fs') hd
  have hgates_dp : ∀ l : List (Fin (k * q)),
      AC0ModPCircuit.depth.listMaxDepth (l.map fun u => AC0ModPCircuit.modPGate u fs') ≤ d := by
    intro l; exact AC0ModPCircuit.listMaxDepth_le _ _ fun φ hφ => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hφ
      dsimp only [AC0ModPCircuit.depth]; omega
  have hseq_sz_le : ∀ (extL : Nat) (l : List (Fin (k * q))),
      extL ≤ 2 → l.length ≤ k * q →
      extL * Gsz + AC0ModPCircuit.size.listSumSize
          (l.map (fun v => AC0ModPCircuit.modPGate v fs') ++ allG) + 1 ≤ w := by
    intro extL l hext hl; rw [listSumSize_append, hgates_sz, hallG_sz]
    have h1 : l.length * (1 + AC0ModPCircuit.size.listSumSize fs') ≤ (k * q) * Gsz :=
      Nat.mul_le_mul hl h1G_sz
    have h2 : k * Gsz ≤ (k * q) * Gsz := Nat.mul_le_mul_right Gsz (Nat.le_mul_of_pos_right k hq)
    have h3 : extL * Gsz ≤ 2 * Gsz := Nat.mul_le_mul_right Gsz hext
    have htot : (2 * k * q + 4) * Gsz = (k * q) * Gsz + (k * q) * Gsz + 4 * Gsz := by ring
    dsimp only [Gsz] at hw htot h1 h2 h3 ⊢; omega
  induction us with
  | nil =>
      intro _ h0; simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero] at h0
      exact h0
  | cons u us' ih =>
      intro hlen hcur; simp only [List.map_cons, List.cons_append, List.length_cons] at hcur hlen
      let r : Fin k := ⟨u.val % k, Nat.mod_lt u.val hk⟩
      let t : Fin q := ⟨u.val / k,
        (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm q k]; exact u.isLt)⟩
      have hu_eq : liftModKResidue r t = u := by
        apply Fin.ext
        dsimp only [liftModKResidue, r, t]
        have hdm := Nat.div_add_mod u.val k
        rw [Nat.mul_comm] at hdm; omega
      let g : AC0ModPFormula (k * q) n := .modPGate u fs'
      have hg_dp : g.depth ≤ d := by dsimp only [g, AC0ModPCircuit.depth]; omega
      have hg_sz : g.size = 1 + AC0ModPCircuit.size.listSumSize fs' := rfl
      have hax : ModPDerives hm cnf avail d w ⟨[g], [g]⟩ 1 :=
        modPDerives_of_step (.ax g) (fun _ => rfl)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth]; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize]
              have hle := hseq_sz_le 2 [] (Nat.le_refl 2) (Nat.zero_le _)
              simp only [List.map_nil, List.nil_append] at hle
              omega)
      have hmem_disj : g ∈ modKDisjuncts r fs' := by
        refine List.mem_map.mpr ⟨t, List.mem_finRange t, ?_⟩
        rw [hu_eq]
      have horR : ModPDerives hm cnf avail d w ⟨[g], [modKInModMGate r fs']⟩ 2 :=
        modPDerives_orR_mem hmem_disj hax
          (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                AC0ModPCircuit.depth]
              have := modKDisjuncts_listMaxDepth_le r fs'; omega)
          (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                AC0ModPCircuit.size]
              rw [modKDisjuncts_listSumSize]
              have hle := hseq_sz_le 2 [] (Nat.le_refl 2) (Nat.zero_le _)
              simp only [List.map_nil, List.nil_append] at hle
              dsimp only [Gsz] at hle h1G_sz ⊢
              omega)
      have hwk : ModPDerives hm cnf avail d w
          ⟨[g], us'.map (fun v => .modPGate v fs') ++ allG⟩ 3 :=
        modPDerives_struct horR (fun _ h => h)
          (fun ψ hψ => by
            rw [List.mem_singleton.mp hψ]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
          (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
              rw [listMaxDepth_append]
              have := hgates_dp us'; omega)
          (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
              have hle := hseq_sz_le 1 us' (by decide) (by omega)
              rw [Nat.one_mul] at hle
              omega)
      have hcut := modPDerives_cut g hcur hwk
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
            rw [listMaxDepth_append]; have := hgates_dp us'; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
            have hle := hseq_sz_le 0 us' (by decide) (by omega)
            rw [Nat.zero_mul, Nat.zero_add] at hle
            omega)
      exact ih (by omega) (modPDerives_steps_le hcut (by omega))

private theorem modK_step_hd_in {k q n d : Nat} (f : AC0ModPFormula k n) (fs : List (AC0ModPFormula k n))
    (hd : 1 + max f.depth (AC0ModPCircuit.depth.listMaxDepth fs) ≤ d) :
    2 + max (translateModKToModM (q := q) f).depth
      (AC0ModPCircuit.depth.listMaxDepth (fs.map (translateModKToModM (q := q)))) ≤ 2 * d := by
  have h1 := translateModKToModM_depth_le (q := q) f
  have h2 := translateModKToModM_maxDepth_le (q := q) fs
  rw [translateModKToModMList_eq_map] at h2; omega

private theorem sim_ac0ModK_step_in_modM {k q n d M : Nat} (hk : 0 < k) (hq : 0 < q)
    (cnf : CNF n) (prev : List (AC0ModPSequent k n)) (s : AC0ModPFregeStep k n)
    (hval : s.isValid hk cnf prev = true)
    (hdp : (s.sequent hk).depth ≤ d)
    (hsz : (translateSeqModKToModM (q := q) (s.sequent hk)).size ≤ M) :
    ModPDerives (Nat.mul_pos hk hq) cnf (prev.map translateSeqModKToModM)
      (2 * d) ((2 * k * q + 6) * M + 16)
      (translateSeqModKToModM (q := q) (s.sequent hk))
      (8 * (k * q + 2) ^ 2 + 16) := by
  have hm : 0 < k * q := Nat.mul_pos hk hq
  let w := (2 * k * q + 6) * M + 16
  let B := 8 * (k * q + 2) ^ 2 + 16
  have hM1 : 1 ≤ M := by
    have : 1 ≤ (translateSeqModKToModM (q := q) (s.sequent hk)).size := by
      dsimp only [AC0ModPSequent.size]; omega
    omega
  have htr_dp : (translateSeqModKToModM (q := q) (s.sequent hk)).depth ≤ 2 * d :=
    Nat.le_trans (translateSeqModKToModM_depth_le _) (Nat.mul_le_mul_left 2 hdp)
  have htr_sz : (translateSeqModKToModM (q := q) (s.sequent hk)).size ≤ w := by
    dsimp only [w]
    have : M ≤ (2 * k * q + 6) * M := Nat.le_mul_of_pos_left M (by omega); omega
  have hM_le_w : M ≤ w := by
    dsimp only [w]; have := Nat.le_mul_of_pos_left M (show 0 < 2 * k * q + 6 by omega); omega
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hB_q : 4 * q + 2 ≤ B := by
    dsimp only [B]
    have hq_le : q ≤ k * q := Nat.le_mul_of_pos_left q hk
    have hsq : k * q + 2 ≤ (k * q + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB_ex : 4 * (k * q) + 4 ≤ B := by
    dsimp only [B]
    have hsq : k * q + 2 ≤ (k * q + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  cases s with
  | hyp c =>
      have hseq : (AC0ModPFregeStep.hyp (p := k * q) c).sequent hm =
          translateSeqModKToModM (q := q) ((AC0ModPFregeStep.hyp c).sequent hk) := by
        simp [AC0ModPFregeStep.sequent, translateSeqModKToModM, translateModKToModM_clause]
      rw [← hseq]; exact modPDerives_steps_le (modPDerives_of_step (.hyp c) (fun _ => hval)
        (hseq.symm ▸ htr_dp) (hseq.symm ▸ htr_sz)) hB1
  | ax φ =>
      exact modPDerives_steps_le
        (modPDerives_of_step (.ax (translateModKToModM (q := q) φ)) (fun _ => rfl) htr_dp htr_sz) hB1
  | constFalseL =>
      exact modPDerives_steps_le (modPDerives_of_step .constFalseL (fun _ => rfl) htr_dp htr_sz) hB1
  | constTrueR =>
      exact modPDerives_steps_le (modPDerives_of_step .constTrueR (fun _ => rfl) htr_dp htr_sz) hB1
  | struct idx Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      cases hi : prev[idx]? with
      | none => rw [hi] at hval; cases hval
      | some S =>
          rw [hi] at hval; simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hS_in : translateSeqModKToModM (q := q) S ∈ prev.map translateSeqModKToModM :=
            List.mem_map.mpr ⟨S, List.mem_of_getElem? hi, rfl⟩
          exact modPDerives_steps_le
            (modPDerives_struct (modPDerives_avail hS_in)
              (fun φ hφ => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
                exact List.mem_map_of_mem (hval.1 a ha))
              (fun ψ hψ => by
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hψ
                exact List.mem_map_of_mem (hval.2 b hb))
              htr_dp htr_sz) hB1
  | cut i j φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      cases hi : prev[i]? with
      | none => rw [hi] at hval; cases hval
      | some S1 =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hval; cases hval
          | some S2 =>
              rw [hi, hj] at hval; simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨⟨⟨hr1, hl2⟩, hl1⟩, hr2⟩ := hval
              have hS1_eq : S1 = ⟨Γ, φ :: Δ⟩ := by cases S1; simp_all
              have hS2_eq : S2 = ⟨φ :: Γ, Δ⟩ := by cases S2; simp_all
              have h1 : translateSeqModKToModM (q := q) ⟨Γ, φ :: Δ⟩ ∈ prev.map translateSeqModKToModM :=
                List.mem_map.mpr ⟨S1, List.mem_of_getElem? hi, hS1_eq ▸ rfl⟩
              have h2 : translateSeqModKToModM (q := q) ⟨φ :: Γ, Δ⟩ ∈ prev.map translateSeqModKToModM :=
                List.mem_map.mpr ⟨S2, List.mem_of_getElem? hj, hS2_eq ▸ rfl⟩
              exact modPDerives_steps_le
                (modPDerives_cut (translateModKToModM (q := q) φ)
                  (modPDerives_avail h1) (modPDerives_avail h2) htr_dp htr_sz) hB1
  | negL i φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
      have hmem : translateSeqModKToModM (q := q) ⟨Γ, φ :: Δ⟩ ∈ prev.map translateSeqModKToModM :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨.neg φ :: Γ, Δ⟩)
          (modPDerives_avail hmem) (fun tr htr => ?_) htr_dp htr_sz) hB1
      obtain ⟨idx, hidx⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
      exact ⟨.negL idx (translateModKToModM φ) (Γ.map translateModKToModM) (Δ.map translateModKToModM),
        decide_eq_true hidx, rfl⟩
  | negR i φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
      have hmem : translateSeqModKToModM (q := q) ⟨φ :: Γ, Δ⟩ ∈ prev.map translateSeqModKToModM :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨Γ, .neg φ :: Δ⟩)
          (modPDerives_avail hmem) (fun tr htr => ?_) htr_dp htr_sz) hB1
      obtain ⟨idx, hidx⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
      exact ⟨.negR idx (translateModKToModM φ) (Γ.map translateModKToModM) (Δ.map translateModKToModM),
        decide_eq_true hidx, rfl⟩
  | andL i idx fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have hmem : translateSeqModKToModM (q := q) ⟨fs.getD idx (.const true) :: Γ, Δ⟩ ∈
          prev.map translateSeqModKToModM :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? (of_decide_eq_true hval.2), rfl⟩
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨.bigAnd fs :: Γ, Δ⟩)
          (modPDerives_avail hmem) (fun tr htr => ?_) htr_dp htr_sz) hB1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
      refine ⟨.andL j idx (fs.map translateModKToModM) (Γ.map translateModKToModM)
          (Δ.map translateModKToModM), ?_, ?_⟩
      · dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]
        rw [List.length_map, decide_eq_true hval.1, Bool.true_and,
          getD_map_lt_modP (translateModKToModM (q := q)) (.const true) (.const true) fs idx hval.1]
        exact decide_eq_true hj
      · simp [AC0ModPFregeStep.sequent, translateSeqModKToModM, translateModKToModM,
          translateModKToModMList_eq_map]
  | orR i idx fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have hmem : translateSeqModKToModM (q := q) ⟨Γ, fs.getD idx (.const false) :: Δ⟩ ∈
          prev.map translateSeqModKToModM :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? (of_decide_eq_true hval.2), rfl⟩
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨Γ, .bigOr fs :: Δ⟩)
          (modPDerives_avail hmem) (fun tr htr => ?_) htr_dp htr_sz) hB1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
      refine ⟨.orR j idx (fs.map translateModKToModM) (Γ.map translateModKToModM)
          (Δ.map translateModKToModM), ?_, ?_⟩
      · dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]
        rw [List.length_map, decide_eq_true hval.1, Bool.true_and,
          getD_map_lt_modP (translateModKToModM (q := q)) (.const false) (.const false) fs idx hval.1]
        exact decide_eq_true hj
      · simp [AC0ModPFregeStep.sequent, translateSeqModKToModM, translateModKToModM,
          translateModKToModMList_eq_map]
  | andR ks fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hall_av : ∀ f ∈ fs,
          translateSeqModKToModM (q := q) ⟨Γ, f :: Δ⟩ ∈ prev.map translateSeqModKToModM := by
        intro f hf
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
        have hjk : j < ks.length := by omega
        have hzip : (ks[j]'hjk, fs[j]'hj) ∈ ks.zip fs := by
          rw [List.mem_iff_getElem]; exact ⟨j, by simp [hjk, hj], by rw [List.getElem_zip]⟩
        exact List.mem_map.mpr ⟨_, List.mem_of_getElem? (hval.2 _ hzip), rfl⟩
      have hSs := modPDerivesL_of_avail (hm := hm) (cnf := cnf) (d := 2 * d) (w := w)
        (Ss := fs.map fun f => translateSeqModKToModM (q := q) ⟨Γ, f :: Δ⟩) (fun S hS => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hS
          exact hall_av f hf)
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨Γ, .bigAnd fs :: Δ⟩) hSs
          (fun tr htr => ?_) htr_dp htr_sz) hB1
      have hex_idxs : ∀ gs : List (AC0ModPFormula (k * q) n),
          (∀ g ∈ gs, (AC0ModPSequent.mk (Γ.map translateModKToModM) (g :: Δ.map translateModKToModM)) ∈ tr) →
          ∃ idxs : List Nat, idxs.length = gs.length ∧
            ∀ p ∈ idxs.zip gs, ac0ModPGet tr p.1 =
              some ⟨Γ.map translateModKToModM, p.2 :: Δ.map translateModKToModM⟩ := by
        intro gs; induction gs with
        | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons g gs ih =>
            intro hg
            obtain ⟨idxs, hl, ha⟩ := ih fun x hx => hg x (List.mem_cons_of_mem _ hx)
            obtain ⟨i, hi⟩ := List.getElem?_of_mem (hg g List.mem_cons_self)
            refine ⟨i :: idxs, by simp [hl], fun p hp => ?_⟩
            rw [List.zip_cons_cons] at hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hi
            · exact ha p hp'
      obtain ⟨idxs, hlen, hall⟩ := hex_idxs (fs.map translateModKToModM) (fun g hg => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        exact htr _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
      refine ⟨.andR idxs (fs.map translateModKToModM) (Γ.map translateModKToModM)
          (Δ.map translateModKToModM), ?_, ?_⟩
      · dsimp only [AC0ModPFregeStep.isValid]
        rw [decide_eq_true hlen, Bool.true_and, List.all_eq_true]
        intro p hp; exact decide_eq_true (hall p hp)
      · simp [AC0ModPFregeStep.sequent, translateSeqModKToModM, translateModKToModM,
          translateModKToModMList_eq_map]
  | orL ks fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hall_av : ∀ f ∈ fs,
          translateSeqModKToModM (q := q) ⟨f :: Γ, Δ⟩ ∈ prev.map translateSeqModKToModM := by
        intro f hf
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
        have hjk : j < ks.length := by omega
        have hzip : (ks[j]'hjk, fs[j]'hj) ∈ ks.zip fs := by
          rw [List.mem_iff_getElem]; exact ⟨j, by simp [hjk, hj], by rw [List.getElem_zip]⟩
        exact List.mem_map.mpr ⟨_, List.mem_of_getElem? (hval.2 _ hzip), rfl⟩
      have hSs := modPDerivesL_of_avail (hm := hm) (cnf := cnf) (d := 2 * d) (w := w)
        (Ss := fs.map fun f => translateSeqModKToModM (q := q) ⟨f :: Γ, Δ⟩) (fun S hS => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hS
          exact hall_av f hf)
      refine modPDerives_steps_le
        (modPDerivesL_step (translateSeqModKToModM (q := q) ⟨.bigOr fs :: Γ, Δ⟩) hSs
          (fun tr htr => ?_) htr_dp htr_sz) hB1
      obtain ⟨idxs, hlen, hall⟩ := exists_modP_orL_idxs tr
        (Γ.map translateModKToModM) (Δ.map translateModKToModM) (fs.map translateModKToModM)
        (fun g hg => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          exact htr _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
      refine ⟨.orL idxs (fs.map translateModKToModM) (Γ.map translateModKToModM)
          (Δ.map translateModKToModM), ?_, ?_⟩
      · dsimp only [AC0ModPFregeStep.isValid]
        rw [decide_eq_true hlen, Bool.true_and, List.all_eq_true]
        intro p hp; exact decide_eq_true (hall p hp)
      · simp [AC0ModPFregeStep.sequent, translateSeqModKToModM, translateModKToModM,
          translateModKToModMList_eq_map]
  | modPEmptyTrue =>
      have hd1 : 1 ≤ d := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega
      have h0 : ModPDerives hm cnf (prev.map translateSeqModKToModM) (2 * d) w
          ⟨[], [.modPGate ⟨0, hm⟩ []]⟩ 1 :=
        modPDerives_of_step .modPEmptyTrue (fun _ => rfl)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, w]; omega)
      have hmem : AC0ModPCircuit.modPGate ⟨0, hm⟩ ([] : List (AC0ModPFormula (k * q) n)) ∈
          modKDisjuncts (q := q) ⟨0, hk⟩ [] :=
        List.mem_map.mpr ⟨⟨0, hq⟩, List.mem_finRange ⟨0, hq⟩, by
          congr 1; apply Fin.ext; simp [liftModKResidue]⟩
      have hor := modPDerives_orR_mem hmem h0
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKInModMGate] using htr_dp)
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKInModMGate] using htr_sz)
      exact modPDerives_steps_le
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKInModMGate] using hor) (by omega)
  | modPEmptyFalse r =>
      have hr0 : r.val ≠ 0 := of_decide_eq_true hval
      have hd1 : 1 ≤ d := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega
      have hall := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 1)
        (modKDisjuncts (q := q) r []) [] [] (fun g hg => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          have hne : (liftModKResidue r t).val ≠ 0 := by
            dsimp only [liftModKResidue]; omega
          exact modPDerives_of_step (.modPEmptyFalse (liftModKResidue r t))
            (fun _ => decide_eq_true hne)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                  AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, w]; omega))
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKDisjuncts, modKInModMGate] using htr_dp)
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKDisjuncts, modKInModMGate] using htr_sz)
      have hlen : (modKDisjuncts (q := q) r ([] : List (AC0ModPFormula (k * q) n))).length = q := by
        simp [modKDisjuncts]
      rw [hlen] at hall; exact modPDerives_steps_le
        (by simpa [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
              translateModKToModMList, modKDisjuncts, modKInModMGate] using hall) (by omega)
  | modPStepTrueIn r f fs =>
      let f' := translateModKToModM (q := q) f
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + max f'.depth (AC0ModPCircuit.depth.listMaxDepth fs') ≤ 2 * d :=
        modK_step_hd_in (q := q) (d := d) f fs (by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega)
      have hs_in : f'.size + (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) +
          (1 + q * (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs'))) + 1 ≤ M := by
        simp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          List.map_cons, List.map_nil, AC0ModPCircuit.size.listSumSize,
          size_translateModKToModM_modPGate] at hsz
        dsimp only [f', fs'] at *; omega
      have h1fs := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq
      have h1ffs := Nat.le_mul_of_pos_left (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs')) hq
      have hall := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 3)
        (modKDisjuncts (q := q) (prevMod hk r) fs') [f'] [modKInModMGate r (f' :: fs')] (fun g hg => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          let t' := nextQuot hq r t
          have hprev : prevMod hm (liftModKResidue r t') = liftModKResidue (prevMod hk r) t := by
            rw [prevMod_liftModKResidue hk hq r t', prevQuot_nextQuot]
          have hstep := modPDerives_of_step (hm := hm) (cnf := cnf)
            (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w)
            (.modPStepTrueIn (liftModKResidue r t') f' fs') (fun _ => rfl)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                  AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega)
          dsimp only [AC0ModPFregeStep.sequent] at hstep; rw [hprev] at hstep
          have hsw := modPDerives_struct hstep (fun _ hx => mem_swap2 hx) (fun _ hx => hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size]; omega)
          have hmem' : AC0ModPCircuit.modPGate (liftModKResidue r t') (f' :: fs') ∈
              modKDisjuncts r (f' :: fs') := List.mem_map.mpr ⟨t', List.mem_finRange t', rfl⟩
          exact modPDerives_orR_mem hmem' hsw
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
                have := modKDisjuncts_listMaxDepth_le r (f' :: fs')
                dsimp only [AC0ModPCircuit.depth.listMaxDepth] at this; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
                rw [modKDisjuncts_listSumSize]; dsimp only [AC0ModPCircuit.size.listSumSize]; omega))
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le (prevMod hk r) fs'
            have h2 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h2; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hfin := modPDerives_struct hall (fun _ hx => mem_swap2 hx) (fun _ hx => hx)
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le (prevMod hk r) fs'
            have h2 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h2; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hlen : (modKDisjuncts (q := q) (prevMod hk r) fs').length = q := by simp [modKDisjuncts]
      rw [hlen] at hfin
      have hseq_eq : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPStepTrueIn r f fs).sequent hk) =
          ⟨[f', modKInModMGate (prevMod hk r) fs'], [modKInModMGate r (f' :: fs')]⟩ := by
        simp [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
          translateModKToModMList_eq_map, f', fs']
      rw [hseq_eq]; exact modPDerives_steps_le hfin (by omega)
  | modPStepTrueOut r f fs =>
      let f' := translateModKToModM (q := q) f
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + max f'.depth (AC0ModPCircuit.depth.listMaxDepth fs') ≤ 2 * d :=
        modK_step_hd_in (q := q) (d := d) f fs (by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega)
      have hs_in : f'.size + (1 + q * (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs'))) +
          (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) + 1 ≤ M := by
        simp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          List.map_cons, List.map_nil, AC0ModPCircuit.size.listSumSize,
          size_translateModKToModM_modPGate] at hsz
        dsimp only [f', fs'] at *; omega
      have h1fs := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq
      have h1ffs := Nat.le_mul_of_pos_left (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs')) hq
      have hall := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 3)
        (modKDisjuncts (q := q) r (f' :: fs')) [f'] [modKInModMGate (prevMod hk r) fs'] (fun g hg => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          have hstep := modPDerives_of_step (hm := hm) (cnf := cnf)
            (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w)
            (.modPStepTrueOut (liftModKResidue r t) f' fs') (fun _ => rfl)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                  AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega)
          dsimp only [AC0ModPFregeStep.sequent] at hstep; rw [prevMod_liftModKResidue hk hq r t] at hstep
          have hsw := modPDerives_struct hstep (fun _ hx => mem_swap2 hx) (fun _ hx => hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size]; omega)
          have hmem' : AC0ModPCircuit.modPGate (liftModKResidue (prevMod hk r) (prevQuot hq r t)) fs' ∈
              modKDisjuncts (prevMod hk r) fs' :=
            List.mem_map.mpr ⟨prevQuot hq r t, List.mem_finRange _, rfl⟩
          exact modPDerives_orR_mem hmem' hsw
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
                have := modKDisjuncts_listMaxDepth_le (prevMod hk r) fs'; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
                rw [modKDisjuncts_listSumSize]; omega))
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            have h2 := modKDisjuncts_listMaxDepth_le (prevMod hk r) fs'
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h1; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hfin := modPDerives_struct hall (fun _ hx => mem_swap2 hx) (fun _ hx => hx)
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            have h2 := modKDisjuncts_listMaxDepth_le (prevMod hk r) fs'
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h1; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hlen : (modKDisjuncts (q := q) r (f' :: fs')).length = q := by simp [modKDisjuncts]
      rw [hlen] at hfin
      have hseq_eq : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPStepTrueOut r f fs).sequent hk) =
          ⟨[f', modKInModMGate r (f' :: fs')], [modKInModMGate (prevMod hk r) fs']⟩ := by
        simp [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
          translateModKToModMList_eq_map, f', fs']
      rw [hseq_eq]; exact modPDerives_steps_le hfin (by omega)
  | modPStepFalseIn r f fs =>
      let f' := translateModKToModM (q := q) f
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + max f'.depth (AC0ModPCircuit.depth.listMaxDepth fs') ≤ 2 * d :=
        modK_step_hd_in (q := q) (d := d) f fs (by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega)
      have hs_in : (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) +
          f'.size + (1 + q * (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs'))) + 1 ≤ M := by
        simp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          List.map_cons, List.map_nil, AC0ModPCircuit.size.listSumSize,
          size_translateModKToModM_modPGate] at hsz
        dsimp only [f', fs'] at *; omega
      have h1fs := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq
      have h1ffs := Nat.le_mul_of_pos_left (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs')) hq
      have hall := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 4)
        (modKDisjuncts (q := q) r fs') [] [f', modKInModMGate r (f' :: fs')] (fun g hg => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          have hstep := modPDerives_of_step (hm := hm) (cnf := cnf)
            (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w)
            (.modPStepFalseIn (liftModKResidue r t) f' fs') (fun _ => rfl)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                  AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega)
          dsimp only [AC0ModPFregeStep.sequent] at hstep
          have hsw1 := modPDerives_struct hstep (fun _ hx => hx) (fun _ hx => mem_swap2 hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size]; omega)
          have hmem' : AC0ModPCircuit.modPGate (liftModKResidue r t) (f' :: fs') ∈
              modKDisjuncts r (f' :: fs') := List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
          have hor := modPDerives_orR_mem hmem' hsw1
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
                have := modKDisjuncts_listMaxDepth_le r (f' :: fs')
                dsimp only [AC0ModPCircuit.depth.listMaxDepth] at this; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
                rw [modKDisjuncts_listSumSize]; dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
          exact modPDerives_struct hor (fun _ hx => hx) (fun _ hx => mem_swap2 hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth, modKInModMGate]
                have := modKDisjuncts_listMaxDepth_le r (f' :: fs')
                dsimp only [AC0ModPCircuit.depth.listMaxDepth] at this; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size, modKInModMGate]
                rw [modKDisjuncts_listSumSize]; dsimp only [AC0ModPCircuit.size.listSumSize]; omega))
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le r fs'
            have h2 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h2; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hlen : (modKDisjuncts (q := q) r fs').length = q := by simp [modKDisjuncts]
      rw [hlen] at hall
      have hseq_eq : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPStepFalseIn r f fs).sequent hk) =
          ⟨[modKInModMGate r fs'], [f', modKInModMGate r (f' :: fs')]⟩ := by
        simp [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
          translateModKToModMList_eq_map, f', fs']
      rw [hseq_eq]; exact modPDerives_steps_le hall (by omega)
  | modPStepFalseOut r f fs =>
      let f' := translateModKToModM (q := q) f
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + max f'.depth (AC0ModPCircuit.depth.listMaxDepth fs') ≤ 2 * d :=
        modK_step_hd_in (q := q) (d := d) f fs (by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega)
      have hs_in : (1 + q * (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs'))) +
          f'.size + (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) + 1 ≤ M := by
        simp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          List.map_cons, List.map_nil, AC0ModPCircuit.size.listSumSize,
          size_translateModKToModM_modPGate] at hsz
        dsimp only [f', fs'] at *; omega
      have h1fs := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq
      have h1ffs := Nat.le_mul_of_pos_left (1 + (f'.size + AC0ModPCircuit.size.listSumSize fs')) hq
      have hall := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 4)
        (modKDisjuncts (q := q) r (f' :: fs')) [] [f', modKInModMGate r fs'] (fun g hg => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          have hstep := modPDerives_of_step (hm := hm) (cnf := cnf)
            (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w)
            (.modPStepFalseOut (liftModKResidue r t) f' fs') (fun _ => rfl)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                  AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega)
          dsimp only [AC0ModPFregeStep.sequent] at hstep
          have hsw1 := modPDerives_struct hstep (fun _ hx => hx) (fun _ hx => mem_swap2 hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth]; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size]; omega)
          have hmem' : AC0ModPCircuit.modPGate (liftModKResidue r t) fs' ∈
              modKDisjuncts r fs' := List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
          have hor := modPDerives_orR_mem hmem' hsw1
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
                have := modKDisjuncts_listMaxDepth_le r fs'; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
                rw [modKDisjuncts_listSumSize]; omega)
          exact modPDerives_struct hor (fun _ hx => hx) (fun _ hx => mem_swap2 hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth, modKInModMGate]
                have := modKDisjuncts_listMaxDepth_le r fs'; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size, modKInModMGate]
                rw [modKDisjuncts_listSumSize]; omega))
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le r (f' :: fs')
            have h2 := modKDisjuncts_listMaxDepth_le r fs'
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at h1; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]
            dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
      have hlen : (modKDisjuncts (q := q) r (f' :: fs')).length = q := by simp [modKDisjuncts]
      rw [hlen] at hall
      have hseq_eq : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPStepFalseOut r f fs).sequent hk) =
          ⟨[modKInModMGate r (f' :: fs')], [f', modKInModMGate r fs']⟩ := by
        simp [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
          translateModKToModMList_eq_map, f', fs']
      rw [hseq_eq]; exact modPDerives_steps_le hall (by omega)
  | modPUnique r₁ r₂ fs =>
      have hne_r : r₁ ≠ r₂ := of_decide_eq_true hval
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + AC0ModPCircuit.depth.listMaxDepth fs' ≤ 2 * d := by
        have h2 : AC0ModPCircuit.depth.listMaxDepth fs' ≤ 2 * AC0ModPCircuit.depth.listMaxDepth fs := by
          dsimp only [fs']; rw [← translateModKToModMList_eq_map]; exact translateModKToModM_maxDepth_le fs
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega
      have hs_in : 2 * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) + 1 ≤ M := by
        simp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          List.map_cons, List.map_nil, AC0ModPCircuit.size.listSumSize,
          size_translateModKToModM_modPGate] at hsz
        dsimp only [fs'] at *; omega
      have h1fs : 1 + AC0ModPCircuit.size.listSumSize fs' ≤
          1 + q * (1 + AC0ModPCircuit.size.listSumSize fs') := by
        have := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq; omega
      have houter := modPDerives_orL_all (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := q * 1 + 2)
        (modKDisjuncts (q := q) r₁ fs') [modKInModMGate r₂ fs'] [] (fun g₁ hg₁ => by
          obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hg₁
          have hinner := modPDerives_orL_all (hm := hm) (cnf := cnf)
            (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w) (B := 1)
            (modKDisjuncts (q := q) r₂ fs') [.modPGate (liftModKResidue r₁ t₁) fs'] []
            (fun g₂ hg₂ => by
              obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hg₂
              have hne_u : liftModKResidue r₂ t₂ ≠ liftModKResidue r₁ t₁ := by
                intro heq; have hv := congrArg (fun u : Fin (k * q) => u.val % k) heq
                dsimp only [liftModKResidue] at hv; rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt r₂.isLt, Nat.mod_eq_of_lt r₁.isLt] at hv
                exact hne_r (Fin.ext hv.symm)
              exact modPDerives_of_step (.modPUnique (liftModKResidue r₂ t₂)
                (liftModKResidue r₁ t₁) fs') (fun _ => decide_eq_true hne_u)
                (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                      AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega)
                (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                      AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]; omega))
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
                have := modKDisjuncts_listMaxDepth_le r₂ fs'; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
                rw [modKDisjuncts_listSumSize]; omega)
          have hlen2 : (modKDisjuncts (q := q) r₂ fs').length = q := by simp [modKDisjuncts]
          rw [hlen2] at hinner; exact modPDerives_struct hinner (fun _ hx => mem_swap2 hx) (fun _ hx => hx)
            (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
                  AC0ModPCircuit.depth, modKInModMGate]
                have := modKDisjuncts_listMaxDepth_le r₂ fs'; omega)
            (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
                  AC0ModPCircuit.size, modKInModMGate]
                rw [modKDisjuncts_listSumSize]; omega))
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, modKInModMGate]
            have h1 := modKDisjuncts_listMaxDepth_le r₁ fs'
            have h2 := modKDisjuncts_listMaxDepth_le r₂ fs'; omega)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, modKInModMGate]
            rw [modKDisjuncts_listSumSize, modKDisjuncts_listSumSize]; omega)
      have hlen1 : (modKDisjuncts (q := q) r₁ fs').length = q := by simp [modKDisjuncts]
      rw [hlen1] at houter
      have hseq_eq : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPUnique r₁ r₂ fs).sequent hk) =
          ⟨[modKInModMGate r₁ fs', modKInModMGate r₂ fs'], []⟩ := by
        simp [translateSeqModKToModM, AC0ModPFregeStep.sequent, translateModKToModM,
          translateModKToModMList_eq_map, fs']
      rw [hseq_eq]
      exact modPDerives_steps_le houter (by
        have hq_le : q ≤ k * q := Nat.le_mul_of_pos_left q hk
        have h1 : q * (q + 2) ≤ (k * q + 2) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_one]; omega)
  | modPExhaust fs =>
      let fs' := fs.map (translateModKToModM (q := q))
      have hd_in : 2 + AC0ModPCircuit.depth.listMaxDepth fs' ≤ 2 * d := by
        have h2 : AC0ModPCircuit.depth.listMaxDepth fs' ≤ 2 * AC0ModPCircuit.depth.listMaxDepth fs := by
          dsimp only [fs']; rw [← translateModKToModMList_eq_map]; exact translateModKToModM_maxDepth_le fs
        have h0_mem : AC0ModPCircuit.modPGate ⟨0, hk⟩ fs ∈
            (List.finRange k).map fun r => AC0ModPCircuit.modPGate r fs :=
          List.mem_map.mpr ⟨⟨0, hk⟩, List.mem_finRange _, rfl⟩
        have hd0 := AC0ModPCircuit.depth_le_listMaxDepth h0_mem
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp hd0; omega
      have hG_le_M : 1 + q * (1 + AC0ModPCircuit.size.listSumSize fs') ≤ M := by
        have h0_mem : modKInModMGate (q := q) ⟨0, hk⟩ fs' ∈
            ((List.finRange k).map fun r => AC0ModPCircuit.modPGate r fs).map translateModKToModM :=
          List.mem_map.mpr ⟨.modPGate ⟨0, hk⟩ fs,
            List.mem_map.mpr ⟨⟨0, hk⟩, List.mem_finRange _, rfl⟩,
            by simp [translateModKToModM, translateModKToModMList_eq_map, fs']⟩
        have hs0 := listSumSize_mem_le h0_mem
        rw [modKInModMGate_size] at hs0
        dsimp only [translateSeqModKToModM, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize] at hsz; omega
      have hw_ex : (2 * k * q + 4) * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) + 8 ≤ w := by
        dsimp only [w]
        have hm1 := Nat.mul_le_mul_left (2 * k * q + 4) hG_le_M
        have hm2 := Nat.mul_le_mul_right M (show 2 * k * q + 4 ≤ 2 * k * q + 6 by omega); omega
      let allG : List (AC0ModPFormula (k * q) n) := (List.finRange k).map fun r => modKInModMGate r fs'
      have hstart_sz : (AC0ModPSequent.mk [] ((List.finRange (k * q)).map
          (fun u => AC0ModPCircuit.modPGate u fs') ++ allG)).size ≤ w := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; rw [listSumSize_append]
        have h1 : AC0ModPCircuit.size.listSumSize
            ((List.finRange (k * q)).map fun u => AC0ModPCircuit.modPGate u fs') =
            (k * q) * (1 + AC0ModPCircuit.size.listSumSize fs') := by
          have haux : ∀ l : List (Fin (k * q)),
              AC0ModPCircuit.size.listSumSize (l.map fun u => AC0ModPCircuit.modPGate u fs') =
                l.length * (1 + AC0ModPCircuit.size.listSumSize fs') := by
            intro l; induction l with
            | nil => simp [AC0ModPCircuit.size.listSumSize]
            | cons _ ls ih =>
                simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, ih,
                  List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          rw [haux, List.length_finRange]
        have h2 : AC0ModPCircuit.size.listSumSize allG =
            k * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) := by
          have haux : ∀ l : List (Fin k),
              AC0ModPCircuit.size.listSumSize (l.map fun r => modKInModMGate r fs') =
                l.length * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) := by
            intro l; induction l with
            | nil => simp [AC0ModPCircuit.size.listSumSize]
            | cons r rs ih =>
                simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, modKInModMGate_size, ih,
                  List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          dsimp only [allG]; rw [haux, List.length_finRange]
        rw [h1, h2]
        have h1G : 1 + AC0ModPCircuit.size.listSumSize fs' ≤
            1 + q * (1 + AC0ModPCircuit.size.listSumSize fs') := by
          have := Nat.le_mul_of_pos_left (1 + AC0ModPCircuit.size.listSumSize fs') hq; omega
        have ha := Nat.mul_le_mul_left (k * q) h1G
        have hb := Nat.mul_le_mul_right (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs'))
          (Nat.le_mul_of_pos_right k hq)
        have htot : (2 * k * q + 4) * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) =
            (k * q) * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) +
            (k * q) * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) +
            4 * (1 + q * (1 + AC0ModPCircuit.size.listSumSize fs')) := by ring
        omega
      have hexh0 := modPDerives_of_step (hm := hm) (cnf := cnf)
        (avail := prev.map translateSeqModKToModM) (d := 2 * d) (w := w)
        (.modPExhaust fs') (fun _ => rfl)
        (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
            have hmax := AC0ModPCircuit.listMaxDepth_le (1 + AC0ModPCircuit.depth.listMaxDepth fs')
              ((List.finRange (k * q)).map fun u => AC0ModPCircuit.modPGate u fs')
              (fun φ hφ => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hφ; exact Nat.le_refl _)
            omega)
        (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
              AC0ModPCircuit.size.listSumSize] at hstart_sz ⊢
            rw [listSumSize_append] at hstart_sz; omega)
      dsimp only [AC0ModPFregeStep.sequent] at hexh0
      have hstart := modPDerives_struct hexh0 (fun _ hx => hx) (fun _ hψ => List.mem_append_left _ hψ)
        (by dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
            rw [listMaxDepth_append]
            have h1 := AC0ModPCircuit.listMaxDepth_le (2 * d)
              ((List.finRange (k * q)).map fun u => AC0ModPCircuit.modPGate u fs') (fun φ hφ => by
                obtain ⟨u, _, rfl⟩ := List.mem_map.mp hφ
                dsimp only [AC0ModPCircuit.depth]; omega)
            have h2 := AC0ModPCircuit.listMaxDepth_le (2 * d) allG (fun φ hφ => by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hφ
              exact Nat.le_trans (modKInModMGate_depth_le r fs') hd_in)
            omega)
        hstart_sz
      have hdone := sim_modPExhaust_aux hk hq cnf (prev.map translateSeqModKToModM)
        (2 * d) w fs' hd_in hw_ex (List.finRange (k * q)) (by simp)
        (by simpa [List.length_finRange, Nat.sub_self] using hstart)
      have hmap_eq : ((List.finRange k).map fun r => AC0ModPCircuit.modPGate r fs).map
          (translateModKToModM (q := q)) = allG := by
        rw [List.map_map]; refine List.map_congr_left fun r _ => ?_
        simp [Function.comp_apply, translateModKToModM, translateModKToModMList_eq_map, fs']
      have hfin : translateSeqModKToModM (q := q) ((AC0ModPFregeStep.modPExhaust fs).sequent hk) =
          ⟨[], allG⟩ := by
        dsimp only [translateSeqModKToModM, AC0ModPFregeStep.sequent]; rw [List.map_nil, hmap_eq]
      rw [hfin]; exact modPDerives_steps_le hdone (by omega)
private theorem sim_ac0ModK_trace_in_modM {k q n d M : Nat} (hk : 0 < k) (hq : 0 < q)
    (cnf : CNF n) :
    ∀ (ss : List (AC0ModPFregeStep k n)) (prev : List (AC0ModPSequent k n)),
      ac0ModPStepsValid hk cnf prev ss = true →
      (∀ s ∈ ss, (s.sequent hk).depth ≤ d ∧
        (translateSeqModKToModM (q := q) (s.sequent hk)).size ≤ M) →
      ModPDerivesL (Nat.mul_pos hk hq) cnf (prev.map translateSeqModKToModM)
        (2 * d) ((2 * k * q + 6) * M + 16)
        (ss.map fun s => translateSeqModKToModM (q := q) (s.sequent hk))
        (ss.length * (8 * (k * q + 2) ^ 2 + 16))
  | [], _, _, _ => by simpa using modPDerivesL_nil (Nat.mul_pos hk hq) cnf _ (2 * d) _
  | s :: ss, prev, hval, hds => by
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      have hs := hds s List.mem_cons_self
      have h1 := sim_ac0ModK_step_in_modM hk hq cnf prev s hval.1 hs.1 hs.2
      have h2 := sim_ac0ModK_trace_in_modM hk hq cnf ss (prev ++ [s.sequent hk]) hval.2
        (fun t ht => hds t (List.mem_cons_of_mem _ ht))
      intro pre hpre hav
      obtain ⟨ext₁, hv₁, hl₁, hs₁, hm₁⟩ := h1 pre hpre hav
      have hav₁ : ∀ A ∈ (prev ++ [s.sequent hk]).map (translateSeqModKToModM (q := q)),
          A ∈ (pre ++ ext₁).map (AC0ModPFregeStep.sequent (Nat.mul_pos hk hq)) := by
        intro A hA; rw [List.map_append, List.map_singleton] at hA
        rcases List.mem_append.mp hA with hL | hR
        · rw [List.map_append]; exact List.mem_append_left _ (hav A hL)
        · rw [List.mem_singleton.mp hR]
          exact hm₁ _ (List.mem_singleton.mpr rfl)
      obtain ⟨ext₂, hv₂, hl₂, hs₂, hm₂⟩ := h2 (pre ++ ext₁) hv₁ hav₁
      refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hs₁ t h
        · exact hs₂ t h
      · intro T hT
        simp only [List.map_cons, List.mem_cons] at hT
        rcases hT with rfl | hT'
        · rw [← List.append_assoc, List.map_append]
          exact List.mem_append_left _ (hm₁ _ (List.mem_singleton.mpr rfl))
        · rw [← List.append_assoc]; exact hm₂ T hT'

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) (x : α), x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => by cases h
  | a :: l, init, x, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · have hge : ∀ (ys : List α) (acc : Nat), acc ≤ ys.foldl (fun b y => max b (f y)) acc := by
          intro ys; induction ys with
          | nil => intro acc; exact Nat.le_refl acc
          | cons y ys ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc (f y)) (ih _)
        exact Nat.le_trans (Nat.le_max_right init (f x)) (hge l _)
      · exact foldl_max_ge_mem f l (max init (f a)) x htl

private theorem foldl_sum_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) (x : α), x ∈ l → f x ≤ l.foldl (fun acc y => acc + f y) init
  | [], _, _, h => by cases h
  | a :: l, init, x, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · have hge : ∀ (ys : List α) (acc : Nat), acc ≤ ys.foldl (fun b y => b + f y) acc := by
          intro ys; induction ys with
          | nil => intro acc; exact Nat.le_refl acc
          | cons y ys ih => intro acc; exact Nat.le_trans (Nat.le_add_right acc (f y)) (ih _)
        exact Nat.le_trans (Nat.le_add_left (f x) init) (hge l _)
      · exact foldl_sum_ge_mem f l (init + f a) x htl

private theorem length_le_foldl_sum_of_pos {α : Type} (f : α → Nat) (hf : ∀ x, 1 ≤ f x) :
    ∀ (l : List α) (init : Nat), init + l.length ≤ l.foldl (fun acc y => acc + f y) init
  | [], init => by simp
  | a :: l, init => by
      simp only [List.foldl_cons, List.length_cons]
      have h1 := hf a
      have ih := length_le_foldl_sum_of_pos f hf l (init + f a); omega

/-- **Multiplicative Divisibility `p`-Simulation (`ac0ModM_p_simulates_divisor_mul`):**
For every `k ≥ 1`, `q ≥ 1`, and depth `d`, `ac0ModPFregeSystem (k * q) (2 * d) _` polynomially
`p`-simulates `ac0ModPFregeSystem k d _` completely without `Classical.choice`. -/
theorem ac0ModM_p_simulates_divisor_mul (k q d : Nat) (hk : 0 < k) (hq : 0 < q) :
    PSimulates (ac0ModPFregeSystem (k * q) (2 * d) (Nat.mul_pos hk hq))
      (ac0ModPFregeSystem k d hk) := by
  let B := 8 * (k * q + 2) ^ 2 + 16
  let C_sz := (2 * k * q + 6) * (2 * q + 1) ^ d + 16
  refine ⟨(B + 1) * C_sz + 1, 2, fun {n cnf} (π : AC0ModPFregeRefutation k hk cnf d) => ?_⟩
  let M := (2 * q + 1) ^ d * π.symbolSize
  have hds : ∀ s ∈ π.steps,
      (s.sequent hk).depth ≤ d ∧ (translateSeqModKToModM (q := q) (s.sequent hk)).size ≤ M := by
    intro s hs; have hmem_run : s.sequent hk ∈ ac0ModPRun hk [] π.steps := by
      rw [ac0ModPRun_nil_eq_map]; exact List.mem_map_of_mem hs
    have hd_s : (s.sequent hk).depth ≤ d :=
      Nat.le_trans (foldl_max_ge_mem AC0ModPSequent.depth _ 0 _ hmem_run) π.depth_le
    have hsz_s : (s.sequent hk).size ≤ π.symbolSize := by
      have h1 := foldl_sum_ge_mem AC0ModPSequent.size _ 0 _ hmem_run
      dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
    exact ⟨hd_s, Nat.le_trans (translateSeqModKToModM_size_le (s.sequent hk) hd_s)
      (Nat.mul_le_mul_left _ hsz_s)⟩
  have htr := sim_ac0ModK_trace_in_modM hk hq cnf π.steps [] π.valid hds
  have hnil_mem : (⟨[], []⟩ : AC0ModPSequent (k * q) n) ∈
      π.steps.map fun s => translateSeqModKToModM (q := q) (s.sequent hk) := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0ModPRun hk [] π.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hlast_mem : (⟨[], []⟩ : AC0ModPSequent k n) ∈ ac0ModPRun hk [] π.steps := by
      have h := π.last_eq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
      have hm' := List.getElem_mem hlt; rwa [h] at hm'
    rw [ac0ModPRun_nil_eq_map] at hlast_mem
    obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp hlast_mem
    refine List.mem_map.mpr ⟨s, hs_mem, ?_⟩
    rw [hs_eq]; rfl
  have href : ModPDerives (Nat.mul_pos hk hq) cnf [] (2 * d) ((2 * k * q + 6) * M + 16)
      ⟨[], []⟩ (π.steps.length * B) := by
    intro pre hpre hav
    obtain ⟨ext, hv, hl, hs, hm'⟩ := htr pre hpre (fun _ h => by cases h)
    exact ⟨ext, hv, hl, hs, fun T hT => by rw [List.mem_singleton.mp hT]; exact hm' _ hnil_mem⟩
  obtain ⟨π', hπ'⟩ := modPDerives_toRefutation href (by omega)
  refine ⟨π', ?_⟩
  have hlen_le : π.steps.length ≤ π.symbolSize := by
    have h1 := length_le_foldl_sum_of_pos AC0ModPSequent.size
      (fun S => by dsimp only [AC0ModPSequent.size]; omega) (ac0ModPRun hk [] π.steps) 0
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h1
    dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
  let Z := π.symbolSize + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hsz_Z : π.symbolSize ≤ Z := by dsimp only [Z]; omega
  have hw_le : (2 * k * q + 6) * M + 16 ≤ C_sz * Z := by
    have h1 : (2 * k * q + 6) * M ≤ (2 * k * q + 6) * (2 * q + 1) ^ d * Z := by
      dsimp only [M]; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hsz_Z
    have h2 : 16 ≤ 16 * Z := Nat.le_mul_of_pos_right 16 hZ1
    dsimp only [C_sz]; rw [Nat.add_mul ((2 * k * q + 6) * (2 * q + 1) ^ d) 16 Z]
    exact Nat.add_le_add h1 h2
  have hsteps_le : π.steps.length * B + 1 ≤ (B + 1) * Z := by
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : π.steps.length * B ≤ B * Z := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B (Nat.le_trans hlen_le hsz_Z)
    omega
  have hprod := Nat.mul_le_mul hsteps_le hw_le
  have hZ2 : 1 ≤ Z ^ 2 := Nat.pow_pos hZ1
  have hrhs : (B + 1) * Z * (C_sz * Z) = (B + 1) * C_sz * Z ^ 2 := by ring
  rw [hrhs] at hprod
  have hfin : (π.steps.length * B + 1) * ((2 * k * q + 6) * M + 16) + 1 ≤
      ((B + 1) * C_sz + 1) * Z ^ 2 := by
    rw [Nat.add_mul ((B + 1) * C_sz) 1 (Z ^ 2), Nat.one_mul]; exact Nat.add_le_add hprod hZ2
  exact Nat.le_trans hπ' hfin

/-- **General Divisibility `p`-Simulation (`ac0ModM_p_simulates_divisor`):**
whenever `k ∣ m` (`0 < k`, `0 < m`), `AC⁰[m]-Frege` at depth `2 * d` polynomially `p`-simulates
`AC⁰[k]-Frege` at depth `d`. -/
theorem ac0ModM_p_simulates_divisor {k m : Nat} (d : Nat) (hk : 0 < k) (hm : 0 < m)
    (hdiv : k ∣ m) :
    PSimulates (ac0ModPFregeSystem m (2 * d) hm) (ac0ModPFregeSystem k d hk) := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : 0 < q := by cases q with | zero => simp at hm | succ _ => exact Nat.succ_pos _
  exact ac0ModM_p_simulates_divisor_mul k q d hk hq

/-- `AC⁰[6]-Frege` `p`-simulates `AC⁰[2]-Frege` (`2 ∣ 6`). -/
theorem ac0Mod6_p_simulates_ac0Mod2 (d : Nat) :
    PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide))
      (ac0ModPFregeSystem 2 d Nat.zero_lt_two) :=
  ac0ModM_p_simulates_divisor d Nat.zero_lt_two (by decide) (by decide)

/-- `AC⁰[6]-Frege` `p`-simulates `AC⁰[3]-Frege` (`3 ∣ 6`). -/
theorem ac0Mod6_p_simulates_ac0Mod3 (d : Nat) :
    PSimulates (ac0ModPFregeSystem 6 (2 * d) (by decide))
      (ac0ModPFregeSystem 3 d (by decide)) :=
  ac0ModM_p_simulates_divisor d (by decide) (by decide) (by decide)

/-- Depth monotonicity of `ac0ModPFregeSystem` as a `PSimulates` relation. -/
theorem ac0ModM_p_simulates_mono {m d₁ d₂ : Nat} (hm : 0 < m) (hd : d₁ ≤ d₂) :
    PSimulates (ac0ModPFregeSystem m d₂ hm) (ac0ModPFregeSystem m d₁ hm) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π.weakenDepth hd, ?_⟩⟩
  show π.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]; omega

/-- **Unconditional Strict Propositional Separation `AC⁰-Frege ⊊_p AC⁰[6]-Frege`:**
for every `d ≥ 2`, `ac0ModPFregeSystem 6 d _` strictly `p`-dominates `ac0PKFregeSystem d`,
`ac0FregeSystem d`, and `dagResSystem`. -/
theorem ac0Mod6_strictly_p_dominates_ac0PKFrege (d : Nat) (hd : 2 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0PKFregeSystem d) := by
  refine ⟨ac0ModPFrege_p_simulates_ac0PKFrege 6 d (by decide), fun hsim => ?_⟩
  have h2_to_6 : PSimulates (ac0ModPFregeSystem 6 d (by decide))
      (ac0ModPFregeSystem 2 1 Nat.zero_lt_two) :=
    psimulates_trans (ac0ModM_p_simulates_mono (by decide) hd) (ac0Mod6_p_simulates_ac0Mod2 1)
  exact ac0PKFrege_cannot_p_simulate_ac0ModP2 d 1 (Nat.le_refl 1)
    (psimulates_trans hsim h2_to_6)

/-- Unconditional strict separation `ac0FregeSystem d ⊊_p ac0ModPFregeSystem 6 d` (`2 ≤ d`). -/
theorem ac0Mod6_strictly_p_dominates_ac0Frege (d : Nat) (hd : 2 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) (ac0FregeSystem d) :=
  ⟨ac0ModPFrege_p_simulates_ac0Frege 6 d (by decide), fun h =>
    (ac0Mod6_strictly_p_dominates_ac0PKFrege d hd).2
      (psimulates_trans (ac0PKFrege_p_simulates_ac0Frege d) h)⟩

/-- Unconditional strict separation `DAGRes ⊊_p AC⁰[6]-Frege` (`2 ≤ d`). -/
theorem ac0Mod6_strictly_p_dominates_dagRes (d : Nat) (hd : 2 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem 6 d (by decide)) dagResSystem :=
  ⟨ac0ModPFrege_p_simulates_dagRes 6 d (by decide) (by omega), fun h =>
    (ac0Mod6_strictly_p_dominates_ac0PKFrege d hd).2
      (psimulates_trans (ac0PKFrege_p_simulates_dagRes_ge (by omega)) h)⟩

/-- **Simultaneous Polynomial Refutations in `AC⁰[6]-Frege`:**
`AC⁰[6]-Frege` (at any depth `d ≥ 2`) simultaneously has polynomial-size refutations of both
cyclic `MOD_2` Tseitin/Partition contradictions and cyclic `MOD_3` Tseitin/Partition contradictions. -/
theorem ac0Mod6_poly_refutes_mod2_and_mod3 (d : Nat) (hd : 2 ≤ d) :
    (∀ m : Nat,
      Nonempty (AC0ModPFregeRefutation 6 (by decide)
        (modPTseitinCNF Nat.zero_lt_two (cyclicModPHypergraph 2 m Nat.zero_lt_two)
          (cyclicModPCharge 2 m Nat.zero_lt_two)) d) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide)
        (modPPartitionCNF (cycleModPPartitionSpec 2 m Nat.zero_lt_two)) d)) ∧
    (∀ m : Nat,
      Nonempty (AC0ModPFregeRefutation 6 (by decide)
        (modPTseitinCNF (by decide : 0 < 3) (cyclicModPHypergraph 3 m (by decide))
          (cyclicModPCharge 3 m (by decide))) d) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide)
        (modPPartitionCNF (cycleModPPartitionSpec 3 m (by decide))) d)) := by
  obtain ⟨_, _, hsim2⟩ := psimulates_trans
    (ac0ModM_p_simulates_mono (m := 6) (by decide) hd) (ac0Mod6_p_simulates_ac0Mod2 1)
  obtain ⟨_, _, hsim3⟩ := psimulates_trans
    (ac0ModM_p_simulates_mono (m := 6) (by decide) hd) (ac0Mod6_p_simulates_ac0Mod3 1)
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have ht := (cyclicModPTseitin_ac0ModPFrege_poly_refutation (p := 2) (m := m) (d := 1)
      (by decide) (Nat.le_refl 1)).1
    have hp := (cycleModPPartition_ac0ModPFrege_poly_refutation (p := 2) (m := m) (d := 1)
      (by decide) (Nat.le_refl 1)).1
    exact ⟨⟨(hsim2 ht).choose⟩, ⟨(hsim2 hp).choose⟩⟩
  · have ht := (cyclicModPTseitin_ac0ModPFrege_poly_refutation (p := 3) (m := m) (d := 1)
      (by decide) (Nat.le_refl 1)).1
    have hp := (cycleModPPartition_ac0ModPFrege_poly_refutation (p := 3) (m := m) (d := 1)
      (by decide) (Nat.le_refl 1)).1
    exact ⟨⟨(hsim3 ht).choose⟩, ⟨(hsim3 hp).choose⟩⟩

/-! ## Section 3: Composite Bounded Arithmetic `V⁰[m]`, `V⁰[k] ⊆ V⁰[m]`, and `V⁰[p], V⁰[q] ⊊ V⁰[p·q]` -/

/-- Exact semantic translation of `Σ^B_0[k]` formulas into `Σ^B_0[k · q]` formulas:
replaces `modP_zero x bound φ` with a `modP_zero` over `z < q * bound` asserting
`∃ x < bound, q * x ≤ z ∧ z < q * (x + 1) ∧ φ'(x)`, multiplying the witness count by `q`. -/
def sigmaB0ModKToModM (k q : Nat) : SigmaB0ModPForm k → SigmaB0ModPForm (k * q)
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .mem t X => .mem t X
  | .const b => .const b
  | .neg φ => .neg (sigmaB0ModKToModM k q φ)
  | .and φ ψ => .and (sigmaB0ModKToModM k q φ) (sigmaB0ModKToModM k q ψ)
  | .or φ ψ => .or (sigmaB0ModKToModM k q φ) (sigmaB0ModKToModM k q ψ)
  | .bAll x b φ => .bAll x b (sigmaB0ModKToModM k q φ)
  | .bEx x b φ => .bEx x b (sigmaB0ModKToModM k q φ)
  | .modP_zero x b φ =>
      let φ' := sigmaB0ModKToModM k q φ
      let z := max b.maxVar (max x φ'.maxVar) + 1
      .modP_zero z (.mul (numConst q) b)
        (.bEx x b (.and (.le (.mul (numConst q) (.var x)) (.var z))
          (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ')))

private theorem countP_range_mul_div (q : Nat) (hq : 0 < q) (P : Nat → Bool) :
    ∀ B : Nat, ((List.range (q * B)).countP fun j => P (j / q)) = q * ((List.range B).countP P)
  | 0 => by simp
  | B + 1 => by
      have hmul : q * (B + 1) = q * B + q := by rw [Nat.mul_add, Nat.mul_one]
      rw [hmul, List.range_add, List.countP_append, countP_range_mul_div q hq P B,
        List.range_succ, List.countP_append, List.countP_singleton, Nat.mul_add]
      congr 1
      rw [List.countP_map]
      have hcongr : ∀ r ∈ List.range q, P ((q * B + r) / q) = P B := fun r hr => by
        have hr_lt : r < q := List.mem_range.mp hr
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
      have heq : (List.range q).countP (fun r => P ((q * B + r) / q)) =
          (List.range q).countP (fun _ => P B) := by
        have haux : ∀ (l : List Nat), (∀ r ∈ l, P ((q * B + r) / q) = P B) →
            l.countP (fun r => P ((q * B + r) / q)) = l.countP (fun _ => P B) := by
          intro l hl; induction l with
          | nil => rfl
          | cons a as ih =>
              simp only [List.countP_cons, hl a List.mem_cons_self,
                ih fun r hr => hl r (List.mem_cons_of_mem _ hr)]
        exact haux (List.range q) hcongr
      change (List.range q).countP (fun r => P ((q * B + r) / q)) = _
      rw [heq]
      cases P B with
      | false =>
          have hz : (List.range q).countP (fun _ => false) = 0 :=
            List.countP_eq_zero.mpr (fun _ _ => by simp)
          rw [hz]; simp
      | true =>
          have hall : (List.range q).countP (fun _ => true) = q := by
            rw [List.countP_eq_length.mpr (fun _ _ => rfl), List.length_range]
          rw [hall]; simp

private theorem numTerm_eval_updateEnv_above (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (z j : Nat) (hz : t.maxVar < z) :
    t.eval (updateEnv ρ z j) σ = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have h1 := NumTerm.evalLen_mapVar id ρ (updateEnv ρ z j) (fun X => (σ X).length) t (fun y hy => by
    have hne : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hne])
  have hmid : ∀ u : NumTerm, u.mapVar id = u := by
    intro u; induction u with
    | zero | one | var _ | len _ => rfl
    | add a b iha ihb => dsimp only [NumTerm.mapVar]; rw [iha, ihb]
    | mul a b iha ihb => dsimp only [NumTerm.mapVar]; rw [iha, ihb]
  rw [hmid] at h1; exact h1

/-- **Exact Semantic Preservation of `V⁰[k] ⊆ V⁰[k · q]` (`satSigmaB0ModP_sigmaB0ModKToModM`):**
for all `0 < k`, `0 < q`, and every `φ : SigmaB0ModPForm k`, `sigmaB0ModKToModM k q φ` has the
exact same truth value as `φ` under every two-sorted assignment `(ρ, σ)`. -/
theorem satSigmaB0ModP_sigmaB0ModKToModM {k q : Nat} (hk : 0 < k) (hq : 0 < q)
    (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm k) (ρ : Nat → Nat),
      satSigmaB0ModP ρ σ (sigmaB0ModKToModM k q φ) = satSigmaB0ModP ρ σ φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]; rw [satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]; rw [satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ ρ,
        satSigmaB0ModP_sigmaB0ModKToModM hk hq σ ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]; rw [satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ ρ,
        satSigmaB0ModP_sigmaB0ModKToModM hk hq σ ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]
      congr 1; funext i
      exact satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]
      congr 1; funext i
      exact satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ (updateEnv ρ x i)
  | .modP_zero x b φ, ρ => by
      let φ' := sigmaB0ModKToModM k q φ
      let z := max b.maxVar (max x φ'.maxVar) + 1
      have hzb : b.maxVar < z := by dsimp only [z]; omega
      have hzx : x < z := by dsimp only [z]; omega
      have hzφ : φ'.maxVar < z := by dsimp only [z]; omega
      dsimp only [sigmaB0ModKToModM, satSigmaB0ModP]
      have hmul_eval : (NumTerm.mul (numConst q) b).eval ρ σ = q * b.eval ρ σ := by
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [numConst_evalLen]
      rw [hmul_eval]
      have hinner : ∀ j ∈ List.range (q * b.eval ρ σ),
          ((List.range (b.eval (updateEnv ρ z j) σ)).any fun i =>
            satSigmaB0ModP (updateEnv (updateEnv ρ z j) x i) σ
              (.and (.le (.mul (numConst q) (.var x)) (.var z))
                (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ'))) =
          satSigmaB0ModP (updateEnv ρ x (j / q)) σ φ := by
        intro j hj; have hj_lt : j < q * b.eval ρ σ := List.mem_range.mp hj
        rw [numTerm_eval_updateEnv_above b ρ σ z j hzb]
        have hdiv_lt : j / q < b.eval ρ σ := by
          rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]; exact hj_lt
        have hlo : q * (j / q) ≤ j := Nat.mul_div_le j q
        have hhi : j < q * (j / q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have hdm := Nat.div_add_mod j q
          have hrm := Nat.mod_lt j hq; omega
        have hφ_eq : ∀ i : Nat,
            satSigmaB0ModP (updateEnv (updateEnv ρ z j) x i) σ φ' =
              satSigmaB0ModP (updateEnv ρ x i) σ φ := fun i => by
          rw [← satSigmaB0ModP_sigmaB0ModKToModM hk hq σ φ (updateEnv ρ x i)]
          refine satSigmaB0ModP_congr_env σ φ' _ _ fun y hy => ?_
          have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hzφ)
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp [updateEnv, hyx, hyz]
        have hpred : ∀ i : Nat,
            satSigmaB0ModP (updateEnv (updateEnv ρ z j) x i) σ
              (.and (.le (.mul (numConst q) (.var x)) (.var z))
                (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ')) =
            (decide (q * i ≤ j) && (decide (j < q * (i + 1)) &&
              satSigmaB0ModP (updateEnv ρ x i) σ φ)) := fun i => by
          have hzx' : z ≠ x := Nat.ne_of_gt hzx
          simp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen, numConst_evalLen,
            updateEnv, hzx', ↓reduceIte, hφ_eq]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨i, _, hbi⟩
          rw [hpred] at hbi; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
          obtain ⟨h1, h2, h3⟩ := hbi
          have hi_eq : i = j / q := by
            have hlt1 : j / q < i + 1 := by
              rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]; exact h2
            have hle1 : i ≤ j / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; exact h1); omega
          subst hi_eq; exact h3
        · intro htrue
          refine ⟨j / q, List.mem_range.mpr hdiv_lt, ?_⟩
          rw [hpred]; simp only [Bool.and_eq_true, decide_eq_true_eq, hlo, hhi, htrue, and_self]
      have hcnt_eq : ((List.range (q * b.eval ρ σ)).countP fun j =>
          (List.range (b.eval (updateEnv ρ z j) σ)).any fun i =>
            satSigmaB0ModP (updateEnv (updateEnv ρ z j) x i) σ
              (.and (.le (.mul (numConst q) (.var x)) (.var z))
                (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ'))) =
          (List.range (q * b.eval ρ σ)).countP fun j =>
            satSigmaB0ModP (updateEnv ρ x (j / q)) σ φ := by
        have haux : ∀ (l : List Nat) (f g : Nat → Bool), (∀ a ∈ l, f a = g a) →
            l.countP f = l.countP g := by
          intro l f g hfg; induction l with
          | nil => rfl
          | cons a as ih =>
              simp only [List.countP_cons, hfg a List.mem_cons_self,
                ih fun r hr => hfg r (List.mem_cons_of_mem _ hr)]
        exact haux _ _ _ hinner
      have hbody_eq : ((List.range (q * b.eval ρ σ)).countP fun j =>
          satSigmaB0ModP (updateEnv ρ z j) σ
            (.bEx x b (.and (.le (.mul (numConst q) (.var x)) (.var z))
              (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ')))) =
          (List.range (q * b.eval ρ σ)).countP fun j =>
            satSigmaB0ModP (updateEnv ρ x (j / q)) σ φ := hcnt_eq
      apply decide_eq_decide.mpr
      change ((List.range (q * b.eval ρ σ)).countP fun j =>
          satSigmaB0ModP (updateEnv ρ z j) σ
            (.bEx x b (.and (.le (.mul (numConst q) (.var x)) (.var z))
              (.and (.lt (.var z) (.mul (numConst q) (.add (.var x) .one))) φ')))) % (k * q) = 0 ↔ _
      rw [hbody_eq, countP_range_mul_div q hq (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ)]
      rw [Nat.mul_comm k q, Nat.mul_mod_mul_left]
      constructor
      · intro h0; exact (Nat.mul_eq_zero.mp h0).resolve_left (Nat.ne_of_gt hq)
      · intro h0; rw [h0, Nat.mul_zero]

/-- Translate a `Σ^B_0[k]`-definable string function into a `Σ^B_0[k · q]`-definable string
function with identical input-output semantics. -/
def strDefModKToModM (k q : Nat) (F : SigmaB0ModPStrDef k) : SigmaB0ModPStrDef (k * q) where
  lenTerm := F.lenTerm
  bitVar := F.bitVar
  bitForm := sigmaB0ModKToModM k q F.bitForm

/-- `strDefModKToModM k q F` evaluates identically to `F` on every `(ρ, σ)`. -/
theorem strDefModKToModM_eval {k q : Nat} (hk : 0 < k) (hq : 0 < q)
    (F : SigmaB0ModPStrDef k) (ρ : Nat → Nat) (σ : Nat → Word) :
    (strDefModKToModM k q F).eval ρ σ = F.eval ρ σ := by
  dsimp only [strDefModKToModM, SigmaB0ModPStrDef.eval]
  refine List.map_congr_left fun i _ => ?_
  exact satSigmaB0ModP_sigmaB0ModKToModM hk hq σ F.bitForm (updateEnv ρ F.bitVar i)

/-- **Composite `V⁰[m]` Witnesses `MOD_k` Prefix Comprehension for Every Divisor `k ∣ m`:** -/
theorem v0ModM_witnesses_modK_prefix {k m : Nat} (hk : 2 ≤ k) (hm : 0 < m) (hdiv : k ∣ m) :
    ∃ F : SigmaB0ModPStrDef m,
      ∀ w : Word,
        let y := F.eval (fun _ => 0) (singleStr w)
        y.length = k * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm k) = true := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : 0 < q := by cases q with | zero => simp at hm | succ _ => exact Nat.succ_pos _
  refine ⟨strDefModKToModM k q (modQPrefixStrDef k), fun w => ?_⟩
  rw [strDefModKToModM_eval (by omega) hq]; exact v0_modq_witnesses_modq_prefix hk w

/-- **Unconditional Strict Bounded-Arithmetic Domination `V⁰[p] ⊊ V⁰[p·q]` and `V⁰[q] ⊊ V⁰[p·q]`:**
for any pair of distinct primes `p ≠ q`, `V⁰[p·q]` semantically embeds both `V⁰[p]` and `V⁰[q]`,
witnesses BOTH `MOD_p` and `MOD_q` prefix comprehension, and translates polynomially into
`AC⁰[p·q]`-Frege, whereas `V⁰[p]` cannot prove `MOD_q` comprehension and `V⁰[q]` cannot prove
`MOD_p` comprehension. -/
theorem v0ModP_strictly_below_v0ModPQ (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0ModP ρ σ (sigmaB0ModKToModM p q φ) = satSigmaB0ModP ρ σ φ) ∧
    (∀ (φ : SigmaB0ModPForm q) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0ModP ρ σ (sigmaB0ModKToModM q p φ) = satSigmaB0ModP ρ σ φ) ∧
    (∃ F : SigmaB0ModPStrDef (p * q), ∀ w : Word,
      let y := F.eval (fun _ => 0) (singleStr w)
      y.length = p * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true) ∧
    (∃ F : SigmaB0ModPStrDef (p * q), ∀ w : Word,
      let y := F.eval (fun _ => 0) (singleStr w)
      y.length = q * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm q) = true) ∧
    IsEmpty (V0ModPSigmaB1Proof p [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP p (isModQPrefixForm q))]) ∧
    IsEmpty (V0ModPSigmaB1Proof q [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP q (isModQPrefixForm p))]) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  exact ⟨fun φ ρ σ => satSigmaB0ModP_sigmaB0ModKToModM hp.pos hq.pos σ φ ρ,
    fun φ ρ σ => satSigmaB0ModP_sigmaB0ModKToModM hq.pos hp.pos σ φ ρ,
    v0ModM_witnesses_modK_prefix hp.two_le hpq (dvd_mul_right p q),
    v0ModM_witnesses_modK_prefix hq.two_le hpq (dvd_mul_left q p),
    v0_modp_cannot_prove_modq_comprehension p q hq hne,
    v0_modp_cannot_prove_modq_comprehension q p hp hne.symm⟩

/-- **Concrete `m = 6` Bounded-Arithmetic Lattice `V⁰ ⊊ {V⁰[2] ⋈ V⁰[3]} ⊊ V⁰[6] ⊆ VTC⁰`:**
specializes `v0ModP_strictly_below_v0ModPQ` to `(p, q) = (2, 3)` and embeds `V⁰[6]` into `VTC⁰`. -/
theorem v0Mod2_and_v0Mod3_strictly_below_v0Mod6 :
    (∀ (φ : SigmaB0ModPForm 2) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0ModP ρ σ (sigmaB0ModKToModM 2 3 φ) = satSigmaB0ModP ρ σ φ) ∧
    (∀ (φ : SigmaB0ModPForm 3) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0ModP ρ σ (sigmaB0ModKToModM 3 2 φ) = satSigmaB0ModP ρ σ φ) ∧
    (∃ F : SigmaB0ModPStrDef 6, ∀ w : Word,
      let y := F.eval (fun _ => 0) (singleStr w)
      y.length = 2 * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 2) = true) ∧
    (∃ F : SigmaB0ModPStrDef 6, ∀ w : Word,
      let y := F.eval (fun _ => 0) (singleStr w)
      y.length = 3 * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 3) = true) ∧
    IsEmpty (V0ModPSigmaB1Proof 2 [] []
      [.bExStr 1 (.mul (numConst 3) (.len 0)) (toModP 2 (isModQPrefixForm 3))]) ∧
    IsEmpty (V0ModPSigmaB1Proof 3 [] []
      [.bExStr 1 (.mul (numConst 2) (.len 0)) (toModP 3 (isModQPrefixForm 2))]) ∧
    (∀ (φ : SigmaB0ModPForm 6) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0TC0 ρ σ (modPToTC0 6 φ) = satSigmaB0ModP ρ σ φ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := v0ModP_strictly_below_v0ModPQ 2 3 (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, fun φ ρ σ => satSigmaB0TC0_modPToTC0 (by decide) σ φ ρ⟩

/-! ## Section 4: Universal Constant-Depth Threshold Simulation `AC⁰[m]-Frege ≤_p TC⁰-Frege` -/

private theorem cmf_max_add (a b k : Nat) : max a b + k = max (a + k) (b + k) := by omega
private theorem cmf_k_add_max (k a b : Nat) : k + max a b = max (k + a) (k + b) := by omega

local macro "cmf_pkt_depth" : tactic =>
  `(tactic| (
    (try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, depth_exFormula, depth_majFormula,
      cmf_max_add, cmf_k_add_max, Nat.max_le] at *)
    (repeat' refine And.intro ?_ ?_) <;> first | assumption | exact Nat.zero_le _ | omega))

local macro "cmf_pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append, size_exFormula, size_majFormula] at *); omega))

/-- Disjunct list of exact-count formulas `Ex_j(fs)` for `j ≤ fs.length` with `j % m = r.val`. -/
def modMPKTDisjuncts {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) : List (PKTFormula n) :=
  ((List.range (fs.length + 1)).filter fun j => decide (j % m = r.val)).map fun j => exFormula j fs

/-- Constant-depth threshold compilation of `MOD_{m, r}(fs)` inside `TC⁰`-Frege (`PKT`):
`⋁_{j ≤ |fs|, j % m = r} Ex_j(fs)`. -/
def modMPKT {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) : PKTFormula n :=
  .orList (modMPKTDisjuncts r fs)

private theorem modMPKT_depth_le {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) :
    (modMPKT r fs).depth ≤ PKTFormula.depth.maxDepth fs + 3 := by
  dsimp only [modMPKT, PKTFormula.depth]
  have hmax : PKTFormula.depth.maxDepth (modMPKTDisjuncts r fs) ≤
      PKTFormula.depth.maxDepth fs + 2 := by
    have haux : ∀ l : List Nat,
        PKTFormula.depth.maxDepth (l.map fun j => exFormula j fs) ≤
          PKTFormula.depth.maxDepth fs + 2 := by
      intro l; induction l with
      | nil => simp [PKTFormula.depth.maxDepth]
      | cons j js ih =>
          simp only [List.map_cons, PKTFormula.depth.maxDepth, depth_exFormula]; omega
    exact haux _
  omega

private theorem modMPKTDisjuncts_len_le {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) :
    (modMPKTDisjuncts r fs).length ≤ fs.length + 1 := by
  dsimp only [modMPKTDisjuncts]; rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])

private theorem modMPKT_size_le {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) :
    (modMPKT r fs).size ≤ (fs.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs) + 1 := by
  dsimp only [modMPKT, PKTFormula.size]
  have hsum : ∀ l : List Nat,
      PKTFormula.size.sumSize (l.map fun j => exFormula j fs) =
        l.length * (4 + 2 * PKTFormula.size.sumSize fs) := by
    intro l; induction l with
    | nil => simp [PKTFormula.size.sumSize]
    | cons j js ih =>
        simp only [List.map_cons, PKTFormula.size.sumSize, size_exFormula, ih, List.length_cons,
          Nat.add_mul, Nat.one_mul]
        omega
  dsimp only [modMPKTDisjuncts]; rw [hsum]
  have hlen : ((List.range (fs.length + 1)).filter fun j => decide (j % m = r.val)).length ≤
      fs.length + 1 :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hm := Nat.mul_le_mul_right (4 + 2 * PKTFormula.size.sumSize fs) hlen; omega

mutual
  /-- Compile any `AC0ModPFormula m n` into a semantically identical `PKTFormula n` of depth
  `≤ 3 * φ.depth`. -/
  def modMToPKT {m n : Nat} : AC0ModPFormula m n → PKTFormula n
    | .var i => .var i
    | .const b => .const b
    | .neg φ => .neg (modMToPKT φ)
    | .bigOr fs => .orList (modMToPKTList fs)
    | .bigAnd fs => .andList (modMToPKTList fs)
    | .modPGate r fs => modMPKT r (modMToPKTList fs)

  /-- List-level companion to `modMToPKT`. -/
  def modMToPKTList {m n : Nat} : List (AC0ModPFormula m n) → List (PKTFormula n)
    | [] => []
    | φ :: fs => modMToPKT φ :: modMToPKTList fs
end

private theorem modMToPKTList_eq_map {m n : Nat} :
    ∀ fs : List (AC0ModPFormula m n), modMToPKTList fs = fs.map modMToPKT
  | [] => rfl
  | φ :: fs => by simp only [modMToPKTList, List.map_cons, modMToPKTList_eq_map fs]

private theorem modMToPKT_clause {m n : Nat} (c : Clause n) :
    modMToPKT (clauseToAC0ModP (p := m) c) = clauseToPKT c := by
  dsimp only [clauseToAC0ModP, clauseToPKT, modMToPKT]; rw [modMToPKTList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_apply, litToAC0ModP, litToPKT]
  cases l.sign <;> rfl

mutual
  /-- Alternation depth bound `(modMToPKT φ).depth ≤ 3 * φ.depth`. -/
  theorem depth_modMToPKT_le {m n : Nat} :
      ∀ φ : AC0ModPFormula m n, (modMToPKT φ).depth ≤ 3 * φ.depth
    | .var _ | .const _ => Nat.zero_le 0
    | .neg φ => depth_modMToPKT_le φ
    | .bigOr fs | .bigAnd fs => by
        dsimp only [modMToPKT, PKTFormula.depth, AC0ModPCircuit.depth]
        have h := maxDepth_modMToPKT_le fs; omega
    | .modPGate r fs => by
        dsimp only [modMToPKT, AC0ModPCircuit.depth]
        have h1 := modMPKT_depth_le r (modMToPKTList fs)
        have h2 := maxDepth_modMToPKT_le fs; omega

  private theorem maxDepth_modMToPKT_le {m n : Nat} :
      ∀ fs : List (AC0ModPFormula m n),
        PKTFormula.depth.maxDepth (modMToPKTList fs) ≤ 3 * AC0ModPCircuit.depth.listMaxDepth fs
    | [] => Nat.zero_le 0
    | φ :: fs => by
        dsimp only [modMToPKTList, PKTFormula.depth.maxDepth, AC0ModPCircuit.depth.listMaxDepth]
        have h1 := depth_modMToPKT_le φ
        have h2 := maxDepth_modMToPKT_le fs; omega
end

private theorem modP_length_le_sumSize {m n : Nat} :
    ∀ fs : List (AC0ModPFormula m n), fs.length ≤ AC0ModPCircuit.size.listSumSize fs
  | [] => Nat.le_refl 0
  | φ :: fs => by
      have h1 : 1 ≤ φ.size := by cases φ <;> dsimp only [AC0ModPCircuit.size] <;> omega
      have h2 := modP_length_le_sumSize fs
      simp only [List.length_cons, AC0ModPCircuit.size.listSumSize]; omega

mutual
  /-- Polynomial-in-`S` symbol-size bound `(modMToPKT φ).size ≤ (6 * S) ^ d * φ.size`. -/
  theorem size_modMToPKT_le {m n S : Nat} (hS1 : 1 ≤ S) :
      ∀ (d : Nat) (φ : AC0ModPFormula m n),
        φ.depth ≤ d → φ.size ≤ S → (modMToPKT φ).size ≤ (6 * S) ^ d * φ.size
    | d, .var _, _, _ | d, .const _, _, _ => by
        have hp : 1 ≤ (6 * S) ^ d := Nat.pow_pos (by omega)
        simp only [modMToPKT, PKTFormula.size, AC0ModPCircuit.size, Nat.mul_one]; exact hp
    | d, .neg φ, hd, hs => by
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.size] at hd hs
        have h := size_modMToPKT_le hS1 d φ hd (by omega)
        have hp : 1 ≤ (6 * S) ^ d := Nat.pow_pos (by omega)
        simp only [modMToPKT, PKTFormula.size, AC0ModPCircuit.size, Nat.mul_add, Nat.mul_one]; omega
    | 0, .bigOr _, hd, _ | 0, .bigAnd _, hd, _ | 0, .modPGate _ _, hd, _ => by
        dsimp only [AC0ModPCircuit.depth] at hd; omega
    | d0 + 1, .bigOr fs, hd, hs => by
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.size] at hd hs
        have hsum := sumSize_modMToPKT_le hS1 d0 fs (by omega) (by omega)
        have hp : 1 ≤ (6 * S) ^ (d0 + 1) := Nat.pow_pos (by omega)
        have htr := Nat.le_trans hsum (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (by omega : d0 ≤ d0 + 1)))
        simp only [modMToPKT, PKTFormula.size, AC0ModPCircuit.size, Nat.mul_add, Nat.mul_one]; omega
    | d0 + 1, .bigAnd fs, hd, hs => by
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.size] at hd hs
        have hsum := sumSize_modMToPKT_le hS1 d0 fs (by omega) (by omega)
        have hp : 1 ≤ (6 * S) ^ (d0 + 1) := Nat.pow_pos (by omega)
        have htr := Nat.le_trans hsum (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) (by omega : d0 ≤ d0 + 1)))
        simp only [modMToPKT, PKTFormula.size, AC0ModPCircuit.size, Nat.mul_add, Nat.mul_one]; omega
    | d0 + 1, .modPGate r fs, hd, hs => by
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.size] at hd hs
        have hp_pos : 1 ≤ (6 * S) ^ d0 := Nat.pow_pos (by omega)
        have hsum := sumSize_modMToPKT_le hS1 d0 fs (by omega) (by omega)
        have hlen : (modMToPKTList fs).length + 1 ≤ S := by
          rw [modMToPKTList_eq_map, List.length_map]
          have := modP_length_le_sumSize fs; omega
        have hmp := modMPKT_size_le r (modMToPKTList fs)
        have hm1 : ((modMToPKTList fs).length + 1) * (4 + 2 * PKTFormula.size.sumSize (modMToPKTList fs)) ≤
            S * (4 + 2 * ((6 * S) ^ d0 * AC0ModPCircuit.size.listSumSize fs)) :=
          Nat.mul_le_mul hlen (by omega)
        have hexp : S * (4 + 2 * ((6 * S) ^ d0 * AC0ModPCircuit.size.listSumSize fs)) =
            4 * S + (2 * S * (6 * S) ^ d0) * AC0ModPCircuit.size.listSumSize fs := by ring
        have hps : (6 * S) ^ (d0 + 1) = 6 * S * (6 * S) ^ d0 := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hhead : 1 + 4 * S ≤ 6 * S * (6 * S) ^ d0 := by
          have : 6 * S * 1 ≤ 6 * S * (6 * S) ^ d0 := Nat.mul_le_mul_left (6 * S) hp_pos; omega
        have htail : (2 * S * (6 * S) ^ d0) * AC0ModPCircuit.size.listSumSize fs ≤
            (6 * S * (6 * S) ^ d0) * AC0ModPCircuit.size.listSumSize fs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        simp only [modMToPKT, AC0ModPCircuit.size, hps, Nat.mul_add, Nat.mul_one]; omega

  private theorem sumSize_modMToPKT_le {m n S : Nat} (hS1 : 1 ≤ S) :
      ∀ (d : Nat) (fs : List (AC0ModPFormula m n)),
        AC0ModPCircuit.depth.listMaxDepth fs ≤ d →
        AC0ModPCircuit.size.listSumSize fs ≤ S →
        PKTFormula.size.sumSize (modMToPKTList fs) ≤
          (6 * S) ^ d * AC0ModPCircuit.size.listSumSize fs
    | _, [], _, _ => by simp [modMToPKTList, PKTFormula.size.sumSize, AC0ModPCircuit.size.listSumSize]
    | d, φ :: fs, hd, hs => by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.size.listSumSize] at hd hs
        have h1 := size_modMToPKT_le hS1 d φ (by omega) (by omega)
        have h2 := sumSize_modMToPKT_le hS1 d fs (by omega) (by omega)
        simp only [modMToPKTList, PKTFormula.size.sumSize, AC0ModPCircuit.size.listSumSize, Nat.mul_add]; omega
end

/-- Translate an `AC0ModPSequent m n` to a `PKTSequent n`. -/
def modMSeqToPKT {m n : Nat} (S : AC0ModPSequent m n) : PKTSequent n :=
  ⟨S.lhs.map modMToPKT, S.rhs.map modMToPKT⟩

private theorem pkt_ex_cons_pos_zero_contra {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[φ, exFormula 0 (φ :: fs)], []⟩ 20 := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hinc := (pkt_th_inc_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    0 φ fs (by omega) (by cmf_pkt_size)).swapL (by cmf_pkt_depth) (by cmf_pkt_size)
  have hz : PKTDerives cnf avail d w ⟨[], [.th 0 fs]⟩ 2 :=
    PKTDerives.thZeroR fs (by cmf_pkt_depth) (by cmf_pkt_size)
  have h1 : PKTDerives cnf avail d w ⟨[φ], [.th 1 (φ :: fs)]⟩ 12 :=
    (PKTDerives.cutGen (.th 0 fs) hz hinc (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => h) (fun _ h => h) (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le
      (by decide)
  have hlt := (pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    0 (φ :: fs) (by omega) (by cmf_pkt_size)).swapL (by cmf_pkt_depth) (by cmf_pkt_size)
  exact (PKTDerives.cutGen (.th 1 (φ :: fs)) h1 hlt
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) (fun _ h => by cases h)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => by cases h) (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le
    (by decide)

private theorem pkt_ex_cons_pos_inv {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (j : Nat) (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[φ, exFormula (j + 1) (φ :: fs)], [exFormula j fs]⟩
      (14 * (fs.length + 1) * (j + 3) + 3 * (j + 2) + 40) := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) (φ :: fs) (by omega) (by cmf_pkt_size)
  have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w)
    (a := j) (b := j + 1) fs (by omega) (by omega) (by cmf_pkt_size)
  have hb1 : PKTDerives cnf avail d w ⟨[φ, .th j fs, φ, exFormula (j + 1) (φ :: fs)], [.th j fs]⟩ 2 :=
    PKTDerives.ax (.th j fs) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by cmf_pkt_depth) (by cmf_pkt_size)
  have hb2 : PKTDerives cnf avail d w ⟨[.th (j + 1) fs, φ, exFormula (j + 1) (φ :: fs)], [.th j fs]⟩
      (14 * (fs.length + 1) * (j + 2) + 3 * (j + 1) + 5) :=
    (PKTDerives.struct hmo (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => hx) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by nlinarith)
  have hthL := PKTDerives.thConsL j φ fs hb1 hb2 (by cmf_pkt_depth) (by cmf_pkt_size)
  have hL : PKTDerives cnf avail d w ⟨[φ, exFormula (j + 1) (φ :: fs)], [.th j fs]⟩
      (14 * (fs.length + 1) * (j + 2) + 3 * (j + 1) + 15) :=
    (PKTDerives.cutGen (.th (j + 1) (φ :: fs)) hge hthL
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => by cases h) (fun x hx => hx) (fun x hx => hx)
      (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by omega)
  have hinc := pkt_th_inc_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) φ fs (by omega) (by cmf_pkt_size)
  have hlt := (pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) (φ :: fs) (by omega) (by cmf_pkt_size)).swapL (by cmf_pkt_depth) (by cmf_pkt_size)
  have hcontra : PKTDerives cnf avail d w ⟨[.th (j + 1) fs, φ, exFormula (j + 1) (φ :: fs)], []⟩ 14 :=
    (PKTDerives.cutGen (.th (j + 2) (φ :: fs)) hinc hlt
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ h => by cases h) (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le
      (by decide)
  have hR := PKTDerives.negR (.th (j + 1) fs) hcontra (by cmf_pkt_depth) (by cmf_pkt_size)
  exact (PKTDerives.andR [.th j fs, .neg (.th (j + 1) fs)]
    (PKTDerivesL.cons hL (PKTDerivesL.cons hR PKTDerivesL.nil))
    (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by nlinarith)

private theorem pkt_ex_cons_neg_inv {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (j : Nat) (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula j (φ :: fs)], [φ, exFormula j fs]⟩
      (14 * (fs.length + 1) * (j + 3) + 3 * (j + 2) + 40) := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hL : PKTDerives cnf avail d w ⟨[exFormula j (φ :: fs)], [.th j fs, φ]⟩ 14 := by
    cases j with
    | zero =>
        exact (PKTDerives.thZeroR (Γ := [exFormula 0 (φ :: fs)]) (Δ := [φ]) fs
          (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by decide)
    | succ j' =>
        have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
          (j' + 1) (φ :: fs) (by omega) (by cmf_pkt_size)
        have hb1 : PKTDerives cnf avail d w ⟨[φ, .th j' fs, exFormula (j' + 1) (φ :: fs)],
            [.th (j' + 1) fs, φ]⟩ 2 :=
          PKTDerives.ax φ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
            (by cmf_pkt_depth) (by cmf_pkt_size)
        have hb2 : PKTDerives cnf avail d w ⟨[.th (j' + 1) fs, exFormula (j' + 1) (φ :: fs)],
            [.th (j' + 1) fs, φ]⟩ 2 :=
          PKTDerives.ax (.th (j' + 1) fs) List.mem_cons_self List.mem_cons_self
            (by cmf_pkt_depth) (by cmf_pkt_size)
        have hthL := PKTDerives.thConsL j' φ fs hb1 hb2 (by cmf_pkt_depth) (by cmf_pkt_size)
        exact (PKTDerives.cutGen (.th (j' + 1) (φ :: fs)) hge hthL
          (fun x hx => hx) (fun _ h => by cases h) (fun x hx => hx) (fun x hx => hx)
          (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by decide)
  have htab := pkt_th_mono_table (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) fs (by omega) (by cmf_pkt_size)
  let av' := monoRow (j + 1) fs ++ avail
  have hwk := pkt_th_weaken_cons (cnf := cnf) (avail := av') (d := d) (w := w)
    (K := j + 1) (k := j + 1) φ fs (Nat.le_succ (j + 1))
    (fun i hi => List.mem_append_left _ (mem_monoRow fs hi)) (by omega) (by cmf_pkt_size)
  have hlt := (pkt_ex_elim_lt (cnf := cnf) (avail := av') (d := d) (w := w)
    j (φ :: fs) (by omega) (by cmf_pkt_size)).swapL (by cmf_pkt_depth) (by cmf_pkt_size)
  have hcontra : PKTDerives cnf av' d w ⟨[.th (j + 1) fs, exFormula j (φ :: fs)], [φ]⟩ 14 :=
    (PKTDerives.cutGen (.th (j + 1) (φ :: fs)) hwk hlt
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => by cases h) (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le
      (by decide)
  have hR_av := PKTDerives.negR (.th (j + 1) fs) hcontra (by cmf_pkt_depth) (by cmf_pkt_size)
  have hR := PKTDerivesL.chain htab hR_av
  have hand := PKTDerives.andR [.th j fs, .neg (.th (j + 1) fs)]
    (PKTDerivesL.cons hL (PKTDerivesL.cons hR PKTDerivesL.nil))
    (by cmf_pkt_depth) (by cmf_pkt_size)
  exact (PKTDerives.struct hand (fun x hx => hx) (fun _ hx => mem_swap2 hx)
    (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by nlinarith)

private theorem pkt_ex_cons_neg_overflow {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula (fs.length + 1) (φ :: fs)], [φ]⟩
      (20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 24) := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
    (fs.length + 1) (φ :: fs) (by omega) (by cmf_pkt_size)
  have hb1 : PKTDerives cnf avail d w ⟨[φ, .th fs.length fs, exFormula (fs.length + 1) (φ :: fs)], [φ]⟩ 2 :=
    PKTDerives.ax φ List.mem_cons_self List.mem_cons_self (by cmf_pkt_depth) (by cmf_pkt_size)
  have hov := pkt_th_overflow_self (cnf := cnf) (avail := avail) (d := d) (w := w)
    fs (by omega) (by cmf_pkt_size)
  have hb2 : PKTDerives cnf avail d w ⟨[.th (fs.length + 1) fs, exFormula (fs.length + 1) (φ :: fs)], [φ]⟩
      (20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 4) :=
    (PKTDerives.struct hov (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ h => by cases h) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by omega)
  have hthL := PKTDerives.thConsL fs.length φ fs hb1 hb2 (by cmf_pkt_depth) (by cmf_pkt_size)
  exact (PKTDerives.cutGen (.th (fs.length + 1) (φ :: fs)) hge hthL
    (fun x hx => hx) (fun _ h => by cases h) (fun x hx => hx) (fun x hx => hx)
    (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by omega)

private theorem pkt_orL_of_forall {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w B : Nat} (gs Γ Δ : List (PKTFormula n))
    (h : ∀ g ∈ gs, PKTDerives cnf avail d w ⟨g :: Γ, Δ⟩ B)
    (hd : (⟨.orList gs :: Γ, Δ⟩ : PKTSequent n).depth ≤ d)
    (hw : (⟨.orList gs :: Γ, Δ⟩ : PKTSequent n).size ≤ w) :
    PKTDerives cnf avail d w ⟨.orList gs :: Γ, Δ⟩ (gs.length * B + 1) := by
  have hL : PKTDerivesL cnf avail d w (gs.map fun g => ⟨g :: Γ, Δ⟩) (gs.length * B) := by
    clear hd hw
    induction gs with
    | nil => simpa using PKTDerivesL.nil (cnf := cnf) (avail := avail) (d := d) (w := w)
    | cons g gs' ih =>
        simp only [List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := h g List.mem_cons_self
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have hc := PKTDerivesL.cons h1 h2
        rw [Nat.add_comm B (gs'.length * B)] at hc; exact hc
  exact PKTDerives.orL gs hL hd hw

private theorem cmf_exRange_bounds {n : Nat} (fs : List (PKTFormula n)) :
    ∀ (off len : Nat),
      PKTFormula.depth.maxDepth (exRange fs off len) ≤ 2 + PKTFormula.depth.maxDepth fs ∧
      PKTFormula.size.sumSize (exRange fs off len) =
        len * (4 + 2 * PKTFormula.size.sumSize fs)
  | _, 0 => ⟨Nat.zero_le _, by simp [exRange, PKTFormula.size.sumSize]⟩
  | off, len + 1 => by
      obtain ⟨hd, hs⟩ := cmf_exRange_bounds fs (off + 1) len
      refine ⟨?_, ?_⟩
      · simp only [exRange, PKTFormula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨by cmf_pkt_depth, hd⟩
      · simp only [exRange, PKTFormula.size.sumSize, exFormula, PKTFormula.size,
          Nat.add_mul, Nat.one_mul]
        omega

private theorem pkt_ex_disjoint_lt {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (j₁ j₂ : Nat) (fs : List (PKTFormula n)) (hlt_j : j₁ < j₂)
    (hd : PKTFormula.depth.maxDepth fs + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize fs + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula j₁ fs, exFormula j₂ fs], []⟩
      (14 * (fs.length + 1) * (j₂ + 1) + 3 * j₂ + 20) := by
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
    j₂ fs (by omega) (by cmf_pkt_size)
  have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w)
    (a := j₁ + 1) (b := j₂) fs (by omega) (by omega) (by cmf_pkt_size)
  have h1 : PKTDerives cnf avail d w ⟨[exFormula j₂ fs], [.th (j₁ + 1) fs]⟩
      (14 * (fs.length + 1) * (j₂ + 1) + 3 * j₂ + 8) :=
    (PKTDerives.cutGen (.th j₂ fs) hge hmo
      (fun x hx => hx) (fun _ h => by cases h) (fun _ h => by cases h) (fun x hx => hx)
      (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by omega)
  have hlt := (pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    j₁ fs (by omega) (by cmf_pkt_size)).swapL (by cmf_pkt_depth) (by cmf_pkt_size)
  exact (PKTDerives.cutGen (.th (j₁ + 1) fs) h1 hlt
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => by cases h)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (by cmf_pkt_depth) (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le (by omega)

private theorem pkt_ex_disjoint {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (j₁ j₂ : Nat) (fs : List (PKTFormula n)) (hne : j₁ ≠ j₂)
    (hd : PKTFormula.depth.maxDepth fs + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize fs + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula j₁ fs, exFormula j₂ fs], []⟩
      (14 * (fs.length + 1) * (max j₁ j₂ + 1) + 3 * max j₁ j₂ + 24) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm : max j₁ j₂ = j₂ := Nat.max_eq_right (Nat.le_of_lt hlt)
    rw [hm]; exact (pkt_ex_disjoint_lt j₁ j₂ fs hlt hd hw).steps_le (by omega)
  · have hm : max j₁ j₂ = j₁ := Nat.max_eq_left (Nat.le_of_lt hgt)
    rw [hm]; exact ((pkt_ex_disjoint_lt j₂ j₁ fs hgt hd hw).swapL (by cmf_pkt_depth) (by cmf_pkt_size)).steps_le
      (by omega)

private theorem modMPKTDisjuncts_maxDepth_le {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) :
    PKTFormula.depth.maxDepth (modMPKTDisjuncts r fs) ≤ 2 + PKTFormula.depth.maxDepth fs := by
  have h := modMPKT_depth_le r fs; dsimp only [modMPKT, PKTFormula.depth] at h; omega

private theorem modMPKTDisjuncts_sumSize_le {m n : Nat} (r : Fin m) (fs : List (PKTFormula n)) :
    PKTFormula.size.sumSize (modMPKTDisjuncts r fs) ≤
      (fs.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs) := by
  have h := modMPKT_size_le r fs; dsimp only [modMPKT, PKTFormula.size] at h; omega

private theorem pkt_cut_exRange_to_modMPKT {m n : Nat} (hm : 0 < m)
    (cnf : CNF n) (avail : List (PKTSequent n)) (d w : Nat)
    (fs' : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth fs' + 3 ≤ d)
    (hw : (m + 4) * ((fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') + 2) + 16 ≤ w) :
    let allM : List (PKTFormula n) := (List.finRange m).map fun r => modMPKT r fs'
    ∀ (off len : Nat), off + len ≤ fs'.length + 1 →
      PKTDerives cnf avail d w ⟨[], exRange fs' off len ++ allM⟩
        (20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) +
          10 * fs'.length + 26 + 4 * off) →
      PKTDerives cnf avail d w ⟨[], allM⟩
        (20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) +
          10 * fs'.length + 26 + 4 * (off + len)) := by
  intro allM
  let Msz := (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') + 2
  have hle_Msz : 4 + 2 * PKTFormula.size.sumSize fs' ≤ Msz := by
    have := Nat.le_mul_of_pos_left (4 + 2 * PKTFormula.size.sumSize fs') (show 0 < fs'.length + 1 by omega)
    dsimp only [Msz]; omega
  have htot_w : m * Msz + 4 * Msz + 16 ≤ w := by
    have : (m + 4) * Msz = m * Msz + 4 * Msz := by ring
    dsimp only [Msz] at this hw ⊢; omega
  have hallM_sz : PKTFormula.size.sumSize allM ≤ m * Msz := by
    have haux : ∀ l : List (Fin m),
        PKTFormula.size.sumSize (l.map fun r => modMPKT r fs') ≤ l.length * Msz := by
      intro l; induction l with
      | nil => simp [PKTFormula.size.sumSize]
      | cons r rs ih =>
          have h1 := modMPKT_size_le r fs'
          simp only [List.map_cons, PKTFormula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
          dsimp only [Msz] at ih ⊢; omega
    dsimp only [allM]; have h := haux (List.finRange m); rwa [List.length_finRange] at h
  have hallM_dp : PKTFormula.depth.maxDepth allM ≤ d := by
    have haux : ∀ l : List (Fin m),
        PKTFormula.depth.maxDepth (l.map fun r => modMPKT r fs') ≤ d := by
      intro l; induction l with
      | nil => exact Nat.zero_le d
      | cons r rs ih =>
          simp only [List.map_cons, PKTFormula.depth.maxDepth]
          have h1 := modMPKT_depth_le r fs'; omega
    exact haux _
  have hcut_step : ∀ (off len : Nat), off + len ≤ fs'.length + 1 →
      PKTDerives cnf avail d w ⟨[], exRange fs' off len ++ allM⟩
        (20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) +
          10 * fs'.length + 26 + 4 * off) →
      PKTDerives cnf avail d w ⟨[], allM⟩
        (20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) +
          10 * fs'.length + 26 + 4 * (off + len)) := by
    intro off len; induction len generalizing off with
    | zero => intro _ h0; simpa [exRange] using h0
    | succ len' ih =>
        intro hbound hcur; simp only [exRange, List.cons_append] at hcur
        let r : Fin m := ⟨off % m, Nat.mod_lt off hm⟩
        have hmem_disj : exFormula off fs' ∈ modMPKTDisjuncts r fs' :=
          List.mem_map.mpr ⟨off, List.mem_filter.mpr
            ⟨List.mem_range.mpr (by omega), decide_eq_true rfl⟩, rfl⟩
        have hax : PKTDerives cnf avail d w ⟨[exFormula off fs'], [exFormula off fs']⟩ 1 :=
          PKTDerives.axRaw (exFormula off fs') (by cmf_pkt_depth) (by cmf_pkt_size)
        have horR : PKTDerives cnf avail d w ⟨[exFormula off fs'], [modMPKT r fs']⟩ 2 :=
          PKTDerives.orR_mem hmem_disj hax
            (by have := modMPKTDisjuncts_maxDepth_le r fs'; cmf_pkt_depth)
            (by have h1 := modMPKTDisjuncts_sumSize_le r fs'
                dsimp only [Msz] at hle_Msz htot_w; cmf_pkt_size)
        obtain ⟨hdR, hsR⟩ := cmf_exRange_bounds fs' (off + 1) len'
        have hsR_le : PKTFormula.size.sumSize (exRange fs' (off + 1) len') ≤ Msz := by
          rw [hsR]
          have := Nat.mul_le_mul_right (4 + 2 * PKTFormula.size.sumSize fs')
            (show len' ≤ fs'.length + 1 by omega)
          dsimp only [Msz]; omega
        have hwk : PKTDerives cnf avail d w
            ⟨[exFormula off fs'], exRange fs' (off + 1) len' ++ allM⟩ 3 :=
          PKTDerives.struct horR (fun _ h => h)
            (fun ψ hψ => by
              rw [List.mem_singleton.mp hψ]
              exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
            (by cmf_pkt_depth) (by cmf_pkt_size)
        have hnext := PKTDerives.cut (exFormula off fs') hcur hwk
          (by cmf_pkt_depth) (by cmf_pkt_size)
        exact (ih (off + 1) (by omega) (hnext.steps_le (by omega))).steps_le (by omega)
  exact hcut_step

private theorem modM_pkt_ffs_bounds {m n d S0 S : Nat} (hS0 : 1 ≤ S0)
    (hS_eq : S = (6 * S0) ^ d * S0)
    (f : AC0ModPFormula m n) (fs : List (AC0ModPFormula m n))
    (f' : PKTFormula n) (fs' : List (PKTFormula n))
    (hf' : f' = modMToPKT f) (hfs' : fs' = fs.map modMToPKT)
    (hd_sub : AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ d)
    (hsz_sub : AC0ModPCircuit.size.listSumSize (f :: fs) ≤ S0) :
    fs'.length ≤ S ∧ PKTFormula.size.sumSize (f' :: fs') ≤ S ∧
    PKTFormula.depth.maxDepth (f' :: fs') + 3 ≤ 3 * d + 6 ∧
    (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') ≤ (S + 2) * (4 + 2 * S) ∧
    (fs'.length + 1 + 1) * (4 + 2 * PKTFormula.size.sumSize (f' :: fs')) ≤ (S + 2) * (4 + 2 * S) := by
  subst hS_eq hf' hfs'
  have hS0_le_S : S0 ≤ (6 * S0) ^ d * S0 := Nat.le_mul_of_pos_left S0 (Nat.pow_pos (by omega))
  have hlen : (fs.map modMToPKT).length ≤ (6 * S0) ^ d * S0 := by
    have := modP_length_le_sumSize fs
    dsimp only [AC0ModPCircuit.size.listSumSize] at hsz_sub; simp only [List.length_map]; omega
  have hsum : PKTFormula.size.sumSize (modMToPKT f :: fs.map modMToPKT) ≤ (6 * S0) ^ d * S0 := by
    have h := sumSize_modMToPKT_le hS0 d (f :: fs) hd_sub hsz_sub
    rw [modMToPKTList_eq_map, List.map_cons] at h; exact Nat.le_trans h (Nat.mul_le_mul_left _ hsz_sub)
  have hdp : PKTFormula.depth.maxDepth (modMToPKT f :: fs.map modMToPKT) + 3 ≤ 3 * d + 6 := by
    have h := maxDepth_modMToPKT_le (f :: fs)
    rw [modMToPKTList_eq_map, List.map_cons] at h; omega
  have hsum_fs : PKTFormula.size.sumSize (fs.map modMToPKT) ≤ (6 * S0) ^ d * S0 := by
    dsimp only [PKTFormula.size.sumSize] at hsum; omega
  exact ⟨hlen, hsum, hdp, Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩

private theorem cmf_step_poly_bound {S a b : Nat} (hS : 1 ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    14 * (a + 1) * (b + 3) + 3 * (b + 2) ≤ 20 * (S + 1) * (S + 1) * (S + 2) := by
  have h1 : 14 * (a + 1) * (b + 3) ≤ 14 * (S + 1) * (S + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega)) (by omega)
  have h2 : 14 * (S + 1) * (S + 3) ≤ 17 * (S + 1) * (S + 1) * (S + 2) := by
    have ht1 : 14 * (S + 3) ≤ 17 * (S + 1) * (S + 2) := by
      have := Nat.mul_le_mul_left 17 (Nat.mul_le_mul_right (S + 2) (show 2 ≤ S + 1 by omega))
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
    have ht2 := Nat.mul_le_mul_left (S + 1) ht1
    have he1 : (S + 1) * (14 * (S + 3)) = 14 * (S + 1) * (S + 3) := by ring
    have he2 : (S + 1) * (17 * (S + 1) * (S + 2)) = 17 * (S + 1) * (S + 1) * (S + 2) := by ring
    omega
  have h3 : 3 * (S + 2) ≤ 3 * (S + 1) * (S + 1) * (S + 2) := by
    have hpos : 1 ≤ (S + 1) * (S + 1) := Nat.mul_pos (show 0 < S + 1 by omega) (show 0 < S + 1 by omega)
    have ht := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (S + 2) hpos)
    have he : 3 * ((S + 1) * (S + 1) * (S + 2)) = 3 * (S + 1) * (S + 1) * (S + 2) := by ring
    omega
  have h4 : 20 * (S + 1) * (S + 1) * (S + 2) =
      17 * (S + 1) * (S + 1) * (S + 2) + 3 * (S + 1) * (S + 1) * (S + 2) := by ring
  omega

private theorem cmf_midB_bound {S : Nat} (hS : 1 ≤ S) :
    (S + 1) * (14 * (S + 1) * (S + 1) + 3 * S + 24) + 2 ≤ 20 * (S + 1) * (S + 1) * (S + 2) + 50 := by
  have ha : (S + 1) * (14 * (S + 1) * (S + 1)) ≤ 14 * (S + 1) * (S + 1) * (S + 2) := by
    have ht := Nat.mul_le_mul_left (14 * (S + 1) * (S + 1)) (show S + 1 ≤ S + 2 by omega)
    have he : (S + 1) * (14 * (S + 1) * (S + 1)) = 14 * (S + 1) * (S + 1) * (S + 1) := by ring
    omega
  have h4 : (S + 1) * (3 * S) ≤ 3 * (S + 1) * (S + 1) * (S + 2) := by
    have ht1 : 3 * S ≤ 3 * (S + 1) * (S + 2) := by
      have := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (S + 2) (show 1 ≤ S + 1 by omega))
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
    have ht2 := Nat.mul_le_mul_left (S + 1) ht1
    have he : (S + 1) * (3 * (S + 1) * (S + 2)) = 3 * (S + 1) * (S + 1) * (S + 2) := by ring
    omega
  have h5 : 24 * (S + 1) ≤ 3 * (S + 1) * (S + 1) * (S + 2) + 48 := by
    by_cases hS3 : S ≤ 1
    · omega
    · have ht1 : 8 ≤ (S + 1) * (S + 2) := by
        have : 3 * 4 ≤ (S + 1) * (S + 2) := Nat.mul_le_mul (by omega) (by omega); omega
      have ht2 := Nat.mul_le_mul_left (3 * (S + 1)) ht1
      have he : 3 * (S + 1) * ((S + 1) * (S + 2)) = 3 * (S + 1) * (S + 1) * (S + 2) := by ring
      omega
  have htot : 20 * (S + 1) * (S + 1) * (S + 2) =
      14 * (S + 1) * (S + 1) * (S + 2) + 3 * (S + 1) * (S + 1) * (S + 2) +
      3 * (S + 1) * (S + 1) * (S + 2) := by ring
  have hexp : (S + 1) * (14 * (S + 1) * (S + 1) + 3 * S + 24) + 2 =
      (S + 1) * (14 * (S + 1) * (S + 1)) + (S + 1) * (3 * S) + 24 * (S + 1) + 2 := by ring
  omega

private theorem sim_ac0ModM_step_in_pkt {m n d S0 : Nat} (hm : 0 < m)
    (cnf : CNF n) (prev : List (AC0ModPSequent m n)) (s : AC0ModPFregeStep m n)
    (hS0 : 1 ≤ S0)
    (hval : s.isValid hm cnf prev = true)
    (hdp : (s.sequent hm).depth ≤ d)
    (hsz : (s.sequent hm).size ≤ S0) :
    let S := (6 * S0) ^ d * S0
    PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6)
      ((m + 8) * (S + 2) * (6 * S + 16) + 64)
      (modMSeqToPKT (s.sequent hm))
      (80 * (S + 4) ^ 4 + 4 * m + 64) := by
  intro S
  let w := (m + 8) * (S + 2) * (6 * S + 16) + 64
  let B := 80 * (S + 4) ^ 4 + 4 * m + 64
  have hpow1 : 1 ≤ (6 * S0) ^ d := Nat.pow_pos (by omega)
  have hS1 : 1 ≤ S := Nat.mul_pos hpow1 hS0
  have hS0_le_S : S0 ≤ S := Nat.le_mul_of_pos_left S0 hpow1
  have hw64 : 64 ≤ w := by dsimp only [w]; omega
  have hw8_S : 8 * S + 24 ≤ w := by
    have h1 : 1 * 2 * (6 * S + 16) ≤ (m + 8) * (S + 2) * (6 * S + 16) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_refl _)
    dsimp only [w]; omega
  have hw_ms : 2 * ((S + 2) * (4 + 2 * S)) + 4 * S + 40 ≤ w := by
    have h1 : 4 * (S + 2) * (6 * S + 16) ≤ (m + 8) * (S + 2) * (6 * S + 16) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2 * ((S + 2) * (4 + 2 * S)) + 4 * S ≤ 4 * (S + 2) * (6 * S + 16) := by
      have ha : 2 * ((S + 2) * (4 + 2 * S)) ≤ 2 * ((S + 2) * (6 * S + 16)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (S + 2) (by omega))
      have hb : 4 * S ≤ 2 * ((S + 2) * (6 * S + 16)) := by
        have := Nat.le_mul_of_pos_left (6 * S + 16) (show 0 < S + 2 by omega); omega
      have hc : 4 * (S + 2) * (6 * S + 16) = 2 * ((S + 2) * (6 * S + 16)) + 2 * ((S + 2) * (6 * S + 16)) := by ring
      omega
    dsimp only [w]; omega
  have hS_le_w : S ≤ w := by omega
  have hsz_tr : (modMSeqToPKT (s.sequent hm)).size ≤ S := by
    dsimp only [modMSeqToPKT, PKTSequent.size]; rw [← modMToPKTList_eq_map, ← modMToPKTList_eq_map]
    dsimp only [AC0ModPSequent.depth] at hdp
    dsimp only [AC0ModPSequent.size] at hsz
    have h1 := sumSize_modMToPKT_le hS0 d (s.sequent hm).lhs (by omega) (by omega)
    have h2 := sumSize_modMToPKT_le hS0 d (s.sequent hm).rhs (by omega) (by omega)
    have h3 : (6 * S0) ^ d * (AC0ModPCircuit.size.listSumSize (s.sequent hm).lhs +
        AC0ModPCircuit.size.listSumSize (s.sequent hm).rhs) + (6 * S0) ^ d ≤ S := by
      have := Nat.mul_le_mul_left ((6 * S0) ^ d)
        (show AC0ModPCircuit.size.listSumSize (s.sequent hm).lhs +
          AC0ModPCircuit.size.listSumSize (s.sequent hm).rhs + 1 ≤ S0 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    rw [Nat.mul_add] at h3; omega
  have htr_dp : (modMSeqToPKT (s.sequent hm)).depth ≤ 3 * d + 6 := by
    dsimp only [modMSeqToPKT, PKTSequent.depth]; rw [← modMToPKTList_eq_map, ← modMToPKTList_eq_map]
    have h1 := maxDepth_modMToPKT_le (s.sequent hm).lhs
    have h2 := maxDepth_modMToPKT_le (s.sequent hm).rhs
    dsimp only [AC0ModPSequent.depth] at hdp; omega
  have htr_sz : (modMSeqToPKT (s.sequent hm)).size ≤ w := Nat.le_trans hsz_tr hS_le_w
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hB_S4 : (S + 2) * (20 * (S + 1) * (S + 1) * (S + 2) + 50) + 2 ≤ B := by
    have h1 : (S + 2) * (20 * (S + 1) * (S + 1) * (S + 2)) ≤ 20 * (S + 4) ^ 4 := by
      have ha : (S + 2) * (S + 1) * (S + 1) * (S + 2) ≤ (S + 4) ^ 4 := by
        have : (S + 4) ^ 4 = (S + 4) * (S + 4) * (S + 4) * (S + 4) := by ring
        rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      have hb : (S + 2) * (20 * (S + 1) * (S + 1) * (S + 2)) = 20 * ((S + 2) * (S + 1) * (S + 1) * (S + 2)) := by ring
      rw [hb]; exact Nat.mul_le_mul_left 20 ha
    have h2 : (S + 2) * 50 ≤ 50 * (S + 4) ^ 4 := by
      have : S + 2 ≤ (S + 4) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (S + 4))
      have := Nat.mul_le_mul_left 50 this; omega
    dsimp only [B]; rw [Nat.mul_add]; omega
  cases s with
  | hyp c =>
      have hseq : modMSeqToPKT ((AC0ModPFregeStep.hyp (p := m) c).sequent hm) =
          ⟨[], [clauseToPKT c]⟩ := by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT_clause]
      rw [hseq]; exact (PKTDerives.hyp (of_decide_eq_true hval)
        (by rw [hseq] at htr_dp; dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth] at htr_dp; omega)
        (by rw [hseq] at htr_sz; dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at htr_sz; omega)).steps_le hB1
  | ax φ =>
      exact (PKTDerives.axRaw (modMToPKT φ)
        (by simp only [modMSeqToPKT, AC0ModPFregeStep.sequent, List.map_cons, List.map_nil,
              PKTSequent.depth, PKTFormula.depth.maxDepth] at htr_dp; omega)
        (by simp only [modMSeqToPKT, AC0ModPFregeStep.sequent, List.map_cons, List.map_nil,
              PKTSequent.size, PKTFormula.size.sumSize] at htr_sz; omega)).steps_le hB1
  | constFalseL =>
      exact (PKTDerives.constFalseL List.mem_cons_self htr_dp htr_sz).steps_le (by omega)
  | constTrueR =>
      exact (PKTDerives.constTrueR List.mem_cons_self htr_dp htr_sz).steps_le (by omega)
  | struct idx Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      cases hi : prev[idx]? with
      | none => rw [hi] at hval; cases hval
      | some T =>
          rw [hi] at hval; simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hT : modMSeqToPKT T ∈ prev.map modMSeqToPKT :=
            List.mem_map.mpr ⟨T, List.mem_of_getElem? hi, rfl⟩
          exact (PKTDerives.struct (PKTDerives.avail_mem hT)
            (fun φ hφ => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact List.mem_map_of_mem (hval.1 a ha))
            (fun ψ hψ => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hψ; exact List.mem_map_of_mem (hval.2 b hb))
            htr_dp htr_sz).steps_le hB1
  | cut i j φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      cases hi : prev[i]? with
      | none => rw [hi] at hval; cases hval
      | some S1 =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hval; cases hval
          | some S2 =>
              rw [hi, hj] at hval; simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨⟨⟨hr1, hl2⟩, hl1⟩, hr2⟩ := hval
              have hS1_eq : S1 = ⟨Γ, φ :: Δ⟩ := by cases S1; simp_all
              have hS2_eq : S2 = ⟨φ :: Γ, Δ⟩ := by cases S2; simp_all
              have h1 : modMSeqToPKT ⟨Γ, φ :: Δ⟩ ∈ prev.map modMSeqToPKT :=
                List.mem_map.mpr ⟨S1, List.mem_of_getElem? hi, hS1_eq ▸ rfl⟩
              have h2 : modMSeqToPKT ⟨φ :: Γ, Δ⟩ ∈ prev.map modMSeqToPKT :=
                List.mem_map.mpr ⟨S2, List.mem_of_getElem? hj, hS2_eq ▸ rfl⟩
              exact (PKTDerives.cut (modMToPKT φ) (PKTDerives.avail_mem h1)
                (PKTDerives.avail_mem h2) htr_dp htr_sz).steps_le hB1
  | negL i φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
      have h1 : modMSeqToPKT ⟨Γ, φ :: Δ⟩ ∈ prev.map modMSeqToPKT :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩
      exact (PKTDerives.negL (modMToPKT φ) (PKTDerives.avail_mem h1) htr_dp htr_sz).steps_le hB1
  | negR i φ Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
      have h1 : modMSeqToPKT ⟨φ :: Γ, Δ⟩ ∈ prev.map modMSeqToPKT :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩
      exact (PKTDerives.negR (modMToPKT φ) (PKTDerives.avail_mem h1) htr_dp htr_sz).steps_le hB1
  | andL i idx fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1 : modMSeqToPKT ⟨fs.getD idx (.const true) :: Γ, Δ⟩ ∈ prev.map modMSeqToPKT :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? (of_decide_eq_true hval.2), rfl⟩
      have hgd := getD_map_lt_modP (modMToPKT (m := m)) (.const true) (.const false) fs idx hval.1
      simp only [modMSeqToPKT, List.map_cons] at h1
      have hstep := PKTDerives.andL (cnf := cnf) (d := 3 * d + 6) (w := w)
        idx (fs.map modMToPKT) (by rw [List.length_map]; exact hval.1)
        (by rw [hgd]; exact PKTDerives.avail_mem h1)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_dp)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_sz)
      have hres : PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          (modMSeqToPKT ((AC0ModPFregeStep.andL i idx fs Γ Δ).sequent hm)) 1 := by
        simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using hstep
      exact hres.steps_le hB1
  | orR i idx fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1 : modMSeqToPKT ⟨Γ, fs.getD idx (.const false) :: Δ⟩ ∈ prev.map modMSeqToPKT :=
        List.mem_map.mpr ⟨_, List.mem_of_getElem? (of_decide_eq_true hval.2), rfl⟩
      have hgd := getD_map_lt_modP (modMToPKT (m := m)) (.const false) (.const false) fs idx hval.1
      simp only [modMSeqToPKT, List.map_cons] at h1
      have hstep := PKTDerives.orR (cnf := cnf) (d := 3 * d + 6) (w := w)
        idx (fs.map modMToPKT) (by rw [List.length_map]; exact hval.1)
        (by rw [hgd]; exact PKTDerives.avail_mem h1)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_dp)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_sz)
      have hres : PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          (modMSeqToPKT ((AC0ModPFregeStep.orR i idx fs Γ Δ).sequent hm)) 1 := by
        simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using hstep
      exact hres.steps_le hB1
  | andR ks fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hL : PKTDerivesL cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          ((fs.map modMToPKT).map fun g => ⟨Γ.map modMToPKT, g :: Δ.map modMToPKT⟩) 0 :=
        PKTDerivesL.of_avail fun T hT => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
          have hjk : j < ks.length := by omega
          have hzip : (ks[j]'hjk, fs[j]'hj) ∈ ks.zip fs :=
            List.mem_iff_getElem.mpr ⟨j, by simp [hjk, hj], by rw [List.getElem_zip]⟩
          exact List.mem_map.mpr ⟨_, List.mem_of_getElem? (hval.2 _ hzip), rfl⟩
      have hstep := PKTDerives.andR (fs.map modMToPKT) hL
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_dp)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_sz)
      have hres : PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          (modMSeqToPKT ((AC0ModPFregeStep.andR ks fs Γ Δ).sequent hm)) 1 := by
        simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using hstep
      exact hres.steps_le hB1
  | orL ks fs Γ Δ =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hL : PKTDerivesL cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          ((fs.map modMToPKT).map fun g => ⟨g :: Γ.map modMToPKT, Δ.map modMToPKT⟩) 0 :=
        PKTDerivesL.of_avail fun T hT => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
          have hjk : j < ks.length := by omega
          have hzip : (ks[j]'hjk, fs[j]'hj) ∈ ks.zip fs :=
            List.mem_iff_getElem.mpr ⟨j, by simp [hjk, hj], by rw [List.getElem_zip]⟩
          exact List.mem_map.mpr ⟨_, List.mem_of_getElem? (hval.2 _ hzip), rfl⟩
      have hstep := PKTDerives.orL (fs.map modMToPKT) hL
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_dp)
        (by simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using htr_sz)
      have hres : PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          (modMSeqToPKT ((AC0ModPFregeStep.orL ks fs Γ Δ).sequent hm)) 1 := by
        simpa [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map] using hstep
      exact hres.steps_le hB1
  | modPEmptyTrue =>
      have hth0 := PKTDerives.thZeroR ([] : List (PKTFormula n)) (cnf := cnf)
        (avail := prev.map modMSeqToPKT) (d := 3 * d + 6) (w := w) (Γ := []) (Δ := [])
        (by cmf_pkt_depth) (by cmf_pkt_size)
      have hth1 := PKTDerives.thEmptyL 0 (cnf := cnf) (avail := prev.map modMSeqToPKT)
        (d := 3 * d + 6) (w := w) (Γ := []) (Δ := []) (by cmf_pkt_depth) (by cmf_pkt_size)
      have hneg1 := PKTDerives.negR (.th 1 []) hth1 (by cmf_pkt_depth) (by cmf_pkt_size)
      have hex0 := PKTDerives.andR [.th 0 [], .neg (.th 1 [])]
        (PKTDerivesL.cons hth0 (PKTDerivesL.cons hneg1 PKTDerivesL.nil))
        (by cmf_pkt_depth) (by cmf_pkt_size)
      have hmem : exFormula 0 ([] : List (PKTFormula n)) ∈ modMPKTDisjuncts ⟨0, hm⟩ [] :=
        List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by simp),
          decide_eq_true (Nat.zero_mod m)⟩, rfl⟩
      have hor := PKTDerives.orR_mem hmem hex0
        (by have := modMPKTDisjuncts_maxDepth_le (⟨0, hm⟩ : Fin m) ([] : List (PKTFormula n)); cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le (⟨0, hm⟩ : Fin m) ([] : List (PKTFormula n))
            simp only [List.length_nil] at this; cmf_pkt_size)
      have hseq_eq : modMSeqToPKT ((AC0ModPFregeStep.modPEmptyTrue (p := m) (n := n)).sequent hm) =
          ⟨[], [modMPKT ⟨0, hm⟩ ([] : List (PKTFormula n))]⟩ := by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList]
      rw [hseq_eq]; exact hor.steps_le (by omega)
  | modPEmptyFalse r =>
      have hr0 : r.val ≠ 0 := of_decide_eq_true hval
      have hnil : modMPKTDisjuncts r ([] : List (PKTFormula n)) = [] := by
        dsimp only [modMPKTDisjuncts]; simp only [List.length_nil, Nat.zero_add]
        have hf : ((List.range 1).filter fun j => decide (j % m = r.val)) = [] := by
          simp [List.range_succ, Nat.zero_mod, Ne.symm hr0]
        rw [hf]; rfl
      have hor := PKTDerives.orL ([] : List (PKTFormula n)) (Γ := []) (Δ := [])
        (PKTDerivesL.nil (cnf := cnf) (avail := prev.map modMSeqToPKT) (d := 3 * d + 6) (w := w))
        (by cmf_pkt_depth) (by cmf_pkt_size)
      have hseq_eq : modMSeqToPKT ((AC0ModPFregeStep.modPEmptyFalse (n := n) r).sequent hm) =
          ⟨[.orList []], []⟩ := by
        simp only [modMSeqToPKT, AC0ModPFregeStep.sequent, List.map_cons, List.map_nil,
          modMToPKT, modMToPKTList, modMPKT, hnil]
      rw [hseq_eq]; exact hor.steps_le hB1
  | modPStepTrueIn r f fs =>
      let f' := modMToPKT f; let fs' := fs.map modMToPKT
      have ⟨hlen_fs, hsum_ffs, hd_ffs, hms1, hms2⟩ :=
        modM_pkt_ffs_bounds (d := d) (S := S) hS0 rfl f fs f' fs' rfl rfl
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp ⊢; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsz ⊢; omega)
      let brB := 20 * (S + 1) * (S + 1) * (S + 2) + 50
      have hbr : ∀ g ∈ modMPKTDisjuncts (prevMod hm r) fs',
          PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g, f'], [modMPKT r (f' :: fs')]⟩ brB := by
        intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hj_lt, hj_mod⟩ := List.mem_filter.mp hj
        have hj_le : j ≤ fs'.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj_lt)
        have h1 := pkt_ex_cons_pos (cnf := cnf) (avail := prev.map modMSeqToPKT)
          (d := 3 * d + 6) (w := w) j f' fs' (by omega) (by omega)
        have hmem_r : exFormula (j + 1) (f' :: fs') ∈ modMPKTDisjuncts r (f' :: fs') :=
          List.mem_map.mpr ⟨j + 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by simp; omega),
            decide_eq_true ((mod_succ_eq_iff_mod_eq_prevMod hm r j).mpr (of_decide_eq_true hj_mod))⟩, rfl⟩
        have h2 := PKTDerives.orR_mem hmem_r h1
          (by have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this; cmf_pkt_size)
        have h3 := h2.swapL
          (by have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this; cmf_pkt_size)
        have := cmf_step_poly_bound hS1 hlen_fs (show j ≤ S by omega)
        exact h3.steps_le (by dsimp only [brB]; omega)
      have hor := pkt_orL_of_forall (modMPKTDisjuncts (prevMod hm r) fs') [f'] [modMPKT r (f' :: fs')] hbr
        (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hsw := hor.swapL
        (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hdl := modMPKTDisjuncts_len_le (prevMod hm r) fs'
      rw [show modMSeqToPKT ((AC0ModPFregeStep.modPStepTrueIn r f fs).sequent hm) =
          ⟨[f', modMPKT (prevMod hm r) fs'], [modMPKT r (f' :: fs')]⟩ by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map, f', fs']]
      exact hsw.steps_le (by
        have := Nat.mul_le_mul_right brB (show (modMPKTDisjuncts (prevMod hm r) fs').length ≤ S + 2 by omega)
        dsimp only [brB] at *; omega)
  | modPStepTrueOut r f fs =>
      let f' := modMToPKT f; let fs' := fs.map modMToPKT
      have ⟨hlen_fs, hsum_ffs, hd_ffs, hms1, hms2⟩ :=
        modM_pkt_ffs_bounds (d := d) (S := S) hS0 rfl f fs f' fs' rfl rfl
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp ⊢; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsz ⊢; omega)
      let brB := 20 * (S + 1) * (S + 1) * (S + 2) + 50
      have hbr : ∀ g ∈ modMPKTDisjuncts r (f' :: fs'),
          PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g, f'], [modMPKT (prevMod hm r) fs']⟩ brB := by
        intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hk_lt, hk_mod⟩ := List.mem_filter.mp hk
        have hk_le : k ≤ fs'.length + 1 := by
          have := List.mem_range.mp hk_lt; simp only [List.length_cons] at this; omega
        cases k with
        | zero =>
            have h0 := pkt_ex_cons_pos_zero_contra (cnf := cnf) (avail := prev.map modMSeqToPKT)
              (d := 3 * d + 6) (w := w) f' fs' (by omega) (by omega)
            have h1 := PKTDerives.struct (Δ' := [modMPKT (prevMod hm r) fs']) h0
              (fun _ hx => mem_swap2 hx) (fun _ h => by cases h)
              (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'; dsimp only [modMPKT]; cmf_pkt_depth)
              (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'; dsimp only [modMPKT]; cmf_pkt_size)
            exact h1.steps_le (by dsimp only [brB]; omega)
        | succ j =>
            have h1 := pkt_ex_cons_pos_inv (cnf := cnf) (avail := prev.map modMSeqToPKT)
              (d := 3 * d + 6) (w := w) j f' fs' (by omega) (by omega)
            have hmem_p : exFormula j fs' ∈ modMPKTDisjuncts (prevMod hm r) fs' :=
              List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
                decide_eq_true ((mod_succ_eq_iff_mod_eq_prevMod hm r j).mp (of_decide_eq_true hk_mod))⟩, rfl⟩
            have h2 := PKTDerives.orR_mem hmem_p h1
              (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'; cmf_pkt_depth)
              (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'; cmf_pkt_size)
            have h3 := h2.swapL
              (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'; cmf_pkt_depth)
              (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'; cmf_pkt_size)
            have := cmf_step_poly_bound hS1 hlen_fs (show j ≤ S by omega)
            exact h3.steps_le (by dsimp only [brB]; omega)
      have hor := pkt_orL_of_forall (modMPKTDisjuncts r (f' :: fs')) [f'] [modMPKT (prevMod hm r) fs'] hbr
        (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hsw := hor.swapL
        (by have := modMPKTDisjuncts_maxDepth_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le (prevMod hm r) fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hdl := modMPKTDisjuncts_len_le r (f' :: fs'); simp only [List.length_cons] at hdl
      rw [show modMSeqToPKT ((AC0ModPFregeStep.modPStepTrueOut r f fs).sequent hm) =
          ⟨[f', modMPKT r (f' :: fs')], [modMPKT (prevMod hm r) fs']⟩ by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map, f', fs']]
      exact hsw.steps_le (by
        have := Nat.mul_le_mul_right brB (show (modMPKTDisjuncts r (f' :: fs')).length ≤ S + 2 by omega)
        dsimp only [brB] at *; omega)
  | modPStepFalseIn r f fs =>
      let f' := modMToPKT f; let fs' := fs.map modMToPKT
      have ⟨hlen_fs, hsum_ffs, hd_ffs, hms1, hms2⟩ :=
        modM_pkt_ffs_bounds (d := d) (S := S) hS0 rfl f fs f' fs' rfl rfl
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp ⊢; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsz ⊢; omega)
      let brB := 20 * (S + 1) * (S + 1) * (S + 2) + 50
      have hbr : ∀ g ∈ modMPKTDisjuncts r fs',
          PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g], [f', modMPKT r (f' :: fs')]⟩ brB := by
        intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hj_lt, hj_mod⟩ := List.mem_filter.mp hj
        have hj_le : j ≤ fs'.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj_lt)
        have h1 := pkt_ex_cons_neg (cnf := cnf) (avail := prev.map modMSeqToPKT)
          (d := 3 * d + 6) (w := w) j f' fs' (by omega) (by omega)
        have h2 := PKTDerives.negL_inv f' h1 (by cmf_pkt_depth) (by cmf_pkt_size)
        have h3 := PKTDerives.struct h2 (fun x hx => hx) (fun _ hx => mem_swap2 hx)
          (by cmf_pkt_depth) (by cmf_pkt_size)
        have hmem_r : exFormula j (f' :: fs') ∈ modMPKTDisjuncts r (f' :: fs') :=
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by simp; omega), hj_mod⟩, rfl⟩
        have h4 := PKTDerives.orR_mem hmem_r h3
          (by have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this; cmf_pkt_size)
        have h5 := PKTDerives.struct h4 (fun x hx => hx) (fun _ hx => mem_swap2 hx)
          (by have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
              dsimp only [modMPKT]; cmf_pkt_size)
        have h1' := cmf_step_poly_bound hS1 hlen_fs (show j ≤ S by omega)
        have h2' : 14 * (fs'.length + 1) * (j + 2) ≤ 14 * (fs'.length + 1) * (j + 3) :=
          Nat.mul_le_mul_left _ (by omega)
        exact h5.steps_le (by dsimp only [brB]; omega)
      have hor := pkt_orL_of_forall (modMPKTDisjuncts r fs') [] [f', modMPKT r (f' :: fs')] hbr
        (by have := modMPKTDisjuncts_maxDepth_le r fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le r fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hdl := modMPKTDisjuncts_len_le r fs'
      rw [show modMSeqToPKT ((AC0ModPFregeStep.modPStepFalseIn r f fs).sequent hm) =
          ⟨[modMPKT r fs'], [f', modMPKT r (f' :: fs')]⟩ by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map, f', fs']]
      exact hor.steps_le (by
        have := Nat.mul_le_mul_right brB (show (modMPKTDisjuncts r fs').length ≤ S + 2 by omega)
        dsimp only [brB] at *; omega)
  | modPStepFalseOut r f fs =>
      let f' := modMToPKT f; let fs' := fs.map modMToPKT
      have ⟨hlen_fs, hsum_ffs, hd_ffs, hms1, hms2⟩ :=
        modM_pkt_ffs_bounds (d := d) (S := S) hS0 rfl f fs f' fs' rfl rfl
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
                AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp ⊢; omega)
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsz ⊢; omega)
      let brB := 20 * (S + 1) * (S + 1) * (S + 2) + 50
      have hbr : ∀ g ∈ modMPKTDisjuncts r (f' :: fs'),
          PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g], [f', modMPKT r fs']⟩ brB := by
        intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hk_lt, hk_mod⟩ := List.mem_filter.mp hk
        have hk_le : k ≤ fs'.length + 1 := by
          have := List.mem_range.mp hk_lt; simp only [List.length_cons] at this; omega
        by_cases htop : k = fs'.length + 1
        · subst htop
          have h0 := pkt_ex_cons_neg_overflow (cnf := cnf) (avail := prev.map modMSeqToPKT)
            (d := 3 * d + 6) (w := w) f' fs' (by omega) (by omega)
          have h1 := PKTDerives.struct (Δ' := [f', modMPKT r fs']) h0 (fun x hx => hx)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (by have := modMPKTDisjuncts_maxDepth_le r fs'; dsimp only [modMPKT]; cmf_pkt_depth)
            (by have := modMPKTDisjuncts_sumSize_le r fs'; dsimp only [modMPKT]; cmf_pkt_size)
          have hmul3 : (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) ≤
              (S + 1) * (S + 1) * (S + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
          have h20 := Nat.mul_le_mul_left 20 hmul3
          have he1 : 20 * ((fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2)) =
              20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) := by ring
          have he2 : 20 * ((S + 1) * (S + 1) * (S + 2)) = 20 * (S + 1) * (S + 1) * (S + 2) := by ring
          exact h1.steps_le (by dsimp only [brB]; omega)
        · have hk_in : k < fs'.length + 1 := by omega
          have h1 := pkt_ex_cons_neg_inv (cnf := cnf) (avail := prev.map modMSeqToPKT)
            (d := 3 * d + 6) (w := w) k f' fs' (by omega) (by omega)
          have h2 := PKTDerives.struct h1 (fun x hx => hx) (fun _ hx => mem_swap2 hx)
            (by cmf_pkt_depth) (by cmf_pkt_size)
          have hmem_r : exFormula k fs' ∈ modMPKTDisjuncts r fs' :=
            List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk_in, hk_mod⟩, rfl⟩
          have h3 := PKTDerives.orR_mem hmem_r h2
            (by have := modMPKTDisjuncts_maxDepth_le r fs'; cmf_pkt_depth)
            (by have := modMPKTDisjuncts_sumSize_le r fs'; cmf_pkt_size)
          have h4 := PKTDerives.struct h3 (fun x hx => hx) (fun _ hx => mem_swap2 hx)
            (by have := modMPKTDisjuncts_maxDepth_le r fs'; dsimp only [modMPKT]; cmf_pkt_depth)
            (by have := modMPKTDisjuncts_sumSize_le r fs'; dsimp only [modMPKT]; cmf_pkt_size)
          have := cmf_step_poly_bound hS1 hlen_fs (show k ≤ S by omega)
          exact h4.steps_le (by dsimp only [brB]; omega)
      have hor := pkt_orL_of_forall (modMPKTDisjuncts r (f' :: fs')) [] [f', modMPKT r fs'] hbr
        (by have := modMPKTDisjuncts_maxDepth_le r fs'
            have := modMPKTDisjuncts_maxDepth_le r (f' :: fs'); dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le r fs'
            have := modMPKTDisjuncts_sumSize_le r (f' :: fs'); simp only [List.length_cons] at this
            dsimp only [modMPKT]; cmf_pkt_size)
      have hdl := modMPKTDisjuncts_len_le r (f' :: fs'); simp only [List.length_cons] at hdl
      rw [show modMSeqToPKT ((AC0ModPFregeStep.modPStepFalseOut r f fs).sequent hm) =
          ⟨[modMPKT r (f' :: fs')], [f', modMPKT r fs']⟩ by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map, f', fs']]
      exact hor.steps_le (by
        have := Nat.mul_le_mul_right brB (show (modMPKTDisjuncts r (f' :: fs')).length ≤ S + 2 by omega)
        dsimp only [brB] at *; omega)
  | modPUnique r₁ r₂ fs =>
      have hrne : r₁ ≠ r₂ := of_decide_eq_true hval
      let fs' := fs.map modMToPKT
      have hd_sub : AC0ModPCircuit.depth.listMaxDepth fs ≤ d := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdp; omega
      have hsz_sub : AC0ModPCircuit.size.listSumSize fs ≤ S0 := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsz; omega
      have hlen_fs : fs'.length ≤ S := by
        have := modP_length_le_sumSize fs; simp only [fs', List.length_map]; omega
      have hsum_fs : PKTFormula.size.sumSize fs' ≤ S := by
        have h := sumSize_modMToPKT_le hS0 d fs hd_sub hsz_sub
        rw [modMToPKTList_eq_map] at h; exact Nat.le_trans h (Nat.mul_le_mul_left _ hsz_sub)
      have hd_fs : PKTFormula.depth.maxDepth fs' + 3 ≤ 3 * d + 6 := by
        have h := maxDepth_modMToPKT_le fs; rw [modMToPKTList_eq_map] at h
        dsimp only [fs']; omega
      have hms1 : (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') ≤ (S + 2) * (4 + 2 * S) :=
        Nat.mul_le_mul (by omega) (by omega)
      let pairB := 14 * (S + 1) * (S + 1) + 3 * S + 24
      let midB := (S + 1) * pairB + 2
      have houter : ∀ g₁ ∈ modMPKTDisjuncts r₁ fs',
          PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g₁, modMPKT r₂ fs'], []⟩ midB := by
        intro g₁ hg₁
        obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨hj₁_lt, hj₁_mod⟩ := List.mem_filter.mp hj₁
        have hj₁_le : j₁ ≤ fs'.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj₁_lt)
        have hinner : ∀ g₂ ∈ modMPKTDisjuncts r₂ fs',
            PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w ⟨[g₂, exFormula j₁ fs'], []⟩ pairB := by
          intro g₂ hg₂
          obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hg₂
          obtain ⟨hj₂_lt, hj₂_mod⟩ := List.mem_filter.mp hj₂
          have hj₂_le : j₂ ≤ fs'.length := Nat.lt_succ_iff.mp (List.mem_range.mp hj₂_lt)
          have hjne : j₂ ≠ j₁ := by
            intro heq; apply hrne; apply Fin.ext
            have h1 := of_decide_eq_true hj₁_mod; have h2 := of_decide_eq_true hj₂_mod
            subst heq; omega
          have hdisj := pkt_ex_disjoint (cnf := cnf) (avail := prev.map modMSeqToPKT)
            (d := 3 * d + 6) (w := w) j₂ j₁ fs' hjne (by omega) (by omega)
          have hmax_le : max j₂ j₁ ≤ S := by omega
          have hmul_p : 14 * (fs'.length + 1) * (max j₂ j₁ + 1) ≤ 14 * (S + 1) * (S + 1) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show fs'.length + 1 ≤ S + 1 by omega))
              (show max j₂ j₁ + 1 ≤ S + 1 by omega)
            exact this
          exact hdisj.steps_le (by dsimp only [pairB]; omega)
        have hor₂ := pkt_orL_of_forall (modMPKTDisjuncts r₂ fs') [exFormula j₁ fs'] [] hinner
          (by have := modMPKTDisjuncts_maxDepth_le r₂ fs'; cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r₂ fs'; cmf_pkt_size)
        have hsw₂ := hor₂.swapL
          (by have := modMPKTDisjuncts_maxDepth_le r₂ fs'; cmf_pkt_depth)
          (by have := modMPKTDisjuncts_sumSize_le r₂ fs'; cmf_pkt_size)
        have hdl₂ := modMPKTDisjuncts_len_le r₂ fs'
        exact hsw₂.steps_le (by
          have := Nat.mul_le_mul_right pairB (show (modMPKTDisjuncts r₂ fs').length ≤ S + 1 by omega)
          dsimp only [midB]; omega)
      have hor₁ := pkt_orL_of_forall (modMPKTDisjuncts r₁ fs') [modMPKT r₂ fs'] [] houter
        (by have := modMPKTDisjuncts_maxDepth_le r₁ fs'
            have := modMPKTDisjuncts_maxDepth_le r₂ fs'; dsimp only [modMPKT]; cmf_pkt_depth)
        (by have := modMPKTDisjuncts_sumSize_le r₁ fs'
            have := modMPKTDisjuncts_sumSize_le r₂ fs'; dsimp only [modMPKT]; cmf_pkt_size)
      have hdl₁ := modMPKTDisjuncts_len_le r₁ fs'
      have hseq_eq : modMSeqToPKT ((AC0ModPFregeStep.modPUnique r₁ r₂ fs).sequent hm) =
          ⟨[modMPKT r₁ fs', modMPKT r₂ fs'], []⟩ := by
        simp [modMSeqToPKT, AC0ModPFregeStep.sequent, modMToPKT, modMToPKTList_eq_map, fs']
      rw [hseq_eq]
      exact hor₁.steps_le (by
        have hmul := Nat.mul_le_mul_right midB (show (modMPKTDisjuncts r₁ fs').length ≤ S + 1 by omega)
        have hmid_le : midB ≤ 20 * (S + 1) * (S + 1) * (S + 2) + 50 := cmf_midB_bound hS1
        have hmul2 := Nat.mul_le_mul (show S + 1 ≤ S + 2 by omega) hmid_le
        omega)
  | modPExhaust fs =>
      let fs' := fs.map modMToPKT
      have hmem0 : AC0ModPCircuit.modPGate ⟨0, hm⟩ fs ∈
          (List.finRange m).map (fun r => AC0ModPCircuit.modPGate r fs) :=
        List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩
      have hd_sub : AC0ModPCircuit.depth.listMaxDepth fs ≤ d := by
        have h2 := AC0ModPCircuit.depth_le_listMaxDepth hmem0
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth] at hdp h2; omega
      have hsz_sub : AC0ModPCircuit.size.listSumSize fs ≤ S0 := by
        have h2 := listSumSize_mem_le hmem0
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size] at hsz h2; omega
      have hlen_fs : fs'.length ≤ S := by
        have := modP_length_le_sumSize fs; simp only [fs', List.length_map]; omega
      have hsum_fs : PKTFormula.size.sumSize fs' ≤ S := by
        have h := sumSize_modMToPKT_le hS0 d fs hd_sub hsz_sub
        rw [modMToPKTList_eq_map] at h; exact Nat.le_trans h (Nat.mul_le_mul_left _ hsz_sub)
      have hd_fs : PKTFormula.depth.maxDepth fs' + 3 ≤ 3 * d + 6 := by
        have h := maxDepth_modMToPKT_le fs; rw [modMToPKTList_eq_map] at h
        dsimp only [fs']; omega
      have hM_le : (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') + 2 ≤ (S + 2) * (6 * S + 16) := by
        have h1 : (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') ≤ (S + 1) * (4 + 2 * S) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (S + 1) * (4 + 2 * S) + 2 ≤ (S + 2) * (6 * S + 16) := by
          have ha : (S + 1) * (4 + 2 * S) ≤ (S + 1) * (6 * S + 16) := Nat.mul_le_mul_left _ (by omega)
          have hb : (S + 2) * (6 * S + 16) = (S + 1) * (6 * S + 16) + (6 * S + 16) := by ring
          omega
        omega
      have hw_cut : (m + 4) * ((fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') + 2) + 16 ≤ w := by
        have h1 := Nat.mul_le_mul (show m + 4 ≤ m + 8 by omega) hM_le
        rw [← Nat.mul_assoc] at h1; dsimp only [w]; omega
      have hw_ex : (fs'.length + 6) * (4 + 2 * PKTFormula.size.sumSize fs') ≤ w := by
        have h1 : (fs'.length + 6) * (4 + 2 * PKTFormula.size.sumSize fs') ≤ (4 * (S + 2)) * (6 * S + 16) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (4 * (S + 2)) * (6 * S + 16) ≤ (m + 8) * (S + 2) * (6 * S + 16) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        dsimp only [w]; omega
      have hex := pkt_ex_exhaust (cnf := cnf) (avail := prev.map modMSeqToPKT)
        (d := 3 * d + 6) (w := w) fs' (by omega) hw_ex
      let allM : List (PKTFormula n) := (List.finRange m).map fun r => modMPKT r fs'
      obtain ⟨hdR, hsR⟩ := cmf_exRange_bounds fs' 0 (fs'.length + 1)
      have hallM_dp : PKTFormula.depth.maxDepth allM ≤ 3 * d + 6 := by
        have haux : ∀ l : List (Fin m),
            PKTFormula.depth.maxDepth (l.map fun r => modMPKT r fs') ≤ 3 * d + 6 := by
          intro l; induction l with
          | nil => exact Nat.zero_le _
          | cons r rs ih => simp only [List.map_cons, PKTFormula.depth.maxDepth]; have := modMPKT_depth_le r fs'; omega
        exact haux _
      let Msz := (fs'.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs') + 2
      have hallM_sz : PKTFormula.size.sumSize allM ≤ m * Msz := by
        have haux : ∀ l : List (Fin m),
            PKTFormula.size.sumSize (l.map fun r => modMPKT r fs') ≤ l.length * Msz := by
          intro l; induction l with
          | nil => simp [PKTFormula.size.sumSize]
          | cons r rs ih =>
              have h1 := modMPKT_size_le r fs'
              simp only [List.map_cons, PKTFormula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
              dsimp only [Msz] at ih ⊢; omega
        have h := haux (List.finRange m); rwa [List.length_finRange] at h
      have hwk : PKTDerives cnf (prev.map modMSeqToPKT) (3 * d + 6) w
          ⟨[], exRange fs' 0 (fs'.length + 1) ++ allM⟩
          (20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) + 10 * fs'.length + 26 + 4 * 0) :=
        (PKTDerives.struct hex (fun _ h => by cases h) (fun x hx => List.mem_append_left _ hx)
          (by cmf_pkt_depth)
          (by have htot : (m + 4) * Msz = m * Msz + 4 * Msz := by ring
              dsimp only [Msz] at htot hallM_sz ⊢; cmf_pkt_size)).steps_le (by omega)
      have hcut := pkt_cut_exRange_to_modMPKT hm cnf (prev.map modMSeqToPKT)
        (3 * d + 6) w fs' hd_fs hw_cut 0 (fs'.length + 1) (by omega) hwk
      have hseq_eq : modMSeqToPKT ((AC0ModPFregeStep.modPExhaust fs).sequent hm) = ⟨[], allM⟩ := by
        dsimp only [modMSeqToPKT, AC0ModPFregeStep.sequent, allM]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro r _
        simp [Function.comp, modMToPKT, modMToPKTList_eq_map, fs']
      rw [hseq_eq]
      exact hcut.steps_le (by
        have hmul3 : (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) ≤ (S + 1) * (S + 1) * (S + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        have h20 := Nat.mul_le_mul_left 20 hmul3
        have he1 : 20 * ((fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2)) =
            20 * (fs'.length + 1) * (fs'.length + 1) * (fs'.length + 2) := by ring
        have he2 : 20 * ((S + 1) * (S + 1) * (S + 2)) = 20 * (S + 1) * (S + 1) * (S + 2) := by ring
        have hlin : 14 * S + 30 ≤ (S + 2) * 50 := by omega
        have h1 : 20 * (S + 1) * (S + 1) * (S + 2) ≤ (S + 2) * (20 * (S + 1) * (S + 1) * (S + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        rw [Nat.mul_add] at hB_S4; omega)
private theorem sim_ac0ModM_trace_in_pkt {m n d S0 : Nat} (hm : 0 < m)
    (cnf : CNF n) (hS0 : 1 ≤ S0) :
    let S := (6 * S0) ^ d * S0
    ∀ (ss : List (AC0ModPFregeStep m n)) (prev : List (AC0ModPSequent m n)),
      ac0ModPStepsValid hm cnf prev ss = true →
      (∀ s ∈ ss, (s.sequent hm).depth ≤ d ∧ (s.sequent hm).size ≤ S0) →
      PKTDerivesL cnf (prev.map modMSeqToPKT) (3 * d + 6)
        ((m + 8) * (S + 2) * (6 * S + 16) + 64)
        (ss.map fun s => modMSeqToPKT (s.sequent hm))
        (ss.length * (80 * (S + 4) ^ 4 + 4 * m + 64))
  | [], _, _, _ => by simpa using PKTDerivesL.nil (cnf := cnf)
  | s :: ss, prev, hval, hds => by
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      have hs := hds s List.mem_cons_self
      have h1 := sim_ac0ModM_step_in_pkt hm cnf prev s hS0 hval.1 hs.1 hs.2
      have h2 := sim_ac0ModM_trace_in_pkt hm cnf hS0 ss (prev ++ [s.sequent hm]) hval.2
        (fun t ht => hds t (List.mem_cons_of_mem _ ht))
      have h2' := h2.mono (avail' := [modMSeqToPKT (s.sequent hm)] ++ prev.map modMSeqToPKT)
        (fun A hA => by
          rw [List.map_append, List.map_singleton] at hA
          rcases List.mem_append.mp hA with hL | hR
          · exact List.mem_append_right _ hL
          · exact List.mem_append_left _ hR)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hc := PKTDerivesL.chain_keep h1 h2'
      simpa only [List.singleton_append, List.map_cons, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm] using hc

/-- **Universal `TC⁰`-Frege `p`-Simulation of `AC⁰[m]`-Frege (`tc0_frege_p_simulates_ac0ModM`):**
for EVERY modulus `m ≥ 1` (prime, prime power, or composite such as `m = 6` or `m = 30`) and
depth `d`, constant-depth threshold Frege `tc0PKFregeSystem (3 * d + 6)` polynomially
`p`-simulates `ac0ModPFregeSystem m d hm`. -/
theorem tc0_frege_p_simulates_ac0ModM (m d : Nat) (hm : 0 < m) :
    PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem m d hm) := by
  let C0 := (50065 + 4 * m) * (66 * (m + 8) + 64) + 1
  refine ⟨C0 * 6 ^ (6 * d), 6 * d + 7, fun {n cnf} (π : AC0ModPFregeRefutation m hm cnf d) => ?_⟩
  let S0 := π.symbolSize + 1
  have hS0 : 1 ≤ S0 := by omega
  let S := (6 * S0) ^ d * S0
  let w := (m + 8) * (S + 2) * (6 * S + 16) + 64
  let B := 80 * (S + 4) ^ 4 + 4 * m + 64
  have hS1 : 1 ≤ S := Nat.mul_pos (Nat.pow_pos (by omega)) hS0
  have hds : ∀ s ∈ π.steps, (s.sequent hm).depth ≤ d ∧ (s.sequent hm).size ≤ S0 := by
    intro s hs; have hmem_run : s.sequent hm ∈ ac0ModPRun hm [] π.steps := by
      rw [ac0ModPRun_nil_eq_map]; exact List.mem_map_of_mem hs
    have hd_s : (s.sequent hm).depth ≤ d :=
      Nat.le_trans (foldl_max_ge_mem AC0ModPSequent.depth _ 0 _ hmem_run) π.depth_le
    have hsz_s : (s.sequent hm).size ≤ π.symbolSize := by
      have h1 := foldl_sum_ge_mem AC0ModPSequent.size _ 0 _ hmem_run
      dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
    exact ⟨hd_s, by omega⟩
  have htr := sim_ac0ModM_trace_in_pkt hm cnf hS0 π.steps [] π.valid hds
  have hnil_mem : (⟨[], []⟩ : PKTSequent n) ∈
      π.steps.map fun s => modMSeqToPKT (s.sequent hm) := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0ModPRun hm [] π.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hlast_mem : (⟨[], []⟩ : AC0ModPSequent m n) ∈ ac0ModPRun hm [] π.steps := by
      have h := π.last_eq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
      have hm' := List.getElem_mem hlt; rwa [h] at hm'
    rw [ac0ModPRun_nil_eq_map] at hlast_mem
    obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp hlast_mem
    refine List.mem_map.mpr ⟨s, hs_mem, ?_⟩
    rw [hs_eq]; rfl
  have href : PKTDerives cnf [] (3 * d + 6) w ⟨[], []⟩ (π.steps.length * B) :=
    htr.subset fun T hT => by rw [List.mem_singleton.mp hT]; exact hnil_mem
  obtain ⟨π', _, hπ'_sz⟩ := href.toRefutation (by dsimp only [w]; omega)
  refine ⟨π', Nat.le_trans hπ'_sz ?_⟩
  have hlen_le : π.steps.length ≤ π.symbolSize := by
    have h1 := length_le_foldl_sum_of_pos AC0ModPSequent.size
      (fun sq => by dsimp only [AC0ModPSequent.size]; omega) (ac0ModPRun hm [] π.steps) 0
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h1
    dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
  let Z := π.symbolSize + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hS0_Z : S0 ≤ Z := by dsimp only [S0, Z]; omega
  have hS_pow : S ≤ 6 ^ d * Z ^ (d + 1) := by
    dsimp only [S]; rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS0_Z (d + 1))
  have hS4_pos : 1 ≤ S ^ 4 := Nat.pow_pos hS1
  have hS2_pos : 1 ≤ S ^ 2 := Nat.pow_pos hS1
  have hS6_pos : 1 ≤ S ^ 6 := Nat.pow_pos hS1
  have hB_le : B + 1 ≤ (50065 + 4 * m) * S ^ 4 := by
    have h1 : (S + 4) ^ 4 ≤ 625 * S ^ 4 := by
      have ha : (S + 4) ^ 4 ≤ (5 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hb : (5 * S) ^ 4 = 625 * S ^ 4 := by ring
      rwa [hb] at ha
    have h1' : 80 * (S + 4) ^ 4 ≤ 50000 * S ^ 4 := by
      have := Nat.mul_le_mul_left 80 h1; omega
    have h3 : 4 * m + 65 ≤ (4 * m + 65) * S ^ 4 := Nat.le_mul_of_pos_right _ hS4_pos
    have hsum : 50000 * S ^ 4 + (4 * m + 65) * S ^ 4 = (50065 + 4 * m) * S ^ 4 := by ring
    dsimp only [B]; omega
  have hk1_le : π.steps.length * B + 1 ≤ (50065 + 4 * m) * S ^ 4 * Z := by
    have h1 : π.steps.length * B + 1 ≤ (B + 1) * Z := by
      have : π.steps.length * B ≤ B * Z := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right Z hB_le)
  have hw_le : w ≤ (66 * (m + 8) + 64) * S ^ 2 := by
    have h1 : (S + 2) * (6 * S + 16) ≤ (3 * S) * (22 * S) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (m + 8) * (S + 2) * (6 * S + 16) ≤ 66 * (m + 8) * S ^ 2 := by
      rw [Nat.mul_assoc]
      have h2' := Nat.mul_le_mul_left (m + 8) h1
      have h2'' : (m + 8) * (3 * S * (22 * S)) = 66 * (m + 8) * S ^ 2 := by ring
      rwa [h2''] at h2'
    have h3 : 64 ≤ 64 * S ^ 2 := Nat.le_mul_of_pos_right 64 hS2_pos
    have hsum : 66 * (m + 8) * S ^ 2 + 64 * S ^ 2 = (66 * (m + 8) + 64) * S ^ 2 := by ring
    dsimp only [w]; omega
  have hprod : (π.steps.length * B + 1) * w + 1 ≤ C0 * (S ^ 6 * Z) := by
    have h1 := Nat.mul_le_mul hk1_le hw_le
    have h2 : (50065 + 4 * m) * S ^ 4 * Z * ((66 * (m + 8) + 64) * S ^ 2) =
        ((50065 + 4 * m) * (66 * (m + 8) + 64)) * (S ^ 6 * Z) := by ring
    rw [h2] at h1
    have h3 : 1 ≤ S ^ 6 * Z := Nat.mul_pos hS6_pos hZ1
    have hsum : C0 * (S ^ 6 * Z) =
        ((50065 + 4 * m) * (66 * (m + 8) + 64)) * (S ^ 6 * Z) + S ^ 6 * Z := by
      dsimp only [C0]; rw [Nat.add_mul, Nat.one_mul]
    rw [hsum]; exact Nat.add_le_add h1 h3
  have hS6Z : S ^ 6 * Z ≤ 6 ^ (6 * d) * Z ^ (6 * d + 7) := by
    have h1 : S ^ 6 ≤ (6 ^ d * Z ^ (d + 1)) ^ 6 := Nat.pow_le_pow_left hS_pow 6
    have h2 : (6 ^ d * Z ^ (d + 1)) ^ 6 * Z = 6 ^ (6 * d) * Z ^ (6 * d + 7) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_succ]
      congr 2 <;> omega
    calc S ^ 6 * Z ≤ (6 ^ d * Z ^ (d + 1)) ^ 6 * Z := Nat.mul_le_mul_right Z h1
      _ = 6 ^ (6 * d) * Z ^ (6 * d + 7) := h2
  calc (π.steps.length * B + 1) * w + 1
      ≤ C0 * (S ^ 6 * Z) := hprod
    _ ≤ C0 * (6 ^ (6 * d) * Z ^ (6 * d + 7)) := Nat.mul_le_mul_left C0 hS6Z
    _ = C0 * 6 ^ (6 * d) * Z ^ (6 * d + 7) := by rw [Nat.mul_assoc]

/-- Specialization: `TC⁰`-Frege `p`-simulates `AC⁰[6]`-Frege at every depth `d`. -/
theorem tc0_frege_p_simulates_ac0Mod6 (d : Nat) :
    PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem 6 d (by decide)) :=
  tc0_frege_p_simulates_ac0ModM 6 d (by decide)

/-- Unrestricted propositional Frege `p`-simulates `AC⁰[m]`-Frege for every modulus `m ≥ 1`. -/
theorem frege_p_simulates_ac0ModM (m d : Nat) (hm : 0 < m) :
    PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm) :=
  psimulates_trans (frege_p_simulates_tc0_frege (3 * d + 6))
    (tc0_frege_p_simulates_ac0ModM m d hm)

/-- **Prime-Modulus Interpolant Barrier vs. Composite `AC⁰[p·q]` Power
(`ac0ModP_interpolant_barrier_against_ac0ModPQ`):**
For distinct primes `p ≠ q`, `AC⁰[p·q]` computes `MOD_q` in constant depth `2` and linear size
while every depth-`d` `AC⁰[p]` interpolant computing `MOD_q` on `n + q` inputs requires
exponential size `p ^ r < 4 * q * S` (and `AC⁰[p·q]-Frege` polynomially `p`-simulates both
`AC⁰[p]-Frege` and `AC⁰[q]-Frege`). -/
theorem ac0ModP_interpolant_barrier_against_ac0ModPQ (p q d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let hq : 0 < q := (Fact.out : q.Prime).pos
    let hpq : 0 < p * q := Nat.mul_pos hp hq
    (∀ n : Nat, ∃ C : AC0ModPCircuit (p * q) n,
      C.depth ≤ 2 ∧ C.size ≤ 3 * p * (n + 1) ∧ ∀ x, C.eval x = modQFin q n x) ∧
    (∀ {n r S : Nat}, 1 ≤ r → 4 * (2 * (r * (p - 1)) ^ d + 1) ^ 2 < n →
      ∀ C : AC0ModPCircuit p (n + q), C.depth ≤ d → C.size ≤ S →
        (∀ z : Fin (n + q) → Bool, C.eval z = modQFin q (n + q) z) →
        p ^ r < 4 * q * S) ∧
    PSimulates (ac0ModPFregeSystem (p * q) (2 * d) hpq) (ac0ModPFregeSystem p d hp) ∧
    PSimulates (ac0ModPFregeSystem (p * q) (2 * d) hpq) (ac0ModPFregeSystem q d hq) := by
  intro hp hq hpq
  refine ⟨?_, ?_, ac0ModM_p_simulates_divisor d hp hpq (Nat.dvd_mul_right p q),
    ac0ModM_p_simulates_divisor d hq hpq (Nat.dvd_mul_left q p)⟩
  · intro n
    obtain ⟨C, hdp, hsz, hev⟩ := ac0ModM_computes_modK hq hpq (Nat.dvd_mul_left q p) n
    refine ⟨C, hdp, ?_, hev⟩
    have hdiv : p * q / q = p := Nat.mul_div_cancel p hq
    rw [hdiv] at hsz
    exact Nat.le_trans hsz (Nat.mul_le_mul_right (n + 1) (by have := (Fact.out : p.Prime).two_le; omega))
  · intro n r S hr hn C hdp hsz hcomp
    exact ac0ModP_interpolant_exp_lower_bound (Fact.out : q.Prime) hne hr hn C hdp hsz hcomp

end PNP.CompositeModularFregeAndV0m

