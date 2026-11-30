/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BitPigeonholeCPLowerBound
import PNP.PKFregeToFregeCompiler
import PNP.PudlakCuttingPlanesLowerBound
import PNP.BussFregePHPPolyProof
import PNP.ABSRWAC0PHPLowerBounds
import PNP.TC0FregeSimulations
import PNP.ExtendedResEquivEF
import PNP.ExtendedFregeTFNPWitnessing
import PNP.TreeCPCommunicationCore

/-!
# Unary vs. Binary Pigeonhole Dichotomy in Cutting Planes & `CP ⊊_p Frege / EF`

This module formalizes the width-`O(log N)` separation between Cutting Planes (`CP`) and
unrestricted `Frege` / Extended Frege (`EF`) via the unary vs. binary Pigeonhole Principle
dichotomy, following Hrubeš–Pudlák (*Proc. 58th IEEE FOCS*, pp. 121–131, 2017, `ECCC TR17-042`):

## Main Results

1. **Unary vs. Binary `PHP` Dichotomy in Cutting Planes (`cp_unary_poly_vs_binary_exp_php_dichotomy`):**
   - For the unary pigeonhole CNF `phpCNF N` (clause width `N + 1`, size `O(N ^ 3)`), Cutting Planes
     admits polynomial `≤ 3 * (N + 1) ^ 3` refutations (`cutting_planes_proves_php_poly_size`).
   - In contrast, for the `O(log N)`-width binary weak bit pigeonhole CNF
     `bphpCNF n n (2 ^ (2 * n) + 1)` (`N = 2 ^ n`, `70 ≤ n`, clause width `≤ 4 * n`, formula
     length `≤ 2 ^ (6 * n + 2)`), every `CPProof` requires size `≥ 2 ^ (2 ^ (n / 7) - 1)`
     (`bphp_cp_exponential_lower_bound_with_cnf_upper`).

2. **Polynomial-Size `Frege` (`pkFregeSystem`) Refutations of Weak `BPHP_n^M` (`bphp_pkFrege_poly_refutation`):**
   - Substitutes the `O(n)`-size conjunction indicators `⋀_k (x_{i,k} = a[k])` into Buss's
     polynomial-size `FregeRefutation (phpCNF (2 ^ (2 * n)))` via `ac0Frege_formula_subst`,
     deriving every substituted totality and injectivity hypothesis from `bphpCNF` in
     polynomial size.

3. **Compilation `pkFregeSystem ≤_p fregeSystem ≤_p efSymbolSystem` & `O(log N)`-Width `CP ⊊_p Frege / EF`:**
   - Compiles any XOR-free `AC0FregeRefutation` (`pkFregeSystem`) into Hilbert-style `FregeProof`
     (`fregeSystem`) with polynomial step and symbol-size overhead (`frege_p_simulates_pkFrege`),
     and via `fregeToEF` into `EFProof` (`efSymbolSystem`) and `erSystem`.
   - Obtains polynomial-size `FregeProof`, `EFProof`, and `ERProof` refutations of
     `bphpCNF n n (2 ^ (2 * n) + 1)` (`bphp_frege_poly_refutation`, `bphp_ef_poly_refutation`,
     `bphp_er_poly_refutation`), yielding unconditional `O(log N)`-width non-split separations.

## References

- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*, in
  Proc. 58th IEEE FOCS, pp. 121–131, 2017 (`ECCC TR17-042`).
- Samuel R. Buss, *Polynomial size proofs of the propositional pigeonhole principle*,
  J. Symbolic Logic 52(4):916–927, 1987.
- William Cook, Chris Coullard, and György Turán, *On the complexity of cutting-plane proofs*,
  Discrete Applied Mathematics 18(1):25–38, 1987.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UnaryVsBinaryPigeonholeDichotomy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BitPigeonholeCPLowerBound
open PNP.BussFregePHP
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator
open PNP.TC0Frege
open PNP.ExtendedResAndPR
open PNP.ExtendedFregeTFNPWitnessing
open PNP.TreeCPCommunicationCore
open PNP.PKFregeToFregeCompiler

/-! ## Section 1: Unary vs. Binary Pigeonhole Dichotomy in Cutting Planes -/

/-- **Unary vs. Binary Pigeonhole Dichotomy in Cutting Planes**
(`propext`, `Quot.sound`, `Classical.choice`):
1. Every unary pigeonhole formula `phpCNF N` (clause width `≤ max N 2`, size `≤ 4 * (N + 2) ^ 3`)
   has an explicit Cutting Planes refutation of size `≤ 3 * (N + 1) ^ 3` (`O(N ^ 3)`).
2. For `70 ≤ n` (`N = 2 ^ n`, `M = 2 ^ (2 * n) + 1`), the `4 * n`-width (`O(log N)`) binary
   weak bit pigeonhole formula `bphpCNF n n M` has `≤ 2 ^ (6 * n + 2)` clauses, yet every
   Cutting Planes refutation requires size at least `2 ^ (2 ^ (n / 7) - 1)`. -/
theorem cp_unary_poly_vs_binary_exp_php_dichotomy :
    (∀ N : Nat,
      (∃ π : CPProof (phpCNF N), π.size ≤ 3 * (N + 1) ^ 3) ∧
      cnfSize (phpCNF N) ≤ 4 * (N + 2) ^ 3 ∧
      ∀ c ∈ phpCNF N, c.length ≤ max N 2) ∧
    (∀ (n : Nat) (_hn : 70 ≤ n) (π : CPProof (bphpCNF n n (2 ^ (2 * n) + 1))),
      2 ^ (2 ^ (n / 7) - 1) ≤ π.size ∧
      (bphpCNF n n (2 ^ (2 * n) + 1)).length ≤ 2 ^ (6 * n + 2) ∧
      ∀ c ∈ bphpCNF n n (2 ^ (2 * n) + 1), c.length ≤ 4 * n) := by
  refine ⟨fun N => ?_, fun n hn π => bphp_cp_exponential_lower_bound_with_cnf_upper hn π⟩
  refine ⟨cutting_planes_proves_php_poly_size N, cnfSize_phpCNF_le N, ?_⟩
  exact phpCNF_max_clause_len N

/-! ## Section 2: Polynomial-Size `Frege` (`pkFregeSystem`) Refutation of Weak `BPHP_n^M` -/

/-- First `n`-bit half extracted from `a : Fin (2 ^ (2 * n))`. -/
def holeHalf0 (n : Nat) (a : Fin (2 ^ (2 * n))) : Fin (2 ^ n) :=
  ⟨a.val / 2 ^ n, by
    have hlt : a.val < 2 ^ n * 2 ^ n := by
      have := a.isLt; rw [← Nat.pow_add, ← two_mul]; exact this
    exact Nat.div_lt_of_lt_mul hlt⟩

/-- Second `n`-bit half extracted from `a : Fin (2 ^ (2 * n))`. -/
def holeHalf1 (n : Nat) (a : Fin (2 ^ (2 * n))) : Fin (2 ^ n) :=
  ⟨a.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

/-- Variable index in `bphpCNF n n M` corresponding to bit `idx : Fin (2 * n)` of pigeon `i`. -/
def bphpBitVar (n M : Nat) (i : Fin M) (idx : Fin (2 * n)) : Fin (M * n + M * n) :=
  if h : idx.val < n then
    PNP.MonotoneUnsatCertificateCore.leftVar (pigeonVar0 n M i ⟨idx.val, h⟩)
  else
    PNP.MonotoneUnsatCertificateCore.rightVar
      (pigeonVar1 n M i ⟨idx.val - n, by omega⟩)

/-- Boolean bit value (`holeHalf0` then `holeHalf1`) at bit `idx : Fin (2 * n)` of hole `a`. -/
def bphpHoleBit (n : Nat) (a₀ a₁ : Fin (2 ^ n)) (idx : Fin (2 * n)) : Bool :=
  if h : idx.val < n then
    bitEncode n a₀ ⟨idx.val, h⟩
  else
    bitEncode n a₁ ⟨idx.val - n, by omega⟩

/-- Literal formula `(v)` if `b = true`, or `(¬ v)` if `b = false`. -/
def ac0BitLit {V : Nat} (v : Fin V) (b : Bool) : AC02Formula V :=
  if b then .var v else .neg (.var v)

private theorem ac0BitLit_hasNoXor {V : Nat} (v : Fin V) (b : Bool) :
    (ac0BitLit v b).hasNoXor = true := by
  cases b <;> rfl

private theorem ac0BitLit_depth {V : Nat} (v : Fin V) (b : Bool) :
    (ac0BitLit v b).depth = 0 := by
  cases b <;> rfl

private theorem ac0BitLit_size_le {V : Nat} (v : Fin V) (b : Bool) :
    (ac0BitLit v b).size ≤ 2 := by
  cases b <;> simp [ac0BitLit, AC02Formula.size, AC02Formula.size.sumSize]

/-- Prefix of `2 * n` bit-indicator formulas for pigeon `i` taking Boolean prefix `pref`. -/
def bphpPrefFormLits (n M : Nat) (i : Fin M) (pref : List Bool) :
    List (AC02Formula (M * n + M * n)) :=
  (List.finRange pref.length).map fun k =>
    if hk : k.val < 2 * n then
      ac0BitLit (bphpBitVar n M i ⟨k.val, hk⟩) (pref.getD k.val false)
    else .const true

/-- Conjunction indicator formula `⋀_k (x_{i,k} = a[k])` for pigeon `i` and hole `a`. -/
def bphpHoleFormula (n M : Nat) (i : Fin M) (a : Fin (2 ^ (2 * n))) :
    AC02Formula (M * n + M * n) :=
  .andList ((List.finRange (2 * n)).map fun idx =>
    ac0BitLit (bphpBitVar n M i idx) (bphpHoleBit n (holeHalf0 n a) (holeHalf1 n a) idx))

/-- Formula substitution mapping each unary pigeonhole variable `phpVar K i a` (`K = 2 ^ (2 * n)`)
to the binary conjunction indicator `bphpHoleFormula n (2 ^ (2 * n) + 1) i a`. -/
def bphpHoleSubst (n : Nat) :
    Fin ((2 ^ (2 * n) + 1) * 2 ^ (2 * n)) →
      AC02Formula ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) :=
  fun v =>
    let K := 2 ^ (2 * n)
    have hKpos : 0 < K := Nat.pow_pos (by omega)
    let i : Fin (K + 1) := ⟨v.val / K, Nat.div_lt_of_lt_mul (Nat.mul_comm (K + 1) K ▸ v.isLt)⟩
    let a : Fin K := ⟨v.val % K, Nat.mod_lt _ hKpos⟩
    bphpHoleFormula n (K + 1) i a

private theorem ac0_allNoXor_map {V : Nat} {α : Type} (xs : List α)
    (f : α → AC02Formula V) (hf : ∀ x ∈ xs, (f x).hasNoXor = true) :
    AC02Formula.hasNoXor.allNoXor (xs.map f) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, AC02Formula.hasNoXor.allNoXor, hf x List.mem_cons_self,
        ih (fun y hy => hf y (List.mem_cons_of_mem x hy)), Bool.and_self]

private theorem list_all_id_hasNoXor {V : Nat} (Δ : List (AC02Formula V))
    (h : ∀ f ∈ Δ, f.hasNoXor = true) :
    AC02Formula.hasNoXor.allNoXor Δ = true := by
  induction Δ with
  | nil => rfl
  | cons f fs ih =>
      simp only [AC02Formula.hasNoXor.allNoXor, h f List.mem_cons_self,
        ih (fun g hg => h g (List.mem_cons_of_mem f hg)), Bool.and_self]

private theorem ac0_maxDepth_map_zero {V : Nat} {α : Type} (xs : List α)
    (f : α → AC02Formula V) (hf : ∀ x ∈ xs, (f x).depth = 0) :
    AC02Formula.depth.maxDepth (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, AC02Formula.depth.maxDepth, hf x List.mem_cons_self,
        ih (fun y hy => hf y (List.mem_cons_of_mem x hy)), Nat.max_self]

private theorem ac0_sumSize_map_le {V : Nat} {α : Type} (xs : List α)
    (f : α → AC02Formula V) (B : Nat) (hf : ∀ x ∈ xs, (f x).size ≤ B) :
    AC02Formula.size.sumSize (xs.map f) ≤ xs.length * B := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      have h1 := hf x List.mem_cons_self
      have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
      omega

private theorem bphpHoleFormula_props (n M : Nat) (i : Fin M) (a : Fin (2 ^ (2 * n))) :
    (bphpHoleFormula n M i a).hasNoXor = true ∧
    (bphpHoleFormula n M i a).depth ≤ 1 ∧
    (bphpHoleFormula n M i a).size ≤ 4 * n + 1 := by
  dsimp only [bphpHoleFormula]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [AC02Formula.hasNoXor]
    exact ac0_allNoXor_map _ _ (fun _ _ => ac0BitLit_hasNoXor _ _)
  · dsimp only [AC02Formula.depth]
    rw [ac0_maxDepth_map_zero _ _ (fun _ _ => ac0BitLit_depth _ _)]
  · dsimp only [AC02Formula.size]
    have hsum := ac0_sumSize_map_le (List.finRange (2 * n))
      (fun idx => ac0BitLit (bphpBitVar n M i idx)
        (bphpHoleBit n (holeHalf0 n a) (holeHalf1 n a) idx)) 2 (fun _ _ => ac0BitLit_size_le _ _)
    rw [List.length_finRange] at hsum
    omega

private theorem bphpHoleSubst_var (n : Nat) (i : Fin (2 ^ (2 * n) + 1)) (a : Fin (2 ^ (2 * n))) :
    bphpHoleSubst n (phpVar (2 ^ (2 * n)) i a) =
      bphpHoleFormula n (2 ^ (2 * n) + 1) i a := by
  dsimp only [bphpHoleSubst, phpVar]
  have hKpos : 0 < 2 ^ (2 * n) := Nat.pow_pos (by omega)
  have hdiv : (i.val * 2 ^ (2 * n) + a.val) / 2 ^ (2 * n) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (i.val * 2 ^ (2 * n) + a.val) % 2 ^ (2 * n) = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hi_eq : (⟨(i.val * 2 ^ (2 * n) + a.val) / 2 ^ (2 * n),
      Nat.div_lt_of_lt_mul
        (Nat.mul_comm (2 ^ (2 * n) + 1) (2 ^ (2 * n)) ▸ (phpVar (2 ^ (2 * n)) i a).isLt)⟩ :
        Fin (2 ^ (2 * n) + 1)) = i :=
    Fin.ext hdiv
  have ha_eq : (⟨(i.val * 2 ^ (2 * n) + a.val) % 2 ^ (2 * n),
      Nat.mod_lt _ hKpos⟩ : Fin (2 ^ (2 * n))) = a :=
    Fin.ext hmod
  simp only [hi_eq, ha_eq]

private theorem substAC02_orList_local {N M : Nat} (σ : Fin N → AC02Formula M)
    (fs : List (AC02Formula N)) :
    substAC02 σ (.orList fs) = .orList (fs.map (substAC02 σ)) := by
  have hmap : ∀ gs : List (AC02Formula N), substAC02.substList σ gs = gs.map (substAC02 σ) := by
    intro gs; induction gs with
    | nil => rfl
    | cons g gs ih => simp only [substAC02.substList, List.map_cons, ih]
  simp only [substAC02, hmap]

private theorem substAC02_neg_local {N M : Nat} (σ : Fin N → AC02Formula M)
    (φ : AC02Formula N) :
    substAC02 σ (.neg φ) = .neg (substAC02 σ φ) := rfl

private theorem substAC02_var_local {N M : Nat} (σ : Fin N → AC02Formula M) (v : Fin N) :
    substAC02 σ (.var v) = σ v := rfl

private theorem ac0_maxDepth_le_iff {V : Nat} :
    ∀ (fs : List (AC02Formula V)) (d : Nat),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [], _ => by simp [AC02Formula.depth.maxDepth]
  | f :: fs, d => by
      simp only [AC02Formula.depth.maxDepth, Nat.max_le, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right (fun _ => ac0_maxDepth_le_iff fs d)

private theorem seq_depth_le_iff {V : Nat} (S : AC0Sequent V) (d : Nat) :
    S.depth ≤ d ↔
      (∀ f ∈ S.lhs, f.depth ≤ d) ∧ (∀ f ∈ S.rhs, f.depth ≤ d) := by
  dsimp only [AC0Sequent.depth]
  rw [Nat.max_le, ac0_maxDepth_le_iff, ac0_maxDepth_le_iff]

private theorem seq_size_le_of_sum {V : Nat} (S : AC0Sequent V) :
    S.size = AC02Formula.size.sumSize S.lhs + AC02Formula.size.sumSize S.rhs + 1 := rfl

private theorem ac0_sumSize_le_mul {V : Nat} :
    ∀ (fs : List (AC02Formula V)) (B : Nat),
      (∀ f ∈ fs, f.size ≤ B) → AC02Formula.size.sumSize fs ≤ fs.length * B
  | [], _, _ => by simp [AC02Formula.size.sumSize]
  | f :: fs, B, hB => by
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB f List.mem_cons_self
      have h2 := ac0_sumSize_le_mul fs B (fun g hg => hB g (List.mem_cons_of_mem f hg))
      omega

private theorem ac0_sumSize_cons {V : Nat} (f : AC02Formula V) (fs : List (AC02Formula V)) :
    AC02Formula.size.sumSize (f :: fs) = f.size + AC02Formula.size.sumSize fs := rfl

private theorem ac0_sumSize_append {V : Nat} (l₁ l₂ : List (AC02Formula V)) :
    AC02Formula.size.sumSize (l₁ ++ l₂) =
      AC02Formula.size.sumSize l₁ + AC02Formula.size.sumSize l₂ := by
  induction l₁ with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      simp only [List.cons_append, ac0_sumSize_cons, ih]
      omega

private def bitsToHole (n : Nat) (pref : List Bool) : Fin (2 ^ (2 * n)) :=
  let f₀ : Fin n → Bool := fun k => pref.getD k.val false
  let f₁ : Fin n → Bool := fun k => pref.getD (n + k.val) false
  let a₀ := bitDecode n f₀
  let a₁ := bitDecode n f₁
  ⟨a₀.val * 2 ^ n + a₁.val, by
    have h₀ : a₀.val + 1 ≤ 2 ^ n := a₀.isLt
    have h₁ := a₁.isLt
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← Nat.pow_add, two_mul]
    have hmul : (a₀.val + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h₀
    rw [hpow, Nat.add_mul, Nat.one_mul] at *
    omega⟩

private theorem holeHalf0_bitsToHole (n : Nat) (pref : List Bool) :
    holeHalf0 n (bitsToHole n pref) = bitDecode n (fun k => pref.getD k.val false) := by
  ext
  dsimp only [holeHalf0, bitsToHole]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  rw [Nat.mul_comm _ (2 ^ n), Nat.mul_add_div hpos, Nat.div_eq_of_lt (bitDecode _ _).isLt,
    Nat.add_zero]

private theorem holeHalf1_bitsToHole (n : Nat) (pref : List Bool) :
    holeHalf1 n (bitsToHole n pref) = bitDecode n (fun k => pref.getD (n + k.val) false) := by
  ext
  dsimp only [holeHalf1, bitsToHole]
  rw [Nat.mul_comm _ (2 ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt (bitDecode _ _).isLt]

private theorem bphpPrefFormLits_eq_hole (n M : Nat) (i : Fin M) (pref : List Bool)
    (hlen : pref.length = 2 * n) :
    bphpPrefFormLits n M i pref =
      ((List.finRange (2 * n)).map fun idx =>
        ac0BitLit (bphpBitVar n M i idx)
          (bphpHoleBit n (holeHalf0 n (bitsToHole n pref))
            (holeHalf1 n (bitsToHole n pref)) idx)) := by
  dsimp only [bphpPrefFormLits]
  rw [hlen]
  refine List.map_congr_left fun idx _ => ?_
  simp only [idx.isLt, ↓reduceDIte]
  congr 1
  dsimp only [bphpHoleBit]
  rw [holeHalf0_bitsToHole, holeHalf1_bitsToHole]
  split_ifs with hlt
  · dsimp only [bitEncode]; rw [bitDecode_testBit n _ ⟨idx.val, hlt⟩]
  · dsimp only [bitEncode]
    have heq : n + (idx.val - n) = idx.val := by omega
    have hbit := bitDecode_testBit n (fun k => pref.getD (n + k.val) false) ⟨idx.val - n, by omega⟩
    dsimp only at hbit
    rw [hbit, heq]

private theorem bphpPrefFormLits_snoc (n M : Nat) (i : Fin M) (pref : List Bool)
    (b : Bool) (hlt : pref.length < 2 * n) :
    bphpPrefFormLits n M i (pref ++ [b]) =
      bphpPrefFormLits n M i pref ++
        [ac0BitLit (bphpBitVar n M i ⟨pref.length, hlt⟩) b] := by
  dsimp only [bphpPrefFormLits]
  rw [List.length_append, List.length_singleton, List.finRange_succ_last, List.map_append,
    List.map_singleton, List.map_map]
  congr 1
  · refine List.map_congr_left fun k _ => ?_
    have hk1 : k.val < 2 * n := Nat.lt_trans k.isLt hlt
    simp only [Function.comp_apply, Fin.val_castSucc, hk1, ↓reduceDIte]
    congr 1
    simp only [List.getD, List.getElem?_append_left k.isLt]
  · simp only [List.singleton_inj, Fin.val_last, hlt, ↓reduceDIte]
    congr 1
    simp only [List.getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]

private theorem bphpPrefFormLits_props (n M : Nat) (i : Fin M) (pref : List Bool) :
    (∀ f ∈ bphpPrefFormLits n M i pref, f.hasNoXor = true) ∧
    (∀ f ∈ bphpPrefFormLits n M i pref, f.depth = 0) ∧
    (∀ f ∈ bphpPrefFormLits n M i pref, f.size ≤ 2) := by
  dsimp only [bphpPrefFormLits]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    split_ifs; exact ac0BitLit_hasNoXor _ _; rfl
  · intro f hf; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    split_ifs; exact ac0BitLit_depth _ _; rfl
  · intro f hf; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    split_ifs; exact ac0BitLit_size_le _ _; simp [AC02Formula.size]

private theorem listSubsetBool_true_of_sub {V : Nat} (xs ys : List (AC02Formula V))
    (h : ∀ f ∈ xs, f ∈ ys) :
    @listSubsetBool (AC02Formula V) instDecEqAC02FormulaCF xs ys = true :=
  (listSubsetBool_ac0_eq_true_iff xs ys).mpr h

private def ac0BuilderStep {V : Nat} {cnf : CNF V} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (st : AC0FregeStep V)
    (hv : st.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : st.sequent.depth ≤ d)
    (hs : st.sequent.size ≤ maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      p.1.steps = b.steps ++ [st] ∧
      p.1.steps.length = b.steps.length + 1 ∧
      p.2 = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some st.sequent } := by
  have r := b.push st hv hd hs
  refine ⟨r.val, r.property.1, ?_, r.property.2.1, r.property.2.2⟩
  rw [r.property.1, List.length_append, List.length_singleton]

private theorem ac0Struct_isValid {V : Nat} (cnf : CNF V) (prev : List (AC0Sequent V))
    (i : Nat) (S : AC0Sequent V) (Γ' Δ' : List (AC02Formula V))
    (hi : ac0FregeGet prev i = some S)
    (hL : ∀ f ∈ S.lhs, f ∈ Γ') (hR : ∀ f ∈ S.rhs, f ∈ Δ')
    (hxL : ∀ f ∈ Γ', f.hasNoXor = true) (hxR : ∀ f ∈ Δ', f.hasNoXor = true) :
    (AC0FregeStep.struct i Γ' Δ').isValid cnf prev = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi ⊢
  rw [hi]
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨listSubsetBool_true_of_sub _ _ hL, listSubsetBool_true_of_sub _ _ hR⟩, hxL⟩, hxR⟩

private theorem ac0Cut_isValid {V : Nat} (cnf : CNF V) (prev : List (AC0Sequent V))
    (i j : Nat) (φ : AC02Formula V) (Γ Δ : List (AC02Formula V))
    (hi : ac0FregeGet prev i = some ⟨Γ, φ :: Δ⟩)
    (hj : ac0FregeGet prev j = some ⟨φ :: Γ, Δ⟩) :
    (AC0FregeStep.cut i j φ Γ Δ).isValid cnf prev = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi hj ⊢
  rw [hi, hj]
  simp

private def ac0DeriveConj {V : Nat} (cnf : CNF V) (d maxSz : Nat)
    (fs Γ Δ : List (AC02Formula V)) (hmem : AC02Formula.andList fs ∈ Δ)
    (hnxF : ∀ f ∈ fs, f.hasNoXor = true)
    (hnxΓ : ∀ f ∈ Γ, f.hasNoXor = true) (hnxΔ : ∀ f ∈ Δ, f.hasNoXor = true)
    (hd_and : (⟨Γ, Δ⟩ : AC0Sequent V).depth ≤ d)
    (hs_and : (⟨Γ, Δ⟩ : AC0Sequent V).size ≤ maxSz)
    (hd_ax : ∀ f ∈ fs, (⟨[f], [f]⟩ : AC0Sequent V).depth ≤ d)
    (hs_ax : ∀ f ∈ fs, (⟨[f], [f]⟩ : AC0Sequent V).size ≤ maxSz)
    (hd_lift : ∀ f ∈ fs, (⟨Γ, [f]⟩ : AC0Sequent V).depth ≤ d)
    (hs_lift : ∀ f ∈ fs, (⟨Γ, [f]⟩ : AC0Sequent V).size ≤ maxSz)
    (hsub : ∀ f ∈ fs, f ∈ Γ)
    (hd_and1 : (⟨Γ, [AC02Formula.andList fs]⟩ : AC0Sequent V).depth ≤ d)
    (hs_and1 : (⟨Γ, [AC02Formula.andList fs]⟩ : AC0Sequent V).size ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      (∃ ext, p.1.steps = b.steps ++ ext) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ, Δ⟩ ∧
      p.1.steps.length ≤ b.steps.length + 2 * fs.length + 2 } := by
  have hloop : ∀ (gs : List (AC02Formula V)),
      (∀ g ∈ gs, g ∈ fs) →
      ∀ (b0 : AC0FregeBuilder cnf d maxSz),
      { p : AC0FregeBuilder cnf d maxSz × List Nat //
        (∃ ext, p.1.steps = b0.steps ++ ext) ∧
        p.2.length = gs.length ∧
        (∀ q ∈ p.2.zip gs, ac0FregeGet (ac0FregeRun [] p.1.steps) q.1 = some ⟨Γ, [q.2]⟩) ∧
        p.1.steps.length ≤ b0.steps.length + 2 * gs.length } := by
    intro gs
    induction gs with
    | nil =>
        intro _ b0
        exact ⟨(b0, []), ⟨[], by simp⟩, rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
    | cons g rest ih =>
        intro hgs b0
        have hg_fs : g ∈ fs := hgs g List.mem_cons_self
        obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, h1⟩ :=
          ac0BuilderStep b0 (.ax g) (by simp [AC0FregeStep.isValid, hnxF g hg_fs])
            (hd_ax g hg_fs) (hs_ax g hg_fs)
        dsimp only [AC0FregeStep.sequent] at h1
        obtain ⟨⟨b2, idx2⟩, hb2_eq, hb2_len, _, h2⟩ :=
          ac0BuilderStep b1 (.struct idx1 Γ [g]) (by
            dsimp only [AC0FregeStep.isValid, ac0FregeGet] at h1 ⊢
            rw [h1]
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨listSubsetBool_true_of_sub _ _ (fun x hx => by
              rw [List.mem_singleton] at hx; rw [hx]; exact hsub g hg_fs),
              listSubsetBool_true_of_sub _ _ (fun _ hx => hx)⟩,
              List.all_eq_true.mpr hnxΓ⟩,
              List.all_eq_true.mpr (fun x hx => by
                rw [List.mem_singleton] at hx; rw [hx]; exact hnxF g hg_fs)⟩)
            (hd_lift g hg_fs) (hs_lift g hg_fs)
        dsimp only [AC0FregeStep.sequent] at h2
        obtain ⟨⟨b3, idxs⟩, hext2, hlen2, hzip2, hsteps2⟩ :=
          ih (fun x hx => hgs x (List.mem_cons_of_mem g hx)) b2
        refine ⟨(b3, idx2 :: idxs), ?_, by simp [hlen2], ?_, ?_⟩
        · obtain ⟨ext2, hext2'⟩ := hext2
          exact ⟨[AC0FregeStep.ax g, .struct idx1 Γ [g]] ++ ext2, by
            rw [hext2', hb2_eq, hb1_eq]; simp [List.append_assoc]⟩
        · intro q hq
          obtain ⟨ext2, hext2'⟩ := hext2
          have h2_kept : ac0FregeGet (ac0FregeRun [] b3.steps) idx2 = some ⟨Γ, [g]⟩ := by
            rw [hext2']; exact ac0FregeRun_mono_get _ _ _ _ h2
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqrest
          · exact h2_kept
          · exact hzip2 q hqrest
        · dsimp only at hb1_len hb2_len hsteps2 ⊢
          simp only [List.length_cons]
          omega
  obtain ⟨⟨b1, idxs⟩, hext1, hlen1, hzip1, hsteps1⟩ := hloop fs (fun _ h => h) b
  dsimp only at hlen1 hsteps1
  obtain ⟨⟨b2, idxAnd⟩, hb2_eq, hb2_len, _, hAnd⟩ :=
    ac0BuilderStep b1 (.andR idxs fs Γ []) (by
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_nil, Bool.and_true, and_true,
        List.all_eq_true]
      refine ⟨⟨hlen1, hnxΓ⟩, fun q hq => ?_⟩
      have hq' := hzip1 q hq
      dsimp only [ac0FregeGet] at hq'
      rw [hq']) hd_and1 hs_and1
  dsimp only [AC0FregeStep.sequent] at hAnd
  obtain ⟨pFin, hpFin_eq, hpFin_len, _, hpFin_get⟩ :=
    ac0BuilderStep b2 (.struct idxAnd Γ Δ) (by
      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hAnd ⊢
      rw [hAnd]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨listSubsetBool_true_of_sub _ _ (fun _ hx => hx),
        listSubsetBool_true_of_sub _ _ (fun x hx => by
          rw [List.mem_singleton] at hx; subst hx; exact hmem)⟩,
        List.all_eq_true.mpr hnxΓ⟩, List.all_eq_true.mpr hnxΔ⟩) hd_and hs_and
  dsimp only [AC0FregeStep.sequent] at hpFin_get
  refine ⟨pFin, ?_, hpFin_get, ?_⟩
  · obtain ⟨ext1, hext1'⟩ := hext1
    exact ⟨ext1 ++ [.andR idxs fs Γ [], .struct idxAnd Γ Δ], by
      rw [hpFin_eq, hb2_eq, hext1']; simp [List.append_assoc]⟩
  · dsimp only at hsteps1 hb2_len hpFin_len ⊢
    omega

private def bphpDeriveBranching (n M d : Nat) (hd2 : 2 ≤ d) (i : Fin M)
    (Δ : List (AC02Formula (M * n + M * n)))
    (hΔ_mem : ∀ a : Fin (2 ^ (2 * n)), bphpHoleFormula n M i a ∈ Δ)
    (hΔ_nx : ∀ f ∈ Δ, f.hasNoXor = true)
    (hΔ_dep : ∀ f ∈ Δ, f.depth ≤ 1)
    (maxSz : Nat)
    (hmax : AC02Formula.size.sumSize Δ + 12 * n + 16 ≤ maxSz) :
    ∀ (m : Nat) (pref : List Bool),
      pref.length + m = 2 * n →
      ∀ (b : AC0FregeBuilder (bphpCNF n n M) d maxSz),
      { p : AC0FregeBuilder (bphpCNF n n M) d maxSz × Nat //
        (∃ ext, p.1.steps = b.steps ++ ext) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
          some ⟨bphpPrefFormLits n M i pref, Δ⟩ ∧
        p.1.steps.length + 7 ≤ b.steps.length + 2 ^ m * (4 * n + 9) } := by
  intro m
  induction m with
  | zero =>
      intro pref hlen b
      have hlen2 : pref.length = 2 * n := by omega
      let a := bitsToHole n pref
      let fs := (List.finRange (2 * n)).map fun idx =>
        ac0BitLit (bphpBitVar n M i idx)
          (bphpHoleBit n (holeHalf0 n a) (holeHalf1 n a) idx)
      have hpref_eq : bphpPrefFormLits n M i pref = fs := bphpPrefFormLits_eq_hole n M i pref hlen2
      have hmem : AC02Formula.andList fs ∈ Δ := hΔ_mem a
      have hprops := bphpPrefFormLits_props n M i pref
      rw [hpref_eq] at hprops ⊢
      have hfs_len : fs.length = 2 * n := by simp [fs]
      have hfs_sum : AC02Formula.size.sumSize fs ≤ 4 * n := by
        have h := ac0_sumSize_le_mul fs 2 hprops.2.2
        rw [hfs_len] at h; omega
      have hfs_and_sz : (AC02Formula.andList fs).size ≤ 4 * n + 1 := by
        dsimp only [AC02Formula.size]; omega
      obtain ⟨⟨b_hr, idx_hr⟩, hext_hr, hget_hr, hlen_hr⟩ := ac0DeriveConj (bphpCNF n n M) d maxSz
        fs fs Δ hmem hprops.1 hprops.1 hΔ_nx
        (by rw [seq_depth_le_iff]; exact ⟨fun f hf => by rw [hprops.2.1 f hf]; omega,
          fun f hf => Nat.le_trans (hΔ_dep f hf) (by omega)⟩)
        (by rw [seq_size_le_of_sum]; dsimp only; omega)
        (fun f hf => by rw [seq_depth_le_iff]; exact ⟨fun g hg => by
          rw [List.mem_singleton] at hg; rw [hg, hprops.2.1 f hf]; omega,
          fun g hg => by rw [List.mem_singleton] at hg; rw [hg, hprops.2.1 f hf]; omega⟩)
        (fun f hf => by
          rw [seq_size_le_of_sum]
          dsimp only
          have h1 := hprops.2.2 f hf
          simp only [AC02Formula.size.sumSize]
          omega)
        (fun f hf => by rw [seq_depth_le_iff]; exact ⟨fun g hg => by rw [hprops.2.1 g hg]; omega,
          fun g hg => by rw [List.mem_singleton] at hg; rw [hg, hprops.2.1 f hf]; omega⟩)
        (fun f hf => by
          rw [seq_size_le_of_sum]
          dsimp only
          have h1 := hprops.2.2 f hf
          simp only [AC02Formula.size.sumSize]
          omega)
        (fun _ hf => hf)
        (by rw [seq_depth_le_iff]
            refine ⟨fun f hf => by rw [hprops.2.1 f hf]; omega, fun g hg => by
              rw [List.mem_singleton] at hg; subst hg
              exact Nat.le_trans (bphpHoleFormula_props n M i a).2.1 (by omega)⟩)
        (by rw [seq_size_le_of_sum]; dsimp only; simp only [AC02Formula.size.sumSize]; omega)
        b
      refine ⟨(b_hr, idx_hr), hext_hr, hget_hr, ?_⟩
      dsimp only at hlen_hr
      rw [hfs_len] at hlen_hr
      simp only [pow_zero, one_mul]
      omega
  | succ m' ih =>
      intro pref hlen b0
      have hlt : pref.length < 2 * n := by omega
      let v := bphpBitVar n M i ⟨pref.length, hlt⟩
      obtain ⟨⟨b1, idxT⟩, hextT, hT_raw, hlenT⟩ := ih (pref ++ [true]) (by simp; omega) b0
      have hT : ac0FregeGet (ac0FregeRun [] b1.steps) idxT =
          some ⟨bphpPrefFormLits n M i pref ++ [.var v], Δ⟩ := by
        rw [bphpPrefFormLits_snoc n M i pref true hlt] at hT_raw
        exact hT_raw
      obtain ⟨⟨b2, idxF⟩, hextF, hF_raw, hlenF⟩ := ih (pref ++ [false]) (by simp; omega) b1
      have hF : ac0FregeGet (ac0FregeRun [] b2.steps) idxF =
          some ⟨bphpPrefFormLits n M i pref ++ [.neg (.var v)], Δ⟩ := by
        rw [bphpPrefFormLits_snoc n M i pref false hlt] at hF_raw
        exact hF_raw
      have hT_kept : ac0FregeGet (ac0FregeRun [] b2.steps) idxT =
          some ⟨bphpPrefFormLits n M i pref ++ [.var v], Δ⟩ := by
        obtain ⟨extF, hextF'⟩ := hextF
        rw [hextF']
        exact ac0FregeRun_mono_get _ _ _ _ hT
      have hpr := bphpPrefFormLits_props n M i pref
      have hpref_len : (bphpPrefFormLits n M i pref).length ≤ 2 * n := by
        dsimp only [bphpPrefFormLits]; rw [List.length_map, List.length_finRange]; omega
      have hpref_sum : AC02Formula.size.sumSize (bphpPrefFormLits n M i pref) ≤ 4 * n := by
        have h := ac0_sumSize_le_mul (bphpPrefFormLits n M i pref) 2 hpr.2.2
        omega
      let prefL := bphpPrefFormLits n M i pref
      have hprefL_sum : AC02Formula.size.sumSize prefL ≤ 4 * n := hpref_sum
      obtain ⟨⟨b3, idx3⟩, hb3_eq, hb3_len, _, h3⟩ :=
        ac0BuilderStep b2 (.ax (.var v)) rfl
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor <;>
              (intro f hf; rw [List.mem_singleton] at hf; subst hf; simp [AC02Formula.depth]))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp [AC02Formula.size.sumSize, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h3
      obtain ⟨⟨b4, idx4⟩, hb4_eq, hb4_len, _, h4⟩ :=
        ac0BuilderStep b3 (.negR idx3 (.var v) [] [.var v]) (by
          dsimp only [AC0FregeStep.isValid, ac0FregeGet] at h3 ⊢; rw [h3]; simp)
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
              refine ⟨(fun _ h => by cases h), fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hf1
                · simp [AC02Formula.depth]
                · rw [List.mem_singleton] at hf1; subst hf1; simp [AC02Formula.depth]⟩)
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp [AC02Formula.size.sumSize, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h4
      obtain ⟨⟨b5, idx5⟩, hb5_eq, hb5_len, _, h5⟩ :=
        ac0BuilderStep b4 (.struct idx4 prefL (.var v :: .neg (.var v) :: Δ))
          (ac0Struct_isValid _ _ idx4 ⟨[], [.neg (.var v), .var v]⟩ _ _ h4
            (fun _ h => by cases h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton] at hx'; subst hx'; exact List.mem_cons_self)
            hpr.1
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · rfl
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · rfl
                · exact hΔ_nx x hx2))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
              · intro f hf; rw [hpr.2.1 f hf]; omega
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hx1
                · simp [AC02Formula.depth]
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · simp [AC02Formula.depth]
                  · exact Nat.le_trans (hΔ_dep f hx2) (by omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp only [ac0_sumSize_cons, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h5
      have hT_b5 : ac0FregeGet (ac0FregeRun [] b5.steps) idxT =
          some ⟨prefL ++ [.var v], Δ⟩ := by
        rw [hb5_eq, hb4_eq, hb3_eq]
        have := ac0FregeRun_mono_get _ [.ax (.var v), .negR idx3 (.var v) [] [.var v],
          .struct idx4 prefL (.var v :: .neg (.var v) :: Δ)] idxT _ hT_kept
        simpa [List.append_assoc] using this
      obtain ⟨⟨b6, idx6⟩, hb6_eq, hb6_len, _, h6⟩ :=
        ac0BuilderStep b5 (.struct idxT (.var v :: prefL) (.neg (.var v) :: Δ))
          (ac0Struct_isValid _ _ idxT ⟨prefL ++ [.var v], Δ⟩ _ _ hT_b5
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_cons_of_mem _ h1
              · rw [List.mem_singleton] at h2; subst h2; exact List.mem_cons_self)
            (fun x hx => List.mem_cons_of_mem _ hx)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; rfl; exact hpr.1 x hx')
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; rfl; exact hΔ_nx x hx'))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
              · intro f hf; rcases List.mem_cons.mp hf with rfl | hf'; simp [AC02Formula.depth]
                rw [hpr.2.1 f hf']; omega
              · intro f hf; rcases List.mem_cons.mp hf with rfl | hf'; simp [AC02Formula.depth]
                exact Nat.le_trans (hΔ_dep f hf') (by omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp only [ac0_sumSize_cons, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h6
      have h5_b6 : ac0FregeGet (ac0FregeRun [] b6.steps) idx5 =
          some ⟨prefL, .var v :: .neg (.var v) :: Δ⟩ := by
        rw [hb6_eq]; exact ac0FregeRun_mono_get _ _ _ _ h5
      obtain ⟨⟨b7, idx7⟩, hb7_eq, hb7_len, _, h7⟩ :=
        ac0BuilderStep b6 (.cut idx5 idx6 (.var v) prefL (.neg (.var v) :: Δ))
          (ac0Cut_isValid _ _ idx5 idx6 (.var v) prefL (.neg (.var v) :: Δ) h5_b6 h6)
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
              · intro f hf; rw [hpr.2.1 f hf]; omega
              · intro f hf; rcases List.mem_cons.mp hf with rfl | hf'; simp [AC02Formula.depth]
                exact Nat.le_trans (hΔ_dep f hf') (by omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp only [ac0_sumSize_cons, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h7
      have hF_b7 : ac0FregeGet (ac0FregeRun [] b7.steps) idxF =
          some ⟨prefL ++ [.neg (.var v)], Δ⟩ := by
        rw [hb7_eq, hb6_eq, hb5_eq, hb4_eq, hb3_eq]
        have := ac0FregeRun_mono_get _ [
          .ax (.var v),
          .negR idx3 (.var v) [] [.var v],
          .struct idx4 prefL (.var v :: .neg (.var v) :: Δ),
          .struct idxT (.var v :: prefL) (.neg (.var v) :: Δ),
          .cut idx5 idx6 (.var v) prefL (.neg (.var v) :: Δ)] idxF _ hF
        simpa [List.append_assoc] using this
      obtain ⟨⟨b8, idx8⟩, hb8_eq, hb8_len, _, h8⟩ :=
        ac0BuilderStep b7 (.struct idxF (.neg (.var v) :: prefL) Δ)
          (ac0Struct_isValid _ _ idxF ⟨prefL ++ [.neg (.var v)], Δ⟩ _ _ hF_b7
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact List.mem_cons_of_mem _ h1
              · rw [List.mem_singleton] at h2; subst h2; exact List.mem_cons_self)
            (fun _ hx => hx)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; rfl; exact hpr.1 x hx')
            hΔ_nx)
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
              · intro f hf; rcases List.mem_cons.mp hf with rfl | hf'; simp [AC02Formula.depth]
                rw [hpr.2.1 f hf']; omega
              · intro f hf; exact Nat.le_trans (hΔ_dep f hf) (by omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
              simp only [ac0_sumSize_cons, AC02Formula.size]; omega)
      dsimp only [AC0FregeStep.sequent] at h8
      have h7_b8 : ac0FregeGet (ac0FregeRun [] b8.steps) idx7 =
          some ⟨prefL, .neg (.var v) :: Δ⟩ := by
        rw [hb8_eq]; exact ac0FregeRun_mono_get _ _ _ _ h7
      obtain ⟨⟨b9, idx9⟩, hb9_eq, hb9_len, _, h9⟩ :=
        ac0BuilderStep b8 (.cut idx7 idx8 (.neg (.var v)) prefL Δ)
          (ac0Cut_isValid _ _ idx7 idx8 (.neg (.var v)) prefL Δ h7_b8 h8)
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
              · intro f hf; rw [hpr.2.1 f hf]; omega
              · intro f hf; exact Nat.le_trans (hΔ_dep f hf) (by omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only; omega)
      dsimp only [AC0FregeStep.sequent] at h9
      refine ⟨(b9, idx9), ?_, h9, ?_⟩
      · obtain ⟨extT, hextT'⟩ := hextT
        obtain ⟨extF, hextF'⟩ := hextF
        exact ⟨extT ++ extF ++ [
          .ax (.var v),
          .negR idx3 (.var v) [] [.var v],
          .struct idx4 prefL (.var v :: .neg (.var v) :: Δ),
          .struct idxT (.var v :: prefL) (.neg (.var v) :: Δ),
          .cut idx5 idx6 (.var v) prefL (.neg (.var v) :: Δ),
          .struct idxF (.neg (.var v) :: prefL) Δ,
          .cut idx7 idx8 (.neg (.var v)) prefL Δ], by
            rw [hb9_eq, hb8_eq, hb7_eq, hb6_eq, hb5_eq, hb4_eq, hb3_eq, hextF', hextT']
            simp [List.append_assoc]⟩
      · dsimp only at hlenT hlenF hb3_len hb4_len hb5_len hb6_len hb7_len hb8_len hb9_len ⊢
        rw [pow_succ', two_mul, Nat.add_mul]
        omega

private def bphpOrCollapse {V : Nat} {cnf : CNF V} (d maxSz : Nat)
    (Δ : List (AC02Formula V)) (hne : Δ ≠ [])
    (hnx : ∀ f ∈ Δ, f.hasNoXor = true)
    (hdep : ∀ f ∈ Δ, f.depth ≤ d)
    (hor_dep : (AC02Formula.orList Δ).depth ≤ d)
    (hsz : AC02Formula.size.sumSize Δ * 3 + 10 ≤ maxSz) :
    ∀ (k : Nat) (_hk : k ≤ Δ.length) (b : AC0FregeBuilder cnf d maxSz) (idx : Nat),
      ac0FregeGet (ac0FregeRun [] b.steps) idx =
        some ⟨[], (if k = 0 then [] else [.orList Δ]) ++ Δ.drop k⟩ →
      { p : AC0FregeBuilder cnf d maxSz × Nat //
        (∃ ext, p.1.steps = b.steps ++ ext) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList Δ]⟩ ∧
        p.1.steps.length ≤ b.steps.length + 3 * (Δ.length - k) } := by
  have hind : ∀ rem : Nat, ∀ k ≤ Δ.length, Δ.length - k = rem →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (idx : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) idx =
          some ⟨[], (if k = 0 then [] else [.orList Δ]) ++ Δ.drop k⟩ →
        { p : AC0FregeBuilder cnf d maxSz × Nat //
          (∃ ext, p.1.steps = b.steps ++ ext) ∧
          ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList Δ]⟩ ∧
          p.1.steps.length ≤ b.steps.length + 3 * (Δ.length - k) } := by
    intro rem
    induction rem with
    | zero =>
        intro k hk hrem b idx hget
        have hkeq : k = Δ.length := by omega
        subst hkeq
        have hne0 : Δ.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
        simp only [hne0, ↓reduceIte, List.drop_length, List.append_nil] at hget
        exact ⟨(b, idx), ⟨[], by simp⟩, hget, Nat.le_add_right _ _⟩
    | succ rem ih =>
        intro k hk hrem b idx hget
        have hk_lt : k < Δ.length := by omega
        have hdrop : Δ.drop k = Δ[k] :: Δ.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
        have hor_sz : (AC02Formula.orList Δ).size ≤ AC02Formula.size.sumSize Δ + 1 := by
          dsimp only [AC02Formula.size]; omega
        have hor_nx : (AC02Formula.orList Δ).hasNoXor = true := by
          dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor Δ hnx
        have hdrop_sum : ∀ m : Nat,
            AC02Formula.size.sumSize (Δ.drop m) ≤ AC02Formula.size.sumSize Δ := by
          intro m
          have htake : Δ.take m ++ Δ.drop m = Δ := List.take_append_drop m Δ
          have hsum := ac0_sumSize_append (Δ.take m) (Δ.drop m)
          rw [htake] at hsum; omega
        have hdrop_dep : ∀ m : Nat, ∀ f ∈ Δ.drop m, f.depth ≤ d := fun m f hf =>
          hdep f (List.mem_of_mem_drop hf)
        have hdrop_nx : ∀ m : Nat, ∀ f ∈ Δ.drop m, f.hasNoXor = true := fun m f hf =>
          hnx f (List.mem_of_mem_drop hf)
        have hgetD : Δ.getD k (.const false) = Δ[k] := by
          simp [List.getD, List.getElem?_eq_getElem hk_lt]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, List.nil_append, hdrop] at hget
          obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, hp1⟩ :=
            ac0BuilderStep b (.orR idx 0 Δ [] (Δ.drop 1)) (by
              dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget ⊢
              rw [hgetD, hget]
              simp [hk_lt, List.all_eq_true.mpr hnx])
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hf'; exact hor_dep
                  exact hdrop_dep 1 f hf')
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
                  have := hdrop_sum 1; omega)
          dsimp only [AC0FregeStep.sequent] at hp1
          have hp1' : ac0FregeGet (ac0FregeRun [] b1.steps) idx1 =
              some ⟨[], (if 1 = 0 then [] else [.orList Δ]) ++ Δ.drop 1⟩ := hp1
          obtain ⟨r_rest, hext, hr_get, hr_len⟩ :=
            ih 1 hk_lt (by omega) b1 idx1 hp1'
          refine ⟨r_rest, ?_, hr_get, ?_⟩
          · obtain ⟨ext, hext'⟩ := hext
            exact ⟨[.orR idx 0 Δ [] (Δ.drop 1)] ++ ext, by
              rw [hext', hb1_eq, List.append_assoc]⟩
          · dsimp only at hb1_len hr_len ⊢; omega
        · simp only [hk0, ↓reduceIte, List.singleton_append, hdrop] at hget
          obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, hp1⟩ :=
            ac0BuilderStep b (.struct idx [] (Δ[k] :: .orList Δ :: Δ.drop (k + 1)))
              (ac0Struct_isValid _ _ idx ⟨[], .orList Δ :: Δ[k] :: Δ.drop (k + 1)⟩ _ _ hget
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact hnx _ (List.getElem_mem hk_lt)
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact hor_nx
                    · exact hdrop_nx (k + 1) x hx2))
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hf1
                  · exact hdep _ (List.getElem_mem hk_lt)
                  · rcases List.mem_cons.mp hf1 with rfl | hf2
                    · exact hor_dep
                    · exact hdrop_dep (k + 1) f hf2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
                  have hdk : Δ[k].size + AC02Formula.size.sumSize (Δ.drop (k + 1)) =
                      AC02Formula.size.sumSize (Δ.drop k) := by
                    rw [hdrop, ac0_sumSize_cons]
                  have := hdrop_sum k
                  omega)
          dsimp only [AC0FregeStep.sequent] at hp1
          obtain ⟨⟨b2, idx2⟩, hb2_eq, hb2_len, _, hp2⟩ :=
            ac0BuilderStep b1 (.orR idx1 k Δ [] (.orList Δ :: Δ.drop (k + 1))) (by
              dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hp1 ⊢
              rw [hgetD, hp1]
              simp [hk_lt, List.all_eq_true.mpr hnx])
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hf1; exact hor_dep
                  rcases List.mem_cons.mp hf1 with rfl | hf2; exact hor_dep
                  exact hdrop_dep (k + 1) f hf2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
                  have := hdrop_sum (k + 1); omega)
          dsimp only [AC0FregeStep.sequent] at hp2
          obtain ⟨⟨b3, idx3⟩, hb3_eq, hb3_len, _, hp3⟩ :=
            ac0BuilderStep b2 (.struct idx2 [] (.orList Δ :: Δ.drop (k + 1)))
              (ac0Struct_isValid _ _ idx2 ⟨[], .orList Δ :: .orList Δ :: Δ.drop (k + 1)⟩ _ _ hp2
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact List.mem_cons_self
                  · exact hx1)
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact hor_nx
                  · exact hdrop_nx (k + 1) x hx1))
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
                  rcases List.mem_cons.mp hf with rfl | hf1; exact hor_dep
                  exact hdrop_dep (k + 1) f hf1)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
                  have := hdrop_sum (k + 1); omega)
          dsimp only [AC0FregeStep.sequent] at hp3
          have hp3' : ac0FregeGet (ac0FregeRun [] b3.steps) idx3 =
              some ⟨[], (if k + 1 = 0 then [] else [.orList Δ]) ++ Δ.drop (k + 1)⟩ := hp3
          obtain ⟨r_rest, hext, hr_get, hr_len⟩ :=
            ih (k + 1) hk_lt (by omega) b3 idx3 hp3'
          refine ⟨r_rest, ?_, hr_get, ?_⟩
          · obtain ⟨ext, hext'⟩ := hext
            exact ⟨[
              .struct idx [] (Δ[k] :: .orList Δ :: Δ.drop (k + 1)),
              .orR idx1 k Δ [] (.orList Δ :: Δ.drop (k + 1)),
              .struct idx2 [] (.orList Δ :: Δ.drop (k + 1))] ++ ext, by
              rw [hext', hb3_eq, hb2_eq, hb1_eq]; simp [List.append_assoc]⟩
          · dsimp only at hb1_len hb2_len hb3_len hr_len ⊢; omega
  exact fun k hk b idx hget => hind (Δ.length - k) k hk rfl b idx hget

private def ac0AndCollapseL {V : Nat} {cnf : CNF V} (d maxSz : Nat)
    (fs rest : List (AC02Formula V))
    (hnxF : ∀ f ∈ fs, f.hasNoXor = true)
    (hnxR : ∀ f ∈ rest, f.hasNoXor = true)
    (hdepF : ∀ f ∈ fs, f.depth ≤ d)
    (hdepR : ∀ f ∈ rest, f.depth ≤ d)
    (hand_dep : (AC02Formula.andList fs).depth ≤ d)
    (hsz : 3 * AC02Formula.size.sumSize fs + AC02Formula.size.sumSize rest + 12 ≤ maxSz) :
    ∀ (k : Nat) (_hk : k ≤ fs.length) (b : AC0FregeBuilder cnf d maxSz) (idx : Nat),
      ac0FregeGet (ac0FregeRun [] b.steps) idx =
        some ⟨(if k = 0 then [] else [.andList fs]) ++ fs.drop k ++ rest, []⟩ →
      { p : AC0FregeBuilder cnf d maxSz × Nat //
        (∃ ext, p.1.steps = b.steps ++ ext) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
          some ⟨.andList fs :: rest, []⟩ ∧
        p.1.steps.length ≤ b.steps.length + 3 * (fs.length - k) + 1 } := by
  have hind : ∀ rem : Nat, ∀ k ≤ fs.length, fs.length - k = rem →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (idx : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) idx =
          some ⟨(if k = 0 then [] else [.andList fs]) ++ fs.drop k ++ rest, []⟩ →
        { p : AC0FregeBuilder cnf d maxSz × Nat //
          (∃ ext, p.1.steps = b.steps ++ ext) ∧
          ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
            some ⟨.andList fs :: rest, []⟩ ∧
          p.1.steps.length ≤ b.steps.length + 3 * (fs.length - k) + 1 } := by
    intro rem
    induction rem with
    | zero =>
        intro k hk hrem b idx hget
        have hkeq : k = fs.length := by omega
        subst hkeq
        by_cases h0 : fs.length = 0
        · have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero h0
          subst hfs0
          simp only [↓reduceIte, List.drop_nil, List.nil_append] at hget
          have hand_nx : (AC02Formula.andList ([] : List (AC02Formula V))).hasNoXor = true := rfl
          obtain ⟨p1, hp1_eq, hp1_len, _, hp1_get⟩ :=
            ac0BuilderStep b (.struct idx (.andList [] :: rest) [])
              (ac0Struct_isValid _ _ idx ⟨rest, []⟩ _ _ hget
                (fun x hx => List.mem_cons_of_mem _ hx)
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'; exact hand_nx; exact hnxR x hx')
                (fun _ h => by cases h))
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                  rcases List.mem_cons.mp hf with rfl | hf'; exact hand_dep; exact hdepR f hf')
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
                  omega)
          dsimp only [AC0FregeStep.sequent] at hp1_get
          exact ⟨p1, ⟨[.struct idx (.andList [] :: rest) []], hp1_eq⟩, hp1_get, by omega⟩
        · simp only [h0, ↓reduceIte, List.drop_length, List.append_nil,
            List.singleton_append] at hget
          exact ⟨(b, idx), ⟨[], by simp⟩, hget, by dsimp; omega⟩
    | succ rem ih =>
        intro k hk hrem b idx hget
        have hk_lt : k < fs.length := by omega
        have hdrop : fs.drop k = fs[k] :: fs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
        have hand_nx : (AC02Formula.andList fs).hasNoXor = true := by
          dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor fs hnxF
        have hdrop_sum : ∀ m : Nat,
            AC02Formula.size.sumSize (fs.drop m) ≤ AC02Formula.size.sumSize fs := by
          intro m
          have htake := List.take_append_drop m fs
          have hsum := ac0_sumSize_append (fs.take m) (fs.drop m)
          rw [htake] at hsum; omega
        have hdrop_dep : ∀ m : Nat, ∀ f ∈ fs.drop m, f.depth ≤ d := fun m f hf =>
          hdepF f (List.mem_of_mem_drop hf)
        have hdrop_nx : ∀ m : Nat, ∀ f ∈ fs.drop m, f.hasNoXor = true := fun m f hf =>
          hnxF f (List.mem_of_mem_drop hf)
        have hgetD : fs.getD k (.const false) = fs[k] := by
          simp [List.getD, List.getElem?_eq_getElem hk_lt]
        have hand_sz : (AC02Formula.andList fs).size = AC02Formula.size.sumSize fs + 1 := by
          simp only [AC02Formula.size, Nat.add_comm 1 _]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, List.nil_append, hdrop, List.cons_append] at hget
          obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, hp1⟩ :=
            ac0BuilderStep b (.andL idx 0 fs (fs.drop 1 ++ rest) []) (by
              dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget ⊢
              rw [hgetD, hget]
              simp [hk_lt, List.all_eq_true.mpr hnxF])
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                  rcases List.mem_cons.mp hf with rfl | hf1; exact hand_dep
                  rcases List.mem_append.mp hf1 with h1 | h2
                  · exact hdrop_dep 1 f h1
                  · exact hdepR f h2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
                  have := hdrop_sum 1; omega)
          dsimp only [AC0FregeStep.sequent] at hp1
          have hp1' : ac0FregeGet (ac0FregeRun [] b1.steps) idx1 =
              some ⟨(if 1 = 0 then [] else [.andList fs]) ++ fs.drop 1 ++ rest, []⟩ := by
            simpa [List.singleton_append] using hp1
          obtain ⟨r_rest, hext, hr_get, hr_len⟩ := ih 1 hk_lt (by omega) b1 idx1 hp1'
          refine ⟨r_rest, ?_, hr_get, ?_⟩
          · obtain ⟨ext, hext'⟩ := hext
            exact ⟨[.andL idx 0 fs (fs.drop 1 ++ rest) []] ++ ext, by
              rw [hext', hb1_eq, List.append_assoc]⟩
          · dsimp only at hb1_len hr_len ⊢; omega
        · simp only [hk0, ↓reduceIte, hdrop, List.singleton_append, List.cons_append] at hget
          obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, hp1⟩ :=
            ac0BuilderStep b (.struct idx (fs[k] :: .andList fs :: (fs.drop (k + 1) ++ rest)) [])
              (ac0Struct_isValid _ _ idx
                ⟨.andList fs :: fs[k] :: (fs.drop (k + 1) ++ rest), []⟩ _ _ hget
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact hnxF _ (List.getElem_mem hk_lt)
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact hand_nx
                    · rcases List.mem_append.mp hx2 with h1 | h2
                      · exact hdrop_nx (k + 1) x h1
                      · exact hnxR x h2)
                (fun _ h => by cases h))
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                  rcases List.mem_cons.mp hf with rfl | hf1
                  · exact hdepF _ (List.getElem_mem hk_lt)
                  · rcases List.mem_cons.mp hf1 with rfl | hf2
                    · exact hand_dep
                    · rcases List.mem_append.mp hf2 with h1 | h2
                      · exact hdrop_dep (k + 1) f h1
                      · exact hdepR f h2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
                  have hdk : fs[k].size + AC02Formula.size.sumSize (fs.drop (k + 1)) =
                      AC02Formula.size.sumSize (fs.drop k) := by
                    rw [hdrop, ac0_sumSize_cons]
                  have := hdrop_sum k
                  omega)
          dsimp only [AC0FregeStep.sequent] at hp1
          obtain ⟨⟨b2, idx2⟩, hb2_eq, hb2_len, _, hp2⟩ :=
            ac0BuilderStep b1 (.andL idx1 k fs (.andList fs :: (fs.drop (k + 1) ++ rest)) []) (by
              dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hp1 ⊢
              rw [hgetD, hp1]
              simp [hk_lt, List.all_eq_true.mpr hnxF])
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                  rcases List.mem_cons.mp hf with rfl | hf1; exact hand_dep
                  rcases List.mem_cons.mp hf1 with rfl | hf2; exact hand_dep
                  rcases List.mem_append.mp hf2 with h1 | h2
                  · exact hdrop_dep (k + 1) f h1
                  · exact hdepR f h2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
                  have := hdrop_sum (k + 1); omega)
          dsimp only [AC0FregeStep.sequent] at hp2
          obtain ⟨⟨b3, idx3⟩, hb3_eq, hb3_len, _, hp3⟩ :=
            ac0BuilderStep b2 (.struct idx2 (.andList fs :: (fs.drop (k + 1) ++ rest)) [])
              (ac0Struct_isValid _ _ idx2
                ⟨.andList fs :: .andList fs :: (fs.drop (k + 1) ++ rest), []⟩ _ _ hp2
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact List.mem_cons_self
                  · exact hx1)
                (fun _ h => by cases h)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · exact hand_nx
                  · rcases List.mem_append.mp hx1 with h1 | h2
                    · exact hdrop_nx (k + 1) x h1
                    · exact hnxR x h2)
                (fun _ h => by cases h))
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                  refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                  rcases List.mem_cons.mp hf with rfl | hf1; exact hand_dep
                  rcases List.mem_append.mp hf1 with h1 | h2
                  · exact hdrop_dep (k + 1) f h1
                  · exact hdepR f h2)
              (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                  simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
                  have := hdrop_sum (k + 1); omega)
          dsimp only [AC0FregeStep.sequent] at hp3
          have hp3' : ac0FregeGet (ac0FregeRun [] b3.steps) idx3 =
              some ⟨(if k + 1 = 0 then [] else [.andList fs]) ++ fs.drop (k + 1) ++ rest, []⟩ := by
            simpa [List.singleton_append, List.append_assoc] using hp3
          obtain ⟨r_rest, hext, hr_get, hr_len⟩ :=
            ih (k + 1) hk_lt (by omega) b3 idx3 hp3'
          refine ⟨r_rest, ?_, hr_get, ?_⟩
          · obtain ⟨ext, hext'⟩ := hext
            exact ⟨[
              .struct idx (fs[k] :: .andList fs :: (fs.drop (k + 1) ++ rest)) [],
              .andL idx1 k fs (.andList fs :: (fs.drop (k + 1) ++ rest)) [],
              .struct idx2 (.andList fs :: (fs.drop (k + 1) ++ rest)) []] ++ ext, by
              rw [hext', hb3_eq, hb2_eq, hb1_eq]; simp [List.append_assoc]⟩
          · dsimp only at hb1_len hb2_len hb3_len hr_len ⊢; omega
  exact fun k hk b idx hget => hind (fs.length - k) k hk rfl b idx hget

private def bphpTotalityDeriv (n : Nat) (i : Fin (2 ^ (2 * n) + 1)) :
    let K := 2 ^ (2 * n)
    let M := K + 1
    let σ := bphpHoleSubst n
    { δ : AC0FregeDerivation (bphpCNF n n M) 3
        ⟨[], [substAC02 σ (clauseToAC02 (phpTotalityClause K i))]⟩ //
      δ.symbolSize ≤ (K * (4 * n + 15) + 40 * n + 40) * (K * (12 * n + 4) + 40 * n + 40) + 1 } := by
  intro K M σ
  let Δ := (List.finRange K).map (fun a : Fin K => bphpHoleFormula n M i a)
  have htarget_eq : substAC02 σ (clauseToAC02 (phpTotalityClause K i)) = .orList Δ := by
    dsimp only [clauseToAC02, phpTotalityClause]
    rw [substAC02_orList_local, List.map_map, List.map_map]
    dsimp only [Δ]
    refine congrArg AC02Formula.orList (List.map_congr_left fun a _ => ?_)
    dsimp only [Function.comp_apply, litToAC02]
    simp only [↓reduceIte]
    exact bphpHoleSubst_var n i a
  have hΔ_len : Δ.length = K := by simp [Δ]
  have hΔ_nx : ∀ f ∈ Δ, f.hasNoXor = true := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact (bphpHoleFormula_props n M i a).1
  have hΔ_dep : ∀ f ∈ Δ, f.depth ≤ 1 := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact (bphpHoleFormula_props n M i a).2.1
  have hΔ_sz : ∀ f ∈ Δ, f.size ≤ 4 * n + 1 := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact (bphpHoleFormula_props n M i a).2.2
  have hΔ_sum : AC02Formula.size.sumSize Δ ≤ K * (4 * n + 1) := by
    have h := ac0_sumSize_le_mul Δ (4 * n + 1) hΔ_sz
    rw [hΔ_len] at h; exact h
  have hor_dep : (AC02Formula.orList Δ).depth ≤ 2 := by
    dsimp only [AC02Formula.depth]
    have h := (ac0_maxDepth_le_iff Δ 1).mpr hΔ_dep
    omega
  let maxSz := K * (12 * n + 4) + 40 * n + 40
  have hKmul : K * (4 * n + 1) ≤ K * (12 * n + 4) := Nat.mul_le_mul_left K (by omega)
  have hmax_br : AC02Formula.size.sumSize Δ + 12 * n + 16 ≤ maxSz := by
    dsimp only [maxSz]; omega
  have hmax_col : AC02Formula.size.sumSize Δ * 3 + 10 ≤ maxSz := by
    have hKmul3 : 3 * (K * (4 * n + 1)) ≤ K * (12 * n + 4) := by
      have hmul3 : 3 * (K * (4 * n + 1)) = K * (12 * n + 3) := by ring
      have hle : K * (12 * n + 3) ≤ K * (12 * n + 4) := Nat.mul_le_mul_left K (by omega)
      omega
    dsimp only [maxSz]; omega
  let b0 := AC0FregeBuilder.empty (bphpCNF n n M) 3 maxSz
  obtain ⟨⟨b_br, idx_br⟩, _, hbr_get_raw, hbr_len⟩ := bphpDeriveBranching n M 3 (by omega) i Δ
    (fun a => List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
    hΔ_nx hΔ_dep maxSz hmax_br (2 * n) [] (by simp [List.length_nil]) b0
  have hbr_get : ac0FregeGet (ac0FregeRun [] b_br.steps) idx_br = some ⟨[], Δ⟩ := by
    simpa [bphpPrefFormLits] using hbr_get_raw
  have hKpos : 0 < K := Nat.pow_pos (by omega)
  have hΔ_ne : Δ ≠ [] := by
    intro hemp
    have hzero : K = 0 := by rw [← hΔ_len, hemp, List.length_nil]
    omega
  obtain ⟨⟨bfin, idxFin⟩, _, hfin_get, hcol_len⟩ := bphpOrCollapse 3 maxSz Δ hΔ_ne hΔ_nx
    (fun f hf => Nat.le_trans (hΔ_dep f hf) (by omega))
    (Nat.le_trans hor_dep (by omega)) hmax_col 0 (Nat.zero_le _) b_br idx_br
    (by simpa using hbr_get)
  obtain ⟨⟨blast, idxLast⟩, hlast_eq_steps, hlast_len, hlast_idx, hlast_get⟩ :=
    ac0BuilderStep bfin (.struct idxFin [] [.orList Δ])
      (ac0Struct_isValid _ _ idxFin ⟨[], [.orList Δ]⟩ _ _ hfin_get
        (fun _ h => by cases h) (fun _ hx => hx) (fun _ h => by cases h)
        (fun x hx => by
          rw [List.mem_singleton] at hx; subst hx
          dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor Δ hΔ_nx))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rw [List.mem_singleton] at hf; subst hf; exact Nat.le_trans hor_dep (by omega))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hlast_get
  have hne_blast : blast.steps ≠ [] := by
    dsimp only at hlast_len
    exact List.ne_nil_of_length_pos (by omega)
  have hlast_eq : ac0FregeGet (ac0FregeRun [] blast.steps) (blast.steps.length - 1) =
      some ⟨[], [substAC02 σ (clauseToAC02 (phpTotalityClause K i))]⟩ := by
    rw [htarget_eq]
    have heq : blast.steps.length - 1 = idxLast := by
      dsimp only at hlast_len hlast_idx; omega
    rw [heq]
    exact hlast_get
  let δ := blast.toDerivation hne_blast hlast_eq
  refine ⟨δ, ?_⟩
  have hsz_δ := blast.toDerivation_symbolSize_le hne_blast hlast_eq
  have hsteps1 : b_br.steps.length ≤ K * (4 * n + 9) := by
    have hbr' : b_br.steps.length + 7 ≤ b0.steps.length + K * (4 * n + 9) := hbr_len
    simp only [b0, AC0FregeBuilder.empty, List.length_nil, Nat.zero_add] at hbr'
    omega
  have hsteps2 : bfin.steps.length ≤ b_br.steps.length + 3 * K := by
    dsimp only at hcol_len
    rw [hΔ_len, Nat.sub_zero] at hcol_len
    exact hcol_len
  have hKadd : K * (4 * n + 9) + 3 * K ≤ K * (4 * n + 15) := by
    have hmul : K * (4 * n + 9) + 3 * K = K * (4 * n + 12) := by ring
    have hle : K * (4 * n + 12) ≤ K * (4 * n + 15) := Nat.mul_le_mul_left K (by omega)
    omega
  have hsteps_tot : blast.steps.length ≤ K * (4 * n + 15) + 40 * n + 40 := by
    dsimp only at hlast_len; omega
  calc
    δ.symbolSize ≤ blast.steps.length * maxSz + 1 := hsz_δ
    _ ≤ (K * (4 * n + 15) + 40 * n + 40) * (K * (12 * n + 4) + 40 * n + 40) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hsteps_tot) 1

private theorem bphpClause_mem_bphpCNF_pair {n₀ n₁ M : Nat} (i j : Fin M) (hij : i < j)
    (a₀ : Fin (2 ^ n₀)) (a₁ : Fin (2 ^ n₁)) :
    bphpClause n₀ n₁ M i j a₀ a₁ ∈ bphpCNF n₀ n₁ M := by
  let e : EdgeIdx M := ⟨(i, j), hij⟩
  have he : e ∈ allEdgesList M := mem_allEdgesList e
  have hspec : (e, a₀, a₁) ∈ bphpClauseSpecs n₀ n₁ M := by
    dsimp only [bphpClauseSpecs]
    rw [List.mem_flatMap]
    refine ⟨e, he, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a₀, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    exact ⟨a₁, List.mem_finRange _, rfl⟩
  dsimp only [bphpCNF]
  exact List.mem_map.mpr ⟨(e, a₀, a₁), hspec, rfl⟩

private noncomputable def bphpInjectivityDeriv (n : Nat) {i₁ i₂ : Fin (2 ^ (2 * n) + 1)}
    (hlt : i₁.val < i₂.val) (j : Fin (2 ^ (2 * n))) :
    let K := 2 ^ (2 * n)
    let M := K + 1
    let σ := bphpHoleSubst n
    { δ : AC0FregeDerivation (bphpCNF n n M) 3
        ⟨[], [substAC02 σ (clauseToAC02 (phpInjectivityClause K i₁ i₂ j))]⟩ //
      δ.symbolSize ≤ (36 * n + 40) * (40 * n + 40) + 1 } := by
  intro K M σ
  let a₀ := holeHalf0 n j
  let a₁ := holeHalf1 n j
  let pos1 : List (AC02Formula (M * n + M * n)) :=
    (List.finRange (2 * n)).map fun idx =>
      ac0BitLit (bphpBitVar n M i₁ idx) (bphpHoleBit n a₀ a₁ idx)
  let pos2 : List (AC02Formula (M * n + M * n)) :=
    (List.finRange (2 * n)).map fun idx =>
      ac0BitLit (bphpBitVar n M i₂ idx) (bphpHoleBit n a₀ a₁ idx)
  have htarget_eq :
      substAC02 σ (clauseToAC02 (phpInjectivityClause K i₁ i₂ j)) =
        .orList [.neg (.andList pos1), .neg (.andList pos2)] := by
    dsimp only [clauseToAC02, phpInjectivityClause]
    rw [substAC02_orList_local]
    simp only [List.map_cons, List.map_nil, litToAC02, Bool.false_eq_true, ↓reduceIte,
      substAC02_neg_local, substAC02_var_local]
    dsimp only [σ]
    rw [bphpHoleSubst_var, bphpHoleSubst_var]
    rfl
  let c_bphp := bphpClause n n M i₁ i₂ a₀ a₁
  have hc_mem : c_bphp ∈ bphpCNF n n M :=
    bphpClause_mem_bphpCNF_pair i₁ i₂ (Fin.lt_def.mpr hlt) a₀ a₁
  have hc_len : c_bphp.length = 4 * n := by
    dsimp only [c_bphp, bphpClause]
    simp [List.length_append, List.length_map, List.length_finRange]
    omega
  let negLits := c_bphp.map (litToAC02 (n := M * n + M * n))
  have hpos1_len : pos1.length = 2 * n := by simp [pos1]
  have hpos2_len : pos2.length = 2 * n := by simp [pos2]
  have hneg_compl : ∀ nl ∈ negLits,
      ∃ (v : Fin (M * n + M * n)) (b : Bool),
        nl = ac0BitLit v (!b) ∧ ac0BitLit v b ∈ pos1 ++ pos2 := by
    intro nl hnl
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hnl
    have hlit_eq : ∀ (v : Fin (M * n + M * n)) (b : Bool),
        litToAC02 ⟨v, !b⟩ = ac0BitLit v (!b) := by
      intro v b; cases b <;> rfl
    dsimp only [c_bphp, bphpClause] at hl
    simp only [List.mem_append, List.mem_map, List.mem_finRange] at hl
    rcases hl with ((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
    · let idx : Fin (2 * n) := ⟨k.val, by omega⟩
      have hv : bphpBitVar n M i₁ idx =
          PNP.MonotoneUnsatCertificateCore.leftVar (pigeonVar0 n M i₁ k) := by
        simp only [bphpBitVar, idx, k.isLt, ↓reduceDIte]
      have hb : bphpHoleBit n a₀ a₁ idx = bitEncode n a₀ k := by
        simp only [bphpHoleBit, idx, k.isLt, ↓reduceDIte]
      refine ⟨_, bitEncode n a₀ k, hlit_eq _ _, List.mem_append_left _ ?_⟩
      exact List.mem_map.mpr ⟨idx, List.mem_finRange _, by rw [hv, hb]⟩
    · let idx : Fin (2 * n) := ⟨k.val, by omega⟩
      have hv : bphpBitVar n M i₂ idx =
          PNP.MonotoneUnsatCertificateCore.leftVar (pigeonVar0 n M i₂ k) := by
        simp only [bphpBitVar, idx, k.isLt, ↓reduceDIte]
      have hb : bphpHoleBit n a₀ a₁ idx = bitEncode n a₀ k := by
        simp only [bphpHoleBit, idx, k.isLt, ↓reduceDIte]
      refine ⟨_, bitEncode n a₀ k, hlit_eq _ _, List.mem_append_right _ ?_⟩
      exact List.mem_map.mpr ⟨idx, List.mem_finRange _, by rw [hv, hb]⟩
    · let idx : Fin (2 * n) := ⟨n + k.val, by omega⟩
      have hk_not : ¬ idx.val < n := by dsimp only [idx]; omega
      have hsub : (⟨idx.val - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only [idx]; omega)
      have hv : bphpBitVar n M i₁ idx =
          PNP.MonotoneUnsatCertificateCore.rightVar (pigeonVar1 n M i₁ k) := by
        simp only [bphpBitVar, hk_not, ↓reduceDIte, hsub]
      have hb : bphpHoleBit n a₀ a₁ idx = bitEncode n a₁ k := by
        simp only [bphpHoleBit, hk_not, ↓reduceDIte, hsub]
      refine ⟨_, bitEncode n a₁ k, hlit_eq _ _, List.mem_append_left _ ?_⟩
      exact List.mem_map.mpr ⟨idx, List.mem_finRange _, by rw [hv, hb]⟩
    · let idx : Fin (2 * n) := ⟨n + k.val, by omega⟩
      have hk_not : ¬ idx.val < n := by dsimp only [idx]; omega
      have hsub : (⟨idx.val - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only [idx]; omega)
      have hv : bphpBitVar n M i₂ idx =
          PNP.MonotoneUnsatCertificateCore.rightVar (pigeonVar1 n M i₂ k) := by
        simp only [bphpBitVar, hk_not, ↓reduceDIte, hsub]
      have hb : bphpHoleBit n a₀ a₁ idx = bitEncode n a₁ k := by
        simp only [bphpHoleBit, hk_not, ↓reduceDIte, hsub]
      refine ⟨_, bitEncode n a₁ k, hlit_eq _ _, List.mem_append_right _ ?_⟩
      exact List.mem_map.mpr ⟨idx, List.mem_finRange _, by rw [hv, hb]⟩
  have hpos1_nx : ∀ f ∈ pos1, f.hasNoXor = true := fun f hf => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; exact ac0BitLit_hasNoXor _ _
  have hpos2_nx : ∀ f ∈ pos2, f.hasNoXor = true := fun f hf => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; exact ac0BitLit_hasNoXor _ _
  have hpos1_dep : ∀ f ∈ pos1, f.depth ≤ 3 := fun f hf => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; rw [ac0BitLit_depth]; omega
  have hpos2_dep : ∀ f ∈ pos2, f.depth ≤ 3 := fun f hf => by
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; rw [ac0BitLit_depth]; omega
  have hpos1_sz : AC02Formula.size.sumSize pos1 ≤ 4 * n := by
    have h := ac0_sumSize_le_mul pos1 2 (fun f hf => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; exact ac0BitLit_size_le _ _)
    rw [hpos1_len] at h; omega
  have hpos2_sz : AC02Formula.size.sumSize pos2 ≤ 4 * n := by
    have h := ac0_sumSize_le_mul pos2 2 (fun f hf => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; exact ac0BitLit_size_le _ _)
    rw [hpos2_len] at h; omega
  have hneg_nx : ∀ f ∈ negLits, f.hasNoXor = true := fun f hf => by
    obtain ⟨v, b, rfl, _⟩ := hneg_compl f hf; exact ac0BitLit_hasNoXor _ _
  have hneg_dep : ∀ f ∈ negLits, f.depth ≤ 3 := fun f hf => by
    obtain ⟨v, b, rfl, _⟩ := hneg_compl f hf; rw [ac0BitLit_depth]; omega
  have hneg_sz : AC02Formula.size.sumSize negLits ≤ 8 * n := by
    have h := ac0_sumSize_le_mul negLits 2 (fun f hf => by
      obtain ⟨v, b, rfl, _⟩ := hneg_compl f hf; exact ac0BitLit_size_le _ _)
    have hlen : negLits.length = 4 * n := by simp [negLits, hc_len]
    rw [hlen] at h; omega
  have hpos12_nx : ∀ f ∈ pos1 ++ pos2, f.hasNoXor = true := fun f hf => by
    rcases List.mem_append.mp hf with h | h; exact hpos1_nx f h; exact hpos2_nx f h
  have hpos12_dep : ∀ f ∈ pos1 ++ pos2, f.depth ≤ 3 := fun f hf => by
    rcases List.mem_append.mp hf with h | h; exact hpos1_dep f h; exact hpos2_dep f h
  let maxSz := 40 * n + 40
  let b0 := AC0FregeBuilder.empty (bphpCNF n n M) 3 maxSz
  have hloop_neg : ∀ (gs : List (AC02Formula (M * n + M * n))),
      (∀ g ∈ gs, g ∈ negLits) →
      ∀ (b : AC0FregeBuilder (bphpCNF n n M) 3 maxSz),
      { p : AC0FregeBuilder (bphpCNF n n M) 3 maxSz × List Nat //
        (∃ ext, p.1.steps = b.steps ++ ext) ∧
        p.2.length = gs.length ∧
        (∀ q ∈ p.2.zip gs,
          ac0FregeGet (ac0FregeRun [] p.1.steps) q.1 = some ⟨q.2 :: (pos1 ++ pos2), []⟩) ∧
        p.1.steps.length ≤ b.steps.length + 3 * gs.length } := by
    intro gs
    induction gs with
    | nil =>
        intro _ b
        exact ⟨(b, []), ⟨[], by simp⟩, rfl, (fun _ h => by cases h), Nat.le_add_right _ _⟩
    | cons g rest ih =>
        intro hgs b
        have hg_mem : g ∈ negLits := hgs g List.mem_cons_self
        have hax_ex : ∃ (v : Fin (M * n + M * n)) (bval : Bool),
            g = ac0BitLit v (!bval) ∧ ac0BitLit v bval ∈ pos1 ++ pos2 := hneg_compl g hg_mem
        let v := Classical.choose hax_ex
        have hv_spec := Classical.choose_spec hax_ex
        let bval := Classical.choose hv_spec
        have hb_spec : g = ac0BitLit v (!bval) ∧ ac0BitLit v bval ∈ pos1 ++ pos2 :=
          Classical.choose_spec hv_spec
        have hg_eq := hb_spec.1
        have hpos_mem := hb_spec.2
        obtain ⟨⟨b1, idx1⟩, hb1_eq, hb1_len, _, h1⟩ :=
          ac0BuilderStep b (.ax (.var v)) rfl
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor <;>
                (intro f hf; rw [List.mem_singleton] at hf; subst hf; simp [AC02Formula.depth]))
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                simp [AC02Formula.size.sumSize, AC02Formula.size]
                dsimp only [maxSz]; omega)
        dsimp only [AC0FregeStep.sequent] at h1
        obtain ⟨⟨b2, idx2⟩, hb2_eq, hb2_len, _, h2⟩ :=
          ac0BuilderStep b1 (.negL idx1 (.var v) [.var v] []) (by
            dsimp only [AC0FregeStep.isValid, ac0FregeGet] at h1 ⊢; rw [h1]; simp)
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                refine ⟨(fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | hf1
                  · simp [AC02Formula.depth]
                  · rw [List.mem_singleton] at hf1; subst hf1; simp [AC02Formula.depth]),
                  (fun _ h => by cases h)⟩)
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                simp only [AC02Formula.size.sumSize, AC02Formula.size]
                dsimp only [maxSz]; omega)
        dsimp only [AC0FregeStep.sequent] at h2
        obtain ⟨⟨b3, idx3⟩, hb3_eq, hb3_len, _, h3⟩ :=
          ac0BuilderStep b2 (.struct idx2 (g :: (pos1 ++ pos2)) [])
            (ac0Struct_isValid _ _ idx2 ⟨[.neg (.var v), .var v], []⟩ _ _ h2
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · by_cases hbv : bval = true
                  · simp only [ac0BitLit, hbv, Bool.not_true, ↓reduceIte] at hg_eq
                    rw [hg_eq]; exact List.mem_cons_self
                  · have hbf : bval = false := Bool.eq_false_iff.mpr hbv
                    simp only [ac0BitLit, hbf, Bool.false_eq_true, ↓reduceIte] at hpos_mem
                    exact List.mem_cons_of_mem _ hpos_mem
                · rcases List.mem_singleton.mp hx1 with rfl
                  by_cases hbv : bval = true
                  · simp only [ac0BitLit, hbv, Bool.not_true, ↓reduceIte] at hpos_mem
                    exact List.mem_cons_of_mem _ hpos_mem
                  · have hbf : bval = false := Bool.eq_false_iff.mpr hbv
                    simp only [ac0BitLit, hbf, Bool.not_false, ↓reduceIte] at hg_eq
                    rw [hg_eq]; exact List.mem_cons_self)
              (fun _ h => by cases h)
              (fun x hx => by
                rcases List.mem_cons.mp hx with hxeq | hx1
                · rw [hxeq]; exact hneg_nx g hg_mem
                · exact hpos12_nx x hx1)
              (fun _ h => by cases h))
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
                refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
                rcases List.mem_cons.mp hf with hfeq | hf1
                · rw [hfeq]; exact hneg_dep g hg_mem
                · exact hpos12_dep f hf1)
            (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
                simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
                have hgsz : g.size ≤ 2 := by rw [hg_eq]; exact ac0BitLit_size_le _ _
                dsimp only [maxSz]; omega)
        dsimp only [AC0FregeStep.sequent] at h3
        obtain ⟨⟨b4, idxs4⟩, hext4, hlen4, hzip4, hsteps4⟩ :=
          ih (fun x hx => hgs x (List.mem_cons_of_mem g hx)) b3
        refine ⟨(b4, idx3 :: idxs4), ?_, by simp [hlen4], ?_, ?_⟩
        · obtain ⟨ext, hext'⟩ := hext4
          exact ⟨[.ax (.var v), .negL idx1 (.var v) [.var v] [],
            .struct idx2 (g :: (pos1 ++ pos2)) []] ++ ext, by
            rw [hext', hb3_eq, hb2_eq, hb1_eq]; simp [List.append_assoc]⟩
        · intro q hq
          obtain ⟨ext, hext'⟩ := hext4
          have hkeep : ac0FregeGet (ac0FregeRun [] b4.steps) idx3 =
              some ⟨g :: (pos1 ++ pos2), []⟩ := by
            rw [hext']; exact ac0FregeRun_mono_get _ _ _ _ h3
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqr
          · exact hkeep
          · exact hzip4 q hqr
        · dsimp only at hb1_len hb2_len hb3_len hsteps4 ⊢; simp only [List.length_cons]; omega
  obtain ⟨⟨b_neg, idxs_neg⟩, _, hneg_len, hneg_zip, hneg_steps⟩ :=
    hloop_neg negLits (fun _ h => h) b0
  dsimp only at hneg_len hneg_steps
  have hcl_eq : clauseToAC02 c_bphp = .orList negLits := rfl
  have horNeg_dep : (AC02Formula.orList negLits).depth ≤ 3 := by
    dsimp only [AC02Formula.depth]
    have h := (ac0_maxDepth_le_iff negLits 0).mpr (fun x hx => by
      obtain ⟨v, b, hx_eq, _⟩ := hneg_compl x hx; rw [hx_eq, ac0BitLit_depth])
    omega
  have horNeg_sz : (AC02Formula.orList negLits).size ≤ 8 * n + 1 := by
    dsimp only [AC02Formula.size]; omega
  obtain ⟨⟨b_hyp, idx_hyp⟩, hhyp_eq, hhyp_len, _, hhyp_get⟩ :=
    ac0BuilderStep b_neg (.hyp c_bphp) (by
      dsimp only [AC0FregeStep.isValid]; exact decide_eq_true hc_mem)
      (by dsimp only [AC0FregeStep.sequent]; rw [hcl_eq, seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rw [List.mem_singleton] at hf; subst hf; exact horNeg_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [hcl_eq, seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hhyp_get
  obtain ⟨⟨b_orL, idx_orL⟩, horL_eq, horL_len, _, horL_get⟩ :=
    ac0BuilderStep b_hyp (.orL idxs_neg negLits (pos1 ++ pos2) []) (by
      dsimp only [AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_nil, Bool.and_true, and_true,
        List.all_eq_true]
      refine ⟨⟨hneg_len, hpos12_nx⟩, fun q hq => ?_⟩
      have hq' := hneg_zip q hq
      rw [hhyp_eq]
      have hm := ac0FregeRun_mono_get _ [.hyp c_bphp] _ _ hq'
      dsimp only [ac0FregeGet] at hm
      rw [hm])
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact horNeg_dep
          · exact hpos12_dep f hf1)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at horL_get
  obtain ⟨⟨b_hst, idx_hst⟩, hhst_eq, hhst_len, _, hhst_get⟩ :=
    ac0BuilderStep b_orL (.struct idx_hyp (pos1 ++ pos2) [.orList negLits]) (by
      have hm : ac0FregeGet (ac0FregeRun [] b_orL.steps) idx_hyp =
          some ⟨[], [clauseToAC02 c_bphp]⟩ := by
        rw [horL_eq]; exact ac0FregeRun_mono_get _ _ _ _ hhyp_get
      rw [hcl_eq] at hm
      exact ac0Struct_isValid _ _ idx_hyp ⟨[], [.orList negLits]⟩ _ _ hm
        (fun _ h => by cases h) (fun _ hx => hx) hpos12_nx (fun x hx => by
          rw [List.mem_singleton] at hx; subst hx
          dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor negLits hneg_nx))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨hpos12_dep, fun f hf => ?_⟩
          rw [List.mem_singleton] at hf; subst hf; exact horNeg_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, ac0_sumSize_append, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hhst_get
  have horL_kept : ac0FregeGet (ac0FregeRun [] b_hst.steps) idx_orL =
      some ⟨.orList negLits :: (pos1 ++ pos2), []⟩ := by
    rw [hhst_eq]; exact ac0FregeRun_mono_get _ _ _ _ horL_get
  obtain ⟨⟨b_cut, idx_cut⟩, hcut_eq, hcut_len, _, hcut_get⟩ :=
    ac0BuilderStep b_hst (.cut idx_hst idx_orL (.orList negLits) (pos1 ++ pos2) [])
      (ac0Cut_isValid _ _ idx_hst idx_orL (.orList negLits) (pos1 ++ pos2) [] hhst_get horL_kept)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          exact ⟨hpos12_dep, (fun _ h => by cases h)⟩)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_append, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hcut_get
  have hand1_dep1 : (AC02Formula.andList pos1).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have h := (ac0_maxDepth_le_iff pos1 0).mpr (fun f hf => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; rw [ac0BitLit_depth])
    omega
  have hand2_dep1 : (AC02Formula.andList pos2).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]
    have h := (ac0_maxDepth_le_iff pos2 0).mpr (fun f hf => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hf; rw [ac0BitLit_depth])
    omega
  have hand1_dep : (AC02Formula.andList pos1).depth ≤ 3 := Nat.le_trans hand1_dep1 (by omega)
  have hand2_dep : (AC02Formula.andList pos2).depth ≤ 3 := Nat.le_trans hand2_dep1 (by omega)
  have hneg1_dep : (AC02Formula.neg (.andList pos1)).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]; exact hand1_dep1
  have hneg2_dep : (AC02Formula.neg (.andList pos2)).depth ≤ 1 := by
    dsimp only [AC02Formula.depth]; exact hand2_dep1
  have hand1_sz : (AC02Formula.andList pos1).size ≤ 4 * n + 1 := by
    dsimp only [AC02Formula.size]; omega
  have hand2_sz : (AC02Formula.andList pos2).size ≤ 4 * n + 1 := by
    dsimp only [AC02Formula.size]; omega
  have hand1_nx : (AC02Formula.andList pos1).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor pos1 hpos1_nx
  have hand2_nx : (AC02Formula.andList pos2).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]; exact list_all_id_hasNoXor pos2 hpos2_nx
  obtain ⟨⟨b_col1, idx_col1⟩, _, hcol1_get, hcol1_len⟩ :=
    ac0AndCollapseL 3 maxSz pos1 pos2 hpos1_nx hpos2_nx hpos1_dep hpos2_dep hand1_dep
      (by dsimp only [maxSz]; omega) 0 (Nat.zero_le _) b_cut idx_cut (by simpa using hcut_get)
  obtain ⟨⟨b_sw, idx_sw⟩, hsw_eq, hsw_len, _, hsw_get⟩ :=
    ac0BuilderStep b_col1 (.struct idx_col1 (pos2 ++ [.andList pos1]) [])
      (ac0Struct_isValid _ _ idx_col1 ⟨.andList pos1 :: pos2, []⟩ _ _ hcol1_get
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ hx1)
        (fun _ h => by cases h)
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hpos2_nx x h1
          · rw [List.mem_singleton] at h2; subst h2; exact hand1_nx)
        (fun _ h => by cases h))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun f hf => ?_), (fun _ h => by cases h)⟩
          rcases List.mem_append.mp hf with h1 | h2
          · exact hpos2_dep f h1
          · rw [List.mem_singleton] at h2; subst h2; exact hand1_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_append, ac0_sumSize_cons, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hsw_get
  obtain ⟨⟨b_col2, idx_col2⟩, _, hcol2_get_raw, hcol2_len⟩ :=
    ac0AndCollapseL 3 maxSz pos2 [.andList pos1] hpos2_nx
      (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hand1_nx)
      hpos2_dep (fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hand1_dep)
      hand2_dep (by simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]; dsimp only [maxSz]; omega)
      0 (Nat.zero_le _) b_sw idx_sw (by simpa using hsw_get)
  have hcol2_get : ac0FregeGet (ac0FregeRun [] b_col2.steps) idx_col2 =
      some ⟨[.andList pos2, .andList pos1], []⟩ := hcol2_get_raw
  obtain ⟨⟨b_n1, idx_n1⟩, hn1_eq, hn1_len, _, hn1_get⟩ :=
    ac0BuilderStep b_col2 (.negR idx_col2 (.andList pos2) [.andList pos1] []) (by
      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at *; rw [hcol2_get]; simp)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]; constructor
          · intro f hf; rw [List.mem_singleton] at hf; subst hf; exact hand1_dep
          · intro f hf; rw [List.mem_singleton] at hf; subst hf
            exact Nat.le_trans hneg2_dep (by omega))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hn1_get
  obtain ⟨⟨b_n2, idx_n2⟩, hn2_eq, hn2_len, _, hn2_get⟩ :=
    ac0BuilderStep b_n1 (.negR idx_n1 (.andList pos1) [] [.neg (.andList pos2)]) (by
      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at *; rw [hn1_get]; simp)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact Nat.le_trans hneg1_dep (by omega)
          · rw [List.mem_singleton] at hf1; subst hf1; exact Nat.le_trans hneg2_dep (by omega))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hn2_get
  let tgtList := [AC02Formula.neg (.andList pos1), .neg (.andList pos2)]
  have horTgt_dep : (AC02Formula.orList tgtList).depth ≤ 3 := by
    dsimp only [AC02Formula.depth, tgtList, AC02Formula.depth.maxDepth]
    dsimp only [AC02Formula.depth] at hand1_dep1 hand2_dep1
    omega
  have htgt_sum : AC02Formula.size.sumSize tgtList ≤ 8 * n + 4 := by
    dsimp only [tgtList, AC02Formula.size.sumSize, AC02Formula.size]; omega
  have horTgt_sz : (AC02Formula.orList tgtList).size ≤ 8 * n + 5 := by
    dsimp only [AC02Formula.size]; omega
  have htgt_nx : AC02Formula.hasNoXor (.orList tgtList) = true := by
    dsimp only [AC02Formula.hasNoXor, tgtList, AC02Formula.hasNoXor.allNoXor]
    dsimp only [AC02Formula.hasNoXor] at hand1_nx hand2_nx
    simp only [hand1_nx, hand2_nx, Bool.and_self]
  obtain ⟨⟨b_or1, idx_or1⟩, hor1_eq, hor1_len, _, hor1_get⟩ :=
    ac0BuilderStep b_n2 (.orR idx_n2 0 tgtList [] [.neg (.andList pos2)]) (by
      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at *; rw [hn2_get]
      dsimp only [AC02Formula.hasNoXor] at hand1_nx hand2_nx
      simp [tgtList, List.getD, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
        hand1_nx, hand2_nx])
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf1; exact horTgt_dep
          rw [List.mem_singleton] at hf1; subst hf1; exact Nat.le_trans hneg2_dep (by omega))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hor1_get
  obtain ⟨⟨b_osw, idx_osw⟩, hosw_eq, hosw_len, _, hosw_get⟩ :=
    ac0BuilderStep b_or1 (.struct idx_or1 [] [.neg (.andList pos2), .orList tgtList])
      (ac0Struct_isValid _ _ idx_or1 ⟨[], [.orList tgtList, .neg (.andList pos2)]⟩ _ _ hor1_get
        (fun _ h => by cases h)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton] at hx1; subst hx1; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hand2_nx
          · rw [List.mem_singleton] at hx1; subst hx1; exact htgt_nx))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact Nat.le_trans hneg2_dep (by omega)
          · rw [List.mem_singleton] at hf1; subst hf1; exact horTgt_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize, AC02Formula.size]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hosw_get
  obtain ⟨⟨b_or2, idx_or2⟩, hor2_eq, hor2_len, _, hor2_get⟩ :=
    ac0BuilderStep b_osw (.orR idx_osw 1 tgtList [] [.orList tgtList]) (by
      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at *; rw [hosw_get]
      dsimp only [AC02Formula.hasNoXor] at hand1_nx hand2_nx
      simp [tgtList, List.getD, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
        hand1_nx, hand2_nx])
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact horTgt_dep
          · rw [List.mem_singleton] at hf1; subst hf1; exact horTgt_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hor2_get
  obtain ⟨⟨blast, idxFin⟩, hfin_eq, hfin_len, hfin_idx, hfin_get⟩ :=
    ac0BuilderStep b_or2 (.struct idx_or2 [] [.orList tgtList])
      (ac0Struct_isValid _ _ idx_or2 ⟨[], [.orList tgtList, .orList tgtList]⟩ _ _ hor2_get
        (fun _ h => by cases h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf1
          · exact List.mem_cons_self
          · exact hf1)
        (fun _ h => by cases h)
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact htgt_nx))
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_depth_le_iff]
          refine ⟨(fun _ h => by cases h), fun f hf => ?_⟩
          rw [List.mem_singleton] at hf; subst hf; exact horTgt_dep)
      (by dsimp only [AC0FregeStep.sequent]; rw [seq_size_le_of_sum]; dsimp only
          simp only [ac0_sumSize_cons, AC02Formula.size.sumSize]
          dsimp only [maxSz]; omega)
  dsimp only [AC0FregeStep.sequent] at hfin_get
  have hne_blast : blast.steps ≠ [] := by
    dsimp only at hfin_len
    exact List.ne_nil_of_length_pos (by omega)
  have hlast_eq : ac0FregeGet (ac0FregeRun [] blast.steps) (blast.steps.length - 1) =
      some ⟨[], [substAC02 σ (clauseToAC02 (phpInjectivityClause K i₁ i₂ j))]⟩ := by
    rw [htarget_eq]
    have heq : blast.steps.length - 1 = idxFin := by
      dsimp only at hfin_len hfin_idx; omega
    rw [heq]; exact hfin_get
  refine ⟨blast.toDerivation hne_blast hlast_eq, ?_⟩
  have hsz_δ := blast.toDerivation_symbolSize_le hne_blast hlast_eq
  have hrneg_len : b_neg.steps.length ≤ 12 * n := by
    have hnl : negLits.length = 4 * n := by simp [negLits, hc_len]
    dsimp only [b0, AC0FregeBuilder.empty] at hneg_steps
    rw [List.length_nil, Nat.zero_add, hnl] at hneg_steps
    omega
  have hpos1_sub : b_col1.steps.length ≤ b_cut.steps.length + 6 * n + 1 := by
    dsimp only at hcol1_len
    rw [hpos1_len, Nat.sub_zero] at hcol1_len; omega
  have hpos2_sub : b_col2.steps.length ≤ b_sw.steps.length + 6 * n + 1 := by
    dsimp only at hcol2_len
    rw [hpos2_len, Nat.sub_zero] at hcol2_len; omega
  have htot : blast.steps.length ≤ 36 * n + 40 := by
    have h1 : b_cut.steps.length ≤ 12 * n + 4 := by
      rw [hcut_len, hhst_len, horL_len, hhyp_len]; exact Nat.add_le_add_right hrneg_len 4
    have h2 : b_col2.steps.length ≤ b_cut.steps.length + 12 * n + 3 := by
      have hsw' : b_sw.steps.length ≤ b_cut.steps.length + 6 * n + 2 := by
        rw [hsw_len]; exact Nat.add_le_add_right hpos1_sub 1
      omega
    have h3 : blast.steps.length ≤ b_col2.steps.length + 6 := by
      rw [hfin_len, hor2_len, hosw_len, hor1_len, hn2_len, hn1_len]
    omega
  calc
    (blast.toDerivation hne_blast hlast_eq).symbolSize ≤ blast.steps.length * maxSz + 1 := hsz_δ
    _ ≤ (36 * n + 40) * (40 * n + 40) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ htot) 1

/-- **Polynomial-Size `pkFrege` (`FregeRefutation`) Proof of Weak `BPHP_n^{2^{2n}+1}`**
(`propext`, `Quot.sound`):
Substituting the `O(n)`-size conjunction indicators `bphpHoleFormula` into Buss's polynomial-size
`FregeRefutation (phpCNF (2 ^ (2 * n)))` produces an explicit `FregeRefutation (bphpCNF n n M)`
(`M = 2 ^ (2 * n) + 1`, `N = 2 ^ n`) of symbol size polynomial in `N = 2 ^ n`
(specifically `≤ 2 ^ 65 * (n + 2) ^ 2 * (2 ^ (2 * n) + 2) ^ 21`). -/
theorem bphp_pkFrege_poly_refutation (n : Nat) :
    ∃ π : FregeRefutation (bphpCNF n n (2 ^ (2 * n) + 1)),
      π.symbolSize ≤ 2 ^ 65 * (n + 2) ^ 2 * (2 ^ (2 * n) + 2) ^ 21 := by
  let K := 2 ^ (2 * n)
  let M := K + 1
  obtain ⟨π_php, hπ_php⟩ := buss_frege_php_poly_proof K
  let σ := bphpHoleSubst n
  let B := (K * (4 * n + 15) + 40 * n + 40) * (K * (12 * n + 4) + 40 * n + 40) + 1
  have hσ_nox : ∀ v, (σ v).hasNoXor = true := by
    intro v
    dsimp only [σ, bphpHoleSubst]
    exact (bphpHoleFormula_props n (K + 1) _ _).1
  have hσ_dep : ∀ v, (σ v).depth ≤ 1 := by
    intro v
    dsimp only [σ, bphpHoleSubst]
    exact (bphpHoleFormula_props n (K + 1) _ _).2.1
  have hσ_sz : ∀ v, (σ v).size ≤ 4 * n + 1 := by
    intro v
    dsimp only [σ, bphpHoleSubst]
    exact (bphpHoleFormula_props n (K + 1) _ _).2.2
  have hHyp : ∀ c ∈ phpCNF K,
      ∃ δ : AC0FregeDerivation (bphpCNF n n M) 3 ⟨[], [substAC02 σ (clauseToAC02 c)]⟩,
        δ.symbolSize ≤ B := by
    intro c hc
    dsimp only [phpCNF] at hc
    rcases List.mem_append.mp hc with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      obtain ⟨δ, hδ⟩ := bphpTotalityDeriv n i
      exact ⟨δ, hδ⟩
    · obtain ⟨i₁, _, hi₂⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi₂m, hj⟩ := List.mem_flatMap.mp hi₂
      have hi₂lt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂m).2
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
      obtain ⟨δ, hδ⟩ := bphpInjectivityDeriv n hi₂lt j
      refine ⟨δ, le_trans hδ ?_⟩
      have h1 : 36 * n + 40 ≤ K * (4 * n + 15) + 40 * n + 40 := by
        calc 36 * n + 40 ≤ 40 * n + 40 := by omega
          _ ≤ K * (4 * n + 15) + (40 * n + 40) := Nat.le_add_left _ _
          _ = K * (4 * n + 15) + 40 * n + 40 := (Nat.add_assoc _ _ _).symm
      have h2 : 40 * n + 40 ≤ K * (12 * n + 4) + 40 * n + 40 := by
        calc 40 * n + 40 ≤ K * (12 * n + 4) + (40 * n + 40) := Nat.le_add_left _ _
          _ = K * (12 * n + 4) + 40 * n + 40 := (Nat.add_assoc _ _ _).symm
      exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
  obtain ⟨π', hπ'⟩ := ac0Frege_formula_subst σ hσ_nox hσ_dep hσ_sz
    (Nat.le_add_left 1 (4 * n)) hHyp π_php.toAC0Frege
  refine ⟨ac0FregeDerivation_to_frege π', ?_⟩
  have hsz_eq : (ac0FregeDerivation_to_frege π').symbolSize = π'.symbolSize := rfl
  have hmax_le : max (4 * n + 1) B ≤ 2 ^ 16 * (n + 2) ^ 2 * (K + 2) ^ 2 := by
    have h1a : 4 * n + 1 ≤ K * (4 * n + 15) + 40 * n + 40 := by
      calc 4 * n + 1 ≤ 40 * n + 40 := by omega
        _ ≤ K * (4 * n + 15) + (40 * n + 40) := Nat.le_add_left _ _
        _ = K * (4 * n + 15) + 40 * n + 40 := (Nat.add_assoc _ _ _).symm
    have h2a : 1 ≤ K * (12 * n + 4) + 40 * n + 40 := by
      calc 1 ≤ 40 * n + 40 := by omega
        _ ≤ K * (12 * n + 4) + (40 * n + 40) := Nat.le_add_left _ _
        _ = K * (12 * n + 4) + 40 * n + 40 := (Nat.add_assoc _ _ _).symm
    have h1 : 4 * n + 1 ≤ B := by
      calc 4 * n + 1 = (4 * n + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (K * (4 * n + 15) + 40 * n + 40) * (K * (12 * n + 4) + 40 * n + 40) :=
            Nat.mul_le_mul h1a h2a
        _ ≤ B := Nat.le_succ _
    rw [max_eq_right h1]
    have hKpos : K + 1 ≤ K + 2 := Nat.le_succ _
    have hB1 : K * (4 * n + 15) + 40 * n + 40 ≤ 40 * (n + 2) * (K + 2) := by
      have ha : K * (4 * n + 15) ≤ K * (40 * (n + 2)) := Nat.mul_le_mul_left K (by omega)
      have hb : (K + 1) * (40 * (n + 2)) ≤ (K + 2) * (40 * (n + 2)) :=
        Nat.mul_le_mul_right _ hKpos
      have hc : 40 * n + 40 ≤ 40 * (n + 2) := by omega
      calc K * (4 * n + 15) + 40 * n + 40
          = K * (4 * n + 15) + (40 * n + 40) := Nat.add_assoc _ _ _
        _ ≤ K * (40 * (n + 2)) + 40 * (n + 2) := Nat.add_le_add ha hc
        _ = (K + 1) * (40 * (n + 2)) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (K + 2) * (40 * (n + 2)) := hb
        _ = 40 * (n + 2) * (K + 2) := Nat.mul_comm _ _
    have hB2 : K * (12 * n + 4) + 40 * n + 40 ≤ 40 * (n + 2) * (K + 2) := by
      have ha : K * (12 * n + 4) ≤ K * (40 * (n + 2)) := Nat.mul_le_mul_left K (by omega)
      have hb : (K + 1) * (40 * (n + 2)) ≤ (K + 2) * (40 * (n + 2)) :=
        Nat.mul_le_mul_right _ hKpos
      have hc : 40 * n + 40 ≤ 40 * (n + 2) := by omega
      calc K * (12 * n + 4) + 40 * n + 40
          = K * (12 * n + 4) + (40 * n + 40) := Nat.add_assoc _ _ _
        _ ≤ K * (40 * (n + 2)) + 40 * (n + 2) := Nat.add_le_add ha hc
        _ = (K + 1) * (40 * (n + 2)) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (K + 2) * (40 * (n + 2)) := hb
        _ = 40 * (n + 2) * (K + 2) := Nat.mul_comm _ _
    have hBmul := Nat.mul_le_mul hB1 hB2
    have hsq : (40 * (n + 2) * (K + 2)) * (40 * (n + 2) * (K + 2)) =
        1600 * ((n + 2) ^ 2 * (K + 2) ^ 2) := by ring
    rw [hsq] at hBmul
    have hpos1 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (Nat.succ_pos _)
    have hpos2 : 1 ≤ (K + 2) ^ 2 := Nat.one_le_pow 2 (K + 2) (Nat.succ_pos _)
    have hpos : 1 ≤ (n + 2) ^ 2 * (K + 2) ^ 2 := by
      calc 1 = 1 * 1 := rfl
        _ ≤ (n + 2) ^ 2 * (K + 2) ^ 2 := Nat.mul_le_mul hpos1 hpos2
    have h16 : 1600 * ((n + 2) ^ 2 * (K + 2) ^ 2) + 1 ≤
        2 ^ 16 * ((n + 2) ^ 2 * (K + 2) ^ 2) := by
      have hm : 1601 * ((n + 2) ^ 2 * (K + 2) ^ 2) ≤
          2 ^ 16 * ((n + 2) ^ 2 * (K + 2) ^ 2) := Nat.mul_le_mul_right _ (by decide)
      calc 1600 * ((n + 2) ^ 2 * (K + 2) ^ 2) + 1
          ≤ 1600 * ((n + 2) ^ 2 * (K + 2) ^ 2) + (n + 2) ^ 2 * (K + 2) ^ 2 :=
            Nat.add_le_add_left hpos _
        _ = 1601 * ((n + 2) ^ 2 * (K + 2) ^ 2) := by ring
        _ ≤ 2 ^ 16 * ((n + 2) ^ 2 * (K + 2) ^ 2) := hm
    have heq2 : 2 ^ 16 * ((n + 2) ^ 2 * (K + 2) ^ 2) = 2 ^ 16 * (n + 2) ^ 2 * (K + 2) ^ 2 := by
      ring
    calc B = (K * (4 * n + 15) + 40 * n + 40) * (K * (12 * n + 4) + 40 * n + 40) + 1 := rfl
      _ ≤ 1600 * ((n + 2) ^ 2 * (K + 2) ^ 2) + 1 := Nat.add_le_add_right hBmul 1
      _ ≤ 2 ^ 16 * ((n + 2) ^ 2 * (K + 2) ^ 2) := h16
      _ = 2 ^ 16 * (n + 2) ^ 2 * (K + 2) ^ 2 := heq2
  calc
    (ac0FregeDerivation_to_frege π').symbolSize = π'.symbolSize := hsz_eq
    _ ≤ max (4 * n + 1) B * π_php.toAC0Frege.symbolSize := hπ'
    _ = max (4 * n + 1) B * π_php.symbolSize := by rw [FregeDerivation.toAC0Frege_symbolSize]
    _ ≤ (2 ^ 16 * (n + 2) ^ 2 * (K + 2) ^ 2) * (2 ^ 49 * (K + 2) ^ 19) :=
        Nat.mul_le_mul hmax_le hπ_php
    _ = 2 ^ 65 * (n + 2) ^ 2 * (K + 2) ^ 21 := by ring

/-! ## Section 3: Polynomial-Size `Frege`, `EF`, & `ER` Refutations of Weak `BPHP_n^M` -/

private theorem nat_add2_le_pow (n : Nat) : n + 2 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ']
      omega

private theorem bphp_cnf_and_pk_param_bound (n : Nat)
    (π : FregeRefutation (bphpCNF n n (2 ^ (2 * n) + 1)))
    (hπ : π.symbolSize ≤ 2 ^ 65 * (n + 2) ^ 2 * (2 ^ (2 * n) + 2) ^ 21) :
    π.symbolSize + cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) +
        ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2 ≤
      2 ^ (44 * n + 113) := by
  let M := 2 ^ (2 * n) + 1
  have hpow2n : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  have hM_pow : M ≤ 2 ^ (2 * n + 1) := by
    dsimp only [M]
    rw [Nat.pow_succ']
    omega
  have hn2 : n + 2 ≤ 2 ^ (n + 2) := nat_add2_le_pow n
  have hM2 : 2 ^ (2 * n) + 2 ≤ 2 ^ (2 * n + 2) := by
    calc 2 ^ (2 * n) + 2 ≤ 4 * 2 ^ (2 * n) := by omega
      _ = 2 ^ (2 * n + 2) := by rw [Nat.pow_add]; ring
  have hsym_pow : π.symbolSize ≤ 2 ^ (44 * n + 111) := by
    have ha : (n + 2) ^ 2 ≤ 2 ^ (2 * n + 4) := by
      calc (n + 2) ^ 2 ≤ (2 ^ (n + 2)) ^ 2 := Nat.pow_le_pow_left hn2 2
        _ = 2 ^ (2 * n + 4) := by rw [← Nat.pow_mul]; congr 1; omega
    have hb : (2 ^ (2 * n) + 2) ^ 21 ≤ 2 ^ (42 * n + 42) := by
      calc (2 ^ (2 * n) + 2) ^ 21 ≤ (2 ^ (2 * n + 2)) ^ 21 := Nat.pow_le_pow_left hM2 21
        _ = 2 ^ (42 * n + 42) := by rw [← Nat.pow_mul]; congr 1; omega
    calc π.symbolSize ≤ 2 ^ 65 * (n + 2) ^ 2 * (2 ^ (2 * n) + 2) ^ 21 := hπ
      _ ≤ 2 ^ 65 * 2 ^ (2 * n + 4) * 2 ^ (42 * n + 42) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      _ = 2 ^ (44 * n + 111) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hlen_pow : (bphpCNF n n M).length ≤ 2 ^ (6 * n + 2) := by
    calc (bphpCNF n n M).length ≤ M * M * 2 ^ (n + n) := bphpCNF_length_le n n M
      _ ≤ 2 ^ (2 * n + 1) * 2 ^ (2 * n + 1) * 2 ^ (2 * n) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul hM_pow hM_pow) ?_
          rw [← two_mul]
      _ = 2 ^ (6 * n + 2) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hcnf_pow : cnfSize (bphpCNF n n M) ≤ 2 ^ (44 * n + 111) := by
    have hcl : ∀ c ∈ bphpCNF n n M, c.length + 1 ≤ 4 * n + 1 := fun c hc => by
      have hw := bphpCNF_width_le n n M c hc
      omega
    have hcs := cnfSize_le (4 * n + 1) (bphpCNF n n M) hcl
    have hw_pow : 4 * n + 1 ≤ 2 ^ (n + 4) := by
      calc 4 * n + 1 ≤ 4 * (n + 2) := by omega
        _ ≤ 4 * 2 ^ (n + 2) := Nat.mul_le_mul_left 4 hn2
        _ = 2 ^ (n + 4) := by rw [Nat.pow_add]; ring
    have h7 : cnfSize (bphpCNF n n M) ≤ 2 ^ (7 * n + 6) := by
      calc cnfSize (bphpCNF n n M) ≤ (bphpCNF n n M).length * (4 * n + 1) := hcs
        _ ≤ 2 ^ (6 * n + 2) * 2 ^ (n + 4) := Nat.mul_le_mul hlen_pow hw_pow
        _ = 2 ^ (7 * n + 6) := by rw [← Nat.pow_add]; congr 1; omega
    exact le_trans h7 (Nat.pow_le_pow_right (by omega) (by omega))
  have hvar_pow : M * n + M * n ≤ 2 ^ (44 * n + 111) := by
    have hn_pow : n ≤ 2 ^ (n + 2) := le_trans (Nat.le_add_right n 2) hn2
    have h3 : M * n + M * n ≤ 2 ^ (3 * n + 4) := by
      calc M * n + M * n = 2 * M * n := by ring
        _ ≤ 2 * 2 ^ (2 * n + 1) * 2 ^ (n + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM_pow) hn_pow
        _ = 2 ^ 1 * 2 ^ (2 * n + 1) * 2 ^ (n + 2) := by ring
        _ = 2 ^ (3 * n + 4) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
    exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by omega))
  have h2_pow : 2 ≤ 2 ^ (44 * n + 111) :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 44 * n + 111))
  calc π.symbolSize + cnfSize (bphpCNF n n M) + (M * n + M * n) + 2
      ≤ 2 ^ (44 * n + 111) + 2 ^ (44 * n + 111) + 2 ^ (44 * n + 111) + 2 ^ (44 * n + 111) := by omega
    _ = 4 * 2 ^ (44 * n + 111) := by ring
    _ = 2 ^ (44 * n + 113) := by rw [Nat.pow_add]; ring

private theorem bphp_poly_refutation_of_simulates_pk (S : CNFProofSystem)
    (hS : PSimulates S pkFregeSystem) :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : S.Proof (bphpCNF n n (2 ^ (2 * n) + 1)),
      S.size π ≤ c * (2 ^ n) ^ k := by
  obtain ⟨c_s, k_s, hsim⟩ := hS
  refine ⟨c_s * 2 ^ (113 * k_s), 44 * k_s, fun n => ?_⟩
  obtain ⟨π_pk, hpk⟩ := bphp_pkFrege_poly_refutation n
  obtain ⟨π_S, hπ_S⟩ := hsim π_pk
  refine ⟨π_S, le_trans hπ_S ?_⟩
  have hZ := bphp_cnf_and_pk_param_bound n π_pk hpk
  have hpow : (pkFregeSystem.size π_pk + cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) +
      ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2) ^ k_s ≤
      2 ^ (113 * k_s) * (2 ^ n) ^ (44 * k_s) := by
    calc _ ≤ (2 ^ (44 * n + 113)) ^ k_s := Nat.pow_le_pow_left hZ k_s
      _ = 2 ^ ((44 * n + 113) * k_s) := by rw [← Nat.pow_mul]
      _ = 2 ^ (113 * k_s + n * (44 * k_s)) := by congr 1; ring
      _ = 2 ^ (113 * k_s) * 2 ^ (n * (44 * k_s)) := by rw [Nat.pow_add]
      _ = 2 ^ (113 * k_s) * (2 ^ n) ^ (44 * k_s) := by rw [← Nat.pow_mul]
  calc c_s * (pkFregeSystem.size π_pk + cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) +
        ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2) ^ k_s
      ≤ c_s * (2 ^ (113 * k_s) * (2 ^ n) ^ (44 * k_s)) := Nat.mul_le_mul_left c_s hpow
    _ = (c_s * 2 ^ (113 * k_s)) * (2 ^ n) ^ (44 * k_s) := (Nat.mul_assoc _ _ _).symm

/-- **Polynomial-Size Hilbert `Frege` Refutations of Weak `BPHP_n^{2^{2n}+1}`**
(`propext`, `Quot.sound`):
Via `frege_p_simulates_pkFrege`, Hilbert-style `FregeProof` refutes `bphpCNF n n (2 ^ (2 * n) + 1)`
in size polynomial in `N = 2 ^ n`. -/
theorem bphp_frege_poly_refutation :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : FregeProof (bphpCNF n n (2 ^ (2 * n) + 1)),
      π.size ≤ c * (2 ^ n) ^ k :=
  bphp_poly_refutation_of_simulates_pk fregeSystem frege_p_simulates_pkFrege

/-- **Polynomial-Size Extended Frege (`EF`) Refutations of Weak `BPHP_n^{2^{2n}+1}`**
(`propext`, `Quot.sound`):
Via `ef_p_simulates_pkFrege`, Cook–Reckhow symbol-measured `EFProof` (`efSymbolSystem`) refutes
`bphpCNF n n (2 ^ (2 * n) + 1)` in size polynomial in `N = 2 ^ n`. -/
theorem bphp_ef_poly_refutation :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : EFProof (bphpCNF n n (2 ^ (2 * n) + 1)),
      π.symbolSize ≤ c * (2 ^ n) ^ k :=
  bphp_poly_refutation_of_simulates_pk efSymbolSystem ef_p_simulates_pkFrege

/-- **Polynomial-Size Extended Resolution (`ER`) Refutations of Weak `BPHP_n^{2^{2n}+1}`**
(`propext`, `Quot.sound`):
Via `er_p_simulates_pkFrege`, Tseitin Extended Resolution (`erSystem`) refutes
`bphpCNF n n (2 ^ (2 * n) + 1)` in size polynomial in `N = 2 ^ n`. -/
theorem bphp_er_poly_refutation :
    ∃ c k : Nat, ∀ n : Nat, ∃ π : ERProof (bphpCNF n n (2 ^ (2 * n) + 1)),
      π.size ≤ c * (2 ^ n) ^ k :=
  bphp_poly_refutation_of_simulates_pk erSystem er_p_simulates_pkFrege

private theorem steps_len_le_foldl_param {n : Nat} (ss : List (CPStep n)) :
    ss.length ≤ ss.foldl (fun acc s => acc + cpStepParam s + 1) 0 := by
  have go : ∀ (l : List (CPStep n)) (a : Nat),
      a + l.length ≤ l.foldl (fun acc s => acc + cpStepParam s + 1) a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons s rest ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons]
        have h := ih (a + cpStepParam s + 1)
        omega
  simpa using go ss 0

/-- **Cutting Planes (Binary Weights) `p`-Simulates Unary Cutting Planes (`CP*`):**
Every `CPProof` step contributes at least `1` to `cpUnarySize`, so `π.size ≤ cpUnarySize π`. -/
theorem cuttingPlanes_p_simulates_unaryCP :
    PSimulates cuttingPlanesSystem unaryCuttingPlanesSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π, ?_⟩⟩
  rw [Nat.pow_one, Nat.one_mul]
  dsimp only [cuttingPlanesSystem, unaryCuttingPlanesSystem, CPProof.size, cpUnarySize]
  have h := steps_len_le_foldl_param π.steps
  omega

/-- **Hilbert `Frege` `p`-Simulates Unary Cutting Planes (`CP*`):**
Composing `frege_p_simulates_pkFrege` with `frege_p_simulates_cp`. -/
theorem frege_p_simulates_unaryCP :
    PSimulates fregeSystem unaryCuttingPlanesSystem :=
  PSimulates.trans frege_p_simulates_pkFrege frege_p_simulates_cp

/-- **Extended Frege (`EF`) `p`-Simulates Unary Cutting Planes (`CP*`):**
Composing `ef_p_simulates_pkFrege` with `frege_p_simulates_cp`. -/
theorem ef_p_simulates_unaryCP :
    PSimulates efSymbolSystem unaryCuttingPlanesSystem :=
  PSimulates.trans ef_p_simulates_pkFrege frege_p_simulates_cp

/-- **Extended Resolution (`ER`) `p`-Simulates Unary Cutting Planes (`CP*`):**
Composing `er_p_simulates_pkFrege` with `frege_p_simulates_cp`. -/
theorem er_p_simulates_unaryCP :
    PSimulates erSystem unaryCuttingPlanesSystem :=
  PSimulates.trans er_p_simulates_pkFrege frege_p_simulates_cp

/-! ## Section 4: Unconditional `O(log N)`-Width `CP ⊊_p Frege / EF / ER` Separation -/

private theorem sq_add1_le_pow2 {m : Nat} (hm : 5 ≤ m) : m ^ 2 + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h2k : 2 * k + 1 ≤ k ^ 2 := by
        calc 2 * k + 1 ≤ 5 * k := by omega
          _ ≤ k * k := Nat.mul_le_mul_right k hk
          _ = k ^ 2 := (Nat.pow_two k).symm
      calc (k + 1) ^ 2 + 1 = k ^ 2 + 1 + (2 * k + 1) := by ring
        _ ≤ 2 * (k ^ 2 + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

private theorem exists_pow_two_bound (c : Nat) : ∃ e : Nat, c ≤ 2 ^ e := by
  refine ⟨c, ?_⟩
  induction c with
  | zero => decide
  | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ']
      omega

/-- **Unconditional Non-Simulation `CP ≰_p PK-Frege` (`cp_cannot_p_simulate_pkFrege`,
`propext`, `Quot.sound`, `Classical.choice`):**
Cutting Planes cannot polynomially `p`-simulate unrestricted `PK`-Frege on the `4 * n`-width
(`O(log N)`) binary pigeonhole family `bphpCNF n n (2 ^ (2 * n) + 1)`. -/
theorem cp_cannot_p_simulate_pkFrege : ¬ PSimulates cuttingPlanesSystem pkFregeSystem := by
  intro ⟨c_p, k_p, hsim⟩
  obtain ⟨e_p, he_p⟩ := exists_pow_two_bound c_p
  let D := 7 * 114 * k_p + 1
  let m := e_p + D + 10
  let n := 7 * m
  have hm5 : 5 ≤ m := by omega
  have hn70 : 70 ≤ n := by omega
  obtain ⟨π_pk, hpk⟩ := bphp_pkFrege_poly_refutation n
  obtain ⟨π_cp, hcp⟩ := hsim π_pk
  have hlb : 2 ^ (2 ^ (n / 7) - 1) ≤ π_cp.size := bphp_cp_exponential_lower_bound hn70 π_cp
  have hZ := bphp_cnf_and_pk_param_bound n π_pk hpk
  have hdiv7 : n / 7 = m := by omega
  have h114 : 44 * n + 113 ≤ 114 * (n + 1) := by omega
  have hexp_ub : π_cp.size ≤ 2 ^ (e_p + 114 * (n + 1) * k_p) := by
    have hZ' : pkFregeSystem.size π_pk + cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) +
        ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2 ≤ 2 ^ (114 * (n + 1)) :=
      le_trans hZ (Nat.pow_le_pow_right (by omega) h114)
    calc π_cp.size ≤ c_p * (pkFregeSystem.size π_pk + cnfSize (bphpCNF n n (2 ^ (2 * n) + 1)) +
          ((2 ^ (2 * n) + 1) * n + (2 ^ (2 * n) + 1) * n) + 2) ^ k_p := hcp
      _ ≤ 2 ^ e_p * (2 ^ (114 * (n + 1))) ^ k_p :=
          Nat.mul_le_mul he_p (Nat.pow_le_pow_left hZ' k_p)
      _ = 2 ^ e_p * 2 ^ (114 * (n + 1) * k_p) := by rw [← Nat.pow_mul]
      _ = 2 ^ (e_p + 114 * (n + 1) * k_p) := (Nat.pow_add _ _ _).symm
  have hlin : e_p + 114 * (n + 1) * k_p < 2 ^ m - 1 := by
    have hsq := sq_add1_le_pow2 hm5
    have hmul : 114 * (7 * m + 1) * k_p ≤ D * m := by
      have hm1 : 1 ≤ m := by omega
      calc 114 * (7 * m + 1) * k_p
          = (7 * 114 * k_p) * m + 114 * k_p := by ring
        _ ≤ (7 * 114 * k_p) * m + m := by
            refine Nat.add_le_add_left ?_ _
            calc 114 * k_p ≤ 7 * 114 * k_p + 1 := by omega
              _ ≤ e_p + (7 * 114 * k_p + 1) + 10 := by omega
        _ ≤ (7 * 114 * k_p + 1) * m := by
            rw [Nat.add_mul, Nat.one_mul]
    have hlt_sq : e_p + D * m < m ^ 2 := by
      have he_lt : e_p < m := by omega
      have hD_lt : D + 1 < m := by omega
      have hm_pos : 0 < m := by omega
      calc e_p + D * m < m + D * m := Nat.add_lt_add_right he_lt _
        _ = (D + 1) * m := by ring
        _ < m * m := Nat.mul_lt_mul_of_pos_right hD_lt hm_pos
        _ = m ^ 2 := (Nat.pow_two m).symm
    have hn_eq : n = 7 * m := rfl
    rw [hn_eq]
    omega
  rw [hdiv7] at hlb
  have hcontra : 2 ^ (e_p + 114 * (n + 1) * k_p) < 2 ^ (2 ^ m - 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hlin
  omega

/-- **Unconditional Non-Simulation `CP ≰_p Frege`:**
Cutting Planes cannot polynomially `p`-simulate Hilbert-style `Frege`. -/
theorem cp_cannot_p_simulate_frege : ¬ PSimulates cuttingPlanesSystem fregeSystem :=
  fun h => cp_cannot_p_simulate_pkFrege (PSimulates.trans h frege_p_simulates_pkFrege)

/-- **Unconditional Non-Simulation `CP ≰_p EF`:**
Cutting Planes cannot polynomially `p`-simulate symbol-measured Extended Frege (`efSymbolSystem`). -/
theorem cp_cannot_p_simulate_ef : ¬ PSimulates cuttingPlanesSystem efSymbolSystem :=
  fun h => cp_cannot_p_simulate_pkFrege (PSimulates.trans h ef_p_simulates_pkFrege)

/-- **Unconditional Non-Simulation `CP ≰_p ER`:**
Cutting Planes cannot polynomially `p`-simulate Tseitin Extended Resolution (`erSystem`). -/
theorem cp_cannot_p_simulate_er : ¬ PSimulates cuttingPlanesSystem erSystem :=
  fun h => cp_cannot_p_simulate_pkFrege (PSimulates.trans h er_p_simulates_pkFrege)

/-- **Unconditional Non-Simulation `CP* ≰_p PK-Frege`:**
Unary Cutting Planes (`CP*`) cannot polynomially `p`-simulate unrestricted `PK`-Frege. -/
theorem unaryCP_cannot_p_simulate_pkFrege :
    ¬ PSimulates unaryCuttingPlanesSystem pkFregeSystem :=
  fun h => cp_cannot_p_simulate_pkFrege (PSimulates.trans cuttingPlanes_p_simulates_unaryCP h)

/-- **Unconditional Non-Simulation `CP* ≰_p Frege`:**
Unary Cutting Planes (`CP*`) cannot polynomially `p`-simulate Hilbert-style `Frege`. -/
theorem unaryCP_cannot_p_simulate_frege :
    ¬ PSimulates unaryCuttingPlanesSystem fregeSystem :=
  fun h => cp_cannot_p_simulate_frege (PSimulates.trans cuttingPlanes_p_simulates_unaryCP h)

/-- **Unconditional Non-Simulation `CP* ≰_p EF`:**
Unary Cutting Planes (`CP*`) cannot polynomially `p`-simulate Extended Frege (`efSymbolSystem`). -/
theorem unaryCP_cannot_p_simulate_ef :
    ¬ PSimulates unaryCuttingPlanesSystem efSymbolSystem :=
  fun h => cp_cannot_p_simulate_ef (PSimulates.trans cuttingPlanes_p_simulates_unaryCP h)

/-- **Unconditional Non-Simulation `CP* ≰_p ER`:**
Unary Cutting Planes (`CP*`) cannot polynomially `p`-simulate Extended Resolution (`erSystem`). -/
theorem unaryCP_cannot_p_simulate_er :
    ¬ PSimulates unaryCuttingPlanesSystem erSystem :=
  fun h => cp_cannot_p_simulate_er (PSimulates.trans cuttingPlanes_p_simulates_unaryCP h)

/-- **Strict `p`-Separation `CP* ⊊_p PK-Frege`:**
Unrestricted `PK`-Frege strictly `p`-dominates unary Cutting Planes (`CP*`). -/
theorem unaryCP_strictly_p_dominated_by_pkFrege :
    PSimulates pkFregeSystem unaryCuttingPlanesSystem ∧
      ¬ PSimulates unaryCuttingPlanesSystem pkFregeSystem :=
  ⟨frege_p_simulates_cp, unaryCP_cannot_p_simulate_pkFrege⟩

/-- **Strict `p`-Separation `CP* ⊊_p Frege`:**
Hilbert-style `Frege` strictly `p`-dominates unary Cutting Planes (`CP*`). -/
theorem unaryCP_strictly_p_dominated_by_frege :
    PSimulates fregeSystem unaryCuttingPlanesSystem ∧
      ¬ PSimulates unaryCuttingPlanesSystem fregeSystem :=
  ⟨frege_p_simulates_unaryCP, unaryCP_cannot_p_simulate_frege⟩

/-- **Strict `p`-Separation `CP* ⊊_p EF`:**
Symbol-measured Extended Frege (`efSymbolSystem`) strictly `p`-dominates unary Cutting Planes. -/
theorem unaryCP_strictly_p_dominated_by_ef :
    PSimulates efSymbolSystem unaryCuttingPlanesSystem ∧
      ¬ PSimulates unaryCuttingPlanesSystem efSymbolSystem :=
  ⟨ef_p_simulates_unaryCP, unaryCP_cannot_p_simulate_ef⟩

/-- **Strict `p`-Separation `CP* ⊊_p ER`:**
Tseitin Extended Resolution (`erSystem`) strictly `p`-dominates unary Cutting Planes. -/
theorem unaryCP_strictly_p_dominated_by_er :
    PSimulates erSystem unaryCuttingPlanesSystem ∧
      ¬ PSimulates unaryCuttingPlanesSystem erSystem :=
  ⟨er_p_simulates_unaryCP, unaryCP_cannot_p_simulate_er⟩

/-- **Hrubeš–Pudlák (FOCS 2017) `O(log N)`-Width `CP ⊊_p Frege / EF` Separation Synthesis**
(`propext`, `Quot.sound`, `Classical.choice`):
Unifies:
1. Unary `phpCNF N` vs. binary `bphpCNF n n (2 ^ (2 * n) + 1)` Cutting Planes dichotomy;
2. Polynomial `O(poly(2 ^ n))`-size refutations of the `4 * n`-width (`O(log N)`) weak binary
   pigeonhole family in `pkFregeSystem`, `fregeSystem`, `efSymbolSystem`, and `erSystem`;
3. Strict `p`-domination `unaryCuttingPlanesSystem ⊊_p {pkFregeSystem, fregeSystem, efSymbolSystem, erSystem}`;
4. Unconditional non-simulation `cuttingPlanesSystem ≰_p {pkFregeSystem, fregeSystem, efSymbolSystem, erSystem}`. -/
theorem bphp_log_width_cp_vs_frege_ef_separation :
    ((∀ N : Nat,
        (∃ π : CPProof (phpCNF N), π.size ≤ 3 * (N + 1) ^ 3) ∧
        cnfSize (phpCNF N) ≤ 4 * (N + 2) ^ 3 ∧
        ∀ c ∈ phpCNF N, c.length ≤ max N 2) ∧
      (∀ (n : Nat) (_hn : 70 ≤ n) (π : CPProof (bphpCNF n n (2 ^ (2 * n) + 1))),
        2 ^ (2 ^ (n / 7) - 1) ≤ π.size ∧
        (bphpCNF n n (2 ^ (2 * n) + 1)).length ≤ 2 ^ (6 * n + 2) ∧
        ∀ c ∈ bphpCNF n n (2 ^ (2 * n) + 1), c.length ≤ 4 * n)) ∧
    ((∃ c k : Nat, ∀ n : Nat, ∃ π : FregeProof (bphpCNF n n (2 ^ (2 * n) + 1)),
        π.size ≤ c * (2 ^ n) ^ k) ∧
      (∃ c k : Nat, ∀ n : Nat, ∃ π : EFProof (bphpCNF n n (2 ^ (2 * n) + 1)),
        π.symbolSize ≤ c * (2 ^ n) ^ k) ∧
      (∃ c k : Nat, ∀ n : Nat, ∃ π : ERProof (bphpCNF n n (2 ^ (2 * n) + 1)),
        π.size ≤ c * (2 ^ n) ^ k)) ∧
    ((PSimulates pkFregeSystem unaryCuttingPlanesSystem ∧
        ¬ PSimulates unaryCuttingPlanesSystem pkFregeSystem) ∧
      (PSimulates fregeSystem unaryCuttingPlanesSystem ∧
        ¬ PSimulates unaryCuttingPlanesSystem fregeSystem) ∧
      (PSimulates efSymbolSystem unaryCuttingPlanesSystem ∧
        ¬ PSimulates unaryCuttingPlanesSystem efSymbolSystem) ∧
      (PSimulates erSystem unaryCuttingPlanesSystem ∧
        ¬ PSimulates unaryCuttingPlanesSystem erSystem)) ∧
    (¬ PSimulates cuttingPlanesSystem pkFregeSystem ∧
      ¬ PSimulates cuttingPlanesSystem fregeSystem ∧
      ¬ PSimulates cuttingPlanesSystem efSymbolSystem ∧
      ¬ PSimulates cuttingPlanesSystem erSystem) :=
  ⟨cp_unary_poly_vs_binary_exp_php_dichotomy,
    ⟨bphp_frege_poly_refutation, bphp_ef_poly_refutation, bphp_er_poly_refutation⟩,
    ⟨unaryCP_strictly_p_dominated_by_pkFrege,
      unaryCP_strictly_p_dominated_by_frege,
      unaryCP_strictly_p_dominated_by_ef,
      unaryCP_strictly_p_dominated_by_er⟩,
    ⟨cp_cannot_p_simulate_pkFrege,
      cp_cannot_p_simulate_frege,
      cp_cannot_p_simulate_ef,
      cp_cannot_p_simulate_er⟩⟩

end PNP.UnaryVsBinaryPigeonholeDichotomy
