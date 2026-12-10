/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.GKW21UnboundedDepth3ReductionCore
import PNP.FGHK16ExplicitDisperserAndSharpnessTheorem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GKW '21 Depth-3 Bounds, Inline `[PPZ97]`, `F_2` Variety Dispersers, & Fourier Correlation

Formalizes Sections 4.3, 5.1(1), 5.2, and 5.3's Boolean-function applications of Alexander Golovnev,
Alexander S. Kulikov, and R. Ryan Williams (*ITCS 2021*, `arXiv:1811.04828`), with zero external
black-boxes:

1. **Inline `[PPZ97]` Satisfiability Coding Lemma (`Section 1`):** Self-contained proof that every
   `k`-CNF on `n` variables (`k ≥ 1`) has at most `2^{n(1 - 1/k)}` isolated satisfying assignments
   (proved in exact `Nat` form `|Iso(φ)| ^ k ≤ 2 ^ (n * (k - 1))`) via critical clauses,
   prefix-free PPZ encoding, pure-`Nat` Kraft inequality, permutation argmax symmetry, and
   weighted AM-GM (`Real.geom_mean_le_arith_mean_weighted`).
2. **`Lemma 4.6` (`α(k) ≥ 1/k`, Exact `α(2) = 1/2`) & Repaired `Lemma 4.7` (`IP_n` Depth-3
   Bounds + Erratum E5, `Section 2`):**
   - Proves `2 ^ n ≤ (2 * Ψ.length) ^ k` for every `k`-CNF disjunction computing `⊕_n` (`n ≥ 1`),
     derives `α(k) ≥ 1/k`, proves `parityB2Circuit n` computes `parityFn` in `n - 1` gates, and
     combines with `gkw21_theorem_1_1_part1` to determine the exact constant `α(2) = 1/2`.
   - Proves repaired **`Lemma 4.7`**: `2 ^ m ≤ (2 * p) ^ 2` (`s_3^2(IP_{2m}) ≥ 2^{n/4 - 1}`) and
     exact disjoint `2^{m - 1}`-branch `2`-CNF upper bound; `2 ^ m ≤ (2 * p) ^ 3`
     (`s_3^3(IP_{2m}) ≥ 2^{n/6 - 1}`) and exact disjoint `≤ 3^r`-branch `3`-CNF upper bound for
     `n = 4r`.
   - Incorporates both **Erratum E5** fixes & refutations: (a) refutes the un-repaired `2^{k/2}` /
     `2^{k/3}` parity claims via explicit single-CNF witnesses for `⊕_2` and `⊕_3`; (b) verifies
     the repaired `[p_1 = 1] ≡ (x_1 ∧ [x_2 ⊕ x_3 x_4 = 1]) ∨ (¬x_1 ∧ [x_3 x_4 = 1])` identity on
     all 16 inputs and refutes the paper's `= 0` typo at `(true, false, false, false)`.
3. **`F_2` Algebraic Varieties, `Theorem 5.2(1)`, `Lemma 5.3`, & `FGHK16` Contrast (`Section 3`):**
   - Represents `n`-variate degree-`≤ d` multilinear `F_2` polynomials as functions on degree-`≤ d`
     monomials (`F2Poly n d`), converts any size-`≤ 15` `B2Circuit` into a degree-`≤ 16` `F_2`
     polynomial, and proves **`Theorem 5.2(1)`** (both exact `Nat` `2^(39*(n - 1)) ≤ 2^(10*s) *
     s_disp^39` and real `s ≥ 3.9 * (1 - ε) * n - 4`, plus negation WLOG and direct quantitative
     contrast against `FGHK16`'s `3n` frontier).
   - Proves **`Lemma 5.3`**: for `s > 3 * d * m * n^d`, at most a `2^(-(d * m * n^d))` fraction of
     all `2^(2^n)` Boolean functions fail to be `(d, m, s)`-variety dispersers, establishing
     unconditional existence.
4. **`Lemma 5.4` (Correlation → Variety Disperser) & Parseval's Identity (`Section 4`):**
   - Proves **`Lemma 5.4`** via the exact Fourier indicator expansion of `V = {q_1 = ... = q_k = 0}`:
     `Cor(f, d) ≤ ε → f` is a `(d, ∞, ε · 2^n)`-variety disperser.
   - Proves exact integer **Parseval's identity** `∑_S (signedBias f (parityMask S))^2 = 2^(2n)`
     and its consequence `∃ S, corReal f (parityMask S) ≥ 2^{-n/2}`, formally explaining GKW '21's
     Section 5.2 footnote barrier.
-/

namespace PNP.GKW21VarietyDisperserAndIPBoundsTheorem

open PNP.NearMaxCircuitAndLinearBounds
open PNP.GKW21B2CircuitRewiringCore
open PNP.GKW21UnboundedDepth3ReductionCore
open PNP.FGHK16

/-! ### Section 1: Inline `[PPZ97]` Satisfiability Coding Lemma (Zero Black-Boxes) -/

/-- Convert a Boolean assignment `x : Fin n → Bool` into a `Word` of length `n`. -/
def wordOfFin {n : Nat} (x : Fin n → Bool) : Word :=
  List.ofFn x

/-- Length of `wordOfFin x` is `n`. -/
theorem wordOfFin_length {n : Nat} (x : Fin n → Bool) : (wordOfFin x).length = n := by
  simp [wordOfFin]

/-- Coordinate lookup in `wordOfFin x` recovers `x i`. -/
theorem lookup_wordOfFin {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    OracleCircuit.lookup (wordOfFin x) i.val = x i := by
  dsimp only [OracleCircuit.lookup, wordOfFin]
  rw [List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

/-- Flip coordinate `i` of a Boolean assignment `x : Fin n → Bool`. -/
def flipFin {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Flipping coordinate `i` of `x` matches `flipWordBit (wordOfFin x) i.val`. -/
theorem wordOfFin_flipFin {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    wordOfFin (flipFin x i) = flipWordBit (wordOfFin x) i.val := by
  refine List.ext_getElem (by simp [wordOfFin_length, flipWordBit_length]) fun j hj1 hj2 => ?_
  have hj_lt : j < n := by rw [wordOfFin_length] at hj1; exact hj1
  let w1 := wordOfFin (flipFin x i)
  let w2 := flipWordBit (wordOfFin x) i.val
  have h1 : w1[j]'hj1 = OracleCircuit.lookup w1 j := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hj1]; rfl
  have h2 : w2[j]'hj2 = OracleCircuit.lookup w2 j := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hj2]; rfl
  change w1[j]'hj1 = w2[j]'hj2
  rw [h1, h2]
  dsimp only [w1, w2]
  rw [lookup_wordOfFin _ ⟨j, hj_lt⟩,
      lookup_flipWordBit (wordOfFin x) (by rw [wordOfFin_length]; exact i.isLt)]
  dsimp only [flipFin]
  have hlu_j : OracleCircuit.lookup (wordOfFin x) j = x ⟨j, hj_lt⟩ := lookup_wordOfFin x ⟨j, hj_lt⟩
  by_cases hji : j = i.val
  · have hfeq : (⟨j, hj_lt⟩ : Fin n) = i := Fin.ext hji
    subst hfeq
    simp only [↓reduceIte, Function.update_self, hlu_j]
  · have hfne : (⟨j, hj_lt⟩ : Fin n) ≠ i := fun h => hji (congrArg Fin.val h)
    simp only [hji, ↓reduceIte, Function.update_of_ne hfne, hlu_j]

/-- A `k`-CNF `cnf` on `n` variables (`CNFHasWidth cnf n k` drops the clause-count cap). -/
def CNFHasWidth (cnf : B2CNF) (n k : Nat) : Prop :=
  ∀ cl ∈ cnf, cl.length ≤ k ∧ ∀ l ∈ cl, l.var < n

/-- An assignment `x : Fin n → Bool` is an **isolated satisfying assignment** of `cnf` if `cnf`
evaluates to `true` on `x` and to `false` on every Hamming-distance-`1` neighbor `flipFin x i`. -/
def IsIsolatedSat (cnf : B2CNF) (n : Nat) (x : Fin n → Bool) : Prop :=
  cnf.eval (wordOfFin x) = true ∧ ∀ i : Fin n, cnf.eval (wordOfFin (flipFin x i)) = false

/-- The `Finset` of all isolated satisfying assignments of `cnf` on `Fin n → Bool`. -/
noncomputable def isoSatSet (cnf : B2CNF) (n : Nat) : Finset (Fin n → Bool) := by
  classical exact Finset.univ.filter fun x => IsIsolatedSat cnf n x

/-- Set of variable coordinates appearing in a clause `cl` (bounded by `n`). -/
def clauseVarSet (n : Nat) (cl : B2Clause) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => ∃ l ∈ cl, l.var = j.val

/-- Cardinality of `clauseVarSet n cl` is at most `cl.length`. -/
theorem clauseVarSet_card_le (n : Nat) (cl : B2Clause) :
    (clauseVarSet n cl).card ≤ cl.length := by
  -- Map `cl` to `Finset Nat` of `.var` values; `clauseVarSet` injects into it!
  let S : Finset Nat := (cl.map B2Literal.var).toFinset
  have hinj : (clauseVarSet n cl).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) (fun a _ b _ h => Fin.ext h)
    obtain ⟨l, hl_mem, hl_eq⟩ := (Finset.mem_filter.mp hj).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl_mem, hl_eq⟩)
  exact le_trans hinj (le_trans (List.toFinset_card_le _) (by simp))

/-- A clause `cl` is **critical** for `(x, i)` if `cl` is satisfied by `x` and falsified by
`flipFin x i`. -/
def IsCriticalClause (n : Nat) (cl : B2Clause) (x : Fin n → Bool) (i : Fin n) : Prop :=
  cl.eval (wordOfFin x) = true ∧ cl.eval (wordOfFin (flipFin x i)) = false

/-- For every isolated satisfying assignment `x` and coordinate `i`, there is a critical clause
`cl ∈ cnf` whose variable set contains `i` and has cardinality `≤ k`. -/
theorem exists_critical_clause {cnf : B2CNF} {n k : Nat} (hw : CNFHasWidth cnf n k)
    {x : Fin n → Bool} (hiso : IsIsolatedSat cnf n x) (i : Fin n) :
    ∃ cl ∈ cnf, IsCriticalClause n cl x i ∧ i ∈ clauseVarSet n cl ∧
      (clauseVarSet n cl).card ≤ k := by
  have hfl := hiso.2 i
  dsimp only [B2CNF.eval] at hfl
  obtain ⟨cl, hcl_mem, hcl_f⟩ := List.all_eq_false.mp hfl
  have hcl_t : cl.eval (wordOfFin x) = true := List.all_eq_true.mp hiso.1 cl hcl_mem
  have hcl_fl : cl.eval (wordOfFin (flipFin x i)) = false := Bool.eq_false_iff.mpr hcl_f
  obtain ⟨l, hl_mem, hl_t⟩ := List.any_eq_true.mp hcl_t
  have hl_var : l.var = i.val := by
    by_contra hne
    have hl_fl : l.eval (wordOfFin (flipFin x i)) = true := by
      dsimp only [B2Literal.eval]
      rw [wordOfFin_flipFin, lookup_flipWordBit (wordOfFin x) (by rw [wordOfFin_length]; exact i.isLt)]
      simp only [hne, ↓reduceIte]
      exact hl_t
    have : cl.eval (wordOfFin (flipFin x i)) = true := List.any_eq_true.mpr ⟨l, hl_mem, hl_fl⟩
    rw [this] at hcl_fl; cases hcl_fl
  have hi_mem : i ∈ clauseVarSet n cl :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl_mem, hl_var⟩
  exact ⟨cl, hcl_mem, ⟨hcl_t, hcl_fl⟩, hi_mem,
    le_trans (clauseVarSet_card_le n cl) (hw cl hcl_mem).1⟩

/-- If `cl` is critical for `(x, i)` and every literal in `cl` has `var < n`, then every literal
in `cl` with `l.var ≠ i.val` evaluates to `false` on `x`, and every literal with `l.var = i.val`
evaluates to `true` on `x`. -/
theorem critical_clause_literals {n : Nat} {cl : B2Clause} {x : Fin n → Bool} {i : Fin n}
    (hcrit : IsCriticalClause n cl x i) (l : B2Literal) (hl : l ∈ cl) :
    (l.var ≠ i.val → l.eval (wordOfFin x) = false) ∧
    (l.var = i.val → l.eval (wordOfFin (flipFin x i)) = false) := by
  have hall_f := List.any_eq_false.mp hcrit.2 l hl
  have hfl : l.eval (wordOfFin (flipFin x i)) = false := Bool.eq_false_iff.mpr hall_f
  constructor
  · intro hne
    dsimp only [B2Literal.eval] at hfl ⊢
    rw [wordOfFin_flipFin, lookup_flipWordBit (wordOfFin x) (by rw [wordOfFin_length]; exact i.isLt)] at hfl
    simp only [hne, ↓reduceIte] at hfl
    exact hfl
  · intro _; exact hfl

/-- Under permutation `π : Equiv.Perm (Fin n)`, coordinate `i` is **PPZ-forced** for `x` in `cnf`
if some clause `cl ∈ cnf` is critical for `(x, i)` and places `i` last among all variables in `cl`
under `π` (i.e., `∀ j ∈ clauseVarSet n cl, π j ≤ π i`). -/
def IsPPZForced (cnf : B2CNF) (n : Nat) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    Prop :=
  ∃ cl ∈ cnf, IsCriticalClause n cl x i ∧ ∀ j ∈ clauseVarSet n cl, π j ≤ π i

/-- `Finset` of PPZ-forced coordinates of `x` under permutation `π`. -/
noncomputable def ppzForcedSet (cnf : B2CNF) (n : Nat) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => IsPPZForced cnf n π x i

/-- PPZ encoding of `x : Fin n → Bool` under permutation `π`: emits `x (π.symm t)` for each
position `t = 0, ..., n - 1` whose coordinate `π.symm t` is NOT PPZ-forced. -/
noncomputable def ppzEncode (cnf : B2CNF) (n : Nat) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) : List Bool := by
  classical
  exact ((List.finRange n).filter fun t => decide (π.symm t ∉ ppzForcedSet cnf n π x)).map
    fun t => x (π.symm t)

/-- Length of `ppzEncode cnf n π x` is exactly `n - (ppzForcedSet cnf n π x).card`. -/
theorem ppzEncode_length (cnf : B2CNF) (n : Nat) (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (ppzEncode cnf n π x).length + (ppzForcedSet cnf n π x).card = n := by
  classical
  dsimp only [ppzEncode]
  rw [List.length_map]
  have hnd : ((List.finRange n).filter fun t =>
      decide (π.symm t ∉ ppzForcedSet cnf n π x)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  have hlen : ((List.finRange n).filter fun t =>
      decide (π.symm t ∉ ppzForcedSet cnf n π x)).length =
      (Finset.univ.filter fun t : Fin n => π.symm t ∉ ppzForcedSet cnf n π x).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext t; simp
  rw [hlen]
  have hbij : (Finset.univ.filter fun t : Fin n => π.symm t ∉ ppzForcedSet cnf n π x).card =
      (Finset.univ.filter fun i : Fin n => i ∉ ppzForcedSet cnf n π x).card := by
    refine Finset.card_bij (fun t _ => π.symm t) (fun t ht => ?_) (fun a _ b _ h => π.symm.injective h)
      (fun i hi => ⟨π i, by simpa using hi, by simp⟩)
    simpa using ht
  rw [hbij]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i ∉ ppzForcedSet cnf n π x)
      (ppzForcedSet cnf n π x) := by
    rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp h1).2 h2
  have hun : (Finset.univ.filter fun i : Fin n => i ∉ ppzForcedSet cnf n π x) ∪
      ppzForcedSet cnf n π x = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' _
  rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]

/-- Two distinct isolated satisfying assignments `x ≠ y` have prefix-incomparable PPZ encodings:
neither `ppzEncode cnf n π x` is a prefix of `ppzEncode cnf n π y`. -/
theorem ppzEncode_not_prefix {cnf : B2CNF} {n k : Nat} (hw : CNFHasWidth cnf n k)
    (π : Equiv.Perm (Fin n)) {x y : Fin n → Bool}
    (hx : IsIsolatedSat cnf n x) (hy : IsIsolatedSat cnf n y) (hne : x ≠ y) :
    ¬ (ppzEncode cnf n π x <+: ppzEncode cnf n π y) := by
  classical
  -- Find the FIRST position `t0` in `0 .. n - 1` where `x (π.symm t0) ≠ y (π.symm t0)`.
  have hex : ∃ m : Nat, ∃ hm : m < n, x (π.symm ⟨m, hm⟩) ≠ y (π.symm ⟨m, hm⟩) := by
    by_contra hno
    push Not at hno
    apply hne; funext i
    have := hno (π i).val (π i).isLt
    simpa using this
  let m0 := Nat.find hex
  obtain ⟨hm0, hdiff0⟩ := Nat.find_spec hex
  let t0 : Fin n := ⟨m0, hm0⟩
  let i0 : Fin n := π.symm t0
  have hagree : ∀ t : Fin n, t.val < m0 → x (π.symm t) = y (π.symm t) := by
    intro t ht
    by_contra hd
    exact Nat.find_min hex ht ⟨t.isLt, hd⟩
  -- Claim A: `i0` is NOT forced for `x` AND NOT forced for `y`!
  have hnot_forced : ∀ (a b : Fin n → Bool),
      cnf.eval (wordOfFin b) = true →
      (∀ t : Fin n, t.val < m0 → a (π.symm t) = b (π.symm t)) →
      a i0 ≠ b i0 → i0 ∉ ppzForcedSet cnf n π a := by
    intro a b hb_sat hag hne0 hmem
    obtain ⟨cl, hcl_mem, hcrit, hlast⟩ := (Finset.mem_filter.mp hmem).2
    -- Show `cl.eval (wordOfFin b) = false`, contradicting `hb_sat`!
    have hcl_f : cl.eval (wordOfFin b) = false := by
      dsimp only [B2Clause.eval]
      rw [List.any_eq_false]
      intro l hl_mem
      have hl_lt : l.var < n := (hw cl hcl_mem).2 l hl_mem
      let j : Fin n := ⟨l.var, hl_lt⟩
      have hj_mem : j ∈ clauseVarSet n cl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl_mem, rfl⟩
      have hle_pi : π j ≤ π i0 := hlast j hj_mem
      have hcrit_l := critical_clause_literals hcrit l hl_mem
      by_cases hjeq : j = i0
      · have hbe : b i0 = !(a i0) := by
          cases ha : a i0 <;> cases hb : b i0 <;> simp_all
        have hf := hcrit_l.2 (congrArg Fin.val hjeq)
        dsimp only [B2Literal.eval] at hf ⊢
        have hl_eq : l.var = i0.val := congrArg Fin.val hjeq
        rw [hl_eq, lookup_wordOfFin b i0, hbe]
        rw [hl_eq, lookup_wordOfFin (flipFin a i0) i0] at hf
        simpa [flipFin] using hf
      · have hlt_m0 : (π j).val < m0 := by
          have hne_pi : π j ≠ π i0 := fun h => hjeq (π.injective h)
          have hpi0 : π i0 = t0 := π.apply_symm_apply t0
          have hval_le : (π j).val ≤ (π i0).val := hle_pi
          have hval_ne : (π j).val ≠ (π i0).val := fun h => hne_pi (Fin.ext h)
          rw [hpi0] at hval_le hval_ne
          dsimp only [t0] at hval_le hval_ne
          omega
        have hba : b j = a j := by
          have := hag (π j) hlt_m0
          simpa using this.symm
        have hf := hcrit_l.1 (fun h => hjeq (Fin.ext h))
        dsimp only [B2Literal.eval] at hf ⊢
        have : OracleCircuit.lookup (wordOfFin b) l.var = OracleCircuit.lookup (wordOfFin a) l.var := by
          change OracleCircuit.lookup (wordOfFin b) j.val = OracleCircuit.lookup (wordOfFin a) j.val
          rw [lookup_wordOfFin, lookup_wordOfFin, hba]
        rw [this, hf]; decide
    have hcl_t := List.all_eq_true.mp hb_sat cl hcl_mem
    rw [hcl_f] at hcl_t; cases hcl_t
  have hnf_x : i0 ∉ ppzForcedSet cnf n π x := hnot_forced x y hy.1 hagree hdiff0
  have hnf_y : i0 ∉ ppzForcedSet cnf n π y :=
    hnot_forced y x hx.1 (fun t ht => (hagree t ht).symm) (Ne.symm hdiff0)
  -- Claim B: for every `t < t0`, `π.symm t ∈ ppzForcedSet x ↔ π.symm t ∈ ppzForcedSet y`!
  have hforced_eq : ∀ t : Fin n, t.val < m0 →
      (π.symm t ∈ ppzForcedSet cnf n π x ↔ π.symm t ∈ ppzForcedSet cnf n π y) := by
    have hone : ∀ (a b : Fin n → Bool) (t : Fin n), t.val < m0 →
        (∀ u : Fin n, u.val < m0 → a (π.symm u) = b (π.symm u)) →
        π.symm t ∈ ppzForcedSet cnf n π a → π.symm t ∈ ppzForcedSet cnf n π b := by
      intro a b t ht hag hmem
      obtain ⟨cl, hcl_mem, hcrit, hlast⟩ := (Finset.mem_filter.mp hmem).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, cl, hcl_mem, ⟨?_, ?_⟩, hlast⟩
      · -- Every literal of `cl` has variable `j` with `π j ≤ t < m0`, so `a j = b j`!
        have heq_cl : cl.eval (wordOfFin b) = cl.eval (wordOfFin a) := by
          dsimp only [B2Clause.eval]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          refine exists_congr fun l => and_congr_right fun hl_mem => ?_
          have hl_lt : l.var < n := (hw cl hcl_mem).2 l hl_mem
          let j : Fin n := ⟨l.var, hl_lt⟩
          have hj_le : (π j).val ≤ t.val := by
            have := hlast j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl_mem, rfl⟩)
            simpa using this
          have hba : b j = a j := by
            have := hag (π j) (by omega)
            simpa using this.symm
          have hval : l.eval (wordOfFin b) = l.eval (wordOfFin a) := by
            dsimp only [B2Literal.eval]
            change xor (OracleCircuit.lookup (wordOfFin b) j.val) l.neg =
              xor (OracleCircuit.lookup (wordOfFin a) j.val) l.neg
            rw [lookup_wordOfFin, lookup_wordOfFin, hba]
          rw [hval]
        rw [heq_cl]; exact hcrit.1
      · have heq_fl : cl.eval (wordOfFin (flipFin b (π.symm t))) =
            cl.eval (wordOfFin (flipFin a (π.symm t))) := by
          dsimp only [B2Clause.eval]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          refine exists_congr fun l => and_congr_right fun hl_mem => ?_
          have hl_lt : l.var < n := (hw cl hcl_mem).2 l hl_mem
          let j : Fin n := ⟨l.var, hl_lt⟩
          have hj_le : (π j).val ≤ t.val := by
            have := hlast j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl_mem, rfl⟩)
            simpa using this
          have hba : b j = a j := by
            have := hag (π j) (by omega)
            simpa using this.symm
          have hval : l.eval (wordOfFin (flipFin b (π.symm t))) =
              l.eval (wordOfFin (flipFin a (π.symm t))) := by
            dsimp only [B2Literal.eval]
            change xor (OracleCircuit.lookup (wordOfFin (flipFin b (π.symm t))) j.val) l.neg =
              xor (OracleCircuit.lookup (wordOfFin (flipFin a (π.symm t))) j.val) l.neg
            rw [lookup_wordOfFin, lookup_wordOfFin]
            dsimp only [flipFin]
            by_cases hjeq : j = π.symm t
            · rw [← hjeq]; simp [hba]
            · simp [Function.update_of_ne hjeq, hba]
          rw [hval]
        rw [heq_fl]; exact hcrit.2
    intro t ht
    exact ⟨hone x y t ht hagree, hone y x t ht fun u hu => (hagree u hu).symm⟩
  -- Split `List.finRange n = pfx ++ t0 :: sfx` where every `t ∈ pfx` has `t.val < m0`!
  have hsplit : List.finRange n =
      (List.finRange n).take m0 ++ t0 :: (List.finRange n).drop (m0 + 1) := by
    let fr := List.finRange n
    have h1 := List.take_append_drop m0 fr
    have hlt : m0 < fr.length := by rw [List.length_finRange]; exact hm0
    rw [List.drop_eq_getElem_cons hlt] at h1
    have hg : fr[m0]'hlt = t0 := by simp [fr, t0]
    rw [hg] at h1
    exact h1.symm
  let pfx := (List.finRange n).take m0
  let sfx := (List.finRange n).drop (m0 + 1)
  have hpfx_lt : ∀ t ∈ pfx, t.val < m0 := by
    intro t ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
    have hidx_m0 : idx < m0 := by dsimp only [pfx] at hidx; rw [List.length_take] at hidx; omega
    let fr := List.finRange n
    have hidx_fr : idx < fr.length := by rw [List.length_finRange]; omega
    have hget : pfx[idx]'hidx = fr[idx]'hidx_fr := List.getElem_take
    rw [hget]; simp [fr, hidx_m0]
  have hpfx_eq :
      (pfx.filter fun t => decide (π.symm t ∉ ppzForcedSet cnf n π x)).map (fun t => x (π.symm t)) =
      (pfx.filter fun t => decide (π.symm t ∉ ppzForcedSet cnf n π y)).map (fun t => y (π.symm t)) := by
    have hfilt : pfx.filter (fun t => decide (π.symm t ∉ ppzForcedSet cnf n π x)) =
        pfx.filter (fun t => decide (π.symm t ∉ ppzForcedSet cnf n π y)) := by
      refine List.filter_congr fun t ht => ?_
      simp only [decide_eq_decide]
      exact not_congr (hforced_eq t (hpfx_lt t ht))
    rw [hfilt]
    refine List.map_congr_left fun t ht => hagree t (hpfx_lt t (List.mem_of_mem_filter ht))
  -- Now compare `ppzEncode x` and `ppzEncode y` at the `t0` bit!
  intro hpref
  dsimp only [ppzEncode] at hpref
  rw [hsplit] at hpref
  change ((pfx ++ t0 :: sfx).filter fun t => decide (π.symm t ∉ ppzForcedSet cnf n π x)).map
      (fun t => x (π.symm t)) <+:
    ((pfx ++ t0 :: sfx).filter fun t => decide (π.symm t ∉ ppzForcedSet cnf n π y)).map
      (fun t => y (π.symm t)) at hpref
  have hdec_x : decide (i0 ∉ ppzForcedSet cnf n π x) = true := decide_eq_true hnf_x
  have hdec_y : decide (i0 ∉ ppzForcedSet cnf n π y) = true := decide_eq_true hnf_y
  change decide (π.symm t0 ∉ ppzForcedSet cnf n π x) = true at hdec_x
  change decide (π.symm t0 ∉ ppzForcedSet cnf n π y) = true at hdec_y
  rw [List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
      hdec_x, hdec_y] at hpref
  simp only [↓reduceIte, List.map_append, List.map_cons] at hpref
  rw [hpfx_eq] at hpref
  have hstrip : ∀ (u v₁ v₂ : List Bool), u ++ v₁ <+: u ++ v₂ → v₁ <+: v₂ := by
    intro u
    induction u with
    | nil => intro _ _ h; exact h
    | cons c cs ih =>
        intro _ _ ⟨t, ht⟩
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ih _ _ ⟨t, ht.2⟩
  obtain ⟨tail, htail⟩ := hstrip _ _ _ hpref
  simp only [List.cons_append, List.cons.injEq] at htail
  exact hdiff0 htail.1

/-- **Pure-`Nat` Kraft Inequality for Prefix-Free Binary Codes:**
If a `Nodup` list `L` of binary strings of length `≤ n` is pairwise prefix-free, then
`(L.map fun w => 2 ^ (n - w.length)).sum ≤ 2 ^ n`. -/
theorem nat_kraft_prefix_free :
    ∀ (n : Nat) (L : List (List Bool)),
      (∀ w ∈ L, w.length ≤ n) →
      L.Pairwise (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) →
      (L.map fun w => 2 ^ (n - w.length)).sum ≤ 2 ^ n
  | 0, L, hlen, hpf => by
      cases L with
      | nil => simp
      | cons w rest =>
          cases rest with
          | nil =>
              simp
          | cons w2 _ =>
              have hw1 : w = [] := List.eq_nil_of_length_eq_zero (by have := hlen w List.mem_cons_self; omega)
              have hw2 : w2 = [] := List.eq_nil_of_length_eq_zero
                (by have := hlen w2 (List.mem_cons_of_mem w List.mem_cons_self); omega)
              have hnp := (List.pairwise_cons.mp hpf).1 w2 List.mem_cons_self
              rw [hw1, hw2] at hnp
              exact absurd List.nil_prefix hnp.1
  | n + 1, L, hlen, hpf => by
      by_cases hnil : [] ∈ L
      · -- If `[] ∈ L`, then since `[]` is a prefix of every list, `L` can have length at most `1`!
        have hsing : L = [[]] := by
          cases L with
          | nil => cases hnil
          | cons w rest =>
              cases rest with
              | nil => rw [List.mem_singleton.mp hnil]
              | cons w2 rest2 =>
                  rcases List.mem_cons.mp hnil with rfl | hmem
                  · exact absurd List.nil_prefix ((List.pairwise_cons.mp hpf).1 w2 List.mem_cons_self).1
                  · exact absurd List.nil_prefix ((List.pairwise_cons.mp hpf).1 [] hmem).2
        rw [hsing]; simp
      · -- Split `L` into tails of words starting with `false` (`L0`) and with `true` (`L1`)!
        let L0 := L.filterMap fun w => match w with | false :: t => some t | _ => none
        let L1 := L.filterMap fun w => match w with | true :: t => some t | _ => none
        have hlen0 : ∀ t ∈ L0, t.length ≤ n := by
          intro t ht
          obtain ⟨w, hw_mem, hw_eq⟩ := List.mem_filterMap.mp ht
          cases w with
          | nil => cases hw_eq
          | cons b tl =>
              cases b <;> simp at hw_eq
              subst hw_eq
              have := hlen (false :: tl) hw_mem; simp at this; omega
        have hlen1 : ∀ t ∈ L1, t.length ≤ n := by
          intro t ht
          obtain ⟨w, hw_mem, hw_eq⟩ := List.mem_filterMap.mp ht
          cases w with
          | nil => cases hw_eq
          | cons b tl =>
              cases b <;> simp at hw_eq
              subst hw_eq
              have := hlen (true :: tl) hw_mem; simp at this; omega
        have hpf_fm : ∀ (b0 : Bool) (xs : List (List Bool)),
            xs.Pairwise (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) →
            (xs.filterMap fun w => match w with | b :: t => if b = b0 then some t else none | [] => none).Pairwise
              (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) := by
          intro b0 xs hpx
          induction xs with
          | nil => simp
          | cons w ws ih =>
              obtain ⟨hw_ws, hws⟩ := List.pairwise_cons.mp hpx
              cases w with
              | nil => simpa using ih hws
              | cons b tl =>
                  by_cases hb : b = b0
                  · subst hb
                    simp only [List.filterMap_cons, ↓reduceIte, List.pairwise_cons]
                    refine ⟨fun t' ht' => ?_, ih hws⟩
                    obtain ⟨w', hw'_mem, hw'_eq⟩ := List.mem_filterMap.mp ht'
                    cases w' with
                    | nil => cases hw'_eq
                    | cons b' tl' =>
                        by_cases hb' : b' = b
                        · simp only [hb', ↓reduceIte, Option.some.injEq] at hw'_eq
                          subst hw'_eq
                          have hnp := hw_ws (b' :: tl') hw'_mem
                          rw [hb'] at hnp
                          exact ⟨fun h => hnp.1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩),
                            fun h => hnp.2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)⟩
                        · simp only [hb', ↓reduceIte] at hw'_eq
                          cases hw'_eq
                  · simp only [List.filterMap_cons, hb, ↓reduceIte]
                    exact ih hws
        have hpf0 : L0.Pairwise (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) := by
          have heq0 : L0 = L.filterMap (fun w => match w with
              | b :: t => if b = false then some t else none | [] => none) := by
            dsimp only [L0]; congr 1; funext w
            cases w with | nil => rfl | cons b t => cases b <;> rfl
          rw [heq0]; exact hpf_fm false L hpf
        have hpf1 : L1.Pairwise (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) := by
          have heq1 : L1 = L.filterMap (fun w => match w with
              | b :: t => if b = true then some t else none | [] => none) := by
            dsimp only [L1]; congr 1; funext w
            cases w with | nil => rfl | cons b t => cases b <;> rfl
          rw [heq1]; exact hpf_fm true L hpf
        have hsum_split : ∀ (xs : List (List Bool)), [] ∉ xs →
            (xs.map fun w => 2 ^ (n + 1 - w.length)).sum =
            ((xs.filterMap fun w => match w with | false :: t => some t | _ => none).map
                fun t => 2 ^ (n - t.length)).sum +
            ((xs.filterMap fun w => match w with | true :: t => some t | _ => none).map
                fun t => 2 ^ (n - t.length)).sum := by
          intro xs hne
          induction xs with
          | nil => simp
          | cons w ws ih =>
              have hws_ne : [] ∉ ws := fun h => hne (List.mem_cons_of_mem w h)
              cases w with
              | nil => exact absurd List.mem_cons_self hne
              | cons b tl =>
                  cases b <;> simp [ih hws_ne] <;> omega
        rw [hsum_split L hnil]
        have h0 := nat_kraft_prefix_free n L0 hlen0 hpf0
        have h1 := nat_kraft_prefix_free n L1 hlen1 hpf1
        dsimp only [L0, L1] at h0 h1
        rw [Nat.pow_succ]; omega

/-- Kraft bound applied to `isoSatSet cnf n` under a fixed permutation `π`:
`∑ x ∈ isoSatSet cnf n, 2 ^ (ppzForcedSet cnf n π x).card ≤ 2 ^ n`. -/
theorem ppz_kraft_sum_le {cnf : B2CNF} {n k : Nat} (hw : CNFHasWidth cnf n k)
    (π : Equiv.Perm (Fin n)) :
    ∑ x ∈ isoSatSet cnf n, 2 ^ (ppzForcedSet cnf n π x).card ≤ 2 ^ n := by
  classical
  let xs := (isoSatSet cnf n).toList
  have hnd : xs.Nodup := Finset.nodup_toList _
  have hxs_iso : ∀ x ∈ xs, IsIsolatedSat cnf n x := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  let L := xs.map (ppzEncode cnf n π)
  have hlen : ∀ w ∈ L, w.length ≤ n := by
    intro w hw_mem
    rcases List.mem_map.mp hw_mem with ⟨x, _, rfl⟩
    have := ppzEncode_length cnf n π x; omega
  have hpf : L.Pairwise (fun u v => ¬ (u <+: v) ∧ ¬ (v <+: u)) := by
    dsimp only [L]
    rw [List.pairwise_map]
    have haux : ∀ (ys : List (Fin n → Bool)), ys.Nodup → (∀ x ∈ ys, IsIsolatedSat cnf n x) →
        ys.Pairwise (fun x y => ¬ (ppzEncode cnf n π x <+: ppzEncode cnf n π y) ∧
          ¬ (ppzEncode cnf n π y <+: ppzEncode cnf n π x)) := by
      intro ys
      induction ys with
      | nil => intro _ _; simp
      | cons a as ih =>
          intro hnda has
          obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnda
          rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih hnd_as (fun y hy => has y (List.mem_cons_of_mem a hy))⟩
          have hne : a ≠ b := fun h => ha_not (h ▸ hb)
          exact ⟨ppzEncode_not_prefix hw π (has a List.mem_cons_self)
              (has b (List.mem_cons_of_mem a hb)) hne,
            ppzEncode_not_prefix hw π (has b (List.mem_cons_of_mem a hb))
              (has a List.mem_cons_self) hne.symm⟩
    exact haux xs hnd hxs_iso
  have hkraft := nat_kraft_prefix_free n L hlen hpf
  have hsum_eq : (L.map fun w => 2 ^ (n - w.length)).sum =
      ∑ x ∈ isoSatSet cnf n, 2 ^ (ppzForcedSet cnf n π x).card := by
    dsimp only [L]
    rw [List.map_map]
    have hlist_eq : xs.map ((fun w => 2 ^ (n - w.length)) ∘ ppzEncode cnf n π) =
        xs.map (fun x => 2 ^ (ppzForcedSet cnf n π x).card) := by
      refine List.map_congr_left fun x _ => ?_
      dsimp only [Function.comp_def]
      have := ppzEncode_length cnf n π x
      congr 1; omega
    rw [hlist_eq]
    change ((xs : Multiset (Fin n → Bool)).map (fun x => 2 ^ (ppzForcedSet cnf n π x).card)).sum = _
    rw [Finset.coe_toList]; rfl
  rw [← hsum_eq]; exact hkraft

/-- Permutation argmax symmetry: for any nonempty subset `S : Finset (Fin n)` and any `i ∈ S`,
the number of permutations `π : Equiv.Perm (Fin n)` placing `i` last in `S` satisfies
`S.card * |{π | ∀ j ∈ S, π j ≤ π i}| = n!`. -/
theorem perm_argmax_symmetry {n : Nat} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    S.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j ∈ S, π j ≤ π i).card =
      Nat.factorial n := by
  classical
  -- Partition `Equiv.Perm (Fin n)` by the unique element `s ∈ S` maximizing `π s`!
  let F : Fin n → Finset (Equiv.Perm (Fin n)) := fun s =>
    Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j ∈ S, π j ≤ π s
  -- Every `F s` (`s ∈ S`) has the SAME cardinality as `F i`, via right-composition with `Equiv.swap s i`!
  have hcard_eq : ∀ s ∈ S, (F s).card = (F i).card := by
    intro s hs
    let sw : Equiv.Perm (Fin n) := Equiv.swap s i
    refine Finset.card_bij (fun π _ => π * sw) ?_ ?_ ?_
    · intro π hπ
      have hmax := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      change π (sw j) ≤ π (sw i)
      have hswi : sw i = s := Equiv.swap_apply_right s i
      rw [hswi]
      have hswj_mem : sw j ∈ S := by
        by_cases h1 : j = s
        · subst h1; simpa [sw] using hi
        · by_cases h2 : j = i
          · subst h2; simpa [sw] using hs
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
      exact hmax (sw j) hswj_mem
    · intro p1 _ p2 _ h; exact mul_right_cancel h
    · intro σ hσ
      have hmax := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, by
        simp [mul_assoc, sw]⟩
      change σ (sw j) ≤ σ (sw s)
      have hsws : sw s = i := Equiv.swap_apply_left s i
      rw [hsws]
      have hswj_mem : sw j ∈ S := by
        by_cases h1 : j = s
        · subst h1; simpa [sw] using hi
        · by_cases h2 : j = i
          · subst h2; simpa [sw] using hs
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
      exact hmax (sw j) hswj_mem
  -- The fibers `F s` (`s ∈ S`) are pairwise disjoint and cover `Finset.univ`!
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) F := by
    intro s₁ _ s₂ _ hne
    change Disjoint (F s₁) (F s₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hle1 := (Finset.mem_filter.mp h1).2 s₂ ‹s₂ ∈ S›
    have hle2 := (Finset.mem_filter.mp h2).2 s₁ ‹s₁ ∈ S›
    exact hne (π.injective (le_antisymm hle2 hle1))
  have hcover : S.biUnion F = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hne : S.Nonempty := ⟨i, hi⟩
    obtain ⟨s, hs, hmax⟩ := S.exists_max_image π hne
    exact ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩⟩
  have htot : (S.biUnion F).card = Nat.factorial n := by
    rw [hcover, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.card_biUnion hdisj] at htot
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at htot
  exact htot

/-- **Inline `[PPZ97]` Satisfiability Coding Lemma (Paturi–Pudlák–Zane 1997, Zero Black-Boxes):**
For every `k ≥ 1` and every `k`-CNF `cnf` on `n` variables, the number of isolated satisfying
assignments satisfies `|isoSatSet cnf n| ^ k ≤ 2 ^ (n * (k - 1))`. -/
theorem ppz97_satisfiability_coding_lemma {cnf : B2CNF} {n k : Nat}
    (hk : 1 ≤ k) (hw : CNFHasWidth cnf n k) :
    (isoSatSet cnf n).card ^ k ≤ 2 ^ (n * (k - 1)) := by
  classical
  -- Step 1: For each `x ∈ isoSatSet cnf n`, `n * n! ≤ k * ∑ π, (ppzForcedSet cnf n π x).card`.
  have hsum_forced : ∀ x ∈ isoSatSet cnf n,
      n * Nat.factorial n ≤ k * ∑ π : Equiv.Perm (Fin n), (ppzForcedSet cnf n π x).card := by
    intro x hx
    have hiso := (Finset.mem_filter.mp hx).2
    -- Swap sums: `∑ π, |ppzForcedSet π x| = ∑ i, |{π | i ∈ ppzForcedSet π x}|`.
    have hswap : ∑ π : Equiv.Perm (Fin n), (ppzForcedSet cnf n π x).card =
        ∑ i : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          i ∈ ppzForcedSet cnf n π x).card := by
      have h1 : ∀ π : Equiv.Perm (Fin n), (ppzForcedSet cnf n π x).card =
          ∑ i : Fin n, if i ∈ ppzForcedSet cnf n π x then (1 : Nat) else 0 := fun π => by
        rw [← Finset.card_filter]
        congr 1; ext i; simp
      simp_rw [h1, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ i : Fin n, Nat.factorial n ≤
        k * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => i ∈ ppzForcedSet cnf n π x).card := by
      intro i
      obtain ⟨cl, hcl_mem, hcrit, hi_mem, hcard_le⟩ := exists_critical_clause hw hiso i
      have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            ∀ j ∈ clauseVarSet n cl, π j ≤ π i) ⊆
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => i ∈ ppzForcedSet cnf n π x) := by
        intro π hπ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cl, hcl_mem, hcrit, (Finset.mem_filter.mp hπ).2⟩⟩
      have hcle := Finset.card_le_card hsub
      have hsym := perm_argmax_symmetry hi_mem
      calc Nat.factorial n
          = (clauseVarSet n cl).card *
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j ∈ clauseVarSet n cl, π j ≤ π i).card :=
            hsym.symm
        _ ≤ k * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => i ∈ ppzForcedSet cnf n π x).card :=
            Nat.mul_le_mul hcard_le hcle
    calc n * Nat.factorial n
        = ∑ _i : Fin n, Nat.factorial n := by simp
      _ ≤ ∑ i : Fin n, k * (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            i ∈ ppzForcedSet cnf n π x).card := Finset.sum_le_sum fun i _ => hterm i
  -- Step 2: Weighted AM-GM over `π ∈ Equiv.Perm (Fin n)` gives `2^{n/k} ≤ avg_π 2^{|Forced|}`!
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hamgm : ∀ x ∈ isoSatSet cnf n,
      (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤
        (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ (ppzForcedSet cnf n π x).card := by
    intro x hx
    let w : Equiv.Perm (Fin n) → ℝ := fun _ => (Nat.factorial n : ℝ)⁻¹
    let f : Equiv.Perm (Fin n) → ℝ := fun π => (2 : ℝ) ^ (ppzForcedSet cnf n π x).card
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w f
      (fun _ _ => by dsimp only [w]; positivity)
      (by dsimp only [w]; rw [Finset.sum_const, hperm_card, nsmul_eq_mul, mul_inv_cancel₀ hfact_pos.ne'])
      (fun _ _ => by dsimp only [f]; positivity)
    have hrhs : ∑ π : Equiv.Perm (Fin n), w π * f π =
        (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f π := (Finset.mul_sum _ _ _).symm
    have hlhs : ∏ π : Equiv.Perm (Fin n), f π ^ w π =
        (2 : ℝ) ^ ((∑ π : Equiv.Perm (Fin n), ((ppzForcedSet cnf n π x).card : ℝ)) /
          (Nat.factorial n : ℝ)) := by
      have hterm : ∀ π : Equiv.Perm (Fin n),
          f π ^ w π = (2 : ℝ) ^ (((ppzForcedSet cnf n π x).card : ℝ) * (Nat.factorial n : ℝ)⁻¹) := by
        intro π; dsimp only [f, w]
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      rw [Finset.prod_congr rfl fun π _ => hterm π,
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_mul, div_eq_mul_inv]
    have hexp : (n : ℝ) / (k : ℝ) ≤
        (∑ π : Equiv.Perm (Fin n), ((ppzForcedSet cnf n π x).card : ℝ)) / (Nat.factorial n : ℝ) := by
      have hR : (n : ℝ) * (Nat.factorial n : ℝ) ≤
          (k : ℝ) * ∑ π : Equiv.Perm (Fin n), ((ppzForcedSet cnf n π x).card : ℝ) := by
        exact_mod_cast hsum_forced x hx
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_le_div_iff₀ hk_pos hfact_pos]; linarith
    calc (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
        ≤ (2 : ℝ) ^ ((∑ π : Equiv.Perm (Fin n), ((ppzForcedSet cnf n π x).card : ℝ)) /
            (Nat.factorial n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ∏ π : Equiv.Perm (Fin n), f π ^ w π := hlhs.symm
      _ ≤ ∑ π : Equiv.Perm (Fin n), w π * f π := hgm
      _ = (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f π := hrhs
  -- Step 3: Sum over `x ∈ isoSatSet cnf n`, swap with `π`, apply Kraft (`≤ 2^n`), cancel `n!`!
  have hreal_bound : ((isoSatSet cnf n).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ n := by
    have h1 : ((isoSatSet cnf n).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤
        ∑ x ∈ isoSatSet cnf n, (Nat.factorial n : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ (ppzForcedSet cnf n π x).card := by
      calc ((isoSatSet cnf n).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
          = ∑ _x ∈ isoSatSet cnf n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => hamgm x hx
    have h2 : ∑ x ∈ isoSatSet cnf n, (Nat.factorial n : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), (2 : ℝ) ^ (ppzForcedSet cnf n π x).card =
        (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
          ∑ x ∈ isoSatSet cnf n, (2 : ℝ) ^ (ppzForcedSet cnf n π x).card := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∑ π : Equiv.Perm (Fin n), ∑ x ∈ isoSatSet cnf n,
          (2 : ℝ) ^ (ppzForcedSet cnf n π x).card ≤
        (Nat.factorial n : ℝ) * (2 : ℝ) ^ n := by
      calc ∑ π : Equiv.Perm (Fin n), ∑ x ∈ isoSatSet cnf n,
            (2 : ℝ) ^ (ppzForcedSet cnf n π x).card
          ≤ ∑ _π : Equiv.Perm (Fin n), (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun π _ => ?_
            exact_mod_cast ppz_kraft_sum_le hw π
        _ = (Nat.factorial n : ℝ) * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, hperm_card, nsmul_eq_mul]
    calc ((isoSatSet cnf n).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
        ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
            ∑ x ∈ isoSatSet cnf n, (2 : ℝ) ^ (ppzForcedSet cnf n π x).card := h2 ▸ h1
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 : ℝ) ^ n := by rw [← mul_assoc, inv_mul_cancel₀ hfact_pos.ne', one_mul]
  -- Step 4: Raise both sides to the `k`-th power and cast back to `Nat`!
  have hpowk : (((isoSatSet cnf n).card : ℝ) ^ k) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n * k) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n : ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ k = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hk_ne, Real.rpow_natCast]
    calc (((isoSatSet cnf n).card : ℝ) ^ k) * (2 : ℝ) ^ n
        = (((isoSatSet cnf n).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ k := by
          rw [mul_pow, h2n]
      _ ≤ ((2 : ℝ) ^ n) ^ k := pow_le_pow_left₀ (by positivity) hreal_bound k
      _ = (2 : ℝ) ^ (n * k) := by rw [← pow_mul]
  have hreal_final : (((isoSatSet cnf n).card ^ k : Nat) : ℝ) ≤ ((2 ^ (n * (k - 1)) : Nat) : ℝ) := by
    have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsplit_exp : (2 : ℝ) ^ (n * k) = (2 : ℝ) ^ (n * (k - 1)) * (2 : ℝ) ^ n := by
      rw [← pow_add]; congr 1
      have : n * (k - 1) + n = n * k := by cases k with | zero => omega | succ m => simp [Nat.mul_succ]
      exact this.symm
    rw [hsplit_exp] at hpowk
    have hle := le_of_mul_le_mul_right hpowk hmul_pos
    exact_mod_cast hle
  exact Nat.cast_le.mp hreal_final

/-! ### Section 2: `Lemma 4.6` (`α(k) ≥ 1/k`, Exact `α(2) = 1/2`) & Repaired `Lemma 4.7` (`IP_n` + E5) -/

/-- Exact Boolean parity on `Fin n → Bool` (`x_0 ⊕ ... ⊕ x_{n-1}`). -/
def parityFin : ∀ {n : Nat}, (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, x => xor (x 0) (parityFin fun i => x i.succ)

/-- `parityFn (wordOfFin x)` equals `parityFin x`. -/
theorem parityFn_wordOfFin : ∀ {n : Nat} (x : Fin n → Bool),
    parityFn (wordOfFin x) = parityFin x
  | 0, _ => rfl
  | m + 1, x => by
      change parityFn (List.ofFn x) = xor (x 0) (parityFin fun i => x i.succ)
      rw [List.ofFn_succ, parityFn]
      congr 1
      exact parityFn_wordOfFin (fun i : Fin m => x i.succ)

/-- Flipping any coordinate flips `parityFin x`. -/
theorem parityFin_flipFin : ∀ {n : Nat} (x : Fin n → Bool) (i : Fin n),
    parityFin (flipFin x i) = !(parityFin x)
  | 0, _, i => Fin.elim0 i
  | m + 1, x, i => by
      refine Fin.cases ?_ ?_ i
      · dsimp only [parityFin, flipFin]
        have htail : (fun j : Fin m => Function.update x 0 (!(x 0)) j.succ) =
            (fun j : Fin m => x j.succ) := funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
        rw [Function.update_self, htail]
        cases x 0 <;> cases parityFin (fun j : Fin m => x j.succ) <;> rfl
      · intro k
        dsimp only [parityFin, flipFin]
        have h0 : Function.update x k.succ (!(x k.succ)) 0 = x 0 :=
          Function.update_of_ne (Fin.succ_ne_zero k).symm _ _
        have htail : (fun j : Fin m => Function.update x k.succ (!(x k.succ)) j.succ) =
            flipFin (fun j : Fin m => x j.succ) k := by
          funext j; dsimp only [flipFin]
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_injective _ h)
            simp [Function.update_of_ne hne, Function.update_of_ne hjk]
        rw [h0, htail, parityFin_flipFin (fun j : Fin m => x j.succ) k]
        cases x 0 <;> cases parityFin (fun j : Fin m => x j.succ) <;> rfl

/-- For `n ≥ 1`, exactly `2 ^ (n - 1)` inputs in `Fin n → Bool` have `parityFin x = true`. -/
theorem parityFin_true_card {n : Nat} (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : Fin n → Bool => parityFin x = true).card = 2 ^ (n - 1) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let T := Finset.univ.filter fun x : Fin n → Bool => parityFin x = true
  let F := Finset.univ.filter fun x : Fin n → Bool => parityFin x = false
  have hbij : T.card = F.card := by
    refine Finset.card_bij (fun x _ => flipFin x i0) ?_ ?_ ?_
    · intro x hx
      have ht := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [parityFin_flipFin, ht]; rfl
    · intro x₁ _ x₂ _ heq
      funext j
      by_cases hj : j = i0
      · subst hj
        have := congrFun heq i0
        simp only [flipFin, Function.update_self] at this
        cases h1 : x₁ i0 <;> cases h2 : x₂ i0 <;> simp_all
      · have := congrFun heq j
        simpa [flipFin, Function.update_of_ne hj] using this
    · intro y hy
      have hf := (Finset.mem_filter.mp hy).2
      refine ⟨flipFin y i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [parityFin_flipFin, hf]; rfl⟩, ?_⟩
      funext j
      by_cases hj : j = i0
      · subst hj; simp [flipFin]
      · simp [flipFin, Function.update_of_ne hj]
  have htot : T.card + F.card = 2 ^ n := by
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hun : T ∪ F = Finset.univ := by
      ext x; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases parityFin x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  dsimp only [T] at hbij htot
  omega

/-- **Parity Depth-3 Lower Bound (Repaired Factor-2 Form via Inline `[PPZ97]`):**
Every `Depth3OrKCNF` `Ψ` of clause width `k ≥ 1` computing `parityFn` on `n ≥ 1` variables
satisfies `2 ^ n ≤ (2 * Ψ.length) ^ k` (equivalently `Ψ.length ≥ 2 ^ (n / k - 1)`). -/
theorem parity_depth3_kcnf_lb {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ψ : Depth3OrKCNF}
    (hw : ∀ cnf ∈ Ψ, CNFHasWidth cnf n k)
    (hev : ∀ z : Word, z.length = n → Ψ.eval z = parityFn z) :
    2 ^ n ≤ (2 * Ψ.length) ^ k := by
  classical
  let P := Finset.univ.filter fun x : Fin n → Bool => parityFin x = true
  have hP_card : P.card = 2 ^ (n - 1) := parityFin_true_card hn
  -- Every `cnf ∈ Ψ` has all of its satisfying assignments isolated!
  have hcnf_sat_le : ∀ cnf ∈ Ψ,
      (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card ^ k ≤
        2 ^ (n * (k - 1)) := by
    intro cnf hcnf
    have hsub : (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true) ⊆
        isoSatSet cnf n := by
      intro x hx
      have hct := (Finset.mem_filter.mp hx).2
      have hpt : parityFin x = true := by
        rw [← parityFn_wordOfFin, ← hev (wordOfFin x) (wordOfFin_length x)]
        exact List.any_eq_true.mpr ⟨cnf, hcnf, hct⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct, fun i => ?_⟩
      by_contra hnt
      have hct' : cnf.eval (wordOfFin (flipFin x i)) = true := Bool.eq_true_of_not_eq_false hnt
      have hpt' : parityFin (flipFin x i) = true := by
        rw [← parityFn_wordOfFin, ← hev _ (wordOfFin_length _)]
        exact List.any_eq_true.mpr ⟨cnf, hcnf, hct'⟩
      rw [parityFin_flipFin, hpt] at hpt'; cases hpt'
    exact le_trans (Nat.pow_le_pow_left (Finset.card_le_card hsub) k)
      (ppz97_satisfiability_coding_lemma hk (hw cnf hcnf))
  -- Union bound: `P.card ≤ ∑ cnf ∈ Ψ, |sat(cnf)|`!
  have hunion : ∀ (L : Depth3OrKCNF),
      (∀ x ∈ P, L.eval (wordOfFin x) = true) →
      P.card ≤ (L.map fun cnf =>
        (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card).sum := by
    intro L hcov
    have hstep : ∀ (S : Finset (Fin n → Bool)) (L' : Depth3OrKCNF),
        (∀ x ∈ S, L'.eval (wordOfFin x) = true) →
        S.card ≤ (L'.map fun cnf =>
          (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card).sum := by
      intro S L'
      induction L' generalizing S with
      | nil =>
          intro hS
          have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := hS x hx; simp [Depth3OrKCNF.eval] at this
          rw [h0]; simp
      | cons c cs ih =>
          intro hS
          let S1 := S.filter fun x => c.eval (wordOfFin x) = true
          let S2 := S.filter fun x => c.eval (wordOfFin x) = false
          have hcard : S.card = S1.card + S2.card := by
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]; intro x h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
            have hun : S1 ∪ S2 = S := by
              ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
              cases c.eval (wordOfFin x) <;> simp
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have hS1_le : S1.card ≤
              (Finset.univ.filter fun x : Fin n → Bool => c.eval (wordOfFin x) = true).card :=
            Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          have hS2_cov : ∀ x ∈ S2, Depth3OrKCNF.eval cs (wordOfFin x) = true := by
            intro x hx
            obtain ⟨hxS, hcf⟩ := Finset.mem_filter.mp hx
            have hcc := hS x hxS
            simp only [Depth3OrKCNF.eval, List.any_cons, hcf, Bool.false_or] at hcc
            exact hcc
          have hS2_le := ih S2 hS2_cov
          simp only [List.map_cons, List.sum_cons]
          omega
    exact hstep P L hcov
  have hP_le := hunion Ψ fun x hx => by
    rw [hev (wordOfFin x) (wordOfFin_length x), parityFn_wordOfFin]
    exact (Finset.mem_filter.mp hx).2
  -- Bound the sum by `Ψ.length * M` where `M^k ≤ 2^(n * (k - 1))`, directly in `Nat` via max!
  have hsum_pow : (P.card) ^ k ≤ Ψ.length ^ k * 2 ^ (n * (k - 1)) := by
    have haux : ∀ (L : Depth3OrKCNF),
        (∀ cnf ∈ L, (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card ^ k ≤
          2 ^ (n * (k - 1))) →
        ((L.map fun cnf =>
          (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card).sum) ^ k ≤
        L.length ^ k * 2 ^ (n * (k - 1)) := by
      intro L hL
      -- Take max element `M` of the mapped list: `sum ≤ L.length * M` and `M^k ≤ 2^(n*(k-1))`!
      have hmax : ∃ M : Nat, M ^ k ≤ 2 ^ (n * (k - 1)) ∧
          (L.map fun cnf =>
            (Finset.univ.filter fun x : Fin n → Bool => cnf.eval (wordOfFin x) = true).card).sum ≤
          L.length * M := by
        induction L with
        | nil => exact ⟨0, by simp [Nat.zero_pow (by omega : 0 < k)], by simp⟩
        | cons c cs ih =>
            obtain ⟨M, hMk, hMsum⟩ := ih fun c' hc' => hL c' (List.mem_cons_of_mem c hc')
            let a := (Finset.univ.filter fun x : Fin n → Bool => c.eval (wordOfFin x) = true).card
            have hak : a ^ k ≤ 2 ^ (n * (k - 1)) := hL c List.mem_cons_self
            refine ⟨max a M, ?_, ?_⟩
            · rcases le_total a M with h | h
              · rw [max_eq_right h]; exact hMk
              · rw [max_eq_left h]; exact hak
            · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 : a ≤ max a M := le_max_left a M
              have h2 : cs.length * M ≤ cs.length * max a M := Nat.mul_le_mul_left _ (le_max_right a M)
              omega
      obtain ⟨M, hMk, hMsum⟩ := hmax
      calc ((L.map _).sum) ^ k ≤ (L.length * M) ^ k := Nat.pow_le_pow_left hMsum k
        _ = L.length ^ k * M ^ k := by rw [mul_pow]
        _ ≤ L.length ^ k * 2 ^ (n * (k - 1)) := Nat.mul_le_mul_left _ hMk
    exact le_trans (Nat.pow_le_pow_left hP_le k) (haux Ψ hcnf_sat_le)
  rw [hP_card] at hsum_pow
  -- Multiply both sides by `2 ^ k` and cancel `2 ^ (n * (k - 1))`!
  have hmul2k : 2 ^ n * 2 ^ (n * (k - 1)) ≤ (2 * Ψ.length) ^ k * 2 ^ (n * (k - 1)) := by
    have hexp1 : 2 ^ k * (2 ^ (n - 1)) ^ k = 2 ^ n * 2 ^ (n * (k - 1)) := by
      rw [← mul_pow, show 2 * 2 ^ (n - 1) = 2 ^ n by
        cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]]
      rw [← pow_mul, ← pow_add]
      congr 1
      cases k with | zero => omega | succ m => simp [Nat.mul_succ, Nat.add_comm]
    calc 2 ^ n * 2 ^ (n * (k - 1))
        = 2 ^ k * (2 ^ (n - 1)) ^ k := hexp1.symm
      _ ≤ 2 ^ k * (Ψ.length ^ k * 2 ^ (n * (k - 1))) := Nat.mul_le_mul_left _ hsum_pow
      _ = (2 * Ψ.length) ^ k * 2 ^ (n * (k - 1)) := by rw [mul_pow, mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul2k (by positivity)

/-- `parityB2Circuit n` is well-formed and computes `parityFn` on all `n`-bit inputs! -/
theorem parityB2Circuit_spec (n : Nat) :
    (parityB2Circuit n).WellFormed ∧
    (parityB2Circuit n).varCount = n ∧
    (parityB2Circuit n).size = n - 1 ∧
    ∀ z : Word, z.length = n → (parityB2Circuit n).eval z = parityFn z := by
  have hsz := parityB2Circuit_size n
  cases n with
  | zero =>
      refine ⟨⟨by simp [parityB2Circuit, B2Out.valid], fun i => nomatch i.isLt⟩, rfl, hsz, fun z hz => ?_⟩
      cases z with | nil => rfl | cons _ _ => simp at hz
  | succ m =>
      cases m with
      | zero =>
          refine ⟨⟨by simp [parityB2Circuit, B2Out.valid], fun i => nomatch i.isLt⟩, rfl, hsz, fun z hz => ?_⟩
          cases z with
          | nil => simp at hz
          | cons b tl =>
              cases tl with
              | nil => simp [parityB2Circuit, B2Circuit.eval, evalB2Gates, B2Out.eval, padInput,
                  OracleCircuit.lookup, parityFn]
              | cons _ _ => simp at hz
      | succ m' =>
          let n' := m' + 2
          have hwf : (parityB2Circuit n').WellFormed := by
            refine ⟨by simp [parityB2Circuit, n', B2Out.valid], ?_⟩
            intro ⟨j, hj⟩
            have hj_lt : j < m' + 1 := by simp [parityB2Circuit, n'] at hj; omega
            have hget : (parityB2Circuit n').gates[j]'hj =
                { op := B2Op.xorOp, lhs := if j = 0 then 0 else n' + j - 1, rhs := j + 1 } := by
              simp only [parityB2Circuit, n', List.getElem_map, List.getElem_range]
            rw [hget]
            dsimp only [parityB2Circuit, n']
            by_cases hj0 : j = 0
            · simp [hj0]
            · simp [hj0]; omega
          refine ⟨hwf, rfl, hsz, fun z hz => ?_⟩
          -- Prove by induction on `j ≤ m'` that wire `n' + j` holds `parityFn (z.take (j + 2))`!
          have hwire : ∀ (j : Nat) (hj : j < m' + 1),
              evalWire (parityB2Circuit n') z (n' + j) = parityFn (z.take (j + 2)) := by
            intro j
            induction j with
            | zero =>
                intro _
                have hj' : 0 < (parityB2Circuit n').gates.length := by simp [parityB2Circuit, n']
                change evalWire (parityB2Circuit n') z ((parityB2Circuit n').varCount + 0) = _
                rw [evalWire_gate (parityB2Circuit n') hwf z hj']
                have hget : (parityB2Circuit n').gates[0]'hj' =
                    { op := B2Op.xorOp, lhs := 0, rhs := 1 } := by
                  simp only [parityB2Circuit, n', List.getElem_map, List.getElem_range, ↓reduceIte, zero_add]
                rw [hget]
                dsimp only [B2Op.xorOp, B2Op.eval]
                rw [evalWire_input (parityB2Circuit n') z (by dsimp [parityB2Circuit, n']; omega),
                    evalWire_input (parityB2Circuit n') z (by dsimp [parityB2Circuit, n']; omega)]
                cases z with
                | nil => simp at hz
                | cons b0 t0 =>
                    cases t0 with
                    | nil => simp at hz
                    | cons b1 t1 =>
                        simp [OracleCircuit.lookup, parityFn]
                        cases b0 <;> cases b1 <;> rfl
            | succ k ih =>
                intro hk
                have hk' : k + 1 < (parityB2Circuit n').gates.length := by
                  simp [parityB2Circuit, n']; omega
                change evalWire (parityB2Circuit n') z ((parityB2Circuit n').varCount + (k + 1)) = _
                rw [evalWire_gate (parityB2Circuit n') hwf z hk']
                have hget : (parityB2Circuit n').gates[k + 1]'hk' =
                    { op := B2Op.xorOp, lhs := n' + k, rhs := k + 2 } := by
                  simp only [parityB2Circuit, n', List.getElem_map, List.getElem_range,
                    Nat.add_one_ne_zero, ↓reduceIte]
                  congr 1
                rw [hget]
                rw [ih (by omega), evalWire_input (parityB2Circuit n') z (by dsimp [parityB2Circuit, n']; omega)]
                have htake : z.take (k + 3) = z.take (k + 2) ++ [z[k + 2]'(by omega)] := by
                  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
                have hpar_app : ∀ (u v : Word), parityFn (u ++ v) = xor (parityFn u) (parityFn v) := by
                  intro u v
                  induction u with
                  | nil => simp [parityFn]
                  | cons a as iha =>
                      simp only [List.cons_append, parityFn, iha]
                      cases a <;> cases parityFn as <;> cases parityFn v <;> rfl
                have hlu : OracleCircuit.lookup z (k + 2) = z[k + 2]'(by omega) := by
                  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem (by omega)]; rfl
                rw [htake, hpar_app, hlu]
                dsimp only [B2Op.xorOp, B2Op.eval, parityFn]
                cases parityFn (z.take (k + 2)) <;> cases z[k + 2]'(by omega) <;> rfl
          have hlast := hwire m' (Nat.lt_succ_self m')
          have htake_all : z.take (m' + 2) = z := List.take_of_length_le (by omega)
          rw [htake_all] at hlast
          simpa [B2Circuit.eval, parityB2Circuit, n', B2Out.eval, evalWire] using hlast

/-- **`Lemma 4.6` (GKW '21, Section 4.3 — `α(k) ≥ 1/k` & Exact `α(2) = 1/2`):**
1. For any `k ≥ 2` and real `α`, if for all sufficiently large `n` every size-`(n - 1)` `B_2`
   circuit has a width-`k` `Depth3OrKCNF` of top fan-in `p` with `(p : ℝ) ≤ (2 : ℝ) ^ (α * (n - 1))`,
   then `1 / (k : ℝ) ≤ α`.
2. Combining with `gkw21_theorem_1_1_part1` (`p ≤ 2 ^ ⌈s / 2⌉`), `α(2) = 1 / 2` is exact: every
   size-`s` `B_2` circuit has a `2`-CNF disjunction with `p ≤ 2 ^ ((s + 1) / 2)` AND no exponent
   `α < 1 / 2` suffices for all `B_2` circuits. -/
theorem gkw21_lemma_4_6_alpha_lb {k : Nat} (hk : 2 ≤ k) {α : ℝ}
    (hub : ∃ N : Nat, ∀ n ≥ N, ∀ C : B2Circuit, C.WellFormed → C.varCount = n →
      C.size ≤ n - 1 →
      ∃ Ψ : Depth3OrKCNF, (∀ cnf ∈ Ψ, CNFHasWidth cnf n k) ∧
        (∀ z : Word, z.length = n → Ψ.eval z = C.eval z) ∧
        (Ψ.length : ℝ) ≤ (2 : ℝ) ^ (α * ((n - 1 : Nat) : ℝ))) :
    1 / (k : ℝ) ≤ α := by
  obtain ⟨N, hN⟩ := hub
  by_contra hlt
  push Not at hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hgap : (0 : ℝ) < 1 - (k : ℝ) * α := by
    have : (k : ℝ) * α < 1 := by
      have := mul_lt_mul_of_pos_left hlt hk_pos
      rwa [mul_one_div_cancel hk_pos.ne'] at this
    linarith
  -- Choose `n` large enough that `k < (1 - k * α) * n` (i.e., `k * (1 + α * (n - 1)) < n`)!
  obtain ⟨M, hM⟩ := exists_nat_gt (((k : ℝ) + |(k : ℝ) * α|) / (1 - (k : ℝ) * α))
  let n := max (max N 2) (M + 1)
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnM : M < n := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _)
  obtain ⟨hwf, hvc, hsz, hev⟩ := parityB2Circuit_spec n
  obtain ⟨Ψ, hΨw, hΨev, hΨlen⟩ := hN n hnN (parityB2Circuit n) hwf hvc (le_of_eq hsz)
  have hlb := parity_depth3_kcnf_lb (by omega : 1 ≤ n) (by omega : 1 ≤ k) hΨw
    (fun z hz => (hΨev z hz).trans (hev z hz))
  -- Compare `2 ^ n ≤ (2 * Ψ.length) ^ k ≤ 2 ^ (k + k * α * (n - 1))`!
  have hreal_lb : (2 : ℝ) ^ n ≤ ((2 : ℝ) * (Ψ.length : ℝ)) ^ k := by exact_mod_cast hlb
  have hreal_ub : ((2 : ℝ) * (Ψ.length : ℝ)) ^ k ≤
      (2 : ℝ) ^ ((k : ℝ) * (1 + α * ((n - 1 : Nat) : ℝ))) := by
    have h1 : (2 : ℝ) * (Ψ.length : ℝ) ≤ (2 : ℝ) ^ (1 + α * ((n - 1 : Nat) : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hΨlen (by norm_num)
    calc ((2 : ℝ) * (Ψ.length : ℝ)) ^ k
        ≤ ((2 : ℝ) ^ (1 + α * ((n - 1 : Nat) : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (2 : ℝ) ^ ((1 + α * ((n - 1 : Nat) : ℝ)) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((k : ℝ) * (1 + α * ((n - 1 : Nat) : ℝ))) := by ring_nf
  have hexp_le : (n : ℝ) ≤ (k : ℝ) * (1 + α * ((n - 1 : Nat) : ℝ)) := by
    have h2 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (1 + α * ((n - 1 : Nat) : ℝ))) := by
      rw [Real.rpow_natCast]; exact le_trans hreal_lb hreal_ub
    by_contra hgt
    push Not at hgt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt
    linarith
  have hn1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn1] at hexp_le
  have hMn : ((k : ℝ) + |(k : ℝ) * α|) / (1 - (k : ℝ) * α) < (n : ℝ) :=
    lt_trans hM (Nat.cast_lt.mpr hnM)
  have hmul := (div_lt_iff₀ hgap).mp hMn
  have habs : -((k : ℝ) * α) ≤ |(k : ℝ) * α| := neg_le_abs _
  nlinarith

/-- Exact `α(2) = 1 / 2` characterization combining `gkw21_theorem_1_1_part1` (upper bound) and
`gkw21_lemma_4_6_alpha_lb` (lower bound). -/
theorem gkw21_alpha_2_exact :
    (∀ (s : Nat) (C : B2Circuit), C.WellFormed → C.size ≤ s →
      ∃ Ψ : Depth3OrKCNF, Ψ.HasParams C.varCount (2 ^ ((s + 1) / 2)) (s + 1) 2 ∧
        Ψ.IsDisjoint C.varCount ∧
        ∀ z : Word, z.length = C.varCount → Ψ.eval z = C.eval z) ∧
    (∀ α : ℝ,
      (∃ N : Nat, ∀ n ≥ N, ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ n - 1 →
        ∃ Ψ : Depth3OrKCNF, (∀ cnf ∈ Ψ, CNFHasWidth cnf n 2) ∧
          (∀ z : Word, z.length = n → Ψ.eval z = C.eval z) ∧
          (Ψ.length : ℝ) ≤ (2 : ℝ) ^ (α * ((n - 1 : Nat) : ℝ))) →
      (1 : ℝ) / 2 ≤ α) :=
  ⟨fun _ _ hwf hsz => gkw21_theorem_1_1_part1 hwf hsz,
   fun _ hub => by simpa using gkw21_lemma_4_6_alpha_lb (k := 2) (by omega) hub⟩

/-- Inner product function `IP_{2m}(x_0, ..., x_{2m-1}) = ⊕_{i < m} (x_{2i} ∧ x_{2i+1})`. -/
def ipFn : Nat → Word → Bool
  | 0, _ => false
  | m + 1, z =>
      xor (OracleCircuit.lookup z (2 * m) && OracleCircuit.lookup z (2 * m + 1)) (ipFn m z)

/-- Embed an `m`-bit word `z` into a `2m`-bit word by placing `z[i]` at even index `2i` and
`true` at odd index `2i + 1` (the `Lemma 4.7` restriction turning `IP_{2m}` into `⊕_m`). -/
def embedIPOddTrue (m : Nat) (z : Word) : Word :=
  (List.range m).flatMap fun i => [OracleCircuit.lookup z i, true]

/-- Length of `embedIPOddTrue m z` is `2 * m`. -/
theorem embedIPOddTrue_length (m : Nat) (z : Word) : (embedIPOddTrue m z).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      dsimp only [embedIPOddTrue] at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; omega

/-- Lookups into `embedIPOddTrue m z` at even and odd indices (`i < m`). -/
theorem lookup_embedIPOddTrue (m : Nat) (z : Word) {i : Nat} (hi : i < m) :
    OracleCircuit.lookup (embedIPOddTrue m z) (2 * i) = OracleCircuit.lookup z i ∧
    OracleCircuit.lookup (embedIPOddTrue m z) (2 * i + 1) = true := by
  induction m with
  | zero => omega
  | succ k ih =>
      dsimp only [embedIPOddTrue] at ih ⊢
      rw [List.range_succ, List.flatMap_append]
      let pfx := (List.range k).flatMap fun j => [OracleCircuit.lookup z j, true]
      let sfx := [OracleCircuit.lookup z k, true]
      have hpfx_len : pfx.length = 2 * k := embedIPOddTrue_length k z
      by_cases hik : i < k
      · constructor
        · change OracleCircuit.lookup (pfx ++ sfx) (2 * i) = _
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by omega : 2 * i < pfx.length)]
          exact (ih hik).1
        · change OracleCircuit.lookup (pfx ++ sfx) (2 * i + 1) = _
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by omega : 2 * i + 1 < pfx.length)]
          exact (ih hik).2
      · have heq : i = k := by omega
        subst heq
        constructor
        · change OracleCircuit.lookup (pfx ++ sfx) (2 * i) = _
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_right (by omega : pfx.length ≤ 2 * i), hpfx_len]
          simp [sfx]; rfl
        · change OracleCircuit.lookup (pfx ++ sfx) (2 * i + 1) = _
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_right (by omega : pfx.length ≤ 2 * i + 1), hpfx_len]
          have h1 : 2 * i + 1 - 2 * i = 1 := by omega
          rw [h1]; simp [sfx]

/-- Restricting odd coordinates of `IP_{2m}` to `true` yields `parityFn` on `m`-bit inputs! -/
theorem ipFn_embedIPOddTrue (m : Nat) (z : Word) (hz : z.length = m) :
    ipFn m (embedIPOddTrue m z) = parityFn z := by
  have haux : ∀ k ≤ m, ipFn k (embedIPOddTrue m z) = parityFn (z.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ r ih =>
        intro hr
        dsimp only [ipFn]
        have ⟨he, ho⟩ := lookup_embedIPOddTrue m z (by omega : r < m)
        rw [he, ho, Bool.and_true, ih (by omega)]
        have htake : z.take (r + 1) = z.take r ++ [z[r]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        have hpar_app : ∀ (u v : Word), parityFn (u ++ v) = xor (parityFn u) (parityFn v) := by
          intro u v
          induction u with
          | nil => simp [parityFn]
          | cons a as iha =>
              simp only [List.cons_append, parityFn, iha]
              cases a <;> cases parityFn as <;> cases parityFn v <;> rfl
        have hlu : OracleCircuit.lookup z r = z[r]'(by omega) := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem (by omega)]; rfl
        rw [htake, hpar_app, hlu]
        simp [parityFn, Bool.xor_comm]
  have h := haux m (le_refl m)
  rwa [List.take_of_length_le (le_of_eq hz)] at h

/-- Restrict a `B2Clause` under `x_{2i} ↦ y_i`, `x_{2i+1} ↦ true`: returns `none` if satisfied
by a positive odd literal (`x_{2i+1}`), or `some cl'` removing false negative odd literals
(`¬x_{2i+1}`) and reindexing even literals `2i ↦ i`. -/
def restrictClauseOddTrue (cl : B2Clause) : Option B2Clause :=
  if cl.any (fun l => l.var % 2 == 1 && !l.neg) then none
  else some (cl.filterMap fun l => if l.var % 2 == 0 then some ⟨l.var / 2, l.neg⟩ else none)

/-- Restrict a `B2CNF` under `x_{2i} ↦ y_i`, `x_{2i+1} ↦ true`, preserving clause width `≤ k`. -/
def restrictCNFOddTrue (cnf : B2CNF) : B2CNF :=
  cnf.filterMap restrictClauseOddTrue

/-- `restrictCNFOddTrue` preserves width `k` (with variables `< m`) and agrees with evaluating on
`embedIPOddTrue m z`! -/
theorem restrictCNFOddTrue_spec {cnf : B2CNF} {m k : Nat} (hw : CNFHasWidth cnf (2 * m) k) :
    CNFHasWidth (restrictCNFOddTrue cnf) m k ∧
    ∀ z : Word, (restrictCNFOddTrue cnf).eval z = cnf.eval (embedIPOddTrue m z) := by
  constructor
  · intro cl' hcl'
    obtain ⟨cl, hcl_mem, hres⟩ := List.mem_filterMap.mp hcl'
    dsimp only [restrictClauseOddTrue] at hres
    by_cases hany : cl.any (fun l => l.var % 2 == 1 && !l.neg) = true
    · simp [hany] at hres
    · simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      refine ⟨le_trans (List.length_filterMap_le _ _) (hw cl hcl_mem).1, fun l' hl' => ?_⟩
      obtain ⟨l, hl_mem, hl_eq⟩ := List.mem_filterMap.mp hl'
      by_cases hev : (l.var % 2 == 0) = true
      · simp only [hev, ↓reduceIte, Option.some.injEq] at hl_eq
        subst hl_eq
        have hlt := (hw cl hcl_mem).2 l hl_mem
        dsimp; omega
      · simp [hev] at hl_eq
  · intro z
    -- Check clause-by-clause equivalence!
    have hcl_eq : ∀ cl ∈ cnf,
        (match restrictClauseOddTrue cl with | none => true | some cl' => cl'.eval z) =
        cl.eval (embedIPOddTrue m z) := by
      intro cl hcl_mem
      dsimp only [restrictClauseOddTrue]
      by_cases hany : cl.any (fun l => l.var % 2 == 1 && !l.neg) = true
      · simp only [hany, ↓reduceIte]
        obtain ⟨l, hl_mem, hl_p⟩ := List.any_eq_true.mp hany
        have ⟨hodd, hneg⟩ : l.var % 2 = 1 ∧ l.neg = false := by
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl_p; exact hl_p
        have hlt := (hw cl hcl_mem).2 l hl_mem
        have hl_ev : l.eval (embedIPOddTrue m z) = true := by
          dsimp only [B2Literal.eval]
          have heq : l.var = 2 * (l.var / 2) + 1 := by omega
          rw [heq, (lookup_embedIPOddTrue m z (by omega : l.var / 2 < m)).2, hneg]; rfl
        exact (List.any_eq_true.mpr ⟨l, hl_mem, hl_ev⟩).symm
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        have hno : ∀ l ∈ cl, ¬ (l.var % 2 = 1 ∧ l.neg = false) := by
          intro l hl_mem ⟨hodd, hneg⟩
          have : cl.any (fun l => l.var % 2 == 1 && !l.neg) = true :=
            List.any_eq_true.mpr ⟨l, hl_mem, by simp [hodd, hneg]⟩
          exact hany this
        dsimp only [B2Clause.eval]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filterMap]
        constructor
        · rintro ⟨l', ⟨l, hl_mem, hl_eq⟩, hl'_t⟩
          by_cases hev : (l.var % 2 == 0) = true
          · simp only [hev, ↓reduceIte, Option.some.injEq] at hl_eq
            subst hl_eq
            have hlt := (hw cl hcl_mem).2 l hl_mem
            have heq : l.var = 2 * (l.var / 2) := by simp at hev; omega
            refine ⟨l, hl_mem, ?_⟩
            dsimp only [B2Literal.eval] at hl'_t ⊢
            rw [heq, (lookup_embedIPOddTrue m z (by omega : l.var / 2 < m)).1]
            exact hl'_t
          · simp [hev] at hl_eq
        · rintro ⟨l, hl_mem, hl_t⟩
          have hlt := (hw cl hcl_mem).2 l hl_mem
          by_cases hev : l.var % 2 = 0
          · refine ⟨⟨l.var / 2, l.neg⟩, ⟨l, hl_mem, by simp [hev]⟩, ?_⟩
            dsimp only [B2Literal.eval] at hl_t ⊢
            have heq : l.var = 2 * (l.var / 2) := by omega
            rw [heq, (lookup_embedIPOddTrue m z (by omega : l.var / 2 < m)).1] at hl_t
            exact hl_t
          · have hodd : l.var % 2 = 1 := by omega
            have hneg : l.neg = true := by
              cases hn : l.neg
              · exact absurd ⟨hodd, hn⟩ (hno l hl_mem)
              · rfl
            dsimp only [B2Literal.eval] at hl_t
            have heq : l.var = 2 * (l.var / 2) + 1 := by omega
            rw [heq, (lookup_embedIPOddTrue m z (by omega : l.var / 2 < m)).2, hneg] at hl_t
            cases hl_t
    -- Induction on `cnf` using `hcl_eq`!
    have haux : ∀ (L : B2CNF),
        (∀ cl ∈ L, (match restrictClauseOddTrue cl with | none => true | some cl' => cl'.eval z) =
          cl.eval (embedIPOddTrue m z)) →
        (restrictCNFOddTrue L).eval z = L.eval (embedIPOddTrue m z) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons cl cls ih =>
          have h1 := hL cl List.mem_cons_self
          have h2 := ih fun c hc => hL c (List.mem_cons_of_mem cl hc)
          dsimp only [restrictCNFOddTrue, B2CNF.eval] at h2 ⊢
          rw [List.filterMap_cons, List.all_cons]
          cases hr : restrictClauseOddTrue cl with
          | none =>
              rw [hr] at h1; simp only [← h1, Bool.true_and]; exact h2
          | some cl' =>
              rw [hr] at h1; simp only [List.all_cons, h1, h2]
    exact haux cnf hcl_eq

/-- **Repaired `Lemma 4.7` Lower Bounds (`2^{n/4 - 1}` for `k = 2`, `2^{n/6 - 1}` for `k = 3`,
and general `2^{n/(2k) - 1}` for any `k ≥ 1`):**
Every `Depth3OrKCNF` `Ψ` of width `k ≥ 1` computing `ipFn m` on `n = 2 * m` (`m ≥ 1`) variables
satisfies `2 ^ m ≤ (2 * Ψ.length) ^ k`. -/
theorem gkw21_lemma_4_7_ip_kcnf_lb {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {Ψ : Depth3OrKCNF}
    (hw : ∀ cnf ∈ Ψ, CNFHasWidth cnf (2 * m) k)
    (hev : ∀ z : Word, z.length = 2 * m → Ψ.eval z = ipFn m z) :
    2 ^ m ≤ (2 * Ψ.length) ^ k := by
  let Ψ' : Depth3OrKCNF := Ψ.map restrictCNFOddTrue
  have hΨ'w : ∀ cnf' ∈ Ψ', CNFHasWidth cnf' m k := by
    intro cnf' hmem
    rcases List.mem_map.mp hmem with ⟨cnf, hcnf, rfl⟩
    exact (restrictCNFOddTrue_spec (hw cnf hcnf)).1
  have hΨ'ev : ∀ z : Word, z.length = m → Ψ'.eval z = parityFn z := by
    intro z hz
    have hmap : ∀ (L : Depth3OrKCNF), (∀ cnf ∈ L, CNFHasWidth cnf (2 * m) k) →
        Depth3OrKCNF.eval (L.map restrictCNFOddTrue) z = Depth3OrKCNF.eval L (embedIPOddTrue m z) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons c cs ih =>
          rw [List.map_cons,
              show Depth3OrKCNF.eval (restrictCNFOddTrue c :: cs.map restrictCNFOddTrue) z =
                ((restrictCNFOddTrue c).eval z || Depth3OrKCNF.eval (cs.map restrictCNFOddTrue) z) from rfl,
              show Depth3OrKCNF.eval (c :: cs) (embedIPOddTrue m z) =
                (c.eval (embedIPOddTrue m z) || Depth3OrKCNF.eval cs (embedIPOddTrue m z)) from rfl,
              (restrictCNFOddTrue_spec (hL c List.mem_cons_self)).2 z,
              ih fun c' hc' => hL c' (List.mem_cons_of_mem c hc')]
    rw [hmap Ψ hw, hev _ (embedIPOddTrue_length m z), ipFn_embedIPOddTrue m z hz]
  have hlb := parity_depth3_kcnf_lb hm hk hΨ'w hΨ'ev
  simpa [Ψ'] using hlb

/-- **Erratum E5 Refutation 1 (Un-repaired `2^{k/2}` / `2^{k/3}` Parity Claims Fail at `k = 2, 3`):**
`⊕_2` is computed by a **single** `2`-CNF (`Ψ.length = 1 < 2 = 2 ^ (2 / 2)`), and `⊕_3` is
computed by a **single** `3`-CNF (`Ψ.length = 1 < 2 = 2 ^ (3 / 3)`), confirming the factor-`2`
repair `2 ^ n ≤ (2 * Ψ.length) ^ k` is tight! -/
theorem gkw21_lemma_4_7_erratum_parity_factor2_sharp :
    (∃ Ψ : Depth3OrKCNF, Ψ.length = 1 ∧ (∀ cnf ∈ Ψ, CNFHasWidth cnf 2 2) ∧
      (∀ z : Word, z.length = 2 → Ψ.eval z = parityFn z) ∧ Ψ.length < 2 ^ (2 / 2)) ∧
    (∃ Ψ : Depth3OrKCNF, Ψ.length = 1 ∧ (∀ cnf ∈ Ψ, CNFHasWidth cnf 3 3) ∧
      (∀ z : Word, z.length = 3 → Ψ.eval z = parityFn z) ∧ Ψ.length < 2 ^ (3 / 3)) := by
  constructor
  · let c2 : B2CNF := [[⟨0, false⟩, ⟨1, false⟩], [⟨0, true⟩, ⟨1, true⟩]]
    refine ⟨[c2], rfl, fun c hc => by rw [List.mem_singleton.mp hc]; dsimp only [CNFHasWidth]; decide,
      fun z hz => ?_, by decide⟩
    rcases z with _ | ⟨b0, _ | ⟨b1, _ | ⟨_, _⟩⟩⟩ <;> simp at hz
    cases b0 <;> cases b1 <;> decide
  · let c3 : B2CNF := [
      [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩],
      [⟨0, false⟩, ⟨1, true⟩,  ⟨2, true⟩],
      [⟨0, true⟩,  ⟨1, false⟩, ⟨2, true⟩],
      [⟨0, true⟩,  ⟨1, true⟩,  ⟨2, false⟩]]
    refine ⟨[c3], rfl, fun c hc => by rw [List.mem_singleton.mp hc]; dsimp only [CNFHasWidth]; decide,
      fun z hz => ?_, by decide⟩
    rcases z with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hz
    cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Explicit `2`-CNF asserting `[x_a ∧ x_b = b]`: `2` unit clauses for `true`, `1` width-`2` clause
for `false`. -/
def ip2BlockCNF (a b : Nat) (val : Bool) : B2CNF :=
  if val then [[⟨a, false⟩], [⟨b, false⟩]]
  else [[⟨a, true⟩, ⟨b, true⟩]]

/-- `ip2BlockCNF a b val` is a `2`-CNF of `≤ 2` clauses evaluating to `(x_a && x_b) == val`. -/
theorem ip2BlockCNF_spec {n a b : Nat} (ha : a < n) (hb : b < n) (val : Bool) :
    (ip2BlockCNF a b val).HasParams n 2 2 ∧
    ∀ z : Word, (ip2BlockCNF a b val).eval z = ((OracleCircuit.lookup z a && OracleCircuit.lookup z b) == val) := by
  cases val
  · refine ⟨⟨by simp [ip2BlockCNF], fun cl hcl => by
        simp [ip2BlockCNF] at hcl; subst hcl
        refine ⟨by simp, fun l hl => by simp at hl; rcases hl with rfl | rfl <;> assumption⟩⟩, fun z => ?_⟩
    simp only [ip2BlockCNF, Bool.false_eq_true, ↓reduceIte, B2CNF.eval, B2Clause.eval, B2Literal.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    cases OracleCircuit.lookup z a <;> cases OracleCircuit.lookup z b <;> rfl
  · refine ⟨⟨by simp [ip2BlockCNF], fun cl hcl => by
        simp [ip2BlockCNF] at hcl; rcases hcl with rfl | rfl
        · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact ha⟩
        · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact hb⟩⟩, fun z => ?_⟩
    simp only [ip2BlockCNF, ↓reduceIte, B2CNF.eval, B2Clause.eval, B2Literal.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    cases OracleCircuit.lookup z a <;> cases OracleCircuit.lookup z b <;> rfl

/-- **`Lemma 4.7(1)` Upper Bound (`s_3^2(IP_{2m}) ≤ 2^{m - 1}` Disjoint `2`-CNFs):**
For every `m ≥ 1`, `ipFn m` on `2 * m` variables is computed by a **disjoint** `OR_{2^{m - 1}} ◦
AND_{2m} ◦ OR_2` circuit. -/
theorem gkw21_lemma_4_7_part1_ub {m : Nat} (hm : 1 ≤ m) :
    ∃ Ψ : Depth3OrKCNF,
      Ψ.HasParams (2 * m) (2 ^ (m - 1)) (2 * m) 2 ∧
      Ψ.IsDisjoint (2 * m) ∧
      ∀ z : Word, z.length = 2 * m → Ψ.eval z = ipFn m z := by
  -- Enumerate all `m`-bit parity-odd assignments `s : Fin m → Bool`!
  let oddMasks := (allBoolFns m).filter fun s => parityFin s
  have hodd_len : oddMasks.length = 2 ^ (m - 1) := by
    classical
    have hnd_all : ∀ k, (allBoolFns k).Nodup := by
      intro k
      induction k with
      | zero => simp [allBoolFns]
      | succ k ih =>
          dsimp only [allBoolFns]
          rw [List.nodup_flatMap]
          refine ⟨fun f _ => by
            simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true]
            intro heq
            have h := congrFun heq ⟨k, Nat.lt_succ_self k⟩
            simp at h, ?_⟩
          refine ih.imp_of_mem fun {f₁} {f₂} _ _ hne => ?_
          intro g hg1 hg2
          apply hne; funext i
          have h1 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₁ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
            rcases hg1 with rfl | rfl <;> simp [i.isLt]
          have h2 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₂ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2
            rcases hg2 with rfl | rfl <;> simp [i.isLt]
          exact h1.symm.trans h2
    have hnd : oddMasks.Nodup := List.Nodup.filter _ (hnd_all m)
    rw [← List.toFinset_card_of_nodup hnd]
    have heq : oddMasks.toFinset = Finset.univ.filter fun s : Fin m → Bool => parityFin s = true := by
      ext s; simp [oddMasks, mem_allBoolFns]
    rw [heq, parityFin_true_card hm]
  let mkCNF : (Fin m → Bool) → B2CNF := fun s =>
    (List.finRange m).flatMap fun i => ip2BlockCNF (2 * i.val) (2 * i.val + 1) (s i)
  let Ψ : Depth3OrKCNF := oddMasks.map mkCNF
  have hmk_eval : ∀ (s : Fin m → Bool) (z : Word),
      (mkCNF s).eval z = decide (∀ i : Fin m, (OracleCircuit.lookup z (2 * i.val) &&
        OracleCircuit.lookup z (2 * i.val + 1)) = s i) := by
    intro s z
    dsimp only [mkCNF, B2CNF.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro h i
      have hbi : (ip2BlockCNF (2 * i.val) (2 * i.val + 1) (s i)).eval z = true :=
        List.all_eq_true.mpr fun cl hcl => h cl ⟨i, hcl⟩
      have hi := i.isLt
      have hsp := (ip2BlockCNF_spec (n := 2 * m) (a := 2 * i.val) (b := 2 * i.val + 1)
        (by omega) (by omega) (s i)).2 z
      rw [hsp] at hbi; simpa using hbi
    · intro hall cl ⟨i, hcl⟩
      have hi := i.isLt
      have hsp := (ip2BlockCNF_spec (n := 2 * m) (a := 2 * i.val) (b := 2 * i.val + 1)
        (by omega) (by omega) (s i)).2 z
      have hbi : (ip2BlockCNF (2 * i.val) (2 * i.val + 1) (s i)).eval z = true := by
        rw [hsp, hall i]; simp
      exact List.all_eq_true.mp hbi cl hcl
  have hip_eq : ∀ z : Word, ipFn m z =
      parityFin (fun i : Fin m => OracleCircuit.lookup z (2 * i.val) &&
        OracleCircuit.lookup z (2 * i.val + 1)) := by
    intro z
    have haux : ∀ (r : Nat) (x : Fin r → Bool),
        parityFin x = ((List.finRange r).foldr (fun i acc => xor (x i) acc) false) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
          intro x
          dsimp only [parityFin]
          rw [List.finRange_succ, List.foldr_cons, List.foldr_map, ih (fun i => x i.succ)]
    -- Direct induction on `m`!
    have hpar_snoc : ∀ (k : Nat) (f : Nat → Bool),
        parityFin (fun i : Fin (k + 1) => f i.val) =
          xor (f k) (parityFin (fun i : Fin k => f i.val)) := by
      intro k
      induction k with
      | zero => intro f; simp [parityFin]
      | succ r ih =>
          intro f
          change xor (f 0) (parityFin (fun i : Fin (r + 1) => f (i.val + 1))) =
            xor (f (r + 1)) (xor (f 0) (parityFin (fun i : Fin r => f (i.val + 1))))
          rw [ih (fun t => f (t + 1))]
          cases f 0 <;> cases f (r + 1) <;> cases parityFin (fun i : Fin r => f (i.val + 1)) <;> rfl
    clear haux hm oddMasks hodd_len mkCNF Ψ hmk_eval
    induction m with
    | zero => rfl
    | succ r ih =>
        dsimp only [ipFn]
        rw [ih, hpar_snoc r (fun j => OracleCircuit.lookup z (2 * j) && OracleCircuit.lookup z (2 * j + 1)),
          Bool.xor_comm]
  refine ⟨Ψ, ⟨by simp [Ψ, hodd_len], ?_⟩, ?_, ?_⟩
  · intro cnf hcnf
    rcases List.mem_map.mp hcnf with ⟨s, _, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp only [mkCNF]
      have hlen_le : ∀ (L : List (Fin m)),
          (L.flatMap fun i => ip2BlockCNF (2 * i.val) (2 * i.val + 1) (s i)).length ≤ 2 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            have hi := i.isLt
            have h1 := (ip2BlockCNF_spec (n := 2 * m) (a := 2 * i.val) (b := 2 * i.val + 1)
              (by omega) (by omega) (s i)).1.1
            omega
      simpa using hlen_le (List.finRange m)
    · intro cl hcl
      obtain ⟨i, _, hcli⟩ := List.mem_flatMap.mp hcl
      have hi := i.isLt
      exact (ip2BlockCNF_spec (n := 2 * m) (a := 2 * i.val) (b := 2 * i.val + 1)
        (by omega) (by omega) (s i)).1.2 cl hcli
  · -- Disjointness: at most one `s ∈ oddMasks` matches `p(z)`!
    intro z _
    let pz : Fin m → Bool := fun i =>
      OracleCircuit.lookup z (2 * i.val) && OracleCircuit.lookup z (2 * i.val + 1)
    have hnd_all : ∀ k, (allBoolFns k).Nodup := by
      intro k
      induction k with
      | zero => simp [allBoolFns]
      | succ k ih =>
          dsimp only [allBoolFns]
          rw [List.nodup_flatMap]
          refine ⟨fun f _ => by
            simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true]
            intro heq; have h := congrFun heq ⟨k, Nat.lt_succ_self k⟩; simp at h, ?_⟩
          refine ih.imp_of_mem fun {f₁} {f₂} _ _ hne => ?_
          intro g hg1 hg2; apply hne; funext i
          have h1 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₁ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
            rcases hg1 with rfl | rfl <;> simp [i.isLt]
          have h2 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₂ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2
            rcases hg2 with rfl | rfl <;> simp [i.isLt]
          exact h1.symm.trans h2
    have hnd : oddMasks.Nodup := List.Nodup.filter _ (hnd_all m)
    dsimp only [Depth3OrKCNF.sumEval, Ψ]
    rw [List.map_map]
    have hsum_le1 : ∀ (L : List (Fin m → Bool)), L.Nodup →
        (L.map fun s => if (mkCNF s).eval z then 1 else 0).sum ≤ 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons s ss ih =>
          obtain ⟨hs_not, hss⟩ := List.nodup_cons.mp hL
          simp only [List.map_cons, List.sum_cons]
          by_cases hse : (mkCNF s).eval z = true
          · have hsp : s = pz := by
              rw [hmk_eval, decide_eq_true_eq] at hse
              funext i; exact (hse i).symm
            have hrest0 : (ss.map fun s' => if (mkCNF s').eval z then 1 else 0).sum = 0 := by
              refine List.sum_eq_zero_iff.mpr fun v hv => ?_
              rcases List.mem_map.mp hv with ⟨s', hs', rfl⟩
              have hne : s' ≠ pz := fun h => hs_not (by rw [hsp, ← h]; exact hs')
              have hf : (mkCNF s').eval z = false := by
                rw [hmk_eval, decide_eq_false_iff_not]
                intro hall; exact hne (funext fun i => (hall i).symm)
              simp [hf]
            simp [hse, hrest0]
          · have hsf : (mkCNF s).eval z = false := Bool.eq_false_iff.mpr hse
            simp only [hsf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ih hss
    exact hsum_le1 oddMasks hnd
  · intro z _
    rw [hip_eq z]
    let pz : Fin m → Bool := fun i =>
      OracleCircuit.lookup z (2 * i.val) && OracleCircuit.lookup z (2 * i.val + 1)
    dsimp only [Depth3OrKCNF.eval, Ψ]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_def, oddMasks, List.mem_filter]
    constructor
    · rintro ⟨s, ⟨_, hs_odd⟩, hs_ev⟩
      rw [hmk_eval, decide_eq_true_eq] at hs_ev
      have heq : pz = s := funext hs_ev
      change parityFin pz = true
      rw [heq]; exact hs_odd
    · intro hp_odd
      refine ⟨pz, ⟨mem_allBoolFns m pz, hp_odd⟩, ?_⟩
      rw [hmk_eval, decide_eq_true_eq]; intro _; rfl

/-- Explicit `4`-variable `IP_4` block `p_1(x_1, x_2, x_3, x_4) = (x_1 ∧ x_2) ⊕ (x_3 ∧ x_4)`. -/
def ip4Block (x1 x2 x3 x4 : Bool) : Bool :=
  xor (x1 && x2) (x3 && x4)

/-- Explicit `3`-CNF for the `3` mutually exclusive sub-cases of `ip4Block` on variables
`a0, a1, a2, a3` (`0`: `[p = 0]`, `1`: `x_0 ∧ [x_1 ⊕ x_2 x_3 = 1]`, `2`: `¬x_0 ∧ [x_2 x_3 = 1]`,
incorporating **Erratum E5** repairing `= 0` to `= 1` in GKW '21 L871!). -/
def ip4TernaryCNF (a0 a1 a2 a3 : Nat) (mode : Fin 3) : B2CNF :=
  match mode.val with
  | 0 => [
      [⟨a0, false⟩, ⟨a2, true⟩,  ⟨a3, true⟩],
      [⟨a1, false⟩, ⟨a2, true⟩,  ⟨a3, true⟩],
      [⟨a0, true⟩,  ⟨a1, true⟩,  ⟨a2, false⟩],
      [⟨a0, true⟩,  ⟨a1, true⟩,  ⟨a3, false⟩]]
  | 1 => [
      [⟨a0, false⟩],
      [⟨a1, false⟩, ⟨a2, false⟩],
      [⟨a1, false⟩, ⟨a3, false⟩],
      [⟨a1, true⟩,  ⟨a2, true⟩,  ⟨a3, true⟩]]
  | _ => [
      [⟨a0, true⟩],
      [⟨a2, false⟩],
      [⟨a3, false⟩]]

/-- **Erratum E5 Verification & Refutation (`16/16` Inputs):**
1. `ip4TernaryCNF` `mode = 0` computes `[p_1 = 0]` on all 16 Boolean inputs.
2. Repaired `mode = 1 ∨ mode = 2` (`(x_1 ∧ [x_2 ⊕ x_3 x_4 = 1]) ∨ (¬x_1 ∧ [x_3 x_4 = 1])`) is
   disjoint and computes `[p_1 = 1]` on all 16 inputs.
3. The paper's buggy L871 expression `(x_1 ∧ [x_2 ⊕ x_3 x_4 = 0]) ∨ (¬x_1 ∧ [x_3 x_4 = 1])` FAILS
   at `(true, false, false, false)` (`ip4Block = false` while buggy RHS evaluates to `true`). -/
theorem gkw21_lemma_4_7_erratum_ip4_repaired_and_refuted :
    (∀ x1 x2 x3 x4 : Bool,
      (ip4TernaryCNF 0 1 2 3 0).eval [x1, x2, x3, x4] = !(ip4Block x1 x2 x3 x4)) ∧
    (∀ x1 x2 x3 x4 : Bool,
      ((ip4TernaryCNF 0 1 2 3 1).eval [x1, x2, x3, x4] ||
       (ip4TernaryCNF 0 1 2 3 2).eval [x1, x2, x3, x4]) = ip4Block x1 x2 x3 x4) ∧
    (∀ x1 x2 x3 x4 : Bool,
      ((if (ip4TernaryCNF 0 1 2 3 0).eval [x1, x2, x3, x4] then 1 else 0) +
       (if (ip4TernaryCNF 0 1 2 3 1).eval [x1, x2, x3, x4] then 1 else 0) +
       (if (ip4TernaryCNF 0 1 2 3 2).eval [x1, x2, x3, x4] then 1 else 0)) = 1) ∧
    (ip4Block true false false false = false ∧
      ((true && (xor false (false && false) == false)) ||
       (!true && (false && false == true))) = true) := by
  decide

/-- Parametric specification of `ip4TernaryCNF` on arbitrary variable indices `< n`. -/
theorem ip4TernaryCNF_spec {n a0 a1 a2 a3 : Nat}
    (h0 : a0 < n) (h1 : a1 < n) (h2 : a2 < n) (h3 : a3 < n) (mode : Fin 3) :
    (ip4TernaryCNF a0 a1 a2 a3 mode).HasParams n 4 3 ∧
    ∀ z : Word,
      let x0 := OracleCircuit.lookup z a0
      let x1 := OracleCircuit.lookup z a1
      let x2 := OracleCircuit.lookup z a2
      let x3 := OracleCircuit.lookup z a3
      (ip4TernaryCNF a0 a1 a2 a3 mode).eval z =
        match mode.val with
        | 0 => !(ip4Block x0 x1 x2 x3)
        | 1 => x0 && ip4Block x0 x1 x2 x3
        | _ => !x0 && ip4Block x0 x1 x2 x3 := by
  fin_cases mode
  · refine ⟨⟨by simp [ip4TernaryCNF], fun cl hcl => by
        simp [ip4TernaryCNF] at hcl
        rcases hcl with rfl | rfl | rfl | rfl <;>
          refine ⟨by simp, fun l hl => by simp at hl; rcases hl with rfl | rfl | rfl <;> assumption⟩⟩,
      fun z => ?_⟩
    simp only [ip4TernaryCNF, ip4Block, B2CNF.eval, B2Clause.eval, B2Literal.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    cases OracleCircuit.lookup z a0 <;> cases OracleCircuit.lookup z a1 <;>
      cases OracleCircuit.lookup z a2 <;> cases OracleCircuit.lookup z a3 <;> rfl
  · refine ⟨⟨by simp [ip4TernaryCNF], fun cl hcl => by
        simp [ip4TernaryCNF] at hcl
        rcases hcl with rfl | rfl | rfl | rfl
        · exact ⟨by simp, fun l hl => by simp at hl; subst hl; exact h0⟩
        · exact ⟨by simp, fun l hl => by simp at hl; rcases hl with rfl | rfl <;> assumption⟩
        · exact ⟨by simp, fun l hl => by simp at hl; rcases hl with rfl | rfl <;> assumption⟩
        · exact ⟨by simp, fun l hl => by simp at hl; rcases hl with rfl | rfl | rfl <;> assumption⟩⟩,
      fun z => ?_⟩
    simp only [ip4TernaryCNF, ip4Block, B2CNF.eval, B2Clause.eval, B2Literal.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    cases OracleCircuit.lookup z a0 <;> cases OracleCircuit.lookup z a1 <;>
      cases OracleCircuit.lookup z a2 <;> cases OracleCircuit.lookup z a3 <;> rfl
  · refine ⟨⟨by simp [ip4TernaryCNF], fun cl hcl => by
        simp [ip4TernaryCNF] at hcl
        rcases hcl with rfl | rfl | rfl <;>
          exact ⟨by simp, fun l hl => by simp at hl; subst hl; assumption⟩⟩,
      fun z => ?_⟩
    simp only [ip4TernaryCNF, ip4Block, B2CNF.eval, B2Clause.eval, B2Literal.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    cases OracleCircuit.lookup z a0 <;> cases OracleCircuit.lookup z a1 <;>
      cases OracleCircuit.lookup z a2 <;> cases OracleCircuit.lookup z a3 <;> rfl

/-- All ternary functions `Fin r → Fin 3` as a `Nodup` list of length `3 ^ r`. -/
def allTernaryFns : (r : Nat) → List (Fin r → Fin 3)
  | 0 => [Fin.elim0]
  | r + 1 =>
      (allTernaryFns r).flatMap fun f =>
        [fun i : Fin (r + 1) => if h : i.val < r then f ⟨i.val, h⟩ else 0,
         fun i : Fin (r + 1) => if h : i.val < r then f ⟨i.val, h⟩ else 1,
         fun i : Fin (r + 1) => if h : i.val < r then f ⟨i.val, h⟩ else 2]

/-- Exact length `3 ^ r` and completeness + `Nodup` of `allTernaryFns r`. -/
theorem allTernaryFns_spec (r : Nat) :
    (allTernaryFns r).length = 3 ^ r ∧
    (allTernaryFns r).Nodup ∧
    ∀ c : Fin r → Fin 3, c ∈ allTernaryFns r := by
  induction r with
  | zero =>
      refine ⟨rfl, by simp [allTernaryFns], fun c => ?_⟩
      have : c = Fin.elim0 := funext fun i => Fin.elim0 i
      subst this; exact List.mem_cons_self
  | succ k ih =>
      obtain ⟨hlen, hnd, hmem⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [allTernaryFns]
        have hfm : ∀ (xs : List (Fin k → Fin 3)),
            (xs.flatMap fun f =>
              [fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else (0 : Fin 3),
               fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else 1,
               fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else 2]).length =
            3 * xs.length := by
          intro xs; induction xs with | nil => simp | cons _ _ ihx => simp [List.flatMap_cons, ihx]; omega
        rw [hfm, hlen, Nat.pow_succ, Nat.mul_comm]
      · dsimp only [allTernaryFns]
        rw [List.nodup_flatMap]
        refine ⟨fun f _ => ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true, not_or]
          refine ⟨⟨fun h => by have := congrFun h ⟨k, Nat.lt_succ_self k⟩; simp at this,
                   fun h => by have := congrFun h ⟨k, Nat.lt_succ_self k⟩; simp at this⟩,
                  fun h => by have := congrFun h ⟨k, Nat.lt_succ_self k⟩; simp at this⟩
        · refine hnd.imp_of_mem fun {f₁} {f₂} _ _ hne => ?_
          intro g hg1 hg2; apply hne; funext i
          have h1 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₁ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1
            rcases hg1 with rfl | rfl | rfl <;> simp [i.isLt]
          have h2 : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f₂ i := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2
            rcases hg2 with rfl | rfl | rfl <;> simp [i.isLt]
          exact h1.symm.trans h2
      · intro c
        dsimp only [allTernaryFns]
        let f : Fin k → Fin 3 := fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        refine List.mem_flatMap.mpr ⟨f, hmem f, ?_⟩
        generalize hlast : c ⟨k, Nat.lt_succ_self k⟩ = v
        fin_cases v <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
        · left; funext i; by_cases hi : i.val < k
          · simp [f, hi]
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst this; simp [hlast]
        · right; left; funext i; by_cases hi : i.val < k
          · simp [f, hi]
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst this; simp [hlast]
        · right; right; funext i; by_cases hi : i.val < k
          · simp [f, hi]
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
            subst this; simp [hlast]

/-- **`Lemma 4.7(2)` Upper Bound (`s_3^3(IP_{4r}) ≤ 3^r` Disjoint `3`-CNFs, Using Repaired E5):**
For every `r : Nat`, `ipFn (2 * r)` on `n = 4 * r` variables is computed by a **disjoint**
`OR_{3^r} ◦ AND_{4r} ◦ OR_3` circuit. -/
theorem gkw21_lemma_4_7_part2_ub (r : Nat) :
    ∃ Ψ : Depth3OrKCNF,
      Ψ.HasParams (4 * r) (3 ^ r) (4 * r) 3 ∧
      Ψ.IsDisjoint (4 * r) ∧
      ∀ z : Word, z.length = 4 * r → Ψ.eval z = ipFn (2 * r) z := by
  let oddTernary := (allTernaryFns r).filter fun c => parityFin fun i => decide (c i ≠ 0)
  let mkCNF : (Fin r → Fin 3) → B2CNF := fun c =>
    (List.finRange r).flatMap fun i =>
      ip4TernaryCNF (4 * i.val) (4 * i.val + 1) (4 * i.val + 2) (4 * i.val + 3) (c i)
  let Ψ : Depth3OrKCNF := oddTernary.map mkCNF
  -- Unique ternary mode matching `z` at block `i`.
  let modeOf (z : Word) (i : Fin r) : Fin 3 :=
    let x0 := OracleCircuit.lookup z (4 * i.val)
    let x1 := OracleCircuit.lookup z (4 * i.val + 1)
    let x2 := OracleCircuit.lookup z (4 * i.val + 2)
    let x3 := OracleCircuit.lookup z (4 * i.val + 3)
    if ip4Block x0 x1 x2 x3 then (if x0 then 1 else 2) else 0
  have hmode_eval : ∀ (z : Word) (i : Fin r) (m : Fin 3),
      (ip4TernaryCNF (4 * i.val) (4 * i.val + 1) (4 * i.val + 2) (4 * i.val + 3) m).eval z =
        decide (m = modeOf z i) := by
    intro z i m
    have hi := i.isLt
    rw [(ip4TernaryCNF_spec (n := 4 * r) (a0 := 4 * i.val) (a1 := 4 * i.val + 1)
      (a2 := 4 * i.val + 2) (a3 := 4 * i.val + 3) (by omega) (by omega) (by omega) (by omega) m).2 z]
    change _ = decide (m = if ip4Block (OracleCircuit.lookup z (4 * i.val))
      (OracleCircuit.lookup z (4 * i.val + 1)) (OracleCircuit.lookup z (4 * i.val + 2))
      (OracleCircuit.lookup z (4 * i.val + 3)) then
        (if OracleCircuit.lookup z (4 * i.val) then 1 else 2) else 0)
    generalize OracleCircuit.lookup z (4 * i.val) = x0
    generalize OracleCircuit.lookup z (4 * i.val + 1) = x1
    generalize OracleCircuit.lookup z (4 * i.val + 2) = x2
    generalize OracleCircuit.lookup z (4 * i.val + 3) = x3
    fin_cases m <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  have hmk_eval : ∀ (c : Fin r → Fin 3) (z : Word),
      (mkCNF c).eval z = decide (c = modeOf z) := by
    intro c z
    dsimp only [mkCNF, B2CNF.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro h; funext i
      have hbi : (ip4TernaryCNF (4 * i.val) (4 * i.val + 1) (4 * i.val + 2) (4 * i.val + 3) (c i)).eval z = true :=
        List.all_eq_true.mpr fun cl hcl => h cl ⟨i, hcl⟩
      rw [hmode_eval] at hbi; exact of_decide_eq_true hbi
    · intro heq cl ⟨i, hcl⟩
      have hbi : (ip4TernaryCNF (4 * i.val) (4 * i.val + 1) (4 * i.val + 2) (4 * i.val + 3) (c i)).eval z = true := by
        rw [hmode_eval, heq]; simp
      exact List.all_eq_true.mp hbi cl hcl
  have hip4_eq : ∀ z : Word, ipFn (2 * r) z =
      parityFin fun i : Fin r => decide (modeOf z i ≠ 0) := by
    intro z
    have hblk : ∀ i : Fin r, decide (modeOf z i ≠ 0) =
        ip4Block (OracleCircuit.lookup z (4 * i.val)) (OracleCircuit.lookup z (4 * i.val + 1))
          (OracleCircuit.lookup z (4 * i.val + 2)) (OracleCircuit.lookup z (4 * i.val + 3)) := by
      intro i
      change decide ((if ip4Block (OracleCircuit.lookup z (4 * i.val))
          (OracleCircuit.lookup z (4 * i.val + 1)) (OracleCircuit.lookup z (4 * i.val + 2))
          (OracleCircuit.lookup z (4 * i.val + 3)) then
            (if OracleCircuit.lookup z (4 * i.val) then (1 : Fin 3) else 2) else 0) ≠ 0) =
        ip4Block (OracleCircuit.lookup z (4 * i.val)) (OracleCircuit.lookup z (4 * i.val + 1))
          (OracleCircuit.lookup z (4 * i.val + 2)) (OracleCircuit.lookup z (4 * i.val + 3))
      generalize OracleCircuit.lookup z (4 * i.val) = x0
      generalize OracleCircuit.lookup z (4 * i.val + 1) = x1
      generalize OracleCircuit.lookup z (4 * i.val + 2) = x2
      generalize OracleCircuit.lookup z (4 * i.val + 3) = x3
      cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
    have hpar_snoc : ∀ (k : Nat) (f : Nat → Bool),
        parityFin (fun i : Fin (k + 1) => f i.val) =
          xor (f k) (parityFin (fun i : Fin k => f i.val)) := by
      intro k
      induction k with
      | zero => intro f; simp [parityFin]
      | succ t iht =>
          intro f
          change xor (f 0) (parityFin (fun i : Fin (t + 1) => f (i.val + 1))) =
            xor (f (t + 1)) (xor (f 0) (parityFin (fun i : Fin t => f (i.val + 1))))
          rw [iht (fun u => f (u + 1))]
          cases f 0 <;> cases f (t + 1) <;> cases parityFin (fun i : Fin t => f (i.val + 1)) <;> rfl
    have heq_f : (fun i : Fin r => decide (modeOf z i ≠ 0)) =
        (fun i : Fin r => ip4Block (OracleCircuit.lookup z (4 * i.val))
          (OracleCircuit.lookup z (4 * i.val + 1)) (OracleCircuit.lookup z (4 * i.val + 2))
          (OracleCircuit.lookup z (4 * i.val + 3))) := funext hblk
    rw [heq_f]
    clear hblk heq_f modeOf hmode_eval hmk_eval oddTernary mkCNF Ψ
    induction r with
    | zero => rfl
    | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        dsimp only [ipFn]
        rw [ih, hpar_snoc k (fun j => ip4Block (OracleCircuit.lookup z (4 * j))
          (OracleCircuit.lookup z (4 * j + 1)) (OracleCircuit.lookup z (4 * j + 2))
          (OracleCircuit.lookup z (4 * j + 3)))]
        dsimp only [ip4Block]
        have h1 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
        have h2 : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
        have h3 : 2 * (2 * k) = 4 * k := by omega
        have h4 : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
        rw [h2, h1, h4, h3]
        generalize (parityFin fun i : Fin k =>
          OracleCircuit.lookup z (4 * i.val) && OracleCircuit.lookup z (4 * i.val + 1) ^^
          OracleCircuit.lookup z (4 * i.val + 2) && OracleCircuit.lookup z (4 * i.val + 3)) = p
        cases OracleCircuit.lookup z (4 * k) && OracleCircuit.lookup z (4 * k + 1) <;>
          cases OracleCircuit.lookup z (4 * k + 2) && OracleCircuit.lookup z (4 * k + 3) <;>
          cases p <;> rfl
  refine ⟨Ψ, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [Ψ, oddTernary]
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (le_of_eq (allTernaryFns_spec r).1)
  · intro cnf hcnf
    rcases List.mem_map.mp hcnf with ⟨c, _, rfl⟩
    refine ⟨?_, ?_⟩
    · dsimp only [mkCNF]
      have hlen_le : ∀ (L : List (Fin r)),
          (L.flatMap fun i =>
            ip4TernaryCNF (4 * i.val) (4 * i.val + 1) (4 * i.val + 2) (4 * i.val + 3) (c i)).length ≤
          4 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            have hi := i.isLt
            have h1 := (ip4TernaryCNF_spec (n := 4 * r) (a0 := 4 * i.val) (a1 := 4 * i.val + 1)
              (a2 := 4 * i.val + 2) (a3 := 4 * i.val + 3)
              (by omega) (by omega) (by omega) (by omega) (c i)).1.1
            omega
      simpa using hlen_le (List.finRange r)
    · intro cl hcl
      obtain ⟨i, _, hcli⟩ := List.mem_flatMap.mp hcl
      have hi := i.isLt
      exact (ip4TernaryCNF_spec (n := 4 * r) (a0 := 4 * i.val) (a1 := 4 * i.val + 1)
        (a2 := 4 * i.val + 2) (a3 := 4 * i.val + 3)
        (by omega) (by omega) (by omega) (by omega) (c i)).1.2 cl hcli
  · intro z _
    have hnd : oddTernary.Nodup := List.Nodup.filter _ (allTernaryFns_spec r).2.1
    dsimp only [Depth3OrKCNF.sumEval, Ψ]
    rw [List.map_map]
    have hsum_le1 : ∀ (L : List (Fin r → Fin 3)), L.Nodup →
        (L.map fun c => if (mkCNF c).eval z then 1 else 0).sum ≤ 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
          obtain ⟨hc_not, hcs⟩ := List.nodup_cons.mp hL
          simp only [List.map_cons, List.sum_cons]
          by_cases hce : (mkCNF c).eval z = true
          · have hcm : c = modeOf z := by rw [hmk_eval, decide_eq_true_eq] at hce; exact hce
            have hrest0 : (cs.map fun c' => if (mkCNF c').eval z then 1 else 0).sum = 0 := by
              refine List.sum_eq_zero_iff.mpr fun v hv => ?_
              rcases List.mem_map.mp hv with ⟨c', hc', rfl⟩
              have hne : c' ≠ modeOf z := fun h => hc_not (by rw [hcm, ← h]; exact hc')
              simp [hmk_eval, hne]
            simp [hce, hrest0]
          · have hcf : (mkCNF c).eval z = false := Bool.eq_false_iff.mpr hce
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ih hcs
    exact hsum_le1 oddTernary hnd
  · intro z _
    rw [hip4_eq z]
    dsimp only [Depth3OrKCNF.eval, Ψ]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_def, oddTernary, List.mem_filter]
    constructor
    · rintro ⟨c, ⟨_, hc_odd⟩, hc_ev⟩
      rw [hmk_eval, decide_eq_true_eq] at hc_ev
      rw [← hc_ev]; exact hc_odd
    · intro hm_odd
      refine ⟨modeOf z, ⟨(allTernaryFns_spec r).2.2 (modeOf z), hm_odd⟩, ?_⟩
      rw [hmk_eval]; simp

/-! ### Section 3: `F_2` Algebraic Varieties, `Theorem 5.2(1)`, `Lemma 5.3`, & `FGHK16` Contrast -/

/-- A multilinear monomial of degree `≤ d` over `n` variables is a subset `M : Finset (Fin n)`
with `M.card ≤ d`. -/
abbrev Monom (n d : Nat) := { M : Finset (Fin n) // M.card ≤ d }

/-- An `n`-variate multilinear polynomial over `F_2` of degree `≤ d`, represented by its coefficient
vector on `Monom n d`. -/
abbrev F2Poly (n d : Nat) := Monom n d → ZMod 2

/-- Evaluate a multilinear monomial `M` on `x : Fin n → Bool` in `ZMod 2`. -/
def evalMonom {n : Nat} (M : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i ∈ M, if x i then (1 : ZMod 2) else 0

/-- Evaluate an `F2Poly n d` on `x : Fin n → Bool` in `ZMod 2`. -/
def evalPoly {n d : Nat} (P : F2Poly n d) (x : Fin n → Bool) : ZMod 2 :=
  ∑ M : Monom n d, P M * evalMonom M.val x

/-- `evalPoly` is additive over `F2Poly n d`. -/
theorem evalPoly_add {n d : Nat} (P Q : F2Poly n d) (x : Fin n → Bool) :
    evalPoly (P + Q) x = evalPoly P x + evalPoly Q x := by
  dsimp only [evalPoly]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => by simp [add_mul]

/-- `evalPoly` commutes with finite sums of polynomials. -/
theorem evalPoly_sum {n d : Nat} {ι : Type*} (s : Finset ι) (q : ι → F2Poly n d)
    (x : Fin n → Bool) :
    evalPoly (∑ i ∈ s, q i) x = ∑ i ∈ s, evalPoly (q i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalPoly]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalPoly_add, ih]

/-- Constant `1` polynomial of degree `≤ d` (supported on the empty monomial `∅`). -/
def constOnePoly (n d : Nat) : F2Poly n d :=
  fun M => if M.val = ∅ then 1 else 0

/-- `evalPoly (constOnePoly n d) x = 1` for every `x`. -/
theorem evalPoly_constOne {n d : Nat} (x : Fin n → Bool) :
    evalPoly (constOnePoly n d) x = 1 := by
  dsimp only [evalPoly, constOnePoly]
  let m0 : Monom n d := ⟨∅, Nat.zero_le d⟩
  rw [Finset.sum_eq_single m0]
  · simp [m0, evalMonom]
  · intro M _ hne
    have : M.val ≠ ∅ := fun h => hne (Subtype.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ m0) h

/-- `evalPoly 0 x = 0` for every `x`. -/
theorem evalPoly_zero {n d : Nat} (x : Fin n → Bool) : evalPoly (0 : F2Poly n d) x = 0 := by
  simp [evalPoly]

/-- Indicator polynomial of a fixed partial assignment `a` on a coordinate subset `S` (`S.card ≤ d`):
explicitly computes `∏ i ∈ S, (if a i then x_i else 1 + x_i)` over `ZMod 2`. -/
noncomputable def indPoly {n d : Nat} (S : Finset (Fin n)) (_hSd : S.card ≤ d)
    (a : Fin n → Bool) : F2Poly n d := by
  classical
  exact fun M =>
    if M.val ⊆ S then ∏ i ∈ S \ M.val, if a i then (0 : ZMod 2) else 1 else 0

/-- `indPoly S hSd a` evaluates to `1` iff `∀ i ∈ S, x i = a i` (and `0` otherwise)! -/
theorem evalPoly_indPoly {n d : Nat} (S : Finset (Fin n)) (hSd : S.card ≤ d)
    (a x : Fin n → Bool) :
    evalPoly (indPoly S hSd a) x = if ∀ i ∈ S, x i = a i then 1 else 0 := by
  classical
  -- Expand `∏ i ∈ S, ((if x i then 1 else 0) + (if a i then 0 else 1))` via `Finset.prod_add`!
  let u : Fin n → ZMod 2 := fun i => if x i then 1 else 0
  let v : Fin n → ZMod 2 := fun i => if a i then 0 else 1
  have hprod : ∏ i ∈ S, (u i + v i) = if ∀ i ∈ S, x i = a i then (1 : ZMod 2) else 0 := by
    by_cases hall : ∀ i ∈ S, x i = a i
    · simp only [eq_true hall, ↓reduceIte]
      refine Finset.prod_eq_one fun i hi => ?_
      dsimp only [u, v]; rw [hall i hi]; cases a i <;> decide
    · simp only [eq_false hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i0, hi0, hne⟩ := hall
      refine Finset.prod_eq_zero hi0 ?_
      dsimp only [u, v]
      cases hx : x i0 <;> cases ha : a i0 <;> simp_all
      all_goals decide
  rw [← hprod, Finset.prod_add]
  -- Match `∑ T ∈ S.powerset, (∏ i ∈ T, u i) * (∏ i ∈ S \ T, v i)` with `evalPoly (indPoly S hSd a) x`!
  dsimp only [evalPoly, indPoly]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun M : Monom n d => M.val ⊆ S)]
  -- Biject `{M : Monom n d | M.val ⊆ S}` with `S.powerset`!
  refine Finset.sum_bij (fun (M : Monom n d) _ => M.val) ?_ ?_ ?_ ?_
  · intro M hM; exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hM).2
  · intro M₁ _ M₂ _ h; exact Subtype.ext h
  · intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTle : T.card ≤ d := le_trans (Finset.card_le_card hTsub) hSd
    exact ⟨⟨T, hTle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTsub⟩, rfl⟩
  · intro M hM
    dsimp only [evalMonom, u, v]
    rw [mul_comm]

/-- **Junta-to-Polynomial Theorem:** Every Boolean function `f` depending only on a coordinate
subset `S` of size `S.card ≤ d` is computed identically by a multilinear polynomial `P : F2Poly n d`! -/
theorem exists_f2Poly_of_depends_on {n d : Nat} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hSd : S.card ≤ d)
    (hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y) :
    ∃ P : F2Poly n d, ∀ x : Fin n → Bool,
      evalPoly P x = if f x then 1 else 0 := by
  classical
  -- Sum `indPoly S hSd a` over all assignments `a` supported on `S` (zero outside `S`) with `f a = true`!
  let suppSet : Finset (Fin n → Bool) :=
    Finset.univ.filter fun a : Fin n → Bool => (∀ i, i ∉ S → a i = false) ∧ f a = true
  refine ⟨∑ a ∈ suppSet, indPoly S hSd a, fun x => ?_⟩
  rw [evalPoly_sum]
  let xS : Fin n → Bool := fun i => if i ∈ S then x i else false
  have hxS_agree : ∀ i ∈ S, xS i = x i := fun i hi => by simp [xS, hi]
  have hxS_fx : f xS = f x := hdep xS x hxS_agree
  have hterm : ∀ a ∈ suppSet, evalPoly (indPoly S hSd a) x = if a = xS then 1 else 0 := by
    intro a ha
    have ha_out := (Finset.mem_filter.mp ha).2.1
    rw [evalPoly_indPoly]
    have hiff : (∀ i ∈ S, x i = a i) ↔ a = xS := by
      constructor
      · intro h; funext i
        by_cases hi : i ∈ S
        · simp [xS, hi, h i hi]
        · simp [xS, hi, ha_out i hi]
      · intro h i hi; rw [h]; simp [xS, hi]
    by_cases h : a = xS
    · have h' : ∀ i ∈ S, x i = a i := hiff.mpr h
      simp only [eq_true h, eq_true h', ↓reduceIte]
    · have h' : ¬ (∀ i ∈ S, x i = a i) := fun hc => h (hiff.mp hc)
      simp only [eq_false h, eq_false h', ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hfx : f x = true
  · have hxS_mem : xS ∈ suppSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [xS, hi], hxS_fx.trans hfx⟩
    simp [hfx, hxS_mem]
  · have hfx_f : f x = false := Bool.eq_false_iff.mpr hfx
    have hxS_not : xS ∉ suppSet := fun h => by
      have := (Finset.mem_filter.mp h).2.2; rw [hxS_fx, hfx_f] at this; cases this
    simp [hfx_f, hxS_not]

/-- Every well-formed `B2Circuit` of size `≤ r` on `n` variables is computed by a degree-`≤ r + 1`
multilinear polynomial `P : F2Poly n (r + 1)`! -/
theorem b2Circuit_to_f2Poly {C : B2Circuit} (hwf : C.WellFormed) {r : Nat} (hsz : C.size ≤ r) :
    ∃ P : F2Poly C.varCount (r + 1), ∀ x : Fin C.varCount → Bool,
      evalPoly P x = if C.eval (wordOfFin x) then 1 else 0 := by
  obtain ⟨S, hScard, hSdep⟩ := depends_on_le_size_add_one C hwf
  refine exists_f2Poly_of_depends_on (fun x => C.eval (wordOfFin x)) S (by omega) fun x y hxy => ?_
  refine hSdep (wordOfFin x) (wordOfFin y) (wordOfFin_length x) (wordOfFin_length y) fun i hi => ?_
  rw [lookup_wordOfFin, lookup_wordOfFin]; exact hxy i hi

/-- The algebraic variety `V(ps) = {x ∈ F_2^n | ∀ p ∈ ps, p(x) = 0}` defined by a list of
degree-`≤ d` polynomials. -/
noncomputable def varietyOf {n d : Nat} (ps : List (F2Poly n d)) : Finset (Fin n → Bool) := by
  classical exact Finset.univ.filter fun x => ∀ p ∈ ps, evalPoly p x = 0

/-- A subset `V ⊆ F_2^n` is a **`(d, m)`-variety** if it is the common zero set of at most `m`
polynomials of degree at most `d`. -/
def IsDMVariety (n d m : Nat) (V : Finset (Fin n → Bool)) : Prop :=
  ∃ ps : List (F2Poly n d), ps.length ≤ m ∧ V = varietyOf ps

/-- A subset `V ⊆ F_2^n` is a **`d`-variety** (`(d, ∞)`-variety) if it is the common zero set of
some finite family of polynomials of degree at most `d`. -/
def IsDVariety (n d : Nat) (V : Finset (Fin n → Bool)) : Prop :=
  ∃ ps : List (F2Poly n d), V = varietyOf ps

/-- A Boolean function `f : F_2^n → {0, 1}` is a **`(d, m, s)`-variety disperser** if `f` is
non-constant on every `(d, m)`-variety `V` of size `|V| > s`. -/
def IsVarietyDisperser (n d m s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ V : Finset (Fin n → Bool), IsDMVariety n d m V → s < V.card →
    ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y

/-- A Boolean function `f` is a **`(d, ∞, s)`-variety disperser** if `f` is non-constant on every
`d`-variety `V` of size `|V| > s`. -/
def IsFullVarietyDisperser (n d s : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ V : Finset (Fin n → Bool), IsDVariety n d V → s < V.card →
    ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y

/-- **Negation WLOG Lemma (`Theorem 5.2` Footnote):** Taking the negation of `f` preserves
`(d, m, s)`-variety disperser parameters, and at least one of `f` or `¬f` accepts at least half
the Boolean hypercube (`≥ 2 ^ (n - 1)` inputs for `n ≥ 1`). -/
theorem isVarietyDisperser_neg_wlog {n d m s : Nat} (f : (Fin n → Bool) → Bool) :
    (IsVarietyDisperser n d m s f → IsVarietyDisperser n d m s (fun x => !(f x))) ∧
    ((Finset.univ.filter fun x : Fin n → Bool => f x = true).card * 2 ≥ 2 ^ n ∨
     (Finset.univ.filter fun x : Fin n → Bool => !(f x) = true).card * 2 ≥ 2 ^ n) := by
  classical
  constructor
  · intro hd V hV hcard
    obtain ⟨x, hx, y, hy, hne⟩ := hd V hV hcard
    exact ⟨x, hx, y, hy, fun h => hne (by cases h1 : f x <;> cases h2 : f y <;> simp_all)⟩
  · let T := Finset.univ.filter fun x : Fin n → Bool => f x = true
    let F := Finset.univ.filter fun x : Fin n → Bool => !(f x) = true
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
    have hun : T ∪ F = Finset.univ := by
      ext x; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases f x <;> simp
    have hsum : T.card + F.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    dsimp only [T, F] at hsum
    omega

/-- **`Theorem 5.2(1)` (Exact `Nat` Form, GKW '21 Section 5.1):**
If `f : F_2^n → {0, 1}` (`n ≥ 1`) accepts at least `2 ^ (n - 1)` inputs, is a
`(16, m, s_disp)`-variety disperser, and is computed by a well-formed `B_2` circuit `C` of size
`s = C.size` with `max 1 ((s + 2) / 3) ≤ m`, then `2 ^ (39 * (n - 1)) ≤ 2 ^ (10 * s) * s_disp ^ 39`. -/
theorem gkw21_theorem_5_2_part1_nat {n m s_disp : Nat} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → Bool}
    (hones : 2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool => f x = true).card)
    (hdisp : IsVarietyDisperser n 16 m s_disp f)
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ x : Fin n → Bool, C.eval (wordOfFin x) = f x)
    (hm : max 1 ((C.size + 2) / 3) ≤ m) :
    2 ^ (39 * (n - 1)) ≤ 2 ^ (10 * C.size) * s_disp ^ 39 := by
  classical
  -- Obtain `Φ : OR_p ◦ AND_q ◦ C(15)` with `p^39 ≤ 2^(10 * C.size)` and `q ≤ m` (handling `C.size = 0` too!).
  have hred : ∃ Φ : OrAndCircCircuit,
      Φ.length ^ 39 ≤ 2 ^ (10 * C.size) ∧
      Φ.HasParams n Φ.length m 15 ∧
      ∀ x : Fin n → Bool, Φ.eval (wordOfFin x) = f x := by
    by_cases hs0 : C.size = 0
    · refine ⟨[[C]], by simp [hs0], ⟨le_refl _, fun b hb => ?_⟩, fun x => ?_⟩
      · rw [List.mem_singleton.mp hb]
        refine ⟨by simp; omega, fun D hD => ?_⟩
        rw [List.mem_singleton.mp hD]; exact ⟨hwf, hvc, by omega⟩
      · simp [OrAndCircCircuit.eval, OrAndCircCircuit.evalBranch, hcomp x]
    · obtain ⟨Φ, hL, hP, _, hE⟩ := gkw21_theorem_4_4_part2 C.size (by omega) C hwf (le_refl _)
      rw [hvc] at hP hE
      refine ⟨Φ, hL, ⟨le_refl _, fun b hb => ?_⟩, fun x => (hE (wordOfFin x) (wordOfFin_length x)).trans (hcomp x)⟩
      obtain ⟨hbl, hbc⟩ := hP.2 b hb
      exact ⟨le_trans hbl (by omega), hbc⟩
  obtain ⟨Φ, hL39, hP, hΦ_ev⟩ := hred
  -- Every branch `b ∈ Φ` defines a `(16, m)`-variety `V_b ⊆ f⁻¹(1)`, hence `V_b.card ≤ s_disp`!
  have hbranch_le : ∀ b ∈ Φ,
      (Finset.univ.filter fun x : Fin n → Bool => OrAndCircCircuit.evalBranch b (wordOfFin x) = true).card ≤
        s_disp := by
    intro b hb
    obtain ⟨hb_len, hb_cs⟩ := hP.2 b hb
    -- Convert each `D ∈ b` into a degree-`≤ 16` polynomial `P_D + 1` (vanishing iff `D(x) = true`)!
    have hex_ps : ∀ (L : List B2Circuit),
        (∀ D ∈ L, D.WellFormed ∧ D.varCount = n ∧ D.size ≤ 15) →
        ∃ ps : List (F2Poly n 16), ps.length = L.length ∧
          ∀ x : Fin n → Bool,
            (OrAndCircCircuit.evalBranch L (wordOfFin x) = true ↔ ∀ p ∈ ps, evalPoly p x = 0) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], rfl, fun _ => by simp [OrAndCircCircuit.evalBranch]⟩
      | cons D Ds ih =>
          intro hL
          obtain ⟨hDwf, hDvc, hDsz⟩ := hL D List.mem_cons_self
          obtain ⟨PD, hPD⟩ := b2Circuit_to_f2Poly hDwf hDsz
          subst hDvc
          obtain ⟨ps', hps'_len, hps'_iff⟩ := ih fun D' hD' => hL D' (List.mem_cons_of_mem D hD')
          refine ⟨(PD + constOnePoly D.varCount 16) :: ps', by simp [hps'_len], fun x => ?_⟩
          rw [show OrAndCircCircuit.evalBranch (D :: Ds) (wordOfFin x) =
                (D.eval (wordOfFin x) && OrAndCircCircuit.evalBranch Ds (wordOfFin x)) from rfl,
              Bool.and_eq_true, List.forall_mem_cons, ← hps'_iff x]
          refine and_congr ?_ Iff.rfl
          rw [evalPoly_add, evalPoly_constOne, hPD x]
          cases D.eval (wordOfFin x) <;> decide
    obtain ⟨ps, hps_len, hps_iff⟩ := hex_ps b hb_cs
    let V := Finset.univ.filter fun x : Fin n → Bool => OrAndCircCircuit.evalBranch b (wordOfFin x) = true
    have hV_eq : V = varietyOf ps := by
      ext x; simp only [V, varietyOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hps_iff x
    have hV_dm : IsDMVariety n 16 m V := ⟨ps, by omega, hV_eq⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hne⟩ := hdisp V hV_dm hgt
    have hfx : f x = true := by
      rw [← hΦ_ev x]; exact List.any_eq_true.mpr ⟨b, hb, (Finset.mem_filter.mp hx).2⟩
    have hfy : f y = true := by
      rw [← hΦ_ev y]; exact List.any_eq_true.mpr ⟨b, hb, (Finset.mem_filter.mp hy).2⟩
    exact hne (hfx.trans hfy.symm)
  -- Union bound over branches: `2 ^ (n - 1) ≤ |f⁻¹(1)| ≤ Φ.length * s_disp`!
  have hcov : (Finset.univ.filter fun x : Fin n → Bool => f x = true).card ≤ Φ.length * s_disp := by
    have haux : ∀ (L : OrAndCircCircuit) (S : Finset (Fin n → Bool)),
        (∀ b ∈ L, (Finset.univ.filter fun x : Fin n → Bool =>
          OrAndCircCircuit.evalBranch b (wordOfFin x) = true).card ≤ s_disp) →
        (∀ x ∈ S, L.eval (wordOfFin x) = true) →
        S.card ≤ L.length * s_disp := by
      intro L
      induction L with
      | nil =>
          intro S _ hS
          have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            have := hS x hx; simp [OrAndCircCircuit.eval] at this
          rw [h0]; simp
      | cons b bs ih =>
          intro S hLb hS
          let S1 := S.filter fun x => OrAndCircCircuit.evalBranch b (wordOfFin x) = true
          let S2 := S.filter fun x => OrAndCircCircuit.evalBranch b (wordOfFin x) = false
          have hcard : S.card = S1.card + S2.card := by
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]; intro x h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
            have hun : S1 ∪ S2 = S := by
              ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
              cases OrAndCircCircuit.evalBranch b (wordOfFin x) <;> simp
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have h1 : S1.card ≤ s_disp :=
            le_trans (Finset.card_le_card fun x hx =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (hLb b List.mem_cons_self)
          have h2 : S2.card ≤ bs.length * s_disp :=
            ih S2 (fun b' hb' => hLb b' (List.mem_cons_of_mem b hb')) fun x hx => by
              obtain ⟨hxS, hbf⟩ := Finset.mem_filter.mp hx
              have hbe := hS x hxS
              simp only [OrAndCircCircuit.eval, List.any_cons, hbf, Bool.false_or] at hbe
              exact hbe
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact haux Φ _ hbranch_le fun x hx => (hΦ_ev x).trans (Finset.mem_filter.mp hx).2
  have hle_prod : 2 ^ (n - 1) ≤ Φ.length * s_disp := le_trans hones hcov
  calc 2 ^ (39 * (n - 1))
      = (2 ^ (n - 1)) ^ 39 := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (Φ.length * s_disp) ^ 39 := Nat.pow_le_pow_left hle_prod 39
    _ = Φ.length ^ 39 * s_disp ^ 39 := by rw [mul_pow]
    _ ≤ 2 ^ (10 * C.size) * s_disp ^ 39 := Nat.mul_le_mul_right _ hL39

/-- **`Theorem 5.2(1)` (Real `3.9(1 - ε)n - 4` Frontier, GKW '21 Section 5.1):**
If `f : F_2^n → {0, 1}` accepts at least half the hypercube (`2 * |f⁻¹(1)| ≥ 2^n`), is a
`(16, m, s_disp)`-variety disperser with `⌊1.3 * (1 - ε) * n⌋ ≤ m` and `(s_disp : ℝ) ≤ 2^(ε * n)`,
then every well-formed `B_2` circuit computing `f` has size `(C.size : ℝ) ≥ 3.9 * (1 - ε) * n - 4`! -/
theorem gkw21_theorem_5_2_part1_real {n m s_disp : Nat} {ε : ℝ}
    {f : (Fin n → Bool) → Bool}
    (hones : 2 ^ n ≤ 2 * (Finset.univ.filter fun x : Fin n → Bool => f x = true).card)
    (hdisp : IsVarietyDisperser n 16 m s_disp f)
    (hm : Nat.floor ((13 : ℝ) / 10 * (1 - ε) * (n : ℝ)) ≤ m)
    (hsd : (s_disp : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    {C : B2Circuit} (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ x : Fin n → Bool, C.eval (wordOfFin x) = f x) :
    (39 : ℝ) / 10 * (1 - ε) * (n : ℝ) - 4 ≤ (C.size : ℝ) := by
  by_contra hlt
  push Not at hlt
  -- If `1.3 * (1 - ε) * n < 1`, then `3.9 * (1 - ε) * n - 4 < -1 < 0 ≤ C.size`, immediate contradiction!
  have hx_ge1 : (1 : ℝ) ≤ (13 : ℝ) / 10 * (1 - ε) * (n : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (C.size : ℝ) := Nat.cast_nonneg _
    linarith
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; simp at hx_ge1; linarith
  let k := Nat.floor ((13 : ℝ) / 10 * (1 - ε) * (n : ℝ))
  have hk_pos : 1 ≤ k := Nat.le_floor (by simpa using hx_ge1)
  have hk_lt : (13 : ℝ) / 10 * (1 - ε) * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_lt_3k : (C.size : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have hs_nat : C.size + 2 ≤ 3 * k := by
    have hR : (C.size : ℝ) + 1 < (3 * k : Nat) := by push_cast; linarith
    have hN : C.size + 1 < 3 * k := by exact_mod_cast hR
    omega
  have hm_ge : max 1 ((C.size + 2) / 3) ≤ m := by
    have h1 : (C.size + 2) / 3 ≤ k := by omega
    omega
  have hones_half : 2 ^ (n - 1) ≤ (Finset.univ.filter fun x : Fin n → Bool => f x = true).card := by
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ r => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  have hnat := gkw21_theorem_5_2_part1_nat hn_pos hones_half hdisp hwf hvc hcomp hm_ge
  have hreal_lb : (2 : ℝ) ^ (39 * (n - 1)) ≤ (2 : ℝ) ^ (10 * C.size) * (s_disp : ℝ) ^ 39 := by
    exact_mod_cast hnat
  have hreal_ub : (2 : ℝ) ^ (10 * C.size) * (s_disp : ℝ) ^ 39 ≤
      (2 : ℝ) ^ ((10 * (C.size : ℝ)) + 39 * ε * (n : ℝ)) := by
    have hsd39 : (s_disp : ℝ) ^ 39 ≤ (2 : ℝ) ^ (39 * ε * (n : ℝ)) := by
      calc (s_disp : ℝ) ^ 39 ≤ ((2 : ℝ) ^ (ε * (n : ℝ))) ^ 39 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hsd 39
        _ = (2 : ℝ) ^ (ε * (n : ℝ) * (39 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ = (2 : ℝ) ^ (39 * ε * (n : ℝ)) := by ring_nf
    calc (2 : ℝ) ^ (10 * C.size) * (s_disp : ℝ) ^ 39
        ≤ (2 : ℝ) ^ (10 * C.size) * (2 : ℝ) ^ (39 * ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsd39 (by positivity)
      _ = (2 : ℝ) ^ ((10 * (C.size : ℝ)) + 39 * ε * (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num)]; push_cast; rfl
  have hexp_le : ((39 * (n - 1) : Nat) : ℝ) ≤ 10 * (C.size : ℝ) + 39 * ε * (n : ℝ) := by
    have h2 : (2 : ℝ) ^ ((39 * (n - 1) : Nat) : ℝ) ≤
        (2 : ℝ) ^ (10 * (C.size : ℝ) + 39 * ε * (n : ℝ)) := by
      rw [Real.rpow_natCast]; exact le_trans hreal_lb hreal_ub
    by_contra hgt; push Not at hgt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt
    linarith
  have hcast : ((39 * (n - 1) : Nat) : ℝ) = 39 * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hn_pos]; norm_num
  rw [hcast] at hexp_le
  linarith

/-- **Direct Quantitative Contrast (`GKW '21` `3.9n` Frontier vs. `FGHK '16` `3n` Frontier):**
For `ε = 1/5` (GKW '21's explicit `(16, 1.05n, 2^{0.2n})`-disperser open-problem target!),
`3.9(1 - 1/5)n - 4 = 3.12n - 4` strictly exceeds `3n` for all `n ≥ 34` (and hence strictly exceeds
`FGHK '16`'s `3n - 4d` bound); at `ε = 0`, `3.9n - 4 > 3n` for all `n ≥ 5`. -/
theorem gkw21_vs_fghk16_3_9n_frontier (n d : Nat) :
    (34 ≤ n → (3 * n - 4 * d : ℝ) < (39 : ℝ) / 10 * (1 - (1 : ℝ) / 5) * (n : ℝ) - 4) ∧
    (5 ≤ n → (3 * n - 4 * d : ℝ) < (39 : ℝ) / 10 * (n : ℝ) - 4) := by
  constructor <;> intro hn
  · have hnR : (34 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  · have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith

/-- Exact cardinality of `Monom n d`: equals `∑ i ∈ Finset.range (d + 1), Nat.choose n i`, and
is bounded above by `2 * d * n ^ d` whenever `1 ≤ d` and `1 ≤ n`. -/
theorem card_monom_le (n d : Nat) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Fintype.card (Monom n d) ≤ 2 * d * n ^ d := by
  classical
  have hcard_eq : Fintype.card (Monom n d) = ∑ i ∈ Finset.range (d + 1), Nat.choose n i := by
    rw [Fintype.card_subtype]
    have hpart : (Finset.univ.filter fun M : Finset (Fin n) => M.card ≤ d) =
        (Finset.range (d + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h => ⟨M.card, by omega, rfl⟩, fun ⟨i, hi, heq⟩ => by omega⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => by simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      exact hij (c1.symm.trans c2)
  have hchoose_le : ∀ (a b : Nat), Nat.choose a b ≤ a ^ b := by
    intro a b
    induction b generalizing a with
    | zero => simp
    | succ k ih =>
        cases a with
        | zero => simp
        | succ m =>
            have h1 := Nat.add_one_mul_choose_eq m k
            have h2 := ih m
            have h3 : (k + 1) * Nat.choose (m + 1) (k + 1) ≤ (k + 1) * (m + 1) ^ (k + 1) := by
              calc (k + 1) * Nat.choose (m + 1) (k + 1)
                  = (m + 1) * Nat.choose m k := by linarith
                _ ≤ (m + 1) * m ^ k := Nat.mul_le_mul_left _ h2
                _ ≤ (m + 1) * (m + 1) ^ k :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) k)
                _ = (m + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ (k + 1) * (m + 1) ^ (k + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
            exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
  rw [hcard_eq]
  have hsum_le : ∑ i ∈ Finset.range (d + 1), Nat.choose n i ≤ (d + 1) * n ^ d := by
    calc ∑ i ∈ Finset.range (d + 1), Nat.choose n i
        ≤ ∑ _i ∈ Finset.range (d + 1), n ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
          exact le_trans (hchoose_le n i) (Nat.pow_le_pow_right hn hid)
      _ = (d + 1) * n ^ d := by simp
  have hd2 : d + 1 ≤ 2 * d := by omega
  exact le_trans hsum_le (Nat.mul_le_mul_right _ hd2)

open Classical in
/-- **`Lemma 5.3` (GKW '21, Section 5.1 — Random Variety Dispersers & Unconditional Existence):**
For `1 ≤ d`, `1 ≤ n`, `1 ≤ m`, and `3 * d * m * n ^ d < s ≤ 2 ^ n`, the number of Boolean
functions on `n` bits that FAIL to be `(d, m, s)`-variety dispersers satisfies
`bad.card * 2 ^ (d * m * n ^ d) ≤ 2 ^ (2 ^ n)` (fraction `≤ 2 ^ (-(d * m * n ^ d))`), and in
particular a `(d, m, s)`-variety disperser exists unconditionally. -/
theorem gkw21_lemma_5_3_random_variety_disperser {n d m s : Nat}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : 3 * d * m * n ^ d < s) (hs_le : s ≤ 2 ^ n) :
    let bad := Finset.univ.filter fun f : (Fin n → Bool) → Bool => ¬ IsVarietyDisperser n d m s f
    bad.card * 2 ^ (d * m * n ^ d) ≤ 2 ^ (2 ^ n) ∧
    ∃ f : (Fin n → Bool) → Bool, IsVarietyDisperser n d m s f := by
  classical
  let bad := Finset.univ.filter fun f : (Fin n → Bool) → Bool => ¬ IsVarietyDisperser n d m s f
  -- Every `f ∈ bad` is constant `c` on some `m`-tuple variety `V(ps)` of size `> s`!
  let tupleVar (ps : Fin m → F2Poly n d) : Finset (Fin n → Bool) :=
    varietyOf (List.ofFn ps)
  let fiber (ps : Fin m → F2Poly n d) (c : Bool) : Finset ((Fin n → Bool) → Bool) :=
    Finset.univ.filter fun f => s < (tupleVar ps).card ∧ ∀ x ∈ tupleVar ps, f x = c
  -- Show `bad ⊆ biUnion` over all `(ps, c)`!
  have hsub : bad ⊆ (Finset.univ : Finset ((Fin m → F2Poly n d) × Bool)).biUnion
      fun p => fiber p.1 p.2 := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2
    dsimp only [IsVarietyDisperser] at hnot
    push Not at hnot
    obtain ⟨V, ⟨ps, hps_len, rfl⟩, hcard, hconst⟩ := hnot
    -- Pad `ps` with zero polynomials to length `m` (`evalPoly 0 x = 0` leaves the variety unchanged!).
    let psM : Fin m → F2Poly n d := fun i =>
      if h : i.val < ps.length then ps[i.val]'h else 0
    have hVeq : tupleVar psM = varietyOf ps := by
      ext x
      simp only [tupleVar, varietyOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn]
      constructor
      · intro h p hp
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
        have hi : idx < m := by omega
        have := h (psM ⟨idx, hi⟩) ⟨⟨idx, hi⟩, rfl⟩
        simpa [psM, hidx] using this
      · intro h p ⟨i, hpi⟩
        subst hpi
        dsimp only [psM]
        split_ifs with hi
        · exact h _ (List.getElem_mem hi)
        · exact evalPoly_zero x
    have hne : (varietyOf ps).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := hne
    refine Finset.mem_biUnion.mpr ⟨(psM, f x0), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVeq.symm ▸ hcard, fun x hx => ?_⟩⟩
    exact hconst x (hVeq ▸ hx) x0 hx0
  -- Bound each fiber cardinality by `2 ^ (2 ^ n - s)`!
  have hfiber_le : ∀ p : (Fin m → F2Poly n d) × Bool, (fiber p.1 p.2).card ≤ 2 ^ (2 ^ n - s) := by
    intro ⟨ps, c⟩
    by_cases hgt : s < (tupleVar ps).card
    · let V := tupleVar ps
      let complV : Finset (Fin n → Bool) := Finset.univ \ V
      have hcard_c : complV.card = 2 ^ n - V.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      -- Inject `fiber ps c` into `(complV → Bool)` by restricting `f` to `complV`!
      have hinj : (fiber ps c).card ≤ Fintype.card (complV → Bool) := by
        refine Finset.card_le_card_of_injOn (fun f (x : complV) => f x.val)
          (fun _ _ => Finset.mem_univ _) (fun f₁ hf₁ f₂ hf₂ heq => ?_)
        have hc₁ := (Finset.mem_filter.mp hf₁).2.2
        have hc₂ := (Finset.mem_filter.mp hf₂).2.2
        funext x
        by_cases hxV : x ∈ V
        · exact (hc₁ x hxV).trans (hc₂ x hxV).symm
        · have hxc : x ∈ complV := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxV⟩
          exact congrFun heq ⟨x, hxc⟩
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard_c] at hinj
      have hexp_le : 2 ^ n - V.card ≤ 2 ^ n - s := by dsimp only [V]; omega
      exact le_trans hinj (Nat.pow_le_pow_right (by omega) hexp_le)
    · have hemp : fiber ps c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf =>
        hgt (Finset.mem_filter.mp hf).2.1
      rw [hemp]; simp
  have hbad_le : bad.card ≤ (2 ^ (Fintype.card (Monom n d))) ^ m * 2 * 2 ^ (2 ^ n - s) := by
    have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h2 : ∑ p : (Fin m → F2Poly n d) × Bool, (fiber p.1 p.2).card ≤
        Fintype.card ((Fin m → F2Poly n d) × Bool) * 2 ^ (2 ^ n - s) := by
      calc ∑ p : (Fin m → F2Poly n d) × Bool, (fiber p.1 p.2).card
          ≤ ∑ _p : (Fin m → F2Poly n d) × Bool, 2 ^ (2 ^ n - s) :=
            Finset.sum_le_sum fun p _ => hfiber_le p
        _ = Fintype.card ((Fin m → F2Poly n d) × Bool) * 2 ^ (2 ^ n - s) := by simp
    have hcard_p : Fintype.card ((Fin m → F2Poly n d) × Bool) =
        (2 ^ Fintype.card (Monom n d)) ^ m * 2 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, ZMod.card]
    rw [hcard_p] at h2
    exact le_trans h1 h2
  have hmon := card_monom_le n d hd hn
  have hbound : bad.card * 2 ^ (d * m * n ^ d) ≤ 2 ^ (2 ^ n) := by
    have hexp : m * Fintype.card (Monom n d) + 1 + (2 ^ n - s) + d * m * n ^ d ≤ 2 ^ n := by
      have hm_mon : m * Fintype.card (Monom n d) ≤ 2 * d * m * n ^ d := by
        calc m * Fintype.card (Monom n d) ≤ m * (2 * d * n ^ d) := Nat.mul_le_mul_left m hmon
          _ = 2 * d * m * n ^ d := by ring
      have h3split : 3 * d * m * n ^ d = 2 * d * m * n ^ d + d * m * n ^ d := by ring
      omega
    calc bad.card * 2 ^ (d * m * n ^ d)
        ≤ ((2 ^ Fintype.card (Monom n d)) ^ m * 2 * 2 ^ (2 ^ n - s)) * 2 ^ (d * m * n ^ d) :=
          Nat.mul_le_mul_right _ hbad_le
      _ = 2 ^ (m * Fintype.card (Monom n d) + 1 + (2 ^ n - s) + d * m * n ^ d) := by
          rw [← pow_mul, mul_comm (Fintype.card (Monom n d)) m, ← pow_succ, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) hexp
  refine ⟨hbound, ?_⟩
  have hpow_ge2 : 2 ≤ 2 ^ (d * m * n ^ d) := by
    have hpos : 1 ≤ d * m * n ^ d := by
      have hnd : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
      nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d * m * n ^ d) := Nat.pow_le_pow_right (by omega) hpos
  have hstrict : bad.card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    have huniv : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = 2 ^ (2 ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [huniv]
    have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  have hdisp : IsVarietyDisperser n d m s f := by
    by_contra hno
    exact hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hno⟩)
  exact ⟨f, hdisp⟩

/-! ### Section 4: `Lemma 5.4` (Low-Degree Correlation → Disperser) & Parseval's Identity -/

/-- Exact integer-scaled signed agreement `∑_x (-1)^{f(x) ⊕ g(x)} ∈ ℤ`. -/
def signedBias {n : Nat} (f g : (Fin n → Bool) → Bool) : ℤ :=
  ∑ x : Fin n → Bool, if f x = g x then (1 : ℤ) else -1

/-- Real correlation `Cor(f, g) = |Pr_x[f(x) = g(x)] - Pr_x[f(x) ≠ g(x)]| = |signedBias f g| / 2^n`. -/
noncomputable def corReal {n : Nat} (f g : (Fin n → Bool) → Bool) : ℝ :=
  |(signedBias f g : ℝ)| / (2 : ℝ) ^ n

/-- Boolean output `decide (evalPoly P x = 1)` of a degree-`≤ d` `F_2` polynomial. -/
def polyToBool {n d : Nat} (P : F2Poly n d) (x : Fin n → Bool) : Bool :=
  decide (evalPoly P x = 1)

/-- `Cor(f, d) ≤ ε`: `f` has correlation at most `ε` with every degree-`≤ d` `F_2` polynomial. -/
def DegCorLe (n d : Nat) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ P : F2Poly n d, corReal f (polyToBool P) ≤ ε

/-- Sign character `(-1)^b ∈ {1, -1} ⊂ ℤ` of `z : ZMod 2`. -/
def zmod2Sign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

/-- Multiplicativity of `zmod2Sign` over `ZMod 2` addition. -/
theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

/-- `zmod2Sign` of a finite sum equals the product of signs. -/
theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zmod2Sign]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

/-- **Fourier Indicator Identity for Algebraic Varieties (`main.tex` Eq. `eq:and fourier`):**
For any `k`-tuple of polynomials `q : Fin k → F2Poly n d` and `x : Fin n → Bool`,
`∑ S : Finset (Fin k), zmod2Sign (evalPoly (∑ i ∈ S, q i) x) = if ∀ i, evalPoly (q i) x = 0 then 2^k else 0`. -/
theorem fourier_variety_indicator {n d k : Nat} (q : Fin k → F2Poly n d) (x : Fin n → Bool) :
    (∑ S : Finset (Fin k), zmod2Sign (evalPoly (∑ i ∈ S, q i) x)) =
      if ∀ i : Fin k, evalPoly (q i) x = 0 then (2 : ℤ) ^ k else 0 := by
  classical
  have hprod : ∏ i : Fin k, (zmod2Sign (evalPoly (q i) x) + 1) =
      if ∀ i : Fin k, evalPoly (q i) x = 0 then (2 : ℤ) ^ k else 0 := by
    by_cases hall : ∀ i : Fin k, evalPoly (q i) x = 0
    · simp only [eq_true hall, ↓reduceIte]
      trans (∏ _i : Fin k, (2 : ℤ))
      · refine Finset.prod_congr rfl fun i _ => by rw [hall i]; rfl
      · simp
    · simp only [eq_false hall, ↓reduceIte]
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      dsimp only [zmod2Sign]; simp [hi0]
  rw [← hprod, Finset.prod_add]
  have hp : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
  rw [hp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [evalPoly_sum, zmod2Sign_sum]
  simp

/-- **`Lemma 5.4` (GKW '21, Section 5.2 — Low-Degree Correlation Implies Variety Disperser):**
If `Cor(f, d) ≤ ε` (`0 ≤ ε`), then for every `d`-variety `V ⊆ F_2^n` with `(V.card : ℝ) > ε * 2^n`,
`f` is non-constant on `V`. (Consequently, for any `s : Nat` with `ε * 2^n ≤ s`, `f` is a
`(d, ∞, s)`-variety disperser.) -/
theorem gkw21_lemma_5_4_cor_to_disperser {n d : Nat} {f : (Fin n → Bool) → Bool} {ε : ℝ}
    (hcor : DegCorLe n d f ε) :
    (∀ V : Finset (Fin n → Bool), IsDVariety n d V → ε * (2 : ℝ) ^ n < (V.card : ℝ) →
      ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y) ∧
    (∀ s : Nat, ε * (2 : ℝ) ^ n ≤ (s : ℝ) → IsFullVarietyDisperser n d s f) := by
  classical
  have hmain : ∀ V : Finset (Fin n → Bool), IsDVariety n d V → ε * (2 : ℝ) ^ n < (V.card : ℝ) →
      ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y := by
    intro V ⟨ps, hVeq⟩ hcard
    let k := ps.length
    let q : Fin k → F2Poly n d := fun i => ps[i.val]'i.isLt
    have hV_iff : ∀ x : Fin n → Bool, x ∈ V ↔ ∀ i : Fin k, evalPoly (q i) x = 0 := by
      intro x; rw [hVeq]; simp only [varietyOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i; exact h _ (List.getElem_mem i.isLt)
      · intro h p hp; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp; exact h ⟨idx, hidx⟩
    -- Prove `2^k * ∑_{x ∈ V} (-1)^{f(x)} = ∑_{S ⊆ Fin k} signedBias f (polyToBool (∑_{i ∈ S} q i))`!
    let fSign : (Fin n → Bool) → ℤ := fun x => if f x then -1 else 1
    have hbias_eq : ∀ P : F2Poly n d,
        signedBias f (polyToBool P) = ∑ x : Fin n → Bool, fSign x * zmod2Sign (evalPoly P x) := by
      intro P
      unfold signedBias
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if f x = decide (evalPoly P x = 1) then (1 : ℤ) else -1) =
        (if f x then -1 else 1) * (if evalPoly P x = 0 then 1 else -1)
      generalize evalPoly P x = z
      fin_cases z <;> cases f x <;> decide
    have hident : ((2 : ℤ) ^ k) * (∑ x ∈ V, fSign x) =
        ∑ S : Finset (Fin k), signedBias f (polyToBool (∑ i ∈ S, q i)) := by
      simp_rw [hbias_eq]
      rw [Finset.sum_comm]
      calc (2 : ℤ) ^ k * ∑ x ∈ V, fSign x
          = ∑ x ∈ V, fSign x * (2 : ℤ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin n → Bool, fSign x * (if ∀ i : Fin k, evalPoly (q i) x = 0 then (2 : ℤ) ^ k else 0) := by
              simp_rw [mul_ite, mul_zero]
              rw [← Finset.sum_filter (p := fun x => ∀ i : Fin k, evalPoly (q i) x = 0)]
              have h1 : (Finset.univ.filter fun x : Fin n → Bool => ∀ i : Fin k, evalPoly (q i) x = 0) = V := by
                ext x; simp [hV_iff]
              rw [h1]
        _ = ∑ x : Fin n → Bool, ∑ S : Finset (Fin k), fSign x * zmod2Sign (evalPoly (∑ i ∈ S, q i) x) := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [← Finset.mul_sum, fourier_variety_indicator q x]
    -- Suppose `f` were constant `c` on `V`: then `|∑_{x ∈ V} fSign x| = V.card`!
    by_contra hconst
    push Not at hconst
    have hne : V.Nonempty := by
      have h0 : (0 : ℝ) ≤ ε * (2 : ℝ) ^ n := by
        have hε : 0 ≤ ε := le_trans (by dsimp only [corReal]; positivity) (hcor 0)
        positivity
      have hpos : (0 : ℝ) < (V.card : ℝ) := lt_of_le_of_lt h0 hcard
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨x0, hx0⟩ := hne
    have habs_V : |(∑ x ∈ V, (fSign x : ℝ))| = (V.card : ℝ) := by
      have hall : ∀ x ∈ V, (fSign x : ℝ) = (fSign x0 : ℝ) := fun x hx => by
        dsimp only [fSign]; rw [hconst x hx x0 hx0]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, abs_mul]
      have h1 : |(fSign x0 : ℝ)| = 1 := by dsimp only [fSign]; cases f x0 <;> norm_num
      rw [h1, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    have hidentR : ((2 : ℝ) ^ k) * (∑ x ∈ V, (fSign x : ℝ)) =
        ∑ S : Finset (Fin k), (signedBias f (polyToBool (∑ i ∈ S, q i)) : ℝ) := by
      exact_mod_cast hident
    have htri : ((2 : ℝ) ^ k) * (V.card : ℝ) ≤ (2 : ℝ) ^ k * (ε * (2 : ℝ) ^ n) := by
      calc ((2 : ℝ) ^ k) * (V.card : ℝ)
          = |((2 : ℝ) ^ k) * (∑ x ∈ V, (fSign x : ℝ))| := by
              rw [abs_mul, abs_of_nonneg (by positivity), habs_V]
        _ = |∑ S : Finset (Fin k), (signedBias f (polyToBool (∑ i ∈ S, q i)) : ℝ)| := by rw [hidentR]
        _ ≤ ∑ S : Finset (Fin k), |(signedBias f (polyToBool (∑ i ∈ S, q i)) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S : Finset (Fin k), ε * (2 : ℝ) ^ n := by
              refine Finset.sum_le_sum fun S _ => ?_
              have hS := hcor (∑ i ∈ S, q i)
              dsimp only [corReal] at hS
              exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hS
        _ = (2 : ℝ) ^ k * (ε * (2 : ℝ) ^ n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
    have hle := le_of_mul_le_mul_left htri (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
    linarith
  exact ⟨hmain, fun s hs V hV hcard => hmain V hV (lt_of_le_of_lt hs (Nat.cast_lt.mpr hcard))⟩

/-- Linear parity polynomial `P_S(x) = ∑_{i ∈ S} x_i` as a degree-`≤ 1` `F2Poly n 1`. -/
def linearParityPoly {n : Nat} (S : Finset (Fin n)) : F2Poly n 1 :=
  fun M => if ∃ i ∈ S, M.val = {i} then 1 else 0

/-- `evalPoly (linearParityPoly S) x` equals `∑ i ∈ S, (if x i then 1 else 0)` in `ZMod 2`. -/
theorem evalPoly_linearParityPoly {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    evalPoly (linearParityPoly S) x = ∑ i ∈ S, if x i then (1 : ZMod 2) else 0 := by
  classical
  dsimp only [evalPoly, linearParityPoly]
  simp_rw [ite_mul, zero_mul, one_mul]
  rw [← Finset.sum_filter (p := fun M : Monom n 1 => ∃ i ∈ S, M.val = {i})]
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ => (⟨{i}, by simp⟩ : Monom n 1)) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩
  · intro i₁ _ i₂ _ h; exact Finset.singleton_injective (congrArg Subtype.val h)
  · intro M hM
    obtain ⟨i, hi, hMeq⟩ := (Finset.mem_filter.mp hM).2
    exact ⟨i, hi, Subtype.ext hMeq.symm⟩
  · intro i _; simp [evalMonom]

/-- **Exact Integer Parseval's Identity for Boolean Functions:**
`∑ S : Finset (Fin n), (signedBias f (polyToBool (linearParityPoly S))) ^ 2 = (2 ^ n) ^ 2`. -/
theorem gkw21_parseval_exact_int {n : Nat} (f : (Fin n → Bool) → Bool) :
    (∑ S : Finset (Fin n), (signedBias f (polyToBool (linearParityPoly S))) ^ 2) =
      ((2 : ℤ) ^ n) ^ 2 := by
  classical
  let fSign : (Fin n → Bool) → ℤ := fun x => if f x then -1 else 1
  let bitZ : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hbias_eq : ∀ S : Finset (Fin n),
      signedBias f (polyToBool (linearParityPoly S)) =
        ∑ x : Fin n → Bool, fSign x * zmod2Sign (∑ i ∈ S, bitZ (x i)) := by
    intro S
    unfold signedBias
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if f x = decide (evalPoly (linearParityPoly S) x = 1) then (1 : ℤ) else -1) =
      (if f x then -1 else 1) * zmod2Sign (∑ i ∈ S, bitZ (x i))
    rw [evalPoly_linearParityPoly]
    change (if f x = decide ((∑ i ∈ S, bitZ (x i)) = 1) then (1 : ℤ) else -1) =
      (if f x then -1 else 1) * (if (∑ i ∈ S, bitZ (x i)) = 0 then 1 else -1)
    generalize (∑ i ∈ S, bitZ (x i)) = z
    fin_cases z <;> cases f x <;> decide
  have horth : ∀ x y : Fin n → Bool,
      (∑ S : Finset (Fin n), zmod2Sign (∑ i ∈ S, bitZ (x i)) * zmod2Sign (∑ i ∈ S, bitZ (y i))) =
        if x = y then (2 : ℤ) ^ n else 0 := by
    intro x y
    have hprod : ∏ i : Fin n, (zmod2Sign (bitZ (x i) + bitZ (y i)) + 1) =
        if x = y then (2 : ℤ) ^ n else 0 := by
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]
        have h1 : ∀ i : Fin n, zmod2Sign (bitZ (x i) + bitZ (x i)) + 1 = 2 := fun i => by
          dsimp only [bitZ, zmod2Sign]; cases x i <;> decide
        simp [h1]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra hno; push Not at hno; exact hxy (funext hno)
        obtain ⟨i0, hi0⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        dsimp only [bitZ, zmod2Sign]; cases hx : x i0 <;> cases hy : y i0 <;> simp_all
    rw [← hprod, Finset.prod_add]
    have hp : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
    rw [hp]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← zmod2Sign_add, ← Finset.sum_add_distrib, zmod2Sign_sum]
    simp
  simp_rw [hbias_eq, sq]
  calc ∑ S : Finset (Fin n),
        (∑ x : Fin n → Bool, fSign x * zmod2Sign (∑ i ∈ S, bitZ (x i))) *
        (∑ y : Fin n → Bool, fSign y * zmod2Sign (∑ i ∈ S, bitZ (y i)))
      = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (fSign x * fSign y) * (zmod2Sign (∑ i ∈ S, bitZ (x i)) * zmod2Sign (∑ i ∈ S, bitZ (y i))) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (fSign x * fSign y) *
          ∑ S : Finset (Fin n), zmod2Sign (∑ i ∈ S, bitZ (x i)) * zmod2Sign (∑ i ∈ S, bitZ (y i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (fSign x * fSign y) * (if x = y then (2 : ℤ) ^ n else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [horth x y]
    _ = ∑ x : Fin n → Bool, (fSign x * fSign x) * (2 : ℤ) ^ n := by
        refine Finset.sum_congr rfl fun x _ => by simp
    _ = ∑ _x : Fin n → Bool, (2 : ℤ) ^ n := by
        refine Finset.sum_congr rfl fun x _ => by dsimp only [fSign]; cases f x <;> norm_num
    _ = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; rfl

/-- **Parseval Correlation Barrier (`GKW '21` Section 5.2 Footnote):**
Every Boolean function `f : F_2^n → {0, 1}` has correlation at least `2 ^ (-n / 2)` with some
linear (degree-`≤ 1`) parity polynomial `P : F2Poly n 1`! -/
theorem gkw21_parseval_linear_cor_lb {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ S : Finset (Fin n),
      (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ corReal f (polyToBool (linearParityPoly S)) := by
  classical
  -- Pigeonhole on the `2^n` subsets `S`: some `S` has `(signedBias f (parity S))^2 ≥ 2^n`!
  have hex : ∃ S : Finset (Fin n),
      (2 : ℤ) ^ n ≤ (signedBias f (polyToBool (linearParityPoly S))) ^ 2 := by
    by_contra hno
    push Not at hno
    have hlt : (∑ S : Finset (Fin n), (signedBias f (polyToBool (linearParityPoly S))) ^ 2) <
        ∑ _S : Finset (Fin n), (2 : ℤ) ^ n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun S _ => hno S
    have hcard : (∑ _S : Finset (Fin n), (2 : ℤ) ^ n) = ((2 : ℤ) ^ n) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, sq]
      push_cast; rfl
    rw [gkw21_parseval_exact_int f, hcard] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨S, hS⟩ := hex
  refine ⟨S, ?_⟩
  have hSR : (2 : ℝ) ^ n ≤ |(signedBias f (polyToBool (linearParityPoly S)) : ℝ)| ^ 2 := by
    rw [sq_abs]; exact_mod_cast hS
  have hsq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 ≤ (corReal f (polyToBool (linearParityPoly S))) ^ 2 := by
    dsimp only [corReal]
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    have hneg : -(n : ℝ) / 2 * (2 : Nat) = -(n : ℝ) := by push_cast; ring
    rw [hneg, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by ring
      _ ≤ |(signedBias f (polyToBool (linearParityPoly S)) : ℝ)| ^ 2 * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hSR (by positivity)
  have hnonneg : 0 ≤ corReal f (polyToBool (linearParityPoly S)) := by dsimp only [corReal]; positivity
  nlinarith [sq_nonneg (corReal f (polyToBool (linearParityPoly S)) - (2 : ℝ) ^ (-(n : ℝ) / 2)),
    show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) by positivity]

end PNP.GKW21VarietyDisperserAndIPBoundsTheorem
