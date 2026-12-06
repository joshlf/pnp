/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LMSPathwidthSETHReductionCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base-`q` Block Encoding & SETH-Tight `q`-Coloring Pathwidth Lower Bounds (LMS '11/'18)

Companion to `PNP.LMSPathwidthSETHReductionCore`, formalizing the base-`q` block encoding and
`q`-Coloring pathwidth lower bounds of Lokshtanov, Marx, and Saurabh (*SODA '11*,
`doi:10.1137/1.9781611973082.61`; *ACM Trans. Algorithms* 14(2):13, 2018, `doi:10.1145/3170442`,
`arXiv:1007.5450`):

1. **Computable Base-`q` Block Encoding & Unified Constraint Compiler (`Section 1`):**
   - `encodeBaseQ` and `decodeBaseQ` mapping `b`-bit Boolean blocks injectively into `g`-digit
     base-`q` vectors whenever `2 ^ b ≤ q ^ g`, with exact left-inverse proof
     `decodeBaseQ_encodeBaseQ`.
   - Unified `k`-CNF compiler `cnfToBlockConstraints` turning any `k`-CNF on `n` variables into a
     linear-size list of forbidden base-`q` digit tuples over `P = ⌈n / b⌉ · g` coordinates.

2. **`(q - ε)^{pw}` `q`-Coloring & `(3 - ε)^{pw}` `3`-Coloring under `SETH` (`Section 2`):**
   - Constant-width `6`-vertex-per-step `q`-Coloring forbidding chain (`forbidColorGraph`) over a
     `K_q` palette clique (`q ≥ 3`) with `HasPathWidth ≤ P + q + 6`.
   - Proves `not_inBaseTime_pwKCol_of_seth` (`(q - ε)^{pw}` for every `q ≥ 3`) and specializes to
     `not_inBaseTime_pw3Col_of_seth` (`(3 - ε)^{pw}` for `3`-Coloring).

## Scope Boundary

Every `SETH` lower bound here is conditional on `SETH M` and polynomial-time implementability of
the explicit reductions in the abstract `TimeModel M`; no unconditional `P ≠ NP` claim is made.
-/

set_option autoImplicit false

namespace PNP.LMSBlockEncodingColoringCore

open scoped BigOperators
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsProperKColoring IsKColorable)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet)
open PNP.GraphBranchWidthAndTreeWidthCore (FiniteHypergraph HasTreeWidth treeWidth)
open PNP.LMSPathwidthSETHReductionCore

/-! ## Section 1: Computable Base-`q` Block Encoding & Unified Constraint Compiler -/

/-- Expand a natural number `m` into `g` base-`q` digits (`q ≥ 1`), least-significant digit first. -/
def natToDigits (q g : ℕ) (hq : 1 ≤ q) (m : ℕ) : Fin g → Fin q :=
  fun j => ⟨(m / q ^ j.val) % q, Nat.mod_lt _ (by omega)⟩

/-- Evaluate a `g`-digit base-`q` tuple back into a natural number. -/
def digitsToNat {q g : ℕ} (d : Fin g → Fin q) : ℕ :=
  ∑ j : Fin g, (d j).val * q ^ j.val

/-- `digitsToNat d < q ^ g` for every `d : Fin g → Fin q`. -/
theorem digitsToNat_lt_pow : ∀ {q g : ℕ} (d : Fin g → Fin q), digitsToNat d < q ^ g
  | _, 0, _ => by simp [digitsToNat]
  | q, g + 1, d => by
      unfold digitsToNat
      rw [Fin.sum_univ_castSucc, pow_succ]
      have ih : digitsToNat (fun j : Fin g => d j.castSucc) < q ^ g :=
        digitsToNat_lt_pow (fun j : Fin g => d j.castSucc)
      have hlast : (d (Fin.last g)).val + 1 ≤ q := (d (Fin.last g)).isLt
      have hmul : ((d (Fin.last g)).val + 1) * q ^ g ≤ q * q ^ g :=
        Nat.mul_le_mul_right _ hlast
      dsimp only [digitsToNat] at ih
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      have hring : ((d (Fin.last g)).val + 1) * q ^ g =
          (d (Fin.last g)).val * q ^ g + q ^ g := by ring
      have hcomm : q * q ^ g = q ^ g * q := by ring
      omega

/-- Exact left-inverse: `digitsToNat (natToDigits q g hq m) = m` for every `m < q ^ g`. -/
theorem digitsToNat_natToDigits (q : ℕ) (hq : 1 ≤ q) :
    ∀ (g m : ℕ), m < q ^ g → digitsToNat (natToDigits q g hq m) = m
  | 0, m, hm => by simp at hm; simp [digitsToNat, hm]
  | g + 1, m, hm => by
      unfold digitsToNat
      rw [Fin.sum_univ_succ]
      have hqpos : 0 < q := by omega
      have hdiv_lt : m / q < q ^ g := by
        rw [pow_succ'] at hm
        exact Nat.div_lt_of_lt_mul hm
      have ih := digitsToNat_natToDigits q hq g (m / q) hdiv_lt
      have hshift : ∀ j : Fin g,
          (natToDigits q (g + 1) hq m j.succ).val * q ^ j.succ.val =
            q * ((natToDigits q g hq (m / q) j).val * q ^ j.val) := by
        intro j
        simp only [natToDigits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul,
          Nat.mul_comm q (q ^ j.val)]
        ring
      have hsum : ∑ j : Fin g, (natToDigits q (g + 1) hq m j.succ).val * q ^ j.succ.val =
          q * digitsToNat (natToDigits q g hq (m / q)) := by
        unfold digitsToNat
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hshift j
      rw [hsum, ih]
      simp only [natToDigits, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
      have hdm := Nat.div_add_mod m q
      omega

/-- Exact right-inverse: `natToDigits q g hq (digitsToNat d) = d`. -/
theorem natToDigits_digitsToNat (q : ℕ) (hq : 1 ≤ q) :
    ∀ {g : ℕ} (d : Fin g → Fin q), natToDigits q g hq (digitsToNat d) = d
  | 0, d => funext fun j => j.elim0
  | g + 1, d => by
      have hqpos : 0 < q := by omega
      have hdecomp : digitsToNat d =
          (d 0).val + q * digitsToNat (fun j : Fin g => d j.succ) := by
        unfold digitsToNat
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hmod0 : digitsToNat d % q = (d 0).val := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0).isLt]
      have hdiv0 : digitsToNat d / q = digitsToNat (fun j : Fin g => d j.succ) := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt (d 0).isLt, Nat.zero_add]
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · apply Fin.ext; simp [natToDigits, hmod0]
      · have ih := congrFun (natToDigits_digitsToNat q hq (fun k : Fin g => d k.succ)) i
        apply Fin.ext
        have hEq := congrArg Fin.val ih
        simp only [natToDigits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv0] at hEq ⊢
        exact hEq

/-- Pack `b` Boolean bits into a natural number `< 2 ^ b`. -/
def bitsToNat {b : ℕ} (bits : Fin b → Bool) : ℕ :=
  digitsToNat (q := 2) fun j => ⟨if bits j then 1 else 0, by split_ifs <;> omega⟩

/-- Unpack the low `b` bits of `m : ℕ`. -/
def natToBits (b m : ℕ) : Fin b → Bool :=
  fun j => decide ((m / 2 ^ j.val) % 2 = 1)

/-- `bitsToNat bits < 2 ^ b`. -/
theorem bitsToNat_lt_two_pow {b : ℕ} (bits : Fin b → Bool) : bitsToNat bits < 2 ^ b :=
  digitsToNat_lt_pow _

/-- Exact left-inverse: `natToBits b (bitsToNat bits) = bits`. -/
theorem natToBits_bitsToNat {b : ℕ} (bits : Fin b → Bool) : natToBits b (bitsToNat bits) = bits := by
  funext j
  have h := congrFun (natToDigits_digitsToNat 2 (by omega)
    (fun i : Fin b => (⟨if bits i then 1 else 0, by split_ifs <;> omega⟩ : Fin 2))) j
  have hv := congrArg Fin.val h
  dsimp only [natToDigits, bitsToNat] at hv
  dsimp only [natToBits, bitsToNat]
  rw [hv]
  cases bits j <;> decide

/-- Exact right-inverse: `bitsToNat (natToBits b m) = m` for `m < 2 ^ b`. -/
theorem bitsToNat_natToBits {b m : ℕ} (hm : m < 2 ^ b) : bitsToNat (natToBits b m) = m := by
  have h := digitsToNat_natToDigits 2 (by omega) b m hm
  unfold bitsToNat
  have heq : (fun j : Fin b => (⟨if natToBits b m j then 1 else 0, by split_ifs <;> omega⟩ : Fin 2)) =
      natToDigits 2 b (by omega) m := by
    funext j
    apply Fin.ext
    dsimp only [natToBits, natToDigits]
    have hmod : (m / 2 ^ j.val) % 2 = 0 ∨ (m / 2 ^ j.val) % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq]; exact h

/-- **Computable Base-`q` Block Encoder (`encodeBaseQ`):** encodes `b` Boolean bits into `g` base-`q`
digits (`2 ^ b ≤ q ^ g`). -/
def encodeBaseQ (q b g : ℕ) (hq : 1 ≤ q) (bits : Fin b → Bool) : Fin g → Fin q :=
  natToDigits q g hq (bitsToNat bits)

/-- **Computable Base-`q` Block Decoder (`decodeBaseQ`):** decodes `g` base-`q` digits back into
`b` Boolean bits. -/
def decodeBaseQ (q b g : ℕ) (d : Fin g → Fin q) : Fin b → Bool :=
  natToBits b (digitsToNat d)

/-- **Exact Block-Encoding Inversion (`decodeBaseQ_encodeBaseQ`):**
whenever `2 ^ b ≤ q ^ g`, `decodeBaseQ q b g (encodeBaseQ q b g hq bits) = bits`. -/
theorem decodeBaseQ_encodeBaseQ {q b g : ℕ} (hq : 1 ≤ q) (h2b : 2 ^ b ≤ q ^ g)
    (bits : Fin b → Bool) : decodeBaseQ q b g (encodeBaseQ q b g hq bits) = bits := by
  unfold decodeBaseQ encodeBaseQ
  have hlt : bitsToNat bits < q ^ g := lt_of_lt_of_le (bitsToNat_lt_two_pow bits) h2b
  rw [digitsToNat_natToDigits q hq g (bitsToNat bits) hlt]
  exact natToBits_bitsToNat bits

/-- Number of `b`-bit blocks needed to cover `n` Boolean variables: `⌈n / b⌉ = (n + b - 1) / b`. -/
def numBlocks (n b : ℕ) : ℕ := (n + b - 1) / b

/-- Block covering bound: `n ≤ numBlocks n b * b` whenever `1 ≤ b`. -/
theorem le_numBlocks_mul {n b : ℕ} (hb : 1 ≤ b) : n ≤ numBlocks n b * b := by
  unfold numBlocks
  have h := Nat.div_add_mod (n + b - 1) b
  have hm := Nat.mod_lt (n + b - 1) (by omega : 0 < b)
  have hcomm : b * ((n + b - 1) / b) = (n + b - 1) / b * b := Nat.mul_comm _ _
  omega

/-- Linear block-count upper bound: `b * numBlocks n b ≤ n + b - 1` (hence `≤ n + b`). -/
theorem mul_numBlocks_le (n b : ℕ) : b * numBlocks n b ≤ n + b := by
  unfold numBlocks
  have h := Nat.mul_div_le (n + b - 1) b
  omega

/-- Coordinate index of digit `j : Fin g` inside block `i : Fin B` of `B * g` total digits. -/
def blockDigit {B g : ℕ} (i : Fin B) (j : Fin g) : Fin (B * g) :=
  ⟨i.val * g + j.val, by
    have h1 : i.val + 1 ≤ B := i.isLt
    calc i.val * g + j.val < i.val * g + g := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * g := by rw [Nat.succ_mul]
      _ ≤ B * g := Nat.mul_le_mul_right g h1⟩

/-- A forbidden assignment constraint on `P` base-`q` coordinates: a list of `(coord, color)` pairs
that may not all occur simultaneously. -/
abbrev BlockConstraint (P q : ℕ) : Type := List (Fin P × Fin q)

/-- Assignment `d : Fin P → Fin q` avoids constraint `C` when at least one coordinate disagrees. -/
def AvoidsConstraint {P q : ℕ} (d : Fin P → Fin q) (C : BlockConstraint P q) : Prop :=
  ∃ p ∈ C, d p.1 ≠ p.2

/-- Assignment `d` avoids every constraint in `cs`. -/
def AvoidsAll {P q : ℕ} (d : Fin P → Fin q) (cs : List (BlockConstraint P q)) : Prop :=
  ∀ C ∈ cs, AvoidsConstraint d C

/-- Invalid-codeword constraints forbidding every block value `m ∈ [2^b, q^g)` on block `i`. -/
def blockValidityConstraints (q b g B : ℕ) (hq : 1 ≤ q) : List (BlockConstraint (B * g) q) :=
  (List.finRange B).flatMap fun i =>
    ((List.range (q ^ g)).filter fun m => decide (2 ^ b ≤ m)).map fun m =>
      (List.finRange g).map fun j => (blockDigit i j, natToDigits q g hq m j)

/-- Distinct blocks touched by literals of clause `C`. -/
def clauseBlocks {n b : ℕ} (hb : 1 ≤ b) (C : Clause n) : List (Fin (numBlocks n b)) :=
  (C.sort.map fun ℓ =>
    ⟨ℓ.var.val / b, by
      have hle : n ≤ numBlocks n b * b := le_numBlocks_mul hb
      have hlt : ℓ.var.val < numBlocks n b * b := lt_of_lt_of_le ℓ.var.isLt hle
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩).dedup

/-- Decode packed block-value index `t < (2 ^ b) ^ r` into its `j`-th `b`-bit block value. -/
def unpackBlockVal (b t j : ℕ) : ℕ := (t / (2 ^ b) ^ j) % 2 ^ b

/-- Test whether packed block assignment `t` on `blks` falsifies every literal of clause `C`. -/
def falsifiesClause {n b : ℕ} (hb : 1 ≤ b) (blks : List (Fin (numBlocks n b))) (C : Clause n)
    (t : ℕ) : Bool :=
  C.sort.all fun ℓ =>
    match blks.findIdx? fun bi => decide (bi.val = ℓ.var.val / b) with
    | some idx => decide (natToBits b (unpackBlockVal b t idx)
        ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩ ≠ ℓ.val)
    | none => false

/-- Clause constraints forbidding every valid `b`-bit assignment on `clauseBlocks hb C` that
falsifies clause `C`. -/
def clauseBlockConstraints {n : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b) (C : Clause n) :
    List (BlockConstraint (numBlocks n b * g) q) :=
  let blks := clauseBlocks hb C
  ((List.range ((2 ^ b) ^ blks.length)).filter fun t =>
    C.sort.all fun ℓ =>
      match blks.findIdx? fun bi => decide (bi.val = ℓ.var.val / b) with
      | some idx => decide (natToBits b (unpackBlockVal b t idx)
          ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩ ≠ ℓ.val)
      | none => false).map fun t =>
    (List.finRange blks.length).flatMap fun r =>
      (List.finRange g).map fun j =>
        (blockDigit (blks[r.val]'r.isLt) j, natToDigits q g hq (unpackBlockVal b t r.val) j)

/-- **Unified `k`-CNF → Base-`q` Block-Constraint Compiler (`cnfToBlockConstraints`):**
emits all invalid-block constraints plus all falsifying clause-block constraints. -/
noncomputable def cnfToBlockConstraints {n : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (φ : CNF n) : List (BlockConstraint (numBlocks n b * g) q) :=
  blockValidityConstraints q b g (numBlocks n b) hq ++
    φ.toList.flatMap (clauseBlockConstraints q b g hq hb)

/-- Every constraint emitted by `cnfToBlockConstraints` is nonempty when `1 ≤ g` and `∅ ∉ φ`. -/
theorem cnfToBlockConstraints_nonempty {n : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b) (hg : 1 ≤ g)
    (φ : CNF n) (hemp : (∅ : Clause n) ∉ φ) :
    ∀ C ∈ cnfToBlockConstraints q b g hq hb φ, C ≠ [] := by
  intro C hC
  unfold cnfToBlockConstraints at hC
  rcases List.mem_append.mp hC with hval | hcl
  · unfold blockValidityConstraints at hval
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hval
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
    intro hnil
    have hlen := congrArg List.length hnil
    simp at hlen; omega
  · obtain ⟨cl, hcl_mem, hcc⟩ := List.mem_flatMap.mp hcl
    unfold clauseBlockConstraints at hcc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hcc
    have hcl_in : cl ∈ φ := Finset.mem_toList.mp hcl_mem
    have hcl_ne : cl ≠ ∅ := fun h => hemp (h ▸ hcl_in)
    have hcl_pos : 0 < cl.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hcl_ne)
    have hblks_ne : clauseBlocks hb cl ≠ [] := by
      unfold clauseBlocks
      intro hnil
      have h0 : cl.sort = [] := by
        cases hs : cl.sort with
        | nil => rfl
        | cons ℓ ls =>
            have hmem : (⟨ℓ.var.val / b, by
                have hle : n ≤ numBlocks n b * b := le_numBlocks_mul hb
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le ℓ.var.isLt hle)⟩ :
                Fin (numBlocks n b)) ∈
                (cl.sort.map fun ℓ => (⟨ℓ.var.val / b, by
                  have hle : n ≤ numBlocks n b * b := le_numBlocks_mul hb
                  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le ℓ.var.isLt hle)⟩ :
                  Fin (numBlocks n b))).dedup := by
              rw [List.mem_dedup, hs]; exact List.mem_cons_self
            rw [hnil] at hmem; cases hmem
      have hlen := congrArg List.length h0
      rw [Finset.length_sort, List.length_nil] at hlen; omega
    let blks := clauseBlocks hb cl
    have hblks_pos : 0 < blks.length := List.length_pos_of_ne_nil hblks_ne
    intro hnil
    have hlen := congrArg List.length hnil
    have hlen2 : ((List.finRange blks.length).flatMap fun r =>
        (List.finRange g).map fun j =>
          (blockDigit (blks[r.val]'r.isLt) j,
            natToDigits q g hq (unpackBlockVal b t r.val) j)).length =
        blks.length * g := by
      rw [List.length_flatMap]
      have hm : ((List.finRange blks.length).map fun r =>
          ((List.finRange g).map fun j =>
            (blockDigit (blks[r.val]'r.isLt) j,
              natToDigits q g hq (unpackBlockVal b t r.val) j)).length) =
          List.replicate blks.length g := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]
    dsimp only [blks] at hlen2
    rw [hlen2, List.length_nil] at hlen
    have hpos : 0 < blks.length * g := Nat.mul_pos hblks_pos hg
    dsimp only [blks] at hpos
    omega

/-- **Exact Equivalence of `cnfToBlockConstraints`:**
for every CNF `φ` with `∅ ∉ φ` and valid block parameters `2 ^ b ≤ q ^ g`,
`Satisfiable φ ↔ ∃ d : Fin (numBlocks n b * g) → Fin q, AvoidsAll d (cnfToBlockConstraints q b g hq hb φ)`. -/
theorem cnfToBlockConstraints_spec {n : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (h2b : 2 ^ b ≤ q ^ g) (φ : CNF n) (_hemp : (∅ : Clause n) ∉ φ) :
    Satisfiable φ ↔
      ∃ d : Fin (numBlocks n b * g) → Fin q, AvoidsAll d (cnfToBlockConstraints q b g hq hb φ) := by
  let B := numBlocks n b
  constructor
  · rintro ⟨α, hα⟩
    -- Encode each block `i < B` of `b` bits of `α` (padding bits `≥ n` with `false`).
    let blockBits : Fin B → (Fin b → Bool) := fun i j =>
      if h : i.val * b + j.val < n then α ⟨i.val * b + j.val, h⟩ else false
    let d : Fin (B * g) → Fin q := fun x =>
      if hgp : 0 < g then
        let i : Fin B := ⟨x.val / g, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm B g))⟩
        let j : Fin g := ⟨x.val % g, Nat.mod_lt _ hgp⟩
        encodeBaseQ q b g hq (blockBits i) j
      else ⟨0, by omega⟩
    have hd_at : ∀ (i : Fin B) (j : Fin g), d (blockDigit i j) = encodeBaseQ q b g hq (blockBits i) j := by
      intro i j
      have hgp : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      dsimp only [d, blockDigit]
      simp only [hgp, ↓reduceDIte]
      have hdiv : (i.val * g + j.val) / g = i.val := by
        rw [Nat.mul_comm i.val g, Nat.mul_add_div hgp, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * g + j.val) % g = j.val := by
        rw [Nat.mul_comm i.val g, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hi : (⟨(i.val * g + j.val) / g,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (blockDigit i j).isLt (Nat.mul_comm B g))⟩ : Fin B) = i :=
        Fin.ext hdiv
      have hj : (⟨(i.val * g + j.val) % g, Nat.mod_lt _ hgp⟩ : Fin g) = j := Fin.ext hmod
      rw [hi, hj]
    refine ⟨d, fun C hC => ?_⟩
    unfold cnfToBlockConstraints at hC
    rcases List.mem_append.mp hC with hval | hcl
    · unfold blockValidityConstraints at hval
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hval
      obtain ⟨m, hm_filt, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hm_lt, hm_ge⟩ := List.mem_filter.mp hm_filt
      rw [List.mem_range] at hm_lt
      have hm_ge' : 2 ^ b ≤ m := of_decide_eq_true hm_ge
      -- `encodeBaseQ q b g hq (blockBits i)` evaluates to `bitsToNat (blockBits i) < 2 ^ b ≤ m`,
      -- so it must differ from `natToDigits q g hq m` on some digit `j : Fin g`!
      have hne_fn : encodeBaseQ q b g hq (blockBits i) ≠ natToDigits q g hq m := by
        intro heq
        have h1 := congrArg digitsToNat heq
        have hlt1 : bitsToNat (blockBits i) < q ^ g :=
          lt_of_lt_of_le (bitsToNat_lt_two_pow _) h2b
        dsimp only [encodeBaseQ] at h1
        rw [digitsToNat_natToDigits q hq g _ hlt1, digitsToNat_natToDigits q hq g m hm_lt] at h1
        have hlt2 := bitsToNat_lt_two_pow (blockBits i)
        omega
      have hex_j : ∃ j : Fin g, encodeBaseQ q b g hq (blockBits i) j ≠ natToDigits q g hq m j := by
        by_contra hall; push Not at hall; exact hne_fn (funext hall)
      obtain ⟨j, hj⟩ := hex_j
      refine ⟨(blockDigit i j, natToDigits q g hq m j),
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      rw [hd_at i j]; exact hj
    · obtain ⟨cl, hcl_mem, hcc⟩ := List.mem_flatMap.mp hcl
      unfold clauseBlockConstraints at hcc
      obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hcc
      obtain ⟨_, ht_fals⟩ := List.mem_filter.mp ht_filt
      have hsatCl := hα cl (Finset.mem_toList.mp hcl_mem)
      obtain ⟨ℓ, hℓcl, hℓsat⟩ := hsatCl
      have hℓsort : ℓ ∈ cl.sort := (Finset.mem_sort _).mpr hℓcl
      have hfals_ℓ := List.all_eq_true.mp ht_fals ℓ hℓsort
      let blks := clauseBlocks hb cl
      let bi : Fin B := ⟨ℓ.var.val / b, by
        have hle : n ≤ B * b := le_numBlocks_mul hb
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le ℓ.var.isLt hle)⟩
      have hbi_mem : bi ∈ blks := by
        dsimp only [blks, clauseBlocks]
        rw [List.mem_dedup]
        exact List.mem_map.mpr ⟨ℓ, hℓsort, rfl⟩
      have hfind_some : ∃ idx, blks.findIdx? (fun x => decide (x.val = ℓ.var.val / b)) = some idx := by
        cases h : blks.findIdx? (fun x => decide (x.val = ℓ.var.val / b)) with
        | some idx => exact ⟨idx, rfl⟩
        | none =>
            exfalso
            have hnone := List.findIdx?_eq_none_iff.mp h bi hbi_mem
            simp [bi] at hnone
      obtain ⟨idx, hidx⟩ := hfind_some
      rw [hidx] at hfals_ℓ
      have hidx_lt : idx < blks.length := List.findIdx?_eq_some_iff_getElem.mp hidx |>.1
      have hblk_eq : blks[idx]'hidx_lt = bi := by
        have hp := (List.findIdx?_eq_some_iff_getElem.mp hidx).2.1
        exact Fin.ext (of_decide_eq_true hp)
      have hbit_ne : natToBits b (unpackBlockVal b t idx) ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩ ≠
          ℓ.val := of_decide_eq_true hfals_ℓ
      have hbit_eq : blockBits bi ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩ = ℓ.val := by
        dsimp only [blockBits, bi]
        have hdm : ℓ.var.val / b * b + ℓ.var.val % b = ℓ.var.val := by
          have := Nat.div_add_mod ℓ.var.val b; linarith
        have hlt_n : ℓ.var.val / b * b + ℓ.var.val % b < n := by rw [hdm]; exact ℓ.var.isLt
        simp only [hlt_n, ↓reduceDIte]
        have hfin : (⟨ℓ.var.val / b * b + ℓ.var.val % b, hlt_n⟩ : Fin n) = ℓ.var := Fin.ext hdm
        rw [hfin]; exact hℓsat
      have hval_ne : bitsToNat (blockBits bi) ≠ unpackBlockVal b t idx := by
        intro heq
        have h1 := congrFun (natToBits_bitsToNat (blockBits bi))
          ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩
        rw [heq, hbit_eq] at h1
        exact hbit_ne h1
      have hdig_ne : encodeBaseQ q b g hq (blockBits bi) ≠
          natToDigits q g hq (unpackBlockVal b t idx) := by
        intro heq
        have h1 := congrArg digitsToNat heq
        have hlt1 : bitsToNat (blockBits bi) < q ^ g :=
          lt_of_lt_of_le (bitsToNat_lt_two_pow _) h2b
        have hlt2 : unpackBlockVal b t idx < q ^ g :=
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega))) h2b
        dsimp only [encodeBaseQ] at h1
        rw [digitsToNat_natToDigits q hq g _ hlt1, digitsToNat_natToDigits q hq g _ hlt2] at h1
        exact hval_ne h1
      have hex_j : ∃ j : Fin g, encodeBaseQ q b g hq (blockBits bi) j ≠
          natToDigits q g hq (unpackBlockVal b t idx) j := by
        by_contra hall; push Not at hall; exact hdig_ne (funext hall)
      obtain ⟨j, hj⟩ := hex_j
      let r : Fin blks.length := ⟨idx, hidx_lt⟩
      refine ⟨(blockDigit (blks[r.val]'r.isLt) j, natToDigits q g hq (unpackBlockVal b t r.val) j),
        List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩, ?_⟩
      rw [hd_at, hblk_eq]; exact hj
  · -- Reverse direction: decode `d` block-by-block into a satisfying assignment `α`!
    rintro ⟨d, hd⟩
    have hblk_valid : ∀ i : Fin B, digitsToNat (fun j : Fin g => d (blockDigit i j)) < 2 ^ b := by
      intro i
      by_contra hge
      have hge' : 2 ^ b ≤ digitsToNat (fun j : Fin g => d (blockDigit i j)) := by omega
      let m := digitsToNat (fun j : Fin g => d (blockDigit i j))
      have hm_lt : m < q ^ g := digitsToNat_lt_pow _
      have hC_mem : ((List.finRange g).map fun j => (blockDigit i j, natToDigits q g hq m j)) ∈
          cnfToBlockConstraints q b g hq hb φ := by
        unfold cnfToBlockConstraints blockValidityConstraints
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨m, List.mem_filter.mpr
            ⟨List.mem_range.mpr hm_lt, decide_eq_true hge'⟩, rfl⟩⟩)
      obtain ⟨p, hp, hne⟩ := hd _ hC_mem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have heq := congrFun (natToDigits_digitsToNat q hq (fun k : Fin g => d (blockDigit i k))) j
      exact hne heq.symm
    let α : Assignment n := fun v =>
      let bi : Fin B := ⟨v.val / b, by
        have hle : n ≤ B * b := le_numBlocks_mul hb
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le v.isLt hle)⟩
      decodeBaseQ q b g (fun j : Fin g => d (blockDigit bi j)) ⟨v.val % b, Nat.mod_lt _ (by omega)⟩
    refine ⟨α, fun cl hcl => ?_⟩
    by_contra hnot
    have hfals : ∀ ℓ ∈ cl, α ℓ.var ≠ ℓ.val := by
      intro ℓ hℓ heq
      exact hnot ⟨ℓ, hℓ, heq⟩
    let blks := clauseBlocks hb cl
    -- Pack the `blks.length` block values `< 2 ^ b` into `t < (2 ^ b) ^ blks.length`!
    let bv : Fin blks.length → Fin (2 ^ b) := fun r =>
      ⟨digitsToNat (fun j : Fin g => d (blockDigit (blks[r.val]'r.isLt) j)),
        hblk_valid (blks[r.val]'r.isLt)⟩
    let t := digitsToNat bv
    have ht_lt : t < (2 ^ b) ^ blks.length := digitsToNat_lt_pow bv
    have hunpack : ∀ r : Fin blks.length, unpackBlockVal b t r.val = (bv r).val := by
      intro r
      have h := congrFun (natToDigits_digitsToNat (2 ^ b) (Nat.one_le_pow _ _ (by omega)) bv) r
      exact congrArg Fin.val h
    have ht_fals : (cl.sort.all fun ℓ =>
        match blks.findIdx? fun bi => decide (bi.val = ℓ.var.val / b) with
        | some idx => decide (natToBits b (unpackBlockVal b t idx)
            ⟨ℓ.var.val % b, Nat.mod_lt _ (by omega)⟩ ≠ ℓ.val)
        | none => false) = true := by
      rw [List.all_eq_true]
      intro ℓ hℓsort
      have hℓcl : ℓ ∈ cl := (Finset.mem_sort _).mp hℓsort
      let bi : Fin B := ⟨ℓ.var.val / b, by
        have hle : n ≤ B * b := le_numBlocks_mul hb
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le ℓ.var.isLt hle)⟩
      have hbi_mem : bi ∈ blks := by
        dsimp only [blks, clauseBlocks]; rw [List.mem_dedup]
        exact List.mem_map.mpr ⟨ℓ, hℓsort, rfl⟩
      have hfind_some : ∃ idx, blks.findIdx? (fun x => decide (x.val = ℓ.var.val / b)) = some idx := by
        cases h : blks.findIdx? (fun x => decide (x.val = ℓ.var.val / b)) with
        | some idx => exact ⟨idx, rfl⟩
        | none =>
            exfalso; have := List.findIdx?_eq_none_iff.mp h bi hbi_mem; simp [bi] at this
      obtain ⟨idx, hidx⟩ := hfind_some
      rw [hidx]
      have hidx_lt : idx < blks.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      have hblk_eq : blks[idx]'hidx_lt = bi :=
        Fin.ext (of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hidx).2.1)
      rw [decide_eq_true_eq, hunpack ⟨idx, hidx_lt⟩]
      dsimp only [bv]
      rw [hblk_eq]
      exact hfals ℓ hℓcl
    have hC_mem : ((List.finRange blks.length).flatMap fun r =>
        (List.finRange g).map fun j =>
          (blockDigit (blks[r.val]'r.isLt) j, natToDigits q g hq (unpackBlockVal b t r.val) j)) ∈
        cnfToBlockConstraints q b g hq hb φ := by
      unfold cnfToBlockConstraints
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨cl, Finset.mem_toList.mpr hcl, ?_⟩)
      unfold clauseBlockConstraints
      exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht_lt, ht_fals⟩, rfl⟩
    obtain ⟨p, hp, hne⟩ := hd _ hC_mem
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    rw [hunpack r] at hne
    have heq := congrFun (natToDigits_digitsToNat q hq
      (fun k : Fin g => d (blockDigit (blks[r.val]'r.isLt) k))) j
    exact hne heq.symm

/-- Linear constraint-count and step-count bounds for `cnfToBlockConstraints` on a `k`-CNF. -/
theorem cnfToBlockConstraints_size_bounds {k n : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (φ : CNF n) (hk : IsKCNF k φ) :
    let cs := cnfToBlockConstraints q b g hq hb φ
    cs.length ≤ numBlocks n b * q ^ g + φ.card * (2 ^ b) ^ k ∧
    (cs.map List.length).sum ≤ numBlocks n b * q ^ g * g + φ.card * (2 ^ b) ^ k * (k * g) := by
  intro cs
  have hval_len : (blockValidityConstraints q b g (numBlocks n b) hq).length ≤
      numBlocks n b * q ^ g := by
    unfold blockValidityConstraints
    rw [List.length_flatMap]
    have hle := List.sum_le_length_nsmul
      ((List.finRange (numBlocks n b)).map fun i =>
        (((List.range (q ^ g)).filter fun m => decide (2 ^ b ≤ m)).map fun m =>
          (List.finRange g).map fun j => (blockDigit i j, natToDigits q g hq m j)).length)
      (q ^ g) (fun c hc => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp))
    simpa [List.length_map, List.length_finRange] using hle
  have hval_steps : ((blockValidityConstraints q b g (numBlocks n b) hq).map List.length).sum ≤
      numBlocks n b * q ^ g * g := by
    have hle := List.sum_le_length_nsmul
      ((blockValidityConstraints q b g (numBlocks n b) hq).map List.length) g (fun c hc => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
        unfold blockValidityConstraints at hC
        obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hC
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
        simp)
    simp only [List.length_map, smul_eq_mul] at hle
    exact hle.trans (Nat.mul_le_mul_right g hval_len)
  have hcl_len_one : ∀ cl ∈ φ.toList, (clauseBlockConstraints q b g hq hb cl).length ≤
      (2 ^ b) ^ k ∧
      ∀ C ∈ clauseBlockConstraints q b g hq hb cl, C.length ≤ k * g := by
    intro cl hcl
    have hcl_k : cl.card ≤ k := hk cl (Finset.mem_toList.mp hcl)
    have hblks_le : (clauseBlocks hb cl).length ≤ k := by
      unfold clauseBlocks
      have h1 : (cl.sort.map fun ℓ => (⟨ℓ.var.val / b, by
          have hle : n ≤ numBlocks n b * b := le_numBlocks_mul hb
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le ℓ.var.isLt hle)⟩ :
          Fin (numBlocks n b))).dedup.length ≤ cl.sort.length := by
        calc _ ≤ (cl.sort.map _).length := List.Sublist.length_le (List.dedup_sublist _)
          _ = cl.sort.length := List.length_map _
      rw [Finset.length_sort] at h1
      omega
    constructor
    · unfold clauseBlockConstraints
      rw [List.length_map]
      calc _ ≤ (List.range ((2 ^ b) ^ (clauseBlocks hb cl).length)).length :=
            List.length_filter_le _ _
        _ = (2 ^ b) ^ (clauseBlocks hb cl).length := List.length_range
        _ ≤ (2 ^ b) ^ k := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hblks_le
    · intro C hC
      unfold clauseBlockConstraints at hC
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
      rw [List.length_flatMap]
      let blks := clauseBlocks hb cl
      have hmap : ((List.finRange blks.length).map fun r =>
          ((List.finRange g).map fun j =>
            (blockDigit (blks[r.val]'r.isLt) j,
              natToDigits q g hq (unpackBlockVal b t r.val) j)).length) =
          List.replicate blks.length g := by
        apply List.ext_getElem (by simp); intro i _ _; simp
      dsimp only [blks] at hmap
      rw [hmap, List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right g hblks_le
  have hcl_len : (φ.toList.flatMap (clauseBlockConstraints q b g hq hb)).length ≤
      φ.card * (2 ^ b) ^ k := by
    rw [List.length_flatMap]
    have hle := List.sum_le_length_nsmul
      (φ.toList.map fun cl => (clauseBlockConstraints q b g hq hb cl).length) ((2 ^ b) ^ k)
      (fun c hc => by
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
        exact (hcl_len_one cl hcl).1)
    simpa [List.length_map, Finset.length_toList] using hle
  have hcl_steps : ((φ.toList.flatMap (clauseBlockConstraints q b g hq hb)).map List.length).sum ≤
      φ.card * (2 ^ b) ^ k * (k * g) := by
    have hle := List.sum_le_length_nsmul
      ((φ.toList.flatMap (clauseBlockConstraints q b g hq hb)).map List.length) (k * g)
      (fun c hc => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
        obtain ⟨cl, hcl, hCc⟩ := List.mem_flatMap.mp hC
        exact (hcl_len_one cl hcl).2 C hCc)
    simp only [List.length_map, smul_eq_mul] at hle
    exact hle.trans (Nat.mul_le_mul_right (k * g) hcl_len)
  constructor
  · dsimp only [cs, cnfToBlockConstraints]; rw [List.length_append]; omega
  · dsimp only [cs, cnfToBlockConstraints]; rw [List.map_append, List.sum_append]; omega

/-! ## Section 2: Constant-Width `q`-Coloring Forbidding Chain & `(q - ε)^{pw}` SETH Bounds -/

/-- A single step inside a flattened list of `BlockConstraint P q` forbidding chains. -/
structure ColorStep (P q : ℕ) where
  -- Base digit coordinate tested at this step.
  coord : Fin P
  -- Forbidden color value on `coord`.
  forb : Fin q
  -- True iff this step starts a forbidding chain.
  isStart : Bool
  -- True iff this step ends a forbidding chain.
  isEnd : Bool

/-- Flatten one nonempty constraint `C` into its sequence of `ColorStep` records. -/
def flattenConstraint {P q : ℕ} (C : BlockConstraint P q) : List (ColorStep P q) :=
  (List.finRange C.length).map fun j =>
    let p := C[j.val]'j.isLt
    ⟨p.1, p.2, decide (j.val = 0), decide (j.val + 1 = C.length)⟩

/-- Flatten all constraints `cs` into a linear schedule of `ColorStep`s. -/
def flattenConstraints {P q : ℕ} (cs : List (BlockConstraint P q)) : List (ColorStep P q) :=
  cs.flatMap flattenConstraint

/-- Length of `flattenConstraints cs` equals `(cs.map List.length).sum`. -/
theorem length_flattenConstraints {P q : ℕ} (cs : List (BlockConstraint P q)) :
    (flattenConstraints cs).length = (cs.map List.length).sum := by
  unfold flattenConstraints
  rw [List.length_flatMap]
  congr 1
  induction cs with
  | nil => rfl
  | cons C cs' _ => simp [flattenConstraint]

/-- Directed adjacency helper for `forbidColorGraph` (symmetrized below):
- Vertices `0 .. q - 1`: palette clique `K_q` (`p_0, ..., p_{q-1}`).
- Vertices `q .. q + P - 1`: base digit vertices `x_0, ..., x_{P-1}`.
- Vertices `q + P + 6 * t + r` (`t < steps.length`, `r ∈ 0..5`):
  - `0 = u_t` (color-0 converter when `forb ≠ 0`, isolated when `forb = 0`),
  - `1 = w_t` (`{0, 1}` match wire: `x = forb ⇒ w = 1`, `x ≠ forb ⇒ w = 0` achievable),
  - `2 = α_t`, `3 = β_t`, `4 = γ_t`, `5 = y_t` (4-vertex monotone OR-chain step). -/
def forbidColorDir {P : ℕ} (q : ℕ) (steps : List (ColorStep P q))
    (x y : Fin (q + P + 6 * steps.length)) : Bool :=
  if x.val < q ∧ y.val < q then
    decide (x.val < y.val)
  else if q + P ≤ y.val then
    let off := y.val - (q + P)
    let t := off / 6
    let r := off % 6
    match steps[t]? with
    | none => false
    | some st =>
        let vIdx := q + st.coord.val
        if r = 0 then
          -- `u_t`: if `forb ≠ 0`, connects to `vIdx` and all palette vertices `c ∉ {0, forb}`.
          (st.forb.val != 0) &&
            (decide (x.val = vIdx) ||
              decide (x.val < q ∧ x.val ≠ 0 ∧ x.val ≠ st.forb.val))
        else if r = 1 then
          -- `w_t`: connects to palette `{c | 2 ≤ c}`, plus `vIdx` (if `forb = 0`) or `u_t`.
          decide (2 ≤ x.val ∧ x.val < q) ||
            (if st.forb.val = 0 then decide (x.val = vIdx)
             else decide (x.val = q + P + 6 * t))
        else if r = 2 then
          -- `α_t`: connects to `w_t` and palette `{c | 2 ≤ c}`.
          decide (x.val = q + P + 6 * t + 1) || decide (2 ≤ x.val ∧ x.val < q)
        else if r = 3 then
          -- `β_t`: connects to palette `p_1`, `{c | 3 ≤ c}`, and `p_0` (start) or `y_{t-1}`.
          decide (x.val = 1 ∧ x.val < q) || decide (3 ≤ x.val ∧ x.val < q) ||
            (if st.isStart then decide (x.val = 0 ∧ x.val < q)
             else decide (0 < t ∧ x.val = q + P + 6 * (t - 1) + 5))
        else if r = 4 then
          -- `γ_t`: connects to `α_t`, `β_t`, and palette `{c | 3 ≤ c}`.
          decide (x.val = q + P + 6 * t + 2) || decide (x.val = q + P + 6 * t + 3) ||
            decide (3 ≤ x.val ∧ x.val < q)
        else
          -- `y_t` (`r = 5`): connects to `γ_t`, palette `{c | 2 ≤ c}`, and `p_0` (if `isEnd`).
          decide (x.val = q + P + 6 * t + 4) || decide (2 ≤ x.val ∧ x.val < q) ||
            (st.isEnd && decide (x.val = 0 ∧ x.val < q))
  else false

/-- Constant-width `q`-Coloring forbidding-chain graph on `q + P + 6 * steps.length` vertices. -/
def forbidColorGraph {P : ℕ} (q : ℕ) (steps : List (ColorStep P q)) :
    SimpleGraphSpec (q + P + 6 * steps.length) where
  adj x y := if x = y then false else forbidColorDir q steps x y || forbidColorDir q steps y x
  symm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, Bool.or_comm]
  irrefl x := by simp

/-- **Pathwidth Bound for `forbidColorGraph`:**
`HasPathWidth (simpleGraphToHypergraph (forbidColorGraph q steps)) (P + q + 6)`. -/
theorem forbidColorGraph_hasPathWidth {P : ℕ} (q : ℕ) (steps : List (ColorStep P q)) :
    HasPathWidth (simpleGraphToHypergraph (forbidColorGraph q steps)) (P + q + 6) := by
  let numBags := max 1 steps.length
  have hnum : 0 < numBags := by dsimp [numBags]; omega
  let lo : Fin (q + P + 6 * steps.length) → ℕ := fun x =>
    if x.val < q + P then 0 else (x.val - (q + P)) / 6
  let hi : Fin (q + P + 6 * steps.length) → ℕ := fun x =>
    if x.val < q + P then numBags - 1
    else
      let t := (x.val - (q + P)) / 6
      if (x.val - (q + P)) % 6 = 5 ∧ t + 1 < steps.length then t + 1 else t
  have hlo_le : ∀ x, lo x ≤ hi x := by
    intro x; dsimp only [lo, hi]; split_ifs <;> omega
  have hhi_lt : ∀ x, hi x < numBags := by
    intro x; dsimp only [hi, numBags]; split_ifs <;> omega
  have hdir_cov : ∀ x y : Fin (q + P + 6 * steps.length),
      forbidColorDir q steps x y = true →
      ∃ b < numBags, lo x ≤ b ∧ b ≤ hi x ∧ lo y ≤ b ∧ b ≤ hi y := by
    intro x y hdir
    unfold forbidColorDir at hdir
    by_cases hpal : x.val < q ∧ y.val < q
    · refine ⟨0, hnum, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [lo, hi]; split_ifs <;> omega)
    · simp only [hpal, ↓reduceIte] at hdir
      by_cases hy : q + P ≤ y.val
      · simp only [hy, ↓reduceIte] at hdir
        set t := (y.val - (q + P)) / 6
        have ht_lt : t < steps.length := by omega
        refine ⟨t, by dsimp [numBags]; omega, ?_, ?_,
          by dsimp only [lo]; split_ifs <;> omega,
          by dsimp only [hi]; split_ifs <;> omega⟩
        · rw [List.getElem?_eq_getElem ht_lt] at hdir
          dsimp only [lo]
          by_cases hx : x.val < q + P
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            have hrem : (y.val - (q + P)) % 6 = 0 ∨ (y.val - (q + P)) % 6 = 1 ∨
                (y.val - (q + P)) % 6 = 2 ∨ (y.val - (q + P)) % 6 = 3 ∨
                (y.val - (q + P)) % 6 = 4 ∨ (y.val - (q + P)) % 6 = 5 := by omega
            rcases hrem with hr | hr | hr | hr | hr | hr <;>
              simp only [hr, ↓reduceIte, OfNat.ofNat_ne_zero,
                Nat.reduceEqDiff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
            · have := (steps[t]'ht_lt).coord.isLt; omega
            · split_ifs at hdir <;> simp only [decide_eq_true_eq] at hdir
              · have := (steps[t]'ht_lt).coord.isLt; omega
              · rcases hdir with h | h <;> omega
            · rcases hdir with h | h <;> omega
            · rcases hdir with (h | h) | h
              · omega
              · omega
              · split_ifs at h <;> simp only [decide_eq_true_eq] at h <;> omega
            · rcases hdir with (h | h) | h <;> omega
            · rcases hdir with (h | h) | h <;> omega
        · rw [List.getElem?_eq_getElem ht_lt] at hdir
          dsimp only [hi]
          by_cases hx : x.val < q + P
          · simp only [hx, ↓reduceIte]; dsimp [numBags]; omega
          · simp only [hx, ↓reduceIte]
            have hrem : (y.val - (q + P)) % 6 = 0 ∨ (y.val - (q + P)) % 6 = 1 ∨
                (y.val - (q + P)) % 6 = 2 ∨ (y.val - (q + P)) % 6 = 3 ∨
                (y.val - (q + P)) % 6 = 4 ∨ (y.val - (q + P)) % 6 = 5 := by omega
            rcases hrem with hr | hr | hr | hr | hr | hr <;>
              simp only [hr, ↓reduceIte, OfNat.ofNat_ne_zero,
                Nat.reduceEqDiff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
            · have := (steps[t]'ht_lt).coord.isLt; omega
            · split_ifs at hdir <;> simp only [decide_eq_true_eq] at hdir
              · have := (steps[t]'ht_lt).coord.isLt; omega
              · rcases hdir with h | h
                · omega
                · split_ifs <;> omega
            · rcases hdir with h | h
              · split_ifs <;> omega
              · omega
            · rcases hdir with (h | h) | h
              · omega
              · omega
              · split_ifs at h <;> simp only [decide_eq_true_eq] at h
                · omega
                · have hmod5 : (x.val - (q + P)) % 6 = 5 := by omega
                  have hdiv5 : (x.val - (q + P)) / 6 = t - 1 := by omega
                  have hlt5 : t - 1 + 1 < steps.length := by omega
                  simp only [hmod5, hdiv5, hlt5, and_self, ↓reduceIte]; omega
            · rcases hdir with (h | h) | h <;> (try split_ifs) <;> omega
            · rcases hdir with (h | h) | h <;> (try split_ifs) <;> omega
      · simp [hy] at hdir
  have hedge : ∀ x y : Fin (q + P + 6 * steps.length),
      (forbidColorGraph q steps).adj x y = true →
      ∃ b < numBags, lo x ≤ b ∧ b ≤ hi x ∧ lo y ≤ b ∧ b ≤ hi y := by
    intro x y hadj
    dsimp only [forbidColorGraph] at hadj
    by_cases hxy : x = y
    · simp [hxy] at hadj
    · simp only [hxy, ↓reduceIte, Bool.or_eq_true] at hadj
      rcases hadj with h | h
      · exact hdir_cov x y h
      · obtain ⟨b, hb, h1, h2, h3, h4⟩ := hdir_cov y x h
        exact ⟨b, hb, h3, h4, h1, h2⟩
  refine ⟨intervalPathDecomp (forbidColorGraph q steps) numBags hnum lo hi hlo_le hhi_lt hedge, ?_⟩
  have hcard : ∀ b < numBags,
      ((List.finRange (q + P + 6 * steps.length)).filter
        fun x => decide (lo x ≤ b ∧ b ≤ hi x)).length ≤ P + q + 7 := by
    intro b hb
    let L := (List.finRange (q + P + 6 * steps.length)).filter
      fun x => decide (lo x ≤ b ∧ b ≤ hi x)
    have hL_nd : L.Nodup := (List.nodup_finRange _).filter _
    set S := L.toFinset
    have hL_eq : L.length = S.card := (List.toFinset_card_of_nodup hL_nd).symm
    rw [hL_eq]
    set Sbase := S.filter fun x => x.val < q + P
    set Sgad := S.filter fun x => ¬ (x.val < q + P)
    have hsplit : S.card = Sbase.card + Sgad.card := (Finset.card_filter_add_card_filter_not _).symm
    have hbase_le : Sbase.card ≤ q + P := by
      have hsub : Sbase.image (fun x : Fin (q + P + 6 * steps.length) => x.val) ⊆
          Finset.range (q + P) := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have hinj : Set.InjOn (fun x : Fin (q + P + 6 * steps.length) => x.val) Sbase :=
        fun _ _ _ _ h => Fin.ext h
      calc Sbase.card = (Sbase.image (fun x => x.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (q + P)).card := Finset.card_le_card hsub
        _ = q + P := Finset.card_range _
    have hgad_le : Sgad.card ≤ 7 := by
      -- Every active gadget vertex `x ≥ q + P` in bag `b` has `x.val` in the 7-element set
      -- `{q+P+6b+r | r < 6} ∪ {q+P+6(b-1)+5}`!
      let cand : Finset ℕ :=
        ((Finset.range 6).image fun r => q + P + 6 * b + r) ∪
          {q + P + 6 * (b - 1) + 5}
      have hsub : Sgad.image (fun x : Fin (q + P + 6 * steps.length) => x.val) ⊆ cand := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hxS : x ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
        have hxge : ¬ x.val < q + P := (Finset.mem_filter.mp hx).2
        have hxb := of_decide_eq_true (List.mem_filter.mp hxS).2
        have hlo_x := hxb.1
        have hhi_x := hxb.2
        dsimp only [lo] at hlo_x
        dsimp only [hi] at hhi_x
        simp only [hxge, ↓reduceIte] at hlo_x hhi_x
        by_cases hdiv : (x.val - (q + P)) / 6 = b
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(x.val - (q + P)) % 6, Finset.mem_range.mpr (by omega), by omega⟩)
        · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
          split_ifs at hhi_x with h5 <;> omega
      have hinj : Set.InjOn (fun x : Fin (q + P + 6 * steps.length) => x.val) Sgad :=
        fun _ _ _ _ h => Fin.ext h
      have hcand_le : cand.card ≤ 7 := by
        calc cand.card ≤ ((Finset.range 6).image fun r => q + P + 6 * b + r).card +
              ({q + P + 6 * (b - 1) + 5} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ (Finset.range 6).card + 1 := Nat.add_le_add Finset.card_image_le (by simp)
          _ = 7 := by simp
      calc Sgad.card = (Sgad.image (fun x => x.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ cand.card := Finset.card_le_card hsub
        _ ≤ 7 := hcand_le
    omega
  exact (intervalPathDecomp_width_le _ _ _ _ _ _ _ _ _ hcard).trans (by omega)

private def colorEscapedFn {P q : ℕ} (steps : List (ColorStep P q)) (d : Fin P → Fin q) : ℕ → Bool
  | 0 =>
      match steps[0]? with
      | some st => decide (d st.coord ≠ st.forb)
      | none => true
  | t + 1 =>
      match steps[t + 1]? with
      | some st =>
          if st.isStart then decide (d st.coord ≠ st.forb)
          else colorEscapedFn steps d t || decide (d st.coord ≠ st.forb)
      | none => true

private theorem forbidColorDir_step {P : ℕ} (q : ℕ) (steps : List (ColorStep P q))
    (x : Fin (q + P + 6 * steps.length)) (t : ℕ) (ht : t < steps.length) (r : ℕ) (hr : r < 6) :
    let st := steps[t]'ht
    forbidColorDir q steps x ⟨q + P + 6 * t + r, by omega⟩ =
      if r = 0 then
        (st.forb.val != 0) &&
          (decide (x.val = q + st.coord.val) ||
            decide (x.val < q ∧ x.val ≠ 0 ∧ x.val ≠ st.forb.val))
      else if r = 1 then
        decide (2 ≤ x.val ∧ x.val < q) ||
          (if st.forb.val = 0 then decide (x.val = q + st.coord.val)
           else decide (x.val = q + P + 6 * t))
      else if r = 2 then
        decide (x.val = q + P + 6 * t + 1) || decide (2 ≤ x.val ∧ x.val < q)
      else if r = 3 then
        decide (x.val = 1 ∧ x.val < q) || decide (3 ≤ x.val ∧ x.val < q) ||
          (if st.isStart then decide (x.val = 0 ∧ x.val < q)
           else decide (0 < t ∧ x.val = q + P + 6 * (t - 1) + 5))
      else if r = 4 then
        decide (x.val = q + P + 6 * t + 2) || decide (x.val = q + P + 6 * t + 3) ||
          decide (3 ≤ x.val ∧ x.val < q)
      else
        decide (x.val = q + P + 6 * t + 4) || decide (2 ≤ x.val ∧ x.val < q) ||
          (st.isEnd && decide (x.val = 0 ∧ x.val < q)) := by
  unfold forbidColorDir
  have h1 : ¬ (x.val < q ∧ q + P + 6 * t + r < q) := by omega
  have h2 : q + P ≤ q + P + 6 * t + r := by omega
  have hd : (q + P + 6 * t + r - (q + P)) / 6 = t := by omega
  have hrm : (q + P + 6 * t + r - (q + P)) % 6 = r := by omega
  simp only [h1, h2, ↓reduceIte, hd, hrm, List.getElem?_eq_getElem ht]

/-- **Exact `q`-Colorability Equivalence for `forbidColorGraph` (`q ≥ 3`):**
`IsKColorable (forbidColorGraph q (flattenConstraints cs)) q ↔ ∃ d : Fin P → Fin q, AvoidsAll d cs`
for any list of nonempty `BlockConstraint P q` constraints `cs`. -/
theorem forbidColorGraph_colorable_iff {P : ℕ} (q : ℕ) (hq : 3 ≤ q)
    (cs : List (BlockConstraint P q)) (hne : ∀ C ∈ cs, C ≠ []) :
    IsKColorable (forbidColorGraph q (flattenConstraints cs)) q ↔
      ∃ d : Fin P → Fin q, AvoidsAll d cs := by
  let steps := flattenConstraints cs
  have hc0 : 0 < q := by omega
  have hc1 : 1 < q := by omega
  have hc2 : 2 < q := by omega
  let c0 : Fin q := ⟨0, hc0⟩
  let c1 : Fin q := ⟨1, hc1⟩
  let c2 : Fin q := ⟨2, hc2⟩
  constructor
  · -- Reverse: normalize the palette clique `K_q` to `χ'(p_c) = c` and read off `d`.
    rintro ⟨χ, hχ⟩
    have hpal_inj : Function.Injective (fun c : Fin q => χ ⟨c.val, by omega⟩) := by
      intro a b hab
      by_contra hne_ab
      have hadj : (forbidColorGraph q steps).adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = true := by
        dsimp only [forbidColorGraph, forbidColorDir]
        have hne_v : (⟨a.val, by omega⟩ : Fin (q + P + 6 * steps.length)) ≠
            ⟨b.val, by omega⟩ := fun h => hne_ab (Fin.ext (by simpa using congrArg Fin.val h))
        simp only [hne_v, ↓reduceIte, a.isLt, b.isLt, and_self, Bool.or_eq_true, decide_eq_true_eq]
        have : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
        omega
      exact hχ _ _ hadj hab
    let π : Equiv.Perm (Fin q) :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hpal_inj)
    let χ' : Fin (q + P + 6 * steps.length) → Fin q := fun v => π.symm (χ v)
    have hχ' : IsProperKColoring (forbidColorGraph q steps) q χ' := fun u v huv hEq =>
      hχ u v huv (π.symm.injective hEq)
    have hpal' : ∀ c : Fin q, χ' ⟨c.val, by omega⟩ = c := fun c => by
      dsimp only [χ']
      exact π.symm_apply_apply c
    have hadj_of_dir : ∀ u v, u ≠ v → forbidColorDir q steps u v = true → χ' u ≠ χ' v :=
      fun u v huv hdir => hχ' u v (by dsimp [forbidColorGraph]; simp [huv, hdir])
    let d : Fin P → Fin q := fun i => χ' ⟨q + i.val, by omega⟩
    refine ⟨d, fun C hC => ?_⟩
    obtain ⟨idxC, hidxC, rfl⟩ := List.mem_iff_getElem.mp hC
    -- Locate the contiguous slice `[off, off + C.length)` of `flattenConstraint C` in `steps`.
    let Ccur := cs[idxC]'hidxC
    have hslice : ∃ off : ℕ, ∃ hoff : off + Ccur.length ≤ steps.length,
        ∀ (j : ℕ) (hj : j < Ccur.length),
          let p := Ccur[j]'hj
          steps[off + j]'(by omega) =
            ⟨p.1, p.2, decide (j = 0), decide (j + 1 = Ccur.length)⟩ := by
      have haux : ∀ (ls : List (BlockConstraint P q)) (i : ℕ) (hi : i < ls.length),
          let fm := ls.flatMap flattenConstraint
          let Di := ls[i]'hi
          ∃ off : ℕ, ∃ hoff : off + Di.length ≤ fm.length,
            ∀ (j : ℕ) (hj : j < Di.length),
              let p := Di[j]'hj
              fm[off + j]'(by omega) =
                ⟨p.1, p.2, decide (j = 0), decide (j + 1 = Di.length)⟩ := by
        intro ls
        induction ls with
        | nil => intro i hi; simp at hi
        | cons D ds ih =>
            intro i hi
            cases i with
            | zero =>
                refine ⟨0, by simp [flattenConstraint], fun j hj => ?_⟩
                simp only [List.getElem_cons_zero] at hj
                let fm' := (D :: ds).flatMap flattenConstraint
                have hopt : fm'[0 + j]? =
                    some (let p := D[j]'hj; ⟨p.1, p.2, decide (j = 0), decide (j + 1 = D.length)⟩) := by
                  dsimp only [fm']
                  rw [Nat.zero_add, List.flatMap_cons,
                    List.getElem?_append_left (by simp [flattenConstraint]; exact hj),
                    List.getElem?_eq_getElem (by simp [flattenConstraint]; exact hj)]
                  simp [flattenConstraint]
                have hlt : 0 + j < fm'.length := by
                  dsimp only [fm']; rw [List.flatMap_cons, List.length_append]
                  have : (flattenConstraint D).length = D.length := by simp [flattenConstraint]
                  omega
                rw [List.getElem?_eq_getElem hlt] at hopt
                exact Option.some.inj hopt
            | succ i =>
                obtain ⟨off, hoff, hget⟩ := ih i (by simpa using hi)
                have hlenD : (flattenConstraint D).length = D.length := by simp [flattenConstraint]
                let fm' := (D :: ds).flatMap flattenConstraint
                have hoff' : D.length + off + (ds[i]'(by simpa using hi)).length ≤ fm'.length := by
                  dsimp only [fm']; rw [List.flatMap_cons, List.length_append, hlenD]; omega
                refine ⟨D.length + off, hoff', fun j hj => ?_⟩
                simp only [List.getElem_cons_succ] at hj
                let Di := ds[i]'(by simpa using hi)
                have hj' : j < Di.length := hj
                have hopt : fm'[D.length + off + j]? =
                    some (let p := Di[j]'hj'; ⟨p.1, p.2, decide (j = 0), decide (j + 1 = Di.length)⟩) := by
                  dsimp only [fm']
                  rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
                  have hsub : D.length + off + j - (flattenConstraint D).length = off + j := by omega
                  have hoffj : off + j < (ds.flatMap flattenConstraint).length := by omega
                  rw [hsub, List.getElem?_eq_getElem hoffj, hget j hj']
                have hlt : D.length + off + j < fm'.length := by
                  dsimp only [fm']; rw [List.flatMap_cons, List.length_append, hlenD]; omega
                rw [List.getElem?_eq_getElem hlt] at hopt
                exact Option.some.inj hopt
      exact haux cs idxC hidxC
    obtain ⟨off, hoff, hget⟩ := hslice
    have hC0_pos : 0 < Ccur.length := List.length_pos_of_ne_nil (hne Ccur (List.getElem_mem hidxC))
    by_contra hmatch
    unfold AvoidsConstraint at hmatch
    push Not at hmatch
    -- Reusable one-step propagation: if `d st.coord = st.forb` and `β_t ≠ c0`, then `y_t = c0`!
    have hstep_y0 : ∀ (t : ℕ) (ht : t < steps.length),
        let st := steps[t]'ht
        d st.coord = st.forb →
        χ' ⟨q + P + 6 * t + 3, by omega⟩ ≠ c0 →
        χ' ⟨q + P + 6 * t + 5, by omega⟩ = c0 := by
      intro t ht st hdt hβ_ne0
      have hne_pair : ∀ (a b : ℕ) (ha : a < q + P + 6 * steps.length)
          (hb : b < q + P + 6 * steps.length), a ≠ b →
          (⟨a, ha⟩ : Fin (q + P + 6 * steps.length)) ≠ ⟨b, hb⟩ :=
        fun a b ha hb hne h => hne (congrArg Fin.val h)
      -- 1. `w_t ∈ {0, 1}` (connected to palette `{2..q-1}`).
      have hw_lt2 : (χ' ⟨q + P + 6 * t + 1, by omega⟩).val < 2 := by
        by_contra hge
        set col := χ' ⟨q + P + 6 * t + 1, by omega⟩
        have hdir : forbidColorDir q steps ⟨col.val, by omega⟩
            ⟨q + P + 6 * t + 1, by omega⟩ = true := by
          rw [forbidColorDir_step q steps _ t ht 1 (by omega)]
          simp [(by omega : 2 ≤ col.val)]
        exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' col)
      -- 2. `w_t = c1`.
      have hw1 : χ' ⟨q + P + 6 * t + 1, by omega⟩ = c1 := by
        by_cases hf0 : st.forb.val = 0
        · have hdir : forbidColorDir q steps ⟨q + st.coord.val, by have := st.coord.isLt; omega⟩
              ⟨q + P + 6 * t + 1, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 1 (by omega)]
            simp [st, hf0]
          have hne_col := hadj_of_dir _ _ (hne_pair _ _ _ _ (by have := st.coord.isLt; omega)) hdir
          have hveq : χ' ⟨q + st.coord.val, by have := st.coord.isLt; omega⟩ = c0 := by
            change d st.coord = c0; rw [hdt]; exact Fin.ext hf0
          rw [hveq] at hne_col
          apply Fin.ext; dsimp [c1]
          have : (χ' ⟨q + P + 6 * t + 1, by omega⟩).val ≠ 0 := fun h => hne_col (Fin.ext h).symm
          omega
        · have hu0 : χ' ⟨q + P + 6 * t, by omega⟩ = c0 := by
            set ucol := χ' ⟨q + P + 6 * t, by omega⟩
            have hu_ne_v : ucol ≠ st.forb := by
              rw [← hdt]
              have hdir : forbidColorDir q steps ⟨q + st.coord.val, by have := st.coord.isLt; omega⟩
                  ⟨q + P + 6 * t, by omega⟩ = true := by
                have h0 : (⟨q + P + 6 * t, by omega⟩ : Fin (q + P + 6 * steps.length)) =
                    ⟨q + P + 6 * t + 0, by omega⟩ := Fin.ext (by simp)
                rw [h0, forbidColorDir_step q steps _ t ht 0 (by omega)]
                simp [st, hf0]
              exact (hadj_of_dir _ _ (hne_pair _ _ _ _ (by have := st.coord.isLt; omega)) hdir).symm
            by_contra hne0
            have hu_ne0 : ucol.val ≠ 0 := fun h => hne0 (Fin.ext h)
            have hu_ne_f : ucol.val ≠ st.forb.val := fun h => hu_ne_v (Fin.ext h)
            have hdir : forbidColorDir q steps ⟨ucol.val, by omega⟩
                ⟨q + P + 6 * t, by omega⟩ = true := by
              have h0 : (⟨q + P + 6 * t, by omega⟩ : Fin (q + P + 6 * steps.length)) =
                  ⟨q + P + 6 * t + 0, by omega⟩ := Fin.ext (by simp)
              rw [h0, forbidColorDir_step q steps _ t ht 0 (by omega)]
              simp [st, hf0, hu_ne0, hu_ne_f]
            exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' ucol)
          have hdir : forbidColorDir q steps ⟨q + P + 6 * t, by omega⟩
              ⟨q + P + 6 * t + 1, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 1 (by omega)]
            simp [st, hf0]
          have hne_col := hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir
          rw [hu0] at hne_col
          apply Fin.ext; dsimp [c1]
          have : (χ' ⟨q + P + 6 * t + 1, by omega⟩).val ≠ 0 := fun h => hne_col (Fin.ext h).symm
          omega
      -- 3. `α_t = c0` (in `{0, 1}` and adjacent to `w_t = c1`).
      have hα0 : χ' ⟨q + P + 6 * t + 2, by omega⟩ = c0 := by
        set αcol := χ' ⟨q + P + 6 * t + 2, by omega⟩
        have hα_lt2 : αcol.val < 2 := by
          by_contra hge
          have hdir : forbidColorDir q steps ⟨αcol.val, by omega⟩
              ⟨q + P + 6 * t + 2, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 2 (by omega)]
            simp [(by omega : 2 ≤ αcol.val)]
          exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' αcol)
        have hdir : forbidColorDir q steps ⟨q + P + 6 * t + 1, by omega⟩
            ⟨q + P + 6 * t + 2, by omega⟩ = true := by
          rw [forbidColorDir_step q steps _ t ht 2 (by omega)]; simp
        have hne1 := hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir
        rw [hw1] at hne1
        apply Fin.ext; dsimp [c0]
        have : αcol.val ≠ 1 := fun h => hne1 (Fin.ext h).symm
        omega
      -- 4. `β_t = c2` (in `{0, 2}` and `β_t ≠ c0`).
      have hβ2 : χ' ⟨q + P + 6 * t + 3, by omega⟩ = c2 := by
        set βcol := χ' ⟨q + P + 6 * t + 3, by omega⟩
        have hβ_lt3 : βcol.val < 3 := by
          by_contra hge
          have hdir : forbidColorDir q steps ⟨βcol.val, by omega⟩
              ⟨q + P + 6 * t + 3, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 3 (by omega)]
            simp [(by omega : 3 ≤ βcol.val)]
          exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' βcol)
        have hβ_ne1 : βcol ≠ c1 := by
          have hdir : forbidColorDir q steps ⟨1, by omega⟩
              ⟨q + P + 6 * t + 3, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 3 (by omega)]; simp [hc1]
          exact fun h => hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir ((hpal' c1).trans h.symm)
        apply Fin.ext; dsimp [c2]
        have h0 : βcol.val ≠ 0 := fun h => hβ_ne0 (Fin.ext h)
        have h1 : βcol.val ≠ 1 := fun h => hβ_ne1 (Fin.ext h)
        omega
      -- 5. `γ_t = c1` (in `{0, 1, 2}` and adjacent to `α_t = c0` and `β_t = c2`).
      have hγ1 : χ' ⟨q + P + 6 * t + 4, by omega⟩ = c1 := by
        set γcol := χ' ⟨q + P + 6 * t + 4, by omega⟩
        have hγ_lt3 : γcol.val < 3 := by
          by_contra hge
          have hdir : forbidColorDir q steps ⟨γcol.val, by omega⟩
              ⟨q + P + 6 * t + 4, by omega⟩ = true := by
            rw [forbidColorDir_step q steps _ t ht 4 (by omega)]
            simp [(by omega : 3 ≤ γcol.val)]
          exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' γcol)
        have hdir_a : forbidColorDir q steps ⟨q + P + 6 * t + 2, by omega⟩
            ⟨q + P + 6 * t + 4, by omega⟩ = true := by
          rw [forbidColorDir_step q steps _ t ht 4 (by omega)]; simp
        have hdir_b : forbidColorDir q steps ⟨q + P + 6 * t + 3, by omega⟩
            ⟨q + P + 6 * t + 4, by omega⟩ = true := by
          rw [forbidColorDir_step q steps _ t ht 4 (by omega)]; simp
        have hne0 := hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir_a
        have hne2 := hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir_b
        rw [hα0] at hne0; rw [hβ2] at hne2
        apply Fin.ext; dsimp [c1]
        have h0 : γcol.val ≠ 0 := fun h => hne0 (Fin.ext h).symm
        have h2 : γcol.val ≠ 2 := fun h => hne2 (Fin.ext h).symm
        omega
      -- 6. `y_t = c0` (in `{0, 1}` and adjacent to `γ_t = c1`).
      set ycol := χ' ⟨q + P + 6 * t + 5, by omega⟩
      have hy_lt2 : ycol.val < 2 := by
        by_contra hge
        have hdir : forbidColorDir q steps ⟨ycol.val, by omega⟩
            ⟨q + P + 6 * t + 5, by omega⟩ = true := by
          rw [forbidColorDir_step q steps _ t ht 5 (by omega)]
          simp [(by omega : 2 ≤ ycol.val)]
        exact hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir (hpal' ycol)
      have hdir_g : forbidColorDir q steps ⟨q + P + 6 * t + 4, by omega⟩
          ⟨q + P + 6 * t + 5, by omega⟩ = true := by
        rw [forbidColorDir_step q steps _ t ht 5 (by omega)]; simp
      have hne1 := hadj_of_dir _ _ (hne_pair _ _ _ _ (by omega)) hdir_g
      rw [hγ1] at hne1
      apply Fin.ext; dsimp [c0]
      have : ycol.val ≠ 1 := fun h => hne1 (Fin.ext h).symm
      omega
    -- Induction along `j < Ccur.length` forces `y_{off + j} = c0`!
    have hy0 : ∀ (j : ℕ) (hj : j < Ccur.length),
        χ' ⟨q + P + 6 * (off + j) + 5, by omega⟩ = c0 := by
      intro j hj
      induction j with
      | zero =>
          have ht : off + 0 < steps.length := by omega
          have hst := hget 0 hj
          have hdt : d (steps[off + 0]'ht).coord = (steps[off + 0]'ht).forb := by
            rw [hst]; exact hmatch (Ccur[0]'hj) (List.getElem_mem hj)
          have hβ_ne0 : χ' ⟨q + P + 6 * (off + 0) + 3, by omega⟩ ≠ c0 := by
            have hne_p0 : (⟨0, by omega⟩ : Fin (q + P + 6 * steps.length)) ≠
                ⟨q + P + 6 * (off + 0) + 3, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hdir : forbidColorDir q steps ⟨0, by omega⟩
                ⟨q + P + 6 * (off + 0) + 3, by omega⟩ = true := by
              rw [forbidColorDir_step q steps _ (off + 0) ht 3 (by omega)]
              have hst0 : (steps[off + 0]'ht).isStart = true := by rw [hst]; rfl
              simp only [Nat.add_zero] at hst0
              simp [hst0, hc0]
            exact fun h => hadj_of_dir _ _ hne_p0 hdir ((hpal' c0).trans h.symm)
          exact hstep_y0 (off + 0) ht hdt hβ_ne0
      | succ j ih =>
          have ht : off + (j + 1) < steps.length := by omega
          have hst := hget (j + 1) hj
          have hdt : d (steps[off + (j + 1)]'ht).coord = (steps[off + (j + 1)]'ht).forb := by
            rw [hst]; exact hmatch (Ccur[j + 1]'hj) (List.getElem_mem hj)
          have hprev := ih (by omega)
          have hβ_ne0 : χ' ⟨q + P + 6 * (off + (j + 1)) + 3, by omega⟩ ≠ c0 := by
            have hne_prev : (⟨q + P + 6 * (off + j) + 5, by omega⟩ :
                Fin (q + P + 6 * steps.length)) ≠
                ⟨q + P + 6 * (off + (j + 1)) + 3, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hdir : forbidColorDir q steps ⟨q + P + 6 * (off + j) + 5, by omega⟩
                ⟨q + P + 6 * (off + (j + 1)) + 3, by omega⟩ = true := by
              rw [forbidColorDir_step q steps _ (off + (j + 1)) ht 3 (by omega)]
              have hsub : off + (j + 1) - 1 = off + j := by omega
              simp [hst, hsub]
            exact fun h => hadj_of_dir _ _ hne_prev hdir (hprev.trans h.symm)
          exact hstep_y0 (off + (j + 1)) ht hdt hβ_ne0
    -- At `j = Ccur.length - 1`, `isEnd = true` connects `y_{off + Ccur.length - 1}` to `p_0`!
    set tEnd := off + (Ccur.length - 1)
    have htEnd : tEnd < steps.length := by omega
    have hstEnd := hget (Ccur.length - 1) (by omega)
    have hend_true : decide (Ccur.length - 1 + 1 = Ccur.length) = true := decide_eq_true (by omega)
    have hne_p0 : (⟨0, by omega⟩ : Fin (q + P + 6 * steps.length)) ≠
        ⟨q + P + 6 * tEnd + 5, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hdir_end : forbidColorDir q steps ⟨0, by omega⟩
        ⟨q + P + 6 * tEnd + 5, by omega⟩ = true := by
      rw [forbidColorDir_step q steps _ tEnd htEnd 5 (by omega)]
      have hstEnd' : (steps[tEnd]'htEnd).isEnd = true := by
        dsimp only [tEnd]; rw [hstEnd]; exact hend_true
      simp [hstEnd', hc0]
    have hne0 := hadj_of_dir _ _ hne_p0 hdir_end
    rw [hpal' c0, hy0 (Ccur.length - 1) (by omega)] at hne0
    exact hne0 rfl
  · -- Forward: given `d : Fin P → Fin q` with `AvoidsAll d cs`, construct an explicit proper
    -- `q`-coloring `χ` by tracking `colorEscapedFn steps d t` along each forbidding chain!
    rintro ⟨d, hd⟩
    -- Key invariant: every `isEnd = true` step has `colorEscapedFn steps d t = true`!
    have hesc_end : ∀ (t : ℕ) (ht : t < steps.length),
        (steps[t]'ht).isEnd = true → colorEscapedFn steps d t = true := by
      intro t ht hend
      have hblk : ∀ (ls : List (BlockConstraint P q)) (t : ℕ)
          (ht : t < (ls.flatMap flattenConstraint).length),
          let fm := ls.flatMap flattenConstraint
          ∃ C ∈ ls, ∃ off : ℕ, off ≤ t ∧ t < off + C.length ∧
            ∃ h3 : off + C.length ≤ fm.length,
            ∀ (j : ℕ) (hj : j < C.length),
              let p := C[j]'hj
              fm[off + j]'(by omega) = ⟨p.1, p.2, decide (j = 0), decide (j + 1 = C.length)⟩ := by
        intro ls
        induction ls with
        | nil => intro t ht; simp at ht
        | cons D ds ih =>
            intro t ht
            have hlenD : (flattenConstraint D).length = D.length := by simp [flattenConstraint]
            rw [List.flatMap_cons, List.length_append, hlenD] at ht
            by_cases hlt : t < D.length
            · refine ⟨D, List.mem_cons_self, 0, Nat.zero_le _, by omega,
                ⟨by rw [List.flatMap_cons, List.length_append, hlenD]; omega, fun j hj => ?_⟩⟩
              let fm' := (D :: ds).flatMap flattenConstraint
              have hopt : fm'[0 + j]? =
                  some (let p := D[j]'hj; ⟨p.1, p.2, decide (j = 0), decide (j + 1 = D.length)⟩) := by
                dsimp only [fm']
                rw [Nat.zero_add, List.flatMap_cons,
                  List.getElem?_append_left (by rw [hlenD]; exact hj),
                  List.getElem?_eq_getElem (by rw [hlenD]; exact hj)]
                simp [flattenConstraint]
              have hlt' : 0 + j < fm'.length := by
                dsimp only [fm']; rw [List.flatMap_cons, List.length_append, hlenD]; omega
              rw [List.getElem?_eq_getElem hlt'] at hopt
              exact Option.some.inj hopt
            · obtain ⟨C, hC, off, h1, h2, h3, hget⟩ := ih (t - D.length) (by omega)
              refine ⟨C, List.mem_cons_of_mem D hC, D.length + off, by omega, by omega,
                ⟨by rw [List.flatMap_cons, List.length_append, hlenD]; omega, fun j hj => ?_⟩⟩
              let fm' := (D :: ds).flatMap flattenConstraint
              have hopt : fm'[D.length + off + j]? =
                  some (let p := C[j]'hj; ⟨p.1, p.2, decide (j = 0), decide (j + 1 = C.length)⟩) := by
                dsimp only [fm']
                rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
                have hsub : D.length + off + j - (flattenConstraint D).length = off + j := by omega
                rw [hsub, List.getElem?_eq_getElem (by omega), hget j hj]
              have hlt' : D.length + off + j < fm'.length := by
                dsimp only [fm']; rw [List.flatMap_cons, List.length_append, hlenD]; omega
              rw [List.getElem?_eq_getElem hlt'] at hopt
              exact Option.some.inj hopt
      obtain ⟨C, hC, off, h1, h2, h3, hget⟩ := hblk cs t ht
      obtain ⟨p, hpC, hpne⟩ := hd C hC
      obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hpC
      have ht_end : t - off + 1 = C.length := by
        have hst := hget (t - off) (by omega)
        have hidx : off + (t - off) = t := by omega
        have hEq_end := congrArg ColorStep.isEnd hst
        let fm0 := cs.flatMap flattenConstraint
        have hst_t : (fm0[off + (t - off)]'(by dsimp only [fm0]; omega)).isEnd = true := by
          simpa [fm0, steps, flattenConstraints, hidx] using hend
        dsimp only [fm0] at hst_t
        rw [hst_t] at hEq_end
        exact of_decide_eq_true hEq_end.symm
      have hprop : ∀ (j : ℕ), j₀ ≤ j → j < C.length → colorEscapedFn steps d (off + j) = true := by
        intro j hge hj
        induction j with
        | zero =>
            have hj0z : j₀ = 0 := by omega
            subst hj0z
            have hst := hget 0 hj
            cases hoff0 : off with
            | zero =>
                rw [Nat.zero_add, colorEscapedFn]
                rw [List.getElem?_eq_getElem (by omega : 0 < steps.length)]
                have hst0 : steps[0]'(by omega) =
                    ⟨(C[0]'hj).1, (C[0]'hj).2, decide (0 = 0), decide (0 + 1 = C.length)⟩ := by
                  simpa [steps, flattenConstraints, hoff0] using hst
                rw [hst0]; exact decide_eq_true hpne
            | succ m =>
                rw [Nat.add_zero, colorEscapedFn]
                rw [List.getElem?_eq_getElem (by omega : m + 1 < steps.length)]
                have hst0 : steps[m + 1]'(by omega) =
                    ⟨(C[0]'hj).1, (C[0]'hj).2, decide (0 = 0), decide (0 + 1 = C.length)⟩ := by
                  simpa [steps, flattenConstraints, hoff0] using hst
                rw [hst0]; simp [hpne]
        | succ j ih =>
            have hst := hget (j + 1) hj
            have hidx : off + (j + 1) = (off + j) + 1 := by omega
            rw [hidx, colorEscapedFn]
            rw [List.getElem?_eq_getElem (by omega : off + j + 1 < steps.length)]
            have hst1 : steps[off + j + 1]'(by omega) =
                ⟨(C[j + 1]'hj).1, (C[j + 1]'hj).2, decide (j + 1 = 0),
                  decide (j + 1 + 1 = C.length)⟩ := by
              simpa [steps, flattenConstraints, hidx] using hst
            rw [hst1]
            have hns : decide (j + 1 = 0) = false := by simp
            simp only [hns, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            by_cases hEq : j₀ = j + 1
            · right; subst hEq; exact hpne
            · left; exact ih (by omega) (by omega)
      have hidx : off + (t - off) = t := by omega
      simpa [hidx] using hprop (t - off) (by omega) (by omega)
    let χ : Fin (q + P + 6 * steps.length) → Fin q := fun v =>
      if hvq : v.val < q then ⟨v.val, hvq⟩
      else if hvp : v.val < q + P then d ⟨v.val - q, by omega⟩
      else
        let off := v.val - (q + P)
        let t := off / 6
        let r := off % 6
        if ht : t < steps.length then
          let st := steps[t]'ht
          let matched : Bool := decide (d st.coord = st.forb)
          let prevEsc : Bool :=
            if st.isStart then false else if 0 < t then colorEscapedFn steps d (t - 1) else false
          let escNow : Bool := prevEsc || !matched
          if r = 0 then if matched then c0 else st.forb
          else if r = 1 then if matched then c1 else c0
          else if r = 2 then if matched then c0 else c1
          else if r = 3 then if !matched then c2 else if prevEsc then c0 else c2
          else if r = 4 then if !matched then c0 else if prevEsc then c2 else c1
          else if escNow then c1 else c0
        else c0
    have hχ_pal : ∀ (v : Fin (q + P + 6 * steps.length)) (hvq : v.val < q),
        χ v = ⟨v.val, hvq⟩ := fun v hvq => by
      dsimp only [χ]; simp [hvq]
    have hχ_coord : ∀ (v : Fin (q + P + 6 * steps.length)) (h1 : ¬ v.val < q) (h2 : v.val < q + P),
        χ v = d ⟨v.val - q, by omega⟩ := fun v h1 h2 => by
      dsimp only [χ]; simp [h1, h2]
    have hχ_step : ∀ (v : Fin (q + P + 6 * steps.length)) (hge : q + P ≤ v.val)
        (t : ℕ) (ht : t < steps.length) (hd : (v.val - (q + P)) / 6 = t)
        (r : ℕ) (hr : (v.val - (q + P)) % 6 = r),
        let st := steps[t]'ht
        let matched : Bool := decide (d st.coord = st.forb)
        let prevEsc : Bool :=
          if st.isStart then false else if 0 < t then colorEscapedFn steps d (t - 1) else false
        let escNow : Bool := prevEsc || !matched
        χ v =
          if r = 0 then if matched then c0 else st.forb
          else if r = 1 then if matched then c1 else c0
          else if r = 2 then if matched then c0 else c1
          else if r = 3 then if !matched then c2 else if prevEsc then c0 else c2
          else if r = 4 then if !matched then c0 else if prevEsc then c2 else c1
          else if escNow then c1 else c0 := by
      intro v hge t ht hd r hr
      have h1 : ¬ v.val < q := by omega
      have h2 : ¬ v.val < q + P := by omega
      dsimp only [χ]
      simp only [h1, h2, ↓reduceDIte, hd, hr, ht]
    -- Verify `χ (y_t) = if colorEscapedFn steps d t then c1 else c0` for all `t < steps.length`!
    have hχ_y : ∀ (t : ℕ) (ht : t < steps.length),
        χ ⟨q + P + 6 * t + 5, by omega⟩ = if colorEscapedFn steps d t then c1 else c0 := by
      intro t ht
      rw [hχ_step ⟨q + P + 6 * t + 5, by omega⟩ (by dsimp; omega) t ht (by dsimp; omega) 5
        (by dsimp; omega)]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      have hesc_eq : ((if (steps[t]'ht).isStart = true then false
            else if 0 < t then colorEscapedFn steps d (t - 1) else false) ||
            !decide (d (steps[t]'ht).coord = (steps[t]'ht).forb)) = colorEscapedFn steps d t := by
        cases t with
        | zero =>
            rw [colorEscapedFn, List.getElem?_eq_getElem ht]
            by_cases hs : (steps[0]'ht).isStart = true <;> simp [hs]
        | succ m =>
            rw [colorEscapedFn, List.getElem?_eq_getElem ht]
            by_cases hs : (steps[m + 1]'ht).isStart = true <;> simp [hs]
      rw [hesc_eq]
    have hdir_prop : ∀ x y : Fin (q + P + 6 * steps.length),
        forbidColorDir q steps x y = true → χ x ≠ χ y := by
      intro x y hdir
      unfold forbidColorDir at hdir
      by_cases hpal : x.val < q ∧ y.val < q
      · simp only [hpal.1, hpal.2, and_self, ↓reduceIte, decide_eq_true_eq] at hdir
        rw [hχ_pal x hpal.1, hχ_pal y hpal.2]
        intro hEq; have hval : x.val = y.val := by simpa using congrArg Fin.val hEq
        omega
      · simp only [hpal, ↓reduceIte] at hdir
        by_cases hy : q + P ≤ y.val
        · simp only [hy, ↓reduceIte] at hdir
          set t := (y.val - (q + P)) / 6 with ht_def
          have ht : t < steps.length := by omega
          rw [List.getElem?_eq_getElem ht] at hdir
          set st := steps[t]'ht
          have hrem : (y.val - (q + P)) % 6 = 0 ∨ (y.val - (q + P)) % 6 = 1 ∨
              (y.val - (q + P)) % 6 = 2 ∨ (y.val - (q + P)) % 6 = 3 ∨
              (y.val - (q + P)) % 6 = 4 ∨ (y.val - (q + P)) % 6 = 5 := by omega
          rcases hrem with r0 | r1 | r2 | r3 | r4 | r5
          · simp only [r0, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
              decide_eq_true_eq] at hdir
            rw [hχ_step y hy t ht ht_def.symm 0 r0]
            simp only [↓reduceIte]
            obtain ⟨hf0, hxv | ⟨hxq, hx0, hxf⟩⟩ := hdir
            · have hxn : ¬ x.val < q := by omega
              have hxp : x.val < q + P := by have := st.coord.isLt; omega
              rw [hχ_coord x hxn hxp]
              have hxcoord : (⟨x.val - q, by omega⟩ : Fin P) = st.coord := Fin.ext (by dsimp; omega)
              rw [hxcoord]
              by_cases hm : d st.coord = st.forb
              · simp only [st, hm, decide_true, ↓reduceIte]
                intro hEq; exact hf0 (by simpa [hm] using congrArg Fin.val hEq)
              · simp only [st, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact hm
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, st] at hval hxf <;> omega
          · simp only [r1, Nat.one_ne_zero, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hdir
            rw [hχ_step y hy t ht ht_def.symm 1 r1]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            rcases hdir with ⟨hx2, hxq⟩ | hsrc
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c1] at hval <;> omega
            · by_cases hf0 : st.forb.val = 0
              · simp only [hf0, ↓reduceIte, decide_eq_true_eq] at hsrc
                have hxn : ¬ x.val < q := by omega
                have hxp : x.val < q + P := by have := st.coord.isLt; omega
                rw [hχ_coord x hxn hxp]
                have hxcoord : (⟨x.val - q, by omega⟩ : Fin P) = st.coord := Fin.ext (by dsimp; omega)
                rw [hxcoord]
                by_cases hm : d st.coord = st.forb
                · simp only [st, hm, decide_true, ↓reduceIte]
                  intro hEq
                  have hval := congrArg Fin.val hEq; dsimp only [c1, st] at hval hf0; omega
                · simp only [st, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
                  intro hEq; apply hm; apply Fin.ext
                  have hval := congrArg Fin.val hEq; dsimp only [c0, st] at hval hf0 ⊢; omega
              · simp only [hf0, ↓reduceIte, decide_eq_true_eq] at hsrc
                rw [hχ_step x (by omega) t ht (by omega) 0 (by omega)]
                simp only [↓reduceIte]
                by_cases hm : d st.coord = st.forb
                · simp only [st, hm, decide_true, ↓reduceIte]
                  intro hEq; have hval := congrArg Fin.val hEq; dsimp [c0, c1] at hval; omega
                · simp only [st, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
                  intro hEq; exact hf0 (congrArg Fin.val hEq)
          · simp only [r2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.or_eq_true,
              decide_eq_true_eq] at hdir
            rw [hχ_step y hy t ht ht_def.symm 2 r2]
            simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            rcases hdir with hxw | ⟨hx2, hxq⟩
            · rw [hχ_step x (by omega) t ht (by omega) 1 (by omega)]
              simp only [Nat.one_ne_zero, ↓reduceIte]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c1] at hval <;> omega
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c1] at hval <;> omega
          · simp only [r3, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.or_eq_true,
              decide_eq_true_eq] at hdir
            rw [hχ_step y hy t ht ht_def.symm 3 r3]
            simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            rcases hdir with (⟨hx1, hxq⟩ | ⟨hx3, hxq⟩) | hprev
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c2] at hval <;> omega
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c2] at hval <;> omega
            · by_cases hst : st.isStart = true
              · simp only [hst, ↓reduceIte, decide_eq_true_eq] at hprev
                rw [hχ_pal x hprev.2]
                simp only [st, hst, ↓reduceIte, Bool.false_eq_true]
                split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                  dsimp [c2] at hval <;> omega
              · have hstf : st.isStart = false := Bool.eq_false_iff.mpr hst
                simp only [hstf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hprev
                obtain ⟨htpos, hxEq⟩ := hprev
                have hx_fin : x = ⟨q + P + 6 * (t - 1) + 5, by omega⟩ := Fin.ext hxEq
                rw [hx_fin, hχ_y (t - 1) (by omega)]
                simp only [st, hstf, Bool.false_eq_true, ↓reduceIte, htpos]
                cases colorEscapedFn steps d (t - 1) <;>
                  (simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;>
                    intro hEq <;> have hval := congrArg Fin.val hEq <;>
                    dsimp [c0, c1, c2] at hval <;> omega)
          · simp only [r4, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.or_eq_true,
              decide_eq_true_eq] at hdir
            rw [hχ_step y hy t ht ht_def.symm 4 r4]
            simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            rcases hdir with (hxa | hxb) | ⟨hx3, hxq⟩
            · rw [hχ_step x (by omega) t ht (by omega) 2 (by omega)]
              simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
              cases decide (d (steps[t]'ht).coord = (steps[t]'ht).forb) <;>
                cases (if (steps[t]'ht).isStart then false
                  else if 0 < t then colorEscapedFn steps d (t - 1) else false) <;>
                (intro hEq; have hval := congrArg Fin.val hEq; dsimp [c0, c1, c2] at hval; omega)
            · rw [hχ_step x (by omega) t ht (by omega) 3 (by omega)]
              simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
              cases decide (d (steps[t]'ht).coord = (steps[t]'ht).forb) <;>
                cases (if (steps[t]'ht).isStart then false
                  else if 0 < t then colorEscapedFn steps d (t - 1) else false) <;>
                (intro hEq; have hval := congrArg Fin.val hEq; dsimp [c0, c1, c2] at hval; omega)
            · rw [hχ_pal x hxq]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c1, c2] at hval <;> omega
          · simp only [r5, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq] at hdir
            rcases hdir with (hxg | ⟨hx2, hxq⟩) | ⟨hend, hx0, hxq⟩
            · rw [hχ_step y hy t ht ht_def.symm 5 r5, hχ_step x (by omega) t ht (by omega) 4 (by omega)]
              simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
              cases decide (d (steps[t]'ht).coord = (steps[t]'ht).forb) <;>
                cases (if (steps[t]'ht).isStart then false
                  else if 0 < t then colorEscapedFn steps d (t - 1) else false) <;>
                (intro hEq; have hval := congrArg Fin.val hEq; dsimp [c0, c1, c2] at hval; omega)
            · rw [hχ_step y hy t ht ht_def.symm 5 r5, hχ_pal x hxq]
              simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
              split_ifs <;> intro hEq <;> have hval := congrArg Fin.val hEq <;>
                dsimp [c0, c1] at hval <;> omega
            · have hy_fin : y = ⟨q + P + 6 * t + 5, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hy_fin, hχ_y t ht, hesc_end t ht hend, hχ_pal x hxq]
              simp only [↓reduceIte]
              intro hEq; have hval := congrArg Fin.val hEq; dsimp [c1] at hval; omega
        · simp [hy] at hdir
    refine ⟨χ, fun u v huv => ?_⟩
    dsimp only [forbidColorGraph] at huv
    by_cases hEq : u = v
    · simp [hEq] at huv
    · simp only [hEq, ↓reduceIte, Bool.or_eq_true] at huv
      rcases huv with h | h
      · exact hdir_prop u v h
      · exact (hdir_prop v u h).symm

/-- `q`-Coloring instance parameterized by pathwidth. -/
abbrev PWKColInst : Type := Σ N : ℕ, SimpleGraphSpec N

/-- **`q`-Coloring parameterized by pathwidth (`pwKColProblem q`):**
`param = pathWidth (simpleGraphToHypergraph G)`, `size = N`, `Yes = IsKColorable G q`. -/
noncomputable def pwKColProblem (q : ℕ) : ParamProblem where
  Inst := PWKColInst
  param x := pathWidth (simpleGraphToHypergraph x.2)
  size x := x.1
  Yes x := IsKColorable x.2 q

/-- Complete graph `K_N` (used as the unsatisfiable `K_{q + 1}` gadget when `∅ ∈ φ`). -/
def cliqueGraph (N : ℕ) : SimpleGraphSpec N where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl u := by simp

private theorem cliqueGraph_not_colorable (q : ℕ) : ¬ IsKColorable (cliqueGraph (q + 1)) q := by
  rintro ⟨χ, hχ⟩
  have hinj : Function.Injective χ := by
    intro u v huv
    by_contra hne
    exact hχ u v (by simp [cliqueGraph, hne]) huv
  have hle := Fintype.card_le_of_injective χ hinj
  simp at hle

private theorem cliqueGraph_pathWidth_le (N : ℕ) (_hN : 1 ≤ N) :
    HasPathWidth (simpleGraphToHypergraph (cliqueGraph N)) (N - 1) := by
  refine ⟨intervalPathDecomp (cliqueGraph N) 1 (by omega) (fun _ => 0) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ _ => ⟨0, by omega, by omega, by omega, by omega, by omega⟩), ?_⟩
  have h1 := intervalPathDecomp_width_le (cliqueGraph N) 1 (by omega) (fun _ => 0) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => by omega) (fun _ _ _ => ⟨0, by omega, by omega, by omega, by omega, by omega⟩) N
    (fun _ _ => (List.length_filter_le _ _).trans (by simp))
  exact h1

/-- Full LMS base-`q` block-encoded `k`-SAT → Pathwidth-`⌈n/b⌉*g + q + 6` `q`-Coloring reduction. -/
noncomputable def lmsColorReduce {k : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (x : (kSAT k).Inst) : PWKColInst :=
  if (∅ : Clause x.1) ∈ x.2.1 then ⟨q + 1, cliqueGraph (q + 1)⟩
  else
    let steps := flattenConstraints (cnfToBlockConstraints q b g hq hb x.2.1)
    ⟨q + numBlocks x.1 b * g + 6 * steps.length, forbidColorGraph q steps⟩

private theorem lmsColorReduce_eq_empty {k : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (x : (kSAT k).Inst) (h : (∅ : Clause x.1) ∈ x.2.1) :
    lmsColorReduce q b g hq hb x = ⟨q + 1, cliqueGraph (q + 1)⟩ := by
  unfold lmsColorReduce; simp [h]

private theorem lmsColorReduce_eq_main {k : ℕ} (q b g : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ b)
    (x : (kSAT k).Inst) (h : (∅ : Clause x.1) ∉ x.2.1) :
    lmsColorReduce q b g hq hb x =
      ⟨q + numBlocks x.1 b * g + 6 * (flattenConstraints (cnfToBlockConstraints q b g hq hb x.2.1)).length,
        forbidColorGraph q (flattenConstraints (cnfToBlockConstraints q b g hq hb x.2.1))⟩ := by
  unfold lmsColorReduce; simp [h]

/-- **LMS '11/'18 `(q - ε)^{pw}` `q`-Coloring Lower Bound under `SETH` (`q ≥ 3`):**
For every `q ≥ 3`, assuming `SETH M` and polynomial-time implementability of `lmsColorReduce` in
`M`, no algorithm in `M` decides `pwKColProblem q` in time `O^*((num / den)^{pw})` for any
rational `num / den < q`. -/
theorem not_inBaseTime_pwKCol_of_seth {M : TimeModel} {q : ℕ} (hq : 3 ≤ q) (hseth : SETH M)
    (himpl : ∀ (k b g : ℕ) (hb : 1 ≤ b), ∃ U Ku cu,
      (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
      M.Computes (fun x => [lmsColorReduce q b g (by omega) hb x]) U)
    {num den : ℕ} (hden : 1 ≤ den) (hlt : num < q * den) :
    ¬ InBaseTime M (pwKColProblem q) num den := by
  refine not_inBaseTime_of_block_pw_reduction (q := q) (by omega) hseth ?_ hden hlt
  intro k b g hb hg h2b
  have hq1 : 1 ≤ q := by omega
  have hb1 : 1 ≤ b := by omega
  let Cparam := b * g + b * (q + 6)
  let Ssize := q + 2 + g + 6 * (q ^ g * g + (2 ^ b) ^ k * (k * g))
  refine ⟨Cparam, Ssize, 1, lmsColorReduce q b g hq1 hb1, ?_, ?_, ?_, himpl k b g hb1⟩
  · -- Correctness.
    intro x
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsColorReduce_eq_empty q b g hq1 hb1 x hemp]
      dsimp only [kSAT, pwKColProblem]
      exact ⟨fun ⟨α, hα⟩ => absurd (hα ∅ hemp) (by rintro ⟨_, h, _⟩; exact Finset.notMem_empty _ h),
        fun hc => absurd hc (cliqueGraph_not_colorable q)⟩
    · rw [lmsColorReduce_eq_main q b g hq1 hb1 x hemp]
      dsimp only [kSAT, pwKColProblem]
      rw [forbidColorGraph_colorable_iff q hq _ (cnfToBlockConstraints_nonempty q b g hq1 hb1 hg _ hemp)]
      exact cnfToBlockConstraints_spec q b g hq1 hb1 h2b x.2.1 hemp
  · -- Pathwidth bound: `b * pw ≤ g * n + Cparam`.
    intro x
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsColorReduce_eq_empty q b g hq1 hb1 x hemp]
      dsimp only [pwKColProblem]
      have hpw : pathWidth (simpleGraphToHypergraph (cliqueGraph (q + 1))) ≤ q :=
        pathWidth_le_of_hasPathWidth (cliqueGraph_pathWidth_le (q + 1) (by omega))
      dsimp only [Cparam]
      have : b * pathWidth (simpleGraphToHypergraph (cliqueGraph (q + 1))) ≤ b * q :=
        Nat.mul_le_mul_left b hpw
      nlinarith
    · rw [lmsColorReduce_eq_main q b g hq1 hb1 x hemp]
      dsimp only [pwKColProblem]
      let steps := flattenConstraints (cnfToBlockConstraints q b g hq1 hb1 x.2.1)
      have hpw : pathWidth (simpleGraphToHypergraph (forbidColorGraph q steps)) ≤
          numBlocks x.1 b * g + q + 6 :=
        pathWidth_le_of_hasPathWidth (forbidColorGraph_hasPathWidth q steps)
      have hB : b * numBlocks x.1 b ≤ x.1 + b := mul_numBlocks_le x.1 b
      dsimp only [Cparam]
      have h1 : b * (numBlocks x.1 b * g) = (b * numBlocks x.1 b) * g := by ring
      have h2 : (b * numBlocks x.1 b) * g ≤ (x.1 + b) * g := Nat.mul_le_mul_right g hB
      nlinarith
  · -- Linear size bound.
    intro x
    set s := (kSAT k).size x + 1
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    rw [pow_one]
    by_cases hemp : (∅ : Clause x.1) ∈ x.2.1
    · rw [lmsColorReduce_eq_empty q b g hq1 hb1 x hemp]
      dsimp only [pwKColProblem]
      have hSge : q + 2 ≤ Ssize := by dsimp only [Ssize]; omega
      have hmul : Ssize ≤ Ssize * s := Nat.le_mul_of_pos_right Ssize (by omega)
      omega
    · rw [lmsColorReduce_eq_main q b g hq1 hb1 x hemp]
      dsimp only [pwKColProblem]
      rw [length_flattenConstraints]
      have hsteps := (cnfToBlockConstraints_size_bounds q b g hq1 hb1 x.2.1 x.2.2).2
      have hB_le' : numBlocks x.1 b ≤ s := by
        have h1 : b * numBlocks x.1 b ≤ x.1 + b := mul_numBlocks_le x.1 b
        have h2 : numBlocks x.1 b ≤ x.1 + 1 := by nlinarith
        dsimp [s, kSAT]; omega
      have hphi_le : x.2.1.card ≤ s := by dsimp [s, kSAT]; omega
      have hstep_le : ((cnfToBlockConstraints q b g hq1 hb1 x.2.1).map List.length).sum ≤
          (q ^ g * g + (2 ^ b) ^ k * (k * g)) * s := by
        have h1 : numBlocks x.1 b * (q ^ g * g) ≤ s * (q ^ g * g) := Nat.mul_le_mul_right _ hB_le'
        have h2 : x.2.1.card * ((2 ^ b) ^ k * (k * g)) ≤ s * ((2 ^ b) ^ k * (k * g)) :=
          Nat.mul_le_mul_right _ hphi_le
        have h3 : numBlocks x.1 b * q ^ g * g = numBlocks x.1 b * (q ^ g * g) := by ring
        have h4 : x.2.1.card * (2 ^ b) ^ k * (k * g) = x.2.1.card * ((2 ^ b) ^ k * (k * g)) := by ring
        nlinarith
      have hBg_le : numBlocks x.1 b * g ≤ g * s := by
        have := Nat.mul_le_mul_right g hB_le'; linarith
      dsimp only [Ssize]; nlinarith

/-- **LMS '11/'18 `(3 - ε)^{pw}` `3`-Coloring Lower Bound under `SETH`:**
Specialization of `not_inBaseTime_pwKCol_of_seth` to `q = 3`. -/
theorem not_inBaseTime_pw3Col_of_seth {M : TimeModel} (hseth : SETH M)
    (himpl : ∀ (k b g : ℕ) (hb : 1 ≤ b), ∃ U Ku cu,
      (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
      M.Computes (fun x => [lmsColorReduce 3 b g (by omega) hb x]) U)
    {num den : ℕ} (hden : 1 ≤ den) (hlt : num < 3 * den) :
    ¬ InBaseTime M (pwKColProblem 3) num den :=
  not_inBaseTime_pwKCol_of_seth (le_refl 3) hseth himpl hden hlt


end PNP.LMSBlockEncodingColoringCore
