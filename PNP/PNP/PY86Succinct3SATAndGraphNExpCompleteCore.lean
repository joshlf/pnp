/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86SuccinctCircuitAndNExpModelCore

/-!
# Succinct 3-SAT, Succinct Graph `NEXP`-Completeness, and Unconditional Separations (PY86)

This module proves the flagship completeness and exponential-jump theorems of
Christos H. Papadimitriou and Mihalis Yannakakis (1986),
*"A note on succinct representations of graphs"*, *Information and Control* **71**(3):181–185
(`doi:10.1016/s0019-9958(86)80009-2`), together with the Galperin–Wigderson (1983) / Wagner (1986)
`EXP`-completeness of `SuccinctCVP`:

1. **Concrete Languages & `Succinct` Operators (`Section 1`):**
   - `sat3Lang` (`3SAT` on all-possible-3-clauses truth tables `T[l₀, l₁, l₂]`) and `Succinct3SAT`,
   - `col3Lang` (`3-Colorability` on adjacency matrices) and `Succinct3Colorability`,
   - `indSetLang` (`IndependentSet` of target size `|V| / 4` on adjacency matrices) and
     `SuccinctIndependentSet`,
   - `cvpLang` (monotone-indexed Boolean DAG circuit value problem) and `SuccinctCVP`.
2. **Verified `CBuilder` Arithmetic & Matching Combinators (`Section 2`):**
   - `emitIncEq` (exact `bs = as + 1` with no overflow), `emitLtConst` (exact `val < k`),
     `emitTagTriples`, `emitBitMux`, and `emitInputSliceEq`.
3. **Exact 1-Bit Uniform Projections `3SAT → 3Colorability` and `3SAT → IndependentSet` (`Section 3`):**
   - Stockmeyer 5-vertex dual-`OR2` clause gadget (`col3_projection_correct`, `col3AddrCircuit`,
     `col3ModeCircuit`, `col3_circuits_spec`) and loopless 8-vertex 2-clique clause gadget
     (`indSet_projection_correct`, `indSetAddrCircuit`, `indSetModeCircuit`, `indSet_circuits_spec`),
     compiled uniformly via the declarative `BExpr` / `mkMultiBExpr` / `mkSuccBExpr` compiler.

Cook–Levin exponential tableau compilation (`PYNTM → Succinct3SAT`), deterministic tableau
compilation (`PYNTM → SuccinctCVP`), the concrete `py86Basis`, and the flagship completeness and
separation theorems live in `PNP.PY86CookLevinAndCVPCompletenessCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.PY86Succinct3SATAndGraphNExpCompleteCore

open PNP.PY86SuccinctCircuitAndNExpModelCore

/-! ## Section 1: Bit-Slicing Helpers and Concrete Expanded Languages -/

/-- Concatenating LSB-first `bitsOfNat w₁ a` and `bitsOfNat w₂ b` yields
`bitsOfNat (w₁ + w₂) (a + 2 ^ w₁ * b)` whenever `a < 2 ^ w₁`. -/
theorem bitsOfNat_append : ∀ (w₁ w₂ a b : Nat), a < 2 ^ w₁ →
    bitsOfNat w₁ a ++ bitsOfNat w₂ b = bitsOfNat (w₁ + w₂) (a + 2 ^ w₁ * b)
  | 0, w₂, a, b, ha => by
      have ha0 : a = 0 := by simp at ha; omega
      subst ha0; simp [bitsOfNat]
  | w₁ + 1, w₂, a, b, ha => by
      have ha' : a / 2 < 2 ^ w₁ := by rw [Nat.pow_succ] at ha; omega
      have hmod : (a + 2 ^ (w₁ + 1) * b) % 2 = a % 2 := by
        rw [Nat.pow_succ, show 2 ^ w₁ * 2 * b = 2 * (2 ^ w₁ * b) by ring, Nat.add_mul_mod_self_left]
      have hdiv : (a + 2 ^ (w₁ + 1) * b) / 2 = a / 2 + 2 ^ w₁ * b := by
        rw [Nat.pow_succ, show 2 ^ w₁ * 2 * b = 2 * (2 ^ w₁ * b) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
      rw [Nat.succ_add]
      simp only [bitsOfNat, List.cons_append, hmod, hdiv]
      rw [bitsOfNat_append w₁ w₂ (a / 2) b ha']

/-- Reading slice `[start .. start + len)` from `bitsOfNat (start + len + rem)` extracts
`bitsOfNat len ((idx / 2 ^ start) % 2 ^ len)`. -/
theorem bitsOfNat_slice (w start len idx : Nat) (hbd : start + len ≤ w) :
    (List.range len).map (fun j => (bitsOfNat w idx).getD (start + j) false) =
      bitsOfNat len (idx / 2 ^ start) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    have hlt : start + j < w := by omega
    rw [bitsOfNat_getD_of_lt hlt]
    have hget : (bitsOfNat len (idx / 2 ^ start)).getD j false =
        (bitsOfNat len (idx / 2 ^ start))[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
    rw [← hget, bitsOfNat_getD_of_lt hj1, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Reading a slice via `natOfBits` extracts `(idx / 2 ^ start) % 2 ^ len`. -/
theorem natOfBits_bitsOfNat_slice (w start len idx : Nat) (hbd : start + len ≤ w) :
    natOfBits ((List.range len).map fun j => (bitsOfNat w idx).getD (start + j) false) =
      (idx / 2 ^ start) % 2 ^ len := by
  rw [bitsOfNat_slice w start len idx hbd, natOfBits_bitsOfNat]

/-- Exact base-2 logarithm identity: `Nat.log2 (2 ^ n) = n`. -/
theorem nat_log2_two_pow (n : Nat) : Nat.log2 (2 ^ n) = n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.log2_def]
      have hge : 2 ≤ 2 ^ n * 2 := by have := @Nat.one_le_two_pow n; omega
      simp only [Nat.pow_succ, hge, ↓reduceIte]
      rw [Nat.mul_div_cancel (2 ^ n) (by decide), ih]

/-- Check whether `n` is a valid `3SAT` table bit-width (`n = 3 * w` with `w ≥ 1`). -/
def isSat3Width (n : Nat) : Bool := decide (3 ≤ n) && (n % 3 == 0)

/-- Evaluate literal index `l` (`l % 2 = 1` negated, `l / 2` = variable index) under `α : Nat → Bool`. -/
def evalLitIdx (α : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 == 1 then !(α (l / 2)) else α (l / 2)

/-- Evaluate literal index `l` under a word assignment `α : Word`. -/
def evalLitWord (α : Word) (l : Nat) : Bool :=
  evalLitIdx (fun v => α.getD v false) l

/-- Decode flat clause index `idx` of literal width `w` into `(l₀, l₁, l₂)`. -/
def decodeClauseTriple (w idx : Nat) : Nat × Nat × Nat :=
  let m := 2 ^ w
  let l0 := idx % m
  let r1 := idx / m
  let l1 := r1 % m
  let l2 := (r1 / m) % m
  (l0, l1, l2)

/-- Encode 3-literal triple `(l₀, l₁, l₂)` into its flat index `l₀ + 2^w * (l₁ + 2^w * l₂)`. -/
def encodeClauseTriple (w l0 l1 l2 : Nat) : Nat :=
  l0 + 2 ^ w * (l1 + 2 ^ w * l2)

/-- `encodeClauseTriple` lies strictly below `2 ^ (3 * w)` whenever each literal is `< 2 ^ w`. -/
theorem encodeClauseTriple_lt {w l0 l1 l2 : Nat}
    (h0 : l0 < 2 ^ w) (h1 : l1 < 2 ^ w) (h2 : l2 < 2 ^ w) :
    encodeClauseTriple w l0 l1 l2 < 2 ^ (3 * w) := by
  unfold encodeClauseTriple
  have hpow : 2 ^ (3 * w) = 2 ^ w * (2 ^ w * 2 ^ w) := by
    rw [show 3 * w = w + (w + w) by omega, Nat.pow_add, Nat.pow_add]
  rw [hpow]
  have h12 : l1 + 2 ^ w * l2 < 2 ^ w * 2 ^ w := by nlinarith
  nlinarith

/-- Round-trip law for `decodeClauseTriple` and `encodeClauseTriple`. -/
theorem decodeClauseTriple_encode {w l0 l1 l2 : Nat}
    (h0 : l0 < 2 ^ w) (h1 : l1 < 2 ^ w) (h2 : l2 < 2 ^ w) :
    decodeClauseTriple w (encodeClauseTriple w l0 l1 l2) = (l0, l1, l2) := by
  unfold decodeClauseTriple encodeClauseTriple; dsimp only
  have hm : 0 < 2 ^ w := Nat.two_pow_pos w
  have heq0 : (l0 + 2 ^ w * (l1 + 2 ^ w * l2)) % 2 ^ w = l0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hdiv0 : (l0 + 2 ^ w * (l1 + 2 ^ w * l2)) / 2 ^ w = l1 + 2 ^ w * l2 := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h0, Nat.zero_add]
  have heq1 : (l1 + 2 ^ w * l2) % 2 ^ w = l1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hdiv1 : (l1 + 2 ^ w * l2) / 2 ^ w = l2 := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1, Nat.zero_add]
  rw [heq0, hdiv0, heq1, hdiv1, Nat.mod_eq_of_lt h2]

/-- Inverse law: re-encoding `decodeClauseTriple w idx` recovers `idx` for `idx < 2 ^ (3 * w)`. -/
theorem encodeClauseTriple_decode {w idx : Nat} (h : idx < 2 ^ (3 * w)) :
    let (l0, l1, l2) := decodeClauseTriple w idx
    l0 < 2 ^ w ∧ l1 < 2 ^ w ∧ l2 < 2 ^ w ∧ encodeClauseTriple w l0 l1 l2 = idx := by
  unfold decodeClauseTriple encodeClauseTriple; dsimp only
  have hm : 0 < 2 ^ w := Nat.two_pow_pos w
  have hpow : 2 ^ (3 * w) = 2 ^ w * 2 ^ w * 2 ^ w := by
    rw [show 3 * w = w + w + w by omega, Nat.pow_add, Nat.pow_add]
  have hlt2 : idx / 2 ^ w / 2 ^ w < 2 ^ w := by
    rw [Nat.div_div_eq_div_mul]; apply Nat.div_lt_of_lt_mul; rw [← hpow]; exact h
  refine ⟨Nat.mod_lt idx hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, ?_⟩
  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_add_div (idx / 2 ^ w) (2 ^ w), Nat.mod_add_div idx (2 ^ w)]

/-- Bit-level decomposition of `encodeClauseTriple`: `bitsOfNat (3 * w)` equals the concatenation
of the three `w`-bit literal indices. -/
theorem bitsOfNat_encodeClauseTriple {w l0 l1 l2 : Nat}
    (h0 : l0 < 2 ^ w) (h1 : l1 < 2 ^ w) (h2 : l2 < 2 ^ w) :
    bitsOfNat (3 * w) (encodeClauseTriple w l0 l1 l2) =
      bitsOfNat w l0 ++ bitsOfNat w l1 ++ bitsOfNat w l2 := by
  unfold encodeClauseTriple
  have h12 : l1 + 2 ^ w * l2 < 2 ^ (w + w) := by
    rw [Nat.pow_add]; nlinarith
  have hcat1 := bitsOfNat_append w w l1 l2 h1
  have hcat2 := bitsOfNat_append w (w + w) l0 (l1 + 2 ^ w * l2) h0
  rw [← hcat1] at hcat2
  rw [show 3 * w = w + (w + w) by omega, ← hcat2, List.append_assoc]

/-- Computable verifier checking whether word assignment `α` satisfies all active clauses of
a `2 ^ (3 * w)`-bit 3-CNF truth table `T`. -/
def sat3Satisfies (w : Nat) (T α : Word) : Bool :=
  (List.range (2 ^ (3 * w))).all fun idx =>
    if T.getD idx false then
      let (l0, l1, l2) := decodeClauseTriple w idx
      evalLitWord α l0 || evalLitWord α l1 || evalLitWord α l2
    else true

/-- Concrete expanded `3SAT` language over all-possible-3-clauses truth tables `T[l₀, l₁, l₂]`. -/
def sat3Lang (T : Word) : Bool :=
  let n := Nat.log2 T.length
  if T.length == 2 ^ n && isSat3Width n then
    let w := n / 3
    (wordsOfLen (2 ^ (w - 1))).any fun α => sat3Satisfies w T α
  else false

/-- Concrete `Succinct3SAT := Succinct(sat3Lang)` language. -/
def Succinct3SAT : Lang := SuccinctLang sat3Lang

/-- Semantic characterization of `sat3Lang` on any `2 ^ (3 * w)`-bit truth table (`w ≥ 1`). -/
theorem sat3Lang_iff {w : Nat} (hw : 1 ≤ w) {T : Word} (hT : T.length = 2 ^ (3 * w)) :
    sat3Lang T = true ↔
      ∃ α : Nat → Bool, ∀ l0 l1 l2 : Nat, l0 < 2 ^ w → l1 < 2 ^ w → l2 < 2 ^ w →
        T.getD (encodeClauseTriple w l0 l1 l2) false = true →
        (evalLitIdx α l0 || evalLitIdx α l1 || evalLitIdx α l2) = true := by
  have hwid : isSat3Width (3 * w) = true := by
    unfold isSat3Width; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  have hdiv : 3 * w / 3 = w := by omega
  unfold sat3Lang; dsimp only
  simp only [hT, nat_log2_two_pow, beq_self_eq_true, hwid, Bool.true_and, ↓reduceIte, hdiv,
    List.any_eq_true]
  constructor
  · rintro ⟨αw, _, hsat⟩
    refine ⟨fun v => αw.getD v false, fun l0 l1 l2 h0 h1 h2 hact => ?_⟩
    simp only [sat3Satisfies, List.all_eq_true, List.mem_range] at hsat
    have hlt := encodeClauseTriple_lt h0 h1 h2
    have hcl := hsat (encodeClauseTriple w l0 l1 l2) hlt
    simp only [hact, ↓reduceIte, decodeClauseTriple_encode h0 h1 h2] at hcl
    exact hcl
  · rintro ⟨α, hα⟩
    let αw : Word := (List.range (2 ^ (w - 1))).map α
    have hlen : αw.length = 2 ^ (w - 1) := by simp [αw]
    refine ⟨αw, (mem_wordsOfLen_iff _ _).mpr hlen, ?_⟩
    simp only [sat3Satisfies, List.all_eq_true, List.mem_range]
    intro idx hidx
    cases hact : T.getD idx false with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        obtain ⟨h0, h1, h2, henc⟩ := encodeClauseTriple_decode hidx
        set t := decodeClauseTriple w idx
        have hlit (l : Nat) (hl : l < 2 ^ w) : evalLitWord αw l = evalLitIdx α l := by
          unfold evalLitWord evalLitIdx
          have hvl : l / 2 < 2 ^ (w - 1) := by
            have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by
              rw [← Nat.pow_succ, show (w - 1).succ = w by omega]
            omega
          have hget : αw.getD (l / 2) false = α (l / 2) := by
            simp [αw, List.getD_eq_getElem?_getD, hvl]
          dsimp only; rw [hget]
        rw [hlit t.1 h0, hlit t.2.1 h1, hlit t.2.2 h2]
        exact hα t.1 t.2.1 t.2.2 h0 h1 h2 (by dsimp only [t, decodeClauseTriple]; rw [henc]; exact hact)

/-- Extract the 2-bit color code (`0, 1, 2, 3`) of vertex `u` from witness word `w`. -/
def col3Color (w : Word) (u : Nat) : Nat :=
  (if w.getD (2 * u) false then 1 else 0) + (if w.getD (2 * u + 1) false then 2 else 0)

/-- Computable verifier checking whether `w` encodes a proper 3-coloring of the `2^k`-vertex graph
whose adjacency matrix is `A` (of length `2 ^ (2 * k)`). -/
def col3Valid (k : Nat) (A w : Word) : Bool :=
  (List.range (2 ^ k)).all (fun u => decide (col3Color w u < 3)) &&
  (List.range (2 ^ k)).all fun u =>
    (List.range (2 ^ k)).all fun v =>
      if A.getD (u + 2 ^ k * v) false then col3Color w u != col3Color w v else true

/-- Concrete expanded `3-Colorability` language over `2^k × 2^k` adjacency matrices (`k ≥ 1`). -/
def col3Lang (A : Word) : Bool :=
  let n := Nat.log2 A.length
  if A.length == 2 ^ n && decide (2 ≤ n) && (n % 2 == 0) then
    let k := n / 2
    (wordsOfLen (2 * 2 ^ k)).any fun w => col3Valid k A w
  else false

/-- Concrete `Succinct3Colorability := Succinct(col3Lang)` language. -/
def Succinct3Colorability : Lang := SuccinctLang col3Lang

/-- Semantic characterization of `col3Lang` on any `2 ^ (2 * k)`-bit adjacency matrix (`k ≥ 1`). -/
theorem col3Lang_iff {k : Nat} (hk : 1 ≤ k) {A : Word} (hA : A.length = 2 ^ (2 * k)) :
    col3Lang A = true ↔
      ∃ c : Nat → Fin 3, ∀ u v : Nat, u < 2 ^ k → v < 2 ^ k →
        A.getD (u + 2 ^ k * v) false = true → c u ≠ c v := by
  have hdiv : 2 * k / 2 = k := by omega
  unfold col3Lang; dsimp only
  simp only [hA, nat_log2_two_pow, beq_self_eq_true, show decide (2 ≤ 2 * k) = true by simp; omega,
    show ((2 * k) % 2 == 0) = true by simp, Bool.true_and, ↓reduceIte, hdiv, List.any_eq_true]
  constructor
  · rintro ⟨w, _, hval⟩
    simp only [col3Valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hval
    rcases hval with ⟨hrng, hedge⟩
    refine ⟨fun u => if h : u < 2 ^ k then ⟨col3Color w u, hrng u h⟩ else ⟨0, by decide⟩,
      fun u v hu hv ha => ?_⟩
    have he := hedge u hu v hv
    simp only [ha, ↓reduceIte, bne_iff_ne] at he
    intro heq
    simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    exact he heq
  · rintro ⟨c, hc⟩
    let w : Word := (List.range (2 * 2 ^ k)).map fun i =>
      if i % 2 == 0 then (c (i / 2)).val % 2 == 1 else (c (i / 2)).val / 2 == 1
    have hwlen : w.length = 2 * 2 ^ k := by simp [w]
    have hcol (u : Nat) (hu : u < 2 ^ k) : col3Color w u = (c u).val := by
      unfold col3Color
      have h0 : 2 * u < 2 * 2 ^ k := by omega
      have h1 : 2 * u + 1 < 2 * 2 ^ k := by omega
      have hg0 : w.getD (2 * u) false = ((c u).val % 2 == 1) := by
        simp [w, List.getD_eq_getElem?_getD, h0, show 2 * u / 2 = u by omega]
      have hg1 : w.getD (2 * u + 1) false = ((c u).val / 2 == 1) := by
        simp [w, List.getD_eq_getElem?_getD, h1, show (2 * u + 1) % 2 = 1 by omega,
          show (2 * u + 1) / 2 = u by omega]
      rw [hg0, hg1]
      have hlt : (c u).val < 3 := (c u).isLt
      rcases (show (c u).val = 0 ∨ (c u).val = 1 ∨ (c u).val = 2 by omega) with h | h | h <;>
        simp [h]
    refine ⟨w, (mem_wordsOfLen_iff _ _).mpr hwlen, ?_⟩
    simp only [col3Valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨fun u hu => by rw [hcol u hu]; exact (c u).isLt, fun u hu v hv => ?_⟩
    cases ha : A.getD (u + 2 ^ k * v) false with
    | false => rfl
    | true =>
        simp only [↓reduceIte, bne_iff_ne]
        rw [hcol u hu, hcol v hv]
        intro heq; exact hc u v hu hv ha (Fin.ext heq)

/-- Computable verifier checking whether indicator word `s` marks an independent set of size
`≥ 2 ^ (k - 2)` in the `2^k`-vertex graph with adjacency matrix `A` (loopless check `u ≠ v`). -/
def indSetValid (k : Nat) (A s : Word) : Bool :=
  decide (2 ^ (k - 2) ≤ (List.range (2 ^ k)).countP fun u => s.getD u false) &&
  (List.range (2 ^ k)).all fun u =>
    if s.getD u false then
      (List.range (2 ^ k)).all fun v =>
        if u != v && s.getD v false then !(A.getD (u + 2 ^ k * v) false) else true
    else true

/-- Concrete expanded `IndependentSet` language (target `K = |V| / 4 = 2 ^ (k - 2)` on `2^k`-vertex
adjacency matrices, `k ≥ 2`). -/
def indSetLang (A : Word) : Bool :=
  let n := Nat.log2 A.length
  if A.length == 2 ^ n && decide (4 ≤ n) && (n % 2 == 0) then
    let k := n / 2
    (wordsOfLen (2 ^ k)).any fun s => indSetValid k A s
  else false

/-- Concrete `SuccinctIndependentSet := Succinct(indSetLang)` language. -/
def SuccinctIndependentSet : Lang := SuccinctLang indSetLang

/-- Semantic characterization of `indSetLang` on any `2 ^ (2 * k)`-bit adjacency matrix (`k ≥ 2`). -/
theorem indSetLang_iff {k : Nat} (hk : 2 ≤ k) {A : Word} (hA : A.length = 2 ^ (2 * k)) :
    indSetLang A = true ↔
      ∃ S : Nat → Bool,
        2 ^ (k - 2) ≤ (List.range (2 ^ k)).countP S ∧
        ∀ u v : Nat, u < 2 ^ k → v < 2 ^ k → u ≠ v → S u = true → S v = true →
          A.getD (u + 2 ^ k * v) false = false := by
  have hdiv : 2 * k / 2 = k := by omega
  unfold indSetLang; dsimp only
  simp only [hA, nat_log2_two_pow, beq_self_eq_true, show decide (4 ≤ 2 * k) = true by simp; omega,
    show ((2 * k) % 2 == 0) = true by simp, Bool.true_and, ↓reduceIte, hdiv, List.any_eq_true]
  constructor
  · rintro ⟨s, _, hval⟩
    simp only [indSetValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hval
    refine ⟨fun u => s.getD u false, hval.1, fun u v hu hv hne hsu hsv => ?_⟩
    have he := hval.2 u hu
    simp only [hsu, ↓reduceIte, List.all_eq_true, List.mem_range] at he
    have he' := he v hv
    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, hsv, and_self, ↓reduceIte,
      Bool.not_eq_true'] at he'
    exact he'
  · rintro ⟨S, hcnt, hind⟩
    let s : Word := (List.range (2 ^ k)).map S
    have hslen : s.length = 2 ^ k := by simp [s]
    have hget (u : Nat) (hu : u < 2 ^ k) : s.getD u false = S u := by
      simp [s, List.getD_eq_getElem?_getD, hu]
    refine ⟨s, (mem_wordsOfLen_iff _ _).mpr hslen, ?_⟩
    simp only [indSetValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    have hcnt' : (List.range (2 ^ k)).countP (fun u => s.getD u false) =
        (List.range (2 ^ k)).countP S := by
      apply List.countP_congr
      intro u hu; rw [List.mem_range] at hu; rw [hget u hu]
    refine ⟨by rw [hcnt']; exact hcnt, fun u hu => ?_⟩
    cases hsu : s.getD u false with
    | false => rfl
    | true =>
        simp only [↓reduceIte, List.all_eq_true, List.mem_range]
        intro v hv
        by_cases hne : u ≠ v
        · cases hsv : s.getD v false with
          | false => simp [hsv]
          | true =>
              simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, hsv, and_self, ↓reduceIte,
                Bool.not_eq_true']
              rw [hget u hu] at hsu; rw [hget v hv] at hsv
              exact hind u v hu hv hne hsu hsv
        · simp [hne]

/-- Gate opcode semantics for the monotone-indexed DAG Circuit Value Problem (`cvpLang`):
`(false, false) = const false`, `(true, false) = NOT(a)`, `(false, true) = AND(a, b)`,
`(true, true) = OR(a, b)`. -/
def evalCvpOp (op0 op1 a b : Bool) : Bool :=
  match op0, op1 with
  | false, false => false
  | true, false => !a
  | false, true => a && b
  | true, true => a || b

/-- Decode a `k`-bit predecessor index stored in `T` at gate `g` starting at record offset `off`. -/
def cvpReadPred (k : Nat) (T : Word) (g off : Nat) : Nat :=
  let rowBase := g * 2 ^ (k + 2)
  natOfBits ((List.range k).map fun b => T.getD (rowBase + off + b) false)

/-- Evaluate gate `g` of a `2^k`-gate monotone DAG described by table `T` given previously computed
wire values `vals` (of length `g`). -/
def cvpEvalGate (k : Nat) (T : Word) (g : Nat) (vals : List Bool) : Bool :=
  let rowBase := g * 2 ^ (k + 2)
  let op0 := T.getD rowBase false
  let op1 := T.getD (rowBase + 1) false
  let u := cvpReadPred k T g 2
  let v := cvpReadPred k T g (2 + k)
  let vu := if u < g then vals.getD u false else false
  let vv := if v < g then vals.getD v false else false
  evalCvpOp op0 op1 vu vv

/-- Iteratively evaluate gates `0, 1, ..., n - 1` of a `2^k`-gate monotone DAG table `T`. -/
def cvpEvalPrefix (k : Nat) (T : Word) : Nat → List Bool
  | 0 => []
  | g + 1 =>
      let prev := cvpEvalPrefix k T g
      prev ++ [cvpEvalGate k T g prev]

/-- Exact length of `cvpEvalPrefix k T n`. -/
@[simp] theorem cvpEvalPrefix_length (k : Nat) (T : Word) :
    ∀ n : Nat, (cvpEvalPrefix k T n).length = n
  | 0 => rfl
  | g + 1 => by simp [cvpEvalPrefix, cvpEvalPrefix_length k T g]

/-- Prefix invariance of `cvpEvalPrefix`: gate `i < n` has the same value in `cvpEvalPrefix k T m`
for every `m ≥ n`. -/
theorem cvpEvalPrefix_getD_of_lt (k : Nat) (T : Word) :
    ∀ {i m : Nat}, i < m →
      (cvpEvalPrefix k T m).getD i false = (cvpEvalPrefix k T (i + 1)).getD i false
  | i, 0, h => by omega
  | i, m + 1, h => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
      · rfl
      · unfold cvpEvalPrefix
        have hlen : i < (cvpEvalPrefix k T m).length := by simp [hlt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
        exact cvpEvalPrefix_getD_of_lt k T hlt

/-- Value of gate `g` in `cvpEvalPrefix k T (g + 1)` equals `cvpEvalGate k T g (cvpEvalPrefix k T g)`. -/
theorem cvpEvalPrefix_last (k : Nat) (T : Word) (g : Nat) :
    (cvpEvalPrefix k T (g + 1)).getD g false = cvpEvalGate k T g (cvpEvalPrefix k T g) := by
  conv => lhs; unfold cvpEvalPrefix
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), cvpEvalPrefix_length,
    Nat.sub_self]
  simp

/-- Concrete expanded monotone-DAG Circuit Value Problem (`cvpLang`) on `2 ^ (2 * k + 2)`-bit
circuit tables (`k ≥ 2`, returning the output value of the final gate `2^k - 1`). -/
def cvpLang (T : Word) : Bool :=
  let n := Nat.log2 T.length
  if T.length == 2 ^ n && decide (6 ≤ n) && (n % 2 == 0) then
    let k := (n - 2) / 2
    (cvpEvalPrefix k T (2 ^ k)).getD (2 ^ k - 1) false
  else false

/-- Concrete `SuccinctCVP := Succinct(cvpLang)` language. -/
def SuccinctCVP : Lang := SuccinctLang cvpLang


/-! ## Section 2: Verified `CBuilder` Arithmetic and Matching Combinators -/

/-- Emit a ripple-carry equality test checking `natOfBits bs = natOfBits as + (if cin then 1 else 0)`
with NO overflow past the bit-width (`as.length = bs.length`). -/
def emitIncEqAux (b : CBuilder) : List Nat → List Nat → Nat → CBuilder × Nat
  | [], [], cin => b.emit (.not cin)
  | a :: as, bW :: bs, cin =>
      let (b1, x1) := b.emitXor a cin
      let (b2, eqBit) := b1.emitIff bW x1
      let (b3, cout) := b2.emit (.and a cin)
      let (b4, rest) := emitIncEqAux b3 as bs cout
      b4.emit (.and eqBit rest)
  | _, _, _ => b.emit (.const false)

/-- Exact specification of `emitIncEqAux`. -/
theorem emitIncEqAux_spec : ∀ (as bs : List Nat), as.length = bs.length →
    ∀ {b : CBuilder} {cin : Nat}, b.WellFormed →
      (∀ w ∈ as, w < b.gates.length) → (∀ w ∈ bs, w < b.gates.length) → cin < b.gates.length →
      (emitIncEqAux b as bs cin).1.WellFormed ∧ (emitIncEqAux b as bs cin).1.Extends b ∧
      (emitIncEqAux b as bs cin).2 < (emitIncEqAux b as bs cin).1.gates.length ∧
      (emitIncEqAux b as bs cin).1.gates.length ≤ b.gates.length + 12 * as.length + 1 ∧
      ∀ x : Word, (emitIncEqAux b as bs cin).1.evalWire x (emitIncEqAux b as bs cin).2 =
        decide (natOfBits (bs.map (b.evalWire x)) =
          natOfBits (as.map (b.evalWire x)) + if b.evalWire x cin then 1 else 0)
  | [], [], _, b, cin, hb, _, _, hcin => by
      refine ⟨CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hcin]),
        CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [emitIncEqAux, CBuilder.emit], fun x => ?_⟩
      simp only [emitIncEqAux, CBuilder.emit_not, List.map_nil, natOfBits]
      cases b.evalWire x cin <;> rfl
  | a :: as, bW :: bs, hlen, b, cin, hb, has, hbs, hcin => by
      have ha := has a (List.mem_cons_self ..)
      have hbW := hbs bW (List.mem_cons_self ..)
      obtain ⟨hwf1, hext1, hlt1, hlen1, hev1⟩ := CBuilder.emitXor_spec hb ha hcin
      let r1 := b.emitXor a cin
      have hbW1 : bW < r1.1.gates.length := Nat.lt_of_lt_of_le hbW (CBuilder.extends_len_le hext1)
      obtain ⟨hwf2, hext2, hlt2, hlen2, hev2⟩ := CBuilder.emitIff_spec hwf1 hbW1 hlt1
      let r2 := r1.1.emitIff bW r1.2
      have hext20 : r2.1.Extends b := CBuilder.extends_trans hext2 hext1
      have ha2 : a < r2.1.gates.length := Nat.lt_of_lt_of_le ha (CBuilder.extends_len_le hext20)
      have hcin2 : cin < r2.1.gates.length := Nat.lt_of_lt_of_le hcin (CBuilder.extends_len_le hext20)
      let r3 := r2.1.emit (.and a cin)
      have hwf3 : r3.1.WellFormed :=
        CBuilder.emit_wellFormed hwf2 (by simp [SuccGate.valid, ha2, hcin2])
      have hext30 : r3.1.Extends b := CBuilder.extends_trans (CBuilder.emit_extends _ _) hext20
      have hlen3 : r3.1.gates.length = b.gates.length + 11 := by
        have hlen1' : r1.1.gates.length = b.gates.length + 5 := hlen1
        have hlen2' : r2.1.gates.length = r1.1.gates.length + 5 := hlen2
        have hlen3' : r3.1.gates.length = r2.1.gates.length + 1 := by simp [r3, CBuilder.emit]
        omega
      obtain ⟨hwf4, hext4, hlt4, hlen4, hev4⟩ := emitIncEqAux_spec as bs (by simpa using hlen) hwf3
        (fun w hw => Nat.lt_of_lt_of_le (has w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le hext30))
        (fun w hw => Nat.lt_of_lt_of_le (hbs w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le hext30))
        (CBuilder.emit_wire_lt _ _)
      let r4 := emitIncEqAux r3.1 as bs r3.2
      have hlt2_4 : r2.2 < r4.1.gates.length :=
        Nat.lt_of_lt_of_le hlt2 (CBuilder.extends_len_le
          (CBuilder.extends_trans hext4 (CBuilder.emit_extends _ _)))
      have hlt4' : r4.2 < r4.1.gates.length := hlt4
      change (r4.1.emit (.and r2.2 r4.2)).1.WellFormed ∧ (r4.1.emit (.and r2.2 r4.2)).1.Extends b ∧
        (r4.1.emit (.and r2.2 r4.2)).2 < (r4.1.emit (.and r2.2 r4.2)).1.gates.length ∧
        (r4.1.emit (.and r2.2 r4.2)).1.gates.length ≤ b.gates.length + 12 * (a :: as).length + 1 ∧
        ∀ x : Word, (r4.1.emit (.and r2.2 r4.2)).1.evalWire x (r4.1.emit (.and r2.2 r4.2)).2 =
          decide (natOfBits ((bW :: bs).map (b.evalWire x)) =
            natOfBits ((a :: as).map (b.evalWire x)) + if b.evalWire x cin then 1 else 0)
      refine ⟨CBuilder.emit_wellFormed hwf4 (by simp [SuccGate.valid, hlt2_4, hlt4']),
        CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans hext4 hext30),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r4.1.gates ++ [_]).length ≤ b.gates.length + 12 * (a :: as).length + 1
        rw [List.length_append, List.length_singleton, List.length_cons]
        have hlen4' : r4.1.gates.length ≤ r3.1.gates.length + 12 * as.length + 1 := hlen4
        omega
      · rw [CBuilder.emit_and]
        have hext42 : r4.1.Extends r2.1 := CBuilder.extends_trans hext4 (CBuilder.emit_extends _ _)
        rw [CBuilder.extends_eval hext42 x hlt2, hev2 x, CBuilder.extends_eval hext1 x hbW, hev1 x,
          hev4 x]
        have hmapB : bs.map (r3.1.evalWire x) = bs.map (b.evalWire x) :=
          List.map_congr_left fun w hw =>
            CBuilder.extends_eval hext30 x (hbs w (List.mem_cons_of_mem _ hw))
        have hmapA : as.map (r3.1.evalWire x) = as.map (b.evalWire x) :=
          List.map_congr_left fun w hw =>
            CBuilder.extends_eval hext30 x (has w (List.mem_cons_of_mem _ hw))
        have hcout : r3.1.evalWire x r3.2 = (b.evalWire x a && b.evalWire x cin) := by
          rw [CBuilder.emit_and, CBuilder.extends_eval hext20 x ha, CBuilder.extends_eval hext20 x hcin]
        rw [hmapB, hmapA, hcout]
        simp only [List.map_cons, natOfBits]
        cases b.evalWire x bW <;> cases b.evalWire x a <;> cases b.evalWire x cin <;> simp <;> omega
  | [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen

/-- Emit a circuit wire checking `natOfBits bs = natOfBits as + 1` (with no overflow). -/
def emitIncEq (b : CBuilder) (as bs : List Nat) : CBuilder × Nat :=
  let (b1, one) := b.emit (.const true)
  emitIncEqAux b1 as bs one

/-- Exact specification of `emitIncEq`. -/
theorem emitIncEq_spec {as bs : List Nat} (hlen : as.length = bs.length)
    {b : CBuilder} (hb : b.WellFormed)
    (has : ∀ w ∈ as, w < b.gates.length) (hbs : ∀ w ∈ bs, w < b.gates.length) :
    (emitIncEq b as bs).1.WellFormed ∧ (emitIncEq b as bs).1.Extends b ∧
    (emitIncEq b as bs).2 < (emitIncEq b as bs).1.gates.length ∧
    (emitIncEq b as bs).1.gates.length ≤ b.gates.length + 12 * as.length + 2 ∧
    ∀ x : Word, (emitIncEq b as bs).1.evalWire x (emitIncEq b as bs).2 =
      decide (natOfBits (bs.map (b.evalWire x)) = natOfBits (as.map (b.evalWire x)) + 1) := by
  unfold emitIncEq
  let r1 := b.emit (.const true)
  have hwf1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb rfl
  have hext1 : r1.1.Extends b := CBuilder.emit_extends _ _
  obtain ⟨hwf2, hext2, hlt2, hlen2, hev2⟩ := emitIncEqAux_spec as bs hlen hwf1
    (fun w hw => Nat.lt_of_lt_of_le (has w hw) (CBuilder.extends_len_le hext1))
    (fun w hw => Nat.lt_of_lt_of_le (hbs w hw) (CBuilder.extends_len_le hext1))
    (CBuilder.emit_wire_lt _ _)
  refine ⟨hwf2, CBuilder.extends_trans hext2 hext1, hlt2, ?_, fun x => ?_⟩
  · have hlen1 : r1.1.gates.length = b.gates.length + 1 := by simp [r1, CBuilder.emit]
    have hlen2' : (emitIncEqAux r1.1 as bs r1.2).1.gates.length ≤ r1.1.gates.length + 12 * as.length + 1 := hlen2
    change (emitIncEqAux r1.1 as bs r1.2).1.gates.length ≤ b.gates.length + 12 * as.length + 2
    omega
  · rw [hev2 x, CBuilder.emit_const]
    rw [List.map_congr_left fun w hw => CBuilder.extends_eval hext1 x (hbs w hw),
      List.map_congr_left fun w hw => CBuilder.extends_eval hext1 x (has w hw)]
    rfl

/-- Emit a ripple-borrow comparator checking `natOfBits ws < natOfBits ks + (if bin then 1 else 0)`
when `ws.length = ks.length`. -/
def emitLtBitsAux (b : CBuilder) : List Nat → List Bool → Nat → CBuilder × Nat
  | [], [], bin => (b, bin)
  | w :: ws, k :: ks, bin =>
      let (b1, nw) := b.emit (.not w)
      let (b2, bout) := if k then b1.emit (.or nw bin) else b1.emit (.and nw bin)
      emitLtBitsAux b2 ws ks bout
  | _, _, _ => b.emit (.const false)

/-- Exact specification of `emitLtBitsAux`. -/
theorem emitLtBitsAux_spec : ∀ (ws : List Nat) (ks : List Bool), ws.length = ks.length →
    ∀ {b : CBuilder} {bin : Nat}, b.WellFormed →
      (∀ w ∈ ws, w < b.gates.length) → bin < b.gates.length →
      (emitLtBitsAux b ws ks bin).1.WellFormed ∧ (emitLtBitsAux b ws ks bin).1.Extends b ∧
      (emitLtBitsAux b ws ks bin).2 < (emitLtBitsAux b ws ks bin).1.gates.length ∧
      (emitLtBitsAux b ws ks bin).1.gates.length ≤ b.gates.length + 2 * ws.length ∧
      ∀ x : Word, (emitLtBitsAux b ws ks bin).1.evalWire x (emitLtBitsAux b ws ks bin).2 =
        decide (natOfBits (ws.map (b.evalWire x)) <
          natOfBits ks + if b.evalWire x bin then 1 else 0)
  | [], [], _, b, bin, hb, _, hbin => by
      refine ⟨hb, CBuilder.extends_refl b, hbin, by simp [emitLtBitsAux], fun x => ?_⟩
      simp only [emitLtBitsAux, List.map_nil, natOfBits]
      cases b.evalWire x bin <;> rfl
  | w :: ws, k :: ks, hlen, b, bin, hb, hws, hbin => by
      have hw := hws w (List.mem_cons_self ..)
      let r1 := b.emit (.not w)
      have hwf1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb (by simp [SuccGate.valid, hw])
      have hext1 : r1.1.Extends b := CBuilder.emit_extends _ _
      have hbin1 : bin < r1.1.gates.length := Nat.lt_of_lt_of_le hbin (CBuilder.extends_len_le hext1)
      let r2 : CBuilder × Nat :=
        if k then r1.1.emit (.or r1.2 bin) else r1.1.emit (.and r1.2 bin)
      have hr2 : r2.1.WellFormed ∧ r2.1.Extends b ∧ r2.2 < r2.1.gates.length ∧
          r2.1.gates.length = b.gates.length + 2 ∧
          ∀ x, r2.1.evalWire x r2.2 =
            if k then (!(b.evalWire x w) || b.evalWire x bin)
            else (!(b.evalWire x w) && b.evalWire x bin) := by
        cases k
        · refine ⟨CBuilder.emit_wellFormed hwf1
              (by simp [SuccGate.valid, CBuilder.emit_wire_lt, hbin1, r1]),
            CBuilder.extends_trans (CBuilder.emit_extends _ _) hext1,
            CBuilder.emit_wire_lt _ _, by simp [r2, r1, CBuilder.emit], fun x => ?_⟩
          simp only [r2, Bool.false_eq_true, ↓reduceIte, CBuilder.emit_and,
            r1, CBuilder.emit_not, CBuilder.emit_eval_old b _ x hbin]
        · refine ⟨CBuilder.emit_wellFormed hwf1
              (by simp [SuccGate.valid, CBuilder.emit_wire_lt, hbin1, r1]),
            CBuilder.extends_trans (CBuilder.emit_extends _ _) hext1,
            CBuilder.emit_wire_lt _ _, by simp [r2, r1, CBuilder.emit], fun x => ?_⟩
          simp only [r2, ↓reduceIte, CBuilder.emit_or,
            r1, CBuilder.emit_not, CBuilder.emit_eval_old b _ x hbin]
      rcases hr2 with ⟨hwf2, hext2, hlt2, hlen2, hev2⟩
      obtain ⟨hwf3, hext3, hlt3, hlen3, hev3⟩ := emitLtBitsAux_spec ws ks (by simpa using hlen) hwf2
        (fun u hu => Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (CBuilder.extends_len_le hext2))
        hlt2
      have hgoal_eq : emitLtBitsAux b (w :: ws) (k :: ks) bin = emitLtBitsAux r2.1 ws ks r2.2 := by
        cases k <;> rfl
      rw [hgoal_eq]
      refine ⟨hwf3, CBuilder.extends_trans hext3 hext2, hlt3, ?_, fun x => ?_⟩
      · rw [List.length_cons]; omega
      · rw [hev3 x, hev2 x]
        have hmap : ws.map (r2.1.evalWire x) = ws.map (b.evalWire x) :=
          List.map_congr_left fun u hu => CBuilder.extends_eval hext2 x (hws u (List.mem_cons_of_mem _ hu))
        rw [hmap]
        simp only [List.map_cons, natOfBits]
        cases k <;> cases b.evalWire x w <;> cases b.evalWire x bin <;> simp <;> omega
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen

/-- Emit a wire checking `natOfBits ws < c` (for constant `c : Nat` and `ws.length = m`). -/
def emitLtConst (b : CBuilder) (ws : List Nat) (c : Nat) : CBuilder × Nat :=
  if 2 ^ ws.length ≤ c then
    b.emit (.const true)
  else
    let (b1, z) := b.emit (.const false)
    emitLtBitsAux b1 ws (bitsOfNat ws.length c) z

/-- Exact specification of `emitLtConst`. -/
theorem emitLtConst_spec (ws : List Nat) (c : Nat) {b : CBuilder}
    (hb : b.WellFormed) (hws : ∀ w ∈ ws, w < b.gates.length) :
    (emitLtConst b ws c).1.WellFormed ∧ (emitLtConst b ws c).1.Extends b ∧
    (emitLtConst b ws c).2 < (emitLtConst b ws c).1.gates.length ∧
    (emitLtConst b ws c).1.gates.length ≤ b.gates.length + 2 * ws.length + 1 ∧
    ∀ x : Word, (emitLtConst b ws c).1.evalWire x (emitLtConst b ws c).2 =
      decide (natOfBits (ws.map (b.evalWire x)) < c) := by
  unfold emitLtConst
  by_cases hge : 2 ^ ws.length ≤ c
  · simp only [hge, ↓reduceIte]
    refine ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
      by simp [CBuilder.emit], fun x => ?_⟩
    rw [CBuilder.emit_const]
    have hlt : natOfBits (ws.map (b.evalWire x)) < c :=
      Nat.lt_of_lt_of_le (by simpa using natOfBits_lt_pow (ws.map (b.evalWire x))) hge
    simp [hlt]
  · simp only [hge, ↓reduceIte]
    have hltc : c < 2 ^ ws.length := by omega
    let r1 := b.emit (.const false)
    have hwf1 : r1.1.WellFormed := CBuilder.emit_wellFormed hb rfl
    have hext1 : r1.1.Extends b := CBuilder.emit_extends _ _
    obtain ⟨hwf2, hext2, hlt2, hlen2, hev2⟩ :=
      emitLtBitsAux_spec ws (bitsOfNat ws.length c) (by simp) hwf1
        (fun w hw => Nat.lt_of_lt_of_le (hws w hw) (CBuilder.extends_len_le hext1))
        (CBuilder.emit_wire_lt _ _)
    refine ⟨hwf2, CBuilder.extends_trans hext2 hext1, hlt2, ?_, fun x => ?_⟩
    · have hlen1 : r1.1.gates.length = b.gates.length + 1 := by simp [r1, CBuilder.emit]
      have hlen2' : (emitLtBitsAux r1.1 ws (bitsOfNat ws.length c) r1.2).1.gates.length ≤
          r1.1.gates.length + 2 * ws.length := hlen2
      change (emitLtBitsAux r1.1 ws (bitsOfNat ws.length c) r1.2).1.gates.length ≤
        b.gates.length + 2 * ws.length + 1
      omega
    · rw [hev2 x, CBuilder.emit_const, natOfBits_bitsOfNat_of_lt hltc]
      have hmap : ws.map (r1.1.evalWire x) = ws.map (b.evalWire x) :=
        List.map_congr_left fun w hw => CBuilder.extends_eval hext1 x (hws w hw)
      rw [hmap]
      simp

/-- Emit a wire matching `(ws0, ws1, ws2)` against ANY triple `(c0, c1, c2)` in a finite list
(with `ws0.length = ws1.length = ws2.length = K`). -/
def emitTagTriples (b : CBuilder) (ws0 ws1 ws2 : List Nat) (K : Nat) :
    List (Nat × Nat × Nat) → CBuilder × Nat
  | [] => b.emit (.const false)
  | (c0, c1, c2) :: rest =>
      let (b1, e0) := b.emitEqConst ws0 (bitsOfNat K c0)
      let (b2, e1) := b1.emitEqConst ws1 (bitsOfNat K c1)
      let (b3, e2) := b2.emitEqConst ws2 (bitsOfNat K c2)
      let (b4, a01) := b3.emit (.and e0 e1)
      let (b5, a012) := b4.emit (.and a01 e2)
      let (b6, r) := emitTagTriples b5 ws0 ws1 ws2 K rest
      b6.emit (.or a012 r)

/-- Exact specification of `emitTagTriples`. -/
theorem emitTagTriples_spec (ws0 ws1 ws2 : List Nat) (K : Nat)
    (h0 : ws0.length = K) (h1 : ws1.length = K) (h2 : ws2.length = K) :
    ∀ (ts : List (Nat × Nat × Nat)) {b : CBuilder}, b.WellFormed →
      (∀ w ∈ ws0, w < b.gates.length) → (∀ w ∈ ws1, w < b.gates.length) →
      (∀ w ∈ ws2, w < b.gates.length) →
      (∀ t ∈ ts, t.1 < 2 ^ K ∧ t.2.1 < 2 ^ K ∧ t.2.2 < 2 ^ K) →
      (emitTagTriples b ws0 ws1 ws2 K ts).1.WellFormed ∧
      (emitTagTriples b ws0 ws1 ws2 K ts).1.Extends b ∧
      (emitTagTriples b ws0 ws1 ws2 K ts).2 < (emitTagTriples b ws0 ws1 ws2 K ts).1.gates.length ∧
      (emitTagTriples b ws0 ws1 ws2 K ts).1.gates.length ≤
        b.gates.length + ts.length * (6 * K + 6) + 1 ∧
      ∀ x : Word, (emitTagTriples b ws0 ws1 ws2 K ts).1.evalWire x
        (emitTagTriples b ws0 ws1 ws2 K ts).2 =
        ts.any fun t =>
          (natOfBits (ws0.map (b.evalWire x)) == t.1) &&
          (natOfBits (ws1.map (b.evalWire x)) == t.2.1) &&
          (natOfBits (ws2.map (b.evalWire x)) == t.2.2)
  | [], b, hb, _, _, _, _ =>
      ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [emitTagTriples, CBuilder.emit], fun _ => by simp [emitTagTriples]⟩
  | (c0, c1, c2) :: rest, b, hb, hw0, hw1, hw2, hts => by
      have hbd := hts (c0, c1, c2) (List.mem_cons_self ..)
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ :=
        CBuilder.emitEqConst_spec ws0 (bitsOfNat K c0) (by simp [h0]) hb hw0
      let r1 := b.emitEqConst ws0 (bitsOfNat K c0)
      obtain ⟨wf2, ext2, lt2, len2, ev2⟩ :=
        CBuilder.emitEqConst_spec ws1 (bitsOfNat K c1) (by simp [h1]) wf1
          (fun w hw => Nat.lt_of_lt_of_le (hw1 w hw) (CBuilder.extends_len_le ext1))
      let r2 := r1.1.emitEqConst ws1 (bitsOfNat K c1)
      have ext20 : r2.1.Extends b := CBuilder.extends_trans ext2 ext1
      obtain ⟨wf3, ext3, lt3, len3, ev3⟩ :=
        CBuilder.emitEqConst_spec ws2 (bitsOfNat K c2) (by simp [h2]) wf2
          (fun w hw => Nat.lt_of_lt_of_le (hw2 w hw) (CBuilder.extends_len_le ext20))
      let r3 := r2.1.emitEqConst ws2 (bitsOfNat K c2)
      have ext31 : r3.1.Extends r1.1 := CBuilder.extends_trans ext3 ext2
      have ext30 : r3.1.Extends b := CBuilder.extends_trans ext3 ext20
      have lt1_3 : r1.2 < r3.1.gates.length := Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext31)
      have lt2_3 : r2.2 < r3.1.gates.length := Nat.lt_of_lt_of_le lt2 (CBuilder.extends_len_le ext3)
      let r4 := r3.1.emit (.and r1.2 r2.2)
      have wf4 : r4.1.WellFormed :=
        CBuilder.emit_wellFormed wf3 (by simp [SuccGate.valid, lt1_3, lt2_3])
      have lt3_4 : r3.2 < r4.1.gates.length :=
        Nat.lt_of_lt_of_le lt3 (CBuilder.extends_len_le (CBuilder.emit_extends _ _))
      let r5 := r4.1.emit (.and r4.2 r3.2)
      have wf5 : r5.1.WellFormed :=
        CBuilder.emit_wellFormed wf4 (by simp [SuccGate.valid, CBuilder.emit_wire_lt, lt3_4, r4])
      have ext50 : r5.1.Extends b :=
        CBuilder.extends_trans (CBuilder.emit_extends _ _)
          (CBuilder.extends_trans (CBuilder.emit_extends _ _) ext30)
      obtain ⟨wf6, ext6, lt6, len6, ev6⟩ :=
        emitTagTriples_spec ws0 ws1 ws2 K h0 h1 h2 rest wf5
          (fun w hw => Nat.lt_of_lt_of_le (hw0 w hw) (CBuilder.extends_len_le ext50))
          (fun w hw => Nat.lt_of_lt_of_le (hw1 w hw) (CBuilder.extends_len_le ext50))
          (fun w hw => Nat.lt_of_lt_of_le (hw2 w hw) (CBuilder.extends_len_le ext50))
          (fun t ht => hts t (List.mem_cons_of_mem _ ht))
      let r6 := emitTagTriples r5.1 ws0 ws1 ws2 K rest
      have lt5_6 : r5.2 < r6.1.gates.length :=
        Nat.lt_of_lt_of_le (CBuilder.emit_wire_lt _ _) (CBuilder.extends_len_le ext6)
      have lt6' : r6.2 < r6.1.gates.length := lt6
      change (r6.1.emit (.or r5.2 r6.2)).1.WellFormed ∧ (r6.1.emit (.or r5.2 r6.2)).1.Extends b ∧
        (r6.1.emit (.or r5.2 r6.2)).2 < (r6.1.emit (.or r5.2 r6.2)).1.gates.length ∧
        (r6.1.emit (.or r5.2 r6.2)).1.gates.length ≤
          b.gates.length + ((c0, c1, c2) :: rest).length * (6 * K + 6) + 1 ∧
        ∀ x : Word, (r6.1.emit (.or r5.2 r6.2)).1.evalWire x (r6.1.emit (.or r5.2 r6.2)).2 =
          ((c0, c1, c2) :: rest).any fun t =>
            (natOfBits (ws0.map (b.evalWire x)) == t.1) &&
            (natOfBits (ws1.map (b.evalWire x)) == t.2.1) &&
            (natOfBits (ws2.map (b.evalWire x)) == t.2.2)
      refine ⟨CBuilder.emit_wellFormed wf6 (by simp [SuccGate.valid, lt5_6, lt6']),
        CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans ext6 ext50),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · have hlen1' : r1.1.gates.length ≤ b.gates.length + 2 * K + 1 := by simpa [h0] using len1
        have hlen2' : r2.1.gates.length ≤ r1.1.gates.length + 2 * K + 1 := by simpa [h1] using len2
        have hlen3' : r3.1.gates.length ≤ r2.1.gates.length + 2 * K + 1 := by simpa [h2] using len3
        have hlen5 : r5.1.gates.length ≤ b.gates.length + 6 * K + 5 := by
          have : r5.1.gates.length = r3.1.gates.length + 2 := by simp [r5, r4, CBuilder.emit]
          omega
        change (r6.1.gates ++ [_]).length ≤
          b.gates.length + ((c0, c1, c2) :: rest).length * (6 * K + 6) + 1
        rw [List.length_append, List.length_singleton, List.length_cons, Nat.succ_mul]
        have hlen6' : r6.1.gates.length ≤ r5.1.gates.length + rest.length * (6 * K + 6) + 1 := len6
        omega
      · rw [CBuilder.emit_or, CBuilder.extends_eval ext6 x (CBuilder.emit_wire_lt _ _), ev6 x]
        have hev5 : r5.1.evalWire x r5.2 =
            ((natOfBits (ws0.map (b.evalWire x)) == c0) &&
             (natOfBits (ws1.map (b.evalWire x)) == c1) &&
             (natOfBits (ws2.map (b.evalWire x)) == c2)) := by
          rw [CBuilder.emit_and, CBuilder.emit_eval_old r3.1 _ x lt3,
            CBuilder.emit_and, CBuilder.extends_eval ext31 x lt1, ev1 x,
            CBuilder.extends_eval ext3 x lt2, ev2 x, ev3 x]
          rw [List.map_congr_left fun w hw => CBuilder.extends_eval ext1 x (hw1 w hw),
            List.map_congr_left fun w hw => CBuilder.extends_eval ext20 x (hw2 w hw)]
          have hdec (ws : List Nat) (hwsL : ws.length = K) (c : Nat) (hc : c < 2 ^ K) :
              decide (ws.map (b.evalWire x) = bitsOfNat K c) =
                (natOfBits (ws.map (b.evalWire x)) == c) := by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, beq_iff_eq]
            constructor
            · intro heq; rw [heq, natOfBits_bitsOfNat_of_lt hc]
            · intro heq
              have hlenM : (ws.map (b.evalWire x)).length = K := by simp [hwsL]
              rw [← heq, ← hlenM, bitsOfNat_natOfBits]
          rw [hdec ws0 h0 c0 hbd.1, hdec ws1 h1 c1 hbd.2.1, hdec ws2 h2 c2 hbd.2.2]
        rw [hev5]
        have hmap0 : ws0.map (r5.1.evalWire x) = ws0.map (b.evalWire x) :=
          List.map_congr_left fun w hw => CBuilder.extends_eval ext50 x (hw0 w hw)
        have hmap1 : ws1.map (r5.1.evalWire x) = ws1.map (b.evalWire x) :=
          List.map_congr_left fun w hw => CBuilder.extends_eval ext50 x (hw1 w hw)
        have hmap2 : ws2.map (r5.1.evalWire x) = ws2.map (b.evalWire x) :=
          List.map_congr_left fun w hw => CBuilder.extends_eval ext50 x (hw2 w hw)
        rw [hmap0, hmap1, hmap2]
        rfl

/-- Emit a bitwise multiplexer selecting wire list `ts` when `sel` is `true`, else `fs`
(`ts.length = fs.length`). -/
def emitMuxList (b : CBuilder) (sel : Nat) : List Nat → List Nat → CBuilder × List Nat
  | [], [] => (b, [])
  | t :: ts, f :: fs =>
      let (b1, w) := b.emitIte sel t f
      let (b2, ws) := emitMuxList b1 sel ts fs
      (b2, w :: ws)
  | _, _ => (b, [])

/-- Exact specification of `emitMuxList`. -/
theorem emitMuxList_spec (sel : Nat) : ∀ (ts fs : List Nat), ts.length = fs.length →
    ∀ {b : CBuilder}, b.WellFormed → sel < b.gates.length →
      (∀ w ∈ ts, w < b.gates.length) → (∀ w ∈ fs, w < b.gates.length) →
      (emitMuxList b sel ts fs).1.WellFormed ∧ (emitMuxList b sel ts fs).1.Extends b ∧
      (emitMuxList b sel ts fs).2.length = ts.length ∧
      (∀ w ∈ (emitMuxList b sel ts fs).2, w < (emitMuxList b sel ts fs).1.gates.length) ∧
      (emitMuxList b sel ts fs).1.gates.length = b.gates.length + 4 * ts.length ∧
      ∀ x : Word, (emitMuxList b sel ts fs).2.map ((emitMuxList b sel ts fs).1.evalWire x) =
        if b.evalWire x sel then ts.map (b.evalWire x) else fs.map (b.evalWire x)
  | [], [], _, b, hb, _, _, _ =>
      ⟨hb, CBuilder.extends_refl b, rfl, (fun _ h => by cases h),
        by simp [emitMuxList], fun x => by cases b.evalWire x sel <;> rfl⟩
  | t :: ts, f :: fs, hlen, b, hb, hsel, hts, hfs => by
      have ht := hts t (List.mem_cons_self ..)
      have hf := hfs f (List.mem_cons_self ..)
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ := CBuilder.emitIte_spec hb hsel ht hf
      let r1 := b.emitIte sel t f
      obtain ⟨wf2, ext2, l2, hws2, len2, ev2⟩ :=
        emitMuxList_spec sel ts fs (by simpa using hlen) wf1
          (Nat.lt_of_lt_of_le hsel (CBuilder.extends_len_le ext1))
          (fun w hw => Nat.lt_of_lt_of_le (hts w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le ext1))
          (fun w hw => Nat.lt_of_lt_of_le (hfs w (List.mem_cons_of_mem _ hw)) (CBuilder.extends_len_le ext1))
      let r2 := emitMuxList r1.1 sel ts fs
      have lt1_2 : r1.2 < r2.1.gates.length := Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext2)
      refine ⟨wf2, CBuilder.extends_trans ext2 ext1, by simp [emitMuxList, l2],
        fun w hw => ?_, by simp only [emitMuxList, List.length_cons]; omega, fun x => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact lt1_2
        · exact hws2 w hw'
      · simp only [emitMuxList, List.map_cons]
        rw [CBuilder.extends_eval ext2 x lt1, ev1 x, ev2 x, CBuilder.extends_eval ext1 x hsel]
        rw [List.map_congr_left fun w hw => CBuilder.extends_eval ext1 x (hts w (List.mem_cons_of_mem _ hw)),
          List.map_congr_left fun w hw => CBuilder.extends_eval ext1 x (hfs w (List.mem_cons_of_mem _ hw))]
        cases b.evalWire x sel <;> rfl
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen

/-- Emit a wire matching `xws` against `bitsOfNat m posVal` AND `gws` against `bitsOfNat K tagVal`
for any `(posVal, tagVal)` pair in a list. -/
def emitInitBodyMatches (b : CBuilder) (xws gws : List Nat) (m K : Nat) :
    List (Nat × Nat) → CBuilder × Nat
  | [] => b.emit (.const false)
  | (posVal, tagVal) :: rest =>
      let (b1, ePos) := b.emitEqConst xws (bitsOfNat m posVal)
      let (b2, eTag) := b1.emitEqConst gws (bitsOfNat K tagVal)
      let (b3, both) := b2.emit (.and ePos eTag)
      let (b4, r) := emitInitBodyMatches b3 xws gws m K rest
      b4.emit (.or both r)

/-- Exact specification of `emitInitBodyMatches`. -/
theorem emitInitBodyMatches_spec (xws gws : List Nat) (m K : Nat)
    (hx : xws.length = m) (hg : gws.length = K) :
    ∀ (ps : List (Nat × Nat)) {b : CBuilder}, b.WellFormed →
      (∀ w ∈ xws, w < b.gates.length) → (∀ w ∈ gws, w < b.gates.length) →
      (∀ p ∈ ps, p.1 < 2 ^ m ∧ p.2 < 2 ^ K) →
      (emitInitBodyMatches b xws gws m K ps).1.WellFormed ∧
      (emitInitBodyMatches b xws gws m K ps).1.Extends b ∧
      (emitInitBodyMatches b xws gws m K ps).2 <
        (emitInitBodyMatches b xws gws m K ps).1.gates.length ∧
      (emitInitBodyMatches b xws gws m K ps).1.gates.length ≤
        b.gates.length + ps.length * (2 * m + 2 * K + 4) + 1 ∧
      ∀ x : Word, (emitInitBodyMatches b xws gws m K ps).1.evalWire x
        (emitInitBodyMatches b xws gws m K ps).2 =
        ps.any fun p =>
          (natOfBits (xws.map (b.evalWire x)) == p.1) &&
          (natOfBits (gws.map (b.evalWire x)) == p.2)
  | [], b, hb, _, _, _ =>
      ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [emitInitBodyMatches, CBuilder.emit],
        fun _ => by simp [emitInitBodyMatches]⟩
  | (posVal, tagVal) :: rest, b, hb, hxw, hgw, hps => by
      have hp := hps (posVal, tagVal) (List.mem_cons_self ..)
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ :=
        CBuilder.emitEqConst_spec xws (bitsOfNat m posVal) (by simp [hx]) hb hxw
      let r1 := b.emitEqConst xws (bitsOfNat m posVal)
      obtain ⟨wf2, ext2, lt2, len2, ev2⟩ :=
        CBuilder.emitEqConst_spec gws (bitsOfNat K tagVal) (by simp [hg]) wf1
          (fun w hw => Nat.lt_of_lt_of_le (hgw w hw) (CBuilder.extends_len_le ext1))
      let r2 := r1.1.emitEqConst gws (bitsOfNat K tagVal)
      have ext20 : r2.1.Extends b := CBuilder.extends_trans ext2 ext1
      have lt1_2 : r1.2 < r2.1.gates.length := Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext2)
      have lt2' : r2.2 < r2.1.gates.length := lt2
      let r3 := r2.1.emit (.and r1.2 r2.2)
      have wf3 : r3.1.WellFormed :=
        CBuilder.emit_wellFormed wf2 (by simp [SuccGate.valid, lt1_2, lt2'])
      have ext30 : r3.1.Extends b := CBuilder.extends_trans (CBuilder.emit_extends _ _) ext20
      obtain ⟨wf4, ext4, lt4, len4, ev4⟩ :=
        emitInitBodyMatches_spec xws gws m K hx hg rest wf3
          (fun w hw => Nat.lt_of_lt_of_le (hxw w hw) (CBuilder.extends_len_le ext30))
          (fun w hw => Nat.lt_of_lt_of_le (hgw w hw) (CBuilder.extends_len_le ext30))
          (fun p hp' => hps p (List.mem_cons_of_mem _ hp'))
      let r4 := emitInitBodyMatches r3.1 xws gws m K rest
      have lt3_4 : r3.2 < r4.1.gates.length :=
        Nat.lt_of_lt_of_le (CBuilder.emit_wire_lt _ _) (CBuilder.extends_len_le ext4)
      have lt4' : r4.2 < r4.1.gates.length := lt4
      change (r4.1.emit (.or r3.2 r4.2)).1.WellFormed ∧ (r4.1.emit (.or r3.2 r4.2)).1.Extends b ∧
        (r4.1.emit (.or r3.2 r4.2)).2 < (r4.1.emit (.or r3.2 r4.2)).1.gates.length ∧
        (r4.1.emit (.or r3.2 r4.2)).1.gates.length ≤
          b.gates.length + ((posVal, tagVal) :: rest).length * (2 * m + 2 * K + 4) + 1 ∧
        ∀ x : Word, (r4.1.emit (.or r3.2 r4.2)).1.evalWire x (r4.1.emit (.or r3.2 r4.2)).2 =
          ((posVal, tagVal) :: rest).any fun p =>
            (natOfBits (xws.map (b.evalWire x)) == p.1) &&
            (natOfBits (gws.map (b.evalWire x)) == p.2)
      refine ⟨CBuilder.emit_wellFormed wf4 (by simp [SuccGate.valid, lt3_4, lt4']),
        CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans ext4 ext30),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · have hlen1' : r1.1.gates.length ≤ b.gates.length + 2 * m + 1 := by simpa [hx] using len1
        have hlen2' : r2.1.gates.length ≤ r1.1.gates.length + 2 * K + 1 := by simpa [hg] using len2
        have hlen3 : r3.1.gates.length ≤ b.gates.length + 2 * m + 2 * K + 3 := by
          have : r3.1.gates.length = r2.1.gates.length + 1 := by simp [r3, CBuilder.emit]
          omega
        change (r4.1.gates ++ [_]).length ≤
          b.gates.length + ((posVal, tagVal) :: rest).length * (2 * m + 2 * K + 4) + 1
        rw [List.length_append, List.length_singleton, List.length_cons, Nat.succ_mul]
        have hlen4' : r4.1.gates.length ≤
            r3.1.gates.length + rest.length * (2 * m + 2 * K + 4) + 1 := len4
        omega
      · rw [CBuilder.emit_or, CBuilder.extends_eval ext4 x (CBuilder.emit_wire_lt _ _), ev4 x]
        have hev3 : r3.1.evalWire x r3.2 =
            ((natOfBits (xws.map (b.evalWire x)) == posVal) &&
             (natOfBits (gws.map (b.evalWire x)) == tagVal)) := by
          rw [CBuilder.emit_and, CBuilder.extends_eval ext2 x lt1, ev1 x, ev2 x]
          rw [List.map_congr_left fun w hw => CBuilder.extends_eval ext1 x (hgw w hw)]
          have hdec (ws : List Nat) (W : Nat) (hL : ws.length = W) (c : Nat) (hc : c < 2 ^ W) :
              decide (ws.map (b.evalWire x) = bitsOfNat W c) =
                (natOfBits (ws.map (b.evalWire x)) == c) := by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
            constructor
            · intro h; rw [h, natOfBits_bitsOfNat_of_lt hc]
            · intro h; have hlenM : (ws.map (b.evalWire x)).length = W := by simp [hL]
              rw [← h, ← hlenM, bitsOfNat_natOfBits]
          rw [hdec xws m hx posVal hp.1, hdec gws K hg tagVal hp.2]
        rw [hev3]
        rw [List.map_congr_left fun w hw => CBuilder.extends_eval ext30 x (hxw w hw),
          List.map_congr_left fun w hw => CBuilder.extends_eval ext30 x (hgw w hw)]
        rfl


/-! ## Section 3: Exact 1-Bit Uniform Projections `3SAT → 3Colorability` and `3SAT → IndependentSet` -/

/-! ### 3.1 Stockmeyer Dual-`OR2` Gadget: `sat3Lang ≤_proj col3Lang` -/

/-- Exact 3-colorability truth table of the Stockmeyer 5-vertex dual-`OR2` clause gadget. -/
theorem stockmeyer_dual_or2_gadget (cT cF cB : Fin 3)
    (hTF : cT ≠ cF) (hTB : cT ≠ cB) (hFB : cF ≠ cB)
    (b0 b1 b2 active : Bool) :
    (∃ p1 q1 r1 p2 q2 : Fin 3,
      p1 ≠ (if b0 then cT else cF) ∧ q1 ≠ (if b1 then cT else cF) ∧
      q2 ≠ (if b2 then cT else cF) ∧
      p1 ≠ q1 ∧ p1 ≠ r1 ∧ q1 ≠ r1 ∧ r1 ≠ cB ∧ r1 ≠ p2 ∧ p2 ≠ q2 ∧ p2 ≠ cT ∧
      (active = true → q2 ≠ cT)) ↔
    (active = true → (b0 || b1 || b2) = true) := by
  have h012 (x : Fin 3) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
    rcases x with ⟨v, hv⟩; rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> simp
  constructor
  · rintro ⟨p1, q1, r1, p2, q2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hact
    have hq2T : q2 ≠ cT := h11 hact
    cases b0 <;> cases b1 <;> cases b2
    · -- Only nontrivial case: `(false, false, false)` -> contradiction!
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
      have hpair (x : Fin 3) (hx : x ≠ cF) : x = cT ∨ x = cB := by
        rcases h012 cT with rfl | rfl | rfl <;> rcases h012 cF with rfl | rfl | rfl <;>
          rcases h012 cB with rfl | rfl | rfl <;> rcases h012 x with rfl | rfl | rfl <;>
          simp_all
      have hpairT (x : Fin 3) (hx : x ≠ cT) : x = cF ∨ x = cB := by
        rcases h012 cT with rfl | rfl | rfl <;> rcases h012 cF with rfl | rfl | rfl <;>
          rcases h012 cB with rfl | rfl | rfl <;> rcases h012 x with rfl | rfl | rfl <;>
          simp_all
      have hpairB (x : Fin 3) (hx : x ≠ cB) : x = cT ∨ x = cF := by
        rcases h012 cT with rfl | rfl | rfl <;> rcases h012 cF with rfl | rfl | rfl <;>
          rcases h012 cB with rfl | rfl | rfl <;> rcases h012 x with rfl | rfl | rfl <;>
          simp_all
      -- `p1, q1 ∈ {cT, cB}` and `p1 ≠ q1`, so `{p1, q1} = {cT, cB}`, forcing `r1 = cF`.
      -- Then `p2 ≠ r1 = cF` and `p2 ≠ cT`, forcing `p2 = cB`.
      -- Finally `q2 ≠ cF`, `q2 ≠ cT`, `q2 ≠ p2 = cB`, impossible in `Fin 3`!
      rcases hpair p1 h1 with hp1 | hp1 <;> rcases hpair q1 h2 with hq1 | hq1 <;>
        rcases hpairB r1 h7 with hr1 | hr1 <;> rcases hpairT p2 h10 with hp2 | hp2 <;>
        rcases hpair q2 h3 with hq2 | hq2 <;> simp_all
    all_goals rfl
  · intro hsat
    cases b0 <;> cases b1 <;> cases b2
    · exact ⟨cT, cB, cF, cB, cT, hTF, hFB.symm, hTF, hTB, hTF, hFB.symm, hFB, hFB, hTB.symm, hTB.symm,
        fun h => absurd (hsat h) (by decide)⟩
    · exact ⟨cT, cB, cF, cB, cF, hTF, hFB.symm, hTF.symm, hTB, hTF, hFB.symm, hFB, hFB, hFB.symm, hTB.symm,
        fun _ => hTF.symm⟩
    · exact ⟨cB, cF, cT, cF, cB, hFB.symm, hTF.symm, hFB.symm, hFB.symm, hTB.symm, hTF.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩
    · exact ⟨cB, cF, cT, cF, cB, hFB.symm, hTF.symm, hTB.symm, hFB.symm, hTB.symm, hTF.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩
    · exact ⟨cF, cB, cT, cF, cB, hTF.symm, hFB.symm, hFB.symm, hFB, hTF.symm, hTB.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩
    · exact ⟨cF, cB, cT, cF, cB, hTF.symm, hFB.symm, hTB.symm, hFB, hTF.symm, hTB.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩
    · exact ⟨cB, cF, cT, cF, cB, hTB.symm, hTF.symm, hFB.symm, hFB.symm, hTB.symm, hTF.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩
    · exact ⟨cB, cF, cT, cF, cB, hTB.symm, hTF.symm, hTB.symm, hFB.symm, hTB.symm, hTF.symm, hTB, hTF, hFB, hTF.symm,
        fun _ => hTB.symm⟩

/-- Vertex bit-width for the 3-colorability projection on `3 * w`-bit 3-CNF tables:
vertices are `3 * w + 4`-bit indices `(tag, payload)` where `tag = u % 8`:
- `tag = 0`: global palette `0 = T` (`payload = 0`), `1 = F` (`payload = 1`), `2 = B` (`payload = 2`);
- `tag = 1`: variable literals `payload = l < 2^w` (even `l` = positive, odd `l` = negative);
- `tag = 2..6`: clause gadget vertices `(p₁, q₁, r₁, p₂, q₂)` for clause triple `payload = c < 2^{3w}`. -/
def col3VertBits (w : Nat) : Nat := 3 * w + 4

/-- Vertex code `(tag, payload) ↦ tag + 8 * payload` for `tag < 8`. -/
def col3Vert (tag payload : Nat) : Nat := tag + 8 * payload

/-- Modulo-8 extraction of `col3Vert`. -/
@[simp] theorem col3Vert_mod (tag payload : Nat) (ht : tag < 8) :
    col3Vert tag payload % 8 = tag := by
  unfold col3Vert; omega

/-- Quotient-by-8 extraction of `col3Vert`. -/
@[simp] theorem col3Vert_div (tag payload : Nat) (ht : tag < 8) :
    col3Vert tag payload / 8 = payload := by
  unfold col3Vert; omega

/-- Auxiliary constant-time predicate checking whether an edge `(u, v)` in the Stockmeyer
3-colorability graph is a fixed (`const 1`) edge or the unique variable edge controlled by `T[c]`,
where `u = tu + 8 * pu` and `v = tv + 8 * pv` (`u, v < 2 ^ (3 * w + 4)`). -/
def col3EdgeKind (w u v : Nat) : Nat :=
  let tu := u % 8; let pu := u / 8
  let tv := v % 8; let pv := v / 8
  let m := 2 ^ w
  let isFixedPair (t1 p1 t2 p2 : Nat) : Bool :=
    -- Palette triangle {T=(0,0), F=(0,1), B=(0,2)}
    (t1 == 0 && t2 == 0 && p1 < 3 && p2 < 3 && p1 != p2) ||
    -- Variable literal edges to B=(0,2)
    (t1 == 1 && p1 < m && t2 == 0 && p2 == 2) ||
    -- Complementary variable edges (1, 2v) -- (1, 2v+1)
    (t1 == 1 && t2 == 1 && p1 < m && p2 < m && p1 / 2 == p2 / 2 && p1 % 2 != p2 % 2) ||
    -- Clause gadget internal fixed edges for same clause p1 = p2 < 2^{3w}
    (p1 == p2 && p1 < 2 ^ (3 * w) &&
      ((t1 == 2 && (t2 == 3 || t2 == 4)) ||
       (t1 == 3 && t2 == 4) ||
       (t1 == 4 && t2 == 5) ||
       (t1 == 5 && t2 == 6))) ||
    -- Clause gadget fixed palette edges: (r1=(4,c), B=(0,2)) and (p2=(5,c), T=(0,0))
    (p1 < 2 ^ (3 * w) &&
      ((t1 == 4 && t2 == 0 && p2 == 2) || (t1 == 5 && t2 == 0 && p2 == 0))) ||
    -- Clause gadget literal attachment edges: (p1, l0), (q1, l1), (q2, l2)
    (p1 < 2 ^ (3 * w) && t2 == 1 && p2 < m &&
      let (l0, l1, l2) := decodeClauseTriple w p1
      (t1 == 2 && p2 == l0) || (t1 == 3 && p2 == l1) || (t1 == 6 && p2 == l2))
  let isVarPair (t1 p1 t2 p2 : Nat) : Bool :=
    p1 < 2 ^ (3 * w) && t1 == 6 && t2 == 0 && p2 == 0
  if isFixedPair tu pu tv pv || isFixedPair tv pv tu pu then 1
  else if isVarPair tu pu tv pv || isVarPair tv pv tu pu then 2
  else 0

/-- Exact 1-bit address extracted by the 3-colorability projection at adjacency entry `(u, v)`. -/
def col3AddrFn (w u v : Nat) : Nat :=
  let tu := u % 8; let pu := u / 8
  let tv := v % 8; let pv := v / 8
  if tu == 6 && tv == 0 && pv == 0 then pu % 2 ^ (3 * w)
  else if tv == 6 && tu == 0 && pu == 0 then pv % 2 ^ (3 * w)
  else 0

/-- Semantic correctness of the Stockmeyer 3-colorability projection on every `2 ^ (3 * w)`-bit
3-CNF truth table `T` (`w ≥ 1`). -/
theorem col3_projection_correct {w : Nat} (hw : 1 ≤ w) {T : Word} (hT : T.length = 2 ^ (3 * w)) :
    let k := col3VertBits w
    let A : Word := (List.range (2 ^ (2 * k))).map fun idx =>
      let u := idx % 2 ^ k; let v := idx / 2 ^ k
      match col3EdgeKind w u v with
      | 1 => true
      | 2 => T.getD (col3AddrFn w u v) false
      | _ => false
    sat3Lang T = col3Lang A := by
  intro k A
  have hk1 : 1 ≤ k := by dsimp only [k, col3VertBits]; omega
  have hAlen : A.length = 2 ^ (2 * k) := by simp [A]
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]
  have hAget (u v : Nat) (hu : u < 2 ^ k) (hv : v < 2 ^ k) :
      A.getD (u + 2 ^ k * v) false =
        match col3EdgeKind w u v with
        | 1 => true
        | 2 => T.getD (col3AddrFn w u v) false
        | _ => false := by
    have hidx : u + 2 ^ k * v < 2 ^ (2 * k) := by rw [hpow2k]; nlinarith
    have hm : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : (u + 2 ^ k * v) % 2 ^ k = u := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have hdiv : (u + 2 ^ k * v) / 2 ^ k = v := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hu, Nat.zero_add]
    simp [A, List.getD_eq_getElem?_getD, hidx, hmod, hdiv]
  have hvert_lt (tag p : Nat) (ht : tag < 8) (hp : p < 2 ^ (3 * w)) :
      col3Vert tag p < 2 ^ k := by
    unfold col3Vert; dsimp only [k, col3VertBits]
    have h2 : 2 ^ (3 * w + 4) = 16 * 2 ^ (3 * w) := by
      rw [Nat.pow_add, show 2 ^ 4 = 16 by decide, Nat.mul_comm]
    omega
  have hpow_w_le : 2 ^ w ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_w_ge2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have h3_lt : 3 < 2 ^ (3 * w) := by
    have : 2 ^ 3 ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  apply Bool.eq_iff_iff.mpr
  rw [sat3Lang_iff hw hT, col3Lang_iff hk1 hAlen]
  constructor
  · rintro ⟨α, hα⟩
    -- Define 3-coloring with T = 0, F = 1, B = 2.
    let cT : Fin 3 := ⟨0, by decide⟩
    let cF : Fin 3 := ⟨1, by decide⟩
    let cB : Fin 3 := ⟨2, by decide⟩
    have hTF : cT ≠ cF := by decide
    have hTB : cT ≠ cB := by decide
    have hFB : cF ≠ cB := by decide
    let gCol (c : Nat) : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
      if hc : c < 2 ^ (3 * w) then
        let (l0, l1, l2) := decodeClauseTriple w c
        let b0 := evalLitIdx α l0; let b1 := evalLitIdx α l1; let b2 := evalLitIdx α l2
        match b0, b1, b2 with
        | false, false, false => (cT, cB, cF, cB, cT)
        | false, false, true  => (cT, cB, cF, cB, cF)
        | false, true,  false => (cB, cF, cT, cF, cB)
        | false, true,  true  => (cB, cF, cT, cF, cB)
        | true,  false, false => (cF, cB, cT, cF, cB)
        | true,  false, true  => (cF, cB, cT, cF, cB)
        | true,  true,  false => (cB, cF, cT, cF, cB)
        | true,  true,  true  => (cB, cF, cT, cF, cB)
      else (cT, cT, cT, cT, cT)
    let col (u : Nat) : Fin 3 :=
      let t := u % 8; let p := u / 8
      if t == 0 then
        if p == 0 then cT else if p == 1 then cF else cB
      else if t == 1 then
        if evalLitIdx α p then cT else cF
      else if t == 2 then (gCol p).1
      else if t == 3 then (gCol p).2.1
      else if t == 4 then (gCol p).2.2.1
      else if t == 5 then (gCol p).2.2.2.1
      else if t == 6 then (gCol p).2.2.2.2
      else cT
    have hgCol_ok (c : Nat) (hc : c < 2 ^ (3 * w)) :
        let (l0, l1, l2) := decodeClauseTriple w c
        let b0 := evalLitIdx α l0; let b1 := evalLitIdx α l1; let b2 := evalLitIdx α l2
        let (p1, q1, r1, p2, q2) := gCol c
        p1 ≠ (if b0 then cT else cF) ∧ q1 ≠ (if b1 then cT else cF) ∧
        q2 ≠ (if b2 then cT else cF) ∧
        p1 ≠ q1 ∧ p1 ≠ r1 ∧ q1 ≠ r1 ∧ r1 ≠ cB ∧ r1 ≠ p2 ∧ p2 ≠ q2 ∧ p2 ≠ cT ∧
        (T.getD c false = true → q2 ≠ cT) := by
      have hsat : T.getD c false = true →
          (evalLitIdx α (decodeClauseTriple w c).1 ||
           evalLitIdx α (decodeClauseTriple w c).2.1 ||
           evalLitIdx α (decodeClauseTriple w c).2.2) = true := by
        intro hact
        obtain ⟨h0, h1, h2, henc⟩ := encodeClauseTriple_decode hc
        exact hα _ _ _ h0 h1 h2 (by dsimp only [decodeClauseTriple]; rw [henc]; exact hact)
      dsimp only [gCol]
      simp only [hc, ↓reduceDIte]
      cases h0 : evalLitIdx α (decodeClauseTriple w c).1 <;>
        cases h1 : evalLitIdx α (decodeClauseTriple w c).2.1 <;>
        cases h2 : evalLitIdx α (decodeClauseTriple w c).2.2
      · simp only [h0, h1, h2, Bool.false_or, Bool.false_eq_true, false_implies, cT, cF, cB] at hsat ⊢
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, fun h => absurd (hsat h) (by decide)⟩
      all_goals
        simp only [h0, h1, h2, Bool.false_or, Bool.true_or, Bool.false_eq_true, cT, cF, cB]
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, fun _ => by decide⟩
    refine ⟨col, fun u v hu hv hEdge => ?_⟩
    rw [hAget u v hu hv] at hEdge
    set tu := u % 8; set pu := u / 8
    set tv := v % 8; set pv := v / 8
    have hPair (t1 p1 t2 p2 : Nat)
        (hfix :
          ((t1 == 0 && t2 == 0 && p1 < 3 && p2 < 3 && p1 != p2) ||
           (t1 == 1 && p1 < 2 ^ w && t2 == 0 && p2 == 2) ||
           (t1 == 1 && t2 == 1 && p1 < 2 ^ w && p2 < 2 ^ w && p1 / 2 == p2 / 2 && p1 % 2 != p2 % 2) ||
           (p1 == p2 && p1 < 2 ^ (3 * w) &&
             ((t1 == 2 && (t2 == 3 || t2 == 4)) ||
              (t1 == 3 && t2 == 4) ||
              (t1 == 4 && t2 == 5) ||
              (t1 == 5 && t2 == 6))) ||
           (p1 < 2 ^ (3 * w) &&
             ((t1 == 4 && t2 == 0 && p2 == 2) || (t1 == 5 && t2 == 0 && p2 == 0))) ||
           (p1 < 2 ^ (3 * w) && t2 == 1 && p2 < 2 ^ w &&
             let (l0, l1, l2) := decodeClauseTriple w p1
             (t1 == 2 && p2 == l0) || (t1 == 3 && p2 == l1) || (t1 == 6 && p2 == l2))) = true)
        (ht1 : t1 < 8) (ht2 : t2 < 8) :
        col (col3Vert t1 p1) ≠ col (col3Vert t2 p2) := by
      have hcol_v (t p : Nat) (ht : t < 8) :
          col (col3Vert t p) =
            if t == 0 then (if p == 0 then cT else if p == 1 then cF else cB)
            else if t == 1 then (if evalLitIdx α p then cT else cF)
            else if t == 2 then (gCol p).1
            else if t == 3 then (gCol p).2.1
            else if t == 4 then (gCol p).2.2.1
            else if t == 5 then (gCol p).2.2.2.1
            else if t == 6 then (gCol p).2.2.2.2
            else cT := by
        dsimp only [col]; rw [col3Vert_mod t p ht, col3Vert_div t p ht]
      rw [hcol_v t1 p1 ht1, hcol_v t2 p2 ht2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hfix
      rcases hfix with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · rcases h1 with ⟨⟨⟨⟨rfl, rfl⟩, hp1⟩, hp2⟩, hne⟩
        rcases (show p1 = 0 ∨ p1 = 1 ∨ p1 = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show p2 = 0 ∨ p2 = 1 ∨ p2 = 2 by omega) with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | (simp only [beq_self_eq_true, ↓reduceIte, cT, cF, cB]; decide)
      · rcases h2 with ⟨⟨⟨rfl, _⟩, rfl⟩, rfl⟩
        cases evalLitIdx α p1 <;> (simp only [show (1 == 0) = false by decide,
          show (1 == 1) = true by decide, show (0 == 0) = true by decide,
          show (2 == 0) = false by decide, show (2 == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte, cT, cF, cB]; decide)
      · rcases h3 with ⟨⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, hdiv⟩, hmod⟩
        simp only [evalLitIdx, hdiv]
        have hpar : (p1 % 2 = 0 ∧ p2 % 2 = 1) ∨ (p1 % 2 = 1 ∧ p2 % 2 = 0) := by omega
        rcases hpar with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> simp only [hm1, hm2] <;>
          cases α (p2 / 2) <;> (simp only [show (1 == 0) = false by decide,
            show (1 == 1) = true by decide, show (0 == 1) = false by decide,
            Bool.false_eq_true, ↓reduceIte, cT, cF, cB]; decide)
      · rcases h4 with ⟨⟨rfl, hp1⟩, hcases⟩
        have hok := hgCol_ok p1 hp1
        rcases hcases with (((⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · exact hok.2.2.2.1
        · exact hok.2.2.2.2.1
        · exact hok.2.2.2.2.2.1
        · exact hok.2.2.2.2.2.2.2.1
        · exact hok.2.2.2.2.2.2.2.2.1
      · rcases h5 with ⟨hp1, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · exact (hgCol_ok p1 hp1).2.2.2.2.2.2.1
        · exact (hgCol_ok p1 hp1).2.2.2.2.2.2.2.2.2.1
      · rcases h6 with ⟨⟨⟨hp1, rfl⟩, _⟩, hlit⟩
        have hok := hgCol_ok p1 hp1
        rcases hlit with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact hok.1
        · exact hok.2.1
        · exact hok.2.2.1
    have hu_eq : u = col3Vert tu pu := by unfold col3Vert; dsimp only [tu, pu]; omega
    have hv_eq : v = col3Vert tv pv := by unfold col3Vert; dsimp only [tv, pv]; omega
    have htu : tu < 8 := Nat.mod_lt u (by decide)
    have htv : tv < 8 := Nat.mod_lt v (by decide)
    cases hkd : col3EdgeKind w u v with
    | zero => rw [hkd] at hEdge; cases hEdge
    | succ n =>
        cases n with
        | zero =>
            unfold col3EdgeKind at hkd; dsimp only at hkd
            split at hkd
            · rename_i hfix
              simp only [Bool.or_eq_true] at hfix
              rw [hu_eq, hv_eq]
              rcases hfix with h | h
              · exact hPair tu pu tv pv (by simpa [tu, pu, tv, pv] using h) htu htv
              · exact (hPair tv pv tu pu (by simpa [tu, pu, tv, pv] using h) htv htu).symm
            · split at hkd <;> omega
        | succ m =>
            cases m with
            | zero =>
                rw [hkd] at hEdge
                unfold col3EdgeKind at hkd; dsimp only at hkd
                split at hkd
                · omega
                · split at hkd
                  · rename_i hvar
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                      decide_eq_true_eq] at hvar
                    rcases hvar with ⟨⟨⟨hp, htu6⟩, htv0⟩, hpv0⟩ | ⟨⟨⟨hp, htv6⟩, htu0⟩, hpu0⟩
                    · have haddr : col3AddrFn w u v = pu := by
                        unfold col3AddrFn; simp [tu, pu, tv, pv, htu6, htv0, hpv0, Nat.mod_eq_of_lt hp]
                      rw [haddr] at hEdge
                      have hok := (hgCol_ok pu hp).2.2.2.2.2.2.2.2.2.2 hEdge
                      have hcu : col u = (gCol pu).2.2.2.2 := by dsimp only [col]; simp [htu6]; rfl
                      have hcv : col v = cT := by dsimp only [col]; simp [htv0, hpv0]
                      rw [hcu, hcv]; exact hok
                    · have haddr : col3AddrFn w u v = pv := by
                        unfold col3AddrFn; simp [tu, pu, tv, pv, htv6, htu0, hpu0, Nat.mod_eq_of_lt hp]
                      rw [haddr] at hEdge
                      have hok := (hgCol_ok pv hp).2.2.2.2.2.2.2.2.2.2 hEdge
                      have hcu : col u = cT := by dsimp only [col]; simp [htu0, hpu0]
                      have hcv : col v = (gCol pv).2.2.2.2 := by dsimp only [col]; simp [htv6]; rfl
                      rw [hcu, hcv]; exact hok.symm
                  · omega
            | succ _ => rw [hkd] at hEdge; cases hEdge
  · rintro ⟨col, hcol⟩
    have hTlt : col3Vert 0 0 < 2 ^ k := hvert_lt 0 0 (by decide) (by omega)
    have hFlt : col3Vert 0 1 < 2 ^ k := hvert_lt 0 1 (by decide) (by omega)
    have hBlt : col3Vert 0 2 < 2 ^ k := hvert_lt 0 2 (by decide) (by omega)
    set cT := col (col3Vert 0 0)
    set cF := col (col3Vert 0 1)
    set cB := col (col3Vert 0 2)
    have hEdgeFixed (u v : Nat) (hu : u < 2 ^ k) (hv : v < 2 ^ k)
        (hkind : col3EdgeKind w u v = 1) : col u ≠ col v :=
      hcol u v hu hv (by rw [hAget u v hu hv, hkind]; rfl)
    have hTF : cT ≠ cF := hEdgeFixed _ _ hTlt hFlt (by
      unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div])
    have hTB : cT ≠ cB := hEdgeFixed _ _ hTlt hBlt (by
      unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div])
    have hFB : cF ≠ cB := hEdgeFixed _ _ hFlt hBlt (by
      unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div])
    refine ⟨fun v => decide (col (col3Vert 1 (2 * v)) = cT), fun l0 l1 l2 h0 h1 h2 hact => ?_⟩
    have hlit_col (l : Nat) (hl : l < 2 ^ w) :
        col (col3Vert 1 l) =
          if evalLitIdx (fun v => decide (col (col3Vert 1 (2 * v)) = cT)) l then cT else cF := by
      have hpos_lt : 2 * (l / 2) < 2 ^ w := by omega
      have hneg_lt : 2 * (l / 2) + 1 < 2 ^ w := by
        have heven : 2 ^ w % 2 = 0 := by
          rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]; omega
        omega
      have hv_pos : col3Vert 1 (2 * (l / 2)) < 2 ^ k :=
        hvert_lt 1 _ (by decide) (Nat.lt_of_lt_of_le hpos_lt hpow_w_le)
      have hv_neg : col3Vert 1 (2 * (l / 2) + 1) < 2 ^ k :=
        hvert_lt 1 _ (by decide) (Nat.lt_of_lt_of_le hneg_lt hpow_w_le)
      have hpB : col (col3Vert 1 (2 * (l / 2))) ≠ cB :=
        hEdgeFixed _ _ hv_pos hBlt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hpos_lt])
      have hnB : col (col3Vert 1 (2 * (l / 2) + 1)) ≠ cB :=
        hEdgeFixed _ _ hv_neg hBlt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hneg_lt])
      have hpn : col (col3Vert 1 (2 * (l / 2))) ≠ col (col3Vert 1 (2 * (l / 2) + 1)) :=
        hEdgeFixed _ _ hv_pos hv_neg (by
          unfold col3EdgeKind
          simp [col3Vert_mod, col3Vert_div, hpos_lt, hneg_lt,
            show (2 * (l / 2)) / 2 = l / 2 by omega,
            show (2 * (l / 2) + 1) / 2 = l / 2 by omega,
            show (2 * (l / 2)) % 2 = 0 by omega,
            show (2 * (l / 2) + 1) % 2 = 1 by omega])
      unfold evalLitIdx
      have hfin3 : ∀ x : Fin 3, x ≠ cB → x = cT ∨ x = cF := by
        have hgen : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x ≠ c → x = a ∨ x = b := by decide
        exact fun x hx => hgen cT cF cB x hTF hTB hFB hx
      rcases hfin3 _ hpB with hp | hp <;> rcases hfin3 _ hnB with hn | hn
      · exact absurd (hp.trans hn.symm) hpn
      · by_cases hodd : l % 2 = 1
        · have hl_eq : l = 2 * (l / 2) + 1 := by omega
          have hdiv_eq : (2 * (l / 2) + 1) / 2 = l / 2 := by omega
          conv => lhs; rw [hl_eq]
          simp [hodd, hp, hn]
        · have hl_eq : l = 2 * (l / 2) := by omega
          conv => lhs; rw [hl_eq]
          simp [hodd, hp]
      · by_cases hodd : l % 2 = 1
        · have hl_eq : l = 2 * (l / 2) + 1 := by omega
          conv => lhs; rw [hl_eq]
          simp [hodd, hp, hn, hTF.symm]
        · have hl_eq : l = 2 * (l / 2) := by omega
          conv => lhs; rw [hl_eq]
          simp [hodd, hp, hTF.symm]
      · exact absurd (hp.trans hn.symm) hpn
    set c := encodeClauseTriple w l0 l1 l2
    have hc : c < 2 ^ (3 * w) := encodeClauseTriple_lt h0 h1 h2
    have hdec : decodeClauseTriple w c = (l0, l1, l2) := decodeClauseTriple_encode h0 h1 h2
    have hp1_lt : col3Vert 2 c < 2 ^ k := hvert_lt 2 c (by decide) hc
    have hq1_lt : col3Vert 3 c < 2 ^ k := hvert_lt 3 c (by decide) hc
    have hr1_lt : col3Vert 4 c < 2 ^ k := hvert_lt 4 c (by decide) hc
    have hp2_lt : col3Vert 5 c < 2 ^ k := hvert_lt 5 c (by decide) hc
    have hq2_lt : col3Vert 6 c < 2 ^ k := hvert_lt 6 c (by decide) hc
    have hl0_lt : col3Vert 1 l0 < 2 ^ k := hvert_lt 1 l0 (by decide) (Nat.lt_of_lt_of_le h0 hpow_w_le)
    have hl1_lt : col3Vert 1 l1 < 2 ^ k := hvert_lt 1 l1 (by decide) (Nat.lt_of_lt_of_le h1 hpow_w_le)
    have hl2_lt : col3Vert 1 l2 < 2 ^ k := hvert_lt 1 l2 (by decide) (Nat.lt_of_lt_of_le h2 hpow_w_le)
    have hne_q2T : col (col3Vert 6 c) ≠ cT := by
      apply hcol _ _ hq2_lt hTlt
      rw [hAget _ _ hq2_lt hTlt]
      have hkd : col3EdgeKind w (col3Vert 6 c) (col3Vert 0 0) = 2 := by
        unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc]
      have had : col3AddrFn w (col3Vert 6 c) (col3Vert 0 0) = c := by
        unfold col3AddrFn; simp [col3Vert_mod, col3Vert_div, Nat.mod_eq_of_lt hc]
      rw [hkd, had, hact]
      rfl
    have h_p1l0 : col (col3Vert 2 c) ≠ col (col3Vert 1 l0) :=
      hEdgeFixed _ _ hp1_lt hl0_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc, h0, hdec])
    have h_q1l1 : col (col3Vert 3 c) ≠ col (col3Vert 1 l1) :=
      hEdgeFixed _ _ hq1_lt hl1_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc, h1, hdec])
    have h_q2l2 : col (col3Vert 6 c) ≠ col (col3Vert 1 l2) :=
      hEdgeFixed _ _ hq2_lt hl2_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc, h2, hdec])
    have h_p1q1 : col (col3Vert 2 c) ≠ col (col3Vert 3 c) :=
      hEdgeFixed _ _ hp1_lt hq1_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_p1r1 : col (col3Vert 2 c) ≠ col (col3Vert 4 c) :=
      hEdgeFixed _ _ hp1_lt hr1_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_q1r1 : col (col3Vert 3 c) ≠ col (col3Vert 4 c) :=
      hEdgeFixed _ _ hq1_lt hr1_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_r1B : col (col3Vert 4 c) ≠ cB :=
      hEdgeFixed _ _ hr1_lt hBlt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_r1p2 : col (col3Vert 4 c) ≠ col (col3Vert 5 c) :=
      hEdgeFixed _ _ hr1_lt hp2_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_p2q2 : col (col3Vert 5 c) ≠ col (col3Vert 6 c) :=
      hEdgeFixed _ _ hp2_lt hq2_lt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    have h_p2T : col (col3Vert 5 c) ≠ cT :=
      hEdgeFixed _ _ hp2_lt hTlt (by unfold col3EdgeKind; simp [col3Vert_mod, col3Vert_div, hc])
    rw [hlit_col l0 h0] at h_p1l0; rw [hlit_col l1 h1] at h_q1l1; rw [hlit_col l2 h2] at h_q2l2
    exact (stockmeyer_dual_or2_gadget cT cF cB hTF hTB hFB _ _ _ true).mp
      ⟨col (col3Vert 2 c), col (col3Vert 3 c), col (col3Vert 4 c),
       col (col3Vert 5 c), col (col3Vert 6 c),
       h_p1l0, h_q1l1, h_q2l2, h_p1q1, h_p1r1, h_q1r1, h_r1B, h_r1p2, h_p2q2, h_p2T,
       fun _ => hne_q2T⟩ rfl

/-! ### 3.2 Loopless 8-Vertex Clause-Block Gadget: `sat3Lang ≤_proj indSetLang` -/

/-- Vertex bit-width for the loopless Independent Set projection on `3 * w`-bit 3-CNF tables:
each clause triple `c < 2 ^ (3 * w)` owns 8 vertices `(r, c)` (`r ∈ {0..7}`, encoded `r + 8 * c`):
- Group A: `{(0, c), (1, c), (2, c), (3, c)}` is a 4-clique (`r = 0,1,2` represent literals
  `l₀, l₁, l₂`, `r = 3` is the inactive-clause filler).
- Group B: `{(4, c), (5, c), (6, c), (7, c)}` is a 4-clique with `r = 4` adjacent to `(3, c)`
  ONLY when `T[c] = true` (forcing at most 2 vertices per 8-block, and when `T[c] = true` forcing
  if `(3, c)` is picked then `{(4, c), (5, c), (6, c), (7, c)}` can still pick `(5, c)`, wait —
  instead we connect `(3, c)` to ALL FOUR of `(4, c), (5, c), (6, c), (7, c)` iff `T[c] = true`!).
With target `K = |V| / 4 = 2 * 2 ^ (3 * w)`:
- Since every 8-block splits into two disjoint 4-cliques, every independent set picks `≤ 1`
  vertex from Group A and `≤ 1` vertex from Group B, hence `≤ 2` per block, hence `≤ K` total!
- Equality `= K` requires picking EXACTLY 1 from Group A and 1 from Group B in EVERY block `c`!
- When `T[c] = true`, `(3, c)` is adjacent to ALL 4 vertices of Group B, so `(3, c)` CANNOT be
  picked alongside any Group B vertex; hence we MUST pick one of `(0, c), (1, c), (2, c)`!
- Complementary-literal edges between `(r₁, c₁)` and `(r₂, c₂)` (`r₁, r₂ < 3`) ensure the chosen
  literals are globally consistent!
- Every single variable edge `(3, c) -- (4..7, c)` depends on the SINGLE bit `T[c]`! -/
def indSetVertBits (w : Nat) : Nat := 3 * w + 3

/-- Vertex code `(r, c) ↦ r + 8 * c` for `r < 8`. -/
def indSetVert (r c : Nat) : Nat := r + 8 * c

/-- Modulo-8 extraction of `indSetVert`. -/
@[simp] theorem indSetVert_mod (r c : Nat) (hr : r < 8) : indSetVert r c % 8 = r := by
  unfold indSetVert; omega

/-- Quotient-by-8 extraction of `indSetVert`. -/
@[simp] theorem indSetVert_div (r c : Nat) (hr : r < 8) : indSetVert r c / 8 = c := by
  unfold indSetVert; omega

/-- Extract the `r`-th literal (`r ∈ {0, 1, 2}`) from clause triple `c`. -/
def clauseLitAt (w c r : Nat) : Nat :=
  let (l0, l1, l2) := decodeClauseTriple w c
  if r == 0 then l0 else if r == 1 then l1 else l2

/-- Edge classification for the loopless Independent Set projection (`0` = no edge, `1` = fixed
edge, `2` = variable edge controlled by `T[c]`). -/
def indSetEdgeKind (w u v : Nat) : Nat :=
  let ru := u % 8; let cu := u / 8
  let rv := v % 8; let cv := v / 8
  let isFixed : Bool :=
    -- Within each 4-clique: Group A (r < 4) and Group B (4 ≤ r < 8)
    (cu == cv && ru != rv && ((ru < 4 && rv < 4) || (4 ≤ ru && 4 ≤ rv))) ||
    -- Complementary-literal edges between literal slots r < 3
    (ru < 3 && rv < 3 &&
      let lu := clauseLitAt w cu ru
      let lv := clauseLitAt w cv rv
      lu / 2 == lv / 2 && lu % 2 != lv % 2)
  let isVar : Bool :=
    cu == cv && ((ru == 3 && 4 ≤ rv) || (rv == 3 && 4 ≤ ru))
  if isFixed then 1 else if isVar then 2 else 0

/-- Exact 1-bit address extracted by the Independent Set projection at adjacency entry `(u, v)`. -/
def indSetAddrFn (w u _v : Nat) : Nat := (u / 8) % 2 ^ (3 * w)

/-- Counting lemma: if `S` picks at most 2 elements in each 8-block `{8c, ..., 8c + 7}` for
`c < N`, then `(List.range (8 * N)).countP S ≤ 2 * N`, and equality forces EVERY block to have
exact count 2. -/
private theorem countP_blocks8 (S : Nat → Bool) :
    ∀ N : Nat,
      (∀ c < N, ((List.range 8).countP fun r => S (r + 8 * c)) ≤ 2) →
      (List.range (8 * N)).countP S ≤ 2 * N ∧
      ((List.range (8 * N)).countP S = 2 * N →
        ∀ c < N, ((List.range 8).countP fun r => S (r + 8 * c)) = 2)
  | 0, _ => ⟨Nat.le_refl 0, fun _ _ hc => by omega⟩
  | N + 1, hle => by
      have hsplit : List.range (8 * (N + 1)) =
          List.range (8 * N) ++ (List.range 8).map (fun r => r + 8 * N) := by
        rw [show 8 * (N + 1) = 8 * N + 8 by omega, List.range_add]
        congr 1; apply List.map_congr_left; intro r _; omega
      rw [hsplit, List.countP_append, List.countP_map]
      have hprev := countP_blocks8 S N (fun c hc => hle c (Nat.lt_succ_of_lt hc))
      have hlast : (List.range 8).countP (fun r => S (r + 8 * N)) ≤ 2 := hle N (Nat.lt_succ_self N)
      have hcomp : (S ∘ fun r => r + 8 * N) = (fun r => S (r + 8 * N)) := rfl
      rw [hcomp]
      refine ⟨by omega, fun heq c hc => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | rfl
      · exact hprev.2 (by omega) c hlt
      · omega

/-- Exact block-sum helper when every 8-block has exact count 2. -/
private theorem countP_blocks8_eq (S : Nat → Bool) :
    ∀ N : Nat,
      (∀ c < N, ((List.range 8).countP fun r => S (r + 8 * c)) = 2) →
      (List.range (8 * N)).countP S = 2 * N
  | 0, _ => rfl
  | N + 1, heq => by
      have hsplit : List.range (8 * (N + 1)) =
          List.range (8 * N) ++ (List.range 8).map (fun r => r + 8 * N) := by
        rw [show 8 * (N + 1) = 8 * N + 8 by omega, List.range_add]
        congr 1; apply List.map_congr_left; intro r _; omega
      rw [hsplit, List.countP_append, List.countP_map]
      have hcomp : (S ∘ fun r => r + 8 * N) = (fun r => S (r + 8 * N)) := rfl
      rw [hcomp, countP_blocks8_eq S N (fun c hc => heq c (Nat.lt_succ_of_lt hc)),
        heq N (Nat.lt_succ_self N)]
      omega

/-- Semantic correctness of the loopless Independent Set projection on every `2 ^ (3 * w)`-bit
3-CNF truth table `T` (`w ≥ 1`). -/
theorem indSet_projection_correct {w : Nat} (hw : 1 ≤ w) {T : Word} (hT : T.length = 2 ^ (3 * w)) :
    let k := indSetVertBits w
    let A : Word := (List.range (2 ^ (2 * k))).map fun idx =>
      let u := idx % 2 ^ k; let v := idx / 2 ^ k
      match indSetEdgeKind w u v with
      | 1 => true
      | 2 => T.getD (indSetAddrFn w u v) false
      | _ => false
    sat3Lang T = indSetLang A := by
  intro k A
  have hk2 : 2 ≤ k := by dsimp only [k, indSetVertBits]; omega
  have hAlen : A.length = 2 ^ (2 * k) := by simp [A]
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]
  have hpowk : 2 ^ k = 8 * 2 ^ (3 * w) := by
    dsimp only [k, indSetVertBits]
    rw [Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_comm]
  have hpowkm2 : 2 ^ (k - 2) = 2 * 2 ^ (3 * w) := by
    dsimp only [k, indSetVertBits]
    rw [show 3 * w + 3 - 2 = 3 * w + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hAget (u v : Nat) (hu : u < 2 ^ k) (hv : v < 2 ^ k) :
      A.getD (u + 2 ^ k * v) false =
        match indSetEdgeKind w u v with
        | 1 => true
        | 2 => T.getD (indSetAddrFn w u v) false
        | _ => false := by
    have hidx : u + 2 ^ k * v < 2 ^ (2 * k) := by rw [hpow2k]; nlinarith
    have hm : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : (u + 2 ^ k * v) % 2 ^ k = u := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have hdiv : (u + 2 ^ k * v) / 2 ^ k = v := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hu, Nat.zero_add]
    simp [A, List.getD_eq_getElem?_getD, hidx, hmod, hdiv]
  have hvert_lt (r c : Nat) (hr : r < 8) (hc : c < 2 ^ (3 * w)) :
      indSetVert r c < 2 ^ k := by
    unfold indSetVert; omega
  apply Bool.eq_iff_iff.mpr
  rw [sat3Lang_iff hw hT, indSetLang_iff hk2 hAlen]
  constructor
  · rintro ⟨α, hα⟩
    -- For each clause `c`, pick `r_A(c) ∈ {0, 1, 2}` (a true literal if `T[c] = true`, else `3`)
    -- AND pick `r_B(c) = 4` from Group B!
    let pickA (c : Nat) : Nat :=
      if T.getD c false then
        let (l0, l1, l2) := decodeClauseTriple w c
        if evalLitIdx α l0 then 0 else if evalLitIdx α l1 then 1 else 2
      else 3
    let S (u : Nat) : Bool :=
      let r := u % 8; let c := u / 8
      (r == pickA c) || (r == 4)
    have hpickA_lt (c : Nat) : pickA c < 4 := by
      dsimp only [pickA]
      split
      · split; · omega
        split <;> omega
      · omega
    have hblock2 (c : Nat) (_hc : c < 2 ^ (3 * w)) :
        (List.range 8).countP (fun r => S (r + 8 * c)) = 2 := by
      have hp := hpickA_lt c
      have hfn (r : Nat) (hr : r < 8) : S (r + 8 * c) = ((r == pickA c) || (r == 4)) := by
        dsimp only [S]
        rw [show (r + 8 * c) % 8 = r by omega, show (r + 8 * c) / 8 = c by omega]
      rw [List.countP_congr (fun r hr => by rw [hfn r (List.mem_range.mp hr)])]
      rcases (show pickA c = 0 ∨ pickA c = 1 ∨ pickA c = 2 ∨ pickA c = 3 by omega) with
        h | h | h | h <;> rw [h] <;> decide
    refine ⟨S, ?_, fun u v hu hv hne hsu hsv => ?_⟩
    · rw [hpowkm2, hpowk, countP_blocks8_eq S (2 ^ (3 * w)) hblock2]
    · rw [hAget u v hu hv]
      set ru := u % 8; set cu := u / 8
      set rv := v % 8; set cv := v / 8
      have hcu : cu < 2 ^ (3 * w) := by omega
      have hcv : cv < 2 ^ (3 * w) := by omega
      have hsu' : ru = pickA cu ∨ ru = 4 := by
        dsimp only [S] at hsu; simpa [ru, cu] using hsu
      have hsv' : rv = pickA cv ∨ rv = 4 := by
        dsimp only [S] at hsv; simpa [rv, cv] using hsv
      have hru_ne_rv_if_eq : cu = cv → ru ≠ rv := by intro heq hr; apply hne; omega
      have hpA_u := hpickA_lt cu
      have hpA_v := hpickA_lt cv
      have hlit_true (c r : Nat) (hc : c < 2 ^ (3 * w)) (hr3 : r < 3) (hrp : r = pickA c) :
          evalLitIdx α (clauseLitAt w c r) = true := by
        dsimp only [pickA] at hrp
        cases hTc : T.getD c false with
        | false =>
            simp only [hTc, Bool.false_eq_true, ↓reduceIte] at hrp; omega
        | true =>
            obtain ⟨h0, h1, h2, henc⟩ := encodeClauseTriple_decode hc
            have hsat := hα _ _ _ h0 h1 h2 (by rw [henc]; exact hTc)
            simp only [hTc, ↓reduceIte] at hrp
            unfold clauseLitAt
            cases hb0 : evalLitIdx α (decodeClauseTriple w c).1 <;>
              cases hb1 : evalLitIdx α (decodeClauseTriple w c).2.1 <;>
              cases hb2 : evalLitIdx α (decodeClauseTriple w c).2.2
            · simp only [decodeClauseTriple] at hb0 hb1 hb2
              simp [hb0, hb1, hb2] at hsat
            all_goals
              simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hrp
              subst hrp
              simp [hb0, hb1, hb2]
      cases hkd : indSetEdgeKind w u v with
      | zero => rfl
      | succ n =>
          cases n with
          | zero =>
              unfold indSetEdgeKind at hkd; dsimp only at hkd
              split at hkd
              · rename_i hfix
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
                  decide_eq_true_eq] at hfix
                rcases hfix with ⟨⟨hce, hrne⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨⟨hru3, hrv3⟩, hdiv, hmod⟩
                · rcases hsu' with hu1 | hu4 <;> rcases hsv' with hv1 | hv4
                  · have : ru = rv := by
                      rw [hu1, hv1]; exact congrArg pickA (show cu = cv from hce)
                    exact absurd this hrne
                  · omega
                  · omega
                  · exact absurd (hu4.trans hv4.symm) hrne
                · rcases hsu' with hu1 | hu4 <;> rcases hsv' with hv1 | hv4
                  · omega
                  · omega
                  · omega
                  · exact absurd (hu4.trans hv4.symm) hrne
                · have hru_eq : ru = pickA cu := by rcases hsu' with h | h; exact h; omega
                  have hrv_eq : rv = pickA cv := by rcases hsv' with h | h; exact h; omega
                  have ht1 := hlit_true cu ru hcu hru3 hru_eq
                  have ht2 := hlit_true cv rv hcv hrv3 hrv_eq
                  unfold evalLitIdx at ht1 ht2
                  have hdiv' : clauseLitAt w cu ru / 2 = clauseLitAt w cv rv / 2 := hdiv
                  have hmod' : clauseLitAt w cu ru % 2 ≠ clauseLitAt w cv rv % 2 := hmod
                  rw [hdiv'] at ht1
                  have hpar : (clauseLitAt w cu ru % 2 = 0 ∧ clauseLitAt w cv rv % 2 = 1) ∨
                      (clauseLitAt w cu ru % 2 = 1 ∧ clauseLitAt w cv rv % 2 = 0) := by omega
                  rcases hpar with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
                    simp only [m1, m2, show (0 == 1) = false by decide, beq_self_eq_true,
                      Bool.false_eq_true, ↓reduceIte] at ht1 ht2
                  · rw [ht1] at ht2; cases ht2
                  · rw [ht2] at ht1; cases ht1
              · split at hkd <;> omega
          | succ m =>
              cases m with
              | zero =>
                  unfold indSetEdgeKind at hkd; dsimp only at hkd
                  split at hkd
                  · omega
                  · split at hkd
                    · rename_i hvar
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hvar
                      have haddr : indSetAddrFn w u v = cu := by
                        unfold indSetAddrFn; simp [cu, Nat.mod_eq_of_lt hcu]
                      rw [haddr]
                      rcases hvar with ⟨hce, ⟨hru3, _⟩ | ⟨hrv3, _⟩⟩
                      · have hp3 : pickA cu = 3 := by rcases hsu' with h | h <;> omega
                        cases hTc : T.getD cu false with
                        | false => rfl
                        | true =>
                            dsimp only [pickA] at hp3; simp only [hTc, ↓reduceIte] at hp3
                            split at hp3; · omega
                            split at hp3 <;> omega
                      · have hp3 : pickA cv = 3 := by rcases hsv' with h | h <;> omega
                        have hceq : cu = cv := hce
                        rw [hceq]
                        cases hTc : T.getD cv false with
                        | false => rfl
                        | true =>
                            dsimp only [pickA] at hp3; simp only [hTc, ↓reduceIte] at hp3
                            split at hp3; · omega
                            split at hp3 <;> omega
                    · omega
              | succ _ => rfl
  · rintro ⟨S, hcnt, hind⟩
    -- Every 8-block splits into two 4-cliques, so `S` picks `≤ 1` from `{0..3}` and `≤ 1` from `{4..7}`.
    have hblock_le (c : Nat) (hc : c < 2 ^ (3 * w)) :
        ((List.range 4).countP fun r => S (r + 8 * c)) ≤ 1 ∧
        ((List.range 4).countP fun r => S (r + 4 + 8 * c)) ≤ 1 := by
      have hclique (off : Nat) (hoff : off = 0 ∨ off = 4) :
          ((List.range 4).countP fun r => S (r + off + 8 * c)) ≤ 1 := by
        have hpair : ∀ r1 r2 : Nat, r1 < 4 → r2 < 4 → r1 ≠ r2 →
            S (r1 + off + 8 * c) = true → S (r2 + off + 8 * c) = true → False := by
          intro r1 r2 hr1 hr2 hne hs1 hs2
          have hu : r1 + off + 8 * c < 2 ^ k := by omega
          have hv : r2 + off + 8 * c < 2 ^ k := by omega
          have hno := hind _ _ hu hv (by omega) hs1 hs2
          rw [hAget _ _ hu hv] at hno
          have hkd : indSetEdgeKind w (r1 + off + 8 * c) (r2 + off + 8 * c) = 1 := by
            unfold indSetEdgeKind
            have hm1 : (r1 + off + 8 * c) % 8 = r1 + off := by omega
            have hd1 : (r1 + off + 8 * c) / 8 = c := by omega
            have hm2 : (r2 + off + 8 * c) % 8 = r2 + off := by omega
            have hd2 : (r2 + off + 8 * c) / 8 = c := by omega
            rw [hm1, hd1, hm2, hd2]
            rcases hoff with rfl | rfl
            · simp [show r1 ≠ r2 from hne, hr1, hr2]
            · simp [show r1 ≠ r2 from hne, show 4 ≤ r1 + 4 by omega, show 4 ≤ r2 + 4 by omega]
          rw [hkd] at hno; cases hno
        have hsum : (List.range 4).countP (fun r => S (r + off + 8 * c)) =
            (if S (0 + off + 8 * c) then 1 else 0) + (if S (1 + off + 8 * c) then 1 else 0) +
            (if S (2 + off + 8 * c) then 1 else 0) + (if S (3 + off + 8 * c) then 1 else 0) := by
          have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
          rw [hr4]
          simp only [List.countP_cons, List.countP_nil]
          cases S (0 + off + 8 * c) <;> cases S (1 + off + 8 * c) <;>
            cases S (2 + off + 8 * c) <;> cases S (3 + off + 8 * c) <;> rfl
        rw [hsum]
        cases h0 : S (0 + off + 8 * c) <;> cases h1 : S (1 + off + 8 * c) <;>
          cases h2 : S (2 + off + 8 * c) <;> cases h3 : S (3 + off + 8 * c)
        all_goals
          first
          | exact absurd h1 (fun h => hpair 0 1 (by decide) (by decide) (by decide) h0 h)
          | exact absurd h2 (fun h => hpair 0 2 (by decide) (by decide) (by decide) h0 h)
          | exact absurd h3 (fun h => hpair 0 3 (by decide) (by decide) (by decide) h0 h)
          | exact absurd h2 (fun h => hpair 1 2 (by decide) (by decide) (by decide) h1 h)
          | exact absurd h3 (fun h => hpair 1 3 (by decide) (by decide) (by decide) h1 h)
          | exact absurd h3 (fun h => hpair 2 3 (by decide) (by decide) (by decide) h2 h)
          | (simp; try omega)
      exact ⟨by simpa using hclique 0 (Or.inl rfl), hclique 4 (Or.inr rfl)⟩
    have hsplit8 (c : Nat) :
        ((List.range 8).countP fun r => S (r + 8 * c)) =
        ((List.range 4).countP fun r => S (r + 8 * c)) +
        ((List.range 4).countP fun r => S (r + 4 + 8 * c)) := by
      have hr8 : List.range 8 = List.range 4 ++ (List.range 4).map (· + 4) := by decide
      rw [hr8, List.countP_append, List.countP_map]
      rfl
    have htot := countP_blocks8 S (2 ^ (3 * w)) fun c hc => by
      rw [hsplit8 c]; have := hblock_le c hc; omega
    rw [hpowkm2, hpowk] at hcnt
    have hcnt_eq : (List.range (8 * 2 ^ (3 * w))).countP S = 2 * 2 ^ (3 * w) := by omega
    have hblock_exact (c : Nat) (hc : c < 2 ^ (3 * w)) :
        (∃ rA < 4, S (rA + 8 * c) = true) ∧ (∃ rB < 4, S (rB + 4 + 8 * c) = true) := by
      have h2 := htot.2 hcnt_eq c hc
      rw [hsplit8 c] at h2
      have hb := hblock_le c hc
      have hA1 : 0 < (List.range 4).countP (fun r => S (r + 8 * c)) := by omega
      have hB1 : 0 < (List.range 4).countP (fun r => S (r + 4 + 8 * c)) := by omega
      rw [List.countP_pos_iff] at hA1 hB1
      rcases hA1 with ⟨rA, hrA, hsA⟩; rcases hB1 with ⟨rB, hrB, hsB⟩
      exact ⟨⟨rA, List.mem_range.mp hrA, hsA⟩, ⟨rB, List.mem_range.mp hrB, hsB⟩⟩
    -- Define `α v = true` iff some chosen literal slot `(r, c)` (`r < 3`) has positive literal `2 * v`.
    let α (v : Nat) : Bool :=
      (List.range (2 ^ (3 * w))).any fun c =>
        (List.range 3).any fun r => S (r + 8 * c) && (clauseLitAt w c r == 2 * v)
    refine ⟨α, fun l0 l1 l2 h0 h1 h2 hact => ?_⟩
    set c := encodeClauseTriple w l0 l1 l2
    have hc : c < 2 ^ (3 * w) := encodeClauseTriple_lt h0 h1 h2
    have hdec : decodeClauseTriple w c = (l0, l1, l2) := decodeClauseTriple_encode h0 h1 h2
    obtain ⟨⟨rA, hrA4, hsA⟩, ⟨rB, hrB4, hsB⟩⟩ := hblock_exact c hc
    have hrA3 : rA < 3 := by
      by_contra hge
      have hrAeq : rA = 3 := by omega
      subst hrAeq
      have hu : 3 + 8 * c < 2 ^ k := by omega
      have hv : rB + 4 + 8 * c < 2 ^ k := by omega
      have hno := hind _ _ hu hv (by omega) hsA hsB
      rw [hAget _ _ hu hv] at hno
      have hkd : indSetEdgeKind w (3 + 8 * c) (rB + 4 + 8 * c) = 2 := by
        unfold indSetEdgeKind
        have hm1 : (3 + 8 * c) % 8 = 3 := by omega
        have hd1 : (3 + 8 * c) / 8 = c := by omega
        have hm2 : (rB + 4 + 8 * c) % 8 = rB + 4 := by omega
        have hd2 : (rB + 4 + 8 * c) / 8 = c := by omega
        rw [hm1, hd1, hm2, hd2]; simp [show 4 ≤ rB + 4 by omega]
      have had : indSetAddrFn w (3 + 8 * c) (rB + 4 + 8 * c) = c := by
        unfold indSetAddrFn; simp [show (3 + 8 * c) / 8 = c by omega, Nat.mod_eq_of_lt hc]
      rw [hkd, had, hact] at hno; cases hno
    -- Show `evalLitIdx α (clauseLitAt w c rA) = true`!
    have hlit_sat : evalLitIdx α (clauseLitAt w c rA) = true := by
      set l := clauseLitAt w c rA
      unfold evalLitIdx
      by_cases hodd : l % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true']
        -- No chosen literal slot `(r', c')` can hold `2 * (l / 2)`, as it is complementary to `l`!
        apply Bool.eq_false_iff.mpr
        intro hpos
        dsimp only [α] at hpos
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hpos
        rcases hpos with ⟨c', hc', r', hr'3, hs', hl'⟩
        have hu : rA + 8 * c < 2 ^ k := by omega
        have hv : r' + 8 * c' < 2 ^ k := by omega
        have hne_uv : rA + 8 * c ≠ r' + 8 * c' := by
          intro heq
          have hr_eq : rA = r' := by omega
          have hc_eq : c = c' := by omega
          subst hr_eq; subst hc_eq
          have : l = 2 * (l / 2) := hl'
          omega
        have hno := hind _ _ hu hv hne_uv hsA hs'
        rw [hAget _ _ hu hv] at hno
        have hkd : indSetEdgeKind w (rA + 8 * c) (r' + 8 * c') = 1 := by
          unfold indSetEdgeKind
          have hm1 : (rA + 8 * c) % 8 = rA := by omega
          have hd1 : (rA + 8 * c) / 8 = c := by omega
          have hm2 : (r' + 8 * c') % 8 = r' := by omega
          have hd2 : (r' + 8 * c') / 8 = c' := by omega
          rw [hm1, hd1, hm2, hd2]
          simp [hrA3, hr'3, show clauseLitAt w c rA = l from rfl, hl',
            show 2 * (l / 2) / 2 = l / 2 by omega, hodd, show 2 * (l / 2) % 2 = 0 by omega]
        rw [hkd] at hno; cases hno
      · simp only [show (l % 2 == 1) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
        dsimp only [α]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
        exact ⟨c, hc, rA, hrA3, hsA, by dsimp only [l]; omega⟩
    have hcl : clauseLitAt w c rA = l0 ∨ clauseLitAt w c rA = l1 ∨ clauseLitAt w c rA = l2 := by
      unfold clauseLitAt; rw [hdec]
      rcases (show rA = 0 ∨ rA = 1 ∨ rA = 2 by omega) with rfl | rfl | rfl <;> simp
    rcases hcl with he | he | he <;> rw [he] at hlit_sat <;> simp [hlit_sat]

/-! ### 3.3 Declarative `BExpr` Compiler and Concrete `col3` / `indSet` Projection Circuits -/

/-- Constant-false `MultiSuccCircuit` of `1` input and `m` outputs (used for invalid widths). -/
def dummyMultiCircuit (m : Nat) : MultiSuccCircuit where
  numInputs := 1
  gates := [.const false]
  outWires := List.replicate m 0

/-- `dummyMultiCircuit m` is always well-formed. -/
theorem dummyMultiCircuit_wf (m : Nat) : (dummyMultiCircuit m).WellFormed :=
  ⟨rfl, fun w hw => by
    simp only [dummyMultiCircuit, List.mem_replicate] at hw
    simp [dummyMultiCircuit, hw.2]⟩


/-- Bit-slice helper: `(bitsOfNat L v).drop d = bitsOfNat (L - d) (v / 2 ^ d)` for `d ≤ L`. -/
theorem bitsOfNat_drop (L d v : Nat) (hd : d ≤ L) :
    (bitsOfNat L v).drop d = bitsOfNat (L - d) (v / 2 ^ d) := by
  apply List.ext_getElem
  · simp [hd]
  · intro i h1 h2
    simp only [List.getElem_drop, bitsOfNat_length] at h1 h2 ⊢
    have hlt1 : d + i < (bitsOfNat L v).length := by simp; omega
    have hlt2 : i < (bitsOfNat (L - d) (v / 2 ^ d)).length := by simp; omega
    have g1 := bitsOfNat_getD_of_lt (w := L) (i := v) (k := d + i) (by omega)
    have g2 := bitsOfNat_getD_of_lt (w := L - d) (i := v / 2 ^ d) (k := i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1] at g1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2] at g2
    simp only [Option.getD_some] at g1 g2
    rw [g1, g2, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Bit-slice helper: `(bitsOfNat L v).take d = bitsOfNat d v` for `d ≤ L`. -/
theorem bitsOfNat_take (L d v : Nat) (hd : d ≤ L) :
    (bitsOfNat L v).take d = bitsOfNat d v := by
  apply List.ext_getElem
  · simp [hd]
  · intro i h1 h2
    simp only [List.getElem_take, bitsOfNat_length] at h1 h2 ⊢
    have hlt1 : i < (bitsOfNat L v).length := by simp; omega
    have hlt2 : i < (bitsOfNat d v).length := by simp; omega
    have g1 := bitsOfNat_getD_of_lt (w := L) (i := v) (k := i) (by omega)
    have g2 := bitsOfNat_getD_of_lt (w := d) (i := v) (k := i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1] at g1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2] at g2
    simp only [Option.getD_some] at g1 g2; rw [g1, g2]

/-- Testing whether `(bitsOfNat L v).drop d = List.replicate (L - d) false` checks `v < 2^d`
whenever `d ≤ L` and `v < 2^L`. -/
theorem bitsOfNat_drop_eq_false_iff (L d v : Nat) (hd : d ≤ L) (hv : v < 2 ^ L) :
    decide ((bitsOfNat L v).drop d = List.replicate (L - d) false) = decide (v < 2 ^ d) := by
  rw [bitsOfNat_drop L d v hd]
  have hrep : List.replicate (L - d) false = bitsOfNat (L - d) 0 := by
    induction (L - d) with | zero => rfl | succ k ih => simp [List.replicate_succ, bitsOfNat, ih]
  rw [hrep]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  have hq : v / 2 ^ d < 2 ^ (L - d) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← Nat.pow_add, show L - d + d = L by omega]; exact hv
  constructor
  · intro h; have hn := congrArg natOfBits h
    rw [natOfBits_bitsOfNat_of_lt hq, natOfBits_bitsOfNat_of_lt (Nat.two_pow_pos _)] at hn
    have hdm := Nat.div_add_mod v (2 ^ d); have hmod := Nat.mod_lt v (Nat.two_pow_pos d)
    rw [hn, Nat.mul_zero, Nat.zero_add] at hdm; omega
  · intro h; rw [Nat.div_eq_of_lt h]

/-- Structured Boolean expression AST compiling uniformly into `CBuilder` over pre-allocated wires. -/
inductive BExpr where
  | const (v : Bool) | wire (w : Nat) | not (e : BExpr) | and (e₁ e₂ : BExpr) | or (e₁ e₂ : BExpr)
  | eqBits (us vs : List Nat) | eqConst (ws : List Nat) (bits : Word) | ltConst (ws : List Nat) (c : Nat)
  | incEq (as bs : List Nat) | tagTriples (ws0 ws1 ws2 : List Nat) (K : Nat) (ts : List (Nat × Nat × Nat))
  | initMatches (xws gws : List Nat) (m K : Nat) (ps : List (Nat × Nat))

/-- Derived XOR, IFF, ITE, `eqNat`, `andAll`, `orAll`, and `eqExprs` combinators on `BExpr`. -/
def BExpr.xor (a b : BExpr) : BExpr := .or (.and a (.not b)) (.and (.not a) b)
/-- Derived bi-implication on `BExpr`. -/
def BExpr.iff (a b : BExpr) : BExpr := .not (BExpr.xor a b)
/-- Derived conditional selector on `BExpr`. -/
def BExpr.ite (c t f : BExpr) : BExpr := .or (.and c t) (.and (.not c) f)
/-- Derived constant-number equality on `BExpr`. -/
def BExpr.eqNat (ws : List Nat) (K c : Nat) : BExpr := .eqConst ws (bitsOfNat K c)
/-- Derived list conjunction on `BExpr`. -/
def BExpr.andAll : List BExpr → BExpr | [] => .const true | e :: es => .and e (BExpr.andAll es)
/-- Derived list disjunction on `BExpr`. -/
def BExpr.orAll : List BExpr → BExpr | [] => .const false | e :: es => .or e (BExpr.orAll es)
/-- Derived list equality on `BExpr`. -/
def BExpr.eqExprs : List BExpr → List BExpr → BExpr
  | [], [] => .const true | a :: as, b :: bs => .and (BExpr.iff a b) (BExpr.eqExprs as bs) | _, _ => .const false

/-- Pure Boolean semantics of `BExpr` given wire valuation `val : Nat → Bool`. -/
def BExpr.eval (val : Nat → Bool) : BExpr → Bool
  | .const v => v | .wire w => val w | .not e => !(e.eval val)
  | .and e₁ e₂ => e₁.eval val && e₂.eval val | .or e₁ e₂ => e₁.eval val || e₂.eval val
  | .eqBits us vs => decide (us.map val = vs.map val)
  | .eqConst ws bits => decide (ws.map val = bits)
  | .ltConst ws c => decide (natOfBits (ws.map val) < c)
  | .incEq as bs => decide (natOfBits (bs.map val) = natOfBits (as.map val) + 1)
  | .tagTriples ws0 ws1 ws2 _ ts => ts.any fun t =>
      (natOfBits (ws0.map val) == t.1) && (natOfBits (ws1.map val) == t.2.1) && (natOfBits (ws2.map val) == t.2.2)
  | .initMatches xws gws _ _ ps =>
      ps.any fun p => (natOfBits (xws.map val) == p.1) && (natOfBits (gws.map val) == p.2)

/-- Evaluation lemmas for derived `BExpr` combinators. -/
@[simp] theorem BExpr.eval_xor (v : Nat → Bool) (a b : BExpr) :
    (BExpr.xor a b).eval v = (a.eval v != b.eval v) := by
  simp only [BExpr.xor, BExpr.eval]; cases a.eval v <;> cases b.eval v <;> rfl
/-- Evaluation of `BExpr.iff`. -/
@[simp] theorem BExpr.eval_iff (v : Nat → Bool) (a b : BExpr) :
    (BExpr.iff a b).eval v = (a.eval v == b.eval v) := by
  simp only [BExpr.iff, BExpr.eval, BExpr.eval_xor]; cases a.eval v <;> cases b.eval v <;> rfl
/-- Evaluation of `BExpr.ite`. -/
@[simp] theorem BExpr.eval_ite (v : Nat → Bool) (c t f : BExpr) :
    (BExpr.ite c t f).eval v = if c.eval v then t.eval v else f.eval v := by
  simp only [BExpr.ite, BExpr.eval]; cases c.eval v <;> cases t.eval v <;> cases f.eval v <;> rfl
/-- Evaluation of `BExpr.andAll`. -/
@[simp] theorem BExpr.eval_andAll (v : Nat → Bool) (es : List BExpr) :
    (BExpr.andAll es).eval v = es.all (BExpr.eval v) := by
  induction es with | nil => rfl | cons e es ih => simp [BExpr.andAll, BExpr.eval, ih]
/-- Evaluation of `BExpr.orAll`. -/
@[simp] theorem BExpr.eval_orAll (v : Nat → Bool) (es : List BExpr) :
    (BExpr.orAll es).eval v = es.any (BExpr.eval v) := by
  induction es with | nil => rfl | cons e es ih => simp [BExpr.orAll, BExpr.eval, ih]
/-- Evaluation of `BExpr.eqExprs`. -/
theorem BExpr.eval_eqExprs (v : Nat → Bool) : ∀ (as bs : List BExpr), as.length = bs.length →
    (BExpr.eqExprs as bs).eval v = decide (as.map (BExpr.eval v) = bs.map (BExpr.eval v))
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [BExpr.eqExprs, BExpr.eval, BExpr.eval_iff, BExpr.eval_eqExprs v as bs (by simpa using h)]
      cases ha : a.eval v <;> cases hb : b.eval v <;> simp [ha, hb]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
/-- Evaluation of `BExpr.eqNat`. -/
theorem BExpr.eval_eqNat (val : Nat → Bool) {ws : List Nat} {K c : Nat}
    (hK : ws.length = K) (hc : c < 2 ^ K) :
    (BExpr.eqNat ws K c).eval val = (natOfBits (ws.map val) == c) := by
  unfold BExpr.eqNat BExpr.eval; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => by rw [h, natOfBits_bitsOfNat_of_lt hc], fun h => by
    have hlen : (ws.map val).length = K := by simp [hK]
    rw [← h, ← hlen, bitsOfNat_natOfBits]⟩

/-- Well-formedness predicate for `BExpr` relative to wire bound `lim`. -/
@[simp] def BExpr.Valid (lim : Nat) : BExpr → Prop
  | .const _ => True | .wire w => w < lim | .not e => e.Valid lim
  | .and e₁ e₂ => e₁.Valid lim ∧ e₂.Valid lim | .or e₁ e₂ => e₁.Valid lim ∧ e₂.Valid lim
  | .eqBits us vs => us.length = vs.length ∧ (∀ w ∈ us, w < lim) ∧ (∀ w ∈ vs, w < lim)
  | .eqConst ws bits => ws.length = bits.length ∧ (∀ w ∈ ws, w < lim)
  | .ltConst ws _ => ∀ w ∈ ws, w < lim
  | .incEq as bs => as.length = bs.length ∧ (∀ w ∈ as, w < lim) ∧ (∀ w ∈ bs, w < lim)
  | .tagTriples ws0 ws1 ws2 K ts => ws0.length = K ∧ ws1.length = K ∧ ws2.length = K ∧
      (∀ w ∈ ws0, w < lim) ∧ (∀ w ∈ ws1, w < lim) ∧ (∀ w ∈ ws2, w < lim) ∧
      (∀ t ∈ ts, t.1 < 2 ^ K ∧ t.2.1 < 2 ^ K ∧ t.2.2 < 2 ^ K)
  | .initMatches xws gws m K ps => xws.length = m ∧ gws.length = K ∧
      (∀ w ∈ xws, w < lim) ∧ (∀ w ∈ gws, w < lim) ∧ (∀ p ∈ ps, p.1 < 2 ^ m ∧ p.2 < 2 ^ K)

/-- Monotonicity of `BExpr.Valid`. -/
theorem BExpr.Valid.mono {lim₁ lim₂ : Nat} (hle : lim₁ ≤ lim₂) :
    ∀ {e : BExpr}, e.Valid lim₁ → e.Valid lim₂
  | .const _, _ => trivial
  | .wire _, h => Nat.lt_of_lt_of_le h hle
  | .not e, h => BExpr.Valid.mono hle (e := e) h
  | .and e₁ e₂, ⟨h₁, h₂⟩ => ⟨BExpr.Valid.mono hle (e := e₁) h₁, BExpr.Valid.mono hle (e := e₂) h₂⟩
  | .or e₁ e₂, ⟨h₁, h₂⟩ => ⟨BExpr.Valid.mono hle (e := e₁) h₁, BExpr.Valid.mono hle (e := e₂) h₂⟩
  | .eqBits _ _, ⟨hl, h₁, h₂⟩ =>
      ⟨hl, fun w hw => Nat.lt_of_lt_of_le (h₁ w hw) hle, fun w hw => Nat.lt_of_lt_of_le (h₂ w hw) hle⟩
  | .eqConst _ _, ⟨hl, h₁⟩ => ⟨hl, fun w hw => Nat.lt_of_lt_of_le (h₁ w hw) hle⟩
  | .ltConst _ _, h₁ => fun w hw => Nat.lt_of_lt_of_le (h₁ w hw) hle
  | .incEq _ _, ⟨hl, h₁, h₂⟩ =>
      ⟨hl, fun w hw => Nat.lt_of_lt_of_le (h₁ w hw) hle, fun w hw => Nat.lt_of_lt_of_le (h₂ w hw) hle⟩
  | .tagTriples _ _ _ _ _, ⟨h0, h1, h2, w0, w1, w2, hts⟩ =>
      ⟨h0, h1, h2, fun w hw => Nat.lt_of_lt_of_le (w0 w hw) hle,
        fun w hw => Nat.lt_of_lt_of_le (w1 w hw) hle, fun w hw => Nat.lt_of_lt_of_le (w2 w hw) hle, hts⟩
  | .initMatches _ _ _ _ _, ⟨h0, h1, w0, w1, hps⟩ =>
      ⟨h0, h1, fun w hw => Nat.lt_of_lt_of_le (w0 w hw) hle,
        fun w hw => Nat.lt_of_lt_of_le (w1 w hw) hle, hps⟩

/-- Validity of `BExpr.andAll`, `orAll`, `ite`, `xor`, `iff`, `eqNat`, `eqExprs`. -/
@[simp] theorem BExpr.valid_andAll_iff (lim : Nat) (es : List BExpr) :
    (BExpr.andAll es).Valid lim ↔ ∀ e ∈ es, e.Valid lim := by
  induction es with
  | nil => simp [BExpr.andAll]
  | cons e es ih => simp [BExpr.andAll, ih]
/-- Validity of `BExpr.orAll`. -/
@[simp] theorem BExpr.valid_orAll_iff (lim : Nat) (es : List BExpr) :
    (BExpr.orAll es).Valid lim ↔ ∀ e ∈ es, e.Valid lim := by
  induction es with
  | nil => simp [BExpr.orAll]
  | cons e es ih => simp [BExpr.orAll, ih]
/-- Validity of `BExpr.ite`. -/
@[simp] theorem BExpr.valid_ite_iff (lim : Nat) (c t f : BExpr) :
    (BExpr.ite c t f).Valid lim ↔ c.Valid lim ∧ t.Valid lim ∧ f.Valid lim := by
  simp [BExpr.ite]; tauto
/-- Validity of `BExpr.xor`. -/
@[simp] theorem BExpr.valid_xor_iff (lim : Nat) (a b : BExpr) :
    (BExpr.xor a b).Valid lim ↔ a.Valid lim ∧ b.Valid lim := by simp [BExpr.xor]
/-- Validity of `BExpr.iff`. -/
@[simp] theorem BExpr.valid_iff_iff (lim : Nat) (a b : BExpr) :
    (BExpr.iff a b).Valid lim ↔ a.Valid lim ∧ b.Valid lim := by simp [BExpr.iff]
/-- Validity of `BExpr.eqNat`. -/
@[simp] theorem BExpr.valid_eqNat_iff (lim : Nat) (ws : List Nat) (K c : Nat) :
    (BExpr.eqNat ws K c).Valid lim ↔ ws.length = K ∧ ∀ w ∈ ws, w < lim := by simp [BExpr.eqNat]
/-- Validity of `BExpr.eqExprs`. -/
theorem BExpr.valid_eqExprs {lim : Nat} : ∀ {as bs : List BExpr}, as.length = bs.length →
    (∀ e ∈ as, e.Valid lim) → (∀ e ∈ bs, e.Valid lim) → (BExpr.eqExprs as bs).Valid lim
  | [], [], _, _, _ => trivial
  | a :: as, b :: bs, hl, ha, hb =>
      ⟨by simp [ha a (List.mem_cons_self ..), hb b (List.mem_cons_self ..)],
        valid_eqExprs (by simpa using hl) (fun e he => ha e (List.mem_cons_of_mem _ he))
          (fun e he => hb e (List.mem_cons_of_mem _ he))⟩
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- Upper bound on the number of gates emitted by `BExpr.compile`. -/
def BExpr.gateBound : BExpr → Nat
  | .const _ => 1 | .wire _ => 0 | .not e => e.gateBound + 1
  | .and e₁ e₂ => e₁.gateBound + e₂.gateBound + 1 | .or e₁ e₂ => e₁.gateBound + e₂.gateBound + 1
  | .eqBits us _ => 6 * us.length + 1 | .eqConst ws _ => 2 * ws.length + 1
  | .ltConst ws _ => 2 * ws.length + 1 | .incEq as _ => 12 * as.length + 2
  | .tagTriples _ _ _ K ts => ts.length * (6 * K + 6) + 1
  | .initMatches _ _ m K ps => ps.length * (2 * m + 2 * K + 4) + 1

/-- Compile a `BExpr` into `CBuilder`. -/
def BExpr.compile (b : CBuilder) : BExpr → CBuilder × Nat
  | .const v => b.emit (.const v) | .wire w => (b, w)
  | .not e => let (b1, w) := e.compile b; b1.emit (.not w)
  | .and e₁ e₂ => let (b1, w₁) := e₁.compile b; let (b2, w₂) := e₂.compile b1; b2.emit (.and w₁ w₂)
  | .or e₁ e₂ => let (b1, w₁) := e₁.compile b; let (b2, w₂) := e₂.compile b1; b2.emit (.or w₁ w₂)
  | .eqBits us vs => b.emitEqBits us vs | .eqConst ws bits => b.emitEqConst ws bits
  | .ltConst ws c => emitLtConst b ws c | .incEq as bs => emitIncEq b as bs
  | .tagTriples ws0 ws1 ws2 K ts => emitTagTriples b ws0 ws1 ws2 K ts
  | .initMatches xws gws m K ps => emitInitBodyMatches b xws gws m K ps

/-- Extensionality of `BExpr.eval` under wire valuations agreeing below `lim`. -/
theorem BExpr.eval_congr {val₁ val₂ : Nat → Bool} {lim : Nat}
    (heq : ∀ w < lim, val₁ w = val₂ w) : ∀ {e : BExpr}, e.Valid lim → e.eval val₁ = e.eval val₂
  | .const _, _ => rfl | .wire w, hw => heq w hw
  | .not _, h => congrArg Bool.not (eval_congr heq h)
  | .and _ _, ⟨h₁, h₂⟩ => by simp [BExpr.eval, eval_congr heq h₁, eval_congr heq h₂]
  | .or _ _, ⟨h₁, h₂⟩ => by simp [BExpr.eval, eval_congr heq h₁, eval_congr heq h₂]
  | .eqBits _ _, ⟨_, h₁, h₂⟩ => by
      simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (h₁ w hw),
        List.map_congr_left fun w hw => heq w (h₂ w hw)]
  | .eqConst _ _, ⟨_, h₁⟩ => by simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (h₁ w hw)]
  | .ltConst _ _, h₁ => by simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (h₁ w hw)]
  | .incEq _ _, ⟨_, h₁, h₂⟩ => by
      simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (h₁ w hw),
        List.map_congr_left fun w hw => heq w (h₂ w hw)]
  | .tagTriples _ _ _ _ _, ⟨_, _, _, w0, w1, w2, _⟩ => by
      simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (w0 w hw),
        List.map_congr_left fun w hw => heq w (w1 w hw), List.map_congr_left fun w hw => heq w (w2 w hw)]
  | .initMatches _ _ _ _ _, ⟨_, _, w0, w1, _⟩ => by
      simp only [BExpr.eval, List.map_congr_left fun w hw => heq w (w0 w hw),
        List.map_congr_left fun w hw => heq w (w1 w hw)]

/-- Master specification of `BExpr.compile`. -/
theorem BExpr.compile_spec : ∀ (e : BExpr) {b : CBuilder}, b.WellFormed → e.Valid b.gates.length →
    (e.compile b).1.WellFormed ∧ (e.compile b).1.Extends b ∧
    (e.compile b).2 < (e.compile b).1.gates.length ∧
    (e.compile b).1.gates.length ≤ b.gates.length + e.gateBound ∧
    ∀ x : Word, (e.compile b).1.evalWire x (e.compile b).2 = e.eval (b.evalWire x)
  | .const v, b, hb, _ =>
      ⟨CBuilder.emit_wellFormed hb rfl, CBuilder.emit_extends _ _, CBuilder.emit_wire_lt _ _,
        by simp [BExpr.compile, BExpr.gateBound, CBuilder.emit], fun _ => by simp [BExpr.compile, BExpr.eval]⟩
  | .wire w, b, hb, hw =>
      ⟨hb, CBuilder.extends_refl b, hw, by simp [BExpr.compile, BExpr.gateBound], fun _ => rfl⟩
  | .not e, b, hb, he => by
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ := compile_spec e hb he; set r1 := e.compile b
      have hwf : (r1.1.emit (.not r1.2)).1.WellFormed := CBuilder.emit_wellFormed wf1 (by simp [SuccGate.valid, lt1])
      refine ⟨hwf, CBuilder.extends_trans (CBuilder.emit_extends _ _) ext1, CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r1.1.gates ++ [_]).length ≤ b.gates.length + (e.gateBound + 1)
        rw [List.length_append, List.length_singleton]; omega
      · change (r1.1.emit (.not r1.2)).1.evalWire x (r1.1.emit (.not r1.2)).2 = !(e.eval (b.evalWire x))
        rw [CBuilder.emit_not, ev1 x]
  | .and e₁ e₂, b, hb, ⟨h₁, h₂⟩ => by
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ := compile_spec e₁ hb h₁; set r1 := e₁.compile b
      obtain ⟨wf2, ext2, lt2, len2, ev2⟩ := compile_spec e₂ wf1 (h₂.mono (CBuilder.extends_len_le ext1))
      set r2 := e₂.compile r1.1
      have lt1_2 : r1.2 < r2.1.gates.length := Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext2)
      have hwf : (r2.1.emit (.and r1.2 r2.2)).1.WellFormed :=
        CBuilder.emit_wellFormed wf2 (by simp [SuccGate.valid, lt1_2, lt2])
      refine ⟨hwf, CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans ext2 ext1),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r2.1.gates ++ [_]).length ≤ b.gates.length + (e₁.gateBound + e₂.gateBound + 1)
        rw [List.length_append, List.length_singleton]; omega
      · change (r2.1.emit (.and r1.2 r2.2)).1.evalWire x (r2.1.emit (.and r1.2 r2.2)).2 =
          (e₁.eval (b.evalWire x) && e₂.eval (b.evalWire x))
        rw [CBuilder.emit_and, CBuilder.extends_eval ext2 x lt1, ev1 x, ev2 x,
          eval_congr (fun w hw => CBuilder.extends_eval ext1 x hw) h₂]
  | .or e₁ e₂, b, hb, ⟨h₁, h₂⟩ => by
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ := compile_spec e₁ hb h₁; set r1 := e₁.compile b
      obtain ⟨wf2, ext2, lt2, len2, ev2⟩ := compile_spec e₂ wf1 (h₂.mono (CBuilder.extends_len_le ext1))
      set r2 := e₂.compile r1.1
      have lt1_2 : r1.2 < r2.1.gates.length := Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext2)
      have hwf : (r2.1.emit (.or r1.2 r2.2)).1.WellFormed :=
        CBuilder.emit_wellFormed wf2 (by simp [SuccGate.valid, lt1_2, lt2])
      refine ⟨hwf, CBuilder.extends_trans (CBuilder.emit_extends _ _) (CBuilder.extends_trans ext2 ext1),
        CBuilder.emit_wire_lt _ _, ?_, fun x => ?_⟩
      · change (r2.1.gates ++ [_]).length ≤ b.gates.length + (e₁.gateBound + e₂.gateBound + 1)
        rw [List.length_append, List.length_singleton]; omega
      · change (r2.1.emit (.or r1.2 r2.2)).1.evalWire x (r2.1.emit (.or r1.2 r2.2)).2 =
          (e₁.eval (b.evalWire x) || e₂.eval (b.evalWire x))
        rw [CBuilder.emit_or, CBuilder.extends_eval ext2 x lt1, ev1 x, ev2 x,
          eval_congr (fun w hw => CBuilder.extends_eval ext1 x hw) h₂]
  | .eqBits us vs, b, hb, ⟨hl, hu, hv⟩ => CBuilder.emitEqBits_spec us vs hl hb hu hv
  | .eqConst ws bits, b, hb, ⟨hl, hw⟩ => CBuilder.emitEqConst_spec ws bits hl hb hw
  | .ltConst ws c, b, hb, hw => emitLtConst_spec ws c hb hw
  | .incEq as bs, b, hb, ⟨hl, ha, hbw⟩ => emitIncEq_spec hl hb ha hbw
  | .tagTriples ws0 ws1 ws2 K ts, b, hb, ⟨h0, h1, h2, w0, w1, w2, hts⟩ =>
      emitTagTriples_spec ws0 ws1 ws2 K h0 h1 h2 ts hb w0 w1 w2 hts
  | .initMatches xws gws m K ps, b, hb, ⟨h0, h1, w0, w1, hps⟩ =>
      emitInitBodyMatches_spec xws gws m K h0 h1 ps hb w0 w1 hps

/-- Compile a list of `BExpr`s sequentially into `CBuilder`. -/
def BExpr.compileList (b : CBuilder) : List BExpr → CBuilder × List Nat
  | [] => (b, []) | e :: es => let (b1, w) := e.compile b; let (b2, ws) := BExpr.compileList b1 es; (b2, w :: ws)

/-- Specification of `BExpr.compileList`. -/
theorem BExpr.compileList_spec : ∀ (es : List BExpr) {b : CBuilder}, b.WellFormed →
    (∀ e ∈ es, e.Valid b.gates.length) →
    (BExpr.compileList b es).1.WellFormed ∧ (BExpr.compileList b es).1.Extends b ∧
    (BExpr.compileList b es).2.length = es.length ∧
    (∀ w ∈ (BExpr.compileList b es).2, w < (BExpr.compileList b es).1.gates.length) ∧
    (BExpr.compileList b es).1.gates.length ≤ b.gates.length + (es.map BExpr.gateBound).sum ∧
    ∀ x : Word, (BExpr.compileList b es).2.map ((BExpr.compileList b es).1.evalWire x) =
      es.map (BExpr.eval (b.evalWire x))
  | [], b, hb, _ =>
      ⟨hb, CBuilder.extends_refl b, rfl, (fun _ h => by cases h), by simp [BExpr.compileList], fun _ => rfl⟩
  | e :: es, b, hb, hes => by
      obtain ⟨wf1, ext1, lt1, len1, ev1⟩ := BExpr.compile_spec e hb (hes e (List.mem_cons_self ..))
      obtain ⟨wf2, ext2, l2, hws2, len2, ev2⟩ := BExpr.compileList_spec es wf1
        (fun e' he' => (hes e' (List.mem_cons_of_mem _ he')).mono (CBuilder.extends_len_le ext1))
      refine ⟨wf2, CBuilder.extends_trans ext2 ext1, by simp [BExpr.compileList, l2], fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le lt1 (CBuilder.extends_len_le ext2)
        · exact hws2 w hw',
        by simp only [BExpr.compileList, List.map_cons, List.sum_cons]; omega, fun x => by
        simp only [BExpr.compileList, List.map_cons]
        rw [CBuilder.extends_eval ext2 x lt1, ev1 x, ev2 x]
        exact congrArg _ (List.map_congr_left fun e' he' =>
          BExpr.eval_congr (fun w hw => CBuilder.extends_eval ext1 x hw) (hes e' (List.mem_cons_of_mem _ he')))⟩

/-- Helper: wire indices emitted by `(CBuilder.empty N).emitInputRange 0 N` are `List.range N`. -/
theorem empty_emitInputRange_wires (N : Nat) : ((CBuilder.empty N).emitInputRange 0 N).2 = List.range N := by
  have hgen : ∀ (k start : Nat) (b : CBuilder),
      (b.emitInputRange start k).2 = (List.range k).map (fun j => b.gates.length + j) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro start b
        simp only [CBuilder.emitInputRange, CBuilder.emit, List.range_succ_eq_map, List.map_cons,
          List.map_map, ih, List.length_append, List.length_singleton, Nat.add_zero]
        exact congrArg _ (List.map_congr_left fun j _ => by dsimp only [Function.comp_def]; omega)
  simpa [CBuilder.empty] using hgen N 0 (CBuilder.empty N)

/-- Evaluation of wire `w < N` in `((CBuilder.empty N).emitInputRange 0 N).1` on `x`. -/
theorem empty_emitInputRange_eval (N : Nat) (x : Word) {w : Nat} (hw : w < N) :
    ((CBuilder.empty N).emitInputRange 0 N).1.evalWire x w = x.getD w false := by
  obtain ⟨_, _, _, _, _, hev⟩ :=
    CBuilder.emitInputRange_spec N 0 (CBuilder.empty_wellFormed N) (by simp [CBuilder.empty])
  have hmap := hev x; rw [empty_emitInputRange_wires] at hmap
  simpa [List.getD_eq_getElem?_getD, hw] using congrArg (fun l => l.getD w false) hmap

/-- Slice of `List.range N` evaluated under `(bitsOfNat N idx).getD · false`. -/
theorem range_slice_map_bitsOfNat (N start len idx : Nat) (hbd : start + len ≤ N) :
    (((List.range N).drop start).take len).map (fun w => (bitsOfNat N idx).getD w false) =
      bitsOfNat len (idx / 2 ^ start) := by
  have hslice : ((List.range N).drop start).take len = (List.range len).map (fun j => start + j) :=
    List.ext_getElem (by simp; omega) fun i h1 h2 => by simp at h1 h2 ⊢
  rw [hslice, List.map_map]; simpa [Function.comp_def] using bitsOfNat_slice N start len idx hbd

/-- Build a `MultiSuccCircuit` of `N` inputs by compiling a list of `BExpr`s over wires `0..N-1`. -/
def mkMultiBExpr (N : Nat) (es : List BExpr) : MultiSuccCircuit :=
  let r := BExpr.compileList ((CBuilder.empty N).emitInputRange 0 N).1 es
  r.1.toMultiCircuit r.2

/-- Master specification of `mkMultiBExpr`. -/
theorem mkMultiBExpr_spec (N : Nat) (es : List BExpr) (hval : ∀ e ∈ es, e.Valid N) :
    (mkMultiBExpr N es).WellFormed ∧ (mkMultiBExpr N es).numInputs = N ∧
    (mkMultiBExpr N es).outWires.length = es.length ∧
    (mkMultiBExpr N es).size ≤ N + (es.map BExpr.gateBound).sum ∧
    ∀ x : Word, evalMulti (mkMultiBExpr N es) x = es.map (BExpr.eval (fun w => x.getD w false)) := by
  obtain ⟨wf0, ext0, _, _, len0, _⟩ :=
    CBuilder.emitInputRange_spec N 0 (CBuilder.empty_wellFormed N) (by simp [CBuilder.empty])
  set b0 := ((CBuilder.empty N).emitInputRange 0 N).1
  have hlen0 : b0.gates.length = N := by simpa [CBuilder.empty, b0] using len0
  obtain ⟨wf1, ext1, len1, lt1, sz1, ev1⟩ :=
    BExpr.compileList_spec es wf0 fun e he => by rw [hlen0]; exact hval e he
  refine ⟨CBuilder.toMultiCircuit_wellFormed wf1 lt1,
    by change (BExpr.compileList b0 es).1.numInputs = N; rw [ext1.1, ext0.1]; rfl, len1,
    by change (BExpr.compileList b0 es).1.gates.length ≤ _; omega, fun x => ?_⟩
  change (BExpr.compileList b0 es).2.map ((BExpr.compileList b0 es).1.evalWire x) = _
  rw [ev1 x]
  exact List.map_congr_left fun e he => BExpr.eval_congr (fun w hw => empty_emitInputRange_eval N x hw) (hval e he)

/-- Build a 1-output `SuccCircuit` of `N` inputs by compiling a `BExpr` over wires `0..N-1`. -/
def mkSuccBExpr (N : Nat) (e : BExpr) : SuccCircuit :=
  let r := e.compile ((CBuilder.empty N).emitInputRange 0 N).1
  r.1.toCircuit r.2

/-- Master specification of `mkSuccBExpr`. -/
theorem mkSuccBExpr_spec (N : Nat) (e : BExpr) (hval : e.Valid N) :
    (mkSuccBExpr N e).WellFormed ∧ (mkSuccBExpr N e).numInputs = N ∧
    (mkSuccBExpr N e).size ≤ N + e.gateBound ∧
    ∀ x : Word, evalSuccCircuit (mkSuccBExpr N e) x = e.eval (fun w => x.getD w false) := by
  obtain ⟨wf0, ext0, _, _, len0, _⟩ :=
    CBuilder.emitInputRange_spec N 0 (CBuilder.empty_wellFormed N) (by simp [CBuilder.empty])
  set b0 := ((CBuilder.empty N).emitInputRange 0 N).1
  have hlen0 : b0.gates.length = N := by simpa [CBuilder.empty, b0] using len0
  obtain ⟨wf1, ext1, lt1, sz1, ev1⟩ := BExpr.compile_spec e wf0 (by rw [hlen0]; exact hval)
  refine ⟨CBuilder.toCircuit_wellFormed wf1 lt1,
    by change (e.compile b0).1.numInputs = N; rw [ext1.1, ext0.1]; rfl,
    by change (e.compile b0).1.gates.length ≤ _; omega, fun x => ?_⟩
  change (e.compile b0).1.evalWire x (e.compile b0).2 = _
  rw [ev1 x]; exact BExpr.eval_congr (fun w hw => empty_emitInputRange_eval N x hw) hval

private theorem py86_mem_slice_lt {N a b w : Nat} (hw : w ∈ ((List.range N).drop a).take b) : w < N :=
  List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take hw))
private theorem py86_slice_getD {N a b j : Nat} (hj : j < b) (hab : a + b ≤ N) :
    (((List.range N).drop a).take b).getD j 0 = a + j := by
  have hlt : j < (((List.range N).drop a).take b).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp
private theorem py86_gb_andAll : ∀ es : List BExpr,
    (BExpr.andAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl | e :: es => by simp [BExpr.andAll, BExpr.gateBound, py86_gb_andAll es]; omega
private theorem py86_gb_orAll : ∀ es : List BExpr,
    (BExpr.orAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl | e :: es => by simp [BExpr.orAll, BExpr.gateBound, py86_gb_orAll es]; omega
private theorem py86_gb_eqExprs (M : Nat) : ∀ (as bs : List BExpr), as.length = bs.length →
    (∀ e ∈ as, e.gateBound ≤ M) → (∀ e ∈ bs, e.gateBound ≤ M) →
    (BExpr.eqExprs as bs).gateBound ≤ as.length * (4 * M + 7) + 1
  | [], [], _, _, _ => by simp [BExpr.eqExprs, BExpr.gateBound]
  | a :: as, b :: bs, hl, ha, hb => by
      have h1 := ha a (List.mem_cons_self ..); have h2 := hb b (List.mem_cons_self ..)
      have ih := py86_gb_eqExprs M as bs (by simpa using hl)
        (fun e he => ha e (List.mem_cons_of_mem _ he)) (fun e he => hb e (List.mem_cons_of_mem _ he))
      simp only [BExpr.eqExprs, BExpr.iff, BExpr.xor, BExpr.gateBound, List.length_cons, Nat.succ_mul]
      linarith
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
private theorem py86_sum_map_le {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h a (List.mem_cons_self ..); have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); omega

/-- Directed Stockmeyer 3-colorability fixed-edge predicate as a `BExpr`. -/
def col3FixedDirExpr (w : Nat) (t1 p1 t2 p2 : List Nat) : BExpr :=
  let c1 := BExpr.andAll [.eqNat t1 3 0, .eqNat t2 3 0, .ltConst p1 3, .ltConst p2 3, .not (.eqBits p1 p2)]
  let p1Ltm := .eqConst (p1.drop w) (List.replicate (2 * w + 1) false)
  let p2Ltm := .eqConst (p2.drop w) (List.replicate (2 * w + 1) false)
  let p1Lt3w := .eqConst (p1.drop (3 * w)) [false]
  let c2 := BExpr.andAll [.eqNat t1 3 1, p1Ltm, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 2]
  let c3 := BExpr.andAll [.eqNat t1 3 1, .eqNat t2 3 1, p1Ltm, p2Ltm,
    .eqBits (p1.drop 1) (p2.drop 1), BExpr.xor (.wire (p1.getD 0 0)) (.wire (p2.getD 0 0))]
  let gAll := BExpr.orAll [
    .and (.eqNat t1 3 2) (.or (.eqNat t2 3 3) (.eqNat t2 3 4)),
    .and (.eqNat t1 3 3) (.eqNat t2 3 4),
    .and (.eqNat t1 3 4) (.eqNat t2 3 5),
    .and (.eqNat t1 3 5) (.eqNat t2 3 6)]
  let c4 := BExpr.andAll [.eqBits p1 p2, p1Lt3w, gAll]
  let c5 := .and p1Lt3w (.or
    (BExpr.andAll [.eqNat t1 3 4, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 2])
    (BExpr.andAll [.eqNat t1 3 5, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 0]))
  let aAll := BExpr.orAll [
    .and (.eqNat t1 3 2) (.eqBits (p2.take w) (p1.take w)),
    .and (.eqNat t1 3 3) (.eqBits (p2.take w) ((p1.drop w).take w)),
    .and (.eqNat t1 3 6) (.eqBits (p2.take w) ((p1.drop (2 * w)).take w))]
  let c6 := BExpr.andAll [p1Lt3w, .eqNat t2 3 1, p2Ltm, aAll]
  BExpr.orAll [c1, c2, c3, c4, c5, c6]

/-- Directed Stockmeyer 3-colorability variable-edge predicate as a `BExpr`. -/
def col3VarDirExpr (w : Nat) (t1 p1 t2 p2 : List Nat) : BExpr :=
  BExpr.andAll [.eqConst (p1.drop (3 * w)) [false], .eqNat t1 3 6, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 0]

/-- Concrete `MultiSuccCircuit` computing `col3AddrFn` for `3SAT` table bit-width `n`. -/
def col3AddrCircuit (n : Nat) : MultiSuccCircuit :=
  if isSat3Width n then
    let w := n / 3; let k := col3VertBits w; let inp := List.range (2 * k)
    let tu := inp.take 3; let pu := (inp.drop 3).take (3 * w + 1)
    let tv := (inp.drop k).take 3; let pv := (inp.drop (k + 3)).take (3 * w + 1)
    let s1 := BExpr.andAll [.eqNat tu 3 6, .eqNat tv 3 0, .eqNat pv (3 * w + 1) 0]
    let s2 := BExpr.andAll [.eqNat tv 3 6, .eqNat tu 3 0, .eqNat pu (3 * w + 1) 0]
    mkMultiBExpr (2 * k) ((List.range (3 * w)).map fun j =>
      BExpr.ite s1 (.wire (pu.getD j 0)) (BExpr.ite s2 (.wire (pv.getD j 0)) (.const false)))
  else dummyMultiCircuit n

/-- Concrete `MultiSuccCircuit` computing the 2-bit projection mode for `col3EdgeKind`. -/
def col3ModeCircuit (n : Nat) : MultiSuccCircuit :=
  if isSat3Width n then
    let w := n / 3; let k := col3VertBits w; let inp := List.range (2 * k)
    let tu := inp.take 3; let pu := (inp.drop 3).take (3 * w + 1)
    let tv := (inp.drop k).take 3; let pv := (inp.drop (k + 3)).take (3 * w + 1)
    let isF := BExpr.or (col3FixedDirExpr w tu pu tv pv) (col3FixedDirExpr w tv pv tu pu)
    let isV := BExpr.or (col3VarDirExpr w tu pu tv pv) (col3VarDirExpr w tv pv tu pu)
    mkMultiBExpr (2 * k) [.and (.not isF) isV, isF]
  else dummyMultiCircuit 2

/-- Concrete `MultiSuccCircuit` computing `indSetAddrFn` for `3SAT` table bit-width `n`. -/
def indSetAddrCircuit (n : Nat) : MultiSuccCircuit :=
  if isSat3Width n then
    let w := n / 3; let k := indSetVertBits w
    mkMultiBExpr (2 * k) ((List.range (3 * w)).map fun j => .wire (3 + j))
  else dummyMultiCircuit n

/-- Concrete `MultiSuccCircuit` computing the 2-bit projection mode for `indSetEdgeKind`. -/
def indSetModeCircuit (n : Nat) : MultiSuccCircuit :=
  if isSat3Width n then
    let w := n / 3; let k := indSetVertBits w; let inp := List.range (2 * k)
    let ru := inp.take 3; let cu := (inp.drop 3).take (3 * w)
    let rv := (inp.drop k).take 3; let cv := (inp.drop (k + 3)).take (3 * w)
    let cEq := BExpr.eqBits cu cv
    let fClique := BExpr.andAll [cEq, .not (.eqBits ru rv),
      BExpr.iff (.wire (ru.getD 2 0)) (.wire (rv.getD 2 0))]
    let litExpr (rSlice cSlice : List Nat) (j : Nat) : BExpr :=
      BExpr.ite (.eqNat rSlice 3 0) (.wire (cSlice.getD j 0))
        (BExpr.ite (.eqNat rSlice 3 1) (.wire (cSlice.getD (w + j) 0))
          (.wire (cSlice.getD (2 * w + j) 0)))
    let luDiv := (List.range (w - 1)).map fun j => litExpr ru cu (j + 1)
    let lvDiv := (List.range (w - 1)).map fun j => litExpr rv cv (j + 1)
    let fComp := BExpr.andAll [.ltConst ru 3, .ltConst rv 3,
      BExpr.eqExprs luDiv lvDiv, BExpr.xor (litExpr ru cu 0) (litExpr rv cv 0)]
    let isF := BExpr.or fClique fComp
    let isV := BExpr.and cEq (.or (.and (.eqNat ru 3 3) (.wire (rv.getD 2 0)))
      (.and (.eqNat rv 3 3) (.wire (ru.getD 2 0))))
    mkMultiBExpr (2 * k) [.and (.not isF) isV, isF]
  else dummyMultiCircuit 2

/-- Pure Boolean helper matching the directed fixed-edge predicate inside `col3EdgeKind`. -/
private def col3FixedDirBool (w t1 p1 t2 p2 : Nat) : Bool :=
  (t1 == 0 && t2 == 0 && p1 < 3 && p2 < 3 && p1 != p2) ||
  (t1 == 1 && p1 < 2 ^ w && t2 == 0 && p2 == 2) ||
  (t1 == 1 && t2 == 1 && p1 < 2 ^ w && p2 < 2 ^ w && p1 / 2 == p2 / 2 && p1 % 2 != p2 % 2) ||
  (p1 == p2 && p1 < 2 ^ (3 * w) &&
    ((t1 == 2 && (t2 == 3 || t2 == 4)) || (t1 == 3 && t2 == 4) ||
     (t1 == 4 && t2 == 5) || (t1 == 5 && t2 == 6))) ||
  (p1 < 2 ^ (3 * w) && ((t1 == 4 && t2 == 0 && p2 == 2) || (t1 == 5 && t2 == 0 && p2 == 0))) ||
  (p1 < 2 ^ (3 * w) && t2 == 1 && p2 < 2 ^ w &&
    let (l0, l1, l2) := decodeClauseTriple w p1
    (t1 == 2 && p2 == l0) || (t1 == 3 && p2 == l1) || (t1 == 6 && p2 == l2))

/-- Exact evaluation of `col3FixedDirExpr` against `col3FixedDirBool`. -/
private theorem col3FixedDirExpr_eval {w : Nat} (hw : 1 ≤ w)
    (val : Nat → Bool) {t1 p1 t2 p2 : List Nat} {tu pu tv pv : Nat}
    (ht1 : t1.map val = bitsOfNat 3 tu) (hp1 : p1.map val = bitsOfNat (3 * w + 1) pu)
    (ht2 : t2.map val = bitsOfNat 3 tv) (hp2 : p2.map val = bitsOfNat (3 * w + 1) pv)
    (htu : tu < 8) (hpu : pu < 2 ^ (3 * w + 1)) (htv : tv < 8) (hpv : pv < 2 ^ (3 * w + 1)) :
    (col3FixedDirExpr w t1 p1 t2 p2).eval val = col3FixedDirBool w tu pu tv pv := by
  have ht1L : t1.length = 3 := by have := congrArg List.length ht1; simpa using this
  have hp1L : p1.length = 3 * w + 1 := by have := congrArg List.length hp1; simpa using this
  have ht2L : t2.length = 3 := by have := congrArg List.length ht2; simpa using this
  have hp2L : p2.length = 3 * w + 1 := by have := congrArg List.length hp2; simpa using this
  have h2lt : 2 < 2 ^ (3 * w + 1) :=
    Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
  have hT1 (c : Nat) (hc : c < 8) : (BExpr.eqNat t1 3 c).eval val = (tu == c) := by
    rw [BExpr.eval_eqNat val ht1L (by omega), ht1, natOfBits_bitsOfNat_of_lt htu]
  have hT2 (c : Nat) (hc : c < 8) : (BExpr.eqNat t2 3 c).eval val = (tv == c) := by
    rw [BExpr.eval_eqNat val ht2L (by omega), ht2, natOfBits_bitsOfNat_of_lt htv]
  have hP2 (c : Nat) (hc : c < 2 ^ (3 * w + 1)) : (BExpr.eqNat p2 (3 * w + 1) c).eval val = (pv == c) := by
    rw [BExpr.eval_eqNat val hp2L hc, hp2, natOfBits_bitsOfNat_of_lt hpv]
  have heqP : (BExpr.eqBits p1 p2).eval val = (pu == pv) := by
    simp only [BExpr.eval, hp1, hp2]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => by have := congrArg natOfBits h; rwa [natOfBits_bitsOfNat_of_lt hpu,
      natOfBits_bitsOfNat_of_lt hpv] at this, fun h => by rw [h]⟩
  have hp1m : (BExpr.eqConst (p1.drop w) (List.replicate (2 * w + 1) false)).eval val = decide (pu < 2 ^ w) := by
    change decide ((p1.drop w).map val = _) = _; rw [List.map_drop, hp1]
    simpa [show 3 * w + 1 - w = 2 * w + 1 by omega] using bitsOfNat_drop_eq_false_iff (3 * w + 1) w pu (by omega) hpu
  have hp2m : (BExpr.eqConst (p2.drop w) (List.replicate (2 * w + 1) false)).eval val = decide (pv < 2 ^ w) := by
    change decide ((p2.drop w).map val = _) = _; rw [List.map_drop, hp2]
    simpa [show 3 * w + 1 - w = 2 * w + 1 by omega] using bitsOfNat_drop_eq_false_iff (3 * w + 1) w pv (by omega) hpv
  have hp1_3w : (BExpr.eqConst (p1.drop (3 * w)) [false]).eval val = decide (pu < 2 ^ (3 * w)) := by
    change decide ((p1.drop (3 * w)).map val = _) = _; rw [List.map_drop, hp1]
    simpa [show 3 * w + 1 - 3 * w = 1 by omega] using bitsOfNat_drop_eq_false_iff (3 * w + 1) (3 * w) pu (by omega) hpu
  have hdiv : (BExpr.eqBits (p1.drop 1) (p2.drop 1)).eval val = (pu / 2 == pv / 2) := by
    change decide ((p1.drop 1).map val = (p2.drop 1).map val) = _
    rw [List.map_drop, List.map_drop, hp1, hp2, bitsOfNat_drop (3 * w + 1) 1 _ (by omega),
      bitsOfNat_drop (3 * w + 1) 1 _ (by omega), show 3 * w + 1 - 1 = 3 * w by omega, Nat.pow_one]
    have hq1 : pu / 2 < 2 ^ (3 * w) := by rw [Nat.pow_succ] at hpu; omega
    have hq2 : pv / 2 < 2 ^ (3 * w) := by rw [Nat.pow_succ] at hpv; omega
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => by have := congrArg natOfBits h; rwa [natOfBits_bitsOfNat_of_lt hq1,
      natOfBits_bitsOfNat_of_lt hq2] at this, fun h => by rw [h]⟩
  have hbit0 (l : List Nat) (v : Nat) (hl : l.map val = bitsOfNat (3 * w + 1) v) :
      val (l.getD 0 0) = (v % 2 == 1) := by
    have hlen : 0 < l.length := by have := congrArg List.length hl; simp at this; omega
    have h0 := congrArg (fun xs => xs.getD 0 false) hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlen, Option.map_some] at h0 ⊢
    rw [h0]; simpa [List.getD_eq_getElem?_getD, bitsOfNat_length] using
      bitsOfNat_getD_of_lt (w := 3 * w + 1) (i := v) (k := 0) (by omega)
  have hmod : (BExpr.xor (.wire (p1.getD 0 0)) (.wire (p2.getD 0 0))).eval val = (pu % 2 != pv % 2) := by
    simp only [BExpr.eval_xor, BExpr.eval, hbit0 p1 pu hp1, hbit0 p2 pv hp2]
    rcases (show pu % 2 = 0 ∨ pu % 2 = 1 by omega) with h1 | h1 <;>
    rcases (show pv % 2 = 0 ∨ pv % 2 = 1 by omega) with h2 | h2 <;> simp [h1, h2]
  have hlitEq (shift : Nat) (hsh : shift + w ≤ 3 * w + 1) (hvlt : pv < 2 ^ w) :
      (BExpr.eqBits (p2.take w) ((p1.drop shift).take w)).eval val = (pv == (pu / 2 ^ shift) % 2 ^ w) := by
    change decide ((p2.take w).map val = ((p1.drop shift).take w).map val) = _
    rw [List.map_take, List.map_take, List.map_drop, hp1, hp2, bitsOfNat_take (3 * w + 1) w pv (by omega),
      bitsOfNat_drop (3 * w + 1) shift pu (by omega), bitsOfNat_take (3 * w + 1 - shift) w _ (by omega)]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => by have := congrArg natOfBits h; rwa [natOfBits_bitsOfNat_of_lt hvlt,
      natOfBits_bitsOfNat] at this, fun h => by rw [h, bitsOfNat_mod]⟩
  have h1 : (BExpr.andAll [.eqNat t1 3 0, .eqNat t2 3 0, .ltConst p1 3, .ltConst p2 3,
      .not (.eqBits p1 p2)]).eval val = (tu == 0 && tv == 0 && pu < 3 && pv < 3 && pu != pv) := by
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, hT1 0 (by decide),
      hT2 0 (by decide), BExpr.eval, hp1, hp2, natOfBits_bitsOfNat_of_lt hpu,
      natOfBits_bitsOfNat_of_lt hpv, show decide (bitsOfNat (3 * w + 1) pu = bitsOfNat (3 * w + 1) pv) =
        (pu == pv) by simpa [BExpr.eval, hp1, hp2] using heqP]
    simp [bne, Bool.and_assoc]
  have h2 : (BExpr.andAll [.eqNat t1 3 1, .eqConst (p1.drop w) (List.replicate (2 * w + 1) false),
      .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 2]).eval val = (tu == 1 && pu < 2 ^ w && tv == 0 && pv == 2) := by
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, hT1 1 (by decide),
      hT2 0 (by decide), hP2 2 h2lt, hp1m, Bool.and_assoc]
  have h3 : (BExpr.andAll [.eqNat t1 3 1, .eqNat t2 3 1,
      .eqConst (p1.drop w) (List.replicate (2 * w + 1) false),
      .eqConst (p2.drop w) (List.replicate (2 * w + 1) false),
      .eqBits (p1.drop 1) (p2.drop 1),
      BExpr.xor (.wire (p1.getD 0 0)) (.wire (p2.getD 0 0))]).eval val =
      (tu == 1 && tv == 1 && pu < 2 ^ w && pv < 2 ^ w && pu / 2 == pv / 2 && pu % 2 != pv % 2) := by
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, hT1 1 (by decide),
      hT2 1 (by decide), hp1m, hp2m, hdiv, hmod, Bool.and_assoc]
  have h4 : (BExpr.andAll [.eqBits p1 p2, .eqConst (p1.drop (3 * w)) [false], BExpr.orAll [
      .and (.eqNat t1 3 2) (.or (.eqNat t2 3 3) (.eqNat t2 3 4)), .and (.eqNat t1 3 3) (.eqNat t2 3 4),
      .and (.eqNat t1 3 4) (.eqNat t2 3 5), .and (.eqNat t1 3 5) (.eqNat t2 3 6)]]).eval val =
      (pu == pv && pu < 2 ^ (3 * w) && ((tu == 2 && (tv == 3 || tv == 4)) ||
        (tu == 3 && tv == 4) || (tu == 4 && tv == 5) || (tu == 5 && tv == 6))) := by
    simp only [BExpr.eval_andAll, BExpr.eval_orAll, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.and_true, Bool.or_false]
    rw [heqP, hp1_3w]
    simp only [BExpr.eval, hT1 2 (by decide), hT1 3 (by decide), hT1 4 (by decide), hT1 5 (by decide),
      hT2 3 (by decide), hT2 4 (by decide), hT2 5 (by decide), hT2 6 (by decide),
      Bool.and_assoc, Bool.or_assoc]
  have h5 : (BExpr.and (.eqConst (p1.drop (3 * w)) [false]) (.or
      (BExpr.andAll [.eqNat t1 3 4, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 2])
      (BExpr.andAll [.eqNat t1 3 5, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 0]))).eval val =
      (pu < 2 ^ (3 * w) && ((tu == 4 && tv == 0 && pv == 2) || (tu == 5 && tv == 0 && pv == 0))) := by
    change (BExpr.eval val (.eqConst (p1.drop (3 * w)) [false]) &&
      ((BExpr.andAll [.eqNat t1 3 4, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 2]).eval val ||
       (BExpr.andAll [.eqNat t1 3 5, .eqNat t2 3 0, .eqNat p2 (3 * w + 1) 0]).eval val)) = _
    rw [hp1_3w]
    simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true,
      hT1 4 (by decide), hT1 5 (by decide), hT2 0 (by decide), hP2 2 h2lt, hP2 0 (Nat.two_pow_pos _),
      Bool.and_assoc]
  have h6 : (BExpr.andAll [.eqConst (p1.drop (3 * w)) [false], .eqNat t2 3 1,
      .eqConst (p2.drop w) (List.replicate (2 * w + 1) false), BExpr.orAll [
        .and (.eqNat t1 3 2) (.eqBits (p2.take w) (p1.take w)),
        .and (.eqNat t1 3 3) (.eqBits (p2.take w) ((p1.drop w).take w)),
        .and (.eqNat t1 3 6) (.eqBits (p2.take w) ((p1.drop (2 * w)).take w))]]).eval val =
      (pu < 2 ^ (3 * w) && tv == 1 && pv < 2 ^ w &&
        let (l0, l1, l2) := decodeClauseTriple w pu
        (tu == 2 && pv == l0) || (tu == 3 && pv == l1) || (tu == 6 && pv == l2)) := by
    simp only [BExpr.eval_andAll, BExpr.eval_orAll, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.and_true, Bool.or_false]
    rw [hp1_3w, hT2 1 (by decide), hp2m]
    by_cases hpvw : pv < 2 ^ w
    · have hl0 := hlitEq 0 (by omega) hpvw
      have hl1 := hlitEq w (by omega) hpvw
      have hl2 := hlitEq (2 * w) (by omega) hpvw
      have hpow2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [show 2 * w = w + w by omega, Nat.pow_add]
      rw [hpow2w, ← Nat.div_div_eq_div_mul] at hl2
      simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at hl0
      change (decide (pu < 2 ^ (3 * w)) && ((tv == 1) && (decide (pv < 2 ^ w) &&
        (((BExpr.eqNat t1 3 2).eval val && (BExpr.eqBits (p2.take w) (p1.take w)).eval val) ||
         (((BExpr.eqNat t1 3 3).eval val && (BExpr.eqBits (p2.take w) ((p1.drop w).take w)).eval val) ||
          ((BExpr.eqNat t1 3 6).eval val && (BExpr.eqBits (p2.take w) ((p1.drop (2 * w)).take w)).eval val)))))) = _
      rw [hT1 2 (by decide), hT1 3 (by decide), hT1 6 (by decide), hl0, hl1, hl2]
      simp [decodeClauseTriple, hpvw, Bool.and_assoc, Bool.or_assoc]
    · simp [hpvw]
  unfold col3FixedDirExpr col3FixedDirBool
  simp only [BExpr.eval_orAll, List.any_cons, List.any_nil, Bool.or_false, h1, h2, h3, h4, h5, h6,
    Bool.or_assoc]

/-- Exact specification of `col3AddrCircuit` and `col3ModeCircuit` for every width `n`. -/
theorem col3_circuits_spec (n : Nat) :
    (col3AddrCircuit n).WellFormed ∧ (col3ModeCircuit n).WellFormed ∧
    (col3AddrCircuit n).numInputs = (col3ModeCircuit n).numInputs ∧
    (col3AddrCircuit n).outWires.length = n ∧
    (col3AddrCircuit n).size + (col3ModeCircuit n).size ≤ 500 * (n + 1) ^ 2 ∧
    (col3AddrCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 ∧
    ∀ x : Word, x.length = 2 ^ n →
      sat3Lang x = col3Lang (projEval (col3AddrCircuit n) (col3ModeCircuit n) x) := by
  by_cases hW : isSat3Width n = true
  · have h3n : 3 ≤ n ∧ n % 3 = 0 := by
      unfold isSat3Width at hW; simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hW
    set w := n / 3; have hw1 : 1 ≤ w := by dsimp only [w]; omega
    have h3w : 3 * w = n := by dsimp only [w]; omega
    set k := col3VertBits w; have hk_eq : k = 3 * w + 4 := rfl
    set inp := List.range (2 * k)
    set tu := inp.take 3; set pu := (inp.drop 3).take (3 * w + 1)
    set tv := (inp.drop k).take 3; set pv := (inp.drop (k + 3)).take (3 * w + 1)
    have htuL : tu.length = 3 := by simp [tu, inp]; omega
    have hpuL : pu.length = 3 * w + 1 := by simp [pu, inp]; omega
    have htvL : tv.length = 3 := by simp [tv, inp]; omega
    have hpvL : pv.length = 3 * w + 1 := by simp [pv, inp]; omega
    have htuLt : ∀ z ∈ tu, z < 2 * k := fun z hz => py86_mem_slice_lt (a := 0) (b := 3) (by simpa [tu, inp] using hz)
    have hpuLt : ∀ z ∈ pu, z < 2 * k := fun z hz => py86_mem_slice_lt (a := 3) (b := 3 * w + 1) hz
    have htvLt : ∀ z ∈ tv, z < 2 * k := fun z hz => py86_mem_slice_lt (a := k) (b := 3) hz
    have hpvLt : ∀ z ∈ pv, z < 2 * k := fun z hz => py86_mem_slice_lt (a := k + 3) (b := 3 * w + 1) hz
    have hpuG (j : Nat) (hj : j < 3 * w + 1) : pu.getD j 0 = 3 + j := py86_slice_getD hj (by omega)
    have hpvG (j : Nat) (hj : j < 3 * w + 1) : pv.getD j 0 = k + 3 + j := py86_slice_getD hj (by omega)
    set s1 := BExpr.andAll [.eqNat tu 3 6, .eqNat tv 3 0, .eqNat pv (3 * w + 1) 0]
    set s2 := BExpr.andAll [.eqNat tv 3 6, .eqNat tu 3 0, .eqNat pu (3 * w + 1) 0]
    set aOuts := (List.range (3 * w)).map fun j =>
      BExpr.ite s1 (.wire (pu.getD j 0)) (BExpr.ite s2 (.wire (pv.getD j 0)) (.const false))
    have haVal : ∀ e ∈ aOuts, e.Valid (2 * k) := fun e he => by
      simp only [aOuts, List.mem_map, List.mem_range] at he; rcases he with ⟨j, hj, rfl⟩
      simp only [BExpr.valid_ite_iff, s1, s2, BExpr.valid_andAll_iff, List.mem_cons, List.not_mem_nil,
        or_false, BExpr.Valid, BExpr.valid_eqNat_iff, htuL, htvL, hpuL, hpvL, hpuG j (by omega),
        hpvG j (by omega), forall_eq_or_imp, forall_eq, true_and, and_self, and_true]
      exact ⟨⟨htuLt, htvLt, hpvLt⟩, by omega, ⟨htvLt, htuLt, hpuLt⟩, by omega⟩
    have hFV (t1 p1 t2 p2 : List Nat) (ht1 : t1.length = 3) (hp1 : p1.length = 3 * w + 1)
        (ht2 : t2.length = 3) (hp2 : p2.length = 3 * w + 1)
        (lt1 : ∀ z ∈ t1, z < 2 * k) (lp1 : ∀ z ∈ p1, z < 2 * k)
        (lt2 : ∀ z ∈ t2, z < 2 * k) (lp2 : ∀ z ∈ p2, z < 2 * k)
        (hp10 : p1.getD 0 0 < 2 * k) (hp20 : p2.getD 0 0 < 2 * k) :
        (col3FixedDirExpr w t1 p1 t2 p2).Valid (2 * k) ∧ (col3VarDirExpr w t1 p1 t2 p2).Valid (2 * k) ∧
        (col3FixedDirExpr w t1 p1 t2 p2).gateBound ≤ 160 * w + 280 ∧
        (col3VarDirExpr w t1 p1 t2 p2).gateBound ≤ 10 * w + 30 := by
      have hdL (l : List Nat) (d : Nat) (hl : ∀ z ∈ l, z < 2 * k) : ∀ z ∈ l.drop d, z < 2 * k :=
        fun z hz => hl z (List.mem_of_mem_drop hz)
      have htL (l : List Nat) (d : Nat) (hl : ∀ z ∈ l, z < 2 * k) : ∀ z ∈ l.take d, z < 2 * k :=
        fun z hz => hl z (List.mem_of_mem_take hz)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [col3FixedDirExpr, BExpr.valid_orAll_iff, BExpr.valid_andAll_iff, BExpr.valid_eqNat_iff,
          BExpr.valid_xor_iff, BExpr.Valid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.length_drop, List.length_take, List.length_replicate, List.length_singleton,
          ht1, ht2, hp1, hp2, hp10, hp20, true_and, and_true, and_self]
        repeat (first | constructor | exact lt1 | exact lt2 | exact lp1 | exact lp2 |
          exact hdL _ _ lp1 | exact hdL _ _ lp2 | exact htL _ _ lp1 | exact htL _ _ lp2 |
          exact htL _ _ (hdL _ _ lp1) | omega)
      · simp only [col3VarDirExpr, BExpr.valid_andAll_iff, BExpr.valid_eqNat_iff, BExpr.Valid,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_drop,
          List.length_singleton, ht1, ht2, hp1, hp2, true_and, and_true]
        exact ⟨⟨by omega, hdL p1 (3 * w) lp1⟩, lt1, lt2, lp2⟩
      · simp only [col3FixedDirExpr, py86_gb_orAll, py86_gb_andAll, BExpr.xor, BExpr.gateBound, BExpr.eqNat,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          List.length_drop, List.length_take, ht1, ht2, hp1, hp2]; omega
      · simp only [col3VarDirExpr, py86_gb_andAll, BExpr.gateBound, BExpr.eqNat, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          List.length_drop, ht1, ht2, hp1, hp2]; omega
    obtain ⟨hF1, hV1, hFb1, hVb1⟩ := hFV tu pu tv pv htuL hpuL htvL hpvL htuLt hpuLt htvLt hpvLt
      (by rw [hpuG 0 (by omega)]; omega) (by rw [hpvG 0 (by omega)]; omega)
    obtain ⟨hF2, hV2, hFb2, hVb2⟩ := hFV tv pv tu pu htvL hpvL htuL hpuL htvLt hpvLt htuLt hpuLt
      (by rw [hpvG 0 (by omega)]; omega) (by rw [hpuG 0 (by omega)]; omega)
    set isF := BExpr.or (col3FixedDirExpr w tu pu tv pv) (col3FixedDirExpr w tv pv tu pu)
    set isV := BExpr.or (col3VarDirExpr w tu pu tv pv) (col3VarDirExpr w tv pv tu pu)
    set mOuts : List BExpr := [.and (.not isF) isV, isF]
    have hmVal : ∀ e ∈ mOuts, e.Valid (2 * k) := fun e he => by
      simp only [mOuts, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨⟨hF1, hF2⟩, ⟨hV1, hV2⟩⟩
      · exact ⟨hF1, hF2⟩
    obtain ⟨wfA, niA, outA, szA, evA⟩ := mkMultiBExpr_spec (2 * k) aOuts haVal
    obtain ⟨wfM, niM, _, szM, evM⟩ := mkMultiBExpr_spec (2 * k) mOuts hmVal
    have hAeq : col3AddrCircuit n = mkMultiBExpr (2 * k) aOuts := by
      unfold col3AddrCircuit; simp only [hW, ↓reduceIte]; rfl
    have hMeq : col3ModeCircuit n = mkMultiBExpr (2 * k) mOuts := by
      unfold col3ModeCircuit; simp only [hW, ↓reduceIte]; rfl
    rw [hAeq, hMeq]
    refine ⟨wfA, wfM, by rw [niA, niM], by rw [outA]; simp [aOuts, h3w], ?_,
      by rw [niA]; dsimp only [k, col3VertBits]; nlinarith, fun x hx => ?_⟩
    · have hAsum := py86_sum_map_le aOuts BExpr.gateBound (30 * w + 120) fun e he => by
        simp only [aOuts, List.mem_map, List.mem_range] at he; rcases he with ⟨j, _, rfl⟩
        simp only [BExpr.ite, s1, s2, BExpr.gateBound, py86_gb_andAll, BExpr.eqNat,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil, htuL, htvL, hpuL, hpvL]; omega
      simp only [aOuts, List.length_map, List.length_range] at hAsum
      have hMsum : (mOuts.map BExpr.gateBound).sum ≤ 700 * w + 1300 := by
        simp only [mOuts, isF, isV, BExpr.gateBound, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]; omega
      have : n = 3 * w := h3w.symm; dsimp only [k, col3VertBits] at szA szM ⊢; nlinarith
    · have hx' : x.length = 2 ^ (3 * w) := by rw [h3w]; exact hx
      rw [col3_projection_correct hw1 hx']
      apply congrArg col3Lang
      unfold projEval; rw [niA]; apply List.map_congr_left; intro idx hidx; rw [List.mem_range] at hidx
      have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [show 2 * k = k + k by omega, Nat.pow_add]
      set u := idx % 2 ^ k; set v := idx / 2 ^ k
      have htu8 : u % 8 < 8 := Nat.mod_lt u (by decide)
      have htv8 : v % 8 < 8 := Nat.mod_lt v (by decide)
      have hk8 : 2 ^ k = 8 * 2 ^ (3 * w + 1) := by
        dsimp only [k, col3VertBits]; rw [show 3 * w + 4 = 3 + (3 * w + 1) by omega, Nat.pow_add]
      have hpu2 : u / 8 < 2 ^ (3 * w + 1) := by have := Nat.mod_lt idx (Nat.two_pow_pos k); omega
      have hpv2 : v / 8 < 2 ^ (3 * w + 1) := by
        have : v < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← hpow2k]; exact hidx
        omega
      set val : Nat → Bool := fun z => (bitsOfNat (2 * k) idx).getD z false
      have htu_m : tu.map val = bitsOfNat 3 (u % 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) 0 3 idx (by omega)
        simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
        rw [show tu = (List.range (2 * k)).take 3 from rfl, h, ← bitsOfNat_mod 3 idx, show 2 ^ 3 = 8 by decide,
          show u % 8 = idx % 8 from Nat.mod_mod_of_dvd idx ⟨2 ^ (3 * w + 1), hk8⟩]
      have hpu_m : pu.map val = bitsOfNat (3 * w + 1) (u / 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) 3 (3 * w + 1) idx (by omega)
        rw [show pu = ((List.range (2 * k)).drop 3).take (3 * w + 1) from rfl, h,
          show 2 ^ 3 = 8 by decide, ← bitsOfNat_mod (3 * w + 1) (idx / 8),
          show idx / 8 % 2 ^ (3 * w + 1) = u / 8 by dsimp only [u]; rw [hk8, Nat.mod_mul_right_div_self]]
      have htv_m : tv.map val = bitsOfNat 3 (v % 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) k 3 idx (by omega)
        rw [show tv = ((List.range (2 * k)).drop k).take 3 from rfl, h, ← bitsOfNat_mod 3 v, show 2 ^ 3 = 8 by decide]
      have hpv_m : pv.map val = bitsOfNat (3 * w + 1) (v / 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) (k + 3) (3 * w + 1) idx (by omega)
        rw [show pv = ((List.range (2 * k)).drop (k + 3)).take (3 * w + 1) from rfl, h,
          Nat.pow_add, ← Nat.div_div_eq_div_mul, show 2 ^ 3 = 8 by decide]
      have hF1e := col3FixedDirExpr_eval hw1 val htu_m hpu_m htv_m hpv_m htu8 hpu2 htv8 hpv2
      have hF2e := col3FixedDirExpr_eval hw1 val htv_m hpv_m htu_m hpu_m htv8 hpv2 htu8 hpu2
      have hVe (t1 p1 t2 p2 : List Nat) (a1 b1 a2 b2 : Nat)
          (ht1m : t1.map val = bitsOfNat 3 a1) (hp1m : p1.map val = bitsOfNat (3 * w + 1) b1)
          (ht2m : t2.map val = bitsOfNat 3 a2) (hp2m : p2.map val = bitsOfNat (3 * w + 1) b2)
          (ha1 : a1 < 8) (hb1 : b1 < 2 ^ (3 * w + 1)) (ha2 : a2 < 8) (hb2 : b2 < 2 ^ (3 * w + 1)) :
          (col3VarDirExpr w t1 p1 t2 p2).eval val = (b1 < 2 ^ (3 * w) && a1 == 6 && a2 == 0 && b2 == 0) := by
        have ht1L : t1.length = 3 := by have := congrArg List.length ht1m; simpa using this
        have ht2L : t2.length = 3 := by have := congrArg List.length ht2m; simpa using this
        have hp2L : p2.length = 3 * w + 1 := by have := congrArg List.length hp2m; simpa using this
        have hlt : decide ((p1.drop (3 * w)).map val = [false]) = decide (b1 < 2 ^ (3 * w)) := by
          rw [List.map_drop, hp1m]; simpa [show 3 * w + 1 - 3 * w = 1 by omega] using
            bitsOfNat_drop_eq_false_iff (3 * w + 1) (3 * w) b1 (by omega) hb1
        unfold col3VarDirExpr
        simp only [BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true,
          BExpr.eval_eqNat val ht1L (by decide : 6 < 2 ^ 3), BExpr.eval_eqNat val ht2L (by decide : 0 < 2 ^ 3),
          BExpr.eval_eqNat val hp2L (Nat.two_pow_pos _), ht1m, ht2m, hp2m,
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : a1 < 2 ^ 3),
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : a2 < 2 ^ 3),
          natOfBits_bitsOfNat_of_lt hb2, BExpr.eval]
        rw [hlt]; simp [Bool.and_assoc]
      have hV1e := hVe tu pu tv pv (u % 8) (u / 8) (v % 8) (v / 8) htu_m hpu_m htv_m hpv_m htu8 hpu2 htv8 hpv2
      have hV2e := hVe tv pv tu pu (v % 8) (v / 8) (u % 8) (u / 8) htv_m hpv_m htu_m hpu_m htv8 hpv2 htu8 hpu2
      have hAddr : natOfBits (evalMulti (mkMultiBExpr (2 * k) aOuts) (bitsOfNat (2 * k) idx)) = col3AddrFn w u v := by
        rw [evA]
        have hs1e : s1.eval val = (u % 8 == 6 && v % 8 == 0 && v / 8 == 0) := by
          simp only [s1, BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true,
            BExpr.eval_eqNat val htuL (by decide : 6 < 2 ^ 3), BExpr.eval_eqNat val htvL (by decide : 0 < 2 ^ 3),
            BExpr.eval_eqNat val hpvL (Nat.two_pow_pos _), htu_m, htv_m, hpv_m,
            natOfBits_bitsOfNat_of_lt (w := 3) (by omega : u % 8 < 2 ^ 3),
            natOfBits_bitsOfNat_of_lt (w := 3) (by omega : v % 8 < 2 ^ 3),
            natOfBits_bitsOfNat_of_lt hpv2, Bool.and_assoc]
        have hs2e : s2.eval val = (v % 8 == 6 && u % 8 == 0 && u / 8 == 0) := by
          simp only [s2, BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true,
            BExpr.eval_eqNat val htvL (by decide : 6 < 2 ^ 3), BExpr.eval_eqNat val htuL (by decide : 0 < 2 ^ 3),
            BExpr.eval_eqNat val hpuL (Nat.two_pow_pos _), htv_m, htu_m, hpu_m,
            natOfBits_bitsOfNat_of_lt (w := 3) (by omega : v % 8 < 2 ^ 3),
            natOfBits_bitsOfNat_of_lt (w := 3) (by omega : u % 8 < 2 ^ 3),
            natOfBits_bitsOfNat_of_lt hpu2, Bool.and_assoc]
        have hbits : aOuts.map (BExpr.eval val) = bitsOfNat (3 * w) (col3AddrFn w u v) :=
          List.ext_getElem (by simp [aOuts]) fun j h1 h2 => by
            simp only [aOuts, List.length_map, List.length_range, bitsOfNat_length] at h1 h2
            simp only [aOuts, List.getElem_map, List.getElem_range, BExpr.eval_ite, hs1e, hs2e, BExpr.eval]
            have hget (a : Nat) :
                (bitsOfNat (3 * w) a)[j]'(by simp; exact h2) = (bitsOfNat (3 * w) a).getD j false := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact h2)]; rfl
            rw [hget]; unfold col3AddrFn; dsimp only; split_ifs
            · rw [bitsOfNat_mod, hpuG j (by omega)]; dsimp only [val]
              rw [bitsOfNat_getD_of_lt (by omega), bitsOfNat_getD_of_lt h2, Nat.pow_add,
                ← Nat.div_div_eq_div_mul, show 2 ^ 3 = 8 by decide]
              have hq : idx / 8 % 2 ^ (3 * w + 1) = u / 8 := by dsimp only [u]; rw [hk8, Nat.mod_mul_right_div_self]
              have hst (a : Nat) : a / 2 ^ j % 2 = a % 2 ^ (j + 1) / 2 ^ j := by
                rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
              rw [hst (idx / 8), hst (u / 8), ← hq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
            · rw [bitsOfNat_mod, hpvG j (by omega)]; dsimp only [val]
              rw [bitsOfNat_getD_of_lt (by omega), bitsOfNat_getD_of_lt h2, Nat.pow_add, Nat.pow_add,
                ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show 2 ^ 3 = 8 by decide]
            · rw [bitsOfNat_getD_of_lt h2]; simp
        rw [hbits, natOfBits_bitsOfNat_of_lt]
        unfold col3AddrFn; dsimp only
        split_ifs <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _
      dsimp only; rw [evM, hAddr]
      simp only [mOuts, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, projBit]
      have hF_ev : isF.eval val = (col3FixedDirBool w (u % 8) (u / 8) (v % 8) (v / 8) ||
          col3FixedDirBool w (v % 8) (v / 8) (u % 8) (u / 8)) := by
        change ((col3FixedDirExpr w tu pu tv pv).eval val || (col3FixedDirExpr w tv pv tu pu).eval val) = _
        rw [hF1e, hF2e]
      have hV_ev : isV.eval val = ((u / 8 < 2 ^ (3 * w) && u % 8 == 6 && v % 8 == 0 && v / 8 == 0) ||
          (v / 8 < 2 ^ (3 * w) && v % 8 == 6 && u % 8 == 0 && u / 8 == 0)) := by
        change ((col3VarDirExpr w tu pu tv pv).eval val || (col3VarDirExpr w tv pv tu pu).eval val) = _
        rw [hV1e, hV2e]
      have hev0 : (BExpr.and (.not isF) isV).eval val = (!(isF.eval val) && isV.eval val) := rfl
      rw [hev0, hF_ev, hV_ev]
      have hkd : col3EdgeKind w u v =
          if col3FixedDirBool w (u % 8) (u / 8) (v % 8) (v / 8) ||
             col3FixedDirBool w (v % 8) (v / 8) (u % 8) (u / 8) then 1
          else if (u / 8 < 2 ^ (3 * w) && u % 8 == 6 && v % 8 == 0 && v / 8 == 0) ||
                  (v / 8 < 2 ^ (3 * w) && v % 8 == 6 && u % 8 == 0 && u / 8 == 0) then 2
          else 0 := rfl
      rw [hkd]
      cases (col3FixedDirBool w (u % 8) (u / 8) (v % 8) (v / 8) ||
             col3FixedDirBool w (v % 8) (v / 8) (u % 8) (u / 8)) <;>
      cases ((u / 8 < 2 ^ (3 * w) && u % 8 == 6 && v % 8 == 0 && v / 8 == 0) ||
             (v / 8 < 2 ^ (3 * w) && v % 8 == 6 && u % 8 == 0 && u / 8 == 0)) <;> rfl
  · have hW' : isSat3Width n = false := Bool.eq_false_iff.mpr hW
    simp only [col3AddrCircuit, col3ModeCircuit, hW', Bool.false_eq_true, ↓reduceIte]
    refine ⟨dummyMultiCircuit_wf n, dummyMultiCircuit_wf 2, rfl, by simp [dummyMultiCircuit],
      by simp only [dummyMultiCircuit, MultiSuccCircuit.size, List.length_singleton]
         have := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n); nlinarith,
      by simp only [dummyMultiCircuit]
         have := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n); nlinarith, fun x hx => ?_⟩
    have hs : sat3Lang x = false := by unfold sat3Lang; simp [hx, nat_log2_two_pow, hW']
    have hc : col3Lang (projEval (dummyMultiCircuit n) (dummyMultiCircuit 2) x) = false := by
      have hlen : (projEval (dummyMultiCircuit n) (dummyMultiCircuit 2) x).length = 2 ^ 1 := by
        simp [projEval, dummyMultiCircuit]
      unfold col3Lang; rw [hlen, nat_log2_two_pow]; simp
    rw [hs, hc]

/-- Exact specification of `indSetAddrCircuit` and `indSetModeCircuit` for every width `n`. -/
theorem indSet_circuits_spec (n : Nat) :
    (indSetAddrCircuit n).WellFormed ∧ (indSetModeCircuit n).WellFormed ∧
    (indSetAddrCircuit n).numInputs = (indSetModeCircuit n).numInputs ∧
    (indSetAddrCircuit n).outWires.length = n ∧
    (indSetAddrCircuit n).size + (indSetModeCircuit n).size ≤ 300 * (n + 1) ^ 2 ∧
    (indSetAddrCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 ∧
    ∀ x : Word, x.length = 2 ^ n →
      sat3Lang x = indSetLang (projEval (indSetAddrCircuit n) (indSetModeCircuit n) x) := by
  by_cases hW : isSat3Width n = true
  · have h3n : 3 ≤ n ∧ n % 3 = 0 := by
      unfold isSat3Width at hW; simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hW
    set w := n / 3; have hw1 : 1 ≤ w := by dsimp only [w]; omega
    have h3w : 3 * w = n := by dsimp only [w]; omega
    set k := indSetVertBits w; have hk_eq : k = 3 * w + 3 := rfl
    set inp := List.range (2 * k)
    set ru := inp.take 3; set cu := (inp.drop 3).take (3 * w)
    set rv := (inp.drop k).take 3; set cv := (inp.drop (k + 3)).take (3 * w)
    have hruL : ru.length = 3 := by simp [ru, inp]; omega
    have hcuL : cu.length = 3 * w := by simp [cu, inp]; omega
    have hrvL : rv.length = 3 := by simp [rv, inp]; omega
    have hcvL : cv.length = 3 * w := by simp [cv, inp]; omega
    have hruLt : ∀ z ∈ ru, z < 2 * k := fun z hz => py86_mem_slice_lt (a := 0) (b := 3) (by simpa [ru, inp] using hz)
    have hcuLt : ∀ z ∈ cu, z < 2 * k := fun z hz => py86_mem_slice_lt (a := 3) (b := 3 * w) hz
    have hrvLt : ∀ z ∈ rv, z < 2 * k := fun z hz => py86_mem_slice_lt (a := k) (b := 3) hz
    have hcvLt : ∀ z ∈ cv, z < 2 * k := fun z hz => py86_mem_slice_lt (a := k + 3) (b := 3 * w) hz
    have hru2 : ru.getD 2 0 = 2 := py86_slice_getD (N := 2 * k) (a := 0) (b := 3) (j := 2) (by decide) (by omega)
    have hrv2 : rv.getD 2 0 = k + 2 := py86_slice_getD (N := 2 * k) (a := k) (b := 3) (j := 2) (by decide) (by omega)
    have hcuG (j : Nat) (hj : j < 3 * w) : cu.getD j 0 = 3 + j := py86_slice_getD hj (by omega)
    have hcvG (j : Nat) (hj : j < 3 * w) : cv.getD j 0 = k + 3 + j := py86_slice_getD hj (by omega)
    set aOuts := (List.range (3 * w)).map fun j => BExpr.wire (3 + j)
    let litExpr (rS cS : List Nat) (j : Nat) : BExpr :=
      BExpr.ite (.eqNat rS 3 0) (.wire (cS.getD j 0))
        (BExpr.ite (.eqNat rS 3 1) (.wire (cS.getD (w + j) 0)) (.wire (cS.getD (2 * w + j) 0)))
    set cEq := BExpr.eqBits cu cv
    set fClique := BExpr.andAll [cEq, .not (.eqBits ru rv), BExpr.iff (.wire (ru.getD 2 0)) (.wire (rv.getD 2 0))]
    set luDiv := (List.range (w - 1)).map fun j => litExpr ru cu (j + 1)
    set lvDiv := (List.range (w - 1)).map fun j => litExpr rv cv (j + 1)
    set fComp := BExpr.andAll [.ltConst ru 3, .ltConst rv 3, BExpr.eqExprs luDiv lvDiv,
      BExpr.xor (litExpr ru cu 0) (litExpr rv cv 0)]
    set isF := BExpr.or fClique fComp
    set isV := BExpr.and cEq (.or (.and (.eqNat ru 3 3) (.wire (rv.getD 2 0)))
      (.and (.eqNat rv 3 3) (.wire (ru.getD 2 0))))
    set mOuts : List BExpr := [.and (.not isF) isV, isF]
    have haVal : ∀ e ∈ aOuts, e.Valid (2 * k) := fun e he => by
      simp only [aOuts, List.mem_map, List.mem_range] at he; rcases he with ⟨j, hj, rfl⟩; simp; omega
    have hLitValU (j : Nat) (hj : j < w) : (litExpr ru cu j).Valid (2 * k) := by
      simp only [litExpr, BExpr.valid_ite_iff, BExpr.valid_eqNat_iff, BExpr.Valid, hruL,
        hcuG j (by omega), hcuG (w + j) (by omega), hcuG (2 * w + j) (by omega), and_true, true_and]
      exact ⟨hruLt, by omega, hruLt, by omega, by omega⟩
    have hLitValV (j : Nat) (hj : j < w) : (litExpr rv cv j).Valid (2 * k) := by
      simp only [litExpr, BExpr.valid_ite_iff, BExpr.valid_eqNat_iff, BExpr.Valid, hrvL,
        hcvG j (by omega), hcvG (w + j) (by omega), hcvG (2 * w + j) (by omega), and_true, true_and]
      exact ⟨hrvLt, by omega, hrvLt, by omega, by omega⟩
    have hmVal : ∀ e ∈ mOuts, e.Valid (2 * k) := by
      have hfCl : fClique.Valid (2 * k) := by
        simp only [fClique, cEq, BExpr.valid_andAll_iff, BExpr.valid_iff_iff, BExpr.Valid,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          hcuL, hcvL, hruL, hrvL, hru2, hrv2, and_self, and_true, true_and]
        exact ⟨⟨hcuLt, hcvLt⟩, ⟨hruLt, hrvLt⟩, by omega, by omega⟩
      have hfCo : fComp.Valid (2 * k) := by
        have hEqE : (BExpr.eqExprs luDiv lvDiv).Valid (2 * k) :=
          BExpr.valid_eqExprs (by simp [luDiv, lvDiv])
            (fun e he => by
              simp only [luDiv, List.mem_map, List.mem_range] at he
              rcases he with ⟨j, hj, rfl⟩; exact hLitValU (j + 1) (by omega))
            (fun e he => by
              simp only [lvDiv, List.mem_map, List.mem_range] at he
              rcases he with ⟨j, hj, rfl⟩; exact hLitValV (j + 1) (by omega))
        simp only [fComp, BExpr.valid_andAll_iff, BExpr.valid_xor_iff, BExpr.Valid, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hEqE,
          hLitValU 0 (by omega), hLitValV 0 (by omega), and_self, and_true]
        exact ⟨hruLt, hrvLt⟩
      have hisV : isV.Valid (2 * k) := by
        simp only [isV, cEq, BExpr.Valid, BExpr.valid_eqNat_iff, hcuL, hcvL, hruL, hrvL, hru2, hrv2,
          and_self, and_true, true_and]
        exact ⟨⟨hcuLt, hcvLt⟩, ⟨hruLt, by omega⟩, ⟨hrvLt, by omega⟩⟩
      intro e he; simp only [mOuts, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨⟨hfCl, hfCo⟩, hisV⟩
      · exact ⟨hfCl, hfCo⟩
    obtain ⟨wfA, niA, outA, szA, evA⟩ := mkMultiBExpr_spec (2 * k) aOuts haVal
    obtain ⟨wfM, niM, _, szM, evM⟩ := mkMultiBExpr_spec (2 * k) mOuts hmVal
    have hAeq : indSetAddrCircuit n = mkMultiBExpr (2 * k) aOuts := by
      unfold indSetAddrCircuit; simp only [hW, ↓reduceIte]; rfl
    have hMeq : indSetModeCircuit n = mkMultiBExpr (2 * k) mOuts := by
      unfold indSetModeCircuit; simp only [hW, ↓reduceIte]; rfl
    rw [hAeq, hMeq]
    refine ⟨wfA, wfM, by rw [niA, niM], by rw [outA]; simp [aOuts, h3w], ?_,
      by rw [niA]; dsimp only [k, indSetVertBits]; nlinarith, fun x hx => ?_⟩
    · have hAsum : (aOuts.map BExpr.gateBound).sum = 0 := by
        have := py86_sum_map_le aOuts BExpr.gateBound 0 fun e he => by
          simp only [aOuts, List.mem_map, List.mem_range] at he; rcases he with ⟨j, _, rfl⟩; rfl
        omega
      have hLitB (rS cS : List Nat) (hrL : rS.length = 3) (j : Nat) : (litExpr rS cS j).gateBound ≤ 40 := by
        simp only [litExpr, BExpr.ite, BExpr.eqNat, BExpr.gateBound, hrL]; omega
      have hEqB := py86_gb_eqExprs 40 luDiv lvDiv (by simp [luDiv, lvDiv])
        (fun e he => by
          simp only [luDiv, List.mem_map, List.mem_range] at he
          rcases he with ⟨j, _, rfl⟩; exact hLitB ru cu hruL (j + 1))
        (fun e he => by
          simp only [lvDiv, List.mem_map, List.mem_range] at he
          rcases he with ⟨j, _, rfl⟩; exact hLitB rv cv hrvL (j + 1))
      have hluLen : luDiv.length = w - 1 := by simp [luDiv]
      rw [hluLen] at hEqB
      have hMsum : (mOuts.map BExpr.gateBound).sum ≤ 450 * w + 450 := by
        have h1 := hLitB ru cu hruL 0; have h2 := hLitB rv cv hrvL 0
        simp only [mOuts, isF, isV, fClique, fComp, cEq, py86_gb_andAll, BExpr.iff, BExpr.xor,
          BExpr.gateBound, BExpr.eqNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil, hcuL, hruL, hrvL]
        omega
      have : n = 3 * w := h3w.symm; dsimp only [k, indSetVertBits] at szA szM ⊢; nlinarith
    · have hx' : x.length = 2 ^ (3 * w) := by rw [h3w]; exact hx
      rw [indSet_projection_correct hw1 hx']
      apply congrArg indSetLang
      unfold projEval; rw [niA]; apply List.map_congr_left; intro idx hidx; rw [List.mem_range] at hidx
      have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [show 2 * k = k + k by omega, Nat.pow_add]
      set u := idx % 2 ^ k; set v := idx / 2 ^ k
      have hk8 : 2 ^ k = 8 * 2 ^ (3 * w) := by
        dsimp only [k, indSetVertBits]; rw [show 3 * w + 3 = 3 + 3 * w by omega, Nat.pow_add]
      have hru8 : u % 8 < 8 := Nat.mod_lt u (by decide)
      have hrv8 : v % 8 < 8 := Nat.mod_lt v (by decide)
      have hcu2 : u / 8 < 2 ^ (3 * w) := by have := Nat.mod_lt idx (Nat.two_pow_pos k); omega
      have hcv2 : v / 8 < 2 ^ (3 * w) := by
        have : v < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← hpow2k]; exact hidx
        omega
      set val : Nat → Bool := fun z => (bitsOfNat (2 * k) idx).getD z false
      have hru_m : ru.map val = bitsOfNat 3 (u % 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) 0 3 idx (by omega)
        simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
        rw [show ru = (List.range (2 * k)).take 3 from rfl, h, ← bitsOfNat_mod 3 idx, show 2 ^ 3 = 8 by decide,
          show u % 8 = idx % 8 from Nat.mod_mod_of_dvd idx ⟨2 ^ (3 * w), hk8⟩]
      have hcu_m : cu.map val = bitsOfNat (3 * w) (u / 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) 3 (3 * w) idx (by omega)
        rw [show cu = ((List.range (2 * k)).drop 3).take (3 * w) from rfl, h,
          show 2 ^ 3 = 8 by decide, ← bitsOfNat_mod (3 * w) (idx / 8),
          show idx / 8 % 2 ^ (3 * w) = u / 8 by dsimp only [u]; rw [hk8, Nat.mod_mul_right_div_self]]
      have hrv_m : rv.map val = bitsOfNat 3 (v % 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) k 3 idx (by omega)
        rw [show rv = ((List.range (2 * k)).drop k).take 3 from rfl, h, ← bitsOfNat_mod 3 v, show 2 ^ 3 = 8 by decide]
      have hcv_m : cv.map val = bitsOfNat (3 * w) (v / 8) := by
        have h := range_slice_map_bitsOfNat (2 * k) (k + 3) (3 * w) idx (by omega)
        rw [show cv = ((List.range (2 * k)).drop (k + 3)).take (3 * w) from rfl, h,
          Nat.pow_add, ← Nat.div_div_eq_div_mul, show 2 ^ 3 = 8 by decide]
      have hAddr : natOfBits (evalMulti (mkMultiBExpr (2 * k) aOuts) (bitsOfNat (2 * k) idx)) = indSetAddrFn w u v := by
        rw [evA]
        have heqA : aOuts.map (BExpr.eval val) = cu.map val := by
          apply List.ext_getElem (by simp [aOuts, hcuL])
          intro j h1 h2; simp only [aOuts, List.length_map, List.length_range] at h1
          simp only [aOuts, List.getElem_map, List.getElem_range, BExpr.eval]
          have hcu_elem : cu[j]'(by omega) = 3 + j := by
            have := hcuG j h1; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
          rw [hcu_elem]
        rw [heqA, hcu_m, natOfBits_bitsOfNat_of_lt hcu2, indSetAddrFn, Nat.mod_eq_of_lt hcu2]
      have hbit2 (rS : List Nat) (r : Nat) (hr : r < 8) (hm : rS.map val = bitsOfNat 3 r) :
          val (rS.getD 2 0) = decide (4 ≤ r) := by
        have hlen : 2 < rS.length := by have := congrArg List.length hm; simp at this; omega
        have h2 := congrArg (fun xs => xs.getD 2 false) hm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlen, Option.map_some] at h2 ⊢
        rw [h2, ← List.getD_eq_getElem?_getD, bitsOfNat_getD_of_lt (w := 3) (i := r) (k := 2) (by decide)]
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hLitEv (rS cS : List Nat) (r c j : Nat) (hr : r < 8) (hc : c < 2 ^ (3 * w)) (hj : j < w)
          (hrm : rS.map val = bitsOfNat 3 r) (hcm : cS.map val = bitsOfNat (3 * w) c) :
          (litExpr rS cS j).eval val = (bitsOfNat w (clauseLitAt w c r)).getD j false := by
        have hrL : rS.length = 3 := by have := congrArg List.length hrm; simpa using this
        have hcL : cS.length = 3 * w := by have := congrArg List.length hcm; simpa using this
        have hgetC (p : Nat) (hp : p < 3 * w) : val (cS.getD p 0) = (bitsOfNat (3 * w) c).getD p false := by
          have hlen : p < cS.length := by omega
          have h0 := congrArg (fun xs => xs.getD p false) hcm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
          simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlen, Option.map_some] at h0 ⊢
          rw [h0, ← List.getD_eq_getElem?_getD]
        have hstep (s : Nat) (hs : s + w ≤ 3 * w) :
            (bitsOfNat (3 * w) c).getD (s + j) false = (bitsOfNat w ((c / 2 ^ s) % 2 ^ w)).getD j false := by
          rw [bitsOfNat_mod, bitsOfNat_getD_of_lt (by omega), bitsOfNat_getD_of_lt hj,
            Nat.pow_add, ← Nat.div_div_eq_div_mul]
        simp only [litExpr, BExpr.eval_ite, BExpr.eval_eqNat val hrL (by decide : 0 < 2 ^ 3),
          BExpr.eval_eqNat val hrL (by decide : 1 < 2 ^ 3), hrm,
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : r < 2 ^ 3), BExpr.eval,
          hgetC j (by omega), hgetC (w + j) (by omega), hgetC (2 * w + j) (by omega)]
        unfold clauseLitAt decodeClauseTriple; dsimp only
        by_cases hr0 : r = 0
        · subst hr0; simpa using hstep 0 (by omega)
        · by_cases hr1 : r = 1
          · subst hr1; simp only [beq_iff_eq, hr0, ↓reduceIte]; exact hstep w (by omega)
          · simp only [beq_iff_eq, hr0, hr1, ↓reduceIte]
            have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [show 2 * w = w + w by omega, Nat.pow_add]
            simpa [h2w, ← Nat.div_div_eq_div_mul] using hstep (2 * w) (by omega)
      have hcEq_e : cEq.eval val = (u / 8 == v / 8) := by
        simp only [cEq, BExpr.eval, hcu_m, hcv_m]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun h => by have := congrArg natOfBits h; rwa [natOfBits_bitsOfNat_of_lt hcu2,
          natOfBits_bitsOfNat_of_lt hcv2] at this, fun h => by rw [h]⟩
      have hrEq_e : (BExpr.eqBits ru rv).eval val = (u % 8 == v % 8) := by
        simp only [BExpr.eval, hru_m, hrv_m]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun h => by
          have := congrArg natOfBits h
          rwa [natOfBits_bitsOfNat_of_lt (w := 3) (by omega : u % 8 < 2 ^ 3),
            natOfBits_bitsOfNat_of_lt (w := 3) (by omega : v % 8 < 2 ^ 3)] at this, fun h => by rw [h]⟩
      have hfCl_e : fClique.eval val =
          (u / 8 == v / 8 && (u % 8 != v % 8) && ((u % 8 < 4 && v % 8 < 4) || (4 ≤ u % 8 && 4 ≤ v % 8))) := by
        simp only [fClique, BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, BExpr.eval_iff]
        have h1 : (BExpr.not (.eqBits ru rv)).eval val = !(BExpr.eqBits ru rv).eval val := rfl
        have h2 : (BExpr.wire (ru.getD 2 0)).eval val = val (ru.getD 2 0) := rfl
        have h3 : (BExpr.wire (rv.getD 2 0)).eval val = val (rv.getD 2 0) := rfl
        rw [hcEq_e, h1, hrEq_e, h2, h3, hbit2 ru (u % 8) hru8 hru_m, hbit2 rv (v % 8) hrv8 hrv_m]
        have hnot : (!(u % 8 == v % 8)) = (u % 8 != v % 8) := rfl
        rw [hnot]; simp only [Bool.and_assoc]
        congr 2; by_cases h1 : 4 ≤ u % 8 <;> by_cases h2 : 4 ≤ v % 8 <;>
          simp [h1, h2, show ¬ (u % 8 < 4) ↔ 4 ≤ u % 8 by omega, show ¬ (v % 8 < 4) ↔ 4 ≤ v % 8 by omega]
        omega
      have hfCo_e : fComp.eval val = (u % 8 < 3 && v % 8 < 3 &&
          clauseLitAt w (u / 8) (u % 8) / 2 == clauseLitAt w (v / 8) (v % 8) / 2 &&
          (clauseLitAt w (u / 8) (u % 8) % 2 != clauseLitAt w (v / 8) (v % 8) % 2)) := by
        set lu := clauseLitAt w (u / 8) (u % 8); set lv := clauseLitAt w (v / 8) (v % 8)
        have hluLt : lu < 2 ^ w := by
          unfold lu clauseLitAt decodeClauseTriple; dsimp only; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos w)
        have hlvLt : lv < 2 ^ w := by
          unfold lv clauseLitAt decodeClauseTriple; dsimp only; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos w)
        have hDivL (rS cS : List Nat) (r c : Nat) (hr : r < 8) (hc : c < 2 ^ (3 * w))
            (hrm : rS.map val = bitsOfNat 3 r) (hcm : cS.map val = bitsOfNat (3 * w) c) :
            ((List.range (w - 1)).map fun j => litExpr rS cS (j + 1)).map (BExpr.eval val) =
              bitsOfNat (w - 1) (clauseLitAt w c r / 2) := by
          rw [List.map_map]; apply List.ext_getElem (by simp)
          intro j h1 h2; simp only [List.length_map, List.length_range, bitsOfNat_length] at h1 h2
          simp only [List.getElem_map, List.getElem_range, Function.comp_def,
            hLitEv rS cS r c (j + 1) hr hc (by omega) hrm hcm]
          rw [bitsOfNat_getD_of_lt (by omega)]
          have hg := bitsOfNat_getD_of_lt (w := w - 1) (i := clauseLitAt w c r / 2) (k := j) h2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact h2)] at hg
          simp only [Option.getD_some] at hg; rw [hg, Nat.pow_succ', Nat.div_div_eq_div_mul]
        have hEqD : (BExpr.eqExprs luDiv lvDiv).eval val = (lu / 2 == lv / 2) := by
          rw [BExpr.eval_eqExprs val luDiv lvDiv (by simp [luDiv, lvDiv]),
            hDivL ru cu (u % 8) (u / 8) hru8 hcu2 hru_m hcu_m,
            hDivL rv cv (v % 8) (v / 8) hrv8 hcv2 hrv_m hcv_m]
          have hq1 : lu / 2 < 2 ^ (w - 1) := by
            have : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← Nat.pow_succ, show (w - 1).succ = w by omega]
            omega
          have hq2 : lv / 2 < 2 ^ (w - 1) := by
            have : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← Nat.pow_succ, show (w - 1).succ = w by omega]
            omega
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
          exact ⟨fun h => by have := congrArg natOfBits h; rwa [natOfBits_bitsOfNat_of_lt hq1,
            natOfBits_bitsOfNat_of_lt hq2] at this, fun h => by rw [h]⟩
        have hXor0 : (BExpr.xor (litExpr ru cu 0) (litExpr rv cv 0)).eval val = (lu % 2 != lv % 2) := by
          simp only [BExpr.eval_xor, hLitEv ru cu (u % 8) (u / 8) 0 hru8 hcu2 (by omega) hru_m hcu_m,
            hLitEv rv cv (v % 8) (v / 8) 0 hrv8 hcv2 (by omega) hrv_m hcv_m,
            bitsOfNat_getD_of_lt (w := w) (k := 0) (by omega), Nat.pow_zero, Nat.div_one]
          change ((lu % 2 == 1) != (lv % 2 == 1)) = (lu % 2 != lv % 2)
          rcases (show lu % 2 = 0 ∨ lu % 2 = 1 by omega) with h1 | h1 <;>
          rcases (show lv % 2 = 0 ∨ lv % 2 = 1 by omega) with h2 | h2 <;> simp [h1, h2]
        simp only [fComp, BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, hEqD, hXor0,
          BExpr.eval, hru_m, hrv_m,
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : u % 8 < 2 ^ 3),
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : v % 8 < 2 ^ 3), Bool.and_assoc]
      have hisV_e : isV.eval val = (u / 8 == v / 8 && ((u % 8 == 3 && 4 ≤ v % 8) || (v % 8 == 3 && 4 ≤ u % 8))) := by
        simp only [isV, BExpr.eval, hcEq_e, BExpr.eval_eqNat val hruL (by decide : 3 < 2 ^ 3),
          BExpr.eval_eqNat val hrvL (by decide : 3 < 2 ^ 3), hru_m, hrv_m,
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : u % 8 < 2 ^ 3),
          natOfBits_bitsOfNat_of_lt (w := 3) (by omega : v % 8 < 2 ^ 3),
          hbit2 ru (u % 8) hru8 hru_m, hbit2 rv (v % 8) hrv8 hrv_m]
      dsimp only; rw [evM, hAddr]
      simp only [mOuts, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, projBit]
      have hev0 : (BExpr.and (.not isF) isV).eval val = (!(fClique.eval val || fComp.eval val) && isV.eval val) := rfl
      have hev1 : isF.eval val = (fClique.eval val || fComp.eval val) := rfl
      rw [hev0, hev1, hfCl_e, hfCo_e, hisV_e]
      have hkd : indSetEdgeKind w u v =
          if (u / 8 == v / 8 && (u % 8 != v % 8) &&
              ((u % 8 < 4 && v % 8 < 4) || (4 ≤ u % 8 && 4 ≤ v % 8))) ||
             (u % 8 < 3 && v % 8 < 3 &&
              clauseLitAt w (u / 8) (u % 8) / 2 == clauseLitAt w (v / 8) (v % 8) / 2 &&
              (clauseLitAt w (u / 8) (u % 8) % 2 != clauseLitAt w (v / 8) (v % 8) % 2)) then 1
          else if u / 8 == v / 8 && ((u % 8 == 3 && 4 ≤ v % 8) || (v % 8 == 3 && 4 ≤ u % 8)) then 2
          else 0 := by
        unfold indSetEdgeKind; simp only [Bool.and_assoc]
      rw [hkd]
      cases ((u / 8 == v / 8 && (u % 8 != v % 8) &&
          ((u % 8 < 4 && v % 8 < 4) || (4 ≤ u % 8 && 4 ≤ v % 8))) ||
          (u % 8 < 3 && v % 8 < 3 &&
            clauseLitAt w (u / 8) (u % 8) / 2 == clauseLitAt w (v / 8) (v % 8) / 2 &&
            (clauseLitAt w (u / 8) (u % 8) % 2 != clauseLitAt w (v / 8) (v % 8) % 2))) <;>
      cases (u / 8 == v / 8 && ((u % 8 == 3 && 4 ≤ v % 8) || (v % 8 == 3 && 4 ≤ u % 8))) <;> rfl
  · have hW' : isSat3Width n = false := Bool.eq_false_iff.mpr hW
    simp only [indSetAddrCircuit, indSetModeCircuit, hW', Bool.false_eq_true, ↓reduceIte]
    refine ⟨dummyMultiCircuit_wf n, dummyMultiCircuit_wf 2, rfl, by simp [dummyMultiCircuit],
      by simp only [dummyMultiCircuit, MultiSuccCircuit.size, List.length_singleton]
         have := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n); nlinarith,
      by simp only [dummyMultiCircuit]
         have := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n); nlinarith, fun x hx => ?_⟩
    have hs : sat3Lang x = false := by unfold sat3Lang; simp [hx, nat_log2_two_pow, hW']
    have hc : indSetLang (projEval (dummyMultiCircuit n) (dummyMultiCircuit 2) x) = false := by
      have hlen : (projEval (dummyMultiCircuit n) (dummyMultiCircuit 2) x).length = 2 ^ 1 := by
        simp [projEval, dummyMultiCircuit]
      unfold indSetLang; rw [hlen, nat_log2_two_pow]; simp
    rw [hs, hc]

end PNP.PY86Succinct3SATAndGraphNExpCompleteCore
