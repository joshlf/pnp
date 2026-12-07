/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardMatrixIdentitiesIPS
import PNP.ExtendedResAndPRCore

/-!
# Propositional `𝔽₂` Matrix-Inverse `4`-CNFs & `O(log² n)`-Depth `IPS_{𝔽₂}` Refutations

Encodes the Soltys–Cook (*APAL* 2004) and Hrubeš–Tzameret (*SICOMP* 2015; see also Tzameret–Cook
*JACM* 2021) matrix-inverse contradictions over `𝔽₂` (`ZMod 2`) as width-`≤ 4` propositional `CNF`
families and constructs explicit `O(log² n)`-depth, `O(n^5)`-size `IPSProof (ZMod 2)` refutations
(crediting Mathlib's `Matrix` / `Adjugate` / `Charpoly` library and `cslib`'s `ZMod` linear algebra):

1. **Canonical Width-`≤ 4` Running-XOR Matrix-Inverse CNFs:**
   - `xorProdStepClauses`: 8 width-`4` clauses encoding `s' ↔ s ⊕ (a ∧ b)`.
   - `genMatInvF2CNF m s`, `rectMatInvF2CNF n := genMatInvF2CNF (n + 1) n`, and square
     `matInvF2CNF n i₀ j₀` (`A · B = I_n ∧ (B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}`).
2. **Characteristic-`2` Formal Polynomial Telescoping (`xorProdStepClauses_sum_evalHom`,
   `genCellClauses_sum_evalHom`, `hm1BadEntryClauses_sum_evalHom`):**
   - Over EVERY commutative `ZMod 2`-algebra `(S, ι)` (without Boolean `x^2 - x` axioms), the 8 step
     clause-falsity polynomials sum identically to `x_{s'} + x_s + x_a * x_b`, telescoping each
     cell's `8 * s + 2` clauses to `(A * B - 1) i j`.
3. **`O(log² n)`-Depth `IPSProof (ZMod 2)` Refutations (`ips_refutes_rectMatInvF2CNF_poly`,
   `ips_refutes_matInvF2CNF_poly`):**
   - Composes balanced `O(log n)`-depth clause-block sums with `emitBerkowitzDet` and
     `emitBerkowitzAdj` to refute `rectMatInvF2CNF n` and `matInvF2CNF n i₀ j₀` in `O(n^5)` size,
     `O(log² n)` depth, and `O(n^2)` formal degree. Companion module `PNP.HardMatrixIdentitiesIPSAndLA`
     establishes polynomial-size `ER` / `EF` refutations and `PHP` `AC⁰`-Frege / `DAGRes` lower bounds.
-/

namespace PNP.HardMatrixIdentitiesF2IPS

open scoped BigOperators
open Matrix
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ExtendedResAndPR
open PNP.IdealProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.HardMatrixIdentitiesIPS

private theorem dite_pos_f2 {α : Sort _} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem dite_neg_f2 {α : Sort _} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact absurd hp' hp
  | isFalse _ => rfl

/-! ## Section 1: Width-`≤ 4` `𝔽₂` Matrix-Inverse CNFs & `O(log² n)`-Depth `IPS_{𝔽₂}` Refutations -/

/-- Inverse row-major un-flattening `Fin (r * c) → Fin r × Fin c` for general rectangular dimensions. -/
def rectUnflat {r c : Nat} (u : Fin (r * c)) : Fin r × Fin c :=
  let uv := u.val
  have hu : uv < r * c := u.isLt
  have hc_pos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.mul_zero] at hu
    exact Nat.not_lt_zero _ hu
  (⟨uv / c, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)⟩,
   ⟨uv % c, Nat.mod_lt _ hc_pos⟩)

/-- `rectUnflat` is left-inverse to `rectFlat`. -/
theorem rectUnflat_rectFlat {r c : Nat} (i : Fin r) (j : Fin c) :
    rectUnflat (rectFlat i j) = (i, j) := by
  have hc_pos : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dsimp only [rectUnflat, rectFlat]
  ext
  · dsimp only
    rw [Nat.mul_comm i.val c, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm i.val c, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- `rectFlat` is left-inverse to `rectUnflat`. -/
theorem rectFlat_rectUnflat {r c : Nat} (u : Fin (r * c)) :
    rectFlat (rectUnflat u).1 (rectUnflat u).2 = u := by
  ext
  dsimp only [rectFlat, rectUnflat]
  have h := Nat.div_add_mod u.val c
  rw [Nat.mul_comm] at h
  exact h

/-- Variable count `m * s + s * m + (m * m) * (s + 1)` for propositional `A_{m×s} · B_{s×m} = I_m`
over `𝔽₂`: `A` entries, `B` entries, and `(s + 1)` running-XOR wires per output cell `(i, j)`. -/
def genMatInvVars (m s : Nat) : Nat :=
  m * s + s * m + (m * m) * (s + 1)

/-- Semantic role of each variable in `Fin (genMatInvVars m s)`. -/
inductive GenMatInvRole (m s : Nat) where
  | varA (i : Fin m) (k : Fin s)
  | varB (k : Fin s) (j : Fin m)
  | varS (i j : Fin m) (r : Fin (s + 1))
  deriving DecidableEq

/-- Variable index for `A_{i, k}` in `Fin (genMatInvVars m s)`. -/
def genVarA {m s : Nat} (i : Fin m) (k : Fin s) : Fin (genMatInvVars m s) :=
  ⟨(rectFlat i k).val, by have := (rectFlat i k).isLt; dsimp only [genMatInvVars]; omega⟩

/-- Variable index for `B_{k, j}` in `Fin (genMatInvVars m s)`. -/
def genVarB {m s : Nat} (k : Fin s) (j : Fin m) : Fin (genMatInvVars m s) :=
  ⟨m * s + (rectFlat k j).val, by have := (rectFlat k j).isLt; dsimp only [genMatInvVars]; omega⟩

/-- Variable index for running-XOR wire `S_{i, j, r}` (`r : Fin (s + 1)`) in `Fin (genMatInvVars m s)`. -/
def genVarS {m s : Nat} (i j : Fin m) (r : Fin (s + 1)) : Fin (genMatInvVars m s) :=
  ⟨m * s + s * m + (rectFlat (rectFlat i j) r).val, by
    have := (rectFlat (rectFlat i j) r).isLt; dsimp only [genMatInvVars]; omega⟩

/-- Decode a variable `v : Fin (genMatInvVars m s)` into its unique `GenMatInvRole m s`. -/
def decodeGenMatInvVar {m s : Nat} (v : Fin (genMatInvVars m s)) : GenMatInvRole m s :=
  if h1 : v.val < m * s then
    let ik := rectUnflat ⟨v.val, h1⟩
    .varA ik.1 ik.2
  else if h2 : v.val < m * s + s * m then
    let kj := rectUnflat ⟨v.val - m * s, by omega⟩
    .varB kj.1 kj.2
  else
    have hlt : v.val - (m * s + s * m) < (m * m) * (s + 1) := by
      have hv := v.isLt; dsimp only [genMatInvVars] at hv; omega
    let p := rectUnflat ⟨v.val - (m * s + s * m), hlt⟩
    let ij := unflatSq p.1
    .varS ij.1 ij.2 p.2

/-- Decoding `genVarA i k` recovers `.varA i k`. -/
@[simp] theorem decodeGenMatInvVar_genVarA {m s : Nat} (i : Fin m) (k : Fin s) :
    decodeGenMatInvVar (genVarA i k) = .varA i k := by
  have h1 : (genVarA i k).val < m * s := (rectFlat i k).isLt
  dsimp only [decodeGenMatInvVar]
  rw [dite_pos_f2 h1]
  have heq : (⟨(genVarA i k).val, h1⟩ : Fin (m * s)) = rectFlat i k := Fin.ext rfl
  rw [heq, rectUnflat_rectFlat]

/-- Decoding `genVarB k j` recovers `.varB k j`. -/
@[simp] theorem decodeGenMatInvVar_genVarB {m s : Nat} (k : Fin s) (j : Fin m) :
    decodeGenMatInvVar (genVarB k j) = .varB k j := by
  have h1 : ¬ (genVarB k j).val < m * s := by dsimp only [genVarB]; omega
  have h2 : (genVarB k j).val < m * s + s * m := by
    have := (rectFlat k j).isLt; dsimp only [genVarB]; omega
  dsimp only [decodeGenMatInvVar]
  rw [dite_neg_f2 h1, dite_pos_f2 h2]
  have heq : (⟨(genVarB k j).val - m * s, by omega⟩ : Fin (s * m)) = rectFlat k j :=
    Fin.ext (by dsimp only [genVarB]; omega)
  rw [heq, rectUnflat_rectFlat]

/-- Decoding `genVarS i j r` recovers `.varS i j r`. -/
@[simp] theorem decodeGenMatInvVar_genVarS {m s : Nat} (i j : Fin m) (r : Fin (s + 1)) :
    decodeGenMatInvVar (genVarS i j r) = .varS i j r := by
  have h1 : ¬ (genVarS i j r).val < m * s := by dsimp only [genVarS]; omega
  have h2 : ¬ (genVarS i j r).val < m * s + s * m := by dsimp only [genVarS]; omega
  dsimp only [decodeGenMatInvVar]
  rw [dite_neg_f2 h1, dite_neg_f2 h2]
  have heq : (⟨(genVarS i j r).val - (m * s + s * m), by
      have hv := (genVarS i j r).isLt; dsimp only [genMatInvVars] at hv; omega⟩ :
      Fin ((m * m) * (s + 1))) = rectFlat (rectFlat i j) r :=
    Fin.ext (by dsimp only [genVarS]; omega)
  rw [heq, rectUnflat_rectFlat]
  dsimp only
  rw [unflatSq_rectFlat]

/-- Encode a `GenMatInvRole m s` back into `Fin (genMatInvVars m s)`. -/
def encodeGenMatInvRole {m s : Nat} : GenMatInvRole m s → Fin (genMatInvVars m s)
  | .varA i k => genVarA i k
  | .varB k j => genVarB k j
  | .varS i j r => genVarS i j r

/-- `encodeGenMatInvRole` is right-inverse to `decodeGenMatInvVar`. -/
theorem encodeGenMatInvRole_decode {m s : Nat} (v : Fin (genMatInvVars m s)) :
    encodeGenMatInvRole (decodeGenMatInvVar v) = v := by
  dsimp only [decodeGenMatInvVar]
  split_ifs with h1 h2
  · dsimp only [encodeGenMatInvRole, genVarA]
    ext; dsimp only
    have h := congrArg Fin.val (rectFlat_rectUnflat (⟨v.val, h1⟩ : Fin (m * s)))
    exact h
  · dsimp only [encodeGenMatInvRole, genVarB]
    ext; dsimp only
    have h := congrArg Fin.val (rectFlat_rectUnflat (⟨v.val - m * s, by omega⟩ : Fin (s * m)))
    dsimp only at h; omega
  · dsimp only [encodeGenMatInvRole, genVarS]
    ext; dsimp only
    let u : Fin ((m * m) * (s + 1)) := ⟨v.val - (m * s + s * m), by
      have hv := v.isLt; dsimp only [genMatInvVars] at hv; omega⟩
    have hsq : rectFlat (unflatSq (rectUnflat u).1).1 (unflatSq (rectUnflat u).1).2 =
        (rectUnflat u).1 := rectFlat_rectUnflat (rectUnflat u).1
    have h1 : rectFlat (rectFlat (unflatSq (rectUnflat u).1).1 (unflatSq (rectUnflat u).1).2)
        (rectUnflat u).2 = u := by
      rw [hsq, rectFlat_rectUnflat]
    have h2 : (rectFlat (rectFlat (unflatSq (rectUnflat u).1).1 (unflatSq (rectUnflat u).1).2)
        (rectUnflat u).2).val = v.val - (m * s + s * m) := congrArg Fin.val h1
    dsimp only [u] at h2
    have hv := v.isLt; dsimp only [genMatInvVars] at hv
    omega

/-- The 8 width-`4` clauses encoding the running-XOR step `s' ↔ s ⊕ (a ∧ b)`:
every assignment falsifying `s' = xor s (a && b)` falsifies a unique clause, and over any
characteristic-`2` ring their clause-falsity polynomials sum identically to `x_{s'} + x_s + x_a * x_b`. -/
def xorProdStepClauses {V : Nat} (s' s a b : Fin V) : List (Clause V) :=
  [ [⟨s', false⟩, ⟨s, true⟩,  ⟨a, true⟩,  ⟨b, true⟩]
  , [⟨s', false⟩, ⟨s, true⟩,  ⟨a, true⟩,  ⟨b, false⟩]
  , [⟨s', false⟩, ⟨s, true⟩,  ⟨a, false⟩, ⟨b, true⟩]
  , [⟨s', true⟩,  ⟨s, true⟩,  ⟨a, false⟩, ⟨b, false⟩]
  , [⟨s', true⟩,  ⟨s, false⟩, ⟨a, true⟩,  ⟨b, true⟩]
  , [⟨s', true⟩,  ⟨s, false⟩, ⟨a, true⟩,  ⟨b, false⟩]
  , [⟨s', true⟩,  ⟨s, false⟩, ⟨a, false⟩, ⟨b, true⟩]
  , [⟨s', false⟩, ⟨s, false⟩, ⟨a, false⟩, ⟨b, false⟩]
  ]

/-- `xorProdStepClauses` consists of exactly `8` clauses, each of width `4`. -/
theorem xorProdStepClauses_len_width {V : Nat} (s' s a b : Fin V) :
    (xorProdStepClauses s' s a b).length = 8 ∧
    ∀ c ∈ xorProdStepClauses s' s a b, c.length = 4 := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Boolean exactness of `xorProdStepClauses`: all 8 clauses evaluate to `true` under assignment `α`
if and only if `α s' = xor (α s) (α a && α b)`. -/
theorem xorProdStepClauses_eval_iff {V : Nat} (s' s a b : Fin V) (α : Assignment V) :
    (∀ c ∈ xorProdStepClauses s' s a b, c.eval α = true) ↔
      α s' = xor (α s) (α a && α b) := by
  have hiff : ((xorProdStepClauses s' s a b).all (fun c => c.eval α) = true) ↔
      α s' = xor (α s) (α a && α b) := by
    dsimp only [xorProdStepClauses, List.all, Clause.eval, List.any, Lit.eval]
    cases (α s') <;> cases (α s) <;> cases (α a) <;> cases (α b) <;> decide
  rw [← hiff, List.all_eq_true]

/-- Characteristic-`2` vanishing `u + u = 0` in any commutative `ZMod 2`-algebra `(S, ι)`. -/
theorem char2_add_self_zero {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (u : S) :
    u + u = 0 := by
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2S : (2 : S) = 0 := by
    have hm : ι (2 : ZMod 2) = 0 := by rw [h2z, map_zero]
    have h11 : ι ((1 : ZMod 2) + 1) = (2 : S) := by rw [map_add, map_one]; ring
    exact h11.symm.trans hm
  calc u + u = (2 : S) * u := by ring
    _ = 0 := by rw [h2S, zero_mul]

/-- In any commutative `ZMod 2`-algebra `(S, ι)`, subtraction coincides with addition (`u - v = u + v`). -/
theorem char2_sub_eq_add {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (u v : S) :
    u - v = u + v := by
  have hv : v + v = 0 := char2_add_self_zero ι v
  calc u - v = u - v + (v + v) := by rw [hv, add_zero]
    _ = u + v := by ring

/-- **Key Characteristic-`2` Telescoping Identity (`xorProdStepClauses_sum_evalHom`):**
In EVERY commutative `ZMod 2`-algebra `(S, ι)`, the sum of `clauseToCircuit (ZMod 2) c` across the
8 clauses of `xorProdStepClauses s' s a b` equals `x s' + x s + x a * x b` identically (requiring
zero Boolean `x^2 - x` axioms). -/
theorem xorProdStepClauses_sum_evalHom {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    {V : Nat} (s' s a b : Fin V) (x : Fin V → S) :
    (((xorProdStepClauses s' s a b).map (clauseToCircuit (ZMod 2))).map
      (fun C => C.evalHom ι x)).sum = x s' + x s + x a * x b := by
  dsimp only [xorProdStepClauses, List.map, List.sum_cons, List.sum_nil]
  simp only [evalHom_clauseToCircuit, List.map, List.prod_cons, List.prod_nil, mul_one,
    ↓reduceIte, Bool.false_eq_true]
  have hpoly :
      x s' * ((1 - x s) * ((1 - x a) * (1 - x b))) +
      (x s' * ((1 - x s) * ((1 - x a) * x b)) +
      (x s' * ((1 - x s) * (x a * (1 - x b))) +
      ((1 - x s') * ((1 - x s) * (x a * x b)) +
      ((1 - x s') * (x s * ((1 - x a) * (1 - x b))) +
      ((1 - x s') * (x s * ((1 - x a) * x b)) +
      ((1 - x s') * (x s * (x a * (1 - x b))) +
      (x s' * (x s * (x a * x b)) + 0))))))) =
      (x s' + x s + x a * x b) -
        ((x s' * x s - 2 * (x s' * x s * x a * x b) + x s' * x a * x b + x s * x a * x b) +
         (x s' * x s - 2 * (x s' * x s * x a * x b) + x s' * x a * x b + x s * x a * x b)) := by
    ring
  rw [hpoly, char2_add_self_zero ι, sub_zero]

/-- Clauses (`8 * s + 2` total, width `≤ 4`) encoding `((A · B)_{i, j} = (i == j))` in
`Fin (genMatInvVars m s)`. -/
def genCellClauses (m s : Nat) (i j : Fin m) : List (Clause (genMatInvVars m s)) :=
  [[⟨genVarS i j ⟨0, Nat.zero_lt_succ s⟩, false⟩]] ++
  ((List.finRange s).flatMap fun k =>
    xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
      (genVarA i k) (genVarB k j)) ++
  [[⟨genVarS i j (Fin.last s), decide (i = j)⟩]]

/-- Exact clause count `8 * s + 2` and width `≤ 4` for `genCellClauses m s i j`. -/
theorem genCellClauses_len_width (m s : Nat) (i j : Fin m) :
    (genCellClauses m s i j).length = 8 * s + 2 ∧
    ∀ c ∈ genCellClauses m s i j, c.length ≤ 4 := by
  have hflat : ∀ ks : List (Fin s),
      (ks.flatMap fun k =>
        xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
          (genVarA i k) (genVarB k j)).length = 8 * ks.length := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
        simp only [List.flatMap_cons, List.length_append,
          (xorProdStepClauses_len_width _ _ _ _).1, ih, List.length_cons]
        omega
  refine ⟨?_, fun c hc => ?_⟩
  · dsimp only [genCellClauses]
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton,
      hflat, List.length_finRange]
    omega
  · dsimp only [genCellClauses] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl; simp
      · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h2
        rw [(xorProdStepClauses_len_width _ _ _ _).2 c hk]
    · rcases List.mem_singleton.mp h3 with rfl; simp

/-- Generic `r`-step XOR-chain polynomial telescoping lemma over any `ZMod 2`-algebra `(S, ι)`. -/
theorem xorChain_prefix_sum_evalHom {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    {V : Nat} (sWire : Nat → Fin V) (aWire bWire : Nat → Fin V) (x : Fin V → S) :
    ∀ r : Nat,
      x (sWire 0) +
        (((List.range r).flatMap fun k =>
          xorProdStepClauses (sWire (k + 1)) (sWire k) (aWire k) (bWire k)).map
            (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x)).sum =
      x (sWire r) + ((List.range r).map fun k => x (aWire k) * x (bWire k)).sum
  | 0 => by simp
  | r + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.sum_append, ← add_assoc,
        xorChain_prefix_sum_evalHom ι sWire aWire bWire x r]
      have hstep : (((xorProdStepClauses (sWire (r + 1)) (sWire r)
          (aWire r) (bWire r)).map
            (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x))).sum =
          x (sWire (r + 1)) + x (sWire r) + x (aWire r) * x (bWire r) := by
        simpa only [List.map_map, Function.comp_def] using
          xorProdStepClauses_sum_evalHom ι (sWire (r + 1)) (sWire r) (aWire r) (bWire r) x
      rw [hstep, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hpair :
          (x (sWire r) + ((List.range r).map fun k => x (aWire k) * x (bWire k)).sum) +
          (x (sWire (r + 1)) + x (sWire r) + x (aWire r) * x (bWire r)) =
          (x (sWire r) + x (sWire r)) +
          (x (sWire (r + 1)) + (((List.range r).map fun k => x (aWire k) * x (bWire k)).sum +
            x (aWire r) * x (bWire r))) := by ring
      rw [hpair, char2_add_self_zero ι, zero_add]

private theorem finRange_flatMap_eq_range {α : Type} (s : Nat) (f : Fin s → List α)
    (g : Nat → List α) (hfg : ∀ k : Fin s, f k = g k.val) :
    (List.finRange s).flatMap f = (List.range s).flatMap g := by
  have hmap : List.finRange s =
      (List.pmap Fin.mk (List.range s) fun k hk => List.mem_range.mp hk) :=
    List.ext_getElem (by simp) fun idx h1 h2 => by simp
  have haux : ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < s),
      (List.pmap Fin.mk ks hks).flatMap f = ks.flatMap g := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k rest ih =>
        intro hks
        simp only [List.pmap, List.flatMap_cons]
        rw [hfg ⟨k, hks k List.mem_cons_self⟩,
          ih (fun u hu => hks u (List.mem_cons_of_mem _ hu))]
  rw [hmap, haux]

/-- **Cell Telescoping Theorem (`genCellClauses_sum_evalHom`):**
In every commutative `ZMod 2`-algebra `(S, ι)`, the sum of `clauseToCircuit (ZMod 2) c` across
`genCellClauses m s i j` equals `((A * B : Matrix (Fin m) (Fin m) S) - 1) i j` identically. -/
theorem genCellClauses_sum_evalHom {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    (m s : Nat) (i j : Fin m) (x : Fin (genMatInvVars m s) → S) :
    let A : Matrix (Fin m) (Fin s) S := Matrix.of fun p k => x (genVarA p k)
    let B : Matrix (Fin s) (Fin m) S := Matrix.of fun k q => x (genVarB k q)
    ((genCellClauses m s i j).map (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x)).sum =
      ((A * B : Matrix (Fin m) (Fin m) S) - 1) i j := by
  intro A B
  let sW : Nat → Fin (genMatInvVars m s) := fun r =>
    if hr : r < s + 1 then genVarS i j ⟨r, hr⟩ else genVarS i j (Fin.last s)
  let aW : Nat → Fin (genMatInvVars m s) := fun k =>
    if hk : k < s then genVarA i ⟨k, hk⟩ else genVarS i j (Fin.last s)
  let bW : Nat → Fin (genMatInvVars m s) := fun k =>
    if hk : k < s then genVarB ⟨k, hk⟩ j else genVarS i j (Fin.last s)
  have hflat : ((List.finRange s).flatMap fun k =>
      xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
        (genVarA i k) (genVarB k j)) =
      ((List.range s).flatMap fun k =>
        xorProdStepClauses (sW (k + 1)) (sW k) (aW k) (bW k)) := by
    refine finRange_flatMap_eq_range s _ _ fun k => ?_
    have hk : k.val < s := k.isLt
    have hk0 : k.val < s + 1 := by omega
    have hk1 : k.val + 1 < s + 1 := by omega
    dsimp only [sW, aW, bW]
    rw [dite_pos_f2 hk1, dite_pos_f2 hk0, dite_pos_f2 hk, dite_pos_f2 hk]
    rfl
  dsimp only [genCellClauses]
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hflat]
  have hu0 : ([([⟨genVarS i j ⟨0, Nat.zero_lt_succ s⟩, false⟩] : Clause _)].map
      (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x)).sum = x (sW 0) := by
    dsimp only [sW]
    rw [dite_pos_f2 (Nat.zero_lt_succ s)]
    simp [evalHom_clauseToCircuit]
  rw [hu0, xorChain_prefix_sum_evalHom ι sW aW bW x s]
  have hs_last : sW s = genVarS i j (Fin.last s) := by
    dsimp only [sW]; rw [dite_pos_f2 (Nat.lt_succ_self s)]; rfl
  have hsum_ab : ((List.range s).map fun k => x (aW k) * x (bW k)).sum =
      ∑ k : Fin s, A i k * B k j := by
    rw [← list_finRange_map_sum]
    have hmap_eq : ((List.finRange s).map fun k : Fin s => A i k * B k j) =
        ((List.range s).map fun k => x (aW k) * x (bW k)) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hlt : idx < s := by simpa using h2
      dsimp only [A, B, aW, bW, Matrix.of_apply]
      rw [dite_pos_f2 hlt, dite_pos_f2 hlt]
      rfl
    rw [hmap_eq]
  rw [hs_last, hsum_ab]
  by_cases hij : i = j
  · subst hij
    simp only [List.map_singleton, List.sum_singleton, evalHom_clauseToCircuit, decide_true,
      ↓reduceIte, List.prod_cons, List.prod_nil, mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply]
    rw [char2_sub_eq_add ι 1 _, char2_sub_eq_add ι _ 1]
    have hpair : (x (genVarS i i (Fin.last s)) + ∑ k : Fin s, A i k * B k i) +
        (1 + x (genVarS i i (Fin.last s))) =
        (x (genVarS i i (Fin.last s)) + x (genVarS i i (Fin.last s))) +
        ((∑ k : Fin s, A i k * B k i) + 1) := by ring
    rw [hpair, char2_add_self_zero ι, zero_add]
  · simp only [List.map_singleton, List.sum_singleton, evalHom_clauseToCircuit, hij, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.prod_cons, List.prod_nil, mul_one, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.one_apply, sub_zero]
    have hpair : (x (genVarS i j (Fin.last s)) + ∑ k : Fin s, A i k * B k j) +
        x (genVarS i j (Fin.last s)) =
        (x (genVarS i j (Fin.last s)) + x (genVarS i j (Fin.last s))) +
        ∑ k : Fin s, A i k * B k j := by ring
    rw [hpair, char2_add_self_zero ι, zero_add]

/-- Width-`≤ 4` propositional `CNF` encoding `A_{m×s} · B_{s×m} = I_m` over `𝔽₂` (`m^2 * (8 * s + 2)`
clauses on `genMatInvVars m s` variables). -/
def genMatInvF2CNF (m s : Nat) : CNF (genMatInvVars m s) :=
  (List.finRange (m * m)).flatMap fun u =>
    let ij := unflatSq u
    genCellClauses m s ij.1 ij.2

/-- Exact clause count `(m * m) * (8 * s + 2)` and width `≤ 4` for `genMatInvF2CNF m s`. -/
theorem genMatInvF2CNF_len_width (m s : Nat) :
    (genMatInvF2CNF m s).length = (m * m) * (8 * s + 2) ∧
    ∀ c ∈ genMatInvF2CNF m s, c.length ≤ 4 := by
  have hflat : ∀ us : List (Fin (m * m)),
      (us.flatMap fun u => genCellClauses m s (unflatSq u).1 (unflatSq u).2).length =
        us.length * (8 * s + 2) := by
    intro us
    induction us with
    | nil => simp
    | cons u rest ih =>
        simp only [List.flatMap_cons, List.length_append,
          (genCellClauses_len_width m s _ _).1, ih, List.length_cons, Nat.succ_mul]
        omega
  refine ⟨?_, fun c hc => ?_⟩
  · dsimp only [genMatInvF2CNF]
    rw [hflat, List.length_finRange]
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
    exact (genCellClauses_len_width m s _ _).2 c hu

/-- Rectangular propositional matrix-inverse `4`-CNF `rectMatInvF2CNF n`: asserts
`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`. -/
abbrev rectMatInvF2CNF (n : Nat) : CNF (genMatInvVars (n + 1) n) :=
  genMatInvF2CNF (n + 1) n

/-- Variable count `genMatInvVars n n + (n + 1)` for `matInvF2CNF n i₀ j₀`: `genMatInvVars n n`
plus `n + 1` running-XOR wires `T_0, ..., T_n` for the negated entry `(B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}`. -/
abbrev hm1F2Vars (n : Nat) : Nat :=
  genMatInvVars n n + (n + 1)

/-- Variable index for bad-entry running-XOR wire `T_r` (`r : Fin (n + 1)`) in `Fin (hm1F2Vars n)`. -/
def hm1F2VarT {n : Nat} (r : Fin (n + 1)) : Fin (hm1F2Vars n) :=
  ⟨genMatInvVars n n + r.val, by dsimp only [hm1F2Vars]; omega⟩

/-- The `8 * n + 2` width-`≤ 4` clauses asserting `(B · A)_{i₀, j₀} = !(i₀ == j₀)` in `hm1F2Vars n`. -/
def hm1BadEntryClauses (n : Nat) (i₀ j₀ : Fin n) : List (Clause (hm1F2Vars n)) :=
  [[⟨hm1F2VarT ⟨0, Nat.zero_lt_succ n⟩, false⟩]] ++
  ((List.finRange n).flatMap fun k =>
    xorProdStepClauses (hm1F2VarT k.succ) (hm1F2VarT k.castSucc)
      (Fin.castAdd (n + 1) (genVarB i₀ k)) (Fin.castAdd (n + 1) (genVarA k j₀))) ++
  [[⟨hm1F2VarT (Fin.last n), decide (i₀ ≠ j₀)⟩]]

/-- Exact clause count `8 * n + 2` and width `≤ 4` for `hm1BadEntryClauses n i₀ j₀`. -/
theorem hm1BadEntryClauses_len_width (n : Nat) (i₀ j₀ : Fin n) :
    (hm1BadEntryClauses n i₀ j₀).length = 8 * n + 2 ∧
    ∀ c ∈ hm1BadEntryClauses n i₀ j₀, c.length ≤ 4 := by
  have hflat : ∀ ks : List (Fin n),
      (ks.flatMap fun k =>
        xorProdStepClauses (hm1F2VarT k.succ) (hm1F2VarT k.castSucc)
          (Fin.castAdd (n + 1) (genVarB i₀ k))
          (Fin.castAdd (n + 1) (genVarA k j₀))).length = 8 * ks.length := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
        simp only [List.flatMap_cons, List.length_append,
          (xorProdStepClauses_len_width _ _ _ _).1, ih, List.length_cons]
        omega
  refine ⟨?_, fun c hc => ?_⟩
  · dsimp only [hm1BadEntryClauses]
    rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton,
      hflat, List.length_finRange]
    omega
  · dsimp only [hm1BadEntryClauses] at hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl; simp
      · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h2
        rw [(xorProdStepClauses_len_width _ _ _ _).2 c hk]
    · rcases List.mem_singleton.mp h3 with rfl; simp

/-- Propositional `4`-CNF `matInvF2CNF n i₀ j₀` encoding the negation of `AB = I_n → BA = I_n` at
entry `(i₀, j₀)` over `𝔽₂`: `A · B = I_n` (`liftCNF (n + 1) (genMatInvF2CNF n n)`) conjoined with
`(B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}` (`hm1BadEntryClauses n i₀ j₀`). -/
def matInvF2CNF (n : Nat) (i₀ j₀ : Fin n) : CNF (hm1F2Vars n) :=
  liftCNF (n + 1) (genMatInvF2CNF n n) ++ hm1BadEntryClauses n i₀ j₀

/-- Exact clause count `(n * n + 1) * (8 * n + 2)` and width `≤ 4` for `matInvF2CNF n i₀ j₀`. -/
theorem matInvF2CNF_len_width (n : Nat) (i₀ j₀ : Fin n) :
    (matInvF2CNF n i₀ j₀).length = (n * n + 1) * (8 * n + 2) ∧
    ∀ c ∈ matInvF2CNF n i₀ j₀, c.length ≤ 4 := by
  refine ⟨?_, fun c hc => ?_⟩
  · dsimp only [matInvF2CNF, liftCNF]
    rw [List.length_append, List.length_map, (genMatInvF2CNF_len_width n n).1,
      (hm1BadEntryClauses_len_width n i₀ j₀).1, Nat.add_mul, Nat.one_mul]
  · rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
      rw [liftClause, List.length_map]
      exact (genMatInvF2CNF_len_width n n).2 d hd
    · exact (hm1BadEntryClauses_len_width n i₀ j₀).2 c h2

/-- Bad-entry telescoping theorem: in every commutative `ZMod 2`-algebra `(S, ι)`, the sum of
`clauseToCircuit (ZMod 2) c` across `hm1BadEntryClauses n i₀ j₀` equals `((B * A - 1) i₀ j₀) - 1`. -/
theorem hm1BadEntryClauses_sum_evalHom {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    (n : Nat) (i₀ j₀ : Fin n) (x : Fin (hm1F2Vars n) → S) :
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
      x (Fin.castAdd (n + 1) (genVarA p q))
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
      x (Fin.castAdd (n + 1) (genVarB p q))
    ((hm1BadEntryClauses n i₀ j₀).map (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x)).sum =
      (B * A - 1) i₀ j₀ - 1 := by
  intro A B
  let sW : Nat → Fin (hm1F2Vars n) := fun r =>
    if hr : r < n + 1 then hm1F2VarT ⟨r, hr⟩ else hm1F2VarT (Fin.last n)
  let aW : Nat → Fin (hm1F2Vars n) := fun k =>
    if hk : k < n then Fin.castAdd (n + 1) (genVarB i₀ ⟨k, hk⟩) else hm1F2VarT (Fin.last n)
  let bW : Nat → Fin (hm1F2Vars n) := fun k =>
    if hk : k < n then Fin.castAdd (n + 1) (genVarA ⟨k, hk⟩ j₀) else hm1F2VarT (Fin.last n)
  have hflat : ((List.finRange n).flatMap fun k =>
      xorProdStepClauses (hm1F2VarT k.succ) (hm1F2VarT k.castSucc)
        (Fin.castAdd (n + 1) (genVarB i₀ k)) (Fin.castAdd (n + 1) (genVarA k j₀))) =
      ((List.range n).flatMap fun k =>
        xorProdStepClauses (sW (k + 1)) (sW k) (aW k) (bW k)) := by
    refine finRange_flatMap_eq_range n _ _ fun k => ?_
    have hk : k.val < n := k.isLt
    have hk0 : k.val < n + 1 := by omega
    have hk1 : k.val + 1 < n + 1 := by omega
    dsimp only [sW, aW, bW]
    rw [dite_pos_f2 hk1, dite_pos_f2 hk0, dite_pos_f2 hk, dite_pos_f2 hk]
    rfl
  dsimp only [hm1BadEntryClauses]
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hflat]
  have hu0 : ([([⟨hm1F2VarT ⟨0, Nat.zero_lt_succ n⟩, false⟩] : Clause _)].map
      (fun c => (clauseToCircuit (ZMod 2) c).evalHom ι x)).sum = x (sW 0) := by
    dsimp only [sW]
    rw [dite_pos_f2 (Nat.zero_lt_succ n)]
    simp [evalHom_clauseToCircuit]
  rw [hu0, xorChain_prefix_sum_evalHom ι sW aW bW x n]
  have hs_last : sW n = hm1F2VarT (Fin.last n) := by
    dsimp only [sW]; rw [dite_pos_f2 (Nat.lt_succ_self n)]; rfl
  have hsum_ba : ((List.range n).map fun k => x (aW k) * x (bW k)).sum =
      ∑ k : Fin n, B i₀ k * A k j₀ := by
    rw [← list_finRange_map_sum]
    have hmap_eq : ((List.finRange n).map fun k : Fin n => B i₀ k * A k j₀) =
        ((List.range n).map fun k => x (aW k) * x (bW k)) := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      have hlt : idx < n := by simpa using h2
      dsimp only [A, B, aW, bW, Matrix.of_apply]
      rw [dite_pos_f2 hlt, dite_pos_f2 hlt]
      rfl
    rw [hmap_eq]
  rw [hs_last, hsum_ba]
  by_cases hij : i₀ = j₀
  · subst hij
    simp only [List.map_singleton, List.sum_singleton, evalHom_clauseToCircuit, ne_eq, not_true,
      decide_false, Bool.false_eq_true, ↓reduceIte, List.prod_cons, List.prod_nil, mul_one,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
    rw [char2_sub_eq_add ι _ 1, char2_sub_eq_add ι _ 1]
    have h1 : (∑ k : Fin n, B i₀ k * A k i₀) + 1 + 1 =
        (∑ k : Fin n, B i₀ k * A k i₀) + ((1 : S) + 1) := by ring
    have h2 : (x (hm1F2VarT (Fin.last n)) + ∑ k : Fin n, B i₀ k * A k i₀) +
        x (hm1F2VarT (Fin.last n)) =
        (x (hm1F2VarT (Fin.last n)) + x (hm1F2VarT (Fin.last n))) +
        ∑ k : Fin n, B i₀ k * A k i₀ := by ring
    rw [h1, char2_add_self_zero ι, add_zero, h2, char2_add_self_zero ι, zero_add]
  · simp only [List.map_singleton, List.sum_singleton, evalHom_clauseToCircuit, ne_eq, hij,
      not_false_eq_true, decide_true, ↓reduceIte, List.prod_cons, List.prod_nil, mul_one,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, sub_zero]
    rw [char2_sub_eq_add ι 1 _, char2_sub_eq_add ι _ 1]
    have hpair : (x (hm1F2VarT (Fin.last n)) + ∑ k : Fin n, B i₀ k * A k j₀) +
        (1 + x (hm1F2VarT (Fin.last n))) =
        (x (hm1F2VarT (Fin.last n)) + x (hm1F2VarT (Fin.last n))) +
        ((∑ k : Fin n, B i₀ k * A k j₀) + 1) := by ring
    rw [hpair, char2_add_self_zero ι, zero_add]

/-! ### Subsection 1.1: `O(log² n)`-Depth `IPSProof (ZMod 2)` Refutations of `rectMatInvF2CNF` & `matInvF2CNF` -/

private theorem getElem_congr_list {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂)
    (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst hl; rfl

private theorem flatMap_uniform_slice {α : Type} {K W : Nat} (f : Fin K → List α)
    (hf : ∀ u : Fin K, (f u).length = W) (u : Fin K) (t : Fin W)
    (hlt : u.val * W + t.val < ((List.finRange K).flatMap f).length) :
    let flat := (List.finRange K).flatMap f
    let fu := f u
    flat[u.val * W + t.val]'hlt = fu[t.val]'(by rw [hf u]; exact t.isLt) := by
  intro flat fu
  have hgen : ∀ (us : List (Fin K)) (idx : Nat) (hidx : idx < us.length)
      (h : idx * W + t.val < (us.flatMap f).length),
      let fl := us.flatMap f
      let fk := f (us[idx]'hidx)
      fl[idx * W + t.val]'h = fk[t.val]'(by rw [hf]; exact t.isLt) := by
    intro us
    induction us with
    | nil => intro _ hidx; exact absurd hidx (Nat.not_lt_zero _)
    | cons head tail ih =>
        intro idx hidx h
        cases idx with
        | zero =>
            dsimp only
            simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero] at h ⊢
            rw [List.getElem_append_left (by rw [hf head]; exact t.isLt)]
        | succ idx' =>
            dsimp only
            simp only [List.flatMap_cons, List.getElem_cons_succ] at h ⊢
            have hhead : (f head).length = W := hf head
            have hge : (f head).length ≤ (idx' + 1) * W + t.val := by
              rw [hhead, Nat.succ_mul]; omega
            rw [List.getElem_append_right hge]
            have hsub : (idx' + 1) * W + t.val - (f head).length = idx' * W + t.val := by
              rw [hhead, Nat.succ_mul]; omega
            have hidx' : idx' < tail.length := by simp only [List.length_cons] at hidx; omega
            have h' : idx' * W + t.val < (tail.flatMap f).length := by
              simp only [List.length_append] at h; omega
            have hrec := ih idx' hidx' h'
            dsimp only at hrec
            simpa only [hsub] using hrec
  have hu_lt : u.val < (List.finRange K).length := by rw [List.length_finRange]; exact u.isLt
  have hres := hgen (List.finRange K) u.val hu_lt hlt
  dsimp only at hres
  exact hres.trans (getElem_congr_list (congrArg f (by simp)) t.val _ _)

private def emitBlockSum {R : Type} [CommRing R] {N : Nat} (off W : Nat)
    (hbound : off + W ≤ N) (b : AlgBuilder R N) : AlgBuilder R N × Nat :=
  let sVars := emitFinFun W (fun b' t => b'.emitVar ⟨off + t.val, by omega⟩) b
  emitBalSum sVars.1 ((List.finRange W).map sVars.2)

private theorem emitBlockSum_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (off W : Nat) (hbound : off + W ≤ N) {b : AlgBuilder R N} (hs : b.Seeded)
    (ι : R →+* S) (xyz : Fin N → S) :
    let res := emitBlockSum off W hbound b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * W ∧
    res.1.evalWire ι xyz res.2 =
      ((List.finRange W).map fun t => xyz ⟨off + t.val, by omega⟩).sum ∧
    WireBounded res.1 1 (Nat.log2 W + 1) res.2 := by
  dsimp only [emitBlockSum]
  have hv := emitFinFun_wb W (fun b' t => b'.emitVar ⟨off + t.val, by omega⟩)
    (fun b₂ t w => b₂.evalWire ι xyz w = xyz ⟨off + t.val, by omega⟩ ∧ WireBounded b₂ 1 0 w)
    (fun t w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι xyz).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs (fun {b'} t _ _ => by
      have h := emitVar_wb b' ⟨off + t.val, by omega⟩ ι xyz
      exact ⟨h.1, h.2.1.le, h.2.2.1, h.2.2.2⟩)
  let sVars := emitFinFun W (fun b' t => b'.emitVar ⟨off + t.val, by omega⟩) b
  let ws := (List.finRange W).map sVars.2
  have hws : ∀ w ∈ ws, WireBounded sVars.1 1 0 w := by
    intro w hw; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact (hv.2.2 t).2
  have hsum := emitBalSum_spec (hs.mono hv.1) ws 1 0 hws ι xyz
  have hlen : ws.length = W := by simp [ws]
  refine ⟨hv.1.trans hsum.1, ?_, ?_, ?_⟩
  · calc (emitBalSum sVars.1 ws).1.gates.length
        ≤ sVars.1.gates.length + ws.length := hsum.2.1
      _ = sVars.1.gates.length + W := by rw [hlen]
      _ ≤ (b.gates.length + W * 1) + W := by gcongr; exact hv.2.1
      _ = b.gates.length + 2 * W := by ring
  · rw [hsum.2.2.1]
    dsimp only [ws]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => (hv.2.2 t).1)
  · have hwb := hsum.2.2.2
    rw [hlen, Nat.zero_add] at hwb
    exact hwb

private theorem log2_eight_add_two_le (s : Nat) :
    Nat.log2 (8 * s + 2) ≤ Nat.log2 (s + 2) + 3 := by
  have hpos : 8 * s + 2 ≠ 0 := by omega
  have hlt : 8 * s + 2 < 2 ^ (Nat.log2 (s + 2) + 4) := by
    have hs : s + 2 < 2 ^ (Nat.log2 (s + 2) + 1) := Nat.lt_log2_self
    have hp : 2 ^ (Nat.log2 (s + 2) + 4) = 8 * 2 ^ (Nat.log2 (s + 2) + 1) := by
      rw [show Nat.log2 (s + 2) + 4 = (Nat.log2 (s + 2) + 1) + 3 by omega, Nat.pow_add]
      ring
    rw [hp]; omega
  have hle := (Nat.log2_lt hpos).mpr hlt
  omega

/-- Explicit `O(log² n)`-depth `IPS` certificate circuit refuting `rectMatInvF2CNF n` over `ZMod 2`. -/
def rectMatInvF2IPSCert (n : Nat) :
    AlgCircuit (ZMod 2)
      (genMatInvVars (n + 1) n + (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length +
        genMatInvVars (n + 1) n) :=
  let V := genMatInvVars (n + 1) n
  let M := (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length
  let W := 8 * n + 2
  have hM : M = ((n + 1) * (n + 1)) * W := by
    dsimp only [M, cnfToPolySystem]; rw [List.length_map, (genMatInvF2CNF_len_width (n + 1) n).1]
  let b0 := AlgBuilder.init (ZMod 2) (V + M + V)
  let sY := emitMatFromFn (n + 1) (n + 1) (fun b i j =>
    emitBlockSum (V + (rectFlat i j).val * W) W (by
      have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
      have hmul : ((rectFlat i j).val + 1) * W ≤ ((n + 1) * (n + 1)) * W :=
        Nat.mul_le_mul_right W hu
      rw [Nat.succ_mul] at hmul; omega) b) b0
  let s1Y := emitMatFromFn (n + 1) (n + 1) (fun b i j =>
    b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) sY.1
  let sDet := emitBerkowitzDet s1Y.1 s1Y.2
  let sOut := sDet.1.emitOneSub sDet.2
  sOut.1.toCircuit sOut.2

private theorem rectMatInvF2IPSCert_spec {S : Type} [CommRing S] (n : Nat) (ι : ZMod 2 →+* S)
    (xyz : Fin (genMatInvVars (n + 1) n +
      (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length + genMatInvVars (n + 1) n) → S) :
    let V := genMatInvVars (n + 1) n
    let W := 8 * n + 2
    let hM : (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length = ((n + 1) * (n + 1)) * W := by
      dsimp only [cnfToPolySystem]; rw [List.length_map, (genMatInvF2CNF_len_width (n + 1) n).1]
    let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) S := Matrix.of fun i j =>
      ((List.finRange W).map fun t => xyz ⟨V + (rectFlat i j).val * W + t.val, by
        have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
        have hmul := Nat.mul_le_mul_right W hu
        rw [Nat.succ_mul] at hmul; omega⟩).sum
    let C := rectMatInvF2IPSCert n
    C.size ≤ 36 * (n + 3) ^ 5 ∧
    C.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
    C.formalDegree ≤ 8 * (n + 3) ^ 2 ∧
    C.evalHom ι xyz = 1 - (1 + Y).det := by
  intro V W hM Y C
  let M := (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length
  let N := V + M + V
  let L := Nat.log2 (n + 3) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hlogW : Nat.log2 W + 1 ≤ L + 3 := by
    have h1 := log2_eight_add_two_le n
    have h2 : Nat.log2 (n + 2) ≤ Nat.log2 (n + 3) := by
      by_cases h0 : n + 2 = 0
      · omega
      · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h0) (by omega))
    dsimp only [W, L]; omega
  dsimp only [C, rectMatInvF2IPSCert]
  have hs0 : (AlgBuilder.init (ZMod 2) N).Seeded := AlgBuilder.IsPrefix.refl _
  have hg0 : (AlgBuilder.init (ZMod 2) N).gates.length = 3 := rfl
  have hbnd : ∀ i j : Fin (n + 1), (V + (rectFlat i j).val * W) + W ≤ N := fun i j => by
    have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
    have hmul := Nat.mul_le_mul_right W hu
    rw [Nat.succ_mul] at hmul
    dsimp only [N]; omega
  have hY := emitMatFromFn_wb
    (fun b (i j : Fin (n + 1)) => emitBlockSum (V + (rectFlat i j).val * W) W (hbnd i j) b)
    (fun b₂ i j w => b₂.evalWire ι xyz w = Y i j ∧ WireBounded b₂ 1 (L + 3) w)
    (fun i j w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι xyz).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    (2 * W) hs0
    (fun {b'} i j _ hs' => by
      have hb := emitBlockSum_spec (V + (rectFlat i j).val * W) W (hbnd i j) hs' ι xyz
      refine ⟨hb.1, hb.2.1, ?_, hb.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) hlogW⟩
      rw [hb.2.2.1]; rfl)
  let sY := emitMatFromFn (n + 1) (n + 1)
    (fun b i j => emitBlockSum (V + (rectFlat i j).val * W) W (hbnd i j) b)
    (AlgBuilder.init (ZMod 2) N)
  have hsY : sY.1.Seeded := hs0.mono hY.1
  have hY_mat_ev : evalWireMat sY.1 ι xyz sY.2 = Y := by ext i j; exact (hY.2.2 i j).1
  have hY_mat_wb : MatWireBounded sY.1 1 (L + 3) sY.2 := fun i j => (hY.2.2 i j).2
  have h1Y := emitOneAddMat_wb hsY hY_mat_wb ι xyz
  let s1Y := emitMatFromFn (n + 1) (n + 1)
    (fun b i j => b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) sY.1
  have hs1Y : s1Y.1.Seeded := hsY.mono h1Y.1
  have h1Y_wb : MatWireBounded s1Y.1 1 (L + 4) s1Y.2 := by
    have hb := h1Y.2.2.2; rw [Nat.max_self] at hb; exact hb
  have hDet := emitBerkowitzDet_spec hs1Y h1Y_wb ι xyz
  let sDet := emitBerkowitzDet s1Y.1 s1Y.2
  have hsDet : sDet.1.Seeded := hs1Y.mono hDet.1
  have hOut := emitOneSub_wb hsDet hDet.2.2.2 ι xyz
  let sOut := sDet.1.emitOneSub sDet.2
  have hadd3 : n + 1 + 2 = n + 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hY_len : sY.1.gates.length ≤ 3 + (n + 1) * (n + 1) * (2 * W) := by
      simpa only [hg0] using hY.2.1
    have hstep : sOut.1.gates.length + 1 ≤
        6 + (n + 1) * (n + 1) * (2 * W + 1) + 17 * (n + 3) ^ 5 := by
      calc sOut.1.gates.length + 1
          = sDet.1.gates.length + 2 + 1 := by rw [hOut.2.1]
        _ ≤ (s1Y.1.gates.length + 17 * (n + 1 + 2) ^ 5) + 2 + 1 := by gcongr; exact hDet.2.1
        _ ≤ ((sY.1.gates.length + (n + 1) * (n + 1)) + 17 * (n + 1 + 2) ^ 5) + 2 + 1 := by
            gcongr; exact h1Y.2.1
        _ ≤ (((3 + (n + 1) * (n + 1) * (2 * W)) + (n + 1) * (n + 1)) +
              17 * (n + 1 + 2) ^ 5) + 2 + 1 := by gcongr
        _ = 6 + (n + 1) * (n + 1) * (2 * W + 1) + 17 * (n + 3) ^ 5 := by rw [hadd3]; ring
    have hp5 : 32 ≤ (n + 3) ^ 5 := by
      calc 32 ≤ 3 * 3 * 3 * 3 * 3 := by decide
        _ ≤ (n + 3) * (n + 3) * (n + 3) * (n + 3) * (n + 3) := by gcongr <;> omega
        _ = (n + 3) ^ 5 := by ring
    have hcubes : (n + 1) * (n + 1) * (2 * W + 1) ≤ 18 * (n + 3) ^ 5 := by
      have hw_le : 2 * W + 1 ≤ 18 * (n + 3) := by dsimp only [W]; omega
      calc (n + 1) * (n + 1) * (2 * W + 1)
          ≤ (n + 3) * (n + 3) * (18 * (n + 3)) := by gcongr <;> omega
        _ = 18 * ((n + 3) * (n + 3) * (n + 3) * 1 * 1) := by ring
        _ ≤ 18 * ((n + 3) * (n + 3) * (n + 3) * (n + 3) * (n + 3)) :=
            Nat.mul_le_mul_left 18 (by gcongr <;> omega)
        _ = 18 * (n + 3) ^ 5 := by ring
    refine hstep.trans ?_
    omega
  · rw [AlgBuilder.depth_toCircuit]
    have hd := hOut.2.2.2.depth_le
    rw [hadd3] at hd
    refine hd.trans ?_
    dsimp only [L] at *; omega
  · rw [AlgBuilder.formalDegree_toCircuit]
    have hd := hOut.2.2.2.deg_le
    rw [hadd3] at hd
    simpa only [Nat.mul_one] using hd
  · rw [AlgBuilder.evalHom_toCircuit, hOut.2.2.1, hDet.2.2.1, h1Y.2.2.1, hY_mat_ev]

/-- **Hrubeš–Tzameret `O(log² n)`-Depth `IPS_{𝔽₂}` Refutation of `rectMatInvF2CNF n`
(`ips_refutes_rectMatInvF2CNF_poly`):**
`rectMatInvF2CNF n` admits an explicit `IPSProof (ZMod 2)` over `cnfToPolySystem (ZMod 2)` of
circuit size `≤ 36 * (n + 3)^5`, depth `≤ 18 * (log₂(n + 3) + 1)^2`, and formal degree
`≤ 8 * (n + 3)^2`. -/
theorem ips_refutes_rectMatInvF2CNF_poly (n : Nat) :
    ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
      π.size ≤ 36 * (n + 3) ^ 5 ∧
      π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
      π.formalDegree ≤ 8 * (n + 3) ^ 2 := by
  have hsp0 := rectMatInvF2IPSCert_spec n (RingHom.id (ZMod 2)) (fun _ => 0)
  let axs := cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)
  let W := 8 * n + 2
  have hM : axs.length = ((n + 1) * (n + 1)) * W := by
    dsimp only [axs, cnfToPolySystem]; rw [List.length_map, (genMatInvF2CNF_len_width (n + 1) n).1]
  have hM_raw : (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)).length =
      ((n + 1) * (n + 1)) * W := hM
  let π : IPSProof (ZMod 2) axs :=
    mkIPSProof_of_evalHom axs (rectMatInvF2IPSCert n)
      (fun {S} _ ι xyz hy0 => by
        have hsp := rectMatInvF2IPSCert_spec n ι xyz
        rw [hsp.2.2.2]
        have hY0 : (Matrix.of fun i j : Fin (n + 1) =>
            ((List.finRange W).map fun t => xyz ⟨genMatInvVars (n + 1) n +
              (rectFlat i j).val * W + t.val, by
                have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
                have hmul := Nat.mul_le_mul_right W hu
                rw [Nat.succ_mul] at hmul; omega⟩).sum) = 0 := by
          ext i j
          dsimp only [Matrix.of_apply, Matrix.zero_apply]
          have hzero : ((List.finRange W).map fun t : Fin W =>
              xyz ⟨genMatInvVars (n + 1) n + (rectFlat i j).val * W + t.val, by
                have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
                have hmul := Nat.mul_le_mul_right W hu
                rw [Nat.succ_mul] at hmul; omega⟩) = (List.finRange W).map (fun _ => (0 : S)) := by
            refine List.map_congr_left fun t _ => ?_
            have hlt : (rectFlat i j).val * W + t.val < axs.length := by
              have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul; omega
            simpa only [Nat.add_assoc] using hy0 ⟨(rectFlat i j).val * W + t.val, hlt⟩
          rw [hzero]
          simp
        dsimp only [W] at hY0 ⊢
        rw [hY0, add_zero, Matrix.det_one, sub_self])
      (fun {S} _ ι x xyz _ hy => by
        have hsp := rectMatInvF2IPSCert_spec n ι xyz
        rw [hsp.2.2.2]
        let A : Matrix (Fin (n + 1)) (Fin n) S := Matrix.of fun p k => x (genVarA p k)
        let B : Matrix (Fin n) (Fin (n + 1)) S := Matrix.of fun k q => x (genVarB k q)
        have hY_eq : (Matrix.of fun i j : Fin (n + 1) =>
            ((List.finRange W).map fun t => xyz ⟨genMatInvVars (n + 1) n +
              (rectFlat i j).val * W + t.val, by
                have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
                have hmul := Nat.mul_le_mul_right W hu
                rw [Nat.succ_mul] at hmul; omega⟩).sum) =
            (A * B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) - 1 := by
          ext i j
          dsimp only [Matrix.of_apply]
          have hcell := genCellClauses_sum_evalHom ι (n + 1) n i j x
          rw [← hcell]
          have hcl_len : (genCellClauses (n + 1) n i j).length = W :=
            (genCellClauses_len_width (n + 1) n i j).1
          refine congrArg List.sum (List.ext_getElem (by simp [hcl_len]) fun idx h1 h2 => ?_)
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have hidxW : idx < W := by simpa only [List.length_map, List.length_finRange] using h1
          let t : Fin W := ⟨idx, hidxW⟩
          have hlt_ax : (rectFlat i j).val * W + idx < axs.length := by
            have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
            have hmul := Nat.mul_le_mul_right W hu
            rw [Nat.succ_mul] at hmul; omega
          have hy_get := hy ⟨(rectFlat i j).val * W + idx, hlt_ax⟩
          have hxyz_eq : xyz ⟨genMatInvVars (n + 1) n + (rectFlat i j).val * W + idx, by
              have hu : (rectFlat i j).val + 1 ≤ (n + 1) * (n + 1) := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul; omega⟩ =
              (axs[(rectFlat i j).val * W + idx]'hlt_ax).evalHom ι x :=
            (congrArg xyz (Fin.ext (by dsimp only; omega))).trans hy_get
          rw [hxyz_eq]
          let rcnf := rectMatInvF2CNF n
          have hlt_cnf : (rectFlat i j).val * W + idx < rcnf.length := by
            dsimp only [axs, rcnf, cnfToPolySystem] at hlt_ax
            rwa [List.length_map] at hlt_ax
          have hax_get : axs[(rectFlat i j).val * W + idx]'hlt_ax =
              clauseToCircuit (ZMod 2) (rcnf[(rectFlat i j).val * W + idx]'hlt_cnf) := by
            simp only [axs, rcnf, cnfToPolySystem, List.getElem_map]
          rw [hax_get]
          have hslice := flatMap_uniform_slice
            (fun u : Fin ((n + 1) * (n + 1)) =>
              genCellClauses (n + 1) n (unflatSq u).1 (unflatSq u).2)
            (fun u => (genCellClauses_len_width (n + 1) n (unflatSq u).1 (unflatSq u).2).1)
            (rectFlat i j) t hlt_cnf
          dsimp only [rcnf, rectMatInvF2CNF, genMatInvF2CNF, t] at hslice ⊢
          rw [hslice]
          simp only [unflatSq_rectFlat]
        dsimp only [W] at hY_eq ⊢
        rw [hY_eq]
        have h1AB : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) +
            ((A * B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) - 1) = A * B := by abel
        rw [h1AB, det_rect_mul_eq_zero A B, sub_zero])
  exact ⟨π, hsp0.1, hsp0.2.1, hsp0.2.2.1⟩

private theorem evalHom_clauseToCircuit_liftClause {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    {n k : Nat} (c : Clause n) (x : Fin (n + k) → S) :
    (clauseToCircuit (ZMod 2) (liftClause k c)).evalHom ι x =
      (clauseToCircuit (ZMod 2) c).evalHom ι (fun v => x (Fin.castAdd k v)) := by
  rw [evalHom_clauseToCircuit, evalHom_clauseToCircuit, liftClause, List.map_map]
  rfl

private structure HM1F2VarsOut (N n : Nat) where
  b : AlgBuilder (ZMod 2) N
  wA : Matrix (Fin n) (Fin n) Nat
  wB : Matrix (Fin n) (Fin n) Nat
  wY : Matrix (Fin n) (Fin n) Nat
  wyb : Nat
  w1Y : Matrix (Fin n) (Fin n) Nat

private def emitHM1F2Vars (n : Nat) (i₀ j₀ : Fin n) :
    HM1F2VarsOut
      (hm1F2Vars n + (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length + hm1F2Vars n) n :=
  let V := hm1F2Vars n
  let M := (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length
  let W := 8 * n + 2
  have hM : M = (n * n + 1) * W := by
    dsimp only [M, cnfToPolySystem]; rw [List.length_map, (matInvF2CNF_len_width n i₀ j₀).1]
  let N := V + M + V
  let b0 := AlgBuilder.init (ZMod 2) N
  let sA := emitMatFromFn n n (fun b p q =>
    b.emitVar ⟨(genVarA p q).val, by have := (genVarA p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩) b0
  let sB := emitMatFromFn n n (fun b p q =>
    b.emitVar ⟨(genVarB p q).val, by have := (genVarB p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩) sA.1
  let sY := emitMatFromFn n n (fun b i j =>
    emitBlockSum (V + (rectFlat i j).val * W) W (by
      have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
      have hmul := Nat.mul_le_mul_right W hu
      rw [Nat.succ_mul] at hmul
      have hnn : n * n * W + W = (n * n + 1) * W := by ring
      dsimp only [N]; omega) b) sB.1
  let syb := emitBlockSum (V + (n * n) * W) W (by
    have hnn : n * n * W + W = (n * n + 1) * W := by ring
    dsimp only [N]; omega) sY.1
  let s1Y := emitMatFromFn n n (fun b i j =>
    b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) syb.1
  ⟨s1Y.1, sA.2, sB.2, sY.2, syb.2, s1Y.2⟩

private theorem emitHM1F2Vars_spec {S : Type} [CommRing S] (n : Nat) (i₀ j₀ : Fin n)
    (ι : ZMod 2 →+* S)
    (xyz : Fin (hm1F2Vars n + (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length +
      hm1F2Vars n) → S) :
    let V := hm1F2Vars n
    let W := 8 * n + 2
    let hM : (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length = (n * n + 1) * W := by
      dsimp only [cnfToPolySystem]; rw [List.length_map, (matInvF2CNF_len_width n i₀ j₀).1]
    let v := emitHM1F2Vars n i₀ j₀
    let L := Nat.log2 (n + 2) + 1
    let Ymat : Matrix (Fin n) (Fin n) S := Matrix.of fun i j =>
      ((List.finRange W).map fun t => xyz ⟨V + (rectFlat i j).val * W + t.val, by
        have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
        have hmul := Nat.mul_le_mul_right W hu
        rw [Nat.succ_mul] at hmul
        have hnn : n * n * W + W = (n * n + 1) * W := by ring
        omega⟩).sum
    v.b.Seeded ∧
    v.b.gates.length ≤ 3 + 3 * (n * n) + (n * n + 1) * (2 * W) ∧
    evalWireMat v.b ι xyz v.wA = (Matrix.of fun p q =>
      xyz ⟨(genVarA p q).val, by have := (genVarA p q).isLt; dsimp only [V, hm1F2Vars]; omega⟩) ∧
    evalWireMat v.b ι xyz v.wB = (Matrix.of fun p q =>
      xyz ⟨(genVarB p q).val, by have := (genVarB p q).isLt; dsimp only [V, hm1F2Vars]; omega⟩) ∧
    evalWireMat v.b ι xyz v.wY = Ymat ∧
    v.b.evalWire ι xyz v.wyb =
      ((List.finRange W).map fun t => xyz ⟨V + (n * n) * W + t.val, by
        have hnn : n * n * W + W = (n * n + 1) * W := by ring
        omega⟩).sum ∧
    evalWireMat v.b ι xyz v.w1Y = 1 + Ymat ∧
    MatWireBounded v.b 1 0 v.wA ∧
    MatWireBounded v.b 1 0 v.wB ∧
    MatWireBounded v.b 1 (L + 3) v.wY ∧
    WireBounded v.b 1 (L + 3) v.wyb ∧
    MatWireBounded v.b 1 (L + 4) v.w1Y := by
  intro V W hM v L Ymat
  let M := (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length
  let N := V + M + V
  have hlogW : Nat.log2 W + 1 ≤ L + 3 := by
    have := log2_eight_add_two_le n
    dsimp only [W, L]; omega
  dsimp only [v, emitHM1F2Vars]
  have hs0 : (AlgBuilder.init (ZMod 2) N).Seeded := AlgBuilder.IsPrefix.refl _
  have hg0 : (AlgBuilder.init (ZMod 2) N).gates.length = 3 := rfl
  have hA := emitVarMat_wb hs0 (fun (p q : Fin n) =>
    (⟨(genVarA p q).val, by have := (genVarA p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩ :
      Fin N)) ι xyz
  let sA := emitMatFromFn n n (fun b p q =>
    b.emitVar ⟨(genVarA p q).val, by
      have := (genVarA p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩)
    (AlgBuilder.init (ZMod 2) N)
  have hsA : sA.1.Seeded := hs0.mono hA.1
  have hB := emitVarMat_wb hsA (fun (p q : Fin n) =>
    (⟨(genVarB p q).val, by have := (genVarB p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩ :
      Fin N)) ι xyz
  let sB := emitMatFromFn n n (fun b p q =>
    b.emitVar ⟨(genVarB p q).val, by
      have := (genVarB p q).isLt; dsimp only [N, V, hm1F2Vars]; omega⟩) sA.1
  have hsB : sB.1.Seeded := hsA.mono hB.1
  have hbndY : ∀ i j : Fin n, (V + (rectFlat i j).val * W) + W ≤ N := fun i j => by
    have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
    have hmul := Nat.mul_le_mul_right W hu
    rw [Nat.succ_mul] at hmul
    have hnn : n * n * W + W = (n * n + 1) * W := by ring
    dsimp only [N]; omega
  have hY := emitMatFromFn_wb
    (fun b (i j : Fin n) => emitBlockSum (V + (rectFlat i j).val * W) W (hbndY i j) b)
    (fun b₂ i j w => b₂.evalWire ι xyz w = Ymat i j ∧ WireBounded b₂ 1 (L + 3) w)
    (fun i j w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι xyz).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    (2 * W) hsB
    (fun {b'} i j _ hs' => by
      have hb := emitBlockSum_spec (V + (rectFlat i j).val * W) W (hbndY i j) hs' ι xyz
      refine ⟨hb.1, hb.2.1, ?_, hb.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) hlogW⟩
      rw [hb.2.2.1]; rfl)
  let sY := emitMatFromFn n n
    (fun b i j => emitBlockSum (V + (rectFlat i j).val * W) W (hbndY i j) b) sB.1
  have hsY : sY.1.Seeded := hsB.mono hY.1
  have hbndB : (V + (n * n) * W) + W ≤ N := by
    have hnn : n * n * W + W = (n * n + 1) * W := by ring
    dsimp only [N]; omega
  have hyb := emitBlockSum_spec (V + (n * n) * W) W hbndB hsY ι xyz
  let syb := emitBlockSum (V + (n * n) * W) W hbndB sY.1
  have hsyb : syb.1.Seeded := hsY.mono hyb.1
  have hY_ev : evalWireMat sY.1 ι xyz sY.2 = Ymat := by ext i j; exact (hY.2.2 i j).1
  have hY_wb : MatWireBounded syb.1 1 (L + 3) sY.2 :=
    fun i j => ((hY.2.2 i j).2).mono hyb.1 (Nat.le_refl _) (Nat.le_refl _)
  have h1Y := emitOneAddMat_wb hsyb hY_wb ι xyz
  let s1Y := emitMatFromFn n n (fun b i j => b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) syb.1
  have hpA : sA.1.IsPrefix s1Y.1 := hB.1.trans (hY.1.trans (hyb.1.trans h1Y.1))
  have hpB : sB.1.IsPrefix s1Y.1 := hY.1.trans (hyb.1.trans h1Y.1)
  have hpY : sY.1.IsPrefix s1Y.1 := hyb.1.trans h1Y.1
  refine ⟨hsyb.mono h1Y.1, ?_,
    (evalWireMat_mono hpA hA.2.2.2 ι xyz).trans hA.2.2.1,
    (evalWireMat_mono hpB hB.2.2.2 ι xyz).trans hB.2.2.1,
    (evalWireMat_mono hpY (fun i j => (hY.2.2 i j).2) ι xyz).trans hY_ev,
    (h1Y.1.evalWire_eq hyb.2.2.2.lt ι xyz).trans hyb.2.2.1,
    by rw [h1Y.2.2.1, evalWireMat_mono hyb.1 (fun i j => (hY.2.2 i j).2) ι xyz, hY_ev],
    hA.2.2.2.mono hpA (Nat.le_refl _) (Nat.le_refl _),
    hB.2.2.2.mono hpB (Nat.le_refl _) (Nat.le_refl _),
    hY_wb.mono h1Y.1 (Nat.le_refl _) (Nat.le_refl _),
    hyb.2.2.2.mono h1Y.1 (Nat.le_refl _) hlogW,
    by have hb := h1Y.2.2.2; rw [Nat.max_self] at hb; exact hb⟩
  have hA_len : sA.1.gates.length ≤ 3 + n * n := by simpa only [hg0] using hA.2.1
  calc s1Y.1.gates.length
      ≤ syb.1.gates.length + n * n := h1Y.2.1
    _ ≤ (sY.1.gates.length + 2 * W) + n * n := by gcongr; exact hyb.2.1
    _ ≤ ((sB.1.gates.length + n * n * (2 * W)) + 2 * W) + n * n := by gcongr; exact hY.2.1
    _ ≤ (((sA.1.gates.length + n * n) + n * n * (2 * W)) + 2 * W) + n * n := by
        gcongr; exact hB.2.1
    _ ≤ ((((3 + n * n) + n * n) + n * n * (2 * W)) + 2 * W) + n * n := by gcongr
    _ = 3 + 3 * (n * n) + (n * n + 1) * (2 * W) := by ring

/-- Explicit `O(log² n)`-depth Hrubeš–Tzameret `IPS` certificate circuit refuting
`matInvF2CNF n i₀ j₀` over `ZMod 2`. -/
def matInvF2IPSCert (n : Nat) (i₀ j₀ : Fin n) :
    AlgCircuit (ZMod 2)
      (hm1F2Vars n + (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length + hm1F2Vars n) :=
  let v := emitHM1F2Vars n i₀ j₀
  let sDetB := emitBerkowitzDet v.b v.wB
  let sAdjA := emitBerkowitzAdj sDetB.1 v.wA
  let sAdjY := emitMatMul sAdjA.1 sAdjA.2 v.wY
  let sAdjYA := emitMatMul sAdjY.1 sAdjY.2 v.wA
  let sTerm1 := sAdjYA.1.emitMul sDetB.2 (sAdjYA.2 i₀ j₀)
  let sDet1Y := emitBerkowitzDet sTerm1.1 v.w1Y
  let sDet1YSub := sDet1Y.1.emitSub sDet1Y.2 1
  let sBA := emitDotProd v.wB v.wA i₀ j₀ sDet1YSub.1
  let sBASub := sBA.1.emitSub sBA.2 (if i₀ = j₀ then 1 else 0)
  let sTerm2 := sBASub.1.emitMul sDet1YSub.2 sBASub.2
  let sDiff := sTerm2.1.emitSub sTerm1.2 sTerm2.2
  let sOut := sDiff.1.emitSub sDiff.2 v.wyb
  sOut.1.toCircuit sOut.2

private def emitHM1F2CoreA {N n : Nat} (i₀ j₀ : Fin n)
    (b : AlgBuilder (ZMod 2) N) (wA wB wY : Matrix (Fin n) (Fin n) Nat) :
    AlgBuilder (ZMod 2) N × Nat :=
  let sDetB := emitBerkowitzDet b wB
  let sAdjA := emitBerkowitzAdj sDetB.1 wA
  let sAdjY := emitMatMul sAdjA.1 sAdjA.2 wY
  let sAdjYA := emitMatMul sAdjY.1 sAdjY.2 wA
  sAdjYA.1.emitMul sDetB.2 (sAdjYA.2 i₀ j₀)

private theorem emitHM1F2CoreA_spec {S : Type} [CommRing S] {N n : Nat} (i₀ j₀ : Fin n)
    {b : AlgBuilder (ZMod 2) N} (hs : b.Seeded) {wA wB wY : Matrix (Fin n) (Fin n) Nat}
    (hA : MatWireBounded b 1 0 wA) (hB : MatWireBounded b 1 0 wB)
    (hY : MatWireBounded b 1 (Nat.log2 (n + 2) + 4) wY)
    (ι : ZMod 2 →+* S) (x : Fin N → S) :
    let res := emitHM1F2CoreA i₀ j₀ b wA wB wY
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1 ∧
    res.1.evalWire ι x res.2 =
      (evalWireMat b ι x wB).det *
        ((evalWireMat b ι x wA).adjugate * evalWireMat b ι x wY * evalWireMat b ι x wA) i₀ j₀ ∧
    WireBounded res.1 (18 * (n + 2) ^ 2 + 2) (19 * L ^ 2 + 1) res.2 := by
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hlog_n : Nat.log2 n ≤ L - 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp [L]
    · exact Nat.le_sub_one_of_lt (Nat.lt_succ_of_le
        ((Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hn0) (by omega))))
  dsimp only [emitHM1F2CoreA]
  have hDetB := emitBerkowitzDet_spec hs hB ι x
  let sDetB := emitBerkowitzDet b wB
  have hsDetB : sDetB.1.Seeded := hs.mono hDetB.1
  have hAdjA := emitBerkowitzAdj_spec hsDetB (hA.mono hDetB.1 (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sAdjA := emitBerkowitzAdj sDetB.1 wA
  have hsAdjA : sAdjA.1.Seeded := hsDetB.mono hAdjA.1
  have hY' : MatWireBounded sAdjA.1 1 (L + 3) wY :=
    hY.mono (hDetB.1.trans hAdjA.1) (Nat.le_refl _) (by dsimp only [L]; omega)
  have hAdjY := emitMatMul_spec hsAdjA hAdjA.2.2.2 hY' ι x
  let sAdjY := emitMatMul sAdjA.1 sAdjA.2 wY
  have hsAdjY : sAdjY.1.Seeded := hsAdjA.mono hAdjY.1
  have hAdjYA := emitMatMul_spec hsAdjY hAdjY.2.2.2
    (hA.mono (hDetB.1.trans (hAdjA.1.trans hAdjY.1)) (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sAdjYA := emitMatMul sAdjY.1 sAdjY.2 wA
  have hp_det_aya : sDetB.1.IsPrefix sAdjYA.1 := hAdjA.1.trans (hAdjY.1.trans hAdjYA.1)
  have hDetB_wb : WireBounded sAdjYA.1 (8 * (n + 2) ^ 2) (10 * L ^ 2) sDetB.2 := by
    have hb := hDetB.2.2.2; rw [Nat.mul_one, Nat.zero_add] at hb
    exact hb.mono hp_det_aya (Nat.le_refl _) (Nat.le_refl _)
  have hAYA_ij : WireBounded sAdjYA.1 (10 * (n + 2) ^ 2 + 2) (19 * L ^ 2) (sAdjYA.2 i₀ j₀) := by
    refine (hAdjYA.2.2.2 i₀ j₀).mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    dsimp only [L] at *; omega
  have hT1 := emitMul_wb sAdjYA.1 hDetB_wb hAYA_ij ι x
  refine ⟨hDetB.1.trans (hp_det_aya.trans hT1.1), ?_, ?_, ?_⟩
  · calc (sAdjYA.1.emitMul sDetB.2 (sAdjYA.2 i₀ j₀)).1.gates.length
        = sAdjYA.1.gates.length + 1 := hT1.2.1
      _ ≤ (sAdjY.1.gates.length + 2 * n * n * n) + 1 := by gcongr; exact hAdjYA.2.1
      _ ≤ ((sAdjA.1.gates.length + 2 * n * n * n) + 2 * n * n * n) + 1 := by
          gcongr; exact hAdjY.2.1
      _ ≤ (((sDetB.1.gates.length + 28 * (n + 2) ^ 5) + 2 * n * n * n) + 2 * n * n * n) + 1 := by
          gcongr; exact hAdjA.2.1
      _ ≤ ((((b.gates.length + 17 * (n + 2) ^ 5) + 28 * (n + 2) ^ 5) +
            2 * n * n * n) + 2 * n * n * n) + 1 := by gcongr; exact hDetB.2.1
      _ = b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1 := by ring
  · rw [hT1.2.2.1, hp_det_aya.evalWire_eq hDetB.2.2.2.lt ι x, hDetB.2.2.1]
    have haya_ev : sAdjYA.1.evalWire ι x (sAdjYA.2 i₀ j₀) =
        (evalWireMat sAdjYA.1 ι x sAdjYA.2) i₀ j₀ := rfl
    rw [haya_ev, hAdjYA.2.2.1, hAdjY.2.2.1, hAdjA.2.2.1,
      evalWireMat_mono hDetB.1 hA ι x,
      evalWireMat_mono (hDetB.1.trans hAdjA.1) hY ι x,
      evalWireMat_mono (hDetB.1.trans (hAdjA.1.trans hAdjY.1)) hA ι x]
  · refine hT1.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    dsimp only [L] at *; omega

private def emitHM1F2CoreB {N n : Nat} (i₀ j₀ : Fin n)
    (b : AlgBuilder (ZMod 2) N) (wA wB w1Y : Matrix (Fin n) (Fin n) Nat) :
    AlgBuilder (ZMod 2) N × Nat :=
  let sDet1Y := emitBerkowitzDet b w1Y
  let sDet1YSub := sDet1Y.1.emitSub sDet1Y.2 1
  let sBA := emitDotProd wB wA i₀ j₀ sDet1YSub.1
  let sBASub := sBA.1.emitSub sBA.2 (if i₀ = j₀ then 1 else 0)
  sBASub.1.emitMul sDet1YSub.2 sBASub.2

private theorem emitHM1F2CoreB_spec {S : Type} [CommRing S] {N n : Nat} (i₀ j₀ : Fin n)
    {b : AlgBuilder (ZMod 2) N} (hs : b.Seeded) {wA wB w1Y : Matrix (Fin n) (Fin n) Nat}
    (hA : MatWireBounded b 1 0 wA) (hB : MatWireBounded b 1 0 wB)
    (h1Y : MatWireBounded b 1 (Nat.log2 (n + 2) + 5) w1Y)
    (ι : ZMod 2 →+* S) (x : Fin N → S) :
    let res := emitHM1F2CoreB i₀ j₀ b wA wB w1Y
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5 ∧
    res.1.evalWire ι x res.2 =
      ((evalWireMat b ι x w1Y).det - 1) *
        (evalWireMat b ι x wB * evalWireMat b ι x wA - 1) i₀ j₀ ∧
    WireBounded res.1 (8 * (n + 2) ^ 2 + 2) (18 * L ^ 2) res.2 := by
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hp2_pos : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
  have hlog_n : Nat.log2 n ≤ L - 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp [L]
    · exact Nat.le_sub_one_of_lt (Nat.lt_succ_of_le
        ((Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hn0) (by omega))))
  dsimp only [emitHM1F2CoreB]
  have hDet1Y := emitBerkowitzDet_spec hs h1Y ι x
  let sDet1Y := emitBerkowitzDet b w1Y
  have hsDet1Y : sDet1Y.1.Seeded := hs.mono hDet1Y.1
  have hbase1Y := seeded_base_wb hsDet1Y 1 0 ι x
  have hDet1YSub := emitSub_wb hsDet1Y hDet1Y.2.2.2 hbase1Y.2.2.2.2.1 ι x
  let sDet1YSub := sDet1Y.1.emitSub sDet1Y.2 1
  have hsSub : sDet1YSub.1.Seeded := hsDet1Y.mono hDet1YSub.1
  have hp_sub : b.IsPrefix sDet1YSub.1 := hDet1Y.1.trans hDet1YSub.1
  have hBA := emitDotProd_wb hsSub
    (hB.mono hp_sub (Nat.le_refl _) (Nat.le_refl _))
    (hA.mono hp_sub (Nat.le_refl _) (Nat.le_refl _)) i₀ j₀ ι x
  let sBA := emitDotProd wB wA i₀ j₀ sDet1YSub.1
  have hsBA : sBA.1.Seeded := hsSub.mono hBA.1
  have hbaseBA := seeded_base_wb hsBA 1 0 ι x
  have hwIdBA : WireBounded sBA.1 1 0 (if i₀ = j₀ then 1 else 0) := by
    by_cases h : i₀ = j₀ <;> simp [h, hbaseBA.2.2.2.1, hbaseBA.2.2.2.2.1]
  have hBASub := emitSub_wb hsBA hBA.2.2.2 hwIdBA ι x
  let sBASub := sBA.1.emitSub sBA.2 (if i₀ = j₀ then 1 else 0)
  have hSub_wb : WireBounded sBASub.1 (8 * (n + 2) ^ 2) (17 * L ^ 2) sDet1YSub.2 :=
    hDet1YSub.2.2.2.mono (hBA.1.trans hBASub.1) (by omega)
      (by dsimp only [L] at *; omega)
  have hBAS_wb : WireBounded sBASub.1 2 (L + 3) sBASub.2 :=
    hBASub.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) (by omega)
  have hT2 := emitMul_wb sBASub.1 hSub_wb hBAS_wb ι x
  refine ⟨hp_sub.trans (hBA.1.trans (hBASub.1.trans hT2.1)), ?_, ?_, ?_⟩
  · calc (sBASub.1.emitMul sDet1YSub.2 sBASub.2).1.gates.length
        = sBASub.1.gates.length + 1 := hT2.2.1
      _ = sBA.1.gates.length + 2 + 1 := by rw [hBASub.2.1]
      _ ≤ (sDet1YSub.1.gates.length + 2 * n) + 2 + 1 := by gcongr; exact hBA.2.1
      _ = (sDet1Y.1.gates.length + 2 + 2 * n) + 2 + 1 := by rw [hDet1YSub.2.1]
      _ ≤ ((b.gates.length + 17 * (n + 2) ^ 5) + 2 + 2 * n) + 2 + 1 := by
          gcongr; exact hDet1Y.2.1
      _ = b.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5 := by ring
  · rw [hT2.2.2.1, (hBA.1.trans hBASub.1).evalWire_eq hDet1YSub.2.2.2.lt ι x,
      hDet1YSub.2.2.1, hbase1Y.2.1, hDet1Y.2.2.1, hBASub.2.2.1, hBA.2.2.1,
      evalWireMat_mono hp_sub hB ι x, evalWireMat_mono hp_sub hA ι x]
    have hba_sub : (evalWireMat b ι x wB * evalWireMat b ι x wA) i₀ j₀ -
        sBA.1.evalWire ι x (if i₀ = j₀ then 1 else 0) =
        (evalWireMat b ι x wB * evalWireMat b ι x wA - 1) i₀ j₀ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      by_cases h : i₀ = j₀ <;> simp [h, hbaseBA.1, hbaseBA.2.1]
    rw [hba_sub]
  · refine hT2.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    dsimp only [L] at *; omega

private theorem matInvF2IPSCert_eq_core (n : Nat) (i₀ j₀ : Fin n) :
    matInvF2IPSCert n i₀ j₀ =
      (let v := emitHM1F2Vars n i₀ j₀
       let sT1 := emitHM1F2CoreA i₀ j₀ v.b v.wA v.wB v.wY
       let sT2 := emitHM1F2CoreB i₀ j₀ sT1.1 v.wA v.wB v.w1Y
       let sDiff := sT2.1.emitSub sT1.2 sT2.2
       let sOut := sDiff.1.emitSub sDiff.2 v.wyb
       sOut.1.toCircuit sOut.2) := rfl

private theorem matInvF2IPSCert_spec {S : Type} [CommRing S] (n : Nat) (i₀ j₀ : Fin n)
    (ι : ZMod 2 →+* S)
    (xyz : Fin (hm1F2Vars n + (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length +
      hm1F2Vars n) → S) :
    let V := hm1F2Vars n
    let W := 8 * n + 2
    let hM : (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length = (n * n + 1) * W := by
      dsimp only [cnfToPolySystem]; rw [List.length_map, (matInvF2CNF_len_width n i₀ j₀).1]
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
      xyz ⟨(genVarA p q).val, by have := (genVarA p q).isLt; dsimp only [V, hm1F2Vars]; omega⟩
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
      xyz ⟨(genVarB p q).val, by have := (genVarB p q).isLt; dsimp only [V, hm1F2Vars]; omega⟩
    let Y : Matrix (Fin n) (Fin n) S := Matrix.of fun i j =>
      ((List.finRange W).map fun t => xyz ⟨V + (rectFlat i j).val * W + t.val, by
        have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
        have hmul := Nat.mul_le_mul_right W hu
        rw [Nat.succ_mul] at hmul
        have hnn : n * n * W + W = (n * n + 1) * W := by ring
        omega⟩).sum
    let yb : S := ((List.finRange W).map fun t => xyz ⟨V + (n * n) * W + t.val, by
        have hnn : n * n * W + W = (n * n + 1) * W := by ring
        omega⟩).sum
    let C := matInvF2IPSCert n i₀ j₀
    C.size ≤ 90 * (n + 2) ^ 5 ∧
    C.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    C.formalDegree ≤ 20 * (n + 2) ^ 2 ∧
    C.evalHom ι xyz =
      (B.det * (A.adjugate * Y * A) i₀ j₀ - ((1 + Y).det - 1) * (B * A - 1) i₀ j₀) - yb := by
  intro V W hM A B Y yb C
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hp2_ge : 4 ≤ (n + 2) ^ 2 := by nlinarith
  rw [show C = matInvF2IPSCert n i₀ j₀ from rfl, matInvF2IPSCert_eq_core]
  let v := emitHM1F2Vars n i₀ j₀
  obtain ⟨hsv, hgv, hevA, hevB, hevY, hevyb, hev1Y, hwbA, hwbB, hwbY, hwbyb, hwb1Y⟩ :=
    emitHM1F2Vars_spec n i₀ j₀ ι xyz
  have hT1 := emitHM1F2CoreA_spec i₀ j₀ hsv hwbA hwbB
    (hwbY.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) (by omega)) ι xyz
  let sT1 := emitHM1F2CoreA i₀ j₀ v.b v.wA v.wB v.wY
  have hsT1 : sT1.1.Seeded := hsv.mono hT1.1
  have hT2 := emitHM1F2CoreB_spec i₀ j₀ hsT1
    (hwbA.mono hT1.1 (Nat.le_refl _) (Nat.le_refl _))
    (hwbB.mono hT1.1 (Nat.le_refl _) (Nat.le_refl _))
    (hwb1Y.mono hT1.1 (Nat.le_refl _) (by omega)) ι xyz
  let sT2 := emitHM1F2CoreB i₀ j₀ sT1.1 v.wA v.wB v.w1Y
  have hsT2 : sT2.1.Seeded := hsT1.mono hT2.1
  have hDiff := emitSub_wb hsT2
    (hT1.2.2.2.mono hT2.1 (Nat.le_refl _) (Nat.le_refl _)) hT2.2.2.2 ι xyz
  let sDiff := sT2.1.emitSub sT1.2 sT2.2
  have hp_v_diff : v.b.IsPrefix sDiff.1 := hT1.1.trans (hT2.1.trans hDiff.1)
  have hOut := emitSub_wb (hsT2.mono hDiff.1) hDiff.2.2.2
    (hwbyb.mono hp_v_diff (Nat.le_refl _) (Nat.le_refl _)) ι xyz
  let sOut := sDiff.1.emitSub sDiff.2 v.wyb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep : sOut.1.gates.length + 1 ≤
        (3 + 3 * (n * n) + (n * n + 1) * (2 * W)) +
          62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 11 := by
      calc sOut.1.gates.length + 1
          = sDiff.1.gates.length + 2 + 1 := by rw [hOut.2.1]
        _ = sT2.1.gates.length + 2 + 2 + 1 := by rw [hDiff.2.1]
        _ ≤ (sT1.1.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 2 + 1 := by
            gcongr; exact hT2.2.1
        _ ≤ ((v.b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1) +
              17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 2 + 1 := by gcongr; exact hT1.2.1
        _ ≤ (((3 + 3 * (n * n) + (n * n + 1) * (2 * W)) + 45 * (n + 2) ^ 5 +
              4 * (n * n * n) + 1) + 17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 2 + 1 := by gcongr
        _ = (3 + 3 * (n * n) + (n * n + 1) * (2 * W)) +
              62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 11 := by ring
    have hp5 : 32 ≤ (n + 2) ^ 5 := by
      calc 32 = 2 * 2 * 2 * 2 * 2 := by ring
        _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
        _ = (n + 2) ^ 5 := by ring
    have hn2 : n * n ≤ (n + 2) ^ 5 := by
      calc n * n = n * n * 1 * 1 * 1 := by ring
        _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
        _ = (n + 2) ^ 5 := by ring
    have hn3 : n * n * n ≤ (n + 2) ^ 5 := by
      calc n * n * n = n * n * n * 1 * 1 := by ring
        _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
        _ = (n + 2) ^ 5 := by ring
    have hn1 : n ≤ (n + 2) ^ 5 := by
      calc n ≤ (n + 2) * 1 * 1 * 1 * 1 := by omega
        _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
        _ = (n + 2) ^ 5 := by ring
    have hcubes : (n * n + 1) * (2 * W) ≤ 16 * (n + 2) ^ 5 := by
      have hw : 2 * W ≤ 16 * (n + 2) := by dsimp only [W]; omega
      calc (n * n + 1) * (2 * W)
          ≤ ((n + 2) * (n + 2)) * (16 * (n + 2)) := by
            refine Nat.mul_le_mul (by nlinarith) hw
        _ = 16 * ((n + 2) * (n + 2) * (n + 2) * 1 * 1) := by ring
        _ ≤ 16 * ((n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2)) :=
            Nat.mul_le_mul_left 16 (by gcongr <;> omega)
        _ = 16 * (n + 2) ^ 5 := by ring
    refine hstep.trans ?_
    calc (3 + 3 * (n * n) + (n * n + 1) * (2 * W)) +
            62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 11
        ≤ (3 + 3 * (n + 2) ^ 5 + 16 * (n + 2) ^ 5) +
            62 * (n + 2) ^ 5 + 4 * (n + 2) ^ 5 + 2 * (n + 2) ^ 5 + 11 := by gcongr
      _ ≤ 90 * (n + 2) ^ 5 := by omega
  · rw [AlgBuilder.depth_toCircuit]
    refine hOut.2.2.2.depth_le.trans ?_
    dsimp only [L] at *; omega
  · rw [AlgBuilder.formalDegree_toCircuit]
    refine hOut.2.2.2.deg_le.trans ?_
    omega
  · rw [AlgBuilder.evalHom_toCircuit, hOut.2.2.1,
      hp_v_diff.evalWire_eq hwbyb.lt ι xyz, hevyb,
      hDiff.2.2.1, hT2.1.evalWire_eq hT1.2.2.2.lt ι xyz, hT1.2.2.1,
      hevA, hevB, hevY, hT2.2.2.1,
      evalWireMat_mono hT1.1 hwb1Y ι xyz, hev1Y,
      evalWireMat_mono hT1.1 hwbB ι xyz, hevB,
      evalWireMat_mono hT1.1 hwbA ι xyz, hevA]

/-- **Hrubeš–Tzameret (*SICOMP* 2015) `O(log² n)`-Depth `IPS_{𝔽₂}` Refutation of `matInvF2CNF`
(`ips_refutes_matInvF2CNF_poly`):**
`matInvF2CNF n i₀ j₀` (`A · B = I_n ∧ (B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}` over `𝔽₂`) admits an explicit
`IPSProof (ZMod 2)` over `cnfToPolySystem (ZMod 2)` of circuit size `≤ 90 * (n + 2)^5`, depth
`≤ 25 * (log₂(n + 2) + 1)^2`, and formal degree `≤ 20 * (n + 2)^2`. -/
theorem ips_refutes_matInvF2CNF_poly (n : Nat) (i₀ j₀ : Fin n) :
    ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)),
      π.size ≤ 90 * (n + 2) ^ 5 ∧
      π.cert.depth ≤ 25 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      π.formalDegree ≤ 20 * (n + 2) ^ 2 := by
  have hsp0 := matInvF2IPSCert_spec n i₀ j₀ (RingHom.id (ZMod 2)) (fun _ => 0)
  let axs := cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)
  let W := 8 * n + 2
  have hM : axs.length = (n * n + 1) * W := by
    dsimp only [axs, cnfToPolySystem]; rw [List.length_map, (matInvF2CNF_len_width n i₀ j₀).1]
  have hM_raw : (cnfToPolySystem (ZMod 2) (matInvF2CNF n i₀ j₀)).length =
      (n * n + 1) * W := hM
  let π : IPSProof (ZMod 2) axs :=
    mkIPSProof_of_evalHom axs (matInvF2IPSCert n i₀ j₀)
      (fun {S} _ ι xyz hy0 => by
        have hsp := matInvF2IPSCert_spec n i₀ j₀ ι xyz
        rw [hsp.2.2.2]
        have hY0 : (Matrix.of fun i j : Fin n =>
            ((List.finRange W).map fun t => xyz ⟨hm1F2Vars n + (rectFlat i j).val * W + t.val, by
              have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩).sum) = 0 := by
          ext i j
          dsimp only [Matrix.of_apply, Matrix.zero_apply]
          have hzero : ((List.finRange W).map fun t : Fin W =>
              xyz ⟨hm1F2Vars n + (rectFlat i j).val * W + t.val, by
                have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
                have hmul := Nat.mul_le_mul_right W hu
                rw [Nat.succ_mul] at hmul
                have hnn : n * n * W + W = (n * n + 1) * W := by ring
                omega⟩) = (List.finRange W).map (fun _ => (0 : S)) := by
            refine List.map_congr_left fun t _ => ?_
            have hlt : (rectFlat i j).val * W + t.val < axs.length := by
              have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega
            simpa only [Nat.add_assoc] using hy0 ⟨(rectFlat i j).val * W + t.val, hlt⟩
          rw [hzero]; simp
        have hyb0 : ((List.finRange W).map fun t : Fin W =>
            xyz ⟨hm1F2Vars n + (n * n) * W + t.val, by
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩).sum = 0 := by
          have hzero : ((List.finRange W).map fun t : Fin W =>
              xyz ⟨hm1F2Vars n + (n * n) * W + t.val, by
                have hnn : n * n * W + W = (n * n + 1) * W := by ring
                omega⟩) = (List.finRange W).map (fun _ => (0 : S)) := by
            refine List.map_congr_left fun t _ => ?_
            have hlt : (n * n) * W + t.val < axs.length := by
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega
            simpa only [Nat.add_assoc] using hy0 ⟨(n * n) * W + t.val, hlt⟩
          rw [hzero]; simp
        dsimp only [W] at hY0 hyb0 ⊢
        rw [hY0, hyb0]; simp)
      (fun {S} _ ι x xyz hx hy => by
        have hsp := matInvF2IPSCert_spec n i₀ j₀ ι xyz
        rw [hsp.2.2.2]
        let A : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
          x (Fin.castAdd (n + 1) (genVarA p q))
        let B : Matrix (Fin n) (Fin n) S := Matrix.of fun p q =>
          x (Fin.castAdd (n + 1) (genVarB p q))
        have hA_eq : (Matrix.of fun p q : Fin n =>
            xyz ⟨(genVarA p q).val, by
              have := (genVarA p q).isLt; dsimp only [hm1F2Vars]; omega⟩) = A := by
          ext p q; exact hx (Fin.castAdd (n + 1) (genVarA p q))
        have hB_eq : (Matrix.of fun p q : Fin n =>
            xyz ⟨(genVarB p q).val, by
              have := (genVarB p q).isLt; dsimp only [hm1F2Vars]; omega⟩) = B := by
          ext p q; exact hx (Fin.castAdd (n + 1) (genVarB p q))
        have hlifted_len : (liftCNF (n + 1) (genMatInvF2CNF n n)).length = (n * n) * W := by
          dsimp only [liftCNF]; rw [List.length_map, (genMatInvF2CNF_len_width n n).1]
        have hY_eq : (Matrix.of fun i j : Fin n =>
            ((List.finRange W).map fun t => xyz ⟨hm1F2Vars n + (rectFlat i j).val * W + t.val, by
              have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩).sum) = A * B - 1 := by
          ext i j
          dsimp only [Matrix.of_apply]
          have hcell := genCellClauses_sum_evalHom ι n n i j (fun v => x (Fin.castAdd (n + 1) v))
          rw [← hcell]
          have hcl_len : (genCellClauses n n i j).length = W := (genCellClauses_len_width n n i j).1
          refine congrArg List.sum (List.ext_getElem (by simp [hcl_len]) fun idx h1 h2 => ?_)
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have hidxW : idx < W := by simpa only [List.length_map, List.length_finRange] using h1
          let t : Fin W := ⟨idx, hidxW⟩
          have hlt_sub : (rectFlat i j).val * W + idx < (n * n) * W := by
            have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
            have hmul := Nat.mul_le_mul_right W hu
            rw [Nat.succ_mul] at hmul; omega
          have hlt_ax : (rectFlat i j).val * W + idx < axs.length := by
            have hnn : n * n * W + W = (n * n + 1) * W := by ring
            omega
          have hy_get := hy ⟨(rectFlat i j).val * W + idx, hlt_ax⟩
          have hxyz_eq : xyz ⟨hm1F2Vars n + (rectFlat i j).val * W + idx, by
              have hu : (rectFlat i j).val + 1 ≤ n * n := (rectFlat i j).isLt
              have hmul := Nat.mul_le_mul_right W hu
              rw [Nat.succ_mul] at hmul
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩ =
              (axs[(rectFlat i j).val * W + idx]'hlt_ax).evalHom ι x :=
            (congrArg xyz (Fin.ext (by dsimp only; omega))).trans hy_get
          rw [hxyz_eq]
          let mcnf := matInvF2CNF n i₀ j₀
          let gcnf := genMatInvF2CNF n n
          have hlt_cnf : (rectFlat i j).val * W + idx < mcnf.length := by
            dsimp only [axs, mcnf, cnfToPolySystem] at hlt_ax; rwa [List.length_map] at hlt_ax
          have hax_get : axs[(rectFlat i j).val * W + idx]'hlt_ax =
              clauseToCircuit (ZMod 2) (mcnf[(rectFlat i j).val * W + idx]'hlt_cnf) := by
            simp only [axs, mcnf, cnfToPolySystem, List.getElem_map]
          rw [hax_get]
          have hlt_gen : (rectFlat i j).val * W + idx < gcnf.length := by
            dsimp only [gcnf]; rw [(genMatInvF2CNF_len_width n n).1]; exact hlt_sub
          have hmat_get : mcnf[(rectFlat i j).val * W + idx]'hlt_cnf =
              liftClause (n + 1) (gcnf[(rectFlat i j).val * W + idx]'hlt_gen) := by
            simp only [mcnf, gcnf, matInvF2CNF, liftCNF, List.length_map, hlt_gen,
              List.getElem_append_left, List.getElem_map]
          rw [hmat_get, evalHom_clauseToCircuit_liftClause]
          have hslice := flatMap_uniform_slice
            (fun u : Fin (n * n) => genCellClauses n n (unflatSq u).1 (unflatSq u).2)
            (fun u => (genCellClauses_len_width n n (unflatSq u).1 (unflatSq u).2).1)
            (rectFlat i j) t hlt_gen
          dsimp only [gcnf, genMatInvF2CNF, t] at hslice ⊢
          rw [hslice]
          simp only [unflatSq_rectFlat]
        have hyb_eq : ((List.finRange W).map fun t : Fin W =>
            xyz ⟨hm1F2Vars n + (n * n) * W + t.val, by
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩).sum = (B * A - 1) i₀ j₀ - 1 := by
          have hbad := hm1BadEntryClauses_sum_evalHom ι n i₀ j₀ x
          rw [← hbad]
          have hbad_len : (hm1BadEntryClauses n i₀ j₀).length = W :=
            (hm1BadEntryClauses_len_width n i₀ j₀).1
          refine congrArg List.sum (List.ext_getElem (by simp [hbad_len]) fun idx h1 h2 => ?_)
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          have hidxW : idx < W := by simpa only [List.length_map, List.length_finRange] using h1
          have hlt_ax : (n * n) * W + idx < axs.length := by
            have hnn : n * n * W + W = (n * n + 1) * W := by ring
            omega
          have hy_get := hy ⟨(n * n) * W + idx, hlt_ax⟩
          have hxyz_eq : xyz ⟨hm1F2Vars n + (n * n) * W + idx, by
              have hnn : n * n * W + W = (n * n + 1) * W := by ring
              omega⟩ =
              (axs[(n * n) * W + idx]'hlt_ax).evalHom ι x :=
            (congrArg xyz (Fin.ext (by dsimp only; omega))).trans hy_get
          rw [hxyz_eq]
          let mcnf := matInvF2CNF n i₀ j₀
          let bcls := hm1BadEntryClauses n i₀ j₀
          have hlt_cnf : (n * n) * W + idx < mcnf.length := by
            dsimp only [axs, mcnf, cnfToPolySystem] at hlt_ax; rwa [List.length_map] at hlt_ax
          have hax_get : axs[(n * n) * W + idx]'hlt_ax =
              clauseToCircuit (ZMod 2) (mcnf[(n * n) * W + idx]'hlt_cnf) := by
            simp only [axs, mcnf, cnfToPolySystem, List.getElem_map]
          rw [hax_get]
          have hge : (liftCNF (n + 1) (genMatInvF2CNF n n)).length ≤ (n * n) * W + idx := by omega
          have hsub_eq : (n * n) * W + idx - (liftCNF (n + 1) (genMatInvF2CNF n n)).length = idx := by
            omega
          have hmat_get : mcnf[(n * n) * W + idx]'hlt_cnf =
              bcls[idx]'(by dsimp only [bcls]; omega) := by
            simp only [mcnf, bcls, matInvF2CNF, hge, List.getElem_append_right, hsub_eq]
          rw [hmat_get]
        dsimp only [W] at hY_eq hyb_eq ⊢
        rw [hA_eq, hB_eq, hY_eq, hyb_eq]
        have h1AB : (1 : Matrix (Fin n) (Fin n) S) + (A * B - 1) = A * B := by abel
        rw [h1AB, Matrix.det_mul, adjugate_mul_ab_sub_one_mul]
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring)
  exact ⟨π, hsp0.1, hsp0.2.1, hsp0.2.2.1⟩

end PNP.HardMatrixIdentitiesF2IPS
