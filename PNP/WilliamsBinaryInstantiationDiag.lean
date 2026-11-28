/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WilliamsTC0AndNonUniformBarrier
import PNP.WilliamsBinaryInstantiationMacros

/-!
# Concrete `BinaryMachine` Classes, Audit, Witness Compilation, and Diagonalization

This module builds the foundational `BinaryMachine` complexity definitions and diagonalization
primitives for `PNP.WilliamsBinaryInstantiation` with zero unproved assumption fields:

1. **Concrete `BinaryMachine` Nondeterministic Classes & Specification Audit (`Section 1`):**
   - Defines deterministic `InBM_DTIME`, nondeterministic `InBM_NTIME` (over self-delimiting
     `bmPairWord x y`), `InBM_NTIME_Witness`, `InBM_NE`, `InBM_NEXP`, and multi-layer
     `InMultiLayerACC0`.
   - Proves `williamsComplexitySystem_uninhabitable : WilliamsComplexitySystem → False`
     (`[propext, Quot.sound]`): the abstract `WilliamsComplexitySystem.compressed_witness_to_ntime`
     quantifies over arbitrary uncomputable `DefectCircuitSpec` and `FasterThanBruteForceSAT`
     functions without `BinaryMachine` runtime bounds, allowing a brute-force `verifyUNSAT`
     with `certLen = 0` to collapse `ntime_hierarchy`.
   - Proves concrete `BinaryMachine` inclusion (`inBM_dtime_implies_inBM_ntime_quad`) and
     eventual monotonicity (`inBM_ntime_mono_eventually`) via finite-prefix `BinaryBlock` patching.

2. **Concrete `NEXP` Succinct Truth-Table Verifier (`Section 2`):**
   - Proves `bm_nexp_verifier`: every `L ∈ InBM_NTIME (fun n => 2 ^ n)` compiles constructively
     into a `BinaryMachine`-backed `SuccinctTableVerifier` over `2 ^ (|x| + pad)`-bit tables.

3. **Concrete `BinaryMachine` Delayed Diagonalization (`Section 3`):**
   - Defines `diagLang` via Žák-style delayed complementation over intervals
     `[diagA e c, diagB e c]` and proves `diagLang_not_in_bm_ntime_witness` and
     `diagLang_not_in_bm_ntime`, separating `diagLang` from `InBM_NTIME_Witness (2^(n/3))
     (2^n / (n+2)^15)`.
   - Constructs the building-block subroutines (`diagUnpackECKBlock`, `diagClassifyBlock`,
     `paddedBaselineEvalBlock`) composed into `diagProg` in
     `PNP.WilliamsBinaryInstantiationHierarchy`.

**Axiom note.** Purely combinatorial/audit theorems (`williamsComplexitySystem_uninhabitable`)
depend only on `[propext, Quot.sound]`; theorems referencing `BinaryMachine.step`/`evaluate`
depend on `[propext, Classical.choice, Quot.sound]` solely via upstream `BinaryMachine.lookup`.
-/

namespace PNP.WilliamsBinaryInstantiation

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.WilliamsTC0AndNonUniformBarrier

/-- Concrete deterministic time class `DTIME(O(T(n) + n + 1))` on `BinaryMachine`. -/
def InBM_DTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c : Nat), ∀ x : Word,
    BinaryMachine.evaluate p x (c * (T x.length + x.length + 1)) = some (L x)

/-- Concrete nondeterministic time class `NTIME(O(T(n) + n + 1))` on `BinaryMachine`:
`p` halts on every `(x, y)` encoded via `bmPairWord x y` within `c * (T |x| + |x| + 1)` transitions
(so by `BinaryCrossingLowerBound.evaluate_eq_of_take_eq`, `p` inspects at most
`c * (T |x| + |x| + 1) + 1` bits of `y`), and accepts `x` iff some witness `y` makes `p` output `true`. -/
def InBM_NTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c : Nat), ∀ x : Word,
    (∀ y : Word, ∃ b : Bool,
      BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some b) ∧
    (L x = true ↔
      ∃ y : Word, BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some true)

/-- Effective witness-length bound: any witness `y` accepted by an `InBM_NTIME T` machine can be
truncated to length `≤ c * (T |x| + |x| + 1) + 1` without changing the computation, by prefix
locality (`BinaryCrossingLowerBound.evaluate_eq_of_take_eq`). -/
theorem inBM_ntime_witness_bound {T : Nat → Nat} {L : Word → Bool}
    (h : InBM_NTIME T L) :
    ∃ (p : BinaryMachine.Program) (c : Nat), ∀ x : Word,
      L x = true ↔
        ∃ y : Word, y.length ≤ c * (T x.length + x.length + 1) + 1 ∧
          BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some true := by
  rcases h with ⟨p, c, hp⟩
  refine ⟨p, c, fun x => ?_⟩
  rw [(hp x).2]
  constructor
  · rintro ⟨y, hev⟩
    let B := c * (T x.length + x.length + 1)
    let y' := y.take (B + 1)
    have htake : (bmPairWord x y).take (B + 1) = (bmPairWord x y').take (B + 1) := by
      simp only [bmPairWord, List.take_append, y', List.take_take,
        Nat.min_eq_left (Nat.sub_le _ _)]
    refine ⟨y', List.length_take_le _ _, ?_⟩
    rwa [← BinaryCrossingLowerBound.evaluate_eq_of_take_eq p htake]
  · rintro ⟨y, _, hev⟩
    exact ⟨y, hev⟩

/-- Concrete single-exponential nondeterministic time `NE = ⋃_k NTIME(2^{k(n+1)})` on `BinaryMachine`. -/
def InBM_NE (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_NTIME (fun n => 2 ^ (k * (n + 1))) L

/-- Concrete exponential nondeterministic time `NEXP = ⋃_k NTIME(2^{(n+1)^k})` on `BinaryMachine`. -/
def InBM_NEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_NTIME (fun n => 2 ^ ((n + 1) ^ k)) L

/-- Concrete non-uniform multi-layer `ACC^0` language class on `BinaryMachine` words:
constant depth `d_cap`, constant `AND`/`OR` fan-in `b_cap`, polynomial `MOD_{p^e}` fan-in,
for a prime `p` and `1 ≤ e`. -/
def InMultiLayerACC0 (L : Word → Bool) : Prop :=
  ∃ (p e d_cap b_cap c_acc k_acc : Nat),
    IsPrimeNat p ∧ 1 ≤ e ∧
    ∃ C : Nat → ACC0Circuit (p ^ e),
      ∀ n : Nat,
        (C n).varCount = n ∧
        acc0Depth (C n).gates ≤ d_cap ∧
        acc0MaxBoolFanIn (C n).gates ≤ b_cap ∧
        acc0MaxModFanIn (C n).gates ≤ c_acc * (n + 2) ^ k_acc ∧
        ∀ x : Word, x.length = n → (C n).eval x = L x

/-! ### Uninhabitability of Abstract `EasyWitnessWilliamsBridge.WilliamsComplexitySystem` -/

private theorem trivial_falsum_wellFormed (n : Nat) :
    ({ varCount := n, gates := [.falsum], output := 0 } : OracleCircuit.Circuit).WellFormed := by
  refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_⟩
  cases i with
  | zero => rfl
  | succ k => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero k)

private theorem trivial_verum_wellFormed (n : Nat) :
    ({ varCount := n, gates := [.verum], output := 0 } : OracleCircuit.Circuit).WellFormed := by
  refine ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => ?_⟩
  cases i with
  | zero => rfl
  | succ k => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero k)

private theorem trivial_falsum_encode_len (n : Nat) :
    (OracleCircuit.encode { varCount := n, gates := [.falsum], output := 0 }).length = n + 7 := by
  simp only [OracleCircuit.encode, OracleCircuit.encodeGates, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, OracleCircuit.encodeGate, List.length_append,
    OracleCircuit.unary_length, List.length_cons, List.length_nil]

private theorem trivial_verum_encode_len (n : Nat) :
    (OracleCircuit.encode { varCount := n, gates := [.verum], output := 0 }).length = n + 7 := by
  simp only [OracleCircuit.encode, OracleCircuit.encodeGates, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, OracleCircuit.encodeGate, List.length_append,
    OracleCircuit.unary_length, List.length_cons, List.length_nil]

private theorem trivial_falsum_unsat (n : Nat) :
    ¬ IsCircuitSatisfiable n { varCount := n, gates := [.falsum], output := 0 } := by
  rw [not_isCircuitSatisfiable_iff_forall_false]
  intro z _
  rfl

private theorem trivial_verum_sat (n : Nat) :
    IsCircuitSatisfiable n { varCount := n, gates := [.verum], output := 0 } := by
  rw [isCircuitSatisfiable_iff_exists]
  exact ⟨List.replicate n false, List.length_replicate, rfl⟩

private theorem t_hierarchy_lt_two_pow :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ((3 * n + 100) * (n + 1)) * (n + 1) < 2 ^ n := by
  rcases poly_lt_two_pow 103 3 with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun n hn => ?_⟩
  have hm := hm₀ n hn
  have h1 : 3 * n + 100 ≤ 103 * (n + 2) := by clear * -; omega
  have h2 : (n + 1) ≤ (n + 2) := Nat.le_succ _
  have hmul : (3 * n + 100) * (n + 1) * (n + 1) ≤ 103 * (n + 2) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
  exact Nat.lt_of_le_of_lt hmul hm

/-- **Specification Audit (`williamsComplexitySystem_uninhabitable`, `[propext, Quot.sound]`):**
The abstract `EasyWitnessWilliamsBridge.WilliamsComplexitySystem` structure is uninhabited:
its `compressed_witness_to_ntime` field quantifies universally over arbitrary `DefectCircuitSpec`
and `FasterThanBruteForceSAT` records without requiring `defect` or `verifyUNSAT` to be
computable within their claimed size/certificate bounds. Consequently, an exhaustive brute-force
`verifyUNSAT` with `certLen = 0` compresses the `ntime_hierarchy` hard language below its own
hierarchy bound, deriving `False`. Section 4 resolves this by defining `BMWilliamsComplexitySystem`
with explicit `BinaryMachine` computability bounds on `defect` and `verifyUNSAT`. -/
theorem williamsComplexitySystem_uninhabitable (sys : WilliamsComplexitySystem) : False := by
  let t_hi : Nat → Nat := fun n => (3 * n + 100) * (n + 1)
  obtain ⟨L, _, hL_not⟩ := sys.ntime_hierarchy t_hi t_hierarchy_lt_two_pow
  let V : SuccinctTableVerifier := { check := fun x _ _ => L x, sliceLocal := fun _ _ _ _ _ => rfl }
  let D_bound : Nat → Nat := fun n => n + 7
  let cF : Nat → OracleCircuit.Circuit := fun n => { varCount := n, gates := [.falsum], output := 0 }
  let cT : Nat → OracleCircuit.Circuit := fun n => { varCount := n, gates := [.verum], output := 0 }
  let ds : DefectCircuitSpec V D_bound :=
    { defect := fun x _ => if L x then cF x.length else cT x.length
      wellFormed := fun x _ _ _ => by split_ifs <;> [exact trivial_falsum_wellFormed x.length;
        exact trivial_verum_wellFormed x.length]
      varCount_eq := fun x _ _ _ => by split_ifs <;> rfl
      size_le := fun x _ _ _ => by
        dsimp only [D_bound]; split_ifs <;>
          [exact Nat.le_of_eq (trivial_falsum_encode_len _); exact Nat.le_of_eq (trivial_verum_encode_len _)]
      unsat_iff_all_valid := fun x _ _ _ => by
        dsimp only [V]
        have hq0 : List.replicate x.length false ∈ wordsOfLen x.length :=
          (mem_wordsOfLen_iff x.length _).mpr List.length_replicate
        cases hLx : L x with
        | true =>
            change ¬ IsCircuitSatisfiable x.length (cF x.length) ↔ ∀ q ∈ wordsOfLen x.length, true = true
            exact ⟨fun _ _ _ => rfl, fun _ => trivial_falsum_unsat x.length⟩
        | false =>
            change ¬ IsCircuitSatisfiable x.length (cT x.length) ↔ ∀ q ∈ wordsOfLen x.length, false = true
            exact ⟨fun h => absurd (trivial_verum_sat x.length) h,
              fun hall => by cases hall (List.replicate x.length false) hq0⟩ }
  let sat : FasterThanBruteForceSAT D_bound (fun _ => 0) :=
    { certLen := fun _ => 0, certLen_le := fun _ => Nat.le_refl 0
      verifyUNSAT := fun n _ D => !(wordsOfLen n).any (evalPure D)
      unsat_iff := fun n D _ _ _ => by
        rw [not_isCircuitSatisfiable_iff_forall_false]; constructor
        · intro hall; refine ⟨[], Nat.le_refl 0, ?_⟩
          cases hany : (wordsOfLen n).any (evalPure D) with
          | false => simp
          | true =>
              obtain ⟨z, hz, hev⟩ := List.any_eq_true.mp hany
              rw [hall z ((mem_wordsOfLen_iff n z).mp hz)] at hev; cases hev
        · rintro ⟨_, _, hver⟩ z hz
          simp only [Bool.not_eq_true'] at hver
          cases hev : evalPure D z with
          | false => rfl
          | true =>
              rw [List.any_eq_true.mpr ⟨z, (mem_wordsOfLen_iff n z).mpr hz, hev⟩] at hver; cases hver }
  let S : Nat → Nat := fun n => n + 7
  have hcomp : ∀ x : Word, L x = true ↔ ∃ xs ∈ wordsUpTo (S x.length), ∃ C : OracleCircuit.Circuit,
      OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
      ∃ π : Word, π.length ≤ sat.certLen x.length ∧ sat.verifyUNSAT x.length π (ds.defect x C) = true := fun x => by
    constructor
    · intro hLx
      refine ⟨OracleCircuit.encode (cF x.length),
        (mem_wordsUpTo_iff (S x.length) _).mpr (Nat.le_of_eq (trivial_falsum_encode_len x.length)),
        cF x.length, OracleCircuit.parse_encode _ (trivial_falsum_wellFormed x.length), rfl, ?_⟩
      exact (sat.unsat_iff x.length _ (ds.wellFormed x _ (trivial_falsum_wellFormed x.length) rfl)
        (ds.varCount_eq x _ (trivial_falsum_wellFormed x.length) rfl)
        (ds.size_le x _ (trivial_falsum_wellFormed x.length) rfl)).mp
        (by dsimp only [ds]; simp only [hLx, ↓reduceIte]; exact trivial_falsum_unsat x.length)
    · rintro ⟨xs, _, C, hp, hvc, π, hπ, hver⟩
      have hwf := OracleCircuit.parse_wellFormed xs C hp
      exact (ds.unsat_iff_all_valid x C hwf hvc).mp
        ((sat.unsat_iff x.length _ (ds.wellFormed x C hwf hvc) (ds.varCount_eq x C hwf hvc)
          (ds.size_le x C hwf hvc)).mpr ⟨π, hπ, hver⟩)
        (List.replicate x.length false) ((mem_wordsOfLen_iff x.length _).mpr List.length_replicate)
  obtain ⟨c_sim, hc_sim⟩ := sys.compressed_witness_to_ntime V L S D_bound (fun _ => 0) ds sat hcomp
  refine hL_not (sys.ntime_mono_eventually ⟨c_sim, fun n hn => ?_⟩ hc_sim)
  have h1 : c_sim * (S n + 0 + D_bound n + n + 1) ≤ c_sim * (3 * n + 100) :=
    Nat.mul_le_mul_left c_sim (by dsimp only [S, D_bound]; clear * -; omega)
  have h2 : c_sim * (3 * n + 100) ≤ (n + 1) * (3 * n + 100) := Nat.mul_le_mul_right _ (by omega)
  dsimp only [t_hi]; rw [Nat.mul_comm (3 * n + 100) (n + 1)]; exact Nat.le_trans h1 h2

/-! ### Concrete `BinaryMachine` Closure & Monotonicity Lemmas -/

/-- Rewind left `k` cells (`Block.atom 1` repeated `k` times). -/
private def moveLeftN : Nat → Block 1
  | 0 => Block.nop
  | k + 1 => (Block.atom 1).seq (moveLeftN k)

private theorem moveLeftN_len (k : Nat) : (moveLeftN k).len = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [moveLeftN, Block.seq_len, Block.atom_len, ih, Nat.add_comm 1 k]

private theorem moveLeftN_exec {p : Program} :
    ∀ (k base : Nat) (exits : Fin 1 → Nat) (xs : List Symbol) (a : Symbol) (r : List Symbol),
      xs.length = k → Installed (moveLeftN k) p base exits →
      Executes (step p) (entry (moveLeftN k) base exits, (xs.reverse, a, r)) k
        (exits 0, ([], (xs ++ a :: r).head?.getD none, (xs ++ a :: r).tail)) := by
  intro k
  induction k with
  | zero =>
      intro base exits xs a r hlen _
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hlen
      simpa only [moveLeftN, entry_nop, List.reverse_nil, List.nil_append, List.head?_cons,
        Option.getD_some, List.tail_cons] using Executes.refl _
  | succ k ih =>
      intro base exits xs a r hlen hinst
      have hne : xs ≠ [] := by intro h; subst h; simp at hlen
      have hdrop : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hys_len : xs.dropLast.length = k := by
        rw [List.length_dropLast, hlen, Nat.add_sub_cancel]
      have hleft := hinst.seq_left (Or.inl Nat.zero_lt_one)
      have hright := hinst.seq_right
      have s1 := Block.atom_exec hleft (t := (xs.reverse, a, r)) (t' :=
        (xs.dropLast.reverse, xs.getLast hne, a :: r)) (congrArg some (by
          calc
            BinaryMachine.left (xs.reverse, a, r)
                = BinaryMachine.left ((xs.dropLast ++ [xs.getLast hne]).reverse, a, r) := by
                    rw [← hdrop]
            _ = (xs.dropLast.reverse, xs.getLast hne, a :: r) := by
                    simp only [List.reverse_append, List.reverse_singleton,
                      List.singleton_append, left, List.tail_cons, List.head?_cons,
                      Option.getD_some]))
      have s2 := ih (base + 1) exits xs.dropLast (xs.getLast hne) (a :: r) hys_len hright
      have hcomb := execComp s1 s2
      have happ : xs.dropLast ++ xs.getLast hne :: a :: r = xs ++ a :: r := by
        conv_rhs => rw [hdrop]
        simp only [List.append_assoc, List.singleton_append]
      rw [Nat.add_comm 1 k, happ] at hcomb
      rw [moveLeftN, entry_seq, entry_of_pos (by decide : 0 < (Block.atom 1).len)]
      simpa only [exits1_app, Block.atom_len] using hcomb

/-- Finite decision-tree `Block 1` checking `|x| < n₀` on `encodeDelimX x ++ y`:
if `|x| < n₀`, halts immediately with `L x`; if `|x| ≥ n₀`, rewinds to cell `0` with the
tape completely unchanged and exits `0`. -/
private def patchPrefixAux : Nat → Word → (Word → Bool) → Block 1
  | 0, acc, _ => moveLeftN (2 * acc.length)
  | rem + 1, acc, L =>
      (Block.branch3 (0, 2) (0, 2) (1, 2)).seq2
        ((Block.haltBool (L acc.reverse)).retarget Fin.elim0)
        ((Block.branch3 (0, 2) (0, 2) (1, 2)).seq2
          (patchPrefixAux rem (false :: acc) L)
          (patchPrefixAux rem (true :: acc) L))

private theorem patchPrefixAux_len_pos : ∀ (rem : Nat) (acc : Word) (L : Word → Bool),
    0 < (patchPrefixAux rem acc L).len ∨ rem = 0 ∧ acc = [] := by
  intro rem acc L
  cases rem with
  | zero =>
      cases h : acc.length with
      | zero => right; exact ⟨rfl, List.eq_nil_of_length_eq_zero h⟩
      | succ k => left; rw [patchPrefixAux, moveLeftN_len]; omega
  | succ r => left; simp only [patchPrefixAux, Block.seq2_len, Block.branch3_len]; omega

private theorem encodeDelimX_append_single (w : Word) (b : Bool) :
    encodeDelimX (w ++ [b]) = (encodeDelimX w).take (2 * w.length) ++ [true, b, false, false] := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      rw [List.cons_append, encodeDelimX, encodeDelimX, List.length_cons, ih,
        show 2 * (as.length + 1) = (2 * as.length + 1) + 1 by omega,
        List.take_succ_cons, List.take_succ_cons]
      rfl

private theorem patchPrefixAux_exec {p : Program} (L : Word → Bool) :
    ∀ (rem : Nat) (acc x_suf y : Word) (base : Nat) (exits : Fin 1 → Nat),
      Installed (patchPrefixAux rem acc L) p base exits →
      let pref := (encodeDelimX acc.reverse).take (2 * acc.length)
      let tailTape := (encodeDelimX x_suf ++ y).map some
      let full := (pref.map some) ++ tailTape
      (x_suf.length < rem → ∃ t ≤ 2 * x_suf.length + 2, ∃ final, Executes (step p)
        (entry (patchPrefixAux rem acc L) base exits,
          ((pref.map some).reverse, tailTape.head?.getD none, tailTape.tail)) t final ∧
        haltOutput p final = some (L (acc.reverse ++ x_suf))) ∧
      (rem ≤ x_suf.length → Executes (step p)
        (entry (patchPrefixAux rem acc L) base exits,
          ((pref.map some).reverse, tailTape.head?.getD none, tailTape.tail))
        (4 * rem + 2 * acc.length) (exits 0, ([], full.head?.getD none, full.tail))) := by
  intro rem; induction rem with
  | zero =>
      intro acc x_suf y base exits hinst
      refine ⟨fun hlt => absurd hlt (Nat.not_lt_zero _), fun _ => ?_⟩
      let pref := ((encodeDelimX acc.reverse).take (2 * acc.length)).map some
      let tailTape := (encodeDelimX x_suf ++ y).map some
      have hlen : pref.length = 2 * acc.length := by
        rw [List.length_map, List.length_take, encodeDelimX_length, List.length_reverse]
        exact Nat.min_eq_left (Nat.le_add_right _ _)
      have hfull_eq : ((pref ++ tailTape).head?.getD none, (pref ++ tailTape).tail) =
          ((pref ++ tailTape.head?.getD none :: tailTape.tail).head?.getD none,
           (pref ++ tailTape.head?.getD none :: tailTape.tail).tail) := by
        cases x_suf <;> simp [tailTape, encodeDelimX]
      have hex := moveLeftN_exec (2 * acc.length) base exits pref (tailTape.head?.getD none) tailTape.tail hlen hinst
      rw [← hfull_eq] at hex
      simpa only [patchPrefixAux, Nat.mul_zero, Nat.zero_add, pref, tailTape, ← List.map_reverse] using hex
  | succ rem ih =>
      intro acc x_suf y base exits hinst; dsimp only [patchPrefixAux] at hinst ⊢
      obtain ⟨hbr1, hhalt, hbr2_seq⟩ := hinst.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      obtain ⟨hbr2, hp0, hp1⟩ := hbr2_seq.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      have hpref_len : ((encodeDelimX acc.reverse).take (2 * acc.length)).length = 2 * acc.length := by
        rw [List.length_take, encodeDelimX_length, List.length_reverse]; exact Nat.min_eq_left (Nat.le_add_right _ _)
      have htake_eq : ∀ b : Bool, ((encodeDelimX (b :: acc).reverse).take (2 * (b :: acc).length)).map some =
          ((encodeDelimX acc.reverse).take (2 * acc.length)).map some ++ [some true, some b] := fun b => by
        have happ := encodeDelimX_append_single acc.reverse b; rw [List.length_reverse] at happ
        rw [show (encodeDelimX (b :: acc).reverse).take (2 * (b :: acc).length) =
            (encodeDelimX acc.reverse).take (2 * acc.length) ++ [true, b] by
          rw [List.reverse_cons, List.length_cons, Nat.mul_add, Nat.mul_one, happ, List.take_append, hpref_len,
            List.take_of_length_le (by omega), show 2 * acc.length + 2 - 2 * acc.length = 2 by omega]; rfl,
          List.map_append]; rfl
      have hposB : ∀ b : Bool, 0 < (patchPrefixAux rem (b :: acc) L).len := fun b =>
        (patchPrefixAux_len_pos rem (b :: acc) L).elim id (fun h => by simp at h)
      have hpos_top : 0 < (Block.seq2 (Block.branch3 (0, 2) (0, 2) (1, 2))
          ((Block.haltBool (L acc.reverse)).retarget Fin.elim0)
          ((Block.branch3 (0, 2) (0, 2) (1, 2)).seq2 (patchPrefixAux rem (false :: acc) L)
            (patchPrefixAux rem (true :: acc) L))).len := by simp only [Block.seq2_len, Block.branch3_len]; omega
      have hpos_sub : 0 < (Block.seq2 (Block.branch3 (0, 2) (0, 2) (1, 2))
          (patchPrefixAux rem (false :: acc) L) (patchPrefixAux rem (true :: acc) L)).len := by
        simp only [Block.seq2_len, Block.branch3_len]; omega
      let pref := (encodeDelimX acc.reverse).take (2 * acc.length) |>.map some
      have stepCons : ∀ (b : Bool) (bs : Word) (t' : Nat) (f' : Config), Executes (step p)
          (entry (patchPrefixAux rem (b :: acc) L) (base + (Block.branch3 (0, 2) (0, 2) (1, 2) : Block 2).len +
            ((Block.haltBool (L acc.reverse)).retarget Fin.elim0 : Block 1).len +
            (Block.branch3 (0, 2) (0, 2) (1, 2) : Block 2).len +
            if b then (patchPrefixAux rem (false :: acc) L).len else 0) exits,
            ((pref ++ [some true, some b]).reverse, ((encodeDelimX bs ++ y).map some).head?.getD none,
              ((encodeDelimX bs ++ y).map some).tail)) t' f' → Executes (step p)
          (entry (Block.seq2 (Block.branch3 (0, 2) (0, 2) (1, 2))
            ((Block.haltBool (L acc.reverse)).retarget Fin.elim0) ((Block.branch3 (0, 2) (0, 2) (1, 2)).seq2
              (patchPrefixAux rem (false :: acc) L) (patchPrefixAux rem (true :: acc) L))) base exits,
            (pref.reverse, some true, some b :: (encodeDelimX bs ++ y).map some)) (2 + t') f' := by
        intro b bs t' f' he'
        have s1 := Block.branch3_exec hbr1 (t := (pref.reverse, some true, some b :: (encodeDelimX bs ++ y).map some))
          (t' := (some true :: pref.reverse, some b, (encodeDelimX bs ++ y).map some)) rfl
        have s2 := Block.branch3_exec hbr2 (t := (some true :: pref.reverse, some b, (encodeDelimX bs ++ y).map some))
          (t' := (some b :: some true :: pref.reverse,
            ((encodeDelimX bs ++ y).map some).head?.getD none, ((encodeDelimX bs ++ y).map some).tail))
          (by cases b <;> rfl)
        rw [entry_of_pos hpos_top]; rw [exits2_one, entry_of_pos hpos_sub] at s1
        rw [show (pref ++ [some true, some b]).reverse = some b :: some true :: pref.reverse by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append]] at he'
        cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he';
          simp only [↓reduceIte] at he'] <;>
        [rw [exits2_zero, entry_of_pos (hposB false)] at s2; rw [exits2_one, entry_of_pos (hposB true)] at s2] <;>
        rw [entry_of_pos (hposB _)] at he' <;>
        exact (show 1 + (1 + t') = 2 + t' by omega) ▸ execComp s1 (execComp s2 he')
      have hp_b : ∀ b : Bool, Installed (patchPrefixAux rem (b :: acc) L) p
          (base + (Block.branch3 (0, 2) (0, 2) (1, 2) : Block 2).len +
            ((Block.haltBool (L acc.reverse)).retarget Fin.elim0 : Block 1).len +
            (Block.branch3 (0, 2) (0, 2) (1, 2) : Block 2).len +
            if b then (patchPrefixAux rem (false :: acc) L).len else 0) exits := fun b => by
        cases b <;> [simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hp0;
          simpa only [↓reduceIte] using hp1]
      constructor
      · intro hlt; cases x_suf with
        | nil =>
            have s1 := Block.branch3_exec hbr1 (t := (pref.reverse, some false, some false :: y.map some))
              (t' := (some false :: pref.reverse, some false, y.map some)) rfl
            obtain ⟨s2, ho⟩ := Block.haltBool_exec (L acc.reverse) hhalt.retarget
              (some false :: pref.reverse, some false, y.map some)
            refine ⟨2, Nat.le_refl 2, _, ?_, by simpa only [List.append_nil] using ho⟩
            rw [entry_of_pos hpos_top]; simp only [exits2_zero, Block.branch3_len] at s1; exact execComp s1 s2
        | cons b bs =>
            obtain ⟨t', ht', fin, he', ho⟩ := (ih (b :: acc) bs y _ _ (hp_b b)).1 (Nat.lt_of_succ_lt_succ hlt)
            rw [htake_eq b] at he'
            have hs := stepCons b bs t' fin (by simpa only [pref] using he')
            exact ⟨2 + t', by simp only [List.length_cons]; omega, fin,
              by simpa only [encodeDelimX, List.cons_append, List.map_cons, List.head?_cons,
                Option.getD_some, List.tail_cons] using hs,
              by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ho⟩
      · intro hge; cases x_suf with
        | nil => simp at hge
        | cons b bs =>
            have he' := (ih (b :: acc) bs y _ _ (hp_b b)).2 (Nat.le_of_succ_le_succ hge)
            rw [htake_eq b] at he'
            rw [show (pref ++ [some true, some b]) ++ (encodeDelimX bs ++ y).map some =
                pref ++ (encodeDelimX (b :: bs) ++ y).map some by
              simp only [pref, encodeDelimX, List.cons_append, List.map_cons, List.append_assoc]; rfl] at he'
            have hs := stepCons b bs (4 * rem + 2 * (b :: acc).length) _
              (by simpa only [pref, List.length_cons] using he')
            rw [show 2 + (4 * rem + 2 * (b :: acc).length) = 4 * (rem + 1) + 2 * acc.length by
              simp only [List.length_cons]; omega] at hs
            simpa only [encodeDelimX, List.cons_append, List.map_cons, List.head?_cons,
              Option.getD_some, List.tail_cons, List.length_cons] using hs

/-- Monotonicity of `BinaryMachine.evaluate` with respect to the step budget. -/
theorem evaluate_mono {p : Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (h : t₁ ≤ t₂) (hev : BinaryMachine.evaluate p x t₁ = some b) :
    BinaryMachine.evaluate p x t₂ = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (BinaryMachine.evaluate_spec p x t₁ b).mp hev
  exact (BinaryMachine.evaluate_spec p x t₂ b).mpr ⟨t, Nat.le_trans ht h, final, he, ho⟩

/-- Monotonicity of `InBM_NTIME` under pointwise-dominating time bounds. -/
theorem inBM_ntime_mono {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (h : ∀ n : Nat, t₁ n ≤ t₂ n) (hL : InBM_NTIME t₁ L) : InBM_NTIME t₂ L := by
  rcases hL with ⟨p, c, hp⟩
  refine ⟨p, c, fun x => ?_⟩
  have hB : c * (t₁ x.length + x.length + 1) ≤ c * (t₂ x.length + x.length + 1) :=
    Nat.mul_le_mul_left c (by have := h x.length; omega)
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (hp x).1 y
    exact ⟨b, evaluate_mono hB hb⟩
  · rw [(hp x).2]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, evaluate_mono hB hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := (hp x).1 y
      have hsame := evaluate_mono hB hb
      rw [hy] at hsame
      cases hsame
      exact ⟨y, hb⟩

/-- Eventual monotonicity of `InBM_NTIME`: if `t₁ n ≤ t₂ n` for all `n ≥ n₀`, we patch the
finite set of inputs `|x| < n₀` in `O(n₀)` steps before dispatching longer inputs to the `t₁`
verifier. -/
theorem inBM_ntime_mono_eventually {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (h : ∃ n₀ : Nat, ∀ n ≥ n₀, t₁ n ≤ t₂ n) (hL : InBM_NTIME t₁ L) : InBM_NTIME t₂ L := by
  rcases h with ⟨n₀, hn₀⟩; cases n₀ with
  | zero => exact inBM_ntime_mono (fun n => hn₀ n (Nat.zero_le n)) hL
  | succ m =>
      rcases hL with ⟨p, c, hp⟩
      let B : Block 1 := patchPrefixAux (m + 1) [] L; let q : Program := Block.chainProgram B p
      let c' : Nat := 4 * (m + 1) + 2 + c; refine ⟨q, c', fun x => ?_⟩
      have hpos : 0 < B.len := (patchPrefixAux_len_pos (m + 1) [] L).elim id (fun h => by omega)
      have hinst := chainProgram_installed B p; have hentry := entry_of_pos hpos 0 (exits1 (B.len + 2))
      by_cases hlt : x.length < m + 1
      · have hev : ∀ y : Word,
            BinaryMachine.evaluate q (bmPairWord x y) (c' * (t₂ x.length + x.length + 1)) = some (L x) := fun y => by
          obtain ⟨t, ht, fin, he, ho⟩ := (patchPrefixAux_exec L (m + 1) [] x y 0 _ hinst).1 hlt
          rw [hentry] at he; simp only [List.reverse_nil, List.nil_append] at he ho
          exact (BinaryMachine.evaluate_spec q (bmPairWord x y) _ (L x)).mpr ⟨t, Nat.le_trans ht (Nat.le_trans
            (by dsimp only [c']; omega : 2 * x.length + 2 ≤ c') (Nat.le_mul_of_pos_right c' (Nat.succ_pos _))),
            fin, he, ho⟩
        exact ⟨fun y => ⟨L x, hev y⟩, ⟨fun hLx => ⟨[], by rw [hev [], hLx]⟩,
          fun ⟨y, hy⟩ => by rw [hev y] at hy; exact Option.some.inj hy⟩⟩
      · have hge : m + 1 ≤ x.length := Nat.le_of_not_lt hlt
        have ht_le := hn₀ x.length hge
        have hB_le : 4 * (m + 1) + c * (t₁ x.length + x.length + 1) ≤ c' * (t₂ x.length + x.length + 1) := by
          dsimp only [c']; rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
            (Nat.mul_le_mul_left c (by omega))
        have hrun : ∀ y ans,
            BinaryMachine.evaluate p (bmPairWord x y) (c * (t₁ x.length + x.length + 1)) = some ans →
            BinaryMachine.evaluate q (bmPairWord x y) (c' * (t₂ x.length + x.length + 1)) = some ans :=
          fun y ans hevp => by
          have he := (patchPrefixAux_exec L (m + 1) [] x y 0 _ hinst).2 hge; rw [hentry] at he
          simp only [List.reverse_nil, List.take_zero, List.map_nil, List.nil_append, List.length_nil, Nat.mul_zero,
            Nat.add_zero, exits1_app] at he
          exact chainProgram_eval hB_le he rfl hevp
        refine ⟨fun y => let ⟨b, hb⟩ := (hp x).1 y; ⟨b, hrun y b hb⟩, ?_⟩
        rw [(hp x).2]; refine ⟨fun ⟨y, hy⟩ => ⟨y, hrun y true hy⟩, fun ⟨y, hy⟩ => ?_⟩
        obtain ⟨b, hb⟩ := (hp x).1 y; have hs := hrun y b hb; rw [hy] at hs; cases hs; exact ⟨y, hb⟩

/-- Single-exponential `InBM_NTIME (2^(k*(n+1)))` lies in `InBM_NE`. -/
theorem inBM_ntime_2pow_implies_inBM_ne (k : Nat) {L : Word → Bool}
    (h : InBM_NTIME (fun n => 2 ^ (k * (n + 1))) L) : InBM_NE L :=
  ⟨k, h⟩

/-- `InBM_NE` is contained in `InBM_NEXP`. -/
theorem inBM_ne_implies_inBM_nexp {L : Word → Bool} (h : InBM_NE L) : InBM_NEXP L := by
  rcases h with ⟨k, hk⟩
  refine ⟨k + 1, inBM_ntime_mono_eventually ⟨1, fun n hn => ?_⟩ hk⟩
  refine Nat.pow_le_pow_right (by decide) ?_
  have hk_le : ∀ m : Nat, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ r ihr =>
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        rw [Nat.pow_succ]; omega
  have hpow : 2 ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right (n + 1) (Nat.le_trans (hk_le k) hpow)

/-! ## Section 2: Concrete `BinaryMachine` Exponential Witness Compilation (`bm_nexp_verifier`) -/

/-- Little-endian natural number encoding into a fixed `k`-bit `Word`. -/
def bmNatToBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: bmNatToBits k (n / 2)

/-- Little-endian binary decoding from a `Word` to `Nat`. -/
def bmBitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bmBitsToNat bs

/-- Fixed-width little-endian bit encoding `bmNatToBits k n` has exact length `k`. -/
@[simp]
theorem bmNatToBits_length (k n : Nat) : (bmNatToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [bmNatToBits, List.length_cons, ih]

/-- Decoding `bmNatToBits k n` recovers `n` whenever `n < 2 ^ k`. -/
theorem bmBitsToNat_bmNatToBits (k n : Nat) (hn : n < 2 ^ k) :
    bmBitsToNat (bmNatToBits k n) = n := by
  induction k generalizing n with
  | zero =>
      obtain rfl : n = 0 := by omega
      rfl
  | succ k ih =>
      have hdiv : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [bmNatToBits, bmBitsToNat, ih (n / 2) hdiv]
      cases hmod : decide (n % 2 = 1) with
      | true =>
          have h1 : n % 2 = 1 := decide_eq_true_eq.mp hmod
          simp only [↓reduceIte]
          omega
      | false =>
          have h0 : n % 2 ≠ 1 := by
            intro hc
            have hd : decide (n % 2 = 1) = true := decide_eq_true hc
            rw [hd] at hmod
            cases hmod
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega

/-- Padding by `c + 3` bits gives capacity `2 ^ (n + c + 3)` exceeding `(n + c + 3) + c * (2^n + n + 1) + 1`. -/
theorem bm_pad_capacity (c n : Nat) :
    (n + (c + 3)) + (c * (2 ^ n + n + 1) + 1) ≤ 2 ^ (n + (c + 3)) := by
  have hn1 : n + 1 ≤ 2 ^ n := by
    clear * -; induction n with
    | zero => decide
    | succ m ihm => rw [Nat.pow_succ]; omega
  have h3c : 3 * c + 4 ≤ 2 ^ (c + 3) := by
    clear * -; induction c with
    | zero => decide
    | succ m ihm => rw [Nat.pow_succ]; omega
  have h1pow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hstep1 : c * (2 ^ n + n + 1) + 1 ≤ 2 * c * 2 ^ n + 1 := by nlinarith
  have hstep2 : n + (c + 3) ≤ (c + 3) * 2 ^ n := by nlinarith
  have hprod : (3 * c + 4) * 2 ^ n ≤ 2 ^ (c + 3) * 2 ^ n :=
    Nat.mul_le_mul_right (2 ^ n) h3c
  rw [Nat.pow_add, Nat.mul_comm (2 ^ n) (2 ^ (c + 3))]
  nlinarith

/-- Concrete succinct table verifier backed by `BinaryMachine` execution of `(p, c)` with
constant input padding `pad`. Given a `2^(|x| + pad)`-bit witness table `W`, the first
`|x| + pad` bits encode the witness length `len` in binary, followed by `y` of length `len`,
and `V` verifies `evaluate p (bmPairWord x y) (c * (2^n + n + 1)) = some true`. -/
def bmSuccinctVerifier (p : BinaryMachine.Program) (c pad : Nat) : SuccinctTableVerifier where
  check := fun x' _ lookupW =>
    if x'.length < pad then false
    else
      let n := x'.length - pad
      let x := x'.take n
      let raw := (wordsOfLen x'.length).map lookupW
      let B := c * (2 ^ n + n + 1) + 1
      let len := bmBitsToNat (raw.take x'.length)
      let y := (raw.drop x'.length).take (min len B)
      decide (len ≤ B) &&
        (BinaryMachine.evaluate p (bmPairWord x y) (c * (2 ^ n + n + 1)) == some true)
  sliceLocal := fun x' _ f g hfg => by
    split_ifs with hlt
    · rfl
    · have hmap : (wordsOfLen x'.length).map f = (wordsOfLen x'.length).map g := by
        apply List.map_congr_left
        intro u hu
        exact hfg u ((mem_wordsOfLen_iff x'.length u).mp hu)
      simp only [hmap]

private theorem wordPos_getElem :
    ∀ (ws : List Word), ws.Nodup → ∀ (i : Nat) (hi : i < ws.length),
      wordPos ws ws[i] = i
  | [], _, _, hi => by cases hi
  | w :: ws, hnd, 0, _ => by
      simp only [List.getElem_cons_zero, wordPos, ↓reduceIte]
  | w :: ws, hnd, i + 1, hi => by
      rw [List.nodup_cons] at hnd
      have hi' : i < ws.length := Nat.lt_of_succ_lt_succ hi
      have hne : ws[i]'hi' ≠ w := by
        intro heq
        have hmem : ws[i]'hi' ∈ ws := List.getElem_mem hi'
        rw [heq] at hmem
        exact hnd.1 hmem
      simp only [List.getElem_cons_succ, wordPos]
      split_ifs with heq
      · exact absurd heq hne
      · exact congrArg Nat.succ (wordPos_getElem ws hnd.2 i hi')

private theorem map_lookup_wordsOfLen (k : Nat) (W : Word) (hW : W.length = 2 ^ k) :
    (wordsOfLen k).map (fun u => OracleCircuit.lookup W (wordIndex k u)) = W := by
  have hlen : ((wordsOfLen k).map (fun u => OracleCircuit.lookup W (wordIndex k u))).length = W.length := by
    rw [List.length_map, wordsOfLen_length, hW]
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  rw [List.getElem_map]
  have hi_len : i < (wordsOfLen k).length := by
    simpa only [List.length_map] using hi₁
  let ws := wordsOfLen k
  have hidx : wordIndex k ws[i] = i :=
    wordPos_getElem ws (wordsOfLen_nodup k) i hi_len
  rw [hidx]
  simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Encodes a `BinaryMachine` witness `y` (of length `≤ B`) into a `2^m`-bit table `W`
whose first `m` bits store `y.length`, next `y.length` bits store `y`, and remaining bits are
padded with `false`. -/
def bmEncodeWitnessTable (m : Nat) (y : Word) : Word :=
  let body := bmNatToBits m y.length ++ y
  body ++ List.replicate (2 ^ m - body.length) false

/-- Padded witness table `bmEncodeWitnessTable m y` has exact length `2 ^ m`. -/
theorem bmEncodeWitnessTable_length (m : Nat) (y : Word) (hfit : m + y.length ≤ 2 ^ m) :
    (bmEncodeWitnessTable m y).length = 2 ^ m := by
  simp only [bmEncodeWitnessTable, List.length_append, bmNatToBits_length, List.length_replicate]
  omega

/-- **Concrete `BinaryMachine` Exponential Witness Compilation (`bm_nexp_verifier`):**
every language `L ∈ InBM_NTIME (fun n => 2 ^ n)` compiles to a concrete `BinaryMachine`-backed
`SuccinctTableVerifier` with constant input padding `pad := c + 3`, satisfying
`L x = true ↔ ∃ W, AcceptsTable V (x ++ List.replicate pad false) W = true`. -/
theorem bm_nexp_verifier (L : Word → Bool) (hL : InBM_NTIME (fun n => 2 ^ n) L) :
    ∃ (pad : Nat) (V : SuccinctTableVerifier), ∀ x : Word,
      L x = true ↔ ∃ W : Word, AcceptsTable V (x ++ List.replicate pad false) W = true := by
  obtain ⟨p, c, hbound⟩ := inBM_ntime_witness_bound hL
  let pad := c + 3; let V := bmSuccinctVerifier p c pad; refine ⟨pad, V, fun x => ?_⟩
  let x' := x ++ List.replicate pad false
  have hx'_len : x'.length = x.length + pad := by simp only [x', List.length_append, List.length_replicate]
  have hge_pad : ¬ (x'.length < pad) := by omega
  have hsub_pad : x'.length - pad = x.length := by omega
  have htake_x' : x'.take x.length = x := by
    simp only [x', List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [hbound x]; constructor
  · rintro ⟨y, hy_len, hy_ev⟩
    let B := c * (2 ^ x.length + x.length + 1) + 1; let W := bmEncodeWitnessTable x'.length y
    have hfit : x'.length + y.length ≤ 2 ^ x'.length :=
      Nat.le_trans (Nat.add_le_add_left hy_len _) (by rw [hx'_len]; exact bm_pad_capacity c x.length)
    have hW_len : W.length = 2 ^ x'.length := bmEncodeWitnessTable_length x'.length y hfit
    have hraw : (wordsOfLen x'.length).map (fun u => OracleCircuit.lookup W (wordIndex x'.length u)) = W :=
      map_lookup_wordsOfLen x'.length W hW_len
    have htakeW : W.take x'.length = bmNatToBits x'.length y.length := by
      dsimp only [W, bmEncodeWitnessTable]
      rw [List.append_assoc, List.take_append_of_le_length (by rw [bmNatToBits_length])]
      exact List.take_of_length_le (by rw [bmNatToBits_length])
    have hlen_dec : bmBitsToNat (W.take x'.length) = y.length := by
      rw [htakeW]; exact bmBitsToNat_bmNatToBits x'.length y.length (by omega)
    have hdropW : (W.drop x'.length).take (min y.length B) = y := by
      rw [Nat.min_eq_left hy_len]; dsimp only [W, bmEncodeWitnessTable]
      rw [List.append_assoc, List.drop_append_of_le_length (by rw [bmNatToBits_length]),
        List.drop_of_length_le (by rw [bmNatToBits_length]), List.nil_append,
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    refine ⟨W, ?_⟩; rw [AcceptsTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hW_len, fun q _ => ?_⟩; dsimp only [V, bmSuccinctVerifier]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hge_pad), hsub_pad, htake_x', hraw, hlen_dec, hdropW]
    simp only [decide_eq_true hy_len, Bool.true_and, hy_ev, beq_self_eq_true]
  · rintro ⟨W, hacc⟩
    have hq0 : List.replicate x'.length false ∈ wordsOfLen x'.length :=
      (mem_wordsOfLen_iff x'.length _).mpr List.length_replicate
    rw [AcceptsTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hacc
    have hcheck := hacc.2 (List.replicate x'.length false) hq0; dsimp only [V, bmSuccinctVerifier] at hcheck
    rw [ite_eq_right_iff.mpr (fun h => absurd h hge_pad), hsub_pad, htake_x'] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    exact ⟨((wordsOfLen x'.length).map (OracleCircuit.lookup W ∘ wordIndex x'.length)).drop x'.length |>.take
        (min (bmBitsToNat _) (c * (2 ^ x.length + x.length + 1) + 1)),
      Nat.le_trans (List.length_take_le _ _) (Nat.min_le_right _ _), hcheck.2⟩

/-! ## Section 3: Concrete Nondeterministic Time Hierarchy on `BinaryMachine` (`bm_ntime_hierarchy`) -/

/-- Minimum suffix padding offset `a(e, c) = e + c + 512` for diagonalizing against `(e, c)`. -/
def diagA (e c : Nat) : Nat := e + c + 512

/-- Binary-counter width `M(e, c) = 2 * (e + c + 580)` controlling the diagonal interval length `2^M`. -/
def diagM (e c : Nat) : Nat := 2 * (e + c + 580)

/-- Interval right endpoint `b(e, c) = 2 ^ M(e, c)` where delayed complementation flips `M_{e,c}(x_a)`. -/
def diagB (e c : Nat) : Nat := 2 ^ diagM e c

/-- Refined concrete nondeterministic time class `NTIME_W(O(T(n) + n + 1))` on `BinaryMachine`,
tracking both runtime `O(T(n) + n + 1)` and explicit witness-length bound `O(W(n) + n + 1)`:
every accepted witness `y` must have length `≤ c * (W |x| + |x| + 1) + 1`. -/
def InBM_NTIME_Witness (W T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c : Nat), ∀ x : Word,
    (∀ y : Word, ∃ b : Bool,
      BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some b) ∧
    (∀ y : Word,
      BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some true →
        y.length ≤ c * (W x.length + x.length + 1) + 1) ∧
    (L x = true ↔
      ∃ y : Word, BinaryMachine.evaluate p (bmPairWord x y) (c * (T x.length + x.length + 1)) = some true)

/-- Eventual witness-length and runtime monotonicity for `InBM_NTIME_Witness`. -/
theorem inBM_ntime_witness_mono_eventually {W₁ W₂ T₁ T₂ : Nat → Nat} {L : Word → Bool}
    (hW : ∃ n₀, ∀ n ≥ n₀, W₁ n ≤ W₂ n)
    (hT : ∃ n₀, ∀ n ≥ n₀, T₁ n ≤ T₂ n)
    (hL : InBM_NTIME_Witness W₁ T₁ L) :
    ∃ (p : BinaryMachine.Program) (c : Nat) (n₀ : Nat), ∀ x : Word, n₀ ≤ x.length →
      (∀ y : Word, ∃ b : Bool,
        BinaryMachine.evaluate p (bmPairWord x y) (c * (T₂ x.length + x.length + 1)) = some b) ∧
      (∀ y : Word,
        BinaryMachine.evaluate p (bmPairWord x y) (c * (T₂ x.length + x.length + 1)) = some true →
          y.length ≤ c * (W₂ x.length + x.length + 1) + 1) ∧
      (L x = true ↔
        ∃ y : Word, BinaryMachine.evaluate p (bmPairWord x y) (c * (T₂ x.length + x.length + 1)) = some true) := by
  rcases hW with ⟨nW, hnW⟩
  rcases hT with ⟨nT, hnT⟩
  rcases hL with ⟨p, c, hp⟩
  refine ⟨p, c, max nW nT, fun x hx => ?_⟩
  have hWx : W₁ x.length ≤ W₂ x.length := hnW x.length (le_trans (Nat.le_max_left _ _) hx)
  have hTx : T₁ x.length ≤ T₂ x.length := hnT x.length (le_trans (Nat.le_max_right _ _) hx)
  have hB : c * (T₁ x.length + x.length + 1) ≤ c * (T₂ x.length + x.length + 1) :=
    Nat.mul_le_mul_left c (by omega)
  have hWle : c * (W₁ x.length + x.length + 1) + 1 ≤ c * (W₂ x.length + x.length + 1) + 1 := by
    have := Nat.mul_le_mul_left c (by omega : W₁ x.length + x.length + 1 ≤ W₂ x.length + x.length + 1)
    omega
  refine ⟨fun y => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (hp x).1 y
    exact ⟨b, evaluate_mono hB hb⟩
  · obtain ⟨b, hb⟩ := (hp x).1 y
    have hsame := evaluate_mono hB hb
    rw [hy] at hsame
    cases hsame
    exact le_trans ((hp x).2.1 y hb) hWle
  · rw [(hp x).2.2]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, evaluate_mono hB hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := (hp x).1 y
      have hsame := evaluate_mono hB hb
      rw [hy] at hsame
      cases hsame
      exact ⟨y, hb⟩

/-- Time exponent `n - 14 * binLen (n + 1) + binLen c + 6` used by the universal simulator for `(e, c)`. -/
def diagShift (n c : Nat) : Nat := n - 14 * binLen (n + 1) + binLen c + 6

/-- Witness-length bound `2 ^ (n/3 + binLen c + 3)` used by the universal simulator for `(e, c)`. -/
def diagWBound (n c : Nat) : Nat := 2 ^ (n / 3 + binLen c + 3)

/-- Concrete diagonal language separating `InBM_NTIME (2^n)` from
`InBM_NTIME_Witness (2^(n/3)) (2^n / (n+2)^15)` via Žák-style delayed complementation over
intervals `[diagA e c, diagB e c]`. -/
def diagLang (x : Word) : Bool :=
  match parseDiagWord x with
  | none => false
  | some (e, c, k) =>
      if k < diagA e c then false
      else if k < diagB e c then
        let n := x.length
        (wordsUpTo (diagWBound (n + 1) c)).any (fun y =>
          BinaryMachine.evalCode e (bmPairWord (diagWord e c (k + 1)) y) (2 ^ diagShift (n + 1) c) == some true)
      else if k = diagB e c then
        let na := (diagWord e c (diagA e c)).length
        !(wordsUpTo (diagWBound na c)).any (fun y =>
          BinaryMachine.evalCode e (bmPairWord (diagWord e c (diagA e c)) y) (2 ^ diagShift na c) == some true)
      else false

private theorem twentyFour_binLen_le_of_ge (n : Nat) (hn : 514 ≤ n) : 24 * binLen (n + 1) ≤ n := by
  have hpow9 : ∀ l ≥ 9, 24 * (l + 1) ≤ 2 ^ l - 1 := fun l hl => by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ r _ ihr => rw [Nat.pow_succ]; omega
  have hlog : 9 ≤ Nat.log2 (n + 1) := by
    by_contra hlt
    have hlt2 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 (n + 1) + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hself : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
  have h1 := hpow9 _ hlog
  simp only [binLen, Nat.succ_ne_zero, ↓reduceIte]
  omega

private theorem diag_bounds_of_ge (e c n : Nat) (hn : e + c + 514 ≤ n) :
    c * (2 ^ (n / 3) + n + 1) + 1 ≤ diagWBound n c ∧
    c * (2 ^ n / (n + 2) ^ 15 + n + 1) ≤ 2 ^ diagShift n c := by
  have hle_c : c + 1 ≤ 2 ^ binLen c := lt_two_pow_binLen c
  have h24 : 24 * binLen (n + 1) ≤ n := twentyFour_binLen_le_of_ge n (by omega)
  have h16 : 16 * binLen (n + 1) ≤ n := by omega
  have h14 : 14 * binLen (n + 1) ≤ n := by omega
  have hn_lt_bin : n + 2 ≤ 2 ^ binLen (n + 1) := lt_two_pow_binLen (n + 1)
  have hn1 : n + 1 ≤ 2 ^ (n / 3) := by
    have hpow8 : ∀ m ≥ 8, 3 * m + 10 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ r _ ihr => rw [Nat.pow_succ]; omega
    have hsub : n + 1 ≤ 3 * (n / 3) + 4 := by omega
    exact le_trans hsub (le_trans (by omega) (hpow8 (n / 3) (by omega)))
  have h1 : c * (2 ^ (n / 3) + n + 1) + 1 ≤ diagWBound n c := by
    dsimp only [diagWBound]
    have hadd : 2 ^ (n / 3) + n + 1 ≤ 2 * 2 ^ (n / 3) := by omega
    have hmul : c * (2 ^ (n / 3) + n + 1) + 1 ≤ (c + 1) * (2 * 2 ^ (n / 3)) := by
      have := Nat.mul_le_mul_left c hadd
      have hpos : 1 ≤ 2 * 2 ^ (n / 3) := by have := @Nat.one_le_two_pow (n / 3); omega
      nlinarith
    have h2 : (c + 1) * (2 * 2 ^ (n / 3)) ≤ 2 ^ binLen c * 2 ^ 3 * 2 ^ (n / 3) := by
      have := Nat.mul_le_mul_right (2 * 2 ^ (n / 3)) hle_c
      nlinarith
    have heq : 2 ^ binLen c * 2 ^ 3 * 2 ^ (n / 3) = 2 ^ (n / 3 + binLen c + 3) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    exact le_trans hmul (le_trans h2 (le_of_eq heq))
  have h_n15 : n + 1 ≤ 2 ^ n / (n + 2) ^ 15 := by
    refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr ?_
    have h16p : (n + 1) * (n + 2) ^ 15 ≤ (n + 2) ^ 16 := by
      rw [show 16 = 1 + 15 by rfl, Nat.pow_add, Nat.pow_one]; exact Nat.mul_le_mul_right _ (by omega)
    have h2p : (n + 2) ^ 16 ≤ 2 ^ (16 * binLen (n + 1)) := by
      rw [Nat.mul_comm 16 _, Nat.pow_mul]; exact Nat.pow_le_pow_left hn_lt_bin 16
    exact le_trans h16p (le_trans h2p (Nat.pow_le_pow_right (by decide) h16))
  have hdiv_le : 2 ^ n / (n + 2) ^ 15 ≤ 2 ^ (n - 14 * binLen (n + 1) + 5) := by
    refine Nat.div_le_of_le_mul ?_
    have hbin_ub : 2 ^ binLen (n + 1) ≤ 2 * (n + 2) := by
      have := two_pow_binLen_le (n + 1); omega
    have hpow14 : 2 ^ (14 * binLen (n + 1)) ≤ 2 ^ 14 * (n + 2) ^ 14 := by
      rw [Nat.mul_comm 14 _, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hbin_ub 14
    have h14_5 : 2 ^ 14 ≤ 2 ^ 5 * (n + 2) := by omega
    calc 2 ^ n = 2 ^ (n - 14 * binLen (n + 1)) * 2 ^ (14 * binLen (n + 1)) := by
          rw [← Nat.pow_add, Nat.sub_add_cancel h14]
      _ ≤ 2 ^ (n - 14 * binLen (n + 1)) * (2 ^ 14 * (n + 2) ^ 14) := Nat.mul_le_mul_left _ hpow14
      _ ≤ 2 ^ (n - 14 * binLen (n + 1)) * (2 ^ 5 * (n + 2) * (n + 2) ^ 14) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h14_5)
      _ = (n + 2) ^ 15 * 2 ^ (n - 14 * binLen (n + 1) + 5) := by
          rw [Nat.pow_add, show 15 = 1 + 14 by rfl, Nat.pow_add (n + 2) 1 14, Nat.pow_one]; ring
  have h2 : c * (2 ^ n / (n + 2) ^ 15 + n + 1) ≤ 2 ^ diagShift n c := by
    dsimp only [diagShift]
    have hadd : 2 ^ n / (n + 2) ^ 15 + n + 1 ≤ 2 * 2 ^ (n - 14 * binLen (n + 1) + 5) := by omega
    have hmul : c * (2 ^ n / (n + 2) ^ 15 + n + 1) ≤ 2 ^ binLen c * (2 * 2 ^ (n - 14 * binLen (n + 1) + 5)) :=
      Nat.mul_le_mul (le_trans (Nat.le_succ c) hle_c) hadd
    have heq : 2 ^ binLen c * (2 * 2 ^ (n - 14 * binLen (n + 1) + 5)) =
        2 ^ (n - 14 * binLen (n + 1) + binLen c + 6) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    exact le_trans hmul (le_of_eq heq)
  exact ⟨h1, h2⟩

private theorem diagLang_contradiction_of_window (e c₀ : Nat)
    (hstep : ∀ k, diagA e c₀ ≤ k → k ≤ diagB e c₀ → let x := diagWord e c₀ k; diagLang x = true ↔ ∃ y,
      y.length ≤ diagWBound x.length c₀ ∧
        BinaryMachine.evalCode e (bmPairWord x y) (2 ^ diagShift x.length c₀) = some true) : False := by
  have hchain : ∀ d, diagA e c₀ + d ≤ diagB e c₀ →
      diagLang (diagWord e c₀ (diagA e c₀ + d)) = diagLang (diagWord e c₀ (diagA e c₀)) := fun d hd => by
    induction d with
    | zero => rfl
    | succ d ih =>
        have hlt_b : diagA e c₀ + d < diagB e c₀ := by omega
        have heq_bool : diagLang (diagWord e c₀ (diagA e c₀ + d)) =
            diagLang (diagWord e c₀ (diagA e c₀ + d + 1)) := by
          apply Bool.eq_iff_iff.mpr
          have hlen_s : (diagWord e c₀ (diagA e c₀ + d)).length + 1 =
              (diagWord e c₀ (diagA e c₀ + d + 1)).length := by simp only [diagWord_length]; omega
          have hs := hstep (diagA e c₀ + d + 1) (by omega) (by omega); dsimp only at hs; rw [hs]
          conv_lhs => dsimp only [diagLang]; rw [parseDiagWord_diagWord]
          dsimp only; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h => absurd hlt_b h),
            hlen_s, List.any_eq_true]
          exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mp h1, beq_iff_eq.mp h2⟩,
            fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mpr h1, beq_iff_eq.mpr h2⟩⟩
        rw [← Nat.add_assoc, ← heq_bool, ih (by omega)]
  have hAB_le : diagA e c₀ ≤ diagB e c₀ :=
    le_of_lt (lt_trans (by dsimp only [diagA, diagM]; omega) (Nat.lt_two_pow_self (n := diagM e c₀)))
  have hB_eq : diagLang (diagWord e c₀ (diagB e c₀)) = diagLang (diagWord e c₀ (diagA e c₀)) := by
    have heq := hchain (diagB e c₀ - diagA e c₀) (by omega); rwa [Nat.add_sub_of_le hAB_le] at heq
  have hB_flip : diagLang (diagWord e c₀ (diagB e c₀)) = !diagLang (diagWord e c₀ (diagA e c₀)) := by
    conv_lhs => dsimp only [diagLang]; rw [parseDiagWord_diagWord]
    dsimp only; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]; congr 1; apply Bool.eq_iff_iff.mpr
    have hsa := hstep (diagA e c₀) (le_refl _) hAB_le; dsimp only at hsa; rw [hsa, List.any_eq_true]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mp h1, beq_iff_eq.mp h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨y, (mem_wordsUpTo_iff _ _).mpr h1, beq_iff_eq.mpr h2⟩⟩
  rw [hB_eq] at hB_flip; cases h : diagLang (diagWord e c₀ (diagA e c₀)) <;> simp [h] at hB_flip

/-- **Concrete Nondeterministic Diagonalization (`diagLang_not_in_bm_ntime_witness`):**
for any witness bound `W` eventually `≤ 2^(n/3)` and time bound `T` eventually satisfying
`T n * (n + 2)^15 ≤ 2^n`, `diagLang` is not in `InBM_NTIME_Witness W T`. -/
theorem diagLang_not_in_bm_ntime_witness {W T : Nat → Nat} (hW : ∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3))
    (hT : ∃ n₀, ∀ n ≥ n₀, T n * (n + 2) ^ 15 ≤ 2 ^ n) : ¬ InBM_NTIME_Witness W T diagLang := by
  intro hL; obtain ⟨p, c, n₀, hp⟩ := inBM_ntime_witness_mono_eventually hW
    (let ⟨nT, hnT⟩ := hT; ⟨nT, fun n hn =>
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (hnT n hn)⟩ :
      ∃ n₀, ∀ n ≥ n₀, T n ≤ 2 ^ n / (n + 2) ^ 15) hL
  let e := Encodable.encode p; let c' := max c n₀
  refine diagLang_contradiction_of_window e c' (fun k hka _ => by
    let x := diagWord e c' k
    have hxlen : e + c' + 514 ≤ x.length := by dsimp only [x]; simp only [diagWord_length, diagA] at hka ⊢; omega
    have hxn₀ : n₀ ≤ x.length := by dsimp only [c'] at hxlen ⊢; omega
    obtain ⟨hBw, hBt⟩ := diag_bounds_of_ge e c' x.length hxlen
    have hmul_w : c * (2 ^ (x.length / 3) + x.length + 1) ≤ c' * (2 ^ (x.length / 3) + x.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_max_left c n₀)
    have hBc_w := le_trans (Nat.add_le_add_right hmul_w 1) hBw
    have hBc_t := le_trans (Nat.mul_le_mul_right (2 ^ x.length / (x.length + 2) ^ 15 + x.length + 1)
      (Nat.le_max_left c n₀)) hBt
    dsimp only; rw [(hp x hxn₀).2.2]
    refine ⟨fun ⟨y, hy⟩ => ⟨y, le_trans ((hp x hxn₀).2.1 y hy) hBc_w, ?_⟩, fun ⟨y, _, hy⟩ => ?_⟩
    · rw [BinaryMachine.evalCode_encode]; exact evaluate_mono hBc_t hy
    · rw [BinaryMachine.evalCode_encode] at hy; obtain ⟨b, hb⟩ := (hp x hxn₀).1 y
      have hsame := evaluate_mono hBc_t hb; rw [hy] at hsame; cases hsame; exact ⟨y, hb⟩)

/-- `diagLang` also separates `InBM_NTIME (2^n)` from `InBM_NTIME t` for any `t(n) ≤ 2^(n/3)`. -/
theorem diagLang_not_in_bm_ntime {t : Nat → Nat} (ht : ∃ n₀, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) :
    ¬ InBM_NTIME t diagLang := by
  intro hL; rcases ht with ⟨n₀, hn₀⟩; rcases hL with ⟨p, c, hp⟩
  let e := Encodable.encode p; let c₀ := max c n₀
  refine diagLang_contradiction_of_window e c₀ (fun k hka _ => by
    let x := diagWord e c₀ k
    have hxlen : e + c₀ + 514 ≤ x.length := by dsimp only [x]; simp only [diagWord_length, diagA] at hka ⊢; omega
    have hxn₀ : n₀ ≤ x.length := by dsimp only [c₀] at hxlen ⊢; omega
    obtain ⟨hBw, hBt⟩ := diag_bounds_of_ge e c₀ x.length hxlen
    have ht_x := hn₀ x.length hxn₀
    have htw : t x.length + x.length + 1 ≤ 2 ^ (x.length / 3) + x.length + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right ht_x _) 1
    have hmul_w : c * (t x.length + x.length + 1) ≤ c₀ * (2 ^ (x.length / 3) + x.length + 1) :=
      Nat.mul_le_mul (Nat.le_max_left c n₀) htw
    have hBc_w := le_trans (Nat.add_le_add_right hmul_w 1) hBw
    have hpow_le : 2 ^ (x.length / 3) ≤ 2 ^ x.length / (x.length + 2) ^ 15 := by
      refine (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr ?_
      have h24 : 24 * binLen (x.length + 1) ≤ x.length := twentyFour_binLen_le_of_ge x.length (by omega)
      have h15 : (x.length + 2) ^ 15 ≤ 2 ^ (15 * binLen (x.length + 1)) := by
        rw [Nat.mul_comm 15 _, Nat.pow_mul]; exact Nat.pow_le_pow_left (lt_two_pow_binLen _) 15
      have hexp : x.length / 3 + 15 * binLen (x.length + 1) ≤ x.length := by omega
      calc 2 ^ (x.length / 3) * (x.length + 2) ^ 15
          ≤ 2 ^ (x.length / 3) * 2 ^ (15 * binLen (x.length + 1)) := Nat.mul_le_mul_left _ h15
        _ = 2 ^ (x.length / 3 + 15 * binLen (x.length + 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ x.length := Nat.pow_le_pow_right (by decide) hexp
    have hBc_t := le_trans (Nat.mul_le_mul (Nat.le_max_left c n₀)
      (by omega : t x.length + x.length + 1 ≤ 2 ^ x.length / (x.length + 2) ^ 15 + x.length + 1)) hBt
    dsimp only; rw [(hp x).2]; refine ⟨fun ⟨y, hy_ev⟩ => ?_, fun ⟨y, _, hy_ev⟩ => ?_⟩
    · let B := c * (t x.length + x.length + 1)
      have htake : (bmPairWord x y).take (B + 1) = (bmPairWord x (y.take (B + 1))).take (B + 1) := by
        simp only [bmPairWord, List.take_append, List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
      have hy'_ev := hy_ev
      rw [BinaryCrossingLowerBound.evaluate_eq_of_take_eq p htake] at hy'_ev
      refine ⟨y.take (B + 1), le_trans (List.length_take_le _ _) hBc_w, ?_⟩
      rw [BinaryMachine.evalCode_encode]; exact evaluate_mono hBc_t hy'_ev
    · rw [BinaryMachine.evalCode_encode] at hy_ev; obtain ⟨b, hb⟩ := (hp x).1 y
      have hsame := evaluate_mono hBc_t hb; rw [hy_ev] at hsame; cases hsame; exact ⟨y, hb⟩)

/-! ## Section 3B: Binary-Counter Zero-Padding, Framed `evalCode`, and `diagProg`

To run `framedCallBlock ExternalInitializerCandidate.baselineProgram` with exponentially large padding
`H = 2^(m - 1)` within `O(m * 2^m)` transitions (avoiding `O(H^2)` unary stack allocation and
`O(H * W)` witness copying), we count to `2^m` using an `m`-bit little-endian binary counter shifted
left one cell per increment to the left of the pre-placed `markedInput enc` payload. -/

/-- `ExternalInitializerCandidate.baselineProgram` has at least one instruction row. -/
private theorem baselineProgram_pos : 0 < ExternalInitializerCandidate.baselineProgram.length := by
  have hev := baselineProgram_tight_clock 0 [] 0
  obtain ⟨t, _, fin, _, ho⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hev
  unfold BinaryMachine.haltOutput at ho
  cases hl : BinaryMachine.lookup ExternalInitializerCandidate.baselineProgram fin.1 fin.2.2.1 with
  | none => simp [hl] at ho
  | some ins =>
      unfold BinaryMachine.lookup at hl
      cases hg : ExternalInitializerCandidate.baselineProgram[fin.1]? with
      | none => simp [hg] at hl
      | some _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((List.getElem?_eq_some_iff.mp hg).1)

/-- `binLen` is monotone on natural numbers. -/
theorem binLen_mono {a b : Nat} (h : a ≤ b) : binLen a ≤ binLen b := by
  by_cases ha : a = 0
  · simp [binLen, ha]
    split_ifs <;> omega
  · have hb : b ≠ 0 := by omega
    simp only [binLen, ha, hb, ↓reduceIte]
    by_contra hlt
    have hgt : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
      Nat.pow_le_pow_right (by decide) hgt
    omega

/-- Arithmetic calibration for `baselineProgram_tight_clock`: if `k1 ≥ max (binLen (6 * (n + 10))) (wExp + 1)`,
`k2 ≥ binLen (e + s + 16)`, `y.length ≤ 2 ^ wExp`, `e ≤ n`, `s ≤ n`, and `m ≥ max (2 * k1 + 12) (s + 4 * k2 + 15) + 2`,
then `tightClock < 2 ^ (m - 1)`. -/
theorem tight_clock_lt_two_pow {n e s wExp k1 k2 m : Nat} {x y : Word}
    (hxlen : x.length ≤ 2 * n + y.length + 2) (hy : y.length ≤ 2 ^ wExp) (he : e ≤ n) (hs : s ≤ n)
    (hk1a : binLen (6 * (n + 10)) ≤ k1) (hk1b : wExp + 1 ≤ k1) (hk2 : binLen (e + s + 16) ≤ k2)
    (hm : max (2 * k1 + 12) (s + 4 * k2 + 15) + 2 ≤ m) :
    256 * ((BoundedAcceptance.encode e x s).length + 1) ^ 2 +
      (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 < 2 ^ (m - 1) := by
  have henc_len : (BoundedAcceptance.encode e x s).length = e + 2 * x.length + s + 4 := by
    simp only [BoundedAcceptance.encode, List.length_cons, List.length_append]
    have hu : ∀ u : Nat, (unary u).length = u + 1 := fun u => by simp [unary]
    rw [hu e, hu x.length, hu s]
    omega
  have h1_6n : 6 * (n + 10) < 2 ^ k1 := by
    have hlt := lt_two_pow_binLen (6 * (n + 10))
    exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hk1a)
  have h1_w : 2 ^ (wExp + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hk1b
  have henc_ub : (BoundedAcceptance.encode e x s).length + 1 ≤ 2 * 2 ^ k1 := by
    have hw2 : 2 * y.length ≤ 2 ^ (wExp + 1) := by rw [Nat.pow_succ]; omega
    omega
  have hterm1 : 256 * ((BoundedAcceptance.encode e x s).length + 1) ^ 2 < 2 ^ (2 * k1 + 11) := by
    have hsq : ((BoundedAcceptance.encode e x s).length + 1) ^ 2 ≤ (2 * 2 ^ k1) ^ 2 :=
      Nat.pow_le_pow_left henc_ub 2
    have hcalc : 256 * (2 * 2 ^ k1) ^ 2 = 2 ^ (2 * k1 + 10) := by
      rw [mul_pow, ← Nat.mul_assoc, show (256 : Nat) * 2 ^ 2 = 2 ^ 10 by decide,
        ← Nat.pow_mul, ← Nat.pow_add]
      congr 1; omega
    have hlt2 : 2 ^ (2 * k1 + 10) < 2 ^ (2 * k1 + 11) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (hcalc ▸ Nat.mul_le_mul_left 256 hsq) hlt2
  have hk2_pos : 1 ≤ k2 := by
    have hbl : 1 ≤ binLen (e + s + 16) := by
      simp only [binLen, show e + s + 16 ≠ 0 by omega, ↓reduceIte]
      omega
    exact le_trans hbl hk2
  have h2e_lt : 2 * e + 4 < 2 ^ (k2 + 1) := by
    have hlt := lt_two_pow_binLen (e + s + 16)
    have hpow : 2 ^ binLen (e + s + 16) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hk2
    rw [Nat.pow_succ]; omega
  have hlin_lt : 35 * e + 9 * s + 98 ≤ 2 ^ (4 * k2 + 12) := by
    have hlt := lt_two_pow_binLen (e + s + 16)
    have hpow : 2 ^ binLen (e + s + 16) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hk2
    have h35 : 35 * e + 9 * s + 98 ≤ 64 * (e + s + 17) := by omega
    have h64 : 64 * 2 ^ k2 = 2 ^ (k2 + 6) := by rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add]; ring
    have hk_le : 2 ^ (k2 + 6) ≤ 2 ^ (4 * k2 + 12) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans h35 (le_trans (Nat.mul_le_mul_left 64 (by omega)) (le_trans (le_of_eq h64) hk_le))
  have hpoly_lt : 256 * (2 * e + 4) ^ 4 + (35 * e + 9 * s + 98) ≤ 2 ^ (4 * k2 + 13) := by
    have hp4 : (2 * e + 4) ^ 4 ≤ (2 ^ (k2 + 1)) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt h2e_lt) 4
    have hr4 : 256 * (2 ^ (k2 + 1)) ^ 4 = 2 ^ (4 * k2 + 12) := by
      rw [← Nat.pow_mul, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
    have hr13 : 2 ^ (4 * k2 + 13) = 2 ^ (4 * k2 + 12) + 2 ^ (4 * k2 + 12) := by rw [Nat.pow_succ]; omega
    have h1 := Nat.le_trans (Nat.mul_le_mul_left 256 hp4) (le_of_eq hr4)
    omega
  have hterm2 : (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 < 2 ^ (s + 4 * k2 + 15) := by
    have hs1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hmul : (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 ≤
        2 ^ (s + 1) * 2 ^ (4 * k2 + 13) + 2 := by
      have := Nat.mul_le_mul hs1 (show 256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96 ≤ 2 ^ (4 * k2 + 13) by omega)
      omega
    have heq : 2 ^ (s + 1) * 2 ^ (4 * k2 + 13) = 2 ^ (s + 4 * k2 + 14) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (s + 4 * k2 + 15) = 2 * 2 ^ (s + 4 * k2 + 14) := by
      rw [← Nat.pow_succ']
    have hge : 4 ≤ 2 ^ (s + 4 * k2 + 14) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  set M := max (2 * k1 + 12) (s + 4 * k2 + 15)
  have ht1 : 256 * ((BoundedAcceptance.encode e x s).length + 1) ^ 2 < 2 ^ M :=
    lt_of_lt_of_le hterm1 (Nat.pow_le_pow_right (by decide) (by omega))
  have ht2 : (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 < 2 ^ M :=
    lt_of_lt_of_le hterm2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hm1 : M + 1 ≤ m - 1 := by omega
  have hsum : 2 ^ M + 2 ^ M ≤ 2 ^ (m - 1) := by
    have : 2 ^ M + 2 ^ M = 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
    rw [this]; exact Nat.pow_le_pow_right (by decide) hm1
  omega

/-- Single-step helper for chaining a `Block.atom a` before an arbitrary positive-length `Block m`. -/
private theorem atom_seq_exec' {m : Nat} (a : Nat) {B : Block m} {p : Program} {base : Nat}
    {exits : Fin m → Nat} (hb : Installed ((Block.atom a).seq B) p base exits)
    (hB : 0 < B.len) (t₁ : TapeData) {t₂ : TapeData} (ha : action a t₁ = some t₂) :
    Executes (step p) (base, t₁) 1 (base + (Block.atom a).len, t₂) := by
  have s := Block.atom_exec (hb.seq_left (Or.inr hB)) ha
  rwa [exits1_app, entry_of_pos hB] at s

/-- Left-tape serialization of a non-empty word `w` followed by `k` empty registers `[true]`. -/
theorem stEncodeLeft_repEmpty (k : Nat) (w : Word) (hw : w ≠ []) :
    stEncodeLeft (w :: List.replicate k [true]) =
      w.map some ++ (List.replicate k [none, some true]).flatten := by
  induction k generalizing w with
  | zero => simp [stEncodeLeft]
  | succ k ih =>
      simp only [List.replicate_succ, stEncodeLeft]
      rw [ih [true] (by simp), List.map_cons, List.map_nil, List.flatten_cons]
      simp only [List.cons_append, List.nil_append]

/-- Scan left across the initial `false` bits and erase the `true` sentinel of `r0` plus the 15 empty
trailing registers `r1 .. r15` on `stLeftTape (List.replicate m false :: List.replicate 15 []) M R`,
returning to `(List.replicate m (some false) ++ List.replicate (31 + M) none, none, R)` when `1 ≤ m`. -/
def wipeTailRegs1to15 : Block 1 :=
  (Block.atom 1).seq
    ((Block.loop (Block.branch3 (0, 3) (1, 1) (0, 3))).seq
      ((repBlock1 15 ((Block.atom 1).seq ((Block.atom 1).seq (Block.atom 3)))).seq
        ((repBlock1 31 (Block.atom 2)).seq skipRightNonBlank)))

private theorem wipeTailRegs1to15_pos : 0 < wipeTailRegs1to15.len := by
  dsimp only [wipeTailRegs1to15]; simp [Block.seq_len]

/-- Execution semantics of `wipeTailRegs1to15` for `1 ≤ m`, consuming exactly `2 * m + 79` transitions. -/
theorem wipeTailRegs1to15_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed wipeTailRegs1to15 p base exits) (m M : Nat) (hm : 1 ≤ m) (R : List Symbol) :
    Executes (step p)
      (entry wipeTailRegs1to15 base exits,
        stLeftTape (List.replicate m false :: List.replicate 15 []) M R)
      (2 * m + 79)
      (exits 0, (List.replicate m (some false) ++ List.replicate (31 + M) none, none, R)) := by
  rw [entry_of_pos wipeTailRegs1to15_pos]
  let tail15 := (List.replicate 15 [none, some true]).flatten ++ List.replicate M none
  have hst : stLeftTape (List.replicate m false :: List.replicate 15 []) M R =
      (List.replicate m (some false) ++ some true :: tail15, none, R) := by
    have hmap : List.map (· ++ [true]) (List.replicate 15 ([] : Word)) = List.replicate 15 [true] := by decide
    simp only [stLeftTape, stWords, List.map_cons, hmap]
    rw [stEncodeLeft_repEmpty 15 _ (by simp)]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, tail15,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hst]
  let B1 := Block.loop (Block.branch3 (k := 2) (0, 3) (1, 1) (0, 3))
  let B2 := repBlock1 15 ((Block.atom 1).seq ((Block.atom 1).seq (Block.atom 3)))
  let B3 := repBlock1 31 (Block.atom 2)
  have hB1_pos : 0 < B1.len := by decide
  have hB2_pos : 0 < B2.len := by decide
  have hB3_pos : 0 < B3.len := by decide
  have hrest_pos : 0 < (B1.seq (B2.seq (B3.seq skipRightNonBlank))).len := by
    simp only [Block.seq_len, skipRightNonBlank_len]; omega
  have hstep1 := hinst.seq_right
  have hB1 : Installed B1 p (base + 1) (exits1 (base + 1 + B1.len)) := by
    have hp : 0 < (B2.seq (B3.seq skipRightNonBlank)).len := by
      simp only [Block.seq_len, skipRightNonBlank_len]; omega
    have hraw := hstep1.seq_left (Or.inr hp)
    rw [entry_of_pos hp] at hraw
    simpa only [show (Block.atom 1).len = 1 by rfl, Nat.add_assoc] using hraw
  have hB2 : Installed B2 p (base + 1 + B1.len) (exits1 (base + 1 + B1.len + B2.len)) := by
    have hp : 0 < (B3.seq skipRightNonBlank).len := by
      simp only [Block.seq_len, skipRightNonBlank_len]; omega
    have hraw := hstep1.seq_right.seq_left (Or.inr hp)
    rw [entry_of_pos hp] at hraw
    simpa only [show (Block.atom 1).len = 1 by rfl, Nat.add_assoc] using hraw
  have hB3 : Installed B3 p (base + 1 + B1.len + B2.len)
      (exits1 (base + 1 + B1.len + B2.len + B3.len)) := by
    have hp : 0 < skipRightNonBlank.len := by rw [skipRightNonBlank_len]; omega
    have hraw := hstep1.seq_right.seq_right.seq_left (Or.inr hp)
    rw [entry_of_pos hp] at hraw
    simpa only [show (Block.atom 1).len = 1 by rfl, Nat.add_assoc] using hraw
  have hB4 : Installed skipRightNonBlank p (base + 1 + B1.len + B2.len + B3.len) exits := by
    simpa only [show (Block.atom 1).len = 1 by rfl, Nat.add_assoc] using
      hstep1.seq_right.seq_right.seq_right
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have s0 := atom_seq_exec' 1 hinst hrest_pos
    (List.replicate (m' + 1) (some false) ++ some true :: tail15, none, R)
    (rfl : action 1 (List.replicate (m' + 1) (some false) ++ some true :: tail15, none, R) =
      some (List.replicate m' (some false) ++ some true :: tail15, some false, none :: R))
  have hloop_scan : ∀ i accLen,
      Executes (step p)
        (entry B1 (base + 1) (exits1 (base + 1 + B1.len)),
          (List.replicate i (some false) ++ some true :: tail15, some false,
            List.replicate accLen (some false) ++ none :: R))
        (i + 2)
        (base + 1 + B1.len, (tail15, none, List.replicate (i + 1 + accLen) (some false) ++ none :: R)) := by
    intro i accLen
    induction i generalizing accLen with
    | zero =>
        rw [entry_of_pos hB1_pos]
        have hb := hB1.loop (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 1) (0, 3)).len)
        have st1 := Block.branch3_exec hb
          (t := (some true :: tail15, some false, List.replicate accLen (some false) ++ none :: R))
          (t' := (tail15, some true, List.replicate (accLen + 1) (some false) ++ none :: R))
          (by rw [List.replicate_succ]; rfl)
        have st2 := Block.branch3_exec hb
          (t := (tail15, some true, List.replicate (accLen + 1) (some false) ++ none :: R))
          (t' := (tail15, none, List.replicate (1 + accLen) (some false) ++ none :: R))
          (by rw [show 1 + accLen = accLen + 1 by omega]; rfl)
        simpa [exits2] using execComp st1 st2
    | succ i ih =>
        rw [entry_of_pos hB1_pos] at ih ⊢
        have hb := hB1.loop (by decide : 0 < (Block.branch3 (k := 2) (0, 3) (1, 1) (0, 3)).len)
        have st := Block.branch3_exec hb
          (t := (some false :: List.replicate i (some false) ++ some true :: tail15, some false,
            List.replicate accLen (some false) ++ none :: R))
          (t' := (List.replicate i (some false) ++ some true :: tail15, some false,
            List.replicate (accLen + 1) (some false) ++ none :: R))
          (by rw [List.replicate_succ]; rfl)
        simp only [exits2_one] at st
        have ih' := ih (accLen + 1)
        rw [show i + 1 + (accLen + 1) = i + 1 + 1 + accLen by omega] at ih'
        have := execComp st ih'
        rwa [show 1 + (i + 2) = i + 1 + 2 by omega] at this
  have s1 := hloop_scan m' 0
  simp only [List.replicate_succ, List.replicate_zero, Nat.add_zero] at s1
  rw [entry_of_pos hB1_pos] at s1
  let inv15 : Nat → TapeData → Prop := fun i t =>
    i ≤ 15 ∧ t = ((List.replicate i [none, some true]).flatten ++ List.replicate M none, none,
      List.replicate (2 * (15 - i)) none ++ List.replicate (m' + 1) (some false) ++ none :: R)
  have h15 := repBlock1_exec 15 hB2 inv15 3 (fun i b ex t hsub ht => by
    obtain ⟨hi, rfl⟩ := ht
    have hlt15 : i + 1 ≤ 15 := hi
    have hfl : (List.replicate (i + 1) [none, some true]).flatten ++ List.replicate M none =
        none :: some true :: ((List.replicate i [none, some true]).flatten ++ List.replicate M none) := by
      rw [List.replicate_succ, List.flatten_cons]; rfl
    have ha1 : action 1
        (none :: some true :: ((List.replicate i [none, some true]).flatten ++ List.replicate M none),
          none, List.replicate (2 * (15 - (i + 1))) none ++ List.replicate (m' + 1) (some false) ++ none :: R) =
        some (some true :: ((List.replicate i [none, some true]).flatten ++ List.replicate M none),
          none, none :: List.replicate (2 * (15 - (i + 1))) none ++
            List.replicate (m' + 1) (some false) ++ none :: R) := rfl
    have ha2 : action 1
        (some true :: ((List.replicate i [none, some true]).flatten ++ List.replicate M none),
          none, none :: List.replicate (2 * (15 - (i + 1))) none ++
            List.replicate (m' + 1) (some false) ++ none :: R) =
        some ((List.replicate i [none, some true]).flatten ++ List.replicate M none,
          some true, none :: none :: List.replicate (2 * (15 - (i + 1))) none ++
            List.replicate (m' + 1) (some false) ++ none :: R) := rfl
    have st1 := atom_seq_exec' 1 hsub (by decide) _ ha1
    have st2 := atom_seq_exec' 1 hsub.seq_right (by decide) _ ha2
    have st3 := Block.atom_exec hsub.seq_right.seq_right
      (t := ((List.replicate i [none, some true]).flatten ++ List.replicate M none, some true,
        none :: none :: List.replicate (2 * (15 - (i + 1))) none ++
          List.replicate (m' + 1) (some false) ++ none :: R))
      (t' := ((List.replicate i [none, some true]).flatten ++ List.replicate M none, none,
        none :: none :: List.replicate (2 * (15 - (i + 1))) none ++
          List.replicate (m' + 1) (some false) ++ none :: R)) rfl
    rw [entry_of_pos (by decide : 0 < ((Block.atom 1).seq ((Block.atom 1).seq (Block.atom 3))).len)]
    rw [hfl]
    refine ⟨_, execComp st1 (execComp st2 st3), by omega, ?_⟩
    have heq2 : 2 * (15 - i) = 2 * (15 - (i + 1)) + 2 := by omega
    rw [heq2, List.replicate_add]
    simp only [List.append_assoc, List.replicate_succ, List.replicate_zero,
      List.nil_append, List.cons_append])
    (tail15, none, List.replicate (m' + 1) (some false) ++ none :: R)
    ⟨le_refl _, by simp [tail15]⟩
  obtain ⟨t2, s2, _, ht2⟩ := h15
  rw [entry_of_pos hB2_pos] at s2
  rw [show 15 - 0 = 15 by rfl, show 2 * 15 = 30 by rfl, List.replicate_zero,
    List.flatten_nil, List.nil_append] at ht2
  let inv31 : Nat → TapeData → Prop := fun i t =>
    if i = 0 then
      t = (List.replicate (31 + M) none, some false, List.replicate m' (some false) ++ none :: R)
    else
      i ≤ 31 ∧ t = (List.replicate (31 - i + M) none, none,
        List.replicate (i - 1) none ++ List.replicate (m' + 1) (some false) ++ none :: R)
  have h31 := repBlock1_exec 31 hB3 inv31 1 (fun i b ex t hsub ht => by
    dsimp only [inv31] at ht
    simp only [Nat.succ_ne_zero, ↓reduceIte] at ht
    obtain ⟨hi, rfl⟩ := ht
    cases i with
    | zero =>
        simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
        have ha : action 2 (List.replicate (31 - 1 + M) none, none,
            List.replicate (m' + 1) (some false) ++ none :: R) =
            some (List.replicate (31 + M) none, some false,
              List.replicate m' (some false) ++ none :: R) := by
          change some (none :: List.replicate (31 - 1 + M) none, some false,
              List.replicate m' (some false) ++ none :: R) = _
          rw [show 31 + M = (31 - 1 + M) + 1 by omega, List.replicate_succ]
        exact ⟨_, by simpa [entry_of_pos (by decide : 0 < (Block.atom 2).len)] using
          Block.atom_exec hsub ha, rfl⟩
    | succ k =>
        have ha : action 2 (List.replicate (31 - (k + 2) + M) none, none,
            List.replicate (k + 1) none ++ List.replicate (m' + 1) (some false) ++ none :: R) =
            some (List.replicate (31 - (k + 1) + M) none, none,
              List.replicate k none ++ List.replicate (m' + 1) (some false) ++ none :: R) := by
          change some (none :: List.replicate (31 - (k + 2) + M) none, none,
              (List.replicate (k + 1) none ++ List.replicate (m' + 1) (some false) ++ none :: R).tail) = _
          rw [List.replicate_succ (n := k), List.cons_append, List.cons_append, List.tail_cons,
            show 31 - (k + 1) + M = (31 - (k + 2) + M) + 1 by omega,
            List.replicate_succ (n := 31 - (k + 2) + M)]
        refine ⟨_, by simpa [entry_of_pos (by decide : 0 < (Block.atom 2).len)] using
          Block.atom_exec hsub ha, ?_⟩
        dsimp only [inv31]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨by omega, by simp [List.append_assoc]⟩)
    t2 (by subst ht2; dsimp only [inv31]; simp)
  obtain ⟨t3, s3, ht3⟩ := h31
  rw [entry_of_pos hB3_pos] at s3
  dsimp only [inv31] at ht3
  simp only [↓reduceIte] at ht3
  have s4_raw := skipRightNonBlank_exec hB4 (List.replicate (m' + 1) false) (List.replicate (31 + M) none) R
  have hs4_end : (List.map some (List.replicate (m' + 1) false)).reverse ++ List.replicate (31 + M) none =
      List.replicate (m' + 1) (some false) ++ List.replicate (31 + M) none := by
    simp [List.map_replicate, List.reverse_replicate]
  have hs4_in : (List.map some (List.replicate (m' + 1) false) ++ none :: R).head?.getD none = some false ∧
      (List.map some (List.replicate (m' + 1) false) ++ none :: R).tail =
      List.replicate m' (some false) ++ none :: R := by
    simp [List.map_replicate, List.replicate_succ]
  rw [entry_of_pos (by rw [skipRightNonBlank_len]; omega), hs4_in.1, hs4_in.2,
    List.length_replicate, hs4_end] at s4_raw
  subst ht2 ht3
  have hcomp := execComp s0 (execComp s1 (execComp s2 (execComp s3 s4_raw)))
  simpa [show 1 + (m' + 2 + (15 * 3 + (31 * 1 + (m' + 1 + 1)))) = 2 * (m' + 1) + 79 by omega] using hcomp

/-- Value of a little-endian binary `Word` (least significant bit at index `0`). -/
def leVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * leVal bs

/-- `leVal` of an all-`false` word is `0`. -/
@[simp] theorem leVal_replicate_false (m : Nat) : leVal (List.replicate m false) = 0 := by
  induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, leVal, ih]

/-- `leVal bs` is strictly below `2 ^ bs.length`. -/
theorem leVal_lt (bs : Word) : leVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      simp only [leVal, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Pure specification of incrementing a little-endian counter `(overflow, nextBits)`. -/
def binIncStep : Word → Bool × Word
  | [] => (true, [])
  | false :: bs => (false, true :: bs)
  | true :: bs => let r := binIncStep bs; (r.1, false :: r.2)

/-- Length preservation and exact arithmetic invariant of `binIncStep`. -/
theorem binIncStep_spec (bs : Word) :
    (binIncStep bs).2.length = bs.length ∧
    leVal (binIncStep bs).2 + (if (binIncStep bs).1 then 2 ^ bs.length else 0) = leVal bs + 1 := by
  induction bs with
  | nil => simp [binIncStep, leVal]
  | cons b bs ih =>
      cases b with
      | false => simp [binIncStep, leVal]; omega
      | true =>
          simp only [binIncStep, List.length_cons, leVal, ih.1, true_and]
          by_cases hov : (binIncStep bs).1 <;> simp [hov] at ih ⊢
          · rw [Nat.pow_succ]; omega
          · omega

/-- Increment the little-endian binary word immediately left of head, exiting `0` on overflow
(`all true -> all false`) or `1` on carry-absorbed increment, in at most `3 * m + 3` transitions. -/
def binIncBlock : Block 2 :=
  (Block.atom 1).seq
    (loop2
      (seq3 (Block.branch3 (0, 2) (1, 5) (2, 4))
        (skipRightNonBlank.retarget (fun _ => 0))
        (skipRightNonBlank.retarget (fun _ => 1))
        ((Block.atom 1).retarget (fun _ => 2))))

private theorem binIncBlock_pos : 0 < binIncBlock.len := by
  dsimp only [binIncBlock]; simp [Block.seq_len]

/-- Execution semantics of `binIncBlock` on any non-empty little-endian counter `bs` backed by `tailN` blanks. -/
theorem binIncBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed binIncBlock p base exits) (bs : Word) (hbs : 1 ≤ bs.length)
    (tailN : Nat) (R : List Symbol) :
    ∃ k ≤ 3 * bs.length + 3, ∃ tailN',
      let res := binIncStep bs
      Executes (step p)
        (entry binIncBlock base exits, (bs.map some ++ List.replicate tailN none, none, R))
        k
        (exits (if res.1 then 0 else 1), (res.2.map some ++ List.replicate tailN' none, none, R)) := by
  rw [entry_of_pos binIncBlock_pos]
  let body := seq3 (Block.branch3 (k := 3) (0, 2) (1, 5) (2, 4))
    (skipRightNonBlank.retarget (fun _ => (0 : Fin 3)))
    (skipRightNonBlank.retarget (fun _ => (1 : Fin 3)))
    ((Block.atom 1).retarget (fun _ => (2 : Fin 3)))
  have hbody_pos : 0 < body.len := by
    dsimp only [body]; rw [seq3_len, Block.retarget_len, skipRightNonBlank_len]; omega
  have hloop : Installed (loop2 body) p (base + 1) exits := hinst.seq_right
  have hbody := installed_loop2 hbody_pos hloop
  obtain ⟨hbr, hc0, hc1, hc2⟩ := Installed.seq3_parts (by decide : 0 < 3) hbody
  have hc0' := hc0.retarget
  have hc1' := hc1.retarget
  have hc2' := hc2.retarget
  have hc0_pos : 0 < (skipRightNonBlank.retarget (k := 3) (fun _ => 0)).len := by
    rw [Block.retarget_len, skipRightNonBlank_len]; exact Nat.zero_lt_one
  have hc1_pos : 0 < (skipRightNonBlank.retarget (k := 3) (fun _ => 1)).len := by
    rw [Block.retarget_len, skipRightNonBlank_len]; exact Nat.zero_lt_one
  have hc2_pos : 0 < ((Block.atom 1).retarget (k := 3) (fun _ => 2)).len := by
    rw [Block.retarget_len]; decide
  have hinner : ∀ (pref : Nat) (vs : Word) (tn : Nat),
      pref + vs.length = bs.length →
      ∃ k ≤ 3 * vs.length + 2 + pref, ∃ tailN',
        let res := binIncStep vs
        let headSym : Symbol := match vs with | [] => none | b :: _ => some b
        let restL : List Symbol := match vs with
          | [] => List.replicate tn none
          | _ :: vs' => vs'.map some ++ List.replicate tn none
        Executes (step p)
          (base + 1, (restL, headSym, List.replicate pref (some false) ++ none :: R))
          k
          (exits (if res.1 then 0 else 1),
            ((List.replicate pref false ++ res.2).map some ++ List.replicate tailN' none, none, R)) := by
    intro pref vs
    induction vs generalizing pref with
    | nil =>
        intro tn hlen
        have hpref : 1 ≤ pref := by simp only [List.length_nil] at hlen; omega
        obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hpref
        have st1 := Block.branch3_exec hbr
          (t := (List.replicate tn none, none, List.replicate (p' + 1) (some false) ++ none :: R))
          (t' := (none :: List.replicate tn none, some false, List.replicate p' (some false) ++ none :: R))
          (by rw [List.replicate_succ]; rfl)
        simp only [exits3_zero, entry_of_pos hc0_pos] at st1
        have st2 : Executes (step p)
            (base + 1 + (Block.branch3 (k := 3) (0, 2) (1, 5) (2, 4)).len,
              none :: List.replicate tn none, some false, List.replicate p' (some false) ++ none :: R)
            (p' + 2)
            (exits3 (exits 0) (exits 1) (base + 1) 0,
              List.replicate (p' + 1) (some false) ++ List.replicate (tn + 1) none, none, R) := by
          have sraw := skipRightNonBlank_exec hc0' (List.replicate (p' + 1) false)
            (List.replicate (tn + 1) none) R
          have hsraw_end : (List.map some (List.replicate (p' + 1) false)).reverse ++
                List.replicate (tn + 1) none =
              List.replicate (p' + 1) (some false) ++ List.replicate (tn + 1) none := by
            simp [List.map_replicate, List.reverse_replicate]
          have hsraw_in : (List.map some (List.replicate (p' + 1) false) ++ none :: R).head?.getD none =
              some false ∧
              (List.map some (List.replicate (p' + 1) false) ++ none :: R).tail =
              List.replicate p' (some false) ++ none :: R := by
            simp [List.map_replicate, List.replicate_succ]
          rw [entry_of_pos (by rw [skipRightNonBlank_len]; exact Nat.zero_lt_one),
            hsraw_in.1, hsraw_in.2, List.length_replicate, hsraw_end] at sraw
          simpa [List.replicate_succ] using sraw
        refine ⟨1 + (p' + 1 + 1), by omega, tn + 1, ?_⟩
        simpa [binIncStep, List.map_replicate] using execComp st1 st2
    | cons v vs' ih =>
        intro tn hlen
        cases v with
        | false =>
            have st1 := Block.branch3_exec hbr
              (t := (vs'.map some ++ List.replicate tn none, some false,
                List.replicate pref (some false) ++ none :: R))
              (t' := (vs'.map some ++ List.replicate tn none, some true,
                List.replicate pref (some false) ++ none :: R)) rfl
            simp only [exits3_one, entry_of_pos hc1_pos] at st1
            have st2 := skipRightNonBlank_exec hc1' (true :: List.replicate pref false)
              (vs'.map some ++ List.replicate tn none) R
            simp only [List.map_cons, List.map_replicate, List.cons_append, List.head?_cons,
              Option.getD_some, List.tail_cons, List.length_cons, List.length_replicate,
              List.reverse_cons, List.reverse_replicate] at st2
            rw [entry_of_pos (by rw [skipRightNonBlank_len]; exact Nat.zero_lt_one)] at st2
            have hl : (List.replicate pref (some false) ++ [some true]) ++
                (vs'.map some ++ List.replicate tn none) =
                (List.replicate pref false ++ true :: vs').map some ++ List.replicate tn none := by
              simp [List.map_replicate, List.append_assoc]
            rw [hl] at st2
            refine ⟨1 + (pref + 2), by simp; omega, tn, ?_⟩
            simpa [binIncStep] using execComp st1 st2
        | true =>
            have st1 := Block.branch3_exec hbr
              (t := (vs'.map some ++ List.replicate tn none, some true,
                List.replicate pref (some false) ++ none :: R))
              (t' := (vs'.map some ++ List.replicate tn none, some false,
                List.replicate pref (some false) ++ none :: R)) rfl
            simp only [exits3_two, entry_of_pos hc2_pos] at st1
            have hrw_pref : ∀ w : Word,
                List.map some (List.replicate (pref + 1) false ++ w) =
                  List.map some (List.replicate pref false ++ false :: w) := fun w => by
              simp [List.replicate_succ', List.append_assoc]
            cases vs' with
            | nil =>
                cases tn with
                | zero =>
                    have st2 := Block.atom_exec hc2'
                      (t := ([], some false, List.replicate pref (some false) ++ none :: R))
                      (t' := ([], none, List.replicate (pref + 1) (some false) ++ none :: R))
                      (by rw [List.replicate_succ]; rfl)
                    obtain ⟨rem, hrem, tn', hex⟩ := ih (pref + 1) 0 (by simp at hlen ⊢; omega)
                    dsimp only at hex; rw [hrw_pref] at hex
                    refine ⟨1 + (1 + rem), by simp at hrem ⊢; omega, tn', ?_⟩
                    simpa [binIncStep, exits3] using execComp st1 (execComp st2 hex)
                | succ tn' =>
                    have st2 := Block.atom_exec hc2'
                      (t := (List.replicate (tn' + 1) none, some false,
                        List.replicate pref (some false) ++ none :: R))
                      (t' := (List.replicate tn' none, none,
                        List.replicate (pref + 1) (some false) ++ none :: R))
                      (by rw [List.replicate_succ, List.replicate_succ]; rfl)
                    obtain ⟨rem, hrem, tn'', hex⟩ := ih (pref + 1) tn' (by simp at hlen ⊢; omega)
                    dsimp only at hex; rw [hrw_pref] at hex
                    refine ⟨1 + (1 + rem), by simp at hrem ⊢; omega, tn'', ?_⟩
                    simpa [binIncStep, exits3] using execComp st1 (execComp st2 hex)
            | cons u us =>
                have st2 := Block.atom_exec hc2'
                  (t := (some u :: us.map some ++ List.replicate tn none, some false,
                    List.replicate pref (some false) ++ none :: R))
                  (t' := (us.map some ++ List.replicate tn none, some u,
                    List.replicate (pref + 1) (some false) ++ none :: R))
                  (by rw [List.replicate_succ]; rfl)
                obtain ⟨rem, hrem, tn', hex⟩ := ih (pref + 1) tn (by simp at hlen ⊢; omega)
                dsimp only at hex; rw [hrw_pref] at hex
                refine ⟨1 + (1 + rem), by simp at hrem ⊢; omega, tn', ?_⟩
                cases hres : (binIncStep (u :: us)).1
                · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hex
                  simpa [binIncStep, hres] using execComp st1 (execComp st2 hex)
                · simp only [hres, ↓reduceIte] at hex
                  simpa [binIncStep, hres] using execComp st1 (execComp st2 hex)
  rcases bs with _ | ⟨b₀, bs_rest⟩
  · cases hbs
  · have s0 := atom_seq_exec' 1 hinst (by rw [loop2_len]; exact hbody_pos)
      (some b₀ :: bs_rest.map some ++ List.replicate tailN none, none, R)
      (rfl : action 1 (some b₀ :: bs_rest.map some ++ List.replicate tailN none, none, R) =
        some (bs_rest.map some ++ List.replicate tailN none, some b₀, none :: R))
    cases b₀ with
    | false =>
        have s0' := Block.branch3_exec hbr
          (t := (bs_rest.map some ++ List.replicate tailN none, some false, none :: R))
          (t' := (bs_rest.map some ++ List.replicate tailN none, some true, none :: R)) rfl
        simp only [exits3_one, entry_of_pos hc1_pos] at s0'
        have s1' := skipRightNonBlank_exec hc1' [true]
          (bs_rest.map some ++ List.replicate tailN none) R
        simp only [List.map_cons, List.map_nil, List.cons_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.length_cons, List.length_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append] at s1'
        rw [entry_of_pos (by rw [skipRightNonBlank_len]; exact Nat.zero_lt_one)] at s1'
        exact ⟨4, by simp; omega, tailN, by
          simpa [binIncStep] using execComp s0 (execComp s0' s1')⟩
    | true =>
        have s1' := Block.branch3_exec hbr
          (t := (bs_rest.map some ++ List.replicate tailN none, some true, none :: R))
          (t' := (bs_rest.map some ++ List.replicate tailN none, some false, none :: R)) rfl
        simp only [exits3_two, entry_of_pos hc2_pos] at s1'
        cases bs_rest with
        | nil =>
            cases tailN with
            | zero =>
                have s2' := Block.atom_exec hc2' (t := ([], some false, none :: R))
                  (t' := ([], none, [some false, none] ++ R)) rfl
                obtain ⟨k', hk', tn'', hex'⟩ := hinner 1 [] 0 (by simp)
                refine ⟨1 + (1 + (1 + k')), by simp at hk' ⊢; omega, tn'', ?_⟩
                simpa [binIncStep, exits3] using execComp s0 (execComp s1' (execComp s2' hex'))
            | succ tn =>
                have s2' := Block.atom_exec hc2'
                  (t := (List.replicate (tn + 1) none, some false, none :: R))
                  (t' := (List.replicate tn none, none, [some false, none] ++ R)) rfl
                obtain ⟨k', hk', tn'', hex'⟩ := hinner 1 [] tn (by simp)
                refine ⟨1 + (1 + (1 + k')), by simp at hk' ⊢; omega, tn'', ?_⟩
                simpa [binIncStep, exits3] using execComp s0 (execComp s1' (execComp s2' hex'))
        | cons u us =>
            have s2' := Block.atom_exec hc2'
              (t := (some u :: us.map some ++ List.replicate tailN none, some false, none :: R))
              (t' := (us.map some ++ List.replicate tailN none, some u, [some false, none] ++ R)) rfl
            obtain ⟨k', hk', tn'', hex'⟩ := hinner 1 (u :: us) tailN (by simp; omega)
            refine ⟨1 + (1 + (1 + k')), by simp at hk' ⊢; omega, tn'', ?_⟩
            dsimp only at hex'
            cases hres : (binIncStep (u :: us)).1
            · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hex'
              simpa [binIncStep, hres] using execComp s0 (execComp s1' (execComp s2' hex'))
            · simp only [hres, ↓reduceIte] at hex'
              simpa [binIncStep, hres] using execComp s0 (execComp s1' (execComp s2' hex'))

/-- Shift an entire non-empty word `bs` on the left tape one cell further left into trailing
blanks, inserting one `none` cell to the right of head without moving `R`, in `3 * bs.length + 3` steps. -/
def binShiftLeftCore : Block 1 :=
  ⟨6,
   fun base exits =>
     [constRow (base + 1) 1,
      branchRow (exits 0, 2) (base + 2, 3) (base + 3, 3),
      constRow (base + 4) 1,
      constRow (base + 5) 1,
      branchRow (exits 0, 4) (base + 2, 4) (base + 3, 4),
      branchRow (exits 0, 5) (base + 2, 5) (base + 3, 5)],
   fun _ _ => rfl⟩

/-- Complete one-cell left shifter for the binary counter, followed by `skipRightNonBlank` to park
immediately right of the shifted word `bs`. -/
def binShiftLeft : Block 1 := binShiftLeftCore.seq skipRightNonBlank

private theorem binShiftLeft_pos : 0 < binShiftLeft.len := by
  dsimp only [binShiftLeft]; rw [Block.seq_len]; decide

/-- Exact `3 * bs.length + 3`-step execution of `binShiftLeft` on any non-empty `bs`. -/
theorem binShiftLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed binShiftLeft p base exits) (bs : Word) (hbs : 1 ≤ bs.length)
    (tailN : Nat) (R : List Symbol) :
    ∃ tailN', Executes (step p)
      (entry binShiftLeft base exits, (bs.map some ++ List.replicate tailN none, none, R))
      (3 * bs.length + 3)
      (exits 0, (bs.map some ++ List.replicate tailN' none, none, none :: R)) := by
  rw [entry_of_pos binShiftLeft_pos]
  have hC := hinst.seq_left (Or.inr (by rw [skipRightNonBlank_len]; exact Nat.zero_lt_one))
  have hS := hinst.seq_right
  have hex0 : base + 6 = entry skipRightNonBlank (base + binShiftLeftCore.len) exits := by
    rw [entry_of_pos (by rw [skipRightNonBlank_len]; exact Nat.zero_lt_one)]; rfl
  have hlt_all : base + 1 < p.length ∧ base + 2 < p.length ∧ base + 3 < p.length ∧
      base + 4 < p.length ∧ base + 5 < p.length ∧ base + 6 < p.length := by
    have := hinst.2.1
    dsimp only [binShiftLeft, Block.seq_len, binShiftLeftCore, skipRightNonBlank_len] at this
    omega
  have hrow : ∀ j < 6, p[base + j]? =
      (let rows := binShiftLeftCore.rows base (exits1 (base + 6)); rows[j]?) := by
    intro j hj
    simpa [hex0] using hC.2.2 j hj
  have stepAt : ∀ {j op next : Nat} {t t' : TapeData}, j < 6 → next < p.length →
      BinaryMachine.lookup p (base + j) t.2.1 = some (next, op) → action op t = some t' →
      Executes (step p) (base + j, t) 1 (next, t') := fun hj hnext hl ha =>
    Executes.next (by simp only [step, hl, Option.bind_some, hnext, ↓reduceIte, ha, Option.map_some])
      (Executes.refl _)
  have hl0 : ∀ a, BinaryMachine.lookup p (base + 0) a = some (base + 1, 1) := fun a => by
    unfold BinaryMachine.lookup; rw [hrow 0 (by decide)]; simp [binShiftLeftCore, constRow_get]
  have hl1 : ∀ b : Bool, BinaryMachine.lookup p (base + 1) (some b) =
      some (base + (if b then 3 else 2), 3) := fun b => by
    unfold BinaryMachine.lookup; rw [hrow 1 (by decide)]
    cases b <;> rfl
  have hl2 : ∀ a, BinaryMachine.lookup p (base + 2) a = some (base + 4, 1) := fun a => by
    unfold BinaryMachine.lookup; rw [hrow 2 (by decide)]; simp [binShiftLeftCore, constRow_get]
  have hl3 : ∀ a, BinaryMachine.lookup p (base + 3) a = some (base + 5, 1) := fun a => by
    unfold BinaryMachine.lookup; rw [hrow 3 (by decide)]; simp [binShiftLeftCore, constRow_get]
  have hl4 : ∀ a, BinaryMachine.lookup p (base + 4) a =
      some (match a with | none => base + 6 | some false => base + 2 | some true => base + 3, 4) := fun a => by
    unfold BinaryMachine.lookup; rw [hrow 4 (by decide)]
    rcases a with _ | (_ | _) <;> rfl
  have hl5 : ∀ a, BinaryMachine.lookup p (base + 5) a =
      some (match a with | none => base + 6 | some false => base + 2 | some true => base + 3, 5) := fun a => by
    unfold BinaryMachine.lookup; rw [hrow 5 (by decide)]
    rcases a with _ | (_ | _) <;> rfl
  rcases bs with _ | ⟨b₀, bs_rest⟩
  · cases hbs
  · have s0 := stepAt (by decide) hlt_all.1 (hl0 none) (rfl : action 1
        (some b₀ :: bs_rest.map some ++ List.replicate tailN none, none, R) =
        some (bs_rest.map some ++ List.replicate tailN none, some b₀, none :: R))
    have s1 := stepAt (by decide) (by cases b₀ <;> simp <;> omega) (hl1 b₀) (rfl : action 3
        (bs_rest.map some ++ List.replicate tailN none, some b₀, none :: R) =
        some (bs_rest.map some ++ List.replicate tailN none, none, none :: R))
    have hloop : ∀ (us revAcc : Word) (c : Bool) (tn : Nat),
        revAcc.reverse ++ c :: us = b₀ :: bs_rest →
        ∃ tn', Executes (step p)
          (base + (if c then 3 else 2),
            (us.map some ++ List.replicate tn none,
              if revAcc.isEmpty then none else some (revAcc.head?.getD false),
              (if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                (if revAcc.isEmpty then [] else [none]) ++ R))
          (2 * us.length + 2)
          (base + 6,
            (List.replicate tn' none, some ((b₀ :: bs_rest).reverse.head?.getD false),
              (b₀ :: bs_rest).reverse.tail.map some ++ none :: none :: R)) := by
      intro us
      induction us with
      | nil =>
          intro revAcc c tn hacc
          have hr_eq : c :: revAcc = (b₀ :: bs_rest).reverse := by
            have := congrArg List.reverse hacc
            simpa using this
          have stepL : ∀ (prev : Symbol) (rr : List Symbol),
              Executes (step p) (base + (if c then 3 else 2), (List.replicate tn none, prev, rr)) 1
                (base + (if c then 5 else 4),
                  ((List.replicate tn none).tail, (List.replicate tn none).head?.getD none, prev :: rr)) := by
            intro prev rr
            cases c with
            | false => exact stepAt (by decide) hlt_all.2.2.2.1 (hl2 prev) rfl
            | true => exact stepAt (by decide) hlt_all.2.2.2.2.1 (hl3 prev) rfl
          have sA := stepL
            (if revAcc.isEmpty then none else some (revAcc.head?.getD false))
            ((if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
              (if revAcc.isEmpty then [] else [none]) ++ R)
          have hfin : (if revAcc.isEmpty then none else some (revAcc.head?.getD false)) ::
              ((if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                (if revAcc.isEmpty then [] else [none]) ++ R) =
              revAcc.map some ++ none :: none :: R := by
            cases revAcc with
            | nil => rfl
            | cons r rs => simp [List.append_assoc]
          have sB : Executes (step p)
              (base + (if c then 5 else 4),
                ((List.replicate tn none).tail, none,
                  revAcc.map some ++ none :: none :: R)) 1
              (base + 6, ((List.replicate tn none).tail, some c, revAcc.map some ++ none :: none :: R)) := by
            cases tn with
            | zero =>
                cases c with
                | false => exact stepAt (by decide) hlt_all.2.2.2.2.2 (hl4 none) rfl
                | true => exact stepAt (by decide) hlt_all.2.2.2.2.2 (hl5 none) rfl
            | succ tn' =>
                cases c with
                | false => exact stepAt (by decide) hlt_all.2.2.2.2.2 (hl4 none) rfl
                | true => exact stepAt (by decide) hlt_all.2.2.2.2.2 (hl5 none) rfl
          have htn : (List.replicate tn (none : Symbol)).tail = List.replicate (tn - 1) (none : Symbol) := by
            cases tn <;> rfl
          have hhead : ((List.replicate tn (none : Symbol)).head?.getD (none : Symbol)) = (none : Symbol) := by
            cases tn <;> rfl
          rw [hhead, hfin] at sA
          have hhead_rev : (b₀ :: bs_rest).reverse.head?.getD false = c := by
            rw [← hr_eq]; rfl
          have htail_rev : (b₀ :: bs_rest).reverse.tail = revAcc := by
            rw [← hr_eq]; rfl
          refine ⟨tn - 1, ?_⟩
          have hc := execComp sA sB
          simp only [List.length_nil]
          rw [htn] at hc
          rw [hhead_rev, htail_rev]
          exact hc
      | cons u us' ih =>
          intro revAcc c tn hacc
          have hstep2 : Executes (step p)
              (base + (if c then 3 else 2),
                (some u :: us'.map some ++ List.replicate tn none,
                  if revAcc.isEmpty then none else some (revAcc.head?.getD false),
                  (if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                    (if revAcc.isEmpty then [] else [none]) ++ R)) 2
              (base + (if u then 3 else 2),
                (us'.map some ++ List.replicate tn none, some c,
                  revAcc.map some ++ none :: none :: R)) := by
            have sA : Executes (step p)
                (base + (if c then 3 else 2),
                  (some u :: us'.map some ++ List.replicate tn none,
                    if revAcc.isEmpty then none else some (revAcc.head?.getD false),
                    (if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                      (if revAcc.isEmpty then [] else [none]) ++ R)) 1
                (base + (if c then 5 else 4),
                  (us'.map some ++ List.replicate tn none, some u,
                    revAcc.map some ++ none :: none :: R)) := by
              have hfin : (if revAcc.isEmpty then none else some (revAcc.head?.getD false)) ::
                  ((if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                    (if revAcc.isEmpty then [] else [none]) ++ R) =
                  revAcc.map some ++ none :: none :: R := by
                cases revAcc with
                | nil => rfl
                | cons r rs => simp [List.append_assoc]
              let prevSym : Symbol := if revAcc.isEmpty then none else some (revAcc.head?.getD false)
              let restRight : List Symbol :=
                (if revAcc.isEmpty then [] else revAcc.tail.map some) ++ none ::
                  (if revAcc.isEmpty then [] else [none]) ++ R
              have ha_sA : action 1
                  (some u :: us'.map some ++ List.replicate tn none, prevSym, restRight) =
                  some (us'.map some ++ List.replicate tn none, some u,
                    revAcc.map some ++ none :: none :: R) := by
                change some (us'.map some ++ List.replicate tn none, some u, prevSym :: restRight) =
                  some (us'.map some ++ List.replicate tn none, some u,
                    revAcc.map some ++ none :: none :: R)
                rw [hfin]
              cases c with
              | false => exact stepAt (by decide) hlt_all.2.2.2.1 (hl2 prevSym) ha_sA
              | true => exact stepAt (by decide) hlt_all.2.2.2.2.1 (hl3 prevSym) ha_sA
            have sB : Executes (step p)
                (base + (if c then 5 else 4),
                  (us'.map some ++ List.replicate tn none, some u,
                    revAcc.map some ++ none :: none :: R)) 1
                (base + (if u then 3 else 2),
                  (us'.map some ++ List.replicate tn none, some c,
                    revAcc.map some ++ none :: none :: R)) := by
              cases c with
              | false => cases u with
                | false => exact stepAt (by decide) hlt_all.2.1 (hl4 (some false)) rfl
                | true => exact stepAt (by decide) hlt_all.2.2.1 (hl4 (some true)) rfl
              | true => cases u with
                | false => exact stepAt (by decide) hlt_all.2.1 (hl5 (some false)) rfl
                | true => exact stepAt (by decide) hlt_all.2.2.1 (hl5 (some true)) rfl
            exact execComp sA sB
          -- `sB` puts `some c` under head and pushes `revAcc`, matching `ih (c :: revAcc) u tn`:
          obtain ⟨tn', hex_ih⟩ := ih (c :: revAcc) u tn (by simpa [List.append_assoc] using hacc)
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
            Option.getD_some, List.tail_cons, List.cons_append, List.append_assoc, List.nil_append] at hex_ih
          refine ⟨tn', ?_⟩
          rw [show 2 * (u :: us').length + 2 = 2 + (2 * us'.length + 2) by simp only [List.length_cons]; omega]
          exact execComp hstep2 hex_ih
    obtain ⟨tn', s2⟩ := hloop bs_rest [] b₀ tailN rfl
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append] at s2
    have s3 := skipRightNonBlank_exec hS (b₀ :: bs_rest).reverse (List.replicate tn' none) (none :: R)
    have hrev_len : (b₀ :: bs_rest).reverse.length = (b₀ :: bs_rest).length :=
      List.length_reverse (as := b₀ :: bs_rest)
    have hrev_ne : (b₀ :: bs_rest).reverse ≠ [] := by simp
    have hsplit : ((b₀ :: bs_rest).reverse.map some ++ none :: (none :: R)).head?.getD none =
        some ((b₀ :: bs_rest).reverse.head?.getD false) ∧
        ((b₀ :: bs_rest).reverse.map some ++ none :: (none :: R)).tail =
        (b₀ :: bs_rest).reverse.tail.map some ++ none :: none :: R := by
      cases hr : (b₀ :: bs_rest).reverse with
      | nil => exact absurd hr hrev_ne
      | cons z zs => simp
    rw [← hex0, hsplit.1, hsplit.2, hrev_len] at s3
    simp only [List.map_reverse, List.reverse_reverse, List.length_cons] at s3
    refine ⟨tn', ?_⟩
    have htot := execComp s0 (execComp s1 (execComp s2 s3))
    have hlen : 1 + (1 + (2 * bs_rest.length + 2 + (bs_rest.length + 1 + 1))) =
        3 * (b₀ :: bs_rest).length + 3 := by simp; omega
    rwa [hlen] at htot

/-- Exponential zero-padding prefix: wipes trailing sentinels, counts from `0` to `2^m - 1`
while shifting the `m`-bit counter left by one cell each step, and writes the final `some true`
marker separating `L'` from `[some true] ++ replicate (2^m) none ++ R`. -/
def binaryZeroPadLeft : Block 1 :=
  wipeTailRegs1to15.seq
    (((loop2
        (seq2 (by decide : 0 < 3) binIncBlock
          (jumpExit 0)
          (binShiftLeft.retarget (fun _ => 2)))).retarget (fun _ => (0 : Fin 1))).seq
      ((Block.atom 1).seq ((Block.atom 5).seq ((Block.atom 1).seq (Block.atom 3)))))

private theorem binaryZeroPadLeft_pos : 0 < binaryZeroPadLeft.len := by
  dsimp only [binaryZeroPadLeft]; simp [Block.seq_len]

/-- Execution semantics of `binaryZeroPadLeft`: for `2 ≤ m`, transforms
`stLeftTape (List.replicate m false :: List.replicate 15 []) M R` into
`(List.replicate (m - 2) (some false) ++ List.replicate tailN' none, none,
  [some true] ++ List.replicate (2 ^ m) none ++ R)`
in at most `(12 * m + 16) * 2 ^ m + 100` transitions. -/
theorem binaryZeroPadLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed binaryZeroPadLeft p base exits) (m M : Nat) (hm : 2 ≤ m) (R : List Symbol) :
    ∃ k ≤ (12 * m + 16) * 2 ^ m + 100, ∃ tailN',
      Executes (step p)
        (entry binaryZeroPadLeft base exits,
          stLeftTape (List.replicate m false :: List.replicate 15 []) M R)
        k
        (exits 0,
          (List.replicate (m - 2) (some false) ++ List.replicate tailN' none, none,
            [some true] ++ List.replicate (2 ^ m) none ++ R)) := by
  rw [entry_of_pos binaryZeroPadLeft_pos]
  let loopBlk := loop2 (seq2 (by decide : 0 < 3) binIncBlock
    (jumpExit 0) (binShiftLeft.retarget (fun _ => 2)))
  let finBlk := (Block.atom 1).seq ((Block.atom 5).seq ((Block.atom 1).seq (Block.atom 3)))
  have hfin_pos : 0 < finBlk.len := by decide
  have hloop_pos : 0 < loopBlk.len := by
    dsimp only [loopBlk]; rw [loop2_len]; exact seq2_pos _ _ _ _
  have hW : Installed wipeTailRegs1to15 p base
      (exits1 (entry ((loopBlk.retarget (fun _ => (0 : Fin 1))).seq finBlk)
        (base + wipeTailRegs1to15.len) exits)) := by
    have hp : 0 < ((loopBlk.retarget (fun _ => (0 : Fin 1))).seq finBlk).len := by
      rw [Block.seq_len, Block.retarget_len]; omega
    exact hinst.seq_left (Or.inr hp)
  have hR1 := hinst.seq_right
  have hL : Installed loopBlk p (base + wipeTailRegs1to15.len) _ :=
    (hR1.seq_left (Or.inr hfin_pos)).retarget
  have hF : Installed finBlk p (base + wipeTailRegs1to15.len + loopBlk.len) exits := by
    simpa only [Block.retarget_len, Nat.add_assoc] using hR1.seq_right
  have sW := wipeTailRegs1to15_exec hW m M (by omega) R
  rw [entry_of_pos wipeTailRegs1to15_pos] at sW
  let body := seq2 (by decide : 0 < 3) binIncBlock (jumpExit 0) (binShiftLeft.retarget (fun _ => 2))
  have hbody_inst := installed_loop2 (by exact seq2_pos _ _ _ _) hL
  obtain ⟨hinc_inst, hjump_inst, hsh_inst⟩ := Installed.seq2_parts (by decide : 0 < 3)
    (by decide : 0 < (jumpExit (k := 3) 0).len)
    (by rw [Block.retarget_len]; exact binShiftLeft_pos) hbody_inst
  have hsh_inst' := hsh_inst.retarget
  let Bnd (rem : Nat) : Nat := (rem + 1) * (6 * m + 7)
  let Inv (rem : Nat) (t : TapeData) : Prop :=
    ∃ (bs : Word) (tn : Nat),
      bs.length = m ∧ rem < 2 ^ m ∧ leVal bs + rem = 2 ^ m - 1 ∧
      t = (bs.map some ++ List.replicate tn none, none, List.replicate (2 ^ m - 1 - rem) none ++ R)
  have hloop_res := loop2_exec body (by dsimp [body]; exact seq2_pos _ _ _ _) hL
    Inv
    (fun t => ∃ tn', t = (List.replicate m (some false) ++ List.replicate tn' none, none,
      List.replicate (2 ^ m - 1) none ++ R))
    (fun _ => False) Bnd
    (fun rem t hinv => by
      obtain ⟨bs, tn, hbs_len, hrem_lt, hval, rfl⟩ := hinv
      obtain ⟨kinc, hkinc, tn₁, hex_inc⟩ := binIncBlock_exec hinc_inst bs (by omega) tn
        (List.replicate (2 ^ m - 1 - (rem + 1)) none ++ R)
      rw [entry_of_pos binIncBlock_pos] at hex_inc
      have hspec := binIncStep_spec bs
      have hov_false : (binIncStep bs).1 = false := by
        by_contra htr
        have htr' : (binIncStep bs).1 = true := by cases h : (binIncStep bs).1 <;> simp_all
        have hval_eq := hspec.2
        simp [htr', hbs_len] at hval_eq
        omega
      dsimp only at hex_inc
      simp only [hov_false, Bool.false_eq_true, ↓reduceIte] at hex_inc
      rw [exits2_one] at hex_inc
      obtain ⟨tn₂, hex_sh⟩ := binShiftLeft_exec hsh_inst' (binIncStep bs).2
        (by rw [hspec.1]; omega) tn₁ (List.replicate (2 ^ m - 1 - (rem + 1)) none ++ R)
      rw [entry_of_pos binShiftLeft_pos, hspec.1] at hex_sh
      have htot := execComp hex_inc hex_sh
      rw [exits3_two, hbs_len] at htot
      have hval' : leVal (binIncStep bs).2 + rem = 2 ^ m - 1 := by
        have hv := hspec.2
        simp [hov_false] at hv
        omega
      have hrw : none :: (List.replicate (2 ^ m - 1 - (rem + 1)) none ++ R) =
          List.replicate (2 ^ m - 1 - rem) none ++ R := by
        have hpos : 1 ≤ 2 ^ m - 1 - rem := by omega
        rw [show 2 ^ m - 1 - rem = 1 + (2 ^ m - 1 - (rem + 1)) by omega, List.replicate_add]
        rfl
      have hBnd_step : Bnd (rem + 1) - Bnd rem = 6 * m + 7 := by
        dsimp only [Bnd]
        have heq : (rem + 1 + 1) * (6 * m + 7) = (rem + 1) * (6 * m + 7) + (6 * m + 7) := by ring
        omega
      have hBnd_mono : Bnd rem ≤ Bnd (rem + 1) := by dsimp only [Bnd]; nlinarith
      refine ⟨kinc + (3 * m + 3), by rw [hBnd_step]; omega, _, htot, ?_, hBnd_mono⟩
      exact ⟨(binIncStep bs).2, tn₂, hspec.1 ▸ hbs_len, by omega, hval', by rw [hrw]⟩)
    (fun t hinv => by
      obtain ⟨bs, tn, hbs_len, _, hval, rfl⟩ := hinv
      obtain ⟨kinc, hkinc, tn₁, hex_inc⟩ := binIncBlock_exec hinc_inst bs (by omega) tn
        (List.replicate (2 ^ m - 1 - 0) none ++ R)
      rw [entry_of_pos binIncBlock_pos] at hex_inc
      have hspec := binIncStep_spec bs
      have hlt_bs : leVal (binIncStep bs).2 < 2 ^ m := by
        rw [← hbs_len, ← hspec.1]; exact leVal_lt _
      have hov_true : (binIncStep bs).1 = true := by
        by_contra hfl
        have hfl' : (binIncStep bs).1 = false := by cases h : (binIncStep bs).1 <;> simp_all
        have hval_eq := hspec.2
        simp [hfl'] at hval_eq
        omega
      have hbs_all : (binIncStep bs).2 = List.replicate m false := by
        have hv := hspec.2
        simp [hov_true, hbs_len] at hv
        have hz : leVal (binIncStep bs).2 = 0 := by omega
        clear hex_inc hkinc hinst hW hR1 hL hF sW hbody_inst hinc_inst hjump_inst hsh_inst hsh_inst'
        have hall : ∀ (w : Word), leVal w = 0 → w = List.replicate w.length false := fun w hw => by
          induction w with
          | nil => rfl
          | cons b ws ihw =>
              cases b
              · simp only [leVal, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
                have hw' : leVal ws = 0 := by omega
                rw [List.length_cons, List.replicate_succ, ← ihw hw']
              · simp [leVal] at hw
        rw [hall _ hz, hspec.1, hbs_len]
      dsimp only at hex_inc
      simp only [hov_true, ↓reduceIte, hbs_all, List.map_replicate] at hex_inc
      rw [exits2_zero] at hex_inc
      have sj := jumpExit_exec 0 hjump_inst (List.replicate m (some false) ++ List.replicate tn₁ none,
        none, List.replicate (2 ^ m - 1 - 0) none ++ R)
      rw [entry_of_pos (by decide : 0 < (jumpExit (k := 3) 0).len)] at sj
      exact Or.inl ⟨kinc + 1, by dsimp [Bnd]; omega, _, execComp hex_inc sj, ⟨tn₁, by simp⟩⟩)
    (2 ^ m - 1)
    (List.replicate m (some false) ++ List.replicate (31 + M) none, none, R)
    ⟨List.replicate m false, 31 + M, List.length_replicate,
      by have := @Nat.one_le_two_pow m; omega, by simp, by simp [List.map_replicate]⟩
  rcases hloop_res with ⟨kl, hkl, t_loop, hex_L, tn_end, rfl⟩ | ⟨_, _, _, _, hfalse⟩
  · have h1p : 1 ≤ 2 ^ m := @Nat.one_le_two_pow m
    rw [entry_of_pos hloop_pos] at hex_L
    change Executes (step p) (base + wipeTailRegs1to15.len, _) kl
      (base + wipeTailRegs1to15.len + loopBlk.len, _) at hex_L
    obtain ⟨m2, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hm2 : m2 + 2 - 2 = m2 := by omega
    have stF1 := atom_seq_exec' 1 hF (by decide)
      (List.replicate (m2 + 2) (some false) ++ List.replicate tn_end none, none,
        List.replicate (2 ^ (m2 + 2) - 1) none ++ R)
      (by rw [List.replicate_succ]; rfl)
    have stF2 := atom_seq_exec' 5 hF.seq_right (by decide)
      (List.replicate (m2 + 1) (some false) ++ List.replicate tn_end none, some false,
        none :: List.replicate (2 ^ (m2 + 2) - 1) none ++ R) rfl
    have stF3 := atom_seq_exec' 1 hF.seq_right.seq_right (by decide)
      (List.replicate (m2 + 1) (some false) ++ List.replicate tn_end none, some true,
        none :: List.replicate (2 ^ (m2 + 2) - 1) none ++ R)
      (by rw [List.replicate_succ]; rfl)
    have stF4 := Block.atom_exec hF.seq_right.seq_right.seq_right
      (t := (List.replicate m2 (some false) ++ List.replicate tn_end none, some false,
        some true :: none :: List.replicate (2 ^ (m2 + 2) - 1) none ++ R))
      (t' := (List.replicate m2 (some false) ++ List.replicate tn_end none, none,
        [some true] ++ List.replicate (2 ^ (m2 + 2)) none ++ R))
      (by
        have hrep : none :: (List.replicate (2 ^ (m2 + 2) - 1) none ++ R) =
            List.replicate (2 ^ (m2 + 2)) none ++ R := by
          rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel (@Nat.one_le_two_pow (m2 + 2))]
        simp only [action, List.cons_append, List.nil_append, ← hrep]
        rfl)
    have hF_all := execComp stF1 (execComp stF2 (execComp stF3 stF4))
    have htot := execComp sW (execComp hex_L hF_all)
    refine ⟨2 * (m2 + 2) + 79 + kl + 4, ?_, tn_end, ?_⟩
    · have hbnd : kl ≤ 2 ^ (m2 + 2) * (6 * (m2 + 2) + 7) := by
        have : (2 ^ (m2 + 2) - 1 + 1) * (6 * (m2 + 2) + 7) = 2 ^ (m2 + 2) * (6 * (m2 + 2) + 7) := by
          have := @Nat.one_le_two_pow (m2 + 2); rw [Nat.sub_add_cancel this]
        simpa only [Bnd, this] using hkl
      have hm2_pow : m2 + 2 ≤ 2 ^ (m2 + 2) := by
        have : ∀ k, k ≤ 2 ^ k := fun k => by
          induction k with
          | zero => decide
          | succ k ih =>
              have h1 := @Nat.one_le_two_pow k
              rw [Nat.pow_succ]
              omega
        exact this (m2 + 2)
      have hlin : 2 * (m2 + 2) + 79 + kl + 4 ≤
          2 * 2 ^ (m2 + 2) + 2 ^ (m2 + 2) * (6 * (m2 + 2) + 7) + 83 := by
        have h2m2 := Nat.mul_le_mul_left 2 hm2_pow
        omega
      calc 2 * (m2 + 2) + 79 + kl + 4
        _ ≤ 2 * 2 ^ (m2 + 2) + 2 ^ (m2 + 2) * (6 * (m2 + 2) + 7) + 83 := hlin
        _ ≤ (12 * (m2 + 2) + 16) * 2 ^ (m2 + 2) + 100 := by nlinarith
    · rw [← Nat.add_assoc (2 * (m2 + 2) + 79) kl 4] at htot
      simpa [hm2] using htot
  · exact absurd hfalse False.elim

/-- Combine `binaryZeroPadLeft` with `framedCallBlock ExternalInitializerCandidate.baselineProgram`
to evaluate `BinaryMachine.evalCode e u (2 ^ s)` on
`stLeftTape (List.replicate m false :: List.replicate 15 []) M (markedInput (BoundedAcceptance.encode e u s))`,
using `BinaryTapeCongruence.padding` to elide the `2 * (H + 1)` trailing blanks. -/
def paddedBaselineEvalBlock : Block 2 :=
  binaryZeroPadLeft.seq (framedCallBlock ExternalInitializerCandidate.baselineProgram)

private theorem paddedBaselineEvalBlock_pos : 0 < paddedBaselineEvalBlock.len := by
  dsimp only [paddedBaselineEvalBlock]; simp [Block.seq_len, binaryZeroPadLeft_pos]

/-- Exact simulation theorem for `paddedBaselineEvalBlock`: whenever `m ≥ 2` and the tight clock
of `baselineProgram` fits below `2 ^ (m - 1)`, `paddedBaselineEvalBlock` branches to exit `1` iff
`BinaryMachine.evalCode e u (2 ^ s) = some true`, within `(12 * m + 40) * 2 ^ m + 20 * enc.length + 150`
steps. -/
theorem paddedBaselineEvalBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed paddedBaselineEvalBlock p base exits)
    (e s m M : Nat) (u : Word) (hm : 2 ≤ m)
    (htight : 256 * ((BoundedAcceptance.encode e u s).length + 1) ^ 2 +
      (2 ^ s + 1) * (256 * (2 * e + 4) ^ 4 + 35 * e + 9 * s + 96) + 2 ≤ 2 ^ (m - 1)) :
    ∃ k ≤ (12 * m + 40) * 2 ^ m + 20 * (BoundedAcceptance.encode e u s).length + 150, ∃ td',
      Executes (step p)
        (entry paddedBaselineEvalBlock base exits,
          stLeftTape (List.replicate m false :: List.replicate 15 []) M
            (FramedCallCandidate.markedInput (BoundedAcceptance.encode e u s)))
        k
        (exits (if BinaryMachine.evalCode e u (2 ^ s) = some true then 1 else 0), td') := by
  rw [entry_of_pos paddedBaselineEvalBlock_pos]
  let enc := BoundedAcceptance.encode e u s
  let H := 2 ^ (m - 1)
  have hL : Installed binaryZeroPadLeft p base _ :=
    hinst.seq_left (Or.inl (by decide : 0 < 2))
  have hR : Installed (framedCallBlock ExternalInitializerCandidate.baselineProgram) p
      (base + binaryZeroPadLeft.len) exits := hinst.seq_right
  obtain ⟨k₁, hk₁, tn', s1⟩ := binaryZeroPadLeft_exec hL m M hm
    (FramedCallCandidate.markedInput enc)
  rw [entry_of_pos binaryZeroPadLeft_pos,
    entry_of_pos (show 0 < (framedCallBlock ExternalInitializerCandidate.baselineProgram).len by
      dsimp [framedCallBlock]; omega)] at s1
  have hspec := (BinaryMachine.evaluate_spec ExternalInitializerCandidate.baselineProgram enc _ _).mp
    (baselineProgram_tight_clock e u s)
  obtain ⟨t_run, ht_run, c_run, hex_run, ho_run⟩ := hspec
  have hhalt := haltOutput_halts ExternalInitializerCandidate.baselineProgram c_run ho_run
  let L' := List.replicate (m - 2) (some false) ++ List.replicate tn' none
  obtain ⟨k₂, hk₂, s2_pad⟩ := framedCallBlock_exec hR baselineProgram_pos enc H t_run c_run none L' []
    (le_trans ht_run htight) hex_run hhalt
  have hcongr : toConfig (entry (framedCallBlock ExternalInitializerCandidate.baselineProgram)
        (base + binaryZeroPadLeft.len) exits,
        (FramedCallCandidate.prepared H enc none L' []).2) =
      toConfig (base + binaryZeroPadLeft.len,
        (L', none, [some true] ++ List.replicate (2 ^ m) none ++ FramedCallCandidate.markedInput enc)) := by
    rw [entry_of_pos (show 0 < (framedCallBlock ExternalInitializerCandidate.baselineProgram).len by
      dsimp [framedCallBlock]; omega)]
    have h2H : 2 * H = 2 ^ m := by
      dsimp only [H]
      rw [← Nat.pow_succ']
      congr 1; omega
    have hpad := BinaryTapeCongruence.padding (base + binaryZeroPadLeft.len) L'
      ([some true] ++ List.replicate (2 ^ m) none ++ FramedCallCandidate.markedInput enc)
      none 0 (2 * (H + 1))
    simp only [List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append] at hpad ⊢
    simpa only [FramedCallCandidate.prepared, h2H, List.append_nil, List.nil_append,
      List.append_assoc, List.cons_append] using hpad
  obtain ⟨d', s2, hd_congr⟩ := BinaryTapeCongruence.executes p s2_pad hcongr
  have hd_q : d'.1 = exits (if decide (haltOutput ExternalInitializerCandidate.baselineProgram c_run = some true)
      then 1 else 0) :=
    (BinaryTapeCongruence.label_eq hd_congr).symm
  have hans : decide (haltOutput ExternalInitializerCandidate.baselineProgram c_run = some true) =
      decide (BinaryMachine.evalCode e u (2 ^ s) = some true) := by
    rw [ho_run]
    cases BinaryMachine.evalCode e u (2 ^ s) <;> simp
  rw [hans] at hd_q
  have hd'_eq : d' = (exits (if BinaryMachine.evalCode e u (2 ^ s) = some true then 1 else 0), d'.2) := by
    ext <;> simp [hd_q]
  rw [hd'_eq] at s2
  have hH2 : 2 * H = 2 ^ m := by
    dsimp only [H]; rw [← Nat.pow_succ']; congr 1; omega
  have h2m : (12 * m + 40) * 2 ^ m = (12 * m + 16) * 2 ^ m + 20 * H + 14 * 2 ^ m := by
    rw [← hH2]; ring
  have h1p : 1 ≤ 2 ^ m := @Nat.one_le_two_pow m
  have htot_bd : k₁ + k₂ ≤ (12 * m + 40) * 2 ^ m + 20 * enc.length + 150 := by
    calc k₁ + k₂
      _ ≤ ((12 * m + 16) * 2 ^ m + 100) + (20 * (H + enc.length + 2) + 2) := Nat.add_le_add hk₁ hk₂
      _ ≤ (12 * m + 40) * 2 ^ m + 20 * enc.length + 150 := by rw [h2m]; omega
  refine ⟨k₁ + k₂, htot_bd, d'.2, execComp s1 s2⟩

/-! ### Step 3C: Diagonal Input Classifier & Parameter Builder Blocks -/

/-- Register index bounds helper for fixed-length register files. -/
theorem dl_rlt {k : Nat} {regs : List Word} (hlen : regs.length = k) (r : Fin k) :
    r.val < regs.length := hlen.symm ▸ r.isLt

private theorem dl_regsTotalLen_set :
    ∀ (regs : List Word) (i : Nat) (hi : i < regs.length) (v : Word),
      regsTotalLen (regs.set i v) + (regs[i]'hi).length = regsTotalLen regs + v.length
  | _ :: _, 0, _, _ => by
      simp only [List.set_cons_zero, regsTotalLen, List.getElem_cons_zero]; omega
  | _ :: rs, i + 1, hi, v => by
      simp only [List.set_cons_succ, regsTotalLen, List.getElem_cons_succ]
      have ih := dl_regsTotalLen_set rs i (Nat.lt_of_succ_lt_succ hi) v
      omega

private theorem dl_regsTotalLen_set_le (regs : List Word) {i : Nat} (hi : i < regs.length) (v : Word) :
    regsTotalLen (regs.set i v) ≤ regsTotalLen regs + v.length := by
  have h := dl_regsTotalLen_set regs i hi v; omega

private theorem dl_regsTotalLen_set_tail (regs : List Word) {i : Nat} (hi : i < regs.length) :
    regsTotalLen (regs.set i (regs[i]'hi).tail) ≤ regsTotalLen regs := by
  have h := dl_regsTotalLen_set regs i hi (regs[i]'hi).tail
  have hlen : (regs[i]'hi).tail.length ≤ (regs[i]'hi).length := by simp
  omega

private theorem dl_regsTotalLen_append (xs ys : List Word) :
    regsTotalLen (xs ++ ys) = regsTotalLen xs + regsTotalLen ys := by
  induction xs with
  | nil => simp only [List.nil_append, regsTotalLen, Nat.zero_add]
  | cons w ws ih => simp only [List.cons_append, regsTotalLen, ih]; omega

private theorem dl_regsTotalLen_rep_empty (m : Nat) :
    regsTotalLen (List.replicate m ([] : Word)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, regsTotalLen, List.length_nil, ih]

/-- Left sequential extraction for `Installed (compileLStackBlock (.seq A B))`. -/
theorem dlSeq_left {k m : Nat} {A : LStackBlock k 1} {B : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (h : Installed (compileLStackBlock (.seq A B)) p base exits) :
    Installed (compileLStackBlock A) p base (exits1 (base + (compileLStackBlock A).len)) := by
  have hl := h.seq_left (Or.inr (compileLStackBlock_pos B))
  rwa [entry_of_pos (compileLStackBlock_pos B)] at hl

/-- Right sequential extraction for `Installed (compileLStackBlock (.seq A B))`. -/
theorem dlSeq_right {k m : Nat} {A : LStackBlock k 1} {B : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (h : Installed (compileLStackBlock (.seq A B)) p base exits) :
    Installed (compileLStackBlock B) p (base + (compileLStackBlock A).len) exits :=
  h.seq_right

private def dlDrainWhile {k : Nat} (r : Fin k) (onFalse onTrue : LStackBlock k 1) :
    LStackBlock k 1 :=
  .loop (.seq3 (.pop r) (.jump 0) (.seq onFalse (.jump 1)) (.seq onTrue (.jump 1)))

private theorem dlDrainWhile_exec {k : Nat} (r : Fin k) (onFalse onTrue : LStackBlock k 1)
    (P : Word → List Word → List Symbol → Prop) (T bodyCost : Nat)
    (hinv_wf : ∀ w regs R, P w regs R → regs.length = k ∧ regs[r.val]? = some w ∧ regsTotalLen regs ≤ T)
    (hstepB : ∀ (b : Bool) ws regs M R p' base' exits', regs.length = k → 2 ≤ M → P (b :: ws) regs R →
      Installed (compileLStackBlock (if b then onTrue else onFalse)) p' base' exits' →
      ∃ t ≤ bodyCost, ∃ regs' M' R', Executes (step p') (base', stLeftTape (regs.set r.val ws) M R) t
        (exits' 0, stLeftTape regs' M' R') ∧ 2 ≤ M' ∧ P ws regs' R') :
    ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat} (w : Word) (regs : List Word)
      (M : Nat) (R : List Symbol), Installed (compileLStackBlock (dlDrainWhile r onFalse onTrue)) p base exits →
      2 ≤ M → P w regs R → ∃ t ≤ w.length * (4 * T + 16 * k + bodyCost + 26) + (4 * T + 16 * k + 26),
        ∃ regs' M' R', Executes (step p) (base, stLeftTape regs M R) t (exits 0, stLeftTape regs' M' R') ∧
          2 ≤ M' ∧ P [] regs' R' := by
  intro p base exits w regs M R hinst hM hP
  let inv : Nat → TapeData → Prop := fun n td =>
    ∃ w' regs' M' R', w'.length = n ∧ td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ P w' regs' R'
  let post : TapeData → Prop := fun td =>
    ∃ regs' M' R', td = stLeftTape regs' M' R' ∧ 2 ≤ M' ∧ P [] regs' R'
  let stepBd := 4 * T + 16 * k + bodyCost + 26
  let bound : Nat → Nat := fun n => n * stepBd + (4 * T + 16 * k + 26)
  have hloop := lstack_loop_exec
    (.seq3 (.pop r) (.jump 0) (.seq onFalse (.jump 1)) (.seq onTrue (.jump 1)))
    hinst inv post bound
    (fun n td hB ⟨w', regs', M', R', hwlen, htd, hM', hP'⟩ => by
      subst htd
      rcases hinv_wf w' regs' R' hP' with ⟨hlen, hreg, hT⟩
      cases w' with
      | nil => simp at hwlen
      | cons b ws =>
          have hlen_ws : ws.length = n := by simpa using hwlen
          obtain ⟨hPop, _, hF, hT2⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
          obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pop_exec r hPop regs' hlen M' hM' R'
          have hget : regs'[r.val]'(dl_rlt hlen r) = b :: ws := by
            have := List.getElem?_eq_getElem (dl_rlt hlen r); rw [hreg] at this; exact Option.some.inj this.symm
          have ht₁' : t₁ ≤ 4 * T + 16 * k + 25 := by omega
          rw [hget] at s₁
          have hbr : ∃ t₂ ≤ bodyCost + 1, ∃ regs₂ M₂ R₂,
              Executes (step p) (base + (compileLStackBlock (.pop r)).len +
                (compileLStackBlock (.jump 0 : LStackBlock k 2)).len +
                (if b then (compileLStackBlock (.seq onFalse (.jump (1 : Fin 2)))).len else 0),
                stLeftTape (regs'.set r.val ws) M₁ R') t₂
                (base, stLeftTape regs₂ M₂ R₂) ∧ 2 ≤ M₂ ∧ P ws regs₂ R₂ := by
            cases b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                obtain ⟨t₂, ht₂, regs₂, M₂, R₂, s₂, hM₂, hP₂⟩ :=
                  hstepB false ws regs' M₁ R' p _ _ hlen hM₁ hP' (dlSeq_left hF)
                have hj := lstack_jump_exec (k := k) (m := 2) (1 : Fin 2) (dlSeq_right hF)
                  (stLeftTape regs₂ M₂ R₂)
                simp only [exits2_one] at hj
                exact ⟨t₂ + 1, by omega, regs₂, M₂, R₂, execComp s₂ hj, hM₂, hP₂⟩
            | true =>
                simp only [↓reduceIte]
                obtain ⟨t₂, ht₂, regs₂, M₂, R₂, s₂, hM₂, hP₂⟩ :=
                  hstepB true ws regs' M₁ R' p _ _ hlen hM₁ hP' (dlSeq_left hT2)
                have hj := lstack_jump_exec (k := k) (m := 2) (1 : Fin 2) (dlSeq_right hT2)
                  (stLeftTape regs₂ M₂ R₂)
                simp only [exits2_one] at hj
                exact ⟨t₂ + 1, by omega, regs₂, M₂, R₂, execComp s₂ hj, hM₂, hP₂⟩
          rcases hbr with ⟨t₂, ht₂, regs₂, M₂, R₂, s₂, hM₂, hP₂⟩
          have s₁' : Executes (step p) (base, stLeftTape regs' M' R') t₁
              (base + (compileLStackBlock (.pop r)).len +
                (compileLStackBlock (.jump 0 : LStackBlock k 2)).len +
                (if b then (compileLStackBlock (.seq onFalse (.jump (1 : Fin 2)))).len else 0),
                stLeftTape (regs'.set r.val ws) M₁ R') := by
            cases b <;> simpa [exits3_one, exits3_two] using s₁
          have hbd : bound (n + 1) - bound n = stepBd := by
            dsimp only [bound]; rw [Nat.succ_mul]; omega
          have hstep_tot : t₁ + t₂ ≤ stepBd := by dsimp only [stepBd]; omega
          refine ⟨t₁ + t₂, by rw [hbd]; exact hstep_tot, stLeftTape regs₂ M₂ R₂, execComp s₁' s₂,
            ⟨ws, regs₂, M₂, R₂, hlen_ws, rfl, hM₂, hP₂⟩, ?_⟩
          exact Nat.add_le_add_right (Nat.mul_le_mul_right stepBd (Nat.le_succ n)) _)
    (fun td hB ⟨w', regs', M', R', hwlen, htd, hM', hP'⟩ => by
      subst htd
      have hw_nil : w' = [] := List.eq_nil_of_length_eq_zero hwlen
      subst hw_nil
      rcases hinv_wf [] regs' R' hP' with ⟨hlen, hreg, hT⟩
      obtain ⟨hPop, hJ0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hB
      obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pop_exec r hPop regs' hlen M' hM' R'
      have hget : regs'[r.val]'(dl_rlt hlen r) = [] := by
        have := List.getElem?_eq_getElem (dl_rlt hlen r); rw [hreg] at this; exact Option.some.inj this.symm
      have hnoop : regs'.set r.val [] = regs' := by
        have hself := List.set_getElem_self (dl_rlt hlen r)
        rwa [hget] at hself
      simp only [exits3_zero, hget, List.tail_nil] at s₁
      rw [hnoop] at s₁
      have hj := lstack_jump_exec (k := k) (m := 2) (0 : Fin 2) hJ0 (stLeftTape regs' M₁ R')
      simp only [exits2_zero] at hj
      exact ⟨t₁ + 1, by dsimp only [bound]; omega, stLeftTape regs' M₁ R', execComp s₁ hj,
        ⟨regs', M₁, R', rfl, hM₁, hP'⟩⟩)
    w.length (stLeftTape regs M R) ⟨w, regs, M, R, rfl, rfl, hM, hP⟩
  rcases hloop with ⟨tot, htot, td, hExec, regs', M', R', rfl, hM', hP'⟩
  exact ⟨tot, htot, regs', M', R', hExec, hM', hP'⟩

private def dlPushPair {k : Nat} (b : Bool) : LStackBlock k 1 :=
  .seq (.pushRight false) (.pushRight b)

private theorem dlPushPair_exec {k : Nat} (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlPushPair b : LStackBlock k 1)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 14 * regsTotalLen regs + 32 * k + 30, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some b, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := k) false (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lstack_pushRight_exec (k := k) b (dlSeq_right hinst) regs hlen M₁ hM₁ (some false :: R)
  exact ⟨t₁ + t₂, by omega, M₂, hM₂, execComp s₁ s₂⟩

private def dlPushDelimPair {k : Nat} (b : Bool) : LStackBlock k 1 :=
  .seq (dlPushPair b) (dlPushPair true)

private theorem dlPushDelimPair_exec {k : Nat} (b : Bool) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlPushDelimPair b : LStackBlock k 1)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 28 * regsTotalLen regs + 64 * k + 60, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some true, some false, some b, some false] ++ R)) := by
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := dlPushPair_exec b (dlSeq_left hinst) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    dlPushPair_exec true (dlSeq_right hinst) regs hlen M₁ hM₁ ([some b, some false] ++ R)
  exact ⟨t₁ + t₂, by omega, M₂, hM₂, execComp s₁ s₂⟩

private def dlPushTrueDelimPair {k : Nat} (b : Bool) : LStackBlock k 1 :=
  .seq (.seq (.pushRight b) (.pushRight true)) (.seq (.pushRight true) (.pushRight true))

private theorem dlPushTrueDelimPair_exec {k : Nat} (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlPushTrueDelimPair b : LStackBlock k 1)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 28 * regsTotalLen regs + 64 * k + 60, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape regs M' ([some true, some true, some true, some b] ++ R)) := by
  have h1 := dlSeq_left hinst; have h2 := dlSeq_right hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := lstack_pushRight_exec (k := k) b (dlSeq_left h1) regs hlen M hM R
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ :=
    lstack_pushRight_exec (k := k) true (dlSeq_right h1) regs hlen M₁ hM₁ (some b :: R)
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ :=
    lstack_pushRight_exec (k := k) true (dlSeq_left h2) regs hlen M₂ hM₂ (some true :: some b :: R)
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ :=
    lstack_pushRight_exec (k := k) true (dlSeq_right h2) regs hlen M₃ hM₃
      (some true :: some true :: some b :: R)
  exact ⟨t₁ + t₂ + (t₃ + t₄), by omega, M₄, hM₄, execComp (execComp s₁ s₂) (execComp s₃ s₄)⟩

private theorem dl_drain_pushRight_exec {k : Nat} (r : Fin k) (onFalse onTrue : LStackBlock k 1)
    (symFn : Bool → List Symbol) (c₁ c₂ : Nat)
    (hFalse : ∀ (p' : Program) (base' : Nat) (exits' : Fin 1 → Nat)
      (regs : List Word) (M : Nat) (R : List Symbol), regs.length = k → 2 ≤ M →
      Installed (compileLStackBlock onFalse) p' base' exits' →
      ∃ t ≤ c₁ * regsTotalLen regs + c₂, ∃ M' ≥ 2,
        Executes (step p') (base', stLeftTape regs M R) t (exits' 0, stLeftTape regs M' (symFn false ++ R)))
    (hTrue : ∀ (p' : Program) (base' : Nat) (exits' : Fin 1 → Nat)
      (regs : List Word) (M : Nat) (R : List Symbol), regs.length = k → 2 ≤ M →
      Installed (compileLStackBlock onTrue) p' base' exits' →
      ∃ t ≤ c₁ * regsTotalLen regs + c₂, ∃ M' ≥ 2,
        Executes (step p') (base', stLeftTape regs M R) t (exits' 0, stLeftTape regs M' (symFn true ++ R))) :
    ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat} (regs : List Word) (hlen : regs.length = k)
      (M : Nat), 2 ≤ M → ∀ (R : List Symbol),
      Installed (compileLStackBlock (dlDrainWhile r onFalse onTrue)) p base exits →
      let w := regs[r.val]'(dl_rlt hlen r)
      ∃ t ≤ w.length * ((4 + c₁) * regsTotalLen regs + 16 * k + c₂ + 26) +
          (4 * regsTotalLen regs + 16 * k + 26), ∃ M' ≥ 2,
        Executes (step p) (base, stLeftTape regs M R) t
          (exits 0, stLeftTape (regs.set r.val []) M' ((w.reverse.flatMap symFn) ++ R)) := by
  intro p base exits regs hlen M hM R hinst w
  let T := regsTotalLen regs
  let bodyCost := c₁ * T + c₂
  let P : Word → List Word → List Symbol → Prop := fun ws' regs' R' =>
    ∃ pref : Word, pref.reverse ++ ws' = w ∧ regs' = regs.set r.val ws' ∧
      R' = (pref.flatMap symFn) ++ R
  have hwf : ∀ ws' regs' R', P ws' regs' R' →
      regs'.length = k ∧ regs'[r.val]? = some ws' ∧ regsTotalLen regs' ≤ T := by
    rintro ws' regs' R' ⟨pref, hpre, rfl, _⟩
    refine ⟨by simp [hlen], by simp [dl_rlt hlen r], ?_⟩
    have hsub := dl_regsTotalLen_set regs r.val (dl_rlt hlen r) ws'
    have hpref : pref.reverse.length + ws'.length = w.length := by rw [← List.length_append, hpre]
    have hwlen : ws'.length ≤ (regs[r.val]'(dl_rlt hlen r)).length := by
      have hweq : w = regs[r.val]'(dl_rlt hlen r) := rfl
      rw [← hweq]; omega
    dsimp only [T]; omega
  have hstep : ∀ (b : Bool) ws' regs' M' R' p' base' exits', regs'.length = k → 2 ≤ M' →
      P (b :: ws') regs' R' →
      Installed (compileLStackBlock (if b then onTrue else onFalse)) p' base' exits' →
      ∃ t ≤ bodyCost, ∃ regs₂ M₂ R₂,
        Executes (step p') (base', stLeftTape (regs'.set r.val ws') M' R') t
          (exits' 0, stLeftTape regs₂ M₂ R₂) ∧ 2 ≤ M₂ ∧ P ws' regs₂ R₂ := by
    rintro b ws' regs' M' R' p' base' exits' hlen' hM' ⟨pref, hpre, rfl, rfl⟩ hSub
    have hnext_pre : (b :: pref).reverse ++ ws' = w := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hpre
    have hT'' : regsTotalLen ((regs.set r.val (b :: ws')).set r.val ws') ≤ T :=
      (hwf ws' ((regs.set r.val (b :: ws')).set r.val ws') ((b :: pref).flatMap symFn ++ R)
        ⟨b :: pref, hnext_pre, by rw [List.set_set], rfl⟩).2.2
    cases b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hSub
        obtain ⟨t, ht, M₂, hM₂, s⟩ := hFalse p' base' exits'
          ((regs.set r.val (false :: ws')).set r.val ws') M' (pref.flatMap symFn ++ R)
          (by simp [hlen]) hM' hSub
        have ht' : t ≤ bodyCost := le_trans ht (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hT'') c₂)
        refine ⟨t, ht', (regs.set r.val (false :: ws')).set r.val ws', M₂,
          (false :: pref).flatMap symFn ++ R, ?_, hM₂, false :: pref, hnext_pre, by rw [List.set_set], rfl⟩
        simpa only [List.flatMap_cons, List.append_assoc] using s
    | true =>
        simp only [↓reduceIte] at hSub
        obtain ⟨t, ht, M₂, hM₂, s⟩ := hTrue p' base' exits'
          ((regs.set r.val (true :: ws')).set r.val ws') M' (pref.flatMap symFn ++ R)
          (by simp [hlen]) hM' hSub
        have ht' : t ≤ bodyCost := le_trans ht (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hT'') c₂)
        refine ⟨t, ht', (regs.set r.val (true :: ws')).set r.val ws', M₂,
          (true :: pref).flatMap symFn ++ R, ?_, hM₂, true :: pref, hnext_pre, by rw [List.set_set], rfl⟩
        simpa only [List.flatMap_cons, List.append_assoc] using s
  have hinit : P w regs R := ⟨[], rfl, (List.set_getElem_self (dl_rlt hlen r)).symm, rfl⟩
  obtain ⟨t, ht, regs', M', R', s, hM', pref, hpre, rfl, rfl⟩ :=
    dlDrainWhile_exec r onFalse onTrue P T bodyCost hwf hstep w regs M R hinst hM hinit
  have hpre' : pref = w.reverse := by
    have hrev : pref.reverse = w := by simpa only [List.append_nil] using hpre
    rw [← List.reverse_reverse pref, hrev]
  rw [hpre'] at s
  have heq_bd : (4 + c₁) * regsTotalLen regs + 16 * k + c₂ + 26 = 4 * T + 16 * k + bodyCost + 26 := by
    dsimp only [T, bodyCost]; ring
  exact ⟨t, by rw [heq_bd]; exact ht, M', hM', s⟩

private theorem dl_flatMap_rev_const {α β : Type} (l : List α) (seg : List β) (g : Bool → List β)
    (b : Bool) (hg : g b = seg) :
    (l.reverse.flatMap fun _ => seg) = (List.replicate l.length b).flatMap g := by
  have hlen : l.reverse.length = l.length := List.length_reverse
  generalize l.reverse = r at hlen
  induction r generalizing l with
  | nil =>
      have : l.length = 0 := hlen.symm
      rw [this]; rfl
  | cons _ xs ih =>
      have hlen' : l.length = xs.length + 1 := by simp at hlen; omega
      rw [hlen', List.replicate_succ, List.flatMap_cons, List.flatMap_cons, hg, ih xs rfl]

/-- Reverse-pops register `r` and writes each bit onto `R` as a `[b, false]` framed pair. -/
def dlRevPushMarkedFalsePairs {k : Nat} (r : Fin k) : LStackBlock k 1 :=
  dlDrainWhile r (dlPushPair false) (dlPushPair true)

/-- Execution bound for `dlRevPushMarkedFalsePairs r`. -/
theorem dlRevPushMarkedFalsePairs_exec {k : Nat} (r : Fin k) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (dlRevPushMarkedFalsePairs r)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(dl_rlt hlen r)
    ∃ t ≤ w.length * (18 * regsTotalLen regs + 48 * k + 56) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M' ((w.reverse.flatMap fun b => [some b, some false]) ++ R)) := by
  intro w
  obtain ⟨t, ht, M', hM', s⟩ := dl_drain_pushRight_exec r (dlPushPair false) (dlPushPair true)
    (fun b => [some b, some false]) 14 (32 * k + 30)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushPair_exec false hSub rg hl M₁ hM₁ R₁)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushPair_exec true hSub rg hl M₁ hM₁ R₁)
    regs hlen M hM R hinst
  have heq : 18 * regsTotalLen regs + 48 * k + 56 = (4 + 14) * regsTotalLen regs + 16 * k + (32 * k + 30) + 26 := by
    ring
  exact ⟨t, by rw [heq]; exact ht, M', hM', s⟩

/-- Emits unary false-marked `[b, false]` pairs onto `R` while draining `r`. -/
def dlPushConstFalsePairs {k : Nat} (r : Fin k) (b : Bool) : LStackBlock k 1 :=
  dlDrainWhile r (dlPushPair b) (dlPushPair b)

/-- Execution bound for `dlPushConstFalsePairs r b`. -/
theorem dlPushConstFalsePairs_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (dlPushConstFalsePairs r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(dl_rlt hlen r)
    ∃ t ≤ w.length * (18 * regsTotalLen regs + 48 * k + 56) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M'
          (((List.replicate w.length b).flatMap fun c => [some c, some false]) ++ R)) := by
  intro w
  obtain ⟨t, ht, M', hM', s⟩ := dl_drain_pushRight_exec r (dlPushPair b) (dlPushPair b)
    (fun _ => [some b, some false]) 14 (32 * k + 30)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushPair_exec b hSub rg hl M₁ hM₁ R₁)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushPair_exec b hSub rg hl M₁ hM₁ R₁)
    regs hlen M hM R hinst
  rw [dl_flatMap_rev_const w [some b, some false] (fun c => [some c, some false]) b rfl] at s
  have heq : 18 * regsTotalLen regs + 48 * k + 56 = (4 + 14) * regsTotalLen regs + 16 * k + (32 * k + 30) + 26 := by
    ring
  exact ⟨t, by rw [heq]; exact ht, M', hM', s⟩

/-- Emits `[true, false, b, false]` framed pairs onto `R` while draining `r`. -/
def dlPushConstDelimFalsePairs {k : Nat} (r : Fin k) (b : Bool) : LStackBlock k 1 :=
  dlDrainWhile r (dlPushDelimPair b) (dlPushDelimPair b)

/-- Execution bound for `dlPushConstDelimFalsePairs r b`. -/
theorem dlPushConstDelimFalsePairs_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlPushConstDelimFalsePairs r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(dl_rlt hlen r)
    ∃ t ≤ w.length * (32 * regsTotalLen regs + 80 * k + 86) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M'
          (((List.replicate w.length b).flatMap fun d => [some true, some false, some d, some false]) ++ R)) := by
  intro w
  obtain ⟨t, ht, M', hM', s⟩ := dl_drain_pushRight_exec r (dlPushDelimPair b) (dlPushDelimPair b)
    (fun _ => [some true, some false, some b, some false]) 28 (64 * k + 60)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushDelimPair_exec b hSub rg hl M₁ hM₁ R₁)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushDelimPair_exec b hSub rg hl M₁ hM₁ R₁)
    regs hlen M hM R hinst
  rw [dl_flatMap_rev_const w [some true, some false, some b, some false]
    (fun d => [some true, some false, some d, some false]) b rfl] at s
  have heq : 32 * regsTotalLen regs + 80 * k + 86 = (4 + 28) * regsTotalLen regs + 16 * k + (64 * k + 60) + 26 := by
    ring
  exact ⟨t, by rw [heq]; exact ht, M', hM', s⟩

/-- Emits `|r|` copies of `some b` onto `R` while draining `r`. -/
def dlPushConstRight {k : Nat} (r : Fin k) (b : Bool) : LStackBlock k 1 :=
  dlDrainWhile r (.pushRight b) (.pushRight b)

/-- Execution bound for `dlPushConstRight r b`. -/
theorem dlPushConstRight_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (dlPushConstRight r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(dl_rlt hlen r)
    ∃ t ≤ w.length * (11 * regsTotalLen regs + 32 * k + 41) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M' (List.replicate w.length (some b) ++ R)) := by
  intro w
  obtain ⟨t, ht, M', hM', s⟩ := dl_drain_pushRight_exec r (.pushRight b) (.pushRight b)
    (fun _ => [some b]) 7 (16 * k + 15)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => lstack_pushRight_exec (k := k) b hSub rg hl M₁ hM₁ R₁)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => lstack_pushRight_exec (k := k) b hSub rg hl M₁ hM₁ R₁)
    regs hlen M hM R hinst
  have hrep : (w.reverse.flatMap fun _ => [some b]) = List.replicate w.length (some b) := by
    rw [dl_flatMap_rev_const w [some b] (fun _ => [some b]) b rfl]
    clear s ht M' hM' hinst; induction w.length with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append, ih]
  rw [hrep] at s
  have heq : 11 * regsTotalLen regs + 32 * k + 41 = (4 + 7) * regsTotalLen regs + 16 * k + (16 * k + 15) + 26 := by
    ring
  exact ⟨t, by rw [heq]; exact ht, M', hM', s⟩

/-- Emits `[true, true, true, b]` framed pairs onto `R` while draining `r`. -/
def dlPushConstDelimTruePairs {k : Nat} (r : Fin k) (b : Bool) : LStackBlock k 1 :=
  dlDrainWhile r (dlPushTrueDelimPair b) (dlPushTrueDelimPair b)

/-- Execution bound for `dlPushConstDelimTruePairs r b`. -/
theorem dlPushConstDelimTruePairs_exec {k : Nat} (r : Fin k) (b : Bool) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlPushConstDelimTruePairs r b)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[r.val]'(dl_rlt hlen r)
    ∃ t ≤ w.length * (32 * regsTotalLen regs + 80 * k + 86) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val []) M'
          (((List.replicate w.length b).flatMap fun d => [some true, some true, some true, some d]) ++ R)) := by
  intro w
  obtain ⟨t, ht, M', hM', s⟩ := dl_drain_pushRight_exec r (dlPushTrueDelimPair b) (dlPushTrueDelimPair b)
    (fun _ => [some true, some true, some true, some b]) 28 (64 * k + 60)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushTrueDelimPair_exec b hSub rg hl M₁ hM₁ R₁)
    (fun _ _ _ rg M₁ R₁ hl hM₁ hSub => dlPushTrueDelimPair_exec b hSub rg hl M₁ hM₁ R₁)
    regs hlen M hM R hinst
  rw [dl_flatMap_rev_const w [some true, some true, some true, some b]
    (fun d => [some true, some true, some true, some d]) b rfl] at s
  have heq : 32 * regsTotalLen regs + 80 * k + 86 = (4 + 28) * regsTotalLen regs + 16 * k + (64 * k + 60) + 26 := by
    ring
  exact ⟨t, by rw [heq]; exact ht, M', hM', s⟩

/-- Drains `rSrc` while pushing `false` bits onto `rDst` (`rSrc ≠ rDst`). -/
def dlTrueToFalseMove {k : Nat} (rSrc rDst : Fin k) : LStackBlock k 1 :=
  dlDrainWhile rSrc (.push rDst false) (.push rDst false)

/-- Execution bound for `dlTrueToFalseMove rSrc rDst`. -/
theorem dlTrueToFalseMove_exec {k : Nat} {rSrc rDst : Fin k} (hne : rSrc ≠ rDst)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (dlTrueToFalseMove rSrc rDst)) p base exits)
    (regs : List Word) (hlen : regs.length = k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let w := regs[rSrc.val]'(dl_rlt hlen rSrc)
    ∃ t ≤ w.length * (9 * regsTotalLen regs + 26 * k + 41) + (4 * regsTotalLen regs + 16 * k + 26),
      ∃ M' ≥ 2, Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape ((regs.set rSrc.val []).set rDst.val
          (List.replicate w.length false ++ regs[rDst.val]'(dl_rlt hlen rDst))) M' R) := by
  intro w
  let T := regsTotalLen regs
  let P : Word → List Word → List Symbol → Prop := fun ws' regs' R' =>
    ∃ pref : Word, pref.length + ws'.length = w.length ∧
      regs' = (regs.set rSrc.val ws').set rDst.val
        (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst)) ∧ R' = R
  have hwf : ∀ ws' regs' R', P ws' regs' R' →
      regs'.length = k ∧ regs'[rSrc.val]? = some ws' ∧ regsTotalLen regs' ≤ T := by
    rintro ws' regs' R' ⟨pref, hlen_eq, rfl, rfl⟩
    refine ⟨by simp [hlen], ?_, ?_⟩
    · have hne_v : rDst.val ≠ rSrc.val := fun heq => hne (Fin.ext heq.symm)
      simp [List.getElem_set_of_ne hne_v, dl_rlt hlen rSrc]
    · have hs1 := dl_regsTotalLen_set regs rSrc.val (dl_rlt hlen rSrc) ws'
      let r1 := regs.set rSrc.val ws'
      have hi2 : rDst.val < r1.length := by simp [r1, dl_rlt hlen rDst]
      have hs2 := dl_regsTotalLen_set r1 rDst.val hi2
        (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst))
      have hne_rs : rDst.val ≠ rSrc.val := fun heq => hne (Fin.ext heq.symm)
      have hget : r1[rDst.val]'hi2 = regs[rDst.val]'(dl_rlt hlen rDst) := by
        dsimp only [r1]; rw [List.getElem_set_of_ne hne_rs.symm]
      rw [hget, List.length_append, List.length_replicate] at hs2
      have hlen_w : w.length = (regs[rSrc.val]'(dl_rlt hlen rSrc)).length := rfl
      dsimp only [r1, T] at hs1 hs2 ⊢; omega
  have hcomm : ∀ (l : List Word) (u v : Word),
      (l.set rSrc.val u).set rDst.val v = (l.set rDst.val v).set rSrc.val u := by
    have hne_v : rSrc.val ≠ rDst.val := fun heq => hne (Fin.ext heq)
    intro l u v
    suffices ∀ (i j : Nat) (xs : List Word), i ≠ j →
        (xs.set i u).set j v = (xs.set j v).set i u from this rSrc.val rDst.val l hne_v
    intro i j xs hij
    induction xs generalizing i j with
    | nil => rfl
    | cons _ _ ih =>
        cases i <;> cases j
        · exact absurd rfl hij
        · rfl
        · rfl
        · simp only [List.set_cons_succ]; exact congrArg (_ :: ·) (ih _ _ (by omega))
  have hstep : ∀ (b : Bool) ws' regs' M' R' p' base' exits', regs'.length = k → 2 ≤ M' →
      P (b :: ws') regs' R' →
      Installed (compileLStackBlock (if b then .push rDst false else .push rDst false)) p' base' exits' →
      ∃ t ≤ 5 * T + 10 * k + 15, ∃ regs₂ M₂ R₂,
        Executes (step p') (base', stLeftTape (regs'.set rSrc.val ws') M' R') t
          (exits' 0, stLeftTape regs₂ M₂ R₂) ∧ 2 ≤ M₂ ∧ P ws' regs₂ R₂ := by
    rintro b ws' regs' M' R' p' base' exits' hlen' hM' ⟨pref, hlen_eq, rfl, hReq⟩ hSub
    have hSub' : Installed (compileLStackBlock (.push rDst false)) p' base' exits' := by
      cases b <;> exact hSub
    have hlen_sub : ((regs.set rSrc.val (b :: ws')).set rDst.val
        (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst))).set rSrc.val ws' =
        (regs.set rSrc.val ws').set rDst.val
          (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst)) := by
      rw [hcomm, List.set_set, hcomm]
    let rCur := ((regs.set rSrc.val (b :: ws')).set rDst.val
      (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst))).set rSrc.val ws'
    obtain ⟨t, ht, M₂, hM₂, s⟩ := lstack_push_exec rDst false hSub' rCur (by simp [rCur, hlen]) M' hM' R'
    have hT'' : regsTotalLen rCur ≤ T := by
      have hr : rCur = (regs.set rSrc.val ws').set rDst.val
          (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst)) := hlen_sub
      rw [hr]
      have hs1 := dl_regsTotalLen_set regs rSrc.val (dl_rlt hlen rSrc) ws'
      let r1 := regs.set rSrc.val ws'
      have hi2 : rDst.val < r1.length := by simp [r1, dl_rlt hlen rDst]
      have hs2 := dl_regsTotalLen_set r1 rDst.val hi2
        (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst))
      have hne_rs : rDst.val ≠ rSrc.val := fun heq => hne (Fin.ext heq.symm)
      have hget : r1[rDst.val]'hi2 = regs[rDst.val]'(dl_rlt hlen rDst) := by
        dsimp only [r1]; rw [List.getElem_set_of_ne hne_rs.symm]
      rw [hget, List.length_append, List.length_replicate] at hs2
      have hlen_w : w.length = (regs[rSrc.val]'(dl_rlt hlen rSrc)).length := rfl
      dsimp only [r1, T] at hs1 hs2 ⊢; simp only [List.length_cons] at hlen_eq; omega
    have h_tape : rCur.set rDst.val (false :: rCur[rDst.val]'(by simp [rCur, hlen])) =
        (regs.set rSrc.val ws').set rDst.val
          (List.replicate (true :: pref).length false ++ regs[rDst.val]'(dl_rlt hlen rDst)) := by
      have hrc : rCur = (regs.set rSrc.val ws').set rDst.val
          (List.replicate pref.length false ++ regs[rDst.val]'(dl_rlt hlen rDst)) := hlen_sub
      simp only [hrc, List.getElem_set_self, List.set_set, List.length_cons,
        List.replicate_succ, List.cons_append]
    rw [h_tape] at s
    have ht' : t ≤ 5 * T + 10 * k + 15 := by dsimp only [T] at hT'' ⊢; omega
    exact ⟨t, ht', _, M₂, R', s, hM₂, true :: pref, by simp at hlen_eq ⊢; omega, rfl, hReq⟩
  have hinit : P w regs R := by
    refine ⟨[], by simp, ?_, rfl⟩
    have h1 := List.set_getElem_self (dl_rlt hlen rSrc)
    have hw_eq : regs.set rSrc.val w = regs := h1
    simp only [List.length_nil, List.replicate_zero, List.nil_append]
    rw [hw_eq, List.set_getElem_self]
  obtain ⟨t, ht, regs', M', R', s, hM', pref, hpre, rfl, rfl⟩ :=
    dlDrainWhile_exec rSrc (.push rDst false) (.push rDst false) P T (5 * T + 10 * k + 15)
      hwf hstep w regs M R hinst hM hinit
  have hpre' : pref.length = w.length := by simp at hpre; exact hpre
  rw [hpre'] at s
  have ht' : t ≤ w.length * (9 * T + 26 * k + 41) + (4 * T + 16 * k + 26) := by
    have : 4 * T + 16 * k + (5 * T + 10 * k + 15) + 26 = 9 * T + 26 * k + 41 := by omega
    rwa [this] at ht
  exact ⟨t, ht', M', hM', s⟩

/-! ### 16-Register Map (`r0..r15`) & Modular Diagonal Classifier / Parameter Stage -/

/-- Register 0 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r0  : Fin 16 := ⟨0,  by decide⟩
/-- Register 1 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r1  : Fin 16 := ⟨1,  by decide⟩
/-- Register 2 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r2  : Fin 16 := ⟨2,  by decide⟩
/-- Register 3 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r3  : Fin 16 := ⟨3,  by decide⟩
/-- Register 4 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r4  : Fin 16 := ⟨4,  by decide⟩
/-- Register 5 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r5  : Fin 16 := ⟨5,  by decide⟩
/-- Register 6 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r6  : Fin 16 := ⟨6,  by decide⟩
/-- Register 7 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r7  : Fin 16 := ⟨7,  by decide⟩
/-- Register 8 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r8  : Fin 16 := ⟨8,  by decide⟩
/-- Register 9 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r9  : Fin 16 := ⟨9,  by decide⟩
/-- Register 10 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r10 : Fin 16 := ⟨10, by decide⟩
/-- Register 11 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r11 : Fin 16 := ⟨11, by decide⟩
/-- Register 12 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r12 : Fin 16 := ⟨12, by decide⟩
/-- Register 13 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r13 : Fin 16 := ⟨13, by decide⟩
/-- Register 14 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r14 : Fin 16 := ⟨14, by decide⟩
/-- Register 15 of the 16-register `LStackBlock` file (`Fin 16`). -/
abbrev r15 : Fin 16 := ⟨15, by decide⟩

/-- Explicit 16-register list constructor. -/
abbrev mkRegs16 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Word) : List Word :=
  [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]

/-- Exact total bit length across all 16 registers in `mkRegs16`. -/
theorem mkRegs16_totalLen (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Word) :
    regsTotalLen (mkRegs16 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) =
      v0.length + v1.length + v2.length + v3.length + v4.length + v5.length + v6.length + v7.length +
      v8.length + v9.length + v10.length + v11.length + v12.length + v13.length + v14.length + v15.length := by
  simp only [regsTotalLen]; omega

/-- Unpacks `(kWord k, ecWord c, ecWord e)` into pure unary `(k, c, e)` in `r0..r2`. -/
def diagUnpackECKBlock : LStackBlock 16 1 :=
  .seq (sbDivConst 2 r0 r15) (.seq (sbRevMove r15 r0)
  (.seq (sbDivConst 2 r1 r15) (.seq (sbRevMove r15 r1)
  (.seq (sbDivConst 2 r2 r15) (sbRevMove r15 r2)))))

/-- Quadratic execution bound for `diagUnpackECKBlock` on valid `(e, c, k)` with `1 ≤ k`. -/
theorem diagUnpackECKBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagUnpackECKBlock) p base exits)
    (e c k : Nat) (hk : 1 ≤ k) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 400 * (e + c + k + 10) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (kWord k :: ecWord c :: ecWord e :: List.replicate 13 []) M R) t
        (exits 0, stLeftTape
          (mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
            [] [] [] [] [] [] [] [] [] [] [] [] []) M' R) := by
  have hkLen : (kWord k).length = 2 * k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [kWord, ecWord_length]; omega
  let rg0 := mkRegs16 (kWord k) (ecWord c) (ecWord e) [] [] [] [] [] [] [] [] [] [] [] [] []
  let rg1 := mkRegs16 [] (ecWord c) (ecWord e) [] [] [] [] [] [] [] [] [] [] [] [] (List.replicate k true)
  let rg2 := mkRegs16 (List.replicate k true) (ecWord c) (ecWord e) [] [] [] [] [] [] [] [] [] [] [] [] []
  let rg3 := mkRegs16 (List.replicate k true) [] (ecWord e) [] [] [] [] [] [] [] [] [] [] [] []
    (List.replicate c true)
  let rg4 := mkRegs16 (List.replicate k true) (List.replicate c true) (ecWord e) [] [] [] [] [] [] [] [] [] []
    [] [] []
  let rg5 := mkRegs16 (List.replicate k true) (List.replicate c true) [] [] [] [] [] [] [] [] [] [] [] [] []
    (List.replicate e true)
  let rg6 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  change ∃ t ≤ 400 * (e + c + k + 10) ^ 2, ∃ M' ≥ 2, Executes (step p) (base, stLeftTape rg0 M R) t _
  let N := e + c + k + 10
  have hS0 : regsTotalLen rg0 ≤ 2 * N := by
    rw [mkRegs16_totalLen, hkLen, ecWord_length, ecWord_length]; dsimp only [N]; simp; omega
  let pc1 := base + (compileLStackBlock (sbDivConst 2 r0 r15)).len
  let pc2 := pc1 + (compileLStackBlock (sbRevMove r15 r0)).len
  let pc3 := pc2 + (compileLStackBlock (sbDivConst 2 r1 r15)).len
  let pc4 := pc3 + (compileLStackBlock (sbRevMove r15 r1)).len
  let pc5 := pc4 + (compileLStackBlock (sbDivConst 2 r2 r15)).len
  have h1 := dlSeq_left hinst; have hr1 := dlSeq_right hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbDivConst_exec 2 (by decide) (by decide : r0 ≠ r15) h1 rg0 rfl M hM R
  have s₁' : Executes (step p) (base, stLeftTape rg0 M R) t₁ (exits1 pc1 0, stLeftTape rg1 M₁ R) := by
    simpa [rg0, rg1, hkLen, pc1] using s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbRevMove_exec (by decide : r15 ≠ r0) (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have s₂' : Executes (step p) (pc1, stLeftTape rg1 M₁ R) t₂ (exits1 pc2 0, stLeftTape rg2 M₂ R) := by
    simpa [rg1, rg2, pc1, pc2] using s₂
  have h2 := dlSeq_right hr1
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbDivConst_exec 2 (by decide) (by decide : r1 ≠ r15) (dlSeq_left h2)
    rg2 rfl M₂ hM₂ R
  have s₃' : Executes (step p) (pc2, stLeftTape rg2 M₂ R) t₃ (exits1 pc3 0, stLeftTape rg3 M₃ R) := by
    simpa [rg2, rg3, ecWord_length, pc1, pc2, pc3] using s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbRevMove_exec (by decide : r15 ≠ r1)
    (dlSeq_left (dlSeq_right h2)) rg3 rfl M₃ hM₃ R
  have s₄' : Executes (step p) (pc3, stLeftTape rg3 M₃ R) t₄ (exits1 pc4 0, stLeftTape rg4 M₄ R) := by
    simpa [rg3, rg4, pc1, pc2, pc3, pc4] using s₄
  have h3 := dlSeq_right (dlSeq_right h2)
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbDivConst_exec 2 (by decide) (by decide : r2 ≠ r15) (dlSeq_left h3)
    rg4 rfl M₄ hM₄ R
  have s₅' : Executes (step p) (pc4, stLeftTape rg4 M₄ R) t₅ (exits1 pc5 0, stLeftTape rg5 M₅ R) := by
    simpa [rg4, rg5, ecWord_length, pc1, pc2, pc3, pc4, pc5] using s₅
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbRevMove_exec (by decide : r15 ≠ r2) (dlSeq_right h3) rg5 rfl M₅ hM₅ R
  have s₆' : Executes (step p) (pc5, stLeftTape rg5 M₅ R) t₆ (exits 0, stLeftTape rg6 M₆ R) := by
    simpa [rg5, rg6, pc1, pc2, pc3, pc4, pc5] using s₆
  have h10N : 10 ≤ N := by dsimp only [N]; omega
  have hb1 : t₁ ≤ (k + 1) * (154 * N) := by
    have ht₁' : t₁ ≤ (k + 1) * (4 * (5 * regsTotalLen rg0 + 16 * 16 + 27)) := by simpa [rg0, hkLen] using ht₁
    exact le_trans ht₁' (Nat.mul_le_mul_left _ (by dsimp only [rg0] at hS0 ⊢; omega))
  have hb2 : t₂ ≤ k * (64 * N) + 37 * N := by
    have hrt : regsTotalLen rg1 ≤ 2 * N := by rw [mkRegs16_totalLen]; simp [ecWord_length, N]; omega
    have ht₂' : t₂ ≤ k * (9 * regsTotalLen rg1 + 26 * 16 + 41) + (4 * regsTotalLen rg1 + 16 * 16 + 26) := by
      simpa [rg1] using ht₂
    exact le_trans ht₂' (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have hb3 : t₃ ≤ (c + 1) * (154 * N) := by
    have hrt : regsTotalLen rg2 ≤ 2 * N := by rw [mkRegs16_totalLen]; simp [ecWord_length, N]; omega
    have ht₃' : t₃ ≤ (c + 1) * (4 * (5 * regsTotalLen rg2 + 16 * 16 + 27)) := by simpa [rg2, ecWord_length] using ht₃
    exact le_trans ht₃' (Nat.mul_le_mul_left _ (by omega))
  have hb4 : t₄ ≤ c * (64 * N) + 37 * N := by
    have hrt : regsTotalLen rg3 ≤ 2 * N := by rw [mkRegs16_totalLen]; simp [ecWord_length, N]; omega
    have ht₄' : t₄ ≤ c * (9 * regsTotalLen rg3 + 26 * 16 + 41) + (4 * regsTotalLen rg3 + 16 * 16 + 26) := by
      simpa [rg3] using ht₄
    exact le_trans ht₄' (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have hb5 : t₅ ≤ (e + 1) * (154 * N) := by
    have hrt : regsTotalLen rg4 ≤ 2 * N := by rw [mkRegs16_totalLen]; simp [ecWord_length, N]; omega
    have ht₅' : t₅ ≤ (e + 1) * (4 * (5 * regsTotalLen rg4 + 16 * 16 + 27)) := by simpa [rg4, ecWord_length] using ht₅
    exact le_trans ht₅' (Nat.mul_le_mul_left _ (by omega))
  have hb6 : t₆ ≤ e * (64 * N) + 37 * N := by
    have hrt : regsTotalLen rg5 ≤ 2 * N := by rw [mkRegs16_totalLen]; simp [N]; omega
    have ht₆' : t₆ ≤ e * (9 * regsTotalLen rg5 + 26 * 16 + 41) + (4 * regsTotalLen rg5 + 16 * 16 + 26) := by
      simpa [rg5] using ht₆
    exact le_trans ht₆' (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have hdivSum : (k + 1) * (154 * N) + (c + 1) * (154 * N) + (e + 1) * (154 * N) ≤ 154 * (N * N) := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm _ (154 * N), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by dsimp only [N]; omega)
  have hmvSum : k * (64 * N) + c * (64 * N) + e * (64 * N) ≤ 64 * (N * N) := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm _ (64 * N), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by dsimp only [N]; omega)
  have h111 : 111 * N ≤ 12 * (N * N) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have htot : t₁ + t₂ + (t₃ + t₄ + (t₅ + t₆)) ≤ 400 * N ^ 2 := by
    rw [Nat.pow_two]; omega
  exact ⟨t₁ + t₂ + (t₃ + t₄ + (t₅ + t₆)), htot, M₆, hM₆,
    execComp (execComp s₁' s₂') (execComp (execComp s₃' s₄') (execComp s₅' s₆'))⟩

/-- Arithmetic bound for `sbPush512_exec` relative to parameter scale `N ≥ 600`. -/
theorem dl_hb_push512 {t lenR N : Nat} (hN : 600 ≤ N) (hR : lenR ≤ 10 * N)
    (ht : t ≤ 430000 * (lenR + 512) + 1160000 * 16 + 1850000) : t ≤ 10 ^ 4 * N ^ 3 := by
  have hN2 : 360000 ≤ N ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hN3 : 2 * 10 ^ 8 ≤ N ^ 3 := by rw [Nat.pow_succ N 2]; nlinarith
  nlinarith

/-- Arithmetic bound for `sbPushUnary_exec` with constant push count `m ≤ 100`. -/
theorem dl_hb_pushUnary {t m lenR N : Nat} (hN : 600 ≤ N) (hm : m ≤ 100) (hR : lenR ≤ 10 * N)
    (ht : t ≤ m * (5 * (lenR + m) + 10 * 16 + 15) + 1) : t ≤ 10 ^ 4 * N ^ 3 := by
  have hN12 : N ≤ N ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hN23 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ N 2]; nlinarith
  nlinarith

/-- Quadratic arithmetic bound for `sbCopy_exec`. -/
theorem dl_hb_copy {t lenW lenR N : Nat} (hN : 600 ≤ N) (hW : lenW ≤ 4 * N) (hR : lenR ≤ 15 * N)
    (ht : t ≤ lenW * (37 * (2 * lenR) + 98 * 16 + 153) + (8 * (2 * lenR) + 32 * 16 + 52)) :
    t ≤ 10 ^ 4 * N ^ 2 := by
  rw [Nat.pow_two]; nlinarith

/-- Quadratic arithmetic bound for `sbMulTo_exec`. -/
theorem dl_hb_mul {t m lenW lenR N : Nat} (hN : 600 ≤ N) (hm : m ≤ 16) (hW : lenW ≤ 4 * N)
    (hR : lenR ≤ 15 * N)
    (ht : t ≤ lenW * (4 * (lenR + m * lenW) + 16 * 16 +
        m * (5 * (lenR + m * lenW) + 10 * 16 + 15) + 27) + (4 * (lenR + m * lenW) + 16 * 16 + 26)) :
    t ≤ 2 * 10 ^ 5 * N ^ 2 := by
  have hm1 : m * lenW ≤ 16 * lenW := Nat.mul_le_mul_right lenW hm
  have hm2 : m * (5 * (lenR + m * lenW) + 10 * 16 + 15) ≤
      16 * (5 * (lenR + 16 * lenW) + 10 * 16 + 15) := Nat.mul_le_mul hm (by omega)
  rw [Nat.pow_two]; nlinarith [Nat.mul_le_mul_left lenW (by omega :
    4 * (lenR + m * lenW) + 16 * 16 + m * (5 * (lenR + m * lenW) + 10 * 16 + 15) + 27 ≤
    4 * (lenR + 16 * lenW) + 16 * 16 + 16 * (5 * (lenR + 16 * lenW) + 10 * 16 + 15) + 27)]

private theorem dl_hb_binLen_tight {t lenC lenR N : Nat} (hN : 600 ≤ N) (hC : lenC ≤ N) (hR : lenR ≤ 3 * N)
    (ht : t ≤ (lenC + 2) * (600 * (lenR + 6 * lenC + 5) * (lenR + 6 * lenC + 5) +
        800 * (lenR + 6 * lenC + 5) * 16 + 1500 * (lenR + 6 * lenC + 5) + 700 * 16 + 1200)) :
    t ≤ 10 ^ 6 * N ^ 3 := by
  let T := lenR + 6 * lenC + 5
  change t ≤ (lenC + 2) * (600 * T * T + 800 * T * 16 + 1500 * T + 700 * 16 + 1200) at ht
  have hT : T ≤ 10 * N := by dsimp only [T]; omega
  have hTsq : T * T ≤ 100 * N ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hN12 : N ≤ N ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hinner : 600 * (T * T) + 800 * T * 16 + 1500 * T + 700 * 16 + 1200 ≤ 10 ^ 5 * N ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul (by omega : lenC + 2 ≤ 2 * N) hinner
  have hfinal : 2 * N * (10 ^ 5 * N ^ 2) ≤ 10 ^ 6 * N ^ 3 := by rw [Nat.pow_succ N 2]; nlinarith
  rw [Nat.mul_assoc 600 T T] at ht
  exact le_trans ht (le_trans hmul hfinal)

/-- Quadratic arithmetic bound for `sbClear_exec`. -/
theorem dl_hb_clear {t lenW lenR N : Nat} (hN : 600 ≤ N) (hW : lenW ≤ 4 * N) (hR : lenR ≤ 15 * N)
    (ht : t ≤ lenW * (4 * lenR + 16 * 16 + 27) + (4 * lenR + 16 * 16 + 26)) :
    t ≤ 10 ^ 4 * N ^ 2 := by
  rw [Nat.pow_two]; nlinarith

/-- Quadratic arithmetic bound for `sbCopyCmpClr_exec`. -/
theorem dl_hb_cmp {t la lb lenR N : Nat} (hN : 600 ≤ N) (ha : la ≤ 4 * N) (hb : lb ≤ 4 * N)
    (hR : lenR ≤ 15 * N)
    (ht : t ≤ (lenR + la + lb + 2) * (175 * (lenR + la + lb) + 280 * 16 + 430)) :
    t ≤ 10 ^ 5 * N ^ 2 := by
  rw [Nat.pow_two]; nlinarith

/-- Cubic arithmetic bound for `sbUnaryPow2_exec`. -/
theorem dl_hb_pow2 {t elen p2 lenR N : Nat} (hN : 600 ≤ N) (he : elen ≤ N) (hp : p2 ≤ N)
    (hR : lenR ≤ 2 * N)
    (ht : t ≤ (elen + 1) * (p2 * (83 * (lenR + p2) + 222 * 16 + 347) +
        (16 * (lenR + p2) + 64 * 16 + 105)) + 9 * (lenR + p2) + 26 * 16 + 41) :
    t ≤ 2 * 10 ^ 5 * N ^ 3 := by
  have hN12 : N ≤ N ^ 2 := by rw [Nat.pow_two]; nlinarith
  have h1 : p2 * (83 * (lenR + p2) + 222 * 16 + 347) + (16 * (lenR + p2) + 64 * 16 + 105) ≤ 500 * N ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  rw [Nat.pow_succ N 2]; nlinarith

private theorem dl_N2_le_N3 {N : Nat} (hN : 600 ≤ N) : N ^ 2 ≤ N ^ 3 := by
  rw [Nat.pow_succ N 2]; exact Nat.le_mul_of_pos_right (N ^ 2) (by omega)

private theorem dl_N3_pos {N : Nat} (hN : 600 ≤ N) : 1 ≤ N ^ 3 := by
  have h12 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N (by omega)
  have h23 := dl_N2_le_N3 hN; omega

private theorem dl_binLen_le_N {e c k N : Nat} (hN_eq : N = 600 + (e + c + k)) : binLen k ≤ N := by
  rw [hN_eq]; clear * -; by_cases hk0 : k = 0
  · subst hk0; simp [binLen]; omega
  · have h2 : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le hk0
    have hlin : Nat.log2 k < 2 ^ Nat.log2 k := Nat.lt_pow_self (by decide : 1 < 2)
    simp only [binLen, hk0, ↓reduceIte]; omega

private theorem dl_1e7N2_le {t N : Nat} (hN : 600 ≤ N) (ht : t ≤ 10 ^ 7 * N ^ 2) :
    t ≤ 10 ^ 5 * N ^ 3 := by
  rw [Nat.pow_succ N 2]; nlinarith

private def diagCheckAGeBlock : LStackBlock 16 2 :=
  .seq (sbCopy r2 r3 r15) (.seq (sbCopy r1 r3 r15) (.seq (sbPush512 r11 r15) (.seq (sbRevMove r11 r3)
    (.seq3 (sbCopyCmpClr r0 r3 r11 r12 r15) (.jump 0) (.seq (sbClear r3) (.jump 1))
      (.seq (sbClear r3) (.jump 1))))))

private theorem diagCheckAGeBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock diagCheckAGeBlock) p base exits)
    (e c k M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    (k < diagA e c → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 2, ∃ M' ≥ 2, ∃ regs',
      Executes (step p) (base, stLeftTape
        (mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
          [] [] [] [] [] [] [] [] [] [] [] [] []) M R) t (exits 0, stLeftTape regs' M' R)) ∧
    (diagA e c ≤ k → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 2, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape
        (mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
          [] [] [] [] [] [] [] [] [] [] [] [] []) M R) t
        (exits 1, stLeftTape
          (mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
            [] [] [] [] [] [] [] [] [] [] [] [] []) M' R)) := by
  let N := 600 + (e + c + k)
  have hN_sym : e + c + k + 600 = N := Nat.add_comm _ 600
  have hN : 600 ≤ N := by dsimp only [N]; omega
  let rg0 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] [] [] [] [] [] []
  let rg1 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate e true) [] [] [] [] [] [] [] [] [] [] [] []
  let rg2 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (c + e) true) [] [] [] [] [] [] [] [] [] [] [] []
  let rg3 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (c + e) true) [] [] [] [] [] [] [] (List.replicate 512 true) [] [] [] []
  let rg4 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (diagA e c) true) [] [] [] [] [] [] [] [] [] [] [] []
  let pc1 := base + (compileLStackBlock (sbCopy r2 r3 r15)).len
  let pc2 := pc1 + (compileLStackBlock (sbCopy r1 r3 r15)).len
  let pc3 := pc2 + (compileLStackBlock (sbPush512 r11 r15)).len
  let pc4 := pc3 + (compileLStackBlock (sbRevMove r11 r3)).len
  have h1 := dlSeq_left hinst; have hr1 := dlSeq_right hinst
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbCopy_exec (by decide : r2 ≠ r3) (by decide : r2 ≠ r15)
    (by decide : r3 ≠ r15) h1 rg0 rfl rfl M hM R
  have g0_2 : ∀ h, rg0[r2.val]'h = List.replicate e true := fun _ => rfl
  have g0_3 : ∀ h, rg0[r3.val]'h = [] := fun _ => rfl
  have hr1_eq : ∀ h₂ h₃, rg0.set r3.val (rg0[r2.val]'h₂ ++ rg0[r3.val]'h₃) = rg1 := by
    intro h₂ h₃; rw [g0_2 h₂, g0_3 h₃, List.append_nil]; rfl
  have s₁' : Executes (step p) (base, stLeftTape rg0 M R) t₁ (pc1, stLeftTape rg1 M₁ R) := by
    dsimp only [pc1]; rw [hr1_eq] at s₁; exact s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbCopy_exec (by decide : r1 ≠ r3) (by decide : r1 ≠ r15)
    (by decide : r3 ≠ r15) (dlSeq_left hr1) rg1 rfl rfl M₁ hM₁ R
  have g1_1 : ∀ h, rg1[r1.val]'h = List.replicate c true := fun _ => rfl
  have g1_3 : ∀ h, rg1[r3.val]'h = List.replicate e true := fun _ => rfl
  have hr2_eq : ∀ h₁ h₃, rg1.set r3.val (rg1[r1.val]'h₁ ++ rg1[r3.val]'h₃) = rg2 := by
    intro h₁ h₃; rw [g1_1 h₁, g1_3 h₃, ← List.replicate_add]; rfl
  have s₂' : Executes (step p) (pc1, stLeftTape rg1 M₁ R) t₂ (pc2, stLeftTape rg2 M₂ R) := by
    dsimp only [pc2, pc1] at s₂ ⊢; rw [hr2_eq] at s₂; exact s₂
  have hr2 := dlSeq_right hr1
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbPush512_exec (by decide : r11 ≠ r15) (dlSeq_left hr2)
    rg2 rfl rfl rfl M₂ hM₂ R
  have hr3_eq : rg2.set r11.val (List.replicate 512 true) = rg3 := rfl
  have s₃' : Executes (step p) (pc2, stLeftTape rg2 M₂ R) t₃ (pc3, stLeftTape rg3 M₃ R) := by
    dsimp only [pc3, pc2, pc1]; rw [← hr3_eq]; exact s₃
  have hr3 := dlSeq_right hr2
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbRevMove_exec (by decide : r11 ≠ r3) (dlSeq_left hr3)
    rg3 rfl M₃ hM₃ R
  have h512 : 512 + (c + e) = diagA e c := by dsimp only [diagA]; omega
  have g3_11 : ∀ h, rg3[r11.val]'h = List.replicate 512 true := fun _ => rfl
  have g3_3 : ∀ h, rg3[r3.val]'h = List.replicate (c + e) true := fun _ => rfl
  have hr4_eq : ∀ h11 h₃, (rg3.set r11.val []).set r3.val
      ((rg3[r11.val]'h11).reverse ++ rg3[r3.val]'h₃) = rg4 := by
    intro h11 h₃; rw [g3_11 h11, g3_3 h₃, List.reverse_replicate, ← List.replicate_add, h512]; rfl
  have s₄' : Executes (step p) (pc3, stLeftTape rg3 M₃ R) t₄ (pc4, stLeftTape rg4 M₄ R) := by
    dsimp only [pc4, pc3, pc2, pc1] at s₄ ⊢; rw [hr4_eq] at s₄; exact s₄
  obtain ⟨hCmp, hJ0, hEq, hGt⟩ := lstack_seq3_parts (by decide : 0 < 2) (dlSeq_right hr3)
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbCopyCmpClr_exec (by decide : r0 ≠ r11) (by decide : r0 ≠ r15)
    (by decide : r11 ≠ r15) (by decide : r3 ≠ r11) (by decide : r3 ≠ r12) (by decide : r3 ≠ r15)
    (by decide : r12 ≠ r15) (by decide : r11 ≠ r12) hCmp rg4 rfl rfl rfl rfl M₄ hM₄ R
  have g4_0 : ∀ h, (rg4[r0.val]'h).length = k := fun _ => List.length_replicate
  have g4_3 : ∀ h, (rg4[r3.val]'h).length = diagA e c := fun _ => List.length_replicate
  rw [g4_0, g4_3] at s₅
  have s₅' := s₅
  have hA_eq : diagA e c = 512 + (e + c) := by clear * -; dsimp only [diagA]; rw [Nat.add_comm]
  have hrt0 : regsTotalLen rg0 ≤ N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt1 : regsTotalLen rg1 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt2 : regsTotalLen rg2 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt3 : regsTotalLen rg3 ≤ 2 * N + 512 := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt4 : regsTotalLen rg4 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [hA_eq]; clear * -; omega
  have hb1 : t₁ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rg0[r2.val]'h).length = e := fun _ => List.length_replicate
    rw [gl] at ht₁; exact dl_hb_copy hN (by clear * -; omega) (le_trans hrt0 (by clear * -; omega)) ht₁
  have hb2 : t₂ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rg1[r1.val]'h).length = c := fun _ => List.length_replicate
    rw [gl] at ht₂; exact dl_hb_copy hN (by clear * -; omega) (le_trans hrt1 (by clear * -; omega)) ht₂
  have hb3 : t₃ ≤ 10 ^ 6 * (N * N) := by
    have ht₃' : t₃ ≤ 430000 * (regsTotalLen rg2 + 512) + 1160000 * 16 + 1850000 := ht₃
    clear * - ht₃' hrt2 hN; nlinarith
  have hb4 : t₄ ≤ 400 * (N * N) := by
    have gl : ∀ h, (rg3[r11.val]'h).length = 512 := fun _ => List.length_replicate
    rw [gl] at ht₄; clear * - ht₄ hrt3 hN; nlinarith
  have hb5 : t₅ ≤ 10 ^ 5 * N ^ 2 := by
    have g0 : ∀ h, (rg4[r0.val]'h).length = k := fun _ => List.length_replicate
    have g3 : ∀ h, (rg4[r3.val]'h).length = diagA e c := fun _ => List.length_replicate
    rw [g0, g3] at ht₅
    exact dl_hb_cmp hN (by clear * -; omega) (by rw [hA_eq]; clear * -; omega)
      (le_trans hrt4 (by clear * -; omega)) ht₅
  have hsq : N * N = N ^ 2 := by rw [Nat.pow_two]
  have h12345 : t₁ + t₂ + t₃ + t₄ + t₅ ≤ 2 * 10 ^ 6 * (N * N) := by
    clear * - hb1 hb2 hb3 hb4 hb5 hsq; omega
  have h1N2 : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
  have hpre5 := execComp (execComp (execComp (execComp s₁' s₂') s₃') s₄') s₅'
  constructor
  · intro hlt
    have heq0 : (if k < diagA e c then (0 : Fin 3) else if k = diagA e c then 1 else 2) = 0 := by
      simp only [hlt, ↓reduceIte]
    rw [heq0, exits3_zero] at hpre5
    have hj := lstack_jump_exec (k := 16) (m := 2) (0 : Fin 2) hJ0 (stLeftTape rg4 M₅ R)
    exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + 1, by rw [hN_sym, ← hsq]; clear * - h12345 h1N2 hsq; omega,
      M₅, hM₅, _, execComp hpre5 hj⟩
  · intro hge
    have hclr : ∀ {bc : Nat} (hCl : Installed (compileLStackBlock (.seq (sbClear r3) (.jump 1) :
        LStackBlock 16 2)) p bc exits),
        ∃ t₆ ≤ 10 ^ 5 * (N * N), ∃ M₆ ≥ 2,
          Executes (step p) (bc, stLeftTape rg4 M₅ R) t₆ (exits 1, stLeftTape rg0 M₆ R) := by
      intro bc hCl
      obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbClear_exec r3 (dlSeq_left hCl) rg4 rfl M₅ hM₅ R
      have hc6 : rg4.set r3.val [] = rg0 := rfl
      rw [hc6] at s₆
      have hj := lstack_jump_exec (k := 16) (m := 2) (1 : Fin 2) (dlSeq_right hCl) (stLeftTape rg0 M₆ R)
      have gl6 : ∀ h, (rg4[r3.val]'h).length = diagA e c := fun _ => List.length_replicate
      rw [gl6] at ht₆
      have hb6 : t₆ ≤ 10 ^ 4 * N ^ 2 :=
        dl_hb_clear hN (by rw [hA_eq]; clear * -; omega) (le_trans hrt4 (by clear * -; omega)) ht₆
      exact ⟨t₆ + 1, by clear * - hb6 h1N2 hsq; omega, M₆, hM₆, execComp s₆ hj⟩
    by_cases heq : k = diagA e c
    · have heq1 : (if k < diagA e c then (0 : Fin 3) else if k = diagA e c then 1 else 2) = 1 := by
        simp only [heq, Nat.lt_irrefl, ↓reduceIte]
      rw [heq1, exits3_one] at hpre5
      obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := hclr hEq
      exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆, by rw [hN_sym, ← hsq]; clear * - h12345 ht₆; omega,
        M₆, hM₆, execComp hpre5 s₆⟩
    · have hnotlt : ¬ (k < diagA e c) := by clear * - hge; omega
      have heq2 : (if k < diagA e c then (0 : Fin 3) else if k = diagA e c then 1 else 2) = 2 := by
        simp only [hnotlt, heq, ↓reduceIte]
      rw [heq2, exits3_two] at hpre5
      obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := hclr hGt
      exact ⟨t₁ + t₂ + t₃ + t₄ + t₅ + t₆, by rw [hN_sym, ← hsq]; clear * - h12345 ht₆; omega,
        M₆, hM₆, execComp hpre5 s₆⟩

/-- 2-way dispatch combinator chaining exits `0` and `1` of a 2-exit `LStackBlock` into `C₀` and `C₁`. -/
def dlSeq2 {k m : Nat} (hm : 0 < m) (B : LStackBlock k 2) (C₀ C₁ : LStackBlock k m) :
    LStackBlock k m :=
  .seq3 (.retarget B (fun i => if i.val = 0 then 0 else 1)) C₀ C₁ (.jump ⟨0, hm⟩)

/-- Exit extraction helper for `dlSeq2`: unpacks `Installed B`, `Installed C₀`, and `Installed C₁`. -/
theorem dlSeq2_parts {k m : Nat} (hm : 0 < m) {B : LStackBlock k 2} {C₀ C₁ : LStackBlock k m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (dlSeq2 hm B C₀ C₁)) p base exits) :
    Installed (compileLStackBlock B) p base
      (exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len)) ∧
    Installed (compileLStackBlock C₀) p (base + (compileLStackBlock B).len) exits ∧
    Installed (compileLStackBlock C₁) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C₀).len) exits := by
  obtain ⟨hB, h0, h1, _⟩ := lstack_seq3_parts hm hinst
  have hB' := lstack_retarget_exec B (fun i => if i.val = 0 then (0 : Fin 3) else 1) hB
  refine ⟨?_, h0, h1⟩
  convert hB' using 1
  funext i; fin_cases i <;> rfl

private theorem dl_lt_two_pow_iff_binLen {d k : Nat} (hd : 1 ≤ d) :
    k < 2 ^ d ↔ binLen k < d + 1 := by
  by_cases hk : k = 0
  · subst hk; simp [binLen]; omega
  · have hlt : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
    have hle : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le hk
    simp only [binLen, hk, ↓reduceIte]
    constructor
    · intro h; by_contra hge
      have hp : 2 ^ d ≤ 2 ^ Nat.log2 k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro h
      have hp : 2 ^ (Nat.log2 k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Monotonicity of `binLen`. -/
theorem dl_binLen_le_mono {a b : Nat} (hab : a ≤ b) : binLen a ≤ binLen b := by
  by_cases ha : a = 0
  · subst ha; simp only [binLen, ↓reduceIte]; split <;> omega
  · have hb : b ≠ 0 := by omega
    have hlt := Nat.lt_log2_self (n := b)
    have hle : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have hp : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) := lt_of_le_of_lt (le_trans hle hab) hlt
    have hlg : Nat.log2 a < Nat.log2 b + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
    simp only [binLen, ha, hb, ↓reduceIte]; omega

/-- Dropping `b` elements from `List.replicate a true` yields `List.replicate (a - b) true`. -/
theorem dl_drop_replicate (a b : Nat) :
    (List.replicate a true).drop b = List.replicate (a - b) true := by
  induction a generalizing b with
  | zero => simp
  | succ a ih => cases b <;> simp [List.replicate_succ, ih]

private def diagPush580ECBlock : LStackBlock 16 1 :=
  .seq (sbPush512 r10 r15) (.seq (sbPushUnary r10 68) (.seq (sbCopy r2 r10 r15) (sbCopy r1 r10 r15)))

private theorem diagPush580ECBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagPush580ECBlock) p base exits)
    (e c k M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let rg0 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    let rgEnd := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] (List.replicate (c + (e + 580)) true) [] [] [] [] []
    ∃ t ≤ 10 ^ 5 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rg0 M R) t (exits 0, stLeftTape rgEnd M' R) := by
  intro rg0 rgEnd
  let N := 600 + (e + c + k)
  have hN_sym : e + c + k + 600 = N := Nat.add_comm _ 600
  have h580 : e + 580 = 580 + e := Nat.add_comm e 580
  have hN : 600 ≤ N := by dsimp only [N]; omega
  have hN23 : N ^ 2 ≤ N ^ 3 := dl_N2_le_N3 hN
  let rg1 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] (List.replicate 512 true) [] [] [] [] []
  let rg2 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] (List.replicate 580 true) [] [] [] [] []
  let rg3 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] (List.replicate (e + 580) true) [] [] [] [] []
  let pc1 := base + (compileLStackBlock (sbPush512 r10 r15)).len
  let pc2 := pc1 + (compileLStackBlock (sbPushUnary r10 68)).len
  let pc3 := pc2 + (compileLStackBlock (sbCopy r2 r10 r15)).len
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbPush512_exec (by decide : r10 ≠ r15) (dlSeq_left hinst)
    rg0 rfl rfl rfl M hM R
  have hc1 : rg0.set r10.val (List.replicate 512 true) = rg1 := rfl
  have s₁' : Executes (step p) (base, stLeftTape rg0 M R) t₁ (pc1, stLeftTape rg1 M₁ R) := by
    dsimp only [pc1]; rw [← hc1]; exact s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbPushUnary_exec r10 68 (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have g1_10 : ∀ ha, rg1[r10.val]'ha = List.replicate 512 true := fun _ => rfl
  have hc2 : ∀ ha, rg1.set r10.val (List.replicate 68 true ++ rg1[r10.val]'ha) = rg2 := fun ha => by
    rw [g1_10 ha, ← List.replicate_add]; rfl
  have s₂' : Executes (step p) (pc1, stLeftTape rg1 M₁ R) t₂ (pc2, stLeftTape rg2 M₂ R) := by
    dsimp only [pc2, pc1]; rw [← hc2]; exact s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbCopy_exec (by decide : r2 ≠ r10) (by decide : r2 ≠ r15)
    (by decide : r10 ≠ r15) (dlSeq_left hr2) rg2 rfl rfl M₂ hM₂ R
  have g2_2 : ∀ ha, rg2[r2.val]'ha = List.replicate e true := fun _ => rfl
  have g2_10 : ∀ hb, rg2[r10.val]'hb = List.replicate 580 true := fun _ => rfl
  have hc3 : ∀ ha hb, rg2.set r10.val (rg2[r2.val]'ha ++ rg2[r10.val]'hb) = rg3 := fun ha hb => by
    rw [g2_2 ha, g2_10 hb, ← List.replicate_add]; rfl
  have s₃' : Executes (step p) (pc2, stLeftTape rg2 M₂ R) t₃ (pc3, stLeftTape rg3 M₃ R) := by
    dsimp only [pc3, pc2, pc1]; rw [← hc3]; exact s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbCopy_exec (by decide : r1 ≠ r10) (by decide : r1 ≠ r15)
    (by decide : r10 ≠ r15) hr3 rg3 rfl rfl M₃ hM₃ R
  have g3_1 : ∀ ha, rg3[r1.val]'ha = List.replicate c true := fun _ => rfl
  have g3_10 : ∀ hb, rg3[r10.val]'hb = List.replicate (e + 580) true := fun _ => rfl
  have hc4 : ∀ ha hb, rg3.set r10.val (rg3[r1.val]'ha ++ rg3[r10.val]'hb) = rgEnd := fun ha hb => by
    rw [g3_1 ha, g3_10 hb, ← List.replicate_add]; rfl
  have s₄' : Executes (step p) (pc3, stLeftTape rg3 M₃ R) t₄ (exits 0, stLeftTape rgEnd M₄ R) := by
    dsimp only [pc3, pc2, pc1]; rw [← hc4]; exact s₄
  have hrt0 : regsTotalLen rg0 ≤ 10 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt1 : regsTotalLen rg1 ≤ 10 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt2 : regsTotalLen rg2 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * -; omega
  have hrt3 : regsTotalLen rg3 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [h580]; clear * -; omega
  have hb1 := dl_hb_push512 hN hrt0 ht₁
  have hb2 := dl_hb_pushUnary hN (by omega) hrt1 ht₂
  have hb3 : t₃ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rg2[r2.val]'h).length = e := fun _ => List.length_replicate
    rw [gl] at ht₃; exact dl_hb_copy hN (by clear * -; omega) hrt2 ht₃
  have hb4 : t₄ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rg3[r1.val]'h).length = c := fun _ => List.length_replicate
    rw [gl] at ht₄; exact dl_hb_copy hN (by clear * -; omega) hrt3 ht₄
  exact ⟨t₁ + t₂ + t₃ + t₄, by rw [hN_sym]; clear * - hb1 hb2 hb3 hb4 hN23; omega,
    M₄, hM₄, execComp (execComp (execComp s₁' s₂') s₃') s₄'⟩

private def diagComputeM1LBlock : LStackBlock 16 1 :=
  .seq diagPush580ECBlock (.seq (sbMulTo 2 r10 r3)
    (.seq (sbPushUnary r3 1) (sbBinLen r0 r4 r11 r12 r13 r15)))

private theorem diagComputeM1LBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock diagComputeM1LBlock) p base exits)
    (e c k M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ 2 * 10 ^ 6 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape (mkRegs16 (List.replicate k true) (List.replicate c true)
          (List.replicate e true) [] [] [] [] [] [] [] [] [] [] [] [] []) M R) t
        (exits 0, stLeftTape (mkRegs16 (List.replicate k true) (List.replicate c true)
          (List.replicate e true) (List.replicate (diagM e c + 1) true)
          (List.replicate (binLen k) true) [] [] [] [] [] [] [] [] [] [] []) M' R) := by
  let N := 600 + (e + c + k)
  have hN_sym : e + c + k + 600 = N := Nat.add_comm _ 600
  have h580 : e + 580 = 580 + e := Nat.add_comm e 580
  have hM_eq : diagM e c = 2 * (580 + (e + c)) := by
    clear * -; dsimp only [diagM]; rw [Nat.add_comm _ 580]
  have hN : 600 ≤ N := by dsimp only [N]; omega
  have hN23 : N ^ 2 ≤ N ^ 3 := dl_N2_le_N3 hN
  let rg4 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] (List.replicate (c + (e + 580)) true) [] [] [] [] []
  let rg5 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (diagM e c) true) [] [] [] [] [] [] [] [] [] [] [] []
  let rg6 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (diagM e c + 1) true) [] [] [] [] [] [] [] [] [] [] [] []
  let rg7 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    (List.replicate (diagM e c + 1) true) (List.replicate (binLen k) true)
    [] [] [] [] [] [] [] [] [] [] []
  let pc1 := base + (compileLStackBlock diagPush580ECBlock).len
  let pc2 := pc1 + (compileLStackBlock (sbMulTo 2 r10 r3)).len
  let pc3 := pc2 + (compileLStackBlock (sbPushUnary r3 1)).len
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := diagPush580ECBlock_exec (dlSeq_left hinst) e c k M hM R
  rw [hN_sym] at ht₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbMulTo_exec 2 (by decide : r10 ≠ r3) (dlSeq_left hr1) rg4 rfl M₁ hM₁ R
  have h2m : 2 * (c + (e + 580)) = diagM e c := by rw [h580, hM_eq]; clear * -; omega
  have g4_10 : ∀ ha, rg4[r10.val]'ha = List.replicate (c + (e + 580)) true := fun _ => rfl
  have g4_3 : ∀ hb, rg4[r3.val]'hb = [] := fun _ => rfl
  have hc2 : ∀ ha hb, (rg4.set r10.val []).set r3.val
      (List.replicate (2 * (rg4[r10.val]'ha).length) true ++ rg4[r3.val]'hb) = rg5 := fun ha hb => by
    rw [g4_10 ha, g4_3 hb, List.length_replicate, List.append_nil, h2m]; rfl
  have s₂' : Executes (step p) (pc1, stLeftTape rg4 M₁ R) t₂ (pc2, stLeftTape rg5 M₂ R) := by
    dsimp only [pc2, pc1]; rw [← hc2]; exact s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbPushUnary_exec r3 1 (dlSeq_left hr2) rg5 rfl M₂ hM₂ R
  have g5_3 : ∀ ha, rg5[r3.val]'ha = List.replicate (diagM e c) true := fun _ => rfl
  have hc3 : ∀ ha, rg5.set r3.val (List.replicate 1 true ++ rg5[r3.val]'ha) = rg6 := fun ha => by
    rw [g5_3 ha, ← List.replicate_add, show 1 + diagM e c = diagM e c + 1 by omega]; rfl
  have s₃' : Executes (step p) (pc2, stLeftTape rg5 M₂ R) t₃ (pc3, stLeftTape rg6 M₃ R) := by
    dsimp only [pc3, pc2, pc1]; rw [← hc3]; exact s₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbBinLen_exec (by decide : r0 ≠ r4) (by decide : r0 ≠ r11)
    (by decide : r0 ≠ r12) (by decide : r0 ≠ r13) (by decide : r0 ≠ r15) (by decide : r4 ≠ r11)
    (by decide : r4 ≠ r12) (by decide : r4 ≠ r13) (by decide : r4 ≠ r15) (by decide : r11 ≠ r12)
    (by decide : r11 ≠ r13) (by decide : r11 ≠ r15) (by decide : r12 ≠ r13) (by decide : r12 ≠ r15)
    (by decide : r13 ≠ r15) hr3 rg6 rfl rfl rfl rfl rfl rfl M₃ hM₃ R
  have g6_0 : ∀ ha, rg6[r0.val]'ha = List.replicate k true := fun _ => rfl
  have hc4 : ∀ ha, rg6.set r4.val (List.replicate (binLen (rg6[r0.val]'ha).length) true) = rg7 := fun ha => by
    rw [g6_0 ha, List.length_replicate]; rfl
  have s₄' : Executes (step p) (pc3, stLeftTape rg6 M₃ R) t₄ (exits 0, stLeftTape rg7 M₄ R) := by
    dsimp only [pc3, pc2, pc1]; rw [← hc4]; exact s₄
  have hrt4 : regsTotalLen rg4 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [h580]; clear * -; omega
  have hrt5 : regsTotalLen rg5 ≤ 10 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [hM_eq]; clear * -; omega
  have hrt6 : regsTotalLen rg6 ≤ 3 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [hM_eq]; clear * -; omega
  have hb2 : t₂ ≤ 2 * 10 ^ 5 * N ^ 2 := by
    have gl : ∀ h, (rg4[r10.val]'h).length = c + (e + 580) := fun _ => List.length_replicate
    rw [gl] at ht₂; exact dl_hb_mul hN (by omega) (by rw [h580]; clear * -; omega) hrt4 ht₂
  have hb3 := dl_hb_pushUnary hN (by omega) hrt5 ht₃
  have hb4 : t₄ ≤ 10 ^ 6 * N ^ 3 := by
    have gl : ∀ h, (rg6[r0.val]'h).length = k := fun _ => List.length_replicate
    rw [gl] at ht₄; exact dl_hb_binLen_tight hN (by clear * -; omega) hrt6 ht₄
  have ht₁' : t₁ ≤ 10 ^ 5 * N ^ 3 := ht₁
  exact ⟨t₁ + t₂ + t₃ + t₄, by rw [hN_sym]; clear * - ht₁' hb2 hb3 hb4 hN23; omega,
    M₄, hM₄, execComp (execComp (execComp s₁ s₂') s₃') s₄'⟩

private theorem mkRegs16_get5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word) :
    let xs := mkRegs16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    ∀ h, xs[r5.val]'h = a5 := fun _ => rfl

private def diagCheckBExactBlock : LStackBlock 16 4 :=
  .seq (sbClear r3) (.seq (sbClear r4) (.seq diagPush580ECBlock (.seq (sbMulTo 2 r10 r7)
    (.seq (sbUnaryPow2 r7 r5 r15) (.seq3 (sbCopyCmpClr r0 r5 r11 r12 r15)
      (.seq (sbClear r5) (.jump 1)) (.seq (sbClear r5) (.jump 2)) (.jump 3))))))

private theorem diagCheckBExactBlock_exec {p : Program} {base : Nat} {exits : Fin 4 → Nat}
    (hinst : Installed (compileLStackBlock diagCheckBExactBlock) p base exits)
    (e c k M : Nat) (hbk : diagB e c ≤ k) (hM : 2 ≤ M) (R : List Symbol) :
    let rgIn := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      (List.replicate (diagM e c + 1) true) (List.replicate (binLen k) true)
      [] [] [] [] [] [] [] [] [] [] []
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    (k < diagB e c → ∃ t ≤ 10 ^ 6 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgIn M R) t (exits 1, stLeftTape rgClean M' R)) ∧
    (k = diagB e c → ∃ t ≤ 10 ^ 6 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgIn M R) t (exits 2, stLeftTape rgClean M' R)) ∧
    (diagB e c < k → ∃ t ≤ 10 ^ 6 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2, ∃ regs',
      Executes (step p) (base, stLeftTape rgIn M R) t (exits 3, stLeftTape regs' M' R)) := by
  intro rgIn rgClean
  let N := 600 + (e + c + k)
  have hN_sym : e + c + k + 600 = N := Nat.add_comm _ 600
  have h580 : e + 580 = 580 + e := Nat.add_comm e 580
  have hM_eq : diagM e c = 2 * (580 + (e + c)) := by
    clear * -; dsimp only [diagM]; rw [Nat.add_comm _ 580]
  have hN : 600 ≤ N := by dsimp only [N]; omega
  have hN23 : N ^ 2 ≤ N ^ 3 := dl_N2_le_N3 hN
  have hN3_pos := dl_N3_pos hN
  have hM_le : diagM e c ≤ N := by
    have hlt := Nat.lt_two_pow_self (n := diagM e c)
    have hb : 2 ^ diagM e c ≤ k := hbk
    dsimp only [N]; clear * - hlt hb; omega
  have hdb_le : diagB e c ≤ N := by dsimp only [N]; clear * - hbk; omega
  let rg1 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] (List.replicate (binLen k) true) [] [] [] [] [] [] [] [] [] [] []
  let rg6 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] [] [] [] (List.replicate (c + (e + 580)) true) [] [] [] [] []
  let rg7 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] [] [] (List.replicate (diagM e c) true) [] [] [] [] [] [] [] []
  let rg8 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
    [] [] (List.replicate (diagB e c) true) [] [] [] [] [] [] [] [] [] []
  let pc1 := base + (compileLStackBlock (sbClear r3)).len
  let pc2 := pc1 + (compileLStackBlock (sbClear r4)).len
  let pc3 := pc2 + (compileLStackBlock diagPush580ECBlock).len
  let pc4 := pc3 + (compileLStackBlock (sbMulTo 2 r10 r7)).len
  let pc5 := pc4 + (compileLStackBlock (sbUnaryPow2 r7 r5 r15)).len
  have hr1 := dlSeq_right hinst; have hr2 := dlSeq_right hr1; have hr3 := dlSeq_right hr2
  have hr4 := dlSeq_right hr3; have hr5 := dlSeq_right hr4
  obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := sbClear_exec r3 (dlSeq_left hinst) rgIn rfl M hM R
  have hc1 : rgIn.set r3.val [] = rg1 := rfl
  have s₁' : Executes (step p) (base, stLeftTape rgIn M R) t₁ (pc1, stLeftTape rg1 M₁ R) := by
    dsimp only [pc1]; rw [← hc1]; exact s₁
  obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := sbClear_exec r4 (dlSeq_left hr1) rg1 rfl M₁ hM₁ R
  have hc2 : rg1.set r4.val [] = rgClean := rfl
  have s₂' : Executes (step p) (pc1, stLeftTape rg1 M₁ R) t₂ (pc2, stLeftTape rgClean M₂ R) := by
    dsimp only [pc2, pc1]; rw [← hc2]; exact s₂
  obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := diagPush580ECBlock_exec (dlSeq_left hr2) e c k M₂ hM₂ R
  rw [hN_sym] at ht₃
  obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbMulTo_exec 2 (by decide : r10 ≠ r7) (dlSeq_left hr3) rg6 rfl M₃ hM₃ R
  have h2m : 2 * (c + (e + 580)) = diagM e c := by rw [h580, hM_eq]; clear * -; omega
  have g6_10 : ∀ ha, rg6[r10.val]'ha = List.replicate (c + (e + 580)) true := fun _ => rfl
  have g6_7 : ∀ hb, rg6[r7.val]'hb = [] := fun _ => rfl
  have hc4 : ∀ ha hb, (rg6.set r10.val []).set r7.val
      (List.replicate (2 * (rg6[r10.val]'ha).length) true ++ rg6[r7.val]'hb) = rg7 := fun ha hb => by
    rw [g6_10 ha, g6_7 hb, List.length_replicate, List.append_nil, h2m]; rfl
  have s₄' : Executes (step p) (pc3, stLeftTape rg6 M₃ R) t₄ (pc4, stLeftTape rg7 M₄ R) := by
    dsimp only [pc4, pc3, pc2, pc1]; rw [← hc4]; exact s₄
  obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbUnaryPow2_exec (by decide : r7 ≠ r5) (by decide : r7 ≠ r15)
    (by decide : r5 ≠ r15) (dlSeq_left hr4) rg7 rfl rfl rfl M₄ hM₄ R
  have g7_7 : ∀ ha, rg7[r7.val]'ha = List.replicate (diagM e c) true := fun _ => rfl
  have hc5 : ∀ ha, (rg7.set r7.val []).set r5.val
      (List.replicate (2 ^ (rg7[r7.val]'ha).length) true) = rg8 := fun ha => by
    rw [g7_7 ha, List.length_replicate]; rfl
  have s₅' : Executes (step p) (pc4, stLeftTape rg7 M₄ R) t₅ (pc5, stLeftTape rg8 M₅ R) := by
    dsimp only [pc5, pc4, pc3, pc2, pc1]; rw [← hc5]; exact s₅
  obtain ⟨hCmp, hLtB, hEqB, hGtB⟩ := lstack_seq3_parts (by decide : 0 < 4) hr5
  obtain ⟨t₆, ht₆, M₆, hM₆, s₆⟩ := sbCopyCmpClr_exec (by decide : r0 ≠ r11) (by decide : r0 ≠ r15)
    (by decide : r11 ≠ r15) (by decide : r5 ≠ r11) (by decide : r5 ≠ r12) (by decide : r5 ≠ r15)
    (by decide : r12 ≠ r15) (by decide : r11 ≠ r12) hCmp rg8 rfl rfl rfl rfl M₅ hM₅ R
  have g8_0 : ∀ h, rg8[r0.val]'h = List.replicate k true := fun _ => rfl
  have g8_5 : ∀ h, rg8[r5.val]'h = List.replicate (diagB e c) true :=
    mkRegs16_get5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [g8_0, g8_5, List.length_replicate, List.length_replicate] at s₆
  have s₅c : Executes (step p) (base, stLeftTape rgIn M R) (t₁ + t₂ + t₃ + t₄ + t₅) (pc5, stLeftTape rg8 M₅ R) :=
    execComp (execComp (execComp (execComp s₁' s₂') s₃) s₄') s₅'
  dsimp only [pc5, pc4, pc3, pc2, pc1] at s₅c
  have hpre := execComp s₅c s₆
  have hbl_le : binLen k ≤ N := dl_binLen_le_N (e := e) (c := c) rfl
  have hrt_in : regsTotalLen rgIn ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
    clear * - hM_le hbl_le; omega
  have hrt1 : regsTotalLen rg1 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * - hbl_le; omega
  have hrt6 : regsTotalLen rg6 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; rw [h580]; clear * -; omega
  have hrt7 : regsTotalLen rg7 ≤ 2 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * - hM_le; omega
  have hrt8 : regsTotalLen rg8 ≤ 15 * N := by
    rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * - hdb_le; omega
  have hb1 : t₁ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rgIn[r3.val]'h).length = diagM e c + 1 := fun _ => List.length_replicate
    rw [gl] at ht₁; exact dl_hb_clear hN (by clear * - hM_le; omega) hrt_in ht₁
  have hb2 : t₂ ≤ 10 ^ 4 * N ^ 2 := by
    have gl : ∀ h, (rg1[r4.val]'h).length = binLen k := fun _ => List.length_replicate
    rw [gl] at ht₂; exact dl_hb_clear hN (by clear * - hbl_le; omega) hrt1 ht₂
  have hb3 : t₃ ≤ 10 ^ 5 * N ^ 3 := ht₃
  have hb4 : t₄ ≤ 2 * 10 ^ 5 * N ^ 2 := by
    have gl : ∀ h, (rg6[r10.val]'h).length = c + (e + 580) := fun _ => List.length_replicate
    rw [gl] at ht₄; exact dl_hb_mul hN (by omega) (by rw [h580]; clear * -; omega) hrt6 ht₄
  have hb5 : t₅ ≤ 2 * 10 ^ 5 * N ^ 3 := by
    have gl : ∀ h, (rg7[r7.val]'h).length = diagM e c := fun _ => List.length_replicate
    rw [gl] at ht₅; exact dl_hb_pow2 hN hM_le hdb_le hrt7 ht₅
  have hb6 : t₆ ≤ 10 ^ 5 * N ^ 2 := by
    rw [g8_0, g8_5, List.length_replicate, List.length_replicate] at ht₆
    exact dl_hb_cmp hN (by clear * -; omega) (by clear * - hdb_le; omega) hrt8 ht₆
  have hpre_bd : t₁ + t₂ + t₃ + t₄ + t₅ + t₆ ≤ 8 * 10 ^ 5 * N ^ 3 := by clear * - hb1 hb2 hb3 hb4 hb5 hb6 hN23; omega
  have hclr5 : ∀ {bc : Nat} (j : Fin 4)
      (hCl : Installed (compileLStackBlock (.seq (sbClear r5) (.jump j) : LStackBlock 16 4)) p bc exits),
      ∃ t₇ ≤ 10 ^ 5 * N ^ 3, ∃ M' ≥ 2,
        Executes (step p) (bc, stLeftTape rg8 M₆ R) t₇ (exits j, stLeftTape rgClean M' R) := by
    intro bc j hCl
    obtain ⟨t₇, ht₇, M₇, hM₇, s₇⟩ := sbClear_exec r5 (dlSeq_left hCl) rg8 rfl M₆ hM₆ R
    have hc7 : rg8.set r5.val [] = rgClean := rfl; rw [hc7] at s₇
    have hj := lstack_jump_exec (k := 16) (m := 4) j (dlSeq_right hCl) (stLeftTape rgClean M₇ R)
    have hb7a : t₇ ≤ 10 ^ 4 * N ^ 2 := by
      rw [g8_5, List.length_replicate] at ht₇; exact dl_hb_clear hN (by clear * - hdb_le; omega) hrt8 ht₇
    exact ⟨t₇ + 1, by clear * - hb7a hN23 hN3_pos; omega, M₇, hM₇, execComp s₇ hj⟩
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hi0 : (if k < diagB e c then (0 : Fin 3) else if k = diagB e c then 1 else 2) = 0 := by
      simp only [hlt, ↓reduceIte]
    rw [hi0, exits3_zero] at hpre
    obtain ⟨t₇, ht₇, M', hM', s₇⟩ := hclr5 1 hLtB
    exact ⟨_ + t₇, by rw [hN_sym]; clear * - hpre_bd ht₇; omega, M', hM', execComp hpre s₇⟩
  · have hi1 : (if k < diagB e c then (0 : Fin 3) else if k = diagB e c then 1 else 2) = 1 := by
      simp only [Nat.lt_irrefl, heq, ↓reduceIte]
    rw [hi1, exits3_one] at hpre
    obtain ⟨t₇, ht₇, M', hM', s₇⟩ := hclr5 2 hEqB
    exact ⟨_ + t₇, by rw [hN_sym]; clear * - hpre_bd ht₇; omega, M', hM', execComp hpre s₇⟩
  · have hi2 : (if k < diagB e c then (0 : Fin 3) else if k = diagB e c then 1 else 2) = 2 := by
      simp only [show ¬ k < diagB e c by clear * - hgt; omega, show k ≠ diagB e c by clear * - hgt; omega, ↓reduceIte]
    rw [hi2, exits3_two] at hpre
    have hj := lstack_jump_exec (k := 16) (m := 4) 3 hGtB (stLeftTape rg8 M₆ R)
    exact ⟨_ + 1, by rw [hN_sym]; clear * - hpre_bd hN3_pos; omega, M₆, hM₆, _, execComp hpre hj⟩

/-- Classifies `(k, c, e)` in `r0..r2` into exits `0` (`k < diagA`), `1` (`diagA ≤ k < diagB`),
`2` (`k = diagB`), or `3` (`diagB < k`), preserving clean `(k, c, e)` in `r0..r2` on exits `1` and `2`. -/
def diagClassifyBlock : LStackBlock 16 4 :=
  dlSeq2 (by decide : 0 < 4) diagCheckAGeBlock (.jump 0)
    (.seq diagComputeM1LBlock (.seq3 (sbCopyCmpClr r4 r3 r11 r12 r15)
      (.seq (sbClear r3) (.seq (sbClear r4) (.jump 1)))
      diagCheckBExactBlock
      (.jump 3)))

/-- Cubic execution theorem for `diagClassifyBlock`. -/
theorem diagClassifyBlock_exec {p : Program} {base : Nat} {exits : Fin 4 → Nat}
    (hinst : Installed (compileLStackBlock diagClassifyBlock) p base exits)
    (e c k M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    let rgClean := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      [] [] [] [] [] [] [] [] [] [] [] [] []
    (k < diagA e c → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2, ∃ regs',
      Executes (step p) (base, stLeftTape rgClean M R) t (exits 0, stLeftTape regs' M' R)) ∧
    (diagA e c ≤ k → k < diagB e c → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgClean M R) t (exits 1, stLeftTape rgClean M' R)) ∧
    (k = diagB e c → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape rgClean M R) t (exits 2, stLeftTape rgClean M' R)) ∧
    (diagB e c < k → ∃ t ≤ 10 ^ 7 * (e + c + k + 600) ^ 3, ∃ M' ≥ 2, ∃ regs',
      Executes (step p) (base, stLeftTape rgClean M R) t (exits 3, stLeftTape regs' M' R)) := by
  intro rgClean
  let N := 600 + (e + c + k)
  have hN_sym : e + c + k + 600 = N := Nat.add_comm _ 600
  have hN : 600 ≤ N := by dsimp only [N]; omega
  have hN23 : N ^ 2 ≤ N ^ 3 := dl_N2_le_N3 hN
  have hN3_pos := dl_N3_pos hN
  obtain ⟨hAGe, hJ0, hGe⟩ := dlSeq2_parts (by decide : 0 < 4) hinst
  obtain ⟨hLtA, hGeA⟩ := diagCheckAGeBlock_exec hAGe e c k M hM R
  have hCont : diagA e c ≤ k →
      (k < diagB e c → ∃ t ≤ 10 ^ 7 * N ^ 3, ∃ M' ≥ 2,
        Executes (step p) (base, stLeftTape rgClean M R) t (exits 1, stLeftTape rgClean M' R)) ∧
      (k = diagB e c → ∃ t ≤ 10 ^ 7 * N ^ 3, ∃ M' ≥ 2,
        Executes (step p) (base, stLeftTape rgClean M R) t (exits 2, stLeftTape rgClean M' R)) ∧
      (diagB e c < k → ∃ t ≤ 10 ^ 7 * N ^ 3, ∃ M' ≥ 2, ∃ regs',
        Executes (step p) (base, stLeftTape rgClean M R) t (exits 3, stLeftTape regs' M' R)) := by
    intro hge
    obtain ⟨t₁, ht₁, M₁, hM₁, s₁⟩ := hGeA hge
    rw [hN_sym] at ht₁
    have ht₁' := dl_1e7N2_le hN ht₁
    obtain ⟨t₂, ht₂, M₂, hM₂, s₂⟩ := diagComputeM1LBlock_exec (dlSeq_left hGe) e c k M₁ hM₁ R
    rw [hN_sym] at ht₂
    let rgM := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
      (List.replicate (diagM e c + 1) true) (List.replicate (binLen k) true)
      [] [] [] [] [] [] [] [] [] [] []
    obtain ⟨hCmp, hLtBr, hEqBr, hGtBr⟩ := lstack_seq3_parts (by decide : 0 < 4) (dlSeq_right hGe)
    obtain ⟨t₃, ht₃, M₃, hM₃, s₃⟩ := sbCopyCmpClr_exec (by decide : r4 ≠ r11) (by decide : r4 ≠ r15)
      (by decide : r11 ≠ r15) (by decide : r3 ≠ r11) (by decide : r3 ≠ r12) (by decide : r3 ≠ r15)
      (by decide : r12 ≠ r15) (by decide : r11 ≠ r12) hCmp rgM rfl rfl rfl rfl M₂ hM₂ R
    have hdM1 : 1 ≤ diagM e c := by clear * -; dsimp only [diagM]; omega
    have hM_le2N : diagM e c + 1 ≤ 2 * N := by
      dsimp only [diagM, N]; rw [Nat.add_comm _ 580]; clear * -; omega
    have hbl_le : binLen k ≤ N := dl_binLen_le_N (e := e) (c := c) rfl
    have hrtM : regsTotalLen rgM ≤ 15 * N := by
      rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]
      clear * - hM_le2N hbl_le; omega
    have gm4 : ∀ h, (rgM[r4.val]'h).length = binLen k := fun _ => List.length_replicate
    have gm3 : ∀ h, (rgM[r3.val]'h).length = diagM e c + 1 := fun _ => List.length_replicate
    have hb₃ : t₃ ≤ 10 ^ 5 * N ^ 2 := by
      rw [gm4, gm3] at ht₃
      exact dl_hb_cmp hN (by clear * - hbl_le; omega) (by clear * - hM_le2N; omega) hrtM ht₃
    rw [gm4, gm3] at s₃
    have s₃' := execComp (execComp s₁ s₂) s₃
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · have hbl_lt : binLen k < diagM e c + 1 := (dl_lt_two_pow_iff_binLen hdM1).mp hlt
      rw [show (if binLen k < diagM e c + 1 then (0 : Fin 3) else _) = 0 by simp only [hbl_lt, ↓reduceIte],
        exits3_zero] at s₃'
      obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := sbClear_exec r3 (dlSeq_left hLtBr) rgM rfl M₃ hM₃ R
      let rgM4 := mkRegs16 (List.replicate k true) (List.replicate c true) (List.replicate e true)
        [] (List.replicate (binLen k) true) [] [] [] [] [] [] [] [] [] [] []
      have hc4 : rgM.set r3.val [] = rgM4 := rfl; rw [hc4] at s₄
      obtain ⟨t₅, ht₅, M₅, hM₅, s₅⟩ := sbClear_exec r4 (dlSeq_left (dlSeq_right hLtBr)) rgM4 rfl M₄ hM₄ R
      have hc5 : rgM4.set r4.val [] = rgClean := rfl; rw [hc5] at s₅
      have hj := lstack_jump_exec (k := 16) (m := 4) 1 (dlSeq_right (dlSeq_right hLtBr)) (stLeftTape rgClean M₅ R)
      have hb4 : t₄ ≤ 10 ^ 4 * N ^ 2 := by
        rw [gm3] at ht₄; exact dl_hb_clear hN (by clear * - hM_le2N; omega) hrtM ht₄
      have hrt4 : regsTotalLen rgM4 ≤ 15 * N := by
        rw [mkRegs16_totalLen]; simp only [List.length_replicate, List.length_nil]; clear * - hbl_le; omega
      have hb5 : t₅ ≤ 10 ^ 4 * N ^ 2 := by
        have gl4 : ∀ h, (rgM4[r4.val]'h).length = binLen k := fun _ => List.length_replicate
        rw [gl4] at ht₅; exact dl_hb_clear hN (by clear * - hbl_le; omega) hrt4 ht₅
      exact ⟨t₁ + t₂ + t₃ + (t₄ + t₅ + 1), by clear * - ht₁' ht₂ hb₃ hb4 hb5 hN23 hN3_pos; omega,
        M₅, hM₅, execComp s₃' (execComp (execComp s₄ s₅) hj)⟩
    · have hbn_nlt : ¬ (binLen k < diagM e c + 1) := by
        intro h; have h1 := (dl_lt_two_pow_iff_binLen hdM1).mpr h
        dsimp only [diagB] at heq; clear * - heq h1; omega
      have hbl_eq : binLen k = diagM e c + 1 := by
        have hlt2 : k < 2 ^ (diagM e c + 1) := by
          rw [heq]; simp only [diagB]; exact Nat.pow_lt_pow_right (by decide) (by clear * -; omega)
        have h2 := (dl_lt_two_pow_iff_binLen (by clear * -; omega : 1 ≤ diagM e c + 1)).mp hlt2
        clear * - hbn_nlt h2; omega
      rw [show (if binLen k < diagM e c + 1 then (0 : Fin 3) else if binLen k = diagM e c + 1 then 1 else 2) = 1 by
        simp only [hbl_eq, Nat.lt_irrefl, ↓reduceIte], exits3_one] at s₃'
      have ⟨_, hEx, _⟩ := diagCheckBExactBlock_exec hEqBr e c k M₃ (by rw [heq]) hM₃ R
      obtain ⟨t₄, ht₄, M₄, hM₄, s₄⟩ := hEx heq; rw [hN_sym] at ht₄
      exact ⟨t₁ + t₂ + t₃ + t₄, by clear * - ht₁' ht₂ hb₃ ht₄ hN23; omega, M₄, hM₄, execComp s₃' s₄⟩
    · have hbn_nlt : ¬ (binLen k < diagM e c + 1) := by
        intro h; have h1 := (dl_lt_two_pow_iff_binLen hdM1).mpr h
        dsimp only [diagB] at hgt; clear * - hgt h1; omega
      by_cases hbeq : binLen k = diagM e c + 1
      · rw [show (if binLen k < diagM e c + 1 then (0 : Fin 3) else if binLen k = diagM e c + 1 then 1 else 2) = 1 by
          simp only [hbeq, Nat.lt_irrefl, ↓reduceIte], exits3_one] at s₃'
        have ⟨_, _, hGtEx⟩ := diagCheckBExactBlock_exec hEqBr e c k M₃ (le_of_lt hgt) hM₃ R
        obtain ⟨t₄, ht₄, M₄, hM₄, regs', s₄⟩ := hGtEx hgt; rw [hN_sym] at ht₄
        exact ⟨t₁ + t₂ + t₃ + t₄, by clear * - ht₁' ht₂ hb₃ ht₄ hN23; omega, M₄, hM₄, regs', execComp s₃' s₄⟩
      · rw [show (if binLen k < diagM e c + 1 then (0 : Fin 3) else if binLen k = diagM e c + 1 then 1 else 2) = 2 by
          simp only [hbn_nlt, hbeq, ↓reduceIte], exits3_two] at s₃'
        have hj := lstack_jump_exec (k := 16) (m := 4) 3 hGtBr (stLeftTape rgM M₃ R)
        exact ⟨t₁ + t₂ + t₃ + 1, by clear * - ht₁' ht₂ hb₃ hN23 hN3_pos; omega, M₃, hM₃, rgM, execComp s₃' hj⟩
  have hltAB : diagA e c < diagB e c := lt_trans (by
    dsimp only [diagA, diagM]; rw [Nat.add_comm _ 512, Nat.add_comm _ 580]; clear * -; omega)
    (Nat.lt_two_pow_self (n := diagM e c))
  refine ⟨fun hlt => ?_, fun hge hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · obtain ⟨t₁, ht₁, M₁, hM₁, regs', s₁⟩ := hLtA hlt
    have hj := lstack_jump_exec (k := 16) (m := 4) 0 hJ0 (stLeftTape regs' M₁ R)
    rw [hN_sym] at ht₁; have ht₁' := dl_1e7N2_le hN ht₁
    exact ⟨t₁ + 1, by rw [hN_sym]; clear * - ht₁' hN3_pos; omega, M₁, hM₁, regs', execComp s₁ hj⟩
  · obtain ⟨t, ht, M', hM', s⟩ := (hCont hge).1 hlt
    exact ⟨t, by rw [hN_sym]; exact ht, M', hM', s⟩
  · obtain ⟨t, ht, M', hM', s⟩ := (hCont (by clear * - hltAB heq; omega)).2.1 heq
    exact ⟨t, by rw [hN_sym]; exact ht, M', hM', s⟩
  · obtain ⟨t, ht, M', hM', regs', s⟩ := (hCont (by clear * - hltAB hgt; omega)).2.2 hgt
    exact ⟨t, by rw [hN_sym]; exact ht, M', hM', regs', s⟩

end PNP.WilliamsBinaryInstantiation
