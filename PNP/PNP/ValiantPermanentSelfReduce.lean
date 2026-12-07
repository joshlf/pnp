/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchwartzZippelAndPITCore
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Permanent Self-Reducibility, `PIT` Verification, and Valiant's `#3SAT → Permanent` Reduction

This module establishes the algebraic permanent self-reducibility, `PIT`-assisted circuit
verification, unsigned `2^B`-modular permanent evaluation, parsimonious `3-CNF` DAG/Formula
compilation, and Valiant's (*Theoret. Comput. Sci.* 8(2):189–201, 1979) `#P`-completeness reduction
from `#3SAT` to the integer matrix permanent required by Kabanets and Impagliazzo (*Comput.
Complex.* 13:1–46, 2004):

1. **Laplace Expansion Self-Reducibility & `PIT` Certificate Verification (`Section 1`):**
   - Proves base and Laplace cofactor self-reducibility (`permanentFamily_zero`,
     `permanentFamily_one`, `permanentFamily_succ_laplace`) directly on
     `IdealProofSystem.permanentFamily R`, plus equivalence with Mathlib's `Equiv.Perm` sum
     (`permMat_eq_sum_perm`).
   - Constructs polynomial-size unit-constant identity-check circuits `permBaseDiff` and
     `permStepDiff` testing `C_1([x]) - x ≡ 0` and
     `C_{n+1}(X) - ∑_j X_{0,j} · C_n(X^{0,j}) ≡ 0`, proving `pit_verifies_permanent_circuit`:
     `N` calls to `PIT` (`WhiteBoxPIT` or `circuitPITLang`) soundly and completely certify that a
     candidate circuit tuple `(C_1, …, C_N)` computes `(Perm_1, …, Perm_N)`.
   - Defines unsigned `Nat`-arithmetic evaluation modulo `M` (`evalCircuitModNat`) and proves
     exact non-negative recovery (`evalCircuitModNat_exact_of_nonneg_lt`) together with the
     elementary permanent magnitude bound `|(permanentFamily ℤ).eval N X| < 2^(N^2 + 2*N + 1)` on
     entries of absolute value `≤ 3` (`permanent_int_natAbs_lt_two_pow`).

2. **Parsimonious Compilation of Boolean DAGs and Formulas into `3-CNF` (`Section 2`):**
   - Formalizes fixed-width `3-CNF` formulas (`Lit3`, `Clause3`, `ThreeCNF`, `ThreeCNF.satCount`).
   - Compiles `SATCertificate` Boolean DAGs (`BGate`, `wfDAG`, `evalDAG`) into `3-CNF` via
     `dagTo3CNF` with `≤ 3 * gs.length + 2` clauses and proves exact parsimonious witness counting
     (`dagTo3CNF_satCount`), specializing both to `FiniteSearch.Formula` (`formulaTo3CNF_satCount`)
     and clocked `BinaryMachine` Cook–Levin tableaux (`tableauDAG_to3CNF_satCount`).

3. **Valiant's XOR Splicing & Matrix Reduction Engine (`Section 3`):**
   - Proves block-lower-triangular permanent multiplicativity (`permMat_blockLowerTri`).
   - Formalizes Valiant's `4 × 4` XOR gadget (`xorP4`, `spliceXorGadget`, `perm_spliceXorGadget`),
     simultaneous pin/zero restriction (`applyPinZero`, `applyPinZero_applyPinZero`,
     `pinForceZero_applyPinZero`), and iterated prefix XOR splicing (`splicePrefix`, `pinMany`,
     `permMat_splicePrefix`, `pinMany_eq_applyPinZero`, `splicePrefix_natAbs_le_three`).
   - Combined with variable cycle-cover blocks and `4 × 4` clause blocks in
     `PNP.ValiantPermanentAssembly` to derive `valiant_threeCNF_perm_eq`.
-/

namespace PNP.ValiantPermanentSelfReduce

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Permanent Self-Reducibility, `PIT` Verification, & Unsigned Modular Evaluation -/

section PermanentSelfReducibility

/-- Row index `idx / n` of a flattened `n × n` matrix entry `idx : Fin (n * n)`. -/
def matRow (n : Nat) (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩

/-- Column index `idx % n` of a flattened `n × n` matrix entry `idx : Fin (n * n)`. -/
def matCol (n : Nat) (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, Nat.mod_lt _ (by
    cases n with
    | zero => exact absurd idx.isLt (Nat.not_lt_zero _)
    | succ k => exact Nat.succ_pos k)⟩

/-- `matEntryIdx n` is a left inverse to `(matRow n, matCol n)`. -/
@[simp] theorem matEntryIdx_matRow_matCol {n : Nat} (idx : Fin (n * n)) :
    matEntryIdx n (matRow n idx) (matCol n idx) = idx := by
  ext
  dsimp only [matEntryIdx, matRow, matCol]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val n

/-- `matRow n` recovers row `i` from `matEntryIdx n i j`. -/
@[simp] theorem matRow_matEntryIdx {n : Nat} (i j : Fin n) :
    matRow n (matEntryIdx n i j) = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  ext
  dsimp only [matRow, matEntryIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `matCol n` recovers column `j` from `matEntryIdx n i j`. -/
@[simp] theorem matCol_matEntryIdx {n : Nat} (i j : Fin n) :
    matCol n (matEntryIdx n i j) = j := by
  ext
  dsimp only [matCol, matEntryIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Ambient variable index in `Fin ((n + 1) * (n + 1))` corresponding to entry `idx` of the
`(0, j)`-minor (deleting row `0` and column `j`). -/
def minorEntryIdx (n : Nat) (j : Fin (n + 1)) (idx : Fin (n * n)) : Fin ((n + 1) * (n + 1)) :=
  matEntryIdx (n + 1) (matRow n idx).succ (j.succAbove (matCol n idx))

/-- Flattened `n × n` `(0, j)`-minor matrix obtained from `X : Fin ((n + 1) * (n + 1)) → α` by
deleting row `0` and column `j`. -/
def minorMatrix {α : Type} (n : Nat) (j : Fin (n + 1))
    (X : Fin ((n + 1) * (n + 1)) → α) (idx : Fin (n * n)) : α :=
  X (minorEntryIdx n j idx)

/-- Indexing `minorMatrix n j X` at `(i, k)` reads `X` at `(i.succ, j.succAbove k)`. -/
@[simp] theorem minorMatrix_matEntryIdx {α : Type} (n : Nat) (j : Fin (n + 1))
    (X : Fin ((n + 1) * (n + 1)) → α) (i k : Fin n) :
    minorMatrix n j X (matEntryIdx n i k) = X (matEntryIdx (n + 1) i.succ (j.succAbove k)) := by
  simp only [minorMatrix, minorEntryIdx, matRow_matEntryIdx, matCol_matEntryIdx]

/-- Evaluate `permanentFamily R` at `RingHom.id R` on a flattened `n × n` matrix `X`. -/
def permEval {R : Type} [CommRing R] (n : Nat) (X : Fin (n * n) → R) : R :=
  (permanentFamily R).evalHom (RingHom.id R) n X

/-- Convert an `n × n` two-argument matrix `M : Fin n → Fin n → α` to a flattened vector. -/
def flatMat {α : Type} {n : Nat} (M : Fin n → Fin n → α) (idx : Fin (n * n)) : α :=
  M (matRow n idx) (matCol n idx)

/-- `flatMat M` evaluated at `matEntryIdx n i j` equals `M i j`. -/
@[simp] theorem flatMat_matEntryIdx {α : Type} {n : Nat} (M : Fin n → Fin n → α) (i j : Fin n) :
    flatMat M (matEntryIdx n i j) = M i j := by
  simp only [flatMat, matRow_matEntryIdx, matCol_matEntryIdx]

/-- Permanent of a `Fin n → Fin n → R` matrix `M`, defined directly via `permanentFamily R`. -/
def permMat {R : Type} [CommRing R] (n : Nat) (M : Fin n → Fin n → R) : R :=
  permEval n (flatMat M)

/-- The `0 × 0` permanent is `1` in every commutative `R`-algebra. -/
@[simp] theorem permanentFamily_zero {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (X : Fin 0 → S) :
    (permanentFamily R).evalHom ι 0 X = 1 := by
  have hperm : allPermFns 0 = [fun i => i.elim0] := by
    unfold allPermFns allFinFns isSurjBool
    rfl
  dsimp only [permanentFamily]
  rw [hperm]
  simp only [List.finRange_zero, List.map_nil, List.prod_nil, List.map_singleton, List.sum_singleton]

/-- The `1 × 1` permanent equals its single matrix entry `X 0`. -/
@[simp] theorem permanentFamily_one {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (X : Fin 1 → S) :
    (permanentFamily R).evalHom ι 1 X = X ⟨0, by decide⟩ := by
  have hperm : allPermFns 1 = [Fin.cases ⟨0, by decide⟩ (fun i => i.elim0)] := by
    unfold allPermFns allFinFns isSurjBool
    rfl
  dsimp only [permanentFamily]
  rw [hperm]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_singleton, Fin.cases_zero]
  rfl

/-- Inverse of `j.succAbove` on elements `y : Fin (n + 1)` distinct from `j`. -/
private def unSuccAbove {n : Nat} (j y : Fin (n + 1)) (h : y ≠ j) : Fin n :=
  if hlt : y.val < j.val then
    ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
  else
    ⟨y.val - 1, by
      have hne : y.val ≠ j.val := fun he => h (Fin.ext he)
      have hy : y.val < n + 1 := y.isLt
      omega⟩

/-- `j.succAbove (unSuccAbove j y h) = y` for every `y ≠ j`. -/
private theorem succAbove_unSuccAbove {n : Nat} (j y : Fin (n + 1)) (h : y ≠ j) :
    j.succAbove (unSuccAbove j y h) = y := by
  have hne : y.val ≠ j.val := fun he => h (Fin.ext he)
  ext
  unfold unSuccAbove Fin.succAbove
  by_cases hlt : y.val < j.val
  · simp only [hlt, ↓reduceDIte, Fin.lt_def, Fin.castSucc_mk, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte, Fin.lt_def, Fin.castSucc_mk]
    have hge : ¬ (y.val - 1 < j.val) := by omega
    simp only [hge, ↓reduceIte, Fin.val_succ]
    omega

/-- Embed `(j : Fin (n + 1), τ : Fin n → Fin n)` as `Fin.cases j (fun i => j.succAbove (τ i))`. -/
private def expandPerm {n : Nat} (j : Fin (n + 1)) (τ : Fin n → Fin n) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.cases j (fun i => j.succAbove (τ i))

/-- `expandPerm j τ` is bijective whenever `τ` is bijective. -/
private theorem expandPerm_bijective {n : Nat} (j : Fin (n + 1)) {τ : Fin n → Fin n}
    (hτ : Function.Bijective τ) : Function.Bijective (expandPerm j τ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro a b
  refine Fin.cases ?_ (fun i₁ => ?_) a
  · refine Fin.cases (fun _ => rfl) (fun i₂ h => ?_) b
    dsimp only [expandPerm, Fin.cases_zero, Fin.cases_succ] at h
    exact absurd h.symm (Fin.succAbove_ne j (τ i₂))
  · refine Fin.cases (fun h => ?_) (fun i₂ h => ?_) b
    · dsimp only [expandPerm, Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h (Fin.succAbove_ne j (τ i₁))
    · dsimp only [expandPerm, Fin.cases_succ] at h
      exact congrArg Fin.succ (hτ.1 (Fin.succAbove_right_injective h))

/-- Explicit Laplace enumeration of all `(n + 1)!` permutations grouped by `j = σ 0`. -/
private def laplacePermList (n : Nat) : List (Fin (n + 1) → Fin (n + 1)) :=
  (List.finRange (n + 1)).flatMap fun j => (allPermFns n).map (expandPerm j)

/-- `laplacePermList n` is a permutation of `allPermFns (n + 1)`. -/
private theorem laplacePermList_perm_allPermFns (n : Nat) :
    List.Perm (allPermFns (n + 1)) (laplacePermList n) := by
  have hnodup_all := (mem_allPermFns_iff_bijective (fun x : Fin (n + 1) => x)).2
  have hnodup_lap : (laplacePermList n).Nodup := by
    unfold laplacePermList
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · have hnd_n : (allPermFns n).Nodup := by
        cases n with
        | zero => unfold allPermFns allFinFns isSurjBool; decide
        | succ k => exact (mem_allPermFns_iff_bijective (fun x : Fin (k + 1) => x)).2
      refine hnd_n.map fun τ₁ τ₂ h => ?_
      funext i
      have hi := congrFun h i.succ
      dsimp only [expandPerm, Fin.cases_succ] at hi
      exact Fin.succAbove_right_injective hi
    · refine (List.nodup_finRange (n + 1)).pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro σ h1 h2
      obtain ⟨τ₁, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨τ₂, _, heq⟩ := List.mem_map.mp h2
      have h0 := congrFun heq 0
      dsimp only [expandPerm, Fin.cases_zero] at h0
      exact hne h0.symm
  rw [List.perm_ext_iff_of_nodup hnodup_all hnodup_lap]
  intro σ
  rw [(mem_allPermFns_iff_bijective σ).1]
  unfold laplacePermList
  rw [List.mem_flatMap]
  constructor
  · intro hbij
    let j := σ 0
    let τ : Fin n → Fin n := fun i =>
      unSuccAbove j (σ i.succ) (fun heq => Fin.succ_ne_zero i (hbij.1 heq))
    have hτ_inj : Function.Injective τ := by
      intro i₁ i₂ h
      have hs : j.succAbove (τ i₁) = j.succAbove (τ i₂) := congrArg j.succAbove h
      dsimp only [τ] at hs
      rw [succAbove_unSuccAbove, succAbove_unSuccAbove] at hs
      exact Fin.succ_injective _ (hbij.1 hs)
    have hτ_bij : Function.Bijective τ :=
      (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩
    refine ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨τ, (mem_allPermFns_iff_bijective τ).1.mpr hτ_bij, ?_⟩⟩
    funext k
    refine Fin.cases rfl (fun i => ?_) k
    dsimp only [expandPerm, Fin.cases_succ, τ]
    exact succAbove_unSuccAbove j (σ i.succ) _
  · rintro ⟨j, _, hmem⟩
    obtain ⟨τ, hτ_mem, rfl⟩ := List.mem_map.mp hmem
    exact expandPerm_bijective j ((mem_allPermFns_iff_bijective τ).1.mp hτ_mem)

/-- Sum over `flatMap` in a commutative ring equals the iterated sum of mapped inner lists. -/
private theorem sum_map_flatMap {S : Type} [CommRing S] {α β : Type}
    (xs : List α) (g : α → List β) (f : β → S) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

/-- Distributivity of left multiplication across `List.sum`. -/
private theorem mul_list_sum {S : Type} [CommRing S] {α : Type}
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- **Laplace Row-0 Self-Reducibility of the Permanent (`permanentFamily_succ_laplace`):**
For every `n : Nat`, commutative `R`-algebra `(S, ι)`, and `(n + 1) × (n + 1)` matrix `X`:
`Perm_{n+1}(X) = ∑_{j < n + 1} X_{0, j} · Perm_n(minorMatrix n j X)`. -/
theorem permanentFamily_succ_laplace {R S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) (n : Nat) (X : Fin ((n + 1) * (n + 1)) → S) :
    (permanentFamily R).evalHom ι (n + 1) X =
      ((List.finRange (n + 1)).map fun j =>
        X (matEntryIdx (n + 1) 0 j) *
          (permanentFamily R).evalHom ι n (minorMatrix n j X)).sum := by
  dsimp only [permanentFamily]
  let term : (Fin (n + 1) → Fin (n + 1)) → S := fun σ =>
    ((List.finRange (n + 1)).map fun i => X (matEntryIdx (n + 1) i (σ i))).prod
  have hperm := ((laplacePermList_perm_allPermFns n).map term).sum_eq
  change ((allPermFns (n + 1)).map term).sum = _
  rw [hperm]
  unfold laplacePermList
  rw [sum_map_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [List.map_map, mul_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro τ _
  dsimp only [Function.comp_def, term]
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  dsimp only [expandPerm, Fin.cases_zero]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  dsimp only [Function.comp_def, Fin.cases_succ]
  rw [minorMatrix_matEntryIdx]

/-- Equivalence between `permMat n M` (`permanentFamily R` on `flatMat M`) and Mathlib's
`∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)`. -/
theorem permMat_eq_sum_perm {R : Type} [CommRing R] (n : Nat) (M : Fin n → Fin n → R) :
    permMat n M = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  unfold permMat permEval permanentFamily
  dsimp only
  have hnd : (allPermFns n).Nodup := by
    cases n with
    | zero => unfold allPermFns allFinFns isSurjBool; decide
    | succ k => exact (mem_allPermFns_iff_bijective (fun x : Fin (k + 1) => x)).2
  rw [← List.sum_toFinset _ hnd]
  let toFunHom : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
    ⟨fun e => (e : Fin n → Fin n), fun e₁ e₂ h => Equiv.ext (congrFun h)⟩
  have hset : (allPermFns n).toFinset = Finset.univ.map toFunHom := by
    ext f
    rw [List.mem_toFinset, (mem_allPermFns_iff_bijective f).1, Finset.mem_map]
    constructor
    · intro hbij
      exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    · rintro ⟨e, _, rfl⟩
      exact e.bijective
  rw [hset, Finset.sum_map]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrange : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [← List.prod_toFinset _ (List.nodup_finRange n), hrange]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact flatMat_matEntryIdx M i (σ i)

/-! ### Explicit `PIT` Identity-Check Circuits for Permanent Self-Reducibility -/

/-- Local wire-offset helper routing out-of-range references safely to seeded zero wire `0`. -/
def remapWireAt (off idx w : Nat) : Nat :=
  if w < idx then off + w else 0

/-- Translate a `k`-variable gate list onto an `n`-variable `AlgBuilder` starting at `off`,
substituting variable `v` by ambient input variable `varMap v`. -/
def mapVarShiftGates {R : Type} {k n : Nat} (varMap : Fin k → Fin n) (off : Nat) :
    Nat → List (AlgGate R k) → List (AlgGate R n)
  | _, [] => []
  | idx, g :: gs =>
      let g' : AlgGate R n := match g with
        | .const c => .const c
        | .var v => .var (varMap v)
        | .add i j => .add (remapWireAt off idx i) (remapWireAt off idx j)
        | .mul i j => .mul (remapWireAt off idx i) (remapWireAt off idx j)
      g' :: mapVarShiftGates varMap off (idx + 1) gs

/-- Embed `C : AlgCircuit R k` onto seeded builder `b : AlgBuilder R n` via variable map
`varMap : Fin k → Fin n`, preserving constant gates and syntactic formal degree. -/
def embedRevarCircuit {R : Type} {k n : Nat} (b : AlgBuilder R n)
    (C : AlgCircuit R k) (varMap : Fin k → Fin n) : AlgBuilder R n × Nat :=
  let off := b.gates.length
  let outW := if C.out < C.gates.length then off + C.out else 0
  ({ gates := b.gates ++ mapVarShiftGates varMap off 0 C.gates }, outW)

/-- Length of `mapVarShiftGates` equals the source gate list length. -/
private theorem mapVarShiftGates_length {R : Type} {k n : Nat} (varMap : Fin k → Fin n)
    (off idx : Nat) (gs : List (AlgGate R k)) :
    (mapVarShiftGates varMap off idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => rfl
  | cons _ gs ih => simp only [mapVarShiftGates, List.length_cons, ih]

/-- Every constant gate in `mapVarShiftGates` already appeared in `gs`. -/
private theorem mapVarShiftGates_consts {R : Type} {k n : Nat} (varMap : Fin k → Fin n)
    (off idx : Nat) (gs : List (AlgGate R k)) (c : R)
    (hc : AlgGate.const c ∈ mapVarShiftGates varMap off idx gs) :
    AlgGate.const c ∈ gs := by
  induction gs generalizing idx with
  | nil => nomatch hc
  | cons g gs ih =>
      simp only [mapVarShiftGates, List.mem_cons] at hc
      rcases hc with heq | htl
      · cases g with
        | const c' =>
            simp only [AlgGate.const.injEq] at heq
            subst heq; exact List.mem_cons_self
        | var _ | add _ _ | mul _ _ => nomatch heq
      · exact List.mem_cons_of_mem _ (ih (idx + 1) htl)

/-- Appending gates in `evalAlgGates` composes evaluation states sequentially. -/
private theorem evalAlgGates_append_local {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) (gs₁ gs₂ : List (AlgGate R n)) :
    evalAlgGates constMap varMap vals (gs₁ ++ gs₂) =
      evalAlgGates constMap varMap (evalAlgGates constMap varMap vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih (vals ++ [evalAlgGate constMap varMap vals g])

/-- `evalAlgGates` increases state length by `gs.length`. -/
private theorem evalAlgGates_len_local {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) (gs : List (AlgGate R n)) :
    (evalAlgGates constMap varMap vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalAlgGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `evalGateDegs` append composition. -/
private theorem evalGateDegs_append_local {R : Type} {n : Nat}
    (degs : List Nat) (gs₁ gs₂ : List (AlgGate R n)) :
    evalGateDegs degs (gs₁ ++ gs₂) = evalGateDegs (evalGateDegs degs gs₁) gs₂ := by
  induction gs₁ generalizing degs with
  | nil => rfl
  | cons g gs₁ ih => exact ih (degs ++ [evalGateDeg degs g])

/-- `evalGateDegs` length formula. -/
private theorem evalGateDegs_len_local {R : Type} {n : Nat}
    (degs : List Nat) (gs : List (AlgGate R n)) :
    (evalGateDegs degs gs).length = degs.length + gs.length := by
  induction gs generalizing degs with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalGateDegs, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Evaluation invariant for `mapVarShiftGates`. -/
private theorem mapVarShiftGates_eval {R S : Type} [CommRing R] [CommRing S] {k n : Nat}
    (ι : R →+* S) (x : Fin n → S) (varMap : Fin k → Fin n)
    (prefixVals localVals : List S)
    (h1 : 1 ≤ prefixVals.length) (h0 : prefixVals.getD 0 0 = 0)
    (gs : List (AlgGate R k)) :
    evalAlgGates ι x (prefixVals ++ localVals)
        (mapVarShiftGates varMap prefixVals.length localVals.length gs) =
      prefixVals ++ evalAlgGates ι (fun v => x (varMap v)) localVals gs := by
  induction gs generalizing localVals with
  | nil => rfl
  | cons g gs ih =>
      have hwire : ∀ w : Nat, (prefixVals ++ localVals).getD
          (remapWireAt prefixVals.length localVals.length w) 0 = localVals.getD w 0 := fun w => by
        unfold remapWireAt
        by_cases hw : w < localVals.length
        · simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right prefixVals.length w),
            Nat.add_sub_cancel_left]
        · have hge : localVals.length ≤ w := by omega
          simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_left h1, List.getElem?_eq_none hge, Option.getD_none]
          simpa only [List.getD_eq_getElem?_getD] using h0
      have hgate : evalAlgGate ι x (prefixVals ++ localVals)
          (match g with
           | .const c => .const c
           | .var v => .var (varMap v)
           | .add i j => .add (remapWireAt prefixVals.length localVals.length i)
               (remapWireAt prefixVals.length localVals.length j)
           | .mul i j => .mul (remapWireAt prefixVals.length localVals.length i)
               (remapWireAt prefixVals.length localVals.length j)) =
          evalAlgGate ι (fun v => x (varMap v)) localVals g := by
        cases g with
        | const _ => rfl
        | var _ => rfl
        | add i j => dsimp only [evalAlgGate]; rw [hwire i, hwire j]
        | mul i j => dsimp only [evalAlgGate]; rw [hwire i, hwire j]
      dsimp only [mapVarShiftGates, evalAlgGates]
      rw [hgate, List.append_assoc]
      have hlen : localVals.length + 1 =
          (localVals ++ [evalAlgGate ι (fun v => x (varMap v)) localVals g]).length := by
        rw [List.length_append, List.length_singleton]
      rw [hlen]
      exact ih (localVals ++ [evalAlgGate ι (fun v => x (varMap v)) localVals g])

/-- Degree invariant for `mapVarShiftGates`: preserves exact formal gate degrees. -/
private theorem mapVarShiftGates_deg {R : Type} {k n : Nat} (varMap : Fin k → Fin n)
    (prefixDegs localDegs : List Nat)
    (h1 : 1 ≤ prefixDegs.length) (h0 : prefixDegs.getD 0 0 = 0)
    (gs : List (AlgGate R k)) :
    evalGateDegs (prefixDegs ++ localDegs)
        (mapVarShiftGates varMap prefixDegs.length localDegs.length gs) =
      prefixDegs ++ evalGateDegs localDegs gs := by
  induction gs generalizing localDegs with
  | nil => rfl
  | cons g gs ih =>
      have hwire : ∀ w : Nat, (prefixDegs ++ localDegs).getD
          (remapWireAt prefixDegs.length localDegs.length w) 0 = localDegs.getD w 0 := fun w => by
        unfold remapWireAt
        by_cases hw : w < localDegs.length
        · simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right prefixDegs.length w),
            Nat.add_sub_cancel_left]
        · have hge : localDegs.length ≤ w := by omega
          simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_left h1, List.getElem?_eq_none hge, Option.getD_none]
          simpa only [List.getD_eq_getElem?_getD] using h0
      have hgate : evalGateDeg (prefixDegs ++ localDegs)
          (match g with
           | .const c => .const c
           | .var v => .var (varMap v)
           | .add i j => .add (remapWireAt prefixDegs.length localDegs.length i)
               (remapWireAt prefixDegs.length localDegs.length j)
           | .mul i j => .mul (remapWireAt prefixDegs.length localDegs.length i)
               (remapWireAt prefixDegs.length localDegs.length j)) =
          evalGateDeg localDegs g := by
        cases g with
        | const _ => rfl
        | var _ => rfl
        | add i j => dsimp only [evalGateDeg]; rw [hwire i, hwire j]
        | mul i j => dsimp only [evalGateDeg]; rw [hwire i, hwire j]
      dsimp only [mapVarShiftGates, evalGateDegs]
      rw [hgate, List.append_assoc]
      have hlen : localDegs.length + 1 = (localDegs ++ [evalGateDeg localDegs g]).length := by
        rw [List.length_append, List.length_singleton]
      rw [hlen]
      exact ih (localDegs ++ [evalGateDeg localDegs g])

/-- Specification of `embedRevarCircuit`: exact evaluation, formal degree, gate count, and
constant-gate preservation. -/
theorem embedRevarCircuit_spec {R S : Type} [CommRing R] [CommRing S] {k n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (C : AlgCircuit R k) (varMap : Fin k → Fin n)
    (ι : R →+* S) (x : Fin n → S) :
    let res := embedRevarCircuit b C varMap
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + C.numGates ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 = C.evalHom ι (fun v => x (varMap v)) ∧
    res.1.wireDeg res.2 ≤ C.formalDegree ∧
    (∀ c : R, AlgGate.const c ∈ res.1.gates → AlgGate.const c ∈ b.gates ∨ AlgGate.const c ∈ C.gates) := by
  have hb := hs.base_wires ι x
  let pVals := evalAlgGates ι x [] b.gates
  have hpLen : pVals.length = b.gates.length := by
    rw [evalAlgGates_len_local, List.length_nil, Nat.zero_add]
  have hp1 : 1 ≤ pVals.length := by omega
  have hp0 : pVals.getD 0 0 = 0 := hb.2.1
  let pDegs := evalGateDegs [] b.gates
  have hdLen : pDegs.length = b.gates.length := by
    rw [evalGateDegs_len_local, List.length_nil, Nat.zero_add]
  have hd1 : 1 ≤ pDegs.length := by omega
  have hd0 : pDegs.getD 0 0 = 0 := hb.2.2.2.2.1
  dsimp only [embedRevarCircuit]
  refine ⟨⟨mapVarShiftGates varMap b.gates.length 0 C.gates, rfl⟩,
    by rw [List.length_append, mapVarShiftGates_length]; rfl, ?_, ?_, ?_, ?_⟩
  · split_ifs with hout <;> (rw [List.length_append, mapVarShiftGates_length]; omega)
  · unfold AlgBuilder.evalWire AlgCircuit.evalHom
    dsimp only
    rw [evalAlgGates_append_local]
    change (evalAlgGates ι x pVals
      (mapVarShiftGates varMap b.gates.length ([] : List S).length C.gates)).getD _ 0 = _
    rw [← hpLen]
    have hev := mapVarShiftGates_eval ι x varMap pVals [] hp1 hp0 C.gates
    simp only [List.append_nil] at hev
    rw [hev, hpLen]
    split_ifs with hout
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpLen]; omega),
        hpLen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    · have hge : (evalAlgGates ι (fun v => x (varMap v)) [] C.gates).length ≤ C.out := by
        rw [evalAlgGates_len_local, List.length_nil, Nat.zero_add]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp1, ← List.getD_eq_getElem?_getD,
        hp0, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
  · unfold AlgBuilder.wireDeg AlgCircuit.formalDegree
    dsimp only
    rw [evalGateDegs_append_local]
    change (evalGateDegs pDegs
      (mapVarShiftGates varMap b.gates.length ([] : List Nat).length C.gates)).getD _ 0 ≤ _
    rw [← hdLen]
    have hdg := mapVarShiftGates_deg varMap pDegs [] hd1 hd0 C.gates
    simp only [List.append_nil] at hdg
    rw [hdg, hdLen]
    split_ifs with hout
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hdLen]; omega),
        hdLen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hd1,
        ← List.getD_eq_getElem?_getD, hd0]
      exact Nat.zero_le _
  · intro c hc
    rcases List.mem_append.mp hc with hm | hm
    · exact Or.inl hm
    · exact Or.inr (mapVarShiftGates_consts varMap b.gates.length 0 C.gates c hm)

/-- Base permanent identity-check circuit `C_1([x]) - x` over `R`. -/
def permBaseDiff {R : Type} [CommRing R] (C₁ : AlgCircuit R 1) : AlgCircuit R 1 :=
  let b₀ := AlgBuilder.init R 1
  let sX := b₀.emitVar ⟨0, by decide⟩
  let sC := embedRevarCircuit sX.1 C₁ id
  let sD := sC.1.emitSub sC.2 sX.2
  sD.1.toCircuit sD.2

/-- Specification of `permBaseDiff`: size `≤ C₁.size + 6`, formal degree `≤ max C₁.formalDegree 1`,
preserves unit constants over `ℤ`, and computes `C₁(X) - X_{0,0}`. -/
theorem permBaseDiff_spec {R : Type} [CommRing R] (C₁ : AlgCircuit R 1) :
    (permBaseDiff C₁).size ≤ C₁.size + 6 ∧
    (permBaseDiff C₁).formalDegree ≤ max C₁.formalDegree 1 ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin 1 → S),
      (permBaseDiff C₁).evalHom ι X =
        C₁.evalHom ι X - (permanentFamily R).evalHom ι 1 X) ∧
    ((permBaseDiff C₁).IsZeroPoly ↔ C₁.ComputesAt (permanentFamily R) 1) := by
  have hinit := AlgBuilder.init_seeded R 1
  have hall : ∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin 1 → S),
      (permBaseDiff C₁).size ≤ C₁.size + 6 ∧
      (permBaseDiff C₁).formalDegree ≤ max C₁.formalDegree 1 ∧
      (permBaseDiff C₁).evalHom ι X = C₁.evalHom ι X - X ⟨0, by decide⟩ := by
    intro S _ ι X
    let b₀ := AlgBuilder.init R 1
    have hX := b₀.emitVar_spec ⟨0, by decide⟩ ι X
    have hsX : (b₀.emitVar ⟨0, by decide⟩).1.Seeded := hinit.1.mono hX.1
    have hC := embedRevarCircuit_spec hsX C₁ id ι X
    have hsC : (embedRevarCircuit (b₀.emitVar ⟨0, by decide⟩).1 C₁ id).1.Seeded := hsX.mono hC.1
    have hD := AlgBuilder.emitSub_spec hsC hC.2.2.1 (b₀.emitVar ⟨0, by decide⟩).2 ι X
    unfold permBaseDiff
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold AlgCircuit.size AlgCircuit.numGates AlgBuilder.toCircuit at *
      dsimp only at *
      rw [hD.2.1, hC.2.1, hX.2.1, hinit.2]
      omega
    · rw [AlgBuilder.formalDegree_toCircuit, hD.2.2.2.2, hC.1.wireDeg_eq hX.2.2.1, hX.2.2.2.2]
      exact Nat.max_le.mpr ⟨Nat.le_trans hC.2.2.2.2.1 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    · rw [AlgBuilder.evalHom_toCircuit, hD.2.2.2.1, hC.2.2.2.1, hC.1.evalWire_eq hX.2.2.1,
        hX.2.2.2.1]
      rfl
  have hR := hall (RingHom.id R) (fun _ => 0)
  refine ⟨hR.1, hR.2.1, fun ι X => ?_, ?_⟩
  · rw [(hall ι X).2.2, permanentFamily_one]
  · constructor
    · intro hz S _ ι X
      have h0 : (permBaseDiff C₁).evalHom ι (X : Fin 1 → S) = 0 := hz ι X
      rw [(hall ι X).2.2, sub_eq_zero] at h0
      exact h0.trans (permanentFamily_one ι X).symm
    · intro hc S _ ι X
      have hcX : C₁.evalHom ι X = (permanentFamily R).evalHom ι 1 X := hc ι X
      rw [(hall ι X).2.2, hcX, permanentFamily_one, sub_self]

/-- `permBaseDiff` preserves `HasUnitConstGates` over `ℤ`. -/
theorem permBaseDiff_unitConst (C₁ : AlgCircuit ℤ 1) (hu : HasUnitConstGates C₁) :
    HasUnitConstGates (permBaseDiff C₁) := by
  have hinit := AlgBuilder.init_seeded ℤ 1
  let b₀ := AlgBuilder.init ℤ 1
  have hX := b₀.emitVar_spec ⟨0, by decide⟩ (RingHom.id ℤ) (fun _ => 0)
  have hsX : (b₀.emitVar ⟨0, by decide⟩).1.Seeded := hinit.1.mono hX.1
  have hC := embedRevarCircuit_spec hsX C₁ id (RingHom.id ℤ) (fun _ => 0)
  intro c hc
  unfold permBaseDiff AlgBuilder.toCircuit AlgBuilder.emitSub AlgBuilder.emitNeg
    AlgBuilder.emitAdd AlgBuilder.push at hc
  dsimp only at hc
  rcases List.mem_append.mp hc with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · rcases hC.2.2.2.2.2 c h2 with h3 | h3
      · dsimp only [b₀, AlgBuilder.emitVar, AlgBuilder.push, AlgBuilder.init] at h3
        rcases List.mem_append.mp h3 with h4 | h4
        · simp only [List.mem_cons, List.not_mem_nil, or_false, AlgGate.const.injEq] at h4
          rcases h4 with rfl | rfl | rfl <;> omega
        · simp at h4
      · exact hu c h3
    · simp at h2
  · simp at h1

/-- Accumulate `∑_{j < k} X_{0, j} · Cn(minorMatrix n j X)` on an `AlgBuilder`. -/
def emitCofactorSum {R : Type} [CommRing R] (n : Nat) (Cn : AlgCircuit R (n * n)) :
    Nat → AlgBuilder R ((n + 1) * (n + 1)) → AlgBuilder R ((n + 1) * (n + 1)) × Nat
  | 0, b => (b, 0)
  | k + 1, b =>
      let prev := emitCofactorSum n Cn k b
      if hk : k < n + 1 then
        let j : Fin (n + 1) := ⟨k, hk⟩
        let sX := prev.1.emitVar (matEntryIdx (n + 1) 0 j)
        let sM := embedRevarCircuit sX.1 Cn (minorEntryIdx n j)
        let sP := sM.1.emitMul sX.2 sM.2
        sP.1.emitAdd prev.2 sP.2
      else
        prev

/-- Specification of `emitCofactorSum` for `k ≤ n + 1`. -/
private theorem emitCofactorSum_spec {R S : Type} [CommRing R] [CommRing S] (n : Nat)
    (Cn : AlgCircuit R (n * n)) (ι : R →+* S) (X : Fin ((n + 1) * (n + 1)) → S) :
    ∀ (k : Nat), k ≤ n + 1 → ∀ (b : AlgBuilder R ((n + 1) * (n + 1))), b.Seeded →
      let res := emitCofactorSum n Cn k b
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + k * (Cn.numGates + 3) ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι X res.2 =
        ((((List.finRange (n + 1)).take k).map fun j =>
          X (matEntryIdx (n + 1) 0 j) *
            Cn.evalHom ι (minorMatrix n j X)).sum) ∧
      res.1.wireDeg res.2 ≤ Cn.formalDegree + 1 ∧
      (∀ c : R, AlgGate.const c ∈ res.1.gates →
        AlgGate.const c ∈ b.gates ∨ AlgGate.const c ∈ Cn.gates)
  | 0, _, b, hs => by
      have hb := hs.base_wires ι X
      dsimp only [emitCofactorSum]
      exact ⟨AlgBuilder.IsPrefix.refl b, by omega, by omega, by simp [hb.2.1],
        by rw [hb.2.2.2.2.1]; exact Nat.zero_le _, fun _ hc => Or.inl hc⟩
  | k + 1, hk_le, b, hs => by
      have hk : k < n + 1 := Nat.lt_of_succ_le hk_le
      have hih := emitCofactorSum_spec n Cn ι X k (Nat.le_of_lt hk) b hs
      set prev := emitCofactorSum n Cn k b
      have hsprev : prev.1.Seeded := hs.mono hih.1
      let j : Fin (n + 1) := ⟨k, hk⟩
      have hX := prev.1.emitVar_spec (matEntryIdx (n + 1) 0 j) ι X
      have hsX : (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1.Seeded := hsprev.mono hX.1
      have hM := embedRevarCircuit_spec hsX Cn (minorEntryIdx n j) ι X
      have hsM : (embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
          Cn (minorEntryIdx n j)).1.Seeded := hsX.mono hM.1
      have hP := (embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
          Cn (minorEntryIdx n j)).1.emitMul_spec
          (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).2
          (embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
            Cn (minorEntryIdx n j)).2 ι X
      let bAfterP := ((embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
          Cn (minorEntryIdx n j)).1.emitMul
          (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).2
          (embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
            Cn (minorEntryIdx n j)).2)
      have hA := bAfterP.1.emitAdd_spec prev.2 bAfterP.2 ι X
      have hpre12 : prev.1.IsPrefix bAfterP.1 := hX.1.trans (hM.1.trans hP.1)
      have hdef : emitCofactorSum n Cn (k + 1) b = bAfterP.1.emitAdd prev.2 bAfterP.2 := by
        simp only [emitCofactorSum, hk, ↓reduceDIte]; rfl
      change b.IsPrefix (emitCofactorSum n Cn (k + 1) b).1 ∧
        (emitCofactorSum n Cn (k + 1) b).1.gates.length =
          b.gates.length + (k + 1) * (Cn.numGates + 3) ∧
        (emitCofactorSum n Cn (k + 1) b).2 < (emitCofactorSum n Cn (k + 1) b).1.gates.length ∧
        (emitCofactorSum n Cn (k + 1) b).1.evalWire ι X (emitCofactorSum n Cn (k + 1) b).2 = _ ∧
        (emitCofactorSum n Cn (k + 1) b).1.wireDeg (emitCofactorSum n Cn (k + 1) b).2 ≤
          Cn.formalDegree + 1 ∧ _
      rw [hdef]
      refine ⟨hih.1.trans (hpre12.trans hA.1), ?_, hA.2.2.1, ?_, ?_, ?_⟩
      · calc (bAfterP.1.emitAdd prev.2 bAfterP.2).1.gates.length
            = bAfterP.1.gates.length + 1 := hA.2.1
          _ = (embedRevarCircuit (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1
                Cn (minorEntryIdx n j)).1.gates.length + 1 + 1 := by
              dsimp only [bAfterP]; rw [hP.2.1]
          _ = (prev.1.emitVar (matEntryIdx (n + 1) 0 j)).1.gates.length +
                Cn.numGates + 1 + 1 := by rw [hM.2.1]
          _ = prev.1.gates.length + 1 + Cn.numGates + 1 + 1 := by rw [hX.2.1]
          _ = b.gates.length + k * (Cn.numGates + 3) + 1 + Cn.numGates + 1 + 1 := by rw [hih.2.1]
          _ = b.gates.length + (k + 1) * (Cn.numGates + 3) := by ring
      · rw [hA.2.2.2.1, hpre12.evalWire_eq hih.2.2.1]
        dsimp only [bAfterP]
        rw [hP.2.2.2.1, hM.1.evalWire_eq hX.2.2.1, hX.2.2.2.1, hM.2.2.2.1, hih.2.2.2.1]
        have hk_fr : k < (List.finRange (n + 1)).length := by simp [hk]
        rw [List.take_add_one, List.getElem?_eq_getElem hk_fr, Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getElem_finRange]
        rfl
      · rw [hA.2.2.2.2, hpre12.wireDeg_eq hih.2.2.1]
        dsimp only [bAfterP]
        rw [hP.2.2.2.2, hM.1.wireDeg_eq hX.2.2.1, hX.2.2.2.2]
        have hdM := hM.2.2.2.2.1
        have hdPrev := hih.2.2.2.2.1
        omega
      · intro c hc
        dsimp only [bAfterP, AlgBuilder.emitAdd, AlgBuilder.emitMul, AlgBuilder.push] at hc
        rcases List.mem_append.mp hc with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · rcases hM.2.2.2.2.2 c h2 with h3 | h3
            · dsimp only [AlgBuilder.emitVar, AlgBuilder.push] at h3
              rcases List.mem_append.mp h3 with h4 | h4
              · exact hih.2.2.2.2.2 c h4
              · simp at h4
            · exact Or.inr h3
          · simp at h2
        · simp at h1

/-- Inductive Laplace permanent identity-check circuit
`C_{n+1}(X) - ∑_{j < n+1} X_{0, j} · C_n(minorMatrix n j X)` over `R`. -/
def permStepDiff {R : Type} [CommRing R] (n : Nat)
    (Cn : AlgCircuit R (n * n)) (Csucc : AlgCircuit R ((n + 1) * (n + 1))) :
    AlgCircuit R ((n + 1) * (n + 1)) :=
  let b₀ := AlgBuilder.init R ((n + 1) * (n + 1))
  let sLhs := embedRevarCircuit b₀ Csucc id
  let sRhs := emitCofactorSum n Cn (n + 1) sLhs.1
  let sDiff := sRhs.1.emitSub sLhs.2 sRhs.2
  sDiff.1.toCircuit sDiff.2

/-- Specification of `permStepDiff`: polynomial size `≤ Csucc.size + (n + 1) * (Cn.size + 2) + 5`,
degree `≤ max Csucc.formalDegree (Cn.formalDegree + 1)`, and exact Laplace residual semantics. -/
theorem permStepDiff_spec {R : Type} [CommRing R] (n : Nat)
    (Cn : AlgCircuit R (n * n)) (Csucc : AlgCircuit R ((n + 1) * (n + 1))) :
    (permStepDiff n Cn Csucc).size ≤ Csucc.size + (n + 1) * (Cn.size + 2) + 5 ∧
    (permStepDiff n Cn Csucc).formalDegree ≤ max Csucc.formalDegree (Cn.formalDegree + 1) ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin ((n + 1) * (n + 1)) → S),
      (permStepDiff n Cn Csucc).evalHom ι X =
        Csucc.evalHom ι X -
          ((List.finRange (n + 1)).map fun j =>
            X (matEntryIdx (n + 1) 0 j) * Cn.evalHom ι (minorMatrix n j X)).sum := by
  have hinit := AlgBuilder.init_seeded R ((n + 1) * (n + 1))
  have hall : ∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin ((n + 1) * (n + 1)) → S),
      (permStepDiff n Cn Csucc).size ≤ Csucc.size + (n + 1) * (Cn.size + 2) + 5 ∧
      (permStepDiff n Cn Csucc).formalDegree ≤ max Csucc.formalDegree (Cn.formalDegree + 1) ∧
      (permStepDiff n Cn Csucc).evalHom ι X =
        Csucc.evalHom ι X -
          ((List.finRange (n + 1)).map fun j =>
            X (matEntryIdx (n + 1) 0 j) * Cn.evalHom ι (minorMatrix n j X)).sum := by
    intro S _ ι X
    let b₀ := AlgBuilder.init R ((n + 1) * (n + 1))
    have hL := embedRevarCircuit_spec hinit.1 Csucc id ι X
    have hsL : (embedRevarCircuit b₀ Csucc id).1.Seeded := hinit.1.mono hL.1
    have hR := emitCofactorSum_spec n Cn ι X (n + 1) (Nat.le_refl _)
      (embedRevarCircuit b₀ Csucc id).1 hsL
    have hsR : (emitCofactorSum n Cn (n + 1) (embedRevarCircuit b₀ Csucc id).1).1.Seeded :=
      hsL.mono hR.1
    have hD := AlgBuilder.emitSub_spec hsR (Nat.lt_of_lt_of_le hL.2.2.1 hR.1.length_le)
      (emitCofactorSum n Cn (n + 1) (embedRevarCircuit b₀ Csucc id).1).2 ι X
    unfold permStepDiff
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold AlgCircuit.size AlgCircuit.numGates AlgBuilder.toCircuit at *
      dsimp only [b₀] at *
      calc ((emitCofactorSum n Cn (n + 1)
              (embedRevarCircuit (AlgBuilder.init R ((n + 1) * (n + 1))) Csucc id).1).1.emitSub
              (embedRevarCircuit (AlgBuilder.init R ((n + 1) * (n + 1))) Csucc id).2
              (emitCofactorSum n Cn (n + 1)
                (embedRevarCircuit (AlgBuilder.init R ((n + 1) * (n + 1))) Csucc id).1).2).1.gates.length + 1
          = (emitCofactorSum n Cn (n + 1)
              (embedRevarCircuit (AlgBuilder.init R ((n + 1) * (n + 1))) Csucc id).1).1.gates.length + 2 + 1 := by
            rw [hD.2.1]
        _ = (embedRevarCircuit (AlgBuilder.init R ((n + 1) * (n + 1))) Csucc id).1.gates.length +
              (n + 1) * (Cn.gates.length + 3) + 2 + 1 := by
            rw [hR.2.1]
        _ = 3 + Csucc.gates.length + (n + 1) * (Cn.gates.length + 3) + 2 + 1 := by
            rw [hL.2.1, hinit.2]
        _ ≤ (Csucc.gates.length + 1) + (n + 1) * ((Cn.gates.length + 1) + 2) + 5 := by
            have heq : 3 + Csucc.gates.length + (n + 1) * (Cn.gates.length + 3) + 2 + 1 =
                (Csucc.gates.length + 1) + (n + 1) * ((Cn.gates.length + 1) + 2) + 5 := by ring
            omega
    · rw [AlgBuilder.formalDegree_toCircuit, hD.2.2.2.2, hR.1.wireDeg_eq hL.2.2.1]
      exact Nat.max_le.mpr ⟨Nat.le_trans hL.2.2.2.2.1 (Nat.le_max_left _ _),
        Nat.le_trans hR.2.2.2.2.1 (Nat.le_max_right _ _)⟩
    · rw [AlgBuilder.evalHom_toCircuit, hD.2.2.2.1, hR.1.evalWire_eq hL.2.2.1,
        hL.2.2.2.1, hR.2.2.2.1]
      have htk : (List.finRange (n + 1)).take (n + 1) = List.finRange (n + 1) :=
        List.take_of_length_le (by simp)
      rw [htk]
      rfl
  have h0 := hall (RingHom.id R) (fun _ => 0)
  exact ⟨h0.1, h0.2.1, fun ι X => (hall ι X).2.2⟩

/-- `permStepDiff` preserves `HasUnitConstGates` over `ℤ`. -/
theorem permStepDiff_unitConst (n : Nat)
    (Cn : AlgCircuit ℤ (n * n)) (Csucc : AlgCircuit ℤ ((n + 1) * (n + 1)))
    (huN : HasUnitConstGates Cn) (huS : HasUnitConstGates Csucc) :
    HasUnitConstGates (permStepDiff n Cn Csucc) := by
  have hinit := AlgBuilder.init_seeded ℤ ((n + 1) * (n + 1))
  let b₀ := AlgBuilder.init ℤ ((n + 1) * (n + 1))
  have hL := embedRevarCircuit_spec hinit.1 Csucc id (RingHom.id ℤ) (fun _ => 0)
  have hsL : (embedRevarCircuit b₀ Csucc id).1.Seeded := hinit.1.mono hL.1
  have hR := emitCofactorSum_spec n Cn (RingHom.id ℤ) (fun _ => 0) (n + 1) (Nat.le_refl _)
    (embedRevarCircuit b₀ Csucc id).1 hsL
  intro c hc
  unfold permStepDiff AlgBuilder.toCircuit AlgBuilder.emitSub AlgBuilder.emitNeg
    AlgBuilder.emitAdd AlgBuilder.push at hc
  dsimp only at hc
  rcases List.mem_append.mp hc with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · rcases hR.2.2.2.2.2 c h2 with h3 | h3
      · rcases hL.2.2.2.2.2 c h3 with h4 | h4
        · simp only [AlgBuilder.init, List.mem_cons, List.not_mem_nil, or_false,
            AlgGate.const.injEq] at h4
          rcases h4 with rfl | rfl | rfl <;> omega
        · exact huS c h4
      · exact huN c h3
    · simp at h2
  · simp at h1

/-- **`PIT` Soundness & Completeness for Permanent Self-Reducibility (`pit_verifies_permanent_circuit`):**
For any candidate circuit sequence `C : (k : Nat) → AlgCircuit R (k * k)` and target dimension `N`:
`(permBaseDiff (C 1)).IsZeroPoly` and `∀ k, 1 ≤ k → k < N → (permStepDiff k (C k) (C (k + 1))).IsZeroPoly`
hold if and only if `(C k).ComputesAt (permanentFamily R) k` for every `1 ≤ k ≤ N` (when `1 ≤ N`). -/
theorem pit_verifies_permanent_circuit {R : Type} [CommRing R]
    (C : (k : Nat) → AlgCircuit R (k * k)) {N : Nat} (hN : 1 ≤ N) :
    ((permBaseDiff (C 1)).IsZeroPoly ∧
      ∀ k : Nat, 1 ≤ k → k < N → (permStepDiff k (C k) (C (k + 1))).IsZeroPoly) ↔
    (∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily R) k) := by
  constructor
  · rintro ⟨hbase, hstep⟩
    have hc1 : (C 1).ComputesAt (permanentFamily R) 1 :=
      (permBaseDiff_spec (C 1)).2.2.2.mp hbase
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => exact hc1
        | succ r =>
            have hm1 : 1 ≤ r + 1 := Nat.succ_pos r
            have hm_lt : r + 1 < N := Nat.lt_of_succ_le hkN
            have hprev : (C (r + 1)).ComputesAt (permanentFamily R) (r + 1) :=
              ih hm1 (Nat.le_of_lt hm_lt)
            have hz : (permStepDiff (r + 1) (C (r + 1)) (C (r + 2))).IsZeroPoly :=
              hstep (r + 1) hm1 hm_lt
            intro S _ ι X
            have h0 : (permStepDiff (r + 1) (C (r + 1)) (C (r + 2))).evalHom ι X = 0 := hz ι X
            have hsp := (permStepDiff_spec (r + 1) (C (r + 1)) (C (r + 2))).2.2 ι X
            rw [hsp, sub_eq_zero] at h0
            refine h0.trans ?_
            rw [permanentFamily_succ_laplace ι (r + 1) X]
            apply congrArg List.sum
            refine List.map_congr_left fun j _ => ?_
            have hpj : (C (r + 1)).evalHom ι (minorMatrix (r + 1) j X) =
                (permanentFamily R).evalHom ι (r + 1) (minorMatrix (r + 1) j X) :=
              hprev ι (minorMatrix (r + 1) j X)
            rw [hpj]
  · intro hall
    refine ⟨(permBaseDiff_spec (C 1)).2.2.2.mpr (hall 1 (Nat.le_refl 1) hN), ?_⟩
    intro k hk1 hk_lt S _ ι X
    have hk_succ : (C (k + 1)).evalHom ι X = (permanentFamily R).evalHom ι (k + 1) X :=
      hall (k + 1) (by omega) (by omega) ι X
    have hsp := (permStepDiff_spec k (C k) (C (k + 1))).2.2 ι X
    rw [hsp, hk_succ, permanentFamily_succ_laplace ι k X]
    have hsum :
        ((List.finRange (k + 1)).map fun j =>
          X (matEntryIdx (k + 1) 0 j) * (C k).evalHom ι (minorMatrix k j X)).sum =
        ((List.finRange (k + 1)).map fun j =>
          X (matEntryIdx (k + 1) 0 j) *
            (permanentFamily R).evalHom ι k (minorMatrix k j X)).sum := by
      apply congrArg List.sum
      refine List.map_congr_left fun j _ => ?_
      have hkj : (C k).evalHom ι (minorMatrix k j X) =
          (permanentFamily R).evalHom ι k (minorMatrix k j X) :=
        hall k hk1 (Nat.le_of_lt hk_lt) ι (minorMatrix k j X)
      rw [hkj]
    rw [hsum, sub_self]

/-- Boolean `WhiteBoxPIT` certificate checker testing `(C_1, …, C_N)` against Permanent
self-reducibility using `N` oracle queries. -/
def checkPermCircuitsWithPIT {R : Type} [CommRing R] (W : WhiteBoxPIT R)
    (C : (k : Nat) → AlgCircuit R (k * k)) (N : Nat) : Bool :=
  W.decideZero (permBaseDiff (C 1)) &&
    (List.range N).all fun k =>
      if 1 ≤ k then W.decideZero (permStepDiff k (C k) (C (k + 1))) else true

/-- Soundness and completeness of `checkPermCircuitsWithPIT` for `1 ≤ N`. -/
theorem checkPermCircuitsWithPIT_iff {R : Type} [CommRing R] (W : WhiteBoxPIT R)
    (C : (k : Nat) → AlgCircuit R (k * k)) {N : Nat} (hN : 1 ≤ N) :
    checkPermCircuitsWithPIT W C N = true ↔
      ∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily R) k := by
  rw [← pit_verifies_permanent_circuit C hN]
  unfold checkPermCircuitsWithPIT
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨fun ι X => ((W.sound_complete (permBaseDiff (C 1))).mp hb) ι X,
      fun k hk1 hkN S _ ι X => ?_⟩
    have hk := hs k hkN
    simp only [hk1, ↓reduceIte] at hk
    exact ((W.sound_complete (permStepDiff k (C k) (C (k + 1)))).mp hk) ι X
  · intro h
    have hb : (permBaseDiff (C 1)).IsZeroPoly := h.1
    refine ⟨(W.sound_complete (permBaseDiff (C 1))).mpr hb, fun k hkN => ?_⟩
    split_ifs with hk1
    · have hz : (permStepDiff k (C k) (C (k + 1))).IsZeroPoly := h.2 k hk1 hkN
      exact (W.sound_complete (permStepDiff k (C k) (C (k + 1)))).mpr hz
    · trivial

/-- Language-level `circuitPITLang` verification of `(C_1, …, C_N)` over `ℤ`. -/
theorem circuitPITLang_verifies_permanent
    (C : (k : Nat) → AlgCircuit ℤ (k * k)) {N : Nat} (hN : 1 ≤ N) :
    (circuitPITLang (encodeAlgCircuitInt (permBaseDiff (C 1))) = true ∧
      ∀ k : Nat, 1 ≤ k → k < N →
        circuitPITLang (encodeAlgCircuitInt (permStepDiff k (C k) (C (k + 1)))) = true) ↔
    (∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily ℤ) k) := by
  simp only [circuitPITLang_encode_iff]
  exact pit_verifies_permanent_circuit C hN

/-! ### Unsigned `Nat` Modular Circuit Evaluation (`evalCircuitModNat`) & Permanent Bounds -/

/-- Canonical non-negative residue `(z % M).toNat ∈ {0, …, M - 1}` of an integer `z : ℤ`. -/
def intToModNat (M : Nat) (z : ℤ) : Nat :=
  (z % (M : ℤ)).toNat

/-- Evaluate a single integer gate modulo `M` using purely unsigned `Nat` arithmetic. -/
def evalGateModNat (M : Nat) {n : Nat} (varMod : Fin n → Nat) (vals : List Nat) :
    AlgGate ℤ n → Nat
  | .const c => intToModNat M c
  | .var v => varMod v % M
  | .add i j => (vals.getD i 0 + vals.getD j 0) % M
  | .mul i j => (vals.getD i 0 * vals.getD j 0) % M

/-- Sequentially evaluate a list of integer gates modulo `M` in unsigned `Nat` arithmetic. -/
def evalGatesModNat (M : Nat) {n : Nat} (varMod : Fin n → Nat)
    (vals : List Nat) : List (AlgGate ℤ n) → List Nat
  | [] => vals
  | g :: gs => evalGatesModNat M varMod (vals ++ [evalGateModNat M varMod vals g]) gs

/-- Unsigned `Nat` modular evaluation of `C : AlgCircuit ℤ n` modulo `M`. -/
def evalCircuitModNat (M : Nat) {n : Nat} (C : AlgCircuit ℤ n) (varMod : Fin n → Nat) : Nat :=
  (evalGatesModNat M varMod [] C.gates).getD C.out 0

/-- For `0 < M`, `(intToModNat M z : ℤ) = z % (M : ℤ)` and `intToModNat M z < M`. -/
theorem intToModNat_spec {M : Nat} (hM : 0 < M) (z : ℤ) :
    (intToModNat M z : ℤ) = z % (M : ℤ) ∧ intToModNat M z < M := by
  have h0 : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (by omega)
  have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z (by omega)
  unfold intToModNat
  exact ⟨Int.toNat_of_nonneg h0, by omega⟩

/-- Gate-by-gate modular congruence invariant between `evalGatesModNat` and `evalAlgGates` over `ℤ`. -/
private theorem evalGatesModNat_invariant {M : Nat} (hM : 0 < M) {n : Nat}
    (varMod : Fin n → Nat) (X : Fin n → ℤ)
    (hvar : ∀ v : Fin n, (varMod v : ℤ) % (M : ℤ) = X v % (M : ℤ)) :
    ∀ (gs : List (AlgGate ℤ n)) (modVals : List Nat) (intVals : List ℤ),
      modVals.length = intVals.length →
      (∀ k, modVals.getD k 0 < M) →
      (∀ k, (modVals.getD k 0 : ℤ) = intVals.getD k 0 % (M : ℤ)) →
      let rMod := evalGatesModNat M varMod modVals gs
      let rInt := evalAlgGates (RingHom.id ℤ) X intVals gs
      rMod.length = rInt.length ∧
      (∀ k, rMod.getD k 0 < M) ∧
      (∀ k, (rMod.getD k 0 : ℤ) = rInt.getD k 0 % (M : ℤ))
  | [], modVals, intVals, hlen, hlt, heq => ⟨hlen, hlt, heq⟩
  | g :: gs, modVals, intVals, hlen, hlt, heq => by
      let gm := evalGateModNat M varMod modVals g
      let gi := evalAlgGate (RingHom.id ℤ) X intVals g
      have hg_lt : gm < M := by
        cases g with
        | const c => exact (intToModNat_spec hM c).2
        | var v => exact Nat.mod_lt _ hM
        | add i j => exact Nat.mod_lt _ hM
        | mul i j => exact Nat.mod_lt _ hM
      have hg_eq : (gm : ℤ) = gi % (M : ℤ) := by
        cases g with
        | const c => exact (intToModNat_spec hM c).1
        | var v =>
            dsimp only [gm, gi, evalGateModNat, evalAlgGate, RingHom.id_apply]
            rw [Int.natCast_emod, hvar v]
        | add i j =>
            dsimp only [gm, gi, evalGateModNat, evalAlgGate]
            rw [Int.natCast_emod, Nat.cast_add, heq i, heq j, ← Int.add_emod]
        | mul i j =>
            dsimp only [gm, gi, evalGateModNat, evalAlgGate]
            rw [Int.natCast_emod, Nat.cast_mul, heq i, heq j, ← Int.mul_emod]
      have hget_ext : ∀ {α : Type} (xs : List α) (y d : α) (k : Nat),
          (xs ++ [y]).getD k d =
            if k < xs.length then xs.getD k d else if k = xs.length then y else d := by
        intro α xs y d k
        by_cases hk1 : k < xs.length
        · simp only [hk1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
        · by_cases hk2 : k = xs.length
          · subst hk2
            simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some]
          · have hge : (xs ++ [y]).length ≤ k := by simp; omega
            simp only [hk1, hk2, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge, Option.getD_none]
      exact evalGatesModNat_invariant hM varMod X hvar gs (modVals ++ [gm]) (intVals ++ [gi])
        (by simp [hlen])
        (fun k => by
          rw [hget_ext]
          split_ifs
          · exact hlt k
          · exact hg_lt
          · exact hM)
        (fun k => by
          rw [hget_ext, hget_ext, hlen]
          split_ifs
          · exact heq k
          · exact hg_eq
          · simp)

/-- **Exact Congruence Specification of `evalCircuitModNat` (`evalCircuitModNat_eq_emod`):**
For every `M > 0`, integer circuit `C`, and inputs `varMod`, `X` congruent modulo `M`,
`(evalCircuitModNat M C varMod : ℤ) = C.eval X % (M : ℤ)` and `evalCircuitModNat M C varMod < M`. -/
theorem evalCircuitModNat_eq_emod {M : Nat} (hM : 0 < M) {n : Nat}
    (C : AlgCircuit ℤ n) (varMod : Fin n → Nat) (X : Fin n → ℤ)
    (hvar : ∀ v : Fin n, (varMod v : ℤ) % (M : ℤ) = X v % (M : ℤ)) :
    (evalCircuitModNat M C varMod : ℤ) = C.eval X % (M : ℤ) ∧
    evalCircuitModNat M C varMod < M := by
  have hinv := evalGatesModNat_invariant hM varMod X hvar C.gates [] [] rfl
    (fun _ => by simp [hM]) (fun _ => by simp)
  exact ⟨hinv.2.2 C.out, hinv.2.1 C.out⟩

/-- **Exact Unsigned Recovery of Non-Negative Circuit Outputs (`evalCircuitModNat_exact_of_nonneg_lt`):**
Whenever `0 ≤ C.eval X < M`, unsigned modular evaluation `evalCircuitModNat M C varMod` equals the
EXACT integer value `C.eval X` (with all intermediate wire values bounded by `< M`). -/
theorem evalCircuitModNat_exact_of_nonneg_lt {M : Nat} (hM : 0 < M) {n : Nat}
    (C : AlgCircuit ℤ n) (varMod : Fin n → Nat) (X : Fin n → ℤ)
    (hvar : ∀ v : Fin n, (varMod v : ℤ) % (M : ℤ) = X v % (M : ℤ))
    (h0 : 0 ≤ C.eval X) (hlt : C.eval X < (M : ℤ)) :
    (evalCircuitModNat M C varMod : ℤ) = C.eval X := by
  rw [(evalCircuitModNat_eq_emod hM C varMod X hvar).1, Int.emod_eq_of_lt h0 hlt]

/-- Length of `allFinFns m n` equals `n ^ m`. -/
private theorem allFinFns_length : ∀ (m n : Nat), (allFinFns m n).length = n ^ m
  | 0, _ => rfl
  | m + 1, n => by
      have hflat : ∀ (xs : List (Fin n)),
          (xs.flatMap fun j =>
            (allFinFns m n).map (fun g => (Fin.cases j g : Fin (m + 1) → Fin n))).length =
            xs.length * (allFinFns m n).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons _ tl ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
              List.length_cons, Nat.succ_mul, Nat.add_comm]
      dsimp only [allFinFns]
      rw [hflat, List.length_finRange, allFinFns_length m n, Nat.pow_succ, Nat.mul_comm]

/-- `natAbs` of a list product of integers bounded by `B` is at most `B ^ xs.length`. -/
private theorem list_prod_natAbs_le (B : Nat) :
    ∀ (xs : List ℤ), (∀ x ∈ xs, x.natAbs ≤ B) → xs.prod.natAbs ≤ B ^ xs.length
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.prod_cons, Int.natAbs_mul, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (B ^ xs.length) B]
      exact Nat.mul_le_mul (h x List.mem_cons_self)
        (list_prod_natAbs_le B xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- `natAbs` of a list sum of integers bounded by `B` is at most `xs.length * B`. -/
private theorem list_sum_natAbs_le (B : Nat) :
    ∀ (xs : List ℤ), (∀ x ∈ xs, x.natAbs ≤ B) → xs.sum.natAbs ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
      exact Nat.le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add (h x List.mem_cons_self)
          (list_sum_natAbs_le B xs fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Elementary exponential bound `3 * N ≤ 2 ^ (N + 2)` for every natural number `N`. -/
private theorem three_mul_le_two_pow_add_two : ∀ N : Nat, 3 * N ≤ 2 ^ (N + 2)
  | 0 => by decide
  | 1 => by decide
  | N + 2 => by
      have ih := three_mul_le_two_pow_add_two (N + 1)
      have hpow : 2 ^ (N + 2 + 2) = 2 * 2 ^ (N + 1 + 2) := by rw [Nat.pow_succ]; ring
      have hge : 4 ≤ 2 ^ (N + 1 + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (N + 1 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- **Elementary Permanent Magnitude Bound (`permanent_int_natAbs_lt_two_pow`):**
For any `N × N` integer matrix `X` with `|X_{i, j}| ≤ 3` everywhere,
`|(permanentFamily ℤ).evalHom (RingHom.id ℤ) N X| < 2 ^ (N * N + 2 * N + 1)`. -/
theorem permanent_int_natAbs_lt_two_pow (N : Nat) (X : Fin (N * N) → ℤ)
    (hX : ∀ idx : Fin (N * N), (X idx).natAbs ≤ 3) :
    ((permanentFamily ℤ).evalHom (RingHom.id ℤ) N X).natAbs < 2 ^ (N * N + 2 * N + 1) := by
  dsimp only [permanentFamily, RingHom.id_apply]
  have hterm : ∀ σ ∈ allPermFns N,
      (((List.finRange N).map fun i => X (matEntryIdx N i (σ i))).prod).natAbs ≤ 3 ^ N := by
    intro σ _
    have hp := list_prod_natAbs_le 3 ((List.finRange N).map fun i => X (matEntryIdx N i (σ i)))
      (fun y hy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact hX _)
    simpa only [List.length_map, List.length_finRange] using hp
  have hsum := list_sum_natAbs_le (3 ^ N)
    ((allPermFns N).map fun σ =>
      ((List.finRange N).map fun i => X (matEntryIdx N i (σ i))).prod)
    (fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hy
      exact hterm σ hσ)
  rw [List.length_map] at hsum
  have hlen : (allPermFns N).length ≤ N ^ N := by
    calc (allPermFns N).length
        ≤ (allFinFns N N).length := List.length_filter_le _ _
      _ = N ^ N := allFinFns_length N N
  have hprod_le : (allPermFns N).length * 3 ^ N ≤ (3 * N) ^ N := by
    calc (allPermFns N).length * 3 ^ N
        ≤ N ^ N * 3 ^ N := Nat.mul_le_mul_right _ hlen
      _ = (3 * N) ^ N := by rw [Nat.mul_pow, Nat.mul_comm]
  have hpow_le : (3 * N) ^ N ≤ 2 ^ (N * N + 2 * N) := by
    calc (3 * N) ^ N
        ≤ (2 ^ (N + 2)) ^ N := Nat.pow_le_pow_left (three_mul_le_two_pow_add_two N) N
      _ = 2 ^ ((N + 2) * N) := (Nat.pow_mul 2 (N + 2) N).symm
      _ = 2 ^ (N * N + 2 * N) := by rw [Nat.add_mul]
  have hlt : 2 ^ (N * N + 2 * N) < 2 ^ (N * N + 2 * N + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsum (Nat.le_trans hprod_le hpow_le)) hlt

end PermanentSelfReducibility

/-! ## Section 2: Parsimonious Compilation of Boolean DAGs and Formulas into `3-CNF` -/

section ParsimoniousThreeCNF

/-- Signed literal `(var, polarity)` over `Fin n` (`true` = `x_v`, `false` = `¬x_v`). -/
abbrev Lit3 (n : Nat) := Fin n × Bool

/-- Exact width-3 disjunctive clause `(l₁, l₂, l₃)` over `Fin n`. -/
abbrev Clause3 (n : Nat) := Lit3 n × Lit3 n × Lit3 n

/-- Conjunction of width-3 clauses over `Fin n`. -/
abbrev ThreeCNF (n : Nat) := List (Clause3 n)

/-- Evaluate literal `l` under truth assignment `a : Assignment n`. -/
def evalLit3 {n : Nat} (l : Lit3 n) (a : Assignment n) : Bool :=
  a l.1 == l.2

/-- Evaluate width-3 clause `c = (l₁, l₂, l₃)` under truth assignment `a : Assignment n`. -/
def evalClause3 {n : Nat} (c : Clause3 n) (a : Assignment n) : Bool :=
  evalLit3 c.1 a || evalLit3 c.2.1 a || evalLit3 c.2.2 a

/-- Evaluate `Φ : ThreeCNF n` under truth assignment `a : Assignment n`. -/
def evalThreeCNF {n : Nat} (Φ : ThreeCNF n) (a : Assignment n) : Bool :=
  Φ.all fun c => evalClause3 c a

/-- Number of satisfying assignments `#SAT(Φ)` in `{0, 1}^n`. -/
def satCount3 {n : Nat} (Φ : ThreeCNF n) : Nat :=
  ((allAssignments n).filter fun a => evalThreeCNF Φ a).length

/-- Every `a : Assignment n` appears in `allAssignments n`, and `allAssignments n` is `Nodup`. -/
theorem mem_and_nodup_allAssignments :
    ∀ n : Nat, (∀ a : Assignment n, a ∈ allAssignments n) ∧ (allAssignments n).Nodup
  | 0 => by
      refine ⟨fun a => ?_, List.nodup_singleton _⟩
      have ha : a = (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
      rw [ha]; simp [allAssignments]
  | n + 1 => by
      obtain ⟨hmem, hnd⟩ := mem_and_nodup_allAssignments n
      constructor
      · intro a
        dsimp only [allAssignments]
        rw [List.mem_append]
        have heq : consAssign (a 0) (fun i => a i.succ) = a :=
          funext (Fin.cases rfl fun _ => rfl)
        cases h0 : a 0 with
        | false =>
            left; refine List.mem_map.mpr ⟨fun i => a i.succ, hmem _, ?_⟩
            simpa only [h0] using heq
        | true =>
            right; refine List.mem_map.mpr ⟨fun i => a i.succ, hmem _, ?_⟩
            simpa only [h0] using heq
      · dsimp only [allAssignments]
        have hinj : ∀ b : Bool, Function.Injective (consAssign (w := n) b) := fun b e₁ e₂ h =>
          funext fun i => congrFun h i.succ
        refine List.nodup_append.mpr ⟨hnd.map (hinj false), hnd.map (hinj true), ?_⟩
        intro a h1 b h2 hab
        subst hab
        obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨e₂, _, heq⟩ := List.mem_map.mp h2
        have h0 := congrFun heq 0
        simp [consAssign] at h0

/-- `satCount3 Φ = 0` if and only if `Φ` has no satisfying assignment. -/
theorem satCount3_eq_zero_iff {n : Nat} (Φ : ThreeCNF n) :
    satCount3 Φ = 0 ↔ ∀ a : Assignment n, evalThreeCNF Φ a = false := by
  unfold satCount3
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  have hmem := (mem_and_nodup_allAssignments n).1
  exact ⟨fun h a => Bool.eq_false_iff.mpr (h a (hmem a)),
    fun h a _ => by rw [h a]; decide⟩

/-- Clamped wire variable `⟨min u N, _⟩ : Fin (N + 1)`. -/
def wireFin (N u : Nat) : Fin (N + 1) :=
  ⟨min u N, Nat.lt_succ_of_le (Nat.min_le_right u N)⟩

/-- Width-3 Tseitin clauses enforcing `z ↔ evalGate vals g` at wire `idx`. -/
def gateClauses3 (N idx : Nat) (g : BGate) : ThreeCNF (N + 1) :=
  let z := wireFin N idx
  match g.1 with
  | 0 => [((z, false), (z, false), (z, false))]
  | 1 => [((z, true), (z, true), (z, true))]
  | 2 =>
      let u := wireFin N g.2.1
      [((z, false), (u, false), (u, false)),
       ((z, true), (u, true), (u, true))]
  | _ =>
      let u := wireFin N g.2.1
      let v := wireFin N g.2.2
      [((z, false), (u, true), (u, true)),
       ((z, false), (v, true), (v, true)),
       ((z, true), (u, false), (v, false))]

/-- Accumulate width-3 Tseitin gate clauses across a reverse-ordered `BGate` list `gs`. -/
def dagGateClauses3 (N m : Nat) : List BGate → ThreeCNF (N + 1)
  | [] => []
  | g :: gs => dagGateClauses3 N m gs ++ gateClauses3 N (m + gs.length) g

/-- Parsimonious compilation of a Boolean DAG `(m, gs, out)` into `ThreeCNF (m + gs.length + 1)`:
enforces every gate equivalence, pins auxiliary anchor `N = m + gs.length` to `true`, and asserts
output wire `out`. -/
def dagTo3CNF (m : Nat) (gs : List BGate) (out : Nat) : ThreeCNF (m + gs.length + 1) :=
  let N := m + gs.length
  let top := wireFin N N
  let o := wireFin N out
  dagGateClauses3 N m gs ++
    [((top, true), (top, true), (top, true)),
     ((o, true), (o, true), (o, true))]

/-- Clause count upper bound `(dagTo3CNF m gs out).length ≤ 3 * gs.length + 2`. -/
theorem dagTo3CNF_length_le (m : Nat) (gs : List BGate) (out : Nat) :
    (dagTo3CNF m gs out).length ≤ 3 * gs.length + 2 := by
  have haux : ∀ (N : Nat) (l : List BGate), (dagGateClauses3 N m l).length ≤ 3 * l.length := by
    intro N l
    induction l with
    | nil => simp [dagGateClauses3]
    | cons g l ih =>
        have hg : (gateClauses3 N (m + l.length) g).length ≤ 3 := by
          unfold gateClauses3
          rcases g with ⟨op, u, v⟩
          match op with
          | 0 | 1 | 2 => simp
          | _ + 3 => simp
        simp only [dagGateClauses3, List.length_append, List.length_cons]
        omega
  unfold dagTo3CNF
  simp only [List.length_append, List.length_cons, List.length_nil]
  have := haux (m + gs.length) gs
  omega

/-- Single-gate correctness of `gateClauses3`: holds iff `σ idx = evalGate vals g`. -/
private theorem evalThreeCNF_gateClauses3_iff {N idx : Nat} {vals : SATCertificate.Word}
    {g : BGate} (σ : Assignment (N + 1))
    (hidx : idx ≤ N) (hbnd : vals.length ≤ N) (hg : wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = wireVal vals i) :
    evalThreeCNF (gateClauses3 N idx g) σ = true ↔
      σ ⟨idx, by omega⟩ = evalGate vals g := by
  have hz : wireFin N idx = ⟨idx, by omega⟩ := by
    ext; simp [wireFin, Nat.min_eq_left hidx]
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 =>
      simp only [gateClauses3, hz, evalThreeCNF, List.all_cons, List.all_nil, Bool.and_true,
        evalClause3, evalLit3, evalGate]
      cases σ ⟨idx, by omega⟩ <;> decide
  | 1 =>
      simp only [gateClauses3, hz, evalThreeCNF, List.all_cons, List.all_nil, Bool.and_true,
        evalClause3, evalLit3, evalGate]
      cases σ ⟨idx, by omega⟩ <;> decide
  | 2 =>
      have hu_lt : u < vals.length := hg
      have hu : wireFin N u = ⟨u, by omega⟩ := by
        ext; simp [wireFin, Nat.min_eq_left (by omega : u ≤ N)]
      simp only [gateClauses3, hz, hu, evalThreeCNF, List.all_cons, List.all_nil, Bool.and_true,
        evalClause3, evalLit3, evalGate, ← hagree u hu_lt]
      cases σ ⟨idx, by omega⟩ <;> cases σ ⟨u, by omega⟩ <;> decide
  | k + 3 =>
      have huv : u < vals.length ∧ v < vals.length := hg
      have hu : wireFin N u = ⟨u, by omega⟩ := by
        ext; simp [wireFin, Nat.min_eq_left (by omega : u ≤ N)]
      have hv : wireFin N v = ⟨v, by omega⟩ := by
        ext; simp [wireFin, Nat.min_eq_left (by omega : v ≤ N)]
      simp only [gateClauses3, hz, hu, hv, evalThreeCNF, List.all_cons, List.all_nil, Bool.and_true,
        evalClause3, evalLit3, evalGate, ← hagree u huv.1, ← hagree v huv.2]
      cases σ ⟨idx, by omega⟩ <;> cases σ ⟨u, by omega⟩ <;> cases σ ⟨v, by omega⟩ <;> decide

/-- Extract the first `m` bits of `σ : Assignment K` as a `Word` of length `m`. -/
def takeWitnessWord (m : Nat) {K : Nat} (σ : Assignment K) : SATCertificate.Word :=
  (List.range m).map fun j => if h : j < K then σ ⟨j, h⟩ else false

/-- `evalThreeCNF` distributes over `++` as Boolean conjunction. -/
private theorem evalThreeCNF_append {n : Nat} (Φ₁ Φ₂ : ThreeCNF n) (σ : Assignment n) :
    evalThreeCNF (Φ₁ ++ Φ₂) σ = (evalThreeCNF Φ₁ σ && evalThreeCNF Φ₂ σ) :=
  List.all_append

/-- Inductive characterization of `dagGateClauses3`: holds iff every wire `< m + gs.length` in `σ`
equals its unique `evalDAG` value on `takeWitnessWord m σ`. -/
private theorem evalThreeCNF_dagGateClauses3_iff {N m : Nat} {gs : List BGate}
    (σ : Assignment (N + 1)) (hwf : wfDAG m gs) (hN : m + gs.length ≤ N) :
    evalThreeCNF (dagGateClauses3 N m gs) σ = true ↔
      ∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by omega⟩ = wireVal (evalDAG (takeWitnessWord m σ) gs) i := by
  have hw_len : (takeWitnessWord m σ).length = m := by simp [takeWitnessWord]
  induction gs with
  | nil =>
      simp only [dagGateClauses3, evalThreeCNF, List.all_nil, true_iff, List.length_nil,
        Nat.add_zero]
      intro i hi
      have hiK : i < N + 1 := by omega
      have hlen_w : i < (takeWitnessWord m σ).length := by omega
      rw [evalDAG, wireVal, List.getElem?_eq_getElem hlen_w, Option.getD_some]
      simp only [takeWitnessWord, List.getElem_map, List.getElem_range, hiK, ↓reduceDIte]
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf
      simp only [List.length_cons] at hN
      have hih := ih hwf_gs (by omega)
      rw [dagGateClauses3, evalThreeCNF_append, Bool.and_eq_true]
      set w := takeWitnessWord m σ
      have hlen_vals : (evalDAG w gs).length = m + gs.length := by simp [hw_len]
      constructor
      · rintro ⟨hprev_raw, hgate⟩ i hi
        have hprev := hih.mp hprev_raw
        have hg_eq := (evalThreeCNF_gateClauses3_iff σ (by omega) (by omega)
          (by simpa only [hlen_vals] using hwf_g)
          (fun j hj => hprev j (by omega))).mp hgate
        simp only [evalDAG, List.length_cons] at hi ⊢
        by_cases hlt : i < m + gs.length
        · simp only [wireVal, List.getElem?_append_left (by omega : i < (evalDAG w gs).length)]
          exact hprev i hlt
        · have heq : i = m + gs.length := by omega
          subst heq
          rw [hg_eq]
          simp only [wireVal,
            List.getElem?_append_right (by omega : (evalDAG w gs).length ≤ m + gs.length),
            hlen_vals, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · intro hall
        have hprev : ∀ (i : Nat) (hi : i < m + gs.length),
            σ ⟨i, by omega⟩ = wireVal (evalDAG w gs) i := by
          intro i hi
          have h := hall i (by rw [List.length_cons]; omega)
          simpa only [evalDAG, wireVal,
            List.getElem?_append_left (by omega : i < (evalDAG w gs).length)] using h
        refine ⟨hih.mpr hprev, (evalThreeCNF_gateClauses3_iff σ (by omega) (by omega)
          (by simpa only [hlen_vals] using hwf_g)
          (fun j hj => hprev j (by omega))).mpr ?_⟩
        have hlast := hall (m + gs.length) (by rw [List.length_cons]; omega)
        simpa only [evalDAG, wireVal,
          List.getElem?_append_right (by omega : (evalDAG w gs).length ≤ m + gs.length),
          hlen_vals, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] using hlast

/-- Exact satisfying-assignment characterization of `dagTo3CNF m gs out`:
`σ` satisfies `dagTo3CNF m gs out` iff `σ` equals the canonical wire extension of `takeWitnessWord m σ`
and `wireVal (evalDAG (takeWitnessWord m σ) gs) out = true`. -/
theorem evalThreeCNF_dagTo3CNF_iff {m : Nat} {gs : List BGate} {out : Nat}
    (hwf : wfDAG m gs) (hout : out < m + gs.length) (σ : Assignment (m + gs.length + 1)) :
    evalThreeCNF (dagTo3CNF m gs out) σ = true ↔
      (∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by omega⟩ = wireVal (evalDAG (takeWitnessWord m σ) gs) i) ∧
      σ ⟨m + gs.length, Nat.lt_succ_self _⟩ = true ∧
      wireVal (evalDAG (takeWitnessWord m σ) gs) out = true := by
  have htop : wireFin (m + gs.length) (m + gs.length) =
      ⟨m + gs.length, Nat.lt_succ_self _⟩ := by
    ext; simp [wireFin]
  have ho : wireFin (m + gs.length) out = ⟨out, by omega⟩ := by
    ext; simp [wireFin, Nat.min_eq_left (Nat.le_of_lt hout)]
  unfold dagTo3CNF
  dsimp only
  rw [evalThreeCNF_append, Bool.and_eq_true,
    evalThreeCNF_dagGateClauses3_iff σ hwf (Nat.le_refl _), htop, ho]
  simp only [evalThreeCNF, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    evalClause3, evalLit3]
  constructor
  · rintro ⟨hwires, h1, h2⟩
    have ht : σ ⟨m + gs.length, Nat.lt_succ_self _⟩ = true := by
      revert h1; cases σ ⟨m + gs.length, Nat.lt_succ_self _⟩ <;> decide
    have ho_t : σ ⟨out, by omega⟩ = true := by
      revert h2; cases σ ⟨out, by omega⟩ <;> decide
    exact ⟨hwires, ht, (hwires out hout).symm.trans ho_t⟩
  · rintro ⟨hwires, ht, hout_t⟩
    have ho_t : σ ⟨out, by omega⟩ = true := (hwires out hout).trans hout_t
    refine ⟨hwires, ?_, ?_⟩
    · simp [ht]
    · simp [ho_t]

/-- Convert `a : Assignment m` to an `m`-bit `Word`. -/
def assignToWord {m : Nat} (a : Assignment m) : SATCertificate.Word :=
  (List.finRange m).map a

/-- `(assignToWord a).length = m`. -/
@[simp] theorem assignToWord_length {m : Nat} (a : Assignment m) :
    (assignToWord a).length = m := by
  simp [assignToWord]

/-- **Parsimonious `#SAT` Theorem for `dagTo3CNF` (`dagTo3CNF_satCount`):**
For any well-formed Boolean DAG `(m, gs, out)` with `out < m + gs.length`, `satCount3 (dagTo3CNF m gs out)`
equals the exact number of `m`-bit input assignments `a : Assignment m` evaluating wire `out` to `true`. -/
theorem dagTo3CNF_satCount {m : Nat} {gs : List BGate} {out : Nat}
    (hwf : wfDAG m gs) (hout : out < m + gs.length) :
    satCount3 (dagTo3CNF m gs out) =
      ((allAssignments m).filter fun a => wireVal (evalDAG (assignToWord a) gs) out).length := by
  let N := m + gs.length
  let extendAssign : Assignment m → Assignment (N + 1) := fun a i =>
    if i.val < N then wireVal (evalDAG (assignToWord a) gs) i.val else true
  have htake_ext : ∀ a : Assignment m, takeWitnessWord m (extendAssign a) = assignToWord a := by
    intro a
    refine List.ext_getElem (by simp [takeWitnessWord, assignToWord]) fun j hj1 hj2 => ?_
    have hjm : j < m := by simp [takeWitnessWord] at hj1; exact hj1
    have hjN : j < N := by dsimp [N]; omega
    have hjN1 : j < N + 1 := by omega
    have hw_pre := evalDAG_prefix (assignToWord a) gs (i := j) (by simp [hjm])
    simp only [takeWitnessWord, List.getElem_map, List.getElem_range, hjN1, ↓reduceDIte,
      extendAssign, hjN, ↓reduceIte]
    rw [hw_pre]
    have hfr : j < (List.finRange m).length := by simp [hjm]
    simp [wireVal, assignToWord, List.getElem?_eq_getElem hfr]
  have hinj : Function.Injective extendAssign := by
    intro a₁ a₂ h
    funext j
    have hw := congrArg (fun w => w[j.val]?) ((htake_ext a₁).symm.trans
      ((congrArg (takeWitnessWord m) h).trans (htake_ext a₂)))
    have hj1 : j.val < (assignToWord a₁).length := by simp [j.isLt]
    have hj2 : j.val < (assignToWord a₂).length := by simp [j.isLt]
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.some.injEq] at hw
    simpa [assignToWord] using hw
  have hnd_big := (mem_and_nodup_allAssignments (N + 1)).2.filter (evalThreeCNF (dagTo3CNF m gs out))
  have hnd_small := ((mem_and_nodup_allAssignments m).2.filter
    (fun a => wireVal (evalDAG (assignToWord a) gs) out)).map hinj
  have hperm : List.Perm
      ((allAssignments (N + 1)).filter fun a => evalThreeCNF (dagTo3CNF m gs out) a)
      (((allAssignments m).filter fun a => wireVal (evalDAG (assignToWord a) gs) out).map
        extendAssign) := by
    rw [List.perm_ext_iff_of_nodup hnd_big hnd_small]
    intro σ
    rw [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨_, hsat⟩
      obtain ⟨hwires, htop, hout_t⟩ := (evalThreeCNF_dagTo3CNF_iff hwf hout σ).mp hsat
      let a : Assignment m := fun j => σ ⟨j.val, by omega⟩
      have haw : assignToWord a = takeWitnessWord m σ := by
        refine List.ext_getElem (by simp [assignToWord, takeWitnessWord]) fun j hj1 hj2 => ?_
        have hjm : j < m := by simp [assignToWord] at hj1; exact hj1
        have hjN1 : j < m + gs.length + 1 := by omega
        simp only [assignToWord, List.getElem_map, List.getElem_finRange, takeWitnessWord,
          List.getElem_range, hjN1, ↓reduceDIte, a]
        rfl
      refine ⟨a, List.mem_filter.mpr ⟨(mem_and_nodup_allAssignments m).1 a, ?_⟩, ?_⟩
      · rwa [haw]
      · funext i
        dsimp only [extendAssign, N]
        by_cases hi : i.val < m + gs.length
        · simp only [hi, ↓reduceIte, haw, ← hwires i.val hi, Fin.eta]
        · have hi_eq : i = ⟨m + gs.length, Nat.lt_succ_self _⟩ := by
            ext
            dsimp only
            have hi_lt := i.isLt
            dsimp only [N] at hi_lt
            omega
          simp only [hi, ↓reduceIte]
          rw [hi_eq]
          exact htop.symm
    · rintro ⟨a, ha_mem, rfl⟩
      obtain ⟨_, hout_a⟩ := List.mem_filter.mp ha_mem
      refine ⟨(mem_and_nodup_allAssignments (N + 1)).1 _,
        (evalThreeCNF_dagTo3CNF_iff hwf hout (extendAssign a)).mpr ?_⟩
      rw [htake_ext a]
      refine ⟨fun i hi => ?_, by simp [extendAssign, N], hout_a⟩
      simp only [extendAssign, N, hi, ↓reduceIte]
  unfold satCount3
  exact hperm.length_eq.trans (List.length_map _)

/-- Local helper reading the newly appended wire at `xs.length`. -/
private theorem wireVal_snoc_local (xs : SATCertificate.Word) (b : Bool) :
    wireVal (xs ++ [b]) xs.length = b := by
  simp [wireVal]

/-- Compile a propositional `Formula n` into a Boolean DAG `(gs, out)` over `n` input wires. -/
def compileFormulaDAG {n : Nat} (gs : List BGate) : Formula n → List BGate × Nat
  | .var i => (gs, i.val)
  | .falsum => emitConst n gs false
  | .neg g =>
      let r := compileFormulaDAG gs g
      emitNot n r.1 r.2
  | .conj g₁ g₂ =>
      let r₁ := compileFormulaDAG gs g₁
      let r₂ := compileFormulaDAG r₁.1 g₂
      emitAnd n r₂.1 r₁.2 r₂.2

/-- Specification of `compileFormulaDAG`: extends `gs` with `≤ f.mass` gates and evaluates `f`. -/
theorem compileFormulaDAG_spec {n : Nat} (f : Formula n) :
    ∀ {gs : List BGate}, wfDAG n gs →
      let r := compileFormulaDAG gs f
      ExtendsDAG n gs r.1 ∧
      r.2 < n + r.1.length ∧
      r.1.length ≤ gs.length + f.mass ∧
      ∀ a : Assignment n, wireVal (evalDAG (assignToWord a) r.1) r.2 = f.eval a := by
  induction f with
  | var i =>
      intro gs hwf
      dsimp only [compileFormulaDAG, Formula.mass, Formula.eval]
      refine ⟨⟨hwf, Nat.le_refl _, fun _ _ _ _ => rfl⟩, by have := i.isLt; omega,
        by omega, fun a => ?_⟩
      have hi : i.val < (assignToWord a).length := by simp [i.isLt]
      rw [evalDAG_prefix (assignToWord a) gs hi]
      simp [wireVal, assignToWord]
  | falsum =>
      intro gs hwf
      dsimp only [compileFormulaDAG, emitConst, emitGate, Formula.mass, Formula.eval]
      have hg : wfGate (n + gs.length) (0, (0, 0)) := trivial
      refine ⟨⟨⟨hwf, hg⟩, Nat.le_succ _, fun w hw u hu => ?_⟩,
        by simp, by simp, fun a => ?_⟩
      · simp only [evalDAG, wireVal,
          List.getElem?_append_left (by simp [hw, hu] : u < (evalDAG w gs).length)]
      · have hlen : (evalDAG (assignToWord a) gs).length = n + gs.length := by simp
        simp only [Bool.false_eq_true, ↓reduceIte, evalDAG]
        rw [← hlen, wireVal_snoc_local]
        rfl
  | neg g ih =>
      intro gs hwf
      obtain ⟨he1, hlt1, hlen1, hev1⟩ := ih hwf
      set r1 := compileFormulaDAG gs g
      have hdef : compileFormulaDAG gs (.neg g) = emitNot n r1.1 r1.2 := rfl
      dsimp only [Formula.mass, Formula.eval]
      rw [hdef]
      have hg2 : wfGate (n + r1.1.length) (2, (r1.2, 0)) := hlt1
      have he2 : ExtendsDAG n r1.1 (emitNot n r1.1 r1.2).1 :=
        ⟨⟨he1.wf, hg2⟩, Nat.le_succ _, fun w hw u hu => by
          simp only [emitNot, emitGate, evalDAG, wireVal,
            List.getElem?_append_left (by simp [hw, hu] : u < (evalDAG w r1.1).length)]⟩
      refine ⟨⟨he2.wf, he1.len_le.trans he2.len_le, fun w hw u hu =>
        (he2.preserves w hw u (Nat.lt_of_lt_of_le hu (Nat.add_le_add_left he1.len_le n))).trans
          (he1.preserves w hw u hu)⟩,
        by simp [emitNot, emitGate],
        by dsimp only [emitNot, emitGate, List.length_cons]; omega, fun a => ?_⟩
      have hlen : (evalDAG (assignToWord a) r1.1).length = n + r1.1.length := by simp
      dsimp only [emitNot, emitGate, evalDAG]
      rw [← hlen, wireVal_snoc_local]
      dsimp only [evalGate]
      rw [hev1 a]
      rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      intro gs hwf
      obtain ⟨he1, hlt1, hlen1, hev1⟩ := ih₁ hwf
      set r1 := compileFormulaDAG gs g₁
      obtain ⟨he2, hlt2, hlen2, hev2⟩ := ih₂ he1.wf
      set r2 := compileFormulaDAG r1.1 g₂
      have hdef : compileFormulaDAG gs (.conj g₁ g₂) = emitAnd n r2.1 r1.2 r2.2 := rfl
      dsimp only [Formula.mass, Formula.eval]
      rw [hdef]
      have hlt1_2 : r1.2 < n + r2.1.length :=
        Nat.lt_of_lt_of_le hlt1 (Nat.add_le_add_left he2.len_le n)
      have hg3 : wfGate (n + r2.1.length) (3, (r1.2, r2.2)) := ⟨hlt1_2, hlt2⟩
      have he3 : ExtendsDAG n r2.1 (emitAnd n r2.1 r1.2 r2.2).1 :=
        ⟨⟨he2.wf, hg3⟩, Nat.le_succ _, fun w hw u hu => by
          simp only [emitAnd, emitGate, evalDAG, wireVal,
            List.getElem?_append_left (by simp [hw, hu] : u < (evalDAG w r2.1).length)]⟩
      have he12 : ExtendsDAG n gs r2.1 :=
        ⟨he2.wf, he1.len_le.trans he2.len_le, fun w hw u hu =>
          (he2.preserves w hw u (Nat.lt_of_lt_of_le hu (Nat.add_le_add_left he1.len_le n))).trans
            (he1.preserves w hw u hu)⟩
      refine ⟨⟨he3.wf, he12.len_le.trans he3.len_le, fun w hw u hu =>
        (he3.preserves w hw u (Nat.lt_of_lt_of_le hu (Nat.add_le_add_left he12.len_le n))).trans
          (he12.preserves w hw u hu)⟩,
        by simp [emitAnd, emitGate],
        by dsimp only [emitAnd, emitGate, List.length_cons]; omega, fun a => ?_⟩
      have hlen : (evalDAG (assignToWord a) r2.1).length = n + r2.1.length := by simp
      dsimp only [emitAnd, emitGate, evalDAG]
      rw [← hlen, wireVal_snoc_local]
      dsimp only [evalGate]
      rw [he2.preserves (assignToWord a) (assignToWord_length a) r1.2 hlt1, hev1 a, hev2 a]
      rfl

/-- Number of `3-CNF` variables produced by `formulaTo3CNF f`. -/
def formula3CNFVars {n : Nat} (f : Formula n) : Nat :=
  n + (compileFormulaDAG [] f).1.length + 1

/-- Parsimonious compilation of `f : Formula n` into a fixed-width `3-CNF` formula. -/
def formulaTo3CNF {n : Nat} (f : Formula n) : ThreeCNF (formula3CNFVars f) :=
  let dag := compileFormulaDAG [] f
  dagTo3CNF n dag.1 dag.2

/-- **Parsimonious `#SAT` Preservation for `formulaTo3CNF` (`formulaTo3CNF_satCount`):**
`satCount3 (formulaTo3CNF f)` equals the exact number of satisfying assignments of `f : Formula n`. -/
theorem formulaTo3CNF_satCount {n : Nat} (f : Formula n) :
    satCount3 (formulaTo3CNF f) = ((allAssignments n).filter fun a => f.eval a).length := by
  obtain ⟨he, hlt, _, hev⟩ := compileFormulaDAG_spec f (gs := []) trivial
  change satCount3 (dagTo3CNF n (compileFormulaDAG [] f).1 (compileFormulaDAG [] f).2) = _
  rw [dagTo3CNF_satCount he.wf hlt]
  congr 1
  exact List.filter_congr fun a _ => hev a

/-- `satCount3 (formulaTo3CNF f) = 0` if and only if `¬ FiniteSearch.Satisfiable f`. -/
theorem formulaTo3CNF_unsat_iff {n : Nat} (f : Formula n) :
    satCount3 (formulaTo3CNF f) = 0 ↔ ¬ FiniteSearch.Satisfiable f := by
  rw [formulaTo3CNF_satCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  have hmem := (mem_and_nodup_allAssignments n).1
  constructor
  · intro h ⟨a, ha⟩
    exact h a (hmem a) ha
  · intro hns a _ ha
    exact hns ⟨a, ha⟩

/-- **Parsimonious `#SAT` Preservation for Cook–Levin `tableauDAG` (`tableauDAG_to3CNF_satCount`):**
For any `BinaryMachine.Program` `p`, input `x`, witness length `m`, and clock `T`, compiling
`tableauDAG p x m T` via `dagTo3CNF` yields a `3-CNF` whose `satCount3` equals the exact number of
`m`-bit witnesses `a : Assignment m` accepted by `p` on `x ++ assignToWord a` within `T` steps. -/
theorem tableauDAG_to3CNF_satCount (p : BinaryMachine.Program) (x : SATCertificate.Word)
    (m T : Nat) :
    let dag := tableauDAG p x m T
    satCount3 (dagTo3CNF m dag.1 dag.2) =
      ((allAssignments m).filter fun a =>
        decide (BinaryMachine.evaluate p (x ++ assignToWord a) T = some true)).length := by
  obtain ⟨hwf, hout, _, hev⟩ := tableauDAG_spec p x m T
  dsimp only
  rw [dagTo3CNF_satCount hwf hout]
  congr 1
  refine List.filter_congr fun a _ => Bool.eq_iff_iff.mpr ?_
  rw [hev (assignToWord a) (assignToWord_length a), decide_eq_true_eq]

end ParsimoniousThreeCNF

/-! ## Section 3: Valiant's `#3SAT → Permanent` Reduction over `{-1, 0, 1, 2, 3}` -/

section ValiantReduction

/-- Permanent of an arbitrary `Fintype`-indexed integer matrix `M : α → α → ℤ`. -/
def permSum {α : Type} [Fintype α] [DecidableEq α] (M : α → α → ℤ) : ℤ :=
  ∑ σ : Equiv.Perm α, ∏ x : α, M x (σ x)

/-- `permMat n M` coincides with `permSum M`. -/
theorem permMat_eq_permSum (n : Nat) (M : Fin n → Fin n → ℤ) :
    permMat n M = permSum M :=
  permMat_eq_sum_perm n M

/-- Simultaneous row-and-column reindexing by an equivalence `e : α ≃ β` preserves `permSum`. -/
theorem permSum_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : β → β → ℤ) :
    permSum (fun a₁ a₂ => M (e a₁) (e a₂)) = permSum M := by
  unfold permSum
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun a => ?_
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Embedding `(Equiv.Perm α × Equiv.Perm β)` into `Equiv.Perm (α ⊕ β)` left-multiplied by `π`. -/
private def shiftedSumCongrEmb {α β : Type} [DecidableEq α] [DecidableEq β]
    (π : Equiv.Perm (α ⊕ β)) :
    (Equiv.Perm α × Equiv.Perm β) ↪ Equiv.Perm (α ⊕ β) where
  toFun p := π * Equiv.Perm.sumCongr p.1 p.2
  inj' p₁ p₂ h := by
    have h' := mul_left_cancel h
    refine Prod.ext (Equiv.ext fun a => ?_) (Equiv.ext fun b => ?_)
    · exact Sum.inl.inj (Equiv.congr_fun h' (.inl a))
    · exact Sum.inr.inj (Equiv.congr_fun h' (.inr b))

/-- Evaluation of `shiftedSumCongrEmb`. -/
@[simp] private theorem shiftedSumCongrEmb_apply {α β : Type} [DecidableEq α] [DecidableEq β]
    (π : Equiv.Perm (α ⊕ β)) (p : Equiv.Perm α × Equiv.Perm β) :
    shiftedSumCongrEmb π p = π * Equiv.Perm.sumCongr p.1 p.2 := rfl

/-- A permutation `σ : Equiv.Perm (α ⊕ β)` belongs to the range of `Equiv.Perm.sumCongr` if and
only if it maps every `.inl a` into `Sum.inl`. -/
private theorem exists_sumCongr_iff_isLeft {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : Equiv.Perm (α ⊕ β)) :
    (∃ p : Equiv.Perm α × Equiv.Perm β, Equiv.Perm.sumCongr p.1 p.2 = σ) ↔
      ∀ a : α, (σ (.inl a)).isLeft = true := by
  constructor
  · rintro ⟨⟨σA, σB⟩, rfl⟩ a
    rfl
  · intro hL
    have hexA : ∀ a : α, ∃ a' : α, σ (.inl a) = .inl a' := fun a => by
      rcases hs : σ (.inl a) with a' | b'
      · exact ⟨a', rfl⟩
      · have h := hL a; rw [hs] at h; cases h
    let fA : α → α := fun a => Classical.choose (hexA a)
    have hfA : ∀ a : α, σ (.inl a) = .inl (fA a) := fun a => Classical.choose_spec (hexA a)
    have hinjA : Function.Injective fA := fun a₁ a₂ h => by
      have hσ : σ (.inl a₁) = σ (.inl a₂) := by rw [hfA, hfA, h]
      exact Sum.inl.inj (σ.injective hσ)
    have hbijA : Function.Bijective fA :=
      (Fintype.bijective_iff_injective_and_card fA).mpr ⟨hinjA, rfl⟩
    let eA : Equiv.Perm α := Equiv.ofBijective fA hbijA
    have hexB : ∀ b : β, ∃ b' : β, σ (.inr b) = .inr b' := fun b => by
      rcases hs : σ (.inr b) with a' | b'
      · obtain ⟨a, ha⟩ := hbijA.2 a'
        have hcol : σ (.inr b) = σ (.inl a) := by rw [hs, hfA, ha]
        exact absurd (σ.injective hcol) Sum.inr_ne_inl
      · exact ⟨b', rfl⟩
    let fB : β → β := fun b => Classical.choose (hexB b)
    have hfB : ∀ b : β, σ (.inr b) = .inr (fB b) := fun b => Classical.choose_spec (hexB b)
    have hinjB : Function.Injective fB := fun b₁ b₂ h => by
      have hσ : σ (.inr b₁) = σ (.inr b₂) := by rw [hfB, hfB, h]
      exact Sum.inr.inj (σ.injective hσ)
    have hbijB : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr ⟨hinjB, rfl⟩
    let eB : Equiv.Perm β := Equiv.ofBijective fB hbijB
    refine ⟨(eA, eB), Equiv.ext fun z => ?_⟩
    cases z with
    | inl a => exact (hfA a).symm
    | inr b => exact (hfB b).symm

/-- **Block-Lower-Triangular Permanent Multiplicativity on `α ⊕ β` (`permSum_sum_blockLowerTri`):**
If `M (.inl a) (.inr b) = 0` for all `a, b`, then `permSum M` factors into the product of its
diagonal block permanents. -/
theorem permSum_sum_blockLowerTri {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : (α ⊕ β) → (α ⊕ β) → ℤ)
    (h0 : ∀ (a : α) (b : β), M (.inl a) (.inr b) = 0) :
    permSum M =
      permSum (fun a₁ a₂ => M (.inl a₁) (.inl a₂)) *
      permSum (fun b₁ b₂ => M (.inr b₁) (.inr b₂)) := by
  unfold permSum
  let emb := shiftedSumCongrEmb (1 : Equiv.Perm (α ⊕ β))
  have hsub : ∑ σ : Equiv.Perm (α ⊕ β), (∏ z : α ⊕ β, M z (σ z)) =
      ∑ σ ∈ Finset.univ.map emb, (∏ z : α ⊕ β, M z (σ z)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    by_contra hnz
    have hL : ∀ a : α, (σ (.inl a)).isLeft = true := fun a => by
      rcases hs : σ (.inl a) with a' | b'
      · rfl
      · exfalso
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ (.inl a)) ?_
        rw [hs, h0 a b']
    obtain ⟨p, hp⟩ := (exists_sumCongr_iff_isLeft σ).mpr hL
    exact hnot (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, by simp [emb, shiftedSumCongrEmb, hp]⟩)
  rw [hsub, Finset.sum_map, Fintype.sum_prod_type]
  have hprod : ∀ (σA : Equiv.Perm α) (σB : Equiv.Perm β),
      (∏ z : α ⊕ β, M z (emb (σA, σB) z)) =
        (∏ a : α, M (.inl a) (.inl (σA a))) * (∏ b : β, M (.inr b) (.inr (σB b))) := by
    intro σA σB
    rw [Fintype.prod_sum_type]
    rfl
  simp_rw [hprod, ← Finset.sum_mul_sum]

/-- Block-lower-triangular permanent multiplicativity on `Fin (A + B)`. -/
theorem permMat_blockLowerTri {A B : Nat} (M : Fin (A + B) → Fin (A + B) → ℤ)
    (h0 : ∀ (i : Fin A) (j : Fin B), M (Fin.castAdd B i) (Fin.natAdd A j) = 0) :
    permMat (A + B) M =
      permMat A (fun i j => M (Fin.castAdd B i) (Fin.castAdd B j)) *
      permMat B (fun i j => M (Fin.natAdd A i) (Fin.natAdd A j)) := by
  rw [permMat_eq_permSum, permMat_eq_permSum, permMat_eq_permSum,
    ← permSum_equiv finSumFinEquiv M]
  exact permSum_sum_blockLowerTri _ fun i j => h0 i j

/-! ### Valiant's `4 × 4` XOR Gadget (`xorP4`, `spliceXorGadget`, `perm_spliceXorGadget`) -/

/-- Valiant's `4 × 4` integer XOR gadget matrix
`[[0, 1, -1, -1], [1, -1, 1, 1], [0, 1, 1, 2], [0, 1, 3, 0]]` with entries in `{-1, 0, 1, 2, 3}`. -/
def xorP4 (r c : Fin 4) : ℤ :=
  match r.val, c.val with
  | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => 1
  | 2, 1 => 1 | 2, 2 => 1  | 2, 3 => 2
  | 3, 1 => 1 | 3, 2 => 3
  | _, _ => 0

/-- Every entry of `xorP4` has `natAbs ≤ 3`. -/
theorem xorP4_natAbs_le_three (r c : Fin 4) : (xorP4 r c).natAbs ≤ 3 := by
  fin_cases r <;> fin_cases c <;> decide

/-- Computable bridge converting `∑ ρ : Equiv.Perm (Fin 4), F (ρ ·)` into `((allPermFns 4).map F).sum`. -/
private theorem sum_perm_fin4_eq_list (F : (Fin 4 → Fin 4) → ℤ) :
    (∑ ρ : Equiv.Perm (Fin 4), F (fun s => ρ s)) = ((allPermFns 4).map F).sum := by
  have hnd := (mem_allPermFns_iff_bijective (fun x : Fin 4 => x)).2
  rw [← List.sum_toFinset _ hnd]
  let toFunHom : Equiv.Perm (Fin 4) ↪ (Fin 4 → Fin 4) :=
    ⟨fun e => (e : Fin 4 → Fin 4), fun e₁ e₂ h => Equiv.ext (congrFun h)⟩
  have hset : (allPermFns 4).toFinset = Finset.univ.map toFunHom := by
    ext f
    rw [List.mem_toFinset, (mem_allPermFns_iff_bijective f).1, Finset.mem_map]
    exact ⟨fun hb => ⟨Equiv.ofBijective f hb, Finset.mem_univ _, rfl⟩,
      fun ⟨e, _, he⟩ => he ▸ e.bijective⟩
  rw [hset, Finset.sum_map]
  rfl

/-- Six-minor permanent table of `xorP4`, verified by finite kernel computation. -/
private theorem xorP4_minor_sums :
    (∑ ρ : Equiv.Perm (Fin 4),
      xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3)) = 0 ∧
    (∑ ρ : Equiv.Perm (Fin 4),
      if ρ 0 = 3 then xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3) else 0) = 4 ∧
    (∑ ρ : Equiv.Perm (Fin 4),
      if ρ 3 = 0 then xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2) else 0) = 4 ∧
    (∑ ρ : Equiv.Perm (Fin 4),
      if ρ 3 = 3 then xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2) else 0) = 0 ∧
    (∑ ρ : Equiv.Perm (Fin 4),
      if ρ 0 = 0 then xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3) else 0) = 0 ∧
    (∑ ρ : Equiv.Perm (Fin 4),
      if ρ 0 = 3 ∧ ρ 3 = 0 then xorP4 1 (ρ 1) * xorP4 2 (ρ 2) else 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sum_perm_fin4_eq_list fun f =>
      xorP4 0 (f 0) * xorP4 1 (f 1) * xorP4 2 (f 2) * xorP4 3 (f 3)).trans (by decide)
  · exact (sum_perm_fin4_eq_list fun f =>
      if f 0 = 3 then xorP4 1 (f 1) * xorP4 2 (f 2) * xorP4 3 (f 3) else 0).trans (by decide)
  · exact (sum_perm_fin4_eq_list fun f =>
      if f 3 = 0 then xorP4 0 (f 0) * xorP4 1 (f 1) * xorP4 2 (f 2) else 0).trans (by decide)
  · exact (sum_perm_fin4_eq_list fun f =>
      if f 3 = 3 then xorP4 0 (f 0) * xorP4 1 (f 1) * xorP4 2 (f 2) else 0).trans (by decide)
  · exact (sum_perm_fin4_eq_list fun f =>
      if f 0 = 0 then xorP4 1 (f 1) * xorP4 2 (f 2) * xorP4 3 (f 3) else 0).trans (by decide)
  · exact (sum_perm_fin4_eq_list fun f =>
      if f 0 = 3 ∧ f 3 = 0 then xorP4 1 (f 1) * xorP4 2 (f 2) else 0).trans (by decide)

/-- Pin vertex `p` to its weight-`1` self-loop (zeroing all off-diagonal entries in row/col `p`)
and zero the diagonal self-loop at `z`. -/
def pinForceZero {K : Nat} (A : Fin K → Fin K → ℤ) (p z : Fin K) (i j : Fin K) : ℤ :=
  if i = p ∨ j = p then
    if i = p ∧ j = p then 1 else 0
  else if i = z ∧ j = z then
    0
  else
    A i j

/-- Branch-resolved matrix after peeling one XOR gadget between `u` and `c`:
`b = true` forces `u` to self-loop and forbids `c` self-loop; `b = false` forces `c` to self-loop
and forbids `u` self-loop. -/
def pinXorBranch {K : Nat} (A : Fin K → Fin K → ℤ) (u c : Fin K) (b : Bool) :
    Fin K → Fin K → ℤ :=
  if b then pinForceZero A u c else pinForceZero A c u

/-- Sum-type matrix obtained by splicing one `4 × 4` XOR gadget `xorP4` between the self-loops at
`u` and `c` (`u ≠ c`) of `A : Fin K → Fin K → ℤ`. -/
def spliceXorSum {K : Nat} (A : Fin K → Fin K → ℤ) (u c : Fin K) :
    (Fin K ⊕ Fin 4) → (Fin K ⊕ Fin 4) → ℤ
  | .inl i, .inl j => if (i = u ∧ j = u) ∨ (i = c ∧ j = c) then 0 else A i j
  | .inl i, .inr t => if (i = u ∧ t = 3) ∨ (i = c ∧ t = 0) then 1 else 0
  | .inr s, .inl j => if (s = 0 ∧ j = u) ∨ (s = 3 ∧ j = c) then 1 else 0
  | .inr s, .inr t => xorP4 s t

/-- `(K + 4) × (K + 4)` integer matrix splicing one Valiant `4 × 4` XOR gadget between `u` and `c`. -/
def spliceXorGadget {K : Nat} (A : Fin K → Fin K → ℤ) (u c : Fin K) :
    Fin (K + 4) → Fin (K + 4) → ℤ :=
  fun i j => spliceXorSum A u c (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Nonzero-weight permutations of `spliceXorSum A u c` only cross `Fin K ↔ Fin 4` along the four
gadget attachment edges `(u, g_3)`, `(c, g_0)`, `(g_0, u)`, `(g_3, c)`. -/
private theorem spliceXorSum_edges {K : Nat} {A : Fin K → Fin K → ℤ} {u c : Fin K}
    {σ : Equiv.Perm (Fin K ⊕ Fin 4)}
    (hnz : (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) ≠ 0) :
    (∀ x : Fin K, (σ (.inl x)).isLeft = true ∨
      (x = u ∧ σ (.inl u) = .inr 3) ∨ (x = c ∧ σ (.inl c) = .inr 0)) ∧
    (∀ s : Fin 4, (σ (.inr s)).isRight = true ∨
      (s = 0 ∧ σ (.inr 0) = .inl u) ∨ (s = 3 ∧ σ (.inr 3) = .inl c)) := by
  have hfac : ∀ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z) ≠ 0 := fun z hz0 =>
    hnz (Finset.prod_eq_zero (Finset.mem_univ z) hz0)
  constructor
  · intro x
    rcases hs : σ (.inl x) with y | t
    · exact Or.inl rfl
    · have hf := hfac (.inl x)
      rw [hs] at hf
      dsimp only [spliceXorSum] at hf
      by_cases h1 : (x = u ∧ t = 3) ∨ (x = c ∧ t = 0)
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hs⟩)
        · exact Or.inr (Or.inr ⟨rfl, hs⟩)
      · simp [h1] at hf
  · intro s
    rcases hs : σ (.inr s) with y | t
    · have hf := hfac (.inr s)
      rw [hs] at hf
      dsimp only [spliceXorSum] at hf
      by_cases h1 : (s = 0 ∧ y = u) ∨ (s = 3 ∧ y = c)
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hs⟩)
        · exact Or.inr (Or.inr ⟨rfl, hs⟩)
      · simp [h1] at hf
    · exact Or.inl rfl

/-- Crossing-signature `(bu, bc, b0, b3)` of a permutation `σ : Equiv.Perm (Fin K ⊕ Fin 4)`. -/
private def xorCrossSig {K : Nat} (u c : Fin K) (σ : Equiv.Perm (Fin K ⊕ Fin 4)) :
    Bool × Bool × Bool × Bool :=
  (decide (σ (.inl u) = .inr 3),
   decide (σ (.inl c) = .inr 0),
   decide (σ (.inr 0) = .inl u),
   decide (σ (.inr 3) = .inl c))

/-- Every nonzero-weight permutation has equal incoming and outgoing gadget edge counts. -/
private theorem spliceXorSum_sig_balanced {K : Nat} {A : Fin K → Fin K → ℤ} {u c : Fin K}
    (huc : u ≠ c) {σ : Equiv.Perm (Fin K ⊕ Fin 4)}
    (hnz : (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) ≠ 0) :
    let s := xorCrossSig u c σ
    (if s.1 then 1 else 0) + (if s.2.1 then 1 else 0) =
      (if s.2.2.1 then 1 else 0) + (if s.2.2.2 then 1 else 0) := by
  obtain ⟨hL, hR⟩ := spliceXorSum_edges hnz
  have hcard_tot :
      (Finset.univ.filter fun z : Fin K ⊕ Fin 4 => (σ z).isRight).card = 4 := by
    have himg : (Finset.univ.filter fun z : Fin K ⊕ Fin 4 => (σ z).isRight).map σ.toEmbedding =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hw : σ z with a | t
        · rw [hw] at hz; cases hz
        · exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨σ.symm (.inr t), by simp, σ.apply_symm_apply _⟩
    have hc := congrArg Finset.card himg
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using hc
  let fRight : Fin K ⊕ Fin 4 → Nat := fun z => if (σ z).isRight then 1 else 0
  have hsum4 : (∑ z : Fin K ⊕ Fin 4, fRight z) = 4 :=
    (Finset.card_filter (fun z : Fin K ⊕ Fin 4 => (σ z).isRight) Finset.univ).symm.trans hcard_tot
  rw [Fintype.sum_sum_type] at hsum4
  have hsumL : (∑ x : Fin K, fRight (.inl x)) =
      (if decide (σ (.inl u) = .inr 3) then 1 else 0) +
      (if decide (σ (.inl c) = .inr 0) then 1 else 0) := by
    have hsub : (∑ x : Fin K, fRight (.inl x)) =
        ∑ x ∈ ({u, c} : Finset (Fin K)), fRight (.inl x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hxu : x ≠ u := fun h => hx (by simp [h])
      have hxc : x ≠ c := fun h => hx (by simp [h])
      rcases hL x with hl | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · dsimp only [fRight]
        rcases hs : σ (.inl x) with a | t
        · rfl
        · rw [hs] at hl; cases hl
      · exact absurd rfl hxu
      · exact absurd rfl hxc
    rw [hsub, Finset.sum_pair huc]
    congr 1
    · dsimp only [fRight]
      rcases hL u with hl | ⟨_, hu3⟩ | ⟨rfl, _⟩
      · rcases hs : σ (.inl u) with a | t
        · simp
        · rw [hs] at hl; cases hl
      · simp [hu3]
      · exact absurd rfl huc
    · dsimp only [fRight]
      rcases hL c with hl | ⟨rfl, _⟩ | ⟨_, hc0⟩
      · rcases hs : σ (.inl c) with a | t
        · simp
        · rw [hs] at hl; cases hl
      · exact absurd rfl huc.symm
      · simp [hc0]
  have hsumR : (∑ s : Fin 4, fRight (.inr s)) =
      (if decide (σ (.inr 0) = .inl u) then 0 else 1) + 1 + 1 +
      (if decide (σ (.inr 3) = .inl c) then 0 else 1) := by
    rw [Fin.sum_univ_four]
    have h1 : fRight (.inr 1) = 1 := by
      rcases hR 1 with hr | ⟨h, _⟩ | ⟨h, _⟩
      · dsimp [fRight]; simp [hr]
      · cases h
      · cases h
    have h2 : fRight (.inr 2) = 1 := by
      rcases hR 2 with hr | ⟨h, _⟩ | ⟨h, _⟩
      · dsimp [fRight]; simp [hr]
      · cases h
      · cases h
    have h0 : fRight (.inr 0) = if decide (σ (.inr 0) = .inl u) then 0 else 1 := by
      rcases hR 0 with hr | ⟨_, h0u⟩ | ⟨h, _⟩
      · have hne : σ (.inr 0) ≠ .inl u := fun he => by rw [he] at hr; cases hr
        dsimp [fRight]; simp [hr, hne]
      · dsimp [fRight]; simp [h0u]
      · cases h
    have h3 : fRight (.inr 3) = if decide (σ (.inr 3) = .inl c) then 0 else 1 := by
      rcases hR 3 with hr | ⟨h, _⟩ | ⟨_, h3c⟩
      · have hne : σ (.inr 3) ≠ .inl c := fun he => by rw [he] at hr; cases hr
        dsimp [fRight]; simp [hr, hne]
      · cases h
      · dsimp [fRight]; simp [h3c]
    rw [h0, h1, h2, h3]
  rw [hsumL, hsumR] at hsum4
  dsimp only [xorCrossSig]
  have hbool : ∀ b1 b2 b3 b4 : Bool,
      (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        ((if b3 then 0 else 1) + 1 + 1 + (if b4 then 0 else 1)) = 4 →
      (if b1 then 1 else 0) + (if b2 then 1 else 0) =
        (if b3 then 1 else 0) + (if b4 then 1 else 0) := by decide
  exact hbool _ _ _ _ hsum4

/-- Product of `Fin 4` factors in `∏ s : Fin 4, f s` expanded into `f 0 * f 1 * f 2 * f 3`. -/
private theorem prod_fin4 {R : Type} [CommMonoid R] (f : Fin 4 → R) :
    (∏ s : Fin 4, f s) = f 0 * f 1 * f 2 * f 3 :=
  Fin.prod_univ_four f

/-- Helper evaluating a single signature slice `sig = target` via an involution `π` when the
`Fin 4` gadget sum vanishes. -/
private theorem spliceXorSum_slice_zero {K : Nat} (A : Fin K → Fin K → ℤ) {u c : Fin K}
    (target : Bool × Bool × Bool × Bool)
    (π : Equiv.Perm (Fin K ⊕ Fin 4))
    (Q4 : Equiv.Perm (Fin 4) → Prop) [DecidablePred Q4]
    (QK : Equiv.Perm (Fin K) → Prop) [DecidablePred QK]
    (g4 : Equiv.Perm (Fin 4) → ℤ) (gK : Equiv.Perm (Fin K) → ℤ)
    (hcov : ∀ σ : Equiv.Perm (Fin K ⊕ Fin 4),
      xorCrossSig u c σ = target →
      (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) ≠ 0 →
      ∃ p : Equiv.Perm (Fin K) × Equiv.Perm (Fin 4),
        QK p.1 ∧ Q4 p.2 ∧ shiftedSumCongrEmb π p = σ)
    (hfac : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      QK τ → Q4 ρ →
      (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (shiftedSumCongrEmb π (τ, ρ) z)) =
        g4 ρ * gK τ)
    (hzero4 : (∑ ρ : Equiv.Perm (Fin 4), if Q4 ρ then g4 ρ else 0) = 0)
    (hsig_det : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      QK τ → Q4 ρ → xorCrossSig u c (shiftedSumCongrEmb π (τ, ρ)) = target) :
    (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = target),
      ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
  let S := (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin 4) =>
    QK p.1 ∧ Q4 p.2).map (shiftedSumCongrEmb π)
  have hsub :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = target),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) =
      ∑ σ ∈ S, ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z) := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro σ hσ hnotS
      by_contra hnz
      obtain ⟨_, hsig⟩ := Finset.mem_filter.mp hσ
      obtain ⟨p, hk, h4, hp⟩ := hcov σ hsig hnz
      exact hnotS (Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hk, h4⟩, hp⟩)
    · intro σ hS hnotF
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_map.mp hS
      obtain ⟨_, hk, h4⟩ := Finset.mem_filter.mp hp_mem
      have hmemF : shiftedSumCongrEmb π p ∈
          Finset.univ.filter (fun σ => xorCrossSig u c σ = target) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig_det p.1 p.2 hk h4⟩
      exact absurd hmemF hnotF
    · intro _ _ _; rfl
  rw [hsub, Finset.sum_map, Finset.sum_filter, Fintype.sum_prod_type]
  have hrw : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      (if QK τ ∧ Q4 ρ then
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (shiftedSumCongrEmb π (τ, ρ) z) else 0) =
      (if QK τ then gK τ else 0) * (if Q4 ρ then g4 ρ else 0) := by
    intro τ ρ
    by_cases hk : QK τ <;> by_cases h4 : Q4 ρ
    · simp only [hk, h4, and_self, ↓reduceIte, hfac τ ρ hk h4, mul_comm]
    · simp [hk, h4]
    · simp [hk, h4]
    · simp [hk, h4]
  simp_rw [hrw, ← Finset.sum_mul_sum, hzero4, mul_zero]

/-- Helper evaluating a productive signature slice (`(T,F,T,F)` or `(F,T,F,T)`) with gadget factor `4`. -/
private theorem spliceXorSum_slice_four {K : Nat} (A : Fin K → Fin K → ℤ) {u c : Fin K}
    (target : Bool × Bool × Bool × Bool)
    (π : Equiv.Perm (Fin K ⊕ Fin 4))
    (Q4 : Equiv.Perm (Fin 4) → Prop) [DecidablePred Q4]
    (QK : Equiv.Perm (Fin K) → Prop) [DecidablePred QK]
    (g4 : Equiv.Perm (Fin 4) → ℤ) (P : Fin K → Fin K → ℤ)
    (hcov : ∀ σ : Equiv.Perm (Fin K ⊕ Fin 4),
      xorCrossSig u c σ = target →
      (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) ≠ 0 →
      ∃ p : Equiv.Perm (Fin K) × Equiv.Perm (Fin 4),
        QK p.1 ∧ Q4 p.2 ∧ shiftedSumCongrEmb π p = σ)
    (hsig_det : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      QK τ → Q4 ρ → xorCrossSig u c (shiftedSumCongrEmb π (τ, ρ)) = target)
    (hfac : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      QK τ → Q4 ρ →
      (∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (shiftedSumCongrEmb π (τ, ρ) z)) =
        g4 ρ * (∏ x : Fin K, P x (τ x)))
    (hP_supp : ∀ τ : Equiv.Perm (Fin K), ¬ QK τ → (∏ x : Fin K, P x (τ x)) = 0)
    (hfour : (∑ ρ : Equiv.Perm (Fin 4), if Q4 ρ then g4 ρ else 0) = 4) :
    (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = target),
      ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 4 * permSum P := by
  let S := (Finset.univ.filter fun p : Equiv.Perm (Fin K) × Equiv.Perm (Fin 4) =>
    QK p.1 ∧ Q4 p.2).map (shiftedSumCongrEmb π)
  have hsub :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = target),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) =
      ∑ σ ∈ S, ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z) := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro σ hσ hnotS
      by_contra hnz
      obtain ⟨_, hsig⟩ := Finset.mem_filter.mp hσ
      obtain ⟨p, hk, h4, hp⟩ := hcov σ hsig hnz
      exact hnotS (Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hk, h4⟩, hp⟩)
    · intro σ hS hnotF
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_map.mp hS
      obtain ⟨_, hk, h4⟩ := Finset.mem_filter.mp hp_mem
      have hmemF : shiftedSumCongrEmb π p ∈
          Finset.univ.filter (fun σ => xorCrossSig u c σ = target) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig_det p.1 p.2 hk h4⟩
      exact absurd hmemF hnotF
    · intro _ _ _; rfl
  rw [hsub, Finset.sum_map, Finset.sum_filter, Fintype.sum_prod_type]
  have hrw : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
      (if QK τ ∧ Q4 ρ then
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (shiftedSumCongrEmb π (τ, ρ) z) else 0) =
      (if Q4 ρ then g4 ρ else 0) * (∏ x : Fin K, P x (τ x)) := by
    intro τ ρ
    by_cases hk : QK τ <;> by_cases h4 : Q4 ρ
    · simp only [hk, h4, and_self, ↓reduceIte, hfac τ ρ hk h4]
    · simp [hk, h4]
    · simp [hk, h4, hP_supp τ hk]
    · simp [hk, h4]
  simp_rw [hrw]
  rw [Finset.sum_comm, ← Finset.sum_mul_sum, hfour]
  rfl

/-- Swap helper: `swap (.inr s) (.inl w)` fixes `.inl x` whenever `x ≠ w`. -/
private theorem swap_inr_inl_inl {K : Nat} (s : Fin 4) (w x : Fin K) (hxw : x ≠ w) :
    Equiv.swap (Sum.inr s) (Sum.inl w) (Sum.inl x) = Sum.inl x :=
  Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr fun h => hxw (Sum.inl.inj h)

/-- Swap helper: `swap (.inr s) (.inl w)` fixes `.inr t` whenever `t ≠ s`. -/
private theorem swap_inr_inl_inr {K : Nat} (s t : Fin 4) (w : Fin K) (hts : t ≠ s) :
    Equiv.swap (Sum.inr s) (Sum.inl w) (Sum.inr t) = Sum.inr t :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hts (Sum.inr.inj h)) Sum.inr_ne_inl

/-- **Valiant XOR Gadget Permanent Identity (`perm_spliceXorGadget`):**
For any `K × K` integer matrix `A` and distinct vertices `u ≠ c` in `Fin K`,
`permMat (K + 4) (spliceXorGadget A u c) =
  4 * permMat K (pinXorBranch A u c true) + 4 * permMat K (pinXorBranch A u c false)`. -/
theorem perm_spliceXorGadget {K : Nat} (A : Fin K → Fin K → ℤ) {u c : Fin K} (huc : u ≠ c) :
    permMat (K + 4) (spliceXorGadget A u c) =
      4 * permMat K (pinXorBranch A u c true) +
      4 * permMat K (pinXorBranch A u c false) := by
  rw [permMat_eq_permSum, permMat_eq_permSum, permMat_eq_permSum]
  unfold spliceXorGadget
  rw [permSum_equiv finSumFinEquiv.symm (spliceXorSum A u c)]
  unfold permSum pinXorBranch
  simp only [↓reduceIte, Bool.false_eq_true]
  obtain ⟨hm0, hm_u, hm_c, hm_uc1, hm_uc2, hm_both⟩ := xorP4_minor_sums
  -- Partition `Equiv.Perm (Fin K ⊕ Fin 4)` by `xorCrossSig u c σ`
  have hpart :
      (∑ σ : Equiv.Perm (Fin K ⊕ Fin 4), ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) =
      ∑ s : Bool × Bool × Bool × Bool,
        ∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = s),
          ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z) := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ fun _ _ => rfl
      ext σ; simp
    · intro s₁ _ s₂ _ hne t ht1 ht2 σ hσ
      have h1 := (Finset.mem_filter.mp (ht1 hσ)).2
      have h2 := (Finset.mem_filter.mp (ht2 hσ)).2
      exact False.elim (hne (h1.symm.trans h2))
  rw [hpart]
  -- Unbalanced signatures vanish immediately by `spliceXorSum_sig_balanced`
  have hunbal : ∀ s : Bool × Bool × Bool × Bool,
      (if s.1 then 1 else 0) + (if s.2.1 then 1 else 0) ≠
        (if s.2.2.1 then 1 else 0) + (if s.2.2.2 then 1 else 0) →
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = s),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
    intro s hs
    refine Finset.sum_eq_zero fun σ hσ => ?_
    by_contra hnz
    have hb := spliceXorSum_sig_balanced huc hnz
    dsimp only at hb
    rw [(Finset.mem_filter.mp hσ).2] at hb
    exact hs hb
  -- 1. Signature `(false, false, false, false)` -> 0
  have hs_ffff :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (false, false, false, false)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
    refine spliceXorSum_slice_zero A (false, false, false, false) 1
      (fun ρ => ρ 0 ≠ 0 ∧ ρ 3 ≠ 3) (fun τ => τ u ≠ u ∧ τ c ≠ c)
      (fun ρ => xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3))
      (fun τ => ∏ x : Fin K, spliceXorSum A u c (.inl x) (.inl (τ x)))
      (fun σ hsig hnz => ?_) (fun τ ρ _ _ => ?_) ?_ (fun τ ρ _ _ => ?_)
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_false_iff_not] at hsig
      obtain ⟨hu3, hc0, h0u, h3c⟩ := hsig
      have hallL : ∀ x : Fin K, (σ (.inl x)).isLeft = true := fun x => by
        rcases hL x with hl | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hl
        · exact absurd h hu3
        · exact absurd h hc0
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft σ).mpr hallL
      have hfac_ne : ∀ z, spliceXorSum A u c z (σ z) ≠ 0 := fun z hz =>
        hnz (Finset.prod_eq_zero (Finset.mem_univ z) hz)
      have htu : τ u ≠ u := fun h => by
        have := hfac_ne (.inl u); rw [← hp] at this
        simp [spliceXorSum, h] at this
      have htc : τ c ≠ c := fun h => by
        have := hfac_ne (.inl c); rw [← hp] at this
        simp [spliceXorSum, h] at this
      have hr0 : ρ 0 ≠ 0 := fun h => by
        have := hfac_ne (.inr 0); rw [← hp] at this
        simp [spliceXorSum, xorP4, h] at this
      have hr3 : ρ 3 ≠ 3 := fun h => by
        have := hfac_ne (.inr 3); rw [← hp] at this
        simp [spliceXorSum, xorP4, h] at this
      exact ⟨(τ, ρ), ⟨htu, htc⟩, ⟨hr0, hr3⟩, by simp [shiftedSumCongrEmb, hp]⟩
    · rw [shiftedSumCongrEmb_apply, one_mul, Fintype.prod_sum_type, mul_comm, prod_fin4]
      rfl
    · refine (Finset.sum_congr rfl fun ρ _ => ?_).trans hm0
      split_ifs with h4
      · rfl
      · by_cases h0 : ρ 0 = 0
        · rw [h0, show xorP4 0 0 = 0 from rfl]; ring
        · have h3 : ρ 3 = 3 := by tauto
          rw [h3, show xorP4 3 3 = 0 from rfl]; ring
    · simp only [xorCrossSig, shiftedSumCongrEmb_apply, one_mul, Prod.mk.injEq,
        decide_eq_false_iff_not, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  -- 2. Signature `(true, false, false, true)` -> 0 (`u -> g_3 -> c`)
  have hs_tfft :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (true, false, false, true)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
    let π := Equiv.swap (Sum.inr (3 : Fin 4)) (Sum.inl c)
    have hsig_tfft : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
        τ u = c → ρ 3 = 3 →
        xorCrossSig u c (π * Equiv.Perm.sumCongr τ ρ) = (true, false, false, true) := by
      intro τ ρ htu hr3
      have hc_ne : τ c ≠ c := fun hcc => huc (τ.injective (htu.trans hcc.symm))
      have hr0_ne : ρ 0 ≠ 3 := fun h03 => absurd (ρ.injective (h03.trans hr3.symm)) (by decide)
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      dsimp only [π, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [htu, hr3, Equiv.swap_apply_right, Equiv.swap_apply_left,
        swap_inr_inl_inl 3 c (τ c) hc_ne, swap_inr_inl_inr 3 (ρ 0) c hr0_ne]
      exact ⟨rfl, Sum.inl_ne_inr, Sum.inr_ne_inl, rfl⟩
    refine spliceXorSum_slice_zero A (true, false, false, true) π
      (fun ρ => ρ 3 = 3) (fun τ => τ u = c)
      (fun ρ => xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2))
      (fun τ => ∏ x : Fin K, if x = u then 1 else spliceXorSum A u c (.inl x) (.inl (τ x)))
      (fun σ hsig hnz => ?_) (fun τ ρ hk h4 => ?_) hm_uc1
      (fun τ ρ htu hr3 => by rw [shiftedSumCongrEmb_apply]; exact hsig_tfft τ ρ htu hr3)
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hsig
      obtain ⟨hu3, hc0, _, h3c⟩ := hsig
      have hallL : ∀ x : Fin K, ((π * σ) (.inl x)).isLeft = true := fun x => by
        dsimp only [Equiv.Perm.mul_apply, π]
        by_cases hxu : x = u
        · subst hxu; rw [hu3, Equiv.swap_apply_left]; rfl
        · rcases hL x with hl | ⟨rfl, _⟩ | ⟨rfl, h⟩
          · rcases hs : σ (.inl x) with y | t
            · have hyc : y ≠ c := fun hy => by
                subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h3c.symm))
              rw [swap_inr_inl_inl 3 c y hyc]; rfl
            · rw [hs] at hl; cases hl
          · exact absurd rfl hxu
          · exact absurd h hc0
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft (π * σ)).mpr hallL
      have hσ_eq : π * Equiv.Perm.sumCongr τ ρ = σ := by
        rw [hp]; ext z; simp [π]
      have htu : τ u = c := by
        have h1 := Equiv.congr_fun hp (.inl u)
        simp [π, hu3] at h1; exact h1
      have hr3 : ρ 3 = 3 := by
        have h1 := Equiv.congr_fun hp (.inr 3)
        simp [π, h3c] at h1; exact h1
      exact ⟨(τ, ρ), htu, hr3, hσ_eq⟩
    · rw [shiftedSumCongrEmb_apply, Fintype.prod_sum_type, mul_comm, prod_fin4]
      congr 1
      · have hr0 : ρ 0 ≠ 3 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        have hr1 : ρ 1 ≠ 3 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        have hr2 : ρ 2 ≠ 3 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, π]
        rw [h4, Equiv.swap_apply_left,
          swap_inr_inl_inr 3 (ρ 0) c hr0,
          swap_inr_inl_inr 3 (ρ 1) c hr1,
          swap_inr_inl_inr 3 (ρ 2) c hr2]
        simp [spliceXorSum]
      · refine Fintype.prod_congr _ _ fun x => ?_
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, π]
        by_cases hxu : x = u
        · subst hxu; rw [hk, Equiv.swap_apply_right]; simp [spliceXorSum]
        · have htx_ne : τ x ≠ c := fun hxc => hxu (τ.injective (hxc.trans hk.symm))
          rw [swap_inr_inl_inl 3 c (τ x) htx_ne]; simp only [hxu, ↓reduceIte]
  -- 3. Signature `(false, true, true, false)` -> 0 (`c -> g_0 -> u`)
  have hs_fttf :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (false, true, true, false)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
    let π := Equiv.swap (Sum.inr (0 : Fin 4)) (Sum.inl u)
    have hsig_fttf : ∀ (τ : Equiv.Perm (Fin K)) (ρ : Equiv.Perm (Fin 4)),
        τ c = u → ρ 0 = 0 →
        xorCrossSig u c (π * Equiv.Perm.sumCongr τ ρ) = (false, true, true, false) := by
      intro τ ρ htc hr0
      have hu_ne : τ u ≠ u := fun huu => huc (τ.injective (huu.trans htc.symm))
      have hr3_ne : ρ 3 ≠ 0 := fun h30 => absurd (ρ.injective (h30.trans hr0.symm)) (by decide)
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      dsimp only [π, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [htc, hr0, Equiv.swap_apply_right, Equiv.swap_apply_left,
        swap_inr_inl_inl 0 u (τ u) hu_ne, swap_inr_inl_inr 0 (ρ 3) u hr3_ne]
      exact ⟨Sum.inl_ne_inr, rfl, rfl, Sum.inr_ne_inl⟩
    refine spliceXorSum_slice_zero A (false, true, true, false) π
      (fun ρ => ρ 0 = 0) (fun τ => τ c = u)
      (fun ρ => xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3))
      (fun τ => ∏ x : Fin K, if x = c then 1 else spliceXorSum A u c (.inl x) (.inl (τ x)))
      (fun σ hsig hnz => ?_) (fun τ ρ hk h4 => ?_) hm_uc2
      (fun τ ρ htc hr0 => by rw [shiftedSumCongrEmb_apply]; exact hsig_fttf τ ρ htc hr0)
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hsig
      obtain ⟨hu3, hc0, h0u, _⟩ := hsig
      have hallL : ∀ x : Fin K, ((π * σ) (.inl x)).isLeft = true := fun x => by
        dsimp only [Equiv.Perm.mul_apply, π]
        by_cases hxc : x = c
        · subst hxc; rw [hc0, Equiv.swap_apply_left]; rfl
        · rcases hL x with hl | ⟨rfl, h⟩ | ⟨rfl, _⟩
          · rcases hs : σ (.inl x) with y | t
            · have hyu : y ≠ u := fun hy => by
                subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h0u.symm))
              rw [swap_inr_inl_inl 0 u y hyu]; rfl
            · rw [hs] at hl; cases hl
          · exact absurd h hu3
          · exact absurd rfl hxc
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft (π * σ)).mpr hallL
      have hσ_eq : π * Equiv.Perm.sumCongr τ ρ = σ := by
        rw [hp]; ext z; simp [π]
      have htc : τ c = u := by
        have h1 := Equiv.congr_fun hp (.inl c)
        simp [π, hc0] at h1; exact h1
      have hr0 : ρ 0 = 0 := by
        have h1 := Equiv.congr_fun hp (.inr 0)
        simp [π, h0u] at h1; exact h1
      exact ⟨(τ, ρ), htc, hr0, hσ_eq⟩
    · rw [shiftedSumCongrEmb_apply, Fintype.prod_sum_type, mul_comm, prod_fin4]
      congr 1
      · have hr1 : ρ 1 ≠ 0 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        have hr2 : ρ 2 ≠ 0 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        have hr3 : ρ 3 ≠ 0 := fun h => absurd (ρ.injective (h.trans h4.symm)) (by decide)
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, π]
        rw [h4, Equiv.swap_apply_left,
          swap_inr_inl_inr 0 (ρ 1) u hr1,
          swap_inr_inl_inr 0 (ρ 2) u hr2,
          swap_inr_inl_inr 0 (ρ 3) u hr3]
        simp [spliceXorSum]
      · refine Fintype.prod_congr _ _ fun x => ?_
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, π]
        by_cases hxc : x = c
        · subst hxc; rw [hk, Equiv.swap_apply_right]; simp [spliceXorSum]
        · have htx_ne : τ x ≠ u := fun hxu => hxc (τ.injective (hxu.trans hk.symm))
          rw [swap_inr_inl_inl 0 u (τ x) htx_ne]; simp only [hxc, ↓reduceIte]
  -- 4. Signature `(true, true, true, true)` -> 0 (both enter and exit)
  have hs_tttt :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (true, true, true, true)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) = 0 := by
    let πu := Equiv.swap (Sum.inr (3 : Fin 4)) (Sum.inl u)
    let πc := Equiv.swap (Sum.inr (0 : Fin 4)) (Sum.inl c)
    let π := πu * πc
    have hπ_inv : ∀ z : Fin K ⊕ Fin 4, π (π z) = z := by
      intro z
      dsimp only [π, πu, πc, Equiv.Perm.mul_apply]
      by_cases h1 : z = .inr 0
      · subst h1
        rw [Equiv.swap_apply_left, swap_inr_inl_inl 3 u c huc.symm,
          Equiv.swap_apply_right, swap_inr_inl_inr 3 0 u (by decide)]
      · by_cases h2 : z = .inl c
        · subst h2
          rw [Equiv.swap_apply_right, swap_inr_inl_inr 3 0 u (by decide),
            Equiv.swap_apply_left, swap_inr_inl_inl 3 u c huc.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          by_cases h3 : z = .inr 3
          · subst h3
            rw [Equiv.swap_apply_left, swap_inr_inl_inl 0 c u huc, Equiv.swap_apply_right]
          · by_cases h4 : z = .inl u
            · subst h4
              rw [Equiv.swap_apply_right, swap_inr_inl_inr 0 3 c (by decide),
                Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne h3 h4,
                Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne h3 h4]
    refine spliceXorSum_slice_zero A (true, true, true, true) π
      (fun ρ => ρ 0 = 3 ∧ ρ 3 = 0) (fun τ => τ u = u ∧ τ c = c)
      (fun ρ => xorP4 1 (ρ 1) * xorP4 2 (ρ 2))
      (fun τ => ∏ x : Fin K, if x = u ∨ x = c then 1 else spliceXorSum A u c (.inl x) (.inl (τ x)))
      (fun σ hsig hnz => ?_) (fun τ ρ ⟨htu, htc⟩ ⟨hr0, hr3⟩ => ?_) hm_both
      (fun τ ρ ⟨htu, htc⟩ ⟨hr0, hr3⟩ => ?_)
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq] at hsig
      obtain ⟨hu3, hc0, h0u, h3c⟩ := hsig
      have hallL : ∀ x : Fin K, ((π * σ) (.inl x)).isLeft = true := fun x => by
        dsimp only [Equiv.Perm.mul_apply, π, πu, πc]
        by_cases hxu : x = u
        · subst x
          rw [hu3, swap_inr_inl_inr 0 3 c (by decide), Equiv.swap_apply_left]
          rfl
        · by_cases hxc : x = c
          · subst x
            rw [hc0, Equiv.swap_apply_left, swap_inr_inl_inl 3 u c huc.symm]
            rfl
          · rcases hL x with hl | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rcases hs : σ (.inl x) with y | t
              · have hyu : y ≠ u := fun hy => by
                  subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h0u.symm))
                have hyc : y ≠ c := fun hy => by
                  subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h3c.symm))
                rw [swap_inr_inl_inl 0 c y hyc, swap_inr_inl_inl 3 u y hyu]
                rfl
              · rw [hs] at hl; cases hl
            · exact absurd rfl hxu
            · exact absurd rfl hxc
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft (π * σ)).mpr hallL
      have hσ_eq : π * Equiv.Perm.sumCongr τ ρ = σ := by
        rw [hp]; ext z; exact hπ_inv (σ z)
      have htu : τ u = u := by
        have h1 := Equiv.congr_fun hp (.inl u)
        dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.mul_apply, π, πu, πc] at h1
        rw [hu3, swap_inr_inl_inr 0 3 c (by decide), Equiv.swap_apply_left] at h1
        exact Sum.inl.inj h1
      have htc : τ c = c := by
        have h1 := Equiv.congr_fun hp (.inl c)
        dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.mul_apply, π, πu, πc] at h1
        rw [hc0, Equiv.swap_apply_left, swap_inr_inl_inl 3 u c huc.symm] at h1
        exact Sum.inl.inj h1
      have hr0 : ρ 0 = 3 := by
        have h1 := Equiv.congr_fun hp (.inr 0)
        dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.mul_apply, π, πu, πc] at h1
        rw [h0u, swap_inr_inl_inl 0 c u huc, Equiv.swap_apply_right] at h1
        exact Sum.inr.inj h1
      have hr3 : ρ 3 = 0 := by
        have h1 := Equiv.congr_fun hp (.inr 3)
        dsimp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.mul_apply, π, πu, πc] at h1
        rw [h3c, Equiv.swap_apply_right, swap_inr_inl_inr 3 0 u (by decide)] at h1
        exact Sum.inr.inj h1
      exact ⟨(τ, ρ), ⟨htu, htc⟩, ⟨hr0, hr3⟩, hσ_eq⟩
    · rw [shiftedSumCongrEmb_apply, Fintype.prod_sum_type, mul_comm, prod_fin4]
      congr 1
      · have hr10 : ρ 1 ≠ 0 := fun h => absurd (ρ.injective (h.trans hr3.symm)) (by decide)
        have hr13 : ρ 1 ≠ 3 := fun h => absurd (ρ.injective (h.trans hr0.symm)) (by decide)
        have hr20 : ρ 2 ≠ 0 := fun h => absurd (ρ.injective (h.trans hr3.symm)) (by decide)
        have hr23 : ρ 2 ≠ 3 := fun h => absurd (ρ.injective (h.trans hr0.symm)) (by decide)
        dsimp only [π, πu, πc, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr]
        rw [hr0, hr3,
          swap_inr_inl_inr 0 3 c (by decide), Equiv.swap_apply_left, Equiv.swap_apply_left,
          swap_inr_inl_inl 3 u c huc.symm,
          swap_inr_inl_inr 0 (ρ 1) c hr10, swap_inr_inl_inr 3 (ρ 1) u hr13,
          swap_inr_inl_inr 0 (ρ 2) c hr20, swap_inr_inl_inr 3 (ρ 2) u hr23]
        simp [spliceXorSum]
      · refine Fintype.prod_congr _ _ fun x => ?_
        by_cases hxu : x = u
        · subst x
          dsimp only [π, πu, πc, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
          rw [htu, swap_inr_inl_inl 0 c u huc, Equiv.swap_apply_right]
          simp [spliceXorSum]
        · by_cases hxc : x = c
          · subst x
            dsimp only [π, πu, πc, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
            rw [htc, Equiv.swap_apply_right, swap_inr_inl_inr 3 0 u (by decide)]
            simp [spliceXorSum, huc.symm]
          · have htxu : τ x ≠ u := fun h => hxu (τ.injective (h.trans htu.symm))
            have htxc : τ x ≠ c := fun h => hxc (τ.injective (h.trans htc.symm))
            dsimp only [π, πu, πc, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
            rw [swap_inr_inl_inl 0 c (τ x) htxc, swap_inr_inl_inl 3 u (τ x) htxu]
            simp only [hxu, hxc, or_self, ↓reduceIte]
    · rw [shiftedSumCongrEmb_apply]
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq]
      dsimp only [π, πu, πc, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, Sum.map_inr]
      rw [htu, htc, hr0, hr3,
        swap_inr_inl_inl 0 c u huc, Equiv.swap_apply_right, Equiv.swap_apply_right,
        swap_inr_inl_inr 3 0 u (by decide), swap_inr_inl_inr 0 3 c (by decide),
        Equiv.swap_apply_left, Equiv.swap_apply_left, swap_inr_inl_inl 3 u c huc.symm]
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- 5. Productive signature `(true, false, true, false)` -> `4 * permSum (pinForceZero A u c)`
  have hs_tftf :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (true, false, true, false)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) =
      4 * ∑ τ : Equiv.Perm (Fin K), ∏ x : Fin K, pinForceZero A u c x (τ x) := by
    let π := Equiv.swap (Sum.inr (3 : Fin 4)) (Sum.inl u)
    refine spliceXorSum_slice_four A (true, false, true, false) π
      (fun ρ => ρ 0 = 3) (fun τ => τ u = u)
      (fun ρ => xorP4 1 (ρ 1) * xorP4 2 (ρ 2) * xorP4 3 (ρ 3))
      (pinForceZero A u c)
      (fun σ hsig hnz => ?_) (fun τ ρ htu hr0 => ?_) (fun τ ρ htu hr0 => ?_)
      (fun τ hnotu => ?_) hm_u
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hsig
      obtain ⟨hu3, hc0, h0u, _⟩ := hsig
      have hallL : ∀ x : Fin K, ((π * σ) (.inl x)).isLeft = true := fun x => by
        dsimp only [Equiv.Perm.mul_apply, π]
        by_cases hxu : x = u
        · subst hxu; rw [hu3, Equiv.swap_apply_left]; rfl
        · rcases hL x with hl | ⟨rfl, _⟩ | ⟨rfl, h⟩
          · rcases hs : σ (.inl x) with y | t
            · have hyu : y ≠ u := fun hy => by
                subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h0u.symm))
              rw [swap_inr_inl_inl 3 u y hyu]; rfl
            · rw [hs] at hl; cases hl
          · exact absurd rfl hxu
          · exact absurd h hc0
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft (π * σ)).mpr hallL
      have hσ_eq : π * Equiv.Perm.sumCongr τ ρ = σ := by
        rw [hp]; ext z; simp [π]
      have htu : τ u = u := by
        have h1 := Equiv.congr_fun hp (.inl u)
        simp [π, hu3] at h1; exact h1
      have hr0 : ρ 0 = 3 := by
        have h1 := Equiv.congr_fun hp (.inr 0)
        simp [π, h0u] at h1; exact h1
      exact ⟨(τ, ρ), htu, hr0, hσ_eq⟩
    · have htc_ne : τ c ≠ u := fun hcu => huc.symm (τ.injective (hcu.trans htu.symm))
      have hr3_ne : ρ 3 ≠ 3 := fun h33 => absurd (ρ.injective (h33.trans hr0.symm)) (by decide)
      rw [shiftedSumCongrEmb_apply]
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      dsimp only [π, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [htu, hr0, Equiv.swap_apply_right, Equiv.swap_apply_left,
        swap_inr_inl_inl 3 u (τ c) htc_ne, swap_inr_inl_inr 3 (ρ 3) u hr3_ne]
      exact ⟨rfl, Sum.inl_ne_inr, rfl, Sum.inr_ne_inl⟩
    · rw [shiftedSumCongrEmb_apply, Fintype.prod_sum_type, mul_comm]
      congr 1
      · rw [prod_fin4]
        have hr1 : ρ 1 ≠ 3 := fun h => absurd (ρ.injective (h.trans hr0.symm)) (by decide)
        have hr2 : ρ 2 ≠ 3 := fun h => absurd (ρ.injective (h.trans hr0.symm)) (by decide)
        have hr3 : ρ 3 ≠ 3 := fun h => absurd (ρ.injective (h.trans hr0.symm)) (by decide)
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, π]
        rw [hr0, Equiv.swap_apply_left,
          swap_inr_inl_inr 3 (ρ 1) u hr1,
          swap_inr_inl_inr 3 (ρ 2) u hr2,
          swap_inr_inl_inr 3 (ρ 3) u hr3]
        simp [spliceXorSum]
      · refine Fintype.prod_congr _ _ fun x => ?_
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, π, pinForceZero]
        by_cases hxu : x = u
        · subst hxu; rw [htu, Equiv.swap_apply_right]; simp [spliceXorSum]
        · have htxu : τ x ≠ u := fun h => hxu (τ.injective (h.trans htu.symm))
          rw [swap_inr_inl_inl 3 u (τ x) htxu]
          simp only [hxu, htxu, or_self, and_self, ↓reduceIte, spliceXorSum]
          by_cases hxc : x = c ∧ τ x = c
          · simp [hxc]
          · simp [hxc]
    · refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [pinForceZero, hnotu]
  -- 6. Productive signature `(false, true, false, true)` -> `4 * permSum (pinForceZero A c u)`
  have hs_ftft :
      (∑ σ ∈ Finset.univ.filter (fun σ => xorCrossSig u c σ = (false, true, false, true)),
        ∏ z : Fin K ⊕ Fin 4, spliceXorSum A u c z (σ z)) =
      4 * ∑ τ : Equiv.Perm (Fin K), ∏ x : Fin K, pinForceZero A c u x (τ x) := by
    let π := Equiv.swap (Sum.inr (0 : Fin 4)) (Sum.inl c)
    refine spliceXorSum_slice_four A (false, true, false, true) π
      (fun ρ => ρ 3 = 0) (fun τ => τ c = c)
      (fun ρ => xorP4 0 (ρ 0) * xorP4 1 (ρ 1) * xorP4 2 (ρ 2))
      (pinForceZero A c u)
      (fun σ hsig hnz => ?_) (fun τ ρ htc hr3 => ?_) (fun τ ρ htc hr3 => ?_)
      (fun τ hnotc => ?_) hm_c
    · obtain ⟨hL, _⟩ := spliceXorSum_edges hnz
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hsig
      obtain ⟨hu3, hc0, _, h3c⟩ := hsig
      have hallL : ∀ x : Fin K, ((π * σ) (.inl x)).isLeft = true := fun x => by
        dsimp only [Equiv.Perm.mul_apply, π]
        by_cases hxc : x = c
        · subst hxc; rw [hc0, Equiv.swap_apply_left]; rfl
        · rcases hL x with hl | ⟨rfl, h⟩ | ⟨rfl, _⟩
          · rcases hs : σ (.inl x) with y | t
            · have hyc : y ≠ c := fun hy => by
                subst hy; exact Sum.inl_ne_inr (σ.injective (hs.trans h3c.symm))
              rw [swap_inr_inl_inl 0 c y hyc]; rfl
            · rw [hs] at hl; cases hl
          · exact absurd h hu3
          · exact absurd rfl hxc
      obtain ⟨⟨τ, ρ⟩, hp⟩ := (exists_sumCongr_iff_isLeft (π * σ)).mpr hallL
      have hσ_eq : π * Equiv.Perm.sumCongr τ ρ = σ := by
        rw [hp]; ext z; simp [π]
      have htc : τ c = c := by
        have h1 := Equiv.congr_fun hp (.inl c)
        simp [π, hc0] at h1; exact h1
      have hr3 : ρ 3 = 0 := by
        have h1 := Equiv.congr_fun hp (.inr 3)
        simp [π, h3c] at h1; exact h1
      exact ⟨(τ, ρ), htc, hr3, hσ_eq⟩
    · have htu_ne : τ u ≠ c := fun huc' => huc (τ.injective (huc'.trans htc.symm))
      have hr0_ne : ρ 0 ≠ 0 := fun h00 => absurd (ρ.injective (h00.trans hr3.symm)) (by decide)
      rw [shiftedSumCongrEmb_apply]
      simp only [xorCrossSig, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      dsimp only [π, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      rw [htc, hr3, Equiv.swap_apply_right, Equiv.swap_apply_left,
        swap_inr_inl_inl 0 c (τ u) htu_ne, swap_inr_inl_inr 0 (ρ 0) c hr0_ne]
      exact ⟨Sum.inl_ne_inr, rfl, Sum.inr_ne_inl, rfl⟩
    · rw [shiftedSumCongrEmb_apply, Fintype.prod_sum_type, mul_comm]
      congr 1
      · rw [prod_fin4]
        have hr0 : ρ 0 ≠ 0 := fun h => absurd (ρ.injective (h.trans hr3.symm)) (by decide)
        have hr1 : ρ 1 ≠ 0 := fun h => absurd (ρ.injective (h.trans hr3.symm)) (by decide)
        have hr2 : ρ 2 ≠ 0 := fun h => absurd (ρ.injective (h.trans hr3.symm)) (by decide)
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, π]
        rw [hr3, Equiv.swap_apply_left,
          swap_inr_inl_inr 0 (ρ 0) c hr0,
          swap_inr_inl_inr 0 (ρ 1) c hr1,
          swap_inr_inl_inr 0 (ρ 2) c hr2]
        simp [spliceXorSum]
      · refine Fintype.prod_congr _ _ fun x => ?_
        dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, π, pinForceZero]
        by_cases hxc : x = c
        · subst hxc; rw [htc, Equiv.swap_apply_right]; simp [spliceXorSum]
        · have htxc : τ x ≠ c := fun h => hxc (τ.injective (h.trans htc.symm))
          rw [swap_inr_inl_inl 0 c (τ x) htxc]
          simp only [hxc, htxc, or_self, and_self, ↓reduceIte, spliceXorSum]
          by_cases hxu : x = u ∧ τ x = u
          · simp [hxu]
          · simp [hxu]
    · refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      simp [pinForceZero, hnotc]
  -- Sum all 16 Bool^4 signatures
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [hs_tttt, hs_tftf, hs_tfft, hs_fttf, hs_ftft, hs_ffff,
    hunbal (true, true, true, false) (by decide),
    hunbal (true, true, false, true) (by decide),
    hunbal (true, true, false, false) (by decide),
    hunbal (true, false, true, true) (by decide),
    hunbal (true, false, false, false) (by decide),
    hunbal (false, true, true, true) (by decide),
    hunbal (false, true, false, false) (by decide),
    hunbal (false, false, true, true) (by decide),
    hunbal (false, false, true, false) (by decide),
    hunbal (false, false, false, true) (by decide)]
  ring

/-! ### Prefix Gadget Splicing (`applyPinZero`, `splicePrefix`, `permMat_splicePrefix`) -/

/-- Simultaneously pin every vertex `i` with `pinAt i = true` to a weight-`1` self-loop and zero out
every diagonal self-loop `(i, i)` where `zeroAt i = true`. -/
def applyPinZero {K : Nat} (M : Fin K → Fin K → ℤ) (pinAt zeroAt : Fin K → Bool)
    (i j : Fin K) : ℤ :=
  if pinAt i || pinAt j then
    if i = j then 1 else 0
  else if i = j && zeroAt i then
    0
  else
    M i j

/-- `pinForceZero M p z` coincides unconditionally with `applyPinZero M (· == p) (· == z)`. -/
theorem pinForceZero_eq_applyPinZero {K : Nat} (M : Fin K → Fin K → ℤ) (p z : Fin K) :
    pinForceZero M p z = applyPinZero M (fun t => t == p) (fun t => t == z) := by
  funext i j
  dsimp only [pinForceZero, applyPinZero]
  by_cases hip : i = p <;> by_cases hjp : j = p
  · rw [hip, hjp]; simp
  · rw [hip]; simp [hjp, Ne.symm hjp]
  · rw [hjp]; simp [hip]
  · by_cases hij : i = j
    · subst hij
      by_cases hiz : i = z <;> simp [hip, hiz]
    · have hnz : ¬ (i = z ∧ j = z) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hip, hjp, hij, hnz]

/-- Composition law for `applyPinZero` whenever `pin₁` and `zero₂` are disjoint. -/
theorem applyPinZero_applyPinZero {K : Nat} (M : Fin K → Fin K → ℤ)
    (pin₁ zero₁ pin₂ zero₂ : Fin K → Bool)
    (hdisj : ∀ t : Fin K, pin₁ t = true → zero₂ t = false) :
    applyPinZero (applyPinZero M pin₁ zero₁) pin₂ zero₂ =
      applyPinZero M (fun t => pin₁ t || pin₂ t) (fun t => zero₁ t || zero₂ t) := by
  funext i j
  dsimp only [applyPinZero]
  by_cases hp2i : pin₂ i = true <;> by_cases hp2j : pin₂ j = true
  · simp [hp2i, hp2j]
  · simp [hp2i, hp2j]
  · simp [hp2i, hp2j]
  · simp only [hp2i, hp2j, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      by_cases hz2 : zero₂ i = true <;> by_cases hp1 : pin₁ i = true <;>
        by_cases hz1 : zero₁ i = true
      · have := hdisj i hp1; rw [this] at hz2; cases hz2
      · have := hdisj i hp1; rw [this] at hz2; cases hz2
      · simp [hz2, hp1]
      · simp [hz2, hp1]
      · simp [hz2, hp1]
      · simp [hz2, hp1]
      · simp [hz2, hp1, hz1]
      · simp [hz2, hp1, hz1]
    · by_cases hp1i : pin₁ i = true <;> by_cases hp1j : pin₁ j = true <;>
        simp [hij, hp1i, hp1j]

/-- Applying `pinForceZero` at `p ≠ z` with `pinAt z = false` updates `applyPinZero` cleanly. -/
theorem pinForceZero_applyPinZero {K : Nat} (M : Fin K → Fin K → ℤ)
    (pinAt zeroAt : Fin K → Bool) {p z : Fin K} (hz0 : pinAt z = false) :
    pinForceZero (applyPinZero M pinAt zeroAt) p z =
      applyPinZero M (fun t => pinAt t || t == p) (fun t => zeroAt t || t == z) := by
  rw [pinForceZero_eq_applyPinZero]
  refine applyPinZero_applyPinZero M pinAt zeroAt (fun t => t == p) (fun t => t == z) fun t ht => ?_
  cases htz : (t == z)
  · rfl
  · obtain rfl : t = z := beq_iff_eq.mp htz
    rw [ht] at hz0; cases hz0

/-- If every entry of `M` has `natAbs ≤ 3`, then every entry of `applyPinZero M pinAt zeroAt` has `natAbs ≤ 3`. -/
theorem applyPinZero_natAbs_le_three {K : Nat} {M : Fin K → Fin K → ℤ}
    (hM : ∀ i j, (M i j).natAbs ≤ 3) (pinAt zeroAt : Fin K → Bool) (i j : Fin K) :
    (applyPinZero M pinAt zeroAt i j).natAbs ≤ 3 := by
  dsimp only [applyPinZero]
  split_ifs <;> simp [hM i j]

/-- Two `pinForceZero` operations on disjoint pairs `(p₁, z₁)` and `(p₂, z₂)` commute. -/
theorem pinForceZero_comm {K : Nat} (M : Fin K → Fin K → ℤ) {p₁ z₁ p₂ z₂ : Fin K}
    (hpz12 : p₁ ≠ z₂) (hzp12 : z₁ ≠ p₂) :
    pinForceZero (pinForceZero M p₁ z₁) p₂ z₂ = pinForceZero (pinForceZero M p₂ z₂) p₁ z₁ := by
  rw [pinForceZero_eq_applyPinZero, pinForceZero_eq_applyPinZero,
    pinForceZero_eq_applyPinZero, pinForceZero_eq_applyPinZero]
  rw [applyPinZero_applyPinZero M _ _ _ _ fun t ht => by
      obtain rfl := beq_iff_eq.mp ht; simp [hpz12],
    applyPinZero_applyPinZero M _ _ _ _ fun t ht => by
      obtain rfl := beq_iff_eq.mp ht; simp [hzp12.symm]]
  congr 1 <;> funext t <;> exact Bool.or_comm _ _

/-- Commutativity of two `pinXorBranch` steps on disjoint pairs `(u₁, c₁)` and `(u₂, c₂)`. -/
theorem pinXorBranch_comm {K : Nat} (M : Fin K → Fin K → ℤ) {u₁ c₁ u₂ c₂ : Fin K}
    (huu : u₁ ≠ u₂) (huc : u₁ ≠ c₂) (hcu : c₁ ≠ u₂) (hcc : c₁ ≠ c₂) (b₁ b₂ : Bool) :
    pinXorBranch (pinXorBranch M u₁ c₁ b₁) u₂ c₂ b₂ =
      pinXorBranch (pinXorBranch M u₂ c₂ b₂) u₁ c₁ b₁ := by
  cases b₁ <;> cases b₂ <;> simp only [pinXorBranch, Bool.false_eq_true, ↓reduceIte]
  · exact pinForceZero_comm M hcu huc
  · exact pinForceZero_comm M hcc huu
  · exact pinForceZero_comm M huu hcc
  · exact pinForceZero_comm M huc hcu

/-- Matrix dimension after splicing `r` XOR gadgets of size `4` onto base dimension `B₀`. -/
def stageDim (B₀ r : Nat) : Nat :=
  match r with
  | 0 => B₀
  | k + 1 => stageDim B₀ k + 4

private theorem stageDim_eq (B₀ r : Nat) : stageDim B₀ r = B₀ + 4 * r := by
  induction r with
  | zero => simp [stageDim]
  | succ k ih => simp [stageDim, ih]; omega

private theorem stageDim_le (B₀ r : Nat) : B₀ ≤ stageDim B₀ r := by
  rw [stageDim_eq]; omega

/-- Embed a base index `x : Fin B₀` into `Fin (stageDim B₀ r)`. -/
def embedBase {B₀ : Nat} (r : Nat) (x : Fin B₀) : Fin (stageDim B₀ r) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (stageDim_le B₀ r)⟩

private theorem embedBase_injective {B₀ r : Nat} : Function.Injective (embedBase (B₀ := B₀) r) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (stageDim B₀ r) → Nat) h)

@[simp] private theorem castAdd_embedBase {B₀ : Nat} (r : Nat) (x : Fin B₀) :
    Fin.castAdd 4 (embedBase r x) = embedBase (r + 1) x := rfl

private theorem castAdd_ne_natAdd {K M : Nat} (a : Fin K) (b : Fin M) :
    Fin.castAdd M a ≠ Fin.natAdd K b := fun h => by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Spliced matrix obtained by sequentially attaching `r` XOR gadgets `(uFn k, cFn k)` (`k < r`). -/
def splicePrefix (B₀ : Nat) (A : Fin B₀ → Fin B₀ → ℤ) (uFn cFn : Nat → Fin B₀) :
    (r : Nat) → Fin (stageDim B₀ r) → Fin (stageDim B₀ r) → ℤ
  | 0 => A
  | k + 1 =>
      spliceXorGadget (splicePrefix B₀ A uFn cFn k) (embedBase k (uFn k)) (embedBase k (cFn k))

/-- Iterated branch-resolved matrix `pinMany B₀ A uFn cFn r b` on the `B₀ × B₀` base graph. -/
def pinMany (B₀ : Nat) (A : Fin B₀ → Fin B₀ → ℤ) (uFn cFn : Nat → Fin B₀) :
    (r : Nat) → (Fin r → Bool) → Fin B₀ → Fin B₀ → ℤ
  | 0, _ => A
  | k + 1, b =>
      pinXorBranch (pinMany B₀ A uFn cFn k (fun i => b i.castSucc))
        (uFn k) (cFn k) (b ⟨k, Nat.lt_succ_self k⟩)

/-- `pinForceZero` at `(p, z)` commutes inward past `spliceXorGadget` at `(u, c)` whenever `{p, z}` is
disjoint from `{u, c}`. -/
theorem pinForceZero_spliceXorGadget {K : Nat} (M : Fin K → Fin K → ℤ) {u c p z : Fin K}
    (hpu : p ≠ u) (hpc : p ≠ c) (hzu : z ≠ u) (hzc : z ≠ c) :
    pinForceZero (spliceXorGadget M u c) (Fin.castAdd 4 p) (Fin.castAdd 4 z) =
      spliceXorGadget (pinForceZero M p z) u c := by
  funext i j
  dsimp only [spliceXorGadget, pinForceZero]
  rcases ei : finSumFinEquiv.symm i with ii | si <;>
    rcases ej : finSumFinEquiv.symm j with jj | sj
  · have hi : i = Fin.castAdd 4 ii := by
      have h := congrArg finSumFinEquiv ei
      rw [Equiv.apply_symm_apply] at h; exact h
    have hj : j = Fin.castAdd 4 jj := by
      have h := congrArg finSumFinEquiv ej
      rw [Equiv.apply_symm_apply] at h; exact h
    subst hi hj
    simp only [Fin.castAdd_inj, spliceXorSum]
    by_cases hip : ii = p <;> by_cases hjp : jj = p
    · rw [hip, hjp]; simp [hpu, hpc, pinForceZero]
    · simp [hip, hjp, hpu, hpc, pinForceZero]
    · simp [hip, hjp, hpu, hpc, pinForceZero]
    · by_cases h2 : ii = z ∧ jj = z
      · rcases h2 with ⟨hiz, hjz⟩
        rw [hiz, hjz]
        simp [hiz ▸ hip, hzu, hzc, pinForceZero]
      · simp [hip, hjp, h2, pinForceZero]
  · have hi : i = Fin.castAdd 4 ii := by
      have h := congrArg finSumFinEquiv ei
      rw [Equiv.apply_symm_apply] at h; exact h
    have hj : j = Fin.natAdd K sj := by
      have h := congrArg finSumFinEquiv ej
      rw [Equiv.apply_symm_apply] at h; exact h
    subst hi hj
    simp only [Fin.castAdd_inj, (castAdd_ne_natAdd p sj).symm, (castAdd_ne_natAdd z sj).symm,
      or_false, and_false, ↓reduceIte, spliceXorSum]
    by_cases hip : ii = p
    · rw [hip]; simp [hpu, hpc]
    · simp [hip]
  · have hi : i = Fin.natAdd K si := by
      have h := congrArg finSumFinEquiv ei
      rw [Equiv.apply_symm_apply] at h; exact h
    have hj : j = Fin.castAdd 4 jj := by
      have h := congrArg finSumFinEquiv ej
      rw [Equiv.apply_symm_apply] at h; exact h
    subst hi hj
    simp only [Fin.castAdd_inj, (castAdd_ne_natAdd p si).symm, (castAdd_ne_natAdd z si).symm,
      false_or, false_and, ↓reduceIte, spliceXorSum]
    by_cases hjp : jj = p
    · rw [hjp]; simp [hpu, hpc]
    · simp [hjp]
  · have hi : i = Fin.natAdd K si := by
      have h := congrArg finSumFinEquiv ei
      rw [Equiv.apply_symm_apply] at h; exact h
    have hj : j = Fin.natAdd K sj := by
      have h := congrArg finSumFinEquiv ej
      rw [Equiv.apply_symm_apply] at h; exact h
    subst hi hj
    simp [(castAdd_ne_natAdd p si).symm, (castAdd_ne_natAdd p sj).symm,
      (castAdd_ne_natAdd z si).symm, spliceXorSum]

/-- `pinForceZero` commutes inward across `splicePrefix` whenever `{p, z}` is disjoint from all
gadget endpoints `{uFn k, cFn k | k < r}`. -/
private theorem pinForceZero_splicePrefix {B₀ : Nat} (A : Fin B₀ → Fin B₀ → ℤ)
    (uFn cFn : Nat → Fin B₀) {p z : Fin B₀} :
    ∀ (r : Nat),
      (∀ k < r, p ≠ uFn k ∧ p ≠ cFn k ∧ z ≠ uFn k ∧ z ≠ cFn k) →
      pinForceZero (splicePrefix B₀ A uFn cFn r) (embedBase r p) (embedBase r z) =
        splicePrefix B₀ (pinForceZero A p z) uFn cFn r
  | 0, _ => rfl
  | r + 1, hdisj => by
      have hdisj_lt : ∀ k < r, p ≠ uFn k ∧ p ≠ cFn k ∧ z ≠ uFn k ∧ z ≠ cFn k := fun k hk =>
        hdisj k (Nat.lt_succ_of_lt hk)
      obtain ⟨hpu, hpc, hzu, hzc⟩ := hdisj r (Nat.lt_succ_self r)
      change pinForceZero (spliceXorGadget (splicePrefix B₀ A uFn cFn r) (embedBase r (uFn r)) (embedBase r (cFn r)))
          (Fin.castAdd 4 (embedBase r p)) (Fin.castAdd 4 (embedBase r z)) =
        spliceXorGadget (splicePrefix B₀ (pinForceZero A p z) uFn cFn r)
          (embedBase r (uFn r)) (embedBase r (cFn r))
      rw [pinForceZero_spliceXorGadget _
          (fun h => hpu (embedBase_injective h))
          (fun h => hpc (embedBase_injective h))
          (fun h => hzu (embedBase_injective h))
          (fun h => hzc (embedBase_injective h)),
        pinForceZero_splicePrefix A uFn cFn r hdisj_lt]

private theorem pinXorBranch_splicePrefix {B₀ : Nat} (A : Fin B₀ → Fin B₀ → ℤ)
    (uFn cFn : Nat → Fin B₀) {p z : Fin B₀} (b : Bool) (r : Nat)
    (hdisj : ∀ k < r, p ≠ uFn k ∧ p ≠ cFn k ∧ z ≠ uFn k ∧ z ≠ cFn k) :
    pinXorBranch (splicePrefix B₀ A uFn cFn r) (embedBase r p) (embedBase r z) b =
      splicePrefix B₀ (pinXorBranch A p z b) uFn cFn r := by
  cases b with
  | true => exact pinForceZero_splicePrefix A uFn cFn r hdisj
  | false =>
      exact pinForceZero_splicePrefix A uFn cFn r fun k hk =>
        let ⟨h1, h2, h3, h4⟩ := hdisj k hk
        ⟨h3, h4, h1, h2⟩

private def snocBool {r : Nat} (b : Fin r → Bool) (x : Bool) (i : Fin (r + 1)) : Bool :=
  if h : i.val < r then b ⟨i.val, h⟩ else x

@[simp] private theorem snocBool_castSucc {r : Nat} (b : Fin r → Bool) (x : Bool) (i : Fin r) :
    snocBool b x i.castSucc = b i := by
  dsimp only [snocBool]
  simp [i.isLt]

@[simp] private theorem snocBool_last {r : Nat} (b : Fin r → Bool) (x : Bool) :
    snocBool b x (Fin.last r) = x := by
  dsimp only [snocBool]
  simp

private theorem perm_allAssignments_snoc (r : Nat) :
    List.Perm (allAssignments (r + 1))
      ((allAssignments r).flatMap fun b => [snocBool b false, snocBool b true]) := by
  obtain ⟨hmem, hnd⟩ := mem_and_nodup_allAssignments (r + 1)
  obtain ⟨hmem_r, hnd_r⟩ := mem_and_nodup_allAssignments r
  have hnd_f : ((allAssignments r).flatMap fun b => [snocBool b false, snocBool b true]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun b _ => ?_, hnd_r.imp ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      intro h
      rw [List.mem_singleton] at h
      have h0 := congrFun h (Fin.last r)
      simp at h0
    · intro b₁ b₂ hne a ha1 ha2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 ha2
      apply hne; funext i
      rcases ha1 with rfl | rfl <;> rcases ha2 with h | h
      · have hc := congrFun h i.castSucc; simpa using hc
      · exact absurd (congrFun h (Fin.last r)) (by simp)
      · exact absurd (congrFun h (Fin.last r)) (by simp)
      · have hc := congrFun h i.castSucc; simpa using hc
  refine (List.perm_ext_iff_of_nodup hnd hnd_f).mpr fun a => ?_
  rw [List.mem_flatMap]
  constructor
  · intro _
    let b : Assignment r := fun i => a i.castSucc
    refine ⟨b, hmem_r b, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hsn : ∀ x : Bool, a ⟨r, Nat.lt_succ_self r⟩ = x → a = snocBool b x := by
      intro x hx; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.last] at hx ⊢
        simp [hx, snocBool]
      · intro j; simp [b]
    cases hr : a ⟨r, Nat.lt_succ_self r⟩ with
    | false => exact Or.inl (hsn false hr)
    | true => exact Or.inr (hsn true hr)
  · intro _; exact hmem a

private theorem list_sum_flatMap_two {α : Type} (xs : List α) (F₁ F₂ : α → ℤ) :
    ((xs.flatMap fun b => [F₁ b, F₂ b])).sum = (xs.map fun b => F₁ b + F₂ b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        List.map_cons, ih]

/-- **Iterated Valiant XOR Reduction (`permMat_splicePrefix`):**
Splicing `r` pairwise-disjoint XOR gadgets `(uFn k, cFn k)` onto base matrix `A : Fin B₀ → Fin B₀ → ℤ`
multiplies the permanent sum over all `2^r` consistent branch resolutions `pinMany` by `4^r`. -/
theorem permMat_splicePrefix {B₀ : Nat} (A : Fin B₀ → Fin B₀ → ℤ) (uFn cFn : Nat → Fin B₀) :
    ∀ (r : Nat),
      (∀ i j, i < j → j < r → uFn i ≠ uFn j ∧ uFn i ≠ cFn j ∧ cFn i ≠ uFn j ∧ cFn i ≠ cFn j) →
      (∀ k < r, uFn k ≠ cFn k) →
      permMat (stageDim B₀ r) (splicePrefix B₀ A uFn cFn r) =
        4 ^ r * ((allAssignments r).map fun b => permMat B₀ (pinMany B₀ A uFn cFn r b)).sum
  | 0, _, _ => by
      simp [stageDim, splicePrefix, allAssignments, pinMany]
  | r + 1, hdisj, hneq => by
      have hdisj_lt : ∀ i j, i < j → j < r →
          uFn i ≠ uFn j ∧ uFn i ≠ cFn j ∧ cFn i ≠ uFn j ∧ cFn i ≠ cFn j :=
        fun i j hij hj => hdisj i j hij (Nat.lt_succ_of_lt hj)
      have hneq_lt : ∀ k < r, uFn k ≠ cFn k := fun k hk => hneq k (Nat.lt_succ_of_lt hk)
      have huc_r : embedBase r (uFn r) ≠ embedBase r (cFn r) := fun h =>
        hneq r (Nat.lt_succ_self r) (embedBase_injective h)
      have hdisj_r : ∀ k < r,
          uFn r ≠ uFn k ∧ uFn r ≠ cFn k ∧ cFn r ≠ uFn k ∧ cFn r ≠ cFn k := fun k hk =>
        let ⟨h1, h2, h3, h4⟩ := hdisj k r hk (Nat.lt_succ_self r)
        ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
      dsimp only [stageDim, splicePrefix]
      rw [perm_spliceXorGadget _ huc_r,
        pinXorBranch_splicePrefix A uFn cFn true r hdisj_r,
        pinXorBranch_splicePrefix A uFn cFn false r hdisj_r,
        permMat_splicePrefix (pinXorBranch A (uFn r) (cFn r) true) uFn cFn r hdisj_lt hneq_lt,
        permMat_splicePrefix (pinXorBranch A (uFn r) (cFn r) false) uFn cFn r hdisj_lt hneq_lt]
      have hpin_comm : ∀ (k : Nat) (_ : k ≤ r) (b : Fin k → Bool) (br : Bool),
          pinMany B₀ (pinXorBranch A (uFn r) (cFn r) br) uFn cFn k b =
            pinXorBranch (pinMany B₀ A uFn cFn k b) (uFn r) (cFn r) br := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k ihk =>
            intro hk b br
            obtain ⟨h1, h2, h3, h4⟩ := hdisj_r k hk
            dsimp only [pinMany]
            rw [ihk (Nat.le_of_lt hk) _ br]
            exact pinXorBranch_comm _ h1 h2 h3 h4 br _
      have hs_true :
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ (pinXorBranch A (uFn r) (cFn r) true) uFn cFn r b)).sum =
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b true))).sum := by
        congr 1; refine List.map_congr_left fun b _ => ?_
        dsimp only [pinMany]
        rw [hpin_comm r (Nat.le_refl r) b true]
        have hinit : (fun i : Fin r => snocBool b true i.castSucc) = b :=
          funext fun i => snocBool_castSucc b true i
        have hlast : snocBool b true ⟨r, Nat.lt_succ_self r⟩ = true := snocBool_last b true
        rw [hinit, hlast]
      have hs_false :
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ (pinXorBranch A (uFn r) (cFn r) false) uFn cFn r b)).sum =
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b false))).sum := by
        congr 1; refine List.map_congr_left fun b _ => ?_
        dsimp only [pinMany]
        rw [hpin_comm r (Nat.le_refl r) b false]
        have hinit : (fun i : Fin r => snocBool b false i.castSucc) = b :=
          funext fun i => snocBool_castSucc b false i
        have hlast : snocBool b false ⟨r, Nat.lt_succ_self r⟩ = false := snocBool_last b false
        rw [hinit, hlast]
      rw [hs_true, hs_false]
      have hperm_sum :
          ((allAssignments (r + 1)).map fun b => permMat B₀ (pinMany B₀ A uFn cFn (r + 1) b)).sum =
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b false)) +
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b true))).sum := by
        rw [((perm_allAssignments_snoc r).map _).sum_eq, List.map_flatMap]
        exact list_sum_flatMap_two (allAssignments r)
          (fun b => permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b false)))
          (fun b => permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b true)))
      have hsplit : ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b false)) +
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b true))).sum =
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b false))).sum +
          ((allAssignments r).map fun b =>
            permMat B₀ (pinMany B₀ A uFn cFn (r + 1) (snocBool b true))).sum := by
        clear * -
        induction allAssignments r with
        | nil => simp
        | cons b bs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hperm_sum, hsplit, pow_succ]
      ring

/-- Closed-form `applyPinZero` formula for `pinMany` over pairwise-disjoint `(uFn, cFn)`. -/
theorem pinMany_eq_applyPinZero {B₀ : Nat} (A : Fin B₀ → Fin B₀ → ℤ) (uFn cFn : Nat → Fin B₀) :
    ∀ (r : Nat) (b : Fin r → Bool),
      (∀ i j, i < j → j < r → uFn i ≠ uFn j ∧ uFn i ≠ cFn j ∧ cFn i ≠ uFn j ∧ cFn i ≠ cFn j) →
      (∀ k < r, uFn k ≠ cFn k) →
      pinMany B₀ A uFn cFn r b =
        applyPinZero A
          (fun idx => (List.finRange r).any fun k => if b k then idx == uFn k.val else idx == cFn k.val)
          (fun idx => (List.finRange r).any fun k => if b k then idx == cFn k.val else idx == uFn k.val)
  | 0, b, _, _ => by
      funext i j
      simp [pinMany, applyPinZero]
  | r + 1, b, hdisj, hneq => by
      have hdisj_lt : ∀ i j, i < j → j < r →
          uFn i ≠ uFn j ∧ uFn i ≠ cFn j ∧ cFn i ≠ uFn j ∧ cFn i ≠ cFn j :=
        fun i j hij hj => hdisj i j hij (Nat.lt_succ_of_lt hj)
      have hneq_lt : ∀ k < r, uFn k ≠ cFn k := fun k hk => hneq k (Nat.lt_succ_of_lt hk)
      let b0 : Fin r → Bool := fun i => b i.castSucc
      have ih := pinMany_eq_applyPinZero A uFn cFn r b0 hdisj_lt hneq_lt
      have hnu : ∀ k : Fin r, (if b0 k then uFn r == uFn k.val else uFn r == cFn k.val) = false :=
        fun k => by
          obtain ⟨h1, _, h3, _⟩ := hdisj k.val r k.isLt (Nat.lt_succ_self r)
          cases b0 k <;> simp [h1.symm, h3.symm]
      have hnc : ∀ k : Fin r, (if b0 k then cFn r == uFn k.val else cFn r == cFn k.val) = false :=
        fun k => by
          obtain ⟨_, h2, _, h4⟩ := hdisj k.val r k.isLt (Nat.lt_succ_self r)
          cases b0 k <;> simp [h2.symm, h4.symm]
      have hpin_u :
          (List.finRange r).any (fun k => if b0 k then uFn r == uFn k.val else uFn r == cFn k.val) =
            false := by
        simp [hnu]
      have hpin_c :
          (List.finRange r).any (fun k => if b0 k then cFn r == uFn k.val else cFn r == cFn k.val) =
            false := by
        simp [hnc]
      dsimp only [pinMany]
      rw [ih]
      cases hbr : b ⟨r, Nat.lt_succ_self r⟩
      · have hlast : b (Fin.last r) = false := hbr
        simp only [pinXorBranch, Bool.false_eq_true, ↓reduceIte]
        rw [pinForceZero_applyPinZero _ _ _ hpin_u]
        congr 1 <;> funext idx <;>
          simp only [List.finRange_succ_last, List.any_append, List.any_map, List.any_cons,
            List.any_nil, Bool.or_false, Function.comp_def, Fin.val_castSucc, Fin.val_last,
            hlast, b0, Bool.false_eq_true, ↓reduceIte]
      · have hlast : b (Fin.last r) = true := hbr
        simp only [pinXorBranch, ↓reduceIte]
        rw [pinForceZero_applyPinZero _ _ _ hpin_c]
        congr 1 <;> funext idx <;>
          simp only [List.finRange_succ_last, List.any_append, List.any_map, List.any_cons,
            List.any_nil, Bool.or_false, Function.comp_def, Fin.val_castSucc, Fin.val_last,
            hlast, b0, ↓reduceIte]

/-- Magnitude preservation: `splicePrefix` keeps every matrix entry in `{-1, 0, 1, 2, 3}` (`natAbs ≤ 3`). -/
theorem splicePrefix_natAbs_le_three {B₀ : Nat} {A : Fin B₀ → Fin B₀ → ℤ}
    (hA : ∀ i j, (A i j).natAbs ≤ 3) (uFn cFn : Nat → Fin B₀) :
    ∀ (r : Nat) (i j : Fin (stageDim B₀ r)),
      (splicePrefix B₀ A uFn cFn r i j).natAbs ≤ 3
  | 0, i, j => hA i j
  | r + 1, i, j => by
      have ih := splicePrefix_natAbs_le_three hA uFn cFn r
      dsimp only [splicePrefix, spliceXorGadget]
      cases hsi : finSumFinEquiv.symm i <;> cases hsj : finSumFinEquiv.symm j
      · dsimp only [spliceXorSum]; split_ifs <;> simp [ih _ _]
      · dsimp only [spliceXorSum]; split_ifs <;> decide
      · dsimp only [spliceXorSum]; split_ifs <;> decide
      · exact xorP4_natAbs_le_three _ _

end ValiantReduction

end PNP.ValiantPermanentSelfReduce
