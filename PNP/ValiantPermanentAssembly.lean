/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ValiantPermanentSelfReduce
import PNP.IdealProofSystemAndValiant

/-!
# Full Valiant `#3SAT → Permanent` Assembly (`valiant_threeCNF_perm_eq`)

This module completes Valiant's (*Theoret. Comput. Sci.* 8(2):189–201, 1979) `#P`-completeness
reduction from `#3SAT` (and Boolean circuits / Cook–Levin tableaux) to the integer matrix permanent
by assembling the clause, variable, and block-diagonal gadget matrix on top of the XOR splicing engine
proven in `PNP.ValiantPermanentSelfReduce`:

1. **Clause Gadget (`clauseMat4`):**
   - A `4 × 4` `{0, 1}` matrix with zero diagonal whose permanent under pinning any subset of its
     first three literal vertices equals `1` if at least one literal vertex stays unpinned (evaluating
     to `true`) and `0` if all three are pinned (`clausePinnedMatrix_perm`).
   - Padded seamlessly to uniform block dimension `blockDim m = 6 * m + 5` via weight-`1` diagonal
     self-loops using `permMat_blockLowerTri` (`clauseBlockMatrix`, `clauseBlockPinned_perm`).
2. **Variable Figure-8 Switch Gadget (`varRawMatrix`):**
   - A `(6 * m + 5) × (6 * m + 5)` `{0, 1}` graph consisting of a zero-self-loop hub `0` joined to
     two disjoint `trackLen m`-length tracks with self-loops on every track vertex.
   - Proves `varPinnedMatrix_perm`: under `applyPinZero` resolving every literal occurrence on variable
     `v`, `permMat (blockDim m)` equals `∑_{val ∈ Bool} [all occurrences of v match evalLit val]`.
3. **Block Stacking & Master Assembly (`valiantMatrix`, `valiant_threeCNF_perm_eq`):**
   - Stacks `n` variable blocks, `m` clause blocks, and one identity padding block into
     `valiantBaseMatrix Φ`, splices `3 * m` disjoint XOR gadgets (`valiantMatrix Φ`), proves all
     entries satisfy `natAbs ≤ 3` (`valiantMatrix_natAbs_le_three`), and applies
     `permMat_splicePrefix` + `IdealProofSystem.sum_allAssignments_prod` to derive:
     `permMat (valiantDim n Φ.length) (valiantMatrix Φ) = 4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)`.
   - Specializes directly to formulas (`valiant_formula_perm_eq`), Cook–Levin tableaux
     (`valiant_tableauDAG_perm_eq`), and exact unsigned mod-`2^B` recovery (`valiant_circuit_mod2Pow_exact`).
-/

namespace PNP.ValiantPermanentAssembly

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.ValiantPermanentSelfReduce

/-! ## Section 1: Block Coordinates, Permutation Sum Helper, and Block-Diagonal Stacking -/

/-- Uniform track length `3 * m + 2` inside each variable gadget for an `m`-clause `3-CNF`. -/
abbrev trackLen (m : Nat) : Nat := 3 * m + 2

/-- Uniform block side length `2 * trackLen m + 1 = 6 * m + 5` (always `≥ 5`). -/
abbrev blockDim (m : Nat) : Nat := 2 * trackLen m + 1

/-- Map block index `blk : Fin K` and local offset `off : Fin S` into `Fin (S * K)`. -/
def blockFin (S K : Nat) (blk : Fin K) (off : Fin S) : Fin (S * K) :=
  ⟨S * blk.val + off.val, by
    have hb : blk.val + 1 ≤ K := blk.isLt
    have ho : off.val < S := off.isLt
    have hmul : S * (blk.val + 1) ≤ S * K := Nat.mul_le_mul_left S hb
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega⟩

/-- Injectivity of `blockFin S K` in both block index and local offset. -/
theorem blockFin_eq_iff {S K : Nat} {b₁ b₂ : Fin K} {o₁ o₂ : Fin S} :
    blockFin S K b₁ o₁ = blockFin S K b₂ o₂ ↔ b₁ = b₂ ∧ o₁ = o₂ := by
  constructor
  · intro h
    have hv : S * b₁.val + o₁.val = S * b₂.val + o₂.val := congrArg Fin.val h
    have ho1 := o₁.isLt
    have ho2 := o₂.isLt
    have hbeq : b₁.val = b₂.val := by
      rcases Nat.lt_trichotomy b₁.val b₂.val with hlt | heq | hgt
      · exfalso
        have h1 : S * (b₁.val + 1) ≤ S * b₂.val := Nat.mul_le_mul_left S hlt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      · exact heq
      · exfalso
        have h1 : S * (b₂.val + 1) ≤ S * b₁.val := Nat.mul_le_mul_left S hgt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
    refine ⟨Fin.ext hbeq, Fin.ext ?_⟩
    rw [hbeq] at hv
    omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- Value of `blockFin S K` is `S * blk.val + off.val`. -/
@[simp] theorem blockFin_val (S K : Nat) (blk : Fin K) (off : Fin S) :
    (blockFin S K blk off).val = S * blk.val + off.val := rfl

/-- Embed an index of `Fin (S * K)` as a `castAdd` index of `Fin (S * (K + 1))`. -/
private theorem blockFin_castAdd (S K : Nat) (blk : Fin K) (off : Fin S) :
    Fin.castAdd S (blockFin S K blk off) = blockFin S (K + 1) blk.castSucc off := by
  ext; rfl

/-- Embed a local offset `off : Fin S` into the last block `Fin.last K` of `Fin (S * (K + 1))`. -/
private theorem blockFin_natAdd (S K : Nat) (off : Fin S) :
    Fin.natAdd (S * K) off = blockFin S (K + 1) (Fin.last K) off := by
  ext; rfl

/-- Extract block coordinate `i / S : Fin K`. -/
private def blockOfIdx {S K : Nat} (i : Fin (S * K)) : Fin K :=
  ⟨i.val / S, Nat.div_lt_of_lt_mul i.isLt⟩

/-- Extract local offset `i % S : Fin S` when `0 < S`. -/
private def offsetOfIdx {S K : Nat} (hS : 0 < S) (i : Fin (S * K)) : Fin S :=
  ⟨i.val % S, Nat.mod_lt _ hS⟩

/-- Inverse property `blockFin S K (blockOfIdx i) (offsetOfIdx hS i) = i`. -/
private theorem blockFin_blockOfIdx {S K : Nat} (hS : 0 < S) (i : Fin (S * K)) :
    blockFin S K (blockOfIdx i) (offsetOfIdx hS i) = i :=
  Fin.ext (Nat.div_add_mod i.val S)

@[simp] private theorem blockOfIdx_blockFin {S K : Nat} (hS : 0 < S)
    (b : Fin K) (o : Fin S) :
    blockOfIdx (blockFin S K b o) = b := by
  apply Fin.ext
  dsimp only [blockOfIdx, blockFin_val]
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt o.isLt, Nat.zero_add]

@[simp] private theorem offsetOfIdx_blockFin {S K : Nat} (hS : 0 < S)
    (b : Fin K) (o : Fin S) :
    offsetOfIdx hS (blockFin S K b o) = o := by
  apply Fin.ext
  dsimp only [offsetOfIdx, blockFin_val]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt o.isLt]

/-- Stack `K` independent `S × S` matrices into a block-diagonal `(S * K) × (S * K)` matrix. -/
def stackBlocks {S K : Nat} (blkFn : Fin K → Fin S → Fin S → ℤ) :
    Fin (S * K) → Fin (S * K) → ℤ :=
  fun i j =>
    if hi : 0 < S then
      if blockOfIdx i = blockOfIdx j then
        blkFn (blockOfIdx i) (offsetOfIdx hi i) (offsetOfIdx hi j)
      else 0
    else 0

/-- Evaluation of `stackBlocks blkFn` on explicit `blockFin` coordinates. -/
@[simp] theorem stackBlocks_blockFin {S K : Nat} (hS : 0 < S)
    (blkFn : Fin K → Fin S → Fin S → ℤ) (b₁ b₂ : Fin K) (o₁ o₂ : Fin S) :
    stackBlocks blkFn (blockFin S K b₁ o₁) (blockFin S K b₂ o₂) =
      if b₁ = b₂ then blkFn b₁ o₁ o₂ else 0 := by
  simp only [stackBlocks, hS, ↓reduceDIte, blockOfIdx_blockFin, offsetOfIdx_blockFin]

/-- Entrywise evaluation of `stackBlocks blkFn` by decomposing indices modulo `S`. -/
theorem stackBlocks_natAbs_le {S K : Nat} {blkFn : Fin K → Fin S → Fin S → ℤ} {B : Nat}
    (hB : ∀ b i j, (blkFn b i j).natAbs ≤ B) (i j : Fin (S * K)) :
    (stackBlocks blkFn i j).natAbs ≤ B := by
  dsimp only [stackBlocks]
  split_ifs with hS hb
  · exact hB _ _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- `applyPinZero` distributes cleanly over block-diagonal matrices `stackBlocks`. -/
theorem applyPinZero_stackBlocks {S K : Nat} (hS : 0 < S)
    (blkFn : Fin K → Fin S → Fin S → ℤ) (pinAt zeroAt : Fin (S * K) → Bool) :
    applyPinZero (stackBlocks blkFn) pinAt zeroAt =
      stackBlocks fun b =>
        applyPinZero (blkFn b) (fun o => pinAt (blockFin S K b o))
          (fun o => zeroAt (blockFin S K b o)) := by
  funext i j
  have hi : i = blockFin S K (blockOfIdx i) (offsetOfIdx hS i) := (blockFin_blockOfIdx hS i).symm
  have hj : j = blockFin S K (blockOfIdx j) (offsetOfIdx hS j) := (blockFin_blockOfIdx hS j).symm
  rw [hi, hj, stackBlocks_blockFin hS]
  by_cases hbb : blockOfIdx i = blockOfIdx j
  · dsimp only [applyPinZero]
    rw [stackBlocks_blockFin hS, ite_eq_left hbb, ite_eq_left hbb, hbb]
    have hblk : ∀ x y : Fin S,
        blockFin S K (blockOfIdx j) x = blockFin S K (blockOfIdx j) y ↔ x = y := fun _ _ => by
      rw [blockFin_eq_iff, eq_self_iff_true, true_and]
    simp only [hblk]
  · have hne : blockFin S K (blockOfIdx i) (offsetOfIdx hS i) ≠
        blockFin S K (blockOfIdx j) (offsetOfIdx hS j) := fun h =>
      hbb (blockFin_eq_iff.mp h).1
    dsimp only [applyPinZero]
    rw [stackBlocks_blockFin hS, ite_eq_right hbb, ite_eq_right hbb]
    simp only [hne, ↓reduceIte]
    split_ifs <;> rfl

/-- Permanent of `stackBlocks blkFn` equals the product of its `K` diagonal block permanents. -/
theorem permMat_stackBlocks {S : Nat} (hS : 0 < S) :
    ∀ (K : Nat) (blkFn : Fin K → Fin S → Fin S → ℤ),
      permMat (S * K) (stackBlocks blkFn) =
        ((List.finRange K).map fun b => permMat S (blkFn b)).prod
  | 0, _ => by
      rw [permMat_eq_sum_perm]
      simp
  | K + 1, blkFn => by
      have htri : ∀ (i : Fin (S * K)) (j : Fin S),
          stackBlocks blkFn (Fin.castAdd S i) (Fin.natAdd (S * K) j) = 0 := by
        intro i j
        rw [← blockFin_blockOfIdx hS i, blockFin_castAdd, blockFin_natAdd, stackBlocks_blockFin hS]
        exact ite_eq_right (Fin.castSucc_ne_last (blockOfIdx i))
      have hblock := @permMat_blockLowerTri (S * K) S (stackBlocks blkFn) htri
      have hcast : permMat (S * (K + 1)) (stackBlocks blkFn) =
          permMat (S * K + S) (stackBlocks blkFn) := rfl
      rw [hcast, hblock]
      have hprefix :
          (fun i j : Fin (S * K) =>
            stackBlocks blkFn (Fin.castAdd S i) (Fin.castAdd S j)) =
          stackBlocks (fun b : Fin K => blkFn b.castSucc) := by
        funext i j
        rw [← blockFin_blockOfIdx hS i, ← blockFin_blockOfIdx hS j,
          blockFin_castAdd, blockFin_castAdd, stackBlocks_blockFin hS, stackBlocks_blockFin hS]
        simp only [Fin.castSucc_inj]
      have hlast :
          (fun i j : Fin S =>
            stackBlocks blkFn (Fin.natAdd (S * K) i) (Fin.natAdd (S * K) j)) =
          blkFn (Fin.last K) := by
        funext i j
        rw [blockFin_natAdd, blockFin_natAdd, stackBlocks_blockFin hS, ite_eq_left rfl]
      rw [hprefix, hlast, permMat_stackBlocks hS K (fun b => blkFn b.castSucc),
        List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, List.map_map]
      rfl

/-! ## Section 2: `4 × 4` `{0, 1}` Disjunction Clause Gadget and Padded Clause Block -/

/-- `4 × 4` `{0, 1}` disjunction gadget matrix `[[0,0,0,1],[1,0,0,1],[1,1,0,1],[1,1,1,0]]`:
unpinned literal vertices `{0, 1, 2}` represent `true` and pinned literal vertices represent `false`;
any nonempty subset of unpinned `{0, 1, 2}` admits a unique cycle cover with vertex `3`, while `∅`
has permanent `0`. -/
def clauseMat4 (r c : Fin 4) : ℤ :=
  match r.val, c.val with
  | 0, 3 => 1
  | 1, 0 => 1 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1
  | _, _ => 0

/-- Every entry of `clauseMat4` has `natAbs ≤ 1`. -/
theorem clauseMat4_natAbs_le_one (r c : Fin 4) : (clauseMat4 r c).natAbs ≤ 1 := by
  fin_cases r <;> fin_cases c <;> decide

/-- `clauseMat4` has zero diagonal entries. -/
private theorem clauseMat4_diag_zero (i : Fin 4) : clauseMat4 i i = 0 := by
  fin_cases i <;> rfl

/-- Zeroing diagonal self-loops has no effect on `applyPinZero clauseMat4`. -/
private theorem applyPinZero_clauseMat4_ignore_zero (pinAt zeroAt : Fin 4 → Bool) :
    applyPinZero clauseMat4 pinAt zeroAt = applyPinZero clauseMat4 pinAt (fun _ => false) := by
  funext i j
  dsimp only [applyPinZero]
  cases pinAt i || pinAt j
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
    by_cases hij : i = j
    · subst hij; cases zeroAt i <;> simp [clauseMat4_diag_zero]
    · simp [hij]
  · simp

/-- Helper reducing `permMat 4 M` directly to a computable list sum over `allPermFns 4`. -/
private theorem permMat4_eq_list_sum (M : Fin 4 → Fin 4 → ℤ) :
    permMat 4 M =
      ((allPermFns 4).map fun f =>
        M 0 (f 0) * M 1 (f 1) * M 2 (f 2) * M 3 (f 3)).sum := by
  rw [permMat_eq_sum_perm]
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
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_four]
  rfl

/-- **Exhaustive `4 × 4` Clause Gadget Exactness (`clausePinnedMatrix_perm`):**
Pinning literal nodes `j ∈ {0, 1, 2}` according to `!b_j` (regardless of `zeroAt`) evaluates
`permMat 4` to `if b₀ || b₁ || b₂ then 1 else 0`. -/
theorem clausePinnedMatrix_perm (b₀ b₁ b₂ : Bool) (zeroAt : Fin 4 → Bool) :
    permMat 4 (applyPinZero clauseMat4
      (fun t => match t.val with | 0 => !b₀ | 1 => !b₁ | 2 => !b₂ | _ => false) zeroAt) =
      if b₀ || b₁ || b₂ then 1 else 0 := by
  rw [applyPinZero_clauseMat4_ignore_zero, permMat4_eq_list_sum]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- Padded `blockDim m × blockDim m` clause block matrix (`clauseMat4` on `< 4` and weight-`1`
self-loops on `4 .. blockDim m - 1`). -/
def clauseBlockMatrix (m : Nat) (i j : Fin (blockDim m)) : ℤ :=
  if hi : i.val < 4 then
    if hj : j.val < 4 then clauseMat4 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if i = j then 1 else 0

/-- Every entry of `clauseBlockMatrix m` has `natAbs ≤ 1`. -/
theorem clauseBlockMatrix_natAbs_le_one (m : Nat) (i j : Fin (blockDim m)) :
    (clauseBlockMatrix m i j).natAbs ≤ 1 := by
  dsimp only [clauseBlockMatrix]
  split_ifs
  · exact clauseMat4_natAbs_le_one _ _
  · exact Nat.zero_le _
  · decide
  · exact Nat.zero_le _

/-- Permanent of an `N`-dimensional diagonal identity block (`if i = j then 1 else 0`) is `1`. -/
theorem permMat_identity (N : Nat) :
    permMat N (fun i j : Fin N => if i = j then (1 : ℤ) else 0) = 1 := by
  rw [permMat_eq_sum_perm]
  have hsingle : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 →
      (∏ i : Fin N, (if i = σ i then (1 : ℤ) else 0)) = 0 := by
    intro σ hne
    have hex : ∃ i : Fin N, i ≠ σ i := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N)) (fun σ _ hne => hsingle σ hne)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- `applyPinZero` leaves a diagonal identity block invariant when `zeroAt = false`. -/
theorem applyPinZero_identity_of_zero_false {N : Nat} (pinAt : Fin N → Bool) :
    applyPinZero (fun i j : Fin N => if i = j then (1 : ℤ) else 0) pinAt (fun _ => false) =
      fun i j => if i = j then 1 else 0 := by
  funext i j
  dsimp only [applyPinZero]
  cases pinAt i || pinAt j <;> simp

/-- **Padded Clause Block Permanent (`clauseBlockPinned_perm`):**
When pinning and zeroing only touch literal nodes `< 3` (`pinAt t = false` and `zeroAt t = false`
for `3 ≤ t.val`), `permMat (blockDim m)` reduces cleanly to `clausePinnedMatrix_perm`. -/
theorem clauseBlockPinned_perm (m : Nat) (pinAt zeroAt : Fin (blockDim m) → Bool)
    (hpin3 : ∀ t : Fin (blockDim m), 3 ≤ t.val → pinAt t = false)
    (hzero3 : ∀ t : Fin (blockDim m), 4 ≤ t.val → zeroAt t = false) :
    permMat (blockDim m) (applyPinZero (clauseBlockMatrix m) pinAt zeroAt) =
      if (!(pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩) ||
          !(pinAt ⟨1, by dsimp [blockDim, trackLen]; omega⟩) ||
          !(pinAt ⟨2, by dsimp [blockDim, trackLen]; omega⟩))
      then 1 else 0 := by
  have hdim : blockDim m = 4 + (6 * m + 1) := by dsimp [blockDim, trackLen]; omega
  let e : Fin (blockDim m) ≃ Fin (4 + (6 * m + 1)) := finCongr hdim
  have he : permMat (blockDim m) (applyPinZero (clauseBlockMatrix m) pinAt zeroAt) =
      permMat (4 + (6 * m + 1)) (fun i j =>
        applyPinZero (clauseBlockMatrix m) pinAt zeroAt (e.symm i) (e.symm j)) := by
    rw [permMat_eq_permSum, permMat_eq_permSum]
    exact (permSum_equiv e.symm _).symm
  have htri : ∀ (i : Fin 4) (j : Fin (6 * m + 1)),
      applyPinZero (clauseBlockMatrix m) pinAt zeroAt
        (e.symm (Fin.castAdd (6 * m + 1) i)) (e.symm (Fin.natAdd 4 j)) = 0 := by
    intro i j
    have hpi : (e.symm (Fin.castAdd (6 * m + 1) i)).val = i.val := rfl
    have hpj : (e.symm (Fin.natAdd 4 j)).val = 4 + j.val := rfl
    have hpinj : pinAt (e.symm (Fin.natAdd 4 j)) = false := hpin3 _ (by rw [hpj]; omega)
    have hne : e.symm (Fin.castAdd (6 * m + 1) i) ≠ e.symm (Fin.natAdd 4 j) := fun h => by
      have hv := congrArg Fin.val h
      rw [hpi, hpj] at hv; omega
    dsimp only [applyPinZero, clauseBlockMatrix]
    rw [hpinj, Bool.or_false]
    by_cases hpi_t : pinAt (e.symm (Fin.castAdd (6 * m + 1) i)) = true
    · simp [hpi_t, hne]
    · have hni : (e.symm (Fin.castAdd (6 * m + 1) i)).val < 4 := by rw [hpi]; exact i.isLt
      have hnj : ¬ ((e.symm (Fin.natAdd 4 j)).val < 4) := by rw [hpj]; omega
      simp [hpi_t, hne, hni, hnj]
  rw [he, permMat_blockLowerTri _ htri]
  have htl :
      (fun i j : Fin 4 =>
        applyPinZero (clauseBlockMatrix m) pinAt zeroAt
          (e.symm (Fin.castAdd (6 * m + 1) i))
          (e.symm (Fin.castAdd (6 * m + 1) j))) =
      applyPinZero clauseMat4
        (fun t => pinAt ⟨t.val, by dsimp [blockDim, trackLen]; omega⟩)
        (fun t => zeroAt ⟨t.val, by dsimp [blockDim, trackLen]; omega⟩) := by
    funext i j
    have hcast : ∀ t : Fin 4,
        e.symm (Fin.castAdd (6 * m + 1) t) = ⟨t.val, by dsimp [blockDim, trackLen]; omega⟩ :=
      fun _ => rfl
    rw [hcast i, hcast j]
    dsimp only [applyPinZero, clauseBlockMatrix]
    rw [dite_eq_left i.isLt, dite_eq_left j.isLt]
    simp only [Fin.ext_iff, Fin.eta]
  have hbr :
      (fun i j : Fin (6 * m + 1) =>
        applyPinZero (clauseBlockMatrix m) pinAt zeroAt
          (e.symm (Fin.natAdd 4 i))
          (e.symm (Fin.natAdd 4 j))) =
      fun i j => if i = j then 1 else 0 := by
    funext i j
    have hi4 : 4 ≤ (e.symm (Fin.natAdd 4 i)).val := by change 4 ≤ 4 + i.val; omega
    have hj4 : 4 ≤ (e.symm (Fin.natAdd 4 j)).val := by change 4 ≤ 4 + j.val; omega
    have hpi : pinAt (e.symm (Fin.natAdd 4 i)) = false := hpin3 _ (by omega)
    have hpj : pinAt (e.symm (Fin.natAdd 4 j)) = false := hpin3 _ (by omega)
    have hzi : zeroAt (e.symm (Fin.natAdd 4 i)) = false := hzero3 _ hi4
    dsimp only [applyPinZero, clauseBlockMatrix]
    rw [hpi, hpj, Bool.or_self, ite_eq_right Bool.false_ne_true, hzi, Bool.and_false,
      ite_eq_right Bool.false_ne_true,
      dite_eq_right (by omega : ¬ (e.symm (Fin.natAdd 4 i)).val < 4)]
    simp only [Equiv.apply_eq_iff_eq, Fin.natAdd_inj]
  rw [htl, hbr, permMat_identity, mul_one]
  let b₀ := !(pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩)
  let b₁ := !(pinAt ⟨1, by dsimp [blockDim, trackLen]; omega⟩)
  let b₂ := !(pinAt ⟨2, by dsimp [blockDim, trackLen]; omega⟩)
  have hpin_eq : (fun t : Fin 4 => pinAt ⟨t.val, by dsimp [blockDim, trackLen]; omega⟩) =
      (fun t => match t.val with | 0 => !b₀ | 1 => !b₁ | 2 => !b₂ | _ => false) := by
    funext t
    fin_cases t
    · simp [b₀]
    · simp [b₁]
    · simp [b₂]
    · simpa using hpin3 ⟨3, by dsimp [blockDim, trackLen]; omega⟩ (le_refl 3)
  rw [hpin_eq]
  exact clausePinnedMatrix_perm b₀ b₁ b₂ _

/-! ## Section 3: Variable Figure-8 Switch Gadget (`varRawMatrix`) -/

/-- Variable figure-8 `{0, 1}` matrix on `blockDim m = 2 * T + 1` vertices (`T = trackLen m ≥ 2`):
hub `0` has no self-loop and branches into Track A (`1..T`, true cycle) or Track B (`T+1..2T`,
false cycle); every non-hub vertex carries both a forward cycle edge and a weight-`1` self-loop. -/
def varRawMatrix (m : Nat) (r c : Fin (blockDim m)) : ℤ :=
  if r.val = 0 then
    if c.val = 1 ∨ c.val = trackLen m + 1 then 1 else 0
  else if r.val < trackLen m then
    if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0
  else if r.val = trackLen m then
    if c.val = trackLen m ∨ c.val = 0 then 1 else 0
  else if r.val < 2 * trackLen m then
    if c.val = r.val ∨ c.val = r.val + 1 then 1 else 0
  else
    if c.val = 2 * trackLen m ∨ c.val = 0 then 1 else 0

/-- Every entry of `varRawMatrix m` has `natAbs ≤ 1`. -/
theorem varRawMatrix_natAbs_le_one (m : Nat) (r c : Fin (blockDim m)) :
    (varRawMatrix m r c).natAbs ≤ 1 := by
  dsimp only [varRawMatrix]
  split_ifs <;> decide

/-- Track A (`true`) Hamiltonian cycle map `0 → 1 → ... → T → 0` fixing `T+1 .. 2T`. -/
private def trueCycleFn (m : Nat) (i : Fin (blockDim m)) : Fin (blockDim m) :=
  if h0 : i.val = 0 then ⟨1, by dsimp [blockDim, trackLen]; omega⟩
  else if ht : i.val < trackLen m then
    ⟨i.val + 1, by have hi := i.isLt; dsimp [blockDim, trackLen] at *; omega⟩
  else if he : i.val = trackLen m then ⟨0, by dsimp [blockDim, trackLen]; omega⟩
  else i

/-- Inverse of `trueCycleFn m`. -/
private def trueCycleInv (m : Nat) (i : Fin (blockDim m)) : Fin (blockDim m) :=
  if i.val = 0 then ⟨trackLen m, by dsimp [blockDim, trackLen]; omega⟩
  else if hle : i.val ≤ trackLen m then
    ⟨i.val - 1, by have hi := i.isLt; dsimp [blockDim, trackLen] at *; omega⟩
  else i

/-- Value-based characterization of `(trueCycleFn m i).val`. -/
private theorem trueCycleFn_val_eq (m : Nat) (i : Fin (blockDim m)) :
    (trueCycleFn m i).val =
      if i.val = 0 then 1
      else if i.val < trackLen m then i.val + 1
      else if i.val = trackLen m then 0
      else i.val := by
  dsimp only [trueCycleFn]
  split_ifs <;> rfl

/-- Value-based characterization of `(trueCycleInv m i).val`. -/
private theorem trueCycleInv_val_eq (m : Nat) (i : Fin (blockDim m)) :
    (trueCycleInv m i).val =
      if i.val = 0 then trackLen m
      else if i.val ≤ trackLen m then i.val - 1
      else i.val := by
  dsimp only [trueCycleInv]
  split_ifs <;> rfl

/-- Computable Track A cycle equivalence `Equiv.Perm (Fin (blockDim m))`. -/
private def trueCyclePerm (m : Nat) : Equiv.Perm (Fin (blockDim m)) where
  toFun := trueCycleFn m
  invFun := trueCycleInv m
  left_inv i := by
    apply Fin.ext
    rw [trueCycleInv_val_eq, trueCycleFn_val_eq]
    have hT : 2 ≤ trackLen m := by dsimp [trackLen]; omega
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ ((1 : Nat) = 0)),
        ite_eq_left (by omega : (1 : Nat) ≤ trackLen m), h0]
    · by_cases ht : i.val < trackLen m
      · rw [ite_eq_right h0, ite_eq_left ht, ite_eq_right (by omega : ¬ (i.val + 1 = 0)),
          ite_eq_left (by omega : i.val + 1 ≤ trackLen m)]
        omega
      · by_cases he : i.val = trackLen m
        · rw [ite_eq_right h0, ite_eq_right ht, ite_eq_left he, ite_eq_left rfl, he]
        · rw [ite_eq_right h0, ite_eq_right ht, ite_eq_right he, ite_eq_right h0,
            ite_eq_right (by omega : ¬ (i.val ≤ trackLen m))]
  right_inv i := by
    apply Fin.ext
    rw [trueCycleFn_val_eq, trueCycleInv_val_eq]
    have hT : 2 ≤ trackLen m := by dsimp [trackLen]; omega
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ (trackLen m = 0)),
        ite_eq_right (Nat.lt_irrefl (trackLen m)), ite_eq_left rfl, h0]
    · by_cases hle : i.val ≤ trackLen m
      · by_cases h1 : i.val = 1
        · rw [ite_eq_right h0, ite_eq_left hle, h1, ite_eq_left rfl]
        · rw [ite_eq_right h0, ite_eq_left hle, ite_eq_right (by omega : ¬ (i.val - 1 = 0)),
            ite_eq_left (by omega : i.val - 1 < trackLen m)]
          omega
      · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_right h0,
          ite_eq_right (by omega : ¬ (i.val < trackLen m)),
          ite_eq_right (by omega : ¬ (i.val = trackLen m))]

/-- Track B (`false`) Hamiltonian cycle map `0 → T+1 → ... → 2T → 0` fixing `1 .. T`. -/
private def falseCycleFn (m : Nat) (i : Fin (blockDim m)) : Fin (blockDim m) :=
  if h0 : i.val = 0 then ⟨trackLen m + 1, by dsimp [blockDim, trackLen]; omega⟩
  else if hle : i.val ≤ trackLen m then i
  else if h2t : i.val < 2 * trackLen m then
    ⟨i.val + 1, by have hi := i.isLt; dsimp [blockDim, trackLen] at *; omega⟩
  else ⟨0, by dsimp [blockDim, trackLen]; omega⟩

/-- Inverse of `falseCycleFn m`. -/
private def falseCycleInv (m : Nat) (i : Fin (blockDim m)) : Fin (blockDim m) :=
  if i.val = 0 then ⟨2 * trackLen m, by dsimp [blockDim, trackLen]; omega⟩
  else if hle : i.val ≤ trackLen m then i
  else if h1 : i.val = trackLen m + 1 then ⟨0, by dsimp [blockDim, trackLen]; omega⟩
  else ⟨i.val - 1, by have hi := i.isLt; dsimp [blockDim, trackLen] at *; omega⟩

/-- Value-based characterization of `(falseCycleFn m i).val`. -/
private theorem falseCycleFn_val_eq (m : Nat) (i : Fin (blockDim m)) :
    (falseCycleFn m i).val =
      if i.val = 0 then trackLen m + 1
      else if i.val ≤ trackLen m then i.val
      else if i.val < 2 * trackLen m then i.val + 1
      else 0 := by
  dsimp only [falseCycleFn]
  split_ifs <;> rfl

/-- Value-based characterization of `(falseCycleInv m i).val`. -/
private theorem falseCycleInv_val_eq (m : Nat) (i : Fin (blockDim m)) :
    (falseCycleInv m i).val =
      if i.val = 0 then 2 * trackLen m
      else if i.val ≤ trackLen m then i.val
      else if i.val = trackLen m + 1 then 0
      else i.val - 1 := by
  dsimp only [falseCycleInv]
  split_ifs <;> rfl

/-- Computable Track B cycle equivalence `Equiv.Perm (Fin (blockDim m))`. -/
private def falseCyclePerm (m : Nat) : Equiv.Perm (Fin (blockDim m)) where
  toFun := falseCycleFn m
  invFun := falseCycleInv m
  left_inv i := by
    apply Fin.ext
    rw [falseCycleInv_val_eq, falseCycleFn_val_eq]
    have hi : i.val < 2 * trackLen m + 1 := i.isLt
    have hT : 2 ≤ trackLen m := by dsimp [trackLen]; omega
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ (trackLen m + 1 = 0)),
        ite_eq_right (by omega : ¬ (trackLen m + 1 ≤ trackLen m)),
        ite_eq_left rfl, h0]
    · by_cases hle : i.val ≤ trackLen m
      · rw [ite_eq_right h0, ite_eq_left hle, ite_eq_right h0, ite_eq_left hle]
      · by_cases h2t : i.val < 2 * trackLen m
        · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_left h2t,
            ite_eq_right (by omega : ¬ (i.val + 1 = 0)),
            ite_eq_right (by omega : ¬ (i.val + 1 ≤ trackLen m)),
            ite_eq_right (by omega : ¬ (i.val + 1 = trackLen m + 1))]
          omega
        · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_right h2t, ite_eq_left rfl]
          omega
  right_inv i := by
    apply Fin.ext
    rw [falseCycleFn_val_eq, falseCycleInv_val_eq]
    have hi : i.val < 2 * trackLen m + 1 := i.isLt
    have hT : 2 ≤ trackLen m := by dsimp [trackLen]; omega
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ (2 * trackLen m = 0)),
        ite_eq_right (by omega : ¬ (2 * trackLen m ≤ trackLen m)),
        ite_eq_right (Nat.lt_irrefl (2 * trackLen m)), h0]
    · by_cases hle : i.val ≤ trackLen m
      · rw [ite_eq_right h0, ite_eq_left hle, ite_eq_right h0, ite_eq_left hle]
      · by_cases h1 : i.val = trackLen m + 1
        · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_left h1, ite_eq_left rfl, h1]
        · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_right h1,
            ite_eq_right (by omega : ¬ (i.val - 1 = 0)),
            ite_eq_right (by omega : ¬ (i.val - 1 ≤ trackLen m)),
            ite_eq_left (by omega : i.val - 1 < 2 * trackLen m)]
          omega

/-- `trueCyclePerm m` and `falseCyclePerm m` are distinct since `0 ↦ 1 ≠ T + 1`. -/
private theorem trueCyclePerm_ne_falseCyclePerm (m : Nat) :
    trueCyclePerm m ≠ falseCyclePerm m := by
  intro h
  have hv := congrArg Fin.val (Equiv.congr_fun h ⟨0, by dsimp [blockDim, trackLen]; omega⟩)
  change (trueCycleFn m ⟨0, by dsimp [blockDim, trackLen]; omega⟩).val =
    (falseCycleFn m ⟨0, by dsimp [blockDim, trackLen]; omega⟩).val at hv
  rw [trueCycleFn_val_eq, falseCycleFn_val_eq] at hv
  dsimp only [trackLen] at hv
  simp only [↓reduceIte] at hv
  omega

/-- Any permutation `σ` with nonzero product weight in `applyPinZero (varRawMatrix m) pinAt zeroAt`
(when `pinAt 0 = false`) must be either `trueCyclePerm m` or `falseCyclePerm m`. -/
private theorem varPinned_nonzero_perm_cases (m : Nat) (pinAt zeroAt : Fin (blockDim m) → Bool)
    (hpin0 : pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩ = false)
    {σ : Equiv.Perm (Fin (blockDim m))}
    (hnz : (∏ r : Fin (blockDim m), applyPinZero (varRawMatrix m) pinAt zeroAt r (σ r)) ≠ 0) :
    σ = trueCyclePerm m ∨ σ = falseCyclePerm m := by
  have hT_eq : trackLen m = 3 * m + 2 := rfl
  have hD_eq : blockDim m = 2 * trackLen m + 1 := rfl
  have hT2 : 2 ≤ trackLen m := by omega
  have hrow : ∀ r : Fin (blockDim m),
      applyPinZero (varRawMatrix m) pinAt zeroAt r (σ r) ≠ 0 :=
    fun r hz => hnz (Finset.prod_eq_zero (Finset.mem_univ r) hz)
  have hedge : ∀ r : Fin (blockDim m), r ≠ σ r → varRawMatrix m r (σ r) ≠ 0 := by
    intro r hne hzero
    apply hrow r
    cases hp : pinAt r || pinAt (σ r) <;> simp [applyPinZero, hp, hne, hzero]
  let z0 : Fin (blockDim m) := ⟨0, by omega⟩
  have h0ne : z0 ≠ σ z0 := by
    intro hself
    have hr := hrow z0
    dsimp only [applyPinZero] at hr
    rw [← hself, hpin0, Bool.or_self] at hr
    simp only [Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and] at hr
    cases hz0 : zeroAt z0
    · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hr
      dsimp only [varRawMatrix, z0] at hr
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = trackLen m + 1))] at hr
      exact hr rfl
    · simp [hz0] at hr
  have h0_mem : (σ z0).val = 1 ∨ (σ z0).val = trackLen m + 1 := by
    have hv := hedge z0 h0ne
    dsimp only [varRawMatrix, z0] at hv
    simp only [↓reduceIte] at hv
    by_cases hc : (σ z0).val = 1 ∨ (σ z0).val = trackLen m + 1
    · exact hc
    · rw [ite_eq_right hc] at hv; exact absurd rfl hv
  rcases h0_mem with h0_true | h0_false
  · left
    have hwalk : ∀ k (hk : k < trackLen m), (σ ⟨k, by omega⟩).val = k + 1 := by
      intro k
      induction k with
      | zero => intro _; exact h0_true
      | succ k ih =>
          intro hk
          let rk : Fin (blockDim m) := ⟨k + 1, by omega⟩
          let pk : Fin (blockDim m) := ⟨k, by omega⟩
          have hrk_val : rk.val = k + 1 := rfl
          have hpk : σ pk = rk := Fin.ext (ih (Nat.lt_of_succ_lt hk))
          have hne_self : rk ≠ σ rk := fun h => by
            have := congrArg Fin.val (σ.injective (hpk.trans h))
            dsimp [pk, rk] at this; omega
          have hv := hedge rk hne_self
          dsimp only [varRawMatrix] at hv
          simp only [hrk_val] at hv
          rw [ite_eq_right (by omega : ¬ (k + 1 = 0)), ite_eq_left hk] at hv
          by_cases hc : (σ rk).val = k + 1 ∨ (σ rk).val = k + 2
          · rcases hc with hc1 | hc2
            · exfalso; exact hne_self (Fin.ext hc1.symm)
            · exact hc2
          · rw [ite_eq_right hc] at hv; exact absurd rfl hv
    have hlastT : (σ ⟨trackLen m, by omega⟩).val = 0 := by
      let rT : Fin (blockDim m) := ⟨trackLen m, by omega⟩
      let pT : Fin (blockDim m) := ⟨trackLen m - 1, by omega⟩
      have hrT_val : rT.val = trackLen m := rfl
      have hpT : σ pT = rT := Fin.ext (by
        have h := hwalk (trackLen m - 1) (by omega)
        change (σ pT).val = trackLen m - 1 + 1 at h
        omega)
      have hne_self : rT ≠ σ rT := fun h => by
        have := congrArg Fin.val (σ.injective (hpT.trans h))
        dsimp [pT, rT] at this; omega
      have hv := hedge rT hne_self
      dsimp only [varRawMatrix] at hv
      simp only [hrT_val] at hv
      rw [ite_eq_right (by omega : ¬ (trackLen m = 0)),
        ite_eq_right (Nat.lt_irrefl (trackLen m)), ite_true] at hv
      by_cases hc : (σ rT).val = trackLen m ∨ (σ rT).val = 0
      · rcases hc with hc1 | hc2
        · exfalso; exact hne_self (Fin.ext hc1.symm)
        · exact hc2
      · rw [ite_eq_right hc] at hv; exact absurd rfl hv
    have hfix_B : ∀ d (hd : d < trackLen m),
        (σ ⟨2 * trackLen m - d, by omega⟩).val = 2 * trackLen m - d := by
      intro d
      induction d with
      | zero =>
          intro _
          let r2T : Fin (blockDim m) := ⟨2 * trackLen m, by omega⟩
          have hr2T_val : r2T.val = 2 * trackLen m := rfl
          by_cases hself : r2T = σ r2T
          · exact (congrArg Fin.val hself).symm
          · exfalso
            have hv := hedge r2T hself
            dsimp only [varRawMatrix] at hv
            simp only [hr2T_val] at hv
            rw [ite_eq_right (by omega : ¬ (2 * trackLen m = 0)),
              ite_eq_right (by omega : ¬ (2 * trackLen m < trackLen m)),
              ite_eq_right (by omega : ¬ (2 * trackLen m = trackLen m)),
              ite_eq_right (Nat.lt_irrefl (2 * trackLen m))] at hv
            by_cases hc : (σ r2T).val = 2 * trackLen m ∨ (σ r2T).val = 0
            · rcases hc with hc1 | hc2
              · exact hself (Fin.ext hc1.symm)
              · have hinj := σ.injective (Fin.ext (hc2.trans hlastT.symm))
                have := congrArg Fin.val hinj
                dsimp [r2T] at this; omega
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
      | succ d ih =>
          intro hd
          let rd : Fin (blockDim m) := ⟨2 * trackLen m - (d + 1), by omega⟩
          have hrd_val : rd.val = 2 * trackLen m - (d + 1) := rfl
          by_cases hself : rd = σ rd
          · exact (congrArg Fin.val hself).symm
          · exfalso
            have hv := hedge rd hself
            dsimp only [varRawMatrix] at hv
            rw [ite_eq_right (by omega : ¬ (rd.val = 0)),
              ite_eq_right (by omega : ¬ (rd.val < trackLen m)),
              ite_eq_right (by omega : ¬ (rd.val = trackLen m)),
              ite_eq_left (by omega : rd.val < 2 * trackLen m)] at hv
            by_cases hc : (σ rd).val = rd.val ∨ (σ rd).val = rd.val + 1
            · rcases hc with hc1 | hc2
              · exact hself (Fin.ext hc1.symm)
              · let nxt : Fin (blockDim m) := ⟨2 * trackLen m - d, by omega⟩
                have hnxt : σ nxt = nxt := Fin.ext (ih (Nat.lt_of_succ_lt hd))
                have hc_nxt : σ rd = nxt := Fin.ext (by
                  change (σ rd).val = 2 * trackLen m - d; omega)
                have hinj := σ.injective (hc_nxt.trans hnxt.symm)
                have := congrArg Fin.val hinj
                dsimp [rd, nxt] at this; omega
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
    refine Equiv.ext fun i => Fin.ext ?_
    change (σ i).val = (trueCycleFn m i).val
    rw [trueCycleFn_val_eq]
    have hi_lt : i.val < 2 * trackLen m + 1 := i.isLt
    split_ifs with h1 h2 h3
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h1
      rw [hi0]; exact hwalk 0 (by omega)
    · have hik : (⟨i.val, by omega⟩ : Fin (blockDim m)) = i := Fin.ext rfl
      rw [← hik]; exact hwalk i.val h2
    · have hit : i = ⟨trackLen m, by omega⟩ := Fin.ext h3
      rw [hit]; exact hlastT
    · have hd : 2 * trackLen m - i.val < trackLen m := by omega
      have hf := hfix_B (2 * trackLen m - i.val) hd
      have hieq : (⟨2 * trackLen m - (2 * trackLen m - i.val), by omega⟩ : Fin (blockDim m)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hieq] at hf
      exact hf.trans (by omega)
  · right
    have hwalk0 : (σ ⟨0, by omega⟩).val = trackLen m + 1 := h0_false
    have hwalkB : ∀ k (hk : k < trackLen m),
        (σ ⟨trackLen m + 1 + k, by omega⟩).val =
          if k + 1 = trackLen m then 0 else trackLen m + 1 + (k + 1) := by
      intro k
      induction k with
      | zero =>
          intro _
          let r1 : Fin (blockDim m) := ⟨trackLen m + 1, by omega⟩
          have hr1_val : r1.val = trackLen m + 1 := rfl
          have hr1 : σ z0 = r1 := Fin.ext hwalk0
          have hne_self : r1 ≠ σ r1 := fun h => by
            have := congrArg Fin.val (σ.injective (hr1.trans h))
            dsimp [z0, r1] at this; omega
          have hv := hedge r1 hne_self
          dsimp only [varRawMatrix] at hv
          simp only [hr1_val] at hv
          rw [ite_eq_right (by omega : ¬ (trackLen m + 1 = 0)),
            ite_eq_right (by omega : ¬ (trackLen m + 1 < trackLen m)),
            ite_eq_right (by omega : ¬ (trackLen m + 1 = trackLen m)),
            ite_eq_left (by omega : trackLen m + 1 < 2 * trackLen m)] at hv
          by_cases hc : (σ r1).val = trackLen m + 1 ∨ (σ r1).val = trackLen m + 1 + 1
          · rcases hc with hc1 | hc2
            · exfalso; exact hne_self (Fin.ext hc1.symm)
            · have hk1 : ¬ (0 + 1 = trackLen m) := by omega
              rw [ite_eq_right hk1]; exact hc2
          · rw [ite_eq_right hc] at hv; exact absurd rfl hv
      | succ k ih =>
          intro hk
          have hk1 : ¬ (k + 1 = trackLen m) := by omega
          let rk : Fin (blockDim m) := ⟨trackLen m + 1 + (k + 1), by omega⟩
          let pk : Fin (blockDim m) := ⟨trackLen m + 1 + k, by omega⟩
          have hrk_val : rk.val = trackLen m + 1 + (k + 1) := rfl
          have hpk : σ pk = rk := Fin.ext (by
            have h := ih (Nat.lt_of_succ_lt hk)
            rw [ite_eq_right hk1] at h
            exact h)
          have hne_self : rk ≠ σ rk := fun h => by
            have := congrArg Fin.val (σ.injective (hpk.trans h))
            dsimp [pk, rk] at this; omega
          have hv := hedge rk hne_self
          dsimp only [varRawMatrix] at hv
          rw [ite_eq_right (by omega : ¬ (rk.val = 0)),
            ite_eq_right (by omega : ¬ (rk.val < trackLen m)),
            ite_eq_right (by omega : ¬ (rk.val = trackLen m))] at hv
          by_cases hlt2 : trackLen m + 1 + (k + 1) < 2 * trackLen m
          · rw [ite_eq_left (by omega : rk.val < 2 * trackLen m)] at hv
            by_cases hc : (σ rk).val = rk.val ∨ (σ rk).val = rk.val + 1
            · rcases hc with hc1 | hc2
              · exfalso; exact hne_self (Fin.ext hc1.symm)
              · rw [ite_eq_right (by omega : ¬ (k + 1 + 1 = trackLen m))]
                omega
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
          · rw [ite_eq_right (by omega : ¬ (rk.val < 2 * trackLen m))] at hv
            have he2t : k + 1 + 1 = trackLen m := by omega
            by_cases hc : (σ rk).val = 2 * trackLen m ∨ (σ rk).val = 0
            · rcases hc with hc1 | hc2
              · exfalso; apply hne_self; apply Fin.ext; omega
              · rw [ite_eq_left he2t]; exact hc2
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
    have hlast2T : (σ ⟨2 * trackLen m, by omega⟩).val = 0 := by
      have h := hwalkB (trackLen m - 1) (by omega)
      have heq : trackLen m - 1 + 1 = trackLen m := by omega
      have hidx : (⟨trackLen m + 1 + (trackLen m - 1), by omega⟩ : Fin (blockDim m)) =
          ⟨2 * trackLen m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, ite_eq_left heq] at h
      exact h
    have hfix_A : ∀ d (hd : d < trackLen m),
        (σ ⟨trackLen m - d, by omega⟩).val = trackLen m - d := by
      intro d
      induction d with
      | zero =>
          intro _
          let rT : Fin (blockDim m) := ⟨trackLen m, by omega⟩
          have hrT_val : rT.val = trackLen m := rfl
          by_cases hself : rT = σ rT
          · exact (congrArg Fin.val hself).symm
          · exfalso
            have hv := hedge rT hself
            dsimp only [varRawMatrix] at hv
            simp only [hrT_val] at hv
            rw [ite_eq_right (by omega : ¬ (trackLen m = 0)),
              ite_eq_right (Nat.lt_irrefl (trackLen m)), ite_true] at hv
            by_cases hc : (σ rT).val = trackLen m ∨ (σ rT).val = 0
            · rcases hc with hc1 | hc2
              · exact hself (Fin.ext hc1.symm)
              · have hinj := σ.injective (Fin.ext (hc2.trans hlast2T.symm))
                have := congrArg Fin.val hinj
                dsimp [rT] at this; omega
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
      | succ d ih =>
          intro hd
          let rd : Fin (blockDim m) := ⟨trackLen m - (d + 1), by omega⟩
          have hrd_val : rd.val = trackLen m - (d + 1) := rfl
          by_cases hself : rd = σ rd
          · exact (congrArg Fin.val hself).symm
          · exfalso
            have hv := hedge rd hself
            dsimp only [varRawMatrix] at hv
            rw [ite_eq_right (by omega : ¬ (rd.val = 0)),
              ite_eq_left (by omega : rd.val < trackLen m)] at hv
            by_cases hc : (σ rd).val = rd.val ∨ (σ rd).val = rd.val + 1
            · rcases hc with hc1 | hc2
              · exact hself (Fin.ext hc1.symm)
              · let nxt : Fin (blockDim m) := ⟨trackLen m - d, by omega⟩
                have hnxt : σ nxt = nxt := Fin.ext (ih (Nat.lt_of_succ_lt hd))
                have hc_nxt : σ rd = nxt := Fin.ext (by
                  change (σ rd).val = trackLen m - d; omega)
                have hinj := σ.injective (hc_nxt.trans hnxt.symm)
                have := congrArg Fin.val hinj
                dsimp [rd, nxt] at this; omega
            · rw [ite_eq_right hc] at hv; exact absurd rfl hv
    refine Equiv.ext fun i => Fin.ext ?_
    change (σ i).val = (falseCycleFn m i).val
    rw [falseCycleFn_val_eq]
    have hi_lt : i.val < 2 * trackLen m + 1 := i.isLt
    split_ifs with h1 h2 h3
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h1
      rw [hi0]; exact hwalk0
    · have hd : trackLen m - i.val < trackLen m := by omega
      have hf := hfix_A (trackLen m - i.val) hd
      have hieq : (⟨trackLen m - (trackLen m - i.val), by omega⟩ : Fin (blockDim m)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hieq] at hf; exact hf.trans (by omega)
    · have hk : i.val - (trackLen m + 1) < trackLen m := by omega
      have hw := hwalkB (i.val - (trackLen m + 1)) hk
      have hieq : (⟨trackLen m + 1 + (i.val - (trackLen m + 1)), by omega⟩ : Fin (blockDim m)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hieq] at hw
      rw [ite_eq_right (by omega : ¬ (i.val - (trackLen m + 1) + 1 = trackLen m))] at hw
      exact hw.trans (by omega)
    · have hi_eq : i = ⟨2 * trackLen m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]; exact hlast2T

/-- Product weight of `trueCyclePerm m` in `applyPinZero (varRawMatrix m) pinAt zeroAt`. -/
private theorem varPinned_trueCycle_weight (m : Nat) (pinAt zeroAt : Fin (blockDim m) → Bool)
    (hpin0 : pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩ = false)
    (hdisj : ∀ r : Fin (blockDim m), ¬(pinAt r = true ∧ zeroAt r = true)) :
    (∏ r : Fin (blockDim m), applyPinZero (varRawMatrix m) pinAt zeroAt r (trueCyclePerm m r)) =
      if (∀ r : Fin (blockDim m),
          (1 ≤ r.val ∧ r.val ≤ trackLen m → pinAt r = false) ∧
          (trackLen m + 1 ≤ r.val → zeroAt r = false))
      then 1 else 0 := by
  have hT_eq : trackLen m = 3 * m + 2 := rfl
  have hD_eq : blockDim m = 2 * trackLen m + 1 := rfl
  have hT2 : 2 ≤ trackLen m := by omega
  have hperm_eq : ∀ r, trueCyclePerm m r = trueCycleFn m r := fun _ => rfl
  split_ifs with hok
  · refine Finset.prod_eq_one fun r _ => ?_
    have hr_lt : r.val < 2 * trackLen m + 1 := r.isLt
    rw [hperm_eq]
    dsimp only [trueCycleFn]
    split_ifs with h0 ht he
    · have hne : r ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; rw [h0] at this; omega
      have hp0 : pinAt r = false := by
        have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hpin0
      have hp1 : pinAt ⟨1, by omega⟩ = false :=
        (hok ⟨1, by omega⟩).1 ⟨by dsimp only; omega, by dsimp only; omega⟩
      simp only [applyPinZero, hp0, hp1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_left h0, ite_eq_left (Or.inl rfl)]
    · have hne : r ≠ ⟨r.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      have hpr : pinAt r = false := (hok r).1 ⟨by omega, by omega⟩
      have hpn : pinAt ⟨r.val + 1, by omega⟩ = false :=
        (hok ⟨r.val + 1, by omega⟩).1 ⟨by dsimp only; omega, by dsimp only; omega⟩
      simp only [applyPinZero, hpr, hpn, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_right h0, ite_eq_left ht, ite_eq_left (Or.inr rfl)]
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      have hpr : pinAt r = false := (hok r).1 ⟨by omega, by omega⟩
      simp only [applyPinZero, hpr, hpin0, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_left he, ite_eq_left (Or.inr rfl)]
    · have hgt : trackLen m + 1 ≤ r.val := by omega
      have hzr : zeroAt r = false := (hok r).2 hgt
      dsimp only [applyPinZero, varRawMatrix]
      by_cases hpr : pinAt r = true
      · simp [hpr]
      · have hprf : pinAt r = false := Bool.eq_false_iff.mpr hpr
        rw [hprf, Bool.or_self, ite_eq_right Bool.false_ne_true,
          hzr, Bool.and_false, ite_eq_right Bool.false_ne_true,
          ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hlt2 : r.val < 2 * trackLen m
        · rw [ite_eq_left hlt2, ite_eq_left (Or.inl rfl)]
        · have hr2 : r.val = 2 * trackLen m := by omega
          rw [ite_eq_right hlt2, ite_eq_left (Or.inl hr2)]
  · push Not at hok
    rcases hok with ⟨r, hr⟩
    have hr_lt : r.val < 2 * trackLen m + 1 := r.isLt
    by_cases hA : (1 ≤ r.val ∧ r.val ≤ trackLen m → pinAt r = false)
    · obtain ⟨hgt, hzero_f⟩ := hr hA
      have hzero_true : zeroAt r = true := Bool.eq_true_of_not_eq_false hzero_f
      have hpin_false : pinAt r = false := by
        by_contra hpt
        exact hdisj r ⟨Bool.eq_true_of_not_eq_false hpt, hzero_true⟩
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [hperm_eq]
      have hfix : trueCycleFn m r = r := by
        apply Fin.ext
        rw [trueCycleFn_val_eq, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hfix]
      dsimp only [applyPinZero]
      rw [hpin_false, Bool.or_self, ite_eq_right Bool.false_ne_true,
        hzero_true, Bool.and_true, decide_eq_true rfl, ite_eq_left rfl]
    · obtain ⟨h1, hpin_f⟩ := Classical.not_imp.mp hA
      have hpinr : pinAt r = true := Bool.eq_true_of_not_eq_false hpin_f
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [hperm_eq]
      dsimp only [applyPinZero]
      have hne : r ≠ trueCycleFn m r := by
        intro h
        have hv := congrArg Fin.val h
        rw [trueCycleFn_val_eq] at hv
        split_ifs at hv <;> omega
      rw [hpinr, Bool.true_or, ite_eq_left rfl, ite_eq_right hne]

/-- Product weight of `falseCyclePerm m` in `applyPinZero (varRawMatrix m) pinAt zeroAt`. -/
private theorem varPinned_falseCycle_weight (m : Nat) (pinAt zeroAt : Fin (blockDim m) → Bool)
    (hpin0 : pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩ = false)
    (hdisj : ∀ r : Fin (blockDim m), ¬(pinAt r = true ∧ zeroAt r = true)) :
    (∏ r : Fin (blockDim m), applyPinZero (varRawMatrix m) pinAt zeroAt r (falseCyclePerm m r)) =
      if (∀ r : Fin (blockDim m),
          (trackLen m + 1 ≤ r.val → pinAt r = false) ∧
          (1 ≤ r.val ∧ r.val ≤ trackLen m → zeroAt r = false))
      then 1 else 0 := by
  have hT_eq : trackLen m = 3 * m + 2 := rfl
  have hD_eq : blockDim m = 2 * trackLen m + 1 := rfl
  have hT2 : 2 ≤ trackLen m := by omega
  have hperm_eq : ∀ r, falseCyclePerm m r = falseCycleFn m r := fun _ => rfl
  split_ifs with hok
  · refine Finset.prod_eq_one fun r _ => ?_
    have hr_lt : r.val < 2 * trackLen m + 1 := r.isLt
    rw [hperm_eq]
    dsimp only [falseCycleFn]
    split_ifs with h0 hle h2t
    · have hne : r ≠ ⟨trackLen m + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; rw [h0] at this; omega
      have hp0 : pinAt r = false := by
        have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hpin0
      have hp1 : pinAt ⟨trackLen m + 1, by omega⟩ = false :=
        (hok ⟨trackLen m + 1, by omega⟩).1 (by dsimp only; omega)
      simp only [applyPinZero, hp0, hp1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_left h0, ite_eq_left (Or.inr rfl)]
    · have hr_ge : 1 ≤ r.val := by omega
      have hzr : zeroAt r = false := (hok r).2 ⟨hr_ge, hle⟩
      dsimp only [applyPinZero, varRawMatrix]
      by_cases hpr : pinAt r = true
      · simp [hpr]
      · have hprf : pinAt r = false := Bool.eq_false_iff.mpr hpr
        rw [hprf, Bool.or_self, ite_eq_right Bool.false_ne_true,
          hzr, Bool.and_false, ite_eq_right Bool.false_ne_true, ite_eq_right h0]
        by_cases hlt : r.val < trackLen m
        · rw [ite_eq_left hlt, ite_eq_left (Or.inl rfl)]
        · have hrT : r.val = trackLen m := by omega
          rw [ite_eq_right hlt, ite_eq_left hrT, ite_eq_left (Or.inl hrT)]
    · have hne : r ≠ ⟨r.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      have hpr : pinAt r = false := (hok r).1 (by omega)
      have hpn : pinAt ⟨r.val + 1, by omega⟩ = false :=
        (hok ⟨r.val + 1, by omega⟩).1 (by dsimp only; omega)
      simp only [applyPinZero, hpr, hpn, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h2t, ite_eq_left (Or.inr rfl)]
    · have hne : r ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      have hpr : pinAt r = false := (hok r).1 (by omega)
      simp only [applyPinZero, hpr, hpin0, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hne, decide_false, Bool.false_and]
      dsimp only [varRawMatrix]
      rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (Or.inr rfl)]
  · push Not at hok
    rcases hok with ⟨r, hr⟩
    have hr_lt : r.val < 2 * trackLen m + 1 := r.isLt
    by_cases hA : (trackLen m + 1 ≤ r.val → pinAt r = false)
    · obtain ⟨⟨_, hrle⟩, hzero_f⟩ := hr hA
      have hzero_true : zeroAt r = true := Bool.eq_true_of_not_eq_false hzero_f
      have hpin_false : pinAt r = false := by
        by_contra hpt
        exact hdisj r ⟨Bool.eq_true_of_not_eq_false hpt, hzero_true⟩
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [hperm_eq]
      have hfix : falseCycleFn m r = r := by
        apply Fin.ext
        rw [falseCycleFn_val_eq, ite_eq_right (by omega), ite_eq_left hrle]
      rw [hfix]
      dsimp only [applyPinZero]
      rw [hpin_false, Bool.or_self, ite_eq_right Bool.false_ne_true,
        hzero_true, Bool.and_true, decide_eq_true rfl, ite_eq_left rfl]
    · obtain ⟨_, hpin_f⟩ := Classical.not_imp.mp hA
      have hpinr : pinAt r = true := Bool.eq_true_of_not_eq_false hpin_f
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [hperm_eq]
      dsimp only [applyPinZero]
      have hne : r ≠ falseCycleFn m r := by
        intro h
        have hv := congrArg Fin.val h
        rw [falseCycleFn_val_eq] at hv
        split_ifs at hv <;> omega
      rw [hpinr, Bool.true_or, ite_eq_left rfl, ite_eq_right hne]

/-- **Variable Figure-8 Permanent Identity (`varPinnedMatrix_perm`):**
Under any disjoint `(pinAt, zeroAt)` assignment with `pinAt 0 = false`, the permanent of the
restricted variable gadget equals the sum over `val ∈ {false, true}` of consistency indicators. -/
theorem varPinnedMatrix_perm (m : Nat) (pinAt zeroAt : Fin (blockDim m) → Bool)
    (hpin0 : pinAt ⟨0, by dsimp [blockDim, trackLen]; omega⟩ = false)
    (hdisj : ∀ r : Fin (blockDim m), ¬(pinAt r = true ∧ zeroAt r = true)) :
    permMat (blockDim m) (applyPinZero (varRawMatrix m) pinAt zeroAt) =
      (if (∀ r : Fin (blockDim m),
          (trackLen m + 1 ≤ r.val → pinAt r = false) ∧
          (1 ≤ r.val ∧ r.val ≤ trackLen m → zeroAt r = false))
      then 1 else 0) +
      (if (∀ r : Fin (blockDim m),
          (1 ≤ r.val ∧ r.val ≤ trackLen m → pinAt r = false) ∧
          (trackLen m + 1 ≤ r.val → zeroAt r = false))
      then 1 else 0) := by
  rw [permMat_eq_sum_perm]
  let W := fun σ : Equiv.Perm (Fin (blockDim m)) =>
    ∏ r : Fin (blockDim m), applyPinZero (varRawMatrix m) pinAt zeroAt r (σ r)
  have hsub : (∑ σ : Equiv.Perm (Fin (blockDim m)), W σ) =
      ∑ σ ∈ ({trueCyclePerm m, falseCyclePerm m} : Finset (Equiv.Perm (Fin (blockDim m)))), W σ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    by_contra hnz
    rcases varPinned_nonzero_perm_cases m pinAt zeroAt hpin0 hnz with rfl | rfl
    · exact hnot (Finset.mem_insert_self _ _)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hsub, Finset.sum_pair (trueCyclePerm_ne_falseCyclePerm m), add_comm]
  dsimp only [W]
  rw [varPinned_trueCycle_weight m pinAt zeroAt hpin0 hdisj,
    varPinned_falseCycle_weight m pinAt zeroAt hpin0 hdisj]

/-! ## Section 4: Global Valiant Assembly (`valiantMatrix`, `valiant_threeCNF_perm_eq`) -/

/-- Helper bound converting `x < 3 * m` into `x / 3 < m`. -/
private theorem div3_lt {x m : Nat} (hx : x < 3 * m) : x / 3 < m := by omega

/-- Arithmetic identities `(3 * k + 1) / 3 = k` and `(3 * k + 2) / 3 = k`. -/
private theorem div3_add_eq (k : Nat) : (3 * k + 1) / 3 = k ∧ (3 * k + 2) / 3 = k :=
  ⟨by omega, by omega⟩

/-- Literal index `k ∈ Fin (3 * Φ.length)` inside `Φ : ThreeCNF n`. -/
def litAt {n : Nat} (Φ : ThreeCNF n) (k : Fin (3 * Φ.length)) : Lit3 n :=
  let c := Φ.get ⟨k.val / 3, div3_lt k.isLt⟩
  match k.val % 3 with
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2

/-- Relation between `litAt` and `evalClause3`: a clause evaluates to `true` iff at least one of its
three `litAt` positions evaluates to `true`. -/
private theorem evalClause3_iff_litAt {n : Nat} (Φ : ThreeCNF n) (j : Fin Φ.length)
    (a : Assignment n) :
    evalClause3 (Φ.get j) a =
      (evalLit3 (litAt Φ ⟨3 * j.val, by have := j.isLt; omega⟩) a ||
       evalLit3 (litAt Φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩) a ||
       evalLit3 (litAt Φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩) a) := by
  have hj := j.isLt
  have heq0 : (⟨(3 * j.val) / 3,
      div3_lt (by omega : 3 * j.val < 3 * Φ.length)⟩ : Fin Φ.length) = j :=
    Fin.ext (Nat.mul_div_right _ (by decide))
  have heq1 : (⟨(3 * j.val + 1) / 3,
      div3_lt (by omega : 3 * j.val + 1 < 3 * Φ.length)⟩ : Fin Φ.length) = j :=
    Fin.ext (div3_add_eq j.val).1
  have heq2 : (⟨(3 * j.val + 2) / 3,
      div3_lt (by omega : 3 * j.val + 2 < 3 * Φ.length)⟩ : Fin Φ.length) = j :=
    Fin.ext (div3_add_eq j.val).2
  dsimp only [evalClause3, litAt]
  rw [heq0, heq1, heq2, show (3 * j.val) % 3 = 0 by omega,
    show (3 * j.val + 1) % 3 = 1 by omega, show (3 * j.val + 2) % 3 = 2 by omega]
  rfl

/-- Relation between `evalThreeCNF` and `litAt`: `Φ` is satisfied by `a` iff for every clause `j`,
at least one of its three `litAt` indices evaluates to `true`. -/
private theorem evalThreeCNF_iff_forall_litAt {n : Nat} (Φ : ThreeCNF n) (a : Assignment n) :
    evalThreeCNF Φ a = true ↔
      ∀ j : Fin Φ.length,
        (evalLit3 (litAt Φ ⟨3 * j.val, by have := j.isLt; omega⟩) a ||
         evalLit3 (litAt Φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩) a ||
         evalLit3 (litAt Φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩) a) = true := by
  rw [evalThreeCNF, List.all_eq_true]
  constructor
  · intro h j
    rw [← evalClause3_iff_litAt]
    exact h (Φ.get j) (List.get_mem Φ j)
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    rw [evalClause3_iff_litAt]
    exact h j

/-- Base block-diagonal dimension `blockDim m * (n + m + 1)` before XOR splicing (`≥ 5` always,
with the final block acting as a neutral weight-`1` identity block). -/
abbrev valiantBaseDim (n m : Nat) : Nat := blockDim m * (n + m + 1)

/-- Final matrix dimension `stageDim (valiantBaseDim n m) (3 * m)` after splicing all `3 * m`
literal XOR gadgets. -/
abbrev valiantDim (n m : Nat) : Nat := stageDim (valiantBaseDim n m) (3 * m)

/-- Un-spliced block-diagonal matrix stacking `n` variable gadgets, `m` clause gadgets, and `1`
identity padding block. -/
def valiantBaseMatrix {n : Nat} (Φ : ThreeCNF n) :
    Fin (valiantBaseDim n Φ.length) → Fin (valiantBaseDim n Φ.length) → ℤ :=
  stackBlocks fun blk =>
    if blk.val < n then varRawMatrix Φ.length
    else if blk.val < n + Φ.length then clauseBlockMatrix Φ.length
    else fun i j => if i = j then 1 else 0

/-- Variable-side endpoint `uFn Φ k` for literal `k < 3 * Φ.length`. -/
def valiantUFn {n : Nat} (Φ : ThreeCNF n) (k : Nat) :
    Fin (valiantBaseDim n Φ.length) :=
  if hk : k < 3 * Φ.length then
    blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨(litAt Φ ⟨k, hk⟩).1.val, by have := (litAt Φ ⟨k, hk⟩).1.isLt; omega⟩
      ⟨if (litAt Φ ⟨k, hk⟩).2 then trackLen Φ.length + 1 + k else 1 + k,
        by split_ifs <;> dsimp [blockDim, trackLen] <;> omega⟩
  else
    blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨0, by omega⟩ ⟨0, by dsimp [blockDim, trackLen]; omega⟩

/-- Clause-side endpoint `cFn Φ k` for literal `k < 3 * Φ.length`. -/
def valiantCFn {n : Nat} (Φ : ThreeCNF n) (k : Nat) :
    Fin (valiantBaseDim n Φ.length) :=
  if hk : k < 3 * Φ.length then
    blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨n + k / 3, by omega⟩
      ⟨k % 3, by dsimp [blockDim, trackLen]; omega⟩
  else
    blockFin (blockDim Φ.length) (n + Φ.length + 1)
      ⟨0, by omega⟩ ⟨0, by dsimp [blockDim, trackLen]; omega⟩

/-- Final Valiant `{−1, 0, 1, 2, 3}` matrix for `Φ : ThreeCNF n`. -/
def valiantMatrix {n : Nat} (Φ : ThreeCNF n) :
    Fin (valiantDim n Φ.length) → Fin (valiantDim n Φ.length) → ℤ :=
  splicePrefix (valiantBaseDim n Φ.length) (valiantBaseMatrix Φ)
    (valiantUFn Φ) (valiantCFn Φ) (3 * Φ.length)

/-- Pairwise disjointness of all `3 * Φ.length` gadget endpoints `(valiantUFn Φ, valiantCFn Φ)`. -/
private theorem valiant_endpoints_disjoint {n : Nat} (Φ : ThreeCNF n) :
    (∀ i j, i < j → j < 3 * Φ.length →
      valiantUFn Φ i ≠ valiantUFn Φ j ∧
      valiantUFn Φ i ≠ valiantCFn Φ j ∧
      valiantCFn Φ i ≠ valiantUFn Φ j ∧
      valiantCFn Φ i ≠ valiantCFn Φ j) ∧
    (∀ k < 3 * Φ.length, valiantUFn Φ k ≠ valiantCFn Φ k) := by
  have u_ne_c : ∀ a b, a < 3 * Φ.length → b < 3 * Φ.length →
      valiantUFn Φ a ≠ valiantCFn Φ b := fun a b ha hb h => by
    dsimp only [valiantUFn, valiantCFn] at h
    rw [dite_eq_left ha, dite_eq_left hb] at h
    have hblk := congrArg Fin.val (blockFin_eq_iff.mp h).1
    have := (litAt Φ ⟨a, ha⟩).1.isLt
    dsimp at hblk; omega
  have u_inj : ∀ i j, i < j → j < 3 * Φ.length → valiantUFn Φ i ≠ valiantUFn Φ j :=
    fun i j hij hj h => by
      have hi : i < 3 * Φ.length := Nat.lt_trans hij hj
      dsimp only [valiantUFn] at h
      rw [dite_eq_left hi, dite_eq_left hj] at h
      have hoff := congrArg Fin.val (blockFin_eq_iff.mp h).2
      dsimp only [trackLen] at hoff
      by_cases pi : (litAt Φ ⟨i, hi⟩).2 <;> by_cases pj : (litAt Φ ⟨j, hj⟩).2
      · simp [pi, pj] at hoff; omega
      · simp [pi, pj] at hoff; omega
      · simp [pi, pj] at hoff; omega
      · simp [pi, pj] at hoff; omega
  have c_inj : ∀ i j, i < j → j < 3 * Φ.length → valiantCFn Φ i ≠ valiantCFn Φ j :=
    fun i j hij hj h => by
      have hi : i < 3 * Φ.length := Nat.lt_trans hij hj
      dsimp only [valiantCFn] at h
      rw [dite_eq_left hi, dite_eq_left hj] at h
      have hpair := blockFin_eq_iff.mp h
      have hblk := congrArg Fin.val hpair.1
      have hoff := congrArg Fin.val hpair.2
      dsimp at hblk hoff
      omega
  refine ⟨fun i j hij hj => ⟨u_inj i j hij hj,
    u_ne_c i j (Nat.lt_trans hij hj) hj,
    (u_ne_c j i hj (Nat.lt_trans hij hj)).symm,
    c_inj i j hij hj⟩, fun k hk => u_ne_c k k hk hk⟩

/-- Every entry of `valiantBaseMatrix Φ` has `natAbs ≤ 1`. -/
private theorem valiantBaseMatrix_natAbs_le_one {n : Nat} (Φ : ThreeCNF n)
    (i j : Fin (valiantBaseDim n Φ.length)) :
    (valiantBaseMatrix Φ i j).natAbs ≤ 1 := by
  refine stackBlocks_natAbs_le (fun blk r c => ?_) i j
  split_ifs
  · exact varRawMatrix_natAbs_le_one _ _ _
  · exact clauseBlockMatrix_natAbs_le_one _ _ _
  · dsimp only; by_cases hr : r = c <;> simp [hr]

/-- **Entry Magnitude Bound (`valiantMatrix_natAbs_le_three`):**
Every entry of `valiantMatrix Φ` lies in `{-1, 0, 1, 2, 3}`. -/
theorem valiantMatrix_natAbs_le_three {n : Nat} (Φ : ThreeCNF n)
    (i j : Fin (valiantDim n Φ.length)) :
    (valiantMatrix Φ i j).natAbs ≤ 3 :=
  splicePrefix_natAbs_le_three
    (fun r c => le_trans (valiantBaseMatrix_natAbs_le_one Φ r c) (by decide))
    (valiantUFn Φ) (valiantCFn Φ) (3 * Φ.length) i j

/-- Consistency indicator for variable `v : Fin n` taking value `val : Bool` under branch assignment
`b : Assignment (3 * Φ.length)`. -/
private def varConsistent {n : Nat} (Φ : ThreeCNF n) (v : Fin n) (val : Bool)
    (b : Assignment (3 * Φ.length)) : ℤ :=
  if ∀ k : Fin (3 * Φ.length), (litAt Φ k).1 = v → b k = (val == (litAt Φ k).2)
  then 1 else 0

/-- Exact evaluation of one variable block `v < n` after `pinMany`. -/
private theorem valiant_varBlock_perm {n : Nat} (Φ : ThreeCNF n)
    (b : Assignment (3 * Φ.length)) (v : Fin n) :
    let m := Φ.length
    let S := blockDim m
    let blk : Fin (n + m + 1) := ⟨v.val, by omega⟩
    let pinGlob : Fin (valiantBaseDim n m) → Bool := fun idx =>
      (List.finRange (3 * m)).any fun k =>
        if b k then idx == valiantUFn Φ k.val else idx == valiantCFn Φ k.val
    let zeroGlob : Fin (valiantBaseDim n m) → Bool := fun idx =>
      (List.finRange (3 * m)).any fun k =>
        if b k then idx == valiantCFn Φ k.val else idx == valiantUFn Φ k.val
    permMat S (applyPinZero (varRawMatrix m)
      (fun o => pinGlob (blockFin S (n + m + 1) blk o))
      (fun o => zeroGlob (blockFin S (n + m + 1) blk o))) =
      varConsistent Φ v false b + varConsistent Φ v true b := by
  intro m S blk pinGlob zeroGlob
  have hdisj := valiant_endpoints_disjoint Φ
  let pinL : Fin S → Bool := fun o => pinGlob (blockFin S (n + m + 1) blk o)
  let zeroL : Fin S → Bool := fun o => zeroGlob (blockFin S (n + m + 1) blk o)
  have hpin0 : pinL ⟨0, by dsimp [S, blockDim, trackLen]; omega⟩ = false := by
    dsimp only [pinL, pinGlob]
    rw [List.any_eq_false]
    intro k _ hk
    cases hbk : b k
    · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
      dsimp only [valiantCFn] at hk
      rw [dite_eq_left k.isLt] at hk
      have hbl := congrArg Fin.val (blockFin_eq_iff.mp hk).1
      dsimp [blk] at hbl; omega
    · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
      dsimp only [valiantUFn] at hk
      rw [dite_eq_left k.isLt] at hk
      have hoff := congrArg Fin.val (blockFin_eq_iff.mp hk).2
      dsimp at hoff
      split_ifs at hoff <;> omega
  have hdisjL : ∀ o : Fin S, ¬(pinL o = true ∧ zeroL o = true) := by
    rintro o ⟨hp, hz⟩
    dsimp only [pinL, pinGlob, zeroL, zeroGlob] at hp hz
    rw [List.any_eq_true] at hp hz
    obtain ⟨k₁, _, hk₁⟩ := hp
    obtain ⟨k₂, _, hk₂⟩ := hz
    have heqk : k₁ = k₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · obtain ⟨h1, h2, h3, h4⟩ := hdisj.1 k₁.val k₂.val hlt k₂.isLt
        cases hbk1 : b k₁ <;> cases hbk2 : b k₂ <;>
          simp only [hbk1, hbk2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk₁ hk₂
        · exact h3 (hk₁.symm.trans hk₂)
        · exact h4 (hk₁.symm.trans hk₂)
        · exact h1 (hk₁.symm.trans hk₂)
        · exact h2 (hk₁.symm.trans hk₂)
      · obtain ⟨h1, h2, h3, h4⟩ := hdisj.1 k₂.val k₁.val hgt k₁.isLt
        cases hbk1 : b k₁ <;> cases hbk2 : b k₂ <;>
          simp only [hbk1, hbk2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk₁ hk₂
        · exact h2 (hk₂.symm.trans hk₁)
        · exact h4 (hk₂.symm.trans hk₁)
        · exact h1 (hk₂.symm.trans hk₁)
        · exact h3 (hk₂.symm.trans hk₁)
    subst heqk
    cases hbk : b k₁ <;> simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk₁ hk₂
    · exact hdisj.2 k₁.val k₁.isLt (hk₁.symm.trans hk₂).symm
    · exact hdisj.2 k₁.val k₁.isLt (hk₁.symm.trans hk₂)
  rw [varPinnedMatrix_perm m pinL zeroL hpin0 hdisjL]
  have hufn_eq : ∀ (k : Fin (3 * m)) (o : Fin S),
      blockFin S (n + m + 1) blk o = valiantUFn Φ k.val ↔
        (litAt Φ k).1 = v ∧
        o.val = (if (litAt Φ k).2 then trackLen m + 1 + k.val else 1 + k.val) := by
    intro k o
    dsimp only [valiantUFn]
    rw [dite_eq_left k.isLt, blockFin_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.ext (congrArg Fin.val h1).symm, congrArg Fin.val h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.ext (congrArg Fin.val h1).symm, Fin.ext h2⟩
  have hcfn_ne : ∀ (k : Fin (3 * m)) (o : Fin S),
      blockFin S (n + m + 1) blk o ≠ valiantCFn Φ k.val := by
    intro k o h
    dsimp only [valiantCFn] at h
    rw [dite_eq_left k.isLt] at h
    have hbl := congrArg Fin.val (blockFin_eq_iff.mp h).1
    dsimp [blk] at hbl; omega
  have hpin_eq_false : ∀ o : Fin S,
      pinL o = true ↔ ∃ k : Fin (3 * m),
        b k = true ∧ (litAt Φ k).1 = v ∧
        o.val = (if (litAt Φ k).2 then trackLen m + 1 + k.val else 1 + k.val) := by
    intro o
    dsimp only [pinL, pinGlob]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      cases hbk : b k
      · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
        exact absurd hk (hcfn_ne k o)
      · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
        obtain ⟨hv, ho⟩ := (hufn_eq k o).mp hk
        exact ⟨k, hbk, hv, ho⟩
    · rintro ⟨k, hbk, hv, ho⟩
      refine ⟨k, List.mem_finRange k, ?_⟩
      simp only [hbk, ↓reduceIte, beq_iff_eq]
      exact (hufn_eq k o).mpr ⟨hv, ho⟩
  have hzero_eq_false : ∀ o : Fin S,
      zeroL o = true ↔ ∃ k : Fin (3 * m),
        b k = false ∧ (litAt Φ k).1 = v ∧
        o.val = (if (litAt Φ k).2 then trackLen m + 1 + k.val else 1 + k.val) := by
    intro o
    dsimp only [zeroL, zeroGlob]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      cases hbk : b k
      · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
        obtain ⟨hv, ho⟩ := (hufn_eq k o).mp hk
        exact ⟨k, hbk, hv, ho⟩
      · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
        exact absurd hk (hcfn_ne k o)
    · rintro ⟨k, hbk, hv, ho⟩
      refine ⟨k, List.mem_finRange k, ?_⟩
      simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact (hufn_eq k o).mpr ⟨hv, ho⟩
  have hc_false :
      (∀ o : Fin S,
        (trackLen m + 1 ≤ o.val → pinL o = false) ∧
        (1 ≤ o.val ∧ o.val ≤ trackLen m → zeroL o = false)) ↔
      (∀ k : Fin (3 * m), (litAt Φ k).1 = v → b k = (false == (litAt Φ k).2)) := by
    constructor
    · intro h k hkv
      let o : Fin S := ⟨if (litAt Φ k).2 then trackLen m + 1 + k.val else 1 + k.val,
        by split_ifs <;> dsimp [S, blockDim, trackLen] <;> have := k.isLt <;> omega⟩
      cases hpol : (litAt Φ k).2
      · by_contra hbf
        have hbf' : b k = false := Bool.eq_false_iff.mpr hbf
        have hz := (hzero_eq_false o).mpr ⟨k, hbf', hkv, rfl⟩
        have ho_range : 1 ≤ o.val ∧ o.val ≤ trackLen m := by
          dsimp [o]; rw [ite_eq_right (by simp [hpol])]
          dsimp [trackLen]; have := k.isLt; omega
        exact Bool.noConfusion (hz.symm.trans ((h o).2 ho_range))
      · by_contra hbt
        have hbt' : b k = true := Bool.eq_true_of_not_eq_false hbt
        have hp := (hpin_eq_false o).mpr ⟨k, hbt', hkv, rfl⟩
        have ho_range : trackLen m + 1 ≤ o.val := by
          dsimp [o]; rw [ite_eq_left hpol]; omega
        exact Bool.noConfusion (hp.symm.trans ((h o).1 ho_range))
    · intro h o
      constructor
      · intro ho
        rw [Bool.eq_false_iff]
        intro hpt
        obtain ⟨k, hbk, hkv, hok⟩ := (hpin_eq_false o).mp hpt
        have heq := h k hkv
        cases hpol : (litAt Φ k).2
        · rw [ite_eq_right (by simp [hpol])] at hok
          dsimp [m, trackLen] at ho; have hk := k.isLt; dsimp [m] at hk; omega
        · rw [hpol] at heq; simp at heq; rw [hbk] at heq; cases heq
      · intro ho
        rw [Bool.eq_false_iff]
        intro hzt
        obtain ⟨k, hbk, hkv, hok⟩ := (hzero_eq_false o).mp hzt
        have heq := h k hkv
        cases hpol : (litAt Φ k).2
        · rw [hpol] at heq; simp at heq; rw [hbk] at heq; cases heq
        · rw [ite_eq_left hpol] at hok
          dsimp [m, trackLen] at ho hok
          have hk := k.isLt; dsimp [m] at hk; omega
  have hc_true :
      (∀ o : Fin S,
        (1 ≤ o.val ∧ o.val ≤ trackLen m → pinL o = false) ∧
        (trackLen m + 1 ≤ o.val → zeroL o = false)) ↔
      (∀ k : Fin (3 * m), (litAt Φ k).1 = v → b k = (true == (litAt Φ k).2)) := by
    constructor
    · intro h k hkv
      let o : Fin S := ⟨if (litAt Φ k).2 then trackLen m + 1 + k.val else 1 + k.val,
        by split_ifs <;> dsimp [S, blockDim, trackLen] <;> have := k.isLt <;> omega⟩
      cases hpol : (litAt Φ k).2
      · by_contra hbt
        have hbt' : b k = true := Bool.eq_true_of_not_eq_false hbt
        have hp := (hpin_eq_false o).mpr ⟨k, hbt', hkv, rfl⟩
        have ho_range : 1 ≤ o.val ∧ o.val ≤ trackLen m := by
          dsimp [o]; rw [ite_eq_right (by simp [hpol])]
          dsimp [m, trackLen]; have hk := k.isLt; dsimp [m] at hk; omega
        exact Bool.noConfusion (hp.symm.trans ((h o).1 ho_range))
      · by_contra hbf
        have hbf' : b k = false := Bool.eq_false_iff.mpr hbf
        have hz := (hzero_eq_false o).mpr ⟨k, hbf', hkv, rfl⟩
        have ho_range : trackLen m + 1 ≤ o.val := by
          dsimp [o]; rw [ite_eq_left hpol]; omega
        exact Bool.noConfusion (hz.symm.trans ((h o).2 ho_range))
    · intro h o
      constructor
      · intro ho
        rw [Bool.eq_false_iff]
        intro hpt
        obtain ⟨k, hbk, hkv, hok⟩ := (hpin_eq_false o).mp hpt
        have heq := h k hkv
        cases hpol : (litAt Φ k).2
        · rw [hpol] at heq; simp at heq; rw [hbk] at heq; cases heq
        · rw [ite_eq_left hpol] at hok
          dsimp [m, trackLen] at ho hok
          have hk := k.isLt; dsimp [m] at hk; omega
      · intro ho
        rw [Bool.eq_false_iff]
        intro hzt
        obtain ⟨k, hbk, hkv, hok⟩ := (hzero_eq_false o).mp hzt
        have heq := h k hkv
        cases hpol : (litAt Φ k).2
        · rw [ite_eq_right (by simp [hpol])] at hok
          dsimp [m, trackLen] at ho hok
          have hk := k.isLt; dsimp [m] at hk; omega
        · rw [hpol] at heq; simp at heq; rw [hbk] at heq; cases heq
  dsimp only [varConsistent]
  have hc_f :
      (∀ r : Fin (blockDim m),
        (trackLen m + 1 ≤ r.val → pinL r = false) ∧
        (1 ≤ r.val ∧ r.val ≤ trackLen m → zeroL r = false)) ↔
      (∀ k : Fin (3 * Φ.length), (litAt Φ k).1 = v → b k = (false == (litAt Φ k).2)) :=
    hc_false
  have hc_t :
      (∀ r : Fin (blockDim m),
        (1 ≤ r.val ∧ r.val ≤ trackLen m → pinL r = false) ∧
        (trackLen m + 1 ≤ r.val → zeroL r = false)) ↔
      (∀ k : Fin (3 * Φ.length), (litAt Φ k).1 = v → b k = (true == (litAt Φ k).2)) :=
    hc_true
  congr 1
  · exact if_congr hc_f rfl rfl
  · exact if_congr hc_t rfl rfl

/-- Exact evaluation of one clause block `n + j` after `pinMany`. -/
private theorem valiant_clauseBlock_perm {n : Nat} (Φ : ThreeCNF n)
    (b : Assignment (3 * Φ.length)) (j : Fin Φ.length) :
    let m := Φ.length
    let S := blockDim m
    let blk : Fin (n + m + 1) := ⟨n + j.val, by omega⟩
    let pinGlob : Fin (valiantBaseDim n m) → Bool := fun idx =>
      (List.finRange (3 * m)).any fun k =>
        if b k then idx == valiantUFn Φ k.val else idx == valiantCFn Φ k.val
    let zeroGlob : Fin (valiantBaseDim n m) → Bool := fun idx =>
      (List.finRange (3 * m)).any fun k =>
        if b k then idx == valiantCFn Φ k.val else idx == valiantUFn Φ k.val
    permMat S (applyPinZero (clauseBlockMatrix m)
      (fun o => pinGlob (blockFin S (n + m + 1) blk o))
      (fun o => zeroGlob (blockFin S (n + m + 1) blk o))) =
      if (b ⟨3 * j.val, by have := j.isLt; omega⟩ ||
          b ⟨3 * j.val + 1, by have := j.isLt; omega⟩ ||
          b ⟨3 * j.val + 2, by have := j.isLt; omega⟩)
      then 1 else 0 := by
  intro m S blk pinGlob zeroGlob
  let pinL : Fin S → Bool := fun o => pinGlob (blockFin S (n + m + 1) blk o)
  let zeroL : Fin S → Bool := fun o => zeroGlob (blockFin S (n + m + 1) blk o)
  have hufn_ne : ∀ (k : Fin (3 * m)) (o : Fin S),
      blockFin S (n + m + 1) blk o ≠ valiantUFn Φ k.val := by
    intro k o h
    dsimp only [valiantUFn] at h
    rw [dite_eq_left k.isLt] at h
    have hbl := congrArg Fin.val (blockFin_eq_iff.mp h).1
    have := (litAt Φ k).1.isLt
    dsimp [blk] at hbl; omega
  have hcfn_eq : ∀ (k : Fin (3 * m)) (o : Fin S),
      blockFin S (n + m + 1) blk o = valiantCFn Φ k.val ↔
        k.val / 3 = j.val ∧ o.val = k.val % 3 := by
    intro k o
    dsimp only [valiantCFn]
    rw [dite_eq_left k.isLt, blockFin_eq_iff, Fin.ext_iff, Fin.ext_iff]
    dsimp [blk]; omega
  have hpin3 : ∀ o : Fin S, 3 ≤ o.val → pinL o = false := by
    intro o ho
    dsimp only [pinL, pinGlob]
    rw [List.any_eq_false]
    intro k _ hk
    cases hbk : b k
    · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
      have ⟨_, hmod⟩ := (hcfn_eq k o).mp hk
      omega
    · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
      exact hufn_ne k o hk
  have hzero3 : ∀ o : Fin S, 4 ≤ o.val → zeroL o = false := by
    intro o ho
    dsimp only [zeroL, zeroGlob]
    rw [List.any_eq_false]
    intro k _ hk
    cases hbk : b k
    · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
      exact hufn_ne k o hk
    · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
      have ⟨_, hmod⟩ := (hcfn_eq k o).mp hk
      omega
  rw [clauseBlockPinned_perm m pinL zeroL hpin3 hzero3]
  have hslot : ∀ (t : Nat) (ht : t < 3),
      (!(pinL ⟨t, by dsimp [S, blockDim, trackLen]; omega⟩)) =
        b ⟨3 * j.val + t, by have := j.isLt; omega⟩ := by
    intro t ht
    let k₀ : Fin (3 * m) := ⟨3 * j.val + t, by have := j.isLt; omega⟩
    let o₀ : Fin S := ⟨t, by dsimp [S, blockDim, trackLen]; omega⟩
    have hpin_iff : pinL o₀ = true ↔ b k₀ = false := by
      dsimp only [pinL, pinGlob]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨k, _, hk⟩
        cases hbk : b k
        · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
          have ⟨hd, hm⟩ := (hcfn_eq k o₀).mp hk
          have hkeq : k = k₀ := Fin.ext (by dsimp [k₀, o₀] at hd hm ⊢; omega)
          rw [← hkeq]; exact hbk
        · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
          exact absurd hk (hufn_ne k o₀)
      · intro hbk
        refine ⟨k₀, List.mem_finRange k₀, ?_⟩
        simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
        exact (hcfn_eq k₀ o₀).mpr ⟨by dsimp [k₀]; omega, by dsimp [k₀, o₀]; omega⟩
    cases hbk : b k₀
    · rw [hpin_iff.mpr hbk]; rfl
    · have hf : pinL o₀ = false := Bool.eq_false_iff.mpr fun hpt => by
        have := hpin_iff.mp hpt; rw [hbk] at this; cases this
      rw [hf]; rfl
  rw [hslot 0 (by decide), hslot 1 (by decide), hslot 2 (by decide)]
  rfl

/-- Map an assignment `a : Assignment n` to the branch vector `b k = evalLit3 (litAt Φ k) a`. -/
private def branchOfAssign {n : Nat} (Φ : ThreeCNF n) (a : Assignment n) :
    Assignment (3 * Φ.length) :=
  fun k => evalLit3 (litAt Φ k) a

/-- Local `list_mul_sum_distrib` helper over `ℤ`. -/
private theorem list_mul_sum_distrib_int {α : Type} (c : ℤ) (xs : List α) (f : α → ℤ) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Total `permMat (valiantBaseDim n m) (pinMany ... b)` for a fixed branch assignment `b`. -/
private theorem valiant_pinMany_perm {n : Nat} (Φ : ThreeCNF n)
    (b : Assignment (3 * Φ.length)) :
    permMat (valiantBaseDim n Φ.length)
      (pinMany (valiantBaseDim n Φ.length) (valiantBaseMatrix Φ)
        (valiantUFn Φ) (valiantCFn Φ) (3 * Φ.length) b) =
      ((allAssignments n).map fun a =>
        if b = branchOfAssign Φ a then
          if evalThreeCNF Φ a then (1 : ℤ) else 0
        else 0).sum := by
  let m := Φ.length
  let S := blockDim m
  have hS : 0 < S := by simp [S, blockDim, trackLen]
  have hdisj := valiant_endpoints_disjoint Φ
  rw [pinMany_eq_applyPinZero (valiantBaseMatrix Φ) (valiantUFn Φ) (valiantCFn Φ) (3 * m) b
    hdisj.1 hdisj.2]
  dsimp only [valiantBaseDim, valiantBaseMatrix]
  rw [applyPinZero_stackBlocks hS, permMat_stackBlocks hS (n + m + 1)]
  have hpad_zero : ∀ o : Fin S,
      ((List.finRange (3 * m)).any fun k =>
        if b k then blockFin S (n + m + 1) (Fin.last (n + m)) o == valiantCFn Φ k.val
        else blockFin S (n + m + 1) (Fin.last (n + m)) o == valiantUFn Φ k.val) = false := by
    intro o
    rw [List.any_eq_false]
    intro k _ hk
    cases hbk : b k
    · simp only [hbk, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hk
      dsimp only [valiantUFn] at hk
      rw [dite_eq_left k.isLt] at hk
      have hbl := congrArg Fin.val (blockFin_eq_iff.mp hk).1
      have := (litAt Φ k).1.isLt
      dsimp at hbl; omega
    · simp only [hbk, ↓reduceIte, beq_iff_eq] at hk
      dsimp only [valiantCFn] at hk
      rw [dite_eq_left k.isLt] at hk
      have hbl := congrArg Fin.val (blockFin_eq_iff.mp hk).1
      dsimp at hbl; omega
  have hsplit_finRange :
      ((List.finRange (n + m + 1)).map fun blk : Fin (n + m + 1) =>
        permMat S (applyPinZero
          (if blk.val < n then varRawMatrix m
           else if blk.val < n + m then clauseBlockMatrix m
           else fun i j => if i = j then 1 else 0)
          (fun o => (List.finRange (3 * m)).any fun k =>
            if b k then blockFin S (n + m + 1) blk o == valiantUFn Φ k.val
            else blockFin S (n + m + 1) blk o == valiantCFn Φ k.val)
          (fun o => (List.finRange (3 * m)).any fun k =>
            if b k then blockFin S (n + m + 1) blk o == valiantCFn Φ k.val
            else blockFin S (n + m + 1) blk o == valiantUFn Φ k.val))).prod =
      ((List.finRange n).map fun v : Fin n => varConsistent Φ v false b + varConsistent Φ v true b).prod *
      ((List.finRange m).map fun j : Fin m =>
        if (b ⟨3 * j.val, by have := j.isLt; omega⟩ ||
            b ⟨3 * j.val + 1, by have := j.isLt; omega⟩ ||
            b ⟨3 * j.val + 2, by have := j.isLt; omega⟩)
        then (1 : ℤ) else 0).prod := by
    let F : Fin (n + m + 1) → ℤ := fun blk =>
      permMat S (applyPinZero
        (if blk.val < n then varRawMatrix m
         else if blk.val < n + m then clauseBlockMatrix m
         else fun i j => if i = j then 1 else 0)
        (fun o => (List.finRange (3 * m)).any fun k =>
          if b k then blockFin S (n + m + 1) blk o == valiantUFn Φ k.val
          else blockFin S (n + m + 1) blk o == valiantCFn Φ k.val)
        (fun o => (List.finRange (3 * m)).any fun k =>
          if b k then blockFin S (n + m + 1) blk o == valiantCFn Φ k.val
          else blockFin S (n + m + 1) blk o == valiantUFn Φ k.val))
    change ((List.finRange (n + m + 1)).map F).prod = _
    have hlast_one : F (Fin.last (n + m)) = 1 := by
      dsimp only [F]
      simp only [Fin.val_last]
      rw [ite_eq_right (by simp : ¬ (n + m < n)),
        ite_eq_right (by simp : ¬ (n + m < n + m))]
      have hz : (fun o : Fin S => (List.finRange (3 * m)).any fun k =>
          if b k then blockFin S (n + m + 1) (Fin.last (n + m)) o == valiantCFn Φ k.val
          else blockFin S (n + m + 1) (Fin.last (n + m)) o == valiantUFn Φ k.val) =
          (fun _ => false) := funext hpad_zero
      rw [hz, applyPinZero_identity_of_zero_false, permMat_identity]
    have hsplit : (List.finRange (n + m + 1)).map F =
        ((List.finRange n).map fun v : Fin n => F ⟨v.val, by omega⟩) ++
        ((List.finRange m).map fun j : Fin m => F ⟨n + j.val, by omega⟩) ++
        [F (Fin.last (n + m))] := by
      refine List.ext_get (by simp; omega) fun i hi1 hi2 => ?_
      simp only [List.get_eq_getElem, List.getElem_append, List.getElem_map,
        List.getElem_finRange, List.getElem_singleton, List.length_append, List.length_map,
        List.length_finRange, List.length_singleton] at hi1 hi2 ⊢
      split_ifs with h1 h2
      · simp
      · simp [Nat.add_sub_cancel' (Nat.le_of_not_lt h2)]
      · have hieq : i = n + m := by omega
        subst hieq; rfl
    rw [hsplit, List.prod_append, List.prod_append, List.prod_singleton, hlast_one, mul_one]
    congr 1
    · congr 1
      refine List.map_congr_left fun v _ => ?_
      dsimp only [F]
      rw [ite_eq_left v.isLt]
      exact valiant_varBlock_perm Φ b v
    · congr 1
      refine List.map_congr_left fun j _ => ?_
      dsimp only [F]
      rw [ite_eq_right (by omega : ¬ (n + j.val < n)),
        ite_eq_left (by have := j.isLt; omega : n + j.val < n + m)]
      exact valiant_clauseBlock_perm Φ b j
  rw [hsplit_finRange, ← sum_allAssignments_prod n (fun v val => varConsistent Φ v val b)]
  let Cprod : ℤ := ((List.finRange m).map fun j : Fin m =>
    if (b ⟨3 * j.val, by have := j.isLt; omega⟩ ||
        b ⟨3 * j.val + 1, by have := j.isLt; omega⟩ ||
        b ⟨3 * j.val + 2, by have := j.isLt; omega⟩)
    then (1 : ℤ) else 0).prod
  rw [show ((allAssignments n).map fun a =>
        ((List.finRange n).map fun v => varConsistent Φ v (a v) b).prod).sum * Cprod =
      ((allAssignments n).map fun a =>
        ((List.finRange n).map fun v => varConsistent Φ v (a v) b).prod * Cprod).sum by
    rw [mul_comm, list_mul_sum_distrib_int]
    congr 1; exact List.map_congr_left fun a _ => mul_comm _ _]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have hprod_var : ((List.finRange n).map fun v => varConsistent Φ v (a v) b).prod =
      if b = branchOfAssign Φ a then (1 : ℤ) else 0 := by
    have hiff : (∀ v : Fin n, ∀ k : Fin (3 * m), (litAt Φ k).1 = v → b k = (a v == (litAt Φ k).2)) ↔
        b = branchOfAssign Φ a := by
      constructor
      · intro h; funext k; exact h (litAt Φ k).1 k rfl
      · intro h v k hkv; subst h; rw [← hkv]; rfl
    by_cases heq : b = branchOfAssign Φ a
    · rw [ite_eq_left heq]
      refine List.prod_eq_one fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      dsimp only [varConsistent]
      rw [ite_eq_left (hiff.mpr heq v)]
    · rw [ite_eq_right heq]
      have hex : ∃ v : Fin n, ¬(∀ k : Fin (3 * m),
          (litAt Φ k).1 = v → b k = (a v == (litAt Φ k).2)) := by
        by_contra hall
        push Not at hall
        exact heq (hiff.mp hall)
      obtain ⟨v, hv⟩ := hex
      refine List.prod_eq_zero (List.mem_map.mpr ⟨v, List.mem_finRange v, ?_⟩)
      dsimp only [varConsistent]
      rw [ite_eq_right hv]
  rw [hprod_var]
  by_cases heq : b = branchOfAssign Φ a
  · rw [ite_eq_left heq, ite_eq_left heq, one_mul]
    subst heq
    dsimp only [Cprod]
    by_cases hsat : evalThreeCNF Φ a = true
    · rw [ite_eq_left hsat]
      refine List.prod_eq_one fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
      have hj := (evalThreeCNF_iff_forall_litAt Φ a).mp hsat j
      change (if (evalLit3 (litAt Φ ⟨3 * j.val, _⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 1, _⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 2, _⟩) a) then (1 : ℤ) else 0) = 1
      rw [hj]; rfl
    · have hfalse : evalThreeCNF Φ a = false := Bool.eq_false_iff.mpr hsat
      rw [ite_eq_right hsat]
      have hex : ∃ j : Fin m, (evalLit3 (litAt Φ ⟨3 * j.val, by have := j.isLt; omega⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 1, by have := j.isLt; omega⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 2, by have := j.isLt; omega⟩) a) = false := by
        by_contra hall
        apply hsat
        rw [evalThreeCNF_iff_forall_litAt]
        intro j
        exact Bool.eq_true_of_not_eq_false fun hf => hall ⟨j, hf⟩
      obtain ⟨j, hj⟩ := hex
      refine List.prod_eq_zero (List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩)
      change (if (evalLit3 (litAt Φ ⟨3 * j.val, _⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 1, _⟩) a ||
          evalLit3 (litAt Φ ⟨3 * j.val + 2, _⟩) a) then (1 : ℤ) else 0) = 0
      rw [hj]; rfl
  · rw [ite_eq_right heq, ite_eq_right heq, zero_mul]

/-- Swap summation order over finite lists. -/
private theorem list_sum_map_swap {α β : Type} (xs : List α) (ys : List β) (F : α → β → ℤ) :
    (xs.map fun x => (ys.map fun y => F x y).sum).sum =
      (ys.map fun y => (xs.map fun x => F x y).sum).sum := by
  have hadd : ∀ (L : List β) (f g : β → ℤ),
      (L.map f).sum + (L.map g).sum = (L.map fun y => f y + g y).sum := by
    intro L f g
    induction L with
    | nil => simp
    | cons z zs ihz => simp only [List.map_cons, List.sum_cons, ← ihz]; ring
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      exact List.sum_eq_zero fun z hz => by
        rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, hadd]

/-- **Valiant's `#3SAT → Permanent` Reduction (`valiant_threeCNF_perm_eq`):**
For every `Φ : ThreeCNF n`, `permMat (valiantDim n Φ.length) (valiantMatrix Φ)` equals
`4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)`. -/
theorem valiant_threeCNF_perm_eq {n : Nat} (Φ : ThreeCNF n) :
    permMat (valiantDim n Φ.length) (valiantMatrix Φ) =
      4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ) := by
  have hdisj := valiant_endpoints_disjoint Φ
  dsimp only [valiantDim, valiantMatrix]
  rw [permMat_splicePrefix (valiantBaseMatrix Φ) (valiantUFn Φ) (valiantCFn Φ) (3 * Φ.length)
    hdisj.1 hdisj.2]
  congr 1
  simp_rw [valiant_pinMany_perm Φ]
  rw [list_sum_map_swap (allAssignments (3 * Φ.length)) (allAssignments n)]
  have hsum_a : ∀ a : Assignment n,
      ((allAssignments (3 * Φ.length)).map fun b =>
        if b = branchOfAssign Φ a then if evalThreeCNF Φ a then (1 : ℤ) else 0 else 0).sum =
      if evalThreeCNF Φ a then 1 else 0 := by
    intro a
    obtain ⟨hmem_b, hnd_b⟩ := mem_and_nodup_allAssignments (3 * Φ.length)
    suffices h : ∀ (L : List (Assignment (3 * Φ.length))),
        branchOfAssign Φ a ∈ L → L.Nodup →
        (L.map fun b =>
          if b = branchOfAssign Φ a then
            if evalThreeCNF Φ a then (1 : ℤ) else 0
          else 0).sum =
          if evalThreeCNF Φ a then 1 else 0 from
      h (allAssignments (3 * Φ.length)) (hmem_b _) hnd_b
    intro L hb0 hnd_b
    induction L with
    | nil => cases hb0
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd_b
        simp only [List.mem_cons] at hb0
        rcases hb0 with rfl | hxs
        · rw [List.map_cons, List.sum_cons, ite_eq_left rfl]
          have h0 : (xs.map fun b =>
              if b = branchOfAssign Φ a then
                if evalThreeCNF Φ a then (1 : ℤ) else 0
              else 0).sum = 0 := by
            refine List.sum_eq_zero fun z hz => ?_
            rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
            rw [ite_eq_right (fun h => hnd_b.1 (by rw [← h]; exact hb))]
          rw [h0, add_zero]
        · rw [List.map_cons, List.sum_cons,
            ite_eq_right (fun h => hnd_b.1 (by rw [h]; exact hxs)), zero_add]
          exact ih hxs hnd_b.2
  have hfilter : ((allAssignments n).map fun a =>
        ((allAssignments (3 * Φ.length)).map fun b =>
          if b = branchOfAssign Φ a then
            if evalThreeCNF Φ a then (1 : ℤ) else 0
          else 0).sum).sum =
      ((allAssignments n).map fun a => if evalThreeCNF Φ a then (1 : ℤ) else 0).sum := by
    congr 1; exact List.map_congr_left fun a _ => hsum_a a
  rw [hfilter]
  clear * -
  dsimp only [satCount3]
  induction allAssignments n with
  | nil => simp
  | cons a as ih =>
      cases h : evalThreeCNF Φ a
      · simp [h, ih]
      · simp [h, ih]; ring

/-- Algebraic `permanentFamily ℤ` formulation of `valiant_threeCNF_perm_eq`. -/
theorem valiant_threeCNF_permanentFamily_eq {n : Nat} (Φ : ThreeCNF n) :
    (permanentFamily ℤ).evalHom (RingHom.id ℤ) (valiantDim n Φ.length)
      (flatMat (valiantMatrix Φ)) =
      4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ) := by
  change permEval (valiantDim n Φ.length) (flatMat (valiantMatrix Φ)) = _
  change permMat (valiantDim n Φ.length) (valiantMatrix Φ) = _
  exact valiant_threeCNF_perm_eq Φ

/-- **Valiant Formula `#SAT → Permanent` Specialization (`valiant_formula_perm_eq`):**
Given `f : Formula n`, `valiantMatrix (formulaTo3CNF f)` has permanent
`4 ^ (3 * (formulaTo3CNF f).length) * (#SAT(f) : ℤ)`. -/
theorem valiant_formula_perm_eq {n : Nat} (f : Formula n) :
    permMat (valiantDim (formula3CNFVars f) (formulaTo3CNF f).length)
        (valiantMatrix (formulaTo3CNF f)) =
      4 ^ (3 * (formulaTo3CNF f).length) *
        (((allAssignments n).filter fun a => f.eval a).length : ℤ) := by
  rw [valiant_threeCNF_perm_eq, formulaTo3CNF_satCount]

/-- **Valiant Formula Unsatisfiability ↔ Zero Permanent (`valiant_formula_unsat_iff`):**
A Boolean formula `f` is unsatisfiable if and only if the Valiant permanent is zero. -/
theorem valiant_formula_unsat_iff {n : Nat} (f : Formula n) :
    ¬FiniteSearch.Satisfiable f ↔
      permMat (valiantDim (formula3CNFVars f) (formulaTo3CNF f).length)
        (valiantMatrix (formulaTo3CNF f)) = 0 := by
  rw [valiant_threeCNF_perm_eq, mul_eq_zero]
  have h4 : (4 : ℤ) ^ (3 * (formulaTo3CNF f).length) ≠ 0 :=
    pow_ne_zero _ (by decide)
  simp only [h4, false_or, Int.natCast_eq_zero]
  exact (formulaTo3CNF_unsat_iff f).symm

/-- **Cook–Levin Tableau Acceptance Counting via Valiant Permanent (`valiant_tableauDAG_perm_eq`):**
For any `p : BinaryMachine.Program`, input `x`, witness length `m`, and clock `T`, the Valiant
matrix permanent of `tableau3CNF p x m T` equals `4 ^ (3 * Φ.length) * #acc_witnesses(p, x, m, T)`. -/
theorem valiant_tableauDAG_perm_eq (p : BinaryMachine.Program) (x : SATCertificate.Word)
    (m T : Nat) :
    let dag := tableauDAG p x m T
    let Φ := dagTo3CNF m dag.1 dag.2
    permMat (valiantDim _ Φ.length) (valiantMatrix Φ) =
      4 ^ (3 * Φ.length) *
        (((allAssignments m).filter fun a =>
          decide (BinaryMachine.evaluate p (x ++ assignToWord a) T = some true)).length : ℤ) := by
  intro dag Φ
  rw [valiant_threeCNF_perm_eq, tableauDAG_to3CNF_satCount]

/-- `valiantDim n m ≥ 5` unconditionally for every `n, m`. -/
theorem one_le_valiantDim (n m : Nat) : 1 ≤ valiantDim n m := by
  have hb : 1 ≤ valiantBaseDim n m := by
    have h1 : 1 ≤ blockDim m := by dsimp [blockDim, trackLen]; omega
    have h2 : 1 ≤ n + m + 1 := by omega
    exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h1 h2)
  have hs : ∀ r, valiantBaseDim n m ≤ stageDim (valiantBaseDim n m) r := by
    intro r; induction r with
    | zero => exact le_refl _
    | succ r ih => dsimp [stageDim]; omega
  exact le_trans hb (hs _)

/-- **Exact Mod-`2^B` Extraction of `4^(3m) * #SAT(Φ)` from Any Verified Permanent Circuit
(`valiant_circuit_mod2Pow_exact`):**
Combining `pit_verifies_permanent_circuit`, `permanent_int_natAbs_lt_two_pow`, and
`evalCircuitModNat_exact_of_nonneg_lt`, any sequence of unit-constant algebraic circuits `(C₁,…,C_K)`
accepted by `WhiteBoxPIT` for the permanent identity checks recovers `4^(3 * Φ.length) * #SAT(Φ)`
exactly via unsigned arithmetic modulo `2 ^ (N^2 + 2*N + 1)` (`N = valiantDim n Φ.length`). -/
theorem valiant_circuit_mod2Pow_exact (pit : WhiteBoxPIT ℤ)
    {n : Nat} (Φ : ThreeCNF n)
    (C : (k : Nat) → AlgCircuit ℤ (k * k))
    (hpit : pit.decideZero (permBaseDiff (C 1)) = true ∧
      ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
        pit.decideZero (permStepDiff k (C k) (C (k + 1))) = true) :
    let N := valiantDim n Φ.length
    let M : Nat := 2 ^ (N * N + 2 * N + 1)
    let varMod : Fin (N * N) → Nat := fun idx =>
      ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
    evalCircuitModNat M (C N) varMod = 4 ^ (3 * Φ.length) * satCount3 Φ := by
  intro N M varMod
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hN1 : 1 ≤ N := one_le_valiantDim n Φ.length
  have hzero : (permBaseDiff (C 1)).IsZeroPoly ∧
      ∀ k : Nat, 1 ≤ k → k < N → (permStepDiff k (C k) (C (k + 1))).IsZeroPoly :=
    ⟨(pit.sound_complete _).mp hpit.1,
      fun k hk1 hkn => (pit.sound_complete _).mp (hpit.2 k hk1 hkn)⟩
  have hpit_n : (C N).eval (flatMat (valiantMatrix Φ)) = permMat N (valiantMatrix Φ) :=
    ((pit_verifies_permanent_circuit (R := ℤ) C hN1).mp hzero)
      N hN1 (le_refl N) (RingHom.id ℤ) (flatMat (valiantMatrix Φ))
  have hev_perm : (C N).eval (flatMat (valiantMatrix Φ)) =
      4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ) := by
    rw [hpit_n]
    exact valiant_threeCNF_perm_eq Φ
  have hvar : ∀ idx : Fin (N * N),
      (varMod idx : ℤ) % (M : ℤ) = flatMat (valiantMatrix Φ) idx % (M : ℤ) := by
    intro idx
    dsimp only [varMod]
    have hnonneg : 0 ≤ (flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hM))
    rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hnonneg_eval : 0 ≤ (C N).eval (flatMat (valiantMatrix Φ)) := by
    rw [hev_perm]; positivity
  have hlt_eval : (C N).eval (flatMat (valiantMatrix Φ)) < (M : ℤ) := by
    have hbd := permanent_int_natAbs_lt_two_pow N (flatMat (valiantMatrix Φ)) fun idx => by
      dsimp only [flatMat]
      exact valiantMatrix_natAbs_le_three Φ _ _
    change (permMat N (valiantMatrix Φ)).natAbs < (M : Nat) at hbd
    rw [← hpit_n] at hbd
    exact lt_of_le_of_lt Int.le_natAbs (by exact_mod_cast hbd)
  have hnat := evalCircuitModNat_exact_of_nonneg_lt hM (C N) varMod
    (flatMat (valiantMatrix Φ)) hvar hnonneg_eval hlt_eval
  rw [hev_perm] at hnat
  exact Int.ofNat.inj (by simpa using hnat)

end PNP.ValiantPermanentAssembly
