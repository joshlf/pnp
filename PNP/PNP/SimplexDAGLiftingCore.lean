import PNP.CuttingPlanesVerifierCore
import PNP.TreeCPDensityCore

/-!
# Multi-Party Simplex DAG Extraction and Query-Aligned Rectangle Scheme

This module formalizes the multi-party (`1 + N * ℓ` players) Cutting Planes extraction,
multi-Bob cube cleanup, and query-aligned rectangle scheme (GKMP STOC 2020, Lemma 10) for
block-composed CNFs `C ∘ IND^N_{ℓ × 2^k}`:

1. **Section 1 (Block Indexing, `blockLiftCNF`, and `MultiSimplexDAG` Extraction):**
   Partitions `N * ℓ` outer variables into `N` blocks of `ℓ` bits, defines the pointer-and-matrix
   composition `blockLiftCNF hℓ C k` over `N * k + N * ℓ * 2 ^ k` Boolean variables, proves exact
   satisfiability and size bounds (`blockLiftCNF_length_le`), and extracts any `CPProof` into a
   degree-`1` `(1 + N * ℓ)`-party `MultiSimplexDAG` (`cp_extracts_multiSimplexDAG`).
2. **Section 2 (Multi-Bob Cube Extraction and `BobCleanup`):**
   Formalizes the multi-party threshold cube-or-error dichotomy (`multiConstraint_cube_or_err`)
   and iterative `bobCleanup` procedure over all `(I, α, γ, x)` tuples with explicit density bound.
3. **Section 3 (Structured-Box Projection and `simplex_lemma`):**
   Proves that every `ρ`-structured multi-party box contains an Alice input witnessing all
   consistent outer assignments (`rhoStructured_exists_good_x`) and constructs the query-aligned
   disjoint box covering (`simplex_lemma`) via potential-bounded halving and `MDense` carving.
-/

namespace PNP.SimplexDAGLiftingCore

open PNP
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation
open PNP.CuttingPlanesVerifierCore
open PNP.TreeCPDensityCore
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)

/-! ## Section 1: Block Indexing, Gadget Composition `blockLiftCNF`, and `MultiSimplexDAG` -/

section BlockIndexing

private theorem blockVar_lt {N ℓ : Nat} (i : Fin N) (j : Fin ℓ) : i.val * ℓ + j.val < N * ℓ := by
  have hi : i.val + 1 ≤ N := i.isLt
  have hj : j.val < ℓ := j.isLt
  calc i.val * ℓ + j.val < i.val * ℓ + ℓ := Nat.add_lt_add_left hj _
    _ = (i.val + 1) * ℓ := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N * ℓ := Nat.mul_le_mul_right ℓ hi

/-- Map block coordinate `(i, j) : Fin N × Fin ℓ` to a flat outer variable `Fin (N * ℓ)`. -/
def blockVar {N ℓ : Nat} (i : Fin N) (j : Fin ℓ) : Fin (N * ℓ) :=
  ⟨i.val * ℓ + j.val, blockVar_lt i j⟩

/-- Recover the block index `i : Fin N` from an outer variable `v : Fin (N * ℓ)`. -/
def blockOf {N ℓ : Nat} (_hℓ : 0 < ℓ) (v : Fin (N * ℓ)) : Fin N :=
  ⟨v.val / ℓ, Nat.div_lt_of_lt_mul (calc v.val < N * ℓ := v.isLt
    _ = ℓ * N := Nat.mul_comm N ℓ)⟩

/-- Recover the within-block offset `j : Fin ℓ` from an outer variable `v : Fin (N * ℓ)`. -/
def offsetOf {N ℓ : Nat} (hℓ : 0 < ℓ) (v : Fin (N * ℓ)) : Fin ℓ :=
  ⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩

/-- `blockOf hℓ (blockVar i j) = i`. -/
theorem blockOf_blockVar {N ℓ : Nat} (hℓ : 0 < ℓ) (i : Fin N) (j : Fin ℓ) :
    blockOf hℓ (blockVar i j) = i := by
  apply Fin.ext
  dsimp only [blockOf, blockVar]
  rw [Nat.mul_comm i.val ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `offsetOf hℓ (blockVar i j) = j`. -/
theorem offsetOf_blockVar {N ℓ : Nat} (hℓ : 0 < ℓ) (i : Fin N) (j : Fin ℓ) :
    offsetOf hℓ (blockVar i j) = j := by
  apply Fin.ext
  dsimp only [offsetOf, blockVar]
  rw [Nat.mul_comm i.val ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- `blockVar (blockOf hℓ v) (offsetOf hℓ v) = v`. -/
theorem blockVar_blockOf_offsetOf {N ℓ : Nat} (hℓ : 0 < ℓ) (v : Fin (N * ℓ)) :
    blockVar (blockOf hℓ v) (offsetOf hℓ v) = v := by
  apply Fin.ext
  dsimp only [blockVar, blockOf, offsetOf]
  rw [Nat.mul_comm (v.val / ℓ) ℓ, Nat.div_add_mod]

/-- Injectivity of `blockVar`. -/
theorem blockVar_inj {N ℓ : Nat} (hℓ : 0 < ℓ) {i₁ i₂ : Fin N} {j₁ j₂ : Fin ℓ}
    (h : blockVar i₁ j₁ = blockVar i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (blockOf hℓ) h
    rwa [blockOf_blockVar, blockOf_blockVar] at h1
  · have h2 := congrArg (offsetOf hℓ) h
    rwa [offsetOf_blockVar, offsetOf_blockVar] at h2

/-- Distinct blocks `i : Fin N` mentioned by literals of an outer clause `c : Clause (N * ℓ)`. -/
def clauseBlocks {N ℓ : Nat} (hℓ : 0 < ℓ) (c : Clause (N * ℓ)) : List (Fin N) :=
  (c.map fun lt => blockOf hℓ lt.var).dedup

/-- Block-width of a clause `c : Clause (N * ℓ)`: number of distinct blocks it touches. -/
def clauseBlockWidth {N ℓ : Nat} (hℓ : 0 < ℓ) (c : Clause (N * ℓ)) : Nat :=
  (clauseBlocks hℓ c).length

/-- Membership characterization for `clauseBlocks`. -/
theorem mem_clauseBlocks_iff {N ℓ : Nat} (hℓ : 0 < ℓ) {c : Clause (N * ℓ)} {i : Fin N} :
    i ∈ clauseBlocks hℓ c ↔ ∃ lt ∈ c, blockOf hℓ lt.var = i := by
  dsimp only [clauseBlocks]
  rw [List.mem_dedup, List.mem_map]

/-- `clauseBlocks` is duplicate-free. -/
theorem clauseBlocks_nodup {N ℓ : Nat} (hℓ : 0 < ℓ) (c : Clause (N * ℓ)) :
    (clauseBlocks hℓ c).Nodup :=
  List.nodup_dedup _

end BlockIndexing

section BlockComposition

/-- Total Boolean variable count of `C ∘ IND^N_{ℓ × 2^k}`: `N * k` Alice pointer bits plus
`N * ℓ * 2 ^ k` Bob matrix bits. -/
def liftVarCount (N ℓ k : Nat) : Nat :=
  N * k + N * ℓ * (2 ^ k)

private theorem aliceBit_lt {N ℓ k : Nat} (i : Fin N) (b : Fin k) :
    i.val * k + b.val < liftVarCount N ℓ k := by
  have hlt := blockVar_lt i b
  dsimp only [liftVarCount]
  omega

private theorem bobTable_lt {N ℓ k : Nat} (i : Fin N) (j : Fin ℓ) (q : Fin (2 ^ k)) :
    N * k + ((i.val * ℓ + j.val) * (2 ^ k) + q.val) < liftVarCount N ℓ k := by
  have h1 : i.val * ℓ + j.val < N * ℓ := blockVar_lt i j
  have h2 : (i.val * ℓ + j.val) + 1 ≤ N * ℓ := h1
  have h3 : (i.val * ℓ + j.val) * (2 ^ k) + q.val < (N * ℓ) * (2 ^ k) := by
    calc (i.val * ℓ + j.val) * (2 ^ k) + q.val
        < (i.val * ℓ + j.val) * (2 ^ k) + (2 ^ k) := Nat.add_lt_add_left q.isLt _
      _ = ((i.val * ℓ + j.val) + 1) * (2 ^ k) := by ring
      _ ≤ (N * ℓ) * (2 ^ k) := Nat.mul_le_mul_right _ h2
  dsimp only [liftVarCount]
  omega

/-- Alice pointer bit variable `x_{i, b}` in `Fin (liftVarCount N ℓ k)`. -/
def aliceBitVar {N ℓ k : Nat} (i : Fin N) (b : Fin k) : Fin (liftVarCount N ℓ k) :=
  ⟨i.val * k + b.val, aliceBit_lt i b⟩

/-- Bob matrix entry variable `y_{i, j, q}` in `Fin (liftVarCount N ℓ k)`. -/
def bobTableVar {N ℓ k : Nat} (i : Fin N) (j : Fin ℓ) (q : Fin (2 ^ k)) :
    Fin (liftVarCount N ℓ k) :=
  ⟨N * k + ((i.val * ℓ + j.val) * (2 ^ k) + q.val), bobTable_lt i j q⟩

/-- Alice pointer variables are disjoint from Bob matrix variables. -/
theorem aliceBitVar_ne_bobTableVar {N ℓ k : Nat} (i₁ i₂ : Fin N) (b : Fin k)
    (j : Fin ℓ) (q : Fin (2 ^ k)) :
    aliceBitVar (ℓ := ℓ) i₁ b ≠ bobTableVar i₂ j q := by
  intro h
  have hv := congrArg Fin.val h
  have h1 := blockVar_lt i₁ b
  dsimp only [aliceBitVar, bobTableVar] at hv
  omega

/-- Alice pointer variables `aliceBitVar i b` are injective in `(i, b)`. -/
theorem aliceBitVar_inj {N ℓ k : Nat} (hk : 0 < k) {i₁ i₂ : Fin N} {b₁ b₂ : Fin k}
    (h : aliceBitVar (ℓ := ℓ) (k := k) i₁ b₁ = aliceBitVar i₂ b₂) :
    i₁ = i₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp only [aliceBitVar] at hv
  have hb1 := b₁.isLt
  have hb2 := b₂.isLt
  have hi : i₁.val = i₂.val := by
    have q1 := congrArg (· / k) hv
    rw [Nat.mul_comm i₁.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hb1,
      Nat.mul_comm i₂.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hb2] at q1
    omega
  have hb : b₁.val = b₂.val := by
    have r1 := congrArg (· % k) hv
    rw [Nat.mul_comm i₁.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1,
      Nat.mul_comm i₂.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2] at r1
    exact r1
  exact ⟨Fin.ext hi, Fin.ext hb⟩

/-- Bob matrix variables `bobTableVar i j q` are injective in `(i, j, q)`. -/
theorem bobTableVar_inj {N ℓ k : Nat} (hℓ : 0 < ℓ) {i₁ i₂ : Fin N} {j₁ j₂ : Fin ℓ}
    {q₁ q₂ : Fin (2 ^ k)}
    (h : bobTableVar i₁ j₁ q₁ = bobTableVar i₂ j₂ q₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [bobTableVar] at hv
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hv' : (i₁.val * ℓ + j₁.val) * (2 ^ k) + q₁.val =
      (i₂.val * ℓ + j₂.val) * (2 ^ k) + q₂.val := by omega
  have hq : q₁.val = q₂.val := by
    have rm := congrArg (· % (2 ^ k)) hv'
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt q₁.isLt,
      Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.isLt] at rm
    exact rm
  have hij : i₁.val * ℓ + j₁.val = i₂.val * ℓ + j₂.val := by
    have dv := congrArg (· / (2 ^ k)) hv'
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hp, Nat.div_eq_of_lt q₁.isLt,
      Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hp, Nat.div_eq_of_lt q₂.isLt] at dv
    omega
  have hb : blockVar i₁ j₁ = blockVar i₂ j₂ := Fin.ext hij
  obtain ⟨hi, hj⟩ := blockVar_inj hℓ hb
  exact ⟨hi, hj, Fin.ext hq⟩

/-- Enumerate all `α : Fin N → Fin m` extending the default zero value outside `B`, yielding
`m ^ B.length` functions covering every restriction on `B`. -/
def allBlockAssigns {N : Nat} (m : Nat) (hm : 0 < m) : List (Fin N) → List (Fin N → Fin m)
  | [] => [fun _ => ⟨0, hm⟩]
  | i :: is =>
      (allBlockAssigns m hm is).flatMap fun α =>
        (List.finRange m).map fun q v => if v = i then q else α v

/-- Exact cardinality `(allBlockAssigns m hm B).length = m ^ B.length`. -/
theorem allBlockAssigns_length {N : Nat} (m : Nat) (hm : 0 < m) :
    ∀ B : List (Fin N), (allBlockAssigns m hm B).length = m ^ B.length
  | [] => by simp [allBlockAssigns]
  | i :: is => by
      dsimp only [allBlockAssigns]
      rw [List.length_flatMap]
      have hconst : ∀ α ∈ allBlockAssigns m hm is,
          ((List.finRange m).map fun (q : Fin m) (v : Fin N) => if v = i then q else α v).length =
            m := fun α _ => by simp [List.length_finRange]
      have hsum : ((allBlockAssigns m hm is).map fun α =>
          ((List.finRange m).map fun (q : Fin m) (v : Fin N) =>
            if v = i then q else α v).length).sum =
          (allBlockAssigns m hm is).length * m := by
        induction allBlockAssigns m hm is with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
            rw [List.length_map, List.length_finRange]
            omega
      rw [hsum, allBlockAssigns_length m hm is, List.length_cons, Nat.pow_succ]

/-- Completeness of `allBlockAssigns`: every target `x : Fin N → Fin m` matches some element
of `allBlockAssigns m hm B` on every coordinate `i ∈ B`. -/
theorem allBlockAssigns_covers {N : Nat} (m : Nat) (hm : 0 < m) :
    ∀ (B : List (Fin N)) (x : Fin N → Fin m),
      ∃ α ∈ allBlockAssigns m hm B, ∀ i ∈ B, α i = x i
  | [], _ => ⟨fun _ => ⟨0, hm⟩, List.mem_singleton.mpr rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | i :: is, x => by
      obtain ⟨α, hα, heq⟩ := allBlockAssigns_covers m hm is x
      refine ⟨fun v => if v = i then x i else α v, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨α, hα, List.mem_map.mpr ⟨x i, List.mem_finRange _, rfl⟩⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvs
        · simp
        · by_cases hvi : v = i
          · subst hvi; simp
          · simp [hvi, heq v hvs]

/-- Pointer-mismatch selector literals `¬(x_i = q)` over the `k`-bit binary encoding of `q`. -/
def ptrMismatchLits {N ℓ k : Nat} (i : Fin N) (q : Fin (2 ^ k)) :
    List (Lit (liftVarCount N ℓ k)) :=
  (List.finRange k).map fun b => ⟨aliceBitVar i b, !(q.val.testBit b.val)⟩

/-- Lift a single outer clause `c : Clause (N * ℓ)` for pointer pattern `α : Fin N → Fin (2 ^ k)`:
falsified iff `x_i = α i` for all `i ∈ clauseBlocks hℓ c` and `c` is falsified on `y(x)`. -/
def liftClauseWith {N ℓ : Nat} (hℓ : 0 < ℓ) (k : Nat) (c : Clause (N * ℓ))
    (α : Fin N → Fin (2 ^ k)) : Clause (liftVarCount N ℓ k) :=
  ((clauseBlocks hℓ c).flatMap fun i => ptrMismatchLits i (α i)) ++
    c.map fun lt => ⟨bobTableVar (blockOf hℓ lt.var) (offsetOf hℓ lt.var) (α (blockOf hℓ lt.var)),
      lt.sign⟩

/-- Block-composed CNF `C ∘ IND^N_{ℓ × 2^k}` obtained by expanding each clause `c ∈ C` over all
pointer assignments `α` on `clauseBlocks hℓ c`. -/
def blockLiftCNF {N ℓ : Nat} (hℓ : 0 < ℓ) (C : CNF (N * ℓ)) (k : Nat) :
    CNF (liftVarCount N ℓ k) :=
  C.flatMap fun c =>
    (allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega)) (clauseBlocks hℓ c)).map
      (liftClauseWith hℓ k c)

/-- Clause-count upper bound `(blockLiftCNF hℓ C k).length ≤ C.length * (2 ^ k) ^ w₀` whenever
every clause in `C` touches at most `w₀` blocks. -/
theorem blockLiftCNF_length_le {N ℓ : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)} {k w₀ : Nat}
    (hw : ∀ c ∈ C, clauseBlockWidth hℓ c ≤ w₀) :
    (blockLiftCNF hℓ C k).length ≤ C.length * (2 ^ k) ^ w₀ := by
  dsimp only [blockLiftCNF]
  rw [List.length_flatMap]
  induction C with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      have hc : (allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega)) (clauseBlocks hℓ c)).length ≤
          (2 ^ k) ^ w₀ := by
        rw [allBlockAssigns_length]
        exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (hw c List.mem_cons_self)
      have hcs := ih (fun c' hc' => hw c' (List.mem_cons_of_mem _ hc'))
      rw [List.length_map]
      omega

/-- Encode Alice's pointer vector `x : Fin N → Fin (2 ^ k)` and Bob's matrix
`y : Fin N × Fin ℓ → Fin (2 ^ k) → Bool` as a flat Boolean assignment on `liftVarCount N ℓ k`. -/
def packIndAssign {N ℓ k : Nat} (x : Fin N → Fin (2 ^ k))
    (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) : Fin (liftVarCount N ℓ k) → Bool :=
  fun v =>
    if h1 : v.val < N * k then
      let b : Fin k := ⟨v.val % k, by
        by_cases hk0 : k = 0
        · subst hk0; simp at h1
        · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩
      let i : Fin N := ⟨v.val / k, by
        by_cases hk0 : k = 0
        · subst hk0; simp at h1
        · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
      (x i).val.testBit b.val
    else
      if hℓ0 : ℓ = 0 then false
      else
        have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
        let rest := v.val - N * k
        let q : Fin (2 ^ k) := ⟨rest % (2 ^ k), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
        let ij := rest / (2 ^ k)
        let j : Fin ℓ := ⟨ij % ℓ, Nat.mod_lt _ hℓp⟩
        let i : Fin N := ⟨ij / ℓ, by
          have hv : v.val < N * k + N * ℓ * (2 ^ k) := v.isLt
          have hrest : rest < (N * ℓ) * (2 ^ k) := by omega
          have hij : ij < N * ℓ :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrest)
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hij)⟩
        y (i, j) q

/-- Value of `packIndAssign x y` on an Alice pointer variable `aliceBitVar i b`. -/
theorem packIndAssign_alice {N ℓ k : Nat} (x : Fin N → Fin (2 ^ k))
    (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) (i : Fin N) (b : Fin k) :
    packIndAssign x y (aliceBitVar i b) = (x i).val.testBit b.val := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have h1 : (aliceBitVar (ℓ := ℓ) i b).val < N * k := blockVar_lt i b
  dsimp only [packIndAssign]
  simp only [h1, ↓reduceDIte]
  have hi : (aliceBitVar (ℓ := ℓ) i b).val / k = i.val := by
    dsimp only [aliceBitVar]
    rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hb : (aliceBitVar (ℓ := ℓ) i b).val % k = b.val := by
    dsimp only [aliceBitVar]
    rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hi_fin : (⟨(aliceBitVar (ℓ := ℓ) i b).val / k, by
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩ : Fin N) = i := Fin.ext hi
  simp only [hi_fin, hb]

/-- Value of `packIndAssign x y` on a Bob matrix variable `bobTableVar i j q`. -/
theorem packIndAssign_bob {N ℓ k : Nat} (x : Fin N → Fin (2 ^ k))
    (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) (i : Fin N) (j : Fin ℓ) (q : Fin (2 ^ k)) :
    packIndAssign x y (bobTableVar i j q) = y (i, j) q := by
  have hℓ : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hℓ0 : ℓ ≠ 0 := Nat.ne_of_gt hℓ
  have h1 : ¬ ((bobTableVar i j q).val < N * k) := by
    dsimp only [bobTableVar]; omega
  dsimp only [packIndAssign]
  simp only [h1, hℓ0, ↓reduceDIte]
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hrest : (bobTableVar i j q).val - N * k = (i.val * ℓ + j.val) * (2 ^ k) + q.val := by
    dsimp only [bobTableVar]; omega
  have hq : ((bobTableVar i j q).val - N * k) % (2 ^ k) = q.val := by
    rw [hrest, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  have hij : ((bobTableVar i j q).val - N * k) / (2 ^ k) = i.val * ℓ + j.val := by
    rw [hrest, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hp, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hj : (((bobTableVar i j q).val - N * k) / (2 ^ k)) % ℓ = j.val := by
    rw [hij, Nat.mul_comm i.val ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hi : (((bobTableVar i j q).val - N * k) / (2 ^ k)) / ℓ = i.val := by
    rw [hij, Nat.mul_comm i.val ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hq_fin : (⟨((bobTableVar i j q).val - N * k) % (2 ^ k),
      Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ : Fin (2 ^ k)) = q := Fin.ext hq
  have hj_fin : (⟨(((bobTableVar i j q).val - N * k) / (2 ^ k)) % ℓ,
      Nat.mod_lt _ hℓ⟩ : Fin ℓ) = j := Fin.ext hj
  have hi_fin : (⟨(((bobTableVar i j q).val - N * k) / (2 ^ k)) / ℓ, by
      have hv : (bobTableVar i j q).val < N * k + N * ℓ * (2 ^ k) := (bobTableVar i j q).isLt
      have hrest_lt : (bobTableVar i j q).val - N * k < (N * ℓ) * (2 ^ k) := by omega
      have hij_lt : ((bobTableVar i j q).val - N * k) / (2 ^ k) < N * ℓ :=
        Nat.div_lt_of_lt_mul (calc (bobTableVar i j q).val - N * k < N * ℓ * 2 ^ k := hrest_lt
          _ = 2 ^ k * (N * ℓ) := Nat.mul_comm _ _)
      exact Nat.div_lt_of_lt_mul (calc
        ((bobTableVar i j q).val - N * k) / 2 ^ k < N * ℓ := hij_lt
        _ = ℓ * N := Nat.mul_comm _ _)⟩ : Fin N) = i := Fin.ext hi
  simp only [hi_fin, hj_fin, hq_fin]

/-- Evaluate the composed block assignment `z(i, j) = y(i, j)(x i)` on flat variables `Fin (N * ℓ)`. -/
def indBlockAssign {N ℓ m : Nat} (hℓ : 0 < ℓ) (x : Fin N → Fin m)
    (y : (Fin N × Fin ℓ) → Fin m → Bool) : Fin (N * ℓ) → Bool :=
  fun v => y (blockOf hℓ v, offsetOf hℓ v) (x (blockOf hℓ v))

private theorem fin_lt_pow_testBit_eq {k : Nat} {a b : Fin (2 ^ k)}
    (h : ∀ r : Fin k, a.val.testBit r.val = b.val.testBit r.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < k
  · exact h ⟨t, ht⟩
  · have ha : a.val < 2 ^ t := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.val < 2 ^ t := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private theorem ptrMismatchLits_eval_false_iff {N ℓ k : Nat} (i : Fin N) (q : Fin (2 ^ k))
    (x : Fin N → Fin (2 ^ k)) (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) :
    PigeonholeTreeResolution.Clause.eval (ptrMismatchLits (ℓ := ℓ) i q) (packIndAssign x y) = false ↔
      x i = q := by
  dsimp only [ptrMismatchLits, PigeonholeTreeResolution.Clause.eval]
  rw [List.any_eq_false]
  constructor
  · intro h
    apply fin_lt_pow_testBit_eq
    intro b
    have hb := h ⟨aliceBitVar i b, !(q.val.testBit b.val)⟩
      (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
    dsimp only [PigeonholeTreeResolution.Lit.eval] at hb
    rw [packIndAssign_alice] at hb
    cases hx : (x i).val.testBit b.val <;> cases hq : q.val.testBit b.val <;> simp_all
  · intro heq lt hlt
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only [PigeonholeTreeResolution.Lit.eval]
    rw [packIndAssign_alice, heq]
    cases q.val.testBit b.val <;> decide

/-- Exact falsification equivalence for a lifted clause `liftClauseWith hℓ k c α`. -/
theorem liftClauseWith_eval_false_iff {N ℓ k : Nat} (hℓ : 0 < ℓ) (c : Clause (N * ℓ))
    (α x : Fin N → Fin (2 ^ k)) (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) :
    (liftClauseWith hℓ k c α).eval (packIndAssign x y) = false ↔
      (∀ i ∈ clauseBlocks hℓ c, x i = α i) ∧
        c.eval (indBlockAssign hℓ x y) = false := by
  dsimp only [liftClauseWith, PigeonholeTreeResolution.Clause.eval]
  rw [List.any_append, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false]
  constructor
  · rintro ⟨hp, hc⟩
    have hall : ∀ i ∈ clauseBlocks hℓ c, x i = α i := by
      intro i hi
      refine (ptrMismatchLits_eval_false_iff (ℓ := ℓ) i (α i) x y).mp ?_
      dsimp only [PigeonholeTreeResolution.Clause.eval]
      rw [List.any_eq_false]
      intro lt hlt
      exact hp lt (List.mem_flatMap.mpr ⟨i, hi, hlt⟩)
    refine ⟨hall, ?_⟩
    rw [List.any_eq_false]
    intro lt hlt
    have hl := hc _ (List.mem_map.mpr ⟨lt, hlt, rfl⟩)
    have hbi : blockOf hℓ lt.var ∈ clauseBlocks hℓ c :=
      (mem_clauseBlocks_iff hℓ).mpr ⟨lt, hlt, rfl⟩
    dsimp only [PigeonholeTreeResolution.Lit.eval] at hl ⊢
    rw [packIndAssign_bob, ← hall _ hbi] at hl
    exact hl
  · rintro ⟨hall, hc⟩
    rw [List.any_eq_false] at hc
    refine ⟨?_, ?_⟩
    · intro lt hlt
      obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hlt
      have hf := (ptrMismatchLits_eval_false_iff (ℓ := ℓ) i (α i) x y).mpr (hall i hi)
      exact (List.any_eq_false.mp hf) lt hmem
    · intro lt' hlt'
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
      have hbi : blockOf hℓ lt.var ∈ clauseBlocks hℓ c :=
        (mem_clauseBlocks_iff hℓ).mpr ⟨lt, hlt, rfl⟩
      dsimp only [PigeonholeTreeResolution.Lit.eval]
      rw [packIndAssign_bob, ← hall _ hbi]
      exact hc lt hlt

private def boolsToNatAux : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
      2 * boolsToNatAux k (fun i => f i.succ)

private theorem boolsToNatAux_lt :
    ∀ (k : Nat) (f : Fin k → Bool), boolsToNatAux k f < 2 ^ k
  | 0, _ => by simp [boolsToNatAux]
  | k + 1, f => by
      dsimp only [boolsToNatAux]
      have ih := boolsToNatAux_lt k (fun i => f i.succ)
      rw [Nat.pow_succ']
      cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega

private theorem boolsToNatAux_testBit :
    ∀ (k : Nat) (f : Fin k → Bool) (b : Fin k),
      (boolsToNatAux k f).testBit b.val = f b
  | 0, _, b => Fin.elim0 b
  | k + 1, f, ⟨0, _⟩ => by
      dsimp only [boolsToNatAux]
      cases h0 : f ⟨0, Nat.zero_lt_succ k⟩
      · simp [Nat.testBit_zero]
      · simp only [↓reduceIte]
        rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]
        decide
  | k + 1, f, ⟨b + 1, hb⟩ => by
      dsimp only [boolsToNatAux]
      have ih := boolsToNatAux_testBit k (fun i => f i.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩
      cases h0 : f ⟨0, Nat.zero_lt_succ k⟩
      · simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.testBit_succ]
        simpa [Fin.succ] using ih
      · simp only [↓reduceIte]
        have hdiv : (1 + 2 * boolsToNatAux k fun i => f i.succ) / 2 =
            boolsToNatAux k fun i => f i.succ := by omega
        rw [Nat.testBit_succ, hdiv]
        simpa [Fin.succ] using ih

/-- Lifting preserves unsatisfiability: if `C` is unsatisfiable, then `blockLiftCNF hℓ C k` is
unsatisfiable. -/
theorem blockLiftCNF_unsat {N ℓ : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (hunsat : CNF.Unsatisfiable C) (k : Nat) :
    CNF.Unsatisfiable (blockLiftCNF hℓ C k) := by
  intro σ
  by_contra hσ
  have hσt : (blockLiftCNF hℓ C k).eval σ = true := Bool.eq_true_of_not_eq_false hσ
  let x : Fin N → Fin (2 ^ k) := fun i =>
    ⟨boolsToNatAux k (fun b => σ (aliceBitVar i b)), boolsToNatAux_lt k _⟩
  let y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool := fun p q =>
    σ (bobTableVar p.1 p.2 q)
  have hpack : ∀ v : Fin (liftVarCount N ℓ k), packIndAssign x y v = σ v := by
    intro v
    by_cases hv : v.val < N * k
    · have hk : 0 < k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hv
        · exact Nat.pos_of_ne_zero hk0
      let i : Fin N := ⟨v.val / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
      let b : Fin k := ⟨v.val % k, Nat.mod_lt _ hk⟩
      have heq : v = aliceBitVar i b := by
        apply Fin.ext; dsimp only [aliceBitVar, i, b]; rw [Nat.mul_comm (v.val / k) k, Nat.div_add_mod]
      rw [heq, packIndAssign_alice]
      dsimp only [x]
      exact boolsToNatAux_testBit k (fun b' => σ (aliceBitVar i b')) b
    · have hℓ0 : ℓ ≠ 0 := Nat.ne_of_gt hℓ
      have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
      let rest := v.val - N * k
      let q : Fin (2 ^ k) := ⟨rest % (2 ^ k), Nat.mod_lt _ hp⟩
      let ij := rest / (2 ^ k)
      let j : Fin ℓ := ⟨ij % ℓ, Nat.mod_lt _ hℓ⟩
      let i : Fin N := ⟨ij / ℓ, by
        have hlt := v.isLt
        have hr : rest < (N * ℓ) * (2 ^ k) := by dsimp only [rest, liftVarCount] at *; omega
        have hij : ij < N * ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hij)⟩
      have heq : v = bobTableVar i j q := by
        apply Fin.ext
        dsimp only [bobTableVar, i, j, q, ij, rest]
        have h1 : (v.val - N * k) / 2 ^ k / ℓ * ℓ + (v.val - N * k) / 2 ^ k % ℓ =
            (v.val - N * k) / 2 ^ k := by
          rw [Nat.mul_comm (_ / ℓ) ℓ, Nat.div_add_mod]
        rw [h1, Nat.mul_comm (_ / 2 ^ k) (2 ^ k), Nat.div_add_mod]
        omega
      rw [heq, packIndAssign_bob]
  have hfalse : ∀ c ∈ C, c.eval (indBlockAssign hℓ x y) = true := by
    intro c hc
    obtain ⟨α, hα_mem, hα_eq⟩ :=
      allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega)) (clauseBlocks hℓ c) x
    have hcl_mem : liftClauseWith hℓ k c α ∈ blockLiftCNF hℓ C k :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨α, hα_mem, rfl⟩⟩
    have hcl_sat : (liftClauseWith hℓ k c α).eval σ = true := by
      simp only [PigeonholeTreeResolution.CNF.eval, List.all_eq_true] at hσt
      exact hσt _ hcl_mem
    have hcl_pack : (liftClauseWith hℓ k c α).eval (packIndAssign x y) = true := by
      rw [← hcl_sat]
      dsimp only [PigeonholeTreeResolution.Clause.eval]
      exact congrArg (List.any (liftClauseWith hℓ k c α))
        (funext fun lt => by dsimp only [PigeonholeTreeResolution.Lit.eval]; rw [hpack])
    cases hev : c.eval (indBlockAssign hℓ x y) with
    | true => rfl
    | false =>
        have hff := (liftClauseWith_eval_false_iff hℓ c α x y).mpr ⟨fun i hi => (hα_eq i hi).symm, hev⟩
        rw [hcl_pack] at hff; cases hff
  have hce : C.eval (indBlockAssign hℓ x y) = false := hunsat (indBlockAssign hℓ x y)
  have hct : C.eval (indBlockAssign hℓ x y) = true := List.all_eq_true.mpr hfalse
  rw [hce] at hct
  cases hct

end BlockComposition

/-! ### Multi-Party Simplices (`1 + N * ℓ` Players) and `CPProof` Extraction -/

section MultiSimplex

/-- Ordered list of all `N * ℓ` Bob coordinates `(i, j) : Fin N × Fin ℓ`. -/
def allBobs (N ℓ : Nat) : List (Fin N × Fin ℓ) :=
  (List.finRange N).flatMap fun i => (List.finRange ℓ).map fun j => (i, j)

/-- `allBobs N ℓ` contains every pair `(i, j)`. -/
theorem mem_allBobs {N ℓ : Nat} (p : Fin N × Fin ℓ) : p ∈ allBobs N ℓ :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

/-- `allBobs N ℓ` is duplicate-free. -/
theorem allBobs_nodup (N ℓ : Nat) : (allBobs N ℓ).Nodup := by
  dsimp only [allBobs]
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange ℓ).map
      (fun j₁ j₂ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange N).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp1 hp2 => ?_
  obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1
  obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hp2
  exact hne (Prod.mk.inj h2).1.symm

/-- A multi-party linear threshold constraint `fA x + ∑_p fB p (y p) < rhs` over Alice's `XDom N m`
and `N * ℓ` independent Bobs `Fin m → Bool`. -/
structure MultiConstraint (N ℓ m : Nat) where
  fA : XDom N m → Int
  fB : (Fin N × Fin ℓ) → (Fin m → Bool) → Int
  rhs : Int

/-- Test whether `(x, y)` satisfies a `MultiConstraint`. -/
def MultiConstraint.holds {N ℓ m : Nat} (c : MultiConstraint N ℓ m)
    (x : XDom N m) (y : (Fin N × Fin ℓ) → Fin m → Bool) : Bool :=
  decide (c.fA x + intSum (allBobs N ℓ) (fun p => c.fB p (y p)) < c.rhs)

/-- A multi-party simplex (conjunction of `MultiConstraint`s). -/
structure MultiSimplex (N ℓ m : Nat) where
  constraints : List (MultiConstraint N ℓ m)

/-- Membership predicate for `MultiSimplex`. -/
def MultiSimplex.mem {N ℓ m : Nat} (S : MultiSimplex N ℓ m)
    (x : XDom N m) (y : (Fin N × Fin ℓ) → Fin m → Bool) : Bool :=
  S.constraints.all fun c => c.holds x y

/-- Characterization of `MultiSimplex.mem`. -/
theorem MultiSimplex.mem_iff {N ℓ m : Nat} (S : MultiSimplex N ℓ m)
    (x : XDom N m) (y : (Fin N × Fin ℓ) → Fin m → Bool) :
    S.mem x y = true ↔ ∀ c ∈ S.constraints, c.holds x y = true :=
  List.all_eq_true

/-- A node in a multi-party simplex DAG solving a relation `R`. -/
inductive MultiSimplexDAGNode (N ℓ m : Nat) (γ : Type) where
  | leaf (simplex : MultiSimplex N ℓ m) (label : γ)
  | internal (simplex : MultiSimplex N ℓ m) (left right : Nat)

/-- Extract the underlying `MultiSimplex` of a `MultiSimplexDAGNode`. -/
def MultiSimplexDAGNode.simplex {N ℓ m : Nat} {γ : Type} :
    MultiSimplexDAGNode N ℓ m γ → MultiSimplex N ℓ m
  | .leaf s _ => s
  | .internal s _ _ => s

/-- A `MultiSimplexDAG` rooted at node `0` solving search relation `R : XDom N m → ... → γ → Prop`. -/
structure MultiSimplexDAG (N ℓ m : Nat) (γ : Type)
    (R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop) where
  nodes : List (MultiSimplexDAGNode N ℓ m γ)
  nonempty : nodes ≠ []
  root_empty : (nodes[0]'(List.length_pos_of_ne_nil nonempty)).simplex.constraints = []
  dag_valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf s g => ∀ x y, s.mem x y = true → R x y g
    | .internal s l r =>
        ∃ (hl : i < l ∧ l < nodes.length) (hr : i < r ∧ r < nodes.length),
        ∀ x y, s.mem x y = true →
          (nodes[l]'hl.2).simplex.mem x y = true ∨
          (nodes[r]'hr.2).simplex.mem x y = true

/-- Number of nodes in a `MultiSimplexDAG`. -/
def MultiSimplexDAG.size {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R) : Nat :=
  D.nodes.length

/-- Multi-party linear constraint expressing `l.eval (packIndAssign x y) = false`. -/
def lineqMultiConstraint {N ℓ k : Nat} (l : CPLineq (liftVarCount N ℓ k)) :
    MultiConstraint N ℓ (2 ^ k) where
  fA := fun x =>
    intSum (List.finRange N) fun i =>
      intSum (List.finRange k) fun b =>
        if (x i).val.testBit b.val then l.coeffs (aliceBitVar i b) else 0
  fB := fun p yp =>
    intSum (List.finRange (2 ^ k)) fun q =>
      if yp q then l.coeffs (bobTableVar p.1 p.2 q) else 0
  rhs := l.rhs

private theorem intSum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    intSum xs (fun x => f x + g x) = intSum xs f + intSum xs g :=
  intSum_add xs f g

private theorem intSum_finRange_mul (a b : Nat) (f : Nat → Int) :
    intSum (List.finRange (a * b)) (fun x => f x.val) =
      intSum (List.finRange a) (fun i =>
        intSum (List.finRange b) fun j => f (i.val * b + j.val)) := by
  induction a with
  | zero => rw [Nat.zero_mul]; simp [intSum_nil]
  | succ a ih =>
      rw [Nat.succ_mul]
      have happ : List.finRange (a * b + b) =
          (List.finRange (a * b)).map (Fin.castLE (by omega)) ++
            (List.finRange b).map (fun j => ⟨a * b + j.val, by omega⟩) := by
        apply List.ext_getElem
        · simp [List.length_finRange]
        · intro t h1 h2
          simp only [List.getElem_finRange, List.getElem_append, List.length_map,
            List.length_finRange, List.getElem_map]
          split_ifs with ht
          · simp
          · apply Fin.ext; dsimp; omega
      have happA : List.finRange (a + 1) =
          (List.finRange a).map Fin.castSucc ++ [Fin.last a] := by
        apply List.ext_getElem
        · simp [List.length_finRange]
        · intro t h1 h2
          simp only [List.getElem_finRange, List.getElem_append, List.length_map,
            List.length_finRange, List.getElem_map, List.getElem_singleton]
          split_ifs with ht
          · simp
          · apply Fin.ext
            dsimp [Fin.last]
            have hlt1 : t < a + 1 := by simpa [List.length_finRange] using h1
            have hlt2 : t - a = 0 := by omega
            omega
      have h_intSum_app : ∀ {α : Type} (l₁ l₂ : List α) (h : α → Int),
          intSum (l₁ ++ l₂) h = intSum l₁ h + intSum l₂ h := by
        intro α l₁ l₂ h
        induction l₁ with
        | nil => simp [intSum_nil]
        | cons z zs ihz => simp only [List.cons_append, intSum_cons, ihz]; omega
      have h_intSum_map : ∀ {α β : Type} (l : List α) (g : α → β) (h : β → Int),
          intSum (l.map g) h = intSum l (fun z => h (g z)) := by
        intro α β l g h
        induction l with
        | nil => simp [intSum_nil]
        | cons z zs ihz => simp only [List.map_cons, intSum_cons, ihz]
      rw [happ, h_intSum_app, h_intSum_map, h_intSum_map]
      simp only [Fin.val_castLE]
      rw [ih, happA, h_intSum_app, h_intSum_map]
      simp only [Fin.val_castSucc, Fin.val_last, intSum_cons, intSum_nil, Int.add_zero]

private theorem intSum_finRange_add (a b : Nat) (f : Fin (a + b) → Int) :
    intSum (List.finRange (a + b)) f =
      intSum (List.finRange a) (fun i => f (Fin.castAdd b i)) +
      intSum (List.finRange b) (fun j => f (Fin.natAdd a j)) := by
  have happ : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro t h1 h2
      simp only [List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, List.getElem_map]
      split_ifs with ht
      · apply Fin.ext; simp
      · apply Fin.ext
        dsimp [Fin.natAdd]
        have hlt1 : t < a + b := by simpa [List.length_finRange] using h1
        omega
  have h_app : ∀ {α : Type} (l₁ l₂ : List α) (h : α → Int),
      intSum (l₁ ++ l₂) h = intSum l₁ h + intSum l₂ h := by
    intro α l₁ l₂ h
    induction l₁ with
    | nil => simp [intSum_nil]
    | cons z zs ihz => simp only [List.cons_append, intSum_cons, ihz]; omega
  have h_map : ∀ {α β : Type} (l : List α) (g : α → β) (h : β → Int),
      intSum (l.map g) h = intSum l (fun z => h (g z)) := by
    intro α β l g h
    induction l with
    | nil => simp [intSum_nil]
    | cons z zs ihz => simp only [List.map_cons, intSum_cons, ihz]
  rw [happ, h_app, h_map, h_map]

private theorem intSum_flatMap_eq {α β : Type} (xs : List α) (g : α → List β) (h : β → Int) :
    intSum (xs.flatMap g) h = intSum xs (fun x => intSum (g x) h) := by
  have h_app : ∀ (l₁ l₂ : List β), intSum (l₁ ++ l₂) h = intSum l₁ h + intSum l₂ h := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [intSum_nil]
    | cons z zs ihz => simp only [List.cons_append, intSum_cons, ihz]; omega
  induction xs with
  | nil => simp [intSum_nil]
  | cons x xs ih => simp only [List.flatMap_cons, intSum_cons, h_app, ih]

private theorem intSum_congr_eq {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : intSum xs f = intSum xs g :=
  intSum_congr h

/-- Semantic equivalence for `lineqMultiConstraint`. -/
theorem lineqMultiConstraint_holds_iff {N ℓ k : Nat} (l : CPLineq (liftVarCount N ℓ k))
    (x : XDom N (2 ^ k)) (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) :
    (lineqMultiConstraint l).holds x y = true ↔ l.eval (packIndAssign x y) = false := by
  dsimp only [MultiConstraint.holds, lineqMultiConstraint, CPLineq.eval]
  rw [decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  suffices hsum :
      (intSum (List.finRange N) fun i =>
        intSum (List.finRange k) fun b =>
          if (x i).val.testBit b.val then l.coeffs (aliceBitVar i b) else 0) +
      intSum (allBobs N ℓ) (fun p =>
        intSum (List.finRange (2 ^ k)) fun q =>
          if y p q then l.coeffs (bobTableVar p.1 p.2 q) else 0) =
      l.lhs (packIndAssign x y) by
    rw [hsum]
  dsimp only [CPLineq.lhs, liftVarCount]
  rw [intSum_finRange_add (N * k) (N * ℓ * 2 ^ k)]
  congr 1
  · let fA : Nat → Int := fun idx =>
      if h : idx < N * k then
        if packIndAssign x y ⟨idx, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩ then
          l.coeffs ⟨idx, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
        else 0
      else 0
    have hL : intSum (List.finRange (N * k)) (fun v =>
        if packIndAssign x y (Fin.castAdd (N * ℓ * 2 ^ k) v) then
          l.coeffs (Fin.castAdd (N * ℓ * 2 ^ k) v)
        else 0) = intSum (List.finRange (N * k)) (fun v => fA v.val) := by
      refine intSum_congr_eq fun v _ => ?_
      dsimp only [fA]
      simp only [v.isLt, ↓reduceDIte]
      rfl
    rw [hL, intSum_finRange_mul N k fA]
    refine intSum_congr_eq fun i _ => intSum_congr_eq fun b _ => ?_
    have hlt := blockVar_lt i b
    dsimp only [fA]
    simp only [hlt, ↓reduceDIte]
    have heq : (⟨i.val * k + b.val, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ :
        Fin (liftVarCount N ℓ k)) = aliceBitVar i b := rfl
    rw [heq, packIndAssign_alice]
  · let fB : Nat → Int := fun idx =>
      if h : idx < N * ℓ * 2 ^ k then
        if packIndAssign x y ⟨N * k + idx, by dsimp only [liftVarCount]; omega⟩ then
          l.coeffs ⟨N * k + idx, by dsimp only [liftVarCount]; omega⟩
        else 0
      else 0
    have hR : intSum (List.finRange (N * ℓ * 2 ^ k)) (fun v =>
        if packIndAssign x y (Fin.natAdd (N * k) v) then
          l.coeffs (Fin.natAdd (N * k) v)
        else 0) = intSum (List.finRange (N * ℓ * 2 ^ k)) (fun v => fB v.val) := by
      refine intSum_congr_eq fun v _ => ?_
      dsimp only [fB]
      simp only [v.isLt, ↓reduceDIte]
      rfl
    rw [hR, intSum_finRange_mul (N * ℓ) (2 ^ k) fB]
    have hB2 : intSum (List.finRange (N * ℓ)) (fun ij =>
        intSum (List.finRange (2 ^ k)) fun q => fB (ij.val * 2 ^ k + q.val)) =
      intSum (List.finRange N) (fun i =>
        intSum (List.finRange ℓ) fun j =>
          intSum (List.finRange (2 ^ k)) fun q =>
            fB ((i.val * ℓ + j.val) * 2 ^ k + q.val)) :=
      intSum_finRange_mul N ℓ (fun ij => intSum (List.finRange (2 ^ k)) fun q =>
        fB (ij * 2 ^ k + q.val))
    rw [hB2]
    dsimp only [allBobs]
    rw [intSum_flatMap_eq]
    refine intSum_congr_eq fun i _ => ?_
    have h_map : ∀ (l' : List (Fin ℓ)) (g : Fin ℓ → Fin N × Fin ℓ) (h : Fin N × Fin ℓ → Int),
        intSum (l'.map g) h = intSum l' (fun j => h (g j)) := by
      intro l' g h
      induction l' with
      | nil => simp [intSum_nil]
      | cons z zs ihz => simp only [List.map_cons, intSum_cons, ihz]
    rw [h_map]
    refine intSum_congr_eq fun j _ => intSum_congr_eq fun q _ => ?_
    have hlt1 : i.val * ℓ + j.val < N * ℓ := blockVar_lt i j
    have hlt2 : (i.val * ℓ + j.val) * 2 ^ k + q.val < N * ℓ * 2 ^ k := by
      have hp : i.val * ℓ + j.val + 1 ≤ N * ℓ := hlt1
      calc (i.val * ℓ + j.val) * 2 ^ k + q.val
          < (i.val * ℓ + j.val) * 2 ^ k + 2 ^ k := Nat.add_lt_add_left q.isLt _
        _ = (i.val * ℓ + j.val + 1) * 2 ^ k := by ring
        _ ≤ (N * ℓ) * 2 ^ k := Nat.mul_le_mul_right _ hp
    dsimp only [fB]
    simp only [hlt2, ↓reduceDIte]
    have heq : (⟨N * k + ((i.val * ℓ + j.val) * 2 ^ k + q.val), by
        dsimp only [liftVarCount]; omega⟩ : Fin (liftVarCount N ℓ k)) = bobTableVar i j q := rfl
    rw [heq, packIndAssign_bob]

private theorem cpStepsValid_getD {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        let trace := cpRun prev steps
        let idx := prev.length + k
        match steps[k]'hk with
        | .axiomNonneg v => trace.getD idx (.zero n) = ⟨fun w => if w == v then 1 else 0, 0⟩
        | .axiomUpper v => trace.getD idx (.zero n) = ⟨fun w => if w == v then -1 else 0, -1⟩
        | .axiomClause c => c ∈ cnf ∧ trace.getD idx (.zero n) = clauseToCPLineq c
        | .add i j =>
            i < idx ∧ j < idx ∧
            trace.getD idx (.zero n) =
              (trace.getD i (.zero n)).add (trace.getD j (.zero n))
        | .scale c i =>
            i < idx ∧
            trace.getD idx (.zero n) = (trace.getD i (.zero n)).scale c
        | .div d i =>
            0 < d ∧ i < idx ∧
            (∀ v ∈ List.finRange n, (trace.getD i (.zero n)).coeffs v % (d : Int) = 0) ∧
            trace.getD idx (.zero n) = (trace.getD i (.zero n)).div d
  | [], _, _, _, hk => absurd hk (by simp)
  | s :: ss, prev, hval, 0, hk => by
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      rcases hval with ⟨hs, _⟩
      have hhead : (cpRun prev (s :: ss)).getD (prev.length + 0) (.zero n) = s.ineq prev := by
        simp only [cpRun, Nat.add_zero]
        rw [cpRun_prefix_getD _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD]
      have hpre_i : ∀ i, i < prev.length →
          (cpRun prev (s :: ss)).getD i (.zero n) = prev.getD i (.zero n) := fun i hi => by
        have hi' : i < (prev ++ [s.ineq prev]).length := by simp; omega
        simp only [cpRun]
        rw [cpRun_prefix_getD _ _ hi']
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      cases s with
      | axiomNonneg v => exact hhead
      | axiomUpper v => exact hhead
      | axiomClause c =>
          simp only [CPStep.isValid, decide_eq_true_eq] at hs
          simpa [CPStep.ineq] using ⟨hs, hhead⟩
      | add i j =>
          simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases hs with ⟨hi, hj⟩
          refine ⟨by omega, by omega, ?_⟩
          rw [hhead, hpre_i i hi, hpre_i j hj]
          rfl
      | scale c i =>
          simp only [CPStep.isValid, decide_eq_true_eq] at hs
          refine ⟨by omega, ?_⟩
          rw [hhead, hpre_i i hs]
          rfl
      | div d i =>
          simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
          rcases hs with ⟨⟨hi, hd⟩, hdiv⟩
          refine ⟨hd, by omega, fun v hv => ?_, ?_⟩
          · rw [hpre_i i hi]; exact beq_iff_eq.mp (hdiv v hv)
          · rw [hhead]; exact congrArg (CPLineq.div d) (hpre_i i hi).symm
  | s :: ss, prev, hval, k + 1, hk => by
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      have ih := cpStepsValid_getD cnf ss (prev ++ [s.ineq prev]) hval.2 k
        (Nat.lt_of_succ_lt_succ hk)
      simpa only [cpRun, List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k,
        List.getElem_cons_succ] using ih

private noncomputable def chooseWitness {α : Type} [DecidableEq α]
    (l : List α) (P : α → Bool) (h : ∃ x ∈ l, P x = true) : { x : α // x ∈ l ∧ P x = true } :=
  match l with
  | [] => absurd h (by simp)
  | x :: xs =>
      if hx : P x = true then ⟨x, List.mem_cons_self, hx⟩
      else
        let r := chooseWitness xs P (by
          obtain ⟨y, hy, hp⟩ := h
          rcases List.mem_cons.mp hy with rfl | hys
          · exact absurd hp hx
          · exact ⟨y, hys, hp⟩)
        ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- Extract a multi-party `(1 + N * ℓ)`-player `MultiSimplexDAG` of degree `≤ 1` and size
`≤ ρ.size + 1` directly from any `CPProof (blockLiftCNF hℓ C k)`. -/
theorem cp_extracts_multiSimplexDAG {N ℓ k : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (ρ : CPProof (blockLiftCNF hℓ C k)) :
    ∃ S : MultiSimplexDAG N ℓ (2 ^ k) (Clause (N * ℓ))
      (fun x y c => c ∈ C ∧ c.eval (indBlockAssign hℓ x y) = false),
      S.size ≤ ρ.size + 1 ∧ ∀ nd ∈ S.nodes, nd.simplex.constraints.length ≤ 1 := by
  let S_len := ρ.size
  let trace := cpRun [] ρ.steps
  have hS_pos : 0 < S_len := List.length_pos_of_ne_nil ρ.nonempty
  have hS_eq : S_len = ρ.steps.length := rfl
  let nodeAt (idx : Nat) : MultiSimplexDAGNode N ℓ (2 ^ k) (Clause (N * ℓ)) :=
    if hidx : idx = 0 then
      .internal ⟨[]⟩ 1 1
    else
      let rev := S_len - idx
      if hrev : rev < S_len then
        let c := lineqMultiConstraint (trace.getD rev (.zero _))
        let sim : MultiSimplex N ℓ (2 ^ k) := ⟨[c]⟩
        match hst : ρ.steps[rev]'(hS_eq ▸ hrev) with
        | .axiomNonneg _ => .leaf sim []
        | .axiomUpper _ => .leaf sim []
        | .axiomClause cl =>
            let cw : Clause (N * ℓ) :=
              if hex : ∃ c₀ ∈ C, ∃ α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
                  (clauseBlocks hℓ c₀), liftClauseWith hℓ k c₀ α = cl then
                Classical.choose hex
              else []
            .leaf sim cw
        | .add a b => .internal sim (S_len - a) (S_len - b)
        | .scale _ a => .internal sim (S_len - a) (S_len - a)
        | .div _ a => .internal sim (S_len - a) (S_len - a)
      else
        .internal ⟨[]⟩ 0 0
  let nodes := (List.finRange (S_len + 1)).map fun i => nodeAt i.val
  have hlen : nodes.length = S_len + 1 := by simp [nodes]
  have hne : nodes ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; omega)
  have hget : ∀ (i : Nat) (hi : i < nodes.length), nodes[i]'hi = nodeAt i := by
    intro i hi
    dsimp only [nodes]
    simp
  have hroot_empty : (nodes[0]'(List.length_pos_of_ne_nil hne)).simplex.constraints = [] := by
    rw [hget]
    dsimp only [nodeAt]
    simp [MultiSimplexDAGNode.simplex]
  have hdeg : ∀ nd ∈ nodes, nd.simplex.constraints.length ≤ 1 := by
    intro nd hnd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd
    dsimp only [nodeAt]
    split_ifs with h0 hrev
    · simp [MultiSimplexDAGNode.simplex]
    · generalize hstep : ρ.steps[S_len - i.val]'_ = st
      cases st <;> simp [MultiSimplexDAGNode.simplex]
    · simp [MultiSimplexDAGNode.simplex]
  refine ⟨⟨nodes, hne, hroot_empty, fun i hi => ?_⟩, by dsimp only [MultiSimplexDAG.size]; omega, hdeg⟩
  · rw [hget i hi]
    have hi_le : i ≤ S_len := by omega
    by_cases h0 : i = 0
    · subst h0
      dsimp only [nodeAt]
      simp only [↓reduceDIte]
      refine ⟨⟨by omega, by rw [hlen]; omega⟩, ⟨by omega, by rw [hlen]; omega⟩, fun x y _ => ?_⟩
      left
      rw [hget 1 (by rw [hlen]; omega)]
      dsimp only [nodeAt]
      have h10 : ¬ ((1 : Nat) = 0) := by omega
      have hrev : S_len - 1 < S_len := by omega
      simp only [h10, ↓reduceDIte, hrev]
      have hcontra : (trace.getD (S_len - 1) (.zero _)).eval (packIndAssign x y) = false :=
        CPLineq.isContradiction_unsat ρ.last_contra _
      have hmem1 : ({ constraints := [lineqMultiConstraint (trace.getD (S_len - 1) (.zero _))] } :
          MultiSimplex N ℓ (2 ^ k)).mem x y = true := by
        rw [MultiSimplex.mem_iff]
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact (lineqMultiConstraint_holds_iff _ x y).mpr hcontra
      generalize hstep : ρ.steps[S_len - 1]'_ = st
      cases st with
      | axiomNonneg v => exact hmem1
      | axiomUpper v => exact hmem1
      | axiomClause cl => simpa [MultiSimplexDAGNode.simplex] using hmem1
      | add a b => simpa [MultiSimplexDAGNode.simplex] using hmem1
      | scale c a => simpa [MultiSimplexDAGNode.simplex] using hmem1
      | div d a => simpa [MultiSimplexDAGNode.simplex] using hmem1
    · have hrev : S_len - i < S_len := by omega
      have hstep_spec := cpStepsValid_getD (blockLiftCNF hℓ C k) ρ.steps [] ρ.valid (S_len - i)
        (hS_eq ▸ hrev)
      simp only [List.length_nil, Nat.zero_add] at hstep_spec
      dsimp only [nodeAt]
      simp only [h0, ↓reduceDIte, hrev]
      generalize hst : ρ.steps[S_len - i]'(hS_eq ▸ hrev) = st
      rw [hst] at hstep_spec
      have h_node_mem : ∀ (j : Nat) (hj : j < S_len) (x : XDom N (2 ^ k))
          (y : (Fin N × Fin ℓ) → Fin (2 ^ k) → Bool),
          (nodes[S_len - j]'(by rw [hlen]; omega)).simplex.mem x y = true ↔
            (trace.getD j (.zero _)).eval (packIndAssign x y) = false := by
        intro j hj x y
        rw [hget (S_len - j) (by rw [hlen]; omega)]
        dsimp only [nodeAt]
        have hne0 : ¬ (S_len - j = 0) := by omega
        have hlt : S_len - (S_len - j) < S_len := by omega
        have heq : S_len - (S_len - j) = j := by omega
        simp only [hne0, ↓reduceDIte, hlt]
        have heq_tr : trace.getD (S_len - (S_len - j)) (.zero _) = trace.getD j (.zero _) := by
          rw [heq]
        generalize hsj : ρ.steps[S_len - (S_len - j)]'_ = st'
        cases st' <;>
        · dsimp only [MultiSimplexDAGNode.simplex]
          rw [MultiSimplex.mem_iff]
          simp only [List.mem_singleton, forall_eq, heq_tr, lineqMultiConstraint_holds_iff]
      cases st with
      | axiomNonneg v =>
          dsimp only
          intro x y hmem
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff, hstep_spec] at hhold
          have hv : (({ coeffs := fun w => if w == v then (1 : Int) else 0, rhs := 0 } :
              CPLineq (liftVarCount N ℓ k))).eval (packIndAssign x y) = true := by
            rw [CPLineq.eval_eq_true_iff]
            dsimp only [CPLineq.lhs]
            have h0 : ∀ l : List (Fin (liftVarCount N ℓ k)),
                (0 : Int) ≤ intSum l (fun w =>
                  if packIndAssign x y w then (if w == v then (1 : Int) else 0) else 0) := by
              intro l
              induction l with
              | nil => rw [intSum_nil]
              | cons a as ih =>
                  rw [intSum_cons]
                  have ha : (0 : Int) ≤
                      if packIndAssign x y a then (if a == v then (1 : Int) else 0) else 0 := by
                    cases packIndAssign x y a <;> split_ifs <;> omega
                  omega
            exact h0 _
          rw [hv] at hhold; cases hhold
      | axiomUpper v =>
          dsimp only
          intro x y hmem
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff, hstep_spec] at hhold
          have hv : (({ coeffs := fun w => if w == v then (-1 : Int) else 0, rhs := -1 } :
              CPLineq (liftVarCount N ℓ k))).eval (packIndAssign x y) = true := by
            rw [CPLineq.eval_eq_true_iff]
            dsimp only [CPLineq.lhs]
            have h1 : ∀ l : List (Fin (liftVarCount N ℓ k)), l.Nodup →
                (-1 : Int) ≤ intSum l (fun w =>
                  if packIndAssign x y w then (if w == v then (-1 : Int) else 0) else 0) := by
              intro l hl
              induction l with
              | nil => rw [intSum_nil]; omega
              | cons a as ih =>
                  rw [intSum_cons]
                  have hp := List.nodup_cons.mp hl
                  by_cases hav : a = v
                  · subst hav
                    have hz : ∀ w ∈ as,
                        (if packIndAssign x y w then (if w == a then (-1 : Int) else 0) else 0) = 0 :=
                      fun w hw => by
                        have hne : (w == a) = false := decide_eq_false (fun h => hp.1 (h ▸ hw))
                        cases packIndAssign x y w <;> simp [hne]
                    have has0 : intSum as (fun w =>
                        if packIndAssign x y w then (if w == a then (-1 : Int) else 0) else 0) = 0 := by
                      clear * - hz
                      induction as with
                      | nil => rw [intSum_nil]
                      | cons z zs ihz =>
                          rw [intSum_cons, hz z List.mem_cons_self,
                            ihz (fun w hw => hz w (List.mem_cons_of_mem _ hw)), Int.add_zero]
                    rw [has0, Int.add_zero]
                    cases packIndAssign x y a <;> simp
                  · have hne : (a == v) = false := decide_eq_false hav
                    have hfa : (if packIndAssign x y a then (if a == v then (-1 : Int) else 0) else 0) =
                        0 := by cases packIndAssign x y a <;> simp [hne]
                    rw [hfa, Int.zero_add]
                    exact ih hp.2
            exact h1 _ (List.nodup_finRange _)
          rw [hv] at hhold; cases hhold
      | axiomClause cl =>
          dsimp only
          intro x y hmem
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff] at hhold
          rcases hstep_spec with ⟨hcl_mem, htr⟩
          rw [htr] at hhold
          have hcl_ev : cl.eval (packIndAssign x y) = false := by
            cases hc : cl.eval (packIndAssign x y) with
            | false => rfl
            | true =>
                have ht := clauseToCPLineq_sound cl (packIndAssign x y) hc
                rw [ht] at hhold; cases hhold
          dsimp only [blockLiftCNF] at hcl_mem
          obtain ⟨c₀, hc₀, hα_ex⟩ := List.mem_flatMap.mp hcl_mem
          obtain ⟨α, hα_mem, hcl_eq⟩ := List.mem_map.mp hα_ex
          have hex : ∃ c₀ ∈ C, ∃ α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
              (clauseBlocks hℓ c₀), liftClauseWith hℓ k c₀ α = cl := ⟨c₀, hc₀, α, hα_mem, hcl_eq⟩
          simp only [hex, ↓reduceDIte]
          let c_wit := Classical.choose hex
          have hc_spec := Classical.choose_spec hex
          obtain ⟨α', _, hcl_eq'⟩ := hc_spec.2
          rw [← hcl_eq'] at hcl_ev
          exact ⟨hc_spec.1, ((liftClauseWith_eval_false_iff hℓ c_wit α' x y).mp hcl_ev).2⟩
      | add a b =>
          dsimp only
          rcases hstep_spec with ⟨ha, hb, htr⟩
          refine ⟨⟨by omega, by rw [hlen]; omega⟩, ⟨by omega, by rw [hlen]; omega⟩, fun x y hmem => ?_⟩
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff, htr] at hhold
          have hnot : ¬ ((trace.getD a (.zero _)).eval (packIndAssign x y) = true ∧
              (trace.getD b (.zero _)).eval (packIndAssign x y) = true) := by
            intro ⟨h1, h2⟩
            have h12 := CPLineq.add_sound h1 h2
            rw [h12] at hhold; cases hhold
          rcases not_and_or.mp hnot with hna | hnb
          · left; exact (h_node_mem a (by omega) x y).mpr (Bool.eq_false_iff.mpr hna)
          · right; exact (h_node_mem b (by omega) x y).mpr (Bool.eq_false_iff.mpr hnb)
      | scale c a =>
          dsimp only
          rcases hstep_spec with ⟨ha, htr⟩
          refine ⟨⟨by omega, by rw [hlen]; omega⟩, ⟨by omega, by rw [hlen]; omega⟩, fun x y hmem => ?_⟩
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff, htr] at hhold
          have hna : (trace.getD a (.zero _)).eval (packIndAssign x y) = false := by
            cases h1 : (trace.getD a (.zero _)).eval (packIndAssign x y) with
            | false => rfl
            | true => have hsc := CPLineq.scale_sound c h1; rw [hsc] at hhold; cases hhold
          left; exact (h_node_mem a (by omega) x y).mpr hna
      | div d a =>
          dsimp only
          rcases hstep_spec with ⟨hd, ha, hdiv, htr⟩
          refine ⟨⟨by omega, by rw [hlen]; omega⟩, ⟨by omega, by rw [hlen]; omega⟩, fun x y hmem => ?_⟩
          rw [MultiSimplex.mem_iff] at hmem
          have hhold := hmem _ List.mem_cons_self
          rw [lineqMultiConstraint_holds_iff, htr] at hhold
          have hna : (trace.getD a (.zero _)).eval (packIndAssign x y) = false := by
            cases h1 : (trace.getD a (.zero _)).eval (packIndAssign x y) with
            | false => rfl
            | true =>
                have hdv := CPLineq.div_sound hd hdiv h1
                rw [hdv] at hhold; cases hhold
          left; exact (h_node_mem a (by omega) x y).mpr hna

end MultiSimplex

/-! ## Section 2: Multi-Bob Cube Extraction and `BobCleanup` (Claims 19–20) -/

section BobCleanup

/-- Single Bob coordinate table type `Fin m → Bool`. -/
abbrev BobCoord (m : Nat) := Fin m → Bool

/-- Product box over all `N * ℓ` Bob coordinates `Fin N × Fin ℓ`. -/
abbrev BobBox (N ℓ m : Nat) := (Fin N × Fin ℓ) → Finset (BobCoord m)

/-- Membership of `y : Fin N × Fin ℓ → BobCoord m` in a `BobBox`. -/
def BobBox.mem {N ℓ m : Nat} (B : BobBox N ℓ m)
    (y : (Fin N × Fin ℓ) → BobCoord m) : Prop :=
  ∀ p, y p ∈ B p

private def insertSortedBy {α : Type} (score : α → Int) (x : α) : List α → List α
  | [] => [x]
  | a :: as => if score x ≤ score a then x :: a :: as else a :: insertSortedBy score x as

private def sortListBy {α : Type} (score : α → Int) : List α → List α
  | [] => []
  | a :: as => insertSortedBy score a (sortListBy score as)

private theorem mem_insertSortedBy {α : Type} (score : α → Int) (x y : α) (l : List α) :
    y ∈ insertSortedBy score x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedBy]
  | cons a as ih =>
      dsimp only [insertSortedBy]
      split_ifs
      · simp
      · simp [ih]; tauto

private theorem mem_sortListBy {α : Type} (score : α → Int) (x : α) (l : List α) :
    x ∈ sortListBy score l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortListBy]
  | cons a as ih => simp [sortListBy, mem_insertSortedBy, ih]

private theorem length_insertSortedBy {α : Type} (score : α → Int) (x : α) (l : List α) :
    (insertSortedBy score x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      dsimp only [insertSortedBy]
      split_ifs <;> simp [ih]

private theorem length_sortListBy {α : Type} (score : α → Int) (l : List α) :
    (sortListBy score l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sortListBy, length_insertSortedBy, ih]

private theorem nodup_insertSortedBy {α : Type} (score : α → Int) (x : α) {l : List α}
    (hx : x ∉ l) (hl : l.Nodup) : (insertSortedBy score x l).Nodup := by
  induction l with
  | nil => simp [insertSortedBy]
  | cons a as ih =>
      dsimp only [insertSortedBy]
      split_ifs
      · exact List.nodup_cons.mpr ⟨hx, hl⟩
      · refine List.nodup_cons.mpr ⟨?_, ih (fun h => hx (List.mem_cons_of_mem _ h))
            (List.nodup_cons.mp hl).2⟩
        intro hmem
        rcases (mem_insertSortedBy score x a as).mp hmem with rfl | hmem'
        · exact hx List.mem_cons_self
        · exact (List.nodup_cons.mp hl).1 hmem'

private theorem nodup_sortListBy {α : Type} (score : α → Int) {l : List α} (hl : l.Nodup) :
    (sortListBy score l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      dsimp only [sortListBy]
      have hpa := List.nodup_cons.mp hl
      exact nodup_insertSortedBy score a (by rw [mem_sortListBy]; exact hpa.1) (ih hpa.2)

private def isSortedBy {α : Type} (score : α → Int) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rs => score a ≤ score b ∧ isSortedBy score (b :: rs)

private theorem isSortedBy_insertSortedBy {α : Type} (score : α → Int) (x : α) :
    ∀ l : List α, isSortedBy score l → isSortedBy score (insertSortedBy score x l)
  | [], _ => trivial
  | [a], _ => by
      dsimp only [insertSortedBy]
      split_ifs with h
      · exact ⟨h, trivial⟩
      · dsimp only [insertSortedBy, isSortedBy]; exact ⟨by omega, trivial⟩
  | a :: b :: rs, hs => by
      have ih := isSortedBy_insertSortedBy score x (b :: rs) hs.2
      dsimp only [insertSortedBy]
      by_cases h1 : score x ≤ score a
      · have ht1 := eq_true h1; simp only [ht1, ↓reduceIte]; exact ⟨h1, hs⟩
      · have hf1 := eq_false h1; simp only [hf1, ↓reduceIte]
        dsimp only [insertSortedBy] at ih ⊢
        by_cases h2 : score x ≤ score b
        · have ht2 := eq_true h2; simp only [ht2, ↓reduceIte] at ih ⊢; exact ⟨by omega, ih⟩
        · have hf2 := eq_false h2; simp only [hf2, ↓reduceIte] at ih ⊢; exact ⟨hs.1, ih⟩

private theorem isSortedBy_sortListBy {α : Type} (score : α → Int) (l : List α) :
    isSortedBy score (sortListBy score l) := by
  induction l with
  | nil => trivial
  | cons a as ih => exact isSortedBy_insertSortedBy score a _ ih

private theorem isSortedBy_getElem_le {α : Type} (score : α → Int) :
    ∀ (l : List α), isSortedBy score l →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≤ j → score (l[i]'hi) ≤ score (l[j]'hj)
  | [], _, _, _, hi, _, _ => absurd hi (by simp)
  | [_], _, i, j, hi, hj, _ => by
      have hi0 : i = 0 := by simp at hi; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0; subst hj0; exact Int.le_refl _
  | a :: b :: rs, hs, 0, 0, _, _, _ => Int.le_refl _
  | a :: b :: rs, hs, 0, j + 1, _, hj, _ =>
      Int.le_trans hs.1 (isSortedBy_getElem_le score (b :: rs) hs.2 0 j (by simp)
        (Nat.lt_of_succ_lt_succ hj) (Nat.zero_le _))
  | a :: b :: rs, hs, i + 1, j + 1, hi, hj, hij =>
      isSortedBy_getElem_le score (b :: rs) hs.2 i j (Nat.lt_of_succ_lt_succ hi)
        (Nat.lt_of_succ_lt_succ hj) (Nat.le_of_succ_le_succ hij)

private theorem intSum_le_intSum_of_all {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x ≤ g x) : intSum xs f ≤ intSum xs g := by
  induction xs with
  | nil => rw [intSum_nil, intSum_nil]
  | cons x xs ih =>
      rw [intSum_cons, intSum_cons]
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- **GKMP Claim 19 (`multiConstraint_cube_or_err`):**
For any `BobBox B`, threshold `∑_p g p (y p) < thresh`, and size floor `s_err ≥ 1`, either `B`
contains a product sub-box `B' ⊆ B` inside the threshold with every `(B' p).card ≥ s_err`, or all
points of `B` inside the threshold are covered by `⋃ p, { y | y p ∈ E p }` with every
`(E p).card < s_err`. -/
theorem multiConstraint_cube_or_err {N ℓ m : Nat} (B : BobBox N ℓ m)
    (g : (Fin N × Fin ℓ) → BobCoord m → Int) (thresh : Int) (s_err : Nat) (hs : 1 ≤ s_err) :
    (∃ B' : BobBox N ℓ m, (∀ p, B' p ⊆ B p ∧ s_err ≤ (B' p).card) ∧
        ∀ y, BobBox.mem B' y → intSum (allBobs N ℓ) (fun p => g p (y p)) < thresh) ∨
    (∃ E : BobBox N ℓ m, (∀ p, E p ⊆ B p ∧ (E p).card ≤ s_err) ∧
        ∀ y, BobBox.mem B y → intSum (allBobs N ℓ) (fun p => g p (y p)) < thresh →
          ∃ p, y p ∈ E p) := by
  classical
  let sorted (p : Fin N × Fin ℓ) : List (BobCoord m) := sortListBy (g p) (B p).toList
  have hsorted_len : ∀ p, (sorted p).length = (B p).card := fun p => by
    dsimp only [sorted]; rw [length_sortListBy, Finset.length_toList]
  have hsorted_nd : ∀ p, (sorted p).Nodup := fun p =>
    nodup_sortListBy (g p) (Finset.nodup_toList _)
  have hsorted_mem : ∀ p u, u ∈ sorted p ↔ u ∈ B p := fun p u => by
    dsimp only [sorted]; rw [mem_sortListBy, Finset.mem_toList]
  by_cases hbig : ∀ p, s_err ≤ (B p).card
  · have hlt_idx : ∀ p, s_err - 1 < (sorted p).length := fun p => by
      rw [hsorted_len]; exact Nat.lt_of_lt_of_le (by omega) (hbig p)
    let topElt : (Fin N × Fin ℓ) → BobCoord m :=
      fun p => (sorted p).get ⟨s_err - 1, hlt_idx p⟩
    by_cases hok : intSum (allBobs N ℓ) (fun p => g p (topElt p)) < thresh
    · left
      let B' : BobBox N ℓ m := fun p => ((sorted p).take s_err).toFinset
      refine ⟨B', fun p => ?_, fun y hy => ?_⟩
      · refine ⟨fun u hu => ?_, ?_⟩
        · have hm := List.mem_of_mem_take (List.mem_toFinset.mp hu)
          exact (hsorted_mem p u).mp hm
        · rw [List.toFinset_card_of_nodup ((hsorted_nd p).sublist (List.take_sublist _ _)),
            List.length_take, hsorted_len, Nat.min_eq_left (hbig p)]
      · have hle : ∀ p ∈ allBobs N ℓ, g p (y p) ≤ g p (topElt p) := fun p _ => by
          have hym := List.mem_toFinset.mp (hy p)
          obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hym
          rw [List.getElem_take] at hget
          have hidx_len : idx < (sorted p).length := by
            rw [List.length_take, hsorted_len, Nat.min_eq_left (hbig p)] at hidx_lt
            rw [hsorted_len]; exact Nat.lt_of_lt_of_le hidx_lt (hbig p)
          have hidx_le : idx ≤ s_err - 1 := by
            rw [List.length_take, hsorted_len, Nat.min_eq_left (hbig p)] at hidx_lt; omega
          rw [← hget]
          exact isSortedBy_getElem_le (g p) (sorted p) (isSortedBy_sortListBy (g p) _)
            idx (s_err - 1) hidx_len (by rw [hsorted_len]; exact Nat.lt_of_lt_of_le (by omega) (hbig p)) hidx_le
        exact lt_of_le_of_lt (intSum_le_intSum_of_all hle) hok
    · right
      let E : BobBox N ℓ m := fun p => ((sorted p).take (s_err - 1)).toFinset
      refine ⟨E, fun p => ?_, fun y hy hy_sum => ?_⟩
      · refine ⟨fun u hu => (hsorted_mem p u).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu)), ?_⟩
        rw [List.toFinset_card_of_nodup ((hsorted_nd p).sublist (List.take_sublist _ _)),
          List.length_take]
        omega
      · by_contra hno
        push Not at hno
        have hge : ∀ p ∈ allBobs N ℓ, g p (topElt p) ≤ g p (y p) := fun p _ => by
          obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem ((hsorted_mem p (y p)).mpr (hy p))
          have hnot_take : y p ∉ (sorted p).take (s_err - 1) := fun ht =>
            hno p (List.mem_toFinset.mpr ht)
          have hge_idx : s_err - 1 ≤ idx := by
            by_contra hlt
            apply hnot_take
            refine List.mem_iff_getElem.mpr ⟨idx, ?_, ?_⟩
            · rw [List.length_take, hsorted_len]
              exact Nat.lt_min.mpr ⟨by omega, hidx_lt.trans_le (Nat.le_of_eq (hsorted_len p))⟩
            · rw [List.getElem_take]; exact hget
          rw [← hget]
          exact isSortedBy_getElem_le (g p) (sorted p) (isSortedBy_sortListBy (g p) _)
            (s_err - 1) idx (by rw [hsorted_len]; exact Nat.lt_of_lt_of_le (by omega) (hbig p))
            hidx_lt hge_idx
        have hsum_ge := intSum_le_intSum_of_all hge
        omega
  · right
    push Not at hbig
    obtain ⟨p₀, hp₀⟩ := hbig
    refine ⟨fun p => if p = p₀ then B p₀ else ∅, fun p => ?_, fun y hy _ => ?_⟩
    · dsimp only
      split_ifs with hp
      · subst hp; exact ⟨Finset.Subset.rfl, by omega⟩
      · exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
    · exact ⟨p₀, by simp [hy p₀]⟩

/-- Restrict a `BobBox B` by fixing coordinate bits `y_{i, j}(α i) = γ i j` for all `i ∈ I`. -/
def bobSubBox {N ℓ m : Nat} (B : BobBox N ℓ m) (I : Finset (Fin N))
    (α : XDom N m) (γ : Fin N → Fin ℓ → Bool) : BobBox N ℓ m :=
  fun p => if p.1 ∈ I then (B p).filter (fun f => f (α p.1) == γ p.1 p.2) else B p

/-- Empty-or-heavy predicate for a `MultiConstraint` on `(x, B)`: either no `y ∈ B` satisfies
`c.holds x y = true`, or `B` contains a product cube `B' ≤ B` inside `{ y | c.holds x y = true }`
with every `(B' p).card ≥ s_err`. -/
def BobEmptyOrHeavy {N ℓ m : Nat} (c : MultiConstraint N ℓ m) (x : XDom N m)
    (B : BobBox N ℓ m) (s_err : Nat) : Prop :=
  (¬ ∃ y, BobBox.mem B y ∧ c.holds x y = true) ∨
  (∃ B' : BobBox N ℓ m, (∀ p, B' p ⊆ B p ∧ s_err ≤ (B' p).card) ∧
    ∀ y, BobBox.mem B' y → c.holds x y = true)

private theorem bobCleanup_step {N ℓ m : Nat} (c : MultiConstraint N ℓ m) (B_init : BobBox N ℓ m)
    (s_err : Nat) (hs : 1 ≤ s_err)
    (t : Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m)
    (E_cur : BobBox N ℓ m) (_hE_sub : ∀ p, E_cur p ⊆ B_init p) :
    ∃ E_add : BobBox N ℓ m,
      (∀ p, E_add p ⊆ B_init p \ E_cur p ∧ (E_add p).card ≤ s_err) ∧
      BobEmptyOrHeavy c t.2.2.2
        (bobSubBox (fun p => B_init p \ (E_cur p ∪ E_add p)) t.1 t.2.1 t.2.2.1) s_err := by
  classical
  let B_rem : BobBox N ℓ m := fun p => B_init p \ E_cur p
  let B_sub := bobSubBox B_rem t.1 t.2.1 t.2.2.1
  rcases multiConstraint_cube_or_err B_sub c.fB (c.rhs - c.fA t.2.2.2) s_err hs with
    ⟨B', hB'1, hB'2⟩ | ⟨E, hE1, hE2⟩
  · refine ⟨fun _ => ∅, fun p => ⟨Finset.empty_subset _, Nat.zero_le _⟩, Or.inr ?_⟩
    refine ⟨B', fun p => ⟨?_, (hB'1 p).2⟩, fun y hy => ?_⟩
    · intro u hu
      have h0 := (hB'1 p).1 hu
      dsimp only [bobSubBox, B_sub, B_rem] at h0 ⊢
      split_ifs at h0 ⊢ with hi
      · rw [Finset.mem_filter] at h0 ⊢
        refine ⟨?_, h0.2⟩
        rw [Finset.union_empty]
        exact h0.1
      · rw [Finset.union_empty]; exact h0
    · dsimp only [MultiConstraint.holds]
      rw [decide_eq_true_eq]
      have hlt := hB'2 y hy
      omega
  · refine ⟨E, fun p => ⟨?_, (hE1 p).2⟩, Or.inl ?_⟩
    · intro u hu
      have h0 := (hE1 p).1 hu
      dsimp only [bobSubBox, B_sub, B_rem] at h0
      split_ifs at h0 with hi
      · exact (Finset.mem_filter.mp h0).1
      · exact h0
    · rintro ⟨y, hy_mem, hy_holds⟩
      have hy_sub : BobBox.mem B_sub y := fun p => by
        have hp := hy_mem p
        dsimp only [bobSubBox] at hp
        dsimp only [bobSubBox, B_sub, B_rem]
        split_ifs at hp ⊢ with hi
        · rw [Finset.mem_filter] at hp ⊢
          have hsdiff := Finset.mem_sdiff.mp hp.1
          refine ⟨Finset.mem_sdiff.mpr ⟨hsdiff.1, fun hc => hsdiff.2 (Finset.mem_union_left _ hc)⟩,
            hp.2⟩
        · have hsdiff := Finset.mem_sdiff.mp hp
          exact Finset.mem_sdiff.mpr ⟨hsdiff.1, fun hc => hsdiff.2 (Finset.mem_union_left _ hc)⟩
      dsimp only [MultiConstraint.holds] at hy_holds
      rw [decide_eq_true_eq] at hy_holds
      obtain ⟨p, hpE⟩ := hE2 y hy_sub (by omega)
      have hp_new := hy_mem p
      dsimp only [bobSubBox] at hp_new
      split_ifs at hp_new with hi
      · have hs1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp_new).1
        exact hs1.2 (Finset.mem_union_right _ hpE)
      · have hs1 := Finset.mem_sdiff.mp hp_new
        exact hs1.2 (Finset.mem_union_right _ hpE)

private lemma bobSubBox_mono_sdiff {N ℓ m : Nat} (B_init E₁ E₂ : BobBox N ℓ m)
    (hsub : ∀ p, E₁ p ⊆ E₂ p) (I : Finset (Fin N)) (α : XDom N m) (γ : Fin N → Fin ℓ → Bool)
    {y : (Fin N × Fin ℓ) → BobCoord m}
    (hy : BobBox.mem (bobSubBox (fun p => B_init p \ E₂ p) I α γ) y) :
    BobBox.mem (bobSubBox (fun p => B_init p \ E₁ p) I α γ) y := by
  intro p
  have hp := hy p
  dsimp only [bobSubBox] at hp ⊢
  split_ifs at hp ⊢ with hi
  · rw [Finset.mem_filter] at hp ⊢
    have hs1 := Finset.mem_sdiff.mp hp.1
    exact ⟨Finset.mem_sdiff.mpr ⟨hs1.1, fun hc => hs1.2 (hsub p hc)⟩, hp.2⟩
  · have hs1 := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hs1.1, fun hc => hs1.2 (hsub p hc)⟩

private theorem bobCleanup_aux {N ℓ m : Nat} (c : MultiConstraint N ℓ m) (B_init : BobBox N ℓ m)
    (s_err : Nat) (hs : 1 ≤ s_err) :
    ∀ (rem : Nat)
      (done : Finset (Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m))
      (E_cur : BobBox N ℓ m),
      Fintype.card (Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m) -
        done.card ≤ rem →
      (∀ p, E_cur p ⊆ B_init p ∧ (E_cur p).card ≤ done.card * s_err) →
      (∀ t ∈ done, ¬ ∃ y,
        BobBox.mem (bobSubBox (fun p => B_init p \ E_cur p) t.1 t.2.1 t.2.2.1) y ∧
        c.holds t.2.2.2 y = true) →
      ∃ E : BobBox N ℓ m,
        (∀ p, E p ⊆ B_init p ∧
          (E p).card ≤ Fintype.card
            (Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m) * s_err) ∧
        (∀ I α γ x, BobEmptyOrHeavy c x
          (bobSubBox (fun p => B_init p \ E p) I α γ) s_err)
  | 0, done, E_cur, hrem, hE, hdone => by
      refine ⟨E_cur, fun p => ⟨(hE p).1, le_trans (hE p).2
        (Nat.mul_le_mul_right s_err (Finset.card_le_univ done))⟩, fun I α γ x => ?_⟩
      have hcard : done.card =
          Fintype.card (Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m) := by
        have hle := Finset.card_le_univ done
        omega
      have huniv : done = Finset.univ := Finset.eq_univ_of_card done hcard
      have hmem : (I, α, γ, x) ∈ done := by rw [huniv]; exact Finset.mem_univ _
      exact Or.inl (hdone _ hmem)
  | rem + 1, done, E_cur, hrem, hE, hdone => by
      classical
      by_cases hall : ∀ t : Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m,
          BobEmptyOrHeavy c t.2.2.2
            (bobSubBox (fun p => B_init p \ E_cur p) t.1 t.2.1 t.2.2.1) s_err
      · exact ⟨E_cur, fun p => ⟨(hE p).1, le_trans (hE p).2
          (Nat.mul_le_mul_right s_err (Finset.card_le_univ done))⟩,
          fun I α γ x => hall (I, α, γ, x)⟩
      · push Not at hall
        obtain ⟨t, ht_bad⟩ := hall
        have ht_not : t ∉ done := fun hmem => ht_bad (Or.inl (hdone t hmem))
        let B_rem : BobBox N ℓ m := fun p => B_init p \ E_cur p
        let B_sub := bobSubBox B_rem t.1 t.2.1 t.2.2.1
        rcases multiConstraint_cube_or_err B_sub c.fB (c.rhs - c.fA t.2.2.2) s_err hs with
          ⟨B', hB'1, hB'2⟩ | ⟨E_add, hadd1, hadd2⟩
        · exfalso
          apply ht_bad
          refine Or.inr ⟨B', hB'1, fun y hy => ?_⟩
          dsimp only [MultiConstraint.holds]
          rw [decide_eq_true_eq]
          have hlt := hB'2 y hy
          omega
        · let E_next : BobBox N ℓ m := fun p => E_cur p ∪ E_add p
          let done' := insert t done
          have hcard' : done'.card = done.card + 1 := Finset.card_insert_of_notMem ht_not
          have hadd_sub : ∀ p, E_add p ⊆ B_init p := fun p u hu => by
            have h0 := (hadd1 p).1 hu
            dsimp only [bobSubBox, B_sub, B_rem] at h0
            split_ifs at h0 with hi
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h0).1).1
            · exact (Finset.mem_sdiff.mp h0).1
          refine bobCleanup_aux c B_init s_err hs rem done' E_next (by rw [hcard']; omega)
            (fun p => ⟨Finset.union_subset (hE p).1 (hadd_sub p), ?_⟩) (fun t' ht' => ?_)
          · calc (E_next p).card ≤ (E_cur p).card + (E_add p).card := Finset.card_union_le _ _
              _ ≤ done.card * s_err + s_err := Nat.add_le_add (hE p).2 (hadd1 p).2
              _ = done'.card * s_err := by rw [hcard', Nat.add_one_mul]
          · rcases Finset.mem_insert.mp ht' with ht_eq | ht_old
            · rw [ht_eq]
              rintro ⟨y, hy_mem, hy_holds⟩
              have hy_sub : BobBox.mem B_sub y :=
                bobSubBox_mono_sdiff B_init E_cur E_next (fun p => Finset.subset_union_left)
                  t.1 t.2.1 t.2.2.1 hy_mem
              dsimp only [MultiConstraint.holds] at hy_holds
              rw [decide_eq_true_eq] at hy_holds
              obtain ⟨p, hpE⟩ := hadd2 y hy_sub (by omega)
              have hp_mem := hy_mem p
              dsimp only [bobSubBox] at hp_mem
              split_ifs at hp_mem with hi
              · have hs1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp_mem).1
                exact hs1.2 (Finset.mem_union_right _ hpE)
              · have hs1 := Finset.mem_sdiff.mp hp_mem
                exact hs1.2 (Finset.mem_union_right _ hpE)
            · rintro ⟨y, hy_mem, hy_holds⟩
              exact hdone t' ht_old ⟨y,
                bobSubBox_mono_sdiff B_init E_cur E_next (fun p => Finset.subset_union_left)
                  t'.1 t'.2.1 t'.2.2.1 hy_mem, hy_holds⟩

/-- **GKMP Claim 20 (`bobCleanup_exists`):**
Given a `MultiConstraint c`, an initial `BobBox B_init`, and `s_err ≥ 1`, there exists an error
sub-box `E ≤ B_init` with `(E p).card ≤ (2 * m) ^ (2 * N * ℓ) * s_err` for every `p` (when
`1 ≤ m` and `1 ≤ ℓ`), such that for every `(I, α, γ, x)` the restriction `B_init \ E` on
`bobSubBox` is `BobEmptyOrHeavy`. -/
theorem bobCleanup_exists {N ℓ m : Nat} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (c : MultiConstraint N ℓ m) (B_init : BobBox N ℓ m) (s_err : Nat) (hs : 1 ≤ s_err) :
    ∃ E : BobBox N ℓ m,
      (∀ p, E p ⊆ B_init p ∧ (E p).card ≤ (2 * m) ^ (2 * N * ℓ) * s_err) ∧
      (∀ I : Finset (Fin N), ∀ α : XDom N m, ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N m,
        BobEmptyOrHeavy c x (bobSubBox (fun p => B_init p \ E p) I α γ) s_err) := by
  let T := Finset (Fin N) × XDom N m × (Fin N → Fin ℓ → Bool) × XDom N m
  obtain ⟨E, hE1, hE2⟩ := bobCleanup_aux c B_init s_err hs (Fintype.card T) ∅ (fun _ => ∅)
    (Nat.sub_le _ _) (fun p => ⟨Finset.empty_subset _, by simp⟩) (fun _ h => absurd h (by simp))
  have hT_le : Fintype.card T ≤ (2 * m) ^ (2 * N * ℓ) := by
    dsimp only [T]
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    have hpow0 : 2 ^ N * (m ^ N * ((2 ^ ℓ) ^ N * m ^ N)) =
        2 ^ (N + N * ℓ) * m ^ (N + N) := by
      rw [← Nat.pow_mul 2 ℓ N, Nat.mul_comm ℓ N, Nat.pow_add, Nat.pow_add]
      ring
    have hpow2 : 2 ^ (N + N * ℓ) * m ^ (N + N) ≤ 2 ^ (2 * N * ℓ) * m ^ (2 * N * ℓ) := by
      have h1 : N + N * ℓ ≤ 2 * N * ℓ := by nlinarith
      have h2 : N + N ≤ 2 * N * ℓ := by nlinarith
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h1)
        (Nat.pow_le_pow_right hm h2)
    rw [hpow0]
    calc 2 ^ (N + N * ℓ) * m ^ (N + N) ≤ 2 ^ (2 * N * ℓ) * m ^ (2 * N * ℓ) := hpow2
      _ = (2 * m) ^ (2 * N * ℓ) := by rw [Nat.mul_pow]
  refine ⟨E, fun p => ⟨(hE1 p).1, le_trans (hE1 p).2 (Nat.mul_le_mul_right s_err hT_le)⟩, hE2⟩

end BobCleanup

/-! ## Section 3: `ρ`-Structured Projection (`Lemma 9`) and `SimplexLemma` -/

section SimplexLemma

private theorem sub_filter_length_le {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ {S A : List α}, S.Nodup → (∀ x ∈ S, x ∈ A) → (S.filter p).length ≤ (A.filter p).length := by
  intro S A hSnd hsub
  exact list_nodup_len_le_of_sub (S.filter p) (A.filter p) (hSnd.filter p)
    (fun x hx => List.mem_filter.mpr ⟨hsub x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)

/-- Quarter-subset halving invariance for `MDense`: if `A` is `(4 * M)`-dense on `J` and
duplicate-free subset `S ⊆ A` satisfies `A.length ≤ 4 * S.length`, then `S` is `M`-dense on `J`. -/
theorem mdense_of_quarter_subset {N m M : Nat} {A S : List (XDom N m)} {J : List (Fin N)}
    (hSnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ A) (hbig : A.length ≤ 4 * S.length)
    (hMd : MDense A J (4 * M)) : MDense S J M := by
  intro K hKne hKnd hKsub β
  have h1 := hMd K hKne hKnd hKsub β
  have h2 := sub_filter_length_le (xAgree K β) hSnd hsub
  have hk1 : 1 ≤ K.length := List.length_pos_of_ne_nil hKne
  have h4k : 4 ≤ 4 ^ (4 * K.length) := by
    calc 4 = 4 ^ 1 := (Nat.pow_one 4).symm
      _ ≤ 4 ^ (4 * K.length) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : (S.filter (xAgree K β)).length * M ^ (4 * K.length) * 4 ≤
      (A.filter (xAgree K β)).length * (4 * M) ^ (4 * K.length) := by
    rw [Nat.mul_pow]
    calc (S.filter (xAgree K β)).length * M ^ (4 * K.length) * 4
        ≤ (A.filter (xAgree K β)).length * M ^ (4 * K.length) * 4 ^ (4 * K.length) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h4k
      _ = (A.filter (xAgree K β)).length * (4 ^ (4 * K.length) * M ^ (4 * K.length)) := by ac_rfl
  have h4s : (S.filter (xAgree K β)).length * M ^ (4 * K.length) * 4 ≤ 4 * S.length :=
    le_trans hmul (le_trans h1 hbig)
  omega

private theorem card_finset_fixed_bits {m : Nat} :
    ∀ (S : Finset (Fin m)) (b : Fin m → Bool),
      (Finset.univ.filter fun g : BobCoord m => ∀ q ∈ S, g q = b q).card * 2 ^ S.card = 2 ^ m := by
  classical
  intro S b
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Finset.card_empty, Nat.pow_zero, Nat.mul_one]
  | @insert q₀ S hq₀ ih =>
      let P : Finset (BobCoord m) := Finset.univ.filter fun g => ∀ q ∈ S, g q = b q
      let P₀ : Finset (BobCoord m) := P.filter fun g => g q₀ = b q₀
      let P₁ : Finset (BobCoord m) := P.filter fun g => g q₀ ≠ b q₀
      have hP_split : P₀.card + P₁.card = P.card := by
        simpa [P₀, P₁] using Finset.card_filter_add_card_filter_not (s := P) (p := fun g => g q₀ = b q₀)
      let flip : BobCoord m → BobCoord m := fun g q => if q = q₀ then !(g q₀) else g q
      have hflip_inv : ∀ g, flip (flip g) = g := fun g => by
        funext q
        dsimp only [flip]
        by_cases h : q = q₀
        · subst h; simp
        · simp [h]
      have hbij : P₀.card = P₁.card := by
        refine Finset.card_bij (fun g _ => flip g) ?_ ?_ ?_
        · intro g hg
          rw [Finset.mem_filter] at hg ⊢
          rcases hg with ⟨hgP, hgq⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => ?_⟩, ?_⟩
          · have hne : q ≠ q₀ := fun h => hq₀ (h ▸ hq)
            dsimp only [flip]; simp [hne, (Finset.mem_filter.mp hgP).2 q hq]
          · dsimp only [flip]; simp [hgq]
        · intro g₁ _ g₂ _ h
          have hh := congrArg flip h
          rwa [hflip_inv, hflip_inv] at hh
        · intro g₁ hg₁
          refine ⟨flip g₁, ?_, hflip_inv g₁⟩
          rw [Finset.mem_filter] at hg₁ ⊢
          rcases hg₁ with ⟨hgP, hgq⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => ?_⟩, ?_⟩
          · have hne : q ≠ q₀ := fun h => hq₀ (h ▸ hq)
            dsimp only [flip]; simp [hne, (Finset.mem_filter.mp hgP).2 q hq]
          · dsimp only [flip]; simp only [↓reduceIte]
            cases hb : b q₀ <;> cases hg : g₁ q₀ <;> simp_all
      have hP₀_eq : Finset.univ.filter (fun g : BobCoord m => ∀ q ∈ insert q₀ S, g q = b q) = P₀ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P₀, P]
        constructor
        · intro h; exact ⟨fun q hq => h q (Or.inr hq), h q₀ (Or.inl rfl)⟩
        · rintro ⟨hS, hq⟩ q (rfl | hqS)
          · exact hq
          · exact hS q hqS
      rw [hP₀_eq, Finset.card_insert_of_notMem hq₀, Nat.pow_succ', ← Nat.mul_assoc,
        show P₀.card * 2 = P.card by omega]
      exact ih

/-- **GKMP Lemma 9 (`rhoStructured_exists_good_x`):**
Every `ρ`-structured multi-party box `X × B` admits a witness `x* ∈ X` such that `{x*} × B`
covers all outer assignments consistent with `(I, γ)`. -/
theorem rhoStructured_exists_good_x {N ℓ m M η : Nat}
    (X : List (XDom N m)) (hXne : X ≠ []) (hXnd : X.Nodup)
    (I : List (Fin N)) (α : XDom N m) (γ : Fin N → Fin ℓ → Bool) (B : BobBox N ℓ m)
    (hX_fix : ∀ x ∈ X, ∀ i ∈ I, x i = α i)
    (hMd : MDense X ((List.finRange N).filter (· ∉ I)) M)
    (hY_fix : ∀ i ∈ I, ∀ j : Fin ℓ, ∀ f ∈ B (i, j), f (α i) = γ i j)
    (hY_big : ∀ p : Fin N × Fin ℓ, 2 ^ (m - η) ≤ (B p).card)
    (hM1 : 1 ≤ M) (hη : η ≤ m) (hcap : N * ℓ * η < M ^ 4) :
    ∃ x ∈ X, ∀ z : Fin N → Fin ℓ → Bool, (∀ i ∈ I, ∀ j : Fin ℓ, z i j = γ i j) →
      ∃ y, BobBox.mem B y ∧ ∀ (i : Fin N) (j : Fin ℓ), y (i, j) (x i) = z i j := by
  classical
  let badCoords (p : Fin N × Fin ℓ) : Finset (Fin m) :=
    Finset.univ.filter fun q =>
      (¬ ∃ f ∈ B p, f q = false) ∨ (¬ ∃ f ∈ B p, f q = true)
  have hbad_card : ∀ i ∉ I, ∀ j : Fin ℓ, (badCoords (i, j)).card ≤ η := by
    intro i hi j
    let bval : Fin m → Bool := fun q => if ∃ f ∈ B (i, j), f q = true then true else false
    have hconst : ∀ q ∈ badCoords (i, j), ∀ f ∈ B (i, j), f q = bval q := by
      intro q hq f hf
      have hqb := (Finset.mem_filter.mp hq).2
      dsimp only [bval]
      rcases hqb with hnf | hnt
      · have hft : f q = true := Bool.eq_true_of_not_eq_false (fun hc => hnf ⟨f, hf, hc⟩)
        have hex : ∃ f' ∈ B (i, j), f' q = true := ⟨f, hf, hft⟩
        simp [hex, hft]
      · have hff : f q = false := Bool.eq_false_iff.mpr (fun hc => hnt ⟨f, hf, hc⟩)
        simp [hnt, hff]
    let Tset := Finset.univ.filter fun g : BobCoord m => ∀ q ∈ badCoords (i, j), g q = bval q
    have hsub : B (i, j) ⊆ Tset := fun f hf =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hconst q hq f hf⟩
    have hcard_mul := card_finset_fixed_bits (badCoords (i, j)) bval
    have hle1 : (B (i, j)).card ≤ Tset.card := Finset.card_le_card hsub
    have hbig_ij := hY_big (i, j)
    have hle2 : 2 ^ (m - η) * 2 ^ (badCoords (i, j)).card ≤ 2 ^ m := by
      calc 2 ^ (m - η) * 2 ^ (badCoords (i, j)).card
          ≤ (B (i, j)).card * 2 ^ (badCoords (i, j)).card := Nat.mul_le_mul_right _ hbig_ij
        _ ≤ Tset.card * 2 ^ (badCoords (i, j)).card := Nat.mul_le_mul_right _ hle1
        _ = 2 ^ m := hcard_mul
    rw [← Nat.pow_add] at hle2
    have hexp : m - η + (badCoords (i, j)).card ≤ m := (Nat.pow_le_pow_iff_right (by omega)).mp hle2
    omega
  let isBadX : XDom N m → Bool := fun x =>
    (allBobs N ℓ).any fun p => decide (p.1 ∉ I ∧ x p.1 ∈ badCoords p)
  have hbadX_bound : (X.filter isBadX).length * M ^ 4 ≤ N * ℓ * η * X.length := by
    let freeBobs := (allBobs N ℓ).filter fun p => decide (p.1 ∉ I)
    have hcov : ∀ x ∈ X.filter isBadX, ∃ p ∈ freeBobs, x p.1 ∈ badCoords p := by
      intro x hx
      rw [List.mem_filter] at hx
      dsimp only [isBadX] at hx
      obtain ⟨p, hp, hdec⟩ := List.any_eq_true.mp hx.2
      obtain ⟨hp1, hp2⟩ := of_decide_eq_true hdec
      exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hp1⟩, hp2⟩
    have hsum_le : (X.filter isBadX).length * M ^ 4 ≤
        (freeBobs.map fun p => ((badCoords p).toList.map fun q =>
          (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum).sum := by
      have hflat : ∀ x ∈ X.filter isBadX,
          ∃ q ∈ freeBobs.flatMap (fun p => (badCoords p).toList.map fun q => (p, q)),
            x q.1.1 = q.2 := by
        intro x hx
        obtain ⟨p, hp, hqp⟩ := hcov x hx
        exact ⟨(p, x p.1), List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr
          ⟨x p.1, Finset.mem_toList.mpr hqp, rfl⟩⟩, rfl⟩
      have hlen_sub : (X.filter isBadX).length ≤
          ((freeBobs.flatMap fun p => (badCoords p).toList.map fun q => (p, q)).map fun pq =>
            (X.filter (xAgree [pq.1.1] (fun _ => pq.2))).length).sum := by
        let targets := freeBobs.flatMap fun p => (badCoords p).toList.map fun q => (p, q)
        have hmem_t : ∀ x ∈ X.filter isBadX,
            x ∈ targets.flatMap fun pq => X.filter (xAgree [pq.1.1] (fun _ => pq.2)) := by
          intro x hx
          obtain ⟨pq, hpq, heq⟩ := hflat x hx
          refine List.mem_flatMap.mpr ⟨pq, hpq, List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, ?_⟩⟩
          simp [xAgree, heq]
        have h1 := list_nodup_len_le_of_sub (X.filter isBadX)
          (targets.flatMap fun pq => X.filter (xAgree [pq.1.1] (fun _ => pq.2)))
          (hXnd.filter isBadX) hmem_t
        rwa [List.length_flatMap] at h1
      have hsum_mul : ((freeBobs.flatMap fun p => (badCoords p).toList.map fun q => (p, q)).map
          fun pq => (X.filter (xAgree [pq.1.1] (fun _ => pq.2))).length).sum * M ^ 4 =
          (freeBobs.map fun p => ((badCoords p).toList.map fun q =>
            (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum).sum := by
        clear * -
        induction freeBobs with
        | nil => simp
        | cons p ps ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, Nat.add_mul,
              List.map_cons, List.sum_cons, ih]
            congr 1
            induction (badCoords p).toList with
            | nil => simp
            | cons q qs ihq =>
                simp only [List.map_cons, List.sum_cons, Nat.add_mul, ihq]
      rw [← hsum_mul]
      exact Nat.mul_le_mul_right _ hlen_sub
    have heach : (freeBobs.map fun p => ((badCoords p).toList.map fun q =>
        (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum).sum ≤
        freeBobs.length * (η * X.length) := by
      have hfb : ∀ p ∈ freeBobs, ((badCoords p).toList.map fun q =>
          (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum ≤ η * X.length := by
        intro p hp
        have hpI : p.1 ∉ I := of_decide_eq_true (List.mem_filter.mp hp).2
        have hdense_p : ∀ q, (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4 ≤ X.length := by
          intro q
          simpa using hMd [p.1] (by simp) (by simp)
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv
                            exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hpI⟩)
            (fun _ => q)
        have hcard_p : (badCoords p).toList.length ≤ η := by
          rw [Finset.length_toList]; exact hbad_card p.1 hpI p.2
        clear * - hdense_p hcard_p
        have hgen : ∀ (qs : List (Fin m)),
            (qs.map fun q => (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum ≤
              qs.length * X.length := by
          intro qs
          induction qs with
          | nil => simp
          | cons q qs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
              have := hdense_p q; omega
        exact le_trans (hgen _) (Nat.mul_le_mul_right _ hcard_p)
      have hgen_fb : ∀ xs : List (Fin N × Fin ℓ),
          (∀ p ∈ xs, ((badCoords p).toList.map fun q =>
            (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum ≤ η * X.length) →
          (xs.map fun p => ((badCoords p).toList.map fun q =>
            (X.filter (xAgree [p.1] (fun _ => q))).length * M ^ 4).sum).sum ≤
            xs.length * (η * X.length) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
            have h1 := hxs p List.mem_cons_self
            have h2 := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
            omega
      exact hgen_fb freeBobs hfb
    have hfb_len : freeBobs.length ≤ N * ℓ := by
      have hsub_len : freeBobs.length ≤ (allBobs N ℓ).length := List.length_filter_le _ _
      have hall_len : (allBobs N ℓ).length = N * ℓ := by
        dsimp only [allBobs]
        rw [List.length_flatMap]
        have hmap_const : ((List.finRange N).map fun i : Fin N =>
            ((List.finRange ℓ).map fun j : Fin ℓ => (i, j)).length).sum =
            (List.finRange N).length * ℓ := by
          have hgen : ∀ xs : List (Fin N), (xs.map fun i : Fin N =>
              ((List.finRange ℓ).map fun j : Fin ℓ => (i, j)).length).sum = xs.length * ℓ := by
            intro xs
            induction xs with
            | nil => simp
            | cons _ _ ih => simp [List.length_finRange, Nat.add_one_mul]; omega
          exact hgen _
        rw [hmap_const, List.length_finRange]
      omega
    calc (X.filter isBadX).length * M ^ 4
        ≤ freeBobs.length * (η * X.length) := le_trans hsum_le heach
      _ ≤ (N * ℓ) * (η * X.length) := Nat.mul_le_mul_right _ hfb_len
      _ = N * ℓ * η * X.length := by ac_rfl
  have hX_pos : 0 < X.length := List.length_pos_of_ne_nil hXne
  have hM4_pos : 0 < M ^ 4 := Nat.pow_pos hM1
  have hlt : (X.filter isBadX).length < X.length := by
    have hlt_mul : (X.filter isBadX).length * M ^ 4 < X.length * M ^ 4 := by
      calc (X.filter isBadX).length * M ^ 4 ≤ N * ℓ * η * X.length := hbadX_bound
        _ < M ^ 4 * X.length := Nat.mul_lt_mul_of_pos_right hcap hX_pos
        _ = X.length * M ^ 4 := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hex_good : ∃ x ∈ X, isBadX x = false := by
    by_contra hnone
    push Not at hnone
    have hall_bad : X.filter isBadX = X :=
      List.filter_eq_self.mpr fun x hx => Bool.eq_true_of_not_eq_false (hnone x hx)
    rw [hall_bad] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨x, hx_mem, hx_good⟩ := hex_good
  refine ⟨x, hx_mem, fun z hz => ?_⟩
  have hcoord : ∀ p : Fin N × Fin ℓ, ∃ f ∈ B p, f (x p.1) = z p.1 p.2 := by
    intro p
    by_cases hpI : p.1 ∈ I
    · have hpos : 0 < (B p).card := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (hY_big p)
      obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
      refine ⟨f, hf, ?_⟩
      rw [hX_fix x hx_mem p.1 hpI, hY_fix p.1 hpI p.2 f hf, hz p.1 hpI p.2]
    · have hnot : ¬ (p.1 ∉ I ∧ x p.1 ∈ badCoords p) := by
        intro hbad
        have htrue : isBadX x = true := by
          dsimp only [isBadX]
          exact List.any_eq_true.mpr ⟨p, mem_allBobs p, decide_eq_true hbad⟩
        rw [hx_good] at htrue; cases htrue
      have hnot_bad : x p.1 ∉ badCoords p := fun hb => hnot ⟨hpI, hb⟩
      have hnb := mt (fun hcond => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩) hnot_bad
      rw [not_or, not_not, not_not] at hnb
      cases hzb : z p.1 p.2
      · exact hnb.1
      · exact hnb.2
  exact ⟨fun p => Classical.choose (hcoord p), fun p => (Classical.choose_spec (hcoord p)).1,
    fun i j => (Classical.choose_spec (hcoord (i, j))).2⟩

/-- A `ρ`-structured multi-party pair `(R_inner, R_outer)` witnessing an inner product box
`X_inner × Y_inner` and outer product box `X_outer × Y_outer` sharing fixed block assignment
`(I, α, γ)`. -/
structure StructBox (N ℓ m : Nat) where
  X_outer : List (XDom N m)
  X_inner : List (XDom N m)
  I : List (Fin N)
  α : XDom N m
  γ : Fin N → Fin ℓ → Bool
  Y_outer : BobBox N ℓ m
  Y_inner : BobBox N ℓ m

/-- Structural invariant for a `StructBox`: both inner and outer boxes are valid, `M`-dense
on `[N] \ I`, and agree with `(I, α, γ)` while `Y_inner` has size at least `2 ^ (m - η)`. -/
def StructBox.Valid {N ℓ m : Nat} (R : StructBox N ℓ m) (M η q_max : Nat) : Prop :=
  R.I.Nodup ∧ R.I.length ≤ q_max ∧
  R.X_inner ≠ [] ∧ R.X_inner.Nodup ∧ R.X_outer.Nodup ∧
  (∀ x ∈ R.X_inner, x ∈ R.X_outer) ∧
  MDense R.X_inner ((List.finRange N).filter (· ∉ R.I)) M ∧
  MDense R.X_outer ((List.finRange N).filter (· ∉ R.I)) M ∧
  (∀ x ∈ R.X_outer, ∀ i ∈ R.I, x i = R.α i) ∧
  (∀ i ∈ R.I, ∀ j : Fin ℓ, ∀ f ∈ R.Y_outer (i, j), f (R.α i) = R.γ i j) ∧
  (∀ p, R.Y_inner p ⊆ R.Y_outer p ∧ 2 ^ (m - η) ≤ (R.Y_inner p).card)

/-- Enumerate canonical Boolean block assignments `Fin N → Fin ℓ → Bool` over all pairs
`(i, j) ∈ I × Fin ℓ`, defaulted to `false` outside `I`. -/
def allPairBools {N ℓ : Nat} : List (Fin N × Fin ℓ) → List (Fin N → Fin ℓ → Bool)
  | [] => [fun _ _ => false]
  | p :: ps =>
      (allPairBools ps).flatMap fun γ =>
        [false, true].map fun b i j => if i = p.1 ∧ j = p.2 then b else γ i j

private theorem allPairBools_covers {N ℓ : Nat} :
    ∀ (ps : List (Fin N × Fin ℓ)) (f : Fin N → Fin ℓ → Bool),
      ∃ γ ∈ allPairBools ps, ∀ p ∈ ps, γ p.1 p.2 = f p.1 p.2
  | [], _ => ⟨fun _ _ => false, List.mem_singleton.mpr rfl, fun _ h => absurd h (by simp)⟩
  | p :: ps, f => by
      obtain ⟨γ, hγ, heq⟩ := allPairBools_covers ps f
      refine ⟨fun i j => if i = p.1 ∧ j = p.2 then f p.1 p.2 else γ i j, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨γ, hγ, List.mem_map.mpr ⟨f p.1 p.2, by simp, rfl⟩⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqs
        · simp
        · by_cases hqp : q = p
          · subst hqp; simp
          · have hneq : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1 h2)
            simp [hneq, heq q hqs]

/-- Enumerate canonical `γ : Fin N → Fin ℓ → Bool` for all `(i, j)` with `i ∈ I`. -/
def allBlockBools {N : Nat} (I : List (Fin N)) (ℓ : Nat) : List (Fin N → Fin ℓ → Bool) :=
  allPairBools (I.flatMap fun i => (List.finRange ℓ).map fun j => (i, j))

private theorem allBlockBools_covers {N ℓ : Nat} (I : List (Fin N)) (f : Fin N → Fin ℓ → Bool) :
    ∃ γ ∈ allBlockBools I ℓ, ∀ i ∈ I, ∀ j : Fin ℓ, γ i j = f i j := by
  obtain ⟨γ, hγ, heq⟩ := allPairBools_covers
    (I.flatMap fun i => (List.finRange ℓ).map fun j => (i, j)) f
  exact ⟨γ, hγ, fun i hi j =>
    heq (i, j) (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)⟩

private theorem list_nodup_fixed_card_le {N m : Nat} {A : List (XDom N m)} {I : List (Fin N)}
    {α : XDom N m} (hAnd : A.Nodup) (hInd : I.Nodup)
    (hfix : ∀ x ∈ A, ∀ i ∈ I, x i = α i) :
    A.length * m ^ I.length ≤ m ^ N := by
  classical
  let Free := { i : Fin N // i ∉ I }
  let injFn : XDom N m → (Free → Fin m) := fun x i => x i.1
  have hinj : Set.InjOn injFn (A.toFinset : Set (XDom N m)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    funext i
    by_cases hi : i ∈ I
    · rw [hfix x₁ (List.mem_toFinset.mp hx₁) i hi, hfix x₂ (List.mem_toFinset.mp hx₂) i hi]
    · exact congrFun heq ⟨i, hi⟩
  have hle : A.toFinset.card ≤ (Finset.univ : Finset (Free → Fin m)).card :=
    Finset.card_le_card_of_injOn injFn (fun _ _ => Finset.mem_univ _) hinj
  rw [List.toFinset_card_of_nodup hAnd, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
  have hfree : Fintype.card Free + I.length = N := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hIc : Fintype.card { x : Fin N // x ∈ I } = I.length := by
      rw [Fintype.card_subtype]
      have heq : Finset.univ.filter (· ∈ I) = I.toFinset := by ext i; simp
      rw [heq, List.toFinset_card_of_nodup hInd]
    have hIle : I.length ≤ N := by
      rw [← hIc]; simpa using (Fintype.card_subtype_le (fun x : Fin N => x ∈ I))
    omega
  calc A.length * m ^ I.length
      ≤ m ^ Fintype.card Free * m ^ I.length := Nat.mul_le_mul_right _ hle
    _ = m ^ (Fintype.card Free + I.length) := (Nat.pow_add m _ _).symm
    _ = m ^ N := congrArg (m ^ ·) hfree

private theorem exactShift_aux (a b : Nat) (hb : 0 < b) :
    ∀ (fuel t : Nat), 2 ^ (t + 1) * b ≤ a → a < 2 ^ (t + 2 + fuel) * b →
      ∃ t' : Nat, t ≤ t' ∧ 2 ^ (t' + 1) * b ≤ a ∧ a < 2 ^ (t' + 2) * b
  | 0, t, h1, h2 => ⟨t, Nat.le_refl t, h1, h2⟩
  | fuel + 1, t, h1, h2 => by
      by_cases hlt : a < 2 ^ (t + 2) * b
      · exact ⟨t, Nat.le_refl t, h1, hlt⟩
      · have hge : 2 ^ (t + 2) * b ≤ a := Nat.le_of_not_lt hlt
        have hlt' : a < 2 ^ ((t + 1) + 2 + fuel) * b := by
          rw [show (t + 1) + 2 + fuel = t + 2 + (fuel + 1) by omega]; exact h2
        obtain ⟨t', ht', ha1, ha2⟩ := exactShift_aux a b hb fuel (t + 1) hge hlt'
        exact ⟨t', Nat.le_trans (Nat.le_succ t) ht', ha1, ha2⟩

private theorem exactShift_exists (a b : Nat) (hb : 0 < b) (h4 : 4 * b ≤ a) :
    ∃ t : Nat, 1 ≤ t ∧ 2 ^ (t + 1) * b ≤ a ∧ a < 2 ^ (t + 2) * b := by
  have hlt : a < 2 ^ (1 + 2 + a) * b := by
    have hp : a + 1 < 2 ^ (a + 3) := by
      calc a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
        _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp' : a < 2 ^ (1 + 2 + a) := by
      rw [show 1 + 2 + a = a + 3 by omega]; omega
    calc a < 2 ^ (1 + 2 + a) := hp'
      _ = 2 ^ (1 + 2 + a) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (1 + 2 + a) * b := Nat.mul_le_mul_left _ hb
  exact exactShift_aux a b hb a 1 (by simpa using h4) hlt

private noncomputable def exactShiftNat (a b : Nat) (hb : 0 < b) (h4 : 4 * b ≤ a) :
    { t : Nat // 1 ≤ t ∧ 2 ^ (t + 1) * b ≤ a ∧ a < 2 ^ (t + 2) * b } :=
  let h := exactShift_exists a b hb h4
  ⟨Classical.choose h, Classical.choose_spec h⟩

private noncomputable def exactShiftVal (a b : Nat) : Nat :=
  if h : 0 < b ∧ 4 * b ≤ a then (exactShiftNat a b h.1 h.2).1 else 1

private theorem exactShiftVal_spec {a b : Nat} (hb : 0 < b) (h4 : 4 * b ≤ a) :
    1 ≤ exactShiftVal a b ∧
    2 ^ (exactShiftVal a b + 1) * b ≤ a ∧
    a < 2 ^ (exactShiftVal a b + 2) * b := by
  dsimp only [exactShiftVal]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hb, h4⟩)]
  exact (exactShiftNat a b hb h4).2

private def phiTerm (s q_max h r len : Nat) : Nat :=
  3 ^ (h + q_max - r) * 2 ^ (s + r - h) * len

private theorem phiTerm_halve {s q_max h r len len' : Nat} (hs : h < s) (hr : r ≤ q_max)
    (hle : 2 * len' ≤ len) :
    phiTerm s q_max (h + 1) r len' ≤ phiTerm s q_max h r len := by
  dsimp only [phiTerm]
  have he1 : h + 1 + q_max - r = (h + q_max - r) + 1 := by omega
  have he2 : s + r - h = (s + r - (h + 1)) + 1 := by omega
  rw [he1, he2, Nat.pow_succ, Nat.pow_succ]
  calc 3 ^ (h + q_max - r) * 3 * 2 ^ (s + r - (h + 1)) * len'
      ≤ 3 ^ (h + q_max - r) * 2 * 2 ^ (s + r - (h + 1)) * (2 * len') := by
        have : 3 * len' ≤ 4 * len' := by omega
        calc 3 ^ (h + q_max - r) * 3 * 2 ^ (s + r - (h + 1)) * len'
            = 3 ^ (h + q_max - r) * 2 ^ (s + r - (h + 1)) * (3 * len') := by ring
          _ ≤ 3 ^ (h + q_max - r) * 2 ^ (s + r - (h + 1)) * (4 * len') :=
              Nat.mul_le_mul_left _ this
          _ = 3 ^ (h + q_max - r) * 2 * 2 ^ (s + r - (h + 1)) * (2 * len') := by ring
    _ ≤ 3 ^ (h + q_max - r) * (2 ^ (s + r - (h + 1)) * 2) * len := by
        have h' : 3 ^ (h + q_max - r) * 2 * 2 ^ (s + r - (h + 1)) * (2 * len') =
            3 ^ (h + q_max - r) * (2 ^ (s + r - (h + 1)) * 2) * (2 * len') := by ring
        rw [h']
        exact Nat.mul_le_mul_left _ hle

private theorem pow3_le_pow4_nine {h_rem : Nat} (hh : 2 ≤ h_rem) :
    16 * 3 ^ h_rem ≤ 9 * 4 ^ h_rem := by
  induction h_rem with
  | zero => omega
  | succ t ih =>
      rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ t) with rfl | ht
      · decide
      · have ih' := ih ht
        rw [Nat.pow_succ, Nat.pow_succ]
        calc 16 * (3 ^ t * 3) = (16 * 3 ^ t) * 3 := by ring
          _ ≤ (9 * 4 ^ t) * 3 := Nat.mul_le_mul_right 3 ih'
          _ ≤ (9 * 4 ^ t) * 4 := Nat.mul_le_mul_left _ (by omega)
          _ = 9 * (4 ^ t * 4) := by ring

private theorem phiTerm_carve_sum {s q_max h r len len_rem h_rem : Nat}
    (hs : h + h_rem ≤ s) (hh : 1 ≤ h_rem) (hr : r ≤ q_max)
    (hrem_le : 2 ^ (h_rem + 1) * len_rem ≤ len)
    (sumPieces : Nat) (hpieces_len : sumPieces + len_rem ≤ len)
    (sumPhiPieces : Nat)
    (hpieces_phi : 3 * sumPhiPieces ≤ 2 * (3 ^ (h + q_max - r) * 2 ^ (s + r - h) * sumPieces)) :
    sumPhiPieces + phiTerm s q_max (h + h_rem) r len_rem ≤ phiTerm s q_max h r len := by
  let B := 3 ^ (h + q_max - r) * 2 ^ (s + r - (h + h_rem))
  have h24_pieces : 24 * sumPhiPieces ≤ 16 * (B * 2 ^ h_rem * sumPieces) := by
    have he2 : s + r - h = (s + r - (h + h_rem)) + h_rem := by omega
    rw [he2, Nat.pow_add 2] at hpieces_phi
    have hmul := Nat.mul_le_mul_left 8 hpieces_phi
    have hl : 8 * (3 * sumPhiPieces) = 24 * sumPhiPieces := by ring
    have hr' : 8 * (2 * (3 ^ (h + q_max - r) * (2 ^ (s + r - (h + h_rem)) * 2 ^ h_rem) *
        sumPieces)) = 16 * (B * 2 ^ h_rem * sumPieces) := by dsimp only [B]; ring
    rw [hl, hr'] at hmul
    exact hmul
  have hphi_rem : 24 * phiTerm s q_max (h + h_rem) r len_rem =
      24 * (B * 3 ^ h_rem * len_rem) := by
    dsimp only [phiTerm, B]
    have he1 : h + h_rem + q_max - r = (h + q_max - r) + h_rem := by omega
    rw [he1, Nat.pow_add 3]
    ring
  have hphi_par : 24 * phiTerm s q_max h r len = 24 * (B * 2 ^ h_rem * len) := by
    dsimp only [phiTerm, B]
    have he2 : s + r - h = (s + r - (h + h_rem)) + h_rem := by omega
    rw [he2, Nat.pow_add 2]
    ring
  have h24 : 24 * (sumPhiPieces + phiTerm s q_max (h + h_rem) r len_rem) ≤
      24 * phiTerm s q_max h r len := by
    rw [Nat.mul_add, hphi_rem, hphi_par]
    rcases Nat.eq_or_lt_of_le hh with rfl | hh2
    · have h4 : 4 * len_rem ≤ len := by simpa using hrem_le
      have h24_1 : 24 * sumPhiPieces ≤ 32 * (B * sumPieces) := by
        calc 24 * sumPhiPieces ≤ 16 * (B * 2 ^ 1 * sumPieces) := h24_pieces
          _ = 32 * (B * sumPieces) := by ring
      have h1 : 24 * (B * 3 ^ 1 * len_rem) = 72 * (B * len_rem) := by ring
      have h2 : 24 * (B * 2 ^ 1 * len) = 48 * (B * len) := by ring
      rw [h1, h2]
      have hsum_eq : B * sumPieces + B * len_rem ≤ B * len := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left B hpieces_len
      have hrem_b : 4 * (B * len_rem) ≤ B * len := by
        calc 4 * (B * len_rem) = B * (4 * len_rem) := by ring
          _ ≤ B * len := Nat.mul_le_mul_left B h4
      omega
    · have hpow := pow3_le_pow4_nine hh2
      have h32 : 24 * (3 ^ h_rem * len_rem) ≤ 8 * (2 ^ h_rem * len) := by
        have h4eq : (4 : Nat) ^ h_rem = 2 ^ h_rem * 2 ^ h_rem := by
          rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
        have hstep : 32 * (3 ^ h_rem * len_rem) * 4 ^ h_rem ≤
            9 * (2 ^ h_rem * len) * 4 ^ h_rem := by
          calc 32 * (3 ^ h_rem * len_rem) * 4 ^ h_rem
              = (16 * 3 ^ h_rem) * (2 * len_rem * 4 ^ h_rem) := by ring
            _ ≤ (9 * 4 ^ h_rem) * (2 * len_rem * 4 ^ h_rem) := Nat.mul_le_mul_right _ hpow
            _ = 9 * 2 ^ h_rem * (2 ^ (h_rem + 1) * len_rem) * 4 ^ h_rem := by
                rw [Nat.pow_succ, h4eq]; ring
            _ ≤ 9 * 2 ^ h_rem * len * 4 ^ h_rem :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrem_le)
            _ = 9 * (2 ^ h_rem * len) * 4 ^ h_rem := by ring
        have h32_9 := Nat.le_of_mul_le_mul_right hstep (Nat.pow_pos (by omega))
        omega
      have hrem8 : 24 * (B * 3 ^ h_rem * len_rem) ≤ 8 * (B * 2 ^ h_rem * len) := by
        calc 24 * (B * 3 ^ h_rem * len_rem) = B * (24 * (3 ^ h_rem * len_rem)) := by ring
          _ ≤ B * (8 * (2 ^ h_rem * len)) := Nat.mul_le_mul_left B h32
          _ = 8 * (B * 2 ^ h_rem * len) := by ring
      have hsp : 16 * (B * 2 ^ h_rem * sumPieces) ≤ 16 * (B * 2 ^ h_rem * len) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      omega
  exact Nat.le_of_mul_le_mul_left h24 (by omega)

private theorem phiTerm_carve_bot {s q_max h r len len_fin len_bot : Nat}
    (hs : h + 1 ≤ s) (hr : r ≤ q_max)
    (hbot_le : 2 * len_bot ≤ len_fin)
    (sumPieces : Nat) (hpieces_len : sumPieces + len_fin = len)
    (sumPhiPieces : Nat)
    (hpieces_phi : 3 * sumPhiPieces ≤ 2 * (3 ^ (h + q_max - r) * 2 ^ (s + r - h) * sumPieces)) :
    sumPhiPieces + phiTerm s q_max (h + 1) r len_bot ≤ phiTerm s q_max h r len := by
  let B := 3 ^ (h + q_max - r) * 2 ^ (s + r - (h + 1))
  have h24_pieces : 24 * sumPhiPieces ≤ 32 * (B * sumPieces) := by
    have he2 : s + r - h = (s + r - (h + 1)) + 1 := by omega
    rw [he2, Nat.pow_succ 2] at hpieces_phi
    have hmul := Nat.mul_le_mul_left 8 hpieces_phi
    have hl : 8 * (3 * sumPhiPieces) = 24 * sumPhiPieces := by ring
    have hr' : 8 * (2 * (3 ^ (h + q_max - r) * (2 ^ (s + r - (h + 1)) * 2) * sumPieces)) =
        32 * (B * sumPieces) := by dsimp only [B]; ring
    rw [hl, hr'] at hmul
    exact hmul
  have hphi_bot : 24 * phiTerm s q_max (h + 1) r len_bot = 72 * (B * len_bot) := by
    dsimp only [phiTerm, B]
    have he1 : h + 1 + q_max - r = (h + q_max - r) + 1 := by omega
    rw [he1, Nat.pow_succ 3]
    ring
  have hphi_par : 24 * phiTerm s q_max h r len = 48 * (B * len) := by
    dsimp only [phiTerm, B]
    have he2 : s + r - h = (s + r - (h + 1)) + 1 := by omega
    rw [he2, Nat.pow_succ 2]
    ring
  have hsum_eq : B * sumPieces + B * len_fin = B * len := by
    rw [← Nat.mul_add, hpieces_len]
  have hbot_b : 2 * (B * len_bot) ≤ B * len_fin := by
    calc 2 * (B * len_bot) = B * (2 * len_bot) := by ring
      _ ≤ B * len_fin := Nat.mul_le_mul_left B hbot_le
  have h24 : 24 * (sumPhiPieces + phiTerm s q_max (h + 1) r len_bot) ≤
      24 * phiTerm s q_max h r len := by
    rw [Nat.mul_add, hphi_bot, hphi_par]
    omega
  exact Nat.le_of_mul_le_mul_left h24 (by omega)

/-- Output bundle of the Query-Aligned Rectangle Scheme (`simplex_lemma`):
structured `(R_inner, R_outer)` pairs covering the simplex outside error sets `(xerr, Y_err)`
along with the query-alignment block map `align`. -/
structure RectOut (N ℓ m : Nat) where
  boxes : List (StructBox N ℓ m)
  xerr : List (XDom N m)
  align : XDom N m → List (Fin N)

private theorem m_div_m4_ge {k : Nat} (hk : 150 ≤ k) :
    (4 * 2 ^ (k / 5)) ^ 4 * 2 ^ (k / 5 - 8) ≤ 2 ^ k := by
  have h4 : (4 : Nat) * 2 ^ (k / 5) = 2 ^ (k / 5 + 2) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; ring_nf
  rw [h4, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  omega

private theorem potential_forces_r_lt_qmax {N k d h r len : Nat}
    (hk : 150 ≤ k) (_hN : 400 * d + 100 < N)
    (hh : h < 3 * (400 * d + 100) + 2 * (2 * d * k + 1))
    (hAnd_len : len * (2 ^ k) ^ r ≤ (2 ^ k) ^ N)
    (hpot : (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * r + 1) * len * (4 * 2 ^ (k / 5)) ^ (4 * r)) :
    r < 400 * d + 100 := by
  by_contra hr_ge
  have hr : 400 * d + 100 ≤ r := Nat.le_of_not_lt hr_ge
  have hm_div : (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r) ≤ (2 ^ k) ^ r := by
    rw [Nat.pow_mul _ 4 r, Nat.pow_mul _ (k / 5 - 8) r, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (m_div_m4_ge hk) r
  have hup : len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r) ≤ (2 ^ k) ^ N := by
    calc len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r)
        = len * ((4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r)) := by ring
      _ ≤ len * (2 ^ k) ^ r := Nat.mul_le_mul_left _ hm_div
      _ ≤ (2 ^ k) ^ N := hAnd_len
  have hcomb : len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r) ≤
      len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ (3 * h + 2 * r + 1) := by
    calc len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ ((k / 5 - 8) * r) ≤ (2 ^ k) ^ N := hup
      _ ≤ 2 ^ (3 * h + 2 * r + 1) * len * (4 * 2 ^ (k / 5)) ^ (4 * r) := hpot
      _ = len * (4 * 2 ^ (k / 5)) ^ (4 * r) * 2 ^ (3 * h + 2 * r + 1) := by ring
  have hpos : 0 < len * (4 * 2 ^ (k / 5)) ^ (4 * r) := by
    by_cases h0 : len = 0
    · subst h0; simp at hpot
    · exact Nat.mul_pos (Nat.pos_of_ne_zero h0)
        (Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
  have hpow_le : 2 ^ ((k / 5 - 8) * r) ≤ 2 ^ (3 * h + 2 * r + 1) :=
    Nat.le_of_mul_le_mul_left hcomb hpos
  have hexp : (k / 5 - 8) * r ≤ 3 * h + 2 * r + 1 :=
    (Nat.pow_le_pow_iff_right (by omega)).mp hpow_le
  have hk5 : k - 54 ≤ 5 * (k / 5 - 10) := by
    have hdiv : k ≤ 5 * (k / 5) + 4 := by omega
    have h10 : 10 ≤ k / 5 := by omega
    have hsub : 5 * (k / 5 - 10) = 5 * (k / 5) - 50 := by
      calc 5 * (k / 5 - 10) = 5 * (k / 5) - 5 * 10 := Nat.mul_sub_left_distrib 5 (k / 5) 10
        _ = 5 * (k / 5) - 50 := by omega
    clear * - hk hdiv h10 hsub
    omega
  have hsub2 : k / 5 - 10 = (k / 5 - 8) - 2 := by omega
  have hkd : (k / 5 - 10) * r ≤ 3 * h + 1 := by
    rw [hsub2, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  have hLHS : (k - 54) * r ≤ 5 * (k / 5 - 10) * r := Nat.mul_le_mul_right r hk5
  have hRHS : 5 * (k / 5 - 10) * r ≤ 5 * (3 * h + 1) := by rw [Nat.mul_assoc]; omega
  have h_lb : (k - 54) * (400 * d + 100) ≤ (k - 54) * r := Nat.mul_le_mul_left _ hr
  have h_ub : 5 * (3 * h + 1) ≤ 15 * (3 * (400 * d + 100) + 2 * (2 * d * k + 1)) := by omega
  have h1 : 15 * (3 * (400 * d + 100) + 2 * (2 * d * k + 1)) =
      18000 * d + 60 * (d * k) + 4530 := by ring
  have h2 : (k - 54) * (400 * d + 100) + (21600 * d + 5400) =
      400 * (d * k) + 100 * k := by
    zify [show 54 ≤ k by omega]
    ring
  have h3 : 340 * (d * 150) ≤ 340 * (d * k) :=
    Nat.mul_le_mul_left 340 (Nat.mul_le_mul_left d hk)
  omega

private theorem mdense_length_ge_16 {N m M : Nat} {A : List (XDom N m)} {J : List (Fin N)}
    (hAne : A ≠ []) (hJne : J ≠ []) (hMd : MDense A J (4 * M)) (hM1 : 1 ≤ M) :
    16 ≤ A.length := by
  rcases List.exists_mem_of_ne_nil J hJne with ⟨v₀, hv₀⟩
  rcases List.exists_mem_of_ne_nil A hAne with ⟨x₀, hx₀⟩
  have h1 := hMd [v₀] (by simp) (by simp) (fun v hv => by
    simp only [List.mem_singleton] at hv; subst hv; exact hv₀) x₀
  have hpos : 1 ≤ (A.filter (xAgree [v₀] x₀)).length := by
    apply List.length_pos_of_ne_nil
    intro hemp
    have hmem : x₀ ∈ A.filter (xAgree [v₀] x₀) := List.mem_filter.mpr ⟨hx₀, by simp [xAgree]⟩
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have h4pow : 16 ≤ (4 * M) ^ (4 * ([v₀] : List (Fin N)).length) := by
    simp only [List.length_singleton, Nat.mul_one]
    calc 16 ≤ 4 ^ 4 := by decide
      _ ≤ (4 * M) ^ 4 := Nat.pow_le_pow_left (by nlinarith) 4
  calc 16 ≤ (4 * M) ^ (4 * ([v₀] : List (Fin N)).length) := h4pow
    _ ≤ (A.filter (xAgree [v₀] x₀)).length * (4 * M) ^ (4 * ([v₀] : List (Fin N)).length) :=
        Nat.le_mul_of_pos_left _ hpos
    _ ≤ A.length := h1

open Classical in
private noncomputable def rectLiveBoxes {N ℓ m : Nat} (c : MultiConstraint N ℓ m)
    (Y' : BobBox N ℓ m) (s_err : Nat)
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N m, ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N m,
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err)
    (A : List (XDom N m)) (I : List (Fin N)) (α : XDom N m) : List (StructBox N ℓ m) :=
  (allBlockBools I ℓ).filterMap fun γ =>
    let Yγ := bobSubBox Y' I.toFinset α γ
    let A_live := A.filter fun x => decide (∃ y, BobBox.mem Yγ y ∧ c.holds x y = true)
    if hlen : 2 * A_live.length ≥ A.length ∧ A_live.length ≠ 0 then
      let S_live := sortListBy c.fA A_live
      let mid := (A_live.length - 1) / 2
      have hpos : 0 < A_live.length := Nat.pos_of_ne_zero hlen.2
      have hmid_lt : mid < S_live.length := by
        rw [length_sortListBy]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega)
      let x_med := S_live[mid]'hmid_lt
      let X_inner := S_live.take (mid + 1)
      have hxmed_live : x_med ∈ A_live := (mem_sortListBy c.fA x_med A_live).mp (List.getElem_mem hmid_lt)
      have hex_y : ∃ y, BobBox.mem Yγ y ∧ c.holds x_med y = true :=
        of_decide_eq_true (List.mem_filter.mp hxmed_live).2
      have heh := hClean I.toFinset α γ x_med
      let Y_inner : BobBox N ℓ m :=
        if hne : ∃ B' : BobBox N ℓ m, (∀ p, B' p ⊆ Yγ p ∧ s_err ≤ (B' p).card) ∧
            ∀ y, BobBox.mem B' y → c.holds x_med y = true then
          Classical.choose hne
        else Yγ
      some ⟨A_live, X_inner, I, α, γ, Yγ, Y_inner⟩
    else none

private noncomputable def findPieceAlign {N m : Nat}
    (xs : List (List (XDom N m) × (XDom N m → List (Fin N))))
    (dflt : XDom N m → List (Fin N)) (x : XDom N m) : List (Fin N) :=
  match xs with
  | [] => dflt x
  | (ps, fn) :: rest => if x ∈ ps then fn x else findPieceAlign rest dflt x

private theorem mem_findPieceAlign {N m : Nat}
    {xs : List (List (XDom N m) × (XDom N m → List (Fin N)))} {dflt : XDom N m → List (Fin N)}
    {ps : List (XDom N m)} {fn : XDom N m → List (Fin N)} (hmem : (ps, fn) ∈ xs)
    (hdisj : xs.Pairwise fun a b => ∀ x ∈ a.1, x ∉ b.1)
    {x : XDom N m} (hx : x ∈ ps) :
    findPieceAlign xs dflt x = fn x := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
      dsimp only [findPieceAlign]
      have hpw := List.pairwise_cons.mp hdisj
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hx]
      · have hnot : x ∉ hd.1 := fun hxh => hpw.1 (ps, fn) htl x hxh hx
        simp only [hnot, ↓reduceIte]
        exact ih htl hpw.2

private noncomputable def rectShiftBranch {N ℓ m : Nat} (R : List (XDom N m))
    (I : List (Fin N)) (A_len h s : Nat) (recShift : Nat → RectOut N ℓ m) :
    RectOut N ℓ m :=
  let sh := exactShiftVal A_len R.length
  if h + sh < s then recShift (h + sh) else ⟨[], R, fun _ => I⟩

private noncomputable def rectBotCombine {N ℓ m : Nat}
    (live : List (StructBox N ℓ m)) (R_bot : List (XDom N m))
    (I : List (Fin N)) (botR : RectOut N ℓ m) : RectOut N ℓ m :=
  ⟨live ++ botR.boxes, botR.xerr, fun x => if x ∈ R_bot then botR.align x else I⟩

private noncomputable def rectSchemeAux {N ℓ k : Nat} (c : MultiConstraint N ℓ (2 ^ k))
    (Y' : BobBox N ℓ (2 ^ k)) (s_err : Nat)
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N (2 ^ k),
      ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N (2 ^ k),
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err)
    (q_max s : Nat) :
    Nat → List (XDom N (2 ^ k)) → List (Fin N) → XDom N (2 ^ k) → Nat → RectOut N ℓ (2 ^ k)
  | 0, A, I, _, _ => ⟨[], A, fun _ => I⟩
  | fuel + 1, A, I, α, h =>
      if s ≤ h then ⟨[], A, fun _ => I⟩
      else if A.isEmpty then ⟨[], [], fun _ => I⟩
      else
        let M4 := 4 * 2 ^ (k / 5)
        let J := (List.finRange N).filter fun v => decide (v ∉ I)
        match findMaxViolation A J M4 with
        | none =>
            let live := rectLiveBoxes c Y' s_err hClean A I α
            let A_bot := (sortListBy c.fA A).take (A.length / 2)
            let botOut := rectSchemeAux c Y' s_err hClean q_max s fuel A_bot I α (h + 1)
            rectBotCombine live A_bot I botOut
        | some _ =>
            let cr := densityCarveAux (A.length / 2 + 1) J M4 A.length A
            let Rfin := cr.1
            let pieces := cr.2
            let pieceOuts := pieces.map fun p =>
              let α' : XDom N (2 ^ k) := fun i => if i ∈ p.K then p.β i else α i
              let out := rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K) α' h
              (p.elems, out)
            let remOut : RectOut N ℓ (2 ^ k) :=
              if Rfin.isEmpty then ⟨[], [], fun _ => I⟩
              else if 4 * Rfin.length ≤ A.length then
                rectShiftBranch Rfin I A.length h s (rectSchemeAux c Y' s_err hClean q_max s fuel Rfin I α)
              else
                let liveR := rectLiveBoxes c Y' s_err hClean Rfin I α
                let R_bot := (sortListBy c.fA Rfin).take (Rfin.length / 2)
                let botR : RectOut N ℓ (2 ^ k) :=
                  if R_bot.isEmpty then ⟨[], [], fun _ => I⟩
                  else if 4 * R_bot.length ≤ A.length then
                    rectShiftBranch R_bot I A.length h s
                      (rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α)
                  else
                    rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α (h + 1)
                rectBotCombine liveR R_bot I botR
            ⟨(pieceOuts.flatMap fun po => po.2.boxes) ++ remOut.boxes,
              (pieceOuts.flatMap fun po => po.2.xerr) ++ remOut.xerr,
              findPieceAlign (pieceOuts.map fun po => (po.1, po.2.align)) remOut.align⟩

private theorem nodup_pairwise_disjoint_of_sub {α : Type} [DecidableEq α] :
    ∀ (ls : List (List α)), (ls.flatMap id).Nodup →
      ls.Pairwise (fun a b => ∀ x ∈ a, x ∉ b)
  | [], _ => List.Pairwise.nil
  | l :: ls, hnd => by
      simp only [List.flatMap_cons, id_eq, List.nodup_append] at hnd
      refine List.pairwise_cons.mpr ⟨fun l' hl' x hx hxl => ?_,
        nodup_pairwise_disjoint_of_sub ls hnd.2.1⟩
      exact absurd rfl (hnd.2.2 x hx x (List.mem_flatMap.mpr ⟨l', hl', hxl⟩))

private theorem mem_or_of_split_length {α : Type} [DecidableEq α] {A L₁ L₂ : List α}
    (hL1 : L₁.Nodup) (hL2 : L₂.Nodup) (h1 : ∀ x ∈ L₁, x ∈ A) (h2 : ∀ x ∈ L₂, x ∈ A)
    (hdisj : ∀ x ∈ L₂, x ∉ L₁) (hlen : L₁.length + L₂.length = A.length)
    {x : α} (hx : x ∈ A) : x ∈ L₁ ∨ x ∈ L₂ := by
  by_contra hnone
  rw [not_or] at hnone
  have hnd : (x :: (L₁ ++ L₂)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    exact ⟨fun hm => by rcases List.mem_append.mp hm with h | h <;> tauto,
      hL1, hL2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩
  have hsub : ∀ y ∈ x :: (L₁ ++ L₂), y ∈ A := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h12
    · exact hx
    · rcases List.mem_append.mp h12 with ha | hb
      · exact h1 y ha
      · exact h2 y hb
  have hle := list_nodup_len_le_of_sub (x :: (L₁ ++ L₂)) A hnd hsub
  simp only [List.length_cons, List.length_append] at hle
  omega

open Classical in
private theorem bot_half_of_live_small {N ℓ k : Nat} (c : MultiConstraint N ℓ (2 ^ k))
    (Yγ : BobBox N ℓ (2 ^ k)) {A : List (XDom N (2 ^ k))} (hAnd : A.Nodup)
    {x : XDom N (2 ^ k)} (hx : x ∈ A) {y : (Fin N × Fin ℓ) → BobCoord (2 ^ k)}
    (hy : BobBox.mem Yγ y) (hholds : c.holds x y = true)
    (hsmall : 2 * (A.filter fun u => decide (∃ y', BobBox.mem Yγ y' ∧ c.holds u y' = true)).length <
      A.length) :
    x ∈ (sortListBy c.fA A).take (A.length / 2) := by
  classical
  let S := sortListBy c.fA A
  have hS_nd : S.Nodup := nodup_sortListBy c.fA hAnd
  have hS_len : S.length = A.length := length_sortListBy c.fA A
  have hS_mem : x ∈ S := (mem_sortListBy c.fA x A).mpr hx
  obtain ⟨idx, hidx_lt, hidx_get⟩ := List.getElem_of_mem hS_mem
  by_contra hnot
  have hge : A.length / 2 ≤ idx := by
    by_contra hlt
    apply hnot
    exact List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_take, hS_len]; omega,
      by rw [List.getElem_take]; exact hidx_get⟩
  let A_live := A.filter fun u => decide (∃ y', BobBox.mem Yγ y' ∧ c.holds u y' = true)
  let cand := S.take (A.length / 2) ++ [x]
  have hcand_nd : cand.Nodup := by
    rw [List.nodup_append]
    exact ⟨hS_nd.sublist (List.take_sublist _ _), List.nodup_singleton x,
      fun a ha b hb hab => by simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha⟩
  have hcand_sub : ∀ u ∈ cand, u ∈ A_live := by
    intro u hu
    rcases List.mem_append.mp hu with htake | hsing
    · obtain ⟨t, ht_lt, ht_get⟩ := List.getElem_of_mem htake
      rw [List.length_take, hS_len] at ht_lt
      rw [List.getElem_take] at ht_get
      have ht_le : t ≤ idx := by omega
      have hle_fA : c.fA u ≤ c.fA x := by
        rw [← ht_get, ← hidx_get]
        exact isSortedBy_getElem_le c.fA S (isSortedBy_sortListBy c.fA A)
          t idx (by omega) hidx_lt ht_le
      have huA : u ∈ A := (mem_sortListBy c.fA u A).mp (List.mem_of_mem_take htake)
      have hu_holds : c.holds u y = true := by
        dsimp only [MultiConstraint.holds] at hholds ⊢
        rw [decide_eq_true_eq] at hholds ⊢
        omega
      exact List.mem_filter.mpr ⟨huA, decide_eq_true ⟨y, hy, hu_holds⟩⟩
    · simp only [List.mem_singleton] at hsing
      subst hsing
      exact List.mem_filter.mpr ⟨hx, decide_eq_true ⟨y, hy, hholds⟩⟩
  have hle_len := list_nodup_len_le_of_sub cand A_live hcand_nd hcand_sub
  have hlen_c : cand.length = A.length / 2 + 1 := by
    dsimp only [cand, S]
    rw [List.length_append, List.length_take, length_sortListBy, List.length_singleton]
    have hmin : min (A.length / 2) A.length = A.length / 2 := Nat.min_eq_left (Nat.div_le_self _ 2)
    omega
  dsimp only [A_live] at hle_len
  rw [hlen_c] at hle_len
  rw [← hS_len] at hsmall
  omega

open Classical in
private theorem rectLiveBoxes_valid {N ℓ k : Nat} (c : MultiConstraint N ℓ (2 ^ k))
    (Y' : BobBox N ℓ (2 ^ k)) (s_err q_max : Nat)
    (_hk1 : 1 ≤ k) (_hη_le : 2 ^ (k / 2) ≤ 2 ^ k)
    (hs_err : s_err = 2 ^ (2 ^ k - 2 ^ (k / 2)))
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N (2 ^ k),
      ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N (2 ^ k),
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err)
    {A : List (XDom N (2 ^ k))} {I : List (Fin N)} {α : XDom N (2 ^ k)}
    (hAnd : A.Nodup) (hInd : I.Nodup) (hIq : I.length ≤ q_max)
    (hfix : ∀ x ∈ A, ∀ i ∈ I, x i = α i)
    (hMd : MDense A ((List.finRange N).filter (· ∉ I)) (4 * 2 ^ (k / 5))) :
    ∀ R ∈ rectLiveBoxes c Y' s_err hClean A I α,
      R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
      (∀ x ∈ R.X_outer, x ∈ A) ∧
      (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
      (∀ p, R.Y_outer p ⊆ Y' p) ∧
      R.I = I := by
  intro R hR
  dsimp only [rectLiveBoxes] at hR
  obtain ⟨γ, _, hsome⟩ := List.mem_filterMap.mp hR
  split at hsome
  · rename_i hlen
    obtain ⟨rfl⟩ := Option.some.inj hsome
    let Yγ := bobSubBox Y' I.toFinset α γ
    let A_live := A.filter fun x => decide (∃ y, BobBox.mem Yγ y ∧ c.holds x y = true)
    let S_live := sortListBy c.fA A_live
    let mid := (A_live.length - 1) / 2
    have hpos : 0 < A_live.length := Nat.pos_of_ne_zero hlen.2
    have hmid_lt : mid < S_live.length := by
      rw [length_sortListBy]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega)
    let x_med := S_live[mid]'hmid_lt
    let X_inner := S_live.take (mid + 1)
    have hAlive_nd : A_live.Nodup := hAnd.filter _
    have hAlive_sub : ∀ x ∈ A_live, x ∈ A := fun x hx => (List.mem_filter.mp hx).1
    have hXin_nd : X_inner.Nodup := (nodup_sortListBy c.fA hAlive_nd).sublist (List.take_sublist _ _)
    have hXin_sub_A : ∀ x ∈ X_inner, x ∈ A := fun x hx =>
      hAlive_sub x ((mem_sortListBy c.fA x A_live).mp (List.mem_of_mem_take hx))
    have hmin_sl : min (mid + 1) S_live.length = mid + 1 :=
      Nat.min_eq_left (by rw [length_sortListBy]; omega)
    have hXin_len : X_inner.length = mid + 1 := by
      dsimp only [X_inner]; rw [List.length_take, hmin_sl]
    have hXin_ne : X_inner ≠ [] := by
      intro hemp
      rw [hemp, List.length_nil] at hXin_len
      omega
    have h4_Alive : A.length ≤ 4 * A_live.length := by
      have h1 : A.length ≤ 2 * A_live.length := hlen.1
      omega
    have h4_Xin : A.length ≤ 4 * X_inner.length := by
      have h1 : A.length ≤ 2 * A_live.length := hlen.1
      have hmin2 : A_live.length ≤ 2 * ((A_live.length - 1) / 2 + 1) := by omega
      have hX_eq : X_inner.length = (A_live.length - 1) / 2 + 1 := hXin_len
      omega
    have hxmed_live : x_med ∈ A_live :=
      (mem_sortListBy c.fA x_med A_live).mp (List.getElem_mem hmid_lt)
    have hex_y : ∃ y, BobBox.mem Yγ y ∧ c.holds x_med y = true :=
      of_decide_eq_true (List.mem_filter.mp hxmed_live).2
    have heh := hClean I.toFinset α γ x_med
    have hB'_ex : ∃ B' : BobBox N ℓ (2 ^ k), (∀ p, B' p ⊆ Yγ p ∧ s_err ≤ (B' p).card) ∧
        ∀ y, BobBox.mem B' y → c.holds x_med y = true := by
      rcases heh with hemp | hex
      · exact absurd hex_y hemp
      · exact hex
    have hY_spec := Classical.choose_spec hB'_ex
    have hY_sub : ∀ p, Yγ p ⊆ Y' p := fun p f hf => by
      dsimp only [Yγ, bobSubBox] at hf
      split_ifs at hf with hp
      · exact (Finset.mem_filter.mp hf).1
      · exact hf
    refine ⟨⟨hInd, hIq, hXin_ne, hXin_nd, hAlive_nd, fun x hx =>
        (mem_sortListBy c.fA x A_live).mp (List.mem_of_mem_take hx), ?_, ?_, ?_, ?_, ?_⟩,
      hAlive_sub, fun x hx y hy => ?_, hY_sub, rfl⟩
    · exact mdense_of_quarter_subset hXin_nd hXin_sub_A h4_Xin hMd
    · exact mdense_of_quarter_subset hAlive_nd hAlive_sub h4_Alive hMd
    · exact fun x hx i hi => hfix x (hAlive_sub x hx) i hi
    · intro i hi j f hf
      dsimp only [Yγ, bobSubBox] at hf
      have hi_fs : (i, j).1 ∈ I.toFinset := List.mem_toFinset.mpr hi
      simp only [eq_true hi_fs, ↓reduceIte] at hf
      exact beq_iff_eq.mp (Finset.mem_filter.mp hf).2
    · intro p
      have hsp := hY_spec.1 p
      refine ⟨?_, ?_⟩
      · intro f hf
        dsimp only at hf
        rw [dite_eq_left_of_eq_true (eq_true hB'_ex)] at hf
        exact hsp.1 hf
      · dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hB'_ex), ← hs_err]
        exact hsp.2
    · have hmed_holds : c.holds x_med y = true := by
        refine hY_spec.2 y fun p => ?_
        have hyp := hy p
        dsimp only at hyp
        rw [dite_eq_left_of_eq_true (eq_true hB'_ex)] at hyp
        exact hyp
      obtain ⟨t, ht_lt, ht_get⟩ := List.getElem_of_mem hx
      rw [hXin_len] at ht_lt
      rw [List.getElem_take] at ht_get
      have ht_le : t ≤ mid := by omega
      have hle_fA : c.fA x ≤ c.fA x_med := by
        rw [← ht_get]
        exact isSortedBy_getElem_le c.fA S_live (isSortedBy_sortListBy c.fA A_live)
          t mid (by rw [length_sortListBy]; omega) hmid_lt ht_le
      dsimp only [MultiConstraint.holds] at hmed_holds ⊢
      rw [decide_eq_true_eq] at hmed_holds ⊢
      omega
  · cases hsome

open Classical in
private theorem rectLiveBoxes_cover {N ℓ k : Nat} (c : MultiConstraint N ℓ (2 ^ k))
    (Y' : BobBox N ℓ (2 ^ k)) (s_err : Nat)
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N (2 ^ k),
      ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N (2 ^ k),
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err)
    {A : List (XDom N (2 ^ k))} (hAnd : A.Nodup) {I : List (Fin N)} {α : XDom N (2 ^ k)}
    {x : XDom N (2 ^ k)} (hx : x ∈ A) {y : (Fin N × Fin ℓ) → BobCoord (2 ^ k)}
    (hy : BobBox.mem Y' y) (hholds : c.holds x y = true)
    (hnot_bot : x ∉ (sortListBy c.fA A).take (A.length / 2)) :
    ∃ R ∈ rectLiveBoxes c Y' s_err hClean A I α, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y := by
  let fγ : Fin N → Fin ℓ → Bool := fun i j => y (i, j) (α i)
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := allBlockBools_covers I fγ
  have hy_sub : BobBox.mem (bobSubBox Y' I.toFinset α γ) y := by
    intro ⟨i, j⟩
    dsimp only [bobSubBox]
    split_ifs with hi
    · refine Finset.mem_filter.mpr ⟨hy (i, j), ?_⟩
      exact beq_iff_eq.mpr (hγ_eq i (List.mem_toFinset.mp hi) j).symm
    · exact hy (i, j)
  let Yγ := bobSubBox Y' I.toFinset α γ
  let A_live := A.filter fun u => decide (∃ y', BobBox.mem Yγ y' ∧ c.holds u y' = true)
  have hx_live : x ∈ A_live := List.mem_filter.mpr ⟨hx, decide_eq_true ⟨y, hy_sub, hholds⟩⟩
  have hAne : A_live ≠ [] := fun h => by rw [h] at hx_live; cases hx_live
  have hge2 : 2 * A_live.length ≥ A.length := by
    by_contra hlt
    have hlt' : 2 * A_live.length < A.length := by omega
    exact hnot_bot (bot_half_of_live_small c Yγ hAnd hx hy_sub hholds hlt')
  have hlen : 2 * A_live.length ≥ A.length ∧ A_live.length ≠ 0 :=
    ⟨hge2, List.length_pos_of_ne_nil hAne |>.ne'⟩
  let S_live := sortListBy c.fA A_live
  let mid := (A_live.length - 1) / 2
  have hpos : 0 < A_live.length := Nat.pos_of_ne_zero hlen.2
  have hmid_lt : mid < S_live.length := by
    rw [length_sortListBy]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega)
  let x_med := S_live[mid]'hmid_lt
  let Y_inner : BobBox N ℓ (2 ^ k) :=
    if hne : ∃ B' : BobBox N ℓ (2 ^ k), (∀ p, B' p ⊆ Yγ p ∧ s_err ≤ (B' p).card) ∧
        ∀ y, BobBox.mem B' y → c.holds x_med y = true then
      Classical.choose hne
    else Yγ
  refine ⟨⟨A_live, S_live.take (mid + 1), I, α, γ, Yγ, Y_inner⟩, ?_, hx_live, hy_sub⟩
  dsimp only [rectLiveBoxes]
  refine List.mem_filterMap.mpr ⟨γ, hγ_mem, ?_⟩
  split
  · rfl
  · rename_i hneg; exact absurd hlen hneg

private theorem not_mem_findPieceAlign {N m : Nat}
    {xs : List (List (XDom N m) × (XDom N m → List (Fin N)))} {dflt : XDom N m → List (Fin N)}
    {x : XDom N m} (hnot : ∀ p ∈ xs, x ∉ p.1) :
    findPieceAlign xs dflt x = dflt x := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      dsimp only [findPieceAlign]
      have hx_hd : x ∉ hd.1 := hnot hd List.mem_cons_self
      simp only [hx_hd, ↓reduceIte]
      exact ih fun p hp => hnot p (List.mem_cons_of_mem _ hp)

private theorem nodup_list_disjoint_map {α β : Type} (l : List α) (f : α → List β)
    (hnd : (l.flatMap f).Nodup) :
    l.Pairwise (fun a b => ∀ x ∈ f a, x ∉ f b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      refine List.pairwise_cons.mpr ⟨fun b hb x hxa hxb => ?_, ih hnd.2.1⟩
      exact absurd rfl (hnd.2.2 x hxa x (List.mem_flatMap.mpr ⟨b, hb, hxb⟩))

private theorem sum_mul_left_list {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

private theorem pow2_succ_le_pow3 {t : Nat} (ht : 1 ≤ t) :
    3 * 2 ^ t ≤ 2 * 3 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      rcases t with _ | t'
      · decide
      · have ih' := ih (by omega)
        calc 3 * 2 ^ (t' + 2) = 2 * (3 * 2 ^ (t' + 1)) := by rw [Nat.pow_succ]; ring
          _ ≤ 2 * (2 * 3 ^ (t' + 1)) := Nat.mul_le_mul_left 2 ih'
          _ ≤ 2 * (3 * 3 ^ (t' + 1)) := by omega
          _ = 2 * 3 ^ (t' + 2) := by rw [Nat.pow_succ]; ring

private theorem rectShiftBranch_spec {N ℓ k q_max s h A_len pieces_len pieces_xerr : Nat}
    (c : MultiConstraint N ℓ (2 ^ k)) (Y' : BobBox N ℓ (2 ^ k)) (_M4 : Nat)
    (R : List (XDom N (2 ^ k))) (I : List (Fin N)) (recShift : Nat → RectOut N ℓ (2 ^ k))
    (hRnd : R.Nodup) (hRpos : 0 < R.length) (h4 : 4 * R.length ≤ A_len)
    (hInd : I.Nodup) (hIq : I.length ≤ q_max) (_hh_lt : h < s)
    (hsum : pieces_len + R.length ≤ A_len)
    (hpiece_phi : 3 * pieces_xerr ≤
      2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) * pieces_len))
    (hrec : ∀ _hs : h + exactShiftVal A_len R.length < s,
      let out := recShift (h + exactShiftVal A_len R.length)
      out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ R) ∧
      3 ^ s * out.xerr.length ≤
        phiTerm s q_max (h + exactShiftVal A_len R.length) I.length R.length ∧
      (∀ x ∈ R, (out.align x).Nodup ∧ (out.align x).length ≤ q_max ∧ ∀ i ∈ I, i ∈ out.align x) ∧
      (∀ B ∈ out.boxes, B.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
        (∀ x ∈ B.X_outer, x ∈ R) ∧
        (∀ x ∈ B.X_inner, ∀ y, BobBox.mem B.Y_inner y → c.holds x y = true) ∧
        (∀ pt, B.Y_outer pt ⊆ Y' pt) ∧
        (∀ x ∈ B.X_outer, ∀ i ∈ B.I, i ∈ out.align x)) ∧
      (∀ x ∈ R, ∀ y, BobBox.mem Y' y → c.holds x y = true →
        x ∈ out.xerr ∨ ∃ B ∈ out.boxes, x ∈ B.X_outer ∧ BobBox.mem B.Y_outer y)) :
    let out := rectShiftBranch R I A_len h s recShift
    out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ R) ∧
    pieces_xerr + 3 ^ s * out.xerr.length ≤ phiTerm s q_max h I.length A_len ∧
    (∀ x ∈ R, (out.align x).Nodup ∧ (out.align x).length ≤ q_max ∧ ∀ i ∈ I, i ∈ out.align x) ∧
    (∀ B ∈ out.boxes, B.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
      (∀ x ∈ B.X_outer, x ∈ R) ∧
      (∀ x ∈ B.X_inner, ∀ y, BobBox.mem B.Y_inner y → c.holds x y = true) ∧
      (∀ pt, B.Y_outer pt ⊆ Y' pt) ∧
      (∀ x ∈ B.X_outer, ∀ i ∈ B.I, i ∈ out.align x)) ∧
    (∀ x ∈ R, ∀ y, BobBox.mem Y' y → c.holds x y = true →
      x ∈ out.xerr ∨ ∃ B ∈ out.boxes, x ∈ B.X_outer ∧ BobBox.mem B.Y_outer y) := by
  dsimp only [rectShiftBranch]
  obtain ⟨hsh1, hsh_lb, _⟩ := exactShiftVal_spec hRpos h4
  by_cases hhs : h + exactShiftVal A_len R.length < s
  · simp only [hhs, ↓reduceIte]
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec hhs
    refine ⟨r1, r2, ?_, r4, r5, r6⟩
    have hcarve := phiTerm_carve_sum (le_of_lt hhs) hsh1 hIq hsh_lb
      pieces_len hsum pieces_xerr hpiece_phi
    omega
  · simp only [hhs, ↓reduceIte]
    refine ⟨hRnd, fun _ hx => hx, ?_, fun _ _ => ⟨hInd, hIq, fun _ hi => hi⟩,
      fun _ hr => absurd hr (by simp), fun _ hx _ _ _ => Or.inl hx⟩
    let h_rem := s - h
    have h1_rem : 1 ≤ h_rem := by omega
    have h_eq : h + h_rem = s := by omega
    have hrem_pow : 2 ^ (h_rem + 1) * R.length ≤ A_len :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))) hsh_lb
    have hcarve := phiTerm_carve_sum (by omega : h + h_rem ≤ s) h1_rem hIq
      hrem_pow pieces_len hsum pieces_xerr hpiece_phi
    rw [h_eq] at hcarve
    have hphi_s : 3 ^ s * R.length ≤ phiTerm s q_max s I.length R.length := by
      dsimp only [phiTerm]
      calc 3 ^ s * R.length ≤ 3 ^ (s + q_max - I.length) * R.length :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ 3 ^ (s + q_max - I.length) * (2 ^ (s + I.length - s) * R.length) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
        _ = 3 ^ (s + q_max - I.length) * 2 ^ (s + I.length - s) * R.length := by ring
    omega

open Classical in
private theorem rectBotCombine_spec {N ℓ k q_max : Nat}
    (c : MultiConstraint N ℓ (2 ^ k)) (Y' : BobBox N ℓ (2 ^ k)) (s_err : Nat)
    (hk1 : 1 ≤ k) (hη_le : 2 ^ (k / 2) ≤ 2 ^ k)
    (hs_err : s_err = 2 ^ (2 ^ k - 2 ^ (k / 2)))
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N (2 ^ k),
      ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N (2 ^ k),
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err)
    (R : List (XDom N (2 ^ k))) (I : List (Fin N)) (α : XDom N (2 ^ k))
    (hRnd : R.Nodup) (hInd : I.Nodup) (hIq : I.length ≤ q_max)
    (hfix : ∀ x ∈ R, ∀ i ∈ I, x i = α i)
    (hMd : MDense R ((List.finRange N).filter (· ∉ I)) (4 * 2 ^ (k / 5)))
    (botR : RectOut N ℓ (2 ^ k))
    (hb1 : botR.xerr.Nodup)
    (hb2 : ∀ x ∈ botR.xerr, x ∈ (sortListBy c.fA R).take (R.length / 2))
    (hb4 : ∀ x ∈ (sortListBy c.fA R).take (R.length / 2),
      (botR.align x).Nodup ∧ (botR.align x).length ≤ q_max ∧ ∀ i ∈ I, i ∈ botR.align x)
    (hb5 : ∀ B ∈ botR.boxes, B.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
      (∀ x ∈ B.X_outer, x ∈ (sortListBy c.fA R).take (R.length / 2)) ∧
      (∀ x ∈ B.X_inner, ∀ y, BobBox.mem B.Y_inner y → c.holds x y = true) ∧
      (∀ pt, B.Y_outer pt ⊆ Y' pt) ∧
      (∀ x ∈ B.X_outer, ∀ i ∈ B.I, i ∈ botR.align x))
    (hb6 : ∀ x ∈ (sortListBy c.fA R).take (R.length / 2),
      ∀ y, BobBox.mem Y' y → c.holds x y = true →
        x ∈ botR.xerr ∨ ∃ B ∈ botR.boxes, x ∈ B.X_outer ∧ BobBox.mem B.Y_outer y) :
    let out := rectBotCombine (rectLiveBoxes c Y' s_err hClean R I α)
      ((sortListBy c.fA R).take (R.length / 2)) I botR
    out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ R) ∧
    (∀ x ∈ R, (out.align x).Nodup ∧ (out.align x).length ≤ q_max ∧ ∀ i ∈ I, i ∈ out.align x) ∧
    (∀ B ∈ out.boxes, B.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
      (∀ x ∈ B.X_outer, x ∈ R) ∧
      (∀ x ∈ B.X_inner, ∀ y, BobBox.mem B.Y_inner y → c.holds x y = true) ∧
      (∀ pt, B.Y_outer pt ⊆ Y' pt) ∧
      (∀ x ∈ B.X_outer, ∀ i ∈ B.I, i ∈ out.align x)) ∧
    (∀ x ∈ R, ∀ y, BobBox.mem Y' y → c.holds x y = true →
      x ∈ out.xerr ∨ ∃ B ∈ out.boxes, x ∈ B.X_outer ∧ BobBox.mem B.Y_outer y) := by
  let R_bot := (sortListBy c.fA R).take (R.length / 2)
  have hRbot_sub : ∀ x ∈ R_bot, x ∈ R := fun x hx =>
    (mem_sortListBy c.fA x R).mp (List.mem_of_mem_take hx)
  have hlive_val := rectLiveBoxes_valid c Y' s_err q_max hk1 hη_le hs_err hClean
    hRnd hInd hIq hfix hMd
  dsimp only [rectBotCombine]
  refine ⟨hb1, fun x hx => hRbot_sub x (hb2 x hx), ?_, ?_, ?_⟩
  · intro x hx
    split_ifs with hxb
    · exact hb4 x hxb
    · exact ⟨hInd, hIq, fun _ hi => hi⟩
  · intro B hB
    rcases List.mem_append.mp hB with hBl | hBb
    · obtain ⟨hv, hXo, hXi, hYo, hBI⟩ := hlive_val B hBl
      refine ⟨hv, hXo, hXi, hYo, fun x hx i hi => ?_⟩
      rw [hBI] at hi
      split_ifs with hxb
      · exact (hb4 x hxb).2.2 i hi
      · exact hi
    · obtain ⟨hv, hXo, hXi, hYo, hBI⟩ := hb5 B hBb
      refine ⟨hv, fun x hx => hRbot_sub x (hXo x hx), hXi, hYo, fun x hx i hi => ?_⟩
      have hxb : x ∈ R_bot := hXo x hx
      split_ifs with hxb'
      · exact hBI x hx i hi
      · exact absurd hxb hxb'
  · intro x hx y hy hholds
    by_cases hxb : x ∈ R_bot
    · rcases hb6 x hxb y hy hholds with hxerr | ⟨B, hBb, hxB, hyB⟩
      · exact Or.inl hxerr
      · exact Or.inr ⟨B, List.mem_append_right _ hBb, hxB, hyB⟩
    · obtain ⟨B, hBl, hxB, hyB⟩ := rectLiveBoxes_cover c Y' s_err hClean hRnd hx hy hholds hxb
      exact Or.inr ⟨B, List.mem_append_left _ hBl, hxB, hyB⟩

private theorem rectSchemeAux_spec {N ℓ k d : Nat} (c : MultiConstraint N ℓ (2 ^ k))
    (Y' : BobBox N ℓ (2 ^ k)) (s_err : Nat)
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N)
    (hs_err : s_err = 2 ^ (2 ^ k - 2 ^ (k / 2)))
    (hClean : ∀ I : Finset (Fin N), ∀ α : XDom N (2 ^ k),
      ∀ γ : Fin N → Fin ℓ → Bool, ∀ x : XDom N (2 ^ k),
      BobEmptyOrHeavy c x (bobSubBox Y' I α γ) s_err) :
    let q_max := 400 * d + 100
    let s := 3 * q_max + 2 * (2 * d * k + 1)
    ∀ (fuel : Nat) (A : List (XDom N (2 ^ k))) (I : List (Fin N)) (α : XDom N (2 ^ k)) (h : Nat),
      (s - h) * (N + 1) + (N - I.length) ≤ fuel →
      A.Nodup → I.Nodup → I.length ≤ q_max → h ≤ s →
      (∀ x ∈ A, ∀ i ∈ I, x i = α i) →
      (h < s → (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length *
        (4 * 2 ^ (k / 5)) ^ (4 * I.length)) →
      let out := rectSchemeAux c Y' s_err hClean q_max s fuel A I α h
      out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ A) ∧
      3 ^ s * out.xerr.length ≤ phiTerm s q_max h I.length A.length ∧
      (∀ x ∈ A, (out.align x).Nodup ∧ (out.align x).length ≤ q_max ∧ ∀ i ∈ I, i ∈ out.align x) ∧
      (∀ R ∈ out.boxes, R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
        (∀ x ∈ R.X_outer, x ∈ A) ∧
        (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
        (∀ p, R.Y_outer p ⊆ Y' p) ∧
        (∀ x ∈ R.X_outer, ∀ i ∈ R.I, i ∈ out.align x)) ∧
      (∀ x ∈ A, ∀ y, BobBox.mem Y' y → c.holds x y = true →
        x ∈ out.xerr ∨ ∃ R ∈ out.boxes, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y) := by
  classical
  intro q_max s fuel
  have hk1 : 1 ≤ k := by omega
  have hη_le : 2 ^ (k / 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hm4_1 : 1 ≤ 2 ^ (k / 5) := Nat.pow_pos (by omega)
  induction fuel with
  | zero =>
      intro A I α h hfuel hAnd hInd hIq hs_le hfix hpot
      have hs_eq : h = s := by
        by_contra hlt
        have h1 : 1 ≤ s - h := by omega
        have : N + 1 ≤ (s - h) * (N + 1) := Nat.le_mul_of_pos_left _ h1
        omega
      subst hs_eq
      dsimp only [rectSchemeAux]
      refine ⟨hAnd, fun _ hx => hx, ?_, fun x _ => ⟨hInd, hIq, fun _ hi => hi⟩,
        fun _ hr => absurd hr (by simp), fun _ hx _ _ _ => Or.inl hx⟩
      dsimp only [phiTerm]
      have he1 : s ≤ s + q_max - I.length := by omega
      calc 3 ^ s * A.length ≤ 3 ^ (s + q_max - I.length) * A.length :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he1)
        _ ≤ 3 ^ (s + q_max - I.length) * (2 ^ (s + I.length - s) * A.length) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
        _ = 3 ^ (s + q_max - I.length) * 2 ^ (s + I.length - s) * A.length := by ring
  | succ fuel ih =>
      intro A I α h hfuel hAnd hInd hIq hs_le hfix hpot
      dsimp only [rectSchemeAux]
      by_cases hs_ge : s ≤ h
      · have hs_eq : h = s := by omega
        subst hs_eq
        simp only [hs_ge, ↓reduceIte]
        refine ⟨hAnd, fun _ hx => hx, ?_, fun _ _ => ⟨hInd, hIq, fun _ hi => hi⟩,
          fun _ hr => absurd hr (by simp), fun _ hx _ _ _ => Or.inl hx⟩
        dsimp only [phiTerm]
        have he1 : s ≤ s + q_max - I.length := by omega
        calc 3 ^ s * A.length ≤ 3 ^ (s + q_max - I.length) * A.length :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he1)
          _ ≤ 3 ^ (s + q_max - I.length) * (2 ^ (s + I.length - s) * A.length) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
          _ = 3 ^ (s + q_max - I.length) * 2 ^ (s + I.length - s) * A.length := by ring
      · have hh_lt : h < s := Nat.lt_of_not_ge hs_ge
        simp only [hs_ge, ↓reduceIte]
        by_cases hA_emp : A.isEmpty
        · have hA_nil : A = [] := List.isEmpty_iff.mp hA_emp
          subst hA_nil
          simp only [hA_emp, ↓reduceIte]
          exact ⟨List.nodup_nil, fun _ hx => absurd hx (by simp), by simp [phiTerm],
            fun _ hx => absurd hx (by simp), fun _ hr => absurd hr (by simp),
            fun _ hx => absurd hx (by simp)⟩
        · have hAne : A ≠ [] := fun h0 => by simp [h0] at hA_emp
          simp only [hA_emp, Bool.false_eq_true, ↓reduceIte]
          have hI_lt : I.length < q_max := by
            have hcard : A.length * (2 ^ k) ^ I.length ≤ (2 ^ k) ^ N :=
              list_nodup_fixed_card_le hAnd hInd hfix
            exact potential_forces_r_lt_qmax hk hN hh_lt hcard (hpot hh_lt)
          have hI_lt_N : I.length < N := Nat.lt_trans hI_lt hN
          let J := (List.finRange N).filter fun v => decide (v ∉ I)
          have hJnd : J.Nodup := (List.nodup_finRange N).filter _
          have hJne : J ≠ [] := by
            intro hJ0
            have hle : N ≤ I.length := by
              have hsub : ∀ v ∈ List.finRange N, v ∈ I := by
                intro v hv
                by_contra hvn
                have hvJ : v ∈ J := List.mem_filter.mpr ⟨hv, decide_eq_true hvn⟩
                rw [hJ0] at hvJ; cases hvJ
              have := list_nodup_len_le_of_sub (List.finRange N) I (List.nodup_finRange N) hsub
              rwa [List.length_finRange] at this
            omega
          let M4 := 4 * 2 ^ (k / 5)
          have hfm := findMaxViolation_spec A J M4 hJnd
          cases hopt : findMaxViolation A J M4 with
          | none =>
              rw [hopt] at hfm
              dsimp only
              let live := rectLiveBoxes c Y' s_err hClean A I α
              let A_bot := (sortListBy c.fA A).take (A.length / 2)
              have hbot_nd : A_bot.Nodup :=
                (nodup_sortListBy c.fA hAnd).sublist (List.take_sublist _ _)
              have hbot_sub : ∀ x ∈ A_bot, x ∈ A := fun x hx =>
                (mem_sortListBy c.fA x A).mp (List.mem_of_mem_take hx)
              have hmin_bot : min (A.length / 2) (sortListBy c.fA A).length = A.length / 2 :=
                Nat.min_eq_left (by rw [length_sortListBy]; exact Nat.div_le_self _ 2)
              have hbot_len : A_bot.length = A.length / 2 := by
                dsimp only [A_bot]; rw [List.length_take, hmin_bot]
              have h2bot_le : 2 * A_bot.length ≤ A.length := by omega
              have h16 : 16 ≤ A.length := mdense_length_ge_16 hAne hJne hfm hm4_1
              have hA_le_3bot : A.length ≤ 3 * A_bot.length := by omega
              have hbot_pot : h + 1 < s → (2 ^ k) ^ N ≤
                  2 ^ (3 * (h + 1) + 2 * I.length + 1) * A_bot.length *
                    (4 * 2 ^ (k / 5)) ^ (4 * I.length) := by
                intro _
                have hbase := hpot hh_lt
                have hexp : 3 * (h + 1) + 2 * I.length + 1 =
                    (3 * h + 2 * I.length + 1) + 3 := by omega
                rw [hexp, Nat.pow_add 2]
                calc (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length *
                      (4 * 2 ^ (k / 5)) ^ (4 * I.length) := hbase
                  _ ≤ 2 ^ (3 * h + 2 * I.length + 1) * (8 * A_bot.length) *
                      (4 * 2 ^ (k / 5)) ^ (4 * I.length) := by
                        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
                  _ = 2 ^ (3 * h + 2 * I.length + 1) * 2 ^ 3 * A_bot.length *
                      (4 * 2 ^ (k / 5)) ^ (4 * I.length) := by ring
              have hfuel_bot : (s - (h + 1)) * (N + 1) + (N - I.length) ≤ fuel := by
                have hsub : s - h = (s - (h + 1)) + 1 := by omega
                rw [hsub, Nat.add_mul, Nat.one_mul] at hfuel
                omega
              have hrec := ih A_bot I α (h + 1) hfuel_bot hbot_nd hInd hIq (by omega)
                (fun x hx i hi => hfix x (hbot_sub x hx) i hi) hbot_pot
              obtain ⟨hxnd, hxsub, hxphi, halign_bot, hbox_bot, hcov_bot⟩ := hrec
              obtain ⟨c1, c2, c4, c5, c6⟩ := rectBotCombine_spec c Y' s_err hk1 hη_le hs_err hClean
                A I α hAnd hInd hIq hfix hfm _ hxnd hxsub halign_bot hbox_bot hcov_bot
              exact ⟨c1, c2, le_trans hxphi (phiTerm_halve hh_lt hIq h2bot_le), c4, c5, c6⟩
          | some _ =>
              rw [hopt] at hfm
              dsimp only
              let cr := densityCarveAux (A.length / 2 + 1) J M4 A.length A
              have hcr := densityCarveAux_spec (A.length / 2 + 1) J M4 hJnd A.length A
                (Nat.le_refl _) hAnd
              dsimp only at hcr
              let Rfin := cr.1
              let pieces := cr.2
              have hRf_eq : Rfin = (densityCarveAux (A.length / 2 + 1) J M4 A.length A).1 := rfl
              have hpc_eq : pieces = (densityCarveAux (A.length / 2 + 1) J M4 A.length A).2 := rfl
              obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, hdisj_rf, hlen_split, hterm⟩ := hcr
              rw [← hpc_eq] at hpall hflat_nd hdisj_rf hlen_split
              rw [← hRf_eq] at hdisj_rf hlen_split hterm
              have hdisj_pieces : pieces.Pairwise fun a b => ∀ x ∈ a.elems, x ∉ b.elems := by
                have hnd_list := nodup_list_disjoint_map pieces CarvedPiece.elems hflat_nd
                exact hnd_list
              let pieceOuts := pieces.map fun p =>
                let α' : XDom N (2 ^ k) := fun i => if i ∈ p.K then p.β i else α i
                (p.elems, rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K) α' h)
              have hpiece_spec : ∀ p ∈ pieces,
                  let α' : XDom N (2 ^ k) := fun i => if i ∈ p.K then p.β i else α i
                  let out := rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K) α' h
                  out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ p.elems) ∧
                  3 ^ s * out.xerr.length ≤ phiTerm s q_max h (I ++ p.K).length p.elems.length ∧
                  (∀ x ∈ p.elems, (out.align x).Nodup ∧ (out.align x).length ≤ q_max ∧
                    ∀ i ∈ I ++ p.K, i ∈ out.align x) ∧
                  (∀ R ∈ out.boxes, R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
                    (∀ x ∈ R.X_outer, x ∈ p.elems) ∧
                    (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
                    (∀ pt, R.Y_outer pt ⊆ Y' pt) ∧
                    (∀ x ∈ R.X_outer, ∀ i ∈ R.I, i ∈ out.align x)) ∧
                  (∀ x ∈ p.elems, ∀ y, BobBox.mem Y' y → c.holds x y = true →
                    x ∈ out.xerr ∨ ∃ R ∈ out.boxes, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y) := by
                intro p hp
                obtain ⟨hpKne, hpKnd, hpKinJ, hpend, hpesub, hpefix, hpeMd, hpeBig⟩ := hpall p hp
                have hdisj_IK : ∀ v ∈ p.K, v ∉ I := fun v hv =>
                  of_decide_eq_true (List.mem_filter.mp (hpKinJ v hv)).2
                have hIKnd : (I ++ p.K).Nodup :=
                  List.nodup_append.mpr ⟨hInd, hpKnd, fun a ha b hb hab =>
                    hdisj_IK b hb (hab ▸ ha)⟩
                have hpK_pos : 1 ≤ p.K.length := List.length_pos_of_ne_nil hpKne
                have hA_le_2pM : A.length ≤ 2 * (2 * p.elems.length * M4 ^ (4 * p.K.length)) := by
                  have h1 : A.length ≤ 2 * (A.length / 2 + 1) := by omega
                  exact le_trans h1 (Nat.mul_le_mul_left 2 hpeBig)
                have hpot_p : h < s → (2 ^ k) ^ N ≤
                    2 ^ (3 * h + 2 * (I ++ p.K).length + 1) * p.elems.length *
                      M4 ^ (4 * (I ++ p.K).length) := by
                  intro _
                  have hbase := hpot hh_lt
                  rw [List.length_append]
                  have he2 : 3 * h + 2 * (I.length + p.K.length) + 1 =
                      (3 * h + 2 * I.length + 1) + 2 * p.K.length := by omega
                  have he4 : 4 * (I.length + p.K.length) = 4 * I.length + 4 * p.K.length := by omega
                  have h4_le_2p : 4 ≤ 2 ^ (2 * p.K.length) := by
                    calc 4 = 2 ^ 2 := by decide
                      _ ≤ 2 ^ (2 * p.K.length) := Nat.pow_le_pow_right (by omega) (by omega)
                  have hA_bd : A.length ≤ 2 ^ (2 * p.K.length) * p.elems.length *
                      M4 ^ (4 * p.K.length) := by
                    have h4eq : 4 * p.elems.length * M4 ^ (4 * p.K.length) =
                        2 * (2 * p.elems.length * M4 ^ (4 * p.K.length)) := by ring
                    have hA_bd0 : A.length ≤ 4 * p.elems.length * M4 ^ (4 * p.K.length) := by
                      rw [h4eq]; exact hA_le_2pM
                    calc A.length ≤ 4 * p.elems.length * M4 ^ (4 * p.K.length) := hA_bd0
                      _ ≤ 2 ^ (2 * p.K.length) * p.elems.length * M4 ^ (4 * p.K.length) :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_le_2p)
                  rw [he2, he4, Nat.pow_add 2, Nat.pow_add M4]
                  calc (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length * M4 ^ (4 * I.length) :=
                        hbase
                    _ ≤ 2 ^ (3 * h + 2 * I.length + 1) * (2 ^ (2 * p.K.length) * p.elems.length *
                        M4 ^ (4 * p.K.length)) * M4 ^ (4 * I.length) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA_bd)
                    _ = 2 ^ (3 * h + 2 * I.length + 1) * 2 ^ (2 * p.K.length) * p.elems.length *
                        (M4 ^ (4 * I.length) * M4 ^ (4 * p.K.length)) := by ring
                have hfix_p : ∀ x ∈ p.elems, ∀ i ∈ I ++ p.K,
                    x i = (if i ∈ p.K then p.β i else α i) := by
                  intro x hx i hi
                  rcases List.mem_append.mp hi with hiI | hiK
                  · have hnin : i ∉ p.K := fun hc => hdisj_IK i hc hiI
                    simp only [hnin, ↓reduceIte]
                    exact hfix x (hpesub x hx) i hiI
                  · simp only [hiK, ↓reduceIte]
                    exact hpefix x hx i hiK
                have hcard_p : p.elems.length * (2 ^ k) ^ (I ++ p.K).length ≤ (2 ^ k) ^ N :=
                  list_nodup_fixed_card_le hpend hIKnd hfix_p
                have hIK_lt : (I ++ p.K).length < q_max :=
                  potential_forces_r_lt_qmax hk hN hh_lt hcard_p (hpot_p hh_lt)
                have hIK_le_N : (I ++ p.K).length ≤ N := le_trans (le_of_lt hIK_lt) (le_of_lt hN)
                have hfuel_p : (s - h) * (N + 1) + (N - (I ++ p.K).length) ≤ fuel := by
                  rw [List.length_append]
                  omega
                exact ih p.elems (I ++ p.K) _ h hfuel_p hpend hIKnd (le_of_lt hIK_lt) hs_le
                  hfix_p hpot_p
              let pieceXerr := pieceOuts.flatMap fun po => po.2.xerr
              have hxerr_p_nd : pieceXerr.Nodup := by
                have hgen : ∀ (l : List (CarvedPiece N (2 ^ k))),
                    l.Pairwise (fun a b => ∀ x ∈ a.elems, x ∉ b.elems) →
                    (∀ p ∈ l, (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K)
                      (fun i => if i ∈ p.K then p.β i else α i) h).xerr.Nodup ∧
                      ∀ x ∈ (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K)
                        (fun i => if i ∈ p.K then p.β i else α i) h).xerr, x ∈ p.elems) →
                    (l.flatMap fun p => (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems
                      (I ++ p.K) (fun i => if i ∈ p.K then p.β i else α i) h).xerr).Nodup := by
                  intro l hpw hps
                  induction l with
                  | nil => exact List.nodup_nil
                  | cons hd tl ihtl =>
                      simp only [List.flatMap_cons, List.nodup_append]
                      have hpwc := List.pairwise_cons.mp hpw
                      have hhd := hps hd List.mem_cons_self
                      refine ⟨hhd.1, ihtl hpwc.2 fun q hq => hps q (List.mem_cons_of_mem _ hq),
                        fun x hx y hy hxy => ?_⟩
                      subst hxy
                      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hy
                      have hqspec := hps q (List.mem_cons_of_mem _ hq)
                      exact hpwc.1 q hq x (hhd.2 x hx) (hqspec.2 x hxq)
                have hx_eq : pieceXerr = pieces.flatMap (fun p => (rectSchemeAux c Y' s_err hClean
                    q_max s fuel p.elems (I ++ p.K) (fun i => if i ∈ p.K then p.β i else α i)
                    h).xerr) := by
                  dsimp only [pieceXerr, pieceOuts]
                  rw [List.flatMap_map]
                rw [hx_eq]
                exact hgen pieces hdisj_pieces fun p hp =>
                  ⟨(hpiece_spec p hp).1, (hpiece_spec p hp).2.1⟩
              have hpiece_phi_sum : 3 * (3 ^ s * pieceXerr.length) ≤
                  2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) *
                    (pieces.flatMap CarvedPiece.elems).length) := by
                have hlen_px : 3 ^ s * pieceXerr.length =
                    (pieces.map fun p => 3 ^ s * (rectSchemeAux c Y' s_err hClean q_max s fuel
                      p.elems (I ++ p.K) (fun i => if i ∈ p.K then p.β i else α i) h).xerr.length).sum := by
                  dsimp only [pieceXerr, pieceOuts]
                  rw [List.length_flatMap, List.map_map, Function.comp_def, sum_mul_left_list]
                have hle_sum : 3 ^ s * pieceXerr.length ≤
                    (pieces.map fun p => phiTerm s q_max h (I.length + p.K.length) p.elems.length).sum := by
                  rw [hlen_px]
                  suffices hgen : ∀ l : List (CarvedPiece N (2 ^ k)),
                      (∀ p ∈ l, 3 ^ s * (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems
                        (I ++ p.K) (fun i => if i ∈ p.K then p.β i else α i) h).xerr.length ≤
                        phiTerm s q_max h (I.length + p.K.length) p.elems.length) →
                      (l.map fun p => 3 ^ s * (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems
                        (I ++ p.K) (fun i => if i ∈ p.K then p.β i else α i) h).xerr.length).sum ≤
                      (l.map fun p => phiTerm s q_max h (I.length + p.K.length) p.elems.length).sum by
                    exact hgen pieces fun p hp => by
                      simpa [List.length_append] using (hpiece_spec p hp).2.2.1
                  intro l hl
                  induction l with
                  | nil => simp
                  | cons p ps ihp =>
                      simp only [List.map_cons, List.sum_cons]
                      exact Nat.add_le_add (hl p List.mem_cons_self)
                        (ihp fun q hq => hl q (List.mem_cons_of_mem _ hq))
                have h3_each : ∀ p ∈ pieces,
                    3 * phiTerm s q_max h (I.length + p.K.length) p.elems.length ≤
                      2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) * p.elems.length) := by
                  intro p hp
                  obtain ⟨hpKne, hpKnd, hpKinJ, hpend, _, _, _, hpeBig⟩ := hpall p hp
                  have hpK_pos : 1 ≤ p.K.length := List.length_pos_of_ne_nil hpKne
                  have hIK_le : I.length + p.K.length ≤ q_max := by
                    have hne_p : p.elems ≠ [] := by
                      intro hp0
                      rw [hp0, List.length_nil] at hpeBig; omega
                    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil p.elems hne_p
                    have hal := (hpiece_spec p hp).2.2.2.1 x0 hx0
                    have hdisj_IK : ∀ v ∈ p.K, v ∉ I := fun v hv =>
                      of_decide_eq_true (List.mem_filter.mp (hpKinJ v hv)).2
                    have hIKnd : (I ++ p.K).Nodup :=
                      List.nodup_append.mpr ⟨hInd, hpKnd, fun a ha b hb hab =>
                        hdisj_IK b hb (hab ▸ ha)⟩
                    have hsub := list_nodup_len_le_of_sub (I ++ p.K)
                      (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K)
                        (fun i => if i ∈ p.K then p.β i else α i) h |>.align x0)
                      hIKnd (fun i hi => hal.2.2 i hi)
                    rw [List.length_append] at hsub
                    exact le_trans hsub hal.2.1
                  dsimp only [phiTerm]
                  have he1 : h + q_max - I.length =
                      (h + q_max - (I.length + p.K.length)) + p.K.length := by omega
                  have he2 : s + (I.length + p.K.length) - h =
                      (s + I.length - h) + p.K.length := by omega
                  rw [he1, he2, Nat.pow_add 3, Nat.pow_add 2]
                  have hpow32 : 3 * 2 ^ p.K.length ≤ 2 * 3 ^ p.K.length := pow2_succ_le_pow3 hpK_pos
                  calc 3 * (3 ^ (h + q_max - (I.length + p.K.length)) *
                        (2 ^ (s + I.length - h) * 2 ^ p.K.length) * p.elems.length)
                      = (3 ^ (h + q_max - (I.length + p.K.length)) *
                        2 ^ (s + I.length - h) * p.elems.length) * (3 * 2 ^ p.K.length) := by ring
                    _ ≤ (3 ^ (h + q_max - (I.length + p.K.length)) *
                        2 ^ (s + I.length - h) * p.elems.length) * (2 * 3 ^ p.K.length) :=
                        Nat.mul_le_mul_left _ hpow32
                    _ = 2 * (3 ^ (h + q_max - (I.length + p.K.length)) * 3 ^ p.K.length *
                        2 ^ (s + I.length - h) * p.elems.length) := by ring
                rw [List.length_flatMap (l := pieces) (f := CarvedPiece.elems),
                  sum_mul_left_list, sum_mul_left_list]
                have hm := Nat.mul_le_mul_left 3 hle_sum
                rw [sum_mul_left_list] at hm
                refine le_trans hm ?_
                suffices hgen : ∀ l : List (CarvedPiece N (2 ^ k)),
                    (∀ p ∈ l, 3 * phiTerm s q_max h (I.length + p.K.length) p.elems.length ≤
                      2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) * p.elems.length)) →
                    (l.map fun p => 3 * phiTerm s q_max h (I.length + p.K.length) p.elems.length).sum ≤
                      (l.map fun p => 2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) *
                        p.elems.length)).sum from
                  hgen pieces h3_each
                intro l hl
                induction l with
                | nil => simp
                | cons p ps ihp =>
                    simp only [List.map_cons, List.sum_cons]
                    exact Nat.add_le_add (hl p List.mem_cons_self)
                      (ihp fun q hq => hl q (List.mem_cons_of_mem _ hq))
              let remOut : RectOut N ℓ (2 ^ k) :=
                if Rfin.isEmpty then ⟨[], [], fun _ => I⟩
                else if 4 * Rfin.length ≤ A.length then
                  rectShiftBranch Rfin I A.length h s
                    (rectSchemeAux c Y' s_err hClean q_max s fuel Rfin I α)
                else
                  let liveR := rectLiveBoxes c Y' s_err hClean Rfin I α
                  let R_bot := (sortListBy c.fA Rfin).take (Rfin.length / 2)
                  let botR : RectOut N ℓ (2 ^ k) :=
                    if R_bot.isEmpty then ⟨[], [], fun _ => I⟩
                    else if 4 * R_bot.length ≤ A.length then
                      rectShiftBranch R_bot I A.length h s
                        (rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α)
                    else
                      rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α (h + 1)
                  rectBotCombine liveR R_bot I botR
              have hrem_spec :
                  remOut.xerr.Nodup ∧ (∀ x ∈ remOut.xerr, x ∈ Rfin) ∧
                  3 ^ s * pieceXerr.length + 3 ^ s * remOut.xerr.length ≤
                    phiTerm s q_max h I.length A.length ∧
                  (∀ x ∈ Rfin, (remOut.align x).Nodup ∧ (remOut.align x).length ≤ q_max ∧
                    ∀ i ∈ I, i ∈ remOut.align x) ∧
                  (∀ R ∈ remOut.boxes, R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
                    (∀ x ∈ R.X_outer, x ∈ Rfin) ∧
                    (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
                    (∀ pt, R.Y_outer pt ⊆ Y' pt) ∧
                    (∀ x ∈ R.X_outer, ∀ i ∈ R.I, i ∈ remOut.align x)) ∧
                  (∀ x ∈ Rfin, ∀ y, BobBox.mem Y' y → c.holds x y = true →
                    x ∈ remOut.xerr ∨ ∃ R ∈ remOut.boxes, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y) := by
                dsimp only [remOut]
                by_cases hr0 : Rfin.isEmpty
                · simp only [hr0, ↓reduceIte]
                  have hRf_nil : Rfin = [] := List.isEmpty_iff.mp hr0
                  refine ⟨List.nodup_nil, fun _ h => absurd h (by simp), ?_,
                    (fun x hx => by rw [hRf_nil] at hx; cases hx),
                    (fun _ hr => absurd hr (by simp)),
                    (fun x hx => by rw [hRf_nil] at hx; cases hx)⟩
                  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
                  have hsub_len : (pieces.flatMap CarvedPiece.elems).length ≤ A.length := by omega
                  have hphi_ge : 2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) *
                      (pieces.flatMap CarvedPiece.elems).length) ≤
                      3 * phiTerm s q_max h I.length A.length := by
                    dsimp only [phiTerm]
                    calc 2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) *
                          (pieces.flatMap CarvedPiece.elems).length)
                        ≤ 2 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) * A.length) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub_len)
                      _ ≤ 3 * (3 ^ (h + q_max - I.length) * 2 ^ (s + I.length - h) * A.length) := by
                          omega
                  exact Nat.le_of_mul_le_mul_left (le_trans hpiece_phi_sum hphi_ge) (by omega)
                · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
                  have hRfne : Rfin ≠ [] := fun h0 => by simp [h0] at hr0
                  have hRfpos : 0 < Rfin.length := List.length_pos_of_ne_nil hRfne
                  by_cases h4 : 4 * Rfin.length ≤ A.length
                  · simp only [h4, ↓reduceIte]
                    refine rectShiftBranch_spec c Y' M4 Rfin I _ hRfnd hRfpos h4 hInd hIq hh_lt
                      (by omega) hpiece_phi_sum fun hhs => ?_
                    have hsh_ub := (exactShiftVal_spec hRfpos h4).2.2
                    let shv := exactShiftVal A.length Rfin.length
                    have hpot_rf : h + shv < s → (2 ^ k) ^ N ≤
                        2 ^ (3 * (h + shv) + 2 * I.length + 1) * Rfin.length * M4 ^ (4 * I.length) := by
                      intro _
                      have h3_ge : shv + 2 ≤ 3 * shv := by
                        have := (exactShiftVal_spec hRfpos h4).1; dsimp only [shv]; omega
                      have h2pow : A.length ≤ 2 ^ (3 * shv) * Rfin.length :=
                        le_trans (le_of_lt hsh_ub)
                          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h3_ge))
                      have hexp : 3 * (h + shv) + 2 * I.length + 1 =
                          (3 * h + 2 * I.length + 1) + 3 * shv := by omega
                      rw [hexp, Nat.pow_add 2]
                      calc (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length *
                            M4 ^ (4 * I.length) := hpot hh_lt
                        _ ≤ 2 ^ (3 * h + 2 * I.length + 1) * (2 ^ (3 * shv) * Rfin.length) *
                            M4 ^ (4 * I.length) :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2pow)
                        _ = 2 ^ (3 * h + 2 * I.length + 1) * 2 ^ (3 * shv) * Rfin.length *
                            M4 ^ (4 * I.length) := by ring
                    have hfuel_rf : (s - (h + shv)) * (N + 1) + (N - I.length) ≤ fuel := by
                      have h1 := (exactShiftVal_spec hRfpos h4).1
                      have : (s - (h + shv)) * (N + 1) + (N + 1) ≤ (s - h) * (N + 1) := by
                        calc (s - (h + shv)) * (N + 1) + (N + 1)
                            = (s - (h + shv) + 1) * (N + 1) := by ring
                          _ ≤ (s - h) * (N + 1) := Nat.mul_le_mul_right _ (by dsimp only [shv]; omega)
                      omega
                    exact ih Rfin I α (h + shv) hfuel_rf hRfnd hInd hIq (le_of_lt hhs)
                      (fun x hx i hi => hfix x (hRfsub x hx) i hi) hpot_rf
                  · simp only [h4, ↓reduceIte]
                    have hRf_dense : 2 * Rfin.length ≥ A.length / 2 + 1 ∧ MDense Rfin J M4 := by
                      rcases hterm with hgood | hbad
                      · exact hgood
                      · exfalso; omega
                    have h16_rf : 16 ≤ Rfin.length :=
                      mdense_length_ge_16 hRfne hJne hRf_dense.2 hm4_1
                    let R_bot := (sortListBy c.fA Rfin).take (Rfin.length / 2)
                    have hRbot_len : R_bot.length = Rfin.length / 2 := by
                      dsimp only [R_bot]; rw [List.length_take, length_sortListBy]
                      exact Nat.min_eq_left (Nat.div_le_self _ 2)
                    have hRbot_pos : 0 < R_bot.length := by omega
                    have hRbot_emp : R_bot.isEmpty = false :=
                      Bool.eq_false_iff.mpr fun h0 => by
                        have h1 := List.isEmpty_iff.mp h0
                        have hl0 : R_bot.length = 0 := by rw [h1]; rfl
                        omega
                    have hRbot_nd : R_bot.Nodup :=
                      (nodup_sortListBy c.fA hRfnd).sublist (List.take_sublist _ _)
                    have hRbot_sub : ∀ x ∈ R_bot, x ∈ Rfin := fun x hx =>
                      (mem_sortListBy c.fA x Rfin).mp (List.mem_of_mem_take hx)
                    have h2_bot_rf : 2 * R_bot.length ≤ Rfin.length := by omega
                    have hbot_spec :
                        let botR : RectOut N ℓ (2 ^ k) :=
                          if R_bot.isEmpty then ⟨[], [], fun _ => I⟩
                          else if 4 * R_bot.length ≤ A.length then
                            rectShiftBranch R_bot I A.length h s
                              (rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α)
                          else
                            rectSchemeAux c Y' s_err hClean q_max s fuel R_bot I α (h + 1)
                        botR.xerr.Nodup ∧ (∀ x ∈ botR.xerr, x ∈ R_bot) ∧
                        3 ^ s * pieceXerr.length + 3 ^ s * botR.xerr.length ≤
                          phiTerm s q_max h I.length A.length ∧
                        (∀ x ∈ R_bot, (botR.align x).Nodup ∧ (botR.align x).length ≤ q_max ∧
                          ∀ i ∈ I, i ∈ botR.align x) ∧
                        (∀ R ∈ botR.boxes, R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) q_max ∧
                          (∀ x ∈ R.X_outer, x ∈ R_bot) ∧
                          (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
                          (∀ pt, R.Y_outer pt ⊆ Y' pt) ∧
                          (∀ x ∈ R.X_outer, ∀ i ∈ R.I, i ∈ botR.align x)) ∧
                        (∀ x ∈ R_bot, ∀ y, BobBox.mem Y' y → c.holds x y = true →
                          x ∈ botR.xerr ∨ ∃ R ∈ botR.boxes, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y) := by
                      dsimp only
                      simp only [hRbot_emp, Bool.false_eq_true, ↓reduceIte]
                      by_cases h4b : 4 * R_bot.length ≤ A.length
                      · simp only [h4b, ↓reduceIte]
                        have hpieces_rb : (pieces.flatMap CarvedPiece.elems).length + R_bot.length ≤
                            A.length := by
                          rw [← hlen_split]; omega
                        refine rectShiftBranch_spec c Y' M4 R_bot I _ hRbot_nd hRbot_pos h4b
                          hInd hIq hh_lt hpieces_rb hpiece_phi_sum fun hhsb => ?_
                        have hsh_ub := (exactShiftVal_spec hRbot_pos h4b).2.2
                        let shv := exactShiftVal A.length R_bot.length
                        have hpot_rb : h + shv < s → (2 ^ k) ^ N ≤
                            2 ^ (3 * (h + shv) + 2 * I.length + 1) * R_bot.length *
                              M4 ^ (4 * I.length) := by
                          intro _
                          have h3_ge : shv + 2 ≤ 3 * shv := by
                            have := (exactShiftVal_spec hRbot_pos h4b).1; dsimp only [shv]; omega
                          have h2pow : A.length ≤ 2 ^ (3 * shv) * R_bot.length :=
                            le_trans (le_of_lt hsh_ub)
                              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h3_ge))
                          have hexp : 3 * (h + shv) + 2 * I.length + 1 =
                              (3 * h + 2 * I.length + 1) + 3 * shv := by omega
                          rw [hexp, Nat.pow_add 2]
                          calc (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length *
                                M4 ^ (4 * I.length) := hpot hh_lt
                            _ ≤ 2 ^ (3 * h + 2 * I.length + 1) * (2 ^ (3 * shv) * R_bot.length) *
                                M4 ^ (4 * I.length) :=
                                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2pow)
                            _ = 2 ^ (3 * h + 2 * I.length + 1) * 2 ^ (3 * shv) * R_bot.length *
                                M4 ^ (4 * I.length) := by ring
                        have hfuel_rb : (s - (h + shv)) * (N + 1) + (N - I.length) ≤ fuel := by
                          have h1 := (exactShiftVal_spec hRbot_pos h4b).1
                          have : (s - (h + shv)) * (N + 1) + (N + 1) ≤ (s - h) * (N + 1) := by
                            calc (s - (h + shv)) * (N + 1) + (N + 1)
                                = (s - (h + shv) + 1) * (N + 1) := by ring
                              _ ≤ (s - h) * (N + 1) := Nat.mul_le_mul_right _ (by dsimp only [shv]; omega)
                          omega
                        exact ih R_bot I α (h + shv) hfuel_rb hRbot_nd hInd hIq (le_of_lt hhsb)
                          (fun x hx i hi => hfix x (hRfsub x (hRbot_sub x hx)) i hi) hpot_rb
                      · simp only [h4b, ↓reduceIte]
                        have hpot_rb : h + 1 < s → (2 ^ k) ^ N ≤
                            2 ^ (3 * (h + 1) + 2 * I.length + 1) * R_bot.length * M4 ^ (4 * I.length) := by
                          intro _
                          have hexp : 3 * (h + 1) + 2 * I.length + 1 =
                              (3 * h + 2 * I.length + 1) + 3 := by omega
                          rw [hexp, Nat.pow_add 2]
                          calc (2 ^ k) ^ N ≤ 2 ^ (3 * h + 2 * I.length + 1) * A.length *
                                M4 ^ (4 * I.length) := hpot hh_lt
                            _ ≤ 2 ^ (3 * h + 2 * I.length + 1) * (8 * R_bot.length) *
                                M4 ^ (4 * I.length) :=
                                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
                            _ = 2 ^ (3 * h + 2 * I.length + 1) * 2 ^ 3 * R_bot.length *
                                M4 ^ (4 * I.length) := by ring
                        have hfuel_rb : (s - (h + 1)) * (N + 1) + (N - I.length) ≤ fuel := by
                          have hsub : s - h = (s - (h + 1)) + 1 := by omega
                          rw [hsub, Nat.add_mul, Nat.one_mul] at hfuel
                          omega
                        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ih R_bot I α (h + 1) hfuel_rb
                          hRbot_nd hInd hIq (by omega)
                          (fun x hx i hi => hfix x (hRfsub x (hRbot_sub x hx)) i hi) hpot_rb
                        refine ⟨b1, b2, ?_, b4, b5, b6⟩
                        have htot_eq : (pieces.flatMap CarvedPiece.elems).length + Rfin.length =
                            A.length := by rw [← hlen_split]; ring
                        have hcarve := phiTerm_carve_bot hh_lt hIq h2_bot_rf
                          (pieces.flatMap CarvedPiece.elems).length htot_eq
                          (3 ^ s * pieceXerr.length) hpiece_phi_sum
                        omega
                    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbot_spec
                    obtain ⟨c1, c2, c4, c5, c6⟩ := rectBotCombine_spec c Y' s_err hk1 hη_le hs_err
                      hClean Rfin I α hRfnd hInd hIq
                      (fun x hx i hi => hfix x (hRfsub x hx) i hi) hRf_dense.2 _
                      b1 b2 b4 b5 b6
                    exact ⟨c1, c2, b3, c4, c5, c6⟩
              -- Now combine `pieceOuts` and `remOut` via `hrem_spec` and `hpiece_spec`!
              obtain ⟨hx_rem_nd, hx_rem_sub, hphi_total, halign_rem, hbox_rem, hcov_rem⟩ := hrem_spec
              have hx_comb_nd : (pieceXerr ++ remOut.xerr).Nodup := by
                rw [List.nodup_append]
                refine ⟨hxerr_p_nd, hx_rem_nd, fun x hx y hy hxy => ?_⟩
                subst hxy
                obtain ⟨po, hpo, hxp⟩ := List.mem_flatMap.mp hx
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpo
                have hx_pe : x ∈ p.elems := (hpiece_spec p hp).2.1 x hxp
                have hx_fl : x ∈ pieces.flatMap CarvedPiece.elems :=
                  List.mem_flatMap.mpr ⟨p, hp, hx_pe⟩
                exact hdisj_rf x hx_fl (hx_rem_sub x hy)
              have hdisj_align_map : (pieceOuts.map fun po => (po.1, po.2.align)).Pairwise
                  (fun a b => ∀ x ∈ a.1, x ∉ b.1) := by
                dsimp only [pieceOuts]; rw [List.map_map]; exact List.pairwise_map.mpr hdisj_pieces
              refine ⟨hx_comb_nd, fun x hx => ?_, ?_, fun x hx => ?_, fun R hR => ?_, fun x hx y hy hh => ?_⟩
              · rcases List.mem_append.mp hx with hxp | hxr
                · obtain ⟨po, hpo, hxpo⟩ := List.mem_flatMap.mp hxp
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpo
                  exact (hpall p hp).2.2.2.2.1 x ((hpiece_spec p hp).2.1 x hxpo)
                · exact hRfsub x (hx_rem_sub x hxr)
              · rwa [List.length_append, Nat.mul_add]
              · have hsplit_x : x ∈ Rfin ∨ x ∈ pieces.flatMap CarvedPiece.elems :=
                  mem_or_of_split_length hRfnd hflat_nd hRfsub
                    (fun u hu => by obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu; exact (hpall p hp).2.2.2.2.1 u hup)
                    hdisj_rf hlen_split hx
                rcases hsplit_x with hxr | hxp
                · have hnot_in : ∀ po ∈ pieceOuts.map (fun po => (po.1, po.2.align)), x ∉ po.1 := by
                    intro po hpo hxp'
                    obtain ⟨po0, hpo0, rfl⟩ := List.mem_map.mp hpo
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpo0
                    exact hdisj_rf x (List.mem_flatMap.mpr ⟨p, hp, hxp'⟩) hxr
                  rw [not_mem_findPieceAlign hnot_in]; exact halign_rem x hxr
                · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hxp
                  have hmem_map : (p.elems, (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K)
                      (fun i => if i ∈ p.K then p.β i else α i) h).align) ∈
                      pieceOuts.map (fun po => (po.1, po.2.align)) :=
                    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
                  rw [mem_findPieceAlign hmem_map hdisj_align_map hxp]
                  have hal := (hpiece_spec p hp).2.2.2.1 x hxp
                  exact ⟨hal.1, hal.2.1, fun i hi => hal.2.2 i (List.mem_append_left _ hi)⟩
              · rcases List.mem_append.mp hR with hRp | hRr
                · obtain ⟨po, hpo, hRpo⟩ := List.mem_flatMap.mp hRp
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpo
                  obtain ⟨hv, hXo, hXi, hYo, hRI⟩ := (hpiece_spec p hp).2.2.2.2.1 R hRpo
                  refine ⟨hv, fun x hx => (hpall p hp).2.2.2.2.1 x (hXo x hx), hXi, hYo, fun x hx i hi => ?_⟩
                  have hmem_map : (p.elems, (rectSchemeAux c Y' s_err hClean q_max s fuel p.elems (I ++ p.K)
                      (fun i => if i ∈ p.K then p.β i else α i) h).align) ∈
                      pieceOuts.map (fun po => (po.1, po.2.align)) :=
                    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
                  rw [mem_findPieceAlign hmem_map hdisj_align_map (hXo x hx)]; exact hRI x hx i hi
                · obtain ⟨hv, hXo, hXi, hYo, hRI⟩ := hbox_rem R hRr
                  refine ⟨hv, fun x hx => hRfsub x (hXo x hx), hXi, hYo, fun x hx i hi => ?_⟩
                  have hnot_in : ∀ po ∈ pieceOuts.map (fun po => (po.1, po.2.align)), x ∉ po.1 := by
                    intro po hpo hxp'
                    obtain ⟨po0, hpo0, rfl⟩ := List.mem_map.mp hpo
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpo0
                    exact hdisj_rf x (List.mem_flatMap.mpr ⟨p, hp, hxp'⟩) (hXo x hx)
                  rw [not_mem_findPieceAlign hnot_in]; exact hRI x hx i hi
              · have hsplit_x : x ∈ Rfin ∨ x ∈ pieces.flatMap CarvedPiece.elems :=
                  mem_or_of_split_length hRfnd hflat_nd hRfsub
                    (fun u hu => by obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu; exact (hpall p hp).2.2.2.2.1 u hup)
                    hdisj_rf hlen_split hx
                rcases hsplit_x with hxr | hxp
                · rcases hcov_rem x hxr y hy hh with hxerr | ⟨R, hRr, hxR, hyR⟩
                  · exact Or.inl (List.mem_append_right _ hxerr)
                  · exact Or.inr ⟨R, List.mem_append_right _ hRr, hxR, hyR⟩
                · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hxp
                  rcases (hpiece_spec p hp).2.2.2.2.2 x hxp y hy hh with hxerr | ⟨R, hRp, hxR, hyR⟩
                  · exact Or.inl (List.mem_append_left _
                      (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hxerr⟩))
                  · exact Or.inr ⟨R, List.mem_append_left _
                      (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hRp⟩), hxR, hyR⟩

private theorem phiTerm_zero_xerr_bound {s q_max k_err xlen Xlen : Nat}
    (hs : s = 3 * q_max + 2 * k_err) (hphi : 3 ^ s * xlen ≤ 3 ^ q_max * 2 ^ s * Xlen) :
    xlen * 2 ^ k_err ≤ Xlen := by
  have hs_eq : s = q_max + 2 * (q_max + k_err) := by omega
  have h3_s : 3 ^ s = 3 ^ q_max * 3 ^ (2 * (q_max + k_err)) := by rw [hs_eq, Nat.pow_add]
  have hphi' : 3 ^ q_max * (3 ^ (2 * (q_max + k_err)) * xlen) ≤ 3 ^ q_max * (2 ^ s * Xlen) := by
    calc 3 ^ q_max * (3 ^ (2 * (q_max + k_err)) * xlen) = 3 ^ s * xlen := by rw [h3_s, Nat.mul_assoc]
      _ ≤ 3 ^ q_max * 2 ^ s * Xlen := hphi
      _ = 3 ^ q_max * (2 ^ s * Xlen) := by ring
  have h3_cancel : 3 ^ (2 * (q_max + k_err)) * xlen ≤ 2 ^ s * Xlen :=
    Nat.le_of_mul_le_mul_left hphi' (Nat.pow_pos (by omega))
  have h9_ge_8 : 2 ^ (s + k_err) ≤ 3 ^ (2 * (q_max + k_err)) := by
    have hexp3 : s + k_err = 3 * (q_max + k_err) := by omega
    rw [hexp3, Nat.pow_mul 2 3, Nat.pow_mul 3 2]; exact Nat.pow_le_pow_left (by decide) _
  have h2_s_k : 2 ^ s * (xlen * 2 ^ k_err) ≤ 2 ^ s * Xlen := by
    calc 2 ^ s * (xlen * 2 ^ k_err) = 2 ^ (s + k_err) * xlen := by rw [Nat.pow_add]; ring
      _ ≤ 3 ^ (2 * (q_max + k_err)) * xlen := Nat.mul_le_mul_right _ h9_ge_8
      _ ≤ 2 ^ s * Xlen := h3_cancel
  exact Nat.le_of_mul_le_mul_left h2_s_k (Nat.pow_pos (by omega))

/-- **GKMP Query-Aligned Rectangle Scheme (`simplex_lemma`, Lemma 10 of GKMP STOC 2020):**
Given a `MultiConstraint c` on `N * ℓ` blocks of size `2 ^ k` (`k ≥ 150`, `400 * d + 100 < N`)
and subsets `X_B ⊆ XDom`, `Y_B : BobBox` with `(2 ^ k) ^ N ≤ 2 * X_B.length`, builds an error
split `(xerr, Y_err)` of size at most `1 / 2 ^ (2 * d * k + 1)` of full product size together with
valid `ρ`-structured `(X_inner, Y_inner)` / `(X_outer, Y_outer)` pairs and a `≤ (400 * d + 100)`
block alignment map `align` covering every `(x, y)` with `c.holds x y = true` outside error. -/
theorem simplex_lemma {N ℓ k d : Nat}
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (c : MultiConstraint N ℓ (2 ^ k))
    (X_B : List (XDom N (2 ^ k))) (hX_nd : X_B.Nodup) (hX_big : (2 ^ k) ^ N ≤ 2 * X_B.length)
    (Y_B : BobBox N ℓ (2 ^ k)) :
    ∃ (out : RectOut N ℓ (2 ^ k)) (Y_err : BobBox N ℓ (2 ^ k)),
      (∀ p, Y_err p ⊆ Y_B p ∧ (Y_err p).card ≤ 2 ^ (2 ^ k) / 2 ^ (2 * d * k + 1)) ∧
      out.xerr.Nodup ∧ (∀ x ∈ out.xerr, x ∈ X_B) ∧
      out.xerr.length ≤ (2 ^ k) ^ N / 2 ^ (2 * d * k + 1) ∧
      (∀ x ∈ X_B, (out.align x).Nodup ∧ (out.align x).length ≤ 400 * d + 100) ∧
      (∀ R ∈ out.boxes, R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) (400 * d + 100) ∧
        (∀ x ∈ R.X_outer, x ∈ X_B) ∧
        (∀ x ∈ R.X_inner, ∀ y, BobBox.mem R.Y_inner y → c.holds x y = true) ∧
        (∀ p, R.Y_outer p ⊆ Y_B p \ Y_err p) ∧
        (∀ x ∈ R.X_outer, ∀ i ∈ R.I, i ∈ out.align x)) ∧
      (∀ x ∈ X_B, ∀ y, BobBox.mem (fun p => Y_B p \ Y_err p) y → c.holds x y = true →
        x ∈ out.xerr ∨ ∃ R ∈ out.boxes, x ∈ R.X_outer ∧ BobBox.mem R.Y_outer y) := by
  classical
  let s_err := 2 ^ (2 ^ k - 2 ^ (k / 2))
  have hs_pos : 1 ≤ s_err := Nat.pow_pos (by omega)
  obtain ⟨Y_err, hYe1, hYe_clean⟩ := bobCleanup_exists hℓ (Nat.pow_pos (by omega)) c Y_B s_err hs_pos
  let Y' : BobBox N ℓ (2 ^ k) := fun p => Y_B p \ Y_err p
  let q_max := 400 * d + 100; let k_err := 2 * d * k + 1; let s := 3 * q_max + 2 * k_err
  let fuel := s * (N + 1) + N
  have hpot0 : 0 < s → (2 ^ k) ^ N ≤ 2 ^ (3 * 0 + 2 * ([] : List (Fin N)).length + 1) *
      X_B.length * (4 * 2 ^ (k / 5)) ^ (4 * ([] : List (Fin N)).length) := by intro _; simpa using hX_big
  have hspec := rectSchemeAux_spec c Y' s_err hk hN rfl hYe_clean fuel X_B [] (fun _ => ⟨0, by positivity⟩)
    0 (by simp [fuel, s, q_max, k_err]) hX_nd List.nodup_nil (by simp) (Nat.zero_le s)
    (fun _ _ _ hi => by cases hi) hpot0
  obtain ⟨hxnd, hxsub, hphi, halign, hboxes, hcov⟩ := hspec
  refine ⟨_, Y_err, ?_, hxnd, hxsub, ?_, fun x hx => ?_, hboxes, hcov⟩
  · intro p; refine ⟨(hYe1 p).1, ?_⟩
    apply Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr
    have hk_half_le : 2 ^ (k / 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (Y_err p).card * 2 ^ k_err ≤ ((2 * 2 ^ k) ^ (2 * N * ℓ) * s_err) * 2 ^ k_err :=
      Nat.mul_le_mul_right _ (hYe1 p).2
    have h2m : (2 * 2 ^ k) ^ (2 * N * ℓ) = 2 ^ ((k + 1) * (2 * N * ℓ)) := by
      have h2k1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ']
      rw [h2k1, ← Nat.pow_mul]
    have hsub_sum : 2 * (k + 1) * N * ℓ + k_err ≤ 2 ^ (k / 2) := by dsimp only [k_err]; omega
    have hexp_sum : (k + 1) * (2 * N * ℓ) + (2 ^ k - 2 ^ (k / 2)) + k_err ≤ 2 ^ k := by
      rw [show (k + 1) * (2 * N * ℓ) = 2 * (k + 1) * N * ℓ by ring]; clear * - hk_half_le hsub_sum; omega
    calc (Y_err p).card * 2 ^ k_err ≤ 2 ^ ((k + 1) * (2 * N * ℓ)) * 2 ^ (2 ^ k - 2 ^ (k / 2)) * 2 ^ k_err := by
          have hmul2 : (Y_err p).card * 2 ^ k_err ≤ (2 * 2 ^ k) ^ (2 * N * ℓ) * (s_err * 2 ^ k_err) := by
            simpa [Nat.mul_assoc] using hmul
          rw [h2m, ← Nat.mul_assoc] at hmul2; exact hmul2
      _ = 2 ^ ((k + 1) * (2 * N * ℓ) + (2 ^ k - 2 ^ (k / 2)) + k_err) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) hexp_sum
  · apply Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)) |>.mpr
    dsimp only [phiTerm] at hphi; simp only [List.length_nil, Nat.add_zero, Nat.zero_add, Nat.sub_zero] at hphi
    have hx_le_X := phiTerm_zero_xerr_bound (s := s) (q_max := q_max) (k_err := k_err) rfl hphi
    have hX_le_pow : X_B.length ≤ (2 ^ k) ^ N := by
      have hc := list_nodup_fixed_card_le (I := ([] : List (Fin N))) (α := fun _ => ⟨0, by positivity⟩)
        hX_nd List.nodup_nil (fun _ _ _ hi => by cases hi)
      dsimp only [List.length_nil, Nat.pow_zero] at hc; rw [Nat.mul_one] at hc; exact hc
    exact le_trans hx_le_X hX_le_pow
  · have h := halign x hx; exact ⟨h.1, h.2.1⟩

end SimplexLemma

