import PNP.AC02FregeWRPBarrierCore

/-!
# Depth-`6` `AC⁰[2]`-Frege `p`-Simulation of `Res(⊕)` and Explicit Separations

Building on `PNP.AC02FregeWRPBarrierCore`, this module constructs the polynomial-size
`p`-simulation of parity-extended resolution (`ParityExtendedResProof`, i.e., `Res(⊕)`) inside
depth-`6` `AC⁰[2]`-Frege (`AC02BoundedProof cnf 6`) and applies it to `gridTseitinCNF` and `WRP`.

## Main Components

1. **`AC02Builder` & Constant-Depth Combinators:**
   - Imperative-style proof builder `AC02Builder` with prefix preservation (`ac02Run_mono_get`) and
     depth-`6` derived rules (`emitOrWeaken`, `emitResolve`, `emitParityAdd`, `emitParityFromCNF`,
     `emitContraFromXor`).
2. **Polynomial `p`-Simulation (`ac02_p_simulates_resXor`):**
   - Translates every `ParityExtendedResProof cnf` over `n` variables with maximum parity-clause
     fan-in `w := maxCNFClauseLen cnf` into a depth-`6` `AC02BoundedProof cnf 6` of size
     polynomial in `π.size`, `n`, and `2 ^ w`.
3. **Concrete Exponential & Polynomial Separations:**
   - `gridTseitin_ac02_poly_refutation` & `gridTseitin_ac02_vs_dagRes_separation`: depth-`6`
     `O(m ^ 12)` `AC⁰[2]`-Frege refutations of `gridTseitinCNF` vs. `2 ^ Ω(m ^ 2)` `DAGResProof`
     lower bounds.
   - `f2LinearSystem_ac02_poly_refutation` & `wrpFixedBCNF_ac02_bounded_weight_poly_refutation`:
     polynomial-size depth-`6` refutations for bounded-width `𝔽₂` linear systems and bounded
     column-weight `wrpFixedBCNF`.
-/

namespace PNP.AC02FregeWRPBarrier

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OptimalProofSystems
open PNP.ParallelKtAndWeakProofBarrier
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF

/-! ## Section 3: Polynomial `p`-Simulation of `Res(⊕)` at Depth `6` & `DAGRes` Separation -/

/-- Incremental state for building a valid depth-`≤ d` `AC⁰[2]`-Frege derivation
whose intermediate formulas each have size at most `maxSz`. -/
structure AC02Builder {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d maxSz : Nat) where
  steps : List (AC02Step n)
  valid : ac02StepsValid cnf [] steps = true
  depth_le : ∀ φ ∈ ac02Run [] steps, φ.depth ≤ d
  size_le : ∀ φ ∈ ac02Run [] steps, φ.size ≤ maxSz

/-- Empty `AC02Builder` at any depth and formula-size bound. -/
def AC02Builder.empty {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d maxSz : Nat) :
    AC02Builder cnf d maxSz where
  steps := []
  valid := rfl
  depth_le := fun _ h => by cases h
  size_le := fun _ h => by cases h

private def ac02Get {n : Nat} (l : List (AC02Formula n)) (i : Nat) : Option (AC02Formula n) :=
  l[i]?

private theorem ac02Run_prefix {n : Nat} :
    ∀ (ss : List (AC02Step n)) (prev : List (AC02Formula n)) (i : Nat),
      i < prev.length → ac02Get (ac02Run prev ss) i = prev[i]?
  | [], _, _, _ => rfl
  | s :: ss, prev, i, hi => by
      have h := ac02Run_prefix ss (prev ++ [s.formula prev]) i (by simp; omega)
      dsimp only [ac02Get] at h ⊢
      rw [ac02Run, h, List.getElem?_append_left hi]

private theorem ac02Run_push_get {n : Nat} (steps : List (AC02Step n)) (s : AC02Step n) :
    ac02Get (ac02Run [] (steps ++ [s])) steps.length = some (s.formula (ac02Run [] steps)) := by
  dsimp only [ac02Get]
  rw [ac02Run_append, ac02Run, ac02Run,
    List.getElem?_append_right (by rw [ac02Run_length, List.length_nil, Nat.zero_add]),
    ac02Run_length, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]

private theorem ac02Run_mono_get {n : Nat} (s1 s2 : List (AC02Step n)) (i : Nat)
    (φ : AC02Formula n) (h : ac02Get (ac02Run [] s1) i = some φ) :
    ac02Get (ac02Run [] (s1 ++ s2)) i = some φ := by
  dsimp only [ac02Get] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have hp := ac02Run_prefix s2 (ac02Run [] s1) i hi
  dsimp only [ac02Get] at hp
  rw [ac02Run_append, hp, h]

/-- Append one valid step to an `AC02Builder`, returning the updated builder and new line index. -/
def AC02Builder.push {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (s : AC02Step n)
    (hv : s.isValid cnf (ac02Run [] b.steps) = true)
    (hd : (s.formula (ac02Run [] b.steps)).depth ≤ d)
    (hs : (s.formula (ac02Run [] b.steps)).size ≤ maxSz) :
    AC02Builder cnf d maxSz × Nat :=
  let b' : AC02Builder cnf d maxSz :=
    { steps := b.steps ++ [s]
      valid := by
        rw [ac02StepsValid_append, b.valid, Bool.true_and]
        dsimp only [ac02StepsValid]
        rw [hv]; rfl
      depth_le := fun φ hφ => by
        rw [ac02Run_append, ac02Run, ac02Run] at hφ
        rcases List.mem_append.mp hφ with h1 | h2
        · exact b.depth_le φ h1
        · obtain rfl := List.mem_singleton.mp h2
          exact hd
      size_le := fun φ hφ => by
        rw [ac02Run_append, ac02Run, ac02Run] at hφ
        rcases List.mem_append.mp hφ with h1 | h2
        · exact b.size_le φ h1
        · obtain rfl := List.mem_singleton.mp h2
          exact hs }
  (b', b.steps.length)

private theorem foldl_max_depth_le {n : Nat} :
    ∀ (l : List (AC02Formula n)) (acc d : Nat),
      acc ≤ d → (∀ φ ∈ l, φ.depth ≤ d) →
      l.foldl (fun a ψ => max a ψ.depth) acc ≤ d
  | [], _acc, _, hacc, _ => hacc
  | φ :: ps, acc, d, hacc, hall =>
      foldl_max_depth_le ps (max acc φ.depth) d
        (Nat.max_le.mpr ⟨hacc, hall φ List.mem_cons_self⟩)
        (fun ψ hψ => hall ψ (List.mem_cons_of_mem φ hψ))

private theorem foldl_sum_size_le {n : Nat} :
    ∀ (l : List (AC02Formula n)) (acc maxSz : Nat),
      (∀ φ ∈ l, φ.size ≤ maxSz) →
      l.foldl (fun a ψ => a + ψ.size) acc ≤ acc + l.length * maxSz
  | [], _acc, _, _ => by simp
  | φ :: ps, acc, maxSz, hall => by
      have ih := foldl_sum_size_le ps (acc + φ.size) maxSz
        (fun ψ hψ => hall ψ (List.mem_cons_of_mem φ hψ))
      have hφ := hall φ List.mem_cons_self
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- Extract a bounded-depth `AC02BoundedProof cnf d` from an `AC02Builder` whose last line is
`.orList []`. -/
def AC02Builder.toBoundedProof {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (hne : b.steps ≠ [])
    (hbot : (ac02Run [] b.steps).getD (b.steps.length - 1) (.const true) = .orList []) :
    AC02BoundedProof cnf d where
  proof :=
    { steps := b.steps
      valid := b.valid
      nonempty := hne
      last_bot := hbot }
  depth_le := foldl_max_depth_le (ac02Run [] b.steps) 0 d (Nat.zero_le d) b.depth_le

/-- Total symbol size of the `AC02BoundedProof` produced by `b.toBoundedProof` is bounded by
`b.steps.length * maxSz + 1`. -/
theorem AC02Builder.toBoundedProof_symbolSize_le {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {d maxSz : Nat} (b : AC02Builder cnf d maxSz) (hne : b.steps ≠ [])
    (hbot : (ac02Run [] b.steps).getD (b.steps.length - 1) (.const true) = .orList []) :
    (b.toBoundedProof hne hbot).proof.symbolSize ≤ b.steps.length * maxSz + 1 := by
  dsimp only [AC02Builder.toBoundedProof, AC02Proof.symbolSize]
  have h := foldl_sum_size_le (ac02Run [] b.steps) 0 maxSz b.size_le
  rw [ac02Run_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h
  omega

private def AC02Mono {n : Nat} (s₁ s₂ : List (AC02Step n)) : Prop :=
  ∀ i φ, ac02Get (ac02Run [] s₁) i = some φ → ac02Get (ac02Run [] s₂) i = some φ

private theorem ac02Mono_refl {n : Nat} (s : List (AC02Step n)) : AC02Mono s s :=
  fun _ _ h => h

private theorem ac02Mono_trans {n : Nat} {s₁ s₂ s₃ : List (AC02Step n)}
    (h₁ : AC02Mono s₁ s₂) (h₂ : AC02Mono s₂ s₃) : AC02Mono s₁ s₃ :=
  fun i φ h => h₂ i φ (h₁ i φ h)

private theorem ac02Mono_push {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (s : AC02Step n)
    (hv : s.isValid cnf (ac02Run [] b.steps) = true)
    (hd : (s.formula (ac02Run [] b.steps)).depth ≤ d)
    (hs : (s.formula (ac02Run [] b.steps)).size ≤ maxSz) :
    AC02Mono b.steps (b.push s hv hd hs).1.steps :=
  fun _ _ h => ac02Run_mono_get b.steps [s] _ _ h

private structure EmitRes {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b₀ : AC02Builder cnf d maxSz) (tgt : AC02Formula n) (bound : Nat) where
  b : AC02Builder cnf d maxSz
  idx : Nat
  mono : AC02Mono b₀.steps b.steps
  get : ac02Get (ac02Run [] b.steps) idx = some tgt
  len_le : b.steps.length ≤ bound

private structure EmitListRes {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b₀ : AC02Builder cnf d maxSz) (fs : List (AC02Formula n)) (tgt : AC02Formula n) (bound : Nat) where
  b : AC02Builder cnf d maxSz
  idxs : List Nat
  mono : AC02Mono b₀.steps b.steps
  len_eq : idxs.length = fs.length
  himp : ∀ p ∈ idxs.zip fs, ac02Get (ac02Run [] b.steps) p.1 = some (p.2.imp tgt)
  len_le : b.steps.length ≤ bound

private theorem litToAC02_size {n : Nat} (l : Lit n) : (litToAC02 l).size ≤ 2 := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litToAC02, AC02Formula.size]

private theorem depth_orList_le {n : Nat} {fs : List (AC02Formula n)} {k : Nat}
    (h : ∀ f ∈ fs, f.depth ≤ k) : (AC02Formula.orList fs).depth ≤ k + 1 := by
  simp only [AC02Formula.depth]
  have hf : ∀ xs : List (AC02Formula n),
      (∀ f ∈ xs, f.depth ≤ k) → AC02Formula.depth.maxDepth xs ≤ k := by
    intro xs hxs
    induction xs with
    | nil => exact Nat.zero_le k
    | cons x xs ih =>
        exact Nat.max_le.mpr ⟨hxs x List.mem_cons_self, ih fun f hf => hxs f (List.mem_cons_of_mem x hf)⟩
  have hle := hf fs h; omega

private theorem size_orList_le {n : Nat} (fs : List (AC02Formula n)) :
    (AC02Formula.orList fs).size = 1 + AC02Formula.size.sumSize fs := rfl

private theorem sumSize_append_singleton {n : Nat} :
    ∀ (xs : List (AC02Formula n)) (x : AC02Formula n),
      AC02Formula.size.sumSize (xs ++ [x]) = AC02Formula.size.sumSize xs + x.size
  | [], x => by simp [AC02Formula.size.sumSize]
  | a :: xs, x => by simp [AC02Formula.size.sumSize, sumSize_append_singleton xs x]; omega

private theorem sumSize_le_of_all {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (M : Nat), (∀ f ∈ fs, f.size ≤ M) →
      AC02Formula.size.sumSize fs ≤ fs.length * M
  | [], _, _ => Nat.zero_le _
  | f :: fs, M, h => by
      have ih := sumSize_le_of_all fs M (fun g hg => h g (List.mem_cons_of_mem f hg))
      have hf := h f List.mem_cons_self
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem depth_imp_le {n : Nat} (φ ψ : AC02Formula n) :
    (φ.imp ψ).depth = max (φ.depth + 1) (ψ.depth + 1) := by
  simp only [AC02Formula.imp, AC02Formula.depth, AC02Formula.depth.maxDepth, Nat.max_zero]
  rw [← Nat.add_max_add_left, Nat.add_comm 1 φ.depth, Nat.add_comm 1 ψ.depth]

private theorem size_imp_eq {n : Nat} (φ ψ : AC02Formula n) :
    (φ.imp ψ).size = φ.size + ψ.size + 2 := by
  simp only [AC02Formula.imp, AC02Formula.size, AC02Formula.size.sumSize]
  omega

private theorem depth_imp_le_of {n : Nat} {φ ψ : AC02Formula n} {d : Nat}
    (h1 : φ.depth + 1 ≤ d) (h2 : ψ.depth + 1 ≤ d) : (φ.imp ψ).depth ≤ d := by
  rw [depth_imp_le]; exact Nat.max_le.mpr ⟨h1, h2⟩

private theorem size_imp_le_of {n : Nat} {φ ψ : AC02Formula n} {M : Nat}
    (h : φ.size + ψ.size + 2 ≤ M) : (φ.imp ψ).size ≤ M := by
  rw [size_imp_eq]; exact h

private theorem xorEqFormula_depth_le {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool)
    (h : ∀ f ∈ fs, f.depth = 0) : (xorEqFormula fs rhs).depth ≤ 1 := by
  have hm : ∀ xs : List (AC02Formula n),
      (∀ f ∈ xs, f.depth = 0) → AC02Formula.depth.maxDepth xs = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [AC02Formula.depth.maxDepth, hxs x List.mem_cons_self,
          ih (fun f hf => hxs f (List.mem_cons_of_mem x hf)), Nat.max_self]
  cases rhs <;>
    simp only [xorEqFormula, Bool.false_eq_true, ↓reduceIte, AC02Formula.depth, hm fs h] <;> omega

private theorem xorEqFormula_size_le {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool)
    (h : ∀ f ∈ fs, f.size = 1) : (xorEqFormula fs rhs).size ≤ fs.length + 2 := by
  have hs : ∀ xs : List (AC02Formula n),
      (∀ f ∈ xs, f.size = 1) → AC02Formula.size.sumSize xs = xs.length := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [AC02Formula.size.sumSize, List.length_cons,
          hxs x List.mem_cons_self, ih (fun f hf => hxs f (List.mem_cons_of_mem x hf))]
        omega
  cases rhs <;>
    simp only [xorEqFormula, Bool.false_eq_true, ↓reduceIte, AC02Formula.size, hs fs h] <;>
    omega

private theorem xorEq_vars_depth_le {n : Nat} (vs : List (Fin n)) (rhs : Bool) :
    (xorEqFormula (vs.map AC02Formula.var) rhs).depth ≤ 1 :=
  xorEqFormula_depth_le _ _ fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl

private theorem xorEq_vars_size_le {n : Nat} (vs : List (Fin n)) (rhs : Bool) :
    (xorEqFormula (vs.map AC02Formula.var) rhs).size ≤ vs.length + 2 := by
  have h := xorEqFormula_size_le (vs.map (AC02Formula.var (n := n))) rhs fun f hf => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  rwa [List.length_map] at h

private theorem clauseToAC02_size {n : Nat} (c : PigeonholeTreeResolution.Clause n) :
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02]
  rw [size_orList_le]
  have h := sumSize_le_of_all (c.map litToAC02) 2 fun f hf => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    exact litToAC02_size l
  rw [List.length_map] at h
  omega

private structure ChainBounds {n : Nat} (A B C : AC02Formula n) (d maxSz : Nat) : Prop where
  dAB : (A.imp B).depth ≤ d
  dBC : (B.imp C).depth ≤ d
  dABC : (A.imp (B.imp C)).depth ≤ d
  dK : ((B.imp C).imp (A.imp (B.imp C))).depth ≤ d
  dAC : (A.imp C).depth ≤ d
  dComp : ((A.imp B).imp (A.imp C)).depth ≤ d
  dS : ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).depth ≤ d
  sAB : (A.imp B).size ≤ maxSz
  sBC : (B.imp C).size ≤ maxSz
  sK : ((B.imp C).imp (A.imp (B.imp C))).size ≤ maxSz
  sABC : (A.imp (B.imp C)).size ≤ maxSz
  sS : ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).size ≤ maxSz
  sComp : ((A.imp B).imp (A.imp C)).size ≤ maxSz
  sAC : (A.imp C).size ≤ maxSz

private theorem chain_bounds {n : Nat} (A B C : AC02Formula n) {d maxSz : Nat}
    (hd : max (A.depth + 3) (max (B.depth + 3) (C.depth + 3)) ≤ d)
    (hs : 4 * A.size + 4 * B.size + 4 * C.size + 24 ≤ maxSz) :
    ChainBounds A B C d maxSz := by
  simp only [Nat.max_le] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [depth_imp_le, Nat.max_le]; omega)
    | (simp only [size_imp_eq]; omega)

private def pushMP {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (i j : Nat) (A B : AC02Formula n)
    (hi : ac02Get (ac02Run [] b.steps) i = some A)
    (hj : ac02Get (ac02Run [] b.steps) j = some (A.imp B))
    (hd : B.depth ≤ d) (hs : B.size ≤ maxSz) :
    EmitRes b B (b.steps.length + 1) := by
  have hv : (AC02Step.mp i j).isValid cnf (ac02Run [] b.steps) = true := by
    dsimp only [AC02Step.isValid, ac02Get] at hi hj ⊢; rw [hi, hj]; exact decide_eq_true rfl
  have hf : (AC02Step.mp i j).formula (ac02Run [] b.steps) = B := by
    dsimp only [AC02Step.formula, ac02Get] at hj ⊢; rw [hj]; rfl
  let r := b.push (.mp i j) hv (hf ▸ hd) (hf ▸ hs)
  exact ⟨r.1, r.2, ac02Mono_push b _ _ _ _, hf ▸ ac02Run_push_get _ _,
    by simp [r, AC02Builder.push]⟩

/-- Append modus-ponens chain `A → B`, `B → C` ⊢ `A → C` in 5 steps. -/
private def emitChainImp {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (A B C : AC02Formula n) (iAB iBC : Nat)
    (hAB : ac02Get (ac02Run [] b.steps) iAB = some (A.imp B))
    (hBC : ac02Get (ac02Run [] b.steps) iBC = some (B.imp C))
    (hd : max (A.depth + 3) (max (B.depth + 3) (C.depth + 3)) ≤ d)
    (hs : 4 * A.size + 4 * B.size + 4 * C.size + 24 ≤ maxSz) :
    EmitRes b (A.imp C) (b.steps.length + 5) :=
  have hB := chain_bounds A B C hd hs
  let r1 := b.push (.axK (B.imp C) A) rfl hB.dK hB.sK
  let r2 := pushMP r1.1 iBC r1.2 (B.imp C) (A.imp (B.imp C))
    (ac02Run_mono_get _ _ _ _ hBC) (ac02Run_push_get _ _) hB.dABC hB.sABC
  let r3 := r2.b.push (.axS A B C) rfl hB.dS hB.sS
  let r4 := pushMP r3.1 r2.idx r3.2 (A.imp (B.imp C)) ((A.imp B).imp (A.imp C))
    (ac02Mono_push r2.b _ _ _ _ _ _ r2.get) (ac02Run_push_get _ _) hB.dComp hB.sComp
  let r5 := pushMP r4.b iAB r4.idx (A.imp B) (A.imp C)
    (r4.mono _ _ (ac02Mono_push r2.b _ _ _ _ _ _ (r2.mono _ _ (ac02Mono_push b _ _ _ _ _ _ hAB))))
    r4.get hB.dAC hB.sAC
  ⟨r5.b, r5.idx,
    ac02Mono_trans (ac02Mono_push b _ _ _ _)
      (ac02Mono_trans r2.mono (ac02Mono_trans (ac02Mono_push r2.b _ _ _ _) (ac02Mono_trans r4.mono r5.mono))),
    r5.get, by
      have h1 : r1.1.steps.length = b.steps.length + 1 := by simp [r1, AC02Builder.push]
      have h3 : r3.1.steps.length = r2.b.steps.length + 1 := by simp [r3, AC02Builder.push]
      have := r2.len_le; have := r4.len_le; have := r5.len_le; omega⟩

private structure LEMBounds {n : Nat} (φ : AC02Formula n) (d maxSz : Nat) : Prop where
  d1 : (φ.imp φ).depth ≤ d
  d2 : (φ.imp (φ.imp φ)).depth ≤ d
  d3 : (φ.imp ((φ.imp φ).imp φ)).depth ≤ d
  d4 : ((φ.imp (φ.imp φ)).imp (φ.imp φ)).depth ≤ d
  d5 : ((φ.imp ((φ.imp φ).imp φ)).imp ((φ.imp (φ.imp φ)).imp (φ.imp φ))).depth ≤ d
  s3 : (φ.imp ((φ.imp φ).imp φ)).size ≤ maxSz
  s5 : ((φ.imp ((φ.imp φ).imp φ)).imp ((φ.imp (φ.imp φ)).imp (φ.imp φ))).size ≤ maxSz
  s4 : ((φ.imp (φ.imp φ)).imp (φ.imp φ)).size ≤ maxSz
  s2 : (φ.imp (φ.imp φ)).size ≤ maxSz
  s1 : (φ.imp φ).size ≤ maxSz

private theorem lem_bounds {n : Nat} (φ : AC02Formula n) {d maxSz : Nat}
    (hd : φ.depth + 4 ≤ d) (hs : 10 * φ.size + 30 ≤ maxSz) : LEMBounds φ d maxSz := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [depth_imp_le, Nat.max_le]; omega)
    | (simp only [size_imp_eq]; omega)

/-- Derive `φ.imp φ = .orList [.neg φ, φ]` in 5 steps via `S K K`. -/
private def emitLEM {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (φ : AC02Formula n)
    (hd : φ.depth + 4 ≤ d) (hs : 10 * φ.size + 30 ≤ maxSz) :
    EmitRes b (φ.imp φ) (b.steps.length + 5) :=
  have hB := lem_bounds φ hd hs
  let r1 := b.push (.axS φ (φ.imp φ) φ) rfl hB.d5 hB.s5
  let r2 := r1.1.push (.axK φ (φ.imp φ)) rfl hB.d3 hB.s3
  let r3 := pushMP r2.1 r2.2 r1.2 (φ.imp ((φ.imp φ).imp φ)) ((φ.imp (φ.imp φ)).imp (φ.imp φ))
    (ac02Run_push_get _ _) (ac02Run_mono_get _ _ _ _ (ac02Run_push_get _ _)) hB.d4 hB.s4
  let r4 := r3.b.push (.axK φ φ) rfl hB.d2 hB.s2
  let r5 := pushMP r4.1 r4.2 r3.idx (φ.imp (φ.imp φ)) (φ.imp φ)
    (ac02Run_push_get _ _) (ac02Run_mono_get _ _ _ _ r3.get) hB.d1 hB.s1
  ⟨r5.b, r5.idx,
    ac02Mono_trans (ac02Mono_push b _ _ _ _)
      (ac02Mono_trans (ac02Mono_push r1.1 _ _ _ _)
        (ac02Mono_trans r3.mono (ac02Mono_trans (ac02Mono_push r3.b _ _ _ _) r5.mono))),
    r5.get, by
      have h12 : r2.1.steps.length = b.steps.length + 2 := by simp [r1, r2, AC02Builder.push]
      have h4 : r4.1.steps.length = r3.b.steps.length + 1 := by simp [r4, AC02Builder.push]
      have := r3.len_le; have := r5.len_le; omega⟩

private theorem findIdx_mem_getD {α : Type} [DecidableEq α] (gs : List α) (f defv : α)
    (hf : f ∈ gs) :
    let k := gs.findIdx (fun g => decide (g = f))
    k < gs.length ∧ gs.getD k defv = f := by
  induction gs with
  | nil => cases hf
  | cons g gs ih =>
      by_cases hgf : g = f
      · subst hgf; simp [List.findIdx_cons]
      · have hmem : f ∈ gs := by
          rcases List.mem_cons.mp hf with rfl | hm
          · exact absurd rfl hgf
          · exact hm
        have hd : decide (g = f) = false := decide_eq_false hgf
        obtain ⟨h1, h2⟩ := ih hmem
        simp only [List.findIdx_cons, hd, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.succ_lt_succ_iff, List.getD_cons_succ]
        exact ⟨h1, h2⟩

private def emitOrCases {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (i : Nat) (fs : List (AC02Formula n)) (ψ : AC02Formula n)
    (hi : ac02Get (ac02Run [] b.steps) i = some (.orList fs))
    (idxs : List Nat) (hlen : idxs.length = fs.length)
    (himp : ∀ p ∈ idxs.zip fs, ac02Get (ac02Run [] b.steps) p.1 = some (p.2.imp ψ))
    (hd : ψ.depth ≤ d) (hs : ψ.size ≤ maxSz) :
    EmitRes b ψ (b.steps.length + 1) := by
  have hv : (AC02Step.orCases i idxs ψ).isValid cnf (ac02Run [] b.steps) = true := by
    dsimp only [AC02Step.isValid, ac02Get] at hi himp ⊢
    simp only [hi, decide_eq_true hlen, Bool.true_and, List.all_eq_true]
    intro p hp; exact decide_eq_true (himp p hp)
  have hf : (AC02Step.orCases i idxs ψ).formula (ac02Run [] b.steps) = ψ := rfl
  let r := b.push (.orCases i idxs ψ) hv (hf ▸ hd) (hf ▸ hs)
  exact ⟨r.1, r.2, ac02Mono_push b _ _ _ _, hf ▸ ac02Run_push_get _ _,
    by simp [r, AC02Builder.push]⟩

private def emitOrIntroList {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (fs gs : List (AC02Formula n))
    (hsub : ∀ f ∈ fs, f ∈ gs)
    (hd : ∀ f ∈ fs, (f.imp (.orList gs)).depth ≤ d)
    (hs : ∀ f ∈ fs, (f.imp (.orList gs)).size ≤ maxSz) :
    EmitListRes b fs (.orList gs) (b.steps.length + fs.length) := by
  induction fs generalizing b with
  | nil => exact ⟨b, [], ac02Mono_refl _, rfl, (fun _ h => by cases h), Nat.le_refl _⟩
  | cons f fs ih =>
      have hf_gs : f ∈ gs := hsub f List.mem_cons_self
      let k := gs.findIdx (fun g => decide (g = f))
      have hfg := findIdx_mem_getD gs f (.const false) hf_gs
      have hf_eq : (AC02Step.axOrIntro gs k).formula (ac02Run [] b.steps) = f.imp (.orList gs) := by
        have hk_lt : k < gs.length := hfg.1; have hk_gd : gs.getD k (.const false) = f := hfg.2
        dsimp only [AC02Step.formula]; simp only [hk_lt, ↓reduceIte, hk_gd]
      let r1 := b.push (.axOrIntro gs k) rfl
        (hf_eq ▸ hd f List.mem_cons_self) (hf_eq ▸ hs f List.mem_cons_self)
      have hr1 : ac02Get (ac02Run [] r1.1.steps) r1.2 = some (f.imp (.orList gs)) := by
        rw [← hf_eq]; exact ac02Run_push_get _ _
      let ihRes := ih r1.1
        (fun g hg => hsub g (List.mem_cons_of_mem f hg))
        (fun g hg => hd g (List.mem_cons_of_mem f hg))
        (fun g hg => hs g (List.mem_cons_of_mem f hg))
      refine ⟨ihRes.b, r1.2 :: ihRes.idxs, ac02Mono_trans (ac02Mono_push b _ _ _ _) ihRes.mono,
        by simp [ihRes.len_eq], fun p hp => ?_, ?_⟩
      · rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ihRes.mono _ _ hr1
        · exact ihRes.himp p hp'
      · have hr1len : r1.1.steps.length = b.steps.length + 1 := by simp [r1, AC02Builder.push]
        have hlen := ihRes.len_le
        simp only [List.length_cons]; omega

/-- Weaken `.orList fs` to `.orList gs` when `fs ⊆ gs` in `≤ fs.length + 1` steps. -/
private def emitOrWeaken {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (i : Nat) (fs gs : List (AC02Formula n))
    (hi : ac02Get (ac02Run [] b.steps) i = some (.orList fs))
    (hsub : ∀ f ∈ fs, f ∈ gs)
    (hd_imp : ∀ f ∈ fs, (f.imp (.orList gs)).depth ≤ d)
    (hs_imp : ∀ f ∈ fs, (f.imp (.orList gs)).size ≤ maxSz)
    (hd_gs : (AC02Formula.orList gs).depth ≤ d)
    (hs_gs : (AC02Formula.orList gs).size ≤ maxSz) :
    EmitRes b (.orList gs) (b.steps.length + fs.length + 1) :=
  let r1 := emitOrIntroList b fs gs hsub hd_imp hs_imp
  let r2 := emitOrCases r1.b i fs (.orList gs) (r1.mono _ _ hi) r1.idxs r1.len_eq r1.himp hd_gs hs_gs
  ⟨r2.b, r2.idx, ac02Mono_trans r1.mono r2.mono, r2.get,
    Nat.le_trans r2.len_le (Nat.add_le_add_right r1.len_le 1)⟩

private def emitLiftImpOrIntro {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (fs gs : List (AC02Formula n)) (pv : AC02Formula n)
    (hsub : ∀ f ∈ fs, f ∈ gs)
    (hd : ∀ f ∈ fs, max (f.depth + 3) (max ((AC02Formula.orList gs).depth + 3)
        ((pv.imp (.orList gs)).depth + 3)) ≤ d)
    (hs : ∀ f ∈ fs, 4 * f.size + 4 * (AC02Formula.orList gs).size +
        4 * (pv.imp (.orList gs)).size + 24 ≤ maxSz) :
    EmitListRes b fs (pv.imp (.orList gs)) (b.steps.length + 7 * fs.length) := by
  induction fs generalizing b with
  | nil => exact ⟨b, [], ac02Mono_refl _, rfl, (fun _ h => by cases h), Nat.le_refl _⟩
  | cons f fs ih =>
      let target := AC02Formula.orList gs
      let C := pv.imp target
      have hB := chain_bounds f target C (hd f List.mem_cons_self) (hs f List.mem_cons_self)
      have hf_gs : f ∈ gs := hsub f List.mem_cons_self
      let k := gs.findIdx (fun g => decide (g = f))
      have hfg := findIdx_mem_getD gs f (.const false) hf_gs
      have hf_eq : (AC02Step.axOrIntro gs k).formula (ac02Run [] b.steps) = f.imp target := by
        have hk_lt : k < gs.length := hfg.1; have hk_gd : gs.getD k (.const false) = f := hfg.2
        dsimp only [AC02Step.formula, target]; simp only [hk_lt, ↓reduceIte, hk_gd]
      let r1 := b.push (.axOrIntro gs k) rfl (hf_eq ▸ hB.dAB) (hf_eq ▸ hB.sAB)
      have hr1 : ac02Get (ac02Run [] r1.1.steps) r1.2 = some (f.imp target) := by
        rw [← hf_eq]; exact ac02Run_push_get _ _
      let r2 := r1.1.push (.axK target pv) rfl hB.dBC hB.sBC
      let r3 := emitChainImp r2.1 f target C r1.2 r2.2
        (ac02Run_mono_get _ _ _ _ hr1) (ac02Run_push_get _ _) (hd f List.mem_cons_self)
        (hs f List.mem_cons_self)
      let ihRes := ih r3.b
        (fun g hg => hsub g (List.mem_cons_of_mem f hg))
        (fun g hg => hd g (List.mem_cons_of_mem f hg))
        (fun g hg => hs g (List.mem_cons_of_mem f hg))
      refine ⟨ihRes.b, r3.idx :: ihRes.idxs,
        ac02Mono_trans (ac02Mono_push b _ _ _ _)
          (ac02Mono_trans (ac02Mono_push r1.1 _ _ _ _) (ac02Mono_trans r3.mono ihRes.mono)),
        by simp [ihRes.len_eq], fun p hp => ?_, ?_⟩
      · rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ihRes.mono _ _ r3.get
        · exact ihRes.himp p hp'
      · have h12 : r2.1.steps.length = b.steps.length + 2 := by simp [r1, r2, AC02Builder.push]
        have h3 := r3.len_le
        have h4 := ihRes.len_le
        simp only [List.length_cons]; omega

private theorem foldl_max_elem_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)) (acc : Nat),
      ∀ f ∈ xs, f.size ≤ xs.foldl (fun a g => max a g.size) acc := by
  have hmono : ∀ (ys : List (AC02Formula n)) (a : Nat),
      a ≤ ys.foldl (fun m g => max m g.size) a := by
    intro ys
    induction ys with
    | nil => intro a; exact Nat.le_refl a
    | cons y ys ihy => intro a; exact Nat.le_trans (Nat.le_max_left a y.size) (ihy (max a y.size))
  intro xs
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
      intro acc f hf
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right acc f.size) (hmono xs (max acc f.size))
      · exact ih (max acc x.size) f hrest

private structure ResolveListBounds {n : Nat} (pv target C : AC02Formula n) (fs : List (AC02Formula n))
    (d maxSz : Nat) : Prop where
  dNegImpC : (pv.neg.imp C).depth ≤ d
  sNegImpC : (pv.neg.imp C).size ≤ maxSz
  dC : C.depth ≤ d
  sC : C.size ≤ maxSz
  dTgt : target.depth ≤ d
  sTgt : target.size ≤ maxSz
  dLift : ∀ f ∈ fs, max (f.depth + 3) (max (target.depth + 3) (C.depth + 3)) ≤ d
  sLift : ∀ f ∈ fs, 4 * f.size + 4 * target.size + 4 * C.size + 24 ≤ maxSz
  dIntro : ∀ f ∈ fs, (f.imp target).depth ≤ d
  sIntro : ∀ f ∈ fs, (f.imp target).size ≤ maxSz

private theorem resolveList_bounds {n : Nat} (pv : AC02Formula n) (fs : List (AC02Formula n)) {d maxSz : Nat}
    (hpv : pv.depth = 0) (hfs_d : ∀ f ∈ fs, f.depth ≤ 2) (htgt_d : (AC02Formula.orList fs).depth ≤ 2) (hd6 : 6 ≤ d)
    (hs_b : 8 * (AC02Formula.orList fs).size + 4 * pv.size +
      4 * (fs.foldl (fun a f => max a f.size) 0) + 40 ≤ maxSz) :
    ResolveListBounds pv (.orList fs) (pv.imp (.orList fs)) fs d maxSz := by
  have hC_d : (pv.imp (.orList fs)).depth ≤ 3 := by
    simp only [depth_imp_le, hpv, Nat.max_le]; omega
  have hC_sz : (pv.imp (.orList fs)).size = pv.size + (AC02Formula.orList fs).size + 2 := size_imp_eq pv _
  have hnpv_d : pv.neg.depth = 0 := by simp [AC02Formula.depth, hpv]
  have hnpv_s : pv.neg.size = 1 + pv.size := rfl
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [depth_imp_le, hnpv_d, Nat.max_le]; omega
  · simp only [size_imp_eq, hnpv_s, hC_sz]; omega
  · intro f hf; have := hfs_d f hf; simp only [Nat.max_le]; omega
  · intro f hf; have := foldl_max_elem_le fs 0 f hf; simp only [hC_sz]; omega
  · intro f hf; have := hfs_d f hf; simp only [depth_imp_le, Nat.max_le]; omega
  · intro f hf; have := foldl_max_elem_le fs 0 f hf; simp only [size_imp_eq]; omega

/-- Resolve `.orList (pv :: fs)` and `.orList (pv.neg :: fs)` into `.orList fs`. -/
private def emitResolveList {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (pv : AC02Formula n) (fs : List (AC02Formula n))
    (iPos iNeg : Nat)
    (hPos : ac02Get (ac02Run [] b.steps) iPos = some (.orList (pv :: fs)))
    (hNeg : ac02Get (ac02Run [] b.steps) iNeg = some (.orList (pv.neg :: fs)))
    (hpv : pv.depth = 0)
    (hfs_d : ∀ f ∈ fs, f.depth ≤ 2)
    (htgt_d : (AC02Formula.orList fs).depth ≤ 2)
    (hd6 : 6 ≤ d)
    (hs_b : 8 * (AC02Formula.orList fs).size + 4 * pv.size +
        4 * (fs.foldl (fun a f => max a f.size) 0) + 40 ≤ maxSz) :
    EmitRes b (.orList fs) (b.steps.length + 8 * fs.length + 3) :=
  let target := AC02Formula.orList fs
  let C := pv.imp target
  have hB := resolveList_bounds pv fs hpv hfs_d htgt_d hd6 hs_b
  let r1 := b.push (.axExFalso pv target) rfl hB.dNegImpC hB.sNegImpC
  have hr1 : ac02Get (ac02Run [] r1.1.steps) r1.2 = some (pv.neg.imp C) := ac02Run_push_get _ _
  let r2 := emitLiftImpOrIntro r1.1 fs fs pv (fun _ h => h) hB.dLift hB.sLift
  have himpNeg : ∀ p ∈ (r1.2 :: r2.idxs).zip (pv.neg :: fs),
      ac02Get (ac02Run [] r2.b.steps) p.1 = some (p.2.imp C) := by
    intro p hp; rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact r2.mono _ _ hr1
    · exact r2.himp p hp'
  let r3 := emitOrCases r2.b iNeg (pv.neg :: fs) C
    (r2.mono _ _ (ac02Mono_push b _ _ _ _ _ _ hNeg)) (r1.2 :: r2.idxs) (by simp [r2.len_eq])
    himpNeg hB.dC hB.sC
  let r4 := emitOrIntroList r3.b fs fs (fun _ h => h) hB.dIntro hB.sIntro
  have himpPos : ∀ p ∈ (r3.idx :: r4.idxs).zip (pv :: fs),
      ac02Get (ac02Run [] r4.b.steps) p.1 = some (p.2.imp target) := by
    intro p hp; rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact r4.mono _ _ r3.get
    · exact r4.himp p hp'
  let r5 := emitOrCases r4.b iPos (pv :: fs) target
    (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (ac02Mono_push b _ _ _ _ _ _ hPos))))
    (r3.idx :: r4.idxs) (by simp [r4.len_eq]) himpPos hB.dTgt hB.sTgt
  have h1 : r1.1.steps.length = b.steps.length + 1 := by simp [r1, AC02Builder.push]
  ⟨r5.b, r5.idx,
    ac02Mono_trans (ac02Mono_push b _ _ _ _)
      (ac02Mono_trans r2.mono (ac02Mono_trans r3.mono (ac02Mono_trans r4.mono r5.mono))),
    r5.get,
    by have := r2.len_le; have := r3.len_le; have := r4.len_le; have := r5.len_le; omega⟩

private structure ContraXorBounds {n : Nat} (d maxSz : Nat) : Prop where
  dNil : (AC02Step.xorNil (n := n).formula []).depth ≤ d
  sNil : (AC02Step.xorNil (n := n).formula []).size ≤ maxSz
  dEx : ((AC02Formula.xorList ([] : List (AC02Formula n))).neg.imp
    ((AC02Formula.xorList []).imp (.orList []))).depth ≤ d
  sEx : ((AC02Formula.xorList ([] : List (AC02Formula n))).neg.imp
    ((AC02Formula.xorList []).imp (.orList []))).size ≤ maxSz
  dImp : ((AC02Formula.xorList ([] : List (AC02Formula n))).imp (.orList [])).depth ≤ d
  sImp : ((AC02Formula.xorList ([] : List (AC02Formula n))).imp (.orList [])).size ≤ maxSz
  dBot : (AC02Formula.orList ([] : List (AC02Formula n))).depth ≤ d
  sBot : (AC02Formula.orList ([] : List (AC02Formula n))).size ≤ maxSz

private theorem contraXor_bounds {n : Nat} {d maxSz : Nat} (hd4 : 4 ≤ d) (hs16 : 16 ≤ maxSz) :
    ContraXorBounds (n := n) d maxSz := by
  have h1 : (AC02Formula.xorList ([] : List (AC02Formula n))).depth = 1 := rfl
  have h2 : (AC02Formula.xorList ([] : List (AC02Formula n))).neg.depth = 1 := rfl
  have h3 : (AC02Formula.orList ([] : List (AC02Formula n))).depth = 1 := rfl
  have s1 : (AC02Formula.xorList ([] : List (AC02Formula n))).size = 1 := rfl
  have s2 : (AC02Formula.xorList ([] : List (AC02Formula n))).neg.size = 2 := rfl
  have s3 : (AC02Formula.orList ([] : List (AC02Formula n))).size = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · simp [AC02Step.formula, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  · simp [AC02Step.formula, AC02Formula.size, AC02Formula.size.sumSize]; omega
  · simp only [depth_imp_le, h1, h2, h3, Nat.max_le]; omega
  · simp only [size_imp_eq, s1, s2, s3]; omega
  · simp only [depth_imp_le, h1, h3, Nat.max_le]; omega
  · simp only [size_imp_eq, s1, s3]; omega

/-- Derive `.orList []` (`⊥`) in 4 steps from `.xorList []`. -/
private def emitContraFromXor {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (i : Nat)
    (hi : ac02Get (ac02Run [] b.steps) i = some (xorEqFormula [] true))
    (hd4 : 4 ≤ d) (hs16 : 16 ≤ maxSz) :
    EmitRes b (.orList []) (b.steps.length + 4) :=
  let xnil : AC02Formula n := .xorList []
  let bot : AC02Formula n := .orList []
  have hB := contraXor_bounds (n := n) hd4 hs16
  let r1 := b.push .xorNil rfl hB.dNil hB.sNil
  let r2 := r1.1.push (.axExFalso xnil bot) rfl hB.dEx hB.sEx
  let r3 := pushMP r2.1 r1.2 r2.2 xnil.neg (xnil.imp bot)
    (ac02Run_mono_get _ _ _ _ (ac02Run_push_get _ _)) (ac02Run_push_get _ _) hB.dImp hB.sImp
  let r4 := pushMP r3.b i r3.idx xnil bot
    (r3.mono _ _ (ac02Mono_push r1.1 _ _ _ _ _ _ (ac02Mono_push b _ _ _ _ _ _ hi)))
    r3.get hB.dBot hB.sBot
  ⟨r4.b, r4.idx,
    ac02Mono_trans (ac02Mono_push b _ _ _ _)
      (ac02Mono_trans (ac02Mono_push r1.1 _ _ _ _) (ac02Mono_trans r3.mono r4.mono)),
    r4.get,
    Nat.le_trans r4.len_le (Nat.add_le_add_right
      (Nat.le_trans r3.len_le (by simp [r1, r2, AC02Builder.push])) 1)⟩

private theorem foldl_max_size_le_of_all {n : Nat} (xs : List (AC02Formula n)) (M : Nat)
    (h : ∀ f ∈ xs, f.size ≤ M) : xs.foldl (fun a f => max a f.size) 0 ≤ M := by
  suffices gen : ∀ (ys : List (AC02Formula n)) (acc : Nat),
      acc ≤ M → (∀ f ∈ ys, f.size ≤ M) → ys.foldl (fun a f => max a f.size) acc ≤ M from
    gen xs 0 (Nat.zero_le M) h
  intro ys
  induction ys with
  | nil => intro acc ha _; exact ha
  | cons y ys ih =>
      intro acc ha hy
      exact ih (max acc y.size) (Nat.max_le.mpr ⟨ha, hy y List.mem_cons_self⟩)
        (fun f hf => hy f (List.mem_cons_of_mem y hf))

private structure ResolveBounds {n : Nat} (pv : AC02Formula n) (fs : List (AC02Formula n))
    (cL cR : PigeonholeTreeResolution.Clause n) (d maxSz : Nat) : Prop where
  dFs : ∀ f ∈ fs, f.depth ≤ 2
  dOrFs : (AC02Formula.orList fs).depth ≤ 2
  dGsL : (AC02Formula.orList (pv :: fs)).depth ≤ d
  sGsL : (AC02Formula.orList (pv :: fs)).size ≤ maxSz
  dGsR : (AC02Formula.orList (pv.neg :: fs)).depth ≤ d
  sGsR : (AC02Formula.orList (pv.neg :: fs)).size ≤ maxSz
  impL : ∀ f ∈ cL.map litToAC02,
    (f.imp (.orList (pv :: fs))).depth ≤ d ∧ (f.imp (.orList (pv :: fs))).size ≤ maxSz
  impR : ∀ f ∈ cR.map litToAC02,
    (f.imp (.orList (pv.neg :: fs))).depth ≤ d ∧ (f.imp (.orList (pv.neg :: fs))).size ≤ maxSz
  sRes : 8 * (AC02Formula.orList fs).size + 4 * pv.size +
    4 * (fs.foldl (fun a f => max a f.size) 0) + 40 ≤ maxSz

private theorem resolve_bounds {n : Nat} (v : Fin n) (cL cR c : PigeonholeTreeResolution.Clause n)
    {d maxSz : Nat} (hd6 : 6 ≤ d) (hs_b : 8 * (2 * c.length + 3) + 64 ≤ maxSz) :
    ResolveBounds (.var v) (c.map litToAC02) cL cR d maxSz := by
  let pv : AC02Formula n := .var v
  let fs := c.map litToAC02
  have hfs_d : ∀ f ∈ fs, f.depth ≤ 2 := fun f hf => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_trans (litToAC02_depth l).le (by omega)
  have hfs_sz : ∀ f ∈ fs, f.size ≤ 2 := fun f hf => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact litToAC02_size l
  have hfs_or_d : (AC02Formula.orList fs).depth ≤ 2 :=
    Nat.le_trans (depth_orList_le (k := 0) fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact (litToAC02_depth l).le) (by omega)
  have hfs_or_sz : (AC02Formula.orList fs).size ≤ 2 * c.length + 1 := clauseToAC02_size c
  have hL_d : (AC02Formula.orList (pv :: fs)).depth ≤ 1 := depth_orList_le fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf'
    · rfl
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf'; exact (litToAC02_depth l).le
  have hR_d : (AC02Formula.orList (pv.neg :: fs)).depth ≤ 1 := depth_orList_le fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf'
    · rfl
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf'; exact (litToAC02_depth l).le
  have hL_sz : (AC02Formula.orList (pv :: fs)).size ≤ 2 * c.length + 2 := by
    rw [size_orList_le, AC02Formula.size.sumSize]
    have hsum := sumSize_le_of_all fs 2 hfs_sz
    have hpv1 : pv.size = 1 := rfl
    rw [List.length_map] at hsum; omega
  have hR_sz : (AC02Formula.orList (pv.neg :: fs)).size ≤ 2 * c.length + 3 := by
    rw [size_orList_le, AC02Formula.size.sumSize]
    have hsum := sumSize_le_of_all fs 2 hfs_sz
    have hpn2 : pv.neg.size = 2 := rfl
    rw [List.length_map] at hsum; omega
  have hfold_fs : fs.foldl (fun a f => max a f.size) 0 ≤ 2 := foldl_max_size_le_of_all fs 2 hfs_sz
  have hpv1 : pv.size = 1 := rfl
  dsimp only [pv, fs] at hfs_d hfs_sz hfs_or_d hfs_or_sz hL_d hR_d hL_sz hR_sz hfold_fs hpv1
  refine ⟨hfs_d, hfs_or_d, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · intro f hf; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; have := litToAC02_size l
    exact ⟨by simp only [depth_imp_le, litToAC02_depth, Nat.max_le]; omega,
      by simp only [size_imp_eq]; omega⟩
  · intro f hf; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; have := litToAC02_size l
    exact ⟨by simp only [depth_imp_le, litToAC02_depth, Nat.max_le]; omega,
      by simp only [size_imp_eq]; omega⟩

/-- Simulate general resolution step `resolve v iL iR c` at depth `≤ 6`. -/
private def emitResolve {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (v : Fin n)
    (cL cR c : PigeonholeTreeResolution.Clause n) (iL iR : Nat)
    (hiL : ac02Get (ac02Run [] b.steps) iL = some (clauseToAC02 cL))
    (hiR : ac02Get (ac02Run [] b.steps) iR = some (clauseToAC02 cR))
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hd6 : 6 ≤ d)
    (hs_b : 8 * (2 * c.length + 3) + 64 ≤ maxSz) :
    EmitRes b (clauseToAC02 c) (b.steps.length + cL.length + cR.length + 8 * c.length + 5) :=
  let pv : AC02Formula n := .var v
  let fs := c.map litToAC02
  let gsL := pv :: fs
  let gsR := pv.neg :: fs
  have hB := resolve_bounds v cL cR c hd6 hs_b
  let rL := emitOrWeaken b iL (cL.map litToAC02) gsL hiL
    (fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      rcases hsubL l hl with rfl | hlc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hlc, rfl⟩))
    (fun f hf => (hB.impL f hf).1) (fun f hf => (hB.impL f hf).2) hB.dGsL hB.sGsL
  let rR := emitOrWeaken rL.b iR (cR.map litToAC02) gsR (rL.mono _ _ hiR)
    (fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      rcases hsubR l hl with rfl | hlc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hlc, rfl⟩))
    (fun f hf => (hB.impR f hf).1) (fun f hf => (hB.impR f hf).2) hB.dGsR hB.sGsR
  let rRes := emitResolveList rR.b pv fs rL.idx rR.idx (rR.mono _ _ rL.get) rR.get rfl
    hB.dFs hB.dOrFs hd6 hB.sRes
  ⟨rRes.b, rRes.idx, ac02Mono_trans rL.mono (ac02Mono_trans rR.mono rRes.mono), rRes.get, by
    have h1 := rL.len_le; have h2 := rR.len_le; have h3 := rRes.len_le
    dsimp only [fs] at h3; simp only [List.length_map] at h1 h2 h3; omega⟩

private theorem countEq_map_var_mod2 {n : Nat} (xs ys : List (Fin n))
    (h : ∀ v : Fin n, countEq xs v % 2 = countEq ys v % 2)
    (φ : AC02Formula n) :
    countEq (xs.map AC02Formula.var) φ % 2 = countEq (ys.map AC02Formula.var) φ % 2 := by
  have hc : ∀ (zs : List (Fin n)) (ψ : AC02Formula n),
      countEq (zs.map AC02Formula.var) ψ =
        match ψ with
        | .var v => countEq zs v
        | _ => 0 := by
    intro zs ψ
    induction zs with
    | nil => cases ψ <;> rfl
    | cons z zs ih =>
        rw [List.map_cons, countEq, ih]
        cases ψ with
        | var v =>
            simp only [countEq]
            by_cases hzv : z = v
            · subst hzv; simp
            · have hne : AC02Formula.var z ≠ AC02Formula.var v := fun he => hzv (by cases he; rfl)
              simp [hzv, hne]
        | const _ | neg _ | andList _ | orList _ | xorList _ =>
            simp
  rw [hc xs φ, hc ys φ]
  cases φ with
  | var v => exact h v
  | const _ | neg _ | andList _ | orList _ | xorList _ => rfl

/-- Simulate `parityAdd i j outVars outRhs` in 2 steps (`xorCombine` + `xorMod2`) at depth `≤ 1`. -/
private def emitParityAdd {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (i j : Nat) (v1 v2 outVars : List (Fin n))
    (r1 r2 outRhs : Bool)
    (hi : ac02Get (ac02Run [] b.steps) i = some (xorEqFormula (v1.map .var) r1))
    (hj : ac02Get (ac02Run [] b.steps) j = some (xorEqFormula (v2.map .var) r2))
    (houtV : outVars = DAGResolutionWidthSize.parityCancel n (v1 ++ v2))
    (houtR : outRhs = xor r1 r2)
    (hd1 : 1 ≤ d) (hs_b : v1.length + v2.length + outVars.length + 4 ≤ maxSz) :
    EmitRes b (xorEqFormula (outVars.map .var) outRhs) (b.steps.length + 2) := by
  have hv1 : (AC02Step.xorCombine i j).isValid cnf (ac02Run [] b.steps) = true := by
    dsimp only [AC02Step.isValid, ac02Get] at hi hj ⊢; rw [hi, hj]; simp [asXorEq_xorEqFormula]
  have hf1 : (AC02Step.xorCombine i j).formula (ac02Run [] b.steps) =
      xorEqFormula ((v1 ++ v2).map .var) (xor r1 r2) := by
    dsimp only [AC02Step.formula, ac02Get] at hi hj ⊢; rw [hi, hj]; simp [asXorEq_xorEqFormula, List.map_append]
  have hd_f1 : (xorEqFormula ((v1 ++ v2).map .var) (xor r1 r2)).depth ≤ d :=
    Nat.le_trans (xorEq_vars_depth_le (v1 ++ v2) (xor r1 r2)) hd1
  have hs_f1 : (xorEqFormula ((v1 ++ v2).map .var) (xor r1 r2)).size ≤ maxSz := by
    have h := xorEq_vars_size_le (v1 ++ v2) (xor r1 r2); rw [List.length_append] at h; omega
  let rA := b.push (.xorCombine i j) hv1 (hf1 ▸ hd_f1) (hf1 ▸ hs_f1)
  have hrA : ac02Get (ac02Run [] rA.1.steps) rA.2 =
      some (xorEqFormula ((v1 ++ v2).map .var) (xor r1 r2)) := by
    rw [← hf1]; exact ac02Run_push_get _ _
  have hv2 : (AC02Step.xorMod2 rA.2 (outVars.map .var)).isValid cnf (ac02Run [] rA.1.steps) = true := by
    dsimp only [AC02Step.isValid, ac02Get] at hrA ⊢
    rw [hrA]; simp only [asXorEq_xorEqFormula, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro φ _; right; rw [houtV]
    exact countEq_map_var_mod2 (v1 ++ v2) (DAGResolutionWidthSize.parityCancel n (v1 ++ v2))
      (fun v => (parityCancel_count_mod2 (v1 ++ v2) v).symm) φ
  have hf2 : (AC02Step.xorMod2 rA.2 (outVars.map .var)).formula (ac02Run [] rA.1.steps) =
      xorEqFormula (outVars.map .var) outRhs := by
    dsimp only [AC02Step.formula, ac02Get] at hrA ⊢; rw [hrA]; simp [asXorEq_xorEqFormula, houtR]
  have hd_f2 : (xorEqFormula (outVars.map .var) outRhs).depth ≤ d :=
    Nat.le_trans (xorEq_vars_depth_le outVars outRhs) hd1
  have hs_f2 : (xorEqFormula (outVars.map .var) outRhs).size ≤ maxSz :=
    Nat.le_trans (xorEq_vars_size_le outVars outRhs) (by omega)
  let rB := rA.1.push (.xorMod2 rA.2 (outVars.map .var)) hv2 (hf2 ▸ hd_f2) (hf2 ▸ hs_f2)
  exact ⟨rB.1, rB.2, ac02Mono_trans (ac02Mono_push b _ _ _ _) (ac02Mono_push rA.1 _ _ _ _),
    hf2 ▸ ac02Run_push_get _ _, by simp [rA, rB, AC02Builder.push]⟩

private theorem parityWord_append_singleton (bs : List Bool) (b : Bool) :
    AC0ParityLowerBound.parityWord (bs ++ [b]) = xor (AC0ParityLowerBound.parityWord bs) b := by
  rw [AC0ParityLowerBound.parityWord_append]; cases b <;> rfl

private theorem mem_parityClausesAux_of_ne {n : Nat} :
    ∀ (ps : List (Fin n × Bool)) (target : Bool),
      AC0ParityLowerBound.parityWord (ps.map Prod.snd) ≠ target →
      ps.map (fun p => (⟨p.1, !p.2⟩ : Lit n)) ∈
        DAGResolutionWidthSize.parityClausesAux (ps.map Prod.fst) target
  | [], target, hne => by
      have ht : target = true := by cases target <;> simp_all [AC0ParityLowerBound.parityWord]
      subst ht; simp [DAGResolutionWidthSize.parityClausesAux]
  | (v, b) :: ps, target, hne => by
      simp only [List.map_cons, DAGResolutionWidthSize.parityClausesAux, List.mem_append, List.mem_map]
      cases hb : b
      · right; refine ⟨ps.map (fun p => ⟨p.1, !p.2⟩), mem_parityClausesAux_of_ne ps target ?_, rfl⟩
        rw [List.map_cons, AC0ParityLowerBound.parityWord_cons, hb, Bool.false_xor] at hne; exact hne
      · left; refine ⟨ps.map (fun p => ⟨p.1, !p.2⟩), mem_parityClausesAux_of_ne ps (!target) ?_, rfl⟩
        rw [List.map_cons, AC0ParityLowerBound.parityWord_cons, hb, Bool.true_xor] at hne
        cases target <;> cases hpw : AC0ParityLowerBound.parityWord (ps.map Prod.snd) <;> simp_all

/-- Lift `B → C` to `(A → B) → (A → C)` in 4 steps. -/
private def emitPostComposeImp {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (A B C : AC02Formula n) (iBC : Nat)
    (hBC : ac02Get (ac02Run [] b.steps) iBC = some (B.imp C))
    (hd : max (A.depth + 3) (max (B.depth + 3) (C.depth + 3)) ≤ d)
    (hs : 4 * A.size + 4 * B.size + 4 * C.size + 24 ≤ maxSz) :
    EmitRes b ((A.imp B).imp (A.imp C)) (b.steps.length + 4) :=
  have hB := chain_bounds A B C hd hs
  let r1 := b.push (.axK (B.imp C) A) rfl hB.dK hB.sK
  let r2 := pushMP r1.1 iBC r1.2 (B.imp C) (A.imp (B.imp C))
    (ac02Run_mono_get _ _ _ _ hBC) (ac02Run_push_get _ _) hB.dABC hB.sABC
  let r3 := r2.b.push (.axS A B C) rfl hB.dS hB.sS
  let r4 := pushMP r3.1 r2.idx r3.2 (A.imp (B.imp C)) ((A.imp B).imp (A.imp C))
    (ac02Mono_push r2.b _ _ _ _ _ _ r2.get) (ac02Run_push_get _ _) hB.dComp hB.sComp
  ⟨r4.b, r4.idx,
    ac02Mono_trans (ac02Mono_push b _ _ _ _)
      (ac02Mono_trans r2.mono (ac02Mono_trans (ac02Mono_push r2.b _ _ _ _) r4.mono)),
    r4.get, by
      have h1 : r1.1.steps.length = b.steps.length + 1 := by simp [r1, AC02Builder.push]
      have h3 : r3.1.steps.length = r2.b.steps.length + 1 := by simp [r3, AC02Builder.push]
      have := r2.len_le; have := r4.len_le; omega⟩

private def pushAxiomStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (s : AC02Step n) (f : AC02Formula n)
    (hs : s.isValid cnf (ac02Run [] b.steps) = true)
    (hf : ∀ prev, s.formula prev = f)
    (hd : f.depth ≤ d) (hsz : f.size ≤ maxSz) :
    EmitRes b f (b.steps.length + 1) :=
  let r := b.push s hs ((hf _).symm ▸ hd) ((hf _).symm ▸ hsz)
  ⟨r.1, r.2, ac02Mono_push b _ _ _ _, (hf _).symm ▸ ac02Run_push_get b.steps s,
    by simp [r, AC02Builder.push]⟩

private structure XorAppendBounds {n : Nat} (ΓL : List (AC02Formula n))
    (Xacc X1 Xnew tgt C litV negLitV : AC02Formula n) (v : Fin n) (d maxSz : Nat) : Prop where
  lift : ∀ g ∈ ΓL, max (g.depth + 3) (max (tgt.depth + 3) (C.depth + 3)) ≤ d ∧
    4 * g.size + 4 * tgt.size + 4 * C.size + 24 ≤ maxSz
  dCombine : (Xacc.imp (X1.imp Xnew)).depth ≤ d
  sCombine : (Xacc.imp (X1.imp Xnew)).size ≤ maxSz
  dOrNew : (Xnew.imp tgt).depth ≤ d
  sOrNew : (Xnew.imp tgt).size ≤ maxSz
  dPost : max (X1.depth + 3) (max (Xnew.depth + 3) (tgt.depth + 3)) ≤ d
  sPost : 4 * X1.size + 4 * Xnew.size + 4 * tgt.size + 24 ≤ maxSz
  dChain : max (Xacc.depth + 3) (max ((X1.imp Xnew).depth + 3) (C.depth + 3)) ≤ d
  sChain : 4 * Xacc.size + 4 * (X1.imp Xnew).size + 4 * C.size + 24 ≤ maxSz
  dC : C.depth ≤ d
  sC : C.size ≤ maxSz
  dSing : (litV.imp X1).depth ≤ d
  sSing : (litV.imp X1).size ≤ maxSz
  dLitChain : max (litV.depth + 3) (max (X1.depth + 3) (tgt.depth + 3)) ≤ d
  sLitChain : 4 * litV.size + 4 * X1.size + 4 * tgt.size + 24 ≤ maxSz
  dLEM : (AC02Formula.var v).depth + 4 ≤ d
  sLEM : 10 * (AC02Formula.var v).size + 30 ≤ maxSz
  dNegOr : (negLitV.imp tgt).depth ≤ d
  sNegOr : (negLitV.imp tgt).size ≤ maxSz
  dTgt : tgt.depth ≤ d
  sTgt : tgt.size ≤ maxSz

private theorem xorAppend_bounds {n : Nat} (ΓL : List (AC02Formula n))
    (accVars : List (AC02Formula n)) (rAcc : Bool) (v : Fin n) (bv : Bool) {d maxSz : Nat}
    (hΓ_d : ∀ g ∈ ΓL, g.depth = 0) (hΓ_sz : ∀ g ∈ ΓL, g.size ≤ 2)
    (hacc_d : ∀ f ∈ accVars, f.depth = 0) (hacc_sz : ∀ f ∈ accVars, f.size = 1)
    (hd6 : 6 ≤ d) (hs_b : 16 * ΓL.length + 16 * accVars.length + 220 ≤ maxSz) :
    let Xacc := xorEqFormula accVars rAcc
    let X1 := xorEqFormula [.var v] bv
    let Xnew := xorEqFormula (accVars ++ [.var v]) (xor rAcc bv)
    let tgt := AC02Formula.orList (ΓL ++ [Xnew])
    XorAppendBounds ΓL Xacc X1 Xnew tgt (X1.imp tgt)
      (if bv then .var v else .neg (.var v)) (if bv then .neg (.var v) else .var v) v d maxSz := by
  intro Xacc X1 Xnew tgt
  set C := X1.imp tgt
  set litV : AC02Formula n := if bv then .var v else .neg (.var v)
  set negLitV : AC02Formula n := if bv then .neg (.var v) else .var v
  have hXa_d : Xacc.depth ≤ 1 := xorEqFormula_depth_le _ _ hacc_d
  have hX1_d : X1.depth ≤ 1 := xorEqFormula_depth_le _ _ fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl
  have hXn_d : Xnew.depth ≤ 1 := xorEqFormula_depth_le _ _ fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2; exact hacc_d f h1; obtain rfl := List.mem_singleton.mp h2; rfl
  have hXa_s : Xacc.size ≤ accVars.length + 2 := xorEqFormula_size_le _ _ hacc_sz
  have hX1_s : X1.size ≤ 3 := xorEqFormula_size_le [.var v] bv fun f hf => by
    obtain rfl := List.mem_singleton.mp hf; rfl
  have hXn_s : Xnew.size ≤ accVars.length + 3 := by
    have h := xorEqFormula_size_le (accVars ++ [.var v]) (xor rAcc bv) fun f hf => by
      rcases List.mem_append.mp hf with h1 | h2; exact hacc_sz f h1; obtain rfl := List.mem_singleton.mp h2; rfl
    rw [List.length_append, List.length_singleton] at h; exact h
  have htgt_d : tgt.depth ≤ 2 := depth_orList_le fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (hΓ_d f h1).le (by omega)
    · obtain rfl := List.mem_singleton.mp h2; exact hXn_d
  have htgt_s : tgt.size ≤ 2 * ΓL.length + accVars.length + 4 := by
    dsimp only [tgt]; rw [size_orList_le, sumSize_append_singleton]
    have hsΓ := sumSize_le_of_all ΓL 2 hΓ_sz; omega
  have hC_d : C.depth ≤ 3 := by dsimp only [C]; rw [depth_imp_le]; omega
  have hC_s : C.size ≤ 2 * ΓL.length + accVars.length + 9 := by dsimp only [C]; rw [size_imp_eq]; omega
  have hlitV_d : litV.depth = 0 := by cases bv <;> rfl
  have hlitV_s : litV.size ≤ 2 := by cases bv <;> simp [litV, AC02Formula.size]
  have hneg_d : negLitV.depth = 0 := by cases bv <;> rfl
  have hneg_s : negLitV.size ≤ 2 := by cases bv <;> simp [negLitV, AC02Formula.size]
  have hvd : (AC02Formula.var v).depth = 0 := rfl
  have hvs : (AC02Formula.var v).size = 1 := rfl
  refine ⟨fun g hg => ?_, ?_, ?_, ?_, ?_, by simp only [Nat.max_le]; omega, by omega,
    ?_, ?_, by omega, by omega, ?_, ?_, by simp only [Nat.max_le]; omega, by omega,
    by omega, by omega, ?_, ?_, by omega, by omega⟩
  · have := hΓ_d g hg; have := hΓ_sz g hg; exact ⟨by simp only [Nat.max_le]; omega, by omega⟩
  all_goals first
    | (simp only [depth_imp_le, hlitV_d, hneg_d, Nat.max_le]; omega)
    | (simp only [size_imp_eq]; omega)

private def emitXorAppendLift {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (ΓL : List (AC02Formula n))
    (accVars : List (AC02Formula n)) (rAcc : Bool) (v : Fin n) (bv : Bool)
    (iAcc : Nat)
    (hiAcc : ac02Get (ac02Run [] b.steps) iAcc =
      some (.orList (ΓL ++ [xorEqFormula accVars rAcc])))
    (hΓ_d : ∀ g ∈ ΓL, g.depth = 0)
    (hΓ_sz : ∀ g ∈ ΓL, g.size ≤ 2)
    (hacc_d : ∀ f ∈ accVars, f.depth = 0)
    (hacc_sz : ∀ f ∈ accVars, f.size = 1)
    (hd6 : 6 ≤ d)
    (hs_b : 16 * ΓL.length + 16 * accVars.length + 220 ≤ maxSz) :
    EmitRes b ((xorEqFormula [.var v] bv).imp
        (.orList (ΓL ++ [xorEqFormula (accVars ++ [.var v]) (xor rAcc bv)])))
      (b.steps.length + 8 * ΓL.length + 22) := by
  let Xacc := xorEqFormula accVars rAcc
  let X1 := xorEqFormula [.var v] bv
  let Xnew := xorEqFormula (accVars ++ [.var v]) (xor rAcc bv)
  let tgt := AC02Formula.orList (ΓL ++ [Xnew])
  let C := X1.imp tgt
  have hB := xorAppend_bounds ΓL accVars rAcc v bv hΓ_d hΓ_sz hacc_d hacc_sz hd6 hs_b
  let rLift := emitLiftImpOrIntro b ΓL (ΓL ++ [Xnew]) X1 (fun g hg => List.mem_append_left _ hg)
    (fun g hg => (hB.lift g hg).1) (fun g hg => (hB.lift g hg).2)
  let r1 := pushAxiomStep rLift.b (.axXorCombine accVars [.var v] rAcc bv)
    (Xacc.imp (X1.imp Xnew)) rfl (fun _ => rfl) hB.dCombine hB.sCombine
  have hxn_tgt_eq : ∀ prev,
      (AC02Step.axOrIntro (ΓL ++ [Xnew]) ΓL.length).formula prev = Xnew.imp tgt := fun _ => by
    dsimp only [AC02Step.formula, tgt]
    have hlt : ΓL.length < (ΓL ++ [Xnew]).length := by simp
    have hgd : (ΓL ++ [Xnew]).getD ΓL.length (.const false) = Xnew := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]; rfl
    simp only [hlt, ↓reduceIte, hgd]
  let r2 := pushAxiomStep r1.b (.axOrIntro (ΓL ++ [Xnew]) ΓL.length) (Xnew.imp tgt) rfl hxn_tgt_eq
    hB.dOrNew hB.sOrNew
  let r6 := emitPostComposeImp r2.b X1 Xnew tgt r2.idx r2.get hB.dPost hB.sPost
  let r7 := emitChainImp r6.b Xacc (X1.imp Xnew) C r1.idx r6.idx
    (r6.mono _ _ (r2.mono _ _ r1.get)) r6.get hB.dChain hB.sChain
  have hr17 : AC02Mono rLift.b.steps r7.b.steps :=
    ac02Mono_trans r1.mono (ac02Mono_trans r2.mono (ac02Mono_trans r6.mono r7.mono))
  have himpC : ∀ p ∈ (rLift.idxs ++ [r7.idx]).zip (ΓL ++ [Xacc]),
      ac02Get (ac02Run [] r7.b.steps) p.1 = some (p.2.imp C) := by
    intro p hp; rw [List.zip_append rLift.len_eq] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hr17 _ _ (rLift.himp p hp1)
    · rw [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp2
      subst hp2; exact r7.get
  let r8 := emitOrCases r7.b iAcc (ΓL ++ [Xacc]) C (hr17 _ _ (rLift.mono _ _ hiAcc))
    (rLift.idxs ++ [r7.idx]) (by simp [rLift.len_eq]) himpC hB.dC hB.sC
  exact ⟨r8.b, r8.idx, ac02Mono_trans rLift.mono (ac02Mono_trans hr17 r8.mono), r8.get, by
    have := rLift.len_le; have := r1.len_le; have := r2.len_le
    have := r6.len_le; have := r7.len_le; have := r8.len_le; omega⟩

private def xorAppendLemIdxs {n : Nat} (steps : List (AC02Step n)) (v : Fin n) (bv : Bool)
    (tgt : AC02Formula n) (iLit iNeg : Nat)
    (hLit : ac02Get (ac02Run [] steps) iLit =
      some ((if bv then AC02Formula.var v else (AC02Formula.var v).neg).imp tgt))
    (hNeg : ac02Get (ac02Run [] steps) iNeg =
      some ((if bv then (AC02Formula.var v).neg else AC02Formula.var v).imp tgt)) :
    { idxs : List Nat //
      idxs.length = 2 ∧
      ∀ p ∈ idxs.zip [(AC02Formula.var v).neg, AC02Formula.var v],
        ac02Get (ac02Run [] steps) p.1 = some (p.2.imp tgt) } := by
  refine ⟨if bv then [iNeg, iLit] else [iLit, iNeg], by cases bv <;> rfl, ?_⟩
  intro p hp
  cases bv with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left,
        List.mem_cons, List.not_mem_nil, or_false] at hp hLit hNeg ⊢
      rcases hp with rfl | rfl <;> assumption
  | true =>
      simp only [↓reduceIte, List.zip_cons_cons, List.zip_nil_left,
        List.mem_cons, List.not_mem_nil, or_false] at hp hLit hNeg ⊢
      rcases hp with rfl | rfl <;> assumption

/-- Extend `.orList (ΓL ++ [xorEqFormula accVars r_acc])` by appending `(v, b)` via `axXorCombine`
and `axXorSingleton` at depth `≤ 6`. -/
private def emitXorAppend {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (ΓL : List (AC02Formula n))
    (accVars : List (AC02Formula n)) (rAcc : Bool) (v : Fin n) (bv : Bool)
    (iAcc : Nat)
    (hiAcc : ac02Get (ac02Run [] b.steps) iAcc =
      some (.orList (ΓL ++ [xorEqFormula accVars rAcc])))
    (hΓ_d : ∀ g ∈ ΓL, g.depth = 0)
    (hΓ_sz : ∀ g ∈ ΓL, g.size ≤ 2)
    (hΓ_v : (if bv then AC02Formula.neg (.var v) else .var v) ∈ ΓL)
    (hacc_d : ∀ f ∈ accVars, f.depth = 0)
    (hacc_sz : ∀ f ∈ accVars, f.size = 1)
    (hd6 : 6 ≤ d)
    (hs_b : 16 * ΓL.length + 16 * accVars.length + 220 ≤ maxSz) :
    EmitRes b (.orList (ΓL ++ [xorEqFormula (accVars ++ [.var v]) (xor rAcc bv)]))
      (b.steps.length + 8 * ΓL.length + 36) := by
  let X1 := xorEqFormula [.var v] bv
  let Xnew := xorEqFormula (accVars ++ [.var v]) (xor rAcc bv)
  let tgt := AC02Formula.orList (ΓL ++ [Xnew])
  let litV : AC02Formula n := if bv then .var v else .neg (.var v)
  let negLitV : AC02Formula n := if bv then .neg (.var v) else .var v
  have hB := xorAppend_bounds ΓL accVars rAcc v bv hΓ_d hΓ_sz hacc_d hacc_sz hd6 hs_b
  let r8 := emitXorAppendLift b ΓL accVars rAcc v bv iAcc hiAcc hΓ_d hΓ_sz hacc_d hacc_sz hd6 hs_b
  let r9 := pushAxiomStep r8.b (.axXorSingleton (.var v) bv) (litV.imp X1) rfl (fun _ => rfl)
    hB.dSing hB.sSing
  let r10 := emitChainImp r9.b litV X1 tgt r9.idx r8.idx r9.get (r9.mono _ _ r8.get)
    hB.dLitChain hB.sLitChain
  let r11 := emitLEM r10.b (.var v) hB.dLEM hB.sLEM
  let kNeg := (ΓL ++ [Xnew]).findIdx (fun g => decide (g = negLitV))
  have hfgNeg := findIdx_mem_getD (ΓL ++ [Xnew]) negLitV (.const false) (List.mem_append_left _ hΓ_v)
  have hneg_eq : ∀ prev, (AC02Step.axOrIntro (ΓL ++ [Xnew]) kNeg).formula prev = negLitV.imp tgt := fun _ => by
    dsimp only [AC02Step.formula, tgt, kNeg]; simp only [hfgNeg.1, ↓reduceIte, hfgNeg.2]
  let r12 := pushAxiomStep r11.b (.axOrIntro (ΓL ++ [Xnew]) kNeg) (negLitV.imp tgt) rfl hneg_eq
    hB.dNegOr hB.sNegOr
  let rLEM := xorAppendLemIdxs r12.b.steps v bv tgt r10.idx r12.idx
    (r12.mono _ _ (r11.mono _ _ r10.get)) r12.get
  let r13 := emitOrCases r12.b r11.idx [(AC02Formula.var v).neg, .var v] tgt
    (r12.mono _ _ r11.get) rLEM.1 rLEM.2.1 rLEM.2.2 hB.dTgt hB.sTgt
  exact ⟨r13.b, r13.idx,
    ac02Mono_trans r8.mono (ac02Mono_trans r9.mono
      (ac02Mono_trans r10.mono (ac02Mono_trans r11.mono (ac02Mono_trans r12.mono r13.mono)))),
    r13.get, by
    have := r8.len_le; have := r9.len_le; have := r10.len_le
    have := r11.len_le; have := r12.len_le; have := r13.len_le; omega⟩

private def fixedDisjuncts {n : Nat} (fixed : List (Fin n × Bool)) : List (AC02Formula n) :=
  fixed.map fun p => litToAC02 ⟨p.1, !p.2⟩

private theorem fixedDisjuncts_length {n : Nat} (fixed : List (Fin n × Bool)) :
    (fixedDisjuncts fixed).length = fixed.length :=
  List.length_map _

private theorem fixedDisjuncts_depth {n : Nat} (fixed : List (Fin n × Bool)) :
    ∀ g ∈ fixedDisjuncts fixed, g.depth = 0 := fun g hg => by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  exact litToAC02_depth _

private theorem fixedDisjuncts_size {n : Nat} (fixed : List (Fin n × Bool)) :
    ∀ g ∈ fixedDisjuncts fixed, g.size ≤ 2 := fun g hg => by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  exact litToAC02_size _

private theorem fixedDisjuncts_mem {n : Nat} (fixed : List (Fin n × Bool)) (v : Fin n) (bv : Bool)
    (hmem : (v, bv) ∈ fixed) :
    (if bv then AC02Formula.neg (.var v) else .var v) ∈ fixedDisjuncts fixed := by
  have h1 : litToAC02 ⟨v, !bv⟩ ∈ fixedDisjuncts fixed :=
    List.mem_map.mpr ⟨(v, bv), hmem, rfl⟩
  cases bv <;> simpa [litToAC02] using h1

private theorem fixedDisjuncts_append_singleton {n : Nat} (fixed : List (Fin n × Bool))
    (v : Fin n) (bv : Bool) :
    fixedDisjuncts (fixed ++ [(v, bv)]) =
      fixedDisjuncts fixed ++ [if bv then (AC02Formula.var v).neg else .var v] := by
  dsimp only [fixedDisjuncts]
  rw [List.map_append, List.map_singleton]
  cases bv <;> rfl

private def emitXorFromFixedLoop {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {d maxSz : Nat} (ΓL : List (AC02Formula n))
    (hΓ_d : ∀ g ∈ ΓL, g.depth = 0) (hΓ_sz : ∀ g ∈ ΓL, g.size ≤ 2) :
    ∀ (rem : List (Fin n × Bool)) (b : AC02Builder cnf d maxSz) (acc : List (Fin n × Bool))
      (iAcc : Nat),
      ac02Get (ac02Run [] b.steps) iAcc =
        some (.orList (ΓL ++ [xorEqFormula (acc.map (AC02Formula.var ∘ Prod.fst))
          (AC0ParityLowerBound.parityWord (acc.map Prod.snd))])) →
      (∀ p ∈ rem, (if p.2 then AC02Formula.neg (.var p.1) else .var p.1) ∈ ΓL) →
      6 ≤ d →
      16 * ΓL.length + 16 * (acc.length + rem.length) + 220 ≤ maxSz →
      EmitRes b (.orList (ΓL ++
          [xorEqFormula ((acc ++ rem).map (AC02Formula.var ∘ Prod.fst))
            (AC0ParityLowerBound.parityWord ((acc ++ rem).map Prod.snd))]))
        (b.steps.length + rem.length * (8 * ΓL.length + 36))
  | [] => fun b acc iAcc hiAcc _ _ _ =>
      ⟨b, iAcc, ac02Mono_refl _, by simpa only [List.append_nil] using hiAcc, by simp⟩
  | p :: rest => fun b acc iAcc hiAcc hmem hd6 hs_b => by
      let rStep := emitXorAppend b ΓL (acc.map (AC02Formula.var ∘ Prod.fst))
        (AC0ParityLowerBound.parityWord (acc.map Prod.snd)) p.1 p.2 iAcc hiAcc hΓ_d hΓ_sz
        (hmem p List.mem_cons_self)
        (fun f hf => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf; rfl)
        (fun f hf => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf; rfl)
        hd6 (by rw [List.length_map]; simp only [List.length_cons] at hs_b; omega)
      have hnext_eq :
          AC02Formula.orList (ΓL ++
            [xorEqFormula ((acc.map (AC02Formula.var ∘ Prod.fst)) ++ [.var p.1])
              (xor (AC0ParityLowerBound.parityWord (acc.map Prod.snd)) p.2)]) =
          AC02Formula.orList (ΓL ++
            [xorEqFormula ((acc ++ [p]).map (AC02Formula.var ∘ Prod.fst))
              (AC0ParityLowerBound.parityWord ((acc ++ [p]).map Prod.snd))]) := by
        rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton,
          parityWord_append_singleton]; rfl
      have hRec := emitXorFromFixedLoop ΓL hΓ_d hΓ_sz rest rStep.b (acc ++ [p]) rStep.idx
        (hnext_eq ▸ rStep.get) (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hd6
        (by rw [List.length_append, List.length_singleton]; simp only [List.length_cons] at hs_b; omega)
      exact ⟨hRec.b, hRec.idx, ac02Mono_trans rStep.mono hRec.mono,
        by simpa only [List.append_assoc, List.singleton_append] using hRec.get,
        by have h1 := rStep.len_le; have h2 := hRec.len_le
           simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

private structure XorFromFixedBounds {n : Nat} (ΓL : List (AC02Formula n)) (X0 tgt0 : AC02Formula n)
    (fixedLen d maxSz : Nat) : Prop where
  dX0 : X0.depth ≤ d
  sX0 : X0.size ≤ maxSz
  dOr : (X0.imp tgt0).depth ≤ d
  sOr : (X0.imp tgt0).size ≤ maxSz
  dTgt : tgt0.depth ≤ d
  sTgt : tgt0.size ≤ maxSz
  sLoop : 16 * ΓL.length + 16 * (0 + fixedLen) + 220 ≤ maxSz

private theorem xorFromFixed_bounds {n : Nat} (fixed : List (Fin n × Bool)) {d maxSz : Nat}
    (hd6 : 6 ≤ d) (hs_b : 32 * fixed.length + 220 ≤ maxSz) :
    XorFromFixedBounds (fixedDisjuncts fixed) (xorEqFormula [] false)
      (.orList (fixedDisjuncts fixed ++ [xorEqFormula [] false])) fixed.length d maxSz := by
  set ΓL := fixedDisjuncts fixed
  set X0 : AC02Formula n := xorEqFormula [] false
  set tgt0 : AC02Formula n := .orList (ΓL ++ [X0])
  have hΓ_len : ΓL.length = fixed.length := fixedDisjuncts_length fixed
  have hΓ_d := fixedDisjuncts_depth fixed
  have hΓ_sz := fixedDisjuncts_size fixed
  have hX0_d : X0.depth = 1 := rfl
  have hX0_s : X0.size = 2 := rfl
  have htgt0_d : tgt0.depth ≤ 2 := depth_orList_le fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (hΓ_d f h1).le (by omega)
    · obtain rfl := List.mem_singleton.mp h2; omega
  have htgt0_s : tgt0.size ≤ 2 * ΓL.length + 3 := by
    dsimp only [tgt0]; rw [size_orList_le, sumSize_append_singleton]
    have hsΓ := sumSize_le_of_all ΓL 2 hΓ_sz; omega
  refine ⟨by omega, by omega, ?_, ?_, by omega, by omega, by omega⟩
  · simp only [depth_imp_le, hX0_d, Nat.max_le]; omega
  · simp only [size_imp_eq, hX0_s]; omega

private def emitXorFromFixed {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (fixed : List (Fin n × Bool))
    (hd6 : 6 ≤ d) (hs_b : 32 * fixed.length + 220 ≤ maxSz) :
    EmitRes b (.orList (fixedDisjuncts fixed ++
        [xorEqFormula (fixed.map (AC02Formula.var ∘ Prod.fst))
          (AC0ParityLowerBound.parityWord (fixed.map Prod.snd))]))
      (b.steps.length + fixed.length * (8 * fixed.length + 36) + 3) :=
  let ΓL := fixedDisjuncts fixed
  let X0 : AC02Formula n := xorEqFormula [] false
  let tgt0 : AC02Formula n := .orList (ΓL ++ [X0])
  have hB := xorFromFixed_bounds fixed hd6 hs_b
  let r1 := pushAxiomStep b .xorNil X0 rfl (fun _ => rfl) hB.dX0 hB.sX0
  have hax0_eq : ∀ prev, (AC02Step.axOrIntro (ΓL ++ [X0]) ΓL.length).formula prev = X0.imp tgt0 := fun _ => by
    dsimp only [AC02Step.formula, tgt0]
    have hlt : ΓL.length < (ΓL ++ [X0]).length := by simp
    have hgd : (ΓL ++ [X0]).getD ΓL.length (.const false) = X0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]; rfl
    simp only [hlt, ↓reduceIte, hgd]
  let r2 := pushAxiomStep r1.b (.axOrIntro (ΓL ++ [X0]) ΓL.length) (X0.imp tgt0) rfl hax0_eq hB.dOr hB.sOr
  let r3 := pushMP r2.b r1.idx r2.idx X0 tgt0 (r2.mono _ _ r1.get) r2.get hB.dTgt hB.sTgt
  have hloop := emitXorFromFixedLoop ΓL (fixedDisjuncts_depth fixed) (fixedDisjuncts_size fixed)
    fixed r3.b [] r3.idx (by simpa [List.map_nil, AC0ParityLowerBound.parityWord] using r3.get)
    (fun p hp => fixedDisjuncts_mem fixed p.1 p.2 hp) hd6 hB.sLoop
  ⟨hloop.b, hloop.idx, ac02Mono_trans r1.mono (ac02Mono_trans r2.mono (ac02Mono_trans r3.mono hloop.mono)),
    by simpa [ΓL] using hloop.get, by
    have h1 := r1.len_le; have h2 := r2.len_le; have h3 := r3.len_le
    have hΓ_len : ΓL.length = fixed.length := fixedDisjuncts_length fixed
    have hL : hloop.b.steps.length ≤ r3.b.steps.length + fixed.length * (8 * fixed.length + 36) :=
      Nat.le_trans hloop.len_le (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_eq hΓ_len)) _)) _)
    omega⟩

private structure ParityTreeBaseBounds {n : Nat} (vs : List (Fin n)) (rhs : Bool)
    (fixed : List (Fin n × Bool)) (d maxSz : Nat) : Prop where
  sFix : 32 * fixed.length + 220 ≤ maxSz
  clauseB : ∀ c : PigeonholeTreeResolution.Clause n, c = fixed.map (fun p => ⟨p.1, !p.2⟩) →
    (clauseToAC02 c).depth ≤ d ∧ (clauseToAC02 c).size ≤ maxSz
  dGs : (AC02Formula.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs])).depth ≤ d
  sGs : (AC02Formula.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs])).size ≤ maxSz
  impGs : ∀ f ∈ fixedDisjuncts fixed,
    (f.imp (.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]))).depth ≤ d ∧
    (f.imp (.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]))).size ≤ maxSz

private theorem parityTreeBase_bounds {n : Nat} (vs : List (Fin n)) (rhs : Bool)
    (fixed : List (Fin n × Bool)) (hmap_vs : fixed.map Prod.fst = vs) {d maxSz : Nat}
    (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz) :
    ParityTreeBaseBounds vs rhs fixed d maxSz := by
  set X := xorEqFormula (vs.map (AC02Formula.var (n := n))) rhs
  set gs := fixedDisjuncts fixed ++ [X]
  have hlen_fix : fixed.length = vs.length := by rw [← hmap_vs, List.length_map]
  have hX_d : X.depth ≤ 1 := xorEq_vars_depth_le vs rhs
  have hX_s : X.size ≤ vs.length + 2 := xorEq_vars_size_le vs rhs
  have hgs_d : (AC02Formula.orList gs).depth ≤ 2 := depth_orList_le fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (fixedDisjuncts_depth fixed f h1).le (by omega)
    · obtain rfl := List.mem_singleton.mp h2; exact hX_d
  have hgs_s : (AC02Formula.orList gs).size ≤ 3 * vs.length + 3 := by
    dsimp only [gs]; rw [size_orList_le, sumSize_append_singleton]
    have hs := sumSize_le_of_all (fixedDisjuncts fixed) 2 (fixedDisjuncts_size fixed)
    rw [fixedDisjuncts_length, hlen_fix] at hs; omega
  dsimp only [X, gs] at hgs_d hgs_s
  refine ⟨by omega, fun c hc => ?_, by omega, by omega, fun f hf => ?_⟩
  · subst hc
    have hc_eq : clauseToAC02 (fixed.map fun p => (⟨p.1, !p.2⟩ : Lit n)) = .orList (fixedDisjuncts fixed) := by
      dsimp only [clauseToAC02, fixedDisjuncts]; rw [List.map_map]; rfl
    have hc_d : (clauseToAC02 _).depth ≤ 1 := hc_eq ▸ depth_orList_le fun g hg =>
      (fixedDisjuncts_depth fixed g hg).le
    have hc_s : (clauseToAC02 (fixed.map fun p => (⟨p.1, !p.2⟩ : Lit n))).size ≤ 2 * vs.length + 1 := by
      rw [hc_eq, size_orList_le]
      have hs := sumSize_le_of_all (fixedDisjuncts fixed) 2 (fixedDisjuncts_size fixed)
      rw [fixedDisjuncts_length, hlen_fix] at hs; omega
    exact ⟨by omega, by omega⟩
  · have := fixedDisjuncts_depth fixed f hf; have := fixedDisjuncts_size fixed f hf
    exact ⟨by simp only [depth_imp_le, Nat.max_le]; omega, by simp only [size_imp_eq]; omega⟩

private def emitParityTreeBase {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (vs : List (Fin n)) (rhs : Bool)
    (hCNF : ∀ c ∈ DAGResolutionWidthSize.parityClausesAux vs rhs, c ∈ cnf)
    (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz)
    (fixed : List (Fin n × Bool)) (b : AC02Builder cnf d maxSz)
    (hmap_vs : fixed.map Prod.fst = vs) :
    EmitRes b (.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]))
      (b.steps.length + (8 * vs.length ^ 2 + 46 * vs.length + 20) - (10 * vs.length + 15)) := by
  have hlen_fix : fixed.length = vs.length := by rw [← hmap_vs, List.length_map]
  have hB := parityTreeBase_bounds vs rhs fixed hmap_vs hd6 hs_b
  by_cases hp : AC0ParityLowerBound.parityWord (fixed.map Prod.snd) = rhs
  · let r := emitXorFromFixed b fixed hd6 hB.sFix
    have heq_f : AC02Formula.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]) =
        .orList (fixedDisjuncts fixed ++
          [xorEqFormula (fixed.map (AC02Formula.var ∘ Prod.fst))
            (AC0ParityLowerBound.parityWord (fixed.map Prod.snd))]) := by
      rw [hp, ← hmap_vs, List.map_map]
    have hlen_r := r.len_le
    have hsq : fixed.length * (8 * fixed.length + 36) ≤ 8 * vs.length ^ 2 + 36 * vs.length := by
      rw [hlen_fix, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm vs.length 8, Nat.pow_two,
        Nat.mul_assoc, Nat.mul_comm vs.length 36]
    exact ⟨r.b, r.idx, r.mono, heq_f.symm ▸ r.get, by omega⟩
  · let c : PigeonholeTreeResolution.Clause n := fixed.map fun p => ⟨p.1, !p.2⟩
    have hc_cnf : c ∈ cnf := hCNF c (hmap_vs ▸ mem_parityClausesAux_of_ne fixed rhs hp)
    have hc_eq : clauseToAC02 c = .orList (fixedDisjuncts fixed) := by
      dsimp only [clauseToAC02, fixedDisjuncts, c]; rw [List.map_map]; rfl
    have hcb := hB.clauseB c rfl
    let r1 := pushAxiomStep b (.hyp c) (clauseToAC02 c) (decide_eq_true hc_cnf) (fun _ => rfl) hcb.1 hcb.2
    let gs := fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]
    let r2 := emitOrWeaken r1.b r1.idx (fixedDisjuncts fixed) gs (hc_eq ▸ r1.get)
      (fun f hf => List.mem_append_left _ hf)
      (fun f hf => (hB.impGs f hf).1) (fun f hf => (hB.impGs f hf).2) hB.dGs hB.sGs
    exact ⟨r2.b, r2.idx, ac02Mono_trans r1.mono r2.mono, r2.get, by
      have h1 := r1.len_le; have h2 := r2.len_le; have hfl := fixedDisjuncts_length fixed
      have h0_le : 0 ≤ 8 * vs.length ^ 2 := Nat.zero_le _
      omega⟩

private structure ParityTreeStepBounds {n : Nat} (ΓL fs : List (AC02Formula n))
    (X pv : AC02Formula n) (d maxSz : Nat) : Prop where
  dFs : ∀ f ∈ fs, f.depth ≤ 2
  dOrFs : (AC02Formula.orList fs).depth ≤ 2
  weaken : ∀ (lf : AC02Formula n), lf.depth = 0 → lf.size ≤ 2 →
    (AC02Formula.orList (lf :: fs)).depth ≤ d ∧ (AC02Formula.orList (lf :: fs)).size ≤ maxSz ∧
    ∀ f ∈ (ΓL ++ [lf]) ++ [X],
      (f.imp (.orList (lf :: fs))).depth ≤ d ∧ (f.imp (.orList (lf :: fs))).size ≤ maxSz
  sRes : 8 * (AC02Formula.orList fs).size + 4 * pv.size +
    4 * (fs.foldl (fun a f => max a f.size) 0) + 40 ≤ maxSz

private theorem parityTreeStep_bounds {n : Nat} (vs : List (Fin n)) (rhs : Bool) (v : Fin n)
    (fixed : List (Fin n × Bool)) (hlen_fix_le : fixed.length + 1 ≤ vs.length)
    {d maxSz : Nat} (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz) :
    let X := xorEqFormula (vs.map (AC02Formula.var (n := n))) rhs
    let ΓL := fixedDisjuncts fixed
    ParityTreeStepBounds ΓL (ΓL ++ [X]) X (.var v) d maxSz := by
  intro X ΓL
  set pv : AC02Formula n := .var v
  set fs := ΓL ++ [X]
  have hX_d : X.depth ≤ 1 := xorEq_vars_depth_le vs rhs
  have hX_s : X.size ≤ vs.length + 2 := xorEq_vars_size_le vs rhs
  have hΓ_len : ΓL.length = fixed.length := fixedDisjuncts_length fixed
  have hΓ_d := fixedDisjuncts_depth fixed
  have hΓ_sz := fixedDisjuncts_size fixed
  have hfs_d : ∀ f ∈ fs, f.depth ≤ 2 := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (hΓ_d f h1).le (by omega)
    · obtain rfl := List.mem_singleton.mp h2; exact Nat.le_trans hX_d (by omega)
  have hfs_or_d : (AC02Formula.orList fs).depth ≤ 2 := depth_orList_le fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (hΓ_d f h1).le (by omega)
    · obtain rfl := List.mem_singleton.mp h2; exact hX_d
  have hfs_or_s : (AC02Formula.orList fs).size ≤ 3 * vs.length + 3 := by
    dsimp only [fs]; rw [size_orList_le, sumSize_append_singleton]
    have hs := sumSize_le_of_all ΓL 2 hΓ_sz; omega
  have hfs_fold : fs.foldl (fun a f => max a f.size) 0 ≤ vs.length + 2 :=
    foldl_max_size_le_of_all fs (vs.length + 2) fun f hf => by
      rcases List.mem_append.mp hf with h1 | h2
      · exact Nat.le_trans (hΓ_sz f h1) (by omega)
      · obtain rfl := List.mem_singleton.mp h2; exact hX_s
  have hpv1 : pv.size = 1 := rfl
  refine ⟨hfs_d, hfs_or_d, fun lf hlf_d hlf_s => ?_, by omega⟩
  have h1d : (AC02Formula.orList (lf :: fs)).depth ≤ 2 := depth_orList_le fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact Nat.le_trans hlf_d.le (by omega)
    · rcases List.mem_append.mp hg' with h1 | h2
      · exact Nat.le_trans (hΓ_d g h1).le (by omega)
      · obtain rfl := List.mem_singleton.mp h2; exact hX_d
  have h1s : (AC02Formula.orList (lf :: fs)).size ≤ 3 * vs.length + 5 := by
    rw [size_orList_le, AC02Formula.size.sumSize]; rw [size_orList_le] at hfs_or_s; omega
  refine ⟨by omega, by omega, fun f hf => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hf
  have hf_d : f.depth ≤ 1 := by
    rcases hf with (h2 | rfl) | rfl
    · exact Nat.le_trans (hΓ_d f h2).le (by omega)
    · exact Nat.le_trans hlf_d.le (by omega)
    · exact hX_d
  have hf_s : f.size ≤ vs.length + 2 := by
    rcases hf with (h2 | rfl) | rfl
    · exact Nat.le_trans (hΓ_sz f h2) (by omega)
    · omega
    · exact hX_s
  exact ⟨by simp only [depth_imp_le, Nat.max_le]; omega, by simp only [size_imp_eq]; omega⟩

private theorem weak_mem_sub {n : Nat} (ΓL fs : List (AC02Formula n)) (X lf f : AC02Formula n)
    (hfs : fs = ΓL ++ [X]) (hf : f ∈ (ΓL ++ [lf]) ++ [X]) : f ∈ lf :: fs := by
  subst hfs; simp only [List.mem_append, List.mem_singleton] at hf ⊢
  rcases hf with (h1 | rfl) | rfl
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

private def emitParityTreeStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (vs : List (Fin n)) (rhs : Bool) (v : Fin n) (restLen : Nat)
    (fixed : List (Fin n × Bool)) (b : AC02Builder cnf d maxSz)
    (hlen_fix_le : fixed.length + 1 ≤ vs.length)
    (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz)
    (r0 : EmitRes b (.orList (fixedDisjuncts (fixed ++ [(v, false)]) ++
      [xorEqFormula (vs.map AC02Formula.var) rhs]))
      (b.steps.length + 2 ^ restLen * (8 * vs.length ^ 2 + 46 * vs.length + 20) - (10 * vs.length + 15)))
    (r1 : EmitRes r0.b (.orList (fixedDisjuncts (fixed ++ [(v, true)]) ++
      [xorEqFormula (vs.map AC02Formula.var) rhs]))
      (r0.b.steps.length + 2 ^ restLen * (8 * vs.length ^ 2 + 46 * vs.length + 20) - (10 * vs.length + 15))) :
    EmitRes b (.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]))
      (b.steps.length + 2 ^ (restLen + 1) * (8 * vs.length ^ 2 + 46 * vs.length + 20) - (10 * vs.length + 15)) :=
  let X := xorEqFormula (vs.map (AC02Formula.var (n := n))) rhs
  let ΓL := fixedDisjuncts fixed
  let pv : AC02Formula n := .var v
  let fs := ΓL ++ [X]
  have hB := parityTreeStep_bounds vs rhs v fixed hlen_fix_le hd6 hs_b
  have hr0_eq : ac02Get (ac02Run [] r1.b.steps) r0.idx = some (.orList ((ΓL ++ [pv]) ++ [X])) :=
    r1.mono _ _ (by simpa [ΓL, pv, X, fixedDisjuncts_append_singleton, List.append_assoc] using r0.get)
  have hr1_eq : ac02Get (ac02Run [] r1.b.steps) r1.idx = some (.orList ((ΓL ++ [pv.neg]) ++ [X])) := by
    simpa [ΓL, pv, X, fixedDisjuncts_append_singleton, List.append_assoc] using r1.get
  have hw0 := hB.weaken pv rfl (by have : pv.size = 1 := rfl; omega)
  let rW0 := emitOrWeaken r1.b r0.idx ((ΓL ++ [pv]) ++ [X]) (pv :: fs) hr0_eq
    (fun f hf => weak_mem_sub ΓL fs X pv f rfl hf)
    (fun f hf => (hw0.2.2 f hf).1) (fun f hf => (hw0.2.2 f hf).2) hw0.1 hw0.2.1
  have hw1 := hB.weaken pv.neg rfl (by have : pv.neg.size = 2 := rfl; omega)
  let rW1 := emitOrWeaken rW0.b r1.idx ((ΓL ++ [pv.neg]) ++ [X]) (pv.neg :: fs)
    (rW0.mono _ _ hr1_eq) (fun f hf => weak_mem_sub ΓL fs X pv.neg f rfl hf)
    (fun f hf => (hw1.2.2 f hf).1) (fun f hf => (hw1.2.2 f hf).2) hw1.1 hw1.2.1
  let rRes := emitResolveList rW1.b pv fs rW0.idx rW1.idx (rW1.mono _ _ rW0.get) rW1.get rfl
    hB.dFs hB.dOrFs hd6 hB.sRes
  ⟨rRes.b, rRes.idx,
    ac02Mono_trans r0.mono (ac02Mono_trans r1.mono (ac02Mono_trans rW0.mono (ac02Mono_trans rW1.mono rRes.mono))),
    by simpa [ΓL, X, fs] using rRes.get, by
    have h0 := r0.len_le; have h1 := r1.len_le
    have hw0L := rW0.len_le; have hw1L := rW1.len_le; have hrL := rRes.len_le
    have hΓ_len : ΓL.length = fixed.length := fixedDisjuncts_length fixed
    have hlen_w : ((ΓL ++ [pv]) ++ [X]).length = fixed.length + 2 := by simp [hΓ_len]
    have hlen_wn : ((ΓL ++ [pv.neg]) ++ [X]).length = fixed.length + 2 := by simp [hΓ_len]
    have hlen_fs : fs.length = fixed.length + 1 := by simp [fs, hΓ_len]
    have h10 : 10 * vs.length + 15 ≤ 2 ^ restLen * (8 * vs.length ^ 2 + 46 * vs.length + 20) := by
      have hp1 : 1 ≤ 2 ^ restLen := Nat.one_le_pow _ _ Nat.two_pos
      have hmul := Nat.mul_le_mul_right (8 * vs.length ^ 2 + 46 * vs.length + 20) hp1
      omega
    rw [Nat.pow_succ 2 restLen, Nat.mul_comm (2 ^ restLen) 2, Nat.mul_assoc]
    omega⟩

private def emitParityTree {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (vs : List (Fin n)) (rhs : Bool)
    (hCNF : ∀ c ∈ DAGResolutionWidthSize.parityClausesAux vs rhs, c ∈ cnf)
    (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz) :
    ∀ (rem : List (Fin n)) (fixed : List (Fin n × Bool)) (b : AC02Builder cnf d maxSz),
      fixed.map Prod.fst ++ rem = vs →
      EmitRes b (.orList (fixedDisjuncts fixed ++ [xorEqFormula (vs.map AC02Formula.var) rhs]))
        (b.steps.length + 2 ^ rem.length * (8 * vs.length ^ 2 + 46 * vs.length + 20) - (10 * vs.length + 15))
  | [] => fun fixed b hsplit => by
      have hmap_vs : fixed.map Prod.fst = vs := by simpa using hsplit
      simpa only [List.length_nil, Nat.pow_zero, Nat.one_mul] using
        emitParityTreeBase vs rhs hCNF hd6 hs_b fixed b hmap_vs
  | v :: rest => fun fixed b hsplit =>
      have hlen_fix_le : fixed.length + 1 ≤ vs.length := by
        have := congrArg List.length hsplit
        rw [List.length_append, List.length_map, List.length_cons] at this; omega
      have hsplit0 : (fixed ++ [(v, false)]).map Prod.fst ++ rest = vs := by
        simpa [List.map_append, List.append_assoc] using hsplit
      have hsplit1 : (fixed ++ [(v, true)]).map Prod.fst ++ rest = vs := by
        simpa [List.map_append, List.append_assoc] using hsplit
      let r0 := emitParityTree vs rhs hCNF hd6 hs_b rest (fixed ++ [(v, false)]) b hsplit0
      let r1 := emitParityTree vs rhs hCNF hd6 hs_b rest (fixed ++ [(v, true)]) r0.b hsplit1
      emitParityTreeStep vs rhs v rest.length fixed b hlen_fix_le hd6 hs_b r0 r1

private def emitParityFromCNF {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC02Builder cnf d maxSz) (vs : List (Fin n)) (rhs : Bool)
    (hCNF : ∀ c ∈ DAGResolutionWidthSize.parityClausesAux vs rhs, c ∈ cnf)
    (hd6 : 6 ≤ d) (hs_b : 32 * vs.length + 260 ≤ maxSz) :
    EmitRes b (xorEqFormula (vs.map .var) rhs)
      (b.steps.length + 2 ^ vs.length * (8 * vs.length ^ 2 + 46 * vs.length + 20)) :=
  let X := xorEqFormula (vs.map (AC02Formula.var (n := n))) rhs
  have hX_d : X.depth ≤ 1 := xorEq_vars_depth_le vs rhs
  have hX_s : X.size ≤ vs.length + 2 := xorEq_vars_size_le vs rhs
  let rTree := emitParityTree vs rhs hCNF hd6 hs_b vs [] b rfl
  let rLEM := emitLEM rTree.b X (by omega) (by omega)
  have htree_lem : ac02Get (ac02Run [] rLEM.b.steps) rTree.idx = some (.orList [X]) :=
    rLEM.mono _ _ (by simpa [fixedDisjuncts, X] using rTree.get)
  have himpX : ∀ p ∈ [rLEM.idx].zip [X],
      ac02Get (ac02Run [] rLEM.b.steps) p.1 = some (p.2.imp X) := fun p hp => by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
    subst hp; exact rLEM.get
  let rFinal := emitOrCases rLEM.b rTree.idx [X] X htree_lem [rLEM.idx] rfl himpX (by omega) (by omega)
  ⟨rFinal.b, rFinal.idx, ac02Mono_trans rTree.mono (ac02Mono_trans rLEM.mono rFinal.mono), rFinal.get, by
    have hT := rTree.len_le; have hL := rLEM.len_le; have hF := rFinal.len_le
    have hp1 : 1 ≤ 2 ^ vs.length := Nat.one_le_pow _ _ Nat.two_pos
    have hmul := Nat.mul_le_mul_right (8 * vs.length ^ 2 + 46 * vs.length + 20) hp1
    omega⟩

/-- Maximum raw literal length among all clauses in a CNF formula. -/
def maxCNFClauseLen {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) : Nat :=
  cnf.foldl (fun m c => max m c.length) 0

/-- Every clause `c ∈ cnf` has raw length bounded by `maxCNFClauseLen cnf`. -/
theorem length_le_maxCNFClauseLen {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {c : PigeonholeTreeResolution.Clause n} (hc : c ∈ cnf) :
    c.length ≤ maxCNFClauseLen cnf := by
  dsimp only [maxCNFClauseLen]
  suffices h : ∀ (cs : List (PigeonholeTreeResolution.Clause n)) (init : Nat),
      init ≤ cs.foldl (fun m d => max m d.length) init ∧
      ∀ d ∈ cs, d.length ≤ cs.foldl (fun m d => max m d.length) init from
    (h cnf 0).2 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨Nat.le_refl init, fun _ hd => False.elim (by cases hd)⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) ih1
      · exact ih2 x hrest

private theorem maxCNFClauseLen_le_of_all {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {w : Nat} (h : ∀ c ∈ cnf, c.length ≤ w) : maxCNFClauseLen cnf ≤ w := by
  dsimp only [maxCNFClauseLen]
  suffices hgen : ∀ (cs : List (PigeonholeTreeResolution.Clause n)) (init : Nat),
      init ≤ w → (∀ c ∈ cs, c.length ≤ w) →
      cs.foldl (fun m d => max m d.length) init ≤ w from
    hgen cnf 0 (Nat.zero_le w) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hds
      exact ih (max init d.length) (Nat.max_le.mpr ⟨hi, hds d List.mem_cons_self⟩)
        fun x hx => hds x (List.mem_cons_of_mem d hx)

private theorem parityWord_replicate_false :
    ∀ (k : Nat) (xs : List (Fin k)),
      AC0ParityLowerBound.parityWord (xs.map (fun _ => false)) = false
  | _, [] => rfl
  | k, _ :: xs => by
      rw [List.map_cons, AC0ParityLowerBound.parityWord_cons, Bool.false_xor]
      exact parityWord_replicate_false k xs

/-- If every `parityClausesAux vs rhs` clause belongs to `cnf`, then `vs.length ≤ maxCNFClauseLen cnf`. -/
theorem parityCNF_len_le_maxCNFClauseLen {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {vs : List (Fin n)} {rhs : Bool}
    (hCNF : (DAGResolutionWidthSize.parityClausesAux vs rhs).all (fun c => decide (c ∈ cnf)) = true) :
    vs.length ≤ maxCNFClauseLen cnf := by
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v vs' =>
      let ps : List (Fin n × Bool) := (v, !rhs) :: vs'.map fun u => (u, false)
      have hps_fst : ps.map Prod.fst = v :: vs' := by
        dsimp only [ps]; rw [List.map_cons, List.map_map]
        have hmap_fst : ∀ (xs : List (Fin n)),
            xs.map (Prod.fst ∘ fun u => (u, false)) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons u us ih => simp [Function.comp, ih]
        rw [hmap_fst]
      have hps_pw : AC0ParityLowerBound.parityWord (ps.map Prod.snd) = !rhs := by
        dsimp only [ps]
        rw [List.map_cons, AC0ParityLowerBound.parityWord_cons, List.map_map]
        have h0 := parityWord_replicate_false n vs'
        have hmap : vs'.map (Prod.snd ∘ fun u => (u, false)) = vs'.map (fun _ => false) := rfl
        rw [hmap, h0]
        cases rhs <;> rfl
      have hne : AC0ParityLowerBound.parityWord (ps.map Prod.snd) ≠ rhs := by
        rw [hps_pw]; cases rhs <;> simp
      let c : PigeonholeTreeResolution.Clause n := ps.map fun p => ⟨p.1, !p.2⟩
      have hc_aux : c ∈ DAGResolutionWidthSize.parityClausesAux (v :: vs') rhs := by
        rw [← hps_fst]; exact mem_parityClausesAux_of_ne ps rhs hne
      have hc_cnf : c ∈ cnf := decide_eq_true_eq.mp (List.all_eq_true.mp hCNF c hc_aux)
      have hlen : c.length = (v :: vs').length := by
        dsimp only [c, ps]; simp
      exact hlen ▸ length_le_maxCNFClauseLen hc_cnf

private def simLineToAC02 {n : Nat} : DAGResolutionWidthSize.ProofLine n → AC02Formula n
  | .inl c => clauseToAC02 (dedupLits c)
  | .inr e => xorEqFormula (e.vars.map AC02Formula.var) e.rhs

private structure SimState {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d maxSz : Nat)
    (prev : List (DAGResolutionWidthSize.ProofLine n)) where
  builder : AC02Builder cnf d maxSz
  lineMap : List Nat
  len_eq : lineMap.length = prev.length
  validPrev : ∀ l ∈ prev, match l with
    | .inl _ => True
    | .inr e => e.vars.length ≤ max (maxCNFClauseLen cnf) (2 * n)
  mapped : ∀ (k : Nat) (l : DAGResolutionWidthSize.ProofLine n),
    prev[k]? = some l →
    (lineMap[k]?).isSome = true ∧
    ∀ j, lineMap[k]? = some j →
      ac02Get (ac02Run [] builder.steps) j = some (simLineToAC02 l)

private def simLookup {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)}
    (st : SimState cnf d maxSz prev) (idx : Nat) (l : DAGResolutionWidthSize.ProofLine n)
    (hprev : prev[idx]? = some l) :
    { j : Nat // ac02Get (ac02Run [] st.builder.steps) j = some (simLineToAC02 l) } :=
  let h := st.mapped idx l hprev
  ⟨(st.lineMap[idx]?).getD 0, by
    cases hg : st.lineMap[idx]? with
    | none => have h1 := h.1; rw [hg] at h1; cases h1
    | some j => exact h.2 j hg⟩

private def castSimState {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    {p₁ p₂ : List (DAGResolutionWidthSize.ProofLine n)} (h : p₁ = p₂)
    (st : SimState cnf d maxSz p₁) : SimState cnf d maxSz p₂ where
  builder := st.builder
  lineMap := st.lineMap
  len_eq := h ▸ st.len_eq
  validPrev := h ▸ st.validPrev
  mapped := h ▸ st.mapped

private def simExtendState {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)}
    (st : SimState cnf d maxSz prev)
    (s : DAGResolutionWidthSize.ParityExtendedStep n)
    (b' : AC02Builder cnf d maxSz) (jNew : Nat)
    (hmono : AC02Mono st.builder.steps b'.steps)
    (hjNew : ac02Get (ac02Run [] b'.steps) jNew = some (simLineToAC02 s.line))
    (hboundNew : match s.line with
      | .inl _ => True
      | .inr e => e.vars.length ≤ max (maxCNFClauseLen cnf) (2 * n)) :
    SimState cnf d maxSz (prev ++ [s.line]) where
  builder := b'
  lineMap := st.lineMap ++ [jNew]
  len_eq := by simp [st.len_eq]
  validPrev := fun l hl => by
    rcases List.mem_append.mp hl with h1 | h2
    · exact st.validPrev l h1
    · obtain rfl := List.mem_singleton.mp h2; exact hboundNew
  mapped := fun k l hk => by
    by_cases hklt : k < prev.length
    · rw [List.getElem?_append_left hklt] at hk
      have hmap := st.mapped k l hk
      have hklt' : k < st.lineMap.length := st.len_eq ▸ hklt
      refine ⟨?_, fun j hj => ?_⟩
      · rw [List.getElem?_append_left hklt']; exact hmap.1
      · rw [List.getElem?_append_left hklt'] at hj
        exact hmono _ _ (hmap.2 j hj)
    · have hklen : k = prev.length := by
        have hlt : k < (prev ++ [s.line]).length := (List.getElem?_eq_some_iff.mp hk).1
        rw [List.length_append, List.length_singleton] at hlt; omega
      subst hklen
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hk
      injection hk with hleq; rw [← hleq]
      have hge : st.lineMap.length ≤ prev.length := Nat.le_of_eq st.len_eq
      let lm := st.lineMap ++ [jNew]
      have hpos : lm[prev.length]? = some jNew := by
        dsimp only [lm]; rw [List.getElem?_append_right hge, st.len_eq, Nat.sub_self, List.getElem?_cons_zero]
      refine ⟨by change lm[prev.length]?.isSome = true; rw [hpos]; rfl, fun j hj => ?_⟩
      change lm[prev.length]? = some j at hj; rw [hpos] at hj
      injection hj with hjeq; rw [← hjeq]; exact hjNew

@[simp] private theorem simExtendState_steps_length {n : Nat}
    {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    {prev : List (DAGResolutionWidthSize.ProofLine n)}
    (st : SimState cnf d maxSz prev) (s : DAGResolutionWidthSize.ParityExtendedStep n)
    (b' : AC02Builder cnf d maxSz) (jNew : Nat)
    (hmono : AC02Mono st.builder.steps b'.steps)
    (hjNew : ac02Get (ac02Run [] b'.steps) jNew = some (simLineToAC02 s.line))
    (hboundNew : match s.line with
      | .inl _ => True
      | .inr e => e.vars.length ≤ max (maxCNFClauseLen cnf) (2 * n)) :
    (simExtendState st s b' jNew hmono hjNew hboundNew).builder.steps.length = b'.steps.length :=
  rfl

private def simAxiomStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (c : PigeonholeTreeResolution.Clause n) (hc_cnf : c ∈ cnf) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.clauseStep (.axiomClause c)).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  let w := maxCNFClauseLen cnf
  let W := max w (2 * n)
  let maxSz := 32 * W + 280
  have hw_W : w ≤ W := Nat.le_max_left w (2 * n)
  have h2n_W : 2 * n ≤ W := Nat.le_max_right w (2 * n)
  have hc_len : c.length ≤ w := length_le_maxCNFClauseLen hc_cnf
  have hc_d : (clauseToAC02 c).depth ≤ 1 := by
    dsimp only [clauseToAC02]; exact depth_orList_le fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact (litToAC02_depth l).le
  have hc_s : (clauseToAC02 c).size ≤ 2 * w + 1 := by have := clauseToAC02_size c; omega
  let r1 := pushAxiomStep st.builder (.hyp c) (clauseToAC02 c)
    (decide_eq_true hc_cnf) (fun _ => rfl) (by omega) (by omega)
  let c' := dedupLits c
  have hc'_len : c'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul c
  have hc'_or_d : (AC02Formula.orList (c'.map litToAC02)).depth ≤ 1 :=
    depth_orList_le fun f hf => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact (litToAC02_depth l).le
  have hc'_or_s : (AC02Formula.orList (c'.map litToAC02)).size ≤ 4 * n + 1 := by
    have := clauseToAC02_size c'; dsimp only [clauseToAC02] at this; omega
  let r2 := emitOrWeaken r1.b r1.idx (c.map litToAC02) (c'.map litToAC02) r1.get
    (fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
    (fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      have : (litToAC02 l).depth = 0 := litToAC02_depth l
      simp only [depth_imp_le, Nat.max_le]; omega)
    (fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; have := litToAC02_size l
      simp only [size_imp_eq]; omega)
    (by omega) (by omega)
  have hjNew : ac02Get (ac02Run [] r2.b.steps) r2.idx =
      some (simLineToAC02 (DAGResolutionWidthSize.ParityExtendedStep.clauseStep (.axiomClause c)).line) := by
    simpa [simLineToAC02, DAGResolutionWidthSize.ParityExtendedStep.line,
      DAGResolutionWidthSize.DAGResStep.clause, clauseToAC02] using r2.get
  refine ⟨simExtendState st (.clauseStep (.axiomClause c)) r2.b r2.idx
    (ac02Mono_trans r1.mono r2.mono) hjNew trivial, ?_⟩
  show r2.b.steps.length ≤ _
  have h1 := r1.len_le; have h2 := r2.len_le
  have hlen_c : (c.map litToAC02).length = c.length := List.length_map _
  dsimp only [w] at hc_len
  have hpow0 : 0 ≤ 2 ^ maxCNFClauseLen cnf * (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) :=
    Nat.zero_le _
  omega

private def simWeakenStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (idx : Nat) (c c0 : PigeonholeTreeResolution.Clause n)
    (hprev : prev[idx]? = some (.inl c0)) (hsub : ∀ lt ∈ c0, lt ∈ c) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.clauseStep (.weaken idx c)).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  let w := maxCNFClauseLen cnf
  let W := max w (2 * n)
  let maxSz := 32 * W + 280
  have hw_W : w ≤ W := Nat.le_max_left w (2 * n)
  have h2n_W : 2 * n ≤ W := Nat.le_max_right w (2 * n)
  let p0 := simLookup st idx (.inl c0) hprev
  let c0' := dedupLits c0
  let c' := dedupLits c
  have hc0'_len : c0'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul c0
  have hc'_len : c'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul c
  have hc'_or_d : (AC02Formula.orList (c'.map litToAC02)).depth ≤ 1 :=
    depth_orList_le fun f hf => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact (litToAC02_depth l).le
  have hc'_or_s : (AC02Formula.orList (c'.map litToAC02)).size ≤ 4 * n + 1 := by
    have := clauseToAC02_size c'; dsimp only [clauseToAC02] at this; omega
  let r := emitOrWeaken st.builder p0.1 (c0'.map litToAC02) (c'.map litToAC02) p0.2
    (fun f hf => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
      exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr (hsub l (mem_dedupLits.mp hl)), rfl⟩)
    (fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      have : (litToAC02 l).depth = 0 := litToAC02_depth l
      simp only [depth_imp_le, Nat.max_le]; omega)
    (fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; have := litToAC02_size l
      simp only [size_imp_eq]; omega)
    (by omega) (by omega)
  have hjNew : ac02Get (ac02Run [] r.b.steps) r.idx =
      some (simLineToAC02 (DAGResolutionWidthSize.ParityExtendedStep.clauseStep (.weaken idx c)).line) := by
    simpa [simLineToAC02, DAGResolutionWidthSize.ParityExtendedStep.line,
      DAGResolutionWidthSize.DAGResStep.clause, clauseToAC02] using r.get
  refine ⟨simExtendState st (.clauseStep (.weaken idx c)) r.b r.idx r.mono hjNew trivial, ?_⟩
  show r.b.steps.length ≤ _
  have hlen := r.len_le
  have hlen_c : (c0'.map litToAC02).length = c0'.length := List.length_map _
  have hpow0 : 0 ≤ 2 ^ maxCNFClauseLen cnf * (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) :=
    Nat.zero_le _
  omega

private def simResolveStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (v : Fin n) (iL iR : Nat) (c cL cR : PigeonholeTreeResolution.Clause n)
    (hiL : prev[iL]? = some (.inl cL)) (hiR : prev[iR]? = some (.inl cR))
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.clauseStep (.resolve v iL iR c)).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  let w := maxCNFClauseLen cnf
  let W := max w (2 * n)
  let maxSz := 32 * W + 280
  have hw_W : w ≤ W := Nat.le_max_left w (2 * n)
  have h2n_W : 2 * n ≤ W := Nat.le_max_right w (2 * n)
  let pL := simLookup st iL (.inl cL) hiL
  let pR := simLookup st iR (.inl cR) hiR
  let cL' := dedupLits cL
  let cR' := dedupLits cR
  let c' := dedupLits c
  have hcL'_len : cL'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul cL
  have hcR'_len : cR'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul cR
  have hc'_len : c'.length ≤ 2 * n := DAGResolutionWidthSize.clauseWidth_le_two_mul c
  let r := emitResolve st.builder v cL' cR' c' pL.1 pR.1 pL.2 pR.2
    (fun lt hlt => by
      rcases hsubL lt (mem_dedupLits.mp hlt) with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (mem_dedupLits.mpr hc))
    (fun lt hlt => by
      rcases hsubR lt (mem_dedupLits.mp hlt) with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (mem_dedupLits.mpr hc))
    (by omega) (by omega)
  refine ⟨simExtendState st (.clauseStep (.resolve v iL iR c)) r.b r.idx r.mono r.get trivial, ?_⟩
  show r.b.steps.length ≤ _
  have hlen := r.len_le
  have hpow0 : 0 ≤ 2 ^ maxCNFClauseLen cnf * (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) :=
    Nat.zero_le _
  omega

private def simParityFromCNFStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (vs : List (Fin n)) (rhs : Bool)
    (hs : (DAGResolutionWidthSize.ParityExtendedStep.parityFromCNF vs rhs).isValid cnf prev = true) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.parityFromCNF vs rhs).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  let w := maxCNFClauseLen cnf
  let W := max w (2 * n)
  have hw_W : w ≤ W := Nat.le_max_left w (2 * n)
  dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
  have hvs_len : vs.length ≤ w := parityCNF_len_le_maxCNFClauseLen hs
  let r := emitParityFromCNF st.builder vs rhs
    (fun c hc => decide_eq_true_eq.mp (List.all_eq_true.mp hs c hc))
    (by omega) (by have := Nat.le_trans hvs_len hw_W; omega)
  refine ⟨simExtendState st (.parityFromCNF vs rhs) r.b r.idx r.mono r.get
    (Nat.le_trans hvs_len hw_W), ?_⟩
  show r.b.steps.length ≤ _
  have hlen := r.len_le
  have hpow : 2 ^ vs.length ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hvs_len
  have hpoly : 8 * vs.length ^ 2 + 46 * vs.length + 20 ≤ 8 * w ^ 2 + 46 * w + 20 := by
    have hsq : vs.length ^ 2 ≤ w ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hvs_len hvs_len
    omega
  have hmul := Nat.mul_le_mul hpow hpoly
  dsimp only [w] at hmul; omega

private def simParityAddStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (i j : Nat) (vs : List (Fin n)) (rhs : Bool)
    (hs : (DAGResolutionWidthSize.ParityExtendedStep.parityAdd i j vs rhs).isValid cnf prev = true) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.parityAdd i j vs rhs).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  let w := maxCNFClauseLen cnf
  let W := max w (2 * n)
  have h2n_W : 2 * n ≤ W := Nat.le_max_right w (2 * n)
  dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
  cases hi : prev[i]? with
  | none => rw [hi] at hs; cases hs
  | some l1 =>
      cases l1 with
      | inl _ => rw [hi] at hs; cases hs
      | inr e1 =>
          cases hj : prev[j]? with
          | none => rw [hi, hj] at hs; cases hs
          | some l2 =>
              rw [hi, hj] at hs
              cases l2 with
              | inl _ => cases hs
              | inr e2 =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                  let p1 := simLookup st i (.inr e1) hi
                  let p2 := simLookup st j (.inr e2) hj
                  have he1_len : e1.vars.length ≤ W :=
                    st.validPrev (.inr e1) (List.mem_of_getElem? hi)
                  have he2_len : e2.vars.length ≤ W :=
                    st.validPrev (.inr e2) (List.mem_of_getElem? hj)
                  have hvs_len : vs.length ≤ n := by
                    rw [hs.1]; dsimp only [DAGResolutionWidthSize.parityCancel]
                    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
                  let r := emitParityAdd st.builder p1.1 p2.1 e1.vars e2.vars vs e1.rhs e2.rhs rhs
                    p1.2 p2.2 hs.1 hs.2 (by omega) (by omega)
                  refine ⟨simExtendState st (.parityAdd i j vs rhs) r.b r.idx r.mono
                    r.get (Nat.le_trans hvs_len (by omega)), ?_⟩
                  show r.b.steps.length ≤ _
                  have hlen := r.len_le
                  have hpow0 : 0 ≤ 2 ^ maxCNFClauseLen cnf *
                      (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) := Nat.zero_le _
                  omega

private def simContraFromXorStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (i : Nat)
    (hs : (DAGResolutionWidthSize.ParityExtendedStep.contraFromXor i).isValid cnf prev = true) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
        (prev ++ [(DAGResolutionWidthSize.ParityExtendedStep.contraFromXor i).line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
  cases hi : prev[i]? with
  | none => rw [hi] at hs; cases hs
  | some l =>
      rw [hi] at hs
      cases l with
      | inl _ => cases hs
      | inr e =>
          have he : e = ⟨[], true⟩ := decide_eq_true_eq.mp hs
          let p := simLookup st i (.inr e) hi
          have hj_eq : ac02Get (ac02Run [] st.builder.steps) p.1 =
              some (xorEqFormula [] true) := by simpa [simLineToAC02, he] using p.2
          let r := emitContraFromXor st.builder p.1 hj_eq (by omega) (by omega)
          have hjNew : ac02Get (ac02Run [] r.b.steps) r.idx =
              some (simLineToAC02 (DAGResolutionWidthSize.ParityExtendedStep.contraFromXor i).line) := by
            simpa [simLineToAC02, DAGResolutionWidthSize.ParityExtendedStep.line,
              clauseToAC02, dedupLits] using r.get
          refine ⟨simExtendState st (.contraFromXor i) r.b r.idx r.mono hjNew trivial, ?_⟩
          show r.b.steps.length ≤ _
          have hlen := r.len_le
          have hpow0 : 0 ≤ 2 ^ maxCNFClauseLen cnf *
              (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) := Nat.zero_le _
          omega

private def simParityStep {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (prev : List (DAGResolutionWidthSize.ProofLine n))
    (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev)
    (s : DAGResolutionWidthSize.ParityExtendedStep n)
    (hs : s.isValid cnf prev = true) :
    { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) (prev ++ [s.line]) //
      st'.builder.steps.length ≤
        st.builder.steps.length +
          (2 ^ maxCNFClauseLen cnf *
            (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
           20 * n + maxCNFClauseLen cnf + 8) } := by
  cases s with
  | clauseStep ds =>
      cases ds with
      | axiomClause c => exact simAxiomStep prev st c (of_decide_eq_true hs)
      | weaken idx c =>
          dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
          cases hprev : prev[idx]? with
          | none => rw [hprev] at hs; cases hs
          | some l0 =>
              rw [hprev] at hs
              cases l0 with
              | inr _ => cases hs
              | inl c0 =>
                  exact simWeakenStep prev st idx c c0 hprev fun lt hlt =>
                    decide_eq_true_eq.mp (List.all_eq_true.mp hs lt hlt)
      | resolve v iL iR c =>
          dsimp only [DAGResolutionWidthSize.ParityExtendedStep.isValid] at hs
          cases hiL : prev[iL]? with
          | none => rw [hiL] at hs; cases hs
          | some lL =>
              cases lL with
              | inr _ => rw [hiL] at hs; cases hs
              | inl cL =>
                  cases hiR : prev[iR]? with
                  | none => rw [hiL, hiR] at hs; cases hs
                  | some lR =>
                      rw [hiL, hiR] at hs
                      cases lR with
                      | inr _ => cases hs
                      | inl cR =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                            Bool.or_eq_true] at hs
                          exact simResolveStep prev st v iL iR c cL cR hiL hiR hs.1.2 hs.2
  | parityFromCNF vs rhs => exact simParityFromCNFStep prev st vs rhs hs
  | parityAdd i j vs rhs => exact simParityAddStep prev st i j vs rhs hs
  | contraFromXor i => exact simContraFromXorStep prev st i hs

private def simParitySteps {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} :
    ∀ (steps : List (DAGResolutionWidthSize.ParityExtendedStep n))
      (prev : List (DAGResolutionWidthSize.ProofLine n))
      (st : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) prev),
      DAGResolutionWidthSize.parityExtStepsValid cnf prev steps = true →
      { st' : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
          (prev ++ steps.map DAGResolutionWidthSize.ParityExtendedStep.line) //
        st'.builder.steps.length ≤
          st.builder.steps.length + steps.length *
            (2 ^ maxCNFClauseLen cnf *
              (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
             20 * n + maxCNFClauseLen cnf + 8) }
  | [] => fun prev st _ => by rw [List.map_nil, List.append_nil]; exact ⟨st, by simp⟩
  | s :: ss => fun prev st hval => by
      dsimp only [DAGResolutionWidthSize.parityExtStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      obtain ⟨st1, h1⟩ := simParityStep prev st s hval.1
      obtain ⟨st2, h2⟩ := simParitySteps ss (prev ++ [s.line]) st1 hval.2
      have heq : prev ++ [s.line] ++ ss.map DAGResolutionWidthSize.ParityExtendedStep.line =
          prev ++ (s :: ss).map DAGResolutionWidthSize.ParityExtendedStep.line := by
        simp [List.map_cons, List.append_assoc]
      refine ⟨castSimState heq st2, ?_⟩
      change st2.builder.steps.length ≤ _
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.le_trans h2 (Nat.add_le_add_right h1 _)

private theorem ac02_p_simulates_resXor_finish {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResolutionWidthSize.ParityExtendedResProof cnf)
    (stFin : SimState cnf 6 (32 * max (maxCNFClauseLen cnf) (2 * n) + 280)
      ([] ++ π.steps.map DAGResolutionWidthSize.ParityExtendedStep.line))
    (hsteps : stFin.builder.steps.length ≤
      π.steps.length *
        (2 ^ maxCNFClauseLen cnf *
          (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
         20 * n + maxCNFClauseLen cnf + 8)) :
    ∃ π' : AC02BoundedProof cnf 6,
      let w := maxCNFClauseLen cnf
      let W := max w (2 * n)
      let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
      π'.proof.stepCount ≤ π.size * perStep + 6 ∧
      π'.proof.symbolSize ≤ (π.size * perStep + 6) * (32 * W + 280) + 1 := by
  let maxSz := 32 * max (maxCNFClauseLen cnf) (2 * n) + 280
  let lastIdx := π.steps.length - 1
  let lineList := π.steps.map DAGResolutionWidthSize.ParityExtendedStep.line
  have hlast_lt : lastIdx < lineList.length := by
    dsimp only [lineList]; rw [List.length_map]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  have hlast_eq : lineList[lastIdx]? = some (Sum.inl []) := by
    have h1 := List.getElem?_eq_getElem hlast_lt
    have h2 : lineList[lastIdx] = (π.steps.getLast π.nonempty).line := by
      dsimp only [lineList]; rw [List.getElem_map, List.getLast_eq_getElem]
    rw [h1, h2, π.last_nil]
  let pBot := simLookup stFin lastIdx (Sum.inl []) (by simpa only [List.nil_append] using hlast_eq)
  let rLEM := emitLEM stFin.builder (.orList [])
    (by have : (AC02Formula.orList ([] : List (AC02Formula n))).depth = 1 := rfl; omega)
    (by have : (AC02Formula.orList ([] : List (AC02Formula n))).size = 1 := rfl; omega)
  have hjBot_lem : ac02Get (ac02Run [] rLEM.b.steps) pBot.1 = some (.orList []) :=
    rLEM.mono _ _ pBot.2
  have hmp_v : (AC02Step.mp pBot.1 rLEM.idx).isValid cnf (ac02Run [] rLEM.b.steps) = true := by
    dsimp only [AC02Step.isValid, ac02Get] at hjBot_lem ⊢
    have hrL := rLEM.get; dsimp only [ac02Get] at hrL; rw [hjBot_lem, hrL]; exact decide_eq_true rfl
  have hmp_f : (AC02Step.mp pBot.1 rLEM.idx).formula (ac02Run [] rLEM.b.steps) = .orList [] := by
    dsimp only [AC02Step.formula, ac02Get] at *; have hrL := rLEM.get; dsimp only [ac02Get] at hrL
    rw [hrL]; rfl
  let rFin := rLEM.b.push (.mp pBot.1 rLEM.idx) hmp_v
    (by rw [hmp_f]; have : (AC02Formula.orList ([] : List (AC02Formula n))).depth = 1 := rfl; omega)
    (by rw [hmp_f]; have : (AC02Formula.orList ([] : List (AC02Formula n))).size = 1 := rfl; omega)
  have hne : rFin.1.steps ≠ [] :=
    List.append_ne_nil_of_right_ne_nil rLEM.b.steps (List.cons_ne_nil _ _)
  have hbot : (ac02Run [] rFin.1.steps).getD (rFin.1.steps.length - 1) (.const true) = .orList [] := by
    have hget := ac02Run_push_get rLEM.b.steps (.mp pBot.1 rLEM.idx)
    rw [hmp_f] at hget
    have hlen : (rLEM.b.steps ++ [AC02Step.mp pBot.1 rLEM.idx]).length - 1 = rLEM.b.steps.length := by simp
    dsimp only [rFin, AC02Builder.push, ac02Get] at hget ⊢
    rw [hlen, List.getD_eq_getElem?_getD, hget]; rfl
  have hL := rLEM.len_le
  have hF : rFin.1.steps.length = rLEM.b.steps.length + 1 := by simp [rFin, AC02Builder.push]
  have hlen_le : rFin.1.steps.length ≤
      π.size * (2 ^ maxCNFClauseLen cnf *
        (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8) + 6 := by
    dsimp only [DAGResolutionWidthSize.ParityExtendedResProof.size] at hsteps ⊢; omega
  exact ⟨rFin.1.toBoundedProof hne hbot, hlen_le,
    Nat.le_trans (rFin.1.toBoundedProof_symbolSize_le hne hbot)
      (Nat.succ_le_succ (Nat.mul_le_mul_right maxSz hlen_le))⟩

/-- **Polynomial `p`-Simulation of `Res(⊕)` in Depth-`6` `AC⁰[2]`-Frege (`[propext, Quot.sound]`):**
Every `ParityExtendedResProof cnf` over `n` variables with maximum CNF clause length
`w := maxCNFClauseLen cnf` embeds into a depth-`6` `AC02BoundedProof cnf 6` whose step count and total
symbol size grow polynomially in `π.size`, `n`, and `2 ^ w`. For bounded-width parity constraints
(`w = O(1)`), this yields a polynomial `p`-simulation of `Res(⊕)`. -/
theorem ac02_p_simulates_resXor {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π : DAGResolutionWidthSize.ParityExtendedResProof cnf) :
    ∃ π' : AC02BoundedProof cnf 6,
      let w := maxCNFClauseLen cnf
      let W := max w (2 * n)
      let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
      π'.proof.stepCount ≤ π.size * perStep + 6 ∧
      π'.proof.symbolSize ≤ (π.size * perStep + 6) * (32 * W + 280) + 1 :=
  let maxSz := 32 * max (maxCNFClauseLen cnf) (2 * n) + 280
  let st0 : SimState cnf 6 maxSz [] :=
    { builder := AC02Builder.empty cnf 6 maxSz
      lineMap := []
      len_eq := rfl
      validPrev := fun _ h => False.elim (by cases h)
      mapped := fun _ _ hk => by cases hk }
  let rAll := simParitySteps π.steps [] st0 π.valid
  ac02_p_simulates_resXor_finish π rAll.1
    (by have h := rAll.2; dsimp only [st0, AC02Builder.empty] at h; simpa using h)

/-- Every clause in `parityClausesAux vs target` has length at most `vs.length`. -/
theorem parityClausesAux_len_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) (c : PigeonholeTreeResolution.Clause n),
      c ∈ DAGResolutionWidthSize.parityClausesAux vs target → c.length ≤ vs.length
  | [], false, _, hc => by cases hc
  | [], true, c, hc => by
      simp only [DAGResolutionWidthSize.parityClausesAux, ↓reduceIte, List.mem_singleton] at hc
      subst hc; exact Nat.le_refl 0
  | v :: vs, target, c, hc => by
      simp only [DAGResolutionWidthSize.parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · exact Nat.succ_le_succ (parityClausesAux_len_le vs (!target) c' hc')
      · exact Nat.succ_le_succ (parityClausesAux_len_le vs target c' hc')

private theorem grid4Graph_numE_le (m : Nat) (hm : 2 ≤ m) :
    (DAGResolutionWidthSize.grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  dsimp only [DAGResolutionWidthSize.grid4Graph, DAGResolutionWidthSize.grid4NumE]
  have h1 : m * (m * (m * (m - 1))) ≤ m ^ 4 := by
    have h2 := Nat.mul_le_mul_left (m * (m * m)) (Nat.sub_le m 1)
    have hpow : m * (m * m) * m = m ^ 4 := by ring
    have hassoc : m * (m * (m * (m - 1))) = m * (m * m) * (m - 1) := by ring
    omega
  omega

private theorem gridTseitinCNF_maxClauseLen_le_8 (m : Nat) (hm : 2 ≤ m) :
    maxCNFClauseLen (DAGResolutionWidthSize.gridTseitinCNF m hm) ≤ 8 := by
  apply maxCNFClauseLen_le_of_all
  intro c hc
  dsimp only [DAGResolutionWidthSize.gridTseitinCNF, DAGResolutionWidthSize.tseitinCNF] at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  exact Nat.le_trans (parityClausesAux_len_le _ _ c hcv)
    (DAGResolutionWidthSize.grid4_maxDeg_le_8 m hm v)

private theorem ac02_resXor_poly_lift {n w mBound : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    (π0 : DAGResolutionWidthSize.ParityExtendedResProof cnf)
    (hw : maxCNFClauseLen cnf ≤ w) (hsz0 : π0.size ≤ mBound) :
    ∃ π : AC02BoundedProof cnf 6,
      let W := max w (2 * n)
      π.proof.stepCount ≤ mBound * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6 ∧
      π.proof.symbolSize ≤
        (mBound * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6) *
          (32 * W + 280) + 1 := by
  obtain ⟨π, hsz, hsym⟩ := ac02_p_simulates_resXor π0
  have hpow2 : 2 ^ maxCNFClauseLen cnf ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  have hw_poly :
      8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20 ≤ 8 * w ^ 2 + 46 * w + 20 := by
    have hsq : maxCNFClauseLen cnf ^ 2 ≤ w ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hw hw
    omega
  have hper :
      2 ^ maxCNFClauseLen cnf * (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8 ≤
      2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8 := by
    have hmul := Nat.mul_le_mul hpow2 hw_poly; omega
  have hsteps :
      π0.size * (2 ^ maxCNFClauseLen cnf *
          (8 * maxCNFClauseLen cnf ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8) + 6 ≤
      mBound * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6 :=
    Nat.add_le_add_right (Nat.mul_le_mul hsz0 hper) 6
  have hW_le : 32 * max (maxCNFClauseLen cnf) (2 * n) + 280 ≤ 32 * max w (2 * n) + 280 := by
    have hm : max (maxCNFClauseLen cnf) (2 * n) ≤ max w (2 * n) :=
      Nat.max_le.mpr ⟨Nat.le_trans hw (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    omega
  exact ⟨π, Nat.le_trans hsz hsteps,
    Nat.le_trans hsym (Nat.succ_le_succ (Nat.mul_le_mul hsteps hW_le))⟩

/-- **Polynomial Depth-`6` `AC⁰[2]`-Frege Refutation of `gridTseitinCNF` (`[propext, Quot.sound]`):**
Translating the `O(m^4)` `Res(⊕)` refutation via `ac02_p_simulates_resXor` gives an explicit
polynomial-size depth-`6` `AC02BoundedProof (gridTseitinCNF m hm) 6` (`≤ 500000 * m ^ 8` steps and
`≤ 130000000000 * m ^ 12` total symbols). -/
theorem gridTseitin_ac02_poly_refutation (m : Nat) (hm : 2 ≤ m) :
    ∃ π : AC02BoundedProof (DAGResolutionWidthSize.gridTseitinCNF m hm) 6,
      π.proof.stepCount ≤ 500000 * m ^ 8 ∧
      π.proof.symbolSize ≤ 130000000000 * m ^ 12 := by
  obtain ⟨π0, hπ0⟩ := DAGResolutionWidthSize.gridTseitin_parity_refutation_linear m hm
  obtain ⟨π, hsz, hsym⟩ := ac02_resXor_poly_lift π0 (gridTseitinCNF_maxClauseLen_le_8 m hm) hπ0
  have hn4 : (DAGResolutionWidthSize.grid4Graph m hm).numE ≤ 4 * m ^ 4 := grid4Graph_numE_le m hm
  have hm4 : 16 ≤ m ^ 4 := by have : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4; omega
  have hst : (2 * m ^ 4 + 1) *
      (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * (DAGResolutionWidthSize.grid4Graph m hm).numE + 8 + 8) + 6 ≤
      500000 * m ^ 8 := by
    have hmul : (2 * m ^ 4 + 1) *
        (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * (DAGResolutionWidthSize.grid4Graph m hm).numE + 8 + 8) ≤
        (3 * m ^ 4) * (16000 * m ^ 4) :=
      Nat.mul_le_mul (by omega) (by norm_num; omega)
    have h48 : (3 * m ^ 4) * (16000 * m ^ 4) = 48000 * m ^ 8 := by ring
    have hm8p : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  have hW : 32 * max 8 (2 * (DAGResolutionWidthSize.grid4Graph m hm).numE) + 280 ≤ 256000 * m ^ 4 := by
    have hmax : max 8 (2 * (DAGResolutionWidthSize.grid4Graph m hm).numE) ≤ 8 * m ^ 4 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega
  refine ⟨π, Nat.le_trans hsz hst, Nat.le_trans hsym (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul hst hW)) ?_)⟩
  have hm12 : (500000 * m ^ 8) * (256000 * m ^ 4) = 128000000000 * m ^ 12 := by ring
  have hm12p : 1 ≤ m ^ 12 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **Exponential Separation Between Depth-`6` `AC⁰[2]`-Frege and `DAGRes` (`[propext, Quot.sound]`):**
On `gridTseitinCNF m hm` (`N = m^4`), depth-`6` `AC⁰[2]`-Frege has polynomial refutations while every
`DAGResProof` requires size `≥ 2 ^ (m^2 / 4096)`, and no polynomial proof-size bound holds for
`checkDAGResProof`. -/
theorem gridTseitin_ac02_vs_dagRes_separation :
    (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ π : AC02BoundedProof (DAGResolutionWidthSize.gridTseitinCNF m hm) 6,
        π.proof.stepCount ≤ 500000 * m ^ 8 ∧
        π.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
    (∀ (m : Nat) (hm : 2 ≤ m)
      (π : DAGResolutionWidthSize.DAGResProof (DAGResolutionWidthSize.gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∀ c k : Nat, ∃ (m : Nat) (hm : 2 ≤ m) (x : List Bool),
      x = SATCertificate.encodeFormula (DAGResolutionWidthSize.gridTseitinCNF m hm).toFormula ∧
      OptimalProofSystems.unSatWord x = true ∧
      ∀ pf : List Bool, DAGResolutionWidthSize.checkDAGResProof x pf = true →
        c * (x.length + 1) ^ k < pf.length) :=
  ⟨gridTseitin_ac02_poly_refutation,
   DAGResolutionWidthSize.gridTseitin_dag_resolution_lower_bound,
   DAGResolutionWidthSize.dagRes_not_polyBounded⟩

/-- **Depth-`6` `AC⁰[2]`-Frege Refutation of Contradictory `𝔽₂` Linear Systems (`[propext, Quot.sound]`):**
Given an unsatisfiability certificate `(u, hker, hrhs)` for `M · x = b (mod 2)` whose rows each
support at most `w` variables, `f2LinearSystemCNF M b` has a depth-`6` `AC02BoundedProof` of size
polynomial in `m, n, 2^w`. -/
theorem f2LinearSystem_ac02_poly_refutation {m n w : Nat}
    (M : F2Matrix m n) (b : Fin m → Bool) (u : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot u (fun i => M i j) = false)
    (hrhs : f2Dot u b = true)
    (hw : ∀ i : Fin m, ((List.finRange n).filter fun j => M i j).length ≤ w) :
    ∃ π : AC02BoundedProof (f2LinearSystemCNF M b) 6,
      let W := max w (2 * n)
      π.proof.stepCount ≤ (2 * m + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6 ∧
      π.proof.symbolSize ≤
        ((2 * m + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6) *
          (32 * W + 280) + 1 := by
  obtain ⟨π0, hπ0⟩ := f2LinearSystem_resXor_refutation M b u hker hrhs
  refine ac02_resXor_poly_lift π0 ?_ hπ0
  apply maxCNFClauseLen_le_of_all
  intro c hc; dsimp only [f2LinearSystemCNF] at hc; rw [List.mem_flatMap] at hc
  obtain ⟨i, _, hci⟩ := hc
  exact Nat.le_trans (parityClausesAux_len_le _ _ c hci) (hw i)

/-- **Depth-`6` `AC⁰[2]`-Frege Refutation of `wrpFixedBCNF` (`[propext, Quot.sound]`):**
For any `n < m` and column-weight-`≤ w` matrix `B : F2Matrix n m`, the weak-rank-principle CNF
`wrpFixedBCNF B` (`A · B = I_m` over `𝔽₂`) admits a depth-`6` `AC02BoundedProof` of size
polynomial in `m, n, 2^w`. -/
theorem wrpFixedBCNF_ac02_bounded_weight_poly_refutation {m n w : Nat} (hlt : n < m)
    (B : F2Matrix n m)
    (hwB : ∀ j : Fin m, ((List.finRange n).filter fun k => B k j).length ≤ w) :
    (wrpFixedBCNF B).Unsatisfiable ∧
    ∃ π : AC02BoundedProof (wrpFixedBCNF B) 6,
      let W := max w (2 * (m * n))
      π.proof.stepCount ≤
        (2 * (m * m) + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * (m * n) + w + 8) + 6 ∧
      π.proof.symbolSize ≤
        ((2 * (m * m) + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * (m * n) + w + 8) + 6) *
          (32 * W + 280) + 1 := by
  obtain ⟨hunsat, π0, hπ0⟩ := wrpFixedBCNF_unsat_and_resXor_refutation hlt B
  refine ⟨hunsat, ac02_resXor_poly_lift π0 ?_ hπ0⟩
  apply maxCNFClauseLen_le_of_all
  intro c hc; dsimp only [wrpFixedBCNF, f2LinearSystemCNF] at hc; rw [List.mem_flatMap] at hc
  obtain ⟨ij, _, hci⟩ := hc
  have hclen := parityClausesAux_len_le _ _ c hci
  have hm_pos : 0 < m := by omega
  let i := ij.val / m
  let j : Fin m := ⟨ij.val % m, Nat.mod_lt _ hm_pos⟩
  have hi_lt : i < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ij.isLt (Nat.mul_comm m m))
  let M : F2Matrix (m * m) (m * n) := fun ij' ik =>
    let i' := ij'.val / m
    let j' := ij'.val % m
    let i'' := ik.val / n
    let k := ik.val % n
    if i' = i'' then B ⟨k, Nat.mod_lt _ (by
      by_cases hn : n = 0
      · subst hn; have := ik.isLt; simp at this
      · exact Nat.pos_of_ne_zero hn)⟩ ⟨j', Nat.mod_lt _ hm_pos⟩ else false
  let f : Fin n → Fin (m * n) := fun k => ⟨i * n + k.val, by
    have hk := k.isLt
    have h1 : i * n + k.val < i * n + n := Nat.add_lt_add_left hk _
    have h2 : i * n + n = (i + 1) * n := by rw [Nat.succ_mul]
    have h3 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi_lt
    omega⟩
  have hsub : ∀ ik ∈ rowSupport M ij, ik ∈ ((List.finRange n).filter fun k => B k j).map f := by
    intro ik hik; dsimp only [rowSupport] at hik
    rcases List.mem_filter.mp hik with ⟨_, hm⟩; dsimp only [M] at hm
    by_cases hn0 : n = 0
    · subst hn0; have := ik.isLt; simp at this
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases heq : ij.val / m = ik.val / n
      · simp only [heq, ↓reduceIte] at hm
        refine List.mem_map.mpr ⟨⟨ik.val % n, Nat.mod_lt _ hn_pos⟩,
          List.mem_filter.mpr ⟨List.mem_finRange _, hm⟩, Fin.ext ?_⟩
        dsimp only [f, i]; rw [heq, Nat.mul_comm, Nat.div_add_mod]
      · simp only [heq, ↓reduceIte, Bool.false_eq_true] at hm
  have hnd : (rowSupport M ij).Nodup := (List.nodup_finRange _).filter _
  have hlen_sub := nodup_length_le_of_subset _ _ hnd hsub
  rw [List.length_map] at hlen_sub
  exact Nat.le_trans hclen (Nat.le_trans hlen_sub (hwB j))

end PNP.AC02FregeWRPBarrier
