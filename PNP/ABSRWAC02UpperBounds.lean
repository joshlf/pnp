/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWBoundaryExpansion
import PNP.ProofComplexityGenerators
import PNP.AC02FregeResXorSim
import PNP.AC02FregeWRPBarrier

/-!
# Polynomial `Res(⊕)` and Depth-`6` `AC⁰[2]`-Frege Upper Bounds on Linear `NW` Generators

Establishes explicit polynomial-size refutations for `𝔽₂`-linear Nisan–Wigderson generators in
parity-extended resolution (`Res(⊕)`) and bounded-depth `AC⁰[2]`-Frege (depth `6`), both on the
linear-system CNF `f2LinearSystemCNF A b` and directly on the circuit `τ`-formula
`tauCNF (nwXorCircuit ℓ A) b`. Instantiating with `explicitABSRWGen` yields
`PolyBoundedOn (ac02FregeSystem 6) explicitABSRWGen` and
`¬ HardFor (ac02FregeSystem 6) explicitABSRWGen`, establishing the upper-bound side of the
Alekhnovich–Ben-Sasson–Razborov–Wigderson (*FOCS 2000* / *SICOMP 2002*) linear-versus-nonlinear
algebraic phase transition.

Prior-art acknowledgement: formalizes the `Res(⊕)` and `AC⁰[2]`-Frege Gaussian-elimination upper
bounds for `𝔽₂`-linear Nisan–Wigderson generators from Alekhnovich–Ben-Sasson–Razborov–Wigderson
(*FOCS 2000* / *SICOMP 2002*, *Pseudorandom Generators in Propositional Proof Complexity*) and
Krajíček (*Forcing with Random Variables and Proof Complexity 2011*); builds on
`PNP.ABSRWGeneratorCore`, `PNP.ABSRWBoundaryExpansion`, `PNP.ProofComplexityGenerators`,
`PNP.AC02FregeResXorSim`, and `PNP.AC02FregeWRPBarrier`, complementing `cslib-frontier`
(`Logics/Propositional/Resolution/TseitinExpander.lean`, `Foundations/Combinatorics/Expander/*`).

## Main Components

1. **Section 1 — Polynomial `Res(⊕)` & Depth-`6` `AC⁰[2]`-Frege Refutations of `f2LinearSystemCNF`:**
   - `nw_xor_generator_broken_by_resXor`: linear-size (`≤ 2 * m + 1`) `Res(⊕)` refutation for every
     inconsistent linear system `A x = b`.
   - `nw_xor_easy_in_resXor_and_ac02Frege` & `explicitExpanderMat_broken_by_resXor_and_ac02`:
     simultaneous `O(m)` `Res(⊕)` and `O(m^3)` depth-`6` `AC⁰[2]`-Frege refutations.

2. **Section 2 — Depth-`6` `AC⁰[2]`-Frege Circuit-Extraction Combinators:**
   - Verified `AC02Builder` combinators translating Tseitin clauses of `xor2Gates`, `.input`, and
     constant-`false` padded inputs directly into `xorEqFormula` lines, plus `xorCombine` +
     `xorMod2` parity-cancellation and contradiction extraction.

3. **Section 3 — Direct Polynomial-Size Depth-`6` `AC⁰[2]`-Frege Refutation of `tauCNF`:**
   - `tauCNF_nwXor_ac02_poly_refutation`: direct depth-`6` `AC⁰[2]`-Frege refutation of
     `tauCNF (nwXorCircuit (k + 1) A) b` with symbol size `O(m * k * (n + k))`.
   - `explicitABSRWGen_polyBoundedOn_ac02Frege` and `explicitABSRWGen_not_hardFor_ac02Frege`:
     `explicitABSRWGen` is polynomially bounded (quadratic in `tauSize`) and therefore not hard for
     `ac02FregeSystem 6`.
-/

namespace PNP.ABSRWGenerator

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.ProofComplexityGenerators
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem)
open PNP.HardnessVsRandomnessNW (finsetElems finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord)
open PNP.OracleCircuit (lookup evalGates)

/-! ## Section 1: Polynomial `Res(⊕)` & Depth-`6` `AC⁰[2]`-Frege on `f2LinearSystemCNF` -/

/-- **Theorem 2A — `𝔽₂`-Linear `NW` Generators Broken by `Res(⊕)` (`nw_xor_generator_broken_by_resXor`):**
for every `𝔽₂` matrix `A : F2Matrix m n` and every non-image target `b : Fin m → Bool`
(`∀ x, f2MatVec A x ≠ b`), the inconsistent linear system `f2LinearSystemCNF A b` has an explicit
linear-size (`≤ 2 * m + 1`) `ParityExtendedResProof` via constructive `𝔽₂` Gaussian elimination. -/
theorem nw_xor_generator_broken_by_resXor {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (hnon : ∀ x : Fin n → Bool, f2MatVec A x ≠ b) :
    ∃ π : ParityExtendedResProof (f2LinearSystemCNF A b), π.size ≤ 2 * m + 1 := by
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert A b hnon
  exact f2LinearSystem_resXor_refutation A b u hker hrhs

/-- **Theorem 2B — Simultaneous `Res(⊕)` and Depth-`6` `AC⁰[2]`-Frege Upper Bound on `NW_{A, ⊕}`:**
for any row-weight-`≤ D` matrix `A : F2Matrix m n` and any non-image `b`, `f2LinearSystemCNF A b`
admits both a linear-size (`≤ 2 * m + 1`) `Res(⊕)` refutation and a polynomial-size depth-`6`
`AC⁰[2]`-Frege refutation. -/
theorem nw_xor_easy_in_resXor_and_ac02Frege {m n D : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (hwt : HasBoundedRowWeight A D) (hnon : ∀ x : Fin n → Bool, f2MatVec A x ≠ b) :
    (∃ π : ParityExtendedResProof (f2LinearSystemCNF A b), π.size ≤ 2 * m + 1) ∧
    (∃ π : AC02BoundedProof (f2LinearSystemCNF A b) 6,
      let W := max D (2 * n)
      π.proof.stepCount ≤ (2 * m + 1) * (2 ^ D * (8 * D ^ 2 + 46 * D + 20) + 20 * n + D + 8) + 6 ∧
      π.proof.symbolSize ≤
        ((2 * m + 1) * (2 ^ D * (8 * D ^ 2 + 46 * D + 20) + 20 * n + D + 8) + 6) *
          (32 * W + 280) + 1) := by
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert A b hnon
  exact ⟨f2LinearSystem_resXor_refutation A b u hker hrhs,
    f2LinearSystem_ac02_poly_refutation A b u hker hrhs hwt⟩

/-- **Concrete `O(n)` `Res(⊕)` & `O(n^3)` Depth-`6` `AC⁰[2]`-Frege Refutation on `explicitExpanderMat`:**
specializes `nw_xor_easy_in_resXor_and_ac02Frege` to `A := explicitExpanderMat (n + 8)` (`D = 8`,
`m = 2 * (n + 8)`). -/
theorem explicitExpanderMat_broken_by_resXor_and_ac02 (n : Nat)
    (b : Fin (2 * (n + 8)) → Bool)
    (hnon : ∀ x : Fin (n + 8) → Bool, f2MatVec (explicitExpanderMat (n + 8)) x ≠ b) :
    (∃ π : ParityExtendedResProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b),
      π.size ≤ 4 * (n + 8) + 1) ∧
    (∃ π : AC02BoundedProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b) 6,
      π.proof.stepCount ≤ 3000000 * (n + 8) ^ 2 ∧
      π.proof.symbolSize ≤ 400000000 * (n + 8) ^ 3) := by
  let m0 := n + 8
  have hwt : HasBoundedRowWeight (explicitExpanderMat m0) 8 :=
    explicitExpanderMat_rowWeight_le_8 m0 (by omega)
  obtain ⟨⟨πr, hπr⟩, ⟨πa, hst, hsy⟩⟩ :=
    nw_xor_easy_in_resXor_and_ac02Frege (explicitExpanderMat m0) b hwt hnon
  have hm0 : 8 ≤ m0 := by dsimp only [m0]; omega
  have h1 : (2 * (2 * m0) + 1) * (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * m0 + 8 + 8) + 6 ≤
      3000000 * m0 ^ 2 := by
    have hA : 2 * (2 * m0) + 1 ≤ 5 * m0 := by omega
    have hB : 2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * m0 + 8 + 8 ≤ 30000 * m0 := by
      have hp1 : 2 ^ 8 = 256 := rfl
      have hp2 : 8 ^ 2 = 64 := rfl
      rw [hp1, hp2]; omega
    have hmul : (2 * (2 * m0) + 1) *
        (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * m0 + 8 + 8) ≤ 150000 * m0 ^ 2 := by
      calc (2 * (2 * m0) + 1) * (2 ^ 8 * (8 * 8 ^ 2 + 46 * 8 + 20) + 20 * m0 + 8 + 8)
          ≤ (5 * m0) * (30000 * m0) := Nat.mul_le_mul hA hB
        _ = 150000 * m0 ^ 2 := by ring
    have hpos : 6 ≤ m0 ^ 2 := by
      have : 64 ≤ m0 ^ 2 := by
        calc 64 = 8 ^ 2 := rfl
          _ ≤ m0 ^ 2 := Nat.pow_le_pow_left hm0 2
      omega
    exact Nat.le_trans (Nat.add_le_add_right hmul 6) (by omega)
  refine ⟨⟨πr, by omega⟩, ⟨πa, Nat.le_trans hst h1, ?_⟩⟩
  have hW : 32 * max 8 (2 * m0) + 280 ≤ 130 * m0 := by
    clear hst hsy h1 hwt hnon
    have hmax : max 8 (2 * m0) = 2 * m0 := Nat.max_eq_right (by omega)
    rw [hmax]; omega
  have hmul := Nat.mul_le_mul h1 hW
  have h3 : 3000000 * m0 ^ 2 * (130 * m0) + 1 ≤ 400000000 * m0 ^ 3 := by
    clear hst hsy h1 hW hmul hwt hnon
    have hcube : 3000000 * m0 ^ 2 * (130 * m0) = 390000000 * m0 ^ 3 := by ring
    rw [hcube]
    have hpos : 1 ≤ m0 ^ 3 := Nat.pow_pos (by omega)
    omega
  exact Nat.le_trans hsy (Nat.le_trans (Nat.succ_le_succ hmul) h3)


/-! ## Section 2: Depth-`6` `AC⁰[2]`-Frege Circuit-Extraction Combinators -/

private def getF {n : Nat} (l : List (AC02Formula n)) (i : Nat) : Option (AC02Formula n) :=
  l[i]?

private theorem ac02Run_prefix_lb {n : Nat} :
    ∀ (ss : List (AC02Step n)) (prev : List (AC02Formula n)) (i : Nat),
      i < prev.length → getF (ac02Run prev ss) i = prev[i]?
  | [], _, _, _ => rfl
  | s :: ss, prev, i, hi => by
      have h := ac02Run_prefix_lb ss (prev ++ [s.formula prev]) i (by simp; omega)
      rw [ac02Run, h, List.getElem?_append_left hi]

private theorem ac02Run_push_get_lb {n : Nat} (steps : List (AC02Step n)) (s : AC02Step n) :
    getF (ac02Run [] (steps ++ [s])) steps.length = some (s.formula (ac02Run [] steps)) := by
  dsimp only [getF]
  rw [ac02Run_append, ac02Run, ac02Run,
    List.getElem?_append_right (by rw [ac02Run_length, List.length_nil, Nat.zero_add]),
    ac02Run_length, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]

private theorem ac02Run_mono_get_lb {n : Nat} (s1 s2 : List (AC02Step n)) (i : Nat)
    (φ : AC02Formula n) (h : getF (ac02Run [] s1) i = some φ) :
    getF (ac02Run [] (s1 ++ s2)) i = some φ := by
  dsimp only [getF] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have hp := ac02Run_prefix_lb s2 (ac02Run [] s1) i hi
  dsimp only [getF] at hp
  rw [ac02Run_append, hp, h]

private theorem ac02_or_depth_le {n : Nat} (d : Nat) {fs : List (AC02Formula n)}
    (h : ∀ f ∈ fs, f.depth ≤ d) : (AC02Formula.orList fs).depth ≤ d + 1 := by
  dsimp only [AC02Formula.depth]
  suffices hm : AC02Formula.depth.maxDepth fs ≤ d by omega
  induction fs with
  | nil => exact Nat.zero_le d
  | cons f gs ih =>
      dsimp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem ac02_imp_depth {n : Nat} (φ ψ : AC02Formula n) :
    (φ.imp ψ).depth = 1 + max φ.depth ψ.depth := by
  dsimp only [AC02Formula.imp, AC02Formula.depth, AC02Formula.depth.maxDepth]
  simp only [Nat.max_zero]

private theorem ac02_imp_size {n : Nat} (φ ψ : AC02Formula n) :
    (φ.imp ψ).size = φ.size + ψ.size + 2 := by
  dsimp only [AC02Formula.imp, AC02Formula.size, AC02Formula.size.sumSize]
  omega

private theorem ac02_xorEq_depth {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool)
    (h : ∀ f ∈ fs, f.depth = 0) : (xorEqFormula fs rhs).depth ≤ 1 := by
  have hm : ∀ l : List (AC02Formula n), (∀ f ∈ l, f.depth = 0) →
      AC02Formula.depth.maxDepth l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons f gs ih =>
        dsimp only [AC02Formula.depth.maxDepth]
        rw [hl f List.mem_cons_self, ih fun g hg => hl g (List.mem_cons_of_mem f hg)]; rfl
  dsimp only [xorEqFormula]
  cases rhs <;> simp only [↓reduceIte, Bool.false_eq_true, AC02Formula.depth, hm fs h] <;> omega

private theorem ac02_xorEq_size {n : Nat} (fs : List (AC02Formula n)) (rhs : Bool)
    (h : ∀ f ∈ fs, f.size ≤ 1) : (xorEqFormula fs rhs).size ≤ fs.length + 2 := by
  have hs : ∀ l : List (AC02Formula n), (∀ f ∈ l, f.size ≤ 1) →
      AC02Formula.size.sumSize l ≤ l.length := by
    intro l hl
    induction l with
    | nil => exact Nat.le_refl 0
    | cons f gs ih =>
        dsimp only [AC02Formula.size.sumSize]
        have h1 := hl f List.mem_cons_self
        have h2 := ih fun g hg => hl g (List.mem_cons_of_mem f hg)
        rw [List.length_cons]; omega
  dsimp only [xorEqFormula]
  have hsum := hs fs h
  cases rhs <;> simp only [↓reduceIte, Bool.false_eq_true, AC02Formula.size] <;> omega

private theorem ac02Run_mono_of_ex {n : Nat} {s1 s2 : List (AC02Step n)}
    (hex : ∃ extra, s2 = s1 ++ extra) {i : Nat} {φ : AC02Formula n}
    (h : getF (ac02Run [] s1) i = some φ) :
    getF (ac02Run [] s2) i = some φ := by
  obtain ⟨extra, rfl⟩ := hex
  exact ac02Run_mono_get_lb s1 extra i φ h

private theorem ex_append_trans {α : Type} {a b c : List α}
    (h1 : ∃ e, b = a ++ e) (h2 : ∃ e, c = b ++ e) :
    ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, List.append_assoc a e1 e2⟩

private def ac02Push {n : Nat} {cnf : CNF n} {maxSz : Nat} (b : AC02Builder cnf 6 maxSz)
    (s : AC02Step n) (hv : s.isValid cnf (ac02Run [] b.steps) = true)
    (hd : (s.formula (ac02Run [] b.steps)).depth ≤ 6)
    (hs : (s.formula (ac02Run [] b.steps)).size ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (s.formula (ac02Run [] b.steps)) ∧
      p.1.steps.length = b.steps.length + 1 } :=
  let p := b.push s hv hd hs
  ⟨p, ⟨[s], rfl⟩, ac02Run_push_get_lb b.steps s, by simp [p, AC02Builder.push]⟩

private def ac02EmitHyp {n : Nat} {cnf : CNF n} {maxSz : Nat} (b : AC02Builder cnf 6 maxSz)
    (c : Clause n) (hc : c ∈ cnf) (hs : (clauseToAC02 c).size ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (clauseToAC02 c) ∧
      p.1.steps.length = b.steps.length + 1 } :=
  ac02Push b (.hyp c) (by dsimp only [AC02Step.isValid]; exact decide_eq_true hc)
    (by dsimp only [AC02Step.formula]; rw [clauseToAC02_depth]; omega) hs

private def ac02EmitMP {n : Nat} {cnf : CNF n} {maxSz : Nat} (b : AC02Builder cnf 6 maxSz)
    (i j : Nat) (φ ψ : AC02Formula n)
    (hi : getF (ac02Run [] b.steps) i = some φ) (hj : getF (ac02Run [] b.steps) j = some (φ.imp ψ))
    (hd : ψ.depth ≤ 6) (hs : ψ.size ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some ψ ∧
      p.1.steps.length = b.steps.length + 1 } := by
  have hv : (AC02Step.mp i j).isValid cnf (ac02Run [] b.steps) = true := by
    dsimp only [AC02Step.isValid, AC02Formula.imp, getF] at hi hj ⊢
    rw [hi, hj]; exact decide_eq_true rfl
  have hf : (AC02Step.mp i j).formula (ac02Run [] b.steps) = ψ := by
    dsimp only [AC02Step.formula, AC02Formula.imp, getF] at hj ⊢
    rw [hj]
  rcases ac02Push b (.mp i j) hv (hf ▸ hd) (hf ▸ hs) with ⟨⟨b1, i1⟩, h1⟩
  exact ⟨(b1, i1), h1.1, hf ▸ h1.2.1, h1.2.2⟩

private def ac02EmitChainImp {n : Nat} {cnf : CNF n} {maxSz : Nat} (b : AC02Builder cnf 6 maxSz)
    (α β γ : AC02Formula n) (iAB iBC : Nat)
    (hAB : getF (ac02Run [] b.steps) iAB = some (α.imp β))
    (hBC : getF (ac02Run [] b.steps) iBC = some (β.imp γ))
    (hα : α.depth ≤ 1) (hβ : β.depth ≤ 3) (hγ : γ.depth ≤ 3)
    (hsz : 3 * α.size + 2 * β.size + 2 * γ.size + 24 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (α.imp γ) ∧
      p.1.steps.length = b.steps.length + 5 } := by
  rcases ac02Push b (.axK (β.imp γ) α) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b1, i1⟩, h1⟩
  rcases ac02EmitMP b1 iBC i1 (β.imp γ) (α.imp (β.imp γ))
    (ac02Run_mono_of_ex h1.1 hBC) h1.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨b2, i2⟩, h2⟩
  rcases ac02Push b2 (.axS α β γ) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitMP b3 i2 i3 (α.imp (β.imp γ)) ((α.imp β).imp (α.imp γ))
    (ac02Run_mono_of_ex h3.1 h2.2.1) h3.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨b4, i4⟩, h4⟩
  have hex4 : ∃ e, b4.steps = b.steps ++ e :=
    ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 h4.1))
  rcases ac02EmitMP b4 iAB i4 (α.imp β) (α.imp γ)
    (ac02Run_mono_of_ex hex4 hAB) h4.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨b5, i5⟩, h5⟩
  exact ⟨(b5, i5), ex_append_trans hex4 h5.1, h5.2.1, by
    have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have h3l : b3.steps.length = b2.steps.length + 1 := h3.2.2
    have h4l : b4.steps.length = b3.steps.length + 1 := h4.2.2
    have h5l : b5.steps.length = b4.steps.length + 1 := h5.2.2
    dsimp only; omega⟩

private def ac02EmitId {n : Nat} {cnf : CNF n} {maxSz : Nat} (b : AC02Builder cnf 6 maxSz)
    (φ : AC02Formula n) (hφ_d : φ.depth ≤ 2) (hφ_s : 9 * φ.size + 30 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (φ.imp φ) ∧
      p.1.steps.length = b.steps.length + 5 } := by
  rcases ac02Push b (.axK φ (φ.imp φ)) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b1, i1⟩, h1⟩
  rcases ac02Push b1 (.axK φ φ) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b2, i2⟩, h2⟩
  rcases ac02Push b2 (.axS φ (φ.imp φ) φ) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitMP b3 i1 i3 _ ((φ.imp (φ.imp φ)).imp (φ.imp φ))
    (ac02Run_mono_of_ex (ex_append_trans h2.1 h3.1) h1.2.1) h3.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨b4, i4⟩, h4⟩
  rcases ac02EmitMP b4 i2 i4 _ (φ.imp φ)
    (ac02Run_mono_of_ex (ex_append_trans h3.1 h4.1) h2.2.1) h4.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨b5, i5⟩, h5⟩
  exact ⟨(b5, i5), ex_append_trans h1.1
    (ex_append_trans h2.1 (ex_append_trans h3.1 (ex_append_trans h4.1 h5.1))), h5.2.1, by
    have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have h3l : b3.steps.length = b2.steps.length + 1 := h3.2.2
    have h4l : b4.steps.length = b3.steps.length + 1 := h4.2.2
    have h5l : b5.steps.length = b4.steps.length + 1 := h5.2.2
    dsimp only; omega⟩

private def ac02EmitOrWeakenAux {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (gs : List (AC02Formula n)) (hgs_d : (AC02Formula.orList gs).depth ≤ 2)
    (hgs_s : (AC02Formula.orList gs).size + 24 ≤ maxSz) :
    ∀ (fs : List (AC02Formula n)) (b : AC02Builder cnf 6 maxSz),
      (∀ f ∈ fs, f ∈ gs) → (∀ f ∈ fs, f.depth ≤ 1) → (∀ f ∈ fs, f.size ≤ 20) →
      { p : AC02Builder cnf 6 maxSz × List Nat //
        (∃ extra, p.1.steps = b.steps ++ extra) ∧
        p.2.length = fs.length ∧
        (∀ pr ∈ p.2.zip fs,
          getF (ac02Run [] p.1.steps) pr.1 = some (pr.2.imp (.orList gs))) ∧
        p.1.steps.length = b.steps.length + fs.length }
  | [], b, _, _, _ =>
      ⟨(b, []), ⟨[], by simp⟩, rfl, fun _ h => False.elim (by cases h), by simp⟩
  | f :: fs, b, hsub, hfd, hfs => by
      have hf_in : f ∈ gs := hsub f List.mem_cons_self
      let k := gs.idxOf f
      have hk_lt : k < gs.length := List.idxOf_lt_length_of_mem hf_in
      have hk_eq : gs.getD k (.const false) = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact List.getElem_idxOf hk_lt
      have hfd0 : f.depth ≤ 1 := hfd f List.mem_cons_self
      have hfs0 : f.size ≤ 20 := hfs f List.mem_cons_self
      have hstep_f : (AC02Step.axOrIntro gs k).formula (ac02Run [] b.steps) =
          f.imp (.orList gs) := by
        dsimp only [AC02Step.formula]; simp only [hk_lt, ↓reduceIte, hk_eq]
      rcases ac02Push b (.axOrIntro gs k) rfl
        (by rw [hstep_f, ac02_imp_depth]; omega)
        (by rw [hstep_f, ac02_imp_size]; omega) with ⟨⟨b1, i1⟩, h1⟩
      rcases ac02EmitOrWeakenAux gs hgs_d hgs_s fs b1
        (fun g hg => hsub g (List.mem_cons_of_mem f hg))
        (fun g hg => hfd g (List.mem_cons_of_mem f hg))
        (fun g hg => hfs g (List.mem_cons_of_mem f hg)) with ⟨⟨b2, is2⟩, h2⟩
      refine ⟨(b2, i1 :: is2), ex_append_trans h1.1 h2.1,
        by simp [h2.2.1], fun pr hpr => ?_, by
        have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
        have h2l : b2.steps.length = b1.steps.length + fs.length := h2.2.2.2
        dsimp only; rw [List.length_cons]; omega⟩
      rcases List.mem_cons.mp hpr with rfl | htail
      · exact ac02Run_mono_of_ex h2.1 (hstep_f ▸ h1.2.1)
      · exact h2.2.2.1 pr htail

private def ac02EmitOrWeaken {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (idx : Nat) (fs gs : List (AC02Formula n))
    (hidx : getF (ac02Run [] b.steps) idx = some (.orList fs))
    (hsub : ∀ f ∈ fs, f ∈ gs) (hfd : ∀ f ∈ fs, f.depth ≤ 1) (hfs : ∀ f ∈ fs, f.size ≤ 20)
    (hgs_d : (AC02Formula.orList gs).depth ≤ 2)
    (hgs_s : (AC02Formula.orList gs).size + 24 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList gs) ∧
      p.1.steps.length = b.steps.length + fs.length + 1 } := by
  rcases ac02EmitOrWeakenAux gs hgs_d hgs_s fs b hsub hfd hfs with ⟨⟨b1, is1⟩, h1⟩
  have hidx1 := ac02Run_mono_of_ex h1.1 hidx
  have hv : (AC02Step.orCases idx is1 (.orList gs)).isValid cnf (ac02Run [] b1.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hidx1 ⊢
    rw [hidx1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨h1.2.1, fun pr hpr => h1.2.2.1 pr hpr⟩
  rcases ac02Push b1 (.orCases idx is1 (.orList gs)) hv
    (by dsimp only [AC02Step.formula]; omega)
    (by dsimp only [AC02Step.formula]; omega) with ⟨⟨b2, i2⟩, h2⟩
  exact ⟨(b2, i2), ex_append_trans h1.1 h2.1, h2.2.1, by
    have h1l : b1.steps.length = b.steps.length + fs.length := h1.2.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    dsimp only; omega⟩

private def ac02EmitElimDoubleNeg {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (idx : Nat) (v : AC02Formula n) (fs : List (AC02Formula n))
    (hidx : getF (ac02Run [] b.steps) idx = some (.orList (v.neg.neg :: fs)))
    (hv_d : v.depth = 0) (hv_s : v.size ≤ 2)
    (hfd : ∀ f ∈ fs, f.depth ≤ 1) (hfs : ∀ f ∈ fs, f.size ≤ 20)
    (hres_s : 4 * (AC02Formula.orList (v :: fs)).size + 80 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList (v :: fs)) ∧
      p.1.steps.length = b.steps.length + fs.length + 8 } := by
  let G : AC02Formula n := .orList (v :: fs)
  have hG_s : G.size = (AC02Formula.orList (v :: fs)).size := rfl
  have hG_d : G.depth ≤ 2 := ac02_or_depth_le 1 fun f hf => by
    rcases List.mem_cons.mp hf with rfl | htail
    · omega
    · exact hfd f htail
  rcases ac02Push b (.axDN v) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth, AC02Formula.depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size, AC02Formula.size]; omega) with ⟨⟨b1, i1⟩, h1⟩
  have hsf : (AC02Step.axOrIntro (v :: fs) 0).formula (ac02Run [] b1.steps) = v.imp G := rfl
  rcases ac02Push b1 (.axOrIntro (v :: fs) 0) rfl
    (by rw [hsf, ac02_imp_depth]; omega)
    (by rw [hsf, ac02_imp_size]; omega) with ⟨⟨b2, i2⟩, h2⟩
  rcases ac02EmitChainImp b2 v.neg.neg v G i1 i2
    (ac02Run_mono_of_ex h2.1 h1.2.1) (hsf ▸ h2.2.1)
    (by simp only [AC02Formula.depth]; omega) (by omega) (by omega)
    (by simp only [AC02Formula.size]; omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitOrWeakenAux (v :: fs) hG_d (by omega) fs b3
    (fun f hf => List.mem_cons_of_mem v hf) hfd hfs with ⟨⟨b4, is4⟩, h4⟩
  have hex4 : ∃ e, b4.steps = b.steps ++ e :=
    ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 h4.1))
  have hidx4 := ac02Run_mono_of_ex hex4 hidx
  have hi3_4 := ac02Run_mono_of_ex h4.1 h3.2.1
  have hv : (AC02Step.orCases idx (i3 :: is4) G).isValid cnf (ac02Run [] b4.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hidx4 ⊢; rw [hidx4]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by simp [h4.2.1], fun pr hpr => ?_⟩
    rcases List.mem_cons.mp hpr with rfl | htail
    · exact hi3_4
    · exact h4.2.2.1 pr htail
  rcases ac02Push b4 (.orCases idx (i3 :: is4) G) hv
    (by dsimp only [AC02Step.formula]; omega)
    (by dsimp only [AC02Step.formula]; omega) with ⟨⟨b5, i5⟩, h5⟩
  exact ⟨(b5, i5), ex_append_trans hex4 h5.1, h5.2.1, by
    have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have h3l : b3.steps.length = b2.steps.length + 5 := h3.2.2
    have h4l : b4.steps.length = b3.steps.length + fs.length := h4.2.2.2
    have h5l : b5.steps.length = b4.steps.length + 1 := h5.2.2
    dsimp only; omega⟩

private def ac02EmitResolveOr {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (α : AC02Formula n) (fs gs : List (AC02Formula n))
    (iL iR : Nat)
    (hL : getF (ac02Run [] b.steps) iL = some (.orList (α :: fs)))
    (hR : getF (ac02Run [] b.steps) iR = some (.orList (α.neg :: gs)))
    (hα_d : α.depth ≤ 1) (hα_s : α.size ≤ 10)
    (hfs_d : ∀ f ∈ fs, f.depth ≤ 1) (hgs_d : ∀ g ∈ gs, g.depth ≤ 1)
    (hfs_s : ∀ f ∈ fs, f.size ≤ 20) (hgs_s : ∀ g ∈ gs, g.size ≤ 20)
    (hres_s : 4 * (AC02Formula.orList (fs ++ gs)).size + 140 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList (fs ++ gs)) ∧
      p.1.steps.length ≤ b.steps.length + fs.length + 7 * gs.length + 8 } := by
  let C : AC02Formula n := .orList (fs ++ gs)
  have hC_s : C.size = (AC02Formula.orList (fs ++ gs)).size := rfl
  have hC_d : C.depth ≤ 2 := ac02_or_depth_le 1 fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · exact hfs_d f h1
    · exact hgs_d f h2
  rcases ac02Push b (.axExFalso α C) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth, AC02Formula.depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size, AC02Formula.size]; omega) with ⟨⟨b1, iEx⟩, h1⟩
  rcases ac02Push b1 (.axK C α) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b2, iK⟩, h2⟩
  have hGImps : ∀ (ls : List (AC02Formula n)) (b0 : AC02Builder cnf 6 maxSz),
      (∀ g ∈ ls, g ∈ fs ++ gs) → (∀ g ∈ ls, g.depth ≤ 1) → (∀ g ∈ ls, g.size ≤ 20) →
      getF (ac02Run [] b0.steps) iK = some (C.imp (α.imp C)) →
      { p : AC02Builder cnf 6 maxSz × List Nat //
        (∃ extra, p.1.steps = b0.steps ++ extra) ∧
        p.2.length = ls.length ∧
        (∀ pr ∈ p.2.zip ls, getF (ac02Run [] p.1.steps) pr.1 = some (pr.2.imp (α.imp C))) ∧
        p.1.steps.length = b0.steps.length + 6 * ls.length } := by
    intro ls
    induction ls with
    | nil =>
        intro b0 _ _ _ _
        exact ⟨(b0, []), ⟨[], by simp⟩, rfl, fun _ h => False.elim (by cases h), by simp⟩
    | cons g rest ih =>
        intro b0 hsub hgd hgs hk0
        have hg_in : g ∈ fs ++ gs := hsub g List.mem_cons_self
        let k := (fs ++ gs).idxOf g
        have hk_lt : k < (fs ++ gs).length := List.idxOf_lt_length_of_mem hg_in
        have hk_eq : (fs ++ gs).getD k (.const false) = g := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
          exact List.getElem_idxOf hk_lt
        have hgd0 := hgd g List.mem_cons_self
        have hgs0 := hgs g List.mem_cons_self
        have hsf : (AC02Step.axOrIntro (fs ++ gs) k).formula (ac02Run [] b0.steps) = g.imp C := by
          dsimp only [AC02Step.formula, C]; simp only [hk_lt, ↓reduceIte, hk_eq]
        rcases ac02Push b0 (.axOrIntro (fs ++ gs) k) rfl
          (by rw [hsf, ac02_imp_depth]; omega)
          (by rw [hsf, ac02_imp_size]; omega) with ⟨⟨bO, iO⟩, hO⟩
        have hk1 := ac02Run_mono_of_ex hO.1 hk0
        rcases ac02EmitChainImp bO g C (α.imp C) iO iK (hsf ▸ hO.2.1) hk1
          hgd0 (by omega) (by simp only [ac02_imp_depth]; omega)
          (by simp only [ac02_imp_size]; omega) with ⟨⟨bCh, iCh⟩, hCh⟩
        rcases ih bCh (fun x hx => hsub x (List.mem_cons_of_mem g hx))
          (fun x hx => hgd x (List.mem_cons_of_mem g hx))
          (fun x hx => hgs x (List.mem_cons_of_mem g hx))
          (ac02Run_mono_of_ex hCh.1 hk1) with ⟨⟨bR, isR⟩, hR⟩
        refine ⟨(bR, iCh :: isR), ex_append_trans hO.1 (ex_append_trans hCh.1 hR.1),
          by simp [hR.2.1], fun pr hpr => ?_, by
          have hOl : bO.steps.length = b0.steps.length + 1 := hO.2.2
          have hChl : bCh.steps.length = bO.steps.length + 5 := hCh.2.2
          have hRl : bR.steps.length = bCh.steps.length + 6 * rest.length := hR.2.2.2
          dsimp only; rw [List.length_cons]; omega⟩
        rcases List.mem_cons.mp hpr with rfl | htail
        · exact ac02Run_mono_of_ex hR.1 hCh.2.1
        · exact hR.2.2.1 pr htail
  rcases hGImps gs b2 (fun g hg => List.mem_append_right fs hg) hgs_d hgs_s h2.2.1 with
    ⟨⟨b3, isGs⟩, h3⟩
  have hex3 : ∃ e, b3.steps = b.steps ++ e :=
    ex_append_trans h1.1 (ex_append_trans h2.1 h3.1)
  have hR_3 := ac02Run_mono_of_ex hex3 hR
  have hEx_3 := ac02Run_mono_of_ex (ex_append_trans h2.1 h3.1) h1.2.1
  have hv_imp : (AC02Step.orCases iR (iEx :: isGs) (α.imp C)).isValid cnf
      (ac02Run [] b3.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hR_3 ⊢; rw [hR_3]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by simp [h3.2.1], fun pr hpr => ?_⟩
    rcases List.mem_cons.mp hpr with rfl | htail
    · exact hEx_3
    · exact h3.2.2.1 pr htail
  rcases ac02Push b3 (.orCases iR (iEx :: isGs) (α.imp C)) hv_imp
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨b4, iImp⟩, h4⟩
  rcases ac02EmitOrWeakenAux (fs ++ gs) hC_d (by omega) fs b4
    (fun f hf => List.mem_append_left gs hf) hfs_d hfs_s with ⟨⟨b5, isFs⟩, h5⟩
  have hex5 : ∃ e, b5.steps = b.steps ++ e :=
    ex_append_trans hex3 (ex_append_trans h4.1 h5.1)
  have hL_5 := ac02Run_mono_of_ex hex5 hL
  have hImp_5 := ac02Run_mono_of_ex h5.1 h4.2.1
  have hv_end : (AC02Step.orCases iL (iImp :: isFs) C).isValid cnf (ac02Run [] b5.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hL_5 ⊢; rw [hL_5]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by simp [h5.2.1], fun pr hpr => ?_⟩
    rcases List.mem_cons.mp hpr with rfl | htail
    · exact hImp_5
    · exact h5.2.2.1 pr htail
  rcases ac02Push b5 (.orCases iL (iImp :: isFs) C) hv_end
    (by dsimp only [AC02Step.formula]; omega)
    (by dsimp only [AC02Step.formula]; omega) with ⟨⟨b6, i6⟩, h6⟩
  exact ⟨(b6, i6), ex_append_trans hex5 h6.1, h6.2.1, by
    have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have h3l : b3.steps.length = b2.steps.length + 6 * gs.length := h3.2.2.2
    have h4l : b4.steps.length = b3.steps.length + 1 := h4.2.2
    have h5l : b5.steps.length = b4.steps.length + fs.length := h5.2.2.2
    have h6l : b6.steps.length = b5.steps.length + 1 := h6.2.2
    dsimp only; omega⟩

private def ac02EmitRes {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (α : AC02Formula n) (fs gs hs : List (AC02Formula n))
    (iL iR : Nat)
    (hL : getF (ac02Run [] b.steps) iL = some (.orList fs))
    (hR : getF (ac02Run [] b.steps) iR = some (.orList gs))
    (hsubL : ∀ f ∈ fs, f = α ∨ f ∈ hs)
    (hsubR : ∀ g ∈ gs, g = α.neg ∨ g ∈ hs)
    (hα_d : α.depth ≤ 1) (hα_s : α.size ≤ 10)
    (hhs_d : ∀ h ∈ hs, h.depth ≤ 1) (hhs_s : ∀ h ∈ hs, h.size ≤ 16)
    (hmax : 8 * (AC02Formula.orList hs).size + 200 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList hs) ∧
      p.1.steps.length ≤ b.steps.length + fs.length + gs.length + 10 * hs.length + 12 } := by
  have hfs_d : ∀ f ∈ fs, f.depth ≤ 1 := fun f hf => by
    rcases hsubL f hf with rfl | h2; exact hα_d; exact hhs_d f h2
  have hfs_s : ∀ f ∈ fs, f.size ≤ 20 := fun f hf => by
    rcases hsubL f hf with rfl | h2; omega; have := hhs_s f h2; omega
  have hgs_d : ∀ g ∈ gs, g.depth ≤ 1 := fun g hg => by
    rcases hsubR g hg with rfl | h2; simp [AC02Formula.depth]; omega; exact hhs_d g h2
  have hgs_s : ∀ g ∈ gs, g.size ≤ 20 := fun g hg => by
    rcases hsubR g hg with rfl | h2; simp [AC02Formula.size]; omega; have := hhs_s g h2; omega
  have h1_d : (AC02Formula.orList (α :: hs)).depth ≤ 2 := ac02_or_depth_le 1 fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h2; exact hα_d; exact hhs_d f h2
  have h2_d : (AC02Formula.orList (α.neg :: hs)).depth ≤ 2 := ac02_or_depth_le 1 fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h2; simp [AC02Formula.depth]; omega; exact hhs_d f h2
  have h3_d : (AC02Formula.orList hs).depth ≤ 2 := ac02_or_depth_le 1 hhs_d
  have hsum_app : AC02Formula.size.sumSize (hs ++ hs) =
      AC02Formula.size.sumSize hs + AC02Formula.size.sumSize hs := by
    have hgen : ∀ l1 l2 : List (AC02Formula n),
        AC02Formula.size.sumSize (l1 ++ l2) =
          AC02Formula.size.sumSize l1 + AC02Formula.size.sumSize l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [AC02Formula.size.sumSize]
      | cons x xs ih => simp [AC02Formula.size.sumSize, ih]; omega
    exact hgen hs hs
  have hsz_hh : (AC02Formula.orList (hs ++ hs)).size ≤ 2 * (AC02Formula.orList hs).size := by
    simp only [AC02Formula.size, hsum_app]; omega
  rcases ac02EmitOrWeaken b iL fs (α :: hs) hL
    (fun f hf => by rcases hsubL f hf with rfl | h2; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h2)
    hfs_d hfs_s h1_d
    (by simp only [AC02Formula.size, AC02Formula.size.sumSize] at hmax ⊢; omega) with ⟨⟨b1, i1⟩, h1⟩
  rcases ac02EmitOrWeaken b1 iR gs (α.neg :: hs)
    (ac02Run_mono_of_ex h1.1 hR)
    (fun g hg => by rcases hsubR g hg with rfl | h2; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h2)
    hgs_d hgs_s h2_d
    (by simp only [AC02Formula.size, AC02Formula.size.sumSize] at hmax ⊢; omega) with ⟨⟨b2, i2⟩, h2⟩
  rcases ac02EmitResolveOr b2 α hs hs i1 i2
    (ac02Run_mono_of_ex h2.1 h1.2.1) h2.2.1 hα_d hα_s hhs_d hhs_d
    (fun h hh => by have := hhs_s h hh; omega) (fun h hh => by have := hhs_s h hh; omega)
    (by omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitOrWeaken b3 i3 (hs ++ hs) hs h3.2.1
    (fun h hh => by rcases List.mem_append.mp hh with h1 | h2 <;> assumption)
    (fun h hh => by rcases List.mem_append.mp hh with h1 | h2 <;> exact hhs_d h ‹_›)
    (fun h hh => by rcases List.mem_append.mp hh with h1 | h2 <;> (have := hhs_s h ‹_›; omega))
    h3_d (by omega) with ⟨⟨b4, i4⟩, h4⟩
  have hlen_hh : (hs ++ hs).length = hs.length + hs.length := List.length_append
  exact ⟨(b4, i4), ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 h4.1)),
    h4.2.1, by
    have h1l : b1.steps.length = b.steps.length + fs.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + gs.length + 1 := h2.2.2
    have h3l : b3.steps.length ≤ b2.steps.length + hs.length + 7 * hs.length + 8 := h3.2.2
    have h4l : b4.steps.length = b3.steps.length + (hs ++ hs).length + 1 := h4.2.2
    dsimp only; omega⟩

private def ac02EmitStripSingletonOr {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (idx : Nat) (X : AC02Formula n)
    (hidx : getF (ac02Run [] b.steps) idx = some (.orList [X]))
    (hX_d : X.depth ≤ 1) (hX_s : 9 * X.size + 30 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some X ∧
      p.1.steps.length = b.steps.length + 6 } := by
  rcases ac02EmitId b X (by omega) hX_s with ⟨⟨b1, iId⟩, h1⟩
  have hidx1 := ac02Run_mono_of_ex h1.1 hidx
  have hv : (AC02Step.orCases idx [iId] X).isValid cnf (ac02Run [] b1.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hidx1 ⊢; rw [hidx1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨rfl, fun pr hpr => ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hpr
    subst hpr; exact h1.2.1
  rcases ac02Push b1 (.orCases idx [iId] X) hv
    (by dsimp only [AC02Step.formula]; omega)
    (by dsimp only [AC02Step.formula]; omega) with ⟨⟨b2, i2⟩, h2⟩
  exact ⟨(b2, i2), ex_append_trans h1.1 h2.1, h2.2.1, by
    have h1l : b1.steps.length = b.steps.length + 5 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 1 := h2.2.2
    dsimp only; omega⟩

private def ac02EmitUnpack2Imp {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (A B C : AC02Formula n) (iImp : Nat)
    (hImp : getF (ac02Run [] b.steps) iImp = some (A.imp (B.imp C)))
    (hA_d : A.depth ≤ 1) (hB_d : B.depth ≤ 1) (hC_d : C.depth ≤ 1)
    (hA_s : A.size ≤ 8) (hB_s : B.size ≤ 8) (hC_s : C.size ≤ 8) (hsz : 500 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList [A.neg, B.neg, C]) ∧
      p.1.steps.length ≤ b.steps.length + 40 } := by
  let G : AC02Formula n := .orList [A.neg, B.neg, C]
  have hG_d : G.depth ≤ 2 := ac02_or_depth_le 1 fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · simp only [AC02Formula.depth]; omega
    · simp only [AC02Formula.depth]; omega
    · omega
  have hG_s : G.size ≤ 28 := by
    dsimp only [G, AC02Formula.size, AC02Formula.size.sumSize]; omega
  have hsA : ∀ prev, (AC02Step.axOrIntro [A.neg, B.neg, C] 0).formula prev = A.neg.imp G :=
    fun _ => rfl
  have hsB : ∀ prev, (AC02Step.axOrIntro [A.neg, B.neg, C] 1).formula prev = B.neg.imp G :=
    fun _ => rfl
  have hsC : ∀ prev, (AC02Step.axOrIntro [A.neg, B.neg, C] 2).formula prev = C.imp G :=
    fun _ => rfl
  rcases ac02Push b (.axOrIntro [A.neg, B.neg, C] 0) rfl
    (by rw [hsA, ac02_imp_depth]; simp only [AC02Formula.depth]; omega)
    (by rw [hsA, ac02_imp_size]; simp only [AC02Formula.size]; omega) with ⟨⟨bA, iA⟩, hA⟩
  rcases ac02Push bA (.axOrIntro [A.neg, B.neg, C] 1) rfl
    (by rw [hsB, ac02_imp_depth]; simp only [AC02Formula.depth]; omega)
    (by rw [hsB, ac02_imp_size]; simp only [AC02Formula.size]; omega) with ⟨⟨bB, iB⟩, hB⟩
  rcases ac02Push bB (.axOrIntro [A.neg, B.neg, C] 2) rfl
    (by rw [hsC, ac02_imp_depth]; omega)
    (by rw [hsC, ac02_imp_size]; omega) with ⟨⟨bC, iC⟩, hC⟩
  rcases ac02EmitId bC B (by omega) (by omega) with ⟨⟨bIdB, iIdB⟩, hIdB⟩
  rcases ac02EmitId bIdB (B.imp C) (by simp only [ac02_imp_depth]; omega)
    (by simp only [ac02_imp_size]; omega) with ⟨⟨bIdBC, iIdBC⟩, hIdBC⟩
  rcases ac02Push bIdBC (.axS (B.imp C) B C) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bS1, iS1⟩, hS1⟩
  rcases ac02EmitMP bS1 iIdBC iS1 _ (((B.imp C).imp B).imp ((B.imp C).imp C))
    (ac02Run_mono_of_ex hS1.1 hIdBC.2.1) hS1.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨bM1, iM1⟩, hM1⟩
  rcases ac02Push bM1 (.axK B (B.imp C)) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bK1, iK1⟩, hK1⟩
  rcases ac02EmitChainImp bK1 B ((B.imp C).imp B) ((B.imp C).imp C) iK1 iM1
    hK1.2.1 (ac02Run_mono_of_ex hK1.1 hM1.2.1) hB_d
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_depth]; omega)
    (by simp only [ac02_imp_size]; omega) with ⟨⟨bBToC, iBToC⟩, hBToC⟩
  rcases ac02Push bBToC (.axK (C.imp G) (B.imp C)) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bK2, iK2⟩, hK2⟩
  have hex_C_K2 : ∃ e, bK2.steps = bC.steps ++ e :=
    ex_append_trans hIdB.1 (ex_append_trans hIdBC.1 (ex_append_trans hS1.1
      (ex_append_trans hM1.1 (ex_append_trans hK1.1 (ex_append_trans hBToC.1 hK2.1)))))
  rcases ac02EmitMP bK2 iC iK2 _ ((B.imp C).imp (C.imp G))
    (ac02Run_mono_of_ex hex_C_K2 (hsC _ ▸ hC.2.1)) hK2.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨bM2, iM2⟩, hM2⟩
  rcases ac02Push bM2 (.axS (B.imp C) C G) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bS2, iS2⟩, hS2⟩
  rcases ac02EmitMP bS2 iM2 iS2 _ (((B.imp C).imp C).imp ((B.imp C).imp G))
    (ac02Run_mono_of_ex hS2.1 hM2.2.1) hS2.2.1
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_size]; omega) with ⟨⟨bCG, iCG⟩, hCG⟩
  have hex_BC_CG : ∃ e, bCG.steps = bBToC.steps ++ e :=
    ex_append_trans hK2.1 (ex_append_trans hM2.1 (ex_append_trans hS2.1 hCG.1))
  rcases ac02EmitChainImp bCG B ((B.imp C).imp C) ((B.imp C).imp G) iBToC iCG
    (ac02Run_mono_of_ex hex_BC_CG hBToC.2.1) hCG.2.1 hB_d
    (by simp only [ac02_imp_depth]; omega) (by simp only [ac02_imp_depth]; omega)
    (by simp only [ac02_imp_size]; omega) with ⟨⟨bBToG, iBToG⟩, hBToG⟩
  rcases ac02Push bBToG (.axK G (B.imp C)) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bKG, iKG⟩, hKG⟩
  have hex_C_KG : ∃ e, bKG.steps = bC.steps ++ e :=
    ex_append_trans hex_C_K2 (ex_append_trans hM2.1 (ex_append_trans hS2.1
      (ex_append_trans hCG.1 (ex_append_trans hBToG.1 hKG.1))))
  rcases ac02EmitChainImp bKG B.neg G ((B.imp C).imp G) iB iKG
    (ac02Run_mono_of_ex (ex_append_trans hC.1 hex_C_KG) (hsB _ ▸ hB.2.1)) hKG.2.1
    (by simp only [AC02Formula.depth]; omega) (by omega)
    (by simp only [ac02_imp_depth]; omega)
    (by simp only [ac02_imp_size, AC02Formula.size]; omega) with ⟨⟨bBNeg, iBNeg⟩, hBNeg⟩
  have hex_IdB_BN : ∃ e, bBNeg.steps = bIdB.steps ++ e :=
    ex_append_trans hIdBC.1 (ex_append_trans hS1.1 (ex_append_trans hM1.1
      (ex_append_trans hK1.1 (ex_append_trans hBToC.1 (ex_append_trans hex_BC_CG
        (ex_append_trans hBToG.1 (ex_append_trans hKG.1 hBNeg.1)))))))
  have hIdB_f : getF (ac02Run [] bBNeg.steps) iIdB = some (.orList [B.neg, B]) :=
    ac02Run_mono_of_ex hex_IdB_BN hIdB.2.1
  have hBToG_f := ac02Run_mono_of_ex (ex_append_trans hKG.1 hBNeg.1) hBToG.2.1
  have hv_bc : (AC02Step.orCases iIdB [iBNeg, iBToG] ((B.imp C).imp G)).isValid
      cnf (ac02Run [] bBNeg.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hIdB_f ⊢; rw [hIdB_f]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨rfl, fun pr hpr => ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · exact hBNeg.2.1
    · exact hBToG_f
  rcases ac02Push bBNeg (.orCases iIdB [iBNeg, iBToG] ((B.imp C).imp G)) hv_bc
    (by simp only [AC02Step.formula, ac02_imp_depth]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size]; omega) with ⟨⟨bBC, iBC⟩, hBC⟩
  have hex_A_BC : ∃ e, bBC.steps = bA.steps ++ e :=
    ex_append_trans hB.1 (ex_append_trans hC.1 (ex_append_trans hex_C_KG
      (ex_append_trans hBNeg.1 hBC.1)))
  have hImp_f : getF (ac02Run [] bBC.steps) iImp = some (.orList [A.neg, B.imp C]) :=
    ac02Run_mono_of_ex (ex_append_trans hA.1 hex_A_BC) hImp
  have hA_f := ac02Run_mono_of_ex hex_A_BC (hsA _ ▸ hA.2.1)
  have hv_end : (AC02Step.orCases iImp [iA, iBC] G).isValid cnf (ac02Run [] bBC.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hImp_f ⊢; rw [hImp_f]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨rfl, fun pr hpr => ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · exact hA_f
    · exact hBC.2.1
  rcases ac02Push bBC (.orCases iImp [iA, iBC] G) hv_end
    (by dsimp only [AC02Step.formula]; omega)
    (by dsimp only [AC02Step.formula]; omega) with ⟨⟨bEnd, iEnd⟩, hEnd⟩
  exact ⟨(bEnd, iEnd), ex_append_trans hA.1 (ex_append_trans hex_A_BC hEnd.1), hEnd.2.1, by
    have hAl : bA.steps.length = b.steps.length + 1 := hA.2.2
    have hBl : bB.steps.length = bA.steps.length + 1 := hB.2.2
    have hCl : bC.steps.length = bB.steps.length + 1 := hC.2.2
    have hIdBl : bIdB.steps.length = bC.steps.length + 5 := hIdB.2.2
    have hIdBCl : bIdBC.steps.length = bIdB.steps.length + 5 := hIdBC.2.2
    have hS1l : bS1.steps.length = bIdBC.steps.length + 1 := hS1.2.2
    have hM1l : bM1.steps.length = bS1.steps.length + 1 := hM1.2.2
    have hK1l : bK1.steps.length = bM1.steps.length + 1 := hK1.2.2
    have hBToCl : bBToC.steps.length = bK1.steps.length + 5 := hBToC.2.2
    have hK2l : bK2.steps.length = bBToC.steps.length + 1 := hK2.2.2
    have hM2l : bM2.steps.length = bK2.steps.length + 1 := hM2.2.2
    have hS2l : bS2.steps.length = bM2.steps.length + 1 := hS2.2.2
    have hCGl : bCG.steps.length = bS2.steps.length + 1 := hCG.2.2
    have hBToGl : bBToG.steps.length = bCG.steps.length + 5 := hBToG.2.2
    have hKGl : bKG.steps.length = bBToG.steps.length + 1 := hKG.2.2
    have hBNegl : bBNeg.steps.length = bKG.steps.length + 5 := hBNeg.2.2
    have hBCl : bBC.steps.length = bBNeg.steps.length + 1 := hBC.2.2
    have hEndl : bEnd.steps.length = bBC.steps.length + 1 := hEnd.2.2
    dsimp only; omega⟩

private def varF {n : Nat} (v : Fin n) : AC02Formula n :=
  AC02Formula.var v

private def nvarF {n : Nat} (v : Fin n) : AC02Formula n :=
  AC02Formula.neg (AC02Formula.var v)

private def posLitF {n : Nat} (v : Fin n) (s : Bool) : AC02Formula n :=
  if s then varF v else nvarF v

private def negLitF {n : Nat} (v : Fin n) (s : Bool) : AC02Formula n :=
  if s then nvarF v else varF v

private theorem varF_depth {n : Nat} (v : Fin n) : (varF v).depth = 0 := rfl

private theorem varF_size {n : Nat} (v : Fin n) : (varF v).size = 1 := rfl

private theorem nvarF_depth {n : Nat} (v : Fin n) : (nvarF v).depth = 0 := rfl

private theorem nvarF_size {n : Nat} (v : Fin n) : (nvarF v).size = 2 := rfl

private theorem posLitF_depth {n : Nat} (v : Fin n) (s : Bool) : (posLitF v s).depth = 0 := by
  cases s <;> rfl

private theorem posLitF_size {n : Nat} (v : Fin n) (s : Bool) : (posLitF v s).size ≤ 2 := by
  cases s with
  | false => exact Nat.le_refl 2
  | true => exact Nat.le_succ 1

private theorem negLitF_depth {n : Nat} (v : Fin n) (s : Bool) : (negLitF v s).depth = 0 := by
  cases s <;> rfl

private theorem negLitF_size {n : Nat} (v : Fin n) (s : Bool) : (negLitF v s).size ≤ 2 := by
  cases s with
  | false => exact Nat.le_succ 1
  | true => exact Nat.le_refl 2

private theorem sumSize_le_of_forall {n : Nat} (k : Nat) :
    ∀ (fs : List (AC02Formula n)), (∀ f ∈ fs, f.size ≤ k) →
      AC02Formula.size.sumSize fs ≤ k * fs.length
  | [], _ => Nat.zero_le _
  | f :: gs, h => by
      have h1 := h f List.mem_cons_self
      have h2 := sumSize_le_of_forall k gs fun g hg => h g (List.mem_cons_of_mem f hg)
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.mul_succ]; omega

private def ac02EmitResLit {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (p : AC02Formula n) (fs1 fs2 gs : List (AC02Formula n))
    (i1 i2 : Nat)
    (h1 : getF (ac02Run [] b.steps) i1 = some (.orList fs1))
    (h2 : getF (ac02Run [] b.steps) i2 = some (.orList fs2))
    (hsub1 : ∀ f ∈ fs1, f = p ∨ f ∈ gs) (hsub2 : ∀ f ∈ fs2, f = p.neg ∨ f ∈ gs)
    (hpd : p.depth ≤ 1) (hps : p.size ≤ 6)
    (hgd : ∀ h ∈ gs, h.depth ≤ 1) (hgs : ∀ h ∈ gs, h.size ≤ 6)
    (hlen1 : fs1.length ≤ 4) (hlen2 : fs2.length ≤ 4) (hleng : gs.length ≤ 4)
    (hsz : 600 ≤ maxSz) :
    { q : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, q.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] q.1.steps) q.2 = some (.orList gs) ∧
      q.1.steps.length ≤ b.steps.length + 60 } := by
  have hgsz : 8 * (AC02Formula.orList gs).size + 200 ≤ maxSz := by
    have hsum := sumSize_le_of_forall 6 gs hgs
    dsimp only [AC02Formula.size]; omega
  rcases ac02EmitRes b p fs1 fs2 gs i1 i2 h1 h2 hsub1 hsub2 hpd (by omega) hgd
    (fun h hh => Nat.le_trans (hgs h hh) (by omega)) hgsz with ⟨⟨b1, iEnd⟩, hEnd⟩
  exact ⟨(b1, iEnd), hEnd.1, hEnd.2.1, by
    have hl : b1.steps.length ≤ b.steps.length + fs1.length + fs2.length + 10 * gs.length + 12 :=
      hEnd.2.2
    dsimp only; omega⟩

private def ac02EmitResVar {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (v : Fin n) (fs1 fs2 gs : List (AC02Formula n))
    (i1 i2 : Nat)
    (h1 : getF (ac02Run [] b.steps) i1 = some (.orList fs1))
    (h2 : getF (ac02Run [] b.steps) i2 = some (.orList fs2))
    (hsub1 : ∀ f ∈ fs1, f = varF v ∨ f ∈ gs) (hsub2 : ∀ f ∈ fs2, f = nvarF v ∨ f ∈ gs)
    (hgd : ∀ h ∈ gs, h.depth ≤ 1) (hgs : ∀ h ∈ gs, h.size ≤ 6)
    (hlen1 : fs1.length ≤ 4) (hlen2 : fs2.length ≤ 4) (hleng : gs.length ≤ 4)
    (hsz : 600 ≤ maxSz) :
    { q : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, q.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] q.1.steps) q.2 = some (.orList gs) ∧
      q.1.steps.length ≤ b.steps.length + 60 } :=
  ac02EmitResLit b (varF v) fs1 fs2 gs i1 i2 h1 h2 hsub1 hsub2
    (by simp only [varF_depth]; omega) (by simp only [varF_size]; omega)
    hgd hgs hlen1 hlen2 hleng hsz

private theorem clause1_size_le {n : Nat} (v : Fin n) (s : Bool) :
    (clauseToAC02 [⟨v, s⟩]).size ≤ 3 := by
  cases s with
  | false =>
      change 1 + (2 + 0) ≤ 3; omega
  | true =>
      change 1 + (1 + 0) ≤ 3; omega

private theorem clause2_size_le {n : Nat} (v1 v2 : Fin n) (s1 s2 : Bool) :
    (clauseToAC02 [⟨v1, s1⟩, ⟨v2, s2⟩]).size ≤ 5 := by
  have heq : clauseToAC02 [⟨v1, s1⟩, ⟨v2, s2⟩] = .orList [posLitF v1 s1, posLitF v2 s2] := by
    cases s1 <;> cases s2 <;> rfl
  have h1 := posLitF_size v1 s1
  have h2 := posLitF_size v2 s2
  rw [heq]
  dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
  omega

private def ac02EmitUnitXorEq {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (v : Fin n) (s : Bool)
    (hc : [⟨v, s⟩] ∈ cnf) (hsz : 200 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (xorEqFormula [varF v] s) ∧
      p.1.steps.length = b.steps.length + 9 } := by
  have hcl_sz : (clauseToAC02 [⟨v, s⟩]).size ≤ maxSz :=
    Nat.le_trans (clause1_size_le v s) (by omega)
  rcases ac02EmitHyp b [⟨v, s⟩] hc hcl_sz with ⟨⟨b1, i1⟩, h1⟩
  let lv : AC02Formula n := posLitF v s
  have hl_eq : clauseToAC02 [⟨v, s⟩] = .orList [lv] := by
    cases s <;> rfl
  have hld : lv.depth ≤ 1 := by
    have := posLitF_depth v s; dsimp only [lv]; omega
  have hls : lv.size ≤ 2 := posLitF_size v s
  rcases ac02EmitStripSingletonOr b1 i1 lv (hl_eq ▸ h1.2.1) hld (by omega) with ⟨⟨b2, i2⟩, h2⟩
  have hdX : (xorEqFormula [varF v] s).depth ≤ 1 :=
    ac02_xorEq_depth _ _ fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl
  have hsX : (xorEqFormula [varF v] s).size ≤ 3 :=
    ac02_xorEq_size _ _ fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact Nat.le_refl 1
  have hax_eq : (AC02Step.axXorSingleton (varF v) s).formula (ac02Run [] b2.steps) =
      lv.imp (xorEqFormula [varF v] s) := by
    cases s <;> rfl
  rcases ac02Push b2 (.axXorSingleton (varF v) s) rfl
    (by rw [hax_eq, ac02_imp_depth]; omega)
    (by rw [hax_eq, ac02_imp_size]; omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitMP b3 i2 i3 lv (xorEqFormula [varF v] s)
    (ac02Run_mono_of_ex h3.1 h2.2.1) (hax_eq ▸ h3.2.1)
    (by omega) (by omega) with ⟨⟨b4, i4⟩, h4⟩
  exact ⟨(b4, i4), ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 h4.1)),
    h4.2.1, by
    have h1l : b1.steps.length = b.steps.length + 1 := h1.2.2
    have h2l : b2.steps.length = b1.steps.length + 6 := h2.2.2
    have h3l : b3.steps.length = b2.steps.length + 1 := h3.2.2
    have h4l : b4.steps.length = b3.steps.length + 1 := h4.2.2
    dsimp only; omega⟩

private def ac02EmitCleanNeg {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (idx : Nat) (v : Fin n) (s : Bool)
    (fs : List (AC02Formula n))
    (hidx : getF (ac02Run [] b.steps) idx = some (.orList ((posLitF v s).neg :: fs)))
    (hfd : ∀ f ∈ fs, f.depth ≤ 1) (hfs : ∀ f ∈ fs, f.size ≤ 20)
    (hsz : 4 * (AC02Formula.orList (negLitF v s :: fs)).size + 80 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList (negLitF v s :: fs)) ∧
      p.1.steps.length ≤ b.steps.length + fs.length + 8 } := by
  cases s with
  | true =>
      exact ⟨(b, idx), ⟨[], (List.append_nil _).symm⟩, hidx, by dsimp only; omega⟩
  | false =>
      rcases ac02EmitElimDoubleNeg b idx (varF v) fs hidx rfl (by simp only [varF_size]; omega)
        hfd hfs hsz with ⟨⟨b1, i1⟩, h1⟩
      exact ⟨(b1, i1), h1.1, h1.2.1, by
        have h1l : b1.steps.length = b.steps.length + fs.length + 8 := h1.2.2
        dsimp only; omega⟩

private def ac02EmitInputEq {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (g x : Fin n)
    (hc1 : [⟨g, false⟩, ⟨x, true⟩] ∈ cnf) (hc2 : [⟨g, true⟩, ⟨x, false⟩] ∈ cnf)
    (hsz : 600 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (xorEqFormula [varF g, varF x] false) ∧
      p.1.steps.length ≤ b.steps.length + 350 } := by
  let X : AC02Formula n := xorEqFormula [varF g, varF x] false
  have hXd : X.depth ≤ 1 := ac02_xorEq_depth _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl
  have hXs : X.size ≤ 4 := ac02_xorEq_size _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Nat.le_refl 1
  rcases ac02EmitHyp b [⟨g, false⟩, ⟨x, true⟩] hc1
    (Nat.le_trans (clause2_size_le g x false true) (by omega)) with ⟨⟨b1, iC1⟩, h1⟩
  rcases ac02EmitHyp b1 [⟨g, true⟩, ⟨x, false⟩] hc2
    (Nat.le_trans (clause2_size_le g x true false) (by omega)) with ⟨⟨b2, iC2⟩, h2⟩
  have hp1_eq : (AC02Step.xorPairIntro (varF g) (varF x) true true).formula (ac02Run [] b2.steps) =
      (varF g).imp ((varF x).imp X) := rfl
  rcases ac02Push b2 (.xorPairIntro (varF g) (varF x) true true) rfl
    (by rw [hp1_eq, ac02_imp_depth, ac02_imp_depth, varF_depth, varF_depth]; omega)
    (by rw [hp1_eq, ac02_imp_size, ac02_imp_size, varF_size, varF_size]; omega) with
    ⟨⟨b3, iP1⟩, h3⟩
  rcases ac02EmitUnpack2Imp b3 (varF g) (varF x) X iP1 (hp1_eq ▸ h3.2.1)
    (by simp only [varF_depth]; omega) (by simp only [varF_depth]; omega) hXd
    (by simp only [varF_size]; omega) (by simp only [varF_size]; omega) (by omega)
    (by omega) with ⟨⟨b4, iU1⟩, h4⟩
  rcases ac02EmitResVar b4 g [varF g, nvarF x] [nvarF g, nvarF x, X] [nvarF x, X] iC2 iU1
    (ac02Run_mono_of_ex (ex_append_trans h3.1 h4.1) h2.2.1) h4.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [nvarF_depth]; omega
      · exact hXd)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · simp only [nvarF_size]; omega
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨b5, iD1⟩, h5⟩
  have hp2_eq : (AC02Step.xorPairIntro (varF g) (varF x) false false).formula
      (ac02Run [] b5.steps) = (nvarF g).imp ((nvarF x).imp X) := rfl
  rcases ac02Push b5 (.xorPairIntro (varF g) (varF x) false false) rfl
    (by rw [hp2_eq, ac02_imp_depth, ac02_imp_depth, nvarF_depth, nvarF_depth]; omega)
    (by rw [hp2_eq, ac02_imp_size, ac02_imp_size, nvarF_size, nvarF_size]; omega) with
    ⟨⟨b6, iP2⟩, h6⟩
  rcases ac02EmitUnpack2Imp b6 (nvarF g) (nvarF x) X iP2 (hp2_eq ▸ h6.2.1)
    (by simp only [nvarF_depth]; omega) (by simp only [nvarF_depth]; omega) hXd
    (by simp only [nvarF_size]; omega) (by simp only [nvarF_size]; omega) (by omega)
    (by omega) with ⟨⟨b7, iU2⟩, h7⟩
  have hex_1_7 : ∃ e, b7.steps = b1.steps ++ e :=
    ex_append_trans h2.1 (ex_append_trans h3.1 (ex_append_trans h4.1
      (ex_append_trans h5.1 (ex_append_trans h6.1 h7.1))))
  rcases ac02EmitResLit b7 (nvarF g) [nvarF g, varF x] [(nvarF g).neg, (nvarF x).neg, X]
    [(nvarF x).neg, varF x, X] iC1 iU2
    (ac02Run_mono_of_ex hex_1_7 h1.2.1) h7.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by simp only [nvarF_depth]; omega) (by simp only [nvarF_size]; omega)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · simp only [AC02Formula.depth, nvarF_depth]; omega
      · simp only [varF_depth]; omega
      · exact hXd)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · simp only [AC02Formula.size, nvarF_size]; omega
      · simp only [varF_size]; omega
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨b8, iD2⟩, h8⟩
  rcases ac02EmitElimDoubleNeg b8 iD2 (varF x) [varF x, X] h8.2.1 rfl
    (by simp only [varF_size]; omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [varF_depth]; omega
      · exact hXd)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [varF_size]; omega
      · omega)
    (by simp only [AC02Formula.size, AC02Formula.size.sumSize, varF_size]; omega) with
    ⟨⟨b9, iD3⟩, h9⟩
  have hex_5_9 : ∃ e, b9.steps = b5.steps ++ e :=
    ex_append_trans h6.1 (ex_append_trans h7.1 (ex_append_trans h8.1 h9.1))
  rcases ac02EmitResVar b9 x [varF x, varF x, X] [nvarF x, X] [X] iD3 iD1
    h9.2.1 (ac02Run_mono_of_ex hex_5_9 h5.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by obtain rfl := List.mem_singleton.mp hh; exact hXd)
    (fun h hh => by obtain rfl := List.mem_singleton.mp hh; omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨b10, iD4⟩, h10⟩
  rcases ac02EmitStripSingletonOr b10 iD4 X h10.2.1 hXd (by omega) with ⟨⟨b11, iEnd⟩, h11⟩
  have hexAll : ∃ e, b11.steps = b.steps ++ e :=
    ex_append_trans h1.1 (ex_append_trans hex_1_7 (ex_append_trans h8.1
      (ex_append_trans h9.1 (ex_append_trans h10.1 h11.1))))
  exact ⟨(b11, iEnd), hexAll, h11.2.1, by
    have hl1 : b1.steps.length = b.steps.length + 1 := h1.2.2
    have hl2 : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have hl3 : b3.steps.length = b2.steps.length + 1 := h3.2.2
    have hl4 : b4.steps.length ≤ b3.steps.length + 40 := h4.2.2
    have hl5 : b5.steps.length ≤ b4.steps.length + 60 := h5.2.2
    have hl6 : b6.steps.length = b5.steps.length + 1 := h6.2.2
    have hl7 : b7.steps.length ≤ b6.steps.length + 40 := h7.2.2
    have hl8 : b8.steps.length ≤ b7.steps.length + 60 := h8.2.2
    have hl9 : b9.steps.length = b8.steps.length + 2 + 8 := h9.2.2
    have hl10 : b10.steps.length ≤ b9.steps.length + 60 := h10.2.2
    have hl11 : b11.steps.length = b10.steps.length + 6 := h11.2.2
    dsimp only; omega⟩

private def ac02EmitXor2Leaf {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (g6 a bV : Fin n) (sa sb : Bool) (hsz : 600 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList
        [negLitF g6 (xor sa sb), negLitF a sa, negLitF bV sb,
         xorEqFormula [varF g6, varF a, varF bV] false]) ∧
      p.1.steps.length ≤ b.steps.length + 400 } := by
  let s6 := xor sa sb
  let la : AC02Formula n := posLitF a sa
  let lb : AC02Formula n := posLitF bV sb
  let lg : AC02Formula n := posLitF g6 s6
  let Xab : AC02Formula n := xorEqFormula [varF a, varF bV] s6
  let Xg : AC02Formula n := xorEqFormula [varF g6] s6
  let X3 : AC02Formula n := xorEqFormula [varF g6, varF a, varF bV] false
  have hla_d : la.depth = 0 := posLitF_depth a sa
  have hlb_d : lb.depth = 0 := posLitF_depth bV sb
  have hlg_d : lg.depth = 0 := posLitF_depth g6 s6
  have hla_s : la.size ≤ 2 := posLitF_size a sa
  have hlb_s : lb.size ≤ 2 := posLitF_size bV sb
  have hlg_s : lg.size ≤ 2 := posLitF_size g6 s6
  have hna_d : (negLitF a sa).depth = 0 := negLitF_depth a sa
  have hnb_d : (negLitF bV sb).depth = 0 := negLitF_depth bV sb
  have hng_d : (negLitF g6 s6).depth = 0 := negLitF_depth g6 s6
  have hna_s : (negLitF a sa).size ≤ 2 := negLitF_size a sa
  have hnb_s : (negLitF bV sb).size ≤ 2 := negLitF_size bV sb
  have hng_s : (negLitF g6 s6).size ≤ 2 := negLitF_size g6 s6
  have hXab_d : Xab.depth ≤ 1 := ac02_xorEq_depth _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> rfl
  have hXg_d : Xg.depth ≤ 1 := ac02_xorEq_depth _ _ fun f hf => by
    obtain rfl := List.mem_singleton.mp hf; rfl
  have hX3_d : X3.depth ≤ 1 := ac02_xorEq_depth _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  have hXab_s : Xab.size ≤ 4 := ac02_xorEq_size _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Nat.le_refl 1
  have hXg_s : Xg.size ≤ 3 := ac02_xorEq_size _ _ fun f hf => by
    obtain rfl := List.mem_singleton.mp hf; exact Nat.le_refl 1
  have hX3_s : X3.size ≤ 5 := ac02_xorEq_size _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1
  have hpair_eq : (AC02Step.xorPairIntro (varF a) (varF bV) sa sb).formula (ac02Run [] b.steps) =
      la.imp (lb.imp Xab) := by
    cases sa <;> cases sb <;> rfl
  rcases ac02Push b (.xorPairIntro (varF a) (varF bV) sa sb) rfl
    (by rw [hpair_eq, ac02_imp_depth, ac02_imp_depth]; omega)
    (by rw [hpair_eq, ac02_imp_size, ac02_imp_size]; omega) with ⟨⟨b1, i1⟩, h1⟩
  rcases ac02EmitUnpack2Imp b1 la lb Xab i1 (hpair_eq ▸ h1.2.1) (by omega) (by omega) hXab_d
    (by omega) (by omega) (by omega) (by omega) with ⟨⟨b2, i2⟩, h2⟩
  have hcomb_eq : (AC02Step.axXorCombine [varF g6] [varF a, varF bV] s6 s6).formula
      (ac02Run [] b2.steps) = Xg.imp (Xab.imp X3) := by
    dsimp only [AC02Step.formula, Xg, Xab, X3]; rw [Bool.xor_self]; rfl
  rcases ac02Push b2 (.axXorCombine [varF g6] [varF a, varF bV] s6 s6) rfl
    (by rw [hcomb_eq, ac02_imp_depth, ac02_imp_depth]; omega)
    (by rw [hcomb_eq, ac02_imp_size, ac02_imp_size]; omega) with ⟨⟨b3, i3⟩, h3⟩
  rcases ac02EmitUnpack2Imp b3 Xg Xab X3 i3 (hcomb_eq ▸ h3.2.1) hXg_d hXab_d hX3_d
    (by omega) (by omega) (by omega) (by omega) with ⟨⟨b4, i4⟩, h4⟩
  rcases ac02EmitResLit b4 Xab [la.neg, lb.neg, Xab] [Xg.neg, Xab.neg, X3]
    [Xg.neg, la.neg, lb.neg, X3] i2 i4
    (ac02Run_mono_of_ex (ex_append_trans h3.1 h4.1) h2.2.1) h4.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    hXab_d (by omega)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        (try dsimp only [AC02Formula.size]) <;> omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨b5, i5⟩, h5⟩
  have hsing_eq : (AC02Step.axXorSingleton (varF g6) s6).formula (ac02Run [] b5.steps) =
      .orList [lg.neg, Xg] := by
    have hgen : ∀ s : Bool,
        (AC02Step.axXorSingleton (varF g6) s).formula (ac02Run [] b5.steps) =
          .orList [(posLitF g6 s).neg, xorEqFormula [varF g6] s] := by
      intro s; cases s <;> rfl
    exact hgen s6
  rcases ac02Push b5 (.axXorSingleton (varF g6) s6) rfl
    (by
      rw [hsing_eq]
      exact ac02_or_depth_le 5 fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (by
      rw [hsing_eq]
      dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
      omega) with ⟨⟨b6, i6⟩, h6⟩
  rcases ac02EmitResLit b6 Xg [lg.neg, Xg] [Xg.neg, la.neg, lb.neg, X3]
    [lg.neg, la.neg, lb.neg, X3] i6 i5
    (hsing_eq ▸ h6.2.1) (ac02Run_mono_of_ex h6.1 h5.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    hXg_d (by omega)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        (try dsimp only [AC02Formula.size]) <;> omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨b7, i7⟩, h7⟩
  rcases ac02EmitCleanNeg b7 i7 g6 s6 [la.neg, lb.neg, X3] h7.2.1
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.size]) <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b8, i8⟩, h8⟩
  rcases ac02EmitOrWeaken b8 i8 [negLitF g6 s6, la.neg, lb.neg, X3]
    [la.neg, negLitF g6 s6, lb.neg, X3] h8.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.size]) <;> omega)
    (ac02_or_depth_le 1 fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b9, i9⟩, h9⟩
  rcases ac02EmitCleanNeg b9 i9 a sa [negLitF g6 s6, lb.neg, X3] h9.2.1
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (try dsimp only [AC02Formula.size]) <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b10, i10⟩, h10⟩
  rcases ac02EmitOrWeaken b10 i10 [negLitF a sa, negLitF g6 s6, lb.neg, X3]
    [lb.neg, negLitF g6 s6, negLitF a sa, X3] h10.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.size]) <;> omega)
    (ac02_or_depth_le 1 fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try dsimp only [AC02Formula.depth]) <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b11, i11⟩, h11⟩
  rcases ac02EmitCleanNeg b11 i11 bV sb [negLitF g6 s6, negLitF a sa, X3] h11.2.1
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b12, i12⟩, h12⟩
  rcases ac02EmitOrWeaken b12 i12 [negLitF bV sb, negLitF g6 s6, negLitF a sa, X3]
    [negLitF g6 s6, negLitF a sa, negLitF bV sb, X3] h12.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> omega)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> omega)
    (ac02_or_depth_le 1 fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> omega)
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega) with ⟨⟨b13, i13⟩, h13⟩
  have hexAll : ∃ e, b13.steps = b.steps ++ e :=
    ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 (ex_append_trans h4.1
      (ex_append_trans h5.1 (ex_append_trans h6.1 (ex_append_trans h7.1 (ex_append_trans h8.1
        (ex_append_trans h9.1 (ex_append_trans h10.1 (ex_append_trans h11.1
          (ex_append_trans h12.1 h13.1)))))))))))
  exact ⟨(b13, i13), hexAll, h13.2.1, by
    have hl1 : b1.steps.length = b.steps.length + 1 := h1.2.2
    have hl2 : b2.steps.length ≤ b1.steps.length + 40 := h2.2.2
    have hl3 : b3.steps.length = b2.steps.length + 1 := h3.2.2
    have hl4 : b4.steps.length ≤ b3.steps.length + 40 := h4.2.2
    have hl5 : b5.steps.length ≤ b4.steps.length + 60 := h5.2.2
    have hl6 : b6.steps.length = b5.steps.length + 1 := h6.2.2
    have hl7 : b7.steps.length ≤ b6.steps.length + 60 := h7.2.2
    have hl8 : b8.steps.length ≤ b7.steps.length + 3 + 8 := h8.2.2
    have hl9 : b9.steps.length = b8.steps.length + 4 + 1 := h9.2.2
    have hl10 : b10.steps.length ≤ b9.steps.length + 3 + 8 := h10.2.2
    have hl11 : b11.steps.length = b10.steps.length + 4 + 1 := h11.2.2
    have hl12 : b12.steps.length ≤ b11.steps.length + 3 + 8 := h12.2.2
    have hl13 : b13.steps.length = b12.steps.length + 4 + 1 := h13.2.2
    dsimp only; omega⟩

private def ac02EmitHyp2 {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (v1 v2 : Fin n) (s1 s2 : Bool)
    (hc : [⟨v1, s1⟩, ⟨v2, s2⟩] ∈ cnf) (hsz : 10 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (.orList [posLitF v1 s1, posLitF v2 s2]) ∧
      p.1.steps.length = b.steps.length + 1 } := by
  have heq : clauseToAC02 [⟨v1, s1⟩, ⟨v2, s2⟩] = .orList [posLitF v1 s1, posLitF v2 s2] := by
    cases s1 <;> cases s2 <;> rfl
  rcases ac02EmitHyp b [⟨v1, s1⟩, ⟨v2, s2⟩] hc
    (Nat.le_trans (clause2_size_le v1 v2 s1 s2) (by omega)) with ⟨⟨b1, i1⟩, h1⟩
  exact ⟨(b1, i1), h1.1, heq ▸ h1.2.1, h1.2.2⟩

private def ac02EmitHyp3 {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (v1 v2 v3 : Fin n) (s1 s2 s3 : Bool)
    (hc : [⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩] ∈ cnf) (hsz : 10 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 =
        some (.orList [posLitF v1 s1, posLitF v2 s2, posLitF v3 s3]) ∧
      p.1.steps.length = b.steps.length + 1 } := by
  have heq : clauseToAC02 [⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩] =
      .orList [posLitF v1 s1, posLitF v2 s2, posLitF v3 s3] := by
    cases s1 <;> cases s2 <;> cases s3 <;> rfl
  have hclSz : (clauseToAC02 [⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩]).size ≤ maxSz := by
    rw [heq]
    have h1 := posLitF_size v1 s1; have h2 := posLitF_size v2 s2; have h3 := posLitF_size v3 s3
    dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega
  rcases ac02EmitHyp b [⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩] hc hclSz with ⟨⟨b1, i1⟩, h1⟩
  exact ⟨(b1, i1), h1.1, heq ▸ h1.2.1, h1.2.2⟩

private def ac02EmitXor2TruthTable {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (a bV g0 g1 g2 g3 g4 g5 g6 : Fin n)
    (hc0a : [⟨g0, false⟩, ⟨a, true⟩] ∈ cnf) (hc0b : [⟨g0, false⟩, ⟨bV, true⟩] ∈ cnf)
    (hc0c : [⟨g0, true⟩, ⟨a, false⟩, ⟨bV, false⟩] ∈ cnf)
    (hc1a : [⟨g1, false⟩, ⟨g0, false⟩] ∈ cnf) (hc1b : [⟨g1, true⟩, ⟨g0, true⟩] ∈ cnf)
    (hc2a : [⟨g2, false⟩, ⟨a, false⟩] ∈ cnf) (hc2b : [⟨g2, true⟩, ⟨a, true⟩] ∈ cnf)
    (hc3a : [⟨g3, false⟩, ⟨bV, false⟩] ∈ cnf) (hc3b : [⟨g3, true⟩, ⟨bV, true⟩] ∈ cnf)
    (hc4a : [⟨g4, false⟩, ⟨g2, true⟩] ∈ cnf) (hc4b : [⟨g4, false⟩, ⟨g3, true⟩] ∈ cnf)
    (hc4c : [⟨g4, true⟩, ⟨g2, false⟩, ⟨g3, false⟩] ∈ cnf)
    (hc5a : [⟨g5, false⟩, ⟨g4, false⟩] ∈ cnf) (hc5b : [⟨g5, true⟩, ⟨g4, true⟩] ∈ cnf)
    (hc6a : [⟨g6, false⟩, ⟨g1, true⟩] ∈ cnf) (hc6b : [⟨g6, false⟩, ⟨g5, true⟩] ∈ cnf)
    (hc6c : [⟨g6, true⟩, ⟨g1, false⟩, ⟨g5, false⟩] ∈ cnf)
    (hsz : 600 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × (Nat × Nat × Nat × Nat) //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2.1 = some (.orList [nvarF g6, nvarF a, nvarF bV]) ∧
      getF (ac02Run [] p.1.steps) p.2.2.1 = some (.orList [nvarF g6, varF a, varF bV]) ∧
      getF (ac02Run [] p.1.steps) p.2.2.2.1 = some (.orList [varF g6, nvarF a, varF bV]) ∧
      getF (ac02Run [] p.1.steps) p.2.2.2.2 = some (.orList [varF g6, varF a, nvarF bV]) ∧
      p.1.steps.length ≤ b.steps.length + 900 } := by
  have hvd : ∀ v : Fin n, (varF v).depth ≤ 1 := fun _ => by simp only [varF_depth]; omega
  have hnd : ∀ v : Fin n, (nvarF v).depth ≤ 1 := fun _ => by simp only [nvarF_depth]; omega
  have hvs : ∀ v : Fin n, (varF v).size ≤ 6 := fun _ => by simp only [varF_size]; omega
  have hns : ∀ v : Fin n, (nvarF v).size ≤ 6 := fun _ => by simp only [nvarF_size]; omega
  have h10 : 10 ≤ maxSz := by omega
  rcases ac02EmitHyp2 b g0 a false true hc0a h10 with ⟨⟨b01, i0a⟩, h01⟩
  rcases ac02EmitHyp2 b01 g0 bV false true hc0b h10 with ⟨⟨b02, i0b⟩, h02⟩
  rcases ac02EmitHyp3 b02 g0 a bV true false false hc0c h10 with ⟨⟨b03, i0c⟩, h03⟩
  rcases ac02EmitHyp2 b03 g1 g0 false false hc1a h10 with ⟨⟨b04, i1a⟩, h04⟩
  rcases ac02EmitHyp2 b04 g1 g0 true true hc1b h10 with ⟨⟨b05, i1b⟩, h05⟩
  rcases ac02EmitHyp2 b05 g2 a false false hc2a h10 with ⟨⟨b06, i2a⟩, h06⟩
  rcases ac02EmitHyp2 b06 g2 a true true hc2b h10 with ⟨⟨b07, i2b⟩, h07⟩
  rcases ac02EmitHyp2 b07 g3 bV false false hc3a h10 with ⟨⟨b08, i3a⟩, h08⟩
  rcases ac02EmitHyp2 b08 g3 bV true true hc3b h10 with ⟨⟨b09, i3b⟩, h09⟩
  rcases ac02EmitHyp2 b09 g4 g2 false true hc4a h10 with ⟨⟨b10, i4a⟩, h10'⟩
  rcases ac02EmitHyp2 b10 g4 g3 false true hc4b h10 with ⟨⟨b11, i4b⟩, h11⟩
  rcases ac02EmitHyp3 b11 g4 g2 g3 true false false hc4c h10 with ⟨⟨b12, i4c⟩, h12⟩
  rcases ac02EmitHyp2 b12 g5 g4 false false hc5a h10 with ⟨⟨b13, i5a⟩, h13⟩
  rcases ac02EmitHyp2 b13 g5 g4 true true hc5b h10 with ⟨⟨b14, i5b⟩, h14⟩
  rcases ac02EmitHyp2 b14 g6 g1 false true hc6a h10 with ⟨⟨b15, i6a⟩, h15⟩
  rcases ac02EmitHyp2 b15 g6 g5 false true hc6b h10 with ⟨⟨b16, i6b⟩, h16⟩
  rcases ac02EmitHyp3 b16 g6 g1 g5 true false false hc6c h10 with ⟨⟨b17, i6c⟩, h17⟩
  have hx16 : ∃ e, b17.steps = b16.steps ++ e := h17.1
  have hx15 : ∃ e, b17.steps = b15.steps ++ e := ex_append_trans h16.1 hx16
  have hx14 : ∃ e, b17.steps = b14.steps ++ e := ex_append_trans h15.1 hx15
  have hx13 : ∃ e, b17.steps = b13.steps ++ e := ex_append_trans h14.1 hx14
  have hx12 : ∃ e, b17.steps = b12.steps ++ e := ex_append_trans h13.1 hx13
  have hx11 : ∃ e, b17.steps = b11.steps ++ e := ex_append_trans h12.1 hx12
  have hx10 : ∃ e, b17.steps = b10.steps ++ e := ex_append_trans h11.1 hx11
  have hx09 : ∃ e, b17.steps = b09.steps ++ e := ex_append_trans h10'.1 hx10
  have hx08 : ∃ e, b17.steps = b08.steps ++ e := ex_append_trans h09.1 hx09
  have hx07 : ∃ e, b17.steps = b07.steps ++ e := ex_append_trans h08.1 hx08
  have hx06 : ∃ e, b17.steps = b06.steps ++ e := ex_append_trans h07.1 hx07
  have hx05 : ∃ e, b17.steps = b05.steps ++ e := ex_append_trans h06.1 hx06
  have hx04 : ∃ e, b17.steps = b04.steps ++ e := ex_append_trans h05.1 hx05
  have hx03 : ∃ e, b17.steps = b03.steps ++ e := ex_append_trans h04.1 hx04
  have hx02 : ∃ e, b17.steps = b02.steps ++ e := ex_append_trans h03.1 hx03
  have hx01 : ∃ e, b17.steps = b01.steps ++ e := ex_append_trans h02.1 hx02
  have hx00 : ∃ e, b17.steps = b.steps ++ e := ex_append_trans h01.1 hx01
  -- P11 = [¬g6, ¬a, ¬bV]
  rcases ac02EmitResVar b17 g1 [nvarF g6, varF g1] [nvarF g1, nvarF g0]
    [nvarF g6, nvarF g0] i6a i1a
    (ac02Run_mono_of_ex hx15 h15.2.1) (ac02Run_mono_of_ex hx04 h04.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r1, j1⟩, hr1⟩
  rcases ac02EmitResVar r1 g0 [varF g0, nvarF a, nvarF bV] [nvarF g6, nvarF g0]
    [nvarF g6, nvarF a, nvarF bV] i0c j1
    (ac02Run_mono_of_ex (ex_append_trans hx03 hr1.1) h03.2.1) hr1.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r2, iP11⟩, hr2⟩
  -- P00 = [¬g6, a, bV]
  have hy2 : ∃ e, r2.steps = b17.steps ++ e := ex_append_trans hr1.1 hr2.1
  rcases ac02EmitResVar r2 g5 [nvarF g6, varF g5] [nvarF g5, nvarF g4]
    [nvarF g6, nvarF g4] i6b i5a
    (ac02Run_mono_of_ex (ex_append_trans hx16 hy2) h16.2.1)
    (ac02Run_mono_of_ex (ex_append_trans hx13 hy2) h13.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r3, j3⟩, hr3⟩
  have hy3 : ∃ e, r3.steps = b17.steps ++ e := ex_append_trans hy2 hr3.1
  rcases ac02EmitResVar r3 g4 [varF g4, nvarF g2, nvarF g3] [nvarF g6, nvarF g4]
    [nvarF g6, nvarF g2, nvarF g3] i4c j3
    (ac02Run_mono_of_ex (ex_append_trans hx12 hy3) h12.2.1) hr3.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r4, j4⟩, hr4⟩
  have hy4 : ∃ e, r4.steps = b17.steps ++ e := ex_append_trans hy3 hr4.1
  rcases ac02EmitResVar r4 g2 [varF g2, varF a] [nvarF g6, nvarF g2, nvarF g3]
    [nvarF g6, varF a, nvarF g3] i2b j4
    (ac02Run_mono_of_ex (ex_append_trans hx07 hy4) h07.2.1) hr4.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hnd _
      · exact hvd _
      · exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hns _
      · exact hvs _
      · exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r5, j5⟩, hr5⟩
  have hy5 : ∃ e, r5.steps = b17.steps ++ e := ex_append_trans hy4 hr5.1
  rcases ac02EmitResVar r5 g3 [varF g3, varF bV] [nvarF g6, varF a, nvarF g3]
    [nvarF g6, varF a, varF bV] i3b j5
    (ac02Run_mono_of_ex (ex_append_trans hx09 hy5) h09.2.1) hr5.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hnd _
      · exact hvd _
      · exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hns _
      · exact hvs _
      · exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r6, iP00⟩, hr6⟩
  -- Shared [g6, g0, g4], then P10 = [g6, ¬a, bV] and P01 = [g6, a, ¬bV]
  have hy6 : ∃ e, r6.steps = b17.steps ++ e := ex_append_trans hy5 hr6.1
  rcases ac02EmitResVar r6 g1 [varF g1, varF g0] [varF g6, nvarF g1, nvarF g5]
    [varF g6, varF g0, nvarF g5] i1b i6c
    (ac02Run_mono_of_ex (ex_append_trans hx05 hy6) h05.2.1)
    (ac02Run_mono_of_ex hy6 h17.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvd _
      · exact hvd _
      · exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvs _
      · exact hvs _
      · exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r7, j7⟩, hr7⟩
  have hy7 : ∃ e, r7.steps = b17.steps ++ e := ex_append_trans hy6 hr7.1
  rcases ac02EmitResVar r7 g5 [varF g5, varF g4] [varF g6, varF g0, nvarF g5]
    [varF g6, varF g0, varF g4] i5b j7
    (ac02Run_mono_of_ex (ex_append_trans hx14 hy7) h14.2.1) hr7.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r8, j8⟩, hr8⟩
  have hy8 : ∃ e, r8.steps = b17.steps ++ e := ex_append_trans hy7 hr8.1
  rcases ac02EmitResVar r8 g0 [varF g6, varF g0, varF g4] [nvarF g0, varF bV]
    [varF g6, varF bV, varF g4] j8 i0b
    hr8.2.1 (ac02Run_mono_of_ex (ex_append_trans hx02 hy8) h02.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r9, j9⟩, hr9⟩
  have hy9 : ∃ e, r9.steps = b17.steps ++ e := ex_append_trans hy8 hr9.1
  rcases ac02EmitResVar r9 g4 [varF g6, varF bV, varF g4] [nvarF g4, varF g2]
    [varF g6, varF bV, varF g2] j9 i4a
    hr9.2.1 (ac02Run_mono_of_ex (ex_append_trans hx10 hy9) h10'.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r10, j10⟩, hr10⟩
  have hy10 : ∃ e, r10.steps = b17.steps ++ e := ex_append_trans hy9 hr10.1
  rcases ac02EmitResVar r10 g2 [varF g6, varF bV, varF g2] [nvarF g2, nvarF a]
    [varF g6, nvarF a, varF bV] j10 i2a
    hr10.2.1 (ac02Run_mono_of_ex (ex_append_trans hx06 hy10) h06.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvd _
      · exact hnd _
      · exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvs _
      · exact hns _
      · exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r11, iP10⟩, hr11⟩
  have hy11 : ∃ e, r11.steps = b17.steps ++ e := ex_append_trans hy10 hr11.1
  have hz_8_11 : ∃ e, r11.steps = r8.steps ++ e :=
    ex_append_trans hr9.1 (ex_append_trans hr10.1 hr11.1)
  rcases ac02EmitResVar r11 g0 [varF g6, varF g0, varF g4] [nvarF g0, varF a]
    [varF g6, varF a, varF g4] j8 i0a
    (ac02Run_mono_of_ex hz_8_11 hr8.2.1)
    (ac02Run_mono_of_ex (ex_append_trans hx01 hy11) h01.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r12, j12⟩, hr12⟩
  have hy12 : ∃ e, r12.steps = b17.steps ++ e := ex_append_trans hy11 hr12.1
  rcases ac02EmitResVar r12 g4 [varF g6, varF a, varF g4] [nvarF g4, varF g3]
    [varF g6, varF a, varF g3] j12 i4b
    hr12.2.1 (ac02Run_mono_of_ex (ex_append_trans hx11 hy12) h11.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact hvs _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r13, j13⟩, hr13⟩
  have hy13 : ∃ e, r13.steps = b17.steps ++ e := ex_append_trans hy12 hr13.1
  rcases ac02EmitResVar r13 g3 [varF g6, varF a, varF g3] [nvarF g3, nvarF bV]
    [varF g6, varF a, nvarF bV] j13 i3a
    hr13.2.1 (ac02Run_mono_of_ex (ex_append_trans hx08 hy13) h08.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvd _
      · exact hvd _
      · exact hnd _)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvs _
      · exact hvs _
      · exact hns _)
    (by simp) (by simp) (by simp) hsz with ⟨⟨r14, iP01⟩, hr14⟩
  have hz_11_14 : ∃ e, r14.steps = r11.steps ++ e :=
    ex_append_trans hr12.1 (ex_append_trans hr13.1 hr14.1)
  have hz_6_14 : ∃ e, r14.steps = r6.steps ++ e :=
    ex_append_trans hr7.1 (ex_append_trans hr8.1 (ex_append_trans hz_8_11 hz_11_14))
  have hz_2_14 : ∃ e, r14.steps = r2.steps ++ e :=
    ex_append_trans hr3.1 (ex_append_trans hr4.1 (ex_append_trans hr5.1
      (ex_append_trans hr6.1 hz_6_14)))
  exact ⟨(r14, (iP11, iP00, iP10, iP01)),
    ex_append_trans hx00 (ex_append_trans hy13 hr14.1),
    ac02Run_mono_of_ex hz_2_14 hr2.2.1,
    ac02Run_mono_of_ex hz_6_14 hr6.2.1,
    ac02Run_mono_of_ex hz_11_14 hr11.2.1,
    hr14.2.1, by
    have l01 : b01.steps.length = b.steps.length + 1 := h01.2.2
    have l02 : b02.steps.length = b01.steps.length + 1 := h02.2.2
    have l03 : b03.steps.length = b02.steps.length + 1 := h03.2.2
    have l04 : b04.steps.length = b03.steps.length + 1 := h04.2.2
    have l05 : b05.steps.length = b04.steps.length + 1 := h05.2.2
    have l06 : b06.steps.length = b05.steps.length + 1 := h06.2.2
    have l07 : b07.steps.length = b06.steps.length + 1 := h07.2.2
    have l08 : b08.steps.length = b07.steps.length + 1 := h08.2.2
    have l09 : b09.steps.length = b08.steps.length + 1 := h09.2.2
    have l10 : b10.steps.length = b09.steps.length + 1 := h10'.2.2
    have l11 : b11.steps.length = b10.steps.length + 1 := h11.2.2
    have l12 : b12.steps.length = b11.steps.length + 1 := h12.2.2
    have l13 : b13.steps.length = b12.steps.length + 1 := h13.2.2
    have l14 : b14.steps.length = b13.steps.length + 1 := h14.2.2
    have l15 : b15.steps.length = b14.steps.length + 1 := h15.2.2
    have l16 : b16.steps.length = b15.steps.length + 1 := h16.2.2
    have l17 : b17.steps.length = b16.steps.length + 1 := h17.2.2
    have lr1 : r1.steps.length ≤ b17.steps.length + 60 := hr1.2.2
    have lr2 : r2.steps.length ≤ r1.steps.length + 60 := hr2.2.2
    have lr3 : r3.steps.length ≤ r2.steps.length + 60 := hr3.2.2
    have lr4 : r4.steps.length ≤ r3.steps.length + 60 := hr4.2.2
    have lr5 : r5.steps.length ≤ r4.steps.length + 60 := hr5.2.2
    have lr6 : r6.steps.length ≤ r5.steps.length + 60 := hr6.2.2
    have lr7 : r7.steps.length ≤ r6.steps.length + 60 := hr7.2.2
    have lr8 : r8.steps.length ≤ r7.steps.length + 60 := hr8.2.2
    have lr9 : r9.steps.length ≤ r8.steps.length + 60 := hr9.2.2
    have lr10 : r10.steps.length ≤ r9.steps.length + 60 := hr10.2.2
    have lr11 : r11.steps.length ≤ r10.steps.length + 60 := hr11.2.2
    have lr12 : r12.steps.length ≤ r11.steps.length + 60 := hr12.2.2
    have lr13 : r13.steps.length ≤ r12.steps.length + 60 := hr13.2.2
    have lr14 : r14.steps.length ≤ r13.steps.length + 60 := hr14.2.2
    dsimp only; omega⟩

private def ac02EmitXor2Eq {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (a bV g0 g1 g2 g3 g4 g5 g6 : Fin n)
    (hc0a : [⟨g0, false⟩, ⟨a, true⟩] ∈ cnf) (hc0b : [⟨g0, false⟩, ⟨bV, true⟩] ∈ cnf)
    (hc0c : [⟨g0, true⟩, ⟨a, false⟩, ⟨bV, false⟩] ∈ cnf)
    (hc1a : [⟨g1, false⟩, ⟨g0, false⟩] ∈ cnf) (hc1b : [⟨g1, true⟩, ⟨g0, true⟩] ∈ cnf)
    (hc2a : [⟨g2, false⟩, ⟨a, false⟩] ∈ cnf) (hc2b : [⟨g2, true⟩, ⟨a, true⟩] ∈ cnf)
    (hc3a : [⟨g3, false⟩, ⟨bV, false⟩] ∈ cnf) (hc3b : [⟨g3, true⟩, ⟨bV, true⟩] ∈ cnf)
    (hc4a : [⟨g4, false⟩, ⟨g2, true⟩] ∈ cnf) (hc4b : [⟨g4, false⟩, ⟨g3, true⟩] ∈ cnf)
    (hc4c : [⟨g4, true⟩, ⟨g2, false⟩, ⟨g3, false⟩] ∈ cnf)
    (hc5a : [⟨g5, false⟩, ⟨g4, false⟩] ∈ cnf) (hc5b : [⟨g5, true⟩, ⟨g4, true⟩] ∈ cnf)
    (hc6a : [⟨g6, false⟩, ⟨g1, true⟩] ∈ cnf) (hc6b : [⟨g6, false⟩, ⟨g5, true⟩] ∈ cnf)
    (hc6c : [⟨g6, true⟩, ⟨g1, false⟩, ⟨g5, false⟩] ∈ cnf)
    (hsz : 600 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 =
        some (xorEqFormula [varF g6, varF a, varF bV] false) ∧
      p.1.steps.length ≤ b.steps.length + 3200 } := by
  let X3 : AC02Formula n := xorEqFormula [varF g6, varF a, varF bV] false
  have hX3_d : X3.depth ≤ 1 := ac02_xorEq_depth _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  have hX3_s : X3.size ≤ 5 := ac02_xorEq_size _ _ fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1
  have hvd : ∀ v : Fin n, (varF v).depth ≤ 1 := fun _ => by simp only [varF_depth]; omega
  have hnd : ∀ v : Fin n, (nvarF v).depth ≤ 1 := fun _ => by simp only [nvarF_depth]; omega
  have hvs : ∀ v : Fin n, (varF v).size ≤ 6 := fun _ => by simp only [varF_size]; omega
  have hns : ∀ v : Fin n, (nvarF v).size ≤ 6 := fun _ => by simp only [nvarF_size]; omega
  rcases ac02EmitXor2TruthTable b a bV g0 g1 g2 g3 g4 g5 g6
    hc0a hc0b hc0c hc1a hc1b hc2a hc2b hc3a hc3b hc4a hc4b hc4c hc5a hc5b hc6a hc6b hc6c hsz with
    ⟨⟨r14, iP11, iP00, iP10, iP01⟩, hTT⟩
  rcases ac02EmitXor2Leaf r14 g6 a bV false false hsz with ⟨⟨q1, iLFF⟩, hq1⟩
  rcases ac02EmitXor2Leaf q1 g6 a bV false true hsz with ⟨⟨q2, iLFT⟩, hq2⟩
  rcases ac02EmitXor2Leaf q2 g6 a bV true false hsz with ⟨⟨q3, iLTF⟩, hq3⟩
  rcases ac02EmitXor2Leaf q3 g6 a bV true true hsz with ⟨⟨q4, iLTT⟩, hq4⟩
  have hz_14_q4 : ∃ e, q4.steps = r14.steps ++ e :=
    ex_append_trans hq1.1 (ex_append_trans hq2.1 (ex_append_trans hq3.1 hq4.1))
  rcases ac02EmitResVar q4 g6 [varF g6, varF a, varF bV, X3] [nvarF g6, varF a, varF bV]
    [varF a, varF bV, X3] iLFF iP00
    (ac02Run_mono_of_ex (ex_append_trans hq2.1 (ex_append_trans hq3.1 hq4.1)) hq1.2.1)
    (ac02Run_mono_of_ex hz_14_q4 hTT.2.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvd _
      · exact hvd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvs _
      · exact hvs _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t1, k00⟩, ht1⟩
  rcases ac02EmitResVar t1 g6 [varF g6, varF a, nvarF bV]
    [nvarF g6, varF a, nvarF bV, X3] [varF a, nvarF bV, X3] iP01 iLFT
    (ac02Run_mono_of_ex (ex_append_trans hz_14_q4 ht1.1) hTT.2.2.2.2.1)
    (ac02Run_mono_of_ex (ex_append_trans hq3.1 (ex_append_trans hq4.1 ht1.1)) hq2.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvd _
      · exact hnd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hvs _
      · exact hns _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t2, k01⟩, ht2⟩
  rcases ac02EmitResVar t2 g6 [varF g6, nvarF a, varF bV]
    [nvarF g6, nvarF a, varF bV, X3] [nvarF a, varF bV, X3] iP10 iLTF
    (ac02Run_mono_of_ex (ex_append_trans hz_14_q4 (ex_append_trans ht1.1 ht2.1)) hTT.2.2.2.1)
    (ac02Run_mono_of_ex (ex_append_trans hq4.1 (ex_append_trans ht1.1 ht2.1)) hq3.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hnd _
      · exact hvd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hns _
      · exact hvs _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t3, k10⟩, ht3⟩
  have hz_14_t3 : ∃ e, t3.steps = r14.steps ++ e :=
    ex_append_trans hz_14_q4 (ex_append_trans ht1.1 (ex_append_trans ht2.1 ht3.1))
  rcases ac02EmitResVar t3 g6 [varF g6, nvarF a, nvarF bV, X3]
    [nvarF g6, nvarF a, nvarF bV] [nvarF a, nvarF bV, X3] iLTT iP11
    (ac02Run_mono_of_ex (ex_append_trans ht1.1 (ex_append_trans ht2.1 ht3.1)) hq4.2.1)
    (ac02Run_mono_of_ex hz_14_t3 hTT.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hnd _
      · exact hnd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hns _
      · exact hns _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t4, k11⟩, ht4⟩
  rcases ac02EmitResVar t4 bV [varF a, varF bV, X3] [varF a, nvarF bV, X3] [varF a, X3]
    k00 k01
    (ac02Run_mono_of_ex (ex_append_trans ht2.1 (ex_append_trans ht3.1 ht4.1)) ht1.2.1)
    (ac02Run_mono_of_ex (ex_append_trans ht3.1 ht4.1) ht2.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact hvd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact hvs _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t5, k0⟩, ht5⟩
  rcases ac02EmitResVar t5 bV [nvarF a, varF bV, X3] [nvarF a, nvarF bV, X3]
    [nvarF a, X3] k10 k11
    (ac02Run_mono_of_ex (ex_append_trans ht4.1 ht5.1) ht3.2.1)
    (ac02Run_mono_of_ex ht5.1 ht4.2.1)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact hnd _
      · exact hX3_d)
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact hns _
      · omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t6, k1⟩, ht6⟩
  rcases ac02EmitResVar t6 a [varF a, X3] [nvarF a, X3] [X3] k0 k1
    (ac02Run_mono_of_ex ht6.1 ht5.2.1) ht6.2.1
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (by
      rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp)
    (fun h hh => by obtain rfl := List.mem_singleton.mp hh; exact hX3_d)
    (fun h hh => by obtain rfl := List.mem_singleton.mp hh; omega)
    (by simp) (by simp) (by simp) hsz with ⟨⟨t7, kF⟩, ht7⟩
  rcases ac02EmitStripSingletonOr t7 kF X3 ht7.2.1 hX3_d (by omega) with ⟨⟨t8, iEnd⟩, ht8⟩
  have hexAll : ∃ e, t8.steps = b.steps ++ e :=
    ex_append_trans hTT.1 (ex_append_trans hz_14_t3
      (ex_append_trans ht4.1 (ex_append_trans ht5.1 (ex_append_trans ht6.1
        (ex_append_trans ht7.1 ht8.1)))))
  exact ⟨(t8, iEnd), hexAll, ht8.2.1, by
    have lTT : r14.steps.length ≤ b.steps.length + 900 := hTT.2.2.2.2.2
    have lq1 : q1.steps.length ≤ r14.steps.length + 400 := hq1.2.2
    have lq2 : q2.steps.length ≤ q1.steps.length + 400 := hq2.2.2
    have lq3 : q3.steps.length ≤ q2.steps.length + 400 := hq3.2.2
    have lq4 : q4.steps.length ≤ q3.steps.length + 400 := hq4.2.2
    have lt1 : t1.steps.length ≤ q4.steps.length + 60 := ht1.2.2
    have lt2 : t2.steps.length ≤ t1.steps.length + 60 := ht2.2.2
    have lt3 : t3.steps.length ≤ t2.steps.length + 60 := ht3.2.2
    have lt4 : t4.steps.length ≤ t3.steps.length + 60 := ht4.2.2
    have lt5 : t5.steps.length ≤ t4.steps.length + 60 := ht5.2.2
    have lt6 : t6.steps.length ≤ t5.steps.length + 60 := ht6.2.2
    have lt7 : t7.steps.length ≤ t6.steps.length + 60 := ht7.2.2
    have lt8 : t8.steps.length = t7.steps.length + 6 := ht8.2.2
    dsimp only; omega⟩

private def ac02EmitXorCombineCancel {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (i1 i2 : Nat)
    (fs1 fs2 gs : List (AC02Formula n)) (r1 r2 : Bool)
    (h1 : getF (ac02Run [] b.steps) i1 = some (xorEqFormula fs1 r1))
    (h2 : getF (ac02Run [] b.steps) i2 = some (xorEqFormula fs2 r2))
    (hfs1_d : ∀ f ∈ fs1, f.depth = 0) (hfs2_d : ∀ f ∈ fs2, f.depth = 0)
    (hgs_d : ∀ g ∈ gs, g.depth = 0)
    (hfs1_s : ∀ f ∈ fs1, f.size ≤ 1) (hfs2_s : ∀ f ∈ fs2, f.size ≤ 1)
    (hgs_s : ∀ g ∈ gs, g.size ≤ 1)
    (hmod : ∀ φ : AC02Formula n, countEq (fs1 ++ fs2) φ % 2 = countEq gs φ % 2)
    (hsz : fs1.length + fs2.length + gs.length + 4 ≤ maxSz) :
    { p : AC02Builder cnf 6 maxSz × Nat //
      (∃ extra, p.1.steps = b.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 = some (xorEqFormula gs (xor r1 r2)) ∧
      p.1.steps.length = b.steps.length + 2 } := by
  have hv1 : (AC02Step.xorCombine i1 i2).isValid cnf (ac02Run [] b.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at h1 h2 ⊢
    rw [h1, h2]; simp [asXorEq_xorEqFormula]
  have hf1 : (AC02Step.xorCombine i1 i2).formula (ac02Run [] b.steps) =
      xorEqFormula (fs1 ++ fs2) (xor r1 r2) := by
    dsimp only [AC02Step.formula, getF] at h1 h2 ⊢
    rw [h1, h2]; simp [asXorEq_xorEqFormula]
  have hd1 : (xorEqFormula (fs1 ++ fs2) (xor r1 r2)).depth ≤ 6 :=
    Nat.le_trans (ac02_xorEq_depth _ _ fun f hf => by
      rcases List.mem_append.mp hf with ha | hb; exact hfs1_d f ha; exact hfs2_d f hb) (by omega)
  have hs1 : (xorEqFormula (fs1 ++ fs2) (xor r1 r2)).size ≤ maxSz := by
    have := ac02_xorEq_size (fs1 ++ fs2) (xor r1 r2) fun f hf => by
      rcases List.mem_append.mp hf with ha | hb; exact hfs1_s f ha; exact hfs2_s f hb
    rw [List.length_append] at this; omega
  rcases ac02Push b (.xorCombine i1 i2) hv1 (hf1 ▸ hd1) (hf1 ▸ hs1) with ⟨⟨b1, j1⟩, hj1⟩
  have hj1f : getF (ac02Run [] b1.steps) j1 = some (xorEqFormula (fs1 ++ fs2) (xor r1 r2)) :=
    hf1 ▸ hj1.2.1
  have hv2 : (AC02Step.xorMod2 j1 gs).isValid cnf (ac02Run [] b1.steps) = true := by
    dsimp only [AC02Step.isValid, getF] at hj1f ⊢
    rw [hj1f]; simp only [asXorEq_xorEqFormula, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro φ _; exact Or.inr (hmod φ)
  have hf2 : (AC02Step.xorMod2 j1 gs).formula (ac02Run [] b1.steps) =
      xorEqFormula gs (xor r1 r2) := by
    dsimp only [AC02Step.formula, getF] at hj1f ⊢
    rw [hj1f]; simp [asXorEq_xorEqFormula]
  have hd2 : (xorEqFormula gs (xor r1 r2)).depth ≤ 6 :=
    Nat.le_trans (ac02_xorEq_depth _ _ hgs_d) (by omega)
  have hs2 : (xorEqFormula gs (xor r1 r2)).size ≤ maxSz := by
    have := ac02_xorEq_size gs (xor r1 r2) hgs_s; omega
  rcases ac02Push b1 (.xorMod2 j1 gs) hv2 (hf2 ▸ hd2) (hf2 ▸ hs2) with ⟨⟨b2, j2⟩, hj2⟩
  exact ⟨(b2, j2), ex_append_trans hj1.1 hj2.1, hf2 ▸ hj2.2.1, by
    have hl1 : b1.steps.length = b.steps.length + 1 := hj1.2.2
    have hl2 : b2.steps.length = b1.steps.length + 1 := hj2.2.2
    dsimp only; omega⟩

private def ac02EmitContraFromXor {n : Nat} {cnf : CNF n} {maxSz : Nat}
    (b : AC02Builder cnf 6 maxSz) (idx : Nat)
    (hi : getF (ac02Run [] b.steps) idx = some (xorEqFormula [] true))
    (hsz : 20 ≤ maxSz) :
    { bEnd : AC02Builder cnf 6 maxSz //
      (∃ extra, bEnd.steps = b.steps ++ extra) ∧
      getF (ac02Run [] bEnd.steps) (bEnd.steps.length - 1) = some (.orList []) ∧
      bEnd.steps.length = b.steps.length + 4 } := by
  let xn : AC02Formula n := .xorList []
  let bot : AC02Formula n := .orList []
  have hxn_d : xn.depth = 1 := rfl
  have hbot_d : bot.depth = 1 := rfl
  rcases ac02Push b .xorNil rfl
    (by simp only [AC02Step.formula, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
    (by simp only [AC02Step.formula, AC02Formula.size, AC02Formula.size.sumSize]; omega) with
    ⟨⟨b1, i1⟩, h1⟩
  rcases ac02Push b1 (.axExFalso xn bot) rfl
    (by simp only [AC02Step.formula, ac02_imp_depth, AC02Formula.depth, hxn_d, hbot_d]; omega)
    (by simp only [AC02Step.formula, ac02_imp_size, AC02Formula.size, AC02Formula.size.sumSize,
      xn, bot]; omega) with ⟨⟨b2, i2⟩, h2⟩
  rcases ac02EmitMP b2 i1 i2 xn.neg (xn.imp bot) (ac02Run_mono_of_ex h2.1 h1.2.1) h2.2.1
    (by simp only [ac02_imp_depth, hxn_d, hbot_d]; omega)
    (by simp only [ac02_imp_size, AC02Formula.size, AC02Formula.size.sumSize, xn, bot]; omega) with
    ⟨⟨b3, i3⟩, h3⟩
  have hidx3 : getF (ac02Run [] b3.steps) idx = some xn :=
    ac02Run_mono_of_ex (ex_append_trans h1.1 (ex_append_trans h2.1 h3.1)) hi
  have hv4 : (AC02Step.mp idx i3).isValid cnf (ac02Run [] b3.steps) = true := by
    dsimp only [AC02Step.isValid, AC02Formula.imp, getF] at hidx3 h3 ⊢
    rw [hidx3, h3.2.1]; exact decide_eq_true rfl
  have hf4 : (AC02Step.mp idx i3).formula (ac02Run [] b3.steps) = bot := by
    dsimp only [AC02Step.formula, AC02Formula.imp, getF] at h3 ⊢
    rw [h3.2.1]
  let p4 := b3.push (.mp idx i3) hv4
    (by rw [hf4, hbot_d]; omega)
    (by rw [hf4]; dsimp only [AC02Formula.size, AC02Formula.size.sumSize, bot]; omega)
  have hp4_len : p4.1.steps.length = b3.steps.length + 1 := by
    simp only [p4, AC02Builder.push, List.length_append, List.length_singleton]
  have hp4_get : getF (ac02Run [] p4.1.steps) (p4.1.steps.length - 1) = some bot := by
    rw [hp4_len, Nat.add_sub_cancel]
    have hpush := ac02Run_push_get_lb b3.steps (.mp idx i3)
    rw [hf4] at hpush
    exact hpush
  exact ⟨p4.1, ex_append_trans h1.1 (ex_append_trans h2.1 (ex_append_trans h3.1 ⟨[.mp idx i3], rfl⟩)),
    hp4_get, by
    have hl1 : b1.steps.length = b.steps.length + 1 := h1.2.2
    have hl2 : b2.steps.length = b1.steps.length + 1 := h2.2.2
    have hl3 : b3.steps.length = b2.steps.length + 1 := h3.2.2
    omega⟩

/-! ## Section 3: Direct Depth-`6` `AC⁰[2]`-Frege Refutation of `tauCNF (nwXorCircuit ℓ A) b` -/

private theorem mem_gatesCNF_of_getElem {N : Nat} (inIdx gateIdx : Nat → Nat) :
    ∀ (gs : List OracleCircuit.Gate) (j o : Nat) (ho : o < gs.length) (c : Clause N),
      c ∈ gateClauses N inIdx gateIdx (j + o) (gs[o]'ho) →
      c ∈ gatesCNF N inIdx gateIdx j gs
  | [], _, _, ho, _, _ => absurd ho (Nat.not_lt_zero _)
  | g :: gs, j, 0, _, c, hc =>
      List.mem_append_left _ (by simpa only [Nat.add_zero, List.getElem_cons_zero] using hc)
  | g :: gs, j, o + 1, ho, c, hc => by
      have ho' : o < gs.length := Nat.lt_of_succ_lt_succ ho
      have harith : j + (o + 1) = (j + 1) + o := by omega
      rw [gatesCNF]
      refine List.mem_append_right _ (mem_gatesCNF_of_getElem inIdx gateIdx gs (j + 1) o ho' c ?_)
      simpa only [harith, List.getElem_cons_succ] using hc

private theorem mem_tauCNF_of_gate (G : MultiOutputCircuit) (b : Word) (o : Nat)
    (ho : o < G.gates.length) (c : Clause (G.inLen + G.gates.length))
    (hc : c ∈ gateClauses (G.inLen + G.gates.length)
      (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
      (genIdx G (constStudent b) 0) o (G.gates[o]'ho)) :
    c ∈ tauCNF G b := by
  have h1 := mem_gatesCNF_of_getElem
    (genInIdx (G.inLen + G.gates.length) G (constStudent b) 0)
    (genIdx G (constStudent b) 0) G.gates 0 o ho c (by simpa only [Nat.zero_add] using hc)
  dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF]
  simp only [List.nil_append]
  exact List.mem_append_left _ h1

private theorem mem_outClauses_const (G : MultiOutputCircuit) (b : Word) :
    ∀ (os : List Nat) (j t : Nat) (ht : t < os.length) (ho : os[t] < G.gates.length),
      [⟨⟨G.inLen + os[t], by omega⟩, lookup b (j + t)⟩] ∈
        outClauses (G.inLen + G.gates.length) G (constStudent b) 0 j os
  | [], _, _, ht, _ => absurd ht (Nat.not_lt_zero _)
  | o :: os, j, 0, _, ho => by
      have ho' : o < G.gates.length := ho
      have hlt : G.inLen + o < G.inLen + G.gates.length := by omega
      have hidx : genIdx G (constStudent b) 0 o = G.inLen + o := by
        dsimp only [genIdx, constStudent, List.length_nil]
        rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      have hrt : ∀ s : Bool,
          refTerm (G.inLen + G.gates.length) (genIdx G (constStudent b) 0) G.gates.length o s =
            .lit ⟨⟨G.inLen + o, hlt⟩, s⟩ := fun s => by
        dsimp only [refTerm, varTerm]
        simp only [ho', ↓reduceIte, hidx, hlt, ↓reduceDIte]
      dsimp only [outClauses, List.getElem_cons_zero]
      rw [hrt false, hrt true, Nat.add_zero]
      dsimp only [constStudent, wireTerm]
      cases lookup b j with
      | false =>
          apply List.mem_append_left
          simp [BoundedDepthFregeAndInterpolation.termsToClauses]
      | true =>
          apply List.mem_append_right
          apply List.mem_append_left
          simp [BoundedDepthFregeAndInterpolation.termsToClauses]
  | o :: os, j, t + 1, ht, ho => by
      have ht' : t < os.length := Nat.lt_of_succ_lt_succ ht
      have ho' : os[t]'ht' < G.gates.length := ho
      have harith : j + (t + 1) = (j + 1) + t := by omega
      dsimp only [outClauses]
      refine List.mem_append_right _ (List.mem_append_right _ ?_)
      simpa only [harith, List.getElem_cons_succ] using
        mem_outClauses_const G b os (j + 1) t ht' ho'

private theorem mem_tauCNF_of_output (G : MultiOutputCircuit) (b : Word) (t : Nat)
    (ht : t < G.outputs.length) (ho : G.outputs[t] < G.gates.length) :
    [⟨⟨G.inLen + G.outputs[t], by omega⟩, lookup b t⟩] ∈ tauCNF G b := by
  have h1 := mem_outClauses_const G b G.outputs 0 t ht ho
  rw [Nat.zero_add] at h1
  dsimp only [tauCNF, gameCNF, roundCNF, constStudent, gatesCNF]
  simp only [List.nil_append]
  exact List.mem_append_right _ h1

private theorem xorGatesChain_prefix_getElem :
    ∀ (k t o : Nat) (ht : t ≤ k) (ho : o < 8 * t + 1),
      (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; omega⟩ =
        (xorGatesChain t).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩
  | 0, t, o, ht, ho => by
      have h0 : t = 0 := by omega
      subst h0; rfl
  | k + 1, t, o, ht, ho => by
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · rfl
      · have hle : t ≤ k := Nat.le_of_lt_succ hlt
        have hlt_k : o < (xorGatesChain k).length := by rw [xorGatesChain_length]; omega
        have heq : (xorGatesChain (k + 1)).get ⟨o, by rw [xorGatesChain_length]; omega⟩ =
            (xorGatesChain k).get ⟨o, hlt_k⟩ := by
          simp only [List.get_eq_getElem, xorGatesChain, List.append_assoc,
            List.getElem_append_left hlt_k]
        rw [heq]
        exact xorGatesChain_prefix_getElem k t o hle ho

private theorem xorGatesChain_input0 (k : Nat) :
    (xorGatesChain k).get ⟨0, by rw [xorGatesChain_length]; omega⟩ = .input 0 := by
  rw [xorGatesChain_prefix_getElem k 0 0 (Nat.zero_le k) (by omega)]; rfl

private theorem xorGatesChain_step_gates (k u : Nat) (hu : u + 1 ≤ k) :
    (xorGatesChain k).get ⟨8 * u + 1, by rw [xorGatesChain_length]; omega⟩ = .input (u + 1) ∧
    (xorGatesChain k).get ⟨8 * u + 2, by rw [xorGatesChain_length]; omega⟩ =
      .conj (8 * u) (8 * u + 1) ∧
    (xorGatesChain k).get ⟨8 * u + 3, by rw [xorGatesChain_length]; omega⟩ = .neg (8 * u + 2) ∧
    (xorGatesChain k).get ⟨8 * u + 4, by rw [xorGatesChain_length]; omega⟩ = .neg (8 * u) ∧
    (xorGatesChain k).get ⟨8 * u + 5, by rw [xorGatesChain_length]; omega⟩ = .neg (8 * u + 1) ∧
    (xorGatesChain k).get ⟨8 * u + 6, by rw [xorGatesChain_length]; omega⟩ =
      .conj (8 * u + 4) (8 * u + 5) ∧
    (xorGatesChain k).get ⟨8 * u + 7, by rw [xorGatesChain_length]; omega⟩ = .neg (8 * u + 6) ∧
    (xorGatesChain k).get ⟨8 * u + 8, by rw [xorGatesChain_length]; omega⟩ =
      .conj (8 * u + 3) (8 * u + 7) := by
  have hp : ∀ o (ho : o < 8 * (u + 1) + 1),
      (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; omega⟩ =
        (xorGatesChain (u + 1)).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩ :=
    fun o ho => xorGatesChain_prefix_getElem k (u + 1) o hu ho
  have hlen : (xorGatesChain u).length = 8 * u + 1 := xorGatesChain_length u
  have htail : ∀ j (hj : j < 8),
      (xorGatesChain (u + 1)).get ⟨8 * u + 1 + j, by rw [xorGatesChain_length]; omega⟩ =
        ([OracleCircuit.Gate.input (u + 1)] ++
          xor2Gates (8 * u) (8 * u + 1) (8 * u + 2)).get ⟨j, by simp [xor2Gates]; omega⟩ := by
    intro j hj
    simp only [List.get_eq_getElem, xorGatesChain, List.append_assoc]
    rw [List.getElem_append_right (by rw [hlen]; omega)]
    simp only [hlen, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp _ (by omega)]; exact htail 0 (by omega)
  · rw [hp _ (by omega)]; exact htail 1 (by omega)
  · rw [hp _ (by omega)]; exact htail 2 (by omega)
  · rw [hp _ (by omega)]; exact htail 3 (by omega)
  · rw [hp _ (by omega)]; exact htail 4 (by omega)
  · rw [hp _ (by omega)]; exact htail 5 (by omega)
  · rw [hp _ (by omega)]; exact htail 6 (by omega)
  · rw [hp _ (by omega)]; exact htail 7 (by omega)

private theorem countEq_nil_ub {α : Type} [DecidableEq α] (x : α) :
    countEq ([] : List α) x = 0 := rfl

private theorem countEq_append_ub {α : Type} [DecidableEq α] (l1 l2 : List α) (x : α) :
    countEq (l1 ++ l2) x = countEq l1 x + countEq l2 x := by
  induction l1 with
  | nil => dsimp only [List.nil_append, countEq]; omega
  | cons a as ih => dsimp only [List.cons_append, countEq]; rw [ih]; omega

private theorem countEq_cons_ub {α : Type} [DecidableEq α] (a : α) (l : List α) (x : α) :
    countEq (a :: l) x = (if a = x then 1 else 0) + countEq l x := rfl

private theorem countEq_cancel_head3 {α : Type} [DecidableEq α] (a b c : α) (xs : List α)
    (φ : α) : countEq ([a, b, c] ++ (b :: xs)) φ % 2 = countEq (a :: c :: xs) φ % 2 := by
  simp only [countEq_append_ub, countEq_cons_ub, countEq_nil_ub]; omega

private theorem countEq_cancel_head2_app {α : Type} [DecidableEq α] (a c d : α) (xs : List α)
    (φ : α) : countEq ((a :: c :: xs) ++ [c, d]) φ % 2 = countEq (a :: (xs ++ [d])) φ % 2 := by
  simp only [countEq_append_ub, countEq_cons_ub, countEq_nil_ub]; omega

private theorem countEq_cancel_head2_unit {α : Type} [DecidableEq α] (a c : α) (xs : List α)
    (φ : α) : countEq ((a :: c :: xs) ++ [c]) φ % 2 = countEq (a :: xs) φ % 2 := by
  simp only [countEq_append_ub, countEq_cons_ub, countEq_nil_ub]; omega

private theorem countEq_cancel_head1_unit {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (φ : α) : countEq ((a :: xs) ++ [a]) φ % 2 = countEq xs φ % 2 := by
  simp only [countEq_append_ub, countEq_cons_ub, countEq_nil_ub]; omega

private theorem countEq_of_not_mem {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x : α}, x ∉ l → countEq l x = 0
  | [], _, _ => rfl
  | a :: as, x, h => by
      have hne : a ≠ x := fun heq => h (heq ▸ List.mem_cons_self)
      have htail : x ∉ as := fun hm => h (List.mem_cons_of_mem a hm)
      rw [countEq_cons_ub, countEq_of_not_mem htail]
      simp only [hne, ↓reduceIte]

private theorem countEq_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2) :
    ∀ (l : List α) (a : α), countEq (l.map f) (f a) = countEq l a
  | [], _ => rfl
  | x :: xs, a => by
      rw [List.map_cons, countEq_cons_ub, countEq_cons_ub, countEq_map_inj hinj xs a]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hfne : f x ≠ f a := fun heq => hxa (hinj x a heq)
        simp [hxa, hfne]

private theorem countEq_map_not_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : β) (hnot : ∀ a, f a ≠ y) :
    ∀ (l : List α), countEq (l.map f) y = 0
  | [] => rfl
  | x :: xs => by
      rw [List.map_cons, countEq_cons_ub, countEq_map_not_mem f y hnot xs]
      simp only [hnot x, ↓reduceIte]

private theorem countEq_filter_nodup_ub {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (p : α → Bool) (x : α),
      countEq (l.filter p) x = if x ∈ l ∧ p x = true then 1 else 0
  | [], _, _, _ => by simp [countEq]
  | a :: as, hnd, p, x => by
      obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
      have ih := countEq_filter_nodup_ub as has_nd p x
      rw [List.filter_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          by_cases hxa : x = a
          · subst hxa; simp [ha_nin, hpa]
          · simp [List.mem_cons, hxa]
      | true =>
          simp only [↓reduceIte]
          rw [countEq_cons_ub, ih]
          by_cases hxa : x = a
          · subst hxa; simp [ha_nin, hpa]
          · have hne : a ≠ x := Ne.symm hxa
            simp [hne, List.mem_cons, hxa]

private theorem countEq_parityCancel_mod2 {n : Nat} (xs : List (Fin n)) (v : Fin n) :
    countEq (parityCancel n xs) v % 2 = countEq xs v % 2 := by
  dsimp only [parityCancel]
  rw [countEq_filter_nodup_ub (List.finRange n) (List.nodup_finRange n)]
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  by_cases hp : countEq xs v % 2 = 1
  · simp [hmem, hp]
  · have h0 : countEq xs v % 2 = 0 := by omega
    simp [hmem, h0]

private theorem countEq_rowSupport_mod2 {m n : Nat} (A : F2Matrix m n) (i : Fin m) (j : Fin n) :
    countEq (rowSupport A i) j = if A i j = true then 1 else 0 := by
  dsimp only [rowSupport]
  rw [countEq_filter_nodup_ub (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

private theorem tauCNF_nwXor_gate_clauses_conj {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (i : Fin m) (o a bV : Nat)
    (ho : o < 8 * k + 1) (ha : a < o) (hb : bV < o)
    (hg : (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩ = .conj a bV) :
    let G := nwXorCircuit (k + 1) A
    let gv := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o
      (by simp [xorCircuit]; omega)
    let av := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i a
      (by simp [xorCircuit]; omega)
    let bv := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i bV
      (by simp [xorCircuit]; omega)
    [⟨gv, false⟩, ⟨av, true⟩] ∈ tauCNF G b ∧
    [⟨gv, false⟩, ⟨bv, true⟩] ∈ tauCNF G b ∧
    [⟨gv, true⟩, ⟨av, false⟩, ⟨bv, false⟩] ∈ tauCNF G b := by
  let G := nwXorCircuit (k + 1) A
  let N := G.inLen + G.gates.length
  let pos := i.val * (8 * k + 1) + o
  have hCL : (xorCircuit (k + 1)).gates.length = 8 * k + 1 := xorGatesChain_length k
  have hpos : pos < G.gates.length := by
    rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
    exact ProofComplexityGenerators.block_lt i.isLt ho
  have hget : G.gates[pos]'hpos = .conj (i.val * (8 * k + 1) + a) (i.val * (8 * k + 1) + bV) := by
    have h1 := nwGates_getElem (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) m (Nat.le_refl m)
      i.val o i.isLt (by rw [hCL]; exact ho)
    dsimp only [G, nwXorCircuit, nwCircuit] at hpos ⊢
    simp only [hCL] at h1
    rw [h1]
    have hcg : (xorCircuit (k + 1)).gates[o]'(by rw [hCL]; exact ho) = .conj a bV := by
      dsimp only [xorCircuit]; exact List.get_eq_getElem.symm.trans hg
    rw [hcg]; rfl
  have hgin : G.inLen = n := rfl
  have hvt : ∀ q (hq : q < G.gates.length) (s : Bool),
      varTerm N (genIdx G (constStudent b) 0 q) s = .lit ⟨⟨G.inLen + q, by omega⟩, s⟩ := by
    intro q hq s
    have hgi : genIdx G (constStudent b) 0 q = G.inLen + q := by
      dsimp only [genIdx, constStudent, List.length_nil]
      rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hlt : G.inLen + q < N := by dsimp only [N]; omega
    dsimp only [varTerm]
    rw [hgi]; simp only [hlt, ↓reduceDIte]
  have hrt : ∀ q (hq : q < pos) (s : Bool),
      refTerm N (genIdx G (constStudent b) 0) pos q s =
        .lit ⟨⟨G.inLen + q, by omega⟩, s⟩ := by
    intro q hq s
    dsimp only [refTerm]; simp only [hq, ↓reduceIte]
    exact hvt q (Nat.lt_trans hq hpos) s
  have hmem := fun c hc => mem_tauCNF_of_gate G b pos hpos c hc
  have hpa : i.val * (8 * k + 1) + a < pos := by dsimp only [pos]; omega
  have hpb : i.val * (8 * k + 1) + bV < pos := by dsimp only [pos]; omega
  have hclauses : gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) pos (G.gates[pos]'hpos) =
      [[⟨⟨G.inLen + pos, by omega⟩, false⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + a), by omega⟩, true⟩],
       [⟨⟨G.inLen + pos, by omega⟩, false⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + bV), by omega⟩, true⟩],
       [⟨⟨G.inLen + pos, by omega⟩, true⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + a), by omega⟩, false⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + bV), by omega⟩, false⟩]] := by
    rw [hget, gateClauses, hvt pos hpos false, hvt pos hpos true,
      hrt _ hpa true, hrt _ hpb true, hrt _ hpa false, hrt _ hpb false]
    rfl
  have hvEq : ∀ (x : Nat) (hx : x < 8 * k + 1),
      (⟨G.inLen + (i.val * (8 * k + 1) + x), by
        have hbl := ProofComplexityGenerators.block_lt i.isLt hx
        have hgl : G.gates.length = m * (8 * k + 1) := by
          rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
        dsimp only [N]; omega⟩ : Fin N) =
      nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i x (by rw [hCL]; exact hx) :=
    fun x hx => by apply Fin.ext; dsimp only [nwGateVar]; rw [hgin, hCL]
  refine ⟨?_, ?_, ?_⟩
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_self)
    simpa only [pos, hvEq o ho, hvEq a (Nat.lt_trans ha ho)] using this
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [pos, hvEq o ho, hvEq bV (Nat.lt_trans hb ho)] using this
  · have := hmem _ (by
      rw [hclauses]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [pos, hvEq o ho, hvEq a (Nat.lt_trans ha ho), hvEq bV (Nat.lt_trans hb ho)] using this

private theorem tauCNF_nwXor_gate_clauses_neg {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (i : Fin m) (o a : Nat) (ho : o < 8 * k + 1) (ha : a < o)
    (hg : (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩ = .neg a) :
    let G := nwXorCircuit (k + 1) A
    let gv := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o
      (by simp [xorCircuit]; omega)
    let av := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i a
      (by simp [xorCircuit]; omega)
    [⟨gv, false⟩, ⟨av, false⟩] ∈ tauCNF G b ∧
    [⟨gv, true⟩, ⟨av, true⟩] ∈ tauCNF G b := by
  let G := nwXorCircuit (k + 1) A
  let N := G.inLen + G.gates.length
  let pos := i.val * (8 * k + 1) + o
  have hCL : (xorCircuit (k + 1)).gates.length = 8 * k + 1 := xorGatesChain_length k
  have hpos : pos < G.gates.length := by
    rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
    exact ProofComplexityGenerators.block_lt i.isLt ho
  have hget : G.gates[pos]'hpos = .neg (i.val * (8 * k + 1) + a) := by
    have h1 := nwGates_getElem (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) m (Nat.le_refl m)
      i.val o i.isLt (by rw [hCL]; exact ho)
    dsimp only [G, nwXorCircuit, nwCircuit] at hpos ⊢
    simp only [hCL] at h1; rw [h1]
    have hcg : (xorCircuit (k + 1)).gates[o]'(by rw [hCL]; exact ho) = .neg a := by
      dsimp only [xorCircuit]; exact List.get_eq_getElem.symm.trans hg
    rw [hcg]; rfl
  have hgin : G.inLen = n := rfl
  have hvt : ∀ q (hq : q < G.gates.length) (s : Bool),
      varTerm N (genIdx G (constStudent b) 0 q) s = .lit ⟨⟨G.inLen + q, by omega⟩, s⟩ := by
    intro q hq s
    have hgi : genIdx G (constStudent b) 0 q = G.inLen + q := by
      dsimp only [genIdx, constStudent, List.length_nil]
      rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hlt : G.inLen + q < N := by dsimp only [N]; omega
    dsimp only [varTerm]; rw [hgi]; simp only [hlt, ↓reduceDIte]
  have hpa : i.val * (8 * k + 1) + a < pos := by dsimp only [pos]; omega
  have hrt : ∀ (s : Bool),
      refTerm N (genIdx G (constStudent b) 0) pos (i.val * (8 * k + 1) + a) s =
        .lit ⟨⟨G.inLen + (i.val * (8 * k + 1) + a), by omega⟩, s⟩ := fun s => by
    dsimp only [refTerm]; simp only [hpa, ↓reduceIte]
    exact hvt _ (Nat.lt_trans hpa hpos) s
  have hclauses : gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) pos (G.gates[pos]'hpos) =
      [[⟨⟨G.inLen + pos, by omega⟩, false⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + a), by omega⟩, false⟩],
       [⟨⟨G.inLen + pos, by omega⟩, true⟩,
        ⟨⟨G.inLen + (i.val * (8 * k + 1) + a), by omega⟩, true⟩]] := by
    rw [hget, gateClauses, hvt pos hpos false, hvt pos hpos true, hrt false, hrt true]; rfl
  have hvEq : ∀ (x : Nat) (hx : x < 8 * k + 1),
      (⟨G.inLen + (i.val * (8 * k + 1) + x), by
        have hbl := ProofComplexityGenerators.block_lt i.isLt hx
        have hgl : G.gates.length = m * (8 * k + 1) := by
          rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
        dsimp only [N]; omega⟩ : Fin N) =
      nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i x (by rw [hCL]; exact hx) :=
    fun x hx => by apply Fin.ext; dsimp only [nwGateVar]; rw [hgin, hCL]
  have hmem := fun c hc => mem_tauCNF_of_gate G b pos hpos c hc
  refine ⟨?_, ?_⟩
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_self)
    simpa only [pos, hvEq o ho, hvEq a (Nat.lt_trans ha ho)] using this
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [pos, hvEq o ho, hvEq a (Nat.lt_trans ha ho)] using this

private theorem tauCNF_nwXor_gate_clauses_input_in {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (i : Fin m) (o t : Nat) (ho : o < 8 * k + 1) (htk : t < k + 1)
    (ht : t < (rowSupport A i).length)
    (hg : (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩ = .input t) :
    let G := nwXorCircuit (k + 1) A
    let gv := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o
      (by simp [xorCircuit]; omega)
    let xv : Fin (G.inLen + G.gates.length) :=
      ⟨((rowSupport A i).get ⟨t, ht⟩).val, by
        have := ((rowSupport A i).get ⟨t, ht⟩).isLt
        dsimp only [G, nwXorCircuit, nwCircuit]; omega⟩
    [⟨gv, false⟩, ⟨xv, true⟩] ∈ tauCNF G b ∧
    [⟨gv, true⟩, ⟨xv, false⟩] ∈ tauCNF G b := by
  let G := nwXorCircuit (k + 1) A
  let N := G.inLen + G.gates.length
  let pos := i.val * (8 * k + 1) + o
  let jCol : Fin n := (rowSupport A i).get ⟨t, ht⟩
  have hCL : (xorCircuit (k + 1)).gates.length = 8 * k + 1 := xorGatesChain_length k
  have hpos : pos < G.gates.length := by
    rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
    exact ProofComplexityGenerators.block_lt i.isLt ho
  have hmap : nwInputMap (k + 1) (matrixSetSystem A) i.val t = jCol.val := by
    dsimp only [nwInputMap, jCol]
    simp only [i.isLt, ↓reduceDIte, htk, ↓reduceIte, finsetElems_matrixSetSystem]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht,
      Option.map_some, Option.getD_some, List.get_eq_getElem]
  have hget : G.gates[pos]'hpos = .input jCol.val := by
    have h1 := nwGates_getElem (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) m (Nat.le_refl m)
      i.val o i.isLt (by rw [hCL]; exact ho)
    dsimp only [G, nwXorCircuit, nwCircuit] at hpos ⊢
    simp only [hCL] at h1; rw [h1]
    have hcg : (xorCircuit (k + 1)).gates[o]'(by rw [hCL]; exact ho) = .input t := by
      dsimp only [xorCircuit]; exact List.get_eq_getElem.symm.trans hg
    rw [hcg]; dsimp only [relocGate]; rw [hmap]
  have hgin : G.inLen = n := rfl
  have hxlt : jCol.val < G.inLen := by rw [hgin]; exact jCol.isLt
  have hvt : ∀ s : Bool,
      varTerm N (genIdx G (constStudent b) 0 pos) s = .lit ⟨⟨G.inLen + pos, by omega⟩, s⟩ := by
    intro s
    have hgi : genIdx G (constStudent b) 0 pos = G.inLen + pos := by
      dsimp only [genIdx, constStudent, List.length_nil]
      rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hlt : G.inLen + pos < N := by dsimp only [N]; omega
    dsimp only [varTerm]; rw [hgi]; simp only [hlt, ↓reduceDIte]
  have hvin : ∀ s : Bool,
      varTerm N (genInIdx N G (constStudent b) 0 jCol.val) s =
        .lit ⟨⟨jCol.val, by dsimp only [N]; omega⟩, s⟩ := by
    intro s
    have hgi : genInIdx N G (constStudent b) 0 jCol.val = jCol.val := by
      dsimp only [genInIdx]; simp only [hxlt, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    have hlt : jCol.val < N := by dsimp only [N]; omega
    dsimp only [varTerm]; rw [hgi]; simp only [hlt, ↓reduceDIte]
  have hclauses : gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) pos (G.gates[pos]'hpos) =
      [[⟨⟨G.inLen + pos, by omega⟩, false⟩, ⟨⟨jCol.val, by dsimp only [N]; omega⟩, true⟩],
       [⟨⟨G.inLen + pos, by omega⟩, true⟩, ⟨⟨jCol.val, by dsimp only [N]; omega⟩, false⟩]] := by
    rw [hget, gateClauses, hvt false, hvt true, hvin true, hvin false]; rfl
  have hvEq : (⟨G.inLen + pos, by omega⟩ : Fin N) =
      nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o (by rw [hCL]; exact ho) := by
    apply Fin.ext; dsimp only [nwGateVar, pos]; rw [hgin, hCL]
  have hmem := fun c hc => mem_tauCNF_of_gate G b pos hpos c hc
  refine ⟨?_, ?_⟩
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_self)
    simpa only [hvEq] using this
  · have := hmem _ (by rw [hclauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [hvEq] using this

private theorem tauCNF_nwXor_gate_clauses_input_out {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (i : Fin m) (o t : Nat) (ho : o < 8 * k + 1) (htk : t < k + 1)
    (ht : (rowSupport A i).length ≤ t)
    (hg : (xorGatesChain k).get ⟨o, by rw [xorGatesChain_length]; exact ho⟩ = .input t) :
    let G := nwXorCircuit (k + 1) A
    let gv := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o
      (by simp [xorCircuit]; omega)
    [⟨gv, false⟩] ∈ tauCNF G b := by
  let G := nwXorCircuit (k + 1) A
  let N := G.inLen + G.gates.length
  let pos := i.val * (8 * k + 1) + o
  have hCL : (xorCircuit (k + 1)).gates.length = 8 * k + 1 := xorGatesChain_length k
  have hpos : pos < G.gates.length := by
    rw [(nwXorCircuit_size (k + 1) A).2.2, hCL]
    exact ProofComplexityGenerators.block_lt i.isLt ho
  have hmap : nwInputMap (k + 1) (matrixSetSystem A) i.val t = n := by
    dsimp only [nwInputMap]
    simp only [i.isLt, ↓reduceDIte, htk, ↓reduceIte, finsetElems_matrixSetSystem]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact ht),
      Option.getD_none]
  have hget : G.gates[pos]'hpos = .input n := by
    have h1 := nwGates_getElem (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) m (Nat.le_refl m)
      i.val o i.isLt (by rw [hCL]; exact ho)
    dsimp only [G, nwXorCircuit, nwCircuit] at hpos ⊢
    simp only [hCL] at h1; rw [h1]
    have hcg : (xorCircuit (k + 1)).gates[o]'(by rw [hCL]; exact ho) = .input t := by
      dsimp only [xorCircuit]; exact List.get_eq_getElem.symm.trans hg
    rw [hcg]; dsimp only [relocGate]; rw [hmap]
  have hgin : G.inLen = n := rfl
  have hvt : ∀ s : Bool,
      varTerm N (genIdx G (constStudent b) 0 pos) s = .lit ⟨⟨G.inLen + pos, by omega⟩, s⟩ := by
    intro s
    have hgi : genIdx G (constStudent b) 0 pos = G.inLen + pos := by
      dsimp only [genIdx, constStudent, List.length_nil]
      rw [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hlt : G.inLen + pos < N := by dsimp only [N]; omega
    dsimp only [varTerm]; rw [hgi]; simp only [hlt, ↓reduceDIte]
  have hvin : ∀ s : Bool,
      varTerm N (genInIdx N G (constStudent b) 0 n) s = .const (!s) := by
    intro s
    have hgi : genInIdx N G (constStudent b) 0 n = N := by
      dsimp only [genInIdx]; rw [hgin]; simp
    dsimp only [varTerm]; rw [hgi]; simp
  have hclauses : gateClauses N (genInIdx N G (constStudent b) 0)
      (genIdx G (constStudent b) 0) pos (G.gates[pos]'hpos) =
      [[⟨⟨G.inLen + pos, by omega⟩, false⟩]] := by
    rw [hget, gateClauses, hvt false, hvt true, hvin true, hvin false]
    simp [BoundedDepthFregeAndInterpolation.termsToClauses]
  have hvEq : (⟨G.inLen + pos, by omega⟩ : Fin N) =
      nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i o (by rw [hCL]; exact ho) := by
    apply Fin.ext; dsimp only [nwGateVar, pos]; rw [hgin, hCL]
  have := mem_tauCNF_of_gate G b pos hpos _ (by rw [hclauses]; exact List.mem_cons_self)
  simpa only [hvEq] using this

private def nwSeedVar {m n k : Nat} (A : F2Matrix m n) (j : Fin n) :
    Fin (nwTauVars (k + 1) (matrixSetSystem A) (xorCircuit (k + 1))) :=
  ⟨j.val, by rw [nwTauVars_eq]; omega⟩

private def ac02EmitRowPrefix {m n k : Nat} (A : F2Matrix m n) (b : Word) (i : Fin m)
    {maxSz : Nat} (hsz : 4 * (k + 1) + 650 ≤ maxSz) :
    ∀ (t : Nat) (ht : t ≤ k)
      (b0 : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz),
      { p : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz × Nat //
        (∃ extra, p.1.steps = b0.steps ++ extra) ∧
        getF (ac02Run [] p.1.steps) p.2 =
          some (xorEqFormula
            (varF (nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * t)
              (by simp [xorCircuit]; omega)) ::
             ((rowSupport A i).take (t + 1)).map (fun j => varF (nwSeedVar (k := k) A j)))
            false) ∧
        p.1.steps.length ≤ b0.steps.length + (t + 1) * 3600 }
  | 0, _, b0 => by
      let g0 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i 0
        (by simp [xorCircuit])
      by_cases h0 : 0 < (rowSupport A i).length
      · have hcl := tauCNF_nwXor_gate_clauses_input_in A b i 0 0 (by omega) (by omega) h0
          (xorGatesChain_input0 k)
        let j0 : Fin n := (rowSupport A i).get ⟨0, h0⟩
        rcases ac02EmitInputEq b0 g0 (nwSeedVar (k := k) A j0)
          hcl.1 hcl.2 (by omega) with ⟨⟨b1, i1⟩, h1⟩
        have htake : (rowSupport A i).take 1 = [j0] := by
          dsimp only [j0]
          rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append,
            List.get_eq_getElem]
        refine ⟨(b1, i1), h1.1, ?_, by
          have hl1 : b1.steps.length ≤ b0.steps.length + 350 := h1.2.2
          dsimp only; omega⟩
        rw [htake]; exact h1.2.1
      · have hle : (rowSupport A i).length ≤ 0 := Nat.le_of_not_lt h0
        have hcl := tauCNF_nwXor_gate_clauses_input_out A b i 0 0 (by omega) (by omega) hle
          (xorGatesChain_input0 k)
        rcases ac02EmitUnitXorEq b0 g0 false hcl (by omega) with ⟨⟨b1, i1⟩, h1⟩
        have htake : (rowSupport A i).take 1 = [] := by
          have hnil : rowSupport A i = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hnil]; rfl
        refine ⟨(b1, i1), h1.1, ?_, by
          have hl1 : b1.steps.length = b0.steps.length + 9 := h1.2.2
          dsimp only; omega⟩
        rw [htake]; exact h1.2.1
  | u + 1, ht, b0 => by
      let gPrev := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u)
        (by simp [xorCircuit]; omega)
      let gIn := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 1)
        (by simp [xorCircuit]; omega)
      let g0 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 2)
        (by simp [xorCircuit]; omega)
      let g1 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 3)
        (by simp [xorCircuit]; omega)
      let g2 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 4)
        (by simp [xorCircuit]; omega)
      let g3 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 5)
        (by simp [xorCircuit]; omega)
      let g4 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 6)
        (by simp [xorCircuit]; omega)
      let g5 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 7)
        (by simp [xorCircuit]; omega)
      let g6 := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * u + 8)
        (by simp [xorCircuit]; omega)
      let pref := ((rowSupport A i).take (u + 1)).map (fun j => varF (nwSeedVar (k := k) A j))
      have hpref_len : pref.length ≤ u + 1 := by
        dsimp only [pref]; rw [List.length_map, List.length_take]; exact Nat.min_le_left _ _
      have hpref_d : ∀ f ∈ pref, f.depth = 0 := fun f hf => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rfl
      have hpref_s : ∀ f ∈ pref, f.size ≤ 1 := fun f hf => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1
      rcases ac02EmitRowPrefix A b i hsz u (Nat.le_of_succ_le ht) b0 with ⟨⟨b1, iPrev⟩, h1⟩
      have hsg := xorGatesChain_step_gates k u ht
      have hc0 := tauCNF_nwXor_gate_clauses_conj A b i (8 * u + 2) (8 * u) (8 * u + 1)
        (by omega) (by omega) (by omega) hsg.2.1
      have hc1 := tauCNF_nwXor_gate_clauses_neg A b i (8 * u + 3) (8 * u + 2)
        (by omega) (by omega) hsg.2.2.1
      have hc2 := tauCNF_nwXor_gate_clauses_neg A b i (8 * u + 4) (8 * u)
        (by omega) (by omega) hsg.2.2.2.1
      have hc3 := tauCNF_nwXor_gate_clauses_neg A b i (8 * u + 5) (8 * u + 1)
        (by omega) (by omega) hsg.2.2.2.2.1
      have hc4 := tauCNF_nwXor_gate_clauses_conj A b i (8 * u + 6) (8 * u + 4) (8 * u + 5)
        (by omega) (by omega) (by omega) hsg.2.2.2.2.2.1
      have hc5 := tauCNF_nwXor_gate_clauses_neg A b i (8 * u + 7) (8 * u + 6)
        (by omega) (by omega) hsg.2.2.2.2.2.2.1
      have hc6 := tauCNF_nwXor_gate_clauses_conj A b i (8 * u + 8) (8 * u + 3) (8 * u + 7)
        (by omega) (by omega) (by omega) hsg.2.2.2.2.2.2.2
      rcases ac02EmitXor2Eq b1 gPrev gIn g0 g1 g2 g3 g4 g5 g6
        hc0.1 hc0.2.1 hc0.2.2 hc1.1 hc1.2 hc2.1 hc2.2 hc3.1 hc3.2
        hc4.1 hc4.2.1 hc4.2.2 hc5.1 hc5.2 hc6.1 hc6.2.1 hc6.2.2 (by omega) with ⟨⟨b2, iX2⟩, h2⟩
      rcases ac02EmitXorCombineCancel b2 iX2 iPrev [varF g6, varF gPrev, varF gIn]
        (varF gPrev :: pref) (varF g6 :: varF gIn :: pref) false false
        h2.2.1 (ac02Run_mono_of_ex h2.1 h1.2.1)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> rfl)
        (fun f hf => by rcases List.mem_cons.mp hf with rfl | h; rfl; exact hpref_d f h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · rfl
          · rcases List.mem_cons.mp h with rfl | h2; rfl; exact hpref_d f h2)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> exact Nat.le_refl 1)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h; exact Nat.le_refl 1; exact hpref_s f h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_refl 1
          · rcases List.mem_cons.mp h with rfl | h2; exact Nat.le_refl 1; exact hpref_s f h2)
        (fun φ => countEq_cancel_head3 (varF g6) (varF gPrev) (varF gIn) pref φ)
        (by
          simp only [List.length_cons, List.length_nil]
          change 0 + 1 + 1 + 1 + (pref.length + 1) + (pref.length + 1 + 1) + 4 ≤ maxSz
          omega) with ⟨⟨b3, iMid⟩, h3⟩
      have hg6_eq : g6 = nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i
          (8 * (u + 1)) (by simp [xorCircuit]; omega) := by
        apply Fin.ext; dsimp only [g6, nwGateVar]; omega
      by_cases hlt : u + 1 < (rowSupport A i).length
      · have hcl := tauCNF_nwXor_gate_clauses_input_in A b i (8 * u + 1) (u + 1) (by omega)
          (by omega) hlt hsg.1
        let jNext : Fin n := (rowSupport A i).get ⟨u + 1, hlt⟩
        let xv := nwSeedVar (k := k) A jNext
        rcases ac02EmitInputEq b3 gIn xv hcl.1 hcl.2 (by omega) with ⟨⟨b4, iIn⟩, h4⟩
        let nextPref := pref ++ [varF xv]
        have htake_eq : ((rowSupport A i).take (u + 2)).map (fun j => varF (nwSeedVar (k := k) A j)) =
            nextPref := by
          dsimp only [nextPref, pref, xv, jNext]
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            List.get_eq_getElem]
        rcases ac02EmitXorCombineCancel b4 iMid iIn (varF g6 :: varF gIn :: pref)
          [varF gIn, varF xv] (varF g6 :: nextPref) false false
          (ac02Run_mono_of_ex h4.1 h3.2.1) h4.2.1
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · rfl
            · rcases List.mem_cons.mp h with rfl | h2; rfl; exact hpref_d f h2)
          (fun f hf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> rfl)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h; rfl
            rcases List.mem_append.mp h with ha | hb
            · exact hpref_d f ha
            · obtain rfl := List.mem_singleton.mp hb; rfl)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.le_refl 1
            · rcases List.mem_cons.mp h with rfl | h2; exact Nat.le_refl 1; exact hpref_s f h2)
          (fun f hf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl <;> exact Nat.le_refl 1)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h; exact Nat.le_refl 1
            rcases List.mem_append.mp h with ha | hb
            · exact hpref_s f ha
            · obtain rfl := List.mem_singleton.mp hb; exact Nat.le_refl 1)
          (fun φ => countEq_cancel_head2_app (varF g6) (varF gIn) (varF xv) pref φ)
          (by
            have hlA : (varF g6 :: varF gIn :: pref).length = pref.length + 2 := rfl
            have hlB : ([varF gIn, varF xv]).length = 2 := rfl
            have hlC : (varF g6 :: nextPref).length = pref.length + 2 := by
              dsimp only [nextPref]
              rw [List.length_cons, List.length_append, List.length_singleton]
            change (varF g6 :: varF gIn :: pref).length + ([varF gIn, varF xv]).length +
              (varF g6 :: nextPref).length + 4 ≤ maxSz
            rw [hlA, hlB, hlC]
            omega) with ⟨⟨b5, iEnd⟩, h5⟩
        refine ⟨(b5, iEnd),
          ex_append_trans h1.1 (ex_append_trans h2.1
            (ex_append_trans h3.1 (ex_append_trans h4.1 h5.1))),
          ?_, by
          have hl1 : b1.steps.length ≤ b0.steps.length + (u + 1) * 3600 := h1.2.2
          have hl2 : b2.steps.length ≤ b1.steps.length + 3200 := h2.2.2
          have hl3 : b3.steps.length = b2.steps.length + 2 := h3.2.2
          have hl4 : b4.steps.length ≤ b3.steps.length + 350 := h4.2.2
          have hl5 : b5.steps.length = b4.steps.length + 2 := h5.2.2
          dsimp only; omega⟩
        rw [htake_eq, ← hg6_eq]; exact h5.2.1
      · have hle : (rowSupport A i).length ≤ u + 1 := Nat.le_of_not_lt hlt
        have hcl := tauCNF_nwXor_gate_clauses_input_out A b i (8 * u + 1) (u + 1) (by omega)
          (by omega) hle hsg.1
        rcases ac02EmitUnitXorEq b3 gIn false hcl (by omega) with ⟨⟨b4, iIn⟩, h4⟩
        have htake_eq : ((rowSupport A i).take (u + 2)).map (fun j => varF (nwSeedVar (k := k) A j)) =
            pref := by
          dsimp only [pref]
          rw [List.take_of_length_le (by omega), List.take_of_length_le hle]
        rcases ac02EmitXorCombineCancel b4 iMid iIn (varF g6 :: varF gIn :: pref)
          [varF gIn] (varF g6 :: pref) false false
          (ac02Run_mono_of_ex h4.1 h3.2.1) h4.2.1
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · rfl
            · rcases List.mem_cons.mp h with rfl | h2; rfl; exact hpref_d f h2)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl)
          (fun f hf => by rcases List.mem_cons.mp hf with rfl | h; rfl; exact hpref_d f h)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.le_refl 1
            · rcases List.mem_cons.mp h with rfl | h2; exact Nat.le_refl 1; exact hpref_s f h2)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact Nat.le_refl 1)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h; exact Nat.le_refl 1; exact hpref_s f h)
          (fun φ => countEq_cancel_head2_unit (varF g6) (varF gIn) pref φ)
          (by
            simp only [List.length_cons, List.length_nil]
            change pref.length + 1 + 1 + (0 + 1) + (pref.length + 1) + 4 ≤ maxSz
            omega) with ⟨⟨b5, iEnd⟩, h5⟩
        refine ⟨(b5, iEnd),
          ex_append_trans h1.1 (ex_append_trans h2.1
            (ex_append_trans h3.1 (ex_append_trans h4.1 h5.1))),
          ?_, by
          have hl1 : b1.steps.length ≤ b0.steps.length + (u + 1) * 3600 := h1.2.2
          have hl2 : b2.steps.length ≤ b1.steps.length + 3200 := h2.2.2
          have hl3 : b3.steps.length = b2.steps.length + 2 := h3.2.2
          have hl4 : b4.steps.length = b3.steps.length + 9 := h4.2.2
          have hl5 : b5.steps.length = b4.steps.length + 2 := h5.2.2
          dsimp only; omega⟩
        rw [htake_eq, ← hg6_eq]; exact h5.2.1

private def ac02EmitRowEq {m n k : Nat} (A : F2Matrix m n) (b : Word) (i : Fin m)
    (hwt : HasBoundedRowWeight A (k + 1)) {maxSz : Nat} (hsz : 4 * (k + 1) + 650 ≤ maxSz)
    (b0 : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz) :
    { p : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz × Nat //
      (∃ extra, p.1.steps = b0.steps ++ extra) ∧
      getF (ac02Run [] p.1.steps) p.2 =
        some (xorEqFormula ((rowSupport A i).map (fun j => varF (nwSeedVar (k := k) A j)))
          (lookup b i.val)) ∧
      p.1.steps.length ≤ b0.steps.length + (k + 1) * 3600 + 20 } := by
  let G := nwXorCircuit (k + 1) A
  let gOut := nwGateVar (k + 1) (matrixSetSystem A) (xorCircuit (k + 1)) i (8 * k)
    (by simp [xorCircuit])
  let rowFs := (rowSupport A i).map (fun j => varF (nwSeedVar (k := k) A j))
  have hrow_len : rowFs.length ≤ k + 1 := by
    dsimp only [rowFs]; rw [List.length_map]; exact hwt i
  have htake : (rowSupport A i).take (k + 1) = rowSupport A i :=
    List.take_of_length_le (hwt i)
  rcases ac02EmitRowPrefix A b i hsz k (Nat.le_refl k) b0 with ⟨⟨b1, iPref⟩, h1⟩
  have h1f : getF (ac02Run [] b1.steps) iPref = some (xorEqFormula (varF gOut :: rowFs) false) := by
    simpa only [htake] using h1.2.1
  have hout_len : i.val < G.outputs.length := by
    rw [(nwXorCircuit_size (k + 1) A).2.1]; exact i.isLt
  have hout_get : G.outputs[i.val]'hout_len = i.val * (8 * k + 1) + 8 * k := by
    dsimp only [G, nwXorCircuit, nwCircuit, xorCircuit]
    simp only [List.getElem_map, List.getElem_range, xorGatesChain_length]
    omega
  have hout_lt : G.outputs[i.val]'hout_len < G.gates.length := by
    rw [hout_get, (nwXorCircuit_size (k + 1) A).2.2, xorCircuit_gates_length]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ProofComplexityGenerators.block_lt i.isLt (by omega)
  have hout_cl_raw := mem_tauCNF_of_output G b i.val hout_len hout_lt
  have hgOut_eq : (⟨G.inLen + G.outputs[i.val]'hout_len, by omega⟩ :
      Fin (G.inLen + G.gates.length)) = gOut := by
    apply Fin.ext; dsimp only [gOut, nwGateVar]
    rw [hout_get]; simp [G, nwXorCircuit, nwCircuit, xorCircuit]
  have hout_cl : [⟨gOut, lookup b i.val⟩] ∈ tauCNF G b := hgOut_eq ▸ hout_cl_raw
  rcases ac02EmitUnitXorEq b1 gOut (lookup b i.val) hout_cl (by omega) with ⟨⟨b2, iOut⟩, h2⟩
  have hrow_d : ∀ f ∈ rowFs, f.depth = 0 := fun f hf => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hrow_s : ∀ f ∈ rowFs, f.size ≤ 1 := fun f hf => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1
  rcases ac02EmitXorCombineCancel b2 iPref iOut (varF gOut :: rowFs) [varF gOut] rowFs
    false (lookup b i.val) (ac02Run_mono_of_ex h2.1 h1f) h2.2.1
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | h; rfl; exact hrow_d f h)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl)
    hrow_d
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | h; exact Nat.le_refl 1; exact hrow_s f h)
    (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact Nat.le_refl 1)
    hrow_s
    (fun φ => countEq_cancel_head1_unit (varF gOut) rowFs φ)
    (by
      simp only [List.length_cons, List.length_nil]
      change rowFs.length + 1 + (0 + 1) + rowFs.length + 4 ≤ maxSz
      omega) with ⟨⟨b3, iEnd⟩, h3⟩
  have hxr : xor false (lookup b i.val) = lookup b i.val := Bool.false_xor _
  exact ⟨(b3, iEnd), ex_append_trans h1.1 (ex_append_trans h2.1 h3.1), hxr ▸ h3.2.1, by
    have hl1 : b1.steps.length ≤ b0.steps.length + (k + 1) * 3600 := h1.2.2
    have hl2 : b2.steps.length = b1.steps.length + 9 := h2.2.2
    have hl3 : b3.steps.length = b2.steps.length + 2 := h3.2.2
    dsimp only; omega⟩

private def ac02FoldActiveRows {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (hwt : HasBoundedRowWeight A (k + 1)) {maxSz : Nat}
    (hsz : 4 * (n + (k + 1)) + 650 ≤ maxSz) :
    ∀ (rs : List (Fin m)) (b0 : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz)
      (iAcc : Nat) (acc : List (Fin n)) (rhs : Bool),
      acc.length ≤ n → acc.Nodup →
      getF (ac02Run [] b0.steps) iAcc =
        some (xorEqFormula (acc.map (fun j => varF (nwSeedVar (k := k) A j))) rhs) →
      { p : AC02Builder (tauCNF (nwXorCircuit (k + 1) A) b) 6 maxSz × Nat × List (Fin n) × Bool //
        (∃ extra, p.1.steps = b0.steps ++ extra) ∧
        p.2.2.1.length ≤ n ∧ p.2.2.1.Nodup ∧
        getF (ac02Run [] p.1.steps) p.2.1 =
          some (xorEqFormula (p.2.2.1.map (fun j => varF (nwSeedVar (k := k) A j))) p.2.2.2) ∧
        (∀ j : Fin n,
          (countEq p.2.2.1 j % 2 == 1) =
            xor (countEq acc j % 2 == 1) (xorList (fun i => A i j) rs)) ∧
        p.2.2.2 = xor rhs (xorList (fun i => lookup b i.val) rs) ∧
        p.1.steps.length ≤ b0.steps.length + rs.length * ((k + 1) * 3600 + 25) }
  | [], b0, iAcc, acc, rhs, hlen, hnd, hacc =>
      ⟨(b0, iAcc, acc, rhs), ⟨[], (List.append_nil _).symm⟩, hlen, hnd, hacc,
        fun _ => (Bool.xor_false _).symm, (Bool.xor_false _).symm, by simp⟩
  | i :: rs, b0, iAcc, acc, rhs, hlen, _, hacc => by
      let seedF :
          Fin n → AC02Formula (nwTauVars (k + 1) (matrixSetSystem A) (xorCircuit (k + 1))) :=
        fun j => varF (nwSeedVar (k := k) A j)
      have hseedInj : ∀ j1 j2 : Fin n, seedF j1 = seedF j2 → j1 = j2 := fun j1 j2 heq => by
        dsimp only [seedF, varF] at heq
        have h1 : nwSeedVar (k := k) A j1 = nwSeedVar (k := k) A j2 := AC02Formula.var.inj heq
        exact Fin.ext (by simpa only [nwSeedVar] using congrArg Fin.val h1)
      rcases ac02EmitRowEq A b i hwt (by omega) b0 with ⟨⟨b1, iRow⟩, h1⟩
      let acc' := parityCancel n (acc ++ rowSupport A i)
      have hacc'_len : acc'.length ≤ n := by
        dsimp only [acc', parityCancel]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      have hacc'_nd : acc'.Nodup :=
        List.Nodup.filter _ (List.nodup_finRange n)
      have hmod : ∀ φ,
          countEq (acc.map seedF ++ (rowSupport A i).map seedF) φ % 2 =
            countEq (acc'.map seedF) φ % 2 := by
        intro φ
        rw [← List.map_append]
        by_cases hex : ∃ j : Fin n, seedF j = φ
        · obtain ⟨j, rfl⟩ := hex
          rw [countEq_map_inj hseedInj, countEq_map_inj hseedInj]
          exact (countEq_parityCancel_mod2 (acc ++ rowSupport A i) j).symm
        · have hnot : ∀ j : Fin n, seedF j ≠ φ := fun j h => hex ⟨j, h⟩
          rw [countEq_map_not_mem seedF φ hnot, countEq_map_not_mem seedF φ hnot]
      have hrow_len : (rowSupport A i).length ≤ k + 1 := hwt i
      have hsz_comb : (acc.map seedF).length + ((rowSupport A i).map seedF).length +
          (acc'.map seedF).length + 4 ≤ maxSz := by
        rw [List.length_map, List.length_map, List.length_map]; omega
      rcases ac02EmitXorCombineCancel b1 iAcc iRow (acc.map seedF) ((rowSupport A i).map seedF)
        (acc'.map seedF) rhs (lookup b i.val)
        (ac02Run_mono_of_ex h1.1 hacc) h1.2.1
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rfl)
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rfl)
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; rfl)
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1)
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1)
        (fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1)
        hmod hsz_comb with ⟨⟨b2, iNext⟩, h2⟩
      rcases ac02FoldActiveRows A b hwt hsz rs b2 iNext acc' (xor rhs (lookup b i.val))
        hacc'_len hacc'_nd h2.2.1 with ⟨⟨b3, iEnd, accEnd, rhsEnd⟩, h3⟩
      refine ⟨(b3, iEnd, accEnd, rhsEnd),
        ex_append_trans h1.1 (ex_append_trans h2.1 h3.1),
        h3.2.1, h3.2.2.1, h3.2.2.2.1, ?_, ?_, ?_⟩
      · intro j
        have hstep := h3.2.2.2.2.1 j
        have hpc : (countEq acc' j % 2 == 1) = xor (countEq acc j % 2 == 1) (A i j) := by
          dsimp only [acc']
          rw [countEq_parityCancel_mod2, countEq_append_ub, countEq_rowSupport_mod2]
          have hpar : countEq acc j % 2 = 0 ∨ countEq acc j % 2 = 1 := by omega
          rcases hpar with hp | hp <;> cases hA : A i j <;> simp [hp] <;> omega
        rw [hstep, hpc, xorList, Bool.xor_assoc]
      · rw [h3.2.2.2.2.2.1, xorList, Bool.xor_assoc]
      · have hl1 : b1.steps.length ≤ b0.steps.length + (k + 1) * 3600 + 20 := h1.2.2
        have hl2 : b2.steps.length = b1.steps.length + 2 := h2.2.2
        have hl3 : b3.steps.length ≤ b2.steps.length + rs.length * ((k + 1) * 3600 + 25) :=
          h3.2.2.2.2.2.2
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem xorList_filter_eq_f2Dot {m : Nat} (u v : Fin m → Bool) :
    xorList v ((List.finRange m).filter u) = f2Dot u v := by
  rw [f2Dot_eq_xorList]
  suffices hgen : ∀ l : List (Fin m),
      xorList v (l.filter u) = xorList (fun i => u i && v i) l from hgen (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.filter_cons]
      cases hua : u a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [xorList]
          rw [hua, Bool.false_and, Bool.false_xor, ih]
      | true =>
          simp only [↓reduceIte]
          dsimp only [xorList]
          rw [hua, Bool.true_and, ih]

/-- **Direct Depth-`6` `AC⁰[2]`-Frege Refutation of `tauCNF (nwXorCircuit (k + 1) A) b`:**
for every row-weight-`≤ k + 1` matrix `A : F2Matrix m n` and every target word `b` outside
`range(f2MatVec A)`, the circuit `τ`-formula `tauCNF (nwXorCircuit (k + 1) A) b` itself admits
an explicit depth-`6` `AC⁰[2]`-Frege refutation of polynomial symbol size `O(m * k * (n + k))`. -/
theorem tauCNF_nwXor_ac02_poly_refutation {m n k : Nat} (A : F2Matrix m n) (b : Word)
    (hwt : HasBoundedRowWeight A (k + 1))
    (hnon : ∀ x : Fin n → Bool, f2MatVec A x ≠ fun i => lookup b i.val) :
    ∃ π : AC02BoundedProof (tauCNF (nwXorCircuit (k + 1) A) b) 6,
      π.proof.stepCount ≤ m * ((k + 1) * 3600 + 25) + 5 ∧
      π.proof.symbolSize ≤
        (m * ((k + 1) * 3600 + 25) + 5) * (4 * (n + (k + 1)) + 650) + 1 := by
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert A (fun i => lookup b i.val) hnon
  let maxSz := 4 * (n + (k + 1)) + 650
  let cnf := tauCNF (nwXorCircuit (k + 1) A) b
  let bInit : AC02Builder cnf 6 maxSz :=
    { steps := []
      valid := rfl
      depth_le := fun _ h => by cases h
      size_le := fun _ h => by cases h }
  rcases ac02Push bInit .xorNil rfl
    (by simp only [AC02Step.formula, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
    (by simp only [AC02Step.formula, AC02Formula.size, AC02Formula.size.sumSize]; omega) with
    ⟨⟨b0, i0⟩, h0⟩
  have h0f : getF (ac02Run [] b0.steps) i0 =
      some (xorEqFormula (([] : List (Fin n)).map (fun j => varF (nwSeedVar (k := k) A j)))
        false) := h0.2.1
  let active := (List.finRange m).filter u
  rcases ac02FoldActiveRows A b hwt (Nat.le_refl maxSz) active b0 i0 [] false (Nat.zero_le n)
    List.nodup_nil h0f with ⟨⟨b1, i1, accEnd, rhsEnd⟩, h1⟩
  have hacc_empty : accEnd = [] := by
    cases hacc : accEnd with
    | nil => rfl
    | cons v vs =>
        exfalso
        have hnd : (v :: vs).Nodup := hacc ▸ h1.2.2.1
        obtain ⟨hv_nin, _⟩ := List.nodup_cons.mp hnd
        have hv_eq := h1.2.2.2.2.1 v
        rw [hacc, xorList_filter_eq_f2Dot, hker v] at hv_eq
        have hcnt : countEq (v :: vs) v = 1 := by
          rw [countEq_cons_ub, countEq_of_not_mem hv_nin]; simp
        rw [hcnt] at hv_eq
        have hz : countEq ([] : List (Fin n)) v % 2 = 0 := rfl
        rw [hz] at hv_eq
        cases hv_eq
  have hrhs_true : rhsEnd = true := by
    have hr : rhsEnd = xor false (xorList (fun i => lookup b i.val) active) := h1.2.2.2.2.2.1
    rw [hr, Bool.false_xor, xorList_filter_eq_f2Dot, hrhs]
  have h1f : getF (ac02Run [] b1.steps) i1 = some (xorEqFormula [] true) := by
    have hraw : getF (ac02Run [] b1.steps) i1 =
        some (xorEqFormula (accEnd.map (fun j => varF (nwSeedVar (k := k) A j))) rhsEnd) :=
      h1.2.2.2.1
    rw [hacc_empty, hrhs_true] at hraw
    exact hraw
  rcases ac02EmitContraFromXor b1 i1 h1f (by dsimp only [maxSz]; omega) with ⟨bEnd, hEnd⟩
  have hlen0 : b0.steps.length = 1 := h0.2.2
  have hact_le : active.length ≤ m :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  have hlen1 : b1.steps.length ≤ 1 + m * ((k + 1) * 3600 + 25) := by
    have hle : b1.steps.length ≤ b0.steps.length + active.length * ((k + 1) * 3600 + 25) :=
      h1.2.2.2.2.2.2
    have hmul : active.length * ((k + 1) * 3600 + 25) ≤ m * ((k + 1) * 3600 + 25) :=
      Nat.mul_le_mul_right _ hact_le
    omega
  have hlenEnd : bEnd.steps.length = b1.steps.length + 4 := hEnd.2.2
  have hne : bEnd.steps ≠ [] := fun h => by rw [h] at hlenEnd; simp at hlenEnd
  have hbot : (ac02Run [] bEnd.steps).getD (bEnd.steps.length - 1) (.const true) = .orList [] := by
    rw [List.getD_eq_getElem?_getD]
    have hg := hEnd.2.1
    dsimp only [getF] at hg
    rw [hg]; rfl
  let π := bEnd.toBoundedProof hne hbot
  have hstep_le : π.proof.stepCount ≤ m * ((k + 1) * 3600 + 25) + 5 := by
    dsimp only [π, AC02Builder.toBoundedProof, AC02Proof.stepCount]; omega
  have hsym_le : π.proof.symbolSize ≤
      (m * ((k + 1) * 3600 + 25) + 5) * maxSz + 1 := by
    have hs := bEnd.toBoundedProof_symbolSize_le hne hbot
    exact Nat.le_trans hs (Nat.succ_le_succ (Nat.mul_le_mul_right maxSz (by omega)))
  exact ⟨π, hstep_le, hsym_le⟩

private theorem explicitABSRWGen_circ_eq (n : Nat) :
    explicitABSRWGen.circ n = nwXorCircuit 8 (explicitExpanderMat (n + 8)) := rfl

private theorem explicitABSRWGen_tauSize_ge (n : Nat) :
    n + 8 ≤ explicitABSRWGen.tauSize n := by
  unfold PCGen.tauSize
  rw [explicitABSRWGen_circ_eq, (nwXorCircuit_size 8 (explicitExpanderMat (n + 8))).1]
  omega

private theorem explicitABSRWGen_ac02_arith (m0 : Nat) (hm0 : 8 ≤ m0) :
    (2 * m0 * ((7 + 1) * 3600 + 25) + 5) * (4 * (m0 + (7 + 1)) + 650) + 1 ≤
      20000000 * m0 ^ 2 := by
  have hA : 2 * m0 * ((7 + 1) * 3600 + 25) + 5 ≤ 60000 * m0 := by omega
  have hB : 4 * (m0 + (7 + 1)) + 650 ≤ 100 * m0 := by omega
  have h1 : (2 * m0 * ((7 + 1) * 3600 + 25) + 5) * (4 * (m0 + (7 + 1)) + 650) ≤
      6000000 * m0 ^ 2 := by
    calc (2 * m0 * ((7 + 1) * 3600 + 25) + 5) * (4 * (m0 + (7 + 1)) + 650)
        ≤ (60000 * m0) * (100 * m0) := Nat.mul_le_mul hA hB
      _ = 6000000 * m0 ^ 2 := by ring
  have h3 : 1 ≤ m0 ^ 2 := Nat.pow_pos (by omega)
  calc (2 * m0 * ((7 + 1) * 3600 + 25) + 5) * (4 * (m0 + (7 + 1)) + 650) + 1
      ≤ 6000000 * m0 ^ 2 + m0 ^ 2 := Nat.add_le_add h1 h3
    _ = 6000001 * m0 ^ 2 := by ring
    _ ≤ 20000000 * m0 ^ 2 := Nat.mul_le_mul_right _ (by decide)

/-- **Quadratic-Size Depth-`6` `AC⁰[2]`-Frege Upper Bound on `explicitABSRWGen`:**
depth-`6` `AC⁰[2]`-Frege is polynomially bounded (quadratic in `tauSize`) on the explicit
`𝔽₂`-linear Nisan–Wigderson boundary-expander generator `explicitABSRWGen`. -/
theorem explicitABSRWGen_polyBoundedOn_ac02Frege :
    PolyBoundedOn (ac02FregeSystem 6) explicitABSRWGen := by
  refine ⟨20000000, 2, fun n b hb => ?_⟩
  let m0 := n + 8
  have hwt : HasBoundedRowWeight (explicitExpanderMat m0) 8 :=
    explicitExpanderMat_rowWeight_le_8 m0 (by dsimp only [m0]; omega)
  have hnon : ∀ x : Fin m0 → Bool,
      f2MatVec (explicitExpanderMat m0) x ≠ fun i => lookup b i.val := by
    intro x heq
    have heval := nwXorCircuit_eval 8 (explicitExpanderMat m0) hwt x
    have hb_len : b.length = 2 * m0 := by
      have h1 := hb.1
      rw [explicitABSRWGen_circ_eq, (nwXorCircuit_size 8 (explicitExpanderMat m0)).2.1] at h1
      exact h1
    have hbfv : finVecToWord (fun i : Fin (2 * m0) => lookup b i.val) = b := by
      refine List.ext_getElem (by rw [finVecToWord_length, hb_len]) fun idx h1 h2 => ?_
      have hidx : idx < 2 * m0 := by rw [finVecToWord_length] at h1; exact h1
      have hlk := lookup_finVecToWord (fun i : Fin (2 * m0) => lookup b i.val) ⟨idx, hidx⟩
      rw [lookup_eq_getElem h1, lookup_eq_getElem h2] at hlk
      exact hlk
    have hcontra : evalMulti (explicitABSRWGen.circ n) (finVecToWord x) = b := by
      rw [explicitABSRWGen_circ_eq, heval, heq, hbfv]
    exact hb.2 (finVecToWord x) (by
      rw [explicitABSRWGen_circ_eq, (nwXorCircuit_size 8 (explicitExpanderMat m0)).1,
        finVecToWord_length]) hcontra
  obtain ⟨π, _, hsym⟩ := tauCNF_nwXor_ac02_poly_refutation (k := 7) (explicitExpanderMat m0) b
    hwt hnon
  have hm0_ge : 8 ≤ m0 := Nat.le_add_left 8 n
  have hts_le : m0 ≤ explicitABSRWGen.tauSize n + 1 :=
    Nat.le_succ_of_le (explicitABSRWGen_tauSize_ge n)
  have hmul := explicitABSRWGen_ac02_arith m0 hm0_ge
  have hbound : π.proof.symbolSize ≤ 20000000 * (explicitABSRWGen.tauSize n + 1) ^ 2 :=
    Nat.le_trans hsym
      (Nat.le_trans hmul (Nat.mul_le_mul_left 20000000 (Nat.pow_le_pow_left hts_le 2)))
  have hgoal : ∀ (G : MultiOutputCircuit) (_ : G = nwXorCircuit 8 (explicitExpanderMat m0))
      (π0 : AC02BoundedProof (tauCNF (nwXorCircuit 8 (explicitExpanderMat m0)) b) 6),
      π0.proof.symbolSize ≤ 20000000 * (explicitABSRWGen.tauSize n + 1) ^ 2 →
      ∃ π' : AC02BoundedProof (tauCNF G b) 6,
        π'.proof.symbolSize ≤ 20000000 * (explicitABSRWGen.tauSize n + 1) ^ 2 := by
    rintro G rfl π0 h0; exact ⟨π0, h0⟩
  exact hgoal (explicitABSRWGen.circ n) (explicitABSRWGen_circ_eq n) π hbound

/-- **Depth-`6` `AC⁰[2]`-Frege Breaks `explicitABSRWGen` (`¬ HardFor`):**
because `ac02FregeSystem 6` refutes every `τ`-formula of `explicitABSRWGen` in quadratic size,
`explicitABSRWGen` is unconditionally *not* hard for depth-`6` `AC⁰[2]`-Frege. -/
theorem explicitABSRWGen_not_hardFor_ac02Frege :
    ¬ HardFor (ac02FregeSystem 6) explicitABSRWGen :=
  fun h => hardFor_not_polyBoundedOn h explicitABSRWGen_polyBoundedOn_ac02Frege

end PNP.ABSRWGenerator
