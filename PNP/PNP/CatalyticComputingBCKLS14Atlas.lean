/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCKLS14CatalyticSpaceTheorem
import PNP.TreeEvalCatalyticSpace
import PNP.HesseAllenderBarringtonUniformIMUL
import PNP.AllenderKouckyTC0CompositionCore

/-!
# Catalytic Computing after Buhrman–Cleve–Koucký–Loff–Speelman: Atlas

This capstone collects the four pillars of the formalization of Buhrman, Cleve, Koucký, Loff,
and Speelman, *Computing with a full memory: catalytic space* (*STOC 2014*, pp. 857–866,
doi:10.1145/2591796.2591874), and connects them to modules already in the library.

1. **Transparent register algebra** (`PNP.BCKLS14TransparentRegisterCore`): exact reversibility,
   transparent computation, the four-call product identity, and clean restoration.
2. **Layer-by-layer compiler** (`PNP.BCKLS14CatalyticTC1CompilerCore`): three-register formula
   programs of length `< 3 · 4 ^ depth`, the Fermat threshold polynomial, the powering gadget,
   and the compiler for layered threshold circuits with eight calls per layer.
3. **`TC¹` and reachability in catalytic logspace** (`PNP.BCKLS14CatalyticSpaceTheorem`): the
   catalytic register machine, configuration counting, the `TC¹` simulation, and the
   reachability circuit.
4. **Bridges to published modules.**
   * `PNP.TreeEvalCatalyticSpace` (Cook–Mertz catalytic tree evaluation) uses its own register
     language `CatProg` over abstract commutative rings `CatRing`. Every commutative ring gives a
     `CatRing` (`catRingOf`), and every program of this formalization embeds into `CatProg` with
     the same semantics (`runCat_embedProg`). Transparent computations become `CatAddsTo`
     specifications (`computesInto_catAddsTo`), so the three-register compilation of a formula of
     `PNP.BenOrCleveThreeRegisterCore` satisfies the catalytic specification
     `CatComputesAndRestores` used there (`benOrCleve_formula_catComputesAndRestores`).
   * `PNP.HesseAllenderBarringtonUniformIMUL` characterizes uniform `TC⁰` as `FO + MAJ + BIT`
     (`fom_eq_uniform_tc0`); constant-depth layered threshold circuits compile here into programs
     whose length is a polynomial of fixed degree (`tc0_constant_depth_bridge`). The two circuit
     models are juxtaposed; no translation between them is formalized.
   * `PNP.AllenderKouckyTC0CompositionCore` provides the block-power arithmetic behind the
     Allender–Koucký fan-in reduction (`ak_block_power_bound`), which Buhrman et al. cite to use
     polynomially smaller primes; `allenderKoucky_smaller_prime_bridge` records that fan-in at most
     `m` only requires a prime above `m` in the compiler.
-/

namespace PNP.BCKLS14.Atlas

open PNP.BCKLS14
open PNP.BenOrCleveThreeRegister (AlgFormula)
open PNP.TreeEvalCatalyticSpace (CatRing CatProg runCat revCat runCat_rev CatAddsTo
  CatComputesAndRestores catAddsTo_zero_computesAndRestores)

/-! ### 1. Embedding into Cook–Mertz register programs -/

section Embedding

variable {R : Type} [CommRing R] {ι : Type*}

/-- The abstract commutative ring structure of `PNP.TreeEvalCatalyticSpace` carried by a
commutative ring. -/
def catRingOf (R : Type) [CommRing R] : CatRing R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  mul_comm := mul_comm

/-- Embed one instruction, on a fixed input `x`, into the Cook–Mertz register language. -/
def embedInstr {m : ℕ} (x : ι → R) (I : Instr R ι (Fin m)) : CatProg m R :=
  match I with
  | .addConst t c => .addConst t c
  | .addInput t k c => .addConst t (c * x k)
  | .addLin t i hi c => .addReadOnly t c fun σ => σ ⟨i, Ne.symm hi⟩
  | .addMul t i j hi hj c => .addReadOnly t c fun σ => σ ⟨i, Ne.symm hi⟩ * σ ⟨j, Ne.symm hj⟩
  | .addPowMul t i j hi hj e₁ e₂ c =>
      .addReadOnly t c fun σ => σ ⟨i, Ne.symm hi⟩ ^ e₁ * σ ⟨j, Ne.symm hj⟩ ^ e₂

/-- Embed a program, on a fixed input `x`, into the Cook–Mertz register language. -/
def embedProg {m : ℕ} (x : ι → R) : Prog R ι (Fin m) → CatProg m R
  | [] => .nop
  | I :: P => .seq (embedInstr x I) (embedProg x P)

/-- The embedding of one instruction runs as one step. -/
theorem runCat_embedInstr {m : ℕ} (x : ι → R) (I : Instr R ι (Fin m)) (σ : Fin m → R) :
    runCat (catRingOf R) (embedInstr x I) σ = I.step x σ := by
  funext j
  cases I with
  | addConst t c =>
    by_cases hj : j = t
    · subst hj
      simp [embedInstr, runCat, catRingOf, Instr.step, Instr.target, Instr.val]
    · simp [embedInstr, runCat, Instr.step, Instr.target, hj]
  | addInput t k c =>
    by_cases hj : j = t
    · subst hj
      simp [embedInstr, runCat, catRingOf, Instr.step, Instr.target, Instr.val]
    · simp [embedInstr, runCat, Instr.step, Instr.target, hj]
  | addLin t i hi c =>
    by_cases hj : j = t
    · subst hj
      simp [embedInstr, runCat, catRingOf, Instr.step, Instr.target, Instr.val]
    · simp [embedInstr, runCat, Instr.step, Instr.target, hj]
  | addMul t i j' hi hj' c =>
    by_cases hj : j = t
    · subst hj
      simp [embedInstr, runCat, catRingOf, Instr.step, Instr.target, Instr.val, mul_assoc]
    · simp [embedInstr, runCat, Instr.step, Instr.target, hj]
  | addPowMul t i j' hi hj' e₁ e₂ c =>
    by_cases hj : j = t
    · subst hj
      simp [embedInstr, runCat, catRingOf, Instr.step, Instr.target, Instr.val, mul_assoc]
    · simp [embedInstr, runCat, Instr.step, Instr.target, hj]

/-- **Semantic embedding.** Running the embedded program in the Cook–Mertz register language is
running the program. -/
theorem runCat_embedProg {m : ℕ} (x : ι → R) (P : Prog R ι (Fin m)) (σ : Fin m → R) :
    runCat (catRingOf R) (embedProg x P) σ = exec P x σ := by
  induction P generalizing σ with
  | nil => rfl
  | cons I P ih =>
    simp only [embedProg, runCat, exec_cons]
    rw [runCat_embedInstr, ih]

/-- The embedding preserves the number of atomic operations. -/
theorem catProgSize_embedProg {m : ℕ} (x : ι → R) (P : Prog R ι (Fin m)) :
    PNP.TreeEvalCatalyticSpace.catProgSize (embedProg x P) = P.length := by
  induction P with
  | nil => rfl
  | cons I P ih =>
    simp only [embedProg, PNP.TreeEvalCatalyticSpace.catProgSize, ih, List.length_cons]
    cases I <;> simp [embedInstr, PNP.TreeEvalCatalyticSpace.catProgSize] <;> omega

/-- Transparent single-target computations satisfy the `CatAddsTo` specification of
`PNP.TreeEvalCatalyticSpace`. -/
theorem computesInto_catAddsTo {m : ℕ} {P : Prog R ι (Fin m)} {t : Fin m} {f : (ι → R) → R}
    (hP : ComputesInto P t f) (x : ι → R) :
    CatAddsTo (catRingOf R) (embedProg x P) t (f x) := by
  intro σ
  rw [runCat_embedProg, hP x σ]
  funext j
  by_cases hj : j = t
  · subst hj
    simp [catRingOf]
  · simp [hj]

/-- **Ben-Or–Cleve formulas meet Cook–Mertz catalytic specifications.** For every algebraic
formula `F` of `PNP.BenOrCleveThreeRegisterCore` over a commutative ring and every input `x`,
the three-register program of `nc1_to_transparent_prog`, embedded into the register language of
`PNP.TreeEvalCatalyticSpace`, outputs `F.eval x` in register `0` and restores both catalytic
registers to their arbitrary initial contents (`CatComputesAndRestores`). -/
theorem benOrCleve_formula_catComputesAndRestores (F : AlgFormula R ι) (x : ι → R) :
    CatComputesAndRestores (catRingOf R)
      (embedProg (m := 2 + 1) x (compileFormula F 0 1 2 (by decide) (by decide) (by decide)))
      (F.eval x) :=
  catAddsTo_zero_computesAndRestores (catRingOf R)
    (computesInto_catAddsTo (compileFormula_computes F 0 1 2 _ _ _) x)

/-- **Two register languages, one reversibility law.** Reversal restores the register bank both
for Cook–Mertz programs (`runCat_rev`) and for the programs of this formalization
(`exec_inv_exec`). -/
theorem reversibility_bridge {m : ℕ} :
    (∀ (p : CatProg m R) (σ : Fin m → R),
      runCat (catRingOf R) (revCat (catRingOf R) p) (runCat (catRingOf R) p σ) = σ) ∧
    (∀ (P : Prog R ι (Fin m)) (x : ι → R) (σ : Fin m → R), exec (Prog.inv P) x (exec P x σ) = σ) :=
  ⟨runCat_rev (catRingOf R), fun P x σ => exec_inv_exec P x σ⟩

end Embedding

/-! ### 2. Uniform `TC⁰` and the Allender–Koucký fan-in reduction -/

/-- **Constant depth gives fixed-degree polynomial length.** Uniform `TC⁰` is `FO + MAJ + BIT`
(`fom_eq_uniform_tc0`, from `PNP.HesseAllenderBarringtonUniformIMUL`), and a layered threshold
circuit of constant depth `d` compiles into a transparent program of length at most
`8 ^ d · (n + 16 · d · W · p²)`. -/
theorem tc0_constant_depth_bridge :
    (∀ L : PNP.OracleCircuit.Word → Bool, PNP.HesseAllenderBarringtonUniformIMUL.InFOM L ↔
      PNP.HesseAllenderBarringtonUniformIMUL.FOMUniformTC0 L) ∧
    (∀ (p : ℕ) [Fact p.Prime] (C : LayeredTC) (W : ℕ), C.WidthLE W → C.FaninLT p →
      (compileTC p C).length ≤ 8 ^ C.depth * (C.inputs + C.depth * (16 * (W * p ^ 2)))) :=
  ⟨PNP.HesseAllenderBarringtonUniformIMUL.fom_eq_uniform_tc0,
    fun _ hp C _ hW hfan => length_compileTC_le hp.out.one_lt.le C hW hfan⟩

/-- **Smaller primes after fan-in reduction.** The Allender–Koucký block-power bound
(`ak_block_power_bound`) writes `N ≤ m ^ k` with `m` the ceiling `k`-th root of `N`; a circuit
whose fan-ins are at most `m` only needs a prime `p > m` for the compiler to be correct. -/
theorem allenderKoucky_smaller_prime_bridge {c t N : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hN : 1 ≤ N)
    (p : ℕ) [Fact p.Prime] (C : LayeredTC)
    (hfan : ∀ layer ∈ C.layers, ∀ g ∈ layer, g.fanin ≤
      PNP.AllenderKouckyTC0Amplification.natCeilRoot (c * t) N)
    (hp : PNP.AllenderKouckyTC0Amplification.natCeilRoot (c * t) N < p) :
    N ≤ PNP.AllenderKouckyTC0Amplification.natCeilRoot (c * t) N ^ (c * t) ∧
    ∀ b : ℕ → Bool, Translates (compileTC p C) (fun i => encB (b i))
      (outVec C.depth fun g => encB (C.eval b g)) := by
  refine ⟨(PNP.AllenderKouckyTC0Amplification.ak_block_power_bound hc ht hN).2.1, fun b => ?_⟩
  exact compileTC_correct C (fun layer hl g hg => lt_of_le_of_lt (hfan layer hl g hg) hp) b

/-! ### 3. The four pillars -/

/-- **Four-pillar atlas.**
1. Every program is exactly reversible on every register state, and the four-call product
   identity holds over every ring.
2. Every layered threshold circuit with fan-in below a prime `p` compiles into a transparent
   program over `ZMod p` that writes its outputs and restores all other registers.
3. The catalytic register machine computes every output bit of such a circuit while restoring
   an arbitrary catalytic tape, and catalytic machines with `s` clean and `c` catalytic bits run
   in fewer than `2 ^ (s + c)` steps.
4. Three-register formula programs satisfy the Cook–Mertz catalytic specification. -/
theorem bckls14_four_pillar_atlas :
    (∀ (R ι ρ : Type) [Ring R] [DecidableEq ρ] (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R),
      exec (Prog.inv P) x (exec P x τ) = τ) ∧
    (∀ (R ι ρ : Type) [Ring R] [DecidableEq ρ] (PA PB : Prog R ι ρ) (t a b : ρ) (hta : t ≠ a)
      (htb : t ≠ b), a ≠ b → ∀ (c : R) (A B : (ι → R) → R), ComputesInto PA a A →
        ComputesInto PB b B →
          ComputesInto (compress PA PB t a b hta htb c) t fun x => c * A x * B x) ∧
    (∀ (p : ℕ) [Fact p.Prime] (C : LayeredTC), C.FaninLT p → ∀ b : ℕ → Bool,
      Translates (compileTC p C) (fun i => encB (b i)) (outVec C.depth fun g => encB (C.eval b g))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (C : LayeredTC) (W : ℕ), C.WidthLE W → C.FaninLT p →
      ∀ (g : ℕ) (b : ℕ → Bool) (τ : Reg → ZMod p),
        (catStep (compileTC p C) (C.depth, g, Role.out) (fun i => encB (b i)))^[
            2 * (compileTC p C).length + 2] ⟨0, 0, τ⟩ =
          ⟨2 * (compileTC p C).length + 2, encB (C.eval b g), τ⟩) ∧
    (∀ (s c : ℕ) (Inp : Type) (M : CatMachine s c Inp) (L : Inp → Prop), M.Absorbing →
      M.Decides L → ∀ x τ, ∃ k < 2 ^ (s + c), M.halted (M.run x τ k).1 ∧
        (M.run x τ k).2 = τ ∧ (M.accept (M.run x τ k).1 ↔ L x)) ∧
    (∀ (R ι : Type) [CommRing R] (F : AlgFormula R ι) (x : ι → R),
      CatComputesAndRestores (catRingOf R)
        (embedProg (m := 2 + 1) x (compileFormula F 0 1 2 (by decide) (by decide) (by decide)))
        (F.eval x)) :=
  ⟨fun _ _ _ _ _ P x τ => exec_inv_exec P x τ,
    fun _ _ _ _ _ _ _ _ _ _ hta htb hab c _ _ hA hB => transparent_mul_compress hta htb hab c hA hB,
    fun _ _ C hfan b => compileTC_correct C hfan b,
    fun _ _ C _ hW hfan g b τ => (bckls14_tc1_subset_cl C hW hfan g).1 b τ,
    fun _ _ _ M _ hM hdec x τ => M.time_bound hM hdec x τ,
    fun _ _ _ F x => benOrCleve_formula_catComputesAndRestores F x⟩

end PNP.BCKLS14.Atlas
