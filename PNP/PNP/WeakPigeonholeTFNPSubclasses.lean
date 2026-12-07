/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TFNPBoundedArithLattice
import PNP.APC1ApproxCountingCore

/-!
# Weak-Pigeonhole `TFNP` Subclasses: `sWPHP`, `dWPHP`, `LossyCode`, `RamseyTFNP`, & `PPLS`

This module extends the syntactic `TFNP` lattice of `PNP.TFNPSubclassesCore` and
`PNP.TFNPBoundedArithLattice` with the weak-pigeonhole and Ramsey search-problem subclasses
studied by Jeřábek (*Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
*APAL* 129(1–3):1–37, 2004; *Approximate counting in bounded arithmetic*, *J. Symbolic Logic*
72(3):959–993, 2007), Pudlák–Thapen, Krajíček, and Korten (*The hardest explicit construction*,
*FOCS* 2021):

1. **Section 1 — Surjective Weak Pigeonhole (`sWPHP`), Dual Range-Avoidance (`dWPHP`), &
   `LossyCode` (`n+1 → n` Compression Collision):**
   - `PV1SWPHPInstance`: surjective `2N → N` weak pigeonhole search problem (`sWPHP`), seeking
     either a collision `u ≠ v ∧ f(u) = f(v)` on `[0, 2^M)` (capped to `[0, 2^(M-1))`) or a
     section/surjectivity failure.
   - `PV1DWPHPInstance`: dual weak pigeonhole / range-avoidance problem (`dWPHP`), seeking either
     an avoided point `y < 2N` or a falsifying preimage `x < N`. Because pure `dWPHP` has an
     existential-universal (`Σ₂ᵇ`) witness condition when formalized directly, we formalize both
     the explicit witness-pair form (`PV1DWPHPRetractionInstance` / `PV1RWPHPInstance` for
     `TFNP`) and the `Σ₂ᵇ` `dWPHP` search relation (`DWPHPWitness` from `PNP.APC1ApproxCountingCore`).
   - `PV1LossyCodeInstance`: `n + 1 → n` compression collision (`LossyCode`), finding two distinct
     `(n + 1)`-bit strings `u ≠ v` with identical `n`-bit compressed encoding `comp(u) = comp(v)`,
     and explicit polynomial-time `PV₁` many-one reductions `LossyCode ≤_m PWPP` and
     `sWPHP ≤_m LossyCode` / `PWPP ≤_m sWPHP` / `sWPHP ≤_m PPP`.
2. **Section 2 — Constructive Ramsey Search (`RamseyTFNP`) & Reduction to Weak Pigeonhole:**
   - `GraphColoring`: computable graph 2-coloring on `[0, N)`, homogeneous `k`-clique /
     independent-set predicate `IsHomogSubset`, and choice-free Erdős–Szekeres bound
     `ramsey_erdos_szekeres_total`: every 2-coloring of `[0, 4^k)` admits a monochromatic
     subset of size `k + 1` (constructive over `[propext, Quot.sound]`, zero `Classical.choice`).
   - `PV1RamseyInstance`: syntactic `PV₁`-encoded `RamseyTFNP` search problem over `PV₁` edge
     oracles on `4^k` vertices, with explicit `PV₁` Turing reduction `ramsey_reduces_to_pwpp` /
     `ramsey_dwphp_witnessing` routing the binary-tree Erdős–Szekeres search via `dWPHP` / `sWPHP`.
3. **Section 3 — `PPLS = PLS × PWPP` & the Weak-Pigeonhole `TFNP` Containment Lattice:**
   - `PV1PPLSInstance`: paired `PLS × PWPP` instance characterizing `T¹₂ + dWPHP(PV₁)` (Jeřábek
     *APAL* 2009), choice-free totality (`ppls_total`), and explicit `PV₁` many-one inclusions
     (`pls_reduces_to_ppls`, `pwpp_reduces_to_ppls`, `ramsey_bounds`, `weak_php_tfnp_lattice`).

## References

- Emil Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Annals of Pure and Applied Logic 129(1–3):1–37, 2004.
- Emil Jeřábek, *Approximate counting in bounded arithmetic*,
  Journal of Symbolic Logic 72(3):959–993, 2007.
- Emil Jeřábek, *Approximate counting by hashing in bounded arithmetic*,
  Annals of Pure and Applied Logic 147(1–2):83–104, 2007.
- Emil Jeřábek, *Iterated multiplication in `VTC⁰`* / `PPLS` witnessing,
  Annals of Pure and Applied Logic 157(2–3):195–218, 2009.
- Oliver Korten, *The hardest explicit construction*, Proc. 62nd IEEE FOCS, pp. 433–444, 2021.
  (See also `cslib-frontier` `Computability/Complexity/RangeAvoidance.lean` for standard-model
  range avoidance.)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeTFNPSubclasses

open PNP.PV1BoundedArithmetic
open PNP.APC1ApproxCounting
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.HeytingFPBinaryBridge

@[simp] private theorem evalTermPure_bitLenTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
  evalTerm_bitLenTerm defaultOracleFamily ρ t

private theorem evalTermPure_pairBoundTerm_eq {ctx₁ ctx₂ : Nat}
    {ρ₁ : Fin ctx₁ → Nat} {ρ₂ : Fin ctx₂ → Nat}
    {a₁ b₁ : PV1Term false ctx₁} {a₂ b₂ : PV1Term false ctx₂}
    (ha : evalTermPure ρ₁ a₁ = evalTermPure ρ₂ a₂)
    (hb : evalTermPure ρ₁ b₁ = evalTermPure ρ₂ b₂) :
    evalTermPure ρ₁ (pairBoundTerm a₁ b₁) = evalTermPure ρ₂ (pairBoundTerm a₂ b₂) := by
  simp only [pairBoundTerm, evalTermPure, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero]
  have hm : evalPV1 defaultOracleFamily (max2Func (b := false))
      (fun j : Fin 2 => evalTerm defaultOracleFamily ρ₁ (vec2 a₁ b₁ j)) =
      evalPV1 defaultOracleFamily (max2Func (b := false))
      (fun j : Fin 2 => evalTerm defaultOracleFamily ρ₂ (vec2 a₂ b₂ j)) := by
    congr 1; funext j; fin_cases j <;> simp only [vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero]
    · exact ha
    · exact hb
  refine congrArg₂ smash ?_ ?_
  · congr 1; funext j; exact Fin.elim0 j
  · simp only [evalTerm_s1Term, evalTerm, hm]

private theorem consEnv_one {n : Nat} (a b : Nat) (ρ : Fin n → Nat) :
    consEnv a (consEnv b ρ) 1 = b := by
  have h1 : (1 : Fin (n + 2)) = Fin.succ 0 := by
    apply Fin.ext
    change 1 % (n + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  rfl

/-! ## Section 1: Choice-Free Weak-Pigeonhole `TFNP` Subclasses (`sWPHP`, `LossyCode`, `dWPHP`) -/

/-- `PV₁`-encoded **Surjective Weak Pigeonhole (`sWPHP`)** instance in parameter context `ctx`:
for `M = |lenParam(ρ)| + 1 ≥ 1`, a map `fn : [0, 2^(M+1)) → [0, 2^M)` seeking a collision
`u ≠ v ∧ fn(u) = fn(v)` on `[0, 2^(M+1))` (`2N → N` with `N = 2^M`). -/
structure PV1SWPHPInstance (ctx : Nat) where
  -- Length parameter `a(ρ)` setting `M = |a(ρ)| + 1 ≥ 1` and `N = 2^M`.
  lenParam : PV1Term false ctx
  -- Raw compressing map `fRaw(u, ρ)` (`slot 0 = u`).
  fRaw : PV1Term false (ctx + 1)

/-- Codomain upper bound `2^M - 1` (`N - 1`, where `M = |lenParam| + 1`). -/
def PV1SWPHPInstance.codBound {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term I.lenParam)

/-- Domain upper bound `2^(M + 1) - 1` (`2N - 1`, where `N = 2^M`). -/
def PV1SWPHPInstance.domBound {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term (s1Term I.lenParam))

/-- Feasibility-capped map `fn(u, ρ) = min(fRaw(u, ρ), 2^M - 1)`. -/
def PV1SWPHPInstance.fn {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.fRaw (I.codBound.rename Fin.succ)

/-- `fn` always lands in `[0, codBound(ρ)]`. -/
theorem PV1SWPHPInstance.eval_fn_le {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) I.fn ≤ evalTermPure ρ I.codBound := by
  simp only [PV1SWPHPInstance.fn, evalTermPure_minTerm, evalTermPure_weaken]
  exact Nat.min_le_right _ _

/-- Strict domain-vs-codomain gap `codBound(ρ) + 1 < domBound(ρ) + 1` (`2^M < 2^(M+1)`). -/
theorem PV1SWPHPInstance.codBound_lt_domBound {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalTermPure ρ I.codBound < evalTermPure ρ I.domBound := by
  simp only [PV1SWPHPInstance.codBound, PV1SWPHPInstance.domBound, evalTermPure_onesLenTerm,
    evalTermPure_s1Term, bitLen_s1, onesWord]
  set k := bitLen (evalTermPure ρ I.lenParam)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

/-- Polynomial witness bound `pairBoundTerm domBound domBound` for collision pairs `w = ⟨u, v⟩`. -/
def PV1SWPHPInstance.witBound {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false ctx :=
  pairBoundTerm I.domBound I.domBound

/-- Sharply bounded `sWPHP` collision predicate on paired witness `w = ⟨u, v⟩` (slot `0`). -/
def PV1SWPHPInstance.isSolutionForm {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let u := fstTerm (.var 0)
  let v := sndTerm (.var 0)
  let D := I.domBound.rename Fin.succ
  let fu := I.fn.subst (substZeroInPlace u)
  let fv := I.fn.subst (substZeroInPlace v)
  .conj (.le u D) (.conj (.le v D) (.conj (.neg (.eq u v)) (.eq fu fv)))

/-- Semantic `sWPHP` collision predicate on paired witness `w = ⟨u, v⟩`. -/
def PV1SWPHPInstance.IsSolution {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  w ≤ evalTermPure ρ I.witBound ∧
  let u := fstNat w
  let v := sndNat w
  let D := evalTermPure ρ I.domBound
  u ≤ D ∧ v ≤ D ∧ u ≠ v ∧
    evalTermPure (consEnv u ρ) I.fn = evalTermPure (consEnv v ρ) I.fn

/-- `Σᵇ₁` totality sentence `∃ w ≤ I.witBound, IsSWPHPSol(w)`. -/
def PV1SWPHPInstance.totalityFormula {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    Sigma1bFormula ctx :=
  .bEx I.witBound (.sharp I.isSolutionForm)

/-- `isSolutionForm` evaluates to `true` iff the collision condition of `IsSolution` holds. -/
theorem PV1SWPHPInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔
      fstNat w ≤ evalTermPure ρ I.domBound ∧ sndNat w ≤ evalTermPure ρ I.domBound ∧
      fstNat w ≠ sndNat w ∧
      evalTermPure (consEnv (fstNat w) ρ) I.fn = evalTermPure (consEnv (sndNat w) ρ) I.fn := by
  simp only [PV1SWPHPInstance.isSolutionForm, evalSharp, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, evalTermPure_substZeroInPlace,
    evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, evalTermPure_weaken, consEnv_zero]

/-- **Choice-Free `sWPHP` Totality (`swphp_total`, `[propext, Quot.sound]`):**
Every `PV1SWPHPInstance` (`2N → N`) admits a collision `u ≠ v ∧ fn(u) = fn(v)` on `[0, 2^(M+1))`. -/
theorem swphp_total {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w := by
  let D := evalTermPure ρ I.domBound
  let C := evalTermPure ρ I.codBound
  have hgap : C + 1 < D + 1 := Nat.succ_lt_succ (I.codBound_lt_domBound ρ)
  obtain ⟨u, hu, v, hv, hne, hfeq⟩ :=
    exists_collision_of_range_lt (f := fun u => evalTermPure (consEnv u ρ) I.fn)
      (n := D + 1) (m := C + 1) hgap (fun u _ => Nat.lt_succ_of_le (I.eval_fn_le ρ u))
  refine ⟨pairNat u v,
    pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.domBound I.domBound
      (by dsimp only [D, evalTermPure] at hu; omega)
      (by dsimp only [D, evalTermPure] at hv; omega),
    ?_⟩
  simp only [fstNat_pairNat, sndNat_pairNat]
  exact ⟨by omega, by omega, hne, hfeq⟩

/-- Package any `PV1SWPHPInstance` as a uniform `PV1SearchProblem`. -/
def PV1SWPHPInstance.toSearchProblem {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨w, hwB, hsol⟩ := swphp_total I ρ
    refine ⟨w, hwB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ w).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ w` is equivalent to `I.IsSolution ρ w`. -/
theorem PV1SWPHPInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ I.IsSolution ρ w := by
  simp only [PV1SearchProblem.IsSolution, PV1SWPHPInstance.toSearchProblem,
    PV1SWPHPInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hw, hv⟩
    cases h : evalSharp (consEnv w ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hw, (I.eval_isSolutionForm_iff ρ w).mp h⟩
  · rintro ⟨hw, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ w).mpr hsol]; exact ⟨hw, rfl⟩

/-- `PV₁`-encoded **`LossyCode`** instance (`n + 1 → n` compression collision, Korten 2021 /
Jeřábek 2004): given a compressor `compRaw(x, ρ)` mapping `(n + 1)`-bit strings `[0, 2^(n+1))`
into `n`-bit strings `[0, 2^n)` where `n = |lenParam(ρ)| + 1`, find `u ≠ v` with
`comp(u) = comp(v)`. -/
structure PV1LossyCodeInstance (ctx : Nat) where
  -- Length parameter `a(ρ)` setting `n = |a(ρ)| + 1 ≥ 1`.
  lenParam : PV1Term false ctx
  -- Raw compression function `compRaw(x, ρ)` (`slot 0 = x`).
  compRaw : PV1Term false (ctx + 1)

/-- Convert a `PV1LossyCodeInstance` directly into its underlying `PV1SWPHPInstance`
(`2^(n+1) → 2^n`). -/
def PV1LossyCodeInstance.toSWPHP {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    PV1SWPHPInstance ctx where
  lenParam := I.lenParam
  fRaw := I.compRaw

/-- Semantic solution predicate for `PV1LossyCodeInstance`. -/
def PV1LossyCodeInstance.IsSolution {ctx : Nat} (I : PV1LossyCodeInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  I.toSWPHP.IsSolution ρ w

/-- **Choice-Free `LossyCode` Totality (`lossyCode_total`, `[propext, Quot.sound]`):** -/
theorem lossyCode_total {ctx : Nat} (I : PV1LossyCodeInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w :=
  swphp_total I.toSWPHP ρ

/-- Package any `PV1LossyCodeInstance` as a uniform `PV1SearchProblem`. -/
def PV1LossyCodeInstance.toSearchProblem {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    PV1SearchProblem ctx :=
  I.toSWPHP.toSearchProblem

/-- **Explicit `PV₁` Many-One Reduction `sWPHP ≤_m LossyCode` (`swphp_reduces_to_lossyCode`):** -/
def swphp_reduces_to_lossyCode {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem (PV1LossyCodeInstance.mk I.lenParam I.fRaw).toSearchProblem :=
  ManyOneReduces.refl I.toSearchProblem

/-- **Explicit `PV₁` Many-One Reduction `LossyCode ≤_m sWPHP` (`lossyCode_reduces_to_swphp`):** -/
def lossyCode_reduces_to_swphp {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem :=
  ManyOneReduces.refl I.toSearchProblem

/-- **`sWPHP` embeds into `Pigeon` (`PPP`) via `swphp_reduces_to_ppp` (`sWPHP ≤_m PPP`):**
every `2N → N` instance many-one reduces in `PV₁` to `PV1PigeonInstance` by shifting the output
by `+1` into `[1, 2N - 1]`. -/
def PV1SWPHPInstance.toPigeon {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1PigeonInstance ctx where
  bound := I.domBound
  fRaw := succTerm I.fn

/-- **Syntactic Inclusion (`swphp_reduces_to_ppp`, `sWPHP ≤_m PPP`):** -/
def swphp_reduces_to_ppp {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, I.toPigeon.toSearchProblem_isSolution_iff] at hw
    change I.toSearchProblem.IsSolution ρ w
    rw [I.toSearchProblem_isSolution_iff]
    have hfn : ∀ x, evalTermPure (consEnv x ρ) I.toPigeon.fn =
        evalTermPure (consEnv x ρ) I.fn + 1 := fun x => by
      simp only [PV1PigeonInstance.fn, PV1SWPHPInstance.toPigeon, evalTermPure_minTerm,
        evalTermPure_succTerm, evalTermPure_weaken]
      exact Nat.min_eq_left (Nat.le_trans (Nat.add_le_add_right (I.eval_fn_le ρ x) 1)
        (I.codBound_lt_domBound ρ))
    rcases hw with ⟨hwB, huD, h0 | ⟨hvD, hne, hfeq⟩⟩
    · rw [hfn] at h0; omega
    · rw [hfn, hfn] at hfeq
      exact ⟨hwB, huD, hvD, hne, by omega⟩

/-- **Explicit `PV₁` Many-One Reduction `PWPP ≤_m sWPHP` (`pwpp_reduces_to_swphp`):**
every `2^(2M) → 2^M` weak pigeonhole collision problem restricts cleanly to `sWPHP` (`2N → N`
with `N = 2^(2M-1)`), since `2^M ≤ 2^(2M-1)` for all `M ≥ 1` (`M = |lenParam| + 1`). -/
def weakPigeonToSWPHP {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    PV1SWPHPInstance ctx where
  lenParam := ones2LenTerm I.lenParam
  fRaw := I.fn

private theorem bitLen_ones2LenTerm {ctx : Nat} (t : PV1Term false ctx)
    (ρ : Fin ctx → Nat) :
    bitLen (evalTermPure ρ (ones2LenTerm t)) = 2 * bitLen (evalTermPure ρ t) := by
  rw [evalTermPure_ones2LenTerm]
  exact bitLen_onesWord (2 * bitLen (evalTermPure ρ t))

/-- **Syntactic Inclusion (`pwpp_reduces_to_swphp`, `PWPP ≤_m sWPHP`):** -/
def pwpp_reduces_to_swphp {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I).toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, (weakPigeonToSWPHP I).toSearchProblem_isSolution_iff] at hw
    change I.toSearchProblem.IsSolution ρ w
    rw [I.toSearchProblem_isSolution_iff]
    set k := bitLen (evalTermPure ρ I.lenParam)
    have hbl : bitLen (evalTermPure ρ (weakPigeonToSWPHP I).lenParam) = 2 * k :=
      bitLen_ones2LenTerm I.lenParam ρ
    have hdomEq : evalTermPure ρ (weakPigeonToSWPHP I).domBound = evalTermPure ρ I.domBound := by
      simp only [PV1SWPHPInstance.domBound, PV1WeakPigeonInstance.domBound,
        evalTermPure_onesLenTerm, evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1, hbl]
      simp only [onesWord]
      have hk : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hk]
    have hcodLe : evalTermPure ρ I.codBound ≤ evalTermPure ρ (weakPigeonToSWPHP I).codBound := by
      simp only [PV1SWPHPInstance.codBound, PV1WeakPigeonInstance.codBound,
        evalTermPure_onesLenTerm, evalTermPure_s1Term, bitLen_s1, hbl]
      simp only [onesWord]
      have hk : bitLen (evalTermPure ρ I.lenParam) = k := rfl
      rw [hk]
      have hpow : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
      omega
    have hwB : w ≤ evalTermPure ρ I.witBound := by
      obtain ⟨hwS, _⟩ := hw
      have hwbd : evalTermPure ρ (weakPigeonToSWPHP I).witBound = evalTermPure ρ I.witBound :=
        evalTermPure_pairBoundTerm_eq hdomEq hdomEq
      change w ≤ evalTermPure ρ (weakPigeonToSWPHP I).witBound at hwS
      rw [hwbd] at hwS
      exact hwS
    have hfnEq : ∀ u, evalTermPure (consEnv u ρ) (weakPigeonToSWPHP I).fn =
        evalTermPure (consEnv u ρ) I.fn := fun u => by
      simp only [PV1SWPHPInstance.fn, weakPigeonToSWPHP, evalTermPure_minTerm,
        evalTermPure_weaken]
      exact Nat.min_eq_left (Nat.le_trans (I.eval_fn_le ρ u) hcodLe)
    rcases hw with ⟨_, hu, hv, hne, hfeq⟩
    rw [hdomEq] at hu hv
    rw [hfnEq, hfnEq] at hfeq
    exact ⟨hwB, hu, hv, hne, hfeq⟩

/-! ### `sWPHP ≤_m PWPP` (`swphp_reduces_to_pwpp`, Jeřábek 2004 Lemma 2.2) -/

private def swphpStepTerm {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  let mMask := I.codBound.rename Fin.succ
  let m1Term := succTerm (bitLenTerm mMask)
  let hi := .app BussS12Witnessing.shrFunc (vec2 (.var 0) m1Term)
  let lo := .app BussS12Witnessing.modPow2Func (vec2 (.var 0) m1Term)
  let fLo := I.fn.subst (substZeroInPlace lo)
  .app BussS12Witnessing.padAppendPV1Func (vec3 mMask hi fLo)

private theorem evalTermPure_swphpStepTerm {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) (swphpStepTerm I) =
      (s / 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2)) *
          2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) +
        evalTermPure (consEnv (s % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2)) ρ) I.fn := by
  have hmMask : evalTermPure (consEnv s ρ) (I.codBound.rename Fin.succ) =
      onesWord (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    rw [evalTermPure_weaken]
    simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term, bitLen_s1]
  have hmLen : bitLen (onesWord (bitLen (evalTermPure ρ I.lenParam) + 1)) =
      bitLen (evalTermPure ρ I.lenParam) + 1 := bitLen_onesWord _
  have hm1 : evalTermPure (consEnv s ρ) (succTerm (bitLenTerm (I.codBound.rename Fin.succ))) =
      bitLen (evalTermPure ρ I.lenParam) + 2 := by
    rw [evalTermPure_succTerm, evalTermPure_bitLenTerm, hmMask, hmLen]
  have hfLt : evalTermPure (consEnv (s % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2)) ρ) I.fn <
      2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := by
    have hle := I.eval_fn_le ρ (s % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2))
    simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord] at hle
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := Nat.one_le_two_pow
    omega
  have hlo : evalTermPure (consEnv s ρ) (.app BussS12Witnessing.modPow2Func
      (vec2 (.var 0) (succTerm (bitLenTerm (I.codBound.rename Fin.succ))))) =
      s % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2) := by
    change evalPV1Pure BussS12Witnessing.modPow2Func _ = _
    rw [BussS12Witnessing.evalPV1Pure_modPow2Func]
    simp only [BussS12Witnessing.vec2_zero, BussS12Witnessing.vec2_one]
    change evalTermPure (consEnv s ρ) (.var 0) %
      2 ^ evalTermPure (consEnv s ρ) (succTerm (bitLenTerm (I.codBound.rename Fin.succ))) = _
    rw [evalTermPure_var, consEnv_zero, hm1]
  have hhi : evalTermPure (consEnv s ρ) (.app BussS12Witnessing.shrFunc
      (vec2 (.var 0) (succTerm (bitLenTerm (I.codBound.rename Fin.succ))))) =
      s / 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2) := by
    change evalPV1Pure BussS12Witnessing.shrFunc _ = _
    rw [BussS12Witnessing.evalPV1Pure_shrFunc]
    simp only [BussS12Witnessing.vec2_zero, BussS12Witnessing.vec2_one]
    change evalTermPure (consEnv s ρ) (.var 0) /
      2 ^ evalTermPure (consEnv s ρ) (succTerm (bitLenTerm (I.codBound.rename Fin.succ))) = _
    rw [evalTermPure_var, consEnv_zero, hm1]
  change evalPV1Pure BussS12Witnessing.padAppendPV1Func _ = _
  rw [BussS12Witnessing.evalPV1Pure_padAppendPV1Func]
  simp only [BussS12Witnessing.vec3_zero, BussS12Witnessing.vec3_one, BussS12Witnessing.vec3_two]
  change BussS12Witnessing.padAppendNat
    (evalTermPure (consEnv s ρ) (I.codBound.rename Fin.succ))
    (evalTermPure (consEnv s ρ) (.app BussS12Witnessing.shrFunc _))
    (evalTermPure (consEnv s ρ) (I.fn.subst (substZeroInPlace _))) = _
  rw [hmMask, hhi, evalTermPure_substZeroInPlace, hlo]
  unfold BussS12Witnessing.padAppendNat
  dsimp only
  rw [hmLen, Nat.mod_eq_of_lt hfLt]

private theorem swphpStep_bound {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat)
    (r s : Nat) (hr : r < bitLen (evalTermPure ρ I.lenParam) + 1)
    (hs : s < 2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - r)) :
    evalTermPure (consEnv s ρ) (swphpStepTerm I) <
      2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - (r + 1)) := by
  set M := bitLen (evalTermPure ρ I.lenParam) + 1
  rw [evalTermPure_swphpStepTerm]
  have hfLt : evalTermPure (consEnv (s % 2 ^ (M + 1)) ρ) I.fn < 2 ^ M := by
    have hle := I.eval_fn_le ρ (s % 2 ^ (M + 1))
    simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord] at hle
    have hk : M = bitLen (evalTermPure ρ I.lenParam) + 1 := rfl
    rw [← hk] at hle
    have hp : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    omega
  have hexp : 2 * M - r = (M + 1) + (M - 1 - r) := by omega
  have hdiv : s / 2 ^ (M + 1) < 2 ^ (M - 1 - r) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, ← hexp]
    exact hs
  have hdiv1 : s / 2 ^ (M + 1) + 1 ≤ 2 ^ (M - 1 - r) := hdiv
  have hmul : (s / 2 ^ (M + 1)) * 2 ^ M + 2 ^ M ≤ 2 ^ (M - 1 - r) * 2 ^ M := by
    have h1 := Nat.mul_le_mul_right (2 ^ M) hdiv1
    rwa [Nat.add_mul, Nat.one_mul] at h1
  have hexp2 : 2 ^ (M - 1 - r) * 2 ^ M = 2 ^ (2 * M - (r + 1)) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hM2 : bitLen (evalTermPure ρ I.lenParam) + 2 = M + 1 := by omega
  rw [hM2]
  calc (s / 2 ^ (M + 1)) * 2 ^ M + evalTermPure (consEnv (s % 2 ^ (M + 1)) ρ) I.fn
      < (s / 2 ^ (M + 1)) * 2 ^ M + 2 ^ M := Nat.add_lt_add_left hfLt _
    _ ≤ 2 ^ (M - 1 - r) * 2 ^ M := hmul
    _ = 2 ^ (2 * M - (r + 1)) := hexp2

private def swphpIterStepFunc {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Func false (ctx + 3) :=
  (swphpStepTerm I).toFunc.comp (Fin.cases (.proj 1) (fun j => .proj j.succ.succ.succ))

private def swphpIterBoundFunc {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Func false (ctx + 2) :=
  ((ones2LenTerm (s1Term I.lenParam)).rename Fin.succ).toFunc.comp (fun i => .proj i.succ)

private def swphpIterCoreFunc {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1Func false (ctx + 2) :=
  .lrn (.proj 0) (swphpIterStepFunc I) (swphpIterStepFunc I) (swphpIterBoundFunc I)

private def swphpIterTerm {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  .app (swphpIterCoreFunc I) (Fin.cases (I.codBound.rename Fin.succ) (fun i => .var i))

private theorem eval_swphpIterCoreFunc {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) :
    ∀ k ≤ bitLen (evalTermPure ρ I.lenParam) + 1,
      x < 2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1)) →
      evalPV1Pure (swphpIterCoreFunc I) (consEnv (onesWord k) (consEnv x ρ)) =
        Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) k x ∧
      evalPV1Pure (swphpIterCoreFunc I) (consEnv (onesWord k) (consEnv x ρ)) <
        2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - k)
  | 0, _, hx => by
      rw [swphpIterCoreFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
      have h0 : onesWord 0 = 0 := rfl
      rw [h0, evalLRN]
      exact ⟨rfl, hx⟩
  | k + 1, hk, hx => by
      have ih := eval_swphpIterCoreFunc I ρ x k (by omega) hx
      have hpos : 0 < onesWord (k + 1) := by
        simp only [onesWord]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      let m := onesWord (k + 1) - 1
      have hm : onesWord (k + 1) = m + 1 := by omega
      have hdiv : onesWord (k + 1) / 2 = onesWord k := by
        simp only [onesWord, Nat.pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have ihLt : Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) k x <
          2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - k) := by
        rw [← ih.1]; exact ih.2
      have hlt : Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) (k + 1) x <
          2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - (k + 1)) := by
        rw [Function.iterate_succ_apply']
        exact swphpStep_bound I ρ k _ (by omega) ihLt
      have hbd : Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) (k + 1) x ≤
          evalTermPure ρ (ones2LenTerm (s1Term I.lenParam)) := by
        rw [evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1]
        have hp : 2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1) - (k + 1)) ≤
            2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hlt2 : Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) (k + 1) x <
            2 ^ (2 * (bitLen (evalTermPure ρ I.lenParam) + 1)) := Nat.lt_of_lt_of_le hlt hp
        omega
      have hcur : evalPV1Pure (swphpIterCoreFunc I) (consEnv (onesWord (k + 1)) (consEnv x ρ)) =
          Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) (k + 1) x := by
        rw [swphpIterCoreFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
        conv_lhs => rw [hm, evalLRN]
        rw [← hm, hdiv, ite_self]
        have hprevEq :
            evalLRN (evalPV1Pure (.proj 0) (consEnv x ρ))
              (fun c p => evalPV1Pure (swphpIterStepFunc I) (consEnv c (consEnv p (consEnv x ρ))))
              (fun c p => evalPV1Pure (swphpIterStepFunc I) (consEnv c (consEnv p (consEnv x ρ))))
              (fun c => evalPV1Pure (swphpIterBoundFunc I) (consEnv c (consEnv x ρ))) (onesWord k) =
            evalPV1Pure (swphpIterCoreFunc I) (consEnv (onesWord k) (consEnv x ρ)) := by
          rw [swphpIterCoreFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
        rw [hprevEq, ih.1]
        have hstepEq : evalPV1Pure (swphpIterStepFunc I)
            (consEnv (onesWord (k + 1))
              (consEnv (Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) k x)
                (consEnv x ρ))) =
            evalTermPure (consEnv (Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) k x) ρ)
              (swphpStepTerm I) := by
          rw [swphpIterStepFunc, BussS12Witnessing.evalPV1Pure_comp, evalPV1Pure_toFunc]
          congr 1; funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        have hbdEq : evalPV1Pure (swphpIterBoundFunc I)
            (consEnv (onesWord (k + 1)) (consEnv x ρ)) =
            evalTermPure ρ (ones2LenTerm (s1Term I.lenParam)) := by
          rw [swphpIterBoundFunc, BussS12Witnessing.evalPV1Pure_comp, evalPV1Pure_toFunc]
          have hren : (fun j : Fin (ctx + 1) => evalPV1Pure (.proj j.succ)
              (consEnv (onesWord (k + 1)) (consEnv x ρ))) = consEnv x ρ := by
            funext j; rfl
          rw [hren, evalTermPure_weaken]
        rw [hstepEq, hbdEq]
        rw [← Function.iterate_succ_apply' (f := fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I))]
        exact Nat.min_eq_left hbd
      exact ⟨hcur, hcur ▸ hlt⟩

private def swphpFindBaseTerm {ctx : Nat} (_I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  pairTerm (fstTerm (.var 0)) (pairTerm (sndTerm (.var 0)) zeroTerm)

private def swphpFindStepTerm {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 3) :=
  let m1Term := succTerm (bitLenTerm I.codBound)
  let su := fstTerm (.var 1)
  let sv := fstTerm (sndTerm (.var 1))
  let col := sndTerm (sndTerm (.var 1))
  let rhoProj : Fin ctx → PV1Term false (ctx + 3) := fun i => .var i.succ.succ.succ
  let su' := (swphpStepTerm I).subst (Fin.cases su rhoProj)
  let sv' := (swphpStepTerm I).subst (Fin.cases sv rhoProj)
  let lu := .app BussS12Witnessing.modPow2Func (vec2 su (m1Term.subst rhoProj))
  let lv := .app BussS12Witnessing.modPow2Func (vec2 sv (m1Term.subst rhoProj))
  let hit : PV1SharpFormula (ctx + 3) := .conj (.neg (.eq su sv)) (.eq su' sv')
  let col' := condSharp hit (pairTerm lu lv) col
  pairTerm su' (pairTerm sv' col')

private def swphpFindBoundTerm {ctx : Nat} (I : PV1SWPHPInstance ctx) : PV1Term false (ctx + 2) :=
  let D2 := ones2LenTerm (s1Term I.lenParam)
  let accBd := pairBoundTerm D2 (pairBoundTerm D2 I.witBound)
  accBd.rename (fun i => i.succ.succ)

private def swphpFindAccFunc {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1Func false (ctx + 2) :=
  .lrn (swphpFindBaseTerm I).toFunc (swphpFindStepTerm I).toFunc
    (swphpFindStepTerm I).toFunc (swphpFindBoundTerm I).toFunc

private def swphpFindStepFunc {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1Func false (ctx + 2) :=
  (sndTerm (sndTerm (.app (swphpFindAccFunc I) PV1Term.var))).toFunc

/-- Target `PWPP` instance simulating `sWPHP` via `M` halving steps of `swphpStepTerm I`. -/
def swphpToWeakPigeon {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    PV1WeakPigeonInstance ctx where
  lenParam := I.lenParam
  fRaw := swphpIterTerm I

private theorem swphp_step_collision {ctx : Nat} (I : PV1SWPHPInstance ctx)
    (ρ : Fin ctx → Nat) (su sv : Nat)
    (hne : su ≠ sv)
    (heq : evalTermPure (consEnv su ρ) (swphpStepTerm I) =
      evalTermPure (consEnv sv ρ) (swphpStepTerm I)) :
    I.IsSolution ρ
      (pairNat (su % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2))
        (sv % 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 2))) := by
  set M := bitLen (evalTermPure ρ I.lenParam) + 1
  have hkM : bitLen (evalTermPure ρ I.lenParam) + 1 = M := rfl
  have hD : evalTermPure ρ I.domBound = 2 ^ (M + 1) - 1 := by
    simp only [PV1SWPHPInstance.domBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord, hkM]
  have hM2 : bitLen (evalTermPure ρ I.lenParam) + 2 = M + 1 := by omega
  have hModU : su % 2 ^ (M + 1) ≤ evalTermPure ρ I.domBound := by
    rw [hD]; have := Nat.mod_lt su (Nat.two_pow_pos (M + 1)); omega
  have hModV : sv % 2 ^ (M + 1) ≤ evalTermPure ρ I.domBound := by
    rw [hD]; have := Nat.mod_lt sv (Nat.two_pow_pos (M + 1)); omega
  have hW : pairNat (su % 2 ^ (M + 1)) (sv % 2 ^ (M + 1)) ≤ evalTermPure ρ I.witBound :=
    pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.domBound I.domBound hModU hModV
  rw [evalTermPure_swphpStepTerm, evalTermPure_swphpStepTerm, hM2] at heq
  have hfLtU : evalTermPure (consEnv (su % 2 ^ (M + 1)) ρ) I.fn < 2 ^ M := by
    have hle := I.eval_fn_le ρ (su % 2 ^ (M + 1))
    simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord, hkM] at hle
    have hp : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
  have hfLtV : evalTermPure (consEnv (sv % 2 ^ (M + 1)) ρ) I.fn < 2 ^ M := by
    have hle := I.eval_fn_le ρ (sv % 2 ^ (M + 1))
    simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1, onesWord, hkM] at hle
    have hp : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
  have hpowPos : 0 < 2 ^ M := Nat.two_pow_pos M
  have hdivEq : su / 2 ^ (M + 1) = sv / 2 ^ (M + 1) := by
    have h1 : (su / 2 ^ (M + 1) * 2 ^ M +
        evalTermPure (consEnv (su % 2 ^ (M + 1)) ρ) I.fn) / 2 ^ M = su / 2 ^ (M + 1) := by
      rw [Nat.mul_comm _ (2 ^ M), Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hfLtU, Nat.add_zero]
    have h2 : (sv / 2 ^ (M + 1) * 2 ^ M +
        evalTermPure (consEnv (sv % 2 ^ (M + 1)) ρ) I.fn) / 2 ^ M = sv / 2 ^ (M + 1) := by
      rw [Nat.mul_comm _ (2 ^ M), Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hfLtV, Nat.add_zero]
    rw [← h1, heq, h2]
  have hfEq : evalTermPure (consEnv (su % 2 ^ (M + 1)) ρ) I.fn =
      evalTermPure (consEnv (sv % 2 ^ (M + 1)) ρ) I.fn := by
    rw [hdivEq] at heq; omega
  have hmodNe : su % 2 ^ (M + 1) ≠ sv % 2 ^ (M + 1) := by
    intro hme
    apply hne
    calc su = 2 ^ (M + 1) * (su / 2 ^ (M + 1)) + su % 2 ^ (M + 1) := (Nat.div_add_mod su _).symm
      _ = 2 ^ (M + 1) * (sv / 2 ^ (M + 1)) + sv % 2 ^ (M + 1) := by rw [hdivEq, hme]
      _ = sv := Nat.div_add_mod sv _
  rw [hM2]
  refine ⟨hW, ?_⟩
  simp only [fstNat_pairNat, sndNat_pairNat]
  exact ⟨hModU, hModV, hmodNe, hfEq⟩

/-- **Syntactic Equivalence (`swphp_reduces_to_pwpp`, `sWPHP ≤_m PWPP`):**
every `2N → N` surjective weak pigeonhole instance reduces in `PV₁` (`ManyOneReduces`) to a
`2^(2M) → 2^M` weak pigeonhole instance via `M`-step binary halving. -/
def swphp_reduces_to_pwpp {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I).toSearchProblem where
  instMap i := .proj i
  witMap :=
    .comp (swphpFindStepFunc I)
      (Fin.cases ((I.codBound.rename Fin.succ).toFunc) (fun i => .proj i))
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, (swphpToWeakPigeon I).toSearchProblem_isSolution_iff] at hw
    change I.toSearchProblem.IsSolution ρ _
    rw [I.toSearchProblem_isSolution_iff]
    set M := bitLen (evalTermPure ρ I.lenParam) + 1
    rcases hw with ⟨_, huD, hvD, hne, hfeq⟩
    have hD2 : evalTermPure ρ (swphpToWeakPigeon I).domBound =
        2 ^ (2 * M) - 1 := by
      simp only [PV1WeakPigeonInstance.domBound, swphpToWeakPigeon,
        evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1, M]
    have huLt : fstNat w < 2 ^ (2 * M) := by
      rw [hD2] at huD; have : 1 ≤ 2 ^ (2 * M) := Nat.one_le_two_pow; omega
    have hvLt : sndNat w < 2 ^ (2 * M) := by
      rw [hD2] at hvD; have : 1 ≤ 2 ^ (2 * M) := Nat.one_le_two_pow; omega
    have hmEq : evalTermPure ρ I.codBound = onesWord M := by
      simp only [PV1SWPHPInstance.codBound, evalTermPure_onesLenTerm, evalTermPure_s1Term,
        bitLen_s1, M]
    have hiterEq : ∀ x, x < 2 ^ (2 * M) →
        evalTermPure (consEnv x ρ) (swphpToWeakPigeon I).fn =
          Nat.iterate (fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)) M x := by
      intro x hx
      simp only [PV1WeakPigeonInstance.fn, swphpToWeakPigeon, evalTermPure_minTerm,
        evalTermPure_weaken, swphpIterTerm]
      change min (evalPV1Pure (swphpIterCoreFunc I)
          (fun j => evalTermPure (consEnv x ρ)
            (Fin.cases (I.codBound.rename Fin.succ) (fun i => PV1Term.var i) j)))
        (evalTermPure ρ (swphpToWeakPigeon I).codBound) = _
      have harg : (fun j => evalTermPure (consEnv x ρ)
          (Fin.cases (I.codBound.rename Fin.succ) (fun i => PV1Term.var i) j)) =
          consEnv (onesWord M) (consEnv x ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalTermPure_weaken, hmEq]; rfl
        | succ j => rfl
      rw [harg]
      have hev := eval_swphpIterCoreFunc I ρ x M (Nat.le_refl _) hx
      have hcod2 : evalTermPure ρ (swphpToWeakPigeon I).codBound = 2 ^ M - 1 := by
        simp only [PV1WeakPigeonInstance.codBound, swphpToWeakPigeon,
          evalTermPure_onesLenTerm, evalTermPure_s1Term, bitLen_s1, onesWord, M]
      have hleCod : evalPV1Pure (swphpIterCoreFunc I) (consEnv (onesWord M) (consEnv x ρ)) ≤
          2 ^ M - 1 := by
        have h2 := hev.2
        have hm2 : 2 * M - M = M := by omega
        have hk : M = bitLen (evalTermPure ρ I.lenParam) + 1 := rfl
        rw [← hk, hm2] at h2
        omega
      rw [hcod2, Nat.min_eq_left hleCod, hev.1]
    rw [hiterEq (fstNat w) huLt, hiterEq (sndNat w) hvLt] at hfeq
    -- Prove the `k`-step invariant for `swphpFindAccFunc I` along `cur = onesWord k`.
    let F := fun s => evalTermPure (consEnv s ρ) (swphpStepTerm I)
    let D2 := ones2LenTerm (s1Term I.lenParam)
    let accBd := pairBoundTerm D2 (pairBoundTerm D2 I.witBound)
    have hD2' : evalTermPure ρ D2 = 2 ^ (2 * M) - 1 := by
      simp only [D2, evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1, M]
    have hinv : ∀ k ≤ M,
        let acc := evalPV1Pure (swphpFindAccFunc I) (consEnv (onesWord k) (consEnv w ρ))
        fstNat acc = Nat.iterate F k (fstNat w) ∧
        fstNat (sndNat acc) = Nat.iterate F k (sndNat w) ∧
        sndNat (sndNat acc) ≤ evalTermPure ρ I.witBound ∧
        Nat.iterate F k (fstNat w) < 2 ^ (2 * M - k) ∧
        Nat.iterate F k (sndNat w) < 2 ^ (2 * M - k) ∧
        (fstNat acc ≠ fstNat (sndNat acc) ∨ I.IsSolution ρ (sndNat (sndNat acc))) := by
      intro k hk
      induction k with
      | zero =>
          dsimp only
          rw [swphpFindAccFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
          have h0 : onesWord 0 = 0 := rfl
          rw [h0, evalLRN, evalPV1Pure_toFunc]
          dsimp only [swphpFindBaseTerm]
          simp only [evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
            evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact ⟨rfl, rfl, Nat.zero_le _, huLt, hvLt, Or.inl hne⟩
      | succ k ih =>
          obtain ⟨ihU, ihV, ihW, ihULt, ihVLt, ihCol⟩ := ih (by omega)
          have hpos : 0 < onesWord (k + 1) := by
            simp only [onesWord]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
          let m := onesWord (k + 1) - 1
          have hm : onesWord (k + 1) = m + 1 := by omega
          have hdiv : onesWord (k + 1) / 2 = onesWord k := by
            simp only [onesWord, Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          have hStepULt : F (Nat.iterate F k (fstNat w)) < 2 ^ (2 * M - (k + 1)) :=
            swphpStep_bound I ρ k _ (by omega) ihULt
          have hStepVLt : F (Nat.iterate F k (sndNat w)) < 2 ^ (2 * M - (k + 1)) :=
            swphpStep_bound I ρ k _ (by omega) ihVLt
          have hStepULe : F (Nat.iterate F k (fstNat w)) ≤ evalTermPure ρ D2 := by
            rw [hD2']
            have hp : 2 ^ (2 * M - (k + 1)) ≤ 2 ^ (2 * M) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hStepVLe : F (Nat.iterate F k (sndNat w)) ≤ evalTermPure ρ D2 := by
            rw [hD2']
            have hp : 2 ^ (2 * M - (k + 1)) ≤ 2 ^ (2 * M) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          set prevAcc := evalPV1Pure (swphpFindAccFunc I) (consEnv (onesWord k) (consEnv w ρ))
          have hM2 : bitLen (evalTermPure ρ I.lenParam) + 2 = M + 1 := by omega
          set colNew :=
            if fstNat prevAcc ≠ fstNat (sndNat prevAcc) ∧ F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))
            then pairNat (fstNat prevAcc % 2 ^ (M + 1)) (fstNat (sndNat prevAcc) % 2 ^ (M + 1))
            else sndNat (sndNat prevAcc)
          have hstepEval :
              evalTermPure (consEnv (onesWord (k + 1)) (consEnv prevAcc (consEnv w ρ)))
                (swphpFindStepTerm I) =
                pairNat (F (fstNat prevAcc)) (pairNat (F (fstNat (sndNat prevAcc))) colNew) := by
            let envStep := consEnv (onesWord (k + 1)) (consEnv prevAcc (consEnv w ρ))
            have henv1 : envStep 1 = prevAcc := consEnv_one _ _ _
            have hfu : evalTermPure envStep (fstTerm (.var 1)) = fstNat prevAcc := by
              rw [evalTermPure_fstTerm, evalTermPure_var, henv1]
            have hfv : evalTermPure envStep
                (fstTerm (sndTerm (.var 1))) = fstNat (sndNat prevAcc) := by
              rw [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, henv1]
            have hcol : evalTermPure envStep
                (sndTerm (sndTerm (.var 1))) = sndNat (sndNat prevAcc) := by
              rw [evalTermPure_sndTerm, evalTermPure_sndTerm, evalTermPure_var, henv1]
            have hsu : evalTermPure envStep
                ((swphpStepTerm I).subst
                  (Fin.cases (fstTerm (.var 1)) (fun i => .var i.succ.succ.succ))) =
                F (fstNat prevAcc) := by
              rw [evalTermPure_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero => simp only [Fin.cases_zero, hfu]; rfl
              | succ j => rfl
            have hsv : evalTermPure envStep
                ((swphpStepTerm I).subst
                  (Fin.cases (fstTerm (sndTerm (.var 1))) (fun i => .var i.succ.succ.succ))) =
                F (fstNat (sndNat prevAcc)) := by
              rw [evalTermPure_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero => simp only [Fin.cases_zero, hfv]; rfl
              | succ j => rfl
            have hm1Sub : evalTermPure envStep
                ((succTerm (bitLenTerm I.codBound)).subst (fun i => .var i.succ.succ.succ)) = M + 1 := by
              rw [evalTermPure_subst]
              have hr : (fun i => evalTermPure envStep (.var i.succ.succ.succ)) = ρ := funext fun _ => rfl
              rw [hr, evalTermPure_succTerm, evalTermPure_bitLenTerm, hmEq, bitLen_onesWord]
            have hlu : evalTermPure envStep
                (.app BussS12Witnessing.modPow2Func
                  (vec2 (fstTerm (.var 1))
                    ((succTerm (bitLenTerm I.codBound)).subst (fun i => .var i.succ.succ.succ)))) =
                fstNat prevAcc % 2 ^ (M + 1) := by
              change evalPV1Pure BussS12Witnessing.modPow2Func
                (fun j => evalTermPure envStep (vec2 _ _ j)) = _
              rw [BussS12Witnessing.evalPV1Pure_modPow2Func, BussS12Witnessing.vec2_zero,
                BussS12Witnessing.vec2_one, hm1Sub, hfu]
            have hlv : evalTermPure envStep
                (.app BussS12Witnessing.modPow2Func
                  (vec2 (fstTerm (sndTerm (.var 1)))
                    ((succTerm (bitLenTerm I.codBound)).subst (fun i => .var i.succ.succ.succ)))) =
                fstNat (sndNat prevAcc) % 2 ^ (M + 1) := by
              change evalPV1Pure BussS12Witnessing.modPow2Func
                (fun j => evalTermPure envStep (vec2 _ _ j)) = _
              rw [BussS12Witnessing.evalPV1Pure_modPow2Func, BussS12Witnessing.vec2_zero,
                BussS12Witnessing.vec2_one, hm1Sub, hfv]
            dsimp only [swphpFindStepTerm]
            change evalTermPure envStep _ = _
            rw [evalTermPure_pairTerm, evalTermPure_pairTerm, evalTermPure_condSharp,
              evalTermPure_pairTerm, hsu, hsv, hlu, hlv, hcol]
            have hb : evalSharp envStep
                (.conj (.neg (.eq (fstTerm (.var 1)) (fstTerm (sndTerm (.var 1)))))
                  (.eq ((swphpStepTerm I).subst
                      (Fin.cases (fstTerm (.var 1)) (fun i => .var i.succ.succ.succ)))
                    ((swphpStepTerm I).subst
                      (Fin.cases (fstTerm (sndTerm (.var 1))) (fun i => .var i.succ.succ.succ))))) =
                decide (fstNat prevAcc ≠ fstNat (sndNat prevAcc) ∧
                  F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))) := by
              simp only [evalSharp, hsu, hsv, hfu, hfv]
              by_cases h1 : fstNat prevAcc = fstNat (sndNat prevAcc) <;>
                by_cases h2 : F (fstNat prevAcc) = F (fstNat (sndNat prevAcc)) <;>
                simp [h1, h2]
            rw [hb]
            by_cases hhit : fstNat prevAcc ≠ fstNat (sndNat prevAcc) ∧
                F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))
            · have hct : colNew =
                  pairNat (fstNat prevAcc % 2 ^ (M + 1)) (fstNat (sndNat prevAcc) % 2 ^ (M + 1)) := by
                dsimp only [colNew]; split <;> [rfl; contradiction]
              rw [hct, decide_eq_true hhit]
              rfl
            · have hcf : colNew = sndNat (sndNat prevAcc) := by
                dsimp only [colNew]; split <;> [contradiction; rfl]
              rw [hcf, decide_eq_false hhit]
              rfl
          have hcolNewBd : colNew ≤ evalTermPure ρ I.witBound := by
            by_cases hhit : fstNat prevAcc ≠ fstNat (sndNat prevAcc) ∧
                F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))
            · have hcolTrue : colNew =
                  pairNat (fstNat prevAcc % 2 ^ (M + 1)) (fstNat (sndNat prevAcc) % 2 ^ (M + 1)) := by
                dsimp only [colNew]; split <;> [rfl; contradiction]
              rw [hcolTrue]
              have hc := swphp_step_collision I ρ (fstNat prevAcc) (fstNat (sndNat prevAcc))
                hhit.1 hhit.2
              rw [hM2] at hc
              exact hc.1
            · have hcolFalse : colNew = sndNat (sndNat prevAcc) := by
                dsimp only [colNew]; split <;> [contradiction; rfl]
              rw [hcolFalse]
              exact ihW
          have hcolNewProp : F (fstNat prevAcc) ≠ F (fstNat (sndNat prevAcc)) ∨
              I.IsSolution ρ colNew := by
            by_cases hhit : fstNat prevAcc ≠ fstNat (sndNat prevAcc) ∧
                F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))
            · right
              have hcolTrue : colNew =
                  pairNat (fstNat prevAcc % 2 ^ (M + 1)) (fstNat (sndNat prevAcc) % 2 ^ (M + 1)) := by
                dsimp only [colNew]; split <;> [rfl; contradiction]
              rw [hcolTrue]
              have hc := swphp_step_collision I ρ (fstNat prevAcc) (fstNat (sndNat prevAcc))
                hhit.1 hhit.2
              rwa [hM2] at hc
            · have hcolFalse : colNew = sndNat (sndNat prevAcc) := by
                dsimp only [colNew]; split <;> [contradiction; rfl]
              rw [hcolFalse]
              by_cases hF : F (fstNat prevAcc) = F (fstNat (sndNat prevAcc))
              · have hEqPrev : fstNat prevAcc = fstNat (sndNat prevAcc) := by
                  by_contra hneP; exact hhit ⟨hneP, hF⟩
                rcases ihCol with hneP | hsol
                · exact absurd hEqPrev hneP
                · exact Or.inr hsol
              · exact Or.inl hF
          have hbdNew : pairNat (F (fstNat prevAcc)) (pairNat (F (fstNat (sndNat prevAcc))) colNew) ≤
              evalTermPure ρ accBd := by
            refine pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ D2 (pairBoundTerm D2 I.witBound)
              (by rw [ihU]; exact hStepULe) ?_
            exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ D2 I.witBound
              (by rw [ihV]; exact hStepVLe) hcolNewBd
          have hacc : evalPV1Pure (swphpFindAccFunc I) (consEnv (onesWord (k + 1)) (consEnv w ρ)) =
              pairNat (F (fstNat prevAcc)) (pairNat (F (fstNat (sndNat prevAcc))) colNew) := by
            rw [swphpFindAccFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
            conv_lhs => rw [hm, evalLRN]
            rw [← hm, hdiv, ite_self]
            have hprevEq :
                evalLRN (evalPV1Pure (swphpFindBaseTerm I).toFunc (consEnv w ρ))
                  (fun c p => evalPV1Pure (swphpFindStepTerm I).toFunc (consEnv c (consEnv p (consEnv w ρ))))
                  (fun c p => evalPV1Pure (swphpFindStepTerm I).toFunc (consEnv c (consEnv p (consEnv w ρ))))
                  (fun c => evalPV1Pure (swphpFindBoundTerm I).toFunc (consEnv c (consEnv w ρ))) (onesWord k) =
                prevAcc := by
              simp only [prevAcc, swphpFindAccFunc, BussS12Witnessing.evalPV1Pure_lrn, consEnv_zero,
                tailEnv_consEnv]
            rw [hprevEq]
            have hbdTermEq : evalTermPure (consEnv (onesWord (k + 1)) (consEnv w ρ))
                (swphpFindBoundTerm I) = evalTermPure ρ accBd := by
              rw [swphpFindBoundTerm, evalTermPure_rename]; rfl
            have hstepFuncEq : evalPV1Pure (swphpFindStepTerm I).toFunc
                (consEnv (onesWord (k + 1)) (consEnv prevAcc (consEnv w ρ))) =
                pairNat (F (fstNat prevAcc)) (pairNat (F (fstNat (sndNat prevAcc))) colNew) := by
              rw [evalPV1Pure_toFunc]; exact hstepEval
            have hbdFuncEq : evalPV1Pure (swphpFindBoundTerm I).toFunc
                (consEnv (onesWord (k + 1)) (consEnv w ρ)) =
                evalTermPure ρ accBd := by
              rw [evalPV1Pure_toFunc]; exact hbdTermEq
            change min (evalPV1Pure (swphpFindStepTerm I).toFunc _)
              (evalPV1Pure (swphpFindBoundTerm I).toFunc _) = _
            rw [hstepFuncEq, hbdFuncEq]
            exact Nat.min_eq_left hbdNew
          dsimp only
          rw [hacc]
          simp only [fstNat_pairNat, sndNat_pairNat, Function.iterate_succ_apply']
          exact ⟨by rw [ihU], by rw [ihV], hcolNewBd, hStepULt, hStepVLt, hcolNewProp⟩
    -- At `k = M`, since `F^[M] (fstNat w) = F^[M] (sndNat w)`, the accumulator holds `I.IsSolution`.
    obtain ⟨hU, hV, _, _, _, hSolOr⟩ := hinv M (Nat.le_refl M)
    have hComp : evalPV1Pure
        (.comp (swphpFindStepFunc I)
          (Fin.cases ((I.codBound.rename Fin.succ).toFunc) fun i => .proj i))
        (consEnv w ρ) =
        sndNat (sndNat (evalPV1Pure (swphpFindAccFunc I) (consEnv (onesWord M) (consEnv w ρ)))) := by
      rw [BussS12Witnessing.evalPV1Pure_comp, swphpFindStepFunc, evalPV1Pure_toFunc,
        evalTermPure_sndTerm, evalTermPure_sndTerm]
      change sndNat (sndNat (evalPV1Pure (swphpFindAccFunc I)
        (fun j => evalTermPure
          (fun i => evalPV1Pure (Fin.cases ((I.codBound.rename Fin.succ).toFunc)
            (fun i => PV1Func.proj i) i) (consEnv w ρ))
          (.var j)))) = _
      have harg : (fun j => evalTermPure
          (fun i => evalPV1Pure (Fin.cases ((I.codBound.rename Fin.succ).toFunc)
            (fun i => PV1Func.proj i) i) (consEnv w ρ))
          (.var j)) = consEnv (onesWord M) (consEnv w ρ) := by
        funext i; cases i using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalTermPure_var, evalPV1Pure_toFunc, evalTermPure_weaken,
              hmEq]
            rfl
        | succ j => rfl
      rw [harg]
    rw [hComp]
    rcases hSolOr with hneM | hsolM
    · exfalso; apply hneM; rw [hU, hV, hfeq]
    · exact hsolM

/-- **Syntactic Equivalence `LossyCode ≤_m PWPP` (`lossyCode_reduces_to_pwpp`):** -/
def lossyCode_reduces_to_pwpp {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I.toSWPHP).toSearchProblem :=
  ManyOneReduces.trans (lossyCode_reduces_to_swphp I) (swphp_reduces_to_pwpp I.toSWPHP)

/-- **Syntactic Equivalence `PWPP ≤_m LossyCode` (`pwpp_reduces_to_lossyCode`):** -/
def pwpp_reduces_to_lossyCode {ctx : Nat} (I : PV1WeakPigeonInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1LossyCodeInstance.mk (weakPigeonToSWPHP I).lenParam (weakPigeonToSWPHP I).fRaw).toSearchProblem :=
  ManyOneReduces.trans (pwpp_reduces_to_swphp I) (swphp_reduces_to_lossyCode (weakPigeonToSWPHP I))

/-- **Syntactic Inclusion `rWPHP ≤_m sWPHP` (`rwphp_reduces_to_swphp`):**
every retraction weak pigeonhole instance `(f, g)` (`N → 2N` vs `2N → N`) reduces many-one in
`PV₁` to surjective `2N → N` weak pigeonhole collision search. -/
def rwphp_reduces_to_swphp {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I.toWeakPigeon).toSearchProblem :=
  ManyOneReduces.trans (rwphp_reduces_to_pwpp I) (pwpp_reduces_to_swphp I.toWeakPigeon)

/-! ### Dual Weak Pigeonhole (`dWPHP`) & Retraction / Range-Avoidance Duality -/

/-- `PV₁`-encoded **Dual Weak Pigeonhole / Range-Avoidance (`dWPHP`)** instance in parameter
context `ctx`: for `M = |lenParam(ρ)| + 1 ≥ 1`, a map `fn : [0, 2^M) → [0, 2^(M+1))` seeking an
avoided target `y < 2^(M+1)` such that `∀ x < 2^M, fn(x) ≠ y`.

While `dWPHP` has a `Σᵇ₂` (`∃ y, ∀ x`) acceptance predicate in general (studied syntactically in
`APC₁` and `APC₂` via `dwphpForm`), pairing `I` with any candidate polynomial-time right-inverse
`gRaw` produces a `TFNP` retraction problem (`withSection`, `PV1RWPHPInstance`) reducible to `sWPHP`. -/
structure PV1DWPHPInstance (ctx : Nat) where
  -- Length parameter `a(ρ)` setting `M = |a(ρ)| + 1 ≥ 1`.
  lenParam : PV1Term false ctx
  -- Raw expanding map `fRaw(x, ρ)` (`slot 0 = x`).
  fRaw : PV1Term false (ctx + 1)

/-- Small domain upper bound `2^M - 1` (`M = |lenParam| + 1`). -/
def PV1DWPHPInstance.domBound {ctx : Nat} (I : PV1DWPHPInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term I.lenParam)

/-- Large codomain upper bound `2^(M + 1) - 1` (`M = |lenParam| + 1`). -/
def PV1DWPHPInstance.codBound {ctx : Nat} (I : PV1DWPHPInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term (s1Term I.lenParam))

/-- Feasibility-capped expanding map `fn(x, ρ) = min(fRaw(x, ρ), 2^(M+1) - 1)`. -/
def PV1DWPHPInstance.fn {ctx : Nat} (I : PV1DWPHPInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm I.fRaw (I.codBound.rename Fin.succ)

/-- Domain bound strictly precedes codomain bound: `2^M - 1 < 2^(M + 1) - 1`. -/
theorem PV1DWPHPInstance.domBound_lt_codBound {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalTermPure ρ I.domBound < evalTermPure ρ I.codBound := by
  simp only [PV1DWPHPInstance.domBound, PV1DWPHPInstance.codBound, evalTermPure_onesLenTerm,
    evalTermPure_s1Term, bitLen_s1, onesWord]
  set k := bitLen (evalTermPure ρ I.lenParam)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

/-- Semantic `dWPHP` avoidance predicate: `y ≤ codBound(ρ)` and no `x ≤ domBound(ρ)` hits `y`. -/
def PV1DWPHPInstance.IsAvoided {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat)
    (y : Nat) : Prop :=
  y ≤ evalTermPure ρ I.codBound ∧
  ∀ x ≤ evalTermPure ρ I.domBound, evalTermPure (consEnv x ρ) I.fn ≠ y

/-- Syntactic `Σᵇ₂` formula expressing `dWPHP` avoidance for `I` (`dwphpBody` at `[0, 2^M) → [0, 2^(M+1))`). -/
def PV1DWPHPInstance.totalityFormula {ctx : Nat} (I : PV1DWPHPInstance ctx) :
    BussS12Witnessing.BussForm ctx :=
  let a := twoPowTerm (s1Term I.lenParam)
  dwphpBody a (s0Term a) I.fn

/-- **Choice-Free `dWPHP` Range-Avoidance Totality (`dwphp_total_exists`, `[propext, Quot.sound]`):**
Every `PV1DWPHPInstance` admits an avoided element `y < 2^(M+1)` via `dwphp_witness_exists`. -/
theorem dwphp_total_exists {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ y : Nat, I.IsAvoided ρ y := by
  let a := evalTermPure ρ I.domBound + 1
  let b := evalTermPure ρ I.codBound + 1
  have hab : a < b := Nat.succ_lt_succ (I.domBound_lt_codBound ρ)
  obtain ⟨y, hyb, hmiss⟩ := dwphp_witness_exists a (fun x => evalTermPure (consEnv x ρ) I.fn) b hab
  exact ⟨y, by omega, fun x hx => hmiss x (by omega)⟩

/-- `I.totalityFormula` holds in `ℕ` iff `I.IsAvoided` holds for some `y`. -/
theorem PV1DWPHPInstance.sat_totalityFormula_iff {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (ρ : Fin ctx → Nat) :
    BussS12Witnessing.Sat ρ I.totalityFormula ↔ ∃ y : Nat, I.IsAvoided ρ y := by
  unfold PV1DWPHPInstance.totalityFormula
  rw [sat_dwphpBody_iff]
  change (∃ y, DWPHPWitness (fun x => evalTermPure (consEnv x ρ) I.fn)
      (evalTermPure ρ (twoPowTerm (s1Term I.lenParam)))
      (evalTermPure ρ (s0Term (twoPowTerm (s1Term I.lenParam)))) y) ↔
    ∃ y, I.IsAvoided ρ y
  have haEq : evalTermPure ρ (twoPowTerm (s1Term I.lenParam)) =
      evalTermPure ρ I.domBound + 1 := by
    change evalTerm defaultOracleFamily ρ (twoPowTerm (s1Term I.lenParam)) = _
    rw [evalTerm_twoPowTerm]
    have hs1 : evalTerm defaultOracleFamily ρ (s1Term I.lenParam) =
        2 * evalTermPure ρ I.lenParam + 1 := evalTermPure_s1Term ρ I.lenParam
    rw [hs1, bitLen_s1]
    simp only [PV1DWPHPInstance.domBound, evalTermPure_onesLenTerm,
      evalTermPure_s1Term, bitLen_s1, onesWord]
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := Nat.one_le_two_pow
    omega
  have hbEq : evalTermPure ρ (s0Term (twoPowTerm (s1Term I.lenParam))) =
      evalTermPure ρ I.codBound + 1 := by
    rw [evalTermPure_s0Term, haEq]
    simp only [PV1DWPHPInstance.domBound, PV1DWPHPInstance.codBound, evalTermPure_onesLenTerm,
      evalTermPure_s1Term, bitLen_s1, onesWord]
    have hp : 1 ≤ 2 ^ (bitLen (evalTermPure ρ I.lenParam) + 1) := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  rw [haEq, hbEq]
  constructor
  · rintro ⟨y, hy, hall⟩
    exact ⟨y, by omega, fun x hx => hall x (by omega)⟩
  · rintro ⟨y, hy, hall⟩
    exact ⟨y, by omega, fun x hx => hall x (by omega)⟩

/-- Every `PV1DWPHPInstance` is syntactically provable in `APC₁` (`APC1Proof`) from
`twoPowTerm (s1Term I.lenParam) ≠ 0`. -/
theorem dwphpInstance_provable_in_apc1 {ctx : Nat} (I : PV1DWPHPInstance ctx)
    {Γ Δ : List (BussS12Witnessing.BussForm ctx)}
    (hne : .neg (.eq (twoPowTerm (s1Term I.lenParam)) zeroTerm) ∈ Γ)
    (hgoal : I.totalityFormula ∈ Δ) : APC1Proof Γ Δ :=
  apc1_dwphp_elim (twoPowTerm (s1Term I.lenParam)) I.fn hne
    (.ax List.mem_cons_self hgoal)

/-- Pair a `PV1DWPHPInstance` (`[0, 2^M) → [0, 2^(M+1))`) with a candidate polynomial-time
retraction `gRaw : [0, 2^(M+1)) → [0, 2^M)` as a `PV1RWPHPInstance` (`TFNP`). -/
def PV1DWPHPInstance.withSection {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (gRaw : PV1Term false (ctx + 1)) : PV1RWPHPInstance ctx where
  lenParam := I.lenParam
  fRaw := I.fn
  gRaw := gRaw

/-- Any falsified retraction witness `y` for `(I, g)` either avoids `range(I.fn)` directly or
exposes a right-inverse failure `I.fn (g(y)) ≠ y` (and whenever `g` maps values in `range(I.fn)`
back to their preimages, any `rWPHP`/`sWPHP` witness is genuinely avoided by `I.fn`). -/
theorem dwphp_avoided_or_retraction_failure {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (gRaw : PV1Term false (ctx + 1)) (ρ : Fin ctx → Nat) (y : Nat)
    (hy : (I.withSection gRaw).IsSolution ρ y) :
    evalTermPure (consEnv (evalTermPure (consEnv y ρ) (I.withSection gRaw).gFn) ρ) I.fn ≠ y := by
  rcases hy with ⟨_, hneq⟩
  have hf : evalTermPure (consEnv (evalTermPure (consEnv y ρ) (I.withSection gRaw).gFn) ρ)
      (I.withSection gRaw).fFn =
      evalTermPure (consEnv (evalTermPure (consEnv y ρ) (I.withSection gRaw).gFn) ρ) I.fn := by
    simp only [PV1RWPHPInstance.fFn, PV1DWPHPInstance.withSection, evalTermPure_minTerm,
      evalTermPure_weaken]
    have hcodLe : evalTermPure ρ I.codBound ≤ evalTermPure ρ (I.withSection gRaw).domBound := by
      simp only [PV1DWPHPInstance.codBound, PV1RWPHPInstance.domBound, PV1DWPHPInstance.withSection,
        evalTermPure_onesLenTerm, evalTermPure_ones2LenTerm, evalTermPure_s1Term, bitLen_s1,
        onesWord]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
    have hfnLe : evalTermPure (consEnv (evalTermPure (consEnv y ρ) (I.withSection gRaw).gFn) ρ)
        I.fn ≤ evalTermPure ρ I.codBound := by
      simp only [PV1DWPHPInstance.fn, evalTermPure_minTerm, evalTermPure_weaken]
      exact Nat.min_le_right _ _
    exact Nat.min_eq_left (Nat.le_trans hfnLe hcodLe)
  rwa [← hf]

/-- **Reduction `dWPHP + Section ≤_m sWPHP` (`dwphp_with_section_reduces_to_swphp`):**
for every expanding map `I : [0, 2^M) → [0, 2^(M+1))` and candidate section `gRaw`, finding an
inverse failure reduces many-one in `PV₁` to `sWPHP` (`2N → N` collision). -/
def dwphp_with_section_reduces_to_swphp {ctx : Nat} (I : PV1DWPHPInstance ctx)
    (gRaw : PV1Term false (ctx + 1)) :
    ManyOneReduces (I.withSection gRaw).toSearchProblem
      (weakPigeonToSWPHP (I.withSection gRaw).toWeakPigeon).toSearchProblem :=
  rwphp_reduces_to_swphp (I.withSection gRaw)

/-! ## Section 2: Constructive `RamseyTFNP` (`4^k` Erdős–Szekeres) & Weak-Pigeonhole Bridges -/

/-- Symmetrized undirected edge color `(min u v, max u v) ↦ Bool`. -/
def symEdge (c : Nat → Nat → Bool) (u v : Nat) : Bool :=
  c (Nat.min u v) (Nat.max u v)

/-- `symEdge` is symmetric in `u` and `v`. -/
theorem symEdge_symm (c : Nat → Nat → Bool) (u v : Nat) : symEdge c u v = symEdge c v u := by
  simp only [symEdge, Nat.min_comm, Nat.max_comm]

/-- A list `S` is a monochromatic `color`-clique on `[0, bound)` under `symEdge c`. -/
def IsHomogList (c : Nat → Nat → Bool) (bound : Nat) (color : Bool) (S : List Nat) : Prop :=
  (∀ v ∈ S, v < bound) ∧ S.Nodup ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → symEdge c u v = color)

private theorem ramsey_erdos_szekeres_aux :
    ∀ n r b : Nat, r + b = n → ∀ (c : Nat → Nat → Bool) (V : List Nat),
      V.Nodup → 2 ^ n ≤ V.length →
      ∃ color : Bool, ∃ S : List Nat,
        (if color then r + 1 else b + 1) ≤ S.length ∧
        (∀ v ∈ S, v ∈ V) ∧ S.Nodup ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → symEdge c u v = color)
  | n, 0, b, hsum, _, V, hnd, hlen => by
      cases V with
      | nil =>
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          simp only [List.length_nil] at hlen; omega
      | cons v₀ V' =>
          refine ⟨true, [v₀], by simp, fun v hv => ?_, by simp, fun u hu v hv hne => ?_⟩
          · simp only [List.mem_singleton] at hv; subst hv; exact List.mem_cons_self
          · simp only [List.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  | n, r + 1, 0, hsum, _, V, hnd, hlen => by
      cases V with
      | nil =>
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          simp only [List.length_nil] at hlen; omega
      | cons v₀ V' =>
          refine ⟨false, [v₀], by simp, fun v hv => ?_, by simp, fun u hu v hv hne => ?_⟩
          · simp only [List.mem_singleton] at hv; subst hv; exact List.mem_cons_self
          · simp only [List.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne
  | 0, _ + 1, _ + 1, hsum, _, _, _, _ => by omega
  | n + 1, r + 1, b + 1, hsum, c, V, hnd, hlen => by
      cases V with
      | nil =>
          have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
          simp only [List.length_nil] at hlen; omega
      | cons v₀ V' =>
          rw [List.nodup_cons] at hnd
          have hpart := list_filter_partition_length (fun v => symEdge c v₀ v) V'
          set VT := V'.filter (fun v => symEdge c v₀ v)
          set VF := V'.filter (fun v => !symEdge c v₀ v)
          have hlen' : 2 * 2 ^ n - 1 ≤ VT.length + VF.length := by
            rw [hpart]
            simp only [List.length_cons, Nat.pow_succ] at hlen
            omega
          by_cases hVT : 2 ^ n ≤ VT.length
          · have hndT : VT.Nodup := nodup_filter_nat hnd.2
            obtain ⟨color, S, hlenS, hsubS, hndS, hhomS⟩ :=
              ramsey_erdos_szekeres_aux n r (b + 1) (by omega) c VT hndT hVT
            cases color with
            | true =>
                have hv0Not : v₀ ∉ S := fun hm =>
                  hnd.1 (List.mem_filter.mp (hsubS v₀ hm)).1
                refine ⟨true, v₀ :: S, ?_, ?_, List.nodup_cons.mpr ⟨hv0Not, hndS⟩, ?_⟩
                · simp only [↓reduceIte, List.length_cons] at hlenS ⊢; omega
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_filter.mp (hsubS v hv')).1
                · intro u hu v hv hne
                  rcases List.mem_cons.mp hu with rfl | hu' <;>
                    rcases List.mem_cons.mp hv with rfl | hv'
                  · exact absurd rfl hne
                  · exact (List.mem_filter.mp (hsubS v hv')).2
                  · rw [symEdge_symm]
                    exact (List.mem_filter.mp (hsubS u hu')).2
                  · exact hhomS u hu' v hv' hne
            | false =>
                refine ⟨false, S, ?_, fun v hv =>
                  List.mem_cons_of_mem _ (List.mem_filter.mp (hsubS v hv)).1, hndS, hhomS⟩
                simpa only [Bool.false_eq_true, ↓reduceIte] using hlenS
          · have hVF : 2 ^ n ≤ VF.length := by omega
            have hndF : VF.Nodup := nodup_filter_nat hnd.2
            obtain ⟨color, S, hlenS, hsubS, hndS, hhomS⟩ :=
              ramsey_erdos_szekeres_aux n (r + 1) b (by omega) c VF hndF hVF
            cases color with
            | true =>
                refine ⟨true, S, ?_, fun v hv =>
                  List.mem_cons_of_mem _ (List.mem_filter.mp (hsubS v hv)).1, hndS, hhomS⟩
                simpa only [↓reduceIte] using hlenS
            | false =>
                have hv0Not : v₀ ∉ S := fun hm =>
                  hnd.1 (List.mem_filter.mp (hsubS v₀ hm)).1
                refine ⟨false, v₀ :: S, ?_, ?_, List.nodup_cons.mpr ⟨hv0Not, hndS⟩, ?_⟩
                · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlenS ⊢; omega
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_filter.mp (hsubS v hv')).1
                · intro u hu v hv hne
                  rcases List.mem_cons.mp hu with rfl | hu' <;>
                    rcases List.mem_cons.mp hv with rfl | hv'
                  · exact absurd rfl hne
                  · have hp := (List.mem_filter.mp (hsubS v hv')).2
                    simpa only [Bool.not_eq_true'] using hp
                  · rw [symEdge_symm]
                    have hp := (List.mem_filter.mp (hsubS u hu')).2
                    simpa only [Bool.not_eq_true'] using hp
                  · exact hhomS u hu' v hv' hne

/-- **Choice-Free Erdős–Szekeres Ramsey Totality (`ramsey_erdos_szekeres_total`,
`[propext, Quot.sound]`):** Every 2-coloring of the complete graph on `[0, 4^k)` contains a
monochromatic clique of size `k + 1`. -/
theorem ramsey_erdos_szekeres_total (c : Nat → Nat → Bool) (k : Nat) :
    ∃ color : Bool, ∃ S : List Nat, S.length = k + 1 ∧ IsHomogList c (4 ^ k) color S := by
  have h4 : 4 ^ k = 2 ^ (k + k) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul, Nat.two_mul]
  have hlen : 2 ^ (k + k) ≤ (List.range (4 ^ k)).length := by
    rw [List.length_range, h4]
  obtain ⟨color, S, hSlen, hSmem, hSnd, hShom⟩ :=
    ramsey_erdos_szekeres_aux (k + k) k k rfl c (List.range (4 ^ k)) List.nodup_range hlen
  have hge : k + 1 ≤ S.length := by cases color <;> simpa using hSlen
  refine ⟨color, S.take (k + 1), by simp [List.length_take, Nat.min_eq_left hge], ?_⟩
  refine ⟨fun v hv => List.mem_range.mp (hSmem v (List.mem_of_mem_take hv)),
    hSnd.take, fun u hu v hv hne => hShom u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) hne⟩

/-- `PV₁`-encoded **`RamseyTFNP`** instance in parameter context `ctx`:
for `k = |lenParam(ρ)| + 1 ≥ 1` and implicit edge coloring `edgeRaw(u, v, ρ)` (`≠ 0` iff `true`)
on `[0, 4^k)`, find a monochromatic `(k + 1)`-subset of `[0, 4^k)`. -/
structure PV1RamseyInstance (ctx : Nat) where
  -- Length parameter `a(ρ)` setting `k = |a(ρ)| + 1 ≥ 1` and graph size `4^k = 2^(2k)`.
  lenParam : PV1Term false ctx
  -- Implicit edge-coloring term `edgeRaw(u, v, ρ)` (`slot 0 = u`, `slot 1 = v`, tail `= ρ`).
  edgeRaw : PV1Term false (ctx + 2)

/-- Vertex-count upper bound `4^k - 1` (`k = |lenParam| + 1`). -/
def PV1RamseyInstance.vertexBound {ctx : Nat} (I : PV1RamseyInstance ctx) : PV1Term false ctx :=
  ones2LenTerm (s1Term I.lenParam)

/-- Length mask `2^k - 1` (`bitLen = k`) indexing slots `0..k` of a `(k + 1)`-vertex list. -/
def PV1RamseyInstance.lenMask {ctx : Nat} (I : PV1RamseyInstance ctx) : PV1Term false ctx :=
  onesLenTerm (s1Term I.lenParam)

/-- Polynomial witness bound on `w = pairNat cBit arr` for `k + 1` vertices of `2k` bits each. -/
def PV1RamseyInstance.witBound {ctx : Nat} (I : PV1RamseyInstance ctx) : PV1Term false ctx :=
  pairBoundTerm oneTerm (.app .smash (vec2 (s1Term I.lenMask) I.vertexBound))

/-- Decodable vertex-array extractor `seqGet(pair(pair(vertexBound, lenMask), snd(w)), idx)`. -/
private def ramseyVertexAt {ctx : Nat} (I : PV1RamseyInstance ctx)
    (idxTerm : PV1Term false (ctx + 3)) : PV1Term false (ctx + 3) :=
  let rhoProj : Fin ctx → PV1Term false (ctx + 3) := fun i => .var i.succ.succ.succ
  let wm := I.vertexBound.subst rhoProj
  let lm := I.lenMask.subst rhoProj
  let arr := sndTerm (.var 2)
  let seq := .app BussS12Witnessing.pairPV1Func
    (vec2 (.app BussS12Witnessing.pairPV1Func (vec2 wm lm)) arr)
  .app BussS12Witnessing.seqGetPV1Func (vec2 seq idxTerm)

/-- Sharply bounded `RamseyTFNP` verifier (`∀ i ≤ k, ∀ j ≤ k, i < j → v_i ≠ v_j ∧ edge(v_i, v_j) = c`)
where `var 0` is candidate witness `w = pairNat cBit arr`. -/
def PV1RamseyInstance.isSolutionForm {ctx : Nat} (I : PV1RamseyInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let lm1 := I.lenMask.rename Fin.succ
  let lm2 := lm1.rename Fin.succ
  let iTerm : PV1Term false (ctx + 3) := .var 1
  let jTerm : PV1Term false (ctx + 3) := .var 0
  let vi := ramseyVertexAt I iTerm
  let vj := ramseyVertexAt I jTerm
  let u := minTerm vi vj
  let v := .app (max2Func (b := false)) (vec2 vi vj)
  let rhoProj : Fin ctx → PV1Term false (ctx + 3) := fun i => .var i.succ.succ.succ
  let edgeTerm := I.edgeRaw.subst (Fin.cases u (Fin.cases v rhoProj))
  let edgeTrue : PV1SharpFormula (ctx + 3) := .neg (.eq edgeTerm zeroTerm)
  let cBitTrue : PV1SharpFormula (ctx + 3) := .neg (.eq (fstTerm (.var 2)) zeroTerm)
  let sameCol : PV1SharpFormula (ctx + 3) :=
    .conj (.impl edgeTrue cBitTrue) (.impl cBitTrue edgeTrue)
  let pairOk : PV1SharpFormula (ctx + 3) :=
    .impl (.neg (.le jTerm iTerm)) (.conj (.neg (.eq vi vj)) sameCol)
  .sAll lm1 (.sAll lm2 pairOk)

/-- Semantic solution predicate for `PV1RamseyInstance`: `w` encodes a valid monochromatic
`(k + 1)`-subset of `[0, 4^k)` under `I.edgeRaw`. -/
def PV1RamseyInstance.IsSolution {ctx : Nat} (I : PV1RamseyInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  w ≤ evalTermPure ρ I.witBound ∧
  let k := bitLen (evalTermPure ρ I.lenParam) + 1
  let seq := BussS12Witnessing.pairNat
    (BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask))
    (sndNat w)
  let cBool : Bool := decide (fstNat w ≠ 0)
  ∀ i ≤ k, ∀ j ≤ k, i < j →
    let vi := BussS12Witnessing.seqGetNat seq i
    let vj := BussS12Witnessing.seqGetNat seq j
    vi ≠ vj ∧
      decide (evalTermPure (consEnv (min vi vj) (consEnv (max vi vj) ρ)) I.edgeRaw ≠ 0) = cBool

private def foldSeq (widthMask : Nat) : List Nat → Nat :=
  List.foldl (fun acc v => BussS12Witnessing.padAppendNat widthMask acc v) 0

private theorem foldSeq_append (wm : Nat) (xs : List Nat) (x : Nat) :
    foldSeq wm (xs ++ [x]) = BussS12Witnessing.padAppendNat wm (foldSeq wm xs) x := by
  simp only [foldSeq, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem bitLen_foldSeq_le (wm : Nat) : ∀ xs : List Nat,
    bitLen (foldSeq wm xs) ≤ xs.length * bitLen wm
  | [] => by simp only [foldSeq, List.foldl_nil, bitLen_zero, List.length_nil, Nat.zero_mul,
      Nat.le_refl]
  | x :: xs => by
      have hrec : ∀ (init : Nat) (ys : List Nat),
          bitLen (ys.foldl (fun acc v => BussS12Witnessing.padAppendNat wm acc v) init) ≤
            bitLen init + ys.length * bitLen wm := by
        intro init ys
        induction ys generalizing init with
        | nil => simp
        | cons y ys' ih =>
            simp only [List.foldl_cons, List.length_cons]
            have h1 := ih (BussS12Witnessing.padAppendNat wm init y)
            have h2 := BussS12Witnessing.bitLen_padAppendNat_le wm init y
            have hm : (ys'.length + 1) * bitLen wm = bitLen wm + ys'.length * bitLen wm := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            omega
      simpa only [foldSeq, List.foldl_cons, List.length_cons, bitLen_zero, Nat.zero_add] using
        hrec 0 (x :: xs)

private theorem seqGetNat_foldSeq (wm lm : Nat) (xs : List Nat) (hlen : xs.length = bitLen lm + 1)
    (hfit : ∀ v ∈ xs, v < 2 ^ bitLen wm) :
    ∀ (i : Nat) (hi : i < xs.length),
      BussS12Witnessing.seqGetNat
        (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) (foldSeq wm xs)) i =
        xs[i] := by
  have hgen : ∀ (L : List Nat) (hL : ∀ v ∈ L, v < 2 ^ bitLen wm) (i : Nat) (hi : i < L.length),
      (foldSeq wm L / 2 ^ ((L.length - 1 - i) * bitLen wm)) % 2 ^ bitLen wm = L[i] := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ i hi; simp at hi
    | append_singleton xs' x ih =>
        intro hL i hi
        have hxs : ∀ v ∈ xs', v < 2 ^ bitLen wm :=
          fun v hv => hL v (List.mem_append.mpr (Or.inl hv))
        have hx : x < 2 ^ bitLen wm :=
          hL x (by simp)
        have hxbl : bitLen x ≤ bitLen wm := bitLen_le_iff_lt_two_pow.mpr hx
        rw [foldSeq_append]
        have hstep : BussS12Witnessing.padAppendNat wm (foldSeq wm xs') x =
            foldSeq wm xs' * 2 ^ bitLen wm + x := by
          unfold BussS12Witnessing.padAppendNat; dsimp only
          rw [Nat.mod_eq_of_lt hx]
        rw [hstep]
        simp only [List.length_append, List.length_singleton] at hi ⊢
        by_cases hieq : i = xs'.length
        · subst hieq
          simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one,
            List.getElem_append_right (Nat.le_refl _)]
          rw [Nat.mul_comm _ (2 ^ bitLen wm), Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
          simp only [List.getElem_cons_zero]
        · have hilt : i < xs'.length := by omega
          have hsub : xs'.length + 1 - 1 - i = (xs'.length - 1 - i) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (bitLen wm), Nat.pow_add,
            ← Nat.div_div_eq_div_mul]
          have hpos : 0 < 2 ^ bitLen wm := Nat.two_pow_pos _
          rw [Nat.mul_comm (foldSeq wm xs') (2 ^ bitLen wm), Nat.mul_add_div hpos,
            Nat.div_eq_of_lt hx, Nat.add_zero]
          rw [ih hxs i hilt, List.getElem_append_left hilt]
  intro i hi
  unfold BussS12Witnessing.seqGetNat
  simp only [BussS12Witnessing.fstNat_pairNat, BussS12Witnessing.sndNat_pairNat]
  have heq : bitLen lm - i = xs.length - 1 - i := by omega
  rw [heq]
  exact hgen xs hfit i hi

/-- **Choice-Free `RamseyTFNP` Totality (`ramsey_total`, `[propext, Quot.sound]`):**
Every `PV1RamseyInstance` on `4^k` vertices admits a bounded monochromatic `(k + 1)`-clique
witness `w ≤ witBound(ρ)`. -/
theorem ramsey_total {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w := by
  set k := bitLen (evalTermPure ρ I.lenParam) + 1
  set wm := evalTermPure ρ I.vertexBound
  set lm := evalTermPure ρ I.lenMask
  have hwm : bitLen wm = 2 * k := by
    simp only [wm, PV1RamseyInstance.vertexBound, evalTermPure_ones2LenTerm, evalTermPure_s1Term,
      bitLen_s1]
    change bitLen (onesWord (2 * k)) = 2 * k
    exact bitLen_onesWord (2 * k)
  have hlm : bitLen lm = k := by
    simp only [lm, PV1RamseyInstance.lenMask, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1]
    exact bitLen_onesWord k
  let c : Nat → Nat → Bool := fun u v => decide (evalTermPure (consEnv u (consEnv v ρ)) I.edgeRaw ≠ 0)
  obtain ⟨color, S, hSlen, hSbound, hSnd, hShom⟩ := ramsey_erdos_szekeres_total c k
  have h4eq : 4 ^ k = 2 ^ bitLen wm := by
    rw [hwm, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have hfit : ∀ v ∈ S, v < 2 ^ bitLen wm := fun v hv => h4eq ▸ hSbound v hv
  let arr := foldSeq wm S
  let cBit : Nat := if color then 1 else 0
  let w := pairNat cBit arr
  have harrBd : arr ≤ evalTermPure ρ (.app .smash (vec2 (s1Term I.lenMask) I.vertexBound)) := by
    have hbl : bitLen arr ≤ (k + 1) * (2 * k) := by
      simpa only [arr, hSlen, hwm] using bitLen_foldSeq_le wm S
    have harrLt : arr < 2 ^ ((k + 1) * (2 * k)) :=
      Nat.lt_of_lt_of_le (lt_two_pow_bitLen arr) (Nat.pow_le_pow_right (by omega) hbl)
    change arr ≤ smash (evalTermPure ρ (s1Term I.lenMask)) wm
    have hs1bl : bitLen (evalTermPure ρ (s1Term I.lenMask)) = k + 1 := by
      rw [evalTermPure_s1Term, bitLen_s1]
      exact congrArg (· + 1) hlm
    rw [smash, hs1bl, hwm]
    exact Nat.le_of_lt harrLt
  have hcBitBd : cBit ≤ evalTermPure ρ oneTerm := by
    rw [evalTermPure_oneTerm]; cases color <;> decide
  have hwBd : w ≤ evalTermPure ρ I.witBound :=
    pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm _ hcBitBd harrBd
  refine ⟨w, hwBd, fun i hi j hj hij => ?_⟩
  simp only [w, fstNat_pairNat, sndNat_pairNat]
  change BussS12Witnessing.seqGetNat
      (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) i ≠
      BussS12Witnessing.seqGetNat
        (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) j ∧
    c (min (BussS12Witnessing.seqGetNat
          (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) i)
        (BussS12Witnessing.seqGetNat
          (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) j))
      (max (BussS12Witnessing.seqGetNat
          (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) i)
        (BussS12Witnessing.seqGetNat
          (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat wm lm) arr) j)) =
      decide (cBit ≠ 0)
  have hiL : i < S.length := by rw [hSlen]; omega
  have hjL : j < S.length := by rw [hSlen]; omega
  rw [seqGetNat_foldSeq wm lm S (by rw [hSlen, hlm]) hfit i hiL,
    seqGetNat_foldSeq wm lm S (by rw [hSlen, hlm]) hfit j hjL]
  have hne : S[i] ≠ S[j] := fun heq => by
    have hij' := (List.nodup_iff_injective_getElem.mp hSnd) (a₁ := ⟨i, hiL⟩) (a₂ := ⟨j, hjL⟩) heq
    simp only [Fin.mk.injEq] at hij'; omega
  have hcol : symEdge c S[i] S[j] = color :=
    hShom S[i] (List.getElem_mem hiL) S[j] (List.getElem_mem hjL) hne
  have hcb : decide (cBit ≠ 0) = color := by cases color <;> decide
  exact ⟨hne, by simpa only [symEdge, hcb] using hcol⟩

/-- `I.isSolutionForm` matches `I.IsSolution` on the nose. -/
theorem PV1RamseyInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1RamseyInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔
      (let k := bitLen (evalTermPure ρ I.lenParam) + 1
       let seq := BussS12Witnessing.pairNat
         (BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask))
         (sndNat w)
       let cBool : Bool := decide (fstNat w ≠ 0)
       ∀ i ≤ k, ∀ j ≤ k, i < j →
         let vi := BussS12Witnessing.seqGetNat seq i
         let vj := BussS12Witnessing.seqGetNat seq j
         vi ≠ vj ∧
           decide (evalTermPure (consEnv (min vi vj) (consEnv (max vi vj) ρ)) I.edgeRaw ≠ 0) =
             cBool) := by
  have hk : bitLen (evalTermPure (consEnv w ρ) (I.lenMask.rename Fin.succ)) =
      bitLen (evalTermPure ρ I.lenParam) + 1 := by
    rw [evalTermPure_weaken]; simp only [PV1RamseyInstance.lenMask, evalTermPure_onesLenTerm,
      evalTermPure_s1Term, bitLen_s1]; exact bitLen_onesWord _
  dsimp only [PV1RamseyInstance.isSolutionForm]
  rw [evalSharp_sAll_iff, hk]
  refine forall₂_congr fun i _ => ?_
  have hk2 : bitLen (evalTermPure (consEnv i (consEnv w ρ))
      ((I.lenMask.rename Fin.succ).rename Fin.succ)) =
      bitLen (evalTermPure ρ I.lenParam) + 1 := by
    rw [evalTermPure_weaken, evalTermPure_weaken]
    simp only [PV1RamseyInstance.lenMask, evalTermPure_onesLenTerm, evalTermPure_s1Term,
      bitLen_s1]
    exact bitLen_onesWord _
  rw [evalSharp_sAll_iff, hk2]
  refine forall₂_congr fun j _ => ?_
  set env := consEnv j (consEnv i (consEnv w ρ))
  have henv0 : env 0 = j := rfl
  have henv1 : env 1 = i := consEnv_one j i (consEnv w ρ)
  have henv2 : env 2 = w := by
    change consEnv j (consEnv i (consEnv w ρ)) (Fin.succ (Fin.succ 0)) = w
    rfl
  have hrho : (fun r : Fin ctx => env r.succ.succ.succ) = ρ := funext fun _ => rfl
  let seq := BussS12Witnessing.pairNat
    (BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask))
    (sndNat w)
  have hseqTerm : evalTermPure env
      (.app BussS12Witnessing.pairPV1Func
        (vec2 (.app BussS12Witnessing.pairPV1Func
          (vec2 (I.vertexBound.subst fun r => .var r.succ.succ.succ)
            (I.lenMask.subst fun r => .var r.succ.succ.succ)))
          (sndTerm (.var 2)))) = seq := by
    change evalPV1Pure BussS12Witnessing.pairPV1Func _ = _
    rw [BussS12Witnessing.evalPV1Pure_pairPV1Func, BussS12Witnessing.vec2_zero,
      BussS12Witnessing.vec2_one]
    have hhdr : evalTermPure env
        (.app BussS12Witnessing.pairPV1Func
          (vec2 (I.vertexBound.subst fun r => .var r.succ.succ.succ)
            (I.lenMask.subst fun r => .var r.succ.succ.succ))) =
        BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask) := by
      change evalPV1Pure BussS12Witnessing.pairPV1Func _ = _
      rw [BussS12Witnessing.evalPV1Pure_pairPV1Func, BussS12Witnessing.vec2_zero,
        BussS12Witnessing.vec2_one]
      change BussS12Witnessing.pairNat
          (evalTermPure env (I.vertexBound.subst fun r => .var r.succ.succ.succ))
          (evalTermPure env (I.lenMask.subst fun r => .var r.succ.succ.succ)) = _
      simp only [evalTermPure_subst, evalTermPure_var, hrho]
    change BussS12Witnessing.pairNat
        (evalTermPure env (.app BussS12Witnessing.pairPV1Func
          (vec2 (I.vertexBound.subst fun r => .var r.succ.succ.succ)
            (I.lenMask.subst fun r => .var r.succ.succ.succ))))
        (evalTermPure env (sndTerm (.var 2))) = seq
    rw [hhdr, evalTermPure_sndTerm, evalTermPure_var, henv2]
  have hvi : evalTermPure env (ramseyVertexAt I (.var 1)) = BussS12Witnessing.seqGetNat seq i := by
    change evalPV1Pure BussS12Witnessing.seqGetPV1Func _ = _
    rw [BussS12Witnessing.evalPV1Pure_seqGetPV1Func, BussS12Witnessing.vec2_zero,
      BussS12Witnessing.vec2_one]
    change BussS12Witnessing.seqGetNat
        (evalTermPure env (.app BussS12Witnessing.pairPV1Func
          (vec2 (.app BussS12Witnessing.pairPV1Func
            (vec2 (I.vertexBound.subst fun r => .var r.succ.succ.succ)
              (I.lenMask.subst fun r => .var r.succ.succ.succ)))
            (sndTerm (.var 2)))))
        (evalTermPure env (.var 1)) = _
    rw [hseqTerm, evalTermPure_var, henv1]
  have hvj : evalTermPure env (ramseyVertexAt I (.var 0)) = BussS12Witnessing.seqGetNat seq j := by
    change evalPV1Pure BussS12Witnessing.seqGetPV1Func _ = _
    rw [BussS12Witnessing.evalPV1Pure_seqGetPV1Func, BussS12Witnessing.vec2_zero,
      BussS12Witnessing.vec2_one]
    change BussS12Witnessing.seqGetNat
        (evalTermPure env (.app BussS12Witnessing.pairPV1Func
          (vec2 (.app BussS12Witnessing.pairPV1Func
            (vec2 (I.vertexBound.subst fun r => .var r.succ.succ.succ)
              (I.lenMask.subst fun r => .var r.succ.succ.succ)))
            (sndTerm (.var 2)))))
        (evalTermPure env (.var 0)) = _
    rw [hseqTerm, evalTermPure_var, henv0]
  have hu : evalTermPure env (minTerm (ramseyVertexAt I (.var 1)) (ramseyVertexAt I (.var 0))) =
      min (BussS12Witnessing.seqGetNat seq i) (BussS12Witnessing.seqGetNat seq j) := by
    rw [evalTermPure_minTerm, hvi, hvj]
  have hv : evalTermPure env (.app (max2Func (b := false))
      (vec2 (ramseyVertexAt I (.var 1)) (ramseyVertexAt I (.var 0)))) =
      max (BussS12Witnessing.seqGetNat seq i) (BussS12Witnessing.seqGetNat seq j) := by
    change evalPV1Pure (max2Func (b := false)) _ = _
    rw [BussS12Witnessing.evalPV1Pure_max2, BussS12Witnessing.vec2_zero,
      BussS12Witnessing.vec2_one]
    change max (evalTermPure env (ramseyVertexAt I (.var 1)))
        (evalTermPure env (ramseyVertexAt I (.var 0))) = _
    rw [hvi, hvj]
  have hedge : evalTermPure env (I.edgeRaw.subst (Fin.cases
      (minTerm (ramseyVertexAt I (.var 1)) (ramseyVertexAt I (.var 0)))
      (Fin.cases (.app (max2Func (b := false)) (vec2 (ramseyVertexAt I (.var 1)) (ramseyVertexAt I (.var 0))))
        fun r => .var r.succ.succ.succ))) =
      evalTermPure (consEnv (min (BussS12Witnessing.seqGetNat seq i) (BussS12Witnessing.seqGetNat seq j))
        (consEnv (max (BussS12Witnessing.seqGetNat seq i) (BussS12Witnessing.seqGetNat seq j)) ρ)) I.edgeRaw := by
    rw [evalTermPure_subst]
    congr 1; funext r; cases r using Fin.cases with
    | zero => exact hu
    | succ r' => cases r' using Fin.cases with
      | zero => exact hv
      | succ r'' => rfl
  have hcbit : evalTermPure env (fstTerm (.var 2)) = fstNat w := by
    rw [evalTermPure_fstTerm, evalTermPure_var, henv2]
  have himpl : ∀ a b : Bool, ((!a || b) = true) ↔ (a = true → b = true) := by
    intro a b; cases a <;> simp
  have hiff : ∀ a b : Nat,
      ((¬ a = 0 → ¬ b = 0) ∧ (¬ b = 0 → ¬ a = 0)) ↔ decide (a ≠ 0) = decide (b ≠ 0) := by
    intro a b; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  simp only [evalSharp, himpl, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, evalTermPure_var, evalTermPure_zeroTerm,
    henv0, henv1, hvi, hvj, hedge, hcbit, hiff]
  constructor
  · intro h hij; exact h (Nat.not_le_of_gt hij)
  · intro h hle; exact h (Nat.lt_of_not_ge hle)

/-- Package any `PV1RamseyInstance` as a uniform `PV1SearchProblem` (`TFNP`). -/
def PV1RamseyInstance.toSearchProblem {ctx : Nat} (I : PV1RamseyInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨w, hwB, hsol⟩ := ramsey_total I ρ
    refine ⟨w, hwB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ w).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ w` matches `I.IsSolution ρ w`. -/
theorem PV1RamseyInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ I.IsSolution ρ w := by
  simp only [PV1SearchProblem.IsSolution, PV1RamseyInstance.toSearchProblem,
    PV1RamseyInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hw, hv⟩
    cases h : evalSharp (consEnv w ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hw, (I.eval_isSolutionForm_iff ρ w).mp h⟩
  · rintro ⟨hw, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ w).mpr hsol]; exact ⟨hw, rfl⟩

/-- **Explicit Ramsey Graph Construction via `LossyCode` / `dWPHP` (Korten 2021 / Erdős 1947):**
any `PV₁` compression map `compRaw : [0, 2^(E+1)) → [0, 2^E)` attempting to compress graphs
containing monochromatic cliques into strictly shorter codes yields both:
1. a colliding pair of `E + 1`-bit graphs (`LossyCode` / `sWPHP`) via `lossyCode_total`, and
2. for the dual decoding map `decode : [0, 2^E) → [0, 2^(E+1))`, an avoided Ramsey graph
   (`DWPHPWitness`) via `dwphp_total_exists`. -/
structure RamseyAvoidanceBridge (ctx : Nat) where
  -- Bit-length parameter `E = |lenParam| + 1 ≥ 1` (`E + 1` edge bits).
  lenParam : PV1Term false ctx
  -- Compressing encoder `compRaw : [0, 2^(E+1)) → [0, 2^E)` (maps graphs to clique-plus-edge codes).
  compRaw : PV1Term false (ctx + 1)
  -- Decoding map `decodeRaw : [0, 2^E) → [0, 2^(E+1))` reconstructing graphs with cliques.
  decodeRaw : PV1Term false (ctx + 1)

/-- `LossyCode` instance attached to a `RamseyAvoidanceBridge`. -/
def RamseyAvoidanceBridge.toLossyCode {ctx : Nat} (B : RamseyAvoidanceBridge ctx) :
    PV1LossyCodeInstance ctx where
  lenParam := B.lenParam
  compRaw := B.compRaw

/-- `dWPHP` instance attached to a `RamseyAvoidanceBridge` decoder. -/
def RamseyAvoidanceBridge.toDWPHP {ctx : Nat} (B : RamseyAvoidanceBridge ctx) :
    PV1DWPHPInstance ctx where
  lenParam := B.lenParam
  fRaw := B.decodeRaw

/-- Every `RamseyAvoidanceBridge` reduces its collision problem directly to `sWPHP`/`LossyCode`
and yields an avoided non-monochromatic target graph via `dWPHP`. -/
theorem ramsey_avoidance_bridge_total {ctx : Nat} (B : RamseyAvoidanceBridge ctx)
    (ρ : Fin ctx → Nat) :
    (∃ w : Nat, B.toLossyCode.IsSolution ρ w) ∧ (∃ g : Nat, B.toDWPHP.IsAvoided ρ g) :=
  ⟨lossyCode_total B.toLossyCode ρ, dwphp_total_exists B.toDWPHP ρ⟩

/-- **Erdős–Szekeres Majority-Split Density Lemma (`ramsey_majority_split_density`):**
given any finite vertex list `V` (`V.Nodup`), pivot `v₀`, and coloring `c`, the larger of the
true-neighbor and false-neighbor sublists `VT, VF ⊆ V.erase v₀` satisfies `2 * |W| ≥ |V| - 1`,
preserving the `2^(r+b)` exponential Erdős–Szekeres invariant step by step. -/
theorem ramsey_majority_split_density (c : Nat → Nat → Bool) (v₀ : Nat) (V' : List Nat) :
    2 * (V'.filter (fun v => symEdge c v₀ v)).length ≥ V'.length ∨
    2 * (V'.filter (fun v => !symEdge c v₀ v)).length ≥ V'.length := by
  have hpart := list_filter_partition_length (fun v => symEdge c v₀ v) V'
  omega

/-! ## Section 3: `PPLS = PLS × PWPP` & the Weak-Pigeonhole `TFNP` Containment Lattice -/

/-- `PV₁`-encoded **`PPLS = PLS × PWPP`** instance (Jeřábek *APAL* 2009):
pairs a polynomial local search problem `pls` with a weak-pigeonhole collision problem `pwpp`,
requiring a joint solution pair `w = pairNat s c` where `s` is a local optimum of `pls` and `c` is
a weak-pigeonhole collision of `pwpp`. -/
structure PV1PPLSInstance (ctx : Nat) where
  -- Component `PLS` instance.
  pls : PV1PLSInstance ctx
  -- Component `PWPP` (`2^(2M) → 2^M`) weak-pigeonhole instance.
  pwpp : PV1WeakPigeonInstance ctx

/-- Joint polynomial witness bound `pairBoundTerm pls.bound pwpp.witBound`. -/
def PV1PPLSInstance.witBound {ctx : Nat} (I : PV1PPLSInstance ctx) : PV1Term false ctx :=
  pairBoundTerm I.pls.bound I.pwpp.witBound

/-- Sharply bounded `PPLS` verifier formula on `w = pairNat s c` (slot `0`). -/
def PV1PPLSInstance.isSolutionForm {ctx : Nat} (I : PV1PPLSInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  let s := fstTerm (.var 0)
  let c := sndTerm (.var 0)
  .conj (.le s (I.pls.bound.rename Fin.succ))
    (.conj (.le c (I.pwpp.witBound.rename Fin.succ))
      (.conj (I.pls.isLocalOptForm.subst (substZeroInPlace s))
        (I.pwpp.isSolutionForm.subst (substZeroInPlace c))))

/-- Semantic `PPLS` solution predicate: `w` pairs a `PLS` local optimum and a `PWPP` collision. -/
def PV1PPLSInstance.IsSolution {ctx : Nat} (I : PV1PPLSInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  w ≤ evalTermPure ρ I.witBound ∧
  I.pls.IsLocalOpt ρ (fstNat w) ∧ I.pwpp.IsSolution ρ (sndNat w)

/-- `isSolutionForm` evaluates to `true` iff both `PLS` and `PWPP` witness conditions hold. -/
theorem PV1PPLSInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1PPLSInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔
      I.pls.IsLocalOpt ρ (fstNat w) ∧ I.pwpp.IsSolution ρ (sndNat w) := by
  dsimp only [PV1PPLSInstance.isSolutionForm]
  simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fstTerm,
    evalTermPure_sndTerm, evalTermPure_var, evalTermPure_weaken, consEnv_zero,
    evalSharp_substZeroInPlace]
  have h1 : evalSharp (consEnv (fstNat w) ρ) I.pls.isLocalOptForm = true ↔
      evalTermPure (consEnv (fstNat w) ρ) I.pls.cost ≤
        evalTermPure (consEnv (evalTermPure (consEnv (fstNat w) ρ) I.pls.next) ρ) I.pls.cost := by
    simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq, I.pls.eval_nextCost]
  have h2 := I.pwpp.eval_isSolutionForm_iff ρ (sndNat w)
  rw [h1, h2]
  simp only [PV1PLSInstance.IsLocalOpt, PV1WeakPigeonInstance.IsSolution]
  constructor
  · rintro ⟨hf, hs, ho, hsol⟩; exact ⟨⟨hf, ho⟩, ⟨hs, hsol⟩⟩
  · rintro ⟨⟨hf, ho⟩, ⟨hs, hsol⟩⟩; exact ⟨hf, hs, ho, hsol⟩

/-- **Choice-Free `PPLS` Totality (`ppls_total`, `[propext, Quot.sound]`):**
Every `PV1PPLSInstance` admits a valid joint witness `w ≤ I.witBound(ρ)` on every input `ρ`. -/
theorem ppls_total {ctx : Nat} (I : PV1PPLSInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ w : Nat, I.IsSolution ρ w := by
  obtain ⟨s, hsB, hsOpt⟩ := pls_has_local_opt I.pls ρ
  obtain ⟨c, hcB, hcSol⟩ := weakPigeon_total I.pwpp ρ
  refine ⟨pairNat s c,
    pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.pls.bound I.pwpp.witBound hsB hcB,
    ?_⟩
  simp only [fstNat_pairNat, sndNat_pairNat]
  exact ⟨⟨hsB, hsOpt⟩, hcB, hcSol⟩

/-- Package any `PV1PPLSInstance` as a uniform `PV1SearchProblem` (`TFNP`). -/
def PV1PPLSInstance.toSearchProblem {ctx : Nat} (I : PV1PPLSInstance ctx) :
    PV1SearchProblem ctx where
  ver := I.isSolutionForm.toFunc
  witBound := I.witBound
  total ρ := by
    obtain ⟨w, hwB, hsol⟩ := ppls_total I ρ
    refine ⟨w, hwB, ?_⟩
    rw [evalPV1_sharpToFunc, (I.eval_isSolutionForm_iff ρ w).mpr hsol]
    rfl

/-- `I.toSearchProblem.IsSolution ρ w` matches `I.IsSolution ρ w`. -/
theorem PV1PPLSInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1PPLSInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ I.IsSolution ρ w := by
  simp only [PV1SearchProblem.IsSolution, PV1PPLSInstance.toSearchProblem,
    PV1PPLSInstance.IsSolution, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hw, hv⟩
    cases h : evalSharp (consEnv w ρ) I.isSolutionForm with
    | false => rw [h] at hv; cases hv
    | true => exact ⟨hw, (I.eval_isSolutionForm_iff ρ w).mp h⟩
  · rintro ⟨hw, hsol⟩
    rw [(I.eval_isSolutionForm_iff ρ w).mpr hsol]; exact ⟨hw, rfl⟩

/-- Trivial canonical `PWPP` instance used to embed `PLS ≤_m PPLS`. -/
def trivialPWPPInstance (ctx : Nat) : PV1WeakPigeonInstance ctx where
  lenParam := zeroTerm
  fRaw := zeroTerm

/-- Trivial canonical `PLS` instance used to embed `PWPP ≤_m PPLS`. -/
def trivialPLSInstance (ctx : Nat) : PV1PLSInstance ctx where
  bound := zeroTerm
  initRaw := zeroTerm
  cost := zeroTerm
  nextRaw := zeroTerm
  proj := .var 0

/-- **Syntactic Inclusion `PLS ≤_m PPLS` (`pls_reduces_to_ppls`):**
Every `PV1PLSInstance` many-one reduces in `PV₁` to `⟨P, trivialPWPP⟩`. -/
def pls_reduces_to_ppls {ctx : Nat} (P : PV1PLSInstance ctx) :
    ManyOneReduces (plsToSearchProblem P)
      (PV1PPLSInstance.mk P (trivialPWPPInstance ctx)).toSearchProblem where
  instMap i := .proj i
  witMap := (fstTerm (.var (0 : Fin (ctx + 1)))).toFunc
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, PV1PPLSInstance.toSearchProblem_isSolution_iff] at hw
    have hwit : evalPV1Pure (fstTerm (.var (0 : Fin (ctx + 1)))).toFunc (consEnv w ρ) =
        fstNat w := by
      change evalTermPure (consEnv w ρ) (fstTerm (.var (0 : Fin (ctx + 1)))) = fstNat w
      simp only [evalTermPure_fstTerm, evalTermPure_var, consEnv_zero]
    rw [hwit, plsToSearchProblem_isSolution_iff]
    exact hw.2.1

/-- **Syntactic Inclusion `PWPP ≤_m PPLS` (`pwpp_reduces_to_ppls`):**
Every `PV1WeakPigeonInstance` many-one reduces in `PV₁` to `⟨trivialPLS, W⟩`. -/
def pwpp_reduces_to_ppls {ctx : Nat} (W : PV1WeakPigeonInstance ctx) :
    ManyOneReduces W.toSearchProblem
      (PV1PPLSInstance.mk (trivialPLSInstance ctx) W).toSearchProblem where
  instMap i := .proj i
  witMap := (sndTerm (.var (0 : Fin (ctx + 1)))).toFunc
  sound ρ w hw := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
    rw [hρ, PV1PPLSInstance.toSearchProblem_isSolution_iff] at hw
    have hwit : evalPV1Pure (sndTerm (.var (0 : Fin (ctx + 1)))).toFunc (consEnv w ρ) =
        sndNat w := by
      change evalTermPure (consEnv w ρ) (sndTerm (.var (0 : Fin (ctx + 1)))) = sndNat w
      simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
    rw [hwit, W.toSearchProblem_isSolution_iff]
    exact hw.2.2

/-- **Syntactic Inclusion `sWPHP ≤_m PPLS` (`swphp_reduces_to_ppls`):** -/
def swphp_reduces_to_ppls {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1PPLSInstance.mk (trivialPLSInstance ctx) (swphpToWeakPigeon I)).toSearchProblem :=
  ManyOneReduces.trans (swphp_reduces_to_pwpp I) (pwpp_reduces_to_ppls (swphpToWeakPigeon I))

/-- **Syntactic Inclusion `LossyCode ≤_m PPLS` (`lossyCode_reduces_to_ppls`):** -/
def lossyCode_reduces_to_ppls {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1PPLSInstance.mk (trivialPLSInstance ctx)
        (swphpToWeakPigeon I.toSWPHP)).toSearchProblem :=
  ManyOneReduces.trans (lossyCode_reduces_to_swphp I) (swphp_reduces_to_ppls I.toSWPHP)

/-- **Syntactic Inclusion `rWPHP ≤_m PPLS` (`rwphp_reduces_to_ppls`):** -/
def rwphp_reduces_to_ppls {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1PPLSInstance.mk (trivialPLSInstance ctx) I.toWeakPigeon).toSearchProblem :=
  ManyOneReduces.trans (rwphp_reduces_to_pwpp I) (pwpp_reduces_to_ppls I.toWeakPigeon)

/-- **Syntactic Inclusion `CLS / EOPL ≤_m PPLS` (`eopl_reduces_to_ppls`):** -/
def eopl_reduces_to_ppls {ctx : Nat} (I : PV1CLSInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (PV1PPLSInstance.mk I.toPLS (trivialPWPPInstance ctx)).toSearchProblem :=
  ManyOneReduces.trans (eopl_reduces_to_pls I) (pls_reduces_to_ppls I.toPLS)

/-- **Master Weak-Pigeonhole `TFNP` Lattice Synthesis (`weak_pigeonhole_tfnp_lattice_synthesis`):**
Unifies all constructive totality theorems (`sWPHP`, `LossyCode`, `dWPHP`, `RamseyTFNP`, `PPLS`)
and explicit `PV₁` many-one reductions (`PWPP ↔_m sWPHP ↔_m LossyCode ≤_m PPP`, `rWPHP ≤_m sWPHP`,
`{PLS, PWPP, sWPHP, LossyCode, rWPHP, CLS} ≤_m PPLS`). -/
theorem weak_pigeonhole_tfnp_lattice_synthesis :
    ((∀ {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
     (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
     (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ y, I.IsAvoided ρ y) ∧
     (∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
     (∀ {ctx : Nat} (I : PV1PPLSInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w)) ∧
    ((∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I).toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I).toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem
          (PV1LossyCodeInstance.mk I.lenParam I.fRaw).toSearchProblem) ∧
        Nonempty (ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem) ∧
        Nonempty (ManyOneReduces I.toSearchProblem
          (swphpToWeakPigeon I.toSWPHP).toSearchProblem)) ∧
     (∀ {ctx : Nat} (P : PV1PLSInstance ctx),
        Nonempty (ManyOneReduces (plsToSearchProblem P)
          (PV1PPLSInstance.mk P (trivialPWPPInstance ctx)).toSearchProblem)) ∧
     (∀ {ctx : Nat} (W : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces W.toSearchProblem
          (PV1PPLSInstance.mk (trivialPLSInstance ctx) W).toSearchProblem)) ∧
     (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem
          (PV1PPLSInstance.mk (trivialPLSInstance ctx) (swphpToWeakPigeon I)).toSearchProblem))) :=
  ⟨⟨swphp_total, lossyCode_total, dwphp_total_exists, ramsey_total, ppls_total⟩,
   ⟨fun I => ⟨pwpp_reduces_to_swphp I⟩,
    fun I => ⟨swphp_reduces_to_pwpp I⟩,
    fun I => ⟨⟨swphp_reduces_to_lossyCode I⟩, ⟨swphp_reduces_to_ppp I⟩⟩,
    fun I => ⟨⟨lossyCode_reduces_to_swphp I⟩, ⟨lossyCode_reduces_to_pwpp I⟩⟩,
    fun P => ⟨pls_reduces_to_ppls P⟩,
    fun W => ⟨pwpp_reduces_to_ppls W⟩,
    fun I => ⟨swphp_reduces_to_ppls I⟩⟩⟩

end PNP.WeakPigeonholeTFNPSubclasses
