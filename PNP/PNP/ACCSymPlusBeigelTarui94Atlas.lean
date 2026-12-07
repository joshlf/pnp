/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeigelTaruiACCToSymPlusTheorem
import PNP.AC0ParityLowerBound
import PNP.WilliamsACC0Bridge

/-!
# Beigel–Tarui (`1994`) `ACC⁰ ⊆ SYM⁺` Atlas (`PNP.ACCSymPlusBeigelTarui94Atlas`)

Unified capstone atlas synthesizing the four-module formalization of Richard Beigel and Jun Tarui,
*"On `ACC`"*, *Computational Complexity* 4(4):350–366 (1994) (`doi:10.1007/bf01263423`; FOCS 1991,
pp. 783–792), and connecting it directly to `PNP.AC0ParityLowerBound` and `PNP.WilliamsACC0Bridge`:

1. **Modulus-Amplifying Polynomials (`PNP.BeigelTaruiModulusPolyCore`):**
   Exact degree-`(2k - 1)` polynomial `beigelTaruiPoly k` in `ℤ[X]` satisfying
   `x ≡ 0 [ZMOD m] → P_k(x) ≡ 0 [ZMOD m^k]` and `x ≡ 1 [ZMOD m] → P_k(x) ≡ 1 [ZMOD m^k]`,
   exact `natDegree = 2k - 1` (linear in `k`, strictly improving Toda's `3^k`), and exact
   `L₁`-norm bound `≤ 2 ^ (3k - 3)`.
2. **Prime-Power Lucas `MOD_{p^e}`, Composite `MOD_m`, & Layer Absorption
   (`PNP.BeigelTaruiTodaModElimCore`):**
   - Exact prime-power `MOD_{p^e}` representation modulo prime `p` at degree `(p^e - 1) * d` via
     Lucas's theorem (`modPrimePowPoly`).
   - Composite `m = ∏ p_j^{e_j}` decomposition (`primePowerFactors`, `exactOrPoly`).
   - Top-down `SYM ∘ MOD_p` layer absorption (`absorbModPolyLayer`, `collapseModLayerChain`) and
     exact finite-counting multi-trial derandomization (`adleman_multi_trial_derandomize`,
     `sym_sum_exact_recovery`).
3. **Simulation Theorems & Williams Bridges (`PNP.BeigelTaruiACCToSymPlusTheorem`):**
   - `ACC⁰[m] ⊆ SYM⁺` for arbitrary composite `m ≥ 2` (`beigelTarui_acc0_subset_symPlus`) and
     sharp prime-power `ACC⁰[p^e] ⊆ SYM⁺` (`beigelTarui_acc0_primePow_subset_symPlus`).
   - `SYM ∘ ACC⁰[m] ⊆ SYM⁺` (`beigelTarui_sym_acc0_subset_symPlus`), `MAJ ∘ ACC⁰[m] ⊆ SYM⁺`
     (`beigelTarui_maj_acc0_subset_symPlus`), and sharp prime-power `SYM ∘ ACC⁰[p^e] ⊆ SYM⁺`.
   - Direct bridges to `WilliamsACC0Bridge`: `acc0_fastZeta_sat_decider`,
     `beigelTarui_acc0_williams_nexp_bridge`, `beigelTarui_modPoly_to_admitsSymPlusBatchSAT`,
     and `beigelTarui_modPoly_williams_nexp_lower_bound`.
4. **Live Cross-Module Bridges & Concrete Witnesses (this module):**
   - `AC⁰[3] ⊆ ACC⁰[3] ⊆ SYM⁺` (`ac0_subset_acc0_subset_symPlus`) paired with
     `AC0ParityLowerBound.parity_not_in_AC0` vs. `WilliamsACC0Bridge.modM_in_symPlus_deg1`.
   - Concrete witnesses at composite `m = 6` (`mod6_acc0_in_symPlus`), non-squarefree `m = 12`
     (`mod12_acc0_in_symPlus`), `k = 2` Toda cubic (`btPoly_k2_toda_cubic`), and `k = 3` degree-`5`
     polynomial (`btPoly_k3_exact_deg5`).
   - Explicit juxtaposition with `WilliamsACC0Bridge.symPlus_degree_monomial_barrier`
     (`beigelTarui_vs_tc0_monomial_barrier`).

## Honest Scope Notes

- **Degree exponent (`d + 1` vs. `2^{O_m(d)}`):** For every prime-power modulus `m = p ^ e`,
  `beigelTarui_acc0_primePow_subset_symPlus` and `beigelTarui_sym_acc0_primePow_subset_symPlus`
  achieve the sharp **linear-in-`d`** degree exponent `(O_{p,e}(log(S + n))) ^ (d + 1)` and a
  polynomial per-monomial weight bound. For general composite `m` with `r ≥ 2` distinct prime
  factors, iterated top-down layer absorption (`collapseModLayerChain`) yields an explicit
  polylogarithmic degree and log-weight bound `≤ U ^ (2 ^ (L + 1) - 1)` (`L = 1 + (r + 1) * d`),
  which gives quasipolynomial `SYM⁺` size `2 ^ (polylog(S + n))` for every fixed `(d, m)`, while
  the degree exponent in `log(S + n)` is `2^{O_m(d)}` rather than `O_m(d)` (Beigel–Tarui's paper
  uses a tighter simultaneous multi-modulus composition to keep the exponent linear in `d` for
  composite `m` as well).
- **Non-uniform coin fixing vs. uniformity:** Derandomization via `adleman_multi_trial_derandomize`
  is non-uniform (extracting one fixed coin tuple `rs` via finite counting and `Classical.choice`,
  giving non-uniform `SYM⁺` circuits). Explicit `P`-uniform or `DLOGTIME`-uniform circuit
  synthesis (as used inside Williams's unconditional `NEXP ⊄ ACC⁰` separation via Nisan–Wigderson
  or deterministic evaluation of the randomized circuit) is not formalized here; the Williams
  bridges (`beigelTarui_acc0_williams_nexp_bridge` and
  `beigelTarui_modPoly_williams_nexp_lower_bound`) take the compilation/speedup hypotheses
  explicitly.
- **`TC⁰` frontier:** As formalized by `WilliamsACC0Bridge.symPlus_degree_monomial_barrier`,
  `MAJ ∘ MAJ` computes `PARITY` yet requires integer-PTF degree `≥ n`, and whenever
  `2 ^ splitK n * M_bound n ≥ 2 ^ n`, the `fastZetaNat` batch-SAT speedup fails to beat `2 ^ n`.
  The Beigel–Tarui `ACC⁰ ⊆ SYM⁺` collapse therefore does not extend directly to `TC⁰`.
-/

namespace PNP.ACCSymPlusBeigelTarui94Atlas

open PNP.BeigelTarui
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound (AC0Circuit parityWord parity_not_in_AC0)
open PNP.WilliamsPolynomialMethod (maskToWord wordToMask)
open PNP.WilliamsACC0Bridge
open PNP.EasyWitnessWilliamsBridge (WilliamsComplexitySystem SuccinctTableVerifier HasEasyWitnesses
  DefectCircuitSpec)

/-- Concrete `k = 2` witness: `beigelTaruiPoly 2 = 3 * X^2 - 2 * X^3` (Toda's cubic), exact
`natDegree = 3`, `L₁`-norm `≤ 8`, and exact mod-`m^2` amplification. -/
theorem btPoly_k2_toda_cubic :
    beigelTaruiPoly 2 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 ∧
    (beigelTaruiPoly 2).natDegree = 3 ∧
    polyL1Norm (beigelTaruiPoly 2) ≤ 8 ∧
    (∀ (m : ℕ) (x : ℤ), x ≡ 0 [ZMOD (m : ℤ)] →
      (beigelTaruiPoly 2).eval x ≡ 0 [ZMOD ((m ^ 2 : ℕ) : ℤ)]) ∧
    (∀ (m : ℕ) (x : ℤ), x ≡ 1 [ZMOD (m : ℤ)] →
      (beigelTaruiPoly 2).eval x ≡ 1 [ZMOD ((m ^ 2 : ℕ) : ℤ)]) :=
  ⟨beigelTaruiPoly_two,
   beigelTaruiPoly_natDegree_eq (k := 2) (by omega),
   by simpa using beigelTaruiPoly_l1Norm_le (k := 2) (by omega),
   fun m x h => beigelTaruiPoly_modEq_zero 2 m x h,
   fun m x h => beigelTaruiPoly_modEq_one (k := 2) (by omega) m x h⟩

/-- Concrete `k = 3` witness: `beigelTaruiPoly 3` has exact `natDegree = 5` (strictly beating
Toda's iterated degree `3 ^ 2 = 9`), `L₁`-norm `≤ 64`, and exact mod-`m^3` amplification. -/
theorem btPoly_k3_exact_deg5 :
    (beigelTaruiPoly 3).natDegree = 5 ∧
    (beigelTaruiPoly 3).natDegree < 3 ^ 2 ∧
    polyL1Norm (beigelTaruiPoly 3) ≤ 64 ∧
    (∀ (m : ℕ) (x : ℤ), x ≡ 0 [ZMOD (m : ℤ)] →
      (beigelTaruiPoly 3).eval x ≡ 0 [ZMOD ((m ^ 3 : ℕ) : ℤ)]) ∧
    (∀ (m : ℕ) (x : ℤ), x ≡ 1 [ZMOD (m : ℤ)] →
      (beigelTaruiPoly 3).eval x ≡ 1 [ZMOD ((m ^ 3 : ℕ) : ℤ)]) :=
  ⟨beigelTaruiPoly_natDegree_eq (k := 3) (by omega),
   by rw [beigelTaruiPoly_natDegree_eq (k := 3) (by omega)]; omega,
   by simpa using beigelTaruiPoly_l1Norm_le (k := 3) (by omega),
   fun m x h => beigelTaruiPoly_modEq_zero 3 m x h,
   fun m x h => beigelTaruiPoly_modEq_one (k := 3) (by omega) m x h⟩

/-- Concrete composite witness at `m = 6 = 2 * 3` (the canonical non-prime-power modulus where
Smolensky's single-prime polynomial method fails): every well-formed `ACC0Circuit 6` compiles to a
`SymPlusCircuit` of polylogarithmic degree and quasipolynomial size. -/
theorem mod6_acc0_in_symPlus (C : ACC0Circuit 6) (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let M₀ := 2 * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
    let r := (primePowerFactors 6).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S))
    let δ_max := max (max ℓ 6) 1
    let B₀ := max T 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * 6 * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n + 1) ^ SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      ∀ w : Word, w.length = n → SP.evalWord w = C.eval w := by
  dsimp only
  obtain ⟨SP, hdeg, hlen, _, hwb, _, hword, _⟩ :=
    beigelTarui_acc0_subset_symPlus (m := 6) (by omega) C hwf
  exact ⟨SP, hdeg, hlen, hwb, hword⟩

/-- Concrete composite non-squarefree witness at `m = 12 = 2 ^ 2 * 3` (exercising both Lucas's
prime-power `MOD_4` representation and composite `OR` combination): every well-formed
`ACC0Circuit 12` compiles to a `SymPlusCircuit` of polylogarithmic degree and quasipolynomial size. -/
theorem mod12_acc0_in_symPlus (C : ACC0Circuit 12) (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let M₀ := 2 * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
    let r := (primePowerFactors 12).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S))
    let δ_max := max (max ℓ 12) 1
    let B₀ := max T 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * 12 * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ SP : SymPlusCircuit n,
      SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      SP.terms.length ≤ (n + 1) ^ SP.deg ∧
      Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      ∀ w : Word, w.length = n → SP.evalWord w = C.eval w := by
  dsimp only
  obtain ⟨SP, hdeg, hlen, _, hwb, _, hword, _⟩ :=
    beigelTarui_acc0_subset_symPlus (m := 12) (by omega) C hwf
  exact ⟨SP, hdeg, hlen, hwb, hword⟩

/-- Live bridge `AC⁰[3] ⊆ ACC⁰[3] ⊆ SYM⁺`: every well-formed `AC0ParityLowerBound.AC0Circuit`
embeds via `WilliamsACC0Bridge.ac0ToACC0` into `ACC0Circuit 3` (`3 = 3 ^ 1`) and compiles via
sharp prime-power Beigel–Tarui to a `SymPlusCircuit` with strictly linear-in-`d` degree exponent
and linear-in-`n` weight bound. -/
theorem ac0_subset_acc0_subset_symPlus (C : AC0Circuit) (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let T := 6 * (n + 1)
    let ℓ := Nat.log 3 (4 * T * (S + 1)) + 1
    let k := ampExp 3 T
    let D_deg := (2 * k - 1) * (max 2 (ℓ * 2)) ^ d
    ∃ SP : SymPlusCircuit n,
      SP.deg = D_deg ∧
      SP.weightBound = 3 ^ k ∧
      3 ^ k ≤ 3 * max T 1 ∧
      SP.terms.length ≤ (n + 1) ^ D_deg ∧
      ∀ w : Word, w.length = n → SP.evalWord w = C.eval w := by
  dsimp only
  obtain ⟨heval, hwf3, hdep3⟩ := ac0ToACC0_spec C
  have hC3 : (ac0ToACC0 C).WellFormed := hwf3 hwf
  have hp3 : Nat.Prime 3 := Nat.prime_three
  obtain ⟨SP, hdeg, hwb, hpk, hlen, _, hword, _⟩ :=
    beigelTarui_acc0_primePow_subset_symPlus (p := 3) (e := 1) hp3 le_rfl (ac0ToACC0 C) hC3
  have hgl : (ac0ToACC0 C).gates.length = C.gates.length := by simp [ac0ToACC0]
  rw [hgl, hdep3] at hdeg hlen
  let SP' : SymPlusCircuit C.varCount := SP
  refine ⟨SP', ?_, hwb, hpk, ?_, fun w hw => (hword w hw).trans (heval w)⟩
  · simpa [SP', ac0ToACC0] using hdeg
  · simpa [SP', ac0ToACC0] using hlen

/-- Sharp separation between `AC⁰[3]` and `SYM⁺` (via `ACC⁰[2]`):
1. Every `AC⁰[3]` circuit embeds into `SYM⁺` with sharp linear-in-`d` degree exponent;
2. `PARITY` (`MOD_2`) lies in `SYM⁺` at degree `1`, `n` monomials, and weight `1`;
3. Yet no constant-depth polynomial-size family of `AC⁰[3]` circuits computes `PARITY`
   (`AC0ParityLowerBound.parity_not_in_AC0`). -/
theorem parity_ac0_vs_symPlus_separation :
    (∀ (C : AC0Circuit), C.WellFormed →
      ∃ SP : SymPlusCircuit C.varCount,
        ∀ w : Word, w.length = C.varCount → SP.evalWord w = C.eval w) ∧
    (∀ n : ℕ, (modMSymPlus 2 n).deg = 1 ∧ (modMSymPlus 2 n).terms.length = n ∧
      (modMSymPlus 2 n).weightBound = 1 ∧
      ∀ mask < 2 ^ n, (modMSymPlus 2 n).evalMask mask = modM 2 n mask) ∧
    (∀ (d A k : ℕ) (C : ℕ → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) := by
  refine ⟨fun C hwf => ?_, fun n => modM_in_symPlus_deg1 2 n,
    fun d A k C hwf hvc hdep hsz => parity_not_in_AC0 d A k C hwf hvc hdep hsz⟩
  obtain ⟨SP, _, _, _, _, hword⟩ := ac0_subset_acc0_subset_symPlus C hwf
  exact ⟨SP, hword⟩

/-- Live juxtaposition of Beigel–Tarui `ACC⁰ ⊆ SYM⁺` and the `TC⁰` monomial-count barrier
(`WilliamsACC0Bridge.symPlus_degree_monomial_barrier`): while every `ACC⁰[m]` circuit collapses to
a low-degree `SYM⁺` circuit supporting `fastZetaNat` batch `SAT`, `MAJ ∘ MAJ` computes `PARITY`
with `≤ n + 1` threshold gates yet forces PTF degree `≥ n`, and crossing `2^k · M ≥ 2^n` disables
the Williams `SYM⁺` batch-SAT speedup. -/
theorem beigelTarui_vs_tc0_monomial_barrier (n : ℕ) :
    (∀ {m : ℕ}, 2 ≤ m → ∀ (C : ACC0Circuit m), C.WellFormed →
      ∀ k ≤ C.varCount, ∃ SP : SymPlusCircuit (C.varCount - k),
        (((fastZetaNat (C.varCount - k)
          (buildNatCoeffTable (C.varCount - k) SP.terms)).map SP.symGate).any id = true ↔
          ∃ x < 2 ^ C.varCount, C.eval (maskToWord C.varCount x) = true)) ∧
    ((majMajParity n).level1.length ≤ n + 1 ∧
      (∀ x : Word, x.length = n → (majMajParity n).eval x = parityWord x) ∧
      (∀ P : IntPTF n,
        (∀ x : Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
        n ≤ P.deg)) ∧
    (∀ (S D_bound splitK M_bound T_compile : ℕ → ℕ),
      2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
      ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n)) := by
  refine ⟨fun hm C hwf k hk => ?_, (symPlus_degree_monomial_barrier n).2.2.1,
    (symPlus_degree_monomial_barrier n).2.2.2.2.2⟩
  obtain ⟨SP, _, _, _, hiff⟩ := acc0_fastZeta_sat_decider hm C hwf k hk
  exact ⟨SP, hiff⟩

/-- **Unified Beigel–Tarui (`1994`) `ACC⁰ ⊆ SYM⁺` Atlas (`BeigelTarui94Atlas`):**
Bundles all seven pillars of the formalization:
1. Exact degree-`(2k - 1)` modulus-amplifying polynomials with `L₁`-norm `≤ 2 ^ (3k - 3)` and
   concrete `k = 2, 3` witnesses;
2. Prime-power `MOD_{p^e}` representation via Lucas's theorem and general composite `MOD_m`
   decomposition;
3. Main Theorem 1A (`ACC⁰[m] ⊆ SYM⁺` for arbitrary composite `m ≥ 2`, including `m = 6, 12`) and
   Main Theorem 1B (sharp prime-power `ACC⁰[p^e] ⊆ SYM⁺` with linear depth exponent `d + 1`);
4. Main Theorem 2 (`SYM ∘ ACC⁰[m] ⊆ SYM⁺` and `MAJ ∘ ACC⁰[m] ⊆ SYM⁺`);
5. Main Theorem 3A (`acc0_fastZeta_sat_decider` and `beigelTarui_acc0_williams_nexp_bridge`);
6. Main Theorem 3B (`beigelTarui_modPoly_williams_nexp_lower_bound` directly instantiating
   `WilliamsACC0Bridge.AdmitsSymPlusBatchSAT`);
7. Cross-module `AC⁰[3] ⊆ SYM⁺` vs. `PARITY ∉ AC⁰[3]` separation and the `TC⁰` monomial barrier. -/
structure BeigelTarui94Atlas : Prop where
  -- Pillar 1: Exact degree-(2k - 1) Beigel-Tarui modulus-amplifying polynomial and L1 bound.
  modulus_poly :
    ∀ {k : ℕ}, 1 ≤ k →
      (beigelTaruiPoly k).natDegree = 2 * k - 1 ∧
      polyL1Norm (beigelTaruiPoly k) ≤ 2 ^ (3 * k - 3) ∧
      (∀ (m : ℕ) (x : ℤ), x ≡ 0 [ZMOD (m : ℤ)] →
        (beigelTaruiPoly k).eval x ≡ 0 [ZMOD ((m ^ k : ℕ) : ℤ)]) ∧
      (∀ (m : ℕ) (x : ℤ), x ≡ 1 [ZMOD (m : ℤ)] →
        (beigelTaruiPoly k).eval x ≡ 1 [ZMOD ((m ^ k : ℕ) : ℤ)])
  -- Pillar 2: Concrete Toda cubic (k = 2) and degree-5 (k = 3) witnesses.
  concrete_polys :
    (beigelTaruiPoly 2 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 ∧
      (beigelTaruiPoly 2).natDegree = 3) ∧
    ((beigelTaruiPoly 3).natDegree = 5 ∧ (beigelTaruiPoly 3).natDegree < 3 ^ 2)
  -- Pillar 3: Prime-power Lucas MOD_{p^e} characterization.
  lucas_prime_pow :
    ∀ {p e S : ℕ}, p.Prime →
      (p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j))
  -- Pillar 4: Main Theorem 1A (general composite ACC^0[m] <= SYM^+) and 1B (sharp prime-power).
  acc0_subset_symPlus :
    (∀ {m : ℕ}, 2 ≤ m → ∀ (C : ACC0Circuit m), C.WellFormed →
      let n := C.varCount
      let S := C.gates.length
      let d := C.depth
      let T := 3 * (2 * (n + 1))
      let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
      let r := (primePowerFactors m).length
      let L := 1 + (r + 1) * d
      let W_max := max n (T * ((r + 1) * S))
      let δ_max := max (max ℓ m) 1
      let U := max (max 1 (Nat.log 2 (max T 1) + 1))
        (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
      ∃ SP : SymPlusCircuit n,
        SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
        SP.terms.length ≤ (n + 1) ^ SP.deg ∧
        Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
        ∀ w : Word, w.length = n → SP.evalWord w = C.eval w) ∧
    (∀ {p e : ℕ}, p.Prime → 1 ≤ e → ∀ (C : ACC0Circuit (p ^ e)), C.WellFormed →
      let n := C.varCount
      let S := C.gates.length
      let d := C.depth
      let T := 6 * (n + 1)
      let ℓ := Nat.log p (4 * T * (S + 1)) + 1
      let k := ampExp p T
      let D_deg := (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d
      ∃ SP : SymPlusCircuit n,
        SP.deg = D_deg ∧
        SP.weightBound = p ^ k ∧
        p ^ k ≤ p * max T 1 ∧
        SP.terms.length ≤ (n + 1) ^ D_deg ∧
        ∀ w : Word, w.length = n → SP.evalWord w = C.eval w)
  -- Pillar 5: Main Theorem 2 (SYM o ACC^0[m] <= SYM^+ and MAJ o ACC^0[m] <= SYM^+).
  sym_and_maj_acc0_subset_symPlus :
    ∀ {m : ℕ}, 2 ≤ m → ∀ (n d : ℕ) (G : ℕ → Bool) (Cs : List (ACC0Circuit m)),
      (∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) →
      let S₀ := Cs.length
      let S_tot := natSumList Cs (fun C => C.gates.length)
      let T := 3 * ((S₀ + 1) * (n + 1))
      let ℓ := Nat.log 2 (4 * T * (S_tot + 1)) + 1
      let r := (primePowerFactors m).length
      let L := 1 + (r + 1) * d
      let W_max := max n (T * ((r + 1) * S_tot))
      let δ_max := max (max ℓ m) 1
      let U := max (max 1 (Nat.log 2 (max (T * S₀) 1) + 1))
        (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
      ∃ SP : SymPlusCircuit n,
        SP.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
        SP.terms.length ≤ (n + 1) ^ SP.deg ∧
        Nat.log 2 SP.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
        ∀ w : Word, w.length = n → SP.evalWord w = G (Cs.countP (fun C => C.eval w))
  -- Pillar 6: Main Theorem 3 (Williams fastZetaNat SAT & NEXP bridges).
  williams_bridges :
    (WilliamsComplexitySystem → ∀ {m depthBound : ℕ}, 2 ≤ m →
      ∀ {S D_bound sizeBound splitK T_fast : ℕ → ℕ},
        (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        HasACC0DefectCompilation m D_bound depthBound sizeBound splitK T_fast →
        (∃ n₀ : ℕ, ∀ n ≥ n₀,
          (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) → False) ∧
    (WilliamsComplexitySystem → ∀ {p : ℕ}
      {S D_bound degBound splitK T_compile : ℕ → ℕ},
        (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) →
        (∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound) →
        HasModPDefectPoly p D_bound degBound →
        (∀ n, splitK n ≤ n) →
        (∃ n₀ : ℕ, ∀ n ≥ n₀,
          (S n + symPlusSatTime splitK
            (fun m => (m + 1) ^ ((2 * (splitK m + 1) - 1) * degBound m)) T_compile n +
            D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) → False)
  -- Pillar 7: Live AC^0[3] vs. PARITY separation and TC^0 monomial-count barrier.
  ac0_and_tc0_bridges :
    (∀ (C : AC0Circuit), C.WellFormed →
      ∃ SP : SymPlusCircuit C.varCount,
        ∀ w : Word, w.length = C.varCount → SP.evalWord w = C.eval w) ∧
    (∀ (d A k : ℕ) (C : ℕ → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ n : ℕ, ∀ P : IntPTF n,
      (∀ x : Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
      n ≤ P.deg)

/-- **Unconditional Proof of `BeigelTarui94Atlas` (`beigelTarui94_atlas`):**
Establishes all seven pillars of Beigel–Tarui (`1994`) and their live bridges into
`PNP.AC0ParityLowerBound` and `PNP.WilliamsACC0Bridge`, completely proved using only standard Lean
axioms. -/
theorem beigelTarui94_atlas : BeigelTarui94Atlas where
  modulus_poly hk :=
    ⟨beigelTaruiPoly_natDegree_eq hk, beigelTaruiPoly_l1Norm_le hk,
     fun m x h => beigelTaruiPoly_modEq_zero _ m x h,
     fun m x h => beigelTaruiPoly_modEq_one hk m x h⟩
  concrete_polys :=
    ⟨⟨btPoly_k2_toda_cubic.1, btPoly_k2_toda_cubic.2.1⟩,
     ⟨btPoly_k3_exact_deg5.1, btPoly_k3_exact_deg5.2.1⟩⟩
  lucas_prime_pow := fun {p e S} hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact prime_pow_dvd_iff_forall_choose e S
  acc0_subset_symPlus := by
    refine ⟨fun hm C hwf => ?_, fun hp he C hwf => ?_⟩
    · obtain ⟨SP, hdeg, hlen, _, hwb, _, hword, _⟩ :=
        beigelTarui_acc0_subset_symPlus hm C hwf
      exact ⟨SP, hdeg, hlen, hwb, hword⟩
    · obtain ⟨SP, hdeg, hwb, hpk, hlen, _, hword, _⟩ :=
        beigelTarui_acc0_primePow_subset_symPlus hp he C hwf
      exact ⟨SP, hdeg, hwb, hpk, hlen, hword⟩
  sym_and_maj_acc0_subset_symPlus hm n d G Cs hCs := by
    obtain ⟨SP, hdeg, hlen, _, hwb, _, hword, _⟩ :=
      beigelTarui_sym_acc0_subset_symPlus hm n d G Cs hCs
    exact ⟨SP, hdeg, hlen, hwb, hword⟩
  williams_bridges :=
    ⟨fun sys {_ _} hm {_ _ _ _ _} hEasy hDef hComp hFast =>
      beigelTarui_acc0_williams_nexp_bridge sys hm hEasy hDef hComp hFast,
     fun sys {_ _ _ _ _ _} hEasy hDef hPoly hSplit hFast =>
      beigelTarui_modPoly_williams_nexp_lower_bound sys hEasy hDef hPoly hSplit hFast⟩
  ac0_and_tc0_bridges :=
    ⟨parity_ac0_vs_symPlus_separation.1,
     parity_ac0_vs_symPlus_separation.2.2,
     fun n => (beigelTarui_vs_tc0_monomial_barrier n).2.1.2.2⟩

end PNP.ACCSymPlusBeigelTarui94Atlas
