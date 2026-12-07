/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussLineCountAndSpeedupTheorem
import PNP.KrajicekDiagonalizationHierarchy
import PNP.BussFregePHPPolyProof
import PNP.CDCLRestartsEquivDAGRes

/-!
# Speed-Up Separations, Line/Symbol Gaps, and the Optimality Barrier

This module connects the proof-length machinery of `PNP.GodelProofLengthAndSkeletonCore` and
`PNP.BussLineCountAndSpeedupTheorem` (Gödel 1936, Parikh 1973, Buss 1994) to the length-indexed
proof relations of `PNP.FinitisticConsistencyAndRefCore` and the reflection hierarchy of
`PNP.KrajicekDiagonalizationHierarchy` (Krajíček and Pudlák 1989).

## Main definitions

* `ofArith T`: the length-indexed proof relation (`ProofRel`) of a length-measured proof system.
* `tmLang`, `lukLines`, `lukSymbols`, `sfLukLines`, `sfLukSymbols`: schematic propositional
  formulas with the Łukasiewicz–Frege system and its Substitution Frege extension, measured by lines
  and by symbols.
* `haltLang`, `haltRel`, `reflRel`: halting statements with the base system `haltSys` and its
  reflection extension `reflSys`.
* `SuperpolySpeedup P Q`: `Q` beats `P` at every polynomial bound on some formula.

## Main results

1. **Line/symbol separations (`lukSymbols_superpoly_in_lines`, `sfLines_vs_symbols_superpoly`):**
   unconditionally, for every polynomial `c * (L + 1) ^ k` in the number of lines `L` there are
   tautologies (`dbl n`, `sq m`) with `L`-line proofs and no proofs of that many symbols; the gap is
   exponential for Frege and doubly exponential for Substitution Frege
   (`PNP.BussLineCountAndSpeedupTheorem.lines_symbols_exp_gap`,
   `PNP.BussLineCountAndSpeedupTheorem.lines_symbols_double_exp_gap`). Lines simulate symbols
   (`lukLines_simulates_lukSymbols`) and Substitution Frege lines simulate Frege lines
   (`sfLukLines_simulates_lukLines`).
2. **Unconditional strict reflection extension (`halt_strict_reflection`):** in the simulation
   preorder of `PNP.FinitisticConsistencyAndRefCore`, `reflRel` simulates `haltRel` but not
   conversely; this is the Gödel–Buss speed-up instantiated for every polynomial bound
   (`haltRel_superpoly_reflRel`).
3. **Published CNF separations (`published_cnf_separations`):** tree-like resolution does not
   `p`-simulate Frege, tree-like resolution is strictly below regular resolution, `Res(k)` is
   strictly below `Res(k + 1)` and below `AC⁰`-Frege, all proved unconditionally in the library.
4. **Optimality barrier (`optimalIn_iff_no_superpolySpeedup`, `optimal_no_superpoly_speedup`,
   `polyBounded_simulates_sound`, `coNP_in_NP_gives_speedup_immune_verifier`,
   `krajicek_reflection_speedup_of_not_optimal`):** a proof system is immune to superpolynomial
   speed-ups by every admissible system exactly when it is optimal; a polynomially bounded system
   (which exists iff `coSatWord ∈ NP`) is immune to speed-ups by every sound system; a non-optimal
   system that instantiates reflection is superpolynomially sped up by its reflection extension
   `P + Ref_Q`, the propositional counterpart of Gödel's `T + Con(T)`.

## Scope

The line/symbol lower bounds come from the size of the proved formula, so they measure the
number of lines against symbols and vanish once formula size is added to the budget (as in the
`Simulates` preorder). The separations Frege versus Extended Frege and `P` versus `P + Ref_P` for
Frege-like `P` are open problems and are not claimed; the reflection separation is conditional on
the failure of polynomial self-reflection, as in `PNP.KrajicekDiagonalizationHierarchy`.
-/

namespace PNP.BussArithmeticalSpeedupSeparations

open PNP.GodelProofLengthAndSkeletonCore
open PNP.BussLineCountAndSpeedupTheorem
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.KrajicekDiagonalizationHierarchy

/-! ## Section 1: Proof relations of length-measured systems -/

/-- The length-indexed proof relation of a length-measured proof system. -/
def ofArith {L : PropLanguage} (T : ArithProofSystem L.F) : ProofRel L where
  Proves := fun φ n => HasProofLe T φ n
  mono := fun h hp => hp.mono h

/-- A length-nonincreasing proof translation gives a simulation (with `c = 1`, `k = 1`). -/
theorem simulates_ofArith_of_embed {L : PropLanguage} {T T' : ArithProofSystem L.F}
    (embed : T'.Proof → T.Proof) (hpr : ∀ q φ, T'.proves q φ → T.proves (embed q) φ)
    (hlen : ∀ q, T.len (embed q) ≤ T'.len q) : Simulates (ofArith T) (ofArith T') := by
  refine ⟨1, 1, fun φ n ⟨q, hq, hl⟩ => ⟨embed q, hpr q φ hq, ?_⟩⟩
  have := hlen q
  simp only [Nat.pow_one, Nat.one_mul]
  omega

/-- `Q` beats `P` at every polynomial bound: for all `c, k` some formula has a `Q`-proof of length
`n` but no `P`-proof of length `c * (size + n + 1) ^ k`. -/
def SuperpolySpeedup {L : PropLanguage} (P Q : ProofRel L) : Prop :=
  ∀ c k : Nat, ∃ (φ : L.F) (n : Nat), Q.Proves φ n ∧ ¬ P.Proves φ (c * (L.size φ + n + 1) ^ k)

/-- Failure of simulation is exactly a superpolynomial speed-up. -/
theorem not_simulates_iff_superpolySpeedup {L : PropLanguage} (P Q : ProofRel L) :
    ¬ Simulates P Q ↔ SuperpolySpeedup P Q := by
  constructor
  · intro h c k
    obtain ⟨⟨φ, n⟩, hq, hp⟩ := exists_hard_pair h c k
    exact ⟨φ, n, hq, hp⟩
  · rintro h ⟨c, k, hs⟩
    obtain ⟨φ, n, hq, hp⟩ := h c k
    exact hp (hs φ n hq)

/-! ## Section 2: Lines versus symbols for Frege and Substitution Frege -/

/-- Schematic propositional formulas with symbol count as size and Boolean validity as truth. -/
def tmLang : PropLanguage := ⟨Tm, Tm.size, Taut⟩

/-- The Łukasiewicz–Frege system measured by lines. -/
def lukLines : ProofRel tmLang := ofArith (L := tmLang) (hilbertLines luk)

/-- The Łukasiewicz–Frege system measured by symbols. -/
def lukSymbols : ProofRel tmLang := ofArith (L := tmLang) (hilbertSymbols luk)

/-- Substitution Frege over `luk` measured by lines. -/
def sfLukLines : ProofRel tmLang := ofArith (L := tmLang) (sfLines luk)

/-- Substitution Frege over `luk` measured by symbols. -/
def sfLukSymbols : ProofRel tmLang := ofArith (L := tmLang) (sfSymbols luk)

/-- The line-measured Frege relation is sound. -/
theorem lukLines_isSound : lukLines.IsSound := fun _ _ ⟨_, hp, _⟩ => luk_sound hp

/-- The symbol-measured Frege relation is sound. -/
theorem lukSymbols_isSound : lukSymbols.IsSound := fun _ _ ⟨_, hp, _⟩ => luk_sound hp

/-- The line-measured Substitution Frege relation is sound. -/
theorem sfLukLines_isSound : sfLukLines.IsSound := fun _ _ ⟨_, hp, _⟩ => sfLuk_sound hp

/-- The symbol-measured Substitution Frege relation is sound. -/
theorem sfLukSymbols_isSound : sfLukSymbols.IsSound := fun _ _ ⟨_, hp, _⟩ => sfLuk_sound hp

/-- Lines simulate symbols: every proof has at most as many lines as symbols. -/
theorem lukLines_simulates_lukSymbols : Simulates lukLines lukSymbols :=
  simulates_ofArith_of_embed (L := tmLang) (T := hilbertLines luk) (T' := hilbertSymbols luk)
    id (fun _ _ h => h) (fun π => lines_le_symLen π.1 π.2.1)

/-- Every Hilbert proof is a Substitution Frege proof with the same lines. -/
theorem sfProves_of_proves {H : HilbertSystem} {S : List Just} {fs : Nat → Tm}
    {τs : Nat → Subst} {φ : Tm} (h : Proves H S fs τs φ) :
    SFProves H (S.map SFJust.hil) fs τs φ := by
  refine ⟨fun he => h.ne (List.map_eq_nil_iff.mp he), fun i hi => ?_, ?_⟩
  · have hi' : i < S.length := by simpa using hi
    have hat : sfAt (S.map SFJust.hil) i = SFJust.hil (jAt S i) := by
      simp [sfAt, jAt, List.getElem?_eq_getElem hi']
    rw [hat]
    exact h.valid i hi'
  · simpa using h.concl

/-- Substitution Frege lines simulate Frege lines (with the same line count). -/
theorem sfLukLines_simulates_lukLines : Simulates sfLukLines lukLines :=
  simulates_ofArith_of_embed (L := tmLang) (T := sfLines luk) (T' := hilbertLines luk)
    (fun π => (π.1.map SFJust.hil, π.2.1, π.2.2)) (fun _ _ h => sfProves_of_proves h)
    (fun π => by simp [sfLines, hilbertLines, lines])

/-- Polynomials in `n` grow slower than `2 ^ n`, in the form used for line budgets. -/
theorem poly_lt_two_pow (c k a : Nat) : ∃ n : Nat, c * (n + a + 1) ^ k < 2 ^ n := by
  obtain ⟨n, hn2, hn⟩ := PNP.BussFregePHP.exp_dominates_poly k (c * (a + 1) ^ k)
  refine ⟨n, Nat.lt_of_le_of_lt ?_ hn⟩
  have h1 : n + a + 1 ≤ (a + 1) * (n + 2) := by
    have : (a + 1) * (n + 2) = a * n + n + 2 * a + 2 := by ring
    omega
  calc c * (n + a + 1) ^ k ≤ c * ((a + 1) * (n + 2)) ^ k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
    _ = c * (a + 1) ^ k * (n + 2) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- **Frege symbols are superpolynomial in Frege lines (unconditional):** for every polynomial
budget `c * (L + 1) ^ k` in the line count `L`, some tautology `dbl n` has a `luk` proof with
`L = 5 + 2n` lines and no `luk` proof with that many symbols. -/
theorem lukSymbols_superpoly_in_lines (c k : Nat) :
    ∃ n : Nat, lukLines.Proves (dbl n) (5 + 2 * n) ∧
      ¬ lukSymbols.Proves (dbl n) (c * (5 + 2 * n + 1) ^ k) := by
  obtain ⟨n, hn⟩ := poly_lt_two_pow (c * 2 ^ k) k 2
  obtain ⟨hl, hs⟩ := lines_symbols_exp_gap n
  refine ⟨n, hl, fun hp => hs (HasProofLe.mono ?_ hp)⟩
  have h1 : 5 + 2 * n + 1 ≤ 2 * (n + 2 + 1) := by omega
  have h2 : c * (5 + 2 * n + 1) ^ k ≤ c * 2 ^ k * (n + 2 + 1) ^ k := by
    calc c * (5 + 2 * n + 1) ^ k ≤ c * (2 * (n + 2 + 1)) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
      _ = c * 2 ^ k * (n + 2 + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
  have h3 : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- **Substitution Frege lines versus symbols (unconditional):** for every polynomial budget in
the line count, some tautology `sq m` has a Substitution Frege proof with `7 + m` lines and no
Substitution Frege proof (in particular no Frege proof) with that many symbols. -/
theorem sfLines_vs_symbols_superpoly (c k : Nat) :
    ∃ m : Nat, sfLukLines.Proves (sq m) (7 + m) ∧
      ¬ sfLukSymbols.Proves (sq m) (c * (7 + m + 1) ^ k) ∧
      ¬ lukSymbols.Proves (sq m) (c * (7 + m + 1) ^ k) := by
  obtain ⟨m, hm⟩ := poly_lt_two_pow c k 7
  obtain ⟨hl, hs⟩ := lines_symbols_double_exp_gap m
  have hlt : 2 ^ m < 2 ^ (2 ^ (m + 1)) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))
  have hb : c * (7 + m + 1) ^ k ≤ 2 ^ (2 ^ (m + 1)) - 1 := by
    have : 7 + m + 1 = m + 7 + 1 := by omega
    rw [this]
    omega
  have hsf : ¬ sfLukSymbols.Proves (sq m) (c * (7 + m + 1) ^ k) := fun hp => hs (HasProofLe.mono hb hp)
  refine ⟨m, hl, hsf, fun ⟨⟨S, fs, τs⟩, hp, hlen⟩ => hsf ⟨⟨S.map SFJust.hil, fs, τs⟩,
    sfProves_of_proves hp, ?_⟩⟩
  have : symLen (S.map SFJust.hil) fs = symLen S fs := by simp [symLen]
  show symLen (S.map SFJust.hil) fs ≤ _
  rw [this]
  exact hlen

/-! ## Section 3: An unconditional strict reflection extension for halting statements -/

open Nat.Partrec

/-- Halting statements about `Nat.Partrec.Code` programs, with trivial size (lengths only). -/
def haltLang : PropLanguage := ⟨Code, fun _ => 0, Halts⟩

/-- The base halting proof relation. -/
def haltRel : ProofRel haltLang := ofArith (L := haltLang) haltSys

/-- The reflection-extended halting proof relation. -/
def reflRel : ProofRel haltLang := ofArith (L := haltLang) reflSys

/-- The base relation is sound. -/
theorem haltRel_isSound : haltRel.IsSound := fun φ _ ⟨p, hp, _⟩ => haltSys_sound p φ hp

/-- The base relation is complete for halting statements. -/
theorem haltRel_isComplete : haltRel.IsComplete := fun φ h =>
  let ⟨p, hp⟩ := haltSys_complete φ h
  ⟨haltSys.len p, p, hp, Nat.le_refl _⟩

/-- The reflection extension is sound. -/
theorem reflRel_isSound : reflRel.IsSound := fun φ _ ⟨q, hq, _⟩ => reflSys_sound q φ hq

/-- The reflection extension simulates the base relation. -/
theorem reflRel_simulates_haltRel : Simulates reflRel haltRel :=
  simulates_ofArith_of_embed (L := haltLang) (T := reflSys) (T' := haltSys) Sum.inl
    (fun _ _ h => h) (fun _ => Nat.le_refl _)

/-- Polynomials `n ↦ c * (n + 1) ^ k` are computable. -/
theorem polyFun_computable (c k : Nat) : Computable (fun n : Nat => c * (n + 1) ^ k) := by
  have hmul : Computable₂ (fun a b : Nat => a * b) := Primrec.nat_mul.to_comp
  induction k with
  | zero => exact (Computable.const c).of_eq fun n => by simp
  | succ k ih =>
    exact (hmul.comp ih Computable.succ).of_eq fun n => by
      rw [Nat.pow_succ, Nat.mul_assoc]

/-- **The Gödel–Buss speed-up beats every polynomial:** the reflection extension speeds up the
base system superpolynomially. -/
theorem haltRel_superpoly_reflRel : SuperpolySpeedup haltRel reflRel := by
  intro c k
  obtain ⟨φ, q, ⟨hq, _, hlt⟩, _, _⟩ :=
    concrete_godel_speedup (fun n => c * (n + 1) ^ k) (polyFun_computable c k) 0
  refine ⟨φ, reflSys.len q, ⟨q, hq, Nat.le_refl _⟩, fun ⟨p, hp, hl⟩ => ?_⟩
  have h1 : c * (reflSys.len q + 1) ^ k < haltSys.len p := hlt p hp
  have h2 : haltSys.len p ≤ c * (0 + reflSys.len q + 1) ^ k := hl
  rw [Nat.zero_add] at h2
  omega

/-- **Unconditional strict reflection extension:** `reflRel` simulates `haltRel`, and `haltRel`
does not simulate `reflRel`. -/
theorem halt_strict_reflection : Simulates reflRel haltRel ∧ ¬ Simulates haltRel reflRel :=
  ⟨reflRel_simulates_haltRel,
    (not_simulates_iff_superpolySpeedup haltRel reflRel).mpr haltRel_superpoly_reflRel⟩

/-! ## Section 4: Published unconditional separations of CNF refutation systems -/

/-- **Published unconditional separations**, collected: tree-like resolution does not
`p`-simulate Frege; regular resolution strictly `p`-dominates tree-like resolution; `Res(k)` is
strictly below `Res(k + 1)` and below depth-`d` `AC⁰`-Frege in the simulation preorder. -/
theorem published_cnf_separations :
    ¬ PNP.BussFregePHP.PSimulates PNP.BussFregePHP.treeResSystem PNP.BussFregePHP.pkFregeSystem ∧
    (PNP.BussFregePHP.PSimulates PNP.RegularResAndROBP.regularResSystem
        PNP.BussFregePHP.treeResSystem ∧
      ¬ PNP.BussFregePHP.PSimulates PNP.BussFregePHP.treeResSystem
        PNP.RegularResAndROBP.regularResSystem) ∧
    (∀ k : Nat, 1 ≤ k →
      Simulates (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem (k + 1)))
          (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem k)) ∧
        ¬ Simulates (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem k))
          (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem (k + 1)))) ∧
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d →
      Simulates (ofCNFSystem (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d))
          (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem k)) ∧
        ¬ Simulates (ofCNFSystem (PNP.ResKCoreAndHierarchy.resKSystem k))
          (ofCNFSystem (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d))) :=
  ⟨PNP.BussFregePHP.treeRes_cannot_p_simulate_frege,
    PNP.CDCLRestartsEquivDAGRes.regularRes_strictly_p_dominates_treeRes,
    resK_succ_strict, resK_below_ac0Frege⟩

/-! ## Section 5: The optimality barrier -/

/-- **Speed-up immunity is optimality:** a proof relation is optimal in an admissible class
exactly when no admissible relation speeds it up superpolynomially. -/
theorem optimalIn_iff_no_superpolySpeedup {L : PropLanguage} (Adm : ProofRel L → Prop)
    (P : ProofRel L) :
    OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → ¬ SuperpolySpeedup P Q := by
  constructor
  · intro h Q hQ hs
    exact (not_simulates_iff_superpolySpeedup P Q).mpr hs (h Q hQ)
  · intro h Q hQ
    exact Classical.byContradiction fun hn =>
      h Q hQ ((not_simulates_iff_superpolySpeedup P Q).mp hn)

/-- **An optimal system admits no superpolynomial speed-up on any family:** every family with
polynomial-size proofs in an admissible `Q` has polynomial-size proofs in an optimal `P`. -/
theorem optimal_no_superpoly_speedup {L : PropLanguage} {Adm : ProofRel L → Prop} {P Q : ProofRel L}
    (hopt : OptimalIn Adm P) (hQ : Adm Q) {ι : Type} (τ : ι → L.F)
    (hQτ : ∃ c k : Nat, ∀ i : ι, Q.Proves (τ i) (c * (L.size (τ i) + 1) ^ k)) :
    ∃ c k : Nat, ∀ i : ι, P.Proves (τ i) (c * (L.size (τ i) + 1) ^ k) := by
  refine Classical.byContradiction fun hne => ?_
  refine not_simulates_of_hard_family τ hQτ (fun c k => ?_) (hopt Q hQ)
  exact Classical.byContradiction fun hall =>
    hne ⟨c, k, fun i => Classical.byContradiction fun hi => hall ⟨i, hi⟩⟩

/-- **Polynomially bounded systems are immune to speed-ups by sound systems:** a polynomially
bounded relation simulates every sound relation. -/
theorem polyBounded_simulates_sound {L : PropLanguage} {P Q : ProofRel L} (hP : PolyBounded P)
    (hQ : Q.IsSound) : Simulates P Q := by
  obtain ⟨c, k, h⟩ := hP
  refine ⟨c, k, fun φ n hq => P.mono ?_ (h φ (hQ φ n hq))⟩
  exact pow_term_mono (Nat.le_refl c) (by omega)

/-- **`coSatWord ∈ NP` yields a speed-up-immune verifier:** if `coSatWord ∈ NP` (equivalently
`NP = coNP`), some Cook–Reckhow verifier is optimal, so no verifier speeds it up
superpolynomially. -/
theorem coNP_in_NP_gives_speedup_immune_verifier
    (h : PNP.SATCertificate.InNP PNP.OptimalProofSystems.coSatWord) :
    ∃ U : PNP.OptimalProofSystems.CookReckhowVerifier,
      PNP.OptimalProofSystems.IsOptimalProofSystem U ∧
        ∀ Q : ProofRel wordLang, VerifierAdm Q → ¬ SuperpolySpeedup (ofVerifier U) Q := by
  obtain ⟨U, hU⟩ :=
    PNP.OptimalProofSystems.inNP_coSatWord_iff_exists_polyBounded_verifier.mp h
  have hpb : PolyBounded (ofVerifier U) := (polyBounded_ofVerifier_iff U).mpr hU
  have hopt : OptimalIn VerifierAdm (ofVerifier U) := by
    rintro Q ⟨V, rfl⟩
    exact polyBounded_simulates_sound hpb (ofVerifier_isSound V)
  exact ⟨U, (isOptimalProofSystem_iff_optimalIn U).mpr hopt,
    (optimalIn_iff_no_superpolySpeedup VerifierAdm _).mp hopt⟩

/-- A speed-up-immune verifier witnesses the `CoNP_Q4` model statement of
`PNP.OptimalProofSystems`. -/
theorem speedup_immune_verifier_gives_coNP_Q4 (U : PNP.OptimalProofSystems.CookReckhowVerifier)
    (h : ∀ Q : ProofRel wordLang, VerifierAdm Q → ¬ SuperpolySpeedup (ofVerifier U) Q) :
    PNP.OptimalProofSystems.CoNP_Q4_Model := by
  have hopt : OptimalIn VerifierAdm (ofVerifier U) :=
    (optimalIn_iff_no_superpolySpeedup VerifierAdm _).mpr h
  exact PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4 U
    ((isOptimalProofSystem_iff_optimalIn U).mpr hopt)

/-- **Speed-up by reflection (Krajíček–Pudlák, propositional Gödel–Buss):** if `P` instantiates
the reflection principles of an admissible class and is not optimal there, then for some
admissible `Q` the reflection extension `P + Ref_Q` speeds up `P` superpolynomially while proving
`Ref_Q` in polynomial length. -/
theorem krajicek_reflection_speedup_of_not_optimal {L : PropLanguage} (Rs : RefScheme L)
    (Adm : ProofRel L → Prop) (P : ProofRel L)
    (hInst : ∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q)) (hnot : ¬ OptimalIn Adm P) :
    ∃ Q : ProofRel L, Adm Q ∧ PolyProvesRef (addRef P (Rs Q)) (Rs Q) ∧
      Simulates (addRef P (Rs Q)) P ∧ SuperpolySpeedup P (addRef P (Rs Q)) := by
  obtain ⟨Q, hQ, _, _, href, hsim, hns⟩ :=
    krajicek_hard_reflection_of_not_optimal Rs Adm P hInst hnot
  exact ⟨Q, hQ, href, hsim, (not_simulates_iff_superpolySpeedup _ _).mp hns⟩

end PNP.BussArithmeticalSpeedupSeparations
