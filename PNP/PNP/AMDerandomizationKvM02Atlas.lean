/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KvMAMDerandomizationAndGNICollapse
import PNP.BogdanovTrevisanAMDerandCore

/-!
# Atlas: Klivans–van Melkebeek Derandomization of Arthur–Merlin Protocols

This module collects the four-part development of Klivans and van Melkebeek, *Graph
Nonisomorphism Has Subexponential Size Proofs Unless the Polynomial-Time Hierarchy Collapses*
(*SIAM J. Comput.* 31(5):1501–1526, 2002; *STOC 1999*, pp. 659–667), and relates it to
published modules.

1. **Oracle circuits** (`PNP.KvMOracleCircuitHardnessCore`): straight-line circuits with gates
   querying an arbitrary oracle, composition, juntas, the relativized next-bit predictor, the
   circuit-satisfiability oracle `CSAT`, one-query circuits for existential verifiers, and
   single-valued nondeterministic circuits. Collected in `kvm_oracle_circuit_pillar`.
2. **The generator** (`PNP.KvMNWGeneratorForAMCore`): Nisan–Wigderson reconstruction and security
   against `A`-oracle circuits for every `A`, with the polynomial design, plus multilinear
   extension and local self-correction by black-box line queries. Collected in
   `kvm_generator_pillar`.
3. **Derandomization** (`PNP.KvMAMDerandomizationAndGNICollapse`): exact simulation of `AM` by
   seed enumeration from a `(1/6)`-fooling generator, the `CSAT`-oracle form, hardness to
   derandomization, the dichotomy, and the `MA`, `BPP`, and relativized-hierarchy variants.
   Collected in `kvm_derandomization_pillar`.
4. **Sanity check and published companions.** With the identity generator, seed enumeration
   decides every `AM` language unconditionally, using `2^M` seeds (`trivial_generator_seed_np`),
   so the main theorem is not vacuous. `kvm_published_companions` records two published results:
   the oracle-free Nisan–Wigderson theorem for `B2Circuit`s (`nw_average_case_hardness_implies_prg`),
   whose counting vocabulary (`distinguishGap`, `agreeCount`, `nwGen`, `IsNWDesign`) all statements
   here reuse; and the non-uniform simulation of `AM` by `NP/poly`
   (`inCoreAMPoly_implies_inNPPoly`), the advice-based counterpart of the uniform, hardness-based
   simulation proved here.

`kvm02_atlas` combines all of these. **Scope:** see the module documents of the three parts.
The two gaps are the worst-case-to-average-case conversion (only the self-correction step is
proved) and the polynomial-hierarchy collapse that makes the "unless" in the title precise. Both
are absent.
-/

namespace PNP.AMDerandomizationKvM02Atlas

open PNP.HardnessVsRandomnessNW
open PNP.NearMaxCircuitAndLinearBounds
open PNP.KvMOracleCircuitHardnessCore
open PNP.KvMNWGeneratorForAMCore
open PNP.KvMAMDerandomizationAndGNICollapse

/-! ## Section 1: The Three Pillars -/

/-- **Oracle-circuit pillar.** For every oracle: the composition law, the relativized next-bit
predictor, one-query `CSAT` circuits for existential verifiers, and the simulation of
single-valued circuits. -/
theorem kvm_oracle_circuit_pillar :
    (∀ (A : Oracle) (x : List Bool) (m : Nat) (Fs : List OCircuit) (C : OCircuit),
        x.length = m → (compose m Fs C).eval A x = C.eval A (x ++ Fs.map (fun F => F.eval A x))) ∧
    (∀ (A : Oracle) (d M : Nat) (G : (Fin d → Bool) → (Fin M → Bool)) (D : OCircuit), 1 ≤ M →
        ∃ (i : Fin M) (P : OCircuit), P.size ≤ D.size + 2 * M + 2 ∧ P.queries = D.queries ∧
          M * 2 ^ d * 2 ^ M + 2 * distinguishGap d M G (D.evalFin A) ≤
            2 * M * 2 ^ M * ((allFinVecs d).filter (fun z => P.evalFin A (G z) == G z i)).length) ∧
    (∀ (B : Oracle) (V : OCircuit) (k : Nat) (pre r : List Bool),
        (existsC r.length V k pre).eval (CSAT B) r =
          decide (∃ y : Fin k → Bool, V.eval B (pre ++ r ++ List.ofFn y) = true) ∧
        (existsC r.length V k pre).queries = 1) ∧
    (∀ (A : Oracle) (S : SVCircuit) (n : Nat) (f : List Bool → Bool), S.Computes A n f →
        ∃ E : OCircuit, E.queries = 1 ∧ ∀ x : List Bool, x.length = n → E.eval (CSAT A) x = f x) := by
  refine ⟨fun A x m Fs C hx => compose_eval A hx Fs C, ?_, ?_, ?_⟩
  · intro A d M G D hM
    obtain ⟨i, P, h1, h2, _, h4⟩ := relativized_yao_next_bit_predictor A hM G D
    exact ⟨i, P, h1, h2, h4⟩
  · intro B V k pre r
    exact ⟨existential_verifier_is_sat_oracle_circuit B V k pre r,
      (existential_verifier_oracle_circuit_size r.length V k pre).2⟩
  · intro A S n f hS
    obtain ⟨E, _, hq, he⟩ := sv_circuit_to_sat_oracle_circuit A S n f hS
    exact ⟨E, hq, he⟩

/-- **Generator pillar.** For every oracle `A`: hardness against `A`-oracle circuits makes
`nwGen S f` fool `A`-oracle circuits, also with the polynomial design. The multilinear extension
is locally self-correctable from black-box line queries. -/
theorem kvm_generator_pillar :
    (∀ (A : Oracle) (M d ℓ a s invEps : Nat) (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool),
        1 ≤ M → IsNWDesign M d ℓ a S →
        AvgHardForOracle A ℓ (s + M * (7 * 2 ^ a + 1) + 2) (invEps * M) f →
        FoolsOracleCircuits A d M (nwGen S f) s invEps) ∧
    (∀ (A : Oracle) (q ℓ a s invEps : Nat) (hprime : Nat.Prime q) (hq : ℓ ≤ q)
        (f : (Fin ℓ → Bool) → Bool),
        AvgHardForOracle A ℓ (s + q ^ (a + 1) * (7 * 2 ^ a + 1) + 2) (invEps * q ^ (a + 1)) f →
        FoolsOracleCircuits A (q ^ 2) (q ^ (a + 1)) (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) s
          invEps) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : Nat) (f : (Fin m → Bool) → F)
        (T : Finset F) (g : (Fin m → F) → F), T.card = m + 1 → (0 : F) ∉ T →
        ∀ x : Fin m → F,
          (Finset.univ.filter (fun y => lineCorrect g T x y ≠ mle f x)).card ≤
            (m + 1) * (Finset.univ.filter (fun u => g u ≠ mle f u)).card) := by
  refine ⟨fun A M d ℓ a s invEps S f hM hDes hHard =>
      relativized_nw_generator_fools_oracle_circuits A hM hDes hHard,
    fun A q ℓ a s invEps hprime hq f hHard => kvm_nw_prg_security A hprime hq hHard, ?_⟩
  intro F _ _ _ m f T g hT h0 x
  exact (kvm_relativized_lde_and_local_correction f hT h0 g).2 x

/-- **Derandomization pillar.** Exact derandomization of `AM` from a `(1/6)`-fooling generator, the
`CSAT`-oracle form, hardness to seed enumeration, and the finite dichotomy. -/
theorem kvm_derandomization_pillar :
    (∀ (n M k d : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop)
        (G : (Fin d → Bool) → (Fin M → Bool)), P.Decides L →
        (∀ x, ¬ DistinguishesWithInvAdv d M G (P.accepts x) 6) → ∀ x, L x ↔ SeedNP P G x) ∧
    (∀ (B : Oracle) (n M k d s : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop)
        (Vc : OCircuit) (G : (Fin d → Bool) → (Fin M → Bool)), P.Decides L →
        VerifierCircuit B P Vc → amCircuitSize n M k Vc ≤ s →
        FoolsOracleCircuits (CSAT B) d M G s 6 → ∀ x, L x ↔ SeedNP P G x) ∧
    (∀ (B : Oracle) (n M k d ℓ a s : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop)
        (Vc : OCircuit) (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool),
        P.Decides L → VerifierCircuit B P Vc → 1 ≤ M → IsNWDesign M d ℓ a S →
        amCircuitSize n M k Vc ≤ s →
        AvgHardForOracle (CSAT B) ℓ (s + M * (7 * 2 ^ a + 1) + 2) (6 * M) f →
        ∀ x, L x ↔ SeedNP P (nwGen S f) x) ∧
    (∀ (B : Oracle) (M d ℓ a s : Nat) (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool),
        1 ≤ M → IsNWDesign M d ℓ a S →
        (∀ (n k : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop) (Vc : OCircuit),
          P.Decides L → VerifierCircuit B P Vc → amCircuitSize n M k Vc ≤ s →
            ∀ x, L x ↔ SeedNP P (nwGen S f) x) ∨
        ∃ C : OCircuit, C.size ≤ s + M * (7 * 2 ^ a + 1) + 2 ∧
          (6 * M) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (6 * M) * agreeCount ℓ (C.evalFin (CSAT B)) f) :=
  ⟨fun _ _ _ _ P _ G hP hfool x => kvm_prg_derandomizes_am P hP G hfool x,
    fun B _ _ _ _ _ P _ Vc G hP hV hs hfool x =>
      kvm_sat_oracle_prg_derandomizes_am B P hP Vc hV G hs hfool x,
    fun B _ _ _ _ _ _ _ P _ Vc _ _ hP hV hM hDes hs hHard x =>
      kvm_oracle_hardness_implies_am_in_seed_np B P hP Vc hV hM hDes hs hHard x,
    fun B _ _ _ _ s _ f hM hDes => kvm_am_seed_np_or_small_sat_circuit B hM hDes f s⟩

/-! ## Section 2: Sanity Check and Published Companions -/

/-- The identity generator has distinguishing gap `0` against every test. -/
theorem identity_generator_gap_zero (M : Nat) (D : (Fin M → Bool) → Bool) :
    distinguishGap M M id D = 0 := by
  have : genAcceptCount M M id D = acceptCount M D := rfl
  simp [distinguishGap, this]

/-- **Unconditional exponential simulation (sanity check).** With the identity generator on `M`
seeds, seed enumeration decides every `AM` language exactly. This is the trivial `2^M`-seed
simulation, and it shows that the hypotheses of `kvm_prg_derandomizes_am` can be met. -/
theorem trivial_generator_seed_np {n M k : Nat} (P : AMProtocol n M k)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (x : Fin n → Bool) : L x ↔ SeedNP P id x := by
  refine kvm_prg_derandomizes_am P hP id (fun x' => ?_) x
  unfold DistinguishesWithInvAdv
  rw [identity_generator_gap_zero]
  have := Nat.mul_pos (Nat.two_pow_pos M) (Nat.two_pow_pos M)
  omega

/-- **Published companions.** The oracle-free Nisan–Wigderson theorem for `B2Circuit`s, stated in
the same counting vocabulary, and the non-uniform simulation of `AM` in `NP/poly`. -/
theorem kvm_published_companions :
    (∀ (m d ℓ a s invEps : Nat) (S : Fin m → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool),
        1 ≤ m → IsNWDesign m d ℓ a S → IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (invEps * m) f →
        FoolsB2Circuits d m (nwGen S f) s invEps) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool, PNP.BogdanovTrevisanAMDerandCore.InCoreAMPoly L →
        PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) :=
  ⟨fun _ _ _ _ _ _ _ _ hm hDes hHard => nw_average_case_hardness_implies_prg hm hDes hHard,
    fun _ hAM => PNP.BogdanovTrevisanAMDerandCore.inCoreAMPoly_implies_inNPPoly hAM⟩

/-! ## Section 3: The Atlas -/

/-- **Klivans–van Melkebeek atlas.** The three pillars, the unconditional sanity check, and the
published companions, in one statement. -/
theorem kvm02_atlas :
    (∀ (A : Oracle) (x : List Bool) (m : Nat) (Fs : List OCircuit) (C : OCircuit),
        x.length = m → (compose m Fs C).eval A x = C.eval A (x ++ Fs.map (fun F => F.eval A x))) ∧
    (∀ (A : Oracle) (M d ℓ a s invEps : Nat) (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool),
        1 ≤ M → IsNWDesign M d ℓ a S →
        AvgHardForOracle A ℓ (s + M * (7 * 2 ^ a + 1) + 2) (invEps * M) f →
        FoolsOracleCircuits A d M (nwGen S f) s invEps) ∧
    (∀ (B : Oracle) (n M k d s : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop)
        (Vc : OCircuit) (G : (Fin d → Bool) → (Fin M → Bool)), P.Decides L →
        VerifierCircuit B P Vc → amCircuitSize n M k Vc ≤ s →
        FoolsOracleCircuits (CSAT B) d M G s 6 → ∀ x, L x ↔ SeedNP P G x) ∧
    (∀ (n M k : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop), P.Decides L →
        ∀ x, L x ↔ SeedNP P id x) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool, PNP.BogdanovTrevisanAMDerandCore.InCoreAMPoly L →
        PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) :=
  ⟨kvm_oracle_circuit_pillar.1, kvm_generator_pillar.1, kvm_derandomization_pillar.2.1,
    fun _ _ _ P _ hP x => trivial_generator_seed_np P hP x, kvm_published_companions.2⟩

end PNP.AMDerandomizationKvM02Atlas
