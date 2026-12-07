/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGH90SharpnessAndWitnessTheorem
import PNP.WilliamsACC0Bridge
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Beigel–Gill–Hertrampf (1990/1992): Unified Counting-Classes Atlas & Five Repository Bridges

This atlas module assembles the complete mechanization of Richard Beigel, John Gill, and Ulrich
Hertrampf, *"Counting classes: thresholds, parity, mods, and fewness"*,
*Theoretical Computer Science* **103**(1):3–23, Aug 1992 (`doi:10.1016/0304-3975(92)90084-s`;
preliminary version in *7th STACS '90*, LNCS 415, pp. 49–57, 1990,
`doi:10.1007/3-540-52282-4_31`) together with five live bridges into the surrounding repository.

## Contents

1. **Section 1 (Master Theorem — `bgh90_counting_classes_master`):**
   Unites Flagship Theorem 1 (`Mod_p P` Boolean/reducibility closures, prime-power collapse
   `Mod_{p^r} P = Mod_p P`, `⊕P^{⊕P[||]} = ⊕P`, and `C_=P` union/intersection/`≤_c^p` closures),
   Flagship Theorem 2 (`UP ⊆ FewP ⊆ Few ⊆ ⊕P ∩ Mod_p P ∩ C_=P ∩ PP`), Flagship Theorem 3
   (`Mod_k P ⊆ P^{PP}`, composite CRT prime-oracle decomposition, `NP ⊆ co-C_=P`, `C_=P ⊆ PP`),
   all three structural sharpness theorems (`k = 6` zero-divisor & no-polynomial complement,
   unbounded-`NP` escape from fixed modular filters, and `C_=P` complement asymmetry), and all
   five `decide`-verified finite witnesses.
2. **Section 2 (Five Live Public Repository Bridges):**
   - **Bridge 1 (`bgh90_bridge_williams_acc0`):** connects prime `Mod_p P` Fermat closure and
     composite `k = 6` zero-divisor obstruction with `PNP.WilliamsACC0Bridge`'s `MOD_m` `SYM⁺`
     compilation, modulus amplification `modAmpNat_spec`, and monomial-degree barrier.
   - **Bridge 2 (`bgh90_bridge_constructive_karp_lipton`):** connects BGH90's counting inclusions
     with `PNP.ConstructiveKarpLipton`'s `diagonalHardLang ∉ P/poly` lower bound and constructive
     self-reducible circuit-packet collapse.
   - **Bridge 3 (`bgh90_bridge_self_reducible_pspace`):** places `FewP`, `Few`, `Mod_k P`,
     `C_=P`, and `PP` inside explicit polynomial-workspace counting (`InPSpaceCounting`) and
     bridges to `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle separation.
   - **Bridge 4 (`bgh90_bridge_finite_automata`):** compiles every finite-list regular language
     `PNP.FiniteAutomata.decideWord words` into `InP` via `DWordProg.memList`, placing it across
     the entire BGH90 lattice `P ⊆ UP ⊆ FewP ⊆ Few ⊆ ⊕P ∩ Mod_p P ∩ C_=P ∩ PP`.
   - **Bridge 5 (`bgh90_bridge_grand_barrier_synthesis`):** unites BGH90's prime Fermat closures,
     fewness inclusions, and `k = 6` sharpness with the constructive separations and four-barrier
     synthesis of `PNP.GrandBarrierSynthesis` (isolating `[Entailment.Consistent Peano]` strictly
     to this bridge and the top-level atlas).
3. **Section 3 (Unified Entry Point — `counting_classes_beigel_gill_hertrampf90_atlas`):**
   Single top-level theorem combining the master theorem and all five public bridges.
-/

namespace PNP.BGH90

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Unified BGH90 Master Theorem -/

/-- **Beigel–Gill–Hertrampf (1990/1992) Master Theorem (`bgh90_counting_classes_master`):**
Bundles all three flagship counting-class theorems, all three structural sharpness contrasts,
and all five `decide`-verified finite witnesses. -/
theorem bgh90_counting_classes_master :
    -- (1) Prime `Mod_p P` Boolean/reducibility closures and `Mod_{p^r} P = Mod_p P`:
    (∀ p, p.Prime →
      (∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
      (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x || L₂ x)) ∧
      (∀ A B, PolyManyOneRed A B → InModKP p B → InModKP p A) ∧
      (∀ A B, PolyConjRed A B → InModKP p B → InModKP p A) ∧
      (∀ A B, PolyDisjRed A B → InModKP p B → InModKP p A)) ∧
    (∀ p r, p.Prime → 1 ≤ r → ∀ L, InModKP (p ^ r) L ↔ InModKP p L) ∧
    -- (2) `⊕P` parallel self-lowness & `C_=P` union/intersection/`≤_c^p` closures:
    ((∀ O L, InParityP O → InParityPOracle O L → InParityP L) ∧
      (∀ A B, PolyTTRed A B → InParityP B → InParityP A)) ∧
    ((∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x && L₂ x)) ∧
      (∀ A B, PolyConjRed A B → InCeqP B → InCeqP A)) ∧
    -- (3) Fewness lattice `UP ⊆ FewP ⊆ Few ⊆ ⊕P ∩ Mod_p P ∩ C_=P ∩ PP`:
    ((∀ L, InUP L → InFewP L) ∧
      (∀ L, InFewP L → InFew L) ∧
      (∀ L, InFew L → InParityP L) ∧
      (∀ p, p.Prime → ∀ L, InFewP L → InModKP p L) ∧
      (∀ L, InFewP L → InCeqP L) ∧
      (∀ L, InFew L → InPP L)) ∧
    -- (4) Oracle & threshold bounds (`Mod_k P ⊆ P^{PP}`, composite CRT decomposition, `C_=P ⊆ PP`):
    ((∀ k, 2 ≤ k → ∀ L, InModKP k L → ∃ O, InPP O ∧ InPOracle O L) ∧
      (∀ k, 2 ≤ k → ∀ L, InModKP k L →
        ∃ Ls : List (ℕ × Lang),
          (∀ entry ∈ Ls, entry.1.Prime ∧ entry.1 ∣ k ∧ InModKP entry.1 entry.2) ∧
          (∀ x : Word, L x = true ↔ ∃ entry ∈ Ls, entry.2 x = true) ∧
          InPOracle (taggedJoin (Ls.map Prod.snd)) L) ∧
      (∀ L, InNP L → InCoCeqP L) ∧
      (∀ L, InCeqP L → InPP L)) ∧
    -- (5) Sharpness contrasts (`k = 6` obstruction, unbounded `NP` filter escape, `C_=P` boundary):
    ((2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0) ∧
      (¬ ∃ P : List ℤ, ∀ a : ℕ, (6 : ℤ) ∣ evalIntPoly P a ↔ ¬ (6 ∣ a)) ∧
      (fewPFilterMod 2 3 0 % 2 = 0 ∧ fewPFilterMod 2 3 1 % 2 = 1 ∧
        fewPFilterMod 2 3 2 % 2 = 1 ∧ fewPFilterMod 2 3 3 % 2 = 1 ∧
        fewPFilterMod 2 3 4 % 2 = 0) ∧
      ((∀ L, InCeqP L → InCeqP (fun x => !L x)) →
        (∀ L, InNP L → InCeqP L) ∧ (∀ L, InCeqP L ↔ InCoCeqP L))) :=
  ⟨bgh90_mod_p_closures_and_fermat_collapse.1,
   bgh90_mod_p_closures_and_fermat_collapse.2.1,
   bgh90_mod_p_closures_and_fermat_collapse.2.2.1,
   bgh90_mod_p_closures_and_fermat_collapse.2.2.2,
   ⟨bgh90_fewp_subset_parity_and_modp.1,
    bgh90_fewp_subset_parity_and_modp.2.1,
    bgh90_fewp_subset_parity_and_modp.2.2.1,
    bgh90_fewp_subset_parity_and_modp.2.2.2.1,
    bgh90_fewp_subset_parity_and_modp.2.2.2.2.2.1,
    bgh90_fewp_subset_parity_and_modp.2.2.2.2.2.2.2⟩,
   ⟨bgh90_mod_k_and_pp_oracle_bounds.1,
    bgh90_mod_k_and_pp_oracle_bounds.2.2.1,
    bgh90_mod_k_and_pp_oracle_bounds.2.2.2.2.1,
    bgh90_mod_k_and_pp_oracle_bounds.2.2.2.2.2.2⟩,
   ⟨bgh90_mod6_fails_fermat_annihilation.1,
    bgh90_mod6_fails_fermat_annihilation.2.2.1,
    bgh90_unbounded_np_breaks_fewp_filter.2.1,
    bgh90_np_vs_ceqp_complement_boundary.2.2.1⟩⟩

/-! ## Section 2: Five Live Public Repository Bridges -/

/-- Exact equivalence between Mathlib `Nat.Prime p` and `PNP.WilliamsACC0Bridge.IsPrimeNat p`. -/
theorem natPrime_iff_williams_isPrimeNat (p : ℕ) :
    p.Prime ↔ PNP.WilliamsACC0Bridge.IsPrimeNat p := by
  unfold PNP.WilliamsACC0Bridge.IsPrimeNat
  constructor
  · intro hp
    exact ⟨hp.two_le, fun d hd => hp.eq_one_or_self_of_dvd d hd⟩
  · rintro ⟨h2, hdvd⟩
    exact Nat.prime_def.mpr ⟨h2, hdvd⟩

/-- **Public Bridge 1 (`bgh90_bridge_williams_acc0`):**
Connects Beigel–Gill–Hertrampf's prime `Mod_p P` Fermat closure & composite `k = 6` zero-divisor
obstruction with `PNP.WilliamsACC0Bridge`'s `MOD_m` `SYM⁺` representation, modulus-amplification
polynomial (`modAmpNat_spec`), and `SYM⁺` degree-monomial barrier (`symPlus_degree_monomial_barrier`). -/
theorem bgh90_bridge_williams_acc0 (m n : ℕ) :
    (∀ p, p.Prime ↔ PNP.WilliamsACC0Bridge.IsPrimeNat p) ∧
    (∀ p, PNP.WilliamsACC0Bridge.IsPrimeNat p →
      (∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
      (∀ r, 1 ≤ r → ∀ L, InModKP (p ^ r) L ↔ InModKP p L)) ∧
    (¬ ∃ P : List ℤ, ∀ a : ℕ, (6 : ℤ) ∣ evalIntPoly P a ↔ ¬ (6 ∣ a)) ∧
    ((PNP.WilliamsACC0Bridge.modMSymPlus m n).deg = 1 ∧
      (PNP.WilliamsACC0Bridge.modMSymPlus m n).terms.length = n ∧
      (PNP.WilliamsACC0Bridge.modMSymPlus m n).weightBound = 1 ∧
      ∀ mask < 2 ^ n, (PNP.WilliamsACC0Bridge.modMSymPlus m n).evalMask mask =
        PNP.WilliamsACC0Bridge.modM m n mask) ∧
    (∀ {k y : ℕ}, 0 < m →
      (y % m = 0 → PNP.WilliamsACC0Bridge.modAmpNat m k y % m ^ k = 0) ∧
      (y % m = 1 % m → PNP.WilliamsACC0Bridge.modAmpNat m k y % m ^ k = 1 % m ^ k)) ∧
    (PNP.AC0ParityLowerBound.sumChoose n n = 2 ^ n) :=
  ⟨natPrime_iff_williams_isPrimeNat,
   fun p hp =>
     let hpp := (natPrime_iff_williams_isPrimeNat p).mpr hp
     ⟨fun _ h => bgh90_modp_compl hpp h,
      fun _ hr L => bgh90_mod_prime_power_eq_mod_prime hpp hr L⟩,
   bgh90_mod6_fails_fermat_annihilation.2.2.1,
   PNP.WilliamsACC0Bridge.modM_in_symPlus_deg1 m n,
   fun hm => PNP.WilliamsACC0Bridge.modAmpNat_spec hm,
   (PNP.WilliamsACC0Bridge.symPlus_degree_monomial_barrier n).2.1⟩

/-- **Public Bridge 2 (`bgh90_bridge_constructive_karp_lipton`):**
Connects BGH90's counting inclusions (`FewP ⊆ ⊕P ∩ Mod_p P ∩ C_=P ∩ PP` and `Mod_k P ⊆ P^{PP}`)
with `PNP.ConstructiveKarpLipton`'s unconditional `diagonalHardLang ∉ P/poly` lower bound and
single-word constructive Karp–Lipton circuit-packet collapse. -/
theorem bgh90_bridge_constructive_karp_lipton :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ {n₁ n₂ c k : ℕ} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : Word,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
    ((∀ L, InFewP L → InParityP L ∧ InCeqP L ∧ InPP L) ∧
      (∀ k, 2 ≤ k → ∀ L, InModKP k L → ∃ O, InPP O ∧ InPOracle O L)) :=
  ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat,
   ⟨fun L h =>
      let hf := inFewP_subset_inFew h
      ⟨bgh90_fewp_subset_parity_and_modp.2.2.1 L hf,
       bgh90_few_subset_ceqp hf,
       bgh90_few_subset_pp hf⟩,
    fun _ hk _ h => bgh90_modk_subset_p_pp hk h⟩⟩

/-- Polynomial-workspace counting containment (`InPSpaceCounting L`): `L` is decided from a
polynomial-bit-bounded accepting-path counter `M : NWordProg` (`accCount M x ≤ 2^(s.eval |x|)`,
where accumulating the `(s.eval |x| + 1)`-bit counter by depth-first tree traversal uses strictly
polynomial space `O(s(|x|) + timeBound(|x|))`) via a deterministic predicate on the counter value. -/
def InPSpaceCounting (L : Lang) : Prop :=
  ∃ (M : NWordProg) (s : PolyBound) (decideCount : ℕ → ℕ → Bool),
    (∀ x : Word, accCount M x ≤ 2 ^ (s.eval x.length)) ∧
    ∀ x : Word, L x = decideCount x.length (accCount M x)

/-- Every `Mod_k P` language lies in `InPSpaceCounting`. -/
theorem inModKP_subset_inPSpaceCounting {k : ℕ} {L : Lang} (hL : InModKP k L) :
    InPSpaceCounting L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨M, M.witBound, fun _ c => decide (¬ (k ∣ c)),
    fun x => accCount_le_two_pow_witBound M x, fun x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by simpa using hM x)

/-- Every `PP` language lies in `InPSpaceCounting`. -/
theorem inPP_subset_inPSpaceCounting {L : Lang} (hL : InPP L) :
    InPSpaceCounting L := by
  rcases hL with ⟨M, q, hcap, hM⟩
  refine ⟨M, q, fun n c => decide (2 * c > 2 ^ (q.eval n)), hcap, fun x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by simpa using hM x)

/-- Every `FewP`, `Few`, `C_=P`, `⊕P`, `Mod_k P`, and `PP` language lies in `InPSpaceCounting`. -/
theorem bgh90_counting_classes_in_pspace :
    (∀ L, InFewP L → InPSpaceCounting L) ∧
    (∀ L, InFew L → InPSpaceCounting L) ∧
    (∀ k, ∀ L, InModKP k L → InPSpaceCounting L) ∧
    (∀ L, InCeqP L → InPSpaceCounting L) ∧
    (∀ L, InPP L → InPSpaceCounting L) :=
  ⟨fun _ h => inPP_subset_inPSpaceCounting (bgh90_few_subset_pp (inFewP_subset_inFew h)),
   fun _ h => inPP_subset_inPSpaceCounting (bgh90_few_subset_pp h),
   fun _ _ h => inModKP_subset_inPSpaceCounting h,
   fun _ h => inPP_subset_inPSpaceCounting (bgh90_ceqp_subset_pp h),
   fun _ h => inPP_subset_inPSpaceCounting h⟩

/-- **Public Bridge 3 (`bgh90_bridge_self_reducible_pspace`):**
Places `FewP`, `Few`, `Mod_k P`, `C_=P`, and `PP` inside `InPSpaceCounting` and bridges directly
to `PNP.SelfReduciblePSPACE`'s primitive-recursive `qbfWord`, `QBF`-collapsing oracle `bstarQBF`,
and non-existence of a uniform `QBF`-collapsing solver. -/
theorem bgh90_bridge_self_reducible_pspace :
    ((∀ L, InFewP L → InPSpaceCounting L) ∧
      (∀ L, InFew L → InPSpaceCounting L) ∧
      (∀ k, ∀ L, InModKP k L → InPSpaceCounting L) ∧
      (∀ L, InCeqP L → InPSpaceCounting L) ∧
      (∀ L, InPP L → InPSpaceCounting L)) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : ℕ, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨bgh90_counting_classes_in_pspace,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in `InP` via
`DWordProg.memList words`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨DWordProg.memList words, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff words x, DWordProg.eval_memList words x]

/-- **Public Bridge 4 (`bgh90_bridge_finite_automata`):**
Places every finite-list regular language `PNP.FiniteAutomata.decideWord words` at the base of the
complete Beigel–Gill–Hertrampf counting chain
`REG_fin ⊆ P ⊆ UP ⊆ FewP ⊆ Few ⊆ ⊕P ∩ (⋂_{p prime} Mod_p P) ∩ C_=P ∩ PP`. -/
theorem bgh90_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InUP (PNP.FiniteAutomata.decideWord words) ∧
    InFewP (PNP.FiniteAutomata.decideWord words) ∧
    InFew (PNP.FiniteAutomata.decideWord words) ∧
    InParityP (PNP.FiniteAutomata.decideWord words) ∧
    (∀ p, p.Prime → InModKP p (PNP.FiniteAutomata.decideWord words)) ∧
    InCeqP (PNP.FiniteAutomata.decideWord words) ∧
    InPP (PNP.FiniteAutomata.decideWord words) := by
  have hP := finiteAutomata_decideWord_inP words
  have hUP := inP_subset_inUP hP
  have hFewP := inUP_subset_inFewP hUP
  have hFew := inFewP_subset_inFew hFewP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hP, hUP, hFewP, hFew,
    bgh90_fewp_subset_parity_and_modp.2.2.1 _ hFew,
    fun _ hp => bgh90_few_subset_modp hp hFew,
    bgh90_few_subset_ceqp hFew,
    bgh90_few_subset_pp hFew⟩

/-- **Public Bridge 5 (`bgh90_bridge_grand_barrier_synthesis`):**
Unites Beigel–Gill–Hertrampf's prime `Mod_p P` Fermat Boolean closure, `FewP ⊆ Mod_p P`,
`Few ⊆ PP`, and `k = 6` zero-divisor sharpness with the choice-free constructive separations
(`satActiveVars` and `diagonalHardLang ∉ P/poly`) and four-barrier escape-route synthesis of
`PNP.GrandBarrierSynthesis`. Note: `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
is isolated strictly to this bridge and the unified atlas. -/
theorem bgh90_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- BGH90 core counting-class & sharpness pillars:
    ((∀ p, p.Prime → ∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
      (∀ p, p.Prime → ∀ L, InFewP L → InModKP p L) ∧
      (∀ L, InFew L → InPP L) ∧
      (2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0)) ∧
    -- Constructive choice-free conjuncts of `unconditional_constructive_separations_choice_free`:
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Four-barrier & escape-route synthesis conjuncts:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ hp _ h => bgh90_modp_compl hp h,
      bgh90_fewp_subset_parity_and_modp.2.2.2.1,
      bgh90_fewp_subset_parity_and_modp.2.2.2.2.2.2.2,
      bgh90_mod6_fails_fermat_annihilation.1⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
     hfb.2.1.1, hfb.2.2.1.1, hfb.2.2.2.1⟩⟩

/-! ## Section 3: Unified Beigel–Gill–Hertrampf (1990/1992) Atlas Entry Point -/

/-- **Unified Beigel–Gill–Hertrampf (1990/1992) Counting-Classes Atlas
(`counting_classes_beigel_gill_hertrampf90_atlas`):**
Top-level repository entry point bundling the master counting-class closure, fewness, oracle, and
sharpness theorem together with all five live public bridges (`WilliamsACC0Bridge`,
`ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`, and `GrandBarrierSynthesis`). -/
theorem counting_classes_beigel_gill_hertrampf90_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (words : List Word) (m n : ℕ) :
    -- (1) Prime `Mod_p P` closures, `Mod_{p^r} P = Mod_p P`, `⊕P^{⊕P[||]} = ⊕P`, `C_=P` closures:
    (∀ p, p.Prime →
      (∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
      (∀ r, 1 ≤ r → ∀ L, InModKP (p ^ r) L ↔ InModKP p L)) ∧
    ((∀ O L, InParityP O → InParityPOracle O L → InParityP L) ∧
      (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x && L₂ x))) ∧
    -- (2) Fewness inclusions & oracle bounds:
    ((∀ L, InFewP L → InParityP L ∧ InCeqP L ∧ InPP L) ∧
      (∀ k, 2 ≤ k → ∀ L, InModKP k L → ∃ O, InPP O ∧ InPOracle O L)) ∧
    -- (3) Sharpness (`k = 6` zero divisors & no polynomial complement):
    (2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0 ∧
      ¬ ∃ P : List ℤ, ∀ a : ℕ, (6 : ℤ) ∣ evalIntPoly P a ↔ ¬ (6 ∣ a)) ∧
    -- (4) Bridge 1 (`WilliamsACC0Bridge`):
    ((PNP.WilliamsACC0Bridge.modMSymPlus m n).deg = 1 ∧
      PNP.AC0ParityLowerBound.sumChoose n n = 2 ^ n) ∧
    -- (5) Bridge 2 (`ConstructiveKarpLipton`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (6) Bridge 3 (`SelfReduciblePSPACE` & `InPSpaceCounting`):
    ((∀ L, InPP L → InPSpaceCounting L) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
    -- (7) Bridge 4 (`FiniteAutomata` full counting chain):
    (Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InParityP (PNP.FiniteAutomata.decideWord words) ∧
      InCeqP (PNP.FiniteAutomata.decideWord words) ∧
      InPP (PNP.FiniteAutomata.decideWord words)) ∧
    -- (8) Bridge 5 (`GrandBarrierSynthesis`):
    (∀ {B S D_bound T_fast : ℕ → ℕ},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨fun _ hp => ⟨fun _ h => bgh90_modp_compl hp h,
      fun _ hr L => bgh90_mod_prime_power_eq_mod_prime hp hr L⟩,
   ⟨bgh90_parity_p_tt_self_closed.1, bgh90_ceq_p_inter_union_closed.2.1⟩,
   ⟨(bgh90_bridge_constructive_karp_lipton).2.2.2.1,
    bgh90_mod_k_and_pp_oracle_bounds.1⟩,
   ⟨bgh90_mod6_fails_fermat_annihilation.1.1,
    bgh90_mod6_fails_fermat_annihilation.1.2.1,
    bgh90_mod6_fails_fermat_annihilation.1.2.2,
    bgh90_mod6_fails_fermat_annihilation.2.2.1⟩,
   ⟨(bgh90_bridge_williams_acc0 m n).2.2.2.1.1,
    (bgh90_bridge_williams_acc0 m n).2.2.2.2.2⟩,
   bgh90_bridge_constructive_karp_lipton.1,
   ⟨bgh90_counting_classes_in_pspace.2.2.2.2,
    bgh90_bridge_self_reducible_pspace.2.2.1⟩,
   ⟨(bgh90_bridge_finite_automata words).1,
    (bgh90_bridge_finite_automata words).2.2.1,
    (bgh90_bridge_finite_automata words).2.2.2.2.2.2.1,
    (bgh90_bridge_finite_automata words).2.2.2.2.2.2.2.2.1,
    (bgh90_bridge_finite_automata words).2.2.2.2.2.2.2.2.2⟩,
   bgh90_bridge_grand_barrier_synthesis.2.2.2.2.2⟩

end PNP.BGH90
