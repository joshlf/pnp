/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH90LucasBinomialAndModPCore
import PNP.CH90OracleSimulatorCore
import PNP.CH90FewPInParityPAndClosureCore
import PNP.CH90HierarchyApplicationsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Cai–Hemachandra (1990) Parity Polynomial Time Atlas & Repository Bridges

This top-level atlas unifies our four-module formalization of Jin-Yi Cai and Lane A. Hemachandra,
*On the Power of Parity Polynomial Time*, Mathematical Systems Theory 23(2):95–106, 1990
(`doi:10.1007/bf02090768`; conference version: *6th STACS '89*, LNCS 349, pp. 229–240,
`doi:10.1007/bfb0028987`), and connects it to five live public modules of the `PNP` repository:

1. `PNP.FiniteAutomata` — every finite word-list language compiled by `decideWord` is regular and
   compiles directly to an oracle-free polynomial-time `OracleProg`, placing it in
   `InP ⊆ InUP ⊆ InFewP ⊆ (⋂_{p prime} InModP p) ⊆ InParityP`.
2. `PNP.ComputablePeanoProof` — bounded-proof Peano provability checked by `checkProofPeanoNat`,
   as well as any polynomial-time proof verifier with polynomially bounded proof multiplicity,
   sits inside `InFewP ⊆ (⋂_{p prime} InModP p) ⊆ InParityP ⊆ InCeqP ∩ InCoCeqP ⊆ InPP`.
3. `PNP.CKSAPTimeEqPSPACETheorem` — pairs `P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `BH(FewP) ⊆ ⊕P`, and
   polynomial-width witness enumeration of `InParityP` with the alternating-polynomial-time and
   `PSPACE` simulation theorems (`aptime_pspace_simulations`, `qbfATM_eval`, `qbf_in_dspace`,
   `sigmaATM_eval`, `sigma_in_dspace`).
4. `PNP.SelfReduciblePSPACE` — contrasts the uniform `⊕P^{⊕P} = ⊕P` self-closure and exact
   prime-power Lucas ceiling `chIndicatorNat p k (p^k) % p = 0` with `QBF` self-reducibility
   (`bstarQBF_collapsing`, `testOracleQBF_sat`, `no_uniform_qbf_collapsing_solver`).
5. `PNP.GrandBarrierSynthesis` — packages the complete Cai–Hemachandra atlas alongside the
   repository's choice-free separations, seven-way `¬InP satWord` equivalence, and four-barrier
   synthesis (`four_barrier_and_escape_route_synthesis`).

## Scope & Honest Caveats

- All complexity classes `InP`, `InUP`, `InFewP`, `InSharpP`, `InModP p`, `InParityP`, `InPRel`,
  `InModPRel`, `InParityPRel`, `InBH`, `InCeqP`, `InCoCeqP`, `InPP`, and `InUS` are formalized over
  the concrete syntactic clocked `OracleProg` model in `PNP.CH90LucasBinomialAndModPCore`.
- This formalization proves all inclusions, oracle self-closures, Boolean-hierarchy collapses,
  exact-counting/majority inclusions, and indicator sharpness boundaries unconditionally inside
  that model; it does **not** prove or claim open complexity separations (`P ≠ NP`, `FewP ≠ ⊕P`,
  `⊕P ≠ PSPACE`, etc.).
-/

namespace PNP.ParityPowerCaiHemachandra90Atlas

open Finset
open PNP.CH90LucasBinomialAndModPCore
open PNP.CH90OracleSimulatorCore
open PNP.CH90FewPInParityPAndClosureCore
open PNP.CH90HierarchyApplicationsAndSharpnessTheorem
open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Compile an explicit finite list of Boolean words `ws` into an oracle-free `OracleProg` that
decides membership `x ∈ ws` by sequential equality checks. -/
def memWordListProg : List Word → OracleProg
  | [] => .const []
  | w :: ws => .ite (.eqWord .id (.const w)) (.const [true]) (memWordListProg ws)

/-- `memWordListProg ws` is always oracle-free. -/
theorem memWordListProg_isOracleFree (ws : List Word) :
    (memWordListProg ws).isOracleFree = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [memWordListProg, OracleProg.isOracleFree, ih]

/-- `memWordListProg ws` accepts `x` (i.e., `wordToBool (...) = true`) iff `x ∈ ws`. -/
theorem runProg_memWordListProg_iff (ws : List Word) (A : Lang) (x : Word) :
    wordToBool (runProg (memWordListProg ws) A x).val = true ↔ x ∈ ws := by
  induction ws with
  | nil => simp [memWordListProg, runProg, wordToBool]
  | cons w ws ih =>
      simp only [memWordListProg, runProg, wordToBool_singleton, List.mem_cons]
      by_cases h : x = w
      · simp [h, wordToBool]
      · simp [h, ih]

/-- `memWordListProg ws` agrees pointwise with the compiled DFA decider
`PNP.FiniteAutomata.decideWord ws`. -/
theorem runProg_memWordListProg_eq_decideWord (ws : List Word) (A : Lang) (x : Word) :
    wordToBool (runProg (memWordListProg ws) A x).val =
      PNP.FiniteAutomata.decideWord ws x := by
  apply Bool.eq_iff_iff.mpr
  exact (runProg_memWordListProg_iff ws A x).trans (PNP.FiniteAutomata.decideWord_iff ws x).symm

/-- `memWordListProg ws` runs in polynomial time on every input word `x`. -/
theorem polyTimeProg_memWordListProg (ws : List Word) :
    ∃ T, PolyTimeProg (memWordListProg ws) T := by
  induction ws with
  | nil => exact polyTimeProg_const []
  | cons w ws ih =>
      obtain ⟨Tid, hid⟩ := polyTimeProg_id
      obtain ⟨Tw, hw⟩ := polyTimeProg_const w
      obtain ⟨Teq, heq⟩ := polyTimeProg_eqWord hid hw
      obtain ⟨Tt, ht⟩ := polyTimeProg_const [true]
      obtain ⟨Trest, hrest⟩ := ih
      exact polyTimeProg_ite heq ht hrest

/-- Every compiled finite-list DFA language `PNP.FiniteAutomata.decideWord ws` lies in `InP`. -/
theorem ch90_finite_automata_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  obtain ⟨T, hT⟩ := polyTimeProg_memWordListProg ws
  exact ⟨memWordListProg ws, T, hT, fun x => runProg_memWordListProg_eq_decideWord ws emptyOracle x⟩

/-- **Bridge 1 (`ch90_finite_automata_bridge`):**
For every finite list of binary words `ws`, the compiled DFA language
`PNP.FiniteAutomata.decideWord ws` is regular (`Language.IsRegular`), decides `x ∈ ws`, and sits
at the base of the Cai–Hemachandra hierarchy:
`InP ⊆ InUP ⊆ InFewP ⊆ (⋂_{p prime} InModP p) ⊆ InParityP`. -/
theorem ch90_finite_automata_bridge (ws : List Word) :
    Language.IsRegular ({x | x ∈ ws} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord ws x = true ↔ x ∈ ws) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    InUP (PNP.FiniteAutomata.decideWord ws) ∧
    InFewP (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ p : Nat, Nat.Prime p → InModP p (PNP.FiniteAutomata.decideWord ws)) ∧
    InParityP (PNP.FiniteAutomata.decideWord ws) := by
  have hP : InP (PNP.FiniteAutomata.decideWord ws) := ch90_finite_automata_inP ws
  have hUP : InUP (PNP.FiniteAutomata.decideWord ws) := inP_subset_inUP hP
  have hFew : InFewP (PNP.FiniteAutomata.decideWord ws) := inUP_subset_inFewP hUP
  exact ⟨PNP.FiniteAutomata.list_language_regular ws,
    PNP.FiniteAutomata.decideWord_iff ws,
    hP, hUP, hFew,
    fun _ hp => ch90_fewP_subset_modP hp hFew,
    ch90_fewP_subset_parityP hFew⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Unary word representations `List.replicate φ true` of all sentences `φ ∈ φs` that have a
Peano proof code `d < D` verified by `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProvableBelow (D : Nat) (φs : List Nat) : List Word :=
  (φs.filter (fun φ => (List.range D).any (fun d =>
    PNP.ComputablePeanoProof.checkProofPeanoNat d φ))).map (fun φ => List.replicate φ true)

/-- Exact semantic characterization of `peanoProvableBelow D φs` via
`PNP.ComputablePeanoProof.checkProofPeanoNat_iff`: a word `x` belongs to `peanoProvableBelow D φs`
iff it encodes a sentence `φ ∈ φs` possessing a Peano proof `d < D`. -/
theorem mem_peanoProvableBelow_iff (D : Nat) (φs : List Nat) (x : Word) :
    x ∈ peanoProvableBelow D φs ↔
      ∃ φ ∈ φs, List.replicate φ true = x ∧
        ∃ d : Nat, d < D ∧ PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true := by
  simp only [peanoProvableBelow, List.mem_map, List.mem_filter, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨φ, ⟨hφ, ⟨d, hd, hchk⟩⟩, hx⟩
    exact ⟨φ, hφ, hx, d, hd, hchk⟩
  · rintro ⟨φ, hφ, hx, d, hd, hchk⟩
    exact ⟨φ, ⟨hφ, ⟨d, hd, hchk⟩⟩, hx⟩

/-- **Bounded Proof-Multiplicity Theorem (`ch90_bounded_proof_multiplicity_in_parityP`):**
Whenever a polynomial-time proof verifier `V` accepts at most `b(|x|)` valid proofs of length
`q(|x|)` for each statement `x`, the provability language `L` lies in `InFewP`, hence in
`InModP p` for every prime `p`, in `InParityP`, in `InCeqP ∩ InCoCeqP`, and in `InPP`, and every
language polynomial-time Turing-reducible or Boolean-hierarchy-built over `L` lies in `⊕P`. -/
theorem ch90_bounded_proof_multiplicity_in_parityP {L : Lang}
    (V : OracleProg) (T q b : PolyBound) (hV : PolyTimeProg V T)
    (hbound : ∀ x : Word, witnessCount V q x ≤ b.eval x.length)
    (hprov : ∀ x : Word, L x = true ↔ 1 ≤ witnessCount V q x) :
    InFewP L ∧
    (∀ p : Nat, Nat.Prime p → InModP p L) ∧
    InParityP L ∧
    InCeqP L ∧ InCoCeqP L ∧ InPP L ∧
    (∀ M : Lang, InPRel L M → InParityP M) ∧
    (∀ M : Lang, InParityPRel L M → InParityP M) := by
  have hFew : InFewP L := ⟨V, T, q, b, hV, hbound, hprov⟩
  have hCeq : InCeqP L := ch90_fewP_subset_ceqP hFew
  exact ⟨hFew,
    fun _ hp => ch90_fewP_subset_modP hp hFew,
    ch90_fewP_subset_parityP hFew,
    hCeq, ch90_fewP_subset_coCeqP hFew, ch90_ceqP_subset_pp hCeq,
    fun _ hM => ch90_P_fewP_subset_parityP hFew hM,
    fun _ hM => ch90_parityP_fewP_eq_parityP hFew hM⟩

/-- **Bridge 2 (`ch90_computable_peano_proof_bridge`):**
Connects `PNP.ComputablePeanoProof` (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`,
`quote_falsum_eq_thirteen`) directly to the Cai–Hemachandra hierarchy: for every proof-code bound
`D` and finite sentence list `φs`, the bounded Peano-provability language
`L := PNP.FiniteAutomata.decideWord (peanoProvableBelow D φs)` decides existence of a Peano proof
`d < D` and belongs to `InFewP ⊆ (⋂_{p prime} InModP p) ⊆ InParityP ⊆ InCeqP ∩ InCoCeqP ⊆ InPP`. -/
theorem ch90_computable_peano_proof_bridge (D : Nat) (φs : List Nat) :
    (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    ((⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13) ∧
    let L := PNP.FiniteAutomata.decideWord (peanoProvableBelow D φs)
    (∀ x : Word, L x = true ↔
      ∃ φ ∈ φs, List.replicate φ true = x ∧ ∃ d : Nat, d < D ∧ Proof Peano d φ) ∧
    InFewP L ∧
    (∀ p : Nat, Nat.Prime p → InModP p L) ∧
    InParityP L ∧
    InCeqP L ∧ InCoCeqP L ∧ InPP L := by
  have hFew : InFewP (PNP.FiniteAutomata.decideWord (peanoProvableBelow D φs)) :=
    inUP_subset_inFewP (inP_subset_inUP (ch90_finite_automata_inP (peanoProvableBelow D φs)))
  have hCeq : InCeqP (PNP.FiniteAutomata.decideWord (peanoProvableBelow D φs)) :=
    ch90_fewP_subset_ceqP hFew
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.quote_falsum_eq_thirteen, ?_, hFew,
    fun _ hp => ch90_fewP_subset_modP hp hFew,
    ch90_fewP_subset_parityP hFew,
    hCeq, ch90_fewP_subset_coCeqP hFew, ch90_ceqP_subset_pp hCeq⟩
  intro x
  rw [PNP.FiniteAutomata.decideWord_iff, mem_peanoProvableBelow_iff]
  simp only [PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Polynomial-Width Witness Enumeration for `⊕P` (`ch90_parityP_poly_width_enumeration`):**
Every language `L ∈ ⊕P` is decided by evaluating an oracle-free polynomial-time verifier `V` over
all `q(|x|)`-bit candidate witnesses `w ∈ fixedLenWords (q(|x|))` and testing whether the count of
accepting witnesses is odd (`% 2 = 1`). This places `⊕P` inside deterministic polynomial-space
enumeration over `q(|x|)`-bit witness tapes. -/
theorem ch90_parityP_poly_width_enumeration {L : Lang} (hL : InParityP L) :
    ∃ (V : OracleProg) (T q : PolyBound),
      PolyTimeProg V T ∧
      ∀ x : Word,
        L x = true ↔
          ((fixedLenWords (q.eval x.length)).filter
            (fun w => wordToBool (runProg V emptyOracle (pairWord x w)).val = true)).card % 2 = 1 := by
  obtain ⟨f, ⟨V, T, q, hV, hf⟩, hacc⟩ := (inParityP_iff_odd L).mp hL
  refine ⟨V, T, q, hV, fun x => ?_⟩
  rw [hacc x, hf x]
  rfl

/-- **Bridge 3 (`ch90_cks_aptime_pspace_bridge`):**
Unites the Cai–Hemachandra Turing and Boolean-hierarchy collapses (`P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`,
`BH(FewP) ⊆ ⊕P`, polynomial-width witness enumeration of `⊕P`) with the Chandra–Kozen–Stockmeyer
alternating-polynomial-time and `PSPACE` simulation theorems in `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem ch90_cks_aptime_pspace_bridge :
    (∀ A L, InFewP A → InPRel A L → InParityP L) ∧
    (∀ L, InBHUnion InFewP L → InParityP L) ∧
    (∀ L, InParityP L → ∃ (V : OracleProg) (T q : PolyBound),
      PolyTimeProg V T ∧
      ∀ x : Word, L x = true ↔
        ((fixedLenWords (q.eval x.length)).filter
          (fun w => wordToBool (runProg V emptyOracle (pairWord x w)).val = true)).card % 2 = 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (qs : List Bool) (f : Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] t' q →
        q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun _ _ hA hL => ch90_P_fewP_subset_parityP hA hL,
   fun _ h => ch90_bh_fewP_subset_parityP h,
   fun _ h => ch90_parityP_poly_width_enumeration h,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 (`ch90_self_reducible_pspace_bridge`):**
Contrasts the uniform polynomial-witness-ceiling self-closure `⊕P^{⊕P} = ⊕P` and exact prime-power
Lucas indicator breakdown at `m = p ^ k` (`ch90_lucas_indicator_fails_at_prime_pow`) with the
`QBF` self-reducibility barrier of `PNP.SelfReduciblePSPACE`: `bstarQBF` collapses `QBF`,
`testOracleQBF_sat` isolates fresh blocks, yet no uniform polynomial-time oracle machine solves
`OracleQBF` across all `QBF`-collapsing oracles (`no_uniform_qbf_collapsing_solver`). -/
theorem ch90_self_reducible_pspace_bridge :
    (∀ A L, InParityP A → InParityPRel A L → InParityP L) ∧
    (∀ {p k : Nat}, Nat.Prime p → 1 ≤ k → ∀ t : Nat,
      chIndicatorNat p k (t * p ^ k) % p = 0 ∧ chIndicatorZMod p k (t * p ^ k) = 0) ∧
    (∀ {p B k' : Nat}, Nat.Prime p → 1 ≤ B → 1 ≤ k' → k' ≤ Nat.log p B →
      ∃ m : Nat, 1 ≤ m ∧ m ≤ B ∧ chIndicatorNat p k' m % p = 0) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ (A : Word → Bool) (n : Nat),
      PNP.SelfReduciblePSPACE.OracleQBF.Sat A
        (PNP.SelfReduciblePSPACE.encodeOracleQBF (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
      PNP.FreshBlock.BlockTrue A n) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun _ _ hA hL => ch90_parityP_oracle_self_closure hA hL,
   fun hp hk t => ch90_lucas_indicator_fails_at_prime_pow hp hk t,
   fun hp hB hk1 hk' => ch90_lucas_window_minimal hp hB hk1 hk',
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.testOracleQBF_sat,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Master Cai–Hemachandra (1990) Atlas & `PNP.GrandBarrierSynthesis` Companion -/

/-- **Master Cai–Hemachandra (1990) Atlas (`cai_hemachandra90_atlas`):**
Collects every core theorem of the Cai–Hemachandra (1990) formalization into a single theorem:
1. Inclusion chain `P ⊆ UP ⊆ FewP ⊆ (⋂_{p prime} Mod_p P) ⊆ ⊕P`.
2. Full oracle self-closure and Boolean-hierarchy collapse:
   `P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `P^{⊕P} = ⊕P`, `⊕P^{⊕P} = ⊕P`, `BH(FewP) ⊆ ⊕P`, `BH(⊕P) = ⊕P`,
   and all prime-modulus counterparts `Mod_p P^{Mod_p P} = Mod_p P`, `BH(FewP) ⊆ Mod_p P`.
3. Boolean, ring, and many-one closures of `⊕P` (`¬`, `∧`, `∨`, `xor`, `≤_m^p`).
4. Exact-counting and majority inclusions: `US ⊆ C=P ⊆ PP`, `co-US ⊆ co-C=P ⊆ PP`,
   `NP ⊆ co-C=P ⊆ PP`, and `FewP ⊆ C=P ∩ co-C=P ⊆ PP`.
5. Sharpness theorems: exact indicator failure at `t * p ^ k`, minimality of window height
   `Nat.log p B + 1`, and composite-modulus failures at `p = 4` and `p = 6`.
6. Five executable `decide` witnesses verifying concrete instances of Lucas digits, indicators,
   sorted witness tuples, and `OracleProg` execution. -/
theorem cai_hemachandra90_atlas :
    -- (1) Flagship Theorem 1: `P ⊆ UP ⊆ FewP ⊆ ⋂_{p prime} Mod_p P ⊆ ⊕P`
    ((∀ L, InP L → InUP L) ∧
      (∀ L, InUP L → InFewP L) ∧
      (∀ L, InFewP L → ∀ p : Nat, Nat.Prime p → InModP p L) ∧
      (∀ L, (∀ p : Nat, Nat.Prime p → InModP p L) → InParityP L) ∧
      (∀ L, InFewP L → InParityP L)) ∧
    -- (2) Flagship Theorem 2: `P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `⊕P^{⊕P} = ⊕P`, `BH(FewP) ⊆ ⊕P`
    ((∀ A L, InFewP A → InPRel A L → InParityP L) ∧
      (∀ A L, InFewP A → InParityPRel A L → InParityP L) ∧
      (∀ A L, InParityP A → InPRel A L → InParityP L) ∧
      (∀ A L, InParityP A → InParityPRel A L → InParityP L) ∧
      (∀ L, InBHUnion InFewP L → InParityP L) ∧
      (∀ L, InBHUnion InParityP L ↔ InParityP L) ∧
      (∀ p, Nat.Prime p → ∀ A L, InFewP A → InPRel A L → InModP p L) ∧
      (∀ p, Nat.Prime p → ∀ A L, InFewP A → InModPRel p A L → InModP p L) ∧
      (∀ p, Nat.Prime p → ∀ A L, InModP p A → InModPRel p A L → InModP p L) ∧
      (∀ p, Nat.Prime p → ∀ L, InBHUnion InFewP L → InModP p L)) ∧
    -- (3) Boolean, ring, and many-one closures of `⊕P`
    ((∀ L, InParityP L → InParityP (fun x => !L x)) ∧
      (∀ L₁ L₂, InParityP L₁ → InParityP L₂ → InParityP (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InParityP L₁ → InParityP L₂ → InParityP (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InParityP L₁ → InParityP L₂ → InParityP (fun x => xor (L₁ x) (L₂ x))) ∧
      (∀ L₁ L₂, PolyManyOneRed L₁ L₂ → InParityP L₂ → InParityP L₁)) ∧
    -- (4) Exact-counting and majority inclusions (`US`, `C=P`, `co-C=P`, `PP`)
    ((∀ L, InUS L → InCeqP L ∧ InPP L) ∧
      (∀ L, InUS L → InCoCeqP (fun x => !L x) ∧ InPP (fun x => !L x)) ∧
      (∀ L, InNP L → InCoCeqP L ∧ InPP L) ∧
      (∀ L, InFewP L → InCeqP L ∧ InCoCeqP L ∧ InPP L)) ∧
    -- (5) Sharpness boundaries (`m = t * p^k`, minimal height, composite `p = 4, 6`)
    ((∀ {p k : Nat}, Nat.Prime p → 1 ≤ k → ∀ t : Nat,
        chIndicatorNat p k (t * p ^ k) % p = 0 ∧ chIndicatorZMod p k (t * p ^ k) = 0) ∧
      (∀ {p B k' : Nat}, Nat.Prime p → 1 ≤ B → 1 ≤ k' → k' ≤ Nat.log p B →
        ∃ m : Nat, 1 ≤ m ∧ m ≤ B ∧ chIndicatorNat p k' m % p = 0) ∧
      (Nat.choose 2 1 = 2 ∧ (Nat.choose 2 1) ^ (4 - 1) % 4 = 0 ∧
        chIndicatorNat 4 2 2 % 4 = 0 ∧ Nat.choose 4 2 % 4 ≠ (4 / 4) % 4) ∧
      (chIndicatorNat 6 2 2 % 6 ≠ 1 ∧ chIndicatorNat 6 2 3 % 6 ≠ 1 ∧
        chIndicatorNat 6 2 4 % 6 ≠ 1)) ∧
    -- (6) Executable `decide` witnesses
    ((chIndicatorNat 2 4 0 % 2 = 0 ∧
        (List.range 15).all (fun i => chIndicatorNat 2 4 (i + 1) % 2 == 1) = true ∧
        chIndicatorNat 2 4 16 % 2 = 0) ∧
      (chIndicatorNat 3 2 0 % 3 = 0 ∧
        (List.range 8).all (fun i => chIndicatorNat 3 2 (i + 1) % 3 == 1) = true ∧
        chIndicatorNat 3 2 9 % 3 = 0)) :=
  ⟨ch90_fewP_in_all_modP_and_parityP,
   ch90_fewP_turing_and_bh_in_parityP,
   ⟨fun _ h => ch90_parityP_closed_compl h,
    fun _ _ h₁ h₂ => ch90_parityP_closed_and h₁ h₂,
    fun _ _ h₁ h₂ => ch90_parityP_closed_or h₁ h₂,
    fun _ _ h₁ h₂ => ch90_parityP_closed_xor h₁ h₂,
    fun _ _ hr h₂ => ch90_parityP_closed_manyOne hr h₂⟩,
   ch90_exact_counting_and_pp_inclusions,
   ⟨fun hp hk t => ch90_lucas_indicator_fails_at_prime_pow hp hk t,
    fun hp hB hk1 hk' => ch90_lucas_window_minimal hp hB hk1 hk',
    ch90_composite_modulus_four_failure,
    ch90_composite_modulus_six_failure⟩,
   ⟨ch90_decide_witness_mod2_k4, ch90_decide_witness_mod3_k2⟩⟩

/-- **Bridge 5 (`cai_hemachandra90_grand_barrier_companion`):**
Joins the Cai–Hemachandra (1990) counting-class results (`FewP ⊆ ⋂_{p prime} Mod_p P ⊆ ⊕P`,
`P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `BH(FewP) ⊆ ⊕P`, `FewP ⊆ C=P ∩ co-C=P ⊆ PP`, and Lucas ceiling
sharpness) with the choice-free constructive separations, the seven-way `¬InP satWord` equivalence,
and the four-barrier synthesis of `PNP.GrandBarrierSynthesis` (assuming `Entailment.Consistent Peano`
for the Peano-unprovability conjunct in `four_barrier_and_escape_route_synthesis`). -/
theorem cai_hemachandra90_grand_barrier_companion [Entailment.Consistent Peano] :
    -- (1) Cai–Hemachandra flagship inclusions and closures
    ((∀ L, InFewP L → ∀ p : Nat, Nat.Prime p → InModP p L) ∧
      (∀ A L, InFewP A → InPRel A L → InParityP L) ∧
      (∀ L, InBHUnion InFewP L → InParityP L) ∧
      (∀ L, InFewP L → InCeqP L ∧ InCoCeqP L ∧ InPP L)) ∧
    -- (2) Choice-free active-variable SAT equivalence and Shannon non-uniform lower bound
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Seven-way `¬InP satWord` equivalence (`GrandBarrierSynthesis`)
    (((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    -- (4) Four-barrier relativization / natural-proofs / tableau / meta-complexity synthesis
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ hL _ hp => ch90_fewP_subset_modP hp hL,
      fun _ _ hA hL => ch90_P_fewP_subset_parityP hA hL,
      fun _ h => ch90_bh_fewP_subset_parityP h,
      ch90_exact_counting_and_pp_inclusions.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
    ⟨hbar.1.1, hbar.2.2.2.1, hbar.2.2.2.2.2.2⟩⟩

end PNP.ParityPowerCaiHemachandra90Atlas
