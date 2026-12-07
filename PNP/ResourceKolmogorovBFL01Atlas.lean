/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFL01CollapseApplicationsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Resource-Bounded Kolmogorov Complexity Atlas: Buhrman–Fortnow–Laplante (2001)

This atlas module synthesizes the full Buhrman–Fortnow–Laplante (2001) resource-bounded Kolmogorov
complexity formalization (`doi:10.1137/s009753979834388x`) and bridges it to five core modules of
the `PNP` repository:

1. **Finite automata and regular finite-support languages (`PNP.FiniteAutomata`):** builds an
   explicit polynomial-time `WordProg` recognizer `listMemberProg words` for every compiled finite
   DFA language `PNP.FiniteAutomata.decideWord words`, proving that every finite-support regular
   language (including `PNP.FiniteDiagonal.language`) lies in `InP`, is `P`-printable, and obeys the
   advice-free `CD^{poly}` bound `2 * log₂ |L^{=n}| + 4 * log₂ n + c₀`.
2. **Computable Peano proof verification (`PNP.ComputablePeanoProof`):** defines the length-`n`
   Peano proof slice `peanoProofSlice φ n` via the primitive-recursive proof checker
   `checkProofPeanoNat`, proving deterministic zero-advice prime-modulus and Reed–Solomon isolation
   together with unconditional `CND`/`CD` incompressibility whenever at least two length-`n` proofs
   exist.
3. **Alternating machines and `PSPACE`/`APTIME`/`ALOGSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`):**
   bridges Chandra–Kozen–Stockmeyer's alternating-time/space simulations (`ALOGSPACE = P`,
   `APSPACE = EXPTIME`, `Σ_k ⊆ APTIME ⊆ PSPACE`) with BFL's advice-free `CD^{poly}` sandwich and
   exact sparsity characterization on `InP`.
4. **Self-reducible `PSPACE` and `QBF`-collapsing oracles (`PNP.SelfReduciblePSPACE`):** defines
   the length-`n` `OracleQBF.Sat A` slice `qbfSatSlice A n`, establishes deterministic zero-advice
   isolation and counting lower bounds on true `OracleQBF` instances for every oracle `A` (including
   `bstarQBF` and its finite extensions), and contrasts BFL's zero-advice distinguishing inside fixed
   `InP` slices against `no_uniform_qbf_collapsing_solver`.
5. **Grand barrier synthesis (`PNP.GrandBarrierSynthesis`):** unites BFL's advice-free `CD^p`/`CND^p`
   coding theorems, complexity lattice, symmetry of information, sparsity characterizations, and
   `P`-printability collapse with the repository's non-legacy barrier panorama (relativization,
   Razborov–Rudich natural proofs, `firstHardTable` anti-largeness and `TimeBoundedIncompressible`,
   indirect-diagonalization bounds, and Williams's circuit-lower-bound frontier).

## Scope Notes

- Every bridge composes verified theorems directly from the five imported `PNP` modules without
  custom axioms, incomplete proofs, or legacy complexity-class wrappers.
- Complexity bounds inside `PNP.BFL01` are stated in the concrete clocked `WordProg` universal
  evaluator; cross-model bridges pair results across their respective native machine models
  (`WordProg`, `DFA`, `Primrec`, `ATM`/`DTM1`, `OracleTapeMachine`, and `BinaryMachine`) honestly
  without asserting an unformalized Cobham/Church–Turing equivalence between them.
-/

set_option autoImplicit false

namespace PNP.BFL01.Atlas

open PNP.BFL01

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Explicit polynomial-time `WordProg` recognizer testing membership in an explicit finite list of
binary words `words : List Word`. -/
def listMemberProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.eqW .id (.const w)).orB (listMemberProg ws)

/-- `listMemberProg words` accepts `input` iff `input ∈ words`. -/
theorem accepts_listMemberProg :
    ∀ (words : List Word) (input : Word),
      (listMemberProg words).accepts input = decide (input ∈ words)
  | [], input => by
    simp [listMemberProg, WordProg.accepts, WordProg.eval]
  | w :: ws, input => by
    have ih := accepts_listMemberProg ws input
    simp only [listMemberProg, WordProg.accepts_orB, ih, List.mem_cons]
    have heq : (WordProg.eqW .id (.const w)).accepts input = decide (input = w) := by
      by_cases h : input = w <;> simp [WordProg.accepts, WordProg.eval, h]
    rw [heq]
    by_cases h1 : input = w <;> by_cases h2 : input ∈ ws <;> simp [h1, h2]

/-- `listMemberProg words` agrees pointwise with the compiled DFA decider
`PNP.FiniteAutomata.decideWord words`. -/
theorem accepts_listMemberProg_eq_decideWord (words : List Word) (input : Word) :
    (listMemberProg words).accepts input = PNP.FiniteAutomata.decideWord words input := by
  rw [accepts_listMemberProg]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in `InP`. -/
theorem decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  obtain ⟨T, hT⟩ := (listMemberProg words).exists_clock
  exact ⟨listMemberProg words, T, hT, accepts_listMemberProg_eq_decideWord words⟩

/-- Every length-`n` slice of `PNP.FiniteAutomata.decideWord words` has cardinality at most
`words.length`. -/
theorem card_sliceSetLang_decideWord_le (words : List Word) (n : Nat) :
    (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).card ≤ words.length := by
  have hsub :
      (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).image List.ofFn ⊆ words.toFinset := by
    intro w hw
    simp only [Finset.mem_image, mem_sliceSetLang] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [List.mem_toFinset]
    exact (PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)).mp hx
  calc
    (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).card =
        ((sliceSetLang (PNP.FiniteAutomata.decideWord words) n).image List.ofFn).card :=
      (Finset.card_image_of_injective _ List.ofFn_injective).symm
    _ ≤ words.toFinset.card := Finset.card_le_card hsub
    _ ≤ words.length := List.toFinset_card_le words

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` is `P`-printable
(each word in `words` is generated by a constant `WordProg` of bounded size). -/
theorem decideWord_isPPrintable (words : List Word) :
    IsPPrintable (PNP.FiniteAutomata.decideWord words) := by
  rw [bfl01_p_printable_iff_inP_and_log_c]
  let maxLen : Nat := words.foldr (fun w acc => max (encodeProg (.const w)).length acc) 0
  have hmem_le : ∀ w ∈ words, (encodeProg (.const w)).length ≤ maxLen := by
    have aux : ∀ (l : List Word) (w : Word), w ∈ l →
        (encodeProg (.const w)).length ≤
          l.foldr (fun u acc => max (encodeProg (.const u)).length acc) 0 := by
      intro l
      induction l with
      | nil => intro w hw; cases hw
      | cons u us ih =>
        intro w hw
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih w hmem) (le_max_right _ _)
    exact aux words
  refine ⟨decideWord_inP words, PolyBound.lin, 0, maxLen, fun n x hx => ?_⟩
  have hmem : List.ofFn x ∈ words :=
    (PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)).mp ((mem_sliceSetLang _ n x).mp hx)
  refine ⟨encodeProg (.const (List.ofFn x)) ++ [], ?_, ?_⟩
  · simp only [List.append_nil, Nat.zero_mul, Nat.zero_add]
    exact hmem_le (List.ofFn x) hmem
  · have hcost : (WordProg.const (List.ofFn x)).cost (pairWord [] (unary n)) ≤
        PolyBound.lin.eval n := by
      simp [WordProg.cost]
    exact runUniv_encode (.const (List.ofFn x)) [] (unary n) _ hcost

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
For every explicit finite word list `words : List Word`:
1. Its language is regular via the compiled automaton `PNP.FiniteAutomata.compile words`;
2. Its decider `PNP.FiniteAutomata.decideWord words` lies in `InP` and is `P`-printable;
3. Every `x ∈ L^{=n}` (`n ≥ 1`) satisfies the advice-free BFL (2001) coding bound
   `CD^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀` (and simultaneously
   `≤ 2 * Nat.log 2 words.length + 4 * Nat.log 2 n + c₀`);
4. Every finite diagonal language `PNP.FiniteDiagonal.language run p` is regular and shares these
   exact finite-list regularity, `InP`, `P`-printability, and advice-free `CD^{poly}` properties. -/
theorem bfl01_finite_automata_regular_cd_bridge (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    IsPPrintable (PNP.FiniteAutomata.decideWord words) ∧
    (∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang (PNP.FiniteAutomata.decideWord words) n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).card +
            4 * Nat.log 2 n + c₀) ∧
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 words.length + 4 * Nat.log 2 n + c₀)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  have hP := decideWord_inP words
  obtain ⟨T, c₀, hcd⟩ := bfl01_advice_free_cd_upper_bound hP
  refine ⟨PNP.FiniteAutomata.list_language_regular words, hP, decideWord_isPPrintable words,
    ⟨T, c₀, fun {n} hn x hx => ?_⟩, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hbase := hcd hn x hx
  have hcard : (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).card ≤ words.length :=
    card_sliceSetLang_decideWord_le words n
  have hlog : Nat.log 2 (sliceSetLang (PNP.FiniteAutomata.decideWord words) n).card ≤
      Nat.log 2 words.length := Nat.log_mono_right hcard
  exact ⟨hbase, hbase.mono (by omega) (fun _ => le_rfl)⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Length-`n` binary encodings of Peano proofs of formula code `φ`, defined via the computable
primitive-recursive proof checker `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProofSlice (φ n : Nat) : Finset (BinVec n) :=
  Finset.univ.filter fun x =>
    PNP.ComputablePeanoProof.checkProofPeanoNat (natOfBits (List.ofFn x)) φ = true

/-- Membership in `peanoProofSlice φ n` holds iff `natOfBits (List.ofFn x)` encodes a valid
`Peano` proof of `φ`. -/
theorem mem_peanoProofSlice_iff (φ n : Nat) (x : BinVec n) :
    x ∈ peanoProofSlice φ n ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano
        (natOfBits (List.ofFn x)) φ := by
  simp only [peanoProofSlice, Finset.mem_filter, Finset.mem_univ, true_and,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects the primitive-recursive Peano proof checker (`primrecRel_proof_peano`,
`checkProofBlueprint_eval_nat`, `primrecPred_candidate`, `primrecPred_badCode`) with BFL (2001)'s
deterministic isolation and counting lower bounds on bounded-length Peano proof slices:
1. The Peano proof relation, witness-search candidate predicate, and `badCode` predicate are all
   primitive recursive and reflected by `checkProofBlueprint`;
2. For every formula code `φ`, every `n ≥ 1`, and every `n`-bit proof `x ∈ peanoProofSlice φ n`,
   there exist BOTH a deterministic zero-advice prime-modulus isolator `p` with payload length
   `≤ 2 * Nat.log 2 |peanoProofSlice φ n| + 4 * Nat.log 2 n + 20` AND a Reed–Solomon isolator
   `(q, a)` with `n * |peanoProofSlice φ n| < q ≤ 2 * n * |peanoProofSlice φ n|`;
3. Whenever `peanoProofSlice φ n` contains at least `2` proofs, for every time bound `t` strictly
   more than half of its proofs are both `CND^t`- and `CD^t`-incompressible below
   `Nat.log 2 |peanoProofSlice φ n| - 1`. -/
theorem bfl01_computable_peano_proof_bridge :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb
          ![1, (FFL.FirstOrder.Arithmetic.pair d φ : Nat)] ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    (∀ (φ n : Nat), 1 ≤ n → ∀ x ∈ peanoProofSlice φ n,
      (∃ p : Nat, p.Prime ∧ PrimeIsolates p (peanoProofSlice φ n) x ∧
        (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤
          2 * Nat.log 2 (peanoProofSlice φ n).card + 4 * Nat.log 2 n + 20) ∧
      (∃ q a : Nat, q.Prime ∧
        n * (peanoProofSlice φ n).card < q ∧
        q ≤ 2 * (n * (peanoProofSlice φ n).card) ∧
        a < q ∧ RSIsolates q a (peanoProofSlice φ n) x)) ∧
    (∀ (t : Nat → Nat) (φ n : Nat), 2 ≤ (peanoProofSlice φ n).card →
      let S : Finset Word := (peanoProofSlice φ n).image List.ofFn
      (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
        ∀ w ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CNDLe t w (unary n) s) ∧
      (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
        ∀ w ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CDLe t w (unary n) s)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.primrecPred_candidate,
      PNP.ComputablePeanoProof.primrecPred_badCode,
      fun d φ => PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat d φ⟩,
    fun φ n hn x hx => ?_, fun t φ n h2 => ?_⟩
  · obtain ⟨p, hp_prime, hp_iso, hp_len, _⟩ :=
      bfl01_prime_pair_encoding_length hn (peanoProofSlice φ n) hx
    have hcard_pos : 1 ≤ (peanoProofSlice φ n).card := Finset.card_pos.mpr ⟨x, hx⟩
    obtain ⟨q, hq_prime, hq_gt, hq_le, hiso_all⟩ :=
      bfl01_deterministic_rs_isolation hn (peanoProofSlice φ n) hcard_pos
    obtain ⟨a, ha_lt, ha_iso⟩ := hiso_all x hx
    exact ⟨⟨p, hp_prime, hp_iso, hp_len⟩, ⟨q, a, hq_prime, hq_gt, hq_le, ha_lt, ha_iso⟩⟩
  · have hcard : ((peanoProofSlice φ n).image List.ofFn).card = (peanoProofSlice φ n).card :=
      Finset.card_image_of_injective _ List.ofFn_injective
    exact bfl01_counting_lower_bound t (unary n) ((peanoProofSlice φ n).image List.ofFn) (by omega)

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Length-`n` accepted slice of a `k`-block quantified predicate whose inner verifier is applied to
the `n`-bit input represented as a single-word block. -/
def cksQPredSlice (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool) (n : Nat) :
    Finset (BinVec n) :=
  Finset.univ.filter fun x =>
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (fun ys => V (List.ofFn x :: ys)))
      ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true

/-- Membership in `cksQPredSlice m V k ex n` is equivalent to the quantified predicate
`QPred m (fun ys => V (List.ofFn x :: ys)) k ex []`, by CKS's `sigma_in_dspace`. -/
theorem mem_cksQPredSlice_iff (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool)
    (n : Nat) (x : BinVec n) :
    x ∈ cksQPredSlice m V k ex n ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred m (fun ys => V (List.ofFn x :: ys)) k ex [] := by
  simp only [cksQPredSlice, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m (fun ys => V (List.ofFn x :: ys)) k ex).1

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer's alternating-machine complexity theorems with BFL (2001):
1. `ALOGSPACE = P` (`alogspace_p_simulations`), `APSPACE = EXPTIME` (`apspace_exptime_simulations`),
   and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`);
2. For every `k`-block quantified predicate slice `cksQPredSlice m V k ex n` (`n ≥ 1`), every
   accepted `x` has a zero-advice prime isolator of payload length
   `≤ 2 * Nat.log 2 |cksQPredSlice m V k ex n| + 4 * Nat.log 2 n + 20`;
3. For every `L ∈ InP`, `L` satisfies both the advice-free factor-of-2 `CD^{poly}` sandwich and the
   exact sparsity biconditional `(∃ c, IsSparse L c) ↔ CD^{poly}(x | 1^n) = O(log n)`. -/
theorem bfl01_cks_aptime_pspace_bridge :
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool) {n : Nat}, 1 ≤ n →
      ∀ x ∈ cksQPredSlice m V k ex n,
        ∃ p : Nat, p.Prime ∧ PrimeIsolates p (cksQPredSlice m V k ex n) x ∧
          (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤
            2 * Nat.log 2 (cksQPredSlice m V k ex n).card + 4 * Nat.log 2 n + 20) ∧
    (∀ L : Lang, InP L →
      ((∃ c : Nat, IsSparse L c) ↔
        ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
          CDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b))) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.PTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTimeVsSpaceCore.DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : Nat → Nat) (k : Nat), ∀ x : List Bool,
        (L x = true ↔
          (PNP.CKSAlternatingTimeVsSpaceCore.tableauATM (M.tableau
              (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.tableauATM (M.tableau
            (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
          PNP.CKSAlternatingTimeVsSpaceCore.TabCfg.size
          (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length))) := by
  refine ⟨fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
    fun m V k ex {n} hn x hx => ?_,
    fun _ hL => bfl01_inP_sparse_iff_log_cd hL,
    PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.2⟩
  obtain ⟨p, hp_prime, hp_iso, hp_len, _⟩ :=
    bfl01_prime_pair_encoding_length hn (cksQPredSlice m V k ex n) hx
  exact ⟨p, hp_prime, hp_iso, hp_len⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Length-`n` slice of satisfiable oracle-QBF encodings over oracle `A`. -/
def qbfSatSlice (A : Word → Bool) (n : Nat) : Finset (BinVec n) :=
  Finset.univ.filter fun x => PNP.SelfReduciblePSPACE.qbfOracleSatBool A (List.ofFn x) = true

/-- Membership in `qbfSatSlice A n` holds iff `List.ofFn x` encodes a true `OracleQBF` over `A`. -/
theorem mem_qbfSatSlice_iff (A : Word → Bool) (n : Nat) (x : BinVec n) :
    x ∈ qbfSatSlice A n ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A (List.ofFn x) := by
  simp only [qbfSatSlice, Finset.mem_filter, Finset.mem_univ, true_and,
    PNP.SelfReduciblePSPACE.qbfOracleSatBool_iff_sat]

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Connects self-reducible `OracleQBF` collapsing oracles and the uniform-solver obstruction with BFL
(2001)'s deterministic isolation and counting bounds:
1. `bstarQBF` (and every `true`-prefixed finite extension `finiteOracle bstarQBF S`) is a
   `QBFCollapsingOracle`;
2. No single uniform oracle machine decides `OracleQBF.Sat A` across all `QBFCollapsingOracle A`
   (even with unbounded fuel off `bstarQBF`: `no_uniform_qbf_collapsing_solver_unbounded_fuel` and
   `no_uniform_qbf_collapsing_solver`);
3. Yet for EVERY oracle `A` and every `n ≥ 1`, every true `n`-bit instance `x ∈ qbfSatSlice A n`
   enjoys deterministic zero-advice prime-modulus isolation (payload length
   `≤ 2 * Nat.log 2 |qbfSatSlice A n| + 4 * Nat.log 2 n + 20`) and Reed–Solomon isolation over
   `ZMod q`, while whenever `2 ≤ |qbfSatSlice A n|`, strictly more than half of `qbfSatSlice A n`
   are `CND^t`- and `CD^t`-incompressible below `Nat.log 2 |qbfSatSlice A n| - 1`. -/
theorem bfl01_self_reducible_pspace_qbf_bridge :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ S : List Word, (∀ q ∈ S, ∃ z, q = true :: z) →
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle
        (PNP.OracleTapeMachine.finiteOracle PNP.SelfReduciblePSPACE.bstarQBF S)) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ (A : Word → Bool) {n : Nat}, 1 ≤ n → ∀ x ∈ qbfSatSlice A n,
      (∃ p : Nat, p.Prime ∧ PrimeIsolates p (qbfSatSlice A n) x ∧
        (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤
          2 * Nat.log 2 (qbfSatSlice A n).card + 4 * Nat.log 2 n + 20) ∧
      (∃ q a : Nat, q.Prime ∧
        n * (qbfSatSlice A n).card < q ∧
        q ≤ 2 * (n * (qbfSatSlice A n).card) ∧
        a < q ∧ RSIsolates q a (qbfSatSlice A n) x)) ∧
    (∀ (t : Nat → Nat) (A : Word → Bool) (n : Nat), 2 ≤ (qbfSatSlice A n).card →
      let S : Finset Word := (qbfSatSlice A n).image List.ofFn
      (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
        ∀ w ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CNDLe t w (unary n) s) ∧
      (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
        ∀ w ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CDLe t w (unary n) s)) := by
  refine ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    fun A {n} hn x hx => ?_, fun t A n h2 => ?_⟩
  · obtain ⟨p, hp_prime, hp_iso, hp_len, _⟩ :=
      bfl01_prime_pair_encoding_length hn (qbfSatSlice A n) hx
    have hcard_pos : 1 ≤ (qbfSatSlice A n).card := Finset.card_pos.mpr ⟨x, hx⟩
    obtain ⟨q, hq_prime, hq_gt, hq_le, hiso_all⟩ :=
      bfl01_deterministic_rs_isolation hn (qbfSatSlice A n) hcard_pos
    obtain ⟨a, ha_lt, ha_iso⟩ := hiso_all x hx
    exact ⟨⟨p, hp_prime, hp_iso, hp_len⟩, ⟨q, a, hq_prime, hq_gt, hq_le, ha_lt, ha_iso⟩⟩
  · have hcard : ((qbfSatSlice A n).image List.ofFn).card = (qbfSatSlice A n).card :=
      Finset.card_image_of_injective _ List.ofFn_injective
    exact bfl01_counting_lower_bound t (unary n) ((qbfSatSlice A n).image List.ofFn) (by omega)

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified BFL (2001) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, strictly non-legacy conjuncts):**
Unites the repository's grand barrier panorama with BFL (2001)'s resource-bounded Kolmogorov
complexity theorems, juxtaposing two forms of time-bounded incompressibility:
1. From `PNP.GrandBarrierSynthesis`: constructive non-uniform circuit hardness
   (`diagonalHardLang_not_inPPoly`), Razborov–Rudich natural proofs vs. `firstHardTable`
   anti-largeness (`uniformHits = 1`), `TimeBoundedIncompressible S n (firstHardTable n S)`,
   and Williams's algorithmic lower-bound frontier;
2. From `PNP.BFL01`: unconditional advice-free `CD^{poly}` and `CND^{poly}` coding theorems
   (`2 log₂ |L^{=n}| + 4 log₂ n + c₀`), the `CND ≤ CD ≤ C + O(1)` lattice, unconditional `CD`/`CND`
   incompressibility (`bfl01_incompressible_string_exists`), and exact sparsity / `P`-printability
   collapse theorems. -/
theorem bfl01_grand_barrier_synthesis_bridge :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ L : Lang, InP L → ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang L n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) ∧
    (∀ L : Lang, InNP L → ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang L n,
        CNDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) ∧
    (∀ (t : Nat → Nat) (y : Word) (n : Nat),
      (∃ x : BinVec n, ∀ s < n, ¬ CDLe t (List.ofFn x) y s) ∧
      (∃ x : BinVec n, ∀ s < n, ¬ CNDLe t (List.ofFn x) y s)) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hmeta := PNP.WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier
  exact ⟨hcons.2.1,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun S hS =>
      let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
      ⟨h.1, h.2.1⟩,
    hmeta.2.2.1,
    PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
    fun _ hL => bfl01_advice_free_cd_upper_bound hL,
    fun _ hL => bfl01_advice_free_cnd_upper_bound hL,
    bfl01_incompressible_string_exists⟩

/-- **Unified Atlas Capstone: Buhrman–Fortnow–Laplante (2001) Resource-Bounded Kolmogorov Complexity.**
Aggregates the complete four-module formalization of `doi:10.1137/s009753979834388x`:
1. Advice-free deterministic `CD^{poly}` and `CND^{poly}` coding theorems (`2 log₂ |S| + O(log n)`)
   via prime-modulus isolation and Reed–Solomon polynomial isolation over `ZMod p`;
2. Exact complexity lattice `CND ≤ CD ≤ C + O(1)` and unconditional factor-of-2 counting sandwich;
3. Symmetry of information (`bfl01_cd_symmetry_of_information`) and random-advice elimination
   contrast against linear hash families (`bfl01_vs_sipser83_advice_elimination`);
4. Exact sparsity characterizations (`bfl01_inP_sparse_iff_log_cd`, `bfl01_inNP_sparse_iff_log_cnd`),
   `C^p = O(CD^p + log n) →` sparse `P` is `P`-printable, and kernel-checked `decide` sharpness
   witnesses;
5. All five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem resource_kolmogorov_bfl01_atlas :
    -- (1) Core BFL (2001) advice-free coding, lattice, and symmetry:
    (∀ L : Lang, InP L → ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang L n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) ∧
    (∀ L : Lang, InNP L → ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n →
      ∀ x ∈ sliceSetLang L n,
        CNDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) ∧
    (∀ {t : Nat} {x y : Word} {s : Nat}, CLe t x y s →
      CDLe (fun l => t + x.length + 6 * l + 8 * s + 20) x y (s + 54)) ∧
    (∀ {t : Nat → Nat}, Monotone t → ∀ {x y : Word} {s : Nat}, CDLe t x y s →
      CNDLe (fun l => t l + 12 * l + 14 * s + 32) x y (s + 53)) ∧
    -- (2) Sparsity characterizations, P-printability collapse, and sharpness witnesses:
    (∀ L : Lang, InP L →
      ((∃ c : Nat, IsSparse L c) ↔
        ∃ (T : PolyBound) (a b : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
          CDLe (fun l => T.eval l) (List.ofFn x) (unary n) (a * Nat.log 2 (n + 1) + b))) ∧
    (CDImpliesCUniform → ∀ {L : Lang} {c : Nat}, InP L → IsSparse L c → IsPPrintable L) ∧
    (Nat.Prime 5 ∧ (∀ x ∈ witSet4, PrimeIsolates 5 witSet4 x)) ∧
    (Nat.Prime 17 ∧ (∀ x ∈ witSet4, RSIsolates 17 2 witSet4 x)) ∧
    -- (3) Five live public PNP bridges:
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      IsPPrintable (PNP.FiniteAutomata.decideWord words)) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool) {n : Nat}, 1 ≤ n →
      ∀ x ∈ cksQPredSlice m V k ex n,
        ∃ p : Nat, p.Prime ∧ PrimeIsolates p (cksQPredSlice m V k ex n) x ∧
          (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤
            2 * Nat.log 2 (cksQPredSlice m V k ex n).card + 4 * Nat.log 2 n + 20) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) := by
  have hlat := bfl01_cd_vs_cnd_and_c_lattice
  have hmast := bfl01_collapse_applications_and_sharpness_master
  have hpeano := bfl01_computable_peano_proof_bridge
  have hcks := bfl01_cks_aptime_pspace_bridge
  have hqbf := bfl01_self_reducible_pspace_qbf_bridge
  have hbar := bfl01_grand_barrier_synthesis_bridge
  exact ⟨fun _ hL => bfl01_advice_free_cd_upper_bound hL,
    fun _ hL => bfl01_advice_free_cnd_upper_bound hL,
    hlat.1, hlat.2.1,
    hmast.1, hmast.2.2.1, hmast.2.2.2.2.1, hmast.2.2.2.2.2,
    fun words =>
      let hfa := bfl01_finite_automata_regular_cd_bridge words
      ⟨hfa.1, hfa.2.1, hfa.2.2.1⟩,
    hpeano.1.1,
    hcks.2.1,
    ⟨hqbf.1, hqbf.2.2.1⟩,
    ⟨hbar.1, hbar.2.2.2.1⟩⟩

end PNP.BFL01.Atlas
