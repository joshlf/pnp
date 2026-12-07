/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GW93QueryLowerBoundsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Gavaldà–Watanabe (1993): Small Descriptions Atlas and Repository Bridges

This atlas packages the complete four-module formalization of small-description (Boolean-circuit)
search complexity for `P/poly`, following Ricard Gavaldà and Osamu Watanabe, *"On the Computational
Complexity of Small Descriptions"*, *SIAM Journal on Computing* **22**(6):1257–1275 (1993),
`doi:10.1137/0222075` (conference version: *6th IEEE Structure in Complexity Theory Conference*,
1991, pp. 89–101, `doi:10.1109/sct.1991.160247`), and connects it to five live modules across the
repository:

1. **Finite Automata (`PNP.FiniteAutomata`):** equates `FiniteAutomata.decideWord words` with
   `GW93.finiteListOracle words` and proves that every compiled finite-list DFA language admits
   zero-query `FP`-computable polynomial-size Boolean circuits (`gw93_bridge_finite_automata_zero_query_circuits`).
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** bridges the primitive-recursive
   Peano proof predicate `checkProofPeanoNat` with length-bounded zero-query proof-witness circuits
   and contrasts it against `Σ₂^{P, A}` circuit search for general `P/poly` sets
   (`gw93_bridge_computable_peano_proof_small_descriptions`).
3. **Alternating Time and Bounded-Alternation Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`):**
   compiles every `GW93.InSigma2Rel A L` instance directly into a `2`-block alternating predicate
   `CKSAPTimeEqPSPACETheorem.QPred` evaluated by `sigmaATM` with at most `1` alternation and
   decided by path-replay `dfsEval`, contrasting the `Σ₂^{P, A}` upper bound against the `Δ₂^{P, A}`
   and `FP^{A ⊕ NP}` lower bounds (`gw93_bridge_cks_alternating_hierarchy_sigma2_vs_delta2`).
4. **Self-Reducible `PSPACE` and `QBF`-Collapsing Oracles (`PNP.SelfReduciblePSPACE`):** contrasts
   non-uniform `QBF`-collapsing oracle barriers (`no_uniform_qbf_collapsing_solver`) with downward
   self-reducible `P/poly` circuit recovery in unrelativized `FP^{Σ₂^P}` and non-self-reducible
   oracle lower bounds (`gw93_bridge_self_reducible_qbf_vs_ppoly_descriptions`).
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** unites the Gavaldà–Watanabe
   relativized small-description optimality theorem with the repository's seven-way `SAT` equivalence
   and relativization / natural-proofs barrier synthesis (`gw93_bridge_grand_barrier_synthesis`).
-/

namespace PNP.SmallDescriptionsGavaldaWatanabe93Atlas

open PNP.GW93

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Exact pointwise agreement between `FiniteAutomata.decideWord words` and `GW93.finiteListOracle words`. -/
theorem finiteAutomata_decideWord_eq_finiteListOracle (words : List Word) (x : Word) :
    PNP.FiniteAutomata.decideWord words x = finiteListOracle words x := by
  cases h : PNP.FiniteAutomata.decideWord words x with
  | true =>
    have hmem : x ∈ words := (PNP.FiniteAutomata.decideWord_iff words x).1 h
    simp [finiteListOracle, hmem]
  | false =>
    have hnot : x ∉ words := fun hmem => by
      have ht := (PNP.FiniteAutomata.decideWord_iff words x).2 hmem
      rw [h] at ht; cases ht
    simp [finiteListOracle, hnot]

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Every finite word list `words` defines a regular language
recognized by the compiled DFA `PNP.FiniteAutomata.compile words` whose Boolean decider
`PNP.FiniteAutomata.decideWord words` admits zero-query `FP`-computable polynomial-size circuits
in `GW93`, contrasting with the `1`-sparse oracle `oneSparseDiagOracle` defeating `FP^{A ⊕ NP}`. -/
theorem gw93_bridge_finite_automata_zero_query_circuits (words : List Word) :
    Language.IsRegular ({x | x ∈ words} : Language Bool) ∧
    (∃ M : OracleProg, ∃ q : PolyBound,
      InFPRel emptyOracle (M.eval emptyOracle) ∧
      (∀ n : Nat, (M.queries emptyOracle (unary n)).length = 0) ∧
      FindsCircuitsFor (M.eval emptyOracle) (PNP.FiniteAutomata.decideWord words) q) ∧
    (∃ A : Oracle, IsSparse A (PolyBound.const 1) ∧ InPPoly A ∧
      ∀ f : Word → Word, InFPDirectPlusNPRel A f → ∀ qB : PolyBound, ¬ FindsCircuitsFor f A qB) := by
  have hfn : PNP.FiniteAutomata.decideWord words = finiteListOracle words :=
    funext (finiteAutomata_decideWord_eq_finiteListOracle words)
  have hzero := gw93_finite_language_zero_query_fp words
  rw [← hfn] at hzero
  have ⟨_, hSp, hP, hNo⟩ := gw93_exists_1sparse_ppoly_not_fp_a_plus_np_findable
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hzero, ⟨oneSparseDiagOracle, hSp, hP, hNo⟩⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- All binary words of length `≤ N` whose binary numeral encodes a valid `Peano` proof of `φ`. -/
def boundedPeanoProofWords (φ : Nat) : Nat → List Word
  | 0 => (allWordsOfLen 0).filter (fun w => PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat w) φ)
  | N + 1 =>
    boundedPeanoProofWords φ N ++
      (allWordsOfLen (N + 1)).filter (fun w =>
        PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat w) φ)

/-- Exact membership characterization of `boundedPeanoProofWords φ N`. -/
theorem mem_boundedPeanoProofWords_iff (φ : Nat) :
    ∀ (N : Nat) (w : Word),
      w ∈ boundedPeanoProofWords φ N ↔
        w.length ≤ N ∧ PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat w) φ = true
  | 0, w => by
    simp only [boundedPeanoProofWords, allWordsOfLen, List.mem_filter, List.mem_singleton]
    constructor
    · rintro ⟨rfl, hchk⟩; exact ⟨le_rfl, hchk⟩
    · rintro ⟨hlen, hchk⟩
      cases w with
      | nil => exact ⟨rfl, hchk⟩
      | cons _ _ => simp at hlen
  | N + 1, w => by
    simp only [boundedPeanoProofWords, List.mem_append, List.mem_filter,
      mem_boundedPeanoProofWords_iff φ N]
    have hall : ∀ (k : Nat) (u : Word), u ∈ allWordsOfLen k ↔ u.length = k := by
      intro k
      induction k with
      | zero =>
        intro u; simp only [allWordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
      | succ m ihm =>
        intro u
        simp only [allWordsOfLen, List.mem_append, List.mem_map]
        cases u with
        | nil => simp
        | cons b bs =>
          cases b <;> simp [ihm bs]
    rw [hall (N + 1) w]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨hle, hchk⟩
      by_cases hlt : w.length ≤ N
      · exact Or.inl ⟨hlt, hchk⟩
      · exact Or.inr ⟨by omega, hchk⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):** The primitive-recursive Peano proof checker
`checkProofPeanoNat` decides `Proof Peano d φ` via `PrimrecRel`; for every sentence code `φ` and
length ceiling `N`, the truncated proof-witness language `{w | |w| ≤ N ∧ Proof Peano (bitsToNat w) φ}`
has zero-query `FP`-computable polynomial-size circuits, while arbitrary `P/poly` languages
have `FP^{Σ₂^{P, A}}` circuit finding (`gw93_sigma2_oracle_finds_circuits_for_ppoly`). -/
theorem gw93_bridge_computable_peano_proof_small_descriptions (φ N : Nat) :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∃ M : OracleProg, ∃ q : PolyBound,
      InFPRel emptyOracle (M.eval emptyOracle) ∧
      (∀ n : Nat, (M.queries emptyOracle (unary n)).length = 0) ∧
      FindsCircuitsFor (M.eval emptyOracle) (finiteListOracle (boundedPeanoProofWords φ N)) q) ∧
    (∀ A : Oracle, InPPoly A →
      ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel A f ∧ FindsMinLexCircuitsFor f A p) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    fun d => PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ,
    gw93_finite_language_zero_query_fp (boundedPeanoProofWords φ N),
    fun A ⟨p, hp⟩ => ?_⟩
  obtain ⟨f, hfp, hmin⟩ := gw93_sigma2_oracle_finds_circuits_for_ppoly A p hp
  exact ⟨f, p, hfp, hmin⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Pads any word `u` of length `≤ B` into an exact `(B + 1)`-bit block `0^{B - |u|} 1 u`. -/
def padLenBounded (B : Nat) (u : Word) : Word :=
  List.replicate (B - u.length) false ++ true :: u

/-- Decodes a fixed-width padded block back to a word of length `≤ B` by dropping leading `false`s
and the delimiter `true`. -/
def decodeLenBounded (y : Word) : Word :=
  (y.dropWhile (fun b => !b)).drop 1

/-- `padLenBounded B u` has exact length `B + 1` whenever `u.length ≤ B`. -/
theorem padLenBounded_length (B : Nat) (u : Word) (hu : u.length ≤ B) :
    (padLenBounded B u).length = B + 1 := by
  simp only [padLenBounded, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Round-trip decoding: `decodeLenBounded (padLenBounded B u) = u`. -/
theorem decodeLenBounded_padLenBounded (B : Nat) (u : Word) :
    decodeLenBounded (padLenBounded B u) = u := by
  unfold decodeLenBounded padLenBounded
  have hdw : ∀ (k : Nat),
      (List.replicate k false ++ true :: u).dropWhile (fun b => !b) = true :: u := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  rw [hdw (B - u.length)]
  rfl

/-- Every `(B + 1)`-bit block decodes under `decodeLenBounded` to a word of length `≤ B`. -/
theorem decodeLenBounded_length_le (B : Nat) (y : Word) (hy : y.length = B + 1) :
    (decodeLenBounded y).length ≤ B := by
  unfold decodeLenBounded
  have hdw_le : ∀ (p : Bool → Bool) (l : Word), (l.dropWhile p).length ≤ l.length := by
    intro p l
    induction l with
    | nil => exact le_rfl
    | cons a rest ih =>
      simp only [List.dropWhile_cons]
      cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hle : (y.dropWhile (fun b => !b)).length ≤ y.length := hdw_le _ y
  cases h : y.dropWhile (fun b => !b) with
  | nil => simp
  | cons a rest =>
    rw [h] at hle
    simp only [List.drop_succ_cons, List.drop_zero]
    simp only [List.length_cons] at hle
    omega

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Every `Σ₂^{P, A}` oracle language `L` (`InSigma2Rel A L`) compiles pointwise at any input `x` into
a `2`-block alternating predicate `CKSAPTimeEqPSPACETheorem.QPred m V_q 2 true []` evaluated by the
bounded-alternation machine `sigmaATM m V_q` (with at most `1` quantifier alternation via
`sigmaATM_levels` and path-replay stack bound `2 * (m + 1)` via `sigma_in_dspace`). Paired with
`gw93_sigma2_oracle_finds_circuits_for_ppoly` and `gw93_exists_sparse_ppoly_fooling_budget`, this
links the `Σ₂` alternation structure directly to the `Δ₂^{P, A}` vs `Δ₃^{P, A}` small-description
separation. -/
theorem gw93_bridge_cks_alternating_hierarchy_sigma2_vs_delta2
    (A L : Oracle) (hL : InSigma2Rel A L) (x : Word) :
    (∃ (m : Nat) (Vq : List (List Bool) → Bool),
      (L x = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m Vq 2 true []) ∧
      ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vq).eval (2 * (m + 1)) ⟨2, true, [], []⟩ = true ↔
        L x = true) ∧
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m Vq)
        ⟨2, true, [], []⟩ (2 * (m + 1)) [] = true ↔ L x = true)) ∧
    (∀ B : PolyBound, ∃ O : Oracle, IsSparse O ((B.mul B).add (PolyBound.const 1)) ∧ InPPoly O ∧
      ∀ M V : OracleProg, ∀ wB qB : PolyBound, WithinNPBudget B M V wB →
        ¬ FindsCircuitsFor (M.eval (npOracle V wB O)) O qB) := by
  obtain ⟨V, w₁, w₂, _, _, hspec⟩ := hL
  let B := max (w₁.eval x.length) (w₂.eval x.length)
  let m := B + 1
  let Vq : List (List Bool) → Bool := fun ys =>
    match ys with
    | [y₁, y₂] =>
      let u₁ := decodeLenBounded y₁
      let u₂ := decodeLenBounded y₂
      decide (u₁.length ≤ w₁.eval x.length) &&
        (!decide (u₂.length ≤ w₂.eval x.length) || V.accepts A (pairWord x (pairWord u₁ u₂)))
    | _ => false
  have hQPred : L x = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m Vq 2 true [] := by
    rw [hspec x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append, Vq,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff,
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨u₁, hu₁, hall⟩
      refine ⟨padLenBounded B u₁, padLenBounded_length B u₁ (le_trans hu₁ (le_max_left _ _)),
        fun y₂ hy₂ => ?_⟩
      rw [decodeLenBounded_padLenBounded]
      refine ⟨hu₁, ?_⟩
      by_cases hu₂ : (decodeLenBounded y₂).length ≤ w₂.eval x.length
      · exact Or.inr (hall (decodeLenBounded y₂) hu₂)
      · exact Or.inl hu₂
    · rintro ⟨y₁, _, hall⟩
      have h0 := hall (padLenBounded B []) (padLenBounded_length B [] (Nat.zero_le B))
      refine ⟨decodeLenBounded y₁, h0.1, fun u₂ hu₂ => ?_⟩
      have h2 := (hall (padLenBounded B u₂)
        (padLenBounded_length B u₂ (le_trans hu₂ (le_max_right _ _)))).2
      rw [decodeLenBounded_padLenBounded] at h2
      exact h2.resolve_left (not_not.2 hu₂)
  refine ⟨⟨m, Vq, hQPred,
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m Vq 2 true []).trans hQPred.symm,
      (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m Vq 2 true).1.trans hQPred.symm⟩,
    fun B => ?_⟩
  have ⟨hSp, hP, hNo⟩ := gw93_exists_sparse_ppoly_fooling_budget B
  exact ⟨budgetDiagOracle B, hSp, hP, hNo⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts the repository's `QBF`-collapsing oracle non-uniformity theorem
(`no_uniform_qbf_collapsing_solver` and `bstarQBF_collapsing`) with `GW93`'s
sharp structural dichotomy between downward self-reducible `P/poly` sets (circuits recovered in
unrelativized `FP^{Σ₂^P}` with zero oracle queries) and non-self-reducible quasi-polynomially
sparse oracles (`diagOracle` defeating every `FP^{NP^A}` circuit finder). -/
theorem gw93_bridge_self_reducible_qbf_vs_ppoly_descriptions :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle
      PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ A : Oracle, InPPoly A → IsDownwardSelfReducible A →
      ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel emptyOracle f ∧ FindsCircuitsFor f A p) ∧
    (∀ f : Word → Word, InFPSigma1Rel diagOracle f →
      ∀ qB : PolyBound, ¬ FindsCircuitsFor f diagOracle qB) := by
  refine ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    fun A ⟨p, hp⟩ hdsr => ?_,
    gw93_exists_quasipoly_sparse_not_fp_np_findable.2⟩
  obtain ⟨f, hfp, hfind⟩ := gw93_self_reducible_unrelativized_sigma2_finds_circuits A p hp hdsr
  exact ⟨f, p, hfp, hfind⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Packages the unconditional Gavaldà–Watanabe small-description optimality synthesis alongside the
repository's seven-way `SAT` equivalence and the relativization / Razborov–Rudich natural-proofs
barriers from `PNP.GrandBarrierSynthesis` (strictly using canonical complexity definitions). -/
theorem gw93_bridge_grand_barrier_synthesis [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ A : Oracle, InPPoly A →
      ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel A f ∧ FindsMinLexCircuitsFor f A p) ∧
    (∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ (M : OracleProg) (s : Nat),
        (∀ O : Oracle, (M.queries O (unary n)).length ≤ c * Nat.log 2 n) →
        ∀ (oracleOf : Word → Oracle),
          (∀ w : Word, InSigma2Rel (singletonOracle w) (oracleOf w)) →
          ∃ w : Word, w.length = n ∧
            ¬ ∃ C : Circuit,
              decodeCircuit n s (M.eval (oracleOf w) (unary n)) = some C ∧
              ∀ x : Word, x.length = n → C.eval x = singletonOracle w x) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hopt := gw93_sigma2_optimal_for_ppoly_descriptions
  exact ⟨h7.1, h4.2.1.1, hopt.1, hopt.2.2.2.2.2.2.2⟩

/-! ## Section 6: Unified Master Atlas Theorem -/

/-- **Unified Gavaldà–Watanabe (1993) Small Descriptions Master Atlas
(`gw93_small_descriptions_master_atlas`):**
Exports the complete upper-bound, lower-bound, query-complexity, sharpness, and `decide`-witness
inventory for small circuit descriptions of `P/poly` sets. -/
theorem gw93_small_descriptions_master_atlas :
    -- (1) Universal `FP^{Σ₂^{P, A}}` lexicographically minimal circuit finding and `EL₃` placement:
    ((∀ A : Oracle, InPPoly A →
        ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel A f ∧ FindsMinLexCircuitsFor f A p) ∧
      (∀ A : Oracle, InPPoly A → ∀ L : Oracle, InSigma3Rel A L →
        ∃ S : Oracle, InNPRel emptyOracle S ∧ InSigma2Rel (joinOracle A S) L)) ∧
    -- (2) Structural upper bounds (polynomially sparse in `FP^{NP^A}`; downward self-reducible in `FP^{Σ₂^P}`):
    ((∀ A : Oracle, ∀ p : PolyBound, IsSparse A p →
        ∃ f : Word → Word, ∃ q : PolyBound, InFPSigma1Rel A f ∧ FindsCircuitsFor f A q) ∧
      (∀ A : Oracle, InPPoly A → IsDownwardSelfReducible A →
        ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel emptyOracle f ∧ FindsCircuitsFor f A p)) ∧
    -- (3) Three unconditional oracle diagonalization lower bounds:
    ((∃ A : Oracle, IsSparse A (PolyBound.const 1) ∧ InPPoly A ∧
        ∀ f : Word → Word, InFPDirectPlusNPRel A f → ∀ qB : PolyBound, ¬ FindsCircuitsFor f A qB) ∧
      (∀ B : PolyBound, ∃ A : Oracle, IsSparse A ((B.mul B).add (PolyBound.const 1)) ∧ InPPoly A ∧
        ∀ M V : OracleProg, ∀ wB qB : PolyBound, WithinNPBudget B M V wB →
          ¬ FindsCircuitsFor (M.eval (npOracle V wB A)) A qB) ∧
      (∀ f : Word → Word, InFPSigma1Rel diagOracle f →
        ∀ qB : PolyBound, ¬ FindsCircuitsFor f diagOracle qB)) ∧
    -- (4) Tight adaptive query complexity (`< n` / `O(log n)` insufficient vs `n + 1` sufficient for 1-sparse):
    ((∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ∀ (M : OracleProg) (s : Nat),
          (∀ O : Oracle, (M.queries O (unary n)).length ≤ c * Nat.log 2 n) →
          ∀ (oracleOf : Word → Oracle),
            (∀ w : Word, InSigma2Rel (singletonOracle w) (oracleOf w)) →
            ∃ w : Word, w.length = n ∧
              ¬ ∃ C : Circuit,
                decodeCircuit n s (M.eval (oracleOf w) (unary n)) = some C ∧
                ∀ x : Word, x.length = n → C.eval x = singletonOracle w x) ∧
      (∀ A : Oracle,
        (∀ n : Nat, ∃ ws : List Word, ws.length ≤ 1 ∧ (∀ w ∈ ws, w.length = n) ∧
          ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws)) →
        ∃ O_np : Oracle, InNPRel A O_np ∧ ∃ M : OracleProg,
          (∀ n : Nat, (M.queries O_np (unary n)).length ≤ n + 1) ∧
          FindsCircuitsFor (M.eval O_np) A (PolyBound.linear 4))) ∧
    -- (5) Sharpness contrasts & kernel-verified executable witnesses:
    ((∀ ws : List Word, ∃ M : OracleProg, ∃ q : PolyBound,
        InFPRel emptyOracle (M.eval emptyOracle) ∧
        (∀ n : Nat, (M.queries emptyOracle (unary n)).length = 0) ∧
        FindsCircuitsFor (M.eval emptyOracle) (finiteListOracle ws) q) ∧
      (witnessTreeN3.prune 2).leaves.length < (allWordsOfLen 3).length) := by
  have hopt := gw93_sigma2_optimal_for_ppoly_descriptions
  refine ⟨⟨hopt.1, hopt.2.1⟩, ⟨hopt.2.2.1, hopt.2.2.2.1⟩,
    ⟨hopt.2.2.2.2.1, hopt.2.2.2.2.2.1, gw93_exists_quasipoly_sparse_not_fp_np_findable.2⟩,
    ⟨hopt.2.2.2.2.2.2.2, gw93_n_plus_one_queries_suffice_singletons⟩,
    ⟨gw93_finite_language_zero_query_fp, gw93_decide_witness_n3_pruned_pigeonhole.2.1⟩⟩

end PNP.SmallDescriptionsGavaldaWatanabe93Atlas
