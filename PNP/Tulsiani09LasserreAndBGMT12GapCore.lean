/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import PNP.Chan16UnconditionalApproxResistanceCore
import PNP.SumOfSquaresCoreAndDuality

/-!
# Lasserre (`Tulsiani '09`) versus Mixed `SA + SDP` (`BGMT '12`) Integrality Gaps

This module formalizes the proof-system side of approximation resistance from pairwise
independence and the precise scope separating the two classical integrality-gap theorems:

- Schoenebeck (*FOCS 2008*, `doi:10.1109/FOCS.2008.74`) and Tulsiani (*STOC 2009*,
  `doi:10.1145/1536414.1536457`): `Ω(n)`-round **Lasserre / Sum-of-Squares** gaps (`1` versus
  `|P| / 2^k + ε`) for every predicate `P` containing a pairwise-independent *coset of a linear
  subspace*;
- Benabbas, Georgiou, Magen, and Tulsiani (*Theory of Computing* 8, 2012,
  `doi:10.4086/toc.2012.v008a012`): `Ω(n)`-round **mixed Sherali–Adams + basic SDP** gaps for
  every predicate supporting *any* pairwise-independent distribution.

## Main results

1. **CSP to CNF and live proof systems.** `cspCNF` encodes `Max-CSP(P)` instances as CNFs
   (`cspCNF_eval_iff`), so Lasserre and Sherali–Adams value `1` are the live objects
   `SoSPseudoExpectation` and `SAPseudoExpectation` of `PNP.SumOfSquaresCoreAndDuality` and
   `PNP.SheraliAdamsCore`; they block low-degree refutations (`lasserreValueOne_blocks_sos`,
   `saValueOne_blocks_sa`), and Lasserre value `1` at degree `2d` implies Sherali–Adams value `1`
   at degree `d` (`lasserreValueOne_to_saValueOne`).
2. **The `BGMT '12` local distributions and SDP vectors, unconditionally.** For every instance of a
   predicate supporting a pairwise-independent distribution, the shifted local distributions are
   supported on satisfying assignments and have identical uniform `1`- and `2`-marginals
   (`localSampler_value_one`, `localSampler_pairCount_eq`), and explicit vectors in `ℚ^{n+1}`
   realize all of these marginals as Gram entries: `bgmt_basic_sdp_value_one` constructs a
   `BasicSDPSolution` of value `1` for **every** instance with injective scopes.
3. **Scope: `Tulsiani '09` hypotheses are strictly stronger than `BGMT '12` hypotheses.**
   `tulsianiHyp_imp_bgmtHyp`, `hadamard_tulsianiHyp`, and `bgmt_strictly_more_general`:
   `P_sep` supports a pairwise-independent distribution (`psep_bgmtHyp`) but contains no
   pairwise-independent coset of any linear code (`psep_not_tulsianiHyp`, from the dyadic
   obstruction `psep_no_pairwiseIndependent_pow_two`).
4. **Gap statements and their consequences.** `Tulsiani09Statement` and `BGMT12Statement` package
   the external `Ω(n)`-round theorems; `tulsiani09_sos_degree_gap` and `bgmt12_sa_sdp_gap` derive
   the degree lower bounds against live `SoSProof` / `SAProof` refutations and attach the
   unconditional SDP solution.
5. **Scope guard below `Res(⊕)`.** `linear_gap_vs_gaussian_elimination`: for pure linear
   predicates, any Lasserre value-`1` certificate on an unsatisfiable instance coexists with an
   exact Gaussian-elimination refutation; `contradictory3_sdp_vs_rref` exhibits an instance with a
   value-`1` basic SDP solution that `rrefBuild` refutes.

## Scope and honesty

The `Ω(n)`-round statements require random expanding instances and are external, entering only as
the hypotheses `Tulsiani09Statement` / `BGMT12Statement`. Integrality gaps are lower bounds for
specific proof systems (`SoS`, `SA`); they make no claim about `P` versus `NP`, and pure linear
predicates are solved exactly by Gaussian elimination, which `SoS` and `SA` cannot simulate at low
degree.

## Prior-Art Credit

Complements `https://github.com/cslib-community/cslib-frontier` (`PCP/Approximation/Hastad/*`,
`UniqueGames/*`) and `https://github.com/facebookresearch/atlas-lean` (`Payoff.lean`), and builds on
the live `PNP.SumOfSquaresCoreAndDuality`, `PNP.SheraliAdamsCore`, and
`PNP.ResXorLinearAlgebraCore`.
-/

set_option autoImplicit false

namespace PNP.Tulsiani09LasserreAndBGMT12GapCore

open PNP.ResXorLinearAlgebraCore
open PNP.PairwiseIndependentSubgroupCodeCore
open PNP.Chan16UnconditionalApproxResistanceCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open Finset

/-! ## Section 1: `Max-CSP(P)` as CNF and the Live Lasserre / Sherali–Adams Objects -/

section CNFEncoding

variable {k n : ℕ}

/-- Enumeration of all vectors of `𝔽₂^k`. -/
def allVecs : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allVecs k).flatMap fun v => [Fin.cons false v, Fin.cons true v]

/-- Every vector occurs in `allVecs k`. -/
theorem mem_allVecs : ∀ {k : ℕ} (x : Fin k → Bool), x ∈ allVecs k
  | 0, x => by
    have : x = Fin.elim0 := funext fun i => i.elim0
    simp [allVecs, this]
  | k + 1, x => by
    simp only [allVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail x, mem_allVecs _, ?_⟩
    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    cases h0 : x 0
    · left; rw [hx, h0]; rfl
    · right; rw [hx, h0]; rfl

/-- The clause forbidding the local view `x` of constraint `C`. -/
def forbidClause (C : BConstraint k n) (x : Fin k → Bool) : Clause n :=
  (List.finRange k).map fun i => ⟨C.scope i, !(xor (x i) (C.shift i))⟩

/-- The forbidding clause holds exactly when the local view differs from `x`. -/
theorem forbidClause_eval (C : BConstraint k n) (x : Fin k → Bool) (a : F2Vec n) :
    Clause.eval (forbidClause C x) a = true ↔ C.localView a ≠ x := by
  simp only [Clause.eval, forbidClause, List.any_map, List.any_eq_true, List.mem_finRange,
    true_and, Function.comp_apply, Lit.eval, ne_eq, funext_iff, not_forall]
  refine exists_congr fun i => ?_
  simp only [BConstraint.localView]
  cases a (C.scope i) <;> cases x i <;> cases C.shift i <;> decide

/-- CNF encoding of `Max-CSP(P)`: for each constraint, forbid every rejected local view. -/
def cspCNF (P : (Fin k → Bool) → Bool) (I : BInstance k n) : CNF n :=
  I.cons.flatMap fun C => ((allVecs k).filter fun x => !P x).map (forbidClause C)

/-- The CNF encoding is satisfied exactly by the assignments satisfying every constraint. -/
theorem cspCNF_eval_iff (P : (Fin k → Bool) → Bool) (I : BInstance k n) (a : F2Vec n) :
    CNF.eval (cspCNF P I) a = true ↔ ∀ C ∈ I.cons, C.sat P a = true := by
  simp only [CNF.eval, cspCNF, List.all_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h C hC
    by_contra hsat
    have hf : P (C.localView a) = false := by simpa [BConstraint.sat] using hsat
    have := h _ ⟨C, hC, C.localView a, ⟨mem_allVecs _, hf⟩, rfl⟩
    exact (forbidClause_eval C _ a).mp this rfl
  · rintro h c ⟨C, hC, x, ⟨_, hx⟩, rfl⟩
    refine (forbidClause_eval C x a).mpr fun hEq => ?_
    have := h C hC
    rw [BConstraint.sat, hEq, hx] at this
    exact Bool.noConfusion this

/-- Lasserre (`SoS`) value `1` at degree `D`: a degree-`D` `SoS` pseudo-expectation for the CNF. -/
def LasserreValueOne (D : ℕ) (P : (Fin k → Bool) → Bool) (I : BInstance k n) : Prop :=
  Nonempty (SoSPseudoExpectation D (cspCNF P I))

/-- Sherali–Adams value `1` at degree `d`: a degree-`d` `SA` pseudo-expectation for the CNF. -/
def SAValueOne (d : ℕ) (P : (Fin k → Bool) → Bool) (I : BInstance k n) : Prop :=
  Nonempty (SAPseudoExpectation d (cspCNF P I))

/-- Lasserre value `1` at degree `D` rules out every `SoS` refutation of degree `≤ D`. -/
theorem lasserreValueOne_blocks_sos {D : ℕ} {P : (Fin k → Bool) → Bool} {I : BInstance k n}
    (h : LasserreValueOne D P I) (π : SoSProof (cspCNF P I)) : D < π.degree := by
  obtain ⟨E⟩ := h
  by_contra hle
  exact sos_sound_via_pseudoExpectation E π (Nat.le_of_not_lt hle)

/-- Sherali–Adams value `1` at degree `d` rules out every `SA` refutation of degree `≤ d`. -/
theorem saValueOne_blocks_sa {d : ℕ} {P : (Fin k → Bool) → Bool} {I : BInstance k n}
    (h : SAValueOne d P I) (π : SAProof (cspCNF P I)) : d < π.degree := by
  obtain ⟨E⟩ := h
  by_contra hle
  exact sa_pseudoExpectation_blocks_sa_refutation E π (Nat.le_of_not_lt hle)

/-- **Lasserre dominates Sherali–Adams:** Lasserre value `1` at degree `D` yields Sherali–Adams
value `1` at every degree `d` with `2d ≤ D`. -/
theorem lasserreValueOne_to_saValueOne {D d : ℕ} {P : (Fin k → Bool) → Bool}
    {I : BInstance k n} (h : LasserreValueOne D P I) (hd : 2 * d ≤ D) : SAValueOne d P I := by
  obtain ⟨E⟩ := h
  exact ⟨sosPseudo_to_saPseudo E hd⟩

end CNFEncoding

/-! ## Section 2: `BGMT '12` Local Distributions -/

section LocalDistributions

variable {Ω : Type} [Fintype Ω] {k n : ℕ}

/-- Shift every sample of an encoding by the literal pattern `b`. -/
def shiftEnc (enc : Ω → Fin k → Bool) (b : Fin k → Bool) (ω : Ω) : Fin k → Bool :=
  fun i => xor (enc ω i) (b i)

/-- Shifting preserves pairwise independence. -/
theorem shiftEnc_pairwiseIndependent {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc)
    (b : Fin k → Bool) : IsPairwiseIndependent (shiftEnc enc b) := by
  intro i j hij a a'
  have hc : pairCount (shiftEnc enc b) i j a a' = pairCount enc i j (xor a (b i)) (xor a' (b j)) := by
    unfold pairCount shiftEnc
    refine congrArg card (filter_congr fun ω _ => ?_)
    cases enc ω i <;> cases enc ω j <;> cases a <;> cases a' <;> cases b i <;> cases b j <;>
      decide
  rw [hc]
  exact h i j hij _ _

/-- The local distribution of constraint `C`: the values `enc ω ⊕ b` of its scope variables. -/
def localSampler (enc : Ω → Fin k → Bool) (C : BConstraint k n) : Ω → Fin k → Bool :=
  shiftEnc enc C.shift

omit [Fintype Ω] in
/-- **Local value one:** every local assignment satisfies its constraint. -/
theorem localSampler_value_one {enc : Ω → Fin k → Bool} {P : (Fin k → Bool) → Bool}
    (hsupp : SupportedOn enc P) (C : BConstraint k n) (ω : Ω) :
    P (fun i => xor (localSampler enc C ω i) (C.shift i)) = true := by
  have : (fun i => xor (localSampler enc C ω i) (C.shift i)) = enc ω := by
    funext i; simp [localSampler, shiftEnc]
  rw [this]; exact hsupp ω

/-- **Uniform pair marginals:** every local distribution assigns probability `1/4` to each value
pair on each pair of distinct scope positions. -/
theorem localSampler_pairCount_mul {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc)
    (C : BConstraint k n) {i j : Fin k} (hij : i ≠ j) (a b : Bool) :
    pairCount (localSampler enc C) i j a b * 4 = Fintype.card Ω := by
  have := shiftEnc_pairwiseIndependent h C.shift i j hij a b
  simpa [Fintype.card_bool, localSampler] using this

/-- **Uniform single marginals:** every local distribution assigns probability `1/2` to each
value of each scope variable. -/
theorem localSampler_coordCount_mul {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc)
    (hk : 2 ≤ k) (C : BConstraint k n) (i : Fin k) (a : Bool) :
    coordCount (localSampler enc C) i a * 2 = Fintype.card Ω := by
  have := balanced_of_pairwiseIndependent (shiftEnc_pairwiseIndependent h C.shift) hk i a
  simpa [Fintype.card_bool, localSampler] using this

/-- **Pairwise consistency of all local distributions:** any two constraints induce the same
marginal on any two pairs of scope positions, so the family is consistent on every set of at most
two variables regardless of how scopes overlap. -/
theorem localSampler_pairCount_eq {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc)
    (C C' : BConstraint k n) {i j i' j' : Fin k} (hij : i ≠ j) (hij' : i' ≠ j') (a b : Bool) :
    pairCount (localSampler enc C) i j a b = pairCount (localSampler enc C') i' j' a b := by
  have h1 := localSampler_pairCount_mul h C hij a b
  have h2 := localSampler_pairCount_mul h C' hij' a b
  omega

end LocalDistributions

/-! ## Section 3: The Basic SDP Vector Solution -/

section SDP

variable {k n : ℕ}

/-- Rational inner product on `ℚ^N`. -/
def dotQ {N : ℕ} (x y : Fin N → ℚ) : ℚ := ∑ t, x t * y t

/-- The unit vector `u_∅ = e_0 ∈ ℚ^{n+1}`. -/
def sdpUnit (n : ℕ) : Fin (n + 1) → ℚ := fun t => if t = 0 then 1 else 0

/-- The SDP vector `u_{v,a} = ½ e_0 ± ½ e_{v+1}` of the event `x_v = a`. -/
def sdpVec (n : ℕ) (v : Fin n) (a : Bool) : Fin (n + 1) → ℚ :=
  fun t => if t = 0 then 1 / 2 else if t = v.succ then (if a then 1 / 2 else -1 / 2) else 0

/-- Sum of products of point masses on `Fin n`. -/
theorem sum_ite_mul_ite (v w : Fin n) (α β : ℚ) :
    ∑ t : Fin n, (if t = v then α else 0) * (if t = w then β else 0) =
      if v = w then α * β else 0 := by
  by_cases hvw : v = w
  · subst hvw
    simp [← ite_and]
  · simp only [hvw, ↓reduceIte]
    refine sum_eq_zero fun t _ => ?_
    by_cases htv : t = v
    · subst htv; simp [hvw]
    · simp [htv]

/-- **Gram table of the SDP vectors:** `⟨u_{v,a}, u_{w,b}⟩ = [a = b] / 2` for `v = w` and `1/4`
otherwise. -/
theorem dotQ_sdpVec (v w : Fin n) (a b : Bool) :
    dotQ (sdpVec n v a) (sdpVec n w b) =
      if v = w then (if a = b then 1 / 2 else 0) else 1 / 4 := by
  unfold dotQ sdpVec
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
  have := sum_ite_mul_ite v w (if a then (1 : ℚ) / 2 else -1 / 2) (if b then (1 : ℚ) / 2 else -1 / 2)
  rw [this]
  by_cases hvw : v = w <;> cases a <;> cases b <;> simp [hvw] <;> norm_num

/-- `u_{v,1} + u_{v,0} = u_∅`. -/
theorem sdpVec_sum (v : Fin n) :
    (fun t => sdpVec n v true t + sdpVec n v false t) = sdpUnit n := by
  funext t
  unfold sdpVec sdpUnit
  by_cases h0 : t = 0
  · simp [h0]; norm_num
  · by_cases hv : t = v.succ
    · simp [hv]; norm_num
    · simp [h0, hv]

/-- `‖u_∅‖² = 1`. -/
theorem dotQ_sdpUnit : dotQ (sdpUnit n) (sdpUnit n) = 1 := by
  unfold dotQ sdpUnit
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- A basic SDP solution of value `1` compatible with a family of local distributions (uniform on
`Ω`): local value `1`, a unit vector, event vectors summing to it, orthogonality of complementary
events, and Gram entries equal to the `1`- and `2`-marginals of every local distribution. -/
structure BasicSDPSolution (P : (Fin k → Bool) → Bool) (I : BInstance k n) (Ω : Type)
    [Fintype Ω] (loc : BConstraint k n → Ω → Fin k → Bool) (N : ℕ)
    (vec : Fin n → Bool → Fin N → ℚ) (unit : Fin N → ℚ) : Prop where
  -- Every local assignment satisfies its constraint.
  value_one : ∀ C ∈ I.cons, ∀ ω, P (fun i => xor (loc C ω i) (C.shift i)) = true
  -- The unit vector has norm `1`.
  unit_norm : dotQ unit unit = 1
  -- Event vectors of a variable sum to the unit vector.
  vec_sum : ∀ v, (fun t => vec v true t + vec v false t) = unit
  -- Complementary events are orthogonal.
  orth : ∀ v, dotQ (vec v true) (vec v false) = 0
  -- Diagonal Gram entries match single-variable marginals.
  diag : ∀ C ∈ I.cons, ∀ i a,
    dotQ (vec (C.scope i) a) (vec (C.scope i) a) * Fintype.card Ω = coordCount (loc C) i a
  -- Off-diagonal Gram entries match pair marginals.
  pair : ∀ C ∈ I.cons, ∀ i j, i ≠ j → ∀ a b,
    dotQ (vec (C.scope i) a) (vec (C.scope j) b) * Fintype.card Ω = pairCount (loc C) i j a b

/-- **`BGMT '12` SDP half, unconditionally:** if `P` supports a pairwise-independent
distribution, then every instance with injective scopes has a basic SDP solution of value `1`
built from the explicit vectors `sdpVec`. -/
theorem bgmt_basic_sdp_value_one {Ω : Type} [Fintype Ω] {enc : Ω → Fin k → Bool}
    {P : (Fin k → Bool) → Bool} (h : IsPairwiseIndependent enc) (hk : 2 ≤ k)
    (hsupp : SupportedOn enc P) (I : BInstance k n)
    (hs : ∀ C ∈ I.cons, Function.Injective C.scope) :
    BasicSDPSolution P I Ω (localSampler enc) (n + 1) (sdpVec n) (sdpUnit n) where
  value_one C _ ω := localSampler_value_one hsupp C ω
  unit_norm := dotQ_sdpUnit
  vec_sum := sdpVec_sum
  orth v := by rw [dotQ_sdpVec]; simp
  diag C _ i a := by
    rw [dotQ_sdpVec]
    split_ifs with h1 h2
    swap; · exact absurd rfl h2
    swap; · exact absurd rfl h1
    have := localSampler_coordCount_mul h hk C i a
    have : (coordCount (localSampler enc C) i a : ℚ) * 2 = Fintype.card Ω := by
      exact_mod_cast this
    linarith
  pair C hC i j hij a b := by
    have hne : C.scope i ≠ C.scope j := fun e => hij (hs C hC e)
    rw [dotQ_sdpVec]
    simp only [hne, ↓reduceIte]
    have := localSampler_pairCount_mul h C hij a b
    have : (pairCount (localSampler enc C) i j a b : ℚ) * 4 = Fintype.card Ω := by
      exact_mod_cast this
    linarith

end SDP

/-! ## Section 4: `Tulsiani '09` versus `BGMT '12` Hypotheses -/

section Hypotheses

variable {k : ℕ}

/-- `BGMT '12` hypothesis: `P` supports a pairwise-independent distribution with rational weights. -/
def BGMTHyp (P : (Fin k → Bool) → Bool) : Prop :=
  ∃ (N : ℕ) (enc : Fin N → Fin k → Bool), 0 < N ∧ IsPairwiseIndependent enc ∧ SupportedOn enc P

/-- `Tulsiani '09` hypothesis: `P` contains a pairwise-independent coset `b ⊕ H` of a binary
linear code `H` (presented by any generator columns, multiplicities allowed). -/
def TulsianiHyp (P : (Fin k → Bool) → Bool) : Prop :=
  ∃ (m : ℕ) (c : Fin k → F2Vec m) (b : Fin k → Bool),
    IsPairwiseIndependent (shiftEnc (codeEnc c) b) ∧ SupportedOn (shiftEnc (codeEnc c) b) P

/-- Every `Tulsiani '09` predicate satisfies the `BGMT '12` hypothesis. -/
theorem tulsianiHyp_imp_bgmtHyp {P : (Fin k → Bool) → Bool} (h : TulsianiHyp P) : BGMTHyp P := by
  obtain ⟨m, c, b, hpi, hs⟩ := h
  let e := (Fintype.equivFin (F2Vec m)).symm
  exact ⟨Fintype.card (F2Vec m), shiftEnc (codeEnc c) b ∘ e, Fintype.card_pos,
    pairwiseIndependent_comp_equiv e hpi, fun ω => hs (e ω)⟩

/-- Hadamard predicates satisfy the `Tulsiani '09` hypothesis (with zero shift). -/
theorem hadamard_tulsianiHyp (k : ℕ) : TulsianiHyp (hadamardPred k) := by
  have hz : shiftEnc (codeEnc (hadCol k)) (fun _ => false) = hadEnc k := by
    funext y i; simp [shiftEnc, hadEnc]
  refine ⟨hadDim k, hadCol k, fun _ => false, ?_, ?_⟩ <;> rw [hz]
  · exact hadamard_pairwiseIndependent k
  · exact hadEnc_supportedOn k

/-- `P_sep` satisfies the `BGMT '12` hypothesis. -/
theorem psep_bgmtHyp : BGMTHyp psep :=
  ⟨12, psepDist, by norm_num, psepDist_pairwiseIndependent_decide.1,
    psepDist_pairwiseIndependent_decide.2⟩

/-- `P_sep` fails the `Tulsiani '09` hypothesis: every coset encoding has `2^m` samples, which the
dyadic obstruction excludes. -/
theorem psep_not_tulsianiHyp : ¬ TulsianiHyp psep := by
  rintro ⟨m, c, b, hpi, hs⟩
  exact psep_no_pairwiseIndependent_pow_two (m := m) (by simp [Fintype.card_bool]) hs hpi

/-- **`BGMT '12` applies strictly more generally than `Tulsiani '09`.** -/
theorem bgmt_strictly_more_general :
    (∀ {k : ℕ} (P : (Fin k → Bool) → Bool), TulsianiHyp P → BGMTHyp P) ∧
      BGMTHyp psep ∧ ¬ TulsianiHyp psep :=
  ⟨fun _ h => tulsianiHyp_imp_bgmtHyp h, psep_bgmtHyp, psep_not_tulsianiHyp⟩

end Hypotheses

/-! ## Section 5: External `Ω(n)`-Round Gap Statements and Their Consequences -/

section Statements

variable {k : ℕ}

/-- **Schoenebeck '08 / Tulsiani '09 statement for `P`:** for every `ε > 0` there are arbitrarily
large instances of `P` with Lasserre value `1` at degree `n / γ` and true value at most
`|P| / 2^k + ε`. -/
def Tulsiani09Statement (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ γ : ℕ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n,
    0 < I.cons.length ∧ LasserreValueOne (n / γ) P I ∧ OptAtMost P I (predDensity P + ε)

/-- **`BGMT '12` statement for `P` (Sherali–Adams half):** for every `ε > 0` there are arbitrarily
large instances with injective scopes, Sherali–Adams value `1` at degree `n / γ`, and true value at
most `|P| / 2^k + ε`. The basic SDP half is `bgmt_basic_sdp_value_one`. -/
def BGMT12Statement (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ γ : ℕ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n,
    0 < I.cons.length ∧ (∀ C ∈ I.cons, Function.Injective C.scope) ∧
      SAValueOne (n / γ) P I ∧ OptAtMost P I (predDensity P + ε)

/-- **Lasserre degree gap:** under `Tulsiani09Statement`, arbitrarily large instances of value at
most `|P| / 2^k + ε` have no `SoS` refutation of degree `≤ n / γ`, nor any `SA` refutation of
degree `≤ n / (2γ)`. -/
theorem tulsiani09_sos_degree_gap {P : (Fin k → Bool) → Bool} (hT : Tulsiani09Statement P)
    (ε : ℚ) (hε : 0 < ε) : ∃ γ : ℕ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n,
      OptAtMost P I (predDensity P + ε) ∧
      (∀ π : SoSProof (cspCNF P I), n / γ < π.degree) ∧
      (∀ π : SAProof (cspCNF P I), n / γ / 2 < π.degree) := by
  obtain ⟨γ, hγ, hN⟩ := hT ε hε
  refine ⟨γ, hγ, fun N => ?_⟩
  obtain ⟨n, hn, I, _, hL, hopt⟩ := hN N
  exact ⟨n, hn, I, hopt, lasserreValueOne_blocks_sos hL,
    saValueOne_blocks_sa (lasserreValueOne_to_saValueOne hL (Nat.mul_div_le _ 2))⟩

/-- **Mixed `SA + SDP` gap:** under `BGMT12Statement` and the `BGMT '12` hypothesis, arbitrarily
large instances of value at most `|P| / 2^k + ε` have no `SA` refutation of degree `≤ n / γ` and
carry a value-`1` basic SDP solution. -/
theorem bgmt12_sa_sdp_gap {P : (Fin k → Bool) → Bool} (hB : BGMT12Statement P)
    (hyp : BGMTHyp P) (hk : 2 ≤ k) (ε : ℚ) (hε : 0 < ε) :
    ∃ γ : ℕ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n,
      OptAtMost P I (predDensity P + ε) ∧
      (∀ π : SAProof (cspCNF P I), n / γ < π.degree) ∧
      ∃ (M : ℕ) (enc : Fin M → Fin k → Bool),
        BasicSDPSolution P I (Fin M) (localSampler enc) (n + 1) (sdpVec n) (sdpUnit n) := by
  obtain ⟨M, enc, _, hpi, hsupp⟩ := hyp
  obtain ⟨γ, hγ, hN⟩ := hB ε hε
  refine ⟨γ, hγ, fun N => ?_⟩
  obtain ⟨n, hn, I, _, hs, hSA, hopt⟩ := hN N
  exact ⟨n, hn, I, hopt, saValueOne_blocks_sa hSA, M, enc,
    bgmt_basic_sdp_value_one hpi hk hsupp I hs⟩

end Statements

/-! ## Section 6: Scope Guard: Integrality Gaps Sit Below Gaussian Elimination -/

section ScopeGuard

variable {k n : ℕ}

/-- For linear predicates, CNF unsatisfiability coincides with failure of Gaussian elimination. -/
theorem cspCNF_unsat_iff_exactSat_false (rows : List (LinLit k)) (I : BInstance k n) :
    CNF.Unsatisfiable (cspCNF (linPred rows) I) ↔ exactSatDecide rows I = false := by
  rw [CNF.Unsatisfiable, Bool.eq_false_iff, Ne, exactSatDecide_iff]
  constructor
  · rintro h ⟨a, ha⟩
    have := (cspCNF_eval_iff _ I a).mpr ha
    rw [h a] at this
    exact Bool.noConfusion this
  · intro h a
    rw [Bool.eq_false_iff]
    intro ha
    exact h ⟨a, (cspCNF_eval_iff _ I a).mp ha⟩

/-- **Scope guard for linear predicates:** a degree-`D` Lasserre certificate on an unsatisfiable
pure linear instance blocks all `SoS` refutations of degree `≤ D`, while Gaussian elimination
(`rrefBuild`) refutes the same instance exactly. Lasserre and `SA` gaps are therefore statements
about those proof systems, strictly below `𝔽₂` linear algebra. -/
theorem linear_gap_vs_gaussian_elimination {D : ℕ} (rows : List (LinLit k)) (I : BInstance k n)
    (hL : LasserreValueOne D (linPred rows) I) (hunsat : CNF.Unsatisfiable (cspCNF (linPred rows) I)) :
    (∀ π : SoSProof (cspCNF (linPred rows) I), D < π.degree) ∧
      exactSatDecide rows I = false ∧
      rrefBuild (List.finRange n) (linSystem rows I) = none := by
  have hx := (cspCNF_unsat_iff_exactSat_false rows I).mp hunsat
  refine ⟨lasserreValueOne_blocks_sos hL, hx, ?_⟩
  unfold exactSatDecide at hx
  cases hB : rrefBuild (List.finRange n) (linSystem rows I) with
  | none => rfl
  | some B => rw [hB] at hx; exact Bool.noConfusion hx

/-- The `k = 3` Hadamard code (bit encoding) is supported on the even-parity predicate. -/
theorem hadEncBits_evenParity3_decide : SupportedOn (hadEncBits 2 3) (linPred evenParity3) := by
  decide

/-- **Concrete contrast:** the contradictory `3-XOR` instance has a value-`1` basic SDP solution
(from the pairwise-independent Hadamard code) yet Gaussian elimination refutes it. -/
theorem contradictory3_sdp_vs_rref :
    BasicSDPSolution (linPred evenParity3) contradictory3 (Fin (2 ^ 2))
        (localSampler (hadEncBits 2 3)) 4 (sdpVec 3) (sdpUnit 3) ∧
      exactSatDecide evenParity3 contradictory3 = false :=
  ⟨bgmt_basic_sdp_value_one hadamard_table_decide.1 (by norm_num) hadEncBits_evenParity3_decide
      contradictory3 (fun C hC => by
        simp only [contradictory3, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl <;> exact Function.injective_id),
    contradictory3_unsat_decide⟩

end ScopeGuard

end PNP.Tulsiani09LasserreAndBGMT12GapCore
