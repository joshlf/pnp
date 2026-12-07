/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KR65PrimeDecompositionTheorem
import PNP.FiniteAutomata
import PNP.AC0ParityLowerBound
import PNP.BT88AperiodicMonoidAC0Equiv
import PNP.BT88SolvableMonoidACC0Equiv
import PNP.WilliamsACC0Bridge
import PNP.GrandBarrierSynthesis

/-!
# Prime Decomposition of Finite Semigroups and Machines (Krohn–Rhodes 1965 Atlas)

Capstone synthesis for Kenneth Krohn and John Rhodes (*"Algebraic theory of machines. I. Prime
decomposition theorem for finite semigroups and machines"*, *Trans. Amer. Math. Soc.*
116:450–464, 1965, `doi:10.1090/s0002-9947-1965-0188316-1`), bridging the transformation-monoid
and finite-state-machine prime decomposition theory across five live repository modules:

1. **`PNP.FiniteAutomata` Bridge (`bridge_finite_automata_kr65`):**
   Embeds arbitrary Mathlib DFAs (`DFA Alph Q`) into `KRMach Q Alph`, giving every finite DFA a
   Krohn–Rhodes prime cascade decomposition (`kr65_dfa_prime_decomposition`). Further proves that
   every compiled suffix-matching DFA `FiniteAutomata.wordDFA word`, every finite-list union DFA
   `FiniteAutomata.compile words`, and the concrete finite-diagonal automaton
   `FiniteAutomata.diagonalDFA run p` have aperiodic transition monoids and therefore divide
   pure `U₂`-cascades (`compile_aperiodic_u2_cascade`, `diagonalDFA_aperiodic_u2_cascade`).
2. **`PNP.AC0ParityLowerBound` Bridge (`bridge_ac0_parity_kr65`):**
   Proves `parityMach.run false x = parityWord x` for every Boolean word `x`, directly pairing
   the algebraic obstruction (`ℤ/2ℤ` divides `parityMach.transMonoid`, preventing any pure
   `U₂`-cascade covering) with the unconditional circuit lower bound `PARITY ∉ AC⁰`
   (`parity_not_in_AC0`).
3. **`PNP.BT88AperiodicMonoidAC0Equiv` & `PNP.BT88SolvableMonoidACC0Equiv` Bridge
   (`bridge_bt88_aperiodic_and_solvable_kr65`):**
   Establishes exact semantic equivalences between `BT88AperiodicMonoidAC0Equiv.AperiodicMonoid M`
   and `IsAperiodic (rightRegular M)` (`bt88_aperiodic_iff_kr65_aperiodic`), and between
   `BT88SolvableMonoidACC0Equiv.SolvableMonoid M` and `AllGroupsSolvable (rightRegular M)`
   (`bt88_solvable_iff_kr65_solvable`). Composing with Barrington & Thérien (*J. ACM*
   35(4):941–952, 1988, `doi:10.1145/48014.63138`) yields exact cascade characterizations of
   `AC⁰` (`ac0_iff_kr65_u2_cascade_monoid`) and `ACC⁰`
   (`acc0_iff_kr65_u2_cyclic_prime_cascade_monoid`), alongside the non-solvable `A₅` separation
   (`kr65_a5_not_divides_solvable_cascade` vs. `nc1_equiv_polyMonoid_a5`).
4. **`PNP.WilliamsACC0Bridge` Bridge (`bridge_williams_acc0_frontier_kr65`):**
   Connects the Krohn–Rhodes solvable-cascade (`U₂ + ℤ/pℤ`) vs. non-solvable (`A₅`) algebraic
   boundary to `ac0ToACC0_spec` (`AC⁰ ⊆ ACC⁰`) and the `SYM⁺` degree-monomial barrier
   (`symPlus_degree_monomial_barrier`) on Williams's `ACC⁰` circuit-SAT lower-bound frontier.
5. **`PNP.GrandBarrierSynthesis` Bridge (`krohn_rhodes_1965_grand_atlas_synthesis`):**
   Unites the Krohn–Rhodes Prime Decomposition Theorem, concrete DFA/parity/reset/`S₃`/`A₅`
   witnesses, the algebraic circuit hierarchy `AC⁰ ⊊ ACC⁰ ⊆ NC¹`, and the four-barrier
   complexity synthesis (`four_barrier_and_escape_route_synthesis`).

## Contextual Prior Art & Honest Scope Notes

- **Repository & Literature Context:** Within this repository, `PNP/BT88AperiodicMonoidAC0Equiv.lean`
  and `PNP/BT88SolvableMonoidACC0Equiv.lean` use an internal monoid-level cascade (`KRCascade`)
  built from reset and permutation-group layers to compile word problems into `AC⁰` and `ACC⁰`.
  This four-module development gives a self-contained transformation-semigroup and finite-machine
  formalization of Krohn–Rhodes (1965) down to `U₂` and finite simple group divisors, with
  explicit Kaloujnine–Krasner composition series, Zeiger permutation-reset covers, left-ideal
  splitting, simple-group primality in cascades, and concrete kernel-verified witnesses. In
  computational semigroup theory, holonomy decomposition algorithms inspired by Zeiger and
  Eilenberg are also implemented in GAP/SgpDec (Egri-Nagy, Nehaniv, and Mitchell).
- **Group-Complexity Optimality & Decidability:** The decomposition proved here establishes
  existence of a finite prime cascade over `U₂` and simple group divisors of `T`, with exact
  necessary-and-sufficient characterizations for aperiodic (`U₂`-only) and solvable
  (`U₂ + ℤ/pℤ`) monoids. Minimizing the number of group layers in a cascade (the Krohn–Rhodes
  group complexity `c(S)`) and the decidability of computing `c(S)` for general finite semigroups
  (related to Rhodes's Type-II conjecture and pointlike sets) are deeper open-ended topics beyond
  the existence and primality theorems formalized here.
-/

namespace PNP.PrimeDecompositionKrohnRhodes65Atlas

open PNP.KR65TransformationSemigroupCore
open PNP.KR65ZeigerHolonomyDecompCore
open PNP.KR65PrimeDecompositionTheorem
open PNP.FiniteAutomata (WordState wordStep wordDFA erase erase_step ListState compile
  diagonalDFA diagonalDFA_accepts)
open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound (AC0Circuit parityWord parity_not_in_AC0 sumChoose)
open PNP.BT88MonoidProgramCore (PolyMonoidComputes DividesMonoid MonoidDiv)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid InPureAC0 bt88_ac0_aperiodic_equiv)
open PNP.BT88SolvableMonoidACC0Equiv (SolvableMonoid solvable_iff_no_nonsolvable_group_divides
  bt88_acc0_solvable_equiv A5 nc1_equiv_polyMonoid_a5)
open PNP.AllenderKouckyTC0Amplification (InACC0)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.WilliamsPolynomialMethod (popcount wordToMask)
open PNP.WilliamsACC0Bridge (ac0ToACC0 ac0ToACC0_spec symPlus_degree_monomial_barrier
  majMajParity IntPTF SymPlusCircuit symPlusSatTime expWeightSymPlus)
open PNP.GrandBarrierSynthesis (four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (DFA Prime & `U₂`-Cascade Decomposition) -/

/-- Converts any Mathlib deterministic finite automaton `D : DFA Alph Q` into a `KRMach Q Alph`
preserving single-symbol transitions. -/
def dfaToKRMach {Alph Q : Type} (D : DFA Alph Q) : KRMach Q Alph where
  step := D.step

/-- Running `dfaToKRMach D` on a word `w` from state `q` coincides with `DFA.evalFrom`. -/
theorem dfaToKRMach_run_eq_evalFrom {Alph Q : Type} (D : DFA Alph Q) (q : Q) (w : List Alph) :
    (dfaToKRMach D).run q w = D.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
      exact ih (D.step q a)

/-- **DFA Prime Decomposition (`kr65_dfa_prime_decomposition`):** Every deterministic finite
automaton on a finite state space has its transition monoid dividing a finite cascade of `U₂`
and finite simple groups dividing its transition monoid. -/
theorem kr65_dfa_prime_decomposition {Alph Q : Type} [Fintype Q] (D : DFA Alph Q) :
    ∃ L : List PrimeComp,
      Divides (dfaToKRMach D).transMonoid (cascadeOfList L) ∧
      (∀ c ∈ L, PrimeComp.ValidForTM (dfaToKRMach D).transMonoid c) ∧
      (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
        GroupDivides G (dfaToKRMach D).transMonoid → ∃ c ∈ L, GroupDivides G c.toTM) :=
  kr65_machine_prime_decomposition (dfaToKRMach D)

/-- Length measure on `WordState word`: `0` on the rejecting sink `none`, and `xs.length + 1`
on `some ⟨xs, _⟩`. -/
def wordStateRank {Alph : Type} {word : List Alph} : WordState word → Nat
  | none => 0
  | some ⟨xs, _⟩ => xs.length + 1

/-- Every single-letter transition of `wordDFA word` strictly decreases `wordStateRank` on any
non-sink state and fixes the sink `none`. -/
theorem wordStep_rank_lt {Alph : Type} [DecidableEq Alph] (word : List Alph)
    (s : WordState word) (a : Alph) :
    (wordStep word s a = none) ∨ wordStateRank (wordStep word s a) < wordStateRank s := by
  cases s with
  | none => exact Or.inl rfl
  | some s =>
      obtain ⟨xs, hx⟩ := s
      cases xs with
      | nil => exact Or.inl rfl
      | cons b bs =>
          dsimp only [wordStep]
          by_cases h : a = b
          · right
            simp only [h, ↓reduceIte, wordStateRank, List.length_cons]
            omega
          · left
            simp only [h, ↓reduceIte]

/-- For every `s : WordState word`, `wordStateRank s ≤ word.length + 1`. -/
theorem wordStateRank_le {Alph : Type} {word : List Alph} (s : WordState word) :
    wordStateRank s ≤ word.length + 1 := by
  cases s with
  | none => exact Nat.zero_le _
  | some s =>
      obtain ⟨xs, hx⟩ := s
      exact Nat.succ_le_succ (List.IsSuffix.length_le hx)

/-- Every non-identity element in `(dfaToKRMach (wordDFA word)).transMonoid` strictly decreases
`wordStateRank` on every non-sink state, or lands in the sink `none`. -/
theorem wordDFA_nonId_rank_lt {Alph : Type} [DecidableEq Alph] (word : List Alph) :
    ∀ m ∈ (dfaToKRMach (wordDFA word)).transMonoid.carrier,
      m = 1 ∨ ∀ s : WordState word,
        m.toFun s = none ∨ wordStateRank (m.toFun s) < wordStateRank s := by
  let S : Submonoid (TransMap (WordState word)) :=
    { carrier := { m | m = 1 ∨ ∀ s : WordState word,
        m.toFun s = none ∨ wordStateRank (m.toFun s) < wordStateRank s }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro f g (rfl | hf) (rfl | hg)
        · exact Or.inl (one_mul 1)
        · rw [one_mul]; exact Or.inr hg
        · rw [mul_one]; exact Or.inr hf
        · right
          intro s
          rcases hf s with hfn | hflt
          · left
            change g.toFun (f.toFun s) = none
            rw [hfn]
            rcases hg none with hgn | hglt
            · exact hgn
            · exact False.elim (Nat.not_lt_zero _ hglt)
          · rcases hg (f.toFun s) with hgn | hglt
            · exact Or.inl hgn
            · exact Or.inr (lt_trans hglt hflt) }
  have hle : (dfaToKRMach (wordDFA word)).transMonoid.carrier ≤ S := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a, rfl⟩
    right
    exact fun s => wordStep_rank_lt word s a
  exact fun m hm => hle hm

/-- Every non-identity element in `wordDFA word`'s transition monoid reaches the sink `none` in
at most `word.length + 1` steps, proving `wordDFA word` is aperiodic. -/
theorem wordDFA_isAperiodic {Alph : Type} [DecidableEq Alph] (word : List Alph) :
    IsAperiodic (dfaToKRMach (wordDFA word)).transMonoid := by
  rw [isAperiodic_iff_exists_pow_eq_succ]
  refine ⟨word.length + 1, fun ⟨m, hm⟩ => ?_⟩
  rcases wordDFA_nonId_rank_lt word m hm with rfl | hdec
  · apply Subtype.ext; simp
  · have hstep : ∀ (k : Nat) (s : WordState word),
        (m ^ k).toFun s = none ∨ wordStateRank ((m ^ k).toFun s) + k ≤ wordStateRank s := by
      intro k
      induction k with
      | zero => intro s; right; simp
      | succ k ih =>
          intro s
          rw [pow_succ]
          change m.toFun ((m ^ k).toFun s) = none ∨
            wordStateRank (m.toFun ((m ^ k).toFun s)) + (k + 1) ≤ wordStateRank s
          rcases ih s with hnone | hle
          · left
            rw [hnone]
            rcases hdec none with hmn | hmlt
            · exact hmn
            · exact False.elim (Nat.not_lt_zero _ hmlt)
          · rcases hdec ((m ^ k).toFun s) with hmn | hmlt
            · exact Or.inl hmn
            · right; omega
    have hnone_all : ∀ s : WordState word, (m ^ (word.length + 1)).toFun s = none := by
      intro s
      rcases hstep (word.length + 1) s with hnone | hle
      · exact hnone
      · have hbound := wordStateRank_le s
        have hpos : wordStateRank ((m ^ (word.length + 1)).toFun s) = 0 := by omega
        cases hval : (m ^ (word.length + 1)).toFun s with
        | none => rfl
        | some s' =>
            obtain ⟨xs, _⟩ := s'
            rw [hval] at hpos
            simp [wordStateRank] at hpos
    have hm_none : m.toFun none = none := by
      rcases hdec none with hmn | hmlt
      · exact hmn
      · exact False.elim (Nat.not_lt_zero _ hmlt)
    apply Subtype.ext
    apply TransMap.ext
    funext s
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, pow_succ]
    change m.toFun ((m ^ (word.length + 1)).toFun s) = (m ^ (word.length + 1)).toFun s
    rw [hnone_all s, hm_none]

/-- **Single-Word DFA `U₂`-Cascade Decomposition (`wordDFA_aperiodic_u2_cascade`):**
Every single-word suffix DFA `FiniteAutomata.wordDFA word` is aperiodic and divides a pure
`U₂`-cascade by Krohn–Rhodes. -/
theorem wordDFA_aperiodic_u2_cascade {Alph : Type} [DecidableEq Alph] (word : List Alph) :
    IsAperiodic (dfaToKRMach (wordDFA word)).transMonoid ∧
      HasPrimeDecomp (dfaToKRMach (wordDFA word)).transMonoid PrimeComp.IsU2Only := by
  have hap := wordDFA_isAperiodic word
  exact ⟨hap, (kr65_aperiodic_iff_u2_cascade _).mp hap⟩

/-- The direct-product DFA `D₁.union D₂` has its transition monoid dividing
`Cascade (dfaToKRMach D₁).transMonoid (dfaToKRMach D₂).transMonoid`. -/
theorem dfa_union_divides_cascade {Alph Q₁ Q₂ : Type} (D₁ : DFA Alph Q₁) (D₂ : DFA Alph Q₂) :
    Divides (dfaToKRMach (D₁.union D₂)).transMonoid
      (Cascade (dfaToKRMach D₁).transMonoid (dfaToKRMach D₂).transMonoid) := by
  apply Divides.of_le
  apply Submonoid.closure_le.mpr
  rintro _ ⟨a, rfl⟩
  refine ⟨(dfaToKRMach D₁).stepMap a, Submonoid.subset_closure ⟨a, rfl⟩,
    fun _ => ⟨(dfaToKRMach D₂).stepMap a, Submonoid.subset_closure ⟨a, rfl⟩⟩, ?_⟩
  ext ⟨q₁, q₂⟩ <;> rfl

/-- **Finite-List Compiled DFA `U₂`-Cascade Decomposition (`compile_aperiodic_u2_cascade`):**
Every finite-list union DFA `FiniteAutomata.compile words` is aperiodic and divides a pure
`U₂`-cascade. -/
theorem compile_aperiodic_u2_cascade {Alph : Type} [DecidableEq Alph]
    (words : List (List Alph)) :
    IsAperiodic (dfaToKRMach (compile words)).transMonoid ∧
      HasPrimeDecomp (dfaToKRMach (compile words)).transMonoid PrimeComp.IsU2Only := by
  have hdecomp : HasPrimeDecomp (dfaToKRMach (compile words)).transMonoid PrimeComp.IsU2Only := by
    induction words with
    | nil =>
        have : Subsingleton (ListState ([] : List (List Alph))) :=
          inferInstanceAs (Subsingleton Unit)
        exact HasPrimeDecomp.of_subsingleton _ _
    | cons w ws ih =>
        have hw := (wordDFA_aperiodic_u2_cascade w).2
        exact (HasPrimeDecomp.cascade hw ih).of_divides
          (dfa_union_divides_cascade (wordDFA w) (compile ws))
  exact ⟨(kr65_aperiodic_iff_u2_cascade _).mpr hdecomp, hdecomp⟩

/-- **Bridge 1 (`bridge_finite_automata_kr65`):** Connects `PNP.FiniteAutomata` directly to
Krohn–Rhodes: every finite DFA admits a prime decomposition, and the concrete finite-diagonal
automaton `FiniteAutomata.diagonalDFA run p` is aperiodic and divides a pure `U₂`-cascade. -/
theorem bridge_finite_automata_kr65 (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    IsAperiodic (dfaToKRMach (diagonalDFA run p)).transMonoid ∧
      HasPrimeDecomp (dfaToKRMach (diagonalDFA run p)).transMonoid PrimeComp.IsU2Only ∧
      (∀ input : List Bool,
        input ∈ (diagonalDFA run p).accepts ↔ PNP.FiniteDiagonal.language run p input = true) := by
  have h := compile_aperiodic_u2_cascade ((PNP.FiniteDiagonal.support run p).map
    PNP.FiniteDiagonal.encode)
  exact ⟨h.1, h.2, diagonalDFA_accepts run p⟩

/-! ## Section 2: Bridge 2 — `PNP.AC0ParityLowerBound` (`ℤ/2ℤ` vs. `PARITY ∉ AC⁰`) -/

/-- Starting from state `false`, running `parityMach` on any bitstring `x : Word` computes
`AC0ParityLowerBound.parityWord x` exactly. -/
theorem parityMach_run_eq_parityWord (x : Word) :
    parityMach.run false x = parityWord x := by
  have hgen : ∀ (init : Bool) (w : Word), parityMach.run init w = w.foldl xor init := by
    intro init w
    induction w generalizing init with
    | nil => rfl
    | cons b ws ih => exact ih (xor init b)
  exact hgen false x

/-- **Bridge 2 (`bridge_ac0_parity_kr65`):** Pairs the exact operational identity
`parityMach.run false x = parityWord x` with the Krohn–Rhodes algebraic obstruction
(`ℤ/2ℤ` divides `parityMach`, preventing any pure `U₂`-cascade covering) and the unconditional
circuit lower bound `PARITY ∉ AC⁰`. -/
theorem bridge_ac0_parity_kr65 :
    (∀ x : Word, parityMach.run false x = parityWord x) ∧
    GroupDivides (Multiplicative (ZMod 2)) parityMach.transMonoid ∧
    ¬ HasPrimeDecomp parityMach.transMonoid PrimeComp.IsU2Only ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) :=
  ⟨parityMach_run_eq_parityWord,
   kr65_parity_counter_witness.2.1,
   kr65_parity_counter_witness.2.2.2,
   parity_not_in_AC0⟩

/-! ## Section 3: Bridge 3 — `BT88` Aperiodic (`AC⁰`), Solvable (`ACC⁰`), and `A₅` (`NC¹`) -/

/-- Exact semantic equivalence between `BT88AperiodicMonoidAC0Equiv.AperiodicMonoid M` and
Krohn–Rhodes aperiodicity `IsAperiodic (rightRegular M)`. -/
theorem bt88_aperiodic_iff_kr65_aperiodic (M : Type) [Monoid M] [Fintype M] :
    AperiodicMonoid M ↔ IsAperiodic (TransMonoid.rightRegular M) := by
  rw [isAperiodic_iff_exists_pow_eq_succ]
  let e := TransMonoid.rightRegularEquiv M
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun m => ?_⟩
    calc m ^ (k + 1) = e (e.symm m) ^ (k + 1) := by rw [e.apply_symm_apply]
      _ = e (e.symm m ^ (k + 1)) := (map_pow e _ _).symm
      _ = e (e.symm m ^ k) := by rw [hk]
      _ = e (e.symm m) ^ k := map_pow e _ _
      _ = m ^ k := by rw [e.apply_symm_apply]
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x => ?_⟩
    have h1 := hk (e x)
    rw [← map_pow, ← map_pow] at h1
    exact e.injective h1

/-- Exact equivalence between `BT88MonoidProgramCore.DividesMonoid G M` and `MonoidDivides G M`. -/
theorem bt88_dividesMonoid_iff_monoidDivides (G M : Type) [Monoid G] [Monoid M] :
    DividesMonoid G M ↔ MonoidDivides G M := by
  constructor
  · rintro ⟨⟨S, φ, hφ⟩⟩
    exact ⟨S, φ, hφ⟩
  · rintro ⟨S, φ, hφ⟩
    exact ⟨⟨S, φ, hφ⟩⟩

/-- Exact semantic equivalence between `BT88SolvableMonoidACC0Equiv.SolvableMonoid M` and
Krohn–Rhodes `AllGroupsSolvable (rightRegular M)`. -/
theorem bt88_solvable_iff_kr65_solvable (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    SolvableMonoid M ↔ AllGroupsSolvable (TransMonoid.rightRegular M) := by
  classical
  rw [solvable_iff_no_nonsolvable_group_divides]
  let e := TransMonoid.rightRegularEquiv M
  constructor
  · intro h G _ _ hG
    have hGM : MonoidDivides G M := hG.trans (MonoidDivides.ofMulEquiv e.symm)
    exact h G inferInstance inferInstance inferInstance
      ((bt88_dividesMonoid_iff_monoidDivides G M).mpr hGM)
  · intro h G _ _ _ hGM
    have hGM' : MonoidDivides G M := (bt88_dividesMonoid_iff_monoidDivides G M).mp hGM
    exact h G (hGM'.trans (MonoidDivides.ofMulEquiv e))

/-- **Krohn–Rhodes–Barrington–Thérien `AC⁰ = U₂`-Cascade Characterization:**
A language `L` lies in `InPureAC0` iff `L` is computed by a polynomial-length program over a
finite monoid `M` whose right-regular representation divides a pure `U₂`-cascade. -/
theorem ac0_iff_kr65_u2_cascade_monoid (L : Word → Bool) :
    InPureAC0 L ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2Only ∧
        PolyMonoidComputes M L := by
  rw [bt88_ac0_aperiodic_equiv]
  constructor
  · rintro ⟨M, _, _, _, hap, hcomp⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance,
      (kr65_aperiodic_iff_u2_cascade _).mp ((bt88_aperiodic_iff_kr65_aperiodic M).mp hap), hcomp⟩
  · rintro ⟨M, _, _, _, hu2, hcomp⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance,
      (bt88_aperiodic_iff_kr65_aperiodic M).mpr ((kr65_aperiodic_iff_u2_cascade _).mpr hu2), hcomp⟩

/-- **Krohn–Rhodes–Barrington–Thérien `ACC⁰ = (U₂ + ℤ/pℤ)`-Cascade Characterization:**
A language `L` lies in `ACC⁰` (`∃ m > 0, InACC0 m L`) iff `L` is computed by a polynomial-length
program over a finite monoid `M` whose right-regular representation divides a cascade of `U₂`
and prime-order cyclic groups `ℤ/pℤ`. -/
theorem acc0_iff_kr65_u2_cyclic_prime_cascade_monoid (L : Word → Bool) :
    (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2OrCyclicPrime ∧
        PolyMonoidComputes M L := by
  rw [bt88_acc0_solvable_equiv]
  constructor
  · rintro ⟨M, _, _, _, hsol, hcomp⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance,
      (kr65_solvable_iff_u2_and_cyclic_prime_cascade _).mp
        ((bt88_solvable_iff_kr65_solvable M).mp hsol),
      hcomp⟩
  · rintro ⟨M, _, _, _, hcyc, hcomp⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance,
      (bt88_solvable_iff_kr65_solvable M).mpr
        ((kr65_solvable_iff_u2_and_cyclic_prime_cascade _).mpr hcyc),
      hcomp⟩

/-- **Bridge 3 (`bridge_bt88_aperiodic_and_solvable_kr65`):** Unites the exact Krohn–Rhodes
cascade characterizations of `AC⁰` (`U₂`) and `ACC⁰` (`U₂ + ℤ/pℤ`) with the non-solvable `A₅`
separation (`A₅` cannot divide any solvable cascade, yet `A₅` computes all of `NC¹`). -/
theorem bridge_bt88_aperiodic_and_solvable_kr65 :
    (∀ L : Word → Bool,
      InPureAC0 L ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2Only ∧
          PolyMonoidComputes M L) ∧
    (∀ L : Word → Bool,
      (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2OrCyclicPrime ∧
          PolyMonoidComputes M L) ∧
    (∀ L : List PrimeComp, (∀ c ∈ L, PrimeComp.IsSolvablePrime c) →
      ¬ Divides A5TM (cascadeOfList L)) ∧
    (∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes A5 L) :=
  ⟨ac0_iff_kr65_u2_cascade_monoid,
   acc0_iff_kr65_u2_cyclic_prime_cascade_monoid,
   kr65_a5_not_divides_solvable_cascade,
   nc1_equiv_polyMonoid_a5⟩

/-! ## Section 4: Bridge 4 — `PNP.WilliamsACC0Bridge` (`ACC⁰` / `SYM⁺` Lower-Bound Frontier) -/

/-- **Bridge 4 (`bridge_williams_acc0_frontier_kr65`):** Connects the Krohn–Rhodes algebraic
separation between solvable (`U₂ + ℤ/pℤ`) cascades and `A₅` to the `AC⁰ ⊆ ACC⁰` embedding
(`ac0ToACC0_spec`) and the `SYM⁺` degree-monomial barrier (`symPlus_degree_monomial_barrier`)
in `PNP.WilliamsACC0Bridge`. -/
theorem bridge_williams_acc0_frontier_kr65 (n : Nat) :
    (∀ L : List PrimeComp, (∀ c ∈ L, PrimeComp.IsSolvablePrime c) →
      ¬ Divides A5TM (cascadeOfList L)) ∧
    (∀ C : AC0Circuit,
      (∀ x, (ac0ToACC0 C).eval x = C.eval x) ∧
      (C.WellFormed → (ac0ToACC0 C).WellFormed) ∧
      (ac0ToACC0 C).depth = C.depth) ∧
    ((∀ (d : Nat) (ms : List Nat), ms.Nodup → (∀ s ∈ ms, s < 2 ^ n ∧
        popcount n s ≤ d) →
      ms.length ≤ sumChoose n d ∧ ms.length ≤ 2 ^ n) ∧
      (sumChoose n n = 2 ^ n) ∧
      ((majMajParity n).level1.length ≤ n + 1 ∧
        (∀ x : Word, x.length = n → (majMajParity n).eval x = parityWord x) ∧
        (∀ P : IntPTF n, (∀ x : Word, x.length = n →
            P.evalMask (wordToMask x) = (majMajParity n).eval x) →
          n ≤ P.deg)) ∧
      (∀ (M W b : Nat), W < 2 ^ b → M * (n + b) + (M * W + 1) < 2 ^ n →
        ∃ T ∈ wordsOfLen (2 ^ n),
          ¬ ∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W ∧
            (List.range (2 ^ n)).map C.evalMask = T) ∧
      (∀ f : Nat → Bool, (expWeightSymPlus n f).deg = 1 ∧ (expWeightSymPlus n f).terms.length = n ∧
        (expWeightSymPlus n f).weightBound = 2 ^ (n - 1) ∧
        ∀ mask < 2 ^ n, (expWeightSymPlus n f).evalMask mask = f mask) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
        ¬ ((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n))) :=
  ⟨kr65_a5_not_divides_solvable_cascade,
   ac0ToACC0_spec,
   symPlus_degree_monomial_barrier n⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Krohn–Rhodes 1965 Atlas Synthesis (`krohn_rhodes_1965_grand_atlas_synthesis`):**
Capstone theorem unifying all five live bridges with the flagship Krohn–Rhodes Prime
Decomposition Theorem:
1. Full Krohn–Rhodes Prime Decomposition for every finite transformation monoid and state machine;
2. Exact cascade characterizations of `AC⁰` (`U₂`), `ACC⁰` (`U₂ + ℤ/pℤ`), and `NC¹` (`A₅`);
3. Concrete `FiniteAutomata` DFA decomposition (`diagonalDFA` is an aperiodic `U₂`-cascade) and
   the `parityMach` vs. `PARITY ∉ AC⁰` separation alongside `satCounterTM 2` and `S₃`;
4. `WilliamsACC0Bridge` `SYM⁺` degree-monomial barrier;
5. `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` connecting the algebraic
   circuit frontier to the four major `P vs NP` complexity barriers. -/
theorem krohn_rhodes_1965_grand_atlas_synthesis
    [Entailment.Consistent Peano] :
    (∀ (Q : Type) [Fintype Q] (T : TransMonoid Q),
      ∃ L : List PrimeComp,
        Divides T (cascadeOfList L) ∧
        (∀ c ∈ L, PrimeComp.ValidForTM T c) ∧
        (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
          GroupDivides G T → ∃ c ∈ L, GroupDivides G c.toTM)) ∧
    ((∀ L : Word → Bool,
        InPureAC0 L ↔
          ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
            HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2Only ∧
            PolyMonoidComputes M L) ∧
      (∀ L : Word → Bool,
        (∃ m : Nat, 0 < m ∧ InACC0 m L) ↔
          ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
            HasPrimeDecomp (TransMonoid.rightRegular M) PrimeComp.IsU2OrCyclicPrime ∧
            PolyMonoidComputes M L) ∧
      (∀ L : List PrimeComp, (∀ c ∈ L, PrimeComp.IsSolvablePrime c) →
        ¬ Divides A5TM (cascadeOfList L)) ∧
      (∀ L : Word → Bool, InNC1 L ↔ PolyMonoidComputes A5 L)) ∧
    ((∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        IsAperiodic (dfaToKRMach (diagonalDFA run p)).transMonoid ∧
        HasPrimeDecomp (dfaToKRMach (diagonalDFA run p)).transMonoid PrimeComp.IsU2Only) ∧
      (∀ x : Word, parityMach.run false x = parityWord x) ∧
      ¬ HasPrimeDecomp parityMach.transMonoid PrimeComp.IsU2Only ∧
      Divides (satCounterTM 2) (Cascade U2 U2) ∧
      Divides S3TM (Cascade (cyclicTM 2) (cyclicTM 3))) ∧
    (∀ n : Nat,
      (∀ C : AC0Circuit,
        (∀ x, (ac0ToACC0 C).eval x = C.eval x) ∧
        (C.WellFormed → (ac0ToACC0 C).WellFormed) ∧
        (ac0ToACC0 C).depth = C.depth) ∧
      (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
        ¬ ((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
            (n + 1) * (n + 1) < 2 ^ n))) ∧
    (∃ _ : True,
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hgrand := four_barrier_and_escape_route_synthesis
  refine ⟨fun _ _ T => kr65_prime_decomposition_theorem T,
    bridge_bt88_aperiodic_and_solvable_kr65,
    ⟨fun run p => ⟨(bridge_finite_automata_kr65 run p).1, (bridge_finite_automata_kr65 run p).2.1⟩,
      parityMach_run_eq_parityWord,
      kr65_parity_counter_witness.2.2.2,
      kr65_reset_counter3_witness.1,
      kr65_s3_cascade_witness⟩,
    fun n => ⟨ac0ToACC0_spec, (symPlus_degree_monomial_barrier n).2.2.2.2.2⟩,
    ⟨trivial, hgrand.2.2.1.1, hgrand.2.2.2.1⟩⟩

end PNP.PrimeDecompositionKrohnRhodes65Atlas
