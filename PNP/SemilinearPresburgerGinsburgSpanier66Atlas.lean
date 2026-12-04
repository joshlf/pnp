/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS66SemilinearAndPresburgerCore
import PNP.GS66EffectiveBooleanClosureCore
import PNP.GS66PresburgerSemilinearTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ConsFreeFirstOrderPTimeEquiv
import PNP.GrandBarrierSynthesis

/-!
# Ginsburg–Spanier (1966) Semilinear–Presburger Equivalence: Atlas

This capstone assembles the formalization of Seymour Ginsburg and Edwin H. Spanier,
*Semigroups, Presburger formulas, and languages*, Pacific Journal of Mathematics 16(2):285–296,
1966 (`doi:10.2140/pjm.1966.16.285`), developed across `PNP.GS66SemilinearAndPresburgerCore`,
`PNP.GS66EffectiveBooleanClosureCore`, and `PNP.GS66PresburgerSemilinearTheorem`, and bridges it
to five published modules of this repository:

1. **Unary DFAs and 1D ultimate periodicity vs. `ℕ^k` semilinear Boolean algebra
   (`PNP.FiniteAutomata`):** proves the live equivalence `unary_regular_iff_semilinear_1d` showing
   that a unary language `{w : List Unit | w.length ∈ S}` is regular (`Language.IsRegular`) if and
   only if `S` lifts to a 1D semilinear set, deduces that `{a^{n²}}` is non-regular
   (`unary_squares_not_regular`), pairs this with the executable finite-list DFA compiler
   `PNP.FiniteAutomata.compile`, and contrasts 1D regularity with the full `k`-dimensional
   semilinear Boolean algebra (`gs66_semilinear_boolean_algebra`).
2. **Decidable additive arithmetic `(ℕ, +)` vs. Peano arithmetic `(ℕ, +, ×)`
   (`PNP.ComputablePeanoProof`):** pairs Presburger quantifier elimination (`gs66_presburger_qe`),
   decidable semilinear equivalence (`decideSemilinearEq_iff`), and the non-semilinearity of
   `{(n, n²)}`, `{(n, 2^n)}`, and `{(a, b, a · b)}` with the repository's primitive-recursive
   proof checker `checkProofPeanoNat` / `primrecPred_proof_peano` for full `Peano` arithmetic.
3. **Quantifier alternation and alternating time/space complexity
   (`PNP.CKSAPTimeEqPSPACETheorem`):** connects the quantifier-alternation collapse of Presburger
   arithmetic (`gs66_presburger_qe`, reducing arbitrary `∃`/`∀` alternation to quantifier-free
   atoms over `(ℕ, +, ≤, ∣)`) with Chandra–Kozen–Stockmeyer's bounded-alternation quantifier-block
   machine `sigmaATM` / `sigma_in_dspace` and `APTIME ⊆ PSPACE` path-replay evaluation
   (`aptime_subset_pspace_eval`).
4. **First-order definability alongside descriptive/first-order complexity classes
   (`PNP.ConsFreeFirstOrderPTimeEquiv`):** places first-order Presburger definability
   (`IsSemilinear ↔ IsPresburgerDefinable`) alongside Jones's characterization of polynomial time
   by first-order `CONS`-free programs (`consFreeFO_iff_inBM_P`,
   `consFreeFO_iff_secondOrderInBM_P`).
5. **Master barrier synthesis (`PNP.GrandBarrierSynthesis`):** bundles Ginsburg–Spanier's
   characterization, effective Boolean closure, decidability, non-semilinear separations, concrete
   witnesses, and all five live bridges alongside the repository's unconditional separations and
   four-barrier synthesis (`ginsburg_spanier66_atlas`,
   `ginsburg_spanier66_grand_barrier_companion`).

## Prior Art and Honest Scope Notes

* **Companion theorem (Parikh 1966):** Rohit J. Parikh, *On Context-Free Languages*, Journal of
  the ACM 13(4):570–581, 1966 (`doi:10.1145/321356.321364`), proves the companion theorem that
  the Parikh image (letter-count vector set) of every context-free language is semilinear. Combined
  with Ginsburg and Spanier (1966), the commutative images of context-free languages coincide
  precisely with the Presburger-definable subsets of `ℕ^k`.
* **Prior formalizations:** Mathlib already includes an abstract mechanization of Presburger
  definability and semilinear sets (`Mathlib.ModelTheory.Arithmetic.Presburger.Definability` and
  `Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear`, Dexin Zhang, 2025). Here we build a
  standalone concrete list-based representation (`GSLinearSet`, `GSSemilinearSet`), an executable
  Cooper-style quantifier-elimination procedure (`gsQE`, `gsDecide`), and a direct Hilbert-basis
  proof of atom and intersection semilinearity, while also proving exact equivalence with Mathlib's
  `IsSemilinearSet` (`isSemilinear_iff_isSemilinearSet`).
* **Constructivity vs. classical Dickson finiteness:** `gsQE` and `gsDecide` (and hence the
  Boolean decision procedures `decideSemilinearEq`, `decideSemilinearSubset`,
  `decideSemilinearEmpty`, `decideSemilinearMem`) are executable functions without classical choice.
  By contrast, the finiteness of minimal elements and Hilbert bases (`minimalElements_finite`,
  `subtractive_submonoid_fg`, `solutions_eq_minimal_add_kernel`) proceeds via Dickson's lemma
  (`Pi.wellQuasiOrderedLE` / `wellQuasiOrdered_le`) and therefore depends on `Classical.choice`:
  it establishes existence of a finite semilinear representation without extracting explicit degree
  or norm bounds on the Hilbert basis (in contrast with effective explicit-bound analyses in the
  tradition of von zur Gathen–Sieveking 1978, Berman 1980, and Pottier 1991).
* **Open separations:** No open complexity-class separations (such as `P ≠ NP` or `P ≠ PSPACE`)
  are claimed or assumed.
-/

namespace PNP.SemilinearPresburgerGinsburgSpanier66Atlas

open scoped Pointwise
open PNP.GS66SemilinearAndPresburgerCore
open PNP.GS66EffectiveBooleanClosureCore
open PNP.GS66PresburgerSemilinearTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem (APTIME)

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Unary Regular = 1D Semilinear vs. `ℕ^k`) -/

/-- The unary language over `Unit` whose word lengths belong to `S ⊆ ℕ`. -/
def unaryLanguage (S : Set ℕ) : Language Unit := {w | w.length ∈ S}

/-- Any word over the singleton alphabet `Unit` is uniquely determined by its length. -/
theorem unary_word_eq_replicate (w : List Unit) : w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    cases a
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-- Iterating a unary DFA transition `n` steps from a state `q` equals evaluating on
`List.replicate n ()`. -/
theorem dfa_evalFrom_replicate {Q : Type*} (M : DFA Unit Q) (q : Q) (n : ℕ) :
    M.evalFrom q (List.replicate n ()) = (fun s => M.step s ())^[n] q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, Function.iterate_succ_apply, ih]

/-- **Unary DFA implies 1D ultimate periodicity:** by the pigeonhole principle on the finite state
space of a unary DFA, its accepted length set is ultimately periodic. -/
theorem unary_dfa_ultimately_periodic {Q : Type*} [Fintype Q] (M : DFA Unit Q) :
    ∃ N : ℕ, ∃ p > 0, ∀ n ≥ N,
      List.replicate n () ∈ M.accepts ↔ List.replicate (n + p) () ∈ M.accepts := by
  let f : ℕ → Q := fun n => (fun s => M.step s ())^[n] M.start
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hlt : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  obtain ⟨N, j, hNj, hEq⟩ := hlt
  let p := j - N
  have hp : 0 < p := by omega
  have hNp : N + p = j := by omega
  have hstep : ∀ d : ℕ, f (N + d) = f (N + d + p) := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero]
      rw [hNp]
      exact hEq
    | succ d ih =>
      have h1 : N + (d + 1) = (N + d) + 1 := by omega
      have h2 : N + d + 1 + p = (N + d + p) + 1 := by omega
      rw [h1, h2]
      change (fun s => M.step s ())^[N + d + 1] M.start =
        (fun s => M.step s ())^[N + d + p + 1] M.start
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun s => M.step s ()) ih
  refine ⟨N, p, hp, fun n hn => ?_⟩
  have hEval : M.eval (List.replicate n ()) = M.eval (List.replicate (n + p) ()) := by
    change M.evalFrom M.start (List.replicate n ()) = M.evalFrom M.start (List.replicate (n + p) ())
    rw [dfa_evalFrom_replicate, dfa_evalFrom_replicate]
    have hnd : n = N + (n - N) := by omega
    conv_lhs => rw [hnd]
    conv_rhs => rw [hnd]
    exact hstep (n - N)
  change M.eval (List.replicate n ()) ∈ M.accept ↔ M.eval (List.replicate (n + p) ()) ∈ M.accept
  rw [hEval]

/-- Concrete finite-state **lasso DFA** on `Fin (N + p)` recognizing an ultimately periodic unary
set with threshold `N` and period `p > 0`: states `0, …, N-1` form the stem and `N, …, N+p-1` form
the `p`-cycle. -/
def lassoDFA (N p : ℕ) (hp : 0 < p) (S : Set ℕ) : DFA Unit (Fin (N + p)) where
  step q _ :=
    if h : q.val + 1 < N + p then ⟨q.val + 1, h⟩ else ⟨N, by omega⟩
  start := ⟨0, by omega⟩
  accept := {q | q.val ∈ S}

/-- Exact state reached by `lassoDFA N p hp S` after `n` steps: `n` if `n < N`, and
`N + (n - N) % p` if `n ≥ N`. -/
theorem lassoDFA_eval_val (N p : ℕ) (hp : 0 < p) (S : Set ℕ) (n : ℕ) :
    ((lassoDFA N p hp S).eval (List.replicate n ())).val =
      if n < N then n else N + (n - N) % p := by
  change ((lassoDFA N p hp S).evalFrom (lassoDFA N p hp S).start (List.replicate n ())).val = _
  rw [dfa_evalFrom_replicate]
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, lassoDFA]
    split_ifs
    · rfl
    · simp only [Nat.zero_sub, Nat.zero_mod, add_zero]
      omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set q := (fun s => (lassoDFA N p hp S).step s ())^[n] (lassoDFA N p hp S).start
    have hstepVal : ((lassoDFA N p hp S).step q ()).val =
        if q.val + 1 < N + p then q.val + 1 else N := by
      dsimp only [lassoDFA]
      split_ifs <;> rfl
    rw [hstepVal]
    by_cases hlt : n < N
    · have hq : q.val = n := by simpa [hlt] using ih
      rw [hq]
      split_ifs with h1 h2 h2
      · rfl
      · have heq : n + 1 = N := by omega
        simp [heq]
      · omega
      · omega
    · have hq : q.val = N + (n - N) % p := by simpa [hlt] using ih
      rw [hq]
      have hlt' : ¬ n + 1 < N := by omega
      have hsub : n + 1 - N = (n - N) + 1 := by omega
      have hmodlt : (n - N) % p < p := Nat.mod_lt _ hp
      split_ifs with h1
      · rw [hsub]
        have hwrap : (n - N) % p + 1 < p := by omega
        have hdiv := Nat.div_add_mod (n - N) p
        have hmul : (n - N) + 1 = p * ((n - N) / p) + ((n - N) % p + 1) := by omega
        have hmod : ((n - N) + 1) % p = (n - N) % p + 1 := by
          rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        omega
      · rw [hsub]
        have hdiv := Nat.div_add_mod (n - N) p
        have heq : (n - N) + 1 = p * ((n - N) / p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hmod : ((n - N) + 1) % p = 0 := by rw [heq, Nat.mul_mod_right]
        omega

/-- **Ultimately periodic unary sets are accepted by `lassoDFA`.** -/
theorem lassoDFA_accepts (N p : ℕ) (hp : 0 < p) (S : Set ℕ)
    (hper : ∀ n ≥ N, n ∈ S ↔ n + p ∈ S) (w : List Unit) :
    w ∈ (lassoDFA N p hp S).accepts ↔ w.length ∈ S := by
  have hshift : ∀ k m : ℕ, m ≥ N → (m ∈ S ↔ m + k * p ∈ S) := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have h1 := ih m hm
      have h2 := hper (m + k * p) (by omega)
      have heq : m + (k + 1) * p = m + k * p + p := by ring
      rw [heq]
      exact h1.trans h2
  conv_lhs => rw [unary_word_eq_replicate w]
  change ((lassoDFA N p hp S).eval (List.replicate w.length ())).val ∈ S ↔ w.length ∈ S
  rw [lassoDFA_eval_val]
  split_ifs with hlt
  · exact Iff.rfl
  · have hge : N ≤ w.length := by omega
    have hdiv : N + (w.length - N) % p + ((w.length - N) / p) * p = w.length := by
      have := Nat.mod_add_div' (w.length - N) p
      omega
    have hiff := hshift ((w.length - N) / p) (N + (w.length - N) % p) (by omega)
    rw [hdiv] at hiff
    exact hiff

/-- **Live Bridge 1a (`unary_regular_iff_semilinear_1d`):** a unary language over `Unit` is regular
(`Language.IsRegular`) if and only if its length set lifts to a 1D semilinear subset of `ℕ¹`. -/
theorem unary_regular_iff_semilinear_1d (S : Set ℕ) :
    Language.IsRegular (unaryLanguage S) ↔ IsSemilinear (lift1D S) := by
  rw [isSemilinear_1d_iff_ultimately_periodic]
  constructor
  · rintro ⟨Q, hfin, M, hM⟩
    obtain ⟨N, p, hp, hper⟩ := unary_dfa_ultimately_periodic M
    refine ⟨N, p, hp, fun n hn => ?_⟩
    have h1 : n ∈ S ↔ List.replicate n () ∈ M.accepts := by
      rw [hM]
      change n ∈ S ↔ (List.replicate n ()).length ∈ S
      rw [List.length_replicate]
    have h2 : n + p ∈ S ↔ List.replicate (n + p) () ∈ M.accepts := by
      rw [hM]
      change n + p ∈ S ↔ (List.replicate (n + p) ()).length ∈ S
      rw [List.length_replicate]
    exact h1.trans ((hper n hn).trans h2.symm)
  · rintro ⟨N, p, hp, hper⟩
    refine ⟨Fin (N + p), inferInstance, lassoDFA N p hp S, ?_⟩
    ext w
    exact lassoDFA_accepts N p hp S hper w

/-- **Non-regularity of unary squares:** `{a^{n²} | n ∈ ℕ}` is not regular, directly via
`unary_regular_iff_semilinear_1d` and `squares1D_not_semilinear`. -/
theorem unary_squares_not_regular : ¬ Language.IsRegular (unaryLanguage squares1D) := fun h =>
  squares1D_not_semilinear ((unary_regular_iff_semilinear_1d squares1D).1 h)

/-- **Live Bridge 1b (`gs66_finite_automata_bridge`):** pairs unary regularity = 1D semilinearity
and the executable finite-list DFA compiler `PNP.FiniteAutomata.compile` with the full
`k`-dimensional semilinear Boolean algebra `gs66_semilinear_boolean_algebra`. -/
theorem gs66_finite_automata_bridge :
    (∀ S : Set ℕ, Language.IsRegular (unaryLanguage S) ↔ IsSemilinear (lift1D S)) ∧
    ¬ Language.IsRegular (unaryLanguage squares1D) ∧
    (∀ (words : List (List Unit)),
      Language.IsRegular ({w | w ∈ words} : Language Unit) ∧
      ∀ w, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    (∀ (k : ℕ) {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T →
      IsSemilinear (S ∪ T) ∧ IsSemilinear (S ∩ T) ∧ IsSemilinear Sᶜ ∧ IsSemilinear (S \ T)) :=
  ⟨unary_regular_iff_semilinear_1d,
   unary_squares_not_regular,
   fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
     PNP.FiniteAutomata.decideWord_iff words⟩,
   fun k _ _ hS hT =>
     let h := gs66_semilinear_boolean_algebra k
     ⟨h.2.2.1 hS hT, h.2.2.2.1 hS hT, h.2.2.2.2.1 hS, h.2.2.2.2.2.1 hS hT⟩⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (`(ℕ, +)` vs. `(ℕ, +, ×)`) -/

/-- **Live Bridge 2 (`gs66_peano_contrast_bridge`):** contrasts the decidable additive theory
`(ℕ, +, ≤, ∣)` — where every definable set is semilinear (`gs66_presburger_iff_semilinear`),
satisfaction and semilinear equality are decided by `gsDecide` / `decideSemilinearEq`, and
`{(n, n²)}`, `{(n, 2^n)}`, `{(a, b, a · b)}` are provably undefinable — against full Peano
arithmetic `(ℕ, +, ×)`, for which `PNP.ComputablePeanoProof` provides the primitive-recursive
proof recognizer `checkProofPeanoNat` / `primrecPred_proof_peano`. -/
theorem gs66_peano_contrast_bridge :
    (∀ {k : ℕ} (S : Set (Fin k → ℕ)), IsSemilinear S ↔ IsPresburgerDefinable S) ∧
    (∀ (φ : GSPresForm) (e : ℕ → ℕ), gsDecide φ e = true ↔ φ.Sat e) ∧
    (∀ {k : ℕ} (T₁ T₂ : GSSemilinearSet k),
      decideSemilinearEq T₁ T₂ = true ↔ T₁.toSet = T₂.toSet) ∧
    (¬ IsPresburgerDefinable parabolaSet ∧ ¬ IsPresburgerDefinable expGraphSet ∧
      ¬ IsPresburgerDefinable mulGraphSet) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨fun S => gs66_presburger_iff_semilinear S,
   gsDecide_iff,
   fun T₁ T₂ => decideSemilinearEq_iff T₁ T₂,
   ⟨parabola_not_presburger_definable, expGraph_not_presburger_definable,
    mulGraph_not_presburger_definable⟩,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (Quantifier Alternation) -/

/-- **Live Bridge 3 (`gs66_cks_alternation_bridge`):** pairs the quantifier-alternation collapse of
Presburger arithmetic (`gs66_presburger_qe` eliminates all `∃`/`∀` alternations to quantifier-free
atoms, and `gs66_presburger_normal_forms` yields equivalent quantifier-free and existential
positive forms) with Chandra–Kozen–Stockmeyer's bounded-alternation quantifier-block space theorem
(`sigma_in_dspace`) and `APTIME ⊆ PSPACE` path-replay evaluation (`aptime_subset_pspace_eval`). -/
theorem gs66_cks_alternation_bridge :
    (∀ φ : GSPresForm, ∃ ψ : GSPresForm, ψ.IsQF ∧ ∀ e : ℕ → ℕ, ψ.Sat e ↔ φ.Sat e) ∧
    (∀ {k : ℕ} {S : Set (Fin k → ℕ)}, IsPresburgerDefinable S →
      (∃ ψ : GSPresForm, ψ.IsQF ∧ ∀ x : Fin k → ℕ, x ∈ S ↔ ψ.Sat (gsEnv x)) ∧
      (∃ χ : GSPresForm, χ.IsExistentialPositive ∧ ∀ x : Fin k → ℕ, x ∈ S ↔ χ.Sat (gsEnv x))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
          true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩
          (k * (m + 1)) [] t' q → q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) :=
  ⟨gs66_presburger_qe,
   fun hS => gs66_presburger_normal_forms hS,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval h⟩

/-! ## Section 4: Bridge to `PNP.ConsFreeFirstOrderPTimeEquiv` (First-Order Complexity) -/

/-- **Live Bridge 4 (`gs66_consfree_fo_bridge`):** places first-order Presburger definability
(`IsSemilinear ↔ IsPresburgerDefinable` over `(ℕ, +, ≤, ∣)`) alongside Jones's exact
characterization of deterministic polynomial time by first-order `CONS`-free programs
(`consFreeFO_iff_inBM_P` and `consFreeFO_iff_secondOrderInBM_P`). -/
theorem gs66_consfree_fo_bridge :
    (∀ {k : ℕ} (S : Set (Fin k → ℕ)), IsSemilinear S ↔ IsPresburgerDefinable S) ∧
    (∀ L : PNP.ConsFreePrograms.Word → Bool,
      PNP.ConsFreePrograms.InConsFreeFO L ↔ PNP.ClockedAlternationCore.InBM_P L) ∧
    (∀ L : PNP.ConsFreePrograms.Word → Bool,
      PNP.ConsFreePrograms.InConsFreeFO L ↔ PNP.SecondOrderBoundedArith.InBM_P L) :=
  ⟨fun S => gs66_presburger_iff_semilinear S,
   PNP.ConsFreePrograms.consFreeFO_iff_inBM_P,
   PNP.ConsFreePrograms.consFreeFO_iff_secondOrderInBM_P⟩

/-! ## Section 5: Master Ginsburg–Spanier (1966) Atlas and Grand Barrier Synthesis -/

/-- **Master Ginsburg–Spanier (1966) Atlas (`ginsburg_spanier66_atlas`):** unites
1. Ginsburg–Spanier Theorem 1.3 (`IsSemilinear ↔ IsPresburgerDefinable`) and normal forms;
2. Effective Boolean algebra closure of semilinear sets in every dimension `ℕ^k`;
3. Decidability of equality, containment, emptiness, and membership;
4. Non-semilinear / non-Presburger separations (`{(n, n²)}`, `{(n, 2^n)}`, `{(a, b, a · b)}`,
   `{n²}`) and concrete kernel-verified witnesses in `ℕ¹` and `ℕ²`;
5. All five live repository bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `ConsFreeFirstOrderPTimeEquiv`, and `GrandBarrierSynthesis`). -/
theorem ginsburg_spanier66_atlas :
    -- (1) Ginsburg–Spanier Theorem 1.3 (Presburger definability = semilinearity):
    (∀ {k : ℕ} (S : Set (Fin k → ℕ)), IsSemilinear S ↔ IsPresburgerDefinable S) ∧
    -- (2) Effective Boolean algebra closure in every dimension k:
    (∀ k : ℕ,
      IsSemilinear (∅ : Set (Fin k → ℕ)) ∧
      IsSemilinear (Set.univ : Set (Fin k → ℕ)) ∧
      (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S ∪ T)) ∧
      (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S ∩ T)) ∧
      (∀ {S : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear Sᶜ) ∧
      (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S \ T)) ∧
      (∀ {S T : Set (Fin k → ℕ)}, IsSemilinear S → IsSemilinear T → IsSemilinear (S + T)) ∧
      (∀ {S : Set (Fin k → ℕ)}, IsSemilinear S →
        IsSemilinear (AddSubmonoid.closure S : Set (Fin k → ℕ))) ∧
      (∀ {j : ℕ} (A : (Fin j → ℕ) →+ (Fin k → ℕ)) (c : Fin k → ℕ) {S : Set (Fin k → ℕ)},
        IsSemilinear S → IsSemilinear {x : Fin j → ℕ | c + A x ∈ S}) ∧
      (∀ {j : ℕ} (σ : Fin j → Fin k) {S : Set (Fin k → ℕ)},
        IsSemilinear S → IsSemilinear ((fun x : Fin k → ℕ => x ∘ σ) '' S))) ∧
    -- (3) Decidability, non-semilinear separations, and concrete witnesses:
    (((∀ {k : ℕ} (T₁ T₂ : GSSemilinearSet k),
          decideSemilinearEq T₁ T₂ = true ↔ T₁.toSet = T₂.toSet) ∧
       (∀ {k : ℕ} (T₁ T₂ : GSSemilinearSet k),
          decideSemilinearSubset T₁ T₂ = true ↔ T₁.toSet ⊆ T₂.toSet) ∧
       (∀ {k : ℕ} (T : GSSemilinearSet k),
          decideSemilinearEmpty T = true ↔ T.toSet = ∅) ∧
       (∀ {k : ℕ} (T : GSSemilinearSet k) (x : Fin k → ℕ),
          decideSemilinearMem T x = true ↔ x ∈ T.toSet)) ∧
      (¬ IsSemilinear parabolaSet ∧ ¬ IsPresburgerDefinable parabolaSet ∧
       ¬ IsSemilinear expGraphSet ∧ ¬ IsPresburgerDefinable expGraphSet ∧
       ¬ IsSemilinear mulGraphSet ∧ ¬ IsPresburgerDefinable mulGraphSet ∧
       ¬ IsSemilinear (lift1D squares1D)) ∧
      (evenPairsLinear.toSetᶜ = evenPairsComplSemilinear.toSet ∧
       ray23Linear.toSet ∩ upperConeLinear.toSet = ray23Linear.toSet ∧
       grid23Linear.toSet ∩ diagLinear.toSet = diag6Linear.toSet ∧
       {v : Fin 2 → ℕ | 8 ≤ 3 * v 0 + 5 * v 1} = frobenius35ConeSemilinear.toSet ∧
       ({v : Fin 1 → ℕ | ∃ a b : ℕ, 3 * a + 5 * b = v 0} = frobenius35CoinSemilinear.toSet ∧
        ¬ ∃ a b : ℕ, 3 * a + 5 * b = 7) ∧
       evens1DLinear.toSetᶜ = odds1DLinear.toSet)) ∧
    -- (4) Five live repository bridges:
    ((∀ S : Set ℕ, Language.IsRegular (unaryLanguage S) ↔ IsSemilinear (lift1D S)) ∧
     ¬ Language.IsRegular (unaryLanguage squares1D) ∧
     PrimrecPred (fun p : Nat × Nat =>
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
            true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩
            (k * (m + 1)) [] t' q → q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
     (∀ L : PNP.ConsFreePrograms.Word → Bool,
        PNP.ConsFreePrograms.InConsFreeFO L ↔ PNP.ClockedAlternationCore.InBM_P L) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun S => gs66_presburger_iff_semilinear S,
   gs66_semilinear_boolean_algebra,
   gs66_decidability_and_non_semilinear_separations,
   ⟨unary_regular_iff_semilinear_1d,
    unary_squares_not_regular,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
    PNP.ConsFreePrograms.consFreeFO_iff_inBM_P,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Grand Barrier Companion (`ginsburg_spanier66_grand_barrier_companion`):** pairs
Ginsburg–Spanier's semilinear–Presburger equivalence with the four-barrier synthesis of
`PNP.GrandBarrierSynthesis` under `Entailment.Consistent Peano`. -/
theorem ginsburg_spanier66_grand_barrier_companion
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {k : ℕ} (S : Set (Fin k → ℕ)), IsSemilinear S ↔ IsPresburgerDefinable S) ∧
    (¬ IsPresburgerDefinable parabolaSet ∧ ¬ IsPresburgerDefinable expGraphSet) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨fun S => gs66_presburger_iff_semilinear S,
   ⟨parabola_not_presburger_definable, expGraph_not_presburger_definable⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.SemilinearPresburgerGinsburgSpanier66Atlas
