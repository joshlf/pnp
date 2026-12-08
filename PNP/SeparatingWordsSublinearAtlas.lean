/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeparatingWordsCyclesAndHammingTheorem
import PNP.SeparatingWordsPeriodsAndGroupAutomataCore
import PNP.Chase21SparsePolynomialSeparatingWordsCore
import PNP.Ang87DFAMyhillNerodeCore
import PNP.Moore56GedankenExperimentsTheorem
import PNP.MF71AutomataSuccinctnessCore
import PNP.FW65WordPeriodicityCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Separating Words: Sublinear Upper Bounds, Group Automata, Analytic Bounds, and Bridges

This zero-direct-Mathlib capstone module synthesizes all three separating-words core modules:
- `PNP.SeparatingWordsCyclesAndHammingTheorem` (designated-start separation `sepNat`, `GK '86`,
  Robson '89 `O(√(n log n))`, DESW '11 lower/upper/average/Hamming/NFA/2DPDA/`S_4` results),
- `PNP.SeparatingWordsPeriodsAndGroupAutomataCore` (Gimadeev–Vyalyi '10 permutation-automata
  obstructions, Robson '96 `O(√N)` solvable permutation automata, and Robson '89 `SKIP`/Corollary 1
  structural lemmas),
- `PNP.Chase21SparsePolynomialSeparatingWordsCore` (Borwein–Erdélyi–Kós '99 complex-analytic
  `exp(-500/a)` and sharp `O(√n)` vanishing-order bounds, Chase '21 Lemma 2 `2mq`-state automaton,
  Claim 5.1 cyclotomic bound, Lemma 7 lune interpolation, and unconditional `O(√n log² n)` bound),

together with the repository's automata, Moore-machine, succinctness, word-periodicity, and
complexity-barrier libraries:

1. **Universal-Start Horner Separation (`Section 1`):**
   - Builds the `p`-state Horner fingerprint automaton `hornerDFA` (`v ↦ 2 v + b mod p`), proves
     its closed form from every start state, and deduces `forallSepDist w x ≤ 4.4 |w| ln 2` and
     `sepNat w x ≤ 4.4 |w| ln 2`, complementing the strict gap `sepNat < forallSepDist` on `000`
     vs. `110`.
2. **Synchronizing Words Block Separation (`Section 2`):**
   - Any automaton whose transition structure admits a synchronizing (reset) word `sw` cannot
     separate `u ++ sw ++ z` from `v ++ sw ++ z` from any start state; instantiated on the Černý
     family (`cernyMach`, `cernySyncWord`, length `(n - 1)²`).
3. **Myhill–Nerode Bridge (`Section 3`):**
   - Every optimal separating automaton for `w ≠ x` yields a non-`NerodeEquiv` pair whose
     Myhill–Nerode index lies between `2` and `sepNat w x`.
4. **Succinctness Bridge (`Section 4`):**
   - Recognizing `{w}` requires `|w| + 2` DFA states (Meyer–Fischer lower bound, attained by
     `exactWordDFA`), whereas separating `w` from any equal-length `x` needs only `O(√(n log n))`
     DFA states (Robson '89) and at most `14 √n + 8000` solvable permutation-DFA states
     (Robson '96); paired with `nsepNat ≤ sepNat` and the `2^n` NFA-to-DFA blowup.
5. **Fine–Wilf Period Bridge (`Section 5`):**
   - The Robson period predicate coincides with `FW65WordPeriodicityCore.HasPeriod`, and Robson
     nonperiodicity is exactly `|u| < 2 · minPeriod u`.
6. **Cross-Module Separating-Words Synthesis (`Section 6`):**
   - `separating_words_upper_bound_ladder`: combines universal-start Horner (`O(n)`), Chase '21 +
     BEK '99 sharp vanishing order (`O(√n log² n)`), Robson '89 (`O(√(n log n))`), and Robson '96
     solvable permutation automata (`14 √n + 8000`) on equal-length binary words, plus `sepNat`
     monotonicity `nsepNat ≤ sepNat ≤ permSepNat`.
   - `group_automata_obstruction_vs_solvable_upper_bound`: contrasts Gimadeev–Vyalyi '10 algebraic
     obstructions (abelian, dihedral, nilpotent Mal'cev, `S_4` length-11 lower bound, `S_n`
     identity length `≥ n`, non-solvability of `A_5`) with Robson '96 `O(√N)` solvable
     permutation-automaton separation.
   - `bek99_chase21_analytic_to_automata_bridge`: links BEK '99 Theorem 5.1, Theorem 4.1 (`≤ 70 √n`),
     Chase '21 Claim 5.1, Lemma 7 lune interpolation, and the `O(√n log² n)` automaton separation.
7. **Peano-Free Unconditional Core (`Section 7`)** uniting Sections 1–6 with all four live
   Peano-free complexity-barrier fences.
8. **Single Optional `Peano`-Consistency Grand Capstone (`Section 8`).**

## Scope Boundary

- This atlas synthesizes only the unconditionally kernel-checked theorems proved across the three
  core modules. In particular, the full `O(n^{2/5} (log n)^{3/5})` multi-part automaton assembly of
  Robson '89 Theorem 3, the sparse `P^μ_n` auxiliary-map bounds yielding Chase '21 Theorem 1
  (`O(n^{1/3} log⁷ n)`), and DESW '11 Theorem 4 (unary NFA) remain outside the current core
  formalization.

## Verified Literature (`0` Preprints)

- Pavel Goralčík and Václav Koubek (1986), *On Discerning Words by Automata*, ICALP 1986,
  `doi:10.1007/3-540-16761-7_61`.
- John M. Robson (1989), *Separating Strings with Small Automata*, *Information Processing
  Letters* 30(4):209–214, `doi:10.1016/0020-0190(89)90215-9`.
- John M. Robson (1996), *Separating Words with Machines and Groups*, *RAIRO - Theoretical
  Informatics and Applications* 30(1):81–86, `doi:10.1051/ita/1996300100811`.
- Peter Borwein, Tamás Erdélyi, and Géza Kós (1999), *Littlewood-Type Problems on `[0, 1]`*,
  *Proceedings of the London Mathematical Society* 79(1):22–46,
  `doi:10.1112/s0024611599011831`.
- Renat A. Gimadeev and Mikhail N. Vyalyi (2010), *Identical Relations in Symmetric Groups and
  Separating Words with Reversible Automata*, CSR 2010, `doi:10.1007/978-3-642-13182-0_14`.
- Erik D. Demaine, Sarah Eisenstat, Jeffrey Shallit, and David A. Wilson (2011), *Remarks on
  Separating Words*, DCFS 2011, `doi:10.1007/978-3-642-22600-7_12`.
- Zachary Chase (2021), *Separating Words and Trace Reconstruction*, STOC 2021,
  `doi:10.1145/3406325.3451118`.
-/

set_option autoImplicit false

namespace PNP.SeparatingWordsSublinearAtlas

open PNP.SeparatingWordsCyclesAndHammingTheorem

/-! ## Section 1: Universal-Start Horner Separation -/

section Horner

/-- Big-endian binary value of a Boolean word, computed by Horner's rule `v ↦ 2 v + b`. -/
def binVal (w : List Bool) : ℕ :=
  w.foldl (fun v b => 2 * v + b.toNat) 0

/-- Horner recurrence: appending a bit doubles the value and adds the bit. -/
theorem binVal_append_singleton (u : List Bool) (b : Bool) :
    binVal (u ++ [b]) = 2 * binVal u + b.toNat := by
  simp [binVal, List.foldl_append]

/-- The binary value of a word of length `L` is below `2 ^ L`. -/
theorem binVal_lt (w : List Bool) : binVal w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [binVal]
  | append_singleton u b ih =>
    rw [binVal_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have := Bool.toNat_le b
    omega

/-- Equal-length words with equal binary values are equal. -/
theorem binVal_injective : ∀ {w x : List Bool}, w.length = x.length → binVal w = binVal x → w = x := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro x hl _; exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton u b ih =>
    intro x hl hv
    rcases x.eq_nil_or_concat with rfl | ⟨x', b', rfl⟩
    · simp at hl
    · simp only [List.concat_eq_append] at hl hv ⊢
      rw [binVal_append_singleton, binVal_append_singleton] at hv
      have hb : b = b' := by
        cases b <;> cases b' <;> simp [Bool.toNat] at hv ⊢ <;> omega
      subst hb
      have hu : binVal u = binVal x' := by omega
      rw [ih (by simpa using hl) hu]

/-- The `p`-state Horner fingerprint automaton: state `v` reading `b` moves to `2 v + b mod p`. -/
def hornerDFA (p : ℕ) (hp : 0 < p) (r : Fin p) : DFA Bool (Fin p) where
  step v b := ⟨(2 * v.val + b.toNat) % p, Nat.mod_lt _ hp⟩
  start := ⟨0, hp⟩
  accept := {r}

/-- Closed form of the Horner automaton from an arbitrary start state `q`. -/
theorem hornerDFA_evalFrom (p : ℕ) (hp : 0 < p) (r : Fin p) (q : Fin p) (w : List Bool) :
    ((hornerDFA p hp r).evalFrom q w).val = (2 ^ w.length * q.val + binVal w) % p := by
  induction w using List.reverseRecOn with
  | nil => simp [binVal, Nat.mod_eq_of_lt q.isLt]
  | append_singleton u b ih =>
    rw [DFA.evalFrom_append_singleton]
    change (2 * ((hornerDFA p hp r).evalFrom q u).val + b.toNat) % p = _
    rw [ih, binVal_append_singleton, List.length_append, List.length_singleton]
    have hA := Nat.div_add_mod (2 ^ u.length * q.val + binVal u) p
    rw [← Nat.add_mul_mod_self_left (2 * ((2 ^ u.length * q.val + binVal u) % p) + b.toNat) p
      (2 * ((2 ^ u.length * q.val + binVal u) / p))]
    congr 1
    rw [pow_succ]
    nlinarith [hA]

/-- **Universal-start Horner separation:** equal-length binary words with distinct values mod
`p` are separated by `hornerDFA` from *every* start state. -/
theorem hornerDFA_forallSeparates {p : ℕ} (hp : 0 < p) (r : Fin p) {w x : List Bool}
    (hlen : w.length = x.length) (hmod : binVal w % p ≠ binVal x % p) :
    ForallSeparates (hornerDFA p hp r) w x := by
  intro q heq
  have h := congrArg Fin.val heq
  rw [hornerDFA_evalFrom, hornerDFA_evalFrom, hlen] at h
  exact hmod (Nat.ModEq.add_left_cancel' _ h)

open Classical in
/-- Any modulus `p` distinguishing the binary values bounds the universal-start distance. -/
theorem forallSepDist_le_of_binVal_mod {p : ℕ} (hp : 0 < p) {w x : List Bool}
    (hlen : w.length = x.length) (hmod : binVal w % p ≠ binVal x % p) :
    forallSepDist w x ≤ p := by
  have hfor := hornerDFA_forallSeparates hp ⟨0, hp⟩ hlen hmod
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ M : DFA Bool (Fin m), ForallSeparates M w x := ⟨p, hp, _, hfor⟩
  unfold forallSepDist
  split_ifs
  exact Nat.find_min' hex ⟨hp, _, hfor⟩

open Classical in
/-- **Horner universal-start upper bound:** distinct equal-length binary words of length `L ≥ 1`
satisfy `forallSepDist w x ≤ 4.4 L ln 2`, and therefore `sepNat w x ≤ 4.4 L ln 2`. -/
theorem horner_universal_start_upper_bound {w x : List Bool} (hlen : w.length = x.length)
    (hL : 1 ≤ w.length) (hne : w ≠ x) :
    (forallSepDist w x : ℝ) ≤ (44 / 10 : ℝ) * ((w.length : ℝ) * Real.log 2) ∧
      (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * ((w.length : ℝ) * Real.log 2) := by
  have hvne : binVal w ≠ binVal x := fun h => hne (binVal_injective hlen h)
  have h2L : 2 ≤ 2 ^ w.length := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) hL
  obtain ⟨p, hp, hp_le, hp_mod⟩ := exists_prime_ne_mod_le_44_ln (n := 2 ^ w.length) h2L
    (binVal_lt w).le (by rw [hlen]; exact (binVal_lt x).le) hvne
  have hlog : Real.log ((2 ^ w.length : ℕ) : ℝ) = (w.length : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog] at hp_le
  have hfor := forallSepDist_le_of_binVal_mod hp.pos hlen hp_mod
  have hfor_r : (forallSepDist w x : ℝ) ≤ (44 / 10 : ℝ) * ((w.length : ℝ) * Real.log 2) :=
    le_trans (by exact_mod_cast hfor) hp_le
  refine ⟨hfor_r, ?_⟩
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ M : DFA Bool (Fin m), ForallSeparates M w x :=
    ⟨p, hp.pos, _, hornerDFA_forallSeparates hp.pos ⟨0, hp.pos⟩ hlen hp_mod⟩
  exact le_trans (by exact_mod_cast sepNat_le_forallSepDist w x hne hex) hfor_r

end Horner

/-! ## Section 2: Synchronizing Words Block Separation (Černý Family) -/

section Synchronizing

open PNP.Moore56SequentialMachineCore PNP.Moore56HomingAndSyncCore

/-- The deterministic automaton sharing the transitions of a Moore machine `M`, with start state
`s` and accepting set `F`. -/
def mooreToDFA {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q) (F : Set Q) : DFA α Q where
  step := M.step
  start := s
  accept := F

/-- Runs of `mooreToDFA M s F` coincide with Moore-machine runs. -/
theorem mooreToDFA_evalFrom {Q α Ω : Type*} (M : MooreMach Q α Ω) (s : Q) (F : Set Q)
    (q : Q) (w : List α) : (mooreToDFA M s F).evalFrom q w = M.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [DFA.evalFrom_cons, MooreMach.run_cons]; exact ih _

/-- **Synchronizing words block separation:** if `sw` is a reset word for `M`, then no automaton
with the transitions of `M` (any start, any accepting set) separates `u ++ sw ++ z` from
`v ++ sw ++ z`, and indeed both words lead every start state to the same state. -/
theorem syncWord_blocks_separation {Q α Ω : Type*} (M : MooreMach Q α Ω) {sw : List α}
    (hs : IsSyncWord M sw) (s : Q) (F : Set Q) (u v z : List α) :
    (∀ q : Q, (mooreToDFA M s F).evalFrom q (u ++ sw ++ z) =
      (mooreToDFA M s F).evalFrom q (v ++ sw ++ z)) ∧
    (u ++ sw ++ z ∈ (mooreToDFA M s F).accepts ↔ v ++ sw ++ z ∈ (mooreToDFA M s F).accepts) := by
  have hq : ∀ q : Q, (mooreToDFA M s F).evalFrom q (u ++ sw ++ z) =
      (mooreToDFA M s F).evalFrom q (v ++ sw ++ z) := fun q => by
    rw [mooreToDFA_evalFrom, mooreToDFA_evalFrom, MooreMach.run_append, MooreMach.run_append,
      MooreMach.run_append, MooreMach.run_append, hs (M.run q u) (M.run q v)]
  refine ⟨hq, ?_⟩
  show (mooreToDFA M s F).evalFrom s (u ++ sw ++ z) ∈ F ↔
    (mooreToDFA M s F).evalFrom s (v ++ sw ++ z) ∈ F
  rw [hq]

/-- No universal-start separation is possible through a synchronizing word. -/
theorem syncWord_not_forallSeparates {Q α Ω : Type*} (M : MooreMach Q α Ω) {sw : List α}
    (hs : IsSyncWord M sw) (s : Q) (F : Set Q) (u v z : List α) :
    ¬ ForallSeparates (mooreToDFA M s F) (u ++ sw ++ z) (v ++ sw ++ z) := fun h =>
  h s ((syncWord_blocks_separation M hs s F u v z).1 s)

/-- **Černý instance:** for every `n ≥ 2`, the length-`(n - 1)²` Černý reset word blocks every
automaton with Černý transitions from separating `u ++ cernySyncWord n ++ z` and
`v ++ cernySyncWord n ++ z`. -/
theorem cerny_syncWord_blocks_separation (n : ℕ) (hn : 2 ≤ n) (s : Fin n) (F : Set (Fin n))
    (u v z : List Bool) :
    (PNP.Moore56GedankenExperimentsTheorem.cernySyncWord n).length = (n - 1) ^ 2 ∧
    (u ++ PNP.Moore56GedankenExperimentsTheorem.cernySyncWord n ++ z ∈
        (mooreToDFA (PNP.Moore56GedankenExperimentsTheorem.cernyMach n hn) s F).accepts ↔
      v ++ PNP.Moore56GedankenExperimentsTheorem.cernySyncWord n ++ z ∈
        (mooreToDFA (PNP.Moore56GedankenExperimentsTheorem.cernyMach n hn) s F).accepts) :=
  ⟨PNP.Moore56GedankenExperimentsTheorem.cernySyncWord_length n hn,
    (syncWord_blocks_separation _ (PNP.Moore56GedankenExperimentsTheorem.cernyMach_syncWord n hn)
      s F u v z).2⟩

end Synchronizing

/-! ## Section 3: Myhill–Nerode Bridge -/

section MyhillNerode

open PNP.Ang87DFAMyhillNerodeCore

open Classical in
/-- The `AngDFA` view of a Mathlib `DFA` (Boolean acceptance by membership in `accept`). -/
noncomputable def toAngDFA {α Q : Type} (M : DFA α Q) : AngDFA α Q where
  start := M.start
  step := M.step
  accept := fun q => decide (q ∈ M.accept)

/-- `AngDFA` runs of `toAngDFA M` coincide with `DFA.evalFrom`. -/
theorem toAngDFA_runFrom {α Q : Type} (M : DFA α Q) (q : Q) (w : List α) :
    (toAngDFA M).runFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rw [AngDFA.runFrom_cons, DFA.evalFrom_cons]; exact ih _

open Classical in
/-- The Boolean language of `toAngDFA M` is membership in `M.accepts`. -/
theorem toAngDFA_lang {α Q : Type} (M : DFA α Q) (w : List α) :
    (toAngDFA M).lang w = decide (w ∈ M.accepts) := by
  show decide ((toAngDFA M).runFrom M.start w ∈ M.accept) = decide (w ∈ M.accepts)
  rw [toAngDFA_runFrom]
  rfl

/-- **Myhill–Nerode bridge:** for distinct `w, x` over an alphabet `α : Type`, an optimal
separating automaton exists whose language does not identify `w` and `x`, and whose
Myhill–Nerode index lies between `2` and `sepNat w x`. -/
theorem sepNat_myhill_nerode_bridge {α : Type} [Fintype α] [Nonempty α] (w x : List α)
    (hne : w ≠ x) :
    ∃ M : DFA α (Fin (sepNat w x hne)), w ∈ M.accepts ∧ x ∉ M.accepts ∧
      ¬ NerodeEquiv (toAngDFA M).lang w x ∧
      2 ≤ nerodeIndex (toAngDFA M).lang ∧ nerodeIndex (toAngDFA M).lang ≤ sepNat w x hne := by
  obtain ⟨M, hw, hx⟩ := (sep.{0, 0} w x hne).2.1
  have hlw : (toAngDFA M).lang w = true := by rw [toAngDFA_lang]; simpa using hw
  have hlx : (toAngDFA M).lang x = false := by rw [toAngDFA_lang]; simpa using hx
  have hnot : ¬ NerodeEquiv (toAngDFA M).lang w x := fun h => by
    have := h []; simp only [List.append_nil] at this; rw [hlw, hlx] at this
    exact Bool.noConfusion this
  obtain ⟨hfin, _, hle⟩ := dfa_card_ge_nerodeIndex (toAngDFA M) rfl
  have := hfin
  have hpd : PairwiseDistinguishable (toAngDFA M).lang ![w, x] := by
    intro i j hij
    refine ⟨[], ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [hlw, hlx]
    · simp [hlw, hlx]
    · exact absurd rfl hij
  have h2 := pairwiseDistinguishable_le_nerodeIndex ![w, x] hpd
  exact ⟨M, hw, hx, hnot, h2, le_trans hle (le_of_eq (Fintype.card_fin _))⟩

end MyhillNerode

/-! ## Section 4: Succinctness Bridge -/

section Succinctness

open PNP.MF71AutomataSuccinctnessCore

/-- The exact-word automaton recognizes exactly the singleton language `{w}`. -/
theorem exactWordDFA_accepts_eq {α : Type*} [DecidableEq α] (w : List α) :
    (exactWordDFA w).accepts = ({w} : Language α) :=
  Set.ext fun x => (exactWordDFA_mem_accepts_iff w x).trans Set.mem_singleton_iff.symm

/-- **Recognition vs. separation:** over any alphabet with two distinct letters, recognizing the
singleton `{w}` needs exactly `|w| + 2` states (Meyer–Fischer lower bound, attained by
`exactWordDFA`), whereas for `|w| = n ≥ 4` separating `w` from any other length-`n` word needs
at most `18 √(n log n) + 3700` states (Robson '89). -/
theorem recognition_vs_separation {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (w : List α) :
    dfaSize (exactWordDFA w) = w.length + 2 ∧ (exactWordDFA w).accepts = ({w} : Language α) ∧
    (∀ (Q : Type*) [Fintype Q] (D : DFA α Q), D.accepts = ({w} : Language α) →
      w.length + 2 ≤ dfaSize D) ∧
    (4 ≤ w.length → ∀ (x : List α), x.length = w.length → ∀ (hne : w ≠ x),
      (sepNat w x hne : ℝ) ≤ 18 * Real.sqrt ((w.length : ℝ) * Real.log (w.length : ℝ)) + 3700) :=
  ⟨by simp [dfaSize], exactWordDFA_accepts_eq w,
    fun _ _ D hD => singleton_dfa_lower_bound a b hab w D hD,
    fun hn x hx hne => robson89_thm1_sqrt_log_bound hn rfl hx hne⟩

/-- **Nondeterminism and separation vs. recognition:** `nsepNat ≤ sepNat` for every pair, while
the Meyer–Fischer shift-register family needs `2^n` DFA states to *recognize* an `n`-state NFA
language. -/
theorem nondeterminism_separation_vs_recognition (n : ℕ) (hn : 1 ≤ n) :
    (∀ {α : Type} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x),
      nsepNat w x hne ≤ sepNat w x hne) ∧
    nfaSize (shiftRegisterNFA n hn) = n ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = (shiftRegisterNFA n hn).accepts → 2 ^ n ≤ dfaSize D) :=
  ⟨fun w x hne => nsepNat_le_sepNat w x hne, (mf71_nfa_dfa_exact_2_pow_n n hn).1,
    (mf71_nfa_dfa_exact_2_pow_n n hn).2.1⟩

end Succinctness

/-! ## Section 5: Fine–Wilf Period Bridge -/

section Periods

/-- Robson's period predicate coincides with the Fine–Wilf library's `HasPeriod`. -/
theorem hasPeriod_iff_fw65 {α : Type*} (u : List α) (p : ℕ) :
    HasPeriod u p ↔ PNP.FW65WordPeriodicityCore.HasPeriod u p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some (h i (by omega))
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    have := h i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this

/-- **Nonperiodicity via the minimal period:** `u` is Robson-nonperiodic iff
`|u| < 2 · minPeriod u`. -/
theorem isNonperiodic_iff_minPeriod {α : Type*} [DecidableEq α] (u : List α) :
    IsNonperiodic u ↔ u.length < 2 * PNP.FW65WordPeriodicityCore.minPeriod u := by
  constructor
  · intro h
    by_contra hle
    exact h _ (PNP.FW65WordPeriodicityCore.minPeriod_pos u) (by omega)
      ((hasPeriod_iff_fw65 u _).mpr (PNP.FW65WordPeriodicityCore.hasPeriod_minPeriod u))
  · intro h p hp hlen hper
    have := PNP.FW65WordPeriodicityCore.minPeriod_le ((hasPeriod_iff_fw65 u p).mp hper)
    omega

end Periods

/-! ## Section 6: Cross-Module Separating-Words Synthesis -/

section CrossModuleSynthesis

open PNP.SeparatingWordsPeriodsAndGroupAutomataCore
open PNP.Chase21SparsePolynomialSeparatingWordsCore

/-- **Upper-bound ladder on equal-length binary words (`M1` + `M2` + `M3` + `M4`):**
for any distinct equal-length binary words `w, x` of length `n ≥ 4`:
1. Model hierarchy `nsepNat w x ≤ sepNat w x ≤ permSepNat w x`;
2. Universal-start Horner bound `forallSepDist w x ≤ 4.4 n ln 2` (`M4`);
3. BEK '99 sharp vanishing + Chase '21 Lemma 2 bound `O(√n log² n)` (`M3`);
4. Robson '89 nonperiodic-block bound `18 √(n log n) + 3700` (`M1`);
5. Robson '96 solvable permutation-automaton bound `permSepNat w x ≤ 14 √n + 8000` (`M2`),
   which in particular gives `sepNat w x ≤ 14 √n + 8000`. -/
theorem separating_words_upper_bound_ladder {w x : List Bool} {n : ℕ} (hn : 4 ≤ n)
    (hw : w.length = n) (hx : x.length = n) (hne : w ≠ x) :
    nsepNat w x hne ≤ sepNat w x hne ∧
    sepNat w x hne ≤ permSepNat w x hne ∧
    (forallSepDist w x : ℝ) ≤ (44 / 10 : ℝ) * ((n : ℝ) * Real.log 2) ∧
    (sepNat w x hne : ℝ) ≤
      2 * ((44 / 10 : ℝ) * ((70 * Real.sqrt n + 1) * Real.log ((n + 1 : ℕ) : ℝ))) *
        ((44 / 10 : ℝ) * Real.log n) ∧
    (sepNat w x hne : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700 ∧
    (permSepNat w x hne : ℝ) ≤ 14 * Real.sqrt (n : ℝ) + 8000 ∧
    (sepNat w x hne : ℝ) ≤ 14 * Real.sqrt (n : ℝ) + 8000 := by
  have hlen : w.length = x.length := hw.trans hx.symm
  have hperm_le := (robson96_main_sqrt_bound hlen hne).2
  rw [hw] at hperm_le
  have hsep_perm : (sepNat w x hne : ℝ) ≤ (permSepNat w x hne : ℝ) := by
    exact_mod_cast sepNat_le_permSepNat w x hne
  refine ⟨nsepNat_le_sepNat w x hne, sepNat_le_permSepNat w x hne, ?_,
    chase21_sqrt_separating_words_sharp hne (by omega) hw hx,
    robson89_thm1_sqrt_log_bound hn hw hx hne, hperm_le, le_trans hsep_perm hperm_le⟩
  have hh := (horner_universal_start_upper_bound hlen (by omega) hne).1
  simpa [hw] using hh

/-- **Group-automata obstructions vs. solvable `O(√N)` separation (`M1` + `M2`):**
contrasts the Gimadeev–Vyalyi '10 algebraic obstructions (abelian, dihedral `0011` vs `1100`,
nilpotent Mal'cev words, `S_n` positive-word identity length `≥ n`, non-solvability of `A_5`,
and the `S_4` length-11 witness with `5 ≤ permSep ≤ 10`) against Robson '96's theorem that
solvable permutation automata already separate all distinct equal-length binary words in
`14 √N + 8000` states. -/
theorem group_automata_obstruction_vs_solvable_upper_bound :
    (∀ {Q : Type*} {n : ℕ} [MulAction (DihedralGroup n) Q] (σ : Bool → DihedralGroup n)
        (q₀ : Q) (F : Set Q),
      ¬ Separates (groupDFA σ q₀ F) [false, false, true, true] [true, true, false, false]) ∧
    (∀ {α G Q : Type*} [Group G] [MulAction G Q] {c : ℕ},
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥ →
      ∀ (σ : α → G) (q₀ : Q) (F : Set Q) (u v : List α),
        ¬ Separates (groupDFA σ q₀ F) (malcevPair u v c).1 (malcevPair u v c).2) ∧
    (∀ {α : Type*} [DecidableEq α] {n : ℕ} {w x : List α},
      w.length = x.length → w ≠ x →
      (∀ σ : α → Equiv.Perm (Fin n), wordAct σ w = wordAct σ x) → n ≤ w.length) ∧
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) ∧
    (∀ {w x : List Bool}, w.length = x.length → ∀ hne : w ≠ x,
      (permSepNat w x hne : ℝ) ≤ 14 * Real.sqrt (w.length : ℝ) + 8000) :=
  ⟨fun σ q₀ F => (dihedral_witness_0011_1100 σ q₀ F).2,
   fun hnil σ q₀ F u v => nilpotentDFA_not_separates_malcev hnil σ q₀ F u v,
   fun hlen hne hid => gv10_identity_length_ge_card hlen hne hid,
   alternatingGroup_fin5_not_isSolvable,
   fun hlen hne => (robson96_main_sqrt_bound hlen hne).2⟩

/-- **BEK '99 and Chase '21 analytic-to-automata bridge (`M3`):**
packages the complex-analytic interval lower bound (`exp(-500 / a)`), sharp `k ≤ 70 √n`
vanishing order at `1` (zero log factors), Claim 5.1 cyclotomic totient bound, Lemma 7
circular-lune Hadamard interpolation, and the resulting `O(√n log² n)` separating-words bound. -/
theorem bek99_chase21_analytic_to_automata_bridge :
    (∀ {f : Polynomial ℂ}, 1 ≤ ‖f.coeff 0‖ → (∀ i, ‖f.coeff i‖ ≤ 1) →
      ∀ {a M : ℝ}, 0 < a → a ≤ 1 →
        (∀ x : ℝ, 1 - a ≤ x → x ≤ 1 → ‖f.eval (x : ℂ)‖ ≤ M) → Real.exp (-500 / a) ≤ M) ∧
    (∀ {f : Polynomial ℝ} {n r k : ℕ}, 1 ≤ n → f.natDegree ≤ n →
      (∀ i < r, f.coeff i = 0) → 1 ≤ |f.coeff r| → (∀ i, |f.coeff i| ≤ 1) →
      (Polynomial.X - 1 : Polynomial ℝ) ^ k ∣ f → (k : ℝ) ≤ 70 * Real.sqrt n) ∧
    (∀ {A B : Finset ℕ} {n : ℕ}, A ≠ B → (∀ a ∈ A, a ≤ n) → (∀ b ∈ B, b ≤ n) →
      ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d ∧ ∀ i < d, resCount A d i = resCount B d i) →
        ∑ d ∈ D, d.totient ≤ n) ∧
    (∀ {x y : List Bool} (hne : x ≠ y) {n : ℕ}, 2 ≤ n → x.length = n → y.length = n →
      (sepNat x y hne : ℝ) ≤
        2 * ((44 / 10 : ℝ) * ((70 * Real.sqrt n + 1) * Real.log ((n + 1 : ℕ) : ℝ))) *
          ((44 / 10 : ℝ) * Real.log n)) :=
  ⟨fun {_} h0 hbd {_ _} ha0 ha1 hM => bek99_thm51_interval_lower_bound h0 hbd ha0 ha1 hM,
   fun hn hdeg hlow hr hbd hdvd =>
     bek99_thm41_sharp_vanishing_order_O_sqrt hn hdeg hlow hr hbd hdvd,
   fun hAB hA hB D hD => chase21_claim51_totient_sum_le hAB hA hB D hD,
   fun {_ _} hne {_} hn hx hy => chase21_sqrt_separating_words_sharp hne hn hx hy⟩

end CrossModuleSynthesis

/-! ## Section 7: Peano-Free Unconditional Core -/

section UnconditionalCore

/-- **Peano-free unconditional separating-words core:** unites `GK '86`, DESW '11 equal-length
`Ω(log N)`, universal-start Horner, Robson '96 `O(√N)` solvable permutation automata,
Gimadeev–Vyalyi '10 `S_n` identity bounds, BEK '99 sharp `O(√n)` vanishing order, Chase '21
`O(√n log² n)` automaton separation, Černý blocking, Myhill–Nerode, and Meyer–Fischer
recognition-vs-separation with all four live Peano-free complexity-barrier fences and
`GrandBarrierSynthesis` constructive separations. -/
theorem separating_words_unconditional_core :
    -- (1) `M1`–`M4` separating-words core bounds (`GK '86`, DESW '11, Horner, Robson '96, BEK/Chase):
    (Filter.Tendsto (fun n : ℕ => (worstCaseSep Bool n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
     (∀ {t : ℕ}, 2 ≤ t →
       let L := Nat.lcmUpto t
       let w : List Bool := List.replicate (t - 1) false ++ List.replicate (t - 1 + L) true
       let x : List Bool := List.replicate (t - 1 + L) false ++ List.replicate (t - 1) true
       ∃ hne : w ≠ x, t + 1 ≤ sepNat w x hne) ∧
     (∀ {w x : List Bool}, w.length = x.length → 1 ≤ w.length → ∀ hne : w ≠ x,
       (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * ((w.length : ℝ) * Real.log 2)) ∧
     (∀ {w x : List Bool}, w.length = x.length → ∀ hne : w ≠ x,
       (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.permSepNat w x hne : ℝ) ≤
         14 * Real.sqrt (w.length : ℝ) + 8000) ∧
     (∀ {f : Polynomial ℝ} {n r k : ℕ}, 1 ≤ n → f.natDegree ≤ n →
       (∀ i < r, f.coeff i = 0) → 1 ≤ |f.coeff r| → (∀ i, |f.coeff i| ≤ 1) →
       (Polynomial.X - 1 : Polynomial ℝ) ^ k ∣ f → (k : ℝ) ≤ 70 * Real.sqrt n)) ∧
    -- (2) Synchronization, Myhill–Nerode, and recognition-vs-separation bridges:
    ((∀ (n : ℕ) (hn : 2 ≤ n) (s : Fin n) (F : Set (Fin n)) (u v z : List Bool),
       u ++ PNP.Moore56GedankenExperimentsTheorem.cernySyncWord n ++ z ∈
           (mooreToDFA (PNP.Moore56GedankenExperimentsTheorem.cernyMach n hn) s F).accepts ↔
         v ++ PNP.Moore56GedankenExperimentsTheorem.cernySyncWord n ++ z ∈
           (mooreToDFA (PNP.Moore56GedankenExperimentsTheorem.cernyMach n hn) s F).accepts) ∧
     (∀ (w x : List Bool) (hne : w ≠ x), ∃ M : DFA Bool (Fin (sepNat w x hne)),
       2 ≤ PNP.Ang87DFAMyhillNerodeCore.nerodeIndex (toAngDFA M).lang ∧
       PNP.Ang87DFAMyhillNerodeCore.nerodeIndex (toAngDFA M).lang ≤ sepNat w x hne) ∧
     (∀ w : List Bool, ∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
       D.accepts = ({w} : Language Bool) →
         w.length + 2 ≤ PNP.MF71AutomataSuccinctnessCore.dfaSize D)) ∧
    -- (3) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
       IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
       ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨gk86_sublinear_worstCaseSep_littleO,
     fun ht => let h := (desw11_thm1_equal_length_lower_bound ht).2; ⟨h.1, h.2.1⟩,
     fun hlen hL hne => (horner_universal_start_upper_bound hlen hL hne).2,
     fun hlen hne =>
       (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.robson96_main_sqrt_bound hlen hne).2,
     fun hn hdeg hlow hr hbd hdvd =>
       PNP.Chase21SparsePolynomialSeparatingWordsCore.bek99_thm41_sharp_vanishing_order_O_sqrt
         hn hdeg hlow hr hbd hdvd⟩,
    ⟨fun n hn s F u v z => (cerny_syncWord_blocks_separation n hn s F u v z).2,
     fun w x hne => by
       obtain ⟨M, -, -, -, h2, hle⟩ := sepNat_myhill_nerode_bridge w x hne
       exact ⟨M, h2, hle⟩,
     fun w Q _ D hD => PNP.MF71AutomataSuccinctnessCore.singleton_dfa_lower_bound false true
       (by decide) w D hD⟩,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
     by intro S invDenom F hsec P
        exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
     by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
          hP hn hs hsp hf hR
        exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
          hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
     ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
     ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 8: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone (`separating_words_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting the `M1`–`M4` separating-words bounds with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem separating_words_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) `GK '86`, Robson '96 `O(√N)`, BEK '99 sharp `O(√n)`, and universal-start Horner:
    (Filter.Tendsto (fun n : ℕ => (worstCaseSep Bool n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
     (∀ {w x : List Bool}, w.length = x.length → ∀ hne : w ≠ x,
       (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.permSepNat w x hne : ℝ) ≤
         14 * Real.sqrt (w.length : ℝ) + 8000) ∧
     (∀ {f : Polynomial ℝ} {n r k : ℕ}, 1 ≤ n → f.natDegree ≤ n →
       (∀ i < r, f.coeff i = 0) → 1 ≤ |f.coeff r| → (∀ i, |f.coeff i| ≤ 1) →
       (Polynomial.X - 1 : Polynomial ℝ) ^ k ∣ f → (k : ℝ) ≤ 70 * Real.sqrt n) ∧
     (∀ {w x : List Bool}, w.length = x.length → 1 ≤ w.length → ∀ hne : w ≠ x,
       (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * ((w.length : ℝ) * Real.log 2))) ∧
    -- (2) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨separating_words_unconditional_core.1.1,
    separating_words_unconditional_core.1.2.2.2.1,
    separating_words_unconditional_core.1.2.2.2.2,
    separating_words_unconditional_core.1.2.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.SeparatingWordsSublinearAtlas
