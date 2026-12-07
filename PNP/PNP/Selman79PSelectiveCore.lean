/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeLeftSetCore

/-!
# Selman (1979) P-Selective Sets, Left Cuts, Closure Laws, and Tournament Linearization

This module establishes the foundational polynomial-time theory of P-selective sets introduced by
Alan L. Selman (*"P-selective sets, tally languages, and the behavior of polynomial time
reducibilities on NP"*, *Mathematical Systems Theory* **13**(1):55–65, 1979,
`doi:10.1007/bf01744288`) together with the tournament linearization and dominating-set
combinatorics used in Ko (1983, *Theor. Comput. Sci.* **24**:113–129):

1. **Prefix-Lexicographic Order (`lexLe`, `minLex`, `maxLex`):**
   Defines exact MSB-first dictionary order on binary words (`Word := List Bool`), proves its
   total linear-order laws (`lexLe_refl`, `lexLe_antisymm`, `lexLe_trans`, `lexLe_total`), and
   realizes `lexLe`, `minLex`, and `maxLex` directly inside `CorePolyTimeFn` (clocked
   `BinaryMachine` polynomial time).
2. **Binary Left Cuts (`leftCut α`):**
   Defines the left cut `leftCut α := { w | w ≤_lex α }` of an arbitrary infinite binary
   sequence `α : Nat → Bool`, proves prefix-lexicographic downward closure (`leftCut_antitone`),
   fixed-length prefix equivalence (`leftCut_eq_lexLe_prefix`), and exact single-bit recovery
   (`leftCut_prefix_true_eq`).
3. **Concrete P-Selectors and Closure Laws (`IsSelector`, `PSelectorWitness`, `IsPSelective`):**
   Grounds P-selectivity on concrete `CorePolyTimeFn` (equivalently `BMPolyTimeFn`) selectors,
   proves every left cut `leftCut α` is unconditionally P-selective via `minLex`
   (`isPSelective_leftCut`), proves exact disjunction/conjunction identities (`selector_or_eq`,
   `dualSelector_and_eq`), and proves closure under `InP` (`isPSelective_of_inP`), complement
   (`isPSelective_compl`), and polynomial-time many-one reductions (`isPSelective_of_manyOne`).
4. **Tournament Linearization & Ko–Selman Cut Lemma (`pselective_tournament_linear_cut`):**
   Defines the antisymmetric selector tournament `selEdge f` on `{0,1}^n`, proves Rédei's
   constructive Hamiltonian-path insertion lemma (`hamPath`), and proves that every P-selective
   set `A` admits a Hamiltonian chain ordering `L` of `{0,1}^n` (`|L| = 2^n`) whose prefix
   `L.take k` is identically `A ∩ {0,1}^n` with strict selector dominance across the cut.
5. **Tournament Dominating Sets & Single-Boundary Preorder Cuts:**
   Proves by double-counting half-elimination (`tournament_dominating_set`,
   `pselective_dominating_set_slice`) that every slice `A ∩ {0,1}^n` of a P-selective set has a
   dominating cover `D ⊆ A ∩ {0,1}^n` of cardinality `≤ n + 1`, and proves that for transitive
   selectors (in particular every `leftCut α`), a single boundary word `w* ∈ {0,1}^n` suffices
   (`transitive_pselective_single_boundary`, `leftCut_single_boundary`).
-/

set_option autoImplicit false

namespace PNP.Selman79PSelectiveCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton)
open PNP.YapThirdLevelCollapseCore (core_headD_false)
open PNP.ImpagliazzoFiveWorldsCore (InP)
open PNP.OgiwaraWatanabeLeftSetCore (ManyOneWitness ManyOneReduces)

/-- Binary word alias (`List Bool`), shared across `CorePolyTimeFn` and `BinaryMachine`. -/
abbrev Word := List Bool

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

/-! ## Section 1: Prefix-Lexicographic Order and `CorePolyTimeFn` Realization -/

/-- Standard prefix-first lexicographic order `u ≤_lex v` on binary words (`false < true`,
shorter prefix precedes longer extension). -/
def lexLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLe as bs else !a

/-- Reflexivity of `lexLe`. -/
@[simp] theorem lexLe_refl : ∀ w : Word, lexLe w w = true
  | [] => rfl
  | a :: as => by simp [lexLe, lexLe_refl as]

/-- Antisymmetry of `lexLe`. -/
theorem lexLe_antisymm : ∀ {u v : Word}, lexLe u v = true → lexLe v u = true → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, hvu => by simp [lexLe] at hvu
  | _ :: _, [], huv, _ => by simp [lexLe] at huv
  | a :: as, b :: bs, huv, hvu => by
      cases a <;> cases b
      · exact congrArg (false :: ·) (lexLe_antisymm (by simpa [lexLe] using huv) (by simpa [lexLe] using hvu))
      · simp [lexLe] at hvu
      · simp [lexLe] at huv
      · exact congrArg (true :: ·) (lexLe_antisymm (by simpa [lexLe] using huv) (by simpa [lexLe] using hvu))

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans : ∀ {u v w : Word}, lexLe u v = true → lexLe v w = true → lexLe u w = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, huv, _ => by simp [lexLe] at huv
  | _ :: _, _ :: _, [], _, hvw => by simp [lexLe] at hvw
  | a :: as, b :: bs, c :: cs, huv, hvw => by
      cases a <;> cases b <;> cases c <;> simp [lexLe] at huv hvw ⊢
      · exact lexLe_trans huv hvw
      · exact lexLe_trans huv hvw

/-- Totality of `lexLe`: for any two binary words, at least one precedes the other. -/
theorem lexLe_total : ∀ u v : Word, lexLe u v = true ∨ lexLe v u = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
      cases a <;> cases b
      · simpa [lexLe] using lexLe_total as bs
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simpa [lexLe] using lexLe_total as bs

/-- Strict complement characterization: `lexLe u v = false` implies `lexLe v u = true` and `u ≠ v`. -/
theorem lexLe_eq_false_implies {u v : Word} (h : lexLe u v = false) :
    lexLe v u = true ∧ u ≠ v := by
  refine ⟨?_, fun heq => by subst heq; rw [lexLe_refl] at h; cases h⟩
  rcases lexLe_total u v with huv | hvu
  · rw [huv] at h; cases h
  · exact hvu

/-- Lexicographic minimum of two binary words under `lexLe`. -/
def minLex (x y : Word) : Word :=
  if lexLe x y then x else y

/-- Lexicographic maximum of two binary words under `lexLe`. -/
def maxLex (x y : Word) : Word :=
  if lexLe x y then y else x

/-- `minLex x y` always equals either `x` or `y`. -/
theorem minLex_mem (x y : Word) : minLex x y = x ∨ minLex x y = y := by
  unfold minLex; split_ifs <;> simp

/-- `minLex x y` is lexicographically `≤ x`. -/
theorem lexLe_minLex_left (x y : Word) : lexLe (minLex x y) x = true := by
  unfold minLex
  cases h : lexLe x y with
  | true => simp [lexLe_refl]
  | false => simp [(lexLe_eq_false_implies h).1]

/-- `minLex x y` is lexicographically `≤ y`. -/
theorem lexLe_minLex_right (x y : Word) : lexLe (minLex x y) y = true := by
  unfold minLex
  cases h : lexLe x y with
  | true => simp [h]
  | false => simp [lexLe_refl]

/-- `maxLex x y` always equals either `x` or `y`. -/
theorem maxLex_mem (x y : Word) : maxLex x y = x ∨ maxLex x y = y := by
  unfold maxLex; split_ifs <;> simp

/-- `x` is lexicographically `≤ maxLex x y`. -/
theorem lexLe_left_maxLex (x y : Word) : lexLe x (maxLex x y) = true := by
  unfold maxLex
  cases h : lexLe x y with
  | true => simp [h]
  | false => simp [lexLe_refl]

/-- `y` is lexicographically `≤ maxLex x y`. -/
theorem lexLe_right_maxLex (x y : Word) : lexLe y (maxLex x y) = true := by
  unfold maxLex
  cases h : lexLe x y with
  | true => simp [lexLe_refl]
  | false => simp [(lexLe_eq_false_implies h).1]

private def lexLeStepW (_b : Bool) (acc _u : Word) : Word :=
  let remA := fstWord acc
  let remB := fstWord (sndWord acc)
  let st := sndWord (sndWord acc)
  if !st.isEmpty then acc
  else if remA.isEmpty then pairWord remA (pairWord remB [true])
  else if remB.isEmpty then pairWord remA (pairWord remB [false])
  else
    let a0 := remA.headD false
    let b0 := remB.headD false
    if a0 == b0 then pairWord remA.tail (pairWord remB.tail [])
    else if !a0 then pairWord remA (pairWord remB [true])
    else pairWord remA (pairWord remB [false])

private theorem foldl_lexLeStepW_decided (ks remA remB : Word) (res : Bool) (u : Word) :
    ks.foldl (fun a b => lexLeStepW b a u) (pairWord remA (pairWord remB [res])) =
      pairWord remA (pairWord remB [res]) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      have hstep : lexLeStepW k (pairWord remA (pairWord remB [res])) u =
          pairWord remA (pairWord remB [res]) := by
        simp [lexLeStepW]
      rw [List.foldl_cons, hstep, ih]

private theorem foldl_lexLeStepW_nil (ks remA remB : Word) (u : Word)
    (hlen : remA.length ≤ ks.length) :
    (sndWord (sndWord (ks.foldl (fun a b => lexLeStepW b a u)
      (pairWord remA (pairWord remB [])))) != [false]) = lexLe remA remB := by
  induction ks generalizing remA remB with
  | nil =>
      obtain rfl : remA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      simp [sndWord_pairWord, lexLe]
  | cons k ks ih =>
      cases remA with
      | nil =>
          have hstep : lexLeStepW k (pairWord [] (pairWord remB [])) u =
              pairWord [] (pairWord remB [true]) := by
            simp [lexLeStepW]
          rw [List.foldl_cons, hstep, foldl_lexLeStepW_decided]
          simp [sndWord_pairWord, lexLe]
      | cons a as =>
          cases remB with
          | nil =>
              have hstep : lexLeStepW k (pairWord (a :: as) (pairWord [] [])) u =
                  pairWord (a :: as) (pairWord [] [false]) := by
                simp [lexLeStepW]
              rw [List.foldl_cons, hstep, foldl_lexLeStepW_decided]
              simp [sndWord_pairWord, lexLe]
          | cons b bs =>
              cases a <;> cases b
              · have hstep : lexLeStepW k (pairWord (false :: as) (pairWord (false :: bs) [])) u =
                    pairWord as (pairWord bs []) := by
                  simp [lexLeStepW]
                rw [List.foldl_cons, hstep]
                exact ih as bs (by simp only [List.length_cons] at hlen; omega)
              · have hstep : lexLeStepW k (pairWord (false :: as) (pairWord (true :: bs) [])) u =
                    pairWord (false :: as) (pairWord (true :: bs) [true]) := by
                  simp [lexLeStepW]
                rw [List.foldl_cons, hstep, foldl_lexLeStepW_decided]
                simp [sndWord_pairWord, lexLe]
              · have hstep : lexLeStepW k (pairWord (true :: as) (pairWord (false :: bs) [])) u =
                    pairWord (true :: as) (pairWord (false :: bs) [false]) := by
                  simp [lexLeStepW]
                rw [List.foldl_cons, hstep, foldl_lexLeStepW_decided]
                simp [sndWord_pairWord, lexLe]
              · have hstep : lexLeStepW k (pairWord (true :: as) (pairWord (true :: bs) [])) u =
                    pairWord as (pairWord bs []) := by
                  simp [lexLeStepW]
                rw [List.foldl_cons, hstep]
                exact ih as bs (by simp only [List.length_cons] at hlen; omega)

/-- Prefix-lexicographic comparison `lexLe` is computable in `CorePolyTimeFn`. -/
theorem core_lexLe {aFn bFn : Word → Word} (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => [lexLe (aFn u) (bFn u)]) := by
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremA := core_fst_of hacc
  have hremB := core_fst_of (core_snd_of hacc)
  have hst := core_snd_of (core_snd_of hacc)
  have ha0 := core_headD_false hremA
  have hb0 := core_headD_false hremB
  have hstep : CorePolyTimeFn (fun p =>
      lexLeStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool (core_isNil_of hst)) hacc
      (core_iteBool (core_isNil_of hremA)
        (core_pair hremA (core_pair hremB (core_const [true])))
        (core_iteBool (core_isNil_of hremB)
          (core_pair hremA (core_pair hremB (core_const [false])))
          (core_iteBool (core_eq ha0 hb0)
            (core_pair (core_tailW_of hremA) (core_pair (core_tailW_of hremB) (core_const [])))
            (core_iteBool (core_notBool ha0)
              (core_pair hremA (core_pair hremB (core_const [true])))
              (core_pair hremA (core_pair hremB (core_const [false])))))))).of_eq fun p => by
      dsimp only [lexLeStepW]
      cases sndWord (sndWord (fstWord (sndWord p))) with
      | cons _ _ => simp
      | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases fstWord (fstWord (sndWord p)) with
          | nil => simp
          | cons a _ =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
              cases fstWord (sndWord (fstWord (sndWord p))) with
              | nil => simp
              | cons b _ =>
                  cases a <;> cases b <;> simp
  let D := max wa.deg wb.deg
  let C := 3 * wa.coeff + 3 * wb.coeff + 6
  have hloop := core_loopBits_bounded ⟨wa⟩
    (core_pair ⟨wa⟩ (core_pair ⟨wb⟩ (core_const []))) hstep
    (fun u acc => ∃ remA remB st, acc = pairWord remA (pairWord remB st) ∧
      remA.length ≤ (aFn u).length ∧ remB.length ≤ (bFn u).length ∧ st.length ≤ 1)
    C D
    (fun u => ⟨aFn u, bFn u, [], rfl, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩)
    (fun u _ acc ⟨remA, remB, st, hacc_eq, hleA, hleB, hleSt⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha_le : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wa.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hb_le : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wb.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [C]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        omega, ?_⟩
      cases st with
      | cons s ss =>
          exact ⟨remA, remB, s :: ss, by simp [lexLeStepW], hleA, hleB, hleSt⟩
      | nil =>
          cases remA with
          | nil => exact ⟨[], remB, [true], by simp [lexLeStepW], hleA, hleB, Nat.le_refl _⟩
          | cons a as =>
              cases remB with
              | nil =>
                  exact ⟨a :: as, [], [false], by simp [lexLeStepW], hleA, hleB, Nat.le_refl _⟩
              | cons b bs =>
                  cases a <;> cases b
                  · exact ⟨as, bs, [], by simp [lexLeStepW],
                      by simp only [List.length_cons] at hleA; omega,
                      by simp only [List.length_cons] at hleB; omega, Nat.zero_le _⟩
                  · exact ⟨false :: as, true :: bs, [true], by simp [lexLeStepW],
                      hleA, hleB, Nat.le_refl _⟩
                  · exact ⟨true :: as, false :: bs, [false], by simp [lexLeStepW],
                      hleA, hleB, Nat.le_refl _⟩
                  · exact ⟨as, bs, [], by simp [lexLeStepW],
                      by simp only [List.length_cons] at hleA; omega,
                      by simp only [List.length_cons] at hleB; omega, Nat.zero_le _⟩)
  exact (core_notBool (core_eq (core_snd_of (core_snd_of hloop)) (core_const [false]))).of_eq fun u => by
    have h := foldl_lexLeStepW_nil (aFn u) (aFn u) (bFn u) u (Nat.le_refl _)
    simpa [bne] using congrArg (fun b => [b]) h

/-- `minLex` on paired words is computable in `CorePolyTimeFn`. -/
theorem core_minLex : CorePolyTimeFn (fun p => minLex (fstWord p) (sndWord p)) :=
  (core_iteBool (core_lexLe core_fst core_snd) core_fst core_snd).of_eq fun p => by
    simp [minLex]

/-- `maxLex` on paired words is computable in `CorePolyTimeFn`. -/
theorem core_maxLex : CorePolyTimeFn (fun p => maxLex (fstWord p) (sndWord p)) :=
  (core_iteBool (core_lexLe core_fst core_snd) core_snd core_fst).of_eq fun p => by
    simp [maxLex]

/-! ## Section 2: Binary Left Cuts of Infinite Binary Sequences -/

/-- Exact length-`n` binary prefix `[α 0, α 1, ..., α (n - 1)]` of an infinite sequence `α`. -/
def prefixOf (α : Nat → Bool) (n : Nat) : Word :=
  (List.range n).map α

/-- `prefixOf α n` has exact length `n`. -/
@[simp] theorem prefixOf_length (α : Nat → Bool) (n : Nat) : (prefixOf α n).length = n := by
  simp [prefixOf]

/-- Recursive suffix form of `prefixOf`: `prefixOf α (n + 1) = prefixOf α n ++ [α n]`. -/
theorem prefixOf_succ (α : Nat → Bool) (n : Nat) :
    prefixOf α (n + 1) = prefixOf α n ++ [α n] := by
  simp [prefixOf, List.range_succ]

/-- Offset-indexed lexicographic comparison `w ≤_lex (α(i), α(i+1), ...)`. -/
def lexLeSeqFrom : Nat → Word → (Nat → Bool) → Bool
  | _, [], _ => true
  | i, b :: bs, α => if b == α i then lexLeSeqFrom (i + 1) bs α else !b

/-- Left cut `LeftCut α := { w | w ≤_lex α }` of an infinite binary sequence `α : Nat → Bool`. -/
def leftCut (α : Nat → Bool) (w : Word) : Bool :=
  lexLeSeqFrom 0 w α

private theorem lexLeSeqFrom_antitone (α : Nat → Bool) :
    ∀ (i : Nat) {u v : Word},
      lexLe u v = true → lexLeSeqFrom i v α = true → lexLeSeqFrom i u α = true
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], huv, _ => by simp [lexLe] at huv
  | i, a :: as, b :: bs, huv, hv => by
      cases a <;> cases b
      · simp only [lexLe, beq_self_eq_true, ↓reduceIte] at huv
        cases hα : α i <;> simp only [lexLeSeqFrom, hα] at hv ⊢
        · exact lexLeSeqFrom_antitone α (i + 1) huv hv
        · rfl
      · cases hα : α i <;> simp [lexLeSeqFrom, hα] at hv ⊢
      · simp [lexLe] at huv
      · simp only [lexLe, beq_self_eq_true, ↓reduceIte] at huv
        cases hα : α i <;> simp only [lexLeSeqFrom, hα] at hv ⊢
        · simp at hv
        · exact lexLeSeqFrom_antitone α (i + 1) huv hv

/-- **Downward Closure of Left Cuts:** if `u ≤_lex v` and `v ∈ leftCut α`, then `u ∈ leftCut α`. -/
theorem leftCut_antitone (α : Nat → Bool) {u v : Word}
    (hle : lexLe u v = true) (hv : leftCut α v = true) : leftCut α u = true :=
  lexLeSeqFrom_antitone α 0 hle hv

private theorem lexLeSeqFrom_eq_lexLe_map (α : Nat → Bool) :
    ∀ (i : Nat) (w : Word),
      lexLeSeqFrom i w α = lexLe w ((List.range w.length).map fun j => α (i + j))
  | _, [] => rfl
  | i, b :: bs => by
      have hmap : ((List.range (bs.length + 1)).map fun j => α (i + j)) =
          α i :: (List.range bs.length).map (fun j => α ((i + 1) + j)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        congr 1; omega
      simp only [lexLeSeqFrom, List.length_cons, hmap, lexLe]
      cases b <;> cases α i <;> simp [lexLeSeqFrom_eq_lexLe_map α (i + 1) bs]

/-- On every word `w`, `leftCut α w` equals `lexLe w (prefixOf α w.length)`. -/
theorem leftCut_eq_lexLe_prefix (α : Nat → Bool) (w : Word) :
    leftCut α w = lexLe w (prefixOf α w.length) := by
  simpa [leftCut, prefixOf] using lexLeSeqFrom_eq_lexLe_map α 0 w

/-- Every exact prefix `prefixOf α n` belongs to `leftCut α`. -/
theorem leftCut_prefixOf (α : Nat → Bool) (n : Nat) :
    leftCut α (prefixOf α n) = true := by
  rw [leftCut_eq_lexLe_prefix, prefixOf_length, lexLe_refl]

private theorem lexLe_append_of_eq (p u v : Word) :
    lexLe (p ++ u) (p ++ v) = lexLe u v := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [lexLe, ih]

/-- **Exact Single-Bit Recovery from `leftCut α`:** querying `prefixOf α k ++ [true]` recovers
the `k`-th bit `α k` identically. -/
theorem leftCut_prefix_true_eq (α : Nat → Bool) (k : Nat) :
    leftCut α (prefixOf α k ++ [true]) = α k := by
  rw [leftCut_eq_lexLe_prefix, List.length_append, List.length_singleton, prefixOf_length,
    prefixOf_succ, lexLe_append_of_eq]
  cases α k <;> rfl

/-- Bitwise domination implies lexicographic order: if `v` and `p` have equal length and every
`true` bit of `v` is also `true` in `p`, then `lexLe v p = true`. -/
theorem lexLe_of_bitwise_le : ∀ {v p : Word} (hlen : v.length = p.length),
    (∀ i (hi : i < v.length), v[i] = true → p[i]'(hlen ▸ hi) = true) →
    lexLe v p = true
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hbit => by
      have hlen' : as.length = bs.length := by simp only [List.length_cons] at hlen; omega
      have h0 : a = true → b = true := fun ha => hbit 0 (Nat.succ_pos _) ha
      have htl : ∀ i (hi : i < as.length), as[i] = true → bs[i]'(hlen' ▸ hi) = true :=
        fun i hi hai => hbit (i + 1) (Nat.succ_lt_succ hi) hai
      cases a <;> cases b
      · exact @lexLe_of_bitwise_le as bs hlen' htl
      · rfl
      · cases h0 rfl
      · exact @lexLe_of_bitwise_le as bs hlen' htl

/-! ## Section 3: Concrete P-Selectors, Unconditional Left-Cut Selectivity, and Closure Laws -/

/-- Abstract binary selector predicate (`f` chooses one of `{x, y}` and picks a member of `A`
whenever at least one input lies in `A`). -/
def IsSelector (f : Word → Word → Word) (A : Word → Bool) : Prop :=
  ∀ x y : Word, (f x y = x ∨ f x y = y) ∧ ((A x = true ∨ A y = true) → A (f x y) = true)

/-- Concrete polynomial-time selector witness for `A` realized in `CorePolyTimeFn` (equivalently
clocked `BinaryMachine` polynomial time `BMPolyTimeFn`). -/
structure PSelectorWitness (A : Word → Bool) where
  -- Underlying two-argument selector function.
  sel : Word → Word → Word
  -- Polynomial-time computability of `(x, y) ↦ sel x y` over `pairWord`.
  sel_poly : CorePolyTimeFn (fun p => sel (fstWord p) (sndWord p))
  -- Correctness of `sel` as a selector for `A`.
  is_selector : IsSelector sel A

/-- A binary language `A` is P-selective (`IsPSelective A`) iff it admits a concrete
polynomial-time selector witness `PSelectorWitness A`. -/
def IsPSelective (A : Word → Bool) : Prop :=
  Nonempty (PSelectorWitness A)

/-- Any selector is idempotent: `f x x = x`. -/
theorem selector_idemp {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (x : Word) : f x x = x := by
  rcases (hf x x).1 with h | h <;> exact h

/-- A selector strictly prefers a member `x ∈ A` over any non-member `y ∉ A` on the left. -/
theorem selector_prefers_mem_left {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) {x y : Word} (hx : A x = true) (hy : A y = false) :
    f x y = x := by
  have hmem := (hf x y).2 (Or.inl hx)
  rcases (hf x y).1 with h | h
  · exact h
  · rw [h, hy] at hmem; cases hmem

/-- A selector strictly prefers a member `y ∈ A` over any non-member `x ∉ A` on the right. -/
theorem selector_prefers_mem_right {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) {x y : Word} (hx : A x = false) (hy : A y = true) :
    f x y = y := by
  have hmem := (hf x y).2 (Or.inr hy)
  rcases (hf x y).1 with h | h
  · rw [h, hx] at hmem; cases hmem
  · exact h

/-- Exact disjunction identity: `A (f x y) = (A x || A y)` for every selector `f` of `A`. -/
theorem selector_or_eq {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (x y : Word) :
    A (f x y) = (A x || A y) := by
  cases hx : A x <;> cases hy : A y
  · rcases (hf x y).1 with h | h <;> simp [h, hx, hy]
  · exact (hf x y).2 (Or.inr hy)
  · exact (hf x y).2 (Or.inl hx)
  · exact (hf x y).2 (Or.inl hx)

/-- Dual (complement) selector derived from `f`: outputs whichever argument `f` did not pick. -/
def dualSel (f : Word → Word → Word) (x y : Word) : Word :=
  if f x y == x then y else x

/-- If `f` is a selector for `A`, then `dualSel f` is a selector for the complement `fun x => !A x`. -/
theorem isSelector_dualSel {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) : IsSelector (dualSel f) (fun x => !A x) := by
  intro x y
  refine ⟨by unfold dualSel; split_ifs <;> simp, fun hor => ?_⟩
  cases hx : A x <;> cases hy : A y
  · unfold dualSel; split_ifs <;> simp [hx, hy]
  · have hfy : f x y = y := selector_prefers_mem_right hf hx hy
    have hne : y ≠ x := fun heq => by rw [heq, hx] at hy; cases hy
    simp [dualSel, hfy, beq_eq_false_iff_ne.mpr hne, hx]
  · have hfx : f x y = x := selector_prefers_mem_left hf hx hy
    simp [dualSel, hfx, hy]
  · simp [hx, hy] at hor

/-- Exact conjunction identity: `A (dualSel f x y) = (A x && A y)` for every selector `f` of `A`. -/
theorem dualSelector_and_eq {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (x y : Word) :
    A (dualSel f x y) = (A x && A y) := by
  have h := selector_or_eq (isSelector_dualSel hf) x y
  cases hx : A x <;> cases hy : A y <;> cases hd : A (dualSel f x y) <;> simp_all

/-- `minLex` is an unconditional selector for every left cut `leftCut α`. -/
theorem isSelector_minLex_leftCut (α : Nat → Bool) :
    IsSelector minLex (leftCut α) := by
  intro x y
  refine ⟨minLex_mem x y, fun hor => ?_⟩
  rcases hor with hx | hy
  · exact leftCut_antitone α (lexLe_minLex_left x y) hx
  · exact leftCut_antitone α (lexLe_minLex_right x y) hy

/-- **Unconditional Left-Cut P-Selectivity:** every binary left cut `leftCut α` is P-selective,
realized by the linear-time `CorePolyTimeFn` selector `minLex`. -/
theorem isPSelective_leftCut (α : Nat → Bool) : IsPSelective (leftCut α) :=
  ⟨⟨minLex, core_minLex, isSelector_minLex_leftCut α⟩⟩

/-- Extensionality of `IsPSelective` under pointwise-equal languages. -/
theorem isPSelective_of_eq {A B : Word → Bool} (heq : ∀ x, A x = B x)
    (hA : IsPSelective A) : IsPSelective B := by
  rcases hA with ⟨w⟩
  refine ⟨⟨w.sel, w.sel_poly, fun x y => ?_⟩⟩
  have h := w.is_selector x y
  simpa [heq] using h

/-- **Every `P` Language is P-Selective:** any language in `InP` admits the selector
`fun x y => if A x then x else y`. -/
theorem isPSelective_of_inP {A : Word → Bool} (hA : InP A) : IsPSelective A := by
  have hcore : CorePolyTimeFn (fun x => [A x]) :=
    (inBM_P_iff_corePolyTimeFn_singleton A).mp ((inBM_P_iff_clockedInBM_P A).mpr hA)
  have hcond : CorePolyTimeFn (fun p => [A (fstWord p)]) := core_comp hcore core_fst
  refine ⟨⟨fun x y => if A x then x else y, ?_, fun x y => ?_⟩⟩
  · exact (core_iteBool hcond core_fst core_snd).of_eq fun p => by
      cases A (fstWord p) <;> rfl
  · refine ⟨by dsimp only; split_ifs <;> simp, fun hor => ?_⟩
    cases hx : A x with
    | true => simp [hx]
    | false =>
        rcases hor with hx' | hy
        · rw [hx] at hx'; cases hx'
        · simp [hx, hy]

/-- The empty language is P-selective. -/
theorem isPSelective_empty : IsPSelective (fun _ => false) :=
  ⟨⟨fun x _ => x, core_fst, fun _ _ => ⟨Or.inl rfl, fun h => by rcases h with h | h <;> cases h⟩⟩⟩

/-- The universal language is P-selective. -/
theorem isPSelective_univ : IsPSelective (fun _ => true) :=
  ⟨⟨fun x _ => x, core_fst, fun _ _ => ⟨Or.inl rfl, fun _ => rfl⟩⟩⟩

/-- **Closure Under Complement:** if `A` is P-selective, then its complement `fun x => !A x` is
P-selective via the dual selector `dualSel`. -/
theorem isPSelective_compl {A : Word → Bool} (hA : IsPSelective A) :
    IsPSelective (fun x => !A x) := by
  rcases hA with ⟨w⟩
  refine ⟨⟨dualSel w.sel, ?_, isSelector_dualSel w.is_selector⟩⟩
  exact (core_iteBool (core_eq w.sel_poly core_fst) core_snd core_fst).of_eq fun p => by
    simp [dualSel]

/-- **Downward Closure Under Polynomial-Time Many-One Reductions (`≤_m^p`):** if `A ≤_m^p B` and
`B` is P-selective, then `A` is P-selective. -/
theorem isPSelective_of_manyOne {A B : Word → Bool}
    (hred : ManyOneReduces A B) (hB : IsPSelective B) : IsPSelective A := by
  rcases hred with ⟨m⟩
  rcases hB with ⟨w⟩
  let f : Word → Word → Word := fun x y =>
    if w.sel (m.map x) (m.map y) == m.map x then x else y
  have hf_poly : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)) := by
    have hmx := core_comp m.map_poly core_fst
    have hmy := core_comp m.map_poly core_snd
    have hsel := core_comp w.sel_poly (core_pair hmx hmy)
    exact (core_iteBool (core_eq hsel hmx) core_fst core_snd).of_eq fun p => by
      simp [f, fstWord_pairWord, sndWord_pairWord]
  refine ⟨⟨f, hf_poly, fun x y => ⟨by dsimp only [f]; split_ifs <;> simp, fun hor => ?_⟩⟩⟩
  have horB : B (m.map x) = true ∨ B (m.map y) = true := by
    rw [← m.correct x, ← m.correct y]; exact hor
  have hmemB := (w.is_selector (m.map x) (m.map y)).2 horB
  dsimp only [f]
  by_cases heq : w.sel (m.map x) (m.map y) = m.map x
  · simp only [beq_iff_eq, heq, ↓reduceIte]
    rw [m.correct x, ← heq]; exact hmemB
  · have hbeqf : (w.sel (m.map x) (m.map y) == m.map x) = false := beq_eq_false_iff_ne.mpr heq
    have hsy : w.sel (m.map x) (m.map y) = m.map y := by
      rcases (w.is_selector (m.map x) (m.map y)).1 with h | h
      · exact absurd h heq
      · exact h
    simp only [hbeqf, Bool.false_eq_true, ↓reduceIte]
    rw [m.correct y, ← hsy]; exact hmemB

/-! ## Section 4: Selector Tournaments and Ko–Selman Linearization (`pselective_tournament_linear_cut`) -/

/-- Symmetric selector dominance: `u` beats `v` under `f` if `f` selects `u` against `v` in at
least one argument order (`f u v = u ∨ f v u = u`). -/
def selBeats (f : Word → Word → Word) (u v : Word) : Bool :=
  (f u v == u) || (f v u == u)

/-- Strict antisymmetric tournament orientation induced by `f` (breaking ties by `lexLe`):
for every pair `u ≠ v`, exactly one of `selEdge f u v` and `selEdge f v u` is `true`. -/
def selEdge (f : Word → Word → Word) (u v : Word) : Bool :=
  if lexLe u v then (f u v == u) else !(f v u == v)

/-- Soundness of `selBeats`: if `v ∈ A` and `selBeats f u v = true`, then `u ∈ A`. -/
theorem selBeats_sound {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) {u v : Word} (hv : A v = true) (hb : selBeats f u v = true) :
    A u = true := by
  simp only [selBeats, Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with h | h
  · rw [← h]; exact (hf u v).2 (Or.inr hv)
  · rw [← h]; exact (hf v u).2 (Or.inl hv)

/-- Reflexivity of `selBeats`: every word beats itself under any selector `f`. -/
theorem selBeats_refl {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (u : Word) : selBeats f u u = true := by
  simp [selBeats, selector_idemp hf u]

/-- Totality of `selBeats`: for every pair `u, v`, either `selBeats f u v` or `selBeats f v u`. -/
theorem selBeats_total {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (u v : Word) :
    selBeats f u v = true ∨ selBeats f v u = true := by
  rcases (hf u v).1 with h | h
  · exact Or.inl (by simp [selBeats, h])
  · exact Or.inr (by simp [selBeats, h])

/-- `selEdge f` is a genuine tournament on distinct words: `selEdge f u v` or `selEdge f v u`. -/
theorem selEdge_total (f : Word → Word → Word) {u v : Word} (hne : u ≠ v) :
    selEdge f u v = true ∨ selEdge f v u = true := by
  unfold selEdge
  cases huv : lexLe u v with
  | true =>
      have hvu : lexLe v u = false := by
        cases h : lexLe v u with
        | false => rfl
        | true => exact absurd (lexLe_antisymm huv h) hne
      simp only [hvu, Bool.false_eq_true, ↓reduceIte]
      cases f u v == u <;> simp
  | false =>
      have hvu : lexLe v u = true := (lexLe_eq_false_implies huv).1
      simp only [hvu, ↓reduceIte]
      cases f v u == v <;> simp

/-- Antisymmetry of `selEdge f`: on distinct words, `selEdge f u v = true` excludes `selEdge f v u`. -/
theorem selEdge_antisymm (f : Word → Word → Word) {u v : Word} (hne : u ≠ v)
    (h : selEdge f u v = true) : selEdge f v u = false := by
  unfold selEdge at h ⊢
  cases huv : lexLe u v with
  | true =>
      have hvu : lexLe v u = false := by
        cases hv : lexLe v u with
        | false => rfl
        | true => exact absurd (lexLe_antisymm huv hv) hne
      simp only [huv, ↓reduceIte] at h
      simp [hvu, h]
  | false =>
      have hvu : lexLe v u = true := (lexLe_eq_false_implies huv).1
      simp only [huv, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      simp [hvu, h]

/-- Every member `u ∈ A` strictly beats every non-member `v ∉ A` in the tournament `selEdge f`. -/
theorem selEdge_mem_nonmem {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) {u v : Word} (hu : A u = true) (hv : A v = false) :
    selEdge f u v = true := by
  unfold selEdge
  split_ifs with hle
  · simp [selector_prefers_mem_left hf hu hv]
  · have hvu := selector_prefers_mem_right hf hv hu
    have hne : u ≠ v := fun heq => by rw [heq, hv] at hu; cases hu
    simp [hvu, beq_eq_false_iff_ne.mpr hne]

/-- Constructive Rédei Hamiltonian-path insertion into a chain for a tournament edge relation `E`. -/
def hamInsert {α : Type} (E : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if E x y then x :: y :: ys else y :: hamInsert E x ys

/-- Constructive Hamiltonian path builder for any finite list under a tournament `E`. -/
def hamPath {α : Type} (E : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => hamInsert E x (hamPath E xs)

private theorem hamInsert_mem {α : Type} (E : α → α → Bool) (x : α) :
    ∀ (ys : List α) (z : α), z ∈ hamInsert E x ys ↔ z = x ∨ z ∈ ys
  | [], z => by simp [hamInsert]
  | y :: ys, z => by
      simp only [hamInsert]
      split_ifs
      · simp
      · simp only [List.mem_cons, hamInsert_mem E x ys z]
        tauto

private theorem hamInsert_length {α : Type} (E : α → α → Bool) (x : α) :
    ∀ ys : List α, (hamInsert E x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
      simp only [hamInsert]
      split_ifs <;> simp [hamInsert_length E x ys]

private theorem hamInsert_nodup {α : Type} (E : α → α → Bool) {x : α} :
    ∀ {ys : List α}, x ∉ ys → ys.Nodup → (hamInsert E x ys).Nodup
  | [], _, _ => List.nodup_singleton x
  | y :: ys, hx, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons, not_or] at hx
      simp only [hamInsert]
      split_ifs
      · exact List.nodup_cons.mpr ⟨by simp [hx.1, hx.2], List.nodup_cons.mpr hnd⟩
      · refine List.nodup_cons.mpr ⟨fun hy => ?_, hamInsert_nodup E hx.2 hnd.2⟩
        rcases (hamInsert_mem E x ys y).mp hy with hxy | hyin
        · exact hx.1 hxy.symm
        · exact hnd.1 hyin

/-- Consecutive-edge chain predicate on a list `L`: every adjacent pair satisfies `E`. -/
def IsChain {α : Type} (E : α → α → Bool) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => E a b = true ∧ IsChain E (b :: rest)

private theorem isChain_iff_getElem {α : Type} (E : α → α → Bool) :
    ∀ (L : List α), IsChain E L ↔ ∀ i (hi : i + 1 < L.length), E L[i] L[i + 1] = true
  | [] => ⟨fun _ _ hi => by simp at hi, fun _ => trivial⟩
  | [_] => ⟨fun _ _ hi => by simp at hi, fun _ => trivial⟩
  | a :: b :: rest => by
      simp only [IsChain, isChain_iff_getElem E (b :: rest)]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ j => exact hrest j (by simp only [List.length_cons] at hi ⊢; omega)
      · intro hall
        exact ⟨hall 0 (by simp), fun j hj => hall (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)⟩

private theorem hamInsert_head_eq {α : Type} (E : α → α → Bool) (x : α) (ys : List α) :
    match hamInsert E x ys with
    | [] => False
    | h :: _ => h = x ∨ (match ys with | [] => False | y :: _ => h = y) := by
  cases ys with
  | nil => exact Or.inl rfl
  | cons y ys =>
      simp only [hamInsert]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem hamInsert_chain {α : Type} {E : α → α → Bool}
    (htot : ∀ a b, a ≠ b → E a b = true ∨ E b a = true) {x : α} :
    ∀ {ys : List α}, x ∉ ys → IsChain E ys → IsChain E (hamInsert E x ys)
  | [], _, _ => trivial
  | y :: ys, hx, hch => by
      simp only [List.mem_cons, not_or] at hx
      simp only [hamInsert]
      split_ifs with hxy
      · exact ⟨hxy, hch⟩
      · have hyx : E y x = true := by
          rcases htot x y hx.1 with h1 | h2
          · exact absurd h1 hxy
          · exact h2
        cases ys with
        | nil => exact ⟨hyx, trivial⟩
        | cons z zs =>
            have hrec := hamInsert_chain htot hx.2 hch.2
            have hhd := hamInsert_head_eq E x (z :: zs)
            cases hins : hamInsert E x (z :: zs) with
            | nil => rw [hins] at hhd; exact False.elim hhd
            | cons h hs =>
                rw [hins] at hhd hrec
                refine ⟨?_, hrec⟩
                rcases hhd with rfl | rfl
                · exact hyx
                · exact hch.1

/-- **Rédei's Constructive Hamiltonian-Path Theorem (`hamPath_spec`):** on any duplicate-free
list `U` under a tournament `E`, `hamPath E U` is a duplicate-free permutation of `U` forming a
directed Hamiltonian path (`IsChain E`). -/
theorem hamPath_spec {α : Type} {E : α → α → Bool}
    (htot : ∀ a b, a ≠ b → E a b = true ∨ E b a = true) :
    ∀ {U : List α}, U.Nodup →
      (hamPath E U).Nodup ∧
      (hamPath E U).length = U.length ∧
      (∀ z, z ∈ hamPath E U ↔ z ∈ U) ∧
      IsChain E (hamPath E U)
  | [], _ => ⟨List.nodup_nil, rfl, fun _ => Iff.rfl, trivial⟩
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hnd', hlen', hmem', hch'⟩ := hamPath_spec htot hnd.2
      have hxnot : x ∉ hamPath E xs := fun h => hnd.1 ((hmem' x).mp h)
      refine ⟨hamInsert_nodup E hxnot hnd', ?_, fun z => ?_, hamInsert_chain htot hxnot hch'⟩
      · rw [hamPath, hamInsert_length, hlen']; rfl
      · rw [hamPath, hamInsert_mem, hmem', List.mem_cons]

private theorem isChain_append {α : Type} {E : α → α → Bool} :
    ∀ {L₁ L₂ : List α},
      IsChain E L₁ → IsChain E L₂ →
      (∀ a ∈ L₁, ∀ b ∈ L₂, E a b = true) →
      IsChain E (L₁ ++ L₂)
  | [], _, _, h2, _ => h2
  | [_], [], _, _, _ => trivial
  | [a], b :: _, _, h2, hbridge => ⟨hbridge a (List.mem_cons_self ..) b (List.mem_cons_self ..), h2⟩
  | _ :: _ :: _, _, h1, h2, hbridge =>
      ⟨h1.1, isChain_append h1.2 h2 fun x hx y hy => hbridge x (List.mem_cons_of_mem _ hx) y hy⟩

/-- **Ko–Selman Tournament Linearization Lemma (`pselective_tournament_linear_cut`):** for every
selector `f` of `A` and length `n`, there exists a duplicate-free enumeration `L` of `{0,1}^n`
(`L.length = 2^n`) and a cut index `k ≤ L.length` such that:
1. `L` is a Hamiltonian path of the selector tournament `selEdge f`,
2. `A ∩ {0,1}^n` is the exact prefix `L.take k` (`A L[i] = true ↔ i < k`), and
3. every string before the cut strictly beats every string after the cut in both argument orders. -/
theorem pselective_tournament_linear_cut {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (n : Nat) :
    ∃ (L : List Word) (k : Nat) (hk : k ≤ L.length),
      L.Nodup ∧
      L.length = 2 ^ n ∧
      (∀ w : Word, w ∈ L ↔ w.length = n) ∧
      (∀ i (hi : i + 1 < L.length), selEdge f L[i] L[i + 1] = true) ∧
      (∀ i (hi : i < L.length), A L[i] = true ↔ i < k) ∧
      (∀ i j (hi : i < k) (hj : j < L.length), k ≤ j →
        f (L[i]'(Nat.lt_of_lt_of_le hi hk)) L[j] = L[i]'(Nat.lt_of_lt_of_le hi hk) ∧
        f L[j] (L[i]'(Nat.lt_of_lt_of_le hi hk)) = L[i]'(Nat.lt_of_lt_of_le hi hk)) := by
  let UA := (wordsOfLen n).filter A
  let UB := (wordsOfLen n).filter (fun w => !A w)
  have hndA : UA.Nodup := (wordsOfLen_nodup n).filter A
  have hndB : UB.Nodup := (wordsOfLen_nodup n).filter (fun w => !A w)
  obtain ⟨hLA_nd, hLA_len, hLA_mem, hLA_ch⟩ :=
    hamPath_spec (fun _ _ hne => selEdge_total f hne) hndA
  obtain ⟨hLB_nd, hLB_len, hLB_mem, hLB_ch⟩ :=
    hamPath_spec (fun _ _ hne => selEdge_total f hne) hndB
  let LA := hamPath (selEdge f) UA
  let LB := hamPath (selEdge f) UB
  have hA_in : ∀ w ∈ LA, w.length = n ∧ A w = true := fun w hw => by
    have hm := (hLA_mem w).mp hw
    rw [List.mem_filter, mem_wordsOfLen_iff] at hm
    exact hm
  have hB_in : ∀ w ∈ LB, w.length = n ∧ A w = false := fun w hw => by
    have hm := (hLB_mem w).mp hw
    rw [List.mem_filter, mem_wordsOfLen_iff, Bool.not_eq_true'] at hm
    exact hm
  have hdisj : ∀ w, w ∈ LA → w ∉ LB := fun w h1 h2 => by
    have ha := (hA_in w h1).2
    have hb := (hB_in w h2).2
    rw [ha] at hb; cases hb
  have hL_nd : (LA ++ LB).Nodup := List.nodup_append.mpr ⟨hLA_nd, hLB_nd, fun a ha b hb heq => by
    subst heq; exact hdisj a ha hb⟩
  have hL_mem : ∀ w : Word, w ∈ LA ++ LB ↔ w.length = n := fun w => by
    rw [List.mem_append, hLA_mem, hLB_mem]
    simp only [UA, UB, List.mem_filter, mem_wordsOfLen_iff]
    cases A w <;> simp
  have hL_len : (LA ++ LB).length = 2 ^ n := by
    have hsum : UA.length + UB.length = (wordsOfLen n).length := by
      have hp : ∀ (xs : List Word), (xs.filter A).length + (xs.filter (fun w => !A w)).length = xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => cases hAx : A x <;> simp [hAx] <;> omega
      exact hp (wordsOfLen n)
    rw [List.length_append, hLA_len, hLB_len, hsum, wordsOfLen_length]
  have hL_ch : IsChain (selEdge f) (LA ++ LB) :=
    isChain_append hLA_ch hLB_ch fun a ha b hb =>
      selEdge_mem_nonmem hf (hA_in a ha).2 (hB_in b hb).2
  refine ⟨LA ++ LB, LA.length, by simp, hL_nd, hL_len, hL_mem,
    (isChain_iff_getElem (selEdge f) (LA ++ LB)).mp hL_ch, ?_, ?_⟩
  · intro i hi
    by_cases hilt : i < LA.length
    · rw [List.getElem_append_left hilt]
      exact ⟨fun _ => hilt, fun _ => (hA_in LA[i] (List.getElem_mem hilt)).2⟩
    · have hge : LA.length ≤ i := Nat.le_of_not_lt hilt
      have hi' : i - LA.length < LB.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right hge]
      have hbf : A (LB[i - LA.length]'hi') = false :=
        (hB_in (LB[i - LA.length]'hi') (List.getElem_mem hi')).2
      simp [hbf, hilt]
  · intro i j hi hj hkj
    have hj' : j - LA.length < LB.length := by rw [List.length_append] at hj; omega
    rw [List.getElem_append_left hi, List.getElem_append_right hkj]
    have ha := (hA_in LA[i] (List.getElem_mem hi)).2
    have hb := (hB_in (LB[j - LA.length]'hj') (List.getElem_mem hj')).2
    exact ⟨selector_prefers_mem_left hf ha hb, selector_prefers_mem_right hf hb ha⟩

/-! ## Section 5: Tournament Dominating Sets and Single-Boundary Preorder Cuts -/

private theorem two_mul_countP_sum_ge {α : Type} (R : α → α → Bool)
    (hrefl : ∀ x, R x x = true) (htot : ∀ x y, R x y = true ∨ R y x = true) :
    ∀ U : List α, U.length * (U.length + 1) ≤
      2 * (U.map fun v => U.countP (fun u => R u v)).sum := by
  intro U
  have hdiag : ∀ xs : List α,
      xs.length + xs.length * xs.length ≤
        2 * (xs.map fun v => xs.countP (fun u => R u v)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have htail_gen : ∀ ys : List α,
            (ys.map fun v => (x :: xs).countP (fun u => R u v)).sum =
              ys.countP (fun v => R x v) + (ys.map fun v => xs.countP (fun u => R u v)).sum := by
          intro ys
          induction ys with
          | nil => simp
          | cons y ys ihy =>
              rw [List.map_cons, List.sum_cons, ihy, List.map_cons, List.sum_cons,
                List.countP_cons, List.countP_cons]
              cases R x y <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have htail := htail_gen xs
        have hrow : xs.countP (fun u => R u x) + xs.countP (fun v => R x v) ≥ xs.length := by
          clear ih htail htail_gen
          induction xs with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.countP_cons, List.length_cons]
              rcases htot y x with h1 | h2
              · rw [h1]; cases R x y <;> simp <;> omega
              · rw [h2]; cases R y x <;> simp <;> omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [htail, List.countP_cons, hrefl x]
        simp only [↓reduceIte]
        have hsq : (xs.length + 1) * (xs.length + 1) =
            xs.length * xs.length + 2 * xs.length + 1 := by ring
        omega
  have hmul : U.length * (U.length + 1) = U.length + U.length * U.length := by ring
  rw [hmul]
  exact hdiag U

private theorem exists_elem_ge_avg {α : Type} (g : α → Nat) :
    ∀ (U : List α), U ≠ [] → ∀ B : Nat, U.length * B ≤ (U.map g).sum →
      ∃ v ∈ U, B ≤ g v
  | [], hne, _, _ => absurd rfl hne
  | [x], _, B, hsum => ⟨x, List.mem_cons_self .., by simpa using hsum⟩
  | x :: y :: rest, _, B, hsum => by
      by_cases hx : B ≤ g x
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · have htl : (y :: rest).length * B ≤ ((y :: rest).map g).sum := by
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hsum ⊢
          have : (rest.length + 1 + 1) * B = (rest.length + 1) * B + B := by rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨v, hv, hgv⟩ := exists_elem_ge_avg g (y :: rest) (List.cons_ne_nil y rest) B htl
        exact ⟨v, List.mem_cons_of_mem _ hv, hgv⟩

private theorem countP_add_filter_not {α : Type} (p : α → Bool) :
    ∀ U : List α, U.countP p + (U.filter (fun u => !p u)).length = U.length
  | [] => rfl
  | x :: xs => by
      have ih := countP_add_filter_not p xs
      cases hx : p x <;> simp [hx] <;> omega

/-- **Tournament Dominating-Set Lemma (`tournament_dominating_set`):** for every selector `f` of
`A` and every finite list `U` of size `< 2^m`, there exists a dominating sublist `D` of `U` with
`D.length ≤ m` such that every `u ∈ U` satisfies `selBeats f u v = true` for some `v ∈ D`. -/
theorem tournament_dominating_set {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) :
    ∀ (m : Nat) (U : List Word), U.length < 2 ^ m →
      ∃ D : List Word,
        D.length ≤ m ∧
        (∀ v ∈ D, v ∈ U) ∧
        (∀ u ∈ U, ∃ v ∈ D, selBeats f u v = true)
  | 0, U, hlen => by
      have hnil : U = [] := List.eq_nil_of_length_eq_zero (by simp only [Nat.pow_zero] at hlen; omega)
      subst hnil
      exact ⟨[], Nat.le_refl 0, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | m + 1, [], _ =>
      ⟨[], Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | m + 1, u0 :: us, hlen => by
      let U := u0 :: us
      have hne : U ≠ [] := List.cons_ne_nil u0 us
      have hsum := two_mul_countP_sum_ge (selBeats f) (selBeats_refl hf) (selBeats_total hf) U
      have hsum2 : U.length * (U.length + 1) ≤
          (U.map fun v => 2 * U.countP (fun u => selBeats f u v)).sum := by
        have hmul : ∀ xs : List Nat, 2 * xs.sum = (xs.map (2 * ·)).sum := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, List.sum_cons]; omega
        simpa [hmul, List.map_map, Function.comp_def] using hsum
      obtain ⟨v, hvU, hvdeg⟩ :=
        exists_elem_ge_avg (fun v => 2 * U.countP (fun u => selBeats f u v)) U hne
          (U.length + 1) hsum2
      let U' := U.filter (fun u => !selBeats f u v)
      have hpart := countP_add_filter_not (fun u => selBeats f u v) U
      have hU'_lt : U'.length < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
        dsimp only [U', U] at hlen hpart hvdeg ⊢
        omega
      obtain ⟨D', hD'_len, hD'_sub, hD'_cov⟩ := tournament_dominating_set hf m U' hU'_lt
      refine ⟨v :: D', by simp; omega, fun w hw => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact hvU
        · exact (List.mem_filter.mp (hD'_sub w hw')).1
      · cases hb : selBeats f u v with
        | true => exact ⟨v, List.mem_cons_self .., hb⟩
        | false =>
            have hu' : u ∈ U' := List.mem_filter.mpr ⟨hu, by simp [hb]⟩
            obtain ⟨w, hwD', hbw⟩ := hD'_cov u hu'
            exact ⟨w, List.mem_cons_of_mem _ hwD', hbw⟩

/-- **Slice Dominating-Set Theorem (`pselective_dominating_set_slice`):** for every selector `f` of
`A` and input length `n`, there exists a list `D` of at most `n + 1` members of `A ∩ {0,1}^n`
that completely decides `A` on `{0,1}^n` via `D.any (selBeats f x)`. -/
theorem pselective_dominating_set_slice {f : Word → Word → Word} {A : Word → Bool}
    (hf : IsSelector f A) (n : Nat) :
    ∃ D : List Word,
      D.length ≤ n + 1 ∧
      (∀ v ∈ D, v.length = n ∧ A v = true) ∧
      (∀ x : Word, x.length = n → A x = D.any (fun v => selBeats f x v)) := by
  let UA := (wordsOfLen n).filter A
  have hUA_lt : UA.length < 2 ^ (n + 1) := by
    have hle : UA.length ≤ (wordsOfLen n).length := List.length_filter_le A (wordsOfLen n)
    rw [wordsOfLen_length] at hle
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  obtain ⟨D, hD_len, hD_sub, hD_cov⟩ := tournament_dominating_set hf (n + 1) UA hUA_lt
  have hD_mem : ∀ v ∈ D, v.length = n ∧ A v = true := fun v hv => by
    have hm := hD_sub v hv
    rw [List.mem_filter, mem_wordsOfLen_iff] at hm
    exact hm
  refine ⟨D, hD_len, hD_mem, fun x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro hAx
    have hxUA : x ∈ UA := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x).mpr hx, hAx⟩
    exact hD_cov x hxUA
  · rintro ⟨v, hvD, hbv⟩
    exact selBeats_sound hf (hD_mem v hvD).2 hbv

/-- A selector `f` for `A` is transitive (`IsTransitiveSelector f A`) when its left-selection
relation `f x y = x` is transitive on all words. -/
def IsTransitiveSelector (f : Word → Word → Word) (A : Word → Bool) : Prop :=
  IsSelector f A ∧ ∀ x y z : Word, f x y = x → f y z = y → f x z = x

/-- `minLex` is a transitive selector for every `leftCut α`. -/
theorem isTransitiveSelector_minLex_leftCut (α : Nat → Bool) :
    IsTransitiveSelector minLex (leftCut α) := by
  refine ⟨isSelector_minLex_leftCut α, fun x y z hxy hyz => ?_⟩
  have h1 : lexLe x y = true := by
    unfold minLex at hxy
    cases h : lexLe x y with
    | true => rfl
    | false =>
        rw [h] at hxy; simp only [Bool.false_eq_true, ↓reduceIte] at hxy
        rw [hxy, lexLe_refl] at h; cases h
  have h2 : lexLe y z = true := by
    unfold minLex at hyz
    cases h : lexLe y z with
    | true => rfl
    | false =>
        rw [h] at hyz; simp only [Bool.false_eq_true, ↓reduceIte] at hyz
        rw [hyz, lexLe_refl] at h; cases h
  simp [minLex, lexLe_trans h1 h2]

/-- **Single-Boundary Characterization for Transitive Selectors:** if `f` is a symmetric
transitive selector for `A` (i.e., `f x y = f y x` and `f x y = x → f y z = y → f x z = x`),
then on every length `n`, either `A ∩ {0,1}^n = ∅` or a single boundary word `w* ∈ A ∩ {0,1}^n`
decides `A` on `{0,1}^n` via `A x = (f x w* == x)`. -/
theorem transitive_pselective_single_boundary {f : Word → Word → Word} {A : Word → Bool}
    (htr : IsTransitiveSelector f A) (hsym : ∀ x y, f x y = f y x) (n : Nat) :
    (∀ x : Word, x.length = n → A x = false) ∨
      ∃ w : Word, w.length = n ∧ A w = true ∧
        ∀ x : Word, x.length = n → A x = (f x w == x) := by
  have hweak : ∀ U : List Word, U ≠ [] → ∃ w ∈ U, ∀ u ∈ U, f u w = u := by
    intro U
    induction U with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
        intro _
        cases xs with
        | nil =>
            exact ⟨x, List.mem_cons_self .., fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu; exact selector_idemp htr.1 u⟩
        | cons y ys =>
            obtain ⟨w, hw, hcov⟩ := ih (List.cons_ne_nil y ys)
            rcases (htr.1 x w).1 with hxw | hxw
            · refine ⟨w, List.mem_cons_of_mem _ hw, fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hxw
              · exact hcov u hu'
            · have hwx : f w x = w := by rw [hsym w x]; exact hxw
              refine ⟨x, List.mem_cons_self .., fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact selector_idemp htr.1 u
              · exact htr.2 u w x (hcov u hu') hwx
  let UA := (wordsOfLen n).filter A
  cases hUA : UA with
  | nil =>
      refine Or.inl fun x hx => ?_
      cases hAx : A x with
      | false => rfl
      | true =>
          have hmem : x ∈ UA := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x).mpr hx, hAx⟩
          rw [hUA] at hmem; cases hmem
  | cons u0 us =>
      have hne : UA ≠ [] := by rw [hUA]; exact List.cons_ne_nil u0 us
      obtain ⟨w, hwUA, hcov⟩ := hweak UA hne
      have hw_info : w.length = n ∧ A w = true := by
        have hm := hwUA
        rw [List.mem_filter, mem_wordsOfLen_iff] at hm
        exact hm
      refine Or.inr ⟨w, hw_info.1, hw_info.2, fun x hx => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq]
      constructor
      · intro hAx
        exact hcov x (List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n x).mpr hx, hAx⟩)
      · intro hfx
        have hmem := (htr.1 x w).2 (Or.inr hw_info.2)
        rwa [hfx] at hmem

/-- **Exact Single-Boundary Recovery for Every Left Cut:** on every length `n`, the single
`n`-bit prefix `prefixOf α n` completely decides `leftCut α` on `{0,1}^n` via
`leftCut α x = (minLex x (prefixOf α n) == x)`. -/
theorem leftCut_single_boundary (α : Nat → Bool) (n : Nat) (x : Word) (hx : x.length = n) :
    leftCut α x = (minLex x (prefixOf α n) == x) := by
  rw [leftCut_eq_lexLe_prefix, hx]
  unfold minLex
  cases h : lexLe x (prefixOf α n) with
  | true => simp
  | false =>
      have hne : prefixOf α n ≠ x := (lexLe_eq_false_implies h).2.symm
      simp [beq_eq_false_iff_ne.mpr hne]

end PNP.Selman79PSelectiveCore
