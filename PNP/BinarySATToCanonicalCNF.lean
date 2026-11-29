import PNP.RRefReflectionCore

/-!
# Polynomial-Time Binary SAT-to-Canonical-CNF Reducer (`BinarySATToCanonicalCNF`)

This module builds the constructive deterministic polynomial-time infrastructure (`CorePolyTimeFn`)
needed to translate binary-encoded SAT formulas (`encodeFormulaBin`) into canonical unary-indexed
`CNF n` instances (`encodeCNFW`), together with reusable unary arithmetic, logarithmic bound,
and pair-encoded list combinators:

1. **Unary Arithmetic, Bounds, & Comparisons (`unaryAddW`, `unaryPredW`, `unaryMulW`,
   `clog2BoundW`, `unaryLeW`):** Constructive `CorePolyTimeFn` implementations over `unary k`
   with exact specifications.
2. **Pair-Encoded List Combinators (`PairList`):** Polynomial-time `pairListReverseW`,
   `pairListConcatW`, `pairListMapW`, `pairListFlatMapW`, `natRangeW`, `mkPairsW`,
   `pairListZipIdxW`, and `pairListLenW` together with tight output-length bounds.
3. **Linear-Scan Variable Compressor (`binWordToCNFW`):** Validates `encodeFormulaBin` via
   `binScan`, extracts distinct variables into `[0..n-1]`, and preserves satisfiability
   (`binWordToCNFW_spec`).
-/

set_option maxHeartbeats 400000

namespace PNP.BinarySATToCanonicalCNF

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.RRefReflectionCore
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Unary Arithmetic, Logarithmic Bounds, and Pair-List Combinators -/

section PolyReducers

/-- Output-length polynomial bound for any `CorePolyTimeFn` word transformation. -/
theorem core_out_len_bound {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    ∃ C D : Nat, ∀ x : BWord, (f x).length ≤ C * (x.length + 1) ^ D := by
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hf
  refine ⟨w.coeff + 2, max 1 w.deg, fun x => ?_⟩
  have hlen := evalTransducer_output_length_le (w.spec x)
  have h1 : x.length + 1 ≤ (x.length + 1) ^ (max 1 w.deg) := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ (max 1 w.deg) := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have h2 : (x.length + 1) ^ w.deg ≤ (x.length + 1) ^ (max 1 w.deg) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have h3 := Nat.mul_le_mul_left w.coeff h2
  have h4 : (w.coeff + 2) * (x.length + 1) ^ (max 1 w.deg) =
      w.coeff * (x.length + 1) ^ (max 1 w.deg) +
        2 * (x.length + 1) ^ (max 1 w.deg) := by ring
  omega

/-- Single head-bit extraction preserves `CorePolyTimeFn`. -/
theorem core_headBit_bool_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem encodePairList_length_append (xs ys : List BWord) :
    (encodePairList (xs ++ ys)).length =
      (encodePairList xs).length + (encodePairList ys).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons x rest ih =>
      simp only [List.cons_append, encodePairList, pairWord_length, ih]
      omega

private theorem encodePairList_length_reverse (xs : List BWord) :
    (encodePairList xs.reverse).length = (encodePairList xs).length := by
  have hsum : ∀ a : List BWord, (encodePairList a).length =
      2 * (a.map List.length).sum + a.length := by
    intro a; induction a with
    | nil => simp [encodePairList]
    | cons z zs ih => simp [encodePairList, pairWord_length, ih]; omega
  rw [hsum, hsum, List.map_reverse, List.sum_reverse, List.length_reverse]

private theorem sndWord_length_lt_of_ne_nil {z : BWord} (hne : z ≠ []) :
    (sndWord z).length < z.length := by
  rcases hu : unpairWord z with _ | ⟨hd, tl⟩
  · have hnil : sndWord z = [] := by simp [sndWord, hu]
    rw [hnil]
    exact List.length_pos_iff.mpr hne
  · have hz : z = pairWord hd tl := by
      dsimp only [unpairWord] at hu
      rcases hp : parseUnary z with _ | ⟨n, rest⟩
      · simp [hp] at hu
      · simp only [hp] at hu
        split at hu
        · rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hps := parseUnary_sound hp
          have hln : (rest.take n).length = n := List.length_take_of_le hle
          simp only [pairWord, hln]
          rw [hps, List.append_assoc, List.take_append_drop]
        · simp at hu
    have hs : sndWord z = tl := by simp [sndWord, hu]
    rw [hs]
    conv_rhs => rw [hz]
    rw [pairWord_length]
    omega

private theorem pairWord_rem_length_eq {z hd tl : BWord} (hu : unpairWord z = some (hd, tl)) :
    z.length = 2 * hd.length + tl.length + 1 := by
  dsimp only [unpairWord] at hu
  rcases hp : parseUnary z with _ | ⟨n, r⟩
  · simp [hp] at hu
  · simp only [hp] at hu
    split at hu
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have hln : (r.take n).length = n := List.length_take_of_le hle
      have hps := parseUnary_sound hp
      conv_lhs => rw [hps, ← List.take_append_drop n r]
      simp only [List.length_append, unary_length, hln]
      omega
    · simp at hu

/-- Injectivity of canonical `unary` encodings. -/
theorem unary_inj {a b : Nat} (h : unary a = unary b) : a = b := by
  have := congrArg List.length h
  simp only [unary_length] at this
  omega

/-- Unary addition on `unary` encodings. -/
def unaryAddW (a b : BWord) : BWord :=
  List.replicate (a.tail.length * 1) true ++ b

/-- Tail length of `unary n` equals `n`. -/
@[simp] theorem unary_tail_length (n : Nat) : (unary n).tail.length = n := by
  cases n with
  | zero => rfl
  | succ k => simp [unary, List.replicate_succ]

/-- Exact correctness of `unaryAddW` on canonical `unary` numerals. -/
@[simp] theorem unaryAddW_eq (a b : Nat) :
    unaryAddW (unary a) (unary b) = unary (a + b) := by
  dsimp only [unaryAddW]
  rw [unary_tail_length, Nat.mul_one]
  simp only [unary, ← List.append_assoc, ← List.replicate_add, Nat.add_comm a b]

/-- `unaryAddW` preserves `CorePolyTimeFn`. -/
theorem core_unaryAdd_of {f g : BWord → BWord}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => unaryAddW (f x) (g x)) :=
  core_append (core_unaryLenMul (core_tailW_of hf) (core_const [true])) hg

/-- Unary predecessor on `unary` encodings. -/
def unaryPredW (a : BWord) : BWord :=
  if a.tail.isEmpty then [false] else a.tail

/-- Exact correctness of `unaryPredW` on canonical `unary` numerals. -/
@[simp] theorem unaryPredW_eq (a : Nat) : unaryPredW (unary a) = unary (a - 1) := by
  cases a with
  | zero => rfl
  | succ k =>
      dsimp only [unaryPredW, unary, List.replicate_succ, List.cons_append, List.tail_cons]
      cases k <;> simp [List.replicate_succ]

/-- `unaryPredW` preserves `CorePolyTimeFn`. -/
theorem core_unaryPred_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryPredW (f x)) := by
  refine (core_ite (core_isNil_of (core_tailW_of hf)) (core_const [false])
    (core_tailW_of hf)).of_eq fun x => ?_
  dsimp only [unaryPredW]
  cases (f x).tail <;> rfl

/-- Unary multiplication on `unary` encodings. -/
def unaryMulW (a b : BWord) : BWord :=
  List.replicate (a.tail.length * b.tail.length) true ++ [false]

/-- Exact correctness of `unaryMulW` on canonical `unary` numerals. -/
@[simp] theorem unaryMulW_eq (a b : Nat) :
    unaryMulW (unary a) (unary b) = unary (a * b) := by
  simp [unaryMulW, unary]

/-- `unaryMulW` preserves `CorePolyTimeFn`. -/
theorem core_unaryMul_of {f g : BWord → BWord}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => unaryMulW (f x) (g x)) :=
  core_append (core_unaryLenMul (core_tailW_of hf) (core_tailW_of hg)) (core_const [false])

private def unaryDiv2Step (st : BWord) : BWord :=
  let rem := fstWord st
  let pa := sndWord st
  let par := fstWord pa
  let acc := sndWord pa
  match rem with
  | [] => st
  | true :: rest =>
      if par == [true] then pairWord rest (pairWord [false] (true :: acc))
      else pairWord rest (pairWord [true] acc)
  | false :: rest => pairWord rest (pairWord par acc)

private def unaryDiv2W (w : BWord) : BWord :=
  sndWord (sndWord (w.foldl (fun st _ => unaryDiv2Step st)
    (pairWord w (pairWord [false] [false]))))

private theorem unaryDiv2W_eq (n : Nat) : unaryDiv2W (unary n) = unary (n / 2) := by
  dsimp only [unaryDiv2W]
  have hfold : ∀ (k : Nat) (par : Bool) (m : Nat) (rem suf : BWord),
      suf.length = k + 1 →
      suf.foldl (fun st _ => unaryDiv2Step st)
        (pairWord (List.replicate k true ++ [false] ++ rem) (pairWord [par] (unary m))) =
      pairWord rem (pairWord [xor par (k % 2 == 1)]
        (unary (m + (k + (if par then 1 else 0)) / 2))) := by
    intro k
    induction k with
    | zero =>
        intro par m rem suf hsuf
        rcases suf with _ | ⟨b, _ | _⟩
        · simp at hsuf
        · simp only [List.foldl_cons, List.foldl_nil, unaryDiv2Step, List.replicate_zero,
            List.nil_append, List.singleton_append, fstWord_pairWord, sndWord_pairWord]
          cases par <;> rfl
        · simp at hsuf
    | succ k ih =>
        intro par m rem suf hsuf
        cases suf with
        | nil => simp at hsuf
        | cons _ suf' =>
            simp only [List.length_cons] at hsuf
            have hstep : unaryDiv2Step (pairWord (List.replicate (k + 1) true ++ [false] ++ rem)
                (pairWord [par] (unary m))) =
                if par then pairWord (List.replicate k true ++ [false] ++ rem)
                  (pairWord [false] (unary (m + 1)))
                else pairWord (List.replicate k true ++ [false] ++ rem)
                  (pairWord [true] (unary m)) := by
              dsimp only [unaryDiv2Step]
              simp only [fstWord_pairWord, sndWord_pairWord, List.replicate_succ, List.cons_append]
              cases par
              · simp
              · have htu : true :: unary m = unary (m + 1) := by simp [unary, List.replicate_succ]
                simp [htu]
            rw [List.foldl_cons, hstep]
            cases par
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ih true m rem suf' (by omega)]
              have hpar : (true ^^ (k % 2 == 1)) = (false ^^ ((k + 1) % 2 == 1)) := by
                rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
              have hdiv : m + (k + 1) / 2 = m + (k + 1 + 0) / 2 := by omega
              simp only [↓reduceIte]
              rw [hpar, hdiv]
            · simp only [↓reduceIte]
              rw [ih false (m + 1) rem suf' (by omega)]
              have hpar : (false ^^ (k % 2 == 1)) = (true ^^ ((k + 1) % 2 == 1)) := by
                rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
              have hdiv : m + 1 + (k + 0) / 2 = m + (k + 1 + 1) / 2 := by omega
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hpar, hdiv]
  have h0 := hfold n false 0 [] (unary n) (unary_length n)
  simp only [List.append_nil, Bool.false_xor, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at h0
  have h1 : pairWord (unary n) (pairWord [false] [false]) =
      pairWord (List.replicate n true ++ [false]) (pairWord [false] (unary 0)) := rfl
  rw [h1, h0, sndWord_pairWord, sndWord_pairWord, Nat.add_zero]

private theorem core_unaryDiv2_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryDiv2W (f x)) := by
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hf
  let stepFn : Bool → BWord → BWord → BWord := fun _ st _ => unaryDiv2Step st
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_rem := core_fst_of p_st
    let p_pa := core_snd_of p_st
    let p_par := core_fst_of p_pa
    let p_acc := core_snd_of p_pa
    let p_rest := core_tailW_of p_rem
    refine (core_ite (core_isNil_of p_rem) p_st
      (core_ite (core_headBit_bool_of p_rem)
        (core_ite (core_eq p_par (core_const [true]))
          (core_pair p_rest (core_pair (core_const [false]) (core_consBit_of p_acc true)))
          (core_pair p_rest (core_pair (core_const [true]) p_acc)))
        (core_pair p_rest (core_pair p_par p_acc)))).of_eq fun p => ?_
    dsimp only [stepFn, unaryDiv2Step]
    cases hrem : fstWord (fstWord (sndWord p)) with
    | nil => simp
    | cons b bs =>
        cases b
        · simp
        · cases fstWord (sndWord (fstWord (sndWord p))) == [true] <;> simp
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const (pairWord [false] [false]))) hstep
    (fun u st => ∃ rem par acc, st = pairWord rem (pairWord [par] acc) ∧
      rem.length + acc.length ≤ (f u).length + 1)
    (2 * Cf + 8) Df
    (fun u => ⟨f u, false, [false], rfl, by simp⟩)
    (fun u _ st ⟨rem, par, acc, hst, hle⟩ => by
      subst hst
      have h1 := hCf u
      have hp : 1 ≤ (u.length + 1) ^ Df := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlen : (pairWord rem (pairWord [par] acc)).length ≤ (2 * Cf + 8) * (u.length + 1) ^ Df := by
        rw [pairWord_length, pairWord_length]; simp only [List.length_singleton]
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hlen, ?_⟩
      dsimp only [stepFn, unaryDiv2Step]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], par, acc, rfl, hle⟩
      | cons b rest =>
          cases b
          · exact ⟨rest, par, acc, rfl, by simp only [List.length_cons] at hle ⊢; omega⟩
          · cases par
            · exact ⟨rest, true, acc, by simp, by simp only [List.length_cons] at hle ⊢; omega⟩
            · exact ⟨rest, false, true :: acc, by simp, by simp only [List.length_cons] at hle ⊢; omega⟩)
  exact core_snd_of (core_snd_of hloop)

private def clog2Step (rem : BWord) (cnt : BWord) : BWord :=
  if rem.tail.isEmpty then pairWord rem cnt
  else pairWord (unaryDiv2W rem) (true :: cnt)

/-- Unary encoding of an explicit logarithmic upper bound `k ≥ 1` satisfying `xs.length + 2 < 2 ^ k`. -/
def clog2BoundW (xs : BWord) : BWord :=
  sndWord ((true :: true :: xs).foldl (fun st _ =>
    clog2Step (fstWord st) (sndWord st))
    (pairWord (true :: true :: List.replicate xs.length true ++ [false]) [false]))

/-- Exact logarithmic bound proved by `clog2BoundW xs`. -/
theorem clog2BoundW_spec (xs : BWord) :
    ∃ k : Nat, clog2BoundW xs = unary k ∧ 1 ≤ k ∧ k ≤ Nat.log2 (xs.length + 2) + 1 ∧
      xs.length + 2 < 2 ^ k := by
  dsimp only [clog2BoundW]
  have hinv : ∀ (steps r c : Nat),
      (List.replicate steps true).foldl (fun st _ => clog2Step (fstWord st) (sndWord st))
        (pairWord (unary r) (unary c)) =
      if steps = 0 then pairWord (unary r) (unary c)
      else if r = 0 then pairWord (unary 0) (unary c)
      else pairWord (unary (r / 2 ^ (min steps (Nat.log2 r + 1))))
        (unary (c + min steps (Nat.log2 r + 1))) := by
    intro steps
    induction steps with
    | zero => intro r c; simp
    | succ s ih =>
        intro r c
        rw [List.replicate_succ, List.foldl_cons]
        have hstep_r : clog2Step (fstWord (pairWord (unary r) (unary c)))
            (sndWord (pairWord (unary r) (unary c))) =
            if r = 0 then pairWord (unary 0) (unary c)
            else pairWord (unary (r / 2)) (unary (c + 1)) := by
          dsimp only [clog2Step]
          rw [fstWord_pairWord, sndWord_pairWord]
          cases r with
          | zero => simp [unary]
          | succ m =>
              have hne : ((unary (m + 1)).tail).isEmpty = false := by
                simp [unary, List.replicate_succ]
              have htu : true :: unary c = unary (c + 1) := by simp [unary, List.replicate_succ]
              simp [hne, unaryDiv2W_eq, htu]
        rw [hstep_r]
        cases r with
        | zero =>
            simp only [↓reduceIte, Nat.succ_ne_zero]
            simpa using ih 0 c
        | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hrec := ih ((m + 1) / 2) (c + 1)
            rw [hrec]
            by_cases hs0 : s = 0
            · subst hs0
              simp [Nat.log2]
            · by_cases hm0 : m = 0
              · subst hm0
                have hl1 : Nat.log2 (0 + 1) = 0 := by decide
                have hm1 : min (s + 1) (0 + 1) = 1 := by omega
                simp only [hs0, ↓reduceIte, hl1, hm1, Nat.pow_one]
              · have hdiv_pos : (m + 1) / 2 ≠ 0 := by omega
                have hlog : Nat.log2 (m + 1) = Nat.log2 ((m + 1) / 2) + 1 := by
                  rw [Nat.log2_def]; simp [Nat.succ_le_succ (Nat.pos_of_ne_zero hm0)]
                simp only [hs0, ↓reduceIte, hdiv_pos, hlog]
                have hmin : min (s + 1) (Nat.log2 ((m + 1) / 2) + 1 + 1) =
                    min s (Nat.log2 ((m + 1) / 2) + 1) + 1 := by omega
                rw [hmin, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul,
                  Nat.add_assoc, Nat.add_comm 1]
  have hmap : ∀ (l : List Bool) (init : BWord),
      l.foldl (fun st _ => clog2Step (fstWord st) (sndWord st)) init =
      (List.replicate l.length true).foldl (fun st _ => clog2Step (fstWord st) (sndWord st)) init := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ bs ih => intro init; simp only [List.foldl_cons, List.length_cons, List.replicate_succ, ih]
  rw [hmap]
  have hinit : true :: true :: List.replicate xs.length true ++ [false] = unary (xs.length + 2) := by
    simp [unary, List.replicate_succ]
  rw [hinit, show ([false] : BWord) = unary 0 from rfl, hinv]
  have hlpos : (true :: true :: xs).length ≠ 0 := by simp
  have hnz : xs.length + 2 ≠ 0 := by omega
  simp only [hlpos, ↓reduceIte, hnz, Nat.zero_add, sndWord_pairWord]
  have hlog_le : Nat.log2 (xs.length + 2) + 1 ≤ (true :: true :: xs).length := by
    have hlog_lt : Nat.log2 (xs.length + 2) < xs.length + 2 := by
      clear * -
      generalize hN : xs.length + 2 = N
      have hNpos : 2 ≤ N := by omega
      clear hN
      induction N using Nat.strongRecOn with
      | ind N ih =>
          rw [Nat.log2_def]
          split_ifs
          · by_cases h4 : N < 4
            · have : N / 2 = 1 := by omega
              have h1 : Nat.log2 1 = 0 := by decide
              rw [this, h1]; omega
            · have hlt2 := ih (N / 2) (by omega) (by omega)
              omega
    simp only [List.length_cons]; omega
  rw [Nat.min_eq_right hlog_le]
  refine ⟨Nat.log2 (xs.length + 2) + 1, rfl, by omega, le_refl _, ?_⟩
  clear * -
  generalize hN : xs.length + 2 = N
  clear hN
  induction N using Nat.strongRecOn with
  | ind N ih =>
      rw [Nat.log2_def]
      split_ifs with h
      · have hlt := ih (N / 2) (by omega)
        rw [Nat.pow_succ', Nat.mul_comm 2]
        omega
      · simp at h
        rw [Nat.zero_add, Nat.pow_one]
        omega

/-- `clog2BoundW` is computable in polynomial time (`CorePolyTimeFn`). -/
theorem core_clog2BoundW : CorePolyTimeFn clog2BoundW := by
  let xsFn : BWord → BWord := fun x => true :: true :: x
  let initFn : BWord → BWord := fun x =>
    pairWord (true :: true :: List.replicate x.length true ++ [false]) [false]
  have hxs : CorePolyTimeFn xsFn := core_consBit_of (core_consBit_of core_id true) true
  have hrep : CorePolyTimeFn (fun x : BWord => List.replicate x.length true) := by
    simpa using core_unaryLenMul core_id (core_const [true])
  have hinit : CorePolyTimeFn initFn :=
    core_pair (core_consBit_of (core_consBit_of (core_append hrep (core_const [false])) true) true)
      (core_const [false])
  let stepFn : Bool → BWord → BWord → BWord := fun _ st _ => clog2Step (fstWord st) (sndWord st)
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_rem := core_fst_of p_st
    let p_cnt := core_snd_of p_st
    refine (core_ite (core_isNil_of (core_tailW_of p_rem))
      (core_pair p_rem p_cnt)
      (core_pair (core_unaryDiv2_of p_rem) (core_consBit_of p_cnt true))).of_eq fun p => ?_
    dsimp only [stepFn, clog2Step]
    cases (fstWord (fstWord (sndWord p))).tail <;> rfl
  have hloop := core_loopBits_bounded hxs hinit hstep
    (fun u st => ∃ r c, st = pairWord (unary r) (unary c) ∧
      r + c ≤ u.length + 2)
    10 1
    (fun u => ⟨u.length + 2, 0, by simp [initFn, unary, List.replicate_succ], le_refl _⟩)
    (fun u _ st ⟨r, c, hst, hrc⟩ => by
      subst hst
      have hbd : (pairWord (unary r) (unary c)).length ≤ 10 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, unary_length, unary_length, Nat.pow_one]; omega
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn, clog2Step]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases r with
      | zero =>
          simp only [unary, List.replicate_zero, List.nil_append, List.tail_cons,
            List.isEmpty_nil, ↓reduceIte]
          exact ⟨0, c, rfl, hrc⟩
      | succ m =>
          have hne : ((unary (m + 1)).tail).isEmpty = false := by
            simp [unary, List.replicate_succ]
          simp only [hne, Bool.false_eq_true, ↓reduceIte, unaryDiv2W_eq]
          have htu : true :: unary c = unary (c + 1) := by simp [unary, List.replicate_succ]
          rw [htu]
          exact ⟨(m + 1) / 2, c + 1, rfl, by omega⟩)
  exact core_snd_of hloop

private theorem pair_len_le_self {z : BWord} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  rcases hu : unpairWord z with _ | ⟨a, b⟩
  · simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil]
    cases z with
    | nil => exact absurd rfl hz
    | cons _ _ => simp
  · have hu' := hu
    simp only [unpairWord] at hu'
    rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
    · rw [hp] at hu'; simp at hu'
    · rw [hp] at hu'; dsimp only at hu'
      split_ifs at hu' with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
      rcases hu' with ⟨rfl, rfl⟩
      have hz' := SATCertificate.parseUnary_sound hp
      simp only [fstWord, sndWord, hu, Option.getD_some]
      rw [hz', List.length_append, SATCertificate.unary_length, List.length_take,
        List.length_drop, Nat.min_eq_left hle]
      omega

/-- General bounded fold over a pair-encoded list with accumulator state and auxiliary parameter `u`. -/
def pairListStateFoldl (itemStep : BWord → BWord → BWord → BWord)
    (xsW init u : BWord) : BWord :=
  sndWord (xsW.foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
    (pairWord xsW init))

/-- Exact `List.foldl` semantics of `pairListStateFoldl` on `encodePairList xs`. -/
theorem pairListStateFoldl_encode (itemStep : BWord → BWord → BWord → BWord)
    (xs : List BWord) (init u : BWord) :
    pairListStateFoldl itemStep (encodePairList xs) init u =
      xs.foldl (fun st item => itemStep item st u) init := by
  dsimp only [pairListStateFoldl]
  have hgen : ∀ (ys : List BWord) (st : BWord) (bits : BWord), ys.length ≤ bits.length →
      bits.foldl (fun acc _ =>
        let rem := fstWord acc
        let st' := sndWord acc
        if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st' u))
        (pairWord (encodePairList ys) st) =
      pairWord [] (ys.foldl (fun acc item => itemStep item acc u) st) := by
    intro ys
    induction ys with
    | nil =>
        intro st bits _
        induction bits with
        | nil => rfl
        | cons _ bs ih =>
            simp only [List.foldl_cons, encodePairList, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            exact ih (Nat.zero_le _)
    | cons y rest ih =>
        intro st bits hlen
        cases bits with
        | nil => simp at hlen
        | cons _ bs =>
            simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
            simp only [List.foldl_cons, encodePairList, fstWord_pairWord, sndWord_pairWord]
            have hne : (pairWord y (encodePairList rest)).isEmpty = false := by
              have hpos : 0 < (pairWord y (encodePairList rest)).length := by
                rw [pairWord_length]; omega
              cases hw : pairWord y (encodePairList rest) with
              | nil => rw [hw] at hpos; cases hpos
              | cons _ _ => rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih (itemStep y st u) bs hlen
  rw [hgen xs init (encodePairList xs) (length_le_encodePairList xs), sndWord_pairWord]

/-- Congruence lemma for `pairListStateFoldl`. -/
theorem pairListStateFoldl_congr {s₁ s₂ : BWord → BWord → BWord → BWord}
    {xsW init u₁ u₂ : BWord} (h : ∀ item st, s₁ item st u₁ = s₂ item st u₂) :
    pairListStateFoldl s₁ xsW init u₁ = pairListStateFoldl s₂ xsW init u₂ := by
  dsimp only [pairListStateFoldl]
  congr 1
  generalize pairWord xsW init = acc
  induction xsW generalizing acc with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.foldl_cons]
      split_ifs
      · exact ih acc
      · rw [h]; exact ih _

/-- General invariant-based polynomial-time combinator for `pairListStateFoldl`. -/
theorem core_pairListStateFoldl {xsFn initFn : BWord → BWord}
    {itemStep : BWord → BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : BWord → BWord → Nat → Prop) (cB kB : Nat)
    (hP0 : ∀ u, P u (initFn u) (xsFn u).length)
    (hPbound : ∀ u st remLen, remLen ≤ (xsFn u).length → P u st remLen →
      st.length ≤ cB * (u.length + 1) ^ kB)
    (hPstep : ∀ u item st remLen remNext,
      2 * item.length + remNext + 1 ≤ remLen → remLen ≤ (xsFn u).length → P u st remLen →
        P u (itemStep item st u) remNext) :
    CorePolyTimeFn (fun u => pairListStateFoldl itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  let kM := max Dx kB
  let CM := 2 * Cx + cB + 2
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    have hnext := core_comp hstep (core_pair (core_fst_of p_rem) (core_pair p_st p_u))
    exact (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) hnext)).of_eq fun p => by
      dsimp only [loopStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hfold := core_loopBits_bounded hxs (core_pair hxs hinit) hloopStep
    (fun u acc => ∃ rem st, acc = pairWord rem st ∧ rem.length ≤ (xsFn u).length ∧ P u st rem.length)
    CM kM
    (fun u => ⟨xsFn u, initFn u, rfl, Nat.le_refl _, hP0 u⟩)
    (fun u _ acc ⟨rem, st, ha, hrem, hP⟩ => by
      subst ha
      have hst_len := hPbound u st rem.length hrem hP
      have hrem_b : rem.length ≤ Cx * (u.length + 1) ^ kM :=
        le_trans hrem (le_trans (hCx u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
      have hst_b : st.length ≤ cB * (u.length + 1) ^ kM :=
        le_trans hst_len (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ kM := Nat.pow_pos (Nat.succ_pos _)
      have hlen_eq : (2 * Cx + cB + 2) * (u.length + 1) ^ kM =
          2 * (Cx * (u.length + 1) ^ kM) + cB * (u.length + 1) ^ kM + 2 * (u.length + 1) ^ kM := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      refine ⟨?_, ?_⟩
      · simp only [CM, pairWord_length, hlen_eq]; omega
      · cases rem with
        | nil => exact ⟨[], st, rfl, Nat.zero_le _, hP⟩
        | cons b bs =>
            dsimp only [loopStep]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            have hlt := pair_len_le_self (z := b :: bs) (by simp)
            have hnext_le : (sndWord (b :: bs)).length ≤ (xsFn u).length := by omega
            exact ⟨sndWord (b :: bs), itemStep (fstWord (b :: bs)) st u, rfl, hnext_le,
              hPstep u (fstWord (b :: bs)) st (b :: bs).length (sndWord (b :: bs)).length hlt hrem hP⟩)
  exact core_snd_of hfold

private theorem core_pairListLinearFoldl {xsFn initFn : BWord → BWord}
    {itemStep : BWord → BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (A B D : Nat)
    (hlen : ∀ u item st, (itemStep item st u).length ≤ st.length + A * item.length + B * (u.length + 1) ^ D) :
    CorePolyTimeFn (fun u => pairListStateFoldl itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound hinit
  let kB := max Di (D + Dx)
  let cB := Ci + (2 * A + B) * Cx
  let W : BWord → Nat := fun u => 2 * A + B * (u.length + 1) ^ D
  refine core_pairListStateFoldl hxs hinit hstep
    (fun u st remLen => st.length + W u * remLen ≤ (initFn u).length + W u * (xsFn u).length)
    cB kB
    (fun _ => le_refl _)
    (fun u st remLen _ hP => by
      have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.pow_pos (Nat.succ_pos _)
      have hi : (initFn u).length ≤ Ci * (u.length + 1) ^ kB :=
        le_trans (hCi u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hx : (xsFn u).length ≤ Cx * (u.length + 1) ^ Dx := hCx u
      have hw : W u * (xsFn u).length ≤ (2 * A + B) * Cx * (u.length + 1) ^ kB := by
        have hWu : W u ≤ (2 * A + B) * (u.length + 1) ^ D := by
          dsimp only [W]
          have hD : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
          rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hD) (le_refl _)
        have hm := Nat.mul_le_mul hWu hx
        rw [Nat.mul_assoc, Nat.mul_left_comm ((u.length + 1) ^ D) Cx, ← Nat.mul_assoc, ← Nat.pow_add] at hm
        exact le_trans hm (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hsum : (initFn u).length + W u * (xsFn u).length ≤ cB * (u.length + 1) ^ kB := by
        dsimp only [cB]
        calc (initFn u).length + W u * (xsFn u).length
            ≤ Ci * (u.length + 1) ^ kB + (2 * A + B) * Cx * (u.length + 1) ^ kB :=
                Nat.add_le_add hi hw
          _ = (Ci + (2 * A + B) * Cx) * (u.length + 1) ^ kB := by
                rw [← Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt _ hP => by
      have hitem := hlen u item st
      have hdiff1 : 2 * item.length + 1 ≤ remLen - remNext := by omega
      have hdiff2 : W u * remLen = W u * (remLen - remNext) + W u * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hstepW : A * item.length + B * (u.length + 1) ^ D ≤ W u * (remLen - remNext) := by
        have hm : W u * (2 * item.length + 1) ≤ W u * (remLen - remNext) :=
          Nat.mul_le_mul_left (W u) hdiff1
        have hW1 : W u * (2 * item.length + 1) = W u * (2 * item.length) + W u := by
          rw [Nat.mul_add, Nat.mul_one]
        have hA : A * item.length ≤ W u * (2 * item.length) := by
          have h1 : A * item.length ≤ A * (2 * item.length) :=
            Nat.mul_le_mul_left A (by omega)
          have h2 : A * (2 * item.length) ≤ W u * (2 * item.length) :=
            Nat.mul_le_mul_right (2 * item.length) (by dsimp only [W]; omega)
          exact le_trans h1 h2
        have hB : B * (u.length + 1) ^ D ≤ W u := by dsimp only [W]; omega
        omega
      omega)

/-- Reverse a pair-encoded list of `BWord` items. -/
def pairListReverseW (xsW : BWord) : BWord :=
  pairListStateFoldl (fun item st _ => pairWord item st) xsW [] []

/-- Exact list-reversal behavior of `pairListReverseW` on `encodePairList`. -/
theorem pairListReverseW_encode (xs : List BWord) :
    pairListReverseW (encodePairList xs) = encodePairList xs.reverse := by
  dsimp only [pairListReverseW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairWord item st) (encodePairList bs) =
        encodePairList (as.reverse ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih (a :: bs)
  simpa [encodePairList] using hgen xs []

/-- Output-length preservation for `pairListReverseW`. -/
theorem pairListReverseW_length_le (xsW : BWord) :
    (pairListReverseW xsW).length ≤ xsW.length := by
  dsimp only [pairListReverseW, pairListStateFoldl]
  have hgen : ∀ (bits rem st : BWord), st.length + rem.length ≤ xsW.length →
      (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (pairWord (fstWord r) s))
        (pairWord rem st))).length ≤ xsW.length := by
    intro bits
    induction bits with
    | nil =>
        intro rem st hle
        rw [List.foldl_nil, sndWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem st hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (z := b :: br) (by simp)
            rw [pairWord_length]
            omega
  exact hgen xsW xsW [] (by simp)

/-- `pairListReverseW` preserves `CorePolyTimeFn`. -/
theorem core_pairListReverseW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => pairListReverseW (f x)) := by
  let step : BWord → BWord → BWord → BWord := fun item st _ => pairWord item st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair core_fst (core_fst_of core_snd)).of_eq fun _ => rfl
  have hbase := core_pairListLinearFoldl hf (core_const []) hstep 2 1 0 (fun _ item st => by
    dsimp only [step]; rw [pairWord_length]; simp; omega)
  exact hbase.of_eq fun _ => rfl

/-- Concatenate two pair-encoded lists of `BWord` items. -/
def pairListConcatW (xsW ysW : BWord) : BWord :=
  pairListStateFoldl (fun item st _ => pairWord item st) (pairListReverseW xsW) ysW []

/-- Exact append behavior of `pairListConcatW` on `encodePairList`. -/
theorem pairListConcatW_encode (xs ys : List BWord) :
    pairListConcatW (encodePairList xs) (encodePairList ys) = encodePairList (xs ++ ys) := by
  dsimp only [pairListConcatW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairWord item st) (encodePairList bs) =
        encodePairList (as.reverse ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih (a :: bs)
  rw [hgen xs.reverse ys, List.reverse_reverse]

/-- Additive output-length bound for `pairListConcatW`. -/
theorem pairListConcatW_length_le (xsW ysW : BWord) :
    (pairListConcatW xsW ysW).length ≤ xsW.length + ysW.length := by
  dsimp only [pairListConcatW, pairListStateFoldl]
  have hrev := pairListReverseW_length_le xsW
  have hgen : ∀ (bits rem st : BWord), st.length + rem.length ≤ xsW.length + ysW.length →
      (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (pairWord (fstWord r) s))
        (pairWord rem st))).length ≤ xsW.length + ysW.length := by
    intro bits
    induction bits with
    | nil => intro rem st hle; rw [List.foldl_nil, sndWord_pairWord]; omega
    | cons _ bs ih =>
        intro rem st hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (z := b :: br) (by simp)
            rw [pairWord_length]
            omega
  exact hgen (pairListReverseW xsW) (pairListReverseW xsW) ysW (by omega)

/-- `pairListConcatW` preserves `CorePolyTimeFn`. -/
theorem core_pairListConcatW_of {f g : BWord → BWord}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => pairListConcatW (f x) (g x)) := by
  let step : BWord → BWord → BWord → BWord := fun item st _ => pairWord item st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair core_fst (core_fst_of core_snd)).of_eq fun _ => rfl
  have hbase := core_pairListLinearFoldl (core_pairListReverseW_of hf) hg hstep 2 1 0
    (fun _ item st => by dsimp only [step]; rw [pairWord_length]; simp; omega)
  exact hbase.of_eq fun _ => rfl

/-- Map `f · u` over a pair-encoded list `xsW`. -/
def pairListMapW (f : BWord → BWord → BWord) (xsW u : BWord) : BWord :=
  pairListReverseW (pairListStateFoldl (fun item st u => pairWord (f item u) st) xsW [] u)

/-- Exact `List.map` semantics of `pairListMapW` on `encodePairList`. -/
theorem pairListMapW_encode (f : BWord → BWord → BWord) (xs : List BWord) (u : BWord) :
    pairListMapW f (encodePairList xs) u = encodePairList (xs.map fun item => f item u) := by
  dsimp only [pairListMapW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairWord (f item u) st) (encodePairList bs) =
        encodePairList ((as.map fun item => f item u).reverse ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ih (f a u :: bs)
  rw [show ([] : BWord) = encodePairList [] from rfl, hgen xs []]
  simp only [List.append_nil, pairListReverseW_encode, List.reverse_reverse]

/-- Linear-in-item `CorePolyTimeFn` combinator for `pairListMapW`. -/
theorem core_pairListMapW_of {xsFn : BWord → BWord} {f : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)))
    (A B D : Nat)
    (hlen : ∀ u item, (f item u).length ≤ A * item.length + B * (u.length + 1) ^ D) :
    CorePolyTimeFn (fun u => pairListMapW f (xsFn u) u) := by
  let step : BWord → BWord → BWord → BWord := fun item st u => pairWord (f item u) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp hf (core_pair core_fst (core_snd_of core_snd)))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hfold := core_pairListLinearFoldl hxs (core_const []) hstep (2 * A) (2 * B + 1) D
    (fun u item st => by
      dsimp only [step]
      rw [pairWord_length]
      have hfi := hlen u item
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have h2A : 2 * (A * item.length) = (2 * A) * item.length := (Nat.mul_assoc 2 A _).symm
      have h2B : 2 * (B * (u.length + 1) ^ D) = (2 * B) * (u.length + 1) ^ D :=
        (Nat.mul_assoc 2 B _).symm
      rw [Nat.add_mul, Nat.one_mul]
      omega)
  exact (core_pairListReverseW_of hfold).of_eq fun _ => rfl

/-- Flat-map `g · u` over a pair-encoded list `xsW`. -/
def pairListFlatMapW (g : BWord → BWord → BWord) (xsW u : BWord) : BWord :=
  pairListStateFoldl (fun item st u => pairListConcatW (g item u) st) (pairListReverseW xsW) [] u

/-- Exact `List.flatMap` semantics of `pairListFlatMapW` on `encodePairList`. -/
theorem pairListFlatMapW_encode (g : BWord → BWord → BWord) (gs : BWord → BWord → List BWord)
    (hg : ∀ item u, g item u = encodePairList (gs item u))
    (xs : List BWord) (u : BWord) :
    pairListFlatMapW g (encodePairList xs) u = encodePairList (xs.flatMap fun item => gs item u) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap fun item => gs item u) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [hg a u, pairListConcatW_encode]
        exact ih (gs a u ++ bs)
  rw [show ([] : BWord) = encodePairList [] from rfl, hgen xs.reverse [],
    List.reverse_reverse, List.append_nil]

/-- Linear-in-item `CorePolyTimeFn` combinator for `pairListFlatMapW`. -/
theorem core_pairListFlatMapW_of {xsFn : BWord → BWord} {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn)
    (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p)))
    (A B D : Nat)
    (hlen : ∀ u item, (g item u).length ≤ A * item.length + B * (u.length + 1) ^ D) :
    CorePolyTimeFn (fun u => pairListFlatMapW g (xsFn u) u) := by
  let step : BWord → BWord → BWord → BWord := fun item st u => pairListConcatW (g item u) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of (core_comp hg (core_pair core_fst (core_snd_of core_snd)))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hbase := core_pairListLinearFoldl (core_pairListReverseW_of hxs) (core_const []) hstep A B D
    (fun u item st => by
      dsimp only [step]
      have hc := pairListConcatW_length_le (g item u) st
      have hgi := hlen u item
      omega)
  exact hbase.of_eq fun _ => rfl

private def natRangeStep (st : BWord) : BWord :=
  match fstWord st with
  | [] => st
  | true :: rest =>
      pairWord rest (pairWord (true :: fstWord (sndWord st)) (pairWord (fstWord (sndWord st)) (sndWord (sndWord st))))
  | false :: rest => pairWord rest (sndWord st)

/-- Pair-encoded list `[unary 0, ..., unary (n - 1)]` from `unary n`. -/
def natRangeW (nW : BWord) : BWord :=
  pairListReverseW (sndWord (sndWord (nW.foldl (fun st _ => natRangeStep st)
    (pairWord nW (pairWord [false] [])))))

/-- Exact specification of `natRangeW (unary n)`. -/
theorem natRangeW_eq (n : Nat) :
    natRangeW (unary n) = encodePairList ((List.range n).map unary) := by
  dsimp only [natRangeW]
  have hgen : ∀ (k c : Nat) (rem suf : BWord) (acc : List BWord),
      suf.length = k + 1 →
      suf.foldl (fun st _ => natRangeStep st)
        (pairWord (List.replicate k true ++ [false] ++ rem)
          (pairWord (unary c) (encodePairList acc))) =
      pairWord rem (pairWord (unary (c + k))
        (encodePairList (((List.range k).map (fun i => unary (c + i))).reverse ++ acc))) := by
    intro k
    induction k with
    | zero =>
        intro c rem suf acc hsuf
        rcases suf with _ | ⟨b, _ | _⟩
        · simp at hsuf
        · simp only [List.foldl_cons, List.foldl_nil, natRangeStep, List.replicate_zero,
            List.nil_append, List.singleton_append, fstWord_pairWord, sndWord_pairWord,
            Nat.add_zero, List.range_zero, List.map_nil, List.reverse_nil, List.nil_append]
        · simp at hsuf
    | succ k ih =>
        intro c rem suf acc hsuf
        cases suf with
        | nil => simp at hsuf
        | cons _ suf' =>
            simp only [List.length_cons] at hsuf
            have hst : natRangeStep (pairWord (List.replicate (k + 1) true ++ [false] ++ rem)
                (pairWord (unary c) (encodePairList acc))) =
                pairWord (List.replicate k true ++ [false] ++ rem)
                  (pairWord (unary (c + 1)) (encodePairList (unary c :: acc))) := by
              dsimp only [natRangeStep]
              simp only [List.replicate_succ, List.cons_append, fstWord_pairWord, sndWord_pairWord]
              have htu : true :: unary c = unary (c + 1) := by simp [unary, List.replicate_succ]
              rw [htu]
              rfl
            rw [List.foldl_cons, hst, ih (c + 1) rem suf' (unary c :: acc) (by omega)]
            have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
              List.range_succ_eq_map
            rw [hrange, List.map_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append, Nat.add_zero]
            have hc1 : c + 1 + k = c + (k + 1) := by omega
            have hmap : List.map (fun i => unary (c + 1 + i)) (List.range k) =
                List.map (fun i => unary (c + i)) (List.map (· + 1) (List.range k)) := by
              rw [List.map_map]
              refine List.map_congr_left fun i _ => ?_
              dsimp only [Function.comp_def]
              congr 1; omega
            rw [hc1, hmap, ← Nat.add_zero c]
  have h0 := hgen n 0 [] (unary n) [] (unary_length n)
  simp only [List.append_nil, Nat.zero_add] at h0
  rw [show ([false] : BWord) = unary 0 from rfl,
    show ([] : BWord) = encodePairList [] from rfl]
  nth_rw 1 [show unary n = List.replicate n true ++ [false] by simp [unary]]
  rw [h0, sndWord_pairWord, sndWord_pairWord, pairListReverseW_encode, List.reverse_reverse]

/-- `natRangeW` preserves `CorePolyTimeFn`. -/
theorem core_natRangeW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => natRangeW (f u)) := by
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hf
  let stepFn : Bool → BWord → BWord → BWord := fun _ st _ => natRangeStep st
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_rem := core_fst_of p_st
    let p_ca := core_snd_of p_st
    let p_cnt := core_fst_of p_ca
    let p_acc := core_snd_of p_ca
    let p_rest := core_tailW_of p_rem
    refine (core_ite (core_isNil_of p_rem) p_st
      (core_ite (core_headBit_bool_of p_rem)
        (core_pair p_rest (core_pair (core_consBit_of p_cnt true) (core_pair p_cnt p_acc)))
        (core_pair p_rest p_ca))).of_eq fun p => by
      dsimp only [stepFn, natRangeStep]
      cases hrem : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const (pairWord [false] []))) hstep
    (fun u st => ∃ rem cnt acc, st = pairWord rem (pairWord cnt acc) ∧
      rem.length + cnt.length ≤ (f u).length + 1 ∧
      acc.length ≤ cnt.length * (2 * (f u).length + 4))
    (6 * Cf * Cf + 24 * Cf + 24) (2 * Df)
    (fun u => ⟨f u, [false], [], rfl, by simp, by simp⟩)
    (fun u _ st ⟨rem, cnt, acc, hst, hrc, ha⟩ => by
      subst hst
      have hfu := hCf u
      have hc_le : cnt.length ≤ (f u).length + 1 := by omega
      have h1 : 1 ≤ (u.length + 1) ^ Df := Nat.pow_pos (Nat.succ_pos _)
      have hsq : (f u).length * (f u).length ≤ Cf * Cf * (u.length + 1) ^ (2 * Df) := by
        have hm := Nat.mul_le_mul hfu hfu
        calc (f u).length * (f u).length
            ≤ Cf * (u.length + 1) ^ Df * (Cf * (u.length + 1) ^ Df) := hm
          _ = Cf * Cf * ((u.length + 1) ^ Df * (u.length + 1) ^ Df) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = Cf * Cf * (u.length + 1) ^ (2 * Df) := by
              rw [← Nat.pow_add, show Df + Df = 2 * Df by omega]
      have hlin : (f u).length ≤ Cf * (u.length + 1) ^ (2 * Df) :=
        le_trans hfu (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      have h1_2 : 1 ≤ (u.length + 1) ^ (2 * Df) := Nat.pow_pos (Nat.succ_pos _)
      have hca : acc.length ≤ 2 * ((f u).length * (f u).length) + 6 * (f u).length + 4 := by
        calc acc.length ≤ cnt.length * (2 * (f u).length + 4) := ha
          _ ≤ ((f u).length + 1) * (2 * (f u).length + 4) := Nat.mul_le_mul_right _ hc_le
          _ = 2 * ((f u).length * (f u).length) + 6 * (f u).length + 4 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
              omega
      have hrem_le : rem.length ≤ (f u).length + 1 := by omega
      have hbd : (pairWord rem (pairWord cnt acc)).length ≤
          (6 * Cf * Cf + 24 * Cf + 24) * (u.length + 1) ^ (2 * Df) := by
        rw [pairWord_length, pairWord_length]
        have hstep1 : 2 * rem.length + (2 * cnt.length + acc.length + 1) + 1 ≤
            2 * ((f u).length * (f u).length) + 8 * (f u).length + 8 := by
          have := Nat.add_le_add (Nat.mul_le_mul_left 2 hrc) hca
          omega
        have hstep2 : 2 * ((f u).length * (f u).length) + 8 * (f u).length + 8 ≤
            6 * (Cf * Cf * (u.length + 1) ^ (2 * Df)) +
            24 * (Cf * (u.length + 1) ^ (2 * Df)) +
            24 * (u.length + 1) ^ (2 * Df) := by
          have ha1 := Nat.mul_le_mul_left 2 hsq
          have ha2 := Nat.mul_le_mul_left 8 hlin
          have ha3 : 8 ≤ 24 * (u.length + 1) ^ (2 * Df) := by omega
          have hbig : 2 * (Cf * Cf * (u.length + 1) ^ (2 * Df)) ≤
              6 * (Cf * Cf * (u.length + 1) ^ (2 * Df)) := by
            exact Nat.mul_le_mul_right _ (by decide)
          have hbig2 : 8 * (Cf * (u.length + 1) ^ (2 * Df)) ≤
              24 * (Cf * (u.length + 1) ^ (2 * Df)) := by
            exact Nat.mul_le_mul_right _ (by decide)
          exact Nat.add_le_add (Nat.add_le_add (le_trans ha1 hbig) (le_trans ha2 hbig2)) ha3
        have hsum1 : (6 * Cf * Cf + 24 * Cf + 24) * (u.length + 1) ^ (2 * Df) =
            6 * (Cf * Cf * (u.length + 1) ^ (2 * Df)) +
            24 * (Cf * (u.length + 1) ^ (2 * Df)) +
            24 * (u.length + 1) ^ (2 * Df) := by
          simp only [Nat.add_mul, Nat.mul_assoc]
        rw [hsum1]
        exact le_trans hstep1 hstep2
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn, natRangeStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], cnt, acc, rfl, hrc, ha⟩
      | cons b rest =>
          cases b
          · exact ⟨rest, cnt, acc, rfl, by simp only [List.length_cons] at hrc; omega, ha⟩
          · refine ⟨rest, true :: cnt, pairWord cnt acc, rfl,
              by simp only [List.length_cons] at hrc ⊢; omega, ?_⟩
            rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h2c : 2 * cnt.length + 1 ≤ 2 * (f u).length + 4 := by omega
            calc 2 * cnt.length + acc.length + 1
                ≤ acc.length + (2 * (f u).length + 4) := by omega
              _ ≤ cnt.length * (2 * (f u).length + 4) + (2 * (f u).length + 4) :=
                  Nat.add_le_add_right ha _)
  exact core_pairListReverseW_of (core_snd_of (core_snd_of hloop))

private def pairListMemBoolW (tgt xsW : BWord) : BWord :=
  pairListStateFoldl (fun item st u => if item == u then [true] else st) xsW [false] tgt

private theorem pairListMemBoolW_encode (tgt : BWord) (xs : List BWord) :
    pairListMemBoolW tgt (encodePairList xs) = [decide (tgt ∈ xs)] := by
  dsimp only [pairListMemBoolW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord) (b : Bool),
      ys.foldl (fun st item => if item == tgt then [true] else st) [b] =
        [b || decide (tgt ∈ ys)] := by
    intro ys
    induction ys with
    | nil => intro b; simp
    | cons y rest ih =>
        intro b
        simp only [List.foldl_cons, List.mem_cons]
        by_cases h : y = tgt
        · subst h
          simp only [beq_self_eq_true, ↓reduceIte, ih]
          cases b <;> simp
        · have hbeq : (y == tgt) = false := beq_false_of_ne h
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih]
          by_cases hc : tgt ∈ rest <;> cases b <;> simp [hc, Ne.symm h]
  simpa using hgen xs false

private theorem core_pairListMemBoolW_of {ft fx : BWord → BWord}
    (hft : CorePolyTimeFn ft) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => pairListMemBoolW (ft u) (fx u)) := by
  let step : BWord → BWord → BWord → BWord := fun item st u =>
    if item == sndWord u then [true] else st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_eq core_fst (core_snd_of (core_snd_of core_snd))) (core_const [true])
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      cases (fstWord p == sndWord (sndWord (sndWord p))) <;> simp
  have hbase := core_pairListStateFoldl core_fst (core_const [false]) hstep
    (fun _ st _ => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun _ st _ _ hP => by rcases hP with rfl | rfl <;> simp)
    (fun _ item st _ _ _ _ hP => by
      dsimp only [step]
      split_ifs
      · exact Or.inl rfl
      · exact hP)
  exact (core_comp hbase (core_pair hfx hft)).of_eq fun p => by
    dsimp only [pairListMemBoolW]
    rw [fstWord_pairWord]
    exact pairListStateFoldl_congr fun item st => by
      dsimp only [step]
      rw [sndWord_pairWord]

private def pairListIdxOfW (tgt xsW : BWord) : BWord :=
  sndWord (pairListStateFoldl (fun item st u =>
    if fstWord st == [true] then st
    else if item == u then pairWord [true] (sndWord st)
    else pairWord [false] (true :: sndWord st))
    xsW (pairWord [false] [false]) tgt)

private theorem pairListIdxOfW_encode (tgt : BWord) (xs : List BWord) (hmem : tgt ∈ xs) :
    pairListIdxOfW tgt (encodePairList xs) = unary (xs.idxOf tgt) := by
  dsimp only [pairListIdxOfW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord) (k : Nat), tgt ∈ ys →
      ys.foldl (fun st item =>
        if fstWord st == [true] then st
        else if item == tgt then pairWord [true] (sndWord st)
        else pairWord [false] (true :: sndWord st))
        (pairWord [false] (unary k)) =
      pairWord [true] (unary (k + ys.idxOf tgt)) := by
    intro ys
    induction ys with
    | nil => intro k h; simp at h
    | cons y rest ih =>
        intro k h
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        have hfne : ([false] == [true]) = false := rfl
        simp only [hfne, Bool.false_eq_true, ↓reduceIte]
        by_cases hy : y = tgt
        · subst hy
          simp only [beq_self_eq_true, ↓reduceIte, List.idxOf_cons_self, Nat.add_zero]
          have hstay : ∀ (zs : List BWord) (w : BWord),
              zs.foldl (fun st item =>
                if fstWord st == [true] then st
                else if item == y then pairWord [true] (sndWord st)
                else pairWord [false] (true :: sndWord st))
                (pairWord [true] w) = pairWord [true] w := by
            intro zs
            induction zs with
            | nil => intro _; rfl
            | cons _ zs' ihz =>
                intro w
                simp only [List.foldl_cons, fstWord_pairWord, beq_self_eq_true, ↓reduceIte]
                exact ihz w
          exact hstay rest (unary k)
        · have hbeq : (y == tgt) = false := beq_false_of_ne hy
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have htu : true :: unary k = unary (k + 1) := by simp [unary, List.replicate_succ]
          rw [htu]
          have hmem' : tgt ∈ rest := by
            simp only [List.mem_cons] at h
            rcases h with rfl | hr
            · exact absurd rfl hy
            · exact hr
          rw [ih (k + 1) hmem', List.idxOf_cons_ne _ hy]
          congr 2; omega
  have h0 := hgen xs 0 hmem
  dsimp only [unary, List.replicate_zero, List.nil_append] at h0
  rw [h0, sndWord_pairWord, Nat.zero_add]
  rfl

private theorem core_pairListIdxOfW_of {ft fx : BWord → BWord}
    (hft : CorePolyTimeFn ft) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => pairListIdxOfW (ft u) (fx u)) := by
  let step : BWord → BWord → BWord → BWord := fun item st u =>
    if fstWord st == [true] then st
    else if item == sndWord u then pairWord [true] (sndWord st)
    else pairWord [false] (true :: sndWord st)
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    exact (core_ite (core_eq (core_fst_of p_st) (core_const [true])) p_st
      (core_ite (core_eq core_fst (core_snd_of (core_snd_of core_snd)))
        (core_pair (core_const [true]) (core_snd_of p_st))
        (core_pair (core_const [false]) (core_consBit_of (core_snd_of p_st) true)))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p)) == [true]) <;>
        cases (fstWord p == sndWord (sndWord (sndWord p))) <;> simp
  have hbase := core_pairListStateFoldl core_fst (core_const (pairWord [false] [false])) hstep
    (fun u st remLen => ∃ (b : Bool) (len : Nat),
      st = pairWord [b] (unary len) ∧ len + remLen ≤ (fstWord u).length)
    5 1
    (fun _ => ⟨false, 0, rfl, by rw [Nat.zero_add]⟩)
    (fun u st remLen _ ⟨b, len, hst, hle⟩ => by
      subst hst
      rw [pairWord_length, List.length_singleton, unary_length, Nat.pow_one]
      have hfst := fstWord_length_le u
      omega)
    (fun u item st remLen remNext hlt _ ⟨b, len, hst, hle⟩ => by
      subst hst
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases b
      · have hfne : ([false] == [true]) = false := rfl
        simp only [hfne, Bool.false_eq_true, ↓reduceIte]
        by_cases he : (item == sndWord u) = true
        · simp only [he, ↓reduceIte]
          exact ⟨true, len, rfl, by omega⟩
        · have hfe : (item == sndWord u) = false := Bool.eq_false_iff.mpr he
          simp only [hfe, Bool.false_eq_true, ↓reduceIte]
          have htu : true :: unary len = unary (len + 1) := by simp [unary, List.replicate_succ]
          rw [htu]
          exact ⟨false, len + 1, rfl, by omega⟩
      · simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨true, len, rfl, by omega⟩)
  exact (core_snd_of (core_comp hbase (core_pair hfx hft))).of_eq fun p => by
    dsimp only [pairListIdxOfW]
    congr 1
    rw [fstWord_pairWord]
    exact pairListStateFoldl_congr fun item st => by
      dsimp only [step]
      rw [sndWord_pairWord]

private def pairListDedupW (xsW : BWord) : BWord :=
  pairListReverseW (pairListStateFoldl (fun item acc _ =>
    if pairListMemBoolW item acc == [true] then acc else pairWord item acc) xsW [] [])

private theorem pairListDedupW_encode (xs : List BWord) :
    ∃ ys : List BWord, pairListDedupW (encodePairList xs) = encodePairList ys ∧
      ys.Nodup ∧ (∀ z, z ∈ ys ↔ z ∈ xs) ∧ ys.length ≤ xs.length := by
  dsimp only [pairListDedupW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord), bs.Nodup →
      ∃ cs : List BWord,
        as.foldl (fun acc item => if pairListMemBoolW item acc == [true] then acc else pairWord item acc)
          (encodePairList bs) = encodePairList cs ∧
        cs.Nodup ∧ (∀ z, z ∈ cs ↔ z ∈ as ∨ z ∈ bs) ∧ cs.length ≤ as.length + bs.length := by
    intro as
    induction as with
    | nil =>
        intro bs hnd
        exact ⟨bs, rfl, hnd, fun z => by simp, by simp⟩
    | cons a rest ih =>
        intro bs hnd
        simp only [List.foldl_cons, pairListMemBoolW_encode]
        by_cases ha : a ∈ bs
        · have heq : ([decide (a ∈ bs)] == [true]) = true := by simp [ha]
          simp only [heq, ↓reduceIte]
          obtain ⟨cs, hcs, hnd', hmem', hlen'⟩ := ih bs hnd
          refine ⟨cs, hcs, hnd', fun z => ?_, by simp only [List.length_cons]; omega⟩
          rw [hmem', List.mem_cons]
          constructor
          · rintro (hr | hb)
            · exact Or.inl (Or.inr hr)
            · exact Or.inr hb
          · rintro ((rfl | hr) | hb)
            · exact Or.inr ha
            · exact Or.inl hr
            · exact Or.inr hb
        · have hne : ([decide (a ∈ bs)] == [true]) = false := by simp [ha]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hnd1 : (a :: bs).Nodup := List.nodup_cons.mpr ⟨ha, hnd⟩
          obtain ⟨cs, hcs, hnd', hmem', hlen'⟩ := ih (a :: bs) hnd1
          refine ⟨cs, hcs, hnd', fun z => ?_, by simp only [List.length_cons] at hlen' ⊢; omega⟩
          rw [hmem', List.mem_cons, List.mem_cons]
          tauto
  obtain ⟨cs, hcs, hnd, hmem, hlen⟩ := hgen xs [] List.nodup_nil
  refine ⟨cs.reverse, ?_, List.nodup_reverse.mpr hnd, fun z => ?_, ?_⟩
  · change pairListReverseW (List.foldl _ (encodePairList []) xs) = encodePairList cs.reverse
    rw [hcs, pairListReverseW_encode]
  · rw [List.mem_reverse, hmem]; simp
  · simpa using hlen

private theorem core_pairListDedupW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => pairListDedupW (f u)) := by
  let step : BWord → BWord → BWord → BWord := fun item acc _ =>
    if pairListMemBoolW item acc == [true] then acc else pairWord item acc
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_eq (core_pairListMemBoolW_of core_fst (core_fst_of core_snd))
      (core_const [true])) (core_fst_of core_snd) (core_pair core_fst (core_fst_of core_snd))).of_eq
      fun p => by
        dsimp only [step]
        cases (pairListMemBoolW (fstWord p) (fstWord (sndWord p)) == [true]) <;> simp
  have hfold := core_pairListLinearFoldl hf (core_const []) hstep 2 1 0 (fun _ item st => by
    dsimp only [step]
    split_ifs
    · omega
    · rw [pairWord_length]; simp; omega)
  exact (core_pairListReverseW_of hfold).of_eq fun _ => rfl

/-- Unary length `unary xs.length` of a pair-encoded list `xsW`. -/
def pairListLenW (xsW : BWord) : BWord :=
  pairListStateFoldl (fun _ acc _ => true :: acc) xsW [false] []

/-- Exact specification of `pairListLenW (encodePairList xs)`. -/
theorem pairListLenW_encode (xs : List BWord) :
    pairListLenW (encodePairList xs) = unary xs.length := by
  dsimp only [pairListLenW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List BWord) (k : Nat),
      ys.foldl (fun acc _ => true :: acc) (unary k) = unary (k + ys.length) := by
    intro ys
    induction ys with
    | nil => intro k; simp
    | cons _ rest ih =>
        intro k
        simp only [List.foldl_cons, List.length_cons]
        have htu : true :: unary k = unary (k + 1) := by simp [unary, List.replicate_succ]
        rw [htu, ih (k + 1)]
        congr 1; omega
  have h := hgen xs 0
  simp only [Nat.zero_add] at h
  exact h

/-- `pairListLenW` preserves `CorePolyTimeFn`. -/
theorem core_pairListLenW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => pairListLenW (f u)) := by
  let step : BWord → BWord → BWord → BWord := fun _ acc _ => true :: acc
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_consBit_of (core_fst_of core_snd) true).of_eq fun _ => rfl
  have hbase := core_pairListLinearFoldl hf (core_const [false]) hstep 1 1 0 (fun _ _ st => by
    dsimp only [step]; simp only [List.length_cons, Nat.pow_zero, Nat.mul_one]; omega)
  exact hbase.of_eq fun _ => rfl

private theorem head?_headBit_eq (w : BWord) :
    ((match w with | [] => [] | b :: _ => [b]).head? == some true) = w.headD false := by
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Equivalence between singleton `[b].head? == some true` and `b`. -/
theorem head?_singleton_eq (b : Bool) : ([b].head? == some true) = b := by
  cases b <;> rfl

private def mkBinScanState (tag : Nat) (sgn ne last : Bool) (vrev crev cls : BWord) : BWord :=
  pairWord (unary tag) (pairWord [sgn] (pairWord [ne] (pairWord [last]
    (pairWord vrev (pairWord crev cls)))))

private def binScanStep (b : Bool) (st : BWord) : BWord :=
  let tag := fstWord st
  let r1 := sndWord st
  let sgn := fstWord r1
  let r2 := sndWord r1
  let ne := fstWord r2
  let r3 := sndWord r2
  let last := fstWord r3
  let r4 := sndWord r3
  let vrev := fstWord r4
  let r5 := sndWord r4
  let crev := fstWord r5
  let cls := sndWord r5
  if tag == unary 0 then
    if b then mkBinScanState 1 false false false [] [] cls
    else mkBinScanState 6 false false false [] [] cls
  else if tag == unary 1 then
    if b then mkBinScanState 2 false false false [] crev cls
    else mkBinScanState 0 false false false [] [] (pairWord crev cls)
  else if tag == unary 2 then
    mkBinScanState 3 b false false [] crev cls
  else if tag == unary 3 then
    if b then mkBinScanState 4 (sgn == [true]) (ne == [true]) (last == [true]) vrev crev cls
    else if (ne == [true]) && !(last == [true]) then
      mkBinScanState 5 false false false [] [] []
    else
      mkBinScanState 1 false false false [] (pairWord (pairWord sgn vrev) crev) cls
  else if tag == unary 4 then
    mkBinScanState 3 (sgn == [true]) true b (b :: vrev) crev cls
  else
    mkBinScanState 5 false false false [] [] []

private theorem core_binScanStep : CorePolyTimeFn
    (fun p => binScanStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
  let p_b := core_headBit_bool_of core_fst
  let p_st := core_fst_of core_snd
  let p_tag := core_fst_of p_st
  let p_r1 := core_snd_of p_st
  let p_sgn := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_ne := core_fst_of p_r2
  let p_r3 := core_snd_of p_r2
  let p_last := core_fst_of p_r3
  let p_r4 := core_snd_of p_r3
  let p_vrev := core_fst_of p_r4
  let p_r5 := core_snd_of p_r4
  let p_crev := core_fst_of p_r5
  let p_cls := core_snd_of p_r5
  let mkStateCore (tag : Nat) (sFn nFn lFn vFn cFn clFn : BWord → BWord) : BWord → BWord :=
    fun p => pairWord (unary tag) (pairWord (sFn p) (pairWord (nFn p) (pairWord (lFn p)
      (pairWord (vFn p) (pairWord (cFn p) (clFn p))))))
  have hmk : ∀ (tag : Nat) (sFn nFn lFn vFn cFn clFn : BWord → BWord),
      CorePolyTimeFn sFn → CorePolyTimeFn nFn → CorePolyTimeFn lFn →
      CorePolyTimeFn vFn → CorePolyTimeFn cFn → CorePolyTimeFn clFn →
      CorePolyTimeFn (mkStateCore tag sFn nFn lFn vFn cFn clFn) :=
    fun tag _ _ _ _ _ _ hs hn hl hv hc hcl =>
      core_pair (core_const (unary tag))
        (core_pair hs (core_pair hn (core_pair hl (core_pair hv (core_pair hc hcl)))))
  let p_bword : BWord → BWord := fun p => if (fstWord p).headD false then [true] else [false]
  have hbword : CorePolyTimeFn p_bword :=
    (core_ite p_b (core_const [true]) (core_const [false])).of_eq fun p => by
      dsimp only [p_bword]
      simp only [head?_headBit_eq]
  let errVal : BWord := mkBinScanState 5 false false false [] [] []
  let t0Fn : BWord → BWord := fun p =>
    let cls := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))))
    if (fstWord p).headD false then mkBinScanState 1 false false false [] [] cls
    else mkBinScanState 6 false false false [] [] cls
  have ht0 : CorePolyTimeFn t0Fn :=
    (core_ite p_b
      (hmk 1 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
        (core_const []) (core_const []) p_cls)
      (hmk 6 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
        (core_const []) (core_const []) p_cls)).of_eq fun p => by
      dsimp only [t0Fn, mkStateCore, mkBinScanState, p_cls, p_r5, p_r4, p_r3, p_r2, p_r1, p_st]
      simp only [head?_headBit_eq]
  let t1Fn : BWord → BWord := fun p =>
    let r5 := sndWord (sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))))
    let crev := fstWord r5
    let cls := sndWord r5
    if (fstWord p).headD false then mkBinScanState 2 false false false [] crev cls
    else mkBinScanState 0 false false false [] [] (pairWord crev cls)
  have ht1 : CorePolyTimeFn t1Fn :=
    (core_ite p_b
      (hmk 2 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
        (core_const []) p_crev p_cls)
      (hmk 0 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
        (core_const []) (core_const []) (core_pair p_crev p_cls))).of_eq fun p => by
      dsimp only [t1Fn, mkStateCore, mkBinScanState, p_crev, p_cls, p_r5, p_r4, p_r3, p_r2, p_r1, p_st]
      simp only [head?_headBit_eq]
  let t2Fn : BWord → BWord := fun p =>
    let r5 := sndWord (sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))))
    mkBinScanState 3 ((fstWord p).headD false) false false [] (fstWord r5) (sndWord r5)
  have ht2 : CorePolyTimeFn t2Fn :=
    (hmk 3 _ _ _ _ _ _ hbword (core_const [false]) (core_const [false])
      (core_const []) p_crev p_cls).of_eq fun p => by
      dsimp only [t2Fn, mkStateCore, mkBinScanState, p_bword, p_crev, p_cls,
        p_r5, p_r4, p_r3, p_r2, p_r1, p_st]
      cases (fstWord p).headD false <;> rfl
  let h_ne_eq := core_eq p_ne (core_const [true])
  let h_last_eq := core_eq p_last (core_const [true])
  let p_sgn1 := core_ite (core_eq p_sgn (core_const [true])) (core_const [true]) (core_const [false])
  let p_ne1 := core_ite h_ne_eq (core_const [true]) (core_const [false])
  let p_last1 := core_ite h_last_eq (core_const [true]) (core_const [false])
  let t3Fn : BWord → BWord := fun p =>
    let r1 := sndWord (fstWord (sndWord p))
    let sgn := fstWord r1
    let r2 := sndWord r1
    let ne := fstWord r2
    let r3 := sndWord r2
    let last := fstWord r3
    let r4 := sndWord r3
    let vrev := fstWord r4
    let r5 := sndWord r4
    let crev := fstWord r5
    let cls := sndWord r5
    if (fstWord p).headD false then
      mkBinScanState 4 (sgn == [true]) (ne == [true]) (last == [true]) vrev crev cls
    else if (ne == [true]) && !(last == [true]) then errVal
    else mkBinScanState 1 false false false [] (pairWord (pairWord sgn vrev) crev) cls
  have ht3 : CorePolyTimeFn t3Fn :=
    (core_ite p_b
      (hmk 4 _ _ _ _ _ _ p_sgn1 p_ne1 p_last1 p_vrev p_crev p_cls)
      (core_ite h_ne_eq
        (core_ite h_last_eq
          (hmk 1 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
            (core_const []) (core_pair (core_pair p_sgn p_vrev) p_crev) p_cls)
          (core_const errVal))
        (hmk 1 _ _ _ _ _ _ (core_const [false]) (core_const [false]) (core_const [false])
          (core_const []) (core_pair (core_pair p_sgn p_vrev) p_crev) p_cls))).of_eq fun p => by
      dsimp only [t3Fn, errVal, mkStateCore, mkBinScanState, p_sgn1, p_ne1, p_last1,
        h_ne_eq, h_last_eq, p_sgn, p_ne, p_last, p_vrev, p_crev, p_cls,
        p_r5, p_r4, p_r3, p_r2, p_r1, p_st]
      simp only [head?_headBit_eq, head?_singleton_eq]
      cases (fstWord p).headD false
      · cases (fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;>
          cases (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) == [true]) <;> rfl
      · cases (fstWord (sndWord (fstWord (sndWord p))) == [true]) <;>
          cases (fstWord (sndWord (sndWord (fstWord (sndWord p)))) == [true]) <;>
          cases (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) == [true]) <;> rfl
  let t4Fn : BWord → BWord := fun p =>
    let r1 := sndWord (fstWord (sndWord p))
    let sgn := fstWord r1
    let r4 := sndWord (sndWord (sndWord r1))
    let vrev := fstWord r4
    let r5 := sndWord r4
    let b := (fstWord p).headD false
    mkBinScanState 3 (sgn == [true]) true b (b :: vrev) (fstWord r5) (sndWord r5)
  have ht4 : CorePolyTimeFn t4Fn :=
    (hmk 3 _ _ _ _ _ _ p_sgn1 (core_const [true]) hbword
      (core_ite p_b (core_consBit_of p_vrev true) (core_consBit_of p_vrev false))
      p_crev p_cls).of_eq fun p => by
      dsimp only [t4Fn, mkStateCore, mkBinScanState, p_bword, p_sgn1, p_sgn,
        p_vrev, p_crev, p_cls, p_r5, p_r4, p_r3, p_r2, p_r1, p_st]
      simp only [head?_headBit_eq, head?_singleton_eq]
      cases (fstWord p).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p))) == [true]) <;> rfl
  refine (core_ite (core_eq p_tag (core_const (unary 0))) ht0
    (core_ite (core_eq p_tag (core_const (unary 1))) ht1
      (core_ite (core_eq p_tag (core_const (unary 2))) ht2
        (core_ite (core_eq p_tag (core_const (unary 3))) ht3
          (core_ite (core_eq p_tag (core_const (unary 4))) ht4 (core_const errVal)))))).of_eq
    fun p => ?_
  dsimp only [binScanStep]
  simp only [head?_singleton_eq]
  rfl

private def binScan (xs : BWord) : BWord :=
  sndWord (xs.foldl (fun acc _ =>
    match fstWord acc with
    | [] => acc
    | b :: rest => pairWord rest (binScanStep b (sndWord acc)))
    (pairWord xs (mkBinScanState 0 false false false [] [] [])))

private theorem binScan_eq_foldl (xs : BWord) :
    binScan xs = xs.foldl (fun st b => binScanStep b st)
      (mkBinScanState 0 false false false [] [] []) := by
  dsimp only [binScan]
  have hgen : ∀ (ys : BWord) (st : BWord),
      ys.foldl (fun acc _ =>
        match fstWord acc with
        | [] => acc
        | b :: rest => pairWord rest (binScanStep b (sndWord acc)))
        (pairWord ys st) =
      pairWord [] (ys.foldl (fun s b => binScanStep b s) st) := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons b bs ih =>
        intro st
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        exact ih (binScanStep b st)
  rw [hgen xs _, sndWord_pairWord]

private theorem core_binScan : CorePolyTimeFn binScan := by
  let stepFn : Bool → BWord → BWord → BWord := fun _ acc _ =>
    match fstWord acc with
    | [] => acc
    | b :: rest => pairWord rest (binScanStep b (sndWord acc))
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    have hbin := core_comp core_binScanStep (core_pair p_rem (core_pair p_st (core_const [])))
    refine (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_tailW_of p_rem) hbin)).of_eq fun p => ?_
    dsimp only [stepFn]
    cases hrem : fstWord (fstWord (sndWord p)) with
    | nil => simp
    | cons b rest =>
        simp only [List.isEmpty_cons, List.tail_cons, fstWord_pairWord, sndWord_pairWord,
          List.headD_cons]
        rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const (mkBinScanState 0 false false false [] [] []))) hstep
    (fun u acc => ∃ rem tag sgn ne last vrev crev cls,
      acc = pairWord rem (mkBinScanState tag sgn ne last vrev crev cls) ∧
      tag ≤ 6 ∧ rem.length ≤ u.length ∧
      4 * vrev.length + 2 * crev.length + cls.length + 14 * rem.length ≤ 14 * u.length)
    120 1
    (fun u => ⟨u, 0, false, false, false, [], [], [], rfl, by decide, le_rfl, by simp⟩)
    (fun u _ acc ⟨rem, tag, sgn, ne, last, vrev, crev, cls, hacc, htag, hrem, hphi⟩ => by
      subst hacc
      have hbd : (pairWord rem (mkBinScanState tag sgn ne last vrev crev cls)).length ≤
          120 * (u.length + 1) ^ 1 := by
        dsimp only [mkBinScanState]
        rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length,
          pairWord_length, pairWord_length, pairWord_length]
        simp only [unary_length, List.length_singleton, Nat.pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], tag, sgn, ne, last, vrev, crev, cls, rfl, htag, hrem, hphi⟩
      | cons b rest =>
          dsimp only [binScanStep, mkBinScanState]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          rcases tag with _ | _ | _ | _ | _ | _ | _ | _
          · cases b
            · refine ⟨rest, 6, false, false, false, [], [], cls, rfl, by decide,
                by simp only [List.length_cons] at hrem; omega,
                by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
            · refine ⟨rest, 1, false, false, false, [], [], cls, rfl, by decide,
                by simp only [List.length_cons] at hrem; omega,
                by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
          · have h01 : (unary 1 == unary 0) = false := by decide
            simp only [h01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            cases b
            · refine ⟨rest, 0, false, false, false, [], [], pairWord crev cls, rfl, by decide,
                by simp only [List.length_cons] at hrem; omega, ?_⟩
              rw [pairWord_length]
              simp only [List.length_cons, List.length_nil] at hphi ⊢; omega
            · refine ⟨rest, 2, false, false, false, [], crev, cls, rfl, by decide,
                by simp only [List.length_cons] at hrem; omega,
                by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
          · have h02 : (unary 2 == unary 0) = false := by decide
            have h12 : (unary 2 == unary 1) = false := by decide
            simp only [h02, h12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rest, 3, b, false, false, [], crev, cls, rfl, by decide,
              by simp only [List.length_cons] at hrem; omega,
              by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
          · have h03 : (unary 3 == unary 0) = false := by decide
            have h13 : (unary 3 == unary 1) = false := by decide
            have h23 : (unary 3 == unary 2) = false := by decide
            simp only [h03, h13, h23, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · exact ⟨rest, 5, false, false, false, [], [], [], rfl, by decide,
                  by simp only [List.length_cons] at hrem; omega,
                  by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
              · refine ⟨rest, 1, false, false, false, [], pairWord (pairWord [sgn] vrev) crev, cls,
                  rfl, by decide, by simp only [List.length_cons] at hrem; omega, ?_⟩
                rw [pairWord_length, pairWord_length, List.length_singleton]
                simp only [List.length_cons, List.length_nil] at hphi ⊢; omega
            · simp only [↓reduceIte]
              have hs_eq : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
              have hn_eq : ([ne] == [true]) = ne := by cases ne <;> rfl
              have hl_eq : ([last] == [true]) = last := by cases last <;> rfl
              rw [hs_eq, hn_eq, hl_eq]
              exact ⟨rest, 4, sgn, ne, last, vrev, crev, cls, rfl, by decide,
                by simp only [List.length_cons] at hrem; omega,
                by simp only [List.length_cons] at hphi ⊢; omega⟩
          · have h04 : (unary 4 == unary 0) = false := by decide
            have h14 : (unary 4 == unary 1) = false := by decide
            have h24 : (unary 4 == unary 2) = false := by decide
            have h34 : (unary 4 == unary 3) = false := by decide
            simp only [h04, h14, h24, h34, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hs_eq : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
            rw [hs_eq]
            exact ⟨rest, 3, sgn, true, b, b :: vrev, crev, cls, rfl, by decide,
              by simp only [List.length_cons] at hrem; omega,
              by simp only [List.length_cons] at hphi ⊢; omega⟩
          · have h05 : (unary 5 == unary 0) = false := by decide
            have h15 : (unary 5 == unary 1) = false := by decide
            have h25 : (unary 5 == unary 2) = false := by decide
            have h35 : (unary 5 == unary 3) = false := by decide
            have h45 : (unary 5 == unary 4) = false := by decide
            simp only [h05, h15, h25, h35, h45, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rest, 5, false, false, false, [], [], [], rfl, by decide,
              by simp only [List.length_cons] at hrem; omega,
              by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
          · have h06 : (unary 6 == unary 0) = false := by decide
            have h16 : (unary 6 == unary 1) = false := by decide
            have h26 : (unary 6 == unary 2) = false := by decide
            have h36 : (unary 6 == unary 3) = false := by decide
            have h46 : (unary 6 == unary 4) = false := by decide
            simp only [h06, h16, h26, h36, h46, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rest, 5, false, false, false, [], [], [], rfl, by decide,
              by simp only [List.length_cons] at hrem; omega,
              by simp only [List.length_cons, List.length_nil] at hphi ⊢; omega⟩
          · omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

private theorem core_pairListPolyFoldl {xsFn initFn : BWord → BWord}
    {itemStep : BWord → BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (A D B : Nat)
    (hlen : ∀ u item st, (itemStep item st u).length ≤
      st.length + A * (u.length + 1) ^ D * item.length + B * (u.length + 1) ^ D) :
    CorePolyTimeFn (fun u => pairListStateFoldl itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound hinit
  let kB := max Di (D + Dx)
  let cB := Ci + (2 * A + B) * Cx
  let W : BWord → Nat := fun u => (2 * A + B) * (u.length + 1) ^ D
  refine core_pairListStateFoldl hxs hinit hstep
    (fun u st remLen => st.length + W u * remLen ≤ (initFn u).length + W u * (xsFn u).length)
    cB kB
    (fun _ => le_refl _)
    (fun u st remLen _ hP => by
      have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.pow_pos (Nat.succ_pos _)
      have hi : (initFn u).length ≤ Ci * (u.length + 1) ^ kB :=
        le_trans (hCi u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hx : (xsFn u).length ≤ Cx * (u.length + 1) ^ Dx := hCx u
      have hw : W u * (xsFn u).length ≤ (2 * A + B) * Cx * (u.length + 1) ^ kB := by
        dsimp only [W]
        have hm := Nat.mul_le_mul_left ((2 * A + B) * (u.length + 1) ^ D) hx
        calc (2 * A + B) * (u.length + 1) ^ D * (xsFn u).length
            ≤ (2 * A + B) * (u.length + 1) ^ D * (Cx * (u.length + 1) ^ Dx) := hm
          _ = (2 * A + B) * Cx * ((u.length + 1) ^ D * (u.length + 1) ^ Dx) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = (2 * A + B) * Cx * (u.length + 1) ^ (D + Dx) := by rw [← Nat.pow_add]
          _ ≤ (2 * A + B) * Cx * (u.length + 1) ^ kB :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
      have hsum : (initFn u).length + W u * (xsFn u).length ≤ cB * (u.length + 1) ^ kB := by
        dsimp only [cB]
        calc (initFn u).length + W u * (xsFn u).length
            ≤ Ci * (u.length + 1) ^ kB + (2 * A + B) * Cx * (u.length + 1) ^ kB :=
                Nat.add_le_add hi hw
          _ = (Ci + (2 * A + B) * Cx) * (u.length + 1) ^ kB := by rw [← Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt _ hP => by
      have hitem := hlen u item st
      have hdiff1 : 2 * item.length + 1 ≤ remLen - remNext := by omega
      have hdiff2 : W u * remLen = W u * (remLen - remNext) + W u * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hstepW : A * (u.length + 1) ^ D * item.length + B * (u.length + 1) ^ D ≤
          W u * (remLen - remNext) := by
        have hm := Nat.mul_le_mul_left (W u) hdiff1
        have hW1 : W u * (2 * item.length + 1) = W u * (2 * item.length) + W u := by
          rw [Nat.mul_add, Nat.mul_one]
        have hA : A * (u.length + 1) ^ D * item.length ≤ W u * (2 * item.length) := by
          have h1 : A * (u.length + 1) ^ D * item.length ≤ (2 * A + B) * (u.length + 1) ^ D * item.length := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          have h2 : (2 * A + B) * (u.length + 1) ^ D * item.length ≤
              (2 * A + B) * (u.length + 1) ^ D * (2 * item.length) :=
            Nat.mul_le_mul_left _ (by omega)
          exact le_trans h1 h2
        have hB : B * (u.length + 1) ^ D ≤ W u := by
          dsimp only [W]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      omega)

/-- Polynomial-bound `CorePolyTimeFn` combinator for `pairListMapW`. -/
theorem core_pairListPolyMapW_of {xsFn uFn : BWord → BWord} {f : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)))
    (A D B : Nat)
    (hlen : ∀ v item, (f item (uFn v)).length ≤
      A * (v.length + 1) ^ D * item.length + B * (v.length + 1) ^ D) :
    CorePolyTimeFn (fun v => pairListMapW f (xsFn v) (uFn v)) := by
  let step : BWord → BWord → BWord → BWord := fun item st v => pairWord (f item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp hf (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hfold := core_pairListPolyFoldl hxs (core_const []) hstep (2 * A) D (2 * B + 1)
    (fun v item st => by
      dsimp only [step]
      rw [pairWord_length]
      have hfi := hlen v item
      have h1 : 1 ≤ (v.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have hmulA : 2 * (A * (v.length + 1) ^ D * item.length) =
          (2 * A) * (v.length + 1) ^ D * item.length := by
        simp only [Nat.mul_assoc]
      have hmulB : 2 * (B * (v.length + 1) ^ D) + 1 ≤ (2 * B + 1) * (v.length + 1) ^ D := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
        omega
      omega)
  exact (core_pairListReverseW_of hfold).of_eq fun _ => rfl

/-- Output-length bound for `pairListMapW` under linear-in-item step bounds. -/
theorem pairListMapW_length_le (f : BWord → BWord → BWord) (xsW u : BWord)
    (A B D : Nat)
    (hlen : ∀ item, (f item u).length ≤ A * item.length + B * (u.length + 1) ^ D) :
    (pairListMapW f xsW u).length ≤ (2 * A + 2 * B + 1) * (u.length + 1) ^ D * xsW.length := by
  dsimp only [pairListMapW]
  refine le_trans (pairListReverseW_length_le _) ?_
  dsimp only [pairListStateFoldl]
  let V := (u.length + 1) ^ D
  let W := (2 * A + 2 * B + 1) * V
  have h1V : 1 ≤ V := Nat.pow_pos (Nat.succ_pos _)
  have hgen : ∀ (bits rem st : BWord), st.length + W * rem.length ≤ W * xsW.length →
      (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (pairWord (f (fstWord r) u) s))
        (pairWord rem st))).length ≤ W * xsW.length := by
    intro bits
    induction bits with
    | nil =>
        intro rem st hle
        rw [List.foldl_nil, sndWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem st hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (z := b :: br) (by simp)
            have hfi := hlen (fstWord (b :: br))
            rw [pairWord_length]
            have hdiff : 2 * (fstWord (b :: br)).length + 1 ≤ (b :: br).length - (sndWord (b :: br)).length := by
              omega
            have hW1 : W * ((b :: br).length) = W * ((b :: br).length - (sndWord (b :: br)).length) +
                W * (sndWord (b :: br)).length := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have hmul : W * (2 * (fstWord (b :: br)).length + 1) ≤
                W * ((b :: br).length - (sndWord (b :: br)).length) :=
              Nat.mul_le_mul_left W hdiff
            have hWexp : W * (2 * (fstWord (b :: br)).length + 1) =
                W * (2 * (fstWord (b :: br)).length) + W := by
              rw [Nat.mul_add, Nat.mul_one]
            have hA : 2 * (A * (fstWord (b :: br)).length) ≤ W * (2 * (fstWord (b :: br)).length) := by
              have hle1 : A ≤ W := by
                dsimp only [W]
                have h2A : A ≤ 2 * A + 2 * B + 1 := by omega
                exact le_trans h2A (Nat.le_mul_of_pos_right _ h1V)
              have hle2 := Nat.mul_le_mul_right (2 * (fstWord (b :: br)).length) hle1
              rw [← Nat.mul_assoc, Nat.mul_comm 2 A, Nat.mul_assoc]
              exact hle2
            have hB : 2 * (B * V) + 1 ≤ W := by
              dsimp only [W]
              rw [Nat.add_mul, Nat.one_mul]
              have h2B : 2 * (B * V) ≤ (2 * A + 2 * B) * V := by
                rw [Nat.add_mul, ← Nat.mul_assoc]; omega
              omega
            have hsum := Nat.add_le_add hA hB
            dsimp only [V] at hsum
            omega
  exact hgen xsW xsW [] (by simp)

private theorem pairListIdxOfW_length_le (tgt xsW : BWord) :
    (pairListIdxOfW tgt xsW).length ≤ xsW.length + 1 := by
  dsimp only [pairListIdxOfW, pairListStateFoldl]
  have hgen : ∀ (bits rem acc : BWord), (sndWord acc).length + rem.length ≤ xsW.length + 1 →
      (sndWord (sndWord (bits.foldl (fun state _ =>
        let r := fstWord state
        let st := sndWord state
        if r.isEmpty then state
        else pairWord (sndWord r)
          (if fstWord st == [true] then st
           else if fstWord r == tgt then pairWord [true] (sndWord st)
           else pairWord [false] (true :: sndWord st)))
        (pairWord rem acc)))).length ≤ xsW.length + 1 := by
    intro bits
    induction bits with
    | nil =>
        intro rem acc hle
        rw [List.foldl_nil, sndWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem acc hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] acc hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (z := b :: br) (by simp)
            split_ifs
            · omega
            · rw [sndWord_pairWord]; omega
            · rw [sndWord_pairWord, List.length_cons]; omega
  exact hgen xsW xsW (pairWord [false] [false]) (by
    rw [sndWord_pairWord]
    simp only [List.length_singleton]
    omega)

private def binScanClausesRev (st : BWord) : BWord :=
  sndWord (sndWord (sndWord (sndWord (sndWord (sndWord st)))))

private theorem binScanStep_tag0 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 0 sgn ne last vrev crev cls) =
      if b then mkBinScanState 1 false false false [] [] cls
      else mkBinScanState 6 false false false [] [] cls := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp

private theorem binScanStep_tag1 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 1 sgn ne last vrev crev cls) =
      if b then mkBinScanState 2 false false false [] crev cls
      else mkBinScanState 0 false false false [] [] (pairWord crev cls) := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h01 : (unary 1 == unary 0) = false := by decide
  simp [h01]

private theorem binScanStep_tag2 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 2 sgn ne last vrev crev cls) =
      mkBinScanState 3 b false false [] crev cls := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h02 : (unary 2 == unary 0) = false := by decide
  have h12 : (unary 2 == unary 1) = false := by decide
  simp [h02, h12]

private theorem binScanStep_tag3 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 3 sgn ne last vrev crev cls) =
      if b then mkBinScanState 4 sgn ne last vrev crev cls
      else if ne && !last then mkBinScanState 5 false false false [] [] []
      else mkBinScanState 1 false false false [] (pairWord (pairWord [sgn] vrev) crev) cls := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h03 : (unary 3 == unary 0) = false := by decide
  have h13 : (unary 3 == unary 1) = false := by decide
  have h23 : (unary 3 == unary 2) = false := by decide
  have hs : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
  have hn : ([ne] == [true]) = ne := by cases ne <;> rfl
  have hl : ([last] == [true]) = last := by cases last <;> rfl
  simp [h03, h13, h23, hs, hn, hl]

private theorem binScanStep_tag4 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 4 sgn ne last vrev crev cls) =
      mkBinScanState 3 sgn true b (b :: vrev) crev cls := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h04 : (unary 4 == unary 0) = false := by decide
  have h14 : (unary 4 == unary 1) = false := by decide
  have h24 : (unary 4 == unary 2) = false := by decide
  have h34 : (unary 4 == unary 3) = false := by decide
  have hs : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
  simp [h04, h14, h24, h34, hs]

private theorem binScanStep_tag5 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 5 sgn ne last vrev crev cls) =
      mkBinScanState 5 false false false [] [] [] := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h05 : (unary 5 == unary 0) = false := by decide
  have h15 : (unary 5 == unary 1) = false := by decide
  have h25 : (unary 5 == unary 2) = false := by decide
  have h35 : (unary 5 == unary 3) = false := by decide
  have h45 : (unary 5 == unary 4) = false := by decide
  simp [h05, h15, h25, h35, h45]

private theorem binScanStep_tag6 (b sgn ne last : Bool) (vrev crev cls : BWord) :
    binScanStep b (mkBinScanState 6 sgn ne last vrev crev cls) =
      mkBinScanState 5 false false false [] [] [] := by
  dsimp only [binScanStep, mkBinScanState]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h06 : (unary 6 == unary 0) = false := by decide
  have h16 : (unary 6 == unary 1) = false := by decide
  have h26 : (unary 6 == unary 2) = false := by decide
  have h36 : (unary 6 == unary 3) = false := by decide
  have h46 : (unary 6 == unary 4) = false := by decide
  simp [h06, h16, h26, h36, h46]

private theorem binScan_tag5_sink (w : BWord) (sgn ne last : Bool) (vrev crev cls : BWord) :
    fstWord (w.foldl (fun st b => binScanStep b st) (mkBinScanState 5 sgn ne last vrev crev cls)) =
      unary 5 := by
  induction w generalizing sgn ne last vrev crev cls with
  | nil => simp [mkBinScanState]
  | cons b rest ih =>
      simp only [List.foldl_cons, binScanStep_tag5]
      exact ih false false false [] [] []

private theorem binScan_natBits (bits : BWord) :
    ∀ (sgn ne last : Bool) (acc crev cls rest : BWord),
      (bits.flatMap (fun b => [true, b]) ++ rest).foldl (fun st b => binScanStep b st)
        (mkBinScanState 3 sgn ne last acc crev cls) =
      rest.foldl (fun st b => binScanStep b st)
        (mkBinScanState 3 sgn (ne || !bits.isEmpty)
          (if h : bits.isEmpty then last else bits.getLast (fun he => by simp [he] at h))
          (bits.reverse ++ acc) crev cls) := by
  induction bits with
  | nil => intro sgn ne last acc crev cls rest; simp
  | cons b bs ih =>
      intro sgn ne last acc crev cls rest
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
      have h3 : binScanStep true (mkBinScanState 3 sgn ne last acc crev cls) =
          mkBinScanState 4 sgn ne last acc crev cls := by
        dsimp only [binScanStep, mkBinScanState]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have h03 : (unary 3 == unary 0) = false := by decide
        have h13 : (unary 3 == unary 1) = false := by decide
        have h23 : (unary 3 == unary 2) = false := by decide
        have hs : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
        have hn : ([ne] == [true]) = ne := by cases ne <;> rfl
        have hl : ([last] == [true]) = last := by cases last <;> rfl
        simp [h03, h13, h23, hs, hn, hl]
      have h4 : binScanStep b (mkBinScanState 4 sgn ne last acc crev cls) =
          mkBinScanState 3 sgn true b (b :: acc) crev cls := by
        dsimp only [binScanStep, mkBinScanState]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have h04 : (unary 4 == unary 0) = false := by decide
        have h14 : (unary 4 == unary 1) = false := by decide
        have h24 : (unary 4 == unary 2) = false := by decide
        have h34 : (unary 4 == unary 3) = false := by decide
        have hs : ([sgn] == [true]) = sgn := by cases sgn <;> rfl
        simp [h04, h14, h24, h34, hs]
      rw [h3, h4, ih sgn true b (b :: acc) crev cls rest]
      simp only [List.isEmpty_cons, Bool.not_false, Bool.or_true,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      cases bs with
      | nil => simp
      | cons b2 bs2 => simp [List.getLast_cons]

private theorem isCanonicalBits_getLast (b : Bool) (bs : BWord)
    (h : isCanonicalBits (b :: bs) = true) :
    (b :: bs).getLast (by simp) = true := by
  induction bs generalizing b with
  | nil => simpa [isCanonicalBits] using h
  | cons b2 bs2 ih =>
      simp only [List.getLast_cons (List.cons_ne_nil b2 bs2)]
      exact ih b2 h

private theorem binScan_encodeNatPrefix (v : Nat) (sgn : Bool) (crev cls rest : BWord) :
    (natBinPrefix v ++ rest).foldl (fun st b => binScanStep b st)
        (mkBinScanState 3 sgn false false [] crev cls) =
      rest.foldl (fun st b => binScanStep b st)
        (mkBinScanState 1 false false false []
          (pairWord (pairWord [sgn] (natToBits v).reverse) crev) cls) := by
  dsimp only [natBinPrefix]
  rw [List.append_assoc, List.cons_append, List.nil_append, binScan_natBits]
  simp only [Bool.false_or, List.append_nil, List.foldl_cons]
  have hcan := isCanonicalBits_natToBits v
  have hstep : binScanStep false (mkBinScanState 3 sgn (!(natToBits v).isEmpty)
      (if h : (natToBits v).isEmpty then false
       else (natToBits v).getLast (fun he => by simp [he] at h))
      (natToBits v).reverse crev cls) =
      mkBinScanState 1 false false false []
        (pairWord (pairWord [sgn] (natToBits v).reverse) crev) cls := by
    dsimp only [binScanStep, mkBinScanState]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have h03 : (unary 3 == unary 0) = false := by decide
    have h13 : (unary 3 == unary 1) = false := by decide
    have h23 : (unary 3 == unary 2) = false := by decide
    simp only [h03, h13, h23, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases hbits : natToBits v with
    | nil => simp
    | cons b bs =>
        rw [hbits] at hcan
        have hgl := isCanonicalBits_getLast b bs hcan
        simp [hgl]
  rw [hstep]

private theorem binScan_encodeClause (c : BinClause)
    (crev : List BWord) (cls rest : BWord) :
    (encodeClauseBin c ++ rest).foldl (fun st b => binScanStep b st)
        (mkBinScanState 1 false false false [] (encodePairList crev) cls) =
      rest.foldl (fun st b => binScanStep b st)
        (mkBinScanState 0 false false false [] []
          (pairWord (encodePairList ((c.map (fun l =>
            pairWord [l.pos] (natToBits l.var).reverse)).reverse ++ crev)) cls)) := by
  induction c generalizing crev with
  | nil =>
      simp only [encodeClauseBin, List.singleton_append, List.foldl_cons,
        List.map_nil, List.reverse_nil, List.nil_append]
      dsimp only [binScanStep, mkBinScanState]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      have h01 : (unary 1 == unary 0) = false := by decide
      simp [h01]
  | cons l ls ih =>
      simp only [encodeClauseBin, encodeLiteralBin,
        List.cons_append, List.append_assoc, List.foldl_cons]
      have h1 : binScanStep true (mkBinScanState 1 false false false [] (encodePairList crev) cls) =
          mkBinScanState 2 false false false [] (encodePairList crev) cls := by
        dsimp only [binScanStep, mkBinScanState]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have h01 : (unary 1 == unary 0) = false := by decide
        simp [h01]
      have h2 : binScanStep l.pos (mkBinScanState 2 false false false [] (encodePairList crev) cls) =
          mkBinScanState 3 l.pos false false [] (encodePairList crev) cls := by
        dsimp only [binScanStep, mkBinScanState]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        have h02 : (unary 2 == unary 0) = false := by decide
        have h12 : (unary 2 == unary 1) = false := by decide
        simp [h02, h12]
      rw [h1, h2, binScan_encodeNatPrefix l.var l.pos (encodePairList crev) cls]
      change (encodeClauseBin ls ++ rest).foldl (fun st b => binScanStep b st)
          (mkBinScanState 1 false false false []
            (encodePairList (pairWord [l.pos] (natToBits l.var).reverse :: crev)) cls) = _
      rw [ih (pairWord [l.pos] (natToBits l.var).reverse :: crev)]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem binScan_encodeFormula (F : BinCNF) :
    binScan (encodeFormulaBin F) =
      mkBinScanState 6 false false false [] []
        (encodePairList (F.reverse.map fun c =>
          encodePairList ((c.map fun l =>
            pairWord [l.pos] (natToBits l.var).reverse).reverse))) := by
  rw [binScan_eq_foldl]
  have hgen : ∀ (G : BinCNF) (cls : List BWord),
      (encodeFormulaBin G).foldl (fun st b => binScanStep b st)
          (mkBinScanState 0 false false false [] [] (encodePairList cls)) =
        mkBinScanState 6 false false false [] []
          (encodePairList ((G.map fun c =>
            encodePairList ((c.map fun l =>
              pairWord [l.pos] (natToBits l.var).reverse).reverse)).reverse ++ cls)) := by
    intro G
    induction G with
    | nil =>
        intro cls
        simp only [encodeFormulaBin, List.foldl_cons, List.foldl_nil,
          List.map_nil, List.reverse_nil, List.nil_append, binScanStep_tag0,
          Bool.false_eq_true, ↓reduceIte]
    | cons c cs ih =>
        intro cls
        simp only [encodeFormulaBin, List.cons_append, List.foldl_cons, binScanStep_tag0,
          ↓reduceIte]
        change (encodeClauseBin c ++ encodeFormulaBin cs).foldl (fun st b => binScanStep b st)
          (mkBinScanState 1 false false false [] (encodePairList []) (encodePairList cls)) = _
        rw [binScan_encodeClause c [] (encodePairList cls)]
        simp only [List.append_nil]
        have hrec := ih (encodePairList ((c.map fun l =>
          pairWord [l.pos] (natToBits l.var).reverse).reverse) :: cls)
        change (encodeFormulaBin cs).foldl (fun st b => binScanStep b st)
          (mkBinScanState 0 false false false [] [] (encodePairList (encodePairList
            ((c.map fun l => pairWord [l.pos] (natToBits l.var).reverse).reverse) :: cls))) = _
        rw [hrec]
        simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
  have htop := hgen F []
  simp only [List.append_nil] at htop
  change (encodeFormulaBin F).foldl (fun st b => binScanStep b st)
    (mkBinScanState 0 false false false [] [] (encodePairList [])) = _
  rw [List.map_reverse]
  exact htop

private theorem isCanonicalBits_append_true (bs : BWord) :
    isCanonicalBits (bs ++ [true]) = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases rest with
      | nil => rfl
      | cons b2 bs2 =>
          simp only [List.cons_append, isCanonicalBits] at ih ⊢
          exact ih

private def scanNatAux : BWord → BWord → Option (BWord × BWord)
  | acc, false :: rest => some (acc.reverse, rest)
  | acc, true :: b :: rest => scanNatAux (b :: acc) rest
  | _, _ => none

private theorem scanNatAux_len_lt : ∀ (xs acc bs rest : BWord),
    scanNatAux acc xs = some (bs, rest) → rest.length < xs.length
  | [], _, _, _, h => by simp [scanNatAux] at h
  | false :: r, acc, bs, rest, h => by
      simp only [scanNatAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
  | [true], _, _, _, h => by simp [scanNatAux] at h
  | true :: b :: r, acc, bs, rest, h => by
      simp only [scanNatAux] at h
      have hlt := scanNatAux_len_lt r (b :: acc) bs rest h
      simp only [List.length_cons]; omega

private theorem scanNatAux_eq_append : ∀ (w acc bs rest : BWord),
    scanNatAux acc w = some (bs, rest) →
    ∃ suf : BWord, bs = acc.reverse ++ suf ∧
      w = suf.flatMap (fun b => [true, b]) ++ false :: rest
  | [], _, _, _, h => by simp [scanNatAux] at h
  | false :: r, acc, bs, rest, h => by
      simp only [scanNatAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp, rfl⟩
  | [true], _, _, _, h => by simp [scanNatAux] at h
  | true :: b :: r, acc, bs, rest, h => by
      simp only [scanNatAux] at h
      obtain ⟨suf, hbs, hw⟩ := scanNatAux_eq_append r (b :: acc) bs rest h
      refine ⟨b :: suf, ?_, ?_⟩
      · simp only [hbs, List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [hw]

private theorem parseNatBin_of_scanNatAux {w bs rest : BWord}
    (hs : scanNatAux [] w = some (bs, rest)) (hcan : isCanonicalBits bs = true) :
    parseNatBin w = some (bitsToNat bs, rest) := by
  obtain ⟨suf, hbs, hw⟩ := scanNatAux_eq_append w [] bs rest hs
  simp only [List.reverse_nil, List.nil_append] at hbs
  subst hbs
  have hnt := natToBits_bitsToNat hcan
  have hprf : bs.flatMap (fun b => [true, b]) ++ false :: rest =
      natBinPrefix (bitsToNat bs) ++ rest := by
    dsimp only [natBinPrefix]
    rw [hnt, List.append_assoc, List.cons_append, List.nil_append]
  rw [hw, hprf, parseNatBin_append]

private theorem parseLiteralBin_len_lt {xs rest : BWord} {l : BinLiteral}
    (h : parseLiteralBin xs = some (l, rest)) : rest.length < xs.length := by
  cases xs with
  | nil => simp [parseLiteralBin] at h
  | cons pos rr =>
      simp only [parseLiteralBin, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v, r'⟩, hnat, _, rfl⟩
      have hps := parseNatBin_sound hnat
      rw [hps]
      have := natBinPrefix_length v
      simp only [List.length_cons, List.length_append]
      omega

private theorem parseClauseBin_mono : ∀ {f₁ f₂ : Nat} {xs rest : BWord} {c : BinClause},
    f₁ ≤ f₂ → parseClauseBin f₁ xs = some (c, rest) → parseClauseBin f₂ xs = some (c, rest)
  | 0, _, _, _, _, _, h => by simp [parseClauseBin] at h
  | f₁ + 1, f₂, xs, rest, c, hle, h => by
      cases f₂ with
      | zero => omega
      | succ f₂' =>
          cases xs with
          | nil => simp [parseClauseBin] at h
          | cons b r =>
              cases b
              · simpa [parseClauseBin] using h
              · simp only [parseClauseBin, Bind.bind, Option.bind] at h ⊢
                obtain ⟨⟨l, r₁⟩, hl, h2⟩ := Option.bind_eq_some_iff.mp h
                dsimp only at h2
                obtain ⟨⟨ls, r₂⟩, hc, h3⟩ := Option.bind_eq_some_iff.mp h2
                dsimp only at h3
                rw [hl]
                dsimp only
                rw [parseClauseBin_mono (Nat.succ_le_succ_iff.mp hle) hc]
                exact h3

private theorem parseFormulaBin_mono : ∀ {f₁ f₂ : Nat} {xs rest : BWord} {F : BinCNF},
    f₁ ≤ f₂ → parseFormulaBin f₁ xs = some (F, rest) → parseFormulaBin f₂ xs = some (F, rest)
  | 0, _, _, _, _, _, h => by simp [parseFormulaBin] at h
  | f₁ + 1, f₂, xs, rest, F, hle, h => by
      cases f₂ with
      | zero => omega
      | succ f₂' =>
          cases xs with
          | nil => simp [parseFormulaBin] at h
          | cons b r =>
              cases b
              · simpa [parseFormulaBin] using h
              · simp only [parseFormulaBin, Bind.bind, Option.bind] at h ⊢
                obtain ⟨⟨c, r₁⟩, hc, h2⟩ := Option.bind_eq_some_iff.mp h
                dsimp only at h2
                obtain ⟨⟨cs, r₂⟩, hf, h3⟩ := Option.bind_eq_some_iff.mp h2
                dsimp only at h3
                rw [parseClauseBin_mono (Nat.succ_le_succ_iff.mp hle) hc]
                dsimp only
                rw [parseFormulaBin_mono (Nat.succ_le_succ_iff.mp hle) hf]
                exact h3

private theorem parseClauseBin_len_lt : ∀ {fuel : Nat} {xs rest : BWord} {c : BinClause},
    parseClauseBin fuel xs = some (c, rest) → rest.length < xs.length
  | 0, _, _, _, h => by simp [parseClauseBin] at h
  | fuel + 1, xs, rest, c, h => by
      cases xs with
      | nil => simp [parseClauseBin] at h
      | cons b r =>
          cases b
          · simp only [parseClauseBin, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩; simp
          · simp only [parseClauseBin, Bind.bind, Option.bind] at h
            obtain ⟨⟨l, r₁⟩, hl, h2⟩ := Option.bind_eq_some_iff.mp h
            dsimp only at h2
            obtain ⟨⟨ls, r₂⟩, hc, h3⟩ := Option.bind_eq_some_iff.mp h2
            dsimp only [pure] at h3
            simp only [Option.some.injEq, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, rfl⟩
            have hl1 : r₁.length < r.length := parseLiteralBin_len_lt hl
            have hlt2 : r₂.length < r₁.length := parseClauseBin_len_lt hc
            simp only [List.length_cons]; omega

private def ScanTagSpec (tag : Nat) (vrev : BWord) (w : BWord) : Prop :=
  match tag with
  | 0 => ∃ F, parseFormulaBin (w.length + 1) w = some (F, [])
  | 1 => ∃ c rest F, parseClauseBin (w.length + 1) w = some (c, rest) ∧
      parseFormulaBin (rest.length + 1) rest = some (F, [])
  | 2 => ∃ l rest₁ c rest₂ F, parseLiteralBin w = some (l, rest₁) ∧
      parseClauseBin (rest₁.length + 1) rest₁ = some (c, rest₂) ∧
      parseFormulaBin (rest₂.length + 1) rest₂ = some (F, [])
  | 3 => ∃ bs rest₁ c rest₂ F, scanNatAux vrev w = some (bs, rest₁) ∧
      isCanonicalBits bs = true ∧
      parseClauseBin (rest₁.length + 1) rest₁ = some (c, rest₂) ∧
      parseFormulaBin (rest₂.length + 1) rest₂ = some (F, [])
  | 4 => ∃ b w' bs rest₁ c rest₂ F, w = b :: w' ∧
      scanNatAux (b :: vrev) w' = some (bs, rest₁) ∧
      isCanonicalBits bs = true ∧
      parseClauseBin (rest₁.length + 1) rest₁ = some (c, rest₂) ∧
      parseFormulaBin (rest₂.length + 1) rest₂ = some (F, [])
  | 6 => w = []
  | _ => False

private theorem binScan_tag6_implies_spec : ∀ (n : Nat) (w : BWord), w.length = n →
    ∀ (tag : Nat) (sgn ne last : Bool) (vrev crev cls : BWord),
      tag ≤ 6 →
      (tag = 3 → (ne = true ↔ vrev ≠ []) ∧ (vrev ≠ [] → last = vrev.headD false)) →
      fstWord (w.foldl (fun st b => binScanStep b st) (mkBinScanState tag sgn ne last vrev crev cls)) =
        unary 6 →
      ScanTagSpec tag vrev w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro w hw tag sgn ne last vrev crev cls htag hinv hres
      cases w with
      | nil =>
          simp only [List.foldl_nil, mkBinScanState, fstWord_pairWord] at hres
          obtain rfl := unary_inj hres
          rfl
      | cons b w' =>
          simp only [List.foldl_cons] at hres
          if htag0 : tag = 0 then
            subst htag0
            simp only [binScanStep_tag0] at hres
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hres
              have hw' := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                6 false false false [] [] cls (by decide) (fun h => by cases h) hres
              dsimp only [ScanTagSpec] at hw' ⊢
              subst hw'
              exact ⟨[], rfl⟩
            · simp only [↓reduceIte] at hres
              have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                1 false false false [] [] cls (by decide) (fun h => by cases h) hres
              rcases hsub with ⟨c, rest, F, hc, hf⟩
              have hclt := parseClauseBin_len_lt hc
              have hcm := parseClauseBin_mono (show w'.length + 1 ≤ w'.length + 1 from le_refl _) hc
              have hfm := parseFormulaBin_mono (show rest.length + 1 ≤ w'.length + 1 by omega) hf
              refine ⟨c :: F, ?_⟩
              simp only [List.length_cons, parseFormulaBin, Bind.bind, Option.bind, hcm, hfm]
              rfl
          else if htag1 : tag = 1 then
            subst htag1
            simp only [binScanStep_tag1] at hres
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hres
              have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                0 false false false [] [] (pairWord crev cls) (by decide) (fun h => by cases h) hres
              rcases hsub with ⟨F, hf⟩
              exact ⟨[], w', F, rfl, hf⟩
            · simp only [↓reduceIte] at hres
              have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                2 false false false [] crev cls (by decide) (fun h => by cases h) hres
              rcases hsub with ⟨l, rest₁, c, rest₂, F, hl, hc, hf⟩
              have hcm := parseClauseBin_mono (show rest₁.length + 1 ≤ w'.length + 1 by
                have hlt := parseLiteralBin_len_lt hl; omega) hc
              refine ⟨l :: c, rest₂, F, ?_, hf⟩
              simp only [List.length_cons, parseClauseBin, Bind.bind, Option.bind, hl, hcm]
              rfl
          else if htag2 : tag = 2 then
            subst htag2
            simp only [binScanStep_tag2] at hres
            have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
              3 b false false [] crev cls (by decide)
              (fun _ => ⟨⟨(fun h => Bool.false_ne_true h |>.elim), (fun h => absurd rfl h)⟩,
                (fun h => absurd rfl h)⟩) hres
            rcases hsub with ⟨bs, rest₁, c, rest₂, F, hnat, hcan, hc, hf⟩
            have hpn := parseNatBin_of_scanNatAux hnat hcan
            refine ⟨⟨bitsToNat bs, b⟩, rest₁, c, rest₂, F, ?_, hc, hf⟩
            simp only [parseLiteralBin, hpn, Option.map_some]
          else if htag3 : tag = 3 then
            subst htag3
            simp only [binScanStep_tag3] at hres
            have ⟨hne, hlast⟩ := hinv rfl
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hres
              split_ifs at hres with hbad
              · rw [binScan_tag5_sink] at hres
                exact absurd (unary_inj hres) (by decide)
              · have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                  1 false false false [] (pairWord (pairWord [sgn] vrev) crev) cls
                  (by decide) (fun h => by cases h) hres
                rcases hsub with ⟨c, rest₂, F, hc, hf⟩
                refine ⟨vrev.reverse, w', c, rest₂, F, rfl, ?_, hc, hf⟩
                cases vrev with
                | nil => rfl
                | cons hv tv =>
                    have hne1 : ne = true := hne.mpr (by simp)
                    have hl1 : last = hv := hlast (by simp)
                    have hbt : hv = true := by cases hv <;> simp_all
                    subst hbt
                    simpa only [List.reverse_cons] using isCanonicalBits_append_true tv.reverse
            · simp only [↓reduceIte] at hres
              have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
                4 sgn ne last vrev crev cls (by decide) (fun h => by cases h) hres
              rcases hsub with ⟨b2, w2, bs, rest₁, c, rest₂, F, rfl, hnat, hcan, hc, hf⟩
              exact ⟨bs, rest₁, c, rest₂, F, hnat, hcan, hc, hf⟩
          else if htag4 : tag = 4 then
            subst htag4
            simp only [binScanStep_tag4] at hres
            have hsub := ih w'.length (by simp only [List.length_cons] at hw; omega) w' rfl
              3 sgn true b (b :: vrev) crev cls (by decide)
              (fun _ => ⟨⟨fun _ => by simp, fun _ => rfl⟩, fun _ => rfl⟩) hres
            rcases hsub with ⟨bs, rest₁, c, rest₂, F, hnat, hcan, hc, hf⟩
            exact ⟨b, w', bs, rest₁, c, rest₂, F, rfl, hnat, hcan, hc, hf⟩
          else if htag5 : tag = 5 then
            subst htag5
            simp only [binScanStep_tag5, binScan_tag5_sink] at hres
            exact absurd (unary_inj hres) (by decide)
          else
            have htag6 : tag = 6 := by omega
            subst htag6
            simp only [binScanStep_tag6, binScan_tag5_sink] at hres
            exact absurd (unary_inj hres) (by decide)

private theorem binScan_tag6_iff_decode_isSome (xs : BWord) :
    fstWord (binScan xs) = unary 6 ↔ (decodeFormulaBin xs).isSome = true := by
  constructor
  · intro h
    rw [binScan_eq_foldl] at h
    have hspec := binScan_tag6_implies_spec xs.length xs rfl 0 false false false [] [] []
      (by decide) (fun hc => by cases hc) h
    rcases hspec with ⟨F, hf⟩
    simp [decodeFormulaBin, hf]
  · intro h
    cases hd : decodeFormulaBin xs with
    | none => simp [hd] at h
    | some F =>
        have hxs := decodeFormulaBin_sound hd
        rw [hxs, binScan_encodeFormula]
        simp [mkBinScanState]

private def binExtractLitVar (litW _ : BWord) : BWord := sndWord litW

private def binExtractClauseVars (cW _ : BWord) : BWord :=
  pairListMapW binExtractLitVar cW []

private def binMapLitVar (litW vsW : BWord) : BWord :=
  pairWord (fstWord litW) (pairListIdxOfW (sndWord litW) vsW)

private def binMapClauseVars (cW vsW : BWord) : BWord :=
  pairListMapW binMapLitVar cW vsW

/-- Convert a binary-encoded CNF instance `xs` into a canonical `pairWord (unary n) (encodeCNFW cnf)`. -/
def binWordToCNFW (xs : BWord) : BWord :=
  let st := binScan xs
  if fstWord st == unary 6 then
    let clsRev := binScanClausesRev st
    let allVars := pairListFlatMapW binExtractClauseVars clsRev []
    let vars := pairListDedupW allVars
    let nW := if vars.isEmpty then [true, false] else pairListLenW vars
    let cnfW := pairListMapW binMapClauseVars clsRev vars
    pairWord nW cnfW
  else
    pairWord [true, false]
      (encodeCNFW [[⟨⟨0, Nat.zero_lt_one⟩, true⟩], [⟨⟨0, Nat.zero_lt_one⟩, false⟩]])

private theorem core_binExtractLitVar :
    CorePolyTimeFn (fun p => binExtractLitVar (fstWord p) (sndWord p)) :=
  (core_snd_of core_fst).of_eq fun _ => rfl

private theorem core_binExtractClauseVars :
    CorePolyTimeFn (fun p => binExtractClauseVars (fstWord p) (sndWord p)) :=
  core_pairListPolyMapW_of core_fst (core_const []) core_binExtractLitVar 1 0 0 (fun _ item => by
    dsimp only [binExtractLitVar]
    have hs := sndWord_length_le item
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]
    exact hs)

private theorem core_binExtractAllVars :
    CorePolyTimeFn
      (fun xs => pairListFlatMapW binExtractClauseVars (binScanClausesRev (binScan xs)) []) := by
  have hclsRev : CorePolyTimeFn (fun xs => binScanClausesRev (binScan xs)) :=
    core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_binScan)))))
  refine (core_pairListFlatMapW_of hclsRev core_binExtractClauseVars 3 0 0 (fun _ item => by
    dsimp only [binExtractClauseVars]
    have hlen := pairListMapW_length_le binExtractLitVar item [] 1 0 0 (fun it => by
      dsimp only [binExtractLitVar]
      have hs := sndWord_length_le it
      simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]
      exact hs)
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.length_nil] at hlen ⊢
    omega)).of_eq fun xs => pairListStateFoldl_congr fun _ _ => rfl

private theorem core_binMapLitVar :
    CorePolyTimeFn (fun p => binMapLitVar (fstWord p) (sndWord p)) :=
  (core_pair (core_fst_of core_fst)
    (core_pairListIdxOfW_of (core_snd_of core_fst) core_snd)).of_eq fun _ => rfl

private theorem binMapLitVar_length_le (item vsW : BWord) :
    (binMapLitVar item vsW).length ≤ 2 * item.length + 2 * (vsW.length + 1) := by
  dsimp only [binMapLitVar]
  rw [pairWord_length]
  have hf := fstWord_length_le item
  have hi := pairListIdxOfW_length_le (sndWord item) vsW
  omega

private theorem core_binMapClauseVars :
    CorePolyTimeFn (fun p => binMapClauseVars (fstWord p) (sndWord p)) :=
  core_pairListPolyMapW_of core_fst core_snd core_binMapLitVar 2 1 2 (fun v item => by
    rw [Nat.pow_one]
    have hbm := binMapLitVar_length_le item (sndWord v)
    have hv := sndWord_length_le v
    have hmul : item.length ≤ (v.length + 1) * item.length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hmul2 : 2 * item.length ≤ 2 * (v.length + 1) * item.length := by
      calc 2 * item.length ≤ 2 * ((v.length + 1) * item.length) := Nat.mul_le_mul_left 2 hmul
        _ = 2 * (v.length + 1) * item.length := (Nat.mul_assoc 2 _ _).symm
    omega)

private theorem binMapClauseVars_length_le (item vsW : BWord) :
    (binMapClauseVars item vsW).length ≤ 9 * (vsW.length + 1) * item.length := by
  dsimp only [binMapClauseVars]
  have hlen := pairListMapW_length_le binMapLitVar item vsW 2 2 1 (fun it => by
    rw [Nat.pow_one]
    exact binMapLitVar_length_le it vsW)
  rw [Nat.pow_one] at hlen
  exact hlen

/-- `binWordToCNFW` runs in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_binWordToCNFW : CorePolyTimeFn binWordToCNFW := by
  have hclsRev : CorePolyTimeFn (fun xs => binScanClausesRev (binScan xs)) :=
    core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_binScan)))))
  have hvars := core_pairListDedupW_of core_binExtractAllVars
  obtain ⟨Cv, Dv, hCv⟩ := core_out_len_bound hvars
  have hnW := core_ite (core_isNil_of hvars) (core_const [true, false]) (core_pairListLenW_of hvars)
  have hcnfW := core_pairListPolyMapW_of hclsRev hvars core_binMapClauseVars (9 * Cv + 9) Dv 0
    (fun xs item => by
      let vsW := pairListDedupW (pairListFlatMapW binExtractClauseVars (binScanClausesRev (binScan xs)) [])
      have hlen := binMapClauseVars_length_le item vsW
      have hvd : vsW.length ≤ Cv * (xs.length + 1) ^ Dv := hCv xs
      have h1 : 1 ≤ (xs.length + 1) ^ Dv := Nat.pow_pos (Nat.succ_pos _)
      have hm1 : 9 * (vsW.length + 1) ≤ (9 * Cv + 9) * (xs.length + 1) ^ Dv := by
        calc 9 * (vsW.length + 1)
            ≤ 9 * (Cv * (xs.length + 1) ^ Dv + 1) := Nat.mul_le_mul_left 9 (Nat.succ_le_succ hvd)
          _ = 9 * Cv * (xs.length + 1) ^ Dv + 9 := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
          _ ≤ 9 * Cv * (xs.length + 1) ^ Dv + 9 * (xs.length + 1) ^ Dv :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_right 9 h1) _
          _ = (9 * Cv + 9) * (xs.length + 1) ^ Dv := (Nat.add_mul _ _ _).symm
      have hm2 := Nat.mul_le_mul_right item.length hm1
      calc (binMapClauseVars item vsW).length
          ≤ 9 * (vsW.length + 1) * item.length := hlen
        _ ≤ (9 * Cv + 9) * (xs.length + 1) ^ Dv * item.length := hm2
        _ ≤ (9 * Cv + 9) * (xs.length + 1) ^ Dv * item.length + 0 * (xs.length + 1) ^ Dv :=
            Nat.le_add_right _ _)
  refine (core_ite (core_eq (core_fst_of core_binScan) (core_const (unary 6)))
    (core_pair hnW hcnfW)
    (core_const (pairWord [true, false]
      (encodeCNFW [[⟨⟨0, Nat.zero_lt_one⟩, true⟩], [⟨⟨0, Nat.zero_lt_one⟩, false⟩]])))).of_eq fun xs => ?_
  dsimp only [binWordToCNFW]
  simp only [head?_singleton_eq]

private theorem idxOf_lt_and_getElem {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α)
    (h : a ∈ xs) : ∃ hlt : xs.idxOf a < xs.length, xs[xs.idxOf a]'hlt = a := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      by_cases hy : y = a
      · subst hy
        simp only [List.idxOf_cons_self]
        exact ⟨Nat.succ_pos _, rfl⟩
      · have hmem : a ∈ ys := by
          simp only [List.mem_cons] at h
          rcases h with rfl | hys
          · exact absurd rfl hy
          · exact hys
        obtain ⟨hlt, hget⟩ := ih hmem
        have hne : (y == a) = false := beq_false_of_ne hy
        have hidx : (y :: ys).idxOf a = ys.idxOf a + 1 := by
          simp only [List.idxOf_cons, hne]
          rfl
        have hlt' : (y :: ys).idxOf a < (y :: ys).length := by
          rw [hidx, List.length_cons]; omega
        refine ⟨hlt', ?_⟩
        simp only [hidx]
        exact hget

private theorem idxOf_lt_of_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    xs.idxOf a < xs.length := (idxOf_lt_and_getElem a xs h).1

private theorem encodeClauseBin_lit_count_le (c : BinClause) :
    c.length ≤ (encodeClauseBin c).length := by
  induction c with
  | nil => simp [encodeClauseBin]
  | cons l ls ih =>
      simp only [encodeClauseBin, encodeLiteralBin, List.length_cons, List.length_append]
      omega

private theorem encodeFormulaBin_counts_le (F : BinCNF) :
    F.length ≤ (encodeFormulaBin F).length ∧
      (F.flatMap fun c => c.map fun l => l.var).length ≤ (encodeFormulaBin F).length := by
  induction F with
  | nil => simp [encodeFormulaBin]
  | cons c cs ih =>
      simp only [encodeFormulaBin, List.length_cons, List.length_append, List.flatMap_cons]
      have hc := encodeClauseBin_lit_count_le c
      rw [List.length_map]
      omega

private theorem binExtractClauseVars_encode (c : BinClause) :
    binExtractClauseVars
        (encodePairList (c.reverse.map fun l => pairWord [l.pos] (natToBits l.var).reverse)) [] =
      encodePairList (c.reverse.map fun l => (natToBits l.var).reverse) := by
  dsimp only [binExtractClauseVars]
  rw [pairListMapW_encode, List.map_map]
  simp only [Function.comp_def, binExtractLitVar, sndWord_pairWord]

private theorem binExtractAllVars_encode (F : BinCNF) :
    pairListFlatMapW binExtractClauseVars
        (encodePairList (F.reverse.map fun c =>
          encodePairList (c.reverse.map fun l => pairWord [l.pos] (natToBits l.var).reverse))) [] =
      encodePairList (F.reverse.flatMap fun c => c.reverse.map fun l => (natToBits l.var).reverse) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode, ← List.map_reverse]
  have hgen : ∀ (as : List BinClause) (bs : List BWord),
      (as.map fun c =>
          encodePairList (c.reverse.map fun l => pairWord [l.pos] (natToBits l.var).reverse)).foldl
        (fun st item => pairListConcatW (binExtractClauseVars item []) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap fun c => c.reverse.map fun l => (natToBits l.var).reverse) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; simp
    | cons a rest ih =>
        intro bs
        simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [binExtractClauseVars_encode a, pairListConcatW_encode]
        exact ih ((a.reverse.map fun l => (natToBits l.var).reverse) ++ bs)
  have h0 := hgen F []
  rw [List.append_nil] at h0
  rw [List.reverse_reverse]
  exact h0

/-- Correctness and size bounds for `binWordToCNFW xs` relative to `satWordBin xs`. -/
theorem binWordToCNFW_spec (xs : BWord) :
    ∃ (n : Nat) (cnf : CNF n), 1 ≤ n ∧ n ≤ xs.length + 1 ∧ cnf.length ≤ xs.length + 2 ∧
      binWordToCNFW xs = pairWord (unary n) (encodeCNFW cnf) ∧
      (satWordBin xs = true ↔ ∃ α : Fin n → Bool, PigeonholeTreeResolution.CNF.eval cnf α = true) := by
  by_cases htag6 : fstWord (binScan xs) = unary 6
  · have hsome : (decodeFormulaBin xs).isSome = true :=
      (binScan_tag6_iff_decode_isSome xs).mp htag6
    cases hd : decodeFormulaBin xs with
    | none => simp [hd] at hsome
    | some F =>
        have hxs := decodeFormulaBin_sound hd
        have hscan : binScan xs = mkBinScanState 6 false false false [] []
            (encodePairList (F.reverse.map fun c =>
              encodePairList (c.reverse.map fun l =>
                pairWord [l.pos] (natToBits l.var).reverse))) := by
          rw [hxs, binScan_encodeFormula]
          simp only [List.map_reverse]
        have hclsRev : binScanClausesRev (binScan xs) = encodePairList (F.reverse.map fun c =>
            encodePairList (c.reverse.map fun l =>
              pairWord [l.pos] (natToBits l.var).reverse)) := by
          rw [hscan]
          dsimp only [binScanClausesRev, mkBinScanState]
          rw [sndWord_pairWord, sndWord_pairWord, sndWord_pairWord, sndWord_pairWord,
            sndWord_pairWord, sndWord_pairWord]
        let allVarsList : List BWord := F.reverse.flatMap fun c =>
          c.reverse.map fun l => (natToBits l.var).reverse
        have hallVars : pairListFlatMapW binExtractClauseVars (binScanClausesRev (binScan xs)) [] =
            encodePairList allVarsList := by
          rw [hclsRev]
          exact binExtractAllVars_encode F
        obtain ⟨vs, hvs_eq, hvs_nd, hvs_mem, hvs_len⟩ := pairListDedupW_encode allVarsList
        have hmem_var : ∀ c ∈ F, ∀ l ∈ c, (natToBits l.var).reverse ∈ vs := by
          intro c hc l hl
          rw [hvs_mem]
          simp only [allVarsList, List.mem_flatMap, List.mem_map, List.mem_reverse]
          exact ⟨c, hc, l, hl, rfl⟩
        let n := max 1 vs.length
        have hn1 : 1 ≤ n := Nat.le_max_left 1 vs.length
        obtain ⟨hF_len, hflat_len⟩ := encodeFormulaBin_counts_le F
        have hall_len : allVarsList.length = (F.flatMap fun c => c.map fun l => l.var).length := by
          dsimp only [allVarsList]
          clear htag6 hsome hd hxs hscan hclsRev hallVars hvs_eq hvs_nd hvs_mem hvs_len hmem_var hF_len hflat_len
          induction F with
          | nil => simp
          | cons c cs ih =>
              simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, List.length_map, List.length_reverse]
              rw [ih]
              omega
        have hn_le : n ≤ xs.length + 1 := by
          rw [hxs]
          dsimp only [n]
          omega
        let encLit : BinLiteral → Lit n := fun l =>
          if hmem : (natToBits l.var).reverse ∈ vs then
            ⟨⟨vs.idxOf (natToBits l.var).reverse,
              Nat.lt_of_lt_of_le (idxOf_lt_of_mem hmem) (Nat.le_max_right 1 vs.length)⟩, l.pos⟩
          else
            ⟨⟨0, hn1⟩, l.pos⟩
        let cnf : CNF n := F.reverse.map fun c => c.reverse.map encLit
        have hcnf_len : cnf.length ≤ xs.length + 2 := by
          rw [hxs]
          simp only [cnf, List.length_map, List.length_reverse]
          omega
        refine ⟨n, cnf, hn1, hn_le, hcnf_len, ?_, ?_⟩
        · dsimp only [binWordToCNFW]
          simp only [htag6, beq_self_eq_true, ↓reduceIte]
          rw [hallVars, hvs_eq]
          have hnW : (if (encodePairList vs).isEmpty then [true, false] else pairListLenW (encodePairList vs)) =
              unary n := by
            cases vs with
            | nil =>
                simp only [encodePairList, List.isEmpty_nil, ↓reduceIte, n, List.length_nil]
                rfl
            | cons v vs' =>
                have hne : (encodePairList (v :: vs')).isEmpty = false := by
                  simp only [encodePairList]
                  have hpos : 0 < (pairWord v (encodePairList vs')).length := by
                    rw [pairWord_length]; omega
                  cases hw : pairWord v (encodePairList vs') with
                  | nil => rw [hw] at hpos; cases hpos
                  | cons _ _ => rfl
                simp only [hne, Bool.false_eq_true, ↓reduceIte, pairListLenW_encode]
                rw [show (v :: vs').length = n by simp only [n, List.length_cons]; omega]
          have hcnfW : pairListMapW binMapClauseVars (binScanClausesRev (binScan xs)) (encodePairList vs) =
              encodeCNFW cnf := by
            rw [hclsRev, pairListMapW_encode]
            dsimp only [encodeCNFW, cnf]
            rw [List.map_map, List.map_map]
            congr 1
            refine List.map_congr_left fun c hc => ?_
            have hcF : c ∈ F := List.mem_reverse.mp hc
            dsimp only [Function.comp_def, binMapClauseVars, encodeClauseW]
            rw [pairListMapW_encode, List.map_map, List.map_map]
            congr 1
            refine List.map_congr_left fun l hl => ?_
            have hlC : l ∈ c := List.mem_reverse.mp hl
            have hmem := hmem_var c hcF l hlC
            dsimp only [Function.comp_def, binMapLitVar, encodeLitW, encLit]
            rw [fstWord_pairWord, sndWord_pairWord, pairListIdxOfW_encode _ vs hmem]
            simp only [hmem, ↓reduceDIte]
          rw [hnW, hcnfW]
        · rw [hxs, satWordBin_encodeFormulaBin_iff]
          constructor
          · rintro ⟨σ, hσ⟩
            refine ⟨fun i => if hi : i.val < vs.length then σ (bitsToNat vs[i.val].reverse) else false, ?_⟩
            simp only [cnf, PigeonholeTreeResolution.CNF.eval, List.all_map, List.all_reverse]
            rw [List.all_eq_true]
            intro c hc
            simp only [evalFormula, List.all_eq_true] at hσ
            have hcsat := hσ c hc
            simp only [Function.comp_def, PigeonholeTreeResolution.Clause.eval, List.any_map,
              List.any_reverse, evalClause, List.any_eq_true] at hcsat ⊢
            obtain ⟨l, hl, hle⟩ := hcsat
            refine ⟨l, hl, ?_⟩
            have hmem := hmem_var c hc l hl
            obtain ⟨hlt, hget⟩ := idxOf_lt_and_getElem (natToBits l.var).reverse vs hmem
            have hvar : bitsToNat (vs[vs.idxOf (natToBits l.var).reverse]'hlt).reverse = l.var := by
              rw [hget, List.reverse_reverse, bitsToNat_natToBits]
            dsimp only [encLit, PigeonholeTreeResolution.Lit.eval, evalLiteral] at hle ⊢
            simp only [hmem, ↓reduceDIte, hlt, hvar]
            cases hlpos : l.pos <;> simp [hlpos] at hle ⊢ <;> exact hle
          · rintro ⟨α, hα⟩
            refine ⟨fun k => if hk : (natToBits k).reverse ∈ vs then
                α ⟨vs.idxOf (natToBits k).reverse,
                  Nat.lt_of_lt_of_le (idxOf_lt_of_mem hk) (Nat.le_max_right 1 vs.length)⟩
              else false, ?_⟩
            simp only [evalFormula, List.all_eq_true]
            intro c hc
            simp only [cnf, PigeonholeTreeResolution.CNF.eval, List.all_map, List.all_reverse,
              List.all_eq_true] at hα
            have hcsat := hα c hc
            simp only [Function.comp_def, PigeonholeTreeResolution.Clause.eval, List.any_map,
              List.any_reverse, List.any_eq_true, evalClause] at hcsat ⊢
            obtain ⟨l, hl, hle⟩ := hcsat
            refine ⟨l, hl, ?_⟩
            have hmem := hmem_var c hc l hl
            dsimp only [encLit, PigeonholeTreeResolution.Lit.eval, evalLiteral] at hle ⊢
            simp only [hmem, ↓reduceDIte] at hle ⊢
            cases hlpos : l.pos <;> simp [hlpos] at hle ⊢ <;> exact hle
  · have hnot : (decodeFormulaBin xs).isSome = false := by
      cases hd : (decodeFormulaBin xs).isSome
      · rfl
      · exact absurd ((binScan_tag6_iff_decode_isSome xs).mpr hd) htag6
    have hdnone : decodeFormulaBin xs = none := by
      cases hd : decodeFormulaBin xs
      · rfl
      · simp [hd] at hnot
    have hunsat_w : satWordBin xs = false := satWordBin_malformed hdnone
    let cnfBad : CNF 1 := [[⟨⟨0, Nat.zero_lt_one⟩, true⟩], [⟨⟨0, Nat.zero_lt_one⟩, false⟩]]
    have hbeq : (fstWord (binScan xs) == unary 6) = false := beq_false_of_ne htag6
    refine ⟨1, cnfBad, le_refl 1, by omega, by simp [cnfBad], ?_, ?_⟩
    · dsimp only [binWordToCNFW]
      rw [hbeq]
      rfl
    · rw [hunsat_w]
      constructor
      · intro h; simp at h
      · rintro ⟨α, ha⟩
        simp [cnfBad, PigeonholeTreeResolution.CNF.eval, PigeonholeTreeResolution.Clause.eval,
          PigeonholeTreeResolution.Lit.eval] at ha

private def unaryLeStep (st : BWord) : BWord :=
  match fstWord st with
  | [] => st
  | false :: rest => pairWord rest (sndWord st)
  | true :: rest =>
      match sndWord (sndWord st) with
      | true :: br => pairWord rest (pairWord [true] br)
      | _ => pairWord rest (pairWord [false] [])

/-- Unary order comparison `a ≤ b` on `unary` words. -/
def unaryLeW (aW bW : BWord) : Bool :=
  fstWord (sndWord (aW.foldl (fun st _ => unaryLeStep st)
    (pairWord aW (pairWord [true] bW)))) == [true]

/-- Exact specification of `unaryLeW (unary a) (unary b)`. -/
theorem unaryLeW_eq (a b : Nat) : unaryLeW (unary a) (unary b) = decide (a ≤ b) := by
  dsimp only [unaryLeW]
  have hfalse : ∀ (ys remA : BWord), ys.length = remA.length →
      ys.foldl (fun st _ => unaryLeStep st) (pairWord remA (pairWord [false] [])) =
        pairWord [] (pairWord [false] []) := by
    intro ys
    induction ys with
    | nil =>
        intro remA hlen
        cases remA with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons _ ys' ih =>
        intro remA hlen
        cases remA with
        | nil => simp at hlen
        | cons x xs' =>
            simp only [List.length_cons] at hlen
            rw [List.foldl_cons]
            have hst : unaryLeStep (pairWord (x :: xs') (pairWord [false] [])) =
                pairWord xs' (pairWord [false] []) := by
              cases x <;> simp [unaryLeStep, fstWord_pairWord, sndWord_pairWord]
            rw [hst]
            exact ih xs' (by omega)
  have hgen : ∀ (k b' : Nat),
      ∃ remB : BWord, (unary k).foldl (fun st _ => unaryLeStep st)
        (pairWord (unary k) (pairWord [true] (unary b'))) =
      pairWord [] (pairWord [decide (k ≤ b')] remB) := by
    intro k
    induction k with
    | zero =>
        intro b'
        refine ⟨unary b', ?_⟩
        simp [unary, unaryLeStep, fstWord_pairWord, sndWord_pairWord]
    | succ k ih =>
        intro b'
        have hcons : unary (k + 1) = true :: unary k := by
          simp [unary, List.replicate_succ]
        rw [hcons, List.foldl_cons]
        cases b' with
        | zero =>
            refine ⟨[], ?_⟩
            have hst : unaryLeStep (pairWord (true :: unary k) (pairWord [true] (unary 0))) =
                pairWord (unary k) (pairWord [false] []) := by
              simp [unaryLeStep, unary, fstWord_pairWord, sndWord_pairWord]
            rw [hst, hfalse (unary k) (unary k) rfl]
            simp
        | succ b'' =>
            have hbcons : unary (b'' + 1) = true :: unary b'' := by
              simp [unary, List.replicate_succ]
            have hst : unaryLeStep
                (pairWord (true :: unary k) (pairWord [true] (unary (b'' + 1)))) =
                pairWord (unary k) (pairWord [true] (unary b'')) := by
              rw [hbcons]
              simp [unaryLeStep, fstWord_pairWord, sndWord_pairWord]
            rw [hst]
            obtain ⟨remB, hrec⟩ := ih b''
            refine ⟨remB, ?_⟩
            rw [hrec]
            simp
  obtain ⟨remB, h0⟩ := hgen a b
  rw [h0, sndWord_pairWord, fstWord_pairWord]
  cases decide (a ≤ b) <;> rfl

/-- `unaryLeW` preserves `CorePolyTimeFn`. -/
theorem core_unaryLeW_of {fa fb : BWord → BWord}
    (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => [unaryLeW (fa u) (fb u)]) := by
  let stepFn : Bool → BWord → BWord → BWord := fun _ st _ => unaryLeStep st
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_st := core_fst_of core_snd
    let p_rem := core_fst_of p_st
    let p_ca := core_snd_of p_st
    let p_br := core_snd_of p_ca
    let p_rest := core_tailW_of p_rem
    refine (core_ite (core_isNil_of p_rem) p_st
      (core_ite (core_headBit_bool_of p_rem)
        (core_ite (core_headBit_bool_of p_br)
          (core_pair p_rest (core_pair (core_const [true]) (core_tailW_of p_br)))
          (core_pair p_rest (core_const (pairWord [false] []))))
        (core_pair p_rest p_ca))).of_eq fun p => by
      dsimp only [stepFn, unaryLeStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b _ =>
          cases b
          · simp
          · cases sndWord (sndWord (fstWord (sndWord p))) with
            | nil => simp
            | cons c _ => cases c <;> simp
  obtain ⟨Ca, Da, hCa⟩ := core_out_len_bound hfa
  obtain ⟨Cb, Db, hCb⟩ := core_out_len_bound hfb
  let D := max Da Db
  let C := 2 * Ca + 2 * Cb + 12
  have hloop := core_loopBits_bounded hfa
    (core_pair hfa (core_pair (core_const [true]) hfb)) hstep
    (fun u st => ∃ rem flg remB, st = pairWord rem (pairWord flg remB) ∧
      rem.length ≤ (fa u).length ∧ flg.length ≤ 1 ∧ remB.length ≤ (fb u).length)
    C D
    (fun u => ⟨fa u, [true], fb u, rfl, le_rfl, le_rfl, le_rfl⟩)
    (fun u _ st ⟨rem, flg, remB, hst, hr, hf, hrb⟩ => by
      subst hst
      have ha := le_trans (hCa u) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Da Db)))
      have hb := le_trans (hCb u) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Da Db)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have hbd : (pairWord rem (pairWord flg remB)).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        have hsum : C * (u.length + 1) ^ D =
            2 * Ca * (u.length + 1) ^ D + 2 * Cb * (u.length + 1) ^ D + 12 * (u.length + 1) ^ D := by
          dsimp only [C]; simp only [Nat.add_mul, Nat.mul_assoc]
        have hm1 : 2 * rem.length ≤ 2 * Ca * (u.length + 1) ^ D := by
          calc 2 * rem.length ≤ 2 * (fa u).length := Nat.mul_le_mul_left 2 hr
            _ ≤ 2 * (Ca * (u.length + 1) ^ D) := Nat.mul_le_mul_left 2 ha
            _ = 2 * Ca * (u.length + 1) ^ D := (Nat.mul_assoc 2 _ _).symm
        have hm2 : 2 * flg.length + remB.length + 2 ≤
            2 * Cb * (u.length + 1) ^ D + 12 * (u.length + 1) ^ D := by
          have hb2 : remB.length ≤ 2 * Cb * (u.length + 1) ^ D := by
            calc remB.length ≤ (fb u).length := hrb
              _ ≤ Cb * (u.length + 1) ^ D := hb
              _ ≤ 2 * (Cb * (u.length + 1) ^ D) := Nat.le_mul_of_pos_left _ (by decide)
              _ = 2 * Cb * (u.length + 1) ^ D := (Nat.mul_assoc 2 _ _).symm
          omega
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn, unaryLeStep]
      rw [fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], flg, remB, rfl, hr, hf, hrb⟩
      | cons b rest =>
          have hrl : rest.length ≤ (fa u).length := by simp only [List.length_cons] at hr; omega
          cases b
          · exact ⟨rest, flg, remB, rfl, hrl, hf, hrb⟩
          · cases remB with
            | nil => exact ⟨rest, [false], [], rfl, hrl, le_rfl, Nat.zero_le _⟩
            | cons c br =>
                cases c
                · exact ⟨rest, [false], [], rfl, hrl, le_rfl, Nat.zero_le _⟩
                · exact ⟨rest, [true], br, rfl, hrl, le_rfl,
                    by simp only [List.length_cons] at hrb; omega⟩)
  refine (core_eq (core_fst_of (core_snd_of hloop)) (core_const [true])).of_eq fun u => ?_
  dsimp only [unaryLeW]

/-- Polynomial-bound `CorePolyTimeFn` combinator for `pairListFlatMapW`. -/
theorem core_pairListPolyFlatMapW_of {xsFn uFn : BWord → BWord}
    {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p)))
    (A D B : Nat)
    (hlen : ∀ v item, (g item (uFn v)).length ≤
      A * (v.length + 1) ^ D * item.length + B * (v.length + 1) ^ D) :
    CorePolyTimeFn (fun v => pairListFlatMapW g (xsFn v) (uFn v)) := by
  let step : BWord → BWord → BWord → BWord := fun item st v => pairListConcatW (g item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of (core_comp hg (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hbase := core_pairListPolyFoldl (core_pairListReverseW_of hxs) (core_const []) hstep A D B
    (fun v item st => by
      dsimp only [step]
      have hc := pairListConcatW_length_le (g item (uFn v)) st
      have hgi := hlen v item
      omega)
  exact hbase.of_eq fun _ => rfl

/-- Output-length bound for `pairListFlatMapW` under linear-in-item step bounds. -/
theorem pairListPolyFlatMapW_length_le (g : BWord → BWord → BWord) (xsW u : BWord)
    (A B D : Nat)
    (hlen : ∀ item, (g item u).length ≤ A * item.length + B * (u.length + 1) ^ D) :
    (pairListFlatMapW g xsW u).length ≤ (A + B) * (u.length + 1) ^ D * xsW.length := by
  dsimp only [pairListFlatMapW, pairListStateFoldl]
  have hrev := pairListReverseW_length_le xsW
  let V := (u.length + 1) ^ D
  let W := (A + B) * V
  have h1V : 1 ≤ V := Nat.pow_pos (Nat.succ_pos _)
  have hgen : ∀ (bits rem st : BWord), st.length + W * rem.length ≤ W * (pairListReverseW xsW).length →
      (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc
        let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (pairListConcatW (g (fstWord r) u) s))
        (pairWord rem st))).length ≤ W * (pairListReverseW xsW).length := by
    intro bits
    induction bits with
    | nil =>
        intro rem st hle
        rw [List.foldl_nil, sndWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem st hle
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] st hle
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            apply ih
            have hlt := pair_len_le_self (z := b :: br) (by simp)
            have hc := pairListConcatW_length_le (g (fstWord (b :: br)) u) st
            have hgi := hlen (fstWord (b :: br))
            have hdiff : 2 * (fstWord (b :: br)).length + 1 ≤
                (b :: br).length - (sndWord (b :: br)).length := by omega
            have hW1 : W * (b :: br).length =
                W * ((b :: br).length - (sndWord (b :: br)).length) +
                  W * (sndWord (b :: br)).length := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have hmul : W * (2 * (fstWord (b :: br)).length + 1) ≤
                W * ((b :: br).length - (sndWord (b :: br)).length) :=
              Nat.mul_le_mul_left W hdiff
            have hWexp : W * (2 * (fstWord (b :: br)).length + 1) =
                W * (2 * (fstWord (b :: br)).length) + W := by
              rw [Nat.mul_add, Nat.mul_one]
            have hA : A * (fstWord (b :: br)).length ≤ W * (2 * (fstWord (b :: br)).length) := by
              have hle1 : A ≤ W := by
                dsimp only [W]
                exact le_trans (Nat.le_add_right A B) (Nat.le_mul_of_pos_right _ h1V)
              have hle2 := Nat.mul_le_mul_right (fstWord (b :: br)).length hle1
              have h2 : W * (fstWord (b :: br)).length ≤ W * (2 * (fstWord (b :: br)).length) :=
                Nat.mul_le_mul_left W (by omega)
              exact le_trans hle2 h2
            have hB : B * V ≤ W := by
              dsimp only [W]
              exact Nat.mul_le_mul_right V (Nat.le_add_left B A)
            dsimp only [V] at hA hB
            omega
  have h0 := hgen (pairListReverseW xsW) (pairListReverseW xsW) [] (by simp)
  exact le_trans h0 (Nat.mul_le_mul_left W hrev)

private def mkPairsRowW (aW bW : BWord) : BWord :=
  pairListMapW (fun b a => pairWord a b) (natRangeW bW) aW

/-- Pair-encoded Cartesian product `[pairWord (unary i) (unary j) | i < a, j < b]`. -/
def mkPairsW (aW bW : BWord) : BWord :=
  pairListFlatMapW mkPairsRowW (natRangeW aW) bW

/-- Flat-map specialization on `encodePairList` for fixed secondary argument `u`. -/
theorem pairListFlatMapW_encode_at (g : BWord → BWord → BWord) (gs : BWord → List BWord)
    (u : BWord) (hg : ∀ item, g item u = encodePairList (gs item)) (xs : List BWord) :
    pairListFlatMapW g (encodePairList xs) u = encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap gs) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [hg a, pairListConcatW_encode]
        exact ih (gs a ++ bs)
  have h0 := hgen xs.reverse []
  simp only [List.reverse_reverse, List.append_nil] at h0
  exact h0

/-- Values of `List.finRange k` coincide with `List.range k`. -/
theorem finRange_map_val (k : Nat) : (List.finRange k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.finRange_succ, List.map_cons, List.map_map]
      have hfn : Fin.val ∘ (Fin.succ : Fin k → Fin (k + 1)) = (· + 1) ∘ Fin.val := by
        funext x; rfl
      rw [Fin.val_zero, hfn, ← List.map_map, ih, ← List.range_succ_eq_map]

/-- Exact specification of `mkPairsW (unary a) (unary b)` against `RRefReflectionCore.mkPairs`. -/
theorem mkPairsW_eq (a b : Nat) :
    mkPairsW (unary a) (unary b) =
      encodePairList ((mkPairs a b).map fun p => pairWord (unary p.1.val) (unary p.2.val)) := by
  dsimp only [mkPairsW, mkPairs]
  rw [natRangeW_eq, pairListFlatMapW_encode_at (g := mkPairsRowW)
    (gs := fun aW => (List.range b).map fun j => pairWord aW (unary j))
    (unary b)
    (fun item => by
      dsimp only [mkPairsRowW]
      rw [natRangeW_eq, pairListMapW_encode, List.map_map]
      rfl)]
  congr 1
  rw [← finRange_map_val a, ← finRange_map_val b]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- `mkPairsW` preserves `CorePolyTimeFn`. -/
theorem core_mkPairsW_of {fa fb : BWord → BWord}
    (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => mkPairsW (fa u) (fb u)) := by
  have hmkPair : CorePolyTimeFn (fun p => pairWord (sndWord p) (fstWord p)) :=
    core_pair core_snd core_fst
  have hrow : CorePolyTimeFn (fun p => mkPairsRowW (fstWord p) (sndWord p)) :=
    core_pairListPolyMapW_of (core_natRangeW_of core_snd) core_fst hmkPair 2 1 2
      (fun p item => by
        rw [Nat.pow_one, pairWord_length]
        have hf := fstWord_length_le p
        have hm : item.length ≤ (p.length + 1) * item.length :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have hm2 : 2 * item.length ≤ 2 * (p.length + 1) * item.length := by
          calc 2 * item.length ≤ 2 * ((p.length + 1) * item.length) := Nat.mul_le_mul_left 2 hm
            _ = 2 * (p.length + 1) * item.length := (Nat.mul_assoc 2 _ _).symm
        omega)
  obtain ⟨Cb, Db, hCb⟩ := core_out_len_bound (core_natRangeW_of hfb)
  refine core_pairListPolyFlatMapW_of (core_natRangeW_of hfa) hfb hrow (9 * Cb) Db (9 * Cb)
    (fun u item => by
      dsimp only [mkPairsRowW]
      have hlen := pairListMapW_length_le (fun b a => pairWord a b) (natRangeW (fb u)) item 2 2 1
        (fun it => by rw [Nat.pow_one, pairWord_length]; omega)
      rw [Nat.pow_one] at hlen
      have hb : (natRangeW (fb u)).length ≤ Cb * (u.length + 1) ^ Db := hCb u
      have h9 : 9 * (natRangeW (fb u)).length ≤ 9 * Cb * (u.length + 1) ^ Db := by
        calc 9 * (natRangeW (fb u)).length ≤ 9 * (Cb * (u.length + 1) ^ Db) :=
              Nat.mul_le_mul_left 9 hb
          _ = 9 * Cb * (u.length + 1) ^ Db := (Nat.mul_assoc 9 _ _).symm
      calc (pairListMapW (fun b a => pairWord a b) (natRangeW (fb u)) item).length
          ≤ (2 * 2 + 2 * 2 + 1) * (item.length + 1) * (natRangeW (fb u)).length := hlen
        _ = 9 * (natRangeW (fb u)).length * (item.length + 1) := by ring
        _ ≤ 9 * Cb * (u.length + 1) ^ Db * (item.length + 1) :=
            Nat.mul_le_mul_right _ h9
        _ = (9 * Cb) * (u.length + 1) ^ Db * item.length + (9 * Cb) * (u.length + 1) ^ Db := by
            ring)

/-- Annotate each element `x_j` of a pair-encoded list with its unary index `pairWord (unary j) x_j`. -/
def pairListZipIdxW (xsW : BWord) : BWord :=
  pairListReverseW (sndWord (pairListStateFoldl
    (fun item st _ => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) item) (sndWord st)))
    xsW (pairWord [false] []) []))

/-- Exact specification of `pairListZipIdxW` on `encodePairList xs`. -/
theorem pairListZipIdxW_eq (xs : List BWord) :
    pairListZipIdxW (encodePairList xs) =
      encodePairList (xs.zipIdx.map fun p => pairWord (unary p.2) p.1) := by
  dsimp only [pairListZipIdxW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (as : List BWord) (k : Nat) (acc : List BWord),
      as.foldl
        (fun st item => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) item) (sndWord st)))
        (pairWord (unary k) (encodePairList acc)) =
      pairWord (unary (k + as.length))
        (encodePairList ((as.zipIdx k).reverse.map (fun p => pairWord (unary p.2) p.1) ++ acc)) := by
    intro as
    induction as with
    | nil => intro k acc; simp
    | cons a rest ih =>
        intro k acc
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.length_cons,
          List.zipIdx_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.append_assoc, List.singleton_append]
        have htu : true :: unary k = unary (k + 1) := by simp [unary, List.replicate_succ]
        change (rest.foldl
            (fun st item => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) item) (sndWord st)))
            (pairWord (true :: unary k) (encodePairList (pairWord (unary k) a :: acc)))) = _
        rw [htu, ih (k + 1) (pairWord (unary k) a :: acc)]
        congr 1
        · congr 1; omega
  have h0 := hgen xs 0 []
  rw [show ([false] : BWord) = unary 0 from rfl, show ([] : BWord) = encodePairList [] from rfl,
    h0, sndWord_pairWord, pairListReverseW_encode, List.append_nil, ← List.map_reverse,
    List.reverse_reverse]

/-- `pairListZipIdxW` preserves `CorePolyTimeFn`. -/
theorem core_pairListZipIdxW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => pairListZipIdxW (f u)) := by
  let step : BWord → BWord → BWord → BWord := fun item st _ =>
    pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) item) (sndWord st))
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_consBit_of (core_fst_of (core_fst_of core_snd)) true)
      (core_pair (core_pair (core_fst_of (core_fst_of core_snd)) core_fst)
        (core_snd_of (core_fst_of core_snd)))).of_eq fun _ => rfl
  obtain ⟨Cf, Df, hCf⟩ := core_out_len_bound hf
  let C := 4 * Cf * Cf + 10 * Cf + 12
  let D := 2 * Df
  have hfold := core_pairListStateFoldl hf (core_const (pairWord [false] [])) hstep
    (fun u st remLen => ∃ idx acc, st = pairWord idx acc ∧
      idx.length + remLen ≤ (f u).length + 1 ∧
      acc.length + (4 * ((f u).length + 2)) * remLen ≤ 4 * ((f u).length + 2) * (f u).length)
    C D
    (fun u => ⟨[false], [], rfl, by rw [List.length_singleton]; omega, by simp⟩)
    (fun u st remLen _ ⟨idx, acc, hst, hi, ha⟩ => by
      subst hst
      have hfu := hCf u
      have h1D : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have hsq : (f u).length * (f u).length ≤ Cf * Cf * (u.length + 1) ^ D := by
        have hm := Nat.mul_le_mul hfu hfu
        calc (f u).length * (f u).length
            ≤ Cf * (u.length + 1) ^ Df * (Cf * (u.length + 1) ^ Df) := hm
          _ = Cf * Cf * ((u.length + 1) ^ Df * (u.length + 1) ^ Df) := by ring
          _ = Cf * Cf * (u.length + 1) ^ D := by rw [← Nat.pow_add, show Df + Df = D by omega]
      have hlin : (f u).length ≤ Cf * (u.length + 1) ^ D :=
        le_trans hfu (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      have hi_le : idx.length ≤ (f u).length + 1 := by omega
      have ha_le : acc.length ≤ 4 * ((f u).length * (f u).length) + 8 * (f u).length := by
        calc acc.length ≤ 4 * ((f u).length + 2) * (f u).length := by omega
          _ = 4 * ((f u).length * (f u).length) + 8 * (f u).length := by ring
      rw [pairWord_length]
      have hsum : C * (u.length + 1) ^ D =
          4 * (Cf * Cf * (u.length + 1) ^ D) +
            10 * (Cf * (u.length + 1) ^ D) + 12 * (u.length + 1) ^ D := by
        dsimp only [C]; ring
      have h4 : 4 * ((f u).length * (f u).length) ≤ 4 * (Cf * Cf * (u.length + 1) ^ D) :=
        Nat.mul_le_mul_left 4 hsq
      have h10 : 10 * (f u).length ≤ 10 * (Cf * (u.length + 1) ^ D) :=
        Nat.mul_le_mul_left 10 hlin
      omega)
    (fun u item st remLen remNext hlt _ ⟨idx, acc, hst, hi, ha⟩ => by
      subst hst
      refine ⟨true :: idx, pairWord (pairWord idx item) acc, ?_, ?_, ?_⟩
      · dsimp only [step]
        rw [fstWord_pairWord, sndWord_pairWord]
      · simp only [List.length_cons]
        omega
      · rw [pairWord_length, pairWord_length]
        have hi_le : idx.length ≤ (f u).length + 1 := by omega
        have hdiff : 2 * item.length + 1 ≤ remLen - remNext := by omega
        have hdiff_eq : (4 * ((f u).length + 2)) * remLen =
            (4 * ((f u).length + 2)) * (remLen - remNext) +
              (4 * ((f u).length + 2)) * remNext := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hmul : (4 * ((f u).length + 2)) * (2 * item.length + 1) ≤
            (4 * ((f u).length + 2)) * (remLen - remNext) :=
          Nat.mul_le_mul_left _ hdiff
        have hitem_bd : 2 * item.length ≤ 4 * ((f u).length + 2) * (2 * item.length) := by
          have h1 : 1 ≤ 4 * ((f u).length + 2) := by omega
          calc 2 * item.length = 1 * (2 * item.length) := (Nat.one_mul _).symm
            _ ≤ 4 * ((f u).length + 2) * (2 * item.length) :=
                Nat.mul_le_mul_right (2 * item.length) h1
        have hexp : (4 * ((f u).length + 2)) * (2 * item.length + 1) =
            4 * ((f u).length + 2) * (2 * item.length) + 4 * (f u).length + 8 := by ring
        omega)
  exact core_pairListReverseW_of (core_snd_of hfold)

/-- Quadratic output-length bound for `pairListZipIdxW`. -/
theorem pairListZipIdxW_length_le (xsW : BWord) :
    (pairListZipIdxW xsW).length ≤ 4 * (xsW.length + 2) * xsW.length := by
  dsimp only [pairListZipIdxW, pairListStateFoldl]
  refine le_trans (pairListReverseW_length_le _) ?_
  have hgen : ∀ (bits rem idx acc : BWord),
      idx.length + rem.length ≤ xsW.length + 1 →
      acc.length + 4 * (xsW.length + 2) * rem.length ≤ 4 * (xsW.length + 2) * xsW.length →
      (sndWord (sndWord (bits.foldl (fun state _ =>
        let r := fstWord state
        let st := sndWord state
        if r.isEmpty then state
        else pairWord (sndWord r)
          (pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) (fstWord r)) (sndWord st))))
        (pairWord rem (pairWord idx acc))))).length ≤ 4 * (xsW.length + 2) * xsW.length := by
    intro bits
    induction bits with
    | nil =>
        intro rem idx acc _ ha
        rw [List.foldl_nil, sndWord_pairWord, sndWord_pairWord]
        omega
    | cons _ bs ih =>
        intro rem idx acc hi ha
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            simpa using ih [] idx acc hi ha
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [fstWord_pairWord, sndWord_pairWord]
            apply ih (sndWord (b :: br)) (true :: idx) (pairWord (pairWord idx (fstWord (b :: br))) acc)
            · have hlt := pair_len_le_self (z := b :: br) (by simp)
              simp only [List.length_cons]
              omega
            · have hlt := pair_len_le_self (z := b :: br) (by simp)
              rw [pairWord_length, pairWord_length]
              have hi_le : idx.length ≤ xsW.length + 1 := by omega
              have hdiff : 2 * (fstWord (b :: br)).length + 1 ≤
                  (b :: br).length - (sndWord (b :: br)).length := by omega
              have hdiff_eq : 4 * (xsW.length + 2) * (b :: br).length =
                  4 * (xsW.length + 2) * ((b :: br).length - (sndWord (b :: br)).length) +
                    4 * (xsW.length + 2) * (sndWord (b :: br)).length := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have hmul : 4 * (xsW.length + 2) * (2 * (fstWord (b :: br)).length + 1) ≤
                  4 * (xsW.length + 2) * ((b :: br).length - (sndWord (b :: br)).length) :=
                Nat.mul_le_mul_left _ hdiff
              have hitem_bd : 2 * (fstWord (b :: br)).length ≤
                  4 * (xsW.length + 2) * (2 * (fstWord (b :: br)).length) := by
                have h1 : 1 ≤ 4 * (xsW.length + 2) := by omega
                calc 2 * (fstWord (b :: br)).length = 1 * (2 * (fstWord (b :: br)).length) :=
                      (Nat.one_mul _).symm
                  _ ≤ 4 * (xsW.length + 2) * (2 * (fstWord (b :: br)).length) :=
                      Nat.mul_le_mul_right _ h1
              have hexp : 4 * (xsW.length + 2) * (2 * (fstWord (b :: br)).length + 1) =
                  4 * (xsW.length + 2) * (2 * (fstWord (b :: br)).length) + 4 * xsW.length + 8 := by
                ring
              omega
  exact hgen xsW xsW [false] [] (by rw [List.length_singleton]; omega) (by simp)

end PolyReducers

end PNP.BinarySATToCanonicalCNF