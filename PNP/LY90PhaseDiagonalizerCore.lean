/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90UnconditionalESpeedupCore

/-!
# Longpré–Young (1990): Three-Phase Delayed Diagonalizer & `O(n^2)` Phase Oracle

This module provides the clocked arithmetic, length-lexicographic word enumeration, brute-force
`NP` witness decision, finite-exception patching, three-phase delayed diagonalizer
`ly90PhaseProg`, and `O(n^2)` phase-lookup oracle `ly90PhaseOfProg` supporting the conditional
`NP` Cook-over-Karp speedup of Luc Longpré & Paul Young (1990), *"Cook reducibility is faster
than Karp reducibility in NP"*, *Journal of Computer and System Sciences* **41**(3):389–401
(`doi:10.1016/0022-0000(90)90026-h`; 3rd SCT '88 `doi:10.1109/sct.1988.5288`).

## Main Results

1. **Concrete Arithmetic, Word Enumeration & Finite-Exception Patching (Section 1):**
   Length-lexicographic binary enumeration (`wordRank`, `nextWord`, `nextWordProg`), division
   modulo 3 (`divMod3Prog`), polynomial-time unary multiplication and fixed-exponent
   exponentiation (`mulUnaryProg`, `powUnaryProg`), dynamic exponentiation
   (`powDynamicUnaryProg`), program padding (`padIdProg`), and finite-exception patching
   (`inP_of_agree_ge`).
2. **Three-Phase Delayed Diagonalizer & `O(n^2)` Phase Oracle (Section 2):**
   Given any `L ∈ InNP \ InP` and fixed degree `k ≥ 1`, constructs `bruteDecideProg`, the
   three-phase diagonalizer `ly90PhaseProg`, its exact `phaseStart`/`phaseOf` schedule with
   EVEN (`3e`), ODD-WAIT (`3e + 1`), and ODD-DIAG (`3e + 2`) guarantees, and the quadratic-time
   lookup program `ly90PhaseOfProg`.
-/

namespace PNP.LY90

/-! ## Section 1: Halting Combinators, Word Enumeration, Unary Arithmetic & Patching -/

/-- Exact evaluation of `WordProg.unaryLen`. -/
theorem evalWordProg_unaryLen {p : WordProg} {x y : Word} {f s F : Nat}
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + y.length + 1) ≤ F) :
    evalWordProg F (.unaryLen p) x = some (unary y.length, s + y.length + 1) := by
  unfold evalWordProg at h ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.unaryLen`. -/
theorem haltsWith_unaryLen {p : WordProg} {x y : Word} (h : HaltsWith p x y) :
    HaltsWith (.unaryLen p) x (unary y.length) := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  exact ⟨F + y.length + 1, s + y.length + 1, evalWordProg_unaryLen hs (by omega)⟩

/-- `HaltsWith` for `notBoolProg`. -/
theorem haltsWith_notBoolProg {p : WordProg} {x y : Word} (h : HaltsWith p x y) :
    HaltsWith (notBoolProg p) x [!toBool y] := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  exact ⟨F + 3, s + 3, evalWordProg_notBoolProg hs (by omega)⟩

/-- `HaltsWith` for `toUnaryLenProg`. -/
theorem haltsWith_toUnaryLenProg (x : Word) :
    HaltsWith toUnaryLenProg x (natToUnary x.length) :=
  ⟨2 * x.length + 5, 2 * x.length + 5, evalWordProg_toUnaryLenProg x (le_refl _)⟩

/-- `HaltsWith` for `ltUnaryProg`. -/
theorem haltsWith_ltUnaryProg (a b : Nat) :
    HaltsWith ltUnaryProg (encPair (natToUnary a) (natToUnary b)) [decide (a < b)] := by
  obtain ⟨s, _, hs⟩ := evalWordProg_ltUnaryProg a b (le_refl _)
  exact ⟨_, s, hs⟩

/-- `HaltsWith` for `allTrueProg`. -/
theorem haltsWith_allTrueProg (x : Word) :
    HaltsWith allTrueProg x [decide (x = natToUnary x.length)] := by
  obtain ⟨s, _, hs⟩ := evalWordProg_allTrueProg x (le_refl _)
  exact ⟨_, s, hs⟩

/-- `HaltsWith` for `WordProg.sim` when the simulated program halts within budget. -/
theorem haltsWith_sim_some {pCode pInp pBud : WordProg} {x wC wI wB out : Word} {ts : Nat}
    (hc : HaltsWith pCode x wC) (hi : HaltsWith pInp x wI) (hb : HaltsWith pBud x wB)
    (hsim : evalWordProg wB.length (decodeProg wC.length) wI = some (out, ts)) :
    HaltsWith (.sim pCode pInp pBud) x (true :: encPair (unary ts) out) := by
  obtain ⟨fc, sc, hc⟩ := hc
  obtain ⟨fi, si, hi⟩ := hi
  obtain ⟨fb, sb, hb⟩ := hb
  have hsc := evalWordProg_steps_le hc
  have hsi := evalWordProg_steps_le hi
  have hsb := evalWordProg_steps_le hb
  have hts := evalWordProg_steps_le hsim
  set F := fc + fi + fb + 2 * wB.length + out.length + 10
  exact ⟨F, sc + si + sb + 2 * ts + out.length + 5,
    evalWordProg_sim_some hc hi hb hsim (by omega)⟩

/-- `HaltsWith` for `WordProg.sim` when the simulated program times out within budget. -/
theorem haltsWith_sim_none {pCode pInp pBud : WordProg} {x wC wI wB : Word}
    (hc : HaltsWith pCode x wC) (hi : HaltsWith pInp x wI) (hb : HaltsWith pBud x wB)
    (hsim : evalWordProg wB.length (decodeProg wC.length) wI = none) :
    HaltsWith (.sim pCode pInp pBud) x [false] := by
  obtain ⟨fc, sc, hc⟩ := hc
  obtain ⟨fi, si, hi⟩ := hi
  obtain ⟨fb, sb, hb⟩ := hb
  have hsc := evalWordProg_steps_le hc
  have hsi := evalWordProg_steps_le hi
  have hsb := evalWordProg_steps_le hb
  set F := fc + fi + fb + wB.length + 10
  exact ⟨F, sc + si + sb + wB.length + 2,
    evalWordProg_sim_none hc hi hb hsim (by omega)⟩

/-- Inversion of `WordProg.comp` evaluation into its two sequential subcomputations. -/
theorem evalWordProg_comp_inv {F s : Nat} {p₁ p₂ : WordProg} {x z : Word}
    (h : evalWordProg F (.comp p₁ p₂) x = some (z, s)) :
    ∃ y s₁ s₂, evalWordProg F p₁ x = some (y, s₁) ∧
      evalWordProg (F - s₁) p₂ y = some (z, s₂) ∧ s = s₁ + s₂ := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg p₁) x with
  | none => simp [h1] at h
  | some r1 =>
      simp only [h1] at h
      cases h2 : evalOracleProg (fun _ => false) (F - r1.2) (embedProg p₂) r1.1 with
      | none => simp [h2] at h
      | some r2 =>
          simp only [h2] at h
          obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
          exact ⟨r1.1, r1.2, r2.2, h1, h2, rfl⟩

/-- Step lower bound for `WordProg.unaryLen`: computing the unary length of `y` takes at least
`y.length + 1` steps. -/
theorem evalWordProg_unaryLen_steps_ge {F s : Nat} {p : WordProg} {x y out : Word}
    (h : evalWordProg F (.unaryLen p) x = some (out, s))
    (hp : HaltsWith p x y) :
    y.length + 1 ≤ s := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg p) x with
  | none => simp [h1] at h
  | some r1 =>
      simp only [h1] at h
      obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
      have hy : r1.1 = y := haltsWith_det (haltsWith_of_eval h1) hp
      rw [hy]; omega

/-- Bijective base-2 rank ordering binary words in strict length-lexicographic order. -/
def wordRank : Word → Nat
  | [] => 0
  | b :: bs => 2 * wordRank bs + (if b then 2 else 1)

/-- Successor word in bijective base-2 length-lexicographic order. -/
def nextWord : Word → Word
  | [] => [false]
  | false :: rest => true :: rest
  | true :: rest => false :: nextWord rest

/-- `nextWord` increments `wordRank` by exactly `1`. -/
@[simp] theorem wordRank_nextWord (w : Word) : wordRank (nextWord w) = wordRank w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [nextWord, wordRank]
      | true => simp [nextWord, wordRank, ih]; omega

/-- `nextWord` never decreases word length and increases it by at most `1`. -/
theorem nextWord_length_bounds (w : Word) :
    w.length ≤ (nextWord w).length ∧ (nextWord w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [nextWord]
  | cons b bs ih =>
      cases b with
      | false => simp [nextWord]
      | true => simp only [nextWord, List.length_cons]; omega

/-- Exact length-rank window: every word `w` satisfies `2^|w| - 1 ≤ wordRank w` and
`wordRank w + 2 ≤ 2^(|w| + 1)`. -/
theorem wordRank_window (w : Word) :
    2 ^ w.length ≤ wordRank w + 1 ∧ wordRank w + 2 ≤ 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [wordRank]
  | cons b bs ih =>
      cases b <;> simp [List.length_cons, wordRank, Nat.pow_succ] <;> omega

/-- Strictly shorter words always have strictly smaller `wordRank`. -/
theorem wordRank_lt_of_length_lt {u v : Word} (h : u.length < v.length) :
    wordRank u < wordRank v := by
  have hu := (wordRank_window u).2
  have hv := (wordRank_window v).1
  have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) h
  omega

/-- Iterated `nextWord` starting from `[]` equals the unique word of that rank (`wordRank`
is bijective). -/
theorem nextWord_iterate_rank (w : Word) : nextWord^[wordRank w] [] = w := by
  suffices h : ∀ n (u : Word), wordRank u = n → nextWord^[n] [] = u from h (wordRank w) w rfl
  intro n
  induction n with
  | zero =>
      intro u hu
      cases u with
      | nil => rfl
      | cons b bs => cases b <;> simp [wordRank] at hu
  | succ n ih =>
      intro u hu
      have hex_all : ∀ w : Word, 0 < wordRank w → ∃ v, nextWord v = w := by
        intro w
        induction w with
        | nil => intro h0; simp [wordRank] at h0
        | cons b bs ihu =>
            intro _
            cases b with
            | true => exact ⟨false :: bs, rfl⟩
            | false =>
                cases bs with
                | nil => exact ⟨[], rfl⟩
                | cons b' bs' =>
                    have hpos : 0 < wordRank (b' :: bs') := by cases b' <;> simp [wordRank]
                    obtain ⟨v', hv'⟩ := ihu hpos
                    exact ⟨true :: v', by simp [nextWord, hv']⟩
      obtain ⟨v, rfl⟩ := hex_all u (by omega)
      rw [wordRank_nextWord] at hu
      have hvn : wordRank v = n := by omega
      rw [Function.iterate_succ_apply', ih v hvn]

/-- Every word `u` with `wordRank u ≥ wordRank start` is reached by iterating `nextWord` from
`start`. -/
theorem nextWord_iterate_from {start u : Word} (h : wordRank start ≤ wordRank u) :
    nextWord^[wordRank u - wordRank start] start = u := by
  have h1 := nextWord_iterate_rank start
  have h2 := nextWord_iterate_rank u
  calc nextWord^[wordRank u - wordRank start] start
      = nextWord^[wordRank u - wordRank start] (nextWord^[wordRank start] []) := by rw [h1]
    _ = nextWord^[wordRank u - wordRank start + wordRank start] [] := by
          rw [← Function.iterate_add_apply]
    _ = nextWord^[wordRank u] [] := by rw [Nat.sub_add_cancel h]
    _ = u := h2

/-- Single iteration step for `nextWordProg`: operates on `true :: encPair zeros cur`,
shifting leading `true` bits of `cur` into `zeros` as `false` bits. -/
def nextWordStepProg : WordProg :=
  .branch (.pairR (.tail .id))
    (.cons false (.cons false (.pairL (.tail .id))))
    (.cons false (.append (.pairL (.tail .id)) (.cons true (.tail (.pairR (.tail .id))))))
    (.cons true (mkPairProg (.cons false (.pairL (.tail .id))) (.tail (.pairR (.tail .id)))))

/-- Pure `WordProg` computing `nextWord` on any binary word. -/
def nextWordProg : WordProg :=
  .comp (.cons true (mkPairProg (.const []) .id)) (.tail (.iter nextWordStepProg))

/-- `nextWordProg` halts on every `w` with exact output `nextWord w`. -/
theorem haltsWith_nextWordProg (w : Word) : HaltsWith nextWordProg w (nextWord w) := by
  have hloop : ∀ (cur : Word) (k : Nat),
      HaltsWith (.iter nextWordStepProg) (true :: encPair (List.replicate k false) cur)
        (false :: (List.replicate k false ++ nextWord cur)) := by
    intro cur
    induction cur with
    | nil =>
        intro k
        have hstep : HaltsWith nextWordStepProg (true :: encPair (List.replicate k false) [])
            (false :: false :: List.replicate k false) := by
          unfold nextWordStepProg
          have htl := haltsWith_tail (haltsWith_id (true :: encPair (List.replicate k false) []))
          have hpR : HaltsWith (.pairR (.tail .id))
              (true :: encPair (List.replicate k false) []) [] := by
            simpa only [List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
          have hpL : HaltsWith (.pairL (.tail .id))
              (true :: encPair (List.replicate k false) []) (List.replicate k false) := by
            simpa only [List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
          exact haltsWith_branch_nil hpR (haltsWith_cons false (haltsWith_cons false hpL))
        have hrep : false :: List.replicate k false = List.replicate k false ++ [false] := by
          rw [← List.replicate_succ, List.replicate_succ']
        rw [nextWord, ← hrep]
        exact haltsWith_iter_true hstep (haltsWith_iter_false _ _)
    | cons b bs ih =>
        intro k
        have htl := haltsWith_tail
          (haltsWith_id (true :: encPair (List.replicate k false) (b :: bs)))
        have hpR : HaltsWith (.pairR (.tail .id))
            (true :: encPair (List.replicate k false) (b :: bs)) (b :: bs) := by
          simpa only [List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
        have hpL : HaltsWith (.pairL (.tail .id))
            (true :: encPair (List.replicate k false) (b :: bs)) (List.replicate k false) := by
          simpa only [List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        cases b with
        | false =>
            have hstep : HaltsWith nextWordStepProg
                (true :: encPair (List.replicate k false) (false :: bs))
                (false :: (List.replicate k false ++ true :: bs)) := by
              unfold nextWordStepProg
              exact haltsWith_branch_false hpR
                (haltsWith_cons false (haltsWith_append hpL
                  (haltsWith_cons true (by simpa only [List.tail_cons] using haltsWith_tail hpR))))
            simpa only [nextWord] using haltsWith_iter_true hstep (haltsWith_iter_false _ _)
        | true =>
            have hstep : HaltsWith nextWordStepProg
                (true :: encPair (List.replicate k false) (true :: bs))
                (true :: encPair (List.replicate (k + 1) false) bs) := by
              unfold nextWordStepProg
              have hc : HaltsWith (.cons false (.pairL (.tail .id)))
                  (true :: encPair (List.replicate k false) (true :: bs))
                  (List.replicate (k + 1) false) := by
                simpa only [List.replicate_succ] using haltsWith_cons false hpL
              have ht : HaltsWith (.tail (.pairR (.tail .id)))
                  (true :: encPair (List.replicate k false) (true :: bs)) bs := by
                simpa only [List.tail_cons] using haltsWith_tail hpR
              exact haltsWith_branch_true hpR (haltsWith_cons true (haltsWith_mkPair hc ht))
            have hih := ih (k + 1)
            have hrep : List.replicate (k + 1) false ++ nextWord bs =
                List.replicate k false ++ (false :: nextWord bs) := by
              rw [List.replicate_succ', List.append_assoc]; rfl
            rw [hrep] at hih
            simpa only [nextWord] using haltsWith_iter_true hstep hih
  unfold nextWordProg
  have hinit : HaltsWith (.cons true (mkPairProg (.const []) .id)) w
      (true :: encPair (List.replicate 0 false) w) :=
    haltsWith_cons true (haltsWith_mkPair (haltsWith_const [] w) (haltsWith_id w))
  have hl := hloop w 0
  simp only [List.replicate_zero, List.nil_append] at hl
  have htl := haltsWith_tail hl
  simpa only [List.tail_cons] using haltsWith_comp hinit htl

/-- Step program for `divMod3Prog`: peels three `true` bits per iteration from `r` while
incrementing `q`. -/
def divMod3StepProg : WordProg :=
  .branch (.tail (.tail (.pairR (.tail .id))))
    (.cons false (.tail .id))
    (.cons true (mkPairProg (.cons true (.pairL (.tail .id)))
      (.tail (.tail (.tail (.pairR (.tail .id)))))))
    (.cons true (mkPairProg (.cons true (.pairL (.tail .id)))
      (.tail (.tail (.tail (.pairR (.tail .id)))))))

/-- Pure `WordProg` computing `(natToUnary (s / 3), natToUnary (s % 3))` from `natToUnary s`. -/
def divMod3Prog : WordProg :=
  .comp (.cons true (mkPairProg (.const []) .id)) (.tail (.iter divMod3StepProg))

/-- Exact evaluation and quadratic step bound for `divMod3Prog`. -/
theorem evalWordProg_divMod3Prog (s : Nat) {F : Nat} (hF : 80 * (s + 1) ^ 2 + 120 ≤ F) :
    ∃ t, t ≤ 80 * (s + 1) ^ 2 + 120 ∧
      evalWordProg F divMod3Prog (natToUnary s) =
        some (encPair (natToUnary (s / 3)) (natToUnary (s % 3)), t) := by
  have hstep : ∀ (q r M : Nat),
      35 * (q + r + 2) ≤ M →
      ∃ t, t ≤ 35 * (q + r + 2) ∧
        evalWordProg M divMod3StepProg (true :: encPair (natToUnary q) (natToUnary r)) =
          some (if r < 3 then false :: encPair (natToUnary q) (natToUnary r)
            else true :: encPair (natToUnary (q + 1)) (natToUnary (r - 3)), t) := by
    intro q r M hM
    set st := encPair (natToUnary q) (natToUnary r)
    set inp := true :: st
    have hst : st.length = 2 * q + 1 + r := by simp [st]
    have htl : evalWordProg 2 (.tail .id) inp = some (st, 2) := by
      have h := evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) inp (le_refl 1)) (by omega)
      simpa only [inp, List.tail_cons] using h
    have hpL : evalWordProg (st.length + 3) (.pairL (.tail .id)) inp =
        some (natToUnary q, st.length + 3) := by
      have h := evalWordProg_pairL (F := st.length + 3) htl (by omega)
      rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
      simpa only [st, pairLeft_encPair] using h
    have hpR : evalWordProg (st.length + 3) (.pairR (.tail .id)) inp =
        some (natToUnary r, st.length + 3) := by
      have h := evalWordProg_pairR (F := st.length + 3) htl (by omega)
      rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
      simpa only [st, pairRight_encPair] using h
    have ht1 : evalWordProg (st.length + 4) (.tail (.pairR (.tail .id))) inp =
        some ((natToUnary r).tail, st.length + 4) := evalWordProg_tail hpR (by omega)
    have ht2 : evalWordProg (st.length + 5) (.tail (.tail (.pairR (.tail .id)))) inp =
        some ((natToUnary r).tail.tail, st.length + 5) := evalWordProg_tail ht1 (by omega)
    by_cases hr : r < 3
    · have hnil : (natToUnary r).tail.tail = [] := by
        rcases r with _ | _ | _ | r'
        · rfl
        · rfl
        · rfl
        · omega
      rw [hnil] at ht2
      have hstop := evalWordProg_cons (F := 3) false htl (by omega)
      refine ⟨(st.length + 5) + 3 + 1, by omega, ?_⟩
      simp only [hr, ↓reduceIte]
      rw [divMod3StepProg]
      apply evalWordProg_branch_nil ht2 hstop; omega
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
      have hcons : (natToUnary (r' + 3)).tail.tail = true :: natToUnary r' := by
        simp [natToUnary, List.replicate_succ]
      rw [hcons] at ht2
      have ht3 : evalWordProg (st.length + 6) (.tail (.tail (.tail (.pairR (.tail .id))))) inp =
          some (natToUnary r', st.length + 6) := by
        have h := evalWordProg_tail (F := st.length + 6) ht2 (by omega)
        simpa only [List.tail_cons] using h
      have hq1 : evalWordProg (st.length + 4) (.cons true (.pairL (.tail .id))) inp =
          some (natToUnary (q + 1), st.length + 4) := by
        have h := evalWordProg_cons (F := st.length + 4) true hpL (by omega)
        simpa only [natToUnary, List.replicate_succ] using h
      set Fm := 2 * (st.length + 4) + (st.length + 6) + 5 * (natToUnary (q + 1)).length +
        (natToUnary r').length + 5
      obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg hq1 ht3 (F := Fm) (le_refl _)
      have hc := evalWordProg_cons (F := Fm + 1) true hmk (by omega)
      have hFm_le : Fm ≤ 25 * (q + (r' + 3) + 2) := by
        dsimp only [Fm]; simp only [natToUnary_length]; omega
      refine ⟨(st.length + 5) + (sm + 1) + 1, by omega, ?_⟩
      simp only [hr, ↓reduceIte, Nat.add_sub_cancel]
      rw [divMod3StepProg]
      apply evalWordProg_branch_true ht2 hc; omega
  have hloop : ∀ (r q M : Nat),
      38 * (r + 1) * (q + r + 2) + 4 ≤ M →
      ∃ t, t ≤ 38 * (r + 1) * (q + r + 2) + 4 ∧
        evalWordProg M (.iter divMod3StepProg) (true :: encPair (natToUnary q) (natToUnary r)) =
          some (false :: encPair (natToUnary (q + r / 3)) (natToUnary (r % 3)), t) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro q M hM
        have h35 : 35 * (q + r + 2) + 1 ≤ M := by
          have : 35 * (q + r + 2) + 1 ≤ 38 * (r + 1) * (q + r + 2) + 4 := by nlinarith
          omega
        obtain ⟨t1, ht1, h1⟩ := hstep q r (M - 1) (by omega)
        by_cases hr : r < 3
        · simp only [hr, ↓reduceIte] at h1
          have hdiv : r / 3 = 0 := Nat.div_eq_of_lt hr
          have hmod : r % 3 = r := Nat.mod_eq_of_lt hr
          have ht1_M : 1 + t1 + 1 ≤ M := by
            have : 35 * (q + r + 2) + 2 ≤ 38 * (r + 1) * (q + r + 2) + 4 := by nlinarith
            omega
          have h2 := evalWordProg_iter_false divMod3StepProg (encPair (natToUnary q) (natToUnary r))
            (F := M - 1 - t1) (by omega)
          refine ⟨1 + t1 + 1, by nlinarith, ?_⟩
          simp only [hdiv, hmod, Nat.add_zero]
          apply evalWordProg_iter_true h1 h2; omega
        · simp only [hr, ↓reduceIte] at h1
          have hlt : r - 3 < r := by omega
          have hsum_le : q + 1 + (r - 3) ≤ q + r := by omega
          have hsub : 38 * (r - 3 + 1) * (q + 1 + (r - 3) + 2) + 4 + 1 + t1 ≤ M := by
            have h1' : 38 * (r - 3 + 1) * (q + 1 + (r - 3) + 2) ≤
                38 * (r - 2) * (q + r + 2) := by
              have h1a : r - 3 + 1 = r - 2 := by omega
              rw [h1a]
              exact Nat.mul_le_mul_left _ (by omega)
            have h2' : 38 * (r - 2) * (q + r + 2) + 38 * 3 * (q + r + 2) =
                38 * (r + 1) * (q + r + 2) := by
              have hr2 : r - 2 + 3 = r + 1 := by omega
              nlinarith
            omega
          obtain ⟨t2, ht2, h2⟩ := ih (r - 3) hlt (q + 1) (M - 1 - t1) (by omega)
          have hdiv : q + 1 + (r - 3) / 3 = q + r / 3 := by omega
          have hmod : (r - 3) % 3 = r % 3 := by omega
          refine ⟨1 + t1 + t2, ?_, ?_⟩
          · have h1' : 38 * (r - 3 + 1) * (q + 1 + (r - 3) + 2) ≤
                38 * (r - 2) * (q + r + 2) := by
              rw [show r - 3 + 1 = r - 2 by omega]
              exact Nat.mul_le_mul_left _ (by omega)
            have hr2 : r - 2 + 3 = r + 1 := by omega
            nlinarith
          · rw [hdiv, hmod] at h2
            apply evalWordProg_iter_true h1 h2; omega
  have hconst : evalWordProg 1 (.const []) (natToUnary s) = some ([], 1) :=
    evalWordProg_const [] (natToUnary s) (by simp)
  have hid := evalWordProg_id (F := 1) (natToUnary s) (le_refl 1)
  obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg hconst hid (F := s + 10) (by simp; omega)
  simp only [List.length_nil, natToUnary_length] at hsm
  have hinit := evalWordProg_cons (F := s + 11) true hmk (by omega)
  have hM_pre : 38 * (s + 1) * (0 + s + 2) + 4 + (s + 11) + 1 ≤ F := by nlinarith
  have hM : 38 * (s + 1) * (0 + s + 2) + 4 ≤ F - (s + 11) - 1 := by omega
  obtain ⟨tl, htl, hl⟩ := hloop s 0 (F - (s + 11) - 1) hM
  have htail := evalWordProg_tail (F := F - (s + 11)) hl (by omega)
  simp only [List.tail_cons, Nat.zero_add] at htail
  refine ⟨(sm + 1) + (tl + 1), by nlinarith, ?_⟩
  rw [divMod3Prog]
  apply evalWordProg_comp hinit htail; omega

/-- Step program for unary multiplication `mulUnaryProg`: operates on
`true :: encPair acc (encPair a' b)`, appending `b` onto `acc` for each `true` bit in `a'`. -/
def mulUnaryStepProg : WordProg :=
  .branch (.pairL (.pairR (.tail .id)))
    (.cons false (.pairL (.tail .id)))
    (.cons true (mkPairProg (.append (.pairL (.tail .id)) (.pairR (.pairR (.tail .id))))
      (mkPairProg (.tail (.pairL (.pairR (.tail .id)))) (.pairR (.pairR (.tail .id))))))
    (.cons true (mkPairProg (.append (.pairL (.tail .id)) (.pairR (.pairR (.tail .id))))
      (mkPairProg (.tail (.pairL (.pairR (.tail .id)))) (.pairR (.pairR (.tail .id))))))

/-- Pure `WordProg` multiplying unary `natToUnary a` and `natToUnary b` to `natToUnary (a * b)`. -/
def mulUnaryProg : WordProg :=
  .comp (.cons true (mkPairProg (.const []) .id)) (.tail (.iter mulUnaryStepProg))

/-- Exact evaluation and polynomial step bound for `mulUnaryProg`. -/
theorem evalWordProg_mulUnaryProg (a b : Nat) {F : Nat}
    (hF : 250 * (a + 1) ^ 2 * (b + 1) ≤ F) :
    ∃ t, t ≤ 250 * (a + 1) ^ 2 * (b + 1) ∧
      evalWordProg F mulUnaryProg (encPair (natToUnary a) (natToUnary b)) =
        some (natToUnary (a * b), t) := by
  have hstep : ∀ (acc a' M : Nat),
      80 * (acc + a' + b + 2) ≤ M →
      ∃ t, t ≤ 80 * (acc + a' + b + 2) ∧
        evalWordProg M mulUnaryStepProg
          (true :: encPair (natToUnary acc) (encPair (natToUnary a') (natToUnary b))) =
          some (if a' = 0 then false :: natToUnary acc
            else true :: encPair (natToUnary (acc + b))
              (encPair (natToUnary (a' - 1)) (natToUnary b)), t) := by
    intro acc a' M hM
    set inner := encPair (natToUnary a') (natToUnary b)
    set st := encPair (natToUnary acc) inner
    set inp := true :: st
    have hinner : inner.length = 2 * a' + 1 + b := by simp [inner]
    have hst : st.length = 2 * acc + 1 + inner.length := by simp [st]
    have htl : evalWordProg 2 (.tail .id) inp = some (st, 2) := by
      have h := evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) inp (le_refl 1)) (by omega)
      simpa only [inp, List.tail_cons] using h
    have hpL : evalWordProg (st.length + 3) (.pairL (.tail .id)) inp =
        some (natToUnary acc, st.length + 3) := by
      have h := evalWordProg_pairL (F := st.length + 3) htl (by omega)
      rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
      simpa only [st, pairLeft_encPair] using h
    have hpR : evalWordProg (st.length + 3) (.pairR (.tail .id)) inp =
        some (inner, st.length + 3) := by
      have h := evalWordProg_pairR (F := st.length + 3) htl (by omega)
      rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
      simpa only [st, pairRight_encPair] using h
    have ha' : evalWordProg (st.length + inner.length + 4) (.pairL (.pairR (.tail .id))) inp =
        some (natToUnary a', st.length + inner.length + 4) := by
      have h := evalWordProg_pairL (F := st.length + inner.length + 4) hpR (by omega)
      rw [show st.length + 3 + inner.length + 1 = st.length + inner.length + 4 by omega] at h
      simpa only [inner, pairLeft_encPair] using h
    cases a' with
    | zero =>
        simp only [↓reduceIte]
        have hstop := evalWordProg_cons (F := st.length + 4) false hpL (by omega)
        have ha'0 : evalWordProg (st.length + inner.length + 4) (.pairL (.pairR (.tail .id))) inp =
            some ([], st.length + inner.length + 4) := by
          simpa only [natToUnary, List.replicate_zero] using ha'
        refine ⟨(st.length + inner.length + 4) + (st.length + 4) + 1, by omega, ?_⟩
        rw [mulUnaryStepProg]
        apply evalWordProg_branch_nil ha'0 hstop; omega
    | succ a'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hb' : evalWordProg (st.length + inner.length + 4) (.pairR (.pairR (.tail .id))) inp =
            some (natToUnary b, st.length + inner.length + 4) := by
          have h := evalWordProg_pairR (F := st.length + inner.length + 4) hpR (by omega)
          rw [show st.length + 3 + inner.length + 1 = st.length + inner.length + 4 by omega] at h
          simpa only [inner, pairRight_encPair] using h
        have ha'' : evalWordProg (st.length + inner.length + 5)
            (.tail (.pairL (.pairR (.tail .id)))) inp =
            some (natToUnary a'', st.length + inner.length + 5) := by
          have h := evalWordProg_tail (F := st.length + inner.length + 5) ha' (by omega)
          simpa only [natToUnary, List.replicate_succ, List.tail_cons] using h
        set Fapp := (st.length + 3) + (st.length + inner.length + 4) + acc + b + 1
        have happ : evalWordProg Fapp
            (.append (.pairL (.tail .id)) (.pairR (.pairR (.tail .id)))) inp =
            some (natToUnary (acc + b), Fapp) := by
          have h := evalWordProg_append (F := Fapp) hpL hb' (by simp [Fapp]; omega)
          have hrep : natToUnary acc ++ natToUnary b = natToUnary (acc + b) :=
            (List.replicate_add acc b true).symm
          simpa only [natToUnary_length, hrep] using h
        set Fm1 := 2 * (st.length + inner.length + 5) + (st.length + inner.length + 4) +
          5 * a'' + b + 5
        obtain ⟨sm1, hsm1, hmk1⟩ := evalWordProg_mkPairProg ha'' hb' (F := Fm1)
          (by simp only [natToUnary_length, Fm1]; omega)
        set Fm2 := 2 * Fapp + Fm1 + 5 * (acc + b) + (2 * a'' + 1 + b) + 5
        obtain ⟨sm2, hsm2, hmk2⟩ := evalWordProg_mkPairProg happ hmk1 (F := Fm2)
          (by simp only [natToUnary_length, encPair_length, Fm2]; omega)
        have hsm2_le : sm2 ≤ Fm2 := evalWordProg_steps_le hmk2
        have hc := evalWordProg_cons (F := Fm2 + 1) true hmk2 (by omega)
        have hFm2_le : Fm2 ≤ 60 * (acc + (a'' + 1) + b + 2) := by
          dsimp only [Fm2, Fm1, Fapp]; omega
        refine ⟨(st.length + inner.length + 4) + (sm2 + 1) + 1, by omega, ?_⟩
        rw [mulUnaryStepProg]
        have ha'1 : evalWordProg (st.length + inner.length + 4) (.pairL (.pairR (.tail .id))) inp =
            some (true :: natToUnary a'', st.length + inner.length + 4) := by
          simpa only [natToUnary, List.replicate_succ] using ha'
        apply evalWordProg_branch_true ha'1 hc; omega
  have hloop : ∀ (a' acc M : Nat),
      100 * (a' + 1) * (acc + a' * b + a' + b + 2) + 4 ≤ M →
      ∃ t, t ≤ 100 * (a' + 1) * (acc + a' * b + a' + b + 2) + 4 ∧
        evalWordProg M (.iter mulUnaryStepProg)
          (true :: encPair (natToUnary acc) (encPair (natToUnary a') (natToUnary b))) =
          some (false :: natToUnary (acc + a' * b), t) := by
    intro a'
    induction a' with
    | zero =>
        intro acc M hM
        have h80 : 80 * (acc + 0 + b + 2) + 1 ≤ M := by
          have : 80 * (acc + 0 + b + 2) + 1 ≤ 100 * (0 + 1) * (acc + 0 * b + 0 + b + 2) + 4 := by
            nlinarith
          omega
        obtain ⟨t1, ht1, h1⟩ := hstep acc 0 (M - 1) (by omega)
        simp only [↓reduceIte] at h1
        have ht1_M : 1 + t1 + 1 ≤ M := by
          have : 80 * (acc + 0 + b + 2) + 2 ≤ 100 * (0 + 1) * (acc + 0 * b + 0 + b + 2) + 4 := by
            nlinarith
          omega
        have h2 := evalWordProg_iter_false mulUnaryStepProg (natToUnary acc)
          (F := M - 1 - t1) (by omega)
        refine ⟨1 + t1 + 1, by nlinarith, ?_⟩
        simp only [Nat.zero_mul, Nat.add_zero]
        apply evalWordProg_iter_true h1 h2; omega
    | succ a'' ih =>
        intro acc M hM
        have hinv : acc + (a'' + 1) * b = (acc + b) + a'' * b := by ring
        have h80 : 80 * (acc + (a'' + 1) + b + 2) + 1 ≤ M := by
          have hle1 : acc + (a'' + 1) + b + 2 ≤ acc + (a'' + 1) * b + (a'' + 1) + b + 2 := by
            omega
          have hle2 : 80 * (acc + (a'' + 1) + b + 2) ≤
              100 * (a'' + 1 + 1) * (acc + (a'' + 1) * b + (a'' + 1) + b + 2) := by
            have := Nat.mul_le_mul (show 80 ≤ 100 * (a'' + 1 + 1) by omega) hle1
            simpa only [Nat.mul_assoc] using this
          omega
        obtain ⟨t1, ht1, h1⟩ := hstep acc (a'' + 1) (M - 1) (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
        have hgap : 100 * (a'' + 1) * ((acc + b) + a'' * b + a'' + b + 2) + 4 + 1 + t1 ≤ M := by
          have : acc + b + a'' * b + a'' + b + 2 ≤ acc + (a'' + 1) * b + (a'' + 1) + b + 2 := by
            nlinarith
          have hmul : 100 * (a'' + 1) * (acc + b + a'' * b + a'' + b + 2) ≤
              100 * (a'' + 1) * (acc + (a'' + 1) * b + (a'' + 1) + b + 2) :=
            Nat.mul_le_mul_left _ this
          nlinarith
        obtain ⟨t2, ht2, h2⟩ := ih (acc + b) (M - 1 - t1) (by omega)
        refine ⟨1 + t1 + t2, ?_, ?_⟩
        · have : acc + b + a'' * b + a'' + b + 2 ≤ acc + (a'' + 1) * b + (a'' + 1) + b + 2 := by
            nlinarith
          have hmul : 100 * (a'' + 1) * (acc + b + a'' * b + a'' + b + 2) ≤
              100 * (a'' + 1) * (acc + (a'' + 1) * b + (a'' + 1) + b + 2) :=
            Nat.mul_le_mul_left _ this
          nlinarith
        · rw [hinv]
          apply evalWordProg_iter_true h1 h2; omega
  set x := encPair (natToUnary a) (natToUnary b)
  have hx : x.length = 2 * a + 1 + b := by simp [x]
  have hconst : evalWordProg 1 (.const []) x = some ([], 1) :=
    evalWordProg_const [] x (by simp)
  have hid := evalWordProg_id (F := 1) x (le_refl 1)
  obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg hconst hid (F := 2 * a + b + 10)
    (by simp only [List.length_nil, hx]; omega)
  simp only [List.length_nil, hx] at hsm
  have hinit := evalWordProg_cons (F := 2 * a + b + 11) true hmk (by omega)
  have h250 : 200 * (a + 1) ^ 2 * (b + 1) + 50 * (a + 1) ^ 2 * (b + 1) =
      250 * (a + 1) ^ 2 * (b + 1) := by ring
  have h1 : a * b + a + b + 2 ≤ 2 * (a + 1) * (b + 1) := by nlinarith
  have h2 : 100 * (a + 1) * (a * b + a + b + 2) ≤ 200 * (a + 1) ^ 2 * (b + 1) := by
    calc 100 * (a + 1) * (a * b + a + b + 2)
        ≤ 100 * (a + 1) * (2 * (a + 1) * (b + 1)) := Nat.mul_le_mul_left _ h1
      _ = 200 * (a + 1) ^ 2 * (b + 1) := by ring
  have h3 : 2 * a + b + 20 ≤ 50 * (a + 1) ^ 2 * (b + 1) := by nlinarith
  have hM : 100 * (a + 1) * (0 + a * b + a + b + 2) + 4 ≤ F - (2 * a + b + 11) - 1 := by
    simp only [Nat.zero_add]; omega
  obtain ⟨tl, htl, hl⟩ := hloop a 0 (F - (2 * a + b + 11) - 1) hM
  simp only [Nat.zero_add] at htl
  have htail := evalWordProg_tail (F := F - (2 * a + b + 11)) hl (by omega)
  simp only [List.tail_cons, Nat.zero_add] at htail
  refine ⟨(sm + 1) + (tl + 1), by omega, ?_⟩
  rw [mulUnaryProg]
  apply evalWordProg_comp hinit htail; omega

/-- Fixed-exponent unary power program computing `natToUnary (n ^ k)` from `natToUnary n`. -/
def powUnaryProg : Nat → WordProg
  | 0 => .const [true]
  | k + 1 => .comp (mkPairProg .id (powUnaryProg k)) mulUnaryProg

/-- Exact evaluation and polynomial step bound for `powUnaryProg k` at every fixed degree `k`. -/
theorem evalWordProg_powUnaryProg (k : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n F : Nat), C * (n + 1) ^ (k + 2) ≤ F →
      ∃ t, t ≤ C * (n + 1) ^ (k + 2) ∧
        evalWordProg F (powUnaryProg k) (natToUnary n) = some (natToUnary (n ^ k), t) := by
  induction k with
  | zero =>
      refine ⟨4, by omega, fun n F hF => ?_⟩
      simp only [Nat.zero_add] at hF ⊢
      have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
      refine ⟨2, by omega, ?_⟩
      have hc : evalWordProg F (.const [true]) (natToUnary n) = some ([true], 2) :=
        evalWordProg_const [true] (natToUnary n) (by simp; omega)
      simpa only [powUnaryProg, Nat.pow_zero, natToUnary, List.replicate_one] using hc
  | succ k ih =>
      obtain ⟨C, hC1, hC⟩ := ih
      refine ⟨C + 600, by omega, fun n F hF => ?_⟩
      have hpow_le : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      have hpow_grow : (n + 1) ^ (k + 2) ≤ (n + 1) ^ (k + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_k : (n + 1) ^ k ≤ (n + 1) ^ (k + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_mul : (n + 1) ^ 2 * (n ^ k + 1) ≤ 2 * (n + 1) ^ (k + 2) := by
        have h1 : n ^ k + 1 ≤ 2 * (n + 1) ^ k := by
          have : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
          omega
        calc (n + 1) ^ 2 * (n ^ k + 1)
            ≤ (n + 1) ^ 2 * (2 * (n + 1) ^ k) := Nat.mul_le_mul_left _ h1
          _ = 2 * ((n + 1) ^ k * (n + 1) ^ 2) := by ring
          _ = 2 * (n + 1) ^ (k + 2) := by rw [← Nat.pow_add]
      have h1 := evalWordProg_id (F := 1) (natToUnary n) (le_refl 1)
      obtain ⟨tk, htk, hk⟩ := hC n (C * (n + 1) ^ (k + 2)) (le_refl _)
      set Fm := 2 * 1 + C * (n + 1) ^ (k + 2) + 5 * n + n ^ k + 5
      obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg h1 hk (F := Fm)
        (by simp only [natToUnary_length, Fm]; omega)
      have hFm_le : Fm ≤ (C + 20) * (n + 1) ^ (k + 2) := by
        have hlin : 5 * n + 7 ≤ 19 * (n + 1) ^ (k + 2) := by
          have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (k + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        have hmulC : (C + 20) * (n + 1) ^ (k + 2) =
            C * (n + 1) ^ (k + 2) + 20 * (n + 1) ^ (k + 2) := by ring
        dsimp only [Fm]; omega
      set Fmul := 250 * (n + 1) ^ 2 * (n ^ k + 1)
      obtain ⟨tm, htm, hmul⟩ := evalWordProg_mulUnaryProg n (n ^ k) (F := Fmul) (le_refl _)
      have hFmul_le : Fmul ≤ 500 * (n + 1) ^ (k + 2) := by
        dsimp only [Fmul]; nlinarith
      have hsum : Fm + Fmul ≤ (C + 600) * (n + 1) ^ (k + 3) := by
        have h1' : (C + 20) * (n + 1) ^ (k + 2) + 500 * (n + 1) ^ (k + 2) =
            (C + 520) * (n + 1) ^ (k + 2) := by ring
        have h2' : (C + 520) * (n + 1) ^ (k + 2) ≤ (C + 600) * (n + 1) ^ (k + 3) :=
          Nat.mul_le_mul (by omega) hpow_grow
        omega
      have hF' : (C + 600) * (n + 1) ^ (k + 3) ≤ F := hF
      have hsm_le : sm ≤ Fm := evalWordProg_steps_le hmk
      refine ⟨sm + tm, by change sm + tm ≤ (C + 600) * (n + 1) ^ (k + 3); omega, ?_⟩
      rw [powUnaryProg, Nat.pow_succ']
      apply evalWordProg_comp hmk hmul; omega

/-- Step program for dynamic exponentiation `powDynamicUnaryProg`: operates on
`true :: encPair acc (encPair base exp')`. -/
def powDynamicStepProg : WordProg :=
  .branch (.pairR (.pairR (.tail .id)))
    (.cons false (.pairL (.tail .id)))
    (.cons true (mkPairProg
      (.comp (mkPairProg (.pairL (.tail .id)) (.pairL (.pairR (.tail .id)))) mulUnaryProg)
      (mkPairProg (.pairL (.pairR (.tail .id))) (.tail (.pairR (.pairR (.tail .id)))))))
    (.cons true (mkPairProg
      (.comp (mkPairProg (.pairL (.tail .id)) (.pairL (.pairR (.tail .id)))) mulUnaryProg)
      (mkPairProg (.pairL (.pairR (.tail .id))) (.tail (.pairR (.pairR (.tail .id)))))))

/-- Pure `WordProg` computing `natToUnary (base ^ exp)` from
`encPair (natToUnary base) (natToUnary exp)`. -/
def powDynamicUnaryProg : WordProg :=
  .comp (.cons true (mkPairProg (.const [true]) .id)) (.tail (.iter powDynamicStepProg))

/-- `powDynamicUnaryProg` halts on every `(base, exp)` with exact output `natToUnary (base ^ exp)`. -/
theorem haltsWith_powDynamicUnaryProg (base exp : Nat) :
    HaltsWith powDynamicUnaryProg (encPair (natToUnary base) (natToUnary exp))
      (natToUnary (base ^ exp)) := by
  have hloop : ∀ (e acc : Nat),
      HaltsWith (.iter powDynamicStepProg)
        (true :: encPair (natToUnary acc) (encPair (natToUnary base) (natToUnary e)))
        (false :: natToUnary (acc * base ^ e)) := by
    intro e
    induction e with
    | zero =>
        intro acc
        set inp := true :: encPair (natToUnary acc) (encPair (natToUnary base) (natToUnary 0))
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (natToUnary acc) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp (encPair (natToUnary base) []) := by
          simpa only [inp, List.tail_cons, pairRight_encPair, natToUnary, List.replicate_zero] using
            haltsWith_pairR htl
        have he0 : HaltsWith (.pairR (.pairR (.tail .id))) inp [] := by
          simpa only [pairRight_encPair] using haltsWith_pairR hpR
        have hstep : HaltsWith powDynamicStepProg inp (false :: natToUnary acc) := by
          unfold powDynamicStepProg
          exact haltsWith_branch_nil he0 (haltsWith_cons false hpL)
        simpa only [Nat.pow_zero, Nat.mul_one] using
          haltsWith_iter_true hstep (haltsWith_iter_false _ _)
    | succ e' ih =>
        intro acc
        set inp := true :: encPair (natToUnary acc) (encPair (natToUnary base) (natToUnary (e' + 1)))
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (natToUnary acc) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp
            (encPair (natToUnary base) (true :: natToUnary e')) := by
          simpa only [inp, List.tail_cons, pairRight_encPair, natToUnary, List.replicate_succ] using
            haltsWith_pairR htl
        have hbase : HaltsWith (.pairL (.pairR (.tail .id))) inp (natToUnary base) := by
          simpa only [pairLeft_encPair] using haltsWith_pairL hpR
        have hexp : HaltsWith (.pairR (.pairR (.tail .id))) inp (true :: natToUnary e') := by
          simpa only [pairRight_encPair] using haltsWith_pairR hpR
        have hexp' : HaltsWith (.tail (.pairR (.pairR (.tail .id)))) inp (natToUnary e') := by
          simpa only [List.tail_cons] using haltsWith_tail hexp
        obtain ⟨tm, _, hmul⟩ := evalWordProg_mulUnaryProg acc base (le_refl _)
        have hacc' : HaltsWith
            (.comp (mkPairProg (.pairL (.tail .id)) (.pairL (.pairR (.tail .id)))) mulUnaryProg)
            inp (natToUnary (acc * base)) :=
          haltsWith_comp (haltsWith_mkPair hpL hbase) (haltsWith_of_eval hmul)
        have hstep : HaltsWith powDynamicStepProg inp
            (true :: encPair (natToUnary (acc * base)) (encPair (natToUnary base) (natToUnary e'))) := by
          unfold powDynamicStepProg
          exact haltsWith_branch_true hexp
            (haltsWith_cons true (haltsWith_mkPair hacc' (haltsWith_mkPair hbase hexp')))
        have hih := ih (acc * base)
        rw [show acc * base * base ^ e' = acc * base ^ (e' + 1) by rw [Nat.pow_succ']; ring] at hih
        exact haltsWith_iter_true hstep hih
  unfold powDynamicUnaryProg
  have hinit : HaltsWith (.cons true (mkPairProg (.const [true]) .id))
      (encPair (natToUnary base) (natToUnary exp))
      (true :: encPair (natToUnary 1) (encPair (natToUnary base) (natToUnary exp))) := by
    simpa only [natToUnary, List.replicate_one] using
      haltsWith_cons true (haltsWith_mkPair (haltsWith_const [true] _) (haltsWith_id _))
  have hl := hloop exp 1
  simp only [Nat.one_mul] at hl
  simpa only [List.tail_cons] using haltsWith_comp hinit (haltsWith_tail hl)

/-- Pads any `WordProg` with `m` leading identity compositions so its code `encodeProg` is at
least `m` while preserving exact semantics with `+ m` step overhead. -/
def padIdProg : Nat → WordProg → WordProg
  | 0, p => p
  | m + 1, p => .comp .id (padIdProg m p)

/-- Padding `m` times strictly raises `encodeProg` to at least `m`. -/
theorem encodeProg_padIdProg_ge (m : Nat) (p : WordProg) : m ≤ encodeProg (padIdProg m p) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
      simp only [padIdProg, encodeProg]
      have hge : encodeProg (padIdProg m p) ≤ Nat.pair 0 (encodeProg (padIdProg m p)) :=
        Nat.right_le_pair 0 _
      omega

/-- `padIdProg m p` computes the exact same output as `p` with exactly `+ m` steps. -/
theorem evalWordProg_padIdProg (m : Nat) {p : WordProg} {x y : Word} {F s : Nat}
    (h : evalWordProg F p x = some (y, s)) :
    evalWordProg (F + m) (padIdProg m p) x = some (y, s + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
      have hs := evalWordProg_steps_le ih
      have hid := evalWordProg_id (F := 1) x (le_refl 1)
      have hc := evalWordProg_comp (F := F + m + 1) hid ih (by omega)
      simpa only [padIdProg, Nat.add_assoc, Nat.add_comm 1 (s + m)] using hc

/-- All binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Membership characterization for `allWordsOfLen`. -/
theorem mem_allWordsOfLen {n : Nat} {w : Word} : w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
      cases w with
      | nil => simp [allWordsOfLen]
      | cons b bs =>
          cases b <;> simp [allWordsOfLen, ih]

/-- Finite-table lookup `WordProg` deciding membership in a hardcoded list `ws`. -/
def memListProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => .branch (.eq .id (.const w)) (.const [false]) (memListProg ws) (.const [true])

/-- Exact evaluation and linear step bound for `memListProg ws`. -/
theorem evalWordProg_memListProg (ws : List Word) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (x : Word) (F : Nat), C * (x.length + 1) ≤ F →
      ∃ t, t ≤ C * (x.length + 1) ∧
        evalWordProg F (memListProg ws) x = some ([decide (x ∈ ws)], t) := by
  induction ws with
  | nil =>
      refine ⟨3, by omega, fun x F hF => ⟨2, by omega, ?_⟩⟩
      have hc : evalWordProg F (.const [false]) x = some ([false], 2) :=
        evalWordProg_const [false] x (by simp; omega)
      simpa only [memListProg, List.not_mem_nil, decide_false] using hc
  | cons w ws ih =>
      obtain ⟨C, hC1, hC⟩ := ih
      refine ⟨C + w.length + 10, by omega, fun x F hF => ?_⟩
      have hid := evalWordProg_id (F := 1) x (le_refl 1)
      have hcw := evalWordProg_const (F := w.length + 1) w x (le_refl _)
      set Feq := 1 + (w.length + 1) + min x.length w.length + 1
      have heq : evalWordProg Feq (.eq .id (.const w)) x = some ([decide (x = w)], Feq) :=
        evalWordProg_eq hid hcw (by omega)
      have hFeq_le : Feq ≤ x.length + w.length + 4 := by
        have := Nat.min_le_left x.length w.length; dsimp only [Feq]; omega
      by_cases hxw : x = w
      · rw [decide_eq_true hxw] at heq
        have ht : evalWordProg 2 (.const [true]) x = some ([true], 2) :=
          evalWordProg_const [true] x (by simp)
        have hF_big : Feq + 3 ≤ F := by nlinarith
        refine ⟨Feq + 2 + 1, by nlinarith, ?_⟩
        rw [decide_eq_true (List.mem_cons.mpr (Or.inl hxw)), memListProg]
        apply evalWordProg_branch_true heq ht; omega
      · rw [decide_eq_false hxw] at heq
        have hFeq_F : Feq + 1 + C * (x.length + 1) ≤ F := by nlinarith
        have hF_sub : C * (x.length + 1) ≤ F - Feq - 1 := by omega
        obtain ⟨ts, hts, hs⟩ := hC x (F - Feq - 1) hF_sub
        refine ⟨Feq + ts + 1, by nlinarith, ?_⟩
        have hmem_iff : decide (x ∈ w :: ws) = decide (x ∈ ws) := by simp [List.mem_cons, hxw]
        rw [hmem_iff, memListProg]
        apply evalWordProg_branch_false heq hs; omega

/-- Finite-exception patching lemma: if a `WordProg` `p` decides `L` on `false :: z` in
`c * (|z| + 2)^d` steps for all `|z| ≥ N`, then `L ∈ InP`. -/
theorem inP_of_agree_ge {L : Word → Bool} {p : WordProg} {c d N : Nat}
    (hagree : ∀ z : Word, N ≤ z.length →
      ∃ y s, evalWordProg (c * (z.length + 2) ^ d) p (false :: z) = some (y, s) ∧ toBool y = L z) :
    InP L := by
  let goodWords : List Word :=
    ((List.range N).flatMap allWordsOfLen).filter (fun z => L z)
  have hgood : ∀ z : Word, z.length < N → decide (z ∈ goodWords) = L z := by
    intro z hz
    have hmem : z ∈ (List.range N).flatMap allWordsOfLen := by
      rw [List.mem_flatMap]
      exact ⟨z.length, List.mem_range.mpr hz, mem_allWordsOfLen.mpr rfl⟩
    cases hL : L z <;> simp [goodWords, List.mem_filter, hmem, hL]
  obtain ⟨Cm, hCm1, hCm⟩ := evalWordProg_memListProg goodWords
  let patchProg : WordProg :=
    .branch (.comp (mkPairProg toUnaryLenProg (.const (natToUnary N))) ltUnaryProg)
      (.const [false]) (.comp (.cons false .id) p) (memListProg goodWords)
  let K := c * 2 ^ d + Cm + 120 * (N + 1) + 200
  refine ⟨K, d + 2, patchProg, fun z => ?_⟩
  have hpow2 : (z.length + 2) ^ d ≤ 2 ^ d * (z.length + 1) ^ d := by
    have hle : z.length + 2 ≤ 2 * (z.length + 1) := by omega
    calc (z.length + 2) ^ d ≤ (2 * (z.length + 1)) ^ d := Nat.pow_le_pow_left hle d
      _ = 2 ^ d * (z.length + 1) ^ d := Nat.mul_pow 2 (z.length + 1) d
  have hpow_d : (z.length + 1) ^ d ≤ (z.length + 1) ^ (d + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_sq : (z.length + 1) ^ 2 ≤ (z.length + 1) ^ (d + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htu := evalWordProg_toUnaryLenProg z (le_refl _)
  have hcN := evalWordProg_const (F := N + 1) (natToUnary N) z (by simp)
  set Fmk := 2 * (2 * z.length + 5) + (N + 1) + 5 * z.length + N + 5
  obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg htu hcN (F := Fmk)
    (by simp only [natToUnary_length, Fmk]; omega)
  obtain ⟨slt, hslt, hlt⟩ := evalWordProg_ltUnaryProg z.length N (le_refl _)
  set Fcond := max Fmk (smk + 40 * (z.length + 1) * (z.length + N + 2))
  have hcond := evalWordProg_comp (F := Fcond) hmk hlt (le_refl _)
  have hFcond_le : Fcond ≤ 100 * (N + 1) * (z.length + 1) ^ 2 + 40 := by
    have h1 : z.length + N + 2 ≤ (N + 2) * (z.length + 1) := by nlinarith
    have h2 : 40 * (z.length + 1) * (z.length + N + 2) ≤
        40 * (N + 2) * (z.length + 1) ^ 2 := by
      have := Nat.mul_le_mul_left (40 * (z.length + 1)) h1
      calc 40 * (z.length + 1) * (z.length + N + 2)
          ≤ 40 * (z.length + 1) * ((N + 2) * (z.length + 1)) := this
        _ = 40 * (N + 2) * (z.length + 1) ^ 2 := by ring
    have h3 : Fmk ≤ 10 * (N + 1) * (z.length + 1) ^ 2 + 20 := by
      dsimp only [Fmk]; nlinarith
    have hsmk_le : smk ≤ Fmk := evalWordProg_steps_le hmk
    have h4 : 10 * (N + 1) + 40 * (N + 2) ≤ 100 * (N + 1) := by omega
    have h5 : (10 * (N + 1) + 40 * (N + 2)) * (z.length + 1) ^ 2 ≤
        100 * (N + 1) * (z.length + 1) ^ 2 := Nat.mul_le_mul_right _ h4
    dsimp only [Fcond]
    exact max_le (by nlinarith) (by nlinarith)
  have hK_big : Fcond + c * (z.length + 2) ^ d + Cm * (z.length + 1) + 20 ≤
      K * (z.length + 1) ^ (d + 2) := by
    have h1 : c * (z.length + 2) ^ d ≤ c * 2 ^ d * (z.length + 1) ^ (d + 2) := by
      calc c * (z.length + 2) ^ d ≤ c * (2 ^ d * (z.length + 1) ^ d) :=
            Nat.mul_le_mul_left c hpow2
        _ = c * 2 ^ d * (z.length + 1) ^ d := by ring
        _ ≤ c * 2 ^ d * (z.length + 1) ^ (d + 2) := Nat.mul_le_mul_left _ hpow_d
    have h2 : Cm * (z.length + 1) ≤ Cm * (z.length + 1) ^ (d + 2) := by
      have : z.length + 1 ≤ (z.length + 1) ^ (d + 2) :=
        Nat.le_self_pow (by omega : d + 2 ≠ 0) (z.length + 1)
      exact Nat.mul_le_mul_left Cm this
    have h3 : 100 * (N + 1) * (z.length + 1) ^ 2 ≤
        120 * (N + 1) * (z.length + 1) ^ (d + 2) :=
      le_trans (Nat.mul_le_mul_left _ hpow_sq) (Nat.mul_le_mul_right _ (by omega))
    have h4 : 60 ≤ 200 * (z.length + 1) ^ (d + 2) := by
      have : 1 ≤ (z.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
      omega
    have hK_eq : K * (z.length + 1) ^ (d + 2) =
        c * 2 ^ d * (z.length + 1) ^ (d + 2) + Cm * (z.length + 1) ^ (d + 2) +
          120 * (N + 1) * (z.length + 1) ^ (d + 2) + 200 * (z.length + 1) ^ (d + 2) := by
      dsimp only [K]; ring
    omega
  by_cases hltN : z.length < N
  · rw [decide_eq_true hltN] at hcond
    have hcond_le := evalWordProg_steps_le hcond
    obtain ⟨tm, htm, hm⟩ := hCm z (K * (z.length + 1) ^ (d + 2) - (smk + slt) - 1) (by omega)
    refine ⟨[decide (z ∈ goodWords)], (smk + slt) + tm + 1, ?_, ?_⟩
    · dsimp only; apply evalWordProg_branch_true hcond hm; omega
    · rw [hgood z hltN]; cases L z <;> rfl
  · rw [decide_eq_false hltN] at hcond
    have hcond_le := evalWordProg_steps_le hcond
    obtain ⟨y, s, hs, htb⟩ := hagree z (by omega)
    have hcons := evalWordProg_cons (F := 2) false (evalWordProg_id (F := 1) z (le_refl 1)) (by omega)
    have hcomp := evalWordProg_comp (F := 2 + c * (z.length + 2) ^ d) hcons hs (by omega)
    refine ⟨y, (smk + slt) + (2 + s) + 1, ?_, htb⟩
    dsimp only; apply evalWordProg_branch_false hcond hcomp; omega

/-! ## Section 2: Three-Phase Delayed Diagonalizer & `O(n^2)` Phase-Lookup Oracle -/

/-- Exact evaluation inversion for `WordProg.branch` when the condition halts with `true :: tail`. -/
theorem evalWordProg_branch_true_inv {F s : Nat} {c pN pF pT : WordProg} {x y tail : Word}
    (h : evalWordProg F (.branch c pN pF pT) x = some (y, s))
    (hc : HaltsWith c x (true :: tail)) :
    ∃ sc sb, evalWordProg F c x = some (true :: tail, sc) ∧
      evalWordProg (F - sc - 1) pT x = some (y, sb) ∧ s = sc + sb + 1 := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg c) x with
  | none => simp [h1] at h
  | some r1 =>
      simp only [h1] at h
      have heq : r1.1 = true :: tail := haltsWith_det (haltsWith_of_eval h1) hc
      rw [heq] at h
      cases h2 : evalOracleProg (fun _ => false) (F - r1.2 - 1) (embedProg pT) x with
      | none => simp [h2] at h
      | some r2 =>
          simp only [h2] at h
          obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
          refine ⟨r1.2, r2.2, ?_, h2, rfl⟩
          change evalOracleProg (fun _ => false) F (embedProg c) x = some (true :: tail, r1.2)
          rw [h1, ← heq]

/-- Exact evaluation inversion for `WordProg.branch` when the condition halts with `false :: tail`. -/
theorem evalWordProg_branch_false_inv {F s : Nat} {c pN pF pT : WordProg} {x y tail : Word}
    (h : evalWordProg F (.branch c pN pF pT) x = some (y, s))
    (hc : HaltsWith c x (false :: tail)) :
    ∃ sc sb, evalWordProg F c x = some (false :: tail, sc) ∧
      evalWordProg (F - sc - 1) pF x = some (y, sb) ∧ s = sc + sb + 1 := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg c) x with
  | none => simp [h1] at h
  | some r1 =>
      simp only [h1] at h
      have heq : r1.1 = false :: tail := haltsWith_det (haltsWith_of_eval h1) hc
      rw [heq] at h
      cases h2 : evalOracleProg (fun _ => false) (F - r1.2 - 1) (embedProg pF) x with
      | none => simp [h2] at h
      | some r2 =>
          simp only [h2] at h
          obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
          refine ⟨r1.2, r2.2, ?_, h2, rfl⟩
          change evalOracleProg (fun _ => false) F (embedProg c) x = some (false :: tail, r1.2)
          rw [h1, ← heq]

/-- Exact evaluation inversion for `WordProg.branch` when the condition halts with `[]`. -/
theorem evalWordProg_branch_nil_inv {F s : Nat} {c pN pF pT : WordProg} {x y : Word}
    (h : evalWordProg F (.branch c pN pF pT) x = some (y, s))
    (hc : HaltsWith c x []) :
    ∃ sc sb, evalWordProg F c x = some ([], sc) ∧
      evalWordProg (F - sc - 1) pN x = some (y, sb) ∧ s = sc + sb + 1 := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg c) x with
  | none => simp [h1] at h
  | some r1 =>
      simp only [h1] at h
      have heq : r1.1 = [] := haltsWith_det (haltsWith_of_eval h1) hc
      rw [heq] at h
      cases h2 : evalOracleProg (fun _ => false) (F - r1.2 - 1) (embedProg pN) x with
      | none => simp [h2] at h
      | some r2 =>
          simp only [h2] at h
          obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
          refine ⟨r1.2, r2.2, ?_, h2, rfl⟩
          change evalOracleProg (fun _ => false) F (embedProg c) x = some ([], r1.2)
          rw [h1, ← heq]

/-- Any halting evaluation of `WordProg.branch` forces its condition program to halt within the
same fuel budget. -/
theorem evalWordProg_branch_cond_inv {F s : Nat} {c pN pF pT : WordProg} {x y : Word}
    (h : evalWordProg F (.branch c pN pF pT) x = some (y, s)) :
    ∃ yc sc, evalWordProg F c x = some (yc, sc) := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  cases h1 : evalOracleProg (fun _ => false) F (embedProg c) x with
  | none => simp [h1] at h
  | some r1 => exact ⟨r1.1, r1.2, h1⟩

/-- Exact evaluation inversion for `WordProg.iter` on `true :: bs`. -/
theorem evalWordProg_iter_true_inv {F s : Nat} {step : WordProg} {bs z : Word}
    (h : evalWordProg F (.iter step) (true :: bs) = some (z, s)) :
    0 < F ∧ ∃ y s₁ s₂, evalWordProg (F - 1) step (true :: bs) = some (y, s₁) ∧
      evalWordProg (F - 1 - s₁) (.iter step) y = some (z, s₂) ∧ s = 1 + s₁ + s₂ := by
  unfold evalWordProg at h
  rw [embedProg, evalOracleProg] at h
  by_cases h0 : F = 0
  · simp [h0] at h
  · simp only [h0, ↓reduceDIte] at h
    cases h1 : evalOracleProg (fun _ => false) (F - 1) (embedProg step) (true :: bs) with
    | none => simp [h1] at h
    | some r1 =>
        simp only [h1] at h
        cases h2 : evalOracleProg (fun _ => false) (F - 1 - r1.2) (.iter (embedProg step)) r1.1 with
        | none => simp [h2] at h
        | some r2 =>
            simp only [h2] at h
            obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp h
            exact ⟨by omega, r1.1, r1.2, r2.2, h1, h2, rfl⟩

/-- Exact rank of the all-`false` word `List.replicate n false`: `wordRank + 1 = 2^n`. -/
@[simp] theorem wordRank_replicate_false (n : Nat) :
    wordRank (List.replicate n false) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, wordRank, Nat.pow_succ, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Every word `w` of length at least `n` has `wordRank` at least `wordRank (List.replicate n false)`. -/
theorem wordRank_replicate_false_le {n : Nat} {w : Word} (h : n ≤ w.length) :
    wordRank (List.replicate n false) ≤ wordRank w := by
  have h1 := wordRank_replicate_false n
  have h2 := (wordRank_window w).1
  have h3 : 2 ^ n ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) h
  omega

/-- Monotonicity of word length under `wordRank`: `wordRank u ≤ wordRank v → u.length ≤ v.length`. -/
theorem length_le_of_wordRank_le {u v : Word} (h : wordRank u ≤ wordRank v) :
    u.length ≤ v.length := by
  by_contra hgt
  have hlt : v.length < u.length := by omega
  have := wordRank_lt_of_length_lt hlt
  omega

/-- Multiplies the unary output of `p` by a fixed constant `c`. -/
def constMulProg (c : Nat) (p : WordProg) : WordProg :=
  .comp (mkPairProg (.const (natToUnary c)) p) mulUnaryProg

/-- `HaltsWith` for `constMulProg c p`. -/
theorem haltsWith_constMulProg {c n : Nat} {p : WordProg} {x : Word}
    (hp : HaltsWith p x (natToUnary n)) :
    HaltsWith (constMulProg c p) x (natToUnary (c * n)) := by
  obtain ⟨t, _, hmul⟩ := evalWordProg_mulUnaryProg c n (le_refl _)
  exact haltsWith_comp (haltsWith_mkPair (haltsWith_const (natToUnary c) x) hp) (haltsWith_of_eval hmul)

/-- Step program converting unary `natToUnary n` into `List.replicate n false`. -/
def toFalseUnaryStepProg : WordProg :=
  .branch (.pairR (.tail .id))
    (.cons false (.pairL (.tail .id)))
    (.cons true (mkPairProg (.cons false (.pairL (.tail .id))) (.tail (.pairR (.tail .id)))))
    (.cons true (mkPairProg (.cons false (.pairL (.tail .id))) (.tail (.pairR (.tail .id)))))

/-- Pure `WordProg` mapping `natToUnary n` to `List.replicate n false`. -/
def toFalseUnaryProg : WordProg :=
  .comp (.cons true (mkPairProg (.const []) .id)) (.tail (.iter toFalseUnaryStepProg))

/-- `toFalseUnaryProg` halts on `natToUnary n` with output `List.replicate n false`. -/
theorem haltsWith_toFalseUnaryProg (n : Nat) :
    HaltsWith toFalseUnaryProg (natToUnary n) (List.replicate n false) := by
  have hloop : ∀ (r a : Nat),
      HaltsWith (.iter toFalseUnaryStepProg)
        (true :: encPair (List.replicate a false) (natToUnary r))
        (false :: List.replicate (a + r) false) := by
    intro r
    induction r with
    | zero =>
        intro a
        set inp := true :: encPair (List.replicate a false) (natToUnary 0)
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (List.replicate a false) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp [] := by
          simpa only [inp, List.tail_cons, pairRight_encPair, natToUnary, List.replicate_zero] using
            haltsWith_pairR htl
        have hstep : HaltsWith toFalseUnaryStepProg inp (false :: List.replicate a false) := by
          unfold toFalseUnaryStepProg
          exact haltsWith_branch_nil hpR (haltsWith_cons false hpL)
        simpa only [Nat.add_zero] using haltsWith_iter_true hstep (haltsWith_iter_false _ _)
    | succ r' ih =>
        intro a
        set inp := true :: encPair (List.replicate a false) (natToUnary (r' + 1))
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (List.replicate a false) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp (true :: natToUnary r') := by
          simpa only [inp, List.tail_cons, pairRight_encPair, natToUnary, List.replicate_succ] using
            haltsWith_pairR htl
        have htR : HaltsWith (.tail (.pairR (.tail .id))) inp (natToUnary r') := by
          simpa only [List.tail_cons] using haltsWith_tail hpR
        have hcL : HaltsWith (.cons false (.pairL (.tail .id))) inp (List.replicate (a + 1) false) := by
          simpa only [List.replicate_succ] using haltsWith_cons false hpL
        have hstep : HaltsWith toFalseUnaryStepProg inp
            (true :: encPair (List.replicate (a + 1) false) (natToUnary r')) := by
          unfold toFalseUnaryStepProg
          exact haltsWith_branch_true hpR (haltsWith_cons true (haltsWith_mkPair hcL htR))
        have hih := ih (a + 1)
        rw [show a + 1 + r' = a + (r' + 1) by omega] at hih
        exact haltsWith_iter_true hstep hih
  unfold toFalseUnaryProg
  have hinit : HaltsWith (.cons true (mkPairProg (.const []) .id)) (natToUnary n)
      (true :: encPair (List.replicate 0 false) (natToUnary n)) :=
    haltsWith_cons true (haltsWith_mkPair (haltsWith_const [] _) (haltsWith_id _))
  have hl := hloop n 0
  simp only [Nat.zero_add] at hl
  simpa only [List.tail_cons] using haltsWith_comp hinit (haltsWith_tail hl)

/-- Bundled concrete polynomial-time `NP` verifier specification for a language `L`. -/
structure NPVerifSpec (L : Word → Bool) where
  -- Verifier `WordProg` taking `encPair x w`.
  v : WordProg
  -- Witness-length polynomial coefficient.
  cw : Nat
  -- Witness-length polynomial degree.
  kw : Nat
  -- Verifier runtime polynomial coefficient.
  ct : Nat
  -- Verifier runtime polynomial degree.
  kt : Nat
  -- Totality of `v` on all `(x, w)` within `ct * (|x| + |w| + 1)^kt` steps.
  total : ∀ x w : Word, ∃ y s,
    evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s)
  -- Completeness for every `x` with `L x = true`.
  complete : ∀ x : Word, L x = true →
    ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
      ∃ y s, evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s) ∧
        toBool y = true
  -- Soundness on every witness `w`.
  sound : ∀ x w y s,
    evalWordProg (ct * (x.length + w.length + 1) ^ kt) v (encPair x w) = some (y, s) →
    toBool y = true → L x = true

/-- Step program for brute-force `NP` witness search: state is
`true :: encPair (encPair x (natToUnary W)) w`. -/
def bruteStepProg (v : WordProg) : WordProg :=
  .branch (.comp (mkPairProg (.pairR (.pairL (.tail .id))) (.comp (.pairR (.tail .id)) toUnaryLenProg))
      ltUnaryProg)
    (.const [false, false])
    (.branch (.comp (mkPairProg (.pairL (.pairL (.tail .id))) (.pairR (.tail .id))) v)
      (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
      (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
      (.const [false, true]))
    (.const [false, false])

/-- Total brute-force `WordProg` deciding `L` from its `NP` verifier `(v, cw, kw)` by enumerating
all witnesses `w` of length at most `cw * (|x| + 1)^kw` in length-lexicographic order. -/
def bruteDecideProg (v : WordProg) (cw kw : Nat) : WordProg :=
  .comp (.cons true (mkPairProg (mkPairProg .id
      (constMulProg cw (.comp (.cons true toUnaryLenProg) (powUnaryProg kw)))) (.const [])))
    (.tail (.iter (bruteStepProg v)))

/-- Exactness of `bruteDecideProg`: halts on every `x` with output `[L x]`. -/
theorem haltsWith_bruteDecideProg {L : Word → Bool} (spec : NPVerifSpec L) (x : Word) :
    HaltsWith (bruteDecideProg spec.v spec.cw spec.kw) x [L x] := by
  set W := spec.cw * (x.length + 1) ^ spec.kw
  have hv_halts : ∀ w : Word, ∃ b : Bool,
      (∃ y, HaltsWith spec.v (encPair x w) y ∧ toBool y = b) ∧
      (b = true → L x = true) ∧
      (L x = false → b = false) := by
    intro w
    obtain ⟨y, s, hs⟩ := spec.total x w
    refine ⟨toBool y, ⟨y, haltsWith_of_eval hs, rfl⟩, fun ht => spec.sound x w y s hs ht, fun hf => ?_⟩
    cases htb : toBool y with
    | false => rfl
    | true => exact absurd (spec.sound x w y s hs htb) (by simp [hf])
  have hstep : ∀ w : Word,
      (W < w.length →
        HaltsWith (bruteStepProg spec.v) (true :: encPair (encPair x (natToUnary W)) w) [false, false]) ∧
      (w.length ≤ W →
        ∃ y, HaltsWith spec.v (encPair x w) y ∧
          (toBool y = true →
            HaltsWith (bruteStepProg spec.v) (true :: encPair (encPair x (natToUnary W)) w) [false, true]) ∧
          (toBool y = false →
            HaltsWith (bruteStepProg spec.v) (true :: encPair (encPair x (natToUnary W)) w)
              (true :: encPair (encPair x (natToUnary W)) (nextWord w)))) := by
    intro w
    set p0 := encPair x (natToUnary W)
    set inp := true :: encPair p0 w
    have htl := haltsWith_tail (haltsWith_id inp)
    have hpL : HaltsWith (.pairL (.tail .id)) inp p0 := by
      simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
    have hpR : HaltsWith (.pairR (.tail .id)) inp w := by
      simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
    have hx : HaltsWith (.pairL (.pairL (.tail .id))) inp x := by
      simpa only [p0, pairLeft_encPair] using haltsWith_pairL hpL
    have hW : HaltsWith (.pairR (.pairL (.tail .id))) inp (natToUnary W) := by
      simpa only [p0, pairRight_encPair] using haltsWith_pairR hpL
    have hlt : HaltsWith
        (.comp (mkPairProg (.pairR (.pairL (.tail .id))) (.comp (.pairR (.tail .id)) toUnaryLenProg))
          ltUnaryProg) inp [decide (W < w.length)] :=
      haltsWith_comp (haltsWith_mkPair hW (haltsWith_comp hpR (haltsWith_toUnaryLenProg w)))
        (haltsWith_ltUnaryProg W w.length)
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · rw [decide_eq_true hgt] at hlt
      unfold bruteStepProg
      exact haltsWith_branch_true hlt (haltsWith_const [false, false] inp)
    · rw [decide_eq_false (by omega : ¬ W < w.length)] at hlt
      obtain ⟨b, ⟨y, hy, htb⟩, _, _⟩ := hv_halts w
      have hv : HaltsWith (.comp (mkPairProg (.pairL (.pairL (.tail .id))) (.pairR (.tail .id))) spec.v)
          inp y := haltsWith_comp (haltsWith_mkPair hx hpR) hy
      have hnext : HaltsWith
          (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
          inp (true :: encPair p0 (nextWord w)) :=
        haltsWith_cons true (haltsWith_mkPair hpL (haltsWith_comp hpR (haltsWith_nextWordProg w)))
      refine ⟨y, hy, fun ht => ?_, fun hf => ?_⟩
      · cases hyc : y with
        | nil => rw [hyc] at ht; cases ht
        | cons bb bs =>
            cases bb with
            | false => rw [hyc] at ht; cases ht
            | true =>
                rw [hyc] at hv
                unfold bruteStepProg
                exact haltsWith_branch_false hlt
                  (haltsWith_branch_true hv (haltsWith_const [false, true] inp))
      · unfold bruteStepProg
        cases hyc : y with
        | nil =>
            rw [hyc] at hv
            exact haltsWith_branch_false hlt (haltsWith_branch_nil hv hnext)
        | cons bb bs =>
            cases bb with
            | true => rw [hyc] at hf; cases hf
            | false =>
                rw [hyc] at hv
                exact haltsWith_branch_false hlt (haltsWith_branch_false hv hnext)
  have hloop : ∀ (d : Nat) (w : Word),
      (∃ u, wordRank w ≤ wordRank u ∧ wordRank u - wordRank w ≤ d ∧ u.length ≤ W ∧
        ∀ y, HaltsWith spec.v (encPair x u) y → toBool y = true) →
      HaltsWith (.iter (bruteStepProg spec.v))
        (true :: encPair (encPair x (natToUnary W)) w) [false, true] := by
    intro d
    induction d with
    | zero =>
        intro w ⟨u, hle, hdiff, huW, huacc⟩
        have hwu : w = u := by
          have h0 : wordRank u - wordRank w = 0 := by omega
          have h1 := nextWord_iterate_from hle
          rw [h0, Function.iterate_zero_apply] at h1
          exact h1
        subst hwu
        obtain ⟨y, hy, hacc, _⟩ := (hstep w).2 huW
        exact haltsWith_iter_true (hacc (huacc y hy)) (haltsWith_iter_false _ _)
    | succ d ih =>
        intro w ⟨u, hle, hdiff, huW, huacc⟩
        have hwW : w.length ≤ W := le_trans (length_le_of_wordRank_le hle) huW
        obtain ⟨y, hy, hacc, hrej⟩ := (hstep w).2 hwW
        cases htb : toBool y with
        | true => exact haltsWith_iter_true (hacc htb) (haltsWith_iter_false _ _)
        | false =>
            have hne : w ≠ u := by
              intro hEq; subst hEq; rw [huacc y hy] at htb; cases htb
            have hlt : wordRank w < wordRank u := by
              by_contra hge
              have hEq : wordRank u - wordRank w = 0 := by omega
              have h1 := nextWord_iterate_from hle
              rw [hEq, Function.iterate_zero_apply] at h1
              exact hne h1
            have hnext_le : wordRank (nextWord w) ≤ wordRank u := by
              rw [wordRank_nextWord]; omega
            have hnext_diff : wordRank u - wordRank (nextWord w) ≤ d := by
              rw [wordRank_nextWord]; omega
            exact haltsWith_iter_true (hrej htb) (ih (nextWord w) ⟨u, hnext_le, hnext_diff, huW, huacc⟩)
  have hloop_false : ∀ (d : Nat) (w : Word),
      L x = false → 2 ^ (W + 1) - wordRank w ≤ d →
      HaltsWith (.iter (bruteStepProg spec.v))
        (true :: encPair (encPair x (natToUnary W)) w) [false, false] := by
    intro d
    induction d with
    | zero =>
        intro w _ hdiff
        have hgt : W < w.length := by
          by_contra hle
          have hw := (wordRank_window w).2
          have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact haltsWith_iter_true ((hstep w).1 hgt) (haltsWith_iter_false _ _)
    | succ d ih =>
        intro w hLf hdiff
        by_cases hgt : W < w.length
        · exact haltsWith_iter_true ((hstep w).1 hgt) (haltsWith_iter_false _ _)
        · obtain ⟨y, hy, _, hrej⟩ := (hstep w).2 (by omega)
          have htb : toBool y = false := by
            obtain ⟨b, ⟨y', hy', htb'⟩, _, hfb⟩ := hv_halts w
            have heq := haltsWith_det hy hy'
            rw [heq, htb', hfb hLf]
          have hnext_diff : 2 ^ (W + 1) - wordRank (nextWord w) ≤ d := by
            rw [wordRank_nextWord]
            have hw := (wordRank_window w).2
            have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          exact haltsWith_iter_true (hrej htb) (ih (nextWord w) hLf hnext_diff)
  have hW_prog : HaltsWith
      (constMulProg spec.cw (.comp (.cons true toUnaryLenProg) (powUnaryProg spec.kw)))
      x (natToUnary W) := by
    obtain ⟨C, _, hC⟩ := evalWordProg_powUnaryProg spec.kw
    obtain ⟨t, _, hp⟩ := hC (x.length + 1) (C * (x.length + 2) ^ (spec.kw + 2)) (le_refl _)
    have hcons : HaltsWith (.cons true toUnaryLenProg) x (natToUnary (x.length + 1)) := by
      simpa only [natToUnary, List.replicate_succ] using haltsWith_cons true (haltsWith_toUnaryLenProg x)
    exact haltsWith_constMulProg (haltsWith_comp hcons (haltsWith_of_eval hp))
  have hinit : HaltsWith
      (.cons true (mkPairProg (mkPairProg .id
        (constMulProg spec.cw (.comp (.cons true toUnaryLenProg) (powUnaryProg spec.kw)))) (.const [])))
      x (true :: encPair (encPair x (natToUnary W)) []) :=
    haltsWith_cons true (haltsWith_mkPair (haltsWith_mkPair (haltsWith_id x) hW_prog)
      (haltsWith_const [] x))
  unfold bruteDecideProg
  cases hLx : L x with
  | true =>
      obtain ⟨w0, hw0W, y0, s0, hs0, htb0⟩ := spec.complete x hLx
      have hl := hloop (wordRank w0) [] ⟨w0, Nat.zero_le _, by simp [wordRank], hw0W, fun y hy => by
        have := haltsWith_det hy (haltsWith_of_eval hs0)
        rw [this, htb0]⟩
      simpa only [List.tail_cons] using haltsWith_comp hinit (haltsWith_tail hl)
  | false =>
      have hl := hloop_false (2 ^ (W + 1)) [] hLx (by simp [wordRank])
      simpa only [List.tail_cons] using haltsWith_comp hinit (haltsWith_tail hl)

/-- Step program for Phase `r = 0` (EVEN diagonalization): on `true :: encPair (natToUnary e) z`,
simulates `decodeProg e` on `false :: z` for `(|z| + 2)^e` steps and compares with
`bruteDecideProg v cw kw z`, halting with `false :: z` on timeout or disagreement. -/
def evenDiagStepProg (v : WordProg) (cw kw : Nat) : WordProg :=
  .comp (mkPairProg .id
      (.sim (.pairL (.tail .id))
        (.cons false (.pairR (.tail .id)))
        (.comp (mkPairProg (.cons true (.cons true (.comp (.pairR (.tail .id)) toUnaryLenProg)))
          (.pairL (.tail .id))) powDynamicUnaryProg)))
    (.branch (.pairR .id)
      (.cons false (.pairR (.tail (.pairL .id))))
      (.cons false (.pairR (.tail (.pairL .id))))
      (.branch (.comp (.pairR (.tail (.pairL .id))) (bruteDecideProg v cw kw))
        (.branch (.pairR (.tail (.pairR .id)))
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg)))
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg)))
          (.cons false (.pairR (.tail (.pairL .id)))))
        (.branch (.pairR (.tail (.pairR .id)))
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg)))
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg)))
          (.cons false (.pairR (.tail (.pairL .id)))))
        (.branch (.pairR (.tail (.pairR .id)))
          (.cons false (.pairR (.tail (.pairL .id))))
          (.cons false (.pairR (.tail (.pairL .id))))
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg))))))

/-- Step program for Phase `r = 1` (ODD-WAIT): on `true :: encPair (natToUnary used) u`,
stops when `|u| ≥ used`, and otherwise executes `bruteDecideProg v cw kw u` and advances to
`nextWord u`. -/
def oddWaitStepProg (v : WordProg) (cw kw : Nat) : WordProg :=
  .branch (.comp (mkPairProg (.comp (.pairR (.tail .id)) toUnaryLenProg) (.pairL (.tail .id)))
      ltUnaryProg)
    (.const [false])
    (.const [false])
    (.branch (.comp (.pairR (.tail .id)) (bruteDecideProg v cw kw))
      (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
      (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
      (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg))))

/-- Three-phase delayed diagonalizer `WordProg` taking `encPair (natToUnary s) (natToUnary used)`
and outputting `[]`, with exact step costs encoding EVEN diagonalization (`s % 3 = 0`), ODD
brute-force waiting (`s % 3 = 1`), and ODD degree-`k` gap separation (`s % 3 = 2`). -/
def ly90PhaseProg (v : WordProg) (cw kw k : Nat) : WordProg :=
  .comp (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id))
    (.branch (.pairR (.pairL .id))
      (.comp (.unaryLen (.comp (.cons true
          (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR .id) toFalseUnaryProg)))
        (.iter (evenDiagStepProg v cw kw)))) (.const []))
      (.comp (.unaryLen (.comp (.cons true
          (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR .id) toFalseUnaryProg)))
        (.iter (evenDiagStepProg v cw kw)))) (.const []))
      (.branch (.tail (.pairR (.pairL .id)))
        (.comp (.comp (.cons true (mkPairProg (.pairR .id) (.const [])))
          (.iter (oddWaitStepProg v cw kw))) (.const []))
        (.comp (.comp (.cons true (mkPairProg (.pairR .id) (.const [])))
          (.iter (oddWaitStepProg v cw kw))) (.const []))
        (.comp (.unaryLen (.append (.comp (.cons true (.pairR .id)) (powUnaryProg k))
          (.append (.pairR .id) (.const (natToUnary (k + 10)))))) (.const []))))

/-- Disagreement predicate for EVEN phase `e` on word `z`: `decodeProg e` fails to decide `L z`
on `false :: z` within `(|z| + 2)^e` steps. -/
def EvenDisagrees (L : Word → Bool) (e : Nat) (z : Word) : Prop :=
  ¬ ∃ out t, evalWordProg ((z.length + 2) ^ e) (decodeProg e) (false :: z) = some (out, t) ∧
    toBool out = L z

private theorem haltsWith_evenDiagStep {L : Word → Bool} (spec : NPVerifSpec L)
    (e : Nat) (z : Word) :
    open Classical in
    HaltsWith (evenDiagStepProg spec.v spec.cw spec.kw)
      (true :: encPair (natToUnary e) z)
      (if EvenDisagrees L e z then false :: z
       else true :: encPair (natToUnary e) (nextWord z)) := by
  classical
  set inp := true :: encPair (natToUnary e) z
  have htl := haltsWith_tail (haltsWith_id inp)
  have he : HaltsWith (.pairL (.tail .id)) inp (natToUnary e) := by
    simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
  have hz : HaltsWith (.pairR (.tail .id)) inp z := by
    simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
  have hfz := haltsWith_cons false hz
  have hz2 : HaltsWith (.cons true (.cons true (.comp (.pairR (.tail .id)) toUnaryLenProg)))
      inp (natToUnary (z.length + 2)) := by
    simpa only [natToUnary, List.replicate_succ] using
      haltsWith_cons true (haltsWith_cons true (haltsWith_comp hz (haltsWith_toUnaryLenProg z)))
  have hbud : HaltsWith
      (.comp (mkPairProg (.cons true (.cons true (.comp (.pairR (.tail .id)) toUnaryLenProg)))
        (.pairL (.tail .id))) powDynamicUnaryProg) inp (natToUnary ((z.length + 2) ^ e)) :=
    haltsWith_comp (haltsWith_mkPair hz2 he) (haltsWith_powDynamicUnaryProg (z.length + 2) e)
  have hcode_len : (natToUnary e).length = e := natToUnary_length e
  have hbud_len : (natToUnary ((z.length + 2) ^ e)).length = (z.length + 2) ^ e := natToUnary_length _
  cases hsim : evalWordProg ((z.length + 2) ^ e) (decodeProg e) (false :: z) with
  | none =>
      have hdis : EvenDisagrees L e z := by
        rintro ⟨out, t, h1, _⟩; rw [hsim] at h1; cases h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hdis)]
      have hsim_h : HaltsWith
          (.sim (.pairL (.tail .id)) (.cons false (.pairR (.tail .id)))
            (.comp (mkPairProg (.cons true (.cons true (.comp (.pairR (.tail .id)) toUnaryLenProg)))
              (.pairL (.tail .id))) powDynamicUnaryProg)) inp [false] :=
        haltsWith_sim_none he hfz hbud (by simpa only [hcode_len, hbud_len] using hsim)
      set s2 := encPair inp [false]
      have hpL : HaltsWith (.pairL .id) s2 inp := by
        simpa only [s2, pairLeft_encPair] using haltsWith_pairL (haltsWith_id s2)
      have hpR : HaltsWith (.pairR .id) s2 [false] := by
        simpa only [s2, pairRight_encPair] using haltsWith_pairR (haltsWith_id s2)
      have hz2' : HaltsWith (.pairR (.tail (.pairL .id))) s2 z := by
        simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR (haltsWith_tail hpL)
      unfold evenDiagStepProg
      exact haltsWith_comp (haltsWith_mkPair (haltsWith_id inp) hsim_h)
        (haltsWith_branch_false hpR (haltsWith_cons false hz2'))
  | some r =>
      rcases r with ⟨out, ts⟩
      have hsim_h : HaltsWith
          (.sim (.pairL (.tail .id)) (.cons false (.pairR (.tail .id)))
            (.comp (mkPairProg (.cons true (.cons true (.comp (.pairR (.tail .id)) toUnaryLenProg)))
              (.pairL (.tail .id))) powDynamicUnaryProg))
          inp (true :: encPair (unary ts) out) :=
        haltsWith_sim_some he hfz hbud (by simpa only [hcode_len, hbud_len] using hsim)
      set s2 := encPair inp (true :: encPair (unary ts) out)
      have hpL : HaltsWith (.pairL .id) s2 inp := by
        simpa only [s2, pairLeft_encPair] using haltsWith_pairL (haltsWith_id s2)
      have hpR : HaltsWith (.pairR .id) s2 (true :: encPair (unary ts) out) := by
        simpa only [s2, pairRight_encPair] using haltsWith_pairR (haltsWith_id s2)
      have he2 : HaltsWith (.pairL (.tail (.pairL .id))) s2 (natToUnary e) := by
        simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL (haltsWith_tail hpL)
      have hz2' : HaltsWith (.pairR (.tail (.pairL .id))) s2 z := by
        simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR (haltsWith_tail hpL)
      have hout : HaltsWith (.pairR (.tail (.pairR .id))) s2 out := by
        simpa only [List.tail_cons, pairRight_encPair] using haltsWith_pairR (haltsWith_tail hpR)
      have hbL : HaltsWith (.comp (.pairR (.tail (.pairL .id))) (bruteDecideProg spec.v spec.cw spec.kw))
          s2 [L z] := haltsWith_comp hz2' (haltsWith_bruteDecideProg spec z)
      have hnext : HaltsWith
          (.cons true (mkPairProg (.pairL (.tail (.pairL .id)))
            (.comp (.pairR (.tail (.pairL .id))) nextWordProg)))
          s2 (true :: encPair (natToUnary e) (nextWord z)) :=
        haltsWith_cons true (haltsWith_mkPair he2 (haltsWith_comp hz2' (haltsWith_nextWordProg z)))
      have hstop : HaltsWith (.cons false (.pairR (.tail (.pairL .id)))) s2 (false :: z) :=
        haltsWith_cons false hz2'
      have hiff : EvenDisagrees L e z ↔ toBool out ≠ L z := by
        constructor
        · intro hdis heq; exact hdis ⟨out, ts, hsim, heq⟩
        · intro hne ⟨out', ts', h1, heq⟩
          rw [hsim] at h1; cases h1; exact hne heq
      unfold evenDiagStepProg
      apply haltsWith_comp (haltsWith_mkPair (haltsWith_id inp) hsim_h)
      apply haltsWith_branch_true hpR
      cases hLz : L z with
      | false =>
          rw [hLz] at hbL
          apply haltsWith_branch_false hbL
          cases hout_c : out with
          | nil =>
              have hnd : ¬ EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)]
              rw [hout_c] at hout; exact haltsWith_branch_nil hout hnext
          | cons b bs =>
              cases b with
              | false =>
                  have hnd : ¬ EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)]
                  rw [hout_c] at hout; exact haltsWith_branch_false hout hnext
              | true =>
                  have hd : EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
                  rw [hout_c] at hout; exact haltsWith_branch_true hout hstop
      | true =>
          rw [hLz] at hbL
          apply haltsWith_branch_true hbL
          cases hout_c : out with
          | nil =>
              have hd : EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
              rw [hout_c] at hout; exact haltsWith_branch_nil hout hstop
          | cons b bs =>
              cases b with
              | false =>
                  have hd : EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
                  rw [hout_c] at hout; exact haltsWith_branch_false hout hstop
              | true =>
                  have hnd : ¬ EvenDisagrees L e z := by rw [hiff, hout_c, hLz]; simp [toBool]
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)]
                  rw [hout_c] at hout; exact haltsWith_branch_true hout hnext

private theorem haltsWith_evenDiagLoop {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (e used : Nat) :
    ∃ z₀ : Word, used ≤ z₀.length ∧ EvenDisagrees L e z₀ ∧
      HaltsWith (.iter (evenDiagStepProg spec.v spec.cw spec.kw))
        (true :: encPair (natToUnary e) (List.replicate used false)) (false :: z₀) := by
  have hex : ∃ zw : Word, used ≤ zw.length ∧ EvenDisagrees L e zw := by
    by_contra hall
    push Not at hall
    have hP : InP L := inP_of_agree_ge (p := decodeProg e) (c := 1) (d := e) (N := used) (fun z hz => by
      have hnot := hall z hz
      unfold EvenDisagrees at hnot
      push Not at hnot
      simpa only [Nat.one_mul] using hnot)
    exact hL_notP hP
  obtain ⟨zw, hzw_len, hzw_dis⟩ := hex
  have hwalk : ∀ (d : Nat) (cur : Word),
      used ≤ cur.length → wordRank cur ≤ wordRank zw → wordRank zw - wordRank cur ≤ d →
      ∃ z₀ : Word, used ≤ z₀.length ∧ EvenDisagrees L e z₀ ∧
        HaltsWith (.iter (evenDiagStepProg spec.v spec.cw spec.kw))
          (true :: encPair (natToUnary e) cur) (false :: z₀) := by
    intro d
    induction d with
    | zero =>
        intro cur hclen hrank hdiff
        have hEq : cur = zw := by
          have h0 : wordRank zw - wordRank cur = 0 := by omega
          have h1 := nextWord_iterate_from hrank
          rw [h0, Function.iterate_zero_apply] at h1
          exact h1
        subst hEq
        have hs := haltsWith_evenDiagStep spec e cur
        rw [ite_eq_left_of_eq_true _ _ (eq_true hzw_dis)] at hs
        exact ⟨cur, hclen, hzw_dis, haltsWith_iter_true hs (haltsWith_iter_false _ _)⟩
    | succ d ih =>
        intro cur hclen hrank hdiff
        by_cases hdis : EvenDisagrees L e cur
        · have hs := haltsWith_evenDiagStep spec e cur
          rw [ite_eq_left_of_eq_true _ _ (eq_true hdis)] at hs
          exact ⟨cur, hclen, hdis, haltsWith_iter_true hs (haltsWith_iter_false _ _)⟩
        · have hs := haltsWith_evenDiagStep spec e cur
          rw [ite_eq_right_of_eq_false _ _ (eq_false hdis)] at hs
          have hne : cur ≠ zw := fun hEq => hdis (hEq ▸ hzw_dis)
          have hlt : wordRank cur < wordRank zw := by
            by_contra hge
            have h0 : wordRank zw - wordRank cur = 0 := by omega
            have h1 := nextWord_iterate_from hrank
            rw [h0, Function.iterate_zero_apply] at h1
            exact hne h1
          have hnext_len : used ≤ (nextWord cur).length :=
            le_trans hclen (nextWord_length_bounds cur).1
          have hnext_rank : wordRank (nextWord cur) ≤ wordRank zw := by
            rw [wordRank_nextWord]; omega
          have hnext_diff : wordRank zw - wordRank (nextWord cur) ≤ d := by
            rw [wordRank_nextWord]; omega
          obtain ⟨z₀, hz₀len, hz₀dis, hl⟩ := ih (nextWord cur) hnext_len hnext_rank hnext_diff
          exact ⟨z₀, hz₀len, hz₀dis, haltsWith_iter_true hs hl⟩
  exact hwalk (wordRank zw - wordRank (List.replicate used false)) (List.replicate used false)
    (by simp) (wordRank_replicate_false_le hzw_len) (le_refl _)

private theorem haltsWith_oddWaitLoop {L : Word → Bool} (spec : NPVerifSpec L) (used : Nat) :
    HaltsWith (.iter (oddWaitStepProg spec.v spec.cw spec.kw))
      (true :: encPair (natToUnary used) []) [false] := by
  have hwalk : ∀ (d : Nat) (u : Word),
      2 ^ used - wordRank u ≤ d →
      HaltsWith (.iter (oddWaitStepProg spec.v spec.cw spec.kw))
        (true :: encPair (natToUnary used) u) [false] := by
    intro d
    induction d with
    | zero =>
        intro u hdiff
        have hge : ¬ u.length < used := by
          intro hlt
          have hu := (wordRank_window u).2
          have hpow : 2 ^ (u.length + 1) ≤ 2 ^ used := Nat.pow_le_pow_right (by decide) hlt
          omega
        set inp := true :: encPair (natToUnary used) u
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (natToUnary used) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp u := by
          simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
        have hlt := haltsWith_comp (haltsWith_mkPair (haltsWith_comp hpR (haltsWith_toUnaryLenProg u)) hpL)
          (haltsWith_ltUnaryProg u.length used)
        rw [decide_eq_false hge] at hlt
        have hstep : HaltsWith (oddWaitStepProg spec.v spec.cw spec.kw) inp [false] := by
          unfold oddWaitStepProg
          exact haltsWith_branch_false hlt (haltsWith_const [false] inp)
        exact haltsWith_iter_true hstep (haltsWith_iter_false _ _)
    | succ d ih =>
        intro u hdiff
        set inp := true :: encPair (natToUnary used) u
        have htl := haltsWith_tail (haltsWith_id inp)
        have hpL : HaltsWith (.pairL (.tail .id)) inp (natToUnary used) := by
          simpa only [inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) inp u := by
          simpa only [inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
        have hlt := haltsWith_comp (haltsWith_mkPair (haltsWith_comp hpR (haltsWith_toUnaryLenProg u)) hpL)
          (haltsWith_ltUnaryProg u.length used)
        by_cases hu : u.length < used
        · rw [decide_eq_true hu] at hlt
          have hb := haltsWith_comp hpR (haltsWith_bruteDecideProg spec u)
          have hnext : HaltsWith
              (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
              inp (true :: encPair (natToUnary used) (nextWord u)) :=
            haltsWith_cons true (haltsWith_mkPair hpL (haltsWith_comp hpR (haltsWith_nextWordProg u)))
          have hstep : HaltsWith (oddWaitStepProg spec.v spec.cw spec.kw) inp
              (true :: encPair (natToUnary used) (nextWord u)) := by
            unfold oddWaitStepProg
            apply haltsWith_branch_true hlt
            cases hLu : L u with
            | false => rw [hLu] at hb; exact haltsWith_branch_false hb hnext
            | true => rw [hLu] at hb; exact haltsWith_branch_true hb hnext
          have hnext_diff : 2 ^ used - wordRank (nextWord u) ≤ d := by
            rw [wordRank_nextWord]
            have h1 := (wordRank_window u).2
            have hpow : 2 ^ (u.length + 1) ≤ 2 ^ used := Nat.pow_le_pow_right (by decide) hu
            omega
          exact haltsWith_iter_true hstep (ih (nextWord u) hnext_diff)
        · rw [decide_eq_false hu] at hlt
          have hstep : HaltsWith (oddWaitStepProg spec.v spec.cw spec.kw) inp [false] := by
            unfold oddWaitStepProg
            exact haltsWith_branch_false hlt (haltsWith_const [false] inp)
          exact haltsWith_iter_true hstep (haltsWith_iter_false _ _)
  exact hwalk (2 ^ used) [] (by simp [wordRank])

/-- Totality of `ly90PhaseProg`: halts with output `[]` for every `(s, used)` whenever `L ∉ InP`. -/
theorem haltsWith_ly90PhaseProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k s used : Nat) :
    HaltsWith (ly90PhaseProg spec.v spec.cw spec.kw k) (encPair (natToUnary s) (natToUnary used)) [] := by
  set inp := encPair (natToUnary s) (natToUnary used)
  have hpL : HaltsWith (.pairL .id) inp (natToUnary s) := by
    simpa only [inp, pairLeft_encPair] using haltsWith_pairL (haltsWith_id inp)
  have hpR : HaltsWith (.pairR .id) inp (natToUnary used) := by
    simpa only [inp, pairRight_encPair] using haltsWith_pairR (haltsWith_id inp)
  obtain ⟨tdm, _, hdm⟩ := evalWordProg_divMod3Prog s (le_refl _)
  have hpre : HaltsWith (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)) inp
      (encPair (encPair (natToUnary (s / 3)) (natToUnary (s % 3))) (natToUnary used)) :=
    haltsWith_mkPair (haltsWith_comp hpL (haltsWith_of_eval hdm)) hpR
  set st := encPair (encPair (natToUnary (s / 3)) (natToUnary (s % 3))) (natToUnary used)
  have hstL : HaltsWith (.pairL .id) st (encPair (natToUnary (s / 3)) (natToUnary (s % 3))) := by
    simpa only [st, pairLeft_encPair] using haltsWith_pairL (haltsWith_id st)
  have hstR : HaltsWith (.pairR .id) st (natToUnary used) := by
    simpa only [st, pairRight_encPair] using haltsWith_pairR (haltsWith_id st)
  have he : HaltsWith (.pairL (.pairL .id)) st (natToUnary (s / 3)) := by
    simpa only [pairLeft_encPair] using haltsWith_pairL hstL
  have hr : HaltsWith (.pairR (.pairL .id)) st (natToUnary (s % 3)) := by
    simpa only [pairRight_encPair] using haltsWith_pairR hstL
  unfold ly90PhaseProg
  apply haltsWith_comp hpre
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rw [h0] at hr
    have hr0 : HaltsWith (.pairR (.pairL .id)) st [] := by
      simpa only [natToUnary, List.replicate_zero] using hr
    obtain ⟨z₀, _, _, hloop⟩ := haltsWith_evenDiagLoop spec hL_notP (s / 3) used
    have hinit : HaltsWith
        (.cons true (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR .id) toFalseUnaryProg))) st
        (true :: encPair (natToUnary (s / 3)) (List.replicate used false)) :=
      haltsWith_cons true (haltsWith_mkPair he (haltsWith_comp hstR (haltsWith_toFalseUnaryProg used)))
    exact haltsWith_branch_nil hr0
      (haltsWith_comp (haltsWith_unaryLen (haltsWith_comp hinit hloop)) (haltsWith_const [] _))
  · rw [h1] at hr
    have hr1 : HaltsWith (.pairR (.pairL .id)) st [true] := by
      simpa only [natToUnary, List.replicate_one] using hr
    have htr : HaltsWith (.tail (.pairR (.pairL .id))) st [] := by
      simpa only [List.tail_cons] using haltsWith_tail hr1
    have hinit : HaltsWith (.cons true (mkPairProg (.pairR .id) (.const []))) st
        (true :: encPair (natToUnary used) []) :=
      haltsWith_cons true (haltsWith_mkPair hstR (haltsWith_const [] st))
    exact haltsWith_branch_true hr1
      (haltsWith_branch_nil htr
        (haltsWith_comp (haltsWith_comp hinit (haltsWith_oddWaitLoop spec used)) (haltsWith_const [] _)))
  · rw [h2] at hr
    have hr2 : HaltsWith (.pairR (.pairL .id)) st [true, true] := by
      simpa only [natToUnary, List.replicate_succ, List.replicate_zero] using hr
    have htr : HaltsWith (.tail (.pairR (.pairL .id))) st [true] := by
      simpa only [List.tail_cons] using haltsWith_tail hr2
    obtain ⟨Cp, _, hCp⟩ := evalWordProg_powUnaryProg k
    obtain ⟨tp, _, hpow⟩ := hCp (used + 1) (Cp * (used + 2) ^ (k + 2)) (le_refl _)
    have hcons : HaltsWith (.cons true (.pairR .id)) st (natToUnary (used + 1)) := by
      simpa only [natToUnary, List.replicate_succ] using haltsWith_cons true hstR
    have hgap := haltsWith_append (haltsWith_comp hcons (haltsWith_of_eval hpow))
      (haltsWith_append hstR (haltsWith_const (natToUnary (k + 10)) st))
    exact haltsWith_branch_true hr2
      (haltsWith_branch_true htr (haltsWith_comp (haltsWith_unaryLen hgap) (haltsWith_const [] _)))

/-- Minimum fuel budget required for `ly90PhaseProg` to halt on `(s, used)`. -/
noncomputable def phaseMinFuel {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k s used : Nat) : Nat :=
  open Classical in
  Nat.find (show ∃ F, ∃ t, evalWordProg F (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) = some ([], t) from
    let ⟨F, t, h⟩ := haltsWith_ly90PhaseProg spec hL_notP k s used; ⟨F, t, h⟩)

/-- At exact fuel `phaseMinFuel`, `ly90PhaseProg` halts with output `[]`. -/
theorem phaseMinFuel_spec {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k s used : Nat) :
    ∃ t, evalWordProg (phaseMinFuel spec hL_notP k s used)
      (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) = some ([], t) := by
  classical
  exact Nat.find_spec (show ∃ F, ∃ t, evalWordProg F (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) = some ([], t) from
    let ⟨F, t, h⟩ := haltsWith_ly90PhaseProg spec hL_notP k s used; ⟨F, t, h⟩)

/-- Below `phaseMinFuel`, `ly90PhaseProg` times out (`none`). -/
theorem phaseMinFuel_min {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k s used F : Nat)
    (hlt : F < phaseMinFuel spec hL_notP k s used) :
    evalWordProg F (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) = none := by
  classical
  have hnot := Nat.find_min (show ∃ F', ∃ t, evalWordProg F' (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) = some ([], t) from
    let ⟨F', t, h⟩ := haltsWith_ly90PhaseProg spec hL_notP k s used; ⟨F', t, h⟩) hlt
  cases h : evalWordProg F (ly90PhaseProg spec.v spec.cw spec.kw k)
      (encPair (natToUnary s) (natToUnary used)) with
  | none => rfl
  | some r =>
      have hy : r.1 = [] := haltsWith_det (haltsWith_of_eval h)
        (haltsWith_ly90PhaseProg spec hL_notP k s used)
      rw [← hy] at hnot
      exact absurd ⟨r.2, h⟩ hnot

/-- Cumulative starting length `phaseStart s` of phase `s` (`phaseStart 0 = 0`,
`phaseStart (s + 1) = phaseStart s + phaseMinFuel s (phaseStart s) + 1`). -/
noncomputable def phaseStart {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 =>
      let u := phaseStart spec hL_notP k s
      u + phaseMinFuel spec hL_notP k s u + 1

/-- Strict monotonicity of `phaseStart`. -/
theorem phaseStart_strictMono {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : StrictMono (phaseStart spec hL_notP k) :=
  strictMono_nat_of_lt_succ fun s => by simp only [phaseStart]; omega

/-- `s ≤ phaseStart s` for every stage `s`. -/
theorem le_phaseStart {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k s : Nat) : s ≤ phaseStart spec hL_notP k s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => simp only [phaseStart]; omega

/-- Unique stage `s` containing length `n`, returning `(s, n - phaseStart s)` with
`phaseStart s ≤ n < phaseStart (s + 1)`. -/
noncomputable def phaseOf {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k n : Nat) : Nat × Nat :=
  open Classical in
  let s := Nat.find (show ∃ s, n < phaseStart spec hL_notP k (s + 1) from
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_phaseStart spec hL_notP k (n + 1))⟩)
  (s, n - phaseStart spec hL_notP k s)

/-- Exact interval characterization of `phaseOf`. -/
theorem phaseOf_spec {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k n : Nat) :
    let res := phaseOf spec hL_notP k n
    phaseStart spec hL_notP k res.1 ≤ n ∧
      n < phaseStart spec hL_notP k (res.1 + 1) ∧
      res.2 = n - phaseStart spec hL_notP k res.1 := by
  classical
  have hex : ∃ s, n < phaseStart spec hL_notP k (s + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_phaseStart spec hL_notP k (n + 1))⟩
  dsimp only [phaseOf]
  set s := Nat.find hex
  have hlt : n < phaseStart spec hL_notP k (s + 1) := Nat.find_spec hex
  have hle : phaseStart spec hL_notP k s ≤ n := by
    cases hs : s with
    | zero => exact Nat.zero_le _
    | succ s' =>
        have hnot := Nat.find_min hex (show s' < s by omega)
        omega
  exact ⟨hle, hlt, rfl⟩

/-- Uniqueness of `phaseOf`: if `phaseStart s ≤ n < phaseStart (s + 1)` then
`phaseOf n = (s, n - phaseStart s)`. -/
theorem phaseOf_eq_of_bounds {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k n s : Nat)
    (hle : phaseStart spec hL_notP k s ≤ n)
    (hlt : n < phaseStart spec hL_notP k (s + 1)) :
    phaseOf spec hL_notP k n = (s, n - phaseStart spec hL_notP k s) := by
  obtain ⟨hle', hlt', hrem⟩ := phaseOf_spec spec hL_notP k n
  have hs_eq : (phaseOf spec hL_notP k n).1 = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have := (phaseStart_strictMono spec hL_notP k).monotone (show (phaseOf spec hL_notP k n).1 + 1 ≤ s by omega)
      omega
    · have := (phaseStart_strictMono spec hL_notP k).monotone (show s + 1 ≤ (phaseOf spec hL_notP k n).1 by omega)
      omega
  ext
  · exact hs_eq
  · rw [hrem, hs_eq]

/-- EVEN phase guarantee: for every `e`, there exists a word `z₀` in `[phaseStart (3*e),
phaseStart (3*e + 1))` on which `decodeProg e` disagrees with `L` within `(|z₀| + 2)^e` steps. -/
theorem evenPhase_disagreement_witness {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k e : Nat) :
    ∃ z₀ : Word,
      phaseStart spec hL_notP k (3 * e) ≤ z₀.length ∧
      z₀.length < phaseStart spec hL_notP k (3 * e + 1) ∧
      EvenDisagrees L e z₀ := by
  set a := phaseStart spec hL_notP k (3 * e)
  set F := phaseMinFuel spec hL_notP k (3 * e) a
  obtain ⟨t, ht⟩ := phaseMinFuel_spec spec hL_notP k (3 * e) a
  obtain ⟨z₀, hz₀_ge, hz₀_dis, hloop⟩ := haltsWith_evenDiagLoop spec hL_notP e a
  set inp := encPair (natToUnary (3 * e)) (natToUnary a)
  have hdiv : (3 * e) / 3 = e := by omega
  have hmod : (3 * e) % 3 = 0 := by omega
  obtain ⟨tdm, _, hdm⟩ := evalWordProg_divMod3Prog (3 * e) (le_refl _)
  have hpre : HaltsWith (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)) inp
      (encPair (encPair (natToUnary e) []) (natToUnary a)) := by
    have hpL : HaltsWith (.pairL .id) inp (natToUnary (3 * e)) := by
      simpa only [inp, pairLeft_encPair] using haltsWith_pairL (haltsWith_id inp)
    have hpR : HaltsWith (.pairR .id) inp (natToUnary a) := by
      simpa only [inp, pairRight_encPair] using haltsWith_pairR (haltsWith_id inp)
    have hdm' : HaltsWith divMod3Prog (natToUnary (3 * e)) (encPair (natToUnary e) []) := by
      simpa only [hdiv, hmod, natToUnary, List.replicate_zero] using haltsWith_of_eval hdm
    exact haltsWith_mkPair (haltsWith_comp hpL hdm') hpR
  unfold ly90PhaseProg at ht
  obtain ⟨st, s1, s2, h1, h2, hsum⟩ := evalWordProg_comp_inv ht
  have hst_eq : st = encPair (encPair (natToUnary e) []) (natToUnary a) :=
    haltsWith_det (haltsWith_of_eval h1) hpre
  rw [hst_eq] at h2
  have hr0 : HaltsWith (.pairR (.pairL .id)) st [] := by
    rw [hst_eq]
    have hL : HaltsWith (.pairL .id) (encPair (encPair (natToUnary e) []) (natToUnary a))
        (encPair (natToUnary e) []) := by
      simpa only [pairLeft_encPair] using
        haltsWith_pairL (haltsWith_id (encPair (encPair (natToUnary e) []) (natToUnary a)))
    simpa only [pairRight_encPair] using haltsWith_pairR hL
  rw [← hst_eq] at h2
  obtain ⟨sc, sb, _, hbr, hs2⟩ := evalWordProg_branch_nil_inv h2 hr0
  obtain ⟨yu, su1, su2, hu1, _, hsb⟩ := evalWordProg_comp_inv hbr
  have hinit : HaltsWith
      (.cons true (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR .id) toFalseUnaryProg))) st
      (true :: encPair (natToUnary e) (List.replicate a false)) := by
    rw [hst_eq]
    have hL : HaltsWith (.pairL .id) (encPair (encPair (natToUnary e) []) (natToUnary a))
        (encPair (natToUnary e) []) := by
      simpa only [pairLeft_encPair] using
        haltsWith_pairL (haltsWith_id (encPair (encPair (natToUnary e) []) (natToUnary a)))
    have hR : HaltsWith (.pairR .id) (encPair (encPair (natToUnary e) []) (natToUnary a))
        (natToUnary a) := by
      simpa only [pairRight_encPair] using
        haltsWith_pairR (haltsWith_id (encPair (encPair (natToUnary e) []) (natToUnary a)))
    have he' : HaltsWith (.pairL (.pairL .id)) (encPair (encPair (natToUnary e) []) (natToUnary a))
        (natToUnary e) := by
      simpa only [pairLeft_encPair] using haltsWith_pairL hL
    exact haltsWith_cons true (haltsWith_mkPair he' (haltsWith_comp hR (haltsWith_toFalseUnaryProg a)))
  have hlen_ge : (false :: z₀).length + 1 ≤ su1 :=
    evalWordProg_unaryLen_steps_ge hu1 (haltsWith_comp hinit hloop)
  have ht_le : t ≤ F := evalWordProg_steps_le ht
  refine ⟨z₀, hz₀_ge, ?_, hz₀_dis⟩
  simp only [phaseStart, List.length_cons] at hlen_ge ⊢
  change z₀.length < a + F + 1
  omega

/-- ODD-WAIT phase guarantee: for every `e` and every word `u` with `|u| < phaseStart (3*e + 1)`,
`bruteDecideProg spec.v spec.cw spec.kw` halts on `u` within `phaseStart (3*e + 2)` steps. -/
theorem oddWaitPhase_brute_halts {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k e : Nat) {u : Word}
    (hu : u.length < phaseStart spec hL_notP k (3 * e + 1)) :
    ∃ t, evalWordProg (phaseStart spec hL_notP k (3 * e + 2))
      (bruteDecideProg spec.v spec.cw spec.kw) u = some ([L u], t) := by
  set b := phaseStart spec hL_notP k (3 * e + 1)
  set F := phaseMinFuel spec hL_notP k (3 * e + 1) b
  obtain ⟨t, ht⟩ := phaseMinFuel_spec spec hL_notP k (3 * e + 1) b
  set inp := encPair (natToUnary (3 * e + 1)) (natToUnary b)
  have hdiv : (3 * e + 1) / 3 = e := by omega
  have hmod : (3 * e + 1) % 3 = 1 := by omega
  obtain ⟨tdm, _, hdm⟩ := evalWordProg_divMod3Prog (3 * e + 1) (le_refl _)
  have hpre : HaltsWith (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)) inp
      (encPair (encPair (natToUnary e) [true]) (natToUnary b)) := by
    have hpL : HaltsWith (.pairL .id) inp (natToUnary (3 * e + 1)) := by
      simpa only [inp, pairLeft_encPair] using haltsWith_pairL (haltsWith_id inp)
    have hpR : HaltsWith (.pairR .id) inp (natToUnary b) := by
      simpa only [inp, pairRight_encPair] using haltsWith_pairR (haltsWith_id inp)
    have hdm' : HaltsWith divMod3Prog (natToUnary (3 * e + 1)) (encPair (natToUnary e) [true]) := by
      simpa only [hdiv, hmod, natToUnary, List.replicate_one] using haltsWith_of_eval hdm
    exact haltsWith_mkPair (haltsWith_comp hpL hdm') hpR
  unfold ly90PhaseProg at ht
  obtain ⟨st, s1, s2, h1, h2, _⟩ := evalWordProg_comp_inv ht
  have hst_eq : st = encPair (encPair (natToUnary e) [true]) (natToUnary b) :=
    haltsWith_det (haltsWith_of_eval h1) hpre
  have hr1 : HaltsWith (.pairR (.pairL .id)) st [true] := by
    rw [hst_eq]
    have hL : HaltsWith (.pairL .id) (encPair (encPair (natToUnary e) [true]) (natToUnary b))
        (encPair (natToUnary e) [true]) := by
      simpa only [pairLeft_encPair] using
        haltsWith_pairL (haltsWith_id (encPair (encPair (natToUnary e) [true]) (natToUnary b)))
    simpa only [pairRight_encPair] using haltsWith_pairR hL
  have htr : HaltsWith (.tail (.pairR (.pairL .id))) st [] := by
    simpa only [List.tail_cons] using haltsWith_tail hr1
  obtain ⟨sc1, sb1, _, hbr1, _⟩ := evalWordProg_branch_true_inv h2 hr1
  obtain ⟨sc2, sb2, _, hbr2, _⟩ := evalWordProg_branch_nil_inv hbr1 htr
  obtain ⟨_, su1, _, hcomp, _, _⟩ := evalWordProg_comp_inv hbr2
  obtain ⟨initW, si1, si2, hi1, hi2, _⟩ := evalWordProg_comp_inv hcomp
  have hinit_eq : initW = true :: encPair (natToUnary b) [] := by
    have hR : HaltsWith (.pairR .id) st (natToUnary b) := by
      rw [hst_eq]
      simpa only [pairRight_encPair] using
        haltsWith_pairR (haltsWith_id (encPair (encPair (natToUnary e) [true]) (natToUnary b)))
    exact haltsWith_det (haltsWith_of_eval hi1)
      (haltsWith_cons true (haltsWith_mkPair hR (haltsWith_const [] st)))
  rw [hinit_eq] at hi2
  have hloop_inv : ∀ (d : Nat) (cur : Word) (M : Nat) (z : Word) (sl : Nat),
      wordRank cur ≤ wordRank u → wordRank u - wordRank cur ≤ d →
      evalWordProg M (.iter (oddWaitStepProg spec.v spec.cw spec.kw))
        (true :: encPair (natToUnary b) cur) = some (z, sl) →
      ∃ t', evalWordProg M (bruteDecideProg spec.v spec.cw spec.kw) u = some ([L u], t') := by
    intro d
    induction d with
    | zero =>
        intro cur M z sl hrank hdiff hev
        have hEq : cur = u := by
          have h0 : wordRank u - wordRank cur = 0 := by omega
          have h1 := nextWord_iterate_from hrank
          rw [h0, Function.iterate_zero_apply] at h1
          exact h1
        subst hEq
        obtain ⟨_, _, s1', _, hstep, _, _⟩ := evalWordProg_iter_true_inv hev
        set s_inp := true :: encPair (natToUnary b) cur
        have htl := haltsWith_tail (haltsWith_id s_inp)
        have hpL : HaltsWith (.pairL (.tail .id)) s_inp (natToUnary b) := by
          simpa only [s_inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
        have hpR : HaltsWith (.pairR (.tail .id)) s_inp cur := by
          simpa only [s_inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
        have hlt_h := haltsWith_comp
          (haltsWith_mkPair (haltsWith_comp hpR (haltsWith_toUnaryLenProg cur)) hpL)
          (haltsWith_ltUnaryProg cur.length b)
        rw [decide_eq_true hu] at hlt_h
        unfold oddWaitStepProg at hstep
        obtain ⟨sc', sb', _, hbr', _⟩ := evalWordProg_branch_true_inv hstep hlt_h
        obtain ⟨yb, tb, hcb⟩ := evalWordProg_branch_cond_inv hbr'
        obtain ⟨yu', su', t', hu', hbr_ev, _⟩ := evalWordProg_comp_inv hcb
        have hyu' : yu' = cur := haltsWith_det (haltsWith_of_eval hu') hpR
        rw [hyu'] at hbr_ev
        have hyb : yb = [L cur] := haltsWith_det (haltsWith_of_eval hbr_ev)
          (haltsWith_bruteDecideProg spec cur)
        rw [hyb] at hbr_ev
        exact ⟨t', evalWordProg_mono (by omega) _ cur hbr_ev⟩
    | succ d ih =>
        intro cur M z sl hrank hdiff hev
        by_cases hEq : cur = u
        · subst hEq
          obtain ⟨_, _, s1', _, hstep, _, _⟩ := evalWordProg_iter_true_inv hev
          set s_inp := true :: encPair (natToUnary b) cur
          have htl := haltsWith_tail (haltsWith_id s_inp)
          have hpL : HaltsWith (.pairL (.tail .id)) s_inp (natToUnary b) := by
            simpa only [s_inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
          have hpR : HaltsWith (.pairR (.tail .id)) s_inp cur := by
            simpa only [s_inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
          have hlt_h := haltsWith_comp
            (haltsWith_mkPair (haltsWith_comp hpR (haltsWith_toUnaryLenProg cur)) hpL)
            (haltsWith_ltUnaryProg cur.length b)
          rw [decide_eq_true hu] at hlt_h
          unfold oddWaitStepProg at hstep
          obtain ⟨sc', sb', _, hbr', _⟩ := evalWordProg_branch_true_inv hstep hlt_h
          obtain ⟨yb, tb, hcb⟩ := evalWordProg_branch_cond_inv hbr'
          obtain ⟨yu', su', t', hu', hbr_ev, _⟩ := evalWordProg_comp_inv hcb
          have hyu' : yu' = cur := haltsWith_det (haltsWith_of_eval hu') hpR
          rw [hyu'] at hbr_ev
          have hyb : yb = [L cur] := haltsWith_det (haltsWith_of_eval hbr_ev)
            (haltsWith_bruteDecideProg spec cur)
          rw [hyb] at hbr_ev
          exact ⟨t', evalWordProg_mono (by omega) _ cur hbr_ev⟩
        · have hlt_rank : wordRank cur < wordRank u := by
            by_contra hge
            have h0 : wordRank u - wordRank cur = 0 := by omega
            have h1 := nextWord_iterate_from hrank
            rw [h0, Function.iterate_zero_apply] at h1
            exact hEq h1
          have hcur_lt : cur.length < b :=
            lt_of_le_of_lt (length_le_of_wordRank_le hrank) hu
          obtain ⟨_, nextW, s1', s2', hstep, hrem, _⟩ := evalWordProg_iter_true_inv hev
          set s_inp := true :: encPair (natToUnary b) cur
          have htl := haltsWith_tail (haltsWith_id s_inp)
          have hpL : HaltsWith (.pairL (.tail .id)) s_inp (natToUnary b) := by
            simpa only [s_inp, List.tail_cons, pairLeft_encPair] using haltsWith_pairL htl
          have hpR : HaltsWith (.pairR (.tail .id)) s_inp cur := by
            simpa only [s_inp, List.tail_cons, pairRight_encPair] using haltsWith_pairR htl
          have hlt_h := haltsWith_comp
            (haltsWith_mkPair (haltsWith_comp hpR (haltsWith_toUnaryLenProg cur)) hpL)
            (haltsWith_ltUnaryProg cur.length b)
          rw [decide_eq_true hcur_lt] at hlt_h
          have hb_h := haltsWith_comp hpR (haltsWith_bruteDecideProg spec cur)
          have hnext_h : HaltsWith
              (.cons true (mkPairProg (.pairL (.tail .id)) (.comp (.pairR (.tail .id)) nextWordProg)))
              s_inp (true :: encPair (natToUnary b) (nextWord cur)) :=
            haltsWith_cons true (haltsWith_mkPair hpL (haltsWith_comp hpR (haltsWith_nextWordProg cur)))
          have hstep_h : HaltsWith (oddWaitStepProg spec.v spec.cw spec.kw) s_inp
              (true :: encPair (natToUnary b) (nextWord cur)) := by
            unfold oddWaitStepProg
            apply haltsWith_branch_true hlt_h
            cases hLc : L cur with
            | false => rw [hLc] at hb_h; exact haltsWith_branch_false hb_h hnext_h
            | true => rw [hLc] at hb_h; exact haltsWith_branch_true hb_h hnext_h
          have hnext_eq : nextW = true :: encPair (natToUnary b) (nextWord cur) :=
            haltsWith_det (haltsWith_of_eval hstep) hstep_h
          rw [hnext_eq] at hrem
          have hnext_rank : wordRank (nextWord cur) ≤ wordRank u := by
            rw [wordRank_nextWord]; omega
          have hnext_diff : wordRank u - wordRank (nextWord cur) ≤ d := by
            rw [wordRank_nextWord]; omega
          obtain ⟨t', ht'⟩ := ih (nextWord cur) (M - 1 - s1') z s2' hnext_rank hnext_diff hrem
          exact ⟨t', evalWordProg_mono (by omega) _ u ht'⟩
  obtain ⟨t', ht'⟩ := hloop_inv (wordRank u) [] (F - s1 - sc1 - 1 - sc2 - 1 - si1) _ si2
    (Nat.zero_le _) (by simp [wordRank]) hi2
  refine ⟨t', evalWordProg_mono ?_ _ u ht'⟩
  rw [show 3 * e + 2 = (3 * e + 1) + 1 by omega, phaseStart]
  change F - s1 - sc1 - 1 - sc2 - 1 - si1 ≤ b + F + 1
  omega

/-- ODD-DIAG phase gap guarantee: `phaseStart (3*(e + 1))` exceeds
`phaseStart (3*e + 2) + (phaseStart (3*e + 2) + 1)^k + k + 10`, isolating all `n^k + k`
Karp outputs from the next EVEN phase and the next ODD-DIAG point. -/
theorem oddDiagPhase_gap_ge {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k e : Nat) :
    let n_e := phaseStart spec hL_notP k (3 * e + 2)
    n_e + ((n_e + 1) ^ k + k) + 10 < phaseStart spec hL_notP k (3 * (e + 1)) := by
  intro n_e
  set F := phaseMinFuel spec hL_notP k (3 * e + 2) n_e
  obtain ⟨t, ht⟩ := phaseMinFuel_spec spec hL_notP k (3 * e + 2) n_e
  set inp := encPair (natToUnary (3 * e + 2)) (natToUnary n_e)
  have hdiv : (3 * e + 2) / 3 = e := by omega
  have hmod : (3 * e + 2) % 3 = 2 := by omega
  obtain ⟨tdm, _, hdm⟩ := evalWordProg_divMod3Prog (3 * e + 2) (le_refl _)
  have hpre : HaltsWith (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)) inp
      (encPair (encPair (natToUnary e) [true, true]) (natToUnary n_e)) := by
    have hpL : HaltsWith (.pairL .id) inp (natToUnary (3 * e + 2)) := by
      simpa only [inp, pairLeft_encPair] using haltsWith_pairL (haltsWith_id inp)
    have hpR : HaltsWith (.pairR .id) inp (natToUnary n_e) := by
      simpa only [inp, pairRight_encPair] using haltsWith_pairR (haltsWith_id inp)
    have hdm' : HaltsWith divMod3Prog (natToUnary (3 * e + 2))
        (encPair (natToUnary e) [true, true]) := by
      simpa only [hdiv, hmod, natToUnary, List.replicate_succ, List.replicate_zero] using
        haltsWith_of_eval hdm
    exact haltsWith_mkPair (haltsWith_comp hpL hdm') hpR
  unfold ly90PhaseProg at ht
  obtain ⟨st, s1, s2, h1, h2, hsum⟩ := evalWordProg_comp_inv ht
  have hst_eq : st = encPair (encPair (natToUnary e) [true, true]) (natToUnary n_e) :=
    haltsWith_det (haltsWith_of_eval h1) hpre
  have hr2 : HaltsWith (.pairR (.pairL .id)) st [true, true] := by
    rw [hst_eq]
    have hL : HaltsWith (.pairL .id) (encPair (encPair (natToUnary e) [true, true]) (natToUnary n_e))
        (encPair (natToUnary e) [true, true]) := by
      simpa only [pairLeft_encPair] using
        haltsWith_pairL (haltsWith_id (encPair (encPair (natToUnary e) [true, true]) (natToUnary n_e)))
    simpa only [pairRight_encPair] using haltsWith_pairR hL
  have htr : HaltsWith (.tail (.pairR (.pairL .id))) st [true] := by
    simpa only [List.tail_cons] using haltsWith_tail hr2
  obtain ⟨sc1, sb1, _, hbr1, hs2⟩ := evalWordProg_branch_true_inv h2 hr2
  obtain ⟨sc2, sb2, _, hbr2, hsb1⟩ := evalWordProg_branch_true_inv hbr1 htr
  obtain ⟨yu, su1, su2, hu1, _, hsb2⟩ := evalWordProg_comp_inv hbr2
  obtain ⟨Cp, _, hCp⟩ := evalWordProg_powUnaryProg k
  obtain ⟨tp, _, hpow⟩ := hCp (n_e + 1) (Cp * (n_e + 2) ^ (k + 2)) (le_refl _)
  have hR : HaltsWith (.pairR .id) st (natToUnary n_e) := by
    rw [hst_eq]
    simpa only [pairRight_encPair] using
      haltsWith_pairR (haltsWith_id (encPair (encPair (natToUnary e) [true, true]) (natToUnary n_e)))
  have hcons : HaltsWith (.cons true (.pairR .id)) st (natToUnary (n_e + 1)) := by
    simpa only [natToUnary, List.replicate_succ] using haltsWith_cons true hR
  have hgap := haltsWith_append (haltsWith_comp hcons (haltsWith_of_eval hpow))
    (haltsWith_append hR (haltsWith_const (natToUnary (k + 10)) st))
  have hlen_ge := evalWordProg_unaryLen_steps_ge hu1 hgap
  simp only [List.length_append, natToUnary_length] at hlen_ge
  have ht_le : t ≤ F := evalWordProg_steps_le ht
  rw [show 3 * (e + 1) = (3 * e + 2) + 1 by omega, phaseStart]
  change n_e + ((n_e + 1) ^ k + k) + 10 < n_e + F + 1
  omega

/-- Step program for `ly90PhaseOfProg codeP`: operates on
`true :: encPair (encPair (natToUnary s) (natToUnary used)) (encPair (natToUnary b) (natToUnary rem))`,
halting with `false :: encPair (natToUnary s) (natToUnary b)` when `rem = []`, and otherwise
simulating `decodeProg codeP` on `encPair (natToUnary s) (natToUnary used)` with budget `b` to
either advance `(s + 1, used + b + 1, 0, rem - 1)` or increment `(s, used, b + 1, rem - 1)`. -/
def ly90PhaseOfStepProg (codeP : Nat) : WordProg :=
  .branch (.pairR (.pairR (.tail .id)))
    (.cons false (mkPairProg (.pairL (.pairL (.tail .id))) (.pairL (.pairR (.tail .id)))))
    (.branch (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id))))
      (.cons true (mkPairProg (.pairL (.tail .id))
        (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
      (.cons true (mkPairProg (.pairL (.tail .id))
        (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
      (.cons true (mkPairProg
        (mkPairProg (.cons true (.pairL (.pairL (.tail .id))))
          (.cons true (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id))))))
        (mkPairProg (.const []) (.tail (.pairR (.pairR (.tail .id))))))))
    (.branch (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id))))
      (.cons true (mkPairProg (.pairL (.tail .id))
        (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
      (.cons true (mkPairProg (.pairL (.tail .id))
        (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
      (.cons true (mkPairProg
        (mkPairProg (.cons true (.pairL (.pairL (.tail .id))))
          (.cons true (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id))))))
        (mkPairProg (.const []) (.tail (.pairR (.pairR (.tail .id))))))))

/-- Exact `O(n^2)` phase-lookup `WordProg` computing
`encPair (natToUnary (phaseOf n).1) (natToUnary (phaseOf n).2)` from `natToUnary n`. -/
def ly90PhaseOfProg (codeP : Nat) : WordProg :=
  .comp (.cons true (mkPairProg (mkPairProg (.const []) (.const [])) (mkPairProg (.const []) .id)))
    (.tail (.iter (ly90PhaseOfStepProg codeP)))

private theorem evalWordProg_ly90PhaseOfStep {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (s b rem N M : Nat)
    (hN : phaseStart spec hL_notP k s + b + rem = N)
    (hb : b ≤ phaseMinFuel spec hL_notP k s (phaseStart spec hL_notP k s))
    (hM : codeP + 250 * (N + 2) ≤ M) :
    let used := phaseStart spec hL_notP k s
    ∃ t, t ≤ codeP + 250 * (N + 2) ∧
      evalWordProg M (ly90PhaseOfStepProg codeP)
        (true :: encPair (encPair (natToUnary s) (natToUnary used))
          (encPair (natToUnary b) (natToUnary rem))) =
        some (if rem = 0 then false :: encPair (natToUnary s) (natToUnary b)
          else if b = phaseMinFuel spec hL_notP k s used then
            true :: encPair (encPair (natToUnary (s + 1)) (natToUnary (phaseStart spec hL_notP k (s + 1))))
              (encPair (natToUnary 0) (natToUnary (rem - 1)))
          else
            true :: encPair (encPair (natToUnary s) (natToUnary used))
              (encPair (natToUnary (b + 1)) (natToUnary (rem - 1))), t) := by
  intro used
  have hs_le : s ≤ used := le_phaseStart spec hL_notP k s
  set p1 := encPair (natToUnary s) (natToUnary used)
  set p2 := encPair (natToUnary b) (natToUnary rem)
  set st := encPair p1 p2
  set inp := true :: st
  have hp1_len : p1.length = 2 * s + 1 + used := by simp [p1]
  have hp2_len : p2.length = 2 * b + 1 + rem := by simp [p2]
  have hst_len : st.length = 2 * p1.length + 1 + p2.length := by simp [st]
  have hst_le : st.length ≤ 10 * N + 10 := by omega
  have hp1_le : p1.length ≤ 3 * N + 2 := by omega
  have hp2_le : p2.length ≤ 2 * N + 2 := by omega
  have htl : evalWordProg 2 (.tail .id) inp = some (st, 2) := by
    have h := evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) inp (le_refl 1)) (by omega)
    simpa only [inp, List.tail_cons] using h
  have hpL : evalWordProg (st.length + 3) (.pairL (.tail .id)) inp = some (p1, st.length + 3) := by
    have h := evalWordProg_pairL (F := st.length + 3) htl (by omega)
    rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 3) (.pairR (.tail .id)) inp = some (p2, st.length + 3) := by
    have h := evalWordProg_pairR (F := st.length + 3) htl (by omega)
    rw [show 2 + st.length + 1 = st.length + 3 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hs_ev : evalWordProg (st.length + p1.length + 4) (.pairL (.pairL (.tail .id))) inp =
      some (natToUnary s, st.length + p1.length + 4) := by
    have h := evalWordProg_pairL (F := st.length + p1.length + 4) hpL (by omega)
    rw [show st.length + 3 + p1.length + 1 = st.length + p1.length + 4 by omega] at h
    simpa only [p1, pairLeft_encPair] using h
  have hu_ev : evalWordProg (st.length + p1.length + 4) (.pairR (.pairL (.tail .id))) inp =
      some (natToUnary used, st.length + p1.length + 4) := by
    have h := evalWordProg_pairR (F := st.length + p1.length + 4) hpL (by omega)
    rw [show st.length + 3 + p1.length + 1 = st.length + p1.length + 4 by omega] at h
    simpa only [p1, pairRight_encPair] using h
  have hb_ev : evalWordProg (st.length + p2.length + 4) (.pairL (.pairR (.tail .id))) inp =
      some (natToUnary b, st.length + p2.length + 4) := by
    have h := evalWordProg_pairL (F := st.length + p2.length + 4) hpR (by omega)
    rw [show st.length + 3 + p2.length + 1 = st.length + p2.length + 4 by omega] at h
    simpa only [p2, pairLeft_encPair] using h
  have hrem_ev : evalWordProg (st.length + p2.length + 4) (.pairR (.pairR (.tail .id))) inp =
      some (natToUnary rem, st.length + p2.length + 4) := by
    have h := evalWordProg_pairR (F := st.length + p2.length + 4) hpR (by omega)
    rw [show st.length + 3 + p2.length + 1 = st.length + p2.length + 4 by omega] at h
    simpa only [p2, pairRight_encPair] using h
  cases rem with
  | zero =>
      simp only [↓reduceIte]
      set Fmk := 2 * (st.length + p1.length + 4) + (st.length + p2.length + 4) + 5 * s + b + 5
      obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg hs_ev hb_ev (F := Fmk)
        (by simp only [natToUnary_length, Fmk]; omega)
      have hsm_le : sm ≤ Fmk := evalWordProg_steps_le hmk
      have hc := evalWordProg_cons (F := Fmk + 1) false hmk (by omega)
      have hFmk_le : Fmk ≤ 60 * N + 60 := by dsimp only [Fmk]; omega
      have hrem0 : evalWordProg (st.length + p2.length + 4) (.pairR (.pairR (.tail .id))) inp =
          some ([], st.length + p2.length + 4) := by
        simpa only [natToUnary, List.replicate_zero] using hrem_ev
      refine ⟨(st.length + p2.length + 4) + (sm + 1) + 1, by omega, ?_⟩
      rw [ly90PhaseOfStepProg]
      apply evalWordProg_branch_nil hrem0 hc; omega
  | succ rem' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hrem1 : evalWordProg (st.length + p2.length + 4) (.pairR (.pairR (.tail .id))) inp =
          some (true :: natToUnary rem', st.length + p2.length + 4) := by
        simpa only [natToUnary, List.replicate_succ] using hrem_ev
      have hrem_tl : evalWordProg (st.length + p2.length + 5)
          (.tail (.pairR (.pairR (.tail .id)))) inp =
          some (natToUnary rem', st.length + p2.length + 5) := by
        have h := evalWordProg_tail (F := st.length + p2.length + 5) hrem1 (by omega)
        simpa only [List.tail_cons] using h
      have hcode : evalWordProg (codeP + 1) (.const (natToUnary codeP)) inp =
          some (natToUnary codeP, codeP + 1) := by
        simpa only [natToUnary_length] using
          evalWordProg_const (F := codeP + 1) (natToUnary codeP) inp (by simp)
      by_cases hbeq : b = phaseMinFuel spec hL_notP k s used
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq)]
        obtain ⟨ts, hts⟩ := phaseMinFuel_spec spec hL_notP k s used
        rw [← hbeq] at hts
        have hts_le : ts ≤ b := evalWordProg_steps_le hts
        set Fsim := (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + 2 * b + 10
        have hsim_ev : evalWordProg Fsim
            (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id)))) inp =
            some (true :: encPair (unary ts) [],
              (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + 2 * ts + 0 + 5) := by
          have h := evalWordProg_sim_some (F := Fsim) hcode hpL hb_ev
            (by simpa only [natToUnary_length, hcodeP, p1] using hts)
            (by simp only [natToUnary_length, List.length_nil, Fsim]; omega)
          simpa only [List.length_nil] using h
        have hs1 : evalWordProg (st.length + p1.length + 5)
            (.cons true (.pairL (.pairL (.tail .id)))) inp =
            some (natToUnary (s + 1), st.length + p1.length + 5) := by
          simpa only [natToUnary, List.replicate_succ] using
            evalWordProg_cons (F := st.length + p1.length + 5) true hs_ev (by omega)
        set Fapp := (st.length + p1.length + 4) + (st.length + p2.length + 4) + used + b + 1
        have happ : evalWordProg Fapp
            (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id)))) inp =
            some (natToUnary (used + b), Fapp) := by
          have h := evalWordProg_append (F := Fapp) hu_ev hb_ev (by simp [Fapp]; omega)
          have hrep : natToUnary used ++ natToUnary b = natToUnary (used + b) :=
            (List.replicate_add used b true).symm
          simpa only [natToUnary_length, hrep] using h
        have hu1 : evalWordProg (Fapp + 1)
            (.cons true (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id))))) inp =
            some (natToUnary (phaseStart spec hL_notP k (s + 1)), Fapp + 1) := by
          have h := evalWordProg_cons (F := Fapp + 1) true happ (by omega)
          have hps : phaseStart spec hL_notP k (s + 1) = used + b + 1 := by
            simp only [phaseStart, used, ← hbeq]
          simpa only [hps, natToUnary, List.replicate_succ] using h
        set Fm1 := 2 * (st.length + p1.length + 5) + (Fapp + 1) + 5 * (s + 1) + (used + b + 1) + 5
        obtain ⟨sm1, hsm1, hmk1⟩ := evalWordProg_mkPairProg hs1 hu1 (F := Fm1)
          (by simp only [natToUnary_length, phaseStart, used, ← hbeq, Fm1]; omega)
        have hc0 : evalWordProg 1 (.const []) inp = some ([], 1) :=
          evalWordProg_const [] inp (by simp)
        set Fm2 := 2 * 1 + (st.length + p2.length + 5) + 0 + rem' + 5
        obtain ⟨sm2, hsm2, hmk2⟩ := evalWordProg_mkPairProg hc0 hrem_tl (F := Fm2)
          (by simp only [List.length_nil, natToUnary_length, Fm2]; omega)
        set Fm3 := 2 * Fm1 + Fm2 + 5 * (2 * (s + 1) + 1 + (used + b + 1)) + (1 + rem') + 5
        obtain ⟨sm3, hsm3, hmk3⟩ := evalWordProg_mkPairProg hmk1 hmk2 (F := Fm3)
          (by simp only [encPair_length, natToUnary_length, List.length_nil, phaseStart, used, ← hbeq, Fm3]
              omega)
        have hsm3_le : sm3 ≤ Fm3 := evalWordProg_steps_le hmk3
        have hc_out := evalWordProg_cons (F := Fm3 + 1) true hmk3 (by omega)
        have hFm3_le : Fm3 ≤ 180 * N + 200 := by
          dsimp only [Fm3, Fm2, Fm1, Fapp]; omega
        have hFsim_le : Fsim ≤ codeP + 30 * N + 30 := by
          dsimp only [Fsim]; omega
        set sSim := (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + 2 * ts + 0 + 5
        have hsSim_le : sSim ≤ Fsim := evalWordProg_steps_le hsim_ev
        have hbr_inner : evalWordProg (M - (st.length + p2.length + 4) - 1)
            (.branch (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id))))
              (.cons true (mkPairProg (.pairL (.tail .id))
                (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
              (.cons true (mkPairProg (.pairL (.tail .id))
                (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
              (.cons true (mkPairProg
                (mkPairProg (.cons true (.pairL (.pairL (.tail .id))))
                  (.cons true (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id))))))
                (mkPairProg (.const []) (.tail (.pairR (.pairR (.tail .id)))))))) inp =
            some (true :: encPair (encPair (natToUnary (s + 1))
                (natToUnary (phaseStart spec hL_notP k (s + 1))))
              (encPair (natToUnary 0) (natToUnary rem')), sSim + (sm3 + 1) + 1) := by
          apply evalWordProg_branch_true hsim_ev hc_out; omega
        refine ⟨(st.length + p2.length + 4) + (sSim + (sm3 + 1) + 1) + 1, by omega, ?_⟩
        rw [ly90PhaseOfStepProg]
        apply evalWordProg_branch_true hrem1 hbr_inner; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq)]
        have hb' : b ≤ phaseMinFuel spec hL_notP k s used := hb
        have hblt : b < phaseMinFuel spec hL_notP k s used := by omega
        have hnone := phaseMinFuel_min spec hL_notP k s used b hblt
        set Fsim := (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + b + 10
        have hsim_ev : evalWordProg Fsim
            (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id)))) inp =
            some ([false], (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + b + 2) := by
          have h := evalWordProg_sim_none (F := Fsim) hcode hpL hb_ev
            (by simpa only [natToUnary_length, hcodeP, p1] using hnone)
            (by simp only [natToUnary_length, Fsim]; omega)
          simpa only [natToUnary_length] using h
        have hb1 : evalWordProg (st.length + p2.length + 5)
            (.cons true (.pairL (.pairR (.tail .id)))) inp =
            some (natToUnary (b + 1), st.length + p2.length + 5) := by
          simpa only [natToUnary, List.replicate_succ] using
            evalWordProg_cons (F := st.length + p2.length + 5) true hb_ev (by omega)
        set Fm1 := 2 * (st.length + p2.length + 5) + (st.length + p2.length + 5) +
          5 * (b + 1) + rem' + 5
        obtain ⟨sm1, hsm1, hmk1⟩ := evalWordProg_mkPairProg hb1 hrem_tl (F := Fm1)
          (by simp only [natToUnary_length, Fm1]; omega)
        set Fm2 := 2 * (st.length + 3) + Fm1 + 5 * p1.length + (2 * (b + 1) + 1 + rem') + 5
        obtain ⟨sm2, hsm2, hmk2⟩ := evalWordProg_mkPairProg hpL hmk1 (F := Fm2)
          (by simp only [encPair_length, natToUnary_length, Fm2]; omega)
        have hsm2_le : sm2 ≤ Fm2 := evalWordProg_steps_le hmk2
        have hc_out := evalWordProg_cons (F := Fm2 + 1) true hmk2 (by omega)
        have hFm2_le : Fm2 ≤ 150 * N + 160 := by dsimp only [Fm2, Fm1]; omega
        have hFsim_le : Fsim ≤ codeP + 30 * N + 30 := by dsimp only [Fsim]; omega
        set sSim := (codeP + 1) + (st.length + 3) + (st.length + p2.length + 4) + b + 2
        have hsSim_le : sSim ≤ Fsim := evalWordProg_steps_le hsim_ev
        have hbr_inner : evalWordProg (M - (st.length + p2.length + 4) - 1)
            (.branch (.sim (.const (natToUnary codeP)) (.pairL (.tail .id)) (.pairL (.pairR (.tail .id))))
              (.cons true (mkPairProg (.pairL (.tail .id))
                (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
              (.cons true (mkPairProg (.pairL (.tail .id))
                (mkPairProg (.cons true (.pairL (.pairR (.tail .id)))) (.tail (.pairR (.pairR (.tail .id)))))))
              (.cons true (mkPairProg
                (mkPairProg (.cons true (.pairL (.pairL (.tail .id))))
                  (.cons true (.append (.pairR (.pairL (.tail .id))) (.pairL (.pairR (.tail .id))))))
                (mkPairProg (.const []) (.tail (.pairR (.pairR (.tail .id)))))))) inp =
            some (true :: encPair p1 (encPair (natToUnary (b + 1)) (natToUnary rem')),
              sSim + (sm2 + 1) + 1) := by
          apply evalWordProg_branch_false hsim_ev hc_out; omega
        refine ⟨(st.length + p2.length + 4) + (sSim + (sm2 + 1) + 1) + 1, by omega, ?_⟩
        rw [ly90PhaseOfStepProg]
        apply evalWordProg_branch_true hrem1 hbr_inner; omega

/-- Exact `O(n^2)` evaluation of `ly90PhaseOfProg`: computes `phaseOf n` in
`≤ (codeP + 600) * (n + 1)^2` steps on `natToUnary n`. -/
theorem evalWordProg_ly90PhaseOfProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (n F : Nat) (hF : (codeP + 600) * (n + 1) ^ 2 ≤ F) :
    let res := phaseOf spec hL_notP k n
    ∃ t, t ≤ (codeP + 600) * (n + 1) ^ 2 ∧
      evalWordProg F (ly90PhaseOfProg codeP) (natToUnary n) =
        some (encPair (natToUnary res.1) (natToUnary res.2), t) := by
  intro res
  have hloop : ∀ (B : Nat), codeP + 250 * (n + 2) + 4 ≤ B →
      ∀ (rem s b M : Nat),
      phaseStart spec hL_notP k s + b + rem = n →
      b ≤ phaseMinFuel spec hL_notP k s (phaseStart spec hL_notP k s) →
      (rem + 1) * B + 4 ≤ M →
      ∃ t, t ≤ (rem + 1) * B + 4 ∧
        evalWordProg M (.iter (ly90PhaseOfStepProg codeP))
          (true :: encPair (encPair (natToUnary s) (natToUnary (phaseStart spec hL_notP k s)))
            (encPair (natToUnary b) (natToUnary rem))) =
          some (false :: encPair (natToUnary res.1) (natToUnary res.2), t) := by
    intro B hB rem
    induction rem with
    | zero =>
        intro s b M hsum hb hM
        have hstep_b : codeP + 250 * (n + 2) ≤ M - 1 :=
          Nat.le_sub_of_add_le (by have h1B : (0 + 1) * B = B := Nat.one_mul B; linarith)
        obtain ⟨t1, ht1, h1⟩ := evalWordProg_ly90PhaseOfStep spec hL_notP k codeP hcodeP s b 0 n (M - 1)
          hsum hb hstep_b
        simp only [↓reduceIte] at h1
        have hph : res = (s, b) := by
          have hle : phaseStart spec hL_notP k s ≤ n := by clear * - hsum; omega
          have hlt : n < phaseStart spec hL_notP k (s + 1) := by
            simp only [phaseStart]; clear * - hsum hb; omega
          have heq := phaseOf_eq_of_bounds spec hL_notP k n s hle hlt
          simpa only [show n - phaseStart spec hL_notP k s = b by clear * - hsum; omega] using heq
        have h2 := evalWordProg_iter_false (ly90PhaseOfStepProg codeP)
          (encPair (natToUnary s) (natToUnary b)) (F := M - 1 - t1) (by
            have h1B : 1 * B = B := Nat.one_mul B; clear * - h1B hB hM ht1; omega)
        refine ⟨1 + t1 + 1, by have h1B : 1 * B = B := Nat.one_mul B; clear * - h1B hB ht1; omega, ?_⟩
        rw [hph]
        apply evalWordProg_iter_true h1 h2
        have h1B : 1 * B = B := Nat.one_mul B; clear * - h1B hB hM ht1; omega
    | succ rem' ih =>
        intro s b M hsum hb hM
        have hmul_eq : (rem' + 1 + 1) * B = (rem' + 1) * B + B := by ring
        have hgeB : B ≤ (rem' + 1 + 1) * B := Nat.le_mul_of_pos_left B (by omega)
        have hstep_b : codeP + 250 * (n + 2) ≤ M - 1 :=
          Nat.le_sub_of_add_le (by linarith)
        obtain ⟨t1, ht1, h1⟩ := evalWordProg_ly90PhaseOfStep spec hL_notP k codeP hcodeP s b (rem' + 1)
          n (M - 1) hsum hb hstep_b
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
        have ht1B : 1 + t1 ≤ B := by clear * - hB ht1; omega
        have hM' : (rem' + 1) * B + 4 ≤ M - 1 - t1 := by
          rw [hmul_eq] at hM; clear * - hM ht1B; omega
        by_cases hbeq : b = phaseMinFuel spec hL_notP k s (phaseStart spec hL_notP k s)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq)] at h1
          have hsum' : phaseStart spec hL_notP k (s + 1) + 0 + rem' = n := by
            simp only [phaseStart, ← hbeq]; clear * - hsum; omega
          obtain ⟨t2, ht2, h2⟩ := ih (s + 1) 0 (M - 1 - t1) hsum' (Nat.zero_le _) hM'
          refine ⟨1 + t1 + t2, by rw [hmul_eq]; clear * - ht1B ht2; omega, ?_⟩
          apply evalWordProg_iter_true h1 h2; rw [hmul_eq] at hM; clear * - hM ht1B; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq)] at h1
          have hsum' : phaseStart spec hL_notP k s + (b + 1) + rem' = n := by clear * - hsum; omega
          have hb' : b + 1 ≤ phaseMinFuel spec hL_notP k s (phaseStart spec hL_notP k s) := by
            clear * - hb hbeq; omega
          obtain ⟨t2, ht2, h2⟩ := ih s (b + 1) (M - 1 - t1) hsum' hb' hM'
          refine ⟨1 + t1 + t2, by rw [hmul_eq]; clear * - ht1B ht2; omega, ?_⟩
          apply evalWordProg_iter_true h1 h2; rw [hmul_eq] at hM; clear * - hM ht1B; omega
  have hc0 : evalWordProg 1 (.const []) (natToUnary n) = some ([], 1) :=
    evalWordProg_const [] (natToUnary n) (by simp)
  have hid := evalWordProg_id (F := 1) (natToUnary n) (le_refl 1)
  obtain ⟨sm1, _, hmk1⟩ := evalWordProg_mkPairProg hc0 hc0 (F := 10) (by simp)
  obtain ⟨sm2, _, hmk2⟩ := evalWordProg_mkPairProg hc0 hid (F := n + 10) (by simp; omega)
  obtain ⟨sm3, _, hmk3⟩ := evalWordProg_mkPairProg hmk1 hmk2 (F := 2 * n + 45)
    (by simp only [encPair_length, List.length_nil, natToUnary_length]; omega)
  have hsm3_le : sm3 ≤ 2 * n + 45 := evalWordProg_steps_le hmk3
  have hinit := evalWordProg_cons (F := 2 * n + 46) true hmk3 (by clear * - hsm3_le; omega)
  have hB1 : codeP + 250 * (n + 2) + 4 ≤ (codeP + 520) * (n + 1) := by clear * -; nlinarith
  have hB_bound : (n + 1) * ((codeP + 520) * (n + 1)) + 4 + (2 * n + 46) + 2 ≤
      (codeP + 600) * (n + 1) ^ 2 := by
    have h2 : (n + 1) * ((codeP + 520) * (n + 1)) = (codeP + 520) * (n + 1) ^ 2 := by ring
    have h3 : 2 * n + 52 ≤ 80 * (n + 1) ^ 2 := by clear * -; nlinarith
    have h4 : (codeP + 600) * (n + 1) ^ 2 = (codeP + 520) * (n + 1) ^ 2 + 80 * (n + 1) ^ 2 := by
      ring
    rw [h2]; clear * - h3 h4; omega
  have hM_init : (n + 1) * ((codeP + 520) * (n + 1)) + 4 ≤ F - (2 * n + 46) - 1 :=
    Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith))
  obtain ⟨tl, htl, hl⟩ := hloop ((codeP + 520) * (n + 1)) hB1 n 0 0 (F - (2 * n + 46) - 1)
    (by simp [phaseStart]) (Nat.zero_le _) hM_init
  have htail := evalWordProg_tail (F := F - (2 * n + 46)) hl (by clear * - htl hB_bound hF; omega)
  simp only [List.tail_cons] at htail
  refine ⟨(sm3 + 1) + (tl + 1), by clear * - hsm3_le htl hB_bound; omega, ?_⟩
  rw [ly90PhaseOfProg]
  apply evalWordProg_comp hinit htail; clear * - hsm3_le htl hB_bound hF; omega

end PNP.LY90
