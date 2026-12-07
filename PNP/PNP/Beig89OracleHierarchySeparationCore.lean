/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Beig89BoundedPathClassesCore
import Mathlib.Data.Nat.Pairing

/-!
# Beigel (1989) Unified Oracle Separations: `P ⊊ UP_1 ⊊ UP_2 ⊊ ... ⊊ FewP ⊊ NP`

This module constructs a **single unified diagonalized oracle `unifiedOracle`** (`A*`) realizing
the flagship relativized separation theorems of Richard Beigel,
*"On the relativized power of additional accepting paths"* (*Proceedings of the Fourth Annual
Structure in Complexity Theory Conference (SCT '89)*, pp. 216–224, 1989,
`doi:10.1109/sct.1989.41827`):

1. **Prefix-Free Band Test Languages (`bandTag`, `bandLang`, `bandProg`):**
   Partitions the oracle address space into infinitely many disjoint prefix-free bands
   `bandTag b ++ w` (`b : Nat`, `w ∈ {0, 1}^n`):
   - Band `0` (`NP^{A*} \ FewP^{A*}`),
   - Band `1` (`FewP^{A*} \ ⋃_{k ≥ 1} UP_k^{A*}`),
   - Band `2` (`UP_1^{A*} \ P^{A*}`, with complement outside `NP^{A*}`, simultaneously giving
     `UP_k^{A*} ≠ co-UP_k^{A*}` for all `k ≥ 1` and `FewP^{A*} ≠ co-FewP^{A*}`),
   - Band `k + 2` for every `k ≥ 1` (`UP_{k+1}^{A*} \ UP_k^{A*}`).
2. **Explicit Enumeration of All Clocked Machines & Polynomial Bounds (`encodeProg`, `encodeTask`):**
   Cantor-pairing injection of `Word`, `PolyBound`, `OracleStmt`, `NondetOracleProg`, and
   `DiagTask` into `Nat`, yielding a surjective stage schedule covering every machine and bound.
3. **Single Unified Stage Construction (`stageState`, `unifiedOracle`):**
   Uses `beig89_k_path_covering_obstruction` (from `PNP.Beig89BoundedPathClassesCore`) on positive
   bands and single-path query-avoidance on Band `2`, with a strictly increasing length barrier
   preserving every completed stage permanently across all future extensions.
4. **Flagship Theorems:**
   - `beig89_unified_oracle_strict_up_hierarchy`: relative to `A* = unifiedOracle`, simultaneously
     `P^{A*} ⊊ UP_1^{A*}`, `∀ k ≥ 1, UP_k^{A*} ⊊ UP_{k+1}^{A*}`, `FewP^{A*} ⊊ NP^{A*}`,
     `∀ k ≥ 1, UP_k^{A*} ≠ co-UP_k^{A*}`, and `FewP^{A*} ≠ co-FewP^{A*}`.
   - `beig89_fewp_strictly_above_union_upk`: relative to the exact same `A* = unifiedOracle`,
     `FewP^{A*} ⊄ ⋃_{k ≥ 1} UP_k^{A*}`.
-/

set_option autoImplicit false

namespace PNP.Beig89

/-! ## Section 1: Prefix-Free Band Encoding & Exact Band Witness Machines -/

/-- Prefix-free unary tag `1^b 0` separating oracle band `b` from all other bands. -/
def bandTag (b : Nat) : Word :=
  List.replicate b true ++ [false]

/-- Length of `bandTag b` is `b + 1`. -/
@[simp] theorem bandTag_length (b : Nat) : (bandTag b).length = b + 1 := by
  simp [bandTag]

/-- Prefix-freeness / injectivity of `bandTag b ++ w` in both `b` and `w`. -/
theorem bandTag_append_injective {b₁ b₂ : Nat} {w₁ w₂ : Word}
    (h : bandTag b₁ ++ w₁ = bandTag b₂ ++ w₂) : b₁ = b₂ ∧ w₁ = w₂ := by
  induction b₁ generalizing b₂ with
  | zero =>
    cases b₂ with
    | zero =>
      simp only [bandTag, List.replicate_zero, List.nil_append, List.cons_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | succ b₂' =>
      simp only [bandTag, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h
      cases h
  | succ b₁' ih =>
    cases b₂ with
    | zero =>
      simp only [bandTag, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h
      cases h
    | succ b₂' =>
      simp only [bandTag, List.replicate_succ, List.cons_append] at h
      obtain ⟨hb, hw⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hb, hw⟩

/-- Unary test language on band `b` relative to oracle `A`: accepts `1^n` iff `A` contains at
least one string `bandTag b ++ w` with `|w| = n`. -/
def bandLang (b : Nat) (A : Word → Bool) (x : Word) : Bool :=
  x.all (· == true) && (wordsOfLen x.length).any (fun w => A (bandTag b ++ w))

/-- Complement of `bandLang b A`. -/
def coBandLang (b : Nat) (A : Word → Bool) (x : Word) : Bool :=
  !(bandLang b A x)

/-- Semantic characterization of `bandLang b A x = true`. -/
theorem bandLang_eq_true_iff (b : Nat) (A : Word → Bool) (x : Word) :
    bandLang b A x = true ↔
      x.all (· == true) = true ∧ ∃ w : Word, w.length = x.length ∧ A (bandTag b ++ w) = true := by
  unfold bandLang
  simp only [Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen]

/-- Specialization of `bandLang b A` to the unary input `1^n`. -/
theorem bandLang_ones_iff (b : Nat) (A : Word → Bool) (n : Nat) :
    bandLang b A (List.replicate n true) = true ↔
      ∃ w : Word, w.length = n ∧ A (bandTag b ++ w) = true := by
  rw [bandLang_eq_true_iff]
  simp

/-- Concrete clocked nondeterministic machine `bandProg b` deciding `bandLang b A` with exact
witness count `#{w ∈ {0, 1}^n | A (bandTag b ++ w) = true}` on `1^n` and `0` on all other inputs. -/
def bandProg (b : Nat) : NondetOracleProg :=
  let body : OracleStmt :=
    .seq (.allBit 2 0 true)
      (.ite 2
        (.seq (.setConst 3 (bandTag b))
          (.seq (.append 4 3 1)
            (.query 0 4)))
        (.setConst 0 []))
  ⟨body, ⟨3, 1, 2 * b + 12⟩, PolyBound.idPoly⟩

/-- Step lemma for `OracleStmt.query` when fuel suffices. -/
private theorem evalStmt_query_ok (A : Word → Bool) (f : Nat) (dst addr : Nat) (e : RegEnv)
    (hf : 1 ≤ f) :
    evalStmt A f (.query dst addr) e =
      ⟨true, f - 1, setReg e dst (if A (e addr) then [true] else []), [e addr]⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.append` when fuel suffices. -/
private theorem evalStmt_append_ok (A : Word → Bool) (f : Nat) (dst s1 s2 : Nat) (e : RegEnv)
    (hf : (e s1).length + (e s2).length + 1 ≤ f) :
    evalStmt A f (.append dst s1 s2) e =
      ⟨true, f - ((e s1).length + (e s2).length + 1), setReg e dst (e s1 ++ e s2), []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.seq` when the first statement completes. -/
private theorem evalStmt_seq_ok (A : Word → Bool) (f : Nat) (s1 s2 : OracleStmt) (e : RegEnv)
    {rem1 : Nat} {e1 : RegEnv} {qs1 : List Word}
    (h1 : evalStmt A f s1 e = ⟨true, rem1, e1, qs1⟩) :
    evalStmt A f (.seq s1 s2) e =
      let r2 := evalStmt A rem1 s2 e1
      ⟨r2.done, r2.remFuel, r2.env, qs1 ++ r2.queries⟩ := by
  simp [evalStmt, h1]

/-- Step lemma for `OracleStmt.allBit` when fuel suffices. -/
private theorem evalStmt_allBit_step (A : Word → Bool) (f : Nat) (dst src : Nat) (b : Bool)
    (e : RegEnv) (hf : (e src).length + 1 ≤ f) :
    evalStmt A f (.allBit dst src b) e =
      ⟨true, f - ((e src).length + 1),
       setReg e dst (if (e src).all (· == b) then [true] else []), []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.setConst` when fuel suffices. -/
private theorem evalStmt_setConst_step (A : Word → Bool) (f : Nat) (dst : Nat) (val : Word)
    (e : RegEnv) (hf : val.length + 1 ≤ f) :
    evalStmt A f (.setConst dst val) e =
      ⟨true, f - (val.length + 1), setReg e dst val, []⟩ := by
  simp [evalStmt, runPrim, hf]

/-- Step lemma for `OracleStmt.ite`. -/
private theorem evalStmt_ite_step (A : Word → Bool) (f : Nat) (cond : Nat) (t b : OracleStmt)
    (e : RegEnv) :
    evalStmt A f (.ite cond t b) e =
      if !(e cond).isEmpty then evalStmt A f t e else evalStmt A f b e := rfl

/-- Exact single-path acceptance of `bandProg b`: accepts `(x, w)` (for `|w| = |x|`) iff `x` is
all-ones and `A (bandTag b ++ w) = true`. -/
theorem bandProg_acceptsPath (b : Nat) (A : Word → Bool) {x w : Word}
    (hw : w.length = x.length) :
    (bandProg b).acceptsPath A x w = (x.all (· == true) && A (bandTag b ++ w)) := by
  unfold NondetOracleProg.acceptsPath NondetOracleProg.run
  set fuelTot := (bandProg b).tBound.eval x.length
  have hfuel : fuelTot = 3 * x.length + (2 * b + 12) := by
    simp [fuelTot, bandProg, PolyBound.eval]
  change (let r := evalStmt A fuelTot (bandProg b).body (initEnv x w)
    r.done && !(r.env 0).isEmpty) = _
  dsimp only [bandProg]
  have h1 : evalStmt A fuelTot (.allBit 2 0 true) (initEnv x w) =
      ⟨true, fuelTot - (x.length + 1),
       setReg (initEnv x w) 2 (if x.all (· == true) then [true] else []), []⟩ := by
    simpa [initEnv_zero] using evalStmt_allBit_step A fuelTot 2 0 true (initEnv x w) (by simp; omega)
  rw [evalStmt_seq_ok A fuelTot _ _ _ h1]
  set e1 := setReg (initEnv x w) 2 (if x.all (· == true) then [true] else [])
  set f1 := fuelTot - (x.length + 1)
  have he1_1 : e1 1 = w := by simp [e1]
  have he1_2 : e1 2 = if x.all (· == true) then [true] else [] := by simp [e1]
  rw [evalStmt_ite_step, he1_2]
  cases hall : x.all (· == true)
  · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_and]
    have h2 := evalStmt_setConst_step A f1 0 [] e1 (by simp; omega)
    rw [h2]; simp
  · simp only [↓reduceIte, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    have h2 := evalStmt_setConst_step A f1 3 (bandTag b) e1 (by simp; omega)
    rw [evalStmt_seq_ok A f1 _ _ _ h2]
    set e2 := setReg e1 3 (bandTag b)
    set f2 := f1 - ((bandTag b).length + 1)
    have he2_1 : e2 1 = w := by simp [e2, he1_1]
    have he2_3 : e2 3 = bandTag b := by simp [e2]
    have h3 := evalStmt_append_ok A f2 4 3 1 e2
      (by rw [he2_3, he2_1, bandTag_length, hw]; simp only [f2, f1, bandTag_length]; omega)
    rw [evalStmt_seq_ok A f2 _ _ _ h3]
    set e3 := setReg e2 4 (e2 3 ++ e2 1)
    set f3 := f2 - ((e2 3).length + (e2 1).length + 1)
    have he3_4 : e3 4 = bandTag b ++ w := by simp [e3, he2_3, he2_1]
    have h4 := evalStmt_query_ok A f3 0 4 e3
      (by simp only [f3, f2, f1, he2_3, he2_1, bandTag_length, hw]; omega)
    rw [h4]
    simp only [he3_4, setReg_self, Bool.true_and]
    cases A (bandTag b ++ w) <;> simp

/-- Exact accepting-path count of `bandProg b` on input `x`. -/
theorem accPaths_bandProg (b : Nat) (A : Word → Bool) (x : Word) :
    accPaths (bandProg b) A x =
      if x.all (· == true) then
        ((wordsOfLen x.length).filter (fun w => A (bandTag b ++ w))).length
      else 0 := by
  unfold accPaths
  have hwlen : (bandProg b).wBound.eval x.length = x.length := by
    simp [bandProg]
  rw [hwlen]
  have hcongr : (wordsOfLen x.length).filter (fun w => (bandProg b).acceptsPath A x w) =
      (wordsOfLen x.length).filter (fun w => x.all (· == true) && A (bandTag b ++ w)) := by
    apply List.filter_congr
    intro w hw
    exact bandProg_acceptsPath b A (mem_wordsOfLen.mp hw)
  rw [hcongr]
  cases hall : x.all (· == true)
  · simp
  · simp

/-- `bandProg b` unconditionally decides `bandLang b A` for every oracle `A`. -/
theorem bandProg_decides (b : Nat) (A : Word → Bool) :
    (bandProg b).decides A (bandLang b A) := by
  intro x
  rw [accPaths_bandProg, bandLang_eq_true_iff]
  cases hall : x.all (· == true)
  · simp
  · simp only [↓reduceIte, true_and, List.length_pos_iff_exists_mem, List.mem_filter,
      mem_wordsOfLen]

/-- Unconditionally, `bandLang b A ∈ NP^A` for every band `b` and oracle `A`. -/
theorem bandLang_inNPRel (b : Nat) (A : Word → Bool) :
    InNPRel A (bandLang b A) :=
  ⟨bandProg b, bandProg_decides b A⟩

/-- If band `b` has at most `k` witnesses at every length `n`, then `bandLang b A ∈ UP_k^A`. -/
theorem bandLang_inUPkRel_of_bound (b k : Nat) (A : Word → Bool)
    (h : ∀ n : Nat, ((wordsOfLen n).filter (fun w => A (bandTag b ++ w))).length ≤ k) :
    InUPkRel k A (bandLang b A) := by
  refine ⟨bandProg b, bandProg_decides b A, fun x => ?_⟩
  rw [accPaths_bandProg]
  split_ifs
  · exact h x.length
  · exact Nat.zero_le k

/-- If band `b` has at most `p.eval n` witnesses at every length `n`, then
`bandLang b A ∈ FewP^A`. -/
theorem bandLang_inFewPRel_of_bound (b : Nat) (p : PolyBound) (A : Word → Bool)
    (h : ∀ n : Nat, ((wordsOfLen n).filter (fun w => A (bandTag b ++ w))).length ≤ p.eval n) :
    InFewPRel A (bandLang b A) := by
  refine ⟨bandProg b, p, bandProg_decides b A, fun x => ?_⟩
  rw [accPaths_bandProg]
  split_ifs
  · exact h x.length
  · exact Nat.zero_le _

/-! ## Section 2: Computable Exponential-Beats-Polynomial Threshold -/

/-- Elementary strict inequality `n + 1 < 2 ^ n` for all `n ≥ 2`. -/
private theorem succ_lt_two_pow {n : Nat} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide

/-- Elementary strict inequality `C < 2 ^ n` for all `n ≥ C`. -/
private theorem lt_two_pow_of_le {C n : Nat} (h : C ≤ n) : C < 2 ^ n :=
  lt_of_le_of_lt h (Nat.lt_two_pow_self)

/-- Computable threshold `polyBeatBound C d` beyond which `C * (n + 1) ^ d < 2 ^ n`. -/
def polyBeatBound : Nat → Nat → Nat
  | C, 0 => C
  | C, d + 1 => 2 * max (polyBeatBound (C * 2 ^ (d + 1)) d) 2 + 1

/-- Correctness of `polyBeatBound`: for all `n ≥ polyBeatBound C d`,
`C * (n + 1) ^ d < 2 ^ n`. -/
theorem polyBeatBound_spec :
    ∀ (d C n : Nat), polyBeatBound C d ≤ n → C * (n + 1) ^ d < 2 ^ n
  | 0, C, n, hn => by
    simpa [polyBeatBound] using lt_two_pow_of_le hn
  | d + 1, C, n, hn => by
    dsimp only [polyBeatBound] at hn
    let M := polyBeatBound (C * 2 ^ (d + 1)) d
    let m := n / 2
    have hm_ge_M : M ≤ m := by omega
    have hm_ge_2 : 2 ≤ m := by omega
    have hn_le : n + 1 ≤ 2 * (m + 1) := by omega
    have h2m_le : 2 * m ≤ n := by omega
    have hih : C * 2 ^ (d + 1) * (m + 1) ^ d < 2 ^ m :=
      polyBeatBound_spec d (C * 2 ^ (d + 1)) m hm_ge_M
    have hlin : m + 1 < 2 ^ m := succ_lt_two_pow hm_ge_2
    have hstep1 : C * (n + 1) ^ (d + 1) ≤ C * (2 * (m + 1)) ^ (d + 1) :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le (d + 1))
    have hstep2 : C * (2 * (m + 1)) ^ (d + 1) =
        (C * 2 ^ (d + 1) * (m + 1) ^ d) * (m + 1) := by
      rw [Nat.mul_pow, Nat.pow_succ]
      ring
    have hstep3 : (C * 2 ^ (d + 1) * (m + 1) ^ d) * (m + 1) < 2 ^ m * 2 ^ m :=
      Nat.mul_lt_mul_of_lt_of_lt hih hlin
    have hstep4 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by
      rw [← Nat.pow_add, Nat.two_mul]
    have hstep5 : 2 ^ (2 * m) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h2m_le
    omega

/-- Any `PolyBound` is eventually strictly beaten by `2 ^ n`. -/
theorem polyBound_lt_two_pow (p : PolyBound) :
    ∀ n ≥ polyBeatBound (p.c + p.c0) p.d, p.eval n < 2 ^ n := by
  intro n hn
  have h1 := polyBeatBound_spec p.d (p.c + p.c0) n hn
  have hle : p.eval n ≤ (p.c + p.c0) * (n + 1) ^ p.d := by
    unfold PolyBound.eval
    have hpow1 : n ^ p.d ≤ (n + 1) ^ p.d := Nat.pow_le_pow_left (Nat.le_succ n) p.d
    have hpow2 : 1 ≤ (n + 1) ^ p.d := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hm1 : p.c * n ^ p.d ≤ p.c * (n + 1) ^ p.d := Nat.mul_le_mul_left p.c hpow1
    have hm2 : p.c0 ≤ p.c0 * (n + 1) ^ p.d := by simpa using Nat.mul_le_mul_left p.c0 hpow2
    rw [Nat.add_mul]
    omega
  omega

/-! ## Section 3: Explicit Injective Enumeration of All Clocked Machines & Tasks -/

/-- Injective Cantor-pairing encoding of a binary word into `Nat`. -/
def encodeWord : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWord bs) + 1

/-- Injectivity of `encodeWord`. -/
theorem encodeWord_injective : Function.Injective encodeWord := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [encodeWord] at h
  | cons b₁ bs₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil => simp [encodeWord] at h
    | cons b₂ bs₂ =>
      simp only [encodeWord, Nat.add_right_cancel_iff] at h
      have hp := Nat.pair_eq_pair.mp h
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      have hbs : bs₁ = bs₂ := ih hp.2
      rw [hb, hbs]

/-- Injective encoding of `PolyBound` into `Nat`. -/
def encodePoly (p : PolyBound) : Nat :=
  Nat.pair p.c (Nat.pair p.d p.c0)

/-- Injectivity of `encodePoly`. -/
theorem encodePoly_injective : Function.Injective encodePoly := by
  rintro ⟨c₁, d₁, c0₁⟩ ⟨c₂, d₂, c0₂⟩ h
  simp only [encodePoly] at h
  obtain ⟨hc, hrest⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨hd, hc0⟩ := Nat.pair_eq_pair.mp hrest
  subst hc; subst hd; subst hc0; rfl

/-- Helper pairing a constructor tag with its payload. -/
private def tagPair (tag payload : Nat) : Nat :=
  Nat.pair tag payload

/-- Injectivity of `tagPair`: equal tagged encodings have identical tag and payload. -/
private theorem tagPair_inj {t₁ t₂ p₁ p₂ : Nat} (h : tagPair t₁ p₁ = tagPair t₂ p₂) :
    t₁ = t₂ ∧ p₁ = p₂ :=
  Nat.pair_eq_pair.mp h

/-- Helper: encoding a `Bool` as `0`/`1` is injective. -/
private theorem boolToNat_inj {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : Nat) else 0) = (if b₂ then 1 else 0)) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- Injective encoding of `OracleStmt` into `Nat`. -/
def encodeStmt : OracleStmt → Nat
  | .skip => tagPair 0 0
  | .setConst dst val => tagPair 1 (Nat.pair dst (encodeWord val))
  | .copy dst src => tagPair 2 (Nat.pair dst src)
  | .pushBit dst b => tagPair 3 (Nat.pair dst (if b then 1 else 0))
  | .popHead db dt s => tagPair 4 (Nat.pair db (Nat.pair dt s))
  | .append d s1 s2 => tagPair 5 (Nat.pair d (Nat.pair s1 s2))
  | .eqWord d s1 s2 => tagPair 6 (Nat.pair d (Nat.pair s1 s2))
  | .isNil d s => tagPair 7 (Nat.pair d s)
  | .allBit d s b => tagPair 8 (Nat.pair d (Nat.pair s (if b then 1 else 0)))
  | .splitPoly dt dd s lr p =>
      tagPair 9 (Nat.pair dt (Nat.pair dd (Nat.pair s (Nat.pair lr (encodePoly p)))))
  | .query d a => tagPair 10 (Nat.pair d a)
  | .seq s1 s2 => tagPair 11 (Nat.pair (encodeStmt s1) (encodeStmt s2))
  | .ite c t f => tagPair 12 (Nat.pair c (Nat.pair (encodeStmt t) (encodeStmt f)))
  | .loopLen br b => tagPair 13 (Nat.pair br (encodeStmt b))
  | .runSubWord d ir wr tb b =>
      tagPair 14 (Nat.pair d (Nat.pair ir (Nat.pair wr (Nat.pair (encodePoly tb) (encodeStmt b)))))

/-- Injectivity of `encodeStmt`. -/
theorem encodeStmt_injective : Function.Injective encodeStmt := by
  intro s₁
  induction s₁ with
  | skip =>
    intro s₂ h; cases s₂ <;> first | rfl | (
      simp only [encodeStmt] at h; have ht := (tagPair_inj h).1; omega)
  | setConst d₁ v₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨hd, hv⟩ := Nat.pair_eq_pair.mp hp
        rw [hd, encodeWord_injective hv])
  | copy d₁ s₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨hd, hs⟩ := Nat.pair_eq_pair.mp hp; rw [hd, hs])
  | pushBit d₁ b₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨hd, hb⟩ := Nat.pair_eq_pair.mp hp
        rw [hd, boolToNat_inj hb])
  | popHead db₁ dt₁ s₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, hr⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hr
        rw [h1, h2, h3])
  | append d₁ a₁ b₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, hr⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hr
        rw [h1, h2, h3])
  | eqWord d₁ a₁ b₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, hr⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hr
        rw [h1, h2, h3])
  | isNil d₁ a₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp; rw [h1, h2])
  | allBit d₁ a₁ b₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, hr⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, hb⟩ := Nat.pair_eq_pair.mp hr
        rw [h1, h2, boolToNat_inj hb])
  | splitPoly dt₁ dd₁ s₁ lr₁ p₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, r1⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, r2⟩ := Nat.pair_eq_pair.mp r1
        obtain ⟨h3, r3⟩ := Nat.pair_eq_pair.mp r2
        obtain ⟨h4, h5⟩ := Nat.pair_eq_pair.mp r3
        rw [h1, h2, h3, h4, encodePoly_injective h5])
  | query d₁ a₁ =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp; rw [h1, h2])
  | seq a₁ b₁ iha ihb =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
        rw [iha h1, ihb h2])
  | ite c₁ t₁ f₁ iht ihf =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, hr⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.mp hr
        rw [h1, iht h2, ihf h3])
  | loopLen br₁ b₁ ihb =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
        rw [h1, ihb h2])
  | runSubWord d₁ ir₁ wr₁ tb₁ b₁ ihb =>
    intro s₂ h; cases s₂ <;> simp only [encodeStmt] at h <;>
      have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | (
        obtain ⟨h1, r1⟩ := Nat.pair_eq_pair.mp hp
        obtain ⟨h2, r2⟩ := Nat.pair_eq_pair.mp r1
        obtain ⟨h3, r3⟩ := Nat.pair_eq_pair.mp r2
        obtain ⟨h4, h5⟩ := Nat.pair_eq_pair.mp r3
        rw [h1, h2, h3, encodePoly_injective h4, ihb h5])

/-- Injective encoding of `NondetOracleProg` into `Nat`. -/
def encodeProg (M : NondetOracleProg) : Nat :=
  Nat.pair (encodeStmt M.body) (Nat.pair (encodePoly M.tBound) (encodePoly M.wBound))

/-- Injectivity of `encodeProg`. -/
theorem encodeProg_injective : Function.Injective encodeProg := by
  rintro ⟨b₁, t₁, w₁⟩ ⟨b₂, t₂, w₂⟩ h
  simp only [encodeProg] at h
  obtain ⟨hb, hr⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨ht, hw⟩ := Nat.pair_eq_pair.mp hr
  rw [encodeStmt_injective hb, encodePoly_injective ht, encodePoly_injective hw]

/-- Unified diagonalization task family covering all four separation bands simultaneously. -/
inductive DiagTask : Type where
  -- Band `0`: defeat `(M, p)` as a `FewP` decider for `bandLang 0 A*`.
  | npVsFewP (M : NondetOracleProg) (p : PolyBound)
  -- Band `1`: defeat `M` as a `UP_{k+1}` decider for `bandLang 1 A*` (planting `≤ k + 2 ≤ n`).
  | fewPVsUPk (k : Nat) (M : NondetOracleProg)
  -- Band `2`: defeat `M` as an `NP` decider for `coBandLang 2 A*` (planting `≤ 1`).
  | coNPDefeat (M : NondetOracleProg)
  -- Band `k + 3`: defeat `M` as a `UP_{k+1}` decider for `bandLang (k + 3) A*`
  -- (planting `≤ k + 2`).
  | upkStep (k : Nat) (M : NondetOracleProg)
  deriving DecidableEq, Repr

/-- Injective encoding of `DiagTask` into `Nat`. -/
def encodeTask : DiagTask → Nat
  | .npVsFewP M p => tagPair 0 (Nat.pair (encodeProg M) (encodePoly p))
  | .fewPVsUPk k M => tagPair 1 (Nat.pair k (encodeProg M))
  | .coNPDefeat M => tagPair 2 (encodeProg M)
  | .upkStep k M => tagPair 3 (Nat.pair k (encodeProg M))

/-- Injectivity of `encodeTask`. -/
theorem encodeTask_injective : Function.Injective encodeTask := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp only [encodeTask] at h <;>
    have ⟨ht, hp⟩ := tagPair_inj h <;> first | omega | skip
  · obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
    rw [encodeProg_injective h1, encodePoly_injective h2]
  · obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
    rw [h1, encodeProg_injective h2]
  · rw [encodeProg_injective hp]
  · obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
    rw [h1, encodeProg_injective h2]

/-- Default dummy task used on unused code indices. -/
def defaultTask : DiagTask :=
  .coNPDefeat ⟨.skip, PolyBound.const 1, PolyBound.const 0⟩

/-- Surjective enumeration of all diagonalization tasks indexed by `s : Nat`. -/
noncomputable def decodeTask (s : Nat) : DiagTask :=
  open Classical in
  if h : ∃ T : DiagTask, encodeTask T = s then Classical.choose h else defaultTask

/-- Every `DiagTask` appears at stage `encodeTask T`. -/
theorem decodeTask_encodeTask (T : DiagTask) : decodeTask (encodeTask T) = T := by
  classical
  unfold decodeTask
  split_ifs with h
  · exact encodeTask_injective (Classical.choose_spec h)
  · exact (h ⟨T, rfl⟩).elim

/-! ## Section 4: Single-Stage Adversaries & Unified Diagonalized Oracle `A*` -/

/-- State carried between stages of the unified oracle construction: the partial oracle and a
length barrier above which the oracle is identically `false`. -/
structure StageState where
  -- Current partial oracle.
  oracle : Word → Bool
  -- Strict upper bound on lengths of strings where `oracle` may be `true`.
  barrier : Nat

/-- Band index targeted by a diagonalization task. -/
def DiagTask.band : DiagTask → Nat
  | .npVsFewP _ _ => 0
  | .fewPVsUPk _ _ => 1
  | .coNPDefeat _ => 2
  | .upkStep k _ => k + 3

/-- Machine attacked by a diagonalization task. -/
def DiagTask.machine : DiagTask → NondetOracleProg
  | .npVsFewP M _ => M
  | .fewPVsUPk _ M => M
  | .coNPDefeat M => M
  | .upkStep _ M => M

/-- Target witness-count upper bound at stage length `n` for each task. -/
def DiagTask.targetCount : DiagTask → Nat → Nat
  | .npVsFewP _ p, n => p.eval n + 1
  | .fewPVsUPk k _, _ => k + 2
  | .coNPDefeat _, _ => 1
  | .upkStep k _, _ => k + 2

/-- Polynomial upper bound on `(targetCount - 1) * (2 * t_M(n) + 1)` (or `t_M(n)` for Band 2)
used to pick a stage length `n` where `2 ^ n` strictly dominates the adversary threshold. -/
def DiagTask.threshPoly : DiagTask → PolyBound
  | .npVsFewP M p =>
      p.mulBound ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1))
  | .fewPVsUPk k M =>
      (PolyBound.const (k + 1)).mulBound
        ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1))
  | .coNPDefeat M => M.tBound
  | .upkStep k M =>
      (PolyBound.const (k + 1)).mulBound
        ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1))

/-- Minimum witness length required by a task so that `2 ^ n` beats the adversary threshold
and `n ≥ k + 2` on Band `1`. -/
def DiagTask.minLen (T : DiagTask) : Nat :=
  let p := T.threshPoly
  let base := polyBeatBound (p.c + p.c0) p.d
  match T with
  | .fewPVsUPk k _ => max base (k + 2)
  | _ => max base 1

/-- Threshold domination at every `n ≥ T.minLen`. -/
theorem DiagTask.thresh_lt_two_pow (T : DiagTask) {n : Nat} (hn : T.minLen ≤ n) :
    (match T with
     | .coNPDefeat M => M.tBound.eval n < 2 ^ n
     | _ => (T.targetCount n - 1) * (2 * T.machine.tBound.eval n + 1) < 2 ^ n) := by
  have hbase : polyBeatBound (T.threshPoly.c + T.threshPoly.c0) T.threshPoly.d ≤ n := by
    cases T <;> simp only [DiagTask.minLen] at hn <;> omega
  have hlt := polyBound_lt_two_pow T.threshPoly n hbase
  cases T with
  | npVsFewP M p =>
    dsimp only [DiagTask.targetCount, DiagTask.machine, DiagTask.threshPoly] at hlt ⊢
    have h2t : 2 * M.tBound.eval n + 1 ≤
        ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)).eval n := by
      have ha := M.tBound.le_addBound M.tBound n
      have hb := (M.tBound.addBound M.tBound).le_addBound (PolyBound.const 1) n
      simp only [PolyBound.eval_const] at hb
      omega
    have hmul := Nat.mul_le_mul_left (p.eval n) h2t
    have hmb := p.le_mulBound ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)) n
    simp only [Nat.add_sub_cancel]
    omega
  | fewPVsUPk k M =>
    dsimp only [DiagTask.targetCount, DiagTask.machine, DiagTask.threshPoly] at hlt ⊢
    have h2t : 2 * M.tBound.eval n + 1 ≤
        ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)).eval n := by
      have ha := M.tBound.le_addBound M.tBound n
      have hb := (M.tBound.addBound M.tBound).le_addBound (PolyBound.const 1) n
      simp only [PolyBound.eval_const] at hb
      omega
    have hmul := Nat.mul_le_mul_left (k + 1) h2t
    have hmb := (PolyBound.const (k + 1)).le_mulBound
      ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)) n
    simp only [PolyBound.eval_const] at hmb
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    omega
  | coNPDefeat M =>
    simpa [DiagTask.threshPoly] using hlt
  | upkStep k M =>
    dsimp only [DiagTask.targetCount, DiagTask.machine, DiagTask.threshPoly] at hlt ⊢
    have h2t : 2 * M.tBound.eval n + 1 ≤
        ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)).eval n := by
      have ha := M.tBound.le_addBound M.tBound n
      have hb := (M.tBound.addBound M.tBound).le_addBound (PolyBound.const 1) n
      simp only [PolyBound.eval_const] at hb
      omega
    have hmul := Nat.mul_le_mul_left (k + 1) h2t
    have hmb := (PolyBound.const (k + 1)).le_mulBound
      ((M.tBound.addBound M.tBound).addBound (PolyBound.const 1)) n
    simp only [PolyBound.eval_const] at hmb
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    omega

/-- Positive-band adversary step: given base oracle `O` that is `false` on all strings
`bandTag b ++ w` (`|w| = n`), machine `M`, and `m ≥ 1` with
`(m - 1) * (2 * M.tBound.eval n + 1) < 2 ^ n`, selects a subset `S ⊆ wordsOfLenFinset n` of size
`S.card ≤ m` such that on `O' = oracleInsertSet O (S.image (bandTag b ++ ·))`, either `M`
disagrees with `bandLang b O'` on `1^n` OR `m ≤ accPaths M O' 1^n`. -/
private theorem positive_band_adversary_exists
    (O : Word → Bool) (b : Nat) (M : NondetOracleProg) (m n : Nat)
    (hm : 1 ≤ m)
    (hO_zero : ∀ w : Word, w.length = n → O (bandTag b ++ w) = false)
    (hdom : (m - 1) * (2 * M.tBound.eval n + 1) < 2 ^ n) :
    ∃ S : Finset Word,
      S ⊆ wordsOfLenFinset n ∧ S.card ≤ m ∧
      let O' := oracleInsertSet O (S.image (bandTag b ++ ·))
      let x := List.replicate n true
      (¬ (bandLang b O' x = true ↔ 0 < accPaths M O' x)) ∨ m ≤ accPaths M O' x := by
  let x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  by_cases hbase : 0 < accPaths M O x
  · -- Case 1: `M` already accepts `1^n` on `O` -> plant nothing (`S = ∅`).
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le m, Or.inl ?_⟩
    intro hiff
    have hmem : bandLang b O x = true := by
      have hO' : oracleInsertSet O ((∅ : Finset Word).image (bandTag b ++ ·)) = O := by
        funext z; simp [oracleInsertSet]
      rw [hO'] at hiff
      exact hiff.mpr hbase
    obtain ⟨w, hwl, hAw⟩ := (bandLang_ones_iff b O n).mp hmem
    have h0 := hO_zero w hwl
    rw [h0] at hAw
    cases hAw
  · have hbase0 : accPaths M O x = 0 := Nat.eq_zero_of_not_pos hbase
    by_cases hsingle : ∃ w ∈ wordsOfLenFinset n,
        accPaths M (oracleInsert O (bandTag b ++ w)) x = 0
    · -- Case 2: some singleton `{w}` is rejected by `M` -> plant `{w}`.
      obtain ⟨w, hw, hrej⟩ := hsingle
      refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, by simpa using hm, Or.inl ?_⟩
      intro hiff
      have hO' : oracleInsertSet O (({w} : Finset Word).image (bandTag b ++ ·)) =
          oracleInsert O (bandTag b ++ w) := by
        funext z; simp [oracleInsertSet, oracleInsert]
      rw [hO'] at hiff
      have hbl : bandLang b (oracleInsert O (bandTag b ++ w)) x = true := by
        rw [bandLang_ones_iff]
        exact ⟨w, mem_wordsOfLenFinset.mp hw, by simp [oracleInsert]⟩
      have hpos := hiff.mp hbl
      dsimp only [x] at hrej
      omega
    · -- Case 3: every singleton is accepted -> apply `beig89_k_path_covering_obstruction`!
      push Not at hsingle
      let C : Finset Word := (wordsOfLenFinset n).image (bandTag b ++ ·)
      have hinj : Function.Injective (fun w : Word => bandTag b ++ w) :=
        fun _ _ h => (bandTag_append_injective h).2
      have hCcard : C.card = 2 ^ n := by
        rw [Finset.card_image_of_injective _ hinj, card_wordsOfLenFinset]
      have hdomC : (m - 1) * (2 * M.tBound.eval x.length + 1) < C.card := by
        rw [hxlen, hCcard]; exact hdom
      have haccC : ∀ q ∈ C, 0 < accPaths M (oracleInsert O q) x := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
        exact Nat.pos_of_ne_zero (hsingle w hw)
      obtain ⟨S_tag, hS_tag_sub, hS_tag_card, hacc_ge⟩ :=
        beig89_k_path_covering_obstruction O M x C m hdomC hbase0 haccC
      let S : Finset Word := (wordsOfLenFinset n).filter (fun w => bandTag b ++ w ∈ S_tag)
      have hS_img : S.image (bandTag b ++ ·) = S_tag := by
        ext q
        simp only [Finset.mem_image, S, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨_, hq⟩, rfl⟩; exact hq
        · intro hq
          rcases Finset.mem_image.mp (hS_tag_sub hq) with ⟨w, hw, rfl⟩
          exact ⟨w, ⟨hw, hq⟩, rfl⟩
      have hS_card : S.card = m := by
        have h1 : (S.image (bandTag b ++ ·)).card = S.card :=
          Finset.card_image_of_injective _ hinj
        rw [← h1, hS_img, hS_tag_card]
      refine ⟨S, Finset.filter_subset _ _, le_of_eq hS_card, Or.inr ?_⟩
      simpa [hS_img] using hacc_ge

/-- Band-2 (`co-NP` defeat) adversary step: given base oracle `O` that is `false` on all strings
`bandTag 2 ++ w` (`|w| = n`), and machine `M` with `M.tBound.eval n < 2 ^ n`, selects a subset
`S ⊆ wordsOfLenFinset n` of size `S.card ≤ 1` such that on
`O' = oracleInsertSet O (S.image (bandTag 2 ++ ·))`, `M` disagrees with `coBandLang 2 O'` on `1^n`. -/
private theorem coNP_band_adversary_exists
    (O : Word → Bool) (M : NondetOracleProg) (n : Nat)
    (hO_zero : ∀ w : Word, w.length = n → O (bandTag 2 ++ w) = false)
    (hdom : M.tBound.eval n < 2 ^ n) :
    ∃ S : Finset Word,
      S ⊆ wordsOfLenFinset n ∧ S.card ≤ 1 ∧
      let O' := oracleInsertSet O (S.image (bandTag 2 ++ ·))
      let x := List.replicate n true
      ¬ (coBandLang 2 O' x = true ↔ 0 < accPaths M O' x) := by
  let x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  by_cases hbase : 0 < accPaths M O x
  · -- `M` accepts `1^n` on `O` via some witness `u`; pick an unqueried `w ∈ {0, 1}^n`.
    obtain ⟨u, hul, hua⟩ := (accPaths_pos_iff M O x).mp hbase
    let queried : Finset Word :=
      (wordsOfLenFinset n).filter (fun w => bandTag 2 ++ w ∈ M.queriesOn O x u)
    have hq_le : queried.card ≤ M.tBound.eval n := by
      have hinj : Function.Injective (fun w : Word => bandTag 2 ++ w) :=
        fun _ _ h => (bandTag_append_injective h).2
      calc queried.card
          = (queried.image (bandTag 2 ++ ·)).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (M.queriesOn O x u).toFinset.card := by
              apply Finset.card_le_card
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
              exact List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2
        _ ≤ (M.queriesOn O x u).length := List.toFinset_card_le _
        _ ≤ M.tBound.eval x.length := M.queriesOn_length_le O x u
        _ = M.tBound.eval n := by rw [hxlen]
    have hdiff_pos : 0 < (wordsOfLenFinset n \ queried).card := by
      have hsub : queried ⊆ wordsOfLenFinset n := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_wordsOfLenFinset]
      omega
    obtain ⟨w, hw_diff⟩ := Finset.card_pos.mp hdiff_pos
    have hw_mem : w ∈ wordsOfLenFinset n := (Finset.mem_sdiff.mp hw_diff).1
    have hw_notq : bandTag 2 ++ w ∉ M.queriesOn O x u := by
      intro hm
      exact (Finset.mem_sdiff.mp hw_diff).2 (Finset.mem_filter.mpr ⟨hw_mem, hm⟩)
    refine ⟨{w}, Finset.singleton_subset_iff.mpr hw_mem, by simp, ?_⟩
    dsimp only
    intro hiff
    let O' := oracleInsertSet O (({w} : Finset Word).image (bandTag 2 ++ ·))
    have hcongr : M.run O' x u = M.run O x u := by
      apply M.run_oracle_congr
      intro q hq
      have hne : q ≠ bandTag 2 ++ w := fun h => hw_notq (h ▸ hq)
      simp [O', oracleInsertSet, hne]
    have hacc' : 0 < accPaths M O' x := by
      rw [accPaths_pos_iff]
      refine ⟨u, hul, ?_⟩
      unfold NondetOracleProg.acceptsPath
      rw [hcongr]
      exact hua
    have hco : coBandLang 2 O' x = true := hiff.mpr hacc'
    have hbl : bandLang 2 O' x = true := by
      rw [bandLang_ones_iff]
      exact ⟨w, mem_wordsOfLenFinset.mp hw_mem, by simp [O', oracleInsertSet]⟩
    simp [coBandLang, hbl] at hco
  · -- `M` rejects `1^n` on `O` -> plant nothing (`S = ∅`).
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le 1, ?_⟩
    dsimp only
    intro hiff
    have hO' : oracleInsertSet O ((∅ : Finset Word).image (bandTag 2 ++ ·)) = O := by
      funext z; simp [oracleInsertSet]
    rw [hO'] at hiff
    have hnotbl : bandLang 2 O x = false := by
      apply Bool.eq_false_iff.mpr
      intro hbl
      obtain ⟨w, hwl, hAw⟩ := (bandLang_ones_iff 2 O n).mp hbl
      have h0 := hO_zero w hwl
      rw [h0] at hAw
      cases hAw
    have hco : coBandLang 2 O x = true := by simp [coBandLang, hnotbl]
    exact hbase (hiff.mp hco)

/-- Chosen stage witness length for stage `s` given previous barrier `bar`. -/
def stageLen (T : DiagTask) (bar : Nat) : Nat :=
  max bar T.minLen

/-- Unified single-stage adversary existence across all four task families. -/
private theorem stage_adversary_exists (prev : StageState) (T : DiagTask)
    (hzero : ∀ w : Word, w.length = stageLen T prev.barrier →
      prev.oracle (bandTag T.band ++ w) = false) :
    let n := stageLen T prev.barrier
    ∃ S : Finset Word,
      S ⊆ wordsOfLenFinset n ∧ S.card ≤ T.targetCount n ∧
      let O' := oracleInsertSet prev.oracle (S.image (bandTag T.band ++ ·))
      let x := List.replicate n true
      match T with
      | .coNPDefeat M =>
          ¬ (coBandLang 2 O' x = true ↔ 0 < accPaths M O' x)
      | _ =>
          (¬ (bandLang T.band O' x = true ↔ 0 < accPaths T.machine O' x)) ∨
          T.targetCount n ≤ accPaths T.machine O' x := by
  have hmin : T.minLen ≤ stageLen T prev.barrier := le_max_right _ _
  have hdom := T.thresh_lt_two_pow hmin
  cases T with
  | coNPDefeat M =>
    exact coNP_band_adversary_exists prev.oracle M (stageLen (.coNPDefeat M) prev.barrier)
      hzero hdom
  | npVsFewP M p =>
    exact positive_band_adversary_exists prev.oracle 0 M
      (p.eval (stageLen (.npVsFewP M p) prev.barrier) + 1)
      (stageLen (.npVsFewP M p) prev.barrier) (Nat.succ_pos _) hzero hdom
  | fewPVsUPk k M =>
    exact positive_band_adversary_exists prev.oracle 1 M
      (k + 2) (stageLen (.fewPVsUPk k M) prev.barrier) (by omega) hzero hdom
  | upkStep k M =>
    exact positive_band_adversary_exists prev.oracle (k + 3) M
      (k + 2) (stageLen (.upkStep k M) prev.barrier) (by omega) hzero hdom

/-- Chosen finite witness set `S ⊆ wordsOfLenFinset n` planted at one stage. -/
noncomputable def stageWitnessSet (prev : StageState) (T : DiagTask) : Finset Word :=
  open Classical in
  if hzero : ∀ w : Word, w.length = stageLen T prev.barrier →
      prev.oracle (bandTag T.band ++ w) = false then
    Classical.choose (stage_adversary_exists prev T hzero)
  else ∅

/-- Stage-adversary guarantee for `stageWitnessSet prev T` whenever `prev.oracle` vanishes on
`(T.band, n)`. -/
theorem stageWitnessSet_adversary_spec (prev : StageState) (T : DiagTask)
    (hzero : ∀ w : Word, w.length = stageLen T prev.barrier →
      prev.oracle (bandTag T.band ++ w) = false) :
    let n := stageLen T prev.barrier
    let O' := oracleInsertSet prev.oracle
      ((stageWitnessSet prev T).image (bandTag T.band ++ ·))
    let x := List.replicate n true
    match T with
    | .coNPDefeat M =>
        ¬ (coBandLang 2 O' x = true ↔ 0 < accPaths M O' x)
    | _ =>
        (¬ (bandLang T.band O' x = true ↔ 0 < accPaths T.machine O' x)) ∨
        T.targetCount n ≤ accPaths T.machine O' x := by
  classical
  have hS : stageWitnessSet prev T = Classical.choose (stage_adversary_exists prev T hzero) := by
    unfold stageWitnessSet
    split_ifs
    rfl
  dsimp only
  rw [hS]
  exact (Classical.choose_spec (stage_adversary_exists prev T hzero)).2.2

/-- One step of the unified diagonalization recursion. -/
noncomputable def stepStage (prev : StageState) (T : DiagTask) : StageState :=
  let n := stageLen T prev.barrier
  let S := stageWitnessSet prev T
  let nextOracle := oracleInsertSet prev.oracle (S.image (bandTag T.band ++ ·))
  let nextBar := max (T.band + 1 + n + 1) (T.machine.queryHorizon n + 1)
  ⟨nextOracle, max (prev.barrier + 1) nextBar⟩

/-- Stage-`s` state of the unified oracle construction. -/
noncomputable def stageState : Nat → StageState
  | 0 => ⟨fun _ => false, 0⟩
  | s + 1 => stepStage (stageState s) (decodeTask s)

/-- **The Unified Beigel (1989) Separating Oracle `A*` (`unifiedOracle`):**
Evaluates each string `q` at stage `|q| + 1`, by which time the length barrier strictly exceeds
`|q|` and all future stages leave `q` invariant. -/
noncomputable def unifiedOracle (q : Word) : Bool :=
  (stageState (q.length + 1)).oracle q

/-- Strictly increasing barrier invariant: `(stageState s).barrier < (stageState (s + 1)).barrier`. -/
theorem stageState_barrier_lt_succ (s : Nat) :
    (stageState s).barrier < (stageState (s + 1)).barrier := by
  simp only [stageState, stepStage]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- Monotonicity of stage barriers. -/
theorem stageState_barrier_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    (stageState s₁).barrier ≤ (stageState s₂).barrier := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (stageState_barrier_lt_succ _))

/-- Linear growth lower bound: `s ≤ (stageState s).barrier`. -/
theorem le_stageState_barrier (s : Nat) : s ≤ (stageState s).barrier := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := stageState_barrier_lt_succ k
    omega

/-- Invariant: `stageWitnessSet` only contains words of exact length `stageLen T prev.barrier`,
and its cardinality is at most `T.targetCount (stageLen T prev.barrier)`. -/
private theorem stageWitnessSet_subset_and_card (prev : StageState) (T : DiagTask) :
    stageWitnessSet prev T ⊆ wordsOfLenFinset (stageLen T prev.barrier) ∧
    (stageWitnessSet prev T).card ≤ T.targetCount (stageLen T prev.barrier) := by
  classical
  unfold stageWitnessSet
  split_ifs with hzero
  · have hs := Classical.choose_spec (stage_adversary_exists prev T hzero)
    exact ⟨hs.1, hs.2.1⟩
  · exact ⟨Finset.empty_subset _, Nat.zero_le _⟩

/-- Every string planted at stage `s` has exact length `(decodeTask s).band + 1 + n_s`
(which is strictly between `(stageState s).barrier` and `(stageState (s + 1)).barrier`). -/
theorem stageState_zero_above_barrier (s : Nat) :
    ∀ q : Word, (stageState s).barrier ≤ q.length → (stageState s).oracle q = false := by
  induction s with
  | zero =>
    intro q _; rfl
  | succ k ih =>
    intro q hq
    simp only [stageState, stepStage, oracleInsertSet] at hq ⊢
    have hbar_le : (stageState k).barrier ≤ q.length := by
      have hlt := stageState_barrier_lt_succ k
      simp only [stageState, stepStage] at hlt
      omega
    have hnot : q ∉ (stageWitnessSet (stageState k) (decodeTask k)).image
        (bandTag (decodeTask k).band ++ ·) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
      have hwlen : w.length = stageLen (decodeTask k) (stageState k).barrier :=
        mem_wordsOfLenFinset.mp ((stageWitnessSet_subset_and_card _ _).1 hw)
      have hqlen : (bandTag (decodeTask k).band ++ w).length =
          (decodeTask k).band + 1 + stageLen (decodeTask k) (stageState k).barrier := by
        simp [hwlen]
      have hbar_ge : (decodeTask k).band + 1 +
          stageLen (decodeTask k) (stageState k).barrier + 1 ≤
          max ((stageState k).barrier + 1)
            (max ((decodeTask k).band + 1 +
              stageLen (decodeTask k) (stageState k).barrier + 1)
              ((decodeTask k).machine.queryHorizon
                (stageLen (decodeTask k) (stageState k).barrier) + 1)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    simp [hnot, ih q hbar_le]

/-- Stage stability: once `q.length < (stageState s₁).barrier`, no subsequent stage `s₂ ≥ s₁`
ever changes the oracle bit on `q`. -/
theorem stageState_oracle_stable {s₁ s₂ : Nat} (hle : s₁ ≤ s₂) {q : Word}
    (hq : q.length < (stageState s₁).barrier) :
    (stageState s₂).oracle q = (stageState s₁).oracle q := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hq_m : q.length < (stageState m).barrier :=
      lt_of_lt_of_le hq (stageState_barrier_mono hm)
    have hnot : q ∉ (stageWitnessSet (stageState m) (decodeTask m)).image
        (bandTag (decodeTask m).band ++ ·) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
      have hwlen : w.length = stageLen (decodeTask m) (stageState m).barrier :=
        mem_wordsOfLenFinset.mp ((stageWitnessSet_subset_and_card _ _).1 hw)
      have hn_ge : (stageState m).barrier ≤ stageLen (decodeTask m) (stageState m).barrier :=
        le_max_left _ _
      simp only [List.length_append, bandTag_length, hwlen] at hq_m
      omega
    simp only [stageState, stepStage, oracleInsertSet, hnot, ↓reduceIte]
    exact ih

/-- The limit oracle `unifiedOracle` agrees with `(stageState s).oracle` on every word of length
strictly less than `(stageState s).barrier`. -/
theorem unifiedOracle_eq_stage (s : Nat) {q : Word} (hq : q.length < (stageState s).barrier) :
    unifiedOracle q = (stageState s).oracle q := by
  unfold unifiedOracle
  rcases le_total s (q.length + 1) with hle | hle
  · exact stageState_oracle_stable hle hq
  · have hq' : q.length < (stageState (q.length + 1)).barrier :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_stageState_barrier (q.length + 1))
    exact (stageState_oracle_stable hle hq').symm

/-- Exact band membership characterization: `unifiedOracle (bandTag b ++ w) = true` (`|w| = n`)
iff there is a stage `s` targeting band `b` at length `stageLen (decodeTask s) (stageState s).barrier = n`
that plants `w`. -/
theorem unifiedOracle_band_true_iff (b : Nat) {w : Word} :
    unifiedOracle (bandTag b ++ w) = true ↔
      ∃ s : Nat, (decodeTask s).band = b ∧
        w ∈ stageWitnessSet (stageState s) (decodeTask s) := by
  constructor
  · intro htrue
    have hlen : ∀ s : Nat, (stageState s).oracle (bandTag b ++ w) = true →
        ∃ t < s, (decodeTask t).band = b ∧
          w ∈ stageWitnessSet (stageState t) (decodeTask t) := by
      intro s
      induction s with
      | zero => intro h; cases h
      | succ k ih =>
        intro h
        simp only [stageState, stepStage, oracleInsertSet] at h
        split_ifs at h with hmem
        · rcases Finset.mem_image.mp hmem with ⟨w', hw', heq⟩
          obtain ⟨hb, hw_eq⟩ := bandTag_append_injective heq
          subst hw_eq
          exact ⟨k, Nat.lt_succ_self k, hb, hw'⟩
        · obtain ⟨t, ht, htb, htw⟩ := ih h
          exact ⟨t, Nat.lt_succ_of_lt ht, htb, htw⟩
    obtain ⟨t, _, htb, htw⟩ := hlen ((bandTag b ++ w).length + 1) htrue
    exact ⟨t, htb, htw⟩
  · rintro ⟨s, htb, htw⟩
    have hwlen : w.length = stageLen (decodeTask s) (stageState s).barrier :=
      mem_wordsOfLenFinset.mp ((stageWitnessSet_subset_and_card _ _).1 htw)
    have hq_lt : (bandTag b ++ w).length < (stageState (s + 1)).barrier := by
      simp only [stageState, stepStage, List.length_append, bandTag_length, hwlen, htb]
      have h1 : (decodeTask s).band + 1 +
          stageLen (decodeTask s) (stageState s).barrier + 1 ≤
          max ((stageState s).barrier + 1)
            (max ((decodeTask s).band + 1 +
              stageLen (decodeTask s) (stageState s).barrier + 1)
              ((decodeTask s).machine.queryHorizon
                (stageLen (decodeTask s) (stageState s).barrier) + 1)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    rw [unifiedOracle_eq_stage (s + 1) hq_lt]
    simp only [stageState, stepStage, oracleInsertSet]
    have hmem : bandTag b ++ w ∈ (stageWitnessSet (stageState s) (decodeTask s)).image
        (bandTag (decodeTask s).band ++ ·) := by
      rw [htb]
      exact Finset.mem_image.mpr ⟨w, htw, rfl⟩
    simp [hmem]

/-- Two stages targeting the same band at the same witness length must be identical, because
`stageLen` strictly increases with `s`. -/
private theorem stageLen_strictMono {s₁ s₂ : Nat} (hlt : s₁ < s₂) :
    stageLen (decodeTask s₁) (stageState s₁).barrier <
      stageLen (decodeTask s₂) (stageState s₂).barrier := by
  have h1 : stageLen (decodeTask s₁) (stageState s₁).barrier < (stageState (s₁ + 1)).barrier := by
    simp only [stageState, stepStage]
    have ha : (decodeTask s₁).band + 1 + stageLen (decodeTask s₁) (stageState s₁).barrier + 1 ≤
        max ((stageState s₁).barrier + 1)
          (max ((decodeTask s₁).band + 1 + stageLen (decodeTask s₁) (stageState s₁).barrier + 1)
            ((decodeTask s₁).machine.queryHorizon
              (stageLen (decodeTask s₁) (stageState s₁).barrier) + 1)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have h2 : (stageState (s₁ + 1)).barrier ≤ (stageState s₂).barrier :=
    stageState_barrier_mono hlt
  have h3 : (stageState s₂).barrier ≤ stageLen (decodeTask s₂) (stageState s₂).barrier :=
    le_max_left _ _
  omega

/-- Witness-count upper bound at any `(b, n)`: if every stage targeting band `b` at length `n`
has `targetCount n ≤ B`, then `unifiedOracle` contains at most `B` witnesses on `(b, n)`. -/
private theorem unifiedOracle_band_count_le (b n B : Nat)
    (hB : ∀ s : Nat, (decodeTask s).band = b →
      stageLen (decodeTask s) (stageState s).barrier = n →
      (decodeTask s).targetCount n ≤ B) :
    ((wordsOfLen n).filter (fun w => unifiedOracle (bandTag b ++ w))).length ≤ B := by
  by_cases hex : ∃ s : Nat, (decodeTask s).band = b ∧
      stageLen (decodeTask s) (stageState s).barrier = n
  · obtain ⟨s, hsb, hsn⟩ := hex
    let S := stageWitnessSet (stageState s) (decodeTask s)
    have hsub : ((wordsOfLen n).filter (fun w => unifiedOracle (bandTag b ++ w))).toFinset ⊆ S := by
      intro w hw
      simp only [List.mem_toFinset, List.mem_filter, mem_wordsOfLen] at hw
      obtain ⟨t, htb, htw⟩ := (unifiedOracle_band_true_iff b).mp hw.2
      have htn : stageLen (decodeTask t) (stageState t).barrier = n := by
        have h1 := mem_wordsOfLenFinset.mp ((stageWitnessSet_subset_and_card _ _).1 htw)
        omega
      have hts : t = s := by
        rcases lt_trichotomy t s with hlt | rfl | hgt
        · have := stageLen_strictMono hlt; omega
        · rfl
        · have := stageLen_strictMono hgt; omega
      subst hts
      exact htw
    have hnd : ((wordsOfLen n).filter (fun w => unifiedOracle (bandTag b ++ w))).Nodup :=
      (nodup_wordsOfLen n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    calc (((wordsOfLen n).filter (fun w => unifiedOracle (bandTag b ++ w))).toFinset).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ (decodeTask s).targetCount (stageLen (decodeTask s) (stageState s).barrier) :=
          (stageWitnessSet_subset_and_card _ _).2
      _ = (decodeTask s).targetCount n := by rw [hsn]
      _ ≤ B := hB s hsb hsn
  · have hzero : (wordsOfLen n).filter (fun w => unifiedOracle (bandTag b ++ w)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw htrue
      obtain ⟨s, hsb, hsw⟩ := (unifiedOracle_band_true_iff b).mp htrue
      have hsn : stageLen (decodeTask s) (stageState s).barrier = n := by
        have h1 := mem_wordsOfLenFinset.mp ((stageWitnessSet_subset_and_card _ _).1 hsw)
        have h2 := mem_wordsOfLen.mp hw
        omega
      exact hex ⟨s, hsb, hsn⟩
    rw [hzero]
    exact Nat.zero_le B

/-! ## Section 5: Upper-Bound Memberships & Diagonalization Defeats on `unifiedOracle` -/

/-- `bandLang 2 unifiedOracle ∈ UP_1^{unifiedOracle}`. -/
theorem band2_inUPRel : InUPRel unifiedOracle (bandLang 2 unifiedOracle) := by
  apply bandLang_inUPkRel_of_bound 2 1 unifiedOracle
  intro n
  apply unifiedOracle_band_count_le 2 n 1
  intro s hsb _
  cases hT : decodeTask s with
  | coNPDefeat M => simp [DiagTask.targetCount]
  | npVsFewP M p => simp [hT, DiagTask.band] at hsb
  | fewPVsUPk k M => simp [hT, DiagTask.band] at hsb
  | upkStep k M => simp [hT, DiagTask.band] at hsb

/-- For every `k ≥ 1`, `bandLang (k + 2) unifiedOracle ∈ UP_{k+1}^{unifiedOracle}`. -/
theorem bandUpk_inUPkRel {k : Nat} (hk : 1 ≤ k) :
    InUPkRel (k + 1) unifiedOracle (bandLang (k + 2) unifiedOracle) := by
  apply bandLang_inUPkRel_of_bound (k + 2) (k + 1) unifiedOracle
  intro n
  apply unifiedOracle_band_count_le (k + 2) n (k + 1)
  intro s hsb _
  cases hT : decodeTask s with
  | upkStep j M =>
    simp only [hT, DiagTask.band] at hsb
    simp only [DiagTask.targetCount]
    omega
  | npVsFewP M p => simp [hT, DiagTask.band] at hsb
  | fewPVsUPk j M => simp [hT, DiagTask.band] at hsb
  | coNPDefeat M => simp [hT, DiagTask.band] at hsb; omega

/-- `bandLang 1 unifiedOracle ∈ FewP^{unifiedOracle}` (with linear witness bound `idPoly`). -/
theorem band1_inFewPRel : InFewPRel unifiedOracle (bandLang 1 unifiedOracle) := by
  apply bandLang_inFewPRel_of_bound 1 PolyBound.idPoly unifiedOracle
  intro n
  simp only [PolyBound.eval_idPoly]
  apply unifiedOracle_band_count_le 1 n n
  intro s hsb hsn
  cases hT : decodeTask s with
  | fewPVsUPk k M =>
    simp only [DiagTask.targetCount]
    have hmin : (DiagTask.fewPVsUPk k M).minLen ≤ n := by
      rw [← hsn, hT]; exact le_max_right _ _
    simp only [DiagTask.minLen] at hmin
    omega
  | npVsFewP M p => simp [hT, DiagTask.band] at hsb
  | coNPDefeat M => simp [hT, DiagTask.band] at hsb
  | upkStep k M => simp [hT, DiagTask.band] at hsb

/-- `bandLang 0 unifiedOracle ∈ NP^{unifiedOracle}`. -/
theorem band0_inNPRel : InNPRel unifiedOracle (bandLang 0 unifiedOracle) :=
  bandLang_inNPRel 0 unifiedOracle

/-- Helper: at stage `s`, `unifiedOracle` agrees with `(stageState (s + 1)).oracle` on both
`accPaths M _ 1^{n_s}` and `bandLang b _ 1^{n_s}`. -/
private theorem stage_agreement_with_unified (s : Nat) :
    let T := decodeTask s
    let n := stageLen T (stageState s).barrier
    let x := List.replicate n true
    accPaths T.machine unifiedOracle x = accPaths T.machine (stageState (s + 1)).oracle x ∧
    bandLang T.band unifiedOracle x = bandLang T.band (stageState (s + 1)).oracle x := by
  intro T n x
  have hxlen : x.length = n := List.length_replicate
  have hbar_h : T.machine.queryHorizon n < (stageState (s + 1)).barrier := by
    simp only [stageState, stepStage]
    have h1 : T.machine.queryHorizon n + 1 ≤
        max ((stageState s).barrier + 1)
          (max (T.band + 1 + n + 1) (T.machine.queryHorizon n + 1)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    change T.machine.queryHorizon n < max ((stageState s).barrier + 1)
      (max (T.band + 1 + n + 1) (T.machine.queryHorizon n + 1))
    omega
  have hbar_b : T.band + 1 + n < (stageState (s + 1)).barrier := by
    simp only [stageState, stepStage]
    have h1 : T.band + 1 + n + 1 ≤
        max ((stageState s).barrier + 1)
          (max (T.band + 1 + n + 1) (T.machine.queryHorizon n + 1)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    change T.band + 1 + n < max ((stageState s).barrier + 1)
      (max (T.band + 1 + n + 1) (T.machine.queryHorizon n + 1))
    omega
  refine ⟨?_, ?_⟩
  · apply accPaths_congr_horizon
    intro q hq
    rw [hxlen] at hq
    exact unifiedOracle_eq_stage (s + 1) (lt_of_le_of_lt hq hbar_h)
  · apply Bool.eq_iff_iff.mpr
    rw [bandLang_ones_iff, bandLang_ones_iff]
    constructor <;> rintro ⟨w, hwl, hAw⟩
    · refine ⟨w, hwl, ?_⟩
      have hql : (bandTag T.band ++ w).length < (stageState (s + 1)).barrier := by
        simp [hwl]; omega
      rwa [unifiedOracle_eq_stage (s + 1) hql] at hAw
    · refine ⟨w, hwl, ?_⟩
      have hql : (bandTag T.band ++ w).length < (stageState (s + 1)).barrier := by
        simp [hwl]; omega
      rwa [unifiedOracle_eq_stage (s + 1) hql]

/-- Helper proving the `hzero` precondition holds at every stage `s`. -/
private theorem stage_hzero (s : Nat) :
    ∀ w : Word, w.length = stageLen (decodeTask s) (stageState s).barrier →
      (stageState s).oracle (bandTag (decodeTask s).band ++ w) = false := by
  intro w hw
  apply stageState_zero_above_barrier s
  have h1 : (stageState s).barrier ≤ stageLen (decodeTask s) (stageState s).barrier :=
    le_max_left _ _
  simp only [List.length_append, bandTag_length, hw]
  omega

/-- `coBandLang 2 unifiedOracle ∉ NP^{unifiedOracle}` (defeating every `NP`, `FewP`, `UP_k`, and
`P` machine simultaneously!). -/
theorem coBand2_not_inNPRel : ¬ InNPRel unifiedOracle (coBandLang 2 unifiedOracle) := by
  rintro ⟨M, hdec⟩
  let T := DiagTask.coNPDefeat M
  let s := encodeTask T
  have hTs : decodeTask s = T := decodeTask_encodeTask T
  let n := stageLen T (stageState s).barrier
  let x := List.replicate n true
  have hzero : ∀ w : Word, w.length = stageLen T (stageState s).barrier →
      (stageState s).oracle (bandTag T.band ++ w) = false := by
    simpa [hTs] using stage_hzero s
  have hspec := stageWitnessSet_adversary_spec (stageState s) T hzero
  have hstage_eq : (stageState (s + 1)).oracle =
      oracleInsertSet (stageState s).oracle
        ((stageWitnessSet (stageState s) T).image (bandTag T.band ++ ·)) := by
    simp only [stageState, stepStage, hTs]
  obtain ⟨hacc_eq, hbl_eq⟩ := stage_agreement_with_unified s
  simp only [hTs, T, DiagTask.machine, DiagTask.band] at hacc_eq hbl_eq hstage_eq hspec
  have hdec_x := hdec x
  change coBandLang 2 unifiedOracle x = true ↔ 0 < accPaths M unifiedOracle x at hdec_x
  have hco_eq : coBandLang 2 unifiedOracle x = coBandLang 2 (stageState (s + 1)).oracle x := by
    dsimp only [coBandLang, x, n, T]
    rw [hbl_eq]
  dsimp only [x, n, T] at hdec_x hco_eq
  rw [hco_eq, hacc_eq, hstage_eq] at hdec_x
  exact hspec hdec_x

/-- `bandLang 2 unifiedOracle ∉ P^{unifiedOracle}` (follows immediately from `P` closure under
complement and `coBand2_not_inNPRel`). -/
theorem band2_not_inPRel : ¬ InPRel unifiedOracle (bandLang 2 unifiedOracle) := by
  intro hP
  have hcoP : InPRel unifiedOracle (coBandLang 2 unifiedOracle) := inPRel_compl hP
  exact coBand2_not_inNPRel
    (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel (inPRel_subset_inUPRel hcoP)))

/-- For every `k ≥ 1`, `bandLang (k + 2) unifiedOracle ∉ UP_k^{unifiedOracle}`. -/
theorem bandUpk_not_inUPkRel {k : Nat} (hk : 1 ≤ k) :
    ¬ InUPkRel k unifiedOracle (bandLang (k + 2) unifiedOracle) := by
  rintro ⟨M, hdec, hbound⟩
  let j := k - 1
  have hj3 : j + 3 = k + 2 := by omega
  let T := DiagTask.upkStep j M
  let s := encodeTask T
  have hTs : decodeTask s = T := decodeTask_encodeTask T
  let n := stageLen T (stageState s).barrier
  let x := List.replicate n true
  have hzero : ∀ w : Word, w.length = stageLen T (stageState s).barrier →
      (stageState s).oracle (bandTag T.band ++ w) = false := by
    simpa [hTs] using stage_hzero s
  have hspec := stageWitnessSet_adversary_spec (stageState s) T hzero
  have hstage_eq : (stageState (s + 1)).oracle =
      oracleInsertSet (stageState s).oracle
        ((stageWitnessSet (stageState s) T).image (bandTag T.band ++ ·)) := by
    simp only [stageState, stepStage, hTs]
  obtain ⟨hacc_eq, hbl_eq⟩ := stage_agreement_with_unified s
  simp only [hTs, T, DiagTask.machine, DiagTask.band, DiagTask.targetCount]
      at hacc_eq hbl_eq hstage_eq hspec
  rcases hspec with hdis | hmany
  · apply hdis
    have hdec_x := hdec x
    dsimp only [x, n, T] at hdec_x
    rw [← hj3] at hdec_x
    rwa [hbl_eq, hacc_eq, hstage_eq] at hdec_x
  · have hb := hbound x
    dsimp only [x, n, T] at hb
    rw [hacc_eq, hstage_eq] at hb
    omega

/-- For every `k ≥ 1`, `bandLang 1 unifiedOracle ∉ UP_k^{unifiedOracle}`. -/
theorem band1_not_inUPkRel {k : Nat} (hk : 1 ≤ k) :
    ¬ InUPkRel k unifiedOracle (bandLang 1 unifiedOracle) := by
  rintro ⟨M, hdec, hbound⟩
  let j := k - 1
  let T := DiagTask.fewPVsUPk j M
  let s := encodeTask T
  have hTs : decodeTask s = T := decodeTask_encodeTask T
  let n := stageLen T (stageState s).barrier
  let x := List.replicate n true
  have hzero : ∀ w : Word, w.length = stageLen T (stageState s).barrier →
      (stageState s).oracle (bandTag T.band ++ w) = false := by
    simpa [hTs] using stage_hzero s
  have hspec := stageWitnessSet_adversary_spec (stageState s) T hzero
  have hstage_eq : (stageState (s + 1)).oracle =
      oracleInsertSet (stageState s).oracle
        ((stageWitnessSet (stageState s) T).image (bandTag T.band ++ ·)) := by
    simp only [stageState, stepStage, hTs]
  obtain ⟨hacc_eq, hbl_eq⟩ := stage_agreement_with_unified s
  simp only [hTs, T, DiagTask.machine, DiagTask.band, DiagTask.targetCount]
      at hacc_eq hbl_eq hstage_eq hspec
  rcases hspec with hdis | hmany
  · apply hdis
    have hdec_x := hdec x
    dsimp only [x, n, T] at hdec_x
    rwa [hbl_eq, hacc_eq, hstage_eq] at hdec_x
  · have hb := hbound x
    dsimp only [x, n, T] at hb
    rw [hacc_eq, hstage_eq] at hb
    omega

/-- `bandLang 0 unifiedOracle ∉ FewP^{unifiedOracle}`. -/
theorem band0_not_inFewPRel : ¬ InFewPRel unifiedOracle (bandLang 0 unifiedOracle) := by
  rintro ⟨M, p, hdec, hbound⟩
  let T := DiagTask.npVsFewP M p
  let s := encodeTask T
  have hTs : decodeTask s = T := decodeTask_encodeTask T
  let n := stageLen T (stageState s).barrier
  let x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  have hzero : ∀ w : Word, w.length = stageLen T (stageState s).barrier →
      (stageState s).oracle (bandTag T.band ++ w) = false := by
    simpa [hTs] using stage_hzero s
  have hspec := stageWitnessSet_adversary_spec (stageState s) T hzero
  have hstage_eq : (stageState (s + 1)).oracle =
      oracleInsertSet (stageState s).oracle
        ((stageWitnessSet (stageState s) T).image (bandTag T.band ++ ·)) := by
    simp only [stageState, stepStage, hTs]
  obtain ⟨hacc_eq, hbl_eq⟩ := stage_agreement_with_unified s
  simp only [hTs, T, DiagTask.machine, DiagTask.band, DiagTask.targetCount]
      at hacc_eq hbl_eq hstage_eq hspec
  rcases hspec with hdis | hmany
  · apply hdis
    have hdec_x := hdec x
    dsimp only [x, n, T] at hdec_x
    rwa [hbl_eq, hacc_eq, hstage_eq] at hdec_x
  · have hb := hbound x
    rw [hxlen] at hb
    dsimp only [x, n, T] at hb
    rw [hacc_eq, hstage_eq] at hb
    omega

/-! ## Section 6: Flagship Relativized Separation Theorems (Beigel 1989) -/

/-- **Flagship Theorem 1 (Beigel 1989 — Unified Oracle Strict `UP_k` / `FewP` / `NP` Hierarchy
and Co-Class Separations, `beig89_unified_oracle_strict_up_hierarchy`):**
There exists a single unified oracle `A*` (`unifiedOracle`) relative to which simultaneously:
1. `P^{A*} ⊊ UP_1^{A*}` (`bandLang 2 A* ∈ UP_1^{A*} \ P^{A*}`);
2. For every `k ≥ 1`, `UP_k^{A*} ⊊ UP_{k+1}^{A*}` (`bandLang (k + 2) A* ∈ UP_{k+1}^{A*} \ UP_k^{A*}`);
3. `FewP^{A*} ⊊ NP^{A*}` (`bandLang 0 A* ∈ NP^{A*} \ FewP^{A*}`);
4. For every `k ≥ 1`, `UP_k^{A*} ≠ co-UP_k^{A*}` (a language in `UP_1^{A*} ⊆ UP_k^{A*}` whose
   complement lies outside `NP^{A*}`, hence outside `UP_k^{A*}`);
5. `FewP^{A*} ≠ co-FewP^{A*}` (the same language lies in `FewP^{A*}` with complement outside
   `FewP^{A*}`). -/
theorem beig89_unified_oracle_strict_up_hierarchy :
    ∃ A : Word → Bool,
      (∃ L : Word → Bool, InUPRel A L ∧ ¬ InPRel A L) ∧
      (∀ k : Nat, 1 ≤ k → ∃ L : Word → Bool, InUPkRel (k + 1) A L ∧ ¬ InUPkRel k A L) ∧
      (∃ L : Word → Bool, InNPRel A L ∧ ¬ InFewPRel A L) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ L : Word → Bool, InUPkRel k A L ∧ ¬ InUPkRel k A (fun x => !L x)) ∧
      (∃ L : Word → Bool, InFewPRel A L ∧ ¬ InFewPRel A (fun x => !L x)) := by
  refine ⟨unifiedOracle, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨bandLang 2 unifiedOracle, band2_inUPRel, band2_not_inPRel⟩
  · intro k hk
    exact ⟨bandLang (k + 2) unifiedOracle, bandUpk_inUPkRel hk, bandUpk_not_inUPkRel hk⟩
  · exact ⟨bandLang 0 unifiedOracle, band0_inNPRel, band0_not_inFewPRel⟩
  · intro k hk
    refine ⟨bandLang 2 unifiedOracle, inUPkRel_mono hk band2_inUPRel, fun hco => ?_⟩
    exact coBand2_not_inNPRel (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel hco))
  · refine ⟨bandLang 2 unifiedOracle, inUPkRel_subset_inFewPRel band2_inUPRel, fun hco => ?_⟩
    exact coBand2_not_inNPRel (inFewPRel_subset_inNPRel hco)

/-- **Flagship Theorem 2 (Beigel 1989 — `FewP` Strictly Above `⋃_{k ≥ 1} UP_k`,
`beig89_fewp_strictly_above_union_upk`):**
Relative to the exact same unified oracle `A* = unifiedOracle`, there exists a single language
`L = bandLang 1 A*` in `FewP^{A*}` (with at most `|x|` accepting paths on every input `x`) that
escapes `UP_k^{A*}` for **every** constant `k ≥ 1` simultaneously (`FewP^{A*} ⊄ ⋃_{k ≥ 1} UP_k^{A*}`). -/
theorem beig89_fewp_strictly_above_union_upk :
    ∃ L : Word → Bool,
      InFewPRel unifiedOracle L ∧ ∀ k : Nat, 1 ≤ k → ¬ InUPkRel k unifiedOracle L :=
  ⟨bandLang 1 unifiedOracle, band1_inFewPRel, fun _ hk => band1_not_inUPkRel hk⟩

end PNP.Beig89
