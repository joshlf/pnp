/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Karp–Rabin (1987) Rolling-Hash Fingerprinting Core

Core definitions and exact correctness theorems for the radix-`B` polynomial rolling-hash
fingerprinting algorithm of Richard M. Karp and Michael O. Rabin,
*"Efficient randomized pattern-matching algorithms"*, *IBM Journal of Research and Development*
31(2):249–260 (1987), `doi:10.1147/rd.312.0249`.

## Main Definitions & Results

1. **Radix-`B` Integer Encoding (`wordVal`, `binWordVal`):**
   - `wordVal B w` evaluates a string `w : List (Fin B)` in big-endian base `B` via Horner's rule.
   - `wordVal_lt_pow`: `wordVal B w < B ^ w.length` for every `w : List (Fin B)` (`B ≥ 1`).
   - `wordVal_inj_of_length_eq`: fixed-length strings are encoded injectively into `ℕ`.
   - `binWordVal` specializes to binary strings `List Bool` over radix `B = 2`.
2. **Modular Polynomial Fingerprint (`fingerprint`):**
   - `fingerprint B p w := wordVal B w % p`, satisfying `fingerprint_eq_iff_modEq`.
3. **Exact `O(1)` Rolling-Hash Recurrence (`rollingNext`):**
   - `rollingNext B p h_prev b_out b_in powHigh` updates a sliding window fingerprint in constant
     arithmetic work using `Nat`-safe modular subtraction.
   - `rollingNext_eq_fingerprint` and `rollingNext_window_eq_fingerprint`: every rolling-hash step
     agrees identically with the from-scratch modular polynomial fingerprint.
4. **Streaming Rolling-Hash Scanners (`krScanMonteCarlo`, `krScanLasVegas`):**
   - Both scanners maintain only the rolling fingerprint register (recomputing `rollingNext` at each
     slide without re-hashing the window from scratch).
   - `krScanMonteCarlo_complete`: zero false negatives — every true occurrence of `P` in `T` is
     reported.
   - `krScanLasVegas_iff_occurs`: exact 100% soundness and completeness — `krScanLasVegas` outputs
     precisely the true occurrences of `P` in `T`.
-/

namespace PNP.KR87RollingFingerprintCore

/-! ## Section 1: Radix-`B` Integer Encoding -/

/-- Big-endian radix-`B` integer value of a string `w : List (Fin B)` via Horner's recurrence:
`[] ↦ 0` and `w ++ [d] ↦ B * wordVal B w + d.val`. -/
def wordVal (B : ℕ) (w : List (Fin B)) : ℕ :=
  w.foldl (fun acc d => B * acc + d.val) 0

private theorem foldl_wordVal_shift (B : ℕ) (w : List (Fin B)) (acc : ℕ) :
    w.foldl (fun a d => B * a + d.val) acc = acc * B ^ w.length + wordVal B w := by
  induction w generalizing acc with
  | nil =>
    simp [wordVal]
  | cons d ws ih =>
    simp only [wordVal, List.foldl_cons, List.length_cons]
    rw [ih (B * acc + d.val), ih (B * 0 + d.val)]
    ring

/-- The empty string has radix-`B` value `0`. -/
@[simp]
theorem wordVal_nil (B : ℕ) : wordVal B [] = 0 := rfl

/-- Prepending a digit `d` to `w` adds `d.val * B ^ w.length`. -/
theorem wordVal_cons (B : ℕ) (d : Fin B) (w : List (Fin B)) :
    wordVal B (d :: w) = d.val * B ^ w.length + wordVal B w := by
  unfold wordVal
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact foldl_wordVal_shift B w d.val

/-- Appending a single digit `d` shifts the radix-`B` value left by one digit. -/
theorem wordVal_append_singleton (B : ℕ) (w : List (Fin B)) (d : Fin B) :
    wordVal B (w ++ [d]) = B * wordVal B w + d.val := by
  unfold wordVal
  simp [List.foldl_append]

/-- Concatenating two strings shifts the prefix by `B ^ v.length`. -/
theorem wordVal_append (B : ℕ) (u v : List (Fin B)) :
    wordVal B (u ++ v) = wordVal B u * B ^ v.length + wordVal B v := by
  unfold wordVal
  rw [List.foldl_append]
  exact foldl_wordVal_shift B v (wordVal B u)

/-- Every length-`m` string over `Fin B` encodes to a natural number strictly below `B ^ m`. -/
theorem wordVal_lt_pow (B : ℕ) (w : List (Fin B)) :
    wordVal B w < B ^ w.length := by
  induction w with
  | nil =>
    simp [wordVal]
  | cons d ws ih =>
    rw [wordVal_cons, List.length_cons, pow_succ']
    have hd : d.val + 1 ≤ B := d.isLt
    have hpow : 0 < B ^ ws.length := by
      have hB : 0 < B := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 d)
      exact Nat.pow_pos hB
    calc
      d.val * B ^ ws.length + wordVal B ws
          < d.val * B ^ ws.length + B ^ ws.length := Nat.add_lt_add_left ih _
      _ = (d.val + 1) * B ^ ws.length := by ring
      _ ≤ B * B ^ ws.length := Nat.mul_le_mul_right _ hd

/-- Fixed-length radix-`B` encoding is injective: equal-length strings with equal `wordVal` are
identically equal. -/
theorem wordVal_inj_of_length_eq {B : ℕ} {x y : List (Fin B)}
    (hlen : x.length = y.length) (hval : wordVal B x = wordVal B y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons dx xs ih =>
    cases y with
    | nil => simp at hlen
    | cons dy ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [wordVal_cons, wordVal_cons, hlen] at hval
      have hx_lt : wordVal B xs < B ^ ys.length := by
        rw [← hlen]; exact wordVal_lt_pow B xs
      have hy_lt : wordVal B ys < B ^ ys.length := wordVal_lt_pow B ys
      have hd_val : dx.val = dy.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : dx.val + 1 ≤ dy.val := hlt
          have h2 : (dx.val + 1) * B ^ ys.length ≤ dy.val * B ^ ys.length :=
            Nat.mul_le_mul_right _ h1
          have h3 : dx.val * B ^ ys.length + wordVal B xs < (dx.val + 1) * B ^ ys.length := by
            linarith
          linarith
        · have h1 : dy.val + 1 ≤ dx.val := hgt
          have h2 : (dy.val + 1) * B ^ ys.length ≤ dx.val * B ^ ys.length :=
            Nat.mul_le_mul_right _ h1
          have h3 : dy.val * B ^ ys.length + wordVal B ys < (dy.val + 1) * B ^ ys.length := by
            linarith
          linarith
      have hd : dx = dy := Fin.ext hd_val
      have hrest : wordVal B xs = wordVal B ys := by
        rw [hd_val] at hval
        exact Nat.add_left_cancel hval
      rw [hd, ih hlen hrest]

/-- Convert a Boolean bit to a binary digit in `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 :=
  if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Convert a binary digit in `Fin 2` back to a Boolean bit. -/
def fin2ToBool (d : Fin 2) : Bool :=
  decide (d.val = 1)

/-- Round-trip identity `fin2ToBool (boolToFin2 b) = b`. -/
@[simp]
theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

/-- Round-trip identity `boolToFin2 (fin2ToBool d) = d`. -/
@[simp]
theorem boolToFin2_fin2ToBool (d : Fin 2) : boolToFin2 (fin2ToBool d) = d := by
  rcases d with ⟨_ | _ | n, hv⟩
  · rfl
  · rfl
  · omega

/-- `boolToFin2` is injective on `Bool`. -/
theorem boolToFin2_injective : Function.Injective boolToFin2 := by
  intro a b h
  have := congrArg fin2ToBool h
  simpa using this

/-- Binary (`B = 2`) integer encoding of a bitstring `List Bool`. -/
def binWordVal (w : List Bool) : ℕ :=
  wordVal 2 (w.map boolToFin2)

/-- Fixed-length binary strings are encoded injectively by `binWordVal`. -/
theorem binWordVal_inj_of_length_eq {x y : List Bool}
    (hlen : x.length = y.length) (hval : binWordVal x = binWordVal y) : x = y := by
  have hm := wordVal_inj_of_length_eq
    (by simp [hlen] : (x.map boolToFin2).length = (y.map boolToFin2).length) hval
  have hinj : ∀ a b : List Bool, a.map boolToFin2 = b.map boolToFin2 → a = b := by
    intro a
    induction a with
    | nil =>
      intro b hb; cases b <;> simp_all
    | cons ha as ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons hb' bs =>
        simp only [List.map_cons, List.cons.injEq] at hb
        rw [boolToFin2_injective hb.1, ih bs hb.2]
  exact hinj x y hm

/-! ## Section 2: Modular Polynomial Fingerprint and `O(1)` Rolling-Hash Recurrence -/

/-- Karp–Rabin modular polynomial fingerprint of `w` in base `B` modulo `p`. -/
def fingerprint (B p : ℕ) (w : List (Fin B)) : ℕ :=
  wordVal B w % p

/-- Whenever `0 < p`, every fingerprint lies strictly below `p`. -/
theorem fingerprint_lt {B p : ℕ} (hp : 0 < p) (w : List (Fin B)) :
    fingerprint B p w < p :=
  Nat.mod_lt _ hp

/-- Equal strings have identical fingerprints. -/
theorem fingerprint_eq_of_eq {B p : ℕ} {x y : List (Fin B)} (h : x = y) :
    fingerprint B p x = fingerprint B p y :=
  congrArg (fingerprint B p) h

/-- Two fingerprints agree modulo `p` iff their underlying radix-`B` integer values are congruent
modulo `p`. -/
theorem fingerprint_eq_iff_modEq (B p : ℕ) (x y : List (Fin B)) :
    fingerprint B p x = fingerprint B p y ↔ wordVal B x ≡ wordVal B y [MOD p] :=
  Iff.rfl

/-- Multiplicative-additive update identity for appending a string to a prefix modulo `p`. -/
theorem fingerprint_append (B p : ℕ) (u v : List (Fin B)) :
    fingerprint B p (u ++ v) = (fingerprint B p u * (B ^ v.length % p) + fingerprint B p v) % p := by
  unfold fingerprint
  rw [wordVal_append, Nat.add_mod, Nat.mul_mod]
  simp [Nat.add_mod, Nat.mul_mod]

/-- Constant-time (`O(1)` arithmetic operations) rolling-hash update step: given the previous
window fingerprint `h_prev`, outgoing leftmost digit `b_out`, incoming rightmost digit `b_in`,
and precomputed high-order base power `powHigh = B ^ (m - 1) % p`, computes the next window's
fingerprint modulo `p` without underflowing `ℕ`. -/
def rollingNext (B p h_prev : ℕ) (b_out b_in : Fin B) (powHigh : ℕ) : ℕ :=
  let subTerm := (b_out.val * powHigh) % p
  let stripped := (h_prev + p - subTerm) % p
  (B * stripped + b_in.val) % p

/-- **Exact `O(1)` Rolling-Hash Correctness (`rollingNext_eq_fingerprint`):**
Updating `fingerprint B p (b_out :: mid)` via `rollingNext` with `powHigh = B ^ mid.length % p`
yields `fingerprint B p (mid ++ [b_in])` identically for every modulus `p > 0`. -/
theorem rollingNext_eq_fingerprint {B p : ℕ} (hp : 0 < p)
    (b_out b_in : Fin B) (mid : List (Fin B)) :
    rollingNext B p (fingerprint B p (b_out :: mid)) b_out b_in (B ^ mid.length % p) =
      fingerprint B p (mid ++ [b_in]) := by
  unfold rollingNext fingerprint
  dsimp only
  set lead := b_out.val * B ^ mid.length
  set w := wordVal B mid
  have hcons : wordVal B (b_out :: mid) = lead + w := wordVal_cons B b_out mid
  have happ : wordVal B (mid ++ [b_in]) = B * w + b_in.val :=
    wordVal_append_singleton B mid b_in
  rw [hcons, happ]
  have hsub_eq : (b_out.val * (B ^ mid.length % p)) % p = lead % p := by
    simp only [lead, Nat.mul_mod, Nat.mod_mod]
  rw [hsub_eq]
  have hstrip : ((lead + w) % p + p - lead % p) % p = w % p := by
    have hlt : lead % p < p := Nat.mod_lt lead hp
    have hmod : (lead + w) % p = (lead % p + w % p) % p := Nat.add_mod lead w p
    rw [hmod]
    by_cases hsum : lead % p + w % p < p
    · rw [Nat.mod_eq_of_lt hsum]
      have hcalc : lead % p + w % p + p - lead % p = w % p + p := by omega
      rw [hcalc, Nat.add_mod_right, Nat.mod_mod]
    · push Not at hsum
      have hwlt : w % p < p := Nat.mod_lt w hp
      have hlt2 : lead % p + w % p - p < p := by omega
      have hmod2 : (lead % p + w % p) % p = lead % p + w % p - p := by
        have hstep : lead % p + w % p = (lead % p + w % p - p) + p := by omega
        conv_lhs => rw [hstep]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod2]
      have hcalc : lead % p + w % p - p + p - lead % p = w % p := by omega
      rw [hcalc, Nat.mod_mod]
  rw [hstrip]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-! ## Section 3: Sliding Windows and Exact Window-Slide Identities -/

/-- The length-`m` contiguous substring (window) of `T` starting at 0-based position `i`. -/
def window {α : Type} (T : List α) (i m : ℕ) : List α :=
  (T.drop i).take m

/-- Length of `window T i m` whenever `i + m ≤ T.length`. -/
theorem window_length {α : Type} {T : List α} {i m : ℕ} (h : i + m ≤ T.length) :
    (window T i m).length = m := by
  unfold window
  rw [List.length_take, List.length_drop]
  omega

/-- Elementwise indexing inside `window T i m`. -/
theorem window_getElem {α : Type} {T : List α} {i m j : ℕ}
    (hj : j < (window T i m).length) :
    (window T i m)[j] = T[i + j]'(by
      unfold window at hj
      rw [List.length_take, List.length_drop] at hj
      omega) := by
  simp [window]

/-- Decomposing `window T i m` (for `m ≥ 1`, `i + m ≤ T.length`) into its head character `T[i]`
and its length-`(m - 1)` tail `window T (i + 1) (m - 1)`. -/
theorem window_eq_cons {α : Type} {T : List α} {i m : ℕ}
    (hm : 0 < m) (h : i + m ≤ T.length) :
    window T i m = T[i]'(by omega) :: window T (i + 1) (m - 1) := by
  apply List.ext_getElem
  · rw [window_length h, List.length_cons, window_length (by omega)]
    omega
  · intro j hj1 hj2
    cases j with
    | zero =>
      simp [window]
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [window_getElem hj1, window_getElem]
      congr 1
      omega

/-- Decomposing `window T (i + 1) m` (for `m ≥ 1`, `i + m < T.length`) into the shared middle
`window T (i + 1) (m - 1)` followed by the incoming character `T[i + m]`. -/
theorem window_succ_eq_append {α : Type} {T : List α} {i m : ℕ}
    (hm : 0 < m) (h : i + m < T.length) :
    window T (i + 1) m = window T (i + 1) (m - 1) ++ [T[i + m]'h] := by
  apply List.ext_getElem
  · rw [window_length (by omega), List.length_append, window_length (by omega), List.length_singleton]
    omega
  · intro j hj1 hj2
    have hlen_mid : (window T (i + 1) (m - 1)).length = m - 1 := window_length (by omega)
    rw [window_getElem hj1]
    by_cases hjm : j < m - 1
    · rw [List.getElem_append_left (by omega)]
      rw [window_getElem]
    · have hjeq : j = m - 1 := by
        rw [window_length (by omega)] at hj1
        omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_mid, hjeq, Nat.sub_self, List.getElem_singleton]
      congr 1
      omega

/-- **Sliding-Window Rolling-Hash Correctness (`rollingNext_window_eq_fingerprint`):**
Sliding one position from `window T i m` to `window T (i + 1) m` computes the exact fingerprint of
the next window using `rollingNext` in `O(1)` operations. -/
theorem rollingNext_window_eq_fingerprint {B p : ℕ} (hp : 0 < p)
    (T : List (Fin B)) {i m : ℕ} (hm : 0 < m) (h : i + m < T.length) :
    rollingNext B p (fingerprint B p (window T i m))
      (T[i]'(by omega)) (T[i + m]'h) (B ^ (m - 1) % p) =
      fingerprint B p (window T (i + 1) m) := by
  have hmid_len : (window T (i + 1) (m - 1)).length = m - 1 := window_length (by omega)
  have hEq := rollingNext_eq_fingerprint hp (T[i]'(by omega)) (T[i + m]'h)
    (window T (i + 1) (m - 1))
  rw [hmid_len] at hEq
  rw [window_eq_cons hm (by omega), window_succ_eq_append hm h]
  exact hEq

/-! ## Section 4: Streaming Monte Carlo & Las Vegas Scanners -/

/-- Pattern `P` occurs in text `T` at 0-based offset `i` iff `i + P.length ≤ T.length` and the
length-`P.length` window at `i` equals `P`. -/
def occursAt {α : Type} (P T : List α) (i : ℕ) : Prop :=
  i + P.length ≤ T.length ∧ window T i P.length = P

/-- Decidability of exact pattern occurrence at offset `i`. -/
instance instDecidableOccursAt {α : Type} [DecidableEq α] (P T : List α) (i : ℕ) :
    Decidable (occursAt P T i) :=
  inferInstanceAs (Decidable (i + P.length ≤ T.length ∧ window T i P.length = P))

/-- Streaming rolling-hash auxiliary loop advancing `rem` remaining window positions from offset `i`
with current rolling fingerprint `h_cur`, pattern fingerprint `h_pat`, and precomputed
`powHigh = B ^ (m - 1) % p`. When `verify = false`, runs Monte Carlo matching (fingerprint check
only); when `verify = true`, runs Las Vegas matching (exact window verification on hash hit). -/
def krScanLoop (B p : ℕ) (P T : List (Fin B)) (h_pat powHigh : ℕ) (verify : Bool) :
    ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, i, h_cur =>
    let emit : Bool :=
      if h_cur == h_pat then
        if verify then decide (window T i P.length = P) else true
      else
        false
    let tail : List ℕ :=
      if hcond : 0 < rem ∧ i + P.length < T.length then
        let h_next :=
          rollingNext B p h_cur (T[i]'(by omega)) (T[i + P.length]'hcond.2) powHigh
        krScanLoop B p P T h_pat powHigh verify rem (i + 1) h_next
      else
        []
    if emit then i :: tail else tail

/-- **Monte Carlo Karp–Rabin streaming scanner:** computes the initial window fingerprint once,
then slides across `T` using only `O(1)` `rollingNext` updates and reports every offset whose
rolling fingerprint equals `fingerprint B p P`. -/
def krScanMonteCarlo (B p : ℕ) (P T : List (Fin B)) : List ℕ :=
  if P.length ≤ T.length then
    let m := P.length
    let numWindows := T.length - m + 1
    let h_pat := fingerprint B p P
    let h_init := fingerprint B p (window T 0 m)
    let powHigh := B ^ (m - 1) % p
    krScanLoop B p P T h_pat powHigh false numWindows 0 h_init
  else
    []

/-- **Las Vegas Karp–Rabin streaming scanner:** performs the same `O(1)` rolling-hash stream as
`krScanMonteCarlo`, but verifies `window T i P.length = P` upon every fingerprint hit so it never
produces a false positive. -/
def krScanLasVegas (B p : ℕ) (P T : List (Fin B)) : List ℕ :=
  if P.length ≤ T.length then
    let m := P.length
    let numWindows := T.length - m + 1
    let h_pat := fingerprint B p P
    let h_init := fingerprint B p (window T 0 m)
    let powHigh := B ^ (m - 1) % p
    krScanLoop B p P T h_pat powHigh true numWindows 0 h_init
  else
    []

private theorem krScanLoop_zero (B p : ℕ) (P T : List (Fin B)) (h_pat powHigh : ℕ)
    (verify : Bool) (i h_cur : ℕ) :
    krScanLoop B p P T h_pat powHigh verify 0 i h_cur = [] := rfl

private theorem krScanLoop_succ (B p : ℕ) (P T : List (Fin B)) (h_pat powHigh : ℕ)
    (verify : Bool) (rem i h_cur : ℕ) :
    krScanLoop B p P T h_pat powHigh verify (rem + 1) i h_cur =
      let emit : Bool :=
        if h_cur == h_pat then
          if verify then decide (window T i P.length = P) else true
        else
          false
      let tail : List ℕ :=
        if hcond : 0 < rem ∧ i + P.length < T.length then
          let h_next :=
            rollingNext B p h_cur (T[i]'(by omega)) (T[i + P.length]'hcond.2) powHigh
          krScanLoop B p P T h_pat powHigh verify rem (i + 1) h_next
        else
          []
      if emit then i :: tail else tail := rfl

/-- Loop invariant for `krScanLoop`: whenever `h_cur = fingerprint B p (window T i P.length)`,
`0 < P.length`, `0 < p`, and `i + rem + P.length - 1 ≤ T.length`, the emitted list contains
precisely the offsets in `[i, i + rem)` passing the hash (and optional verification) predicate. -/
private theorem mem_krScanLoop_iff {B p : ℕ} (hp : 0 < p) (P T : List (Fin B))
    (hm : 0 < P.length) (verify : Bool) :
    ∀ (rem i h_cur : ℕ),
      i + rem + P.length ≤ T.length + 1 →
      h_cur = fingerprint B p (window T i P.length) →
      ∀ j, j ∈ krScanLoop B p P T (fingerprint B p P) (B ^ (P.length - 1) % p) verify rem i h_cur ↔
        (i ≤ j ∧ j < i + rem ∧
          fingerprint B p (window T j P.length) = fingerprint B p P ∧
          (verify = true → window T j P.length = P)) := by
  intro rem
  induction rem with
  | zero =>
    intro i h_cur _ _ j
    rw [krScanLoop_zero]
    simp only [List.not_mem_nil, false_iff]
    omega
  | succ rem ih =>
    intro i h_cur hbound hinv j
    rw [krScanLoop_succ]
    dsimp only
    by_cases hrem : 0 < rem
    · have hlt : i + P.length < T.length := by omega
      have hcond : 0 < rem ∧ i + P.length < T.length := ⟨hrem, hlt⟩
      rw [dite_eq_left hcond, hinv]
      have hnext : rollingNext B p (fingerprint B p (window T i P.length))
          (T[i]'(by omega)) (T[i + P.length]'hlt) (B ^ (P.length - 1) % p) =
          fingerprint B p (window T (i + 1) P.length) :=
        rollingNext_window_eq_fingerprint hp T hm hlt
      have htail := ih (i + 1) _ (by omega) hnext j
      by_cases hfp : fingerprint B p (window T i P.length) = fingerprint B p P
      · have hbeq : (fingerprint B p (window T i P.length) == fingerprint B p P) = true :=
          beq_iff_eq.mpr hfp
        rw [ite_eq_left hbeq]
        by_cases hv : verify = true
        · rw [ite_eq_left hv]
          by_cases hw : window T i P.length = P
          · rw [ite_eq_left (decide_eq_true hw), List.mem_cons, htail]
            constructor
            · rintro (rfl | ⟨h1, h2, h3, h4⟩)
              · exact ⟨le_rfl, by omega, hfp, fun _ => hw⟩
              · exact ⟨by omega, by omega, h3, h4⟩
            · rintro ⟨h1, h2, h3, h4⟩
              by_cases hji : j = i
              · exact Or.inl hji
              · exact Or.inr ⟨by omega, by omega, h3, h4⟩
          · rw [ite_eq_right (by simp [hw]), htail]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩
              exact ⟨by omega, by omega, h3, h4⟩
            · rintro ⟨h1, h2, h3, h4⟩
              have hne : j ≠ i := by
                intro hji; subst hji; exact hw (h4 hv)
              exact ⟨by omega, by omega, h3, h4⟩
        · rw [ite_eq_right hv, ite_eq_left rfl, List.mem_cons, htail]
          constructor
          · rintro (rfl | ⟨h1, h2, h3, h4⟩)
            · exact ⟨le_rfl, by omega, hfp, fun h => absurd h hv⟩
            · exact ⟨by omega, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            by_cases hji : j = i
            · exact Or.inl hji
            · exact Or.inr ⟨by omega, by omega, h3, h4⟩
      · have hbeq : (fingerprint B p (window T i P.length) == fingerprint B p P) ≠ true := by
          simp [hfp]
        rw [ite_eq_right hbeq, ite_eq_right Bool.false_ne_true, htail]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨by omega, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          have hne : j ≠ i := by
            intro hji; subst hji; exact hfp h3
          exact ⟨by omega, by omega, h3, h4⟩
    · have hnotcond : ¬ (0 < rem ∧ i + P.length < T.length) := by omega
      rw [dite_eq_right hnotcond, hinv]
      by_cases hfp : fingerprint B p (window T i P.length) = fingerprint B p P
      · have hbeq : (fingerprint B p (window T i P.length) == fingerprint B p P) = true :=
          beq_iff_eq.mpr hfp
        rw [ite_eq_left hbeq]
        by_cases hv : verify = true
        · rw [ite_eq_left hv]
          by_cases hw : window T i P.length = P
          · rw [ite_eq_left (decide_eq_true hw), List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨le_rfl, by omega, hfp, fun _ => hw⟩
            · rintro ⟨h1, h2, _, _⟩; omega
          · rw [ite_eq_right (by simp [hw])]
            simp only [List.not_mem_nil, false_iff]
            rintro ⟨h1, h2, _, hvw⟩
            have hji : j = i := by omega
            subst hji
            exact hw (hvw hv)
        · rw [ite_eq_right hv, ite_eq_left rfl, List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨le_rfl, by omega, hfp, fun h => absurd h hv⟩
          · rintro ⟨h1, h2, _, _⟩; omega
      · have hbeq : (fingerprint B p (window T i P.length) == fingerprint B p P) ≠ true := by
          simp [hfp]
        rw [ite_eq_right hbeq, ite_eq_right Bool.false_ne_true]
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨h1, h2, hfp', _⟩
        have hji : j = i := by omega
        subst hji
        exact hfp hfp'

private theorem krScanLoop_nodup {B p : ℕ} (P T : List (Fin B)) (h_pat powHigh : ℕ)
    (verify : Bool) :
    ∀ (rem i h_cur : ℕ),
      (krScanLoop B p P T h_pat powHigh verify rem i h_cur).Nodup ∧
      ∀ j ∈ krScanLoop B p P T h_pat powHigh verify rem i h_cur, i ≤ j := by
  intro rem
  induction rem with
  | zero =>
    intro i h_cur
    rw [krScanLoop_zero]
    exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | succ rem ih =>
    intro i h_cur
    rw [krScanLoop_succ]
    dsimp only
    by_cases hcond : 0 < rem ∧ i + P.length < T.length
    · rw [dite_eq_left hcond]
      have ⟨hnod, hge⟩ := ih (i + 1)
        (rollingNext B p h_cur (T[i]'(by omega)) (T[i + P.length]'hcond.2) powHigh)
      by_cases he : (if h_cur == h_pat then
          if verify then decide (window T i P.length = P) else true else false) = true
      · rw [ite_eq_left he]
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnod⟩, fun j hj => ?_⟩
        · have := hge i hmem; omega
        · rcases List.mem_cons.mp hj with rfl | hmem
          · exact le_rfl
          · exact le_trans (Nat.le_succ i) (hge j hmem)
      · rw [ite_eq_right he]
        exact ⟨hnod, fun j hj => le_trans (Nat.le_succ i) (hge j hj)⟩
    · rw [dite_eq_right hcond]
      by_cases he : (if h_cur == h_pat then
          if verify then decide (window T i P.length = P) else true else false) = true
      · rw [ite_eq_left he]
        exact ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun j hj => by simp at hj; omega⟩
      · rw [ite_eq_right he]
        exact ⟨List.nodup_nil, fun _ h => nomatch h⟩

/-- Exact membership characterization of `krScanMonteCarlo`: for `0 < p` and `0 < P.length`, an
offset `i` is reported iff `i + P.length ≤ T.length` and the window at `i` has the same modular
polynomial fingerprint as `P`. -/
theorem mem_krScanMonteCarlo_iff {B p : ℕ} (hp : 0 < p) {P T : List (Fin B)} (hm : 0 < P.length)
    (i : ℕ) :
    i ∈ krScanMonteCarlo B p P T ↔
      i + P.length ≤ T.length ∧ fingerprint B p (window T i P.length) = fingerprint B p P := by
  unfold krScanMonteCarlo
  by_cases hlen : P.length ≤ T.length
  · simp only [hlen, ↓reduceIte]
    have hmem := mem_krScanLoop_iff hp P T hm false (T.length - P.length + 1) 0
      (fingerprint B p (window T 0 P.length)) (by omega) rfl i
    rw [hmem]
    constructor
    · rintro ⟨_, hlt, hfp, _⟩; exact ⟨by omega, hfp⟩
    · rintro ⟨hle, hfp⟩
      exact ⟨Nat.zero_le i, by omega, hfp, fun h => absurd h Bool.false_ne_true⟩
  · simp only [hlen, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨hle, _⟩; omega

/-- **Zero False Negatives (`krScanMonteCarlo_complete`):**
For every modulus `p > 0` and nonempty pattern `P`, every true occurrence of `P` in `T` is
reported by the streaming Monte Carlo rolling-hash scanner. -/
theorem krScanMonteCarlo_complete {B p : ℕ} (hp : 0 < p) {P T : List (Fin B)} (hm : 0 < P.length)
    {i : ℕ} (hocc : occursAt P T i) :
    i ∈ krScanMonteCarlo B p P T := by
  rw [mem_krScanMonteCarlo_iff hp hm]
  exact ⟨hocc.1, fingerprint_eq_of_eq hocc.2⟩

/-- **Exact Las Vegas Correctness (`krScanLasVegas_iff_occurs`):**
For every modulus `p > 0` and nonempty pattern `P`, the streaming Las Vegas scanner reports
offset `i` if and only if `P` truly occurs in `T` at offset `i` (100% soundness & completeness). -/
theorem krScanLasVegas_iff_occurs {B p : ℕ} (hp : 0 < p) {P T : List (Fin B)} (hm : 0 < P.length)
    (i : ℕ) :
    i ∈ krScanLasVegas B p P T ↔ occursAt P T i := by
  unfold krScanLasVegas occursAt
  by_cases hlen : P.length ≤ T.length
  · simp only [hlen, ↓reduceIte]
    have hmem := mem_krScanLoop_iff hp P T hm true (T.length - P.length + 1) 0
      (fingerprint B p (window T 0 P.length)) (by omega) rfl i
    rw [hmem]
    constructor
    · rintro ⟨_, hlt, _, hw⟩; exact ⟨by omega, hw rfl⟩
    · rintro ⟨hle, hw⟩
      exact ⟨Nat.zero_le i, by omega, fingerprint_eq_of_eq hw, fun _ => hw⟩
  · simp only [hlen, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨hle, _⟩; omega

/-- `krScanMonteCarlo` never outputs duplicate offsets. -/
theorem krScanMonteCarlo_nodup (B p : ℕ) (P T : List (Fin B)) :
    (krScanMonteCarlo B p P T).Nodup := by
  unfold krScanMonteCarlo
  split_ifs
  · exact (krScanLoop_nodup P T _ _ false _ 0 _).1
  · exact List.nodup_nil

/-- `krScanLasVegas` never outputs duplicate offsets. -/
theorem krScanLasVegas_nodup (B p : ℕ) (P T : List (Fin B)) :
    (krScanLasVegas B p P T).Nodup := by
  unfold krScanLasVegas
  split_ifs
  · exact (krScanLoop_nodup P T _ _ true _ 0 _).1
  · exact List.nodup_nil

/-- Exact characterization of a Monte Carlo false positive: an offset reported by
`krScanMonteCarlo` that is not a true occurrence is a valid window distinct from `P` that shares
the same modular polynomial fingerprint as `P`. -/
theorem krScanMonteCarlo_false_positive_iff {B p : ℕ} (hp : 0 < p) {P T : List (Fin B)}
    (hm : 0 < P.length) (i : ℕ) :
    (i ∈ krScanMonteCarlo B p P T ∧ ¬ occursAt P T i) ↔
      (i + P.length ≤ T.length ∧ window T i P.length ≠ P ∧
        fingerprint B p (window T i P.length) = fingerprint B p P) := by
  rw [mem_krScanMonteCarlo_iff hp hm, occursAt]
  constructor
  · rintro ⟨⟨hle, hfp⟩, hnot⟩
    exact ⟨hle, fun hw => hnot ⟨hle, hw⟩, hfp⟩
  · rintro ⟨hle, hne, hfp⟩
    exact ⟨⟨hle, hfp⟩, fun h => hne h.2⟩

end PNP.KR87RollingFingerprintCore
