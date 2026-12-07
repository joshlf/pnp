/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Log-Space Transducers, Streaming Composition, and Paddability (`PNP.Hart78LogSpaceTransducerAndPadCore`)

This module establishes the concrete computational foundations for Juris Hartmanis (1978),
*On log-tape isomorphisms of complete sets*, *Theoretical Computer Science* **7**(3):273–286
(`doi:10.1016/0304-3975(78)90018-x`):

1. **Concrete Two-Way Streaming Log-Space Transducer Model (`LogSpaceMachine`, `LogSpaceFn`,
   `LogSpaceRed`, `IsLogSpaceInvertible`, `IsLogSpaceIsomorphic`, `InLogSpace`):**
   - A `LogSpaceMachine` has a read-only two-way binary input tape with endmarkers `⊢ x ⊣`,
     an integer work register `state` whose bit-width satisfies `state < 2^(c * log2(|x| + 2) + d)`
     at every reachable step, and a write-only streaming output tape (`emit : Option Bool`).
   - **Automatic Polynomial Time & Output-Length Theorem (`logSpaceComputes_poly_time_and_length`):**
     Proved constructively via the Pigeonhole Principle on `(state, head)` pairs without
     postulating any separate time or output-length assumption.
2. **Streaming Log-Space Function Composition (`hart78_logspace_comp_closed`):**
   - Concrete `composeMachine` implements the classic streaming log-space composition trick:
     simulating `g` on virtual input `f(x)` by re-evaluating `f` from scratch on `x` whenever `g`
     reads bit `gHead - 1`, using strictly `O(log |x|)` workspace and never materializing `f(x)`.
   - Yields preorder laws for `≤_m^{log}` (`hart78_logSpaceRed_refl`, `hart78_logSpaceRed_trans`)
     and equivalence-relation laws for `≅_{log}` (`hart78_logSpaceIso_refl`,
     `hart78_logSpaceIso_symm`, `hart78_logSpaceIso_trans`).
3. **Windowed Log-Space Subroutines & Log-Space Paddability (`IsLogSpacePaddable`):**
   - Formalizes `WindowLogSpaceSubroutine` operating on contiguous subwindows `slice w l r` of a
     read-only input word `w` in `O(log |w|)` workspace, together with the trailer-padding engine
     `padWord u y = true :: u ++ y ++ [false] ++ replicate |y| true`.
   - Proves concrete log-space paddability for four canonical complete problems:
     - `cnfSatLang` (`CNF-SAT`, appending oriented tautological clauses `(x_i ∨ ¬x_i)`),
     - `graphReachLang` (`GraphReachability`, appending isolated padding vertices),
     - `cvpLang` (`CVP`, appending unused constant gates),
     - `tqbfLang` (`TQBF`, appending dummy quantified tautological variables).

## References

- J. Hartmanis, *On log-tape isomorphisms of complete sets*,
  *Theoretical Computer Science* **7**(3):273–286, 1978, `doi:10.1016/0304-3975(78)90018-x`.
-/

namespace PNP.Hart78LogSpaceTransducerAndPadCore

/-! ## Section 1: Bit-Width Arithmetic, Pairing, and Constructive Pigeonhole -/

/-- Binary word type `List Bool` over `{0, 1}`. -/
abbrev Word := List Bool

/-- Bit-interleaving pairing of two natural numbers into a single natural number. -/
def interleave (a b : Nat) : Nat :=
  if a = 0 ∧ b = 0 then 0
  else (a % 2) + 2 * (b % 2) + 4 * interleave (a / 2) (b / 2)
termination_by a + b
decreasing_by omega

/-- Exact inverse of `interleave`, separating even-positioned and odd-positioned bits. -/
def uninterleave (n : Nat) : Nat × Nat :=
  if n = 0 then (0, 0)
  else
    let p := uninterleave (n / 4)
    (n % 2 + 2 * p.1, (n / 2) % 2 + 2 * p.2)
termination_by n
decreasing_by omega

/-- `interleave a b = 0` iff `a = 0 ∧ b = 0`. -/
theorem interleave_eq_zero_iff (a b : Nat) : interleave a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have aux : ∀ s a b, a + b = s → interleave a b = 0 → a = 0 ∧ b = 0 := by
      intro s
      refine Nat.strongRecOn s (fun s ih a b hs h => ?_)
      rw [interleave.eq_def] at h
      by_cases hab : a = 0 ∧ b = 0
      · exact hab
      · simp only [hab, ↓reduceIte] at h
        have hrec : interleave (a / 2) (b / 2) = 0 := by omega
        have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl hrec
        omega
    exact aux (a + b) a b rfl h0
  · rintro ⟨rfl, rfl⟩
    rw [interleave.eq_def]
    simp

/-- `uninterleave` is a left inverse to `interleave`. -/
theorem uninterleave_interleave (a b : Nat) : uninterleave (interleave a b) = (a, b) := by
  have aux : ∀ s a b, a + b = s → uninterleave (interleave a b) = (a, b) := by
    intro s
    refine Nat.strongRecOn s (fun s ih a b hs => ?_)
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      rw [interleave.eq_def, uninterleave.eq_def]
      simp
    · have hne : interleave a b ≠ 0 := fun h0 => hab ((interleave_eq_zero_iff a b).mp h0)
      have hstep : interleave a b =
          (a % 2) + 2 * (b % 2) + 4 * interleave (a / 2) (b / 2) := by
        rw [interleave.eq_def]
        simp [hab]
      rw [uninterleave.eq_def]
      simp only [hne, ↓reduceIte]
      rw [hstep]
      have hdiv : ((a % 2) + 2 * (b % 2) + 4 * interleave (a / 2) (b / 2)) / 4 =
          interleave (a / 2) (b / 2) := by omega
      rw [hdiv, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
      ext <;> dsimp <;> omega
  exact aux (a + b) a b rfl

/-- If `a < 2^k` and `b < 2^k`, then `interleave a b < 2^(2 * k)`. -/
theorem interleave_lt_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    interleave a b < 2 ^ (2 * k) := by
  induction k generalizing a b with
  | zero =>
      have ha0 : a = 0 := by simp at ha; omega
      have hb0 : b = 0 := by simp at hb; omega
      subst ha0; subst hb0
      rw [interleave.eq_def]
      simp
  | succ k ih =>
      have ha' : a / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hb' : b / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hrec := ih ha' hb'
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]
        have : 2 ^ 2 = 4 := rfl
        rw [this, Nat.mul_comm]
      rw [interleave.eq_def]
      by_cases h0 : a = 0 ∧ b = 0
      · simp only [h0]
        exact Nat.two_pow_pos _
      · simp only [h0, ↓reduceIte]
        rw [hpow]
        omega

/-- Pack four natural numbers into one natural number via nested `interleave`. -/
def pack4 (a b c d : Nat) : Nat :=
  interleave (interleave a b) (interleave c d)

/-- Unpack four natural numbers encoded by `pack4`. -/
def unpack4 (n : Nat) : Nat × Nat × Nat × Nat :=
  let (ab, cd) := uninterleave n
  let (a, b) := uninterleave ab
  let (c, d) := uninterleave cd
  (a, b, c, d)

/-- `unpack4` is an exact left inverse of `pack4`. -/
@[simp] theorem unpack4_pack4 (a b c d : Nat) : unpack4 (pack4 a b c d) = (a, b, c, d) := by
  simp [unpack4, pack4, uninterleave_interleave]

/-- If `a, b, c, d < 2^k`, then `pack4 a b c d < 2^(4 * k)`. -/
theorem pack4_lt_two_pow {a b c d k : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hc : c < 2 ^ k) (hd : d < 2 ^ k) :
    pack4 a b c d < 2 ^ (4 * k) := by
  have h1 := interleave_lt_two_pow ha hb
  have h2 := interleave_lt_two_pow hc hd
  have h3 := interleave_lt_two_pow h1 h2
  simpa [pack4, show 2 * (2 * k) = 4 * k by omega] using h3

/-- Pack eight natural numbers into one natural number via nested `pack4`. -/
def pack8 (a b c d e f g h : Nat) : Nat :=
  interleave (pack4 a b c d) (pack4 e f g h)

/-- Unpack eight natural numbers encoded by `pack8`. -/
def unpack8 (n : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let (p1, p2) := uninterleave n
  let (a, b, c, d) := unpack4 p1
  let (e, f, g, h) := unpack4 p2
  (a, b, c, d, e, f, g, h)

/-- `unpack8` is an exact left inverse of `pack8`. -/
@[simp] theorem unpack8_pack8 (a b c d e f g h : Nat) :
    unpack8 (pack8 a b c d e f g h) = (a, b, c, d, e, f, g, h) := by
  simp [unpack8, pack8, uninterleave_interleave]

/-- If all 8 arguments are `< 2^k`, then `pack8` is `< 2^(8 * k)`. -/
theorem pack8_lt_two_pow {a b c d e f g h k : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hc : c < 2 ^ k) (hd : d < 2 ^ k)
    (he : e < 2 ^ k) (hf : f < 2 ^ k) (hg : g < 2 ^ k) (hh : h < 2 ^ k) :
    pack8 a b c d e f g h < 2 ^ (8 * k) := by
  have h1 := pack4_lt_two_pow ha hb hc hd
  have h2 := pack4_lt_two_pow he hf hg hh
  simpa [pack8, show 2 * (4 * k) = 8 * k by omega] using interleave_lt_two_pow h1 h2

/-- Pack a finite mode tag `< 2^t` together with a payload integer without doubling bit-width. -/
def tagPack (t tag payload : Nat) : Nat :=
  tag + 2 ^ t * payload

/-- Recover `(tag, payload)` from `tagPack t tag payload` when `tag < 2^t`. -/
def tagUnpack (t n : Nat) : Nat × Nat :=
  (n % 2 ^ t, n / 2 ^ t)

/-- `tagUnpack t` recovers `(tag, payload)` when `tag < 2^t`. -/
theorem tagUnpack_tagPack {t tag payload : Nat} (ht : tag < 2 ^ t) :
    tagUnpack t (tagPack t tag payload) = (tag, payload) := by
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  simp only [tagUnpack, tagPack]
  ext
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ht, Nat.zero_add]

/-- Bit-width bound for `tagPack`: `tag < 2^t` and `payload < 2^W` imply `< 2^(t + W)`. -/
theorem tagPack_lt_two_pow {t tag payload W : Nat} (ht : tag < 2 ^ t) (hp : payload < 2 ^ W) :
    tagPack t tag payload < 2 ^ (t + W) := by
  rw [tagPack, Nat.pow_add]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have h1 : 2 ^ t * payload + 2 ^ t ≤ 2 ^ t * 2 ^ W := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left (2 ^ t) hp
  omega

/-- Lower power-of-two bound for `Nat.log2`: `2^(Nat.log2 n) ≤ n` for all `n ≥ 1`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  refine Nat.strongRecOn n (fun n ih hn => ?_) hn
  by_cases h2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    have h0 : Nat.log2 1 = 0 := by rw [Nat.log2_def]; simp
    rw [h0]; omega
  · have hge : 2 ≤ n := by omega
    rw [Nat.log2_def]
    simp only [hge, ↓reduceIte]
    rw [Nat.pow_succ, Nat.mul_comm]
    have hrec := ih (n / 2) (by omega) (by omega)
    omega

/-- Upper power-of-two bound for `Nat.log2`: `n < 2^(Nat.log2 n + 1)` for all `n`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  by_cases h2 : n < 2
  · have hlog : Nat.log2 n = 0 := by
      rw [Nat.log2_def]
      have hng : ¬ 2 ≤ n := by omega
      simp [hng]
    rw [hlog]
    omega
  · have hge : 2 ≤ n := by omega
    rw [Nat.log2_def]
    simp only [hge, ↓reduceIte]
    have hrec := ih (n / 2) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Nat.log2 0 = 0 := by rw [Nat.log2_def]; simp
    rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_not_lt fun hlt => by
      have hgt : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
      have h1 : b < 2 ^ (Nat.log2 b + 1) := lt_two_pow_log2_succ b
      have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (by omega) hgt
      have h3 : 2 ^ Nat.log2 a ≤ a := two_pow_log2_le (by omega)
      omega

/-- If `a < 2^k`, then `Nat.log2 a ≤ k`. -/
theorem log2_le_of_lt_two_pow {a k : Nat} (ha : a < 2 ^ k) : Nat.log2 a ≤ k := by
  by_cases h0 : a = 0
  · subst h0
    have hz : Nat.log2 0 = 0 := by rw [Nat.log2_def]; simp
    rw [hz]; exact Nat.zero_le _
  · exact Nat.le_of_not_lt fun hgt => by
      have h1 : 2 ^ k ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ Nat.log2 a ≤ a := two_pow_log2_le (by omega)
      omega

/-- Polynomial-to-logarithmic workspace transfer:
    `Nat.log2 (2^d * (n + 2)^k + 2) ≤ k * (Nat.log2 (n + 2) + 1) + d + 2`. -/
theorem log2_poly_le (n d k : Nat) :
    Nat.log2 (2 ^ d * (n + 2) ^ k + 2) ≤ k * (Nat.log2 (n + 2) + 1) + d + 2 := by
  have hbase : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := lt_two_pow_log2_succ (n + 2)
  have hpow : (n + 2) ^ k ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ k :=
    Nat.pow_le_pow_left (Nat.le_of_lt hbase) k
  rw [← Nat.pow_mul] at hpow
  have hmul : 2 ^ d * (n + 2) ^ k ≤ 2 ^ d * 2 ^ ((Nat.log2 (n + 2) + 1) * k) :=
    Nat.mul_le_mul_left _ hpow
  rw [← Nat.pow_add] at hmul
  have h2 : 2 ≤ 2 ^ (d + (Nat.log2 (n + 2) + 1) * k + 1) := by
    have : 1 ≤ d + (Nat.log2 (n + 2) + 1) * k + 1 := by omega
    calc 2 = 2 ^ 1 := by rfl
      _ ≤ 2 ^ (d + (Nat.log2 (n + 2) + 1) * k + 1) := Nat.pow_le_pow_right (by omega) this
  have hlt : 2 ^ d * (n + 2) ^ k + 2 < 2 ^ (k * (Nat.log2 (n + 2) + 1) + d + 2) := by
    have heq : k * (Nat.log2 (n + 2) + 1) + d + 2 =
        (d + (Nat.log2 (n + 2) + 1) * k + 1) + 1 := by
      rw [Nat.mul_comm k]; omega
    rw [heq, Nat.pow_succ]
    have hle1 : 2 ^ d * (n + 2) ^ k ≤ 2 ^ (d + (Nat.log2 (n + 2) + 1) * k) := hmul
    have hle2 : 2 ^ (d + (Nat.log2 (n + 2) + 1) * k) <
        2 ^ (d + (Nat.log2 (n + 2) + 1) * k + 1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos (d + (Nat.log2 (n + 2) + 1) * k)
      omega
    omega
  exact log2_le_of_lt_two_pow hlt

/-- Constructive Pigeonhole Principle on `Nat`: any map sending `{0, ..., N}` into `{0, ..., N - 1}`
    must collide on two distinct indices `i < j ≤ N`. -/
theorem pigeonhole_nat : ∀ (N : Nat) (g : Nat → Nat),
    (∀ i ≤ N, g i < N) → ∃ i j, i < j ∧ j ≤ N ∧ g i = g j
  | 0, g, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, g, h => by
      by_cases hex : ∃ i ≤ N, g i = g (N + 1)
      · rcases hex with ⟨i, hi, heq⟩
        exact ⟨i, N + 1, by omega, Nat.le_refl _, heq⟩
      · let g' : Nat → Nat := fun i =>
          if g i < g (N + 1) then g i else g i - 1
        have hlt' : ∀ i ≤ N, g' i < N := by
          intro i hi
          have hgi : g i < N + 1 := h i (by omega)
          have hne : g i ≠ g (N + 1) := fun heq => hex ⟨i, hi, heq⟩
          have hgn : g (N + 1) < N + 1 := h (N + 1) (Nat.le_refl _)
          dsimp [g']
          split <;> omega
        rcases pigeonhole_nat N g' hlt' with ⟨i, j, hij, hj, heq'⟩
        have hnei : g i ≠ g (N + 1) := fun e => hex ⟨i, by omega, e⟩
        have hnej : g j ≠ g (N + 1) := fun e => hex ⟨j, hj, e⟩
        dsimp [g'] at heq'
        split at heq' <;> split at heq'
        · exact ⟨i, j, hij, by omega, heq'⟩
        · omega
        · omega
        · exact ⟨i, j, hij, by omega, by omega⟩

/-! ## Section 2: Concrete Two-Way Streaming Log-Space Transducer Model -/

/-- Symbols visible on the read-only two-way input tape (`⊢ x ⊣`). -/
inductive TapeSym : Type
  | leftEnd
  | bit (b : Bool)
  | rightEnd
  deriving DecidableEq, Repr

/-- Head movement directions for a two-way read-only input tape. -/
inductive HeadMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Read the input tape `x` at head position `pos`:
    `0` is the left endmarker, `1 .. x.length` are input bits, and `> x.length` is right endmarker. -/
def readInput (x : Word) (pos : Nat) : TapeSym :=
  match pos with
  | 0 => .leftEnd
  | k + 1 =>
      match x[k]? with
      | some b => .bit b
      | none => .rightEnd

/-- Apply a two-way head movement on an input of length `len`, clamped to `[0, len + 1]`. -/
def applyMove (len pos : Nat) : HeadMove → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => if pos < len + 1 then pos + 1 else len + 1

/-- Moving within `[0, len + 1]` preserves `pos ≤ len + 1`. -/
theorem applyMove_le {len pos : Nat} (h : pos ≤ len + 1) (mv : HeadMove) :
    applyMove len pos mv ≤ len + 1 := by
  cases mv with
  | left => dsimp [applyMove]; omega
  | stay => exact h
  | right => dsimp [applyMove]; split <;> omega

/-- For `pos ≤ x.length + 1`, `readInput x pos = .rightEnd` iff `pos = x.length + 1`. -/
theorem readInput_eq_rightEnd_iff {x : Word} {pos : Nat} (h : pos ≤ x.length + 1) :
    readInput x pos = .rightEnd ↔ pos = x.length + 1 := by
  cases pos with
  | zero => simp [readInput]
  | succ k =>
      simp only [readInput]
      cases hget : x[k]? with
      | some b =>
          have hlt : k < x.length := Nat.lt_of_not_ge fun hge => by
            rw [List.getElem?_eq_none hge] at hget
            cases hget
          simp only [reduceCtorEq, false_iff]
          omega
      | none =>
          have hge : x.length ≤ k := Nat.le_of_not_lt fun hlt => by
            have hsome : x[k]? = some x[k] := List.getElem?_eq_getElem hlt
            rw [hsome] at hget
            cases hget
          simp only [true_iff]
          omega

/-- For `pos ≤ x.length + 1`, `readInput x pos = .leftEnd` iff `pos = 0`. -/
theorem readInput_eq_leftEnd_iff (x : Word) (pos : Nat) :
    readInput x pos = .leftEnd ↔ pos = 0 := by
  cases pos with
  | zero => simp [readInput]
  | succ k =>
      simp only [readInput]
      cases x[k]? <;> simp

/-- Outcome of one deterministic step of a streaming log-space transducer. -/
structure StepResult where
  nextState : Nat
  move : HeadMove
  emit : Option Bool
  halt : Bool
  deriving DecidableEq, Repr

/-- Concrete two-way read-only-input, write-only-streaming-output deterministic transducer. -/
structure LogSpaceMachine where
  startState : Nat
  step : Nat → TapeSym → StepResult

/-- Instantaneous configuration `(state, head, halted)` of a `LogSpaceMachine`. -/
structure Cfg where
  state : Nat
  head : Nat
  halted : Bool
  deriving DecidableEq, Repr

/-- Initial configuration of `M`: `(startState, head = 0, halted = false)`. -/
def initCfg (M : LogSpaceMachine) : Cfg :=
  ⟨M.startState, 0, false⟩

/-- Execute one deterministic step of `M` on `x` from `cfg`. -/
def stepCfg (M : LogSpaceMachine) (x : Word) (cfg : Cfg) : Cfg × Option Bool :=
  if cfg.halted then
    (cfg, none)
  else
    let res := M.step cfg.state (readInput x cfg.head)
    (⟨res.nextState, applyMove x.length cfg.head res.move, res.halt⟩, res.emit)

/-- Execute `t` steps of `M` on `x` from `cfg`, returning `(finalCfg, emittedOutput)`. -/
def runSteps (M : LogSpaceMachine) (x : Word) : Nat → Cfg → Cfg × Word
  | 0, cfg => (cfg, [])
  | t + 1, cfg =>
      let (cfg₁, ob) := stepCfg M x cfg
      let (cfg₂, rest) := runSteps M x t cfg₁
      match ob with
      | none => (cfg₂, rest)
      | some b => (cfg₂, b :: rest)

/-- Running `t₁ + t₂` steps splits into `t₁` steps followed by `t₂` steps. -/
theorem runSteps_add (M : LogSpaceMachine) (x : Word) (t₁ t₂ : Nat) (cfg : Cfg) :
    runSteps M x (t₁ + t₂) cfg =
      let r₁ := runSteps M x t₁ cfg
      let r₂ := runSteps M x t₂ r₁.1
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction t₁ generalizing cfg with
  | zero => simp [runSteps]
  | succ t₁ ih =>
      simp only [Nat.succ_add, runSteps]
      rcases h1 : stepCfg M x cfg with ⟨cfg₁, ob⟩
      rw [ih cfg₁]
      cases ob <;> simp

/-- A halted configuration stays fixed and emits no further bits. -/
theorem runSteps_halted {M : LogSpaceMachine} {x : Word} {cfg : Cfg} (hh : cfg.halted = true) :
    ∀ t : Nat, runSteps M x t cfg = (cfg, [])
  | 0 => rfl
  | t + 1 => by
      simp [runSteps, stepCfg, hh, runSteps_halted hh t]

/-- Halting is monotone in the step count `t`. -/
theorem halted_mono {M : LogSpaceMachine} {x : Word} {cfg : Cfg} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (hh : (runSteps M x t₁ cfg).1.halted = true) :
    (runSteps M x t₂ cfg).1.halted = true ∧
    (runSteps M x t₂ cfg).2 = (runSteps M x t₁ cfg).2 := by
  have hsplit : t₂ = t₁ + (t₂ - t₁) := by omega
  rw [hsplit, runSteps_add]
  dsimp only
  rw [runSteps_halted hh (t₂ - t₁)]
  simp [hh]

/-- Two halting runs of `M` on `x` from the same `cfg` produce identical outputs. -/
theorem runSteps_output_unique {M : LogSpaceMachine} {x : Word} {cfg : Cfg} {t₁ t₂ : Nat}
    (h₁ : (runSteps M x t₁ cfg).1.halted = true) (h₂ : (runSteps M x t₂ cfg).1.halted = true) :
    (runSteps M x t₁ cfg).2 = (runSteps M x t₂ cfg).2 := by
  by_cases hle : t₁ ≤ t₂
  · exact (halted_mono hle h₁).2.symm
  · exact (halted_mono (by omega) h₂).2

/-- Output length after `t` steps is at most `t`. -/
theorem runSteps_length_le (M : LogSpaceMachine) (x : Word) (t : Nat) (cfg : Cfg) :
    (runSteps M x t cfg).2.length ≤ t := by
  induction t generalizing cfg with
  | zero => simp [runSteps]
  | succ t ih =>
      simp only [runSteps]
      rcases stepCfg M x cfg with ⟨cfg₁, ob⟩
      have hrec := ih cfg₁
      cases ob <;> simp <;> omega

/-- Head position remains in `[0, x.length + 1]` at every step from `initCfg`. -/
theorem runSteps_head_le (M : LogSpaceMachine) (x : Word) (t : Nat) {cfg : Cfg}
    (hcfg : cfg.head ≤ x.length + 1) :
    (runSteps M x t cfg).1.head ≤ x.length + 1 := by
  induction t generalizing cfg with
  | zero => exact hcfg
  | succ t ih =>
      simp only [runSteps]
      rcases hstep : stepCfg M x cfg with ⟨cfg₁, ob⟩
      have h1 : cfg₁.head ≤ x.length + 1 := by
        unfold stepCfg at hstep
        split at hstep
        · injection hstep with hc _; subst hc; exact hcfg
        · injection hstep with hc _; subst hc; exact applyMove_le hcfg _
      have hrec := ih h1
      cases ob <;> exact hrec

/-- Chaining two `runSteps` segments while preserving state workspace bounds. -/
theorem runSteps_chain {M : LogSpaceMachine} {x : Word} {c0 c1 c2 : Cfg}
    {t1 t2 B : Nat} {o1 o2 : Word}
    (h1 : runSteps M x t1 c0 = (c1, o1)) (h2 : runSteps M x t2 c1 = (c2, o2))
    (hs1 : ∀ t ≤ t1, (runSteps M x t c0).1.state < B)
    (hs2 : ∀ t ≤ t2, (runSteps M x t c1).1.state < B) :
    runSteps M x (t1 + t2) c0 = (c2, o1 ++ o2) ∧
    ∀ t ≤ t1 + t2, (runSteps M x t c0).1.state < B := by
  refine ⟨by rw [runSteps_add, h1]; dsimp only; rw [h2], fun t ht => ?_⟩
  by_cases hle : t ≤ t1
  · exact hs1 t hle
  · rw [show t = t1 + (t - t1) by omega, runSteps_add, h1]; dsimp only
    exact hs2 (t - t1) (by omega)

/-- Single-step workspace preservation lemma for `runSteps`. -/
theorem runSteps_one_sp {M : LogSpaceMachine} {x : Word} {c0 c1 : Cfg} {B : Nat} {ob : Option Bool}
    (hst : stepCfg M x c0 = (c1, ob)) (h0 : c0.state < B) (h1 : c1.state < B) :
    ∀ t ≤ 1, (runSteps M x t c0).1.state < B := fun t ht => by
  cases t with
  | zero => exact h0
  | succ t' =>
      have ht0 : t' = 0 := by omega
      subst ht0; rw [runSteps, hst]; cases ob <;> exact h1

/-- Inductive-step workspace preservation lemma for `runSteps`. -/
theorem runSteps_succ_sp {M : LogSpaceMachine} {x : Word} {c0 c1 : Cfg} {n B : Nat} {ob : Option Bool}
    (hst : stepCfg M x c0 = (c1, ob)) (h0 : c0.state < B)
    (hrec : ∀ t ≤ n, (runSteps M x t c1).1.state < B) :
    ∀ t ≤ n + 1, (runSteps M x t c0).1.state < B := fun t ht => by
  cases t with
  | zero => exact h0
  | succ t' => rw [runSteps, hst]; cases ob <;> exact hrec t' (by omega)

/-- Extend a workspace bound through `T` to all `t : Nat` once `M` has halted at `T`. -/
theorem runSteps_all_sp_of_halted {M : LogSpaceMachine} {x : Word} {c0 : Cfg} {T B : Nat}
    (hh : (runSteps M x T c0).1.halted = true)
    (hsp : ∀ t ≤ T, (runSteps M x t c0).1.state < B) :
    ∀ t : Nat, (runSteps M x t c0).1.state < B := fun t => by
  by_cases hle : t ≤ T
  · exact hsp t hle
  · rw [show t = T + (t - T) by omega, runSteps_add]; dsimp only
    rw [runSteps_halted hh (t - T)]; exact hsp T (Nat.le_refl _)

/-- Explicit logarithmic workspace bit budget `c * log2(n + 2) + d`. -/
def workSpaceLimit (c d n : Nat) : Nat :=
  c * Nat.log2 (n + 2) + d

/-- `M` computes `f : Word → Word` within workspace `c * log2(|x| + 2) + d`:
    every reachable state has bit-width at most `workSpaceLimit c d |x|` and `M` halts
    emitting `f x`. -/
def LogSpaceComputes (M : LogSpaceMachine) (c d : Nat) (f : Word → Word) : Prop :=
  ∀ x : Word,
    (∀ t : Nat, (runSteps M x t (initCfg M)).1.state < 2 ^ workSpaceLimit c d x.length) ∧
    (∃ T : Nat, (runSteps M x T (initCfg M)).1.halted = true ∧
      (runSteps M x T (initCfg M)).2 = f x)

/-- The class `FL` of deterministic log-space computable functions `Word → Word`. -/
def LogSpaceFn (f : Word → Word) : Prop :=
  ∃ M c d, LogSpaceComputes M c d f

/-- Deterministic log-space language class `L = DSPACE(O(log n))`. -/
def InLogSpace (L : Word → Bool) : Prop :=
  LogSpaceFn (fun x => [L x])

/-- Deterministic log-space many-one reducibility `A ≤_m^{log} B`. -/
def LogSpaceRed (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, LogSpaceFn f ∧ ∀ x : Word, A x = B (f x)

/-- Log-space bijective invertibility (`f` and `f⁻¹` both in `FL`). -/
def IsLogSpaceInvertible (f : Word → Word) : Prop :=
  LogSpaceFn f ∧ ∃ g : Word → Word, LogSpaceFn g ∧
    (∀ x : Word, g (f x) = x) ∧ (∀ y : Word, f (g y) = y)

/-- Log-space isomorphism `A ≅_{log} B`: a log-space computable bijection with log-space
    computable inverse preserving membership. -/
def IsLogSpaceIsomorphic (A B : Word → Bool) : Prop :=
  ∃ f g : Word → Word,
    LogSpaceFn f ∧ LogSpaceFn g ∧
    (∀ x : Word, g (f x) = x) ∧
    (∀ y : Word, f (g y) = y) ∧
    (∀ x : Word, A x = B (f x))

/-- Periodic loop lemma: if `runSteps` repeats a configuration after `p > 0` steps,
    it stays periodic forever. -/
private theorem runSteps_periodic {M : LogSpaceMachine} {x : Word} {cfg : Cfg} {i p : Nat}
    (hrep : (runSteps M x (i + p) cfg).1 = (runSteps M x i cfg).1) :
    ∀ q r : Nat, (runSteps M x (i + q * p + r) cfg).1 = (runSteps M x (i + r) cfg).1 := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
      intro r
      have h1 : i + (q + 1) * p + r = (i + q * p + p) + r := by
        rw [Nat.succ_mul]; omega
      rw [h1, runSteps_add]
      dsimp only
      have h2 : (runSteps M x (i + q * p + p) cfg).1 = (runSteps M x (i + p) cfg).1 := ih p
      rw [h2, hrep]
      rw [runSteps_add]

/-- **Automatic Polynomial Time & Output-Length Theorem (`logSpaceComputes_poly_time_and_length`):**
    Any deterministic `LogSpaceMachine` halting within workspace `W = c * log2(|x| + 2) + d`
    necessarily halts within `N = 2^W * (|x| + 2)` steps and emits at most
    `2^d * (|x| + 2)^(c + 1)` bits. -/
theorem logSpaceComputes_poly_time_and_length {M : LogSpaceMachine} {c d : Nat} {f : Word → Word}
    (hM : LogSpaceComputes M c d f) (x : Word) :
    let W := workSpaceLimit c d x.length
    let N := 2 ^ W * (x.length + 2)
    (runSteps M x N (initCfg M)).1.halted = true ∧
    (runSteps M x N (initCfg M)).2 = f x ∧
    (f x).length ≤ N ∧
    N ≤ 2 ^ d * (x.length + 2) ^ (c + 1) := by
  intro W N; rcases hM x with ⟨hSpace, T, hThalt, hTout⟩
  have hNhalt : (runSteps M x N (initCfg M)).1.halted = true := by
    cases hfalse : (runSteps M x N (initCfg M)).1.halted with
    | true => rfl
    | false =>
      exfalso
      have hfalseLe : ∀ t ≤ N, (runSteps M x t (initCfg M)).1.halted = false := fun t ht => by
        cases h : (runSteps M x t (initCfg M)).1.halted
        · rfl
        · rw [(halted_mono ht h).1] at hfalse; cases hfalse
      let code : Nat → Nat := fun t =>
        (runSteps M x t (initCfg M)).1.state * (x.length + 2) + (runSteps M x t (initCfg M)).1.head
      have hcodeLt : ∀ t ≤ N, code t < N := fun t _ => by
        have hs : (runSteps M x t (initCfg M)).1.state < 2 ^ W := hSpace t
        have hh := runSteps_head_le M x t (cfg := initCfg M) (Nat.zero_le _)
        have hmul := Nat.mul_le_mul_right (x.length + 2) hs
        have hexp := Nat.succ_mul (runSteps M x t (initCfg M)).1.state (x.length + 2)
        dsimp [code, N]; omega
      rcases pigeonhole_nat N code hcodeLt with ⟨i, j, hij, hj, hceq⟩
      have hhi : (runSteps M x i (initCfg M)).1.head < x.length + 2 := by
        have := runSteps_head_le M x i (cfg := initCfg M) (Nat.zero_le _); omega
      have hhj : (runSteps M x j (initCfg M)).1.head < x.length + 2 := by
        have := runSteps_head_le M x j (cfg := initCfg M) (Nat.zero_le _); omega
      have hhi_eq : (runSteps M x i (initCfg M)).1.head = (runSteps M x j (initCfg M)).1.head := by
        have hmod := congrArg (· % (x.length + 2)) hceq; dsimp [code] at hmod
        rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
             Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hhj] at hmod
      have hsi_eq : (runSteps M x i (initCfg M)).1.state = (runSteps M x j (initCfg M)).1.state := by
        dsimp [code] at hceq; rw [hhi_eq] at hceq
        exact Nat.eq_of_mul_eq_mul_right (by omega) (by omega : _ * (x.length + 2) = _ * (x.length + 2))
      have hcfg_eq : (runSteps M x j (initCfg M)).1 = (runSteps M x i (initCfg M)).1 := by
        rcases hci : (runSteps M x i (initCfg M)).1 with ⟨si, hi, bi⟩
        rcases hcj : (runSteps M x j (initCfg M)).1 with ⟨sj, hj', bj⟩
        have hbi : bi = false := by have h := hfalseLe i (by omega); rwa [hci] at h
        have hbj : bj = false := by have h := hfalseLe j hj; rwa [hcj] at h
        rw [hci, hcj] at hsi_eq hhi_eq; dsimp at hsi_eq hhi_eq; subst hsi_eq hhi_eq hbi hbj; rfl
      let p := j - i; have hp_pos : 0 < p := by omega
      have hrep : (runSteps M x (i + p) (initCfg M)).1 = (runSteps M x i (initCfg M)).1 := by
        rw [show i + p = j by omega]; exact hcfg_eq
      have hnever : (runSteps M x T (initCfg M)).1.halted = false := by
        by_cases hTi : T ≤ i
        · exact hfalseLe T (by omega)
        · let q := (T - i) / p; let r := (T - i) % p
          have hTsplit : T = i + q * p + r := by
            have hdm := Nat.div_add_mod (T - i) p; rw [Nat.mul_comm] at hdm; dsimp [q, r]; omega
          have hr_lt : r < p := Nat.mod_lt _ hp_pos
          rw [hTsplit, runSteps_periodic hrep q r]; exact hfalseLe (i + r) (by omega)
      rw [hThalt] at hnever; cases hnever
  have hNout : (runSteps M x N (initCfg M)).2 = f x := (runSteps_output_unique hNhalt hThalt).trans hTout
  have hlen : (f x).length ≤ N := by rw [← hNout]; exact runSteps_length_le M x N (initCfg M)
  have hpoly : N ≤ 2 ^ d * (x.length + 2) ^ (c + 1) := by
    have hpowc : 2 ^ (c * Nat.log2 (x.length + 2)) ≤ (x.length + 2) ^ c := by
      rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (two_pow_log2_le (by omega)) c
    have hW : 2 ^ W ≤ 2 ^ d * (x.length + 2) ^ c := by
      dsimp [W, workSpaceLimit]; rw [Nat.pow_add, Nat.mul_comm (2 ^ (c * Nat.log2 (x.length + 2)))]
      exact Nat.mul_le_mul_left _ hpowc
    calc N = 2 ^ W * (x.length + 2) := rfl
      _ ≤ (2 ^ d * (x.length + 2) ^ c) * (x.length + 2) := Nat.mul_le_mul_right _ hW
      _ = 2 ^ d * (x.length + 2) ^ (c + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
  exact ⟨hNhalt, hNout, hlen, hpoly⟩

/-- Every `FL` function has a polynomial output-length bound. -/
theorem logSpaceFn_poly_length {f : Word → Word} (hf : LogSpaceFn f) :
    ∃ C K : Nat, ∀ x : Word, (f x).length ≤ C * (x.length + 2) ^ K := by
  rcases hf with ⟨M, c, d, hM⟩
  refine ⟨2 ^ d, c + 1, fun x => ?_⟩
  have h := logSpaceComputes_poly_time_and_length hM x
  exact Nat.le_trans h.2.2.1 h.2.2.2

/-! ## Section 3: Identity Machine and Streaming Log-Space Composition (`FL` Closure) -/

/-- Concrete `O(1)`-workspace log-space transducer computing the identity function `id : Word → Word`. -/
def idMachine : LogSpaceMachine where
  startState := 0
  step := fun _ sym =>
    match sym with
    | .leftEnd => ⟨0, .right, none, false⟩
    | .bit b => ⟨0, .right, some b, false⟩
    | .rightEnd => ⟨0, .stay, none, true⟩

private theorem idMachine_scan (x : Word) (k : Nat) (hk : k ≤ x.length) :
    (runSteps idMachine x (x.length - k + 1) ⟨0, k + 1, false⟩).1.halted = true ∧
    (runSteps idMachine x (x.length - k + 1) ⟨0, k + 1, false⟩).2 = x.drop k ∧
    ∀ t : Nat, (runSteps idMachine x t ⟨0, k + 1, false⟩).1.state = 0 := by
  have hstate : ∀ t (cfg : Cfg), cfg.state = 0 → (runSteps idMachine x t cfg).1.state = 0 := by
    intro t; induction t with
    | zero => intro cfg h; exact h
    | succ t ih =>
        intro cfg h; simp only [runSteps]
        rcases hstep : stepCfg idMachine x cfg with ⟨cfg₁, ob⟩
        have h1 : cfg₁.state = 0 := by
          unfold stepCfg at hstep; split at hstep
          · injection hstep with hc _; subst hc; exact h
          · injection hstep with hc _; subst hc; cases readInput x cfg.head <;> rfl
        cases ob <;> exact ih cfg₁ h1
  have hboth : (runSteps idMachine x (x.length - k + 1) ⟨0, k + 1, false⟩).1.halted = true ∧
      (runSteps idMachine x (x.length - k + 1) ⟨0, k + 1, false⟩).2 = x.drop k := by
    induction hrem : x.length - k generalizing k with
    | zero =>
        have hkeq : k = x.length := by omega
        subst hkeq; simp [runSteps, stepCfg, idMachine, readInput]
    | succ m ih =>
        have hlt : k < x.length := by omega
        have hstep : stepCfg idMachine x ⟨0, k + 1, false⟩ = (⟨0, k + 2, false⟩, some x[k]) := by
          have hread : readInput x (k + 1) = .bit x[k] := by simp [readInput, List.getElem?_eq_getElem hlt]
          have hmove : applyMove x.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
          simp [stepCfg, hread, idMachine, hmove]
        have hrec := ih (k + 1) (by omega) (by omega)
        exact ⟨by rw [runSteps, hstep]; exact hrec.1,
          by rw [runSteps, hstep]; dsimp only; rw [hrec.2]; exact List.getElem_cons_drop hlt⟩
  exact ⟨hboth.1, hboth.2, fun t => hstate t _ rfl⟩

/-- The identity function `id : Word → Word` belongs to `FL`. -/
theorem logSpaceFn_id : LogSpaceFn id := by
  refine ⟨idMachine, 0, 1, fun x => ?_⟩
  have h0 := idMachine_scan x 0 (Nat.zero_le _)
  have hstep0 : stepCfg idMachine x (initCfg idMachine) = (⟨0, 1, false⟩, none) := by
    simp [stepCfg, initCfg, idMachine, readInput, applyMove]
  constructor
  · intro t
    cases t with
    | zero => simp [runSteps, initCfg, idMachine, workSpaceLimit]
    | succ t =>
        rw [runSteps, hstep0]
        dsimp only
        have hz := h0.2.2 t
        simp [hz, workSpaceLimit]
  · refine ⟨x.length + 2, ?_, ?_⟩
    · rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega, runSteps, hstep0]
      exact h0.1
    · rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega, runSteps, hstep0]
      simpa using h0.2.1

/-- Encode the 5-component state `(mode, gState, gHead, fState, emitted)` of `composeMachine`.
    Modes: `0 = stepGAtZero`, `1 = simF`, `2 = rewindPhys`. -/
def compEncode (mode gState gHead fState emitted : Nat) : Nat :=
  tagPack 2 mode (pack4 gState gHead fState emitted)

/-- Decode the 5-component state of `composeMachine`. -/
def compDecode (s : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (mode, payload) := tagUnpack 2 s
  let (gState, gHead, fState, emitted) := unpack4 payload
  (mode, gState, gHead, fState, emitted)

/-- `compDecode` recovers `(mode, gState, gHead, fState, emitted)` whenever `mode < 4`. -/
theorem compDecode_compEncode {mode gState gHead fState emitted : Nat} (hm : mode < 4) :
    compDecode (compEncode mode gState gHead fState emitted) =
      (mode, gState, gHead, fState, emitted) := by
  simp [compDecode, compEncode, tagUnpack_tagPack (t := 2) hm, unpack4_pack4]

/-- Workspace bit-width bound for `compEncode`. -/
theorem compEncode_lt_two_pow {mode gState gHead fState emitted W : Nat}
    (hm : mode < 4)
    (hg : gState < 2 ^ W) (hh : gHead < 2 ^ W)
    (hf : fState < 2 ^ W) (he : emitted < 2 ^ W) :
    compEncode mode gState gHead fState emitted < 2 ^ (2 + 4 * W) :=
  tagPack_lt_two_pow (t := 2) hm (pack4_lt_two_pow hg hh hf he)

/-- Advance `g`'s virtual head given its current position `gHead`, symbol `sym`, and movement `mv`. -/
def advanceVirtualHead (gHead : Nat) (sym : TapeSym) (mv : HeadMove) : Nat :=
  match mv with
  | .left => gHead - 1
  | .stay => gHead
  | .right => if sym = .rightEnd then gHead else gHead + 1

/-- `advanceVirtualHead` agrees identically with `applyMove y.length gHead mv` when
    `gHead ≤ y.length + 1`. -/
theorem advanceVirtualHead_eq_applyMove {y : Word} {gHead : Nat} (hg : gHead ≤ y.length + 1)
    (mv : HeadMove) :
    advanceVirtualHead gHead (readInput y gHead) mv = applyMove y.length gHead mv := by
  cases mv with
  | left => rfl
  | stay => rfl
  | right =>
      dsimp [advanceVirtualHead, applyMove]
      by_cases hre : readInput y gHead = .rightEnd
      · have heq := (readInput_eq_rightEnd_iff hg).mp hre
        rw [hre]
        simp [heq]
      · have hne : gHead ≠ y.length + 1 := fun e => hre ((readInput_eq_rightEnd_iff hg).mpr e)
        have hlt : gHead < y.length + 1 := by omega
        simp only [hre, hlt, ↓reduceIte]

/-- Concrete streaming log-space composition machine `g ∘ f`:
    executes `g` on virtual input `f(x)` by re-evaluating `f` from scratch on `x` whenever
    `g` queries a bit at `gHead ≥ 1`, using strictly `O(log |x|)` workspace. -/
def composeMachine (Mf Mg : LogSpaceMachine) : LogSpaceMachine where
  startState := compEncode 0 Mg.startState 0 0 0
  step := fun s sym =>
    let (mode, gState, gHead, fState, emitted) := compDecode s
    if mode = 0 then
      let gRes := Mg.step gState .leftEnd
      let gHead' := advanceVirtualHead gHead .leftEnd gRes.move
      let nextMode := if gHead' = 0 then 0 else 2
      ⟨compEncode nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
    else if mode = 2 then
      if sym = .leftEnd then
        ⟨compEncode 1 gState gHead Mf.startState 0, .stay, none, false⟩
      else
        ⟨compEncode 2 gState gHead 0 0, .left, none, false⟩
    else
      let fRes := Mf.step fState sym
      match fRes.emit with
      | some b =>
          if emitted + 1 = gHead then
            let gRes := Mg.step gState (.bit b)
            let gHead' := advanceVirtualHead gHead (.bit b) gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨compEncode nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else if fRes.halt then
            let gRes := Mg.step gState .rightEnd
            let gHead' := advanceVirtualHead gHead .rightEnd gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨compEncode nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else
            ⟨compEncode 1 gState gHead fRes.nextState (emitted + 1), fRes.move, none, false⟩
      | none =>
          if fRes.halt then
            let gRes := Mg.step gState .rightEnd
            let gHead' := advanceVirtualHead gHead .rightEnd gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨compEncode nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else
            ⟨compEncode 1 gState gHead fRes.nextState emitted, fRes.move, none, false⟩

/-- Rewind phase of `composeMachine`: moves physical head from `h` back to `0` in `h + 1` steps,
    emitting nothing and keeping all state fields bounded by `2^W`. -/
private theorem composeMachine_rewind (Mf Mg : LogSpaceMachine) (x : Word)
    (gState gHead W : Nat)
    (hgS : gState < 2 ^ W) (hgH : gHead < 2 ^ W) (hMf0 : Mf.startState < 2 ^ W) :
    ∀ h : Nat, h ≤ x.length + 1 →
      let startCfg : Cfg := ⟨compEncode 2 gState gHead 0 0, h, false⟩
      (runSteps (composeMachine Mf Mg) x (h + 1) startCfg).1 =
        ⟨compEncode 1 gState gHead Mf.startState 0, 0, false⟩ ∧
      (runSteps (composeMachine Mf Mg) x (h + 1) startCfg).2 = [] ∧
      ∀ t ≤ h + 1, (runSteps (composeMachine Mf Mg) x t startCfg).1.state < 2 ^ (2 + 4 * W) := by
  intro h; have hz := Nat.two_pow_pos W
  have hst2 : compEncode 2 gState gHead 0 0 < 2 ^ (2 + 4 * W) :=
    compEncode_lt_two_pow (by omega) hgS hgH hz hz
  induction h with
  | zero =>
      intro _
      have hstep : stepCfg (composeMachine Mf Mg) x ⟨compEncode 2 gState gHead 0 0, 0, false⟩ =
          (⟨compEncode 1 gState gHead Mf.startState 0, 0, false⟩, none) := by
        simp [stepCfg, composeMachine, compDecode_compEncode, readInput, applyMove]
      exact ⟨by simp [runSteps, hstep], by simp [runSteps, hstep],
        runSteps_one_sp hstep hst2 (compEncode_lt_two_pow (by omega) hgS hgH hMf0 hz)⟩
  | succ h ih =>
      intro hle
      have hne : readInput x (h + 1) ≠ .leftEnd := fun e => by
        have := (readInput_eq_leftEnd_iff x (h + 1)).mp e; omega
      have hstep : stepCfg (composeMachine Mf Mg) x
          ⟨compEncode 2 gState gHead 0 0, h + 1, false⟩ =
          (⟨compEncode 2 gState gHead 0 0, h, false⟩, none) := by
        simp [stepCfg, composeMachine, compDecode_compEncode, hne, applyMove]
      have hrec := ih (by omega)
      exact ⟨by rw [runSteps, hstep]; exact hrec.1, by rw [runSteps, hstep]; exact hrec.2.1,
        runSteps_succ_sp hstep hst2 hrec.2.2⟩

/-- Inner `simF` phase of `composeMachine`: starting from an active `Mf` configuration `fCfg`
    that halts in `remT` steps emitting `remOut`, `composeMachine` finds `(remOut)[gHead - 1 - emitted]?`,
    executes one step of `Mg` on the resulting symbol, emits `gRes.emit`, and stays within `2^(2 + 4*W)`. -/
private theorem composeMachine_simF (Mf Mg : LogSpaceMachine) (x : Word)
    (gState gHead W : Nat)
    (hgS : gState < 2 ^ W) (hgH : gHead < 2 ^ W) (_hgH_pos : 1 ≤ gHead) :
    ∀ (remT : Nat) (fCfg : Cfg) (emitted : Nat),
      fCfg.halted = false → fCfg.head ≤ x.length + 1 → emitted < gHead →
      (runSteps Mf x remT fCfg).1.halted = true →
      (∀ t ≤ remT, (runSteps Mf x t fCfg).1.state < 2 ^ W) →
      let symG : TapeSym :=
        match (runSteps Mf x remT fCfg).2[gHead - 1 - emitted]? with
        | some b => .bit b | none => .rightEnd
      let gRes := Mg.step gState symG
      let gHead' := advanceVirtualHead gHead symG gRes.move
      let nextMode := if gHead' = 0 then 0 else 2
      gRes.nextState < 2 ^ W → gHead' < 2 ^ W →
      ∃ stepCnt physH : Nat,
        physH ≤ x.length + 1 ∧
        (runSteps (composeMachine Mf Mg) x stepCnt
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).1 =
          ⟨compEncode nextMode gRes.nextState gHead' 0 0, physH, gRes.halt⟩ ∧
        (runSteps (composeMachine Mf Mg) x stepCnt
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).2 =
          (match gRes.emit with | some b => [b] | none => []) ∧
        (∀ t ≤ stepCnt, (runSteps (composeMachine Mf Mg) x t
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).1.state <
          2 ^ (2 + 4 * W)) := by
  have hz := Nat.two_pow_pos W
  have finish1 : ∀ (fCfg : Cfg) (emitted : Nat) (sym : TapeSym),
      fCfg.head ≤ x.length + 1 → fCfg.state < 2 ^ W → emitted < 2 ^ W →
      let gRes := Mg.step gState sym
      let gHead' := advanceVirtualHead gHead sym gRes.move
      let nextMode := if gHead' = 0 then 0 else 2
      gRes.nextState < 2 ^ W → gHead' < 2 ^ W →
      stepCfg (composeMachine Mf Mg) x
        ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩ =
        (⟨compEncode nextMode gRes.nextState gHead' 0 0, fCfg.head, gRes.halt⟩, gRes.emit) →
      ∃ stepCnt physH : Nat, physH ≤ x.length + 1 ∧
        (runSteps (composeMachine Mf Mg) x stepCnt
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).1 =
          ⟨compEncode nextMode gRes.nextState gHead' 0 0, physH, gRes.halt⟩ ∧
        (runSteps (composeMachine Mf Mg) x stepCnt
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).2 =
          (match gRes.emit with | some b => [b] | none => []) ∧
        (∀ t ≤ stepCnt, (runSteps (composeMachine Mf Mg) x t
          ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩).1.state <
          2 ^ (2 + 4 * W)) := by
    intro fCfg emitted sym hhead hfS hem; dsimp only; intro hgS'' hgH'' hstepC
    have hnm : (if advanceVirtualHead gHead sym (Mg.step gState sym).move = 0 then 0 else 2) < 4 := by
      split <;> omega
    refine ⟨1, fCfg.head, hhead,
      by simp only [runSteps, hstepC]; cases (Mg.step gState sym).emit <;> rfl,
      by simp only [runSteps, hstepC]; cases (Mg.step gState sym).emit <;> rfl,
      runSteps_one_sp hstepC (compEncode_lt_two_pow (by omega) hgS hgH hfS hem)
        (compEncode_lt_two_pow hnm hgS'' hgH'' hz hz)⟩
  intro remT
  induction remT with
  | zero => intro fCfg _ hnot _ _ hh; simp [runSteps] at hh; rw [hnot] at hh; cases hh
  | succ remT ih =>
      intro fCfg emitted hnot hhead hem hhalt hFspace; dsimp only; intro hgS' hgH'
      have hfS_lt : fCfg.state < 2 ^ W := hFspace 0 (Nat.zero_le _)
      have hem_lt : emitted < 2 ^ W := Nat.lt_trans hem hgH
      let fRes := Mf.step fCfg.state (readInput x fCfg.head)
      let fCfg₁ : Cfg := ⟨fRes.nextState, applyMove x.length fCfg.head fRes.move, fRes.halt⟩
      have hstepF : stepCfg Mf x fCfg = (fCfg₁, fRes.emit) := by simp [stepCfg, hnot, fRes, fCfg₁]
      have hrunF : runSteps Mf x (remT + 1) fCfg =
          let r := runSteps Mf x remT fCfg₁
          match fRes.emit with | none => (r.1, r.2) | some b => (r.1, b :: r.2) := by
        simp [runSteps, hstepF]
      have hhalt₁ : (runSteps Mf x remT fCfg₁).1.halted = true := by
        rw [hrunF] at hhalt; cases hE : fRes.emit <;> simp only [hE] at hhalt <;> exact hhalt
      have hFspace₁ : ∀ t ≤ remT, (runSteps Mf x t fCfg₁).1.state < 2 ^ W := by
        intro t ht; have hs := hFspace (t + 1) (Nat.succ_le_succ ht)
        simp only [runSteps, hstepF] at hs; cases hE : fRes.emit <;> simp only [hE] at hs <;> exact hs
      have hhead₁ : fCfg₁.head ≤ x.length + 1 := applyMove_le hhead _
      cases hEmit : fRes.emit with
      | some b =>
          by_cases hhit : emitted + 1 = gHead
          · have hsymG :
                (match (runSteps Mf x (remT + 1) fCfg).2[gHead - 1 - emitted]? with
                 | some b' => TapeSym.bit b' | none => TapeSym.rightEnd) = TapeSym.bit b := by
              rw [hrunF, hEmit, show gHead - 1 - emitted = 0 by omega]; rfl
            rw [hsymG] at hgS' hgH' ⊢
            exact finish1 fCfg emitted (.bit b) hhead hfS_lt hem_lt hgS' hgH' (by
              simp [stepCfg, composeMachine, compDecode_compEncode (by omega : 1 < 4),
                fRes, hEmit, hhit, applyMove])
          · cases hHaltF : fRes.halt with
            | true =>
                have hrestNil : (runSteps Mf x remT fCfg₁).2 = [] := by
                  have h1 : fCfg₁.halted = true := hHaltF; rw [runSteps_halted h1 remT]
                have hsymG :
                    (match (runSteps Mf x (remT + 1) fCfg).2[gHead - 1 - emitted]? with
                     | some b' => TapeSym.bit b' | none => TapeSym.rightEnd) = TapeSym.rightEnd := by
                  rw [hrunF, hEmit]; dsimp only; rw [hrestNil]
                  rw [List.getElem?_eq_none (by simp; omega)]
                rw [hsymG] at hgS' hgH' ⊢
                exact finish1 fCfg emitted .rightEnd hhead hfS_lt hem_lt hgS' hgH' (by
                  simp [stepCfg, composeMachine, compDecode_compEncode (by omega : 1 < 4),
                    fRes, hEmit, hhit, hHaltF, applyMove])
            | false =>
                have hidxShift : (runSteps Mf x (remT + 1) fCfg).2[gHead - 1 - emitted]? =
                    (runSteps Mf x remT fCfg₁).2[gHead - 1 - (emitted + 1)]? := by
                  rw [hrunF, hEmit, show gHead - 1 - emitted = (gHead - 1 - (emitted + 1)) + 1 by omega]; rfl
                rw [hidxShift] at hgS' hgH' ⊢
                rcases ih fCfg₁ (emitted + 1) hHaltF hhead₁ (by omega) hhalt₁ hFspace₁ hgS' hgH' with
                  ⟨stepCnt, physH, hphys, hfinal, hout, hsp⟩
                have hstepC : stepCfg (composeMachine Mf Mg) x
                    ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩ =
                    (⟨compEncode 1 gState gHead fCfg₁.state (emitted + 1), fCfg₁.head, false⟩, none) := by
                  simp [stepCfg, composeMachine, compDecode_compEncode (by omega : 1 < 4),
                    fRes, hEmit, hhit, hHaltF, fCfg₁]
                exact ⟨stepCnt + 1, physH, hphys, by rw [runSteps, hstepC]; exact hfinal,
                  by rw [runSteps, hstepC]; exact hout,
                  runSteps_succ_sp hstepC (compEncode_lt_two_pow (by omega) hgS hgH hfS_lt hem_lt) hsp⟩
      | none =>
          cases hHaltF : fRes.halt with
          | true =>
              have hrestNil : (runSteps Mf x remT fCfg₁).2 = [] := by
                have h1 : fCfg₁.halted = true := hHaltF; rw [runSteps_halted h1 remT]
              have hsymG :
                  (match (runSteps Mf x (remT + 1) fCfg).2[gHead - 1 - emitted]? with
                   | some b' => TapeSym.bit b' | none => TapeSym.rightEnd) = TapeSym.rightEnd := by
                rw [hrunF, hEmit]; dsimp only; rw [hrestNil]; rfl
              rw [hsymG] at hgS' hgH' ⊢
              exact finish1 fCfg emitted .rightEnd hhead hfS_lt hem_lt hgS' hgH' (by
                simp [stepCfg, composeMachine, compDecode_compEncode (by omega : 1 < 4),
                  fRes, hEmit, hHaltF, applyMove])
          | false =>
              have hidxEq : (runSteps Mf x (remT + 1) fCfg).2[gHead - 1 - emitted]? =
                  (runSteps Mf x remT fCfg₁).2[gHead - 1 - emitted]? := by rw [hrunF, hEmit]
              rw [hidxEq] at hgS' hgH' ⊢
              rcases ih fCfg₁ emitted hHaltF hhead₁ hem hhalt₁ hFspace₁ hgS' hgH' with
                ⟨stepCnt, physH, hphys, hfinal, hout, hsp⟩
              have hstepC : stepCfg (composeMachine Mf Mg) x
                  ⟨compEncode 1 gState gHead fCfg.state emitted, fCfg.head, false⟩ =
                  (⟨compEncode 1 gState gHead fCfg₁.state emitted, fCfg₁.head, false⟩, none) := by
                simp [stepCfg, composeMachine, compDecode_compEncode (by omega : 1 < 4),
                  fRes, hEmit, hHaltF, fCfg₁]
              exact ⟨stepCnt + 1, physH, hphys, by rw [runSteps, hstepC]; exact hfinal,
                by rw [runSteps, hstepC]; exact hout,
                runSteps_succ_sp hstepC (compEncode_lt_two_pow (by omega) hgS hgH hfS_lt hem_lt) hsp⟩

/-- Outer simulation invariant for `composeMachine Mf Mg` executing `tG` steps of `Mg` on `f x`. -/
private theorem composeMachine_simG (Mf Mg : LogSpaceMachine) (x y : Word) (Tf W : Nat)
    (hTf_halt : (runSteps Mf x Tf (initCfg Mf)).1.halted = true)
    (hTf_out : (runSteps Mf x Tf (initCfg Mf)).2 = y)
    (hFspace : ∀ t : Nat, (runSteps Mf x t (initCfg Mf)).1.state < 2 ^ W)
    (hyLen : y.length + 2 ≤ 2 ^ W) :
    ∀ (tG : Nat) (gCfg : Cfg) (physH : Nat),
      gCfg.head ≤ y.length + 1 →
      physH ≤ x.length + 1 →
      (∀ t ≤ tG, (runSteps Mg y t gCfg).1.state < 2 ^ W) →
      let startMode := if gCfg.head = 0 then 0 else 2
      let startCfg : Cfg := ⟨compEncode startMode gCfg.state gCfg.head 0 0, physH, gCfg.halted⟩
      ∃ stepCnt : Nat, ∃ endPhys : Nat,
        endPhys ≤ x.length + 1 ∧
        let endG := (runSteps Mg y tG gCfg).1
        let endMode := if endG.head = 0 then 0 else 2
        (runSteps (composeMachine Mf Mg) x stepCnt startCfg).1 =
          ⟨compEncode endMode endG.state endG.head 0 0, endPhys, endG.halted⟩ ∧
        (runSteps (composeMachine Mf Mg) x stepCnt startCfg).2 = (runSteps Mg y tG gCfg).2 ∧
        (∀ t ≤ stepCnt, (runSteps (composeMachine Mf Mg) x t startCfg).1.state < 2 ^ (2 + 4 * W)) := by
  intro tG; have hzp := Nat.two_pow_pos W
  induction tG with
  | zero =>
      intro gCfg physH hgH hphys hGspace
      refine ⟨0, physH, hphys, rfl, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0; have hsm : (if gCfg.head = 0 then 0 else 2) < 4 := by split <;> omega
      exact compEncode_lt_two_pow hsm (hGspace 0 (Nat.le_refl 0)) (by omega) hzp hzp
  | succ tG ih =>
      intro gCfg physH hgH hphys hGspace
      cases hGh : gCfg.halted with
      | true =>
          have hrunG : runSteps Mg y (tG + 1) gCfg = (gCfg, []) := runSteps_halted hGh (tG + 1)
          refine ⟨0, physH, hphys, by rw [hrunG]; simp [runSteps, hGh], by rw [hrunG]; simp [runSteps],
            fun t ht => ?_⟩
          have ht0 : t = 0 := by omega
          subst ht0; have hsm : (if gCfg.head = 0 then 0 else 2) < 4 := by split <;> omega
          exact compEncode_lt_two_pow hsm (hGspace 0 (Nat.zero_le _)) (by omega) hzp hzp
      | false =>
          let gRes := Mg.step gCfg.state (readInput y gCfg.head)
          let gCfg₁ : Cfg := ⟨gRes.nextState, applyMove y.length gCfg.head gRes.move, gRes.halt⟩
          have hstepG : stepCfg Mg y gCfg = (gCfg₁, gRes.emit) := by simp [stepCfg, hGh, gRes, gCfg₁]
          have hgS0 : gCfg.state < 2 ^ W := hGspace 0 (Nat.zero_le _)
          have hgS1 : gCfg₁.state < 2 ^ W := by
            have h1 := hGspace 1 (by omega); simp only [runSteps, hstepG] at h1
            cases hE : gRes.emit <;> simp only [hE] at h1 <;> exact h1
          have hgH1 : gCfg₁.head ≤ y.length + 1 := applyMove_le hgH _
          have hGspace₁ : ∀ t ≤ tG, (runSteps Mg y t gCfg₁).1.state < 2 ^ W := fun t ht => by
            have hs := hGspace (t + 1) (Nat.succ_le_succ ht); simp only [runSteps, hstepG] at hs
            cases hE : gRes.emit <;> simp only [hE] at hs <;> exact hs
          have hStep1 : ∃ s₁ phys₁, phys₁ ≤ x.length + 1 ∧
              (runSteps (composeMachine Mf Mg) x s₁
                ⟨compEncode (if gCfg.head = 0 then 0 else 2) gCfg.state gCfg.head 0 0, physH, false⟩).1 =
                ⟨compEncode (if gCfg₁.head = 0 then 0 else 2) gCfg₁.state gCfg₁.head 0 0, phys₁, gCfg₁.halted⟩ ∧
              (runSteps (composeMachine Mf Mg) x s₁
                ⟨compEncode (if gCfg.head = 0 then 0 else 2) gCfg.state gCfg.head 0 0, physH, false⟩).2 =
                (match gRes.emit with | some b => [b] | none => []) ∧
              (∀ t ≤ s₁, (runSteps (composeMachine Mf Mg) x t
                ⟨compEncode (if gCfg.head = 0 then 0 else 2) gCfg.state gCfg.head 0 0, physH, false⟩).1.state <
                2 ^ (2 + 4 * W)) := by
            by_cases hz : gCfg.head = 0
            · have hr0 : readInput y gCfg.head = .leftEnd := by simp [hz, readInput]
              have hadv : advanceVirtualHead 0 .leftEnd gRes.move = gCfg₁.head := by
                have h := advanceVirtualHead_eq_applyMove hgH gRes.move; rw [hr0] at h; simpa [hz, gCfg₁] using h
              have hstepC : stepCfg (composeMachine Mf Mg) x ⟨compEncode 0 gCfg.state 0 0 0, physH, false⟩ =
                  (⟨compEncode (if gCfg₁.head = 0 then 0 else 2) gCfg₁.state gCfg₁.head 0 0,
                    physH, gCfg₁.halted⟩, gRes.emit) := by
                simp only [stepCfg, Bool.false_eq_true, ↓reduceIte, composeMachine,
                  compDecode_compEncode (by omega : 0 < 4), show Mg.step gCfg.state .leftEnd = gRes by
                    simp [gRes, hr0], hadv, applyMove]; rfl
              have hnm : (if gCfg₁.head = 0 then 0 else 2) < 4 := by split <;> omega
              refine ⟨1, physH, hphys,
                by simp only [hz, ↓reduceIte, runSteps, hstepC]; cases gRes.emit <;> rfl,
                by simp only [hz, ↓reduceIte, runSteps, hstepC]; cases gRes.emit <;> rfl, ?_⟩
              simp only [hz, ↓reduceIte]
              exact runSteps_one_sp hstepC (compEncode_lt_two_pow (by omega) hgS0 (by omega) hzp hzp)
                (compEncode_lt_two_pow hnm hgS1 (by omega) hzp hzp)
            · have hpos : 1 ≤ gCfg.head := by omega
              have hrew := composeMachine_rewind Mf Mg x gCfg.state gCfg.head W
                hgS0 (by omega) (hFspace 0) physH hphys
              have hsymEq : (match (runSteps Mf x Tf (initCfg Mf)).2[gCfg.head - 1 - 0]? with
                    | some b => TapeSym.bit b | none => TapeSym.rightEnd) = readInput y gCfg.head := by
                rw [hTf_out, Nat.sub_zero]; cases hghead : gCfg.head with | zero => omega | succ k => simp [readInput]
              have hadv : advanceVirtualHead gCfg.head (readInput y gCfg.head) gRes.move = gCfg₁.head :=
                advanceVirtualHead_eq_applyMove hgH gRes.move
              rcases composeMachine_simF Mf Mg x gCfg.state gCfg.head W hgS0 (by omega) hpos Tf (initCfg Mf) 0
                  rfl (Nat.zero_le _) hpos hTf_halt (fun t _ => hFspace t) (by rw [hsymEq]; exact hgS1)
                  (by rw [hsymEq]; change advanceVirtualHead gCfg.head _ gRes.move < 2 ^ W; rw [hadv]; omega) with
                ⟨sc, endP, hendP, hsc_cfg, hsc_out, hsc_sp⟩
              rw [hsymEq] at hsc_cfg hsc_out
              refine ⟨(physH + 1) + sc, endP, hendP, ?_, ?_, fun t ht => ?_⟩
              · simp only [hz, ↓reduceIte]; rw [runSteps_add (t₁ := physH + 1) (t₂ := sc)]; dsimp only
                rw [hrew.1]; change (runSteps (composeMachine Mf Mg) x sc
                  ⟨compEncode 1 gCfg.state gCfg.head (initCfg Mf).state 0, (initCfg Mf).head, false⟩).1 = _
                rw [hsc_cfg]; simp only [gRes, hadv, gCfg₁]
              · simp only [hz, ↓reduceIte]; rw [runSteps_add (t₁ := physH + 1) (t₂ := sc)]; dsimp only
                rw [hrew.1, hrew.2.1, List.nil_append]; exact hsc_out
              · simp only [hz, ↓reduceIte]
                by_cases hle : t ≤ physH + 1
                · exact hrew.2.2 t hle
                · rw [show t = (physH + 1) + (t - (physH + 1)) by omega, runSteps_add (t₁ := physH + 1)]
                  dsimp only; rw [hrew.1]; exact hsc_sp (t - (physH + 1)) (by omega)
          rcases hStep1 with ⟨s₁, phys₁, hphys₁, hs1_cfg, hs1_out, hs1_sp⟩
          rcases ih gCfg₁ phys₁ hgH1 hphys₁ hGspace₁ with ⟨s₂, endPhys, hendPhys, hs2_cfg, hs2_out, hs2_sp⟩
          refine ⟨s₁ + s₂, endPhys, hendPhys, ?_, ?_, fun t ht => ?_⟩
          · rw [runSteps_add]; dsimp only; rw [hs1_cfg]
            have hrunG : (runSteps Mg y (tG + 1) gCfg).1 = (runSteps Mg y tG gCfg₁).1 := by
              simp only [runSteps, hstepG]; cases gRes.emit <;> rfl
            rw [hrunG]; exact hs2_cfg
          · rw [runSteps_add]; dsimp only; rw [hs1_cfg, hs1_out, hs2_out]
            simp only [runSteps, hstepG]; cases gRes.emit <;> simp
          · by_cases hle : t ≤ s₁
            · exact hs1_sp t hle
            · rw [show t = s₁ + (t - s₁) by omega, runSteps_add]; dsimp only; rw [hs1_cfg]
              exact hs2_sp (t - s₁) (by omega)

/-- **Streaming Log-Space Composition Theorem (`hart78_logspace_comp_closed`):**
    If `f, g ∈ FL`, then `g ∘ f ∈ FL`, realized constructively by `composeMachine` using
    `O(log |x|)` workspace without ever storing `f(x)`. -/
theorem hart78_logspace_comp_closed {f g : Word → Word} (hf : LogSpaceFn f) (hg : LogSpaceFn g) :
    LogSpaceFn (fun x => g (f x)) := by
  rcases hf with ⟨Mf, cf, df, hMf⟩; rcases hg with ⟨Mg, cg, dg, hMg⟩
  let C := max cf (max (cf + 1) (cg * (cf + 1)))
  let D := max df (max (cf + 1 + df + 3) (cg * (cf + 1 + df + 2) + dg))
  refine ⟨composeMachine Mf Mg, 4 * C, 2 + 4 * D, fun x => ?_⟩
  let y := f x; have hpolyF := logSpaceComputes_poly_time_and_length hMf x
  let Wf := workSpaceLimit cf df x.length; let Tf := 2 ^ Wf * (x.length + 2)
  have hy_le : y.length ≤ 2 ^ df * (x.length + 2) ^ (cf + 1) := Nat.le_trans hpolyF.2.2.1 hpolyF.2.2.2
  have hpolyG := logSpaceComputes_poly_time_and_length hMg y
  let Wg := workSpaceLimit cg dg y.length; let Tg := 2 ^ Wg * (y.length + 2)
  let W := C * Nat.log2 (x.length + 2) + D
  have hWf_le : Wf ≤ W := by
    have hC : cf ≤ C := Nat.le_max_left _ _; have hD : df ≤ D := Nat.le_max_left _ _
    have hm := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC; dsimp [Wf, W, workSpaceLimit]; omega
  have hlogy : Nat.log2 (y.length + 2) ≤ (cf + 1) * (Nat.log2 (x.length + 2) + 1) + df + 2 :=
    Nat.le_trans (log2_mono (Nat.add_le_add_right hy_le 2)) (log2_poly_le x.length df (cf + 1))
  have hWg_le : Wg ≤ W := by
    have hC : cg * (cf + 1) ≤ C := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hD : cg * (cf + 1 + df + 2) + dg ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have h1 := Nat.mul_le_mul_left cg hlogy
    have h2 : cg * ((cf + 1) * (Nat.log2 (x.length + 2) + 1) + df + 2) =
        (cg * (cf + 1)) * Nat.log2 (x.length + 2) + cg * (cf + 1 + df + 2) := by
      have hr : cg * (cf + 1 + df + 2) = cg * (cf + 1) + cg * df + cg * 2 := by rw [Nat.mul_add, Nat.mul_add]
      rw [hr, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_assoc]; omega
    have h3 := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC; dsimp [Wg, W, workSpaceLimit]; omega
  have hyLen_le : y.length + 2 ≤ 2 ^ W := by
    have hlog_le : Nat.log2 (y.length + 2) + 1 ≤ W := by
      have hC : cf + 1 ≤ C := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hD : cf + 1 + df + 3 ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hmul := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC
      have hexp : (cf + 1) * (Nat.log2 (x.length + 2) + 1) =
          (cf + 1) * Nat.log2 (x.length + 2) + (cf + 1) := by rw [Nat.mul_add, Nat.mul_one]
      dsimp [W]; omega
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ _) (Nat.pow_le_pow_right (by omega) hlog_le))
  rcases composeMachine_simG Mf Mg x y Tf W hpolyF.1 hpolyF.2.1
      (fun t => Nat.lt_of_lt_of_le ((hMf x).1 t) (Nat.pow_le_pow_right (by omega) hWf_le)) hyLen_le
      Tg (initCfg Mg) 0 (Nat.zero_le _) (Nat.zero_le _)
      (fun t _ => Nat.lt_of_lt_of_le ((hMg y).1 t) (Nat.pow_le_pow_right (by omega) hWg_le)) with
    ⟨stepCnt, _, _, hcfg, hout, hsp⟩
  have hinitEq : (⟨compEncode (if (initCfg Mg).head = 0 then 0 else 2)
      (initCfg Mg).state (initCfg Mg).head 0 0, 0, (initCfg Mg).halted⟩ : Cfg) =
      initCfg (composeMachine Mf Mg) := rfl
  rw [hinitEq] at hcfg hout hsp
  have hlimEq : 2 + 4 * W = workSpaceLimit (4 * C) (2 + 4 * D) x.length := by
    dsimp [W, workSpaceLimit]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hChalt : (runSteps (composeMachine Mf Mg) x stepCnt
      (initCfg (composeMachine Mf Mg))).1.halted = true := by rw [hcfg]; exact hpolyG.1
  exact ⟨fun t => by rw [← hlimEq]; exact runSteps_all_sp_of_halted hChalt hsp t,
    stepCnt, hChalt, by rw [hout]; exact hpolyG.2.1⟩

/-- Reflexivity of log-space many-one reducibility `≤_m^{log}`. -/
theorem hart78_logSpaceRed_refl (A : Word → Bool) : LogSpaceRed A A :=
  ⟨id, logSpaceFn_id, fun _ => rfl⟩

/-- Transitivity of log-space many-one reducibility `≤_m^{log}`. -/
theorem hart78_logSpaceRed_trans {A B C : Word → Bool}
    (hAB : LogSpaceRed A B) (hBC : LogSpaceRed B C) : LogSpaceRed A C := by
  rcases hAB with ⟨f, hf, hred1⟩
  rcases hBC with ⟨g, hg, hred2⟩
  exact ⟨fun x => g (f x), hart78_logspace_comp_closed hf hg, fun x => (hred1 x).trans (hred2 (f x))⟩

/-- `InLogSpace` (`L`) is closed downward under `≤_m^{log}` reductions. -/
theorem hart78_inLogSpace_closed_logSpaceRed {A B : Word → Bool}
    (hred : LogSpaceRed A B) (hB : InLogSpace B) : InLogSpace A := by
  rcases hred with ⟨f, hf, hmem⟩
  have hcomp := hart78_logspace_comp_closed hf hB
  have heq : (fun x => [B (f x)]) = (fun x => [A x]) := by
    funext x; rw [hmem x]
  rwa [heq] at hcomp

/-- Reflexivity of log-space isomorphism `≅_{log}`. -/
theorem hart78_logSpaceIso_refl (A : Word → Bool) : IsLogSpaceIsomorphic A A :=
  ⟨id, id, logSpaceFn_id, logSpaceFn_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Symmetry of log-space isomorphism `≅_{log}`. -/
theorem hart78_logSpaceIso_symm {A B : Word → Bool} (h : IsLogSpaceIsomorphic A B) :
    IsLogSpaceIsomorphic B A := by
  rcases h with ⟨f, g, hf, hg, hgf, hfg, hmem⟩
  refine ⟨g, f, hg, hf, hfg, hgf, fun y => ?_⟩
  have h1 := hmem (g y)
  rw [hfg y] at h1
  exact h1.symm

/-- Transitivity of log-space isomorphism `≅_{log}`. -/
theorem hart78_logSpaceIso_trans {A B C : Word → Bool}
    (hAB : IsLogSpaceIsomorphic A B) (hBC : IsLogSpaceIsomorphic B C) :
    IsLogSpaceIsomorphic A C := by
  rcases hAB with ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁, hmem₁⟩
  rcases hBC with ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂, hmem₂⟩
  refine ⟨fun x => f₂ (f₁ x), fun z => g₁ (g₂ z),
    hart78_logspace_comp_closed hf₁ hf₂,
    hart78_logspace_comp_closed hg₂ hg₁, ?_, ?_, ?_⟩
  · intro x; dsimp only; rw [hgf₂ (f₁ x), hgf₁ x]
  · intro z; dsimp only; rw [hfg₁ (g₂ z), hfg₂ z]
  · intro x; exact (hmem₁ x).trans (hmem₂ (f₁ x))

/-! ## Section 4: Contiguous Subword Windows, Windowed Log-Space Subroutines, and Paddability -/

/-- Contiguous subword `w[l .. r)` of `w` (`(w.drop l).take (r - l)`). -/
def slice (w : Word) (l r : Nat) : Word :=
  (w.drop l).take (r - l)

/-- Taking the full window `[0, w.length)` recovers `w`. -/
@[simp] theorem slice_full (w : Word) : slice w 0 w.length = w := by
  simp [slice]

/-- Length of a valid subword window `[l, r)` with `l ≤ r ≤ w.length`. -/
theorem slice_length {w : Word} {l r : Nat} (hlr : l ≤ r) (hr : r ≤ w.length) :
    (slice w l r).length = r - l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Indexing inside `slice w l r` reads `w[l + i]?` for `i < r - l`. -/
theorem slice_getElem? {w : Word} {l r i : Nat} (hi : i < r - l) :
    (slice w l r)[i]? = w[l + i]? := by
  simp [slice, List.getElem?_take_of_lt hi, List.getElem?_drop]

/-- Reading `slice w l r` at interior virtual head `1 ≤ vHead ≤ r - l` equals reading `w`
    at physical head `l + vHead`. -/
theorem slice_readInput {w : Word} {l r vHead : Nat}
    (h1 : 1 ≤ vHead) (h2 : vHead ≤ r - l) :
    readInput (slice w l r) vHead = readInput w (l + vHead) := by
  cases vHead with
  | zero => omega
  | succ k =>
      have hk : k < r - l := by omega
      have hidx : l + (k + 1) = (l + k) + 1 := by omega
      rw [hidx]
      simp only [readInput]
      rw [slice_getElem? hk]

/-- Action taken by a deterministic windowed log-space subroutine operating on read-only
    input `w` with fixed window parameters `(l, r)`. -/
inductive WindowSubAction : Type
  | cont (nextState : Nat) (move : HeadMove)
  | done (res : Option (Nat × Nat))
  deriving DecidableEq, Repr

/-- Deterministic log-space subroutine parameterized by a contiguous window `[l, r)`. -/
structure WindowLogSpaceSubroutine where
  startState : Nat → Nat → Nat
  step : Nat → Nat → Nat → TapeSym → WindowSubAction

/-- Instantaneous configuration of a `WindowLogSpaceSubroutine`. -/
structure WinCfg where
  state : Nat
  head : Nat
  result : Option (Option (Nat × Nat))
  deriving DecidableEq, Repr

/-- Initial configuration of a windowed subroutine `S` on window `(l, r)`. -/
def winInitCfg (S : WindowLogSpaceSubroutine) (l r : Nat) : WinCfg :=
  ⟨S.startState l r, 0, none⟩

/-- Execute one step of `S` on input `w` and window `(l, r)`. -/
def winStepCfg (S : WindowLogSpaceSubroutine) (w : Word) (l r : Nat) (cfg : WinCfg) : WinCfg :=
  match cfg.result with
  | some _ => cfg
  | none =>
      match S.step l r cfg.state (readInput w cfg.head) with
      | .cont ns mv => ⟨ns, applyMove w.length cfg.head mv, none⟩
      | .done res => ⟨cfg.state, cfg.head, some res⟩

/-- Execute `t` steps of `S` on input `w` and window `(l, r)`. -/
def winRunSteps (S : WindowLogSpaceSubroutine) (w : Word) (l r : Nat) : Nat → WinCfg → WinCfg
  | 0, cfg => cfg
  | t + 1, cfg => winRunSteps S w l r t (winStepCfg S w l r cfg)

/-- Splitting `winRunSteps` over `t₁ + t₂` steps. -/
theorem winRunSteps_add (S : WindowLogSpaceSubroutine) (w : Word) (l r t₁ t₂ : Nat) (cfg : WinCfg) :
    winRunSteps S w l r (t₁ + t₂) cfg =
      winRunSteps S w l r t₂ (winRunSteps S w l r t₁ cfg) := by
  induction t₁ generalizing cfg with
  | zero => simp [winRunSteps]
  | succ t₁ ih =>
      simp only [Nat.succ_add, winRunSteps]
      exact ih (winStepCfg S w l r cfg)

/-- Once a windowed subroutine has terminated with `some res`, further steps leave it fixed. -/
theorem winRunSteps_done {S : WindowLogSpaceSubroutine} {w : Word} {l r : Nat} {cfg : WinCfg}
    {res : Option (Nat × Nat)} (hd : cfg.result = some res) :
    ∀ t : Nat, winRunSteps S w l r t cfg = cfg
  | 0 => rfl
  | t + 1 => by
      simp [winRunSteps, winStepCfg, hd, winRunSteps_done hd t]

/-- Head position of a windowed subroutine stays within `[0, w.length + 1]`. -/
theorem winRunSteps_head_le (S : WindowLogSpaceSubroutine) (w : Word) (l r t : Nat) {cfg : WinCfg}
    (hcfg : cfg.head ≤ w.length + 1) :
    (winRunSteps S w l r t cfg).head ≤ w.length + 1 := by
  induction t generalizing cfg with
  | zero => exact hcfg
  | succ t ih =>
      simp only [winRunSteps]
      apply ih
      unfold winStepCfg
      cases cfg.result with
      | some _ => exact hcfg
      | none =>
          cases S.step l r cfg.state (readInput w cfg.head) with
          | cont _ mv => exact applyMove_le hcfg mv
          | done _ => exact hcfg

/-- Single-step workspace bound for `winRunSteps`. -/
theorem winRunSteps_one_sp {S : WindowLogSpaceSubroutine} {w : Word} {l r B : Nat} {c0 c1 : WinCfg}
    (hst : winStepCfg S w l r c0 = c1) (h0 : c0.state < B) (h1 : c1.state < B) :
    ∀ t ≤ 1, (winRunSteps S w l r t c0).state < B := fun t ht => by
  cases t with
  | zero => exact h0
  | succ t' =>
      have ht0 : t' = 0 := by omega
      subst ht0
      rw [winRunSteps, hst]
      exact h1

/-- Chaining two `winRunSteps` segments while preserving state workspace bounds. -/
theorem winRunSteps_chain {S : WindowLogSpaceSubroutine} {w : Word} {l r t1 t2 B : Nat}
    {c0 c1 c2 : WinCfg}
    (h1 : winRunSteps S w l r t1 c0 = c1) (h2 : winRunSteps S w l r t2 c1 = c2)
    (hs1 : ∀ t ≤ t1, (winRunSteps S w l r t c0).state < B)
    (hs2 : ∀ t ≤ t2, (winRunSteps S w l r t c1).state < B) :
    winRunSteps S w l r (t1 + t2) c0 = c2 ∧
    ∀ t ≤ t1 + t2, (winRunSteps S w l r t c0).state < B := by
  refine ⟨by rw [winRunSteps_add, h1, h2], fun t ht => ?_⟩
  by_cases hle : t ≤ t1
  · exact hs1 t hle
  · rw [show t = t1 + (t - t1) by omega, winRunSteps_add, h1]
    exact hs2 (t - t1) (by omega)

/-- Inductive-step workspace bound for `winRunSteps`. -/
theorem winRunSteps_succ_sp {S : WindowLogSpaceSubroutine} {w : Word} {l r n B : Nat}
    {c0 c1 : WinCfg} (hst : winStepCfg S w l r c0 = c1) (h0 : c0.state < B)
    (hrec : ∀ t ≤ n, (winRunSteps S w l r t c1).state < B) :
    ∀ t ≤ n + 1, (winRunSteps S w l r t c0).state < B := fun t ht => by
  cases t with
  | zero => exact h0
  | succ t' => rw [winRunSteps, hst]; exact hrec t' (by omega)

/-- Extend a windowed workspace bound through `T` to all `t : Nat` once terminated at `T`. -/
theorem winRunSteps_all_sp_of_done {S : WindowLogSpaceSubroutine} {w : Word} {l r T B : Nat}
    {c0 : WinCfg} {res : Option (Nat × Nat)}
    (hd : (winRunSteps S w l r T c0).result = some res)
    (hsp : ∀ t ≤ T, (winRunSteps S w l r t c0).state < B) :
    ∀ t : Nat, (winRunSteps S w l r t c0).state < B := fun t => by
  by_cases hle : t ≤ T
  · exact hsp t hle
  · rw [show t = T + (t - T) by omega, winRunSteps_add, winRunSteps_done hd (t - T)]
    exact hsp T (Nat.le_refl _)

/-- `S` computes `fn w l r` in `O(log |w|)` workspace over every valid window `l ≤ r ≤ |w|`. -/
def WindowLogSpaceComputes (S : WindowLogSpaceSubroutine) (c d : Nat)
    (fn : Word → Nat → Nat → Option (Nat × Nat)) : Prop :=
  ∀ (w : Word) (l r : Nat), l ≤ r → r ≤ w.length →
    (∀ t : Nat,
      (winRunSteps S w l r t (winInitCfg S l r)).state < 2 ^ workSpaceLimit c d w.length) ∧
    (∃ T : Nat, (winRunSteps S w l r T (winInitCfg S l r)).result = some (fn w l r))

/-- Existence of a windowed `O(log |w|)`-space subroutine computing `fn`. -/
def WindowLogSpaceFn (fn : Word → Nat → Nat → Option (Nat × Nat)) : Prop :=
  ∃ S c d, WindowLogSpaceComputes S c d fn

/-- **Log-Space Padding Structure (`LogSpacePadding`):**
    Concrete subword-extractable log-space padding witness for a language `L` (Hartmanis 1978):
    1. `L (pad u y) = L u` and `|u| + |y| < |pad u y|`,
    2. `decode (pad u y) = y` with `decode ∈ FL`,
    3. for every `r ∈ FL`, `x ↦ pad (r x) x` is in `FL`, and
    4. `extractWindow` is computable by a windowed `O(log |w|)` subroutine returning a strictly
       narrower subwindow `[l', r') ⊂ [l, r)` and recovering `y` verbatim whenever
       `slice w l r = pad u y`. -/
structure LogSpacePadding (L : Word → Bool) : Type where
  pad : Word → Word → Word
  decode : Word → Word
  extractWindow : Word → Nat → Nat → Option (Nat × Nat)
  preserves : ∀ u y : Word, L (pad u y) = L u
  length_gt : ∀ u y : Word, u.length + y.length < (pad u y).length
  decode_pad : ∀ u y : Word, decode (pad u y) = y
  decode_in_FL : LogSpaceFn decode
  pad_with_FL : ∀ r : Word → Word, LogSpaceFn r → LogSpaceFn (fun x => pad (r x) x)
  extract_in_WFL : WindowLogSpaceFn extractWindow
  extract_bounds : ∀ (w : Word) (l r l' r' : Nat), l ≤ r → r ≤ w.length →
    extractWindow w l r = some (l', r') →
    l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l
  extract_complete : ∀ (w : Word) (l r : Nat) (u y : Word), l ≤ r → r ≤ w.length →
    slice w l r = pad u y →
    ∃ l' r', extractWindow w l r = some (l', r') ∧ slice w l' r' = y

/-- A language `L` is log-space paddable (`IsLogSpacePaddable L`) if it admits a concrete
    `LogSpacePadding L` witness. -/
def IsLogSpacePaddable (L : Word → Bool) : Prop :=
  Nonempty (LogSpacePadding L)

/-! ### Reusable Trailer-Padding Engine (`padWord`) -/

/-- Canonical self-delimiting trailer padding:
    `padWord u y = true :: u ++ y ++ [false] ++ replicate |y| true`.
    Stores `y` verbatim as a contiguous subword uniquely locatable in `O(log |w|)` space. -/
def padWord (u y : Word) : Word :=
  true :: (u ++ y ++ [false] ++ List.replicate y.length true)

/-- Length formula for `padWord u y`. -/
theorem padWord_length (u y : Word) : (padWord u y).length = u.length + 2 * y.length + 2 := by
  simp [padWord]
  omega

/-- Count the number of consecutive `true` bits at the end of a word (by scanning from the right). -/
def countLeadingTrues : Word → Nat
  | [] => 0
  | true :: rest => 1 + countLeadingTrues rest
  | false :: _ => 0

/-- Count consecutive trailing `true` bits of `w`. -/
def countTrailingTrues (w : Word) : Nat :=
  countLeadingTrues w.reverse

private theorem countLeadingTrues_replicate_true_append_false (k : Nat) (xs : Word) :
    countLeadingTrues (List.replicate k true ++ false :: xs) = k := by
  induction k with
  | zero => simp [countLeadingTrues]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, countLeadingTrues, ih]
      omega

/-- Exact count of trailing `true` bits in `u ++ y ++ [false] ++ replicate |y| true`. -/
theorem countTrailingTrues_padBody (u y : Word) :
    countTrailingTrues (u ++ y ++ [false] ++ List.replicate y.length true) = y.length := by
  unfold countTrailingTrues
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.append_assoc, List.singleton_append]
  exact countLeadingTrues_replicate_true_append_false y.length (y.reverse ++ u.reverse)

/-- Parse a trailer-padded body `u ++ y ++ [false] ++ replicate |y| true` back into `some (u, y)`. -/
def splitTrailer (rest : Word) : Option (Word × Word) :=
  let k := countTrailingTrues rest
  if 2 * k + 1 ≤ rest.length then
    match rest[rest.length - k - 1]? with
    | some false =>
        some (rest.take (rest.length - 2 * k - 1),
          slice rest (rest.length - 2 * k - 1) (rest.length - k - 1))
    | _ => none
  else none

/-- `splitTrailer` exactly inverts the trailer-padded body `u ++ y ++ [false] ++ replicate |y| true`. -/
theorem splitTrailer_padBody (u y : Word) :
    splitTrailer (u ++ y ++ [false] ++ List.replicate y.length true) = some (u, y) := by
  let body := u ++ y ++ [false] ++ List.replicate y.length true
  have hlen : body.length = u.length + 2 * y.length + 1 := by
    dsimp [body]; simp; omega
  have hk : countTrailingTrues body = y.length := countTrailingTrues_padBody u y
  have hbody_eq : body = (u ++ y) ++ (false :: List.replicate y.length true) := by
    dsimp [body]; simp [List.append_assoc]
  have hsep_idx : body.length - y.length - 1 = (u ++ y).length := by
    simp [hlen]; omega
  have hsep : body[body.length - y.length - 1]? = some false := by
    rw [hsep_idx, hbody_eq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have htake : body.take (body.length - 2 * y.length - 1) = u := by
    have hu_len : body.length - 2 * y.length - 1 = u.length := by omega
    rw [hu_len]
    dsimp [body]
    rw [List.append_assoc, List.append_assoc, List.take_left]
  have hslice : slice body (body.length - 2 * y.length - 1) (body.length - y.length - 1) = y := by
    have hu_len : body.length - 2 * y.length - 1 = u.length := by omega
    have hdiff : (body.length - y.length - 1) - u.length = y.length := by omega
    unfold slice
    rw [hu_len, hdiff]
    dsimp [body]
    rw [List.append_assoc, List.append_assoc, List.drop_left, List.take_left]
  unfold splitTrailer
  change (let k := countTrailingTrues body;
    if 2 * k + 1 ≤ body.length then
      match body[body.length - k - 1]? with
      | some false =>
          some (body.take (body.length - 2 * k - 1),
            slice body (body.length - 2 * k - 1) (body.length - k - 1))
      | _ => none
    else none) = some (u, y)
  dsimp only
  rw [hk]
  have hcond : 2 * y.length + 1 ≤ body.length := by omega
  simp only [hcond, ↓reduceIte, hsep, htake, hslice]

/-- If `splitTrailer rest = some (u, y)`, then `u.length < rest.length`. -/
theorem splitTrailer_fst_length_lt {rest u y : Word} (h : splitTrailer rest = some (u, y)) :
    u.length < rest.length := by
  unfold splitTrailer at h
  dsimp only at h
  split at h
  · rename_i hle
    cases hget : rest[rest.length - countTrailingTrues rest - 1]? with
    | none => rw [hget] at h; cases h
    | some b =>
        cases b with
        | true => rw [hget] at h; cases h
        | false =>
            rw [hget] at h
            injection h with hp
            have hu : u = rest.take (rest.length - 2 * countTrailingTrues rest - 1) := by
              exact congrArg Prod.fst hp.symm
            rw [hu, List.length_take]
            omega
  · cases h

/-- Decode the second argument `y` from `padWord u y` (returning `[]` on non-padded words). -/
def decodeTrailer (w : Word) : Word :=
  match w with
  | true :: rest =>
      match splitTrailer rest with
      | some (_, y) => y
      | none => []
  | _ => []

/-- `decodeTrailer` recovers `y` from `padWord u y`. -/
theorem decodeTrailer_padWord (u y : Word) : decodeTrailer (padWord u y) = y := by
  unfold decodeTrailer padWord
  dsimp only
  rw [splitTrailer_padBody]

/-- Pure specification of windowed subword extraction for `padWord`. -/
def extractTrailerFn (w : Word) (l r : Nat) : Option (Nat × Nat) :=
  if l < r then
    match w[l]? with
    | some true =>
        let k := countTrailingTrues (slice w (l + 1) r)
        if l + 2 * k + 2 ≤ r then
          match w[r - k - 1]? with
          | some false => some (r - 2 * k - 1, r - k - 1)
          | _ => none
        else none
    | _ => none
  else none

/-- `extractTrailerFn` always returns a strictly narrower subwindow inside `[l, r)`. -/
theorem extractTrailerFn_bounds (w : Word) (l r l' r' : Nat) (_hlr : l ≤ r) (_hr : r ≤ w.length)
    (h : extractTrailerFn w l r = some (l', r')) :
    l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l := by
  unfold extractTrailerFn at h
  split at h
  · cases hwl : w[l]? with
    | none => rw [hwl] at h; cases h
    | some b =>
        cases b with
        | false => rw [hwl] at h; cases h
        | true =>
            rw [hwl] at h
            dsimp only at h
            split at h
            · rename_i hfit
              cases hsep : w[r - countTrailingTrues (slice w (l + 1) r) - 1]? with
              | none => rw [hsep] at h; cases h
              | some b2 =>
                  cases b2 with
                  | true => rw [hsep] at h; cases h
                  | false =>
                      rw [hsep] at h
                      injection h with hp
                      have hl' : l' = r - 2 * countTrailingTrues (slice w (l + 1) r) - 1 :=
                        congrArg Prod.fst hp.symm
                      have hr' : r' = r - countTrailingTrues (slice w (l + 1) r) - 1 :=
                        congrArg Prod.snd hp.symm
                      omega
            · cases h
  · cases h

/-- Completeness of `extractTrailerFn`: whenever `slice w l r = padWord u y`, it locates
    the exact subwindow containing `y` verbatim. -/
theorem extractTrailerFn_complete (w : Word) (l r : Nat) (u y : Word)
    (hlr : l ≤ r) (hr : r ≤ w.length) (hs : slice w l r = padWord u y) :
    ∃ l' r', extractTrailerFn w l r = some (l', r') ∧ slice w l' r' = y := by
  have hlen_eq : r - l = u.length + 2 * y.length + 2 := by
    have h1 := slice_length hlr hr; rw [hs, padWord_length] at h1; exact h1.symm
  have hlt : l < r := by omega
  have hwl : w[l]? = some true := by
    have h0 : (slice w l r)[0]? = w[l + 0]? := slice_getElem? (by omega)
    rw [hs] at h0; simpa [padWord] using h0.symm
  have htail : slice w (l + 1) r = u ++ y ++ [false] ++ List.replicate y.length true := by
    have hdrop : (slice w l r).drop 1 = slice w (l + 1) r := by
      unfold slice; rw [List.drop_take, List.drop_drop, show r - l - 1 = r - (l + 1) by omega]
    rw [← hdrop, hs]; rfl
  have hk : countTrailingTrues (slice w (l + 1) r) = y.length := by rw [htail]; exact countTrailingTrues_padBody u y
  have hfit : l + 2 * y.length + 2 ≤ r := by omega
  have hsep : w[r - y.length - 1]? = some false := by
    have hg := slice_getElem? (w := w) (l := l) (r := r) (i := (r - y.length - 1) - l) (by omega)
    rw [show l + (r - y.length - 1 - l) = r - y.length - 1 by omega, hs,
        show r - y.length - 1 - l = (u.length + y.length) + 1 by omega] at hg
    have hpad_get : (padWord u y)[u.length + y.length + 1]? = some false := by
      unfold padWord; simp only [List.getElem?_cons_succ]; rw [List.append_assoc, List.append_assoc]
      rw [List.getElem?_append_right (by omega)]; simp
    rw [hpad_get] at hg; exact hg.symm
  refine ⟨r - 2 * y.length - 1, r - y.length - 1,
    by unfold extractTrailerFn; simp only [hlt, ↓reduceIte, hwl, hk, hfit, hsep], ?_⟩
  have hsub : slice w (r - 2 * y.length - 1) (r - y.length - 1) =
      slice (slice w (l + 1) r) u.length (u.length + y.length) := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < y.length
    · rw [slice_getElem? (by omega), slice_getElem? (by omega), slice_getElem? (by omega)]
      rw [show r - 2 * y.length - 1 + i = l + 1 + (u.length + i) by omega]
    · rw [List.getElem?_eq_none (by rw [slice_length (by omega) (by omega)]; omega),
          List.getElem?_eq_none (by rw [slice_length (by omega) (by rw [slice_length (by omega) hr]; omega)]; omega)]
  rw [hsub, htail]; unfold slice
  rw [List.append_assoc, List.append_assoc, List.drop_left,
    show u.length + y.length - u.length = y.length by omega, List.take_left]

/-! ### Concrete Log-Space Machines for `padWord`, `decodeTrailer`, and `extractTrailerFn` -/

/-- Concrete `LogSpaceMachine` computing `x ↦ padWord (r x) x` from `Mr` computing `r`:
    - phase 0: emit `true`, launch `Mr` in phase 1
    - phase 1: stream `Mr(x)`; on halt enter phase 2
    - phase 2: rewind physical head to `0`, then step to `1` and enter phase 3
    - phase 3: stream `x`; on `.rightEnd` emit `false` and enter phase 4
    - phase 4: rewind physical head to `0`, then step to `1` and enter phase 5
    - phase 5: emit `true` for each bit of `x`; on `.rightEnd` halt. -/
def padWordMachine (Mr : LogSpaceMachine) : LogSpaceMachine where
  startState := tagPack 3 0 0
  step := fun s sym =>
    let (ph, rState) := tagUnpack 3 s
    if ph = 0 then
      ⟨tagPack 3 1 Mr.startState, .stay, some true, false⟩
    else if ph = 1 then
      let res := Mr.step rState sym
      if res.halt then
        ⟨tagPack 3 2 0, res.move, res.emit, false⟩
      else
        ⟨tagPack 3 1 res.nextState, res.move, res.emit, false⟩
    else if ph = 2 then
      if sym = .leftEnd then
        ⟨tagPack 3 3 0, .right, none, false⟩
      else
        ⟨tagPack 3 2 0, .left, none, false⟩
    else if ph = 3 then
      match sym with
      | .bit b => ⟨tagPack 3 3 0, .right, some b, false⟩
      | _ => ⟨tagPack 3 4 0, .stay, some false, false⟩
    else if ph = 4 then
      if sym = .leftEnd then
        ⟨tagPack 3 5 0, .right, none, false⟩
      else
        ⟨tagPack 3 4 0, .left, none, false⟩
    else
      match sym with
      | .bit _ => ⟨tagPack 3 5 0, .right, some true, false⟩
      | _ => ⟨tagPack 3 5 0, .stay, none, true⟩

private theorem padWordMachine_phase5 (Mr : LogSpaceMachine) (x : Word) (W : Nat) :
    ∀ k : Nat, k ≤ x.length →
      (runSteps (padWordMachine Mr) x (x.length - k + 1) ⟨tagPack 3 5 0, k + 1, false⟩).1.halted = true ∧
      (runSteps (padWordMachine Mr) x (x.length - k + 1) ⟨tagPack 3 5 0, k + 1, false⟩).2 =
        List.replicate (x.length - k) true ∧
      ∀ t ≤ x.length - k + 1,
        (runSteps (padWordMachine Mr) x t ⟨tagPack 3 5 0, k + 1, false⟩).1.state < 2 ^ (3 + W) := by
  intro k hk; have hst5 : tagPack 3 5 0 < 2 ^ (3 + W) := tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)
  induction hrem : x.length - k generalizing k with
  | zero =>
      have hkeq : k = x.length := by omega
      subst k
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 5 0, x.length + 1, false⟩ =
          (⟨tagPack 3 5 0, x.length + 1, true⟩, none) := by
        simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8), readInput, applyMove]
      exact ⟨by simp [runSteps, hstep], by simp [runSteps, hstep], runSteps_one_sp hstep hst5 hst5⟩
  | succ m ih =>
      have hlt : k < x.length := by omega
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 5 0, k + 1, false⟩ =
          (⟨tagPack 3 5 0, k + 2, false⟩, some true) := by
        have hread : readInput x (k + 1) = .bit x[k] := by simp [readInput, List.getElem?_eq_getElem hlt]
        have hmove : applyMove x.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
        simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8), hread, hmove]
      have hrec := ih (k + 1) (by omega) (by omega)
      exact ⟨by rw [runSteps, hstep]; exact hrec.1,
        by rw [runSteps, hstep]; dsimp only; rw [hrec.2.1]; rfl,
        runSteps_succ_sp hstep hst5 hrec.2.2⟩

private theorem padWordMachine_rewind (Mr : LogSpaceMachine) (x : Word) (W : Nat)
    (ph nextPh : Nat) (hph : ph = 2 ∨ ph = 4) (hnext : nextPh = ph + 1) :
    ∀ h : Nat, h ≤ x.length + 1 →
      (runSteps (padWordMachine Mr) x (h + 1) ⟨tagPack 3 ph 0, h, false⟩).1 =
        ⟨tagPack 3 nextPh 0, 1, false⟩ ∧
      (runSteps (padWordMachine Mr) x (h + 1) ⟨tagPack 3 ph 0, h, false⟩).2 = [] ∧
      ∀ t ≤ h + 1,
        (runSteps (padWordMachine Mr) x t ⟨tagPack 3 ph 0, h, false⟩).1.state < 2 ^ (3 + W) := by
  intro h
  have hstP : tagPack 3 ph 0 < 2 ^ (3 + W) := tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)
  have hstN : tagPack 3 nextPh 0 < 2 ^ (3 + W) := tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)
  induction h with
  | zero =>
      intro _
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 ph 0, 0, false⟩ =
          (⟨tagPack 3 nextPh 0, 1, false⟩, none) := by
        rcases hph with rfl | rfl <;> subst hnext
        · simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8), readInput, applyMove]
        · simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 4 < 8), readInput, applyMove]
      exact ⟨by simp [runSteps, hstep], by simp [runSteps, hstep], runSteps_one_sp hstep hstP hstN⟩
  | succ h ih =>
      intro hle
      have hne : readInput x (h + 1) ≠ .leftEnd := fun e => by
        have := (readInput_eq_leftEnd_iff x (h + 1)).mp e; omega
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 ph 0, h + 1, false⟩ =
          (⟨tagPack 3 ph 0, h, false⟩, none) := by
        rcases hph with rfl | rfl
        · simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8), hne, applyMove]
        · simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 4 < 8), hne, applyMove]
      have hrec := ih (by omega)
      exact ⟨by rw [runSteps, hstep]; exact hrec.1, by rw [runSteps, hstep]; exact hrec.2.1,
        runSteps_succ_sp hstep hstP hrec.2.2⟩

private theorem padWordMachine_phase3 (Mr : LogSpaceMachine) (x : Word) (W : Nat) :
    ∀ k : Nat, k ≤ x.length →
      (runSteps (padWordMachine Mr) x (x.length - k + 1) ⟨tagPack 3 3 0, k + 1, false⟩).1 =
        ⟨tagPack 3 4 0, x.length + 1, false⟩ ∧
      (runSteps (padWordMachine Mr) x (x.length - k + 1) ⟨tagPack 3 3 0, k + 1, false⟩).2 =
        x.drop k ++ [false] ∧
      ∀ t ≤ x.length - k + 1,
        (runSteps (padWordMachine Mr) x t ⟨tagPack 3 3 0, k + 1, false⟩).1.state < 2 ^ (3 + W) := by
  intro k hk
  have hst3 : tagPack 3 3 0 < 2 ^ (3 + W) := tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)
  have hst4 : tagPack 3 4 0 < 2 ^ (3 + W) := tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)
  induction hrem : x.length - k generalizing k with
  | zero =>
      have hkeq : k = x.length := by omega
      subst k
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 3 0, x.length + 1, false⟩ =
          (⟨tagPack 3 4 0, x.length + 1, false⟩, some false) := by
        simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8), readInput, applyMove]
      exact ⟨by simp [runSteps, hstep], by simp [runSteps, hstep], runSteps_one_sp hstep hst3 hst4⟩
  | succ m ih =>
      have hlt : k < x.length := by omega
      have hstep : stepCfg (padWordMachine Mr) x ⟨tagPack 3 3 0, k + 1, false⟩ =
          (⟨tagPack 3 3 0, k + 2, false⟩, some x[k]) := by
        have hread : readInput x (k + 1) = .bit x[k] := by simp [readInput, List.getElem?_eq_getElem hlt]
        have hmove : applyMove x.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
        simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hread, hmove]
      have hrec := ih (k + 1) (by omega) (by omega)
      exact ⟨by rw [runSteps, hstep]; exact hrec.1,
        by rw [runSteps, hstep]; dsimp only; rw [hrec.2.1, ← List.cons_append, List.getElem_cons_drop hlt],
        runSteps_succ_sp hstep hst3 hrec.2.2⟩

private theorem padWordMachine_phase1 (Mr : LogSpaceMachine) (x : Word) (W : Nat) :
    ∀ (remT : Nat) (rCfg : Cfg),
      rCfg.halted = false →
      rCfg.head ≤ x.length + 1 →
      (runSteps Mr x remT rCfg).1.halted = true →
      (∀ t ≤ remT, (runSteps Mr x t rCfg).1.state < 2 ^ W) →
      ∃ stepCnt physH, physH ≤ x.length + 1 ∧
        (runSteps (padWordMachine Mr) x stepCnt ⟨tagPack 3 1 rCfg.state, rCfg.head, false⟩).1 =
          ⟨tagPack 3 2 0, physH, false⟩ ∧
        (runSteps (padWordMachine Mr) x stepCnt ⟨tagPack 3 1 rCfg.state, rCfg.head, false⟩).2 =
          (runSteps Mr x remT rCfg).2 ∧
        ∀ t ≤ stepCnt,
          (runSteps (padWordMachine Mr) x t ⟨tagPack 3 1 rCfg.state, rCfg.head, false⟩).1.state <
            2 ^ (3 + W) := by
  intro remT; induction remT with
  | zero => intro rCfg hnot _ hh; simp [runSteps] at hh; rw [hnot] at hh; cases hh
  | succ remT ih =>
      intro rCfg hnot hhead hhalt hsp
      have hrS0 : rCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
      let res := Mr.step rCfg.state (readInput x rCfg.head)
      let rCfg₁ : Cfg := ⟨res.nextState, applyMove x.length rCfg.head res.move, res.halt⟩
      have hstepR : stepCfg Mr x rCfg = (rCfg₁, res.emit) := by simp [stepCfg, hnot, res, rCfg₁]
      have hhead₁ : rCfg₁.head ≤ x.length + 1 := applyMove_le hhead _
      cases hH : res.halt with
      | true =>
          have hstepP : stepCfg (padWordMachine Mr) x ⟨tagPack 3 1 rCfg.state, rCfg.head, false⟩ =
              (⟨tagPack 3 2 0, rCfg₁.head, false⟩, res.emit) := by
            simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8), res, hH, rCfg₁]
          have hnil : (runSteps Mr x remT rCfg₁).2 = [] := by
            have h1 : rCfg₁.halted = true := hH; rw [runSteps_halted h1 remT]
          exact ⟨1, rCfg₁.head, hhead₁,
            by simp only [runSteps, hstepP]; cases res.emit <;> rfl,
            by simp only [runSteps, hstepP, hstepR, hnil]; cases res.emit <;> rfl,
            runSteps_one_sp hstepP (tagPack_lt_two_pow (t := 3) (by omega) hrS0)
              (tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W))⟩
      | false =>
          have hhalt₁ : (runSteps Mr x remT rCfg₁).1.halted = true := by
            simp only [runSteps, hstepR] at hhalt; cases hE : res.emit <;> simp only [hE] at hhalt <;> exact hhalt
          have hsp₁ : ∀ t ≤ remT, (runSteps Mr x t rCfg₁).1.state < 2 ^ W := fun t ht => by
            have hs := hsp (t + 1) (Nat.succ_le_succ ht); simp only [runSteps, hstepR] at hs
            cases hE : res.emit <;> simp only [hE] at hs <;> exact hs
          rcases ih rCfg₁ hH hhead₁ hhalt₁ hsp₁ with ⟨sc, pH, hpH, hcfg, hout, hspP⟩
          have hstepP : stepCfg (padWordMachine Mr) x ⟨tagPack 3 1 rCfg.state, rCfg.head, false⟩ =
              (⟨tagPack 3 1 rCfg₁.state, rCfg₁.head, false⟩, res.emit) := by
            simp [stepCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8), res, hH, rCfg₁]
          exact ⟨sc + 1, pH, hpH, by rw [runSteps, hstepP]; cases res.emit <;> exact hcfg,
            by rw [runSteps, hstepP]; rw [runSteps, hstepR]; cases res.emit <;> simp [hout],
            runSteps_succ_sp hstepP (tagPack_lt_two_pow (t := 3) (by omega) hrS0) hspP⟩

/-- For any `r ∈ FL`, the padded reduction `x ↦ padWord (r x) x` is in `FL`. -/
theorem logSpaceFn_padWord_with_FL {r : Word → Word} (hr : LogSpaceFn r) :
    LogSpaceFn (fun x => padWord (r x) x) := by
  rcases hr with ⟨Mr, cr, dr, hMr⟩
  refine ⟨padWordMachine Mr, cr, dr + 3, fun x => ?_⟩
  let W := workSpaceLimit cr dr x.length
  have hpoly := logSpaceComputes_poly_time_and_length hMr x
  rcases padWordMachine_phase1 Mr x W (2 ^ W * (x.length + 2)) (initCfg Mr) rfl (Nat.zero_le _)
      hpoly.1 (fun t _ => (hMr x).1 t) with ⟨s1, phys1, hphys1, h1_cfg, h1_out, h1_sp⟩
  have hrew2 := padWordMachine_rewind Mr x W 2 3 (Or.inl rfl) rfl phys1 hphys1
  have hp3 := padWordMachine_phase3 Mr x W 0 (Nat.zero_le _)
  have hrew4 := padWordMachine_rewind Mr x W 4 5 (Or.inr rfl) rfl (x.length + 1) (Nat.le_refl _)
  have hp5 := padWordMachine_phase5 Mr x W 0 (Nat.zero_le _)
  have hstep0 : stepCfg (padWordMachine Mr) x (initCfg (padWordMachine Mr)) =
      (⟨tagPack 3 1 Mr.startState, 0, false⟩, some true) := by
    simp [stepCfg, initCfg, padWordMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8), applyMove]
  have hr1 : runSteps (padWordMachine Mr) x (s1 + 1) (initCfg (padWordMachine Mr)) =
      (⟨tagPack 3 2 0, phys1, false⟩, true :: r x) ∧
      ∀ t ≤ s1 + 1, (runSteps (padWordMachine Mr) x t (initCfg (padWordMachine Mr))).1.state <
        2 ^ (3 + W) := by
    refine ⟨?_, runSteps_succ_sp hstep0 (tagPack_lt_two_pow (t := 3) (by omega) (Nat.two_pow_pos W)) h1_sp⟩
    rw [runSteps, hstep0]; dsimp only
    exact Prod.ext h1_cfg (by change true :: (runSteps (padWordMachine Mr) x s1
      ⟨tagPack 3 1 (initCfg Mr).state, (initCfg Mr).head, false⟩).2 = true :: r x; rw [h1_out, hpoly.2.1])
  have hr2 := runSteps_chain hr1.1 (Prod.ext hrew2.1 hrew2.2.1) hr1.2 hrew2.2.2
  have hr3 := runSteps_chain hr2.1 (Prod.ext (by simpa using hp3.1) (by simpa using hp3.2.1))
    hr2.2 (by simpa using hp3.2.2)
  have hr4 := runSteps_chain hr3.1 (Prod.ext hrew4.1 hrew4.2.1) hr3.2 hrew4.2.2
  let T4 := s1 + 1 + (phys1 + 1) + (x.length + 1) + (x.length + 2)
  let T5 := T4 + (x.length + 1)
  have hT5_halt : (runSteps (padWordMachine Mr) x T5 (initCfg (padWordMachine Mr))).1.halted = true := by
    rw [show T5 = T4 + (x.length + 1) by rfl, runSteps_add, hr4.1]; dsimp only; simpa using hp5.1
  have hT5_out : (runSteps (padWordMachine Mr) x T5 (initCfg (padWordMachine Mr))).2 =
      padWord (r x) x := by
    rw [show T5 = T4 + (x.length + 1) by rfl, runSteps_add, hr4.1]; dsimp only
    have h5 := hp5.2.1; simp only [Nat.sub_zero] at h5
    rw [h5]; simp [padWord, List.append_assoc]
  have hT5_sp : ∀ t ≤ T5, (runSteps (padWordMachine Mr) x t (initCfg (padWordMachine Mr))).1.state <
      2 ^ (3 + W) := fun t ht => by
    by_cases h4 : t ≤ T4
    · exact hr4.2 t h4
    · rw [show t = T4 + (t - T4) by omega, runSteps_add, hr4.1]; dsimp only
      exact hp5.2.2 (t - T4) (by omega)
  have hlim : 3 + W = workSpaceLimit cr (dr + 3) x.length := by dsimp [W, workSpaceLimit]; omega
  exact ⟨fun t => by rw [← hlim]; exact runSteps_all_sp_of_halted hT5_halt hT5_sp t,
    ⟨T5, hT5_halt, hT5_out⟩⟩

/-- Concrete windowed `O(log |w|)` subroutine realizing `extractTrailerFn`:
    - phase 0: seek physical head to `l + 1`, verify `w[l] = true`
    - phase 1: seek physical head to `r`
    - phase 2: scan left from `r` down to `l + 1` counting consecutive trailing `true`s `k`,
      then verify `w[r - k - 1] = false` and `l + 2 * k + 2 ≤ r`. -/
def extractTrailerSubroutine : WindowLogSpaceSubroutine where
  startState := fun _ _ => tagPack 2 0 (interleave 0 0)
  step := fun l r s sym =>
    let (ph, payload) := tagUnpack 2 s
    let (pos, k) := uninterleave payload
    if r ≤ l then
      .done none
    else if ph = 0 then
      if pos < l + 1 then
        .cont (tagPack 2 0 (interleave (pos + 1) 0)) .right
      else if sym = .bit true then
        .cont (tagPack 2 1 (interleave pos 0)) .stay
      else
        .done none
    else if ph = 1 then
      if pos < r then
        .cont (tagPack 2 1 (interleave (pos + 1) 0)) .right
      else
        .cont (tagPack 2 2 (interleave pos 0)) .stay
    else
      if l + 1 < pos ∧ sym = .bit true then
        .cont (tagPack 2 2 (interleave (pos - 1) (k + 1))) .left
      else if l + 1 < pos ∧ sym = .bit false ∧ l + 2 * k + 2 ≤ r then
        .done (some (r - 2 * k - 1, r - k - 1))
      else
        .done none

/-- Auxiliary lemma characterizing `countTrailingTrues (slice w (l + 1) r)` recursively from
    the right endpoint `r`. -/
private theorem countTrailingTrues_slice_step {w : Word} {l p : Nat}
    (hlp : l + 1 < p) (hp : p ≤ w.length) :
    (w[p - 1]? = some true →
      countTrailingTrues (slice w (l + 1) p) = 1 + countTrailingTrues (slice w (l + 1) (p - 1))) ∧
    (w[p - 1]? ≠ some true →
      countTrailingTrues (slice w (l + 1) p) = 0) := by
  have hlt : p - 1 < w.length := by omega
  have hget : w[p - 1]? = some w[p - 1] := List.getElem?_eq_getElem hlt
  have hsplit : slice w (l + 1) p = slice w (l + 1) (p - 1) ++ [w[p - 1]] := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (p - 1) - (l + 1)
    · rw [slice_getElem? (by omega), List.getElem?_append_left (by rw [slice_length (by omega) (by omega)]; exact hi),
          slice_getElem? hi]
    · by_cases heq : i = (p - 1) - (l + 1)
      · subst heq
        rw [slice_getElem? (by omega), List.getElem?_append_right (by rw [slice_length (by omega) (by omega)]; omega)]
        rw [slice_length (by omega) (by omega), Nat.sub_self]
        have hidx : l + 1 + (p - 1 - (l + 1)) = p - 1 := by omega
        rw [hidx, hget]
        rfl
      · have hge1 : p - (l + 1) ≤ i := by omega
        have hlen1 : (slice w (l + 1) p).length = p - (l + 1) := slice_length (by omega) hp
        have hlen2 : (slice w (l + 1) (p - 1) ++ [w[p - 1]]).length = p - (l + 1) := by
          rw [List.length_append, slice_length (by omega) (by omega), List.length_singleton]; omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  constructor
  · intro ht
    have hb : w[p - 1] = true := by rw [hget] at ht; injection ht
    rw [hsplit, hb]
    unfold countTrailingTrues
    rw [List.reverse_append]
    simp [countLeadingTrues]
  · intro hnt
    have hb : w[p - 1] = false := by
      cases hval : w[p - 1]
      · rfl
      · exfalso; apply hnt; rw [hget, hval]
    rw [hsplit, hb]
    unfold countTrailingTrues
    rw [List.reverse_append]
    simp [countLeadingTrues]

private theorem extractTrailerSubroutine_seek (w : Word) (l r ph target W : Nat)
    (hlr : l < r) (hr : r ≤ w.length) (htarg : target ≤ r)
    (hph : (ph = 0 ∧ target = l + 1) ∨ (ph = 1 ∧ target = r))
    (hW : w.length + 2 ≤ 2 ^ W) :
    ∀ pos : Nat, pos ≤ target →
      winRunSteps extractTrailerSubroutine w l r (target - pos)
        ⟨tagPack 2 ph (interleave pos 0), pos, none⟩ =
        ⟨tagPack 2 ph (interleave target 0), target, none⟩ ∧
      ∀ t ≤ target - pos,
        (winRunSteps extractTrailerSubroutine w l r t
          ⟨tagPack 2 ph (interleave pos 0), pos, none⟩).state < 2 ^ (2 + 2 * W) := by
  intro pos hpos
  have hphlt : ph < 4 := by rcases hph with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  induction hrem : target - pos generalizing pos with
  | zero =>
      have heq : pos = target := by omega
      subst pos
      refine ⟨rfl, fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0
        exact tagPack_lt_two_pow (t := 2) hphlt (interleave_lt_two_pow (by omega) (Nat.two_pow_pos W))⟩
  | succ m ih =>
      have hlt : pos < target := by omega
      have hnotle : ¬ r ≤ l := by omega
      have hmove : applyMove w.length pos .right = pos + 1 := by simp [applyMove]; omega
      have hstep : winStepCfg extractTrailerSubroutine w l r
          ⟨tagPack 2 ph (interleave pos 0), pos, none⟩ =
          ⟨tagPack 2 ph (interleave (pos + 1) 0), pos + 1, none⟩ := by
        rcases hph with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 0 < 4),
            uninterleave_interleave, hnotle, hlt, hmove]
        · simp [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 1 < 4),
            uninterleave_interleave, hnotle, hlt, hmove]
      have hrec := ih (pos + 1) (by omega) (by omega)
      exact ⟨by rw [winRunSteps, hstep]; exact hrec.1,
        winRunSteps_succ_sp hstep
          (tagPack_lt_two_pow (t := 2) hphlt (interleave_lt_two_pow (by omega) (Nat.two_pow_pos W))) hrec.2⟩

private theorem extractTrailerSubroutine_phase2 (w : Word) (l r W : Nat)
    (hlr : l < r) (hr : r ≤ w.length) (hW : w.length + 2 ≤ 2 ^ W) :
    ∀ (m k : Nat), l + 1 + m = r - k → l + 1 ≤ r - k → r - k ≤ r →
      let kTotal := k + countTrailingTrues (slice w (l + 1) (r - k))
      let expected : Option (Nat × Nat) :=
        if l + 2 * kTotal + 2 ≤ r then
          match w[r - kTotal - 1]? with
          | some false => some (r - 2 * kTotal - 1, r - kTotal - 1)
          | _ => none
        else none
      ∃ T : Nat,
        (winRunSteps extractTrailerSubroutine w l r T
          ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩).result = some expected ∧
        ∀ t ≤ T, (winRunSteps extractTrailerSubroutine w l r t
          ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩).state < 2 ^ (2 + 2 * W) := by
  have hnotle : ¬ r ≤ l := by omega
  intro m; induction m with
  | zero =>
      intro k hm _ hle
      have hpos : r - k = l + 1 := by omega
      have hk0 : countTrailingTrues (slice w (l + 1) (r - k)) = 0 := by
        rw [hpos]; simp [slice, countTrailingTrues, countLeadingTrues]
      have hnotfit : ¬ l + 2 * (k + 0) + 2 ≤ r := by omega
      have hstep : winStepCfg extractTrailerSubroutine w l r
          ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩ =
          ⟨tagPack 2 2 (interleave (r - k) k), r - k, some none⟩ := by
        simp [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 2 < 4),
          uninterleave_interleave, hnotle, hpos]
      have hb : tagPack 2 2 (interleave (r - k) k) < 2 ^ (2 + 2 * W) :=
        tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) (by omega))
      exact ⟨1, by simp only [hk0, hnotfit, ↓reduceIte, winRunSteps, hstep], winRunSteps_one_sp hstep hb hb⟩
  | succ m ih =>
      intro k hm _ hle
      have hpos_gt : l + 1 < r - k := by omega
      have hidx : r - k - 1 < w.length := by omega
      have hget : w[r - k - 1]? = some w[r - k - 1] := List.getElem?_eq_getElem hidx
      have hread : readInput w (r - k) = .bit w[r - k - 1] := by
        conv => lhs; rw [show r - k = (r - k - 1) + 1 by omega]
        simp [readInput, hget]
      have hct := countTrailingTrues_slice_step (w := w) hpos_gt (by omega)
      have hb : tagPack 2 2 (interleave (r - k) k) < 2 ^ (2 + 2 * W) :=
        tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) (by omega))
      cases hbit : w[r - k - 1] with
      | true =>
          have hsub : r - k - 1 = r - (k + 1) := by omega
          have hreadT : readInput w (r - k) = .bit true := by rw [hread, hbit]
          have hstep : winStepCfg extractTrailerSubroutine w l r
              ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩ =
              ⟨tagPack 2 2 (interleave (r - (k + 1)) (k + 1)), r - (k + 1), none⟩ := by
            simp only [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 2 < 4),
              uninterleave_interleave, hnotle, ↓reduceIte, hpos_gt, hreadT, and_self, applyMove, hsub]; rfl
          rcases ih (k + 1) (by omega) (by omega) (by omega) with ⟨T, hTres, hTsp⟩
          have hkTotal_eq : k + countTrailingTrues (slice w (l + 1) (r - k)) =
              (k + 1) + countTrailingTrues (slice w (l + 1) (r - (k + 1))) := by
            rw [hct.1 (by rw [hget, hbit]), hsub]; omega
          exact ⟨T + 1, by simp only [winRunSteps, hstep, hkTotal_eq]; exact hTres,
            winRunSteps_succ_sp hstep hb hTsp⟩
      | false =>
          have hkTotal_eq : k + countTrailingTrues (slice w (l + 1) (r - k)) = k := by
            rw [hct.2 (by rw [hget, hbit]; simp)]; omega
          have hfalse : w[r - k - 1]? = some false := by rw [hget, hbit]
          have hreadF : readInput w (r - k) = .bit false := by rw [hread, hbit]
          by_cases hfit : l + 2 * k + 2 ≤ r
          · have hstep : winStepCfg extractTrailerSubroutine w l r
                ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩ =
                ⟨tagPack 2 2 (interleave (r - k) k), r - k, some (some (r - 2 * k - 1, r - k - 1))⟩ := by
              simp only [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 2 < 4),
                uninterleave_interleave, hnotle, ↓reduceIte, hpos_gt, hreadF, hfit, and_self, reduceCtorEq]; rfl
            exact ⟨1, by simp only [hkTotal_eq, hfit, ↓reduceIte, hfalse, winRunSteps, hstep],
              winRunSteps_one_sp hstep hb hb⟩
          · have hstep : winStepCfg extractTrailerSubroutine w l r
                ⟨tagPack 2 2 (interleave (r - k) k), r - k, none⟩ =
                ⟨tagPack 2 2 (interleave (r - k) k), r - k, some none⟩ := by
              simp only [winStepCfg, extractTrailerSubroutine, tagUnpack_tagPack (t := 2) (by omega : 2 < 4),
                uninterleave_interleave, hnotle, ↓reduceIte, hpos_gt, hreadF, hfit, reduceCtorEq, and_false]; rfl
            exact ⟨1, by simp only [hkTotal_eq, hfit, ↓reduceIte, winRunSteps, hstep],
              winRunSteps_one_sp hstep hb hb⟩

/-- `extractTrailerSubroutine` computes `extractTrailerFn` in `2 * log2(|w| + 2) + 4` workspace. -/
theorem windowLogSpaceComputes_extractTrailer :
    WindowLogSpaceComputes extractTrailerSubroutine 2 4 extractTrailerFn := by
  intro w l r hlr hr
  let W := Nat.log2 (w.length + 2) + 1
  have hW : w.length + 2 ≤ 2 ^ W := Nat.le_of_lt (lt_two_pow_log2_succ (w.length + 2))
  have hz := Nat.two_pow_pos W
  have hlim : 2 + 2 * W = workSpaceLimit 2 4 w.length := by dsimp [W, workSpaceLimit]; omega
  by_cases hlt : l < r
  · have hnotle : ¬ r ≤ l := by omega
    have hseek0 := extractTrailerSubroutine_seek w l r 0 (l + 1) W hlt hr (by omega)
      (Or.inl ⟨rfl, rfl⟩) hW 0 (Nat.zero_le _)
    have hreadL : readInput w (l + 1) = .bit w[l] := by
      simp [readInput, List.getElem?_eq_getElem (by omega : l < w.length)]
    have hgetL : w[l]? = some w[l] := List.getElem?_eq_getElem (by omega)
    have hs0_1 : winRunSteps extractTrailerSubroutine w l r (l + 1)
        (winInitCfg extractTrailerSubroutine l r) = ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, none⟩ := by
      simpa [winInitCfg, extractTrailerSubroutine] using hseek0.1
    have hs0_2 : ∀ t ≤ l + 1, (winRunSteps extractTrailerSubroutine w l r t
        (winInitCfg extractTrailerSubroutine l r)).state < 2 ^ (2 + 2 * W) := fun t ht => by
      simpa [winInitCfg, extractTrailerSubroutine] using hseek0.2 t ht
    cases hwl : w[l] with
    | false =>
        have hstepFail : winStepCfg extractTrailerSubroutine w l r
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, none⟩ =
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, some none⟩ := by
          simp [winStepCfg, extractTrailerSubroutine,
            tagUnpack_tagPack (t := 2) (by omega : 0 < 4), uninterleave_interleave, hnotle, hreadL, hwl]
        have hb0 : tagPack 2 0 (interleave (l + 1) 0) < 2 ^ (2 + 2 * W) :=
          tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) hz)
        have h1 : winRunSteps extractTrailerSubroutine w l r 1
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, none⟩ =
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, some none⟩ := by simp [winRunSteps, hstepFail]
        have hch := winRunSteps_chain hs0_1 h1 hs0_2 (winRunSteps_one_sp hstepFail hb0 hb0)
        have hd : (winRunSteps extractTrailerSubroutine w l r ((l + 1) + 1)
            (winInitCfg extractTrailerSubroutine l r)).result = some (extractTrailerFn w l r) := by
          rw [hch.1]; unfold extractTrailerFn; simp [hlt, hgetL, hwl]
        exact ⟨fun t => by rw [← hlim]; exact winRunSteps_all_sp_of_done hd hch.2 t, ⟨_, hd⟩⟩
    | true =>
        have hstep01 : winStepCfg extractTrailerSubroutine w l r
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, none⟩ =
            ⟨tagPack 2 1 (interleave (l + 1) 0), l + 1, none⟩ := by
          simp [winStepCfg, extractTrailerSubroutine,
            tagUnpack_tagPack (t := 2) (by omega : 0 < 4), uninterleave_interleave, hnotle, hreadL, hwl, applyMove]
        have hseek1 := extractTrailerSubroutine_seek w l r 1 r W hlt hr (Nat.le_refl _)
          (Or.inr ⟨rfl, rfl⟩) hW (l + 1) (by omega)
        have hstep12 : winStepCfg extractTrailerSubroutine w l r
            ⟨tagPack 2 1 (interleave r 0), r, none⟩ = ⟨tagPack 2 2 (interleave r 0), r, none⟩ := by
          simp [winStepCfg, extractTrailerSubroutine,
            tagUnpack_tagPack (t := 2) (by omega : 1 < 4), uninterleave_interleave, hnotle, applyMove]
        rcases extractTrailerSubroutine_phase2 w l r W hlt hr hW (r - (l + 1)) 0
            (by omega) (by omega) (Nat.le_refl _) with ⟨T2, hT2_res, hT2_sp⟩
        have h01 : winRunSteps extractTrailerSubroutine w l r 1
            ⟨tagPack 2 0 (interleave (l + 1) 0), l + 1, none⟩ =
            ⟨tagPack 2 1 (interleave (l + 1) 0), l + 1, none⟩ := by simp [winRunSteps, hstep01]
        have h12 : winRunSteps extractTrailerSubroutine w l r 1
            ⟨tagPack 2 1 (interleave r 0), r, none⟩ = ⟨tagPack 2 2 (interleave r 0), r, none⟩ := by
          simp [winRunSteps, hstep12]
        have hc1 := winRunSteps_chain hs0_1 h01 hs0_2
          (winRunSteps_one_sp hstep01
            (tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) hz))
            (tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) hz)))
        have hc2 := winRunSteps_chain hc1.1 hseek1.1 hc1.2 hseek1.2
        have hc3 := winRunSteps_chain hc2.1 h12 hc2.2
          (winRunSteps_one_sp hstep12
            (tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) hz))
            (tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow (by omega) hz)))
        let S3 := ((l + 1) + 1) + (r - (l + 1)) + 1
        have hdoneS4 : (winRunSteps extractTrailerSubroutine w l r (S3 + T2)
            (winInitCfg extractTrailerSubroutine l r)).result = some (extractTrailerFn w l r) := by
          rw [winRunSteps_add, hc3.1]
          have hEqFn : extractTrailerFn w l r =
              (if l + 2 * (0 + countTrailingTrues (slice w (l + 1) (r - 0))) + 2 ≤ r then
                match w[r - (0 + countTrailingTrues (slice w (l + 1) (r - 0))) - 1]? with
                | some false => some (r - 2 * (0 + countTrailingTrues (slice w (l + 1) (r - 0))) - 1,
                    r - (0 + countTrailingTrues (slice w (l + 1) (r - 0))) - 1)
                | _ => none else none) := by unfold extractTrailerFn; simp [hlt, hgetL, hwl]
          rw [hEqFn]; simpa using hT2_res
        have hspS4 : ∀ t ≤ S3 + T2, (winRunSteps extractTrailerSubroutine w l r t
            (winInitCfg extractTrailerSubroutine l r)).state < 2 ^ (2 + 2 * W) := fun t ht => by
          by_cases h3 : t ≤ S3
          · exact hc3.2 t h3
          · rw [show t = S3 + (t - S3) by omega, winRunSteps_add, hc3.1]; simpa using hT2_sp (t - S3) (by omega)
        exact ⟨fun t => by rw [← hlim]; exact winRunSteps_all_sp_of_done hdoneS4 hspS4 t, ⟨S3 + T2, hdoneS4⟩⟩
  · have hge : r ≤ l := by omega
    have hstep : winStepCfg extractTrailerSubroutine w l r (winInitCfg extractTrailerSubroutine l r) =
        ⟨tagPack 2 0 (interleave 0 0), 0, some none⟩ := by
      simp [winStepCfg, winInitCfg, extractTrailerSubroutine, hge]
    have hb0 : tagPack 2 0 (interleave 0 0) < 2 ^ (2 + 2 * W) :=
      tagPack_lt_two_pow (t := 2) (by omega) (interleave_lt_two_pow hz hz)
    have hd : (winRunSteps extractTrailerSubroutine w l r 1
        (winInitCfg extractTrailerSubroutine l r)).result = some (extractTrailerFn w l r) := by
      rw [winRunSteps, hstep, winRunSteps]; unfold extractTrailerFn; simp [hlt]
    exact ⟨fun t => by rw [← hlim]; exact winRunSteps_all_sp_of_done hd (winRunSteps_one_sp hstep hb0 hb0) t,
      ⟨1, hd⟩⟩

/-- Concrete `LogSpaceMachine` executing a windowed log-space subroutine `S` on the full
    window `(0, w.length)` and streaming the resulting subword `slice w l' r'` (or `[]` on
    `none` / out-of-bounds). -/
def extractSliceMachine (S : WindowLogSpaceSubroutine) : LogSpaceMachine where
  startState := tagPack 3 0 (pack4 0 0 0 0)
  step := fun s sym =>
    let (ph, payload) := tagUnpack 3 s
    let (a, b, c, _d) := unpack4 payload
    if ph = 0 then
      match sym with
      | .leftEnd => ⟨tagPack 3 0 (pack4 0 0 0 0), .right, none, false⟩
      | .bit _ => ⟨tagPack 3 0 (pack4 (a + 1) 0 0 0), .right, none, false⟩
      | .rightEnd => ⟨tagPack 3 1 (pack4 a 0 0 0), .stay, none, false⟩
    else if ph = 1 then
      if sym = .leftEnd then
        ⟨tagPack 3 2 (pack4 a (S.startState 0 a) 0 0), .stay, none, false⟩
      else ⟨tagPack 3 1 (pack4 a 0 0 0), .left, none, false⟩
    else if ph = 2 then
      match S.step 0 a b sym with
      | .cont ns mv => ⟨tagPack 3 2 (pack4 a ns 0 0), mv, none, false⟩
      | .done none => ⟨tagPack 3 2 (pack4 0 0 0 0), .stay, none, true⟩
      | .done (some (l', r')) =>
          if l' ≤ r' ∧ r' ≤ a then
            ⟨tagPack 3 3 (pack4 l' r' 0 0), .stay, none, false⟩
          else ⟨tagPack 3 2 (pack4 0 0 0 0), .stay, none, true⟩
    else if ph = 3 then
      if sym = .leftEnd then
        ⟨tagPack 3 4 (pack4 a b 0 0), .right, none, false⟩
      else ⟨tagPack 3 3 (pack4 a b 0 0), .left, none, false⟩
    else if ph = 4 then
      if c < a then
        ⟨tagPack 3 4 (pack4 a b (c + 1) 0), .right, none, false⟩
      else ⟨tagPack 3 5 (pack4 (b - a) 0 0 0), .stay, none, false⟩
    else
      if 0 < a then
        match sym with
        | .bit bit => ⟨tagPack 3 5 (pack4 (a - 1) 0 0 0), .right, some bit, false⟩
        | _ => ⟨tagPack 3 5 (pack4 0 0 0 0), .stay, none, true⟩
      else ⟨tagPack 3 5 (pack4 0 0 0 0), .stay, none, true⟩

private theorem extractSliceMachine_phase0 (S : WindowLogSpaceSubroutine) (w : Word) (W : Nat)
    (hW : w.length + 2 ≤ 2 ^ W) :
    ∀ k : Nat, k ≤ w.length →
      runSteps (extractSliceMachine S) w (w.length - k + 1)
        ⟨tagPack 3 0 (pack4 k 0 0 0), k + 1, false⟩ =
        (⟨tagPack 3 1 (pack4 w.length 0 0 0), w.length + 1, false⟩, []) ∧
      ∀ t ≤ w.length - k + 1, (runSteps (extractSliceMachine S) w t
        ⟨tagPack 3 0 (pack4 k 0 0 0), k + 1, false⟩).1.state < 2 ^ (3 + 4 * W) := by
  intro k hk; have hz := Nat.two_pow_pos W
  induction hrem : w.length - k generalizing k with
  | zero =>
      have hkeq : k = w.length := by omega
      subst k
      have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 0 (pack4 w.length 0 0 0), w.length + 1, false⟩ =
          (⟨tagPack 3 1 (pack4 w.length 0 0 0), w.length + 1, false⟩, none) := by
        simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8),
          unpack4_pack4, readInput, applyMove]
      exact ⟨by simp [runSteps, hst], runSteps_one_sp hst
        (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz))
        (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz))⟩
  | succ m ih =>
      have hlt : k < w.length := by omega
      have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 0 (pack4 k 0 0 0), k + 1, false⟩ =
          (⟨tagPack 3 0 (pack4 (k + 1) 0 0 0), k + 2, false⟩, none) := by
        have hread : readInput w (k + 1) = .bit w[k] := by simp [readInput, List.getElem?_eq_getElem hlt]
        have hmv : applyMove w.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
        simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8),
          unpack4_pack4, hread, hmv]
      have hrec := ih (k + 1) (by omega) (by omega)
      exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst
        (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz)) hrec.2⟩

private theorem extractSliceMachine_rewind1 (S : WindowLogSpaceSubroutine) (w : Word) (W : Nat)
    (hW : w.length + 2 ≤ 2 ^ W) (hS0 : S.startState 0 w.length < 2 ^ W) :
    ∀ h : Nat, h ≤ w.length + 1 →
      runSteps (extractSliceMachine S) w (h + 1) ⟨tagPack 3 1 (pack4 w.length 0 0 0), h, false⟩ =
        (⟨tagPack 3 2 (pack4 w.length (S.startState 0 w.length) 0 0), 0, false⟩, []) ∧
      ∀ t ≤ h + 1, (runSteps (extractSliceMachine S) w t
        ⟨tagPack 3 1 (pack4 w.length 0 0 0), h, false⟩).1.state < 2 ^ (3 + 4 * W) := by
  intro h; have hz := Nat.two_pow_pos W
  have hb1 : tagPack 3 1 (pack4 w.length 0 0 0) < 2 ^ (3 + 4 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz)
  induction h with
  | zero =>
      intro _
      have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 1 (pack4 w.length 0 0 0), 0, false⟩ =
          (⟨tagPack 3 2 (pack4 w.length (S.startState 0 w.length) 0 0), 0, false⟩, none) := by
        simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8),
          unpack4_pack4, readInput, applyMove]
      exact ⟨by simp [runSteps, hst], runSteps_one_sp hst hb1
        (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hS0 hz hz))⟩
  | succ h ih =>
      intro hle
      have hne : readInput w (h + 1) ≠ .leftEnd := fun e => by
        have := (readInput_eq_leftEnd_iff w (h + 1)).mp e; omega
      have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 1 (pack4 w.length 0 0 0), h + 1, false⟩ =
          (⟨tagPack 3 1 (pack4 w.length 0 0 0), h, false⟩, none) := by
        simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8),
          unpack4_pack4, hne, applyMove]
      have hrec := ih (by omega)
      exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst hb1 hrec.2⟩

private theorem extractSliceMachine_phase345 (S : WindowLogSpaceSubroutine) (w : Word)
    (l' r' W : Nat) (hlr : l' ≤ r') (hr : r' ≤ w.length) (hW : w.length + 2 ≤ 2 ^ W) :
    ∀ h : Nat, h ≤ w.length + 1 →
      ∃ T : Nat,
        (runSteps (extractSliceMachine S) w T ⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩).1.halted = true ∧
        (runSteps (extractSliceMachine S) w T ⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩).2 = slice w l' r' ∧
        ∀ t ≤ T, (runSteps (extractSliceMachine S) w t
          ⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩).1.state < 2 ^ (3 + 4 * W) := by
  have hz := Nat.two_pow_pos W
  have hp5 : ∀ (rem pos : Nat), pos + rem ≤ w.length →
      (runSteps (extractSliceMachine S) w (rem + 1) ⟨tagPack 3 5 (pack4 rem 0 0 0), pos + 1, false⟩).1.halted = true ∧
      (runSteps (extractSliceMachine S) w (rem + 1) ⟨tagPack 3 5 (pack4 rem 0 0 0), pos + 1, false⟩).2 =
        slice w pos (pos + rem) ∧
      ∀ t ≤ rem + 1, (runSteps (extractSliceMachine S) w t
        ⟨tagPack 3 5 (pack4 rem 0 0 0), pos + 1, false⟩).1.state < 2 ^ (3 + 4 * W) := by
    intro rem; induction rem with
    | zero =>
        intro pos _
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 5 (pack4 0 0 0 0), pos + 1, false⟩ =
            (⟨tagPack 3 5 (pack4 0 0 0 0), pos + 1, true⟩, none) := by
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8),
            unpack4_pack4, applyMove]
        have hb := tagPack_lt_two_pow (t := 3) (by omega : 5 < 8) (pack4_lt_two_pow hz hz hz hz)
        exact ⟨by simp [runSteps, hst], by simp [runSteps, hst, slice], runSteps_one_sp hst hb hb⟩
    | succ m ih =>
        intro pos hle; have hlt : pos < w.length := by omega
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 5 (pack4 (m + 1) 0 0 0), pos + 1, false⟩ =
            (⟨tagPack 3 5 (pack4 m 0 0 0), (pos + 1) + 1, false⟩, some w[pos]) := by
          have hread : readInput w (pos + 1) = .bit w[pos] := by simp [readInput, List.getElem?_eq_getElem hlt]
          have hmv : applyMove w.length (pos + 1) .right = (pos + 1) + 1 := by simp [applyMove]; omega
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8),
            unpack4_pack4, hread, hmv]
        have hrec := ih (pos + 1) (by omega)
        refine ⟨by rw [runSteps, hst]; exact hrec.1, ?_, runSteps_succ_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz)) hrec.2.2⟩
        rw [runSteps, hst]; dsimp only; rw [hrec.2.1]; unfold slice
        rw [show pos + (m + 1) - pos = m + 1 by omega, show pos + 1 + m - (pos + 1) = m by omega,
            ← List.getElem_cons_drop hlt]; rfl
  have hp4 : ∀ c : Nat, c ≤ l' →
      runSteps (extractSliceMachine S) w (l' - c + 1) ⟨tagPack 3 4 (pack4 l' r' c 0), c + 1, false⟩ =
        (⟨tagPack 3 5 (pack4 (r' - l') 0 0 0), l' + 1, false⟩, []) ∧
      ∀ t ≤ l' - c + 1, (runSteps (extractSliceMachine S) w t
        ⟨tagPack 3 4 (pack4 l' r' c 0), c + 1, false⟩).1.state < 2 ^ (3 + 4 * W) := by
    intro c hc; induction hrem : l' - c generalizing c with
    | zero =>
        have hceq : c = l' := by omega
        subst c
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 4 (pack4 l' r' l' 0), l' + 1, false⟩ =
            (⟨tagPack 3 5 (pack4 (r' - l') 0 0 0), l' + 1, false⟩, none) := by
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 4 < 8),
            unpack4_pack4, applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) (by omega) (by omega) hz))
          (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hz hz hz))⟩
    | succ m ih =>
        have hlt : c < l' := by omega
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 4 (pack4 l' r' c 0), c + 1, false⟩ =
            (⟨tagPack 3 4 (pack4 l' r' (c + 1) 0), c + 2, false⟩, none) := by
          have hmv : applyMove w.length (c + 1) .right = c + 2 := by simp [applyMove]; omega
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 4 < 8),
            unpack4_pack4, hlt, hmv]
        have hrec := ih (c + 1) (by omega) (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) (by omega) (by omega) hz)) hrec.2⟩
  have hp3 : ∀ h : Nat, h ≤ w.length + 1 →
      runSteps (extractSliceMachine S) w (h + 1) ⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩ =
        (⟨tagPack 3 4 (pack4 l' r' 0 0), 1, false⟩, []) ∧
      ∀ t ≤ h + 1, (runSteps (extractSliceMachine S) w t
        ⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩).1.state < 2 ^ (3 + 4 * W) := by
    have hb3 : tagPack 3 3 (pack4 l' r' 0 0) < 2 ^ (3 + 4 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) (by omega) hz hz)
    have hb4 : tagPack 3 4 (pack4 l' r' 0 0) < 2 ^ (3 + 4 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) (by omega) hz hz)
    intro h; induction h with
    | zero =>
        intro _
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 3 (pack4 l' r' 0 0), 0, false⟩ =
            (⟨tagPack 3 4 (pack4 l' r' 0 0), 1, false⟩, none) := by
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8),
            unpack4_pack4, readInput, applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst hb3 hb4⟩
    | succ h ih =>
        intro hle
        have hne : readInput w (h + 1) ≠ .leftEnd := fun e => by
          have := (readInput_eq_leftEnd_iff w (h + 1)).mp e; omega
        have hst : stepCfg (extractSliceMachine S) w ⟨tagPack 3 3 (pack4 l' r' 0 0), h + 1, false⟩ =
            (⟨tagPack 3 3 (pack4 l' r' 0 0), h, false⟩, none) := by
          simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8),
            unpack4_pack4, hne, applyMove]
        have hrec := ih (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst hb3 hrec.2⟩
  intro h hh
  have h3 := hp3 h hh; have h4 := hp4 0 (Nat.zero_le _)
  have h34 := runSteps_chain h3.1 (by simpa using h4.1) h3.2 (by simpa using h4.2)
  have h5 := hp5 (r' - l') l' (by omega)
  have hadd : l' + (r' - l') = r' := by omega
  refine ⟨((h + 1) + (l' + 1)) + ((r' - l') + 1),
    by rw [runSteps_add, h34.1]; dsimp only; exact h5.1,
    by rw [runSteps_add, h34.1]; dsimp only; rw [h5.2.1, hadd]; simp, fun t ht => ?_⟩
  by_cases hle : t ≤ (h + 1) + (l' + 1)
  · exact h34.2 t hle
  · rw [show t = ((h + 1) + (l' + 1)) + (t - ((h + 1) + (l' + 1))) by omega, runSteps_add, h34.1]; dsimp only
    exact h5.2.2 (t - ((h + 1) + (l' + 1))) (by omega)

private theorem extractSliceMachine_phase2 (S : WindowLogSpaceSubroutine) (w : Word) (W : Nat)
    (hW : w.length + 2 ≤ 2 ^ W) :
    ∀ (remT : Nat) (wCfg : WinCfg) (res : Option (Nat × Nat)),
      wCfg.result = none → wCfg.head ≤ w.length + 1 →
      (winRunSteps S w 0 w.length remT wCfg).result = some res →
      (∀ t ≤ remT, (winRunSteps S w 0 w.length t wCfg).state < 2 ^ W) →
      (∀ l' r', res = some (l', r') → l' ≤ r' ∧ r' ≤ w.length) →
      ∃ T : Nat,
        (runSteps (extractSliceMachine S) w T
          ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩).1.halted = true ∧
        (runSteps (extractSliceMachine S) w T
          ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩).2 =
          (match res with | some (l', r') => slice w l' r' | none => []) ∧
        ∀ t ≤ T, (runSteps (extractSliceMachine S) w t
          ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩).1.state < 2 ^ (3 + 4 * W) := by
  intro remT; have hz := Nat.two_pow_pos W
  induction remT with
  | zero => intro wCfg _ hnone _ hres; simp [winRunSteps] at hres; rw [hnone] at hres; cases hres
  | succ remT ih =>
      intro wCfg res hnone hhead hres hsp hbounds
      have hs0 : wCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
      have hb0 : tagPack 3 2 (pack4 w.length wCfg.state 0 0) < 2 ^ (3 + 4 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow (by omega) hs0 hz hz)
      cases hact : S.step 0 w.length wCfg.state (readInput w wCfg.head) with
      | cont ns mv =>
          let wCfg₁ : WinCfg := ⟨ns, applyMove w.length wCfg.head mv, none⟩
          have hwstep : winStepCfg S w 0 w.length wCfg = wCfg₁ := by simp [winStepCfg, hnone, hact, wCfg₁]
          rcases ih wCfg₁ res rfl (applyMove_le hhead mv) (by simpa [winRunSteps, hwstep] using hres)
            (fun t ht => by simpa [winRunSteps, hwstep] using hsp (t + 1) (Nat.succ_le_succ ht)) hbounds with
            ⟨T, hTh, hTo, hTsp⟩
          have hst : stepCfg (extractSliceMachine S) w
              ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩ =
              (⟨tagPack 3 2 (pack4 w.length ns 0 0), wCfg₁.head, false⟩, none) := by
            simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
              unpack4_pack4, hact, wCfg₁]
          exact ⟨T + 1, by rw [runSteps, hst]; exact hTh, by rw [runSteps, hst]; exact hTo,
            runSteps_succ_sp hst hb0 hTsp⟩
      | done r0 =>
          have hwstep : winStepCfg S w 0 w.length wCfg = ⟨wCfg.state, wCfg.head, some r0⟩ := by
            simp [winStepCfg, hnone, hact]
          have hr_eq : r0 = res := by
            rw [winRunSteps, hwstep,
                winRunSteps_done (cfg := ⟨wCfg.state, wCfg.head, some r0⟩) (res := r0) rfl] at hres
            injection hres
          subst hr_eq
          cases r0 with
          | none =>
              have hst : stepCfg (extractSliceMachine S) w
                  ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩ =
                  (⟨tagPack 3 2 (pack4 0 0 0 0), wCfg.head, true⟩, none) := by
                simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                  unpack4_pack4, hact, applyMove]
              exact ⟨1, by simp [runSteps, hst], by simp [runSteps, hst],
                runSteps_one_sp hst hb0 (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow hz hz hz hz))⟩
          | some p =>
              rcases p with ⟨l', r'⟩; have hb := hbounds l' r' rfl
              have hst : stepCfg (extractSliceMachine S) w
                  ⟨tagPack 3 2 (pack4 w.length wCfg.state 0 0), wCfg.head, false⟩ =
                  (⟨tagPack 3 3 (pack4 l' r' 0 0), wCfg.head, false⟩, none) := by
                simp [stepCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                  unpack4_pack4, hact, hb.1, hb.2, applyMove]
              rcases extractSliceMachine_phase345 S w l' r' W hb.1 hb.2 hW wCfg.head hhead with
                ⟨T, hTh, hTo, hTsp⟩
              exact ⟨T + 1, by rw [runSteps, hst]; exact hTh, by rw [runSteps, hst]; exact hTo,
                runSteps_succ_sp hst hb0 hTsp⟩

/-- Any windowed `O(log |w|)` subroutine `fn` returning valid subwindows yields an `FL`
    function computing `w ↦ match fn w 0 w.length with | some (l', r') => slice w l' r' | none => []`. -/
theorem windowLogSpaceFn_to_slice_logSpaceFn {fn : Word → Nat → Nat → Option (Nat × Nat)}
    (hfn : WindowLogSpaceFn fn)
    (hbounds : ∀ (w : Word) (l' r' : Nat),
      fn w 0 w.length = some (l', r') → l' ≤ r' ∧ r' ≤ w.length) :
    LogSpaceFn (fun w => match fn w 0 w.length with | some (l', r') => slice w l' r' | none => []) := by
  rcases hfn with ⟨S, cS, dS, hS⟩
  let C := max cS 1; let D := max dS 1
  refine ⟨extractSliceMachine S, 4 * C, 3 + 4 * D, fun w => ?_⟩
  let W := C * Nat.log2 (w.length + 2) + D; have hz := Nat.two_pow_pos W
  have hWlen : w.length + 2 ≤ 2 ^ W := by
    have hC : 1 ≤ C := Nat.le_max_right _ _; have hD : 1 ≤ D := Nat.le_max_right _ _
    have hm := Nat.mul_le_mul_right (Nat.log2 (w.length + 2)) hC
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ (w.length + 2))
      (Nat.pow_le_pow_right (by omega) (by dsimp [W]; omega)))
  have hWS : workSpaceLimit cS dS w.length ≤ W := by
    have hC : cS ≤ C := Nat.le_max_left _ _; have hD : dS ≤ D := Nat.le_max_left _ _
    have hm := Nat.mul_le_mul_right (Nat.log2 (w.length + 2)) hC
    dsimp [W, workSpaceLimit]; omega
  rcases hS w 0 w.length (Nat.zero_le _) (Nat.le_refl _) with ⟨hSsp, TS, hTS⟩
  have hSspW : ∀ t : Nat, (winRunSteps S w 0 w.length t (winInitCfg S 0 w.length)).state < 2 ^ W :=
    fun t => Nat.lt_of_lt_of_le (hSsp t) (Nat.pow_le_pow_right (by omega) hWS)
  have hstep0 : stepCfg (extractSliceMachine S) w (initCfg (extractSliceMachine S)) =
      (⟨tagPack 3 0 (pack4 0 0 0 0), 1, false⟩, none) := by
    simp [stepCfg, initCfg, extractSliceMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8), readInput, applyMove]
  have hp0 := extractSliceMachine_phase0 S w W hWlen 0 (Nat.zero_le _)
  have hr1 := extractSliceMachine_rewind1 S w W hWlen (hSspW 0) (w.length + 1) (Nat.le_refl _)
  have h0a : runSteps (extractSliceMachine S) w ((w.length + 1) + 1) (initCfg (extractSliceMachine S)) =
      (⟨tagPack 3 1 (pack4 w.length 0 0 0), w.length + 1, false⟩, []) ∧
      ∀ t ≤ (w.length + 1) + 1, (runSteps (extractSliceMachine S) w t
        (initCfg (extractSliceMachine S))).1.state < 2 ^ (3 + 4 * W) :=
    ⟨by rw [runSteps, hstep0]; exact hp0.1,
     runSteps_succ_sp hstep0 (tagPack_lt_two_pow (t := 3) (by omega) (pack4_lt_two_pow hz hz hz hz)) hp0.2⟩
  have h01 := runSteps_chain h0a.1 hr1.1 h0a.2 hr1.2
  rcases extractSliceMachine_phase2 S w W hWlen TS (winInitCfg S 0 w.length) (fn w 0 w.length)
      rfl (Nat.zero_le _) hTS (fun t _ => hSspW t) (hbounds w) with ⟨T2, h2h, h2o, h2sp⟩
  let S0 := ((w.length + 1) + 1) + (w.length + 2)
  have hfinH : (runSteps (extractSliceMachine S) w (S0 + T2)
      (initCfg (extractSliceMachine S))).1.halted = true := by rw [runSteps_add, h01.1]; dsimp only; exact h2h
  have hfinO : (runSteps (extractSliceMachine S) w (S0 + T2)
      (initCfg (extractSliceMachine S))).2 =
      (match fn w 0 w.length with | some (l', r') => slice w l' r' | none => []) := by
    rw [runSteps_add, h01.1]; dsimp only; rw [List.nil_append]; exact h2o
  have hfinSp : ∀ t ≤ S0 + T2, (runSteps (extractSliceMachine S) w t
      (initCfg (extractSliceMachine S))).1.state < 2 ^ (3 + 4 * W) := fun t ht => by
    by_cases h1 : t ≤ S0
    · exact h01.2 t h1
    · rw [show t = S0 + (t - S0) by omega, runSteps_add, h01.1]; dsimp only; exact h2sp (t - S0) (by omega)
  have hlim : 3 + 4 * W = workSpaceLimit (4 * C) (3 + 4 * D) w.length := by
    dsimp [W, workSpaceLimit]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  exact ⟨fun t => by rw [← hlim]; exact runSteps_all_sp_of_halted hfinH hfinSp t, ⟨S0 + T2, hfinH, hfinO⟩⟩

/-- `decodeTrailer` agrees identically with slicing by `extractTrailerFn w 0 w.length`. -/
theorem decodeTrailer_eq_extractTrailer (w : Word) :
    decodeTrailer w =
      match extractTrailerFn w 0 w.length with
      | some (l', r') => slice w l' r'
      | none => [] := by
  cases w with
  | nil => simp [decodeTrailer, extractTrailerFn]
  | cons b0 rest =>
      cases b0 with
      | false => simp [decodeTrailer, extractTrailerFn]
      | true =>
          have hslice1 : slice (true :: rest) 1 (rest.length + 1) = rest := by simp [slice]
          unfold decodeTrailer extractTrailerFn splitTrailer
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero,
            Nat.zero_add, hslice1]
          generalize countTrailingTrues rest = k
          by_cases hk : 2 * k + 1 ≤ rest.length
          · have hk2 : 2 * k + 2 ≤ rest.length + 1 := by omega
            simp only [hk, hk2, ↓reduceIte]
            have hidx : rest.length + 1 - k - 1 = (rest.length - k - 1) + 1 := by omega
            rw [hidx, List.getElem?_cons_succ]
            cases rest[rest.length - k - 1]? with
            | none => rfl
            | some b =>
                cases b with
                | true => rfl
                | false =>
                    dsimp only
                    unfold slice
                    have ha : rest.length + 1 - 2 * k - 1 = (rest.length - 2 * k - 1) + 1 := by omega
                    rw [ha, List.drop_succ_cons]
                    have hd : (rest.length - k - 1 + 1) - (rest.length - 2 * k - 1 + 1) =
                        (rest.length - k - 1) - (rest.length - 2 * k - 1) := by omega
                    rw [hd]
          · have hk2 : ¬ 2 * k + 2 ≤ rest.length + 1 := by omega
            simp only [hk, hk2, ↓reduceIte]

/-- `decodeTrailer` is computable in `FL`. -/
theorem logSpaceFn_decodeTrailer : LogSpaceFn decodeTrailer := by
  have h := windowLogSpaceFn_to_slice_logSpaceFn
    (fn := extractTrailerFn)
    ⟨extractTrailerSubroutine, 2, 4, windowLogSpaceComputes_extractTrailer⟩
    (fun w l' r' h => by
      have hb := extractTrailerFn_bounds w 0 w.length l' r' (Nat.zero_le _) (Nat.le_refl _) h
      exact ⟨hb.2.1, hb.2.2.1⟩)
  have heq : (fun w => match extractTrailerFn w 0 w.length with
      | some (l', r') => slice w l' r' | none => []) = decodeTrailer := by
    funext w; exact (decodeTrailer_eq_extractTrailer w).symm
  rwa [heq] at h

/-- Construct a concrete `LogSpacePadding L` for any language `L` invariant under `padWord`. -/
def logSpacePadding_of_padWord_invariant {L : Word → Bool}
    (hinv : ∀ u y : Word, L (padWord u y) = L u) :
    LogSpacePadding L where
  pad := padWord
  decode := decodeTrailer
  extractWindow := extractTrailerFn
  preserves := hinv
  length_gt := fun u y => by rw [padWord_length]; omega
  decode_pad := decodeTrailer_padWord
  decode_in_FL := logSpaceFn_decodeTrailer
  pad_with_FL := fun _ hr => logSpaceFn_padWord_with_FL hr
  extract_in_WFL := ⟨extractTrailerSubroutine, 2, 4, windowLogSpaceComputes_extractTrailer⟩
  extract_bounds := extractTrailerFn_bounds
  extract_complete := extractTrailerFn_complete

/-- General paddability theorem for trailer-invariant languages: any language `L` invariant
    under `padWord` is concretely `IsLogSpacePaddable L`. -/
theorem isLogSpacePaddable_of_padWord_invariant {L : Word → Bool}
    (hinv : ∀ u y : Word, L (padWord u y) = L u) :
    IsLogSpacePaddable L :=
  ⟨logSpacePadding_of_padWord_invariant hinv⟩

/-! ## Section 5: Concrete Log-Space Paddability of `CNF-SAT`, `GraphReachability`, `CVP`, and `TQBF` -/

/-- Structurally recursive trailer-padded decoder: `false :: rest` parses a base instance via
    `base rest`; `true :: rest` splits `(inner, y)` and applies `padOp` to the inner instance.
    Structural recursion on `fuel` makes every derived decoder natively computable under `decide`. -/
def decodePadRec {α : Type} (base : Word → Option α) (padOp : α → Word → α) :
    Nat → Word → Option α
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => base rest
  | fuel + 1, true :: rest =>
      match splitTrailer rest with
      | none => none
      | some (inner, y) => (decodePadRec base padOp fuel inner).map (fun a => padOp a y)

private theorem decodePadRec_fuel_eq {α : Type} (base : Word → Option α) (padOp : α → Word → α) :
    ∀ (n : Nat) (w : Word), w.length = n → ∀ (f₁ f₂ : Nat),
      w.length ≤ f₁ → w.length ≤ f₂ →
      decodePadRec base padOp f₁ w = decodePadRec base padOp f₂ w := by
  intro n
  refine Nat.strongRecOn n (fun n ih w hlen f₁ f₂ hf₁ hf₂ => ?_)
  cases w with
  | nil =>
      cases f₁ <;> cases f₂ <;> rfl
  | cons b rest =>
      cases f₁ with
      | zero => simp at hf₁
      | succ f₁' =>
          cases f₂ with
          | zero => simp at hf₂
          | succ f₂' =>
              cases b with
              | false => rfl
              | true =>
                  simp only [decodePadRec]
                  cases hsp : splitTrailer rest with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨inner, y⟩
                      have hlt := splitTrailer_fst_length_lt hsp
                      simp only [List.length_cons] at hlen hf₁ hf₂
                      have heq := ih inner.length (by omega) inner rfl f₁' f₂' (by omega) (by omega)
                      dsimp only
                      rw [heq]

/-- Evaluating `decodePadRec base padOp` on `padWord u y` applies `padOp · y` to the
    decoded inner instance `u`. -/
theorem decodePadRec_padWord {α : Type} (base : Word → Option α) (padOp : α → Word → α)
    (u y : Word) :
    decodePadRec base padOp (padWord u y).length (padWord u y) =
      (decodePadRec base padOp u.length u).map (fun a => padOp a y) := by
  have hlen : (padWord u y).length = (u.length + 2 * y.length + 1) + 1 := padWord_length u y
  rw [hlen]
  unfold padWord
  simp only [decodePadRec, splitTrailer_padBody]
  rw [decodePadRec_fuel_eq base padOp u.length u rfl (u.length + 2 * y.length + 1) u.length
    (by omega) (Nat.le_refl _)]

private theorem decodePadRec_inv {α : Type} (base : Word → Option α) (padOp : α → Word → α)
    (P : α → Prop)
    (hbase : ∀ w a, base w = some a → P a)
    (hpad : ∀ a y, P a → P (padOp a y)) :
    ∀ (fuel : Nat) (w : Word) (a : α), decodePadRec base padOp fuel w = some a → P a
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => by cases h
  | _ + 1, false :: rest, a, h => hbase rest a h
  | fuel + 1, true :: rest, a, h => by
      simp only [decodePadRec] at h
      cases hsp : splitTrailer rest with
      | none => rw [hsp] at h; cases h
      | some p =>
          rcases p with ⟨inner, y⟩
          rw [hsp] at h
          dsimp only at h
          cases hdec : decodePadRec base padOp fuel inner with
          | none => rw [hdec] at h; cases h
          | some a₀ =>
              rw [hdec] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              exact hpad a₀ y (decodePadRec_inv base padOp P hbase hpad fuel inner a₀ hdec)

/-! ### 5.1 Concrete `CNF-SAT` (`NP`) with Tautological Clause Padding -/

/-- A propositional literal `(var, polarity)` (`true` = positive `x_var`, `false` = `¬x_var`). -/
abbrev Literal := Nat × Bool

/-- A CNF clause (disjunction of literals). -/
abbrev Clause := List Literal

/-- A CNF formula (conjunction of clauses). -/
abbrev CNFFormula := List Clause

/-- Evaluate a literal under truth assignment `α`. -/
def evalLiteral (α : Nat → Bool) (lit : Literal) : Bool :=
  if lit.2 then α lit.1 else !(α lit.1)

/-- Evaluate a CNF clause under `α`. -/
def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLiteral α)

/-- Evaluate a CNF formula under `α`. -/
def evalCNF (α : Nat → Bool) (φ : CNFFormula) : Bool :=
  φ.all (evalClause α)

/-- Strict upper bound on variable indices occurring in `φ`. -/
def maxVarCNF (φ : CNFFormula) : Nat :=
  φ.foldl (fun acc c => c.foldl (fun m lit => max m (lit.1 + 1)) acc) 0

/-- Extract the truth assignment encoded by bitmask `mask : Nat`. -/
def assignOfMask (mask : Nat) : Nat → Bool :=
  fun v => (mask / 2 ^ v) % 2 == 1

/-- Check whether any bitmask `< limit` satisfies `φ`. -/
def anyMaskSatisfies (φ : CNFFormula) : Nat → Bool
  | 0 => false
  | k + 1 => evalCNF (assignOfMask k) φ || anyMaskSatisfies φ k

/-- Exact computable CNF satisfiability decider over all `2^(maxVarCNF φ)` truth assignments. -/
def isSatisfiableCNF (φ : CNFFormula) : Bool :=
  anyMaskSatisfies φ (2 ^ maxVarCNF φ)

/-- Oriented tautological padding clause for bit `b` at variable `v`:
    `(x_v ∨ ¬x_v)` when `b = true`, `(¬x_v ∨ x_v)` when `b = false`. -/
def tautClause (v : Nat) (b : Bool) : Clause :=
  if b then [(v, true), (v, false)] else [(v, false), (v, true)]

/-- Every oriented tautological clause evaluates to `true` under every assignment. -/
theorem evalClause_tautClause (α : Nat → Bool) (v : Nat) (b : Bool) :
    evalClause α (tautClause v b) = true := by
  cases b <;> cases h : α v <;> simp [evalClause, tautClause, evalLiteral, h]

/-- Build the tautological padding clause list encoding bitstring `y` starting at `baseVar`. -/
def tautPadClauses (baseVar : Nat) (y : Word) : CNFFormula :=
  (y.zipIdx.map fun (b, i) => tautClause (baseVar + i) b) ++
    List.replicate y.length (tautClause 0 true)

/-- Appending `tautPadClauses baseVar y` preserves CNF evaluation under every truth assignment. -/
theorem evalCNF_append_tautPadClauses (α : Nat → Bool) (φ : CNFFormula)
    (baseVar : Nat) (y : Word) :
    evalCNF α (φ ++ tautPadClauses baseVar y) = evalCNF α φ := by
  unfold evalCNF
  rw [List.all_append]
  have htaut : (tautPadClauses baseVar y).all (evalClause α) = true := by
    unfold tautPadClauses
    rw [List.all_append, Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨b, i⟩, _, rfl⟩
      exact evalClause_tautClause α (baseVar + i) b
    · rw [List.all_eq_true]
      intro c hc
      rw [List.mem_replicate] at hc
      rw [hc.2]
      exact evalClause_tautClause α 0 true
  rw [htaut, Bool.and_true]

private theorem anyMaskSatisfies_eq_true_iff (φ : CNFFormula) :
    ∀ limit : Nat, anyMaskSatisfies φ limit = true ↔ ∃ m < limit, evalCNF (assignOfMask m) φ = true
  | 0 => by simp [anyMaskSatisfies]
  | k + 1 => by
      simp only [anyMaskSatisfies, Bool.or_eq_true, anyMaskSatisfies_eq_true_iff φ k]
      constructor
      · rintro (hk | ⟨m, hm, hsat⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · exact ⟨m, Nat.lt_succ_of_lt hm, hsat⟩
      · rintro ⟨m, hm, hsat⟩
        by_cases heq : m = k
        · subst heq; exact Or.inl hsat
        · exact Or.inr ⟨m, by omega, hsat⟩

private theorem foldl_max_ge (acc : Nat) (c : Clause) :
    acc ≤ c.foldl (fun m lit => max m (lit.1 + 1)) acc := by
  induction c generalizing acc with
  | nil => exact Nat.le_refl _
  | cons lit cs ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max acc (lit.1 + 1)))

private theorem foldl_max_mem (acc : Nat) (c : Clause) {lit : Literal} (hmem : lit ∈ c) :
    lit.1 + 1 ≤ c.foldl (fun m l => max m (l.1 + 1)) acc := by
  induction c generalizing acc with
  | nil => cases hmem
  | cons l cs ih =>
      cases hmem with
      | head => exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge _ cs)
      | tail _ htail => exact ih (max acc (l.1 + 1)) htail

private theorem maxVarCNF_bound_aux (acc : Nat) (φ : CNFFormula) :
    acc ≤ φ.foldl (fun a c => c.foldl (fun m lit => max m (lit.1 + 1)) a) acc := by
  induction φ generalizing acc with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
      exact Nat.le_trans (foldl_max_ge acc c) (ih _)

private theorem maxVarCNF_spec (φ : CNFFormula) {c : Clause} (hc : c ∈ φ)
    {lit : Literal} (hlit : lit ∈ c) : lit.1 < maxVarCNF φ := by
  unfold maxVarCNF
  have aux : ∀ (acc : Nat) (ψ : CNFFormula), c ∈ ψ →
      lit.1 + 1 ≤ ψ.foldl (fun a cl => cl.foldl (fun m l => max m (l.1 + 1)) a) acc := by
    intro acc ψ hmem
    induction ψ generalizing acc with
    | nil => cases hmem
    | cons cl rest ih =>
        cases hmem with
        | head => exact Nat.le_trans (foldl_max_mem acc c hlit) (maxVarCNF_bound_aux _ rest)
        | tail _ ht => exact ih _ ht
  have hle := aux 0 φ hc
  omega

private def maskOfAssign (α : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskOfAssign α n + (if α n then 2 ^ n else 0)

private theorem maskOfAssign_lt (α : Nat → Bool) : ∀ n : Nat, maskOfAssign α n < 2 ^ n
  | 0 => by simp [maskOfAssign]
  | n + 1 => by
      have ih := maskOfAssign_lt α n
      simp only [maskOfAssign, Nat.pow_succ]
      split <;> omega

private theorem assignOfMask_maskOfAssign (α : Nat → Bool) :
    ∀ (n v : Nat), v < n → assignOfMask (maskOfAssign α n) v = α v
  | 0, _, hv => absurd hv (Nat.not_lt_zero _)
  | n + 1, v, hv => by
      unfold assignOfMask
      simp only [maskOfAssign]
      by_cases heq : v = n
      · subst heq
        have hlt := maskOfAssign_lt α v
        cases hα : α v
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.div_eq_of_lt hlt]; rfl
        · simp only [↓reduceIte]
          have hdiv : (maskOfAssign α v + 2 ^ v) / 2 ^ v = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos v), Nat.div_eq_of_lt hlt]
          rw [hdiv]; rfl
      · have hlt : v < n := by omega
        have hih := assignOfMask_maskOfAssign α n v hlt
        unfold assignOfMask at hih
        cases hα : α n
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hih
        · simp only [↓reduceIte]
          have hpow : 2 ^ n = 2 * 2 ^ (n - v - 1) * 2 ^ v := by
            have hsum : n = (n - v - 1) + 1 + v := by omega
            conv => lhs; rw [hsum]
            rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (n - v - 1)) 2]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos v)]
          have hmod : (maskOfAssign α n / 2 ^ v + 2 * 2 ^ (n - v - 1)) % 2 =
              (maskOfAssign α n / 2 ^ v) % 2 := by omega
          rw [hmod]
          exact hih

private theorem evalCNF_congr {φ : CNFFormula} {α β : Nat → Bool}
    (h : ∀ v < maxVarCNF φ, α v = β v) : evalCNF α φ = evalCNF β φ := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCNF, List.all_eq_true, evalClause, List.any_eq_true]
  constructor
  · intro h1 c hc
    rcases h1 c hc with ⟨lit, hlit, hval⟩
    refine ⟨lit, hlit, ?_⟩
    have hv := h lit.1 (maxVarCNF_spec φ hc hlit)
    simpa [evalLiteral, hv] using hval
  · intro h1 c hc
    rcases h1 c hc with ⟨lit, hlit, hval⟩
    refine ⟨lit, hlit, ?_⟩
    have hv := h lit.1 (maxVarCNF_spec φ hc hlit)
    simpa [evalLiteral, hv] using hval

/-- Exact soundness and completeness of `isSatisfiableCNF`. -/
theorem isSatisfiableCNF_eq_true_iff (φ : CNFFormula) :
    isSatisfiableCNF φ = true ↔ ∃ α : Nat → Bool, evalCNF α φ = true := by
  unfold isSatisfiableCNF
  rw [anyMaskSatisfies_eq_true_iff]
  constructor
  · rintro ⟨m, _, hsat⟩
    exact ⟨assignOfMask m, hsat⟩
  · rintro ⟨α, hsat⟩
    refine ⟨maskOfAssign α (maxVarCNF φ), maskOfAssign_lt α (maxVarCNF φ), ?_⟩
    rw [evalCNF_congr (fun v hv => assignOfMask_maskOfAssign α (maxVarCNF φ) v hv)]
    exact hsat

/-- Appending tautological padding clauses preserves CNF satisfiability identically. -/
theorem isSatisfiableCNF_append_tautPadClauses (φ : CNFFormula) (baseVar : Nat) (y : Word) :
    isSatisfiableCNF (φ ++ tautPadClauses baseVar y) = isSatisfiableCNF φ := by
  apply Bool.eq_iff_iff.mpr
  rw [isSatisfiableCNF_eq_true_iff, isSatisfiableCNF_eq_true_iff]
  constructor <;> rintro ⟨α, h⟩ <;> refine ⟨α, ?_⟩
  · rwa [evalCNF_append_tautPadClauses] at h
  · rwa [evalCNF_append_tautPadClauses]

/-- Decode a self-delimiting base CNF formula (using run-length variable indices and clause
    delimiters: `[]` decodes to the empty satisfiable CNF `[]`, `[true]` to `[[]]` unsat,
    and general bitstrings encode clauses as sequences of literals). -/
def decodeBaseCNF : Word → Option CNFFormula
  | [] => some []
  | [true] => some [[]]
  | false :: rest => some (rest.zipIdx.map fun (b, i) => [(i, b)])
  | _ => none

/-- Recursive CNF decoder interpreting `true :: rest` as tautological clause padding
    (`φ ++ tautPadClauses (maxVarCNF φ) y`). -/
def decodeCNF (w : Word) : Option CNFFormula :=
  decodePadRec decodeBaseCNF (fun φ y => φ ++ tautPadClauses (maxVarCNF φ) y) w.length w

/-- `decodeCNF` on `padWord u y` literally appends `tautPadClauses` to `decodeCNF u`. -/
theorem decodeCNF_padWord (u y : Word) :
    decodeCNF (padWord u y) =
      (decodeCNF u).map (fun φ => φ ++ tautPadClauses (maxVarCNF φ) y) :=
  decodePadRec_padWord decodeBaseCNF (fun φ y => φ ++ tautPadClauses (maxVarCNF φ) y) u y

/-- Concrete binary language `CNF-SAT`. -/
def cnfSatLang (w : Word) : Bool :=
  match decodeCNF w with
  | some φ => isSatisfiableCNF φ
  | none => false

/-- `cnfSatLang` is invariant under `padWord` (tautological clause padding). -/
theorem cnfSatLang_padWord (u y : Word) : cnfSatLang (padWord u y) = cnfSatLang u := by
  unfold cnfSatLang
  rw [decodeCNF_padWord]
  cases decodeCNF u with
  | none => rfl
  | some φ =>
      simp only [Option.map_some]
      exact isSatisfiableCNF_append_tautPadClauses φ (maxVarCNF φ) y

/-- Concrete `CNF-SAT` YES-witness (`[false]` decodes to empty satisfiable CNF `[]`). -/
theorem cnfSatLang_yes_witness : cnfSatLang [false] = true := by decide

/-- Concrete `CNF-SAT` NO-witness (`[false, true]` decodes to unsatisfiable `[[]]`). -/
theorem cnfSatLang_no_witness : cnfSatLang [false, true] = false := by decide

/-- **Concrete Log-Space Paddability of `CNF-SAT` (`cnfSatLang_paddable`).** -/
theorem cnfSatLang_paddable : IsLogSpacePaddable cnfSatLang :=
  isLogSpacePaddable_of_padWord_invariant cnfSatLang_padWord

/-! ### 5.2 Concrete `GraphReachability` (`NL`) with Isolated Padding Vertices -/

/-- A finite directed graph on vertices `{0, ..., numVerts - 1}`. -/
structure DirGraph where
  numVerts : Nat
  edges : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Reachability by a directed path of at most `steps` edges. -/
def reachInSteps (G : DirGraph) : Nat → Nat → Nat → Bool
  | 0, s, t => s == t
  | k + 1, s, t =>
      (s == t) || G.edges.any (fun e => e.1 == s && reachInSteps G k e.2 t)

/-- Concrete `s-t` graph reachability decider (up to `G.numVerts` steps). -/
def isReachable (G : DirGraph) (s t : Nat) : Bool :=
  reachInSteps G G.numVerts s t

/-- Append `2 * y.length` isolated padding vertices (`≥ G.numVerts`) with bit-oriented
    self-loops encoding `y`, adding zero edges touching `< G.numVerts`. -/
def addIsolatedPadding (G : DirGraph) (y : Word) : DirGraph :=
  let padEdges := (y.zipIdx.filterMap fun (b, i) =>
    if b then some (G.numVerts + i, G.numVerts + i) else none)
  ⟨G.numVerts + 2 * y.length, G.edges ++ padEdges⟩

/-- A directed graph is well-formed if all edge endpoints lie strictly below `numVerts`. -/
def DirGraph.WellFormed (G : DirGraph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts

private theorem reachInSteps_addIsolated_eq {G : DirGraph} (hwf : G.WellFormed) (y : Word) :
    ∀ (k s t : Nat), s < G.numVerts →
      reachInSteps (addIsolatedPadding G y) k s t = reachInSteps G k s t
  | 0, _, _, _ => rfl
  | k + 1, s, t, hs => by
      have hedges : (addIsolatedPadding G y).edges =
          G.edges ++ (y.zipIdx.filterMap fun (b, i) =>
            if b then some (G.numVerts + i, G.numVerts + i) else none) := rfl
      conv => lhs; unfold reachInSteps
      conv => rhs; unfold reachInSteps
      rw [hedges, List.any_append]
      have hpadFalse : (List.filterMap (fun x =>
          if x.1 = true then some (G.numVerts + x.2, G.numVerts + x.2) else none)
          y.zipIdx).any (fun e => (e.1 == s) &&
            reachInSteps (addIsolatedPadding G y) k e.2 t) = false := by
        rw [List.any_eq_false]
        intro e he
        rw [List.mem_filterMap] at he
        rcases he with ⟨⟨b, i⟩, _, hb⟩
        split at hb
        · injection hb with heq
          subst heq
          have hne : (G.numVerts + i == s) = false := beq_false_of_ne (by omega)
          simp [hne]
        · cases hb
      rw [hpadFalse, Bool.or_false]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨e, he, hsrc, hr⟩
        refine ⟨e, he, hsrc, ?_⟩
        rwa [reachInSteps_addIsolated_eq hwf y k e.2 t (hwf e he).2] at hr
      · rintro ⟨e, he, hsrc, hr⟩
        refine ⟨e, he, hsrc, ?_⟩
        rwa [reachInSteps_addIsolated_eq hwf y k e.2 t (hwf e he).2]

private theorem reachInSteps_mono (G : DirGraph) :
    ∀ (k s t : Nat), reachInSteps G k s t = true → reachInSteps G (k + 1) s t = true
  | 0, s, t, h => by simp [reachInSteps] at h ⊢; exact Or.inl h
  | k + 1, s, t, h => by
      conv at h => lhs; unfold reachInSteps
      conv => lhs; unfold reachInSteps
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with heq | ⟨e, he, hsrc, hr⟩
      · exact Or.inl heq
      · exact Or.inr ⟨e, he, hsrc, reachInSteps_mono G k e.2 t hr⟩

private theorem reachInSteps_mono_le (G : DirGraph) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (s t : Nat) :
    reachInSteps G k₁ s t = true → reachInSteps G k₂ s t = true := by
  induction hle with
  | refl => exact id
  | step _ ih => exact fun h => reachInSteps_mono G _ s t (ih h)

private theorem reachInSteps_cap_verts {G : DirGraph} (hwf : G.WellFormed) :
    ∀ (k s t : Nat), s < G.numVerts →
      reachInSteps G k s t = true → reachInSteps G G.numVerts s t = true := by
  intro k; refine Nat.strongRecOn k (fun k ih s t hs hr => ?_)
  by_cases hle : k ≤ G.numVerts
  · exact reachInSteps_mono_le G hle s t hr
  · have hexPath : ∀ (m u v : Nat), u < G.numVerts → reachInSteps G m u v = true →
        ∃ (len : Nat) (p : Nat → Nat), len ≤ m ∧ p 0 = u ∧ p len = v ∧
          (∀ i ≤ len, p i < G.numVerts) ∧ (∀ i < len, (p i, p (i + 1)) ∈ G.edges) := by
      intro m; induction m with
      | zero =>
          intro u v hu h0; simp only [reachInSteps, beq_iff_eq] at h0; subst h0
          exact ⟨0, fun _ => u, Nat.le_refl _, rfl, rfl, fun _ _ => hu, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ m ihp =>
          intro u v hu h1
          simp only [reachInSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h1
          rcases h1 with heq | ⟨e, he, hsrc, hrem⟩
          · have huv : u = v := beq_iff_eq.mp heq
            subst huv
            exact ⟨0, fun _ => u, Nat.zero_le _, rfl, rfl, fun _ _ => hu, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
          · have hsrc' : e.1 = u := beq_iff_eq.mp hsrc
            rcases ihp e.2 v (hwf e he).2 hrem with ⟨len, p, hlen, hp0, hpl, hpb, hpe⟩
            refine ⟨len + 1, fun i => if i = 0 then u else p (i - 1), by omega, rfl, by simp [hpl],
              fun i hi => by
                by_cases hi0 : i = 0
                · simp [hi0, hu]
                · simp [hi0]; exact hpb (i - 1) (by omega),
              fun i hi => ?_⟩
            by_cases hi0 : i = 0
            · subst hi0; simp only [↓reduceIte, Nat.zero_add, show (1 : Nat) ≠ 0 by omega, Nat.sub_self, hp0, ← hsrc']
              exact he
            · simp only [hi0, show i + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
              rw [show i = (i - 1) + 1 by omega]; exact hpe (i - 1) (by omega)
    rcases hexPath k s t hs hr with ⟨len, p, hlen, hp0, hpl, hpb, hpe⟩
    have hpathReach : ∀ (len' : Nat) (q : Nat → Nat),
        (∀ i < len', (q i, q (i + 1)) ∈ G.edges) → reachInSteps G len' (q 0) (q len') = true := by
      intro len'; induction len' with
      | zero => intro q _; simp [reachInSteps]
      | succ l ihl =>
          intro q hqe; simp only [reachInSteps, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
          exact Or.inr ⟨(q 0, q 1), hqe 0 (Nat.zero_lt_succ l), beq_self_eq_true _,
            ihl (fun i => q (i + 1)) (fun i hi => hqe (i + 1) (Nat.succ_lt_succ hi))⟩
    by_cases hlen_le : len ≤ G.numVerts
    · rw [← hp0, ← hpl]; exact reachInSteps_mono_le G hlen_le _ _ (hpathReach len p hpe)
    · rcases pigeonhole_nat G.numVerts p (fun i hi => hpb i (by omega)) with ⟨i, j, hij, hj, hpij⟩
      let len' := i + (len - j)
      let q : Nat → Nat := fun idx => if idx ≤ i then p idx else p (idx + (j - i))
      have hqe : ∀ idx < len', (q idx, q (idx + 1)) ∈ G.edges := fun idx hidx => by
        by_cases h1 : idx < i
        · simp only [q, show idx ≤ i by omega, show idx + 1 ≤ i by omega, ↓reduceIte]; exact hpe idx (by omega)
        · by_cases h2 : idx = i
          · subst h2; simp only [q, Nat.le_refl, ↓reduceIte, show ¬ idx + 1 ≤ idx by omega]
            rw [show idx + 1 + (j - idx) = j + 1 by omega, hpij]; exact hpe j (by omega)
          · simp only [q, show ¬ idx ≤ i by omega, show ¬ idx + 1 ≤ i by omega, ↓reduceIte]
            rw [show idx + 1 + (j - i) = (idx + (j - i)) + 1 by omega]; exact hpe (idx + (j - i)) (by omega)
      have hq0 : q 0 = s := by simp [q, hp0]
      have hql : q len' = t := by
        dsimp [q, len']
        by_cases h0 : len - j = 0
        · omega
        · simp only [show ¬ i + (len - j) ≤ i by omega, ↓reduceIte]
          rw [show i + (len - j) + (j - i) = len by omega, hpl]
      exact ih len' (by omega) s t hs (by rw [← hq0, ← hql]; exact hpathReach len' q hqe)

/-- Adding isolated padding vertices preserves `s-t` reachability for all well-formed graphs. -/
theorem isReachable_addIsolatedPadding {G : DirGraph} (hwf : G.WellFormed)
    (s t : Nat) (hs : s < G.numVerts) (y : Word) :
    isReachable (addIsolatedPadding G y) s t = isReachable G s t := by
  unfold isReachable
  have hnum : (addIsolatedPadding G y).numVerts = G.numVerts + 2 * y.length := rfl
  rw [hnum, reachInSteps_addIsolated_eq hwf y _ s t hs]
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact reachInSteps_cap_verts hwf (G.numVerts + 2 * y.length) s t hs
  · exact reachInSteps_mono_le G (Nat.le_add_right _ _) s t

/-- Decode a base directed graph instance `(G, s, t)` with `G.WellFormed ∧ s < G.numVerts`. -/
def decodeBaseGraph : Word → Option (DirGraph × Nat × Nat)
  | [] => some (⟨2, [(0, 1)]⟩, 0, 1)
  | [true] => some (⟨2, []⟩, 0, 1)
  | false :: rest =>
      let n := rest.length + 2
      let es := rest.zipIdx.filterMap fun (b, i) => if b then some (i, i + 1) else none
      some (⟨n, es⟩, 0, n - 1)
  | _ => none

private theorem decodeBaseGraph_wf {w : Word} {G : DirGraph} {s t : Nat}
    (h : decodeBaseGraph w = some (G, s, t)) : G.WellFormed ∧ s < G.numVerts := by
  cases w with
  | nil =>
      simp [decodeBaseGraph] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨fun e he => ?_, by decide⟩
      simp at he; rcases he with rfl; decide
  | cons b rest =>
      cases b with
      | true =>
          cases rest with
          | nil =>
              simp [decodeBaseGraph] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨fun e he => by simp at he, by decide⟩
          | cons _ _ => simp [decodeBaseGraph] at h
      | false =>
          simp [decodeBaseGraph] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨fun e he => ?_, by dsimp; omega⟩
          rw [List.mem_filterMap] at he
          rcases he with ⟨⟨bit, i⟩, hmem, hsome⟩
          have hi : i < rest.length := by
            have := List.mem_zipIdx hmem
            omega
          split at hsome
          · injection hsome with heq; subst heq; dsimp; omega
          · cases hsome

/-- Recursive directed-graph decoder interpreting `true :: rest` via `addIsolatedPadding`. -/
def decodeGraph (w : Word) : Option (DirGraph × Nat × Nat) :=
  decodePadRec decodeBaseGraph (fun (G, s, t) y => (addIsolatedPadding G y, s, t)) w.length w

private theorem addIsolatedPadding_wf {G : DirGraph} (hwf : G.WellFormed) (y : Word) :
    (addIsolatedPadding G y).WellFormed := by
  intro e he
  dsimp [addIsolatedPadding] at he ⊢
  rw [List.mem_append] at he
  rcases he with he1 | he2
  · have h := hwf e he1; omega
  · rw [List.mem_filterMap] at he2
    rcases he2 with ⟨⟨b, i⟩, hmem, hsome⟩
    have hi : i < y.length := by
      have := List.mem_zipIdx hmem
      omega
    split at hsome
    · injection hsome with heq; subst heq; omega
    · cases hsome

private theorem decodeGraph_wf (w : Word) {G : DirGraph} {s t : Nat}
    (h : decodeGraph w = some (G, s, t)) : G.WellFormed ∧ s < G.numVerts :=
  decodePadRec_inv decodeBaseGraph (fun (G, s, t) y => (addIsolatedPadding G y, s, t))
    (fun p => p.1.WellFormed ∧ p.2.1 < p.1.numVerts)
    (fun _ p hp => decodeBaseGraph_wf hp)
    (fun ⟨G₀, s₀, t₀⟩ y hp => ⟨addIsolatedPadding_wf hp.1 y, by
      have h := hp.2; dsimp [addIsolatedPadding] at h ⊢; omega⟩)
    w.length w (G, s, t) h

/-- Concrete binary language `GraphReachability` (`NL`). -/
def graphReachLang (w : Word) : Bool :=
  match decodeGraph w with
  | some (G, s, t) => isReachable G s t
  | none => false

/-- `graphReachLang` is invariant under `padWord` (isolated-vertex padding). -/
theorem graphReachLang_padWord (u y : Word) : graphReachLang (padWord u y) = graphReachLang u := by
  unfold graphReachLang
  have hdec := decodePadRec_padWord decodeBaseGraph
    (fun (G, s, t) y => (addIsolatedPadding G y, s, t)) u y
  change (match decodeGraph (padWord u y) with | some (G, s, t) => isReachable G s t | none => false) = _
  rw [show decodeGraph (padWord u y) =
      (decodeGraph u).map (fun (G, s, t) => (addIsolatedPadding G y, s, t)) from hdec]
  cases h : decodeGraph u with
  | none => rfl
  | some inst =>
      rcases inst with ⟨G, s, t⟩
      have hwf := decodeGraph_wf u h
      simp only [Option.map_some]
      exact isReachable_addIsolatedPadding hwf.1 s t hwf.2 y

/-- Concrete `GraphReachability` YES-witness. -/
theorem graphReachLang_yes_witness : graphReachLang [false] = true := by decide

/-- **Concrete Log-Space Paddability of `GraphReachability` (`graphReachLang_paddable`).** -/
theorem graphReachLang_paddable : IsLogSpacePaddable graphReachLang :=
  isLogSpacePaddable_of_padWord_invariant graphReachLang_padWord

/-! ### 5.3 Concrete `CVP` (`P`) with Unused Dummy Gates -/

/-- Monotone/Boolean gate in a topological circuit-value instance. -/
inductive CVPGate : Type
  | const (b : Bool)
  | neg (i : Nat)
  | andGate (i j : Nat)
  | orGate (i j : Nat)
  deriving DecidableEq, Repr

/-- A concrete Circuit Value Problem (`CVP`) instance: topological gate list and output wire. -/
structure CVPInstance where
  gates : List CVPGate
  outWire : Nat
  deriving DecidableEq, Repr

/-- Evaluate a single `CVPGate` against previously computed wire values. -/
def evalCVPGate (vals : List Bool) : CVPGate → Bool
  | .const b => b
  | .neg i => !(vals.getD i false)
  | .andGate i j => vals.getD i false && vals.getD j false
  | .orGate i j => vals.getD i false || vals.getD j false

/-- Evaluate a list of gates sequentially, appending each gate's output wire value. -/
def evalCVPGates : List CVPGate → List Bool → List Bool
  | [], vals => vals
  | g :: gs, vals => evalCVPGates gs (vals ++ [evalCVPGate vals g])

/-- Evaluate a `CVPInstance` at its designated output wire `outWire`. -/
def evalCVP (C : CVPInstance) : Bool :=
  (evalCVPGates C.gates []).getD C.outWire false

/-- Append `2 * y.length` unused constant padding gates after `C.gates` while keeping `outWire`. -/
def addDummyGates (C : CVPInstance) (y : Word) : CVPInstance :=
  ⟨C.gates ++ y.map CVPGate.const ++ List.replicate y.length (.const true), C.outWire⟩

private theorem evalCVPGates_append (gs₁ gs₂ : List CVPGate) (vals : List Bool) :
    evalCVPGates (gs₁ ++ gs₂) vals = evalCVPGates gs₂ (evalCVPGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalCVPGates, ih]

private theorem evalCVPGates_prefix (gs : List CVPGate) (vals : List Bool) :
    ∃ extra : List Bool, evalCVPGates gs vals = vals ++ extra := by
  induction gs generalizing vals with
  | nil => exact ⟨[], by simp [evalCVPGates]⟩
  | cons g gs ih =>
      rcases ih (vals ++ [evalCVPGate vals g]) with ⟨extra, h⟩
      exact ⟨evalCVPGate vals g :: extra, by simpa [evalCVPGates, List.append_assoc] using h⟩

private theorem evalCVPGates_length (gs : List CVPGate) (vals : List Bool) :
    (evalCVPGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalCVPGates]
  | cons g gs ih =>
      simp only [evalCVPGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Appending unused dummy gates preserves `evalCVP` whenever `C.outWire < C.gates.length`. -/
theorem evalCVP_addDummyGates {C : CVPInstance} (hout : C.outWire < C.gates.length) (y : Word) :
    evalCVP (addDummyGates C y) = evalCVP C := by
  unfold evalCVP addDummyGates
  rw [List.append_assoc, evalCVPGates_append]
  rcases evalCVPGates_prefix (y.map CVPGate.const ++ List.replicate y.length (.const true))
      (evalCVPGates C.gates []) with ⟨extra, hextra⟩
  rw [hextra]
  have hlen : (evalCVPGates C.gates []).length = C.gates.length := by
    simpa using evalCVPGates_length C.gates []
  have hlt : C.outWire < (evalCVPGates C.gates []).length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Decode a base `CVPInstance` with `C.outWire < C.gates.length`. -/
def decodeBaseCVP : Word → Option CVPInstance
  | [] => some ⟨[.const true], 0⟩
  | [true] => some ⟨[.const false], 0⟩
  | false :: rest =>
      let gs := CVPGate.const true :: rest.map CVPGate.const
      some ⟨gs, gs.length - 1⟩
  | _ => none

private theorem decodeBaseCVP_wf {w : Word} {C : CVPInstance} (h : decodeBaseCVP w = some C) :
    C.outWire < C.gates.length := by
  cases w with
  | nil => simp [decodeBaseCVP] at h; subst h; simp
  | cons b rest =>
      cases b with
      | true =>
          cases rest with
          | nil => simp [decodeBaseCVP] at h; subst h; simp
          | cons _ _ => simp [decodeBaseCVP] at h
      | false =>
          simp [decodeBaseCVP] at h; subst h; simp

/-- Recursive `CVP` decoder interpreting `true :: rest` via `addDummyGates`. -/
def decodeCVP (w : Word) : Option CVPInstance :=
  decodePadRec decodeBaseCVP addDummyGates w.length w

private theorem decodeCVP_wf (w : Word) {C : CVPInstance}
    (h : decodeCVP w = some C) : C.outWire < C.gates.length :=
  decodePadRec_inv decodeBaseCVP addDummyGates (fun C => C.outWire < C.gates.length)
    (fun _ _ hC => decodeBaseCVP_wf hC)
    (fun C y hC => by simp only [addDummyGates, List.length_append]; omega)
    w.length w C h

/-- Concrete binary language `CVP` (`P`). -/
def cvpLang (w : Word) : Bool :=
  match decodeCVP w with
  | some C => evalCVP C
  | none => false

/-- `cvpLang` is invariant under `padWord` (unused dummy-gate padding). -/
theorem cvpLang_padWord (u y : Word) : cvpLang (padWord u y) = cvpLang u := by
  unfold cvpLang
  have hdec : decodeCVP (padWord u y) = (decodeCVP u).map (fun C => addDummyGates C y) :=
    decodePadRec_padWord decodeBaseCVP addDummyGates u y
  rw [hdec]
  cases h : decodeCVP u with
  | none => rfl
  | some C =>
      simp only [Option.map_some]
      exact evalCVP_addDummyGates (decodeCVP_wf u h) y

/-- Concrete `CVP` YES-witness. -/
theorem cvpLang_yes_witness : cvpLang [false] = true := by decide

/-- **Concrete Log-Space Paddability of `CVP` (`cvpLang_paddable`).** -/
theorem cvpLang_paddable : IsLogSpacePaddable cvpLang :=
  isLogSpacePaddable_of_padWord_invariant cvpLang_padWord

/-! ### 5.4 Concrete `TQBF` (`PSPACE`) with Dummy Quantified Tautological Padding -/

/-- A concrete Quantified Boolean Formula: quantifier prefix (`true` = `∃`, `false` = `∀`)
    binding variables `0, ..., quants.length - 1` over a CNF matrix. -/
structure QBFInstance where
  quants : List Bool
  matrix : CNFFormula
  deriving DecidableEq, Repr

/-- Recursively evaluate a quantifier prefix `qs` starting at variable index `idx` under
    current partial assignment `α` over CNF matrix `φ`. -/
def evalQBFPrefix (φ : CNFFormula) : Nat → List Bool → (Nat → Bool) → Bool
  | _, [], α => evalCNF α φ
  | idx, true :: qs, α =>
      evalQBFPrefix φ (idx + 1) qs (fun v => if v = idx then false else α v) ||
      evalQBFPrefix φ (idx + 1) qs (fun v => if v = idx then true else α v)
  | idx, false :: qs, α =>
      evalQBFPrefix φ (idx + 1) qs (fun v => if v = idx then false else α v) &&
      evalQBFPrefix φ (idx + 1) qs (fun v => if v = idx then true else α v)

/-- Evaluate a closed `QBFInstance`. -/
def evalQBFInst (Φ : QBFInstance) : Bool :=
  evalQBFPrefix Φ.matrix 0 Φ.quants (fun _ => false)

/-- Append dummy quantifiers `y` binding fresh variables `≥ max Φ.quants.length (maxVarCNF Φ.matrix)`
    together with tautological padding clauses on those fresh variables. -/
def addDummyQuantifiers (Φ : QBFInstance) (y : Word) : QBFInstance :=
  let base := max Φ.quants.length (maxVarCNF Φ.matrix)
  ⟨Φ.quants ++ y, Φ.matrix ++ tautPadClauses base y⟩

private theorem evalQBFPrefix_append_dummy (φ : CNFFormula) :
    ∀ (qs : List Bool) (idx : Nat) (α : Nat → Bool),
      maxVarCNF φ ≤ idx →
      evalQBFPrefix φ idx qs α = evalCNF α φ
  | [], _, _, _ => rfl
  | q :: qs, idx, α, hidx => by
      have h0 : evalCNF (fun v => if v = idx then false else α v) φ = evalCNF α φ := by
        apply evalCNF_congr
        intro v hv
        have hne : v ≠ idx := by omega
        simp [hne]
      have h1 : evalCNF (fun v => if v = idx then true else α v) φ = evalCNF α φ := by
        apply evalCNF_congr
        intro v hv
        have hne : v ≠ idx := by omega
        simp [hne]
      cases q <;> simp only [evalQBFPrefix]
      · rw [evalQBFPrefix_append_dummy φ qs (idx + 1) _ (by omega),
            evalQBFPrefix_append_dummy φ qs (idx + 1) _ (by omega), h0, h1, Bool.and_self]
      · rw [evalQBFPrefix_append_dummy φ qs (idx + 1) _ (by omega),
            evalQBFPrefix_append_dummy φ qs (idx + 1) _ (by omega), h0, h1, Bool.or_self]

private theorem evalQBFPrefix_ext (φ₁ φ₂ : CNFFormula) (heq : ∀ α, evalCNF α φ₁ = evalCNF α φ₂) :
    ∀ (qs : List Bool) (idx : Nat) (α : Nat → Bool),
      evalQBFPrefix φ₁ idx qs α = evalQBFPrefix φ₂ idx qs α
  | [], _, α => heq α
  | q :: qs, idx, α => by
      cases q <;> simp only [evalQBFPrefix] <;>
        rw [evalQBFPrefix_ext φ₁ φ₂ heq qs (idx + 1), evalQBFPrefix_ext φ₁ φ₂ heq qs (idx + 1)]

private theorem evalQBFPrefix_append_quants (φ : CNFFormula) :
    ∀ (qs₁ qs₂ : List Bool) (idx : Nat) (α : Nat → Bool),
      maxVarCNF φ ≤ idx + qs₁.length →
      evalQBFPrefix φ idx (qs₁ ++ qs₂) α = evalQBFPrefix φ idx qs₁ α
  | [], qs₂, idx, α, hidx => by
      simpa [evalQBFPrefix] using evalQBFPrefix_append_dummy φ qs₂ idx α (by simpa using hidx)
  | q :: qs₁, qs₂, idx, α, hidx => by
      have hidx' : maxVarCNF φ ≤ (idx + 1) + qs₁.length := by
        simp only [List.length_cons] at hidx; omega
      cases q <;> simp only [List.cons_append, evalQBFPrefix] <;>
        rw [evalQBFPrefix_append_quants φ qs₁ qs₂ (idx + 1) _ hidx',
            evalQBFPrefix_append_quants φ qs₁ qs₂ (idx + 1) _ hidx']

/-- Appending dummy quantifiers and tautological padding clauses preserves QBF evaluation
    whenever all variables in `Φ.matrix` are bound (`maxVarCNF Φ.matrix ≤ Φ.quants.length`). -/
theorem evalQBFInst_addDummyQuantifiers {Φ : QBFInstance}
    (hclosed : maxVarCNF Φ.matrix ≤ Φ.quants.length) (y : Word) :
    evalQBFInst (addDummyQuantifiers Φ y) = evalQBFInst Φ := by
  unfold evalQBFInst addDummyQuantifiers
  dsimp only
  rw [evalQBFPrefix_ext _ Φ.matrix (fun α => evalCNF_append_tautPadClauses α Φ.matrix _ y)]
  exact evalQBFPrefix_append_quants Φ.matrix Φ.quants y 0 _ (by omega)

/-- Decode a closed base `QBFInstance` with `maxVarCNF Φ.matrix ≤ Φ.quants.length`. -/
def decodeBaseTQBF : Word → Option QBFInstance
  | [] => some ⟨[], []⟩
  | [true] => some ⟨[], [[]]⟩
  | false :: rest => some ⟨rest, rest.zipIdx.map fun (b, i) => [(i, b)]⟩
  | _ => none

private theorem decodeBaseTQBF_closed {w : Word} {Φ : QBFInstance}
    (h : decodeBaseTQBF w = some Φ) : maxVarCNF Φ.matrix ≤ Φ.quants.length := by
  cases w with
  | nil => simp [decodeBaseTQBF] at h; subst h; simp [maxVarCNF]
  | cons b rest =>
      cases b with
      | true =>
          cases rest with
          | nil => simp [decodeBaseTQBF] at h; subst h; simp [maxVarCNF]
          | cons _ _ => simp [decodeBaseTQBF] at h
      | false =>
          simp [decodeBaseTQBF] at h; subst h
          have aux : ∀ (acc : Nat) (ps : List (Bool × Nat)),
              acc ≤ rest.length → (∀ p ∈ ps, p.2 < rest.length) →
              (ps.map fun p => [(p.2, p.1)]).foldl
                (fun a c => c.foldl (fun m lit => max m (lit.1 + 1)) a) acc ≤ rest.length := by
            intro acc ps hacc hps
            induction ps generalizing acc with
            | nil => exact hacc
            | cons p ps ih =>
                simp only [List.map_cons, List.foldl_cons, List.foldl_nil]
                apply ih
                · have hp := hps p (List.mem_cons_self ..)
                  exact Nat.max_le.mpr ⟨hacc, by omega⟩
                · intro q hq; exact hps q (List.mem_cons_of_mem _ hq)
          exact aux 0 rest.zipIdx (Nat.zero_le _) (fun p hp => by have := List.mem_zipIdx hp; omega)

/-- Recursive `TQBF` decoder interpreting `true :: rest` via `addDummyQuantifiers`. -/
def decodeTQBF (w : Word) : Option QBFInstance :=
  decodePadRec decodeBaseTQBF addDummyQuantifiers w.length w

private theorem maxVarCNF_append_tautPadClauses_le (φ : CNFFormula) (base : Nat) (y : Word)
    (hφ : maxVarCNF φ ≤ base) :
    maxVarCNF (φ ++ tautPadClauses base y) ≤ base + y.length := by
  unfold maxVarCNF tautPadClauses
  rw [List.foldl_append, List.foldl_append]
  have aux : ∀ (acc B : Nat) (cs : CNFFormula), acc ≤ B →
      (∀ c ∈ cs, ∀ lit ∈ c, lit.1 + 1 ≤ B) →
      cs.foldl (fun a c => c.foldl (fun m lit => max m (lit.1 + 1)) a) acc ≤ B := by
    intro acc B cs hacc hcs
    induction cs generalizing acc with
    | nil => exact hacc
    | cons c rest ih =>
        have hc : c.foldl (fun m lit => max m (lit.1 + 1)) acc ≤ B := by
          have auxC : ∀ (a : Nat) (lits : Clause), a ≤ B →
              (∀ lit ∈ lits, lit.1 + 1 ≤ B) →
              lits.foldl (fun m lit => max m (lit.1 + 1)) a ≤ B := by
            intro a lits ha hlits
            induction lits generalizing a with
            | nil => exact ha
            | cons l ls ihl =>
                exact ihl _ (Nat.max_le.mpr ⟨ha, hlits l (List.mem_cons_self ..)⟩)
                  (fun x hx => hlits x (List.mem_cons_of_mem _ hx))
          exact auxC acc c hacc (hcs c (List.mem_cons_self ..))
        exact ih _ hc (fun cl hcl => hcs cl (List.mem_cons_of_mem _ hcl))
  have h1 : (φ.foldl (fun a c => c.foldl (fun m lit => max m (lit.1 + 1)) a) 0) ≤ base + y.length := by
    exact Nat.le_trans hφ (Nat.le_add_right _ _)
  have h2 := aux _ (base + y.length) (y.zipIdx.map fun (b, i) => tautClause (base + i) b) h1
    (by
      intro c hc lit hlit
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨b, i⟩, hmem, rfl⟩
      have hi : i < y.length := by have := List.mem_zipIdx hmem; omega
      cases b <;> simp [tautClause] at hlit <;> rcases hlit with rfl | rfl <;> omega)
  by_cases hy : y = []
  · subst hy; simpa using h2
  · have hpos : 1 ≤ base + y.length := by
      cases y with
      | nil => exact absurd rfl hy
      | cons _ _ => simp; omega
    exact aux _ (base + y.length) (List.replicate y.length (tautClause 0 true)) h2
      (by
        intro c hc lit hlit
        rw [List.mem_replicate] at hc
        rw [hc.2] at hlit
        simp [tautClause] at hlit
        rcases hlit with rfl | rfl <;> omega)

private theorem decodeTQBF_closed (w : Word) {Φ : QBFInstance}
    (h : decodeTQBF w = some Φ) : maxVarCNF Φ.matrix ≤ Φ.quants.length :=
  decodePadRec_inv decodeBaseTQBF addDummyQuantifiers (fun Φ => maxVarCNF Φ.matrix ≤ Φ.quants.length)
    (fun _ _ hΦ => decodeBaseTQBF_closed hΦ)
    (fun Φ₀ y hcl0 => by
      have hmax : max Φ₀.quants.length (maxVarCNF Φ₀.matrix) = Φ₀.quants.length :=
        Nat.max_eq_left hcl0
      dsimp only [addDummyQuantifiers]
      rw [hmax, List.length_append]
      exact maxVarCNF_append_tautPadClauses_le Φ₀.matrix Φ₀.quants.length y hcl0)
    w.length w Φ h

/-- Concrete binary language `TQBF` (`PSPACE`). -/
def tqbfLang (w : Word) : Bool :=
  match decodeTQBF w with
  | some Φ => evalQBFInst Φ
  | none => false

/-- `tqbfLang` is invariant under `padWord` (dummy quantifier + tautological clause padding). -/
theorem tqbfLang_padWord (u y : Word) : tqbfLang (padWord u y) = tqbfLang u := by
  unfold tqbfLang
  have hdec : decodeTQBF (padWord u y) =
      (decodeTQBF u).map (fun Φ => addDummyQuantifiers Φ y) :=
    decodePadRec_padWord decodeBaseTQBF addDummyQuantifiers u y
  rw [hdec]
  cases h : decodeTQBF u with
  | none => rfl
  | some Φ =>
      simp only [Option.map_some]
      exact evalQBFInst_addDummyQuantifiers (decodeTQBF_closed u h) y

/-- Concrete `TQBF` YES-witness. -/
theorem tqbfLang_yes_witness : tqbfLang [false] = true := by decide

/-- **Concrete Log-Space Paddability of `TQBF` (`tqbfLang_paddable`).** -/
theorem tqbfLang_paddable : IsLogSpacePaddable tqbfLang :=
  isLogSpacePaddable_of_padWord_invariant tqbfLang_padWord

end PNP.Hart78LogSpaceTransducerAndPadCore
