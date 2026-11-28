import PNP.OracleTrigger
import Mathlib.Data.Finset.Max

/-!
# A bounded, finite-language diagonal core

`run e n` denotes the bounded run of program `e` on its channel input `(e,n)`.
`none` means failure to halt within the supplied clock. No interpreter,
exponential clock, or arithmetization is assumed to have been constructed.
Membership below uses only bounded search. Its finite support is a theorem,
not an additional assumption. The finite support list itself is classical.
-/
namespace PNP.FiniteDiagonal
open PNP.OracleTrigger

/-- Family of clocked run outcomes indexed by program `e` and input length `n` (`none` denotes timeout). -/
abbrev Runs := Nat → Nat → Option Bool

/-- Checks whether program `e` halts within its clock at length `n ≥ p`. -/
def fastTest (run : Runs) (p e n : Nat) : Bool :=
  decide (p ≤ n) && (run e n).isSome

/-- Bounded-search diagonal predicate on channel pairs `(e, n)`: accepts iff `e < p` and `n` is the first halting length `≥ p` where `run e n = some false`. -/
def member (run : Runs) (p : Nat) (input : Nat × Nat) : Bool :=
  decide (input.1 < p) &&
    match firstTrigger (fastTest run p input.1) input.2 with
    | none => false
    | some m => decide (m = input.2) && decide (run input.1 input.2 = some false)

/-- `fastTest run p e n = true` iff `p ≤ n` and `run e n` halts (`isSome`). -/
@[simp] theorem fastTest_true (run : Runs) (p e n : Nat) :
    fastTest run p e n = true ↔ p ≤ n ∧ (run e n).isSome = true := by
  simp [fastTest]

/-- Exact characterization of `member run p (e, n)`: `e < p`, `p ≤ n`, `run e n = some false`, and `run e m = none` for all `p ≤ m < n`. -/
theorem member_spec (run : Runs) (p e n : Nat) :
    member run p (e,n) = true ↔ e < p ∧ p ≤ n ∧ run e n = some false ∧
      ∀ m, p ≤ m → m < n → run e m = none := by
  simp only [member, Bool.and_eq_true, decide_eq_true_eq]
  cases hs : firstTrigger (fastTest run p e) n with
  | none =>
    constructor
    · simp
    · rintro ⟨_, hpn, hr, _⟩
      have hf := (firstTrigger_none_iff _ _).mp hs n (Nat.le_refl _)
      simp [fastTest, hpn, hr] at hf
  | some m =>
    obtain ⟨hmn, hm, hbefore⟩ := firstTrigger_some_spec _ _ _ hs
    have hspec := (fastTest_true run p e m).mp hm
    constructor
    · rintro ⟨he, h⟩
      have hx : m = n ∧ run e n = some false := by simpa using h
      have heq := hx.1
      subst m
      refine ⟨he, hspec.1, hx.2, ?_⟩
      intro k hpk hkn
      have hk := hbefore k hkn
      cases hr : run e k <;> simp_all [fastTest]
    · rintro ⟨he, hpn, hr, hn⟩
      have hmn' : m = n := by
        by_contra hne
        have hmnone := hn m hspec.1 (by omega)
        simp [hmnone] at hspec
      simp [he, hmn', hr]

/-- Each program channel `e` contributes at most one accepted length `n` to `member run p`. -/
theorem at_most_one_per_channel (run : Runs) (p e n m : Nat)
    (hn : member run p (e,n) = true) (hm : member run p (e,m) = true) : n = m := by
  obtain ⟨_, hpn, hrn, hbn⟩ := (member_spec run p e n).mp hn
  obtain ⟨_, hpm, hrm, hbm⟩ := (member_spec run p e m).mp hm
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hbm n hpn hlt
    simp_all
  · have := hbn m hpm hgt
    simp_all

/-- No pair `(e, n)` with `n < p` is accepted by `member run p`. -/
theorem prefix_empty (run : Runs) (p e n : Nat) (hn : n < p) :
    member run p (e,n) = false := by
  cases h : member run p (e,n) with
  | false => rfl
  | true => have := ((member_spec run p e n).mp h).2.1; omega

/-- Each channel contributes at most one natural number. This is used only to
prove finiteness; executable membership continues to use bounded search. -/
noncomputable def selected (run : Runs) (p e : Nat) : Option Nat := by
  classical
  exact if h : ∃ n, member run p (e,n) = true then some (Nat.find h) else none

/-- The classically chosen witness `selected run p e` equals `some n` iff `member run p (e, n) = true`. -/
theorem selected_spec (run : Runs) (p e n : Nat) :
    selected run p e = some n ↔ member run p (e,n) = true := by
  classical
  unfold selected
  split
  next h =>
    constructor
    · intro heq
      have hn : Nat.find h = n := Option.some.inj heq
      simpa [← hn] using Nat.find_spec h
    · intro hn
      have heq := at_most_one_per_channel run p e (Nat.find h) n (Nat.find_spec h) hn
      simp [heq]
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun hn => h ⟨n, hn⟩

/-- Classical finite support list enumerating every accepted pair `(e, n)` of `member run p` across channels `e < p`. -/
noncomputable def support (run : Runs) (p : Nat) : List (Nat × Nat) :=
  (List.range p).filterMap (fun e => (selected run p e).map (e, ·))

/-- `(e, n)` belongs to `support run p` iff `member run p (e, n) = true`. -/
theorem support_spec (run : Runs) (p e n : Nat) :
    (e,n) ∈ support run p ↔ member run p (e,n) = true := by
  classical
  simp only [support, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hs⟩
    cases hsel : selected run p k with
    | none => simp [hsel] at hs
    | some m =>
      have heq : k = e ∧ m = n := by simpa [hsel] using hs
      rcases heq with ⟨rfl, rfl⟩
      exact (selected_spec run p k m).mp hsel
  · intro hn
    have he := ((member_spec run p e n).mp hn).1
    exact ⟨e, List.mem_range.mpr he, by simp [(selected_spec run p e n).mpr hn]⟩

/-- Because each channel `e < p` has at most one witness, `(support run p).length ≤ p`. -/
theorem support_length_le (run : Runs) (p : Nat) :
    (support run p).length ≤ p := by
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- There exists a finite length cutoff `N` beyond which `member run p (e, n) = false` for all `e` and `n ≥ N`. -/
theorem finite_cutoff (run : Runs) (p : Nat) :
    ∃ N, ∀ e n, N ≤ n → member run p (e,n) = false := by
  classical
  let lengths := (support run p).map Prod.snd
  refine ⟨lengths.foldr Nat.max 0 + 1, ?_⟩
  intro e n hn
  cases hmem : member run p (e,n) with
  | false => rfl
  | true =>
    have hpair := (support_spec run p e n).mpr hmem
    have hlength : n ∈ lengths := List.mem_map.mpr ⟨(e,n), hpair, rfl⟩
    have hle : ∀ xs : List Nat, ∀ k ∈ xs, k ≤ xs.foldr Nat.max 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · simp
        · exact (ih k hk).trans (Nat.le_max_right _ _)
    have := hle lengths n hlength
    omega

/-- At its first sufficiently late fast run, every selected program gives the
wrong Boolean answer. The premise concerns halting, not correctness. -/
theorem defeats_fast_channel (run : Runs) (p e : Nat) (he : e < p)
    (hfast : ∃ n, p ≤ n ∧ (run e n).isSome = true) :
    ∃ n b, p ≤ n ∧ run e n = some b ∧ member run p (e,n) ≠ b := by
  obtain ⟨N, hN, hrN⟩ := hfast
  have hfound : firstTrigger (fastTest run p e) N ≠ none := by
    intro hnone
    have := (firstTrigger_none_iff _ _).mp hnone N (Nat.le_refl _)
    simp [fastTest, hN, hrN] at this
  cases hs : firstTrigger (fastTest run p e) N with
  | none => exact False.elim (hfound hs)
  | some n =>
    obtain ⟨hnN, hn, hbefore⟩ := firstTrigger_some_spec _ _ _ hs
    obtain ⟨hpn, hrn⟩ := (fastTest_true run p e n).mp hn
    have hsn := firstTrigger_eq_some (fastTest run p e) n n (Nat.le_refl _) hn hbefore
    cases hr : run e n with
    | none => simp [hr] at hrn
    | some b =>
      refine ⟨n, b, hpn, hr, ?_⟩
      cases b <;> simp [member, he, hsn, hr]

/-- A concrete binary word for a channel input: `1^e 0^(n+1)`. -/
def encode (input : Nat × Nat) : List Bool :=
  List.replicate input.1 true ++ List.replicate (input.2 + 1) false

/-- Decodes a unary-channel-and-length word (`1^e 0 0^n`) back into `(e, n)`, returning `none` on malformed words. -/
def decode : List Bool → Option (Nat × Nat)
  | [] => none
  | true :: xs => (decode xs).map (fun x => (x.1 + 1, x.2))
  | false :: xs => if xs.all (! ·) then some (0, xs.length) else none

/-- `decode` is a left inverse to `encode`. -/
@[simp] theorem decode_encode (e n : Nat) : decode (encode (e,n)) = some (e,n) := by
  induction e with
  | zero => simp [encode, decode, List.replicate_succ]
  | succ e ih =>
      have hh := congrArg (Option.map (fun x : Nat × Nat => (x.1 + 1, x.2))) ih
      simpa only [encode, List.replicate_succ, List.cons_append, decode,
        Option.map_some] using hh

/-- Any bitstring whose entries are all `false` equals `List.replicate xs.length false`. -/
theorem all_false_replicate (xs : List Bool) (h : xs.all (! ·) = true) :
    xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a
    · simp only [List.all_cons, Bool.not_false, Bool.true_and] at h
      simpa only [List.length_cons, List.replicate_succ] using
        congrArg (List.cons false) (ih h)
    · simp at h

/-- `encode` is a right inverse to `decode` on valid encoded words. -/
theorem encode_decode (xs : List Bool) (e n : Nat) (h : decode xs = some (e,n)) :
    encode (e,n) = xs := by
  induction xs generalizing e n with
  | nil => simp [decode] at h
  | cons a xs ih =>
    cases a with
    | false =>
      simp only [decode] at h
      split at h
      next hall =>
        have heq : e = 0 ∧ n = xs.length := by simpa [eq_comm] using h
        rcases heq with ⟨rfl, rfl⟩
        simp [encode, List.replicate_succ, ← all_false_replicate xs hall]
      next => simp at h
    | true =>
      simp only [decode] at h
      cases hd : decode xs with
      | none => simp [hd] at h
      | some q =>
        have heq : q.1 + 1 = e ∧ q.2 = n := by simpa [hd] using h
        rcases heq with ⟨rfl, rfl⟩
        have hx := ih q.1 q.2 hd
        simpa [encode, List.replicate_succ] using congrArg (List.cons true) hx

/-- Bitstring language lifting `member run p` through `decode` (rejecting malformed words). -/
def language (run : Runs) (p : Nat) (xs : List Bool) : Bool :=
  match decode xs with
  | none => false
  | some q => member run p q

/-- On encoded channel pairs `encode (e, n)`, `language run p` agrees with `member run p (e, n)`. -/
@[simp] theorem language_encode (run : Runs) (p e n : Nat) :
    language run p (encode (e,n)) = member run p (e,n) := by
  simp [language]

/-- Every bitstring shorter than `p` is rejected by `language run p`. -/
theorem language_prefix_empty (run : Runs) (p : Nat) (xs : List Bool)
    (hshort : xs.length < p) : language run p xs = false := by
  unfold language
  cases hd : decode xs with
  | none => rfl
  | some q =>
    have hx := encode_decode xs q.1 q.2 hd
    have hlen : q.1 + (q.2 + 1) < p := by simpa [← hx, encode] using hshort
    exact prefix_empty run p q.1 q.2 (by omega)

/-- `language run p xs = true` iff `xs` appears in the encoded finite support `(support run p).map encode`. -/
theorem language_support (run : Runs) (p : Nat) (xs : List Bool) :
    language run p xs = true ↔ xs ∈ (support run p).map encode := by
  constructor
  · intro h
    unfold language at h
    cases hd : decode xs with
    | none => simp [hd] at h
    | some q =>
      have hm : member run p q = true := by simpa [hd] using h
      exact List.mem_map.mpr ⟨q, (support_spec run p q.1 q.2).mpr hm,
        encode_decode xs q.1 q.2 hd⟩
  · intro h
    obtain ⟨⟨e,n⟩, hm, rfl⟩ := List.mem_map.mp h
    simpa using (support_spec run p e n).mp hm

end PNP.FiniteDiagonal
