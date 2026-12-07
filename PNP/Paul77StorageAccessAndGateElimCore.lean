/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Paul77FullBasisCircuitCore

/-!
# Paul (1977) Indirect Storage-Access Family & `2.5m - O(1)` Full-Basis Gate Elimination

Second module of the four-module formalization of Wolfgang J. Paul (1977),
*"A `2.5n`-Lower Bound on the Combinational Complexity of Boolean Functions"*,
*SIAM Journal on Computing* **6**(3):427–443, `doi:10.1137/0206030`.

This module defines Paul's explicit indirect storage-access Boolean function family
`paulFn k` on `2^k` data bits and `3k + 2` address/control bits, establishes its
universal substitution-closed inductive property `HasPaulProps`, proves the multiplicative
complexity pillar, and builds the gate-elimination and split-path primitives used by
`PNP.Paul77CircuitLBAndSharpnessTheorem` to derive the `2.5n - O(log n)` full-basis (`B_2`)
circuit lower bound:

1. **Explicit Function Family & Universal Substitution Closure (`Section 1`):**
   - `paulFn k` maps `(x : {0,1}^{2^k}, a, b, c : {0,1}^k, q₁, q₂ : {0,1})` to `x_a`,
     `x_a ⊕ x_b`, `x_a ∧ x_b`, or `(x_a ∧ x_b) ⊕ x_c`.
   - `HasPaulProps N S f` captures the exact projections, pairwise conjunctions, and
     pairwise parities realizable on active data variables `S` via auxiliary settings.
   - `hasPaulProps_substAny`: substituting ANY `x_i` (`i ∈ S`) by ANY Boolean function
     `h(z)` leaves `HasPaulProps N (S.erase i)` intact verbatim, with zero index shifting.

2. **Multiplicative Complexity Pillar (`Section 2`):**
   - `paulProps_activeAndGateCount_ge`: every `WellFormed` `B_2` circuit computing a
     function with `HasPaulProps C.varCount S` contains at least `S.length - 1` active
     `AND`-type gates (`activeAndGateCount C S + 1 ≥ S.length`), proved by `XOR`-chain
     substitution at the topologically first active `AND`-type gate.

3. **Gate-Elimination Reassociation & First-Split Path Primitives (`Section 3`):**
   - Reference-gate lists (`wireRefGates`), triangle contractions (`contractTriangle`),
     and `XOR` push-up reassociations (`bubbleXorPush` / `bubbleXorPush_spec`).
   - First-split path extraction (`firstSplitPath`) and path-separation lemmas
     (`path_separates`, `path_separates_pair`) feeding Pillar 2 and the main `2.5|S| - 5`
     induction in `PNP.Paul77CircuitLBAndSharpnessTheorem`.
-/

namespace PNP.Paul77

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Explicit Storage-Access Family `paulFn` & Universal Substitution Invariant -/

/-- Decode `len` bits of word `z` starting at offset `off` in LSB-first binary order. -/
def bitsToNat (z : Word) (off : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => (if OracleCircuit.lookup z off then 1 else 0) + 2 * bitsToNat z (off + 1) len

/-- `bitsToNat z off len` is strictly less than `2 ^ len`. -/
theorem bitsToNat_lt (z : Word) (off len : Nat) : bitsToNat z off len < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [bitsToNat]
  | succ len ih =>
      simp only [bitsToNat, Nat.pow_succ]
      have h := ih (off + 1)
      split_ifs <;> omega

/-- Extract the `j`-th bit of natural number `v` (`(v / 2^j) % 2 == 1`). -/
def natBit (v j : Nat) : Bool :=
  (v / 2 ^ j) % 2 == 1

/-- Reading `bitsToNat` on a word whose slice `[off, off + len)` encodes `v < 2^len`
via `natBit v` recovers `v` exactly. -/
theorem bitsToNat_eq_of_natBit (z : Word) (off len v : Nat) (hv : v < 2 ^ len)
    (hbits : ∀ j < len, OracleCircuit.lookup z (off + j) = natBit v j) :
    bitsToNat z off len = v := by
  induction len generalizing off v with
  | zero =>
      simp only [Nat.pow_zero] at hv
      simp only [bitsToNat]; omega
  | succ len ih =>
      simp only [bitsToNat]
      have h0 := hbits 0 (Nat.zero_lt_succ len)
      simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
      have hv2 : v / 2 < 2 ^ len := by rw [Nat.pow_succ] at hv; omega
      have hrec : bitsToNat z (off + 1) len = v / 2 := by
        refine ih (off + 1) (v / 2) hv2 fun j hj => ?_
        have h1 := hbits (j + 1) (Nat.succ_lt_succ hj)
        have hadd : off + (j + 1) = off + 1 + j := by omega
        rw [hadd] at h1; rw [h1]; dsimp only [natBit]
        have hdiv : v / 2 ^ (j + 1) = (v / 2) / 2 ^ j := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hdiv]
      rw [hrec, h0]
      have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- Total input length `n = 2^k + 3k + 2` of Paul's storage-access function `paulFn k`. -/
def paulInputLen (k : Nat) : Nat :=
  2 ^ k + 3 * k + 2

/-- Paul (1977)'s explicit indirect storage-access Boolean function on `2^k + 3k + 2` bits:
data `x_0, …, x_{2^k - 1}`, three `k`-bit addresses `a, b, c`, and two control bits `q₁, q₂`. -/
def paulFn (k : Nat) (z : Word) : Bool :=
  let m := 2 ^ k
  let a := bitsToNat z m k
  let b := bitsToNat z (m + k) k
  let c := bitsToNat z (m + 2 * k) k
  let q1 := OracleCircuit.lookup z (m + 3 * k)
  let q2 := OracleCircuit.lookup z (m + 3 * k + 1)
  let xa := OracleCircuit.lookup z a
  let xb := OracleCircuit.lookup z b
  let xc := OracleCircuit.lookup z c
  match q1, q2 with
  | false, false => xa
  | false, true  => xor xa xb
  | true,  false => xa && xb
  | true,  true  => xor (xa && xb) xc

/-- Universal substitution-closed inductive property `HasPaulProps N S f` over active data
indices `S` (distinct indices `< N`): auxiliary settings outside `S` realize every single
projection `x_a`, every conjunction `x_a && x_b`, and every parity `x_a ^^ x_b` on `S`. -/
def HasPaulProps (N : Nat) (S : List Nat) (f : Word → Bool) : Prop :=
  S.Nodup ∧ (∀ i ∈ S, i < N) ∧
  (∀ a ∈ S, ∃ y : Nat → Bool, ∀ z : Word, z.length = N →
    (∀ t < N, t ∉ S → OracleCircuit.lookup z t = y t) →
    f z = OracleCircuit.lookup z a) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ y : Nat → Bool, ∀ z : Word, z.length = N →
    (∀ t < N, t ∉ S → OracleCircuit.lookup z t = y t) →
    f z = (OracleCircuit.lookup z a && OracleCircuit.lookup z b)) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ y : Nat → Bool, ∀ z : Word, z.length = N →
    (∀ t < N, t ∉ S → OracleCircuit.lookup z t = y t) →
    f z = xor (OracleCircuit.lookup z a) (OracleCircuit.lookup z b))

/-- Helper: auxiliary assignment encoding addresses `(a, b, c)` and control bits `(q1, q2)`
for `paulFn k`. -/
def paulAuxAssign (k a b c : Nat) (q1 q2 : Bool) (t : Nat) : Bool :=
  let m := 2 ^ k
  if m ≤ t ∧ t < m + k then natBit a (t - m)
  else if m + k ≤ t ∧ t < m + 2 * k then natBit b (t - (m + k))
  else if m + 2 * k ≤ t ∧ t < m + 3 * k then natBit c (t - (m + 2 * k))
  else if t = m + 3 * k then q1
  else if t = m + 3 * k + 1 then q2
  else false

/-- `paulFn k` satisfies `HasPaulProps (paulInputLen k) (List.range (2 ^ k))`. -/
theorem paulFn_hasPaulProps (k : Nat) :
    HasPaulProps (paulInputLen k) (List.range (2 ^ k)) (paulFn k) := by
  have hmem : ∀ t, t ∈ List.range (2 ^ k) ↔ t < 2 ^ k := fun _ => List.mem_range
  have heval_aux : ∀ (a b c : Nat) (q1 q2 : Bool),
      a < 2 ^ k → b < 2 ^ k → c < 2 ^ k →
      ∀ z : Word, z.length = paulInputLen k →
      (∀ t < paulInputLen k, t ∉ List.range (2 ^ k) →
        OracleCircuit.lookup z t = paulAuxAssign k a b c q1 q2 t) →
      bitsToNat z (2 ^ k) k = a ∧ bitsToNat z (2 ^ k + k) k = b ∧
      bitsToNat z (2 ^ k + 2 * k) k = c ∧
      OracleCircuit.lookup z (2 ^ k + 3 * k) = q1 ∧
      OracleCircuit.lookup z (2 ^ k + 3 * k + 1) = q2 := by
    intro a b c q1 q2 ha hb hc z _ hagree
    have hA : bitsToNat z (2 ^ k) k = a := by
      refine bitsToNat_eq_of_natBit z (2 ^ k) k a ha fun j hj => ?_
      rw [hagree (2 ^ k + j) (by dsimp only [paulInputLen]; omega) (by rw [hmem]; omega)]
      dsimp only [paulAuxAssign]
      have h1 : 2 ^ k ≤ 2 ^ k + j ∧ 2 ^ k + j < 2 ^ k + k := by omega
      simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hB : bitsToNat z (2 ^ k + k) k = b := by
      refine bitsToNat_eq_of_natBit z (2 ^ k + k) k b hb fun j hj => ?_
      rw [hagree (2 ^ k + k + j) (by dsimp only [paulInputLen]; omega) (by rw [hmem]; omega)]
      dsimp only [paulAuxAssign]
      have h1 : ¬ (2 ^ k ≤ 2 ^ k + k + j ∧ 2 ^ k + k + j < 2 ^ k + k) := by omega
      have h2 : 2 ^ k + k ≤ 2 ^ k + k + j ∧ 2 ^ k + k + j < 2 ^ k + 2 * k := by omega
      simp only [h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hC : bitsToNat z (2 ^ k + 2 * k) k = c := by
      refine bitsToNat_eq_of_natBit z (2 ^ k + 2 * k) k c hc fun j hj => ?_
      rw [hagree (2 ^ k + 2 * k + j) (by dsimp only [paulInputLen]; omega) (by rw [hmem]; omega)]
      dsimp only [paulAuxAssign]
      have h1 : ¬ (2 ^ k ≤ 2 ^ k + 2 * k + j ∧ 2 ^ k + 2 * k + j < 2 ^ k + k) := by omega
      have h2 : ¬ (2 ^ k + k ≤ 2 ^ k + 2 * k + j ∧ 2 ^ k + 2 * k + j < 2 ^ k + 2 * k) := by omega
      have h3 : 2 ^ k + 2 * k ≤ 2 ^ k + 2 * k + j ∧ 2 ^ k + 2 * k + j < 2 ^ k + 3 * k := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hq1 : OracleCircuit.lookup z (2 ^ k + 3 * k) = q1 := by
      rw [hagree (2 ^ k + 3 * k) (by dsimp only [paulInputLen]; omega) (by rw [hmem]; omega)]
      dsimp only [paulAuxAssign]
      have h1 : ¬ (2 ^ k ≤ 2 ^ k + 3 * k ∧ 2 ^ k + 3 * k < 2 ^ k + k) := by omega
      have h2 : ¬ (2 ^ k + k ≤ 2 ^ k + 3 * k ∧ 2 ^ k + 3 * k < 2 ^ k + 2 * k) := by omega
      have h3 : ¬ (2 ^ k + 2 * k ≤ 2 ^ k + 3 * k ∧ 2 ^ k + 3 * k < 2 ^ k + 3 * k) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    have hq2 : OracleCircuit.lookup z (2 ^ k + 3 * k + 1) = q2 := by
      rw [hagree (2 ^ k + 3 * k + 1) (by dsimp only [paulInputLen]; omega) (by rw [hmem]; omega)]
      dsimp only [paulAuxAssign]
      have h1 : ¬ (2 ^ k ≤ 2 ^ k + 3 * k + 1 ∧ 2 ^ k + 3 * k + 1 < 2 ^ k + k) := by omega
      have h2 : ¬ (2 ^ k + k ≤ 2 ^ k + 3 * k + 1 ∧ 2 ^ k + 3 * k + 1 < 2 ^ k + 2 * k) := by omega
      have h3 : ¬ (2 ^ k + 2 * k ≤ 2 ^ k + 3 * k + 1 ∧ 2 ^ k + 3 * k + 1 < 2 ^ k + 3 * k) := by omega
      have h4 : 2 ^ k + 3 * k + 1 ≠ 2 ^ k + 3 * k := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
    exact ⟨hA, hB, hC, hq1, hq2⟩
  refine ⟨List.nodup_range, fun i hi => by
      rw [hmem] at hi; dsimp only [paulInputLen]; omega, ?_, ?_, ?_⟩
  · intro a ha; rw [hmem] at ha
    refine ⟨paulAuxAssign k a 0 0 false false, fun z hz hagree => ?_⟩
    obtain ⟨hA, _, _, hq1, hq2⟩ := heval_aux a 0 0 false false ha (Nat.two_pow_pos k)
      (Nat.two_pow_pos k) z hz hagree
    dsimp only [paulFn]; rw [hA, hq1, hq2]
  · intro a ha b hb _; rw [hmem] at ha hb
    refine ⟨paulAuxAssign k a b 0 true false, fun z hz hagree => ?_⟩
    obtain ⟨hA, hB, _, hq1, hq2⟩ := heval_aux a b 0 true false ha hb (Nat.two_pow_pos k) z hz hagree
    dsimp only [paulFn]; rw [hA, hB, hq1, hq2]
  · intro a ha b hb _; rw [hmem] at ha hb
    refine ⟨paulAuxAssign k a b 0 false true, fun z hz hagree => ?_⟩
    obtain ⟨hA, hB, _, hq1, hq2⟩ := heval_aux a b 0 false true ha hb (Nat.two_pow_pos k) z hz hagree
    dsimp only [paulFn]; rw [hA, hB, hq1, hq2]

/-- Helper: in a duplicate-free list `S`, no element of `S.erase i` equals `i`. -/
theorem ne_of_mem_erase_nodup {S : List Nat} (hnd : S.Nodup) {i x : Nat}
    (hx : x ∈ S.erase i) : x ≠ i := by
  induction S with
  | nil => cases hx
  | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
      by_cases hai : a = i
      · subst hai
        simp only [List.erase_cons_head] at hx
        intro h; subst h; exact ha_not hx
      · have hne : (a == i) = false := beq_false_of_ne hai
        have htail : (a :: as).erase i = a :: as.erase i := by
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte]
        rw [htail] at hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hai
        · exact ih hnd_as hmem

/-- **Universal Substitution Closure:** replacing any active variable `x_i` (`i ∈ S`) by ANY
Boolean function `h : Word → Bool` leaves `HasPaulProps N (S.erase i)` intact verbatim. -/
theorem hasPaulProps_substAny {N : Nat} {S : List Nat} {f : Word → Bool}
    (hp : HasPaulProps N S f) {i : Nat} (hi : i ∈ S) (h : Word → Bool) :
    HasPaulProps N (S.erase i) (fun z => f (setBit z i (h z))) := by
  rcases hp with ⟨hnd, hlt, hproj, hand, hxor⟩
  have hsub : ∀ x ∈ S.erase i, x ∈ S ∧ x ≠ i := fun x hx =>
    ⟨List.mem_of_mem_erase hx, ne_of_mem_erase_nodup hnd hx⟩
  have hset_agree : ∀ (y : Nat → Bool) (z : Word), z.length = N →
      (∀ t < N, t ∉ S.erase i → OracleCircuit.lookup z t = y t) →
      ∀ t < N, t ∉ S → OracleCircuit.lookup (setBit z i (h z)) t = y t := by
    intro y z hz hagree t ht htS
    have hti : t ≠ i := fun heq => htS (heq ▸ hi)
    have htSe : t ∉ S.erase i := fun hm => htS (List.mem_of_mem_erase hm)
    rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun heq => absurd heq hti)]
    exact hagree t ht htSe
  refine ⟨hnd.erase i, fun x hx => hlt x (List.mem_of_mem_erase hx), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨haS, hai⟩ := hsub a ha
    obtain ⟨y, hy⟩ := hproj a haS
    refine ⟨y, fun z hz hagree => ?_⟩
    dsimp only
    rw [hy (setBit z i (h z)) (by simp [hz]) (hset_agree y z hz hagree),
      lookup_setBit (by have := hlt a haS; omega),
      ite_eq_right_iff.mpr (fun heq => absurd heq hai)]
  · intro a ha b hb hab
    obtain ⟨haS, hai⟩ := hsub a ha
    obtain ⟨hbS, hbi⟩ := hsub b hb
    obtain ⟨y, hy⟩ := hand a haS b hbS hab
    refine ⟨y, fun z hz hagree => ?_⟩
    dsimp only
    rw [hy (setBit z i (h z)) (by simp [hz]) (hset_agree y z hz hagree),
      lookup_setBit (by have := hlt a haS; omega),
      ite_eq_right_iff.mpr (fun heq => absurd heq hai),
      lookup_setBit (by have := hlt b hbS; omega),
      ite_eq_right_iff.mpr (fun heq => absurd heq hbi)]
  · intro a ha b hb hab
    obtain ⟨haS, hai⟩ := hsub a ha
    obtain ⟨hbS, hbi⟩ := hsub b hb
    obtain ⟨y, hy⟩ := hxor a haS b hbS hab
    refine ⟨y, fun z hz hagree => ?_⟩
    dsimp only
    rw [hy (setBit z i (h z)) (by simp [hz]) (hset_agree y z hz hagree),
      lookup_setBit (by have := hlt a haS; omega),
      ite_eq_right_iff.mpr (fun heq => absurd heq hai),
      lookup_setBit (by have := hlt b hbS; omega),
      ite_eq_right_iff.mpr (fun heq => absurd heq hbi)]

/-- Pointwise agreement on `N`-bit inputs transfers `HasPaulProps N S`. -/
theorem hasPaulProps_congr {N : Nat} {S : List Nat} {f g : Word → Bool}
    (hp : HasPaulProps N S f) (heq : ∀ z : Word, z.length = N → g z = f z) :
    HasPaulProps N S g := by
  rcases hp with ⟨hnd, hlt, hproj, hand, hxor⟩
  refine ⟨hnd, hlt, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨y, hy⟩ := hproj a ha
    exact ⟨y, fun z hz hagree => (heq z hz).trans (hy z hz hagree)⟩
  · intro a ha b hb hab; obtain ⟨y, hy⟩ := hand a ha b hb hab
    exact ⟨y, fun z hz hagree => (heq z hz).trans (hy z hz hagree)⟩
  · intro a ha b hb hab; obtain ⟨y, hy⟩ := hxor a ha b hb hab
    exact ⟨y, fun z hz hagree => (heq z hz).trans (hy z hz hagree)⟩

/-- `HasPaulProps` is preserved by `restrictVarKeep C i b` on `S.erase i`. -/
theorem hasPaulProps_restrictVarKeep {C : B2Circuit} (hwf : C.WellFormed)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    {i : Nat} (hi : i ∈ S) (b : Bool) :
    HasPaulProps C.varCount (S.erase i) (C.restrictVarKeep i b).eval := by
  refine hasPaulProps_congr (hasPaulProps_substAny hp hi (fun _ => b)) ?_
  intro z hz
  exact C.restrictVarKeep_eval hwf (hp.2.1 i hi) b hz

/-- `HasPaulProps` is preserved by `substVarByWireKeep C i w sgn` on `S.erase i`. -/
theorem hasPaulProps_substVarByWireKeep {C : B2Circuit} (hwf : C.WellFormed)
    {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    {i w : Nat} (hi : i ∈ S) (sgn : Bool) (hne : w ≠ i)
    (hw_lt : w < C.varCount + C.gates.length)
    (hprec : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → w < C.varCount + t) :
    HasPaulProps C.varCount (S.erase i) (substVarByWireKeep C i w sgn).eval := by
  refine hasPaulProps_congr
    (hasPaulProps_substAny hp hi (fun z => xor (evalWire C z w) sgn)) ?_
  intro z hz
  exact substVarByWireKeep_eval hwf sgn (hp.2.1 i hi) hne hw_lt hprec z hz

/-- Build an `N`-bit word from a total bit assignment `y : Nat → Bool`. -/
def mkWord (N : Nat) (y : Nat → Bool) : Word :=
  (List.range N).map y

/-- `mkWord N y` has exact length `N`. -/
theorem mkWord_length (N : Nat) (y : Nat → Bool) : (mkWord N y).length = N := by
  simp [mkWord]

/-- Lookup at `t < N` in `mkWord N y` returns `y t`. -/
theorem lookup_mkWord {N t : Nat} (y : Nat → Bool) (ht : t < N) :
    OracleCircuit.lookup (mkWord N y) t = y t := by
  simp only [mkWord, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some]

/-- Under `HasPaulProps N S f`, every `i ∈ S` is genuinely influential. -/
theorem hasPaulProps_influential {N : Nat} {S : List Nat} {f : Word → Bool}
    (hp : HasPaulProps N S f) {i : Nat} (hi : i ∈ S) :
    ∃ z : Word, z.length = N ∧ f (setBit z i false) ≠ f (setBit z i true) := by
  obtain ⟨y, hy⟩ := hp.2.2.1 i hi
  have hiN : i < N := hp.2.1 i hi
  refine ⟨mkWord N y, mkWord_length N y, ?_⟩
  have h0 : f (setBit (mkWord N y) i false) = false := by
    rw [hy (setBit (mkWord N y) i false) (by simp [mkWord_length]) (fun t ht htS => by
      have hti : t ≠ i := fun h => htS (h ▸ hi)
      rw [lookup_setBit (by rw [mkWord_length]; exact ht),
        ite_eq_right_iff.mpr (fun h => absurd h hti), lookup_mkWord y ht])]
    rw [lookup_setBit (by rw [mkWord_length]; exact hiN)]; simp
  have h1 : f (setBit (mkWord N y) i true) = true := by
    rw [hy (setBit (mkWord N y) i true) (by simp [mkWord_length]) (fun t ht htS => by
      have hti : t ≠ i := fun h => htS (h ▸ hi)
      rw [lookup_setBit (by rw [mkWord_length]; exact ht),
        ite_eq_right_iff.mpr (fun h => absurd h hti), lookup_mkWord y ht])]
    rw [lookup_setBit (by rw [mkWord_length]; exact hiN)]; simp
  rw [h0, h1]; decide

/-- Under `HasPaulProps C.varCount S C.eval` with `S ≠ []`, `C.out` cannot be a constant. -/
theorem hasPaulProps_out_ne_const {C : B2Circuit} {S : List Nat}
    (hp : HasPaulProps C.varCount S C.eval) (hne : S ≠ []) (b : Bool) :
    C.out ≠ .const b := by
  intro ho
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil S hne
  obtain ⟨z, _, hdiff⟩ := hasPaulProps_influential hp hi
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire, ho] at hdiff
  exact hdiff rfl

/-- Under `HasPaulProps C.varCount S C.eval` with `S.length ≥ 2`, `C.out` cannot be a direct
input wire `.wire i neg` for any `i < C.varCount`. -/
theorem hasPaulProps_out_ne_input {C : B2Circuit} {S : List Nat}
    (hp : HasPaulProps C.varCount S C.eval) (hge : 2 ≤ S.length)
    {i : Nat} (hi : i < C.varCount) (neg : Bool) :
    C.out ≠ .wire i neg := by
  intro ho
  have hex : ∃ a ∈ S, a ≠ i := by
    cases hS : S with
    | nil => rw [hS] at hge; simp at hge
    | cons x xs =>
        cases hxs : xs with
        | nil => rw [hS, hxs] at hge; simp at hge
        | cons y ys =>
            by_cases hxi : x = i
            · refine ⟨y, by simp, ?_⟩
              have hnd := hp.1; rw [hS, hxs, List.nodup_cons] at hnd
              intro hyi; subst hxi; exact hnd.1 (by simp [hyi])
            · exact ⟨x, by simp, hxi⟩
  obtain ⟨a, haS, hai⟩ := hex
  obtain ⟨z, hz, hdiff⟩ := hasPaulProps_influential hp haS
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire, ho] at hdiff
  dsimp only at hdiff
  rw [evalWire_input C _ hi, evalWire_input C _ hi,
    lookup_setBit (by omega), lookup_setBit (by omega),
    ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hai)),
    ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hai))] at hdiff
  exact hdiff rfl

/-- Every active variable `i ∈ S` must be read by at least one gate when `S.length ≥ 2`. -/
theorem hasPaulProps_gateRefCount_pos {C : B2Circuit} (hwf : C.WellFormed) {S : List Nat}
    (hp : HasPaulProps C.varCount S C.eval) (hge : 2 ≤ S.length) {i : Nat} (hi : i ∈ S) :
    0 < gateRefCount C i := by
  by_contra hle
  have hz : gateRefCount C i = 0 := by omega
  have hno_gate : ∀ g ∈ C.gates, g.lhs ≠ i ∧ g.rhs ≠ i := by
    intro g hg
    have hf : (C.gates.filter fun g => decide (g.lhs = i ∨ g.rhs = i)) = [] :=
      List.eq_nil_of_length_eq_zero hz
    by_contra hnot
    have hmem : g ∈ C.gates.filter fun g => decide (g.lhs = i ∨ g.rhs = i) := by
      refine List.mem_filter.mpr ⟨hg, decide_eq_true ?_⟩
      by_cases hl : g.lhs = i
      · exact Or.inl hl
      · by_cases hr : g.rhs = i
        · exact Or.inr hr
        · exact absurd ⟨hl, hr⟩ hnot
    rw [hf] at hmem; cases hmem
  have hno_out : ∀ neg, C.out ≠ .wire i neg :=
    fun neg => hasPaulProps_out_ne_input hp hge (hp.2.1 i hi) neg
  obtain ⟨z, hzlen, hdiff⟩ := hasPaulProps_influential hp hi
  have hall : ∀ w < C.varCount + C.gates.length, w ≠ i →
      evalWire C (setBit z i false) w = evalWire C (setBit z i true) w := by
    intro w; induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw hwi
        by_cases hwn : w < C.varCount
        · rw [evalWire_input C _ hwn, evalWire_input C _ hwn,
            lookup_setBit (by omega), lookup_setBit (by omega),
            ite_eq_right_iff.mpr (fun h => absurd h hwi),
            ite_eq_right_iff.mpr (fun h => absurd h hwi)]
        · set t := w - C.varCount
          have ht : t < C.gates.length := by omega
          have hw_eq : w = C.varCount + t := by omega
          rw [hw_eq, evalWire_gate hwf _ ht, evalWire_gate hwf _ ht]
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          have hng := hno_gate (C.gates[t]'ht) (List.getElem_mem ht)
          rw [ih _ (by omega) (by omega) hng.1, ih _ (by omega) (by omega) hng.2]
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire] at hdiff
  have hco := hwf.1
  cases ho : C.out with
  | const b => rw [ho] at hdiff; exact hdiff rfl
  | wire idx neg =>
      rw [ho] at hdiff hco
      have hidx : idx < C.varCount + C.gates.length := of_decide_eq_true hco
      have hne : idx ≠ i := fun h => hno_out neg (by rw [ho, h])
      dsimp only at hdiff
      rw [hall idx hidx hne] at hdiff; exact hdiff rfl

/-! ## Section 2: Pillar 1 — Multiplicative Complexity (`activeAndGateCount C S + 1 ≥ S.length`) -/

/-- Symmetric difference of two duplicate-free `Nat` lists. -/
def symDiffList (xs ys : List Nat) : List Nat :=
  (xs.filter fun a => decide (a ∉ ys)) ++ (ys.filter fun a => decide (a ∉ xs))

/-- `symDiffList` of two `Nodup` lists is `Nodup`. -/
theorem symDiffList_nodup {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) :
    (symDiffList xs ys).Nodup := by
  refine List.Nodup.append (hx.filter _) (hy.filter _) ?_
  intro a ha1 ha2
  exact of_decide_eq_true (List.mem_filter.mp ha2).2 (List.mem_filter.mp ha1).1

/-- Membership in `symDiffList` implies membership in `xs` or `ys`. -/
theorem mem_symDiffList_imp {xs ys : List Nat} {a : Nat} (ha : a ∈ symDiffList xs ys) :
    a ∈ xs ∨ a ∈ ys := by
  rcases List.mem_append.mp ha with h1 | h2
  · exact Or.inl (List.mem_filter.mp h1).1
  · exact Or.inr (List.mem_filter.mp h2).1

/-- `xorList` over `symDiffList xs ys` equals the `xor` of `xorList` over `xs` and `ys`. -/
theorem xorList_map_symDiff {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) (v : Nat → Bool) :
    xorList ((symDiffList xs ys).map v) = xor (xorList (xs.map v)) (xorList (ys.map v)) := by
  have hpart : ∀ (as : List Nat) (p : Nat → Bool),
      xorList (as.map v) = xor (xorList ((as.filter p).map v))
        (xorList ((as.filter fun x => !p x).map v)) := by
    intro as p; induction as with
    | nil => rfl
    | cons a as ih =>
        cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, List.map_cons, xorList]
        · rw [ih]; generalize xorList ((as.filter p).map v) = A
          generalize xorList ((as.filter fun x => !p x).map v) = B
          cases v a <;> cases A <;> cases B <;> decide
        · rw [ih, Bool.xor_assoc]
  have h1 := hpart xs (fun a => decide (a ∉ ys))
  have h2 := hpart ys (fun a => decide (a ∉ xs))
  have hcommon : (xs.filter fun a => !decide (a ∉ ys)).Perm
      (ys.filter fun a => !decide (a ∉ xs)) := by
    refine (List.perm_ext_iff_of_nodup (hx.filter _) (hy.filter _)).mpr fun a => ?_
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not]
    exact and_comm
  have hceq := xorList_perm (hcommon.map v)
  dsimp only [symDiffList]
  rw [List.map_append, xorList_append, h1, h2, hceq]
  generalize xorList ((xs.filter fun a => decide (a ∉ ys)).map v) = A
  generalize xorList ((ys.filter fun a => decide (a ∉ xs)).map v) = B
  generalize xorList ((ys.filter fun a => !decide (a ∉ xs)).map v) = K
  cases A <;> cases B <;> cases K <;> decide

/-- Affine representation over `S` + pure-`Y` wires `< C.varCount + p` for every wire before
the first active `AND`-type gate `bound ≤ C.gates.length`. -/
theorem affine_rep_before_first_and {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (S : List Nat) {p bound : Nat} (hb_le : bound ≤ C.gates.length)
    (hpyf_lt : ∀ j < C.gates.length, j < p → isActiveWire C S (C.varCount + j) = false)
    (hnoAnd : ∀ j (hj : j < C.gates.length), p ≤ j → j < bound → (C.gates[j]'hj).op.isAndType = false) :
    ∀ w < C.varCount + bound,
      ∃ (A W : List Nat) (c : Bool),
        A.Nodup ∧ (∀ a ∈ A, a ∈ S) ∧ (∀ u ∈ W, u < C.varCount + p ∧ isActiveWire C S u = false) ∧
        ∀ z : Word, z.length = C.varCount →
          evalWire C z w = xor (xorList (A.map (OracleCircuit.lookup z)))
            (xor (xorList (W.map (evalWire C z))) c) := by
  intro w; induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases hwn : w < C.varCount
      · by_cases hwS : w ∈ S
        · refine ⟨[w], [], false, List.nodup_singleton w,
            (fun a ha => by rw [List.mem_singleton.mp ha]; exact hwS),
            (fun _ hu => by cases hu), fun z _ => ?_⟩
          simp [evalWire_input C z hwn, xorList]
        · refine ⟨[], [w], false, List.nodup_nil, (fun _ ha => by cases ha), fun u hu => ?_, fun z _ => ?_⟩
          · rw [List.mem_singleton.mp hu]
            exact ⟨by omega, by rw [isActiveWire_input C S hwn]; simp [hwS]⟩
          · simp [xorList]
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        by_cases htp : t < p
        · refine ⟨[], [w], false, List.nodup_nil, (fun _ ha => by cases ha), fun u hu => ?_, fun z _ => ?_⟩
          · rw [List.mem_singleton.mp hu]
            exact ⟨by omega, by rw [hw_eq]; exact hpyf_lt t ht htp⟩
          · simp [xorList]
        · have hna := hnoAnd t ht (by omega) (by omega)
          have hnd := (hred t ht).1
          have hxor : (C.gates[t]'ht).op.isLinearXor = true := by
            rcases b2Op_four_way_partition (C.gates[t]'ht).op with
              ⟨hc, _, _, _⟩ | ⟨_, hu, _, _⟩ | ⟨_, _, hx, _⟩ | ⟨_, _, _, ha⟩
            · have : (C.gates[t]'ht).op.isDegenerate = true := by
                rcases hop : (C.gates[t]'ht).op with ⟨a, b, c, d⟩
                rw [hop] at hc; revert hc; cases a <;> cases b <;> cases c <;> cases d <;> decide
              rw [this] at hnd; cases hnd
            · have : (C.gates[t]'ht).op.isDegenerate = true := (Bool.and_eq_true _ _ |>.mp hu).1
              rw [this] at hnd; cases hnd
            · exact hx
            · rw [ha] at hna; cases hna
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          obtain ⟨A₁, W₁, c₁, hnd1, hA1, hW1, hev1⟩ := ih (C.gates[t]'ht).lhs (by omega) (by omega)
          obtain ⟨A₂, W₂, c₂, hnd2, hA2, hW2, hev2⟩ := ih (C.gates[t]'ht).rhs (by omega) (by omega)
          refine ⟨symDiffList A₁ A₂, W₁ ++ W₂, xor (xor c₁ c₂) (C.gates[t]'ht).op.f00,
            symDiffList_nodup hnd1 hnd2,
            fun a ha => (mem_symDiffList_imp ha).elim (hA1 a) (hA2 a),
            fun u hu => (List.mem_append.mp hu).elim (hW1 u) (hW2 u),
            fun z hz => ?_⟩
          rw [hw_eq, evalWire_gate hwf z ht, eval_of_isLinearXor hxor, hev1 z hz, hev2 z hz,
            xorList_map_symDiff hnd1 hnd2, List.map_append, xorList_append]
          generalize xorList (A₁.map (OracleCircuit.lookup z)) = a1
          generalize xorList (A₂.map (OracleCircuit.lookup z)) = a2
          generalize xorList (W₁.map (evalWire C z)) = w1
          generalize xorList (W₂.map (evalWire C z)) = w2
          cases a1 <;> cases a2 <;> cases w1 <;> cases w2 <;> cases c₁ <;> cases c₂ <;>
            cases (C.gates[t]'ht).op.f00 <;> decide

/-- Helper: substituting `x_{i₀}` by an affine expression over `W_all` (all `< C.varCount + p`
and `≠ i₀`) plus constant `c_tot` in a `PureYFirst` `Reduced` circuit forces wire `j₀`
to constant `d` and strictly decreases `activeAndGateCount` on `S.erase i₀`. -/
theorem killAndGateByAffineSubst {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (hvc2 : 2 ≤ C.varCount) {S : List Nat} (hp : HasPaulProps C.varCount S C.eval)
    {p j₀ : Nat} (hp_le : p ≤ C.gates.length) (hj₀ : j₀ < C.gates.length) (hpj : p ≤ j₀)
    (hpyf_ge : ∀ j < C.gates.length, p ≤ j → isActiveWire C S (C.varCount + j) = true)
    (hpyf_lt : ∀ j < C.gates.length, j < p → isActiveWire C S (C.varCount + j) = false)
    (hand_j0 : (C.gates[j₀]'hj₀).op.isAndType = true)
    {i₀ : Nat} (hi₀ : i₀ ∈ S) (W_all : List Nat) (c_tot d : Bool)
    (hW_lt : ∀ u ∈ W_all, u < C.varCount + p ∧ u ≠ i₀)
    (hforces : ∀ z : Word, z.length = C.varCount →
      evalWire C (setBit z i₀ (xor (xorList (W_all.map (evalWire C z))) c_tot)) (C.varCount + j₀) = d) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      HasPaulProps C'.varCount (S.erase i₀) C'.eval ∧
      activeAndGateCount C' (S.erase i₀) + 1 ≤ activeAndGateCount C S := by
  have hi₀N : i₀ < C.varCount := hp.2.1 i₀ hi₀
  have hsub : ∀ x ∈ S.erase i₀, x ∈ S := fun x hx => List.mem_of_mem_erase hx
  have hprec_all : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i₀ ∨ (C.gates[t]'ht).rhs = i₀) → p ≤ t := by
    intro t ht hreads; by_contra hlt
    have hfa := hpyf_lt t ht (by omega)
    rw [isActiveWire_gate_nonDegenerate hwf S ht (hred t ht).1] at hfa
    rcases hreads with hl | hr
    · rw [hl, isActiveWire_input C S hi₀N] at hfa; simp [hi₀] at hfa
    · rw [hr, isActiveWire_input C S hi₀N] at hfa; simp [hi₀] at hfa
  cases W_all with
  | nil =>
      set C₃ := C.restrictVarKeep i₀ c_tot
      have hwf3 : C₃.WellFormed := C.restrictVarKeep_wellFormed hwf i₀ c_tot hvc2
      have hlen3 : C₃.gates.length = C.gates.length := List.length_map _
      have hj₀3 : j₀ < C₃.gates.length := by omega
      have hp3 : HasPaulProps C₃.varCount (S.erase i₀) C₃.eval :=
        hasPaulProps_restrictVarKeep hwf hp hi₀ c_tot
      have hand3 : activeAndGateCount C₃ (S.erase i₀) ≤ activeAndGateCount C S :=
        restrictVarKeep_activeAndGateCount_le hwf hvc2 i₀ c_tot hsub
      by_cases hstill : isActiveWire C₃ (S.erase i₀) (C₃.varCount + j₀) = true ∧
          (C₃.gates[j₀]'hj₀3).op.isAndType = true
      · let gC : B2Gate := ⟨.constOp d, 0, 0⟩
        have hgC : gC.lhs < C₃.varCount + j₀ ∧ gC.rhs < C₃.varCount + j₀ := by
          change 0 < C.varCount + j₀ ∧ 0 < C.varCount + j₀; omega
        have heq_j0 : ∀ z : Word, z.length = C₃.varCount →
            gC.op.eval (evalWire C₃ z gC.lhs) (evalWire C₃ z gC.rhs) = evalWire C₃ z (C₃.varCount + j₀) := by
          intro z hz
          have hzC : z.length = C.varCount := hz
          dsimp only [gC]; rw [B2Op.eval_constOp]
          have hwire_eq : ∀ u < C.varCount + C.gates.length, u ≠ i₀ →
              evalWire C₃ z u = evalWire C (setBit z i₀ c_tot) u := by
            intro u; induction u using Nat.strongRecOn with
            | ind u ih =>
                intro hu hne
                by_cases hun : u < C.varCount
                · rw [evalWire_input C₃ z hun, evalWire_input C _ hun,
                    lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
                · set t := u - C.varCount
                  have ht : t < C.gates.length := by omega
                  have ht3 : t < C₃.gates.length := by omega
                  have hu_eq : u = C.varCount + t := by omega
                  have hvc3 : C₃.varCount = C.varCount := rfl
                  rw [hu_eq, ← hvc3, evalWire_gate hwf3 z ht3, hvc3, evalWire_gate hwf _ ht]
                  have hget : C₃.gates[t]'ht3 =
                      (let dummy := if i₀ = 0 then 1 else 0
                       let g := C.gates[t]'ht
                       if g.lhs = i₀ ∧ g.rhs = i₀ then ⟨.constOp (g.op.eval c_tot c_tot), dummy, dummy⟩
                       else if g.lhs = i₀ then ⟨g.op.fixLeft c_tot, dummy, g.rhs⟩
                       else if g.rhs = i₀ then ⟨g.op.fixRight c_tot, g.lhs, dummy⟩
                       else g) := List.getElem_map _
                  rw [hget]; dsimp only
                  set g := C.gates[t]'ht
                  have hwf_t : g.lhs < C.varCount + t ∧ g.rhs < C.varCount + t := hwf.2 ⟨t, ht⟩
                  have hi_val : evalWire C (setBit z i₀ c_tot) i₀ = c_tot := by
                    rw [evalWire_input C _ hi₀N, lookup_setBit (by omega)]; simp
                  by_cases hl : g.lhs = i₀ <;> by_cases hr : g.rhs = i₀ <;>
                    simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
                  · rw [B2Op.eval_constOp, hi_val]
                  · rw [B2Op.eval_fixLeft, hi_val, ih g.rhs (by omega) (by omega) hr]
                  · rw [B2Op.eval_fixRight, hi_val, ih g.lhs (by omega) (by omega) hl]
                  · rw [ih g.lhs (by omega) (by omega) hl, ih g.rhs (by omega) (by omega) hr]
          change d = evalWire C₃ z (C.varCount + j₀)
          rw [hwire_eq (C.varCount + j₀) (by omega) (by omega)]
          have hf := hforces z hz
          simp only [List.map_nil, xorList, Bool.false_xor] at hf
          exact hf.symm
        have hdrop_gC : gC.op.isAndType = false := by dsimp only [gC]; cases d <;> decide
        have hact_imp : ((!gC.op.dependsOnlyRight && isActiveWire C₃ (S.erase i₀) gC.lhs) ||
            (!gC.op.dependsOnlyLeft && isActiveWire C₃ (S.erase i₀) gC.rhs)) = true →
            isActiveWire C₃ (S.erase i₀) (C₃.varCount + j₀) = true := by
          intro h; dsimp only [gC] at h
          have : (B2Op.constOp d).dependsOnlyRight = true ∧ (B2Op.constOp d).dependsOnlyLeft = true := by
            cases d <;> decide
          simp [this.1, this.2] at h
        have hlt_and := replaceGateAt_activeAndGateCount_lt hwf3 (S.erase i₀) hj₀3 hstill.1 hstill.2
          hgC hact_imp (Or.inl hdrop_gC)
        exact ⟨replaceGateAt C₃ j₀ gC, rfl, replaceGateAt_wellFormed hwf3 hj₀3 hgC,
          hasPaulProps_congr hp3 (replaceGateAt_eval hwf3 hj₀3 hgC heq_j0), by omega⟩
      · have hdrop : activeAndGateCount C₃ (S.erase i₀) + 1 ≤ activeAndGateCount C S := by
          have himp := restrictVarKeep_isActiveWire_imp hwf hvc2 i₀ c_tot hsub
          let p' : Nat → Bool := fun t =>
            isActiveWire C₃ (S.erase i₀) (C₃.varCount + t) &&
              match C₃.gates[t]? with | some g => g.op.isAndType | none => false
          let p0 : Nat → Bool := fun t =>
            isActiveWire C S (C.varCount + t) &&
              match C.gates[t]? with | some g => g.op.isAndType | none => false
          have hp'_j0 : p' j₀ = false := by
            dsimp only [p']; rw [List.getElem?_eq_getElem hj₀3]; dsimp only
            cases ha : isActiveWire C₃ (S.erase i₀) (C₃.varCount + j₀)
            · rfl
            · cases hb : (C₃.gates[j₀]'hj₀3).op.isAndType
              · rfl
              · exact absurd ⟨ha, hb⟩ hstill
          have hp0_j0 : p0 j₀ = true := by
            dsimp only [p0]; rw [List.getElem?_eq_getElem hj₀, hpyf_ge j₀ hj₀ hpj]
            dsimp only; rw [hand_j0]; rfl
          dsimp only [activeAndGateCount]; rw [hlen3]
          refine filter_length_lt_of_imp_drop (List.range C.gates.length) p' p0 List.nodup_range
            (List.mem_range.mpr hj₀) hp'_j0 hp0_j0 fun t ht hpt => ?_
          have htC : t < C.gates.length := List.mem_range.mp ht
          have ht3 : t < C₃.gates.length := by omega
          dsimp only [p', p0] at hpt ⊢
          rcases Bool.and_eq_true_iff.mp hpt with ⟨ha', hg'⟩
          rw [List.getElem?_eq_getElem ht3] at hg'; dsimp only at hg'
          rw [List.getElem?_eq_getElem htC]; dsimp only
          have ha := himp (C.varCount + t) (by omega) ha'
          have hg : (C.gates[t]'htC).op.isAndType = true := by
            have hget : C₃.gates[t]'ht3 =
                (let dummy := if i₀ = 0 then 1 else 0
                 let g := C.gates[t]'htC
                 if g.lhs = i₀ ∧ g.rhs = i₀ then ⟨.constOp (g.op.eval c_tot c_tot), dummy, dummy⟩
                 else if g.lhs = i₀ then ⟨g.op.fixLeft c_tot, dummy, g.rhs⟩
                 else if g.rhs = i₀ then ⟨g.op.fixRight c_tot, g.lhs, dummy⟩
                 else g) := List.getElem_map _
            rw [hget] at hg'; dsimp only at hg'
            set g := C.gates[t]'htC
            by_cases hl : g.lhs = i₀ <;> by_cases hr : g.rhs = i₀ <;>
              simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hg'
            · cases g.op.eval c_tot c_tot <;> simp [B2Op.constOp, B2Op.isAndType, B2Op.isDegenerate,
                B2Op.dependsOnlyLeft] at hg'
            · rw [fixLeft_isAndType_false] at hg'; cases hg'
            · rw [fixRight_isAndType_false] at hg'; cases hg'
            · exact hg'
          rw [ha, hg]; rfl
        exact ⟨C₃, rfl, hwf3, hp3, hdrop⟩
  | cons w₀ ws =>
      let extra := xorChainGates (C.varCount + p) w₀ ws
      have hextra_len : extra.length = ws.length := xorChainGates_length _ _ _
      have hextra_wf : ∀ i (hi : i < extra.length),
          (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i :=
        xorChainGates_wf _ _ _ (hW_lt w₀ List.mem_cons_self).1
          (fun u hu => (hW_lt u (List.mem_cons_of_mem w₀ hu)).1)
      have hextra_noAnd : ∀ g ∈ extra, g.op.isAndType = false := xorChainGates_noAnd _ _ _
      set C₁ := insertGatesAt C p extra
      have hwf1 : C₁.WellFormed := insertGatesAt_wellFormed hwf hp_le extra hextra_wf
      have hvc1 : C₁.varCount = C.varCount := rfl
      have hlen1 : C₁.gates.length = C.gates.length + extra.length := insertGatesAt_length hp_le extra
      have hand1 : activeAndGateCount C₁ S = activeAndGateCount C S :=
        insertGatesAt_activeAndGateCount_eq hwf S hp_le extra hextra_wf hextra_noAnd
      have hp1 : HasPaulProps C₁.varCount S C₁.eval :=
        hasPaulProps_congr hp fun z _ => insertGatesAt_eval hwf hp_le extra hextra_wf z
      let w_h := if ws.isEmpty then w₀ else C.varCount + p + ws.length - 1
      have hwh_lt : w_h < C.varCount + p + extra.length := by
        dsimp only [w_h]; rw [hextra_len]
        have := (hW_lt w₀ List.mem_cons_self).1
        cases ws with
        | nil => simp; omega
        | cons _ _ => simp
      have hwh_ne : w_h ≠ i₀ := by
        dsimp only [w_h]
        have := (hW_lt w₀ List.mem_cons_self).2
        cases ws with
        | nil => simp [this]
        | cons _ _ => simp; omega
      -- Helper: no gate in `extra` reads `i₀`.
      have hextra_no_i0 : ∀ g ∈ extra, g.lhs ≠ i₀ ∧ g.rhs ≠ i₀ := by
        have haux : ∀ (base u₀ : Nat) (us : List Nat),
            u₀ ≠ i₀ → (∀ u ∈ us, u ≠ i₀) → i₀ < base →
            ∀ g ∈ xorChainGates base u₀ us, g.lhs ≠ i₀ ∧ g.rhs ≠ i₀ := by
          intro base u₀ us; induction us generalizing base u₀ with
          | nil => intro _ _ _ g hg; cases hg
          | cons u us ih =>
              intro hu0 hus hlt g hg
              rcases List.mem_cons.mp hg with rfl | hm
              · exact ⟨hu0, hus u List.mem_cons_self⟩
              · exact ih (base + 1) base (by omega)
                  (fun v hv => hus v (List.mem_cons_of_mem u hv)) (by omega) g hm
        exact haux (C.varCount + p) w₀ ws (hW_lt w₀ List.mem_cons_self).2
          (fun u hu => (hW_lt u (List.mem_cons_of_mem w₀ hu)).2) (by omega)
      have hreads_ge : ∀ t (ht : t < C₁.gates.length),
          ((C₁.gates[t]'ht).lhs = i₀ ∨ (C₁.gates[t]'ht).rhs = i₀) → p + extra.length ≤ t := by
        intro t ht hreads; by_contra hlt
        by_cases h1 : t < p
        · rw [insertGatesAt_getElem_lt hp_le extra h1 ht] at hreads
          have := hprec_all t (by omega) hreads; omega
        · have hpi : p + (t - p) = t := by omega
          have hget : C₁.gates[t]'ht = extra[t - p]'(by omega) := by
            have h := insertGatesAt_getElem_mid hp_le extra (i := t - p) (by omega)
              (by rw [insertGatesAt_length hp_le extra]; omega)
            convert h using 2; exact hpi.symm
          rw [hget] at hreads
          have hni := hextra_no_i0 _ (List.getElem_mem (l := extra) (n := t - p) (by omega))
          rcases hreads with h | h <;> [exact absurd h hni.1; exact absurd h hni.2]
      have hprec1 : ∀ t (ht : t < C₁.gates.length),
          ((C₁.gates[t]'ht).lhs = i₀ ∨ (C₁.gates[t]'ht).rhs = i₀) → w_h < C₁.varCount + t := by
        intro t ht hreads; have := hreads_ge t ht hreads; change w_h < C.varCount + t; omega
      have hwh_eval : ∀ z : Word,
          evalWire C₁ z w_h = xorList ((w₀ :: ws).map (evalWire C z)) := by
        intro z
        have htk : (C.gates.take p).length = p := List.length_take_of_le hp_le
        set pfx := evalB2Gates (C.gates.take p) (padInput C.varCount z)
        have hpfx_len : pfx.length = C.varCount + p := by
          dsimp only [pfx]; rw [evalB2Gates_length, padInput_length, htk]
        have hpfx_eq : ∀ u < C.varCount + p, OracleCircuit.lookup pfx u = evalWire C z u := by
          intro u hu; dsimp only [evalWire]
          have hsp : C.gates = C.gates.take p ++ C.gates.drop p := (List.take_append_drop p C.gates).symm
          conv_rhs =>
            rw [hsp, evalB2Gates_append,
              evalB2Gates_prefix _ _ (by rw [evalB2Gates_length, padInput_length, htk]; exact hu)]
        have hmid_eq : evalWire C₁ z w_h = OracleCircuit.lookup (evalB2Gates extra pfx) w_h := by
          dsimp only [evalWire, C₁, insertGatesAt]
          rw [evalB2Gates_append, evalB2Gates_append,
            evalB2Gates_prefix _ _ (by rw [evalB2Gates_length, hpfx_len]; exact hwh_lt)]
        rw [hmid_eq]
        have hch := evalB2Gates_xorChain pfx w₀ ws
          (by rw [hpfx_len]; exact (hW_lt w₀ List.mem_cons_self).1)
          (fun u hu => by rw [hpfx_len]; exact (hW_lt u (List.mem_cons_of_mem w₀ hu)).1)
        dsimp only at hch; rw [hpfx_len] at hch
        have hmap_eq : ws.map (OracleCircuit.lookup pfx) = ws.map (evalWire C z) :=
          List.map_congr_left fun u hu => hpfx_eq u (hW_lt u (List.mem_cons_of_mem w₀ hu)).1
        rw [hmap_eq, hpfx_eq w₀ (hW_lt w₀ List.mem_cons_self).1] at hch
        exact hch
      set C₂ := substVarByWireKeep C₁ i₀ w_h c_tot
      have hwf2 : C₂.WellFormed := substVarByWireKeep_wellFormed hwf1 c_tot (by omega) hprec1
      have hlen2 : C₂.gates.length = C₁.gates.length := List.length_map _
      have hp2 : HasPaulProps C₂.varCount (S.erase i₀) C₂.eval :=
        hasPaulProps_substVarByWireKeep hwf1 hp1 hi₀ c_tot hwh_ne (by omega) hprec1
      have himp2 : ∀ u < C₁.varCount + C₁.gates.length,
          isActiveWire C₂ (S.erase i₀) u = true → isActiveWire C₁ S u = true := by
        intro u; induction u using Nat.strongRecOn with
        | ind u ih =>
            intro hu ha'
            by_cases hun : u < C₁.varCount
            · rw [isActiveWire_input C₂ _ hun] at ha'
              rw [isActiveWire_input C₁ _ hun]
              exact decide_eq_true (hsub u (of_decide_eq_true ha'))
            · set t := u - C₁.varCount
              have ht1 : t < C₁.gates.length := by omega
              have ht2 : t < C₂.gates.length := by omega
              have hu_eq : u = C₁.varCount + t := by omega
              rw [hu_eq] at ha' ⊢
              by_cases hreads : (C₁.gates[t]'ht1).lhs = i₀ ∨ (C₁.gates[t]'ht1).rhs = i₀
              · have htge := hreads_ge t ht1 hreads
                have hti : (t - extra.length) + extra.length = t := by omega
                have hget : C₁.gates[t]'ht1 =
                    shiftUpGate (C.varCount + p) extra.length (C.gates[t - extra.length]'(by omega)) := by
                  have h := insertGatesAt_getElem_ge hp_le extra (t := t - extra.length) (by omega) (by omega)
                    (by rw [insertGatesAt_length hp_le extra]; omega)
                  convert h using 2; exact hti.symm
                have hnd_t : (C₁.gates[t]'ht1).op.isDegenerate = false := by
                  rw [hget]; exact (hred (t - extra.length) (by omega)).1
                rw [isActiveWire_gate_nonDegenerate hwf1 S ht1 hnd_t]
                rcases hreads with hl | hr
                · rw [hl, isActiveWire_input C₁ S hi₀N]; simp [hi₀]
                · rw [hr, isActiveWire_input C₁ S hi₀N]; simp [hi₀]
              · have hl : (C₁.gates[t]'ht1).lhs ≠ i₀ := fun h => hreads (Or.inl h)
                have hr : (C₁.gates[t]'ht1).rhs ≠ i₀ := fun h => hreads (Or.inr h)
                have hvc21 : C₂.varCount = C₁.varCount := rfl
                rw [← hvc21, isActiveWire_gate hwf2 (S.erase i₀) ht2] at ha'
                have hget : C₂.gates[t]'ht2 = C₁.gates[t]'ht1 := by
                  have hmap : C₂.gates[t]'ht2 =
                      (let g₀ := C₁.gates[t]'ht1
                       let op₁ := if decide (g₀.lhs = i₀) && c_tot then g₀.op.flipLeft else g₀.op
                       let op₂ := if decide (g₀.rhs = i₀) && c_tot then op₁.flipRight else op₁
                       ⟨op₂, if g₀.lhs = i₀ then w_h else g₀.lhs, if g₀.rhs = i₀ then w_h else g₀.rhs⟩) :=
                    List.getElem_map _
                  rw [hmap]; dsimp only; simp [hl, hr]
                rw [hget] at ha'
                have hwf_t := hwf1.2 ⟨t, ht1⟩; dsimp only at hwf_t
                rw [isActiveWire_gate hwf1 S ht1]
                rcases Bool.or_eq_true_iff.mp ha' with h1 | h2
                · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
                  simp [hd, ih _ (by omega) (by omega) ha]
                · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
                  simp [hd, ih _ (by omega) (by omega) ha]
      let j₀' := j₀ + extra.length
      have hj₀'1 : j₀' < C₁.gates.length := by omega
      have hj₀'2 : j₀' < C₂.gates.length := by omega
      have hC₁_j0' : C₁.gates[j₀']'hj₀'1 = shiftUpGate (C.varCount + p) extra.length (C.gates[j₀]'hj₀) :=
        insertGatesAt_getElem_ge hp_le extra hpj hj₀ hj₀'1
      have hget2_and : ∀ t (ht1 : t < C₁.gates.length) (ht2 : t < C₂.gates.length),
          (C₂.gates[t]'ht2).op.isAndType = (C₁.gates[t]'ht1).op.isAndType := by
        intro t ht1 ht2
        have hmap : C₂.gates[t]'ht2 =
            (let g₀ := C₁.gates[t]'ht1
             let op₁ := if decide (g₀.lhs = i₀) && c_tot then g₀.op.flipLeft else g₀.op
             let op₂ := if decide (g₀.rhs = i₀) && c_tot then op₁.flipRight else op₁
             ⟨op₂, if g₀.lhs = i₀ then w_h else g₀.lhs, if g₀.rhs = i₀ then w_h else g₀.rhs⟩) :=
          List.getElem_map _
        rw [hmap]; dsimp only
        cases c_tot <;> by_cases hl : (C₁.gates[t]'ht1).lhs = i₀ <;>
          by_cases hr : (C₁.gates[t]'ht1).rhs = i₀ <;>
          simp [hl, hr, flipLeft_isAndType_eq, flipRight_isAndType_eq]
      have hand_j0'2 : (C₂.gates[j₀']'hj₀'2).op.isAndType = true := by
        rw [hget2_and j₀' hj₀'1 hj₀'2, hC₁_j0']; exact hand_j0
      have hand2_le : activeAndGateCount C₂ (S.erase i₀) ≤ activeAndGateCount C₁ S := by
        dsimp only [activeAndGateCount]; rw [hlen2]
        refine filter_length_le_of_imp _ _ _ fun t ht h => ?_
        have ht1 : t < C₁.gates.length := List.mem_range.mp ht
        have ht2 : t < C₂.gates.length := by omega
        rcases Bool.and_eq_true_iff.mp h with ⟨ha', hg'⟩
        rw [List.getElem?_eq_getElem ht2] at hg'; dsimp only at hg'
        rw [List.getElem?_eq_getElem ht1]; dsimp only
        rw [hget2_and t ht1 ht2] at hg'
        rw [himp2 (C₁.varCount + t) (by omega) ha', hg']; rfl
      by_cases hact2 : isActiveWire C₂ (S.erase i₀) (C₂.varCount + j₀') = true
      · let gC : B2Gate := ⟨.constOp d, 0, 0⟩
        have hgC : gC.lhs < C₂.varCount + j₀' ∧ gC.rhs < C₂.varCount + j₀' := by
          change 0 < C.varCount + j₀' ∧ 0 < C.varCount + j₀'; omega
        have heq_j0' : ∀ z : Word, z.length = C₂.varCount →
            gC.op.eval (evalWire C₂ z gC.lhs) (evalWire C₂ z gC.rhs) = evalWire C₂ z (C₂.varCount + j₀') := by
          intro z hz
          have hz1 : z.length = C₁.varCount := hz
          dsimp only [gC]; rw [B2Op.eval_constOp]
          set z' := setBit z i₀ (xor (evalWire C₁ z w_h) c_tot)
          have hle_wh : ∀ u ≤ w_h, u ≠ i₀ → evalWire C₁ z' u = evalWire C₁ z u := by
            intro u; induction u using Nat.strongRecOn with
            | ind u ih =>
                intro hu hne
                by_cases hun : u < C₁.varCount
                · rw [evalWire_input C₁ z' hun, evalWire_input C₁ z hun]
                  dsimp only [z']
                  rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
                · set t := u - C₁.varCount
                  have ht : t < C₁.gates.length := by omega
                  have hu_eq : u = C₁.varCount + t := by omega
                  rw [hu_eq, evalWire_gate hwf1 z' ht, evalWire_gate hwf1 z ht]
                  have hwf_t := hwf1.2 ⟨t, ht⟩; dsimp only at hwf_t
                  have hl_ne : (C₁.gates[t]'ht).lhs ≠ i₀ := fun h => by
                    have := hprec1 t ht (Or.inl h); omega
                  have hr_ne : (C₁.gates[t]'ht).rhs ≠ i₀ := fun h => by
                    have := hprec1 t ht (Or.inr h); omega
                  rw [ih _ (by omega) (by omega) hl_ne, ih _ (by omega) (by omega) hr_ne]
          have hall2 : ∀ u < C₁.varCount + C₁.gates.length, u ≠ i₀ →
              evalWire C₂ z u = evalWire C₁ z' u := by
            intro u; induction u using Nat.strongRecOn with
            | ind u ih =>
                intro hu hne
                by_cases hun : u < C₁.varCount
                · rw [evalWire_input C₂ z hun, evalWire_input C₁ z' hun]
                  dsimp only [z']
                  rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
                · set t := u - C₁.varCount
                  have ht1 : t < C₁.gates.length := by omega
                  have ht2 : t < C₂.gates.length := by omega
                  have hu_eq : u = C₁.varCount + t := by omega
                  have hvc21 : C₂.varCount = C₁.varCount := rfl
                  rw [hu_eq, ← hvc21, evalWire_gate hwf2 z ht2, hvc21, evalWire_gate hwf1 z' ht1]
                  have hmap : C₂.gates[t]'ht2 =
                      (let g := C₁.gates[t]'ht1
                       let op₁ := if decide (g.lhs = i₀) && c_tot then g.op.flipLeft else g.op
                       let op₂ := if decide (g.rhs = i₀) && c_tot then op₁.flipRight else op₁
                       ⟨op₂, if g.lhs = i₀ then w_h else g.lhs, if g.rhs = i₀ then w_h else g.rhs⟩) :=
                    List.getElem_map _
                  rw [hmap]; dsimp only
                  set g := C₁.gates[t]'ht1
                  have hwf_t : g.lhs < C₁.varCount + t ∧ g.rhs < C₁.varCount + t := hwf1.2 ⟨t, ht1⟩
                  have hzi : evalWire C₁ z' i₀ = xor (evalWire C₁ z w_h) c_tot := by
                    rw [evalWire_input C₁ z' hi₀N]; dsimp only [z']
                    rw [lookup_setBit (by omega)]; simp
                  by_cases hl : g.lhs = i₀ <;> by_cases hr : g.rhs = i₀
                  · have hwlt_u : w_h < u := by have := hprec1 t ht1 (Or.inl hl); omega
                    have hw_eq : evalWire C₂ z w_h = evalWire C₁ z w_h :=
                      (ih w_h hwlt_u (by omega) hwh_ne).trans (hle_wh w_h (Nat.le_refl _) hwh_ne)
                    rw [hl, hr, hzi]; cases c_tot <;> simp [hw_eq, B2Op.eval_flipLeft, B2Op.eval_flipRight]
                  · have hwlt_u : w_h < u := by have := hprec1 t ht1 (Or.inl hl); omega
                    have hw_eq : evalWire C₂ z w_h = evalWire C₁ z w_h :=
                      (ih w_h hwlt_u (by omega) hwh_ne).trans (hle_wh w_h (Nat.le_refl _) hwh_ne)
                    have hR := ih g.rhs (by omega) (by omega) hr
                    simp only [hl, hr, ↓reduceIte]; rw [hzi, hR]
                    cases c_tot <;> simp [hw_eq, B2Op.eval_flipLeft]
                  · have hwlt_u : w_h < u := by have := hprec1 t ht1 (Or.inr hr); omega
                    have hw_eq : evalWire C₂ z w_h = evalWire C₁ z w_h :=
                      (ih w_h hwlt_u (by omega) hwh_ne).trans (hle_wh w_h (Nat.le_refl _) hwh_ne)
                    have hL := ih g.lhs (by omega) (by omega) hl
                    simp only [hl, hr, ↓reduceIte]; rw [hzi, hL]
                    cases c_tot <;> simp [hw_eq, B2Op.eval_flipRight]
                  · have hL := ih g.lhs (by omega) (by omega) hl
                    have hR := ih g.rhs (by omega) (by omega) hr
                    simp [hl, hr, hL, hR]
          change d = evalWire C₂ z (C₁.varCount + j₀')
          rw [hall2 (C₁.varCount + j₀') (by omega) (by omega)]
          have hsh := insertGatesAt_evalWire hwf hp_le extra hextra_wf z' (C.varCount + j₀) (by omega)
          dsimp only [shiftUpWire] at hsh
          have hnot : ¬ (C.varCount + j₀ < C.varCount + p) := by omega
          simp only [hnot, ↓reduceIte] at hsh
          have hadd : C.varCount + j₀ + extra.length = C₁.varCount + j₀' := by omega
          rw [← hadd, hsh]; dsimp only [z']; rw [hwh_eval z]
          exact (hforces z hz).symm
        have hdrop_gC : gC.op.isAndType = false := by dsimp only [gC]; cases d <;> decide
        have hact_imp : ((!gC.op.dependsOnlyRight && isActiveWire C₂ (S.erase i₀) gC.lhs) ||
            (!gC.op.dependsOnlyLeft && isActiveWire C₂ (S.erase i₀) gC.rhs)) = true →
            isActiveWire C₂ (S.erase i₀) (C₂.varCount + j₀') = true := by
          intro h; dsimp only [gC] at h
          have : (B2Op.constOp d).dependsOnlyRight = true ∧ (B2Op.constOp d).dependsOnlyLeft = true := by
            cases d <;> decide
          simp [this.1, this.2] at h
        have hlt_and := replaceGateAt_activeAndGateCount_lt hwf2 (S.erase i₀) hj₀'2 hact2 hand_j0'2
          hgC hact_imp (Or.inl hdrop_gC)
        exact ⟨replaceGateAt C₂ j₀' gC, rfl, replaceGateAt_wellFormed hwf2 hj₀'2 hgC,
          hasPaulProps_congr hp2 (replaceGateAt_eval hwf2 hj₀'2 hgC heq_j0'), by omega⟩
      · have hdrop : activeAndGateCount C₂ (S.erase i₀) + 1 ≤ activeAndGateCount C₁ S := by
          let p' : Nat → Bool := fun t =>
            isActiveWire C₂ (S.erase i₀) (C₂.varCount + t) &&
              match C₂.gates[t]? with | some g => g.op.isAndType | none => false
          let p1 : Nat → Bool := fun t =>
            isActiveWire C₁ S (C₁.varCount + t) &&
              match C₁.gates[t]? with | some g => g.op.isAndType | none => false
          have hp'_j0' : p' j₀' = false := by
            dsimp only [p']; rw [List.getElem?_eq_getElem hj₀'2]; dsimp only
            cases ha : isActiveWire C₂ (S.erase i₀) (C₂.varCount + j₀')
            · rfl
            · exact absurd ha hact2
          have hp1_j0' : p1 j₀' = true := by
            dsimp only [p1]; rw [List.getElem?_eq_getElem hj₀'1]; dsimp only
            have hop : (C₁.gates[j₀']'hj₀'1).op.isAndType = true := by rw [hC₁_j0']; exact hand_j0
            have hact1 := insertGatesAt_isActiveWire_eq hwf S hp_le extra hextra_wf (C.varCount + j₀) (by omega)
            dsimp only [shiftUpWire] at hact1
            have hnot : ¬ (C.varCount + j₀ < C.varCount + p) := by omega
            simp only [hnot, ↓reduceIte] at hact1
            have hadd : C.varCount + j₀ + extra.length = C₁.varCount + j₀' := by omega
            rw [hadd, hpyf_ge j₀ hj₀ hpj] at hact1
            rw [hact1, hop]; rfl
          dsimp only [activeAndGateCount]; rw [hlen2]
          refine filter_length_lt_of_imp_drop (List.range C₁.gates.length) p' p1 List.nodup_range
            (List.mem_range.mpr hj₀'1) hp'_j0' hp1_j0' fun t ht hpt => ?_
          have ht1 : t < C₁.gates.length := List.mem_range.mp ht
          have ht2 : t < C₂.gates.length := by omega
          dsimp only [p', p1] at hpt ⊢
          rcases Bool.and_eq_true_iff.mp hpt with ⟨ha', hg'⟩
          rw [List.getElem?_eq_getElem ht2] at hg'; dsimp only at hg'
          rw [List.getElem?_eq_getElem ht1]; dsimp only
          rw [hget2_and t ht1 ht2] at hg'
          rw [himp2 (C₁.varCount + t) (by omega) ha', hg']; rfl
        exact ⟨C₂, rfl, hwf2, hp2, by omega⟩

/-- **Pillar 1 (Multiplicative Complexity Lower Bound):**
Every `WellFormed` `B_2` circuit `C` computing a function with `HasPaulProps C.varCount S`
contains at least `S.length - 1` active `AND`-type gates (`activeAndGateCount C S + 1 ≥ S.length`). -/
theorem paulProps_activeAndGateCount_ge :
    ∀ (nS : Nat) (nA : Nat) (C : B2Circuit) (S : List Nat),
      S.length = nS →
      activeAndGateCount C S = nA →
      C.WellFormed →
      HasPaulProps C.varCount S C.eval →
      S.length ≤ activeAndGateCount C S + 1 := by
  intro nS; induction nS using Nat.strongRecOn with
  | ind nS ihS =>
      intro nA; induction nA using Nat.strongRecOn with
      | ind nA ihA =>
          intro C S hlenS hlenA hwf hp
          by_cases hsmall : S.length ≤ 1
          · omega
          have hge2 : 2 ≤ S.length := by omega
          have hvc2 : 2 ≤ C.varCount := by
            cases hS : S with
            | nil => rw [hS] at hge2; simp at hge2
            | cons a as =>
                cases has : as with
                | nil => rw [hS, has] at hge2; simp at hge2
                | cons b bs =>
                    have hnd := hp.1; rw [hS, has, List.nodup_cons] at hnd
                    have ha := hp.2.1 a (by rw [hS]; simp)
                    have hb := hp.2.1 b (by rw [hS, has]; simp)
                    have hab : a ≠ b := fun h => hnd.1 (by simp [h])
                    omega
          set C₁ := C.simplify
          have hwf1 : C₁.WellFormed := C.simplify_wellFormed hwf
          have hred1 : C₁.Reduced := C.simplify_reduced
          have hvc1 : C₁.varCount = C.varCount := C.simplify_varCount
          have hp1 : HasPaulProps C₁.varCount S C₁.eval := by
            rw [hvc1]; exact hasPaulProps_congr hp fun z hz => C.simplify_eval hwf hz
          have hand1 : activeAndGateCount C₁ S ≤ activeAndGateCount C S :=
            simplify_activeAndGateCount_le hwf S
          obtain ⟨hvc2_eq, _, hwf2, hev2, ⟨p, hp_le, hpyf_lt, hpyf_ge⟩, _, hand2⟩ :=
            partitionPureYFirst_spec hwf1 hred1 S
          revert hvc2_eq hwf2 hev2 hp_le hpyf_lt hpyf_ge hand2
          generalize hC2_def : partitionPureYFirst C₁ S = C₂
          intro hvc2_eq hwf2 hev2 hp_le hpyf_lt hpyf_ge hand2
          have hred2 : C₂.Reduced := by
            rw [← hC2_def]
            exact partitionDownwardClosed_reduced hwf1 hred1 (isPureYWire C₁ S)
              (fun j hj hp' _ => (isPureYWire_downwardClosed hwf1 hred1 S hj hp').1)
              (fun j hj hp' _ => (isPureYWire_downwardClosed hwf1 hred1 S hj hp').2)
          have hp2 : HasPaulProps C₂.varCount S C₂.eval := by
            rw [hvc2_eq]; exact hasPaulProps_congr hp1 hev2
          suffices hsuff : S.length ≤ activeAndGateCount C₂ S + 1 by omega
          let isActAnd : Nat → Bool := fun j =>
            isActiveWire C₂ S (C₂.varCount + j) &&
              match C₂.gates[j]? with | some g => g.op.isAndType | none => false
          cases hfind : (List.range C₂.gates.length).find? isActAnd with
          | none =>
              exfalso
              have hnoAnd : ∀ j (hj : j < C₂.gates.length), p ≤ j → j < C₂.gates.length →
                  (C₂.gates[j]'hj).op.isAndType = false := by
                intro j hj hpj _
                have hf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
                dsimp only [isActAnd] at hf
                rw [hpyf_ge j hj hpj, List.getElem?_eq_getElem hj] at hf
                cases h : (C₂.gates[j]'hj).op.isAndType
                · rfl
                · simp [h] at hf
              have hco := hwf2.1
              cases ho : C₂.out with
              | const b =>
                  exact hasPaulProps_out_ne_const hp2 (by intro h; rw [h] at hge2; simp at hge2) b ho
              | wire w_out neg =>
                  rw [ho] at hco
                  have hw_out : w_out < C₂.varCount + C₂.gates.length := of_decide_eq_true hco
                  obtain ⟨A, W, c, _, _, hW, hev_out⟩ :=
                    affine_rep_before_first_and hwf2 hred2 S (Nat.le_refl _) hpyf_lt hnoAnd w_out hw_out
                  cases hS : S with
                  | nil => rw [hS] at hge2; simp at hge2
                  | cons a as =>
                      cases has : as with
                      | nil => rw [hS, has] at hge2; simp at hge2
                      | cons b bs =>
                          have haS : a ∈ S := by rw [hS]; simp
                          have hbS : b ∈ S := by rw [hS, has]; simp
                          have hab : a ≠ b := by
                            have hnd := hp2.1; rw [hS, has, List.nodup_cons] at hnd
                            intro h; exact hnd.1 (by simp [h])
                          obtain ⟨y, hy⟩ := hp2.2.2.2.1 a haS b hbS hab
                          let z0 := mkWord C₂.varCount y
                          let z00 := setBit (setBit z0 a false) b false
                          let z01 := setBit (setBit z0 a false) b true
                          let z10 := setBit (setBit z0 a true) b false
                          let z11 := setBit (setBit z0 a true) b true
                          have hagree_pair : ∀ (ba bb : Bool),
                              (setBit (setBit z0 a ba) b bb).length = C₂.varCount ∧
                              (∀ t < C₂.varCount, t ∉ S →
                                OracleCircuit.lookup (setBit (setBit z0 a ba) b bb) t = y t) := by
                            intro ba bb
                            refine ⟨by simp [z0, mkWord_length], fun t ht htS => ?_⟩
                            have hta : t ≠ a := fun h => htS (h ▸ haS)
                            have htb : t ≠ b := fun h => htS (h ▸ hbS)
                            rw [lookup_setBit (by simp [z0, mkWord_length]; exact ht),
                              ite_eq_right_iff.mpr (fun h => absurd h htb),
                              lookup_setBit (by simp [z0, mkWord_length]; exact ht),
                              ite_eq_right_iff.mpr (fun h => absurd h hta),
                              lookup_mkWord y ht]
                          have haN : a < C₂.varCount := hp2.2.1 a haS
                          have hbN : b < C₂.varCount := hp2.2.1 b hbS
                          have heval_pair : ∀ ba bb : Bool, C₂.eval (setBit (setBit z0 a ba) b bb) = (ba && bb) := by
                            intro ba bb
                            obtain ⟨hlen, hag⟩ := hagree_pair ba bb
                            rw [hy _ hlen hag,
                              lookup_setBit (by simp [z0, mkWord_length]; exact haN),
                              ite_eq_right_iff.mpr (fun h => absurd h hab),
                              lookup_setBit (by simp [z0, mkWord_length]; exact haN),
                              lookup_setBit (by simp [z0, mkWord_length]; exact hbN)]
                            simp
                          have hxor_real : xor (xor (C₂.eval z00) (C₂.eval z01))
                              (xor (C₂.eval z10) (C₂.eval z11)) = true := by
                            dsimp only [z00, z01, z10, z11]
                            rw [heval_pair false false, heval_pair false true,
                              heval_pair true false, heval_pair true true]; rfl
                          have hW_const : ∀ ba bb : Bool,
                              xorList (W.map (evalWire C₂ (setBit (setBit z0 a ba) b bb))) =
                              xorList (W.map (evalWire C₂ z0)) := by
                            intro ba bb; congr 1
                            refine List.map_congr_left fun u hu => ?_
                            obtain ⟨hu_lt, hu_py⟩ := hW u hu
                            exact pureYWire_eval_eq hwf2 S (fun t ht htS => by
                              rw [(hagree_pair ba bb).2 t ht htS, lookup_mkWord y ht]) u (by omega) hu_py
                          have hA_zero : ∀ xs : List Nat,
                              xor (xor (xorList (xs.map (OracleCircuit.lookup z00)))
                                       (xorList (xs.map (OracleCircuit.lookup z01))))
                                  (xor (xorList (xs.map (OracleCircuit.lookup z10)))
                                       (xorList (xs.map (OracleCircuit.lookup z11)))) = false := by
                            intro xs; induction xs with
                            | nil => rfl
                            | cons x xs ihx =>
                                simp only [List.map_cons, xorList]
                                have hx4 : xor (xor (OracleCircuit.lookup z00 x) (OracleCircuit.lookup z01 x))
                                    (xor (OracleCircuit.lookup z10 x) (OracleCircuit.lookup z11 x)) = false := by
                                  by_cases hxN : x < C₂.varCount
                                  · dsimp only [z00, z01, z10, z11]
                                    rw [lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN),
                                      lookup_setBit (by simp [z0, mkWord_length]; exact hxN)]
                                    by_cases hxb : x = b <;> by_cases hxa : x = a <;>
                                      simp [hxb, hxa]
                                  · have hge_len : ∀ w : Word, w.length = C₂.varCount →
                                        OracleCircuit.lookup w x = false := by
                                      intro w hw; dsimp only [OracleCircuit.lookup]
                                      rw [List.getElem?_eq_none (by omega)]; rfl
                                    rw [hge_len z00 (by simp [z00, z0, mkWord_length]),
                                      hge_len z01 (by simp [z01, z0, mkWord_length]),
                                      hge_len z10 (by simp [z10, z0, mkWord_length]),
                                      hge_len z11 (by simp [z11, z0, mkWord_length])]; rfl
                                generalize OracleCircuit.lookup z00 x = v00 at hx4 ⊢
                                generalize OracleCircuit.lookup z01 x = v01 at hx4 ⊢
                                generalize OracleCircuit.lookup z10 x = v10 at hx4 ⊢
                                generalize OracleCircuit.lookup z11 x = v11 at hx4 ⊢
                                generalize xorList (xs.map (OracleCircuit.lookup z00)) = r00 at ihx ⊢
                                generalize xorList (xs.map (OracleCircuit.lookup z01)) = r01 at ihx ⊢
                                generalize xorList (xs.map (OracleCircuit.lookup z10)) = r10 at ihx ⊢
                                generalize xorList (xs.map (OracleCircuit.lookup z11)) = r11 at ihx ⊢
                                revert hx4 ihx
                                cases v00 <;> cases v01 <;> cases v10 <;> cases v11 <;>
                                  cases r00 <;> cases r01 <;> cases r10 <;> cases r11 <;> decide
                          have hxor_aff : xor (xor (C₂.eval z00) (C₂.eval z01))
                              (xor (C₂.eval z10) (C₂.eval z11)) = false := by
                            rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire, eval_eq_evalOut_wire,
                              eval_eq_evalOut_wire, ho]
                            dsimp only
                            rw [hev_out z00 (hagree_pair false false).1,
                              hev_out z01 (hagree_pair false true).1,
                              hev_out z10 (hagree_pair true false).1,
                              hev_out z11 (hagree_pair true true).1]
                            dsimp only [z00, z01, z10, z11]
                            rw [hW_const false false, hW_const false true,
                              hW_const true false, hW_const true true]
                            have hAz := hA_zero A
                            dsimp only [z00, z01, z10, z11] at hAz
                            generalize xorList (A.map
                              (OracleCircuit.lookup (setBit (setBit z0 a false) b false))) =
                              a00 at hAz ⊢
                            generalize xorList (A.map
                              (OracleCircuit.lookup (setBit (setBit z0 a false) b true))) =
                              a01 at hAz ⊢
                            generalize xorList (A.map
                              (OracleCircuit.lookup (setBit (setBit z0 a true) b false))) =
                              a10 at hAz ⊢
                            generalize xorList (A.map
                              (OracleCircuit.lookup (setBit (setBit z0 a true) b true))) =
                              a11 at hAz ⊢
                            generalize xorList (W.map (evalWire C₂ z0)) = wv
                            revert hAz
                            cases a00 <;> cases a01 <;> cases a10 <;> cases a11 <;>
                              cases wv <;> cases c <;> cases neg <;> decide
                          rw [hxor_aff] at hxor_real; cases hxor_real
          | some j₀ =>
              have hj₀ : j₀ < C₂.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
              have hsat := List.find?_some hfind
              dsimp only [isActAnd] at hsat
              rcases Bool.and_eq_true_iff.mp hsat with ⟨hact_j0, hand_j0⟩
              rw [List.getElem?_eq_getElem hj₀] at hand_j0; dsimp only at hand_j0
              have hpj : p ≤ j₀ := by
                by_contra hlt; have hfa := hpyf_lt j₀ hj₀ (by omega); rw [hfa] at hact_j0; cases hact_j0
              have hnoAnd : ∀ j (hj : j < C₂.gates.length), p ≤ j → j < j₀ →
                  (C₂.gates[j]'hj).op.isAndType = false := by
                intro j hj hpj' hltj
                have hlt_find : ∀ (xs : List Nat) (a b : Nat),
                    xs.find? isActAnd = some b → a ∈ xs → xs.idxOf a < xs.idxOf b → isActAnd a = false := by
                  intro xs; induction xs with
                  | nil => intro a b hf; cases hf
                  | cons x xs ihx =>
                      intro a b hf ha hidx
                      simp only [List.find?_cons] at hf
                      cases hpx : isActAnd x
                      · rw [hpx] at hf
                        by_cases hax : a = x
                        · subst hax; exact hpx
                        · have hbx : b ≠ x := by
                            intro h; subst h; simp at hidx
                          have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
                          have hidx_a : (x :: xs).idxOf a = xs.idxOf a + 1 := by
                            simp [List.idxOf_cons_ne _ (Ne.symm hax)]
                          have hidx_b : (x :: xs).idxOf b = xs.idxOf b + 1 := by
                            simp [List.idxOf_cons_ne _ (Ne.symm hbx)]
                          exact ihx a b hf ha_xs (by omega)
                      · rw [hpx] at hf; injection hf with hxb; subst hxb; simp at hidx
                have hidx_eq : ∀ u (hu : u < C₂.gates.length), (List.range C₂.gates.length).idxOf u = u := by
                  intro u hu
                  let rng := List.range C₂.gates.length
                  have hnd_rng : rng.Nodup := List.nodup_range
                  have hget : rng[u]'(by simp [rng, hu]) = u := by simp [rng]
                  change rng.idxOf u = u
                  conv_lhs => rw [← hget]
                  exact List.Nodup.idxOf_getElem hnd_rng u (by simp [rng, hu])
                have hfa := hlt_find _ j j₀ hfind (List.mem_range.mpr hj)
                  (by rw [hidx_eq j hj, hidx_eq j₀ hj₀]; exact hltj)
                dsimp only [isActAnd] at hfa
                rw [hpyf_ge j hj hpj', List.getElem?_eq_getElem hj] at hfa
                cases h : (C₂.gates[j]'hj).op.isAndType
                · rfl
                · simp [h] at hfa
              have hwf_j0 := hwf2.2 ⟨j₀, hj₀⟩; dsimp only at hwf_j0
              obtain ⟨A_u, W_u, c_u, hndAu, hAu, hWu, hev_u⟩ :=
                affine_rep_before_first_and hwf2 hred2 S (Nat.le_of_lt hj₀) hpyf_lt hnoAnd
                  (C₂.gates[j₀]'hj₀).lhs hwf_j0.1
              obtain ⟨A_v, W_v, c_v, hndAv, hAv, hWv, hev_v⟩ :=
                affine_rep_before_first_and hwf2 hred2 S (Nat.le_of_lt hj₀) hpyf_lt hnoAnd
                  (C₂.gates[j₀]'hj₀).rhs hwf_j0.2
              cases A_u with
              | cons i₀ A_rest =>
                  have hi₀ : i₀ ∈ S := hAu i₀ List.mem_cons_self
                  have hi₀_not : i₀ ∉ A_rest := (List.nodup_cons.mp hndAu).1
                  have hW_all : ∀ u ∈ A_rest ++ W_u, u < C₂.varCount + p ∧ u ≠ i₀ := by
                    intro u hu; rcases List.mem_append.mp hu with h1 | h2
                    · exact ⟨by have := hp2.2.1 u (hAu u (List.mem_cons_of_mem i₀ h1)); omega,
                        fun h => hi₀_not (h ▸ h1)⟩
                    · obtain ⟨ult, upy⟩ := hWu u h2
                      refine ⟨ult, fun h => ?_⟩; subst h
                      rw [isActiveWire_input C₂ S (hp2.2.1 u hi₀)] at upy; simp [hi₀] at upy
                  let c_blk := (C₂.gates[j₀]'hj₀).op.andFixLeftVal
                  let d_out := andBlockOutLeft (C₂.gates[j₀]'hj₀).op
                  have hforces : ∀ z : Word, z.length = C₂.varCount →
                      evalWire C₂ (setBit z i₀ (xor (xorList ((A_rest ++ W_u).map (evalWire C₂ z)))
                        (xor c_u c_blk))) (C₂.varCount + j₀) = d_out := by
                    intro z hz
                    set z' := setBit z i₀ (xor (xorList ((A_rest ++ W_u).map (evalWire C₂ z))) (xor c_u c_blk))
                    have hz'_len : z'.length = C₂.varCount := by simp [z', hz]
                    rw [evalWire_gate hwf2 z' hj₀]
                    have hu_eq : evalWire C₂ z' (C₂.gates[j₀]'hj₀).lhs = c_blk := by
                      rw [hev_u z' hz'_len]; simp only [List.map_cons, xorList]
                      have hi_val : OracleCircuit.lookup z' i₀ =
                          xor (xorList ((A_rest ++ W_u).map (evalWire C₂ z))) (xor c_u c_blk) := by
                        dsimp only [z']; rw [lookup_setBit (by have := hp2.2.1 i₀ hi₀; omega)]; simp
                      have hAr_eq : A_rest.map (OracleCircuit.lookup z') = A_rest.map (evalWire C₂ z) := by
                        refine List.map_congr_left fun a ha => ?_
                        have haN : a < C₂.varCount := hp2.2.1 a (hAu a (List.mem_cons_of_mem i₀ ha))
                        have hne : a ≠ i₀ := fun h => hi₀_not (h ▸ ha)
                        rw [evalWire_input C₂ z haN]; dsimp only [z']
                        rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
                      have hWu_eq : W_u.map (evalWire C₂ z') = W_u.map (evalWire C₂ z) := by
                        refine List.map_congr_left fun u hu => ?_
                        obtain ⟨ult, upy⟩ := hWu u hu
                        exact pureYWire_eval_eq hwf2 S (fun t ht htS => by
                          have hti : t ≠ i₀ := fun h => htS (h ▸ hi₀)
                          have hi0N : i₀ < C₂.varCount := hp2.2.1 i₀ hi₀
                          dsimp only [z']
                          rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hti)])
                          u (by omega) upy
                      rw [hi_val, hAr_eq, hWu_eq, List.map_append, xorList_append]
                      generalize xorList (A_rest.map (evalWire C₂ z)) = ar
                      generalize xorList (W_u.map (evalWire C₂ z)) = wu
                      cases ar <;> cases wu <;> cases c_u <;> cases c_blk <;> decide
                    rw [hu_eq]; exact eval_andFixLeftVal hand_j0 _
                  have hvc2_ge : 2 ≤ C₂.varCount := by omega
                  obtain ⟨C', _, hwf', hp', hdrop'⟩ :=
                    killAndGateByAffineSubst hwf2 hred2 hvc2_ge
                      hp2 hp_le hj₀ hpj hpyf_ge hpyf_lt hand_j0 hi₀ (A_rest ++ W_u)
                      (xor c_u c_blk) d_out hW_all hforces
                  have her_len : (S.erase i₀).length + 1 = S.length := by
                    rw [List.length_erase_of_mem hi₀]; omega
                  have hrec := ihS (S.erase i₀).length (by omega) (activeAndGateCount C' (S.erase i₀))
                    C' (S.erase i₀) rfl rfl hwf' hp'
                  omega
              | nil =>
                  cases A_v with
                  | cons i₀ A_rest =>
                      have hi₀ : i₀ ∈ S := hAv i₀ List.mem_cons_self
                      have hi₀_not : i₀ ∉ A_rest := (List.nodup_cons.mp hndAv).1
                      have hW_all : ∀ u ∈ A_rest ++ W_v, u < C₂.varCount + p ∧ u ≠ i₀ := by
                        intro u hu; rcases List.mem_append.mp hu with h1 | h2
                        · exact ⟨by have := hp2.2.1 u (hAv u (List.mem_cons_of_mem i₀ h1)); omega,
                            fun h => hi₀_not (h ▸ h1)⟩
                        · obtain ⟨ult, upy⟩ := hWv u h2
                          refine ⟨ult, fun h => ?_⟩; subst h
                          rw [isActiveWire_input C₂ S (hp2.2.1 u hi₀)] at upy; simp [hi₀] at upy
                      let c_blk := (C₂.gates[j₀]'hj₀).op.andFixRightVal
                      let d_out := andBlockOutRight (C₂.gates[j₀]'hj₀).op
                      have hforces : ∀ z : Word, z.length = C₂.varCount →
                          evalWire C₂ (setBit z i₀ (xor (xorList ((A_rest ++ W_v).map (evalWire C₂ z)))
                            (xor c_v c_blk))) (C₂.varCount + j₀) = d_out := by
                        intro z hz
                        set z' := setBit z i₀ (xor (xorList ((A_rest ++ W_v).map (evalWire C₂ z))) (xor c_v c_blk))
                        have hz'_len : z'.length = C₂.varCount := by simp [z', hz]
                        rw [evalWire_gate hwf2 z' hj₀]
                        have hv_eq : evalWire C₂ z' (C₂.gates[j₀]'hj₀).rhs = c_blk := by
                          rw [hev_v z' hz'_len]; simp only [List.map_cons, xorList]
                          have hi_val : OracleCircuit.lookup z' i₀ =
                              xor (xorList ((A_rest ++ W_v).map (evalWire C₂ z))) (xor c_v c_blk) := by
                            dsimp only [z']; rw [lookup_setBit (by have := hp2.2.1 i₀ hi₀; omega)]; simp
                          have hAr_eq : A_rest.map (OracleCircuit.lookup z') = A_rest.map (evalWire C₂ z) := by
                            refine List.map_congr_left fun a ha => ?_
                            have haN : a < C₂.varCount := hp2.2.1 a (hAv a (List.mem_cons_of_mem i₀ ha))
                            have hne : a ≠ i₀ := fun h => hi₀_not (h ▸ ha)
                            rw [evalWire_input C₂ z haN]; dsimp only [z']
                            rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
                          have hWv_eq : W_v.map (evalWire C₂ z') = W_v.map (evalWire C₂ z) := by
                            refine List.map_congr_left fun u hu => ?_
                            obtain ⟨ult, upy⟩ := hWv u hu
                            exact pureYWire_eval_eq hwf2 S (fun t ht htS => by
                              have hti : t ≠ i₀ := fun h => htS (h ▸ hi₀)
                              have hi0N : i₀ < C₂.varCount := hp2.2.1 i₀ hi₀
                              dsimp only [z']
                              rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hti)])
                              u (by omega) upy
                          rw [hi_val, hAr_eq, hWv_eq, List.map_append, xorList_append]
                          generalize xorList (A_rest.map (evalWire C₂ z)) = ar
                          generalize xorList (W_v.map (evalWire C₂ z)) = wv
                          cases ar <;> cases wv <;> cases c_v <;> cases c_blk <;> decide
                        rw [hv_eq]; exact eval_andFixRightVal hand_j0 _
                      have hvc2_ge : 2 ≤ C₂.varCount := by omega
                      obtain ⟨C', _, hwf', hp', hdrop'⟩ :=
                        killAndGateByAffineSubst hwf2 hred2 hvc2_ge
                          hp2 hp_le hj₀ hpj hpyf_ge hpyf_lt hand_j0 hi₀ (A_rest ++ W_v)
                          (xor c_v c_blk) d_out hW_all hforces
                      have her_len : (S.erase i₀).length + 1 = S.length := by
                        rw [List.length_erase_of_mem hi₀]; omega
                      have hrec := ihS (S.erase i₀).length (by omega) (activeAndGateCount C' (S.erase i₀))
                        C' (S.erase i₀) rfl rfl hwf' hp'
                      omega
                  | nil =>
                      -- BOTH `A_u = []` and `A_v = []`: build pure-`Y` chains for `W_u`, `W_v`,
                      -- replace shifted `j₀` by a pure-`Y` gate, and call `ihA` on the SAME `S`!
                      let mkPureChain : Nat → List Nat → List B2Gate × Option Nat := fun base W =>
                        match W with
                        | [] => ([], none)
                        | w₀ :: ws => (xorChainGates base w₀ ws,
                            some (if ws.isEmpty then w₀ else base + ws.length - 1))
                      let ex_u := (mkPureChain (C₂.varCount + p) W_u).1
                      let opt_u := (mkPureChain (C₂.varCount + p) W_u).2
                      let ex_v := (mkPureChain (C₂.varCount + p + ex_u.length) W_v).1
                      let opt_v := (mkPureChain (C₂.varCount + p + ex_u.length) W_v).2
                      let extra := ex_u ++ ex_v
                      have hexu_wf : ∀ i (hi : i < ex_u.length),
                          (ex_u[i]'hi).lhs < C₂.varCount + p + i ∧ (ex_u[i]'hi).rhs < C₂.varCount + p + i := by
                        cases hWu' : W_u with
                        | nil => intro i hi; simp [ex_u, mkPureChain, hWu'] at hi
                        | cons u₀ us =>
                            dsimp only [ex_u, mkPureChain]; rw [hWu']
                            exact xorChainGates_wf _ _ _ (hWu u₀ (by rw [hWu']; simp)).1
                              (fun u hu => (hWu u (by rw [hWu']; exact List.mem_cons_of_mem u₀ hu)).1)
                      have hexv_wf : ∀ i (hi : i < ex_v.length),
                          (ex_v[i]'hi).lhs < C₂.varCount + p + ex_u.length + i ∧
                          (ex_v[i]'hi).rhs < C₂.varCount + p + ex_u.length + i := by
                        cases hWv' : W_v with
                        | nil => intro i hi; simp [ex_v, mkPureChain, hWv'] at hi
                        | cons v₀ vs =>
                            dsimp only [ex_v, mkPureChain]; rw [hWv']
                            exact xorChainGates_wf _ _ _ (by have := (hWv v₀ (by rw [hWv']; simp)).1; omega)
                              (fun v hv => by have := (hWv v (by rw [hWv']; exact List.mem_cons_of_mem v₀ hv)).1; omega)
                      have hex_wf : ∀ i (hi : i < extra.length),
                          (extra[i]'hi).lhs < C₂.varCount + p + i ∧ (extra[i]'hi).rhs < C₂.varCount + p + i := by
                        intro i hi
                        by_cases hiu : i < ex_u.length
                        · rw [List.getElem_append_left hiu]; exact hexu_wf i hiu
                        · have hge : ex_u.length ≤ i := by omega
                          have hiv : i - ex_u.length < ex_v.length := by
                            dsimp only [extra] at hi; rw [List.length_append] at hi; omega
                          rw [List.getElem_append_right hge]
                          have hv := hexv_wf (i - ex_u.length) hiv; omega
                      have hex_noAnd : ∀ g ∈ extra, g.op.isAndType = false := by
                        intro g hg; rcases List.mem_append.mp hg with hu | hv
                        · cases hWu' : W_u with
                          | nil => simp [ex_u, mkPureChain, hWu'] at hu
                          | cons u₀ us =>
                              dsimp only [ex_u, mkPureChain] at hu; rw [hWu'] at hu
                              exact xorChainGates_noAnd _ _ _ g hu
                        · cases hWv' : W_v with
                          | nil => simp [ex_v, mkPureChain, hWv'] at hv
                          | cons v₀ vs =>
                              dsimp only [ex_v, mkPureChain] at hv; rw [hWv'] at hv
                              exact xorChainGates_noAnd _ _ _ g hv
                      set C₃ := insertGatesAt C₂ p extra
                      have hwf3 : C₃.WellFormed := insertGatesAt_wellFormed hwf2 hp_le extra hex_wf
                      have hvc3 : C₃.varCount = C₂.varCount := rfl
                      have hlen3 : C₃.gates.length = C₂.gates.length + extra.length := insertGatesAt_length hp_le extra
                      have hand3 : activeAndGateCount C₃ S = activeAndGateCount C₂ S :=
                        insertGatesAt_activeAndGateCount_eq hwf2 S hp_le extra hex_wf hex_noAnd
                      have hp3 : HasPaulProps C₃.varCount S C₃.eval :=
                        hasPaulProps_congr hp2 fun z _ => insertGatesAt_eval hwf2 hp_le extra hex_wf z
                      have hbase_eq : ∀ u < C₂.varCount + p, isActiveWire C₃ S u = isActiveWire C₂ S u := by
                        intro u hu
                        have h := insertGatesAt_isActiveWire_eq hwf2 S hp_le extra hex_wf u (by omega)
                        dsimp only [shiftUpWire] at h; simp only [hu, ↓reduceIte] at h; exact h
                      have hpy3_all : ∀ i < extra.length,
                          isActiveWire C₃ S (C₃.varCount + (p + i)) = false := by
                        intro i; induction i using Nat.strongRecOn with
                        | ind i ih =>
                            intro hi
                            have hpi3 : p + i < C₃.gates.length := by omega
                            rw [isActiveWire_gate hwf3 S hpi3, insertGatesAt_getElem_mid hp_le extra hi hpi3]
                            have hchain_py : ∀ (base u₀ : Nat) (us : List Nat),
                                isActiveWire C₃ S u₀ = false →
                                (∀ u ∈ us, isActiveWire C₃ S u = false) →
                                (∀ k < us.length, base + k < C₂.varCount + p + i →
                                  isActiveWire C₃ S (base + k) = false) →
                                ∀ k (hk : k < (xorChainGates base u₀ us).length),
                                  base + k = C₂.varCount + p + i →
                                  let gs := xorChainGates base u₀ us
                                  isActiveWire C₃ S (gs[k]'hk).lhs = false ∧
                                  isActiveWire C₃ S (gs[k]'hk).rhs = false := by
                              intro base u₀ us; induction us generalizing base u₀ with
                              | nil => intro _ _ _ k hk; simp [xorChainGates] at hk
                              | cons u us ihu =>
                                  intro hu0 hus hprev k hk hbk
                                  cases k with
                                  | zero =>
                                      simp only [xorChainGates, List.getElem_cons_zero]
                                      exact ⟨hu0, hus u List.mem_cons_self⟩
                                  | succ k =>
                                      simp only [xorChainGates, List.getElem_cons_succ]
                                      have hk' : k < (xorChainGates (base + 1) base us).length := by
                                        simp only [xorChainGates, List.length_cons] at hk; omega
                                      exact ihu (base + 1) base (hprev 0 (Nat.zero_lt_succ _) (by omega))
                                        (fun v hv => hus v (List.mem_cons_of_mem u hv))
                                        (fun k' hk'l hlt => by
                                          have h1 := hprev (k' + 1) (Nat.succ_lt_succ hk'l) (by omega)
                                          simpa only [Nat.add_assoc, Nat.add_comm 1 k'] using h1)
                                        k hk' (by omega)
                            have hboth : isActiveWire C₃ S (extra[i]'hi).lhs = false ∧
                                isActiveWire C₃ S (extra[i]'hi).rhs = false := by
                              by_cases hiu : i < ex_u.length
                              · rw [List.getElem_append_left hiu]
                                cases hWu' : W_u with
                                | nil => simp [ex_u, mkPureChain, hWu'] at hiu
                                | cons u₀ us =>
                                    let gsu := xorChainGates (C₂.varCount + p) u₀ us
                                    have hiu' : i < gsu.length := by
                                      simpa [gsu, ex_u, mkPureChain, hWu'] using hiu
                                    have hget_u : ex_u[i]'hiu = gsu[i]'hiu' := by
                                      simp [gsu, ex_u, mkPureChain, hWu']
                                    rw [hget_u]
                                    exact hchain_py (C₂.varCount + p) u₀ us
                                      (by
                                        rw [hbase_eq u₀ (hWu u₀ (by rw [hWu']; simp)).1]
                                        exact (hWu u₀ (by rw [hWu']; simp)).2)
                                      (fun v hv => by
                                        have hmem : v ∈ W_u := by rw [hWu']; exact List.mem_cons_of_mem u₀ hv
                                        rw [hbase_eq v (hWu v hmem).1]; exact (hWu v hmem).2)
                                      (fun k _ hlt => by
                                        have := ih k (by omega) (by omega)
                                        simpa only [hvc3, Nat.add_assoc] using this)
                                      i hiu' rfl
                              · have hge' : ex_u.length ≤ i := by omega
                                have hiv : i - ex_u.length < ex_v.length := by
                                  dsimp only [extra] at hi; rw [List.length_append] at hi; omega
                                rw [List.getElem_append_right hge']
                                cases hWv' : W_v with
                                | nil => simp [ex_v, mkPureChain, hWv'] at hiv
                                | cons v₀ vs =>
                                    let gsv := xorChainGates (C₂.varCount + p + ex_u.length) v₀ vs
                                    have hiv' : i - ex_u.length < gsv.length := by
                                      simpa [gsv, ex_v, mkPureChain, hWv'] using hiv
                                    have hget_v : ex_v[i - ex_u.length]'hiv = gsv[i - ex_u.length]'hiv' := by
                                      simp [gsv, ex_v, mkPureChain, hWv']
                                    rw [hget_v]
                                    exact hchain_py (C₂.varCount + p + ex_u.length) v₀ vs
                                      (by
                                        rw [hbase_eq v₀ (hWv v₀ (by rw [hWv']; simp)).1]
                                        exact (hWv v₀ (by rw [hWv']; simp)).2)
                                      (fun v hv => by
                                        have hmem : v ∈ W_v := by rw [hWv']; exact List.mem_cons_of_mem v₀ hv
                                        rw [hbase_eq v (hWv v hmem).1]; exact (hWv v hmem).2)
                                      (fun k _ hlt => by
                                        have := ih (ex_u.length + k) (by omega) (by omega)
                                        have hadd : C₂.varCount + p + ex_u.length + k =
                                            C₃.varCount + (p + (ex_u.length + k)) := by rw [hvc3]; omega
                                        rwa [hadd])
                                      (i - ex_u.length) hiv' (by omega)
                            simp [hboth.1, hboth.2]
                      let op₀ := (C₂.gates[j₀]'hj₀).op
                      let gNew : B2Gate :=
                        match opt_u, opt_v with
                        | none, none => ⟨.constOp (op₀.eval c_u c_v), 0, 0⟩
                        | none, some wv => ⟨(if c_v then op₀.flipRight else op₀).fixLeft c_u, 0, wv⟩
                        | some wu, none => ⟨(if c_u then op₀.flipLeft else op₀).fixRight c_v, wu, 0⟩
                        | some wu, some wv =>
                            let op₁ := if c_u then op₀.flipLeft else op₀
                            let op₂ := if c_v then op₁.flipRight else op₁
                            ⟨op₂, wu, wv⟩
                      let j₀' := j₀ + extra.length
                      have hj₀'3 : j₀' < C₃.gates.length := by omega
                      have hopt_u_spec : ∀ wu, opt_u = some wu →
                          wu < C₂.varCount + p + ex_u.length ∧ isActiveWire C₃ S wu = false ∧
                          ∀ z : Word, evalWire C₃ z wu = xorList (W_u.map (evalWire C₂ z)) := by
                        intro wu hwu
                        cases hWu' : W_u with
                        | nil => simp [opt_u, mkPureChain, hWu'] at hwu
                        | cons u₀ us =>
                            dsimp only [opt_u, mkPureChain] at hwu; rw [hWu'] at hwu
                            injection hwu with hwu_eq; subst hwu_eq
                            have hexu_len : ex_u.length = us.length := by
                              dsimp only [ex_u, mkPureChain]; rw [hWu']; exact xorChainGates_length _ _ _
                            have hlt_u : (if us.isEmpty then u₀ else C₂.varCount + p + us.length - 1) <
                                C₂.varCount + p + ex_u.length := by
                              have := (hWu u₀ (by rw [hWu']; simp)).1
                              cases us with
                              | nil => simp; omega
                              | cons _ _ => simp [hexu_len]
                            refine ⟨hlt_u, ?_, fun z => ?_⟩
                            · cases hus : us with
                              | nil =>
                                  simp only [List.isEmpty_nil, ↓reduceIte]
                                  rw [hbase_eq u₀ (hWu u₀ (by rw [hWu']; simp)).1]
                                  exact (hWu u₀ (by rw [hWu']; simp)).2
                              | cons u₁ us' =>
                                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                                  have hi_lt : (u₁ :: us').length - 1 < extra.length := by
                                    dsimp only [extra]; rw [List.length_append, hexu_len, hus]; simp; omega
                                  have h1 := hpy3_all ((u₁ :: us').length - 1) hi_lt
                                  have hadd : C₂.varCount + p + (u₁ :: us').length - 1 =
                                      C₃.varCount + (p + ((u₁ :: us').length - 1)) := by
                                    rw [hvc3]; simp; omega
                                  rwa [hadd]
                            · set pfx := evalB2Gates (C₂.gates.take p) (padInput C₂.varCount z)
                              have hpfx_len : pfx.length = C₂.varCount + p := by
                                dsimp only [pfx]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le hp_le]
                              have hpfx_eq : ∀ u < C₂.varCount + p, OracleCircuit.lookup pfx u = evalWire C₂ z u := by
                                intro u hu; dsimp only [evalWire, pfx]
                                have hsp : C₂.gates = C₂.gates.take p ++ C₂.gates.drop p :=
                                  (List.take_append_drop p C₂.gates).symm
                                conv_rhs =>
                                  rw [hsp, evalB2Gates_append,
                                    evalB2Gates_prefix _ _ (by
                                      rw [evalB2Gates_length, padInput_length,
                                        List.length_take_of_le hp_le]; exact hu)]
                              have hmid :
                                  evalWire C₃ z (if us.isEmpty then u₀
                                    else C₂.varCount + p + us.length - 1) =
                                  OracleCircuit.lookup (evalB2Gates ex_u pfx)
                                    (if us.isEmpty then u₀ else C₂.varCount + p + us.length - 1) := by
                                dsimp only [evalWire, C₃, insertGatesAt, extra, pfx]
                                rw [evalB2Gates_append, evalB2Gates_append, evalB2Gates_append,
                                  evalB2Gates_prefix _ _ (by
                                    rw [evalB2Gates_length, evalB2Gates_length, hpfx_len]; omega),
                                  evalB2Gates_prefix _ _ (by
                                    rw [evalB2Gates_length, hpfx_len]; exact hlt_u)]
                              rw [hmid]
                              have hexu_eq : ex_u = xorChainGates (C₂.varCount + p) u₀ us := by
                                dsimp only [ex_u, mkPureChain]; rw [hWu']
                              rw [hexu_eq]
                              have hch := evalB2Gates_xorChain pfx u₀ us
                                (by rw [hpfx_len]; exact (hWu u₀ (by rw [hWu']; simp)).1)
                                (fun u hu => by
                                  rw [hpfx_len]
                                  exact (hWu u (by rw [hWu']; exact List.mem_cons_of_mem u₀ hu)).1)
                              dsimp only at hch; rw [hpfx_len] at hch
                              have hmap_eq : us.map (OracleCircuit.lookup pfx) = us.map (evalWire C₂ z) :=
                                List.map_congr_left fun u hu =>
                                  hpfx_eq u (hWu u (by rw [hWu']; exact List.mem_cons_of_mem u₀ hu)).1
                              rw [hmap_eq, hpfx_eq u₀ (hWu u₀ (by rw [hWu']; simp)).1] at hch; exact hch
                      have hopt_v_spec : ∀ wv, opt_v = some wv →
                          wv < C₂.varCount + p + extra.length ∧ isActiveWire C₃ S wv = false ∧
                          ∀ z : Word, evalWire C₃ z wv = xorList (W_v.map (evalWire C₂ z)) := by
                        intro wv hwv
                        cases hWv' : W_v with
                        | nil => simp [opt_v, mkPureChain, hWv'] at hwv
                        | cons v₀ vs =>
                            dsimp only [opt_v, mkPureChain] at hwv; rw [hWv'] at hwv
                            injection hwv with hwv_eq; subst hwv_eq
                            have hexv_len : ex_v.length = vs.length := by
                              dsimp only [ex_v, mkPureChain]; rw [hWv']; exact xorChainGates_length _ _ _
                            have hlt_v : (if vs.isEmpty then v₀ else C₂.varCount + p + ex_u.length + vs.length - 1) <
                                C₂.varCount + p + extra.length := by
                              have := (hWv v₀ (by rw [hWv']; simp)).1
                              dsimp only [extra]; rw [List.length_append, hexv_len]
                              cases vs with
                              | nil => simp; omega
                              | cons _ _ => simp; omega
                            refine ⟨hlt_v, ?_, fun z => ?_⟩
                            · cases hvs : vs with
                              | nil =>
                                  simp only [List.isEmpty_nil, ↓reduceIte]
                                  rw [hbase_eq v₀ (hWv v₀ (by rw [hWv']; simp)).1]
                                  exact (hWv v₀ (by rw [hWv']; simp)).2
                              | cons v₁ vs' =>
                                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                                  have hi_lt : ex_u.length + (v₁ :: vs').length - 1 < extra.length := by
                                    dsimp only [extra]; rw [List.length_append, hexv_len, hvs]; simp
                                  have h1 := hpy3_all (ex_u.length + (v₁ :: vs').length - 1) hi_lt
                                  have hadd : C₂.varCount + p + ex_u.length + (v₁ :: vs').length - 1 =
                                      C₃.varCount + (p + (ex_u.length + (v₁ :: vs').length - 1)) := by
                                    rw [hvc3]; simp; omega
                                  rwa [hadd]
                            · set pfx := evalB2Gates (C₂.gates.take p) (padInput C₂.varCount z)
                              set pfx2 := evalB2Gates ex_u pfx
                              have hpfx_len : pfx.length = C₂.varCount + p := by
                                dsimp only [pfx]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le hp_le]
                              have hpfx2_len : pfx2.length = C₂.varCount + p + ex_u.length := by
                                dsimp only [pfx2]; rw [evalB2Gates_length, hpfx_len]
                              have hpfx2_eq : ∀ u < C₂.varCount + p, OracleCircuit.lookup pfx2 u = evalWire C₂ z u := by
                                intro u hu; dsimp only [pfx2]
                                rw [evalB2Gates_prefix _ _ (by rw [hpfx_len]; exact hu)]
                                dsimp only [evalWire, pfx]
                                have hsp : C₂.gates = C₂.gates.take p ++ C₂.gates.drop p :=
                                  (List.take_append_drop p C₂.gates).symm
                                conv_rhs =>
                                  rw [hsp, evalB2Gates_append,
                                    evalB2Gates_prefix _ _ (by
                                      rw [evalB2Gates_length, padInput_length,
                                        List.length_take_of_le hp_le]; exact hu)]
                              have hmid :
                                  evalWire C₃ z (if vs.isEmpty then v₀
                                    else C₂.varCount + p + ex_u.length + vs.length - 1) =
                                  OracleCircuit.lookup (evalB2Gates ex_v pfx2)
                                    (if vs.isEmpty then v₀
                                      else C₂.varCount + p + ex_u.length + vs.length - 1) := by
                                dsimp only [evalWire, C₃, insertGatesAt, extra, pfx2, pfx]
                                rw [evalB2Gates_append, evalB2Gates_append, evalB2Gates_append,
                                  evalB2Gates_prefix _ _ (by
                                    rw [evalB2Gates_length, evalB2Gates_length, evalB2Gates_length,
                                      padInput_length, List.length_take_of_le hp_le]
                                    dsimp only [extra] at hlt_v; rw [List.length_append] at hlt_v; omega)]
                              rw [hmid]
                              have hexv_eq : ex_v = xorChainGates (C₂.varCount + p + ex_u.length) v₀ vs := by
                                dsimp only [ex_v, mkPureChain]; rw [hWv']
                              rw [hexv_eq]
                              have hch := evalB2Gates_xorChain pfx2 v₀ vs
                                (by rw [hpfx2_len]; have := (hWv v₀ (by rw [hWv']; simp)).1; omega)
                                (fun v hv => by
                                  rw [hpfx2_len]
                                  have := (hWv v (by rw [hWv']; exact List.mem_cons_of_mem v₀ hv)).1
                                  omega)
                              dsimp only at hch; rw [hpfx2_len] at hch
                              have hmap_eq : vs.map (OracleCircuit.lookup pfx2) = vs.map (evalWire C₂ z) :=
                                List.map_congr_left fun v hv =>
                                  hpfx2_eq v (hWv v (by rw [hWv']; exact List.mem_cons_of_mem v₀ hv)).1
                              rw [hmap_eq, hpfx2_eq v₀ (hWv v₀ (by rw [hWv']; simp)).1] at hch; exact hch
                      have hgNew_wf : gNew.lhs < C₃.varCount + j₀' ∧ gNew.rhs < C₃.varCount + j₀' := by
                        dsimp only [gNew]
                        cases huo : opt_u with
                        | none =>
                            cases hvo : opt_v with
                            | none => change 0 < C₂.varCount + j₀' ∧ 0 < C₂.varCount + j₀'; omega
                            | some wv =>
                                obtain ⟨hltv, _, _⟩ := hopt_v_spec wv hvo
                                change 0 < C₂.varCount + j₀' ∧ wv < C₂.varCount + j₀'; omega
                        | some wu =>
                            obtain ⟨hltu, _, _⟩ := hopt_u_spec wu huo
                            cases hvo : opt_v with
                            | none =>
                                change wu < C₂.varCount + j₀' ∧ 0 < C₂.varCount + j₀'
                                dsimp only [j₀', extra]; rw [List.length_append]; omega
                            | some wv =>
                                obtain ⟨hltv, _, _⟩ := hopt_v_spec wv hvo
                                change wu < C₂.varCount + j₀' ∧ wv < C₂.varCount + j₀'
                                dsimp only [j₀', extra] at hltv ⊢; rw [List.length_append] at hltv ⊢; omega
                      have hgNew_py : ((!gNew.op.dependsOnlyRight && isActiveWire C₃ S gNew.lhs) ||
                          (!gNew.op.dependsOnlyLeft && isActiveWire C₃ S gNew.rhs)) = false := by
                        dsimp only [gNew]
                        cases huo : opt_u with
                        | none =>
                            cases hvo : opt_v with
                            | none =>
                                have : (B2Op.constOp (op₀.eval c_u c_v)).dependsOnlyRight = true ∧
                                    (B2Op.constOp (op₀.eval c_u c_v)).dependsOnlyLeft = true := by
                                  cases op₀.eval c_u c_v <;> decide
                                simp [this.1, this.2]
                            | some wv =>
                                obtain ⟨_, hpyv, _⟩ := hopt_v_spec wv hvo
                                simp [dependsOnlyRight_fixLeft, hpyv]
                        | some wu =>
                            obtain ⟨_, hpyu, _⟩ := hopt_u_spec wu huo
                            cases hvo : opt_v with
                            | none => simp [dependsOnlyLeft_fixRight, hpyu]
                            | some wv =>
                                obtain ⟨_, hpyv, _⟩ := hopt_v_spec wv hvo
                                simp [hpyu, hpyv]
                      have hgNew_eval : ∀ z : Word, z.length = C₃.varCount →
                          gNew.op.eval (evalWire C₃ z gNew.lhs) (evalWire C₃ z gNew.rhs) =
                          evalWire C₃ z (C₃.varCount + j₀') := by
                        intro z hz
                        have hsh := insertGatesAt_evalWire hwf2 hp_le extra hex_wf z (C₂.varCount + j₀) (by omega)
                        dsimp only [shiftUpWire] at hsh
                        have hnot : ¬ (C₂.varCount + j₀ < C₂.varCount + p) := by omega
                        simp only [hnot, ↓reduceIte] at hsh
                        have hadd : C₂.varCount + j₀ + extra.length = C₃.varCount + j₀' := by omega
                        rw [← hadd, hsh, evalWire_gate hwf2 z hj₀, hev_u z hz, hev_v z hz]
                        simp only [List.map_nil, xorList, Bool.false_xor]
                        dsimp only [gNew]
                        cases huo : opt_u with
                        | none =>
                            have hWu_nil : W_u = [] := by
                              cases hW' : W_u <;> simp [opt_u, mkPureChain, hW'] at huo; rfl
                            cases hvo : opt_v with
                            | none =>
                                have hWv_nil : W_v = [] := by
                                  cases hW' : W_v <;> simp [opt_v, mkPureChain, hW'] at hvo; rfl
                                simp [hWu_nil, hWv_nil, xorList, B2Op.eval_constOp, op₀]
                            | some wv =>
                                obtain ⟨_, _, hevv⟩ := hopt_v_spec wv hvo
                                rw [hWu_nil]
                                simp only [List.map_nil, xorList, Bool.false_xor,
                                  B2Op.eval_fixLeft, hevv z]
                                cases c_v <;> simp [B2Op.eval_flipRight, op₀]
                        | some wu =>
                            obtain ⟨_, _, hevu⟩ := hopt_u_spec wu huo
                            cases hvo : opt_v with
                            | none =>
                                have hWv_nil : W_v = [] := by
                                  cases hW' : W_v <;> simp [opt_v, mkPureChain, hW'] at hvo; rfl
                                rw [hWv_nil]
                                simp only [List.map_nil, xorList, Bool.false_xor,
                                  B2Op.eval_fixRight, hevu z]
                                cases c_u <;> simp [B2Op.eval_flipLeft, op₀]
                            | some wv =>
                                obtain ⟨_, _, hevv⟩ := hopt_v_spec wv hvo
                                rw [hevu z, hevv z]
                                cases c_u <;> cases c_v <;> simp [B2Op.eval_flipLeft, B2Op.eval_flipRight, op₀]
                      have hC₃_j0' : C₃.gates[j₀']'hj₀'3 =
                          shiftUpGate (C₂.varCount + p) extra.length (C₂.gates[j₀]'hj₀) :=
                        insertGatesAt_getElem_ge hp_le extra hpj hj₀ hj₀'3
                      have hand3_j0' : (C₃.gates[j₀']'hj₀'3).op.isAndType = true := by
                        rw [hC₃_j0']; exact hand_j0
                      have hact3_j0' : isActiveWire C₃ S (C₃.varCount + j₀') = true := by
                        have h1 := insertGatesAt_isActiveWire_eq hwf2 S hp_le extra hex_wf (C₂.varCount + j₀) (by omega)
                        dsimp only [shiftUpWire] at h1
                        have hnot : ¬ (C₂.varCount + j₀ < C₂.varCount + p) := by omega
                        simp only [hnot, ↓reduceIte] at h1
                        have hadd : C₂.varCount + j₀ + extra.length = C₃.varCount + j₀' := by omega
                        rw [hadd, hact_j0] at h1; exact h1
                      have hdrop_and := replaceGateAt_activeAndGateCount_lt hwf3 S hj₀'3 hact3_j0' hand3_j0'
                        hgNew_wf (fun h => by rw [hgNew_py] at h; cases h) (Or.inr hgNew_py)
                      set C₄ := replaceGateAt C₃ j₀' gNew
                      have hwf4 : C₄.WellFormed := replaceGateAt_wellFormed hwf3 hj₀'3 hgNew_wf
                      have hp4 : HasPaulProps C₄.varCount S C₄.eval :=
                        hasPaulProps_congr hp3 (replaceGateAt_eval hwf3 hj₀'3 hgNew_wf hgNew_eval)
                      have hrec := ihA (activeAndGateCount C₄ S) (by omega) C₄ S hlenS rfl hwf4 hp4
                      omega

/-! ## Section 3: Wire-Consumer Utilities, `XOR`-Push Reassociation & Pillar 2 (`S₂` Counting) -/

/-- List of gate indices in `C` that read wire `w` on either input pin, in strictly increasing order. -/
def wireRefGates (C : B2Circuit) (w : Nat) : List Nat :=
  (List.range C.gates.length).filter fun t =>
    match C.gates[t]? with
    | some g => decide (g.lhs = w ∨ g.rhs = w)
    | none => false

/-- Membership characterization of `wireRefGates`. -/
theorem mem_wireRefGates {C : B2Circuit} {w t : Nat} :
    t ∈ wireRefGates C w ↔
      ∃ ht : t < C.gates.length, (C.gates[t]'ht).lhs = w ∨ (C.gates[t]'ht).rhs = w := by
  dsimp only [wireRefGates]
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨ht, hcond⟩
    rw [List.getElem?_eq_getElem ht] at hcond
    exact ⟨ht, of_decide_eq_true hcond⟩
  · rintro ⟨ht, hreads⟩
    refine ⟨ht, ?_⟩
    rw [List.getElem?_eq_getElem ht]
    exact decide_eq_true hreads

/-- `wireRefGates C w` is duplicate-free and strictly increasing. -/
theorem wireRefGates_pairwise_lt (C : B2Circuit) (w : Nat) :
    (wireRefGates C w).Pairwise (· < ·) := by
  dsimp only [wireRefGates]
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- `wireRefGates C w` has no duplicate gate indices. -/
theorem wireRefGates_nodup (C : B2Circuit) (w : Nat) : (wireRefGates C w).Nodup :=
  (wireRefGates_pairwise_lt C w).imp fun h => Nat.ne_of_lt h

/-- `(wireRefGates C w).length = gateRefCount C w`. -/
theorem wireRefGates_length (C : B2Circuit) (w : Nat) :
    (wireRefGates C w).length = gateRefCount C w := by
  dsimp only [wireRefGates, gateRefCount]
  have haux : ∀ (gs : List B2Gate) (p : B2Gate → Bool),
      ((List.range gs.length).filter fun t =>
        match gs[t]? with | some g => p g | none => false).length =
      (gs.filter p).length := by
    intro gs p
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        have hr : List.range (g :: gs).length = 0 :: (List.range gs.length).map (· + 1) := by
          simp [List.range_succ_eq_map]
        rw [hr, List.filter_cons, List.filter_cons]
        have hmap : ((List.range gs.length).map (· + 1)).filter (fun t =>
            let ggs := g :: gs
            match ggs[t]? with | some g' => p g' | none => false) =
            ((List.range gs.length).filter (fun t =>
              match gs[t]? with | some g' => p g' | none => false)).map (· + 1) := by
          rw [List.filter_map]; rfl
        rw [hmap]
        cases hpg : p g <;> simp [hpg, ih]
  exact haux C.gates (fun g => decide (g.lhs = w ∨ g.rhs = w))

/-- On a `Reduced` circuit (where `g.lhs ≠ g.rhs` for every gate), `wireUses C w` equals
`gateRefCount C w` plus `1` if `C.out` references `w`. -/
theorem wireUses_eq_gateRefCount_add_out {C : B2Circuit} (hred : C.Reduced) (w : Nat) :
    wireUses C w = gateRefCount C w +
      match C.out with
      | .const _ => 0
      | .wire idx _ => if idx = w then 1 else 0 := by
  dsimp only [wireUses, gateRefCount]
  suffices hsum : (C.gates.map fun g =>
      (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum =
      (C.gates.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length by
    rw [hsum]; cases C.out <;> rfl
  have hne_all : ∀ g ∈ C.gates, g.lhs ≠ g.rhs := by
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
    exact (hred j hj).2.1
  have hmain : ∀ gs : List B2Gate, (∀ g ∈ gs, g.lhs ≠ g.rhs) →
      (gs.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum =
      (gs.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro hne
        have hne_g : g.lhs ≠ g.rhs := hne g List.mem_cons_self
        have hrec := ih fun g' hg' => hne g' (List.mem_cons_of_mem g hg')
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hl : g.lhs = w <;> by_cases hr : g.rhs = w
        · exact absurd (hl.trans hr.symm) hne_g
        · simp [hl, hr, hrec]; omega
        · simp [hl, hr, hrec]; omega
        · simp [hl, hr, hrec]
  exact hmain C.gates hne_all

/-- If `C'` has the same `varCount` and gate count as `C`, every active gate in `(C', S')` is active
in `(C, S)`, and `excl` is a duplicate-free list of active gate indices in `(C, S)`, then
`activeGateCountExcept C' S' excl + excl.length ≤ activeGateCount C S`. -/
theorem activeGateCountExcept_drop_of_nodup {C C' : B2Circuit} {S S' excl : List Nat}
    (hvc : C'.varCount = C.varCount) (hlen : C'.gates.length = C.gates.length)
    (himp : ∀ t < C.gates.length,
      isActiveWire C' S' (C.varCount + t) = true → isActiveWire C S (C.varCount + t) = true)
    (hnd : excl.Nodup)
    (hexcl : ∀ g ∈ excl, g < C.gates.length ∧ isActiveWire C S (C.varCount + g) = true) :
    activeGateCountExcept C' S' excl + excl.length ≤ activeGateCount C S := by
  dsimp only [activeGateCountExcept, activeGateCount]
  rw [hlen, hvc]
  have hgen : ∀ (xs ex : List Nat) (p q : Nat → Bool),
      xs.Nodup → ex.Nodup →
      (∀ e ∈ ex, e ∈ xs ∧ q e = true) →
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter fun x => !ex.contains x && p x).length + ex.length ≤ (xs.filter q).length := by
    intro xs ex p q hnd_xs hnd_ex hex_in hpq
    induction ex generalizing xs p q with
    | nil =>
        simp only [List.contains_nil, Bool.not_false, Bool.true_and, List.length_nil, Nat.add_zero]
        exact filter_length_le_of_imp xs p q hpq
    | cons e es ih =>
        rcases List.nodup_cons.mp hnd_ex with ⟨he_not, hnd_es⟩
        have hstep : (xs.filter fun x => !(e :: es).contains x && p x).length + 1 ≤
            (xs.filter fun x => !es.contains x && q x).length := by
          refine filter_length_lt_of_imp_drop xs
            (fun x => !(e :: es).contains x && p x) (fun x => !es.contains x && q x)
            hnd_xs (hex_in e List.mem_cons_self).1 ?_ ?_ ?_
          · simp
          · have hnotc : es.contains e = false := by
              cases hc : es.contains e
              · rfl
              · exact absurd (List.contains_iff_mem.mp hc) he_not
            rw [hnotc, (hex_in e List.mem_cons_self).2]; rfl
          · intro x hx hpx
            rcases Bool.and_eq_true_iff.mp hpx with ⟨hnc, hpx'⟩
            have hne_es : es.contains x = false := by
              cases hc : es.contains x
              · rfl
              · have hmem : x ∈ e :: es := List.mem_cons_of_mem e (List.contains_iff_mem.mp hc)
                have hct : (e :: es).contains x = true := List.contains_iff_mem.mpr hmem
                rw [hct] at hnc; cases hnc
            rw [hne_es, hpq x hx hpx']; rfl
        have hrec := ih xs (fun x => !es.contains x && q x) q hnd_xs hnd_es
          (fun a ha => hex_in a (List.mem_cons_of_mem e ha))
          (fun x _ hx => (Bool.and_eq_true_iff.mp hx).2)
        have hsame : (xs.filter fun x => !es.contains x && (!es.contains x && q x)) =
            (xs.filter fun x => !es.contains x && q x) := by
          congr 1; funext x; cases es.contains x <;> cases q x <;> rfl
        rw [hsame] at hrec
        simp only [List.length_cons]
        omega
  have hfn : (fun t => decide (t ∉ excl) && isActiveWire C' S' (C.varCount + t)) =
      (fun t => !excl.contains t && isActiveWire C' S' (C.varCount + t)) := by
    funext t; by_cases h : t ∈ excl <;> simp [h]
  rw [hfn]
  exact hgen (List.range C.gates.length) excl
    (fun t => isActiveWire C' S' (C.varCount + t))
    (fun t => isActiveWire C S (C.varCount + t))
    List.nodup_range hnd
    (fun e he => ⟨List.mem_range.mpr (hexcl e he).1, (hexcl e he).2⟩)
    (fun t ht => himp t (List.mem_range.mp ht))

/-- On a `Reduced` circuit, replacing gate `k` (`isActiveWire C S (C.varCount + k) = true`) by any
gate `gNew` whose inputs are `< C.varCount + k` never increases `isActiveWire` on any wire. -/
theorem replaceGateAt_isActiveWire_imp_of_active {C : B2Circuit} (hwf : C.WellFormed)
    (S : List Nat) {k : Nat} (hk : k < C.gates.length)
    (hact_k : isActiveWire C S (C.varCount + k) = true)
    {gNew : B2Gate} (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire (replaceGateAt C k gNew) S w = true → isActiveWire C S w = true := by
  set C' := replaceGateAt C k gNew
  have hwf' : C'.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_set
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw ha'
      by_cases hwn : w < C.varCount
      · rw [isActiveWire_input C' S hwn] at ha'
        rw [isActiveWire_input C S hwn]; exact ha'
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq] at ha' ⊢
        by_cases htk : t = k
        · subst htk; exact hact_k
        · rw [← hvc', isActiveWire_gate hwf' S ht'] at ha'
          rw [isActiveWire_gate hwf S ht]
          have hget : C'.gates[t]'ht' = C.gates[t]'ht := List.getElem_set_ne (Ne.symm htk) (hj := ht')
          rw [hget] at ha'
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          rcases Bool.or_eq_true_iff.mp ha' with hl | hr
          · rcases Bool.and_eq_true_iff.mp hl with ⟨hdep, hal⟩
            rw [hdep, ih _ (by omega) (by omega) hal]; rfl
          · rcases Bool.and_eq_true_iff.mp hr with ⟨hdep, har⟩
            rw [hdep, ih _ (by omega) (by omega) har]; simp

/-- Local contraction: if gate `k` (`k < C.gates.length`) is active in `(C, S)` and can be replaced
by a degenerate gate `gNew` preserving `eval` (and with inputs `< C.varCount + k`), then there
exists a `WellFormed` circuit `C'` with the same `varCount` and `eval` and strictly smaller
`activeGateCount`. -/
theorem elimActiveByDegenerateReplace {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {k : Nat} (hk : k < C.gates.length)
    (hact_k : isActiveWire C S (C.varCount + k) = true)
    {gNew : B2Gate} (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k)
    (hdeg : gNew.op.isDegenerate = true)
    (heq : ∀ z, z.length = C.varCount →
      gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) =
      evalWire C z (C.varCount + k)) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      activeGateCount C' S < activeGateCount C S := by
  set C₁ := replaceGateAt C k gNew
  have hwf1 : C₁.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hlen1 : C₁.gates.length = C.gates.length := List.length_set
  have hk1 : k < C₁.gates.length := by omega
  have hdeg1 : (C₁.gates[k]'hk1).op.isDegenerate = true := by
    have : C₁.gates[k]'hk1 = gNew := List.getElem_set_self (h := hk1)
    rw [this]; exact hdeg
  obtain ⟨hvc2, _, hwf2, hev2, hact2⟩ := elimDegenerateStep hwf1 S [k] hk1 hdeg1
  have hsh : shiftExcl k [k] = [] := by simp [shiftExcl]
  rw [hsh, activeGateCountExcept_nil] at hact2
  have hdrop := activeGateCountExcept_drop_of_nodup (C := C) (C' := C₁) (S := S) (S' := S)
    (excl := [k]) rfl hlen1
    (fun t ht ha => replaceGateAt_isActiveWire_imp_of_active hwf S hk hact_k hg
      (C.varCount + t) (by omega) ha)
    (List.nodup_singleton k)
    (fun e he => by
      have hke : e = k := List.mem_singleton.mp he; subst hke; exact ⟨hk, hact_k⟩)
  simp only [List.length_singleton] at hdrop
  refine ⟨_, hvc2, hwf2, fun z hz => (hev2 z hz).trans (replaceGateAt_eval hwf hk hg heq z hz), by omega⟩

/-- Triangle contraction: if `g < g' < C.gates.length`, `g` is active in `(C, S)`, `wireUses C (C.varCount + g) = 1`,
`g'` reads both `i` (`i < C.varCount + g`) and `C.varCount + g`, and `g` reads `i` and `w` (`w < C.varCount + g`),
then replacing `g'` with a direct binary gate on `(i, w)` and dropping the unused gate `g` strictly decreases
`activeGateCount` while preserving `eval`. -/
theorem contractTriangle {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced) (S : List Nat)
    {i w g g' : Nat} (hg : g < C.gates.length) (hg' : g' < C.gates.length) (hgg' : g < g')
    (hact_g : isActiveWire C S (C.varCount + g) = true)
    (hact_g' : isActiveWire C S (C.varCount + g') = true)
    (hu1 : wireUses C (C.varCount + g) = 1)
    (hi_lt : i < C.varCount + g) (hw_lt : w < C.varCount + g)
    (hg_pins : ((C.gates[g]'hg).lhs = i ∧ (C.gates[g]'hg).rhs = w) ∨
               ((C.gates[g]'hg).lhs = w ∧ (C.gates[g]'hg).rhs = i))
    (hg'_pins : ((C.gates[g']'hg').lhs = i ∧ (C.gates[g']'hg').rhs = C.varCount + g) ∨
                ((C.gates[g']'hg').lhs = C.varCount + g ∧ (C.gates[g']'hg').rhs = i)) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      activeGateCount C' S < activeGateCount C S := by
  let g_gate := C.gates[g]'hg
  let g'_gate := C.gates[g']'hg'
  let f_g : Bool → Bool → Bool := fun a b =>
    if g_gate.lhs = i then g_gate.op.eval a b else g_gate.op.eval b a
  let opNew : B2Op := ofFnOp fun a b =>
    if g'_gate.lhs = i then g'_gate.op.eval a (f_g a b)
    else g'_gate.op.eval (f_g a b) a
  let gNew : B2Gate := ⟨opNew, i, w⟩
  have hgNew_wf : gNew.lhs < C.varCount + g' ∧ gNew.rhs < C.varCount + g' := by
    dsimp only [gNew]; exact ⟨by omega, by omega⟩
  have hne_g : g_gate.lhs ≠ g_gate.rhs := (hred g hg).2.1
  have hne_g' : g'_gate.lhs ≠ g'_gate.rhs := (hred g' hg').2.1
  have hfg_eval : ∀ z, f_g (evalWire C z i) (evalWire C z w) = evalWire C z (C.varCount + g) := by
    intro z; rw [evalWire_gate hwf z hg]; dsimp only [f_g, g_gate]
    rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [hl, hr]
    · have hne : w ≠ i := fun h => hne_g (by rw [hl, hr, h])
      simp [hl, hr, hne]
  have heq : ∀ z, z.length = C.varCount →
      gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) = evalWire C z (C.varCount + g') := by
    intro z _; dsimp only [gNew, opNew]; rw [ofFnOp_eval, hfg_eval z, evalWire_gate hwf z hg']
    dsimp only [g'_gate]
    rcases hg'_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [hl, hr]
    · have hne : C.varCount + g ≠ i := by omega
      simp [hl, hr, hne]
  set C₁ := replaceGateAt C g' gNew
  have hvc1 : C₁.varCount = C.varCount := rfl
  have hwf1 : C₁.WellFormed := replaceGateAt_wellFormed hwf hg' hgNew_wf
  have hlen1 : C₁.gates.length = C.gates.length := List.length_set
  have hg1 : g < C₁.gates.length := by omega
  have hact1_g : isActiveWire C₁ S (C₁.varCount + g) = true := by
    have haux : ∀ u < C.varCount + g', isActiveWire C₁ S u = isActiveWire C S u := by
      intro u; induction u using Nat.strongRecOn with
      | ind u ih =>
          intro hu
          by_cases hun : u < C.varCount
          · rw [isActiveWire_input C₁ S hun, isActiveWire_input C S hun]
          · set t := u - C.varCount
            have ht : t < C.gates.length := by omega
            have ht1 : t < C₁.gates.length := by omega
            have hne_t : t ≠ g' := by omega
            have hu_eq : u = C.varCount + t := by omega
            rw [hu_eq, ← hvc1, isActiveWire_gate hwf1 S ht1, hvc1, isActiveWire_gate hwf S ht]
            have hget : C₁.gates[t]'ht1 = C.gates[t]'ht := List.getElem_set_ne (Ne.symm hne_t) (hj := ht1)
            rw [hget]
            have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
            rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
    exact (haux (C.varCount + g) (by omega)).trans hact_g
  have hu1_C1 : wireUses C₁ (C₁.varCount + g) = 0 := by
    -- Only `g'` read `C.varCount + g` in `C`, and `gNew` reads `(i, w)` both `< C.varCount + g`.
    have hout_ne : ∀ neg, C.out ≠ .wire (C.varCount + g) neg := by
      intro neg ho
      have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + g)
      have href : 1 ≤ gateRefCount C (C.varCount + g) := by
        rw [← wireRefGates_length]
        have hmem : g' ∈ wireRefGates C (C.varCount + g) := mem_wireRefGates.mpr ⟨hg', by
          rcases hg'_pins with ⟨_, hr⟩ | ⟨hl, _⟩
          · exact Or.inr hr
          · exact Or.inl hl⟩
        exact List.length_pos_of_mem hmem
      rw [ho, hu1] at hgt; simp at hgt; omega
    have honly : ∀ t (ht : t < C.gates.length), t ≠ g' →
        (C.gates[t]'ht).lhs ≠ C.varCount + g ∧ (C.gates[t]'ht).rhs ≠ C.varCount + g := by
      intro t ht hne_tg'
      have hrc1 : gateRefCount C (C.varCount + g) = 1 := by
        have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + g)
        cases ho : C.out with
        | const _ => rw [ho, hu1] at hgt; simp at hgt; omega
        | wire idx neg =>
            have hne_o : idx ≠ C.varCount + g := fun h => hout_ne neg (by rw [ho, h])
            rw [ho, hu1] at hgt; simp [hne_o] at hgt; omega
      have hmem' : g' ∈ wireRefGates C (C.varCount + g) := mem_wireRefGates.mpr ⟨hg', by
        rcases hg'_pins with ⟨_, hr⟩ | ⟨hl, _⟩
        · exact Or.inr hr
        · exact Or.inl hl⟩
      have hlen_ref : (wireRefGates C (C.varCount + g)).length = 1 := by
        rw [wireRefGates_length, hrc1]
      have heq_list : wireRefGates C (C.varCount + g) = [g'] := by
        cases hl : wireRefGates C (C.varCount + g) with
        | nil => rw [hl] at hlen_ref; simp at hlen_ref
        | cons a as =>
            cases as with
            | nil =>
                rw [hl] at hmem'; simp at hmem'; subst hmem'; rfl
            | cons b bs => rw [hl] at hlen_ref; simp at hlen_ref
      constructor <;> intro hread <;>
        (have hm : t ∈ wireRefGates C (C.varCount + g) := mem_wireRefGates.mpr ⟨ht, by simp [hread]⟩
         rw [heq_list] at hm; simp at hm; exact hne_tg' hm)
    dsimp only [wireUses]
    have hsum0 : (C₁.gates.map fun g0 =>
        (if g0.lhs = C₁.varCount + g then 1 else 0) + (if g0.rhs = C₁.varCount + g then 1 else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨g0, hg0, rfl⟩
      rcases List.mem_iff_getElem.mp hg0 with ⟨t, ht, rfl⟩
      by_cases htg' : t = g'
      · subst htg'
        have hget : C₁.gates[t]'ht = gNew := List.getElem_set_self (h := ht)
        rw [hget]; dsimp only [gNew]
        have h1 : i ≠ C₁.varCount + g := by change i ≠ C.varCount + g; omega
        have h2 : w ≠ C₁.varCount + g := by change w ≠ C.varCount + g; omega
        simp [h1, h2]
      · have htC : t < C.gates.length := by omega
        have hget : C₁.gates[t]'ht = C.gates[t]'htC := List.getElem_set_ne (Ne.symm htg') (hj := ht)
        rw [hget]
        have ⟨h1, h2⟩ := honly t htC htg'
        change (if (C.gates[t]'htC).lhs = C.varCount + g then 1 else 0) +
          (if (C.gates[t]'htC).rhs = C.varCount + g then 1 else 0) = 0
        simp [h1, h2]
    rw [hsum0, Nat.zero_add]
    dsimp only [C₁, replaceGateAt]
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        have hne_o : idx ≠ C.varCount + g := fun h => hout_ne neg (by rw [ho, h])
        simp [hne_o]
  set C₂ := C₁.dropUnusedGate g
  have hwf2 : C₂.WellFormed := C₁.removeGate_wellFormed hwf1 hg1 rfl
  have hact_le : activeGateCount C₁ S ≤ activeGateCount C S := by
    dsimp only [activeGateCount]; rw [hlen1]
    exact filter_length_le_of_imp _ _ _ fun t ht ha =>
      replaceGateAt_isActiveWire_imp_of_active hwf S hg' hact_g' hgNew_wf
        (C.varCount + t) (by have := List.mem_range.mp ht; omega) ha
  have hact_lt : activeGateCount C₂ S + 1 ≤ activeGateCount C₁ S :=
    removeGate_activeGateCount_lt hwf1 S hg1 hact1_g rfl (fun _ _ h => by cases h)
  refine ⟨C₂, rfl, hwf2, fun z hz =>
    (C₁.dropUnusedGate_eval hwf1 hg1 hu1_C1 z hz).trans (replaceGateAt_eval hwf hg' hgNew_wf heq z hz),
    by omega⟩

/-- Wire-index bijection bubbling gate `g` upward to `h - 1` (`g < h`), shifting `(g, h)` down by `1`. -/
def bubbleWire (N g h x : Nat) : Nat :=
  if x < N + g then x
  else if x = N + g then N + (h - 1)
  else if x < N + h then x - 1
  else x

/-- Inverse wire-index bijection to `bubbleWire N g h`. -/
def bubbleWireInv (N g h y : Nat) : Nat :=
  if y < N + g then y
  else if y < N + (h - 1) then y + 1
  else if y = N + (h - 1) then N + g
  else y

/-- Gate-index bijection bubbling gate `g` upward to `h - 1` (`g < h`). -/
def bubbleGate (g h t : Nat) : Nat :=
  if t < g then t
  else if t = g then h - 1
  else if t < h then t - 1
  else t

/-- Inverse gate-index bijection to `bubbleGate g h`. -/
def bubbleGateInv (g h t : Nat) : Nat :=
  if t < g then t
  else if t < h - 1 then t + 1
  else if t = h - 1 then g
  else t

/-- `bubbleWireInv` is a left inverse of `bubbleWire` when `g < h`. -/
theorem bubbleWireInv_bubbleWire {N g h : Nat} (hgh : g < h) (x : Nat) :
    bubbleWireInv N g h (bubbleWire N g h x) = x := by
  dsimp only [bubbleWire, bubbleWireInv]
  by_cases h1 : x < N + g
  · simp [h1]
  · by_cases h2 : x = N + g
    · subst h2
      have ha : ¬ (N + (h - 1) < N + g) := by omega
      simp [ha]
    · by_cases h3 : x < N + h
      · have ha : ¬ (x - 1 < N + g) := by omega
        have hb : x - 1 < N + (h - 1) := by omega
        simp [h1, h2, h3, ha, hb]; omega
      · have hb : ¬ (x < N + (h - 1)) := by omega
        have hc : x ≠ N + (h - 1) := by omega
        simp [h1, h2, h3, hb, hc]

/-- `bubbleWire` is a left inverse of `bubbleWireInv` when `g < h`. -/
theorem bubbleWire_bubbleWireInv {N g h : Nat} (hgh : g < h) (y : Nat) :
    bubbleWire N g h (bubbleWireInv N g h y) = y := by
  dsimp only [bubbleWire, bubbleWireInv]
  by_cases h1 : y < N + g
  · simp [h1]
  · by_cases h2 : y < N + (h - 1)
    · have ha : ¬ (y + 1 < N + g) := by omega
      have hb : y + 1 ≠ N + g := by omega
      have hc : y + 1 < N + h := by omega
      simp [h1, h2, ha, hb, hc]
    · by_cases h3 : y = N + (h - 1)
      · subst h3
        simp [h1]
      · have hb : y ≠ N + g := by omega
        have hc : ¬ (y < N + h) := by omega
        simp [h1, h2, h3, hb, hc]

/-- `bubbleWire` is injective when `g < h`. -/
theorem bubbleWire_injective {N g h : Nat} (hgh : g < h) {x y : Nat}
    (heq : bubbleWire N g h x = bubbleWire N g h y) : x = y := by
  have h1 := congrArg (bubbleWireInv N g h) heq
  rwa [bubbleWireInv_bubbleWire hgh, bubbleWireInv_bubbleWire hgh] at h1

/-- `bubbleWire N g h (N + t) = N + bubbleGate g h t`. -/
theorem bubbleWire_add (N g h t : Nat) :
    bubbleWire N g h (N + t) = N + bubbleGate g h t := by
  dsimp only [bubbleWire, bubbleGate]
  by_cases h1 : t < g
  · have h1' : N + t < N + g := by omega
    simp [h1, h1']
  · have h1' : ¬ (N + t < N + g) := by omega
    by_cases h2 : t = g
    · subst h2; simp
    · have h2' : N + t ≠ N + g := by omega
      by_cases h3 : t < h
      · have h3' : N + t < N + h := by omega
        simp [h1, h1', h2, h3, h3']; omega
      · have h3' : ¬ (N + t < N + h) := by omega
        simp [h1, h1', h2, h3, h3']

/-- `bubbleWireInv N g h (N + t) = N + bubbleGateInv g h t`. -/
theorem bubbleWireInv_add (N g h t : Nat) :
    bubbleWireInv N g h (N + t) = N + bubbleGateInv g h t := by
  dsimp only [bubbleWireInv, bubbleGateInv]
  by_cases h1 : t < g
  · have h1' : N + t < N + g := by omega
    simp [h1, h1']
  · have h1' : ¬ (N + t < N + g) := by omega
    by_cases h2 : t < h - 1
    · have h2' : N + t < N + (h - 1) := by omega
      simp [h1, h1', h2, h2']; omega
    · have h2' : ¬ (N + t < N + (h - 1)) := by omega
      by_cases h3 : t = h - 1
      · subst h3; simp [h1, h1']
      · have h3' : N + t ≠ N + (h - 1) := by omega
        simp [h1, h1', h2, h2', h3]

/-- Map both input pins of a `B2Gate` through a wire-index function `f`. -/
def mapGateWires (f : Nat → Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, f g.lhs, f g.rhs⟩

/-- Map the wire index of a `B2Out` through `f`. -/
def mapOutWires (f : Nat → Nat) : B2Out → B2Out
  | .const b => .const b
  | .wire w neg => .wire (f w) neg

/-- Bubble a single-use `XOR` gate `g = XOR(i, w)` up to `h - 1` and push variable `i` forward
into its unique `XOR` consumer `h = XOR(g, u)`, producing `(h - 1) = XOR(w, u')` and
`h = XOR(h - 1, i)` (with combined polarity `d_tot`) while keeping circuit size and semantics
exact. -/
def bubbleXorPush (C : B2Circuit) (i g h w u : Nat) (d_tot : Bool) : B2Circuit :=
  let N := C.varCount
  let bw := bubbleWire N g h
  let u' := bw u
  let opH : B2Op := if d_tot then B2Op.xnorOp else B2Op.xorOp
  let newGates : List B2Gate :=
    (List.range C.gates.length).map fun t =>
      if t < g then C.gates[t]!
      else if t < h - 1 then mapGateWires bw (C.gates[t + 1]!)
      else if t = h - 1 then ⟨B2Op.xorOp, w, u'⟩
      else if t = h then ⟨opH, N + (h - 1), i⟩
      else mapGateWires bw (C.gates[t]!)
  ⟨N, newGates, mapOutWires bw C.out⟩

/-- Complete specification of `bubbleXorPush`: preserves `varCount`, `gates.length`, `WellFormed`,
`Reduced`, pointwise `eval`, non-increasing `activeGateCount`, and moves `i`'s gate reference from
`g` to `h` (shifting any other gate `t` reading `i` to `bubbleGate g h t`). -/
theorem bubbleXorPush_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced) (S : List Nat)
    {i g h w u : Nat} (hi : i ∈ S) (hiN : i < C.varCount)
    (hg : g < C.gates.length) (hh : h < C.gates.length) (hgh : g < h)
    (hu1 : wireUses C (C.varCount + g) = 1)
    (hxor_g : (C.gates[g]'hg).op.isLinearXor = true)
    (hxor_h : (C.gates[h]'hh).op.isLinearXor = true)
    (hg_pins : ((C.gates[g]'hg).lhs = i ∧ (C.gates[g]'hg).rhs = w) ∨
               ((C.gates[g]'hg).lhs = w ∧ (C.gates[g]'hg).rhs = i))
    (hh_pins : ((C.gates[h]'hh).lhs = C.varCount + g ∧ (C.gates[h]'hh).rhs = u) ∨
               ((C.gates[h]'hh).lhs = u ∧ (C.gates[h]'hh).rhs = C.varCount + g))
    (hu_ne_i : u ≠ i) (hu_ne_w : u ≠ w) :
    let d_tot := xor (C.gates[g]'hg).op.f00 (C.gates[h]'hh).op.f00
    let C' := bubbleXorPush C i g h w u d_tot
    C'.varCount = C.varCount ∧
    C'.gates.length = C.gates.length ∧
    C'.WellFormed ∧
    C'.Reduced ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    activeGateCount C' S ≤ activeGateCount C S ∧
    (∀ t (ht : t < C'.gates.length),
      (((C'.gates[t]'ht).lhs = i ∨ (C'.gates[t]'ht).rhs = i) ↔
        (t = h ∨ (t ≠ h - 1 ∧
          let t0 := bubbleGateInv g h t
          ∃ ht0 : t0 < C.gates.length, (C.gates[t0]'ht0).lhs = i ∨ (C.gates[t0]'ht0).rhs = i)))) ∧
    (∀ t (ht : t < C'.gates.length),
      ((C'.gates[t]'ht).lhs = i ∨ (C'.gates[t]'ht).rhs = i) →
      (t = h → (C'.gates[t]'ht).op.isLinearXor = true) ∧
      (t ≠ h → ∃ ht0 : bubbleGateInv g h t < C.gates.length,
        (C'.gates[t]'ht).op = (C.gates[bubbleGateInv g h t]'ht0).op)) := by
  intro d_tot C'
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := by
    dsimp only [C', bubbleXorPush]; rw [List.length_map, List.length_range]
  have hwf_g := hwf.2 ⟨g, hg⟩; dsimp only at hwf_g
  have hwf_h := hwf.2 ⟨h, hh⟩; dsimp only at hwf_h
  have hw_lt : w < C.varCount + g := by rcases hg_pins with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
  have hw_ne_i : w ≠ i := by
    have hne := (hred g hg).2.1
    rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
  have hu_lt : u < C.varCount + h := by rcases hh_pins with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
  have hu_ne_g : u ≠ C.varCount + g := by
    have hne := (hred h hh).2.1
    rcases hh_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
  have hout_ne_g : ∀ neg, C.out ≠ .wire (C.varCount + g) neg := by
    intro neg ho
    have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + g)
    have href : 1 ≤ gateRefCount C (C.varCount + g) := by
      rw [← wireRefGates_length]
      exact List.length_pos_of_mem (mem_wireRefGates.mpr ⟨hh, by
        rcases hh_pins with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact Or.inl hl
        · exact Or.inr hr⟩)
    rw [ho, hu1] at hgt; simp at hgt; omega
  have honly_h : ∀ t (ht : t < C.gates.length), t ≠ h →
      (C.gates[t]'ht).lhs ≠ C.varCount + g ∧ (C.gates[t]'ht).rhs ≠ C.varCount + g := by
    intro t ht hne_th
    have hrc1 : gateRefCount C (C.varCount + g) = 1 := by
      have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + g)
      cases ho : C.out with
      | const _ => rw [ho, hu1] at hgt; simp at hgt; omega
      | wire idx neg =>
          have hne_o : idx ≠ C.varCount + g := fun h0 => hout_ne_g neg (by rw [ho, h0])
          rw [ho, hu1] at hgt; simp [hne_o] at hgt; omega
    have hmem_h : h ∈ wireRefGates C (C.varCount + g) := mem_wireRefGates.mpr ⟨hh, by
      rcases hh_pins with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr hr⟩
    have hlen_r : (wireRefGates C (C.varCount + g)).length = 1 := by rw [wireRefGates_length, hrc1]
    have heq_l : wireRefGates C (C.varCount + g) = [h] := by
      cases hl : wireRefGates C (C.varCount + g) with
      | nil => rw [hl] at hlen_r; simp at hlen_r
      | cons a as =>
          cases as with
          | nil => rw [hl] at hmem_h; simp at hmem_h; subst hmem_h; rfl
          | cons _ _ => rw [hl] at hlen_r; simp at hlen_r
    constructor <;> intro hread <;>
      (have hm : t ∈ wireRefGates C (C.varCount + g) := mem_wireRefGates.mpr ⟨ht, by simp [hread]⟩
       rw [heq_l] at hm; simp at hm; exact hne_th hm)
  have hbw_lt : ∀ x, x < C.varCount + C.gates.length → bubbleWire C.varCount g h x < C.varCount + C.gates.length := by
    intro x hx; dsimp only [bubbleWire]
    by_cases h1 : x < C.varCount + g <;> simp only [h1, ↓reduceIte]
    · omega
    · by_cases h2 : x = C.varCount + g <;> simp only [h2, ↓reduceIte]
      · omega
      · by_cases h3 : x < C.varCount + h <;> simp only [h3, ↓reduceIte] <;> omega
  have hget'_raw : ∀ t (ht : t < C'.gates.length),
      C'.gates[t]'ht =
        if t < g then C.gates[t]!
        else if t < h - 1 then mapGateWires (bubbleWire C.varCount g h) (C.gates[t + 1]!)
        else if t = h - 1 then ⟨B2Op.xorOp, w, bubbleWire C.varCount g h u⟩
        else if t = h then ⟨if d_tot then B2Op.xnorOp else B2Op.xorOp, C.varCount + (h - 1), i⟩
        else mapGateWires (bubbleWire C.varCount g h) (C.gates[t]!) := by
    intro t ht; simp [C', bubbleXorPush]
  have hget'_lt : ∀ {t} (ht : t < C'.gates.length), t < g → C'.gates[t]'ht = C.gates[t]'(by omega) := by
    intro t ht h1; rw [hget'_raw t ht]; simp only [h1, ↓reduceIte]
    have htC : t < C.gates.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem htC]; rfl
  have hget'_mid : ∀ {t} (ht : t < C'.gates.length), ¬ (t < g) → (h2 : t < h - 1) →
      C'.gates[t]'ht = mapGateWires (bubbleWire C.varCount g h) (C.gates[t + 1]'(by omega)) := by
    intro t ht h1 h2; rw [hget'_raw t ht]; simp only [h1, h2, ↓reduceIte]
    have ht1 : t + 1 < C.gates.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht1]; rfl
  have hget'_h1 : ∀ (ht : h - 1 < C'.gates.length),
      C'.gates[h - 1]'ht = ⟨B2Op.xorOp, w, bubbleWire C.varCount g h u⟩ := by
    intro ht; rw [hget'_raw (h - 1) ht]
    have ha : ¬ (h - 1 < g) := by omega
    simp only [ha, Nat.lt_irrefl, ↓reduceIte]
  have hget'_h : ∀ (ht : h < C'.gates.length),
      C'.gates[h]'ht = ⟨if d_tot then B2Op.xnorOp else B2Op.xorOp, C.varCount + (h - 1), i⟩ := by
    intro ht; rw [hget'_raw h ht]
    have ha : ¬ (h < g) := by omega
    have hb : ¬ (h < h - 1) := by omega
    have hc : h ≠ h - 1 := by omega
    simp only [ha, hb, hc, ↓reduceIte]
  have hget'_gt : ∀ {t} (ht : t < C'.gates.length), ¬ (t < g) → ¬ (t < h - 1) → t ≠ h - 1 → t ≠ h →
      C'.gates[t]'ht = mapGateWires (bubbleWire C.varCount g h) (C.gates[t]'(by omega)) := by
    intro t ht h1 h2 h3 h4; rw [hget'_raw t ht]; simp only [h1, h2, h3, h4, ↓reduceIte]
    have htC : t < C.gates.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem htC]; rfl
  have hbw_u_lt : bubbleWire C.varCount g h u < C.varCount + (h - 1) := by
    dsimp only [bubbleWire]
    by_cases h1 : u < C.varCount + g <;> simp only [h1, ↓reduceIte]
    · omega
    · simp only [hu_ne_g, ↓reduceIte, hu_lt]; omega
  have hwf' : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · rw [hlen']
      have hco := hwf.1
      dsimp only [C', bubbleXorPush]
      cases ho : C.out with
      | const _ => rfl
      | wire w0 neg =>
          rw [ho] at hco
          have hw0 : w0 < C.varCount + C.gates.length := of_decide_eq_true hco
          dsimp only [mapOutWires, B2Out.valid]
          exact decide_eq_true (hbw_lt w0 hw0)
    · intro t ht
      change _ < C.varCount + t ∧ _ < C.varCount + t
      by_cases h1 : t < g
      · rw [hget'_lt ht h1]; exact hwf.2 ⟨t, by omega⟩
      · by_cases h2 : t < h - 1
        · rw [hget'_mid ht h1 h2]; dsimp only [mapGateWires]
          have hwf1 := hwf.2 ⟨t + 1, by omega⟩; dsimp only at hwf1
          have hne1 := honly_h (t + 1) (by omega) (by omega)
          have hstep : ∀ x, x < C.varCount + (t + 1) → x ≠ C.varCount + g →
              bubbleWire C.varCount g h x < C.varCount + t := by
            intro x hxl hxn; dsimp only [bubbleWire]
            by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
            · omega
            · simp only [hxn, ↓reduceIte]
              have hb : x < C.varCount + h := by omega
              simp only [hb, ↓reduceIte]; omega
          exact ⟨hstep _ hwf1.1 hne1.1, hstep _ hwf1.2 hne1.2⟩
        · by_cases h3 : t = h - 1
          · subst h3; rw [hget'_h1 ht]; dsimp only; exact ⟨by omega, hbw_u_lt⟩
          · by_cases h4 : t = h
            · subst h4; rw [hget'_h ht]; dsimp only; exact ⟨by omega, by omega⟩
            · rw [hget'_gt ht h1 h2 h3 h4]; dsimp only [mapGateWires]
              have hwf1 := hwf.2 ⟨t, by omega⟩; dsimp only at hwf1
              have hstep : ∀ x, x < C.varCount + t → bubbleWire C.varCount g h x < C.varCount + t := by
                intro x hxl; dsimp only [bubbleWire]
                by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
                · omega
                · by_cases hb : x = C.varCount + g <;> simp only [hb, ↓reduceIte]
                  · omega
                  · by_cases hc : x < C.varCount + h <;> simp only [hc, ↓reduceIte] <;> omega
              exact ⟨hstep _ hwf1.1, hstep _ hwf1.2⟩
  -- Pointwise wire evaluation correspondence.
  have hev_wire : ∀ z : Word, ∀ y < C.varCount + C.gates.length,
      (y = C.varCount + (h - 1) →
        evalWire C' z y = xor (evalWire C z w) (evalWire C z u)) ∧
      (y ≠ C.varCount + (h - 1) →
        evalWire C' z y = evalWire C z (bubbleWireInv C.varCount g h y)) := by
    intro z y
    induction y using Nat.strongRecOn with
    | ind y ih =>
        intro hy
        by_cases hyn : y < C.varCount
        · refine ⟨by omega, fun _ => ?_⟩
          have hinv : bubbleWireInv C.varCount g h y = y := by
            dsimp only [bubbleWireInv]
            have hlt : y < C.varCount + g := by omega
            simp only [hlt, ↓reduceIte]
          rw [hinv, evalWire_input C' z hyn, evalWire_input C z hyn]
        · set t := y - C.varCount
          have ht : t < C.gates.length := by omega
          have ht' : t < C'.gates.length := by omega
          have hy_eq : y = C.varCount + t := by omega
          have hlookup_bw : ∀ x, x < C.varCount + C.gates.length →
              x ≠ C.varCount + g → bubbleWire C.varCount g h x < y →
              evalWire C' z (bubbleWire C.varCount g h x) = evalWire C z x := by
            intro x hxl hxn hlt_y
            have hne_h1 : bubbleWire C.varCount g h x ≠ C.varCount + (h - 1) := by
              intro hEq
              have h2 := congrArg (bubbleWireInv C.varCount g h) hEq
              rw [bubbleWireInv_bubbleWire hgh] at h2
              have h3 : bubbleWireInv C.varCount g h (C.varCount + (h - 1)) = C.varCount + g := by
                dsimp only [bubbleWireInv]
                have ha : ¬ (C.varCount + (h - 1) < C.varCount + g) := by omega
                simp [ha]
              rw [h3] at h2; exact hxn h2
            have hrec := (ih (bubbleWire C.varCount g h x) hlt_y (hbw_lt x hxl)).2 hne_h1
            rwa [bubbleWireInv_bubbleWire hgh] at hrec
          by_cases h3 : t = h - 1
          · refine ⟨fun _ => ?_, fun hne => absurd (by omega) hne⟩
            have hget_t : C'.gates[t]'ht' = ⟨B2Op.xorOp, w, bubbleWire C.varCount g h u⟩ := by
              have h1 : C'.gates[t]'ht' = C'.gates[h - 1]'(by omega) := by congr 1
              exact h1.trans (hget'_h1 (by omega))
            rw [hy_eq, ← hvc', evalWire_gate hwf' z ht', hget_t]
            have hw_eq : evalWire C' z w = evalWire C z w := by
              have h1 := hlookup_bw w (by omega) (by omega) (by
                dsimp only [bubbleWire]; simp only [hw_lt, ↓reduceIte]; omega)
              dsimp only [bubbleWire] at h1; simp only [hw_lt, ↓reduceIte] at h1; exact h1
            have hu_eq : evalWire C' z (bubbleWire C.varCount g h u) = evalWire C z u :=
              hlookup_bw u (by omega) hu_ne_g (by omega)
            rw [hw_eq, hu_eq]; dsimp only
            cases evalWire C z w <;> cases evalWire C z u <;> decide
          · refine ⟨fun he => absurd (by omega) h3, fun _ => ?_⟩
            rw [hy_eq, ← hvc', evalWire_gate hwf' z ht', hvc', bubbleWireInv_add]
            by_cases h1 : t < g
            · rw [hget'_lt ht' h1]; simp only [bubbleGateInv, h1, ↓reduceIte]
              rw [evalWire_gate hwf z ht]
              have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
              have hl_eq : evalWire C' z (C.gates[t]'ht).lhs = evalWire C z (C.gates[t]'ht).lhs := by
                have h0 := (ih (C.gates[t]'ht).lhs (by omega) (by omega)).2 (by omega)
                have hinv : bubbleWireInv C.varCount g h (C.gates[t]'ht).lhs = (C.gates[t]'ht).lhs := by
                  dsimp only [bubbleWireInv]
                  have hlt : (C.gates[t]'ht).lhs < C.varCount + g := by omega
                  simp only [hlt, ↓reduceIte]
                rwa [hinv] at h0
              have hr_eq : evalWire C' z (C.gates[t]'ht).rhs = evalWire C z (C.gates[t]'ht).rhs := by
                have h0 := (ih (C.gates[t]'ht).rhs (by omega) (by omega)).2 (by omega)
                have hinv : bubbleWireInv C.varCount g h (C.gates[t]'ht).rhs = (C.gates[t]'ht).rhs := by
                  dsimp only [bubbleWireInv]
                  have hlt : (C.gates[t]'ht).rhs < C.varCount + g := by omega
                  simp only [hlt, ↓reduceIte]
                rwa [hinv] at h0
              rw [hl_eq, hr_eq]
            · by_cases h2 : t < h - 1
              · rw [hget'_mid ht' h1 h2]; simp only [mapGateWires, bubbleGateInv, h1, h2, ↓reduceIte]
                have ht1 : t + 1 < C.gates.length := by omega
                rw [evalWire_gate hwf z ht1]
                have hwf1 := hwf.2 ⟨t + 1, ht1⟩; dsimp only at hwf1
                have hne1 := honly_h (t + 1) ht1 (by omega)
                have hbw_pin : ∀ x, x < C.varCount + (t + 1) → x ≠ C.varCount + g →
                    bubbleWire C.varCount g h x < y := by
                  intro x hxl hxn; dsimp only [bubbleWire]
                  by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
                  · omega
                  · simp only [hxn, ↓reduceIte]
                    have hb : x < C.varCount + h := by omega
                    simp only [hb, ↓reduceIte]; omega
                rw [hlookup_bw _ (by omega) hne1.1 (hbw_pin _ hwf1.1 hne1.1),
                  hlookup_bw _ (by omega) hne1.2 (hbw_pin _ hwf1.2 hne1.2)]
              · by_cases h4 : t = h
                · have hget_t : C'.gates[t]'ht' =
                      ⟨if d_tot then B2Op.xnorOp else B2Op.xorOp, C.varCount + (h - 1), i⟩ := by
                    have h0 : C'.gates[t]'ht' = C'.gates[h]'(by omega) := by congr 1
                    exact h0.trans (hget'_h (by omega))
                  rw [hget_t]; simp only [bubbleGateInv, h1, h2, h3, ↓reduceIte]
                  have hmid : evalWire C' z (C.varCount + (h - 1)) =
                      xor (evalWire C z w) (evalWire C z u) :=
                    (ih (C.varCount + (h - 1)) (by omega) (by omega)).1 rfl
                  have hi_eq : evalWire C' z i = evalWire C z i := by
                    rw [evalWire_input C' z hiN, evalWire_input C z hiN]
                  rw [h4, hmid, hi_eq, evalWire_gate hwf z hh]
                  have hgv := evalWire_gate hwf z hg
                  have hxg := eval_of_isLinearXor hxor_g
                  have hxh := eval_of_isLinearXor hxor_h
                  rw [hxh _ _]
                  have hpin_h : xor (evalWire C z (C.gates[h]'hh).lhs) (evalWire C z (C.gates[h]'hh).rhs) =
                      xor (evalWire C z (C.varCount + g)) (evalWire C z u) := by
                    rcases hh_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
                    · rw [hl, hr]
                    · rw [hl, hr, Bool.xor_comm]
                  have hpin_g : xor (evalWire C z (C.gates[g]'hg).lhs) (evalWire C z (C.gates[g]'hg).rhs) =
                      xor (evalWire C z i) (evalWire C z w) := by
                    rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩
                    · rw [hl, hr]
                    · rw [hl, hr, Bool.xor_comm]
                  rw [hpin_h, hgv, hxg _ _, hpin_g]
                  have hbool : ∀ a b c d e : Bool,
                      (if xor d e then B2Op.xnorOp else B2Op.xorOp).eval (xor b c) a =
                      xor (xor (xor (xor a b) d) c) e := by decide
                  exact hbool _ _ _ _ _
                · rw [hget'_gt ht' h1 h2 h3 h4]
                  simp only [mapGateWires, bubbleGateInv, h1, h2, h3, ↓reduceIte]
                  rw [evalWire_gate hwf z ht]
                  have hwf1 := hwf.2 ⟨t, ht⟩; dsimp only at hwf1
                  have hne1 := honly_h t ht h4
                  have hbw_pin : ∀ x, x < C.varCount + t → bubbleWire C.varCount g h x < y := by
                    intro x hxl; dsimp only [bubbleWire]
                    by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
                    · omega
                    · by_cases hb : x = C.varCount + g <;> simp only [hb, ↓reduceIte]
                      · omega
                      · by_cases hc : x < C.varCount + h <;> simp only [hc, ↓reduceIte] <;> omega
                  rw [hlookup_bw _ (by omega) hne1.1 (hbw_pin _ hwf1.1),
                    hlookup_bw _ (by omega) hne1.2 (hbw_pin _ hwf1.2)]
  have hev' : ∀ z, z.length = C.varCount → C'.eval z = C.eval z := by
    intro z _
    rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
    have hco := hwf.1
    dsimp only [C', bubbleXorPush]
    cases ho : C.out with
    | const b => rfl
    | wire w0 neg =>
        rw [ho] at hco
        have hw0 : w0 < C.varCount + C.gates.length := of_decide_eq_true hco
        have hne_w0 : w0 ≠ C.varCount + g := fun h0 => hout_ne_g neg (by rw [ho, h0])
        have hne_h1 : bubbleWire C.varCount g h w0 ≠ C.varCount + (h - 1) := by
          intro hEq
          have h2 := congrArg (bubbleWireInv C.varCount g h) hEq
          rw [bubbleWireInv_bubbleWire hgh] at h2
          have h3 : bubbleWireInv C.varCount g h (C.varCount + (h - 1)) = C.varCount + g := by
            dsimp only [bubbleWireInv]
            have ha : ¬ (C.varCount + (h - 1) < C.varCount + g) := by omega
            simp [ha]
          rw [h3] at h2; exact hne_w0 h2
        dsimp only [mapOutWires]
        change xor (evalWire C' z (bubbleWire C.varCount g h w0)) neg = xor (evalWire C z w0) neg
        rw [(hev_wire z (bubbleWire C.varCount g h w0) (hbw_lt w0 hw0)).2 hne_h1,
          bubbleWireInv_bubbleWire hgh]
  -- `C'.Reduced` proof: non-degenerate, `lhs ≠ rhs`, and `wireUses > 0` for every gate.
  have hred_op_nd : ∀ t (ht : t < C'.gates.length), (C'.gates[t]'ht).op.isDegenerate = false := by
    intro t ht
    by_cases h1 : t < g
    · rw [hget'_lt ht h1]; exact (hred t (by omega)).1
    · by_cases h2 : t < h - 1
      · rw [hget'_mid ht h1 h2]; exact (hred (t + 1) (by omega)).1
      · by_cases h3 : t = h - 1
        · subst h3; rw [hget'_h1 ht]; dsimp only; decide
        · by_cases h4 : t = h
          · subst h4; rw [hget'_h ht]; dsimp only; cases d_tot <;> decide
          · rw [hget'_gt ht h1 h2 h3 h4]; exact (hred t (by omega)).1
  have hred' : C'.Reduced := by
    intro t ht
    refine ⟨hred_op_nd t ht, ?_, ?_⟩
    · by_cases h1 : t < g
      · rw [hget'_lt ht h1]; exact (hred t (by omega)).2.1
      · by_cases h2 : t < h - 1
        · rw [hget'_mid ht h1 h2]; dsimp only [mapGateWires]
          intro hEq; exact (hred (t + 1) (by omega)).2.1 (bubbleWire_injective hgh hEq)
        · by_cases h3 : t = h - 1
          · subst h3; rw [hget'_h1 ht]; dsimp only
            intro hEq
            have hbw_w : bubbleWire C.varCount g h w = w := by
              dsimp only [bubbleWire]; simp only [hw_lt, ↓reduceIte]
            rw [← hbw_w] at hEq
            exact hu_ne_w (bubbleWire_injective hgh hEq).symm
          · by_cases h4 : t = h
            · subst h4; rw [hget'_h ht]; dsimp only; omega
            · rw [hget'_gt ht h1 h2 h3 h4]; dsimp only [mapGateWires]
              intro hEq; exact (hred t (by omega)).2.1 (bubbleWire_injective hgh hEq)
    · -- Every gate wire in `C'` has `wireUses > 0`.
      have hpos_of_gate : ∀ q (hq : q < C'.gates.length),
          ((C'.gates[q]'hq).lhs = C'.varCount + t ∨ (C'.gates[q]'hq).rhs = C'.varCount + t) →
          0 < wireUses C' (C'.varCount + t) := by
        intro q hq hreads
        dsimp only [wireUses]
        have hmem : ((if (C'.gates[q]'hq).lhs = C'.varCount + t then 1 else 0) +
            (if (C'.gates[q]'hq).rhs = C'.varCount + t then 1 else 0)) ∈
            C'.gates.map fun g0 =>
              (if g0.lhs = C'.varCount + t then 1 else 0) + (if g0.rhs = C'.varCount + t then 1 else 0) :=
          List.mem_map.mpr ⟨C'.gates[q]'hq, List.getElem_mem hq, rfl⟩
        have hle := List.le_sum_of_mem hmem
        rcases hreads with hl | hr
        · simp only [hl, ↓reduceIte] at hle; omega
        · simp only [hr, ↓reduceIte] at hle; omega
      by_cases h3 : t = h - 1
      · subst h3
        refine hpos_of_gate h (by omega) ?_
        rw [hget'_h (by omega)]; left; exact hvc'.symm ▸ rfl
      · set t0 := bubbleGateInv g h t
        have ht0 : t0 < C.gates.length := by
          dsimp only [t0, bubbleGateInv]
          by_cases h1 : t < g <;> simp only [h1, ↓reduceIte]
          · omega
          · by_cases h2 : t < h - 1 <;> simp only [h2, ↓reduceIte]
            · omega
            · simp only [h3, ↓reduceIte]; omega
        have hbw_t0 : bubbleWire C.varCount g h (C.varCount + t0) = C'.varCount + t := by
          rw [hvc', ← bubbleWireInv_add]; exact bubbleWire_bubbleWireInv hgh (C.varCount + t)
        have hpos0 := (hred t0 ht0).2.2
        have hgt0 := wireUses_eq_gateRefCount_add_out hred (C.varCount + t0)
        by_cases hout0 : match C.out with | .const _ => false | .wire idx _ => decide (idx = C.varCount + t0)
        · cases ho : C.out with
          | const _ => rw [ho] at hout0; cases hout0
          | wire idx neg =>
              rw [ho] at hout0
              have hidx : idx = C.varCount + t0 := of_decide_eq_true hout0
              dsimp only [wireUses]
              have ho' : C'.out = .wire (C'.varCount + t) neg := by
                change mapOutWires (bubbleWire C.varCount g h) C.out = _
                rw [ho, hidx, mapOutWires, hbw_t0]
              rw [ho']; simp
        · have href0 : 0 < gateRefCount C (C.varCount + t0) := by
            cases ho : C.out with
            | const _ => rw [ho] at hgt0; simp at hgt0; omega
            | wire idx neg =>
                rw [ho] at hout0 hgt0
                have hne_o : idx ≠ C.varCount + t0 := by
                  intro hEq; rw [hEq] at hout0; simp at hout0
                simp [hne_o] at hgt0; omega
          rw [← wireRefGates_length] at href0
          cases hrl : wireRefGates C (C.varCount + t0) with
          | nil => rw [hrl] at href0; simp at href0
          | cons q qs =>
              obtain ⟨hq, hq_reads⟩ := mem_wireRefGates.mp (by rw [hrl]; exact List.mem_cons_self)
              by_cases hqg : q = g
              · have hq_reads_g : (C.gates[g]'hg).lhs = C.varCount + t0 ∨
                    (C.gates[g]'hg).rhs = C.varCount + t0 := by
                  have hge : C.gates[q]'hq = C.gates[g]'hg := by congr 1
                  rwa [← hge]
                have hw_eq : w = C.varCount + t0 := by
                  rcases hg_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
                    rcases hq_reads_g with h1 | h2 <;> omega
                refine hpos_of_gate (h - 1) (by omega) ?_
                rw [hget'_h1 (by omega)]; left
                have hbw_w : bubbleWire C.varCount g h w = w := by
                  dsimp only [bubbleWire]; simp only [hw_lt, ↓reduceIte]
                rw [← hbw_w, hw_eq, hbw_t0]
              · by_cases hqh : q = h
                · have hq_reads_h : (C.gates[h]'hh).lhs = C.varCount + t0 ∨
                      (C.gates[h]'hh).rhs = C.varCount + t0 := by
                    have hge : C.gates[q]'hq = C.gates[h]'hh := by congr 1
                    rwa [← hge]
                  have hne_t0g : t0 ≠ g := by
                    dsimp only [t0, bubbleGateInv]
                    by_cases h1 : t < g <;> simp only [h1, ↓reduceIte]
                    · omega
                    · by_cases h2 : t < h - 1 <;> simp only [h2, ↓reduceIte]
                      · omega
                      · simp only [h3, ↓reduceIte]; omega
                  have hu_eq : u = C.varCount + t0 := by
                    rcases hh_pins with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
                      rcases hq_reads_h with h1 | h2 <;> omega
                  refine hpos_of_gate (h - 1) (by omega) ?_
                  rw [hget'_h1 (by omega)]; right; rw [hu_eq, hbw_t0]
                · let q' := bubbleGate g h q
                  have hq' : q' < C'.gates.length := by
                    dsimp only [q', bubbleGate]
                    by_cases h1 : q < g <;> simp only [h1, ↓reduceIte]
                    · omega
                    · simp only [hqg, ↓reduceIte]
                      by_cases h2 : q < h <;> simp only [h2, ↓reduceIte] <;> omega
                  refine hpos_of_gate q' hq' ?_
                  by_cases h1 : q < g
                  · have hq'_eq : q' = q := by simp [q', bubbleGate, h1]
                    rw [hget'_lt hq' (by omega)]
                    have hget_q : C.gates[q']'(by omega) = C.gates[q]'hq := by congr 1
                    rw [hget_q]
                    have ht0_lt : C.varCount + t0 < C.varCount + g := by
                      have hwf_q := hwf.2 ⟨q, hq⟩; dsimp only at hwf_q
                      rcases hq_reads with hl | hr <;> omega
                    have hbw_eq : bubbleWire C.varCount g h (C.varCount + t0) = C.varCount + t0 := by
                      dsimp only [bubbleWire]; simp only [ht0_lt, ↓reduceIte]
                    rw [← hbw_t0, hbw_eq]; exact hq_reads
                  · by_cases h2 : q < h
                    · have hq'_eq : q' = q - 1 := by simp [q', bubbleGate, h1, hqg, h2]
                      rw [hget'_mid hq' (by omega) (by omega)]; dsimp only [mapGateWires]
                      have hget_q : C.gates[q' + 1]'(by omega) = C.gates[q]'hq := by congr 1; omega
                      rw [hget_q, ← hbw_t0]
                      rcases hq_reads with hl | hr
                      · left; rw [hl]
                      · right; rw [hr]
                    · have hq'_eq : q' = q := by simp [q', bubbleGate, h1, hqg, h2]
                      rw [hget'_gt hq' (by omega) (by omega) (by omega) (by omega)]; dsimp only [mapGateWires]
                      have hget_q : C.gates[q']'(by omega) = C.gates[q]'hq := by congr 1
                      rw [hget_q, ← hbw_t0]
                      rcases hq_reads with hl | hr
                      · left; rw [hl]
                      · right; rw [hr]
  -- Active-wire correspondence and `activeGateCount C' S ≤ activeGateCount C S`.
  have hact_g : isActiveWire C S (C.varCount + g) = true := by
    rw [isActiveWire_gate_nonDegenerate hwf S hg (hred g hg).1]
    rcases hg_pins with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [hl, isActiveWire_input C S hiN]; simp [hi]
    · rw [hr, isActiveWire_input C S hiN]; simp [hi]
  have hact_h : isActiveWire C S (C.varCount + h) = true := by
    rw [isActiveWire_gate_nonDegenerate hwf S hh (hred h hh).1]
    rcases hh_pins with ⟨hl, _⟩ | ⟨_, hr⟩
    · rw [hl, hact_g]; rfl
    · rw [hr, hact_g]; simp
  have hact_wire : ∀ y < C.varCount + C.gates.length,
      y ≠ C.varCount + (h - 1) →
      isActiveWire C' S y = isActiveWire C S (bubbleWireInv C.varCount g h y) := by
    intro y
    induction y using Nat.strongRecOn with
    | ind y ih =>
        intro hy hne_h1
        by_cases hyn : y < C.varCount
        · have hinv : bubbleWireInv C.varCount g h y = y := by
            dsimp only [bubbleWireInv]
            have hlt : y < C.varCount + g := by omega
            simp only [hlt, ↓reduceIte]
          rw [hinv, isActiveWire_input C' S hyn, isActiveWire_input C S hyn]
        · set t := y - C.varCount
          have ht : t < C.gates.length := by omega
          have ht' : t < C'.gates.length := by omega
          have hy_eq : y = C.varCount + t := by omega
          have h3 : t ≠ h - 1 := by omega
          have hact_bw : ∀ x, x < C.varCount + C.gates.length → x ≠ C.varCount + g →
              bubbleWire C.varCount g h x < y →
              isActiveWire C' S (bubbleWire C.varCount g h x) = isActiveWire C S x := by
            intro x hxl hxn hlt_y
            have hne_b : bubbleWire C.varCount g h x ≠ C.varCount + (h - 1) := by
              intro hEq
              have h2 := congrArg (bubbleWireInv C.varCount g h) hEq
              rw [bubbleWireInv_bubbleWire hgh] at h2
              have h3' : bubbleWireInv C.varCount g h (C.varCount + (h - 1)) = C.varCount + g := by
                dsimp only [bubbleWireInv]
                have ha : ¬ (C.varCount + (h - 1) < C.varCount + g) := by omega
                simp [ha]
              rw [h3'] at h2; exact hxn h2
            have hrec := ih (bubbleWire C.varCount g h x) hlt_y (hbw_lt x hxl) hne_b
            rwa [bubbleWireInv_bubbleWire hgh] at hrec
          rw [hy_eq, ← hvc', isActiveWire_gate_nonDegenerate hwf' S ht' (hred_op_nd t ht'),
            hvc', bubbleWireInv_add]
          by_cases h1 : t < g
          · rw [hget'_lt ht' h1]; simp only [bubbleGateInv, h1, ↓reduceIte]
            rw [isActiveWire_gate_nonDegenerate hwf S ht (hred t ht).1]
            have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
            have hl_eq : isActiveWire C' S (C.gates[t]'ht).lhs = isActiveWire C S (C.gates[t]'ht).lhs := by
              have h0 := ih (C.gates[t]'ht).lhs (by omega) (by omega) (by omega)
              have hinv : bubbleWireInv C.varCount g h (C.gates[t]'ht).lhs = (C.gates[t]'ht).lhs := by
                dsimp only [bubbleWireInv]
                have hlt : (C.gates[t]'ht).lhs < C.varCount + g := by omega
                simp only [hlt, ↓reduceIte]
              rwa [hinv] at h0
            have hr_eq : isActiveWire C' S (C.gates[t]'ht).rhs = isActiveWire C S (C.gates[t]'ht).rhs := by
              have h0 := ih (C.gates[t]'ht).rhs (by omega) (by omega) (by omega)
              have hinv : bubbleWireInv C.varCount g h (C.gates[t]'ht).rhs = (C.gates[t]'ht).rhs := by
                dsimp only [bubbleWireInv]
                have hlt : (C.gates[t]'ht).rhs < C.varCount + g := by omega
                simp only [hlt, ↓reduceIte]
              rwa [hinv] at h0
            rw [hl_eq, hr_eq]
          · by_cases h2 : t < h - 1
            · rw [hget'_mid ht' h1 h2]; simp only [mapGateWires, bubbleGateInv, h1, h2, ↓reduceIte]
              have ht1 : t + 1 < C.gates.length := by omega
              rw [isActiveWire_gate_nonDegenerate hwf S ht1 (hred (t + 1) ht1).1]
              have hwf1 := hwf.2 ⟨t + 1, ht1⟩; dsimp only at hwf1
              have hne1 := honly_h (t + 1) ht1 (by omega)
              have hbw_pin : ∀ x, x < C.varCount + (t + 1) → x ≠ C.varCount + g →
                  bubbleWire C.varCount g h x < y := by
                intro x hxl hxn; dsimp only [bubbleWire]
                by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
                · omega
                · simp only [hxn, ↓reduceIte]
                  have hb : x < C.varCount + h := by omega
                  simp only [hb, ↓reduceIte]; omega
              rw [hact_bw _ (by omega) hne1.1 (hbw_pin _ hwf1.1 hne1.1),
                hact_bw _ (by omega) hne1.2 (hbw_pin _ hwf1.2 hne1.2)]
            · by_cases h4 : t = h
              · have hget_t : C'.gates[t]'ht' =
                    ⟨if d_tot then B2Op.xnorOp else B2Op.xorOp, C.varCount + (h - 1), i⟩ := by
                  have h0 : C'.gates[t]'ht' = C'.gates[h]'(by omega) := by congr 1
                  exact h0.trans (hget'_h (by omega))
                rw [hget_t]; simp only [bubbleGateInv, h1, h2, h3, ↓reduceIte]
                rw [h4, isActiveWire_input C' S hiN]; simp [hi, hact_h]
              · rw [hget'_gt ht' h1 h2 h3 h4]
                simp only [mapGateWires, bubbleGateInv, h1, h2, h3, ↓reduceIte]
                rw [isActiveWire_gate_nonDegenerate hwf S ht (hred t ht).1]
                have hwf1 := hwf.2 ⟨t, ht⟩; dsimp only at hwf1
                have hne1 := honly_h t ht h4
                have hbw_pin : ∀ x, x < C.varCount + t → bubbleWire C.varCount g h x < y := by
                  intro x hxl; dsimp only [bubbleWire]
                  by_cases ha : x < C.varCount + g <;> simp only [ha, ↓reduceIte]
                  · omega
                  · by_cases hb : x = C.varCount + g <;> simp only [hb, ↓reduceIte]
                    · omega
                    · by_cases hc : x < C.varCount + h <;> simp only [hc, ↓reduceIte] <;> omega
                rw [hact_bw _ (by omega) hne1.1 (hbw_pin _ hwf1.1),
                  hact_bw _ (by omega) hne1.2 (hbw_pin _ hwf1.2)]
  have hact_le : activeGateCount C' S ≤ activeGateCount C S := by
    let order := (List.range C.gates.length).map (bubbleGateInv g h)
    have hbg_inv : ∀ t, bubbleGate g h (bubbleGateInv g h t) = t := by
      intro t
      have h1 := bubbleWire_bubbleWireInv (N := C.varCount) hgh (C.varCount + t)
      rw [bubbleWireInv_add, bubbleWire_add] at h1; omega
    have hbg_inv2 : ∀ t, bubbleGateInv g h (bubbleGate g h t) = t := by
      intro t
      have h1 := bubbleWireInv_bubbleWire (N := C.varCount) hgh (C.varCount + t)
      rw [bubbleWire_add, bubbleWireInv_add] at h1; omega
    have hnd_ord : order.Nodup := by
      dsimp only [order]
      refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
      have := congrArg (bubbleGate g h) hab; rwa [hbg_inv, hbg_inv] at this
    have hlen_ord : order.length = C.gates.length := by simp [order]
    have hmem_ord : ∀ x, x ∈ order ↔ x < C.gates.length := by
      intro x; dsimp only [order]; rw [List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' := List.mem_range.mp ht
        dsimp only [bubbleGateInv]
        by_cases h1 : t < g <;> simp only [h1, ↓reduceIte]
        · omega
        · by_cases h2 : t < h - 1 <;> simp only [h2, ↓reduceIte]
          · omega
          · by_cases h3 : t = h - 1 <;> simp only [h3, ↓reduceIte] <;> omega
      · intro hx
        refine ⟨bubbleGate g h x, List.mem_range.mpr ?_, hbg_inv2 x⟩
        dsimp only [bubbleGate]
        by_cases h1 : x < g <;> simp only [h1, ↓reduceIte]
        · omega
        · by_cases h2 : x = g <;> simp only [h2, ↓reduceIte]
          · omega
          · by_cases h3 : x < h <;> simp only [h3, ↓reduceIte] <;> omega
    have hperm : order.Perm (List.range C.gates.length) :=
      (List.perm_ext_iff_of_nodup hnd_ord List.nodup_range).mpr fun x => by
        rw [hmem_ord, List.mem_range]
    dsimp only [activeGateCount]; rw [hlen', hvc']
    have h1 : ((List.range C.gates.length).filter fun t => isActiveWire C' S (C.varCount + t)).length ≤
        ((List.range C.gates.length).filter fun t => isActiveWire C S (C.varCount + bubbleGateInv g h t)).length := by
      refine filter_length_le_of_imp _ _ _ fun t ht ha => ?_
      have ht' := List.mem_range.mp ht
      by_cases h3 : t = h - 1
      · subst h3
        have hinv : bubbleGateInv g h (h - 1) = g := by
          dsimp only [bubbleGateInv]
          have a1 : ¬ (h - 1 < g) := by omega
          simp [a1]
        rw [hinv]; exact hact_g
      · rw [hact_wire (C.varCount + t) (by omega) (by omega), bubbleWireInv_add] at ha; exact ha
    have h2 : ((List.range C.gates.length).filter fun t => isActiveWire C S (C.varCount + bubbleGateInv g h t)).length =
        (order.filter fun t0 => isActiveWire C S (C.varCount + t0)).length := by
      dsimp only [order]; rw [List.filter_map, List.length_map]; rfl
    have h3 : (order.filter fun t0 => isActiveWire C S (C.varCount + t0)).length =
        ((List.range C.gates.length).filter fun t0 => isActiveWire C S (C.varCount + t0)).length :=
      (hperm.filter _).length_eq
    omega
  -- Characterization of gates reading `i` in `C'`.
  have hbw_eq_i : ∀ x, bubbleWire C.varCount g h x = i ↔ x = i := by
    intro x
    have hbw_i : bubbleWire C.varCount g h i = i := by
      dsimp only [bubbleWire]
      have hlt : i < C.varCount + g := by omega
      simp only [hlt, ↓reduceIte]
    constructor
    · intro hx; rw [← hbw_i] at hx; exact bubbleWire_injective hgh hx
    · intro hx; subst hx; exact hbw_i
  refine ⟨hvc', hlen', hwf', hred', hev', hact_le, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t < g
    · rw [hget'_lt ht h1]
      have ha : t ≠ h := by omega
      have hb : t ≠ h - 1 := by omega
      have hinv : bubbleGateInv g h t = t := by simp [bubbleGateInv, h1]
      have htC : t < C.gates.length := by omega
      simp [ha, hb, hinv, htC]
    · by_cases h2 : t < h - 1
      · rw [hget'_mid ht h1 h2]
        have ha : t ≠ h := by omega
        have hb : t ≠ h - 1 := by omega
        have hinv : bubbleGateInv g h t = t + 1 := by simp [bubbleGateInv, h1, h2]
        have ht1 : t + 1 < C.gates.length := by omega
        simp [ha, hb, hinv, mapGateWires, hbw_eq_i, ht1]
      · by_cases h3 : t = h - 1
        · subst h3; rw [hget'_h1 ht]
          have hc : h - 1 ≠ h := by omega
          simp [hc, hw_ne_i, hbw_eq_i, hu_ne_i]
        · by_cases h4 : t = h
          · subst h4; rw [hget'_h ht]; simp
          · rw [hget'_gt ht h1 h2 h3 h4]
            have hinv : bubbleGateInv g h t = t := by simp [bubbleGateInv, h1, h2, h3]
            have htC : t < C.gates.length := by omega
            simp [h3, h4, hinv, mapGateWires, hbw_eq_i, htC]
  · intro t ht hreads
    refine ⟨fun hth => ?_, fun hne => ?_⟩
    · subst hth; rw [hget'_h ht]; dsimp only; cases d_tot <;> decide
    · have hne_h1 : t ≠ h - 1 := by
        intro h3; subst h3
        rw [hget'_h1 ht] at hreads
        rcases hreads with hl | hr
        · exact hw_ne_i hl
        · exact hu_ne_i ((hbw_eq_i u).mp hr)
      have ht0 : bubbleGateInv g h t < C.gates.length := by
        dsimp only [bubbleGateInv]
        by_cases h1 : t < g <;> simp only [h1, ↓reduceIte]
        · omega
        · by_cases h2 : t < h - 1 <;> simp only [h2, ↓reduceIte]
          · omega
          · by_cases h3 : t = h - 1 <;> simp only [h3, ↓reduceIte] <;> omega
      refine ⟨ht0, ?_⟩
      by_cases h1 : t < g
      · rw [hget'_lt ht h1]; simp [bubbleGateInv, h1]
      · by_cases h2 : t < h - 1
        · rw [hget'_mid ht h1 h2]; simp [bubbleGateInv, h1, h2, mapGateWires]
        · rw [hget'_gt ht h1 h2 hne_h1 hne]; simp [bubbleGateInv, h1, h2, hne_h1, mapGateWires]

/-- Follow unique `wireUses = 1` gate consumers from gate `u` for at most `fuel` steps, stopping at
the first split gate (`wireUses ≥ 2` or referenced by `C.out`). -/
def firstSplitPathFuel (C : B2Circuit) (u : Nat) : Nat → List Nat
  | 0 => [u]
  | fuel + 1 =>
      if wireUses C (C.varCount + u) = 1 then
        match wireRefGates C (C.varCount + u) with
        | [v] => u :: firstSplitPathFuel C v fuel
        | _ => [u]
      else [u]

/-- First-split path starting at gate `g` in `C`, bounded by `C.gates.length` steps. -/
def firstSplitPath (C : B2Circuit) (g : Nat) : List Nat :=
  firstSplitPathFuel C g C.gates.length

/-- `firstSplitPathFuel` is always nonempty. -/
theorem firstSplitPathFuel_ne_nil (C : B2Circuit) (u fuel : Nat) :
    firstSplitPathFuel C u fuel ≠ [] := by
  cases fuel with
  | zero => simp [firstSplitPathFuel]
  | succ fuel =>
      dsimp only [firstSplitPathFuel]
      split
      · split <;> simp
      · simp

/-- Structural specification of `firstSplitPathFuel` on a `WellFormed`, `Reduced` circuit. -/
theorem firstSplitPathFuel_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced) :
    ∀ (fuel u : Nat), u < C.gates.length → C.gates.length - u ≤ fuel →
      let P := firstSplitPathFuel C u fuel
      P ≠ [] ∧ P.head? = some u ∧ P.Pairwise (· < ·) ∧
      (∀ v ∈ P, v < C.gates.length) ∧
      (∀ t (ht : t + 1 < P.length),
        wireUses C (C.varCount + P[t]'(by omega)) = 1 ∧
        (∀ neg, C.out ≠ .wire (C.varCount + P[t]'(by omega)) neg) ∧
        wireRefGates C (C.varCount + P[t]'(by omega)) = [P[t + 1]'ht]) ∧
      (let s := P.getLastD u
       2 ≤ wireUses C (C.varCount + s) ∨ ∃ neg, C.out = .wire (C.varCount + s) neg) := by
  intro fuel
  induction fuel with
  | zero => intro u hu hle; omega
  | succ fuel ih =>
      intro u hu hle
      dsimp only [firstSplitPathFuel]
      by_cases hu1 : wireUses C (C.varCount + u) = 1
      · simp only [hu1, ↓reduceIte]
        have hgt := wireUses_eq_gateRefCount_add_out hred (C.varCount + u)
        have hrg_cases : wireRefGates C (C.varCount + u) = [] ∨
            (∃ v, wireRefGates C (C.varCount + u) = [v]) ∨
            2 ≤ (wireRefGates C (C.varCount + u)).length := by
          cases wireRefGates C (C.varCount + u) with
          | nil => exact Or.inl rfl
          | cons v vs =>
              cases vs with
              | nil => exact Or.inr (Or.inl ⟨v, rfl⟩)
              | cons _ _ => exact Or.inr (Or.inr (by simp))
        rcases hrg_cases with hrg | ⟨v, hrg⟩ | hlen
        · simp only [hrg]
          have hrc0 : gateRefCount C (C.varCount + u) = 0 := by rw [← wireRefGates_length, hrg]; rfl
          have hout : ∃ neg, C.out = .wire (C.varCount + u) neg := by
            cases ho : C.out with
            | const _ => rw [ho, hu1, hrc0] at hgt; simp at hgt
            | wire idx neg =>
                rw [ho, hu1, hrc0] at hgt; by_cases hEq : idx = C.varCount + u
                · exact ⟨neg, by rw [hEq]⟩
                · simp [hEq] at hgt
          refine ⟨by simp, rfl, List.pairwise_singleton _ _, fun v hv => by simp at hv; omega,
            fun t ht => by simp at ht, Or.inr hout⟩
        · simp only [hrg]
          have hv_mem : v ∈ wireRefGates C (C.varCount + u) := by rw [hrg]; exact List.mem_cons_self
          obtain ⟨hv, hv_reads⟩ := mem_wireRefGates.mp hv_mem
          have huv : u < v := by
            have hwf_v := hwf.2 ⟨v, hv⟩; dsimp only at hwf_v
            rcases hv_reads with hl | hr <;> omega
          have hout_ne : ∀ neg, C.out ≠ .wire (C.varCount + u) neg := by
            intro neg ho
            have hrc1 : gateRefCount C (C.varCount + u) = 1 := by rw [← wireRefGates_length, hrg]; rfl
            rw [ho, hu1, hrc1] at hgt; simp at hgt
          obtain ⟨hne_r, hhd_r, hpw_r, hlt_r, hadj_r, hlast_r⟩ := ih v hv (by omega)
          refine ⟨by simp, rfl, ?_, ?_, ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw_r⟩
            cases hp : firstSplitPathFuel C v fuel with
            | nil => exact absurd hp hne_r
            | cons w ws =>
                rw [hp] at hhd_r hpw_r hx
                simp only [List.head?_cons, Option.some.injEq] at hhd_r; subst hhd_r
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact huv
                · exact Nat.lt_trans huv ((List.pairwise_cons.mp hpw_r).1 x hmem)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hu
            · exact hlt_r x hmem
          · intro t ht
            cases t with
            | zero =>
                let R := firstSplitPathFuel C v fuel
                have h0_lt : 0 < R.length := List.length_pos_of_ne_nil hne_r
                have h1 : R[0]'h0_lt = v := by
                  have hget : R[0]? = some (R[0]'h0_lt) := List.getElem?_eq_getElem h0_lt
                  rw [← List.head?_eq_getElem?, hhd_r] at hget
                  exact (Option.some.inj hget).symm
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                change wireUses C (C.varCount + u) = 1 ∧
                  (∀ neg, C.out ≠ .wire (C.varCount + u) neg) ∧
                  wireRefGates C (C.varCount + u) = [R[0]'h0_lt]
                rw [h1]
                exact ⟨hu1, hout_ne, hrg⟩
            | succ t =>
                have ht' : t + 1 < (firstSplitPathFuel C v fuel).length := by simp at ht; omega
                exact hadj_r t ht'
          · have hgl : (u :: firstSplitPathFuel C v fuel).getLastD u =
                (firstSplitPathFuel C v fuel).getLastD v := by
              cases hp : firstSplitPathFuel C v fuel with
              | nil => exact absurd hp hne_r
              | cons w ws => simp [List.getLastD]
            rw [hgl]; exact hlast_r
        · rw [wireRefGates_length] at hlen; omega
      · simp only [hu1, ↓reduceIte]
        have hpos := (hred u hu).2.2
        refine ⟨by simp, rfl, List.pairwise_singleton _ _, fun v hv => by simp at hv; omega,
          fun t ht => by simp at ht, Or.inl (by simp; omega)⟩

/-- Separation along a single-consumer path `P` starting at the unique gate `g` reading input `j`:
no wire outside `{j} ∪ P[<t]` can see `j`, and if `P[t]` agrees on two inputs differing only at
`j`, then `C.eval` agrees as well. -/
theorem path_separates {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hjN : j < C.varCount) (hout_j : ∀ neg, C.out ≠ .wire j neg)
    {P : List Nat} (hne : P ≠ [])
    (hhead : wireRefGates C j = [P[0]'(List.length_pos_of_ne_nil hne)])
    (hpw : P.Pairwise (· < ·)) (hlt : ∀ v ∈ P, v < C.gates.length)
    (hadj : ∀ t (ht : t + 1 < P.length),
      (∀ neg, C.out ≠ .wire (C.varCount + P[t]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + P[t]'(by omega)) = [P[t + 1]'ht])
    {z₁ z₂ : Word} (hagree : ∀ r < C.varCount, r ≠ j → OracleCircuit.lookup z₁ r = OracleCircuit.lookup z₂ r)
    {t : Nat} (ht : t < P.length) :
    (∀ w < C.varCount + P[t]'ht, w ≠ j → (∀ m (hm : m < t), w ≠ C.varCount + P[m]'(by omega)) →
      evalWire C z₁ w = evalWire C z₂ w) ∧
    (evalWire C z₁ (C.varCount + P[t]'ht) = evalWire C z₂ (C.varCount + P[t]'ht) →
      (∀ w < C.varCount + C.gates.length, w ≠ j → (∀ m (hm : m < t), w ≠ C.varCount + P[m]'(by omega)) →
        evalWire C z₁ w = evalWire C z₂ w) ∧
      C.eval z₁ = C.eval z₂) := by
  have hmono : ∀ a b (ha : a < P.length) (hb : b < P.length), a < b → P[a]'ha < P[b]'hb :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw a b ha hb hab
  have hpart1 : ∀ w < C.varCount + P[t]'ht, w ≠ j →
      (∀ m (hm : m < t), w ≠ C.varCount + P[m]'(by omega)) → evalWire C z₁ w = evalWire C z₂ w := by
    intro w; induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw hne_j hne_P
        by_cases hwn : w < C.varCount
        · rw [evalWire_input C z₁ hwn, evalWire_input C z₂ hwn]; exact hagree w hwn hne_j
        · set q := w - C.varCount
          have hq : q < C.gates.length := by have := hlt (P[t]'ht) (List.getElem_mem ht); omega
          have hw_eq : w = C.varCount + q := by omega
          rw [hw_eq, evalWire_gate hwf z₁ hq, evalWire_gate hwf z₂ hq]
          have hwf_q := hwf.2 ⟨q, hq⟩; dsimp only at hwf_q
          have hpin : ∀ x, x < C.varCount + q → ((C.gates[q]'hq).lhs = x ∨ (C.gates[q]'hq).rhs = x) →
              evalWire C z₁ x = evalWire C z₂ x := by
            intro x hxl hreads
            refine ih x (by omega) (by omega) ?_ ?_
            · intro hxj; subst hxj
              have hm : q ∈ wireRefGates C x := mem_wireRefGates.mpr ⟨hq, hreads⟩
              rw [hhead] at hm; simp at hm
              cases t with
              | zero => omega
              | succ t' => exact hne_P 0 (by omega) (by omega)
            · intro m hm hxm; subst hxm
              have hm_mem : q ∈ wireRefGates C (C.varCount + P[m]'(by omega)) := mem_wireRefGates.mpr ⟨hq, hreads⟩
              rw [(hadj m (by omega)).2] at hm_mem; simp at hm_mem
              by_cases hm1 : m + 1 < t
              · exact hne_P (m + 1) hm1 (by omega)
              · have heq_t : m + 1 = t := by omega
                have hqt : q = P[t]'ht := by rw [hm_mem]; congr 1
                omega
          rw [hpin _ hwf_q.1 (Or.inl rfl), hpin _ hwf_q.2 (Or.inr rfl)]
  refine ⟨hpart1, fun heq_t => ?_⟩
  have hpart2 : ∀ w < C.varCount + C.gates.length, w ≠ j →
      (∀ m (hm : m < t), w ≠ C.varCount + P[m]'(by omega)) → evalWire C z₁ w = evalWire C z₂ w := by
    intro w; induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw hne_j hne_P
        by_cases hlt_t : w < C.varCount + P[t]'ht
        · exact hpart1 w hlt_t hne_j hne_P
        · by_cases heq_w : w = C.varCount + P[t]'ht
          · rw [heq_w]; exact heq_t
          · set q := w - C.varCount
            have hq : q < C.gates.length := by omega
            have hw_eq : w = C.varCount + q := by omega
            rw [hw_eq, evalWire_gate hwf z₁ hq, evalWire_gate hwf z₂ hq]
            have hwf_q := hwf.2 ⟨q, hq⟩; dsimp only at hwf_q
            have hpin : ∀ x, x < C.varCount + q → ((C.gates[q]'hq).lhs = x ∨ (C.gates[q]'hq).rhs = x) →
                evalWire C z₁ x = evalWire C z₂ x := by
              intro x hxl hreads
              refine ih x (by omega) (by omega) ?_ ?_
              · intro hxj; subst hxj
                have hm : q ∈ wireRefGates C x := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [hhead] at hm; simp at hm
                have hle0 : P[0]'(List.length_pos_of_ne_nil hne) ≤ P[t]'ht := by
                  cases t with
                  | zero => exact Nat.le_refl _
                  | succ t' => exact Nat.le_of_lt (hmono 0 (t' + 1) _ ht (by omega))
                omega
              · intro m hm hxm; subst hxm
                have hm_mem : q ∈ wireRefGates C (C.varCount + P[m]'(by omega)) := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [(hadj m (by omega)).2] at hm_mem; simp at hm_mem
                have hle1 : P[m + 1]'(by omega) ≤ P[t]'ht := by
                  by_cases he : m + 1 = t
                  · subst he; exact Nat.le_refl _
                  · exact Nat.le_of_lt (hmono (m + 1) t (by omega) ht (by omega))
                omega
            rw [hpin _ hwf_q.1 (Or.inl rfl), hpin _ hwf_q.2 (Or.inr rfl)]
  refine ⟨hpart2, ?_⟩
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
  have hco := hwf.1
  cases ho : C.out with
  | const _ => rfl
  | wire w0 neg =>
      rw [ho] at hco
      have hw0 : w0 < C.varCount + C.gates.length := of_decide_eq_true hco
      have hne_j : w0 ≠ j := fun h => hout_j neg (by rw [ho, h])
      have hne_P : ∀ m (hm : m < t), w0 ≠ C.varCount + P[m]'(by omega) := fun m hm h =>
        (hadj m (by omega)).1 neg (by rw [ho, h])
      dsimp only; rw [hpart2 w0 hw0 hne_j hne_P]

/-- Two-variable separation at a common gate `u = P₁[t₁] = P₂[t₂]` of two single-consumer paths:
if two inputs agree outside `{j, k}` and evaluate wire `C.varCount + u` identically, then
`C.eval` agrees on them. -/
theorem path_separates_pair {C : B2Circuit} (hwf : C.WellFormed)
    {j k : Nat} (hjN : j < C.varCount) (hkN : k < C.varCount)
    (hout_j : ∀ neg, C.out ≠ .wire j neg) (hout_k : ∀ neg, C.out ≠ .wire k neg)
    {P₁ P₂ : List Nat} (hne₁ : P₁ ≠ []) (hne₂ : P₂ ≠ [])
    (hhead₁ : wireRefGates C j = [P₁[0]'(List.length_pos_of_ne_nil hne₁)])
    (hhead₂ : wireRefGates C k = [P₂[0]'(List.length_pos_of_ne_nil hne₂)])
    (hpw₁ : P₁.Pairwise (· < ·)) (hpw₂ : P₂.Pairwise (· < ·))
    (hadj₁ : ∀ t (ht : t + 1 < P₁.length),
      (∀ neg, C.out ≠ .wire (C.varCount + P₁[t]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + P₁[t]'(by omega)) = [P₁[t + 1]'ht])
    (hadj₂ : ∀ t (ht : t + 1 < P₂.length),
      (∀ neg, C.out ≠ .wire (C.varCount + P₂[t]'(by omega)) neg) ∧
      wireRefGates C (C.varCount + P₂[t]'(by omega)) = [P₂[t + 1]'ht])
    {t₁ t₂ u : Nat} (ht₁ : t₁ < P₁.length) (ht₂ : t₂ < P₂.length)
    (hu₁ : P₁[t₁]'ht₁ = u) (hu₂ : P₂[t₂]'ht₂ = u)
    {z₁ z₂ : Word}
    (hagree : ∀ r < C.varCount, r ≠ j → r ≠ k → OracleCircuit.lookup z₁ r = OracleCircuit.lookup z₂ r)
    (heq_u : evalWire C z₁ (C.varCount + u) = evalWire C z₂ (C.varCount + u)) :
    C.eval z₁ = C.eval z₂ := by
  have hmono₁ : ∀ a b (ha : a < P₁.length) (hb : b < P₁.length), a < b → P₁[a]'ha < P₁[b]'hb :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw₁ a b ha hb hab
  have hmono₂ : ∀ a b (ha : a < P₂.length) (hb : b < P₂.length), a < b → P₂[a]'ha < P₂[b]'hb :=
    fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw₂ a b ha hb hab
  have hle_u1 : ∀ m (hm : m ≤ t₁), P₁[m]'(by omega) ≤ u := fun m hm => by
    by_cases h : m = t₁
    · subst h; omega
    · exact Nat.le_of_lt (by rw [← hu₁]; exact hmono₁ m t₁ (by omega) ht₁ (by omega))
  have hle_u2 : ∀ m (hm : m ≤ t₂), P₂[m]'(by omega) ≤ u := fun m hm => by
    by_cases h : m = t₂
    · subst h; omega
    · exact Nat.le_of_lt (by rw [← hu₂]; exact hmono₂ m t₂ (by omega) ht₂ (by omega))
  have hlt_u1 : ∀ m (hm : m < t₁), P₁[m]'(by omega) < u := fun m hm => by
    rw [← hu₁]; exact hmono₁ m t₁ (by omega) ht₁ hm
  have hlt_u2 : ∀ m (hm : m < t₂), P₂[m]'(by omega) < u := fun m hm => by
    rw [← hu₂]; exact hmono₂ m t₂ (by omega) ht₂ hm
  have hmain : ∀ w < C.varCount + C.gates.length,
      w ≠ j → w ≠ k →
      (∀ m (hm : m < t₁), w ≠ C.varCount + P₁[m]'(by omega)) →
      (∀ m (hm : m < t₂), w ≠ C.varCount + P₂[m]'(by omega)) →
      evalWire C z₁ w = evalWire C z₂ w := by
    intro w; induction w using Nat.strongRecOn with
    | ind w ih =>
        intro hw hne_j hne_k hne_1 hne_2
        by_cases hwn : w < C.varCount
        · rw [evalWire_input C z₁ hwn, evalWire_input C z₂ hwn]; exact hagree w hwn hne_j hne_k
        · by_cases hwu : w = C.varCount + u
          · rw [hwu]; exact heq_u
          · set q := w - C.varCount
            have hq : q < C.gates.length := by omega
            have hw_eq : w = C.varCount + q := by omega
            rw [hw_eq, evalWire_gate hwf z₁ hq, evalWire_gate hwf z₂ hq]
            have hwf_q := hwf.2 ⟨q, hq⟩; dsimp only at hwf_q
            have hpin : ∀ x, x < C.varCount + q → ((C.gates[q]'hq).lhs = x ∨ (C.gates[q]'hq).rhs = x) →
                evalWire C z₁ x = evalWire C z₂ x := by
              intro x hxl hreads
              refine ih x (by omega) (by omega) ?_ ?_ ?_ ?_
              · intro hxj; subst hxj
                have hm : q ∈ wireRefGates C x := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [hhead₁] at hm; simp at hm
                cases t₁ with
                | zero => omega
                | succ _ => exact hne_1 0 (by omega) (by omega)
              · intro hxk; subst hxk
                have hm : q ∈ wireRefGates C x := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [hhead₂] at hm; simp at hm
                cases t₂ with
                | zero => omega
                | succ _ => exact hne_2 0 (by omega) (by omega)
              · intro m hm hxm; subst hxm
                have hm_mem : q ∈ wireRefGates C (C.varCount + P₁[m]'(by omega)) := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [(hadj₁ m (by omega)).2] at hm_mem; simp at hm_mem
                by_cases hm1 : m + 1 < t₁
                · exact hne_1 (m + 1) hm1 (by omega)
                · have : m + 1 = t₁ := by omega
                  have : q = u := by rw [hm_mem, ← hu₁]; congr 1
                  omega
              · intro m hm hxm; subst hxm
                have hm_mem : q ∈ wireRefGates C (C.varCount + P₂[m]'(by omega)) := mem_wireRefGates.mpr ⟨hq, hreads⟩
                rw [(hadj₂ m (by omega)).2] at hm_mem; simp at hm_mem
                by_cases hm1 : m + 1 < t₂
                · exact hne_2 (m + 1) hm1 (by omega)
                · have : m + 1 = t₂ := by omega
                  have : q = u := by rw [hm_mem, ← hu₂]; congr 1
                  omega
            rw [hpin _ hwf_q.1 (Or.inl rfl), hpin _ hwf_q.2 (Or.inr rfl)]
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
  have hco := hwf.1
  cases ho : C.out with
  | const _ => rfl
  | wire w0 neg =>
      rw [ho] at hco
      have hw0 : w0 < C.varCount + C.gates.length := of_decide_eq_true hco
      have hne_j : w0 ≠ j := fun h => hout_j neg (by rw [ho, h])
      have hne_k : w0 ≠ k := fun h => hout_k neg (by rw [ho, h])
      have hne_1 : ∀ m (hm : m < t₁), w0 ≠ C.varCount + P₁[m]'(by omega) := fun m hm h =>
        (hadj₁ m (by omega)).1 neg (by rw [ho, h])
      have hne_2 : ∀ m (hm : m < t₂), w0 ≠ C.varCount + P₂[m]'(by omega) := fun m hm h =>
        (hadj₂ m (by omega)).1 neg (by rw [ho, h])
      have _ := hle_u1; have _ := hle_u2; have _ := hlt_u1; have _ := hlt_u2
      dsimp only; rw [hmain w0 hw0 hne_j hne_k hne_1 hne_2]

end PNP.Paul77
