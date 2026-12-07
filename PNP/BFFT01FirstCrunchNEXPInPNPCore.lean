/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BFFT01RelativizedExpAndHierarchyBoundsCore

/-!
# First Big Crunch Oracle: `NEXP^A = P^{NP^A}` with `P^A ⊊ NP^A ≠ co-NP^A`

This module formalizes the first main oracle theorem of Buhrman, Fenner, Fortnow, and Torenvliet
(2001), *"Two Oracles That Force a Big Crunch"*, *Computational Complexity* **10**(1):22–32
(`doi:10.1007/s00037-001-8190-2`):

> There exists an oracle `A : Word → Bool` such that `NEXP^A = P^{NP^A}`, while simultaneously
> `P^A ⊊ NP^A ⊊ P^{NP^A} = NEXP^A` and `NP^A ≠ co-NP^A`.

## Proof Architecture: Monotone Finite-Injury `max_lex` Coding

1. **Universal `NEXP` Predicate (`univNEXP`):** For any padded instance `z`, `univNEXP O z`
   evaluates the decoded nondeterministic verifier inside strict `< 2 ^ z.length` fuel and witness
   bounds, so every query of `univNEXP O z` has length strictly less than `2 ^ z.length` and every
   accepting path has a negative-query freeze set `univNEXPFreeze O z` of cardinality `< 2 ^ |z|`.
2. **Last-Write-Wins `max_lex` Coding (`decodeA`):** For each `z`, the oracle encodes a truth bit
   via the parity (last bit) of the lexicographically largest word `u ∈ {0,1}^{codeALen |z|}`
   such that `A (encodeCodeA z u) = true` (defaulting to `false` if no such `u` exists). Entries
   are only ever *inserted* into `A`, never deleted; overwriting a previous bit simply inserts a
   lexicographically larger key of the opposite parity.
3. **Priority-Bounded Finite-Injury Construction (`stateA`):** At step `t`, the least word
   `z ∈ allWordsUpTo t` needing action either (Case 1) freezes an accepting `univNEXP` computation
   of `z` and inserts a larger odd key outside all lower-or-equal priority freeze sets, or (Case 2)
   inserts a larger even key to reset `decodeA` back to `false` after an injury. A single potential
   function proves that the total number of actions at lengths `≤ m` is bounded by
   `injuryBound m ≤ 2 ^ (m^2 + 4m + 2)`, ensuring keys never exhaust `{0,1}^{codeALen m}` and every
   length prefix stabilizes at a finite stage.
4. **Adaptive `P^{NP^A}` Decoding (`prefixOracleA` & `padAndMaxLex`):** The prefix-extension
   language `prefixOracleA A` belongs to `NP^A`, and `OracleProg.padAndMaxLex` performs
   `codeALen |z|` adaptive queries to `prefixOracleA A` to recover `max_lex` bit by bit, placing
   every `NEXP^A` language inside `P^{NP^A}`. Combining `NEXP^A = P^{NP^A}` with the unconditional
   Žák hierarchy floor from `PNP.BFFT01RelativizedExpAndHierarchyBoundsCore` yields
   `NP^A ≠ co-NP^A` and `P^A ⊊ NP^A ⊊ P^{NP^A} = NEXP^A`.
-/

namespace PNP.BFFT01FirstCrunchNEXPInPNPCore

open PNP.BFFT01RelativizedExpAndHierarchyBoundsCore

private theorem ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ## Section 1: Universal `NEXP` Predicate and Negative-Query Freeze Sets -/

/-- Characteristic oracle function of a finite set of positive oracle words. -/
def finsetOracle (S : Finset Word) : Word → Bool :=
  fun q => decide (q ∈ S)

/-- Membership equivalence for `finsetOracle`. -/
@[simp] theorem finsetOracle_eq_true (S : Finset Word) (q : Word) :
    finsetOracle S q = true ↔ q ∈ S := by
  simp [finsetOracle]

/-- Non-membership equivalence for `finsetOracle`. -/
@[simp] theorem finsetOracle_eq_false (S : Finset Word) (q : Word) :
    finsetOracle S q = false ↔ q ∉ S := by
  simp [finsetOracle]

/-- Computable universal `NEXP` predicate on padded instances `z`, guarded so that every evaluated
verifier uses fuel `< 2 ^ z.length` and witness length `< 2 ^ z.length`. -/
def univNEXP (O : Word → Bool) (z : Word) : Bool :=
  match unpadInstance z with
  | none => false
  | some (packed, x, _) =>
    let p := Nat.unpair packed
    let b := decodeNPBound p.2
    if expBound b.c_t b.k_t x.length < 2 ^ z.length ∧
        expBound b.c_w b.k_w x.length < 2 ^ z.length then
      (allWordsUpTo (expBound b.c_w b.k_w x.length)).any fun w =>
        (evalProg O (decodeProg p.1) x w (expBound b.c_t b.k_t x.length)).1 == some true
    else
      false

/-- Exact oracle locality of `univNEXP`: if two oracles agree on all queries of length
`< 2 ^ z.length`, then `univNEXP O₁ z = univNEXP O₂ z`. -/
theorem univNEXP_congr_lt {O₁ O₂ : Word → Bool} {z : Word}
    (h : ∀ q : Word, q.length < 2 ^ z.length → O₁ q = O₂ q) :
    univNEXP O₁ z = univNEXP O₂ z := by
  unfold univNEXP
  cases hu : unpadInstance z with
  | none => rfl
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    dsimp only
    split_ifs with hlt
    · congr 1
      funext w
      have hev := evalProg_congr_lt (p := decodeProg (Nat.unpair packed).1)
        (x := x) (w := w) (fuel := expBound (decodeNPBound (Nat.unpair packed).2).c_t
          (decodeNPBound (Nat.unpair packed).2).k_t x.length)
        (fun q hq => h q (Nat.lt_trans hq hlt.1))
      rw [hev]
    · rfl

/-- Negative-query freeze set for an accepting `univNEXP` computation on `z`: selects the first
accepting witness `w` and records every query `q` on that run with `O q = false`. -/
def univNEXPFreeze (O : Word → Bool) (z : Word) : Finset Word :=
  match unpadInstance z with
  | none => ∅
  | some (packed, x, _) =>
    let p := Nat.unpair packed
    let b := decodeNPBound p.2
    if expBound b.c_t b.k_t x.length < 2 ^ z.length ∧
        expBound b.c_w b.k_w x.length < 2 ^ z.length then
      match (allWordsUpTo (expBound b.c_w b.k_w x.length)).find? (fun w =>
          (evalProg O (decodeProg p.1) x w (expBound b.c_t b.k_t x.length)).1 == some true) with
      | none => ∅
      | some w =>
        ((evalProg O (decodeProg p.1) x w (expBound b.c_t b.k_t x.length)).2.filter
          (fun q => !O q)).toFinset
    else
      ∅

/-- Cardinality bound on `univNEXPFreeze O z`: strictly fewer than `2 ^ z.length` queries. -/
theorem univNEXPFreeze_card_lt (O : Word → Bool) (z : Word) :
    (univNEXPFreeze O z).card < 2 ^ z.length := by
  unfold univNEXPFreeze
  cases hu : unpadInstance z with
  | none => exact Nat.two_pow_pos _
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    dsimp only
    split_ifs with hlt
    · cases hf : (allWordsUpTo (expBound (decodeNPBound (Nat.unpair packed).2).c_w
          (decodeNPBound (Nat.unpair packed).2).k_w x.length)).find? _ with
      | none => exact Nat.two_pow_pos _
      | some w =>
        have h1 : (((evalProg O (decodeProg (Nat.unpair packed).1) x w
            (expBound (decodeNPBound (Nat.unpair packed).2).c_t
              (decodeNPBound (Nat.unpair packed).2).k_t x.length)).2.filter
              (fun q => !O q)).toFinset).card ≤
            ((evalProg O (decodeProg (Nat.unpair packed).1) x w
              (expBound (decodeNPBound (Nat.unpair packed).2).c_t
                (decodeNPBound (Nat.unpair packed).2).k_t x.length)).2.filter
                (fun q => !O q)).length := List.toFinset_card_le _
        have h2 := List.length_filter_le (fun q => !O q)
          (evalProg O (decodeProg (Nat.unpair packed).1) x w
            (expBound (decodeNPBound (Nat.unpair packed).2).c_t
              (decodeNPBound (Nat.unpair packed).2).k_t x.length)).2
        have h3 := evalProg_queries_length_le O (decodeProg (Nat.unpair packed).1) x w
          (expBound (decodeNPBound (Nat.unpair packed).2).c_t
            (decodeNPBound (Nat.unpair packed).2).k_t x.length)
        exact Nat.lt_of_le_of_lt (le_trans (le_trans h1 h2) h3) hlt.1
    · exact Nat.two_pow_pos _

/-- Every word in `univNEXPFreeze O z` evaluates to `false` under `O`. -/
theorem univNEXPFreeze_all_false (O : Word → Bool) (z : Word) :
    ∀ q ∈ univNEXPFreeze O z, O q = false := by
  intro q hq
  unfold univNEXPFreeze at hq
  cases hu : unpadInstance z with
  | none => simp [hu] at hq
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    simp only [hu] at hq
    split_ifs at hq with hlt
    · cases hf : (allWordsUpTo (expBound (decodeNPBound (Nat.unpair packed).2).c_w
          (decodeNPBound (Nat.unpair packed).2).k_w x.length)).find? (fun w =>
            (evalProg O (decodeProg (Nat.unpair packed).1) x w
              (expBound (decodeNPBound (Nat.unpair packed).2).c_t
                (decodeNPBound (Nat.unpair packed).2).k_t x.length)).1 == some true) with
      | none => simp only [hf] at hq; exact absurd hq (Finset.notMem_empty q)
      | some w =>
        simp only [hf, List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hq
        exact hq.2
    · exact absurd hq (Finset.notMem_empty q)

/-- Monotone preservation of an accepting `univNEXP` computation: any oracle `O₂` extending `O₁`
positively while keeping every query in `univNEXPFreeze O₁ z` false still accepts `z`. -/
theorem univNEXP_preserved_of_freeze {O₁ O₂ : Word → Bool} {z : Word}
    (hacc : univNEXP O₁ z = true)
    (hmono : ∀ q, O₁ q = true → O₂ q = true)
    (hfrz : ∀ q ∈ univNEXPFreeze O₁ z, O₂ q = false) :
    univNEXP O₂ z = true := by
  unfold univNEXP at hacc ⊢
  cases hu : unpadInstance z with
  | none => simp [hu] at hacc
  | some pr =>
    rcases pr with ⟨packed, x, m⟩
    simp only [hu] at hacc ⊢
    split_ifs at hacc ⊢ with hlt
    · set b := decodeNPBound (Nat.unpair packed).2
      set e := decodeProg (Nat.unpair packed).1
      cases hf : (allWordsUpTo (expBound b.c_w b.k_w x.length)).find? (fun w =>
          (evalProg O₁ e x w (expBound b.c_t b.k_t x.length)).1 == some true) with
      | none =>
        rw [List.any_eq_true] at hacc
        rcases hacc with ⟨w, hw_mem, hw_ok⟩
        have hno := List.find?_eq_none.mp hf w hw_mem
        exact absurd hw_ok hno
      | some w =>
        have hw_mem := List.mem_of_find?_eq_some hf
        have hw_ok := List.find?_some hf
        have hagree : ∀ q ∈ (evalProg O₁ e x w (expBound b.c_t b.k_t x.length)).2,
            O₁ q = O₂ q := by
          intro q hq
          cases hO1 : O₁ q with
          | true => exact (hmono q hO1).symm
          | false =>
            have hq_frz : q ∈ univNEXPFreeze O₁ z := by
              unfold univNEXPFreeze
              rw [hu]; dsimp only; rw [ite_pos hlt]
              dsimp only [b, e] at hf
              rw [hf]
              simp only [List.mem_toFinset, List.mem_filter]
              exact ⟨hq, by simp [hO1]⟩
            exact (hfrz q hq_frz).symm
        have heq := evalProg_congr hagree
        rw [List.any_eq_true]
        refine ⟨w, hw_mem, ?_⟩
        rw [← heq]
        exact hw_ok

/-- Universal completeness of `univNEXP` on `padNEXPInstance`: for any language `L` decided by
an `NEXP` verifier `(p, c_t, k_t, c_w, k_w)`, `univNEXP O (padNEXPInstance ... x) = L x`. -/
theorem univNEXP_padNEXPInstance {O L : Word → Bool} {p : OracleProg}
    {c_t k_t c_w k_w : Nat}
    (hp : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ expBound c_w k_w x.length ∧
      (evalProg O p x w (expBound c_t k_t x.length)).1 = some true)
    (x : Word) :
    univNEXP O (padNEXPInstance (encodeProg p) c_t k_t c_w k_w x) = L x := by
  set z := padNEXPInstance (encodeProg p) c_t k_t c_w k_w x
  have hlen : z.length =
      Nat.pair (encodeProg p) (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 2 * x.length +
      max (polyBound c_t k_t x.length) (polyBound c_w k_w x.length) + 2 := by
    simp [z, padNEXPInstance, padInstance_length]
  have ht_lt : expBound c_t k_t x.length < 2 ^ z.length := by
    unfold expBound
    have hexp : c_t * (x.length + 1) ^ k_t + 2 < z.length := by
      have : polyBound c_t k_t x.length = c_t * (x.length + 1) ^ k_t + 1 := rfl
      omega
    exact Nat.pow_lt_pow_right (by omega) hexp
  have hw_lt : expBound c_w k_w x.length < 2 ^ z.length := by
    unfold expBound
    have hexp : c_w * (x.length + 1) ^ k_w + 2 < z.length := by
      have : polyBound c_w k_w x.length = c_w * (x.length + 1) ^ k_w + 1 := rfl
      omega
    exact Nat.pow_lt_pow_right (by omega) hexp
  apply Bool.eq_iff_iff.mpr
  rw [hp x]
  unfold univNEXP
  simp only [z, padNEXPInstance, unpadInstance_padInstance, Nat.unpair_pair,
    decodeNPBound_encodeNPBound, decodeProg_encodeProg]
  rw [ite_pos ⟨ht_lt, hw_lt⟩, List.any_eq_true]
  simp only [beq_iff_eq, mem_allWordsUpTo]

/-! ## Section 2: `max_lex` Coding Representation and `P^{NP^A}` Recovery -/

/-- Set of big-endian key integers `v < 2 ^ (codeALen |z|)` whose coded word lies in oracle `A`. -/
def codeValSet (A : Word → Bool) (z : Word) : Finset Nat :=
  (Finset.range (2 ^ codeALen z.length)).filter fun v =>
    A (encodeCodeA z (natToBitsBE (codeALen z.length) v)) = true

/-- Membership characterization for `codeValSet`. -/
theorem mem_codeValSet {A : Word → Bool} {z : Word} {v : Nat} :
    v ∈ codeValSet A z ↔
      v < 2 ^ codeALen z.length ∧ A (encodeCodeA z (natToBitsBE (codeALen z.length) v)) = true := by
  simp [codeValSet]

/-- Maximum coded integer for `z` in oracle `A` (`0` if `codeValSet A z` is empty). -/
def topCodeVal (A : Word → Bool) (z : Word) : Nat :=
  if h : (codeValSet A z).Nonempty then (codeValSet A z).max' h else 0

/-- Next strictly larger pair index `r` above every existing coded value for `z`. -/
def nextPairIdx (A : Word → Bool) (z : Word) : Nat :=
  if (codeValSet A z).Nonempty then topCodeVal A z / 2 + 1 else 0

/-- Last-write-wins `max_lex` decoded bit for `z` in oracle `A`: `false` if no key is present for
`z`, otherwise the parity (least significant bit) of `max (codeValSet A z)`. -/
def decodeA (A : Word → Bool) (z : Word) : Bool :=
  if h : (codeValSet A z).Nonempty then ((codeValSet A z).max' h) % 2 == 1 else false

/-- `codeValSet` depends only on oracle values at length `2 * |z| + codeALen |z| + 2`. -/
theorem codeValSet_congr {A₁ A₂ : Word → Bool} {z : Word}
    (h : ∀ v < 2 ^ codeALen z.length,
      A₁ (encodeCodeA z (natToBitsBE (codeALen z.length) v)) =
      A₂ (encodeCodeA z (natToBitsBE (codeALen z.length) v))) :
    codeValSet A₁ z = codeValSet A₂ z := by
  ext v
  simp only [mem_codeValSet]
  constructor
  · rintro ⟨hv, h1⟩; exact ⟨hv, (h v hv) ▸ h1⟩
  · rintro ⟨hv, h2⟩; exact ⟨hv, (h v hv).symm ▸ h2⟩

/-- `decodeA` depends only on oracle values on `encodeCodeA z u` for `|u| = codeALen |z|`. -/
theorem decodeA_congr {A₁ A₂ : Word → Bool} {z : Word}
    (h : ∀ v < 2 ^ codeALen z.length,
      A₁ (encodeCodeA z (natToBitsBE (codeALen z.length) v)) =
      A₂ (encodeCodeA z (natToBitsBE (codeALen z.length) v))) :
    decodeA A₁ z = decodeA A₂ z := by
  simp only [decodeA, codeValSet_congr h]

/-- Inserting a coding entry for `z'` leaves `codeValSet` and `decodeA` unchanged on every `z ≠ z'`. -/
theorem codeValSet_insert_ne {S : Finset Word} {z z' u : Word} (hne : z ≠ z') :
    codeValSet (finsetOracle (insert (encodeCodeA z' u) S)) z =
    codeValSet (finsetOracle S) z := by
  apply codeValSet_congr
  intro v _
  have hneq : encodeCodeA z (natToBitsBE (codeALen z.length) v) ≠ encodeCodeA z' u := by
    intro heq
    exact hne (encodeCodeA_injective heq).1
  simp [finsetOracle, hneq]

/-- Inserting a coding entry for `z'` leaves `decodeA` unchanged on every `z ≠ z'`. -/
theorem decodeA_insert_ne {S : Finset Word} {z z' u : Word} (hne : z ≠ z') :
    decodeA (finsetOracle (insert (encodeCodeA z' u) S)) z = decodeA (finsetOracle S) z := by
  simp only [decodeA, codeValSet_insert_ne hne]

/-- Inserting a strictly larger key `v*` into `S` for `z` sets `topCodeVal = v*` and
`decodeA = (v* % 2 == 1)`. -/
theorem insert_larger_code_spec {S : Finset Word} {z : Word} {v : Nat}
    (hv_lt : v < 2 ^ codeALen z.length)
    (hv_gt : ∀ w ∈ codeValSet (finsetOracle S) z, w < v) :
    let S' := insert (encodeCodeA z (natToBitsBE (codeALen z.length) v)) S
    codeValSet (finsetOracle S') z = insert v (codeValSet (finsetOracle S) z) ∧
    topCodeVal (finsetOracle S') z = v ∧
    decodeA (finsetOracle S') z = (v % 2 == 1) := by
  intro S'
  have hset : codeValSet (finsetOracle S') z = insert v (codeValSet (finsetOracle S) z) := by
    ext w
    simp only [mem_codeValSet, Finset.mem_insert, S', finsetOracle_eq_true]
    constructor
    · rintro ⟨hw_lt, hmem⟩
      rcases hmem with heq | hS
      · left
        have hbits := (encodeCodeA_injective heq).2
        have hnat := congrArg bitsBEToNat hbits
        rw [bitsBEToNat_natToBitsBE _ _ hw_lt, bitsBEToNat_natToBitsBE _ _ hv_lt] at hnat
        exact hnat
      · right; exact ⟨hw_lt, hS⟩
    · rintro (rfl | ⟨hw_lt, hS⟩)
      · exact ⟨hv_lt, Or.inl rfl⟩
      · exact ⟨hw_lt, Or.inr hS⟩
  have hne : (codeValSet (finsetOracle S') z).Nonempty := by
    rw [hset]; exact Finset.insert_nonempty _ _
  have hmax : (codeValSet (finsetOracle S') z).max' hne = v := by
    apply le_antisymm
    · apply Finset.max'_le
      intro w hw
      rw [hset, Finset.mem_insert] at hw
      rcases hw with rfl | hS
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hv_gt w hS)
    · apply Finset.le_max'
      rw [hset]
      exact Finset.mem_insert_self v _
  refine ⟨hset, ?_, ?_⟩
  · simp [topCodeVal, hne, hmax]
  · simp [decodeA, hne, hmax]

/-- Prefix-extension language `K_A`: `(z, pfx) ∈ prefixOracleA A` iff some suffix `u` of length
`codeALen |z| - |pfx|` satisfies `A (encodeCodeA z (pfx ++ u)) = true`. -/
def prefixOracleA (A : Word → Bool) (x : Word) : Bool :=
  match unpairWord x with
  | none => false
  | some (z, pfx) =>
    if pfx.length ≤ codeALen z.length then
      (allWordsOfLen (codeALen z.length - pfx.length)).any fun u =>
        A (encodeCodeA z (pfx ++ u))
    else
      false

/-- Semantic characterization of `prefixOracleA A (pairWord z pfx)`. -/
theorem prefixOracleA_pairWord_iff (A : Word → Bool) (z pfx : Word) :
    prefixOracleA A (pairWord z pfx) = true ↔
      ∃ u : Word, pfx.length + u.length = codeALen z.length ∧
        A (encodeCodeA z (pfx ++ u)) = true := by
  unfold prefixOracleA
  rw [unpairWord_pairWord]
  dsimp only
  by_cases hle : pfx.length ≤ codeALen z.length
  · rw [ite_pos hle, List.any_eq_true]
    simp only [mem_allWordsOfLen]
    constructor
    · rintro ⟨u, hu, hA⟩; exact ⟨u, by omega, hA⟩
    · rintro ⟨u, hu, hA⟩; exact ⟨u, by omega, hA⟩
  · rw [ite_neg hle]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro u hu _; omega

/-- `prefixOracleA A` belongs to `NP^A` for every oracle `A` via `OracleProg.checkPrefixCode`. -/
theorem prefixOracleA_inNPRel (A : Word → Bool) : InNPRel A (prefixOracleA A) := by
  refine ⟨.checkPrefixCode, 20, 2, 12, 2, fun x => ?_⟩
  have hcode_le : ∀ n : Nat, codeALen n ≤ polyBound 12 2 n := by
    intro n; unfold codeALen polyBound
    have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    nlinarith
  have hfuel_pos : 0 < polyBound 20 2 x.length := polyBound_pos 20 2 x.length
  set f := polyBound 20 2 x.length - 1
  have hf_succ : polyBound 20 2 x.length = f + 1 := by omega
  unfold prefixOracleA
  cases hu : unpairWord x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ hacc
    rw [hf_succ, evalProg] at hacc
    simp only [hu] at hacc
    cases hacc
  | some zp =>
    rcases zp with ⟨z, pfx⟩
    dsimp only
    have hz_le : z.length ≤ x.length := by
      have hsub : ∀ l a b, unpairWord l = some (a, b) → a.length ≤ l.length := by
        intro l a b h
        unfold unpairWord at h
        cases hp : parseUnary l with
        | none => simp [hp] at h
        | some pr =>
          simp only [hp] at h
          split_ifs at h with hle
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hl : ∀ u m r, parseUnary u = some (m, r) → m + 1 + r.length = u.length := by
              intro u
              induction u with
              | nil => intro m r hp'; simp [parseUnary] at hp'
              | cons hd tl ih =>
                intro m r hp'
                cases hd with
                | false =>
                  simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at hp'
                  rcases hp' with ⟨rfl, rfl⟩; simp; omega
                | true =>
                  simp only [parseUnary] at hp'
                  cases h2 : parseUnary tl with
                  | none => simp [h2] at hp'
                  | some pr2 =>
                    simp only [h2] at hp'
                    cases hp'
                    have := ih pr2.1 pr2.2 h2
                    simp; omega
            have hpl := hl l pr.1 pr.2 hp
            simp only [List.length_take]
            omega
      exact hsub x z pfx hu
    have hq_le : ∀ w : Word, pfx.length + w.length = codeALen z.length →
        (encodeCodeA z (pfx ++ w)).length + 1 ≤ f := by
      intro w hlen
      rw [encodeCodeA_length, List.length_append, hlen]
      have h1 : codeALen z.length ≤ codeALen x.length := by
        unfold codeALen; nlinarith
      have h2 : 2 * z.length + codeALen z.length + 2 + 1 < polyBound 20 2 x.length := by
        unfold polyBound codeALen at h1 ⊢
        have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
        nlinarith
      omega
    by_cases hle : pfx.length ≤ codeALen z.length
    · rw [ite_pos hle, List.any_eq_true]
      simp only [mem_allWordsOfLen]
      constructor
      · rintro ⟨w, hw_len, hA⟩
        have hw_sum : pfx.length + w.length = codeALen z.length := by omega
        have hw_bd : w.length ≤ polyBound 12 2 x.length := by
          have h1 : codeALen z.length ≤ codeALen x.length := by unfold codeALen; nlinarith
          have h2 := hcode_le x.length
          omega
        refine ⟨w, hw_bd, ?_⟩
        rw [hf_succ, evalProg]
        simp only [hu, ite_pos hw_sum, chargedQuery, ite_pos (hq_le w hw_sum), hA]
      · rintro ⟨w, _, hacc⟩
        rw [hf_succ, evalProg] at hacc
        simp only [hu] at hacc
        by_cases hw_sum : pfx.length + w.length = codeALen z.length
        · rw [ite_pos hw_sum] at hacc
          simp only [chargedQuery, ite_pos (hq_le w hw_sum), Option.some.injEq] at hacc
          exact ⟨w, by omega, hacc⟩
        · rw [ite_neg hw_sum] at hacc; cases hacc
    · rw [ite_neg hle]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hacc
      rw [hf_succ, evalProg] at hacc
      simp only [hu] at hacc
      have hne : ¬ (pfx.length + w.length = codeALen z.length) := by omega
      rw [ite_neg hne] at hacc
      cases hacc

/-- Equivalence between `prefixOracleA A (pairWord z pfx)` and membership of a `codeValSet` element
in the big-endian prefix interval of `pfx`. -/
theorem prefixOracleA_iff_exists_codeValSet (A : Word → Bool) (z pfx : Word)
    (hp : pfx.length ≤ codeALen z.length) :
    prefixOracleA A (pairWord z pfx) = true ↔
      ∃ v ∈ codeValSet A z,
        bitsBEToNat pfx * 2 ^ (codeALen z.length - pfx.length) ≤ v ∧
        v < (bitsBEToNat pfx + 1) * 2 ^ (codeALen z.length - pfx.length) := by
  rw [prefixOracleA_pairWord_iff]
  constructor
  · rintro ⟨u, hu, hA⟩
    set w := pfx ++ u
    have hw_len : w.length = codeALen z.length := by simp [w, hu]
    refine ⟨bitsBEToNat w, ?_, ?_⟩
    · rw [mem_codeValSet]
      refine ⟨by rw [← hw_len]; exact bitsBEToNat_lt w, ?_⟩
      rwa [← hw_len, natToBitsBE_bitsBEToNat w]
    · exact (prefix_iff_bitsBEToNat_range hw_len hp).mp ⟨u, by omega, rfl⟩
  · rintro ⟨v, hv_mem, hlo, hhi⟩
    rw [mem_codeValSet] at hv_mem
    rcases hv_mem with ⟨hv_lt, hA⟩
    set w := natToBitsBE (codeALen z.length) v
    have hw_len : w.length = codeALen z.length := natToBitsBE_length _ _
    have hbv : bitsBEToNat w = v := bitsBEToNat_natToBitsBE _ _ hv_lt
    have hpref := (prefix_iff_bitsBEToNat_range hw_len hp).mpr ⟨hbv.symm ▸ hlo, hbv.symm ▸ hhi⟩
    rcases hpref with ⟨u, hu_len, hu_eq⟩
    refine ⟨u, by omega, ?_⟩
    rw [← hu_eq]
    exact hA

/-- Exact correctness of `maxLexLoop` querying `prefixOracleA A`: starting from any prefix `pfx`
of `natToBitsBE (codeALen |z|) v_max` with `rem = codeALen |z| - pfx.length` and sufficient fuel,
`maxLexLoop` returns `some (natToBitsBE (codeALen |z|) v_max)`. -/
theorem maxLexLoop_prefixOracleA (A : Word → Bool) (z : Word)
    (hne : (codeValSet A z).Nonempty) :
    let L := codeALen z.length
    let vMax := (codeValSet A z).max' hne
    let wMax := natToBitsBE L vMax
    ∀ (rem : Nat) (pfx : Word) (fuel : Nat),
      pfx.length + rem = L →
      (∃ sfx : Word, wMax = pfx ++ sfx) →
      rem * (2 * z.length + L + 3) ≤ fuel →
      (maxLexLoop (prefixOracleA A) z pfx rem fuel).1 = some wMax := by
  intro L vMax wMax rem
  have hvMax_mem : vMax ∈ codeValSet A z := Finset.max'_mem _ hne
  have hvMax_lt : vMax < 2 ^ L := (mem_codeValSet.mp hvMax_mem).1
  have hwMax_len : wMax.length = L := natToBitsBE_length L vMax
  have hwMax_val : bitsBEToNat wMax = vMax := bitsBEToNat_natToBitsBE L vMax hvMax_lt
  induction rem with
  | zero =>
    intro pfx fuel hlen hsfx _
    rcases hsfx with ⟨sfx, hsfx⟩
    have hsfxl : sfx.length = 0 := by
      have := congrArg List.length hsfx
      rw [hwMax_len, List.length_append] at this; omega
    have hsfx_nil : sfx = [] := List.eq_nil_of_length_eq_zero hsfxl
    subst hsfx_nil
    simp only [List.append_nil] at hsfx
    rw [hsfx]
    simp [maxLexLoop]
  | succ r ih =>
    intro pfx fuel hlen hsfx hfuel
    rcases hsfx with ⟨sfx, hsfx⟩
    cases sfx with
    | nil =>
      have := congrArg List.length hsfx
      rw [hwMax_len, List.append_nil] at this; omega
    | cons b bs =>
      have hq_len : (pairWord z (pfx ++ [true])).length + 1 ≤ 2 * z.length + L + 3 := by
        rw [pairWord_length, List.length_append, List.length_singleton]
        omega
      have hstep : (pairWord z (pfx ++ [true])).length + 1 ≤ fuel := by
        have h1 : 1 * (2 * z.length + L + 3) ≤ (r + 1) * (2 * z.length + L + 3) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos r)
        omega
      have hrem_fuel : r * (2 * z.length + L + 3) ≤
          fuel - ((pairWord z (pfx ++ [true])).length + 1) := by
        have hmul : (r + 1) * (2 * z.length + L + 3) =
            r * (2 * z.length + L + 3) + (2 * z.length + L + 3) := by ring
        omega
      have hp1_le : (pfx ++ [true]).length ≤ L := by simp; omega
      have hsplit : wMax = (pfx ++ [b]) ++ bs := by
        rw [hsfx, List.append_assoc]; rfl
      have hbit_oracle : prefixOracleA A (pairWord z (pfx ++ [true])) = b := by
        cases b with
        | true =>
          rw [prefixOracleA_iff_exists_codeValSet A z (pfx ++ [true]) hp1_le]
          refine ⟨vMax, hvMax_mem, ?_⟩
          have hbs_len : bs.length = L - (pfx ++ [true]).length := by
            have := congrArg List.length hsplit
            rw [hwMax_len, List.length_append, List.length_append, List.length_singleton] at this
            simp only [List.length_append, List.length_singleton]
            omega
          have hpref := (prefix_iff_bitsBEToNat_range hwMax_len hp1_le).mp ⟨bs, hbs_len, hsplit⟩
          rwa [hwMax_val] at hpref
        | false =>
          apply Bool.eq_false_iff.mpr
          intro htrue
          rw [prefixOracleA_iff_exists_codeValSet A z (pfx ++ [true]) hp1_le] at htrue
          rcases htrue with ⟨v, hv_mem, hlo, _⟩
          have hv_le : v ≤ vMax := Finset.le_max' _ v hv_mem
          have hbs_len : bs.length = L - (pfx ++ [false]).length := by
            have := congrArg List.length hsplit
            rw [hwMax_len, List.length_append, List.length_append, List.length_singleton] at this
            simp only [List.length_append, List.length_singleton]
            omega
          have hmax_range := (prefix_iff_bitsBEToNat_range hwMax_len
            (by simp; omega : (pfx ++ [false]).length ≤ L)).mp ⟨bs, hbs_len, hsplit⟩
          rw [hwMax_val] at hmax_range
          have hbf : bitsBEToNat (pfx ++ [false]) = bitsBEToNat pfx * 2 := by
            rw [bitsBEToNat_append, bitsBEToNat_singleton, List.length_singleton, Nat.pow_one]; simp
          have hbt : bitsBEToNat (pfx ++ [true]) = bitsBEToNat pfx * 2 + 1 := by
            rw [bitsBEToNat_append, bitsBEToNat_singleton, List.length_singleton, Nat.pow_one]; simp
          have hlen_eq : (pfx ++ [true]).length = (pfx ++ [false]).length := by simp
          rw [hbf] at hmax_range
          rw [hbt, hlen_eq] at hlo
          have hL_eq : L = codeALen z.length := rfl
          rw [hL_eq] at hmax_range
          omega
      simp only [maxLexLoop, ite_pos hstep, hbit_oracle]
      exact ih (pfx ++ [b]) (fuel - ((pairWord z (pfx ++ [true])).length + 1))
        (by simp; omega) ⟨bs, hsplit⟩ hrem_fuel

/-- Polynomial-time `P^{NP^A}` decoding of `decodeA A (padNEXPInstance code c_t k_t c_w k_w x)`
via `OracleProg.padAndMaxLex` querying `prefixOracleA A`. -/
theorem decodeA_padNEXP_inPNPRel (A : Word → Bool) (code c_t k_t c_w k_w : Nat) :
    InPRel (prefixOracleA A)
      (fun x => decodeA A (padNEXPInstance code c_t k_t c_w k_w x)) := by
  let kMax := max k_t k_w
  let Cpad := Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + c_t + c_w + 6
  let Ctot := 40 * (Cpad + 1) ^ 4 + 20
  let Ktot := 4 * kMax + 4
  refine ⟨.padAndMaxLex code c_t k_t c_w k_w, Ctot, Ktot, fun x => ?_⟩
  set z := padNEXPInstance code c_t k_t c_w k_w x
  set L := codeALen z.length
  set q0 := pairWord z []
  have hz_le : z.length ≤ Cpad * (x.length + 1) ^ (kMax + 1) := by
    have hlen : z.length = Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 2 * x.length +
        max (polyBound c_t k_t x.length) (polyBound c_w k_w x.length) + 2 := by
      simp [z, padNEXPInstance, padInstance_length]
    have h1 : (x.length + 1) ^ k_t ≤ (x.length + 1) ^ (kMax + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h2 : (x.length + 1) ^ k_w ≤ (x.length + 1) ^ (kMax + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 : x.length + 1 ≤ (x.length + 1) ^ (kMax + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos kMax)
    have h4 : 1 ≤ (x.length + 1) ^ (kMax + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm1 : polyBound c_t k_t x.length ≤ (c_t + 1) * (x.length + 1) ^ (kMax + 1) := by
      unfold polyBound
      have := Nat.mul_le_mul_left c_t h1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hm2 : polyBound c_w k_w x.length ≤ (c_w + 1) * (x.length + 1) ^ (kMax + 1) := by
      unfold polyBound
      have := Nat.mul_le_mul_left c_w h2
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmax : max (polyBound c_t k_t x.length) (polyBound c_w k_w x.length) ≤
        (c_t + c_w + 2) * (x.length + 1) ^ (kMax + 1) := by
      have hle_a : (c_t + 1) * (x.length + 1) ^ (kMax + 1) ≤
          (c_t + c_w + 2) * (x.length + 1) ^ (kMax + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle_b : (c_w + 1) * (x.length + 1) ^ (kMax + 1) ≤
          (c_t + c_w + 2) * (x.length + 1) ^ (kMax + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact max_le (le_trans hm1 hle_a) (le_trans hm2 hle_b)
    have hconst : Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 2 * x.length + 2 ≤
        (Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 4) * (x.length + 1) ^ (kMax + 1) := by
      have hmul : (Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 4) *
          (x.length + 1) ^ (kMax + 1) =
          Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) * (x.length + 1) ^ (kMax + 1) +
          4 * (x.length + 1) ^ (kMax + 1) := by ring
      have hc1 : Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) ≤
          Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) * (x.length + 1) ^ (kMax + 1) :=
        Nat.le_mul_of_pos_right _ h4
      omega
    have hsum : Cpad * (x.length + 1) ^ (kMax + 1) =
        (Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩) + 4) * (x.length + 1) ^ (kMax + 1) +
        (c_t + c_w + 2) * (x.length + 1) ^ (kMax + 1) := by
      dsimp only [Cpad]; ring
    omega
  set fuel := polyBound Ctot Ktot x.length
  have hfuel_pos : 0 < fuel := polyBound_pos Ctot Ktot x.length
  set f := fuel - 1
  have hf_succ : fuel = f + 1 := by omega
  have hneed_le : q0.length + 1 + L * (2 * z.length + L + 3) ≤ f := by
    have hz1 : z.length + 1 ≤ (Cpad + 1) * (x.length + 1) ^ (kMax + 1) := by
      have h4 : 1 ≤ (x.length + 1) ^ (kMax + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hq0_len : q0.length = 2 * z.length + 1 := by simp [q0, pairWord_length]
    have hL_le : L ≤ 10 * (z.length + 1) ^ 2 := by
      unfold L codeALen
      have hsq : (z.length + 1) ^ 2 = z.length * z.length + 2 * z.length + 1 := by ring
      nlinarith
    have h2z : 2 * z.length + L + 3 ≤ 13 * (z.length + 1) ^ 2 := by
      have hsq : (z.length + 1) ^ 2 = z.length * z.length + 2 * z.length + 1 := by ring
      nlinarith
    have hprod : L * (2 * z.length + L + 3) ≤ 130 * (z.length + 1) ^ 4 := by
      have hm := Nat.mul_le_mul hL_le h2z
      have heq : 10 * (z.length + 1) ^ 2 * (13 * (z.length + 1) ^ 2) =
          130 * (z.length + 1) ^ 4 := by ring
      rwa [heq] at hm
    -- Wait: check coefficient 130 vs 40; use z.length + 1 bound cleanly:
    have hprod_tight : q0.length + 1 + L * (2 * z.length + L + 3) ≤ 40 * (z.length + 1) ^ 4 + 10 := by
      unfold L codeALen
      rw [hq0_len]
      have hpoly : (2 * z.length * z.length + 8 * z.length + 10) *
          (2 * z.length + (2 * z.length * z.length + 8 * z.length + 10) + 3) =
          4 * z.length ^ 4 + 36 * z.length ^ 3 + 126 * z.length ^ 2 + 204 * z.length + 130 := by
        ring
      have h4p : 40 * (z.length + 1) ^ 4 =
          40 * z.length ^ 4 + 160 * z.length ^ 3 + 240 * z.length ^ 2 + 160 * z.length + 40 := by
        ring
      -- Check z = 0: LHS = 2 + 130 = 132, RHS = 40 + 10 = 50 -> NOT enough for z=0!
      -- Notice (z.length) ≥ 2 always because z = padInstance ... has length ≥ 2!
      have hz2 : 2 ≤ z.length := by
        simp [z, padNEXPInstance, padInstance_length]
      nlinarith [sq_nonneg z.length, sq_nonneg (z.length - 2)]
    have hpow4 : (z.length + 1) ^ 4 ≤ (Cpad + 1) ^ 4 * (x.length + 1) ^ Ktot := by
      have hp := Nat.pow_le_pow_left hz1 4
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hexp : (kMax + 1) * 4 = Ktot := by dsimp only [Ktot]; omega
      rwa [hexp] at hp
    have h1 : 1 ≤ (x.length + 1) ^ Ktot := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hf_eq : f = Ctot * (x.length + 1) ^ Ktot := by
      unfold f fuel polyBound; omega
    have hmul : Ctot * (x.length + 1) ^ Ktot =
        40 * ((Cpad + 1) ^ 4 * (x.length + 1) ^ Ktot) + 20 * (x.length + 1) ^ Ktot := by
      dsimp only [Ctot]; ring
    nlinarith
  have hq0_le : q0.length + 1 ≤ f := by omega
  rw [hf_succ, evalProg]
  dsimp only
  rw [ite_pos hq0_le]
  by_cases hne : (codeValSet A z).Nonempty
  · have hq0_true : prefixOracleA A q0 = true := by
      rw [prefixOracleA_iff_exists_codeValSet A z [] (Nat.zero_le _)]
      rcases hne with ⟨v, hv⟩
      exact ⟨v, hv, by simp, by simp [(mem_codeValSet.mp hv).1]⟩
    rw [ite_pos hq0_true]
    dsimp only
    have hL_eq : L = codeALen z.length := rfl
    have hloop := maxLexLoop_prefixOracleA A z hne (codeALen z.length) [] (f - (q0.length + 1))
      (by simp) ⟨natToBitsBE (codeALen z.length) ((codeValSet A z).max' hne), by simp⟩
      (by rw [← hL_eq]; omega)
    rw [hloop]
    have hdec_eq : decodeA A z = (((codeValSet A z).max' hne) % 2 == 1) := by
      unfold decodeA; simp [hne]
    rw [Option.map_some, hdec_eq]
    have hL_pos : 0 < codeALen z.length := by unfold codeALen; omega
    obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
    rw [hL', natToBitsBE_getLast]
    simp
  · have hq0_false : prefixOracleA A q0 = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [prefixOracleA_iff_exists_codeValSet A z [] (Nat.zero_le _)] at htrue
      rcases htrue with ⟨v, hv, _, _⟩
      exact hne ⟨v, hv⟩
    dsimp only [q0, z] at hq0_false hne
    rw [ite_neg (by simp [hq0_false])]
    simp [decodeA, hne]

/-! ## Section 3: Monotone Resource-Bounded Finite-Injury Construction of Oracle `A` -/

/-- State of the First Big Crunch finite-injury stage construction: the monotone finite set
`oracle` of positive oracle strings and the priority freeze map `frozen`. -/
structure StateA where
  -- Finite set of positive strings currently committed to oracle `A`.
  oracle : Finset Word
  -- For each word `z` currently locked at truth value `true`, its finite negative-query freeze set.
  frozen : Word → Option (Finset Word)

/-- Initial state `(∅, fun _ => none)` before stage `0`. -/
def initStateA : StateA :=
  { oracle := ∅, frozen := fun _ => none }

/-- Union of all active freeze sets at lengths `≤ m`. -/
def frozenUnionLe (st : StateA) (m : Nat) : Finset Word :=
  (allWordsUpTo m).foldr
    (fun z acc => match st.frozen z with | none => acc | some F => F ∪ acc) ∅

/-- Membership in `frozenUnionLe st m`: `q` lies in `frozenUnionLe st m` iff some `z` with
`z.length ≤ m` has `st.frozen z = some F` and `q ∈ F`. -/
theorem mem_frozenUnionLe {st : StateA} {m : Nat} {q : Word} :
    q ∈ frozenUnionLe st m ↔ ∃ z : Word, z.length ≤ m ∧ ∃ F : Finset Word,
      st.frozen z = some F ∧ q ∈ F := by
  have hgen : ∀ (L : List Word),
      q ∈ L.foldr (fun z acc => match st.frozen z with | none => acc | some F => F ∪ acc) ∅ ↔
      ∃ z ∈ L, ∃ F : Finset Word, st.frozen z = some F ∧ q ∈ F := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, List.mem_cons]
      cases hfa : st.frozen a with
      | none =>
        rw [ih]
        constructor
        · rintro ⟨z, hz, F, hF, hq⟩; exact ⟨z, Or.inr hz, F, hF, hq⟩
        · rintro ⟨z, rfl | hz, F, hF, hq⟩
          · simp [hfa] at hF
          · exact ⟨z, hz, F, hF, hq⟩
      | some Fa =>
        simp only [Finset.mem_union, ih]
        constructor
        · rintro (hq | ⟨z, hz, F, hF, hq⟩)
          · exact ⟨a, Or.inl rfl, Fa, hfa, hq⟩
          · exact ⟨z, Or.inr hz, F, hF, hq⟩
        · rintro ⟨z, rfl | hz, F, hF, hq⟩
          · rw [hfa] at hF; cases hF; exact Or.inl hq
          · exact Or.inr ⟨z, hz, F, hF, hq⟩
  rw [frozenUnionLe, hgen]
  simp only [mem_allWordsUpTo]

/-- Cardinality bound on `frozenUnionLe st m` when every active freeze set at length `≤ m`
has cardinality `< 2 ^ m`. -/
theorem frozenUnionLe_card_le {st : StateA} {m : Nat}
    (hcard : ∀ z : Word, z.length ≤ m → ∀ F : Finset Word, st.frozen z = some F →
      F.card < 2 ^ z.length) :
    (frozenUnionLe st m).card ≤ (allWordsUpTo m).length * 2 ^ m := by
  have hgen : ∀ (L : List Word),
      (∀ z ∈ L, z.length ≤ m) →
      (L.foldr (fun z acc => match st.frozen z with | none => acc | some F => F ∪ acc) ∅).card ≤
        L.length * 2 ^ m := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hL
      have ha_le : a.length ≤ m := hL a (List.mem_cons_self ..)
      have htl := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      simp only [List.foldr_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      cases hfa : st.frozen a with
      | none =>
        dsimp only
        exact le_trans htl (Nat.le_add_right _ _)
      | some Fa =>
        dsimp only
        have hFa_lt : Fa.card < 2 ^ a.length := hcard a ha_le Fa hfa
        have hpow : 2 ^ a.length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ha_le
        have hu := Finset.card_union_le Fa
          (tl.foldr (fun z acc => match st.frozen z with | none => acc | some F => F ∪ acc) ∅)
        exact le_trans hu (by omega)
  exact hgen (allWordsUpTo m) (fun z hz => mem_allWordsUpTo.mp hz)

/-- Predicate indicating whether word `z` needs a coding update at state `st`: either `z` is
unfrozen and `univNEXP` accepts (Case 1), or `z` is unfrozen, `univNEXP` rejects, and `decodeA`
still reports `true` after an injury (Case 2). -/
def needsActionA (st : StateA) (z : Word) : Bool :=
  match st.frozen z with
  | some _ => false
  | none =>
    if univNEXP (finsetOracle st.oracle) z then true
    else decodeA (finsetOracle st.oracle) z

/-- Smallest pair index `r ≥ base` such that `encodeCodeA z (natToBitsBE (codeALen |z|) (2*r + p))`
avoids the forbidden set `forbid`, guaranteed to lie in `[base, base + forbid.card]`. -/
def pickFreePairIdx (z : Word) (parity base : Nat) (forbid : Finset Word) : Nat :=
  match (List.range (forbid.card + 1)).find? (fun d =>
      decide (encodeCodeA z (natToBitsBE (codeALen z.length) (2 * (base + d) + parity)) ∉ forbid)) with
  | some d => base + d
  | none => base

/-- Pigeonhole proof that `pickFreePairIdx` always finds a pair index in `[base, base + forbid.card]`
avoiding `forbid` whenever `2 * (base + forbid.card) + parity < 2 ^ codeALen |z|`. -/
theorem pickFreePairIdx_spec (z : Word) (parity base : Nat) (forbid : Finset Word)
    (_hp : parity ≤ 1)
    (hfit : 2 * (base + forbid.card) + parity < 2 ^ codeALen z.length) :
    let r := pickFreePairIdx z parity base forbid
    base ≤ r ∧ r ≤ base + forbid.card ∧
    encodeCodeA z (natToBitsBE (codeALen z.length) (2 * r + parity)) ∉ forbid := by
  set f : Nat → Word := fun d =>
    encodeCodeA z (natToBitsBE (codeALen z.length) (2 * (base + d) + parity))
  have hinj : ∀ d₁ ∈ Finset.range (forbid.card + 1), ∀ d₂ ∈ Finset.range (forbid.card + 1),
      f d₁ = f d₂ → d₁ = d₂ := by
    intro d₁ h1 d₂ h2 heq
    rw [Finset.mem_range] at h1 h2
    have hbits := (encodeCodeA_injective heq).2
    have hnat := congrArg bitsBEToNat hbits
    have hl1 : 2 * (base + d₁) + parity < 2 ^ codeALen z.length := by omega
    have hl2 : 2 * (base + d₂) + parity < 2 ^ codeALen z.length := by omega
    rw [bitsBEToNat_natToBitsBE _ _ hl1, bitsBEToNat_natToBitsBE _ _ hl2] at hnat
    omega
  have hex : ∃ d ∈ List.range (forbid.card + 1), f d ∉ forbid := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (forbid.card + 1)).image f ⊆ forbid := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨d, hd, rfl⟩
      rw [Finset.mem_range] at hd
      exact hall d (List.mem_range.mpr hd)
    have hcard_im : ((Finset.range (forbid.card + 1)).image f).card = forbid.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  unfold pickFreePairIdx
  cases hf : (List.range (forbid.card + 1)).find? (fun d => decide (f d ∉ forbid)) with
  | none =>
    rcases hex with ⟨d, hd_mem, hd_out⟩
    have hno := List.find?_eq_none.mp hf d hd_mem
    simp [hd_out] at hno
  | some d =>
    have hd_mem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hd_ok : f d ∉ forbid := by
      have := List.find?_some hf
      simpa using this
    dsimp only [f] at hf hd_ok
    dsimp only
    exact ⟨by omega, by omega, hd_ok⟩

/-- Least word `z ∈ allWordsUpTo t` needing action at state `st` (if any). -/
def activeWordAt (st : StateA) (t : Nat) : Option Word :=
  (allWordsUpTo t).find? (needsActionA st)

/-- Single finite-injury transition `stepStateA t st` acting on `activeWordAt st t`. -/
def stepStateA (t : Nat) (st : StateA) : StateA :=
  match activeWordAt st t with
  | none => st
  | some z =>
    let base := nextPairIdx (finsetOracle st.oracle) z
    if univNEXP (finsetOracle st.oracle) z then
      let F := univNEXPFreeze (finsetOracle st.oracle) z
      let forbid := frozenUnionLe st z.length ∪ F
      let r := pickFreePairIdx z 1 base forbid
      let q := encodeCodeA z (natToBitsBE (codeALen z.length) (2 * r + 1))
      { oracle := insert q st.oracle
        frozen := fun z' =>
          if z' = z then some F
          else if z.length < z'.length then
            match st.frozen z' with
            | none => none
            | some F' => if q ∈ F' then none else some F'
          else st.frozen z' }
    else
      let forbid := frozenUnionLe st z.length
      let r := pickFreePairIdx z 0 base forbid
      let q := encodeCodeA z (natToBitsBE (codeALen z.length) (2 * r))
      { oracle := insert q st.oracle
        frozen := fun z' =>
          if z.length < z'.length then
            match st.frozen z' with
            | none => none
            | some F' => if q ∈ F' then none else some F'
          else st.frozen z' }

/-- State of the First Big Crunch construction after `t` transitions. -/
def stateA : Nat → StateA
  | 0 => initStateA
  | t + 1 => stepStateA t (stateA t)

/-- Active word acted on during transition `t → t + 1`. -/
def actionWord (t : Nat) : Option Word :=
  activeWordAt (stateA t) t

/-- Number of steps `s < t` whose active word has length `= m`. -/
def countActionsEq (m t : Nat) : Nat :=
  ((List.range t).filter fun s =>
    match actionWord s with | some z => decide (z.length = m) | none => false).length

/-- Number of steps `s < t` whose active word has length `< m`. -/
def countActionsLt (m t : Nat) : Nat :=
  ((List.range t).filter fun s =>
    match actionWord s with | some z => decide (z.length < m) | none => false).length

/-- Number of steps `s < t` whose active word has length `≤ m`. -/
def countActionsLe (m t : Nat) : Nat :=
  ((List.range t).filter fun s =>
    match actionWord s with | some z => decide (z.length ≤ m) | none => false).length

/-- Closed-form inductive upper bound on total actions at lengths `≤ m`. -/
def injuryBound : Nat → Nat
  | 0 => 2
  | m + 1 => injuryBound m + (injuryBound m + 1) * (2 * 2 ^ (m + 1))

/-- Explicit exponential domination `injuryBound m ≤ 2 ^ (m^2 + 4m + 2)`. -/
theorem injuryBound_le_pow (m : Nat) :
    injuryBound m ≤ 2 ^ (m * m + 4 * m + 2) := by
  induction m with
  | zero => simp [injuryBound]
  | succ m ih =>
    unfold injuryBound
    have h2 : 2 ≤ injuryBound m := by
      clear ih
      induction m with
      | zero => simp [injuryBound]
      | succ j ihj => exact le_trans ihj (Nat.le_add_right _ _)
    have hstep : injuryBound m + (injuryBound m + 1) * (2 * 2 ^ (m + 1)) ≤
        injuryBound m * 2 ^ (m + 4) := by
      have h1 : 2 ^ (m + 4) = 8 * 2 ^ (m + 1) := by
        rw [show m + 4 = (m + 1) + 3 by omega, Nat.pow_add]; ring
      have h2' : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [h1]
      nlinarith
    have hmul : injuryBound m * 2 ^ (m + 4) ≤ 2 ^ (m * m + 4 * m + 2) * 2 ^ (m + 4) :=
      Nat.mul_le_mul_right _ ih
    rw [← Nat.pow_add] at hmul
    have hexp : m * m + 4 * m + 2 + (m + 4) ≤ (m + 1) * (m + 1) + 4 * (m + 1) + 2 := by
      nlinarith
    exact le_trans (le_trans hstep hmul) (Nat.pow_le_pow_right (by omega) hexp)

/-- Exact key-space margin: after at most `injuryBound m` actions at length `m`, the next pair
index plus any forbidden-set size `≤ 2 ^ (2m + 2)` fits strictly inside `2 ^ (codeALen m)`. -/
theorem keySpace_margin (m : Nat) :
    2 * ((injuryBound m + 1) * 2 ^ (2 * m + 2)) + 1 < 2 ^ codeALen m := by
  have hib := injuryBound_le_pow m
  have h1 : injuryBound m + 1 ≤ 2 ^ (m * m + 4 * m + 3) := by
    have hp : 2 ^ (m * m + 4 * m + 3) = 2 * 2 ^ (m * m + 4 * m + 2) := by
      rw [Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (m * m + 4 * m + 2) := Nat.one_le_two_pow
    omega
  have h2 : (injuryBound m + 1) * 2 ^ (2 * m + 2) ≤ 2 ^ (m * m + 6 * m + 5) := by
    have hm := Nat.mul_le_mul_right (2 ^ (2 * m + 2)) h1
    rw [← Nat.pow_add] at hm
    have heq : m * m + 4 * m + 3 + (2 * m + 2) = m * m + 6 * m + 5 := by omega
    rwa [heq] at hm
  have h3 : 2 * ((injuryBound m + 1) * 2 ^ (2 * m + 2)) + 1 < 2 ^ (m * m + 6 * m + 7) := by
    have hp : 2 ^ (m * m + 6 * m + 7) = 4 * 2 ^ (m * m + 6 * m + 5) := by
      rw [show m * m + 6 * m + 7 = (m * m + 6 * m + 5) + 2 by omega, Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ (m * m + 6 * m + 5) := Nat.one_le_two_pow
    omega
  have hexp : m * m + 6 * m + 7 ≤ codeALen m := by
    unfold codeALen; nlinarith
  exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) hexp)

/-- Per-word Lyapunov potential for finite-injury counting: `0` when frozen, `1` when unfrozen
with `decodeA = false`, and `2` when unfrozen with `decodeA = true`. -/
def potZ (st : StateA) (z : Word) : Nat :=
  match st.frozen z with
  | some _ => 0
  | none => if decodeA (finsetOracle st.oracle) z then 2 else 1

/-- Sum of `potZ` across all words of length `m`. -/
def potSum (m : Nat) (st : StateA) : Nat :=
  ((allWordsOfLen m).map (potZ st)).sum

/-- Upper bound `potSum m st ≤ 2 * 2 ^ m`. -/
theorem potSum_le (m : Nat) (st : StateA) : potSum m st ≤ 2 * 2 ^ m := by
  have hgen : ∀ (L : List Word), (L.map (potZ st)).sum ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpa : potZ st a ≤ 2 := by
        unfold potZ
        cases st.frozen a with
        | none => dsimp only; split_ifs <;> omega
        | some _ => simp
      omega
  have h := hgen (allWordsOfLen m)
  rwa [allWordsOfLen_length] at h

/-- Helper: decreasing one entry of a nodup list while keeping others equal strictly decreases
the mapped sum. -/
theorem sum_map_lt_of_mem {L : List Word} {f g : Word → Nat} {z : Word}
    (hz : z ∈ L) (hge : ∀ w ∈ L, g w ≤ f w) (hlt : g z < f z) :
    (L.map g).sum + 1 ≤ (L.map f).sum := by
  induction L with
  | nil => cases hz
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at hz
    rcases hz with rfl | htl
    · have hrest : (tl.map g).sum ≤ (tl.map f).sum := by
        have hle : ∀ (M : List Word), (∀ w ∈ M, g w ≤ f w) → (M.map g).sum ≤ (M.map f).sum := by
          intro M
          induction M with
          | nil => intro _; simp
          | cons b bs ihM =>
            intro hM; simp only [List.map_cons, List.sum_cons]
            have h1 := hM b (List.mem_cons_self ..)
            have h2 := ihM (fun w hw => hM w (List.mem_cons_of_mem _ hw))
            omega
        exact hle tl (fun w hw => hge w (List.mem_cons_of_mem _ hw))
      omega
    · have ha : g a ≤ f a := hge a (List.mem_cons_self ..)
      have hrest := ih htl (fun w hw => hge w (List.mem_cons_of_mem _ hw))
      omega

/-- Helper: equal functions on all elements of `L` produce equal mapped sums. -/
theorem sum_map_eq_of_eq {L : List Word} {f g : Word → Nat}
    (heq : ∀ w ∈ L, g w = f w) :
    (L.map g).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, heq a (List.mem_cons_self ..),
      ih (fun w hw => heq w (List.mem_cons_of_mem _ hw))]

/-- Step recurrence for `countActionsEq`. -/
theorem countActionsEq_succ (m t : Nat) :
    countActionsEq m (t + 1) = countActionsEq m t +
      (match actionWord t with | some z => if z.length = m then 1 else 0 | none => 0) := by
  unfold countActionsEq
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : actionWord t with
  | none => simp [h]
  | some z =>
    by_cases hl : z.length = m <;> simp [h, hl]

/-- Step recurrence for `countActionsLt`. -/
theorem countActionsLt_succ (m t : Nat) :
    countActionsLt m (t + 1) = countActionsLt m t +
      (match actionWord t with | some z => if z.length < m then 1 else 0 | none => 0) := by
  unfold countActionsLt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : actionWord t with
  | none => simp [h]
  | some z =>
    by_cases hl : z.length < m <;> simp [h, hl]

/-- Step recurrence for `countActionsLe`. -/
theorem countActionsLe_succ (m t : Nat) :
    countActionsLe m (t + 1) = countActionsLe m t +
      (match actionWord t with | some z => if z.length ≤ m then 1 else 0 | none => 0) := by
  unfold countActionsLe
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : actionWord t with
  | none => simp [h]
  | some z =>
    by_cases hl : z.length ≤ m <;> simp [h, hl]

/-- `countActionsLt 0 t = 0`. -/
@[simp] theorem countActionsLt_zero (t : Nat) : countActionsLt 0 t = 0 := by
  induction t with
  | zero => simp [countActionsLt]
  | succ t ih => rw [countActionsLt_succ, ih]; cases actionWord t <;> simp

/-- `countActionsLe 0 t = countActionsEq 0 t`. -/
theorem countActionsLe_zero (t : Nat) : countActionsLe 0 t = countActionsEq 0 t := by
  unfold countActionsLe countActionsEq
  congr 1; apply List.filter_congr
  intro s _; cases actionWord s <;> simp

/-- `countActionsLt (m + 1) t = countActionsLe m t`. -/
theorem countActionsLt_succ_len (m t : Nat) : countActionsLt (m + 1) t = countActionsLe m t := by
  unfold countActionsLt countActionsLe
  congr 1; apply List.filter_congr
  intro s _; cases actionWord s with
  | none => rfl
  | some z => simp [Nat.lt_succ_iff]

/-- Decomposition `countActionsLe (m + 1) t = countActionsLe m t + countActionsEq (m + 1) t`. -/
theorem countActionsLe_succ_len (m t : Nat) :
    countActionsLe (m + 1) t = countActionsLe m t + countActionsEq (m + 1) t := by
  induction t with
  | zero => simp [countActionsLe, countActionsEq]
  | succ t ih =>
    rw [countActionsLe_succ, countActionsLe_succ, countActionsEq_succ, ih]
    cases actionWord t with
    | none => dsimp only; omega
    | some z =>
      dsimp only
      by_cases h1 : z.length ≤ m
      · have h2 : z.length ≤ m + 1 := by omega
        have h3 : ¬ z.length = m + 1 := by omega
        simp [h1, h2, h3]; omega
      · by_cases h2 : z.length = m + 1
        · have h3 : z.length ≤ m + 1 := by omega
          rw [ite_neg h1, ite_pos h2, ite_pos h3]; omega
        · have h3 : ¬ z.length ≤ m + 1 := by omega
          rw [ite_neg h1, ite_neg h2, ite_neg h3]; omega

/-- Master invariant package maintained at every stage `t` of the First Big Crunch construction. -/
def StateAInv (t : Nat) : Prop :=
  -- (1) Every oracle element is a valid `encodeCodeA z (natToBitsBE (codeALen |z|) v)`.
  (∀ q ∈ (stateA t).oracle, ∃ z : Word, ∃ v < 2 ^ codeALen z.length,
    q = encodeCodeA z (natToBitsBE (codeALen z.length) v)) ∧
  -- (2) Every active freeze set is valid, disjoint from `oracle`, small, and forces `univNEXP = true`
  --     and `decodeA = true`.
  (∀ z F, (stateA t).frozen z = some F →
    univNEXP (finsetOracle (stateA t).oracle) z = true ∧
    decodeA (finsetOracle (stateA t).oracle) z = true ∧
    (∀ q ∈ F, q ∉ (stateA t).oracle) ∧
    F.card < 2 ^ z.length ∧
    ∀ O' : Word → Bool, (∀ q ∈ (stateA t).oracle, O' q = true) →
      (∀ q ∈ F, O' q = false) → univNEXP O' z = true) ∧
  -- (3) Lyapunov finite-injury bound at every length `m`.
  (∀ m : Nat, countActionsEq m t + potSum m (stateA t) ≤
    (countActionsLt m t + 1) * (2 * 2 ^ m)) ∧
  -- (4) Pair-index growth bound for every word `z`.
  (∀ z : Word, nextPairIdx (finsetOracle (stateA t).oracle) z ≤
    countActionsEq z.length t * 2 ^ (2 * z.length + 2))

/-- Corollary of invariant (3): `countActionsLe m t ≤ injuryBound m` for all `m` and `t`. -/
theorem countActionsLe_le_injuryBound {t : Nat}
    (hlyap : ∀ m : Nat, countActionsEq m t + potSum m (stateA t) ≤
      (countActionsLt m t + 1) * (2 * 2 ^ m)) (m : Nat) :
    countActionsLe m t ≤ injuryBound m := by
  induction m with
  | zero =>
    have h0 := hlyap 0
    rw [countActionsLt_zero] at h0
    rw [countActionsLe_zero]
    unfold injuryBound
    omega
  | succ m ih =>
    rw [countActionsLe_succ_len]
    have hm1 := hlyap (m + 1)
    rw [countActionsLt_succ_len] at hm1
    unfold injuryBound
    have hmul : (countActionsLe m t + 1) * (2 * 2 ^ (m + 1)) ≤
        (injuryBound m + 1) * (2 * 2 ^ (m + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Corollary of invariant (3): `countActionsEq m t ≤ injuryBound m`. -/
theorem countActionsEq_le_injuryBound {t : Nat}
    (hlyap : ∀ m : Nat, countActionsEq m t + potSum m (stateA t) ≤
      (countActionsLt m t + 1) * (2 * 2 ^ m)) (m : Nat) :
    countActionsEq m t ≤ injuryBound m := by
  cases m with
  | zero =>
    rw [← countActionsLe_zero]
    exact countActionsLe_le_injuryBound hlyap 0
  | succ m =>
    have hle := countActionsLe_le_injuryBound hlyap (m + 1)
    rw [countActionsLe_succ_len] at hle
    omega

/-- Monotonicity of `(stateA t).oracle`: each transition only inserts at most one word. -/
theorem stateA_oracle_subset_succ (t : Nat) :
    (stateA t).oracle ⊆ (stateA (t + 1)).oracle := by
  simp only [stateA, stepStateA]
  cases activeWordAt (stateA t) t with
  | none => exact Finset.Subset.refl _
  | some z =>
    dsimp only
    split_ifs <;> exact Finset.subset_insert _ _

/-- Monotonicity of `(stateA t).oracle` across arbitrary stages `t₁ ≤ t₂`. -/
theorem stateA_oracle_mono {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (stateA t₁).oracle ⊆ (stateA t₂).oracle := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (stateA_oracle_subset_succ _)

/-- Every stage `t` satisfies the full finite-injury invariant `StateAInv t`. -/
theorem stateA_inv (t : Nat) : StateAInv t := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq; simp [stateA, initStateA] at hq
    · intro z F hF; simp [stateA, initStateA] at hF
    · intro m
      have h0 : countActionsEq m 0 = 0 := by simp [countActionsEq]
      have hlt0 : countActionsLt m 0 = 0 := by simp [countActionsLt]
      rw [h0, hlt0]
      have hp := potSum_le m (stateA 0)
      omega
    · intro z
      have h0 : countActionsEq z.length 0 = 0 := by simp [countActionsEq]
      rw [h0]
      have hempty : codeValSet (finsetOracle (stateA 0).oracle) z = ∅ := by
        ext v; simp [codeValSet, stateA, initStateA]
      simp [nextPairIdx, hempty]
  | succ t ih =>
    rcases ih with ⟨hform, hfrz, hlyap, hidx⟩
    cases hact : actionWord t with
    | none =>
      have hst_eq : stateA (t + 1) = stateA t := by
        change stepStateA t (stateA t) = stateA t
        unfold stepStateA
        have hact' : activeWordAt (stateA t) t = none := hact
        rw [hact']
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hst_eq]; exact hform
      · rw [hst_eq]; exact hfrz
      · intro m
        rw [hst_eq, countActionsEq_succ, countActionsLt_succ, hact]
        exact hlyap m
      · intro z
        rw [hst_eq, countActionsEq_succ, hact]
        exact hidx z
    | some z =>
      have hact' : activeWordAt (stateA t) t = some z := hact
      have hneed : needsActionA (stateA t) z = true := List.find?_some hact'
      have hfz_none : (stateA t).frozen z = none := by
        unfold needsActionA at hneed
        cases h : (stateA t).frozen z with
        | none => rfl
        | some _ => simp [h] at hneed
      set base := nextPairIdx (finsetOracle (stateA t).oracle) z
      have hbase_le : base ≤ injuryBound z.length * 2 ^ (2 * z.length + 2) :=
        le_trans (hidx z) (Nat.mul_le_mul_right _ (countActionsEq_le_injuryBound hlyap z.length))
      have hfrz_union_card : (frozenUnionLe (stateA t) z.length).card <
          2 ^ (2 * z.length + 1) := by
        have h1 := frozenUnionLe_card_le (st := stateA t) (m := z.length)
          (fun z' _ F hF => (hfrz z' F hF).2.2.2.1)
        have h2 := allWordsUpTo_length_lt z.length
        have h3 : (allWordsUpTo z.length).length * 2 ^ z.length <
            2 ^ (z.length + 1) * 2 ^ z.length :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
        rw [← Nat.pow_add] at h3
        have heq : z.length + 1 + z.length = 2 * z.length + 1 := by omega
        rw [heq] at h3
        omega
      -- Helper proving new key `v = 2 * r + parity` exceeds all existing keys in `codeValSet`
      have hgt_all : ∀ r parity, base ≤ r →
          ∀ w ∈ codeValSet (finsetOracle (stateA t).oracle) z, w < 2 * r + parity := by
        intro r parity hr w hw
        have hne : (codeValSet (finsetOracle (stateA t).oracle) z).Nonempty := ⟨w, hw⟩
        have hw_le : w ≤ topCodeVal (finsetOracle (stateA t).oracle) z := by
          simp only [topCodeVal, hne, ↓reduceDIte]
          exact Finset.le_max' _ w hw
        have hbase_eq : base = topCodeVal (finsetOracle (stateA t).oracle) z / 2 + 1 := by
          simp [base, nextPairIdx, hne]
        omega
      -- Split on Case 1 (`univNEXP = true`) vs Case 2 (`univNEXP = false`)
      by_cases hu : univNEXP (finsetOracle (stateA t).oracle) z = true
      · -- CASE 1: freeze accepting computation of `z` and insert odd key `2*r + 1`.
        set F := univNEXPFreeze (finsetOracle (stateA t).oracle) z
        set forbid := frozenUnionLe (stateA t) z.length ∪ F
        set r := pickFreePairIdx z 1 base forbid
        set v := 2 * r + 1
        set q := encodeCodeA z (natToBitsBE (codeALen z.length) v)
        have hF_card : F.card < 2 ^ z.length := univNEXPFreeze_card_lt _ z
        have hforbid_card : forbid.card < 2 ^ (2 * z.length + 2) := by
          have hu_c : forbid.card ≤ (frozenUnionLe (stateA t) z.length).card + F.card :=
            Finset.card_union_le (frozenUnionLe (stateA t) z.length) F
          have hp1 : 2 ^ z.length ≤ 2 ^ (2 * z.length + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hp2 : 2 ^ (2 * z.length + 2) = 2 * 2 ^ (2 * z.length + 1) := by
            rw [Nat.pow_succ]; ring
          omega
        have hfit : 2 * (base + forbid.card) + 1 < 2 ^ codeALen z.length := by
          have hm := keySpace_margin z.length
          have hsum : base + forbid.card ≤ (injuryBound z.length + 1) * 2 ^ (2 * z.length + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        obtain ⟨hr_ge, hr_le, hq_out⟩ := pickFreePairIdx_spec z 1 base forbid (by omega) hfit
        have hv_lt : v < 2 ^ codeALen z.length := by omega
        have hq_not_F : q ∉ F := fun h => hq_out (Finset.mem_union_right _ h)
        have hq_not_frzLe : q ∉ frozenUnionLe (stateA t) z.length :=
          fun h => hq_out (Finset.mem_union_left _ h)
        have hst_next : stateA (t + 1) =
            { oracle := insert q (stateA t).oracle
              frozen := fun z' =>
                if z' = z then some F
                else if z.length < z'.length then
                  match (stateA t).frozen z' with
                  | none => none
                  | some F' => if q ∈ F' then none else some F'
                else (stateA t).frozen z' } := by
          change stepStateA t (stateA t) = _
          unfold stepStateA
          rw [hact']
          dsimp only
          rw [ite_pos hu]
        have hins := insert_larger_code_spec (S := (stateA t).oracle) (z := z) (v := v)
          hv_lt (hgt_all r 1 hr_ge)
        have hdec_z : decodeA (finsetOracle (stateA (t + 1)).oracle) z = true := by
          rw [hst_next]; dsimp only; rw [hins.2.2]; simp [v]
        have htop_z : topCodeVal (finsetOracle (stateA (t + 1)).oracle) z = v := by
          rw [hst_next]; dsimp only; exact hins.2.1
        have hF_disj : ∀ w ∈ F, w ∉ (stateA (t + 1)).oracle := by
          intro w hw hmem
          rw [hst_next] at hmem; dsimp only at hmem
          rw [Finset.mem_insert] at hmem
          rcases hmem with rfl | hS
          · exact hq_not_F hw
          · have hfalse := univNEXPFreeze_all_false (finsetOracle (stateA t).oracle) z w hw
            simp [hS] at hfalse
        have hF_pres : ∀ O' : Word → Bool, (∀ w ∈ (stateA (t + 1)).oracle, O' w = true) →
            (∀ w ∈ F, O' w = false) → univNEXP O' z = true := by
          intro O' hO' hO'F
          refine univNEXP_preserved_of_freeze hu ?_ hO'F
          intro w hw
          rw [finsetOracle_eq_true] at hw
          exact hO' w (stateA_oracle_subset_succ t hw)
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- (1) code_form
          intro w hw
          rw [hst_next] at hw; dsimp only at hw; rw [Finset.mem_insert] at hw
          rcases hw with rfl | hS
          · exact ⟨z, v, hv_lt, rfl⟩
          · exact hform w hS
        · -- (2) frozen_valid
          intro z' F' hF'
          rw [hst_next] at hF'; dsimp only at hF'
          by_cases hzz' : z' = z
          · subst z'
            rw [ite_pos rfl] at hF'
            have hFeq : F' = F := (Option.some.inj hF').symm
            subst hFeq
            refine ⟨?_, hdec_z, hF_disj, hF_card, hF_pres⟩
            exact hF_pres (finsetOracle (stateA (t + 1)).oracle)
              (fun w hw => (finsetOracle_eq_true _ _).mpr hw)
              (fun w hw => (finsetOracle_eq_false _ _).mpr (hF_disj w hw))
          · rw [ite_neg hzz'] at hF'
            by_cases hlt_len : z.length < z'.length
            · rw [ite_pos hlt_len] at hF'
              cases hprev : (stateA t).frozen z' with
              | none => simp [hprev] at hF'
              | some F0 =>
                simp only [hprev] at hF'
                by_cases hqin : q ∈ F0
                · rw [ite_pos hqin] at hF'; cases hF'
                · rw [ite_neg hqin] at hF'
                  have hFeq : F0 = F' := Option.some.inj hF'
                  subst hFeq
                  obtain ⟨hu0, hd0, hdisj0, hcard0, hpres0⟩ := hfrz z' F0 hprev
                  have hdisj1 : ∀ w ∈ F0, w ∉ (stateA (t + 1)).oracle := by
                    intro w hw hmem
                    rw [hst_next] at hmem; dsimp only at hmem; rw [Finset.mem_insert] at hmem
                    rcases hmem with rfl | hS
                    · exact hqin hw
                    · exact hdisj0 w hw hS
                  have hpres1 : ∀ O' : Word → Bool,
                      (∀ w ∈ (stateA (t + 1)).oracle, O' w = true) →
                      (∀ w ∈ F0, O' w = false) → univNEXP O' z' = true := fun O' h1 h2 =>
                    hpres0 O' (fun w hw => h1 w (stateA_oracle_subset_succ t hw)) h2
                  refine ⟨hpres1 _ (fun w hw => (finsetOracle_eq_true _ _).mpr hw)
                      (fun w hw => (finsetOracle_eq_false _ _).mpr (hdisj1 w hw)), ?_,
                    hdisj1, hcard0, hpres1⟩
                  rw [hst_next]; dsimp only
                  rw [decodeA_insert_ne hzz']
                  exact hd0
            · rw [ite_neg hlt_len] at hF'
              obtain ⟨hu0, hd0, hdisj0, hcard0, hpres0⟩ := hfrz z' F' hF'
              have hq_not_F' : q ∉ F' := by
                intro hmem
                exact hq_not_frzLe (mem_frozenUnionLe.mpr ⟨z', by omega, F', hF', hmem⟩)
              have hdisj1 : ∀ w ∈ F', w ∉ (stateA (t + 1)).oracle := by
                intro w hw hmem
                rw [hst_next] at hmem; dsimp only at hmem; rw [Finset.mem_insert] at hmem
                rcases hmem with rfl | hS
                · exact hq_not_F' hw
                · exact hdisj0 w hw hS
              have hpres1 : ∀ O' : Word → Bool,
                  (∀ w ∈ (stateA (t + 1)).oracle, O' w = true) →
                  (∀ w ∈ F', O' w = false) → univNEXP O' z' = true := fun O' h1 h2 =>
                hpres0 O' (fun w hw => h1 w (stateA_oracle_subset_succ t hw)) h2
              refine ⟨hpres1 _ (fun w hw => (finsetOracle_eq_true _ _).mpr hw)
                  (fun w hw => (finsetOracle_eq_false _ _).mpr (hdisj1 w hw)), ?_,
                hdisj1, hcard0, hpres1⟩
              rw [hst_next]; dsimp only
              rw [decodeA_insert_ne hzz']
              exact hd0
        · -- (3) Lyapunov bound
          intro m
          rw [countActionsEq_succ, countActionsLt_succ, hact]
          dsimp only
          have hprev := hlyap m
          by_cases hlt_m : z.length < m
          · rw [ite_pos hlt_m, ite_neg (by omega : ¬ z.length = m)]
            have hp1 := potSum_le m (stateA (t + 1))
            have hmul : (countActionsLt m t + 1 + 1) * (2 * 2 ^ m) =
                (countActionsLt m t + 1) * (2 * 2 ^ m) + 2 * 2 ^ m := by ring
            omega
          · rw [ite_neg hlt_m]
            by_cases heq_m : z.length = m
            · rw [ite_pos heq_m]
              have hz_mem : z ∈ allWordsOfLen m := mem_allWordsOfLen.mpr heq_m
              have hpot_z_lt : potZ (stateA (t + 1)) z < potZ (stateA t) z := by
                unfold potZ
                rw [hfz_none, hst_next]
                dsimp only
                rw [ite_pos rfl]
                dsimp only
                split_ifs <;> omega
              have hpot_le : ∀ w ∈ allWordsOfLen m, potZ (stateA (t + 1)) w ≤ potZ (stateA t) w := by
                intro w hw
                by_cases hzw : w = z
                · subst hzw; exact Nat.le_of_lt hpot_z_lt
                · have hlen_w : w.length = m := mem_allWordsOfLen.mp hw
                  have hnot_lt : ¬ z.length < w.length := by omega
                  unfold potZ
                  rw [hst_next]; dsimp only
                  rw [ite_neg hzw, ite_neg hnot_lt, decodeA_insert_ne hzw]
              have hdec := sum_map_lt_of_mem hz_mem hpot_le hpot_z_lt
              simp only [Nat.add_zero]
              unfold potSum at hprev ⊢
              omega
            · rw [ite_neg heq_m]
              have hpot_eq : ∀ w ∈ allWordsOfLen m, potZ (stateA (t + 1)) w = potZ (stateA t) w := by
                intro w hw
                have hlen_w : w.length = m := mem_allWordsOfLen.mp hw
                have hzw : w ≠ z := fun h => heq_m (by rw [← h, hlen_w])
                have hnot_lt : ¬ z.length < w.length := by omega
                unfold potZ
                rw [hst_next]; dsimp only
                rw [ite_neg hzw, ite_neg hnot_lt, decodeA_insert_ne hzw]
              have hsum_eq := sum_map_eq_of_eq hpot_eq
              unfold potSum at hprev ⊢
              rw [hsum_eq]
              omega
        · -- (4) Pair-index growth bound
          intro z'
          rw [countActionsEq_succ, hact]
          dsimp only
          by_cases hzz' : z' = z
          · subst z'
            rw [ite_pos rfl]
            have hne' : (codeValSet (finsetOracle (stateA (t + 1)).oracle) z).Nonempty := by
              rw [hst_next]; dsimp only; rw [hins.1]; exact Finset.insert_nonempty _ _
            have hnp : nextPairIdx (finsetOracle (stateA (t + 1)).oracle) z = r + 1 := by
              unfold nextPairIdx
              rw [ite_pos hne', htop_z]
              dsimp only [v]; omega
            rw [hnp, Nat.add_mul, Nat.one_mul]
            have hprev := hidx z
            omega
          · have hsame : nextPairIdx (finsetOracle (stateA (t + 1)).oracle) z' =
                nextPairIdx (finsetOracle (stateA t).oracle) z' := by
              rw [hst_next]; dsimp only
              unfold nextPairIdx topCodeVal
              rw [codeValSet_insert_ne hzz']
            rw [hsame]
            have hprev := hidx z'
            by_cases hl : z.length = z'.length
            · rw [ite_pos hl, Nat.add_mul, Nat.one_mul]
              exact le_trans hprev (Nat.le_add_right _ _)
            · rw [ite_neg hl, Nat.add_zero]
              exact hprev
      · -- CASE 2: `univNEXP = false` and `decodeA = true` -> insert even key `2*r` to reset `decodeA = false`.
        have hdec_prev : decodeA (finsetOracle (stateA t).oracle) z = true := by
          unfold needsActionA at hneed
          rw [hfz_none, ite_neg hu] at hneed
          exact hneed
        set forbid := frozenUnionLe (stateA t) z.length
        set r := pickFreePairIdx z 0 base forbid
        set v := 2 * r
        set q := encodeCodeA z (natToBitsBE (codeALen z.length) v)
        have hforbid_card : forbid.card < 2 ^ (2 * z.length + 2) := by
          have hp : 2 ^ (2 * z.length + 1) < 2 ^ (2 * z.length + 2) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hfit : 2 * (base + forbid.card) + 0 < 2 ^ codeALen z.length := by
          have hm := keySpace_margin z.length
          have hsum : base + forbid.card ≤ (injuryBound z.length + 1) * 2 ^ (2 * z.length + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        obtain ⟨hr_ge, hr_le, hq_out⟩ := pickFreePairIdx_spec z 0 base forbid (by omega) hfit
        have hv_lt : v < 2 ^ codeALen z.length := by omega
        have hst_next : stateA (t + 1) =
            { oracle := insert q (stateA t).oracle
              frozen := fun z' =>
                if z.length < z'.length then
                  match (stateA t).frozen z' with
                  | none => none
                  | some F' => if q ∈ F' then none else some F'
                else (stateA t).frozen z' } := by
          change stepStateA t (stateA t) = _
          unfold stepStateA
          rw [hact']
          dsimp only
          rw [ite_neg hu]
        have hins := insert_larger_code_spec (S := (stateA t).oracle) (z := z) (v := v)
          hv_lt (hgt_all r 0 hr_ge)
        have hdec_z : decodeA (finsetOracle (stateA (t + 1)).oracle) z = false := by
          rw [hst_next]; dsimp only; rw [hins.2.2]; simp [v]
        have htop_z : topCodeVal (finsetOracle (stateA (t + 1)).oracle) z = v := by
          rw [hst_next]; dsimp only; exact hins.2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- (1) code_form
          intro w hw
          rw [hst_next] at hw; dsimp only at hw; rw [Finset.mem_insert] at hw
          rcases hw with rfl | hS
          · exact ⟨z, v, hv_lt, rfl⟩
          · exact hform w hS
        · -- (2) frozen_valid
          intro z' F' hF'
          rw [hst_next] at hF'; dsimp only at hF'
          have hzz' : z' ≠ z := by
            intro heq; subst heq
            rw [ite_neg (Nat.lt_irrefl _)] at hF'
            rw [hfz_none] at hF'; cases hF'
          by_cases hlt_len : z.length < z'.length
          · rw [ite_pos hlt_len] at hF'
            cases hprev : (stateA t).frozen z' with
            | none => simp [hprev] at hF'
            | some F0 =>
              simp only [hprev] at hF'
              by_cases hqin : q ∈ F0
              · rw [ite_pos hqin] at hF'; cases hF'
              · rw [ite_neg hqin] at hF'
                have hFeq : F0 = F' := Option.some.inj hF'
                subst hFeq
                obtain ⟨hu0, hd0, hdisj0, hcard0, hpres0⟩ := hfrz z' F0 hprev
                have hdisj1 : ∀ w ∈ F0, w ∉ (stateA (t + 1)).oracle := by
                  intro w hw hmem
                  rw [hst_next] at hmem; dsimp only at hmem; rw [Finset.mem_insert] at hmem
                  rcases hmem with rfl | hS
                  · exact hqin hw
                  · exact hdisj0 w hw hS
                have hpres1 : ∀ O' : Word → Bool,
                    (∀ w ∈ (stateA (t + 1)).oracle, O' w = true) →
                    (∀ w ∈ F0, O' w = false) → univNEXP O' z' = true := fun O' h1 h2 =>
                  hpres0 O' (fun w hw => h1 w (stateA_oracle_subset_succ t hw)) h2
                refine ⟨hpres1 _ (fun w hw => (finsetOracle_eq_true _ _).mpr hw)
                    (fun w hw => (finsetOracle_eq_false _ _).mpr (hdisj1 w hw)), ?_,
                  hdisj1, hcard0, hpres1⟩
                rw [hst_next]; dsimp only
                rw [decodeA_insert_ne hzz']
                exact hd0
          · rw [ite_neg hlt_len] at hF'
            obtain ⟨hu0, hd0, hdisj0, hcard0, hpres0⟩ := hfrz z' F' hF'
            have hq_not_F' : q ∉ F' := by
              intro hmem
              exact hq_out (mem_frozenUnionLe.mpr ⟨z', by omega, F', hF', hmem⟩)
            have hdisj1 : ∀ w ∈ F', w ∉ (stateA (t + 1)).oracle := by
              intro w hw hmem
              rw [hst_next] at hmem; dsimp only at hmem; rw [Finset.mem_insert] at hmem
              rcases hmem with rfl | hS
              · exact hq_not_F' hw
              · exact hdisj0 w hw hS
            have hpres1 : ∀ O' : Word → Bool,
                (∀ w ∈ (stateA (t + 1)).oracle, O' w = true) →
                (∀ w ∈ F', O' w = false) → univNEXP O' z' = true := fun O' h1 h2 =>
              hpres0 O' (fun w hw => h1 w (stateA_oracle_subset_succ t hw)) h2
            refine ⟨hpres1 _ (fun w hw => (finsetOracle_eq_true _ _).mpr hw)
                (fun w hw => (finsetOracle_eq_false _ _).mpr (hdisj1 w hw)), ?_,
              hdisj1, hcard0, hpres1⟩
            rw [hst_next]; dsimp only
            rw [decodeA_insert_ne hzz']
            exact hd0
        · -- (3) Lyapunov bound
          intro m
          rw [countActionsEq_succ, countActionsLt_succ, hact]
          dsimp only
          have hprev := hlyap m
          by_cases hlt_m : z.length < m
          · rw [ite_pos hlt_m, ite_neg (by omega : ¬ z.length = m)]
            have hp1 := potSum_le m (stateA (t + 1))
            have hmul : (countActionsLt m t + 1 + 1) * (2 * 2 ^ m) =
                (countActionsLt m t + 1) * (2 * 2 ^ m) + 2 * 2 ^ m := by ring
            omega
          · rw [ite_neg hlt_m]
            by_cases heq_m : z.length = m
            · rw [ite_pos heq_m]
              have hz_mem : z ∈ allWordsOfLen m := mem_allWordsOfLen.mpr heq_m
              have hfz_next : (stateA (t + 1)).frozen z = none := by
                rw [hst_next]; dsimp only
                rw [ite_neg (Nat.lt_irrefl _), hfz_none]
              have hpot_z_lt : potZ (stateA (t + 1)) z < potZ (stateA t) z := by
                unfold potZ
                rw [hfz_none, hfz_next, hdec_prev, hdec_z]
                simp
              have hpot_le : ∀ w ∈ allWordsOfLen m, potZ (stateA (t + 1)) w ≤ potZ (stateA t) w := by
                intro w hw
                by_cases hzw : w = z
                · subst hzw; exact Nat.le_of_lt hpot_z_lt
                · have hlen_w : w.length = m := mem_allWordsOfLen.mp hw
                  have hnot_lt : ¬ z.length < w.length := by omega
                  unfold potZ
                  rw [hst_next]; dsimp only
                  rw [ite_neg hnot_lt, decodeA_insert_ne hzw]
              have hdec := sum_map_lt_of_mem hz_mem hpot_le hpot_z_lt
              simp only [Nat.add_zero]
              unfold potSum at hprev ⊢
              omega
            · rw [ite_neg heq_m]
              have hpot_eq : ∀ w ∈ allWordsOfLen m, potZ (stateA (t + 1)) w = potZ (stateA t) w := by
                intro w hw
                have hlen_w : w.length = m := mem_allWordsOfLen.mp hw
                have hzw : w ≠ z := fun h => heq_m (by rw [← h, hlen_w])
                have hnot_lt : ¬ z.length < w.length := by omega
                unfold potZ
                rw [hst_next]; dsimp only
                rw [ite_neg hnot_lt, decodeA_insert_ne hzw]
              have hsum_eq := sum_map_eq_of_eq hpot_eq
              unfold potSum at hprev ⊢
              rw [hsum_eq]
              omega
        · -- (4) Pair-index growth bound
          intro z'
          rw [countActionsEq_succ, hact]
          dsimp only
          by_cases hzz' : z' = z
          · subst z'
            rw [ite_pos rfl]
            have hne' : (codeValSet (finsetOracle (stateA (t + 1)).oracle) z).Nonempty := by
              rw [hst_next]; dsimp only; rw [hins.1]; exact Finset.insert_nonempty _ _
            have hnp : nextPairIdx (finsetOracle (stateA (t + 1)).oracle) z = r + 1 := by
              unfold nextPairIdx
              rw [ite_pos hne', htop_z]
              dsimp only [v]; omega
            rw [hnp, Nat.add_mul, Nat.one_mul]
            have hprev := hidx z
            omega
          · have hsame : nextPairIdx (finsetOracle (stateA (t + 1)).oracle) z' =
                nextPairIdx (finsetOracle (stateA t).oracle) z' := by
              rw [hst_next]; dsimp only
              unfold nextPairIdx topCodeVal
              rw [codeValSet_insert_ne hzz']
            rw [hsame]
            have hprev := hidx z'
            by_cases hl : z.length = z'.length
            · rw [ite_pos hl, Nat.add_mul, Nat.one_mul]
              exact le_trans hprev (Nat.le_add_right _ _)
            · rw [ite_neg hl, Nat.add_zero]
              exact hprev

/-! ## Section 4: Pointwise Limit `crunchOracleA`, Stabilization, and First Big Crunch Theorem -/

/-- The First Big Crunch oracle `A`: the monotone pointwise union of all finite stage sets
`(stateA t).oracle`. -/
noncomputable def crunchOracleA (q : Word) : Bool :=
  @decide (∃ t : Nat, q ∈ (stateA t).oracle) (Classical.propDecidable _)

/-- Characterization of `crunchOracleA q = true`. -/
theorem crunchOracleA_eq_true_iff (q : Word) :
    crunchOracleA q = true ↔ ∃ t : Nat, q ∈ (stateA t).oracle := by
  simp [crunchOracleA]

/-- Helper: any Boolean predicate on `Nat` whose filtered prefix counts are uniformly bounded by
`M` is eventually always `false`. -/
theorem eventually_false_of_count_le (P : Nat → Bool) (M : Nat)
    (hbd : ∀ T : Nat, ((List.range T).filter P).length ≤ M) :
    ∃ T₀ : Nat, ∀ t ≥ T₀, P t = false := by
  induction M generalizing P with
  | zero =>
    refine ⟨0, fun t _ => ?_⟩
    by_cases hp : P t = true
    · have hmem : t ∈ (List.range (t + 1)).filter P :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self t), hp⟩
      have hpos : 0 < ((List.range (t + 1)).filter P).length := List.length_pos_of_mem hmem
      have hle := hbd (t + 1)
      omega
    · exact Bool.eq_false_iff.mpr hp
  | succ M ih =>
    by_cases hex : ∃ t₁ : Nat, P t₁ = true
    · rcases hex with ⟨t₁, ht₁⟩
      have hshift : ∀ T : Nat, ((List.range T).filter (fun k => P (t₁ + 1 + k))).length ≤ M := by
        intro T
        have hdecomp : ∀ k : Nat,
            ((List.range (t₁ + 1 + k)).filter P).length =
            ((List.range (t₁ + 1)).filter P).length +
            ((List.range k).filter (fun j => P (t₁ + 1 + j))).length := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [show t₁ + 1 + (k + 1) = (t₁ + 1 + k) + 1 by omega,
              List.range_succ, List.filter_append, List.length_append, ihk,
              List.range_succ (n := k), List.filter_append, List.length_append]
            cases hP : P (t₁ + 1 + k) <;> simp [hP]
            omega
        have h1 : 1 ≤ ((List.range (t₁ + 1)).filter P).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self t₁), ht₁⟩)
        have hle := hbd (t₁ + 1 + T)
        rw [hdecomp T] at hle
        omega
      obtain ⟨T₁, hT₁⟩ := ih (fun k => P (t₁ + 1 + k)) hshift
      refine ⟨t₁ + 1 + T₁, fun t ht => ?_⟩
      have h := hT₁ (t - (t₁ + 1)) (by omega)
      rwa [show t₁ + 1 + (t - (t₁ + 1)) = t by omega] at h
    · push Not at hex
      exact ⟨0, fun t _ => Bool.eq_false_iff.mpr (hex t)⟩

/-- Finite stabilization of actions: for every length bound `B`, there is a stage `T_B` after
which no word of length `≤ B` ever acts again. -/
theorem exists_no_action_le_after (B : Nat) :
    ∃ T₀ : Nat, ∀ t ≥ T₀, ∀ z : Word, actionWord t = some z → B < z.length := by
  let P : Nat → Bool := fun s =>
    match actionWord s with | some z => decide (z.length ≤ B) | none => false
  have hbd : ∀ T : Nat, ((List.range T).filter P).length ≤ injuryBound B := fun T =>
    countActionsLe_le_injuryBound (stateA_inv T).2.2.1 B
  obtain ⟨T₀, hT₀⟩ := eventually_false_of_count_le P (injuryBound B) hbd
  refine ⟨T₀, fun t ht z hz => ?_⟩
  have hfalse := hT₀ t ht
  simp only [P, hz, decide_eq_false_iff_not, not_le] at hfalse
  exact hfalse

/-- Every word newly inserted at stage `t` has length strictly greater than the active word `z`. -/
theorem stateA_new_query_length_gt {t : Nat} {q : Word}
    (hnew : q ∈ (stateA (t + 1)).oracle) (hold : q ∉ (stateA t).oracle) :
    ∃ z : Word, actionWord t = some z ∧ z.length < q.length := by
  cases hact : actionWord t with
  | none =>
    have hst : stateA (t + 1) = stateA t := by
      change stepStateA t (stateA t) = stateA t
      unfold stepStateA; have hact' : activeWordAt (stateA t) t = none := hact; rw [hact']
    rw [hst] at hnew
    exact absurd hnew hold
  | some z =>
    refine ⟨z, rfl, ?_⟩
    have hact' : activeWordAt (stateA t) t = some z := hact
    change q ∈ (stepStateA t (stateA t)).oracle at hnew
    unfold stepStateA at hnew
    rw [hact'] at hnew
    dsimp only at hnew
    split_ifs at hnew with hu
    · rw [Finset.mem_insert] at hnew
      rcases hnew with rfl | hS
      · rw [encodeCodeA_length]; omega
      · exact absurd hS hold
    · rw [Finset.mem_insert] at hnew
      rcases hnew with rfl | hS
      · rw [encodeCodeA_length]; omega
      · exact absurd hS hold

/-- Prefix stabilization of `crunchOracleA`: for every length bound `B`, there is a stage `T_B`
after which `(stateA t).oracle` agrees with `crunchOracleA` on every word of length `< B` and no
word of length `≤ B` ever acts again. -/
theorem crunchOracleA_stabilizes_lt (B : Nat) :
    ∃ T₀ : Nat,
      (∀ t ≥ T₀, ∀ z : Word, actionWord t = some z → B < z.length) ∧
      (∀ t ≥ T₀, ∀ q : Word, q.length < B →
        crunchOracleA q = finsetOracle (stateA t).oracle q) := by
  obtain ⟨T₀, hT₀⟩ := exists_no_action_le_after B
  have hfrozen_stage : ∀ t ≥ T₀, ∀ q : Word, q.length < B →
      q ∈ (stateA t).oracle → q ∈ (stateA T₀).oracle := by
    intro t ht
    induction t with
    | zero =>
      intro q _ hq
      have h0 : T₀ = 0 := by omega
      subst h0; exact hq
    | succ t ih =>
      intro q hq_lt hq_in
      by_cases hteq : T₀ = t + 1
      · subst hteq; exact hq_in
      · have ht_ge : T₀ ≤ t := by omega
        by_cases hold : q ∈ (stateA t).oracle
        · exact ih ht_ge q hq_lt hold
        · obtain ⟨z, hz, hlt⟩ := stateA_new_query_length_gt hq_in hold
          have hB := hT₀ t ht_ge z hz
          omega
  refine ⟨T₀, hT₀, fun t ht q hq_lt => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [crunchOracleA_eq_true_iff, finsetOracle_eq_true]
  constructor
  · rintro ⟨s, hs⟩
    have hs_max : q ∈ (stateA (max s T₀)).oracle := stateA_oracle_mono (le_max_left s T₀) hs
    have hT0_in : q ∈ (stateA T₀).oracle :=
      hfrozen_stage (max s T₀) (le_max_right s T₀) q hq_lt hs_max
    exact stateA_oracle_mono ht hT0_in
  · intro hmem; exact ⟨t, hmem⟩

/-- Helper: in `allWordsUpTo t`, if `find? P = some w` and `z ∈ allWordsUpTo t` satisfies `P z`,
then `w.length ≤ z.length` (because `allWordsUpTo` lists words in non-decreasing length order). -/
theorem find_allWordsUpTo_length_le {P : Word → Bool} {t : Nat} {w z : Word}
    (hf : (allWordsUpTo t).find? P = some w) (hz_le : z.length ≤ t) (hPz : P z = true) :
    w.length ≤ z.length := by
  induction t generalizing w with
  | zero =>
    have hw_len : w.length ≤ 0 := mem_allWordsUpTo.mp (List.mem_of_find?_eq_some hf)
    omega
  | succ t ih =>
    simp only [allWordsUpTo, List.find?_append] at hf
    cases hf1 : (allWordsUpTo t).find? P with
    | some w₁ =>
      simp only [hf1] at hf
      cases hf
      by_cases hzt : z.length ≤ t
      · exact ih hf1 hzt
      · have hw1_le : w.length ≤ t := mem_allWordsUpTo.mp (List.mem_of_find?_eq_some hf1)
        omega
    | none =>
      simp only [hf1] at hf
      by_cases hzt : z.length ≤ t
      · have hno := List.find?_eq_none.mp hf1 z (mem_allWordsUpTo.mpr hzt)
        exact absurd hPz hno
      · have hw_len : w.length = t + 1 := mem_allWordsOfLen.mp (List.mem_of_find?_eq_some hf)
        omega

/-- **Exact Coding Identity for `crunchOracleA`:** For every word `z`, the universal `NEXP`
predicate `univNEXP crunchOracleA z` equals the last-write-wins `max_lex` bit
`decodeA crunchOracleA z`. -/
theorem univNEXP_eq_decodeA_crunchOracleA (z : Word) :
    univNEXP crunchOracleA z = decodeA crunchOracleA z := by
  let B := 2 ^ z.length + 2 * z.length + codeALen z.length + 10
  have h2pos : 0 < 2 ^ z.length := Nat.two_pow_pos _
  obtain ⟨T₀, hnoAct, hstab⟩ := crunchOracleA_stabilizes_lt B
  set T := max z.length T₀
  have hT_ge : T₀ ≤ T := le_max_right _ _
  have hz_le_T : z.length ≤ T := le_max_left _ _
  have hnot_need : needsActionA (stateA T) z = false := by
    by_cases hneed : needsActionA (stateA T) z = true
    · cases hact : activeWordAt (stateA T) T with
      | none =>
        have hno := List.find?_eq_none.mp hact z (mem_allWordsUpTo.mpr hz_le_T)
        exact absurd hneed hno
      | some w =>
        have hw_le : w.length ≤ z.length := find_allWordsUpTo_length_le hact hz_le_T hneed
        have hw_gt : B < w.length := hnoAct T hT_ge w hact
        have hB_ge : z.length ≤ B := by dsimp only [B]; omega
        omega
    · exact Bool.eq_false_iff.mpr hneed
  have hstage_eq : univNEXP (finsetOracle (stateA T).oracle) z =
      decodeA (finsetOracle (stateA T).oracle) z := by
    unfold needsActionA at hnot_need
    cases hf : (stateA T).frozen z with
    | some F =>
      obtain ⟨hu, hd, _, _, _⟩ := (stateA_inv T).2.1 z F hf
      rw [hu, hd]
    | none =>
      rw [hf] at hnot_need
      dsimp only at hnot_need
      cases hu : univNEXP (finsetOracle (stateA T).oracle) z with
      | true => simp [hu] at hnot_need
      | false =>
        rw [hu] at hnot_need
        simp only [Bool.false_eq_true, ↓reduceIte] at hnot_need
        exact hnot_need.symm
  have huniv_eq : univNEXP crunchOracleA z = univNEXP (finsetOracle (stateA T).oracle) z :=
    univNEXP_congr_lt (fun q hq => hstab T hT_ge q (by dsimp only [B]; omega))
  have hdec_eq : decodeA crunchOracleA z = decodeA (finsetOracle (stateA T).oracle) z := by
    apply decodeA_congr
    intro v _
    apply hstab T hT_ge
    rw [encodeCodeA_length, natToBitsBE_length]
    dsimp only [B]
    omega
  rw [huniv_eq, hdec_eq, hstage_eq]

/-- **First Big Crunch Collapse (`NEXP^A ⊆ P^{NP^A}`):** Every language in `InNEXPRel crunchOracleA`
belongs to `InPNPRel crunchOracleA`. -/
theorem inNEXPRel_subset_inPNPRel_crunchOracleA {L : Word → Bool}
    (hL : InNEXPRel crunchOracleA L) : InPNPRel crunchOracleA L := by
  rcases hL with ⟨p, c_t, k_t, c_w, k_w, hp⟩
  refine ⟨prefixOracleA crunchOracleA, prefixOracleA_inNPRel crunchOracleA, ?_⟩
  have hdec := decodeA_padNEXP_inPNPRel crunchOracleA (encodeProg p) c_t k_t c_w k_w
  have heq : (fun x => decodeA crunchOracleA (padNEXPInstance (encodeProg p) c_t k_t c_w k_w x)) = L := by
    funext x
    rw [← univNEXP_eq_decodeA_crunchOracleA, univNEXP_padNEXPInstance hp x]
  rwa [heq] at hdec

/-- **Exact Class Equality `NEXP^A = P^{NP^A}`** for `crunchOracleA`. -/
theorem inNEXPRel_eq_inPNPRel_crunchOracleA :
    InNEXPRel crunchOracleA = InPNPRel crunchOracleA := by
  funext L
  apply propext
  constructor
  · exact inNEXPRel_subset_inPNPRel_crunchOracleA
  · exact fun h => inEXPRel_subset_inNEXPRel (inPNPRel_subset_inEXPRel h)

/-- **First Big Crunch Theorem (Buhrman, Fenner, Fortnow, & Torenvliet 2001, Theorem 2.1):**
There exists an oracle `A` forcing `NEXP^A = P^{NP^A}` while simultaneously separating
`NP^A ≠ co-NP^A`, `P^A ≠ NP^A`, and `NP^A ≠ P^{NP^A}` (so `P^A ⊊ NP^A ⊊ P^{NP^A} = NEXP^A`). -/
theorem bfft01_first_big_crunch :
    ∃ A : Word → Bool,
      InNEXPRel A = InPNPRel A ∧
      InNPRel A ≠ InCoNPRel A ∧
      InPRel A ≠ InNPRel A ∧
      InNPRel A ≠ InPNPRel A ∧
      (∀ L, InPRel A L → InNPRel A L) ∧
      (∀ L, InNPRel A L → InPNPRel A L) ∧
      InEXPRel A = InPNPRel A := by
  refine ⟨crunchOracleA, inNEXPRel_eq_inPNPRel_crunchOracleA, ?_⟩
  obtain ⟨hnc, hpn, hnp⟩ :=
    bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP crunchOracleA inNEXPRel_eq_inPNPRel_crunchOracleA
  refine ⟨hnc, hpn, hnp, fun _ h => inPRel_subset_inNPRel h,
    fun _ h => inNPRel_subset_inPNPRel h, ?_⟩
  funext L
  apply propext
  constructor
  · intro hE
    exact inNEXPRel_subset_inPNPRel_crunchOracleA (inEXPRel_subset_inNEXPRel hE)
  · exact inPNPRel_subset_inEXPRel

/-- Corollary naming the First Big Crunch separation directly: there exists an oracle `A` with
`NEXP^A = P^{NP^A}`, `NP^A ≠ co-NP^A`, and `P^A ≠ NP^A`. -/
theorem bfft01_nexp_eq_pnp_with_np_ne_conp :
    ∃ A : Word → Bool,
      InNEXPRel A = InPNPRel A ∧
      InNPRel A ≠ InCoNPRel A ∧
      InPRel A ≠ InNPRel A := by
  obtain ⟨A, h1, h2, h3, _, _, _, _⟩ := bfft01_first_big_crunch
  exact ⟨A, h1, h2, h3⟩

end PNP.BFFT01FirstCrunchNEXPInPNPCore
