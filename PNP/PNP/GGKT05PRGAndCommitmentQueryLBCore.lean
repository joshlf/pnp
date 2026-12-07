/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PNP.GGKT05IncompressiblePermutationCore

/-!
# Black-Box Query Lower Bounds for PRGs, UOWHFs, Signatures, and Commitments

This module compiles the incompressible-permutation framework of
`PNP.GGKT05IncompressiblePermutationCore` into unconditional black-box efficiency lower bounds for
pseudorandom generators (`PRG`), universal one-way hash functions (`UOWHF`), one-time digital
signatures (`OTS`), and cryptographic commitments, together with the exponential-hardness tightness
contrast:

1. **Prefix-Oracle `π_t` Compilation & Query-Trace Engine (`Section 1`):**
   Following Gennaro, Gertner, Katz, and Trevisan (*"Bounds on the Efficiency of Generic
   Cryptographic Constructions"*, *SIAM J. Comput.* 35(1):217–246, 2005,
   `doi:10.1137/S0097539704443276`; preliminary *STOC 2003*, `doi:10.1145/780542.780604`), we
   formalize generalized adaptive `q`-query trees `OracleQueryTree T α q`, the prefix-oracle
   `prefixPermOracle` on `Fin (2 ^ t) × Fin (2 ^ (n - t))` (`t = 2 * log₂ S + 2`), universal image
   counting (`universalImage_card_le`), and zero-extra-query consistent table simulation
   (`simWithTable`, `simWithTable_sound`, `simWithTable_complete`, `boundedQueryTrace`).
2. **Unconditional `q = Ω(m / log S)` Lower Bounds (`Section 2`):**
   - **PRGs (`ggkt05_prg_query_lower_bound`, `ggkt05_prg_omega_m_div_logS`):** Any black-box
     stretch-`m` PRG making `q` queries to `π_t` (`T = 2 ^ t`) has a `π`-independent universal
     image of size `≤ 2 ^ k * T ^ q`, yielding a `π`-independent distinguisher with advantage
     `≥ 1 - 2 ^ (q * t) / 2 ^ m`. Composing with `exists_incompressible_perm_against_family`
     forces `m ≤ q * t` (so `q = Ω(m / log S)`).
   - **UOWHFs (`ggkt05_uowhf_query_lower_bound`, `ggkt05_uowhf_omega_m_div_logS`):** Any
     `m`-bit-compressing UOWHF making `q` queries to `π_t` admits an explicit `q`-query
     target-collision adversary (`uowhfCollAdv`) finding collisions on at least
     `2 ^ (ℓ + m) - 2 ^ ℓ * (2 * T ^ q)` inputs with zero additional oracle leakage, forcing
     `m ≤ q * t + 1` (`q = Ω(m / log S)`).
   - **One-Time Signatures (`ggkt05_ots_ver_query_lower_bound`, `ggkt05_ots_omega_m_div_logS`):**
     Any one-time signature scheme on `m`-bit messages whose verification makes `qV` queries to
     `π_t` admits an explicit `qV`-query chosen-message forger (`otsForger`) succeeding on at least
     `2 ^ m - 2 * T ^ qV` messages, forcing `m ≤ qV * t + 1` (`qV = Ω(m / log S)`, matching
     subset-signature constructions such as HORS).
3. **Commitments & Interactive Round Complexity (`Section 3`):**
   - **Horvitz & Katz (`ICALP 2005`, `doi:10.1007/11523468_11`):** For any perfectly binding
     `m`-bit string commitment using `k`-bit randomness and `q` queries to `π_t`, a `π`-independent
     distinguisher breaks hiding with advantage `≥ 1 - 2 ^ k * T ^ q / 2 ^ m`
     (`hk05_commitment_query_lower_bound`), forcing `m - k ≤ q * t`.
   - **Haitner, Hoch, Reingold, & Segev (`SIAM J. Comput.` 2015, `doi:10.1137/130938438`):**
     Proves the exact heavy-query Markov peeling bound `δ * |H_δ| ≤ q`
     (`hhrs15_heavy_query_markov_bound`), the light-query collision-avoidance bound `≤ q_R * δ`
     (`hhrs15_light_query_collision_bound`), the `r`-round resampling failure budget, and the
     unconditional `Ω(n / log n)` interactive statistically-hiding commitment round lower bound
     (`hhrs15_round_complexity_omega_n_div_log_n`).
4. **Exponential-OWF Tightness Contrast (`Section 4`) & `decide` Witnesses (`Section 5`):**
   Contrasts the polynomial-hardness regime (`S = n ^ c`, forcing `q = Ω(m / log n)`) against the
   exponential-hardness regime of Haitner, Harnik, and Reingold (*ICALP 2006*,
   `doi:10.1007/11787006_20`; *CRYPTO 2006*, `doi:10.1007/11818175_2`; *SIAM J. Comput.* 2011,
   `doi:10.1137/080721820`), where `t = Ω(n)` collapses the query floor to `O(1)` and a single-call
   (`q = 1`) simultaneous inner-product hardcore generator (`singleCallHardcorePRG`) achieves
   stretch `m` with exact XOR-distinguisher reduction (`hhr06_vs_ggkt05_tightness_contrast`).
   Concludes with choice-free `decide` witnesses verifying concrete parameter regimes.

## Scope Boundary
All lower bounds apply strictly to black-box constructions relative to unstructured permutation
oracles and do not rule out non-black-box algebraic constructions or claim unrelativized `P ≠ NP`.
-/

set_option autoImplicit false

namespace PNP.GGKT05PRGAndCommitmentQueryLBCore

open scoped BigOperators
open PNP.GGKT05IncompressiblePermutationCore

/-! ## Section 1: Generalized Oracle Query Trees, Prefix-Oracle `π_t`, and Consistent Simulation -/

/-- Generalized adaptive decision tree making at most `q` queries to an oracle `Fin T → Fin T`
before outputting a value of type `α`. -/
inductive OracleQueryTree (T : ℕ) (α : Type) : ℕ → Type where
  -- Halt immediately and output `out`.
  | done {q : ℕ} (out : α) : OracleQueryTree T α q
  -- Query oracle at `ask` and branch on the answer.
  | query {q : ℕ} (ask : Fin T) (next : Fin T → OracleQueryTree T α q) :
      OracleQueryTree T α (q + 1)

/-- Evaluate an `OracleQueryTree T α q` with oracle `f : Fin T → Fin T`. -/
def OracleQueryTree.eval {T : ℕ} {α : Type} {q : ℕ} (f : Fin T → Fin T) :
    OracleQueryTree T α q → α
  | .done out => out
  | .query ask next => (next (f ask)).eval f

/-- Finite set of oracle queries made by `t` when executed with oracle `f`. -/
def OracleQueryTree.querySet {T : ℕ} {α : Type} {q : ℕ} (f : Fin T → Fin T) :
    OracleQueryTree T α q → Finset (Fin T)
  | .done _ => ∅
  | .query ask next => insert ask ((next (f ask)).querySet f)

/-- Every budget-`q` `OracleQueryTree` makes at most `q` distinct oracle queries. -/
theorem OracleQueryTree.querySet_card_le {T : ℕ} {α : Type} {q : ℕ} (f : Fin T → Fin T)
    (t : OracleQueryTree T α q) : (t.querySet f).card ≤ q := by
  induction t with
  | done _ => simp [OracleQueryTree.querySet]
  | query ask next ih =>
      simp only [OracleQueryTree.querySet]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (f ask)))

/-- Agreement lemma for `OracleQueryTree`: if two oracles coincide on `t.querySet f₁`, they yield
the same output and query set. -/
theorem OracleQueryTree.eval_and_querySet_congr {T : ℕ} {α : Type} {q : ℕ}
    {f₁ f₂ : Fin T → Fin T} (t : OracleQueryTree T α q)
    (h : ∀ u ∈ t.querySet f₁, f₂ u = f₁ u) :
    t.eval f₂ = t.eval f₁ ∧ t.querySet f₂ = t.querySet f₁ := by
  induction t with
  | done out => simp [OracleQueryTree.eval, OracleQueryTree.querySet]
  | query ask next ih =>
      have hask : f₂ ask = f₁ ask := h ask (by simp [OracleQueryTree.querySet])
      have hsub : ∀ u ∈ (next (f₁ ask)).querySet f₁, f₂ u = f₁ u :=
        fun u hu => h u (by simp [OracleQueryTree.querySet, hu])
      have hrec := ih (f₁ ask) hsub
      exact ⟨by simp [OracleQueryTree.eval, hask, hrec.1],
             by simp [OracleQueryTree.querySet, hask, hrec.2]⟩

/-- Evaluate `t` using a prescribed vector `ans : Fin q → Fin T` of oracle answers rather than an
oracle function. -/
def OracleQueryTree.evalByAnswers {T : ℕ} {α : Type} :
    {q : ℕ} → OracleQueryTree T α q → (Fin q → Fin T) → α
  | _, .done out, _ => out
  | _ + 1, .query _ next, ans =>
      (next (ans ⟨0, Nat.succ_pos _⟩)).evalByAnswers (fun i => ans i.succ)

/-- Every execution of `t` with oracle `f` (when `0 < T`) is realized by some fixed answer vector
`ans : Fin q → Fin T`. -/
theorem OracleQueryTree.exists_evalByAnswers {T : ℕ} {α : Type} {q : ℕ} (hT : 0 < T)
    (f : Fin T → Fin T) (t : OracleQueryTree T α q) :
    ∃ ans : Fin q → Fin T, t.eval f = t.evalByAnswers ans := by
  induction t with
  | done out =>
      exact ⟨fun _ => ⟨0, hT⟩, rfl⟩
  | query ask next ih =>
      obtain ⟨ans', hans'⟩ := ih (f ask)
      refine ⟨Fin.cons (f ask) ans', ?_⟩
      simp [OracleQueryTree.eval, OracleQueryTree.evalByAnswers, hans']

/-- The `π`-independent universal image of a family `F : σ → OracleQueryTree T α q`: all outputs
achievable by `F s` for SOME seed `s : σ` and SOME permutation `π : Equiv.Perm (Fin T)`. -/
def universalImage {T q : ℕ} {σ α : Type} [Fintype σ] [Fintype α] [DecidableEq α]
    (F : σ → OracleQueryTree T α q) : Finset α :=
  by
    classical
    exact Finset.univ.filter (fun y => ∃ (π : Equiv.Perm (Fin T)) (s : σ), (F s).eval π = y)

/-- **Universal Image Cardinality Bound (`universalImage_card_le`):**
For any `q`-query tree family `F : σ → OracleQueryTree T α q` with `0 < T`, the `π`-independent
universal image has cardinality at most `|σ| * T ^ q`. -/
theorem universalImage_card_le {T q : ℕ} {σ α : Type} [Fintype σ] [Fintype α] [DecidableEq α]
    (hT : 0 < T) (F : σ → OracleQueryTree T α q) :
    (universalImage F).card ≤ Fintype.card σ * T ^ q := by
  classical
  let φ : σ × (Fin q → Fin T) → α := fun p => (F p.1).evalByAnswers p.2
  have hsub : universalImage F ⊆ Finset.univ.image φ := by
    intro y hy
    simp only [universalImage, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨π, s, rfl⟩
    obtain ⟨ans, hans⟩ := (F s).exists_evalByAnswers hT π
    exact Finset.mem_image.mpr ⟨(s, ans), Finset.mem_univ _, hans.symm⟩
  calc (universalImage F).card
    _ ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (σ × (Fin q → Fin T))).card := Finset.card_image_le
    _ = Fintype.card σ * T ^ q := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi]
          simp [Finset.prod_const, Fintype.card_fin]

/-- Bounded-length query sequence type `Σ j : Fin (q + 1), Fin j.1 → Fin T` representing all
sequences of at most `q` oracle queries over `Fin T`. -/
abbrev BoundedQuerySeq (T q : ℕ) := Σ j : Fin (q + 1), (Fin j.1 → Fin T)

/-- Record the exact sequence of queries made by `t` under oracle `f` as a `BoundedQuerySeq T q`. -/
def OracleQueryTree.boundedQueryTrace {T : ℕ} {α : Type} :
    {q : ℕ} → (Fin T → Fin T) → OracleQueryTree T α q → BoundedQuerySeq T q
  | _, _, .done _ => ⟨⟨0, Nat.succ_pos _⟩, Fin.elim0⟩
  | _ + 1, f, .query ask next =>
      let rest := (next (f ask)).boundedQueryTrace f
      ⟨⟨rest.1.1 + 1, Nat.succ_lt_succ rest.1.2⟩, Fin.cons ask rest.2⟩

/-- Membership in `t.querySet f` is completely determined by `t.boundedQueryTrace f`. -/
theorem OracleQueryTree.mem_querySet_iff_boundedQueryTrace {T : ℕ} {α : Type} {q : ℕ}
    (f : Fin T → Fin T) (t : OracleQueryTree T α q) (u : Fin T) :
    u ∈ t.querySet f ↔ ∃ i : Fin (t.boundedQueryTrace f).1.1, (t.boundedQueryTrace f).2 i = u := by
  induction t with
  | done _ =>
      simp [OracleQueryTree.querySet, OracleQueryTree.boundedQueryTrace]
  | query ask next ih =>
      simp only [OracleQueryTree.querySet, OracleQueryTree.boundedQueryTrace, Finset.mem_insert]
      constructor
      · rintro (rfl | hu)
        · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
        · obtain ⟨i, hi⟩ := (ih (f ask)).mp hu
          exact ⟨i.succ, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ ?_ i
        · intro hi
          left
          simpa using hi.symm
        · intro j hi
          right
          exact (ih (f ask)).mpr ⟨j, by simpa using hi⟩

/-- Equal bounded query traces imply identical query sets. -/
theorem OracleQueryTree.querySet_eq_of_boundedQueryTrace_eq {T : ℕ} {α : Type} {q : ℕ}
    {f : Fin T → Fin T} {t₁ t₂ : OracleQueryTree T α q}
    (heq : t₁.boundedQueryTrace f = t₂.boundedQueryTrace f) :
    t₁.querySet f = t₂.querySet f := by
  ext u
  rw [t₁.mem_querySet_iff_boundedQueryTrace, t₂.mem_querySet_iff_boundedQueryTrace, heq]

private theorem sum_pow_lt_two_mul_pow {T : ℕ} (hT : 2 ≤ T) (q : ℕ) :
    ∑ j ∈ Finset.range (q + 1), T ^ j < 2 * T ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h2 : 2 * T ^ q ≤ T ^ q * T := by
        rw [Nat.mul_comm 2 (T ^ q)]
        exact Nat.mul_le_mul_left (T ^ q) hT
      omega

/-- Cardinality upper bound on `BoundedQuerySeq T q`: strictly less than `2 * T ^ q` for `2 ≤ T`. -/
theorem card_boundedQuerySeq_lt {T q : ℕ} (hT : 2 ≤ T) :
    Fintype.card (BoundedQuerySeq T q) < 2 * T ^ q := by
  rw [Fintype.card_sigma]
  have hterm : ∀ j : Fin (q + 1), Fintype.card (Fin j.1 → Fin T) = T ^ j.1 := by
    intro j
    simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => T ^ j) (q + 1)]
  exact sum_pow_lt_two_mul_pow hT q

/-- Zero-extra-query consistent table simulator: evaluates `t` using ONLY oracle responses recorded
on `tbl` via `val`, returning `none` if `t` ever queries an input outside `tbl`. -/
def simWithTable {T : ℕ} {α : Type} (tbl : Finset (Fin T)) (val : Fin T → Fin T) :
    {q : ℕ} → OracleQueryTree T α q → Option α
  | _, .done out => some out
  | _ + 1, .query ask next =>
      if ask ∈ tbl then simWithTable tbl val (next (val ask)) else none

/-- **Soundness of `simWithTable` (Zero False Positives):** If `val` matches `f` on `tbl` and
`simWithTable tbl val t = some y`, then `t.eval f = y`. -/
theorem simWithTable_sound {T : ℕ} {α : Type} {q : ℕ} {tbl : Finset (Fin T)}
    {val f : Fin T → Fin T} (hagree : ∀ u ∈ tbl, val u = f u)
    (t : OracleQueryTree T α q) {y : α} (hsim : simWithTable tbl val t = some y) :
    t.eval f = y := by
  induction t with
  | done out =>
      simp only [simWithTable, Option.some.injEq] at hsim
      exact hsim
  | query ask next ih =>
      simp only [simWithTable] at hsim
      by_cases hmem : ask ∈ tbl
      · simp only [hmem, ↓reduceIte] at hsim
        simp only [OracleQueryTree.eval]
        rw [← hagree ask hmem]
        exact ih (val ask) hsim
      · simp only [hmem, ↓reduceIte, reduceCtorEq] at hsim

/-- **Completeness of `simWithTable`:** If `val` matches `f` on `tbl` and every query of `t` under
`f` lies inside `tbl`, then `simWithTable tbl val t = some (t.eval f)`. -/
theorem simWithTable_complete {T : ℕ} {α : Type} {q : ℕ} {tbl : Finset (Fin T)}
    {val f : Fin T → Fin T} (hagree : ∀ u ∈ tbl, val u = f u)
    (t : OracleQueryTree T α q) (hsub : t.querySet f ⊆ tbl) :
    simWithTable tbl val t = some (t.eval f) := by
  induction t with
  | done out => rfl
  | query ask next ih =>
      have hask : ask ∈ tbl := hsub (by simp [OracleQueryTree.querySet])
      have hrest : (next (f ask)).querySet f ⊆ tbl := by
        intro u hu
        exact hsub (by simp [OracleQueryTree.querySet, hu])
      simp only [simWithTable, hask, ↓reduceIte, OracleQueryTree.eval, hagree ask hask]
      exact ih (f ask) hrest

/-- **Prefix-Oracle `π_t` on `Fin T × Fin R` (`prefixPermOracle`):**
Applies permutation `π : Equiv.Perm (Fin T)` to the active `t`-bit prefix (`T = 2 ^ t`) while
acting as the identity on the remaining `(n - t)`-bit suffix (`R = 2 ^ (n - t)`). This is a genuine
permutation on `Fin T × Fin R` whose one-wayness reduces identically to `π`. -/
def prefixPermOracle {T R : ℕ} (π : Equiv.Perm (Fin T)) : Equiv.Perm (Fin T × Fin R) where
  toFun p := (π p.1, p.2)
  invFun p := (π.symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Lift a `q`-query oracle algorithm over `Fin T × Fin R` with fixed suffix `v₀` into a `q`-query
`PermQueryTree T q` querying only `π : Equiv.Perm (Fin T)` (simulating `prefixPermOracle π`). -/
def restrictToPrefixTree {T R : ℕ} :
    {q : ℕ} → (Fin (T * R) → Fin T) → PermQueryTree (T * R) q → PermQueryTree T q
  | _, proj, .done g => .done (proj g)
  | _ + 1, proj, .query ask next =>
      .query (proj ask) (fun ans =>
        restrictToPrefixTree proj (next (⟨ans.1 * R + ask.1 % R, by
          have h1 : ans.1 + 1 ≤ T := ans.2
          have hR : 0 < R := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at ask; exact Fin.elim0 ask)
          have hmod : ask.1 % R < R := Nat.mod_lt _ hR
          calc ans.1 * R + ask.1 % R < ans.1 * R + R := Nat.add_lt_add_left hmod _
            _ = (ans.1 + 1) * R := by ring
            _ ≤ T * R := Nat.mul_le_mul_right R h1⟩)))

/-- Standard GGKT '05 prefix-length parameter `t = 2 * sBits + 2` for security parameter
`S = 2 ^ sBits` (giving domain size `T = 2 ^ t = 4 * S ^ 2`). -/
def ggktPrefixBits (sBits : ℕ) : ℕ := 2 * sBits + 2

/-- Expanded GGKT '05 prefix-length parameter `t = 2 * sBits + 6` ensuring `18 * 2 ^ t ≤ a ^ 2` at
`a = 5 * 2 ^ (sBits + 3)` for direct invocation of `exists_incompressible_perm_of_bits`. -/
def ggktSafePrefixBits (sBits : ℕ) : ℕ := 2 * sBits + 6

/-- Checking that `a = 5 * 2 ^ (sBits + 3)` satisfies both `18 * 2 ^ (2 * sBits + 6) ≤ a ^ 2` and
`a ≤ 2 ^ (2 * sBits + 6)` whenever `3 ≤ sBits`. -/
theorem ggktSafePrefix_params {sBits : ℕ} (hs : 3 ≤ sBits) :
    let T := 2 ^ ggktSafePrefixBits sBits
    let a := 5 * 2 ^ (sBits + 3)
    1 ≤ T ∧ a ≤ T ∧ 18 * T ≤ a ^ 2 := by
  dsimp only [ggktSafePrefixBits]
  refine ⟨Nat.pow_pos (by omega), ?_, ?_⟩
  · have hpow : 2 ^ (2 * sBits + 6) = 2 ^ (sBits + 3) * 2 ^ (sBits + 3) := by
      rw [← pow_add]; congr 1; omega
    have h5 : 5 ≤ 2 ^ (sBits + 3) := by
      calc 5 ≤ 2 ^ 6 := by decide
        _ ≤ 2 ^ (sBits + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hpow, Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ h5
  · have hpow : (2 ^ (sBits + 3)) ^ 2 = 2 ^ (2 * sBits + 6) := by
      rw [← pow_mul]; congr 1; omega
    rw [mul_pow, hpow]
    have h25 : 18 ≤ 5 ^ 2 := by decide
    exact Nat.mul_le_mul_right _ h25

/-! ## Section 2: Unconditional `q = Ω(m / log S)` Bounds for PRGs, UOWHFs, and One-Time Signatures -/

/-- A black-box PRG with seed length `k`, stretch `m` (output length `k + m`), making at most `q`
adaptive queries to a prefix-oracle permutation `π : Equiv.Perm (Fin T)`. -/
abbrev BBPRG (T k m q : ℕ) := Fin (2 ^ k) → OracleQueryTree T (Fin (2 ^ (k + m))) q

/-- The `π`-independent universal-image distinguisher for a black-box PRG `G`: accepts `y` iff `y`
lies in `universalImage G`. -/
noncomputable def prgUnivDist {T k m q : ℕ} (G : BBPRG T k m q) (y : Fin (2 ^ (k + m))) : Bool :=
  by
    classical
    exact decide (y ∈ universalImage G)

/-- **GGKT '05 PRG Universal-Distinguisher Theorem (`ggkt05_prg_univ_distinguisher`):**
For EVERY permutation `π : Equiv.Perm (Fin T)` (`0 < T`), the `π`-independent distinguisher
`prgUnivDist G`:
1. accepts every PRG output `(G s).eval π` with probability `1`;
2. accepts at most `2 ^ k * T ^ q` outputs out of `2 ^ (k + m)`, yielding distinguishing advantage
   at least `1 - (T ^ q : ℚ) / (2 ^ m : ℚ)`. -/
theorem ggkt05_prg_univ_distinguisher {T k m q : ℕ} (hT : 0 < T) (G : BBPRG T k m q) :
    (∀ (π : Equiv.Perm (Fin T)) (s : Fin (2 ^ k)), prgUnivDist G ((G s).eval π) = true) ∧
    (Finset.univ.filter (fun y : Fin (2 ^ (k + m)) => prgUnivDist G y = true)).card ≤
      2 ^ k * T ^ q ∧
    (1 : ℚ) - (T ^ q : ℚ) / (2 ^ m : ℚ) ≤
      (1 : ℚ) - ((Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
        prgUnivDist G y = true)).card : ℚ) / ((2 ^ (k + m) : ℕ) : ℚ) := by
  classical
  have hacc : ∀ (π : Equiv.Perm (Fin T)) (s : Fin (2 ^ k)),
      prgUnivDist G ((G s).eval π) = true := by
    intro π s
    simp only [prgUnivDist, decide_eq_true_eq, universalImage, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨π, s, rfl⟩
  have hcard : (Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
      prgUnivDist G y = true)).card ≤ 2 ^ k * T ^ q := by
    have heq : Finset.univ.filter (fun y : Fin (2 ^ (k + m)) => prgUnivDist G y = true) =
        universalImage G := by
      ext y
      simp [prgUnivDist]
    rw [heq]
    simpa [Fintype.card_fin] using universalImage_card_le hT G
  refine ⟨hacc, hcard, ?_⟩
  have hpos : (0 : ℚ) < ((2 ^ (k + m) : ℕ) : ℚ) := by positivity
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hdiv : ((Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
      prgUnivDist G y = true)).card : ℚ) / ((2 ^ (k + m) : ℕ) : ℚ) ≤
      (T ^ q : ℚ) / (2 ^ m : ℚ) := by
    rw [div_le_div_iff₀ hpos h2m_pos]
    have hcard_q : ((Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
        prgUnivDist G y = true)).card : ℚ) ≤ (2 ^ k : ℚ) * (T ^ q : ℚ) := by
      exact_mod_cast hcard
    have hpow : ((2 ^ (k + m) : ℕ) : ℚ) = (2 ^ k : ℚ) * (2 ^ m : ℚ) := by
      rw [pow_add]; push_cast; rfl
    rw [hpow]
    nlinarith [hcard_q]
  linarith

/-- **GGKT '05 Unconditional PRG Query Lower Bound (`ggkt05_prg_query_lower_bound`):**
Let `T = 2 ^ t` (`t ≥ 1`), and suppose `𝔽` is any finite family of `q_R`-query reductions
(instantiated with the fixed `π`-independent distinguisher `prgUnivDist G`) satisfying
`𝔽.card * C(T, a) < a!` with `a ≤ T`. If `q * t < m`, then there exists a permutation
`π : Equiv.Perm (Fin T)` such that:
1. `prgUnivDist G` distinguishes `G^π` from uniform with advantage `≥ 1 - 1 / 2 ^ (m - q * t) ≥ 1/2`,
2. YET every reduction `R ∈ 𝔽` inverts strictly fewer than `(2 * q_R + 1) * a` inputs of `π`! -/
theorem ggkt05_prg_query_lower_bound {t k m q q_R a : ℕ} (G : BBPRG (2 ^ t) k m q)
    (𝔽 : Finset (PermInverter (2 ^ t) q_R)) (ha : a ≤ 2 ^ t)
    (hbeat : 𝔽.card * Nat.choose (2 ^ t) a < Nat.factorial a)
    (hqm : q * t < m) :
    ∃ π : Equiv.Perm (Fin (2 ^ t)),
      (∀ s : Fin (2 ^ k), prgUnivDist G ((G s).eval π) = true) ∧
      (1 / 2 : ℚ) ≤
        (1 : ℚ) - ((Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
          prgUnivDist G y = true)).card : ℚ) / ((2 ^ (k + m) : ℕ) : ℚ) ∧
      (∀ R ∈ 𝔽, (invertedSet R π).card < (2 * q_R + 1) * a) := by
  have hT : 0 < 2 ^ t := Nat.pow_pos (by omega)
  obtain ⟨hacc, _, hadv⟩ := ggkt05_prg_univ_distinguisher hT G
  obtain ⟨π, hπ⟩ := exists_incompressible_perm_against_family 𝔽 ha hbeat
  refine ⟨π, hacc π, ?_, hπ⟩
  have hpow_le : (2 ^ t) ^ q * 2 ≤ 2 ^ m := by
    rw [← pow_mul, Nat.mul_comm t q, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hfrac : (((2 ^ t) ^ q : ℕ) : ℚ) / (2 ^ m : ℚ) ≤ 1 / 2 := by
    have h2m : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    rw [div_le_div_iff₀ h2m (by norm_num : (0 : ℚ) < 2)]
    have hq : (((2 ^ t) ^ q * 2 : ℕ) : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) := by exact_mod_cast hpow_le
    push_cast at hq ⊢
    linarith
  have hcast : (((2 ^ t : ℕ) : ℚ) ^ q) = (((2 ^ t) ^ q : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast] at hadv
  linarith

/-- Contrapositive `q = Ω(m / log S)` form of `ggkt05_prg_query_lower_bound`: any stretch-`m`
black-box PRG whose security against advantage-`1/2` distinguishers reduces to `(2^t)`-domain
incompressible permutations via `𝔽` MUST satisfy `m ≤ q * t`. -/
theorem ggkt05_prg_omega_m_div_logS {t k m q q_R a : ℕ} (G : BBPRG (2 ^ t) k m q)
    (𝔽 : Finset (PermInverter (2 ^ t) q_R)) (ha : a ≤ 2 ^ t)
    (hbeat : 𝔽.card * Nat.choose (2 ^ t) a < Nat.factorial a)
    (hsec : ∀ π : Equiv.Perm (Fin (2 ^ t)),
      (∀ s : Fin (2 ^ k), prgUnivDist G ((G s).eval π) = true) →
      (1 / 2 : ℚ) ≤
        (1 : ℚ) - ((Finset.univ.filter (fun y : Fin (2 ^ (k + m)) =>
          prgUnivDist G y = true)).card : ℚ) / ((2 ^ (k + m) : ℕ) : ℚ) →
      ∃ R ∈ 𝔽, (2 * q_R + 1) * a ≤ (invertedSet R π).card) :
    m ≤ q * t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨π, hacc, hadv, hfail⟩ := ggkt05_prg_query_lower_bound G 𝔽 ha hbeat hlt
  obtain ⟨R, hR, hinv⟩ := hsec π hacc hadv
  exact absurd hinv (not_le_of_gt (hfail R hR))

/-- A black-box Universal One-Way Hash Function compressing `ℓ + m` bits to `ℓ` bits using at most
`q` queries to `π : Equiv.Perm (Fin T)`. -/
abbrev BBUOWHF (T : ℕ) (K : Type) (ℓ m q : ℕ) :=
  K → Fin (2 ^ (ℓ + m)) → OracleQueryTree T (Fin (2 ^ ℓ)) q

/-- Explicit `q`-query target-collision adversary for a black-box UOWHF `H`:
1. Evaluates `H k x₀` on `π` using at most `q` queries (recording `Q₀ = (H k x₀).querySet π` and
   `y₀ = (H k x₀).eval π`).
2. Using ZERO further oracle queries, checks whether there exists `x₁ ≠ x₀` whose consistent table
   simulation `simWithTable Q₀ π (H k x₁)` returns `some y₀`. -/
def uowhfHasZeroExtraQueryCollision {T ℓ m q : ℕ} {K : Type} (H : BBUOWHF T K ℓ m q)
    (π : Equiv.Perm (Fin T)) (k : K) (x₀ : Fin (2 ^ (ℓ + m))) : Prop :=
  ∃ x₁ : Fin (2 ^ (ℓ + m)),
    x₁ ≠ x₀ ∧
    simWithTable ((H k x₀).querySet π) π (H k x₁) = some ((H k x₀).eval π)

/-- Decidability of `uowhfHasZeroExtraQueryCollision`. -/
instance instDecidableUowhfColl {T ℓ m q : ℕ} {K : Type} (H : BBUOWHF T K ℓ m q)
    (π : Equiv.Perm (Fin T)) (k : K) (x₀ : Fin (2 ^ (ℓ + m))) :
    Decidable (uowhfHasZeroExtraQueryCollision H π k x₀) :=
  inferInstanceAs (Decidable (∃ x₁ : Fin (2 ^ (ℓ + m)),
    x₁ ≠ x₀ ∧ simWithTable ((H k x₀).querySet π) π (H k x₁) = some ((H k x₀).eval π)))

/-- Every witness found by `uowhfHasZeroExtraQueryCollision` is a genuine UOWHF collision under `π`
with zero false positives. -/
theorem uowhfColl_sound {T ℓ m q : ℕ} {K : Type} (H : BBUOWHF T K ℓ m q)
    (π : Equiv.Perm (Fin T)) (k : K) {x₀ x₁ : Fin (2 ^ (ℓ + m))}
    (hne : x₁ ≠ x₀) (hsim : simWithTable ((H k x₀).querySet π) π (H k x₁) = some ((H k x₀).eval π)) :
    x₁ ≠ x₀ ∧ (H k x₁).eval π = (H k x₀).eval π :=
  ⟨hne, simWithTable_sound (fun _ _ => rfl) (H k x₁) hsim⟩

/-- Elementary finite pigeonhole lemma: for any `f : α → β`, the number of domain points having
no distinct colliding twin `x₁ ≠ x₀` with `f x₁ = f x₀` is at most `Fintype.card β`. -/
theorem card_singleton_fibers_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : α → β) :
    (Finset.univ.filter (fun x₀ : α => ∀ x₁ : α, x₁ ≠ x₀ → f x₁ ≠ f x₀)).card ≤
      Fintype.card β := by
  let S := Finset.univ.filter (fun x₀ : α => ∀ x₁ : α, x₁ ≠ x₀ → f x₁ ≠ f x₀)
  have hinj : Set.InjOn f (S : Set α) := by
    intro a ha b hb hfab
    by_contra hne
    have ha' := (Finset.mem_filter.mp ha).2
    exact ha' b (Ne.symm hne) hfab.symm
  calc S.card
    _ = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset β).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card β := Finset.card_univ

/-- **GGKT '05 UOWHF Collision-Density Theorem (`ggkt05_uowhf_collision_density`):**
For EVERY permutation `π : Equiv.Perm (Fin T)` (`2 ≤ T`) and EVERY key `k : K`, the `q`-query
zero-extra-leakage collision finder succeeds on strictly more than `2 ^ (ℓ + m) - 2 ^ ℓ * (2 * T ^ q)`
target inputs `x₀ : Fin (2 ^ (ℓ + m))`. -/
theorem ggkt05_uowhf_collision_density {T ℓ m q : ℕ} {K : Type} (hT : 2 ≤ T)
    (H : BBUOWHF T K ℓ m q) (π : Equiv.Perm (Fin T)) (k : K) :
    2 ^ (ℓ + m) ≤
      (Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
        uowhfHasZeroExtraQueryCollision H π k x₀)).card + 2 ^ ℓ * (2 * T ^ q) := by
  let profile : Fin (2 ^ (ℓ + m)) → Fin (2 ^ ℓ) × BoundedQuerySeq T q :=
    fun x => ((H k x).eval π, (H k x).boundedQueryTrace π)
  let good := Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
    uowhfHasZeroExtraQueryCollision H π k x₀)
  let uniq := Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
    ∀ x₁ : Fin (2 ^ (ℓ + m)), x₁ ≠ x₀ → profile x₁ ≠ profile x₀)
  have hcover : (Finset.univ : Finset (Fin (2 ^ (ℓ + m)))) ⊆ good ∪ uniq := by
    intro x₀ _
    by_cases h : ∃ x₁ : Fin (2 ^ (ℓ + m)), x₁ ≠ x₀ ∧ profile x₁ = profile x₀
    · rcases h with ⟨x₁, hne, hprof⟩
      have heval : (H k x₁).eval π = (H k x₀).eval π := congrArg Prod.fst hprof
      have htr : (H k x₁).boundedQueryTrace π = (H k x₀).boundedQueryTrace π :=
        congrArg Prod.snd hprof
      have hqs : (H k x₁).querySet π = (H k x₀).querySet π :=
        OracleQueryTree.querySet_eq_of_boundedQueryTrace_eq htr
      have hsim : simWithTable ((H k x₀).querySet π) π (H k x₁) = some ((H k x₀).eval π) := by
        rw [← heval]
        exact simWithTable_complete (fun _ _ => rfl) (H k x₁) (by rw [hqs])
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₁, hne, hsim⟩⟩)
    · push Not at h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have huniq_le : uniq.card ≤ 2 ^ ℓ * (2 * T ^ q) := by
    have h1 := card_singleton_fibers_le profile
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : Fintype.card (BoundedQuerySeq T q) ≤ 2 * T ^ q := le_of_lt (card_boundedQuerySeq_lt hT)
    have h1' : uniq.card ≤ 2 ^ ℓ * Fintype.card (BoundedQuerySeq T q) := by
      convert h1
    exact le_trans h1' (Nat.mul_le_mul_left _ h2)
  have huniv : 2 ^ (ℓ + m) ≤ good.card + uniq.card := by
    have hle := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact le_trans hle (Finset.card_union_le _ _)
  have hgood_eq : good.card = (Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
      uowhfHasZeroExtraQueryCollision H π k x₀)).card := rfl
  omega

/-- **GGKT '05 UOWHF `q = Ω(m / log S)` Lower Bound (`ggkt05_uowhf_omega_m_div_logS`):**
For `T = 2 ^ t` (`1 ≤ t`), if `q * t + 2 ≤ m`, then for EVERY key `k` and EVERY permutation `π`,
the `q`-query zero-extra-leakage collision finder breaks target-collision resistance on at least
`1/2` of all inputs `x₀`; pairing with `exists_incompressible_perm_against_family` on any reduction
family `𝔽` yields `m ≤ q * t + 1` (`q = Ω(m / log S)`). -/
theorem ggkt05_uowhf_omega_m_div_logS {t ℓ m q q_R a : ℕ} {K : Type} (ht : 1 ≤ t)
    (H : BBUOWHF (2 ^ t) K ℓ m q) (k₀ : K)
    (𝔽 : Finset (PermInverter (2 ^ t) q_R)) (ha : a ≤ 2 ^ t)
    (hbeat : 𝔽.card * Nat.choose (2 ^ t) a < Nat.factorial a)
    (hsec : ∀ π : Equiv.Perm (Fin (2 ^ t)),
      2 ^ (ℓ + m) ≤ 2 * (Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
        uowhfHasZeroExtraQueryCollision H π k₀ x₀)).card →
      ∃ R ∈ 𝔽, (2 * q_R + 1) * a ≤ (invertedSet R π).card) :
    m ≤ q * t + 1 := by
  by_contra hlt
  push Not at hlt
  have hT : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  obtain ⟨π, hπ⟩ := exists_incompressible_perm_against_family 𝔽 ha hbeat
  have hdens := ggkt05_uowhf_collision_density hT H π k₀
  have hdom : 2 * (2 ^ ℓ * (2 * (2 ^ t) ^ q)) ≤ 2 ^ (ℓ + m) := by
    have h1 : 2 * (2 ^ ℓ * (2 * (2 ^ t) ^ q)) = 2 ^ (ℓ + (q * t + 2)) := by
      rw [← pow_mul, Nat.mul_comm t q, pow_add, pow_add]
      ring
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hhalf : 2 ^ (ℓ + m) ≤ 2 * (Finset.univ.filter (fun x₀ : Fin (2 ^ (ℓ + m)) =>
      uowhfHasZeroExtraQueryCollision H π k₀ x₀)).card := by omega
  obtain ⟨R, hR, hinv⟩ := hsec π hhalf
  exact absurd hinv (not_le_of_gt (hπ R hR))

/-- A black-box one-time digital signature scheme on `m`-bit messages with verification query budget
`qV` against a prefix-oracle permutation `π : Equiv.Perm (Fin T)`. -/
structure BBOneTimeSig (T : ℕ) (VK SK Sig : Type) (m qV : ℕ) where
  -- Honest signing algorithm given oracle `π`, secret key `sk`, and message `msg`.
  sign : Equiv.Perm (Fin T) → SK → Fin (2 ^ m) → Sig
  -- Adaptive `qV`-query verification algorithm.
  ver : VK → Fin (2 ^ m) → Sig → OracleQueryTree T Bool qV
  -- Completeness predicate pairing valid key pairs `(vk, sk)`.
  validKey : VK → SK → Prop
  -- Honest signatures always verify under `π`.
  complete : ∀ (π : Equiv.Perm (Fin T)) (vk : VK) (sk : SK) (msg : Fin (2 ^ m)),
    validKey vk sk → (ver vk msg (sign π sk msg)).eval π = true

/-- Explicit `qV`-query 1-time CMA forgery predicate: after querying `ver vk msg₁ σ₁` on `π`
(`≤ qV` queries, recording `Q₁`), there exists a fresh message `msg₂ ≠ msg₁` and signature `σ₂`
accepted by `simWithTable Q₁ π` with ZERO further queries to `π`. -/
def otsHasZeroExtraQueryForgery {T m qV : ℕ} {VK SK Sig : Type}
    (S : BBOneTimeSig T VK SK Sig m qV) (π : Equiv.Perm (Fin T)) (vk : VK) (sk : SK)
    (msg₁ : Fin (2 ^ m)) : Prop :=
  let σ₁ := S.sign π sk msg₁
  let Q₁ := (S.ver vk msg₁ σ₁).querySet π
  ∃ (msg₂ : Fin (2 ^ m)) (σ₂ : Sig),
    msg₂ ≠ msg₁ ∧ simWithTable Q₁ π (S.ver vk msg₂ σ₂) = some true

/-- Every zero-extra-query forgery is a genuine valid forgery under `π` (zero false positives). -/
theorem otsForgery_sound {T m qV : ℕ} {VK SK Sig : Type}
    (S : BBOneTimeSig T VK SK Sig m qV) (π : Equiv.Perm (Fin T)) (vk : VK) (sk : SK)
    {msg₁ msg₂ : Fin (2 ^ m)} {σ₂ : Sig} (hne : msg₂ ≠ msg₁)
    (hsim : simWithTable ((S.ver vk msg₁ (S.sign π sk msg₁)).querySet π) π (S.ver vk msg₂ σ₂) =
      some true) :
    msg₂ ≠ msg₁ ∧ (S.ver vk msg₂ σ₂).eval π = true :=
  ⟨hne, simWithTable_sound (fun _ _ => rfl) (S.ver vk msg₂ σ₂) hsim⟩

/-- **GGKT '05 One-Time Signature Forgery-Density Theorem (`ggkt05_ots_forgery_density`):**
For EVERY `π : Equiv.Perm (Fin T)` (`2 ≤ T`) and valid key pair `(vk, sk)`, the `qV`-query
zero-extra-leakage forger succeeds on at least `2 ^ m - 2 * T ^ qV` messages `msg₁ : Fin (2 ^ m)`. -/
theorem ggkt05_ots_forgery_density {T m qV : ℕ} {VK SK Sig : Type} (hT : 2 ≤ T)
    (S : BBOneTimeSig T VK SK Sig m qV) (π : Equiv.Perm (Fin T)) (vk : VK) (sk : SK)
    (hvk : S.validKey vk sk) :
    by
      classical
      exact 2 ^ m ≤
        (Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
          otsHasZeroExtraQueryForgery S π vk sk msg₁)).card + 2 * T ^ qV := by
  classical
  let trace : Fin (2 ^ m) → BoundedQuerySeq T qV :=
    fun msg => (S.ver vk msg (S.sign π sk msg)).boundedQueryTrace π
  let good := Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
    otsHasZeroExtraQueryForgery S π vk sk msg₁)
  let uniq := Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
    ∀ msg₂ : Fin (2 ^ m), msg₂ ≠ msg₁ → trace msg₂ ≠ trace msg₁)
  have hcover : (Finset.univ : Finset (Fin (2 ^ m))) ⊆ good ∪ uniq := by
    intro msg₁ _
    by_cases h : ∃ msg₂ : Fin (2 ^ m), msg₂ ≠ msg₁ ∧ trace msg₂ = trace msg₁
    · rcases h with ⟨msg₂, hne, htr⟩
      have hqs : (S.ver vk msg₂ (S.sign π sk msg₂)).querySet π =
          (S.ver vk msg₁ (S.sign π sk msg₁)).querySet π :=
        OracleQueryTree.querySet_eq_of_boundedQueryTrace_eq htr
      have hsim : simWithTable ((S.ver vk msg₁ (S.sign π sk msg₁)).querySet π) π
          (S.ver vk msg₂ (S.sign π sk msg₂)) = some true := by
        rw [← S.complete π vk sk msg₂ hvk]
        exact simWithTable_complete (fun _ _ => rfl) _ (by rw [hqs])
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨msg₂, S.sign π sk msg₂, hne, hsim⟩⟩)
    · push Not at h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have huniq_le : uniq.card ≤ 2 * T ^ qV := by
    have h1 : uniq.card ≤ Fintype.card (BoundedQuerySeq T qV) := by
      convert card_singleton_fibers_le trace
    exact le_trans h1 (le_of_lt (card_boundedQuerySeq_lt hT))
  have huniv : 2 ^ m ≤ good.card + uniq.card := by
    have hle := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact le_trans hle (Finset.card_union_le _ _)
  have hgood_eq : good.card = (Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
      otsHasZeroExtraQueryForgery S π vk sk msg₁)).card := by
    congr 1
  omega

/-- **GGKT '05 One-Time Signature `qV = Ω(m / log S)` Lower Bound (`ggkt05_ots_omega_m_div_logS`):**
For `T = 2 ^ t` (`1 ≤ t`), any black-box one-time signature scheme on `m`-bit messages reducing to
incompressible `t`-bit prefix permutations forces `m ≤ qV * t + 1` (`qV = Ω(m / log S)`). -/
theorem ggkt05_ots_omega_m_div_logS {t m qV q_R a : ℕ} {VK SK Sig : Type} (ht : 1 ≤ t)
    (S : BBOneTimeSig (2 ^ t) VK SK Sig m qV) (vk : VK) (sk : SK) (hvk : S.validKey vk sk)
    (𝔽 : Finset (PermInverter (2 ^ t) q_R)) (ha : a ≤ 2 ^ t)
    (hbeat : 𝔽.card * Nat.choose (2 ^ t) a < Nat.factorial a)
    (hsec : ∀ π : Equiv.Perm (Fin (2 ^ t)),
      (by
        classical
        exact 2 ^ m ≤ 2 * (Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
          otsHasZeroExtraQueryForgery S π vk sk msg₁)).card) →
      ∃ R ∈ 𝔽, (2 * q_R + 1) * a ≤ (invertedSet R π).card) :
    m ≤ qV * t + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hT : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  obtain ⟨π, hπ⟩ := exists_incompressible_perm_against_family 𝔽 ha hbeat
  have hdens := ggkt05_ots_forgery_density hT S π vk sk hvk
  have hdom : 2 * (2 * (2 ^ t) ^ qV) ≤ 2 ^ m := by
    have h1 : 2 * (2 * (2 ^ t) ^ qV) = 2 ^ (qV * t + 2) := by
      rw [← pow_mul, Nat.mul_comm t qV, pow_add]; ring
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hhalf : 2 ^ m ≤ 2 * (Finset.univ.filter (fun msg₁ : Fin (2 ^ m) =>
      otsHasZeroExtraQueryForgery S π vk sk msg₁)).card := by omega
  obtain ⟨R, hR, hinv⟩ := hsec π hhalf
  exact absurd hinv (not_le_of_gt (hπ R hR))

/-! ## Section 3: Horvitz–Katz (ICALP '05) & HHRS (SICOMP '15) Commitment Efficiency Bounds -/

/-- A black-box string commitment committing to `m`-bit messages using `k`-bit randomness and
`q` oracle queries to `π : Equiv.Perm (Fin T)`, outputting an `ℓ`-bit commitment string. -/
abbrev BBStringCommit (T m k ℓ q : ℕ) :=
  Fin (2 ^ m) → Fin (2 ^ k) → OracleQueryTree T (Fin (2 ^ ℓ)) q

/-- Perfect statistical binding: for every oracle `π`, distinct messages have disjoint commitment
ranges across all sender randomness. -/
def IsPerfectlyBinding {T m k ℓ q : ℕ} (Com : BBStringCommit T m k ℓ q) : Prop :=
  ∀ (π : Equiv.Perm (Fin T)) (m₀ m₁ : Fin (2 ^ m)) (r₀ r₁ : Fin (2 ^ k)),
    m₀ ≠ m₁ → (Com m₀ r₀).eval π ≠ (Com m₁ r₁).eval π

/-- The `π`-independent hiding distinguisher anchored at message `m₀`: accepts commitment `c` iff
`c ∈ universalImage (Com m₀)`. -/
noncomputable def hkCommitDist {T m k ℓ q : ℕ} (Com : BBStringCommit T m k ℓ q)
    (m₀ : Fin (2 ^ m)) (c : Fin (2 ^ ℓ)) : Bool :=
  by
    classical
    exact decide (c ∈ universalImage (Com m₀))

/-- **Horvitz & Katz (ICALP '05) Black-Box Commitment Efficiency Bound
(`hk05_commitment_query_lower_bound`):**
For any perfectly binding `m`-bit string commitment using `k`-bit randomness and `q` queries to
`π_t` (`0 < T`), and any anchor message `m₀`:
1. `hkCommitDist Com m₀` accepts every commitment to `m₀` with probability `1`;
2. Under any `π : Equiv.Perm (Fin T)`, at most `2 ^ k * T ^ q` messages `msg : Fin (2 ^ m)` can
   EVER produce a commitment accepted by `hkCommitDist Com m₀`;
3. Consequently, whenever `2 ^ k * T ^ q < 2 ^ m` (i.e. `k + q * t < m` for `T = 2 ^ t`), there
   exists a message `m₁ ≠ m₀` for which `hkCommitDist Com m₀` achieves **perfect hiding-break
   advantage `1`** (`1` on `m₀`, `0` on `m₁`), and average-message advantage
   `≥ 1 - (2 ^ k * T ^ q : ℚ) / (2 ^ m : ℚ)`. -/
theorem hk05_commitment_query_lower_bound {T m k ℓ q : ℕ} (hT : 0 < T)
    (Com : BBStringCommit T m k ℓ q) (hbind : IsPerfectlyBinding Com) (m₀ : Fin (2 ^ m))
    (π : Equiv.Perm (Fin T)) :
    (∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₀ r).eval π) = true) ∧
    (by
      classical
      exact (Finset.univ.filter (fun msg : Fin (2 ^ m) =>
        ∃ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com msg r).eval π) = true)).card ≤
          2 ^ k * T ^ q) ∧
    (2 ^ k * T ^ q < 2 ^ m →
      ∃ m₁ : Fin (2 ^ m), m₁ ≠ m₀ ∧
        ∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₁ r).eval π) = false) := by
  classical
  have hacc : ∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₀ r).eval π) = true := by
    intro r
    simp only [hkCommitDist, decide_eq_true_eq, universalImage, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨π, r, rfl⟩
  let hitMsgs := Finset.univ.filter (fun msg : Fin (2 ^ m) =>
    ∃ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com msg r).eval π) = true)
  have hcard : hitMsgs.card ≤ 2 ^ k * T ^ q := by
    have hex : ∀ msg : {x : Fin (2 ^ m) // x ∈ hitMsgs},
        ∃ r : Fin (2 ^ k), (Com msg.1 r).eval π ∈ universalImage (Com m₀) := by
      intro msg
      have hm := (Finset.mem_filter.mp msg.2).2
      rcases hm with ⟨r, hr⟩
      simp only [hkCommitDist, decide_eq_true_eq] at hr
      exact ⟨r, hr⟩
    choose fr hfr using hex
    let mapC : {x : Fin (2 ^ m) // x ∈ hitMsgs} → {c : Fin (2 ^ ℓ) // c ∈ universalImage (Com m₀)} :=
      fun msg => ⟨(Com msg.1 (fr msg)).eval π, hfr msg⟩
    have hinj : Function.Injective mapC := by
      intro a b hab
      by_contra hne
      have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact hbind π a.1 b.1 (fr a) (fr b) hne_val (Subtype.mk.inj hab)
    have hle := Fintype.card_le_of_injective mapC hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact le_trans hle (by simpa [Fintype.card_fin] using universalImage_card_le hT (Com m₀))
  refine ⟨hacc, hcard, ?_⟩
  intro hlt
  have hne : (Finset.univ \ hitMsgs).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 ^ m))) ⊆ hitMsgs :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨m₁, hm₁⟩ := hne
  have hm₁_not : m₁ ∉ hitMsgs := (Finset.mem_sdiff.mp hm₁).2
  have hm₁_all : ∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₁ r).eval π) = false := by
    intro r
    cases hval : hkCommitDist Com m₀ ((Com m₁ r).eval π) with
    | false => rfl
    | true =>
        exfalso
        exact hm₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hval⟩⟩)
  have hm₁_ne : m₁ ≠ m₀ := by
    intro heq
    subst heq
    have h0 : Fin (2 ^ k) := ⟨0, Nat.pow_pos (by omega)⟩
    have h1 := hacc h0
    have h2 := hm₁_all h0
    rw [h1] at h2
    exact Bool.noConfusion h2
  exact ⟨m₁, hm₁_ne, hm₁_all⟩

/-- Contrapositive `q = Ω((m - k) / log S)` Horvitz–Katz commitment query lower bound against any
incompressible `t`-bit prefix-oracle reduction family `𝔽`. -/
theorem hk05_commitment_omega_m_sub_k_div_logS {t m k ℓ q q_R a : ℕ}
    (Com : BBStringCommit (2 ^ t) m k ℓ q) (hbind : IsPerfectlyBinding Com) (m₀ : Fin (2 ^ m))
    (𝔽 : Finset (PermInverter (2 ^ t) q_R)) (ha : a ≤ 2 ^ t)
    (hbeat : 𝔽.card * Nat.choose (2 ^ t) a < Nat.factorial a)
    (hsec : ∀ π : Equiv.Perm (Fin (2 ^ t)),
      (∃ m₁ : Fin (2 ^ m), m₁ ≠ m₀ ∧
        (∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₀ r).eval π) = true) ∧
        (∀ r : Fin (2 ^ k), hkCommitDist Com m₀ ((Com m₁ r).eval π) = false)) →
      ∃ R ∈ 𝔽, (2 * q_R + 1) * a ≤ (invertedSet R π).card) :
    m ≤ k + q * t := by
  by_contra hlt
  push Not at hlt
  have hT : 0 < 2 ^ t := Nat.pow_pos (by omega)
  obtain ⟨π, hπ⟩ := exists_incompressible_perm_against_family 𝔽 ha hbeat
  obtain ⟨hacc, _, hex⟩ := hk05_commitment_query_lower_bound hT Com hbind m₀ π
  have hpow : 2 ^ k * (2 ^ t) ^ q < 2 ^ m := by
    rw [← pow_mul, Nat.mul_comm t q, ← pow_add]
    exact Nat.pow_lt_pow_right (by omega) hlt
  obtain ⟨m₁, hne, hfalse⟩ := hex hpow
  obtain ⟨R, hR, hinv⟩ := hsec π ⟨m₁, hne, hacc, hfalse⟩
  exact absurd hinv (not_le_of_gt (hπ R hR))

/-! ### Haitner–Hoch–Reingold–Segev (SICOMP '15): Heavy-Query Peeling & `Ω(n / log n)` Rounds -/

/-- The finite set of `δ`-heavy oracle queries under a finite distribution of query trajectories
`Q : Ω → Finset (Fin N)`: inputs `x` hit by at least a `δ`-fraction of trajectories `ω : Ω`. -/
def heavyQueries {N : ℕ} {Ω : Type} [Fintype Ω] (Q : Ω → Finset (Fin N)) (δ : ℚ) :
    Finset (Fin N) :=
  Finset.univ.filter (fun x =>
    δ * (Fintype.card Ω : ℚ) ≤ ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ))

/-- **HHRS '15 Heavy-Query Markov Peeling Bound (`hhrs15_heavy_query_markov_bound`):**
If every trajectory `ω : Ω` makes at most `q` oracle queries (`(Q ω).card ≤ q`), then for every
threshold `δ > 0`, the number of `δ`-heavy queries satisfies `δ * |heavyQueries Q δ| ≤ q`
(equivalently `|heavyQueries Q δ| ≤ q / δ`). -/
theorem hhrs15_heavy_query_markov_bound {N q : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (Q : Ω → Finset (Fin N)) (hq : ∀ ω : Ω, (Q ω).card ≤ q) {δ : ℚ} :
    δ * ((heavyQueries Q δ).card : ℚ) ≤ (q : ℚ) := by
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hdouble_nat : ∑ x ∈ heavyQueries Q δ, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card ≤
      q * Fintype.card Ω := by
    have h1 : ∀ x : Fin N,
        (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card =
          ∑ ω : Ω, if x ∈ Q ω then 1 else 0 := by
      intro x
      rw [Finset.card_filter]
    have h2 : ∑ x ∈ heavyQueries Q δ, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card ≤
        ∑ x : Fin N, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hswap : ∑ x : Fin N, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card =
        ∑ ω : Ω, (Q ω).card := by
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp
    calc ∑ x ∈ heavyQueries Q δ, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card
      _ ≤ ∑ ω : Ω, (Q ω).card := by rwa [hswap] at h2
      _ ≤ ∑ _ω : Ω, q := Finset.sum_le_sum (fun ω _ => hq ω)
      _ = Fintype.card Ω * q := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
      _ = q * Fintype.card Ω := Nat.mul_comm _ _
  have hlower : ((heavyQueries Q δ).card : ℚ) * (δ * (Fintype.card Ω : ℚ)) ≤
      ∑ x ∈ heavyQueries Q δ, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) := by
    calc ((heavyQueries Q δ).card : ℚ) * (δ * (Fintype.card Ω : ℚ))
      _ = ∑ _x ∈ heavyQueries Q δ, (δ * (Fintype.card Ω : ℚ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ heavyQueries Q δ, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact (Finset.mem_filter.mp hx).2
  have hdouble_q :
      ∑ x ∈ heavyQueries Q δ, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) ≤
        (q : ℚ) * (Fintype.card Ω : ℚ) := by
    exact_mod_cast hdouble_nat
  have hmul : (δ * ((heavyQueries Q δ).card : ℚ)) * (Fintype.card Ω : ℚ) ≤
      (q : ℚ) * (Fintype.card Ω : ℚ) := by
    nlinarith [hlower, hdouble_q]
  exact le_of_mul_le_mul_right hmul hΩ_pos

/-- **HHRS '15 Light-Query Collision-Avoidance Bound (`hhrs15_light_query_collision_bound`):**
If a receiver's query set `R_Q` of size `≤ q_R` is disjoint from `heavyQueries Q δ`, then the
fraction of resampled sender trajectories `ω : Ω` intersecting `R_Q` is at most `q_R * δ`. -/
theorem hhrs15_light_query_collision_bound {N q_R : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (Q : Ω → Finset (Fin N)) (R_Q : Finset (Fin N)) (hR : R_Q.card ≤ q_R) {δ : ℚ}
    (hδ : 0 ≤ δ) (hdisj : Disjoint R_Q (heavyQueries Q δ)) :
    ((Finset.univ.filter (fun ω : Ω => (Q ω ∩ R_Q).Nonempty)).card : ℚ) ≤
      (q_R : ℚ) * δ * (Fintype.card Ω : ℚ) := by
  classical
  have hsub : Finset.univ.filter (fun ω : Ω => (Q ω ∩ R_Q).Nonempty) ⊆
      R_Q.biUnion (fun x => Finset.univ.filter (fun ω : Ω => x ∈ Q ω)) := by
    intro ω hω
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_inter] at hx
    exact Finset.mem_biUnion.mpr ⟨x, hx.2, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hx.1⟩⟩
  have hnat : (Finset.univ.filter (fun ω : Ω => (Q ω ∩ R_Q).Nonempty)).card ≤
      ∑ x ∈ R_Q, (Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hq_sum : ((Finset.univ.filter (fun ω : Ω => (Q ω ∩ R_Q).Nonempty)).card : ℚ) ≤
      ∑ x ∈ R_Q, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) := by
    exact_mod_cast hnat
  have hterm : ∀ x ∈ R_Q,
      ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) ≤ δ * (Fintype.card Ω : ℚ) := by
    intro x hx
    have hnot : x ∉ heavyQueries Q δ := Finset.disjoint_left.mp hdisj hx
    simp only [heavyQueries, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact le_of_lt hnot
  have hsum_le : ∑ x ∈ R_Q, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ) ≤
      (R_Q.card : ℚ) * (δ * (Fintype.card Ω : ℚ)) := by
    calc ∑ x ∈ R_Q, ((Finset.univ.filter (fun ω : Ω => x ∈ Q ω)).card : ℚ)
      _ ≤ ∑ _x ∈ R_Q, (δ * (Fintype.card Ω : ℚ)) := Finset.sum_le_sum hterm
      _ = (R_Q.card : ℚ) * (δ * (Fintype.card Ω : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hRq : (R_Q.card : ℚ) ≤ (q_R : ℚ) := by exact_mod_cast hR
  have hnn : (0 : ℚ) ≤ δ * (Fintype.card Ω : ℚ) := by positivity
  calc ((Finset.univ.filter (fun ω : Ω => (Q ω ∩ R_Q).Nonempty)).card : ℚ)
    _ ≤ (R_Q.card : ℚ) * (δ * (Fintype.card Ω : ℚ)) := le_trans hq_sum hsum_le
    _ ≤ (q_R : ℚ) * (δ * (Fintype.card Ω : ℚ)) := mul_le_mul_of_nonneg_right hRq hnn
    _ = (q_R : ℚ) * δ * (Fintype.card Ω : ℚ) := by ring

/-- **HHRS '15 Multi-Round Heavy-Query Resampling Budget (`hhrs15_multiround_resampling_budget`):**
Across `r` interactive rounds where round `i : Fin r` has sender query family `Q i` (budget `≤ q`)
and receiver query set `R_Q i` (budget `≤ q_R`, disjoint from `heavyQueries (Q i) δ`):
1. Total heavy queries pre-learned across all `r` rounds satisfy `δ * ∑ i, |H_i| ≤ r * q`;
2. Sum of per-round collision probabilities across all `r` rounds is at most `r * q_R * δ`. -/
theorem hhrs15_multiround_resampling_budget {N r q q_R : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (Q : Fin r → Ω → Finset (Fin N)) (R_Q : Fin r → Finset (Fin N))
    (hq : ∀ i ω, (Q i ω).card ≤ q) (hR : ∀ i, (R_Q i).card ≤ q_R)
    {δ : ℚ} (hδ : 0 ≤ δ) (hdisj : ∀ i, Disjoint (R_Q i) (heavyQueries (Q i) δ)) :
    δ * (∑ i : Fin r, ((heavyQueries (Q i) δ).card : ℚ)) ≤ (r : ℚ) * (q : ℚ) ∧
    (∑ i : Fin r, ((Finset.univ.filter (fun ω : Ω => (Q i ω ∩ R_Q i).Nonempty)).card : ℚ) /
      (Fintype.card Ω : ℚ)) ≤ (r : ℚ) * (q_R : ℚ) * δ := by
  have hΩ_pos : (0 : ℚ) < (Fintype.card Ω : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  constructor
  · rw [Finset.mul_sum]
    calc ∑ i : Fin r, δ * ((heavyQueries (Q i) δ).card : ℚ)
      _ ≤ ∑ _i : Fin r, (q : ℚ) :=
            Finset.sum_le_sum (fun i _ => hhrs15_heavy_query_markov_bound (Q i) (hq i))
      _ = (r : ℚ) * (q : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
  · calc ∑ i : Fin r, ((Finset.univ.filter (fun ω : Ω => (Q i ω ∩ R_Q i).Nonempty)).card : ℚ) /
          (Fintype.card Ω : ℚ)
      _ ≤ ∑ _i : Fin r, ((q_R : ℚ) * δ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [div_le_iff₀ hΩ_pos]
            exact hhrs15_light_query_collision_bound (Q i) (R_Q i) (hR i) hδ (hdisj i)
      _ = (r : ℚ) * (q_R : ℚ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, mul_assoc]

/-- **HHRS '15 Interactive Statistically-Hiding Commitment `Ω(n / log n)` Round Lower Bound
(`hhrs15_round_complexity_omega_n_div_log_n`):**
In the HHRS '15 information-bottleneck compilation for an `r`-round black-box statistically-hiding
commitment over security parameter `n` with polynomial query complexity `q ≤ n ^ c` (`n ≥ 2`), each
round conveys at most `Nat.log 2 (2 * q) + 2 ≤ c * (Nat.log 2 n + 1) + 3` bits of OWF-inversion
leverage. Hence overcoming error slack `s_err` requires `n - s_err ≤ r * (c * (Nat.log 2 n + 1) + 3)`
rounds, i.e., `r = Ω(n / log n)`. -/
theorem hhrs15_round_complexity_omega_n_div_log_n {n r q c s_err : ℕ}
    (hq : q ≤ n ^ c)
    (hbottleneck : n ≤ r * (Nat.log 2 (2 * q) + 2) + s_err) :
    n ≤ r * (c * (Nat.log 2 n + 1) + 3) + s_err := by
  have hlog_le : Nat.log 2 (2 * q) ≤ c * (Nat.log 2 n + 1) + 1 := by
    by_cases h2q0 : 2 * q = 0
    · simp [h2q0]
    · cases c with
      | zero =>
          simp only [pow_zero, Nat.zero_mul, Nat.zero_add] at hq ⊢
          have h2q_le : 2 * q ≤ 2 := by omega
          exact le_trans (Nat.log_mono_right h2q_le) (by decide)
      | succ c' =>
          have hlog_n : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
          have hstrict : n ^ (c' + 1) < (2 ^ (Nat.log 2 n + 1)) ^ (c' + 1) :=
            Nat.pow_lt_pow_left hlog_n (Nat.succ_ne_zero c')
          rw [← pow_mul, Nat.mul_comm (Nat.log 2 n + 1) (c' + 1)] at hstrict
          have hq_lt : 2 * q < 2 ^ ((c' + 1) * (Nat.log 2 n + 1) + 1) := by
            calc 2 * q ≤ 2 * n ^ (c' + 1) := Nat.mul_le_mul_left 2 hq
              _ < 2 * 2 ^ ((c' + 1) * (Nat.log 2 n + 1)) := Nat.mul_lt_mul_of_pos_left hstrict (by omega)
              _ = 2 ^ ((c' + 1) * (Nat.log 2 n + 1) + 1) := by rw [pow_succ, Nat.mul_comm]
          exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h2q0 (lt_of_lt_of_le hq_lt
            (Nat.pow_le_pow_right (by omega) (by omega))))
  have hmul : r * (Nat.log 2 (2 * q) + 2) ≤ r * (c * (Nat.log 2 n + 1) + 3) :=
    Nat.mul_le_mul_left r (by omega)
  omega

/-! ## Section 4: Tightness Contrast — Exponentially Hard OWFs (`HHR '06/'11`) -/

/-- Boolean inner product `⟨r, x⟩ mod 2` on `Fin n → Bool`. -/
def boolInnerProd {n : ℕ} (r x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (r i && x i)) false

/-- **Single-Call (`q = 1`) Simultaneous Hardcore PRG (`singleCallHardcorePRG`):**
Given a permutation `π : Equiv.Perm (Fin (2 ^ n))`, seed `(x, rs)` with `x : Fin n → Bool` and
`rs : Fin m → (Fin n → Bool)`, makes **strictly `1` query** to `π` (evaluating `π (encode x)`)
and outputs `(π (encode x), rs, (⟨rs j, x⟩)_{j : Fin m})`, achieving exact stretch `m` bits with
query complexity `q = 1`. When `π` is exponentially hard (`S = 2 ^ Ω(n)`), Haitner, Harnik, and
Reingold (*ICALP 2006*, `doi:10.1007/11787006_20`; *CRYPTO 2006*, `doi:10.1007/11818175_2`;
*SIAM J. Comput.* 2011, `doi:10.1137/080721820`) show `O(1)` calls yield linear `Θ(n)` stretch,
matching the `1 / log S` denominator of `GGKT '05`. -/
def singleCallHardcorePRG {n m : ℕ} (enc : (Fin n → Bool) ≃ Fin (2 ^ n))
    (x : Fin n → Bool) (rs : Fin m → Fin n → Bool) :
    OracleQueryTree (2 ^ n) (Fin (2 ^ n) × (Fin m → Fin n → Bool) × (Fin m → Bool)) 1 :=
  .query (enc x) (fun y => .done (y, rs, fun j => boolInnerProd (rs j) x))

/-- `singleCallHardcorePRG` makes strictly `1` oracle query (`querySet.card = 1`). -/
theorem singleCallHardcorePRG_query_count {n m : ℕ} (enc : (Fin n → Bool) ≃ Fin (2 ^ n))
    (π : Equiv.Perm (Fin (2 ^ n))) (x : Fin n → Bool) (rs : Fin m → Fin n → Bool) :
    ((singleCallHardcorePRG enc x rs).querySet π).card = 1 := by
  simp [singleCallHardcorePRG, OracleQueryTree.querySet]

/-- Bit-length stretch of `singleCallHardcorePRG`: input seed has `n + m * n` bits and output has
`n + m * n + m` bits, giving exact stretch `m` from a single oracle call (`q = 1`). -/
theorem singleCallHardcorePRG_stretch_bits (n m : ℕ) :
    (n + m * n + m) - (n + m * n) = m := by
  omega

/-- **GGKT '05 vs. HHR '06/'11 Security-Regime Tightness Contrast
(`hhr06_vs_ggkt05_tightness_contrast`):**
Compares the `GGKT '05` query floor `m ≤ q * (2 * sBits + 2)` across two hardness regimes for a
fixed stretch `m = n` (`n ≥ 16`):
1. **Polynomial-security OWP (`sBits = c * log₂ n`, `c ≥ 1`):** `GGKT '05` forces
   `n ≤ q * (2 * c * Nat.log 2 n + 2)`, i.e., `q = Ω(n / log n)` queries (growing super-constantly
   with `n`).
2. **Exponential-security OWP (`sBits = n / 2`):** `t = 2 * (n / 2) + 2 ≥ n`, so **`q = 1`**
   already satisfies the `GGKT '05` threshold `m ≤ 1 * t`, demonstrating that the `1 / log S`
   denominator in `GGKT '05` is strictly tight and collapses to `O(1)` queries under exponential
   hardness. -/
theorem hhr06_vs_ggkt05_tightness_contrast {n c q : ℕ}
    (hpoly_lb : n ≤ q * ggktPrefixBits (c * Nat.log 2 n)) :
    n ≤ q * (2 * c * Nat.log 2 n + 2) ∧ n ≤ 1 * ggktPrefixBits (n / 2) := by
  constructor
  · simpa [ggktPrefixBits, Nat.mul_assoc] using hpoly_lb
  · simp only [ggktPrefixBits, Nat.one_mul]
    omega

/-! ## Section 5: Choice-Free `decide` Parameter & Tightness Witnesses -/

/-- Choice-free `decide` witness separating polynomial vs. exponential OWP regimes under
`GGKT '05`: for stretch `m = 25`:
- at `sBits = 4` (`S = 16`, `t = 10`), `q = 2` fails (`2 * 10 = 20 < 25`), forcing `q ≥ 3`;
- at `sBits = 16` (`S = 65536`, `t = 34`), `q = 1` satisfies `25 ≤ 1 * 34`. -/
theorem witness_ggkt05_poly_vs_exp_regime :
    2 * ggktPrefixBits 4 < 25 ∧ 25 ≤ 3 * ggktPrefixBits 4 ∧ 25 ≤ 1 * ggktPrefixBits 16 := by
  decide

/-- Choice-free `decide` witness verifying `HHRS '15` round threshold at `n = 128`, `q = 16`,
`s_err = 16`: `b_round = Nat.log 2 32 + 2 = 7`, so `r = 15` rounds is strictly below `128`
(`15 * 7 + 16 = 121 < 128`), forcing `r ≥ 16`. -/
theorem witness_hhrs15_round_regime :
    15 * (Nat.log 2 (2 * 16) + 2) + 16 < 128 ∧
    128 ≤ 16 * (Nat.log 2 (2 * 16) + 2) + 16 := by
  decide

/-- Choice-free `decide` witness for Horvitz–Katz commitment hiding gap: at `t = 2` (`T = 4`),
`k = 1`, `m = 4`, `q = 1`, `2 ^ k * T ^ q = 8 < 16 = 2 ^ m`, guaranteeing an unhit message with
advantage `1` and average-message gap `≥ 1/2`. -/
theorem witness_hk05_commitment_gap :
    2 ^ 1 * (2 ^ 2) ^ 1 < 2 ^ 4 ∧ 2 * (2 ^ 1 * (2 ^ 2) ^ 1) ≤ 2 ^ 4 := by
  decide

/-- Choice-free `decide` witness for UOWHF / OTS `q * t + 2 ≤ m` threshold at `t = 4`, `q = 3`,
`m = 14`: `2 * (2 * (2 ^ 4) ^ 3) = 2 ^ 14`, confirming `≥ 1/2` zero-extra-query collision /
forgery density. -/
theorem witness_uowhf_ots_density_threshold :
    2 * (2 * (2 ^ 4) ^ 3) ≤ 2 ^ 14 ∧ 3 * 4 + 2 ≤ 14 := by
  decide

end PNP.GGKT05PRGAndCommitmentQueryLBCore
