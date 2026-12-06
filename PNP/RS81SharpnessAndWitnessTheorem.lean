/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS81RelativizedCollapseTheoremsCore

/-!
# Rackoff–Seiferas (1981): Sharpness Contrasts & Executable `decide` Witnesses

This module proves three sharp boundary results and five executable `decide`-checked finite
witnesses accompanying our formalization of:

> Charles W. Rackoff and Joel I. Seiferas,
> *"Limitations on Separating Nondeterministic Complexity Classes"*,
> *SIAM Journal on Computing* **10**(4):742–745 (November 1981), `doi:10.1137/0210057`.

## Main Results

1. **Sharpness Contrast 1 — Oracle Query-Length Budget Sharpness
   (`rs81_query_length_needed_for_collapse`):**
   - **Tag-Length Pigeonhole Lower Bound (`rs81_short_query_tag_collision`,
     `rs81_tag_length_log_lower_bound`):** Any injective tagging of `M` machine indices and all
     length-`n` binary words into queries of length `≤ L` strictly requires
     `M * 2 ^ n < 2 ^ (L + 1)` (hence `Nat.log 2 M + n ≤ L`). In particular, any query budget
     `B < n` forces collisions on `{0, 1}^n`.
   - **Operational Query-Length Separation (`rs81_query_length_needed_for_collapse`):**
     For the linear-time oracle language `oracleMemLang A x := A x` (`InDTIMERel A (n + 1)`),
     whenever a query-length cap `B` satisfies `∃ n, B n < n` (including every constant cap
     `B n = C` and every sublinear cap `B n = n / 2`), NO program `p : NOracleProg` and time
     bound `t` can decide `oracleMemLang A` uniformly across all oracles `A` while respecting
     `q.length ≤ B x.length`.
2. **Sharpness Contrast 2 — Exact `t₁(n + 1)` vs. `t₁(n)` Razor Edge
   (`rs81_exact_plus_one_threshold`):**
   - Polynomials `(n + 2)^k` vs. `(n + 2)^(k + 1)` satisfy `TranslationalLittleO`, yielding
     universal relativized separation across all oracles `A`.
   - Exponentials `2^n` vs. `2^(n + 1)` satisfy `2^(n + 1) = 2 * 2^n`, failing
     `TranslationalLittleO` and collapsing both in `InNTIMERel` and (for exact `2^(n + 1)` clocks)
     under `rs81CollapseOracle`.
   - Double exponentials `2^(4 · 2^n)` vs. `2^(6 · 2^n)` satisfy `OrdinaryLittleO` yet fail
     `TranslationalLittleO` and collapse completely under `rs81CollapseOracle`.
3. **Sharpness Contrast 3 — Fixed Empty Oracle `A = ∅` vs. Non-Constant Oracle Compression
   (`rs81_empty_oracle_permits_tight_speedup`):**
   - At fixed `emptyOracle`, constant-factor invariance `NTIME^∅(c · t) = NTIME^∅(t)` holds
     directly, whereas NO constant factor bridges `2^(4 · 2^n)` to `2^(6 · 2^n)` — proving that
     Rackoff–Seiferas oracle compression goes strictly beyond fixed-oracle linear speedup.
4. **Five Executable `decide` Witnesses (`Section 4`):**
   - `rs81_witness_encodeInst_inj_and_len`: exact injectivity and length bound `≤ 6` of
     `encodeInst` on `Fin 4 × Fin 4`;
   - `rs81_witness_finite_collapse_sim`: concrete `evalNO` simulation verifying
     `queryTaggedGuess` reproduces a finite `queryInput` language on all 2-bit words;
   - `rs81_witness_plus_one_threshold`: finite arithmetic separation between `2^(n + 1) = 2 * 2^n`,
     polynomial `(n + 3)^2 ≤ (n + 2)^3`, and double-exponential `2^(4·2^1) < 2^(6·2^1) < 2^(4·2^2)`;
   - `rs81_witness_query_truncation_collision`: concrete 1-bit truncation collision and
     non-injectivity of all maps `Fin 4 → Fin 2`;
   - `rs81_witness_block_disjoint_and_capacity`: concrete disjointness and length-`7` check on
     `witnessBlock` across `e ∈ {0, 1}` and all 2-bit inputs.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.RS81

/-! ## Section 1: Sharpness Contrast 1 — Oracle Query-Length Budget Sharpness -/

/-- The oracle membership language `L_A(x) = A(x)`. -/
def oracleMemLang (A : Oracle) : Language := A

/-- For every oracle `A`, `oracleMemLang A` lies in `InDTIMERel A (fun n => n + 1)`. -/
theorem oracleMemLang_inDTIMERel (A : Oracle) :
    InDTIMERel A (fun n => n + 1) (oracleMemLang A) := by
  refine ⟨.queryInput, 1, le_refl 1, trivial, fun x => ?_⟩
  unfold evalNO
  have hne : 1 * (x.length + 1) + 1 ≠ 0 := by omega
  have hle : x.length + 1 ≤ 1 * (x.length + 1) + 1 := by omega
  simp [hne, hle, oracleMemLang]

/-- A program `p` decides `L` within time `t` while keeping every oracle query made on input `x`
within query-length cap `B x.length`. -/
def QueryBoundedNProg (A : Oracle) (p : NOracleProg) (B : ℕ → ℕ) (L : Language) (t : ℕ → ℕ) : Prop :=
  DecidesNIn A p L t ∧
  ∀ (x w : Word), ∀ q ∈ (evalNO A p x w (t x.length)).2.2, q.length ≤ B x.length

/-- **Short Query-Tag Pigeonhole Collision (`rs81_short_query_tag_collision`):**
Whenever `B < n`, any map `tag : Word → Word` sending all length-`n` words to queries of length
`≤ B` must collide on two distinct length-`n` inputs. -/
theorem rs81_short_query_tag_collision {n B : ℕ} (hB : B < n) (tag : Word → Word)
    (hlen : ∀ x : Word, x.length = n → (tag x).length ≤ B) :
    ∃ x₁ x₂ : Word, x₁.length = n ∧ x₂.length = n ∧ x₁ ≠ x₂ ∧ tag x₁ = tag x₂ := by
  by_contra hno
  push Not at hno
  let img := (wordsOfLen n).map tag
  have hnd : img.Nodup := by
    refine (wordsOfLen_nodup n).map_on ?_
    intro x hx y hy hxy
    by_contra hne
    exact hno x y ((mem_wordsOfLen_iff n x).mp hx) ((mem_wordsOfLen_iff n y).mp hy) hne hxy
  have hsub : img.toFinset ⊆ (wordsUpTo B).toFinset := by
    intro q hq
    rw [List.mem_toFinset] at hq ⊢
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    exact (mem_wordsUpTo_iff B _).mpr (hlen x ((mem_wordsOfLen_iff n x).mp hx))
  have hc1 : img.toFinset.card = 2 ^ n := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, wordsOfLen_length]
  have hc2 : (wordsUpTo B).toFinset.card ≤ (wordsUpTo B).length := List.toFinset_card_le _
  have hcard_lt : (wordsUpTo B).length < 2 ^ n := by
    have h1 := wordsUpTo_length_add_one B
    have h2 : 2 ^ (B + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- **Multi-Machine Tag-Length Lower Bound (`rs81_tag_length_log_lower_bound`):**
Any injective packing `tag : ℕ → Word → Word` of `M ≥ 1` machine indices `e < M` and all
length-`n` words into queries of length `≤ L` strictly requires `M * 2 ^ n < 2 ^ (L + 1)` and
hence `Nat.log 2 M + n ≤ L` (`|tag| ≥ |x| + Ω(log M)`). -/
theorem rs81_tag_length_log_lower_bound {M n L : ℕ} (hM : 1 ≤ M)
    (tag : ℕ → Word → Word)
    (hlen : ∀ e < M, ∀ x : Word, x.length = n → (tag e x).length ≤ L)
    (hinj : ∀ e₁ < M, ∀ e₂ < M, ∀ x₁ x₂ : Word,
      x₁.length = n → x₂.length = n → tag e₁ x₁ = tag e₂ x₂ → e₁ = e₂ ∧ x₁ = x₂) :
    M * 2 ^ n < 2 ^ (L + 1) ∧ Nat.log 2 M + n ≤ L := by
  let pairs := levelPairs (fun _ => M) n
  have hpairs_nd : pairs.Nodup := by
    unfold pairs levelPairs
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => (wordsOfLen_nodup n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      intro p hp1 hp2
      simp only [List.getElem_range, List.mem_map] at hp1 hp2
      rcases hp1 with ⟨x₁, _, rfl⟩
      rcases hp2 with ⟨x₂, _, heq⟩
      have := (Prod.mk.inj heq).1
      omega
  let img := pairs.map (fun p => tag p.1 p.2)
  have himg_nd : img.Nodup := by
    refine hpairs_nd.map_on ?_
    intro p₁ hp₁ p₂ hp₂ htag
    have h1 := (mem_levelPairs_iff (fun _ => M) n p₁).mp hp₁
    have h2 := (mem_levelPairs_iff (fun _ => M) n p₂).mp hp₂
    obtain ⟨he, hx⟩ := hinj p₁.1 h1.1 p₂.1 h2.1 p₁.2 p₂.2 h1.2 h2.2 htag
    exact Prod.ext he hx
  have hsub : img.toFinset ⊆ (wordsUpTo L).toFinset := by
    intro q hq
    rw [List.mem_toFinset] at hq ⊢
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have h1 := (mem_levelPairs_iff (fun _ => M) n p).mp hp
    exact (mem_wordsUpTo_iff L _).mpr (hlen p.1 h1.1 p.2 h1.2)
  have hc1 : img.toFinset.card = M * 2 ^ n := by
    rw [List.toFinset_card_of_nodup himg_nd, List.length_map, levelPairs_length]
  have hc2 : (wordsUpTo L).toFinset.card ≤ (wordsUpTo L).length := List.toFinset_card_le _
  have hup := wordsUpTo_length_add_one L
  have hle := Finset.card_le_card hsub
  have hlt : M * 2 ^ n < 2 ^ (L + 1) := by omega
  refine ⟨hlt, ?_⟩
  have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hpow_le : 2 ^ (Nat.log 2 M + n) ≤ M * 2 ^ n := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hlog
  have hpow_lt : 2 ^ (Nat.log 2 M + n) < 2 ^ (L + 1) := lt_of_le_of_lt hpow_le hlt
  have hexp_lt : Nat.log 2 M + n < L + 1 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp hpow_lt
  omega

/-- **Sharpness Contrast 1 (`rs81_query_length_needed_for_collapse`):**
1. If an oracle-query length cap `B` ever falls strictly below input length (`∃ n, B n < n`),
   then NO `NOracleProg` can uniformly decide `oracleMemLang A` across all oracles `A` under
   the query-length cap `B` (including every constant cap `B n = C` and half-length cap
   `B n = n / 2`), even though `oracleMemLang A ∈ InDTIMERel A (n + 1)` for every `A`.
2. Any injective multi-machine query-tagging of `M ≥ 1` machines and length-`n` inputs requires
   query length `L ≥ n + Nat.log 2 M`. -/
theorem rs81_query_length_needed_for_collapse :
    (∀ A : Oracle, InNTIMERel A (fun n => n + 1) (oracleMemLang A)) ∧
    (∀ B : ℕ → ℕ, (∃ n : ℕ, B n < n) →
      ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
        ∀ A : Oracle, QueryBoundedNProg A p B (oracleMemLang A) t) ∧
    (∀ C : ℕ, ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
      ∀ A : Oracle, QueryBoundedNProg A p (fun _ => C) (oracleMemLang A) t) ∧
    (¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
      ∀ A : Oracle, QueryBoundedNProg A p (fun n => n / 2) (oracleMemLang A) t) ∧
    (∀ M n L : ℕ, 1 ≤ M → ∀ tag : ℕ → Word → Word,
      (∀ e < M, ∀ x : Word, x.length = n → (tag e x).length ≤ L) →
      (∀ e₁ < M, ∀ e₂ < M, ∀ x₁ x₂ : Word,
        x₁.length = n → x₂.length = n → tag e₁ x₁ = tag e₂ x₂ → e₁ = e₂ ∧ x₁ = x₂) →
      Nat.log 2 M + n ≤ L) := by
  have hmain : ∀ B : ℕ → ℕ, (∃ n : ℕ, B n < n) →
      ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
        ∀ A : Oracle, QueryBoundedNProg A p B (oracleMemLang A) t := by
    rintro B ⟨n, hBn⟩ ⟨p, t, hall⟩
    let A₀ : Oracle := emptyOracle
    let A₁ : Oracle := fun q => decide (q = unary n)
    have h0 := hall A₀
    have h1 := hall A₁
    have hmem1 : oracleMemLang A₁ (unary n) = true := by simp [oracleMemLang, A₁]
    obtain ⟨w, hwlen, hacc1⟩ := h1.1.2 (unary n) hmem1
    rw [unary_length] at hwlen hacc1
    have hcongr : evalNO A₀ p (unary n) w (t n) = evalNO A₁ p (unary n) w (t n) := by
      apply evalNO_oracle_congr_transcript
      intro q hq
      have hq' : q ∈ (evalNO A₁ p (unary n) w (t (unary n).length)).2.2 := by
        simpa [unary_length] using hq
      have hqlen : q.length ≤ B n := by
        simpa [unary_length] using h1.2 (unary n) w q hq'
      have hne : q ≠ unary n := by
        intro heq; rw [heq, unary_length] at hqlen; omega
      simp [A₀, A₁, emptyOracle, hne]
    have hacc0 : Accepts A₀ p (unary n) :=
      ⟨t n, w, hwlen, by rw [hcongr]; exact hacc1⟩
    have htrue0 : oracleMemLang A₀ (unary n) = true := h0.1.1 (unary n) hacc0
    simp [oracleMemLang, A₀, emptyOracle] at htrue0
  refine ⟨fun A => inDTIMERel_subset_inNTIMERel (oracleMemLang_inDTIMERel A),
    hmain,
    fun C => hmain (fun _ => C) ⟨C + 1, by omega⟩,
    hmain (fun n => n / 2) ⟨2, by decide⟩,
    fun M n L hM tag hlen hinj => (rs81_tag_length_log_lower_bound hM tag hlen hinj).2⟩

/-! ## Section 2: Sharpness Contrast 2 — Exact `t₁(n + 1)` vs. `t₁(n)` Razor Edge -/

/-- `2 ^ n` vs. `2 ^ (n + 1)` fails `TranslationalLittleO` because `2 ^ (n + 1) = 2 * 2 ^ n`. -/
theorem not_translationalLittleO_exp2_succ :
    ¬ TranslationalLittleO (fun n => 2 ^ n) (fun n => 2 ^ (n + 1)) := by
  intro ho
  obtain ⟨N₀, hN₀⟩ := ho 3
  have h := hN₀ N₀ (le_refl N₀)
  dsimp only at h
  have hpos : 1 ≤ 2 ^ (N₀ + 1) := Nat.one_le_two_pow
  omega

/-- `2 ^ (4 * 2 ^ n)` vs. `2 ^ (6 * 2 ^ n)` fails `TranslationalLittleO` despite satisfying
`OrdinaryLittleO`. -/
theorem not_translationalLittleO_doubleExp_gap :
    ¬ TranslationalLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) := by
  intro ho
  obtain ⟨N₀, hN₀⟩ := ho 1
  have h := hN₀ N₀ (le_refl N₀)
  dsimp only at h
  have hexp : 4 * 2 ^ (N₀ + 1) = 8 * 2 ^ N₀ := by rw [Nat.pow_succ]; ring
  rw [one_mul, hexp] at h
  have hlt : 6 * 2 ^ N₀ < 8 * 2 ^ N₀ := by
    have : 1 ≤ 2 ^ N₀ := Nat.one_le_two_pow; omega
  have hpow := Nat.pow_lt_pow_right (a := 2) (by omega) hlt
  omega

/-- **Sharpness Contrast 2 (`rs81_exact_plus_one_threshold`):**
Contrasts three canonical time-function pairs directly across the `t₁(n + 1) = o(t₂(n))` razor edge:
1. **Polynomial `(n + 2)^k` vs. `(n + 2)^(k + 1)`:** `(n + 3)^k / (n + 2)^k → 1`, so
   `TranslationalLittleO` holds and separation relativizes to every oracle `A`;
2. **Exponential `2^n` vs. `2^(n + 1)`:** `2^(n + 1) / 2^n = 2`, hitting the constant-factor
   barrier (`¬ TranslationalLittleO`, `InNTIMERel` equality for every `A`, and exact-clock
   oracle collapse under `rs81CollapseOracle`);
3. **Double-exponential `2^(4 · 2^n)` vs. `2^(6 · 2^n)`:** satisfies `OrdinaryLittleO` yet fails
   `TranslationalLittleO`, and collapses completely under an explicit Rackoff–Seiferas oracle `A`. -/
theorem rs81_exact_plus_one_threshold :
    (∀ k : ℕ, 1 ≤ k →
      TranslationalLittleO (fun n => (n + 2) ^ k) (fun n => (n + 2) ^ (k + 1)) ∧
      ∀ A : Oracle, ∃ L : Language,
        InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
        ¬ InNTIMERel A (fun n => (n + 2) ^ k) L) ∧
    (¬ TranslationalLittleO (fun n => 2 ^ n) (fun n => 2 ^ (n + 1)) ∧
      (∀ (A : Oracle) (L : Language),
        InNTIMERel A (fun n => 2 ^ (n + 1)) L ↔ InNTIMERel A (fun n => 2 ^ n) L) ∧
      ∃ A : Oracle, ∀ L : Language,
        InNTIMERelExact A (fun n => 2 ^ (n + 1)) L → InNTIMERel A (fun n => 2 ^ n) L) ∧
    (OrdinaryLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) ∧
      ¬ TranslationalLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) ∧
      ∃ A : Oracle, ∀ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
        InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) := by
  refine ⟨fun k hk => ⟨poly_translationalLittleO k, fun A => (rs81_relativized_poly_ntime_hierarchy A k hk).2⟩,
    ⟨not_translationalLittleO_exp2_succ, ?_, ?_⟩,
    ⟨doubleExp_ordinaryLittleO, not_translationalLittleO_doubleExp_gap,
      rs81_double_exp_supergap_collapse.2.2⟩⟩
  · intro A L
    have heq : (fun n => 2 ^ (n + 1)) = (fun n => 2 * 2 ^ n) := by
      funext n; rw [Nat.pow_succ]; ring
    rw [heq]
    exact inNTIMERel_const_mul_iff A (fun n => 2 ^ n) (by omega) L
  · obtain ⟨A, h1, _⟩ := rs81_oracle_collapses_tight_ntime.2.2.1 1 (le_refl 1)
    refine ⟨A, fun L hL => h1 L ?_⟩
    simpa only [one_mul] using hL

/-! ## Section 3: Sharpness Contrast 3 — Fixed Empty Oracle vs. Non-Constant Oracle Compression -/

/-- No constant multiplier `c` dominates `2 ^ (6 * 2 ^ n)` by `c * 2 ^ (4 * 2 ^ n) + c`. -/
theorem not_bigO_doubleExp_gap :
    ¬ ∃ c : ℕ, ∀ n : ℕ, 2 ^ (6 * 2 ^ n) ≤ c * 2 ^ (4 * 2 ^ n) + c := by
  rintro ⟨c, hc⟩
  obtain ⟨N₀, hN₀⟩ := doubleExp_ordinaryLittleO (2 * c + 2)
  have h1 := hN₀ N₀ (le_refl N₀)
  have h2 := hc N₀
  have hpos : 1 ≤ 2 ^ (4 * 2 ^ N₀) := Nat.one_le_two_pow
  nlinarith

/-- **Sharpness Contrast 3 (`rs81_empty_oracle_permits_tight_speedup`):**
1. At the fixed empty oracle `emptyOracle`, constant-factor speedup
   `InNTIMERel emptyOracle (c · t) = InNTIMERel emptyOracle t` holds directly without any oracle
   compression;
2. By contrast, no constant factor relates `2^(4 · 2^n)` and `2^(6 · 2^n)`, yet
   `rs81CollapseOracle` bridges this super-exponential ratio across the `+ 1` length shift to
   force full class equality `InNTIMERel A (2^(6 · 2^n)) = InNTIMERel A (2^(4 · 2^n))` — proving
   oracle compression goes strictly beyond fixed-oracle linear speedup. -/
theorem rs81_empty_oracle_permits_tight_speedup :
    (∀ (t : ℕ → ℕ) (c : ℕ), 1 ≤ c → ∀ L : Language,
      InNTIMERel emptyOracle (fun n => c * t n) L ↔ InNTIMERel emptyOracle t L) ∧
    (¬ ∃ c : ℕ, ∀ n : ℕ, 2 ^ (6 * 2 ^ n) ≤ c * 2 ^ (4 * 2 ^ n) + c) ∧
    (∃ A : Oracle, ∀ L : Language,
      InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
      InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) :=
  ⟨fun t _ hc L => inNTIMERel_const_mul_iff emptyOracle t hc L,
   not_bigO_doubleExp_gap,
   rs81_double_exp_supergap_collapse.2.2⟩

/-! ## Section 4: Five Executable `decide` Witnesses -/

/-- Canonical 2-bit binary word encoding of `Fin 4`. -/
def bits2 (i : Fin 4) : Word :=
  [i.val / 2 == 1, i.val % 2 == 1]

/-- Finite collapsing oracle on 2-bit words encoding `oracleMemLang` of a target 2-bit word
`[true, false]` inside `witnessBlock (fun _ => 7) 0 x` at suffix `[false, false, false, true]`. -/
def finWitnessOracle (q : Word) : Bool :=
  q == [true, false] || q == encodeInst 0 [true, false] ++ [false, false, false, true]

/-- **Executable `decide` Witness 1 (`rs81_witness_encodeInst_inj_and_len`):**
Verifies exact injectivity and exact length bound `≤ 6` of `encodeInst` over all pairs in
`Fin 4 × Fin 4`. -/
theorem rs81_witness_encodeInst_inj_and_len :
    (∀ e₁ e₂ x₁ x₂ : Fin 4,
      encodeInst e₁.val (bits2 x₁) = encodeInst e₂.val (bits2 x₂) → e₁ = e₂ ∧ x₁ = x₂) ∧
    (∀ e x : Fin 4, (encodeInst e.val (bits2 x)).length = e.val + 3 ∧
      (encodeInst e.val (bits2 x)).length ≤ 6) := by
  decide

/-- Executable collapsing-simulator check on a 2-bit word `x` scanning 4-bit witness suffixes in
`witnessBlock (fun _ => 7) 0 x` against `finWitnessOracle`. -/
def finCollapseSimCheck (x : Word) : Bool :=
  (wordsOfLen 4).any (fun w => finWitnessOracle (encodeInst 0 x ++ w))

/-- **Executable `decide` Witness 2 (`rs81_witness_finite_collapse_sim`):**
Verifies exhaustively on all 2-bit words `x ∈ wordsOfLen 2` that witness-block lookup
`finCollapseSimCheck x` reproduces `finWitnessOracle x` exactly. -/
theorem rs81_witness_finite_collapse_sim :
    (wordsOfLen 2).all (fun x => finWitnessOracle x == finCollapseSimCheck x) = true := by
  decide

/-- Operational `evalNO` lift of Witness 2: on every 2-bit word `x`, `NOracleProg.queryInput`
accepts in 4 steps relative to `finWitnessOracle` iff `NOracleProg.queryTaggedGuess 0 (.const 7)`
accepts with some 4-bit witness in 20 steps. -/
theorem rs81_witness_finite_collapse_evalNO {x : Word} (hx : x.length = 2) :
    (evalNO finWitnessOracle .queryInput x [] 4).1 = some true ↔
    ∃ w ∈ wordsOfLen 4,
      (evalNO finWitnessOracle (.queryTaggedGuess 0 (.const 7)) x w 20).1 = some true := by
  have hall := List.all_eq_true.mp rs81_witness_finite_collapse_sim x ((mem_wordsOfLen_iff 2 x).mpr hx)
  simp only [beq_iff_eq] at hall
  have horig : (evalNO finWitnessOracle .queryInput x [] 4).1 = some (finWitnessOracle x) := by
    unfold evalNO
    have hle : x.length + 1 ≤ 4 := by omega
    simp [hle]
  have hsim : ∀ w ∈ wordsOfLen 4,
      (evalNO finWitnessOracle (.queryTaggedGuess 0 (.const 7)) x w 20).1 =
        some (finWitnessOracle (encodeInst 0 x ++ w)) := by
    intro w hw
    have hwlen : w.length = 4 := (mem_wordsOfLen_iff 4 w).mp hw
    unfold evalNO
    have hcost : clockCost (.const 7) x.length + clockVal (.const 7) x.length + 1 ≤ 20 := by
      simp [clockCost, clockVal]
    have hcond : ((encodeInst 0 x).length ≤ clockVal (.const 7) x.length &&
        w.length == clockVal (.const 7) x.length - (encodeInst 0 x).length) = true := by
      simp [clockVal, encodeInst_length, hx, hwlen]
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, hcost, hcond, ↓reduceIte]
  rw [horig, Option.some.injEq, hall]
  unfold finCollapseSimCheck
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hAw⟩
    exact ⟨w, hw, by rw [hsim w hw, hAw]⟩
  · rintro ⟨w, hw, hacc⟩
    rw [hsim w hw, Option.some.injEq] at hacc
    exact ⟨w, hw, hacc⟩

/-- **Executable `decide` Witness 3 (`rs81_witness_plus_one_threshold`):**
Concrete finite arithmetic witness checking the `+ 1` razor edge across exponentials
(`2^(n + 1) = 2 * 2^n`, failing multiplier `3`), polynomials (`(n + 3)^2 ≤ (n + 2)^3` for
`1 ≤ n < 8`), and double-exponential super-gap (`2^(4 · 2^1) < 2^(6 · 2^1) < 2^(4 · 2^2)`). -/
theorem rs81_witness_plus_one_threshold :
    (∀ n : Fin 8, 2 ^ (n.val + 1) = 2 * 2 ^ n.val ∧ 2 ^ (n.val + 1) < 3 * 2 ^ (n.val + 1)) ∧
    (∀ n : Fin 8, 1 ≤ n.val → (n.val + 3) ^ 2 ≤ (n.val + 2) ^ 3) ∧
    (2 ^ (4 * 2 ^ 1) < 2 ^ (6 * 2 ^ 1) ∧ 2 ^ (6 * 2 ^ 1) < 2 ^ (4 * 2 ^ 2)) := by
  decide

/-- **Executable `decide` Witness 4 (`rs81_witness_query_truncation_collision`):**
Concrete truncation counterexample on 2-bit words (`[false, false].take 1 = [false, true].take 1`)
and exhaustive pigeonhole verification that no 4-element table into `Fin 2` is injective. -/
theorem rs81_witness_query_truncation_collision :
    ([false, false] ≠ [false, true] ∧
      ([false, false] : Word).take 1 = ([false, true] : Word).take 1) ∧
    (∀ a b c d : Fin 2, ∃ i j : Fin 4,
      i ≠ j ∧ [a, b, c, d].getD i.val 0 = [a, b, c, d].getD j.val 0) := by
  decide

/-- **Executable `decide` Witness 5 (`rs81_witness_block_disjoint_and_capacity`):**
Verifies exhaustively over `e₁, e₂ ∈ Fin 2` and `x₁, x₂ ∈ Fin 4` that every string in
`witnessBlock (fun _ => 7) e (bits2 x)` has exact length `7`, and distinct pairs `(e₁, x₁) ≠ (e₂, x₂)`
produce completely disjoint witness blocks. -/
theorem rs81_witness_block_disjoint_and_capacity :
    (∀ e : Fin 2, ∀ x : Fin 4,
      (witnessBlock (fun _ => 7) e.val (bits2 x)).all (fun q => q.length == 7) = true) ∧
    (∀ e₁ e₂ : Fin 2, ∀ x₁ x₂ : Fin 4,
      (e₁ ≠ e₂ ∨ x₁ ≠ x₂) →
      (witnessBlock (fun _ => 7) e₁.val (bits2 x₁)).all (fun q =>
        !(witnessBlock (fun _ => 7) e₂.val (bits2 x₂)).contains q) = true) := by
  decide

end PNP.RS81
