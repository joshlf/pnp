/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97RandomnessAndLowCollapseCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lutz (1997): Contextual Oracle Simulation and Extended Lowness Core

This module builds directly on `PNP.Lutz97Delta2MeasureAndLownessCore` and
`PNP.Lutz97RandomnessAndLowCollapseCore` to formalize the contextual oracle simulation
and extended-lowness hierarchy results of Jack H. Lutz (1997), *"Observations on Measure
and Lowness for `Δ_2^P`"*, Theory of Computing Systems 30(4):429–442
(`doi:10.1007/s002240000060`; STACS '96, LNCS 1046, pp. 87–97,
`doi:10.1007/3-540-60922-9_8`).

## Main Sections

1. **Reusable Combinator & Asymptotic Growth Lemmas:** Concise `LutzProg` primitive
   evaluators, logarithmic bounds, and polynomial-versus-exponential growth lemmas.
2. **Universal Contextual Oracle Simulator (`simWithOracleProg`):** Simulates any
   encoded oracle program `(code, av, bud)` using a contextual oracle subroutine `Q`
   via `.simTable`, establishing exact equivalence with `evalProg (totalOracle A)`.
3. **`Σ_2^P = NP^{SAT}` and the Low / Extended-Low Chain:** Proves
   `InSigmaP emptyOracle 2 L ↔ InNP satOracle L`, derives
   `Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`, and proves `EL_2 ∩ NP = L_2`.
4. **Sparsity, Tally Sets, Census-Sparse Sets, and `P/poly` Extended Lowness:** Proves
   `TALLY ⊆ CensusSparse ⊆ EL_2`, `SPARSE ∩ NP ⊆ CensusSparse` and `SPARSE ∩ NP ⊆ L_2`,
   and `SPARSE ⊆ P/poly ⊆ EL_3`.
-/

namespace PNP.Lutz97

/-! ## Section 1: Reusable Combinator & Asymptotic Growth Lemmas -/

/-- Unary primitive composition budget lemma for `LutzProg`. -/
theorem evalProg_unPrim_spec {O : Word → Option Bool} {P : LutzProg} {op : LutzPrim}
    {v a : LutzVal} {b1 r1 : ℕ}
    (h1 : evalProg O b1 P v = some (.done a, r1)) :
    ∃ r, evalProg O (b1 + valSize (evalPrim op a) + 2)
      (.comp P (.prim op)) v = some (.done (evalPrim op a), r) := by
  obtain ⟨r, hr⟩ := evalProg_comp_spec h1 (evalProg_prim_spec O op a)
  exact ⟨_, evalProg_mono (g₂ := b1 + valSize (evalPrim op a) + 2) (by omega) hr⟩

/-- Binary primitive composition budget lemma for `LutzProg`. -/
theorem evalProg_binPrim_spec {O : Word → Option Bool} {P₁ P₂ : LutzProg} {op : LutzPrim}
    {v a b : LutzVal} {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 P₁ v = some (.done a, r1))
    (h2 : evalProg O b2 P₂ v = some (.done b, r2)) :
    ∃ r, evalProg O (b1 + b2 + valSize a + valSize b + valSize (evalPrim op (.pair a b)) + 4)
      (.comp (.mkPair P₁ P₂) (.prim op)) v = some (.done (evalPrim op (.pair a b)), r) := by
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hm (evalProg_prim_spec O op (.pair a b))
  exact ⟨_, evalProg_mono
    (g₂ := b1 + b2 + valSize a + valSize b + valSize (evalPrim op (.pair a b)) + 4) (by omega) hf⟩

/-- Direct budget specification for `.simTable` on well-formed tuple arguments. -/
theorem evalProg_simTable_spec (O : Word → Option Bool) (code : ℕ) (tbl : List LutzVal)
    (av : LutzVal) (bud : ℕ) :
    evalProg O (bud + 5) .simTable
      (.pair (.nat code) (.pair (.list tbl) (.pair av (.nat bud)))) =
    some (.done (match evalProg (lookupTable tbl) bud (decodeProg code) av with
      | none => .pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)), 0) := by
  have h5 : bud + 5 = (bud + 4) + 1 := by omega
  rw [h5]
  simp only [evalProg, decodeSimArgs, Nat.le_refl, ↓reduceIte, Nat.sub_self]; rfl

/-- Product bound for `Nat.log2`: `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
theorem log2_mul_le_sum (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        have hp : 2 ^ (Nat.log2 a + Nat.log2 b + 2) =
            2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; exact Nat.mul_lt_mul'' h1 h2
      have hlt : Nat.log2 (a * b) < Nat.log2 a + Nat.log2 b + 2 :=
        (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr hmul
      omega

/-- Power bound for `Nat.log2`: `Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1)`. -/
theorem log2_pow_le_mul (a : ℕ) : ∀ k : ℕ, Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
    rw [Nat.pow_succ]
    have h1 := log2_mul_le_sum (a ^ k) a
    have ih := log2_pow_le_mul a k
    nlinarith

/-- Logarithmic bound for `p.eval n`. -/
theorem log2_polyEval_le (p : PolyBound) (n : ℕ) :
    Nat.log2 (p.eval n) ≤ p.k * (n + 2) + Nat.log2 p.c + 1 := by
  have h1 := log2_mul_le_sum p.c ((n + 1) ^ p.k)
  have h2 := log2_pow_le_mul (n + 1) p.k
  have h3 : Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_le_self _
  have h4 : p.k * (Nat.log2 (n + 1) + 1) ≤ p.k * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  simp only [PolyBound.eval]; omega

/-- Composing a program producing `.nat k` (`k ≤ n`) with `polyEvalProg p`. -/
theorem evalProg_polyEval_comp {O : Word → Option Bool} {P : LutzProg} {v : LutzVal}
    {b1 r1 k n : ℕ} (p : PolyBound) (hk : k ≤ n)
    (h1 : evalProg O b1 P v = some (.done (.nat k), r1)) :
    ∃ r, evalProg O (b1 + (p.k + 2) ^ 2 * (n + 12) + 8 * (Nat.log2 p.c + 4) + 12)
      (.comp P (polyEvalProg p)) v = some (.done (.nat (p.eval k)), r) := by
  obtain ⟨r2, h2⟩ := eval_polyEvalProg O p k
  obtain ⟨r3, h3⟩ := evalProg_comp_spec h1 h2
  have hlog : Nat.log2 (k + 1) ≤ n + 1 := (Nat.log2_le_self _).trans (by omega)
  have hm : (p.k + 2) ^ 2 * (Nat.log2 (k + 1) + 10) ≤ (p.k + 2) ^ 2 * (n + 12) :=
    Nat.mul_le_mul_left _ (by omega)
  exact ⟨_, evalProg_mono (g₂ := b1 + (p.k + 2) ^ 2 * (n + 12) + 8 * (Nat.log2 p.c + 4) + 12)
    (by omega) h3⟩

/-- Direct elementary bound: for any `c k : ℕ`, `c * (m + 1) ^ k ≤ 2 ^ m` for all large `m`. -/
theorem exists_poly_le_two_pow (p : PolyBound) : ∃ m₀ : ℕ, ∀ m ≥ m₀, p.eval m ≤ 2 ^ m := by
  -- For any `r ≥ 1`, `r * a ≤ 2 ^ a` holds for all `a`? No, for `a ≥ 2 * r`? Wait: `2^a ≥ a * (a - 1) / 2`!
  -- Actually even simpler: for ANY `s ≥ 1`, `∀ t, t + 1 ≤ 2 ^ t`, so setting `t = m / (k + 2)`:
  -- `(m + 1) ≤ (k + 2) * (t + 1) ≤ (k + 2) * 2 ^ t`, so
  -- `c * (m + 1) ^ k ≤ c * (k + 2) ^ k * 2 ^ (k * t) ≤ 2 ^ (c + (k + 2)^k + k * t) ≤ 2 ^ m`!
  set C := p.c * (p.k + 2) ^ p.k
  refine ⟨(p.k + 2) * (C + 4), fun m hm => ?_⟩
  set t := m / (p.k + 2)
  have ht_ge : C + 4 ≤ t := by
    have hpos : 0 < p.k + 2 := by omega
    exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hm)
  have hm_le : m + 1 ≤ (p.k + 2) * (t + 1) := by
    have hdiv := Nat.div_add_mod m (p.k + 2)
    have hmod := Nat.mod_lt m (show 0 < p.k + 2 by omega)
    dsimp only [t]; nlinarith
  have ht_pow : t + 1 ≤ 2 ^ t := by
    induction t with
    | zero => decide
    | succ u ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      omega
  have hm_pow : (m + 1) ^ p.k ≤ (p.k + 2) ^ p.k * 2 ^ (p.k * t) := by
    calc (m + 1) ^ p.k
      _ ≤ ((p.k + 2) * (t + 1)) ^ p.k := Nat.pow_le_pow_left hm_le p.k
      _ = (p.k + 2) ^ p.k * (t + 1) ^ p.k := Nat.mul_pow _ _ _
      _ ≤ (p.k + 2) ^ p.k * (2 ^ t) ^ p.k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_pow p.k)
      _ = (p.k + 2) ^ p.k * 2 ^ (p.k * t) := by rw [← Nat.pow_mul, Nat.mul_comm t p.k]
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hexp : C + p.k * t ≤ m := by
    have hdiv : (p.k + 2) * t ≤ m := Nat.mul_div_le m (p.k + 2)
    nlinarith
  calc p.eval m
    _ = p.c * (m + 1) ^ p.k := rfl
    _ ≤ p.c * ((p.k + 2) ^ p.k * 2 ^ (p.k * t)) := Nat.mul_le_mul_left _ hm_pow
    _ = C * 2 ^ (p.k * t) := by dsimp only [C]; ring
    _ ≤ 2 ^ C * 2 ^ (p.k * t) := Nat.mul_le_mul_right _ hC_le
    _ = 2 ^ (C + p.k * t) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hexp

/-- Every polynomial in `Nat.log2 (i + 1)` is eventually dominated by `i`. -/
theorem exists_poly_log2_le_self (p : PolyBound) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, p.eval (Nat.log2 (i + 1)) ≤ i := by
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow (p.add (PolyBound.const 2))
  refine ⟨2 ^ (m₀ + 1), fun i hi => ?_⟩
  have hlog_ge : m₀ + 1 ≤ Nat.log2 (i + 1) :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  have hle := hm₀ (Nat.log2 (i + 1)) (by omega)
  have hadd := p.le_add (PolyBound.const 2) (Nat.log2 (i + 1))
  have hc2 : (PolyBound.const 2).eval (Nat.log2 (i + 1)) = 2 := by
    simp [PolyBound.const, PolyBound.eval]
  have hpow : 2 ^ Nat.log2 (i + 1) ≤ i + 1 := Nat.log2_self_le (by omega)
  omega

/-- Length-lexicographic index bounds characterizing length-`m` binary words. -/
theorem length_natToWord_eq_iff (i m : ℕ) :
    (natToWord i).length = m ↔ 2 ^ m - 1 ≤ i ∧ i < 2 ^ (m + 1) - 1 := by
  constructor
  · intro h
    have h1 := two_pow_sub_one_le_wordToNat (natToWord i)
    have h2 := wordToNat_succ_lt_two_pow_succ (natToWord i)
    rw [wordToNat_natToWord, h] at h1 h2
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨hlo, hhi⟩
    set k := (natToWord i).length
    have h1 : 2 ^ k - 1 ≤ i := by
      have := two_pow_sub_one_le_wordToNat (natToWord i); rwa [wordToNat_natToWord] at this
    have h2 : i + 1 < 2 ^ (k + 1) := by
      have := wordToNat_succ_lt_two_pow_succ (natToWord i); rwa [wordToNat_natToWord] at this
    have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Every `Nodup` list whose elements all belong to `l₂` has length at most `l₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => hnd.1 (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

/-! ## Section 2: Universal Contextual Oracle Simulator `simWithOracleProg` -/

/-- One step of the contextual table-building simulator: given state
`.pair (.list tbl) (.pair ctx (.pair (.nat code) (.pair av (.nat bud))))`, invokes `.simTable`,
and when paused on `.pair (.nat 2) (.word q)`, evaluates `Q` on `.pair ctx (.word q)` and
prepends `.pair (.word q) ans` to `tbl`. -/
def simWithOracleStep (Q : LutzProg) : LutzProg :=
  let getTbl : LutzProg := .prim .fst
  let getRest : LutzProg := .prim .snd
  let getCtx : LutzProg := .comp getRest (.prim .fst)
  let getTail : LutzProg := .comp getRest (.prim .snd)
  let getCode : LutzProg := .comp getTail (.prim .fst)
  let getAvBud : LutzProg := .comp getTail (.prim .snd)
  let runSim : LutzProg := .comp (.mkPair getCode (.mkPair getTbl getAvBud)) .simTable
  let isNeed : LutzProg := .comp (.mkPair (.comp runSim (.prim .fst)) (.constVal (.nat 2))) (.prim .natEq)
  let getQ : LutzProg := .comp runSim (.prim .snd)
  let getAns : LutzProg := .comp (.mkPair getCtx getQ) Q
  let newTbl : LutzProg := .comp (.mkPair (.mkPair getQ getAns) getTbl) (.prim .listCons)
  .ite isNeed (.mkPair newTbl getRest) .id

/-- Universal contextual oracle simulator: given `Q` computing `.pair ctx (.word q) ↦ .bool (A q)`
and input `.pair ctx (.pair (.nat code) (.pair av (.nat bud)))`, simulates
`evalProg (totalOracle A) bud (decodeProg code) av` via `.simTable` and returns
`.pair (.nat 1) out` on completion or `.pair (.nat 0) .nil` on exhaustion. -/
def simWithOracleProg (Q : LutzProg) : LutzProg :=
  let init : LutzProg := .mkPair (.constVal (.list [])) .id
  let getBud : LutzProg := .comp (.prim .snd) (.comp (.prim .snd) (.comp (.prim .snd) (.prim .snd)))
  let loopCnt : LutzProg := .comp (.mkPair getBud (.constVal (.nat 1))) (.prim .natAdd)
  let loop : LutzProg := .iter loopCnt (simWithOracleStep Q)
  let getTbl : LutzProg := .prim .fst
  let getTail : LutzProg := .comp (.prim .snd) (.prim .snd)
  let getCode : LutzProg := .comp getTail (.prim .fst)
  let getAvBud : LutzProg := .comp getTail (.prim .snd)
  let finalSim : LutzProg := .comp (.mkPair getCode (.mkPair getTbl getAvBud)) .simTable
  .comp init (.comp loop finalSim)

/-- Syntactic oracle-freeness preservation for `simWithOracleStep`. -/
theorem isOracleFree_simWithOracleStep {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simWithOracleStep Q) = true := by
  simp [simWithOracleStep, isOracleFree, hQ]

/-- Syntactic oracle-freeness preservation for `simWithOracleProg`. -/
theorem isOracleFree_simWithOracleProg {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simWithOracleProg Q) = true := by
  simp [simWithOracleProg, isOracleFree, isOracleFree_simWithOracleStep hQ]

/-- Pure functional trace of the table built by `k` steps of `simWithOracleStep`. -/
def simBuildTbl (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) : ℕ → List LutzVal
  | 0 => []
  | k + 1 =>
    let tbl := simBuildTbl A P av bud k
    match evalProg (lookupTable tbl) bud P av with
    | some (.need q, _) => .pair (.word q) (.bool (A q)) :: tbl
    | _ => tbl

private def simTblQueries : List LutzVal → List Word
  | [] => []
  | .pair (.word q) (.bool _) :: rest => q :: simTblQueries rest
  | _ :: rest => simTblQueries rest

private theorem simBuildTbl_invariants (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) :
    ∀ k : ℕ,
      (∀ q b, lookupTable (simBuildTbl A P av bud k) q = some b → A q = b) ∧
      (simTblQueries (simBuildTbl A P av bud k)).Nodup ∧
      (∀ q ∈ simTblQueries (simBuildTbl A P av bud k), q ∈ queriesProg (totalOracle A) bud P av) ∧
      (∀ q, q ∈ simTblQueries (simBuildTbl A P av bud k) ↔
        lookupTable (simBuildTbl A P av bud k) q ≠ none) ∧
      valSize.valSizeList (simBuildTbl A P av bud k) ≤ k * (valSize av + bud + 6) + 1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ h => by simp [simBuildTbl, lookupTable] at h, List.nodup_nil,
      fun _ h => by simp [simBuildTbl, simTblQueries] at h,
      fun _ => by simp [simBuildTbl, simTblQueries, lookupTable], by simp [simBuildTbl, valSize.valSizeList]⟩
  | succ k ih =>
    rcases ih with ⟨hsound, hnd, hsub, hmem, hsz⟩
    have hmul_le : k * (valSize av + bud + 6) ≤ (k + 1) * (valSize av + bud + 6) :=
      Nat.mul_le_mul_right _ (Nat.le_succ k)
    dsimp only [simBuildTbl]
    cases he : evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av with
    | none => exact ⟨hsound, hnd, hsub, hmem, by dsimp only; omega⟩
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | done _ => exact ⟨hsound, hnd, hsub, hmem, by dsimp only; omega⟩
      | need q =>
        obtain ⟨hnone, hqmem⟩ := evalProg_need_mem_queriesProg hsound bud P av q r he
        have hq_not_in : q ∉ simTblQueries (simBuildTbl A P av bud k) := fun hm => (hmem q).mp hm hnone
        have hq_lt : q.length < valSize av + bud := queriesProg_mem_length_lt _ _ _ _ hqmem
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q' b' hlk
          simp only [lookupTable] at hlk
          by_cases hqq : q == q'
          · simp only [hqq, ↓reduceIte, Option.some.injEq] at hlk
            have hqe : q = q' := beq_iff_eq.mp hqq
            rw [← hqe, ← hlk]
          · simp only [hqq, Bool.false_eq_true, ↓reduceIte] at hlk
            exact hsound q' b' hlk
        · exact List.nodup_cons.mpr ⟨hq_not_in, hnd⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hrest
          · exact hqmem
          · exact hsub q' hrest
        · intro q'
          simp only [simTblQueries, List.mem_cons, lookupTable]
          by_cases hqq : q == q'
          · have hqe : q = q' := beq_iff_eq.mp hqq
            simp [hqe]
          · have hqne : q' ≠ q := fun h => hqq (beq_iff_eq.mpr h.symm)
            simp [hqq, hqne, hmem q']
        · simp only [valSize.valSizeList, valSize]
          have h1 : (k + 1) * (valSize av + bud + 6) = k * (valSize av + bud + 6) + (valSize av + bud + 6) := by ring
          omega

private theorem simBuildTbl_fixed_of_not_need (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ)
    {k : ℕ} (h : ∀ q r, evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av ≠ some (.need q, r)) :
    ∀ m ≥ k, simBuildTbl A P av bud m = simBuildTbl A P av bud k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · rw [hkm]
    · have hle : k ≤ m := by omega
      have heq := ih hle
      dsimp only [simBuildTbl]
      rw [heq]
      cases he : evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av with
      | none => rfl
      | some p =>
        rcases p with ⟨res, r⟩
        cases res with
        | done _ => rfl
        | need q => exact absurd he (h q r)

/-- After `bud + 1` steps, `simBuildTbl` never pauses on `.need`, and its `.simTable` outcome
agrees exactly with `evalProg (totalOracle A) bud P av`. -/
theorem simBuildTbl_terminates (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) :
    (match evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
      | none => LutzVal.pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)) =
    (match evalProg (totalOracle A) bud P av with
      | none => LutzVal.pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)) := by
  have hno_need : ∀ q r,
      evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av ≠ some (.need q, r) := by
    intro q r hneed
    -- Every step `j ≤ bud` must have paused on `.need`, so `simTblQueries` has length `bud + 1`.
    have hlen_step : ∀ j ≤ bud + 1, (simTblQueries (simBuildTbl A P av bud j)).length = j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev_need : ∃ q' r',
            evalProg (lookupTable (simBuildTbl A P av bud j)) bud P av = some (.need q', r') := by
          by_contra hnot
          have hforall : ∀ q' r',
              evalProg (lookupTable (simBuildTbl A P av bud j)) bud P av ≠ some (.need q', r') :=
            fun q' r' he => hnot ⟨q', r', he⟩
          have hfix := simBuildTbl_fixed_of_not_need A P av bud hforall (bud + 1) (by omega)
          rw [hfix] at hneed
          exact hforall q r hneed
        rcases hprev_need with ⟨q', r', hq'⟩
        simp only [simBuildTbl, hq', simTblQueries, List.length_cons, ih (by omega)]
    have hinv := simBuildTbl_invariants A P av bud (bud + 1)
    have hnd := hinv.2.1
    have hsub := hinv.2.2.1
    have hle := nodup_length_le_of_subset hnd hsub
    have hqle := queriesProg_length_le (totalOracle A) bud P av
    have hlen := hlen_step (bud + 1) (le_refl _)
    omega
  have hsound := (simBuildTbl_invariants A P av bud (bud + 1)).1
  cases hA : evalProg (totalOracle A) bud P av with
  | none =>
    cases hT : evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
    | none => rfl
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | need q => exact absurd hT (hno_need q r)
      | done out =>
        have h := evalProg_table_sound hsound hT
        rw [hA] at h; cases h
  | some pA =>
    rcases pA with ⟨resA, rA⟩
    cases resA with
    | need q => exact absurd hA (evalProg_total_no_need A bud P av q rA)
    | done out =>
      have hne := evalProg_partial_ne_none hsound bud P av out rA hA
      cases hT : evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
      | none => exact absurd hT hne
      | some pT =>
        rcases pT with ⟨resT, rT⟩
        cases resT with
        | need q => exact absurd hT (hno_need q rT)
        | done outT =>
          have h := evalProg_table_sound hsound hT
          rw [hA] at h
          simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at h
          rw [h.1]

private theorem eval_simWithOracleStep {O_host : Word → Option Bool} {A : Oracle} {Q : LutzProg}
    {ctx av : LutzVal} {code bud BQ j : ℕ} (hj : j ≤ bud)
    (hQ : ∀ q : Word, q.length < valSize av + bud →
      ∃ r, evalProg O_host BQ Q (.pair ctx (.word q)) = some (.done (.bool (A q)), r)) :
    let P := decodeProg code
    let inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
    let S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
      (bud + 1) * (valSize av + bud + 6)
    ∃ r, evalProg O_host (BQ + 12 * bud + 100 * S + 200) (simWithOracleStep Q)
      (.pair (.list (simBuildTbl A P av bud j)) inp) =
      some (.done (.pair (.list (simBuildTbl A P av bud (j + 1))) inp), r) := by
  dsimp only
  set P := decodeProg code
  set inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
  set S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
    (bud + 1) * (valSize av + bud + 6)
  set stepBud := BQ + 12 * bud + 100 * S + 200
  set tbl := simBuildTbl A P av bud j
  set st := LutzVal.pair (.list tbl) inp
  have hinv := simBuildTbl_invariants A P av bud j
  have hvs_tbl : valSize.valSizeList tbl ≤ S + 1 := by
    have := hinv.2.2.2.2
    have hm : j * (valSize av + bud + 6) ≤ (bud + 1) * (valSize av + bud + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [tbl, S]; omega
  have hvs_inp : valSize inp ≤ S + 3 := by dsimp only [inp, S]; simp only [valSize]; omega
  have hvs_code : Nat.log2 code + 1 ≤ S := by
    have : valSize (.nat code) ≤ S := by dsimp only [S]; omega
    simpa [valSize] using this
  have hvs_bud : Nat.log2 bud + 1 ≤ S := by
    have : valSize (.nat bud) ≤ S := by dsimp only [S]; omega
    simpa [valSize] using this
  have hvs_ctx : valSize ctx ≤ S := by dsimp only [S]; omega
  have hvs_av : valSize av ≤ S := by dsimp only [S]; omega
  have htbl_op0 : ∃ r, evalProg O_host (S + 4) (.prim .fst) st = some (.done (.list tbl), r) :=
    ⟨_, by
      have h := evalProg_prim_spec O_host .fst st
      simpa [st, evalPrim] using evalProg_mono (g₂ := S + 4) (by simp only [st, evalPrim, valSize]; omega) h⟩
  obtain ⟨rtbl_op, htbl_op⟩ := htbl_op0
  have hrest_op0 : ∃ r, evalProg O_host (S + 4) (.prim .snd) st = some (.done inp, r) :=
    ⟨_, by
      have h := evalProg_prim_spec O_host .snd st
      simpa [st, evalPrim] using evalProg_mono (g₂ := S + 4) (by simp only [st, evalPrim]; omega) h⟩
  obtain ⟨rrest_op, hrest_op⟩ := hrest_op0
  obtain ⟨rc, hctx0⟩ := evalProg_unPrim_spec (op := .fst) hrest_op
  have hctx1 : ∃ r, evalProg O_host (2 * S + 8) (.comp (.prim .snd) (.prim .fst)) st =
      some (.done ctx, r) :=
    ⟨_, by simpa [inp, evalPrim] using evalProg_mono (g₂ := 2 * S + 8) (by simp only [inp, evalPrim]; omega) hctx0⟩
  obtain ⟨rctx, hctx⟩ := hctx1
  obtain ⟨rt, htail0⟩ := evalProg_unPrim_spec (op := .snd) hrest_op
  obtain ⟨rcd, hcode0⟩ := evalProg_unPrim_spec (op := .fst) (by simpa [inp, evalPrim] using htail0)
  obtain ⟨rab, havb0⟩ := evalProg_unPrim_spec (op := .snd) (by simpa [inp, evalPrim] using htail0)
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec htbl_op (by simpa [evalPrim] using havb0)
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hcode0) hm1
  have hsim0 := evalProg_simTable_spec O_host code tbl av bud
  obtain ⟨rsim0, hsim1⟩ := evalProg_comp_spec hm2 hsim0
  set simRes : LutzVal :=
    match evalProg (lookupTable tbl) bud P av with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  change evalProg O_host _ _ st = some (.done simRes, rsim0) at hsim1
  have hsim : ∃ r, evalProg O_host (bud + 20 * S + 40)
      (.comp (.mkPair (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .fst))
        (.mkPair (.prim .fst) (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .snd)))) .simTable)
      st = some (.done simRes, r) :=
    ⟨_, evalProg_mono (g₂ := bud + 20 * S + 40) (by
      simp only [valSize]
      linarith only [hvs_tbl, hvs_inp, hvs_code, hvs_bud, hvs_av, Nat.zero_le bud, Nat.zero_le S]) hsim1⟩
  obtain ⟨rsim, hsim⟩ := hsim
  obtain ⟨rtag, htag⟩ := evalProg_unPrim_spec (op := .fst) hsim
  have h2c := evalProg_constVal_spec O_host (.nat 2) st
  obtain ⟨ris, his⟩ := evalProg_binPrim_spec (op := .natEq) htag h2c
  have hl2 : Nat.log2 2 = 1 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl0 : Nat.log2 0 = 0 := by decide
  let getTblP : LutzProg := .prim .fst
  let getRestP : LutzProg := .prim .snd
  let getCtxP : LutzProg := .comp getRestP (.prim .fst)
  let getTailP : LutzProg := .comp getRestP (.prim .snd)
  let getCodeP : LutzProg := .comp getTailP (.prim .fst)
  let getAvBudP : LutzProg := .comp getTailP (.prim .snd)
  let runSimP : LutzProg := .comp (.mkPair getCodeP (.mkPair getTblP getAvBudP)) .simTable
  let getQP : LutzProg := .comp runSimP (.prim .snd)
  let getAnsP : LutzProg := .comp (.mkPair getCtxP getQP) Q
  let newTblP : LutzProg := .comp (.mkPair (.mkPair getQP getAnsP) getTblP) (.prim .listCons)
  let thenP : LutzProg := .mkPair newTblP getRestP
  cases he : evalProg (lookupTable tbl) bud P av with
  | none =>
    have hsr : simRes = .pair (.nat 0) .nil := by simp [simRes, he]
    have hfn : simBuildTbl A P av bud (j + 1) = tbl := by simp [simBuildTbl, tbl, he]
    simp only [hsr, evalPrim, OfNat.zero_ne_ofNat, decide_false] at his
    have hid := evalProg_id_spec O_host st
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := thenP) his hid
    have hi' := evalProg_mono (g₂ := stepBud) (by
      dsimp only [stepBud]; simp only [valSize, hl2, hl0]
      linarith only [Nat.zero_le BQ, Nat.zero_le bud, Nat.zero_le S]) hi
    exact ⟨_, by rw [hfn]; dsimp only [simWithOracleStep]; exact hi'⟩
  | some p =>
    rcases p with ⟨res, r⟩
    cases res with
    | done out =>
      have hsr : simRes = .pair (.nat 1) out := by simp [simRes, he]
      have hfn : simBuildTbl A P av bud (j + 1) = tbl := by simp [simBuildTbl, tbl, he]
      have h1ne2 : decide (1 = 2) = false := rfl
      simp only [hsr, evalPrim, h1ne2] at his
      have hid := evalProg_id_spec O_host st
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := thenP) his hid
      have hi' := evalProg_mono (g₂ := stepBud) (by
        dsimp only [stepBud]; simp only [valSize, hl2, hl1]
        linarith only [Nat.zero_le BQ, Nat.zero_le bud, Nat.zero_le S]) hi
      exact ⟨_, by rw [hfn]; dsimp only [simWithOracleStep]; exact hi'⟩
    | need q =>
      have hsr : simRes = .pair (.nat 2) (.word q) := by simp [simRes, he]
      have hfn : simBuildTbl A P av bud (j + 1) = .pair (.word q) (.bool (A q)) :: tbl := by
        simp [simBuildTbl, tbl, he]
      simp only [hsr, evalPrim, decide_true] at his
      obtain ⟨rq, hq⟩ := evalProg_unPrim_spec (op := .snd) (by rw [hsr] at hsim; exact hsim)
      simp only [evalPrim] at hq
      have hqlt : q.length < valSize av + bud :=
        queriesProg_mem_length_lt _ _ _ _ (evalProg_need_mem_queriesProg hinv.1 bud P av q r he).2
      obtain ⟨rmcq, hmcq⟩ := evalProg_mkPair_spec hctx hq
      obtain ⟨rans0, hans0⟩ := hQ q hqlt
      obtain ⟨rans, hans⟩ := evalProg_comp_spec hmcq hans0
      obtain ⟨rent, hent⟩ := evalProg_mkPair_spec hq hans
      obtain ⟨rnt, hnt⟩ := evalProg_binPrim_spec (op := .listCons) hent htbl_op
      obtain ⟨rnew, hnew⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hnt) hrest_op
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .id) his hnew
      have hi' := evalProg_mono (g₂ := stepBud) (by
        dsimp only [stepBud]; simp only [valSize, valSize.valSizeList, hl2]
        linarith only [hvs_tbl, hvs_inp, hvs_ctx, hvs_av, hqlt,
          Nat.zero_le BQ, Nat.zero_le bud, Nat.zero_le S]) hi
      exact ⟨_, by rw [hfn]; dsimp only [simWithOracleStep]; exact hi'⟩

/-- Exact evaluation specification for `simWithOracleProg Q`. -/
theorem eval_simWithOracleProg {O_host : Word → Option Bool} {A : Oracle} {Q : LutzProg}
    {ctx av : LutzVal} {code bud BQ : ℕ}
    (hQ : ∀ q : Word, q.length < valSize av + bud →
      ∃ r, evalProg O_host BQ Q (.pair ctx (.word q)) = some (.done (.bool (A q)), r)) :
    let P := decodeProg code
    let S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
      (bud + 1) * (valSize av + bud + 6)
    ∃ r, evalProg O_host ((bud + 2) * (BQ + 12 * bud + 100 * S + 240) + 80)
      (simWithOracleProg Q) (.pair ctx (.pair (.nat code) (.pair av (.nat bud)))) =
      some (.done (match evalProg (totalOracle A) bud P av with
        | none => .pair (.nat 0) .nil
        | some (.done out, _) => .pair (.nat 1) out
        | some (.need q, _) => .pair (.nat 2) (.word q)), r) := by
  dsimp only
  set P := decodeProg code
  set inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
  set S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
    (bud + 1) * (valSize av + bud + 6)
  set stepBud := BQ + 12 * bud + 100 * S + 200
  let f : ℕ → LutzVal := fun j => .pair (.list (simBuildTbl A P av bud j)) inp
  have hiter_aux : ∀ m ≤ bud + 1, ∀ k, k + m ≤ bud + 1 →
      ∃ r, evalIter O_host (m * (stepBud + 1)) m (simWithOracleStep Q) (f k) =
        some (.done (f (k + m)), r) := by
    intro m
    induction m with
    | zero => intro _ k _; exact ⟨0, by simp [evalIter]⟩
    | succ m ih =>
      intro hm k hkm
      have hmul : (m + 1) * (stepBud + 1) = (stepBud + m * (stepBud + 1)) + 1 := by ring
      obtain ⟨r1, hr1⟩ := eval_simWithOracleStep (A := A) (Q := Q) (ctx := ctx) (av := av)
        (code := code) (bud := bud) (BQ := BQ) (j := k) (by omega) hQ
      change evalProg O_host stepBud (simWithOracleStep Q) (f k) = some (.done (f (k + 1)), r1) at hr1
      have h1s := evalProg_shift (m * (stepBud + 1)) hr1
      have hr1lt := evalProg_rem_lt hr1
      have hmin : min (r1 + m * (stepBud + 1)) (stepBud + m * (stepBud + 1)) =
          r1 + m * (stepBud + 1) := by omega
      obtain ⟨r2, hr2⟩ := ih (by omega) (k + 1) (by omega)
      have h2s := evalIter_shift r1 hr2
      have hcomm : m * (stepBud + 1) + r1 = r1 + m * (stepBud + 1) := Nat.add_comm _ _
      rw [hcomm] at h2s
      have hkm' : k + 1 + m = k + (m + 1) := by omega
      rw [hkm'] at h2s
      refine ⟨r2 + r1, ?_⟩
      rw [hmul]; simp only [evalIter, h1s, hmin, h2s]
  have hnil := evalProg_constVal_spec O_host (.list []) inp
  have hid := evalProg_id_spec O_host inp
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hnil hid
  have hf0 : f 0 = .pair (.list []) inp := rfl
  have hs1 := evalProg_prim_spec O_host .snd (f 0)
  have h1c := evalProg_constVal_spec O_host (.nat 1) (f 0)
  have hs_d := evalProg_prim_spec O_host .snd (.pair av (.nat bud))
  have hs_c := evalProg_prim_spec O_host .snd (.pair (.nat code) (.pair av (.nat bud)))
  obtain ⟨rcd1, hcd1⟩ := evalProg_comp_spec (by simpa [evalPrim] using hs_c) (by simpa [evalPrim] using hs_d)
  have hs_b := evalProg_prim_spec O_host .snd inp
  obtain ⟨rb1, hb1⟩ := evalProg_comp_spec (by simpa [inp, evalPrim] using hs_b) hcd1
  obtain ⟨ra1, ha1⟩ := evalProg_comp_spec (by simpa [hf0, evalPrim] using hs1) hb1
  obtain ⟨rcntR, hcntR⟩ := evalProg_binPrim_spec (op := .natAdd) ha1 h1c
  simp only [evalPrim] at hcntR
  obtain ⟨rit, hit⟩ := hiter_aux (bud + 1) (le_refl _) 0 (by omega)
  simp only [Nat.zero_add] at hit
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcntR hit
  set tblF := simBuildTbl A P av bud (bud + 1)
  have htblF_sz : valSize.valSizeList tblF ≤ S + 1 := by
    have hinv := (simBuildTbl_invariants A P av bud (bud + 1)).2.2.2.2
    dsimp only [tblF, S]; omega
  have hvs_inp : valSize inp ≤ S + 3 := by dsimp only [inp, S]; simp only [valSize]; omega
  have hvs_code : Nat.log2 code + 1 ≤ S := by
    have : valSize (.nat code) ≤ S := by dsimp only [S]; omega
    simpa [valSize] using this
  have hvs_bud : Nat.log2 bud + 1 ≤ S := by
    have : valSize (.nat bud) ≤ S := by dsimp only [S]; omega
    simpa [valSize] using this
  have hvs_av : valSize av ≤ S := by dsimp only [S]; omega
  have hftbl0 : ∃ r, evalProg O_host (S + 4) (.prim .fst) (f (bud + 1)) = some (.done (.list tblF), r) :=
    ⟨_, by
      have h := evalProg_prim_spec O_host .fst (f (bud + 1))
      simpa [f, tblF, evalPrim] using
        evalProg_mono (g₂ := S + 4) (by simp only [f, evalPrim, valSize]; dsimp only [tblF] at htblF_sz; omega) h⟩
  obtain ⟨rftbl, hftbl⟩ := hftbl0
  have hfsnd0 : ∃ r, evalProg O_host (S + 4) (.prim .snd) (f (bud + 1)) = some (.done inp, r) :=
    ⟨_, by
      have h := evalProg_prim_spec O_host .snd (f (bud + 1))
      simpa [f, evalPrim] using
        evalProg_mono (g₂ := S + 4) (by simp only [f, evalPrim]; omega) h⟩
  obtain ⟨rfsnd, hfsnd⟩ := hfsnd0
  obtain ⟨rft, hft⟩ := evalProg_unPrim_spec (op := .snd) hfsnd
  obtain ⟨rfcd, hfcd⟩ := evalProg_unPrim_spec (op := .fst) (by simpa [inp, evalPrim] using hft)
  obtain ⟨rfab, hfab⟩ := evalProg_unPrim_spec (op := .snd) (by simpa [inp, evalPrim] using hft)
  obtain ⟨rfm1, hfm1⟩ := evalProg_mkPair_spec hftbl (by simpa [evalPrim] using hfab)
  obtain ⟨rfm2, hfm2⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hfcd) hfm1
  have hfsim0 := evalProg_simTable_spec O_host code tblF av bud
  obtain ⟨rfsim, hfsim⟩ := evalProg_comp_spec hfm2 hfsim0
  have hfsim_m : ∃ r, evalProg O_host (bud + 20 * S + 40)
      (.comp (.mkPair (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .fst))
        (.mkPair (.prim .fst) (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .snd)))) .simTable)
      (f (bud + 1)) =
      some (.done (match evalProg (lookupTable tblF) bud (decodeProg code) av with
        | none => .pair (.nat 0) .nil
        | some (.done out, _) => .pair (.nat 1) out
        | some (.need q, _) => .pair (.nat 2) (.word q)), r) := by
    refine ⟨_, evalProg_mono (g₂ := bud + 20 * S + 40) (by
      simp only [valSize]
      linarith only [htblF_sz, hvs_inp, hvs_code, hvs_bud, hvs_av, Nat.zero_le bud, Nat.zero_le S]) hfsim⟩
  obtain ⟨rfsim', hfsim'⟩ := hfsim_m
  obtain ⟨r1, h1⟩ := evalProg_comp_spec hloop hfsim'
  obtain ⟨rf, hf⟩ := evalProg_comp_spec (by simpa [← hf0] using hinit) h1
  have hlog_bud : Nat.log2 (bud + 1) ≤ Nat.log2 bud + 1 := by
    by_cases hb0 : bud = 0
    · subst hb0; decide
    · have hlt : bud + 1 < 2 ^ (Nat.log2 bud + 2) := by
        have h1 : bud < 2 ^ (Nat.log2 bud + 1) := Nat.lt_log2_self
        have h2 : 2 ^ (Nat.log2 bud + 2) = 2 * 2 ^ (Nat.log2 bud + 1) := by rw [Nat.pow_succ]; ring
        omega
      have := (Nat.log2_lt (by omega)).mpr hlt; omega
  have hl1 : Nat.log2 1 = 0 := by decide
  have hmul_eq : (bud + 2) * (BQ + 12 * bud + 100 * S + 240) =
      (bud + 1) * (stepBud + 1) + (bud + 1) * 39 + (BQ + 12 * bud + 100 * S + 240) := by
    dsimp only [stepBud]; ring
  have hf' := evalProg_mono (g₂ := (bud + 2) * (BQ + 12 * bud + 100 * S + 240) + 80) (by
    simp only [valSize, valSize.valSizeList, hl1]
    linarith only [hmul_eq, hlog_bud, hvs_inp, hvs_code, hvs_bud, hvs_av,
      Nat.zero_le BQ, Nat.zero_le bud, Nat.zero_le S]) hf
  rw [simBuildTbl_terminates A P av bud] at hf'
  exact ⟨_, by simpa [simWithOracleProg, P] using hf'⟩

/-! ## Section 3: `Σ_2^P = NP^{SAT}` and the Low / Extended-Low Hierarchy Chain -/

private def s2EntryPair (e : Word) : LutzVal :=
  .pair (.word ((fstWord e).drop 1)) (.bool ((fstWord e).getD 0 false))

private def s2EntryPairVal : LutzVal → LutzVal
  | .word e => s2EntryPair e
  | _ => .pair (.word []) (.bool false)

private def s2EntryToPairProg : LutzProg :=
  .comp (.prim .snd)
    (.mkPair (.comp (.mkPair (.constVal (.nat 1)) (.prim .fstWordOp)) (.prim .wordDrop))
      (.comp (.mkPair (.prim .fstWordOp) (.constVal (.nat 0))) (.prim .wordGetBit)))

private def s2PosEntryValid (V : LutzProg) (t w : PolyBound) (e : Word) : Bool :=
  let bq := fstWord e
  let wit := sndWord e
  if 1 ≤ bq.length then
    if bq.getD 0 false then
      decide (wit.length ≤ w.eval (bq.drop 1).length) &&
      (runBool emptyOracle (t.eval (pairWord (bq.drop 1) wit).length) V (pairWord (bq.drop 1) wit)).getD false
    else true
  else false

private def s2PosEntryValidVal (V : LutzProg) (t w : PolyBound) : LutzVal → Bool
  | .word e => s2PosEntryValid V t w e
  | _ => false

private def s2PosBranchProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let wit := LutzProg.comp e (.prim .sndWordOp)
  let q := LutzProg.comp (.mkPair (.constVal (.nat 1)) bq) (.prim .wordDrop)
  let qw := LutzProg.comp (.mkPair q wit) (.prim .pairWordOp)
  let okLen := LutzProg.comp (.mkPair (.comp wit (.prim .wordLen))
    (.comp (.comp q (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  .ite okLen (.comp qw V) (.constVal (.bool false))

private def s2PosEntryProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let b := LutzProg.comp (.mkPair bq (.constVal (.nat 0))) (.prim .wordGetBit)
  .ite (.comp (.mkPair (.constVal (.nat 1)) (.comp bq (.prim .wordLen))) (.prim .natLe))
    (.ite b (s2PosBranchProg V w) (.constVal (.bool true)))
    (.constVal (.bool false))

private def s2TblSimAccepts (P : LutzProg) (tP : PolyBound) (x w : Word) (tbl : List LutzVal) : Bool :=
  let simRes : LutzVal :=
    match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  decide (simRes = .pair (.nat 1) (.bool true))

private def s2TblSimChkProg (P : LutzProg) (tP : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getChain : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getXW : LutzProg := .comp (.mkPair getX getW) (.prim .pairWordOp)
  let getList : LutzProg := .comp getChain unpackWordChainProg
  let mkTbl : LutzProg := .comp (.mkPair (.constVal .nil) getList) (listMapProg s2EntryToPairProg)
  let simRun : LutzProg := .comp
    (.mkPair (.constVal (.nat (encodeProg P)))
      (.mkPair mkTbl (.mkPair getXW (.comp (.comp getXW (.prim .wordLen)) (polyEvalProg tP)))))
    .simTable
  .comp (.mkPair simRun (.constVal (.list [.pair (.nat 1) (.bool true)]))) (.prim .listMem)

private def s2NegRefuteProg (V : LutzProg) (wS : PolyBound) : LutzProg :=
  -- Input `.word (pairWord z (pairWord e u))`: checks `e ∈ es(z)`, `1 ≤ |fstWord e|`,
  -- `(fstWord e).getD 0 false = false`, `|u| ≤ wS(|(fstWord e).drop 1|)`, `V ⟨q, u⟩ = true`.
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getE : LutzProg := .comp getU (.prim .fstWordOp)
  let getWit : LutzProg := .comp getU (.prim .sndWordOp)
  let getEs : LutzProg := .comp (.comp (.comp getZ (.prim .sndWordOp)) (.prim .sndWordOp)) unpackWordChainProg
  let inEs : LutzProg := .comp (.mkPair getE getEs) (.prim .listMem)
  let bq : LutzProg := .comp getE (.prim .fstWordOp)
  let hasBit : LutzProg := .comp (.mkPair (.constVal (.nat 1)) (.comp bq (.prim .wordLen))) (.prim .natLe)
  let isFalse : LutzProg := .comp (.comp (.mkPair bq (.constVal (.nat 0))) (.prim .wordGetBit)) (.prim .boolNot)
  let q : LutzProg := .comp (.mkPair (.constVal (.nat 1)) bq) (.prim .wordDrop)
  let okLen : LutzProg := .comp (.mkPair (.comp getWit (.prim .wordLen))
    (.comp (.comp q (.prim .wordLen)) (polyEvalProg wS))) (.prim .natLe)
  let runV : LutzProg := .comp (.comp (.mkPair q getWit) (.prim .pairWordOp)) V
  .ite inEs (.ite hasBit (.ite isFalse (.ite okLen runV (.constVal (.bool false)))
    (.constVal (.bool false))) (.constVal (.bool false))) (.constVal (.bool false))

private def s2MaxLenB : PolyBound := (PolyBound.linear 4).add (PolyBound.const 2)

private def s2EntryBud (tS wS : PolyBound) : PolyBound :=
  (tS.comp s2MaxLenB).add
    ((PolyBound.const (2 * (wS.k + 2) ^ 2 + 8 * (Nat.log2 wS.c + 4) + 200)).mul (PolyBound.linear 20))

private def s2SimBud (P : LutzProg) (tP wB : PolyBound) : PolyBound :=
  (tP.comp s2MaxLenB).add
    ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))

private theorem eval_s2PosEntryProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (n : ℕ) (e : Word) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle) ((s2EntryBud t w).eval n)
      (s2PosEntryProg V w) (.pair .nil (.word e)) =
      some (.done (.bool (s2PosEntryValid V t w e)), r) := by
  set bq := fstWord e
  set wit := sndWord e
  set q := bq.drop 1
  have hbql : bq.length ≤ n := (fstWord_length_le e).trans hel
  have hwitl : wit.length ≤ n := (sndWord_length_le e).trans hel
  have hql : q.length ≤ n := by simp only [q, List.length_drop]; omega
  have hlogbq : Nat.log2 bq.length ≤ n := (Nat.log2_le_self _).trans hbql
  have hlogwit : Nat.log2 wit.length ≤ n := (Nat.log2_le_self _).trans hwitl
  have hlogq : Nat.log2 q.length ≤ n := (Nat.log2_le_self _).trans hql
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl0 : Nat.log2 0 = 0 := by decide
  have hent_ge : t.eval (s2MaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
      8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 200 * (20 * (n + 1)) ≤ (s2EntryBud t w).eval n := by
    have ha := (t.comp s2MaxLenB).le_add
      ((PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 200)).mul (PolyBound.linear 20)) n
    have hc := t.le_comp s2MaxLenB n
    have hm := (PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 200)).eval_mul
      (PolyBound.linear 20) n
    have hcc : (PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 200)).eval n =
        2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 200 := by simp [PolyBound.const, PolyBound.eval]
    have hlin : (PolyBound.linear 20).eval n = 20 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hr : (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 200) * (20 * (n + 1)) =
        2 * (w.k + 2) ^ 2 * (20 * (n + 1)) + 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) +
        200 * (20 * (n + 1)) := by ring
    dsimp only [s2EntryBud]; rw [hcc, hlin] at hm; omega
  have he_op : evalProg (totalOracle emptyOracle) (e.length + 2) (.prim .snd) (.pair .nil (.word e)) =
      some (.done (.word e), 0) := by
    simpa [evalPrim, valSize] using evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair .nil (.word e))
  obtain ⟨rbq, hbq⟩ := evalProg_unPrim_spec (op := .fstWordOp) he_op
  obtain ⟨rwit, hwit⟩ := evalProg_unPrim_spec (op := .sndWordOp) he_op
  simp only [evalPrim] at hbq hwit
  have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.pair .nil (.word e))
  have h0c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 0) (.pair .nil (.word e))
  obtain ⟨rbl, hbl⟩ := evalProg_unPrim_spec (op := .wordLen) hbq
  obtain ⟨rc1, hc1⟩ := evalProg_binPrim_spec (op := .natLe) h1c (by simpa [evalPrim] using hbl)
  let eP := LutzProg.prim .snd
  let bqP := LutzProg.comp eP (.prim .fstWordOp)
  let bP := LutzProg.comp (.mkPair bqP (.constVal (.nat 0))) (.prim .wordGetBit)
  by_cases h1le : 1 ≤ bq.length
  · dsimp only [bq] at h1le
    simp only [evalPrim, h1le, decide_true] at hc1
    obtain ⟨rb, hb⟩ := evalProg_binPrim_spec (op := .wordGetBit) hbq h0c
    simp only [evalPrim] at hb
    cases hbv : (fstWord e).getD 0 false with
    | false =>
      rw [hbv] at hb
      have htc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool true) (.pair .nil (.word e))
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := s2PosBranchProg V w) hb htc
      obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
      have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
        dsimp only [bq] at hbql hlogbq
        simp only [valSize, hl1, hl0]
        linarith only [hent_ge, hel, hbql, hlogbq, Nat.zero_le n,
          Nat.zero_le (t.eval (s2MaxLenB.eval n)),
          Nat.zero_le (2 * (w.k + 2) ^ 2 * (20 * (n + 1))),
          Nat.zero_le (8 * (Nat.log2 w.c + 4) * (20 * (n + 1)))]) hi3
      have hval : s2PosEntryValid V t w e = true := by
        simp only [s2PosEntryValid, h1le, ↓reduceIte, hbv, Bool.false_eq_true]
      rw [hval]; exact ⟨_, by dsimp only [s2PosEntryProg]; exact hi3'⟩
    | true =>
      rw [hbv] at hb
      obtain ⟨rq, hq⟩ := evalProg_binPrim_spec (op := .wordDrop) h1c hbq
      simp only [evalPrim] at hq
      obtain ⟨rwl, hwl⟩ := evalProg_unPrim_spec (op := .wordLen) hwit
      obtain ⟨rql, hql'⟩ := evalProg_unPrim_spec (op := .wordLen) hq
      simp only [evalPrim] at hql'
      have hql_eq : (List.drop 1 (fstWord e)).length ≤ n := by
        simpa [q, bq] using hql
      obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp w hql_eq hql'
      obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) (by simpa [evalPrim] using hwl) hpw
      have hlogw := log2_polyEval_le w q.length
      have hlogw' : Nat.log2 (w.eval q.length) ≤ w.k * (n + 2) + Nat.log2 w.c + 1 := by
        have h3 : w.k * (q.length + 2) ≤ w.k * (n + 2) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hw_t1 : (w.k + 2) ^ 2 * (n + 12) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hw_t2 : w.k * (n + 2) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
        Nat.mul_le_mul (by nlinarith) (by omega)
      have hw_2 : 2 * ((w.k + 2) ^ 2 * (20 * (n + 1))) = 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) := by ring
      have hw_c : 2 * (8 * (Nat.log2 w.c + 4)) ≤ 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) := by
        have h : 2 * (8 * (Nat.log2 w.c + 4)) = 8 * (Nat.log2 w.c + 4) * 2 := by ring
        rw [h]; exact Nat.mul_le_mul_left _ (by omega)
      have hlogw_le : Nat.log2 (w.eval q.length) + 1 ≤
          (w.k + 2) ^ 2 * (20 * (n + 1)) + 8 * (Nat.log2 w.c + 4) := by omega
      have hpwl : (pairWord q wit).length ≤ s2MaxLenB.eval n := by
        have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) n
        have hlin : (PolyBound.linear 4).eval n = 4 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
        have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [s2MaxLenB]; omega
      by_cases hlen : wit.length ≤ w.eval q.length
      · have hlen' : (sndWord e).length ≤ w.eval (List.drop 1 (fstWord e)).length := hlen
        simp only [evalPrim, hlen', decide_true] at hok
        obtain ⟨rqw, hqw⟩ := evalProg_binPrim_spec (op := .pairWordOp) hq hwit
        simp only [evalPrim] at hqw
        obtain ⟨bv, hbv_run⟩ := htot (pairWord q wit)
        have hrun := hbv_run; unfold runBool runVal at hrun
        cases hev : evalProg (totalOracle emptyOracle) (t.eval (pairWord q wit).length) V
            (.word (pairWord q wit)) with
        | none => rw [hev] at hrun; cases hrun
        | some pv =>
          rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
          cases resv with
          | need _ => cases hrun
          | done valv =>
            cases valv with
            | bool bb =>
              simp only [Option.some.injEq] at hrun; subst hrun
              obtain ⟨rv, hv⟩ := evalProg_comp_spec hqw (by simpa [q, bq, wit] using hev)
              obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hv
              change evalProg (totalOracle emptyOracle) _ (s2PosBranchProg V w) (.pair .nil (.word e)) =
                  some (.done (.bool bb), ri1) at hi1
              obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hb hi1
              obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
              have ht_le : t.eval (pairWord (List.drop 1 (fstWord e)) (sndWord e)).length ≤
                  t.eval (s2MaxLenB.eval n) := t.eval_mono hpwl
              have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
                dsimp only [q, bq, wit] at hbql hwitl hql hlogbq hlogwit hlogq hlogw' hlogw_le ⊢
                simp only [valSize, pairWord_length, List.length_drop, hl1, hl0]
                  at hql hlogq hlogw' hlogw_le ht_le ⊢
                omega) hi3
              have hval : s2PosEntryValid V t w e = bb := by
                simp only [s2PosEntryValid]; dsimp only [bq, wit, q] at hlen hbv_run
                simp only [h1le, ↓reduceIte, hbv, hlen, decide_true, Bool.true_and, hbv_run, Option.getD_some]
              rw [hval]; exact ⟨_, by dsimp only [s2PosEntryProg]; exact hi3'⟩
            | _ => cases hrun
      · have hlen' : ¬ (sndWord e).length ≤ w.eval (List.drop 1 (fstWord e)).length := hlen
        simp only [evalPrim, hlen', decide_false] at hok
        have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.pair .nil (.word e))
        let qwP := LutzProg.comp (.mkPair (.comp (.mkPair (.constVal (.nat 1)) bqP) (.prim .wordDrop))
          (.comp eP (.prim .sndWordOp))) (.prim .pairWordOp)
        obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := .comp qwP V) hok hfc
        change evalProg (totalOracle emptyOracle) _ (s2PosBranchProg V w) (.pair .nil (.word e)) =
            some (.done (.bool false), ri1) at hi1
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hb hi1
        obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
        have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
          dsimp only [q, bq, wit] at hbql hwitl hql hlogbq hlogwit hlogq hlogw' hlogw_le ⊢
          simp only [valSize, List.length_drop, hl1, hl0] at hql hlogq hlogw' hlogw_le ⊢
          omega) hi3
        have hval : s2PosEntryValid V t w e = false := by
          simp only [s2PosEntryValid]; dsimp only [bq, wit, q] at hlen
          simp only [h1le, ↓reduceIte, hbv, hlen, decide_false, Bool.false_and]
        rw [hval]; exact ⟨_, by dsimp only [s2PosEntryProg]; exact hi3'⟩
  · dsimp only [bq] at h1le
    simp only [evalPrim, h1le, decide_false] at hc1
    have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.pair .nil (.word e))
    obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := .ite bP (s2PosBranchProg V w) (.constVal (.bool true)))
      hc1 hfc
    have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
      dsimp only [bq] at hbql hlogbq
      simp only [valSize, hl1]
      linarith only [hent_ge, hel, hbql, hlogbq, Nat.zero_le n,
        Nat.zero_le (t.eval (s2MaxLenB.eval n)),
        Nat.zero_le (2 * (w.k + 2) ^ 2 * (20 * (n + 1))),
        Nat.zero_le (8 * (Nat.log2 w.c + 4) * (20 * (n + 1)))]) hi3
    have hval : s2PosEntryValid V t w e = false := by
      simp only [s2PosEntryValid, h1le, ↓reduceIte]
    rw [hval]; exact ⟨_, by dsimp only [s2PosEntryProg]; exact hi3'⟩

private theorem eval_s2TblSimChkProg (P : LutzProg) (tP wB : PolyBound) (z : Word) :
    let x := fstWord z
    let w := fstWord (sndWord z)
    let es := decodeWordChain (sndWord (sndWord z))
    let tbl := (es.reverse.map s2EntryPair).reverse
    ∃ r, evalProg (totalOracle emptyOracle) (5 * (s2SimBud P tP wB).eval z.length + 200)
      (s2TblSimChkProg P tP) (.word z) = some (.done (.bool (s2TblSimAccepts P tP x w tbl)), r) := by
  dsimp only
  set x := fstWord z
  set w := fstWord (sndWord z)
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set tbl := (es.reverse.map s2EntryPair).reverse
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_list_sz : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have hgetX : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .fstWordOp) (.word z) =
      some (.done (.word x), z.length + 2 - (x.length + 2)) := by
    simpa [x, evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by dsimp only [x] at hxl; simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word z))
  have hgetSnd : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .sndWordOp) (.word z) =
      some (.done (.word (sndWord z)), z.length + 2 - ((sndWord z).length + 2)) := by
    simpa [evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by simp [evalPrim, valSize]; omega) (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word z))
  obtain ⟨rw0, hw0⟩ := evalProg_unPrim_spec (op := .fstWordOp) hgetSnd
  obtain ⟨rc0, hc0⟩ := evalProg_unPrim_spec (op := .sndWordOp) hgetSnd
  simp only [evalPrim, valSize] at hw0 hc0
  have hgetW : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.word z) = some (.done (.word w), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [w] at hwl; omega) hw0⟩
  have hgetCh : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .sndWordOp)) (.word z) = some (.done (.word chainW), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [chainW] at hchl; omega) hc0⟩
  have hgetList : ∃ r, evalProg (totalOracle emptyOracle) (90 * (z.length + 1) ^ 2)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) := by
    obtain ⟨r1, h1⟩ := hgetCh
    obtain ⟨r2, h2⟩ := eval_unpackWordChainProg (totalOracle emptyOracle) chainW
    obtain ⟨r3, h3⟩ := evalProg_comp_spec h1 h2
    have hsq : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by nlinarith) h3⟩
  have hentryPair_spec : ∀ v ∈ es.reverse.map LutzVal.word,
      ∃ r, evalProg (totalOracle emptyOracle) (12 * z.length + 60) s2EntryToPairProg (.pair .nil v) =
        some (.done (s2EntryPairVal v), r) := by
    intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
    have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
    have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
    have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.word e)
    have h0c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 0) (.word e)
    have hfw := evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word e)
    obtain ⟨rq, hq⟩ := evalProg_binPrim_spec (op := .wordDrop) h1c (by simpa [evalPrim] using hfw)
    obtain ⟨rb, hb⟩ := evalProg_binPrim_spec (op := .wordGetBit) (by simpa [evalPrim] using hfw) h0c
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec (by simpa [evalPrim] using hq) (by simpa [evalPrim] using hb)
    have hsnd := evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair .nil (.word e))
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hsnd (by simpa [evalPrim] using hm)
    have hl1 : Nat.log2 1 = 0 := by decide
    have hl0 : Nat.log2 0 = 0 := by decide
    exact ⟨_, by
      simpa [s2EntryToPairProg, s2EntryPairVal, s2EntryPair, evalPrim] using
        evalProg_mono (g₂ := 12 * z.length + 60)
          (by simp only [evalPrim, valSize, List.length_tail, hl1, hl0]; omega) hf⟩
  have hmkTbl : ∃ r, evalProg (totalOracle emptyOracle) (500 * (z.length + 1) ^ 3 + 200)
      (.comp (.mkPair (.constVal .nil)
        (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg))
        (listMapProg s2EntryToPairProg)) (.word z) = some (.done (.list tbl), r) := by
    obtain ⟨rgl, hgl⟩ := hgetList
    have hnc := evalProg_constVal_spec (totalOracle emptyOracle) .nil (.word z)
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hnc hgl
    have hM : ∀ v ∈ es.reverse.map LutzVal.word, valSize (s2EntryPairVal v) ≤ z.length + 4 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
      have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      simp only [s2EntryPairVal, s2EntryPair, valSize, List.length_drop]; omega
    obtain ⟨rmap, hmap⟩ := eval_listMapProg hentryPair_spec hM
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hmap
    have htbl_eq : ((es.reverse.map LutzVal.word).map s2EntryPairVal).reverse = tbl := by
      simp only [tbl, List.map_map]; rfl
    rw [htbl_eq] at hf
    have hlen_le : (es.reverse.map LutzVal.word).length ≤ z.length := by
      simp only [List.length_map, List.length_reverse]; dsimp only [es]; have := hes_len.1; omega
    have hmul1 : (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) ≤ (z.length + 1) ^ 2 * 5 := by
      have := Nat.mul_le_mul (show (es.reverse.map LutzVal.word).length ≤ z.length + 1 by omega)
        (show z.length + 5 ≤ 5 * (z.length + 1) by omega)
      nlinarith
    have hmul2 : ((es.reverse.map LutzVal.word).length + 1) *
        (12 * z.length + 60 + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word)) +
          (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) + (z.length + 4)) + 60) ≤
        (z.length + 1) * (200 * (z.length + 1) ^ 2 + 200) :=
      Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_list_sz ⊢; nlinarith)
    exact ⟨_, evalProg_mono (g₂ := 500 * (z.length + 1) ^ 3 + 200)
      (by simp only [valSize] at hval_list_sz ⊢; nlinarith) hf⟩
  set simRes : LutzVal :=
    match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  have hmax_ge : (pairWord x w).length ≤ s2MaxLenB.eval z.length := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) z.length
    have hlin4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length]; dsimp only [s2MaxLenB]; omega
  set Z3 := (z.length + 1) ^ 3
  have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (by omega)
  have hZ1_le : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := by dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hsimB_expand : tP.eval (pairWord x w).length +
      4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
      8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
      4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) ≤
      (s2SimBud P tP wB).eval z.length := by
    have ha := (tP.comp s2MaxLenB).le_add
      ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600)).mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
    have htp := (tP.eval_mono hmax_ge).trans (tP.le_comp s2MaxLenB z.length)
    have hlin2 : (PolyBound.linear 2).eval z.length = 2 * (z.length + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hm1 := (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval_mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
    have hm2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) z.length
    have hm3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) z.length
    have hcc : (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval z.length =
      4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600 := by simp [PolyBound.const, PolyBound.eval]
    have hcube : ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval z.length =
        8 * Z3 := by rw [← hm2, ← hm3, hlin2]; dsimp only [Z3]; ring
    have hr : (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600) * (8 * Z3) =
        4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
        8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
        4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) := by ring
    dsimp only [s2SimBud] at ha ⊢; rw [hcc, hcube] at hm1; omega
  obtain ⟨rw1, hw1⟩ := hgetW
  obtain ⟨rxw, hxw⟩ := evalProg_binPrim_spec (op := .pairWordOp) hgetX hw1
  simp only [evalPrim] at hxw
  obtain ⟨rxwl, hxwl⟩ := evalProg_unPrim_spec (op := .wordLen) hxw
  have hpw_le_3z : (pairWord x w).length ≤ 3 * z.length + 1 := by simp [pairWord_length]; omega
  obtain ⟨rtpc, htpc⟩ := evalProg_polyEval_comp tP hpw_le_3z (by simpa [evalPrim] using hxwl)
  obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec hxw htpc
  obtain ⟨rtbl, htbl⟩ := hmkTbl
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec htbl hm3
  have hcode := evalProg_constVal_spec (totalOracle emptyOracle) (.nat (encodeProg P)) (.word z)
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hcode hm2
  have hsim0 := evalProg_simTable_spec (totalOracle emptyOracle) (encodeProg P) tbl (.word (pairWord x w))
    (tP.eval (pairWord x w).length)
  simp only [decodeProg_encodeProg] at hsim0
  obtain ⟨rsim, hsim⟩ := evalProg_comp_spec hm1 hsim0
  change evalProg (totalOracle emptyOracle) _ _ (.word z) = some (.done simRes, rsim) at hsim
  have htbl_sz : valSize (.list tbl) ≤ 6 * (z.length + 1) ^ 2 := by
    have h1 : valSize.valSizeList tbl ≤ tbl.length * (z.length + 5) + 1 := by
      simp only [tbl, valSizeList_reverse, List.length_reverse, List.length_map]
      simpa [List.length_reverse] using
        valSizeList_map_le es.reverse s2EntryPair (z.length + 4) fun e he => by
          have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
          have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
          simp only [s2EntryPair, valSize, List.length_drop]; omega
    have htl : tbl.length ≤ z.length := by
      simp only [tbl, List.length_reverse, List.length_map]; dsimp only [es]; have := hes_len.1; omega
    have hmul : tbl.length * (z.length + 5) ≤ (z.length + 1) * (5 * (z.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (z.length + 1) * (5 * (z.length + 1)) = 5 * (z.length + 1) ^ 2 := by ring
    have hpos : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 (z.length + 1) (by omega)
    simp only [valSize]; omega
  have hlogpw0 : Nat.log2 (pairWord x w).length ≤ 3 * z.length + 1 :=
    (Nat.log2_le_self _).trans hpw_le_3z
  have hlogtp : Nat.log2 (tP.eval (pairWord x w).length) ≤
      tP.k * (3 * z.length + 3) + Nat.log2 tP.c + 1 := by
    have h1 := log2_polyEval_le tP (pairWord x w).length
    have h2 : tP.k * ((pairWord x w).length + 2) ≤ tP.k * (3 * z.length + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have htp_t1 : (tP.k + 2) ^ 2 * (3 * z.length + 1 + 12) ≤ (tP.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have htp_t2 : tP.k * (3 * z.length + 3) ≤ (tP.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have htp_4 : 4 * ((tP.k + 2) ^ 2 * (8 * Z3)) = 4 * (tP.k + 2) ^ 2 * (8 * Z3) := by ring
  have htp_16 : (tP.k + 2) ^ 2 * (16 * Z3) = 2 * ((tP.k + 2) ^ 2 * (8 * Z3)) := by ring
  have htp_c : 2 * (8 * (Nat.log2 tP.c + 4)) ≤ 8 * (Nat.log2 tP.c + 4) * (8 * Z3) := by
    have h : 2 * (8 * (Nat.log2 tP.c + 4)) = 8 * (Nat.log2 tP.c + 4) * 2 := by ring
    rw [h]; exact Nat.mul_le_mul_left _ (by omega)
  have hcode_t : 4 * valSize (.nat (encodeProg P)) ≤ 4 * valSize (.nat (encodeProg P)) * (8 * Z3) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hsim' := evalProg_mono (g₂ := 2 * (s2SimBud P tP wB).eval z.length + 80) (by
    have h500 : 500 * (z.length + 1) ^ 3 = 500 * Z3 := rfl
    have h600 : 600 * (8 * Z3) = 4800 * Z3 := by ring
    simp only [valSize, pairWord_length] at htbl_sz hsimB_expand hcode_t hlogpw0 hlogtp ⊢
    omega) hsim
  have hsim_sz : valSize simRes ≤ 2 * (s2SimBud P tP wB).eval z.length + 80 + z.length + 1 := by
    have := evalProg_done_size_le hsim'; simp only [valSize] at this; omega
  have hlst := evalProg_constVal_spec (totalOracle emptyOracle)
    (.list [.pair (.nat 1) (.bool true)]) (.word z)
  obtain ⟨rf, hf⟩ := evalProg_binPrim_spec (op := .listMem) hsim' hlst
  have hl1 : Nat.log2 1 = 0 := by decide
  have hf' := evalProg_mono (g₂ := 5 * (s2SimBud P tP wB).eval z.length + 200) (by
    simp only [evalPrim, valSize, valSize.valSizeList, hl1] at hsim_sz hsimB_expand ⊢; omega) hf
  have hval : evalPrim .listMem (.pair simRes (.list [.pair (.nat 1) (.bool true)])) =
      .bool (s2TblSimAccepts P tP x w tbl) := by simp [evalPrim, s2TblSimAccepts, simRes]
  rw [hval] at hf'
  exact ⟨_, by dsimp only [s2TblSimChkProg]; exact hf'⟩

private def s2PosChkProg (P Vs : LutzProg) (tP wB ws : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getCh : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getEs : LutzProg := .comp getCh unpackWordChainProg
  let chkWLen : LutzProg := .comp (.mkPair (.comp getW (.prim .wordLen))
    (.comp (.comp getX (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkPos : LutzProg := .comp (.mkPair (.constVal .nil) getEs) (listAllProg (s2PosEntryProg Vs ws))
  .ite chkWLen (.ite chkPos (s2TblSimChkProg P tP) (.constVal (.bool false))) (.constVal (.bool false))

private def s2TotBud (P : LutzProg) (tP wB ts ws : PolyBound) : PolyBound :=
  let entBud := s2EntryBud ts ws
  let simBud := s2SimBud P tP wB
  (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
    (simBud.add (entBud.add (PolyBound.linear 100)))).mul (PolyBound.const 400)

private theorem s2TotBud_ge (P : LutzProg) (tP wB ts ws : PolyBound) (n : ℕ) :
    400 * (2 * (n + 1) * ((s2EntryBud ts ws).eval n + 60 * (n + 1)) +
      ((s2SimBud P tP wB).eval n + (s2EntryBud ts ws).eval n + 100 * (n + 1))) ≤
      (s2TotBud P tP wB ts ws).eval n := by
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  have hm1 := (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
    (simBud.add (entBud.add (PolyBound.linear 100)))).eval_mul (PolyBound.const 400) n
  have ha1 := ((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).le_add
    (simBud.add (entBud.add (PolyBound.linear 100))) n
  have ha2 := simBud.le_add (entBud.add (PolyBound.linear 100)) n
  have ha3 := entBud.le_add (PolyBound.linear 100) n
  have hm2 := (PolyBound.linear 2).eval_mul (entBud.add (PolyBound.linear 60)) n
  have ha4 := entBud.le_add (PolyBound.linear 60) n
  have hc400 : (PolyBound.const 400).eval n = 400 := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hl60 : (PolyBound.linear 60).eval n = 60 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hl100 : (PolyBound.linear 100).eval n = 100 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hmul_le : 2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) ≤
      ((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).eval n := by
    rw [← hm2, hl2]; exact Nat.mul_le_mul_left _ (by rw [← hl60]; exact ha4)
  have hsum_le : 2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) +
      (simBud.eval n + entBud.eval n + 100 * (n + 1)) ≤
      (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
        (simBud.add (entBud.add (PolyBound.linear 100)))).eval n := by
    have h2 : simBud.eval n + entBud.eval n + 100 * (n + 1) ≤
        (simBud.add (entBud.add (PolyBound.linear 100))).eval n := by
      rw [Nat.add_assoc, ← hl100]
      exact (Nat.add_le_add_left ha3 (simBud.eval n)).trans ha2
    exact (Nat.add_le_add hmul_le h2).trans ha1
  have hfinal : 400 * (2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) +
      (simBud.eval n + entBud.eval n + 100 * (n + 1))) ≤
      ((((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
        (simBud.add (entBud.add (PolyBound.linear 100)))).mul (PolyBound.const 400)).eval n := by
    rw [← hm1, hc400]
    have h400 : 400 * (2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) +
        (simBud.eval n + entBud.eval n + 100 * (n + 1))) =
        (2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) +
        (simBud.eval n + entBud.eval n + 100 * (n + 1))) * 400 := Nat.mul_comm _ _
    rw [h400]
    exact Nat.mul_le_mul_right 400 hsum_le
  exact hfinal

private theorem eval_s2PosChkProg {P Vs : LutzProg} {tP wB ts ws : PolyBound}
    (htotS : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (ts.eval z.length) Vs z = some b)
    (z : Word) {N : ℕ} (hzl : z.length ≤ N) :
    let x := fstWord z
    let w := fstWord (sndWord z)
    let es := decodeWordChain (sndWord (sndWord z))
    let tbl := (es.reverse.map s2EntryPair).reverse
    ∃ r, evalProg (totalOracle emptyOracle) ((s2TotBud P tP wB ts ws).eval N / 3)
      (s2PosChkProg P Vs tP wB ws) (.word z) =
      some (.done (.bool (decide (w.length ≤ wB.eval x.length) &&
        es.reverse.all (s2PosEntryValid Vs ts ws) && s2TblSimAccepts P tP x w tbl)), r) := by
  dsimp only
  set x := fstWord z
  set w := fstWord (sndWord z)
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set tbl := (es.reverse.map s2EntryPair).reverse
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  set totBud := s2TotBud P tP wB ts ws
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have hgetX : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .fstWordOp) (.word z) =
      some (.done (.word x), z.length + 2 - (x.length + 2)) := by
    simpa [x, evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by dsimp only [x] at hxl; simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word z))
  have hgetSnd : evalProg (totalOracle emptyOracle) (z.length + 2) (.prim .sndWordOp) (.word z) =
      some (.done (.word (sndWord z)), z.length + 2 - ((sndWord z).length + 2)) := by
    simpa [evalPrim, valSize] using evalProg_mono (g₂ := z.length + 2)
      (by simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word z))
  obtain ⟨rw0, hw0⟩ := evalProg_unPrim_spec (op := .fstWordOp) hgetSnd
  obtain ⟨rc0, hc0⟩ := evalProg_unPrim_spec (op := .sndWordOp) hgetSnd
  simp only [evalPrim, valSize] at hw0 hc0
  have hgetW : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.word z) = some (.done (.word w), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [w] at hwl; omega) hw0⟩
  have hgetCh : ∃ r, evalProg (totalOracle emptyOracle) (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .sndWordOp)) (.word z) = some (.done (.word chainW), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [chainW] at hchl; omega) hc0⟩
  obtain ⟨rw1, hw1⟩ := hgetW
  obtain ⟨rwl, hwl'⟩ := evalProg_unPrim_spec (op := .wordLen) hw1
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hgetX
  obtain ⟨rwb, hwb'⟩ := evalProg_polyEval_comp wB hxl (by simpa [evalPrim] using hxl')
  obtain ⟨rchkW, hchkW⟩ := evalProg_binPrim_spec (op := .natLe) (by simpa [evalPrim] using hwl') hwb'
  have hlogwb := log2_polyEval_le wB x.length
  have hlogwb' : Nat.log2 (wB.eval x.length) ≤ wB.k * (z.length + 2) + Nat.log2 wB.c + 1 := by
    have := Nat.mul_le_mul_left wB.k (show x.length + 2 ≤ z.length + 2 by omega); omega
  have hlogw : Nat.log2 w.length ≤ z.length := (Nat.log2_le_self _).trans hwl
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  let chkWLen : LutzProg := .comp (.mkPair (.comp (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.prim .wordLen))
    (.comp (.comp (.prim .fstWordOp) (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkPos : LutzProg := .comp (.mkPair (.constVal .nil)
    (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg))
    (listAllProg (s2PosEntryProg Vs ws))
  have hchkW' : ∃ r, evalProg (totalOracle emptyOracle)
      (2 * (wB.k + 2) ^ 2 * (z.length + 12) + 16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40)
      chkWLen (.word z) = some (.done (.bool (decide (w.length ≤ wB.eval x.length))), r) := by
    have hchkW0 := hchkW
    simp only [evalPrim, valSize] at hchkW0
    have h1 : wB.k * (z.length + 2) ≤ (wB.k + 2) ^ 2 * (z.length + 12) :=
      Nat.mul_le_mul (by nlinarith) (by omega)
    have h2 : 2 * (wB.k + 2) ^ 2 * (z.length + 12) =
        (wB.k + 2) ^ 2 * (z.length + 12) + (wB.k + 2) ^ 2 * (z.length + 12) := by ring
    exact ⟨_, evalProg_mono (g₂ := 2 * (wB.k + 2) ^ 2 * (z.length + 12) +
        16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40) (by omega) hchkW0⟩
  obtain ⟨rc1, hc1⟩ := hgetCh
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg (totalOracle emptyOracle) chainW
  obtain ⟨rgl, hgl⟩ := evalProg_comp_spec hc1 hunp
  have hgl0 : ∃ r, evalProg (totalOracle emptyOracle) (90 * (z.length + 1) ^ 2)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) :=
    ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by
      have : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith) hgl⟩
  obtain ⟨rgl', hgl'⟩ := hgl0
  have hnc := evalProg_constVal_spec (totalOracle emptyOracle) .nil (.word z)
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hnc hgl'
  have hce : ∀ v ∈ es.reverse.map LutzVal.word,
      ∃ r, evalProg (totalOracle emptyOracle) (entBud.eval z.length) (s2PosEntryProg Vs ws)
        (.pair .nil v) = some (.done (.bool (s2PosEntryValidVal Vs ts ws v)), r) := by
    intro v hv; rcases List.mem_map.mp hv with ⟨ev, hev, rfl⟩
    exact eval_s2PosEntryProg htotS z.length ev ((hes_len.2 ev (List.mem_reverse.mp hev)).trans hchl)
  obtain ⟨rall, hall⟩ := eval_listAllProg hce
  obtain ⟨rpe, hpe⟩ := evalProg_comp_spec hm hall
  have hall_eq : (es.reverse.map LutzVal.word).all (s2PosEntryValidVal Vs ts ws) =
      es.reverse.all (s2PosEntryValid Vs ts ws) := by
    induction es.reverse with | nil => rfl | cons a as ih => simp [s2PosEntryValidVal, ih]
  rw [hall_eq] at hpe
  have hlen_es : (es.reverse.map LutzVal.word).length ≤ z.length := by
    simp only [List.length_map, List.length_reverse]; dsimp only [es]; omega
  have hpe' : ∃ r, evalProg (totalOracle emptyOracle)
      ((z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
      chkPos (.word z) = some (.done (.bool (es.reverse.all (s2PosEntryValid Vs ts ws))), r) := by
    have hmul : ((es.reverse.map LutzVal.word).length + 1) *
        (entBud.eval z.length + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word))) + 60) ≤
        (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) :=
      Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; omega)
    have hzk : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hpe0 : evalProg (totalOracle emptyOracle) _ chkPos (.word z) =
        some (.done (.bool (es.reverse.all (s2PosEntryValid Vs ts ws))), rpe) := hpe
    exact ⟨_, evalProg_mono
      (g₂ := (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
      (by simp only [valSize] at hval_es hmul ⊢; omega) hpe0⟩
  obtain ⟨rsim, hsim⟩ := eval_s2TblSimChkProg P tP wB z
  have htot_ge := s2TotBud_ge P tP wB ts ws N
  set Z3 := (z.length + 1) ^ 3
  have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (by omega)
  have hZ1_le : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hsimB_z : 4 * (wB.k + 2) ^ 2 * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) + 600 * (8 * Z3) ≤
      simBud.eval z.length := by
    have ha := (tP.comp s2MaxLenB).le_add
      ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600)).mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
    have hm1 := (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval_mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
    have hm2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) z.length
    have hm3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) z.length
    have hl2 : (PolyBound.linear 2).eval z.length = 2 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hcc : (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).eval z.length =
      4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600 := by simp [PolyBound.const, PolyBound.eval]
    have hcube : ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval z.length =
        8 * Z3 := by rw [← hm2, ← hm3, hl2]; dsimp only [Z3]; ring
    have hr : (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
        8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
        4 * valSize (.nat (encodeProg P)) + 600) * (8 * Z3) =
        4 * (tP.k + 2) ^ 2 * (8 * Z3) + 4 * (wB.k + 2) ^ 2 * (8 * Z3) +
        8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 wB.c + 4) * (8 * Z3) +
        4 * valSize (.nat (encodeProg P)) * (8 * Z3) + 600 * (8 * Z3) := by ring
    dsimp only [simBud, s2SimBud] at ha ⊢; rw [hcc, hcube] at hm1; omega
  have hwb_le : 2 * (wB.k + 2) ^ 2 * (z.length + 12) + 16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40 ≤
      simBud.eval z.length := by
    have h1 : 2 * (wB.k + 2) ^ 2 * (z.length + 12) ≤ 2 * (wB.k + 2) ^ 2 * (16 * Z3) :=
      Nat.mul_le_mul_left _ (by omega)
    have h16 : 2 * (wB.k + 2) ^ 2 * (16 * Z3) = 4 * (wB.k + 2) ^ 2 * (8 * Z3) := by ring
    have h2 : 16 * (Nat.log2 wB.c + 4) ≤ 8 * (Nat.log2 wB.c + 4) * (8 * Z3) := by
      have h : 16 * (Nat.log2 wB.c + 4) = 8 * (Nat.log2 wB.c + 4) * 2 := by ring
      rw [h]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsim_mono : simBud.eval z.length ≤ simBud.eval N := simBud.eval_mono hzl
  have hent_mono : entBud.eval z.length ≤ entBud.eval N := entBud.eval_mono hzl
  have hpe_le : (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) +
      200 * (z.length + 1) ^ 2 + 200 ≤ totBud.eval N / 6 := by
    have h1 : (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) ≤
        2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) := by
      have h2 : 2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) =
          (N + 1) * (2 * entBud.eval N + 120 * (N + 1)) := by ring
      rw [h2]; exact Nat.mul_le_mul (by omega) (by omega)
    dsimp only [totBud, entBud, simBud] at htot_ge hsim_mono hsimB_z h1 ⊢
    omega
  have hsim_div : 6 * simBud.eval z.length + 300 ≤ totBud.eval N / 6 := by
    dsimp only [totBud, entBud, simBud] at htot_ge hsim_mono ⊢; omega
  have hdiv63 : totBud.eval N / 6 + totBud.eval N / 6 ≤ totBud.eval N / 3 := by omega
  obtain ⟨rwc, hwc⟩ := hchkW'
  obtain ⟨rpe2, hpe2⟩ := hpe'
  have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word z)
  by_cases h1 : w.length ≤ wB.eval x.length
  · simp only [h1, decide_true, Bool.true_and] at hwc ⊢
    by_cases h2 : es.reverse.all (s2PosEntryValid Vs ts ws) = true
    · rw [h2] at hpe2 ⊢; simp only [Bool.true_and]
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hpe2 hsim
      obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hwc hi
      exact ⟨_, by
        dsimp only [s2PosChkProg]
        exact evalProg_mono (g₂ := totBud.eval N / 3) (by
          dsimp only [totBud, simBud, entBud] at hwb_le hpe_le hsim_div hdiv63 ⊢
          linarith only [hwb_le, hpe_le, hsim_div, hdiv63,
            Nat.zero_le ((s2SimBud P tP wB).eval z.length)]) ho⟩
    · have h2f : es.reverse.all (s2PosEntryValid Vs ts ws) = false := Bool.eq_false_iff.mpr h2
      rw [h2f] at hpe2 ⊢; simp only [Bool.false_and]
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := s2TblSimChkProg P tP) hpe2 hfc
      obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hwc hi
      exact ⟨_, by
        dsimp only [s2PosChkProg]
        exact evalProg_mono (g₂ := totBud.eval N / 3) (by
          dsimp only [totBud, simBud, entBud] at hwb_le hpe_le hsim_div hdiv63 ⊢
          simp only [valSize]
          linarith only [hwb_le, hpe_le, hsim_div, hdiv63,
            Nat.zero_le ((s2SimBud P tP wB).eval z.length)]) ho⟩
  · simp only [h1, decide_false, Bool.false_and] at hwc ⊢
    obtain ⟨ro, ho⟩ := evalProg_ite_false_spec
      (T := .ite chkPos (s2TblSimChkProg P tP) (.constVal (.bool false))) hwc hfc
    exact ⟨_, by
      dsimp only [s2PosChkProg]
      exact evalProg_mono (g₂ := totBud.eval N / 3) (by
        dsimp only [totBud, simBud, entBud] at hwb_le hsim_div hdiv63 ⊢
        simp only [valSize]
        linarith only [hwb_le, hsim_div, hdiv63,
          Nat.zero_le ((s2SimBud P tP wB).eval z.length),
          Nat.zero_le ((s2TotBud P tP wB ts ws).eval N / 6)]) ho⟩

private theorem eval_s2NegRefuteProg {P Vs : LutzProg} {tP wB ts ws : PolyBound}
    (htotS : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (ts.eval z.length) Vs z = some b)
    (zu : Word) :
    let z := fstWord zu
    let uP := sndWord zu
    let e := fstWord uP
    let u := sndWord uP
    let es := decodeWordChain (sndWord (sndWord z))
    ∃ r, evalProg (totalOracle emptyOracle) ((s2TotBud P tP wB ts ws).eval zu.length / 3)
      (s2NegRefuteProg Vs ws) (.word zu) = some (.done (.bool (
        decide (e ∈ es) && decide (1 ≤ (fstWord e).length) && !((fstWord e).getD 0 false) &&
        decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) &&
        (runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
          (pairWord ((fstWord e).drop 1) u)).getD false)), r) := by
  dsimp only
  set z := fstWord zu
  set uP := sndWord zu
  set e := fstWord uP
  set u := sndWord uP
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  set totBud := s2TotBud P tP wB ts ws
  have hzl : z.length ≤ zu.length := fstWord_length_le zu
  have huPl : uP.length ≤ zu.length := sndWord_length_le zu
  have hel : e.length ≤ zu.length := (fstWord_length_le uP).trans huPl
  have hul : u.length ≤ zu.length := (sndWord_length_le uP).trans huPl
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have htot_ge := s2TotBud_ge P tP wB ts ws zu.length
  have hent_ge : ts.eval (s2MaxLenB.eval zu.length) + 2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) +
      8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) + 200 * (20 * (zu.length + 1)) ≤
      entBud.eval zu.length := by
    have ha := (ts.comp s2MaxLenB).le_add
      ((PolyBound.const (2 * (ws.k + 2) ^ 2 + 8 * (Nat.log2 ws.c + 4) + 200)).mul
        (PolyBound.linear 20)) zu.length
    have hc := ts.le_comp s2MaxLenB zu.length
    have hm := (PolyBound.const (2 * (ws.k + 2) ^ 2 + 8 * (Nat.log2 ws.c + 4) + 200)).eval_mul
      (PolyBound.linear 20) zu.length
    have hcc : (PolyBound.const (2 * (ws.k + 2) ^ 2 + 8 * (Nat.log2 ws.c + 4) + 200)).eval zu.length =
        2 * (ws.k + 2) ^ 2 + 8 * (Nat.log2 ws.c + 4) + 200 := by simp [PolyBound.const, PolyBound.eval]
    have hlin : (PolyBound.linear 20).eval zu.length = 20 * (zu.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hr : (2 * (ws.k + 2) ^ 2 + 8 * (Nat.log2 ws.c + 4) + 200) * (20 * (zu.length + 1)) =
        2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) + 8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) +
        200 * (20 * (zu.length + 1)) := by ring
    dsimp only [entBud, s2EntryBud]
    rw [hcc, hlin, hr] at hm
    linarith only [ha, hc, hm]
  have hgz : evalProg (totalOracle emptyOracle) (zu.length + 2) (.prim .fstWordOp) (.word zu) =
      some (.done (.word z), zu.length + 2 - (z.length + 2)) := by
    simpa [z, evalPrim, valSize] using evalProg_mono (g₂ := zu.length + 2)
      (by dsimp only [z] at hzl; simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word zu))
  have hguP : evalProg (totalOracle emptyOracle) (zu.length + 2) (.prim .sndWordOp) (.word zu) =
      some (.done (.word uP), zu.length + 2 - (uP.length + 2)) := by
    simpa [uP, evalPrim, valSize] using evalProg_mono (g₂ := zu.length + 2)
      (by dsimp only [uP] at huPl; simp [evalPrim, valSize]; omega)
      (evalProg_prim_spec (totalOracle emptyOracle) .sndWordOp (.word zu))
  obtain ⟨re, he⟩ := evalProg_unPrim_spec (op := .fstWordOp) hguP
  obtain ⟨ru, hu⟩ := evalProg_unPrim_spec (op := .sndWordOp) hguP
  simp only [evalPrim] at he hu
  obtain ⟨rz1, hz1⟩ := evalProg_unPrim_spec (op := .sndWordOp) hgz
  obtain ⟨rz2, hz2⟩ := evalProg_unPrim_spec (op := .sndWordOp) (by simpa [evalPrim] using hz1)
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg (totalOracle emptyOracle) chainW
  obtain ⟨res_r, hes_eval⟩ := evalProg_comp_spec (by simpa [chainW, evalPrim] using hz2) hunp
  obtain ⟨rin, hin⟩ := evalProg_binPrim_spec (op := .listMem) he hes_eval
  have hmem_iff : (LutzVal.word (fstWord uP) ∈ (decodeWordChain chainW).reverse.map LutzVal.word) ↔ e ∈ es := by
    simp [e, es, List.mem_reverse]
  simp only [evalPrim, hmem_iff] at hin
  set bq := fstWord e
  set q := bq.drop 1
  have hbql : bq.length ≤ zu.length := (fstWord_length_le e).trans hel
  have hql : q.length ≤ zu.length := by simp only [q, List.length_drop]; omega
  have h1c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 1) (.word zu)
  have h0c := evalProg_constVal_spec (totalOracle emptyOracle) (.nat 0) (.word zu)
  have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.word zu)
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl0 : Nat.log2 0 = 0 := by decide
  have hlogbq : Nat.log2 bq.length ≤ zu.length := (Nat.log2_le_self _).trans hbql
  have hlogu : Nat.log2 u.length ≤ zu.length := (Nat.log2_le_self _).trans hul
  have hlogq : Nat.log2 q.length ≤ zu.length := (Nat.log2_le_self _).trans hql
  have hsq_le : (chainW.length + 1) ^ 2 ≤ (zu.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq_tot : 120 * (zu.length + 1) ^ 2 ≤ 2 * (zu.length + 1) * (entBud.eval zu.length + 60 * (zu.length + 1)) := by
    nlinarith
  have htot_div : entBud.eval zu.length + 120 * (zu.length + 1) ^ 2 + 100 * (zu.length + 1) ≤
      totBud.eval zu.length / 3 := by
    dsimp only [totBud, entBud, simBud] at htot_ge hsq_tot ⊢; omega
  have hsq_lin : (zu.length + 1) ^ 2 = zu.length * zu.length + 2 * zu.length + 1 := by ring
  let getUP : LutzProg := .prim .sndWordOp
  let getEP : LutzProg := .comp getUP (.prim .fstWordOp)
  let getWitP : LutzProg := .comp getUP (.prim .sndWordOp)
  let bqP : LutzProg := .comp getEP (.prim .fstWordOp)
  let hasBitP : LutzProg := .comp (.mkPair (.constVal (.nat 1)) (.comp bqP (.prim .wordLen))) (.prim .natLe)
  let isFalseP : LutzProg :=
    .comp (.comp (.mkPair bqP (.constVal (.nat 0))) (.prim .wordGetBit)) (.prim .boolNot)
  let qP : LutzProg := .comp (.mkPair (.constVal (.nat 1)) bqP) (.prim .wordDrop)
  let okLenP : LutzProg := .comp (.mkPair (.comp getWitP (.prim .wordLen))
    (.comp (.comp qP (.prim .wordLen)) (polyEvalProg ws))) (.prim .natLe)
  let runVP : LutzProg := .comp (.comp (.mkPair qP getWitP) (.prim .pairWordOp)) Vs
  let t4 : LutzProg := .ite okLenP runVP (.constVal (.bool false))
  let t3 : LutzProg := .ite isFalseP t4 (.constVal (.bool false))
  let t2 : LutzProg := .ite hasBitP t3 (.constVal (.bool false))
  by_cases hmem : e ∈ es
  · simp only [hmem, decide_true, Bool.true_and] at hin ⊢
    obtain ⟨rbq, hbq⟩ := evalProg_unPrim_spec (op := .fstWordOp) he
    simp only [evalPrim] at hbq
    obtain ⟨rbql, hbql'⟩ := evalProg_unPrim_spec (op := .wordLen) hbq
    obtain ⟨rhb, hhb⟩ := evalProg_binPrim_spec (op := .natLe) h1c (by simpa [evalPrim] using hbql')
    by_cases h1le : 1 ≤ bq.length
    · have h1le' : 1 ≤ (fstWord (fstWord uP)).length := h1le
      have h1le_g : decide (1 ≤ (fstWord e).length) = true := decide_eq_true h1le
      simp only [evalPrim, h1le', decide_true] at hhb
      rw [h1le_g, Bool.true_and]
      obtain ⟨rbit, hbit⟩ := evalProg_binPrim_spec (op := .wordGetBit) hbq h0c
      obtain ⟨rnot, hnot⟩ := evalProg_unPrim_spec (op := .boolNot) (by simpa [evalPrim] using hbit)
      simp only [evalPrim] at hnot
      cases hbv : (fstWord (fstWord uP))[0]?.getD false with
      | true =>
        have hbv_e : (fstWord e).getD 0 false = true := by simpa [List.getD_eq_getElem?_getD, e] using hbv
        rw [hbv] at hnot; simp only [Bool.not_true] at hnot
        rw [hbv_e]; simp only [Bool.not_true, Bool.false_and]
        obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := t4) hnot hfc
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
        obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
        exact ⟨_, by
          dsimp only [s2NegRefuteProg]
          exact evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
            dsimp only [bq, e, z, uP] at hbql hlogbq hel hzl huPl hswl hchl hval_es ⊢
            dsimp only [totBud, entBud] at htot_div ⊢
            simp only [valSize, hl1, hl0] at hval_es ⊢
            linarith only [htot_div, hsq_le, hsq_lin, hval_es, hzl, huPl, hel, hbql, hlogbq, hswl, hchl,
              Nat.zero_le zu.length, Nat.zero_le (zu.length * zu.length),
              Nat.zero_le ((s2EntryBud ts ws).eval zu.length)]) hi1⟩
      | false =>
        have hbv_e : (fstWord e).getD 0 false = false := by simpa [List.getD_eq_getElem?_getD, e] using hbv
        rw [hbv] at hnot; simp only [Bool.not_false] at hnot
        rw [hbv_e]; simp only [Bool.not_false, Bool.true_and]
        obtain ⟨rq, hq⟩ := evalProg_binPrim_spec (op := .wordDrop) h1c hbq
        simp only [evalPrim] at hq
        obtain ⟨rul, hul'⟩ := evalProg_unPrim_spec (op := .wordLen) hu
        obtain ⟨rql, hql'⟩ := evalProg_unPrim_spec (op := .wordLen) hq
        simp only [evalPrim] at hql'
        have hql_eq : (List.drop 1 (fstWord e)).length ≤ zu.length := by simpa [q, bq] using hql
        obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp ws hql_eq hql'
        obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) (by simpa [evalPrim] using hul') hpw
        have hlogws := log2_polyEval_le ws q.length
        have hlogws' : Nat.log2 (ws.eval q.length) ≤ ws.k * (zu.length + 2) + Nat.log2 ws.c + 1 := by
          have := Nat.mul_le_mul_left ws.k (show q.length + 2 ≤ zu.length + 2 by omega); omega
        have hws1 : (ws.k + 2) ^ 2 * (zu.length + 12) ≤ (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hws2 : ws.k * (zu.length + 2) ≤ (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
        have hws_2 : 2 * ((ws.k + 2) ^ 2 * (20 * (zu.length + 1))) =
            2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) := by ring
        have hws_c : 2 * (8 * (Nat.log2 ws.c + 4)) ≤ 8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) := by
          have h : 2 * (8 * (Nat.log2 ws.c + 4)) = 8 * (Nat.log2 ws.c + 4) * 2 := by ring
          rw [h]; exact Nat.mul_le_mul_left _ (by omega)
        have hlogws_le : Nat.log2 (ws.eval q.length) + 1 ≤
            (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) + 8 * (Nat.log2 ws.c + 4) := by omega
        have hpwl : (pairWord q u).length ≤ s2MaxLenB.eval zu.length := by
          have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) zu.length
          have hlin : (PolyBound.linear 4).eval zu.length = 4 * (zu.length + 1) := by
            simp [PolyBound.linear, PolyBound.eval]
          have hc2 : (PolyBound.const 2).eval zu.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          simp only [pairWord_length]; dsimp only [s2MaxLenB]; omega
        by_cases hlen : u.length ≤ ws.eval q.length
        · have hlen' : (sndWord uP).length ≤ ws.eval (List.drop 1 (fstWord e)).length := hlen
          simp only [evalPrim, hlen', decide_true] at hok
          have hlen_goal : decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) = true :=
            decide_eq_true hlen
          rw [hlen_goal, Bool.true_and]
          obtain ⟨rqu, hqu⟩ := evalProg_binPrim_spec (op := .pairWordOp) hq hu
          simp only [evalPrim] at hqu
          obtain ⟨bv, hbv_run⟩ := htotS (pairWord q u)
          have hrun := hbv_run; unfold runBool runVal at hrun
          cases hev : evalProg (totalOracle emptyOracle) (ts.eval (pairWord q u).length) Vs
              (.word (pairWord q u)) with
          | none => rw [hev] at hrun; cases hrun
          | some pv =>
            rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
            cases resv with
            | need _ => cases hrun
            | done valv =>
              cases valv with
              | bool bb =>
                simp only [Option.some.injEq] at hrun; subst hrun
                obtain ⟨rv, hv⟩ := evalProg_comp_spec hqu (by simpa [q, bq, u] using hev)
                obtain ⟨ri4, hi4⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hv
                obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnot hi4
                obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
                obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
                have hts_le : ts.eval (pairWord (List.drop 1 (fstWord e)) (sndWord uP)).length ≤
                    ts.eval (s2MaxLenB.eval zu.length) := ts.eval_mono hpwl
                have hbv_eq : (runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
                    (pairWord ((fstWord e).drop 1) u)).getD false = bb := by
                  dsimp only [q, bq] at hbv_run; rw [hbv_run]; rfl
                rw [hbv_eq]
                exact ⟨_, by
                  dsimp only [s2NegRefuteProg]
                  exact evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
                    dsimp only [q, bq, e, u, uP, z, totBud, entBud] at htot_div hent_ge hlogws' hlogws_le
                    dsimp only [q, bq, e, u, uP, z, totBud, entBud] at hzl huPl hel hul hbql hql hlogbq hlogu hlogq
                    dsimp only [q, bq, e, u, uP, z, totBud, entBud] at hval_es hswl hchl ⊢
                    simp only [valSize, pairWord_length, List.length_drop, hl1, hl0]
                      at hql hlogq hlogws' hlogws_le hts_le hval_es ⊢
                    linarith only [htot_div, hent_ge, hts_le, hws1, hws2, hws_2, hws_c, hlogws',
                      hlogws_le, hval_es, hsq_le, hsq_lin, hzl, huPl, hel, hul, hbql, hql, hlogbq,
                      hlogu, hlogq, hswl, hchl, Nat.zero_le zu.length,
                      Nat.zero_le (zu.length * zu.length)]) hi1⟩
              | _ => cases hrun
        · have hlen' : ¬ (sndWord uP).length ≤ ws.eval (List.drop 1 (fstWord e)).length := hlen
          simp only [evalPrim, hlen', decide_false] at hok
          have hlen_goal : decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) = false :=
            decide_eq_false hlen
          rw [hlen_goal, Bool.false_and]
          obtain ⟨ri4, hi4⟩ := evalProg_ite_false_spec (T := runVP) hok hfc
          obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnot hi4
          obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
          obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
          exact ⟨_, by
            dsimp only [s2NegRefuteProg]
            exact evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
              dsimp only [q, bq, e, u, uP, z, totBud, entBud] at htot_div hent_ge hlogws' hlogws_le
              dsimp only [q, bq, e, u, uP, z, totBud, entBud] at hzl huPl hel hul hbql hql hlogbq hlogu hlogq
              dsimp only [q, bq, e, u, uP, z, totBud, entBud] at hval_es hswl hchl ⊢
              simp only [valSize, List.length_drop, hl1, hl0]
                at hql hlogq hlogws' hlogws_le hval_es ⊢
              linarith only [htot_div, hent_ge, hws1, hws2, hws_2, hws_c, hlogws', hlogws_le,
                hval_es, hsq_le, hsq_lin, hzl, huPl, hel, hul, hbql, hql, hlogbq, hlogu, hlogq,
                hswl, hchl, Nat.zero_le zu.length, Nat.zero_le (zu.length * zu.length),
                Nat.zero_le (ts.eval (s2MaxLenB.eval zu.length))]) hi1⟩
    · have h1le' : ¬ 1 ≤ (fstWord (fstWord uP)).length := h1le
      have h1le_g : decide (1 ≤ (fstWord e).length) = false := decide_eq_false h1le
      simp only [evalPrim, h1le', decide_false] at hhb
      rw [h1le_g, Bool.false_and, Bool.false_and, Bool.false_and]
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := t3) hhb hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
      exact ⟨_, by
        dsimp only [s2NegRefuteProg]
        exact evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
          dsimp only [bq, e, uP, z, totBud, entBud] at htot_div hzl huPl hel hbql hlogbq hval_es hswl hchl ⊢
          simp only [valSize, hl1] at hval_es ⊢
          linarith only [htot_div, hsq_le, hsq_lin, hval_es, hzl, huPl, hel, hbql, hlogbq, hswl, hchl,
            Nat.zero_le zu.length, Nat.zero_le (zu.length * zu.length),
            Nat.zero_le ((s2EntryBud ts ws).eval zu.length)]) hi1⟩
  · simp only [hmem, decide_false, Bool.false_and] at hin ⊢
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := t2) hin hfc
    exact ⟨_, by
      dsimp only [s2NegRefuteProg]
      exact evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
        dsimp only [e, uP, z, totBud, entBud] at htot_div hzl huPl hel hval_es hswl hchl ⊢
        simp only [valSize] at hval_es ⊢
        linarith only [htot_div, hsq_le, hsq_lin, hval_es, hzl, huPl, hel, hswl, hchl,
          Nat.zero_le zu.length, Nat.zero_le (zu.length * zu.length),
          Nat.zero_le ((s2EntryBud ts ws).eval zu.length)]) hi1⟩

/-- Exact characterization `Σ_2^P = NP^{SAT}` for unrelativized languages. -/
theorem inSigmaP_two_emptyOracle_iff_inNP_satOracle (L : Lang) :
    InSigmaP emptyOracle 2 L ↔ InNP satOracle L := by
  constructor
  · rintro ⟨B, wB, hB, hspec⟩
    have hB_np : InNP emptyOracle (fun z => !B z) := (inSigmaP_one_iff emptyOracle _).mp hB
    have hB_psat : InP satOracle (fun z => !B z) := inNP_reduces_to_satOracle hB_np
    have hB_sat : InP satOracle B := by
      have h := inP_compl hB_psat
      simpa [Bool.not_not] using h
    exact (inSigmaP_one_iff satOracle L).mp ⟨B, wB, (inPiP_zero_iff satOracle B).mpr hB_sat, hspec⟩
  · intro hL
    rcases hL with ⟨P, tP, wB, hPtot, hLspec⟩
    rcases inNP_emptyOracle_exists_oracleFree satOracle_inNP with
      ⟨Vs, ts, ws, hfreeS, htotS, hspecS⟩
    let B_wit : Lang := fun z =>
      let x := fstWord z
      let w := fstWord (sndWord z)
      let es := decodeWordChain (sndWord (sndWord z))
      let tbl := (es.reverse.map s2EntryPair).reverse
      decide (w.length ≤ wB.eval x.length) &&
      es.reverse.all (s2PosEntryValid Vs ts ws) &&
      s2TblSimAccepts P tP x w tbl &&
      es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1))
    have hB_comp_np : InNP emptyOracle (fun z => !B_wit z) := by
      let V_ref : LutzProg :=
        .ite (.comp (.prim .fstWordOp) (s2PosChkProg P Vs tP wB ws))
          (s2NegRefuteProg Vs ws) (.constVal (.bool true))
      set totBud : PolyBound := s2TotBud P tP wB ts ws
      set wRef : PolyBound := ((PolyBound.linear 4).add ws).add (PolyBound.const 4)
      have hV_spec : ∀ zu : Word, ∃ b : Bool,
          runBool emptyOracle (totBud.eval zu.length) V_ref zu = some b ∧
          (b = true ↔
            let z := fstWord zu; let uP := sndWord zu; let e := fstWord uP; let u := sndWord uP
            let x := fstWord z; let w := fstWord (sndWord z)
            let es := decodeWordChain (sndWord (sndWord z))
            let tbl := (es.reverse.map s2EntryPair).reverse
            ¬ (w.length ≤ wB.eval x.length ∧
               es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
               s2TblSimAccepts P tP x w tbl = true) ∨
            (e ∈ es ∧ 1 ≤ (fstWord e).length ∧ (fstWord e).getD 0 false = false ∧
             u.length ≤ ws.eval ((fstWord e).drop 1).length ∧
             runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
               (pairWord ((fstWord e).drop 1) u) = some true)) := by
        intro zu
        set z := fstWord zu
        set uP := sndWord zu
        set e := fstWord uP
        set u := sndWord uP
        set x := fstWord z
        set w := fstWord (sndWord z)
        set es := decodeWordChain (sndWord (sndWord z))
        set tbl := (es.reverse.map s2EntryPair).reverse
        have hzl : z.length ≤ zu.length := fstWord_length_le zu
        have hgz : evalProg (totalOracle emptyOracle) (zu.length + 2) (.prim .fstWordOp) (.word zu) =
            some (.done (.word z), zu.length + 2 - (z.length + 2)) := by
          simpa [z, evalPrim, valSize] using evalProg_mono (g₂ := zu.length + 2)
            (by dsimp only [z] at hzl; simp [evalPrim, valSize]; omega)
            (evalProg_prim_spec (totalOracle emptyOracle) .fstWordOp (.word zu))
        obtain ⟨rpc, hpc⟩ := eval_s2PosChkProg (P := P) (tP := tP) (wB := wB) htotS z hzl
        obtain ⟨rchk, hchk⟩ := evalProg_comp_spec hgz hpc
        have htot_big : zu.length + 20 ≤ totBud.eval zu.length / 4 := by
          have := s2TotBud_ge P tP wB ts ws zu.length
          dsimp only [totBud]; omega
        cases hpval : (decide (w.length ≤ wB.eval x.length) &&
            es.reverse.all (s2PosEntryValid Vs ts ws) && s2TblSimAccepts P tP x w tbl) with
        | false =>
          rw [hpval] at hchk
          have htc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool true) (.word zu)
          obtain ⟨rf, hf⟩ := evalProg_ite_false_spec (T := s2NegRefuteProg Vs ws) hchk htc
          have hf' := evalProg_mono (g₂ := totBud.eval zu.length) (by
            dsimp only [totBud] at htot_big ⊢; simp only [valSize]; omega) hf
          refine ⟨true, by unfold runBool runVal; dsimp only [V_ref]; rw [hf'], ?_⟩
          constructor
          · intro _; left; intro ⟨h1, h2, h3⟩
            dsimp only [x, w, es, tbl] at hpval
            rw [decide_eq_true h1, h2, h3] at hpval; cases hpval
          · intro _; rfl
        | true =>
          rw [hpval] at hchk
          obtain ⟨rnr, hnr⟩ := eval_s2NegRefuteProg (P := P) (tP := tP) (wB := wB) (ws := ws) htotS zu
          obtain ⟨rf, hf⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hchk hnr
          have hf' := evalProg_mono (g₂ := totBud.eval zu.length) (by
            dsimp only [totBud] at htot_big ⊢; omega) hf
          set bout := decide (e ∈ es) && decide (1 ≤ (fstWord e).length) && !((fstWord e).getD 0 false) &&
            decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) &&
            (runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
              (pairWord ((fstWord e).drop 1) u)).getD false
          refine ⟨bout, by unfold runBool runVal; dsimp only [V_ref]; rw [hf'], ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpval
          have hneg_false : ¬ ¬ (w.length ≤ wB.eval x.length ∧
              es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
              s2TblSimAccepts P tP x w tbl = true) := fun hn => hn ⟨hpval.1.1, hpval.1.2, hpval.2⟩
          dsimp only [x, w, es, tbl] at hneg_false
          simp only [hneg_false, false_or, bout, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
            refine ⟨h1, h2, h3, h4, ?_⟩
            obtain ⟨bv, hbv⟩ := htotS (pairWord ((fstWord e).drop 1) u)
            rw [hbv, Option.getD_some] at h5; rw [hbv, h5]
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by rw [h5, Option.getD_some]⟩
      refine ⟨V_ref, totBud, wRef, fun zu => ⟨(hV_spec zu).choose, (hV_spec zu).choose_spec.1⟩, fun z => ?_⟩
      set x := fstWord z
      set w := fstWord (sndWord z)
      set es := decodeWordChain (sndWord (sndWord z))
      set tbl := (es.reverse.map s2EntryPair).reverse
      constructor
      · intro hnb
        simp only [B_wit, Bool.not_eq_true', Bool.and_eq_false_iff] at hnb
        by_cases hp : w.length ≤ wB.eval x.length ∧ es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
            s2TblSimAccepts P tP x w tbl = true
        · have hall_f : es.reverse.all
              (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = false := by
            rcases hnb with ((h1 | h2) | h3) | h4
            · exact absurd (decide_eq_true hp.1) (by dsimp only [x, w]; rw [h1]; decide)
            · exact absurd hp.2.1 (by dsimp only [es]; rw [h2]; decide)
            · exact absurd hp.2.2 (by dsimp only [x, w, tbl, es]; rw [h3]; decide)
            · exact h4
          have hex : ∃ e ∈ es.reverse, ((fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = false := by
            by_contra hnone
            have : es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = true :=
              List.all_eq_true.mpr fun e he => by
                by_contra hf; exact hnone ⟨e, he, Bool.eq_false_iff.mpr hf⟩
            rw [this] at hall_f; cases hall_f
          rcases hex with ⟨e, he_rev, hbad⟩
          have he_mem : e ∈ es := List.mem_reverse.mp he_rev
          have hpos_e : s2PosEntryValid Vs ts ws e = true := List.all_eq_true.mp hp.2.1 e he_rev
          have h1le : 1 ≤ (fstWord e).length := by
            simp only [s2PosEntryValid] at hpos_e
            by_cases h1 : 1 ≤ (fstWord e).length
            · exact h1
            · simp only [h1, ↓reduceIte] at hpos_e; cases hpos_e
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
          rcases hbad with ⟨hbf, hsat_t⟩
          obtain ⟨u, hul, hu_run⟩ := (hspecS ((fstWord e).drop 1)).mp hsat_t
          have hes_len := decodeWordChain_len_bounds (sndWord (sndWord z))
          have hel : e.length ≤ z.length :=
            (hes_len.2 e he_mem).trans ((sndWord_length_le _).trans (sndWord_length_le z))
          have hql : ((fstWord e).drop 1).length ≤ z.length := by
            have := fstWord_length_le e; simp only [List.length_drop]; omega
          have hul_z : u.length ≤ ws.eval z.length := hul.trans (ws.eval_mono hql)
          have hpw_le : (pairWord e u).length ≤ wRef.eval z.length := by
            have ha1 := ((PolyBound.linear 4).add ws).le_add (PolyBound.const 4) z.length
            have ha2 := (PolyBound.linear 4).le_add ws z.length
            have hl4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by
              simp [PolyBound.linear, PolyBound.eval]
            simp only [pairWord_length]; dsimp only [wRef]; omega
          refine ⟨pairWord e u, hpw_le, ?_⟩
          obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z (pairWord e u))
          simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
          have hbt : b = true := hbiff.mpr (Or.inr ⟨he_mem, h1le, hbf, hul, hu_run⟩)
          rw [hbrun, hbt]
        · refine ⟨[], Nat.zero_le _, ?_⟩
          obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z [])
          simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
          have hbt : b = true := hbiff.mpr (Or.inl hp)
          rw [hbrun, hbt]
      · rintro ⟨U, _, hacc⟩
        obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z U)
        rw [hbrun, Option.some.injEq] at hacc
        simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
        have hdisj := hbiff.mp hacc
        simp only [B_wit, Bool.not_eq_true', Bool.and_eq_false_iff]
        rcases hdisj with hnp | ⟨he_mem, _, hbf, hul, hu_run⟩
        · by_cases h1 : w.length ≤ wB.eval x.length
          · by_cases h2 : es.reverse.all (s2PosEntryValid Vs ts ws) = true
            · by_cases h3 : s2TblSimAccepts P tP x w tbl = true
              · exact absurd ⟨h1, h2, h3⟩ hnp
              · left; right; exact Bool.eq_false_iff.mpr h3
            · left; left; right; exact Bool.eq_false_iff.mpr h2
          · left; left; left; exact decide_eq_false h1
        · right
          have hsat : satOracle ((fstWord (fstWord U)).drop 1) = true := (hspecS _).mpr ⟨sndWord U, hul, hu_run⟩
          by_contra hne
          have ht : es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = true :=
            Bool.eq_true_of_not_eq_false hne
          have hmem_e := List.all_eq_true.mp ht (fstWord U) (List.mem_reverse.mpr he_mem)
          simp only [hbf, hsat, Bool.false_or, Bool.not_true] at hmem_e; cases hmem_e
    -- Witness length bound `wAll` for `B_wit`:
    set lenXW : PolyBound := (PolyBound.linear 2).add wB
    set qMax : PolyBound := (lenXW.add (tP.comp lenXW)).add (PolyBound.const 4)
    set entryMax : PolyBound := ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).add (ws.comp qMax)
    set chainMax : PolyBound := (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).mul (tP.comp lenXW)
    set wAll : PolyBound := (((PolyBound.const 2).mul wB).add chainMax).add (PolyBound.const 2)
    refine ⟨B_wit, wAll, (inSigmaP_one_iff emptyOracle _).mpr hB_comp_np, fun x => ?_⟩
    rw [hLspec x]
    constructor
    · rintro ⟨w, hwl, hbw⟩
      have hrun := hbw; unfold runBool runVal at hrun
      cases he : evalProg (totalOracle satOracle) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => rw [he] at hrun; cases hrun
      | some p =>
        rcases p with ⟨res, r⟩; rw [he] at hrun
        cases res with
        | need _ => cases hrun
        | done val =>
          cases val with
          | bool b =>
            simp only [Option.some.injEq] at hrun; subst hrun
            set qs := queriesProg (totalOracle satOracle) (tP.eval (pairWord x w).length) P (.word (pairWord x w))
            have hq_len : qs.length ≤ tP.eval (pairWord x w).length := queriesProg_length_le _ _ _ _
            have hq_mem : ∀ q ∈ qs, q.length < valSize (.word (pairWord x w)) + tP.eval (pairWord x w).length :=
              fun _ hq => queriesProg_mem_length_lt _ _ _ _ hq
            have hex_ent : ∀ q : Word, ∃ wit : Word,
                s2PosEntryValid Vs ts ws (pairWord (satOracle q :: q) wit) = true ∧ wit.length ≤ ws.eval q.length := by
              intro q
              cases hs : satOracle q with
              | false =>
                refine ⟨[], ?_, Nat.zero_le _⟩
                simp [s2PosEntryValid]
              | true =>
                obtain ⟨wit, hw, hv⟩ := (hspecS q).mp hs
                refine ⟨wit, ?_, hw⟩
                simp only [s2PosEntryValid, fstWord_pairWord, sndWord_pairWord, List.length_cons,
                  Nat.le_add_left, ↓reduceIte, List.getD_cons_zero, List.drop_succ_cons,
                  List.drop_zero, hw, decide_true, Bool.true_and, hv, Option.getD_some]
            let mkEnt (q : Word) : Word := pairWord (satOracle q :: q) (hex_ent q).choose
            let es : List Word := qs.map mkEnt
            let W : Word := pairWord w (encodeWordChain es)
            have hlen_xw : (pairWord x w).length ≤ lenXW.eval x.length := by
              have ha := (PolyBound.linear 2).le_add wB x.length
              have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
                simp [PolyBound.linear, PolyBound.eval]
              simp only [pairWord_length]; dsimp only [lenXW]; omega
            have htp_le : tP.eval (pairWord x w).length ≤ (tP.comp lenXW).eval x.length :=
              (tP.eval_mono hlen_xw).trans (tP.le_comp lenXW x.length)
            have hent_le : ∀ e ∈ es, e.length ≤ entryMax.eval x.length := by
              intro e hem; rcases List.mem_map.mp hem with ⟨q, hq, rfl⟩
              have hql : q.length ≤ qMax.eval x.length := by
                have hlt := hq_mem q hq; simp only [valSize] at hlt
                have ha1 := (lenXW.add (tP.comp lenXW)).le_add (PolyBound.const 4) x.length
                have ha2 := lenXW.le_add (tP.comp lenXW) x.length
                have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
                dsimp only [qMax]; omega
              have hws_le : (hex_ent q).choose.length ≤ (ws.comp qMax).eval x.length :=
                ((hex_ent q).choose_spec.2).trans ((ws.eval_mono hql).trans (ws.le_comp qMax x.length))
              have ha1 := ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).le_add (ws.comp qMax) x.length
              have ha2 := qMax.le_add (PolyBound.const 2) x.length
              have hm := (PolyBound.const 2).eval_mul (qMax.add (PolyBound.const 2)) x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              simp only [mkEnt, pairWord_length, List.length_cons]
              dsimp only [entryMax] at ha1 ⊢; rw [hc2] at hm; omega
            have hch_le : (encodeWordChain es).length ≤ chainMax.eval x.length := by
              have h1 := encodeWordChain_length_le (entryMax.eval x.length) es hent_le
              have h2 : es.length ≤ (tP.comp lenXW).eval x.length := by simp only [es, List.length_map]; omega
              have h3 := (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval_mul
                (tP.comp lenXW) x.length
              have ha := ((PolyBound.const 2).mul entryMax).le_add (PolyBound.const 2) x.length
              have hm := (PolyBound.const 2).eval_mul entryMax x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              have h4 : 2 * entryMax.eval x.length + 1 ≤
                  (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval x.length := by
                rw [hc2] at hm; omega
              dsimp only [chainMax]; rw [← h3]; exact h1.trans (Nat.mul_le_mul h4 h2)
            have hW_le : W.length ≤ wAll.eval x.length := by
              have ha1 := (((PolyBound.const 2).mul wB).add chainMax).le_add (PolyBound.const 2) x.length
              have ha2 := ((PolyBound.const 2).mul wB).le_add chainMax x.length
              have hm := (PolyBound.const 2).eval_mul wB x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              simp only [W, pairWord_length]; dsimp only [wAll] at ha1 ⊢; rw [hc2] at hm; omega
            refine ⟨W, hW_le, ?_⟩
            simp only [B_wit, fstWord_pairWord, sndWord_pairWord, W, decodeWordChain_encodeWordChain,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            refine ⟨⟨⟨hwl, ?_⟩, ?_⟩, ?_⟩
            · intro e hem; rcases List.mem_map.mp (List.mem_reverse.mp hem) with ⟨q, _, rfl⟩
              exact (hex_ent q).choose_spec.1
            · have hcov : ∀ q ∈ qs, lookupTable ((es.reverse.map s2EntryPair).reverse) q = some (satOracle q) := by
                intro q hq
                have hmem_t : .pair (.word q) (.bool (satOracle q)) ∈ (es.reverse.map s2EntryPair).reverse := by
                  rw [List.mem_reverse]
                  refine List.mem_map.mpr ⟨mkEnt q, List.mem_reverse.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
                  simp [s2EntryPair, mkEnt]
                refine lookupTable_of_mem_cons hmem_t fun q' b' hm hqq => ?_
                rw [List.mem_reverse] at hm
                rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
                rcases List.mem_map.mp (List.mem_reverse.mp he_rev) with ⟨q0, _, rfl⟩
                simp only [s2EntryPair, mkEnt, fstWord_pairWord, List.drop_succ_cons, List.drop_zero,
                  List.getD_cons_zero, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩; subst hqq; rfl
              simp only [s2TblSimAccepts, evalProg_table_complete hcov, he, decide_true]
            · intro e hem; rcases List.mem_map.mp (List.mem_reverse.mp hem) with ⟨q, _, rfl⟩
              simp [mkEnt]
          | _ => cases hrun
    · rintro ⟨W, _, hbw⟩
      simp only [B_wit, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hbw
      rcases hbw with ⟨⟨⟨hwl, hpos⟩, hsim⟩, hneg⟩
      set w := fstWord W
      set es := decodeWordChain (sndWord W)
      set tbl := (es.reverse.map s2EntryPair).reverse
      have hsound : ∀ q b, lookupTable tbl q = some b → satOracle q = b := by
        intro q b hlk
        have hm := lookupTable_mem_of_some hlk
        rw [List.mem_reverse] at hm
        rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
        have hp := hpos e he_rev
        have hn := hneg e he_rev
        simp only [s2EntryPair, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
        rcases heq with ⟨hq_eq, hb_eq⟩
        cases hbit : (fstWord e).getD 0 false with
        | true =>
          simp only [s2PosEntryValid, hbit] at hp
          by_cases h1le : 1 ≤ (fstWord e).length
          · simp only [h1le, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
            obtain ⟨hw1, hv1⟩ := hp
            rw [hq_eq] at hw1 hv1
            obtain ⟨bs, hbs⟩ := htotS (pairWord q (sndWord e))
            rw [hbs, Option.getD_some] at hv1
            have hs : satOracle q = true := (hspecS q).mpr ⟨sndWord e, hw1, by rw [hbs, hv1]⟩
            rw [← hb_eq, hbit, hs]
          · simp only [h1le, ↓reduceIte] at hp; cases hp
        | false =>
          rw [hbit, Bool.false_or, Bool.not_eq_true', hq_eq] at hn
          rw [← hb_eq, hbit, hn]
      simp only [s2TblSimAccepts, decide_eq_true_eq] at hsim
      cases ht : evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => rw [ht] at hsim; cases hsim
      | some p =>
        rcases p with ⟨res, r⟩; rw [ht] at hsim
        cases res with
        | need _ => cases hsim
        | done val =>
          simp only [LutzVal.pair.injEq, true_and] at hsim; subst hsim
          have hA := evalProg_table_sound hsound ht
          exact ⟨w, hwl, by unfold runBool runVal; rw [hA]⟩

/-- `Low(Δ_2^P) ⊆ Low(Σ_2^P)`: if `Δ_2^{P, A} = Δ_2^P` then `Σ_2^{P, A} = Σ_2^P`. -/
theorem lowDelta2P_subset_lowSigma2P {A : Oracle} (h : LowDelta2P A) : LowSigmaP 2 A := by
  intro L
  constructor
  · rintro ⟨B, wB, hB, hspec⟩
    have hB_conp : InCoNP A B := (inSigmaP_one_iff A _).mp hB
    have hB_d2A : InDelta2P A B := inCoNP_subset_inDelta2P hB_conp
    have hB_d2 : InDelta2P emptyOracle B := (h B).mp hB_d2A
    have hB_psat : InP satOracle B := (inDelta2P_emptyOracle_iff_inP_satOracle B).mp hB_d2
    have hL_npsat : InNP satOracle L :=
      (inSigmaP_one_iff satOracle L).mp ⟨B, wB, (inPiP_zero_iff satOracle B).mpr hB_psat, hspec⟩
    exact (inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mpr hL_npsat
  · exact inSigmaP_emptyOracle_subset A 2

/-- `Low(Δ_2^P) ⊆ EL_2^Δ`: if `Δ_2^{P, A} = Δ_2^P` then `Δ_2^{P, A} ⊆ P^{A ⊕ SAT}`. -/
theorem lowDelta2P_subset_el2Delta {A : Oracle} (h : LowDelta2P A) : InEL2Delta A := by
  intro L hL
  have h1 : InP satOracle L := (inDelta2P_emptyOracle_iff_inP_satOracle L).mp ((h L).mp hL)
  exact inP_joinOracle_right h1

/-- `EL_2^Δ ⊆ EL_2`: delta-level extended lowness implies `Σ_2^{P, A} ⊆ NP^{A ⊕ SAT}`. -/
theorem el2Delta_subset_el2 {A : Oracle} (h : InEL2Delta A) : InEL 2 A := by
  intro L hL
  rcases hL with ⟨B, wB, hB, hspec⟩
  have hB_d2 : InDelta2P A B := inCoNP_subset_inDelta2P ((inSigmaP_one_iff A _).mp hB)
  have hB_p : InP (joinOracle A satOracle) B := h B hB_d2
  exact ⟨B, wB, (inPiP_zero_iff (joinOracle A satOracle) B).mpr hB_p, hspec⟩

/-- Complete Lutz (1997) lowness and extended-lowness inclusion chain:
`NP ∩ co-NP = Low(NP) ⊆ Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`. -/
theorem lutz97_low_chain (A : Oracle) :
    (LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A) ∧
    (LowNP A → LowDelta2P A) ∧
    (LowDelta2P A → LowSigmaP 2 A ∧ InEL2Delta A) ∧
    (InEL2Delta A → InEL 2 A) ∧
    (InEL 2 A → InEL 3 A) :=
  ⟨inNP_inter_inCoNP_iff_lowNP A,
   lowNP_subset_lowDelta2P,
   fun h => ⟨lowDelta2P_subset_lowSigma2P h, lowDelta2P_subset_el2Delta h⟩,
   el2Delta_subset_el2,
   inEL_mono (by decide)⟩

/-- Exact intersection law `EL_2 ∩ NP = L_2` (Balcázar–Book–Schöning 1986 / Lutz 1997). -/
theorem inEL2_inter_inNP_iff_L2 (A : Oracle) :
    (InEL 2 A ∧ InNP emptyOracle A) ↔ InLowHier 2 A := by
  constructor
  · rintro ⟨hEL, hNP⟩
    refine ⟨hNP, fun L => ⟨fun hL => ?_, inSigmaP_emptyOracle_subset A 2⟩⟩
    have h1 : InNP (joinOracle A satOracle) L := (inSigmaP_one_iff _ L).mp (hEL L hL)
    have hA_psat : InP satOracle A := inNP_reduces_to_satOracle hNP
    have hjoin_psat : InP satOracle (joinOracle A satOracle) := by
      -- Dispatch on first bit: `false :: w ↦ A w`, `true :: w ↦ satOracle w`.
      rcases hA_psat with ⟨PA, tA, hPA⟩
      let Q : LutzProg :=
        .ite (.comp (.mkPair (.constVal (.nat 1)) (.prim .wordLen)) (.prim .natLe))
          (.ite (.comp (.mkPair .id (.constVal (.nat 0))) (.prim .wordGetBit))
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query)
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA))
          (.constVal (.bool false))
      refine ⟨Q, tA.add (PolyBound.linear 20), fun x => ?_⟩
      have hl1 : Nat.log2 1 = 0 := by decide
      have hl0 : Nat.log2 0 = 0 := by decide
      cases x with
      | nil =>
        have h1c := evalProg_constVal_spec (totalOracle satOracle) (.nat 1) (.word [])
        have hwl := evalProg_prim_spec (totalOracle satOracle) .wordLen (.word [])
        obtain ⟨rle, hle⟩ := evalProg_binPrim_spec (op := .natLe) h1c (by simpa [evalPrim] using hwl)
        simp only [evalPrim] at hle
        have hfc := evalProg_constVal_spec (totalOracle satOracle) (.bool false) (.word [])
        obtain ⟨rf, hf⟩ := evalProg_ite_false_spec
          (T := .ite (.comp (.mkPair .id (.constVal (.nat 0))) (.prim .wordGetBit))
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query)
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA)) hle hfc
        have hadd := tA.le_add (PolyBound.linear 20) 0
        have hlin : (PolyBound.linear 20).eval 0 = 20 := by simp [PolyBound.linear, PolyBound.eval]
        have hf' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval 0) (by
          simp only [valSize, hl1] at hadd hlin ⊢; omega) hf
        unfold runBool runVal; dsimp only [Q, List.length_nil]; rw [hf']; rfl
      | cons b rest =>
        have h1c := evalProg_constVal_spec (totalOracle satOracle) (.nat 1) (.word (b :: rest))
        have h0c := evalProg_constVal_spec (totalOracle satOracle) (.nat 0) (.word (b :: rest))
        have hid := evalProg_id_spec (totalOracle satOracle) (.word (b :: rest))
        have hwl := evalProg_prim_spec (totalOracle satOracle) .wordLen (.word (b :: rest))
        obtain ⟨rle, hle⟩ := evalProg_binPrim_spec (op := .natLe) h1c (by simpa [evalPrim] using hwl)
        simp only [evalPrim, Nat.le_add_left, decide_true] at hle
        have hlogx : Nat.log2 (rest.length + 1) ≤ rest.length + 1 := Nat.log2_le_self _
        have hadd := tA.le_add (PolyBound.linear 20) (rest.length + 1)
        have hlin : (PolyBound.linear 20).eval (rest.length + 1) = 20 * (rest.length + 2) := by
          simp [PolyBound.linear, PolyBound.eval]
        obtain ⟨rb, hb⟩ := evalProg_binPrim_spec (op := .wordGetBit) hid h0c
        obtain ⟨rd, hd⟩ := evalProg_binPrim_spec (op := .wordDrop) h1c hid
        simp only [evalPrim, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] at hb hd
        cases b with
        | true =>
          have hq := evalProg_query_spec satOracle rest
          obtain ⟨rq, hq'⟩ := evalProg_comp_spec hd hq
          obtain ⟨ri, hi⟩ := evalProg_ite_true_spec
            (F := .comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA) hb hq'
          obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hle hi
          have ho' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval (rest.length + 1)) (by
            simp only [valSize, hl1, hl0, List.length_cons] at hadd hlin hlogx ⊢; omega) ho
          unfold runBool runVal; dsimp only [Q, List.length_cons]; rw [ho']; rfl
        | false =>
          have hpa := hPA rest; unfold runBool runVal at hpa
          cases he : evalProg (totalOracle satOracle) (tA.eval rest.length) PA (.word rest) with
          | none => rw [he] at hpa; cases hpa
          | some p =>
            rcases p with ⟨res, r⟩; rw [he] at hpa
            cases res with
            | need _ => cases hpa
            | done val =>
              cases val with
              | bool bb =>
                simp only [Option.some.injEq] at hpa; subst hpa
                obtain ⟨rp, hp⟩ := evalProg_comp_spec hd he
                obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
                  (T := .comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query) hb hp
                obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hle hi
                have htm : tA.eval rest.length ≤ tA.eval (rest.length + 1) := tA.eval_mono (Nat.le_succ _)
                have ho' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval (rest.length + 1)) (by
                  simp only [valSize, hl1, hl0, List.length_cons] at hadd hlin hlogx ⊢; omega) ho
                unfold runBool runVal; dsimp only [Q, List.length_cons]; rw [ho']; rfl
              | _ => cases hpa
    have h2 : InNP satOracle L := inNP_of_inP_subset (fun _ => inP_of_inP_oracle hjoin_psat) h1
    exact (inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mpr h2
  · rintro ⟨hNP, hLow2⟩
    refine ⟨fun L hL => ?_, hNP⟩
    have hL2 : InSigmaP emptyOracle 2 L := (hLow2 L).mp hL
    have hLs : InSigmaP satOracle 1 L :=
      (inSigmaP_one_iff satOracle L).mpr ((inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mp hL2)
    exact inSigmaP_joinOracle_right A satOracle 1 hLs

/-!
## 4. Census Sparseness, `TALLY ⊆ EL_2`, `SPARSE ∩ NP ⊆ L_2`, and `SPARSE ⊆ P/poly ⊆ EL_3`

We establish the unconditional extended-lowness inclusions for sparse, tally, and
polynomial-advice languages:
- `tally_subset_censusSparse` (`TALLY ⊆ CensusSparse`),
- `sparse_inter_inNP_subset_censusSparse` (`SPARSE ∩ NP ⊆ CensusSparse`),
- `lutz97_census_sparse_subset_el2` (`CensusSparse ⊆ EL_2`),
- `lutz97_tally_subset_el2` (`TALLY ⊆ EL_2`),
- `lutz97_sparse_inter_inNP_subset_L2` (`SPARSE ∩ NP ⊆ L_2`),
- `lutz97_sparse_subset_ppoly` (`SPARSE ⊆ P/poly`),
- `lutz97_ppoly_subset_el3` (`P/poly ⊆ EL_3`),
- `lutz97_sparse_subset_el3` (`SPARSE ⊆ EL_3`).
-/

/-- Cumulative list of all binary words of length at most `m`. -/
def allWordsUpTo (m : ℕ) : List Word :=
  (List.range (m + 1)).flatMap wordsOfLen

/-- Membership characterization for `allWordsUpTo`. -/
theorem mem_allWordsUpTo_iff (m : ℕ) (w : Word) :
    w ∈ allWordsUpTo m ↔ w.length ≤ m := by
  simp only [allWordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨k, hk, hlen⟩; omega
  · intro hle; exact ⟨w.length, by omega, rfl⟩

/-- `allWordsUpTo m` contains no duplicate words. -/
theorem allWordsUpTo_nodup : ∀ m : ℕ, (allWordsUpTo m).Nodup := by
  intro m
  simp only [allWordsUpTo]
  induction m with
  | zero => simp [wordsOfLen_nodup]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨ih, wordsOfLen_nodup (m + 1), fun a ha b hb hab => ?_⟩
    subst hab
    have h1 : a.length ≤ m := (mem_allWordsUpTo_iff m a).mp ha
    have h2 : a.length = m + 1 := (mem_wordsOfLen_iff (m + 1) a).mp hb
    omega

private theorem census_foldl_shift (A : Lang) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) init =
      init + xs.foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + ((wordsOfLen x).filter A).length), ih ((wordsOfLen x).filter A).length]
    omega

private theorem census_zero (A : Lang) : census A 0 = ((wordsOfLen 0).filter A).length := by
  simp [census]

private theorem census_succ (A : Lang) (m : ℕ) :
    census A (m + 1) = census A m + ((wordsOfLen (m + 1)).filter A).length := by
  simp only [census, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Filtering `allWordsUpTo m` by `A` has cardinality exactly `census A m`. -/
theorem length_filter_allWordsUpTo (A : Lang) :
    ∀ m : ℕ, ((allWordsUpTo m).filter A).length = census A m := by
  intro m
  induction m with
  | zero => simp [allWordsUpTo, census]
  | succ m ih =>
    rw [allWordsUpTo, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.filter_append, List.length_append]
    change ((allWordsUpTo m).filter A).length + ((wordsOfLen (m + 1)).filter A).length = _
    rw [ih, census_succ]

/-- Cumulative census of a sparse language with density bound `p` is bounded by `(m + 1) * p(m)`. -/
theorem census_le_of_sparse {A : Lang} {p : PolyBound}
    (hp : ∀ n : ℕ, ((wordsOfLen n).filter A).length ≤ p.eval n) :
    ∀ m : ℕ, census A m ≤ (m + 1) * p.eval m := by
  intro m
  induction m with
  | zero => simp [census_zero]; exact hp 0
  | succ m ih =>
    rw [census_succ]
    have hm1 : p.eval m ≤ p.eval (m + 1) := p.eval_mono (Nat.le_succ m)
    have hmul : (m + 1) * p.eval m ≤ (m + 1) * p.eval (m + 1) := Nat.mul_le_mul_left _ hm1
    have hcur := hp (m + 1)
    have hring : (m + 1 + 1) * p.eval (m + 1) = (m + 1) * p.eval (m + 1) + p.eval (m + 1) := by ring
    omega

/-- Any duplicate-free list `S` of `census A m` strings in `A ∩ {0,1}^{≤ m}` captures `A`
exactly on all strings of length at most `m`. -/
theorem census_eq_of_nodup_subset {A : Lang} {m : ℕ} {S : List Word}
    (hnd : S.Nodup) (hsub : ∀ s ∈ S, s.length ≤ m ∧ A s = true) (hlen : S.length = census A m) :
    ∀ q : Word, q.length ≤ m → (A q = true ↔ q ∈ S) := by
  intro q hql
  constructor
  · intro hAq
    by_contra hnot
    have hnd' : (q :: S).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hsub' : ∀ s ∈ q :: S, s ∈ (allWordsUpTo m).filter A := by
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m s).mpr hql, hAq⟩
      · exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m s).mpr (hsub s hs).1, (hsub s hs).2⟩
    have hle := nodup_length_le_of_subset hnd' hsub'
    rw [List.length_cons, length_filter_allWordsUpTo] at hle
    omega
  · intro hmem; exact (hsub q hmem).2

private theorem tally_filter_wordsOfLen_le {A : Lang} (hT : IsTally A) (k : ℕ) :
    ((wordsOfLen k).filter A).length = if A (List.replicate k true) then 1 else 0 := by
  have hnd : ((wordsOfLen k).filter A).Nodup := (wordsOfLen_nodup k).filter A
  cases hA : A (List.replicate k true) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnil : (wordsOfLen k).filter A = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw hAw
      have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hw
      have hrep := hT w hAw
      rw [hlen] at hrep; rw [hrep, hA] at hAw; cases hAw
    simp [hnil]
  | true =>
    simp only [↓reduceIte]
    have hsub1 : ∀ w ∈ (wordsOfLen k).filter A, w ∈ [List.replicate k true] := by
      intro w hw
      have ⟨hwm, hAw⟩ := List.mem_filter.mp hw
      have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hwm
      have hrep := hT w hAw
      rw [hlen] at hrep; simp [hrep]
    have hle1 : ((wordsOfLen k).filter A).length ≤ 1 := by
      simpa using nodup_length_le_of_subset hnd hsub1
    have hmem : List.replicate k true ∈ (wordsOfLen k).filter A :=
      List.mem_filter.mpr ⟨(mem_wordsOfLen_iff k _).mpr (List.length_replicate), hA⟩
    have hge1 : 1 ≤ ((wordsOfLen k).filter A).length := List.length_pos_of_mem hmem
    omega

/-- Every tally language is sparse (at most `1` string of each length). -/
theorem tally_isSparse {A : Lang} (hT : IsTally A) : IsSparse A := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  rw [tally_filter_wordsOfLen_le hT n]
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]; split_ifs <;> omega

/-- Reusable program building a well-formed `satOracle` query
`pairWord (natToWord code) (pairWord arg (pairWord (List.replicate bud true) (List.replicate wit true)))`. -/
def satQueryBuildProg (code : ℕ) (argP budP witP : LutzProg) : LutzProg :=
  let budW : LutzProg := .comp (.mkPair budP (.constVal (.bool true))) (.prim .wordReplicate)
  let witW : LutzProg := .comp (.mkPair witP (.constVal (.bool true))) (.prim .wordReplicate)
  .comp (.mkPair (.constVal (.word (natToWord code)))
    (.comp (.mkPair argP (.comp (.mkPair budW witW) (.prim .pairWordOp))) (.prim .pairWordOp)))
    (.prim .pairWordOp)

/-- Exact evaluation specification for `satQueryBuildProg`. -/
theorem eval_satQueryBuildProg {O : Word → Option Bool} {code gA gB gW : ℕ}
    {argP budP witP : LutzProg} {v : LutzVal} {arg : Word} {bud wit rA rB rW : ℕ}
    (hA : evalProg O gA argP v = some (.done (.word arg), rA))
    (hB : evalProg O gB budP v = some (.done (.nat bud), rB))
    (hW : evalProg O gW witP v = some (.done (.nat wit), rW)) :
    ∃ r, evalProg O (gA + gB + gW + 24 * (natToWord code).length + 24 * arg.length +
        24 * bud + 24 * wit + 80) (satQueryBuildProg code argP budP witP) v =
      some (.done (.word (pairWord (natToWord code)
        (pairWord arg (pairWord (List.replicate bud true) (List.replicate wit true))))), r) := by
  have htc := evalProg_constVal_spec O (.bool true) v
  obtain ⟨rbw, hbw⟩ := evalProg_binPrim_spec (op := .wordReplicate) hB htc
  obtain ⟨rww, hww⟩ := evalProg_binPrim_spec (op := .wordReplicate) hW htc
  simp only [evalPrim] at hbw hww
  obtain ⟨r1, h1⟩ := evalProg_binPrim_spec (op := .pairWordOp) hbw hww
  simp only [evalPrim] at h1
  obtain ⟨r2, h2⟩ := evalProg_binPrim_spec (op := .pairWordOp) hA h1
  simp only [evalPrim] at h2
  have hcc := evalProg_constVal_spec O (.word (natToWord code)) v
  obtain ⟨r3, h3⟩ := evalProg_binPrim_spec (op := .pairWordOp) hcc h2
  simp only [evalPrim] at h3
  have hlb : Nat.log2 bud ≤ bud := Nat.log2_le_self _
  have hlw : Nat.log2 wit ≤ wit := Nat.log2_le_self _
  refine ⟨_, by
    dsimp only [satQueryBuildProg]
    exact evalProg_mono (g₂ := gA + gB + gW + 24 * (natToWord code).length + 24 * arg.length +
      24 * bud + 24 * wit + 80) (by
      simp only [valSize, pairWord_length, List.length_replicate]; omega) h3⟩

/-- Step program for `tally_subset_censusSparse`: given state `.pair (.nat k) (.nat acc)`,
queries `joinOracle A satOracle (false :: List.replicate k true)` and increments `k` and `acc`. -/
private def tallyCensusStepProg : LutzProg :=
  let kP : LutzProg := .prim .fst
  let accP : LutzProg := .prim .snd
  let qW : LutzProg := .comp (.mkPair (.constVal (.bool false))
    (.comp (.mkPair kP (.constVal (.bool true))) (.prim .wordReplicate))) (.prim .wordCons)
  let accNext : LutzProg := .ite (.comp qW .query)
    (.comp (.mkPair accP (.constVal (.nat 1))) (.prim .natAdd)) accP
  .mkPair (.comp (.mkPair kP (.constVal (.nat 1))) (.prim .natAdd)) accNext

/-- Every tally language is census-sparse: its cumulative census is computable in `FP^{A ⊕ SAT}`
(in fact in `FP^A`). -/
theorem tally_subset_censusSparse {A : Lang} (hT : IsTally A) : IsCensusSparse A := by
  refine ⟨tally_isSparse hT, ?_⟩
  let C : LutzProg :=
    .comp (.mkPair (.constVal (.pair (.nat 0) (.nat 0)))
      (.comp (.mkPair (.prim .wordLen) (.constVal (.nat 1))) (.prim .natAdd)))
      (.comp (.iter (.prim .snd) tallyCensusStepProg) (.prim .snd))
  -- Actually iterate on state `.pair (.nat 0) (.nat 0)` with count `|x| + 1`:
  let C' : LutzProg :=
    .comp (.iter (.comp (.mkPair (.prim .wordLen) (.constVal (.nat 1))) (.prim .natAdd))
      (.comp (.mkPair (.constVal (.pair (.nat 0) (.nat 0))) .id) (.prim .fst))) (.prim .snd)
  -- Cleaner: init state `(.pair (.nat 0) (.nat 0))` paired with `m + 1`, then iter `tallyCensusStepProg`:
  let stepW : LutzProg :=
    .mkPair (.comp (.prim .fst) tallyCensusStepProg) (.prim .snd)
  let progC : LutzProg :=
    .comp (.comp (.mkPair (.constVal (.pair (.nat 0) (.nat 0)))
      (.comp (.mkPair (.prim .wordLen) (.constVal (.nat 1))) (.prim .natAdd)))
      (.iter (.prim .snd) stepW))
      (.comp (.prim .fst) (.prim .snd))
  refine ⟨progC, (PolyBound.const 80).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)), fun m => ?_⟩
  let O := totalOracle (joinOracle A satOracle)
  let f : ℕ → ℕ := fun j =>
    (List.range j).foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) 0
  have hf_succ : ∀ j, f (j + 1) = f j + if A (List.replicate j true) then 1 else 0 := by
    intro j
    simp only [f, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      tally_filter_wordsOfLen_le hT j]
  have hf_le : ∀ j, f j ≤ j := by
    intro j; induction j with
    | zero => simp [f]
    | succ j ih => rw [hf_succ]; split_ifs <;> omega
  have hstep : ∀ k ≤ m, ∃ r, evalProg O (30 * m + 100) stepW
      (.pair (.pair (.nat k) (.nat (f k))) (.nat (m + 1))) =
      some (.done (.pair (.pair (.nat (k + 1)) (.nat (f (k + 1)))) (.nat (m + 1))), r) := by
    intro k hk
    have hfk : f k ≤ m := (hf_le k).trans hk
    have hlogk : Nat.log2 k ≤ m := (Nat.log2_le_self _).trans hk
    have hlogf : Nat.log2 (f k) ≤ m := (Nat.log2_le_self _).trans hfk
    have hlogm1 : Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_le_self _
    have hlogk1 : Nat.log2 (k + 1) ≤ m + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogf1 : Nat.log2 (f k + 1) ≤ m + 1 := (Nat.log2_le_self _).trans (by omega)
    have hl1 : Nat.log2 1 = 0 := by decide
    have hfst := evalProg_prim_spec O .fst (.pair (.pair (.nat k) (.nat (f k))) (.nat (m + 1)))
    have hsnd := evalProg_prim_spec O .snd (.pair (.pair (.nat k) (.nat (f k))) (.nat (m + 1)))
    simp only [evalPrim] at hfst hsnd
    have hkP := evalProg_prim_spec O .fst (.pair (.nat k) (.nat (f k)))
    have haP := evalProg_prim_spec O .snd (.pair (.nat k) (.nat (f k)))
    simp only [evalPrim] at hkP haP
    have hfc := evalProg_constVal_spec O (.bool false) (.pair (.nat k) (.nat (f k)))
    have htc := evalProg_constVal_spec O (.bool true) (.pair (.nat k) (.nat (f k)))
    have h1c := evalProg_constVal_spec O (.nat 1) (.pair (.nat k) (.nat (f k)))
    obtain ⟨rr, hr⟩ := evalProg_binPrim_spec (op := .wordReplicate) hkP htc
    obtain ⟨rc, hc⟩ := evalProg_binPrim_spec (op := .wordCons) hfc (by simpa [evalPrim] using hr)
    simp only [evalPrim] at hc
    have hq0 := evalProg_query_spec (joinOracle A satOracle) (false :: List.replicate k true)
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hc hq0
    simp only [joinOracle] at hq
    obtain ⟨rk1, hk1⟩ := evalProg_binPrim_spec (op := .natAdd) hkP h1c
    simp only [evalPrim] at hk1
    have hbody : ∃ r, evalProg O (20 * m + 60) tallyCensusStepProg (.pair (.nat k) (.nat (f k))) =
        some (.done (.pair (.nat (k + 1)) (.nat (f (k + 1)))), r) := by
      rw [hf_succ k]
      cases hA : A (List.replicate k true) with
      | true =>
        rw [hA] at hq; simp only [↓reduceIte]
        obtain ⟨ra1, ha1⟩ := evalProg_binPrim_spec (op := .natAdd) haP h1c
        simp only [evalPrim] at ha1
        obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .prim .snd) hq ha1
        obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hk1 hi
        exact ⟨_, by
          dsimp only [tallyCensusStepProg]
          exact evalProg_mono (g₂ := 20 * m + 60)
            (by simp only [valSize, List.length_cons, List.length_replicate, hl1]; omega) hm⟩
      | false =>
        rw [hA] at hq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
          (T := .comp (.mkPair (.prim .snd) (.constVal (.nat 1))) (.prim .natAdd)) hq haP
        obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hk1 hi
        exact ⟨_, by
          dsimp only [tallyCensusStepProg]
          exact evalProg_mono (g₂ := 20 * m + 60)
            (by simp only [valSize, List.length_cons, List.length_replicate, hl1]; omega) hm⟩
    obtain ⟨rb, hb⟩ := hbody
    obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hfst hb
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hc1 hsnd
    have hlogf_next : Nat.log2 (f (k + 1)) ≤ m + 1 := (Nat.log2_le_self _).trans (by have := hf_le (k + 1); omega)
    exact ⟨_, by
      dsimp only [stepW]
      exact evalProg_mono (g₂ := 30 * m + 100) (by simp only [valSize]; omega) hm⟩
  have hiter : ∀ j ≤ m + 1, ∀ k, k + j ≤ m + 1 →
      ∃ r, evalIter O (j * (30 * m + 101)) j stepW
        (.pair (.pair (.nat k) (.nat (f k))) (.nat (m + 1))) =
        some (.done (.pair (.pair (.nat (k + j)) (.nat (f (k + j)))) (.nat (m + 1))), r) := by
    intro j
    induction j with
    | zero => intro _ k _; exact ⟨0, by simp [evalIter]⟩
    | succ j ih =>
      intro hj k hkj
      have hmul : (j + 1) * (30 * m + 101) = ((30 * m + 100) + j * (30 * m + 101)) + 1 := by ring
      obtain ⟨r1, h1⟩ := hstep k (by omega)
      have h1s := evalProg_shift (j * (30 * m + 101)) h1
      have hlt := evalProg_rem_lt h1
      have hmin : min (r1 + j * (30 * m + 101)) (30 * m + 100 + j * (30 * m + 101)) =
          r1 + j * (30 * m + 101) := by omega
      obtain ⟨r2, h2⟩ := ih (by omega) (k + 1) (by omega)
      have h2s := evalIter_shift r1 h2
      have hcomm : j * (30 * m + 101) + r1 = r1 + j * (30 * m + 101) := Nat.add_comm _ _
      rw [hcomm] at h2s
      have hk1 : k + 1 + j = k + (j + 1) := by omega
      rw [hk1] at h2s
      exact ⟨r2 + r1, by rw [hmul]; simp only [evalIter, h1s, hmin, h2s]⟩
  obtain ⟨rit, hit⟩ := hiter (m + 1) (le_refl _) 0 (by omega)
  simp only [Nat.zero_add] at hit
  have hinit0 := evalProg_constVal_spec O (.pair (.nat 0) (.nat 0)) (.word (List.replicate m true))
  have hwl := evalProg_prim_spec O .wordLen (.word (List.replicate m true))
  have h1c := evalProg_constVal_spec O (.nat 1) (.word (List.replicate m true))
  obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natAdd)
    (by simpa [evalPrim, List.length_replicate] using hwl) h1c
  simp only [evalPrim] at hm1
  obtain ⟨rin, hin⟩ := evalProg_mkPair_spec hinit0 hm1
  have hsnd0 := evalProg_prim_spec O .snd (.pair (.pair (.nat 0) (.nat 0)) (.nat (m + 1)))
  simp only [evalPrim] at hsnd0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hsnd0 hit
  have hrf := evalProg_prim_spec O .fst (.pair (.pair (.nat (m + 1)) (.nat (f (m + 1)))) (.nat (m + 1)))
  have hrs := evalProg_prim_spec O .snd (.pair (.nat (m + 1)) (.nat (f (m + 1))))
  simp only [evalPrim] at hrf hrs
  obtain ⟨rext, hext⟩ := evalProg_comp_spec hrf hrs
  obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hin hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hc1 hext
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogm1 : Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_le_self _
  have hlogfm : Nat.log2 (f (m + 1)) ≤ m + 1 := (Nat.log2_le_self _).trans (hf_le (m + 1))
  have hbmul := (PolyBound.const 80).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) m
  have hlmul := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) m
  have hc80 : (PolyBound.const 80).eval m = 80 := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval m = 2 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hbud_eq : ((PolyBound.const 80).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval m =
      320 * (m + 1) ^ 2 := by rw [← hbmul, ← hlmul, hc80, hl2]; ring
  have hfin' := evalProg_mono (g₂ := 320 * (m + 1) ^ 2) (by
    simp only [valSize, hl0, hl1]; nlinarith) hfin
  unfold runNat runVal
  rw [hbud_eq]; dsimp only [progC]; rw [hfin']; rfl

/-- Oracle-free verifier entry checker for `sparse_inter_inNP_subset_censusSparse`:
input `.pair (.nat m) (.word e)` checks `|fstWord e| ≤ m`, `|sndWord e| ≤ w(|fstWord e|)`,
and `V ⟨fstWord e, sndWord e⟩ = true`. -/
private def npCenEntProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let mP : LutzProg := .prim .fst
  let eP : LutzProg := .prim .snd
  let sP : LutzProg := .comp eP (.prim .fstWordOp)
  let uP : LutzProg := .comp eP (.prim .sndWordOp)
  let okS : LutzProg := .comp (.mkPair (.comp sP (.prim .wordLen)) mP) (.prim .natLe)
  let okU : LutzProg := .comp (.mkPair (.comp uP (.prim .wordLen))
    (.comp (.comp sP (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  let suP : LutzProg := .comp (.mkPair sP uP) (.prim .pairWordOp)
  .ite okS (.ite okU (.comp suP V) (.constVal (.bool false))) (.constVal (.bool false))

private def npCenEntValid (V : LutzProg) (t w : PolyBound) (m : ℕ) (e : Word) : Bool :=
  decide ((fstWord e).length ≤ m) &&
  decide ((sndWord e).length ≤ w.eval (fstWord e).length) &&
  (runBool emptyOracle (t.eval (pairWord (fstWord e) (sndWord e)).length) V
    (pairWord (fstWord e) (sndWord e))).getD false

private def npCenEntValidVal (V : LutzProg) (t w : PolyBound) (m : ℕ) : LutzVal → Bool
  | .word e => npCenEntValid V t w m e
  | _ => false

/-- Oracle-free verifier checking that a chain witness encodes `c` distinct strings of length `≤ m`
together with valid `NP` witnesses for `A`. -/
private def npCenVerProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let mcP : LutzProg := .prim .fstWordOp
  let mP : LutzProg := .comp (.comp mcP (.prim .fstWordOp)) (.prim .wordToNat)
  let cP : LutzProg := .comp (.comp mcP (.prim .sndWordOp)) (.prim .wordToNat)
  let esP : LutzProg := .comp (.prim .sndWordOp) unpackWordChainProg
  let lenOk : LutzProg := .comp (.mkPair (.comp esP (.prim .listLen)) cP) (.prim .natEq)
  let ssP : LutzProg := .comp (.mkPair (.constVal .nil) esP)
    (listMapProg (.comp (.prim .snd) (.prim .fstWordOp)))
  let ndOk : LutzProg := .comp ssP (.prim .listNodup)
  let allOk : LutzProg := .comp (.mkPair mP esP) (listAllProg (npCenEntProg V w))
  .ite lenOk (.ite ndOk allOk (.constVal (.bool false))) (.constVal (.bool false))

private theorem isOracleFree_npCenVerProg {V : LutzProg} (hV : isOracleFree V = true) (w : PolyBound) :
    isOracleFree (npCenVerProg V w) = true := by
  simp only [npCenVerProg, npCenEntProg, isOracleFree, isOracleFree_unpackWordChainProg,
    isOracleFree_listMapProg, isOracleFree_listAllProg, isOracleFree_polyEvalProg, hV, Bool.and_self]

private def npCenEntBud (t w : PolyBound) : PolyBound :=
  (t.comp s2MaxLenB).add
    ((PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).mul (PolyBound.linear 20))

private theorem eval_npCenEntProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (m n : ℕ) (e : Word) (hlogm : Nat.log2 m ≤ n) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle) ((npCenEntBud t w).eval n)
      (npCenEntProg V w) (.pair (.nat m) (.word e)) =
      some (.done (.bool (npCenEntValid V t w m e)), r) := by
  set s := fstWord e
  set u := sndWord e
  have hsl : s.length ≤ n := (fstWord_length_le e).trans hel
  have hul : u.length ≤ n := (sndWord_length_le e).trans hel
  have hlogs : Nat.log2 s.length ≤ n := (Nat.log2_le_self _).trans hsl
  have hlogu : Nat.log2 u.length ≤ n := (Nat.log2_le_self _).trans hul
  have hent_ge : t.eval (s2MaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
      8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 160 * (20 * (n + 1)) ≤ (npCenEntBud t w).eval n := by
    have ha := (t.comp s2MaxLenB).le_add
      ((PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).mul (PolyBound.linear 20)) n
    have hc := t.le_comp s2MaxLenB n
    have hmul := (PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).eval_mul
      (PolyBound.linear 20) n
    have hcc : (PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).eval n =
        2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160 := by simp [PolyBound.const, PolyBound.eval]
    have hlin : (PolyBound.linear 20).eval n = 20 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hr : (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160) * (20 * (n + 1)) =
        2 * (w.k + 2) ^ 2 * (20 * (n + 1)) + 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) +
        160 * (20 * (n + 1)) := by ring
    dsimp only [npCenEntBud]; rw [hcc, hlin, hr] at hmul; linarith only [ha, hc, hmul]
  have hsu_len : (pairWord s u).length ≤ s2MaxLenB.eval n := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) n
    have hlin : (PolyBound.linear 4).eval n = 4 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length]; dsimp only [s2MaxLenB]; omega
  have hm_op := evalProg_prim_spec (totalOracle emptyOracle) .fst (.pair (.nat m) (.word e))
  have he_op := evalProg_prim_spec (totalOracle emptyOracle) .snd (.pair (.nat m) (.word e))
  simp only [evalPrim] at hm_op he_op
  obtain ⟨rs, hs⟩ := evalProg_unPrim_spec (op := .fstWordOp) he_op
  obtain ⟨ru, hu⟩ := evalProg_unPrim_spec (op := .sndWordOp) he_op
  simp only [evalPrim] at hs hu
  obtain ⟨rsl, hsl'⟩ := evalProg_unPrim_spec (op := .wordLen) hs
  simp only [evalPrim] at hsl'
  obtain ⟨rokS, hokS⟩ := evalProg_binPrim_spec (op := .natLe) hsl' hm_op
  simp only [evalPrim] at hokS
  have hfc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool false) (.pair (.nat m) (.word e))
  let okU_P : LutzProg := .comp (.mkPair (.comp (.comp (.prim .snd) (.prim .sndWordOp)) (.prim .wordLen))
    (.comp (.comp (.comp (.prim .snd) (.prim .fstWordOp)) (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  let suP : LutzProg := .comp (.mkPair (.comp (.prim .snd) (.prim .fstWordOp))
    (.comp (.prim .snd) (.prim .sndWordOp))) (.prim .pairWordOp)
  by_cases hsok : s.length ≤ m
  · have hsok' : (fstWord e).length ≤ m := hsok
    simp only [hsok', decide_true] at hokS
    obtain ⟨rul, hul'⟩ := evalProg_unPrim_spec (op := .wordLen) hu
    simp only [evalPrim] at hul'
    obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp w hsl hsl'
    obtain ⟨rokU, hokU⟩ := evalProg_binPrim_spec (op := .natLe) hul' hpw
    simp only [evalPrim] at hokU
    have hlogw := log2_polyEval_le w s.length
    have hlogw' : Nat.log2 (w.eval s.length) ≤ w.k * (n + 2) + Nat.log2 w.c + 1 := by
      have := Nat.mul_le_mul_left w.k (show s.length + 2 ≤ n + 2 by omega); omega
    have hw_t1 : (w.k + 2) ^ 2 * (n + 12) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hw_t2 : w.k * (n + 2) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
      Nat.mul_le_mul (by nlinarith) (by omega)
    have hw_2 : 2 * ((w.k + 2) ^ 2 * (20 * (n + 1))) = 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) := by ring
    have hw_c : 2 * (8 * (Nat.log2 w.c + 4)) ≤ 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) := by
      have h : 2 * (8 * (Nat.log2 w.c + 4)) = 8 * (Nat.log2 w.c + 4) * 2 := by ring
      rw [h]; exact Nat.mul_le_mul_left _ (by omega)
    have hlogw_le : Nat.log2 (w.eval s.length) + 1 ≤
        (w.k + 2) ^ 2 * (20 * (n + 1)) + 8 * (Nat.log2 w.c + 4) := by omega
    by_cases huok : u.length ≤ w.eval s.length
    · have huok' : (sndWord e).length ≤ w.eval (fstWord e).length := huok
      have huok_d : decide ((sndWord e).length ≤ w.eval (fstWord e).length) = true := decide_eq_true huok'
      dsimp only [s, u] at hokU; rw [huok_d] at hokU
      obtain ⟨rsu, hsu⟩ := evalProg_binPrim_spec (op := .pairWordOp) hs hu
      simp only [evalPrim] at hsu
      obtain ⟨bv, hbv⟩ := htot (pairWord s u)
      have hrun := hbv; unfold runBool runVal at hrun
      cases hev : evalProg (totalOracle emptyOracle) (t.eval (pairWord s u).length) V (.word (pairWord s u)) with
      | none => rw [hev] at hrun; cases hrun
      | some pv =>
        rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
        cases resv with
        | need _ => cases hrun
        | done valv =>
          cases valv with
          | bool bb =>
            simp only [Option.some.injEq] at hrun; subst hrun
            obtain ⟨rv, hv⟩ := evalProg_comp_spec hsu (by simpa [s, u] using hev)
            obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokU hv
            obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokS hi2
            have htm : t.eval (pairWord (fstWord e) (sndWord e)).length ≤ t.eval (s2MaxLenB.eval n) :=
              t.eval_mono hsu_len
            have hval : npCenEntValid V t w m e = bb := by
              dsimp only [s, u] at hbv
              simp only [npCenEntValid, hsok', huok', decide_true, Bool.true_and, hbv, Option.getD_some]
            rw [hval]
            exact ⟨_, by
              dsimp only [npCenEntProg]
              exact evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
                dsimp only [s, u] at hsl hul hlogs hlogu hlogw' hlogw_le ⊢
                simp only [valSize, pairWord_length] at hlogw_le htm ⊢; omega) hi1⟩
          | _ => cases hrun
    · have huok' : ¬ (sndWord e).length ≤ w.eval (fstWord e).length := huok
      have huok_d : decide ((sndWord e).length ≤ w.eval (fstWord e).length) = false := decide_eq_false huok'
      dsimp only [s, u] at hokU; rw [huok_d] at hokU
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := .comp suP V) hokU hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokS hi2
      have hval : npCenEntValid V t w m e = false := by
        simp only [npCenEntValid, hsok', huok', decide_true, decide_false, Bool.true_and, Bool.false_and]
      rw [hval]
      exact ⟨_, by
        dsimp only [npCenEntProg]
        exact evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
          dsimp only [s, u] at hsl hul hlogs hlogu hlogw' hlogw_le ⊢
          simp only [valSize] at hlogw_le ⊢; omega) hi1⟩
  · have hsok' : ¬ (fstWord e).length ≤ m := hsok
    simp only [hsok', decide_false] at hokS
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec
      (T := .ite okU_P (.comp suP V) (.constVal (.bool false))) hokS hfc
    have hval : npCenEntValid V t w m e = false := by
      simp only [npCenEntValid, hsok', decide_false, Bool.false_and]
    rw [hval]
    exact ⟨_, by
      dsimp only [npCenEntProg]
      exact evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
        dsimp only [s, u] at hsl hul hlogs hlogu ⊢
        simp only [valSize]; omega) hi1⟩

private def npCenVerBud (t w : PolyBound) : PolyBound :=
  ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).add
    ((PolyBound.const 600).mul ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))

private theorem eval_npCenVerProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (m c : ℕ) (chainW : Word) :
    let z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
    let es := decodeWordChain chainW
    ∃ r, evalProg (totalOracle emptyOracle) ((npCenVerBud t w).eval z.length)
      (npCenVerProg V w) (.word z) =
      some (.done (.bool (decide (es.length = c) &&
        decide ((es.map fstWord).Nodup) && es.reverse.all (npCenEntValid V t w m))), r) := by
  dsimp only
  set z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
  set es := decodeWordChain chainW
  have hchl : chainW.length ≤ z.length := by simpa [z] using sndWord_length_le z
  have hmcl : (pairWord (natToWord m) (natToWord c)).length ≤ z.length := by
    simpa [z] using fstWord_length_le z
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have hml : (natToWord m).length ≤ z.length := by
    have := fstWord_length_le z; have := fstWord_length_le (fstWord z); simp [z] at *; omega
  have hcl : (natToWord c).length ≤ z.length := by
    have := fstWord_length_le z; have := sndWord_length_le (fstWord z); simp [z] at *; omega
  have hlogm : Nat.log2 m ≤ z.length := by
    have hlt := wordToNat_lt_two_pow_succ (natToWord m)
    rw [wordToNat_natToWord] at hlt
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have := (Nat.log2_lt hm0).mpr hlt; omega
  have hlogc : Nat.log2 c ≤ (natToWord c).length := by
    have hlt := wordToNat_lt_two_pow_succ (natToWord c)
    rw [wordToNat_natToWord] at hlt
    by_cases hc0 : c = 0
    · subst hc0; decide
    · have := (Nat.log2_lt hc0).mpr hlt; omega
  have hlen_es : es.length ≤ z.length := hes_len.1.trans hchl
  have hloges : Nat.log2 es.length ≤ z.length := (Nat.log2_le_self _).trans hlen_es
  set Z3 := (z.length + 1) ^ 3
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hbud_ge : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) +
      4800 * Z3 ≤ (npCenVerBud t w).eval z.length := by
    have ha := ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).le_add
      ((PolyBound.const 600).mul ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
    have hm1 := (PolyBound.linear 2).eval_mul ((npCenEntBud t w).add (PolyBound.linear 80)) z.length
    have ha1 := (npCenEntBud t w).le_add (PolyBound.linear 80) z.length
    have hm2 := (PolyBound.const 600).eval_mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
    have hm3 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) z.length
    have hm4 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) z.length
    have hl2 : (PolyBound.linear 2).eval z.length = 2 * (z.length + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hl80 : (PolyBound.linear 80).eval z.length = 80 * (z.length + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc600 : (PolyBound.const 600).eval z.length = 600 := by simp [PolyBound.const, PolyBound.eval]
    have h1 : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) ≤
        ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).eval z.length := by
      rw [← hm1, hl2]; exact Nat.mul_le_mul_left _ (by rw [← hl80]; exact ha1)
    have h2 : ((PolyBound.const 600).mul ((PolyBound.linear 2).mul
        ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval z.length = 4800 * Z3 := by
      rw [← hm2, ← hm3, ← hm4, hc600, hl2]; dsimp only [Z3]; ring
    dsimp only [npCenVerBud]; omega
  let O := totalOracle emptyOracle
  have hmc := evalProg_prim_spec O .fstWordOp (.word z)
  have hch := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at hmc hch
  obtain ⟨rmw, hmw⟩ := evalProg_unPrim_spec (op := .fstWordOp) hmc
  obtain ⟨rmn, hmn⟩ := evalProg_unPrim_spec (op := .wordToNat) (by simpa [evalPrim] using hmw)
  obtain ⟨rcw, hcw⟩ := evalProg_unPrim_spec (op := .sndWordOp) hmc
  obtain ⟨rcn, hcn⟩ := evalProg_unPrim_spec (op := .wordToNat) (by simpa [evalPrim] using hcw)
  simp only [evalPrim, wordToNat_natToWord] at hmn hcn
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O chainW
  obtain ⟨res_r, hes_ev⟩ := evalProg_comp_spec hch hunp
  have hes_m : ∃ r, evalProg O (90 * (z.length + 1) ^ 2)
      (.comp (.prim .sndWordOp) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) :=
    ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by
      have hsq : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [valSize]; nlinarith) hes_ev⟩
  obtain ⟨res_m, hes_ev'⟩ := hes_m
  obtain ⟨rlen, hlen⟩ := evalProg_unPrim_spec (op := .listLen) hes_ev'
  obtain ⟨rlok, hlok⟩ := evalProg_binPrim_spec (op := .natEq) (by simpa [evalPrim] using hlen) hcn
  simp only [evalPrim] at hlok
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  let esP : LutzProg := .comp (.prim .sndWordOp) unpackWordChainProg
  let ssP : LutzProg := .comp (.mkPair (.constVal .nil) esP)
    (listMapProg (.comp (.prim .snd) (.prim .fstWordOp)))
  let ndOk : LutzProg := .comp ssP (.prim .listNodup)
  let allOk : LutzProg := .comp (.mkPair (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordToNat)) esP)
    (listAllProg (npCenEntProg V w))
  by_cases hlen_eq : es.length = c
  · simp only [hlen_eq, decide_true, Bool.true_and] at hlok ⊢
    -- Compute `ssP = es.map (fun e => .word (fstWord e))`:
    have hfstMap : ∀ v ∈ es.reverse.map LutzVal.word,
        ∃ r, evalProg O (2 * z.length + 8) (.comp (.prim .snd) (.prim .fstWordOp)) (.pair .nil v) =
          some (.done (match v with | .word e => .word (fstWord e) | _ => .nil), r) := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
      have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      have hs := evalProg_prim_spec O .snd (.pair .nil (.word e))
      obtain ⟨rf, hf⟩ := evalProg_unPrim_spec (op := .fstWordOp) (by simpa [evalPrim] using hs)
      simp only [evalPrim] at hf
      exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 8) (by simp only [valSize]; omega) hf⟩
    have hM : ∀ v ∈ es.reverse.map LutzVal.word,
        valSize (match v with | .word e => .word (fstWord e) | _ => .nil) ≤ z.length + 2 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
      have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      simp only [valSize]; omega
    obtain ⟨rmap, hmap⟩ := eval_listMapProg hfstMap hM
    have hnc := evalProg_constVal_spec O .nil (.word z)
    obtain ⟨rmp, hmp⟩ := evalProg_mkPair_spec hnc hes_ev'
    obtain ⟨rss, hss⟩ := evalProg_comp_spec hmp hmap
    have hss_eq : ((es.reverse.map LutzVal.word).map
        (fun v => match v with | .word e => .word (fstWord e) | _ => .nil)).reverse =
        (es.map fstWord).map LutzVal.word := by
      rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl
    rw [hss_eq] at hss
    obtain ⟨rnd, hnd⟩ := evalProg_unPrim_spec (op := .listNodup) hss
    have hnd_iff : ((es.map fstWord).map LutzVal.word).Nodup ↔ (es.map fstWord).Nodup :=
      List.nodup_map_iff (fun _ _ h => LutzVal.word.inj h)
    simp only [evalPrim, hnd_iff] at hnd
    have hss_sz : valSize (.list ((es.map fstWord).map LutzVal.word)) ≤ 3 * (z.length + 1) ^ 2 := by
      have h1 := valSizeList_map_le (es.map fstWord) LutzVal.word (z.length + 1) fun s hs => by
        rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        have hel : e.length ≤ z.length := (hes_len.2 e he).trans hchl
        have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
        simp only [valSize]; omega
      have hmul : (es.map fstWord).length * (z.length + 2) ≤ (z.length + 1) * (2 * (z.length + 1)) :=
        Nat.mul_le_mul (by simp only [List.length_map]; omega) (by omega)
      simp only [valSize]; nlinarith
    have hnd_m : ∃ r, evalProg O (600 * Z3) ndOk (.word z) =
        some (.done (.bool (decide (es.map fstWord).Nodup)), r) := by
      have hlen_m : (es.reverse.map LutzVal.word).length ≤ z.length := by
        simp only [List.length_map, List.length_reverse]; exact hlen_es
      have hmul1 : (es.reverse.map LutzVal.word).length * (z.length + 2 + 1) ≤ 3 * (z.length + 1) ^ 2 := by
        have := Nat.mul_le_mul (show (es.reverse.map LutzVal.word).length ≤ z.length + 1 by omega)
          (show z.length + 3 ≤ 3 * (z.length + 1) by omega)
        nlinarith
      have hmul2 : ((es.reverse.map LutzVal.word).length + 1) *
          (2 * z.length + 8 + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word)) +
            (es.reverse.map LutzVal.word).length * (z.length + 2 + 1) + (z.length + 2)) + 60) ≤
          (z.length + 1) * (200 * (z.length + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; nlinarith)
      have hcube : (z.length + 1) * (200 * (z.length + 1) ^ 2) = 200 * Z3 := by dsimp only [Z3]; ring
      exact ⟨_, evalProg_mono (g₂ := 600 * Z3) (by
        simp only [valSize] at hval_es hss_sz ⊢; nlinarith) hnd⟩
    obtain ⟨rnd', hnd'⟩ := hnd_m
    by_cases hndok : (es.map fstWord).Nodup
    · simp only [hndok, decide_true, Bool.true_and] at hnd' ⊢
      have hall_body : ∀ v ∈ es.reverse.map LutzVal.word,
          ∃ r, evalProg O ((npCenEntBud t w).eval z.length) (npCenEntProg V w) (.pair (.nat m) v) =
            some (.done (.bool (npCenEntValidVal V t w m v)), r) := by
        intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
        exact eval_npCenEntProg htot m z.length e hlogm ((hes_len.2 e (List.mem_reverse.mp he)).trans hchl)
      obtain ⟨rall, hall⟩ := eval_listAllProg hall_body
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hmn hes_ev'
      obtain ⟨ra, ha⟩ := evalProg_comp_spec hm2 hall
      have hall_eq : (es.reverse.map LutzVal.word).all (npCenEntValidVal V t w m) =
          es.reverse.all (npCenEntValid V t w m) := by
        induction es.reverse with | nil => rfl | cons a as ih => simp [npCenEntValidVal, ih]
      rw [hall_eq] at ha
      obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnd' ha
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hlok hi2
      have hlen_m : (es.reverse.map LutzVal.word).length ≤ z.length := by
        simp only [List.length_map, List.length_reverse]; exact hlen_es
      have hmul_a : ((es.reverse.map LutzVal.word).length + 1) *
          ((npCenEntBud t w).eval z.length +
            20 * (valSize (.nat m) + valSize (.list (es.reverse.map LutzVal.word))) + 60) ≤
          2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) := by
        have h2 : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) =
            (z.length + 1) * (2 * (npCenEntBud t w).eval z.length + 160 * (z.length + 1)) := by ring
        rw [h2]; exact Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; omega)
      exact ⟨_, by
        dsimp only [npCenVerProg]
        exact evalProg_mono (g₂ := (npCenVerBud t w).eval z.length) (by
          simp only [valSize] at hval_es hmul_a ⊢; omega) hi1⟩
    · simp only [hndok, decide_false, Bool.false_and] at hnd' ⊢
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := allOk) hnd' hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hlok hi2
      exact ⟨_, by
        dsimp only [npCenVerProg]
        exact evalProg_mono (g₂ := (npCenVerBud t w).eval z.length) (by
          simp only [valSize] at hval_es ⊢; omega) hi1⟩
  · simp only [hlen_eq, decide_false, Bool.false_and] at hlok ⊢
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := .ite ndOk allOk (.constVal (.bool false))) hlok hfc
    exact ⟨_, by
      dsimp only [npCenVerProg]
      exact evalProg_mono (g₂ := (npCenVerBud t w).eval z.length) (by
        simp only [valSize] at hval_es ⊢; omega) hi1⟩

/-- Step program for `sparse_inter_inNP_subset_censusSparse`: state is
`.pair (.pair (.nat k) (.nat acc)) (.pair (.nat m) (.pair (.nat bud) (.nat wit)))`.
Queries `joinOracle A satOracle (true :: satQ m (k + 1))` and increments `k` and `acc`. -/
private def npCenLoopStepProg (verCode : ℕ) : LutzProg :=
  let st : LutzProg := .prim .fst
  let cfg : LutzProg := .prim .snd
  let kP : LutzProg := .comp st (.prim .fst)
  let accP : LutzProg := .comp st (.prim .snd)
  let mP : LutzProg := .comp cfg (.prim .fst)
  let budP : LutzProg := .comp (.comp cfg (.prim .snd)) (.prim .fst)
  let witP : LutzProg := .comp (.comp cfg (.prim .snd)) (.prim .snd)
  let k1P : LutzProg := .comp (.mkPair kP (.constVal (.nat 1))) (.prim .natAdd)
  let argP : LutzProg := .comp (.mkPair (.comp mP (.prim .natToWord)) (.comp k1P (.prim .natToWord)))
    (.prim .pairWordOp)
  let qW : LutzProg := .comp (.mkPair (.constVal (.bool true)) (satQueryBuildProg verCode argP budP witP))
    (.prim .wordCons)
  let accNext : LutzProg := .ite (.comp qW .query)
    (.comp (.mkPair accP (.constVal (.nat 1))) (.prim .natAdd)) accP
  .mkPair (.mkPair k1P accNext) cfg

/-- Every sparse `NP` language is census-sparse: its cumulative census is computable in `FP^{SAT}`
(and hence in `FP^{A ⊕ SAT}`). -/
theorem sparse_inter_inNP_subset_censusSparse {A : Lang}
    (hS : IsSparse A) (hNP : InNP emptyOracle A) : IsCensusSparse A := by
  refine ⟨hS, ?_⟩
  rcases hS with ⟨p, hp⟩
  rcases inNP_emptyOracle_exists_oracleFree hNP with ⟨V, t, w, hfreeV, htotV, hspecV⟩
  let verP := npCenVerProg V w
  let verCode := encodeProg verP
  have hfreeVer : isOracleFree verP = true := isOracleFree_npCenVerProg hfreeV w
  let maxC : PolyBound := (PolyBound.linear 1).mul p
  let maxEntLen : PolyBound := ((PolyBound.linear 2).add w).add (PolyBound.const 2)
  let witB : PolyBound := (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).mul maxC
  let mcMax : PolyBound := ((PolyBound.linear 4).add ((PolyBound.const 2).mul maxC)).add (PolyBound.const 8)
  let zMax : PolyBound := (((PolyBound.const 2).mul mcMax).add witB).add (PolyBound.const 4)
  let budB : PolyBound := (npCenVerBud t w).comp zMax
  let satQ (m c : ℕ) : Word :=
    pairWord (natToWord verCode) (pairWord (pairWord (natToWord m) (natToWord c))
      (pairWord (List.replicate (budB.eval m) true) (List.replicate (witB.eval m) true)))
  have hmaxC_ge : ∀ m, (m + 1) * p.eval m ≤ maxC.eval m := by
    intro m; have hm := (PolyBound.linear 1).eval_mul p m
    have hl1 : (PolyBound.linear 1).eval m = m + 1 := by simp [PolyBound.linear, PolyBound.eval]
    dsimp only [maxC]; rw [← hm, hl1]
  have hnatLen : ∀ k, (natToWord k).length ≤ k + 1 := fun k =>
    (natToWord_length_le k).trans (Nat.le_succ k)
  have hsatQ_iff : ∀ m c, c ≤ maxC.eval m → (satOracle (satQ m c) = true ↔ c ≤ census A m) := by
    intro m c hc
    rw [satOracle_spec]
    simp only [verCode, decodeProg_encodeProg, List.length_replicate]
    have hmc_le : (pairWord (natToWord m) (natToWord c)).length ≤ mcMax.eval m := by
      have h1 := hnatLen m; have h2 := hnatLen c
      have ha1 := ((PolyBound.linear 4).add ((PolyBound.const 2).mul maxC)).le_add (PolyBound.const 8) m
      have ha2 := (PolyBound.linear 4).le_add ((PolyBound.const 2).mul maxC) m
      have hm2 := (PolyBound.const 2).eval_mul maxC m
      have hl4 : (PolyBound.linear 4).eval m = 4 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
      have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
      have hc8 : (PolyBound.const 8).eval m = 8 := by simp [PolyBound.const, PolyBound.eval]
      simp only [pairWord_length]; dsimp only [mcMax]; rw [hc2] at hm2; omega
    constructor
    · rintro ⟨chainW, hch_le, r, hev⟩
      have hch_tot : evalProg (totalOracle emptyOracle) (budB.eval m) verP
          (.word (pairWord (pairWord (natToWord m) (natToWord c)) chainW)) =
          some (.done (.bool true), r) := by
        rw [evalProg_oracleFree (lookupTable []) (totalOracle emptyOracle) _ hfreeVer] at hev; exact hev
      set z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
      have hz_le : z.length ≤ zMax.eval m := by
        have ha1 := (((PolyBound.const 2).mul mcMax).add witB).le_add (PolyBound.const 4) m
        have ha2 := ((PolyBound.const 2).mul mcMax).le_add witB m
        have hm2 := (PolyBound.const 2).eval_mul mcMax m
        have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hc4 : (PolyBound.const 4).eval m = 4 := by simp [PolyBound.const, PolyBound.eval]
        have hz_len : z.length = 2 * (pairWord (natToWord m) (natToWord c)).length +
            chainW.length + 1 := pairWord_length _ _
        dsimp only [zMax]; rw [hc2] at hm2; omega
      have hbud_le : (npCenVerBud t w).eval z.length ≤ budB.eval m :=
        ((npCenVerBud t w).eval_mono hz_le).trans ((npCenVerBud t w).le_comp zMax m)
      obtain ⟨rv, hv⟩ := eval_npCenVerProg htotV m c chainW
      have hv' := evalProg_mono hbud_le hv
      rw [hch_tot] at hv'
      simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq, LutzVal.bool.injEq] at hv'
      have hok := hv'.1.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      rcases hok with ⟨⟨hlen_eq, hnd⟩, hall⟩
      set S := (decodeWordChain chainW).map fstWord
      have hsub : ∀ s ∈ S, s ∈ (allWordsUpTo m).filter A := by
        intro s hs; rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        have hent := hall e (List.mem_reverse.mpr he)
        simp only [npCenEntValid, Bool.and_eq_true, decide_eq_true_eq] at hent
        rcases hent with ⟨⟨hsl, hul⟩, hvrun⟩
        obtain ⟨bv, hbv⟩ := htotV (pairWord (fstWord e) (sndWord e))
        rw [hbv, Option.getD_some] at hvrun
        have hAs : A (fstWord e) = true := (hspecV (fstWord e)).mpr ⟨sndWord e, hul, by rw [hbv, hvrun]⟩
        exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m _).mpr hsl, hAs⟩
      have hle := nodup_length_le_of_subset hnd hsub
      rw [length_filter_allWordsUpTo] at hle
      simp only [S, List.length_map] at hle; omega
    · intro hcle
      set L0 := ((allWordsUpTo m).filter A).take c
      have hL0_len : L0.length = c := by
        simp only [L0, List.length_take, length_filter_allWordsUpTo]; omega
      have hL0_nd : L0.Nodup := (allWordsUpTo_nodup m |>.filter A).take
      have hex_u : ∀ s ∈ L0, ∃ u : Word, u.length ≤ w.eval s.length ∧
          runBool emptyOracle (t.eval (pairWord s u).length) V (pairWord s u) = some true := fun s hs =>
        (hspecV s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).2
      let mkE (s : Word) : Word :=
        if hs : s ∈ L0 then pairWord s (hex_u s hs).choose else []
      let es : List Word := L0.map mkE
      have hes_len : es.length = c := by simp [es, hL0_len]
      have hes_fst : es.map fstWord = L0 := by
        simp only [es, List.map_map]
        have : ∀ s ∈ L0, (fstWord ∘ mkE) s = s := fun s hs => by simp [mkE, hs]
        exact (List.map_congr_left fun s hs => this s hs).trans (List.map_id L0)
      have hent_le : ∀ e ∈ es, e.length ≤ maxEntLen.eval m := by
        intro e he; rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
        have hsl : s.length ≤ m := (mem_allWordsUpTo_iff m s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).1
        have hul : (hex_u s hs).choose.length ≤ w.eval m :=
          (hex_u s hs).choose_spec.1.trans (w.eval_mono hsl)
        have ha1 := ((PolyBound.linear 2).add w).le_add (PolyBound.const 2) m
        have ha2 := (PolyBound.linear 2).le_add w m
        have hl2 : (PolyBound.linear 2).eval m = 2 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
        have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hmk : mkE s = pairWord s (hex_u s hs).choose := by simp [mkE, hs]
        rw [hmk, pairWord_length]; dsimp only [maxEntLen]; omega
      have hch_le : (encodeWordChain es).length ≤ witB.eval m := by
        have h1 := encodeWordChain_length_le (maxEntLen.eval m) es hent_le
        have hm := (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).eval_mul maxC m
        have ha := ((PolyBound.const 2).mul maxEntLen).le_add (PolyBound.const 2) m
        have hm2 := (PolyBound.const 2).eval_mul maxEntLen m
        have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
        have h2 : 2 * maxEntLen.eval m + 1 ≤
            (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).eval m := by
          rw [hc2] at hm2; omega
        dsimp only [witB]; rw [← hm]; exact h1.trans (Nat.mul_le_mul h2 (by omega))
      set z := pairWord (pairWord (natToWord m) (natToWord c)) (encodeWordChain es)
      have hz_le : z.length ≤ zMax.eval m := by
        have ha1 := (((PolyBound.const 2).mul mcMax).add witB).le_add (PolyBound.const 4) m
        have ha2 := ((PolyBound.const 2).mul mcMax).le_add witB m
        have hm2 := (PolyBound.const 2).eval_mul mcMax m
        have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hc4 : (PolyBound.const 4).eval m = 4 := by simp [PolyBound.const, PolyBound.eval]
        have hz_len : z.length = 2 * (pairWord (natToWord m) (natToWord c)).length +
            (encodeWordChain es).length + 1 := pairWord_length _ _
        dsimp only [zMax]; rw [hc2] at hm2; omega
      have hbud_le : (npCenVerBud t w).eval z.length ≤ budB.eval m :=
        ((npCenVerBud t w).eval_mono hz_le).trans ((npCenVerBud t w).le_comp zMax m)
      obtain ⟨rv, hv⟩ := eval_npCenVerProg htotV m c (encodeWordChain es)
      have hall_t : es.reverse.all (npCenEntValid V t w m) = true := by
        rw [List.all_eq_true]
        intro e he; rcases List.mem_map.mp (List.mem_reverse.mp he) with ⟨s, hs, rfl⟩
        have hsl : s.length ≤ m := (mem_allWordsUpTo_iff m s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).1
        have hu1 := (hex_u s hs).choose_spec.1
        have hu2 := (hex_u s hs).choose_spec.2
        simp only [npCenEntValid, mkE, hs, ↓reduceDIte, fstWord_pairWord, sndWord_pairWord,
          hsl, hu1, decide_true, Bool.true_and, hu2, Option.getD_some]
      rw [decodeWordChain_encodeWordChain, hes_len, hes_fst, hall_t] at hv
      simp only [decide_true, hL0_nd, Bool.true_and] at hv
      have hv' := evalProg_mono hbud_le hv
      rw [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfreeVer] at hv'
      exact ⟨encodeWordChain es, hch_le, _, hv'⟩
  -- Build the `FP^{A ⊕ SAT}` census loop over `k = 0 .. maxC.eval m - 1`:
  let initP : LutzProg :=
    .mkPair (.constVal (.pair (.nat 0) (.nat 0)))
      (.mkPair (.prim .wordLen)
        (.mkPair (.comp (.prim .wordLen) (polyEvalProg budB)) (.comp (.prim .wordLen) (polyEvalProg witB))))
  let progC : LutzProg :=
    .comp (.comp initP (.iter (.comp (.comp (.prim .snd) (.prim .fst)) (polyEvalProg maxC))
      (npCenLoopStepProg verCode)))
      (.comp (.prim .fst) (.prim .snd))
  let stepB : PolyBound :=
    (((PolyBound.const 120).mul budB).add ((PolyBound.const 120).mul witB)).add
      (((PolyBound.const 120).mul maxC).add ((PolyBound.linear 120).add
        (PolyBound.const (120 * (natToWord verCode).length + 1200))))
  let polyCost : PolyBound :=
    ((PolyBound.const (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400)).mul (PolyBound.linear 20))
  let totB : PolyBound :=
    (((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).add polyCost).mul (PolyBound.const 4)
  refine ⟨progC, totB, fun m => ?_⟩
  let O := totalOracle (joinOracle A satOracle)
  let cfg : LutzVal := .pair (.nat m) (.pair (.nat (budB.eval m)) (.nat (witB.eval m)))
  have hcm_le : census A m ≤ maxC.eval m := (census_le_of_sparse hp m).trans (hmaxC_ge m)
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogbud : Nat.log2 (budB.eval m) ≤ budB.eval m := Nat.log2_le_self _
  have hlogwit : Nat.log2 (witB.eval m) ≤ witB.eval m := Nat.log2_le_self _
  have hlogmax : Nat.log2 (maxC.eval m) ≤ maxC.eval m := Nat.log2_le_self _
  have hcfg_sz : valSize cfg ≤ m + budB.eval m + witB.eval m + 10 := by
    simp only [cfg, valSize]; omega
  have hstep_ge : 120 * budB.eval m + 120 * witB.eval m + 120 * maxC.eval m + 120 * (m + 1) +
      120 * (natToWord verCode).length + 1200 ≤ stepB.eval m := by
    have ha1 := (((PolyBound.const 120).mul budB).add ((PolyBound.const 120).mul witB)).le_add
      (((PolyBound.const 120).mul maxC).add ((PolyBound.linear 120).add
        (PolyBound.const (120 * (natToWord verCode).length + 1200)))) m
    have ha2 := ((PolyBound.const 120).mul budB).le_add ((PolyBound.const 120).mul witB) m
    have ha3 := ((PolyBound.const 120).mul maxC).le_add
      ((PolyBound.linear 120).add (PolyBound.const (120 * (natToWord verCode).length + 1200))) m
    have ha4 := (PolyBound.linear 120).le_add (PolyBound.const (120 * (natToWord verCode).length + 1200)) m
    have hm1 := (PolyBound.const 120).eval_mul budB m
    have hm2 := (PolyBound.const 120).eval_mul witB m
    have hm3 := (PolyBound.const 120).eval_mul maxC m
    have hc120 : (PolyBound.const 120).eval m = 120 := by simp [PolyBound.const, PolyBound.eval]
    have hl120 : (PolyBound.linear 120).eval m = 120 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hcc : (PolyBound.const (120 * (natToWord verCode).length + 1200)).eval m =
        120 * (natToWord verCode).length + 1200 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [stepB]; rw [hc120] at hm1 hm2 hm3; omega
  have hstep : ∀ k < maxC.eval m,
      ∃ r, evalProg O (stepB.eval m) (npCenLoopStepProg verCode)
        (.pair (.pair (.nat k) (.nat (min k (census A m)))) cfg) =
        some (.done (.pair (.pair (.nat (k + 1)) (.nat (min (k + 1) (census A m)))) cfg), r) := by
    intro k hk
    set stVal := LutzVal.pair (.pair (.nat k) (.nat (min k (census A m)))) cfg
    have hlogk : Nat.log2 k ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hloga : Nat.log2 (min k (census A m)) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hloga1 : Nat.log2 (min k (census A m) + 1) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hl1 : Nat.log2 1 = 0 := by decide
    have hfst := evalProg_prim_spec O .fst stVal
    have hsnd := evalProg_prim_spec O .snd stVal
    simp only [stVal, evalPrim] at hfst hsnd
    obtain ⟨rk, hkP⟩ := evalProg_unPrim_spec (op := .fst) hfst
    obtain ⟨ra, haP⟩ := evalProg_unPrim_spec (op := .snd) hfst
    obtain ⟨rm, hmP⟩ := evalProg_unPrim_spec (op := .fst) hsnd
    obtain ⟨rc2, hc2P⟩ := evalProg_unPrim_spec (op := .snd) hsnd
    simp only [evalPrim, cfg] at hkP haP hmP hc2P
    obtain ⟨rbud, hbudP⟩ := evalProg_unPrim_spec (op := .fst) hc2P
    obtain ⟨rwit, hwitP⟩ := evalProg_unPrim_spec (op := .snd) hc2P
    simp only [evalPrim] at hbudP hwitP
    have h1c := evalProg_constVal_spec O (.nat 1) stVal
    have htc := evalProg_constVal_spec O (.bool true) stVal
    obtain ⟨rk1, hk1⟩ := evalProg_binPrim_spec (op := .natAdd) hkP h1c
    simp only [evalPrim] at hk1
    obtain ⟨rmw, hmw⟩ := evalProg_unPrim_spec (op := .natToWord) hmP
    obtain ⟨rk1w, hk1w⟩ := evalProg_unPrim_spec (op := .natToWord) hk1
    obtain ⟨rarg, harg⟩ := evalProg_binPrim_spec (op := .pairWordOp)
      (by simpa [evalPrim] using hmw) (by simpa [evalPrim] using hk1w)
    simp only [evalPrim] at harg
    obtain ⟨rsq, hsq⟩ := eval_satQueryBuildProg harg hbudP hwitP
    obtain ⟨rqw, hqw⟩ := evalProg_binPrim_spec (op := .wordCons) htc hsq
    simp only [evalPrim] at hqw
    have hq0 := evalProg_query_spec (joinOracle A satOracle) (true :: satQ m (k + 1))
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hqw hq0
    simp only [joinOracle] at hq
    have hlen_mw := hnatLen m
    have hlen_k1w := hnatLen (k + 1)
    have hsat_len : (satQ m (k + 1)).length ≤ 2 * (natToWord verCode).length +
        4 * (m + 1) + 2 * (k + 1) + 2 * budB.eval m + witB.eval m + 12 := by
      simp only [satQ, pairWord_length, List.length_replicate]; omega
    by_cases hlt : k + 1 ≤ census A m
    · have hst : satOracle (satQ m (k + 1)) = true := (hsatQ_iff m (k + 1) (by omega)).mpr hlt
      rw [hst] at hq
      have hmin_eq : min (k + 1) (census A m) = min k (census A m) + 1 := by omega
      obtain ⟨ra1, ha1⟩ := evalProg_binPrim_spec (op := .natAdd) haP h1c
      simp only [evalPrim] at ha1
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .comp (.prim .fst) (.prim .snd)) hq ha1
      obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hk1 hi
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hm1 hsnd
      rw [hmin_eq]
      exact ⟨_, by
        dsimp only [npCenLoopStepProg]
        exact evalProg_mono (g₂ := stepB.eval m) (by
          simp only [valSize, pairWord_length, List.length_cons, List.length_replicate, hl1]
            at hcfg_sz hsat_len ⊢; omega) hm2⟩
    · have hsf : satOracle (satQ m (k + 1)) = false :=
        Bool.eq_false_iff.mpr fun ht => hlt ((hsatQ_iff m (k + 1) (by omega)).mp ht)
      rw [hsf] at hq
      have hmin_eq : min (k + 1) (census A m) = min k (census A m) := by omega
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
        (T := .comp (.mkPair (.comp (.prim .fst) (.prim .snd)) (.constVal (.nat 1))) (.prim .natAdd)) hq haP
      obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hk1 hi
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hm1 hsnd
      rw [hmin_eq]
      exact ⟨_, by
        dsimp only [npCenLoopStepProg]
        exact evalProg_mono (g₂ := stepB.eval m) (by
          simp only [valSize, pairWord_length, List.length_cons, List.length_replicate, hl1]
            at hcfg_sz hsat_len ⊢; omega) hm2⟩
  have hiter : ∀ j ≤ maxC.eval m, ∀ k, k + j ≤ maxC.eval m →
      ∃ r, evalIter O (j * (stepB.eval m + 1)) j (npCenLoopStepProg verCode)
        (.pair (.pair (.nat k) (.nat (min k (census A m)))) cfg) =
        some (.done (.pair (.pair (.nat (k + j)) (.nat (min (k + j) (census A m)))) cfg), r) := by
    intro j
    induction j with
    | zero => intro _ k _; exact ⟨0, by simp [evalIter]⟩
    | succ j ih =>
      intro hj k hkj
      have hmul : (j + 1) * (stepB.eval m + 1) = (stepB.eval m + j * (stepB.eval m + 1)) + 1 := by ring
      obtain ⟨r1, h1⟩ := hstep k (by omega)
      have h1s := evalProg_shift (j * (stepB.eval m + 1)) h1
      have hlt := evalProg_rem_lt h1
      have hmin : min (r1 + j * (stepB.eval m + 1)) (stepB.eval m + j * (stepB.eval m + 1)) =
          r1 + j * (stepB.eval m + 1) := by omega
      obtain ⟨r2, h2⟩ := ih (by omega) (k + 1) (by omega)
      have h2s := evalIter_shift r1 h2
      have hcomm : j * (stepB.eval m + 1) + r1 = r1 + j * (stepB.eval m + 1) := Nat.add_comm _ _
      rw [hcomm] at h2s
      have hk1 : k + 1 + j = k + (j + 1) := by omega
      rw [hk1] at h2s
      exact ⟨r2 + r1, by rw [hmul]; simp only [evalIter, h1s, hmin, h2s]⟩
  obtain ⟨rit, hit⟩ := hiter (maxC.eval m) (le_refl _) 0 (by omega)
  simp only [Nat.zero_add, Nat.zero_min, Nat.min_eq_right hcm_le] at hit
  have hinit0 := evalProg_constVal_spec O (.pair (.nat 0) (.nat 0)) (.word (List.replicate m true))
  have hwl := evalProg_prim_spec O .wordLen (.word (List.replicate m true))
  simp only [evalPrim, List.length_replicate] at hwl
  obtain ⟨rb_ev, hb_ev⟩ := evalProg_polyEval_comp budB (le_refl m) hwl
  obtain ⟨rw_ev, hw_ev⟩ := evalProg_polyEval_comp witB (le_refl m) hwl
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hb_ev hw_ev
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hwl hm1
  obtain ⟨rin, hin⟩ := evalProg_mkPair_spec hinit0 hm2
  set initSt := LutzVal.pair (.pair (.nat 0) (.nat 0)) cfg
  have hsnd0 := evalProg_prim_spec O .snd initSt
  obtain ⟨rm0, hm0⟩ := evalProg_unPrim_spec (op := .fst) (by simpa [initSt, evalPrim] using hsnd0)
  obtain ⟨rcnt, hcnt⟩ := evalProg_polyEval_comp maxC (le_refl m) (by simpa [cfg, evalPrim] using hm0)
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcnt hit
  have hrf := evalProg_prim_spec O .fst (.pair (.pair (.nat (maxC.eval m)) (.nat (census A m))) cfg)
  have hrs := evalProg_prim_spec O .snd (.pair (.nat (maxC.eval m)) (.nat (census A m)))
  simp only [evalPrim] at hrf hrs
  obtain ⟨rext, hext⟩ := evalProg_comp_spec hrf hrs
  obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hin hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hc1 hext
  have hl0 : Nat.log2 0 = 0 := by decide
  have htot_ge : 4 * ((maxC.eval m + 2) * (stepB.eval m + 20) + polyCost.eval m) ≤ totB.eval m := by
    have hm1 := (((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).add polyCost).eval_mul
      (PolyBound.const 4) m
    have ha1 := ((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).le_add polyCost m
    have hm2 := (maxC.add (PolyBound.const 2)).eval_mul (stepB.add (PolyBound.const 20)) m
    have ha2 := maxC.le_add (PolyBound.const 2) m
    have ha3 := stepB.le_add (PolyBound.const 20) m
    have hc4 : (PolyBound.const 4).eval m = 4 := by simp [PolyBound.const, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval m = 2 := by simp [PolyBound.const, PolyBound.eval]
    have hc20 : (PolyBound.const 20).eval m = 20 := by simp [PolyBound.const, PolyBound.eval]
    have hmul : (maxC.eval m + 2) * (stepB.eval m + 20) ≤
        ((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).eval m := by
      rw [← hm2]; exact Nat.mul_le_mul (by rw [← hc2]; exact ha2) (by rw [← hc20]; exact ha3)
    have hfin4 : 4 * ((maxC.eval m + 2) * (stepB.eval m + 20) + polyCost.eval m) ≤
        ((((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).add polyCost).mul
          (PolyBound.const 4)).eval m := by
      rw [← hm1, hc4]
      have hcomm : 4 * ((maxC.eval m + 2) * (stepB.eval m + 20) + polyCost.eval m) =
          ((maxC.eval m + 2) * (stepB.eval m + 20) + polyCost.eval m) * 4 := Nat.mul_comm _ _
      rw [hcomm]; exact Nat.mul_le_mul_right 4 ((Nat.add_le_add_right hmul _).trans ha1)
    exact hfin4
  have hpc_ge : (budB.k + 2) ^ 2 * (m + 12) + (witB.k + 2) ^ 2 * (m + 12) +
      (maxC.k + 2) ^ 2 * (m + 12) + 8 * (Nat.log2 budB.c + 4) + 8 * (Nat.log2 witB.c + 4) +
      8 * (Nat.log2 maxC.c + 4) + 400 * (m + 1) ≤ polyCost.eval m := by
    have hm := (PolyBound.const (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400)).eval_mul (PolyBound.linear 20) m
    have hcc : (PolyBound.const (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400)).eval m =
      4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400 := by
      simp [PolyBound.const, PolyBound.eval]
    have hl20 : (PolyBound.linear 20).eval m = 20 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have h1 : (budB.k + 2) ^ 2 * (m + 12) ≤ 4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) := by
      have h := Nat.mul_le_mul_left ((budB.k + 2) ^ 2) (show m + 12 ≤ 80 * (m + 1) by omega)
      have heq : (budB.k + 2) ^ 2 * (80 * (m + 1)) = 4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) := by ring
      omega
    have h2 : (witB.k + 2) ^ 2 * (m + 12) ≤ 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) := by
      have h := Nat.mul_le_mul_left ((witB.k + 2) ^ 2) (show m + 12 ≤ 80 * (m + 1) by omega)
      have heq : (witB.k + 2) ^ 2 * (80 * (m + 1)) = 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) := by ring
      omega
    have h3 : (maxC.k + 2) ^ 2 * (m + 12) ≤ 4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) := by
      have h := Nat.mul_le_mul_left ((maxC.k + 2) ^ 2) (show m + 12 ≤ 80 * (m + 1) by omega)
      have heq : (maxC.k + 2) ^ 2 * (80 * (m + 1)) = 4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) := by ring
      omega
    have h4 : 8 * (Nat.log2 budB.c + 4) + 8 * (Nat.log2 witB.c + 4) + 8 * (Nat.log2 maxC.c + 4) ≤
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) := by
      have := Nat.le_mul_of_pos_right (16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12))
        (show 0 < 20 * (m + 1) by omega)
      omega
    have hr : (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400) * (20 * (m + 1)) =
        4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) + 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) +
        4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) +
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) +
        400 * (20 * (m + 1)) := by ring
    have hpc_eq : polyCost.eval m =
        4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) + 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) +
        4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) +
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) +
        400 * (20 * (m + 1)) := by
      dsimp only [polyCost]; rw [← hm, hcc, hl20, hr]
    linarith only [hpc_eq, h1, h2, h3, h4, Nat.zero_le m]
  have hlogc_m : Nat.log2 (census A m) ≤ maxC.eval m := (Nat.log2_le_self _).trans hcm_le
  have hstep_pos : stepB.eval m ≤ (maxC.eval m + 2) * (stepB.eval m + 20) := by
    have h1 : 1 * (stepB.eval m + 20) ≤ (maxC.eval m + 2) * (stepB.eval m + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hm_it : maxC.eval m * (stepB.eval m + 1) ≤ (maxC.eval m + 2) * (stepB.eval m + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hfin' := evalProg_mono (g₂ := totB.eval m) (by
    simp only [valSize, hl0] at hcfg_sz ⊢
    linarith only [htot_ge, hpc_ge, hstep_ge, hstep_pos, hm_it, hcfg_sz, hlogm, hlogbud, hlogwit,
      hlogmax, hlogc_m, Nat.zero_le m, Nat.zero_le (budB.eval m), Nat.zero_le (witB.eval m),
      Nat.zero_le (maxC.eval m), Nat.zero_le (natToWord verCode).length]) hfin
  unfold runNat runVal; dsimp only [progC]; rw [hfin']

/-- Every sparse language lies in `P/poly` (encoding the polynomial list of accepted strings
at each length `n` directly as the advice string `α_n`). -/
theorem lutz97_sparse_subset_ppoly {A : Lang} (hS : IsSparse A) : InPPoly A := by
  rcases hS with ⟨p, hp⟩
  let V : LutzProg :=
    .comp (.mkPair (.prim .fstWordOp) (.comp (.prim .sndWordOp) unpackWordChainProg)) (.prim .listMem)
  have hfreeV : isOracleFree V = true := by
    simp only [V, isOracleFree, isOracleFree_unpackWordChainProg, Bool.and_self]
  let aB : PolyBound := ((PolyBound.linear 2).add (PolyBound.const 2)).mul p
  let zB : PolyBound := ((PolyBound.linear 2).add aB).add (PolyBound.const 2)
  let tB : PolyBound := (PolyBound.const 120).mul ((zB.add (PolyBound.const 2)).mul (zB.add (PolyBound.const 2)))
  refine ⟨V, tB, aB, hfreeV, fun n => ?_⟩
  let S := (wordsOfLen n).filter A
  let α := encodeWordChain S
  have hα_le : α.length ≤ aB.eval n := by
    have h1 := encodeWordChain_length_le n S fun s hs => by
      have := (mem_wordsOfLen_iff n s).mp (List.mem_filter.mp hs).1; omega
    have hm := ((PolyBound.linear 2).add (PolyBound.const 2)).eval_mul p n
    have ha := (PolyBound.linear 2).le_add (PolyBound.const 2) n
    have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [aB]; rw [← hm]; exact h1.trans (Nat.mul_le_mul (by omega) (hp n))
  refine ⟨α, hα_le, fun x hxl => ?_⟩
  let z := pairWord x α
  have hz_le : z.length ≤ zB.eval n := by
    have ha1 := ((PolyBound.linear 2).add aB).le_add (PolyBound.const 2) n
    have ha2 := (PolyBound.linear 2).le_add aB n
    have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
    simp only [z, pairWord_length]; dsimp only [zB]; omega
  let O := totalOracle emptyOracle
  have hx := evalProg_prim_spec O .fstWordOp (.word z)
  have hα := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at hx hα
  obtain ⟨ru, hu⟩ := eval_unpackWordChainProg O α
  rw [decodeWordChain_encodeWordChain] at hu
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hα hu
  obtain ⟨rm, hm⟩ := evalProg_binPrim_spec (op := .listMem) hx hc
  have hmem_iff : (LutzVal.word x ∈ S.reverse.map LutzVal.word) ↔ A x = true := by
    simp only [S, List.mem_map, LutzVal.word.injEq, exists_eq_right, List.mem_reverse,
      List.mem_filter, mem_wordsOfLen_iff, hxl, true_and]
  have hval_S : valSize (.list (S.reverse.map LutzVal.word)) ≤ 2 * α.length + 2 := by
    simpa [α, decodeWordChain_encodeWordChain] using decodeWordChain_valSize_le α
  have htb_ge : 120 * (z.length + 2) ^ 2 ≤ tB.eval n := by
    have hm1 := (PolyBound.const 120).eval_mul ((zB.add (PolyBound.const 2)).mul (zB.add (PolyBound.const 2))) n
    have hm2 := (zB.add (PolyBound.const 2)).eval_mul (zB.add (PolyBound.const 2)) n
    have ha := zB.le_add (PolyBound.const 2) n
    have hc120 : (PolyBound.const 120).eval n = 120 := by simp [PolyBound.const, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 2 := by simp [PolyBound.const, PolyBound.eval]
    have hsq : (z.length + 2) ^ 2 ≤ ((zB.add (PolyBound.const 2)).eval n) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [tB]; rw [← hm1, hc120, ← hm2, ← sq]; exact Nat.mul_le_mul_left 120 hsq
  have hα_z : α.length ≤ z.length := by simp only [z, pairWord_length]; omega
  have hx_z : x.length ≤ z.length := by simp only [z, pairWord_length]; omega
  have hsq1 : (α.length + 1) ^ 2 ≤ (z.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin1 : z.length + 2 ≤ (z.length + 2) ^ 2 := Nat.le_self_pow (by decide) _
  have hm' := evalProg_mono (g₂ := tB.eval n) (by
    simp only [evalPrim, valSize] at hval_S ⊢; omega) hm
  have hdec : decide (LutzVal.word x ∈ S.reverse.map LutzVal.word) = A x := by
    cases hAx : A x with
    | true => exact decide_eq_true (hmem_iff.mpr hAx)
    | false => exact decide_eq_false fun h => by rw [hmem_iff.mp h] at hAx; cases hAx
  simp only [evalPrim, hdec] at hm'
  unfold runBool runVal; dsimp only [V]; rw [hm']

end PNP.Lutz97
