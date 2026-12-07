/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LS86SparsePHCollapseRelCore

/-!
# Tally-Oracle Positive Relativization and Sparse-Oracle Sharpness (Long–Selman 1986)

This module completes the formalization of Timothy J. Long and Alan L. Selman,
*"Relativizing complexity classes with sparse oracles"*, *Journal of the ACM* **33**(3):618–627
(July 1986), `doi:10.1145/5925.5938`:

1. **Deterministic Polynomial-Time Tally Table Construction (Section 1):** Constructs
   `tallyTableProg qb : OracleWordProg`, making exactly `qb(|x|) + 1` queries `1^0, ..., 1^{qb(|x|)}`
   in deterministic `P(T)`, and proves that for every tally oracle `T` any unrelativized
   `EvalTable` witness pulls back directly to `T` at every level `k ≥ 0` (with zero universal
   quantifier needed).
2. **Tally-Oracle Positive Relativization Theorems (Section 2 — Theorem 4.1):**
   - `long_selman_tally_P_eq_NP_iff`: `P = NP ↔ ∀ T tally, P(T) = NP(T)`.
   - `long_selman_tally_NP_eq_coNP_iff`: `NP = co-NP ↔ ∀ T tally, NP(T) = co-NP(T)`.
   - `long_selman_tally_sigma_eq_pi_iff`: for EVERY `k ≥ 1` (including `k = 1`),
     `Σ_k^P = Π_k^P ↔ ∀ T tally, Σ_k^P(T) = Π_k^P(T)`.
   - `long_selman_tally_ph_collapse_iff` and `long_selman_tally_P_eq_PH_iff`.
   - Concrete polynomial-depth alternating class `InAPTime` (`PSPACE` via CKS) with
     `long_selman_tally_P_eq_APTIME_iff`: `P = APTIME ↔ ∀ T tally, P(T) = APTIME(T)`.
3. **Sparse-Oracle Sharpness via Baker–Gill–Solovay Diagonalization (Section 3):**
   Proves countability of `OracleBoolProg` via an explicit injective `Nat.pair` encoding, constructs
   the stagewise diagonal oracle `bgsSparseOracle` with **at most one string per length `n`**
   (`census ≤ 1`, hence `IsSparse`), and proves unconditionally that
   `UnaryLang bgsSparseOracle ∈ NP(S) \ P(S)` (`exists_sparse_oracle_separating_P_NP`). This
   establishes why Long–Selman's sparse positive relativization requires `k ≥ 2` while tally
   oracles already work at `k = 1`.
4. **Kernel-Checked Finite Witnesses (`decide` / `rfl`, Section 4):** Concrete `m = 3` and `m = 4`
   finite sparse and tally oracles witnessing `tableSound`, `tableComplete`, `goodTableBool`,
   exact `substTableB` agreement, and deterministic `tallyTableProg` reconstruction.
-/

set_option autoImplicit false

namespace PNP.LS86TallyRelAndSparseSharpnessTheorem

open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsOfLen_length mem_wordsOfLen_iff
  wordsOfLen_nodup)
open PNP.LS86SparseTableOraclePHCore
open PNP.LS86SparsePHCollapseRelCore

/-! ## Section 1: Deterministic Polynomial-Time Tally Table Construction -/

/-- Deterministic polynomial-time oracle program querying `1^0, ..., 1^{qb(|x|)}` and returning
`encodeWordList (tallyTable T (qb.eval x.length))`. -/
def tallyTableProg (qb : PolyBound) : OracleWordProg :=
  .scanTally (.polyPad qb .id)

/-- Paired input-and-tally-table program `x ↦ pairWord x (encodeWordList (tallyTable T (qb |x|)))`. -/
def pairWithTallyTableProg (qb : PolyBound) : OracleWordProg :=
  .pair .id (tallyTableProg qb)

/-- Exact evaluation of `tallyTableProg qb` on input `x` with oracle `T`. -/
@[simp] theorem evalW_tallyTableProg (qb : PolyBound) (T : Oracle) (x : Word) :
    evalW (tallyTableProg qb) T x = encodeWordList (tallyTable T (qb.eval x.length)) := by
  simp [tallyTableProg, evalW]

/-- Exact evaluation of `pairWithTallyTableProg qb` on input `x` with oracle `T`. -/
@[simp] theorem evalW_pairWithTallyTableProg (qb : PolyBound) (T : Oracle) (x : Word) :
    evalW (pairWithTallyTableProg qb) T x =
      pairWord x (encodeWordList (tallyTable T (qb.eval x.length))) := by
  simp [pairWithTallyTableProg, evalW]

/-- `tallyTableProg qb` issues exactly `qb.eval x.length + 1` queries, namely `1^0, ..., 1^{qb(|x|)}`. -/
theorem queriesW_tallyTableProg (qb : PolyBound) (T : Oracle) (x : Word) :
    queriesW (tallyTableProg qb) T x =
      (List.range (qb.eval x.length + 1)).map (fun i => List.replicate i true) := by
  simp [tallyTableProg, queriesW, evalW]

/-- Exact query-count bound for `tallyTableProg qb`: `qb.eval x.length + 1` queries. -/
theorem queriesW_tallyTableProg_length (qb : PolyBound) (T : Oracle) (x : Word) :
    (queriesW (tallyTableProg qb) T x).length = qb.eval x.length + 1 := by
  simp [queriesW_tallyTableProg]

/-- For a tally oracle `T`, any unrelativized `EvalTable` witness `E` matching `L` equals `L`
when composed with `pairWithTallyTableProg qb`. -/
theorem evalTable_tally_eq {T : Oracle} (hT : IsTally T) {L E : Word → Bool} {qb : PolyBound}
    (hEval : IsEvalTable T L qb E) (x : Word) :
    E (evalW (pairWithTallyTableProg qb) T x) = L x := by
  rw [evalW_pairWithTallyTableProg]
  exact hEval x (tallyTable T (qb.eval x.length)) (tableExact_tallyTable hT (qb.eval x.length))

/-- Tally pullback for `InP`: if `E ∈ P(∅)` evaluates `L` via `IsEvalTable T L qb E` and `T` is
tally, then `L ∈ P(T)`. -/
theorem evalTable_tally_pullback_P {T : Oracle} (hT : IsTally T) {L E : Word → Bool}
    {qb : PolyBound} (hEval : IsEvalTable T L qb E) (hE : InP emptyOracle E) :
    InP T L := by
  have hET : InP T E := inP_empty_to_oracle hE T
  have hPre : InP T (fun x => E (evalW (pairWithTallyTableProg qb) T x)) :=
    inP_precomp hET (pairWithTallyTableProg qb)
  have hEq : (fun x => E (evalW (pairWithTallyTableProg qb) T x)) = L :=
    funext (evalTable_tally_eq hT hEval)
  exact hEq ▸ hPre

/-- Tally pullback for `Σ_k^P`: if `E ∈ Σ_k^P(∅)` evaluates `L` via `IsEvalTable T L qb E` and
`T` is tally, then `L ∈ Σ_k^P(T)`. -/
theorem evalTable_tally_pullback_SigmaP {k : Nat} {T : Oracle} (hT : IsTally T)
    {L E : Word → Bool} {qb : PolyBound} (hEval : IsEvalTable T L qb E)
    (hE : InSigmaP k emptyOracle E) :
    InSigmaP k T L := by
  have hET : InSigmaP k T E := inSigmaP_empty_to_oracle hE T
  have hPre : InSigmaP k T (fun x => E (evalW (pairWithTallyTableProg qb) T x)) :=
    inSigmaP_precomp hET (pairWithTallyTableProg qb)
  have hEq : (fun x => E (evalW (pairWithTallyTableProg qb) T x)) = L :=
    funext (evalTable_tally_eq hT hEval)
  exact hEq ▸ hPre

/-- Tally pullback for `Π_k^P`: if `E ∈ Π_k^P(∅)` evaluates `L` via `IsEvalTable T L qb E` and
`T` is tally, then `L ∈ Π_k^P(T)`. -/
theorem evalTable_tally_pullback_PiP {k : Nat} {T : Oracle} (hT : IsTally T)
    {L E : Word → Bool} {qb : PolyBound} (hEval : IsEvalTable T L qb E)
    (hE : InPiP k emptyOracle E) :
    InPiP k T L := by
  have hET : InPiP k T E := inPiP_empty_to_oracle hE T
  have hPre : InPiP k T (fun x => E (evalW (pairWithTallyTableProg qb) T x)) :=
    inPiP_precomp hET (pairWithTallyTableProg qb)
  have hEq : (fun x => E (evalW (pairWithTallyTableProg qb) T x)) = L :=
    funext (evalTable_tally_eq hT hEval)
  exact hEq ▸ hPre

/-! ## Section 2: Tally-Oracle Positive Relativization Theorems (Long–Selman Theorem 4.1) -/

/-- **Flagship Theorem 2a (Long–Selman 1986, Theorem 4.1 — `P = NP`):**
`P = NP` holds unrelativized if and only if `P(T) = NP(T)` for every tally oracle `T`. -/
theorem long_selman_tally_P_eq_NP_iff :
    (∀ L : Word → Bool, InNP emptyOracle L → InP emptyOracle L) ↔
      (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InNP T L → InP T L) := by
  constructor
  · intro hPNP T hT L hL
    rcases evalTable_mem_unrel_SigmaP hL with ⟨qb, E, hENP, hEval⟩
    exact evalTable_tally_pullback_P hT hEval (hPNP E hENP)
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-- **Flagship Theorem 2b (Long–Selman 1986, Theorem 4.1 — `NP = co-NP`):**
`NP = co-NP` holds unrelativized if and only if `NP(T) = co-NP(T)` for every tally oracle `T`. -/
theorem long_selman_tally_NP_eq_coNP_iff :
    (∀ L : Word → Bool, InNP emptyOracle L ↔ InCoNP emptyOracle L) ↔
      (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InNP T L ↔ InCoNP T L) := by
  constructor
  · intro hEq T hT L
    constructor
    · intro hL
      rcases evalTable_mem_unrel_SigmaP hL with ⟨qb, E, hES, hEval⟩
      exact evalTable_tally_pullback_PiP hT hEval ((hEq E).mp hES)
    · intro hL
      rcases evalTable_mem_unrel_PiP hL with ⟨qb, E, hEP, hEval⟩
      exact evalTable_tally_pullback_SigmaP hT hEval ((hEq E).mpr hEP)
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-- **Flagship Theorem 2c (Long–Selman 1986 — All Levels `k ≥ 1` for Tally Oracles):**
For every `k ≥ 1` (including `k = 1`), `Σ_k^P = Π_k^P` holds unrelativized if and only if
`Σ_k^P(T) = Π_k^P(T)` holds relative to every tally oracle `T`. -/
theorem long_selman_tally_sigma_eq_pi_iff {k : Nat} (_hk : 1 ≤ k) :
    (∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L) ↔
      (∀ T : Oracle, IsTally T →
        ∀ L : Word → Bool, InSigmaP k T L ↔ InPiP k T L) := by
  constructor
  · intro hEq T hT L
    constructor
    · intro hL
      rcases evalTable_mem_unrel_SigmaP hL with ⟨qb, E, hES, hEval⟩
      exact evalTable_tally_pullback_PiP hT hEval ((hEq E).mp hES)
    · intro hL
      rcases evalTable_mem_unrel_PiP hL with ⟨qb, E, hEP, hEval⟩
      exact evalTable_tally_pullback_SigmaP hT hEval ((hEq E).mpr hEP)
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-- Tally-oracle positive relativization of `PH = Σ_k^P` for every `k ≥ 1` (including `k = 1`). -/
theorem long_selman_tally_ph_collapse_iff {k : Nat} (hk : 1 ≤ k) :
    (∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L) ↔
      (∀ T : Oracle, IsTally T →
        ∀ L : Word → Bool, InPH T L → InSigmaP k T L) := by
  constructor
  · intro hPH T hT
    have hEqEmpty := (ph_collapse_iff_sigma_eq_pi hk emptyOracle).mp hPH
    have hEqT := (long_selman_tally_sigma_eq_pi_iff hk).mp hEqEmpty T hT
    exact (ph_collapse_iff_sigma_eq_pi hk T).mpr hEqT
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-- Tally-oracle positive relativization of `P = PH`: `P = PH ↔ ∀ T tally, P(T) = PH(T)`. -/
theorem long_selman_tally_P_eq_PH_iff :
    (∀ L : Word → Bool, InPH emptyOracle L → InP emptyOracle L) ↔
      (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InPH T L → InP T L) := by
  constructor
  · intro hPPH T hT L ⟨k, hLk⟩
    rcases evalTable_mem_unrel_SigmaP hLk with ⟨qb, E, hES, hEval⟩
    exact evalTable_tally_pullback_P hT hEval (hPPH E ⟨k, hES⟩)
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-! ### Polynomial-Depth Alternating Time (`InAPTime`, `PSPACE` Regime) & Tally Transfer -/

/-- Binary alternating quantifier-tree evaluator of depth `r` over leaf verifier `p`:
`ex = true` evaluates `∃ b : Bool`, `ex = false` evaluates `∀ b : Bool`, accumulating `acc`. -/
def evalAltTree (p : OracleBoolProg) (A : Oracle) (x : Word) :
    Nat → Bool → Word → Bool
  | 0, _, acc => evalB p A (pairWord x acc)
  | r + 1, true, acc =>
      evalAltTree p A x r false (false :: acc) || evalAltTree p A x r false (true :: acc)
  | r + 1, false, acc =>
      evalAltTree p A x r true (false :: acc) && evalAltTree p A x r true (true :: acc)

/-- Relativized polynomial-depth alternating time `APTIME(A)` (matching `PSPACE(A)`): depth is
computed by a uniform polynomial-time oracle program `df`, and leaves are checked by `p`. -/
def InAPTime (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (df : OracleWordProg),
    ∀ x : Word, evalAltTree p A x (evalW df A x).length true [] = L x

private theorem evalAltTree_substTable_eq (p : OracleBoolProg) (A : Oracle) (x : Word)
    (T : List Word) (m : Nat) (hT : tableExact A m T) :
    ∀ (r : Nat) (ex : Bool) (acc : Word),
      (qBoundB p).eval (2 * x.length + (acc.length + r) + 1) ≤ m →
      evalAltTree (.bComp (substTableB p)
        (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id))))
        emptyOracle (pairWord x (encodeWordList T)) r ex acc =
        evalAltTree p A x r ex acc
  | 0, _, acc, hle => by
      simp only [evalAltTree, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some]
      have hlen : (pairWord x acc).length = 2 * x.length + (acc.length + 0) + 1 := by
        simp [pairWord_length]
      have hsub : tableExact A ((qBoundB p).eval (pairWord x acc).length) T :=
        tableExact_of_le (hlen ▸ hle) hT
      exact eval_substTable_eq p A (pairWord x acc) T hsub
  | r + 1, true, acc, hle => by
      have hstep : acc.length + 1 + r = acc.length + (r + 1) := by omega
      have h0 := evalAltTree_substTable_eq p A x T m hT r false (false :: acc)
        (by simpa [List.length_cons, hstep] using hle)
      have h1 := evalAltTree_substTable_eq p A x T m hT r false (true :: acc)
        (by simpa [List.length_cons, hstep] using hle)
      simp only [evalAltTree, h0, h1]
  | r + 1, false, acc, hle => by
      have hstep : acc.length + 1 + r = acc.length + (r + 1) := by omega
      have h0 := evalAltTree_substTable_eq p A x T m hT r true (false :: acc)
        (by simpa [List.length_cons, hstep] using hle)
      have h1 := evalAltTree_substTable_eq p A x T m hT r true (true :: acc)
        (by simpa [List.length_cons, hstep] using hle)
      simp only [evalAltTree, h0, h1]

/-- Unrelativized table-evaluation compilation for `InAPTime T`. -/
theorem evalTable_mem_unrel_APTime {S : Oracle} {L : Word → Bool} (h : InAPTime S L) :
    ∃ (qb : PolyBound) (E : Word → Bool),
      InAPTime emptyOracle E ∧ IsEvalTable S L qb E := by
  rcases h with ⟨p, df, hspec⟩
  let argBound : PolyBound :=
    ((PolyBound.const 2).mul (PolyBound.linear 1 0)).add ((outLenBound df).add (PolyBound.const 1))
  let qb : PolyBound := (qBoundW df).maxB ((qBoundB p).comp argBound)
  let pTab : OracleBoolProg :=
    .bComp (substTableB p) (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
  let dfTab : OracleWordProg := substTableW df
  let E : Word → Bool := fun u =>
    evalAltTree pTab emptyOracle u (evalW dfTab emptyOracle u).length true []
  refine ⟨qb, E, ⟨pTab, dfTab, fun _ => rfl⟩, fun x T hT => ?_⟩
  have hdf : evalW dfTab emptyOracle (pairWord x (encodeWordList T)) = evalW df S x := by
    apply evalW_substTable_of_agree df S emptyOracle x T
    intro q hq
    have hqlen : q.length ≤ qb.eval x.length :=
      le_trans ((prog_poly_bounds_W df S x).2.2.2 q hq) (PolyBound.eval_maxB_left _ _ _)
    cases hSq : S q with
    | true => simp [(tableExact_mem_iff hT hqlen).mpr hSq]
    | false =>
        have hnm : q ∉ T := fun hm => by
          have ht := (tableExact_mem_iff hT hqlen).mp hm
          rw [hSq] at ht; cases ht
        simp [hnm]
  have harg : 2 * x.length + (0 + (evalW df S x).length) + 1 ≤ argBound.eval x.length := by
    have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul (PolyBound.linear 1 0))
      ((outLenBound df).add (PolyBound.const 1)) x.length
    have hb := PolyBound.eval_add_ge (outLenBound df) (PolyBound.const 1) x.length
    have hc := PolyBound.eval_mul_eq (PolyBound.const 2) (PolyBound.linear 1 0) x.length
    have hd := PolyBound.linear_ge 1 0 x.length
    have ho := (prog_poly_bounds_W df S x).1
    simp only [argBound, PolyBound.eval_const] at ha hb hc hd ⊢
    omega
  have hqle : (qBoundB p).eval (2 * x.length + (0 + (evalW df S x).length) + 1) ≤
      qb.eval x.length :=
    le_trans ((qBoundB p).mono harg)
      (le_trans (PolyBound.eval_comp_ge (qBoundB p) argBound x.length)
        (PolyBound.eval_maxB_right _ _ _))
  simp only [E, hdf]
  exact (evalAltTree_substTable_eq p S x T (qb.eval x.length) hT
    (evalW df S x).length true [] hqle).trans (hspec x)

/-- Tally-oracle positive relativization for polynomial-depth alternating time `APTIME`:
`P = APTIME ↔ ∀ T tally, P(T) = APTIME(T)`. -/
theorem long_selman_tally_P_eq_APTIME_iff :
    (∀ L : Word → Bool, InAPTime emptyOracle L → InP emptyOracle L) ↔
      (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InAPTime T L → InP T L) := by
  constructor
  · intro hPA T hT L hL
    rcases evalTable_mem_unrel_APTime hL with ⟨qb, E, hEA, hEval⟩
    exact evalTable_tally_pullback_P hT hEval (hPA E hEA)
  · intro hAll
    exact hAll emptyOracle isTally_emptyOracle

/-! ## Section 3: Sparse-Oracle Sharpness via Baker–Gill–Solovay Diagonalization -/

/-- Injective encoding of a binary word into `Nat`. -/
def encWord : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encWord bs) + 1

/-- `encWord` is injective. -/
theorem encWord_injective : Function.Injective encWord := by
  intro w₁
  induction w₁ with
  | nil =>
      intro w₂ h
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp [encWord] at h
  | cons b₁ bs₁ ih =>
      intro w₂ h
      cases w₂ with
      | nil => simp [encWord] at h
      | cons b₂ bs₂ =>
          simp only [encWord, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
          rcases h with ⟨hb, hbs⟩
          have hbeq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
          rw [hbeq, ih hbs]

/-- Injective encoding of a `PolyBound` into `Nat`. -/
def encPolyBound (pb : PolyBound) : Nat :=
  Nat.pair pb.coeff pb.deg

/-- `encPolyBound` is injective. -/
theorem encPolyBound_injective : Function.Injective encPolyBound := by
  rintro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
  simp only [encPolyBound, Nat.pair_eq_pair] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

mutual
  /-- Injective Gödel numbering of word-valued oracle programs. -/
  def encW : OracleWordProg → Nat
    | .id => Nat.pair 0 0
    | .const w => Nat.pair 1 (encWord w)
    | .fst f => Nat.pair 2 (encW f)
    | .snd f => Nat.pair 3 (encW f)
    | .pair f g => Nat.pair 4 (Nat.pair (encW f) (encW g))
    | .comp f g => Nat.pair 5 (Nat.pair (encW f) (encW g))
    | .ite b t e => Nat.pair 6 (Nat.pair (encB b) (Nat.pair (encW t) (encW e)))
    | .polyPad pb f => Nat.pair 7 (Nat.pair (encPolyBound pb) (encW f))
    | .scanTally f => Nat.pair 8 (encW f)
    | .scanTallyFromTable f t => Nat.pair 9 (Nat.pair (encW f) (encW t))

  /-- Injective Gödel numbering of Boolean-valued oracle programs. -/
  def encB : OracleBoolProg → Nat
    | .bConst b => Nat.pair 0 (if b then 1 else 0)
    | .bNot p => Nat.pair 1 (encB p)
    | .bAnd p q => Nat.pair 2 (Nat.pair (encB p) (encB q))
    | .bOr p q => Nat.pair 3 (Nat.pair (encB p) (encB q))
    | .bEq f g => Nat.pair 4 (Nat.pair (encW f) (encW g))
    | .bIsPair f => Nat.pair 5 (encW f)
    | .bLenLe f pb g => Nat.pair 6 (Nat.pair (encW f) (Nat.pair (encPolyBound pb) (encW g)))
    | .bLenEq f g => Nat.pair 7 (Nat.pair (encW f) (encW g))
    | .bAllTrue f => Nat.pair 8 (encW f)
    | .bQuery f => Nat.pair 9 (encW f)
    | .bMemTable w t => Nat.pair 10 (Nat.pair (encW w) (encW t))
    | .bTableSound t => Nat.pair 11 (encW t)
    | .bTableSubset t₁ t₂ => Nat.pair 12 (Nat.pair (encW t₁) (encW t₂))
    | .bComp p f => Nat.pair 13 (Nat.pair (encB p) (encW f))
end

mutual
  /-- Injectivity of `encW`. -/
  theorem encW_injective : ∀ f₁ f₂ : OracleWordProg, encW f₁ = encW f₂ → f₁ = f₂
    | .id, f₂, h => by cases f₂ <;> simp [encW] at h; rfl
    | .const w₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg OracleWordProg.const (encWord_injective h)
    | .fst f₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg OracleWordProg.fst (encW_injective _ _ h)
    | .snd f₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg OracleWordProg.snd (encW_injective _ _ h)
    | .pair f₁ g₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg₂ OracleWordProg.pair (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .comp f₁ g₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg₂ OracleWordProg.comp (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .ite b₁ t₁ e₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        rw [encB_injective _ _ h.1, encW_injective _ _ h.2.1, encW_injective _ _ h.2.2]
    | .polyPad pb₁ f₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg₂ OracleWordProg.polyPad (encPolyBound_injective h.1)
          (encW_injective _ _ h.2)
    | .scanTally f₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg OracleWordProg.scanTally (encW_injective _ _ h)
    | .scanTallyFromTable f₁ t₁, f₂, h => by
        cases f₂ <;> simp [encW] at h
        exact congrArg₂ OracleWordProg.scanTallyFromTable
          (encW_injective _ _ h.1) (encW_injective _ _ h.2)

  /-- Injectivity of `encB`. -/
  theorem encB_injective : ∀ p₁ p₂ : OracleBoolProg, encB p₁ = encB p₂ → p₁ = p₂
    | .bConst b₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        rename_i b₂
        cases b₁ <;> cases b₂ <;> simp_all
    | .bNot p₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg OracleBoolProg.bNot (encB_injective _ _ h)
    | .bAnd p₁ q₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bAnd (encB_injective _ _ h.1) (encB_injective _ _ h.2)
    | .bOr p₁ q₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bOr (encB_injective _ _ h.1) (encB_injective _ _ h.2)
    | .bEq f₁ g₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bEq (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .bIsPair f₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg OracleBoolProg.bIsPair (encW_injective _ _ h)
    | .bLenLe f₁ pb₁ g₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        rw [encW_injective _ _ h.1, encPolyBound_injective h.2.1, encW_injective _ _ h.2.2]
    | .bLenEq f₁ g₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bLenEq (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .bAllTrue f₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg OracleBoolProg.bAllTrue (encW_injective _ _ h)
    | .bQuery f₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg OracleBoolProg.bQuery (encW_injective _ _ h)
    | .bMemTable w₁ t₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bMemTable (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .bTableSound t₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg OracleBoolProg.bTableSound (encW_injective _ _ h)
    | .bTableSubset t₁ u₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bTableSubset
          (encW_injective _ _ h.1) (encW_injective _ _ h.2)
    | .bComp p₁ f₁, p₂, h => by
        cases p₂ <;> simp [encB] at h
        exact congrArg₂ OracleBoolProg.bComp (encB_injective _ _ h.1) (encW_injective _ _ h.2)
end

/-- `OracleBoolProg` is countable, hence admits a surjection from `Nat`. -/
theorem exists_surjective_oracleBoolProg :
    ∃ enum : Nat → OracleBoolProg, Function.Surjective enum := by
  have : Countable OracleBoolProg := Function.Injective.countable encB_injective
  have : Nonempty OracleBoolProg := ⟨.bConst false⟩
  exact exists_surjective_nat OracleBoolProg

/-- Classic Baker–Gill–Solovay unary test language `L(A) = { 1^n | ∃ w ∈ {0,1}^n, A w = true }`. -/
def UnaryLang (A : Oracle) (x : Word) : Bool :=
  x.all (· == true) && (wordsOfLen x.length).any A

/-- For every oracle `A`, `UnaryLang A` lies in `NP(A) = Σ_1^P(A)`. -/
theorem unaryLang_inNP (A : Oracle) : InNP A (UnaryLang A) := by
  let vProg : OracleBoolProg :=
    .bAnd (.bAllTrue (.fst .id)) (.bAnd (.bLenEq (.snd .id) (.fst .id)) (.bQuery (.snd .id)))
  refine ⟨PolyBound.linear 1 0, fun z => evalB vProg A z, ⟨vProg, fun _ => rfl⟩, fun x => ?_⟩
  simp only [UnaryLang, Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen_iff,
    vProg, evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some, beq_iff_eq]
  constructor
  · rintro ⟨hall, w, hlen, hAw⟩
    refine ⟨w, ?_, hall, hlen, hAw⟩
    have hlin := PolyBound.linear_ge 1 0 x.length
    omega
  · rintro ⟨w, _, hall, hlen, hAw⟩
    exact ⟨hall, w, hlen, hAw⟩

/-- Explicit computable length `n ≥ m` at which `p.eval n < 2 ^ n`. -/
def beatLen (p : PolyBound) (m : Nat) : Nat :=
  (p.deg + 1) * max (max (max p.coeff (p.deg + 2)) m) 5

private theorem sq_lt_two_pow_ge5 : ∀ k : Nat, 5 ≤ k → k * k < 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | k + 6, _ => by
      have ih := sq_lt_two_pow_ge5 (k + 5) (by omega)
      have h2 : (k + 6) * (k + 6) < 2 * ((k + 5) * (k + 5)) := by nlinarith
      calc (k + 6) * (k + 6) < 2 * ((k + 5) * (k + 5)) := h2
        _ < 2 * 2 ^ (k + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (k + 6) := by rw [Nat.mul_comm, ← pow_succ]

/-- `beatLen p m` satisfies `m ≤ beatLen p m` and `p.eval (beatLen p m) < 2 ^ (beatLen p m)`. -/
theorem beatLen_spec (p : PolyBound) (m : Nat) :
    m ≤ beatLen p m ∧ p.eval (beatLen p m) < 2 ^ beatLen p m := by
  unfold beatLen
  let k := max (max (max p.coeff (p.deg + 2)) m) 5
  have hk5 : 5 ≤ k := le_max_right _ _
  have hkm : m ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkc : p.coeff ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hkd : p.deg + 2 ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsq : k * k < 2 ^ k := sq_lt_two_pow_ge5 k hk5
  have hc_lt : p.coeff < 2 ^ k := by nlinarith
  have hbase : (p.deg + 1) * k + 1 ≤ 2 ^ k := by nlinarith
  refine ⟨by change m ≤ (p.deg + 1) * k; nlinarith, ?_⟩
  simp only [PolyBound.eval]
  have hpow : ((p.deg + 1) * k + 1) ^ p.deg ≤ (2 ^ k) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  have hpos : 0 < (2 ^ k) ^ p.deg := Nat.pow_pos (Nat.pow_pos (by decide))
  calc p.coeff * ((p.deg + 1) * k + 1) ^ p.deg
      ≤ p.coeff * (2 ^ k) ^ p.deg := Nat.mul_le_mul_left _ hpow
    _ < 2 ^ k * (2 ^ k) ^ p.deg := Nat.mul_lt_mul_of_pos_right hc_lt hpos
    _ = (2 ^ k) ^ (p.deg + 1) := by rw [pow_succ, Nat.mul_comm]
    _ = 2 ^ ((p.deg + 1) * k) := by rw [← pow_mul, Nat.mul_comm]

/-- First word of length `n` absent from `qs`. -/
def firstUnqueried (n : Nat) (qs : List Word) : Word :=
  ((wordsOfLen n).find? (fun w => !decide (w ∈ qs))).getD (List.replicate n false)

/-- Pigeonhole witness: whenever `qs.length < 2 ^ n`, `firstUnqueried n qs` has length `n` and
does not belong to `qs`. -/
theorem firstUnqueried_spec {n : Nat} {qs : List Word} (hlt : qs.length < 2 ^ n) :
    (firstUnqueried n qs).length = n ∧ firstUnqueried n qs ∉ qs := by
  have hex : ∃ w ∈ wordsOfLen n, !decide (w ∈ qs) = true := by
    by_contra hall
    have hsub : (wordsOfLen n).toFinset ⊆ qs.toFinset := by
      intro w hw
      have hwm : w ∈ wordsOfLen n := List.mem_toFinset.mp hw
      have hq : w ∈ qs := by
        by_contra hnq
        exact hall ⟨w, hwm, by rw [decide_eq_false hnq]; rfl⟩
      exact List.mem_toFinset.mpr hq
    have hcard : (wordsOfLen n).toFinset.card ≤ qs.toFinset.card := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (wordsOfLen_nodup n), wordsOfLen_length] at hcard
    have hqle := List.toFinset_card_le qs
    omega
  cases hf : (wordsOfLen n).find? (fun w => !decide (w ∈ qs)) with
  | none =>
      exfalso
      rcases hex with ⟨w, hw, hpred⟩
      have hnone := List.find?_eq_none.mp hf w hw
      simp [hnone] at hpred
  | some w =>
      rcases List.find?_eq_some_iff_append.mp hf with ⟨hpred, as, bs, happ, _⟩
      have hwm : w ∈ wordsOfLen n := by rw [happ]; simp
      simp only [firstUnqueried, hf, Option.getD_some]
      exact ⟨(mem_wordsOfLen_iff n w).mp hwm, by simpa using hpred⟩

/-- Stagewise Baker–Gill–Solovay diagonal state `(bound_e, active_e)`: `active_e` holds all oracle
strings added before stage `e` (all of length `< bound_e`, at most one per length). -/
def bgsState (enum : Nat → OracleBoolProg) : Nat → Nat × List Word
  | 0 => (0, [])
  | e + 1 =>
      let (bound, active) := bgsState enum e
      let p := enum e
      let n := beatLen (stepBoundB p) bound
      let O : Oracle := fun w => decide (w ∈ active)
      let x := List.replicate n true
      let b := evalB p O x
      let qs := queriesB p O x
      let active' := if b then active else firstUnqueried n qs :: active
      let bound' := max (n + 1) ((qBoundB p).eval n + 1)
      (bound', active')

/-- Stage length `n_e` chosen at stage `e`. -/
def bgsStageLen (enum : Nat → OracleBoolProg) (e : Nat) : Nat :=
  beatLen (stepBoundB (enum e)) (bgsState enum e).1

/-- Finite stage-`e` oracle `O_e`. -/
def bgsStageOracle (enum : Nat → OracleBoolProg) (e : Nat) : Oracle :=
  fun w => decide (w ∈ (bgsState enum e).2)

/-- Limit diagonal oracle `S_bgs`: `w ∈ S_bgs ↔ w ∈ (bgsState enum (w.length + 1)).2`. -/
def bgsSparseOracle (enum : Nat → OracleBoolProg) : Oracle :=
  fun w => decide (w ∈ (bgsState enum (w.length + 1)).2)

/-- First projection of `bgsState enum (e + 1)`. -/
theorem bgsState_succ_fst (enum : Nat → OracleBoolProg) (e : Nat) :
    (bgsState enum (e + 1)).1 =
      max (bgsStageLen enum e + 1) ((qBoundB (enum e)).eval (bgsStageLen enum e) + 1) := rfl

/-- Second projection of `bgsState enum (e + 1)`. -/
theorem bgsState_succ_snd (enum : Nat → OracleBoolProg) (e : Nat) :
    (bgsState enum (e + 1)).2 =
      if evalB (enum e) (bgsStageOracle enum e) (List.replicate (bgsStageLen enum e) true) then
        (bgsState enum e).2
      else
        firstUnqueried (bgsStageLen enum e)
          (queriesB (enum e) (bgsStageOracle enum e) (List.replicate (bgsStageLen enum e) true)) ::
          (bgsState enum e).2 := rfl

private theorem bgsState_invariants (enum : Nat → OracleBoolProg) :
    ∀ e : Nat,
      e ≤ (bgsState enum e).1 ∧
      (∀ w ∈ (bgsState enum e).2, w.length < (bgsState enum e).1) ∧
      (∀ u ∈ (bgsState enum e).2, ∀ v ∈ (bgsState enum e).2, u.length = v.length → u = v)
  | 0 => ⟨Nat.le_refl 0, (fun _ h => by cases h), (fun _ h _ _ _ => by cases h)⟩
  | e + 1 => by
      rcases bgsState_invariants enum e with ⟨he, hlt, huniq⟩
      have hn_spec := beatLen_spec (stepBoundB (enum e)) (bgsState enum e).1
      have hn_ge : (bgsState enum e).1 ≤ bgsStageLen enum e := hn_spec.1
      have hq_lt :
          (queriesB (enum e) (bgsStageOracle enum e)
            (List.replicate (bgsStageLen enum e) true)).length < 2 ^ bgsStageLen enum e := by
        have hpb := prog_poly_bounds_B (enum e) (bgsStageOracle enum e)
          (List.replicate (bgsStageLen enum e) true)
        have h1 : (queriesB (enum e) (bgsStageOracle enum e)
            (List.replicate (bgsStageLen enum e) true)).length ≤
            (stepBoundB (enum e)).eval (bgsStageLen enum e) := by
          simpa [List.length_replicate] using le_trans hpb.2.1 hpb.1
        exact lt_of_le_of_lt h1 hn_spec.2
      have hfu := firstUnqueried_spec hq_lt
      have hbound_ge : bgsStageLen enum e + 1 ≤ (bgsState enum (e + 1)).1 := by
        rw [bgsState_succ_fst]
        exact le_max_left _ _
      refine ⟨by omega, ?_, ?_⟩
      · intro w hw
        rw [bgsState_succ_snd] at hw
        split_ifs at hw with hb
        · exact lt_of_lt_of_le (hlt w hw) (by omega)
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact lt_of_eq_of_lt hfu.1 (by omega)
          · exact lt_of_lt_of_le (hlt w hw') (by omega)
      · intro u hu v hv hlen
        rw [bgsState_succ_snd] at hu hv
        split_ifs at hu hv with hb
        · exact huniq u hu v hv hlen
        · rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
          · rfl
          · exfalso
            have hvlt := hlt v hv'
            have hfu1 := hfu.1
            omega
          · exfalso
            have hult := hlt u hu'
            have hfu1 := hfu.1
            omega
          · exact huniq u hu' v hv' hlen

private theorem bgsState_bound_mono (enum : Nat → OracleBoolProg) {e₁ e₂ : Nat} (hle : e₁ ≤ e₂) :
    (bgsState enum e₁).1 ≤ (bgsState enum e₂).1 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rename_i m _
      have hstep : (bgsState enum m).1 ≤ (bgsState enum (m + 1)).1 := by
        simp only [bgsState]
        have hn := (beatLen_spec (stepBoundB (enum m)) (bgsState enum m).1).1
        have hm : beatLen (stepBoundB (enum m)) (bgsState enum m).1 + 1 ≤
            max (beatLen (stepBoundB (enum m)) (bgsState enum m).1 + 1)
              ((qBoundB (enum m)).eval (beatLen (stepBoundB (enum m)) (bgsState enum m).1) + 1) :=
          le_max_left _ _
        omega
      exact le_trans ih hstep

private theorem bgsState_active_mono (enum : Nat → OracleBoolProg) {e₁ e₂ : Nat} (hle : e₁ ≤ e₂)
    {w : Word} (hw : w ∈ (bgsState enum e₁).2) : w ∈ (bgsState enum e₂).2 := by
  induction hle with
  | refl => exact hw
  | step _ ih =>
      simp only [bgsState]
      split_ifs
      · exact ih
      · exact List.mem_cons_of_mem _ ih

private theorem bgsState_no_new_below (enum : Nat → OracleBoolProg) {e₁ e₂ : Nat} (hle : e₁ ≤ e₂)
    {w : Word} (hwlen : w.length < (bgsState enum e₁).1) :
    w ∈ (bgsState enum e₂).2 ↔ w ∈ (bgsState enum e₁).2 := by
  induction hle with
  | refl => exact Iff.rfl
  | step hle' ih =>
      rename_i m
      have hbm : (bgsState enum e₁).1 ≤ (bgsState enum m).1 := bgsState_bound_mono enum hle'
      have hstep : w ∈ (bgsState enum (m + 1)).2 ↔ w ∈ (bgsState enum m).2 := by
        simp only [bgsState]
        split_ifs with hb
        · exact Iff.rfl
        · constructor
          · intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exfalso
              set p := enum m
              set n := beatLen (stepBoundB p) (bgsState enum m).1
              have hn := beatLen_spec (stepBoundB p) (bgsState enum m).1
              have hq_lt : (queriesB p (fun w => decide (w ∈ (bgsState enum m).2))
                  (List.replicate n true)).length < 2 ^ n := by
                have hpb := prog_poly_bounds_B p (fun w => decide (w ∈ (bgsState enum m).2))
                  (List.replicate n true)
                have h1 : (queriesB p (fun w => decide (w ∈ (bgsState enum m).2))
                    (List.replicate n true)).length ≤ (stepBoundB p).eval n := by
                  simpa [List.length_replicate] using le_trans hpb.2.1 hpb.1
                exact lt_of_le_of_lt h1 hn.2
              have hflen := (firstUnqueried_spec hq_lt).1
              omega
            · exact hm'
          · exact List.mem_cons_of_mem _
      exact hstep.trans ih

private theorem mem_bgsSparseOracle_iff_stage (enum : Nat → OracleBoolProg) (e : Nat) (w : Word)
    (hwlen : w.length < (bgsState enum e).1) :
    bgsSparseOracle enum w = true ↔ w ∈ (bgsState enum e).2 := by
  simp only [bgsSparseOracle, decide_eq_true_eq]
  have hew : w.length < (bgsState enum (w.length + 1)).1 := by
    have hinv := (bgsState_invariants enum (w.length + 1)).1
    omega
  rcases Nat.le_total e (w.length + 1) with hle | hle
  · exact bgsState_no_new_below enum hle hwlen
  · exact (bgsState_no_new_below enum hle hew).symm

/-- Every length slice of `bgsSparseOracle enum` contains at most one word. -/
theorem bgsSparseOracle_census_le_one (enum : Nat → OracleBoolProg) (n : Nat) :
    census (bgsSparseOracle enum) n ≤ 1 := by
  have hnd : (sliceWords (bgsSparseOracle enum) n).Nodup := (wordsOfLen_nodup n).filter _
  cases h : sliceWords (bgsSparseOracle enum) n with
  | nil => simp [census, h]
  | cons a rest =>
      cases rest with
      | nil => simp [census, h]
      | cons b rest' =>
          exfalso
          have ha := (mem_sliceWords_iff (bgsSparseOracle enum) n a).mp (by simp [h])
          have hb := (mem_sliceWords_iff (bgsSparseOracle enum) n b).mp (by simp [h])
          have haM : a ∈ (bgsState enum (n + 1)).2 := by
            simpa [bgsSparseOracle, ha.1] using ha.2
          have hbM : b ∈ (bgsState enum (n + 1)).2 := by
            simpa [bgsSparseOracle, hb.1] using hb.2
          have heq : a = b :=
            (bgsState_invariants enum (n + 1)).2.2 a haM b hbM (ha.1.trans hb.1.symm)
          rw [h] at hnd
          have hne : a ≠ b := fun h' => (List.nodup_cons.mp hnd).1 (by simp [h'])
          exact hne heq

/-- `bgsSparseOracle enum` is sparse (census at most `1` at every length). -/
theorem bgsSparseOracle_isSparse (enum : Nat → OracleBoolProg) :
    IsSparse (bgsSparseOracle enum) :=
  ⟨PolyBound.const 1, fun n => by simp [bgsSparseOracle_census_le_one enum n]⟩

/-- For any surjective enumeration `enum`, no `OracleBoolProg` decides `UnaryLang (bgsSparseOracle enum)`
relative to `bgsSparseOracle enum`. -/
theorem unaryLang_not_inP_bgsSparseOracle (enum : Nat → OracleBoolProg)
    (hsurj : Function.Surjective enum) :
    ¬InP (bgsSparseOracle enum) (UnaryLang (bgsSparseOracle enum)) := by
  rintro ⟨p, hp⟩
  rcases hsurj p with ⟨e, rfl⟩
  have hn_spec := beatLen_spec (stepBoundB (enum e)) (bgsState enum e).1
  have hn_ge : (bgsState enum e).1 ≤ bgsStageLen enum e := hn_spec.1
  have hq_lt :
      (queriesB (enum e) (bgsStageOracle enum e)
        (List.replicate (bgsStageLen enum e) true)).length < 2 ^ bgsStageLen enum e := by
    have hpb := prog_poly_bounds_B (enum e) (bgsStageOracle enum e)
      (List.replicate (bgsStageLen enum e) true)
    have h1 : (queriesB (enum e) (bgsStageOracle enum e)
        (List.replicate (bgsStageLen enum e) true)).length ≤
        (stepBoundB (enum e)).eval (bgsStageLen enum e) := by
      simpa [List.length_replicate] using le_trans hpb.2.1 hpb.1
    exact lt_of_le_of_lt h1 hn_spec.2
  have hfu := firstUnqueried_spec hq_lt
  have hagree : ∀ q ∈ queriesB (enum e) (bgsStageOracle enum e)
      (List.replicate (bgsStageLen enum e) true),
      bgsStageOracle enum e q = bgsSparseOracle enum q := by
    intro q hq
    have hqlen : q.length ≤ (qBoundB (enum e)).eval (bgsStageLen enum e) := by
      simpa [List.length_replicate] using
        (prog_poly_bounds_B (enum e) (bgsStageOracle enum e)
          (List.replicate (bgsStageLen enum e) true)).2.2 q hq
    have hq_lt_next : q.length < (bgsState enum (e + 1)).1 := by
      rw [bgsState_succ_fst]
      have hmax : (qBoundB (enum e)).eval (bgsStageLen enum e) + 1 ≤
          max (bgsStageLen enum e + 1) ((qBoundB (enum e)).eval (bgsStageLen enum e) + 1) :=
        le_max_right _ _
      omega
    apply Bool.eq_iff_iff.mpr
    rw [mem_bgsSparseOracle_iff_stage enum (e + 1) q hq_lt_next, bgsState_succ_snd]
    simp only [bgsStageOracle, decide_eq_true_eq]
    split_ifs with hb
    · exact Iff.rfl
    · constructor
      · exact List.mem_cons_of_mem _
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exfalso; exact hfu.2 hq
        · exact hm'
  have heval : evalB (enum e) (bgsSparseOracle enum) (List.replicate (bgsStageLen enum e) true) =
      evalB (enum e) (bgsStageOracle enum e) (List.replicate (bgsStageLen enum e) true) :=
    (evalB_congr_of_agree_on_queries (enum e) (bgsStageOracle enum e) (bgsSparseOracle enum)
      (List.replicate (bgsStageLen enum e) true) hagree).1.symm
  have hpx := hp (List.replicate (bgsStageLen enum e) true)
  rw [heval] at hpx
  cases hb : evalB (enum e) (bgsStageOracle enum e) (List.replicate (bgsStageLen enum e) true) with
  | true =>
      have hU : UnaryLang (bgsSparseOracle enum)
          (List.replicate (bgsStageLen enum e) true) = true := hpx.symm.trans hb
      simp only [UnaryLang, all_true_replicate, Bool.true_and, List.length_replicate,
        List.any_eq_true, mem_wordsOfLen_iff] at hU
      rcases hU with ⟨w, hwlen, hwS⟩
      have hw_lt_next : w.length < (bgsState enum (e + 1)).1 := by
        rw [bgsState_succ_fst]
        have hm : bgsStageLen enum e + 1 ≤
            max (bgsStageLen enum e + 1) ((qBoundB (enum e)).eval (bgsStageLen enum e) + 1) :=
          le_max_left _ _
        omega
      have hw_in : w ∈ (bgsState enum (e + 1)).2 :=
        (mem_bgsSparseOracle_iff_stage enum (e + 1) w hw_lt_next).mp hwS
      rw [bgsState_succ_snd, hb] at hw_in
      simp only [↓reduceIte] at hw_in
      have hlt := (bgsState_invariants enum e).2.1 w hw_in
      omega
  | false =>
      rw [hb] at hpx
      let fu := firstUnqueried (bgsStageLen enum e)
        (queriesB (enum e) (bgsStageOracle enum e) (List.replicate (bgsStageLen enum e) true))
      have hfu1 : fu.length = bgsStageLen enum e := hfu.1
      have hfu_lt_next : fu.length < (bgsState enum (e + 1)).1 := by
        rw [bgsState_succ_fst]
        have hm : bgsStageLen enum e + 1 ≤
            max (bgsStageLen enum e + 1) ((qBoundB (enum e)).eval (bgsStageLen enum e) + 1) :=
          le_max_left _ _
        omega
      have hfu_in : fu ∈ (bgsState enum (e + 1)).2 := by
        rw [bgsState_succ_snd, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_self ..
      have hfu_S : bgsSparseOracle enum fu = true :=
        (mem_bgsSparseOracle_iff_stage enum (e + 1) fu hfu_lt_next).mpr hfu_in
      have hU_true : UnaryLang (bgsSparseOracle enum)
          (List.replicate (bgsStageLen enum e) true) = true := by
        simp only [UnaryLang, all_true_replicate, Bool.true_and, List.length_replicate,
          List.any_eq_true, mem_wordsOfLen_iff]
        exact ⟨fu, hfu1, hfu_S⟩
      rw [hU_true] at hpx
      cases hpx

/-- **Flagship Theorem 3 (Sharpness of `k ≥ 2` for Sparse Oracles):**
There exists a sparse oracle `S` with at most one string per length (`census S n ≤ 1`) such that
`UnaryLang S ∈ NP(S) \ P(S)`, separating `P(S) ≠ NP(S)` unconditionally. -/
theorem exists_sparse_oracle_separating_P_NP :
    ∃ S : Oracle, IsSparse S ∧ (∀ n : Nat, census S n ≤ 1) ∧
      ∃ L : Word → Bool, InNP S L ∧ ¬InP S L := by
  rcases exists_surjective_oracleBoolProg with ⟨enum, hsurj⟩
  exact ⟨bgsSparseOracle enum, bgsSparseOracle_isSparse enum,
    bgsSparseOracle_census_le_one enum, UnaryLang (bgsSparseOracle enum),
    unaryLang_inNP (bgsSparseOracle enum), unaryLang_not_inP_bgsSparseOracle enum hsurj⟩

/-- Unconditional refutation of `∀ S sparse, P(S) = NP(S)`. -/
theorem not_forall_sparse_P_eq_NP :
    ¬(∀ S : Oracle, IsSparse S → ∀ L : Word → Bool, InNP S L → InP S L) := by
  intro hAll
  rcases exists_sparse_oracle_separating_P_NP with ⟨S, hS, _, L, hNP, hnotP⟩
  exact hnotP (hAll S hS L hNP)

/-- Sharpness contrast: if the sparse-oracle positive relativization equivalence held at `P` vs `NP`,
it would force `P ≠ NP` (whereas for tally oracles `P = NP ↔ ∀ T tally, P(T) = NP(T)` holds
unconditionally, and for sparse oracles `Σ_k^P = Π_k^P ↔ ∀ S sparse, Σ_k^P(S) = Π_k^P(S)` holds
unconditionally for all `k ≥ 2`). -/
theorem sparse_P_eq_NP_iff_implies_P_ne_NP :
    ((∀ L : Word → Bool, InNP emptyOracle L → InP emptyOracle L) ↔
      (∀ S : Oracle, IsSparse S → ∀ L : Word → Bool, InNP S L → InP S L)) →
    ¬(∀ L : Word → Bool, InNP emptyOracle L → InP emptyOracle L) := by
  intro hIff hPNP
  exact not_forall_sparse_P_eq_NP (hIff.mp hPNP)

/-! ## Section 4: Kernel-Checked Finite Witnesses (`decide` / `rfl` at `m = 3, 4`) -/

/-- Concrete finite sparse oracle accepting `[true]`, `[false, true, false]`, and
`[true, false, true, true]`. -/
def sampleSparseOracle : Oracle :=
  fun w =>
    (w == [true]) || (w == [false, true, false]) || (w == [true, false, true, true])

/-- Concrete finite tally oracle accepting `[]`, `[true, true]`, and `[true, true, true, true]`. -/
def sampleTallyOracle : Oracle :=
  fun w => (w == []) || (w == [true, true]) || (w == [true, true, true, true])

/-- Sample oracle program querying `x` and `[false, true, false]`. -/
def sampleQueryProg : OracleBoolProg :=
  .bAnd (.bQuery .id) (.bQuery (.const [false, true, false]))

/-- Kernel-checked `m = 3` exact table and `goodTableBool` acceptance/rejection witnesses. -/
theorem witness_m3_table_exact :
    oracleTable sampleSparseOracle 3 = [[true], [false, true, false]] ∧
    goodTableBool sampleSparseOracle (PolyBound.const 3)
      (pairWord [true] (encodeWordList (oracleTable sampleSparseOracle 3))) = true ∧
    goodTableBool sampleSparseOracle (PolyBound.const 3)
      (pairWord [true] (encodeWordList [[true]])) = false ∧
    goodTableBool sampleSparseOracle (PolyBound.const 3)
      (pairWord [true] (encodeWordList [[true], [false, true, false], [false]])) = false := by
  decide

/-- Kernel-checked `m = 4` exact table and `goodTableBool` acceptance/rejection witnesses. -/
theorem witness_m4_table_exact :
    oracleTable sampleSparseOracle 4 =
      [[true], [false, true, false], [true, false, true, true]] ∧
    goodTableBool sampleSparseOracle (PolyBound.const 4)
      (pairWord [true] (encodeWordList (oracleTable sampleSparseOracle 4))) = true ∧
    goodTableBool sampleSparseOracle (PolyBound.const 4)
      (pairWord [true] (encodeWordList [[true], [false, true, false]])) = false := by
  decide

/-- Kernel-checked `substTableB` exact agreement at `m = 3` and `m = 4`. -/
theorem witness_substTable_agreement_m3_m4 :
    evalB (substTableB sampleQueryProg) emptyOracle
      (pairWord [true] (encodeWordList (oracleTable sampleSparseOracle 3))) =
      evalB sampleQueryProg sampleSparseOracle [true] ∧
    evalB (substTableB sampleQueryProg) emptyOracle
      (pairWord [false] (encodeWordList (oracleTable sampleSparseOracle 3))) =
      evalB sampleQueryProg sampleSparseOracle [false] ∧
    evalB (substTableB sampleQueryProg) emptyOracle
      (pairWord [true, false, true, true] (encodeWordList (oracleTable sampleSparseOracle 4))) =
      evalB sampleQueryProg sampleSparseOracle [true, false, true, true] ∧
    queriesB (substTableB sampleQueryProg) sampleSparseOracle
      (pairWord [true] (encodeWordList (oracleTable sampleSparseOracle 3))) = [] := by
  decide

/-- Kernel-checked `tallyTable` and `tallyTableProg` exact reconstruction at `m = 3` and `m = 4`. -/
theorem witness_tallyTable_exact_m3_m4 :
    tallyTable sampleTallyOracle 3 = oracleTable sampleTallyOracle 3 ∧
    tallyTable sampleTallyOracle 4 = oracleTable sampleTallyOracle 4 ∧
    evalW (tallyTableProg (PolyBound.const 3)) sampleTallyOracle [true] =
      encodeWordList (oracleTable sampleTallyOracle 3) ∧
    evalW (tallyTableProg (PolyBound.const 4)) sampleTallyOracle [true] =
      encodeWordList (oracleTable sampleTallyOracle 4) := by
  decide

end PNP.LS86TallyRelAndSparseSharpnessTheorem
